import OMAStatements.S_mo_351079

namespace OMA.S_mo_351079

/-! ### Constructive Finite Choice & Basic Ring / Module / Complex Lemmas -/

private theorem fin_choice {α : Type} :
    ∀ {k : Nat} {P : Fin k → α → Prop},
      (∀ i : Fin k, ∃ x : α, P i x) →
      ∃ f : Fin k → α, ∀ i : Fin k, P i (f i)
  | 0, _, _ => ⟨fun i => Fin.elim0 i, fun i => Fin.elim0 i⟩
  | k + 1, P, h => by
    have hPrev : ∃ f : Fin k → α, ∀ i : Fin k, P ⟨i.val, Nat.lt_succ_of_lt i.isLt⟩ (f i) :=
      fin_choice (fun i => h ⟨i.val, Nat.lt_succ_of_lt i.isLt⟩)
    rcases hPrev with ⟨f, hf⟩
    rcases h ⟨k, Nat.lt_succ_self k⟩ with ⟨xk, hxk⟩
    refine ⟨fun i => if hi : i.val < k then f ⟨i.val, hi⟩ else xk, fun i => ?_⟩
    match Nat.decLt i.val k with
    | isTrue hi =>
      simp only [dif_pos hi]
      exact hf ⟨i.val, hi⟩
    | isFalse hi =>
      simp only [dif_neg hi]
      have heq : i.val = k := Nat.le_antisymm (Nat.le_of_lt_succ i.isLt) (Nat.not_lt.mp hi)
      have hfin : i = ⟨k, Nat.lt_succ_self k⟩ := Fin.ext heq
      rw [hfin]
      exact hxk

private theorem ring_add_zero (K : CRing) (a : K.carrier) : K.add a K.zero = a := by
  rw [K.add_comm, K.zero_add]

private theorem ring_add_right_neg (K : CRing) (a : K.carrier) : K.add a (K.neg a) = K.zero := by
  rw [K.add_comm, K.add_left_neg]

private theorem ring_mul_one (K : CRing) (a : K.carrier) : K.mul a K.one = a := by
  rw [K.mul_comm, K.one_mul]

private theorem ring_right_distrib (K : CRing) (a b c : K.carrier) :
    K.mul (K.add a b) c = K.add (K.mul a c) (K.mul b c) := by
  rw [K.mul_comm, K.left_distrib, K.mul_comm c a, K.mul_comm c b]

private theorem ring_mul_zero (K : CRing) (a : K.carrier) : K.mul a K.zero = K.zero := by
  have h1 : K.add (K.mul a K.zero) (K.mul a K.zero) = K.mul a K.zero := by
    rw [← K.left_distrib, K.zero_add]
  have h2 := congrArg (K.add (K.neg (K.mul a K.zero))) h1
  rw [← K.add_assoc, K.add_left_neg, K.zero_add] at h2
  exact h2

private theorem ring_zero_mul (K : CRing) (a : K.carrier) : K.mul K.zero a = K.zero := by
  rw [K.mul_comm, ring_mul_zero]

private theorem mod_add_zero {K : CRing} (M : KMod K) (x : M.carrier) : M.add x M.zero = x := by
  rw [M.add_comm, M.zero_add]

private theorem mod_add_right_neg {K : CRing} (M : KMod K) (x : M.carrier) :
    M.add x (M.neg x) = M.zero := by
  rw [M.add_comm, M.add_left_neg]

private theorem mod_add_left_cancel {K : CRing} (M : KMod K) {x y z : M.carrier}
    (h : M.add x y = M.add x z) : y = z := by
  have h2 := congrArg (M.add (M.neg x)) h
  rw [← M.add_assoc, ← M.add_assoc, M.add_left_neg, M.zero_add, M.zero_add] at h2
  exact h2

private theorem mod_neg_unique {K : CRing} (M : KMod K) {x y : M.carrier}
    (h : M.add x y = M.zero) : y = M.neg x := by
  apply mod_add_left_cancel M (x := x)
  rw [h, mod_add_right_neg]

private theorem mod_zero_smul {K : CRing} (M : KMod K) (x : M.carrier) :
    M.smul K.zero x = M.zero := by
  apply mod_add_left_cancel M (x := M.smul K.zero x)
  rw [← M.add_smul, K.zero_add, mod_add_zero]

private theorem mod_smul_zero {K : CRing} (M : KMod K) (r : K.carrier) :
    M.smul r M.zero = M.zero := by
  apply mod_add_left_cancel M (x := M.smul r M.zero)
  rw [← M.smul_add, M.zero_add, mod_add_zero]

private theorem mod_smul_neg {K : CRing} (M : KMod K) (r : K.carrier) (x : M.carrier) :
    M.smul r (M.neg x) = M.neg (M.smul r x) := by
  apply mod_neg_unique M
  rw [← M.smul_add, mod_add_right_neg, mod_smul_zero]

private theorem mod_neg_add {K : CRing} (M : KMod K) (x y : M.carrier) :
    M.neg (M.add x y) = M.add (M.neg x) (M.neg y) := by
  symm
  apply mod_neg_unique M
  rw [M.add_assoc, ← M.add_assoc y (M.neg x) (M.neg y), M.add_comm y (M.neg x),
      M.add_assoc (M.neg x) y (M.neg y), mod_add_right_neg, mod_add_zero, mod_add_right_neg]

private theorem mod_neg_neg {K : CRing} (M : KMod K) (x : M.carrier) :
    M.neg (M.neg x) = x := by
  symm
  apply mod_neg_unique M
  exact M.add_left_neg x

private theorem mod_neg_zero {K : CRing} (M : KMod K) : M.neg M.zero = M.zero := by
  symm
  apply mod_neg_unique M
  exact M.zero_add M.zero

private theorem mod_add_neg_eq_zero_iff {K : CRing} (M : KMod K) (x y : M.carrier) :
    M.add x (M.neg y) = M.zero ↔ x = y := by
  constructor
  · intro h
    have h2 := congrArg (fun t => M.add t y) h
    rw [M.add_assoc, M.add_left_neg, mod_add_zero, M.zero_add] at h2
    exact h2
  · intro h
    rw [h, mod_add_right_neg]

private theorem mod_sub_add_sub {K : CRing} (M : KMod K) (x y z : M.carrier) :
    M.add (M.add x (M.neg y)) (M.add y (M.neg z)) = M.add x (M.neg z) := by
  rw [M.add_assoc, ← M.add_assoc (M.neg y) y (M.neg z), M.add_left_neg, M.zero_add]

private theorem gmod_act_zero {m : Nat} {G : FinGrp m} {K : CRing} {M : KMod K}
    (GM : GMod G K M) (a : Fin m) : GM.act a M.zero = M.zero := by
  apply mod_add_left_cancel M (x := GM.act a M.zero)
  rw [← GM.act_add, M.zero_add, mod_add_zero]

private theorem gmod_act_neg {m : Nat} {G : FinGrp m} {K : CRing} {M : KMod K}
    (GM : GMod G K M) (a : Fin m) (x : M.carrier) :
    GM.act a (M.neg x) = M.neg (GM.act a x) := by
  apply mod_neg_unique M
  rw [← GM.act_add, mod_add_right_neg, gmod_act_zero]

private theorem cochain_d_zero {m : Nat} {G : FinGrp m} {K : CRing} (C : GCochain G K) (r : Nat) :
    C.d r (C.obj r).zero = (C.obj (r + 1)).zero := by
  apply mod_add_left_cancel (C.obj (r + 1)) (x := C.d r (C.obj r).zero)
  rw [← C.d_add, (C.obj r).zero_add, mod_add_zero]

private theorem cochain_d_neg {m : Nat} {G : FinGrp m} {K : CRing} (C : GCochain G K) (r : Nat)
    (x : (C.obj r).carrier) :
    C.d r ((C.obj r).neg x) = (C.obj (r + 1)).neg (C.d r x) := by
  apply mod_neg_unique (C.obj (r + 1))
  rw [← C.d_add, mod_add_right_neg, cochain_d_zero]

/-! ### Finite Sums (`ringSumFin`, `modSumFin`) & Constructive Bijection Reindexing -/

private theorem ringSumFin_congr (K : CRing) :
    ∀ {k : Nat} (f g : Fin k → K.carrier),
      (∀ i, f i = g i) → ringSumFin K k f = ringSumFin K k g
  | 0, _, _, _ => rfl
  | k + 1, f, g, h => by
    simp only [ringSumFin]
    rw [ringSumFin_congr K _ _ (fun i => h ⟨i.val, Nat.lt_succ_of_lt i.isLt⟩),
        h ⟨k, Nat.lt_succ_self k⟩]

private theorem ringSumFin_zero (K : CRing) :
    ∀ (k : Nat), ringSumFin K k (fun _ => K.zero) = K.zero
  | 0 => rfl
  | k + 1 => by
    simp only [ringSumFin]
    rw [ringSumFin_zero K k, K.zero_add]

private theorem ringSumFin_add (K : CRing) :
    ∀ {k : Nat} (f g : Fin k → K.carrier),
      ringSumFin K k (fun i => K.add (f i) (g i)) = K.add (ringSumFin K k f) (ringSumFin K k g)
  | 0, _, _ => by simp only [ringSumFin, K.zero_add]
  | k + 1, f, g => by
    simp only [ringSumFin]
    rw [ringSumFin_add K (fun t => f ⟨t.val, Nat.lt_succ_of_lt t.isLt⟩)
                         (fun t => g ⟨t.val, Nat.lt_succ_of_lt t.isLt⟩)]
    rw [K.add_assoc, ← K.add_assoc (ringSumFin K k _) (f _) (g _),
        K.add_comm (ringSumFin K k _) (f _), K.add_assoc (f _), ← K.add_assoc]

private theorem ringSumFin_mul_left (K : CRing) (c : K.carrier) :
    ∀ {k : Nat} (f : Fin k → K.carrier),
      K.mul c (ringSumFin K k f) = ringSumFin K k (fun i => K.mul c (f i))
  | 0, _ => ring_mul_zero K c
  | k + 1, f => by
    simp only [ringSumFin]
    rw [K.left_distrib, ringSumFin_mul_left K c]

private theorem ringSumFin_mul_right (K : CRing) (c : K.carrier) :
    ∀ {k : Nat} (f : Fin k → K.carrier),
      K.mul (ringSumFin K k f) c = ringSumFin K k (fun i => K.mul (f i) c)
  | 0, _ => ring_zero_mul K c
  | k + 1, f => by
    simp only [ringSumFin]
    rw [ring_right_distrib, ringSumFin_mul_right K c]

private theorem ringSumFin_comm (K : CRing) :
    ∀ {k l : Nat} (f : Fin k → Fin l → K.carrier),
      ringSumFin K k (fun i => ringSumFin K l (fun j => f i j)) =
        ringSumFin K l (fun j => ringSumFin K k (fun i => f i j))
  | 0, l, _ => by
    simp only [ringSumFin]
    exact (ringSumFin_zero K l).symm
  | k + 1, l, f => by
    simp only [ringSumFin]
    rw [ringSumFin_comm K (fun i j => f ⟨i.val, Nat.lt_succ_of_lt i.isLt⟩ j),
        ← ringSumFin_add K]

private theorem ringSumFin_single (K : CRing) :
    ∀ {k : Nat} (i : Fin k) (f : Fin k → K.carrier),
      ringSumFin K k (fun j => if i.val = j.val then f j else K.zero) = f i
  | 0, i, _ => Fin.elim0 i
  | k + 1, i, f => by
    simp only [ringSumFin]
    match Nat.decLt i.val k with
    | isTrue hlt =>
      have hne : i.val ≠ k := Nat.ne_of_lt hlt
      rw [if_neg hne, ring_add_zero]
      exact ringSumFin_single K ⟨i.val, hlt⟩ (fun t => f ⟨t.val, Nat.lt_succ_of_lt t.isLt⟩)
    | isFalse hnotlt =>
      have heq : i.val = k := Nat.le_antisymm (Nat.le_of_lt_succ i.isLt) (Nat.not_lt.mp hnotlt)
      have hzero : ringSumFin K k (fun t => if i.val = t.val then f ⟨t.val, Nat.lt_succ_of_lt t.isLt⟩ else K.zero) = K.zero := by
        rw [ringSumFin_congr K _ (fun _ => K.zero) (fun t => if_neg (by rw [heq]; exact Nat.ne_of_gt t.isLt))]
        exact ringSumFin_zero K k
      rw [hzero, K.zero_add, if_pos heq]
      have hfin : (⟨k, Nat.lt_succ_self k⟩ : Fin (k + 1)) = i := Fin.ext heq.symm
      rw [hfin]

private theorem ringSumFin_bijection (K : CRing) {k : Nat} (σ τ : Fin k → Fin k)
    (hστ : ∀ j, σ (τ j) = j) (hτσ : ∀ i, τ (σ i) = i) (f : Fin k → K.carrier) :
    ringSumFin K k (fun i => f (σ i)) = ringSumFin K k f := by
  have h1 : ringSumFin K k (fun i => f (σ i)) =
      ringSumFin K k (fun i => ringSumFin K k (fun j => if (σ i).val = j.val then f j else K.zero)) := by
    apply ringSumFin_congr
    intro i
    exact (ringSumFin_single K (σ i) f).symm
  rw [h1, ringSumFin_comm]
  apply ringSumFin_congr
  intro j
  have h2 : ringSumFin K k (fun i => if (σ i).val = j.val then f j else K.zero) =
      ringSumFin K k (fun i => if (τ j).val = i.val then f j else K.zero) := by
    apply ringSumFin_congr
    intro i
    match Nat.decEq (σ i).val j.val, Nat.decEq (τ j).val i.val with
    | isTrue hA, isTrue hB => rw [if_pos hA, if_pos hB]
    | isFalse hA, isFalse hB => rw [if_neg hA, if_neg hB]
    | isTrue hA, isFalse hB =>
      have hfin : σ i = j := Fin.ext hA
      have hcontra : τ j = i := by rw [← hfin, hτσ i]
      exact False.elim (hB (congrArg Fin.val hcontra))
    | isFalse hA, isTrue hB =>
      have hfin : τ j = i := Fin.ext hB
      have hcontra : σ i = j := by rw [← hfin, hστ j]
      exact False.elim (hA (congrArg Fin.val hcontra))
  rw [h2]
  exact ringSumFin_single K (τ j) (fun _ => f j)

private theorem modSumFin_congr {K : CRing} (M : KMod K) :
    ∀ {k : Nat} (f g : Fin k → M.carrier),
      (∀ i, f i = g i) → modSumFin M k f = modSumFin M k g
  | 0, _, _, _ => rfl
  | k + 1, f, g, h => by
    simp only [modSumFin]
    rw [modSumFin_congr M _ _ (fun i => h ⟨i.val, Nat.lt_succ_of_lt i.isLt⟩),
        h ⟨k, Nat.lt_succ_self k⟩]

private theorem modSumFin_zero {K : CRing} (M : KMod K) :
    ∀ (k : Nat), modSumFin M k (fun _ => M.zero) = M.zero
  | 0 => rfl
  | k + 1 => by
    simp only [modSumFin]
    rw [modSumFin_zero M k, M.zero_add]

private theorem modSumFin_add {K : CRing} (M : KMod K) :
    ∀ {k : Nat} (f g : Fin k → M.carrier),
      modSumFin M k (fun i => M.add (f i) (g i)) = M.add (modSumFin M k f) (modSumFin M k g)
  | 0, _, _ => by simp only [modSumFin, M.zero_add]
  | k + 1, f, g => by
    simp only [modSumFin]
    rw [modSumFin_add M (fun t => f ⟨t.val, Nat.lt_succ_of_lt t.isLt⟩)
                        (fun t => g ⟨t.val, Nat.lt_succ_of_lt t.isLt⟩)]
    rw [M.add_assoc, ← M.add_assoc (modSumFin M k _) (f _) (g _),
        M.add_comm (modSumFin M k _) (f _), M.add_assoc (f _), ← M.add_assoc]

private theorem modSumFin_neg {K : CRing} (M : KMod K) :
    ∀ {k : Nat} (f : Fin k → M.carrier),
      modSumFin M k (fun i => M.neg (f i)) = M.neg (modSumFin M k f)
  | 0, _ => by simp only [modSumFin, mod_neg_zero]
  | k + 1, f => by
    simp only [modSumFin]
    rw [modSumFin_neg M, mod_neg_add]

private theorem modSumFin_smul {K : CRing} (M : KMod K) (r : K.carrier) :
    ∀ {k : Nat} (f : Fin k → M.carrier),
      M.smul r (modSumFin M k f) = modSumFin M k (fun i => M.smul r (f i))
  | 0, _ => mod_smul_zero M r
  | k + 1, f => by
    simp only [modSumFin]
    rw [M.smul_add, modSumFin_smul M r]

private theorem modSumFin_smul_right {K : CRing} (M : KMod K) (x : M.carrier) :
    ∀ {k : Nat} (c : Fin k → K.carrier),
      M.smul (ringSumFin K k c) x = modSumFin M k (fun i => M.smul (c i) x)
  | 0, _ => mod_zero_smul M x
  | k + 1, c => by
    simp only [ringSumFin, modSumFin]
    rw [M.add_smul, modSumFin_smul_right M x]

private theorem modSumFin_const {K : CRing} (M : KMod K) (x : M.carrier) :
    ∀ (k : Nat), modSumFin M k (fun _ => x) = M.smul (natCast K k) x
  | 0 => by simp only [modSumFin, natCast, mod_zero_smul]
  | k + 1 => by
    simp only [modSumFin, natCast]
    rw [modSumFin_const M x k, M.add_smul, M.one_smul]

private theorem modSumFin_comm {K : CRing} (M : KMod K) :
    ∀ {k l : Nat} (f : Fin k → Fin l → M.carrier),
      modSumFin M k (fun i => modSumFin M l (fun j => f i j)) =
        modSumFin M l (fun j => modSumFin M k (fun i => f i j))
  | 0, l, _ => by
    simp only [modSumFin]
    exact (modSumFin_zero M l).symm
  | k + 1, l, f => by
    simp only [modSumFin]
    rw [modSumFin_comm M (fun i j => f ⟨i.val, Nat.lt_succ_of_lt i.isLt⟩ j),
        ← modSumFin_add M]

private theorem modSumFin_map_add {K : CRing} {M N : KMod K}
    (h : M.carrier → N.carrier)
    (hZero : h M.zero = N.zero)
    (hAdd : ∀ x y, h (M.add x y) = N.add (h x) (h y)) :
    ∀ {k : Nat} (f : Fin k → M.carrier),
      h (modSumFin M k f) = modSumFin N k (fun i => h (f i))
  | 0, _ => hZero
  | k + 1, f => by
    simp only [modSumFin]
    rw [hAdd, modSumFin_map_add h hZero hAdd]

private theorem modSumFin_single {K : CRing} (M : KMod K) :
    ∀ {k : Nat} (i : Fin k) (f : Fin k → M.carrier),
      modSumFin M k (fun j => if i.val = j.val then f j else M.zero) = f i
  | 0, i, _ => Fin.elim0 i
  | k + 1, i, f => by
    simp only [modSumFin]
    match Nat.decLt i.val k with
    | isTrue hlt =>
      have hne : i.val ≠ k := Nat.ne_of_lt hlt
      rw [if_neg hne, mod_add_zero]
      exact modSumFin_single M ⟨i.val, hlt⟩ (fun t => f ⟨t.val, Nat.lt_succ_of_lt t.isLt⟩)
    | isFalse hnotlt =>
      have heq : i.val = k := Nat.le_antisymm (Nat.le_of_lt_succ i.isLt) (Nat.not_lt.mp hnotlt)
      have hzero : modSumFin M k (fun t => if i.val = t.val then f ⟨t.val, Nat.lt_succ_of_lt t.isLt⟩ else M.zero) = M.zero := by
        rw [modSumFin_congr M _ (fun _ => M.zero) (fun t => if_neg (by rw [heq]; exact Nat.ne_of_gt t.isLt))]
        exact modSumFin_zero M k
      rw [hzero, M.zero_add, if_pos heq]
      have hfin : (⟨k, Nat.lt_succ_self k⟩ : Fin (k + 1)) = i := Fin.ext heq.symm
      rw [hfin]

private theorem modSumFin_bijection {K : CRing} (M : KMod K) {k : Nat} (σ τ : Fin k → Fin k)
    (hστ : ∀ j, σ (τ j) = j) (hτσ : ∀ i, τ (σ i) = i) (f : Fin k → M.carrier) :
    modSumFin M k (fun i => f (σ i)) = modSumFin M k f := by
  have h1 : modSumFin M k (fun i => f (σ i)) =
      modSumFin M k (fun i => modSumFin M k (fun j => if (σ i).val = j.val then f j else M.zero)) := by
    apply modSumFin_congr
    intro i
    exact (modSumFin_single M (σ i) f).symm
  rw [h1, modSumFin_comm]
  apply modSumFin_congr
  intro j
  have h2 : modSumFin M k (fun i => if (σ i).val = j.val then f j else M.zero) =
      modSumFin M k (fun i => if (τ j).val = i.val then f j else M.zero) := by
    apply modSumFin_congr
    intro i
    match Nat.decEq (σ i).val j.val, Nat.decEq (τ j).val i.val with
    | isTrue hA, isTrue hB => rw [if_pos hA, if_pos hB]
    | isFalse hA, isFalse hB => rw [if_neg hA, if_neg hB]
    | isTrue hA, isFalse hB =>
      have hfin : σ i = j := Fin.ext hA
      have hcontra : τ j = i := by rw [← hfin, hτσ i]
      exact False.elim (hB (congrArg Fin.val hcontra))
    | isFalse hA, isTrue hB =>
      have hfin : τ j = i := Fin.ext hB
      have hcontra : σ i = j := by rw [← hfin, hστ j]
      exact False.elim (hA (congrArg Fin.val hcontra))
  rw [h2]
  exact modSumFin_single M (τ j) (fun _ => f j)

/-! ### `repActForm`, `pullForm`, `diffForm`, and Reynolds Operator -/

private theorem repActForm_one {m n : Nat} {G : FinGrp m} {K : CRing} (C : GCochain G K)
    (ρ : GRep G K n) (r : Nat) (φ : Fin n → (C.obj r).carrier) :
    repActForm C ρ r G.one φ = φ := by
  funext i
  simp only [repActForm]
  have hcongr : modSumFin (C.obj r) n (fun j => (C.obj r).smul (ρ.mat G.one i j) (φ j)) =
      modSumFin (C.obj r) n (fun j => if i.val = j.val then φ j else (C.obj r).zero) := by
    apply modSumFin_congr
    intro j
    rw [ρ.mat_one i j]
    match Nat.decEq i.val j.val with
    | isTrue h => rw [if_pos h, if_pos h, (C.obj r).one_smul]
    | isFalse h => rw [if_neg h, if_neg h, mod_zero_smul]
  rw [hcongr, modSumFin_single]

private theorem repActForm_mul {m n : Nat} {G : FinGrp m} {K : CRing} (C : GCochain G K)
    (ρ : GRep G K n) (r : Nat) (a b : Fin m) (φ : Fin n → (C.obj r).carrier) :
    repActForm C ρ r (G.mul a b) φ = repActForm C ρ r a (repActForm C ρ r b φ) := by
  funext i
  simp only [repActForm]
  have hL : modSumFin (C.obj r) n (fun j => (C.obj r).smul (ρ.mat (G.mul a b) i j) (φ j)) =
      modSumFin (C.obj r) n (fun j =>
        modSumFin (C.obj r) n (fun t => (C.obj r).smul (K.mul (ρ.mat a i t) (ρ.mat b t j)) (φ j))) := by
    apply modSumFin_congr
    intro j
    rw [ρ.mat_mul a b i j, modSumFin_smul_right]
  rw [hL, modSumFin_comm]
  apply modSumFin_congr
  intro t
  rw [modSumFin_smul]
  apply modSumFin_congr
  intro j
  exact (C.obj r).mul_smul (ρ.mat a i t) (ρ.mat b t j) (φ j)

private theorem repActForm_add {m n : Nat} {G : FinGrp m} {K : CRing} (C : GCochain G K)
    (ρ : GRep G K n) (r : Nat) (a : Fin m) (φ ψ : Fin n → (C.obj r).carrier) :
    repActForm C ρ r a (fun j => (C.obj r).add (φ j) (ψ j)) =
      fun i => (C.obj r).add (repActForm C ρ r a φ i) (repActForm C ρ r a ψ i) := by
  funext i
  simp only [repActForm]
  rw [← modSumFin_add]
  apply modSumFin_congr
  intro j
  exact (C.obj r).smul_add (ρ.mat a i j) (φ j) (ψ j)

private theorem repActForm_neg {m n : Nat} {G : FinGrp m} {K : CRing} (C : GCochain G K)
    (ρ : GRep G K n) (r : Nat) (a : Fin m) (φ : Fin n → (C.obj r).carrier) :
    repActForm C ρ r a (fun j => (C.obj r).neg (φ j)) =
      fun i => (C.obj r).neg (repActForm C ρ r a φ i) := by
  funext i
  simp only [repActForm]
  rw [← modSumFin_neg]
  apply modSumFin_congr
  intro j
  exact mod_smul_neg (C.obj r) (ρ.mat a i j) (φ j)

private theorem repActForm_smul {m n : Nat} {G : FinGrp m} {K : CRing} (C : GCochain G K)
    (ρ : GRep G K n) (r : Nat) (a : Fin m) (c : K.carrier) (φ : Fin n → (C.obj r).carrier) :
    repActForm C ρ r a (fun j => (C.obj r).smul c (φ j)) =
      fun i => (C.obj r).smul c (repActForm C ρ r a φ i) := by
  funext i
  simp only [repActForm]
  rw [modSumFin_smul]
  apply modSumFin_congr
  intro j
  rw [← (C.obj r).mul_smul, ← (C.obj r).mul_smul, K.mul_comm]

private theorem repActForm_pullForm_comm {m n : Nat} {G : FinGrp m} {K : CRing} (C : GCochain G K)
    (ρ : GRep G K n) (r : Nat) (a b : Fin m) (φ : Fin n → (C.obj r).carrier) :
    pullForm C r b (repActForm C ρ r a φ) = repActForm C ρ r a (pullForm C r b φ) := by
  funext i
  simp only [pullForm, repActForm]
  rw [modSumFin_map_add ((C.gAct r).act b) (gmod_act_zero (C.gAct r) b) ((C.gAct r).act_add b)]
  apply modSumFin_congr
  intro j
  exact (C.gAct r).act_smul b (ρ.mat a i j) (φ j)

private theorem pullForm_mul {m n : Nat} {G : FinGrp m} {K : CRing} (C : GCochain G K)
    (r : Nat) (a b : Fin m) (φ : Fin n → (C.obj r).carrier) :
    pullForm C r (G.mul a b) φ = pullForm C r a (pullForm C r b φ) := by
  funext i
  exact (C.gAct r).mul_act a b (φ i)

private theorem pullForm_add {m n : Nat} {G : FinGrp m} {K : CRing} (C : GCochain G K)
    (r : Nat) (a : Fin m) (φ ψ : Fin n → (C.obj r).carrier) :
    pullForm C r a (fun j => (C.obj r).add (φ j) (ψ j)) =
      fun i => (C.obj r).add (pullForm C r a φ i) (pullForm C r a ψ i) := by
  funext i
  exact (C.gAct r).act_add a (φ i) (ψ i)

private theorem pullForm_neg {m n : Nat} {G : FinGrp m} {K : CRing} (C : GCochain G K)
    (r : Nat) (a : Fin m) (φ : Fin n → (C.obj r).carrier) :
    pullForm C r a (fun j => (C.obj r).neg (φ j)) =
      fun i => (C.obj r).neg (pullForm C r a φ i) := by
  funext i
  exact gmod_act_neg (C.gAct r) a (φ i)

private theorem diffForm_pullForm {m n : Nat} {G : FinGrp m} {K : CRing} (C : GCochain G K)
    (r : Nat) (a : Fin m) (φ : Fin n → (C.obj r).carrier) :
    diffForm C r (pullForm C r a φ) = pullForm C (r + 1) a (diffForm C r φ) := by
  funext i
  exact C.d_equiv r a (φ i)

private theorem diffForm_repActForm {m n : Nat} {G : FinGrp m} {K : CRing} (C : GCochain G K)
    (ρ : GRep G K n) (r : Nat) (a : Fin m) (φ : Fin n → (C.obj r).carrier) :
    diffForm C r (repActForm C ρ r a φ) = repActForm C ρ (r + 1) a (diffForm C r φ) := by
  funext i
  simp only [diffForm, repActForm]
  rw [modSumFin_map_add (C.d r) (cochain_d_zero C r) (C.d_add r)]
  apply modSumFin_congr
  intro j
  exact C.d_smul r (ρ.mat a i j) (φ j)

private theorem diffForm_add {m n : Nat} {G : FinGrp m} {K : CRing} (C : GCochain G K)
    (r : Nat) (φ ψ : Fin n → (C.obj r).carrier) :
    diffForm C r (fun i => (C.obj r).add (φ i) (ψ i)) =
      fun i => (C.obj (r + 1)).add (diffForm C r φ i) (diffForm C r ψ i) := by
  funext i
  exact C.d_add r (φ i) (ψ i)

private theorem diffForm_neg {m n : Nat} {G : FinGrp m} {K : CRing} (C : GCochain G K)
    (r : Nat) (φ : Fin n → (C.obj r).carrier) :
    diffForm C r (fun i => (C.obj r).neg (φ i)) =
      fun i => (C.obj (r + 1)).neg (diffForm C r φ i) := by
  funext i
  exact cochain_d_neg C r (φ i)

private theorem diffForm_zero {m n : Nat} {G : FinGrp m} {K : CRing} (C : GCochain G K) (r : Nat) :
    diffForm C r (fun _ : Fin n => (C.obj r).zero) = fun _ => (C.obj (r + 1)).zero := by
  funext _
  exact cochain_d_zero C r

theorem part1a {m n : Nat} (G : FinGrp m) (K : CRing) (C : GCochain G K)
    (ρ : GRep G K n) (r : Nat) (φ : Fin n → (C.obj r).carrier)
    (hφ : IsPseudoTensorial C ρ r φ) :
    IsPseudoTensorial C ρ (r + 1) (diffForm C r φ) := by
  intro a
  rw [← diffForm_pullForm, hφ a, diffForm_repActForm]

/-- Reynolds averaging operator `P_G(φ) = |G|⁻¹ ∑_{a ∈ G} ρ(a) · (R_a)^* φ`. -/
private def reynoldsForm {m n : Nat} {G : FinGrp m} {K : CRing} (C : GCochain G K)
    (ρ : GRep G K n) (r : Nat) (invM : K.carrier) (φ : Fin n → (C.obj r).carrier) :
    Fin n → (C.obj r).carrier :=
  fun i => (C.obj r).smul invM
    (modSumFin (C.obj r) m (fun a => repActForm C ρ r a (pullForm C r a φ) i))

private theorem reynoldsForm_zero {m n : Nat} {G : FinGrp m} {K : CRing} (C : GCochain G K)
    (ρ : GRep G K n) (r : Nat) (invM : K.carrier) :
    reynoldsForm C ρ r invM (fun _ => (C.obj r).zero) = fun _ => (C.obj r).zero := by
  funext i
  simp only [reynoldsForm]
  have hSum : modSumFin (C.obj r) m (fun a => repActForm C ρ r a (pullForm C r a (fun _ => (C.obj r).zero)) i) =
      (C.obj r).zero := by
    rw [modSumFin_congr (C.obj r) _ (fun _ => (C.obj r).zero)]
    · exact modSumFin_zero (C.obj r) m
    · intro a
      simp only [repActForm, pullForm]
      rw [modSumFin_congr (C.obj r) _ (fun _ => (C.obj r).zero)]
      · exact modSumFin_zero (C.obj r) n
      · intro j
        rw [gmod_act_zero, mod_smul_zero]
  rw [hSum, mod_smul_zero]

private theorem reynoldsForm_add {m n : Nat} {G : FinGrp m} {K : CRing} (C : GCochain G K)
    (ρ : GRep G K n) (r : Nat) (invM : K.carrier) (φ ψ : Fin n → (C.obj r).carrier) :
    reynoldsForm C ρ r invM (fun j => (C.obj r).add (φ j) (ψ j)) =
      fun i => (C.obj r).add (reynoldsForm C ρ r invM φ i) (reynoldsForm C ρ r invM ψ i) := by
  funext i
  simp only [reynoldsForm]
  rw [← (C.obj r).smul_add, ← modSumFin_add]
  apply congrArg ((C.obj r).smul invM)
  apply modSumFin_congr
  intro a
  rw [pullForm_add, repActForm_add]

private theorem reynoldsForm_neg {m n : Nat} {G : FinGrp m} {K : CRing} (C : GCochain G K)
    (ρ : GRep G K n) (r : Nat) (invM : K.carrier) (φ : Fin n → (C.obj r).carrier) :
    reynoldsForm C ρ r invM (fun j => (C.obj r).neg (φ j)) =
      fun i => (C.obj r).neg (reynoldsForm C ρ r invM φ i) := by
  funext i
  simp only [reynoldsForm]
  rw [← mod_smul_neg, ← modSumFin_neg]
  apply congrArg ((C.obj r).smul invM)
  apply modSumFin_congr
  intro a
  rw [pullForm_neg, repActForm_neg]

private theorem diffForm_reynoldsForm {m n : Nat} {G : FinGrp m} {K : CRing} (C : GCochain G K)
    (ρ : GRep G K n) (r : Nat) (invM : K.carrier) (φ : Fin n → (C.obj r).carrier) :
    diffForm C r (reynoldsForm C ρ r invM φ) =
      reynoldsForm C ρ (r + 1) invM (diffForm C r φ) := by
  funext i
  simp only [diffForm, reynoldsForm]
  rw [C.d_smul, modSumFin_map_add (C.d r) (cochain_d_zero C r) (C.d_add r)]
  apply congrArg ((C.obj (r + 1)).smul invM)
  apply modSumFin_congr
  intro a
  change diffForm C r (repActForm C ρ r a (pullForm C r a φ)) i = _
  rw [diffForm_repActForm, diffForm_pullForm]

private theorem reynoldsForm_isPseudoTensorial {m n : Nat} {G : FinGrp m} {K : CRing}
    (C : GCochain G K) (ρ : GRep G K n) (r : Nat) (invM : K.carrier)
    (φ : Fin n → (C.obj r).carrier) :
    IsPseudoTensorial C ρ r (reynoldsForm C ρ r invM φ) := by
  intro b
  funext i
  have hL : pullForm C r b (reynoldsForm C ρ r invM φ) i =
      (C.obj r).smul invM
        (modSumFin (C.obj r) m (fun a => repActForm C ρ r a (pullForm C r (G.mul b a) φ) i)) := by
    simp only [pullForm, reynoldsForm]
    rw [(C.gAct r).act_smul,
        modSumFin_map_add ((C.gAct r).act b) (gmod_act_zero (C.gAct r) b) ((C.gAct r).act_add b)]
    apply congrArg ((C.obj r).smul invM)
    apply modSumFin_congr
    intro a
    change pullForm C r b (repActForm C ρ r a (pullForm C r a φ)) i = _
    rw [repActForm_pullForm_comm, ← pullForm_mul]
  have hR : repActForm C ρ r (G.inv b) (reynoldsForm C ρ r invM φ) i =
      (C.obj r).smul invM
        (modSumFin (C.obj r) m (fun c => repActForm C ρ r (G.mul (G.inv b) c) (pullForm C r c φ) i)) := by
    unfold reynoldsForm
    rw [congrFun (repActForm_smul C ρ r (G.inv b) invM _) i]
    apply congrArg ((C.obj r).smul invM)
    change modSumFin (C.obj r) n (fun j => (C.obj r).smul (ρ.mat (G.inv b) i j)
        (modSumFin (C.obj r) m (fun c => repActForm C ρ r c (pullForm C r c φ) j))) = _
    rw [modSumFin_congr (C.obj r) _ (fun j => modSumFin (C.obj r) m
          (fun c => (C.obj r).smul (ρ.mat (G.inv b) i j) (repActForm C ρ r c (pullForm C r c φ) j)))
          (fun j => modSumFin_smul (C.obj r) _ _)]
    rw [modSumFin_comm]
    apply modSumFin_congr
    intro c
    exact (congrFun (repActForm_mul C ρ r (G.inv b) c (pullForm C r c φ)) i).symm
  rw [hL, hR]
  apply congrArg ((C.obj r).smul invM)
  have hReidx := modSumFin_bijection (C.obj r) (fun a => G.mul b a) (fun c => G.mul (G.inv b) c)
    (fun c => by rw [← G.mul_assoc, G.mul_inv, G.one_mul])
    (fun a => by rw [← G.mul_assoc, G.inv_mul, G.one_mul])
    (fun c => repActForm C ρ r (G.mul (G.inv b) c) (pullForm C r c φ) i)
  rw [← hReidx]
  apply modSumFin_congr
  intro a
  rw [← G.mul_assoc, G.inv_mul, G.one_mul]

private theorem reynoldsForm_of_pseudo {m n : Nat} {G : FinGrp m} {K : CRing}
    (C : GCochain G K) (ρ : GRep G K n) (r : Nat) (invM : K.carrier)
    (hInv : K.mul invM (natCast K m) = K.one) (φ : Fin n → (C.obj r).carrier)
    (hφ : IsPseudoTensorial C ρ r φ) :
    reynoldsForm C ρ r invM φ = φ := by
  funext i
  simp only [reynoldsForm]
  have hTerm : ∀ a : Fin m, repActForm C ρ r a (pullForm C r a φ) i = φ i := by
    intro a
    rw [hφ a, ← repActForm_mul, G.mul_inv, repActForm_one]
  rw [modSumFin_congr (C.obj r) _ (fun _ => φ i) hTerm,
      modSumFin_const, ← (C.obj r).mul_smul, hInv, (C.obj r).one_smul]

private theorem reynoldsForm_cocycle {m n : Nat} {G : FinGrp m} {K : CRing}
    (C : GCochain G K) (ρ : GRep G K n) (r : Nat) (invM : K.carrier)
    (φ : Fin n → (C.obj r).carrier) (hCoc : IsFormCocycle C r φ) :
    IsFormCocycle C r (reynoldsForm C ρ r invM φ) := by
  intro i
  change diffForm C r (reynoldsForm C ρ r invM φ) i = (C.obj (r + 1)).zero
  rw [diffForm_reynoldsForm]
  have hZero : diffForm C r φ = fun _ => (C.obj (r + 1)).zero := funext hCoc
  rw [hZero, reynoldsForm_zero]

private theorem reynoldsForm_coboundary {m n : Nat} {G : FinGrp m} {K : CRing}
    (C : GCochain G K) (ρ : GRep G K n) (r : Nat) (invM : K.carrier)
    (φ : Fin n → (C.obj r).carrier) (hCob : IsFormCoboundary C r φ) :
    IsPseudoCoboundary C ρ r (reynoldsForm C ρ r invM φ) := by
  cases r with
  | zero =>
    intro i
    have hZero : φ = fun _ => (C.obj 0).zero := funext hCob
    rw [hZero, reynoldsForm_zero]
  | succ r' =>
    rcases hCob with ⟨ψ, hψ⟩
    refine ⟨reynoldsForm C ρ r' invM ψ, reynoldsForm_isPseudoTensorial C ρ r' invM ψ, ?_⟩
    rw [diffForm_reynoldsForm, hψ]

/-! ### Part 1b: Exact Bijection `PseudoCohom C ρ r ≃ { cls : FormCohom C r // IsCohomGInv C ρ r cls }` -/

private theorem formCoboundary_zero {m n : Nat} {G : FinGrp m} {K : CRing}
    (C : GCochain G K) (r : Nat) :
    IsFormCoboundary C r (fun _ : Fin n => (C.obj r).zero) := by
  cases r with
  | zero => intro _; rfl
  | succ r' => exact ⟨fun _ => (C.obj r').zero, diffForm_zero C r'⟩

private theorem formCoboundary_neg {m n : Nat} {G : FinGrp m} {K : CRing}
    (C : GCochain G K) (r : Nat) (φ : Fin n → (C.obj r).carrier)
    (h : IsFormCoboundary C r φ) :
    IsFormCoboundary C r (fun i => (C.obj r).neg (φ i)) := by
  cases r with
  | zero =>
    intro i
    dsimp only
    rw [h i, mod_neg_zero]
  | succ r' =>
    rcases h with ⟨ψ, hψ⟩
    refine ⟨fun i => (C.obj r').neg (ψ i), ?_⟩
    rw [diffForm_neg, hψ]

private theorem formCoboundary_add {m n : Nat} {G : FinGrp m} {K : CRing}
    (C : GCochain G K) (r : Nat) (φ1 φ2 : Fin n → (C.obj r).carrier)
    (h1 : IsFormCoboundary C r φ1) (h2 : IsFormCoboundary C r φ2) :
    IsFormCoboundary C r (fun i => (C.obj r).add (φ1 i) (φ2 i)) := by
  cases r with
  | zero =>
    intro i
    dsimp only
    rw [h1 i, h2 i, (C.obj 0).zero_add]
  | succ r' =>
    rcases h1 with ⟨ψ1, hψ1⟩
    rcases h2 with ⟨ψ2, hψ2⟩
    refine ⟨fun i => (C.obj r').add (ψ1 i) (ψ2 i), ?_⟩
    rw [diffForm_add, hψ1, hψ2]

private theorem formCoboundary_repAct_pull {m n : Nat} {G : FinGrp m} {K : CRing}
    (C : GCochain G K) (ρ : GRep G K n) (r : Nat) (a : Fin m)
    (φ : Fin n → (C.obj r).carrier) (h : IsFormCoboundary C r φ) :
    IsFormCoboundary C r (repActForm C ρ r a (pullForm C r a φ)) := by
  cases r with
  | zero =>
    intro i
    have hZero : φ = fun _ => (C.obj 0).zero := funext h
    rw [hZero]
    simp only [repActForm, pullForm]
    rw [modSumFin_congr (C.obj 0) _ (fun _ => (C.obj 0).zero)]
    · exact modSumFin_zero (C.obj 0) n
    · intro j; rw [gmod_act_zero, mod_smul_zero]
  | succ r' =>
    rcases h with ⟨ψ, hψ⟩
    refine ⟨repActForm C ρ r' a (pullForm C r' a ψ), ?_⟩
    rw [diffForm_repActForm, diffForm_pullForm, hψ]

private theorem formCohomRel_refl {m n : Nat} {G : FinGrp m} {K : CRing}
    (C : GCochain G K) (r : Nat)
    (x : { φ : Fin n → (C.obj r).carrier // IsFormCocycle C r φ }) :
    FormCohomRel C r x x := by
  have hEq : (fun i => (C.obj r).add (x.val i) ((C.obj r).neg (x.val i))) =
      fun _ => (C.obj r).zero := funext (fun i => mod_add_right_neg (C.obj r) (x.val i))
  unfold FormCohomRel
  rw [hEq]
  exact formCoboundary_zero C r

private theorem formCohomRel_symm {m n : Nat} {G : FinGrp m} {K : CRing}
    (C : GCochain G K) (r : Nat)
    {x y : { φ : Fin n → (C.obj r).carrier // IsFormCocycle C r φ }}
    (h : FormCohomRel C r x y) : FormCohomRel C r y x := by
  have hNeg := formCoboundary_neg C r _ h
  have hEq : (fun i => (C.obj r).neg ((C.obj r).add (x.val i) ((C.obj r).neg (y.val i)))) =
      fun i => (C.obj r).add (y.val i) ((C.obj r).neg (x.val i)) := by
    funext i
    rw [mod_neg_add, mod_neg_neg, (C.obj r).add_comm]
  unfold FormCohomRel
  rw [← hEq]
  exact hNeg

private theorem formCohomRel_trans {m n : Nat} {G : FinGrp m} {K : CRing}
    (C : GCochain G K) (r : Nat)
    {x y z : { φ : Fin n → (C.obj r).carrier // IsFormCocycle C r φ }}
    (h1 : FormCohomRel C r x y) (h2 : FormCohomRel C r y z) : FormCohomRel C r x z := by
  have hAdd := formCoboundary_add C r _ _ h1 h2
  have hEq : (fun i => (C.obj r).add
        ((C.obj r).add (x.val i) ((C.obj r).neg (y.val i)))
        ((C.obj r).add (y.val i) ((C.obj r).neg (z.val i)))) =
      fun i => (C.obj r).add (x.val i) ((C.obj r).neg (z.val i)) := by
    funext i
    exact mod_sub_add_sub (C.obj r) (x.val i) (y.val i) (z.val i)
  unfold FormCohomRel
  rw [← hEq]
  exact hAdd

private theorem formCohom_exact {m n : Nat} {G : FinGrp m} {K : CRing}
    (C : GCochain G K) (r : Nat)
    {x y : { φ : Fin n → (C.obj r).carrier // IsFormCocycle C r φ }}
    (h : Quot.mk (FormCohomRel C (n := n) r) x = Quot.mk (FormCohomRel C (n := n) r) y) :
    FormCohomRel C r x y := by
  let P : FormCohom C (n := n) r → Prop :=
    Quot.lift (fun z => FormCohomRel C r z y) (fun a b hab =>
      propext ⟨fun hay => formCohomRel_trans C r (formCohomRel_symm C r hab) hay,
               fun hby => formCohomRel_trans C r hab hby⟩)
  have hPy : P (Quot.mk (FormCohomRel C (n := n) r) y) := formCohomRel_refl C r y
  rw [← h] at hPy
  exact hPy

theorem part1b {m n : Nat} (G : FinGrp m) (K : CRing) (invM : K.carrier)
    (hInv : K.mul invM (natCast K m) = K.one)
    (C : GCochain G K) (ρ : GRep G K n) (r : Nat) :
    ∃ (toInv : PseudoCohom C ρ r → { cls : FormCohom C (n := n) r // IsCohomGInv C ρ r cls })
      (ofInv : { cls : FormCohom C (n := n) r // IsCohomGInv C ρ r cls } → PseudoCohom C ρ r),
      (∀ x, ofInv (toInv x) = x) ∧
      (∀ y, toInv (ofInv y) = y) ∧
      (∀ φ : { φ : Fin n → (C.obj r).carrier // IsPseudoTensorial C ρ r φ ∧ IsFormCocycle C r φ },
        (toInv (Quot.mk (PseudoCohomRel C ρ r) φ)).val =
          Quot.mk (FormCohomRel C (n := n) r) ⟨φ.val, φ.property.2⟩) := by
  let toInv : PseudoCohom C ρ r → { cls : FormCohom C (n := n) r // IsCohomGInv C ρ r cls } :=
    Quot.lift
      (fun φ => ⟨Quot.mk (FormCohomRel C (n := n) r) ⟨φ.val, φ.property.2⟩, by
        intro ψ hψ a
        have hRel : FormCohomRel C r ψ ⟨φ.val, φ.property.2⟩ := formCohom_exact C r hψ
        have hAct : IsFormCoboundary C r (repActForm C ρ r a (pullForm C r a
            (fun i => (C.obj r).add (ψ.val i) ((C.obj r).neg (φ.val i))))) :=
          formCoboundary_repAct_pull C ρ r a _ hRel
        have hNegRel : IsFormCoboundary C r
            (fun i => (C.obj r).neg ((C.obj r).add (ψ.val i) ((C.obj r).neg (φ.val i)))) :=
          formCoboundary_neg C r _ hRel
        have hSum := formCoboundary_add C r _ _ hAct hNegRel
        have hEq : (fun i => (C.obj r).add
              (repActForm C ρ r a (pullForm C r a (fun j => (C.obj r).add (ψ.val j) ((C.obj r).neg (φ.val j)))) i)
              ((C.obj r).neg ((C.obj r).add (ψ.val i) ((C.obj r).neg (φ.val i))))) =
            fun i => (C.obj r).add (repActForm C ρ r a (pullForm C r a ψ.val) i) ((C.obj r).neg (ψ.val i)) := by
          funext i
          rw [pullForm_add, pullForm_neg, repActForm_add, repActForm_neg]
          dsimp only
          have hFix : repActForm C ρ r a (pullForm C r a φ.val) i = φ.val i := by
            rw [φ.property.1 a, ← repActForm_mul, G.mul_inv, repActForm_one]
          rw [hFix, mod_neg_add, mod_neg_neg, (C.obj r).add_comm ((C.obj r).neg (ψ.val i)) (φ.val i)]
          exact mod_sub_add_sub (C.obj r) (repActForm C ρ r a (pullForm C r a ψ.val) i) (φ.val i) (ψ.val i)
        rw [← hEq]
        exact hSum⟩)
      (fun φ1 φ2 h12 => by
        apply Subtype.ext
        apply Quot.sound
        cases r with
        | zero => exact h12
        | succ r' =>
          rcases h12 with ⟨ψ, _, hψ⟩
          exact ⟨ψ, hψ⟩)
  let reynoldsQuot : FormCohom C (n := n) r → PseudoCohom C ρ r :=
    Quot.lift
      (fun φ => Quot.mk (PseudoCohomRel C ρ r)
        ⟨reynoldsForm C ρ r invM φ.val,
         reynoldsForm_isPseudoTensorial C ρ r invM φ.val,
         reynoldsForm_cocycle C ρ r invM φ.val φ.property⟩)
      (fun φ1 φ2 h12 => by
        apply Quot.sound
        have hCob := reynoldsForm_coboundary C ρ r invM _ h12
        have hEq : reynoldsForm C ρ r invM (fun i => (C.obj r).add (φ1.val i) ((C.obj r).neg (φ2.val i))) =
            fun i => (C.obj r).add (reynoldsForm C ρ r invM φ1.val i)
                                   ((C.obj r).neg (reynoldsForm C ρ r invM φ2.val i)) := by
          rw [reynoldsForm_add, reynoldsForm_neg]
        unfold PseudoCohomRel
        rw [← hEq]
        exact hCob)
  let ofInv : { cls : FormCohom C (n := n) r // IsCohomGInv C ρ r cls } → PseudoCohom C ρ r :=
    fun y => reynoldsQuot y.val
  refine ⟨toInv, ofInv, ?_, ?_, fun _ => rfl⟩
  · intro x
    refine Quot.ind (β := fun x => ofInv (toInv x) = x) (fun φ => ?_) x
    have hEq : (⟨reynoldsForm C ρ r invM φ.val,
                 reynoldsForm_isPseudoTensorial C ρ r invM φ.val,
                 reynoldsForm_cocycle C ρ r invM φ.val φ.property.2⟩ :
                 { φ : Fin n → (C.obj r).carrier // IsPseudoTensorial C ρ r φ ∧ IsFormCocycle C r φ }) = φ :=
      Subtype.ext (reynoldsForm_of_pseudo C ρ r invM hInv φ.val φ.property.1)
    change Quot.mk (PseudoCohomRel C ρ r) _ = Quot.mk (PseudoCohomRel C ρ r) φ
    rw [hEq]
  · rintro ⟨cls, hcls⟩
    revert hcls
    refine Quot.ind (β := fun cls => ∀ hcls : IsCohomGInv C ρ r cls, toInv (ofInv ⟨cls, hcls⟩) = ⟨cls, hcls⟩) (fun φ hcls => ?_) cls
    apply Subtype.ext
    change Quot.mk (FormCohomRel C (n := n) r) ⟨reynoldsForm C ρ r invM φ.val, _⟩ =
           Quot.mk (FormCohomRel C (n := n) r) φ
    apply Quot.sound
    have hDiff : (fun i => (C.obj r).add (reynoldsForm C ρ r invM φ.val i) ((C.obj r).neg (φ.val i))) =
        fun i => (C.obj r).smul invM (modSumFin (C.obj r) m
          (fun a => (C.obj r).add (repActForm C ρ r a (pullForm C r a φ.val) i) ((C.obj r).neg (φ.val i)))) := by
      funext i
      simp only [reynoldsForm]
      rw [modSumFin_add, modSumFin_const, mod_smul_neg, (C.obj r).smul_add, mod_smul_neg,
          ← (C.obj r).mul_smul, hInv, (C.obj r).one_smul]
    unfold FormCohomRel
    rw [hDiff]
    cases r with
    | zero =>
      intro i
      have hTerm : ∀ a : Fin m,
          (C.obj 0).add (repActForm C ρ 0 a (pullForm C 0 a φ.val) i) ((C.obj 0).neg (φ.val i)) = (C.obj 0).zero :=
        fun a => hcls φ rfl a i
      dsimp only
      rw [modSumFin_congr (C.obj 0) _ (fun _ => (C.obj 0).zero) hTerm,
          modSumFin_zero, mod_smul_zero]
    | succ r' =>
      have hEx : ∀ a : Fin m, ∃ ψ : Fin n → (C.obj r').carrier,
          diffForm C r' ψ = fun i =>
            (C.obj (r' + 1)).add (repActForm C ρ (r' + 1) a (pullForm C (r' + 1) a φ.val) i)
                                 ((C.obj (r' + 1)).neg (φ.val i)) :=
        fun a => hcls φ rfl a
      rcases fin_choice hEx with ⟨ψ, hψ⟩
      refine ⟨fun i => (C.obj r').smul invM (modSumFin (C.obj r') m (fun a => ψ a i)), ?_⟩
      funext i
      simp only [diffForm]
      rw [C.d_smul, modSumFin_map_add (C.d r') (cochain_d_zero C r') (C.d_add r')]
      apply congrArg ((C.obj (r' + 1)).smul invM)
      apply modSumFin_congr
      intro a
      exact congrFun (hψ a) i

/-! ### Part 2: Vanishing Theorem for Trivial `G`-Action on Cohomology & `V^G = 0` -/

private theorem reynoldsMat_zero {m n : Nat} {G : FinGrp m} {K : CRing}
    (invM : K.carrier) (ρ : GRep G K n) (hNoFix : HasNoFixedVectors ρ)
    (i j : Fin n) :
    K.mul invM (ringSumFin K m (fun a => ρ.mat a i j)) = K.zero := by
  let v : Fin n → K.carrier := fun k => K.mul invM (ringSumFin K m (fun a => ρ.mat a k j))
  have hv : ∀ b : Fin m, ∀ k : Fin n, ringSumFin K n (fun t => K.mul (ρ.mat b k t) (v t)) = v k := by
    intro b k
    simp only [v]
    have h1 : ringSumFin K n (fun t => K.mul (ρ.mat b k t) (K.mul invM (ringSumFin K m (fun a => ρ.mat a t j)))) =
        K.mul invM (ringSumFin K m (fun a =>
          ringSumFin K n (fun t => K.mul (ρ.mat b k t) (ρ.mat a t j)))) := by
      have hPush : ringSumFin K n (fun t => K.mul (ρ.mat b k t) (K.mul invM (ringSumFin K m (fun a => ρ.mat a t j)))) =
          ringSumFin K n (fun t => ringSumFin K m (fun a => K.mul invM (K.mul (ρ.mat b k t) (ρ.mat a t j)))) := by
        apply ringSumFin_congr
        intro t
        rw [ringSumFin_mul_left, ringSumFin_mul_left]
        apply ringSumFin_congr
        intro a
        rw [← K.mul_assoc, K.mul_comm (ρ.mat b k t) invM, K.mul_assoc]
      rw [hPush, ringSumFin_comm, ringSumFin_mul_left]
      apply ringSumFin_congr
      intro a
      exact (ringSumFin_mul_left K invM (fun t => K.mul (ρ.mat b k t) (ρ.mat a t j))).symm
    rw [h1]
    apply congrArg (K.mul invM)
    have h2 : ringSumFin K m (fun a => ringSumFin K n (fun t => K.mul (ρ.mat b k t) (ρ.mat a t j))) =
        ringSumFin K m (fun a => ρ.mat (G.mul b a) k j) := by
      apply ringSumFin_congr
      intro a
      exact (ρ.mat_mul b a k j).symm
    rw [h2]
    exact ringSumFin_bijection K (fun a => G.mul b a) (fun c => G.mul (G.inv b) c)
      (fun c => by rw [← G.mul_assoc, G.mul_inv, G.one_mul])
      (fun a => by rw [← G.mul_assoc, G.inv_mul, G.one_mul])
      (fun c => ρ.mat c k j)
  exact hNoFix v hv i

private theorem avg_repActForm_zero {m n : Nat} {G : FinGrp m} {K : CRing}
    (invM : K.carrier) (C : GCochain G K) (ρ : GRep G K n) (r : Nat)
    (hNoFix : HasNoFixedVectors ρ) (φ : Fin n → (C.obj r).carrier) (i : Fin n) :
    (C.obj r).smul invM (modSumFin (C.obj r) m (fun a => repActForm C ρ r a φ i)) = (C.obj r).zero := by
  simp only [repActForm]
  rw [modSumFin_comm, modSumFin_smul]
  rw [modSumFin_congr (C.obj r) _ (fun _ => (C.obj r).zero)]
  · exact modSumFin_zero (C.obj r) n
  · intro j
    rw [← modSumFin_smul_right, ← (C.obj r).mul_smul,
        reynoldsMat_zero invM ρ hNoFix i j, mod_zero_smul]

theorem part2 {m n : Nat} (G : FinGrp m) (K : CRing) (invM : K.carrier)
    (hInv : K.mul invM (natCast K m) = K.one)
    (C : GCochain G K) (ρ : GRep G K n) (r : Nat)
    (hTriv : ActsTriviallyOnCohom C r) (hNoFix : HasNoFixedVectors ρ)
    (φ : Fin n → (C.obj r).carrier)
    (hPseudo : IsPseudoTensorial C ρ r φ) (hCoc : IsFormCocycle C r φ) :
    IsPseudoCoboundary C ρ r φ := by
  cases r with
  | zero =>
    intro i
    have hPullFix : ∀ a : Fin m, pullForm C 0 a φ = φ := by
      intro a
      funext j
      exact hTriv (φ j) (hCoc j) a
    have hEq : φ i = (C.obj 0).smul invM (modSumFin (C.obj 0) m (fun a => repActForm C ρ 0 a φ i)) := by
      have hRey := congrFun (reynoldsForm_of_pseudo C ρ 0 invM hInv φ hPseudo) i
      rw [← hRey]
      simp only [reynoldsForm]
      apply congrArg ((C.obj 0).smul invM)
      apply modSumFin_congr
      intro a
      rw [hPullFix a]
    rw [hEq, avg_repActForm_zero invM C ρ 0 hNoFix φ i]
  | succ r' =>
    have hEx1 : ∀ a : Fin m, ∃ βa : Fin n → (C.obj r').carrier,
        diffForm C r' βa = fun j =>
          (C.obj (r' + 1)).add (pullForm C (r' + 1) a φ j) ((C.obj (r' + 1)).neg (φ j)) := by
      intro a
      have hExJ : ∀ j : Fin n, ∃ x : (C.obj r').carrier,
          C.d r' x = (C.obj (r' + 1)).add (pullForm C (r' + 1) a φ j) ((C.obj (r' + 1)).neg (φ j)) :=
        fun j => hTriv (φ j) (hCoc j) a
      rcases fin_choice hExJ with ⟨βa, hβa⟩
      exact ⟨βa, funext hβa⟩
    rcases fin_choice hEx1 with ⟨β, hβ⟩
    let ψ0 : Fin n → (C.obj r').carrier :=
      fun i => (C.obj r').smul invM (modSumFin (C.obj r') m (fun a => repActForm C ρ r' a (β a) i))
    have hDiff0 : diffForm C r' ψ0 = φ := by
      funext i
      simp only [diffForm, ψ0]
      rw [C.d_smul, modSumFin_map_add (C.d r') (cochain_d_zero C r') (C.d_add r')]
      have hInner : modSumFin (C.obj (r' + 1)) m (fun a => C.d r' (repActForm C ρ r' a (β a) i)) =
          modSumFin (C.obj (r' + 1)) m (fun a =>
            (C.obj (r' + 1)).add (repActForm C ρ (r' + 1) a (pullForm C (r' + 1) a φ) i)
                                 ((C.obj (r' + 1)).neg (repActForm C ρ (r' + 1) a φ i))) := by
        apply modSumFin_congr
        intro a
        change diffForm C r' (repActForm C ρ r' a (β a)) i = _
        rw [diffForm_repActForm, hβ a, repActForm_add, repActForm_neg]
      rw [hInner, modSumFin_add, modSumFin_neg, (C.obj (r' + 1)).smul_add, mod_smul_neg,
          avg_repActForm_zero invM C ρ (r' + 1) hNoFix φ i, mod_neg_zero, mod_add_zero]
      exact congrFun (reynoldsForm_of_pseudo C ρ (r' + 1) invM hInv φ hPseudo) i
    refine ⟨reynoldsForm C ρ r' invM ψ0, reynoldsForm_isPseudoTensorial C ρ r' invM ψ0, ?_⟩
    rw [diffForm_reynoldsForm, hDiff0, reynoldsForm_of_pseudo C ρ (r' + 1) invM hInv φ hPseudo]

/-! ### Part 3: Concrete Antipodal `S^2 → RP^2` Complex over `F_3` -/

private def f3Add (a b : Fin 3) : Fin 3 := ⟨(a.val + b.val) % 3, Nat.mod_lt _ (by decide)⟩
private def f3Neg (a : Fin 3) : Fin 3 := ⟨(3 - a.val) % 3, Nat.mod_lt _ (by decide)⟩
private def f3Mul (a b : Fin 3) : Fin 3 := ⟨(a.val * b.val) % 3, Nat.mod_lt _ (by decide)⟩

private theorem f3_pair_eq {x y : Fin 3 × Fin 3} (h1 : x.1 = y.1) (h2 : x.2 = y.2) : x = y :=
  Prod.ext h1 h2

private def f3PairMod : KMod f3Ring where
  carrier := Fin 3 × Fin 3
  zero := (⟨0, by decide⟩, ⟨0, by decide⟩)
  add := fun x y => (f3Add x.1 y.1, f3Add x.2 y.2)
  neg := fun x => (f3Neg x.1, f3Neg x.2)
  smul := fun r x => (f3Mul r x.1, f3Mul r x.2)
  add_assoc := fun x y z => f3_pair_eq (f3Ring.add_assoc x.1 y.1 z.1) (f3Ring.add_assoc x.2 y.2 z.2)
  add_comm := fun x y => f3_pair_eq (f3Ring.add_comm x.1 y.1) (f3Ring.add_comm x.2 y.2)
  zero_add := fun x => f3_pair_eq (f3Ring.zero_add x.1) (f3Ring.zero_add x.2)
  add_left_neg := fun x => f3_pair_eq (f3Ring.add_left_neg x.1) (f3Ring.add_left_neg x.2)
  one_smul := fun x => f3_pair_eq (f3Ring.one_mul x.1) (f3Ring.one_mul x.2)
  mul_smul := fun r s x => f3_pair_eq (f3Ring.mul_assoc r s x.1) (f3Ring.mul_assoc r s x.2)
  smul_add := fun r x y => f3_pair_eq (f3Ring.left_distrib r x.1 y.1) (f3Ring.left_distrib r x.2 y.2)
  add_smul := fun r s x => f3_pair_eq (ring_right_distrib f3Ring r s x.1) (ring_right_distrib f3Ring r s x.2)

private def f3UnitMod : KMod f3Ring where
  carrier := Unit
  zero := ()
  add := fun _ _ => ()
  neg := fun _ => ()
  smul := fun _ _ => ()
  add_assoc := fun _ _ _ => rfl
  add_comm := fun _ _ => rfl
  zero_add := fun _ => rfl
  add_left_neg := fun _ => rfl
  one_smul := fun _ => rfl
  mul_smul := fun _ _ _ => rfl
  smul_add := fun _ _ _ => rfl
  add_smul := fun _ _ _ => rfl

private def s2SwapGMod : GMod c2Grp f3Ring f3PairMod where
  act := fun g x => if g.val = 0 then x else (x.2, x.1)
  one_act := fun _ => rfl
  mul_act := fun a b x => by
    have h : ∀ (a b : Fin 2) (x1 x2 : Fin 3),
        (if (c2Grp.mul a b).val = 0 then (x1, x2) else (x2, x1)) =
        (if a.val = 0 then (if b.val = 0 then (x1, x2) else (x2, x1))
         else ((if b.val = 0 then (x1, x2) else (x2, x1)).2,
               (if b.val = 0 then (x1, x2) else (x2, x1)).1)) := by decide
    exact h a b x.1 x.2
  act_add := fun a x y => by
    have h : ∀ (a : Fin 2) (x1 x2 y1 y2 : Fin 3),
        (if a.val = 0 then (f3Add x1 y1, f3Add x2 y2) else (f3Add x2 y2, f3Add x1 y1)) =
        (f3Add (if a.val = 0 then x1 else x2) (if a.val = 0 then y1 else y2),
         f3Add (if a.val = 0 then x2 else x1) (if a.val = 0 then y2 else y1)) := by decide
    rcases a with ⟨av, hav⟩
    match av with
    | 0 => rfl
    | 1 => exact h ⟨1, by decide⟩ x.1 x.2 y.1 y.2
    | _ + 2 => exact False.elim (Nat.not_lt_zero _ (Nat.lt_of_succ_lt_succ (Nat.lt_of_succ_lt_succ hav)))
  act_smul := fun a r x => by
    rcases a with ⟨av, hav⟩
    match av with
    | 0 => rfl
    | 1 => rfl
    | _ + 2 => exact False.elim (Nat.not_lt_zero _ (Nat.lt_of_succ_lt_succ (Nat.lt_of_succ_lt_succ hav)))

private def s2AntiGMod : GMod c2Grp f3Ring f3PairMod where
  act := fun g x => if g.val = 0 then x else (f3Neg x.2, f3Neg x.1)
  one_act := fun _ => rfl
  mul_act := fun a b x => by
    have h : ∀ (a b : Fin 2) (x1 x2 : Fin 3),
        (if (c2Grp.mul a b).val = 0 then (x1, x2) else (f3Neg x2, f3Neg x1)) =
        (if a.val = 0 then (if b.val = 0 then (x1, x2) else (f3Neg x2, f3Neg x1))
         else (f3Neg (if b.val = 0 then (x1, x2) else (f3Neg x2, f3Neg x1)).2,
               f3Neg (if b.val = 0 then (x1, x2) else (f3Neg x2, f3Neg x1)).1)) := by
      decide
    exact h a b x.1 x.2
  act_add := fun a x y => by
    have hNegAdd : ∀ u v : Fin 3, f3Neg (f3Add u v) = f3Add (f3Neg u) (f3Neg v) := by decide
    rcases a with ⟨av, hav⟩
    match av with
    | 0 => rfl
    | 1 => exact f3_pair_eq (hNegAdd x.2 y.2) (hNegAdd x.1 y.1)
    | _ + 2 => exact False.elim (Nat.not_lt_zero _ (Nat.lt_of_succ_lt_succ (Nat.lt_of_succ_lt_succ hav)))
  act_smul := fun a r x => by
    have hNegMul : ∀ r u : Fin 3, f3Neg (f3Mul r u) = f3Mul r (f3Neg u) := by decide
    rcases a with ⟨av, hav⟩
    match av with
    | 0 => rfl
    | 1 => exact f3_pair_eq (hNegMul r x.2) (hNegMul r x.1)
    | _ + 2 => exact False.elim (Nat.not_lt_zero _ (Nat.lt_of_succ_lt_succ (Nat.lt_of_succ_lt_succ hav)))

private def s2UnitGMod : GMod c2Grp f3Ring f3UnitMod where
  act := fun _ _ => ()
  one_act := fun _ => rfl
  mul_act := fun _ _ _ => rfl
  act_add := fun _ _ _ => rfl
  act_smul := fun _ _ _ => rfl

private def s2Obj : Nat → KMod f3Ring
  | 0 => f3PairMod
  | 1 => f3PairMod
  | 2 => f3PairMod
  | _ + 3 => f3UnitMod

private def s2Diff : ∀ r, (s2Obj r).carrier → (s2Obj (r + 1)).carrier
  | 0, x => (f3Add x.2 (f3Neg x.1), f3Add x.1 (f3Neg x.2))
  | 1, x => (f3Add x.1 x.2, f3Neg (f3Add x.1 x.2))
  | 2, _ => ()
  | _ + 3, _ => ()

private def s2GAct : ∀ r, GMod c2Grp f3Ring (s2Obj r)
  | 0 => s2SwapGMod
  | 1 => s2SwapGMod
  | 2 => s2AntiGMod
  | _ + 3 => s2UnitGMod

private def s2Complex : GCochain c2Grp f3Ring where
  obj := s2Obj
  d := s2Diff
  d_add := fun r =>
    match r with
    | 0 => fun x y => by
      have h : ∀ x1 x2 y1 y2 : Fin 3,
          (f3Add (f3Add x2 y2) (f3Neg (f3Add x1 y1)), f3Add (f3Add x1 y1) (f3Neg (f3Add x2 y2))) =
          (f3Add (f3Add x2 (f3Neg x1)) (f3Add y2 (f3Neg y1)),
           f3Add (f3Add x1 (f3Neg x2)) (f3Add y1 (f3Neg y2))) := by decide
      exact h x.1 x.2 y.1 y.2
    | 1 => fun x y => by
      have h : ∀ x1 x2 y1 y2 : Fin 3,
          (f3Add (f3Add x1 y1) (f3Add x2 y2), f3Neg (f3Add (f3Add x1 y1) (f3Add x2 y2))) =
          (f3Add (f3Add x1 x2) (f3Add y1 y2),
           f3Add (f3Neg (f3Add x1 x2)) (f3Neg (f3Add y1 y2))) := by decide
      exact h x.1 x.2 y.1 y.2
    | 2 => fun _ _ => rfl
    | _ + 3 => fun _ _ => rfl
  d_smul := fun r =>
    match r with
    | 0 => fun c x => by
      have h : ∀ c x1 x2 : Fin 3,
          (f3Add (f3Mul c x2) (f3Neg (f3Mul c x1)), f3Add (f3Mul c x1) (f3Neg (f3Mul c x2))) =
          (f3Mul c (f3Add x2 (f3Neg x1)), f3Mul c (f3Add x1 (f3Neg x2))) := by decide
      exact h c x.1 x.2
    | 1 => fun c x => by
      have h : ∀ c x1 x2 : Fin 3,
          (f3Add (f3Mul c x1) (f3Mul c x2), f3Neg (f3Add (f3Mul c x1) (f3Mul c x2))) =
          (f3Mul c (f3Add x1 x2), f3Mul c (f3Neg (f3Add x1 x2))) := by decide
      exact h c x.1 x.2
    | 2 => fun _ _ => rfl
    | _ + 3 => fun _ _ => rfl
  d_comp := fun r =>
    match r with
    | 0 => fun x => by
      have h : ∀ x1 x2 : Fin 3,
          (f3Add (f3Add x2 (f3Neg x1)) (f3Add x1 (f3Neg x2)),
           f3Neg (f3Add (f3Add x2 (f3Neg x1)) (f3Add x1 (f3Neg x2)))) =
          (⟨0, by decide⟩, ⟨0, by decide⟩) := by decide
      exact h x.1 x.2
    | 1 => fun _ => rfl
    | 2 => fun _ => rfl
    | _ + 3 => fun _ => rfl
  gAct := s2GAct
  d_equiv := fun r =>
    match r with
    | 0 => fun a x => by
      rcases a with ⟨av, hav⟩
      match av with
      | 0 => rfl
      | 1 => rfl
      | _ + 2 => exact False.elim (Nat.not_lt_zero _ (Nat.lt_of_succ_lt_succ (Nat.lt_of_succ_lt_succ hav)))
    | 1 => fun a x => by
      have h : ∀ x1 x2 : Fin 3,
          (f3Add x2 x1, f3Neg (f3Add x2 x1)) =
          (f3Neg (f3Neg (f3Add x1 x2)), f3Neg (f3Add x1 x2)) := by decide
      rcases a with ⟨av, hav⟩
      match av with
      | 0 => rfl
      | 1 => exact h x.1 x.2
      | _ + 2 => exact False.elim (Nat.not_lt_zero _ (Nat.lt_of_succ_lt_succ (Nat.lt_of_succ_lt_succ hav)))
    | 2 => fun _ _ => rfl
    | _ + 3 => fun _ _ => rfl

private theorem sgn_no_fixed_f3 : HasNoFixedVectors (c2SgnRep f3Ring) := by
  intro v hv i
  have hi : i = ⟨0, by decide⟩ := Fin.ext (Nat.lt_one_iff.mp i.isLt)
  rw [hi]
  have h1 := hv ⟨1, by decide⟩ ⟨0, by decide⟩
  change f3Add ⟨0, by decide⟩ (f3Mul (f3Neg ⟨1, by decide⟩) (v ⟨0, by decide⟩)) = v ⟨0, by decide⟩ at h1
  have hCheck : ∀ x : Fin 3,
      f3Add ⟨0, by decide⟩ (f3Mul (f3Neg ⟨1, by decide⟩) x) = x → x = ⟨0, by decide⟩ := by
    decide
  exact hCheck (v ⟨0, by decide⟩) h1

theorem part3 :
    ∃ C : GCochain c2Grp f3Ring,
      HasNoFixedVectors (c2SgnRep f3Ring) ∧
      (∀ φ : Fin 1 → (C.obj 2).carrier,
         IsPseudoTensorial C (c2TrivRep f3Ring) 2 φ →
         IsFormCocycle C 2 φ →
         IsPseudoCoboundary C (c2TrivRep f3Ring) 2 φ) ∧
      (∃ φ : Fin 1 → (C.obj 2).carrier,
         IsPseudoTensorial C (c2SgnRep f3Ring) 2 φ ∧
         IsFormCocycle C 2 φ ∧
         ¬ IsPseudoCoboundary C (c2SgnRep f3Ring) 2 φ) := by
  refine ⟨s2Complex, sgn_no_fixed_f3, ?_, ?_⟩
  · intro φ hPseudo _
    have h1 := congrFun (hPseudo ⟨1, by decide⟩) ⟨0, by decide⟩
    change (f3Neg (φ ⟨0, by decide⟩).2, f3Neg (φ ⟨0, by decide⟩).1) =
      (f3Add ⟨0, by decide⟩ (f3Mul ⟨1, by decide⟩ (φ ⟨0, by decide⟩).1),
       f3Add ⟨0, by decide⟩ (f3Mul ⟨1, by decide⟩ (φ ⟨0, by decide⟩).2)) at h1
    let a : Fin 3 := (φ ⟨0, by decide⟩).1
    let two : Fin 3 := ⟨2, by decide⟩
    let ψ : Fin 1 → (s2Complex.obj 1).carrier := fun _ => (f3Mul two a, f3Mul two a)
    refine ⟨ψ, ?_, ?_⟩
    · intro g
      funext i
      have hi : i = ⟨0, by decide⟩ := Fin.ext (Nat.lt_one_iff.mp i.isLt)
      rw [hi]
      have hCheck : ∀ x : Fin 3,
          (f3Mul two x, f3Mul two x) =
          (f3Add ⟨0, by decide⟩ (f3Mul ⟨1, by decide⟩ (f3Mul two x)),
           f3Add ⟨0, by decide⟩ (f3Mul ⟨1, by decide⟩ (f3Mul two x))) := by decide
      rcases g with ⟨gv, hgv⟩
      match gv with
      | 0 => exact hCheck a
      | 1 => exact hCheck a
      | _ + 2 => exact False.elim (Nat.not_lt_zero _ (Nat.lt_of_succ_lt_succ (Nat.lt_of_succ_lt_succ hgv)))
    · funext i
      have hi : i = ⟨0, by decide⟩ := Fin.ext (Nat.lt_one_iff.mp i.isLt)
      rw [hi]
      have hCheck : ∀ p1 p2 : Fin 3,
          (f3Neg p2, f3Neg p1) =
            (f3Add ⟨0, by decide⟩ (f3Mul ⟨1, by decide⟩ p1),
             f3Add ⟨0, by decide⟩ (f3Mul ⟨1, by decide⟩ p2)) →
          (f3Add (f3Mul two p1) (f3Mul two p1),
           f3Neg (f3Add (f3Mul two p1) (f3Mul two p1))) = (p1, p2) := by
        decide
      exact hCheck (φ ⟨0, by decide⟩).1 (φ ⟨0, by decide⟩).2 h1
  · let ω : Fin 1 → (s2Complex.obj 2).carrier := fun _ => (⟨1, by decide⟩, ⟨1, by decide⟩)
    refine ⟨ω, ?_, fun _ => rfl, ?_⟩
    · intro g
      funext i
      have hi : i = ⟨0, by decide⟩ := Fin.ext (Nat.lt_one_iff.mp i.isLt)
      rw [hi]
      let f0 : Fin 3 := ⟨0, by decide⟩
      let f1 : Fin 3 := ⟨1, by decide⟩
      rcases g with ⟨gv, hgv⟩
      match gv with
      | 0 =>
        have h0 : (f1, f1) = (f3Add f0 (f3Mul f1 f1), f3Add f0 (f3Mul f1 f1)) := by decide
        exact h0
      | 1 =>
        have h1 : (f3Neg f1, f3Neg f1) =
            (f3Add f0 (f3Mul (f3Neg f1) f1), f3Add f0 (f3Mul (f3Neg f1) f1)) := by decide
        exact h1
      | _ + 2 => exact False.elim (Nat.not_lt_zero _ (Nat.lt_of_succ_lt_succ (Nat.lt_of_succ_lt_succ hgv)))
    · rintro ⟨ψ, _, hψ⟩
      have h0 := congrFun hψ ⟨0, by decide⟩
      change (f3Add (ψ ⟨0, by decide⟩).1 (ψ ⟨0, by decide⟩).2,
              f3Neg (f3Add (ψ ⟨0, by decide⟩).1 (ψ ⟨0, by decide⟩).2)) =
             (⟨1, by decide⟩, ⟨1, by decide⟩) at h0
      have hNo : ∀ p1 p2 : Fin 3,
          (f3Add p1 p2, f3Neg (f3Add p1 p2)) ≠ (⟨1, by decide⟩, ⟨1, by decide⟩) := by
        decide
      exact hNo (ψ ⟨0, by decide⟩).1 (ψ ⟨0, by decide⟩).2 h0

end OMA.S_mo_351079

theorem OMA.solution : type_of% @OMA.S_mo_351079.main :=
  ⟨fun G K C ρ r φ h => OMA.S_mo_351079.part1a G K C ρ r φ h,
   fun G K invM hInv C ρ r => OMA.S_mo_351079.part1b G K invM hInv C ρ r,
   fun G K invM hInv C ρ r hT hN φ hP hC => OMA.S_mo_351079.part2 G K invM hInv C ρ r hT hN φ hP hC,
   OMA.S_mo_351079.part3⟩
