import OMAStatements.S_mo_390211

open scoped TensorProduct
open OMA.S_mo_390211

namespace OMA.P_mo_390211

/-!
# Proof of mo-390211: Homotopy Coherent G-Action on Tensor Product of Complexes

We construct the induced homotopy coherent G-action on C₁ ⊗_k C₂ via the Serre cubical diagonal:
for each n >= 0 and g : Fin (n + 1) -> G,
  H_n(g) = sum_{b : Fin n -> Bool} (-1)^{inv(b)} L(b, g) ⊗ R(b, g)
where L(b, g) merges consecutive group elements at positions with b_i = false, and R(b, g)
splits into a composition of blocks at positions with b_i = true.
-/

-- ============================================================================
-- Section 1: Basic EndMap, signPow, castObj, and diffEnd algebra
-- ============================================================================

private theorem signPow_zero : signPow 0 = 1 := rfl

private theorem signPow_succ (n : Nat) : signPow (n + 1) = -signPow n := by
  unfold signPow; omega

private theorem signPow_add (a b : Nat) : signPow (a + b) = signPow a * signPow b := by
  unfold signPow; split_ifs <;> omega

private theorem signPow_mul_self (a : Nat) : signPow a * signPow a = 1 := by
  unfold signPow; split_ifs <;> decide

private theorem signPow_mod_two {a b : Nat} (h : a % 2 = b % 2) : signPow a = signPow b := by
  unfold signPow; rw [h]

private theorem castObj_refl {k : Type} [CommRing k] (C : NonNegChainComplex k) (m : Nat)
    (x : C.obj m) : castObj C rfl x = x := rfl

private theorem castObj_trans {k : Type} [CommRing k] (C : NonNegChainComplex k) {a b c : Nat}
    (h1 : a = b) (h2 : b = c) (x : C.obj a) :
    castObj C h2 (castObj C h1 x) = castObj C (h1.trans h2) x := by
  subst h1; subst h2; rfl

private theorem castObj_d {k : Type} [CommRing k] (C : NonNegChainComplex k) {a b : Nat}
    (h1 : a = b) (h2 : a + 1 = b + 1) (x : C.obj (a + 1)) :
    castObj C h1 (C.d a x) = C.d b (castObj C h2 x) := by
  subst h1; rfl

private theorem endMap_ext {k : Type} [CommRing k] {C : NonNegChainComplex k} {r : Nat}
    {f g : EndMap C r} (h : ∀ m x, f m x = g m x) : f = g := by
  funext m; ext x; exact h m x

private theorem zeroEnd_apply {k : Type} [CommRing k] (C : NonNegChainComplex k) (r m : Nat)
    (x : C.obj m) : zeroEnd C r m x = 0 := rfl

private theorem addEnd_apply {k : Type} [CommRing k] {C : NonNegChainComplex k} {r : Nat}
    (f g : EndMap C r) (m : Nat) (x : C.obj m) : addEnd f g m x = f m x + g m x := rfl

private theorem negEnd_apply {k : Type} [CommRing k] {C : NonNegChainComplex k} {r : Nat}
    (f : EndMap C r) (m : Nat) (x : C.obj m) : negEnd f m x = -(f m x) := rfl

private theorem subEnd_apply {k : Type} [CommRing k] {C : NonNegChainComplex k} {r : Nat}
    (f g : EndMap C r) (m : Nat) (x : C.obj m) : subEnd f g m x = f m x - g m x := by
  change f m x + -(g m x) = f m x - g m x
  rw [sub_eq_add_neg]

private theorem zsmulEnd_apply {k : Type} [CommRing k] {C : NonNegChainComplex k} {r : Nat}
    (c : Int) (f : EndMap C r) (m : Nat) (x : C.obj m) : zsmulEnd c f m x = c • f m x := rfl

private theorem idEnd_apply {k : Type} [CommRing k] (C : NonNegChainComplex k) (m : Nat)
    (x : C.obj m) : idEnd C m x = x := rfl

private theorem compEnd_apply {k : Type} [CommRing k] {C : NonNegChainComplex k} {r s : Nat}
    (f : EndMap C r) (g : EndMap C s) (m : Nat) (x : C.obj m) :
    compEnd f g m x = castObj C (by omega : (m + s) + r = m + (r + s)) (f (m + s) (g m x)) := rfl

private theorem castEnd_rfl {k : Type} [CommRing k] {C : NonNegChainComplex k} {r : Nat}
    (f : EndMap C r) : castEnd rfl f = f := rfl

private theorem castEnd_trans {k : Type} [CommRing k] {C : NonNegChainComplex k} {r₁ r₂ r₃ : Nat}
    (h1 : r₁ = r₂) (h2 : r₂ = r₃) (f : EndMap C r₁) :
    castEnd h2 (castEnd h1 f) = castEnd (h1.trans h2) f := by
  subst h1; subst h2; rfl

private theorem castEnd_apply {k : Type} [CommRing k] {C : NonNegChainComplex k} {r₁ r₂ : Nat}
    (h : r₁ = r₂) (f : EndMap C r₁) (m : Nat) (x : C.obj m) :
    castEnd h f m x = castObj C (by omega : m + r₁ = m + r₂) (f m x) := by
  subst h; rfl

private theorem addEnd_zero_left {k : Type} [CommRing k] {C : NonNegChainComplex k} {r : Nat}
    (f : EndMap C r) : addEnd (zeroEnd C r) f = f :=
  endMap_ext fun m x => zero_add (f m x)

private theorem addEnd_zero_right {k : Type} [CommRing k] {C : NonNegChainComplex k} {r : Nat}
    (f : EndMap C r) : addEnd f (zeroEnd C r) = f :=
  endMap_ext fun m x => add_zero (f m x)

private theorem addEnd_comm {k : Type} [CommRing k] {C : NonNegChainComplex k} {r : Nat}
    (f g : EndMap C r) : addEnd f g = addEnd g f :=
  endMap_ext fun m x => add_comm (f m x) (g m x)

private theorem addEnd_assoc {k : Type} [CommRing k] {C : NonNegChainComplex k} {r : Nat}
    (f g h : EndMap C r) : addEnd (addEnd f g) h = addEnd f (addEnd g h) :=
  endMap_ext fun m x => add_assoc (f m x) (g m x) (h m x)

private theorem addEnd_neg_cancel {k : Type} [CommRing k] {C : NonNegChainComplex k} {r : Nat}
    (f : EndMap C r) : addEnd f (negEnd f) = zeroEnd C r :=
  endMap_ext fun m x => add_neg_cancel (f m x)

private theorem zsmulEnd_one {k : Type} [CommRing k] {C : NonNegChainComplex k} {r : Nat}
    (f : EndMap C r) : zsmulEnd 1 f = f :=
  endMap_ext fun m x => one_zsmul (f m x)

private theorem zsmulEnd_neg_one {k : Type} [CommRing k] {C : NonNegChainComplex k} {r : Nat}
    (f : EndMap C r) : zsmulEnd (-1) f = negEnd f :=
  endMap_ext fun m x => neg_one_zsmul (f m x)

private theorem zsmulEnd_zero {k : Type} [CommRing k] {C : NonNegChainComplex k} {r : Nat}
    (c : Int) : zsmulEnd c (zeroEnd C r) = zeroEnd C r :=
  endMap_ext fun _ _ => smul_zero c

private theorem zsmulEnd_zsmulEnd {k : Type} [CommRing k] {C : NonNegChainComplex k} {r : Nat}
    (a b : Int) (f : EndMap C r) : zsmulEnd a (zsmulEnd b f) = zsmulEnd (a * b) f :=
  endMap_ext fun m x => (mul_zsmul (f m x) a b).symm

private theorem zsmulEnd_addEnd {k : Type} [CommRing k] {C : NonNegChainComplex k} {r : Nat}
    (c : Int) (f g : EndMap C r) : zsmulEnd c (addEnd f g) = addEnd (zsmulEnd c f) (zsmulEnd c g) :=
  endMap_ext fun m x => smul_add c (f m x) (g m x)

private theorem zsmulEnd_subEnd {k : Type} [CommRing k] {C : NonNegChainComplex k} {r : Nat}
    (c : Int) (f g : EndMap C r) : zsmulEnd c (subEnd f g) = subEnd (zsmulEnd c f) (zsmulEnd c g) :=
  endMap_ext fun m x => by simp only [zsmulEnd_apply, subEnd_apply, smul_sub]

private theorem castEnd_zero {k : Type} [CommRing k] {C : NonNegChainComplex k} {r₁ r₂ : Nat}
    (h : r₁ = r₂) : castEnd h (zeroEnd C r₁) = zeroEnd C r₂ := by
  subst h; rfl

private theorem castEnd_addEnd {k : Type} [CommRing k] {C : NonNegChainComplex k} {r₁ r₂ : Nat}
    (h : r₁ = r₂) (f g : EndMap C r₁) :
    castEnd h (addEnd f g) = addEnd (castEnd h f) (castEnd h g) := by
  subst h; rfl

private theorem castEnd_subEnd {k : Type} [CommRing k] {C : NonNegChainComplex k} {r₁ r₂ : Nat}
    (h : r₁ = r₂) (f g : EndMap C r₁) :
    castEnd h (subEnd f g) = subEnd (castEnd h f) (castEnd h g) := by
  subst h; rfl

private theorem castEnd_zsmulEnd {k : Type} [CommRing k] {C : NonNegChainComplex k} {r₁ r₂ : Nat}
    (h : r₁ = r₂) (c : Int) (f : EndMap C r₁) :
    castEnd h (zsmulEnd c f) = zsmulEnd c (castEnd h f) := by
  subst h; rfl

private theorem castEnd_sumFinEnd {k : Type} [CommRing k] {C : NonNegChainComplex k} {r₁ r₂ : Nat}
    (h : r₁ = r₂) (n : Nat) (f : Fin n → EndMap C r₁) :
    castEnd h (sumFinEnd n f) = sumFinEnd n (fun i => castEnd h (f i)) := by
  subst h; rfl

private theorem zsmulEnd_sumFinEnd {k : Type} [CommRing k] {C : NonNegChainComplex k} {r : Nat}
    (c : Int) : ∀ (n : Nat) (f : Fin n → EndMap C r),
    zsmulEnd c (sumFinEnd n f) = sumFinEnd n (fun i => zsmulEnd c (f i))
  | 0, _ => zsmulEnd_zero c
  | n + 1, f => by
    simp only [sumFinEnd, zsmulEnd_addEnd, zsmulEnd_sumFinEnd c n]

private theorem sumFinEnd_addEnd {k : Type} [CommRing k] {C : NonNegChainComplex k} {r : Nat} :
    ∀ (n : Nat) (f g : Fin n → EndMap C r),
    sumFinEnd n (fun i => addEnd (f i) (g i)) = addEnd (sumFinEnd n f) (sumFinEnd n g)
  | 0, _, _ => (addEnd_zero_left _).symm
  | n + 1, f, g => by
    simp only [sumFinEnd]
    rw [sumFinEnd_addEnd n (fun i => f i.succ) (fun i => g i.succ)]
    exact endMap_ext fun m x => by simp only [addEnd_apply]; abel

private theorem sumFinEnd_subEnd {k : Type} [CommRing k] {C : NonNegChainComplex k} {r : Nat} :
    ∀ (n : Nat) (f g : Fin n → EndMap C r),
    sumFinEnd n (fun i => subEnd (f i) (g i)) = subEnd (sumFinEnd n f) (sumFinEnd n g)
  | 0, _, _ => endMap_ext fun m x => by simp only [sumFinEnd, subEnd_apply, zeroEnd_apply, sub_zero]
  | n + 1, f, g => by
    simp only [sumFinEnd]
    rw [sumFinEnd_subEnd n (fun i => f i.succ) (fun i => g i.succ)]
    exact endMap_ext fun m x => by simp only [addEnd_apply, subEnd_apply]; abel

private theorem sumFinEnd_zero {k : Type} [CommRing k] {C : NonNegChainComplex k} {r : Nat} :
    ∀ (n : Nat), sumFinEnd n (fun _ : Fin n => zeroEnd C r) = zeroEnd C r
  | 0 => rfl
  | n + 1 => by simp only [sumFinEnd, sumFinEnd_zero n, addEnd_zero_left]

private theorem sumFinEnd_congr {k : Type} [CommRing k] {C : NonNegChainComplex k} {r : Nat}
    {n : Nat} {f g : Fin n → EndMap C r} (h : ∀ i, f i = g i) :
    sumFinEnd n f = sumFinEnd n g := by
  have : f = g := funext h
  rw [this]

private theorem sumFinEnd_eq_of_eq {k : Type} [CommRing k] {C : NonNegChainComplex k} {r m n : Nat}
    (h : m = n) (f : Fin m → EndMap C r) (g : Fin n → EndMap C r)
    (hfg : ∀ i : Fin m, f i = g ⟨i.1, by omega⟩) :
    sumFinEnd m f = sumFinEnd n g := by
  subst h; exact sumFinEnd_congr fun i => hfg i

private theorem sumFinEnd_append {k : Type} [CommRing k] {C : NonNegChainComplex k} {r : Nat} :
    ∀ (a b : Nat) (f : Fin (a + b) → EndMap C r),
    sumFinEnd (a + b) f =
      addEnd
        (sumFinEnd a (fun i => f ⟨i.1, by omega⟩))
        (sumFinEnd b (fun j => f ⟨a + j.1, by omega⟩))
  | 0, b, f => by
    simp only [sumFinEnd, addEnd_zero_left]
    exact sumFinEnd_eq_of_eq (Nat.zero_add b) f (fun j => f ⟨0 + j.1, by omega⟩)
      fun i => congrArg f (Fin.ext (by simp))
  | a + 1, b, f => by
    have hstep : sumFinEnd (a + 1 + b) f =
        addEnd (f ⟨0, by omega⟩) (sumFinEnd (a + b) (fun i => f ⟨i.1 + 1, by omega⟩)) := by
      have h1 : sumFinEnd (a + 1 + b) f = sumFinEnd ((a + b) + 1) (fun i => f ⟨i.1, by omega⟩) :=
        sumFinEnd_eq_of_eq (by omega) f _ fun _ => rfl
      rw [h1]
      rfl
    rw [hstep, sumFinEnd_append a b (fun i => f ⟨i.1 + 1, by omega⟩)]
    simp only [sumFinEnd, addEnd_assoc]
    congr 1; congr 1
    exact sumFinEnd_congr fun j => congrArg f (Fin.ext (by dsimp only; omega))

private theorem compEnd_zero_left {k : Type} [CommRing k] {C : NonNegChainComplex k} {r s : Nat}
    (g : EndMap C s) : compEnd (zeroEnd C r) g = zeroEnd C (r + s) :=
  endMap_ext fun m x => by simp only [compEnd_apply, zeroEnd_apply, map_zero]

private theorem compEnd_zero_right {k : Type} [CommRing k] {C : NonNegChainComplex k} {r s : Nat}
    (f : EndMap C r) : compEnd f (zeroEnd C s) = zeroEnd C (r + s) :=
  endMap_ext fun m x => by simp only [compEnd_apply, zeroEnd_apply, map_zero]

private theorem compEnd_id_left {k : Type} [CommRing k] {C : NonNegChainComplex k} {s : Nat}
    (g : EndMap C s) : castEnd (Nat.zero_add s) (compEnd (idEnd C) g) = g :=
  endMap_ext fun m x => by
    rw [castEnd_apply, compEnd_apply, idEnd_apply, castObj_trans]
    rfl

private theorem compEnd_id_right {k : Type} [CommRing k] {C : NonNegChainComplex k} {r : Nat}
    (f : EndMap C r) : compEnd f (idEnd C) = f :=
  endMap_ext fun m x => by
    rw [compEnd_apply, idEnd_apply]
    rfl

private theorem compEnd_add_left {k : Type} [CommRing k] {C : NonNegChainComplex k} {r s : Nat}
    (f₁ f₂ : EndMap C r) (g : EndMap C s) :
    compEnd (addEnd f₁ f₂) g = addEnd (compEnd f₁ g) (compEnd f₂ g) :=
  endMap_ext fun m x => by simp only [compEnd_apply, addEnd_apply, map_add]

private theorem compEnd_add_right {k : Type} [CommRing k] {C : NonNegChainComplex k} {r s : Nat}
    (f : EndMap C r) (g₁ g₂ : EndMap C s) :
    compEnd f (addEnd g₁ g₂) = addEnd (compEnd f g₁) (compEnd f g₂) :=
  endMap_ext fun m x => by simp only [compEnd_apply, addEnd_apply, map_add]

private theorem compEnd_sub_left {k : Type} [CommRing k] {C : NonNegChainComplex k} {r s : Nat}
    (f₁ f₂ : EndMap C r) (g : EndMap C s) :
    compEnd (subEnd f₁ f₂) g = subEnd (compEnd f₁ g) (compEnd f₂ g) :=
  endMap_ext fun m x => by simp only [compEnd_apply, subEnd_apply, map_sub]

private theorem compEnd_sub_right {k : Type} [CommRing k] {C : NonNegChainComplex k} {r s : Nat}
    (f : EndMap C r) (g₁ g₂ : EndMap C s) :
    compEnd f (subEnd g₁ g₂) = subEnd (compEnd f g₁) (compEnd f g₂) :=
  endMap_ext fun m x => by simp only [compEnd_apply, subEnd_apply, map_sub]

private theorem compEnd_zsmul_left {k : Type} [CommRing k] {C : NonNegChainComplex k} {r s : Nat}
    (c : Int) (f : EndMap C r) (g : EndMap C s) :
    compEnd (zsmulEnd c f) g = zsmulEnd c (compEnd f g) :=
  endMap_ext fun m x => by simp only [compEnd_apply, zsmulEnd_apply, map_zsmul]

private theorem compEnd_zsmul_right {k : Type} [CommRing k] {C : NonNegChainComplex k} {r s : Nat}
    (c : Int) (f : EndMap C r) (g : EndMap C s) :
    compEnd f (zsmulEnd c g) = zsmulEnd c (compEnd f g) :=
  endMap_ext fun m x => by simp only [compEnd_apply, zsmulEnd_apply, map_zsmul]

private theorem compEnd_sumFin_left {k : Type} [CommRing k] {C : NonNegChainComplex k} {r s : Nat}
    (g : EndMap C s) : ∀ (n : Nat) (f : Fin n → EndMap C r),
    compEnd (sumFinEnd n f) g = sumFinEnd n (fun i => compEnd (f i) g)
  | 0, _ => compEnd_zero_left g
  | n + 1, f => by simp only [sumFinEnd, compEnd_add_left, compEnd_sumFin_left g n]

private theorem compEnd_sumFin_right {k : Type} [CommRing k] {C : NonNegChainComplex k} {r s : Nat}
    (f : EndMap C r) : ∀ (n : Nat) (g : Fin n → EndMap C s),
    compEnd f (sumFinEnd n g) = sumFinEnd n (fun i => compEnd f (g i))
  | 0, _ => compEnd_zero_right f
  | n + 1, g => by simp only [sumFinEnd, compEnd_add_right, compEnd_sumFin_right f n]

private theorem compEnd_cast_left {k : Type} [CommRing k] {C : NonNegChainComplex k}
    {r₁ r₂ s : Nat} (h : r₁ = r₂) (f : EndMap C r₁) (g : EndMap C s) :
    compEnd (castEnd h f) g = castEnd (by omega : r₁ + s = r₂ + s) (compEnd f g) := by
  subst h; rfl

private theorem compEnd_cast_right {k : Type} [CommRing k] {C : NonNegChainComplex k}
    {r s₁ s₂ : Nat} (h : s₁ = s₂) (f : EndMap C r) (g : EndMap C s₁) :
    compEnd f (castEnd h g) = castEnd (by omega : r + s₁ = r + s₂) (compEnd f g) := by
  subst h; rfl

private theorem compEnd_assoc {k : Type} [CommRing k] {C : NonNegChainComplex k} {r s t : Nat}
    (f : EndMap C r) (g : EndMap C s) (h : EndMap C t) :
    castEnd (Nat.add_assoc r s t) (compEnd (compEnd f g) h) = compEnd f (compEnd g h) := by
  apply endMap_ext; intro m x
  rw [castEnd_apply, compEnd_apply, compEnd_apply, compEnd_apply, compEnd_apply]
  have hcast : ∀ (a b : Nat) (hab : a = b) (y : C.obj a),
      f b (castObj C hab y) = castObj C (by omega : a + r = b + r) (f a y) := by
    intro a b hab y; subst hab; rfl
  rw [hcast ((m + t) + s) (m + (s + t)) (by omega) (g (m + t) (h m x))]
  rw [castObj_trans, castObj_trans, castObj_trans]

private theorem diffEnd_addEnd {k : Type} [CommRing k] {C : NonNegChainComplex k} {r : Nat}
    (f g : EndMap C (r + 1)) : diffEnd (addEnd f g) = addEnd (diffEnd f) (diffEnd g) := by
  apply endMap_ext; intro m x
  cases m with
  | zero =>
    change castObj C (Nat.zero_add r).symm (C.d r (castObj C (Nat.zero_add (r + 1)) (f 0 x + g 0 x))) =
      castObj C (Nat.zero_add r).symm (C.d r (castObj C (Nat.zero_add (r + 1)) (f 0 x))) +
      castObj C (Nat.zero_add r).symm (C.d r (castObj C (Nat.zero_add (r + 1)) (g 0 x)))
    simp only [map_add]
  | succ m =>
    change C.d ((m + 1) + r) (f (m + 1) x + g (m + 1) x) -
        signPow (r + 1) • castObj C (by omega : m + (r + 1) = (m + 1) + r) (f m (C.d m x) + g m (C.d m x)) =
      (C.d ((m + 1) + r) (f (m + 1) x) -
        signPow (r + 1) • castObj C (by omega : m + (r + 1) = (m + 1) + r) (f m (C.d m x))) +
      (C.d ((m + 1) + r) (g (m + 1) x) -
        signPow (r + 1) • castObj C (by omega : m + (r + 1) = (m + 1) + r) (g m (C.d m x)))
    simp only [map_add, smul_add]
    abel

private theorem diffEnd_zero {k : Type} [CommRing k] (C : NonNegChainComplex k) (r : Nat) :
    diffEnd (zeroEnd C (r + 1)) = zeroEnd C r := by
  apply endMap_ext; intro m x
  cases m with
  | zero =>
    change castObj C (Nat.zero_add r).symm (C.d r (castObj C (Nat.zero_add (r + 1)) 0)) = 0
    simp only [map_zero]
  | succ m =>
    change C.d ((m + 1) + r) 0 -
      signPow (r + 1) • castObj C (by omega : m + (r + 1) = (m + 1) + r) 0 = 0
    simp only [map_zero, smul_zero, sub_zero]

private theorem diffEnd_zsmulEnd {k : Type} [CommRing k] {C : NonNegChainComplex k} {r : Nat}
    (c : Int) (f : EndMap C (r + 1)) : diffEnd (zsmulEnd c f) = zsmulEnd c (diffEnd f) := by
  apply endMap_ext; intro m x
  cases m with
  | zero =>
    change castObj C (Nat.zero_add r).symm (C.d r (castObj C (Nat.zero_add (r + 1)) (c • f 0 x))) =
      c • castObj C (Nat.zero_add r).symm (C.d r (castObj C (Nat.zero_add (r + 1)) (f 0 x)))
    simp only [map_zsmul]
  | succ m =>
    change C.d ((m + 1) + r) (c • f (m + 1) x) -
        signPow (r + 1) • castObj C (by omega : m + (r + 1) = (m + 1) + r) (c • f m (C.d m x)) =
      c • (C.d ((m + 1) + r) (f (m + 1) x) -
        signPow (r + 1) • castObj C (by omega : m + (r + 1) = (m + 1) + r) (f m (C.d m x)))
    simp only [map_zsmul, smul_sub, smul_comm c (signPow (r + 1))]

private theorem diffEnd_castEnd {k : Type} [CommRing k] {C : NonNegChainComplex k} {r₁ r₂ : Nat}
    (h : r₁ + 1 = r₂ + 1) (f : EndMap C (r₁ + 1)) :
    diffEnd (castEnd h f) = castEnd (by omega : r₁ = r₂) (diffEnd f) := by
  have h' : r₁ = r₂ := by omega
  subst h'; rfl

private theorem diffEnd_sumFinEnd {k : Type} [CommRing k] {C : NonNegChainComplex k} {r : Nat} :
    ∀ (n : Nat) (f : Fin n → EndMap C (r + 1)),
    diffEnd (sumFinEnd n f) = sumFinEnd n (fun i => diffEnd (f i))
  | 0, _ => diffEnd_zero C r
  | n + 1, f => by simp only [sumFinEnd, diffEnd_addEnd, diffEnd_sumFinEnd n]

private theorem isChainMap_compEnd {k : Type} [CommRing k] {C : NonNegChainComplex k}
    {f g : EndMap C 0} (hf : IsChainMap f) (hg : IsChainMap g) :
    IsChainMap (compEnd f g) := by
  intro m x
  rw [compEnd_apply, compEnd_apply]
  change C.d m (f (m + 1) (g (m + 1) x)) = f m (g m (C.d m x))
  rw [hf m (g (m + 1) x), hg m x]

private theorem diffEnd_compEnd_zero_left {k : Type} [CommRing k] {C : NonNegChainComplex k}
    {s : Nat} (f : EndMap C 0) (hf : IsChainMap f) (g : EndMap C (s + 1)) :
    diffEnd (castEnd (Nat.zero_add (s + 1)) (compEnd f g)) =
      castEnd (Nat.zero_add s) (compEnd f (diffEnd g)) := by
  apply endMap_ext; intro m x
  cases m with
  | zero =>
    change castObj C (Nat.zero_add s).symm
        (C.d s (castObj C (Nat.zero_add (s + 1)) (castEnd (Nat.zero_add (s + 1)) (compEnd f g) 0 x))) =
      castEnd (Nat.zero_add s) (compEnd f (diffEnd g)) 0 x
    rw [castEnd_apply, compEnd_apply, castEnd_apply, compEnd_apply]
    change castObj C (Nat.zero_add s).symm
        (C.d s (castObj C (Nat.zero_add (s + 1))
          (castObj C (by omega : 0 + (0 + (s + 1)) = 0 + (s + 1))
            (castObj C (by omega : (0 + (s + 1)) + 0 = 0 + (0 + (s + 1))) (f (0 + (s + 1)) (g 0 x)))))) =
      castObj C (by omega : 0 + (0 + s) = 0 + s)
        (castObj C (by omega : (0 + s) + 0 = 0 + (0 + s))
          (f (0 + s) (castObj C (Nat.zero_add s).symm (C.d s (castObj C (Nat.zero_add (s + 1)) (g 0 x))))))
    rw [castObj_trans, castObj_trans, castObj_trans]
    have hstep : ∀ (a : Nat) (ha : a = s + 1) (y : C.obj a),
        castObj C (Nat.zero_add s).symm (C.d s (castObj C ha (f a y))) =
        castObj C (by omega : 0 + s = 0 + s)
          (f (0 + s) (castObj C (Nat.zero_add s).symm (C.d s (castObj C ha y)))) := by
      intro a ha y; subst ha
      have h1 : C.d s (f (s + 1) y) = f s (C.d s y) := hf s y
      have h2 : ∀ (b : Nat) (hb : s = b) (z : C.obj s),
          castObj C hb (f s z) = f b (castObj C hb z) := by
        intro b hb z; subst hb; rfl
      rw [castObj_refl, castObj_refl, h1, h2 (0 + s) (Nat.zero_add s).symm (C.d s y)]
      rfl
    exact hstep (0 + (s + 1)) (Nat.zero_add (s + 1)) (g 0 x)
  | succ m =>
    change C.d ((m + 1) + s) (castEnd (Nat.zero_add (s + 1)) (compEnd f g) (m + 1) x) -
        signPow (s + 1) • castObj C (by omega : m + (s + 1) = (m + 1) + s)
          (castEnd (Nat.zero_add (s + 1)) (compEnd f g) m (C.d m x)) =
      castEnd (Nat.zero_add s) (compEnd f (diffEnd g)) (m + 1) x
    rw [castEnd_apply, compEnd_apply, castEnd_apply, compEnd_apply, castEnd_apply, compEnd_apply]
    change C.d ((m + 1) + s)
        (castObj C (by omega : (m + 1 + (0 + (s + 1))) = (m + 1) + (s + 1))
          (castObj C (by omega : ((m + 1) + (s + 1)) + 0 = (m + 1) + (0 + (s + 1))) (f ((m + 1) + (s + 1)) (g (m + 1) x)))) -
      signPow (s + 1) • castObj C (by omega : m + (s + 1) = (m + 1) + s)
        (castObj C (by omega : m + (0 + (s + 1)) = m + (s + 1))
          (castObj C (by omega : (m + (s + 1)) + 0 = m + (0 + (s + 1))) (f (m + (s + 1)) (g m (C.d m x))))) =
      castObj C (by omega : (m + 1) + (0 + s) = (m + 1) + s)
        (castObj C (by omega : ((m + 1) + s) + 0 = (m + 1) + (0 + s))
          (f ((m + 1) + s)
            (C.d ((m + 1) + s) (g (m + 1) x) -
              signPow (s + 1) • castObj C (by omega : m + (s + 1) = (m + 1) + s) (g m (C.d m x)))))
    rw [castObj_trans, castObj_trans, castObj_trans, castObj_trans, map_sub, map_zsmul]
    have h1 : C.d ((m + 1) + s)
        (castObj C (by omega : ((m + 1) + (s + 1)) + 0 = (m + 1) + (s + 1)) (f ((m + 1) + (s + 1)) (g (m + 1) x))) =
        f ((m + 1) + s) (C.d ((m + 1) + s) (g (m + 1) x)) := by
      have ha : (m + 1) + (s + 1) = ((m + 1) + s) + 1 := by omega
      change C.d ((m + 1) + s) (f (((m + 1) + s) + 1) (g (m + 1) x)) = _
      exact hf ((m + 1) + s) (g (m + 1) x)
    have h2 : castObj C (by omega : (m + (s + 1)) + 0 = (m + 1) + s) (f (m + (s + 1)) (g m (C.d m x))) =
        f ((m + 1) + s) (castObj C (by omega : m + (s + 1) = (m + 1) + s) (g m (C.d m x))) := by
      have hcomm : ∀ (a b : Nat) (hab : a = b) (y : C.obj a),
          castObj C (by omega : a + 0 = b) (f a y) = f b (castObj C hab y) := by
        intro a b hab y; subst hab; rfl
      exact hcomm (m + (s + 1)) ((m + 1) + s) (by omega) (g m (C.d m x))
    rw [h1, h2]
    rfl

private theorem diffEnd_compEnd_zero_right {k : Type} [CommRing k] {C : NonNegChainComplex k}
    {r : Nat} (f : EndMap C (r + 1)) (g : EndMap C 0) (hg : IsChainMap g) :
    diffEnd (castEnd (Nat.add_zero (r + 1)) (compEnd f g)) =
      castEnd (Nat.add_zero r) (compEnd (diffEnd f) g) := by
  apply endMap_ext; intro m x
  cases m with
  | zero =>
    change castObj C (Nat.zero_add r).symm
        (C.d r (castObj C (Nat.zero_add (r + 1)) (castEnd (Nat.add_zero (r + 1)) (compEnd f g) 0 x))) =
      castEnd (Nat.add_zero r) (compEnd (diffEnd f) g) 0 x
    rw [castEnd_apply, compEnd_apply, castEnd_apply, compEnd_apply]
    rw [castObj_trans, castObj_trans, castObj_trans]
    rfl
  | succ m =>
    change C.d ((m + 1) + r) (castEnd (Nat.add_zero (r + 1)) (compEnd f g) (m + 1) x) -
        signPow (r + 1) • castObj C (by omega : m + (r + 1) = (m + 1) + r)
          (castEnd (Nat.add_zero (r + 1)) (compEnd f g) m (C.d m x)) =
      castEnd (Nat.add_zero r) (compEnd (diffEnd f) g) (m + 1) x
    rw [castEnd_apply, compEnd_apply, castEnd_apply, compEnd_apply, castEnd_apply, compEnd_apply]
    rw [castObj_trans, castObj_trans, castObj_trans]
    change C.d ((m + 1) + r) (f (m + 1) (g (m + 1) x)) -
        signPow (r + 1) • castObj C (by omega : m + (r + 1) = (m + 1) + r) (f m (g m (C.d m x))) =
      C.d ((m + 1) + r) (f (m + 1) (g (m + 1) x)) -
        signPow (r + 1) • castObj C (by omega : m + (r + 1) = (m + 1) + r) (f m (C.d m (g (m + 1) x)))
    rw [hg m x]

private theorem diffEnd_compEnd_succ {k : Type} [CommRing k] {C : NonNegChainComplex k}
    {r s : Nat} (f : EndMap C (r + 1)) (g : EndMap C (s + 1)) :
    diffEnd (castEnd (by omega : (r + 1) + (s + 1) = (r + s + 1) + 1) (compEnd f g)) =
      addEnd
        (castEnd (by omega : r + (s + 1) = r + s + 1) (compEnd (diffEnd f) g))
        (zsmulEnd (signPow (r + 1))
          (castEnd (by omega : (r + 1) + s = r + s + 1) (compEnd f (diffEnd g)))) := by
  apply endMap_ext; intro m x
  cases m with
  | zero =>
    change castObj C (Nat.zero_add (r + s + 1)).symm
        (C.d (r + s + 1) (castObj C (Nat.zero_add ((r + s + 1) + 1))
          (castEnd (by omega : (r + 1) + (s + 1) = (r + s + 1) + 1) (compEnd f g) 0 x))) =
      castEnd (by omega : r + (s + 1) = r + s + 1) (compEnd (diffEnd f) g) 0 x +
      signPow (r + 1) • castEnd (by omega : (r + 1) + s = r + s + 1) (compEnd f (diffEnd g)) 0 x
    rw [castEnd_apply, compEnd_apply, castEnd_apply, compEnd_apply, castEnd_apply, compEnd_apply]
    rw [castObj_trans, castObj_trans, castObj_trans, castObj_trans]
    have hstep0 : ∀ (a : Nat) (ha : a = s + 1) (y : C.obj a),
        castObj C (Nat.zero_add (r + s + 1)).symm
          (C.d (r + s + 1) (castObj C (by omega : a + (r + 1) = (r + s + 1) + 1) (f a y))) =
        castObj C (by omega : a + r = 0 + (r + s + 1)) (diffEnd f a y) +
        signPow (r + 1) •
          castObj C (by omega : (0 + s) + (r + 1) = 0 + (r + s + 1))
            (f (0 + s) (castObj C (Nat.zero_add s).symm (C.d s (castObj C ha y)))) := by
      intro a ha y; subst ha
      change castObj C (Nat.zero_add (r + s + 1)).symm
          (C.d (r + s + 1) (castObj C (by omega : (s + 1) + (r + 1) = (r + s + 1) + 1) (f (s + 1) y))) =
        castObj C (by omega : (s + 1) + r = 0 + (r + s + 1))
          (C.d ((s + 1) + r) (f (s + 1) y) -
            signPow (r + 1) • castObj C (by omega : s + (r + 1) = (s + 1) + r) (f s (C.d s y))) +
        signPow (r + 1) •
          castObj C (by omega : (0 + s) + (r + 1) = 0 + (r + s + 1))
            (f (0 + s) (castObj C (Nat.zero_add s).symm (C.d s y)))
      rw [map_sub, map_zsmul, castObj_trans]
      have h1 : castObj C (Nat.zero_add (r + s + 1)).symm
          (C.d (r + s + 1) (castObj C (by omega : (s + 1) + (r + 1) = (r + s + 1) + 1) (f (s + 1) y))) =
          castObj C (by omega : (s + 1) + r = 0 + (r + s + 1)) (C.d ((s + 1) + r) (f (s + 1) y)) := by
        have h' : (s + 1) + r = r + s + 1 := by omega
        have aux : ∀ (b : Nat) (hb : b = r + s + 1) (w : C.obj (b + 1)),
            castObj C (Nat.zero_add (r + s + 1)).symm (C.d (r + s + 1) (castObj C (by omega : b + 1 = (r + s + 1) + 1) w)) =
            castObj C (by omega : b = 0 + (r + s + 1)) (C.d b w) := by
          intro b hb w; subst hb; rfl
        exact aux ((s + 1) + r) h' (f (s + 1) y)
      have h2 : castObj C (by omega : s + (r + 1) = 0 + (r + s + 1)) (f s (C.d s y)) =
          castObj C (by omega : (0 + s) + (r + 1) = 0 + (r + s + 1))
            (f (0 + s) (castObj C (Nat.zero_add s).symm (C.d s y))) := by
        have aux : ∀ (b : Nat) (hb : s = b) (z : C.obj s),
            castObj C (by omega : s + (r + 1) = 0 + (r + s + 1)) (f s z) =
            castObj C (by omega : b + (r + 1) = 0 + (r + s + 1)) (f b (castObj C hb z)) := by
          intro b hb z; subst hb; rfl
        exact aux (0 + s) (Nat.zero_add s).symm (C.d s y)
      rw [h1, h2, sub_add_cancel]
    exact hstep0 (0 + (s + 1)) (Nat.zero_add (s + 1)) (g 0 x)
  | succ m =>
    change C.d ((m + 1) + (r + s + 1))
        (castEnd (by omega : (r + 1) + (s + 1) = (r + s + 1) + 1) (compEnd f g) (m + 1) x) -
      signPow ((r + s + 1) + 1) •
        castObj C (by omega : m + ((r + s + 1) + 1) = (m + 1) + (r + s + 1))
          (castEnd (by omega : (r + 1) + (s + 1) = (r + s + 1) + 1) (compEnd f g) m (C.d m x)) =
      castEnd (by omega : r + (s + 1) = r + s + 1) (compEnd (diffEnd f) g) (m + 1) x +
      signPow (r + 1) •
        castEnd (by omega : (r + 1) + s = r + s + 1) (compEnd f (diffEnd g)) (m + 1) x
    rw [castEnd_apply, compEnd_apply, castEnd_apply, compEnd_apply, castEnd_apply, compEnd_apply,
      castEnd_apply, compEnd_apply]
    rw [castObj_trans, castObj_trans, castObj_trans, castObj_trans, castObj_trans]
    change C.d ((m + 1) + (r + s + 1))
        (castObj C (by omega : ((m + 1) + (s + 1)) + (r + 1) = (m + 1) + ((r + s + 1) + 1))
          (f ((m + 1) + (s + 1)) (g (m + 1) x))) -
      signPow ((r + s + 1) + 1) •
        castObj C (by omega : (m + (s + 1)) + (r + 1) = (m + 1) + (r + s + 1))
          (f (m + (s + 1)) (g m (C.d m x))) =
      castObj C (by omega : ((m + 1) + (s + 1)) + r = (m + 1) + (r + s + 1))
        (C.d (((m + 1) + (s + 1)) + r) (f ((m + 1) + (s + 1)) (g (m + 1) x)) -
          signPow (r + 1) • castObj C (by omega : ((m + 1) + s) + (r + 1) = ((m + 1) + (s + 1)) + r)
            (f ((m + 1) + s) (C.d ((m + 1) + s) (g (m + 1) x)))) +
      signPow (r + 1) •
        castObj C (by omega : ((m + 1) + s) + (r + 1) = (m + 1) + (r + s + 1))
          (f ((m + 1) + s)
            (C.d ((m + 1) + s) (g (m + 1) x) -
              signPow (s + 1) • castObj C (by omega : m + (s + 1) = (m + 1) + s) (g m (C.d m x))))
    rw [map_sub, map_zsmul, map_sub, map_zsmul, map_sub, map_zsmul, castObj_trans]
    have h1 : C.d ((m + 1) + (r + s + 1))
        (castObj C (by omega : ((m + 1) + (s + 1)) + (r + 1) = (m + 1) + ((r + s + 1) + 1))
          (f ((m + 1) + (s + 1)) (g (m + 1) x))) =
        castObj C (by omega : ((m + 1) + (s + 1)) + r = (m + 1) + (r + s + 1))
          (C.d (((m + 1) + (s + 1)) + r) (f ((m + 1) + (s + 1)) (g (m + 1) x))) :=
      (castObj_d C (by omega : ((m + 1) + (s + 1)) + r = (m + 1) + (r + s + 1))
        (by omega : (((m + 1) + (s + 1)) + r) + 1 = ((m + 1) + (r + s + 1)) + 1) _).symm
    have h2 : castObj C (by omega : (m + (s + 1)) + (r + 1) = (m + 1) + (r + s + 1))
        (f (m + (s + 1)) (g m (C.d m x))) =
        castObj C (by omega : ((m + 1) + s) + (r + 1) = (m + 1) + (r + s + 1))
          (f ((m + 1) + s) (castObj C (by omega : m + (s + 1) = (m + 1) + s) (g m (C.d m x)))) := by
      have hcomm : ∀ (a b : Nat) (hab : a = b) (hb : b + (r + 1) = (m + 1) + (r + s + 1)) (z : C.obj a),
          castObj C (by omega : a + (r + 1) = (m + 1) + (r + s + 1)) (f a z) =
          castObj C hb (f b (castObj C hab z)) := by
        intro a b hab hb z; subst hab; rfl
      exact hcomm (m + (s + 1)) ((m + 1) + s) (by omega) (by omega) (g m (C.d m x))
    have hs : signPow ((r + s + 1) + 1) = signPow (r + 1) * signPow (s + 1) := by
      rw [← signPow_add]; exact signPow_mod_two (by omega)
    rw [h1, h2, hs, smul_sub, ← mul_zsmul]
    abel

-- ============================================================================
-- Section 2: tensorEndMap bilinearity, Koszul composition, and Leibniz rule
-- ============================================================================

private theorem tmul_zsmul_left {k M N : Type} [CommRing k] [AddCommGroup M] [Module k M]
    [AddCommGroup N] [Module k N] (c : Int) (u : M) (v : N) :
    (c • u) ⊗ₜ[k] v = c • (u ⊗ₜ[k] v) :=
  congrArg (fun f => f v) (map_zsmul (TensorProduct.mk k M N) c u)

private theorem tmul_zsmul_right {k M N : Type} [CommRing k] [AddCommGroup M] [Module k M]
    [AddCommGroup N] [Module k N] (c : Int) (u : M) (v : N) :
    u ⊗ₜ[k] (c • v) = c • (u ⊗ₜ[k] v) :=
  map_zsmul (TensorProduct.mk k M N u) c v

private theorem tensorEndMap_apply {k : Type} [CommRing k] {C₁ C₂ : NonNegChainComplex k}
    {r s : Nat} (f : EndMap C₁ r) (g : EndMap C₂ s) (m : Nat)
    (x : (tensorComplex C₁ C₂).obj m) (j : Fin (m + (r + s) + 1)) :
    tensorEndMap f g m x j =
      if h : r ≤ j.1 ∧ j.1 ≤ m + r then
        signPow (s * (j.1 - r)) •
          TensorProduct.map
            ((castObj C₁ (by omega : (j.1 - r) + r = j.1)).toLinearMap.comp (f (j.1 - r)))
            ((castObj C₂ (by omega : m - (j.1 - r) + s = m + (r + s) - j.1)).toLinearMap.comp (g (m - (j.1 - r))))
            (x ⟨j.1 - r, by omega⟩)
      else 0 :=
  rfl

private theorem tensorEndMap_zero_left {k : Type} [CommRing k] {C₁ C₂ : NonNegChainComplex k}
    {r s : Nat} (g : EndMap C₂ s) :
    tensorEndMap (zeroEnd C₁ r) g = zeroEnd (tensorComplex C₁ C₂) (r + s) := by
  apply endMap_ext; intro m x; funext j
  rw [tensorEndMap_apply]
  split_ifs with h
  · have hzero : ((castObj C₁ (by omega : (j.1 - r) + r = j.1)).toLinearMap.comp (zeroEnd C₁ r (j.1 - r))) = 0 := by
      ext u; simp [zeroEnd_apply]
    change signPow _ • TensorProduct.map _ _ _ = 0
    rw [hzero, TensorProduct.map_zero_left, LinearMap.zero_apply, smul_zero]
  · rfl

private theorem tensorEndMap_zero_right {k : Type} [CommRing k] {C₁ C₂ : NonNegChainComplex k}
    {r s : Nat} (f : EndMap C₁ r) :
    tensorEndMap f (zeroEnd C₂ s) = zeroEnd (tensorComplex C₁ C₂) (r + s) := by
  apply endMap_ext; intro m x; funext j
  rw [tensorEndMap_apply]
  split_ifs with h
  · have hzero : ((castObj C₂ (by omega : m - (j.1 - r) + s = m + (r + s) - j.1)).toLinearMap.comp
        (zeroEnd C₂ s (m - (j.1 - r)))) = 0 := by
      ext v; simp [zeroEnd_apply]
    change signPow _ • TensorProduct.map _ _ _ = 0
    rw [hzero, TensorProduct.map_zero_right, LinearMap.zero_apply, smul_zero]
  · rfl

private theorem tensorEndMap_add_left {k : Type} [CommRing k] {C₁ C₂ : NonNegChainComplex k}
    {r s : Nat} (f₁ f₂ : EndMap C₁ r) (g : EndMap C₂ s) :
    tensorEndMap (addEnd f₁ f₂) g = addEnd (tensorEndMap f₁ g) (tensorEndMap f₂ g) := by
  apply endMap_ext; intro m x; funext j
  change tensorEndMap (addEnd f₁ f₂) g m x j = tensorEndMap f₁ g m x j + tensorEndMap f₂ g m x j
  rw [tensorEndMap_apply, tensorEndMap_apply, tensorEndMap_apply]
  split_ifs with h
  · rw [← smul_add]
    congr 1
    generalize x ⟨j.1 - r, by omega⟩ = z
    induction z using TensorProduct.induction_on with
    | zero => simp
    | tmul u v =>
      simp only [TensorProduct.map_tmul, LinearMap.comp_apply, addEnd_apply, map_add, TensorProduct.add_tmul]
    | add a b ha hb => simp only [map_add, ha, hb]; abel
  · simp

private theorem tensorEndMap_add_right {k : Type} [CommRing k] {C₁ C₂ : NonNegChainComplex k}
    {r s : Nat} (f : EndMap C₁ r) (g₁ g₂ : EndMap C₂ s) :
    tensorEndMap f (addEnd g₁ g₂) = addEnd (tensorEndMap f g₁) (tensorEndMap f g₂) := by
  apply endMap_ext; intro m x; funext j
  change tensorEndMap f (addEnd g₁ g₂) m x j = tensorEndMap f g₁ m x j + tensorEndMap f g₂ m x j
  rw [tensorEndMap_apply, tensorEndMap_apply, tensorEndMap_apply]
  split_ifs with h
  · rw [← smul_add]
    congr 1
    generalize x ⟨j.1 - r, by omega⟩ = z
    induction z using TensorProduct.induction_on with
    | zero => simp
    | tmul u v =>
      simp only [TensorProduct.map_tmul, LinearMap.comp_apply, addEnd_apply, map_add, TensorProduct.tmul_add]
    | add a b ha hb => simp only [map_add, ha, hb]; abel
  · simp

private theorem tensorEndMap_sub_left {k : Type} [CommRing k] {C₁ C₂ : NonNegChainComplex k}
    {r s : Nat} (f₁ f₂ : EndMap C₁ r) (g : EndMap C₂ s) :
    tensorEndMap (subEnd f₁ f₂) g = subEnd (tensorEndMap f₁ g) (tensorEndMap f₂ g) := by
  apply endMap_ext; intro m x; funext j
  change tensorEndMap (subEnd f₁ f₂) g m x j = tensorEndMap f₁ g m x j - tensorEndMap f₂ g m x j
  rw [tensorEndMap_apply, tensorEndMap_apply, tensorEndMap_apply]
  split_ifs with h
  · rw [← smul_sub]
    congr 1
    generalize x ⟨j.1 - r, by omega⟩ = z
    induction z using TensorProduct.induction_on with
    | zero => simp
    | tmul u v =>
      simp only [TensorProduct.map_tmul, LinearMap.comp_apply, subEnd_apply, map_sub, TensorProduct.sub_tmul]
    | add a b ha hb => simp only [map_add, ha, hb]; abel
  · simp

private theorem tensorEndMap_sub_right {k : Type} [CommRing k] {C₁ C₂ : NonNegChainComplex k}
    {r s : Nat} (f : EndMap C₁ r) (g₁ g₂ : EndMap C₂ s) :
    tensorEndMap f (subEnd g₁ g₂) = subEnd (tensorEndMap f g₁) (tensorEndMap f g₂) := by
  apply endMap_ext; intro m x; funext j
  change tensorEndMap f (subEnd g₁ g₂) m x j = tensorEndMap f g₁ m x j - tensorEndMap f g₂ m x j
  rw [tensorEndMap_apply, tensorEndMap_apply, tensorEndMap_apply]
  split_ifs with h
  · rw [← smul_sub]
    congr 1
    generalize x ⟨j.1 - r, by omega⟩ = z
    induction z using TensorProduct.induction_on with
    | zero => simp
    | tmul u v =>
      simp only [TensorProduct.map_tmul, LinearMap.comp_apply, subEnd_apply, map_sub, TensorProduct.tmul_sub]
    | add a b ha hb => simp only [map_add, ha, hb]; abel
  · simp

private theorem tensorEndMap_zsmul_left {k : Type} [CommRing k] {C₁ C₂ : NonNegChainComplex k}
    {r s : Nat} (c : Int) (f : EndMap C₁ r) (g : EndMap C₂ s) :
    tensorEndMap (zsmulEnd c f) g = zsmulEnd c (tensorEndMap f g) := by
  apply endMap_ext; intro m x; funext j
  change tensorEndMap (zsmulEnd c f) g m x j = c • tensorEndMap f g m x j
  rw [tensorEndMap_apply, tensorEndMap_apply]
  split_ifs with h
  · rw [smul_comm c (signPow _)]
    congr 1
    generalize x ⟨j.1 - r, by omega⟩ = z
    induction z using TensorProduct.induction_on with
    | zero => simp
    | tmul u v =>
      simp only [TensorProduct.map_tmul, LinearMap.comp_apply, zsmulEnd_apply, map_zsmul, tmul_zsmul_left]
    | add a b ha hb => simp only [map_add, ha, hb, smul_add]
  · simp

private theorem tensorEndMap_zsmul_right {k : Type} [CommRing k] {C₁ C₂ : NonNegChainComplex k}
    {r s : Nat} (c : Int) (f : EndMap C₁ r) (g : EndMap C₂ s) :
    tensorEndMap f (zsmulEnd c g) = zsmulEnd c (tensorEndMap f g) := by
  apply endMap_ext; intro m x; funext j
  change tensorEndMap f (zsmulEnd c g) m x j = c • tensorEndMap f g m x j
  rw [tensorEndMap_apply, tensorEndMap_apply]
  split_ifs with h
  · rw [smul_comm c (signPow _)]
    congr 1
    generalize x ⟨j.1 - r, by omega⟩ = z
    induction z using TensorProduct.induction_on with
    | zero => simp
    | tmul u v =>
      simp only [TensorProduct.map_tmul, LinearMap.comp_apply, zsmulEnd_apply, map_zsmul, tmul_zsmul_right]
    | add a b ha hb => simp only [map_add, ha, hb, smul_add]
  · simp

private theorem tensorEndMap_sumFin_left {k : Type} [CommRing k] {C₁ C₂ : NonNegChainComplex k}
    {r s : Nat} (g : EndMap C₂ s) : ∀ (n : Nat) (f : Fin n → EndMap C₁ r),
    tensorEndMap (sumFinEnd n f) g = sumFinEnd n (fun i => tensorEndMap (f i) g)
  | 0, _ => tensorEndMap_zero_left g
  | n + 1, f => by simp only [sumFinEnd, tensorEndMap_add_left, tensorEndMap_sumFin_left g n]

private theorem tensorEndMap_sumFin_right {k : Type} [CommRing k] {C₁ C₂ : NonNegChainComplex k}
    {r s : Nat} (f : EndMap C₁ r) : ∀ (n : Nat) (g : Fin n → EndMap C₂ s),
    tensorEndMap f (sumFinEnd n g) = sumFinEnd n (fun i => tensorEndMap f (g i))
  | 0, _ => tensorEndMap_zero_right f
  | n + 1, g => by simp only [sumFinEnd, tensorEndMap_add_right, tensorEndMap_sumFin_right f n]

private theorem tensorEndMap_cast_left {k : Type} [CommRing k] {C₁ C₂ : NonNegChainComplex k}
    {r₁ r₂ s : Nat} (h : r₁ = r₂) (f : EndMap C₁ r₁) (g : EndMap C₂ s) :
    tensorEndMap (castEnd h f) g = castEnd (by omega : r₁ + s = r₂ + s) (tensorEndMap f g) := by
  subst h; rfl

private theorem tensorEndMap_cast_right {k : Type} [CommRing k] {C₁ C₂ : NonNegChainComplex k}
    {r s₁ s₂ : Nat} (h : s₁ = s₂) (f : EndMap C₁ r) (g : EndMap C₂ s₁) :
    tensorEndMap f (castEnd h g) = castEnd (by omega : r + s₁ = r + s₂) (tensorEndMap f g) := by
  subst h; rfl

private theorem tensorEndMap_id {k : Type} [CommRing k] (C₁ C₂ : NonNegChainComplex k) :
    tensorEndMap (idEnd C₁) (idEnd C₂) = idEnd (tensorComplex C₁ C₂) := by
  apply endMap_ext; intro m x; funext j
  rw [tensorEndMap_apply]
  have hj : 0 ≤ j.1 ∧ j.1 ≤ m + 0 := ⟨Nat.zero_le _, by omega⟩
  rw [dif_pos hj]
  simp only [Nat.zero_mul, signPow_zero, one_zsmul]
  have h1 : (castObj C₁ (by omega : (j.1 - 0) + 0 = j.1)).toLinearMap.comp (idEnd C₁ (j.1 - 0)) =
      LinearMap.id := by
    ext u; rfl
  have h2 : (castObj C₂ (by omega : m - (j.1 - 0) + 0 = m + (0 + 0) - j.1)).toLinearMap.comp
      (idEnd C₂ (m - (j.1 - 0))) = LinearMap.id := by
    ext v; rfl
  change TensorProduct.map _ _ (x j) = x j
  rw [h1, h2, TensorProduct.map_id, LinearMap.id_apply]

private theorem castTensor_apply {k : Type} [CommRing k] (C₁ C₂ : NonNegChainComplex k)
    {a b : Nat} (h : a = b) (x : (tensorComplex C₁ C₂).obj a) (j : Fin (b + 1)) :
    castObj (tensorComplex C₁ C₂) h x j =
      TensorProduct.map (LinearMap.id : C₁.obj j.1 →ₗ[k] C₁.obj j.1)
        (castObj C₂ (by omega : a - j.1 = b - j.1)).toLinearMap (x ⟨j.1, by omega⟩) := by
  subst h
  change x j = TensorProduct.map LinearMap.id LinearMap.id (x j)
  rw [TensorProduct.map_id, LinearMap.id_apply]

private theorem compEnd_tensorEndMap {k : Type} [CommRing k] {C₁ C₂ : NonNegChainComplex k}
    {r₁ s₁ r₂ s₂ : Nat}
    (f₁ : EndMap C₁ r₁) (g₁ : EndMap C₂ s₁) (f₂ : EndMap C₁ r₂) (g₂ : EndMap C₂ s₂) :
    castEnd (by omega : (r₁ + s₁) + (r₂ + s₂) = (r₁ + r₂) + (s₁ + s₂))
      (compEnd (tensorEndMap f₁ g₁) (tensorEndMap f₂ g₂)) =
    zsmulEnd (signPow (s₁ * r₂))
      (tensorEndMap (compEnd f₁ f₂) (compEnd g₁ g₂)) := by
  apply endMap_ext; intro m x; funext j
  rw [castEnd_apply, compEnd_apply, castObj_trans, castTensor_apply]
  change TensorProduct.map (LinearMap.id : C₁.obj j.1 →ₗ[k] C₁.obj j.1)
      (castObj C₂ (by omega : (m + (r₂ + s₂)) + (r₁ + s₁) - j.1 = m + ((r₁ + r₂) + (s₁ + s₂)) - j.1)).toLinearMap
      (tensorEndMap f₁ g₁ (m + (r₂ + s₂)) (tensorEndMap f₂ g₂ m x) ⟨j.1, by omega⟩) =
    signPow (s₁ * r₂) • tensorEndMap (compEnd f₁ f₂) (compEnd g₁ g₂) m x j
  rw [tensorEndMap_apply, tensorEndMap_apply]
  by_cases htot : r₁ + r₂ ≤ j.1 ∧ j.1 ≤ m + (r₁ + r₂)
  · have h1 : r₁ ≤ j.1 ∧ j.1 ≤ m + (r₂ + s₂) + r₁ := ⟨by omega, by omega⟩
    rw [dif_pos h1, dif_pos htot]
    simp only [map_zsmul]
    rw [tensorEndMap_apply]
    have h2 : r₂ ≤ j.1 - r₁ ∧ j.1 - r₁ ≤ m + r₂ := ⟨by omega, by omega⟩
    rw [dif_pos h2]
    simp only [map_zsmul]
    rw [← mul_zsmul, ← mul_zsmul]
    have hsign : signPow (s₁ * (j.1 - r₁)) * signPow (s₂ * (j.1 - r₁ - r₂)) =
        signPow (s₁ * r₂) * signPow ((s₁ + s₂) * (j.1 - (r₁ + r₂))) := by
      rw [← signPow_add, ← signPow_add]
      have heq : s₁ * (j.1 - r₁) + s₂ * (j.1 - r₁ - r₂) =
          s₁ * r₂ + (s₁ + s₂) * (j.1 - (r₁ + r₂)) := by
        have hsub1 : j.1 - r₁ - r₂ = j.1 - (r₁ + r₂) := by omega
        have hsub2 : j.1 - r₁ = r₂ + (j.1 - (r₁ + r₂)) := by omega
        rw [hsub1, hsub2]; ring
      rw [heq]
    rw [hsign]
    congr 1
    have hmap : ∀ (i : Fin (m + 1)) (hi : i.1 = j.1 - (r₁ + r₂))
        (z : C₁.obj i.1 ⊗[k] C₂.obj (m - i.1)),
        TensorProduct.map (LinearMap.id : C₁.obj j.1 →ₗ[k] C₁.obj j.1)
          (castObj C₂ (by omega : (m + (r₂ + s₂)) + (r₁ + s₁) - j.1 = m + ((r₁ + r₂) + (s₁ + s₂)) - j.1)).toLinearMap
          (TensorProduct.map
            ((castObj C₁ (by omega : (j.1 - r₁) + r₁ = j.1)).toLinearMap.comp (f₁ (j.1 - r₁)))
            ((castObj C₂ (by omega : (m + (r₂ + s₂)) - (j.1 - r₁) + s₁ = (m + (r₂ + s₂)) + (r₁ + s₁) - j.1)).toLinearMap.comp
              (g₁ ((m + (r₂ + s₂)) - (j.1 - r₁))))
            (TensorProduct.map
              ((castObj C₁ (by omega : i.1 + r₂ = j.1 - r₁)).toLinearMap.comp (f₂ i.1))
              ((castObj C₂ (by omega : m - i.1 + s₂ = m + (r₂ + s₂) - (j.1 - r₁))).toLinearMap.comp (g₂ (m - i.1))) z)) =
        TensorProduct.map
          ((castObj C₁ (by omega : i.1 + (r₁ + r₂) = j.1)).toLinearMap.comp (compEnd f₁ f₂ i.1))
          ((castObj C₂ (by omega : m - i.1 + (s₁ + s₂) = m + ((r₁ + r₂) + (s₁ + s₂)) - j.1)).toLinearMap.comp
            (compEnd g₁ g₂ (m - i.1))) z := by
      intro i hi z
      induction z using TensorProduct.induction_on with
      | zero => simp
      | tmul u v =>
        simp only [TensorProduct.map_tmul, LinearMap.id_apply, LinearMap.comp_apply,
          LinearEquiv.coe_coe, compEnd_apply]
        have hf : castObj C₁ (by omega : (j.1 - r₁) + r₁ = j.1)
            (f₁ (j.1 - r₁) (castObj C₁ (by omega : i.1 + r₂ = j.1 - r₁) (f₂ i.1 u))) =
            castObj C₁ (by omega : i.1 + (r₁ + r₂) = j.1)
              (castObj C₁ (by omega : (i.1 + r₂) + r₁ = i.1 + (r₁ + r₂)) (f₁ (i.1 + r₂) (f₂ i.1 u))) := by
          rw [castObj_trans]
          have hcomm : ∀ (a b : Nat) (hab : a = b) (hb : b + r₁ = j.1) (w : C₁.obj a),
              castObj C₁ hb (f₁ b (castObj C₁ hab w)) =
              castObj C₁ (by omega : a + r₁ = j.1) (f₁ a w) := by
            intro a b hab hb w; subst hab; rfl
          exact hcomm (i.1 + r₂) (j.1 - r₁) (by omega) (by omega) (f₂ i.1 u)
        have hg : castObj C₂ (by omega : (m + (r₂ + s₂)) + (r₁ + s₁) - j.1 = m + ((r₁ + r₂) + (s₁ + s₂)) - j.1)
            (castObj C₂ (by omega : (m + (r₂ + s₂)) - (j.1 - r₁) + s₁ = (m + (r₂ + s₂)) + (r₁ + s₁) - j.1)
              (g₁ ((m + (r₂ + s₂)) - (j.1 - r₁))
                (castObj C₂ (by omega : m - i.1 + s₂ = m + (r₂ + s₂) - (j.1 - r₁)) (g₂ (m - i.1) v)))) =
            castObj C₂ (by omega : m - i.1 + (s₁ + s₂) = m + ((r₁ + r₂) + (s₁ + s₂)) - j.1)
              (castObj C₂ (by omega : (m - i.1 + s₂) + s₁ = m - i.1 + (s₁ + s₂))
                (g₁ (m - i.1 + s₂) (g₂ (m - i.1) v))) := by
          rw [castObj_trans, castObj_trans]
          have hcomm : ∀ (a b : Nat) (hab : a = b) (hb : b + s₁ = m + ((r₁ + r₂) + (s₁ + s₂)) - j.1) (w : C₂.obj a),
              castObj C₂ hb (g₁ b (castObj C₂ hab w)) =
              castObj C₂ (by omega : a + s₁ = m + ((r₁ + r₂) + (s₁ + s₂)) - j.1) (g₁ a w) := by
            intro a b hab hb w; subst hab; rfl
          exact hcomm (m - i.1 + s₂) ((m + (r₂ + s₂)) - (j.1 - r₁)) (by omega) (by omega) (g₂ (m - i.1) v)
        rw [hf, hg]
      | add a b ha hb => simp only [map_add, ha, hb]
    have hfin : (⟨j.1 - r₁ - r₂, by omega⟩ : Fin (m + 1)) = ⟨j.1 - (r₁ + r₂), by omega⟩ :=
      Fin.ext (by dsimp only; omega)
    have hfin_map : ∀ (a b : Fin (m + 1)) (hab : a = b) (hb : b.1 = j.1 - (r₁ + r₂)),
        TensorProduct.map (LinearMap.id : C₁.obj j.1 →ₗ[k] C₁.obj j.1)
          (castObj C₂ (by omega : (m + (r₂ + s₂)) + (r₁ + s₁) - j.1 = m + ((r₁ + r₂) + (s₁ + s₂)) - j.1)).toLinearMap
          (TensorProduct.map
            ((castObj C₁ (by omega : (j.1 - r₁) + r₁ = j.1)).toLinearMap.comp (f₁ (j.1 - r₁)))
            ((castObj C₂ (by omega : (m + (r₂ + s₂)) - (j.1 - r₁) + s₁ = (m + (r₂ + s₂)) + (r₁ + s₁) - j.1)).toLinearMap.comp
              (g₁ ((m + (r₂ + s₂)) - (j.1 - r₁))))
            (TensorProduct.map
              ((castObj C₁ (by omega : a.1 + r₂ = j.1 - r₁)).toLinearMap.comp (f₂ a.1))
              ((castObj C₂ (by omega : m - a.1 + s₂ = m + (r₂ + s₂) - (j.1 - r₁))).toLinearMap.comp (g₂ (m - a.1))) (x a))) =
        TensorProduct.map
          ((castObj C₁ (by omega : b.1 + (r₁ + r₂) = j.1)).toLinearMap.comp (compEnd f₁ f₂ b.1))
          ((castObj C₂ (by omega : m - b.1 + (s₁ + s₂) = m + ((r₁ + r₂) + (s₁ + s₂)) - j.1)).toLinearMap.comp
            (compEnd g₁ g₂ (m - b.1))) (x b) := by
      intro a b hab hb; subst hab; exact hmap a hb (x a)
    exact hfin_map ⟨j.1 - r₁ - r₂, by omega⟩ ⟨j.1 - (r₁ + r₂), by omega⟩ hfin rfl
  · rw [dif_neg htot, smul_zero]
    split_ifs with h1
    · simp only [map_zsmul]
      rw [tensorEndMap_apply]
      dsimp only at h1
      have h2 : ¬(r₂ ≤ j.1 - r₁ ∧ j.1 - r₁ ≤ m + r₂) := by omega
      rw [dif_neg h2, map_zero, map_zero, smul_zero]
    · simp only [map_zero]


private theorem tensorDiff_apply_p {k : Type} [CommRing k] (C₁ C₂ : NonNegChainComplex k) (m : Nat)
    (x : (tensorComplex C₁ C₂).obj (m + 1)) (i : Fin (m + 1)) :
    (tensorComplex C₁ C₂).d m x i =
      TensorProduct.map (C₁.d i.1) (castObj C₂ (by omega : m + 1 - (i.1 + 1) = m - i.1)).toLinearMap (x i.succ) +
      signPow i.1 • TensorProduct.map (LinearMap.id : C₁.obj i.1 →ₗ[k] C₁.obj i.1)
        ((C₂.d (m - i.1)).comp (castObj C₂ (by omega : m + 1 - i.1 = m - i.1 + 1)).toLinearMap) (x i.castSucc) :=
  rfl

-- Helper for mapping d on the first factor and tensorEndMap
private theorem tensorDiff_comp_tensorEndMap {k : Type} [CommRing k] {C₁ C₂ : NonNegChainComplex k}
    {r s : Nat} (f : EndMap C₁ r) (g : EndMap C₂ s) (m m' : Nat)
    (hm : m + (r + s) = m' + 1)
    (x : (tensorComplex C₁ C₂).obj m) (j : Fin (m' + 1)) :
    (tensorComplex C₁ C₂).d m' (castObj (tensorComplex C₁ C₂) hm (tensorEndMap f g m x)) j =
      (if h1 : r ≤ j.1 + 1 ∧ j.1 + 1 ≤ m + r then
        signPow (s * (j.1 + 1 - r)) •
          TensorProduct.map
            ((C₁.d j.1).comp ((castObj C₁ (by omega : (j.1 + 1 - r) + r = j.1 + 1)).toLinearMap.comp (f (j.1 + 1 - r))))
            ((castObj C₂ (by have := j.2; omega : m - (j.1 + 1 - r) + s = m' - j.1)).toLinearMap.comp (g (m - (j.1 + 1 - r))))
            (x ⟨j.1 + 1 - r, by omega⟩)
      else 0) +
      (if h2 : r ≤ j.1 ∧ j.1 ≤ m + r then
        signPow (j.1 + s * (j.1 - r)) •
          TensorProduct.map
            ((castObj C₁ (by omega : (j.1 - r) + r = j.1)).toLinearMap.comp (f (j.1 - r)))
            ((C₂.d (m' - j.1)).comp ((castObj C₂ (by omega : m - (j.1 - r) + s = m' - j.1 + 1)).toLinearMap.comp (g (m - (j.1 - r)))))
            (x ⟨j.1 - r, by omega⟩)
      else 0) := by
  rw [tensorDiff_apply_p, castTensor_apply, castTensor_apply]
  rw [tensorEndMap_apply, tensorEndMap_apply]
  simp only [Fin.val_succ, Fin.val_castSucc]
  congr 1
  · split_ifs with h1
    · simp only [map_zsmul]
      congr 1
      generalize x ⟨j.1 + 1 - r, by omega⟩ = z
      induction z using TensorProduct.induction_on with
      | zero => simp
      | tmul u v =>
        simp only [TensorProduct.map_tmul, LinearMap.id_apply, LinearMap.comp_apply, LinearEquiv.coe_coe,
          castObj_trans]
      | add a b ha hb => simp only [map_add, ha, hb]
    · simp only [map_zero]
  · split_ifs with h2
    · simp only [map_zsmul, ← mul_zsmul, ← signPow_add]
      congr 1
      generalize x ⟨j.1 - r, by omega⟩ = z
      induction z using TensorProduct.induction_on with
      | zero => simp
      | tmul u v =>
        simp only [TensorProduct.map_tmul, LinearMap.id_apply, LinearMap.comp_apply, LinearEquiv.coe_coe,
          castObj_trans]
      | add a b ha hb => simp only [map_add, ha, hb]
    · simp only [map_zero, smul_zero]

private theorem tensorEndMap_comp_tensorDiff {k : Type} [CommRing k] {C₁ C₂ : NonNegChainComplex k}
    {r s : Nat} (f : EndMap C₁ r) (g : EndMap C₂ s) (m : Nat)
    (x : (tensorComplex C₁ C₂).obj (m + 1)) (j : Fin (m + (r + s) + 1)) :
    tensorEndMap f g m ((tensorComplex C₁ C₂).d m x) j =
      (if h1 : r ≤ j.1 ∧ j.1 ≤ m + r then
        signPow (s * (j.1 - r)) •
          TensorProduct.map
            ((castObj C₁ (by omega : (j.1 - r) + r = j.1)).toLinearMap.comp ((f (j.1 - r)).comp (C₁.d (j.1 - r))))
            ((castObj C₂ (by omega : (m + 1) - (j.1 - r + 1) + s = m + (r + s) - j.1)).toLinearMap.comp
              (g ((m + 1) - (j.1 - r + 1))))
            (x ⟨j.1 - r + 1, by omega⟩)
      else 0) +
      (if h2 : r ≤ j.1 ∧ j.1 ≤ m + r then
        signPow (s * (j.1 - r) + (j.1 - r)) •
          TensorProduct.map
            ((castObj C₁ (by omega : (j.1 - r) + r = j.1)).toLinearMap.comp (f (j.1 - r)))
            ((castObj C₂ (by omega : m - (j.1 - r) + s = m + (r + s) - j.1)).toLinearMap.comp
              ((g (m - (j.1 - r))).comp ((C₂.d (m - (j.1 - r))).comp (castObj C₂ (by omega : (m + 1) - (j.1 - r) = m - (j.1 - r) + 1)).toLinearMap)))
            (x ⟨j.1 - r, by omega⟩)
      else 0) := by
  rw [tensorEndMap_apply]
  split_ifs with h
  · rw [tensorDiff_apply_p, map_add, map_zsmul, smul_add, ← mul_zsmul, ← signPow_add]
    congr 1
    · congr 1
      have hgoal : ∀ z : C₁.obj (j.1 - r + 1) ⊗[k] C₂.obj (m + 1 - (j.1 - r + 1)),
          TensorProduct.map
            ((castObj C₁ (by omega : (j.1 - r) + r = j.1)).toLinearMap.comp (f (j.1 - r)))
            ((castObj C₂ (by omega : m - (j.1 - r) + s = m + (r + s) - j.1)).toLinearMap.comp (g (m - (j.1 - r))))
            (TensorProduct.map (C₁.d (j.1 - r))
              (castObj C₂ (by omega : m + 1 - (j.1 - r + 1) = m - (j.1 - r))).toLinearMap z) =
          TensorProduct.map
            ((castObj C₁ (by omega : (j.1 - r) + r = j.1)).toLinearMap.comp ((f (j.1 - r)).comp (C₁.d (j.1 - r))))
            ((castObj C₂ (by omega : m + 1 - (j.1 - r + 1) + s = m + (r + s) - j.1)).toLinearMap.comp
              (g (m + 1 - (j.1 - r + 1)))) z := by
        intro z
        induction z using TensorProduct.induction_on with
        | zero => simp
        | tmul u v =>
          simp only [TensorProduct.map_tmul, LinearMap.comp_apply, LinearEquiv.coe_coe]
          congr 1
          have hcomm : ∀ (a b : Nat) (hab : a = b) (hb : b + s = m + (r + s) - j.1) (w : C₂.obj a),
              castObj C₂ hb (g b (castObj C₂ hab w)) =
              castObj C₂ (by omega : a + s = m + (r + s) - j.1) (g a w) := by
            intro a b hab hb w; subst hab; rfl
          exact hcomm (m + 1 - (j.1 - r + 1)) (m - (j.1 - r)) (by omega) (by omega) v
        | add a b ha hb => simp only [map_add, ha, hb]
      exact hgoal (x ⟨j.1 - r + 1, by omega⟩)
    · congr 1
      have hgoal : ∀ z : C₁.obj (j.1 - r) ⊗[k] C₂.obj (m + 1 - (j.1 - r)),
          TensorProduct.map
            ((castObj C₁ (by omega : (j.1 - r) + r = j.1)).toLinearMap.comp (f (j.1 - r)))
            ((castObj C₂ (by omega : m - (j.1 - r) + s = m + (r + s) - j.1)).toLinearMap.comp (g (m - (j.1 - r))))
            (TensorProduct.map (LinearMap.id : C₁.obj (j.1 - r) →ₗ[k] C₁.obj (j.1 - r))
              ((C₂.d (m - (j.1 - r))).comp
                (castObj C₂ (by omega : m + 1 - (j.1 - r) = m - (j.1 - r) + 1)).toLinearMap) z) =
          TensorProduct.map
            ((castObj C₁ (by omega : (j.1 - r) + r = j.1)).toLinearMap.comp (f (j.1 - r)))
            ((castObj C₂ (by omega : m - (j.1 - r) + s = m + (r + s) - j.1)).toLinearMap.comp
              ((g (m - (j.1 - r))).comp ((C₂.d (m - (j.1 - r))).comp
                (castObj C₂ (by omega : m + 1 - (j.1 - r) = m - (j.1 - r) + 1)).toLinearMap))) z := by
        intro z
        induction z using TensorProduct.induction_on with
        | zero => simp
        | tmul u v =>
          simp only [TensorProduct.map_tmul, LinearMap.id_apply, LinearMap.comp_apply, LinearEquiv.coe_coe]
        | add a b ha hb => simp only [map_add, ha, hb]
      exact hgoal (x ⟨j.1 - r, by omega⟩)
  · simp only [add_zero]

private theorem isChainMap_tensorEndMap {k : Type} [CommRing k] {C₁ C₂ : NonNegChainComplex k}
    {f : EndMap C₁ 0} {g : EndMap C₂ 0} (hf : IsChainMap f) (hg : IsChainMap g) :
    IsChainMap (tensorEndMap f g) := by
  intro m x; funext j
  have hL := tensorDiff_comp_tensorEndMap f g (m + 1) m rfl x j
  have hR := tensorEndMap_comp_tensorDiff f g m x j
  change (tensorComplex C₁ C₂).d m (castObj (tensorComplex C₁ C₂) rfl (tensorEndMap f g (m + 1) x)) j =
    tensorEndMap f g m ((tensorComplex C₁ C₂).d m x) j
  rw [hL, hR]
  have h1 : 0 ≤ j.1 + 1 ∧ j.1 + 1 ≤ m + 1 + 0 := ⟨Nat.zero_le _, by omega⟩
  have h2 : 0 ≤ j.1 ∧ j.1 ≤ m + 1 + 0 := ⟨Nat.zero_le _, by omega⟩
  have h3 : 0 ≤ j.1 ∧ j.1 ≤ m + 0 := ⟨Nat.zero_le _, by omega⟩
  rw [dif_pos h1, dif_pos h2, dif_pos h3, dif_pos h3]
  congr 1
  · simp only [Nat.zero_mul, signPow_zero, one_zsmul, Nat.sub_zero]
    generalize x ⟨j.1 + 1, by omega⟩ = z
    induction z using TensorProduct.induction_on with
    | zero => simp
    | tmul u v =>
      simp only [TensorProduct.map_tmul, LinearMap.comp_apply, LinearEquiv.coe_coe]
      have hfu : C₁.d j.1 (castObj C₁ (by omega : (j.1 + 1) + 0 = j.1 + 1) (f (j.1 + 1) u)) =
          castObj C₁ (by omega : j.1 + 0 = j.1) (f j.1 (C₁.d j.1 u)) := hf j.1 u
      rw [hfu]
    | add a b ha hb => simp only [map_add, ha, hb]
  · simp only [Nat.zero_mul, Nat.add_zero, Nat.zero_add, Nat.sub_zero]
    congr 1
    have hgoal : ∀ z : C₁.obj j.1 ⊗[k] C₂.obj (m + 1 - j.1),
        TensorProduct.map
          ((castObj C₁ (by omega : j.1 + 0 = j.1)).toLinearMap.comp (f j.1))
          ((C₂.d (m - j.1)).comp ((castObj C₂ (by have := j.2; omega : m + 1 - j.1 + 0 = m - j.1 + 1)).toLinearMap.comp (g (m + 1 - j.1)))) z =
        TensorProduct.map
          ((castObj C₁ (by omega : j.1 + 0 = j.1)).toLinearMap.comp (f j.1))
          ((castObj C₂ (by omega : m - j.1 + 0 = m + (0 + 0) - j.1)).toLinearMap.comp
            ((g (m - j.1)).comp ((C₂.d (m - j.1)).comp (castObj C₂ (by have := j.2; omega : m + 1 - j.1 = m - j.1 + 1)).toLinearMap))) z := by
      intro z
      induction z using TensorProduct.induction_on with
      | zero => simp
      | tmul u v =>
        simp only [TensorProduct.map_tmul, LinearMap.comp_apply, LinearEquiv.coe_coe]
        congr 1
        have hcomm : ∀ (a : Nat) (ha : a = m - j.1 + 1) (w : C₂.obj a),
            C₂.d (m - j.1) (castObj C₂ (by omega : a + 0 = m - j.1 + 1) (g a w)) =
            castObj C₂ (by omega : (m - j.1) + 0 = m + (0 + 0) - j.1)
              (g (m - j.1) (C₂.d (m - j.1) (castObj C₂ ha w))) := by
          intro a ha w; subst ha; exact hg (m - j.1) w
        exact hcomm (m + 1 - j.1) (by have := j.2; omega) v
      | add a b ha hb => simp only [map_add, ha, hb]
    exact hgoal (x ⟨j.1, by omega⟩)


private theorem diffEnd_tensorEndMap_zero_left {k : Type} [CommRing k] {C₁ C₂ : NonNegChainComplex k}
    {s : Nat} (f : EndMap C₁ 0) (hf : IsChainMap f) (g : EndMap C₂ (s + 1)) :
    diffEnd (castEnd (Nat.zero_add (s + 1)) (tensorEndMap f g)) =
      castEnd (Nat.zero_add s) (tensorEndMap f (diffEnd g)) := by
  apply endMap_ext; intro m x; funext j
  cases m with
  | zero =>
    change castObj (tensorComplex C₁ C₂) (Nat.zero_add s).symm
        ((tensorComplex C₁ C₂).d s
          (castObj (tensorComplex C₁ C₂) (Nat.zero_add (s + 1))
            (castEnd (Nat.zero_add (s + 1)) (tensorEndMap f g) 0 x))) j =
      castEnd (Nat.zero_add s) (tensorEndMap f (diffEnd g)) 0 x j
    rw [castEnd_apply, castEnd_apply, castObj_trans, castTensor_apply, castTensor_apply]
    rw [tensorDiff_comp_tensorEndMap f g 0 s (by omega) x ⟨j.1, by omega⟩, tensorEndMap_apply]
    dsimp only
    have h1 : ¬(0 ≤ j.1 + 1 ∧ j.1 + 1 ≤ 0 + 0) := by omega
    rw [dif_neg h1]; simp only [zero_add]
    by_cases hj : j.1 = 0
    · have h2 : 0 ≤ (⟨j.1, by omega⟩ : Fin (s + 1)).1 ∧ (⟨j.1, by omega⟩ : Fin (s + 1)).1 ≤ 0 + 0 := by
        dsimp only; omega
      have h3 : 0 ≤ (⟨j.1, by omega⟩ : Fin (0 + (0 + s) + 1)).1 ∧
          (⟨j.1, by omega⟩ : Fin (0 + (0 + s) + 1)).1 ≤ 0 + 0 := by dsimp only; omega
      rw [dif_pos h2, dif_pos h3]
      simp only [map_zsmul]
      have hsg : signPow (j.1 + (s + 1) * (j.1 - 0)) = signPow (s * (j.1 - 0)) := by
        rw [hj]; simp
      rw [hsg]
      congr 1
      generalize x ⟨j.1 - 0, by omega⟩ = z
      induction z using TensorProduct.induction_on with
      | zero => simp
      | tmul u v =>
        simp only [TensorProduct.map_tmul, LinearMap.id_apply, LinearMap.comp_apply, LinearEquiv.coe_coe]
        congr 1
        have hstep : ∀ (a : Nat) (ha : a = 0) (w : C₂.obj (0 - a)),
            castObj C₂ (by omega : s - j.1 = 0 + s - j.1)
              (C₂.d (s - j.1) (castObj C₂ (by omega : 0 - a + (s + 1) = s - j.1 + 1) (g (0 - a) w))) =
            castObj C₂ (by omega : 0 + (0 + s) - j.1 = 0 + s - j.1)
              (castObj C₂ (by omega : 0 - a + s = 0 + (0 + s) - j.1) (diffEnd g (0 - a) w)) := by
          intro a ha w; subst ha
          change castObj C₂ (by omega : s - j.1 = 0 + s - j.1)
              (C₂.d (s - j.1) (castObj C₂ (by omega : 0 - 0 + (s + 1) = s - j.1 + 1) (g 0 w))) =
            castObj C₂ (by omega : 0 + (0 + s) - j.1 = 0 + s - j.1)
              (castObj C₂ (by omega : 0 - 0 + s = 0 + (0 + s) - j.1)
                (castObj C₂ (Nat.zero_add s).symm (C₂.d s (castObj C₂ (Nat.zero_add (s + 1)) (g 0 w)))))
          rw [castObj_trans, castObj_trans,
            castObj_d C₂ (by omega : s - j.1 = 0 + s - j.1) (by omega : s - j.1 + 1 = 0 + s - j.1 + 1),
            castObj_d C₂ (by omega : s = 0 + s - j.1) (by omega : s + 1 = 0 + s - j.1 + 1),
            castObj_trans, castObj_trans]
        exact hstep (j.1 - 0) (by omega) v
      | add a b ha hb => simp only [map_add, ha, hb]
    · have h2 : ¬(0 ≤ (⟨j.1, by omega⟩ : Fin (s + 1)).1 ∧ (⟨j.1, by omega⟩ : Fin (s + 1)).1 ≤ 0 + 0) := by
        dsimp only; omega
      have h3 : ¬(0 ≤ (⟨j.1, by omega⟩ : Fin (0 + (0 + s) + 1)).1 ∧
          (⟨j.1, by omega⟩ : Fin (0 + (0 + s) + 1)).1 ≤ 0 + 0) := by dsimp only; omega
      rw [dif_neg h2, dif_neg h3, map_zero, map_zero]
  | succ m =>
    change (tensorComplex C₁ C₂).d ((m + 1) + s)
        (castEnd (Nat.zero_add (s + 1)) (tensorEndMap f g) (m + 1) x) j -
      signPow (s + 1) •
        castObj (tensorComplex C₁ C₂) (by omega : m + (s + 1) = (m + 1) + s)
          (castEnd (Nat.zero_add (s + 1)) (tensorEndMap f g) m ((tensorComplex C₁ C₂).d m x)) j =
      castEnd (Nat.zero_add s) (tensorEndMap f (diffEnd g)) (m + 1) x j
    rw [castEnd_apply, castEnd_apply, castEnd_apply, castObj_trans, castTensor_apply, castTensor_apply]
    rw [tensorDiff_comp_tensorEndMap f g (m + 1) ((m + 1) + s) (by omega) x j,
      tensorEndMap_comp_tensorDiff f g m x ⟨j.1, by omega⟩, tensorEndMap_apply]
    rw [map_add, smul_add]
    have ht1 : (if h1 : 0 ≤ j.1 + 1 ∧ j.1 + 1 ≤ m + 1 + 0 then
        signPow ((s + 1) * (j.1 + 1 - 0)) •
          TensorProduct.map
            ((C₁.d j.1).comp ((castObj C₁ (by omega : (j.1 + 1 - 0) + 0 = j.1 + 1)).toLinearMap.comp (f (j.1 + 1 - 0))))
            ((castObj C₂ (by omega : m + 1 - (j.1 + 1 - 0) + (s + 1) = m + 1 + s - j.1)).toLinearMap.comp (g (m + 1 - (j.1 + 1 - 0))))
            (x ⟨j.1 + 1 - 0, by omega⟩)
      else 0) =
      signPow (s + 1) •
        TensorProduct.map (LinearMap.id : C₁.obj j.1 →ₗ[k] C₁.obj j.1)
          (castObj C₂ (by omega : m + (0 + (s + 1)) - j.1 = m + 1 + s - j.1)).toLinearMap
          (if h1 : 0 ≤ j.1 ∧ j.1 ≤ m + 0 then
            signPow ((s + 1) * (j.1 - 0)) •
              TensorProduct.map
                ((castObj C₁ (by omega : (j.1 - 0) + 0 = j.1)).toLinearMap.comp
                  ((f (j.1 - 0)).comp (C₁.d (j.1 - 0))))
                ((castObj C₂ (by omega : m + 1 - (j.1 - 0 + 1) + (s + 1) = m + (0 + (s + 1)) - j.1)).toLinearMap.comp
                  (g (m + 1 - (j.1 - 0 + 1))))
                (x ⟨j.1 - 0 + 1, by omega⟩)
          else 0) := by
      by_cases hj : j.1 ≤ m
      · have ha : 0 ≤ j.1 + 1 ∧ j.1 + 1 ≤ m + 1 + 0 := ⟨Nat.zero_le _, by omega⟩
        have hb : 0 ≤ j.1 ∧ j.1 ≤ m + 0 := ⟨Nat.zero_le _, by omega⟩
        rw [dif_pos ha, dif_pos hb, map_zsmul, ← mul_zsmul, ← signPow_add]
        have hsg : signPow ((s + 1) * (j.1 + 1 - 0)) = signPow (s + 1 + (s + 1) * (j.1 - 0)) := by
          apply signPow_mod_two; have : (s + 1) * (j.1 + 1 - 0) = s + 1 + (s + 1) * (j.1 - 0) := by
            simp only [Nat.sub_zero]; ring
          rw [this]
        rw [hsg]; congr 1
        simp only [Nat.sub_zero]
        generalize x ⟨j.1 + 1, by omega⟩ = z
        induction z using TensorProduct.induction_on with
        | zero => simp
        | tmul u v =>
          simp only [TensorProduct.map_tmul, LinearMap.id_apply, LinearMap.comp_apply, LinearEquiv.coe_coe,
            castObj_trans]
          have hfu : C₁.d j.1 (castObj C₁ (by omega : (j.1 + 1) + 0 = j.1 + 1) (f (j.1 + 1) u)) =
              castObj C₁ (by omega : j.1 + 0 = j.1) (f j.1 (C₁.d j.1 u)) := hf j.1 u
          rw [hfu]
        | add a b ha hb => simp only [map_add, ha, hb]
      · have ha : ¬(0 ≤ j.1 + 1 ∧ j.1 + 1 ≤ m + 1 + 0) := by omega
        have hb : ¬(0 ≤ j.1 ∧ j.1 ≤ m + 0) := by omega
        rw [dif_neg ha, dif_neg hb, map_zero, smul_zero]
    rw [ht1]
    have hcancel : ∀ {M : Type} [AddCommGroup M] (a b c d : M), (a + b) - (a + c) = d ↔ b - c = d := by
      intro M _ a b c d; constructor <;> intro h <;> [ (have := h; abel_nf at this ⊢; exact this) ; (rw [← h]; abel) ]
    rw [hcancel]
    dsimp only
    by_cases hj : j.1 ≤ m + 1
    · have h2 : 0 ≤ j.1 ∧ j.1 ≤ m + 1 + 0 := ⟨Nat.zero_le _, by omega⟩
      rw [dif_pos h2, dif_pos h2]
      by_cases hjm : j.1 ≤ m
      · have h4 : 0 ≤ j.1 ∧ j.1 ≤ m + 0 := ⟨Nat.zero_le _, by omega⟩
        rw [dif_pos h4, map_zsmul, map_zsmul, ← mul_zsmul, ← signPow_add]
        have hsg1 : signPow (j.1 + (s + 1) * (j.1 - 0)) = signPow (s * (j.1 - 0)) := by
          apply signPow_mod_two
          have : j.1 + (s + 1) * (j.1 - 0) = s * (j.1 - 0) + 2 * j.1 := by simp only [Nat.sub_zero]; ring
          omega
        have hsg2 : signPow (s + 1 + ((s + 1) * (j.1 - 0) + (j.1 - 0))) =
            signPow (s * (j.1 - 0)) * signPow (s + 1) := by
          rw [← signPow_add]; apply signPow_mod_two
          have : s + 1 + ((s + 1) * (j.1 - 0) + (j.1 - 0)) = s * (j.1 - 0) + (s + 1) + 2 * j.1 := by
            simp only [Nat.sub_zero]; ring
          omega
        rw [hsg1, hsg2, mul_zsmul, ← smul_sub]
        congr 1
        generalize x ⟨j.1, by omega⟩ = z
        induction z using TensorProduct.induction_on with
        | zero => simp
        | tmul u v =>
          simp only [TensorProduct.map_tmul, LinearMap.id_apply, LinearMap.comp_apply, LinearEquiv.coe_coe,
            castObj_trans, ← tmul_zsmul_right, ← TensorProduct.tmul_sub]
          congr 1
          have hstep : ∀ (a : Nat) (ha : a = m - j.1 + 1) (w : C₂.obj a),
              C₂.d (m + 1 + s - j.1) (castObj C₂ (by omega : a + (s + 1) = m + 1 + s - j.1 + 1) (g a w)) -
                signPow (s + 1) • castObj C₂ (by omega : m - j.1 + (s + 1) = m + 1 + s - j.1)
                  (g (m - j.1) (C₂.d (m - j.1) (castObj C₂ ha w))) =
              castObj C₂ (by omega : a + s = m + 1 + s - j.1) (diffEnd g a w) := by
            intro a ha w; subst ha
            change C₂.d (m + 1 + s - j.1)
                (castObj C₂ (by omega : (m - j.1 + 1) + (s + 1) = m + 1 + s - j.1 + 1) (g (m - j.1 + 1) w)) -
              signPow (s + 1) • castObj C₂ (by omega : m - j.1 + (s + 1) = m + 1 + s - j.1)
                (g (m - j.1) (C₂.d (m - j.1) w)) =
              castObj C₂ (by omega : (m - j.1 + 1) + s = m + 1 + s - j.1)
                (C₂.d ((m - j.1 + 1) + s) (g (m - j.1 + 1) w) -
                  signPow (s + 1) • castObj C₂ (by omega : (m - j.1) + (s + 1) = (m - j.1 + 1) + s)
                    (g (m - j.1) (C₂.d (m - j.1) w)))
            rw [map_sub, map_zsmul, castObj_trans]
            rw [castObj_d C₂ (by omega : (m - j.1 + 1) + s = m + 1 + s - j.1)
              (by omega : (m - j.1 + 1) + (s + 1) = m + 1 + s - j.1 + 1)]
          exact hstep (m + 1 - j.1) (by omega) v
        | add a b ha hb => simp only [map_add, smul_add]; rw [← ha, ← hb]; abel
      · have hjeq : j.1 = m + 1 := by omega
        have h4 : ¬(0 ≤ j.1 ∧ j.1 ≤ m + 0) := by omega
        rw [dif_neg h4, map_zero, smul_zero, sub_zero, map_zsmul]
        have hsg1 : signPow (j.1 + (s + 1) * (j.1 - 0)) = signPow (s * (j.1 - 0)) := by
          apply signPow_mod_two
          have : j.1 + (s + 1) * (j.1 - 0) = s * (j.1 - 0) + 2 * j.1 := by simp only [Nat.sub_zero]; ring
          omega
        rw [hsg1]; congr 1
        generalize x ⟨j.1, by omega⟩ = z
        induction z using TensorProduct.induction_on with
        | zero => simp
        | tmul u v =>
          simp only [TensorProduct.map_tmul, LinearMap.id_apply, LinearMap.comp_apply, LinearEquiv.coe_coe,
            castObj_trans]
          congr 1
          have hstep : ∀ (a : Nat) (ha : a = 0) (w : C₂.obj a),
              C₂.d (m + 1 + s - j.1) (castObj C₂ (by omega : a + (s + 1) = m + 1 + s - j.1 + 1) (g a w)) =
              castObj C₂ (by omega : a + s = m + 1 + s - j.1) (diffEnd g a w) := by
            intro a ha w; subst ha
            change C₂.d (m + 1 + s - j.1) (castObj C₂ (by omega : 0 + (s + 1) = m + 1 + s - j.1 + 1) (g 0 w)) =
              castObj C₂ (by omega : 0 + s = m + 1 + s - j.1)
                (castObj C₂ (Nat.zero_add s).symm (C₂.d s (castObj C₂ (Nat.zero_add (s + 1)) (g 0 w))))
            rw [castObj_trans, castObj_d C₂ (by omega : s = m + 1 + s - j.1) (by omega : s + 1 = m + 1 + s - j.1 + 1),
              castObj_trans]
          exact hstep (m + 1 - j.1) (by omega) v
        | add a b ha hb => simp only [map_add, ha, hb]
    · have h2 : ¬(0 ≤ j.1 ∧ j.1 ≤ m + 1 + 0) := by omega
      have h4 : ¬(0 ≤ j.1 ∧ j.1 ≤ m + 0) := by omega
      rw [dif_neg h2, dif_neg h4, dif_neg h2, map_zero, smul_zero, sub_zero, map_zero]


private theorem diffEnd_tensorEndMap_zero_right {k : Type} [CommRing k] {C₁ C₂ : NonNegChainComplex k}
    {r : Nat} (f : EndMap C₁ (r + 1)) (g : EndMap C₂ 0) (hg : IsChainMap g) :
    diffEnd (castEnd (Nat.add_zero (r + 1)) (tensorEndMap f g)) =
      castEnd (Nat.add_zero r) (tensorEndMap (diffEnd f) g) := by
  apply endMap_ext; intro m x; funext j
  cases m with
  | zero =>
    change castObj (tensorComplex C₁ C₂) (Nat.zero_add r).symm
        ((tensorComplex C₁ C₂).d r
          (castObj (tensorComplex C₁ C₂) (Nat.zero_add (r + 1))
            (castEnd (Nat.add_zero (r + 1)) (tensorEndMap f g) 0 x))) j =
      castEnd (Nat.add_zero r) (tensorEndMap (diffEnd f) g) 0 x j
    rw [castEnd_apply, castEnd_apply, castObj_trans, castTensor_apply, castTensor_apply]
    rw [tensorDiff_comp_tensorEndMap f g 0 r (by omega) x ⟨j.1, by omega⟩, tensorEndMap_apply]
    dsimp only
    have h2 : ¬(r + 1 ≤ j.1 ∧ j.1 ≤ 0 + (r + 1)) := by have := j.2; omega
    rw [dif_neg h2, add_zero]
    by_cases hj : j.1 = r
    · have h1 : r + 1 ≤ j.1 + 1 ∧ j.1 + 1 ≤ 0 + (r + 1) := by omega
      have h3 : r ≤ j.1 ∧ j.1 ≤ 0 + r := by omega
      rw [dif_pos h1, dif_pos h3]
      simp only [Nat.zero_mul, signPow_zero, one_zsmul]
      have hgoal : ∀ z : C₁.obj 0 ⊗[k] C₂.obj (0 - 0),
          TensorProduct.map (LinearMap.id : C₁.obj j.1 →ₗ[k] C₁.obj j.1)
            (castObj C₂ (by omega : r - j.1 = 0 + r - j.1)).toLinearMap
            (TensorProduct.map
              ((C₁.d j.1).comp ((castObj C₁ (by omega : 0 + (r + 1) = j.1 + 1)).toLinearMap.comp (f 0)))
              ((castObj C₂ (by omega : 0 - 0 + 0 = r - j.1)).toLinearMap.comp (g (0 - 0))) z) =
          TensorProduct.map (LinearMap.id : C₁.obj j.1 →ₗ[k] C₁.obj j.1)
            (castObj C₂ (by omega : 0 + (r + 0) - j.1 = 0 + r - j.1)).toLinearMap
            (TensorProduct.map
              ((castObj C₁ (by omega : 0 + r = j.1)).toLinearMap.comp (diffEnd f 0))
              ((castObj C₂ (by omega : 0 - 0 + 0 = 0 + (r + 0) - j.1)).toLinearMap.comp (g (0 - 0))) z) := by
        intro z
        induction z using TensorProduct.induction_on with
        | zero => simp
        | tmul u v =>
          simp only [TensorProduct.map_tmul, LinearMap.id_apply, LinearMap.comp_apply, LinearEquiv.coe_coe,
            castObj_trans]
          have hstep : C₁.d j.1 (castObj C₁ (by omega : 0 + (r + 1) = j.1 + 1) (f 0 u)) =
              castObj C₁ (by omega : 0 + r = j.1) (diffEnd f 0 u) := by
            change C₁.d j.1 (castObj C₁ (by omega : 0 + (r + 1) = j.1 + 1) (f 0 u)) =
              castObj C₁ (by omega : 0 + r = j.1)
                (castObj C₁ (Nat.zero_add r).symm (C₁.d r (castObj C₁ (Nat.zero_add (r + 1)) (f 0 u))))
            rw [castObj_trans, castObj_d C₁ (by omega : r = j.1) (by omega : r + 1 = j.1 + 1), castObj_trans]
          rw [hstep]
        | add a b ha hb => simp only [map_add, ha, hb]
      have hstep_idx : ∀ (i₁ i₂ : Fin 1) (h1' : i₁.1 = 0) (h2' : i₂.1 = 0),
          TensorProduct.map (LinearMap.id : C₁.obj j.1 →ₗ[k] C₁.obj j.1)
            (castObj C₂ (by omega : r - j.1 = 0 + r - j.1)).toLinearMap
            (TensorProduct.map
              ((C₁.d j.1).comp ((castObj C₁ (by omega : i₁.1 + (r + 1) = j.1 + 1)).toLinearMap.comp (f i₁.1)))
              ((castObj C₂ (by omega : 0 - i₁.1 + 0 = r - j.1)).toLinearMap.comp (g (0 - i₁.1))) (x i₁)) =
          TensorProduct.map (LinearMap.id : C₁.obj j.1 →ₗ[k] C₁.obj j.1)
            (castObj C₂ (by omega : 0 + (r + 0) - j.1 = 0 + r - j.1)).toLinearMap
            (TensorProduct.map
              ((castObj C₁ (by omega : i₂.1 + r = j.1)).toLinearMap.comp (diffEnd f i₂.1))
              ((castObj C₂ (by omega : 0 - i₂.1 + 0 = 0 + (r + 0) - j.1)).toLinearMap.comp (g (0 - i₂.1))) (x i₂)) := by
        intro i₁ i₂ h1' h2'
        have h12 : i₁ = i₂ := Fin.ext (by omega)
        subst h12
        have aux : ∀ (n : Nat) (hn : n = 0) (z : C₁.obj n ⊗[k] C₂.obj (0 - n)),
            TensorProduct.map (LinearMap.id : C₁.obj j.1 →ₗ[k] C₁.obj j.1)
              (castObj C₂ (by omega : r - j.1 = 0 + r - j.1)).toLinearMap
              (TensorProduct.map
                ((C₁.d j.1).comp ((castObj C₁ (by omega : n + (r + 1) = j.1 + 1)).toLinearMap.comp (f n)))
                ((castObj C₂ (by omega : 0 - n + 0 = r - j.1)).toLinearMap.comp (g (0 - n))) z) =
            TensorProduct.map (LinearMap.id : C₁.obj j.1 →ₗ[k] C₁.obj j.1)
              (castObj C₂ (by omega : 0 + (r + 0) - j.1 = 0 + r - j.1)).toLinearMap
              (TensorProduct.map
                ((castObj C₁ (by omega : n + r = j.1)).toLinearMap.comp (diffEnd f n))
                ((castObj C₂ (by omega : 0 - n + 0 = 0 + (r + 0) - j.1)).toLinearMap.comp (g (0 - n))) z) := by
          intro n hn z; subst hn; exact hgoal z
        exact aux i₁.1 h1' (x i₁)
      exact hstep_idx ⟨j.1 + 1 - (r + 1), by omega⟩ ⟨j.1 - r, by omega⟩ (by dsimp only; omega) (by dsimp only; omega)
    · have h1 : ¬(r + 1 ≤ j.1 + 1 ∧ j.1 + 1 ≤ 0 + (r + 1)) := by omega
      have h3 : ¬(r ≤ j.1 ∧ j.1 ≤ 0 + r) := by omega
      rw [dif_neg h1, dif_neg h3, map_zero, map_zero]
  | succ m =>
    change (tensorComplex C₁ C₂).d ((m + 1) + r)
        (castEnd (Nat.add_zero (r + 1)) (tensorEndMap f g) (m + 1) x) j -
      signPow (r + 1) •
        castObj (tensorComplex C₁ C₂) (by omega : m + (r + 1) = (m + 1) + r)
          (castEnd (Nat.add_zero (r + 1)) (tensorEndMap f g) m ((tensorComplex C₁ C₂).d m x)) j =
      castEnd (Nat.add_zero r) (tensorEndMap (diffEnd f) g) (m + 1) x j
    rw [castEnd_apply, castEnd_apply, castEnd_apply, castObj_trans, castTensor_apply, castTensor_apply]
    rw [tensorDiff_comp_tensorEndMap f g (m + 1) ((m + 1) + r) (by omega) x j,
      tensorEndMap_comp_tensorDiff f g m x ⟨j.1, by omega⟩, tensorEndMap_apply]
    rw [map_add, smul_add]
    dsimp only
    have ht2 : (if h2 : r + 1 ≤ j.1 ∧ j.1 ≤ m + 1 + (r + 1) then
        signPow (j.1 + 0 * (j.1 - (r + 1))) •
          TensorProduct.map
            ((castObj C₁ (by omega : (j.1 - (r + 1)) + (r + 1) = j.1)).toLinearMap.comp (f (j.1 - (r + 1))))
            ((C₂.d (m + 1 + r - j.1)).comp
              ((castObj C₂ (by have := j.2; omega : m + 1 - (j.1 - (r + 1)) + 0 = m + 1 + r - j.1 + 1)).toLinearMap.comp
                (g (m + 1 - (j.1 - (r + 1))))))
            (x ⟨j.1 - (r + 1), by omega⟩)
      else 0) =
      signPow (r + 1) •
        TensorProduct.map (LinearMap.id : C₁.obj j.1 →ₗ[k] C₁.obj j.1)
          (castObj C₂ (by omega : m + ((r + 1) + 0) - j.1 = m + 1 + r - j.1)).toLinearMap
          (if h2 : r + 1 ≤ j.1 ∧ j.1 ≤ m + (r + 1) then
            signPow (0 * (j.1 - (r + 1)) + (j.1 - (r + 1))) •
              TensorProduct.map
                ((castObj C₁ (by omega : (j.1 - (r + 1)) + (r + 1) = j.1)).toLinearMap.comp (f (j.1 - (r + 1))))
                ((castObj C₂ (by omega : m - (j.1 - (r + 1)) + 0 = m + ((r + 1) + 0) - j.1)).toLinearMap.comp
                  ((g (m - (j.1 - (r + 1)))).comp ((C₂.d (m - (j.1 - (r + 1)))).comp
                    (castObj C₂ (by omega : m + 1 - (j.1 - (r + 1)) = m - (j.1 - (r + 1)) + 1)).toLinearMap)))
                (x ⟨j.1 - (r + 1), by omega⟩)
          else 0) := by
      by_cases hj : r + 1 ≤ j.1
      · have h2a : r + 1 ≤ j.1 ∧ j.1 ≤ m + 1 + (r + 1) := ⟨hj, by have := j.2; omega⟩
        have h2b : r + 1 ≤ j.1 ∧ j.1 ≤ m + (r + 1) := ⟨hj, by have := j.2; omega⟩
        rw [dif_pos h2a, dif_pos h2b, map_zsmul, ← mul_zsmul, ← signPow_add]
        have hsg : signPow (j.1 + 0 * (j.1 - (r + 1))) = signPow (r + 1 + (0 * (j.1 - (r + 1)) + (j.1 - (r + 1)))) := by
          apply signPow_mod_two; omega
        rw [hsg]; congr 1
        generalize x ⟨j.1 - (r + 1), by omega⟩ = z
        induction z using TensorProduct.induction_on with
        | zero => simp
        | tmul u v =>
          simp only [TensorProduct.map_tmul, LinearMap.id_apply, LinearMap.comp_apply, LinearEquiv.coe_coe,
            castObj_trans]
          congr 1
          have hcomm : ∀ (a : Nat) (ha : a = m - (j.1 - (r + 1)) + 1) (w : C₂.obj a),
              C₂.d (m + 1 + r - j.1) (castObj C₂ (by have := j.2; omega : a + 0 = m + 1 + r - j.1 + 1) (g a w)) =
              castObj C₂ (by have := j.2; omega : m - (j.1 - (r + 1)) + 0 = m + 1 + r - j.1)
                (g (m - (j.1 - (r + 1))) (C₂.d (m - (j.1 - (r + 1))) (castObj C₂ ha w))) := by
            intro a ha w; subst ha
            have heq : m + 1 + r - j.1 = m - (j.1 - (r + 1)) := by have := j.2; omega
            have hstep : ∀ (b : Nat) (hb : m - (j.1 - (r + 1)) = b) (w' : C₂.obj (b + 1)),
                C₂.d b (castObj C₂ (by omega : (b + 1) + 0 = b + 1) (g (b + 1) w')) =
                castObj C₂ (by omega : b + 0 = b) (g b (C₂.d b w')) := by
              intro b _ w'; exact hg b w'
            have := hstep (m - (j.1 - (r + 1))) rfl w
            have hstep2 : ∀ (b c : Nat) (hbc : b = c) (w' : C₂.obj (b + 1)),
                C₂.d c (castObj C₂ (by omega : (b + 1) + 0 = c + 1) (g (b + 1) w')) =
                castObj C₂ (by omega : b + 0 = c) (g b (C₂.d b w')) := by
              intro b c hbc w'; subst hbc; exact hg b w'
            exact hstep2 (m - (j.1 - (r + 1))) (m + 1 + r - j.1) heq.symm w
          exact hcomm (m + 1 - (j.1 - (r + 1))) (by have := j.2; omega) v
        | add a b ha hb => simp only [map_add, ha, hb]
      · have h2a : ¬(r + 1 ≤ j.1 ∧ j.1 ≤ m + 1 + (r + 1)) := by omega
        have h2b : ¬(r + 1 ≤ j.1 ∧ j.1 ≤ m + (r + 1)) := by omega
        rw [dif_neg h2a, dif_neg h2b, map_zero, smul_zero]
    rw [ht2]
    have hcancel : ∀ {M : Type} [AddCommGroup M] (a b c d : M), (a + b) - (c + b) = d ↔ a - c = d := by
      intro M _ a b c d; constructor <;> intro h <;> [ (have := h; abel_nf at this ⊢; exact this) ; (rw [← h]; abel) ]
    rw [hcancel]
    by_cases hj : r ≤ j.1
    · have h1 : r + 1 ≤ j.1 + 1 ∧ j.1 + 1 ≤ m + 1 + (r + 1) := ⟨by omega, by have := j.2; omega⟩
      have h3 : r ≤ j.1 ∧ j.1 ≤ m + 1 + r := ⟨hj, by have := j.2; omega⟩
      rw [dif_pos h1, dif_pos h3]
      simp only [Nat.zero_mul, signPow_zero, one_zsmul]
      by_cases hjr : r + 1 ≤ j.1
      · have h4 : r + 1 ≤ j.1 ∧ j.1 ≤ m + (r + 1) := ⟨hjr, by have := j.2; omega⟩
        rw [dif_pos h4]
        have hsub : j.1 + 1 - (r + 1) = j.1 - r := by omega
        have hsub' : j.1 - (r + 1) + 1 = j.1 - r := by omega
        have hgoal : ∀ (a b c : Nat) (ha : a = j.1 - r) (hb : b = j.1 - r) (hc : c + 1 = j.1 - r)
            (z : C₁.obj (j.1 - r) ⊗[k] C₂.obj (m + 1 - (j.1 - r))),
            TensorProduct.map
              ((C₁.d j.1).comp ((castObj C₁ (by omega : (j.1 - r) + (r + 1) = j.1 + 1)).toLinearMap.comp (f (j.1 - r))))
              ((castObj C₂ (by omega : m + 1 - (j.1 - r) + 0 = m + 1 + r - j.1)).toLinearMap.comp (g (m + 1 - (j.1 - r)))) z -
            signPow (r + 1) •
              TensorProduct.map (LinearMap.id : C₁.obj j.1 →ₗ[k] C₁.obj j.1)
                (castObj C₂ (by omega : m + ((r + 1) + 0) - j.1 = m + 1 + r - j.1)).toLinearMap
                (TensorProduct.map
                  ((castObj C₁ (by omega : c + (r + 1) = j.1)).toLinearMap.comp ((f c).comp ((C₁.d c).comp (castObj C₁ (by omega : j.1 - r = c + 1)).toLinearMap)))
                  ((castObj C₂ (by omega : m + 1 - (j.1 - r) + 0 = m + ((r + 1) + 0) - j.1)).toLinearMap.comp (g (m + 1 - (j.1 - r)))) z) =
            TensorProduct.map (LinearMap.id : C₁.obj j.1 →ₗ[k] C₁.obj j.1)
              (castObj C₂ (by omega : m + 1 + (r + 0) - j.1 = m + 1 + r - j.1)).toLinearMap
              (TensorProduct.map
                ((castObj C₁ (by omega : (j.1 - r) + r = j.1)).toLinearMap.comp (diffEnd f (j.1 - r)))
                ((castObj C₂ (by omega : m + 1 - (j.1 - r) + 0 = m + 1 + (r + 0) - j.1)).toLinearMap.comp (g (m + 1 - (j.1 - r)))) z) := by
          intro a b c _ _ hc z
          induction z using TensorProduct.induction_on with
          | zero => simp
          | tmul u v =>
            simp only [TensorProduct.map_tmul, LinearMap.id_apply, LinearMap.comp_apply, LinearEquiv.coe_coe,
              castObj_trans, ← tmul_zsmul_left, ← TensorProduct.sub_tmul]
            congr 1
            have hstep : ∀ (d : Nat) (hd : d = c + 1) (u' : C₁.obj d),
                C₁.d j.1 (castObj C₁ (by omega : d + (r + 1) = j.1 + 1) (f d u')) -
                  signPow (r + 1) • castObj C₁ (by omega : c + (r + 1) = j.1)
                    (f c (C₁.d c (castObj C₁ hd u'))) =
                castObj C₁ (by omega : d + r = j.1) (diffEnd f d u') := by
              intro d hd u'; subst hd
              change C₁.d j.1 (castObj C₁ (by omega : (c + 1) + (r + 1) = j.1 + 1) (f (c + 1) u')) -
                signPow (r + 1) • castObj C₁ (by omega : c + (r + 1) = j.1) (f c (C₁.d c u')) =
                castObj C₁ (by omega : (c + 1) + r = j.1)
                  (C₁.d ((c + 1) + r) (f (c + 1) u') -
                    signPow (r + 1) • castObj C₁ (by omega : c + (r + 1) = (c + 1) + r) (f c (C₁.d c u')))
              rw [map_sub, map_zsmul, castObj_trans]
              rw [castObj_d C₁ (by omega : (c + 1) + r = j.1) (by omega : (c + 1) + (r + 1) = j.1 + 1)]
            exact hstep (j.1 - r) hc.symm u
          | add a' b' ha' hb' => simp only [map_add, smul_add]; rw [← ha', ← hb']; abel
        have hfin1 : (⟨j.1 + 1 - (r + 1), by omega⟩ : Fin (m + 2)) = ⟨j.1 - r, by omega⟩ := Fin.ext (by dsimp only; omega)
        have hfin2 : (⟨j.1 - (r + 1) + 1, by omega⟩ : Fin (m + 2)) = ⟨j.1 - r, by omega⟩ := Fin.ext (by dsimp only; omega)
        have hstep_idx : ∀ (i₁ i₂ i₃ : Fin (m + 2)) (h13 : i₁ = i₃) (h23 : i₂ = i₃)
            (hi3 : i₃.1 = j.1 - r) (hc : (j.1 - (r + 1)) + 1 = i₃.1),
            TensorProduct.map
              ((C₁.d j.1).comp ((castObj C₁ (by omega : i₁.1 + (r + 1) = j.1 + 1)).toLinearMap.comp (f i₁.1)))
              ((castObj C₂ (by omega : m + 1 - i₁.1 + 0 = m + 1 + r - j.1)).toLinearMap.comp (g (m + 1 - i₁.1))) (x i₁) -
            signPow (r + 1) •
              TensorProduct.map (LinearMap.id : C₁.obj j.1 →ₗ[k] C₁.obj j.1)
                (castObj C₂ (by omega : m + ((r + 1) + 0) - j.1 = m + 1 + r - j.1)).toLinearMap
                (TensorProduct.map
                  ((castObj C₁ (by omega : (j.1 - (r + 1)) + (r + 1) = j.1)).toLinearMap.comp
                    ((f (j.1 - (r + 1))).comp ((C₁.d (j.1 - (r + 1))).comp (castObj C₁ (by omega : i₂.1 = j.1 - (r + 1) + 1)).toLinearMap)))
                  ((castObj C₂ (by omega : m + 1 - i₂.1 + 0 = m + ((r + 1) + 0) - j.1)).toLinearMap.comp (g (m + 1 - i₂.1))) (x i₂)) =
            TensorProduct.map (LinearMap.id : C₁.obj j.1 →ₗ[k] C₁.obj j.1)
              (castObj C₂ (by omega : m + 1 + (r + 0) - j.1 = m + 1 + r - j.1)).toLinearMap
              (TensorProduct.map
                ((castObj C₁ (by omega : i₃.1 + r = j.1)).toLinearMap.comp (diffEnd f i₃.1))
                ((castObj C₂ (by omega : m + 1 - i₃.1 + 0 = m + 1 + (r + 0) - j.1)).toLinearMap.comp (g (m + 1 - i₃.1))) (x i₃)) := by
          intro i₁ i₂ i₃ h13 h23 hi3 hc; subst h13; subst h23
          have hfin_val : ∀ (n : Nat) (hn : n = j.1 - r) (z : C₁.obj n ⊗[k] C₂.obj (m + 1 - n)),
              TensorProduct.map
                ((C₁.d j.1).comp ((castObj C₁ (by omega : n + (r + 1) = j.1 + 1)).toLinearMap.comp (f n)))
                ((castObj C₂ (by omega : m + 1 - n + 0 = m + 1 + r - j.1)).toLinearMap.comp (g (m + 1 - n))) z -
              signPow (r + 1) •
                TensorProduct.map (LinearMap.id : C₁.obj j.1 →ₗ[k] C₁.obj j.1)
                  (castObj C₂ (by omega : m + ((r + 1) + 0) - j.1 = m + 1 + r - j.1)).toLinearMap
                  (TensorProduct.map
                    ((castObj C₁ (by omega : (j.1 - (r + 1)) + (r + 1) = j.1)).toLinearMap.comp
                      ((f (j.1 - (r + 1))).comp ((C₁.d (j.1 - (r + 1))).comp (castObj C₁ (by omega : n = j.1 - (r + 1) + 1)).toLinearMap)))
                    ((castObj C₂ (by omega : m + 1 - n + 0 = m + ((r + 1) + 0) - j.1)).toLinearMap.comp (g (m + 1 - n))) z) =
              TensorProduct.map (LinearMap.id : C₁.obj j.1 →ₗ[k] C₁.obj j.1)
                (castObj C₂ (by omega : m + 1 + (r + 0) - j.1 = m + 1 + r - j.1)).toLinearMap
                (TensorProduct.map
                  ((castObj C₁ (by omega : n + r = j.1)).toLinearMap.comp (diffEnd f n))
                  ((castObj C₂ (by omega : m + 1 - n + 0 = m + 1 + (r + 0) - j.1)).toLinearMap.comp (g (m + 1 - n))) z) := by
            intro n hn z; subst hn; exact hgoal (j.1 - r) (j.1 - r) (j.1 - (r + 1)) rfl rfl (by omega) z
          exact hfin_val _ hi3 (x _)
        exact hstep_idx ⟨j.1 + 1 - (r + 1), by omega⟩ ⟨j.1 - (r + 1) + 1, by omega⟩ ⟨j.1 - r, by omega⟩ hfin1 hfin2 rfl (by omega)
      · have hjeq : j.1 = r := by omega
        have h4 : ¬(r + 1 ≤ j.1 ∧ j.1 ≤ m + (r + 1)) := by omega
        rw [dif_neg h4, map_zero, smul_zero, sub_zero]
        have hgoal : ∀ z : C₁.obj 0 ⊗[k] C₂.obj (m + 1 - 0),
            TensorProduct.map
              ((C₁.d j.1).comp ((castObj C₁ (by omega : 0 + (r + 1) = j.1 + 1)).toLinearMap.comp (f 0)))
              ((castObj C₂ (by omega : m + 1 - 0 + 0 = m + 1 + r - j.1)).toLinearMap.comp (g (m + 1 - 0))) z =
            TensorProduct.map (LinearMap.id : C₁.obj j.1 →ₗ[k] C₁.obj j.1)
              (castObj C₂ (by omega : m + 1 + (r + 0) - j.1 = m + 1 + r - j.1)).toLinearMap
              (TensorProduct.map
                ((castObj C₁ (by omega : 0 + r = j.1)).toLinearMap.comp (diffEnd f 0))
                ((castObj C₂ (by omega : m + 1 - 0 + 0 = m + 1 + (r + 0) - j.1)).toLinearMap.comp (g (m + 1 - 0))) z) := by
          intro z
          induction z using TensorProduct.induction_on with
          | zero => simp
          | tmul u v =>
            simp only [TensorProduct.map_tmul, LinearMap.id_apply, LinearMap.comp_apply, LinearEquiv.coe_coe,
              castObj_trans]
            have hstep : C₁.d j.1 (castObj C₁ (by omega : 0 + (r + 1) = j.1 + 1) (f 0 u)) =
                castObj C₁ (by omega : 0 + r = j.1) (diffEnd f 0 u) := by
              change C₁.d j.1 (castObj C₁ (by omega : 0 + (r + 1) = j.1 + 1) (f 0 u)) =
                castObj C₁ (by omega : 0 + r = j.1)
                  (castObj C₁ (Nat.zero_add r).symm (C₁.d r (castObj C₁ (Nat.zero_add (r + 1)) (f 0 u))))
              rw [castObj_trans, castObj_d C₁ (by omega : r = j.1) (by omega : r + 1 = j.1 + 1), castObj_trans]
            rw [hstep]
          | add a b ha hb => simp only [map_add, ha, hb]
        have hstep_idx : ∀ (i₁ i₂ : Fin (m + 2)) (h1 : i₁.1 = 0) (h2 : i₂.1 = 0),
            TensorProduct.map
              ((C₁.d j.1).comp ((castObj C₁ (by omega : i₁.1 + (r + 1) = j.1 + 1)).toLinearMap.comp (f i₁.1)))
              ((castObj C₂ (by omega : m + 1 - i₁.1 + 0 = m + 1 + r - j.1)).toLinearMap.comp (g (m + 1 - i₁.1))) (x i₁) =
            TensorProduct.map (LinearMap.id : C₁.obj j.1 →ₗ[k] C₁.obj j.1)
              (castObj C₂ (by omega : m + 1 + (r + 0) - j.1 = m + 1 + r - j.1)).toLinearMap
              (TensorProduct.map
                ((castObj C₁ (by omega : i₂.1 + r = j.1)).toLinearMap.comp (diffEnd f i₂.1))
                ((castObj C₂ (by omega : m + 1 - i₂.1 + 0 = m + 1 + (r + 0) - j.1)).toLinearMap.comp (g (m + 1 - i₂.1))) (x i₂)) := by
          intro i₁ i₂ h1 h2
          have h12 : i₁ = i₂ := Fin.ext (by omega)
          subst h12
          have aux : ∀ (n : Nat) (hn : n = 0) (z : C₁.obj n ⊗[k] C₂.obj (m + 1 - n)),
              TensorProduct.map
                ((C₁.d j.1).comp ((castObj C₁ (by omega : n + (r + 1) = j.1 + 1)).toLinearMap.comp (f n)))
                ((castObj C₂ (by omega : m + 1 - n + 0 = m + 1 + r - j.1)).toLinearMap.comp (g (m + 1 - n))) z =
              TensorProduct.map (LinearMap.id : C₁.obj j.1 →ₗ[k] C₁.obj j.1)
                (castObj C₂ (by omega : m + 1 + (r + 0) - j.1 = m + 1 + r - j.1)).toLinearMap
                (TensorProduct.map
                  ((castObj C₁ (by omega : n + r = j.1)).toLinearMap.comp (diffEnd f n))
                  ((castObj C₂ (by omega : m + 1 - n + 0 = m + 1 + (r + 0) - j.1)).toLinearMap.comp (g (m + 1 - n))) z) := by
            intro n hn z; subst hn; exact hgoal z
          exact aux i₁.1 h1 (x i₁)
        exact hstep_idx ⟨j.1 + 1 - (r + 1), by omega⟩ ⟨j.1 - r, by omega⟩ (by dsimp only; omega) (by dsimp only; omega)
    · have h1 : ¬(r + 1 ≤ j.1 + 1 ∧ j.1 + 1 ≤ m + 1 + (r + 1)) := by omega
      have h3 : ¬(r ≤ j.1 ∧ j.1 ≤ m + 1 + r) := by omega
      have h4 : ¬(r + 1 ≤ j.1 ∧ j.1 ≤ m + (r + 1)) := by omega
      rw [dif_neg h1, dif_neg h3, dif_neg h4, map_zero, smul_zero, sub_zero, map_zero]

private theorem diffEnd_tensorEndMap_succ_zero {k : Type} [CommRing k] {C₁ C₂ : NonNegChainComplex k}
    {r s : Nat} (f : EndMap C₁ (r + 1)) (g : EndMap C₂ (s + 1))
    (x : (tensorComplex C₁ C₂).obj 0) (j : Fin (0 + (r + s + 1) + 1)) :
    diffEnd (castEnd (by omega : (r + 1) + (s + 1) = (r + s + 1) + 1) (tensorEndMap f g)) 0 x j =
      addEnd
        (castEnd (by omega : r + (s + 1) = r + s + 1) (tensorEndMap (diffEnd f) g))
        (zsmulEnd (signPow (r + 1))
          (castEnd (by omega : (r + 1) + s = r + s + 1) (tensorEndMap f (diffEnd g)))) 0 x j := by
  change castObj (tensorComplex C₁ C₂) (Nat.zero_add (r + s + 1)).symm
      ((tensorComplex C₁ C₂).d (r + s + 1)
        (castObj (tensorComplex C₁ C₂) (Nat.zero_add ((r + s + 1) + 1))
          (castEnd (by omega : (r + 1) + (s + 1) = (r + s + 1) + 1) (tensorEndMap f g) 0 x))) j =
    castEnd (by omega : r + (s + 1) = r + s + 1) (tensorEndMap (diffEnd f) g) 0 x j +
    signPow (r + 1) • castEnd (by omega : (r + 1) + s = r + s + 1) (tensorEndMap f (diffEnd g)) 0 x j
  rw [castEnd_apply, castEnd_apply, castEnd_apply, castObj_trans, castTensor_apply, castTensor_apply, castTensor_apply]
  rw [tensorDiff_comp_tensorEndMap f g 0 (r + s + 1) (by omega) x ⟨j.1, by omega⟩,
    tensorEndMap_apply, tensorEndMap_apply]
  rw [map_add]
  dsimp only
  congr 1
  · by_cases hj : j.1 = r
    · have h1 : r + 1 ≤ j.1 + 1 ∧ j.1 + 1 ≤ 0 + (r + 1) := by omega
      have h3 : r ≤ j.1 ∧ j.1 ≤ 0 + r := by omega
      rw [dif_pos h1, dif_pos h3]
      have hstep_idx : ∀ (i₁ i₂ : Fin 1) (h1' : i₁.1 = 0) (h2' : i₂.1 = 0),
          TensorProduct.map (LinearMap.id : C₁.obj j.1 →ₗ[k] C₁.obj j.1)
            (castObj C₂ (by omega : r + s + 1 - j.1 = 0 + (r + s + 1) - j.1)).toLinearMap
            (signPow ((s + 1) * i₁.1) •
              TensorProduct.map
                ((C₁.d j.1).comp ((castObj C₁ (by omega : i₁.1 + (r + 1) = j.1 + 1)).toLinearMap.comp (f i₁.1)))
                ((castObj C₂ (by omega : 0 - i₁.1 + (s + 1) = r + s + 1 - j.1)).toLinearMap.comp (g (0 - i₁.1))) (x i₁)) =
          TensorProduct.map (LinearMap.id : C₁.obj j.1 →ₗ[k] C₁.obj j.1)
            (castObj C₂ (by omega : 0 + (r + (s + 1)) - j.1 = 0 + (r + s + 1) - j.1)).toLinearMap
            (signPow ((s + 1) * i₂.1) •
              TensorProduct.map
                ((castObj C₁ (by omega : i₂.1 + r = j.1)).toLinearMap.comp (diffEnd f i₂.1))
                ((castObj C₂ (by omega : 0 - i₂.1 + (s + 1) = 0 + (r + (s + 1)) - j.1)).toLinearMap.comp (g (0 - i₂.1))) (x i₂)) := by
        intro i₁ i₂ h1' h2'
        have h12 : i₁ = i₂ := Fin.ext (by omega)
        subst h12
        have aux : ∀ (n : Nat) (hn : n = 0) (z : C₁.obj n ⊗[k] C₂.obj (0 - n)),
            TensorProduct.map (LinearMap.id : C₁.obj j.1 →ₗ[k] C₁.obj j.1)
              (castObj C₂ (by omega : r + s + 1 - j.1 = 0 + (r + s + 1) - j.1)).toLinearMap
              (signPow ((s + 1) * n) •
                TensorProduct.map
                  ((C₁.d j.1).comp ((castObj C₁ (by omega : n + (r + 1) = j.1 + 1)).toLinearMap.comp (f n)))
                  ((castObj C₂ (by omega : 0 - n + (s + 1) = r + s + 1 - j.1)).toLinearMap.comp (g (0 - n))) z) =
            TensorProduct.map (LinearMap.id : C₁.obj j.1 →ₗ[k] C₁.obj j.1)
              (castObj C₂ (by omega : 0 + (r + (s + 1)) - j.1 = 0 + (r + s + 1) - j.1)).toLinearMap
              (signPow ((s + 1) * n) •
                TensorProduct.map
                  ((castObj C₁ (by omega : n + r = j.1)).toLinearMap.comp (diffEnd f n))
                  ((castObj C₂ (by omega : 0 - n + (s + 1) = 0 + (r + (s + 1)) - j.1)).toLinearMap.comp (g (0 - n))) z) := by
          intro n hn z; subst hn
          simp only [Nat.mul_zero, signPow_zero, one_zsmul]
          induction z using TensorProduct.induction_on with
          | zero => simp
          | tmul u v =>
            simp only [TensorProduct.map_tmul, LinearMap.id_apply, LinearMap.comp_apply, LinearEquiv.coe_coe,
              castObj_trans]
            have hstep : C₁.d j.1 (castObj C₁ (by omega : 0 + (r + 1) = j.1 + 1) (f 0 u)) =
                castObj C₁ (by omega : 0 + r = j.1) (diffEnd f 0 u) := by
              change C₁.d j.1 (castObj C₁ (by omega : 0 + (r + 1) = j.1 + 1) (f 0 u)) =
                castObj C₁ (by omega : 0 + r = j.1)
                  (castObj C₁ (Nat.zero_add r).symm (C₁.d r (castObj C₁ (Nat.zero_add (r + 1)) (f 0 u))))
              rw [castObj_trans, castObj_d C₁ (by omega : r = j.1) (by omega : r + 1 = j.1 + 1), castObj_trans]
            rw [hstep]
          | add a b ha hb => simp only [map_add, ha, hb]
        exact aux i₁.1 h1' (x i₁)
      exact hstep_idx ⟨j.1 + 1 - (r + 1), by omega⟩ ⟨j.1 - r, by omega⟩ (by dsimp only; omega) (by dsimp only; omega)
    · have h1 : ¬(r + 1 ≤ j.1 + 1 ∧ j.1 + 1 ≤ 0 + (r + 1)) := by omega
      have h3 : ¬(r ≤ j.1 ∧ j.1 ≤ 0 + r) := by omega
      rw [dif_neg h1, dif_neg h3, map_zero, map_zero]
  · by_cases hj : j.1 = r + 1
    · have h2 : r + 1 ≤ j.1 ∧ j.1 ≤ 0 + (r + 1) := by omega
      rw [dif_pos h2, dif_pos h2]
      simp only [map_zsmul]
      have hsg : signPow (j.1 + (s + 1) * (j.1 - (r + 1))) = signPow (r + 1) * signPow (s * (j.1 - (r + 1))) := by
        rw [hj]; simp only [Nat.sub_self, Nat.mul_zero, Nat.add_zero, signPow_zero, mul_one]
      rw [hsg, mul_zsmul]
      congr 2
      have aux : ∀ (n : Nat) (hn : n = 0) (z : C₁.obj n ⊗[k] C₂.obj (0 - n)),
          TensorProduct.map (LinearMap.id : C₁.obj j.1 →ₗ[k] C₁.obj j.1)
            (castObj C₂ (by omega : r + s + 1 - j.1 = 0 + (r + s + 1) - j.1)).toLinearMap
            (TensorProduct.map
              ((castObj C₁ (by omega : n + (r + 1) = j.1)).toLinearMap.comp (f n))
              ((C₂.d (r + s + 1 - j.1)).comp
                ((castObj C₂ (by omega : 0 - n + (s + 1) = r + s + 1 - j.1 + 1)).toLinearMap.comp (g (0 - n)))) z) =
          TensorProduct.map (LinearMap.id : C₁.obj j.1 →ₗ[k] C₁.obj j.1)
            (castObj C₂ (by omega : 0 + ((r + 1) + s) - j.1 = 0 + (r + s + 1) - j.1)).toLinearMap
            (TensorProduct.map
              ((castObj C₁ (by omega : n + (r + 1) = j.1)).toLinearMap.comp (f n))
              ((castObj C₂ (by omega : 0 - n + s = 0 + ((r + 1) + s) - j.1)).toLinearMap.comp (diffEnd g (0 - n))) z) := by
        intro n hn z; subst hn
        induction z using TensorProduct.induction_on with
        | zero => simp
        | tmul u v =>
          simp only [TensorProduct.map_tmul, LinearMap.id_apply, LinearMap.comp_apply, LinearEquiv.coe_coe,
            castObj_trans]
          congr 1
          change castObj C₂ (by omega : r + s + 1 - j.1 = 0 + (r + s + 1) - j.1)
              (C₂.d (r + s + 1 - j.1) (castObj C₂ (by omega : 0 + (s + 1) = r + s + 1 - j.1 + 1) (g 0 v))) =
            castObj C₂ (by omega : 0 + s = 0 + (r + s + 1) - j.1)
              (castObj C₂ (Nat.zero_add s).symm (C₂.d s (castObj C₂ (Nat.zero_add (s + 1)) (g 0 v))))
          rw [castObj_trans,
            castObj_d C₂ (by omega : r + s + 1 - j.1 = 0 + (r + s + 1) - j.1)
              (by omega : r + s + 1 - j.1 + 1 = 0 + (r + s + 1) - j.1 + 1),
            castObj_d C₂ (by omega : s = 0 + (r + s + 1) - j.1)
              (by omega : s + 1 = 0 + (r + s + 1) - j.1 + 1),
            castObj_trans, castObj_trans]
        | add a b ha hb => simp only [map_add, ha, hb]
      exact aux (j.1 - (r + 1)) (by omega) (x ⟨j.1 - (r + 1), by omega⟩)
    · have h2 : ¬(r + 1 ≤ j.1 ∧ j.1 ≤ 0 + (r + 1)) := by omega
      rw [dif_neg h2, dif_neg h2, map_zero, map_zero, smul_zero]

private theorem diffEnd_tensorEndMap_succ_succ {k : Type} [CommRing k] {C₁ C₂ : NonNegChainComplex k}
    {r s : Nat} (f : EndMap C₁ (r + 1)) (g : EndMap C₂ (s + 1))
    (m : Nat) (x : (tensorComplex C₁ C₂).obj (m + 1)) (j : Fin (m + 1 + (r + s + 1) + 1)) :
    diffEnd (castEnd (by omega : (r + 1) + (s + 1) = (r + s + 1) + 1) (tensorEndMap f g)) (m + 1) x j =
      addEnd
        (castEnd (by omega : r + (s + 1) = r + s + 1) (tensorEndMap (diffEnd f) g))
        (zsmulEnd (signPow (r + 1))
          (castEnd (by omega : (r + 1) + s = r + s + 1) (tensorEndMap f (diffEnd g)))) (m + 1) x j := by
  change (tensorComplex C₁ C₂).d ((m + 1) + (r + s + 1))
      (castEnd (by omega : (r + 1) + (s + 1) = (r + s + 1) + 1) (tensorEndMap f g) (m + 1) x) j -
    signPow ((r + s + 1) + 1) •
      castObj (tensorComplex C₁ C₂) (by omega : m + ((r + s + 1) + 1) = (m + 1) + (r + s + 1))
        (castEnd (by omega : (r + 1) + (s + 1) = (r + s + 1) + 1) (tensorEndMap f g) m ((tensorComplex C₁ C₂).d m x)) j =
    castEnd (by omega : r + (s + 1) = r + s + 1) (tensorEndMap (diffEnd f) g) (m + 1) x j +
    signPow (r + 1) • castEnd (by omega : (r + 1) + s = r + s + 1) (tensorEndMap f (diffEnd g)) (m + 1) x j
  rw [castEnd_apply, castEnd_apply, castEnd_apply, castEnd_apply, castObj_trans,
    castTensor_apply, castTensor_apply, castTensor_apply]
  rw [tensorDiff_comp_tensorEndMap f g (m + 1) ((m + 1) + (r + s + 1)) (by omega) x j,
    tensorEndMap_comp_tensorDiff f g m x ⟨j.1, by omega⟩, tensorEndMap_apply, tensorEndMap_apply]
  rw [map_add, smul_add]
  dsimp only
  have hsplit : ∀ {M : Type} [AddCommGroup M] (a b c d e f' : M),
      a - c = e → b - d = f' → (a + b) - (c + d) = e + f' := by
    intro M _ a b c d e f' h1 h2; rw [← h1, ← h2]; abel
  apply hsplit
  · -- First pair: diffEnd f ⊗ g
    by_cases hj : r ≤ j.1 ∧ j.1 ≤ m + 1 + r
    · have h1 : r + 1 ≤ j.1 + 1 ∧ j.1 + 1 ≤ m + 1 + (r + 1) := ⟨by omega, by omega⟩
      rw [dif_pos h1, dif_pos hj]
      by_cases hjr : r + 1 ≤ j.1
      · have h4 : r + 1 ≤ j.1 ∧ j.1 ≤ m + (r + 1) := ⟨hjr, by omega⟩
        rw [dif_pos h4, map_zsmul, map_zsmul, ← mul_zsmul, ← signPow_add]
        have hsg1 : signPow ((s + 1) * (j.1 + 1 - (r + 1))) = signPow ((s + 1) * (j.1 - r)) := by
          congr 2; omega
        have hsg2 : signPow (r + s + 1 + 1 + (s + 1) * (j.1 - (r + 1))) =
            signPow ((s + 1) * (j.1 - r)) * signPow (r + 1) := by
          rw [← signPow_add]; apply signPow_mod_two
          have hsub : j.1 - r = (j.1 - (r + 1)) + 1 := by omega
          rw [hsub]
          have : r + s + 1 + 1 + (s + 1) * (j.1 - (r + 1)) =
              (s + 1) * (j.1 - (r + 1) + 1) + (r + 1) := by ring
          omega
        rw [hsg1, hsg2, mul_zsmul, ← smul_sub]
        congr 1
        have hgoal : ∀ (n : Nat) (hn : n = j.1 - r) (z : C₁.obj n ⊗[k] C₂.obj (m + 1 - n)),
            TensorProduct.map
              ((C₁.d j.1).comp ((castObj C₁ (by omega : n + (r + 1) = j.1 + 1)).toLinearMap.comp (f n)))
              ((castObj C₂ (by omega : m + 1 - n + (s + 1) = m + 1 + (r + s + 1) - j.1)).toLinearMap.comp (g (m + 1 - n))) z -
            signPow (r + 1) •
              TensorProduct.map (LinearMap.id : C₁.obj j.1 →ₗ[k] C₁.obj j.1)
                (castObj C₂ (by omega : m + ((r + 1) + (s + 1)) - j.1 = m + 1 + (r + s + 1) - j.1)).toLinearMap
                (TensorProduct.map
                  ((castObj C₁ (by omega : (j.1 - (r + 1)) + (r + 1) = j.1)).toLinearMap.comp
                    ((f (j.1 - (r + 1))).comp ((C₁.d (j.1 - (r + 1))).comp (castObj C₁ (by omega : n = j.1 - (r + 1) + 1)).toLinearMap)))
                  ((castObj C₂ (by omega : m + 1 - n + (s + 1) = m + ((r + 1) + (s + 1)) - j.1)).toLinearMap.comp (g (m + 1 - n))) z) =
            TensorProduct.map (LinearMap.id : C₁.obj j.1 →ₗ[k] C₁.obj j.1)
              (castObj C₂ (by omega : m + 1 + (r + (s + 1)) - j.1 = m + 1 + (r + s + 1) - j.1)).toLinearMap
              (TensorProduct.map
                ((castObj C₁ (by omega : n + r = j.1)).toLinearMap.comp (diffEnd f n))
                ((castObj C₂ (by omega : m + 1 - n + (s + 1) = m + 1 + (r + (s + 1)) - j.1)).toLinearMap.comp (g (m + 1 - n))) z) := by
          intro n hn z
          induction z using TensorProduct.induction_on with
          | zero => simp
          | tmul u v =>
            simp only [TensorProduct.map_tmul, LinearMap.id_apply, LinearMap.comp_apply, LinearEquiv.coe_coe,
              castObj_trans, ← tmul_zsmul_left, ← TensorProduct.sub_tmul]
            congr 1
            have hstep : ∀ (c : Nat) (hc : n = c + 1) (u' : C₁.obj n),
                C₁.d j.1 (castObj C₁ (by omega : n + (r + 1) = j.1 + 1) (f n u')) -
                  signPow (r + 1) • castObj C₁ (by omega : c + (r + 1) = j.1) (f c (C₁.d c (castObj C₁ hc u'))) =
                castObj C₁ (by omega : n + r = j.1) (diffEnd f n u') := by
              intro c hc u'; subst hc
              change C₁.d j.1 (castObj C₁ (by omega : (c + 1) + (r + 1) = j.1 + 1) (f (c + 1) u')) -
                signPow (r + 1) • castObj C₁ (by omega : c + (r + 1) = j.1) (f c (C₁.d c u')) =
                castObj C₁ (by omega : (c + 1) + r = j.1)
                  (C₁.d ((c + 1) + r) (f (c + 1) u') -
                    signPow (r + 1) • castObj C₁ (by omega : c + (r + 1) = (c + 1) + r) (f c (C₁.d c u')))
              rw [map_sub, map_zsmul, castObj_trans]
              rw [castObj_d C₁ (by omega : (c + 1) + r = j.1) (by omega : (c + 1) + (r + 1) = j.1 + 1)]
            exact hstep (j.1 - (r + 1)) (by omega) u
          | add a' b' ha' hb' => simp only [map_add, smul_add]; rw [← ha', ← hb']; abel
        have hfin1 : (⟨j.1 + 1 - (r + 1), by omega⟩ : Fin (m + 2)) = ⟨j.1 - r, by omega⟩ := Fin.ext (by dsimp only; omega)
        have hfin2 : (⟨j.1 - (r + 1) + 1, by omega⟩ : Fin (m + 2)) = ⟨j.1 - r, by omega⟩ := Fin.ext (by dsimp only; omega)
        have hstep_idx : ∀ (i₁ i₂ i₃ : Fin (m + 2)) (h13 : i₁ = i₃) (h23 : i₂ = i₃) (hi3 : i₃.1 = j.1 - r),
            TensorProduct.map
              ((C₁.d j.1).comp ((castObj C₁ (by omega : i₁.1 + (r + 1) = j.1 + 1)).toLinearMap.comp (f i₁.1)))
              ((castObj C₂ (by omega : m + 1 - i₁.1 + (s + 1) = m + 1 + (r + s + 1) - j.1)).toLinearMap.comp (g (m + 1 - i₁.1))) (x i₁) -
            signPow (r + 1) •
              TensorProduct.map (LinearMap.id : C₁.obj j.1 →ₗ[k] C₁.obj j.1)
                (castObj C₂ (by omega : m + ((r + 1) + (s + 1)) - j.1 = m + 1 + (r + s + 1) - j.1)).toLinearMap
                (TensorProduct.map
                  ((castObj C₁ (by omega : (j.1 - (r + 1)) + (r + 1) = j.1)).toLinearMap.comp
                    ((f (j.1 - (r + 1))).comp ((C₁.d (j.1 - (r + 1))).comp (castObj C₁ (by omega : i₂.1 = j.1 - (r + 1) + 1)).toLinearMap)))
                  ((castObj C₂ (by omega : m + 1 - i₂.1 + (s + 1) = m + ((r + 1) + (s + 1)) - j.1)).toLinearMap.comp (g (m + 1 - i₂.1))) (x i₂)) =
            TensorProduct.map (LinearMap.id : C₁.obj j.1 →ₗ[k] C₁.obj j.1)
              (castObj C₂ (by omega : m + 1 + (r + (s + 1)) - j.1 = m + 1 + (r + s + 1) - j.1)).toLinearMap
              (TensorProduct.map
                ((castObj C₁ (by omega : i₃.1 + r = j.1)).toLinearMap.comp (diffEnd f i₃.1))
                ((castObj C₂ (by omega : m + 1 - i₃.1 + (s + 1) = m + 1 + (r + (s + 1)) - j.1)).toLinearMap.comp (g (m + 1 - i₃.1))) (x i₃)) := by
          intro i₁ i₂ i₃ h13 h23 hi3; subst h13; subst h23; exact hgoal _ hi3 (x _)
        exact hstep_idx ⟨j.1 + 1 - (r + 1), by omega⟩ ⟨j.1 - (r + 1) + 1, by omega⟩ ⟨j.1 - r, by omega⟩ hfin1 hfin2 rfl
      · have hjeq : j.1 = r := by omega
        have h4 : ¬(r + 1 ≤ j.1 ∧ j.1 ≤ m + (r + 1)) := by omega
        rw [dif_neg h4, map_zero, smul_zero, sub_zero, map_zsmul]
        have hsg1 : signPow ((s + 1) * (j.1 + 1 - (r + 1))) = signPow ((s + 1) * (j.1 - r)) := by
          congr 2; omega
        rw [hsg1]; congr 1
        have hgoal : ∀ (n : Nat) (hn : n = 0) (z : C₁.obj n ⊗[k] C₂.obj (m + 1 - n)),
            TensorProduct.map
              ((C₁.d j.1).comp ((castObj C₁ (by omega : n + (r + 1) = j.1 + 1)).toLinearMap.comp (f n)))
              ((castObj C₂ (by omega : m + 1 - n + (s + 1) = m + 1 + (r + s + 1) - j.1)).toLinearMap.comp (g (m + 1 - n))) z =
            TensorProduct.map (LinearMap.id : C₁.obj j.1 →ₗ[k] C₁.obj j.1)
              (castObj C₂ (by omega : m + 1 + (r + (s + 1)) - j.1 = m + 1 + (r + s + 1) - j.1)).toLinearMap
              (TensorProduct.map
                ((castObj C₁ (by omega : n + r = j.1)).toLinearMap.comp (diffEnd f n))
                ((castObj C₂ (by omega : m + 1 - n + (s + 1) = m + 1 + (r + (s + 1)) - j.1)).toLinearMap.comp (g (m + 1 - n))) z) := by
          intro n hn z; subst hn
          induction z using TensorProduct.induction_on with
          | zero => simp
          | tmul u v =>
            simp only [TensorProduct.map_tmul, LinearMap.id_apply, LinearMap.comp_apply, LinearEquiv.coe_coe,
              castObj_trans]
            have hstep : C₁.d j.1 (castObj C₁ (by omega : 0 + (r + 1) = j.1 + 1) (f 0 u)) =
                castObj C₁ (by omega : 0 + r = j.1) (diffEnd f 0 u) := by
              change C₁.d j.1 (castObj C₁ (by omega : 0 + (r + 1) = j.1 + 1) (f 0 u)) =
                castObj C₁ (by omega : 0 + r = j.1)
                  (castObj C₁ (Nat.zero_add r).symm (C₁.d r (castObj C₁ (Nat.zero_add (r + 1)) (f 0 u))))
              rw [castObj_trans, castObj_d C₁ (by omega : r = j.1) (by omega : r + 1 = j.1 + 1), castObj_trans]
            rw [hstep]
          | add a b ha hb => simp only [map_add, ha, hb]
        have hfin1 : (⟨j.1 + 1 - (r + 1), by omega⟩ : Fin (m + 2)) = ⟨j.1 - r, by omega⟩ := Fin.ext (by dsimp only; omega)
        have hstep_idx : ∀ (i₁ i₂ : Fin (m + 2)) (h12 : i₁ = i₂) (hi : i₂.1 = 0),
            TensorProduct.map
              ((C₁.d j.1).comp ((castObj C₁ (by omega : i₁.1 + (r + 1) = j.1 + 1)).toLinearMap.comp (f i₁.1)))
              ((castObj C₂ (by omega : m + 1 - i₁.1 + (s + 1) = m + 1 + (r + s + 1) - j.1)).toLinearMap.comp (g (m + 1 - i₁.1))) (x i₁) =
            TensorProduct.map (LinearMap.id : C₁.obj j.1 →ₗ[k] C₁.obj j.1)
              (castObj C₂ (by omega : m + 1 + (r + (s + 1)) - j.1 = m + 1 + (r + s + 1) - j.1)).toLinearMap
              (TensorProduct.map
                ((castObj C₁ (by omega : i₂.1 + r = j.1)).toLinearMap.comp (diffEnd f i₂.1))
                ((castObj C₂ (by omega : m + 1 - i₂.1 + (s + 1) = m + 1 + (r + (s + 1)) - j.1)).toLinearMap.comp (g (m + 1 - i₂.1))) (x i₂)) := by
          intro i₁ i₂ h12 hi; subst h12; exact hgoal i₁.1 hi (x i₁)
        exact hstep_idx ⟨j.1 + 1 - (r + 1), by omega⟩ ⟨j.1 - r, by omega⟩ hfin1 (by dsimp only; omega)
    · have h1 : ¬(r + 1 ≤ j.1 + 1 ∧ j.1 + 1 ≤ m + 1 + (r + 1)) := by omega
      have h4 : ¬(r + 1 ≤ j.1 ∧ j.1 ≤ m + (r + 1)) := by omega
      rw [dif_neg h1, dif_neg hj, dif_neg h4, map_zero, smul_zero, sub_zero, map_zero]
  · -- Second pair: (-1)^{r+1} f ⊗ diffEnd g
    by_cases hj : r + 1 ≤ j.1 ∧ j.1 ≤ m + 1 + (r + 1)
    · rw [dif_pos hj, dif_pos hj]
      by_cases hjm : j.1 ≤ m + (r + 1)
      · have h4 : r + 1 ≤ j.1 ∧ j.1 ≤ m + (r + 1) := ⟨hj.1, hjm⟩
        rw [dif_pos h4, map_zsmul, map_zsmul, ← mul_zsmul, ← signPow_add, ← mul_zsmul, ← signPow_add]
        have hsg1 : signPow (j.1 + (s + 1) * (j.1 - (r + 1))) = signPow (r + 1 + s * (j.1 - (r + 1))) := by
          apply signPow_mod_two
          have hsub : j.1 = (r + 1) + (j.1 - (r + 1)) := by omega
          generalize j.1 - (r + 1) = d at hsub ⊢
          have : j.1 + (s + 1) * d = (r + 1 + s * d) + 2 * d := by rw [hsub]; ring
          omega
        have hsg2 : signPow (r + s + 1 + 1 + ((s + 1) * (j.1 - (r + 1)) + (j.1 - (r + 1)))) =
            signPow (r + 1 + s * (j.1 - (r + 1))) * signPow (s + 1) := by
          rw [← signPow_add]; apply signPow_mod_two
          have : r + s + 1 + 1 + ((s + 1) * (j.1 - (r + 1)) + (j.1 - (r + 1))) =
              (r + 1 + s * (j.1 - (r + 1)) + (s + 1)) + 2 * (j.1 - (r + 1)) := by ring
          omega
        rw [hsg1, hsg2, mul_zsmul, ← smul_sub]
        congr 1
        generalize x ⟨j.1 - (r + 1), by omega⟩ = z
        induction z using TensorProduct.induction_on with
        | zero => simp
        | tmul u v =>
          simp only [TensorProduct.map_tmul, LinearMap.id_apply, LinearMap.comp_apply, LinearEquiv.coe_coe,
            castObj_trans, ← tmul_zsmul_right, ← TensorProduct.tmul_sub]
          congr 1
          have hstep : ∀ (a : Nat) (ha : a = m - (j.1 - (r + 1)) + 1) (w : C₂.obj a),
              C₂.d (m + 1 + (r + s + 1) - j.1)
                (castObj C₂ (by omega : a + (s + 1) = m + 1 + (r + s + 1) - j.1 + 1) (g a w)) -
              signPow (s + 1) • castObj C₂ (by omega : m - (j.1 - (r + 1)) + (s + 1) = m + 1 + (r + s + 1) - j.1)
                (g (m - (j.1 - (r + 1))) (C₂.d (m - (j.1 - (r + 1))) (castObj C₂ ha w))) =
              castObj C₂ (by omega : a + s = m + 1 + (r + s + 1) - j.1) (diffEnd g a w) := by
            intro a ha w; subst ha
            change C₂.d (m + 1 + (r + s + 1) - j.1)
                (castObj C₂ (by omega : (m - (j.1 - (r + 1)) + 1) + (s + 1) = m + 1 + (r + s + 1) - j.1 + 1)
                  (g (m - (j.1 - (r + 1)) + 1) w)) -
              signPow (s + 1) • castObj C₂ (by omega : m - (j.1 - (r + 1)) + (s + 1) = m + 1 + (r + s + 1) - j.1)
                (g (m - (j.1 - (r + 1))) (C₂.d (m - (j.1 - (r + 1))) w)) =
              castObj C₂ (by omega : (m - (j.1 - (r + 1)) + 1) + s = m + 1 + (r + s + 1) - j.1)
                (C₂.d ((m - (j.1 - (r + 1)) + 1) + s) (g (m - (j.1 - (r + 1)) + 1) w) -
                  signPow (s + 1) • castObj C₂ (by omega : (m - (j.1 - (r + 1))) + (s + 1) = (m - (j.1 - (r + 1)) + 1) + s)
                    (g (m - (j.1 - (r + 1))) (C₂.d (m - (j.1 - (r + 1))) w)))
            rw [map_sub, map_zsmul, castObj_trans]
            rw [castObj_d C₂ (by omega : (m - (j.1 - (r + 1)) + 1) + s = m + 1 + (r + s + 1) - j.1)
              (by omega : (m - (j.1 - (r + 1)) + 1) + (s + 1) = m + 1 + (r + s + 1) - j.1 + 1)]
          exact hstep (m + 1 - (j.1 - (r + 1))) (by omega) v
        | add a b ha hb => simp only [map_add, smul_add]; rw [← ha, ← hb]; abel
      · have hjeq : j.1 = m + 1 + (r + 1) := by omega
        have h4 : ¬(r + 1 ≤ j.1 ∧ j.1 ≤ m + (r + 1)) := by omega
        rw [dif_neg h4, map_zero, smul_zero, sub_zero, map_zsmul, ← mul_zsmul, ← signPow_add]
        have hsg1 : signPow (j.1 + (s + 1) * (j.1 - (r + 1))) = signPow (r + 1 + s * (j.1 - (r + 1))) := by
          apply signPow_mod_two
          have hsub : j.1 = (r + 1) + (j.1 - (r + 1)) := by omega
          generalize j.1 - (r + 1) = d at hsub ⊢
          have : j.1 + (s + 1) * d = (r + 1 + s * d) + 2 * d := by rw [hsub]; ring
          omega
        rw [hsg1]; congr 1
        generalize x ⟨j.1 - (r + 1), by omega⟩ = z
        induction z using TensorProduct.induction_on with
        | zero => simp
        | tmul u v =>
          simp only [TensorProduct.map_tmul, LinearMap.id_apply, LinearMap.comp_apply, LinearEquiv.coe_coe,
            castObj_trans]
          congr 1
          have hstep : ∀ (a : Nat) (ha : a = 0) (w : C₂.obj a),
              C₂.d (m + 1 + (r + s + 1) - j.1)
                (castObj C₂ (by omega : a + (s + 1) = m + 1 + (r + s + 1) - j.1 + 1) (g a w)) =
              castObj C₂ (by omega : a + s = m + 1 + (r + s + 1) - j.1) (diffEnd g a w) := by
            intro a ha w; subst ha
            change C₂.d (m + 1 + (r + s + 1) - j.1)
                (castObj C₂ (by omega : 0 + (s + 1) = m + 1 + (r + s + 1) - j.1 + 1) (g 0 w)) =
              castObj C₂ (by omega : 0 + s = m + 1 + (r + s + 1) - j.1)
                (castObj C₂ (Nat.zero_add s).symm (C₂.d s (castObj C₂ (Nat.zero_add (s + 1)) (g 0 w))))
            rw [castObj_trans, castObj_d C₂ (by omega : s = m + 1 + (r + s + 1) - j.1)
              (by omega : s + 1 = m + 1 + (r + s + 1) - j.1 + 1), castObj_trans]
          exact hstep (m + 1 - (j.1 - (r + 1))) (by omega) v
        | add a b ha hb => simp only [map_add, ha, hb]
    · have h4 : ¬(r + 1 ≤ j.1 ∧ j.1 ≤ m + (r + 1)) := by omega
      rw [dif_neg hj, dif_neg hj, dif_neg h4, map_zero, smul_zero, sub_zero, map_zero, smul_zero]

private theorem diffEnd_tensorEndMap_succ {k : Type} [CommRing k] {C₁ C₂ : NonNegChainComplex k}
    {r s : Nat} (f : EndMap C₁ (r + 1)) (g : EndMap C₂ (s + 1)) :
    diffEnd (castEnd (by omega : (r + 1) + (s + 1) = (r + s + 1) + 1) (tensorEndMap f g)) =
      addEnd
        (castEnd (by omega : r + (s + 1) = r + s + 1) (tensorEndMap (diffEnd f) g))
        (zsmulEnd (signPow (r + 1))
          (castEnd (by omega : (r + 1) + s = r + s + 1) (tensorEndMap f (diffEnd g)))) := by
  apply endMap_ext; intro m x; funext j
  cases m with
  | zero => exact diffEnd_tensorEndMap_succ_zero f g x j
  | succ m => exact diffEnd_tensorEndMap_succ_succ f g m x j

-- ============================================================
-- Part 3: Bit-vector combinatorics and Serre cubical diagonal
-- ============================================================

private def trueCount : ∀ {n : Nat}, (Fin n → Bool) → Nat
  | 0, _ => 0
  | _ + 1, b => (if b 0 then 1 else 0) + trueCount (fun i => b i.succ)

private def falseCount : ∀ {n : Nat}, (Fin n → Bool) → Nat
  | 0, _ => 0
  | _ + 1, b => (if b 0 then 0 else 1) + falseCount (fun i => b i.succ)

private theorem trueCount_add_falseCount : ∀ {n : Nat} (b : Fin n → Bool),
    trueCount b + falseCount b = n
  | 0, _ => rfl
  | n + 1, b => by
    simp only [trueCount, falseCount]
    have ih := trueCount_add_falseCount (n := n) (fun i => b i.succ)
    cases b 0
    · simp; omega
    · simp; omega

private def invCount : ∀ {n : Nat}, (Fin n → Bool) → Nat
  | 0, _ => 0
  | _ + 1, b => (if b 0 then 0 else trueCount (fun i => b i.succ)) + invCount (fun i => b i.succ)

private def insertBool : ∀ {n : Nat}, Fin (n + 1) → Bool → (Fin n → Bool) → (Fin (n + 1) → Bool)
  | 0, _, v, _ => fun _ => v
  | _ + 1, ⟨0, _⟩, v, b => Fin.cons v b
  | _ + 1, ⟨k + 1, hk⟩, v, b => Fin.cons (b 0) (insertBool ⟨k, by omega⟩ v (fun i => b i.succ))

private theorem insertBool_zero {n : Nat} (v : Bool) (b : Fin n → Bool) :
    insertBool (0 : Fin (n + 1)) v b = Fin.cons v b := by
  cases n with
  | zero =>
    funext i; have hi : i = 0 := Fin.ext (by omega); subst hi; rfl
  | succ n => rfl

private theorem insertBool_succ {n : Nat} (k : Fin (n + 1)) (v : Bool) (b : Fin (n + 1) → Bool) :
    insertBool k.succ v b = Fin.cons (b 0) (insertBool k v (fun i => b i.succ)) := rfl

private def removeBool : ∀ {n : Nat}, Fin (n + 1) → (Fin (n + 1) → Bool) → (Fin n → Bool)
  | 0, _, _ => fun i => Fin.elim0 i
  | _ + 1, ⟨0, _⟩, b => fun i => b i.succ
  | _ + 1, ⟨k + 1, hk⟩, b => Fin.cons (b 0) (removeBool ⟨k, by omega⟩ (fun i => b i.succ))

private theorem removeBool_zero {n : Nat} (b : Fin (n + 1) → Bool) :
    removeBool (0 : Fin (n + 1)) b = fun i => b i.succ := by
  cases n with
  | zero => funext i; exact Fin.elim0 i
  | succ n => rfl

private theorem removeBool_succ {n : Nat} (k : Fin (n + 1)) (b : Fin (n + 2) → Bool) :
    removeBool k.succ b = Fin.cons (b 0) (removeBool k (fun i => b i.succ)) := rfl

private def setBool {n : Nat} (k : Fin n) (v : Bool) (b : Fin n → Bool) : Fin n → Bool :=
  fun i => if i = k then v else b i

private def prefixTrue : ∀ {n : Nat}, Fin (n + 1) → (Fin n → Bool) → Nat
  | 0, _, _ => 0
  | _ + 1, ⟨0, _⟩, _ => 0
  | _ + 1, ⟨k + 1, hk⟩, b => (if b 0 then 1 else 0) + prefixTrue ⟨k, by omega⟩ (fun i => b i.succ)

private theorem prefixTrue_zero {n : Nat} (b : Fin n → Bool) :
    prefixTrue (0 : Fin (n + 1)) b = 0 := by cases n <;> rfl

private theorem prefixTrue_succ {n : Nat} (k : Fin (n + 1)) (b : Fin (n + 1) → Bool) :
    prefixTrue k.succ b = (if b 0 then 1 else 0) + prefixTrue k (fun i => b i.succ) := rfl

private def prefixFalse : ∀ {n : Nat}, Fin (n + 1) → (Fin n → Bool) → Nat
  | 0, _, _ => 0
  | _ + 1, ⟨0, _⟩, _ => 0
  | _ + 1, ⟨k + 1, hk⟩, b => (if b 0 then 0 else 1) + prefixFalse ⟨k, by omega⟩ (fun i => b i.succ)

private theorem prefixFalse_zero {n : Nat} (b : Fin n → Bool) :
    prefixFalse (0 : Fin (n + 1)) b = 0 := by cases n <;> rfl

private theorem prefixFalse_succ {n : Nat} (k : Fin (n + 1)) (b : Fin (n + 1) → Bool) :
    prefixFalse k.succ b = (if b 0 then 0 else 1) + prefixFalse k (fun i => b i.succ) := rfl

private def suffixTrue : ∀ {n : Nat}, Fin (n + 1) → (Fin n → Bool) → Nat
  | 0, _, _ => 0
  | _ + 1, ⟨0, _⟩, b => trueCount b
  | _ + 1, ⟨k + 1, hk⟩, b => suffixTrue ⟨k, by omega⟩ (fun i => b i.succ)

private theorem suffixTrue_zero {n : Nat} (b : Fin n → Bool) :
    suffixTrue (0 : Fin (n + 1)) b = trueCount b := by cases n <;> rfl

private theorem suffixTrue_succ {n : Nat} (k : Fin (n + 1)) (b : Fin (n + 1) → Bool) :
    suffixTrue k.succ b = suffixTrue k (fun i => b i.succ) := rfl

private def prefixFalseAt : ∀ {n : Nat}, Fin n → (Fin n → Bool) → Nat
  | 1, _, _ => 0
  | _ + 2, ⟨0, _⟩, _ => 0
  | _ + 2, ⟨k + 1, hk⟩, b => (if b 0 then 0 else 1) + prefixFalseAt ⟨k, by omega⟩ (fun i => b i.succ)

private theorem prefixFalseAt_zero {n : Nat} (b : Fin (n + 1) → Bool) :
    prefixFalseAt (0 : Fin (n + 1)) b = 0 := by cases n <;> rfl

private theorem prefixFalseAt_succ {n : Nat} (k : Fin (n + 1)) (b : Fin (n + 2) → Bool) :
    prefixFalseAt k.succ b = (if b 0 then 0 else 1) + prefixFalseAt k (fun i => b i.succ) := rfl

private def takeBool {n : Nat} (k : Fin (n + 1)) (b : Fin n → Bool) : Fin k.1 → Bool :=
  fun i => b ⟨i.1, by omega⟩

private def dropBool {n : Nat} (k : Fin (n + 1)) (b : Fin n → Bool) : Fin (n - k.1) → Bool :=
  fun i => b ⟨k.1 + i.1, by omega⟩

private def appendBool : ∀ {a b : Nat}, (Fin a → Bool) → (Fin b → Bool) → (Fin (a + b) → Bool)
  | 0, _, _, v => fun i => v ⟨i.1, by omega⟩
  | a + 1, b, u, v =>
    fun i =>
      let i' : Fin ((a + b) + 1) := ⟨i.1, by omega⟩
      Fin.cases (u 0) (fun j => appendBool (fun l => u l.succ) v j) i'

private theorem prefixTrue_add_prefixFalse : ∀ {n : Nat} (k : Fin (n + 1)) (b : Fin n → Bool),
    prefixTrue k b + prefixFalse k b = k.1
  | 0, k, _ => by have hk : k = 0 := Fin.ext (by omega); subst hk; rfl
  | n + 1, k, b => by
    refine Fin.cases ?_ (fun k' => ?_) k
    · rw [prefixTrue_zero, prefixFalse_zero]; rfl
    · rw [prefixTrue_succ, prefixFalse_succ]
      have ih := prefixTrue_add_prefixFalse (n := n) k' (fun i => b i.succ)
      simp only [Fin.val_succ]
      cases b 0 with
      | false => simp; omega
      | true => simp; omega

private theorem prefixTrue_add_suffixTrue : ∀ {n : Nat} (k : Fin (n + 1)) (b : Fin n → Bool),
    prefixTrue k b + suffixTrue k b = trueCount b
  | 0, _, _ => rfl
  | n + 1, k, b => by
    refine Fin.cases ?_ (fun k' => ?_) k
    · rw [prefixTrue_zero, suffixTrue_zero, Nat.zero_add]
    · rw [prefixTrue_succ, suffixTrue_succ]
      have ih := prefixTrue_add_suffixTrue (n := n) k' (fun i => b i.succ)
      simp only [trueCount]; omega

private theorem insertBool_self : ∀ {n : Nat} (k : Fin (n + 1)) (v : Bool) (b : Fin n → Bool),
    insertBool k v b k = v
  | 0, _, _, _ => rfl
  | n + 1, k, v, b => by
    refine Fin.cases ?_ (fun k' => ?_) k
    · rw [insertBool_zero, Fin.cons_zero]
    · rw [insertBool_succ, Fin.cons_succ]
      exact insertBool_self (n := n) k' v (fun i => b i.succ)

private theorem removeBool_insertBool : ∀ {n : Nat} (k : Fin (n + 1)) (v : Bool) (b : Fin n → Bool),
    removeBool k (insertBool k v b) = b
  | 0, _, _, b => by funext i; exact Fin.elim0 i
  | n + 1, k, v, b => by
    refine Fin.cases ?_ (fun k' => ?_) k
    · rw [insertBool_zero, removeBool_zero]; funext i; rfl
    · rw [insertBool_succ, removeBool_succ]
      funext i; refine Fin.cases rfl (fun j => ?_) i
      exact congrFun (removeBool_insertBool (n := n) k' v (fun l => b l.succ)) j

private theorem setBool_insertBool : ∀ {n : Nat} (k : Fin (n + 1)) (v w : Bool) (b : Fin n → Bool),
    setBool k w (insertBool k v b) = insertBool k w b
  | 0, k, _, _, _ => by
    funext i
    have hi : i = k := Fin.ext (by omega)
    simp [setBool, hi, insertBool]
  | n + 1, k, v, w, b => by
    refine Fin.cases ?_ (fun k' => ?_) k
    · rw [insertBool_zero, insertBool_zero]
      funext i; refine Fin.cases (by simp [setBool]) (fun j => by simp [setBool, Fin.succ_ne_zero]) i
    · rw [insertBool_succ, insertBool_succ]
      funext i
      refine Fin.cases (by simp [setBool, (Fin.succ_ne_zero k').symm]) (fun j => ?_) i
      have ih := congrFun (setBool_insertBool (n := n) k' v w (fun l => b l.succ)) j
      simp only [setBool, Fin.cons_succ] at ih ⊢
      by_cases hj : j = k'
      · have hjs : j.succ = k'.succ := congrArg Fin.succ hj
        rw [if_pos hjs]; rw [if_pos hj] at ih; exact ih
      · have hjs : j.succ ≠ k'.succ := fun h => hj (Fin.succ_injective _ h)
        rw [if_neg hjs]; rw [if_neg hj] at ih; exact ih

private theorem prefixFalseAt_insertBool : ∀ {n : Nat} (k : Fin (n + 1)) (v : Bool) (b : Fin n → Bool),
    prefixFalseAt k (insertBool k v b) = prefixFalse k b
  | 0, _, _, _ => rfl
  | n + 1, k, v, b => by
    refine Fin.cases ?_ (fun k' => ?_) k
    · rw [insertBool_zero, prefixFalseAt_zero, prefixFalse_zero]
    · rw [insertBool_succ, prefixFalseAt_succ, prefixFalse_succ, Fin.cons_zero]
      exact congrArg _ (prefixFalseAt_insertBool (n := n) k' v (fun i => b i.succ))

private theorem trueCount_insertBool_true : ∀ {n : Nat} (k : Fin (n + 1)) (b : Fin n → Bool),
    trueCount (insertBool k true b) = trueCount b + 1
  | 0, _, _ => rfl
  | n + 1, k, b => by
    refine Fin.cases ?_ (fun k' => ?_) k
    · rw [insertBool_zero]; simp only [trueCount, Fin.cons_zero, Fin.cons_succ, ↓reduceIte]; omega
    · rw [insertBool_succ]
      change (if b 0 = true then 1 else 0) + trueCount (insertBool k' true (fun i => b i.succ)) =
        (if b 0 = true then 1 else 0) + trueCount (fun i => b i.succ) + 1
      rw [trueCount_insertBool_true (n := n) k' (fun i => b i.succ)]; omega

private theorem trueCount_insertBool_false : ∀ {n : Nat} (k : Fin (n + 1)) (b : Fin n → Bool),
    trueCount (insertBool k false b) = trueCount b
  | 0, _, _ => rfl
  | n + 1, k, b => by
    refine Fin.cases ?_ (fun k' => ?_) k
    · rw [insertBool_zero]; simp only [trueCount, Fin.cons_zero, Fin.cons_succ, Bool.false_eq_true, ↓reduceIte, Nat.zero_add]
    · rw [insertBool_succ]
      change (if b 0 = true then 1 else 0) + trueCount (insertBool k' false (fun i => b i.succ)) =
        (if b 0 = true then 1 else 0) + trueCount (fun i => b i.succ)
      rw [trueCount_insertBool_false (n := n) k' (fun i => b i.succ)]

private theorem falseCount_insertBool_true {n : Nat} (k : Fin (n + 1)) (b : Fin n → Bool) :
    falseCount (insertBool k true b) = falseCount b := by
  have h1 := trueCount_add_falseCount (insertBool k true b)
  have h2 := trueCount_add_falseCount b
  have h3 := trueCount_insertBool_true k b
  omega

private theorem falseCount_insertBool_false {n : Nat} (k : Fin (n + 1)) (b : Fin n → Bool) :
    falseCount (insertBool k false b) = falseCount b + 1 := by
  have h1 := trueCount_add_falseCount (insertBool k false b)
  have h2 := trueCount_add_falseCount b
  have h3 := trueCount_insertBool_false k b
  omega

private theorem invCount_insertBool_true : ∀ {n : Nat} (k : Fin (n + 1)) (b : Fin n → Bool),
    invCount (insertBool k true b) = invCount b + prefixFalse k b
  | 0, _, _ => rfl
  | n + 1, k, b => by
    refine Fin.cases ?_ (fun k' => ?_) k
    · rw [insertBool_zero, prefixFalse_zero]; simp [invCount]
    · rw [insertBool_succ, prefixFalse_succ]
      change (if b 0 = true then 0 else trueCount (insertBool k' true (fun i => b i.succ))) +
          invCount (insertBool k' true (fun i => b i.succ)) =
        ((if b 0 = true then 0 else trueCount (fun i => b i.succ)) + invCount (fun i => b i.succ)) +
          ((if b 0 = true then 0 else 1) + prefixFalse k' (fun i => b i.succ))
      rw [trueCount_insertBool_true, invCount_insertBool_true (n := n) k' (fun i => b i.succ)]
      cases b 0 with
      | false => simp; omega
      | true => simp

private theorem invCount_insertBool_false : ∀ {n : Nat} (k : Fin (n + 1)) (b : Fin n → Bool),
    invCount (insertBool k false b) = invCount b + suffixTrue k b
  | 0, _, _ => rfl
  | n + 1, k, b => by
    refine Fin.cases ?_ (fun k' => ?_) k
    · rw [insertBool_zero, suffixTrue_zero]
      change (if false = true then 0 else trueCount b) + invCount b = invCount b + trueCount b
      simp only [Bool.false_eq_true, ↓reduceIte]; omega
    · rw [insertBool_succ, suffixTrue_succ]
      change (if b 0 = true then 0 else trueCount (insertBool k' false (fun i => b i.succ))) +
          invCount (insertBool k' false (fun i => b i.succ)) =
        ((if b 0 = true then 0 else trueCount (fun i => b i.succ)) + invCount (fun i => b i.succ)) +
          suffixTrue k' (fun i => b i.succ)
      rw [trueCount_insertBool_false, invCount_insertBool_false (n := n) k' (fun i => b i.succ)]
      cases b 0 with
      | false => simp; omega
      | true => simp

private theorem trueCount_takeBool : ∀ {n : Nat} (k : Fin (n + 1)) (b : Fin n → Bool),
    trueCount (takeBool k b) = prefixTrue k b
  | 0, k, _ => by
    have hk : k.1 = 0 := by omega
    have hcongr : ∀ {m₁ m₂ : Nat} (h : m₁ = m₂) (u : Fin m₁ → Bool),
        trueCount u = trueCount (fun i : Fin m₂ => u ⟨i.1, by omega⟩) := by
      intro m₁ m₂ h u; subst h; rfl
    rw [hcongr hk]; rfl
  | n + 1, k, b => by
    refine Fin.cases ?_ (fun k' => ?_) k
    · rw [prefixTrue_zero]; rfl
    · rw [prefixTrue_succ]
      exact congrArg _ (trueCount_takeBool (n := n) k' (fun i => b i.succ))

private theorem trueCount_dropBool : ∀ {n : Nat} (k : Fin (n + 1)) (b : Fin n → Bool),
    trueCount (dropBool k b) = suffixTrue k b
  | 0, k, _ => by
    have h0 : 0 - k.1 = 0 := Nat.zero_sub _
    have hcongr : ∀ {m₁ m₂ : Nat} (h : m₁ = m₂) (u : Fin m₁ → Bool),
        trueCount u = trueCount (fun i : Fin m₂ => u ⟨i.1, by omega⟩) := by
      intro m₁ m₂ h u; subst h; rfl
    rw [hcongr h0]; rfl
  | n + 1, k, b => by
    refine Fin.cases ?_ (fun k' => ?_) k
    · rw [suffixTrue_zero]
      have hcongr : ∀ {m₁ m₂ : Nat} (h : m₁ = m₂) (u : Fin m₁ → Bool) (v : Fin m₂ → Bool),
          (∀ i : Fin m₁, u i = v ⟨i.1, by omega⟩) → trueCount u = trueCount v := by
        intro m₁ m₂ h u v huv; subst h; congr 1; funext i; exact huv i
      exact hcongr (Nat.sub_zero _) (dropBool 0 b) b (fun i => by simp [dropBool])
    · rw [suffixTrue_succ, ← trueCount_dropBool (n := n) k' (fun i => b i.succ)]
      have hcongr : ∀ {m₁ m₂ : Nat} (h : m₁ = m₂) (u : Fin m₁ → Bool) (v : Fin m₂ → Bool),
          (∀ i : Fin m₁, u i = v ⟨i.1, by omega⟩) → trueCount u = trueCount v := by
        intro m₁ m₂ h u v huv; subst h; congr 1; funext i; exact huv i
      exact hcongr (by simp [Fin.val_succ]) (dropBool k'.succ b) (dropBool k' (fun i => b i.succ))
        (fun i => by simp [dropBool]; congr 1; apply Fin.ext; simp; omega)

private theorem falseCount_takeBool {n : Nat} (k : Fin (n + 1)) (b : Fin n → Bool) :
    falseCount (takeBool k b) = prefixFalse k b := by
  have h1 := trueCount_add_falseCount (takeBool k b)
  have h2 := trueCount_takeBool k b
  have h3 := prefixTrue_add_prefixFalse k b
  omega

private theorem invCount_split : ∀ {n : Nat} (k : Fin (n + 1)) (b : Fin n → Bool),
    invCount b = invCount (takeBool k b) + invCount (dropBool k b) +
      falseCount (takeBool k b) * trueCount (dropBool k b)
  | 0, k, _ => by
    have hk : k = 0 := Fin.ext (by omega); subst hk; rfl
  | n + 1, k, b => by
    refine Fin.cases ?_ (fun k' => ?_) k
    · have htake_inv : invCount (takeBool (0 : Fin (n + 2)) b) = 0 := rfl
      have htake_fc : falseCount (takeBool (0 : Fin (n + 2)) b) = 0 := rfl
      have hcongr : ∀ {m₁ m₂ : Nat} (h : m₁ = m₂) (u : Fin m₁ → Bool) (v : Fin m₂ → Bool),
          (∀ i : Fin m₁, u i = v ⟨i.1, by omega⟩) → invCount u = invCount v := by
        intro m₁ m₂ h u v huv; subst h; congr 1; funext i; exact huv i
      have hdrop : invCount (dropBool (0 : Fin (n + 2)) b) = invCount b :=
        hcongr (Nat.sub_zero _) (dropBool 0 b) b (fun i => by simp [dropBool])
      rw [htake_inv, htake_fc, hdrop]
      simp
    · have ih := invCount_split (n := n) k' (fun i => b i.succ)
      have hdrop_inv : invCount (dropBool k'.succ b) = invCount (dropBool k' (fun i => b i.succ)) := by
        have hcongr : ∀ {m₁ m₂ : Nat} (h : m₁ = m₂) (u : Fin m₁ → Bool) (v : Fin m₂ → Bool),
            (∀ i : Fin m₁, u i = v ⟨i.1, by omega⟩) → invCount u = invCount v := by
          intro m₁ m₂ h u v huv; subst h; congr 1; funext i; exact huv i
        exact hcongr (by simp [Fin.val_succ]) _ _ (fun i => by simp [dropBool]; congr 1; apply Fin.ext; simp; omega)
      have hdrop_tc : trueCount (dropBool k'.succ b) = trueCount (dropBool k' (fun i => b i.succ)) := by
        rw [trueCount_dropBool, trueCount_dropBool, suffixTrue_succ]
      have htc_tail : trueCount (fun i => b i.succ) =
          trueCount (takeBool k' (fun i => b i.succ)) + trueCount (dropBool k' (fun i => b i.succ)) := by
        rw [trueCount_takeBool, trueCount_dropBool, prefixTrue_add_suffixTrue]
      change (if b 0 then 0 else trueCount (fun i => b i.succ)) + invCount (fun i => b i.succ) =
        ((if b 0 then 0 else trueCount (takeBool k' (fun i => b i.succ))) +
          invCount (takeBool k' (fun i => b i.succ))) +
        invCount (dropBool k'.succ b) +
        ((if b 0 then 0 else 1) + falseCount (takeBool k' (fun i => b i.succ))) *
          trueCount (dropBool k'.succ b)
      rw [ih, hdrop_inv, hdrop_tc, htc_tail]
      cases b 0 with
      | false => simp; ring
      | true => simp

private def sumBoolVec {k : Type} [CommRing k] {C : NonNegChainComplex k} {r : Nat} :
    ∀ (n : Nat), ((Fin n → Bool) → EndMap C r) → EndMap C r
  | 0, F => F (fun i => Fin.elim0 i)
  | n + 1, F =>
    addEnd
      (sumBoolVec n (fun b => F (Fin.cons true b)))
      (sumBoolVec n (fun b => F (Fin.cons false b)))

private theorem sumBoolVec_congr {k : Type} [CommRing k] {C : NonNegChainComplex k} {r : Nat} :
    ∀ (n : Nat) {F G : (Fin n → Bool) → EndMap C r}, (∀ b, F b = G b) →
      sumBoolVec n F = sumBoolVec n G
  | 0, _, _, h => h _
  | n + 1, _, _, h => by
    simp only [sumBoolVec]
    rw [sumBoolVec_congr n (fun b => h _), sumBoolVec_congr n (fun b => h _)]

private theorem sumBoolVec_zero {k : Type} [CommRing k] {C : NonNegChainComplex k} {r : Nat} :
    ∀ (n : Nat), sumBoolVec n (fun _ => zeroEnd C r) = zeroEnd C r
  | 0 => rfl
  | n + 1 => by simp only [sumBoolVec, sumBoolVec_zero n, addEnd_zero_left]

private theorem sumBoolVec_add {k : Type} [CommRing k] {C : NonNegChainComplex k} {r : Nat} :
    ∀ (n : Nat) (F G : (Fin n → Bool) → EndMap C r),
      sumBoolVec n (fun b => addEnd (F b) (G b)) = addEnd (sumBoolVec n F) (sumBoolVec n G)
  | 0, _, _ => rfl
  | n + 1, F, G => by
    simp only [sumBoolVec, sumBoolVec_add n]
    apply endMap_ext; intro m x
    simp only [addEnd_apply]; abel

private theorem sumBoolVec_zsmul {k : Type} [CommRing k] {C : NonNegChainComplex k} {r : Nat} :
    ∀ (n : Nat) (c : Int) (F : (Fin n → Bool) → EndMap C r),
      sumBoolVec n (fun b => zsmulEnd c (F b)) = zsmulEnd c (sumBoolVec n F)
  | 0, _, _ => rfl
  | n + 1, c, F => by
    simp only [sumBoolVec, sumBoolVec_zsmul n, zsmulEnd_addEnd]

private theorem sumBoolVec_castEnd {k : Type} [CommRing k] {C : NonNegChainComplex k} {r₁ r₂ : Nat}
    (h : r₁ = r₂) : ∀ (n : Nat) (F : (Fin n → Bool) → EndMap C r₁),
      castEnd h (sumBoolVec n F) = sumBoolVec n (fun b => castEnd h (F b))
  | 0, _ => rfl
  | n + 1, F => by
    simp only [sumBoolVec, castEnd_addEnd, sumBoolVec_castEnd h n]

private theorem sumBoolVec_compEnd_left {k : Type} [CommRing k] {C : NonNegChainComplex k} {r s : Nat}
    (f : EndMap C r) : ∀ (n : Nat) (F : (Fin n → Bool) → EndMap C s),
      compEnd f (sumBoolVec n F) = sumBoolVec n (fun b => compEnd f (F b))
  | 0, _ => rfl
  | n + 1, F => by
    simp only [sumBoolVec, compEnd_add_right, sumBoolVec_compEnd_left f n]

private theorem sumBoolVec_compEnd_right {k : Type} [CommRing k] {C : NonNegChainComplex k} {r s : Nat}
    (g : EndMap C s) : ∀ (n : Nat) (F : (Fin n → Bool) → EndMap C r),
      compEnd (sumBoolVec n F) g = sumBoolVec n (fun b => compEnd (F b) g)
  | 0, _ => rfl
  | n + 1, F => by
    simp only [sumBoolVec, compEnd_add_left, sumBoolVec_compEnd_right g n]

private theorem diffEnd_sumBoolVec {k : Type} [CommRing k] {C : NonNegChainComplex k} {r : Nat} :
    ∀ (n : Nat) (F : (Fin n → Bool) → EndMap C (r + 1)),
      diffEnd (sumBoolVec n F) = sumBoolVec n (fun b => diffEnd (F b))
  | 0, _ => rfl
  | n + 1, F => by
    simp only [sumBoolVec, diffEnd_addEnd, diffEnd_sumBoolVec n]

private theorem sumBoolVec_sumFinEnd {k : Type} [CommRing k] {C : NonNegChainComplex k} {r : Nat} :
    ∀ (m n : Nat) (F : (Fin n → Bool) → Fin m → EndMap C r),
      sumBoolVec n (fun b => sumFinEnd m (fun i => F b i)) =
        sumFinEnd m (fun i => sumBoolVec n (fun b => F b i))
  | 0, n, _ => by simp [sumFinEnd, sumBoolVec_zero]
  | m + 1, n, F => by
    simp only [sumFinEnd, sumBoolVec_add, sumBoolVec_sumFinEnd m n]

private theorem sumBoolVec_insertBool {k : Type} [CommRing k] {C : NonNegChainComplex k} {r : Nat} :
    ∀ {n : Nat} (j : Fin (n + 1)) (F : (Fin (n + 1) → Bool) → EndMap C r),
      sumBoolVec (n + 1) F =
        addEnd
          (sumBoolVec n (fun b => F (insertBool j true b)))
          (sumBoolVec n (fun b => F (insertBool j false b)))
  | 0, j, F => by
    have hj : j = 0 := Fin.ext (by omega); subst hj
    simp only [sumBoolVec, insertBool_zero]
  | n + 1, j, F => by
    refine Fin.cases ?_ (fun j' => ?_) j
    · simp only [sumBoolVec, insertBool_zero]
    · change addEnd (sumBoolVec (n + 1) (fun b => F (Fin.cons true b)))
          (sumBoolVec (n + 1) (fun b => F (Fin.cons false b))) =
        addEnd (sumBoolVec (n + 1) (fun b => F (insertBool j'.succ true b)))
          (sumBoolVec (n + 1) (fun b => F (insertBool j'.succ false b)))
      rw [sumBoolVec_insertBool (n := n) j' (fun b => F (Fin.cons true b)),
        sumBoolVec_insertBool (n := n) j' (fun b => F (Fin.cons false b))]
      have h1 : ∀ v : Bool,
          sumBoolVec (n + 1) (fun b => F (insertBool j'.succ v b)) =
            addEnd
              (sumBoolVec n (fun b => F (Fin.cons true (insertBool j' v b))))
              (sumBoolVec n (fun b => F (Fin.cons false (insertBool j' v b)))) := by
        intro v; rfl
      rw [h1 true, h1 false]
      apply endMap_ext; intro m x
      simp only [addEnd_apply]; abel

private theorem sumBoolVec_append {k : Type} [CommRing k] {C : NonNegChainComplex k} {r : Nat} :
    ∀ (a b : Nat) (F : (Fin (a + b) → Bool) → EndMap C r),
      sumBoolVec (a + b) F =
        sumBoolVec a (fun u => sumBoolVec b (fun v => F (appendBool u v)))
  | 0, b, F => by
    simp only [sumBoolVec]
    have hcongr : ∀ {m₁ m₂ : Nat} (h : m₁ = m₂) (G : (Fin m₁ → Bool) → EndMap C r),
        sumBoolVec m₁ G = sumBoolVec m₂ (fun v => G (fun i => v ⟨i.1, by omega⟩)) := by
      intro m₁ m₂ h G; subst h; rfl
    rw [hcongr (Nat.zero_add b) F]
    apply sumBoolVec_congr; intro v; congr 1
  | a + 1, b, F => by
    have hcongr : ∀ {m₁ m₂ : Nat} (h : m₁ = m₂) (G : (Fin m₁ → Bool) → EndMap C r),
        sumBoolVec m₁ G = sumBoolVec m₂ (fun v => G (fun i => v ⟨i.1, by omega⟩)) := by
      intro m₁ m₂ h G; subst h; rfl
    rw [hcongr (by omega : a + 1 + b = (a + b) + 1) F]
    simp only [sumBoolVec]
    rw [sumBoolVec_append a b, sumBoolVec_append a b]
    refine congrArg₂ addEnd ?_ ?_
    · apply sumBoolVec_congr; intro u; apply sumBoolVec_congr; intro v
      rfl
    · apply sumBoolVec_congr; intro u; apply sumBoolVec_congr; intro v
      rfl

private theorem sumBoolVec_split_at {k : Type} [CommRing k] {C : NonNegChainComplex k} {r : Nat}
    {n : Nat} (j : Fin (n + 1)) (F : (Fin n → Bool) → EndMap C r) :
    sumBoolVec n F =
      sumBoolVec j.1 (fun u => sumBoolVec (n - j.1) (fun v =>
        F (fun i => appendBool u v ⟨i.1, by omega⟩))) := by
  have hcongr : ∀ {m₁ m₂ : Nat} (h : m₁ = m₂) (G : (Fin m₁ → Bool) → EndMap C r),
      sumBoolVec m₁ G = sumBoolVec m₂ (fun w => G (fun i => w ⟨i.1, by omega⟩)) := by
    intro m₁ m₂ h G; subst h; rfl
  rw [hcongr (by omega : n = j.1 + (n - j.1)) F, sumBoolVec_append]

private theorem takeBool_appendBool {n : Nat} (j : Fin (n + 1))
    (u : Fin j.1 → Bool) (v : Fin (n - j.1) → Bool) :
    takeBool j (fun i => appendBool u v ⟨i.1, by omega⟩) = u := by
  have aux : ∀ (a b : Nat) (u : Fin a → Bool) (v : Fin b → Bool) (i : Fin a),
      appendBool u v ⟨i.1, by omega⟩ = u i := by
    intro a
    induction a with
    | zero => intro _ _ _ i; exact Fin.elim0 i
    | succ a ih =>
      intro b u v i
      refine Fin.cases rfl (fun l => ?_) i
      exact ih b (fun t => u t.succ) v l
  funext i; exact aux j.1 (n - j.1) u v i

private theorem dropBool_appendBool {n : Nat} (j : Fin (n + 1))
    (u : Fin j.1 → Bool) (v : Fin (n - j.1) → Bool) :
    dropBool j (fun i => appendBool u v ⟨i.1, by omega⟩) = v := by
  have aux : ∀ (a b : Nat) (u : Fin a → Bool) (v : Fin b → Bool) (i : Fin b),
      appendBool u v ⟨a + i.1, by omega⟩ = v i := by
    intro a
    induction a with
    | zero => intro _ _ v i; simp [appendBool]
    | succ a ih =>
      intro b u v i
      simp only [appendBool]
      have hidx : (⟨a + 1 + i.1, by omega⟩ : Fin ((a + b) + 1)) =
          Fin.succ ⟨a + i.1, by omega⟩ := Fin.ext (by simp; omega)
      rw [hidx, Fin.cases_succ]
      exact ih b (fun t => u t.succ) v i
  funext i; exact aux j.1 (n - j.1) u v i

-- ============================================================
-- mergeByMask (left factor L(b, g))
-- ============================================================

private def castTuple {G : Type} {a b : Nat} (h : a = b) (g : Fin a → G) : Fin b → G :=
  fun i => g ⟨i.1, by omega⟩

private def mulHead {G : Type} [Group G] {n : Nat} (x : G) (g : Fin (n + 1) → G) : Fin (n + 1) → G :=
  fun i => if i.1 = 0 then x * g 0 else g i

private def mergeByMask {G : Type} [Group G] :
    ∀ {n : Nat} (b : Fin n → Bool), (Fin (n + 1) → G) → (Fin (trueCount b + 1) → G)
  | 0, _, g => g
  | _ + 1, b, g =>
    if hb : b 0 = true then
      fun j =>
        let j' : Fin (trueCount (fun i => b i.succ) + 1 + 1) :=
          ⟨j.1, by have := j.2; simp only [trueCount, hb, ↓reduceIte] at this; omega⟩
        Fin.cases (g 0) (fun l => mergeByMask (fun i => b i.succ) (fun i => g i.succ) l) j'
    else
      fun j =>
        mergeByMask (fun i => b i.succ) (mergeTuple 0 g)
          ⟨j.1, by have := j.2; simp only [trueCount, hb, Bool.false_eq_true, ↓reduceIte, Nat.zero_add] at this; omega⟩

private theorem mergeByMask_succ_true {G : Type} [Group G] {n : Nat} (b : Fin (n + 1) → Bool)
    (g : Fin (n + 2) → G) (hb : b 0 = true) (j : Fin (trueCount b + 1)) :
    mergeByMask b g j =
      Fin.cases (g 0) (fun l => mergeByMask (fun i => b i.succ) (fun i => g i.succ) l)
        ⟨j.1, by have := j.2; simp only [trueCount, hb, ↓reduceIte] at this; omega⟩ := by
  simp only [mergeByMask, hb, ↓reduceDIte]

private theorem mergeByMask_succ_false {G : Type} [Group G] {n : Nat} (b : Fin (n + 1) → Bool)
    (g : Fin (n + 2) → G) (hb : b 0 = false) (j : Fin (trueCount b + 1)) :
    mergeByMask b g j =
      mergeByMask (fun i => b i.succ) (mergeTuple 0 g)
        ⟨j.1, by have := j.2; simp only [trueCount, hb, Bool.false_eq_true, ↓reduceIte, Nat.zero_add] at this; omega⟩ := by
  simp only [mergeByMask, hb, Bool.false_eq_true, ↓reduceDIte]

private theorem mergeByMask_congr {G : Type} [Group G] {m₁ m₂ : Nat} (h : m₁ = m₂)
    (u : Fin m₁ → Bool) (v : Fin m₂ → Bool)
    (g₁ : Fin (m₁ + 1) → G) (g₂ : Fin (m₂ + 1) → G)
    (huv : ∀ i : Fin m₁, u i = v ⟨i.1, by omega⟩)
    (hg : ∀ i : Fin (m₁ + 1), g₁ i = g₂ ⟨i.1, by omega⟩)
    (l : Fin (trueCount u + 1)) :
    mergeByMask u g₁ l = mergeByMask v g₂ ⟨l.1, by subst h; have : u = v := funext huv; subst this; exact l.2⟩ := by
  subst h
  have : u = v := funext huv; subst this
  have : g₁ = g₂ := funext hg; subst this
  rfl

private theorem mergeByMask_mulHead {G : Type} [Group G] :
    ∀ {n : Nat} (b : Fin n → Bool) (x : G) (g : Fin (n + 1) → G),
      mergeByMask b (mulHead x g) = mulHead x (mergeByMask b g)
  | 0, _, _, _ => rfl
  | n + 1, b, x, g => by
    funext j
    cases hb : b 0 with
    | true =>
      rw [mergeByMask_succ_true b (mulHead x g) hb j]
      by_cases hj0 : j.1 = 0
      · have hidx : (⟨j.1, by have := j.2; simp only [trueCount, hb, ↓reduceIte] at this; omega⟩ :
            Fin (trueCount (fun i => b i.succ) + 1 + 1)) = 0 := Fin.ext hj0
        have hjz : j = 0 := Fin.ext hj0
        rw [hidx, Fin.cases_zero]
        simp only [mulHead, hj0, ↓reduceIte]
        rw [mergeByMask_succ_true b g hb 0]
        rfl
      · have hidx : (⟨j.1, by have := j.2; simp only [trueCount, hb, ↓reduceIte] at this; omega⟩ :
            Fin (trueCount (fun i => b i.succ) + 1 + 1)) =
            Fin.succ ⟨j.1 - 1, by have := j.2; simp only [trueCount, hb, ↓reduceIte] at this; omega⟩ :=
          Fin.ext (by simp; omega)
        rw [hidx, Fin.cases_succ]
        simp only [mulHead, hj0, ↓reduceIte]
        rw [mergeByMask_succ_true b g hb j, hidx, Fin.cases_succ]
        exact mergeByMask_congr rfl _ _ _ _ (fun _ => rfl) (fun _ => rfl) _
    | false =>
      rw [mergeByMask_succ_false b (mulHead x g) hb j]
      have hmt : mergeTuple 0 (mulHead x g) = mulHead x (mergeTuple 0 g) := by
        funext i
        by_cases hi0 : i.1 = 0
        · have h0 : i = 0 := Fin.ext hi0; subst h0
          simp [mergeTuple, mulHead, mul_assoc]
        · simp [mergeTuple, mulHead, hi0]
      rw [hmt, mergeByMask_mulHead (n := n) (fun i => b i.succ) x (mergeTuple 0 g)]
      simp only [mulHead]
      by_cases hj0 : j.1 = 0
      · simp only [hj0, ↓reduceIte]
        rw [mergeByMask_succ_false b g hb 0]
        rfl
      · simp only [hj0, ↓reduceIte]
        rw [mergeByMask_succ_false b g hb j]

private theorem mergeTuple_zero_comm {G : Type} [Group G] {n : Nat} (k : Fin (n + 1))
    (g : Fin (n + 3) → G) :
    mergeTuple k (mergeTuple 0 g) = mergeTuple 0 (mergeTuple k.succ g) := by
  funext j
  simp only [mergeTuple, Fin.val_zero, Fin.val_succ, Fin.val_mk, Nat.not_lt_zero, ↓reduceDIte]
  by_cases h0 : j.1 = 0
  · by_cases hk : k.1 = 0
    · simp only [h0, hk, Nat.zero_add, Nat.lt_add_one, Nat.one_ne_zero,
        Nat.lt_irrefl, ↓reduceDIte, mul_assoc]
    · have hlt0 : 0 < k.1 := by omega
      have h1 : 0 < k.1 + 1 := by omega
      have h2 : 0 + 1 < k.1 + 1 := by omega
      simp only [h0, hlt0, h1, h2, ↓reduceDIte]
  · by_cases hlt : j.1 < k.1
    · have hlt' : j.1 + 1 < k.1 + 1 := by omega
      simp only [h0, hlt, hlt', ↓reduceDIte]
    · by_cases heq : j.1 = k.1
      · have hk0 : k.1 ≠ 0 := by omega
        have hk1 : k.1 + 1 ≠ 0 := by omega
        simp only [heq, Nat.lt_irrefl, hk0, hk1, ↓reduceDIte]
      · have hlt' : ¬(j.1 + 1 < k.1 + 1) := by omega
        have heq' : j.1 + 1 ≠ k.1 + 1 := by omega
        have hj1 : j.1 + 1 ≠ 0 := by omega
        simp only [h0, hlt, heq, hlt', heq', hj1, ↓reduceDIte]

private theorem mergeByMask_insertBool_false {G : Type} [Group G] :
    ∀ {n : Nat} (k : Fin (n + 1)) (b : Fin n → Bool) (g : Fin (n + 2) → G),
      mergeByMask (insertBool k false b) g =
        castTuple (by rw [trueCount_insertBool_false]) (mergeByMask b (mergeTuple k g))
  | 0, k, b, g => by
    have hk : k = 0 := Fin.ext (by omega); subst hk
    funext j
    have hj : j = 0 := Fin.ext (by simp only [Fin.val_zero]; have h := j.2; simp only [trueCount, insertBool, Bool.false_eq_true, ↓reduceIte] at h; omega)
    subst hj; rfl
  | n + 1, k, b, g => by
    refine Fin.cases ?_ (fun k' => ?_) k
    · funext j
      simp only [castTuple]
      have hb0 : insertBool (0 : Fin (n + 2)) false b 0 = false := by rw [insertBool_zero, Fin.cons_zero]
      rw [mergeByMask_succ_false _ g hb0 j]
      exact mergeByMask_congr rfl _ b _ _
        (fun i => by rw [insertBool_zero, Fin.cons_succ]) (fun _ => rfl) _
    · funext j
      simp only [castTuple]
      have hins : insertBool k'.succ false b = Fin.cons (b 0) (insertBool k' false (fun i => b i.succ)) := rfl
      cases hb : b 0 with
      | true =>
        have hb' : insertBool k'.succ false b 0 = true := by rw [hins, Fin.cons_zero]; exact hb
        rw [mergeByMask_succ_true _ g hb' j, mergeByMask_succ_true b (mergeTuple k'.succ g) hb]
        by_cases hj0 : j.1 = 0
        · have htc1 : trueCount (insertBool k'.succ false b) = 1 + trueCount (fun i => insertBool k'.succ false b i.succ) := by
            simp only [trueCount, hb', ↓reduceIte]
          have htc2 : trueCount b = 1 + trueCount (fun i => b i.succ) := by
            simp only [trueCount, hb, ↓reduceIte]
          have htc3 := trueCount_insertBool_false k'.succ b
          have h1 : (⟨j.1, by have := j.2; omega⟩ :
              Fin (trueCount (fun i => insertBool k'.succ false b i.succ) + 1 + 1)) = 0 := Fin.ext hj0
          have h2 : (⟨j.1, by have := j.2; omega⟩ :
              Fin (trueCount (fun i => b i.succ) + 1 + 1)) = 0 := Fin.ext hj0
          rw [h1, h2, Fin.cases_zero, Fin.cases_zero]
          simp [mergeTuple]
        · have htc1 : trueCount (insertBool k'.succ false b) = 1 + trueCount (fun i => insertBool k'.succ false b i.succ) := by
            simp only [trueCount, hb', ↓reduceIte]
          have htc2 : trueCount b = 1 + trueCount (fun i => b i.succ) := by
            simp only [trueCount, hb, ↓reduceIte]
          have htc3 := trueCount_insertBool_false k'.succ b
          have htc4 := trueCount_insertBool_false k' (fun i => b i.succ)
          have h1 : (⟨j.1, by have := j.2; omega⟩ :
              Fin (trueCount (fun i => insertBool k'.succ false b i.succ) + 1 + 1)) =
              Fin.succ ⟨j.1 - 1, by have := j.2; omega⟩ :=
            Fin.ext (by simp; omega)
          have h2 : (⟨j.1, by have := j.2; omega⟩ :
              Fin (trueCount (fun i => b i.succ) + 1 + 1)) =
              Fin.succ ⟨j.1 - 1, by have := j.2; omega⟩ :=
            Fin.ext (by simp; omega)
          rw [h1, h2, Fin.cases_succ, Fin.cases_succ]
          rw [mergeByMask_congr rfl _ (insertBool k' false (fun i => b i.succ)) _ _
            (fun i => by rw [hins, Fin.cons_succ]) (fun _ => rfl)]
          have ih := congrFun (mergeByMask_insertBool_false (n := n) k' (fun i => b i.succ) (fun i => g i.succ))
            ⟨j.1 - 1, by have := j.2; omega⟩
          simp only [castTuple] at ih
          rw [ih]
          have hmt : (fun i : Fin (n + 1) => mergeTuple k'.succ g i.succ) =
              mergeTuple k' (fun i => g i.succ) := by
            funext i
            simp only [mergeTuple, Fin.val_succ]
            split_ifs <;> first | omega | rfl
          rw [hmt]
      | false =>
        have hb' : insertBool k'.succ false b 0 = false := by rw [hins, Fin.cons_zero]; exact hb
        have htc2 : trueCount b = trueCount (fun i => b i.succ) := by
          simp only [trueCount, hb, Bool.false_eq_true, ↓reduceIte, Nat.zero_add]
        have htc3 := trueCount_insertBool_false k'.succ b
        have htc4 := trueCount_insertBool_false k' (fun i => b i.succ)
        rw [mergeByMask_succ_false _ g hb' j, mergeByMask_succ_false b (mergeTuple k'.succ g) hb]
        rw [mergeByMask_congr rfl _ (insertBool k' false (fun i => b i.succ)) _ _
          (fun i => by rw [hins, Fin.cons_succ]) (fun _ => rfl)]
        have ih := congrFun (mergeByMask_insertBool_false (n := n) k' (fun i => b i.succ) (mergeTuple 0 g))
          ⟨j.1, by have := j.2; omega⟩
        simp only [castTuple] at ih
        rw [ih, mergeTuple_zero_comm k' g]

private theorem mergeTuple_mergeByMask_insertBool_true {G : Type} [Group G] :
    ∀ {n : Nat} (k : Fin (n + 1)) (b : Fin n → Bool) (g : Fin (n + 2) → G),
      mergeTuple (n := trueCount b)
          ⟨prefixTrue k b, by have := prefixTrue_add_suffixTrue k b; omega⟩
          (castTuple (by rw [trueCount_insertBool_true]) (mergeByMask (insertBool k true b) g)) =
        castTuple (by rw [trueCount_insertBool_false]) (mergeByMask (insertBool k false b) g)
  | 0, k, b, g => by
    have hk : k = 0 := Fin.ext (by omega); subst hk
    funext j
    have hj : j = 0 := Fin.ext (by simp only [Fin.val_zero]; have h := j.2; simp only [trueCount] at h; omega)
    subst hj; rfl
  | n + 1, k, b, g => by
    refine Fin.cases ?_ (fun k' => ?_) k
    · funext j
      have hpt : prefixTrue (0 : Fin (n + 2)) b = 0 := prefixTrue_zero b
      have hmt0 : mergeTuple 0 g = mulHead (g 0) (fun i => g i.succ) := by
        funext i
        by_cases hi0 : i.1 = 0
        · simp [mergeTuple, mulHead, hi0]
        · simp only [mergeTuple, mulHead, hi0, Fin.val_zero, Nat.not_lt_zero, ↓reduceDIte, ↓reduceIte]; rfl
      have hmb_t : ∀ l : Fin (trueCount b + 2),
          mergeByMask (insertBool (0 : Fin (n + 2)) true b) g ⟨l.1, by rw [trueCount_insertBool_true]; exact l.2⟩ =
          Fin.cases (g 0) (fun t => mergeByMask b (fun i => g i.succ) t) l := by
        intro l
        have hb0 : insertBool (0 : Fin (n + 2)) true b 0 = true := by rw [insertBool_zero, Fin.cons_zero]
        rw [mergeByMask_succ_true _ g hb0]
        refine Fin.cases ?_ (fun t => ?_) l
        · rfl
        · have htc_t : trueCount (fun i => insertBool (0 : Fin (n + 2)) true b i.succ) = trueCount b := by
            simp only [insertBool_zero, Fin.cons_succ]
          have hidx : (⟨t.succ.1, by have := t.succ.2; omega⟩ :
              Fin (trueCount (fun i => insertBool (0 : Fin (n + 2)) true b i.succ) + 1 + 1)) =
              Fin.succ ⟨t.1, by have := t.2; omega⟩ := Fin.ext (by simp)
          rw [hidx, Fin.cases_succ, Fin.cases_succ]
          exact mergeByMask_congr rfl _ b _ _ (fun i => by rw [insertBool_zero, Fin.cons_succ]) (fun _ => rfl) _
      have hmb_f : mergeByMask (insertBool (0 : Fin (n + 2)) false b) g ⟨j.1, by rw [trueCount_insertBool_false]; exact j.2⟩ =
          mergeByMask b (mergeTuple 0 g) j := by
        have hb0 : insertBool (0 : Fin (n + 2)) false b 0 = false := by rw [insertBool_zero, Fin.cons_zero]
        rw [mergeByMask_succ_false _ g hb0]
        exact mergeByMask_congr rfl _ b _ _ (fun i => by rw [insertBool_zero, Fin.cons_succ]) (fun _ => rfl) _
      simp only [mergeTuple, castTuple, hpt, Nat.not_lt_zero, ↓reduceDIte]
      rw [hmb_f, hmt0, mergeByMask_mulHead]
      by_cases hj0 : j.1 = 0
      · rw [dif_pos hj0, hmb_t ⟨0, by omega⟩, hmb_t ⟨1, by omega⟩]
        simp only [mulHead, hj0, ↓reduceIte]
        have h0 : (⟨0, by omega⟩ : Fin (trueCount b + 2)) = 0 := rfl
        have h1 : (⟨1, by omega⟩ : Fin (trueCount b + 2)) = Fin.succ 0 := rfl
        rw [h0, h1, Fin.cases_zero, Fin.cases_succ]
      · rw [dif_neg hj0, hmb_t ⟨j.1 + 1, by omega⟩]
        simp only [mulHead, hj0, ↓reduceIte]
        have hidx : (⟨j.1 + 1, by omega⟩ : Fin (trueCount b + 2)) = Fin.succ j := Fin.ext (by simp)
        rw [hidx, Fin.cases_succ]
    · funext j
      cases hb : b 0 with
      | true =>
        have hpt : prefixTrue k'.succ b = 1 + prefixTrue k' (fun i => b i.succ) := by
          rw [prefixTrue_succ]; simp [hb]
        have hbt : insertBool k'.succ true b 0 = true := by rw [insertBool_succ, Fin.cons_zero]; exact hb
        have hbf : insertBool k'.succ false b 0 = true := by rw [insertBool_succ, Fin.cons_zero]; exact hb
        have hmb_t : ∀ l : Fin (trueCount b + 2),
            mergeByMask (insertBool k'.succ true b) g ⟨l.1, by rw [trueCount_insertBool_true]; exact l.2⟩ =
            Fin.cases (g 0) (fun t => mergeByMask (insertBool k' true (fun i => b i.succ)) (fun i => g i.succ) t)
              ⟨l.1, by have := l.2; simp only [trueCount, hb, ↓reduceIte] at this; rw [trueCount_insertBool_true]; omega⟩ := by
          intro l; rw [mergeByMask_succ_true _ g hbt]; rfl
        have hmb_f : mergeByMask (insertBool k'.succ false b) g ⟨j.1, by rw [trueCount_insertBool_false]; exact j.2⟩ =
            Fin.cases (g 0) (fun t => mergeByMask (insertBool k' false (fun i => b i.succ)) (fun i => g i.succ) t)
              ⟨j.1, by have := j.2; simp only [trueCount, hb, ↓reduceIte] at this; rw [trueCount_insertBool_false]; omega⟩ := by
          rw [mergeByMask_succ_true _ g hbf]; rfl
        simp only [mergeTuple, castTuple, hpt]
        rw [hmb_f]
        by_cases hj0 : j.1 = 0
        · have hlt : j.1 < 1 + prefixTrue k' (fun i => b i.succ) := by omega
          rw [dif_pos hlt, hmb_t ⟨j.1, by omega⟩]
          have h1 : (⟨j.1, by have := j.2; simp only [trueCount, hb, ↓reduceIte] at this; rw [trueCount_insertBool_true]; omega⟩ :
              Fin (trueCount (insertBool k' true (fun i => b i.succ)) + 1 + 1)) = 0 := Fin.ext hj0
          have h2 : (⟨j.1, by have := j.2; simp only [trueCount, hb, ↓reduceIte] at this; rw [trueCount_insertBool_false]; omega⟩ :
              Fin (trueCount (insertBool k' false (fun i => b i.succ)) + 1 + 1)) = 0 := Fin.ext hj0
          rw [h1, h2, Fin.cases_zero, Fin.cases_zero]
        · have hjpos : 0 < j.1 := by omega
          have ih := congrFun (mergeTuple_mergeByMask_insertBool_true (n := n) k' (fun i => b i.succ) (fun i => g i.succ))
            ⟨j.1 - 1, by have := j.2; simp only [trueCount, hb, ↓reduceIte] at this; omega⟩
          simp only [mergeTuple, castTuple] at ih
          have h2 : (⟨j.1, by have := j.2; simp only [trueCount, hb, ↓reduceIte] at this; rw [trueCount_insertBool_false]; omega⟩ :
              Fin (trueCount (insertBool k' false (fun i => b i.succ)) + 1 + 1)) =
              Fin.succ ⟨j.1 - 1, by have := j.2; simp only [trueCount, hb, ↓reduceIte] at this; rw [trueCount_insertBool_false]; omega⟩ :=
            Fin.ext (by simp; omega)
          rw [h2, Fin.cases_succ]
          by_cases hlt : j.1 - 1 < prefixTrue k' (fun i => b i.succ)
          · have hlt' : j.1 < 1 + prefixTrue k' (fun i => b i.succ) := by omega
            rw [dif_pos hlt', hmb_t ⟨j.1, by omega⟩]
            rw [dif_pos hlt] at ih
            have h1 : (⟨j.1, by have := j.2; simp only [trueCount, hb, ↓reduceIte] at this; rw [trueCount_insertBool_true]; omega⟩ :
                Fin (trueCount (insertBool k' true (fun i => b i.succ)) + 1 + 1)) =
                Fin.succ ⟨j.1 - 1, by have := j.2; simp only [trueCount, hb, ↓reduceIte] at this; rw [trueCount_insertBool_true]; omega⟩ :=
              Fin.ext (by simp; omega)
            rw [h1, Fin.cases_succ]; exact ih
          · have hlt' : ¬(j.1 < 1 + prefixTrue k' (fun i => b i.succ)) := by omega
            rw [dif_neg hlt']
            rw [dif_neg hlt] at ih
            by_cases heq : j.1 - 1 = prefixTrue k' (fun i => b i.succ)
            · have heq' : j.1 = 1 + prefixTrue k' (fun i => b i.succ) := by omega
              rw [dif_pos heq', hmb_t ⟨1 + prefixTrue k' (fun i => b i.succ), by omega⟩,
                hmb_t ⟨1 + prefixTrue k' (fun i => b i.succ) + 1, by omega⟩]
              rw [dif_pos heq] at ih
              have hs1 : (⟨1 + prefixTrue k' (fun i => b i.succ), by
                  have := prefixTrue_add_suffixTrue k' (fun i => b i.succ); rw [trueCount_insertBool_true]; omega⟩ :
                  Fin (trueCount (insertBool k' true (fun i => b i.succ)) + 1 + 1)) =
                  Fin.succ ⟨prefixTrue k' (fun i => b i.succ), by
                    have := prefixTrue_add_suffixTrue k' (fun i => b i.succ); rw [trueCount_insertBool_true]; omega⟩ :=
                Fin.ext (by simp; omega)
              have hs2 : (⟨1 + prefixTrue k' (fun i => b i.succ) + 1, by
                  have := prefixTrue_add_suffixTrue k' (fun i => b i.succ); rw [trueCount_insertBool_true]; omega⟩ :
                  Fin (trueCount (insertBool k' true (fun i => b i.succ)) + 1 + 1)) =
                  Fin.succ ⟨prefixTrue k' (fun i => b i.succ) + 1, by
                    have := prefixTrue_add_suffixTrue k' (fun i => b i.succ); rw [trueCount_insertBool_true]; omega⟩ :=
                Fin.ext (by simp; omega)
              rw [hs1, hs2, Fin.cases_succ, Fin.cases_succ]
              exact ih
            · have heq' : ¬(j.1 = 1 + prefixTrue k' (fun i => b i.succ)) := by omega
              rw [dif_neg heq', hmb_t ⟨j.1 + 1, by omega⟩]
              rw [dif_neg heq] at ih
              have h1 : (⟨j.1 + 1, by have := j.2; simp only [trueCount, hb, ↓reduceIte] at this; rw [trueCount_insertBool_true]; omega⟩ :
                  Fin (trueCount (insertBool k' true (fun i => b i.succ)) + 1 + 1)) =
                  Fin.succ ⟨j.1 - 1 + 1, by have := j.2; simp only [trueCount, hb, ↓reduceIte] at this; rw [trueCount_insertBool_true]; omega⟩ :=
                Fin.ext (by simp; omega)
              rw [h1, Fin.cases_succ]; exact ih
      | false =>
        have hpt : prefixTrue k'.succ b = prefixTrue k' (fun i => b i.succ) := by
          rw [prefixTrue_succ]; simp [hb]
        have hbt : insertBool k'.succ true b 0 = false := by rw [insertBool_succ, Fin.cons_zero]; exact hb
        have hbf : insertBool k'.succ false b 0 = false := by rw [insertBool_succ, Fin.cons_zero]; exact hb
        have hjlt : j.1 < trueCount (fun i => b i.succ) + 1 := by
          have := j.2; simp only [trueCount, hb, Bool.false_eq_true, ↓reduceIte, Nat.zero_add] at this; exact this
        have ih := congrFun (mergeTuple_mergeByMask_insertBool_true (n := n) k' (fun i => b i.succ) (mergeTuple 0 g))
          ⟨j.1, hjlt⟩
        simp only [mergeTuple, castTuple, hpt] at ih ⊢
        rw [mergeByMask_succ_false _ g hbf]
        by_cases hlt : j.1 < prefixTrue k' (fun i => b i.succ)
        · rw [dif_pos hlt, mergeByMask_succ_false _ g hbt]
          rw [dif_pos hlt] at ih; exact ih
        · rw [dif_neg hlt]
          rw [dif_neg hlt] at ih
          by_cases heq : j.1 = prefixTrue k' (fun i => b i.succ)
          · rw [dif_pos heq, mergeByMask_succ_false _ g hbt, mergeByMask_succ_false _ g hbt]
            rw [dif_pos heq] at ih; exact ih
          · rw [dif_neg heq, mergeByMask_succ_false _ g hbt]
            rw [dif_neg heq] at ih; exact ih

private theorem leftTuple_mergeByMask_insertBool_true {G : Type} [Group G] :
    ∀ {n : Nat} (k : Fin (n + 1)) (b : Fin n → Bool) (g : Fin (n + 2) → G),
      leftTuple (n := trueCount b)
          ⟨prefixTrue k b, by have := prefixTrue_add_suffixTrue k b; omega⟩
          (castTuple (by rw [trueCount_insertBool_true]) (mergeByMask (insertBool k true b) g)) =
        castTuple (by rw [trueCount_takeBool]) (mergeByMask (takeBool k b) (leftTuple k g))
  | 0, k, b, g => by
    have hk : k = 0 := Fin.ext (by omega); subst hk
    funext j
    have hj : j = 0 := Fin.ext (by simp only [Fin.val_zero]; have h := j.2; simp only [prefixTrue] at h; omega)
    subst hj; rfl
  | n + 1, k, b, g => by
    refine Fin.cases ?_ (fun k' => ?_) k
    · funext j
      have hpt0 := prefixTrue_zero b
      have hj0 : j.1 = 0 := by have h := j.2; simp only [Fin.val_mk] at h; omega
      have h0 : insertBool (0 : Fin (n + 2)) true b 0 = true := by rw [insertBool_zero, Fin.cons_zero]
      simp only [leftTuple, castTuple]
      rw [mergeByMask_succ_true _ g h0]
      have hidx : (⟨j.1, by omega⟩ :
          Fin (trueCount (fun i => insertBool (0 : Fin (n + 2)) true b i.succ) + 1 + 1)) = 0 := Fin.ext hj0
      rw [hidx, Fin.cases_zero]
      have hjz : (⟨j.1, by rw [trueCount_takeBool]; exact j.2⟩ : Fin (trueCount (takeBool (0 : Fin (n + 2)) b) + 1)) = 0 :=
        Fin.ext hj0
      rw [hjz]; rfl
    · funext j
      cases hb : b 0 with
      | true =>
        have hpt : prefixTrue k'.succ b = 1 + prefixTrue k' (fun i => b i.succ) := by
          rw [prefixTrue_succ]; simp [hb]
        have hjlt' : j.1 < 1 + prefixTrue k' (fun i => b i.succ) + 1 := by have h := j.2; simp only [Fin.val_mk] at h; omega
        have hbt : insertBool k'.succ true b 0 = true := by rw [insertBool_succ, Fin.cons_zero]; exact hb
        have htb0 : takeBool k'.succ b ⟨0, by simp⟩ = true := hb
        have htc_ins : trueCount (fun i => insertBool k'.succ true b i.succ) = trueCount (fun i => b i.succ) + 1 := by
          change trueCount (insertBool k' true (fun i => b i.succ)) = _; exact trueCount_insertBool_true k' _
        have hps := prefixTrue_add_suffixTrue k' (fun i => b i.succ)
        have htc_tk : trueCount (fun i => takeBool k'.succ b i.succ) = prefixTrue k' (fun i => b i.succ) := by
          change trueCount (takeBool k' (fun i => b i.succ)) = _; exact trueCount_takeBool k' _
        simp only [leftTuple, castTuple]
        rw [mergeByMask_succ_true _ g hbt, mergeByMask_succ_true (takeBool k'.succ b) (leftTuple k'.succ g) htb0]
        by_cases hj0 : j.1 = 0
        · have h1 : (⟨j.1, by omega⟩ :
              Fin (trueCount (fun i => insertBool k'.succ true b i.succ) + 1 + 1)) = 0 := Fin.ext hj0
          have h2 : (⟨j.1, by omega⟩ :
              Fin (trueCount (fun i => takeBool k'.succ b i.succ) + 1 + 1)) = 0 := Fin.ext hj0
          rw [h1, h2, Fin.cases_zero, Fin.cases_zero]; rfl
        · have ih := congrFun (leftTuple_mergeByMask_insertBool_true (n := n) k' (fun i => b i.succ) (fun i => g i.succ))
            ⟨j.1 - 1, by simp only [Fin.val_mk]; omega⟩
          simp only [leftTuple, castTuple] at ih
          have h1 : (⟨j.1, by omega⟩ :
              Fin (trueCount (fun i => insertBool k'.succ true b i.succ) + 1 + 1)) =
              Fin.succ ⟨j.1 - 1, by omega⟩ :=
            Fin.ext (by simp; omega)
          have h2 : (⟨j.1, by omega⟩ :
              Fin (trueCount (fun i => takeBool k'.succ b i.succ) + 1 + 1)) =
              Fin.succ ⟨j.1 - 1, by omega⟩ :=
            Fin.ext (by simp; omega)
          rw [h1, h2, Fin.cases_succ, Fin.cases_succ]
          exact ih
      | false =>
        have hpt : prefixTrue k'.succ b = prefixTrue k' (fun i => b i.succ) := by
          rw [prefixTrue_succ]; simp [hb]
        have hjlt' : j.1 < prefixTrue k' (fun i => b i.succ) + 1 := by have h := j.2; simp only [Fin.val_mk] at h; omega
        have hbt : insertBool k'.succ true b 0 = false := by rw [insertBool_succ, Fin.cons_zero]; exact hb
        have htb0 : takeBool k'.succ b ⟨0, by simp⟩ = false := hb
        have ih := congrFun (leftTuple_mergeByMask_insertBool_true (n := n) k' (fun i => b i.succ) (mergeTuple 0 g))
          ⟨j.1, hjlt'⟩
        simp only [leftTuple, castTuple] at ih ⊢
        rw [mergeByMask_succ_false _ g hbt, mergeByMask_succ_false (takeBool k'.succ b) (leftTuple k'.succ g) htb0]
        have hmt : leftTuple k' (mergeTuple 0 g) = mergeTuple 0 (leftTuple k'.succ g) := by
          funext i
          by_cases hi0 : i.1 = 0
          · simp [leftTuple, mergeTuple, hi0]
          · simp [leftTuple, mergeTuple, hi0]
        rw [← hmt]; exact ih

private theorem rightTuple_mergeByMask_insertBool_true {G : Type} [Group G] :
    ∀ {n : Nat} (k : Fin (n + 1)) (b : Fin n → Bool) (g : Fin (n + 2) → G),
      rightTuple (n := trueCount b)
          ⟨prefixTrue k b, by have := prefixTrue_add_suffixTrue k b; omega⟩
          (castTuple (by rw [trueCount_insertBool_true]) (mergeByMask (insertBool k true b) g)) =
        castTuple (by change trueCount (dropBool k b) + 1 = trueCount b - prefixTrue k b + 1; rw [trueCount_dropBool]; have := prefixTrue_add_suffixTrue k b; omega)
          (mergeByMask (dropBool k b) (rightTuple k g))
  | 0, k, b, g => by
    have hk : k = 0 := Fin.ext (by omega); subst hk
    funext j
    have hj : j = 0 := Fin.ext (by simp only [Fin.val_zero]; have h := j.2; simp only [trueCount, prefixTrue] at h; omega)
    subst hj; rfl
  | n + 1, k, b, g => by
    refine Fin.cases ?_ (fun k' => ?_) k
    · funext j
      have h0 : insertBool (0 : Fin (n + 2)) true b 0 = true := by rw [insertBool_zero, Fin.cons_zero]
      have hpt : prefixTrue (0 : Fin (n + 2)) b = 0 := prefixTrue_zero b
      have htc_tail : trueCount (fun i => insertBool (0 : Fin (n + 2)) true b i.succ) = trueCount b := by
        simp only [insertBool_zero, Fin.cons_succ]
      have hjlt : j.1 < trueCount b + 1 := by have h := j.2; simp only [Fin.val_mk] at h; omega
      simp only [rightTuple, castTuple]
      rw [mergeByMask_succ_true _ g h0]
      have hidx : (⟨prefixTrue (0 : Fin (n + 2)) b + 1 + j.1, by omega⟩ :
          Fin (trueCount (fun i => insertBool (0 : Fin (n + 2)) true b i.succ) + 1 + 1)) =
          Fin.succ ⟨j.1, by omega⟩ :=
        Fin.ext (by simp [hpt]; omega)
      rw [hidx, Fin.cases_succ]
      exact mergeByMask_congr (Nat.sub_zero _).symm
        (fun i => insertBool (0 : Fin (n + 2)) true b i.succ) (dropBool 0 b)
        (fun i => g i.succ) (rightTuple 0 g)
        (fun i => by rw [insertBool_zero, Fin.cons_succ]; simp [dropBool])
        (fun i => by simp [rightTuple]; congr 1; apply Fin.ext; simp; omega)
        ⟨j.1, by omega⟩
    · funext j
      have hdrop_eq : ∀ (l : Fin (trueCount (dropBool k' (fun i => b i.succ)) + 1)),
          mergeByMask (dropBool k' (fun i => b i.succ)) (rightTuple k' (fun i => g i.succ)) l =
          mergeByMask (dropBool k'.succ b) (rightTuple k'.succ g)
            ⟨l.1, by have hlt := l.2; have h1 := trueCount_dropBool k' (fun i => b i.succ); have h2 := trueCount_dropBool k'.succ b; have h3 := suffixTrue_succ k' b; omega⟩ := by
        intro l
        exact mergeByMask_congr (by simp [Fin.val_succ]) _ _ _ _
          (fun i => by simp [dropBool]; congr 1; apply Fin.ext; simp; omega)
          (fun i => by simp [rightTuple]; congr 1; apply Fin.ext; simp; omega) l
      have htc_ins : trueCount (fun i => insertBool k'.succ true b i.succ) = trueCount (fun i => b i.succ) + 1 := by
        change trueCount (insertBool k' true (fun i => b i.succ)) = _; exact trueCount_insertBool_true k' _
      have hps := prefixTrue_add_suffixTrue k' (fun i => b i.succ)
      cases hb : b 0 with
      | true =>
        have hbt : insertBool k'.succ true b 0 = true := by rw [insertBool_succ, Fin.cons_zero]; exact hb
        have hpt : prefixTrue k'.succ b = 1 + prefixTrue k' (fun i => b i.succ) := by
          rw [prefixTrue_succ]; simp [hb]
        have htc_b : trueCount b = 1 + trueCount (fun i => b i.succ) := by
          simp only [trueCount, hb, ↓reduceIte]
        have hjlt : j.1 < trueCount (fun i => b i.succ) - prefixTrue k' (fun i => b i.succ) + 1 := by
          have h := j.2; simp only [Fin.val_mk] at h; omega
        have ih := congrFun (rightTuple_mergeByMask_insertBool_true (n := n) k' (fun i => b i.succ) (fun i => g i.succ))
          ⟨j.1, hjlt⟩
        simp only [rightTuple, castTuple] at ih ⊢
        rw [mergeByMask_succ_true _ g hbt]
        have hidx : (⟨prefixTrue k'.succ b + 1 + j.1, by omega⟩ :
            Fin (trueCount (fun i => insertBool k'.succ true b i.succ) + 1 + 1)) =
            Fin.succ ⟨prefixTrue k' (fun i => b i.succ) + 1 + j.1, by omega⟩ :=
          Fin.ext (by simp [hpt]; omega)
        rw [hidx, Fin.cases_succ]
        exact ih.trans (hdrop_eq _)
      | false =>
        have hbt : insertBool k'.succ true b 0 = false := by rw [insertBool_succ, Fin.cons_zero]; exact hb
        have hpt : prefixTrue k'.succ b = prefixTrue k' (fun i => b i.succ) := by
          rw [prefixTrue_succ]; simp [hb]
        have htc_b : trueCount b = trueCount (fun i => b i.succ) := by
          simp only [trueCount, hb, Bool.false_eq_true, ↓reduceIte, Nat.zero_add]
        have hjlt : j.1 < trueCount (fun i => b i.succ) - prefixTrue k' (fun i => b i.succ) + 1 := by
          have h := j.2; simp only [Fin.val_mk] at h; omega
        have ih := congrFun (rightTuple_mergeByMask_insertBool_true (n := n) k' (fun i => b i.succ) (mergeTuple 0 g))
          ⟨j.1, hjlt⟩
        simp only [rightTuple, castTuple] at ih ⊢
        rw [mergeByMask_succ_false _ g hbt]
        have hrt : rightTuple k' (mergeTuple 0 g) = rightTuple k' (fun i => g i.succ) := by
          funext i; simp [rightTuple, mergeTuple]
        have hcongr_idx : (⟨prefixTrue k'.succ b + 1 + j.1, by omega⟩ :
            Fin (trueCount (fun i => insertBool k'.succ true b i.succ) + 1)) =
            ⟨prefixTrue k' (fun i => b i.succ) + 1 + j.1, by omega⟩ :=
          Fin.ext (by simp [hpt])
        rw [hcongr_idx]
        exact ih.trans (by rw [hrt, hdrop_eq])

private theorem mergeByMask_has_one {G : Type} [Group G] :
    ∀ {n : Nat} (b : Fin n → Bool) (g : Fin (n + 1) → G) (j : Fin (n + 1)),
      g j = 1 →
      (∀ h : 0 < j.1, b ⟨j.1 - 1, by omega⟩ = true) →
      (∀ h : j.1 < n, b ⟨j.1, h⟩ = true) →
      ∃ l, mergeByMask b g l = 1
  | 0, _, g, j, hj, _, _ => ⟨j, hj⟩
  | n + 1, b, g, j, hj, hprev, hnext => by
    by_cases hj0 : j.1 = 0
    · have hb0 : b 0 = true := by
        have h := hnext (by omega)
        convert h using 2; exact Fin.ext hj0.symm
      refine ⟨0, ?_⟩
      rw [mergeByMask_succ_true b g hb0 0]
      have h0 : j = 0 := Fin.ext hj0
      rw [← h0]; exact hj
    · cases hb0 : b 0 with
      | true =>
        have ih := mergeByMask_has_one (n := n) (fun i => b i.succ) (fun i => g i.succ)
          ⟨j.1 - 1, by omega⟩
          (by convert hj using 2; apply Fin.ext; simp; omega)
          (fun h => by
            have h' : 0 < j.1 - 1 := h
            have := hprev (by omega)
            convert this using 2; apply Fin.ext; simp; omega)
          (fun h => by
            have h' : j.1 - 1 < n := h
            have := hnext (by omega)
            convert this using 2; apply Fin.ext; simp; omega)
        rcases ih with ⟨l, hl⟩
        refine ⟨⟨l.1 + 1, by simp only [trueCount, hb0, ↓reduceIte]; omega⟩, ?_⟩
        rw [mergeByMask_succ_true b g hb0]
        exact hl
      | false =>
        have hjge : j.1 ≥ 2 := by
          by_contra hlt
          have hj1 : j.1 = 1 := by omega
          have := hprev (by omega)
          have h0 : (⟨j.1 - 1, by omega⟩ : Fin (n + 1)) = 0 := Fin.ext (by simp [hj1])
          rw [h0] at this; rw [hb0] at this; cases this
        have ih := mergeByMask_has_one (n := n) (fun i => b i.succ) (mergeTuple 0 g)
          ⟨j.1 - 1, by omega⟩
          (by
            have hne : j.1 - 1 ≠ 0 := by omega
            simp only [mergeTuple, Fin.val_zero, Nat.not_lt_zero, hne, ↓reduceDIte]
            convert hj using 2; apply Fin.ext; simp; omega)
          (fun h => by
            have h' : 0 < j.1 - 1 := h
            have := hprev (by omega)
            convert this using 2; apply Fin.ext; simp; omega)
          (fun h => by
            have h' : j.1 - 1 < n := h
            have := hnext (by omega)
            convert this using 2; apply Fin.ext; simp; omega)
        rcases ih with ⟨l, hl⟩
        refine ⟨⟨l.1, by simp only [trueCount, hb0, Bool.false_eq_true, ↓reduceIte, Nat.zero_add]; exact l.2⟩, ?_⟩
        rw [mergeByMask_succ_false b g hb0]
        exact hl

private theorem insertBool_removeBool : ∀ {t : Nat} (l : Fin (t + 1)) (v : Bool) (u : Fin (t + 1) → Bool),
    u l = v → insertBool l v (removeBool l u) = u
  | 0, l, v, u, hl => by
    funext x
    have hx : x = 0 := Fin.ext (by omega); subst hx
    have hl0 : l = 0 := Fin.ext (by omega); subst hl0
    simp [insertBool, hl]
  | t + 1, l, v, u, hl => by
    revert hl
    refine Fin.cases (fun hl => ?_) (fun l' hl => ?_) l
    · rw [removeBool_zero, insertBool_zero]
      funext x; refine Fin.cases ?_ (fun y => rfl) x; simp [hl]
    · rw [removeBool_succ, insertBool_succ]
      funext x; refine Fin.cases rfl (fun y => ?_) x
      exact congrFun (insertBool_removeBool (t := t) l' v (fun z => u z.succ) hl) y

-- ============================================================
-- splitActAux and splitAct (right factor R(b, g))
-- ============================================================

private def snocTuple {G : Type} {a : Nat} (p : Fin (a + 1) → G) (x : G) : Fin (a + 2) → G :=
  fun i => if h : i.1 < a + 1 then p ⟨i.1, h⟩ else x

private def splitActAux {k G : Type} [CommRing k] [Group G] {C₂ : NonNegChainComplex k}
    (h₂ : HomotopyCoherentAction k G C₂) :
    ∀ {n : Nat} (a : Nat), (Fin (a + 1) → G) → (b : Fin n → Bool) → (Fin n → G) →
      EndMap C₂ (a + falseCount b)
  | 0, a, p, _, _ => h₂.act a p
  | _ + 1, a, p, b, rest =>
    if hb : b 0 = true then
      castEnd (by simp [falseCount, hb])
        (compEnd (h₂.act a p)
          (splitActAux h₂ 0 (fun _ => rest 0) (fun i => b i.succ) (fun i => rest i.succ)))
    else
      castEnd (by simp [falseCount, hb]; omega)
        (splitActAux h₂ (a + 1) (snocTuple p (rest 0)) (fun i => b i.succ) (fun i => rest i.succ))


private theorem splitActAux_zero {k G : Type} [CommRing k] [Group G] {C₂ : NonNegChainComplex k}
    (h₂ : HomotopyCoherentAction k G C₂) (a : Nat) (p : Fin (a + 1) → G)
    (b : Fin 0 → Bool) (rest : Fin 0 → G) :
    splitActAux h₂ a p b rest = h₂.act a p := rfl

private theorem splitActAux_succ_true {k G : Type} [CommRing k] [Group G] {C₂ : NonNegChainComplex k}
    (h₂ : HomotopyCoherentAction k G C₂) {n : Nat} (a : Nat) (p : Fin (a + 1) → G)
    (b : Fin (n + 1) → Bool) (rest : Fin (n + 1) → G) (hb : b 0 = true) :
    splitActAux h₂ a p b rest =
      castEnd (by simp [falseCount, hb])
        (compEnd (h₂.act a p)
          (splitActAux h₂ 0 (fun _ => rest 0) (fun i => b i.succ) (fun i => rest i.succ))) := by
  simp only [splitActAux, hb, ↓reduceDIte]

private theorem splitActAux_succ_false {k G : Type} [CommRing k] [Group G] {C₂ : NonNegChainComplex k}
    (h₂ : HomotopyCoherentAction k G C₂) {n : Nat} (a : Nat) (p : Fin (a + 1) → G)
    (b : Fin (n + 1) → Bool) (rest : Fin (n + 1) → G) (hb : b 0 = false) :
    splitActAux h₂ a p b rest =
      castEnd (by simp [falseCount, hb]; omega)
        (splitActAux h₂ (a + 1) (snocTuple p (rest 0)) (fun i => b i.succ) (fun i => rest i.succ)) := by
  simp only [splitActAux, hb, Bool.false_eq_true, ↓reduceDIte]

private def splitAct {k G : Type} [CommRing k] [Group G] {C₂ : NonNegChainComplex k}
    (h₂ : HomotopyCoherentAction k G C₂) {n : Nat} (b : Fin n → Bool) (g : Fin (n + 1) → G) :
    EndMap C₂ (falseCount b) :=
  castEnd (Nat.zero_add (falseCount b))
    (splitActAux h₂ 0 (fun _ => g 0) b (fun i => g i.succ))

private theorem splitActAux_isChainMap {k G : Type} [CommRing k] [Group G] {C₂ : NonNegChainComplex k}
    (h₂ : HomotopyCoherentAction k G C₂) :
    ∀ {n : Nat} (p : Fin 1 → G) (b : Fin n → Bool) (rest : Fin n → G)
      (h0 : 0 + falseCount b = 0),
      IsChainMap (castEnd h0 (splitActAux h₂ 0 p b rest))
  | 0, p, _, _, _ => by
    rw [splitActAux_zero]
    exact h₂.act_zero_chainMap p
  | n + 1, p, b, rest, h0 => by
    have hb : b 0 = true := by
      cases h : b 0 with
      | true => rfl
      | false => simp [falseCount, h] at h0
    have h0' : 0 + falseCount (fun i => b i.succ) = 0 := by
      simp [falseCount, hb] at h0; omega
    simp only [splitActAux, hb, ↓reduceDIte, castEnd_trans]
    have hstep : castEnd (by omega : 0 + (0 + falseCount (fun i => b i.succ)) = 0)
        (compEnd (h₂.act 0 p) (splitActAux h₂ 0 (fun _ => rest 0) (fun i => b i.succ) (fun i => rest i.succ))) =
        compEnd (h₂.act 0 p) (castEnd h0' (splitActAux h₂ 0 (fun _ => rest 0) (fun i => b i.succ) (fun i => rest i.succ))) := by
      rw [compEnd_cast_right]
    rw [hstep]
    exact isChainMap_compEnd (h₂.act_zero_chainMap p)
      (splitActAux_isChainMap h₂ (fun _ => rest 0) (fun i => b i.succ) (fun i => rest i.succ) h0')

private theorem splitAct_isChainMap {k G : Type} [CommRing k] [Group G] {C₂ : NonNegChainComplex k}
    (h₂ : HomotopyCoherentAction k G C₂) {n : Nat} (b : Fin n → Bool) (g : Fin (n + 1) → G)
    (h0 : falseCount b = 0) :
    IsChainMap (castEnd h0 (splitAct h₂ b g)) := by
  simp only [splitAct, castEnd_trans]
  exact splitActAux_isChainMap h₂ (fun _ => g 0) b (fun i => g i.succ) (by omega)

private theorem splitActAux_congr {k G : Type} [CommRing k] [Group G] {C₂ : NonNegChainComplex k}
    (h₂ : HomotopyCoherentAction k G C₂) {n₁ n₂ : Nat} (hn : n₁ = n₂)
    (a : Nat) (p : Fin (a + 1) → G)
    (b₁ : Fin n₁ → Bool) (b₂ : Fin n₂ → Bool)
    (r₁ : Fin n₁ → G) (r₂ : Fin n₂ → G)
    (hb : ∀ i : Fin n₁, b₁ i = b₂ ⟨i.1, by omega⟩)
    (hr : ∀ i : Fin n₁, r₁ i = r₂ ⟨i.1, by omega⟩) :
    castEnd (by subst hn; have : b₁ = b₂ := funext hb; subst this; rfl)
      (splitActAux h₂ a p b₁ r₁) = splitActAux h₂ a p b₂ r₂ := by
  subst hn
  have : b₁ = b₂ := funext hb; subst this
  have : r₁ = r₂ := funext hr; subst this
  rfl

private theorem splitAct_congr {k G : Type} [CommRing k] [Group G] {C₂ : NonNegChainComplex k}
    (h₂ : HomotopyCoherentAction k G C₂) {n₁ n₂ : Nat} (hn : n₁ = n₂)
    (b₁ : Fin n₁ → Bool) (b₂ : Fin n₂ → Bool)
    (g₁ : Fin (n₁ + 1) → G) (g₂ : Fin (n₂ + 1) → G)
    (hb : ∀ i : Fin n₁, b₁ i = b₂ ⟨i.1, by omega⟩)
    (hg : ∀ i : Fin (n₁ + 1), g₁ i = g₂ ⟨i.1, by omega⟩) :
    castEnd (by subst hn; have : b₁ = b₂ := funext hb; subst this; rfl)
      (splitAct h₂ b₁ g₁) = splitAct h₂ b₂ g₂ := by
  subst hn
  have : b₁ = b₂ := funext hb; subst this
  have : g₁ = g₂ := funext hg; subst this
  rfl

private theorem splitActAux_insertBool_true {k G : Type} [CommRing k] [Group G]
    {C₂ : NonNegChainComplex k} (h₂ : HomotopyCoherentAction k G C₂) :
    ∀ {n : Nat} (j : Fin (n + 1)) (a : Nat) (p : Fin (a + 1) → G)
      (b : Fin n → Bool) (rest : Fin (n + 1) → G),
      splitActAux h₂ a p (insertBool j true b) rest =
        castEnd (by
          rw [falseCount_insertBool_true]
          have h1 := trueCount_add_falseCount (takeBool j b)
          have h2 := trueCount_add_falseCount (dropBool j b)
          have h3 := trueCount_takeBool j b
          have h4 := trueCount_dropBool j b
          have h5 := prefixTrue_add_suffixTrue j b
          have h6 := trueCount_add_falseCount b
          omega)
          (compEnd
            (splitActAux h₂ a p (takeBool j b) (fun i => rest ⟨i.1, by omega⟩))
            (splitAct h₂ (dropBool j b) (fun i => rest ⟨j.1 + i.1, by omega⟩)))
  | 0, j, a, p, b, rest => by
    have hj : j = 0 := Fin.ext (by omega); subst hj
    have h0 : insertBool (0 : Fin 1) true b 0 = true := by rw [insertBool_zero, Fin.cons_zero]
    rw [splitActAux_succ_true h₂ a p _ rest h0]
    simp only [splitAct, splitActAux_zero]
    rfl
  | n + 1, j, a, p, b, rest => by
    refine Fin.cases ?_ (fun j' => ?_) j
    · have h0 : insertBool (0 : Fin (n + 2)) true b 0 = true := by rw [insertBool_zero, Fin.cons_zero]
      rw [splitActAux_succ_true h₂ a p _ rest h0]
      simp only [splitAct, compEnd_cast_right, castEnd_trans]
      have htake0 : splitActAux h₂ a p (takeBool (0 : Fin (n + 2)) b) (fun i => rest ⟨i.1, by omega⟩) = h₂.act a p := rfl
      rw [htake0]
      have hcon := splitActAux_congr h₂ (Nat.sub_zero (n + 1)) 0 (fun _ => rest 0)
        (dropBool 0 b) (fun i => insertBool (0 : Fin (n + 2)) true b i.succ)
        (fun i => rest ⟨0 + i.succ.1, by omega⟩) (fun i => rest i.succ)
        (fun i => by rw [insertBool_zero, Fin.cons_succ]; simp [dropBool])
        (fun i => by congr 1; apply Fin.ext; simp)
      rw [← hcon, compEnd_cast_right, castEnd_trans]; rfl
    · have hins : insertBool j'.succ true b = Fin.cons (b 0) (insertBool j' true (fun i => b i.succ)) := rfl
      cases hb : b 0 with
      | true =>
        have h0 : insertBool j'.succ true b 0 = true := by rw [hins, Fin.cons_zero]; exact hb
        have htb0 : takeBool j'.succ b ⟨0, by simp⟩ = true := hb
        rw [splitActAux_succ_true h₂ a p _ rest h0]
        have htail : splitActAux h₂ 0 (fun _ => rest 0) (fun i => insertBool j'.succ true b i.succ) (fun i => rest i.succ) =
            castEnd (by simp [hins]) (splitActAux h₂ 0 (fun _ => rest 0) (insertBool j' true (fun i => b i.succ)) (fun i => rest i.succ)) :=
          (splitActAux_congr h₂ rfl 0 (fun _ => rest 0) _ _ _ _
            (fun i => by rw [hins, Fin.cons_succ]) (fun _ => rfl)).symm
        rw [htail, splitActAux_insertBool_true h₂ (n := n) j' 0 (fun _ => rest 0)
          (fun i => b i.succ) (fun i => rest i.succ)]
        rw [compEnd_cast_right, compEnd_cast_right, castEnd_trans, castEnd_trans, ← compEnd_assoc, castEnd_trans]
        have hfc_L : a + (0 + falseCount (takeBool j' (fun i => b i.succ))) = a + falseCount (takeBool j'.succ b) := by
          have h1 := trueCount_add_falseCount (takeBool j' (fun i => b i.succ))
          have h2 := trueCount_add_falseCount (takeBool j'.succ b)
          have h3 := trueCount_takeBool j' (fun i => b i.succ)
          have h4 := trueCount_takeBool j'.succ b
          have h5 : prefixTrue j'.succ b = 1 + prefixTrue j' (fun i => b i.succ) := by
            rw [prefixTrue_succ]; simp [hb]
          simp only [Fin.val_succ] at h2
          omega
        have hL : splitActAux h₂ a p (takeBool j'.succ b) (fun i => rest ⟨i.1, by omega⟩) =
            castEnd hfc_L
              (compEnd (h₂.act a p)
                (splitActAux h₂ 0 (fun _ => rest 0) (takeBool j' (fun i => b i.succ))
                  (fun i => rest ⟨i.1 + 1, by omega⟩))) := by
          rw [splitActAux_succ_true h₂ a p (takeBool j'.succ b) _ htb0]
          rfl
        rw [hL, compEnd_cast_left, castEnd_trans]
        have hR := splitAct_congr h₂ (by simp [Fin.val_succ] : n - j'.1 = n + 1 - j'.succ.1)
          (dropBool j' (fun i => b i.succ)) (dropBool j'.succ b)
          (fun i => rest (⟨j'.1 + i.1, by omega⟩ : Fin (n + 1)).succ)
          (fun i => rest ⟨j'.succ.1 + i.1, by omega⟩)
          (fun i => by simp [dropBool]; congr 1; apply Fin.ext; simp; omega)
          (fun i => by congr 1; apply Fin.ext; simp; omega)
        rw [← hR, compEnd_cast_right, castEnd_trans]; rfl
      | false =>
        have h0 : insertBool j'.succ true b 0 = false := by rw [hins, Fin.cons_zero]; exact hb
        have htb0 : takeBool j'.succ b ⟨0, by simp⟩ = false := hb
        rw [splitActAux_succ_false h₂ a p _ rest h0]
        have htail : splitActAux h₂ (a + 1) (snocTuple p (rest 0)) (fun i => insertBool j'.succ true b i.succ) (fun i => rest i.succ) =
            castEnd (by simp [hins]) (splitActAux h₂ (a + 1) (snocTuple p (rest 0)) (insertBool j' true (fun i => b i.succ)) (fun i => rest i.succ)) :=
          (splitActAux_congr h₂ rfl (a + 1) (snocTuple p (rest 0)) _ _ _ _
            (fun i => by rw [hins, Fin.cons_succ]) (fun _ => rfl)).symm
        rw [htail, splitActAux_insertBool_true h₂ (n := n) j' (a + 1) (snocTuple p (rest 0))
          (fun i => b i.succ) (fun i => rest i.succ)]
        rw [castEnd_trans, castEnd_trans]
        have hfc_L : (a + 1) + falseCount (takeBool j' (fun i => b i.succ)) = a + falseCount (takeBool j'.succ b) := by
          have h1 := trueCount_add_falseCount (takeBool j' (fun i => b i.succ))
          have h2 := trueCount_add_falseCount (takeBool j'.succ b)
          have h3 := trueCount_takeBool j' (fun i => b i.succ)
          have h4 := trueCount_takeBool j'.succ b
          have h5 : prefixTrue j'.succ b = prefixTrue j' (fun i => b i.succ) := by
            rw [prefixTrue_succ]; simp [hb]
          simp only [Fin.val_succ] at h2
          omega
        have hL : splitActAux h₂ a p (takeBool j'.succ b) (fun i => rest ⟨i.1, by omega⟩) =
            castEnd hfc_L
              (splitActAux h₂ (a + 1) (snocTuple p (rest 0)) (takeBool j' (fun i => b i.succ))
                (fun i => rest ⟨i.1 + 1, by omega⟩)) := by
          rw [splitActAux_succ_false h₂ a p (takeBool j'.succ b) _ htb0]
          rfl
        rw [hL, compEnd_cast_left, castEnd_trans]
        have hR := splitAct_congr h₂ (by simp [Fin.val_succ] : n - j'.1 = n + 1 - j'.succ.1)
          (dropBool j' (fun i => b i.succ)) (dropBool j'.succ b)
          (fun i => rest (⟨j'.1 + i.1, by omega⟩ : Fin (n + 1)).succ)
          (fun i => rest ⟨j'.succ.1 + i.1, by omega⟩)
          (fun i => by simp [dropBool]; congr 1; apply Fin.ext; simp; omega)
          (fun i => by congr 1; apply Fin.ext; simp; omega)
        rw [← hR, compEnd_cast_right, castEnd_trans]; rfl

private theorem splitAct_insertBool_true {k G : Type} [CommRing k] [Group G]
    {C₂ : NonNegChainComplex k} (h₂ : HomotopyCoherentAction k G C₂)
    {n : Nat} (j : Fin (n + 1)) (b : Fin n → Bool) (g : Fin (n + 2) → G) :
    splitAct h₂ (insertBool j true b) g =
      castEnd (by
        rw [falseCount_insertBool_true]
        have h1 := trueCount_add_falseCount (takeBool j b)
        have h2 := trueCount_add_falseCount (dropBool j b)
        have h3 := trueCount_takeBool j b
        have h4 := trueCount_dropBool j b
        have h5 := prefixTrue_add_suffixTrue j b
        have h6 := trueCount_add_falseCount b
        omega)
        (compEnd (splitAct h₂ (takeBool j b) (leftTuple j g))
          (splitAct h₂ (dropBool j b) (rightTuple j g))) := by
  simp only [splitAct]
  rw [splitActAux_insertBool_true h₂ j 0 (fun _ => g 0) b (fun i => g i.succ),
    compEnd_cast_left, castEnd_trans, castEnd_trans]
  congr 1; congr 1
  simp only [splitAct]
  have hp0 : (fun _ : Fin 1 => g (⟨j.1 + (0 : Fin (n - j.1 + 1)).1, by omega⟩ : Fin (n + 1)).succ) =
      fun _ => rightTuple j g 0 := by
    funext _; simp [rightTuple]; rfl
  have hcon := splitActAux_congr h₂ rfl 0 (fun _ => rightTuple j g 0) (dropBool j b) (dropBool j b)
    (fun i => g (⟨j.1 + i.succ.1, by omega⟩ : Fin (n + 1)).succ) (fun i => rightTuple j g i.succ)
    (fun _ => rfl) (fun i => by simp [rightTuple]; congr 1; apply Fin.ext; simp; omega)
  rw [hp0, ← hcon, castEnd_trans]

-- Helper: mergeTuple on snocTuple
private theorem mergeTuple_snocTuple_lt {G : Type} [Group G] {a : Nat}
    (i : Fin (a + 1)) (p : Fin (a + 2) → G) (x : G) :
    mergeTuple i.castSucc (snocTuple p x) = snocTuple (mergeTuple i p) x := by
  funext j
  simp only [mergeTuple, snocTuple, Fin.val_castSucc]
  by_cases hlt : j.1 < i.1
  · have h1 : j.1 < a + 1 := by omega
    have h2 : j.1 < a + 2 := by omega
    simp [hlt, h1, h2]
  · by_cases heq : j.1 = i.1
    · have h1 : j.1 < a + 1 := by omega
      have h2 : i.1 < a + 2 := by omega
      have h3 : i.1 + 1 < a + 2 := by omega
      simp [heq, h2, h3]
    · by_cases hja : j.1 < a + 1
      · have h1 : j.1 + 1 < a + 2 := by omega
        simp [hlt, heq, hja, h1]
      · have h1 : ¬(j.1 + 1 < a + 2) := by omega
        simp [hlt, heq, hja, h1]

private theorem mergeTuple_snocTuple_last {G : Type} [Group G] {a : Nat}
    (p : Fin (a + 1) → G) (x : G) :
    mergeTuple ⟨a, by omega⟩ (snocTuple p x) =
      fun j => if j.1 = a then p ⟨a, by omega⟩ * x else p j := by
  funext j
  simp only [mergeTuple, snocTuple]
  by_cases hj : j.1 = a
  · have h1 : a < a + 1 := by omega
    simp [hj, h1]
  · have hlt : j.1 < a := by omega
    have h1 : j.1 < a + 1 := by omega
    simp [hj, hlt, h1]

private theorem leftTuple_snocTuple_lt {G : Type} {a : Nat}
    (i : Fin (a + 1)) (p : Fin (a + 2) → G) (x : G) :
    leftTuple i.castSucc (snocTuple p x) = leftTuple i p := by
  funext j; simp [leftTuple, snocTuple]; split_ifs with h
  · rfl
  · omega

private theorem rightTuple_snocTuple_lt {G : Type} {a : Nat}
    (i : Fin (a + 1)) (p : Fin (a + 2) → G) (x : G) :
    rightTuple i.castSucc (snocTuple p x) =
      castTuple (by simp; omega) (snocTuple (rightTuple i p) x) := by
  funext j
  simp only [rightTuple, snocTuple, castTuple, Fin.val_castSucc]
  split_ifs with h1 h2
  · rfl
  · omega
  · omega
  · rfl

private theorem leftTuple_snocTuple_last {G : Type} {a : Nat}
    (p : Fin (a + 1) → G) (x : G) :
    leftTuple ⟨a, by omega⟩ (snocTuple p x) = p := by
  funext j; simp [leftTuple, snocTuple, j.2]

private theorem rightTuple_snocTuple_last {G : Type} {a : Nat}
    (p : Fin (a + 1) → G) (x : G) :
    rightTuple ⟨a, by omega⟩ (snocTuple p x) = fun _ => x := by
  funext j; simp [rightTuple, snocTuple]

-- Differential of splitActAux!
-- Auxiliary term for merging/splitting at position j in (a, p, b, rest)
private def mergeRestAt {G : Type} [Group G] :
    ∀ {n : Nat}, Fin n → (a : Nat) → (Fin (a + 1) → G) → (Fin n → G) →
      (Fin (a + 1) → G) × (Fin (n - 1) → G)
  | _ + 1, ⟨0, _⟩, a, p, rest =>
    (fun l => if l.1 = a then p ⟨a, by omega⟩ * rest 0 else p l,
     fun i => rest ⟨i.1 + 1, by omega⟩)
  | _ + 1, ⟨j + 1, _⟩, a, p, rest =>
    (p, fun i =>
      if hlt : i.1 < j then rest ⟨i.1, by omega⟩
      else if heq : i.1 = j then rest ⟨j, by omega⟩ * rest ⟨j + 1, by omega⟩
      else rest ⟨i.1 + 1, by omega⟩)

private theorem mergeRestAt_zero {G : Type} [Group G] {n a : Nat}
    (p : Fin (a + 1) → G) (rest : Fin (n + 1) → G) :
    mergeRestAt (0 : Fin (n + 1)) a p rest =
      (fun l => if l.1 = a then p ⟨a, by omega⟩ * rest 0 else p l,
       fun i => rest ⟨i.1 + 1, by omega⟩) := rfl

private theorem mergeRestAt_succ {G : Type} [Group G] {n a : Nat}
    (j : Fin n) (p : Fin (a + 1) → G) (rest : Fin (n + 1) → G) :
    mergeRestAt j.succ a p rest =
      (p, fun i =>
        if hlt : i.1 < j.1 then rest ⟨i.1, by omega⟩
        else if heq : i.1 = j.1 then rest ⟨j.1, by omega⟩ * rest ⟨j.1 + 1, by omega⟩
        else rest ⟨i.1 + 1, by omega⟩) := rfl

private theorem mergeRestAt_snd_eq {G : Type} [Group G] {n a₁ a₂ : Nat}
    (j : Fin (n + 1)) (p₁ : Fin (a₁ + 1) → G) (p₂ : Fin (a₂ + 1) → G) (rest : Fin (n + 1) → G) :
    (mergeRestAt j a₁ p₁ rest).2 = (mergeRestAt j a₂ p₂ rest).2 := by
  refine Fin.cases ?_ (fun j' => ?_) j
  · rfl
  · rfl

private theorem mergeRestAt_succ_snoc {G : Type} [Group G] {n a : Nat}
    (j : Fin (n + 1)) (p : Fin (a + 1) → G) (rest : Fin (n + 2) → G) :
    let r1 := mergeRestAt j (a + 1) (snocTuple p (rest 0)) (fun i => rest i.succ)
    let r2 := mergeRestAt j.succ a p rest
    r1.1 = snocTuple r2.1 (r2.2 ⟨0, by omega⟩) ∧
    ∀ i : Fin n, r1.2 i = r2.2 ⟨i.1 + 1, by omega⟩ := by
  refine Fin.cases ?_ (fun j' => ?_) j
  · constructor
    · funext l
      rw [mergeRestAt_zero, mergeRestAt_succ]
      simp only [snocTuple, Fin.val_zero, Nat.not_lt_zero, ↓reduceDIte]
      by_cases h1 : l.1 < a + 1
      · have h2 : l.1 ≠ a + 1 := by omega
        simp only [h1, h2, ↓reduceIte, ↓reduceDIte]
      · have h2 : l.1 = a + 1 := by omega
        simp only [h2, ↓reduceIte, ↓reduceDIte, Nat.lt_irrefl]
        rfl
    · intro i
      rw [mergeRestAt_zero, mergeRestAt_succ]
      simp only [Fin.val_zero, Nat.not_lt_zero, ↓reduceDIte, show i.1 + 1 ≠ 0 by omega]
      rfl
  · constructor
    · funext l
      rw [mergeRestAt_succ, mergeRestAt_succ]
      simp only [snocTuple, Fin.val_succ, show 0 < j'.1 + 1 by omega, ↓reduceDIte]
      rfl
    · intro i
      rw [mergeRestAt_succ, mergeRestAt_succ]
      simp only [Fin.val_succ]
      by_cases hlt : i.1 < j'.1
      · have h1 : i.1 + 1 < j'.1 + 1 := by omega
        simp only [hlt, h1, ↓reduceDIte]; rfl
      · by_cases heq : i.1 = j'.1
        · simp only [heq, Nat.lt_irrefl, ↓reduceDIte]; rfl
        · have h1 : ¬(i.1 + 1 < j'.1 + 1) := by omega
          have h2 : i.1 + 1 ≠ j'.1 + 1 := by omega
          simp only [hlt, heq, h1, h2, ↓reduceDIte]; rfl

private def diffSplitAuxPrefix {k G : Type} [CommRing k] [Group G] {C₂ : NonNegChainComplex k}
    (h₂ : HomotopyCoherentAction k G C₂) {n m : Nat} (a : Nat)
    (p : Fin (a + 1) → G) (b : Fin n → Bool) (rest : Fin n → G)
    (hm : a + falseCount b = m + 1) : EndMap C₂ m :=
  match a with
  | 0 => zeroEnd C₂ m
  | a' + 1 =>
    sumFinEnd (a' + 1) (fun i =>
      zsmulEnd (signPow i.1)
        (subEnd
          (castEnd (by omega : a' + falseCount b = m)
            (splitActAux h₂ a' (mergeTuple i p) b rest))
          (castEnd (by omega : i.1 + ((a' - i.1) + falseCount b) = m)
            (compEnd (h₂.act i.1 (leftTuple i p))
              (splitActAux h₂ (a' - i.1) (rightTuple i p) b rest)))))

private def diffSplitAuxBody {k G : Type} [CommRing k] [Group G] {C₂ : NonNegChainComplex k}
    (h₂ : HomotopyCoherentAction k G C₂) :
    ∀ {n m : Nat} (a : Nat), (Fin (a + 1) → G) → (b : Fin n → Bool) → (Fin n → G) →
      (a + falseCount b = m + 1) → EndMap C₂ m
  | 0, _, _, _, _, _, _ => zeroEnd C₂ _
  | n + 1, m, a, p, b, rest, hm =>
    sumFinEnd (n + 1) (fun j =>
      if hj : b j = false then
        have hfc_rem : falseCount (removeBool j b) + 1 = falseCount b := by
          have := falseCount_insertBool_false j (removeBool j b)
          rw [insertBool_removeBool j false b hj] at this; omega
        have hfc_set : falseCount (setBool j true b) + 1 = falseCount b := by
          have h1 := falseCount_insertBool_false j (removeBool j b)
          have h2 := falseCount_insertBool_true j (removeBool j b)
          have heq := insertBool_removeBool j false b hj
          rw [← heq, setBool_insertBool]; omega
        zsmulEnd (signPow (a + prefixFalseAt j b))
          (subEnd
            (castEnd (by omega : a + falseCount (removeBool j b) = m)
              (splitActAux h₂ a (mergeRestAt j a p rest).1 (removeBool j b) (mergeRestAt j a p rest).2))
            (castEnd (by omega : a + falseCount (setBool j true b) = m)
              (splitActAux h₂ a p (setBool j true b) rest)))
      else zeroEnd C₂ m)


private theorem diffSplitAuxBody_zero {k G : Type} [CommRing k] [Group G] {C₂ : NonNegChainComplex k}
    (h₂ : HomotopyCoherentAction k G C₂) {m : Nat} (a : Nat)
    (p : Fin (a + 1) → G) (b : Fin 0 → Bool) (rest : Fin 0 → G) (hm : a + falseCount b = m + 1) :
    diffSplitAuxBody h₂ a p b rest hm = zeroEnd C₂ m := rfl

private theorem diffSplitAuxBody_succ {k G : Type} [CommRing k] [Group G] {C₂ : NonNegChainComplex k}
    (h₂ : HomotopyCoherentAction k G C₂) {n m : Nat} (a : Nat)
    (p : Fin (a + 1) → G) (b : Fin (n + 1) → Bool) (rest : Fin (n + 1) → G) (hm : a + falseCount b = m + 1) :
    diffSplitAuxBody h₂ a p b rest hm =
      sumFinEnd (n + 1) (fun j =>
        if hj : b j = false then
          have hfc_rem : falseCount (removeBool j b) + 1 = falseCount b := by
            have := falseCount_insertBool_false j (removeBool j b)
            rw [insertBool_removeBool j false b hj] at this; omega
          have hfc_set : falseCount (setBool j true b) + 1 = falseCount b := by
            have h1 := falseCount_insertBool_false j (removeBool j b)
            have h2 := falseCount_insertBool_true j (removeBool j b)
            have heq := insertBool_removeBool j false b hj
            rw [← heq, setBool_insertBool]; omega
          zsmulEnd (signPow (a + prefixFalseAt j b))
            (subEnd
              (castEnd (by omega : a + falseCount (removeBool j b) = m)
                (splitActAux h₂ a (mergeRestAt j a p rest).1 (removeBool j b) (mergeRestAt j a p rest).2))
              (castEnd (by omega : a + falseCount (setBool j true b) = m)
                (splitActAux h₂ a p (setBool j true b) rest)))
        else zeroEnd C₂ m) := rfl

private theorem diffEnd_splitActAux {k G : Type} [CommRing k] [Group G] {C₂ : NonNegChainComplex k}
    (h₂ : HomotopyCoherentAction k G C₂) :
    ∀ {n m : Nat} (a : Nat) (p : Fin (a + 1) → G) (b : Fin n → Bool) (rest : Fin n → G)
      (hm : a + falseCount b = m + 1),
      diffEnd (castEnd hm (splitActAux h₂ a p b rest)) =
        addEnd (diffSplitAuxPrefix h₂ a p b rest hm) (diffSplitAuxBody h₂ a p b rest hm)
  | 0, m, a, p, b, rest, hm => by
    have ha : a = m + 1 := by simp [falseCount] at hm; exact hm
    subst ha
    have hce : castEnd hm (h₂.act (m + 1) p) = h₂.act (m + 1) p := rfl
    rw [splitActAux_zero, hce, diffSplitAuxBody_zero, addEnd_zero_right]
    simp only [diffSplitAuxPrefix]
    rw [h₂.act_diff m p]
    apply sumFinEnd_congr; intro i
    rfl
  | n + 1, m, a, p, b, rest, hm => by
    by_cases hb : b 0 = true
    · have hfc : falseCount b = falseCount (fun i => b i.succ) := by simp [falseCount, hb]
      simp only [splitActAux, hb, ↓reduceDIte, castEnd_trans]
      -- Split on a = 0 vs a = a' + 1, and falseCount b' = 0 vs falseCount b' = m' + 1
      cases a with
      | zero =>
        have hfc_pos : 0 + falseCount (fun i => b i.succ) = m + 1 := by omega
        have hrew : castEnd (by omega : 0 + (0 + falseCount (fun i => b i.succ)) = m + 1)
            (compEnd (h₂.act 0 p) (splitActAux h₂ 0 (fun _ => rest 0) (fun i => b i.succ) (fun i => rest i.succ))) =
            castEnd (Nat.zero_add (m + 1))
              (compEnd (h₂.act 0 p) (castEnd hfc_pos (splitActAux h₂ 0 (fun _ => rest 0) (fun i => b i.succ) (fun i => rest i.succ)))) := by
          rw [compEnd_cast_right, castEnd_trans]
        rw [hrew, diffEnd_compEnd_zero_left (h₂.act 0 p) (h₂.act_zero_chainMap p)]
        rw [diffEnd_splitActAux h₂ (n := n) 0 (fun _ => rest 0) (fun i => b i.succ) (fun i => rest i.succ) hfc_pos]
        simp only [diffSplitAuxPrefix, addEnd_zero_left]
        -- Now match with diffSplitAuxBody
        rw [diffSplitAuxBody_succ h₂ 0 p b rest hm]
        simp only [sumFinEnd, hb, Bool.true_eq_false, ↓reduceDIte, addEnd_zero_left]
        cases n with
        | zero => simp [diffSplitAuxBody_zero, sumFinEnd, compEnd_zero_right, castEnd_zero]
        | succ n' =>
          rw [diffSplitAuxBody_succ]
          simp only [compEnd_sumFin_right, castEnd_sumFinEnd]
          apply sumFinEnd_congr; intro j
          by_cases hj : b j.succ = false
          · simp only [hj, ↓reduceDIte, compEnd_zsmul_right, castEnd_zsmulEnd, compEnd_sub_right, castEnd_subEnd,
              prefixFalseAt_succ, hb, ↓reduceIte, Nat.zero_add]
            congr 1; congr 1
            · have hrem0 : removeBool j.succ b 0 = true := by rw [removeBool_succ, Fin.cons_zero]; exact hb
              rw [splitActAux_succ_true h₂ 0 _ _ _ hrem0, compEnd_cast_right, castEnd_trans]
              have hcon := splitActAux_congr h₂ rfl 0 (mergeRestAt j 0 (fun _ => rest 0) (fun i => rest i.succ)).1
                (removeBool j (fun i => b i.succ)) (fun i => removeBool j.succ b i.succ)
                (mergeRestAt j 0 (fun _ => rest 0) (fun i => rest i.succ)).2 (fun i => (mergeRestAt j.succ 0 p rest).2 i.succ)
                (fun l => by rw [removeBool_succ, Fin.cons_succ])
                (fun l => by
                  have hmr := (mergeRestAt_succ_snoc j p rest).2 l
                  rw [mergeRestAt_snd_eq j (fun _ => rest 0) (snocTuple p (rest 0)) (fun i => rest i.succ)]
                  exact hmr)
              have hp0 : (mergeRestAt j.succ 0 p rest).1 = p := by rw [mergeRestAt_succ]
              have hr0 : (fun _ : Fin 1 => (mergeRestAt j.succ 0 p rest).2 (0 : Fin (n' + 1))) = (mergeRestAt j 0 (fun _ => rest 0) (fun i => rest i.succ)).1 := by
                funext l; cases j using Fin.cases with
                | zero => rw [mergeRestAt_zero, mergeRestAt_succ]; simp
                | succ j' => rw [mergeRestAt_succ, mergeRestAt_succ]; simp
              rw [hp0, hr0, ← hcon, compEnd_cast_right, castEnd_trans]; rfl
            · have hset0 : setBool j.succ true b 0 = true := by simp [setBool, (Fin.succ_ne_zero j).symm, hb]
              rw [splitActAux_succ_true h₂ 0 _ _ _ hset0, compEnd_cast_right, castEnd_trans]
              have hcon := splitActAux_congr h₂ rfl 0 (fun _ => rest 0)
                (setBool j true (fun i => b i.succ)) (fun i => setBool j.succ true b i.succ)
                (fun i => rest i.succ) (fun i => rest i.succ)
                (fun l => by simp [setBool]) (fun _ => rfl)
              rw [← hcon, compEnd_cast_right, castEnd_trans, castEnd_trans]
          · simp [hj, compEnd_zero_right, castEnd_zero]
      | succ a' =>
        by_cases hfc0 : falseCount (fun i => b i.succ) = 0
        · have ha' : a' = m := by omega
          subst a'
          have hrew : castEnd (by omega : (m + 1) + (0 + falseCount (fun i => b i.succ)) = m + 1)
              (compEnd (h₂.act (m + 1) p) (splitActAux h₂ 0 (fun _ => rest 0) (fun i => b i.succ) (fun i => rest i.succ))) =
              castEnd (Nat.add_zero (m + 1))
                (compEnd (h₂.act (m + 1) p)
                  (castEnd (by omega : 0 + falseCount (fun i => b i.succ) = 0)
                    (splitActAux h₂ 0 (fun _ => rest 0) (fun i => b i.succ) (fun i => rest i.succ)))) := by
            rw [compEnd_cast_right, castEnd_trans]
          rw [hrew, diffEnd_compEnd_zero_right (h₂.act (m + 1) p) _ (splitActAux_isChainMap h₂ _ _ _ _)]
          rw [h₂.act_diff m p, compEnd_sumFin_left, castEnd_sumFinEnd]
          have hbody0 : diffSplitAuxBody h₂ (m + 1) p b rest hm = zeroEnd C₂ m := by
            simp only [diffSplitAuxBody]
            have hall : ∀ j : Fin (n + 1), b j = true := by
              have aux : ∀ {t : Nat} (u : Fin t → Bool), falseCount u = 0 → ∀ i, u i = true := by
                intro t u hu
                induction t with
                | zero => intro i; exact Fin.elim0 i
                | succ t ih =>
                  intro i
                  have hu0 : u 0 = true := by cases h : u 0 <;> simp [falseCount, h] at hu ⊢
                  refine Fin.cases hu0 (fun l => ih (fun z => u z.succ) (by simp [falseCount, hu0] at hu; exact hu) l) i
              intro j; refine Fin.cases hb (fun l => aux (fun z => b z.succ) hfc0 l) j
            have h0 : ∀ (F : (j : Fin (n + 1)) → b j = false → EndMap C₂ m) (j : Fin (n + 1)),
                (if hj : b j = false then F j hj else zeroEnd C₂ m) = zeroEnd C₂ m := by
              intro F j; rw [dif_neg (by rw [hall j]; decide)]
            rw [sumFinEnd_congr (h0 _), sumFinEnd_zero]
          rw [hbody0, addEnd_zero_right]
          simp only [diffSplitAuxPrefix]
          apply sumFinEnd_congr; intro i
          simp only [compEnd_zsmul_left, castEnd_zsmulEnd, compEnd_sub_left, castEnd_subEnd]
          congr 1; congr 1
          · rw [compEnd_cast_right, splitActAux_succ_true h₂ _ _ b rest hb, castEnd_trans, castEnd_trans]
          · rw [compEnd_cast_right, compEnd_cast_left, castEnd_trans, castEnd_trans, splitActAux_succ_true h₂ _ _ b rest hb, compEnd_cast_right, castEnd_trans]
            rw [← compEnd_assoc (h₂.act i.1 (leftTuple i p)) (h₂.act (m - i.1) (rightTuple i p)) (splitActAux h₂ 0 (fun _ => rest 0) (fun i => b i.succ) (fun i => rest i.succ)), castEnd_trans]
        · obtain ⟨m₂, hm₂⟩ : ∃ m₂, 0 + falseCount (fun i => b i.succ) = m₂ + 1 := ⟨falseCount (fun i => b i.succ) - 1, by omega⟩
          have hrew : castEnd (by omega : (a' + 1) + (0 + falseCount (fun i => b i.succ)) = m + 1)
              (compEnd (h₂.act (a' + 1) p) (splitActAux h₂ 0 (fun _ => rest 0) (fun i => b i.succ) (fun i => rest i.succ))) =
              castEnd (by omega : (a' + m₂ + 1) + 1 = m + 1)
                (castEnd (by omega : (a' + 1) + (m₂ + 1) = (a' + m₂ + 1) + 1)
                  (compEnd (h₂.act (a' + 1) p)
                    (castEnd hm₂ (splitActAux h₂ 0 (fun _ => rest 0) (fun i => b i.succ) (fun i => rest i.succ))))) := by
            rw [compEnd_cast_right, castEnd_trans, castEnd_trans]
          rw [hrew, diffEnd_castEnd, diffEnd_compEnd_succ, castEnd_addEnd, castEnd_zsmulEnd]
          congr 1
          · rw [h₂.act_diff a' p, compEnd_sumFin_left, castEnd_sumFinEnd, castEnd_sumFinEnd]
            simp only [diffSplitAuxPrefix]
            apply sumFinEnd_congr; intro i
            simp only [compEnd_zsmul_left, castEnd_zsmulEnd, compEnd_sub_left, castEnd_subEnd]
            congr 1; congr 1
            · rw [compEnd_cast_right, splitActAux_succ_true h₂ _ _ b rest hb, castEnd_trans, castEnd_trans, castEnd_trans]
            · rw [compEnd_cast_right, compEnd_cast_left, castEnd_trans, castEnd_trans, castEnd_trans, splitActAux_succ_true h₂ _ _ b rest hb, compEnd_cast_right, castEnd_trans]
              rw [← compEnd_assoc (h₂.act i.1 (leftTuple i p)) (h₂.act (a' - i.1) (rightTuple i p)) (splitActAux h₂ 0 (fun _ => rest 0) (fun i => b i.succ) (fun i => rest i.succ)), castEnd_trans]
          · rw [diffEnd_splitActAux h₂ (n := n) 0 (fun _ => rest 0) (fun i => b i.succ) (fun i => rest i.succ) hm₂]
            simp only [diffSplitAuxPrefix, addEnd_zero_left]
            rw [diffSplitAuxBody_succ h₂ (a' + 1) p b rest hm]
            simp only [sumFinEnd, hb, Bool.true_eq_false, ↓reduceDIte, addEnd_zero_left]
            cases n with
            | zero => simp [falseCount] at hm₂
            | succ n' =>
              rw [diffSplitAuxBody_succ]
              simp only [compEnd_sumFin_right, castEnd_sumFinEnd, zsmulEnd_sumFinEnd]
              apply sumFinEnd_congr; intro j
              by_cases hj : b j.succ = false
              · simp only [hj, ↓reduceDIte, compEnd_zsmul_right, castEnd_zsmulEnd, zsmulEnd_zsmulEnd,
                  compEnd_sub_right, castEnd_subEnd, prefixFalseAt_succ, hb, ↓reduceIte, Nat.zero_add]
                rw [← signPow_add]
                congr 1; congr 1
                · have hrem0 : removeBool j.succ b 0 = true := by rw [removeBool_succ, Fin.cons_zero]; exact hb
                  rw [splitActAux_succ_true h₂ (a' + 1) _ _ _ hrem0, compEnd_cast_right, castEnd_trans]
                  have hcon := splitActAux_congr h₂ rfl 0 (mergeRestAt j 0 (fun _ => rest 0) (fun i => rest i.succ)).1
                    (removeBool j (fun i => b i.succ)) (fun i => removeBool j.succ b i.succ)
                    (mergeRestAt j 0 (fun _ => rest 0) (fun i => rest i.succ)).2 (fun i => (mergeRestAt j.succ (a' + 1) p rest).2 i.succ)
                    (fun l => by rw [removeBool_succ, Fin.cons_succ])
                    (fun l => by
                      have hmr := (mergeRestAt_succ_snoc j p rest).2 l
                      rw [mergeRestAt_snd_eq j (fun _ => rest 0) (snocTuple p (rest 0)) (fun i => rest i.succ)]
                      exact hmr)
                  have hp0 : (mergeRestAt j.succ (a' + 1) p rest).1 = p := by rw [mergeRestAt_succ]
                  have hr0 : (fun _ : Fin 1 => (mergeRestAt j.succ (a' + 1) p rest).2 (0 : Fin (n' + 1))) = (mergeRestAt j 0 (fun _ => rest 0) (fun i => rest i.succ)).1 := by
                    funext l; cases j using Fin.cases with
                    | zero => rw [mergeRestAt_zero, mergeRestAt_succ]; simp
                    | succ j' => rw [mergeRestAt_succ, mergeRestAt_succ]; simp
                  rw [hp0, hr0, ← hcon, compEnd_cast_right, castEnd_trans, castEnd_trans]; rfl
                · have hset0 : setBool j.succ true b 0 = true := by simp [setBool, (Fin.succ_ne_zero j).symm, hb]
                  rw [splitActAux_succ_true h₂ (a' + 1) _ _ _ hset0, compEnd_cast_right, castEnd_trans]
                  have hcon := splitActAux_congr h₂ rfl 0 (fun _ => rest 0)
                    (setBool j true (fun i => b i.succ)) (fun i => setBool j.succ true b i.succ)
                    (fun i => rest i.succ) (fun i => rest i.succ)
                    (fun l => by simp [setBool]) (fun _ => rfl)
                  rw [← hcon, compEnd_cast_right, castEnd_trans, castEnd_trans, castEnd_trans]
              · simp [hj, compEnd_zero_right, castEnd_zero, zsmulEnd_zero]
    · -- Case b 0 = false
      have hb' : b 0 = false := Bool.eq_false_iff.mpr hb
      have hfc : falseCount b = 1 + falseCount (fun i => b i.succ) := by simp [falseCount, hb']
      simp only [splitActAux]; rw [dif_neg hb, castEnd_trans]
      rw [diffEnd_splitActAux h₂ (n := n) (a + 1) (snocTuple p (rest 0)) (fun i => b i.succ) (fun i => rest i.succ) (by omega)]
      -- Split diffSplitAuxPrefix (a + 1) into diffSplitAuxPrefix a + last term (j = 0 of body)
      have hsplit_pref : diffSplitAuxPrefix h₂ (a + 1) (snocTuple p (rest 0)) (fun i => b i.succ) (fun i => rest i.succ) (by omega) =
          addEnd (diffSplitAuxPrefix h₂ a p b rest hm)
            (zsmulEnd (signPow a)
              (subEnd
                (castEnd (by omega : a + falseCount (fun i => b i.succ) = m)
                  (splitActAux h₂ a (mergeTuple ⟨a, by omega⟩ (snocTuple p (rest 0))) (fun i => b i.succ) (fun i => rest i.succ)))
                (castEnd (by omega : a + (0 + falseCount (fun i => b i.succ)) = m)
                  (compEnd (h₂.act a p)
                    (splitActAux h₂ 0 (fun _ => rest 0) (fun i => b i.succ) (fun i => rest i.succ)))))) := by
        cases a with
        | zero =>
          simp only [diffSplitAuxPrefix, sumFinEnd, addEnd_zero_right, addEnd_zero_left]
          congr 1; congr 1
          have h0 : (0 : Fin 1) = ⟨0, by omega⟩ := rfl
          rw [h0, leftTuple_snocTuple_last, rightTuple_snocTuple_last]; rfl
        | succ a' =>
          simp only [diffSplitAuxPrefix]
          rw [sumFinEnd_append (a' + 1) 1]
          congr 1
          · apply sumFinEnd_congr; intro i
            congr 1; congr 1
            · rw [splitActAux_succ_false h₂ a' (mergeTuple i p) b rest hb', castEnd_trans]
              have hcs : (⟨i.1, by omega⟩ : Fin (a' + 2)) = i.castSucc := rfl
              rw [hcs, mergeTuple_snocTuple_lt]
            · rw [splitActAux_succ_false h₂ (a' - i.1) (rightTuple i p) b rest hb', compEnd_cast_right, castEnd_trans]
              have hcs : (⟨i.1, by omega⟩ : Fin (a' + 2)) = i.castSucc := rfl
              rw [hcs, leftTuple_snocTuple_lt, rightTuple_snocTuple_lt]
              have hrc : ∀ (c₁ c₂ : Nat) (hc : c₁ = c₂) (q : Fin (c₁ + 1) → G),
                  castEnd (by omega : c₂ + falseCount (fun i => b i.succ) = c₁ + falseCount (fun i => b i.succ))
                    (splitActAux h₂ c₂ (castTuple (by omega) q) (fun i => b i.succ) (fun i => rest i.succ)) =
                  splitActAux h₂ c₁ q (fun i => b i.succ) (fun i => rest i.succ) := by
                intro c₁ c₂ hc q; subst hc; rfl
              rw [← hrc (a' - i.1 + 1) (a' + 1 - i.1) (by omega) (snocTuple (rightTuple i p) (rest 0)),
                compEnd_cast_right, castEnd_trans]; rfl
          · simp only [sumFinEnd, addEnd_zero_right, Fin.val_zero, Nat.add_zero]
            congr 1; congr 1
            rw [leftTuple_snocTuple_last, rightTuple_snocTuple_last]
            have h0 : a' + 1 - (a' + 1) = 0 := Nat.sub_self _
            have hrc : ∀ (c : Nat) (hc : c = 0) (q : Fin (c + 1) → G),
                splitActAux h₂ c q (fun i => b i.succ) (fun i => rest i.succ) =
                castEnd (by omega : 0 + falseCount (fun i => b i.succ) = c + falseCount (fun i => b i.succ))
                  (splitActAux h₂ 0 (castTuple (by omega) q) (fun i => b i.succ) (fun i => rest i.succ)) := by
              intro c hc q; subst hc; rfl
            rw [hrc (a' + 1 - (a' + 1)) h0 (fun _ => rest 0), compEnd_cast_right, castEnd_trans]
            rfl
      rw [hsplit_pref, addEnd_assoc]
      congr 1
      -- Now match (last term + body of tail) with (diffSplitAuxBody of full)
      rw [diffSplitAuxBody_succ h₂ a p b rest hm]
      simp only [sumFinEnd, hb', ↓reduceDIte]
      congr 1
      · simp only [prefixFalseAt_zero, Nat.add_zero]
        congr 1; congr 1
        have hcon := splitActAux_congr h₂ rfl a (mergeTuple ⟨a, by omega⟩ (snocTuple p (rest 0)))
          (fun i => b i.succ) (removeBool (0 : Fin (n + 1)) b)
          (fun i => rest i.succ) (mergeRestAt (0 : Fin (n + 1)) a p rest).2
          (fun l => by rw [removeBool_zero])
          (fun l => by rw [mergeRestAt_zero]; rfl)
        have hp_eq : mergeTuple ⟨a, by omega⟩ (snocTuple p (rest 0)) = (mergeRestAt (0 : Fin (n + 1)) a p rest).1 := by
          rw [mergeTuple_snocTuple_last, mergeRestAt_zero]
        rw [← hp_eq, ← hcon, castEnd_trans]
      · cases n with
        | zero => simp [diffSplitAuxBody_zero, sumFinEnd]
        | succ n' =>
          rw [diffSplitAuxBody_succ]
          apply sumFinEnd_congr; intro j
          by_cases hj : b j.succ = false
          · simp only [hj, ↓reduceDIte, prefixFalseAt_succ, hb', Bool.false_eq_true, ↓reduceIte]
            have hsg : a + 1 + prefixFalseAt j (fun i => b i.succ) = a + (1 + prefixFalseAt j (fun i => b i.succ)) := by omega
            rw [hsg]; congr 1; congr 1
            · have hrem0 : removeBool j.succ b 0 = false := by rw [removeBool_succ, Fin.cons_zero]; exact hb'
              rw [splitActAux_succ_false h₂ a _ _ _ hrem0, castEnd_trans]
              have hmr := mergeRestAt_succ_snoc j p rest
              rcases hmr with ⟨h1, h2⟩
              rw [h1]
              have hcon := splitActAux_congr h₂ rfl (a + 1)
                (snocTuple (mergeRestAt j.succ a p rest).1 ((mergeRestAt j.succ a p rest).2 (0 : Fin (n' + 1))))
                (removeBool j (fun i => b i.succ)) (fun i => removeBool j.succ b i.succ)
                (mergeRestAt j (a + 1) (snocTuple p (rest 0)) (fun i => rest i.succ)).2
                (fun i => (mergeRestAt j.succ a p rest).2 i.succ)
                (fun l => by rw [removeBool_succ, Fin.cons_succ])
                (fun l => h2 l)
              rw [← hcon, castEnd_trans]; rfl
            · have hset0 : setBool j.succ true b 0 = false := by
                simp [setBool, (Fin.succ_ne_zero j).symm, hb']
              rw [splitActAux_succ_false h₂ a p _ rest hset0, castEnd_trans]
              have hcon := splitActAux_congr h₂ rfl (a + 1) (snocTuple p (rest 0))
                (setBool j true (fun i => b i.succ)) (fun i => setBool j.succ true b i.succ)
                (fun i => rest i.succ) (fun i => rest i.succ)
                (fun l => by simp [setBool]) (fun _ => rfl)
              rw [← hcon, castEnd_trans]
          · simp [hj]

private theorem diffEnd_splitAct {k G : Type} [CommRing k] [Group G] {C₂ : NonNegChainComplex k}
    (h₂ : HomotopyCoherentAction k G C₂) {n m : Nat} (b : Fin (n + 1) → Bool) (g : Fin (n + 2) → G)
    (hm : falseCount b = m + 1) :
    diffEnd (castEnd hm (splitAct h₂ b g)) =
      sumFinEnd (n + 1) (fun j =>
        if hj : b j = false then
          have hfc_rem : falseCount (removeBool j b) = m := by
            have h1 := falseCount_insertBool_false j (removeBool j b)
            rw [insertBool_removeBool j false b hj] at h1; omega
          have hfc_set : falseCount (setBool j true b) = m := by
            have h1 := falseCount_insertBool_false j (removeBool j b)
            have h2 := falseCount_insertBool_true j (removeBool j b)
            have heq := insertBool_removeBool j false b hj
            rw [← heq, setBool_insertBool]; omega
          zsmulEnd (signPow (prefixFalseAt j b))
            (subEnd
              (castEnd hfc_rem (splitAct h₂ (removeBool j b) (mergeTuple j g)))
              (castEnd hfc_set (splitAct h₂ (setBool j true b) g)))
        else zeroEnd C₂ m) := by
  simp only [splitAct, castEnd_trans]
  rw [diffEnd_splitActAux h₂ 0 (fun _ => g 0) b (fun i => g i.succ) (by omega)]
  rw [diffSplitAuxBody_succ]
  simp only [diffSplitAuxPrefix, addEnd_zero_left]
  apply sumFinEnd_congr; intro j
  by_cases hj : b j = false
  · simp only [hj, ↓reduceDIte, Nat.zero_add]
    congr 1; congr 1
    have hpair :
        (mergeRestAt j 0 (fun _ => g 0) (fun i => g i.succ)).1 = (fun _ => mergeTuple j g 0) ∧
        (mergeRestAt j 0 (fun _ => g 0) (fun i => g i.succ)).2 = (fun i => mergeTuple j g i.succ) := by
      refine Fin.cases ?_ (fun j' => ?_) j
      · constructor
        · funext l; rw [mergeRestAt_zero]; simp [mergeTuple]
        · funext i; rw [mergeRestAt_zero]; simp [mergeTuple]
      · constructor
        · funext l; rw [mergeRestAt_succ]; simp [mergeTuple]
        · funext i
          rw [mergeRestAt_succ]
          simp only [mergeTuple, Fin.val_succ]
          by_cases hlt : i.1 < j'.1
          · have h1 : i.1 + 1 < j'.1 + 1 := by omega
            simp [hlt, h1]
          · by_cases heq : i.1 = j'.1
            · simp [heq]
            · have h1 : ¬(i.1 + 1 < j'.1 + 1) := by omega
              simp [hlt, heq, h1]
    rw [hpair.1, hpair.2]; rfl
  · simp [hj]

-- Normalization of splitActAux / splitAct
private theorem splitActAux_eq_zero_of_prefix_one {k G : Type} [CommRing k] [Group G]
    {C₂ : NonNegChainComplex k} (h₂ : HomotopyCoherentAction k G C₂) (hn₂ : IsNormalizedHCA h₂) :
    ∀ {n : Nat} (a : Nat) (p : Fin (a + 2) → G) (b : Fin n → Bool) (rest : Fin n → G),
      (∃ i, p i = 1) →
      splitActAux h₂ (a + 1) p b rest = zeroEnd C₂ ((a + 1) + falseCount b)
  | 0, a, p, _, _, hex => by
    rw [splitActAux_zero, hn₂.2 a p hex]; rfl
  | n + 1, a, p, b, rest, hex => by
    simp only [splitActAux]
    split_ifs with hb
    · rw [hn₂.2 a p hex, compEnd_zero_left, castEnd_zero]
    · rw [splitActAux_eq_zero_of_prefix_one h₂ hn₂ (a + 1) (snocTuple p (rest 0))
        (fun i => b i.succ) (fun i => rest i.succ)
        (let ⟨i, hi⟩ := hex; ⟨⟨i.1, by omega⟩, by simp [snocTuple, i.2, hi]⟩), castEnd_zero]

private theorem splitActAux_eq_zero_of_adj_false {k G : Type} [CommRing k] [Group G]
    {C₂ : NonNegChainComplex k} (h₂ : HomotopyCoherentAction k G C₂) (hn₂ : IsNormalizedHCA h₂) :
    ∀ {n : Nat} (a : Nat) (p : Fin (a + 1) → G) (b : Fin n → Bool) (rest : Fin n → G),
      ((∃ i : Fin n, rest i = 1 ∧ (b i = false ∨ (∃ h : i.1 + 1 < n, b ⟨i.1 + 1, h⟩ = false))) ∨
       (∃ h : 0 < n, p ⟨a, by omega⟩ = 1 ∧ b ⟨0, h⟩ = false)) →
      splitActAux h₂ a p b rest = zeroEnd C₂ (a + falseCount b)
  | 0, _, _, _, _, hcond => by
    rcases hcond with ⟨i, _⟩ | ⟨h, _⟩
    · exact Fin.elim0 i
    · omega
  | n + 1, a, p, b, rest, hcond => by
    simp only [splitActAux]
    split_ifs with hb
    · -- b 0 = true, so second disjunct is impossible and i = 0 with b 0 = false is impossible
      have hcond' : (∃ i : Fin n, rest i.succ = 1 ∧
            (b i.succ = false ∨ (∃ h : i.1 + 1 < n, b (⟨i.1 + 1, h⟩ : Fin n).succ = false))) ∨
          (∃ h : 0 < n, rest 0 = 1 ∧ b (⟨0, h⟩ : Fin n).succ = false) := by
        rcases hcond with ⟨i, hi1, hbi⟩ | ⟨_, _, hb0⟩
        · refine Fin.cases ?_ (fun i' => ?_) i hi1 hbi
          · intro hr0 hbi0
            rcases hbi0 with hb0 | ⟨h, hb1⟩
            · rw [hb] at hb0; exact Bool.noConfusion hb0
            · right; refine ⟨by omega, hr0, ?_⟩; convert hb1 using 2; exact Fin.ext (by simp)
          · intro hri' hbi'
            left; refine ⟨i', hri', ?_⟩
            rcases hbi' with h1 | ⟨h, h2⟩
            · exact Or.inl h1
            · right; refine ⟨by simp only [Fin.val_succ] at h; omega, ?_⟩; convert h2 using 2; exact Fin.ext (by simp)
        · have hb0' : b 0 = false := by simpa using hb0
          rw [hb] at hb0'; exact Bool.noConfusion hb0'
      rw [splitActAux_eq_zero_of_adj_false h₂ hn₂ 0 (fun _ => rest 0) (fun i => b i.succ) (fun i => rest i.succ) hcond',
        compEnd_zero_right, castEnd_zero]
    · -- b 0 = false: rest 0 enters snocTuple p (rest 0) with a + 1 ≥ 1!
      rcases hcond with ⟨i, hi1, hbi⟩ | ⟨_, hp1, _⟩
      · refine Fin.cases ?_ (fun i' => ?_) i hi1 hbi
        · intro hr0 _
          have hex : ∃ l : Fin (a + 2), snocTuple p (rest 0) l = 1 :=
            ⟨⟨a + 1, by omega⟩, by simp [snocTuple, hr0]⟩
          rw [splitActAux_eq_zero_of_prefix_one h₂ hn₂ a _ _ _ hex, castEnd_zero]
        · intro hri' hbi'
          have hcond' : (∃ l : Fin n, rest l.succ = 1 ∧
                (b l.succ = false ∨ (∃ h : l.1 + 1 < n, b (⟨l.1 + 1, h⟩ : Fin n).succ = false))) ∨
              (∃ h : 0 < n, snocTuple p (rest 0) ⟨a + 1, by omega⟩ = 1 ∧ b (⟨0, h⟩ : Fin n).succ = false) := by
            left; refine ⟨i', hri', ?_⟩
            rcases hbi' with h1 | ⟨h, h2⟩
            · exact Or.inl h1
            · right; refine ⟨by simp only [Fin.val_succ] at h; omega, ?_⟩; convert h2 using 2; exact Fin.ext (by simp)
          rw [splitActAux_eq_zero_of_adj_false h₂ hn₂ (a + 1) (snocTuple p (rest 0))
            (fun i => b i.succ) (fun i => rest i.succ) hcond', castEnd_zero]
      · have hex : ∃ l : Fin (a + 2), snocTuple p (rest 0) l = 1 :=
          ⟨⟨a, by omega⟩, by simp [snocTuple, hp1]⟩
        rw [splitActAux_eq_zero_of_prefix_one h₂ hn₂ a _ _ _ hex, castEnd_zero]

private theorem splitAct_eq_zero_of_adj_false {k G : Type} [CommRing k] [Group G]
    {C₂ : NonNegChainComplex k} (h₂ : HomotopyCoherentAction k G C₂) (hn₂ : IsNormalizedHCA h₂)
    {n : Nat} (b : Fin n → Bool) (g : Fin (n + 1) → G) (j : Fin (n + 1))
    (hj : g j = 1)
    (hadj : (∃ h : 0 < j.1, b ⟨j.1 - 1, by omega⟩ = false) ∨ (∃ h : j.1 < n, b ⟨j.1, h⟩ = false)) :
    splitAct h₂ b g = zeroEnd C₂ (falseCount b) := by
  simp only [splitAct]
  have hcond : (∃ i : Fin n, g i.succ = 1 ∧ (b i = false ∨ (∃ h : i.1 + 1 < n, b ⟨i.1 + 1, h⟩ = false))) ∨
      (∃ h : 0 < n, g 0 = 1 ∧ b ⟨0, h⟩ = false) := by
    cases hjv : j.1 with
    | zero =>
      have hj0 : j = 0 := Fin.ext hjv; subst hj0
      rcases hadj with ⟨h, _⟩ | ⟨h, hb0⟩
      · omega
      · right; exact ⟨h, hj, hb0⟩
    | succ j' =>
      left; refine ⟨⟨j', by omega⟩, by convert hj using 2; exact Fin.ext (by simp [hjv]), ?_⟩
      rcases hadj with ⟨_, hbf⟩ | ⟨h, hbf⟩
      · left; convert hbf using 2; apply Fin.ext; simp [hjv]
      · right; refine ⟨by show j' + 1 < n; omega, ?_⟩; convert hbf using 2; apply Fin.ext; simp [hjv]
  rw [splitActAux_eq_zero_of_adj_false h₂ hn₂ 0 (fun _ => g 0) b (fun i => g i.succ) hcond, castEnd_zero]

-- ============================================================
-- Part 4: Tensor Product Homotopy Coherent Action (Serre Diagonal)
-- ============================================================

private def tensorTerm {k G : Type} [CommRing k] [Group G] {C₁ C₂ : NonNegChainComplex k}
    (h₁ : HomotopyCoherentAction k G C₁) (h₂ : HomotopyCoherentAction k G C₂)
    {n : Nat} (b : Fin n → Bool) (g : Fin (n + 1) → G) :
    EndMap (tensorComplex C₁ C₂) n :=
  zsmulEnd (signPow (invCount b))
    (castEnd (trueCount_add_falseCount b)
      (tensorEndMap (h₁.act (trueCount b) (mergeByMask b g)) (splitAct h₂ b g)))

private def tensorAct {k G : Type} [CommRing k] [Group G] {C₁ C₂ : NonNegChainComplex k}
    (h₁ : HomotopyCoherentAction k G C₁) (h₂ : HomotopyCoherentAction k G C₂)
    (n : Nat) (g : Fin (n + 1) → G) : EndMap (tensorComplex C₁ C₂) n :=
  sumBoolVec n (fun b => tensorTerm h₁ h₂ b g)

private theorem hca_act_congr {k G : Type} [CommRing k] [Group G] {C : NonNegChainComplex k}
    (h : HomotopyCoherentAction k G C) {r₁ r₂ : Nat} (hr : r₁ = r₂)
    (g₁ : Fin (r₁ + 1) → G) (g₂ : Fin (r₂ + 1) → G)
    (hg : ∀ i : Fin (r₁ + 1), g₁ i = g₂ ⟨i.1, by omega⟩) :
    castEnd hr (h.act r₁ g₁) = h.act r₂ g₂ := by
  subst hr
  have : g₁ = g₂ := funext hg
  subst this
  rfl

private theorem tensorAct_zero {k G : Type} [CommRing k] [Group G] {C₁ C₂ : NonNegChainComplex k}
    (h₁ : HomotopyCoherentAction k G C₁) (h₂ : HomotopyCoherentAction k G C₂)
    (g : Fin 1 → G) :
    tensorAct h₁ h₂ 0 g = tensorEndMap (h₁.act 0 g) (h₂.act 0 g) := by
  simp only [tensorAct, sumBoolVec, tensorTerm, invCount, signPow_zero, zsmulEnd_one,
    trueCount, mergeByMask, splitAct, splitActAux_zero]
  have h1 : (fun _ : Fin 1 => g 0) = g := by funext i; congr 1; exact Fin.ext (by omega)
  rw [h1]; rfl

private theorem tensorAct_one {k G : Type} [CommRing k] [Group G] {C₁ C₂ : NonNegChainComplex k}
    (h₁ : HomotopyCoherentAction k G C₁) (h₂ : HomotopyCoherentAction k G C₂)
    (g : Fin 2 → G) :
    tensorAct h₁ h₂ 1 g =
      addEnd
        (castEnd (by omega : 1 + (0 + 0) = 1)
          (tensorEndMap (h₁.act 1 g)
            (compEnd (h₂.act 0 (leftTuple 0 g)) (h₂.act 0 (rightTuple 0 g)))))
        (castEnd (by omega : 0 + 1 = 1)
          (tensorEndMap (h₁.act 0 (mergeTuple 0 g)) (h₂.act 1 g))) := by
  simp only [tensorAct, sumBoolVec, tensorTerm]
  congr 1
  · have htc : trueCount (Fin.cons true (fun i => Fin.elim0 i)) = 1 := rfl
    have hinv : invCount (Fin.cons true (fun i => Fin.elim0 i)) = 0 := rfl
    have hfc : falseCount (Fin.cons true (fun i => Fin.elim0 i)) = 0 := rfl
    rw [hinv, signPow_zero, zsmulEnd_one]
    have hL : castEnd htc (h₁.act (trueCount (Fin.cons true (fun i => Fin.elim0 i)))
        (mergeByMask (Fin.cons true (fun i => Fin.elim0 i)) g)) = h₁.act 1 g := by
      apply hca_act_congr h₁ htc
      intro j
      simp only [mergeByMask, Fin.cons_zero, ↓reduceDIte]
      refine Fin.cases rfl (fun l => ?_) (⟨j.1, by exact j.2⟩ : Fin 2)
      have hl : l = 0 := Fin.ext (by omega); subst hl; rfl
    have hR : splitAct h₂ (Fin.cons true (fun i => Fin.elim0 i)) g =
        castEnd hfc.symm (compEnd (h₂.act 0 (leftTuple 0 g)) (h₂.act 0 (rightTuple 0 g))) := by
      simp only [splitAct]
      rw [splitActAux_succ_true h₂ 0 _ _ _ (Fin.cons_zero _ _), splitActAux_zero, castEnd_trans]
      have h1 : (fun _ : Fin 1 => g 0) = leftTuple 0 g := by funext i; simp [leftTuple]
      have h2 : (fun _ : Fin 1 => g (Fin.succ 0)) = rightTuple 0 g := by funext i; simp [rightTuple]
      rw [h1, h2]; rfl
    have hL' : h₁.act (trueCount (Fin.cons true (fun i => Fin.elim0 i)))
        (mergeByMask (Fin.cons true (fun i => Fin.elim0 i)) g) = castEnd htc.symm (h₁.act 1 g) := by
      rw [← hL, castEnd_trans, castEnd_rfl]
    rw [hL', hR, tensorEndMap_cast_left, tensorEndMap_cast_right, castEnd_trans, castEnd_trans]
  · have htc : trueCount (Fin.cons false (fun i => Fin.elim0 i)) = 0 := rfl
    have hinv : invCount (Fin.cons false (fun i => Fin.elim0 i)) = 0 := rfl
    have hfc : falseCount (Fin.cons false (fun i => Fin.elim0 i)) = 1 := rfl
    rw [hinv, signPow_zero, zsmulEnd_one]
    have hL : castEnd htc (h₁.act (trueCount (Fin.cons false (fun i => Fin.elim0 i)))
        (mergeByMask (Fin.cons false (fun i => Fin.elim0 i)) g)) = h₁.act 0 (mergeTuple 0 g) := by
      apply hca_act_congr h₁ htc
      intro j; rw [mergeByMask_succ_false _ g (Fin.cons_zero _ _)]; rfl
    have hR : splitAct h₂ (Fin.cons false (fun i => Fin.elim0 i)) g =
        castEnd hfc.symm (h₂.act 1 g) := by
      simp only [splitAct]
      rw [splitActAux_succ_false h₂ 0 _ _ _ (Fin.cons_zero _ _), splitActAux_zero]
      have hsnoc : snocTuple (fun _ : Fin 1 => g 0) (g (Fin.succ 0)) = g := by
        funext i; refine Fin.cases (by simp [snocTuple]) (fun l => ?_) i
        have hl : l = 0 := Fin.ext (by omega); subst hl; simp [snocTuple]
      rw [hsnoc]
      exact castEnd_trans _ _ (h₂.act (0 + 1) g)
    have hL' : h₁.act (trueCount (Fin.cons false (fun i => Fin.elim0 i)))
        (mergeByMask (Fin.cons false (fun i => Fin.elim0 i)) g) = castEnd htc.symm (h₁.act 0 (mergeTuple 0 g)) := by
      rw [← hL, castEnd_trans, castEnd_rfl]
    rw [hL', hR, tensorEndMap_cast_left, tensorEndMap_cast_right, castEnd_trans, castEnd_trans]

private def prefixTrueAt : ∀ {t : Nat}, Fin t → (Fin t → Bool) → Nat
  | 1, _, _ => 0
  | _ + 2, ⟨0, _⟩, _ => 0
  | _ + 2, ⟨k + 1, hk⟩, u => (if u 0 then 1 else 0) + prefixTrueAt ⟨k, by omega⟩ (fun i => u i.succ)

private theorem prefixTrueAt_zero {n : Nat} (u : Fin (n + 1) → Bool) :
    prefixTrueAt (0 : Fin (n + 1)) u = 0 := by cases n <;> rfl

private theorem prefixTrueAt_succ {n : Nat} (k : Fin (n + 1)) (u : Fin (n + 2) → Bool) :
    prefixTrueAt k.succ u = (if u 0 then 1 else 0) + prefixTrueAt k (fun i => u i.succ) := rfl

private theorem prefixTrueAt_lt : ∀ {t : Nat} (j : Fin t) (u : Fin t → Bool),
    u j = true → prefixTrueAt j u < trueCount u
  | 0, j, _, _ => Fin.elim0 j
  | t + 1, j, u, hj => by
    refine Fin.cases ?_ (fun j' => ?_) j hj
    · intro hj0; rw [prefixTrueAt_zero]; simp [trueCount, hj0]
    · intro hj'
      cases t with
      | zero => exact Fin.elim0 j'
      | succ t' =>
        rw [prefixTrueAt_succ]
        have htc : trueCount u = (if u 0 = true then 1 else 0) + trueCount (fun i => u i.succ) := rfl
        rw [htc]
        have ih := prefixTrueAt_lt (t := t' + 1) j' (fun i => u i.succ) hj'
        cases hu0 : u 0 with
        | true => simp; omega
        | false => simp; omega

private theorem prefixTrueAt_insertBool : ∀ {n : Nat} (j : Fin (n + 1)) (v : Bool) (b : Fin n → Bool),
    prefixTrueAt j (insertBool j v b) = prefixTrue j b
  | 0, _, _, _ => rfl
  | n + 1, j, v, b => by
    refine Fin.cases ?_ (fun j' => ?_) j
    · rw [insertBool_zero, prefixTrueAt_zero, prefixTrue_zero]
    · rw [insertBool_succ, prefixTrueAt_succ, prefixTrue_succ, Fin.cons_zero]
      exact congrArg _ (prefixTrueAt_insertBool (n := n) j' v (fun i => b i.succ))

private theorem sumFinEnd_trueCount {k : Type} [CommRing k] {C : NonNegChainComplex k} {r : Nat} :
    ∀ {t : Nat} (u : Fin t → Bool) (F : Fin (trueCount u) → EndMap C r),
      sumFinEnd (trueCount u) F =
        sumFinEnd t (fun j =>
          if hj : u j = true then
            F ⟨prefixTrueAt j u, prefixTrueAt_lt j u hj⟩
          else zeroEnd C r)
  | 0, _, _ => rfl
  | t + 1, u, F => by
    cases hu0 : u 0 with
    | true =>
      have htc : trueCount u = trueCount (fun i => u i.succ) + 1 := by simp [trueCount, hu0]; omega
      rw [sumFinEnd_eq_of_eq htc F (fun i => F ⟨i.1, by omega⟩) (fun _ => rfl)]
      simp only [sumFinEnd, hu0, ↓reduceDIte]
      congr 1
      · congr 1; apply Fin.ext; simp [prefixTrueAt_zero]
      · rw [sumFinEnd_trueCount (t := t) (fun i => u i.succ)]
        apply sumFinEnd_congr; intro j
        by_cases hj : u j.succ = true
        · simp only [hj, ↓reduceDIte]
          cases t with
          | zero => exact Fin.elim0 j
          | succ t' => congr 1; apply Fin.ext; simp [prefixTrueAt_succ, hu0, Nat.add_comm]
        · simp [hj]
    | false =>
      have htc : trueCount u = trueCount (fun i => u i.succ) := by simp [trueCount, hu0]
      rw [sumFinEnd_eq_of_eq htc F (fun i => F ⟨i.1, by omega⟩) (fun _ => rfl)]
      simp only [sumFinEnd, hu0, Bool.false_eq_true, ↓reduceDIte, addEnd_zero_left]
      rw [sumFinEnd_trueCount (t := t) (fun i => u i.succ)]
      apply sumFinEnd_congr; intro j
      by_cases hj : u j.succ = true
      · simp only [hj, ↓reduceDIte]
        cases t with
        | zero => exact Fin.elim0 j
        | succ t' => congr 1; apply Fin.ext; simp [prefixTrueAt_succ, hu0]
      · simp [hj]

private theorem diffEnd_tensorTerm_leftPart {k G : Type} [CommRing k] [Group G]
    {C₁ C₂ : NonNegChainComplex k}
    (h₁ : HomotopyCoherentAction k G C₁) (h₂ : HomotopyCoherentAction k G C₂)
    {n r : Nat} (b : Fin (n + 1) → Bool) (g : Fin (n + 2) → G)
    (hr : trueCount b = r + 1) :
    zsmulEnd (signPow (invCount b))
      (castEnd (by have := trueCount_add_falseCount b; omega : r + falseCount b = n)
        (tensorEndMap
          (diffEnd (castEnd hr (h₁.act (trueCount b) (mergeByMask b g))))
          (splitAct h₂ b g))) =
    sumFinEnd (n + 1) (fun j =>
      if hj : b j = true then
        let b' := removeBool j b
        zsmulEnd (signPow (invCount b' + j.1))
          (subEnd
            (castEnd (by
              have h1 := trueCount_insertBool_false j b'
              have h2 := falseCount_insertBool_true j b'
              have h3 := insertBool_removeBool j true b hj
              have h4 := trueCount_add_falseCount b'
              rw [h3] at h2; omega)
              (tensorEndMap
                (h₁.act (trueCount (insertBool j false b')) (mergeByMask (insertBool j false b') g))
                (splitAct h₂ b g)))
            (castEnd (by
              have h1 := trueCount_add_falseCount (takeBool j b')
              have h2 := trueCount_add_falseCount (dropBool j b')
              have h3 := trueCount_takeBool j b'
              have h4 := trueCount_dropBool j b'
              have h5 := prefixTrue_add_suffixTrue j b'
              have h6 := trueCount_add_falseCount b'
              have h7 := falseCount_insertBool_true j b'
              have h8 := insertBool_removeBool j true b hj
              rw [h8] at h7; omega)
              (tensorEndMap
                (compEnd
                  (h₁.act (trueCount (takeBool j b')) (mergeByMask (takeBool j b') (leftTuple j g)))
                  (h₁.act (trueCount (dropBool j b')) (mergeByMask (dropBool j b') (rightTuple j g))))
                (splitAct h₂ b g))))
      else zeroEnd (tensorComplex C₁ C₂) n) := by
  have hact : castEnd hr (h₁.act (trueCount b) (mergeByMask b g)) =
      h₁.act (r + 1) (castTuple (by omega) (mergeByMask b g)) :=
    hca_act_congr h₁ hr _ _ (fun _ => rfl)
  rw [hact, h₁.act_diff r, tensorEndMap_sumFin_left, castEnd_sumFinEnd, zsmulEnd_sumFinEnd]
  rw [sumFinEnd_eq_of_eq hr.symm _
    (fun i => zsmulEnd (signPow (invCount b))
      (castEnd (by have := trueCount_add_falseCount b; omega : r + falseCount b = n)
        (tensorEndMap
          (zsmulEnd (signPow i.1)
            (subEnd (h₁.act r (mergeTuple ⟨i.1, by omega⟩ (castTuple (by omega) (mergeByMask b g))))
              (castEnd (by omega)
                (compEnd (h₁.act i.1 (leftTuple ⟨i.1, by omega⟩ (castTuple (by omega) (mergeByMask b g))))
                  (h₁.act (r - i.1) (rightTuple ⟨i.1, by omega⟩ (castTuple (by omega) (mergeByMask b g))))))))
          (splitAct h₂ b g))))
    (fun _ => rfl), sumFinEnd_trueCount]
  apply sumFinEnd_congr; intro j
  by_cases hj : b j = true
  · simp only [hj, ↓reduceDIte]
    set b' := removeBool j b
    have hb_eq : insertBool j true b' = b := insertBool_removeBool j true b hj
    have hpt : prefixTrueAt j b = prefixTrue j b' := by
      rw [← hb_eq, prefixTrueAt_insertBool]
    have hinv : invCount b = invCount b' + prefixFalse j b' := by
      rw [← hb_eq, invCount_insertBool_true]
    have hsg : signPow (invCount b) * signPow (prefixTrueAt j b) = signPow (invCount b' + j.1) := by
      rw [← signPow_add, hinv, hpt]
      have hpf := prefixTrue_add_prefixFalse j b'
      congr 1; omega
    simp only [tensorEndMap_zsmul_left, castEnd_zsmulEnd, zsmulEnd_zsmulEnd,
      tensorEndMap_sub_left, castEnd_subEnd]
    have hpt_lt : prefixTrueAt j b < r + 1 := by
      have := prefixTrueAt_lt j b hj; omega
    have htc_eq : trueCount (insertBool j true b') = trueCount b := congrArg trueCount hb_eq
    have htc_b' : trueCount b' = r := by
      have := trueCount_insertBool_true j b'; omega
    have hmb : ∀ (t : Fin (trueCount (insertBool j true b') + 1)),
        mergeByMask (insertBool j true b') g t =
        mergeByMask b g ⟨t.1, by have := t.2; omega⟩ := by
      intro t
      exact mergeByMask_congr rfl (insertBool j true b') b g g (fun l => congrFun hb_eq l) (fun _ => rfl) t
    rw [hsg]; congr 1; congr 1
    · have hmt : mergeTuple ⟨prefixTrueAt j b, hpt_lt⟩ (castTuple (by omega) (mergeByMask b g)) =
          castTuple (by rw [trueCount_insertBool_false]; omega)
            (mergeByMask (insertBool j false b') g) := by
        have h1 := mergeTuple_mergeByMask_insertBool_true j b' g
        funext l
        have h1l := congrFun h1 ⟨l.1, by omega⟩
        simp only [castTuple, mergeTuple] at h1l ⊢
        simp only [hpt]
        split_ifs at h1l ⊢ <;> simp only [hmb] at h1l <;> exact h1l
      rw [hmt]
      have ha1 := hca_act_congr h₁ (by rw [trueCount_insertBool_false]; exact htc_b' :
          trueCount (insertBool j false b') = r)
        (mergeByMask (insertBool j false b') g)
        (castTuple (by rw [trueCount_insertBool_false]; omega)
          (mergeByMask (insertBool j false b') g))
        (fun _ => rfl)
      rw [← ha1, tensorEndMap_cast_left, castEnd_trans]
    · have hlt : leftTuple ⟨prefixTrueAt j b, hpt_lt⟩ (castTuple (by omega) (mergeByMask b g)) =
          castTuple (by rw [trueCount_takeBool]; simp only [hpt]) (mergeByMask (takeBool j b') (leftTuple j g)) := by
        have h1 := leftTuple_mergeByMask_insertBool_true j b' g
        funext l
        have hl2 : l.1 < prefixTrueAt j b + 1 := l.2
        have h1l := congrFun h1 ⟨l.1, by show l.1 < prefixTrue j b' + 1; omega⟩
        simp only [castTuple, leftTuple] at h1l ⊢
        rw [← hmb ⟨l.1, by rw [htc_eq]; omega⟩]; exact h1l
      have hrt : rightTuple ⟨prefixTrueAt j b, hpt_lt⟩ (castTuple (by omega) (mergeByMask b g)) =
          castTuple (by rw [trueCount_dropBool]; simp only [hpt]; have := prefixTrue_add_suffixTrue j b'; omega)
            (mergeByMask (dropBool j b') (rightTuple j g)) := by
        have h1 := rightTuple_mergeByMask_insertBool_true j b' g
        funext l
        have hl2 : l.1 < r - prefixTrueAt j b + 1 := l.2
        have h1l := congrFun h1 ⟨l.1, by show l.1 < trueCount b' - prefixTrue j b' + 1; omega⟩
        simp only [castTuple, rightTuple] at h1l ⊢
        rw [← hmb ⟨prefixTrueAt j b + 1 + l.1, by rw [htc_eq]; omega⟩]
        convert h1l using 2; apply Fin.ext; simp [hpt]
      rw [hlt, hrt]
      have haL := hca_act_congr h₁ (by rw [trueCount_takeBool, hpt] : trueCount (takeBool j b') = prefixTrueAt j b)
        (mergeByMask (takeBool j b') (leftTuple j g))
        (castTuple (by rw [trueCount_takeBool, hpt]) (mergeByMask (takeBool j b') (leftTuple j g)))
        (fun _ => rfl)
      have haR := hca_act_congr h₁ (by rw [trueCount_dropBool, hpt]; rw [← hb_eq, trueCount_insertBool_true] at hr; have := prefixTrue_add_suffixTrue j b'; omega :
          trueCount (dropBool j b') = r - prefixTrueAt j b)
        (mergeByMask (dropBool j b') (rightTuple j g))
        (castTuple (by rw [trueCount_dropBool, hpt]; rw [← hb_eq, trueCount_insertBool_true] at hr; have := prefixTrue_add_suffixTrue j b'; omega)
          (mergeByMask (dropBool j b') (rightTuple j g)))
        (fun _ => rfl)
      rw [← haL, ← haR, compEnd_cast_left, compEnd_cast_right, castEnd_trans, tensorEndMap_cast_left, castEnd_trans, tensorEndMap_cast_left, castEnd_trans]
  · simp [hj]

private theorem diffEnd_tensorTerm_rightPart {k G : Type} [CommRing k] [Group G]
    {C₁ C₂ : NonNegChainComplex k}
    (h₁ : HomotopyCoherentAction k G C₁) (h₂ : HomotopyCoherentAction k G C₂)
    {n s : Nat} (b : Fin (n + 1) → Bool) (g : Fin (n + 2) → G)
    (hs : falseCount b = s + 1) :
    zsmulEnd (signPow (invCount b) * signPow (trueCount b))
      (castEnd (by have := trueCount_add_falseCount b; omega : trueCount b + s = n)
        (tensorEndMap
          (h₁.act (trueCount b) (mergeByMask b g))
          (diffEnd (castEnd hs (splitAct h₂ b g))))) =
    sumFinEnd (n + 1) (fun j =>
      if _hj : b j = false then
        let b' := removeBool j b
        zsmulEnd (signPow (invCount b' + j.1))
          (subEnd
            (castEnd (trueCount_add_falseCount b')
              (tensorEndMap
                (h₁.act (trueCount b') (mergeByMask b' (mergeTuple j g)))
                (splitAct h₂ b' (mergeTuple j g))))
            (castEnd (by
              have h1 := trueCount_insertBool_false j b'
              have h2 := falseCount_insertBool_true j b'
              have h3 := trueCount_add_falseCount b'
              omega)
              (tensorEndMap
                (h₁.act (trueCount (insertBool j false b')) (mergeByMask (insertBool j false b') g))
                (splitAct h₂ (insertBool j true b') g))))
      else zeroEnd (tensorComplex C₁ C₂) n) := by
  rw [diffEnd_splitAct h₂ b g hs, tensorEndMap_sumFin_right, castEnd_sumFinEnd, zsmulEnd_sumFinEnd]
  apply sumFinEnd_congr; intro j
  by_cases hj : b j = false
  · simp only [hj, ↓reduceDIte]
    set b' := removeBool j b
    have hb_eq : insertBool j false b' = b := insertBool_removeBool j false b hj
    have hpf : prefixFalseAt j b = prefixFalse j b' := by
      rw [← hb_eq, prefixFalseAt_insertBool]
    have hinv : invCount b = invCount b' + suffixTrue j b' := by
      rw [← hb_eq, invCount_insertBool_false]
    have htc : trueCount b = trueCount b' := by
      rw [← hb_eq, trueCount_insertBool_false]
    have hsg : (signPow (invCount b) * signPow (trueCount b)) * signPow (prefixFalseAt j b) =
        signPow (invCount b' + j.1) := by
      rw [← signPow_add, ← signPow_add, hinv, htc, hpf]
      apply signPow_mod_two
      have h1 := prefixTrue_add_suffixTrue j b'
      have h2 := prefixTrue_add_prefixFalse j b'
      omega
    simp only [tensorEndMap_zsmul_right, castEnd_zsmulEnd, zsmulEnd_zsmulEnd,
      tensorEndMap_sub_right, castEnd_subEnd]
    rw [hsg]; congr 1; congr 1
    · have hmb_ins := mergeByMask_insertBool_false j b' g
      have ha1 := hca_act_congr h₁ htc.symm (mergeByMask b' (mergeTuple j g)) (mergeByMask b g)
        (fun i => by
          have h1 := congrFun hmb_ins ⟨i.1, by rw [trueCount_insertBool_false]; exact i.2⟩
          simp only [castTuple] at h1
          rw [← h1]
          exact mergeByMask_congr rfl (insertBool j false b') b g g (fun l => congrFun hb_eq l) (fun _ => rfl) _)
      rw [← ha1, tensorEndMap_cast_left, tensorEndMap_cast_right, castEnd_trans, castEnd_trans]
    · have hset : setBool j true b = insertBool j true b' := by
        rw [← hb_eq, setBool_insertBool]
      have ha1 := hca_act_congr h₁ (by rw [hb_eq] : trueCount (insertBool j false b') = trueCount b)
        (mergeByMask (insertBool j false b') g) (mergeByMask b g)
        (fun i => mergeByMask_congr rfl (insertBool j false b') b g g (fun l => congrFun hb_eq l) (fun _ => rfl) i)
      have hr1 := splitAct_congr h₂ rfl (insertBool j true b') (setBool j true b) g g
        (fun l => (congrFun hset l).symm) (fun _ => rfl)
      rw [← ha1, ← hr1, castEnd_trans, tensorEndMap_cast_left, tensorEndMap_cast_right, castEnd_trans, castEnd_trans]
  · simp [hj, tensorEndMap_zero_right, castEnd_zero, zsmulEnd_zero]

private theorem diffEnd_tensorTerm {k G : Type} [CommRing k] [Group G] {C₁ C₂ : NonNegChainComplex k}
    (h₁ : HomotopyCoherentAction k G C₁) (h₂ : HomotopyCoherentAction k G C₂)
    {n : Nat} (b : Fin (n + 1) → Bool) (g : Fin (n + 2) → G) :
    diffEnd (tensorTerm h₁ h₂ b g) =
      addEnd
        (sumFinEnd (n + 1) (fun j =>
          if hj : b j = true then
            let b' := removeBool j b
            zsmulEnd (signPow (invCount b' + j.1))
              (subEnd
                (castEnd (by
                  have h1 := trueCount_insertBool_false j b'
                  have h2 := falseCount_insertBool_true j b'
                  have h3 := insertBool_removeBool j true b hj
                  have h4 := trueCount_add_falseCount b'
                  rw [h3] at h2; omega)
                  (tensorEndMap
                    (h₁.act (trueCount (insertBool j false b')) (mergeByMask (insertBool j false b') g))
                    (splitAct h₂ b g)))
                (castEnd (by
                  have h1 := trueCount_add_falseCount (takeBool j b')
                  have h2 := trueCount_add_falseCount (dropBool j b')
                  have h3 := trueCount_takeBool j b'
                  have h4 := trueCount_dropBool j b'
                  have h5 := prefixTrue_add_suffixTrue j b'
                  have h6 := trueCount_add_falseCount b'
                  have h7 := falseCount_insertBool_true j b'
                  have h8 := insertBool_removeBool j true b hj
                  rw [h8] at h7; omega)
                  (tensorEndMap
                    (compEnd
                      (h₁.act (trueCount (takeBool j b')) (mergeByMask (takeBool j b') (leftTuple j g)))
                      (h₁.act (trueCount (dropBool j b')) (mergeByMask (dropBool j b') (rightTuple j g))))
                    (splitAct h₂ b g))))
          else zeroEnd (tensorComplex C₁ C₂) n))
        (sumFinEnd (n + 1) (fun j =>
          if _hj : b j = false then
            let b' := removeBool j b
            zsmulEnd (signPow (invCount b' + j.1))
              (subEnd
                (castEnd (trueCount_add_falseCount b')
                  (tensorEndMap
                    (h₁.act (trueCount b') (mergeByMask b' (mergeTuple j g)))
                    (splitAct h₂ b' (mergeTuple j g))))
                (castEnd (by
                  have h1 := trueCount_insertBool_false j b'
                  have h2 := falseCount_insertBool_true j b'
                  have h3 := trueCount_add_falseCount b'
                  omega)
                  (tensorEndMap
                    (h₁.act (trueCount (insertBool j false b')) (mergeByMask (insertBool j false b') g))
                    (splitAct h₂ (insertBool j true b') g))))
          else zeroEnd (tensorComplex C₁ C₂) n)) := by
  simp only [tensorTerm, diffEnd_zsmulEnd]
  have hsum := trueCount_add_falseCount b
  rcases Nat.eq_zero_or_eq_succ_pred (trueCount b) with htc | htc
  ·
    have hfc : falseCount b = n + 1 := by omega
    have hrew : castEnd hsum (tensorEndMap (h₁.act (trueCount b) (mergeByMask b g)) (splitAct h₂ b g)) =
        castEnd (Nat.zero_add (n + 1))
          (tensorEndMap
            (castEnd htc (h₁.act (trueCount b) (mergeByMask b g)))
            (castEnd hfc (splitAct h₂ b g))) := by
      rw [tensorEndMap_cast_left, tensorEndMap_cast_right, castEnd_trans, castEnd_trans]
    have hcm1 : IsChainMap (castEnd htc (h₁.act (trueCount b) (mergeByMask b g))) := by
      have heq := hca_act_congr h₁ htc (mergeByMask b g) (castTuple (congrArg (· + 1) htc) (mergeByMask b g)) (fun _ => rfl)
      rw [heq]; exact h₁.act_zero_chainMap _
    rw [hrew, diffEnd_tensorEndMap_zero_left _ hcm1]
    have hall : ∀ j : Fin (n + 1), b j ≠ true := by
      intro j hj; have := prefixTrueAt_lt j b hj; omega
    have hL0 : ∀ (F : (j : Fin (n + 1)) → b j = true → EndMap (tensorComplex C₁ C₂) n),
        sumFinEnd (n + 1) (fun j => if hj : b j = true then F j hj else zeroEnd (tensorComplex C₁ C₂) n) =
        zeroEnd (tensorComplex C₁ C₂) n := fun F => by
      rw [sumFinEnd_congr (fun j => dif_neg (hall j)), sumFinEnd_zero]
    rw [hL0, addEnd_zero_left]
    rw [← diffEnd_tensorTerm_rightPart h₁ h₂ b g hfc]
    simp only [htc, signPow_zero, mul_one]
    rw [tensorEndMap_cast_left, castEnd_trans]
  · obtain ⟨r, htc⟩ : ∃ r, trueCount b = r + 1 := ⟨trueCount b - 1, htc⟩
    rcases Nat.eq_zero_or_eq_succ_pred (falseCount b) with hfc | hfc
    ·
      have hr : r = n := by omega
      subst r
      have hrew : castEnd hsum (tensorEndMap (h₁.act (trueCount b) (mergeByMask b g)) (splitAct h₂ b g)) =
          castEnd (Nat.add_zero (n + 1))
            (tensorEndMap
              (castEnd htc (h₁.act (trueCount b) (mergeByMask b g)))
              (castEnd hfc (splitAct h₂ b g))) := by
        rw [tensorEndMap_cast_left, tensorEndMap_cast_right, castEnd_trans, castEnd_trans]
      rw [hrew, diffEnd_tensorEndMap_zero_right _ _ (splitAct_isChainMap h₂ b g hfc)]
      have hall : ∀ j : Fin (n + 1), b j ≠ false := by
        intro j hj
        have h1 := falseCount_insertBool_false j (removeBool j b)
        rw [insertBool_removeBool j false b hj] at h1; omega
      have hR0 : ∀ (F : (j : Fin (n + 1)) → b j = false → EndMap (tensorComplex C₁ C₂) n),
          sumFinEnd (n + 1) (fun j => if hj : b j = false then F j hj else zeroEnd (tensorComplex C₁ C₂) n) =
          zeroEnd (tensorComplex C₁ C₂) n := fun F => by
        rw [sumFinEnd_congr (fun j => dif_neg (hall j)), sumFinEnd_zero]
      rw [hR0, addEnd_zero_right]
      rw [← diffEnd_tensorTerm_leftPart h₁ h₂ b g htc]
      rw [tensorEndMap_cast_right, castEnd_trans]
    · obtain ⟨s, hfc⟩ : ∃ s, falseCount b = s + 1 := ⟨falseCount b - 1, hfc⟩
      have hrew : castEnd hsum (tensorEndMap (h₁.act (trueCount b) (mergeByMask b g)) (splitAct h₂ b g)) =
          castEnd (by omega : (r + s + 1) + 1 = n + 1)
            (castEnd (by omega : (r + 1) + (s + 1) = (r + s + 1) + 1)
              (tensorEndMap
                (castEnd htc (h₁.act (trueCount b) (mergeByMask b g)))
                (castEnd hfc (splitAct h₂ b g)))) := by
        rw [tensorEndMap_cast_left, tensorEndMap_cast_right, castEnd_trans, castEnd_trans, castEnd_trans]
      rw [hrew, diffEnd_castEnd, diffEnd_tensorEndMap_succ, castEnd_addEnd, castEnd_zsmulEnd,
        zsmulEnd_addEnd, zsmulEnd_zsmulEnd]
      congr 1
      · rw [← diffEnd_tensorTerm_leftPart h₁ h₂ b g htc, tensorEndMap_cast_right, castEnd_trans, castEnd_trans]
      · have hsg : signPow (r + 1) = signPow (trueCount b) := congrArg signPow htc.symm
        rw [hsg, ← diffEnd_tensorTerm_rightPart h₁ h₂ b g hfc, tensorEndMap_cast_left, castEnd_trans, castEnd_trans]

private theorem tensorAct_diff {k G : Type} [CommRing k] [Group G] {C₁ C₂ : NonNegChainComplex k}
    (h₁ : HomotopyCoherentAction k G C₁) (h₂ : HomotopyCoherentAction k G C₂)
    (n : Nat) (g : Fin (n + 2) → G) :
    diffEnd (tensorAct h₁ h₂ (n + 1) g) =
      sumFinEnd (n + 1) (fun j =>
        zsmulEnd (signPow j.1)
          (subEnd
            (tensorAct h₁ h₂ n (mergeTuple j g))
            (castEnd (by omega : j.1 + (n - j.1) = n)
              (compEnd (tensorAct h₁ h₂ j.1 (leftTuple j g))
                (tensorAct h₁ h₂ (n - j.1) (rightTuple j g)))))) := by
  simp only [tensorAct, diffEnd_sumBoolVec]
  rw [sumBoolVec_congr (n + 1) (fun b => diffEnd_tensorTerm h₁ h₂ b g)]
  rw [sumBoolVec_add, sumBoolVec_sumFinEnd, sumBoolVec_sumFinEnd, ← sumFinEnd_addEnd]
  apply sumFinEnd_congr; intro j
  rw [sumBoolVec_insertBool j, sumBoolVec_insertBool j]
  -- Kill the false branch of the 1st sum and the true branch of the 2nd sum!
  have hkill1 : ∀ b : Fin n → Bool, insertBool j false b j ≠ true := by
    intro b; rw [insertBool_self]; decide
  have hkill2 : ∀ b : Fin n → Bool, insertBool j true b j ≠ false := by
    intro b; rw [insertBool_self]; decide
  rw [sumBoolVec_congr n (fun b => dif_neg (hkill1 b)), sumBoolVec_zero, addEnd_zero_right]
  rw [sumBoolVec_congr n (fun b => dif_neg (hkill2 b)), sumBoolVec_zero, addEnd_zero_left]
  -- Now combine the two surviving sums over `b : Fin n → Bool`!
  rw [← sumBoolVec_add]
  have hcancel : ∀ b : Fin n → Bool,
      addEnd
        (if hj : insertBool j true b j = true then
          let b' := removeBool j (insertBool j true b)
          zsmulEnd (signPow (invCount b' + j.1))
            (subEnd
              (castEnd (by
                have h1 := trueCount_insertBool_false j b'
                have h2 := falseCount_insertBool_true j b'
                have h3 := insertBool_removeBool j true (insertBool j true b) hj
                have h4 := trueCount_add_falseCount b'
                rw [h3] at h2; omega)
                (tensorEndMap
                  (h₁.act (trueCount (insertBool j false b')) (mergeByMask (insertBool j false b') g))
                  (splitAct h₂ (insertBool j true b) g)))
              (castEnd (by
                have h1 := trueCount_add_falseCount (takeBool j b')
                have h2 := trueCount_add_falseCount (dropBool j b')
                have h3 := trueCount_takeBool j b'
                have h4 := trueCount_dropBool j b'
                have h5 := prefixTrue_add_suffixTrue j b'
                have h6 := trueCount_add_falseCount b'
                have h7 := falseCount_insertBool_true j b'
                have h8 := insertBool_removeBool j true (insertBool j true b) hj
                rw [h8] at h7; omega)
                (tensorEndMap
                  (compEnd
                    (h₁.act (trueCount (takeBool j b')) (mergeByMask (takeBool j b') (leftTuple j g)))
                    (h₁.act (trueCount (dropBool j b')) (mergeByMask (dropBool j b') (rightTuple j g))))
                  (splitAct h₂ (insertBool j true b) g))))
        else zeroEnd (tensorComplex C₁ C₂) n)
        (if hj : insertBool j false b j = false then
          let b' := removeBool j (insertBool j false b)
          zsmulEnd (signPow (invCount b' + j.1))
            (subEnd
              (castEnd (trueCount_add_falseCount b')
                (tensorEndMap
                  (h₁.act (trueCount b') (mergeByMask b' (mergeTuple j g)))
                  (splitAct h₂ b' (mergeTuple j g))))
              (castEnd (by
                have h1 := trueCount_insertBool_false j b'
                have h2 := falseCount_insertBool_true j b'
                have h3 := trueCount_add_falseCount b'
                omega)
                (tensorEndMap
                  (h₁.act (trueCount (insertBool j false b')) (mergeByMask (insertBool j false b') g))
                  (splitAct h₂ (insertBool j true b') g))))
        else zeroEnd (tensorComplex C₁ C₂) n) =
      zsmulEnd (signPow j.1)
        (subEnd
          (tensorTerm h₁ h₂ b (mergeTuple j g))
          (zsmulEnd (signPow (invCount b))
            (castEnd (by
              have h1 := trueCount_add_falseCount (takeBool j b)
              have h2 := trueCount_add_falseCount (dropBool j b)
              have h3 := trueCount_takeBool j b
              have h4 := trueCount_dropBool j b
              have h5 := prefixTrue_add_suffixTrue j b
              have h6 := trueCount_add_falseCount b
              have h7 := falseCount_insertBool_true j b
              omega)
              (tensorEndMap
                (compEnd
                  (h₁.act (trueCount (takeBool j b)) (mergeByMask (takeBool j b) (leftTuple j g)))
                  (h₁.act (trueCount (dropBool j b)) (mergeByMask (dropBool j b) (rightTuple j g))))
                (splitAct h₂ (insertBool j true b) g))))) := by
    intro b
    rw [dif_pos (insertBool_self j true b), dif_pos (insertBool_self j false b)]
    have hrm1 : removeBool j (insertBool j true b) = b := removeBool_insertBool j true b
    have hrm2 : removeBool j (insertBool j false b) = b := removeBool_insertBool j false b
    have hA1 : ∀ (u : Fin n → Bool) (hu : u = b) (h : trueCount (insertBool j false u) + falseCount (insertBool j true b) = n),
        castEnd h (tensorEndMap (h₁.act (trueCount (insertBool j false u)) (mergeByMask (insertBool j false u) g))
          (splitAct h₂ (insertBool j true b) g)) =
        castEnd (by subst hu; exact h)
          (tensorEndMap (h₁.act (trueCount (insertBool j false b)) (mergeByMask (insertBool j false b) g))
            (splitAct h₂ (insertBool j true b) g)) := by
      intro u hu h; subst hu; rfl
    have hB1 : ∀ (u : Fin n → Bool) (hu : u = b)
        (h : (trueCount (takeBool j u) + trueCount (dropBool j u)) + falseCount (insertBool j true b) = n),
        castEnd h (tensorEndMap
          (compEnd
            (h₁.act (trueCount (takeBool j u)) (mergeByMask (takeBool j u) (leftTuple j g)))
            (h₁.act (trueCount (dropBool j u)) (mergeByMask (dropBool j u) (rightTuple j g))))
          (splitAct h₂ (insertBool j true b) g)) =
        castEnd (by subst hu; exact h) (tensorEndMap
          (compEnd
            (h₁.act (trueCount (takeBool j b)) (mergeByMask (takeBool j b) (leftTuple j g)))
            (h₁.act (trueCount (dropBool j b)) (mergeByMask (dropBool j b) (rightTuple j g))))
          (splitAct h₂ (insertBool j true b) g)) := by
      intro u hu h; subst hu; rfl
    have hC2 : ∀ (u : Fin n → Bool) (hu : u = b) (h : trueCount u + falseCount u = n),
        castEnd h (tensorEndMap (h₁.act (trueCount u) (mergeByMask u (mergeTuple j g))) (splitAct h₂ u (mergeTuple j g))) =
        castEnd (trueCount_add_falseCount b)
          (tensorEndMap (h₁.act (trueCount b) (mergeByMask b (mergeTuple j g))) (splitAct h₂ b (mergeTuple j g))) := by
      intro u hu h; subst hu; rfl
    have hA2 : ∀ (u : Fin n → Bool) (hu : u = b) (h : trueCount (insertBool j false u) + falseCount (insertBool j true u) = n),
        castEnd h (tensorEndMap (h₁.act (trueCount (insertBool j false u)) (mergeByMask (insertBool j false u) g))
          (splitAct h₂ (insertBool j true u) g)) =
        castEnd (by subst hu; exact h)
          (tensorEndMap (h₁.act (trueCount (insertBool j false b)) (mergeByMask (insertBool j false b) g))
            (splitAct h₂ (insertBool j true b) g)) := by
      intro u hu h; subst hu; rfl
    dsimp only
    rw [hA1 _ hrm1, hB1 _ hrm1, hC2 _ hrm2, hA2 _ hrm2]
    have hinv1 : invCount (removeBool j (insertBool j true b)) = invCount b := congrArg invCount hrm1
    have hinv2 : invCount (removeBool j (insertBool j false b)) = invCount b := congrArg invCount hrm2
    rw [hinv1, hinv2]
    rw [signPow_add, ← zsmulEnd_zsmulEnd, ← zsmulEnd_zsmulEnd, ← zsmulEnd_addEnd]
    rw [zsmulEnd_subEnd, zsmulEnd_subEnd]
    -- A - B + (C - A) = C - B!
    apply endMap_ext; intro m x
    simp only [addEnd_apply, subEnd_apply, zsmulEnd_apply, tensorTerm, zsmul_add, zsmul_sub, smul_smul,
      mul_comm (signPow (invCount b)) (signPow j.1)]
    abel
  rw [sumBoolVec_congr n hcancel, sumBoolVec_zsmul]
  congr 1
  -- Separate subEnd inside sumBoolVec
  have hsub_sum : ∀ {r : Nat} (F G : (Fin n → Bool) → EndMap (tensorComplex C₁ C₂) r),
      sumBoolVec n (fun b => subEnd (F b) (G b)) = subEnd (sumBoolVec n F) (sumBoolVec n G) := by
    intro r F G
    apply endMap_ext; intro m x
    have aux : ∀ (t : Nat) (F' G' : (Fin t → Bool) → EndMap (tensorComplex C₁ C₂) r),
        sumBoolVec t (fun b => subEnd (F' b) (G' b)) m x =
          subEnd (sumBoolVec t F') (sumBoolVec t G') m x := by
      intro t
      induction t with
      | zero => intro _ _; rfl
      | succ t ih =>
        intro F' G'
        simp only [sumBoolVec, addEnd_apply, subEnd_apply, ih]
        abel
    exact aux n F G
  rw [hsub_sum]
  congr 1
  -- Finally, factor the 2nd sum using sumBoolVec_split_at j and compEnd_tensorEndMap!
  rw [sumBoolVec_split_at j]
  rw [sumBoolVec_compEnd_right, sumBoolVec_castEnd]
  apply sumBoolVec_congr; intro u
  rw [sumBoolVec_compEnd_left, sumBoolVec_castEnd]
  apply sumBoolVec_congr; intro v
  set b : Fin n → Bool := fun i => appendBool u v ⟨i.1, by omega⟩
  have htb : takeBool j b = u := takeBool_appendBool j u v
  have hdb : dropBool j b = v := dropBool_appendBool j u v
  have hinv_b : invCount b = invCount u + invCount v + falseCount u * trueCount v := by
    have := invCount_split j b
    rw [htb, hdb] at this; exact this
  rw [splitAct_insertBool_true h₂ j b g, tensorEndMap_cast_right, castEnd_trans]
  simp only [tensorTerm, compEnd_zsmul_left, compEnd_zsmul_right, compEnd_cast_left, compEnd_cast_right,
    castEnd_zsmulEnd, castEnd_trans, zsmulEnd_zsmulEnd]
  clear_value b
  subst htb; subst hdb
  have hct := compEnd_tensorEndMap
    (h₁.act (trueCount (takeBool j b)) (mergeByMask (takeBool j b) (leftTuple j g)))
    (splitAct h₂ (takeBool j b) (leftTuple j g))
    (h₁.act (trueCount (dropBool j b)) (mergeByMask (dropBool j b) (rightTuple j g)))
    (splitAct h₂ (dropBool j b) (rightTuple j g))
  have hrew : castEnd (by
      have h1 := trueCount_add_falseCount (takeBool j b)
      have h2 := trueCount_add_falseCount (dropBool j b)
      omega : (trueCount (takeBool j b) + falseCount (takeBool j b)) +
        (trueCount (dropBool j b) + falseCount (dropBool j b)) = n)
      (compEnd
        (tensorEndMap (h₁.act (trueCount (takeBool j b)) (mergeByMask (takeBool j b) (leftTuple j g)))
          (splitAct h₂ (takeBool j b) (leftTuple j g)))
        (tensorEndMap (h₁.act (trueCount (dropBool j b)) (mergeByMask (dropBool j b) (rightTuple j g)))
          (splitAct h₂ (dropBool j b) (rightTuple j g)))) =
      castEnd (by
        have h1 := trueCount_add_falseCount (takeBool j b)
        have h2 := trueCount_add_falseCount (dropBool j b)
        omega : (trueCount (takeBool j b) + trueCount (dropBool j b)) +
          (falseCount (takeBool j b) + falseCount (dropBool j b)) = n)
        (castEnd (by omega : (trueCount (takeBool j b) + falseCount (takeBool j b)) +
            (trueCount (dropBool j b) + falseCount (dropBool j b)) =
          (trueCount (takeBool j b) + trueCount (dropBool j b)) +
            (falseCount (takeBool j b) + falseCount (dropBool j b)))
          (compEnd
            (tensorEndMap (h₁.act (trueCount (takeBool j b)) (mergeByMask (takeBool j b) (leftTuple j g)))
              (splitAct h₂ (takeBool j b) (leftTuple j g)))
            (tensorEndMap (h₁.act (trueCount (dropBool j b)) (mergeByMask (dropBool j b) (rightTuple j g)))
              (splitAct h₂ (dropBool j b) (rightTuple j g))))) :=
    (castEnd_trans _ _ _).symm
  rw [hrew, hct, castEnd_zsmulEnd, zsmulEnd_zsmulEnd]
  have hsg : signPow (invCount b) =
      signPow (invCount (dropBool j b)) * signPow (invCount (takeBool j b)) *
        signPow (falseCount (takeBool j b) * trueCount (dropBool j b)) := by
    rw [← signPow_add, ← signPow_add, hinv_b]
    apply signPow_mod_two
    omega
  rw [hsg]

private def tensorHCA {k G : Type} [CommRing k] [Group G] {C₁ C₂ : NonNegChainComplex k}
    (h₁ : HomotopyCoherentAction k G C₁) (h₂ : HomotopyCoherentAction k G C₂) :
    HomotopyCoherentAction k G (tensorComplex C₁ C₂) where
  act := tensorAct h₁ h₂
  act_zero_chainMap := fun g => by
    rw [tensorAct_zero]
    exact isChainMap_tensorEndMap (h₁.act_zero_chainMap g) (h₂.act_zero_chainMap g)
  act_diff := tensorAct_diff h₁ h₂

private theorem tensorHCA_normalized {k G : Type} [CommRing k] [Group G]
    {C₁ C₂ : NonNegChainComplex k}
    (h₁ : HomotopyCoherentAction k G C₁) (h₂ : HomotopyCoherentAction k G C₂)
    (hn₁ : IsNormalizedHCA h₁) (hn₂ : IsNormalizedHCA h₂) :
    IsNormalizedHCA (tensorHCA h₁ h₂) := by
  constructor
  · change tensorAct h₁ h₂ 0 (fun _ => 1) = idEnd (tensorComplex C₁ C₂)
    rw [tensorAct_zero, hn₁.1, hn₂.1, tensorEndMap_id]
  · intro n g ⟨j, hj⟩
    change sumBoolVec (n + 1) (fun b => tensorTerm h₁ h₂ b g) = zeroEnd (tensorComplex C₁ C₂) (n + 1)
    rw [← sumBoolVec_zero (n + 1)]
    apply sumBoolVec_congr; intro b
    simp only [tensorTerm]
    by_cases hadj : (∃ h : 0 < j.1, b ⟨j.1 - 1, by omega⟩ = false) ∨
        (∃ h : j.1 < n + 1, b ⟨j.1, h⟩ = false)
    · rw [splitAct_eq_zero_of_adj_false h₂ hn₂ b g j hj hadj,
        tensorEndMap_zero_right, castEnd_zero, zsmulEnd_zero]
    · have hprev : ∀ h : 0 < j.1, b ⟨j.1 - 1, by omega⟩ = true := by
        intro h; cases hb : b ⟨j.1 - 1, by omega⟩
        · exact absurd (Or.inl ⟨h, hb⟩) hadj
        · rfl
      have hnext : ∀ h : j.1 < n + 1, b ⟨j.1, h⟩ = true := by
        intro h; cases hb : b ⟨j.1, h⟩
        · exact absurd (Or.inr ⟨h, hb⟩) hadj
        · rfl
      have htc_pos : 0 < trueCount b := by
        by_cases hj0 : j.1 = 0
        · exact prefixTrueAt_lt ⟨0, by omega⟩ b (by convert hnext (by omega) using 2; exact Fin.ext hj0.symm) |> fun h => by omega
        · exact prefixTrueAt_lt ⟨j.1 - 1, by omega⟩ b (hprev (by omega)) |> fun h => by omega
      obtain ⟨r, hr⟩ : ∃ r, trueCount b = r + 1 := ⟨trueCount b - 1, by omega⟩
      have hex := mergeByMask_has_one b g j hj hprev hnext
      have hL0 : h₁.act (trueCount b) (mergeByMask b g) = zeroEnd C₁ (trueCount b) := by
        have h1 : castEnd hr (h₁.act (trueCount b) (mergeByMask b g)) =
            h₁.act (r + 1) (castTuple (by omega) (mergeByMask b g)) :=
          hca_act_congr h₁ hr _ _ (fun _ => rfl)
        have hex' : ∃ l, castTuple (by omega : trueCount b + 1 = r + 1 + 1) (mergeByMask b g) l = 1 :=
          let ⟨l, hl⟩ := hex; ⟨⟨l.1, by omega⟩, hl⟩
        rw [hn₁.2 r _ hex'] at h1
        have h2 := congrArg (castEnd hr.symm) h1
        rw [castEnd_trans, castEnd_rfl, castEnd_zero] at h2
        exact h2
      rw [hL0, tensorEndMap_zero_left, castEnd_zero, zsmulEnd_zero]

-- ============================================================
-- Part 5: Homology Functoriality, Kuenneth Equivariance & Main Theorem
-- ============================================================

private theorem inducedHomology_comp {k : Type} [CommRing k] {C : NonNegChainComplex k}
    (f g : EndMap C 0) (hf : IsChainMap f) (hg : IsChainMap g) (m : Nat) :
    inducedHomology (compEnd f g) (isChainMap_compEnd hf hg) m =
      (inducedHomology f hf m).comp (inducedHomology g hg m) := by
  apply Submodule.linearMap_qext
  ext x
  rfl

private theorem inducedHomology_eq_of_diffEnd {k : Type} [CommRing k] {C : NonNegChainComplex k}
    (f g : EndMap C 0) (hf : IsChainMap f) (hg : IsChainMap g)
    (h : EndMap C 1) (hdiff : diffEnd h = subEnd f g) (m : Nat) :
    inducedHomology f hf m = inducedHomology g hg m := by
  apply Submodule.linearMap_qext
  ext x
  change Submodule.Quotient.mk _ = Submodule.Quotient.mk _
  rw [Submodule.Quotient.eq]
  have hxm : diffEnd h m x.1 = f m x.1 - g m x.1 := by
    have := congrArg (fun u => u m x.1) hdiff
    simpa only [subEnd_apply] using this
  cases m with
  | zero =>
    refine ⟨castObj C (Nat.zero_add 1) (h 0 x.1), Subtype.ext ?_⟩
    change C.d 0 (castObj C (Nat.zero_add 1) (h 0 x.1)) = f 0 x.1 - g 0 x.1
    exact hxm
  | succ m =>
    refine ⟨h (m + 1) x.1, Subtype.ext ?_⟩
    change C.d (m + 1) (h (m + 1) x.1) = f (m + 1) x.1 - g (m + 1) x.1
    have hdx : C.d m x.1 = 0 := x.2
    have h1 : diffEnd h (m + 1) x.1 =
        C.d (m + 1) (h (m + 1) x.1) - signPow 1 • castObj C (by omega : m + 1 = m + 1) (h m (C.d m x.1)) := rfl
    rw [hdx, map_zero, map_zero, smul_zero, sub_zero] at h1
    rw [← h1, hxm]

private theorem tensorEndMap_zero_tensorEmbed {k : Type} [CommRing k]
    (C₁ C₂ : NonNegChainComplex k)
    (f₁ : EndMap C₁ 0) (f₂ : EndMap C₂ 0) (p q : Nat)
    (u : C₁.obj p) (v : C₂.obj q) :
    tensorEndMap f₁ f₂ (p + q) (tensorEmbed C₁ C₂ p q (u ⊗ₜ[k] v)) =
      tensorEmbed C₁ C₂ p q (f₁ p u ⊗ₜ[k] f₂ q v) := by
  funext j
  change (if h : 0 ≤ j.1 ∧ j.1 ≤ p + q + 0 then _ else 0) = _
  have h1 : 0 ≤ j.1 ∧ j.1 ≤ p + q + 0 := ⟨Nat.zero_le _, by have := j.2; omega⟩
  rw [dif_pos h1]
  simp only [Nat.zero_mul, signPow_zero, one_zsmul, Nat.sub_zero]
  change TensorProduct.map
      ((castObj C₁ (Nat.add_zero j.1)).toLinearMap.comp (f₁ j.1))
      ((castObj C₂ (by omega : p + q - j.1 + 0 = p + q + (0 + 0) - j.1)).toLinearMap.comp (f₂ (p + q - j.1)))
      (if h : j.1 = p then
        TensorProduct.map (castObj C₁ h.symm).toLinearMap
          (castObj C₂ (by omega : q = p + q - j.1)).toLinearMap (u ⊗ₜ[k] v)
      else 0) =
    if h : j.1 = p then
      TensorProduct.map (castObj C₁ h.symm).toLinearMap
        (castObj C₂ (by omega : q = p + q - j.1)).toLinearMap (f₁ p u ⊗ₜ[k] f₂ q v)
    else 0
  split_ifs with hj
  · simp only [TensorProduct.map_tmul, LinearMap.comp_apply, LinearEquiv.coe_coe]
    have hL : ∀ (a : Nat) (ha : p = a),
        castObj C₁ (Nat.add_zero a) (f₁ a (castObj C₁ ha u)) = castObj C₁ ha (f₁ p u) := by
      intro a ha; subst ha; rfl
    have hR : ∀ (b : Nat) (hb : q = b),
        castObj C₂ (by omega : b + 0 = p + q + (0 + 0) - j.1) (f₂ b (castObj C₂ hb v)) =
        castObj C₂ (by omega : q = p + q - j.1) (f₂ q v) := by
      intro b hb; subst hb; rfl
    rw [hL j.1 hj.symm, hR (p + q - j.1) (by omega)]
  · simp

private theorem kunneth_equivariant {k G : Type} [CommRing k] [Group G]
    (C₁ C₂ : NonNegChainComplex k)
    (h₁ : HomotopyCoherentAction k G C₁) (h₂ : HomotopyCoherentAction k G C₂)
    (g : G) (p q : Nat) :
    (inducedHomology ((tensorHCA h₁ h₂).act 0 (fun _ => g)) ((tensorHCA h₁ h₂).act_zero_chainMap _) (p + q)).comp
      (kunnethMap C₁ C₂ p q) =
    (kunnethMap C₁ C₂ p q).comp
      (TensorProduct.map
        (inducedHomology (h₁.act 0 (fun _ => g)) (h₁.act_zero_chainMap _) p)
        (inducedHomology (h₂.act 0 (fun _ => g)) (h₂.act_zero_chainMap _) q)) := by
  apply TensorProduct.ext'
  intro x y
  refine Quotient.inductionOn' x (fun xc => ?_)
  refine Quotient.inductionOn' y (fun yc => ?_)
  change Submodule.Quotient.mk _ = Submodule.Quotient.mk _
  congr 1
  apply Subtype.ext
  change tensorAct h₁ h₂ 0 (fun _ => g) (p + q) (tensorEmbed C₁ C₂ p q (xc.1 ⊗ₜ[k] yc.1)) =
    tensorEmbed C₁ C₂ p q (h₁.act 0 (fun _ => g) p xc.1 ⊗ₜ[k] h₂.act 0 (fun _ => g) q yc.1)
  rw [tensorAct_zero]
  exact tensorEndMap_zero_tensorEmbed C₁ C₂ (h₁.act 0 (fun _ => g)) (h₂.act 0 (fun _ => g)) p q xc.1 yc.1

private theorem homology_strict_action {k G : Type} [CommRing k] [Group G]
    {C : NonNegChainComplex k} (H : HomotopyCoherentAction k G C)
    (g₁ g₂ : G) (m : Nat) :
    inducedHomology (H.act 0 (fun _ => g₁ * g₂)) (H.act_zero_chainMap _) m =
      (inducedHomology (H.act 0 (fun _ => g₁)) (H.act_zero_chainMap _) m).comp
        (inducedHomology (H.act 0 (fun _ => g₂)) (H.act_zero_chainMap _) m) := by
  rw [← inducedHomology_comp]
  let g : Fin 2 → G := fun i => if i.1 = 0 then g₁ else g₂
  have hdiff := H.act_diff 0 g
  simp only [sumFinEnd, Fin.val_zero, signPow_zero, zsmulEnd_one, addEnd_zero_right, castEnd_rfl, Nat.sub_zero] at hdiff
  have hm : mergeTuple 0 g = fun _ => g₁ * g₂ := by
    funext i; simp [mergeTuple, g]
  have hl : leftTuple 0 g = fun _ => g₁ := by
    funext i; simp [leftTuple, g]
  have hr : rightTuple 0 g = fun _ => g₂ := by
    funext i; simp [rightTuple, g]
  rw [hm, hl, hr] at hdiff
  exact inducedHomology_eq_of_diffEnd _ _ _ _ (H.act 1 g) hdiff m

end OMA.P_mo_390211

theorem OMA.solution : type_of% @OMA.S_mo_390211.main := by
  intro k G _ _ C₁ C₂ h₁ h₂
  refine ⟨OMA.P_mo_390211.tensorHCA h₁ h₂,
    OMA.P_mo_390211.tensorAct_zero h₁ h₂,
    OMA.P_mo_390211.tensorAct_one h₁ h₂,
    OMA.P_mo_390211.tensorHCA_normalized h₁ h₂,
    OMA.P_mo_390211.kunneth_equivariant C₁ C₂ h₁ h₂,
    OMA.P_mo_390211.homology_strict_action (OMA.P_mo_390211.tensorHCA h₁ h₂)⟩
