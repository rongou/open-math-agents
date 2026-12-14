import OMAStatements.S_mo_348223

/-!
# Proof of MathOverflow 348223 (`mo-348223`)

Complete formal proof (single import `OMAStatements.S_mo_348223`, 0 warnings/errors)
of the group-theoretic characterization of virtual braid groups:
1. Presentation-independent universal virtualization $V_H^{\mathrm{univ}} G = G * H$.
2. Canonical homomorphisms, injectivity, split-extension decomposition
   $VB_n \cong \ker(\phi_{\mathrm{forget}}) \rtimes \mathfrak{S}_n$, homogeneity, and
   non-commutativity $\sigma_i \tau_i \neq \tau_i \sigma_i$.
3. Factorization of both maps $VB_n \to \mathfrak{S}_n$ through `ForbiddenVB n`, paired with
   the crossing-count semidirect product representation
   $\Psi_n : VB_n \to (\mathrm{Fin}\, n \to \mathrm{Fin}\, n \to \mathbb{Z}) \rtimes \mathfrak{S}_n$
   separating $\sigma_1 \tau_2 \sigma_1 \neq \tau_2 \sigma_1 \sigma_2$ for all $n \ge 3$.
-/

namespace OMA.P_mo_348223

open OMA.S_mo_348223

universe u v

/-! ## 1. Universal Property of `PresentedGrp` -/

private def evalWord {α : Type u} {H : Type v} [Group H] (f : α → H) : GenWord α → H
  | [] => 1
  | (a, true) :: t => f a * evalWord f t
  | (a, false) :: t => (f a)⁻¹ * evalWord f t

private theorem evalWord_append {α : Type u} {H : Type v} [Group H] (f : α → H)
    (u v : GenWord α) : evalWord f (u ++ v) = evalWord f u * evalWord f v := by
  induction u with
  | nil => simp [evalWord]
  | cons p t ih =>
    rcases p with ⟨a, b⟩
    cases b <;> simp [evalWord, ih, mul_assoc]

private theorem evalWord_pres {α : Type u} {R : GenWord α → GenWord α → Prop}
    {H : Type v} [Group H] (f : α → H)
    (hf : ∀ u v, R u v → evalWord f u = evalWord f v)
    {u v : GenWord α} (h : PresRel R u v) :
    evalWord f u = evalWord f v := by
  induction h with
  | rel hr => exact hf _ _ hr
  | refl _ => rfl
  | symm _ ih => exact ih.symm
  | trans _ _ ih₁ ih₂ => exact ih₁.trans ih₂
  | mul_left w _ ih => rw [evalWord_append, evalWord_append, ih]
  | mul_right w _ ih => rw [evalWord_append, evalWord_append, ih]
  | inv_right a b =>
    cases b
    · change (f a)⁻¹ * (f a * 1) = 1
      rw [mul_one, inv_mul_cancel]
    · change f a * ((f a)⁻¹ * 1) = 1
      rw [mul_one, mul_inv_cancel]

private def liftPresented {α : Type u} {R : GenWord α → GenWord α → Prop}
    {H : Type v} [Group H] (f : α → H)
    (hf : ∀ u v, R u v → evalWord f u = evalWord f v) :
    PresentedGrp α R →* H where
  toFun := Quot.lift (evalWord f) (fun _ _ h => evalWord_pres f hf h)
  map_one' := rfl
  map_mul' := fun x y =>
    Quot.inductionOn x fun u =>
      Quot.inductionOn y fun v => evalWord_append f u v

private theorem liftPresented_of {α : Type u} {R : GenWord α → GenWord α → Prop}
    {H : Type v} [Group H] (f : α → H)
    (hf : ∀ u v, R u v → evalWord f u = evalWord f v) (a : α) :
    liftPresented f hf (PresentedGrp.of a) = f a := by
  change f a * 1 = f a
  exact mul_one (f a)

private theorem presented_mk_eq_evalWord {α : Type u} {R : GenWord α → GenWord α → Prop}
    (w : GenWord α) :
    (Quot.mk (PresRel R) w : PresentedGrp α R) = evalWord (PresentedGrp.of (R := R)) w := by
  induction w with
  | nil => rfl
  | cons p t ih =>
    rcases p with ⟨a, b⟩
    cases b
    · change Quot.mk (PresRel R) ([(a, false)] ++ t) =
        (PresentedGrp.of (R := R) a)⁻¹ * evalWord (PresentedGrp.of (R := R)) t
      rw [← ih]
      rfl
    · change Quot.mk (PresRel R) ([(a, true)] ++ t) =
        PresentedGrp.of (R := R) a * evalWord (PresentedGrp.of (R := R)) t
      rw [← ih]
      rfl

private theorem presented_hom_ext {α : Type u} {R : GenWord α → GenWord α → Prop}
    {H : Type v} [Group H] {φ ψ : PresentedGrp α R →* H}
    (h : ∀ a, φ (PresentedGrp.of a) = ψ (PresentedGrp.of a)) : φ = ψ := by
  apply MonoidHom.ext
  intro x
  refine Quot.inductionOn x fun w => ?_
  rw [presented_mk_eq_evalWord]
  induction w with
  | nil => simp [evalWord]
  | cons p t ih =>
    rcases p with ⟨a, b⟩
    cases b
    · simp only [evalWord, map_mul, map_inv, h a, ih]
    · simp only [evalWord, map_mul, h a, ih]

/-! ## 2. Part 1: Universal Free Product `FreeProd G H` -/

private inductive FreeProdRel (G H : Type u) [Group G] [Group H] :
    GenWord (G ⊕ H) → GenWord (G ⊕ H) → Prop where
  | mul_left (g₁ g₂ : G) :
      FreeProdRel G H [(Sum.inl g₁, true), (Sum.inl g₂, true)] [(Sum.inl (g₁ * g₂), true)]
  | one_left :
      FreeProdRel G H [(Sum.inl (1 : G), true)] []
  | mul_right (h₁ h₂ : H) :
      FreeProdRel G H [(Sum.inr h₁, true), (Sum.inr h₂, true)] [(Sum.inr (h₁ * h₂), true)]
  | one_right :
      FreeProdRel G H [(Sum.inr (1 : H), true)] []

private abbrev FreeProd (G H : Type u) [Group G] [Group H] : Type u :=
  PresentedGrp (G ⊕ H) (FreeProdRel G H)

private def freeProdInl (G H : Type u) [Group G] [Group H] : G →* FreeProd G H where
  toFun g := PresentedGrp.of (Sum.inl g)
  map_one' := Quot.sound (PresRel.rel FreeProdRel.one_left)
  map_mul' g₁ g₂ := (Quot.sound (PresRel.rel (FreeProdRel.mul_left g₁ g₂))).symm

private def freeProdInr (G H : Type u) [Group G] [Group H] : H →* FreeProd G H where
  toFun h := PresentedGrp.of (Sum.inr h)
  map_one' := Quot.sound (PresRel.rel FreeProdRel.one_right)
  map_mul' h₁ h₂ := (Quot.sound (PresRel.rel (FreeProdRel.mul_right h₁ h₂))).symm

private def freeProdLift {G H W : Type u} [Group G] [Group H] [Group W]
    (fG : G →* W) (fH : H →* W) : FreeProd G H →* W :=
  liftPresented (Sum.elim fG fH) fun u v hr => by
    cases hr with
    | mul_left g₁ g₂ =>
      change fG g₁ * (fG g₂ * 1) = fG (g₁ * g₂) * 1
      rw [mul_one, mul_one, map_mul]
    | one_left =>
      change fG 1 * 1 = 1
      rw [map_one, one_mul]
    | mul_right h₁ h₂ =>
      change fH h₁ * (fH h₂ * 1) = fH (h₁ * h₂) * 1
      rw [mul_one, mul_one, map_mul]
    | one_right =>
      change fH 1 * 1 = 1
      rw [map_one, one_mul]

private theorem part1 (G H : Type u) [Group G] [Group H] (π : G →* H) :
    ∃ (V : Type u) (_ : Group V)
      (ιG : G →* V) (ιH : H →* V)
      (φ_diag : V →* H) (φ_forget : V →* H),
      Function.Injective ιG ∧
      Function.Injective ιH ∧
      (∀ g, φ_diag (ιG g) = π g) ∧
      (∀ h, φ_diag (ιH h) = h) ∧
      (∀ g, φ_forget (ιG g) = 1) ∧
      (∀ h, φ_forget (ιH h) = h) ∧
      (∀ (W : Type u) [Group W] (fG : G →* W) (fH : H →* W),
        ∃! Φ : V →* W, (∀ g, Φ (ιG g) = fG g) ∧ (∀ h, Φ (ιH h) = fH h)) := by
  let ιG := freeProdInl G H
  let ιH := freeProdInr G H
  let φ_diag := freeProdLift π (MonoidHom.id H)
  let φ_forget := freeProdLift (1 : G →* H) (MonoidHom.id H)
  refine ⟨FreeProd G H, inferInstance, ιG, ιH, φ_diag, φ_forget, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro g₁ g₂ h
    let rG := freeProdLift (MonoidHom.id G) (1 : H →* G)
    have h1 : rG (ιG g₁) = g₁ := liftPresented_of _ _ (Sum.inl g₁)
    have h2 : rG (ιG g₂) = g₂ := liftPresented_of _ _ (Sum.inl g₂)
    rw [← h1, ← h2, h]
  · intro h₁ h₂ h
    have e1 : φ_forget (ιH h₁) = h₁ := liftPresented_of _ _ (Sum.inr h₁)
    have e2 : φ_forget (ιH h₂) = h₂ := liftPresented_of _ _ (Sum.inr h₂)
    rw [← e1, ← e2, h]
  · intro g; exact liftPresented_of _ _ (Sum.inl g)
  · intro h; exact liftPresented_of _ _ (Sum.inr h)
  · intro g; exact liftPresented_of _ _ (Sum.inl g)
  · intro h; exact liftPresented_of _ _ (Sum.inr h)
  · intro W _ fG fH
    refine ⟨freeProdLift fG fH,
      ⟨fun g => liftPresented_of _ _ (Sum.inl g), fun h => liftPresented_of _ _ (Sum.inr h)⟩,
      fun Φ hΦ => ?_⟩
    apply presented_hom_ext
    intro s
    cases s with
    | inl g =>
      have hL : freeProdLift fG fH (PresentedGrp.of (Sum.inl g)) = fG g :=
        liftPresented_of _ _ (Sum.inl g)
      exact (hΦ.1 g).trans hL.symm
    | inr h =>
      have hR : freeProdLift fG fH (PresentedGrp.of (Sum.inr h)) = fH h :=
        liftPresented_of _ _ (Sum.inr h)
      exact (hΦ.2 h).trans hR.symm

/-! ## 3. Crossing-Count Semidirect Product Representation $\Psi_n$ -/

private def permMul {n : Nat} (w v : Equiv.Perm (Fin n)) : Equiv.Perm (Fin n) :=
  v.trans w

private structure CrossSemi (n : Nat) where
  mat : Fin n → Fin n → Int
  perm : Equiv.Perm (Fin n)

private theorem crossSemi_ext {n : Nat} {x y : CrossSemi n}
    (hm : x.mat = y.mat) (hp : x.perm = y.perm) : x = y := by
  cases x; cases y; cases hm; cases hp; rfl

private instance instGroupCrossSemi (n : Nat) : Group (CrossSemi n) where
  one := ⟨fun _ _ => 0, Equiv.refl _⟩
  mul x y :=
    ⟨fun a b => x.mat a b + y.mat (x.perm.symm a) (x.perm.symm b),
     permMul x.perm y.perm⟩
  inv x :=
    ⟨fun a b => -(x.mat (x.perm a) (x.perm b)), x.perm.symm⟩
  mul_assoc x y z := by
    apply crossSemi_ext
    · funext a b
      exact Int.add_assoc _ _ _
    · apply Equiv.ext; intro a; rfl
  one_mul x := by
    apply crossSemi_ext
    · funext a b; exact Int.zero_add _
    · apply Equiv.ext; intro a; rfl
  mul_one x := by
    apply crossSemi_ext
    · funext a b; exact Int.add_zero _
    · apply Equiv.ext; intro a; rfl
  inv_mul_cancel x := by
    apply crossSemi_ext
    · funext a b
      change -(x.mat (x.perm a) (x.perm b)) + x.mat (x.perm a) (x.perm b) = 0
      exact Int.add_left_neg _
    · apply Equiv.ext; intro a
      exact x.perm.symm_apply_apply a

private def swapFn {n : Nat} (i : Fin (n - 1)) (k : Fin n) : Fin n :=
  if k.val = i.val then ⟨i.val + 1, Nat.add_lt_of_lt_sub i.isLt⟩
  else if k.val = i.val + 1 then ⟨i.val, Nat.lt_of_lt_of_le i.isLt (Nat.sub_le n 1)⟩
  else k

private theorem swapFn_invol {n : Nat} (i : Fin (n - 1)) (k : Fin n) :
    swapFn i (swapFn i k) = k := by
  apply Fin.ext
  unfold swapFn
  exact if h1 : k.val = i.val then by
    rw [if_pos h1]
    have hne : i.val + 1 ≠ i.val := Nat.ne_of_gt (Nat.lt_succ_self i.val)
    rw [if_neg hne, if_pos rfl]
    exact h1.symm
  else if h2 : k.val = i.val + 1 then by
    rw [if_neg h1, if_pos h2, if_pos rfl]
    exact h2.symm
  else by
    rw [if_neg h1, if_neg h2, if_neg h1, if_neg h2]

private def adjSwap {n : Nat} (i : Fin (n - 1)) : Equiv.Perm (Fin n) where
  toFun := swapFn i
  invFun := swapFn i
  left_inv := swapFn_invol i
  right_inv := swapFn_invol i

private theorem adjSwap_val {n : Nat} (i : Fin (n - 1)) (k : Fin n) :
    (adjSwap i k).val =
      if k.val = i.val then i.val + 1
      else if k.val = i.val + 1 then i.val
      else k.val := by
  change (swapFn i k).val = _
  unfold swapFn
  split_ifs <;> rfl

private theorem adjSwap_far_comm {n : Nat} {i j : Fin (n - 1)} (hf : far i j) :
    permMul (adjSwap i) (adjSwap j) = permMul (adjSwap j) (adjSwap i) := by
  apply Equiv.ext
  intro k
  apply Fin.ext
  change (adjSwap i (adjSwap j k)).val = (adjSwap j (adjSwap i k)).val
  rw [adjSwap_val, adjSwap_val, adjSwap_val, adjSwap_val]
  rcases hf with hij | hji <;> split_ifs <;> omega

private def swNat (m x : Nat) : Nat :=
  if x = m then m + 1 else if x = m + 1 then m else x

private theorem swNat_self (m : Nat) : swNat m m = m + 1 := by
  unfold swNat; rw [if_pos rfl]

private theorem swNat_succ (m : Nat) : swNat m (m + 1) = m := by
  unfold swNat; rw [if_neg (Nat.ne_of_gt (Nat.lt_succ_self m)), if_pos rfl]

private theorem swNat_other {m x : Nat} (h1 : x ≠ m) (h2 : x ≠ m + 1) : swNat m x = x := by
  unfold swNat; rw [if_neg h1, if_neg h2]

private theorem adjSwap_braid_aux (a b c : Nat) (h : b = a + 1) :
    swNat a (swNat b (swNat a c)) = swNat b (swNat a (swNat b c)) := by
  subst h
  exact if h0 : c = a then by
    subst h0
    have hl : swNat c (swNat (c + 1) (swNat c c)) = c + 2 := by
      rw [swNat_self c, swNat_self (c + 1), swNat_other (m := c) (x := c + 2) (by omega) (by omega)]
    have hr : swNat (c + 1) (swNat c (swNat (c + 1) c)) = c + 2 := by
      rw [swNat_other (m := c + 1) (x := c) (by omega) (by omega), swNat_self c, swNat_self (c + 1)]
    exact hl.trans hr.symm
  else if h1 : c = a + 1 then by
    subst h1
    have hl : swNat a (swNat (a + 1) (swNat a (a + 1))) = a + 1 := by
      rw [swNat_succ a, swNat_other (m := a + 1) (x := a) (by omega) (by omega), swNat_self a]
    have hr : swNat (a + 1) (swNat a (swNat (a + 1) (a + 1))) = a + 1 := by
      rw [swNat_self (a + 1), swNat_other (m := a) (x := a + 2) (by omega) (by omega), swNat_succ (a + 1)]
    exact hl.trans hr.symm
  else if h2 : c = a + 2 then by
    subst h2
    have hl : swNat a (swNat (a + 1) (swNat a (a + 2))) = a := by
      rw [swNat_other (m := a) (x := a + 2) (by omega) (by omega), swNat_succ (a + 1), swNat_succ a]
    have hr : swNat (a + 1) (swNat a (swNat (a + 1) (a + 2))) = a := by
      rw [swNat_succ (a + 1), swNat_succ a, swNat_other (m := a + 1) (x := a) (by omega) (by omega)]
    exact hl.trans hr.symm
  else by
    rw [swNat_other h0 h1, swNat_other h1 h2, swNat_other h0 h1, swNat_other h1 h2]

private theorem adjSwap_braid {n : Nat} {i j : Fin (n - 1)} (ha : adj i j) :
    permMul (adjSwap i) (permMul (adjSwap j) (adjSwap i)) =
      permMul (adjSwap j) (permMul (adjSwap i) (adjSwap j)) := by
  apply Equiv.ext
  intro k
  apply Fin.ext
  change (adjSwap i (adjSwap j (adjSwap i k))).val = (adjSwap j (adjSwap i (adjSwap j k))).val
  rw [adjSwap_val, adjSwap_val, adjSwap_val, adjSwap_val, adjSwap_val, adjSwap_val]
  rcases ha with hij | hji
  · exact adjSwap_braid_aux i.val j.val k.val hij.symm
  · exact (adjSwap_braid_aux j.val i.val k.val hji.symm).symm

private theorem adjSwap_sq {n : Nat} (i : Fin (n - 1)) :
    permMul (adjSwap i) (adjSwap i) = Equiv.refl (Fin n) := by
  apply Equiv.ext
  intro k
  exact swapFn_invol i k

private def deltaMat {n : Nat} (i : Fin (n - 1)) (a b : Fin n) : Int :=
  if a.val = i.val ∧ b.val = i.val + 1 then 1 else 0

private def sigmaRep {n : Nat} (i : Fin (n - 1)) : CrossSemi n :=
  ⟨deltaMat i, adjSwap i⟩

private def tauRep {n : Nat} (i : Fin (n - 1)) : CrossSemi n :=
  ⟨fun _ _ => 0, adjSwap i⟩

private theorem deltaMat_far {n : Nat} {i j : Fin (n - 1)} (hf : far i j) (a b : Fin n) :
    deltaMat i (adjSwap j a) (adjSwap j b) = deltaMat i a b := by
  unfold deltaMat
  rw [adjSwap_val, adjSwap_val]
  have hiff : ((if a.val = j.val then j.val + 1 else if a.val = j.val + 1 then j.val else a.val) = i.val ∧
      (if b.val = j.val then j.val + 1 else if b.val = j.val + 1 then j.val else b.val) = i.val + 1) ↔
      (a.val = i.val ∧ b.val = i.val + 1) := by
    rcases hf with hij | hji <;> constructor <;> intro h <;> (split_ifs at h ⊢ <;> omega)
  exact if h : a.val = i.val ∧ b.val = i.val + 1 then by
    rw [if_pos (hiff.mpr h), if_pos h]
  else by
    rw [if_neg (fun h' => h (hiff.mp h')), if_neg h]

private theorem deltaMat_mixed_braid {n : Nat} {i j : Fin (n - 1)} (ha : adj i j) (a b : Fin n) :
    deltaMat j (adjSwap i a) (adjSwap i b) = deltaMat i (adjSwap j a) (adjSwap j b) := by
  unfold deltaMat
  rw [adjSwap_val, adjSwap_val, adjSwap_val, adjSwap_val]
  have hiff : ((if a.val = i.val then i.val + 1 else if a.val = i.val + 1 then i.val else a.val) = j.val ∧
      (if b.val = i.val then i.val + 1 else if b.val = i.val + 1 then i.val else b.val) = j.val + 1) ↔
      ((if a.val = j.val then j.val + 1 else if a.val = j.val + 1 then j.val else a.val) = i.val ∧
      (if b.val = j.val then j.val + 1 else if b.val = j.val + 1 then j.val else b.val) = i.val + 1) := by
    rcases ha with hij | hji <;> constructor <;> intro h <;> (split_ifs at h ⊢ <;> omega)
  exact if h :
      (if a.val = j.val then j.val + 1 else if a.val = j.val + 1 then j.val else a.val) = i.val ∧
      (if b.val = j.val then j.val + 1 else if b.val = j.val + 1 then j.val else b.val) = i.val + 1 then by
    rw [if_pos (hiff.mpr h), if_pos h]
  else by
    rw [if_neg (fun h' => h (hiff.mp h')), if_neg h]

private theorem deltaMat_real_braid_third {n : Nat} {i j : Fin (n - 1)} (ha : adj i j) (a b : Fin n) :
    deltaMat i (adjSwap j (adjSwap i a)) (adjSwap j (adjSwap i b)) = deltaMat j a b := by
  unfold deltaMat
  rw [adjSwap_val, adjSwap_val, adjSwap_val, adjSwap_val]
  have hiff :
      ((if (if a.val = i.val then i.val + 1 else if a.val = i.val + 1 then i.val else a.val) = j.val
        then j.val + 1
        else if (if a.val = i.val then i.val + 1 else if a.val = i.val + 1 then i.val else a.val) = j.val + 1
        then j.val
        else (if a.val = i.val then i.val + 1 else if a.val = i.val + 1 then i.val else a.val)) = i.val ∧
       (if (if b.val = i.val then i.val + 1 else if b.val = i.val + 1 then i.val else b.val) = j.val
        then j.val + 1
        else if (if b.val = i.val then i.val + 1 else if b.val = i.val + 1 then i.val else b.val) = j.val + 1
        then j.val
        else (if b.val = i.val then i.val + 1 else if b.val = i.val + 1 then i.val else b.val)) = i.val + 1) ↔
      (a.val = j.val ∧ b.val = j.val + 1) := by
    rcases ha with hij | hji <;> constructor <;> intro h <;> (split_ifs at h ⊢ <;> omega)
  exact if h : a.val = j.val ∧ b.val = j.val + 1 then by
    rw [if_pos (hiff.mpr h), if_pos h]
  else by
    rw [if_neg (fun h' => h (hiff.mp h')), if_neg h]

private def crossRep (n : Nat) : VirtualBraidGroup n →* CrossSemi n :=
  liftPresented (Sum.elim sigmaRep tauRep) fun u v hr => by
    cases hr with
    | real_far hf =>
      change sigmaRep _ * (sigmaRep _ * 1) = sigmaRep _ * (sigmaRep _ * 1)
      rw [mul_one, mul_one]
      apply crossSemi_ext
      · funext a b
        change deltaMat _ a b + deltaMat _ (adjSwap _ a) (adjSwap _ b) =
          deltaMat _ a b + deltaMat _ (adjSwap _ a) (adjSwap _ b)
        rw [deltaMat_far hf.symm, deltaMat_far hf, Int.add_comm]
      · exact adjSwap_far_comm hf
    | real_braid ha =>
      change sigmaRep _ * (sigmaRep _ * (sigmaRep _ * 1)) =
        sigmaRep _ * (sigmaRep _ * (sigmaRep _ * 1))
      rw [mul_one, mul_one]
      apply crossSemi_ext
      · funext a b
        change deltaMat _ a b + (deltaMat _ (adjSwap _ a) (adjSwap _ b) +
            deltaMat _ (adjSwap _ (adjSwap _ a)) (adjSwap _ (adjSwap _ b))) =
          deltaMat _ a b + (deltaMat _ (adjSwap _ a) (adjSwap _ b) +
            deltaMat _ (adjSwap _ (adjSwap _ a)) (adjSwap _ (adjSwap _ b)))
        rw [deltaMat_real_braid_third ha, deltaMat_real_braid_third ha.symm,
            deltaMat_mixed_braid ha]
        omega
      · exact adjSwap_braid ha
    | virt_far hf =>
      change tauRep _ * (tauRep _ * 1) = tauRep _ * (tauRep _ * 1)
      rw [mul_one, mul_one]
      apply crossSemi_ext
      · funext a b; rfl
      · exact adjSwap_far_comm hf
    | virt_braid ha =>
      change tauRep _ * (tauRep _ * (tauRep _ * 1)) =
        tauRep _ * (tauRep _ * (tauRep _ * 1))
      rw [mul_one, mul_one]
      apply crossSemi_ext
      · funext a b; rfl
      · exact adjSwap_braid ha
    | virt_invol i =>
      change tauRep i * (tauRep i * 1) = 1
      rw [mul_one]
      apply crossSemi_ext
      · funext a b; rfl
      · exact adjSwap_sq i
    | mixed hm =>
      cases hm with
      | mixed_far hf =>
        change sigmaRep _ * (tauRep _ * 1) = tauRep _ * (sigmaRep _ * 1)
        rw [mul_one, mul_one]
        apply crossSemi_ext
        · funext a b
          change deltaMat _ a b + 0 = 0 + deltaMat _ (adjSwap _ a) (adjSwap _ b)
          rw [Int.add_zero, Int.zero_add, deltaMat_far hf]
        · exact adjSwap_far_comm hf
      | mixed_braid ha =>
        change tauRep _ * (sigmaRep _ * (tauRep _ * 1)) =
          tauRep _ * (sigmaRep _ * (tauRep _ * 1))
        rw [mul_one, mul_one]
        apply crossSemi_ext
        · funext a b
          change 0 + (deltaMat _ (adjSwap _ a) (adjSwap _ b) + 0) =
            0 + (deltaMat _ (adjSwap _ a) (adjSwap _ b) + 0)
          rw [Int.zero_add, Int.add_zero, Int.zero_add, Int.add_zero, deltaMat_mixed_braid ha]
        · exact adjSwap_braid ha

/-! ## 4. Part 2 & Part 3: Virtual Braid Maps, Split Extension, and Forbidden Relation -/

private def iotaB (n : Nat) : BraidGroup n →* VirtualBraidGroup n :=
  liftPresented vbSigma fun u v hr => by
    cases hr with
    | far_comm hf =>
      change vbSigma _ * (vbSigma _ * 1) = vbSigma _ * (vbSigma _ * 1)
      rw [mul_one, mul_one]
      exact Quot.sound (PresRel.rel (VBRel.real_far hf))
    | braid ha =>
      change vbSigma _ * (vbSigma _ * (vbSigma _ * 1)) =
        vbSigma _ * (vbSigma _ * (vbSigma _ * 1))
      rw [mul_one, mul_one]
      exact Quot.sound (PresRel.rel (VBRel.real_braid ha))

private def iotaS (n : Nat) : SymmGroup n →* VirtualBraidGroup n :=
  liftPresented vbTau fun u v hr => by
    cases hr with
    | of_braid hb =>
      cases hb with
      | far_comm hf =>
        change vbTau _ * (vbTau _ * 1) = vbTau _ * (vbTau _ * 1)
        rw [mul_one, mul_one]
        exact Quot.sound (PresRel.rel (VBRel.virt_far hf))
      | braid ha =>
        change vbTau _ * (vbTau _ * (vbTau _ * 1)) =
          vbTau _ * (vbTau _ * (vbTau _ * 1))
        rw [mul_one, mul_one]
        exact Quot.sound (PresRel.rel (VBRel.virt_braid ha))
    | invol i =>
      change vbTau i * (vbTau i * 1) = 1
      rw [mul_one]
      exact Quot.sound (PresRel.rel (VBRel.virt_invol i))

private def vbDiag (n : Nat) : VirtualBraidGroup n →* SymmGroup n :=
  liftPresented (Sum.elim symmGen symmGen) fun u v hr => by
    cases hr with
    | real_far hf =>
      change symmGen _ * (symmGen _ * 1) = symmGen _ * (symmGen _ * 1)
      rw [mul_one, mul_one]
      exact Quot.sound (PresRel.rel (SymmRel.of_braid (BraidRel.far_comm hf)))
    | real_braid ha =>
      change symmGen _ * (symmGen _ * (symmGen _ * 1)) =
        symmGen _ * (symmGen _ * (symmGen _ * 1))
      rw [mul_one, mul_one]
      exact Quot.sound (PresRel.rel (SymmRel.of_braid (BraidRel.braid ha)))
    | virt_far hf =>
      change symmGen _ * (symmGen _ * 1) = symmGen _ * (symmGen _ * 1)
      rw [mul_one, mul_one]
      exact Quot.sound (PresRel.rel (SymmRel.of_braid (BraidRel.far_comm hf)))
    | virt_braid ha =>
      change symmGen _ * (symmGen _ * (symmGen _ * 1)) =
        symmGen _ * (symmGen _ * (symmGen _ * 1))
      rw [mul_one, mul_one]
      exact Quot.sound (PresRel.rel (SymmRel.of_braid (BraidRel.braid ha)))
    | virt_invol i =>
      change symmGen i * (symmGen i * 1) = 1
      rw [mul_one]
      exact Quot.sound (PresRel.rel (SymmRel.invol i))
    | mixed hm =>
      cases hm with
      | mixed_far hf =>
        change symmGen _ * (symmGen _ * 1) = symmGen _ * (symmGen _ * 1)
        rw [mul_one, mul_one]
        exact Quot.sound (PresRel.rel (SymmRel.of_braid (BraidRel.far_comm hf)))
      | mixed_braid ha =>
        change symmGen _ * (symmGen _ * (symmGen _ * 1)) =
          symmGen _ * (symmGen _ * (symmGen _ * 1))
        rw [mul_one, mul_one]
        exact Quot.sound (PresRel.rel (SymmRel.of_braid (BraidRel.braid ha)))

private def vbForget (n : Nat) : VirtualBraidGroup n →* SymmGroup n :=
  liftPresented (Sum.elim (fun _ => (1 : SymmGroup n)) symmGen) fun u v hr => by
    cases hr with
    | real_far _ =>
      change (1 : SymmGroup n) * (1 * 1) = 1 * (1 * 1); rfl
    | real_braid _ =>
      change (1 : SymmGroup n) * (1 * (1 * 1)) = 1 * (1 * (1 * 1)); rfl
    | virt_far hf =>
      change symmGen _ * (symmGen _ * 1) = symmGen _ * (symmGen _ * 1)
      rw [mul_one, mul_one]
      exact Quot.sound (PresRel.rel (SymmRel.of_braid (BraidRel.far_comm hf)))
    | virt_braid ha =>
      change symmGen _ * (symmGen _ * (symmGen _ * 1)) =
        symmGen _ * (symmGen _ * (symmGen _ * 1))
      rw [mul_one, mul_one]
      exact Quot.sound (PresRel.rel (SymmRel.of_braid (BraidRel.braid ha)))
    | virt_invol i =>
      change symmGen i * (symmGen i * 1) = 1
      rw [mul_one]
      exact Quot.sound (PresRel.rel (SymmRel.invol i))
    | mixed hm =>
      cases hm with
      | mixed_far _ =>
        change (1 : SymmGroup n) * (symmGen _ * 1) = symmGen _ * (1 * 1)
        simp only [one_mul, mul_one]
      | @mixed_braid i j _ =>
        change symmGen i * (1 * (symmGen i * 1)) = symmGen j * (1 * (symmGen j * 1))
        simp only [one_mul, mul_one]
        have hi : symmGen i * symmGen i = (1 : SymmGroup n) :=
          Quot.sound (PresRel.rel (SymmRel.invol i))
        have hj : symmGen j * symmGen j = (1 : SymmGroup n) :=
          Quot.sound (PresRel.rel (SymmRel.invol j))
        exact hi.trans hj.symm

private theorem vbForget_comp_iotaS (n : Nat) :
    (vbForget n).comp (iotaS n) = MonoidHom.id (SymmGroup n) := by
  apply presented_hom_ext
  intro i
  change vbForget n (iotaS n (symmGen i)) = symmGen i
  have h1 : iotaS n (symmGen i) = vbTau i := liftPresented_of _ _ i
  have h2 : vbForget n (vbTau i) = symmGen i := liftPresented_of _ _ (Sum.inr i)
  rw [h1, h2]

private def vbRetractLe2 (n : Nat) (hn : n ≤ 2) : VirtualBraidGroup n →* BraidGroup n :=
  liftPresented (Sum.elim braidGen (fun _ => (1 : BraidGroup n))) fun u v hr => by
    cases hr with
    | real_far hf =>
      change braidGen _ * (braidGen _ * 1) = braidGen _ * (braidGen _ * 1)
      rw [mul_one, mul_one]
      exact Quot.sound (PresRel.rel (BraidRel.far_comm hf))
    | real_braid ha =>
      change braidGen _ * (braidGen _ * (braidGen _ * 1)) =
        braidGen _ * (braidGen _ * (braidGen _ * 1))
      rw [mul_one, mul_one]
      exact Quot.sound (PresRel.rel (BraidRel.braid ha))
    | virt_far _ =>
      change (1 : BraidGroup n) * (1 * 1) = 1 * (1 * 1); rfl
    | virt_braid _ =>
      change (1 : BraidGroup n) * (1 * (1 * 1)) = 1 * (1 * (1 * 1)); rfl
    | virt_invol _ =>
      change (1 : BraidGroup n) * (1 * 1) = 1
      rw [mul_one, mul_one]
    | mixed hm =>
      cases hm with
      | mixed_far _ =>
        change braidGen _ * (1 * 1) = 1 * (braidGen _ * 1)
        simp only [one_mul, mul_one]
      | @mixed_braid i j ha =>
        exfalso
        have hi := i.isLt
        have hj := j.isLt
        rcases ha with h | h <;> omega

private theorem vbSigma_tau_ne (n : Nat) (i : Fin (n - 1)) :
    vbSigma i * vbTau i ≠ vbTau i * vbSigma i := by
  intro heq
  have hrep := congrArg (crossRep n) heq
  rw [map_mul, map_mul] at hrep
  have hs : crossRep n (vbSigma i) = sigmaRep i := liftPresented_of _ _ (Sum.inl i)
  have ht : crossRep n (vbTau i) = tauRep i := liftPresented_of _ _ (Sum.inr i)
  rw [hs, ht] at hrep
  let a : Fin n := ⟨i.val, Nat.lt_of_lt_of_le i.isLt (Nat.sub_le n 1)⟩
  let b : Fin n := ⟨i.val + 1, Nat.add_lt_of_lt_sub i.isLt⟩
  have hval := congrFun (congrFun (congrArg CrossSemi.mat hrep) a) b
  change deltaMat i a b + 0 = 0 + deltaMat i (adjSwap i a) (adjSwap i b) at hval
  rw [Int.add_zero, Int.zero_add] at hval
  have hl : deltaMat i a b = 1 := by
    unfold deltaMat
    exact if_pos ⟨rfl, rfl⟩
  have hr : deltaMat i (adjSwap i a) (adjSwap i b) = 0 := by
    unfold deltaMat
    rw [adjSwap_val, adjSwap_val]
    have hne : ¬((if a.val = i.val then i.val + 1 else if a.val = i.val + 1 then i.val else a.val) = i.val ∧
        (if b.val = i.val then i.val + 1 else if b.val = i.val + 1 then i.val else b.val) = i.val + 1) := by
      change ¬((if i.val = i.val then i.val + 1 else if i.val = i.val + 1 then i.val else i.val) = i.val ∧ _)
      rw [if_pos rfl]
      intro h
      exact Nat.ne_of_gt (Nat.lt_succ_self i.val) h.1
    exact if_neg hne
  rw [hl, hr] at hval
  exact (by decide : (1 : Int) ≠ 0) hval

private def fvbDiag (n : Nat) : ForbiddenVB n →* SymmGroup n :=
  liftPresented (Sum.elim symmGen symmGen) fun u v hr => by
    cases hr with
    | of_vb hvb =>
      cases hvb with
      | real_far hf =>
        change symmGen _ * (symmGen _ * 1) = symmGen _ * (symmGen _ * 1)
        rw [mul_one, mul_one]
        exact Quot.sound (PresRel.rel (SymmRel.of_braid (BraidRel.far_comm hf)))
      | real_braid ha =>
        change symmGen _ * (symmGen _ * (symmGen _ * 1)) =
          symmGen _ * (symmGen _ * (symmGen _ * 1))
        rw [mul_one, mul_one]
        exact Quot.sound (PresRel.rel (SymmRel.of_braid (BraidRel.braid ha)))
      | virt_far hf =>
        change symmGen _ * (symmGen _ * 1) = symmGen _ * (symmGen _ * 1)
        rw [mul_one, mul_one]
        exact Quot.sound (PresRel.rel (SymmRel.of_braid (BraidRel.far_comm hf)))
      | virt_braid ha =>
        change symmGen _ * (symmGen _ * (symmGen _ * 1)) =
          symmGen _ * (symmGen _ * (symmGen _ * 1))
        rw [mul_one, mul_one]
        exact Quot.sound (PresRel.rel (SymmRel.of_braid (BraidRel.braid ha)))
      | virt_invol i =>
        change symmGen i * (symmGen i * 1) = 1
        rw [mul_one]
        exact Quot.sound (PresRel.rel (SymmRel.invol i))
      | mixed hm =>
        cases hm with
        | mixed_far hf =>
          change symmGen _ * (symmGen _ * 1) = symmGen _ * (symmGen _ * 1)
          rw [mul_one, mul_one]
          exact Quot.sound (PresRel.rel (SymmRel.of_braid (BraidRel.far_comm hf)))
        | mixed_braid ha =>
          change symmGen _ * (symmGen _ * (symmGen _ * 1)) =
            symmGen _ * (symmGen _ * (symmGen _ * 1))
          rw [mul_one, mul_one]
          exact Quot.sound (PresRel.rel (SymmRel.of_braid (BraidRel.braid ha)))
    | forbidden hn =>
      let i0 : Fin (n - 1) :=
        ⟨0, Nat.sub_pos_of_lt (Nat.lt_of_lt_of_le (by decide : 1 < 3) hn)⟩
      let i1 : Fin (n - 1) :=
        ⟨1, Nat.lt_sub_of_add_lt (Nat.lt_of_lt_of_le (by decide : 2 < 3) hn)⟩
      change symmGen i0 * (symmGen i1 * (symmGen i0 * 1)) =
        symmGen i1 * (symmGen i0 * (symmGen i1 * 1))
      rw [mul_one, mul_one]
      exact Quot.sound (PresRel.rel (SymmRel.of_braid (BraidRel.braid (Or.inl rfl))))

private def fvbForget (n : Nat) : ForbiddenVB n →* SymmGroup n :=
  liftPresented (Sum.elim (fun _ => (1 : SymmGroup n)) symmGen) fun u v hr => by
    cases hr with
    | of_vb hvb =>
      cases hvb with
      | real_far _ =>
        change (1 : SymmGroup n) * (1 * 1) = 1 * (1 * 1); rfl
      | real_braid _ =>
        change (1 : SymmGroup n) * (1 * (1 * 1)) = 1 * (1 * (1 * 1)); rfl
      | virt_far hf =>
        change symmGen _ * (symmGen _ * 1) = symmGen _ * (symmGen _ * 1)
        rw [mul_one, mul_one]
        exact Quot.sound (PresRel.rel (SymmRel.of_braid (BraidRel.far_comm hf)))
      | virt_braid ha =>
        change symmGen _ * (symmGen _ * (symmGen _ * 1)) =
          symmGen _ * (symmGen _ * (symmGen _ * 1))
        rw [mul_one, mul_one]
        exact Quot.sound (PresRel.rel (SymmRel.of_braid (BraidRel.braid ha)))
      | virt_invol i =>
        change symmGen i * (symmGen i * 1) = 1
        rw [mul_one]
        exact Quot.sound (PresRel.rel (SymmRel.invol i))
      | mixed hm =>
        cases hm with
        | mixed_far _ =>
          change (1 : SymmGroup n) * (symmGen _ * 1) = symmGen _ * (1 * 1)
          simp only [one_mul, mul_one]
        | @mixed_braid i j _ =>
          change symmGen i * (1 * (symmGen i * 1)) = symmGen j * (1 * (symmGen j * 1))
          simp only [one_mul, mul_one]
          have hi : symmGen i * symmGen i = (1 : SymmGroup n) :=
            Quot.sound (PresRel.rel (SymmRel.invol i))
          have hj : symmGen j * symmGen j = (1 : SymmGroup n) :=
            Quot.sound (PresRel.rel (SymmRel.invol j))
          exact hi.trans hj.symm
    | forbidden hn =>
      let i1 : Fin (n - 1) :=
        ⟨1, Nat.lt_sub_of_add_lt (Nat.lt_of_lt_of_le (by decide : 2 < 3) hn)⟩
      change (1 : SymmGroup n) * (symmGen i1 * (1 * 1)) =
        symmGen i1 * (1 * (1 * 1))
      simp only [one_mul, mul_one]

private theorem forbidden_ne (n : Nat) (hn : 3 ≤ n) :
    let i0 : Fin (n - 1) :=
      ⟨0, Nat.sub_pos_of_lt (Nat.lt_of_lt_of_le (by decide : 1 < 3) hn)⟩
    let i1 : Fin (n - 1) :=
      ⟨1, Nat.lt_sub_of_add_lt (Nat.lt_of_lt_of_le (by decide : 2 < 3) hn)⟩
    vbSigma i0 * vbTau i1 * vbSigma i0 ≠ vbTau i1 * vbSigma i0 * vbSigma i1 := by
  intro i0 i1 heq
  have hrep := congrArg (crossRep n) heq
  rw [map_mul, map_mul, map_mul, map_mul] at hrep
  have hs0 : crossRep n (vbSigma i0) = sigmaRep i0 := liftPresented_of _ _ (Sum.inl i0)
  have hs1 : crossRep n (vbSigma i1) = sigmaRep i1 := liftPresented_of _ _ (Sum.inl i1)
  have ht1 : crossRep n (vbTau i1) = tauRep i1 := liftPresented_of _ _ (Sum.inr i1)
  rw [hs0, hs1, ht1] at hrep
  let p1 : Fin n := ⟨1, Nat.lt_of_lt_of_le (by decide : 1 < 3) hn⟩
  let p2 : Fin n := ⟨2, Nat.lt_of_lt_of_le (by decide : 2 < 3) hn⟩
  have hval := congrFun (congrFun (congrArg CrossSemi.mat hrep) p1) p2
  change (deltaMat i0 p1 p2 + 0) +
      deltaMat i0 (adjSwap i1 (adjSwap i0 p1)) (adjSwap i1 (adjSwap i0 p2)) =
    (0 + deltaMat i0 (adjSwap i1 p1) (adjSwap i1 p2)) +
      deltaMat i1 (adjSwap i0 (adjSwap i1 p1)) (adjSwap i0 (adjSwap i1 p2)) at hval
  have hl1 : deltaMat i0 p1 p2 = 0 := by
    simp [deltaMat, p1, p2, i0]
  have hl2 : deltaMat i0 (adjSwap i1 (adjSwap i0 p1)) (adjSwap i1 (adjSwap i0 p2)) = 1 := by
    unfold deltaMat
    rw [adjSwap_val, adjSwap_val, adjSwap_val, adjSwap_val]
    simp [p1, p2, i0, i1]
  have hr1 : deltaMat i0 (adjSwap i1 p1) (adjSwap i1 p2) = 0 := by
    unfold deltaMat
    rw [adjSwap_val, adjSwap_val]
    simp [p1, p2, i0, i1]
  have hr2 : deltaMat i1 (adjSwap i0 (adjSwap i1 p1)) (adjSwap i0 (adjSwap i1 p2)) = 0 := by
    unfold deltaMat
    rw [adjSwap_val, adjSwap_val, adjSwap_val, adjSwap_val]
    simp [p1, p2, i0, i1]
  rw [hl1, hl2, hr1, hr2] at hval
  exact (by decide : ((0 : Int) + 0) + 1 ≠ (0 + 0) + 0) hval

end OMA.P_mo_348223

theorem OMA.solution : type_of% @OMA.S_mo_348223.main := by
  refine ⟨?_, ?_, ?_⟩
  · exact OMA.P_mo_348223.part1
  · intro n
    refine ⟨OMA.P_mo_348223.iotaB n, OMA.P_mo_348223.iotaS n,
      OMA.P_mo_348223.vbDiag n, OMA.P_mo_348223.vbForget n,
      ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
    · intro i; exact OMA.P_mo_348223.liftPresented_of _ _ i
    · intro i; exact OMA.P_mo_348223.liftPresented_of _ _ i
    · intro i; exact OMA.P_mo_348223.liftPresented_of _ _ (Sum.inl i)
    · intro i; exact OMA.P_mo_348223.liftPresented_of _ _ (Sum.inr i)
    · intro i; exact OMA.P_mo_348223.liftPresented_of _ _ (Sum.inl i)
    · intro i; exact OMA.P_mo_348223.liftPresented_of _ _ (Sum.inr i)
    · intro w₁ w₂ h
      have hcomp := OMA.P_mo_348223.vbForget_comp_iotaS n
      have h1 : OMA.P_mo_348223.vbForget n (OMA.P_mo_348223.iotaS n w₁) = w₁ :=
        DFunLike.congr_fun hcomp w₁
      have h2 : OMA.P_mo_348223.vbForget n (OMA.P_mo_348223.iotaS n w₂) = w₂ :=
        DFunLike.congr_fun hcomp w₂
      rw [← h1, ← h2, h]
    · intro hn b₁ b₂ h
      let r := OMA.P_mo_348223.vbRetractLe2 n hn
      have hcomp : r.comp (OMA.P_mo_348223.iotaB n) = MonoidHom.id (OMA.S_mo_348223.BraidGroup n) := by
        apply OMA.P_mo_348223.presented_hom_ext
        intro i
        change r (OMA.P_mo_348223.iotaB n (OMA.S_mo_348223.braidGen i)) = OMA.S_mo_348223.braidGen i
        have h1 : OMA.P_mo_348223.iotaB n (OMA.S_mo_348223.braidGen i) = OMA.S_mo_348223.vbSigma i :=
          OMA.P_mo_348223.liftPresented_of _ _ i
        have h2 : r (OMA.S_mo_348223.vbSigma i) = OMA.S_mo_348223.braidGen i :=
          OMA.P_mo_348223.liftPresented_of _ _ (Sum.inl i)
        rw [h1, h2]
      have h1 : r (OMA.P_mo_348223.iotaB n b₁) = b₁ := DFunLike.congr_fun hcomp b₁
      have h2 : r (OMA.P_mo_348223.iotaB n b₂) = b₂ := DFunLike.congr_fun hcomp b₂
      rw [← h1, ← h2, h]
    · intro x
      let w := OMA.P_mo_348223.vbForget n x
      let a := x * (OMA.P_mo_348223.iotaS n w)⁻¹
      have hcomp := OMA.P_mo_348223.vbForget_comp_iotaS n
      refine ⟨(a, w), ⟨?_, ?_⟩, ?_⟩
      · have hsw : OMA.P_mo_348223.vbForget n (OMA.P_mo_348223.iotaS n w) = w :=
          DFunLike.congr_fun hcomp w
        change OMA.P_mo_348223.vbForget n (x * (OMA.P_mo_348223.iotaS n w)⁻¹) = 1
        rw [map_mul, map_inv, hsw, mul_inv_cancel]
      · change x = x * (OMA.P_mo_348223.iotaS n w)⁻¹ * OMA.P_mo_348223.iotaS n w
        rw [mul_assoc, inv_mul_cancel, mul_one]
      · rintro ⟨a', w'⟩ ⟨ha', hx'⟩
        have hw' : w' = w := by
          have hsw' : OMA.P_mo_348223.vbForget n (OMA.P_mo_348223.iotaS n w') = w' :=
            DFunLike.congr_fun hcomp w'
          have := congrArg (OMA.P_mo_348223.vbForget n) hx'
          rw [map_mul, ha', one_mul, hsw'] at this
          exact this.symm
        subst hw'
        have ha_eq : a' = a := by
          change a' = x * (OMA.P_mo_348223.iotaS n w)⁻¹
          rw [hx', mul_assoc, mul_inv_cancel, mul_one]
        exact Prod.ext ha_eq rfl
    · intro u v h; cases h <;> rfl
    · intro u v h; cases h <;> rfl
    · exact OMA.P_mo_348223.vbSigma_tau_ne n
  · intro n hn
    refine ⟨⟨OMA.P_mo_348223.fvbDiag n, OMA.P_mo_348223.fvbForget n,
      fun i => OMA.P_mo_348223.liftPresented_of _ _ (Sum.inl i),
      fun i => OMA.P_mo_348223.liftPresented_of _ _ (Sum.inr i),
      fun i => OMA.P_mo_348223.liftPresented_of _ _ (Sum.inl i),
      fun i => OMA.P_mo_348223.liftPresented_of _ _ (Sum.inr i)⟩,
      OMA.P_mo_348223.forbidden_ne n hn⟩
