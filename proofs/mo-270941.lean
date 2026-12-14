import OMAStatements.S_mo_270941

/-!
# Proof for MO 270941: Galois action on the based root datum of a reductive group
-/

namespace OMA.P_mo_270941

open OMA.S_mo_270941

section Proof

variable {G Γ A V : Type} [Group G] [Group Γ] [CommGroup A] [AddCommGroup V]
variable (D : ReductiveGaloisData G Γ A V)

private lemma conjPair_one : IsConjPair D 1 1 := by
  constructor <;> intro x <;> simp

private lemma conjPair_comp {γ₁ γ₂ : Γ} {g₁ g₂ : G}
    (h₁ : IsConjPair D γ₁ g₁) (h₂ : IsConjPair D γ₂ g₂) :
    IsConjPair D (γ₂ * γ₁) (g₂ * D.actG γ₂ g₁) := by
  have heq : ∀ x : G,
      g₂ * D.actG γ₂ g₁ * D.actG (γ₂ * γ₁) x * (g₂ * D.actG γ₂ g₁)⁻¹ =
      g₂ * D.actG γ₂ (g₁ * D.actG γ₁ x * g₁⁻¹) * g₂⁻¹ := fun x => by
    simp only [map_mul, MulAut.mul_apply, mul_inv_rev, map_inv, mul_assoc]
  constructor
  · intro x
    rw [heq x, ← h₂.1, ← h₁.1]
  · intro x
    rw [heq x, ← h₂.2, ← h₁.2]

private lemma conjPair_inv {γ : Γ} {g : G} (h : IsConjPair D γ g) :
    IsConjPair D γ⁻¹ ((D.actG γ)⁻¹ g⁻¹) := by
  have heq : ∀ x : G,
      g * D.actG γ ((D.actG γ)⁻¹ g⁻¹ * D.actG γ⁻¹ x * ((D.actG γ)⁻¹ g⁻¹)⁻¹) * g⁻¹ = x :=
    fun x => by
      have hinv : D.actG γ⁻¹ = (D.actG γ)⁻¹ := map_inv D.actG γ
      rw [hinv]
      simp only [map_mul, map_inv, MulAut.apply_inv_self, inv_inv,
        mul_assoc, mul_inv_cancel_left, mul_inv_cancel, mul_one]
  constructor
  · intro x
    have hb := h.1 ((D.actG γ)⁻¹ g⁻¹ * D.actG γ⁻¹ x * ((D.actG γ)⁻¹ g⁻¹)⁻¹)
    rw [heq x] at hb
    exact hb.symm
  · intro x
    have ht := h.2 ((D.actG γ)⁻¹ g⁻¹ * D.actG γ⁻¹ x * ((D.actG γ)⁻¹ g⁻¹)⁻¹)
    rw [heq x] at ht
    exact ht.symm

private lemma conjPair_indep {γ : Γ} {g₁ g₂ : G}
    (h₁ : IsConjPair D γ g₁) (h₂ : IsConjPair D γ g₂) (t : D.T) :
    g₁ * D.actG γ t.1 * g₁⁻¹ = g₂ * D.actG γ t.1 * g₂⁻¹ := by
  let h : G := g₂ * g₁⁻¹
  have hNB : ∀ b : G, b ∈ D.B ↔ h * b * h⁻¹ ∈ D.B := fun b => by
    let x := (D.actG γ)⁻¹ (g₁⁻¹ * b * g₁)
    have hx1 : g₁ * D.actG γ x * g₁⁻¹ = b := by
      simp only [x, MulAut.apply_inv_self, mul_assoc, mul_inv_cancel_left, mul_inv_cancel, mul_one]
    have hx2 : g₂ * D.actG γ x * g₂⁻¹ = h * b * h⁻¹ := by
      simp only [x, h, MulAut.apply_inv_self, mul_inv_rev, inv_inv, mul_assoc]
    have h1x := h₁.1 x
    have h2x := h₂.1 x
    rw [hx1] at h1x
    rw [hx2] at h2x
    exact h1x.symm.trans h2x
  have hNT : ∀ u : G, u ∈ D.T ↔ h * u * h⁻¹ ∈ D.T := fun u => by
    let x := (D.actG γ)⁻¹ (g₁⁻¹ * u * g₁)
    have hx1 : g₁ * D.actG γ x * g₁⁻¹ = u := by
      simp only [x, MulAut.apply_inv_self, mul_assoc, mul_inv_cancel_left, mul_inv_cancel, mul_one]
    have hx2 : g₂ * D.actG γ x * g₂⁻¹ = h * u * h⁻¹ := by
      simp only [x, h, MulAut.apply_inv_self, mul_inv_rev, inv_inv, mul_assoc]
    have h1x := h₁.2 x
    have h2x := h₂.2 x
    rw [hx1] at h1x
    rw [hx2] at h2x
    exact h1x.symm.trans h2x
  have hhT : h ∈ D.T := D.N_B_inter_N_T_eq_T h hNB hNT
  let s : D.T := ⟨g₁ * D.actG γ t.1 * g₁⁻¹, (h₁.2 t.1).mp t.2⟩
  have hcomm : h * s.1 = s.1 * h := congrArg Subtype.val (D.T_comm ⟨h, hhT⟩ s)
  calc g₁ * D.actG γ t.1 * g₁⁻¹
      = s.1 := rfl
    _ = s.1 * h * h⁻¹ := (mul_inv_cancel_right s.1 h).symm
    _ = h * s.1 * h⁻¹ := by rw [← hcomm]
    _ = g₂ * D.actG γ t.1 * g₂⁻¹ := by
        simp only [h, s, mul_inv_rev, inv_inv, mul_assoc, inv_mul_cancel_left]

private noncomputable def chosenG (γ : Γ) : G :=
  Classical.choose (D.borel_torus_conj γ)

private lemma chosenG_spec (γ : Γ) : IsConjPair D γ (chosenG D γ) :=
  Classical.choose_spec (D.borel_torus_conj γ)

private def torusMapOf {γ : Γ} {g : G} (hg : IsConjPair D γ g) : D.T →* D.T where
  toFun t := ⟨g * D.actG γ t.1 * g⁻¹, (hg.2 t.1).mp t.2⟩
  map_one' := by apply Subtype.ext; simp
  map_mul' x y := by
    apply Subtype.ext
    change g * D.actG γ (x.1 * y.1) * g⁻¹ =
           (g * D.actG γ x.1 * g⁻¹) * (g * D.actG γ y.1 * g⁻¹)
    simp only [map_mul, mul_assoc, inv_mul_cancel_left]

private noncomputable def torusAut (γ : Γ) : MulAut D.T where
  toFun := torusMapOf D (chosenG_spec D γ)
  invFun := torusMapOf D (conjPair_inv D (chosenG_spec D γ))
  left_inv t := by
    apply Subtype.ext
    change (D.actG γ)⁻¹ (chosenG D γ)⁻¹ * D.actG γ⁻¹ (chosenG D γ * D.actG γ t.1 * (chosenG D γ)⁻¹) *
           ((D.actG γ)⁻¹ (chosenG D γ)⁻¹)⁻¹ = t.1
    have hinv : D.actG γ⁻¹ = (D.actG γ)⁻¹ := map_inv D.actG γ
    rw [hinv]
    simp only [map_mul, map_inv, MulAut.inv_apply_self, inv_inv,
      mul_assoc, inv_mul_cancel_left, inv_mul_cancel, mul_one]
  right_inv t := by
    apply Subtype.ext
    change chosenG D γ * D.actG γ ((D.actG γ)⁻¹ (chosenG D γ)⁻¹ * D.actG γ⁻¹ t.1 *
           ((D.actG γ)⁻¹ (chosenG D γ)⁻¹)⁻¹) * (chosenG D γ)⁻¹ = t.1
    have hinv : D.actG γ⁻¹ = (D.actG γ)⁻¹ := map_inv D.actG γ
    rw [hinv]
    simp only [map_mul, map_inv, MulAut.apply_inv_self, inv_inv,
      mul_assoc, mul_inv_cancel_left, mul_inv_cancel, mul_one]
  map_mul' := (torusMapOf D (chosenG_spec D γ)).map_mul

private lemma torusAut_eq {γ : Γ} {g : G} (hg : IsConjPair D γ g) (t : D.T) :
    (torusAut D γ t).1 = g * D.actG γ t.1 * g⁻¹ :=
  conjPair_indep D (chosenG_spec D γ) hg t

private lemma torusAut_one : torusAut D 1 = 1 := by
  ext t
  rw [torusAut_eq D (conjPair_one D) t]
  simp

private lemma torusAut_mul (γ₂ γ₁ : Γ) :
    torusAut D (γ₂ * γ₁) = torusAut D γ₂ * torusAut D γ₁ := by
  ext t
  have h1 := chosenG_spec D γ₁
  have h2 := chosenG_spec D γ₂
  have h12 := conjPair_comp D h1 h2
  rw [torusAut_eq D h12 t]
  change chosenG D γ₂ * D.actG γ₂ (chosenG D γ₁) * D.actG (γ₂ * γ₁) t.1 *
         (chosenG D γ₂ * D.actG γ₂ (chosenG D γ₁))⁻¹ =
         (torusAut D γ₂ (torusAut D γ₁ t)).1
  rw [torusAut_eq D h2, torusAut_eq D h1]
  simp only [map_mul, MulAut.mul_apply, mul_inv_rev, map_inv, mul_assoc]

private noncomputable def torusHom : Γ →* MulAut D.T where
  toFun := torusAut D
  map_one' := torusAut_one D
  map_mul' := torusAut_mul D

private noncomputable def muAut (γ : Γ) : MulAut (CharGroup D) where
  toFun χ := (D.actA γ)⁻¹.toMonoidHom.comp (χ.comp (torusHom D γ).toMonoidHom)
  invFun χ := (D.actA γ).toMonoidHom.comp (χ.comp (torusHom D γ)⁻¹.toMonoidHom)
  left_inv χ := by
    ext t
    change D.actA γ ((D.actA γ)⁻¹ (χ (torusHom D γ ((torusHom D γ)⁻¹ t)))) = χ t
    simp
  right_inv χ := by
    ext t
    change (D.actA γ)⁻¹ (D.actA γ (χ ((torusHom D γ)⁻¹ (torusHom D γ t)))) = χ t
    simp
  map_mul' χ₁ χ₂ := by
    ext t
    change (D.actA γ)⁻¹ (χ₁ (torusHom D γ t) * χ₂ (torusHom D γ t)) =
           (D.actA γ)⁻¹ (χ₁ (torusHom D γ t)) * (D.actA γ)⁻¹ (χ₂ (torusHom D γ t))
    exact map_mul (D.actA γ)⁻¹ _ _

private lemma muAut_apply {γ : Γ} {g : G} (hg : IsConjPair D γ g)
    (χ : CharGroup D) (t : D.T) :
    muAut D γ χ t = (D.actA γ)⁻¹ (χ ⟨g * D.actG γ t.1 * g⁻¹, (hg.2 t.1).mp t.2⟩) := by
  change (D.actA γ)⁻¹ (χ (torusHom D γ t)) = _
  congr 2
  apply Subtype.ext
  exact torusAut_eq D hg t

private lemma muAut_one : muAut D 1 = 1 := by
  ext χ t
  change (D.actA 1)⁻¹ (χ (torusHom D 1 t)) = χ t
  simp

private lemma muAut_anti (γ₁ γ₂ : Γ) :
    muAut D (γ₂ * γ₁) = muAut D γ₁ * muAut D γ₂ := by
  ext χ t
  change (D.actA (γ₂ * γ₁))⁻¹ (χ (torusHom D (γ₂ * γ₁) t)) =
         (D.actA γ₁)⁻¹ ((D.actA γ₂)⁻¹ (χ (torusHom D γ₂ (torusHom D γ₁ t))))
  simp only [map_mul, mul_inv_rev, MulAut.mul_apply]

private lemma muAut_inv (γ : Γ) : muAut D γ⁻¹ = (muAut D γ)⁻¹ := by
  apply eq_inv_of_mul_eq_one_left
  rw [← muAut_anti D γ⁻¹ γ, mul_inv_cancel, muAut_one]

private noncomputable def nuHom : Γ →* MulAut (CharGroup D) where
  toFun γ := muAut D γ⁻¹
  map_one' := by rw [inv_one, muAut_one]
  map_mul' γ₁ γ₂ := by rw [mul_inv_rev, muAut_anti]

private lemma nuHom_apply {γ : Γ} {g' : G} (hg' : IsConjPair D γ⁻¹ g')
    (χ : CharGroup D) (t : D.T) :
    nuHom D γ χ t = D.actA γ (χ ⟨g' * D.actG γ⁻¹ t.1 * g'⁻¹, (hg'.2 t.1).mp t.2⟩) := by
  change muAut D γ⁻¹ χ t = _
  rw [muAut_apply D hg' χ t, map_inv, inv_inv]

private lemma cochar_ext {lam₁ lam₂ : CocharGroup D}
    (h : ∀ a : A, lam₁.toHom a = lam₂.toHom a) : lam₁ = lam₂ := by
  cases lam₁; cases lam₂; congr 1; ext a; exact congrArg Subtype.val (h a)

private noncomputable def muvAut (γ : Γ) : MulAut (CocharGroup D) where
  toFun lam := ⟨(torusHom D γ).toMonoidHom.comp (lam.toHom.comp (D.actA γ)⁻¹.toMonoidHom)⟩
  invFun lam := ⟨(torusHom D γ)⁻¹.toMonoidHom.comp (lam.toHom.comp (D.actA γ).toMonoidHom)⟩
  left_inv lam := by
    apply cochar_ext D; intro a
    change (torusHom D γ)⁻¹ (torusHom D γ (lam.toHom ((D.actA γ)⁻¹ (D.actA γ a)))) = lam.toHom a
    simp
  right_inv lam := by
    apply cochar_ext D; intro a
    change torusHom D γ ((torusHom D γ)⁻¹ (lam.toHom (D.actA γ ((D.actA γ)⁻¹ a)))) = lam.toHom a
    simp
  map_mul' lam₁ lam₂ := by
    apply cochar_ext D; intro a
    change torusHom D γ (lam₁.toHom ((D.actA γ)⁻¹ a) * lam₂.toHom ((D.actA γ)⁻¹ a)) =
           torusHom D γ (lam₁.toHom ((D.actA γ)⁻¹ a)) *
           torusHom D γ (lam₂.toHom ((D.actA γ)⁻¹ a))
    exact map_mul (torusHom D γ) _ _

private noncomputable def muvHom : Γ →* MulAut (CocharGroup D) where
  toFun := muvAut D
  map_one' := by
    ext lam
    apply cochar_ext D; intro a
    change torusHom D 1 (lam.toHom ((D.actA 1)⁻¹ a)) = lam.toHom a
    simp
  map_mul' γ₁ γ₂ := by
    ext lam
    apply cochar_ext D; intro a
    change torusHom D (γ₁ * γ₂) (lam.toHom ((D.actA (γ₁ * γ₂))⁻¹ a)) =
           torusHom D γ₁ (torusHom D γ₂ (lam.toHom ((D.actA γ₂)⁻¹ ((D.actA γ₁)⁻¹ a))))
    simp only [map_mul, mul_inv_rev, MulAut.mul_apply]

private lemma muvHom_apply {γ : Γ} {g : G} (hg : IsConjPair D γ g)
    (lam : CocharGroup D) (a : A) :
    ((muvHom D γ lam).toHom a).1 = g * D.actG γ (lam.toHom ((D.actA γ)⁻¹ a)).1 * g⁻¹ := by
  change (torusHom D γ (lam.toHom ((D.actA γ)⁻¹ a))).1 = _
  exact torusAut_eq D hg _

private lemma hasPairing_mu_iff (γ : Γ) (χ : CharGroup D) (lam : CocharGroup D) (n : ℤ) :
    HasPairing D (muAut D γ χ) lam n ↔ HasPairing D χ (muvHom D γ lam) n := by
  constructor
  · intro h a
    have ha := h ((D.actA γ)⁻¹ a)
    change (D.actA γ)⁻¹ (χ (torusHom D γ (lam.toHom ((D.actA γ)⁻¹ a)))) = ((D.actA γ)⁻¹ a) ^ n at ha
    have hpow : ((D.actA γ)⁻¹ a) ^ n = (D.actA γ)⁻¹ (a ^ n) := (map_zpow (D.actA γ)⁻¹ a n).symm
    rw [hpow] at ha
    exact (D.actA γ)⁻¹.injective ha
  · intro h a
    have ha := h (D.actA γ a)
    change χ (torusHom D γ (lam.toHom ((D.actA γ)⁻¹ (D.actA γ a)))) = (D.actA γ a) ^ n at ha
    simp only [MulAut.inv_apply_self] at ha
    change (D.actA γ)⁻¹ (χ (torusHom D γ (lam.toHom a))) = a ^ n
    rw [ha, ← map_zpow (D.actA γ) a n, MulAut.inv_apply_self]

private lemma hasPairing_nu_iff (γ : Γ) (χ : CharGroup D) (lam : CocharGroup D) (n : ℤ) :
    HasPairing D (nuHom D γ χ) (muvHom D γ lam) n ↔ HasPairing D χ lam n := by
  change HasPairing D (muAut D γ⁻¹ χ) (muvHom D γ lam) n ↔ _
  rw [hasPairing_mu_iff D γ⁻¹ χ (muvHom D γ lam) n]
  have hcancel : muvHom D γ⁻¹ (muvHom D γ lam) = lam := by
    rw [← MulAut.mul_apply, ← map_mul, inv_mul_cancel, map_one, MulAut.one_apply]
  rw [hcancel]

private lemma ad_inv_cancel (g : G) (v : V) : D.ad g (D.ad g⁻¹ v) = v := by
  rw [← D.ad_mul, mul_inv_cancel, D.ad_one]

private lemma inv_ad_cancel (g : G) (v : V) : D.ad g⁻¹ (D.ad g v) = v := by
  rw [← D.ad_mul, inv_mul_cancel, D.ad_one]

private lemma actV_inv_cancel (γ : Γ) (v : V) : D.actV γ (D.actV γ⁻¹ v) = v := by
  rw [← D.actV_mul, mul_inv_cancel, D.actV_one]

private lemma inv_actV_cancel (γ : Γ) (v : V) : D.actV γ⁻¹ (D.actV γ v) = v := by
  rw [← D.actV_mul, inv_mul_cancel, D.actV_one]

private lemma weightVec_mu (γ : Γ) {α : CharGroup D} {v : V} (hv : IsWeightVec D α v) :
    IsWeightVec D (muAut D γ α) (D.actV γ⁻¹ (D.ad (chosenG D γ)⁻¹ v)) := by
  let g := chosenG D γ
  have hg := chosenG_spec D γ
  intro t
  have h1 : D.actV γ⁻¹ (D.ad (D.actG γ t.1) (D.ad g⁻¹ v)) =
      D.ad t.1 (D.actV γ⁻¹ (D.ad g⁻¹ v)) := by
    rw [D.actV_ad γ⁻¹ (D.actG γ t.1) (D.ad g⁻¹ v)]
    have hinv : D.actG γ⁻¹ (D.actG γ t.1) = t.1 := by
      rw [← MulAut.mul_apply, ← map_mul, inv_mul_cancel, map_one, MulAut.one_apply]
    rw [hinv]
  rw [← h1]
  have h2 : D.ad (D.actG γ t.1) (D.ad g⁻¹ v) =
      D.ad g⁻¹ (D.ad (g * D.actG γ t.1 * g⁻¹) v) := by
    rw [← D.ad_mul, ← D.ad_mul, ← mul_assoc, inv_mul_cancel_left]
  rw [h2]
  have ht : (torusHom D γ t).1 = g * D.actG γ t.1 * g⁻¹ := torusAut_eq D hg t
  rw [← ht, hv (torusHom D γ t), D.ad_smul, D.actV_smul]
  have hactA : D.actA γ⁻¹ = (D.actA γ)⁻¹ := map_inv D.actA γ
  rw [hactA]
  rfl

private lemma psi_ne_zero (γ : Γ) {v : V} (hv : v ≠ 0) :
    D.actV γ⁻¹ (D.ad (chosenG D γ)⁻¹ v) ≠ 0 := by
  intro h0
  apply hv
  have := congrArg (fun w => D.ad (chosenG D γ) (D.actV γ w)) h0
  simp only [actV_inv_cancel, ad_inv_cancel, map_zero] at this
  exact this

private lemma psi_VB (γ : Γ) {v : V} (hv : D.VB v) :
    D.VB (D.actV γ⁻¹ (D.ad (chosenG D γ)⁻¹ v)) := by
  have hpres := D.VB_preserved γ (chosenG D γ) (chosenG_spec D γ).1
    (D.actV γ⁻¹ (D.ad (chosenG D γ)⁻¹ v))
  rw [actV_inv_cancel, ad_inv_cancel] at hpres
  exact hpres.mpr hv

private lemma isRoot_mu_imp (γ : Γ) {α : CharGroup D} (h : IsRoot D α) :
    IsRoot D (muAut D γ α) := by
  rcases h with ⟨hne, v, hv0, hvw⟩
  refine ⟨fun h1 => hne ((muAut D γ).injective (h1.trans (map_one (muAut D γ)).symm)),
    D.actV γ⁻¹ (D.ad (chosenG D γ)⁻¹ v), psi_ne_zero D γ hv0, weightVec_mu D γ hvw⟩

private lemma isRoot_mu_iff (γ : Γ) (α : CharGroup D) :
    IsRoot D (muAut D γ α) ↔ IsRoot D α := by
  constructor
  · intro h
    have h' := isRoot_mu_imp D γ⁻¹ h
    rw [muAut_inv, MulAut.inv_apply_self] at h'
    exact h'
  · exact isRoot_mu_imp D γ

private lemma isPosRoot_mu_imp (γ : Γ) {α : CharGroup D} (h : IsPosRoot D α) :
    IsPosRoot D (muAut D γ α) := by
  rcases h with ⟨hroot, v, hv0, hvB, hvw⟩
  exact ⟨isRoot_mu_imp D γ hroot,
    D.actV γ⁻¹ (D.ad (chosenG D γ)⁻¹ v),
    psi_ne_zero D γ hv0, psi_VB D γ hvB, weightVec_mu D γ hvw⟩

private lemma isPosRoot_mu_iff (γ : Γ) (α : CharGroup D) :
    IsPosRoot D (muAut D γ α) ↔ IsPosRoot D α := by
  constructor
  · intro h
    have h' := isPosRoot_mu_imp D γ⁻¹ h
    rw [muAut_inv, MulAut.inv_apply_self] at h'
    exact h'
  · exact isPosRoot_mu_imp D γ

private lemma isSimpleRoot_mu_imp (γ : Γ) {α : CharGroup D} (h : IsSimpleRoot D α) :
    IsSimpleRoot D (muAut D γ α) := by
  refine ⟨isPosRoot_mu_imp D γ h.1, ?_⟩
  intro β δ hβ hδ heq
  have hβ' : IsPosRoot D ((muAut D γ)⁻¹ β) := by
    rw [← muAut_inv]; exact isPosRoot_mu_imp D γ⁻¹ hβ
  have hδ' : IsPosRoot D ((muAut D γ)⁻¹ δ) := by
    rw [← muAut_inv]; exact isPosRoot_mu_imp D γ⁻¹ hδ
  have heq' : α = (muAut D γ)⁻¹ β * (muAut D γ)⁻¹ δ := by
    have h1 := congrArg (fun χ => (muAut D γ)⁻¹ χ) heq
    rw [MulAut.inv_apply_self, map_mul] at h1
    exact h1
  exact h.2 _ _ hβ' hδ' heq'

private lemma isSimpleRoot_mu_iff (γ : Γ) (α : CharGroup D) :
    IsSimpleRoot D (muAut D γ α) ↔ IsSimpleRoot D α := by
  constructor
  · intro h
    have h' := isSimpleRoot_mu_imp D γ⁻¹ h
    rw [muAut_inv, MulAut.inv_apply_self] at h'
    exact h'
  · exact isSimpleRoot_mu_imp D γ

private lemma isCorootOf_nu_imp (γ : Γ) {α : CharGroup D} {αv : CocharGroup D}
    (h : IsCorootOf D α αv) :
    IsCorootOf D (nuHom D γ α) (muvHom D γ αv) := by
  rcases h with ⟨hroot, hpair2, hrefl⟩
  refine ⟨(isRoot_mu_iff D γ⁻¹ α).mpr hroot, (hasPairing_nu_iff D γ α αv 2).mpr hpair2, ?_⟩
  intro β hβ n hβpair
  let β₀ : CharGroup D := nuHom D γ⁻¹ β
  have hβ₀_eq : nuHom D γ β₀ = β := by
    change nuHom D γ (nuHom D γ⁻¹ β) = β
    rw [← MulAut.mul_apply, ← map_mul, mul_inv_cancel, map_one, MulAut.one_apply]
  have hβ₀_root : IsRoot D β₀ := (isRoot_mu_iff D (γ⁻¹)⁻¹ β).mpr hβ
  have hβ₀_pair : HasPairing D β₀ αv n := by
    rw [← hasPairing_nu_iff D γ β₀ αv n, hβ₀_eq]
    exact hβpair
  have hr : IsRoot D (β₀ * α ^ (-n)) := hrefl β₀ hβ₀_root n hβ₀_pair
  have hr' : IsRoot D (nuHom D γ (β₀ * α ^ (-n))) := (isRoot_mu_iff D γ⁻¹ _).mpr hr
  rw [map_mul, map_zpow, hβ₀_eq] at hr'
  exact hr'

private lemma isCorootOf_nu_iff (γ : Γ) (α : CharGroup D) (αv : CocharGroup D) :
    IsCorootOf D α αv ↔ IsCorootOf D (nuHom D γ α) (muvHom D γ αv) := by
  constructor
  · exact isCorootOf_nu_imp D γ
  · intro h
    have h' := isCorootOf_nu_imp D γ⁻¹ h
    have h1 : nuHom D γ⁻¹ (nuHom D γ α) = α := by
      rw [← MulAut.mul_apply, ← map_mul, inv_mul_cancel, map_one, MulAut.one_apply]
    have h2 : muvHom D γ⁻¹ (muvHom D γ αv) = αv := by
      rw [← MulAut.mul_apply, ← map_mul, inv_mul_cancel, map_one, MulAut.one_apply]
    rw [h1, h2] at h'
    exact h'

private lemma isCorootOf_mu_iff (γ : Γ) (α : CharGroup D) (αv : CocharGroup D) :
    IsCorootOf D α αv ↔ IsCorootOf D (muAut D γ α) ((muvHom D γ)⁻¹ αv) := by
  have h := isCorootOf_nu_iff D γ⁻¹ α αv
  have h1 : nuHom D γ⁻¹ = muAut D γ := by change muAut D (γ⁻¹)⁻¹ = muAut D γ; rw [inv_inv]
  have h2 : muvHom D γ⁻¹ = (muvHom D γ)⁻¹ := map_inv (muvHom D) γ
  rw [h1, h2] at h
  exact h

private lemma isSimpleCoroot_muv_iff (γ : Γ) (αv : CocharGroup D) :
    IsSimpleCoroot D (muvHom D γ αv) ↔ IsSimpleCoroot D αv := by
  constructor
  · rintro ⟨α, hαs, hαc⟩
    refine ⟨nuHom D γ⁻¹ α, (isSimpleRoot_mu_iff D (γ⁻¹)⁻¹ α).mpr hαs, ?_⟩
    have h := (isCorootOf_nu_iff D γ⁻¹ α (muvHom D γ αv)).mp hαc
    have hcancel : muvHom D γ⁻¹ (muvHom D γ αv) = αv := by
      rw [← MulAut.mul_apply, ← map_mul, inv_mul_cancel, map_one, MulAut.one_apply]
    rw [hcancel] at h
    exact h
  · rintro ⟨α, hαs, hαc⟩
    exact ⟨nuHom D γ α, (isSimpleRoot_mu_iff D γ⁻¹ α).mpr hαs,
      (isCorootOf_nu_iff D γ α αv).mp hαc⟩

end Proof

end OMA.P_mo_270941

theorem OMA.solution : type_of% @OMA.S_mo_270941.main := by
  intro G Γ A V _ _ _ _ D
  refine ⟨OMA.P_mo_270941.muAut D, OMA.P_mo_270941.nuHom D, OMA.P_mo_270941.muvHom D,
    ?_, ?_, ?_⟩
  · refine ⟨?_, ?_, ?_, ?_⟩
    · intro γ g hg χ t
      exact OMA.P_mo_270941.muAut_apply D hg χ t
    · intro γ g' hg' χ t
      exact OMA.P_mo_270941.nuHom_apply D hg' χ t
    · intro γ g hg lam a
      exact OMA.P_mo_270941.muvHom_apply D hg lam a
    · intro μ' hμ'
      funext γ
      ext χ t
      have hg := OMA.P_mo_270941.chosenG_spec D γ
      rw [hμ' γ _ hg χ t, OMA.P_mo_270941.muAut_apply D hg χ t]
  · refine ⟨⟨OMA.P_mo_270941.muAut_one D, OMA.P_mo_270941.muAut_anti D⟩,
      fun γ => ⟨rfl, OMA.P_mo_270941.muAut_inv D γ⟩,
      OMA.P_mo_270941.hasPairing_mu_iff D,
      OMA.P_mo_270941.hasPairing_nu_iff D⟩
  · intro γ
    refine ⟨OMA.P_mo_270941.isRoot_mu_iff D γ,
      OMA.P_mo_270941.isRoot_mu_iff D γ⁻¹,
      OMA.P_mo_270941.isPosRoot_mu_iff D γ,
      OMA.P_mo_270941.isPosRoot_mu_iff D γ⁻¹,
      OMA.P_mo_270941.isSimpleRoot_mu_iff D γ,
      OMA.P_mo_270941.isSimpleRoot_mu_iff D γ⁻¹,
      OMA.P_mo_270941.isCorootOf_nu_iff D γ,
      OMA.P_mo_270941.isCorootOf_mu_iff D γ,
      OMA.P_mo_270941.isSimpleCoroot_muv_iff D γ⟩
