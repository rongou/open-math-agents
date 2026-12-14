import OMAStatements.S_mo_59299

open OMA.S_mo_59299

namespace OMA.P_mo_59299

open scoped MonoidAlgebra

variable {k G V : Type} [CommRing k] [Group G] {H : Subgroup G}
  [AddCommGroup V] [Module k V] (ρ : Representation k H V)

open Classical in
noncomputable def c (x : G) : V →ₗ[k] V := if h : x ∈ H then ρ ⟨x, h⟩ else 0

lemma c_of_mem {x : G} (h : x ∈ H) : c ρ x = ρ ⟨x, h⟩ := dif_pos h
lemma c_of_not_mem {x : G} (h : x ∉ H) : c ρ x = 0 := dif_neg h

lemma c_one : c ρ (1 : G) = LinearMap.id := by
  rw [c_of_mem ρ H.one_mem]; exact ρ.map_one

lemma c_mul_inv (h : H) (x : G) (v : V) : c ρ (x * (h : G)⁻¹) (ρ h v) = c ρ x v := by
  by_cases hx : x ∈ H
  · have hx' : x * (h : G)⁻¹ ∈ H := H.mul_mem hx (H.inv_mem h.2)
    rw [c_of_mem ρ hx, c_of_mem ρ hx', ← Module.End.mul_apply, ← map_mul]
    congr 2; ext; simp
  · have hx' : x * (h : G)⁻¹ ∉ H := fun h' => hx (by simpa using H.mul_mem h' h.2)
    rw [c_of_not_mem ρ hx, c_of_not_mem ρ hx']; simp

lemma c_mul_left (h : H) (x : G) (v : V) : c ρ ((h : G) * x) v = ρ h (c ρ x v) := by
  by_cases hx : x ∈ H
  · have hx' : (h : G) * x ∈ H := H.mul_mem h.2 hx
    rw [c_of_mem ρ hx, c_of_mem ρ hx', ← Module.End.mul_apply, ← map_mul]
    rfl
  · have hx' : (h : G) * x ∉ H := fun h' => hx (by simpa using H.mul_mem (H.inv_mem h.2) h')
    rw [c_of_not_mem ρ hx, c_of_not_mem ρ hx']; simp

noncomputable def psi (g : G) : V →ₗ[k] (G → V) := LinearMap.pi fun s => c ρ (s * g⁻¹)

noncomputable def Phi0 : TensorProduct k k[G] V →ₗ[k] (G → V) :=
  TensorProduct.lift ((Finsupp.lsum k fun g => (LinearMap.id : k →ₗ[k] k).smulRight (psi ρ g)) ∘ₗ
    (MonoidAlgebra.coeffLinearEquiv k).toLinearMap)

lemma Phi0_single (g : G) (a : k) (v : V) :
    Phi0 ρ (MonoidAlgebra.single g a ⊗ₜ v) = a • psi ρ g v := by
  simp [Phi0]


lemma tens_ind {P : TensorProduct k k[G] V → Prop} (h0 : P 0)
    (hadd : ∀ x y, P x → P y → P (x + y))
    (hgen : ∀ (g : G) (v : V), P (MonoidAlgebra.single g (1 : k) ⊗ₜ v)) : ∀ t, P t := by
  intro t
  induction t using TensorProduct.induction_on with
  | zero => exact h0
  | add x y hx hy => exact hadd x y hx hy
  | tmul f v =>
    induction f using MonoidAlgebra.induction_on generalizing v with
    | of m => simpa using hgen m v
    | add x y hx hy => rw [TensorProduct.add_tmul]; exact hadd _ _ (hx v) (hy v)
    | smul r x hx => rw [TensorProduct.smul_tmul]; exact hx _

lemma act_gen (h : H) (g : G) (v : V) :
    Representation.tprod ((Representation.leftRegular k G).comp H.subtype) ρ h
      (MonoidAlgebra.single g (1 : k) ⊗ₜ v) = MonoidAlgebra.single ((h : G) * g) (1 : k) ⊗ₜ ρ h v := by
  simp

lemma ind_ind {P : Representation.IndV H.subtype ρ → Prop} (h0 : P 0)
    (hadd : ∀ x y, P x → P y → P (x + y))
    (hgen : ∀ (g : G) (v : V), P (Representation.IndV.mk H.subtype ρ g v)) : ∀ x, P x := by
  intro x
  obtain ⟨t, rfl⟩ := Representation.Coinvariants.mk_surjective _ x
  induction t using tens_ind with
  | h0 => simpa using h0
  | hadd x y hx hy => rw [map_add]; exact hadd _ _ hx hy
  | hgen g v => exact hgen g v

lemma mk_shift (h : H) (g : G) (v : V) :
    Representation.IndV.mk H.subtype ρ ((h : G) * g) (ρ h v) = Representation.IndV.mk H.subtype ρ g v := by
  have := Representation.Coinvariants.mk_self_apply
    (Representation.tprod ((Representation.leftRegular k G).comp H.subtype) ρ) h
    (MonoidAlgebra.single g (1 : k) ⊗ₜ v)
  rw [act_gen] at this
  exact this

lemma Phi0_gen (g : G) (v : V) (s : G) :
    Phi0 ρ (MonoidAlgebra.single g (1 : k) ⊗ₜ v) s = c ρ (s * g⁻¹) v := by
  simp [Phi0_single, psi]

noncomputable def Phi : Representation.IndV H.subtype ρ →ₗ[k] (G → V) :=
  Representation.Coinvariants.lift _ (Phi0 ρ) fun h => by
    refine LinearMap.ext fun t => ?_
    induction t using tens_ind with
    | h0 => simp
    | hadd x y hx hy => simp only [map_add, LinearMap.comp_apply] at *; rw [hx, hy]
    | hgen g v =>
      rw [LinearMap.comp_apply, act_gen]
      funext s
      rw [Phi0_gen, Phi0_gen, mul_inv_rev, ← mul_assoc, c_mul_inv]

lemma Phi_mk (g : G) (v : V) (s : G) :
    Phi ρ (Representation.IndV.mk H.subtype ρ g v) s = c ρ (s * g⁻¹) v := by
  simp only [Phi, Representation.IndV.mk, LinearMap.comp_apply, TensorProduct.mk_apply,
    Representation.Coinvariants.lift_mk]
  exact Phi0_gen ρ g v s

lemma Phi_left (x : Representation.IndV H.subtype ρ) (h : H) (g : G) :
    Phi ρ x ((h : G) * g) = ρ h (Phi ρ x g) := by
  induction x using ind_ind with
  | h0 => simp
  | hadd x y hx hy => simp [hx, hy]
  | hgen g' v => rw [Phi_mk, Phi_mk, mul_assoc, c_mul_left]


section form
variable [StarRing k] (B : V →ₗ[k] V →ₛₗ[starRingEnd k] k)

noncomputable def Bg (g : G) : V →ₗ[k] Representation.IndV H.subtype ρ →ₛₗ[starRingEnd k] k :=
  B.compl₂ ((LinearMap.proj g) ∘ₗ Phi ρ)

noncomputable def T0 : TensorProduct k k[G] V →ₗ[k] Representation.IndV H.subtype ρ →ₛₗ[starRingEnd k] k :=
  TensorProduct.lift ((Finsupp.lsum k fun g => (LinearMap.id : k →ₗ[k] k).smulRight (Bg ρ B g)) ∘ₗ
    (MonoidAlgebra.coeffLinearEquiv k).toLinearMap)

lemma T0_gen (g : G) (v : V) (y : Representation.IndV H.subtype ρ) :
    T0 ρ B (MonoidAlgebra.single g (1 : k) ⊗ₜ v) y = B v (Phi ρ y g) := by
  simp [T0, Bg]


noncomputable def BG (hB2 : ∀ (h : H) (v w : V), B (ρ h v) w = B v (ρ h⁻¹ w)) : Representation.IndV H.subtype ρ →ₗ[k]
    Representation.IndV H.subtype ρ →ₛₗ[starRingEnd k] k :=
  Representation.Coinvariants.lift _ (T0 ρ B) fun h => by
    refine LinearMap.ext fun t => ?_
    induction t using tens_ind with
    | h0 => simp
    | hadd x y hx hy => simp only [map_add, LinearMap.comp_apply] at *; rw [hx, hy]
    | hgen g v =>
      rw [LinearMap.comp_apply, act_gen]
      refine LinearMap.ext fun y => ?_
      rw [T0_gen, T0_gen, Phi_left, hB2, ← Module.End.mul_apply, ← map_mul, inv_mul_cancel, map_one,
        Module.End.one_apply]

lemma BG_mk (hB2 : ∀ (h : H) (v w : V), B (ρ h v) w = B v (ρ h⁻¹ w)) (g : G) (v : V) (y : Representation.IndV H.subtype ρ) :
    BG ρ B hB2 (Representation.IndV.mk H.subtype ρ g v) y = B v (Phi ρ y g) := by
  simp only [BG, Representation.IndV.mk, LinearMap.comp_apply, TensorProduct.mk_apply,
    Representation.Coinvariants.lift_mk]
  exact T0_gen ρ B g v y

lemma key_c (hB2 : ∀ (h : H) (v w : V), B (ρ h v) w = B v (ρ h⁻¹ w)) (x : G) (v w : V) :
    B v (c ρ x w) = B (c ρ x⁻¹ v) w := by
  by_cases hx : x ∈ H
  · rw [c_of_mem ρ hx, c_of_mem ρ (H.inv_mem hx), hB2]
    congr 3; ext; simp
  · rw [c_of_not_mem ρ hx, c_of_not_mem ρ (fun h => hx (by simpa using H.inv_mem h))]
    simp

end form


open Classical in
noncomputable def r (H : Subgroup G) (g : G) : G := (Quotient.mk (QuotientGroup.rightRel H) g).out

lemma r_spec (g : G) : r H g * g⁻¹ ∈ H := by
  have h1 := Quotient.mk_out (s := QuotientGroup.rightRel H) g
  have h2 : g * (r H g)⁻¹ ∈ H := QuotientGroup.rightRel_apply.1 h1
  simpa using H.inv_mem h2

lemma r_eq {s g : G} (h : s * g⁻¹ ∈ H) : r H s = r H g := by
  unfold r
  congr 1
  exact Quotient.sound (QuotientGroup.rightRel_apply.2 (by simpa using H.inv_mem h))

lemma r_idem (g : G) : r H (r H g) = r H g := r_eq (r_spec g)

noncomputable def Psi0 : TensorProduct k k[G] V →ₗ[k] (G →₀ V) :=
  TensorProduct.lift ((Finsupp.lsum k fun g => (LinearMap.id : k →ₗ[k] k).smulRight
    ((Finsupp.lsingle (r H g)) ∘ₗ c ρ (r H g * g⁻¹))) ∘ₗ
    (MonoidAlgebra.coeffLinearEquiv k).toLinearMap)

lemma Psi0_gen (g : G) (v : V) :
    Psi0 ρ (MonoidAlgebra.single g (1 : k) ⊗ₜ v) = Finsupp.single (r H g) (c ρ (r H g * g⁻¹) v) := by
  simp [Psi0]

noncomputable def Theta : (G →₀ V) →ₗ[k] Representation.IndV H.subtype ρ :=
  Finsupp.lsum k fun g => Representation.IndV.mk H.subtype ρ g

lemma Theta_Psi0 (t : TensorProduct k k[G] V) :
    Theta ρ (Psi0 ρ t) = Representation.Coinvariants.mk _ t := by
  induction t using tens_ind with
  | h0 => simp
  | hadd x y hx hy => rw [map_add, map_add, hx, hy, map_add]
  | hgen g v =>
    rw [Psi0_gen]
    simp only [Theta, Finsupp.lsum_single]
    rw [c_of_mem ρ (r_spec g)]
    have := mk_shift ρ ⟨r H g * g⁻¹, r_spec g⟩ g v
    simp only [inv_mul_cancel_right] at this
    exact this

open Classical in
lemma Psi0_apply (t : TensorProduct k k[G] V) (s : G) :
    Psi0 ρ t s = if r H s = s then Phi ρ (Representation.Coinvariants.mk _ t) s else 0 := by
  induction t using tens_ind with
  | h0 => simp
  | hadd x y hx hy => rw [map_add, Finsupp.add_apply, hx, hy, map_add]; split_ifs <;> simp
  | hgen g v =>
    rw [Psi0_gen, Finsupp.single_apply]
    have hP := Phi_mk ρ g v s
    simp only [Representation.IndV.mk, LinearMap.comp_apply, TensorProduct.mk_apply] at hP
    rw [hP]
    by_cases hs : r H s = s
    · rw [if_pos hs]
      by_cases hg : r H g = s
      · rw [if_pos hg, hg]
      · rw [if_neg hg]
        rw [c_of_not_mem ρ (fun h => hg (by rw [← r_eq h, hs])), LinearMap.zero_apply]
    · rw [if_neg hs, if_neg]
      intro hg
      exact hs (by rw [← hg, r_idem])

lemma Phi_inj (x : Representation.IndV H.subtype ρ) (hx : Phi ρ x = 0) : x = 0 := by
  obtain ⟨t, rfl⟩ := Representation.Coinvariants.mk_surjective _ x
  have : Psi0 ρ t = 0 := by
    ext s
    rw [Psi0_apply, hx]
    simp
  rw [← Theta_Psi0, this, map_zero]

end OMA.P_mo_59299

theorem OMA.solution : type_of% @OMA.S_mo_59299.main := by
  intro k G V _ _ _ H _ _ ρ B hB1 hB2
  have hc : ∀ (x : G) (v w : V), B v (OMA.P_mo_59299.c ρ x w) = B (OMA.P_mo_59299.c ρ x⁻¹ v) w :=
    OMA.P_mo_59299.key_c ρ B hB2
  refine ⟨OMA.P_mo_59299.BG ρ B hB2, ?_, ?_, ?_, ?_⟩
  · intro x
    induction x using OMA.P_mo_59299.ind_ind with
    | h0 => intro y; simp
    | hadd x x' hx hx' => intro y; rw [map_add, LinearMap.add_apply, star_add, hx, hx', map_add]
    | hgen g v =>
      intro y
      induction y using OMA.P_mo_59299.ind_ind with
      | h0 => simp
      | hadd y y' hy hy' => rw [map_add, star_add, hy, hy', map_add, LinearMap.add_apply]
      | hgen g' w =>
        rw [OMA.P_mo_59299.BG_mk, OMA.P_mo_59299.BG_mk, OMA.P_mo_59299.Phi_mk,
          OMA.P_mo_59299.Phi_mk, hc, hB1, mul_inv_rev, inv_inv]
  · intro g x
    induction x using OMA.P_mo_59299.ind_ind with
    | h0 => intro y; simp
    | hadd x x' hx hx' => intro y; rw [map_add, map_add, LinearMap.add_apply, hx, hx', map_add,
        LinearMap.add_apply]
    | hgen g1 v =>
      intro y
      induction y using OMA.P_mo_59299.ind_ind with
      | h0 => simp
      | hadd y y' hy hy' => rw [map_add, hy, hy', map_add, map_add]
      | hgen g2 w =>
        rw [Representation.ind_mk, Representation.ind_mk, OMA.P_mo_59299.BG_mk,
          OMA.P_mo_59299.BG_mk, OMA.P_mo_59299.Phi_mk, OMA.P_mo_59299.Phi_mk]
        congr 3
        group
  · intro v w
    rw [OMA.P_mo_59299.BG_mk, OMA.P_mo_59299.Phi_mk, mul_inv_cancel, OMA.P_mo_59299.c_one]
    rfl
  · intro hB x hx
    have key : ∀ (x : Representation.IndV H.subtype ρ) (g' : G) (w : V), OMA.P_mo_59299.BG ρ B hB2 x
        (Representation.IndV.mk H.subtype ρ g' w) = B (OMA.P_mo_59299.Phi ρ x g') w := by
      intro x
      induction x using OMA.P_mo_59299.ind_ind with
      | h0 => intro g' w; simp
      | hadd x x' hx hx' =>
        intro g' w
        rw [map_add, LinearMap.add_apply, hx g' w, hx' g' w, map_add, Pi.add_apply, map_add,
          LinearMap.add_apply]
      | hgen g v =>
        intro g' w
        rw [OMA.P_mo_59299.BG_mk, OMA.P_mo_59299.Phi_mk, OMA.P_mo_59299.Phi_mk, hc, mul_inv_rev,
          inv_inv]
    apply OMA.P_mo_59299.Phi_inj ρ
    funext g'
    apply hB
    intro w
    rw [← key]
    exact hx _
