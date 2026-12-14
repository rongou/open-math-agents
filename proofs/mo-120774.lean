import OMAStatements.S_mo_120774

open OMA.S_mo_120774

namespace OMA.P_mo_120774

open Polynomial

lemma sep_comp (p : Polynomial ℂ) (u v : ℂ) (hu : u ≠ 0) (hp : p.Separable) :
    (p.comp (C u * X + C v)).Separable := by
  rw [separable_def] at hp ⊢
  obtain ⟨a, b, hab⟩ := hp
  have h1 := congrArg (fun r : Polynomial ℂ => r.comp (C u * X + C v)) hab
  simp only [add_comp, mul_comp, one_comp] at h1
  have h2 : (C u⁻¹ : Polynomial ℂ) * C u = 1 := by
    rw [← C_mul, inv_mul_cancel₀ hu, C_1]
  have hd : derivative (C u * X + C v : Polynomial ℂ) = C u := by simp
  rw [derivative_comp, hd]
  refine ⟨a.comp (C u * X + C v), b.comp (C u * X + C v) * C u⁻¹, ?_⟩
  linear_combination h1 + (b.comp (C u * X + C v) * (derivative p).comp (C u * X + C v)) * h2

def phi (a : Fin 4 → ℂ) : Fin 4 → ℂ := fun i => (-1) ^ (i : ℕ) * a i

lemma phi_phi (a : Fin 4 → ℂ) : phi (phi a) = a := by
  funext i
  simp only [phi]
  rw [← mul_assoc, ← mul_pow]
  simp

lemma poly_phi (a : Fin 4 → ℂ) : poly 4 (phi a) = (poly 4 a).comp (C (-1) * X + C 0) := by
  simp [poly, Fin.sum_univ_four, phi]
  ring

lemma phi_mem (a : Fin 4 → ℂ) (ha : a ∈ configSpace 4) : phi a ∈ configSpace 4 := by
  show (poly 4 (phi a)).Separable
  rw [poly_phi]
  exact sep_comp _ (-1) 0 (by norm_num) ha

def Phi (a : configSpace 4) : configSpace 4 := ⟨phi a.1, phi_mem a.1 a.2⟩

lemma Phi_Phi (a : configSpace 4) : Phi (Phi a) = a := Subtype.ext (phi_phi a.1)

lemma phi_eq : phi = fun (a : Fin 4 → ℂ) (i : Fin 4) => (-1 : ℂ) ^ (i : ℕ) * a i := rfl

lemma phi_cont : Continuous phi := by
  rw [phi_eq]; fun_prop

lemma phi_diff : Differentiable ℂ phi := by
  rw [phi_eq]; fun_prop

lemma Phi_cont : Continuous Phi := (phi_cont.comp continuous_subtype_val).subtype_mk _

def g (t : ℂ) : Fin 4 → ℂ := fun i =>
  if i = 0 then t ^ 4 - 1 else if i = 1 then 4 * t ^ 3 else if i = 2 then 6 * t ^ 2 else 4 * t

lemma poly_g (t : ℂ) :
    poly 4 (g t) = (X ^ 4 - C 1 : Polynomial ℂ).comp (C 1 * X + C t) := by
  have e4 : (C (4 : ℂ) : Polynomial ℂ) = 4 := map_ofNat C 4
  have e6 : (C (6 : ℂ) : Polynomial ℂ) = 6 := map_ofNat C 6
  simp [poly, Fin.sum_univ_four, g]
  rw [e4, e6]
  ring

lemma g_mem (t : ℂ) : g t ∈ configSpace 4 := by
  show (poly 4 (g t)).Separable
  rw [poly_g]
  exact sep_comp _ 1 t one_ne_zero (separable_X_pow_sub_C 1 (by norm_num) one_ne_zero)

lemma g_cont : Continuous g := by
  apply continuous_pi
  intro i
  simp only [g]
  split_ifs <;> fun_prop

def b : configSpace 4 := ⟨g 0, g_mem 0⟩

def c : configSpace 4 := ⟨g 1, g_mem 1⟩

lemma Phi_b : Phi b = b := by
  apply Subtype.ext
  funext i
  show phi (g 0) i = g 0 i
  fin_cases i <;> simp [phi, g]

lemma Phi_c_ne : Phi c ≠ c := by
  intro h
  have h1 : phi (g 1) 1 = g 1 1 := congrFun (congrArg Subtype.val h) 1
  norm_num [phi, g] at h1

noncomputable def pth : Path b c where
  toFun t := ⟨g ((t : ℝ) : ℂ), g_mem _⟩
  continuous_toFun :=
    (g_cont.comp (Complex.continuous_ofReal.comp continuous_subtype_val)).subtype_mk _
  source' := by
    apply Subtype.ext
    simp [b]
  target' := by
    apply Subtype.ext
    simp [c]

lemma cast_hom {T : Type} [TopologicalSpace T] {x x' y : T} (h : x' = x) (γ γ' : Path x y)
    (hh : γ.Homotopic γ') : (γ.cast h rfl).Homotopic (γ'.cast h rfl) := by
  subst h
  exact hh

noncomputable def mapP {y : configSpace 4} (γ : Path b y) : Path b (Phi y) :=
  (γ.map Phi_cont).cast Phi_b.symm rfl

lemma mapP_apply {y : configSpace 4} (γ : Path b y) (t : unitInterval) :
    mapP γ t = Phi (γ t) := rfl

lemma mapP_hom {y : configSpace 4} (γ γ' : Path b y) (h : γ.Homotopic γ') :
    (mapP γ).Homotopic (mapP γ') :=
  cast_hom _ _ _ (h.map ⟨Phi, Phi_cont⟩)

noncomputable def F (x : UCover 4 b) : UCover 4 b :=
  ⟨Phi x.pt, Quotient.lift (fun γ => Quotient.mk (Path.Homotopic.setoid b (Phi x.pt)) (mapP γ))
    (fun γ γ' h => Quotient.sound (mapP_hom γ γ' h)) x.cls⟩

lemma mk_eq {p p' : configSpace 4} (h : p = p') (γ : Path b p) (γ' : Path b p')
    (hg : ∀ t, γ t = γ' t) :
    (⟨p, Quotient.mk _ γ⟩ : UCover 4 b) = ⟨p', Quotient.mk _ γ'⟩ := by
  subst h
  have : γ = γ' := Path.ext (funext hg)
  rw [this]

lemma F_F (x : UCover 4 b) : F (F x) = x := by
  obtain ⟨p, cl⟩ := x
  obtain ⟨γ, rfl⟩ := Quotient.exists_rep cl
  exact mk_eq (Phi_Phi p) (mapP (mapP γ)) γ (fun t => Phi_Phi (γ t))

lemma F_nbhd (x z : UCover 4 b) (U : Set (configSpace 4)) (hz : z ∈ nbhd 4 b x U) :
    F z ∈ nbhd 4 b (F x) (Phi ⁻¹' U) := by
  obtain ⟨px, clx⟩ := x
  obtain ⟨pz, clz⟩ := z
  obtain ⟨γ, δ, hγ, hδ, hcl⟩ := hz
  dsimp only at γ δ hγ hδ hcl
  subst hγ
  subst hcl
  have hpath : mapP (γ.trans δ) = (mapP γ).trans (δ.map Phi_cont) := by
    apply Path.ext
    funext t
    show Phi ((γ.trans δ) t) = ((mapP γ).trans (δ.map Phi_cont)) t
    rw [Path.trans_apply, Path.trans_apply]
    split_ifs <;> rfl
  refine ⟨mapP γ, δ.map Phi_cont, rfl, ?_, ?_⟩
  · intro s
    show Phi (Phi (δ s)) ∈ U
    rw [Phi_Phi]
    exact hδ s
  · exact congrArg (Quotient.mk (Path.Homotopic.setoid b (Phi pz))) hpath

lemma F_pre (y : UCover 4 b) (U : Set (configSpace 4)) :
    F ⁻¹' (nbhd 4 b y U) = nbhd 4 b (F y) (Phi ⁻¹' U) := by
  ext z
  constructor
  · intro hz
    have h := F_nbhd y (F z) U hz
    rw [F_F] at h
    exact h
  · intro hz
    have h := F_nbhd (F y) z (Phi ⁻¹' U) hz
    rw [F_F] at h
    have hU : Phi ⁻¹' (Phi ⁻¹' U) = U := by
      ext a
      simp only [Set.mem_preimage, Phi_Phi]
    rw [hU] at h
    exact h

lemma F_cont : Continuous F := by
  apply continuous_generateFrom_iff.mpr
  rintro W ⟨y, U, hU, hy, rfl⟩
  rw [F_pre]
  apply TopologicalSpace.isOpen_generateFrom_of_mem
  refine ⟨F y, Phi ⁻¹' U, hU.preimage Phi_cont, ?_, rfl⟩
  show Phi (Phi y.pt) ∈ U
  rw [Phi_Phi]
  exact hy

noncomputable def Fh : UCover 4 b ≃ₜ UCover 4 b where
  toFun := F
  invFun := F
  left_inv := F_F
  right_inv := F_F
  continuous_toFun := F_cont
  continuous_invFun := F_cont

lemma F_holo : IsHolo 4 b F := by
  intro U s _ _ _ hpt
  refine phi_diff.differentiableOn.congr (fun a ha => ?_)
  show phi ((s a).pt : Fin 4 → ℂ) = phi a
  rw [hpt a ha]

end OMA.P_mo_120774

open OMA.P_mo_120774

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_120774.main) := by
  intro h
  have h1 := (h 4 le_rfl OMA.P_mo_120774.b Fh).mp ⟨F_holo, F_holo⟩
    ⟨c, Quotient.mk _ pth⟩
  exact Phi_c_ne h1
