import OMAStatements.S_mo_188003

namespace Scratch188003

open CategoryTheory Limits Simplicial SSet HomotopicalAlgebra

universe u

/-- generic horn filler against a map with the RLP w.r.t. horn inclusions -/
lemma exists_filler {E B : SSet.{u}} (p : E ⟶ B) (hp : modelCategoryQuillen.J.rlp p)
    {n : ℕ} {i : Fin (n + 2)} (f : ∀ (j : Fin (n + 2)) (_ : j ≠ i), (Δ[n] : SSet.{u}) ⟶ E)
    (hf : horn.IsCompatible f) (s : (Δ[n + 1] : SSet.{u}) ⟶ B)
    (hs : ∀ j hj, f j hj ≫ p = stdSimplex.δ j ≫ s) :
    ∃ T : (Δ[n + 1] : SSet.{u}) ⟶ E, (∀ j hj, stdSimplex.δ j ≫ T = f j hj) ∧ T ≫ p = s := by
  have sq : CommSq hf.desc Λ[n + 1, i].ι p s := ⟨by
    apply horn.hom_ext'
    intro j hj
    rw [horn.IsCompatible.ι_desc_assoc, horn.ι_ι_assoc, hs]⟩
  have := hp _ (modelCategoryQuillen.horn_ι_mem_J (n + 1) i)
  refine ⟨sq.lift, fun j hj => ?_, sq.fac_right⟩
  rw [← horn.ι_ι i j hj, Category.assoc, sq.fac_left, horn.IsCompatible.ι_desc]

lemma fill11 {E B : SSet.{u}} (p : E ⟶ B) (hp : modelCategoryQuillen.J.rlp p)
    (t : (Δ[0] : SSet.{u}) ⟶ E) (s : (Δ[1] : SSet.{u}) ⟶ B)
    (h : t ≫ p = stdSimplex.δ (0 : Fin 2) ≫ s) :
    ∃ x : (Δ[1] : SSet.{u}) ⟶ E, stdSimplex.δ (0 : Fin 2) ≫ x = t ∧ x ≫ p = s := by
  obtain ⟨T, hT, hTp⟩ := exists_filler p hp (n := 0) (i := (1 : Fin 2)) (fun _ _ => t)
    (by simp) s (by
      intro j hj
      fin_cases j
      · exact h
      · exact absurd rfl hj)
  exact ⟨T, hT 0 (by decide), hTp⟩

lemma fill20 {E B : SSet.{u}} (p : E ⟶ B) (hp : modelCategoryQuillen.J.rlp p)
    (x1 x2 : (Δ[1] : SSet.{u}) ⟶ E)
    (hc : stdSimplex.δ (1 : Fin 2) ≫ x1 = stdSimplex.δ (1 : Fin 2) ≫ x2)
    (s : (Δ[2] : SSet.{u}) ⟶ B)
    (h1 : x1 ≫ p = stdSimplex.δ (1 : Fin 3) ≫ s) (h2 : x2 ≫ p = stdSimplex.δ (2 : Fin 3) ≫ s) :
    ∃ T : (Δ[2] : SSet.{u}) ⟶ E, stdSimplex.δ (1 : Fin 3) ≫ T = x1 ∧
      stdSimplex.δ (2 : Fin 3) ≫ T = x2 ∧ T ≫ p = s := by
  obtain ⟨T, hT, hTp⟩ := exists_filler p hp (n := 1) (i := (0 : Fin 3))
    (fun j _ => ![x1, x1, x2] j)
    (by
      rw [horn.isCompatible_iff]
      intro j k hj hk hjk
      fin_cases j <;> fin_cases k <;>
        first
        | exact absurd rfl hj
        | exact absurd rfl hk
        | exact absurd hjk (by decide)
        | exact hc) s (by
      intro j hj
      fin_cases j
      · exact absurd rfl hj
      · exact h1
      · exact h2)
  exact ⟨T, hT 1 (by decide), hT 2 (by decide), hTp⟩

lemma fill22 {E B : SSet.{u}} (p : E ⟶ B) (hp : modelCategoryQuillen.J.rlp p)
    (x0 x1 : (Δ[1] : SSet.{u}) ⟶ E)
    (hc : stdSimplex.δ (0 : Fin 2) ≫ x0 = stdSimplex.δ (0 : Fin 2) ≫ x1)
    (s : (Δ[2] : SSet.{u}) ⟶ B)
    (h0 : x0 ≫ p = stdSimplex.δ (0 : Fin 3) ≫ s) (h1 : x1 ≫ p = stdSimplex.δ (1 : Fin 3) ≫ s) :
    ∃ T : (Δ[2] : SSet.{u}) ⟶ E, stdSimplex.δ (0 : Fin 3) ≫ T = x0 ∧
      stdSimplex.δ (1 : Fin 3) ≫ T = x1 ∧ T ≫ p = s := by
  obtain ⟨T, hT, hTp⟩ := exists_filler p hp (n := 1) (i := (2 : Fin 3))
    (fun j _ => ![x0, x1, x1] j)
    (by
      rw [horn.isCompatible_iff]
      intro j k hj hk hjk
      fin_cases j <;> fin_cases k <;>
        first
        | exact absurd rfl hj
        | exact absurd rfl hk
        | exact absurd hjk (by decide)
        | exact hc) s (by
      intro j hj
      fin_cases j
      · exact h0
      · exact h1
      · exact absurd rfl hj)
  exact ⟨T, hT 0 (by decide), hT 1 (by decide), hTp⟩

lemma fill30 {E B : SSet.{u}} (p : E ⟶ B) (hp : modelCategoryQuillen.J.rlp p)
    (t1 t2 t3 : (Δ[2] : SSet.{u}) ⟶ E)
    (h12 : stdSimplex.δ (1 : Fin 3) ≫ t1 = stdSimplex.δ (1 : Fin 3) ≫ t2)
    (h13 : stdSimplex.δ (2 : Fin 3) ≫ t1 = stdSimplex.δ (1 : Fin 3) ≫ t3)
    (h23 : stdSimplex.δ (2 : Fin 3) ≫ t2 = stdSimplex.δ (2 : Fin 3) ≫ t3)
    (s : (Δ[3] : SSet.{u}) ⟶ B)
    (hp1 : t1 ≫ p = stdSimplex.δ (1 : Fin 4) ≫ s) (hp2 : t2 ≫ p = stdSimplex.δ (2 : Fin 4) ≫ s)
    (hp3 : t3 ≫ p = stdSimplex.δ (3 : Fin 4) ≫ s) :
    ∃ T : (Δ[3] : SSet.{u}) ⟶ E, stdSimplex.δ (1 : Fin 4) ≫ T = t1 ∧
      stdSimplex.δ (2 : Fin 4) ≫ T = t2 ∧ stdSimplex.δ (3 : Fin 4) ≫ T = t3 ∧ T ≫ p = s := by
  obtain ⟨T, hT, hTp⟩ := exists_filler p hp (n := 2) (i := (0 : Fin 4))
    (fun j _ => ![t1, t1, t2, t3] j)
    (by
      rw [horn.isCompatible_iff]
      intro j k hj hk hjk
      fin_cases j <;> fin_cases k <;>
        first
        | exact absurd rfl hj
        | exact absurd rfl hk
        | exact absurd hjk (by decide)
        | exact h12
        | exact h13
        | exact h23) s (by
      intro j hj
      fin_cases j
      · exact absurd rfl hj
      · exact hp1
      · exact hp2
      · exact hp3)
  exact ⟨T, hT 1 (by decide), hT 2 (by decide), hT 3 (by decide), hTp⟩

-- cosimplicial identities with numerals
lemma d00 : stdSimplex.{u}.δ (0 : Fin 2) ≫ stdSimplex.δ (1 : Fin 3) =
    stdSimplex.δ (0 : Fin 2) ≫ stdSimplex.δ (0 : Fin 3) :=
  CosimplicialObject.δ_comp_δ (X := stdSimplex.{u}) (n := 0) (i := 0) (j := 0) (le_refl _)
lemma e00 : stdSimplex.{u}.δ (0 : Fin 3) ≫ stdSimplex.δ (1 : Fin 4) =
    stdSimplex.δ (0 : Fin 3) ≫ stdSimplex.δ (0 : Fin 4) :=
  CosimplicialObject.δ_comp_δ (X := stdSimplex.{u}) (n := 1) (i := 0) (j := 0) (le_refl _)
lemma e01 : stdSimplex.{u}.δ (0 : Fin 3) ≫ stdSimplex.δ (2 : Fin 4) =
    stdSimplex.δ (1 : Fin 3) ≫ stdSimplex.δ (0 : Fin 4) :=
  CosimplicialObject.δ_comp_δ (X := stdSimplex.{u}) (n := 1) (i := 0) (j := 1) (by decide)
lemma e02 : stdSimplex.{u}.δ (0 : Fin 3) ≫ stdSimplex.δ (3 : Fin 4) =
    stdSimplex.δ (2 : Fin 3) ≫ stdSimplex.δ (0 : Fin 4) :=
  CosimplicialObject.δ_comp_δ (X := stdSimplex.{u}) (n := 1) (i := 0) (j := 2) (by decide)
lemma s2_0 : stdSimplex.{u}.δ (0 : Fin 3) ≫ stdSimplex.σ (0 : Fin 2) = 𝟙 _ :=
  CosimplicialObject.δ_comp_σ_self (X := stdSimplex.{u}) (n := 1) (i := 0)
lemma s2_1 : stdSimplex.{u}.δ (1 : Fin 3) ≫ stdSimplex.σ (0 : Fin 2) = 𝟙 _ :=
  CosimplicialObject.δ_comp_σ_succ (X := stdSimplex.{u}) (n := 1) (i := 0)
lemma s3_0 : stdSimplex.{u}.δ (0 : Fin 4) ≫ stdSimplex.σ (0 : Fin 3) = 𝟙 _ :=
  CosimplicialObject.δ_comp_σ_self (X := stdSimplex.{u}) (n := 2) (i := 0)
lemma s3_1 : stdSimplex.{u}.δ (1 : Fin 4) ≫ stdSimplex.σ (0 : Fin 3) = 𝟙 _ :=
  CosimplicialObject.δ_comp_σ_succ (X := stdSimplex.{u}) (n := 2) (i := 0)
lemma s3_2 : stdSimplex.{u}.δ (2 : Fin 4) ≫ stdSimplex.σ (0 : Fin 3) =
    stdSimplex.σ (0 : Fin 2) ≫ stdSimplex.δ (1 : Fin 3) :=
  CosimplicialObject.δ_comp_σ_of_gt (X := stdSimplex.{u}) (n := 1) (i := 1) (j := 0) (by decide)
lemma s3_3 : stdSimplex.{u}.δ (3 : Fin 4) ≫ stdSimplex.σ (0 : Fin 3) =
    stdSimplex.σ (0 : Fin 2) ≫ stdSimplex.δ (2 : Fin 3) :=
  CosimplicialObject.δ_comp_σ_of_gt (X := stdSimplex.{u}) (n := 1) (i := 2) (j := 0) (by decide)

/-- The base-point inclusion into any quotient of `Δ[2]` identifying its three edges
(with the corresponding universal property) is an anodyne extension. -/
theorem anodyne_of_quot {D : SSet.{u}} (π : (Δ[2] : SSet.{u}) ⟶ D) [Epi π]
    (hdesc : ∀ {E : SSet.{u}} (g : (Δ[2] : SSet.{u}) ⟶ E),
      stdSimplex.δ (1 : Fin 3) ≫ g = stdSimplex.δ (0 : Fin 3) ≫ g →
      stdSimplex.δ (2 : Fin 3) ≫ g = stdSimplex.δ (0 : Fin 3) ≫ g →
      ∃ l : D ⟶ E, π ≫ l = g)
    (hπ1 : stdSimplex.δ (1 : Fin 3) ≫ π = stdSimplex.δ (0 : Fin 3) ≫ π)
    (hπ2 : stdSimplex.δ (2 : Fin 3) ≫ π = stdSimplex.δ (0 : Fin 3) ≫ π) :
    anodyneExtensions (stdSimplex.{u}.δ (0 : Fin 2) ≫ stdSimplex.δ (0 : Fin 3) ≫ π) := by
  intro E B p hp
  constructor
  intro t b sq
  have hw := sq.w
  simp only [Category.assoc] at hw
  -- the triangle of B and its edge
  have hB1 : stdSimplex.δ (1 : Fin 3) ≫ π ≫ b = stdSimplex.δ (0 : Fin 3) ≫ π ≫ b := by
    rw [reassoc_of% hπ1]
  have hB2 : stdSimplex.δ (2 : Fin 3) ≫ π ≫ b = stdSimplex.δ (0 : Fin 3) ≫ π ≫ b := by
    rw [reassoc_of% hπ2]
  -- step 1
  obtain ⟨x, hx0, hxp⟩ := fill11 p hp t (stdSimplex.δ (0 : Fin 3) ≫ π ≫ b) hw
  -- step 2
  obtain ⟨τ, hτ1, hτ2, hτp⟩ := fill20 p hp x x rfl (π ≫ b) (by rw [hxp, hB1]) (by rw [hxp, hB2])
  -- step 3
  have hy0 : stdSimplex.δ (0 : Fin 2) ≫ stdSimplex.δ (0 : Fin 3) ≫ τ = stdSimplex.δ (0 : Fin 2) ≫ x := by
    rw [← reassoc_of% d00, hτ1]
  obtain ⟨κ, hκ0, hκ1, hκp⟩ := fill22 p hp (stdSimplex.δ (0 : Fin 3) ≫ τ) x hy0
    (stdSimplex.σ (0 : Fin 2) ≫ stdSimplex.δ (0 : Fin 3) ≫ π ≫ b)
    (by rw [Category.assoc, hτp, reassoc_of% s2_0])
    (by rw [hxp, reassoc_of% s2_1])
  -- step 4
  obtain ⟨Θ, hΘ1, hΘ2, hΘ3, hΘp⟩ := fill30 p hp τ κ κ (by rw [hτ1, hκ1]) (by rw [hτ2, hκ1]) rfl
    (stdSimplex.σ (0 : Fin 3) ≫ π ≫ b)
    (by rw [hτp, reassoc_of% s3_1])
    (by rw [hκp, reassoc_of% s3_2, hB1])
    (by rw [hκp, reassoc_of% s3_3, hB2])
  have f0 : stdSimplex.δ (0 : Fin 3) ≫ stdSimplex.δ (0 : Fin 4) ≫ Θ = stdSimplex.δ (0 : Fin 3) ≫ τ := by
    rw [← reassoc_of% e00, hΘ1]
  have f1 : stdSimplex.δ (1 : Fin 3) ≫ stdSimplex.δ (0 : Fin 4) ≫ Θ = stdSimplex.δ (0 : Fin 3) ≫ τ := by
    rw [← reassoc_of% e01, hΘ2, hκ0]
  have f2 : stdSimplex.δ (2 : Fin 3) ≫ stdSimplex.δ (0 : Fin 4) ≫ Θ = stdSimplex.δ (0 : Fin 3) ≫ τ := by
    rw [← reassoc_of% e02, hΘ3, hκ0]
  obtain ⟨l, hl⟩ := hdesc (stdSimplex.δ (0 : Fin 4) ≫ Θ) (by rw [f1, f0]) (by rw [f2, f0])
  refine ⟨⟨{ l := l, fac_left := ?_, fac_right := ?_ }⟩⟩
  · rw [Category.assoc, Category.assoc, hl, f0, hy0, hx0]
  · rw [← cancel_epi π, reassoc_of% hl, hΘp, reassoc_of% s3_0]

/-! the concrete dunce hat -/
noncomputable abbrev D1 : SSet.{u} :=
  coequalizer (stdSimplex.{u}.δ (1 : Fin 3)) (stdSimplex.{u}.δ (0 : Fin 3))
noncomputable abbrev π1 : (Δ[2] : SSet.{u}) ⟶ D1 := coequalizer.π _ _
noncomputable abbrev D : SSet.{u} :=
  coequalizer (stdSimplex.{u}.δ (2 : Fin 3) ≫ π1) (stdSimplex.{u}.δ (0 : Fin 3) ≫ π1)
noncomputable abbrev π2 : D1.{u} ⟶ D := coequalizer.π _ _
noncomputable abbrev πD : (Δ[2] : SSet.{u}) ⟶ D := π1 ≫ π2
noncomputable abbrev base : (Δ[0] : SSet.{u}) ⟶ D :=
  stdSimplex.{u}.δ (0 : Fin 2) ≫ stdSimplex.δ (0 : Fin 3) ≫ πD

lemma D_cond1 : stdSimplex.{u}.δ (1 : Fin 3) ≫ πD = stdSimplex.δ (0 : Fin 3) ≫ πD := by
  have := coequalizer.condition (stdSimplex.{u}.δ (1 : Fin 3)) (stdSimplex.{u}.δ (0 : Fin 3))
  rw [← Category.assoc, ← Category.assoc, this]

lemma D_cond2 : stdSimplex.{u}.δ (2 : Fin 3) ≫ πD = stdSimplex.δ (0 : Fin 3) ≫ πD := by
  have := coequalizer.condition (stdSimplex.{u}.δ (2 : Fin 3) ≫ π1) (stdSimplex.{u}.δ (0 : Fin 3) ≫ π1)
  simpa only [Category.assoc] using this

lemma D_desc {E : SSet.{u}} (g : (Δ[2] : SSet.{u}) ⟶ E)
    (h1 : stdSimplex.δ (1 : Fin 3) ≫ g = stdSimplex.δ (0 : Fin 3) ≫ g)
    (h2 : stdSimplex.δ (2 : Fin 3) ≫ g = stdSimplex.δ (0 : Fin 3) ≫ g) :
    ∃ l : D ⟶ E, πD ≫ l = g := by
  refine ⟨coequalizer.desc (coequalizer.desc g h1) (by simpa using h2), ?_⟩
  simp

theorem base_anodyne : anodyneExtensions base.{u} :=
  anodyne_of_quot πD D_desc D_cond1 D_cond2

/-! sealed versions (plain `def`s, so that `rw`/`simp` do not unfold them) -/
noncomputable def DH : SSet.{u} := D
noncomputable def πH : (Δ[2] : SSet.{u}) ⟶ DH := πD
instance : Epi πH.{u} := inferInstanceAs (Epi πD)
lemma H_cond1 : SSet.stdSimplex.{u}.δ (1 : Fin 3) ≫ πH = SSet.stdSimplex.δ (0 : Fin 3) ≫ πH :=
  D_cond1
lemma H_cond2 : SSet.stdSimplex.{u}.δ (2 : Fin 3) ≫ πH = SSet.stdSimplex.δ (0 : Fin 3) ≫ πH :=
  D_cond2
lemma H_desc {E : SSet.{u}} (g : (Δ[2] : SSet.{u}) ⟶ E)
    (h1 : SSet.stdSimplex.δ (1 : Fin 3) ≫ g = SSet.stdSimplex.δ (0 : Fin 3) ≫ g)
    (h2 : SSet.stdSimplex.δ (2 : Fin 3) ≫ g = SSet.stdSimplex.δ (0 : Fin 3) ≫ g) :
    ∃ l : DH ⟶ E, πH ≫ l = g := D_desc g h1 h2
noncomputable def baseH : (Δ[0] : SSet.{u}) ⟶ DH :=
  SSet.stdSimplex.{u}.δ (0 : Fin 2) ≫ SSet.stdSimplex.δ (0 : Fin 3) ≫ πH

theorem baseH_anodyne : anodyneExtensions baseH.{u} :=
  anodyne_of_quot πH H_desc H_cond1 H_cond2

/-! ### the base point inclusion is not a relative `J`-cell complex -/

lemma smap_comp {a b c : SimplexCategory} (f : a ⟶ b) (g : b ⟶ c) :
    SSet.stdSimplex.{u}.map (f ≫ g) = SSet.stdSimplex.map f ≫ SSet.stdSimplex.map g :=
  Functor.map_comp _ _ _

lemma smap_id (a : SimplexCategory) :
    SSet.stdSimplex.{u}.map (𝟙 a) = 𝟙 _ :=
  CategoryTheory.Functor.map_id _ _

/-- a detecting simplicial set: `n`-simplices are relations on `Fin (n+1)` -/
def Z : SSet.{u} where
  obj n := Fin (n.unop.len + 1) → Fin (n.unop.len + 1) → ULift.{u} Prop
  map f := ↾fun R a b => R (f.unop.toOrderHom a) (f.unop.toOrderHom b)

def z0 : Z.{u}.obj (Opposite.op ⦋2⦌) := fun a b => ULift.up (a = b)

noncomputable def ψ : (Δ[2] : SSet.{u}) ⟶ Z := yonedaEquiv.symm z0

lemma map_ψ {m : SimplexCategory} (g : m ⟶ ⦋2⦌) :
    SSet.stdSimplex.{u}.map g ≫ ψ = yonedaEquiv.symm (Z.{u}.map g.op z0) :=
  yonedaEquiv_symm_naturality_left g z0

lemma Zmap_apply {m : SimplexCategory} (g : m ⟶ ⦋2⦌) (a b : Fin (m.len + 1)) :
    (Z.{u}.map g.op z0) a b = ULift.up (g.toOrderHom a = g.toOrderHom b) := rfl

lemma ψ_inj {m : SimplexCategory} (g g' : m ⟶ ⦋2⦌)
    (h : SSet.stdSimplex.{u}.map g ≫ ψ = SSet.stdSimplex.{u}.map g' ≫ ψ) (a b : Fin (m.len + 1)) :
    g.toOrderHom a = g.toOrderHom b ↔ g'.toOrderHom a = g'.toOrderHom b := by
  rw [map_ψ, map_ψ] at h
  have h2 := yonedaEquiv.symm.injective h
  have h3 := congrFun (congrFun h2 a) b
  rw [Zmap_apply, Zmap_apply] at h3
  exact Iff.of_eq (ULift.up_injective h3)

lemma δ_ψ (k : Fin 3) : SSet.stdSimplex.{u}.δ k ≫ ψ =
    yonedaEquiv.symm (show Z.{u}.obj (Opposite.op ⦋1⦌) from fun a b => ULift.up (a = b)) := by
  change SSet.stdSimplex.{u}.map (SimplexCategory.δ k) ≫ ψ = _
  rw [map_ψ]
  congr 1
  funext a b
  rw [Zmap_apply]
  congr 1
  exact propext ⟨fun h => (Fin.succAboveOrderEmb k).injective h, fun h => by rw [h]⟩

lemma exists_φ : ∃ φ : DH.{u} ⟶ Z, πH ≫ φ = ψ :=
  H_desc ψ (by rw [δ_ψ, δ_ψ]) (by rw [δ_ψ, δ_ψ])

lemma πH_inj {m : SimplexCategory} (g g' : m ⟶ ⦋2⦌)
    (h : SSet.stdSimplex.{u}.map g ≫ πH = SSet.stdSimplex.{u}.map g' ≫ πH) (a b : Fin (m.len + 1)) :
    g.toOrderHom a = g.toOrderHom b ↔ g'.toOrderHom a = g'.toOrderHom b := by
  obtain ⟨φ, hφ⟩ := exists_φ.{u}
  apply ψ_inj
  rw [← hφ, reassoc_of% h]

lemma exists_rep {m : SimplexCategory} (T : SSet.stdSimplex.{u}.obj m ⟶ DH) :
    ∃ g : m ⟶ ⦋2⦌, SSet.stdSimplex.{u}.map g ≫ πH = T := by
  have hepi : Epi (πH.{u}.app (Opposite.op m)) :=
    (NatTrans.epi_iff_epi_app' (Type u) πH.{u}).1 inferInstance _
  rw [epi_iff_surjective] at hepi
  obtain ⟨y, hy⟩ := hepi (SSet.yonedaEquiv T)
  refine ⟨SSet.stdSimplex.objEquiv y, ?_⟩
  apply SSet.yonedaEquiv.injective
  rw [SSet.yonedaEquiv_comp, SSet.yonedaEquiv_map, Equiv.symm_apply_apply, hy]

lemma vertex_eq (g : ⦋0⦌ ⟶ ⦋2⦌) : SSet.stdSimplex.{u}.map g ≫ πH = baseH := by
  have α1 := H_cond1.{u}
  have α2 := H_cond2.{u}
  have c2 : SimplexCategory.δ (0 : Fin 2) ≫ SimplexCategory.δ (0 : Fin 3) =
      SimplexCategory.const ⦋0⦌ ⦋2⦌ 2 := SimplexCategory.Hom.ext_zero_left _ _
  have c1 : SimplexCategory.δ (0 : Fin 2) ≫ SimplexCategory.δ (2 : Fin 3) =
      SimplexCategory.const ⦋0⦌ ⦋2⦌ 1 := SimplexCategory.Hom.ext_zero_left _ _
  have c1' : SimplexCategory.δ (1 : Fin 2) ≫ SimplexCategory.δ (0 : Fin 3) =
      SimplexCategory.const ⦋0⦌ ⦋2⦌ 1 := SimplexCategory.Hom.ext_zero_left _ _
  have c0 : SimplexCategory.δ (1 : Fin 2) ≫ SimplexCategory.δ (1 : Fin 3) =
      SimplexCategory.const ⦋0⦌ ⦋2⦌ 0 := SimplexCategory.Hom.ext_zero_left _ _
  have e2 : SSet.stdSimplex.{u}.map (SimplexCategory.const ⦋0⦌ ⦋2⦌ 2) ≫ πH = baseH := by
    rw [← c2, smap_comp, Category.assoc]; rfl
  have e1 : SSet.stdSimplex.{u}.map (SimplexCategory.const ⦋0⦌ ⦋2⦌ 1) ≫ πH = baseH := by
    rw [← c1, smap_comp, Category.assoc]
    exact congrArg (fun t => SSet.stdSimplex.{u}.δ (0 : Fin 2) ≫ t) α2
  have e0 : SSet.stdSimplex.{u}.map (SimplexCategory.const ⦋0⦌ ⦋2⦌ 0) ≫ πH = baseH := by
    rw [← e1, ← c0, ← c1', smap_comp, smap_comp, Category.assoc, Category.assoc]
    exact congrArg (fun t => SSet.stdSimplex.{u}.δ (1 : Fin 2) ≫ t) α1
  obtain ⟨k, rfl⟩ := SimplexCategory.exists_eq_const_of_zero g
  fin_cases k
  · exact e0
  · exact e1
  · exact e2

/-- the constant simplex at the base point -/
noncomputable def cst (m : SimplexCategory) : SSet.stdSimplex.{u}.obj m ⟶ DH :=
  SSet.stdSimplex.map (m.const ⦋0⦌ 0) ≫ baseH

lemma const_rep {m : SimplexCategory} (g : m ⟶ ⦋2⦌)
    (hg : ∀ a b, g.toOrderHom a = g.toOrderHom b) : SSet.stdSimplex.{u}.map g ≫ πH = cst m := by
  have : g = m.const ⦋0⦌ 0 ≫ SimplexCategory.const ⦋0⦌ ⦋2⦌ (g.toOrderHom 0) := by
    ext a
    exact congrArg Fin.val (hg a 0)
  rw [this, smap_comp, Category.assoc, vertex_eq]
  rfl

lemma cst_δ {n : ℕ} (i : Fin (n + 2)) : SSet.stdSimplex.{u}.δ i ≫ cst ⦋n + 1⦌ = cst ⦋n⦌ := by
  unfold cst
  rw [← Category.assoc]
  exact congrArg (fun t => t ≫ baseH.{u}) SSet.stdSimplex.ext₀

lemma two_others {n : ℕ} (i : Fin (n + 3)) :
    ∃ j1 j2 : Fin (n + 3), j1 ≠ i ∧ j2 ≠ i ∧ j1 ≠ j2 := by
  obtain ⟨x, y, z, hxy, hxz, hyz⟩ :=
    Fintype.two_lt_card_iff.1 (show 2 < Fintype.card (Fin (n + 3)) by simp)
  by_cases hx : x = i
  · exact ⟨y, z, fun h => hxy (hx.trans h.symm), fun h => hxz (hx.trans h.symm), hyz⟩
  · by_cases hy : y = i
    · exact ⟨x, z, hx, fun h => hyz (hy.trans h.symm), hxz⟩
    · exact ⟨x, y, hx, hy, hxy⟩

lemma key {n : ℕ} (i : Fin (n + 2)) (T : (Δ[n + 1] : SSet.{u}) ⟶ DH)
    (hT : ∀ j, j ≠ i → SSet.stdSimplex.δ j ≫ T = cst ⦋n⦌) :
    SSet.stdSimplex.δ i ≫ T = cst ⦋n⦌ := by
  obtain ⟨g, rfl⟩ := exists_rep T
  have hface : ∀ j, j ≠ i → ∀ a b : Fin (n + 1),
      g.toOrderHom (j.succAbove a) = g.toOrderHom (j.succAbove b) := by
    intro j hj a b
    have h := hT j hj
    have h' : SSet.stdSimplex.{u}.map (SimplexCategory.δ j ≫ g) ≫ πH =
        SSet.stdSimplex.map (SimplexCategory.const ⦋n⦌ ⦋2⦌ 2) ≫ πH := by
      rw [smap_comp, Category.assoc,
        const_rep (SimplexCategory.const ⦋n⦌ ⦋2⦌ 2) (fun _ _ => rfl)]
      exact h
    exact (πH_inj _ _ h' a b).2 rfl
  obtain _ | n := n
  · have h1 : SSet.stdSimplex.{u}.δ i ≫ SSet.stdSimplex.map g ≫ πH =
        SSet.stdSimplex.map (SimplexCategory.δ i ≫ g) ≫ πH := by
      rw [smap_comp, Category.assoc]; rfl
    rw [h1, vertex_eq, ← const_rep (SimplexCategory.const ⦋0⦌ ⦋2⦌ 2) (fun _ _ => rfl), vertex_eq]
  · obtain ⟨j1, j2, h1, h2, h12⟩ := two_others i
    have hc : ∀ a, g.toOrderHom a = g.toOrderHom i := by
      intro a
      by_cases ha : a = j1
      · have ha2 : a ≠ j2 := fun h => h12 (ha.symm.trans h)
        obtain ⟨a', ha'⟩ := Fin.exists_succAbove_eq ha2
        obtain ⟨i', hi'⟩ := Fin.exists_succAbove_eq (Ne.symm h2)
        rw [← ha', ← hi']
        exact hface j2 h2 a' i'
      · obtain ⟨a', ha'⟩ := Fin.exists_succAbove_eq ha
        obtain ⟨i', hi'⟩ := Fin.exists_succAbove_eq (Ne.symm h1)
        rw [← ha', ← hi']
        exact hface j1 h1 a' i'
    rw [const_rep g (fun a b => (hc a).trans (hc b).symm), cst_δ]

lemma baseH_not_iso : ¬ IsIso baseH.{u} := by
  intro hb
  have h : SSet.stdSimplex.{u}.map (𝟙 ⦋2⦌) ≫ πH =
      SSet.stdSimplex.map (SimplexCategory.const ⦋2⦌ ⦋2⦌ 2) ≫ πH := by
    rw [const_rep (SimplexCategory.const ⦋2⦌ ⦋2⦌ 2) (fun _ _ => rfl), smap_id, Category.id_comp]
    calc πH.{u} = (πH ≫ inv baseH) ≫ baseH := by simp
      _ = cst ⦋2⦌ := by
        unfold cst
        congr 1
        apply SSet.stdSimplex.ext₀
  have h01 : (0 : Fin 3) = 1 := (πH_inj _ _ h 0 1).2 rfl
  exact absurd h01 (by decide)

theorem baseH_not_cell :
    ¬ MorphismProperty.transfiniteCompositions.{u} SSet.modelCategoryQuillen.J.pushouts baseH.{u} := by
  intro h
  rw [MorphismProperty.transfiniteCompositions_iff] at h
  obtain ⟨K, _, _, _, _, ⟨c⟩⟩ := h
  by_cases hmax : IsMax (⊥ : K)
  · have hT : IsTerminal (⊥ : K) :=
      IsTerminal.ofUniqueHom (fun j => homOfLE (hmax bot_le)) (fun _ _ => Subsingleton.elim _ _)
    have h1 : IsIso (c.incl.app ⊥) := c.isColimit.isIso_ι_app_of_isTerminal ⊥ hT
    have hb : IsIso baseH.{u} := by
      rw [← c.fac]; infer_instance
    exact baseH_not_iso hb
  · obtain ⟨A, B, p, a, b, hp, sq⟩ := c.map_mem ⊥ hmax
    simp only [modelCategoryQuillen.J, MorphismProperty.iSup_iff] at hp
    obtain ⟨n, ⟨i⟩⟩ := hp
    have hle : modelCategoryQuillen.J.{u}.pushouts ≤ MorphismProperty.monomorphisms SSet.{u} :=
      (MorphismProperty.pushouts_monotone modelCategoryQuillen.J_le_monomorphisms).trans
        MorphismProperty.pushouts_le
    have hm : MorphismProperty.monomorphisms SSet.{u} (c.incl.app (Order.succ ⊥)) :=
      MorphismProperty.transfiniteCompositionsOfShape_le _ _ _ ⟨(c.ofLE hle).ici (Order.succ ⊥)⟩
    have hmono : Mono (c.incl.app (Order.succ ⊥)) := hm
    have hnat : c.F.map (homOfLE (Order.le_succ ⊥)) ≫ c.incl.app (Order.succ ⊥) = c.incl.app ⊥ := by
      simp
    have hbot : c.incl.app ⊥ = c.isoBot.hom ≫ baseH := (Iso.inv_comp_eq _).1 c.fac
    have hT : ∀ j, j ≠ i → SSet.stdSimplex.δ j ≫ (b ≫ c.incl.app (Order.succ ⊥)) = cst ⦋n⦌ := by
      intro j hj
      rw [← horn.ι_ι i j hj, Category.assoc, ← reassoc_of% sq.w, hnat, hbot]
      unfold cst
      simp only [← Category.assoc]
      congr 1
      apply SSet.stdSimplex.ext₀
    have hi := key i _ hT
    have hi2 : (SSet.stdSimplex.δ i ≫ b) ≫ c.incl.app (Order.succ ⊥) =
        (SSet.stdSimplex.map (SimplexCategory.const ⦋n⦌ ⦋0⦌ 0) ≫ c.isoBot.inv ≫
          c.F.map (homOfLE (Order.le_succ ⊥))) ≫ c.incl.app (Order.succ ⊥) := by
      simp only [Category.assoc]
      rw [hnat, c.fac]
      exact hi
    have hi3 := (cancel_mono _).1 hi2
    have pb := Adhesive.isPullback_of_isPushout_of_mono_right sq
    have hw : (SSet.stdSimplex.map (SimplexCategory.const ⦋n⦌ ⦋0⦌ 0) ≫ c.isoBot.inv) ≫
        c.F.map (homOfLE (Order.le_succ ⊥)) = SSet.stdSimplex.δ i ≫ b := by
      rw [Category.assoc]; exact hi3.symm
    have hl2 := pb.lift_snd _ _ hw
    have hmem := (yonedaEquiv (pb.lift _ _ hw)).2
    rw [Subcomplex.yonedaEquiv_coe, hl2] at hmem
    have key2 : yonedaEquiv (SSet.stdSimplex.{u}.δ i) =
        SSet.stdSimplex.objEquiv.symm (SimplexCategory.δ i) := yonedaEquiv_map (SimplexCategory.δ i)
    rw [key2] at hmem
    exact (objEquiv_symm_δ_notMem_horn_iff i i).2 rfl hmem

theorem disproof : ¬ (∀ (X Y : SSet.{u}) (f : X ⟶ Y),
    (SSet.anodyneExtensions f →
      MorphismProperty.transfiniteCompositions.{u} SSet.modelCategoryQuillen.J.pushouts f)) :=
  fun h => baseH_not_cell (h _ _ _ baseH_anodyne)


end Scratch188003

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_188003.main) := Scratch188003.disproof
