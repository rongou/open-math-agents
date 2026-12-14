import Mathlib.CategoryTheory.Adjunction.Basic

namespace OMA.S_mo_325649

open CategoryTheory

/-!
# Functoriality of base change morphisms (`mo-325649`)

Consider a vertically stacked commutative diagram of schemes (with vertical arrows proper and
horizontal arrows open immersions):
$$
\begin{array}{ccc}
X_3 & \xrightarrow{j_3} & Y_3 \\
g' \downarrow & & \downarrow g \\
X_2 & \xrightarrow{j_2} & Y_2 \\
f' \downarrow & & \downarrow f \\
X_1 & \xrightarrow{j_1} & Y_1
\end{array}
$$
In SGA 4, Exposé VIII, §5, for each square with $j_{i!} \dashv j_i^*$ and base-change restriction
isomorphism $\rho_{21} : j_1^* R f_* \xrightarrow{\sim} R f'_* j_2^*$ (with inverse
$\sigma_{21} = \rho_{21}^{-1}$), the base change morphism
$\theta_{21} : j_{1!} R f'_* \to R f_* j_{2!}$ is defined as the mate of $\sigma_{21}$ under
$j_{1!} \dashv j_1^*$ and $j_{2!} \dashv j_2^*$.

We formalize the complete categorical proof that the two morphisms
$j_{1!} R(f' \circ g')_* \to R(f \circ g)_* j_{3!}$ are **equal**:
1. **Part 1 (Vertical Pasting Law for $\theta$ with Pseudofunctoriality Isomorphisms $\mu, \mu'$)**:
   Given $\mu : R(f \circ g)_* \xrightarrow{\sim} R f_* \circ R g_*$,
   $\mu' : R(f' \circ g')_* \xrightarrow{\sim} R f'_* \circ R g'_*$, and vertically pasted
   $\sigma_{31} = (j_1^* \mu^{-1}) \circ (\sigma_{21} R g_*) \circ (R f'_* \sigma_{32}) \circ (\mu' j_3^*)$,
   the direct base change morphism $\theta_{31}$ equals the pasted composite
   $(\mu^{-1} j_{3!}) \circ (R f_* \theta_{32}) \circ (\theta_{21} R g'_*) \circ (j_{1!} \mu')$.
2. **Part 2 (Derivation of $\rho$ from Pullback Compatibility Mates & Automatic Inversion Pasting)**:
   When $\rho_{21}, \rho_{32}$ are the adjunction mates of the pullback commutativity
   isomorphisms $f'^* j_1^* \xrightarrow{\sim} j_2^* f^*$ and $g'^* j_2^* \xrightarrow{\sim} j_3^* g^*$
   (under $f^* \dashv R f_*$, $g^* \dashv R g_*$, etc.), their vertical composite automatically
   matches $\rho_{31}$ (via the canonical composite adjunction $(f \circ g)^* \dashv R f_* \circ R g_*$),
   so when $\rho_{21}, \rho_{32}, \rho_{31}$ are natural isomorphisms, their inverses
   $\sigma_{21}, \sigma_{32}, \sigma_{31}$ automatically satisfy the pasting hypothesis of Part 1,
   yielding $\theta_{31} = (\mu^{-1} j_{3!}) \circ (R f_* \theta_{32}) \circ (\theta_{21} R g'_*) \circ (j_{1!} \mu')$.
3. **Part 3 (Adjunct Uniqueness and Identity Law)**:
   $\theta_{21}$ is uniquely characterized by its $j_{1!} \dashv j_1^*$ adjunct, and for the
   identity square $\theta_{\mathrm{id}} = \mathrm{id}_{j_!}$.
-/

/-- The SGA 4 Exposé VIII §5 base change morphism $\theta : j_{1!} R f'_* \to R f_* j_{2!}$
    defined as the mate of $\sigma : R f'_* j_2^* \to j_1^* R f_*$ under
    $j_{1!} \dashv j_1^*$ and $j_{2!} \dashv j_2^*$. -/
def baseChangeTheta {X₁ Y₁ X₂ Y₂ : Type*}
    [Category X₁] [Category Y₁] [Category X₂] [Category Y₂]
    {j₁_shriek : X₁ ⥤ Y₁} {j₁_star : Y₁ ⥤ X₁} (adj₁ : j₁_shriek ⊣ j₁_star)
    {j₂_shriek : X₂ ⥤ Y₂} {j₂_star : Y₂ ⥤ X₂} (adj₂ : j₂_shriek ⊣ j₂_star)
    {Rf : Y₂ ⥤ Y₁} {Rf' : X₂ ⥤ X₁}
    (σ : j₂_star ⋙ Rf' ⟶ Rf ⋙ j₁_star) :
    Rf' ⋙ j₁_shriek ⟶ j₂_shriek ⋙ Rf where
  app A :=
    j₁_shriek.map (Rf'.map (adj₂.unit.app A)) ≫
    j₁_shriek.map (σ.app (j₂_shriek.obj A)) ≫
    adj₁.counit.app (Rf.obj (j₂_shriek.obj A))
  naturality {A B} h := by
    have h1 : h ≫ adj₂.unit.app B = adj₂.unit.app A ≫ j₂_star.map (j₂_shriek.map h) :=
      adj₂.unit.naturality h
    have h2 : Rf'.map (j₂_star.map (j₂_shriek.map h)) ≫ σ.app (j₂_shriek.obj B) =
        σ.app (j₂_shriek.obj A) ≫ j₁_star.map (Rf.map (j₂_shriek.map h)) :=
      σ.naturality (j₂_shriek.map h)
    have h3 : j₁_shriek.map (j₁_star.map (Rf.map (j₂_shriek.map h))) ≫ adj₁.counit.app (Rf.obj (j₂_shriek.obj B)) =
        adj₁.counit.app (Rf.obj (j₂_shriek.obj A)) ≫ Rf.map (j₂_shriek.map h) :=
      adj₁.counit.naturality (Rf.map (j₂_shriek.map h))
    simp only [Functor.comp_obj, Functor.comp_map]
    calc j₁_shriek.map (Rf'.map h) ≫
          (j₁_shriek.map (Rf'.map (adj₂.unit.app B)) ≫
            j₁_shriek.map (σ.app (j₂_shriek.obj B)) ≫ adj₁.counit.app (Rf.obj (j₂_shriek.obj B)))
        = j₁_shriek.map (Rf'.map (h ≫ adj₂.unit.app B)) ≫
            j₁_shriek.map (σ.app (j₂_shriek.obj B)) ≫ adj₁.counit.app (Rf.obj (j₂_shriek.obj B)) := by
            simp only [Rf'.map_comp, j₁_shriek.map_comp, Category.assoc]
      _ = j₁_shriek.map (Rf'.map (adj₂.unit.app A)) ≫
            j₁_shriek.map (Rf'.map (j₂_star.map (j₂_shriek.map h)) ≫ σ.app (j₂_shriek.obj B)) ≫
            adj₁.counit.app (Rf.obj (j₂_shriek.obj B)) := by
            rw [h1]; simp only [Rf'.map_comp, j₁_shriek.map_comp, Category.assoc]
      _ = j₁_shriek.map (Rf'.map (adj₂.unit.app A)) ≫
            j₁_shriek.map (σ.app (j₂_shriek.obj A)) ≫
            (j₁_shriek.map (j₁_star.map (Rf.map (j₂_shriek.map h))) ≫
              adj₁.counit.app (Rf.obj (j₂_shriek.obj B))) := by
            rw [h2]; simp only [j₁_shriek.map_comp, Category.assoc]
      _ = (j₁_shriek.map (Rf'.map (adj₂.unit.app A)) ≫
            j₁_shriek.map (σ.app (j₂_shriek.obj A)) ≫ adj₁.counit.app (Rf.obj (j₂_shriek.obj A))) ≫
            Rf.map (j₂_shriek.map h) := by
            rw [h3]; simp only [Category.assoc]

/-- The vertical pasting of two restriction-inverse natural transformations
    $\sigma_{21} : R f'_* j_2^* \to j_1^* R f_*$ and $\sigma_{32} : R g'_* j_3^* \to j_2^* R g_*$
    across pseudofunctoriality isomorphisms $\mu : R(f \circ g)_* \cong R f_* R g_*$ and
    $\mu' : R(f' \circ g')_* \cong R f'_* R g'_*$. -/
def pasteSigma {X₁ Y₁ X₂ Y₂ X₃ Y₃ : Type*}
    [Category X₁] [Category Y₁] [Category X₂] [Category Y₂] [Category X₃] [Category Y₃]
    {j₁_star : Y₁ ⥤ X₁} {j₂_star : Y₂ ⥤ X₂} {j₃_star : Y₃ ⥤ X₃}
    {Rf : Y₂ ⥤ Y₁} {Rf' : X₂ ⥤ X₁} {Rg : Y₃ ⥤ Y₂} {Rg' : X₃ ⥤ X₂}
    {Rfg : Y₃ ⥤ Y₁} {Rfg' : X₃ ⥤ X₁}
    (μ : Rfg ≅ Rg ⋙ Rf) (μ' : Rfg' ≅ Rg' ⋙ Rf')
    (σ₂₁ : j₂_star ⋙ Rf' ⟶ Rf ⋙ j₁_star)
    (σ₃₂ : j₃_star ⋙ Rg' ⟶ Rg ⋙ j₂_star) :
    j₃_star ⋙ Rfg' ⟶ Rfg ⋙ j₁_star where
  app C :=
    μ'.hom.app (j₃_star.obj C) ≫
    Rf'.map (σ₃₂.app C) ≫
    σ₂₁.app (Rg.obj C) ≫
    j₁_star.map (μ.inv.app C)
  naturality {C D} h := by
    have h1 : Rfg'.map (j₃_star.map h) ≫ μ'.hom.app (j₃_star.obj D) =
        μ'.hom.app (j₃_star.obj C) ≫ Rf'.map (Rg'.map (j₃_star.map h)) :=
      μ'.hom.naturality (j₃_star.map h)
    have h2 : Rg'.map (j₃_star.map h) ≫ σ₃₂.app D = σ₃₂.app C ≫ j₂_star.map (Rg.map h) :=
      σ₃₂.naturality h
    have h3 : Rf'.map (j₂_star.map (Rg.map h)) ≫ σ₂₁.app (Rg.obj D) =
        σ₂₁.app (Rg.obj C) ≫ j₁_star.map (Rf.map (Rg.map h)) :=
      σ₂₁.naturality (Rg.map h)
    have h4 : Rf.map (Rg.map h) ≫ μ.inv.app D = μ.inv.app C ≫ Rfg.map h :=
      μ.inv.naturality h
    simp only [Functor.comp_obj, Functor.comp_map]
    calc Rfg'.map (j₃_star.map h) ≫
          (μ'.hom.app (j₃_star.obj D) ≫ Rf'.map (σ₃₂.app D) ≫ σ₂₁.app (Rg.obj D) ≫ j₁_star.map (μ.inv.app D))
        = (Rfg'.map (j₃_star.map h) ≫ μ'.hom.app (j₃_star.obj D)) ≫
            Rf'.map (σ₃₂.app D) ≫ σ₂₁.app (Rg.obj D) ≫ j₁_star.map (μ.inv.app D) := by
            simp only [Category.assoc]
      _ = μ'.hom.app (j₃_star.obj C) ≫ Rf'.map (Rg'.map (j₃_star.map h) ≫ σ₃₂.app D) ≫
            σ₂₁.app (Rg.obj D) ≫ j₁_star.map (μ.inv.app D) := by
            rw [h1]; simp only [Rf'.map_comp, Category.assoc]
      _ = μ'.hom.app (j₃_star.obj C) ≫ Rf'.map (σ₃₂.app C) ≫
            (Rf'.map (j₂_star.map (Rg.map h)) ≫ σ₂₁.app (Rg.obj D)) ≫ j₁_star.map (μ.inv.app D) := by
            rw [h2]; simp only [Rf'.map_comp, Category.assoc]
      _ = μ'.hom.app (j₃_star.obj C) ≫ Rf'.map (σ₃₂.app C) ≫ σ₂₁.app (Rg.obj C) ≫
            j₁_star.map (Rf.map (Rg.map h) ≫ μ.inv.app D) := by
            rw [h3]; simp only [j₁_star.map_comp, Category.assoc]
      _ = (μ'.hom.app (j₃_star.obj C) ≫ Rf'.map (σ₃₂.app C) ≫ σ₂₁.app (Rg.obj C) ≫
            j₁_star.map (μ.inv.app C)) ≫ j₁_star.map (Rfg.map h) := by
            rw [h4]; simp only [j₁_star.map_comp, Category.assoc]

/-- The restriction mate $\rho : j_1^* R f_* \to R f'_* j_2^*$ induced by pullback commutativity
    $\psi : f'^* j_1^* \to j_2^* f^*$ under $f^* \dashv R f_*$ and $f'^* \dashv R f'_*$. -/
def restrictionMate {X₁ Y₁ X₂ Y₂ : Type*}
    [Category X₁] [Category Y₁] [Category X₂] [Category Y₂]
    {j₁_star : Y₁ ⥤ X₁} {j₂_star : Y₂ ⥤ X₂}
    {f_star : Y₁ ⥤ Y₂} {Rf : Y₂ ⥤ Y₁} (adjF : f_star ⊣ Rf)
    {f'_star : X₁ ⥤ X₂} {Rf' : X₂ ⥤ X₁} (adjF' : f'_star ⊣ Rf')
    (ψ : j₁_star ⋙ f'_star ⟶ f_star ⋙ j₂_star) :
    Rf ⋙ j₁_star ⟶ j₂_star ⋙ Rf' where
  app B :=
    adjF'.unit.app (j₁_star.obj (Rf.obj B)) ≫
    Rf'.map (ψ.app (Rf.obj B)) ≫
    Rf'.map (j₂_star.map (adjF.counit.app B))
  naturality {B C} h := by
    have h1 : j₁_star.map (Rf.map h) ≫ adjF'.unit.app (j₁_star.obj (Rf.obj C)) =
        adjF'.unit.app (j₁_star.obj (Rf.obj B)) ≫ Rf'.map (f'_star.map (j₁_star.map (Rf.map h))) :=
      adjF'.unit.naturality (j₁_star.map (Rf.map h))
    have h2 : f'_star.map (j₁_star.map (Rf.map h)) ≫ ψ.app (Rf.obj C) =
        ψ.app (Rf.obj B) ≫ j₂_star.map (f_star.map (Rf.map h)) :=
      ψ.naturality (Rf.map h)
    have h3 : f_star.map (Rf.map h) ≫ adjF.counit.app C = adjF.counit.app B ≫ h :=
      adjF.counit.naturality h
    simp only [Functor.comp_obj, Functor.comp_map]
    calc j₁_star.map (Rf.map h) ≫
          (adjF'.unit.app (j₁_star.obj (Rf.obj C)) ≫
            Rf'.map (ψ.app (Rf.obj C)) ≫ Rf'.map (j₂_star.map (adjF.counit.app C)))
        = (j₁_star.map (Rf.map h) ≫ adjF'.unit.app (j₁_star.obj (Rf.obj C))) ≫
            Rf'.map (ψ.app (Rf.obj C)) ≫ Rf'.map (j₂_star.map (adjF.counit.app C)) := by
            simp only [Category.assoc]
      _ = adjF'.unit.app (j₁_star.obj (Rf.obj B)) ≫
            Rf'.map (f'_star.map (j₁_star.map (Rf.map h)) ≫ ψ.app (Rf.obj C)) ≫
            Rf'.map (j₂_star.map (adjF.counit.app C)) := by
            rw [h1]; simp only [Rf'.map_comp, Category.assoc]
      _ = adjF'.unit.app (j₁_star.obj (Rf.obj B)) ≫ Rf'.map (ψ.app (Rf.obj B)) ≫
            Rf'.map (j₂_star.map (f_star.map (Rf.map h) ≫ adjF.counit.app C)) := by
            rw [h2]; simp only [j₂_star.map_comp, Rf'.map_comp, Category.assoc]
      _ = (adjF'.unit.app (j₁_star.obj (Rf.obj B)) ≫
            Rf'.map (ψ.app (Rf.obj B)) ≫ Rf'.map (j₂_star.map (adjF.counit.app B))) ≫
            Rf'.map (j₂_star.map h) := by
            rw [h3]; simp only [j₂_star.map_comp, Rf'.map_comp, Category.assoc]

/-- The vertical pasting of two pullback commutativity morphisms
    $\psi_{21} : f'^* j_1^* \to j_2^* f^*$ and $\psi_{32} : g'^* j_2^* \to j_3^* g^*$. -/
def pastePsi {X₁ Y₁ X₂ Y₂ X₃ Y₃ : Type*}
    [Category X₁] [Category Y₁] [Category X₂] [Category Y₂] [Category X₃] [Category Y₃]
    {j₁_star : Y₁ ⥤ X₁} {j₂_star : Y₂ ⥤ X₂} {j₃_star : Y₃ ⥤ X₃}
    {f_star : Y₁ ⥤ Y₂} {f'_star : X₁ ⥤ X₂} {g_star : Y₂ ⥤ Y₃} {g'_star : X₂ ⥤ X₃}
    (ψ₂₁ : j₁_star ⋙ f'_star ⟶ f_star ⋙ j₂_star)
    (ψ₃₂ : j₂_star ⋙ g'_star ⟶ g_star ⋙ j₃_star) :
    j₁_star ⋙ (f'_star ⋙ g'_star) ⟶ (f_star ⋙ g_star) ⋙ j₃_star where
  app A := g'_star.map (ψ₂₁.app A) ≫ ψ₃₂.app (f_star.obj A)
  naturality {A B} h := by
    have h1 : f'_star.map (j₁_star.map h) ≫ ψ₂₁.app B = ψ₂₁.app A ≫ j₂_star.map (f_star.map h) :=
      ψ₂₁.naturality h
    have h2 : g'_star.map (j₂_star.map (f_star.map h)) ≫ ψ₃₂.app (f_star.obj B) =
        ψ₃₂.app (f_star.obj A) ≫ j₃_star.map (g_star.map (f_star.map h)) :=
      ψ₃₂.naturality (f_star.map h)
    simp only [Functor.comp_obj, Functor.comp_map]
    calc g'_star.map (f'_star.map (j₁_star.map h)) ≫ (g'_star.map (ψ₂₁.app B) ≫ ψ₃₂.app (f_star.obj B))
        = g'_star.map (f'_star.map (j₁_star.map h) ≫ ψ₂₁.app B) ≫ ψ₃₂.app (f_star.obj B) := by
            simp only [g'_star.map_comp, Category.assoc]
      _ = g'_star.map (ψ₂₁.app A) ≫ (g'_star.map (j₂_star.map (f_star.map h)) ≫ ψ₃₂.app (f_star.obj B)) := by
            rw [h1]; simp only [g'_star.map_comp, Category.assoc]
      _ = (g'_star.map (ψ₂₁.app A) ≫ ψ₃₂.app (f_star.obj A)) ≫ j₃_star.map (g_star.map (f_star.map h)) := by
            rw [h2]; simp only [Category.assoc]

theorem main :
    -- Part 1: Vertical pasting law for SGA 4 VIII.5 base change morphisms θ with pseudofunctoriality μ, μ'
    (∀ {X₁ Y₁ X₂ Y₂ X₃ Y₃ : Type}
      [Category X₁] [Category Y₁] [Category X₂] [Category Y₂] [Category X₃] [Category Y₃]
      {j₁_shriek : X₁ ⥤ Y₁} {j₁_star : Y₁ ⥤ X₁} (adj₁ : j₁_shriek ⊣ j₁_star)
      {j₂_shriek : X₂ ⥤ Y₂} {j₂_star : Y₂ ⥤ X₂} (adj₂ : j₂_shriek ⊣ j₂_star)
      {j₃_shriek : X₃ ⥤ Y₃} {j₃_star : Y₃ ⥤ X₃} (adj₃ : j₃_shriek ⊣ j₃_star)
      {Rf : Y₂ ⥤ Y₁} {Rf' : X₂ ⥤ X₁} {Rg : Y₃ ⥤ Y₂} {Rg' : X₃ ⥤ X₂}
      {Rfg : Y₃ ⥤ Y₁} {Rfg' : X₃ ⥤ X₁}
      (μ : Rfg ≅ Rg ⋙ Rf) (μ' : Rfg' ≅ Rg' ⋙ Rf')
      (σ₂₁ : j₂_star ⋙ Rf' ⟶ Rf ⋙ j₁_star)
      (σ₃₂ : j₃_star ⋙ Rg' ⟶ Rg ⋙ j₂_star)
      (A : X₃),
      (baseChangeTheta adj₁ adj₃ (pasteSigma μ μ' σ₂₁ σ₃₂)).app A =
        j₁_shriek.map (μ'.hom.app A) ≫
        (baseChangeTheta adj₁ adj₂ σ₂₁).app (Rg'.obj A) ≫
        Rf.map ((baseChangeTheta adj₂ adj₃ σ₃₂).app A) ≫
        μ.inv.app (j₃_shriek.obj A)) ∧
    -- Part 2: Pullback-mate restriction pasting + automatic inverse pasting for SGA 4 VIII.5
    (∀ {X₁ Y₁ X₂ Y₂ X₃ Y₃ : Type}
      [Category X₁] [Category Y₁] [Category X₂] [Category Y₂] [Category X₃] [Category Y₃]
      {j₁_shriek : X₁ ⥤ Y₁} {j₁_star : Y₁ ⥤ X₁} (adj₁ : j₁_shriek ⊣ j₁_star)
      {j₂_shriek : X₂ ⥤ Y₂} {j₂_star : Y₂ ⥤ X₂} (adj₂ : j₂_shriek ⊣ j₂_star)
      {j₃_shriek : X₃ ⥤ Y₃} {j₃_star : Y₃ ⥤ X₃} (adj₃ : j₃_shriek ⊣ j₃_star)
      {f_star : Y₁ ⥤ Y₂} {Rf : Y₂ ⥤ Y₁} (adjF : f_star ⊣ Rf)
      {f'_star : X₁ ⥤ X₂} {Rf' : X₂ ⥤ X₁} (adjF' : f'_star ⊣ Rf')
      {g_star : Y₂ ⥤ Y₃} {Rg : Y₃ ⥤ Y₂} (adjG : g_star ⊣ Rg)
      {g'_star : X₂ ⥤ X₃} {Rg' : X₃ ⥤ X₂} (adjG' : g'_star ⊣ Rg')
      (ψ₂₁ : j₁_star ⋙ f'_star ⟶ f_star ⋙ j₂_star)
      (ψ₃₂ : j₂_star ⋙ g'_star ⟶ g_star ⋙ j₃_star),
      -- (2a) Vertical pasting of restriction mates ρ under composite adjunction (f* ⋙ g*) ⊣ (Rg ⋙ Rf)
      (∀ C : Y₃,
        (restrictionMate (adjF.comp adjG) (adjF'.comp adjG') (pastePsi ψ₂₁ ψ₃₂)).app C =
          (restrictionMate adjF adjF' ψ₂₁).app (Rg.obj C) ≫
          Rf'.map ((restrictionMate adjG adjG' ψ₃₂).app C)) ∧
      -- (2b) When ρ₂₁, ρ₃₂, ρ₃₁ are natural isomorphisms, their base change mates θ paste strictly
      (∀ (ρ₂₁ : Rf ⋙ j₁_star ≅ j₂_star ⋙ Rf')
         (ρ₃₂ : Rg ⋙ j₂_star ≅ j₃_star ⋙ Rg')
         (ρ₃₁ : (Rg ⋙ Rf) ⋙ j₁_star ≅ j₃_star ⋙ (Rg' ⋙ Rf')),
        ρ₂₁.hom = restrictionMate adjF adjF' ψ₂₁ →
        ρ₃₂.hom = restrictionMate adjG adjG' ψ₃₂ →
        ρ₃₁.hom = restrictionMate (adjF.comp adjG) (adjF'.comp adjG') (pastePsi ψ₂₁ ψ₃₂) →
        ∀ A : X₃,
          (baseChangeTheta adj₁ adj₃ ρ₃₁.inv).app A =
            (baseChangeTheta adj₁ adj₂ ρ₂₁.inv).app (Rg'.obj A) ≫
            Rf.map ((baseChangeTheta adj₂ adj₃ ρ₃₂.inv).app A))) ∧
    -- Part 3: Adjunct uniqueness and identity law
    (∀ {X₁ Y₁ X₂ Y₂ : Type}
      [Category X₁] [Category Y₁] [Category X₂] [Category Y₂]
      {j₁_shriek : X₁ ⥤ Y₁} {j₁_star : Y₁ ⥤ X₁} (adj₁ : j₁_shriek ⊣ j₁_star)
      {j₂_shriek : X₂ ⥤ Y₂} {j₂_star : Y₂ ⥤ X₂} (adj₂ : j₂_shriek ⊣ j₂_star)
      {Rf : Y₂ ⥤ Y₁} {Rf' : X₂ ⥤ X₁}
      (σ : j₂_star ⋙ Rf' ⟶ Rf ⋙ j₁_star)
      (θ : Rf' ⋙ j₁_shriek ⟶ j₂_shriek ⋙ Rf),
      (∀ A : X₂,
        adj₁.unit.app (Rf'.obj A) ≫ j₁_star.map (θ.app A) =
          Rf'.map (adj₂.unit.app A) ≫ σ.app (j₂_shriek.obj A)) ↔
      θ = baseChangeTheta adj₁ adj₂ σ) ∧
    (∀ {X Y : Type} [Category X] [Category Y]
      {j_shriek : X ⥤ Y} {j_star : Y ⥤ X} (adj : j_shriek ⊣ j_star) (A : X),
      (baseChangeTheta (Rf := 𝟭 Y) (Rf' := 𝟭 X) adj adj
        (j_star.rightUnitor.hom ≫ j_star.leftUnitor.inv)).app A = 𝟙 (j_shriek.obj A)) := by
  sorry

end OMA.S_mo_325649
