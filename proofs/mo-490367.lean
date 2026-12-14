import OMAStatements.S_mo_490367
import Mathlib.CategoryTheory.Abelian.Subcategory
import Mathlib.CategoryTheory.Abelian.Transfer
import Mathlib.CategoryTheory.ObjectProperty.Small
import Mathlib.Data.Finsupp.Encodable
import Mathlib.Data.DFinsupp.Encodable
import Mathlib.CategoryTheory.Preadditive.LeftExact
import Mathlib.Algebra.Homology.DerivedCategory.ExactFunctor
import Mathlib.Algebra.Homology.DerivedCategory.KInjective

/-
Crux. Let R be the quotient of the polynomial ring over F₂ on variables
indexed by ℕ by the squares of those variables. In the opposite category
of R-modules, start with the free rank-one stalk in degree zero. For every
n : ℕ, double stage n by the two-term Koszul factor for x n, and take the
transition from stage n+1 to stage n to be x n times the projection.

For K the inverse limit of this tower and every i : ℤ and j : ℕ, the scalar
x j acts by zero on Hⁱ(K). The map from H⁰(K) to H⁰ of stage zero is nonzero.

-/

open CategoryTheory Limits Opposite
open OMA.S_mo_490367
open scoped BigOperators ZeroObject

noncomputable section

namespace Counterexample

abbrev Poly := MvPolynomial ℕ (ZMod 2)

def exponent (n : ℕ) : ℕ →₀ ℕ := ∑ i ∈ Finset.range n, Finsupp.single i 1

def squareExponents : Set (ℕ →₀ ℕ) := Set.range fun i : ℕ => Finsupp.single i 2

def squareIdeal : Ideal Poly :=
  Ideal.span ((fun s => MvPolynomial.monomial s (1 : ZMod 2)) '' squareExponents)

abbrev R := Poly ⧸ squareIdeal

def x (i : ℕ) : R := Ideal.Quotient.mk _ (MvPolynomial.X i)

lemma x_sq (i : ℕ) : x i * x i = 0 := by
  rw [x, ← map_mul, Ideal.Quotient.eq_zero_iff_mem, MvPolynomial.X, MvPolynomial.monomial_mul]
  rw [← Finsupp.single_add]
  exact Ideal.subset_span ⟨_, ⟨i, rfl⟩, by simp⟩

lemma exponent_apply (n i : ℕ) : exponent n i = if i < n then 1 else 0 := by
  classical
  simp [exponent, Finsupp.finset_sum_apply, Finsupp.single_apply, Finset.sum_ite_eq', eq_comm]

lemma prod_x_eq (n : ℕ) :
    (∏ i ∈ Finset.range n, x i) =
      Ideal.Quotient.mk _ (MvPolynomial.monomial (exponent n) (1 : ZMod 2)) := by
  induction n with
  | zero => simp [exponent]
  | succ n ih =>
    rw [Finset.prod_range_succ, ih, x, ← map_mul, MvPolynomial.X, MvPolynomial.monomial_mul,
      one_mul]
    have he : exponent (n + 1) = exponent n + Finsupp.single n 1 :=
      Finset.sum_range_succ (fun i : ℕ => (Finsupp.single i 1 : ℕ →₀ ℕ)) n
    rw [he]

lemma prod_x_ne_zero (n : ℕ) : (∏ i ∈ Finset.range n, x i) ≠ 0 := by
  rw [prod_x_eq]
  intro h
  rw [Ideal.Quotient.eq_zero_iff_mem, squareIdeal,
    MvPolynomial.mem_ideal_span_monomial_image] at h
  obtain ⟨_, ⟨i, rfl⟩, hi⟩ := h (exponent n) (by simp)
  have hh := hi i
  rw [Finsupp.single_eq_same, exponent_apply] at hh
  split at hh <;> omega

abbrev A := (ModuleCat.{0} R)ᵒᵖ

def word (l : List ℕ) : R := (l.map x).prod

def killed (n : ℕ) (M : ModuleCat.{0} R) : Prop :=
  ∀ l : List ℕ, l.length = n → ∀ z : M, word l • z = 0

def B : ObjectProperty A := fun M => ∃ n : ℕ, killed n M.unop

lemma word_append (l m : List ℕ) : word (l ++ m) = word l * word m := by
  simp [word]

lemma B_of_exact {M₁ M₂ M₃ : A} (f : M₁ ⟶ M₂)
    (g : M₂ ⟶ M₃) (h : f ≫ g = 0) (he : (ShortComplex.mk f g h).Exact)
    (h₁ : B M₁) (h₃ : B M₃) : B M₂ := by
  obtain ⟨p, hp⟩ := h₁
  obtain ⟨q, hq⟩ := h₃
  have hex : LinearMap.range g.unop.hom = LinearMap.ker f.unop.hom := by
    let S : ShortComplex (ModuleCat.{0} R) := ShortComplex.mk g.unop f.unop (by
      simpa using congrArg Quiver.Hom.unop h)
    have hs : S.Exact := he.unop
    exact hs.moduleCat_range_eq_ker
  refine ⟨q + p, fun l hl z => ?_⟩
  let lo := l.take q
  let hi := l.drop q
  have hlo : lo.length = q := by simp [lo, hl]
  have hhi : hi.length = p := by simp [hi, hl]
  have hz : word hi • z ∈ LinearMap.ker f.unop.hom := by
    change f.unop (word hi • z) = 0
    rw [map_smul]
    exact hp hi hhi _
  rw [← hex] at hz
  obtain ⟨y, hy⟩ := hz
  rw [← List.take_append_drop q l, word_append, ← smul_smul]
  change word lo • (word hi • z) = 0
  rw [← hy, ← map_smul]
  simp [hq lo hlo y]

lemma weakSerre : IsWeakSerre B := by
  constructor
  · refine ⟨op (0 : ModuleCat.{0} R), 0, fun l hl z => ?_⟩
    have := ModuleCat.isZero_iff_subsingleton.mp (isZero_zero (ModuleCat.{0} R))
    exact Subsingleton.elim _ _
  · intro M₀ M₁ M₂ M₃ M₄ f₀ f₁ f₂ f₃ h₀ h₁ h₂ he₀ he₁ he₂ hM₀ hM₁ hM₃ hM₄
    exact B_of_exact f₁ f₂ h₁ he₁ hM₁ hM₃

end Counterexample

namespace Counterexample

open CategoryTheory.Preadditive CategoryTheory.Category HomologicalComplex

instance linearOpp : CategoryTheory.Linear R A where
  homModule X Y := Equiv.module R (CategoryTheory.opEquiv X Y)
  smul_comp X Y Z r f g := Quiver.Hom.unop_inj
    (CategoryTheory.Linear.comp_smul _ _ _ g.unop r f.unop)
  comp_smul X Y Z f r g := Quiver.Hom.unop_inj
    (CategoryTheory.Linear.smul_comp _ _ _ r g.unop f.unop)

@[simp] lemma scalar_unop (r : R) {M N : A} (f : M ⟶ N) :
    (r • f).unop = r • f.unop := rfl

abbrev Co := CochainComplex A ℤ

abbrev doubledX (K : Co) (i : ℤ) : A := K.X (i + 1) ⊞ K.X i

def doubledD (K : Co) (r : R) (i : ℤ) : doubledX K i ⟶ doubledX K (i + 1) :=
  biprod.lift
    (biprod.fst ≫ (-K.d (i + 1) (i + 1 + 1)))
    (r • biprod.fst + biprod.snd ≫ K.d i (i + 1))

set_option maxHeartbeats 300000 in
lemma doubledD_sq (K : Co) (r : R) (i : ℤ) :
    doubledD K r i ≫ doubledD K r (i + 1) = 0 := by
  apply biprod.hom_ext <;>
    simp [doubledD, assoc, comp_add, add_comp, smul_smul]

def doubled (K : Co) (r : R) : Co :=
  CochainComplex.of (doubledX K) (doubledD K r) (doubledD_sq K r)

@[simp] lemma doubled_d (K : Co) (r : R) (i : ℤ) :
    (doubled K r).d i (i+1) = doubledD K r i := CochainComplex.of_d _ _ _

@[simp] lemma doubled_X (K : Co) (r : R) (i : ℤ) :
    (doubled K r).X i = doubledX K i := rfl

lemma step_comm (K : Co) (n : ℕ) (i : ℤ) :
    (x n • (biprod.snd : doubledX K i ⟶ K.X i)) ≫ K.d i (i+1) =
      doubledD K (x n) i ≫ (x n • biprod.snd) := by
  simp [doubledD, CategoryTheory.Linear.comp_smul, CategoryTheory.Linear.smul_comp,
    smul_add, smul_smul, x_sq]
  exact zero_smul R (biprod.fst : doubledX K i ⟶ K.X (i+1))

def step (K : Co) (n : ℕ) : doubled K (x n) ⟶ K :=
  CochainComplex.ofHom (fun i => x n • biprod.snd) (fun i => by
    rw [doubled_d]
    exact step_comm K n i)

abbrev Stalk (M : A) (i : ℤ) : Co := (HomologicalComplex.single A (.up ℤ) i).obj M

def stage : ℕ → Co
  | 0 => Stalk (op (ModuleCat.of R R)) 0
  | n + 1 => doubled (stage n) (x n)

def transition (n : ℕ) : stage (n+1) ⟶ stage n := step _ n

lemma stage_bound (n : ℕ) : (stage n).IsStrictlyLE 0 ∧ (stage n).IsStrictlyGE (-(n : ℤ)) := by
  induction n with
  | zero =>
    simp only [stage, Nat.cast_zero, neg_zero]
    constructor <;> infer_instance
  | succ n ih =>
    constructor
    · rw [CochainComplex.isStrictlyLE_iff] at *
      intro i hi
      exact (biprod_isZero_iff _ _).2 ⟨ih.1 (i+1) (by omega), ih.1 i hi⟩
    · rw [CochainComplex.isStrictlyGE_iff] at *
      intro i hi
      exact (biprod_isZero_iff _ _).2 ⟨ih.2 (i+1) (by omega), ih.2 i (by omega)⟩


def IsNullScalar (r : R) (K : Co) (s : ∀ i : ℤ, K.X (i + 1) ⟶ K.X i) : Prop :=
    ∀ i : ℤ, r • 𝟙 (K.X (i+1)) =
      K.d (i+1) (i+1+1) ≫ s (i+1) + s i ≫ K.d i (i+1)

def newHomotopy (K : Co) (i : ℤ) : doubledX K (i+1) ⟶ doubledX K i :=
  biprod.snd ≫ biprod.inl

def oldHomotopy (K : Co) (s : ∀ i : ℤ, K.X (i + 1) ⟶ K.X i) (i : ℤ) :
    doubledX K (i+1) ⟶ doubledX K i :=
  biprod.map (-s (i+1)) (s i)

lemma nullScalar_new (r : R) (K : Co) : IsNullScalar r (doubled K r) (newHomotopy K) := by
  intro i
  have h : r • 𝟙 (doubledX K (i+1)) =
      doubledD K r (i+1) ≫ newHomotopy K (i+1) + newHomotopy K i ≫ doubledD K r i := by
    apply biprod.hom_ext <;>
      simp [newHomotopy, doubledD, add_comp, comp_add, assoc, CategoryTheory.Linear.smul_comp,
        CategoryTheory.Linear.comp_smul]
  rw [doubled_d, doubled_d]
  exact h

lemma nullScalar_old (r q : R) (K : Co) (s : ∀ i : ℤ, K.X (i + 1) ⟶ K.X i)
    (hs : IsNullScalar r K s) : IsNullScalar r (doubled K q) (oldHomotopy K s) := by
  intro i
  unfold oldHomotopy
  simp only [doubled_d]
  change r • 𝟙 (doubledX K (i+1)) =
    doubledD K q (i+1) ≫ biprod.map (-s (i+1+1)) (s (i+1)) +
      biprod.map (-s (i+1)) (s i) ≫ doubledD K q i
  have h₁ := congrArg (fun f => (biprod.fst : doubledX K (i+1) ⟶ K.X (i+1+1)) ≫ f) (hs (i+1))
  have h₂ := congrArg (fun f => (biprod.snd : doubledX K (i+1) ⟶ K.X (i+1)) ≫ f) (hs i)
  simp only [CategoryTheory.Linear.comp_smul, comp_id, comp_add, assoc] at h₁ h₂
  apply biprod.hom_ext
  · simpa [doubledD, add_comp, comp_add, assoc] using h₁
  · simp [doubledD, add_comp, comp_add, assoc, CategoryTheory.Linear.smul_comp,
      CategoryTheory.Linear.comp_smul, h₂] <;> abel

def stageHomotopy (j : ℕ) : (n : ℕ) → ∀ i : ℤ, (stage n).X (i+1) ⟶ (stage n).X i
  | 0 => fun _ => 0
  | n+1 => fun i =>
    if j = n then newHomotopy (stage n) i else oldHomotopy (stage n) (stageHomotopy j n) i

lemma stageHomotopy_early (j n : ℕ) (h : n ≤ j) (i : ℤ) :
    stageHomotopy j n i = 0 := by
  induction n generalizing i with
  | zero => rfl
  | succ n ih =>
    have hne : j ≠ n := by omega
    have hh : stageHomotopy j (n+1) i = oldHomotopy (stage n) (stageHomotopy j n) i := by
      change (if j = n then _ else _) = _
      exact if_neg hne
    rw [hh, oldHomotopy, ih (by omega) i, ih (by omega) (i+1), neg_zero]
    apply biprod.hom_ext
    · erw [biprod.map_fst, zero_comp, comp_zero]
    · erw [biprod.map_snd, zero_comp, comp_zero]

lemma nullScalar_stage (n j : ℕ) (hi : j < n) :
    IsNullScalar (x j) (stage n) (stageHomotopy j n) := by
  induction n with
  | zero => omega
  | succ n ih =>
    by_cases h : j = n
    · subst j
      have hh : stageHomotopy n (n+1) = newHomotopy (stage n) := by
        funext i
        change (if n = n then _ else _) = _
        exact if_pos rfl
      rw [hh]
      exact nullScalar_new (x n) (stage n)
    · have hh : stageHomotopy j (n+1) = oldHomotopy (stage n) (stageHomotopy j n) := by
        funext i
        change (if j = n then _ else _) = _
        exact if_neg h
      rw [hh]
      exact nullScalar_old (x j) (x n) (stage n) (stageHomotopy j n) (ih (by omega))

lemma stageHomotopy_comm (j n : ℕ) (i : ℤ) :
    (transition n).f (i+1) ≫ stageHomotopy j n i =
      stageHomotopy j (n+1) i ≫ (transition n).f i := by
  have h (k : ℤ) : (transition n).f k =
      x n • (biprod.snd : doubledX (stage n) k ⟶ (stage n).X k) := rfl
  rw [h, h]
  change (x n • (biprod.snd : doubledX (stage n) (i+1) ⟶ _)) ≫ stageHomotopy j n i =
    (if j = n then newHomotopy (stage n) i else oldHomotopy (stage n) (stageHomotopy j n) i) ≫
      (x n • (biprod.snd : doubledX (stage n) i ⟶ _))
  by_cases hj : j = n
  · subst j
    simp [newHomotopy, stageHomotopy_early n n le_rfl, CategoryTheory.Linear.comp_smul, assoc]
  · simp [hj, oldHomotopy, CategoryTheory.Linear.comp_smul, CategoryTheory.Linear.smul_comp, assoc]

instance stage_injective (n : ℕ) (i : ℤ) : Injective ((stage n).X i) := by
  induction n generalizing i with
  | zero =>
    by_cases hi : i = 0
    · subst i
      change Injective ((Stalk (op (ModuleCat.of R R)) 0).X 0)
      exact Injective.of_iso (HomologicalComplex.singleObjXSelf (.up ℤ) (0 : ℤ) (op (ModuleCat.of R R))).symm inferInstance
    · change Injective ((Stalk (op (ModuleCat.of R R)) 0).X i)
      exact (HomologicalComplex.isZero_single_obj_X (.up ℤ) 0 _ i hi).injective
  | succ n ih =>
    change Injective ((stage n).X (i+1) ⊞ (stage n).X i)
    letI := ih (i+1)
    letI := ih i
    infer_instance

instance stage_kInjective (n : ℕ) : (stage n).IsKInjective := by
  letI := (stage_bound n).2
  exact CochainComplex.isKInjective_of_injective (stage n) (-(n : ℤ))

end Counterexample

namespace Counterexample

open CategoryTheory.Preadditive CategoryTheory.Category HomologicalComplex
open DerivedCategory

local instance : HasDerivedCategory A := HasDerivedCategory.standard A

abbrev prodComplex (D : ℕ → Co) : Co where
  X i := ∏ᶜ fun n => (D n).X i
  d i j := Pi.lift fun n => Pi.π _ n ≫ (D n).d i j
  shape i j h := by
    apply Pi.hom_ext
    intro n
    simp [(D n).shape i j h]
  d_comp_d' i j k _ _ := by
    apply Pi.hom_ext
    intro n
    simp

def proj (D : ℕ → Co) (n : ℕ) : prodComplex D ⟶ D n where
  f i := Pi.π _ n
  comm' i j _ := by simp [prodComplex]

def liftProd {D : ℕ → Co} {U : Co} (f : ∀ n, U ⟶ D n) : U ⟶ prodComplex D where
  f i := Pi.lift fun n => (f n).f i
  comm' i j _ := by
    apply Pi.hom_ext
    intro n
    simp [prodComplex, HomologicalComplex.Hom.comm]

@[simp] lemma liftProd_proj {D : ℕ → Co} {U : Co}
    (f : ∀ n, U ⟶ D n) (n : ℕ) : liftProd f ≫ proj D n = f n := by
  ext i
  exact Pi.lift_π _ _

lemma proj_ext {D : ℕ → Co} {U : Co} {f g : U ⟶ prodComplex D}
    (h : ∀ n, f ≫ proj D n = g ≫ proj D n) : f = g := by
  apply HomologicalComplex.Hom.ext
  funext i
  apply Pi.hom_ext
  intro n
  exact congrArg (fun h : U ⟶ D n => h.f i) (h n)

instance kInjective_prod (D : ℕ → Co) [∀ n, (D n).IsKInjective] :
    (prodComplex D).IsKInjective where
  nonempty_homotopy_zero {U} f hU := by
    let hs (n : ℕ) := CochainComplex.IsKInjective.homotopyZero (f ≫ proj D n) hU
    refine ⟨{
      hom := fun i j => Pi.lift fun n => (hs n).hom i j
      zero := fun i j hij => ?_
      comm := fun i => ?_ }⟩
    · apply Pi.hom_ext
      intro n
      simp [(hs n).zero i j hij, zero_comp]
    · apply Pi.hom_ext
      intro n
      have hh := (hs n).comm i
      simp only [HomologicalComplex.comp_f, HomologicalComplex.zero_f_apply, add_zero] at hh ⊢
      rw [dNext_eq _ (i' := i+1) (show (ComplexShape.up ℤ).Rel i (i+1) from rfl),
        prevD_eq _ (j' := i-1) (show (ComplexShape.up ℤ).Rel (i-1) i by simp)]
      rw [dNext_eq _ (i' := i+1) (show (ComplexShape.up ℤ).Rel i (i+1) from rfl),
        prevD_eq _ (j' := i-1) (show (ComplexShape.up ℤ).Rel (i-1) i by simp)] at hh
      simpa [prodComplex, proj, add_comp, assoc] using hh

lemma Q_map_surj {U V : Co} [V.IsKInjective] (f : Q.obj U ⟶ Q.obj V) :
    ∃ g : U ⟶ V, Q.map g = f := by
  let e := quotientCompQhIso A
  obtain ⟨g, hg⟩ := (CochainComplex.IsKInjective.Qh_map_bijective _ V).surjective
    (e.hom.app U ≫ f ≫ e.inv.app V)
  obtain ⟨g', rfl⟩ := (HomotopyCategory.quotient A (.up ℤ)).map_surjective g
  refine ⟨g', ?_⟩
  simpa [e, ← quotientCompQhIso_inv_naturality] using
    congrArg (fun f => e.inv.app U ≫ f ≫ e.hom.app V) hg

def towerShift : End (prodComplex stage) :=
  liftProd fun n => proj stage (n+1) ≫ transition n

def diff : End (prodComplex stage) := 𝟙 _ - towerShift

def toStage (n : ℕ) : (p : ℕ) → stage (n+p) ⟶ stage n
  | 0 => 𝟙 _
  | p+1 => transition (n+p) ≫ toStage n p

def stepWord (n : ℕ) : ℕ → List ℕ
  | 0 => []
  | p+1 => (n+p) :: stepWord n p

lemma stepWord_length (n p : ℕ) : (stepWord n p).length = p := by
  induction p <;> simp [stepWord, *]

def toStageProjection (i : ℤ) (n : ℕ) : (p : ℕ) → (stage (n+p)).X i ⟶ (stage n).X i
  | 0 => 𝟙 _
  | p+1 => biprod.snd ≫ toStageProjection i n p

lemma toStage_f (i : ℤ) (n p : ℕ) :
    (toStage n p).f i = word (stepWord n p) • toStageProjection i n p := by
  induction p with
  | zero => simp [toStage, stepWord, word, toStageProjection]
  | succ p ih =>
    have h : (transition (n+p)).f i = x (n+p) • (biprod.snd :
        doubledX (stage (n+p)) i ⟶ (stage (n+p)).X i) := rfl
    simp only [toStage, HomologicalComplex.comp_f, h, ih, stepWord,
      toStageProjection]
    change (x (n+p) • (biprod.snd : doubledX (stage (n+p)) i ⟶ (stage (n+p)).X i)) ≫
      (word (stepWord n p) • toStageProjection i n p) =
        (x (n+p) * word (stepWord n p)) • (biprod.snd ≫ toStageProjection i n p)
    rw [CategoryTheory.Linear.smul_comp, CategoryTheory.Linear.comp_smul, smul_smul]

lemma scalar_id_zero (M : A) {r : R} (h : ∀ z : M.unop, r • z = 0) :
    r • 𝟙 M = 0 := by
  apply Quiver.Hom.unop_inj
  apply ModuleCat.hom_ext
  ext z
  exact h z

lemma shift_pow_proj (n p : ℕ) :
    (towerShift ^ p) ≫ proj stage n = proj stage (n+p) ≫ toStage n p := by
  induction p with
  | zero => simp [toStage]
  | succ p ih =>
    rw [pow_succ, End.mul_def, assoc, ih, ← assoc, towerShift, liftProd_proj]
    rfl

lemma nilpotent_on_chain {U : Co} {p : ℕ} (hU : ∀ i, killed p (U.X i).unop)
    (f : U ⟶ prodComplex stage) : f ≫ towerShift ^ p = 0 := by
  apply proj_ext
  intro n
  rw [assoc, shift_pow_proj, zero_comp]
  ext i
  simp only [HomologicalComplex.comp_f, HomologicalComplex.zero_f_apply, toStage_f,
    CategoryTheory.Linear.comp_smul]
  rw [← id_comp (f.f i), ← CategoryTheory.Linear.smul_comp, ← CategoryTheory.Linear.smul_comp,
    scalar_id_zero _ (hU i _ (stepWord_length n p)), zero_comp, zero_comp]

end Counterexample

namespace Counterexample

open DerivedCategory CategoryTheory.Preadditive CategoryTheory.Category HomologicalComplex
open CategoryTheory.Pretriangulated

local instance : HasDerivedCategory A := HasDerivedCategory.standard A

lemma killed_iso {M N : ModuleCat.{0} R} (e : M ≅ N) {p : ℕ}
    (h : killed p M) : killed p N := by
  intro l hl z
  have hz := congrArg e.hom (h l hl (e.inv z))
  rw [map_smul, map_zero] at hz
  have he : e.hom (e.inv z) = z := by
    change (e.inv ≫ e.hom) z = z
    rw [e.inv_hom_id]
    rfl
  rwa [he] at hz

lemma B_iso {M N : A} (e : M ≅ N) (h : B M) : B N :=
  ⟨h.choose, killed_iso e.symm.unop h.choose_spec⟩

lemma killed_zero {M : ModuleCat.{0} R} (h : IsZero M) (p : ℕ) : killed p M := by
  haveI := ModuleCat.isZero_iff_subsingleton.mp h
  exact fun l hl z => Subsingleton.elim _ _

lemma B_zero {M : A} (h : IsZero M) : B M := ⟨0, killed_zero h.unop _⟩

lemma B_homology_Q (K : Co) (i : ℤ) :
    B ((DerivedCategory.homologyFunctor A i).obj (Q.obj K)) ↔ B (K.homology i) := by
  let e := (homologyFunctorFactors A i).app K
  exact ⟨B_iso e, B_iso e.symm⟩

lemma bounded_hom_zero {Y : DerivedCategory A}
    (hY : ∀ (M : A) (i : ℤ), B M → ∀ f : Q.obj (Stalk M i) ⟶ Y, f = 0)
    (m : ℤ) (p : ℕ) (X : DerivedCategory A) [X.IsGE m] [X.IsLE (m+p-1)]
    (hX : HasCohomologyIn B X) (f : X ⟶ Y) : f = 0 := by
  induction p generalizing X with
  | zero =>
    exact (DerivedCategory.TStructure.t.isZero X (m+↑(0 : ℕ)-1) m (by omega)).eq_of_src _ _
  | succ p ih =>
    let n : ℤ := m + p
    haveI : X.IsLE n := by
      convert (inferInstance : X.IsLE (m + ↑(p+1) - 1)) using 1 <;> omega
    obtain ⟨K, hK, ⟨e⟩⟩ := X.exists_iso_Q_obj_of_isLE n
    have hk (i : ℤ) : B (K.homology i) :=
      (B_homology_Q _ _).mp (B_iso ((DerivedCategory.homologyFunctor A i).mapIso e) (hX i))
    haveI : K.IsGE m := (isGE_Q_obj_iff K m).mp (DerivedCategory.TStructure.t.isGE_of_iso e m)
    let L := K.truncLE (n-1)
    let U := K.truncGE n
    haveI : L.IsGE m := by
      rw [CochainComplex.isGE_iff]
      intro i hi
      by_cases hii : i ≤ n-1
      · letI := K.quasiIsoAt_ιTruncLE (n-1) i hii
        exact (exactAt_iff_isZero_homology _ _).2
          ((K.isZero_of_isGE m i hi).of_iso (asIso (homologyMap (K.ιTruncLE (n-1)) i)))
      · exact L.exactAt_of_isLE (n-1) i (by omega)
    haveI : U.IsLE n := by
      rw [CochainComplex.isLE_iff]
      intro i hi
      letI := K.quasiIsoAt_πTruncGE n i (by omega)
      exact (exactAt_iff_isZero_homology _ _).2
        ((K.isZero_of_isLE n i hi).of_iso (asIso (homologyMap (K.πTruncGE n) i)).symm)
    have hL : HasCohomologyIn B (Q.obj L) := by
      intro i
      apply (B_homology_Q _ _).2
      by_cases hii : i ≤ n-1
      · letI := K.quasiIsoAt_ιTruncLE (n-1) i hii
        exact B_iso (asIso (homologyMap (K.ιTruncLE (n-1)) i)).symm (hk i)
      · exact B_zero (L.isZero_of_isLE (n-1) i (by omega))
    have hu : B (U.homology n) :=
      B_iso (asIso (homologyMap (K.πTruncGE n) n)) (hk n)
    obtain ⟨M, ⟨eu⟩⟩ := (Q.obj U).exists_iso_singleFunctor_obj_of_isGE_of_isLE n
    let eu' := eu ≪≫ (singleFunctorIsoCompQ A n).app M
    have hm : B M :=
      B_iso ((DerivedCategory.homologyFunctor A n).mapIso eu ≪≫
        (singleFunctorCompHomologyFunctorIso A n).app M) ((B_homology_Q _ _).2 hu)
    have hU (g : Q.obj U ⟶ Y) : g = 0 := by
      have h := hY M n hm (eu'.inv ≫ g)
      have h' : eu'.hom ≫ (eu'.inv ≫ g) = 0 := by
        exact (congrArg (fun k => eu'.hom ≫ k) h).trans comp_zero
      rwa [← assoc, eu'.hom_inv_id, id_comp] at h'
    let S := K.shortComplexTruncLE (n-1)
    let T := triangleOfSES (K.shortComplexTruncLE_shortExact (n-1))
    let e₃ : Q.obj S.X₃ ≅ Q.obj U :=
      asIso (Q.map (K.shortComplexTruncLEX₃ToTruncGE (n-1) n (by omega)))
    letI : (Q.obj L).IsLE (m + ↑p - 1) :=
      (inferInstance : (Q.obj L).IsLE (n-1))
    have hg : T.mor₁ ≫ e.inv ≫ f = 0 :=
      ih (Q.obj L) hL (T.mor₁ ≫ e.inv ≫ f)
    obtain ⟨g, hfg⟩ := Triangle.yoneda_exact₂ T
      (triangleOfSES_distinguished (K.shortComplexTruncLE_shortExact (n-1))) (e.inv ≫ f) hg
    change Q.obj S.X₃ ⟶ Y at g
    have hg' := hU (e₃.inv ≫ g)
    have hg₀ : g = 0 := by
      simpa only [← assoc, Iso.hom_inv_id, id_comp, comp_zero] using
        congrArg (fun k => e₃.hom ≫ k) hg'
    have he : e.inv ≫ f = 0 := hfg.trans (by rw [hg₀]; exact comp_zero)
    rw [← cancel_epi e.inv, he, comp_zero]

end Counterexample

namespace Counterexample

open CategoryTheory.Preadditive CategoryTheory.Category HomologicalComplex
open DerivedCategory CategoryTheory.Pretriangulated
open scoped DirectSum

local instance : HasDerivedCategory A := HasDerivedCategory.standard A

lemma pi_inclusions_cancel (D : ℕ → A) {Y : A} (f : (∏ᶜ D) ⟶ Y)
    (h : ∀ n, Pi.ι D n ≫ f = 0) : f = 0 := by
  let M := fun n => (D n).unop
  let e : (∏ᶜ D).unop ≅ ModuleCat.of R (⨁ n, M n) :=
    (opCoproductIsoProduct' (ModuleCat.coproductCoconeIsColimit M) (productIsProduct D)).unop
  have he (n : ℕ) : (Pi.π D n).unop ≫ e.hom =
      ModuleCat.ofHom (DirectSum.lof R ℕ (fun n => M n) n) := by
    exact congrArg Quiver.Hom.unop
      (opCoproductIsoProduct'_hom_comp_proj (ModuleCat.coproductCoconeIsColimit M)
        (productIsProduct D) n)
  have hf (n : ℕ) : e.hom ≫ ModuleCat.ofHom (DirectSum.component R ℕ (fun n => M n) n) =
      (Pi.ι D n).unop := by
    apply Quiver.Hom.op_inj
    apply Pi.hom_ext
    intro j
    apply Quiver.Hom.unop_inj
    rw [unop_comp, unop_comp, Quiver.Hom.unop_op, ← assoc, he]
    change _ = (Pi.ι D n ≫ Pi.π D j).unop
    by_cases hj : j = n
    · subst j
      rw [Pi.ι_π_eq_id, unop_id]
      ext z
      exact DirectSum.component.lof_self R n _
    · rw [Pi.ι_π_of_ne _ (Ne.symm hj), unop_zero]
      ext z
      exact (DirectSum.component.of R n j _).trans (dif_neg hj)
  apply Quiver.Hom.unop_inj
  apply (cancel_mono e.hom).1
  apply ModuleCat.hom_ext
  ext z : 1
  apply DirectSum.ext_component R
  intro n
  have hn := congrArg Quiver.Hom.unop (h n)
  rw [unop_comp, unop_zero, ← hf n, ← assoc] at hn
  simpa [unop_zero] using congrArg (fun g => g z) hn

instance diff_epi : Epi diff := by
  apply HomologicalComplex.epi_of_epi_f
  intro i
  let D : ℕ → A := fun n => (stage n).X i
  let s : (∏ᶜ D) ⟶ ∏ᶜ D :=
    Pi.lift fun n => Pi.π D (n+1) ≫ (transition n).f i
  change Epi ((𝟙 _ : (∏ᶜ D) ⟶ _) - s)
  have hzero : Pi.ι D 0 ≫ s = 0 := by
    apply Pi.hom_ext
    intro n
    rw [assoc, Pi.lift_π, ← assoc, Pi.ι_π_of_ne _ (by omega)]
    simp
  have hsucc (n : ℕ) : Pi.ι D (n+1) ≫ s = (transition n).f i ≫ Pi.ι D n := by
    apply Pi.hom_ext
    intro j
    rw [assoc, assoc, Pi.lift_π, ← assoc]
    by_cases h : n = j
    · subst j
      simp
      exact (Category.comp_id _).symm
    · simp [Pi.ι_π_of_ne D h, Pi.ι_π_of_ne D (show n+1 ≠ j+1 by omega)]
  rw [epi_iff_cancel_zero]
  intro Y f hf
  apply pi_inclusions_cancel D f
  have he : f = s ≫ f := by simpa [sub_comp, sub_eq_zero] using hf
  intro n
  induction n with
  | zero => conv_lhs => rw [he, ← assoc, hzero, zero_comp]
  | succ n ih =>
    conv_lhs => rw [he, ← assoc, hsucc, assoc, ih, comp_zero]

abbrev tower : ℕᵒᵖ ⥤ Co := Functor.ofOpSequence transition
abbrev K : Co := limit tower

def limitToProd : K ⟶ prodComplex stage :=
  liftProd fun n => limit.π tower (op n)

@[simp] lemma limitToProd_proj (n : ℕ) :
    limitToProd ≫ proj stage n = limit.π tower (op n) :=
  liftProd_proj (fun n => limit.π tower (op n)) n

lemma limitToProd_zero : limitToProd ≫ diff = 0 := by
  apply proj_ext
  intro n
  rw [diff, comp_sub, sub_comp, zero_comp, comp_id, sub_eq_zero, assoc,
    towerShift, liftProd_proj, ← assoc, limitToProd_proj, limitToProd_proj]
  have hw := (limit.w tower ((homOfLE (Nat.le_add_right n 1)).op)).symm
  rw [Functor.ofOpSequence_map_homOfLE_succ] at hw
  exact hw

abbrev tiltShort : ShortComplex Co := ShortComplex.mk limitToProd diff limitToProd_zero

abbrev compatibleCone {W : Co} (k : W ⟶ prodComplex stage) (hk : k ≫ diff = 0) :
    Cone tower where
  pt := W
  π := NatTrans.ofOpSequence (fun n => k ≫ proj stage n) (by
    intro n
    have h := congrArg (fun f => f ≫ proj stage n) hk
    change (k ≫ diff) ≫ proj stage n = 0 ≫ proj stage n at h
    rw [diff, comp_sub, sub_comp, comp_id, zero_comp, sub_eq_zero, assoc,
      towerShift, liftProd_proj, ← assoc] at h
    rw [Functor.ofOpSequence_map_homOfLE_succ]
    change (𝟙 W) ≫ (k ≫ proj stage n) = _
    exact (id_comp _).trans h)

def tiltIsKernel : IsLimit (KernelFork.ofι limitToProd limitToProd_zero) := by
  refine KernelFork.IsLimit.ofι _ _ (fun k hk => limit.lift tower (compatibleCone k hk))
    (fun k hk => ?_) (fun k hk g hg => ?_)
  · apply proj_ext
    intro n
    change (limit.lift tower (compatibleCone k hk) ≫ limitToProd) ≫ proj stage n =
      k ≫ proj stage n
    rw [assoc, limitToProd_proj]
    exact limit.lift_π (compatibleCone k hk) (op n)
  · apply limit.hom_ext
    intro j
    have hh := congrArg (fun f => f ≫ proj stage j.unop) hg
    change (g ≫ limitToProd) ≫ proj stage j.unop = k ≫ proj stage j.unop at hh
    rw [assoc, limitToProd_proj] at hh
    exact hh.trans (limit.lift_π (compatibleCone k hk) j).symm

lemma tiltExact : tiltShort.ShortExact where
  exact := tiltShort.exact_of_f_is_kernel tiltIsKernel
  mono_f := mono_of_isLimit_fork tiltIsKernel
  epi_g := diff_epi

end Counterexample

namespace Counterexample

open CategoryTheory.Preadditive CategoryTheory.Category HomologicalComplex
open DerivedCategory CategoryTheory.Pretriangulated

local instance : HasDerivedCategory A := HasDerivedCategory.standard A

lemma Q_shift_nilpotent {U : Co} {p : ℕ}
    (hU : ∀ i, killed p (U.X i).unop) (f : Q.obj U ⟶ Q.obj (prodComplex stage)) :
    f ≫ Q.map (towerShift ^ p) = 0 := by
  obtain ⟨g, rfl⟩ := Q_map_surj f
  rw [← Q.map_comp, nilpotent_on_chain hU, Q.map_zero]

lemma bijective_diff {U : Co} {p : ℕ} (hU : ∀ i, killed p (U.X i).unop) :
    Function.Bijective (fun f : Q.obj U ⟶ Q.obj (prodComplex stage) => f ≫ Q.map diff) := by
  let H := Q.obj U ⟶ Q.obj (prodComplex stage)
  let S : Module.End ℤ H := (Preadditive.rightComp (Q.obj U) (Q.map towerShift)).toIntLinearMap
  have hpow (k : ℕ) (f : H) : (S^k) f = f ≫ Q.map (towerShift^k) := by
    induction k generalizing f with
    | zero => simp
    | succ k ih =>
      rw [pow_succ, Module.End.mul_apply, ih, pow_succ, End.mul_def, Q.map_comp]
      exact assoc _ _ _
  have hs : IsNilpotent S := ⟨p, by ext f; exact (hpow p f).trans (Q_shift_nilpotent hU f)⟩
  obtain ⟨e, he⟩ := hs.isUnit_one_sub
  have hmap (f : H) : e.val f = f ≫ Q.map diff := by
    rw [he]
    change f - f ≫ Q.map towerShift = f ≫ Q.map diff
    have hd : Q.map diff = Q.map (𝟙 (prodComplex stage)) - Q.map towerShift :=
      Q.map_sub
    rw [hd, Q.map_id, comp_sub, comp_id]
  constructor
  · intro f g h
    have heq : e.val f = e.val g := (hmap f).trans (h.trans (hmap g).symm)
    have inv_left (k : H) : e.inv (e.val k) = k :=
      congrArg (fun v : Module.End ℤ H => v k) e.inv_val
    exact (inv_left f).symm.trans ((congrArg e.inv heq).trans (inv_left g))
  · intro f
    refine ⟨e.inv f, ?_⟩
    change e.inv f ≫ Q.map diff = f
    rw [← hmap]
    exact congrArg (fun v : Module.End ℤ H => v f) e.val_inv

lemma hom_into_limit_zero {U : Co} {p : ℕ}
    (hU : ∀ i, killed p (U.X i).unop) (f : Q.obj U ⟶ Q.obj K) : f = 0 := by
  let T := triangleOfSES tiltExact
  have hT : T ∈ distTriang (DerivedCategory A) := triangleOfSES_distinguished tiltExact
  have hf : f ≫ T.mor₁ = 0 := (bijective_diff hU).injective (by
    change (f ≫ T.mor₁) ≫ T.mor₂ = 0 ≫ T.mor₂
    erw [assoc, comp_distTriang_mor_zero₁₂ T hT]
    exact (comp_zero.trans zero_comp.symm))
  let F := shiftFunctor (DerivedCategory A) (1 : ℤ)
  have hfs : F.map f ≫ T.mor₁⟦(1 : ℤ)⟧' = 0 := by
    erw [← F.map_comp, hf, F.map_zero]
  obtain ⟨g, hg⟩ := Triangle.coyoneda_exact₁ T hT (F.map f) hfs
  let e := (Q.commShiftIso (1 : ℤ)).app U
  have hUs (i : ℤ) : killed p ((U⟦(1 : ℤ)⟧).X i).unop :=
    hU (i+1)
  obtain ⟨g', h⟩ := (bijective_diff hUs).surjective (e.hom ≫ g)
  have hg' : (e.inv ≫ g') ≫ T.mor₂ = g := by
    change (e.inv ≫ g') ≫ Q.map diff = g
    change g' ≫ Q.map diff = e.hom ≫ g at h
    erw [assoc, h, ← assoc, e.inv_hom_id, id_comp]
  apply F.map_injective
  erw [F.map_zero, hg, ← hg', assoc, comp_distTriang_mor_zero₂₃ T hT, comp_zero]
  rfl

lemma stalk_into_limit_zero (M : A) (i : ℤ) (hM : B M)
    (f : Q.obj (Stalk M i) ⟶ Q.obj K) : f = 0 := by
  obtain ⟨p, hp⟩ := hM
  apply hom_into_limit_zero (p := p) _ f
  intro j
  by_cases hij : j = i
  · subst j
    exact killed_iso (HomologicalComplex.singleObjXSelf (.up ℤ) i M).unop hp
  · exact killed_zero (HomologicalComplex.isZero_single_obj_X (.up ℤ) i M j hij).unop p

end Counterexample

namespace Counterexample

open CategoryTheory.Preadditive CategoryTheory.Category HomologicalComplex
open DerivedCategory CategoryTheory.Pretriangulated

local instance : HasDerivedCategory A := HasDerivedCategory.standard A

abbrev evalTower (i : ℤ) : ℕᵒᵖ ⥤ A := tower ⋙ HomologicalComplex.eval A (.up ℤ) i

abbrev evalCone (i : ℤ) : Cone (evalTower i) :=
  (HomologicalComplex.eval A (.up ℤ) i).mapCone (limit.cone tower)

def evalConeLimit (i : ℤ) : IsLimit (evalCone i) :=
  isLimitOfPreserves _ (limit.isLimit tower)

lemma K_strictLE : K.IsStrictlyLE 0 := by
  rw [CochainComplex.isStrictlyLE_iff]
  intro i hi
  apply (IsZero.iff_id_eq_zero _).2
  apply (evalConeLimit i).hom_ext
  intro j
  change 𝟙 (K.X i) ≫ (limit.π tower j).f i = 0 ≫ (limit.π tower j).f i
  rw [id_comp, zero_comp]
  letI := (stage_bound j.unop).1
  exact ((stage j.unop).isZero_of_isStrictlyLE 0 i hi).eq_of_tgt _ _

end Counterexample


namespace Counterexample

open CategoryTheory.Preadditive CategoryTheory.Category HomologicalComplex
open DerivedCategory CategoryTheory.Pretriangulated

local instance : HasDerivedCategory A := HasDerivedCategory.standard A

abbrev πn (n : ℕ) : K ⟶ stage n := limit.π tower (op n)

lemma πn_succ (n : ℕ) : πn (n+1) ≫ transition n = πn n := by
  have h := limit.w tower ((homOfLE (Nat.le_add_right n 1)).op)
  rw [Functor.ofOpSequence_map_homOfLE_succ] at h
  exact h

lemma πn_succ_f (n : ℕ) (i : ℤ) :
    (πn (n+1)).f i ≫ (transition n).f i = (πn n).f i :=
  congrArg (fun f => f.f i) (πn_succ n)

lemma πn_scalar_zero (j n : ℕ) (h : n ≤ j) (i : ℤ) :
    x j • (πn n).f i = 0 := by
  have hf : (πn j).f i ≫ (tower.map (homOfLE h).op).f i = (πn n).f i :=
    congrArg (fun f => f.f i) (limit.w tower (homOfLE h).op)
  have hzero : x j • (transition j).f i = 0 := by
    change x j • (x j • (biprod.snd : doubledX (stage j) i ⟶ (stage j).X i)) = 0
    rw [smul_smul, x_sq]
    exact zero_smul R (biprod.snd : doubledX (stage j) i ⟶ (stage j).X i)
  have hz : x j • (πn j).f i = 0 := calc
    _ = x j • ((πn (j+1)).f i ≫ (transition j).f i) :=
      congrArg (fun f : K.X i ⟶ (stage j).X i => x j • f) (πn_succ_f j i).symm
    _ = (πn (j+1)).f i ≫ (x j • (transition j).f i) :=
      (CategoryTheory.Linear.comp_smul _ _ _ _ _ _).symm
    _ = 0 := (congrArg (fun f => (πn (j+1)).f i ≫ f) hzero).trans comp_zero
  let g : (stage j).X i ⟶ (stage n).X i := (tower.map (homOfLE h).op).f i
  change (πn j).f i ≫ g = (πn n).f i at hf
  calc
    _ = x j • ((πn j).f i ≫ g) :=
      congrArg (fun f : K.X i ⟶ (stage n).X i => x j • f) hf.symm
    _ = (x j • (πn j).f i) ≫ g := (CategoryTheory.Linear.smul_comp _ _ _ _ _ _).symm
    _ = 0 := (congrArg (fun f => f ≫ g) hz).trans zero_comp

abbrev nullCone (j : ℕ) (i : ℤ) : Cone (evalTower i) where
  pt := K.X (i+1)
  π := NatTrans.ofOpSequence (fun n => (πn n).f (i+1) ≫ stageHomotopy j n i) (by
    intro n
    have hh : (evalTower i).map (homOfLE (Nat.le_add_right n 1)).op =
        (transition n).f i :=
      congrArg (fun f => f.f i) (Functor.ofOpSequence_map_homOfLE_succ transition n)
    change (𝟙 _) ≫ ((πn n).f (i+1) ≫ stageHomotopy j n i) = _
    erw [id_comp, hh, assoc, ← stageHomotopy_comm, ← assoc, πn_succ_f]
    rfl)

def nullLimitHomotopy (j : ℕ) (i : ℤ) : K.X (i+1) ⟶ K.X i :=
  (evalConeLimit i).lift (nullCone j i)

@[simp] lemma nullLimitHomotopy_π (j : ℕ) (i : ℤ) (n : ℕ) :
    nullLimitHomotopy j i ≫ (πn n).f i = (πn n).f (i+1) ≫ stageHomotopy j n i :=
  (evalConeLimit i).fac (nullCone j i) (op n)

lemma nullScalar_limit (j : ℕ) : IsNullScalar (x j) K (nullLimitHomotopy j) := by
  intro i
  apply (evalConeLimit (i+1)).hom_ext
  intro z
  let n := z.unop
  change (x j • 𝟙 _) ≫ (πn n).f (i+1) =
    (K.d (i + 1) (i + 1 + 1) ≫ nullLimitHomotopy j (i+1) +
      nullLimitHomotopy j i ≫ K.d i (i+1)) ≫ (πn n).f (i+1)
  have h₁ :
      (K.d (i+1) (i+1+1) ≫ nullLimitHomotopy j (i+1)) ≫ (πn n).f (i+1) =
        (πn n).f (i+1) ≫ (stage n).d (i+1) (i+1+1) ≫ stageHomotopy j n (i+1) := by
    rw [assoc, nullLimitHomotopy_π, ← assoc, ← (πn n).comm, assoc]
  have h₂ :
      (nullLimitHomotopy j i ≫ K.d i (i+1)) ≫ (πn n).f (i+1) =
        (πn n).f (i+1) ≫ stageHomotopy j n i ≫ (stage n).d i (i+1) := by
    rw [assoc, ← (πn n).comm, ← assoc, nullLimitHomotopy_π, assoc]
  erw [CategoryTheory.Linear.smul_comp, id_comp, add_comp, h₁, h₂, ← comp_add]
  by_cases hn : j < n
  · rw [← nullScalar_stage n j hn i, CategoryTheory.Linear.comp_smul, comp_id]
  · rw [stageHomotopy_early j n (by omega), stageHomotopy_early j n (by omega),
      comp_zero, zero_comp, add_zero, comp_zero, πn_scalar_zero _ _ (by omega)]

def toHomotopy (r : R) (L : Co) (s : ∀ i : ℤ, L.X (i+1) ⟶ L.X i)
    (hs : IsNullScalar r L s) : Homotopy (r • 𝟙 L) 0 where
  hom i j := if h : j+1 = i then eqToHom (congrArg L.X h.symm) ≫ s j else 0
  zero i j hij := by
    have h : j+1 ≠ i := hij
    simp [h]
  comm i := by
    obtain ⟨k, rfl⟩ : ∃ k : ℤ, k+1 = i := ⟨i-1, by omega⟩
    change r • (𝟙 _) = dNext _ _ + prevD _ _ + 0
    rw [dNext_eq _ (i' := k+1+1) (show (ComplexShape.up ℤ).Rel (k+1) (k+1+1) from rfl),
      prevD_eq _ (j' := k) (show (ComplexShape.up ℤ).Rel k (k+1) from rfl)]
    simpa using hs k

lemma scalar_homology_map (r : R) (L : Co) (i : ℤ) :
    homologyMap (r • 𝟙 L) i = r • 𝟙 (L.homology i) := by
  change ShortComplex.homologyMap ((shortComplexFunctor A (.up ℤ) i).map (r • 𝟙 L)) =
    r • 𝟙 (L.homology i)
  have h : (shortComplexFunctor A (.up ℤ) i).map (r • 𝟙 L) =
      r • 𝟙 ((shortComplexFunctor A (.up ℤ) i).obj L) := by
    ext <;> rfl
  rw [h, ShortComplex.homologyMap_smul, ShortComplex.homologyMap_id]
  rfl

lemma K_homology_mem (i : ℤ) : B (K.homology i) := by
  refine ⟨1, ?_⟩
  intro l hl z
  obtain ⟨j, rfl⟩ : ∃ j, l = [j] := by
    cases l with
    | nil => simp at hl
    | cons j l =>
      have : l = [] := List.length_eq_zero_iff.mp (by simpa using hl)
      exact ⟨j, by rw [this]⟩
  have h := (toHomotopy (x j) K _ (nullScalar_limit j)).homologyMap_eq i
  rw [scalar_homology_map, homologyMap_zero] at h
  have hh := congrArg (fun f : K.homology i ⟶ K.homology i => f.unop z) h
  change x j • z = (0 : (K.homology i).unop ⟶ (K.homology i).unop) z at hh
  change x j • z = 0 at hh
  simpa only [word, List.map_cons, List.map_nil, List.prod_cons, List.prod_nil, mul_one] using hh

end Counterexample
namespace Counterexample

open CategoryTheory.Preadditive CategoryTheory.Category HomologicalComplex
open DerivedCategory CategoryTheory.Pretriangulated

local instance : HasDerivedCategory A := HasDerivedCategory.standard A

def zeroProjection (i : ℤ) : (n : ℕ) → (stage n).X i ⟶ (stage 0).X i
  | 0 => 𝟙 _
  | n+1 => biprod.snd ≫ zeroProjection i n

instance zeroProjection_epi (i : ℤ) (n : ℕ) : Epi (zeroProjection i n) := by
  induction n with
  | zero => change Epi (𝟙 _); infer_instance
  | succ n ih =>
    change Epi (biprod.snd ≫ zeroProjection i n)
    infer_instance

lemma tower_map_zero_f (i : ℤ) (n : ℕ) :
    (tower.map ((homOfLE (Nat.zero_le n)).op)).f i =
      (∏ k ∈ Finset.range n, x k) • zeroProjection i n := by
  induction n with
  | zero =>
    have hm : ((homOfLE (Nat.zero_le 0)).op) = 𝟙 (op (0 : ℕ)) := Subsingleton.elim _ _
    rw [hm, tower.map_id]
    change 𝟙 ((stage 0).X i) = _
    simp [zeroProjection]
  | succ n ih =>
    have hm : ((homOfLE (Nat.zero_le (n+1))).op) =
        ((homOfLE (Nat.le_add_right n 1)).op) ≫ ((homOfLE (Nat.zero_le n)).op) :=
      Subsingleton.elim _ _
    rw [hm, tower.map_comp, Functor.ofOpSequence_map_homOfLE_succ]
    change (transition n).f i ≫ (tower.map ((homOfLE (Nat.zero_le n)).op)).f i = _
    rw [ih]
    have h : (transition n).f i = x n • (biprod.snd :
        doubledX (stage n) i ⟶ (stage n).X i) := rfl
    erw [h, CategoryTheory.Linear.smul_comp, CategoryTheory.Linear.comp_smul, smul_smul,
      Finset.prod_range_succ, mul_comm]
    rfl

lemma stageZero_scalar_ne_zero (r : R) (hr : r ≠ 0) :
    r • 𝟙 ((stage 0).X 0) ≠ 0 := by
  intro h
  let e : (stage 0).X 0 ≅ op (ModuleCat.of R R) :=
    HomologicalComplex.singleObjXSelf (.up ℤ) (0 : ℤ) (op (ModuleCat.of R R))
  have hh := congrArg (fun f => e.inv ≫ f ≫ e.hom) h
  change e.inv ≫ (r • 𝟙 _) ≫ e.hom = e.inv ≫ 0 ≫ e.hom at hh
  have he : e.inv ≫ ((r • 𝟙 ((stage 0).X 0)) ≫ e.hom) = r • 𝟙 (op (ModuleCat.of R R)) := by
    rw [CategoryTheory.Linear.smul_comp, id_comp, CategoryTheory.Linear.comp_smul, e.inv_hom_id]
  rw [zero_comp, comp_zero] at hh
  rw [he] at hh
  have hz := congrArg (fun f : op (ModuleCat.of R R) ⟶ _ => f.unop (1 : R)) hh
  exact hr (by simpa [smul_eq_mul] using hz)

lemma tower_map_zero_ne_zero (n : ℕ) :
    (tower.map ((homOfLE (Nat.zero_le n)).op)).f 0 ≠ 0 := by
  intro h
  rw [tower_map_zero_f, ← comp_id (zeroProjection 0 n), ← CategoryTheory.Linear.comp_smul] at h
  apply stageZero_scalar_ne_zero _ (prod_x_ne_zero n)
  apply (cancel_epi (zeroProjection 0 n)).mp
  exact h.trans (comp_zero).symm

abbrev degreeZeroColimitCocone :=
  (CategoryTheory.forget (ModuleCat.{0} R)).mapCocone (coconeLeftOpOfCone (evalCone 0))

def degreeZeroColimit : IsColimit degreeZeroColimitCocone :=
  isColimitOfPreserves _ (isColimitCoconeLeftOpOfCone _ (evalConeLimit 0))

lemma degreeZero_projection_ne_zero :
    (limit.π tower (op 0)).f 0 ≠ 0 := by
  intro h
  let e := (HomologicalComplex.singleObjXSelf (.up ℤ) (0 : ℤ) (op (ModuleCat.of R R))).unop
  let z := e.hom (1 : R)
  have hz : degreeZeroColimitCocone.ι.app (op (op 0)) z =
      degreeZeroColimitCocone.ι.app (op (op 0)) 0 := by
    change ((limit.π tower (op 0)).f 0).unop z = ((limit.π tower (op 0)).f 0).unop 0
    rw [h, unop_zero]
    rfl
  obtain ⟨j, f, hf⟩ := (Types.FilteredColimit.isColimit_eq_iff' degreeZeroColimit (i := op (op 0)) z 0).mp hz
  let n := j.unop.unop
  have hh : f.unop = ((homOfLE (Nat.zero_le n)).op) := Subsingleton.elim _ _
  change ((tower.map f.unop).f 0).unop z = ((tower.map f.unop).f 0).unop 0 at hf
  rw [hh, map_zero] at hf
  apply tower_map_zero_ne_zero n
  apply Quiver.Hom.unop_inj
  apply ModuleCat.hom_ext
  apply LinearMap.ext
  intro a
  have hza : a = (e.inv a) • z := by
    change a = (e.inv a) • e.hom (1 : R)
    rw [← map_smul, smul_eq_mul, mul_one]
    exact (congrArg (fun g : ((stage 0).X 0).unop ⟶ ((stage 0).X 0).unop => g a)
      e.inv_hom_id).symm
  let g : ((stage 0).X 0).unop ⟶ ((stage n).X 0).unop :=
    ((tower.map ((homOfLE (Nat.zero_le n)).op)).f 0).unop
  change g.hom a = 0
  change g.hom z = 0 at hf
  calc
    _ = g.hom (e.inv.hom a • z) := congrArg g.hom hza
    _ = e.inv.hom a • g.hom z := g.hom.map_smul _ _
    _ = 0 := by rw [hf, smul_zero]

lemma H0_projection_ne_zero :
    homologyMap (limit.π tower (op 0)) 0 ≠ 0 := by
  intro h
  let L := stage 0
  letI := K_strictLE
  letI := (stage_bound 0).1
  haveI := K.isIso_iCycles 0 1 (by simp) ((K.isZero_of_isStrictlyLE 0 1 (by omega)).eq_of_tgt _ _)
  haveI := L.isIso_homologyπ (-1) 0 (by simp)
    ((HomologicalComplex.isZero_single_obj_X (.up ℤ) 0 (op (ModuleCat.of R R)) (-1) (by omega)).eq_of_src _ _)
  have hh := homologyπ_naturality (limit.π tower (op 0)) 0
  rw [h, comp_zero] at hh
  have hh' : cyclesMap (limit.π tower (op 0)) 0 = 0 :=
    (cancel_mono (L.homologyπ 0)).mp (hh.symm.trans zero_comp.symm)
  have hc := cyclesMap_i (limit.π tower (op 0)) 0
  rw [hh', zero_comp] at hc
  apply degreeZero_projection_ne_zero
  exact (cancel_epi (K.iCycles 0)).mp (hc.symm.trans comp_zero.symm)

end Counterexample

namespace Counterexample

open HomologicalComplex DerivedCategory

local instance : HasDerivedCategory A := HasDerivedCategory.standard A

lemma limit_properties :
    HasCohomologyIn B (Q.obj K) ∧ ¬ IsZero (Q.obj K) := by
  refine ⟨fun i => (B_homology_Q K i).2 (K_homology_mem i), fun h => ?_⟩
  have hz := ((DerivedCategory.homologyFunctor A 0).map_isZero h).eq_of_src
    ((DerivedCategory.homologyFunctor A 0).map (Q.map (limit.π tower (op 0)))) 0
  apply H0_projection_ne_zero
  have hn := (homologyFunctorFactors A 0).hom.naturality (limit.π tower (op 0))
  change (DerivedCategory.homologyFunctor A 0).map (Q.map (limit.π tower (op 0))) ≫ _ =
    _ ≫ homologyMap (limit.π tower (op 0)) 0 at hn
  erw [hz, zero_comp] at hn
  exact (cancel_epi ((homologyFunctorFactors A 0).hom.app K)).mp
    (hn.symm.trans comp_zero.symm)

lemma bounded_to_K_zero (X : DerivedCategory A) (m n : ℤ)
    (hXm : X.IsGE m) (hXn : X.IsLE n) (hXB : HasCohomologyIn B X)
    (f : X ⟶ Q.obj K) : f = 0 := by
  let p := (n - m + 1).toNat
  letI : X.IsGE m := hXm
  letI : X.IsLE n := hXn
  haveI : X.IsLE (m + (p : ℤ) - 1) :=
    DerivedCategory.TStructure.t.isLE_of_le X n _ (by dsimp [p]; omega)
  exact bounded_hom_zero stalk_into_limit_zero m p X hXB f

end Counterexample

namespace Counterexample

open CategoryTheory.Category CategoryTheory.Preadditive
open scoped DirectSum

instance countableR : Countable R := by
  haveI : Countable Poly :=
    Countable.of_equiv _ (AddMonoidAlgebra.coeffEquiv (R := ZMod 2) (M := ℕ →₀ ℕ)).symm
  exact Function.Surjective.countable Ideal.Quotient.mk_surjective

def countableModule : ObjectProperty A := fun M => Countable M.unop

lemma countable_of_iso {X Y : A} (e : X ≅ Y)
    (h : countableModule X) : countableModule Y := by
  letI : Countable X.unop := h
  exact Countable.of_equiv _ e.unop.toLinearEquiv.toEquiv.symm

instance : countableModule.IsClosedUnderIsomorphisms where
  of_iso := fun e h => countable_of_iso e h

lemma countable_of_isZero {X : A} (h : IsZero X) : countableModule X := by
  haveI := ModuleCat.isZero_iff_subsingleton.mp h.unop
  exact inferInstanceAs (Countable X.unop)

instance : countableModule.ContainsZero where
  exists_zero := ⟨0, isZero_zero _, countable_of_isZero (isZero_zero _)⟩

instance : countableModule.IsClosedUnderSubobjects where
  prop_of_mono {X Y} f hf h := by
    letI : Countable Y.unop := h
    exact (ModuleCat.epi_iff_surjective f.unop).mp inferInstance |>.countable

instance : countableModule.IsClosedUnderQuotients where
  prop_of_epi {X Y} f hf h := by
    letI : Countable X.unop := h
    exact (ModuleCat.mono_iff_injective f.unop).mp inferInstance |>.countable

lemma countable_product {J : Type} [Countable J] (D : J → A)
    (h : ∀ j, countableModule (D j)) : countableModule (∏ᶜ D) := by
  classical
  let M (j : J) := (D j).unop
  letI (j : J) : Countable (M j) := h j
  let e : (∏ᶜ D).unop ≅ ModuleCat.of R (⨁ j, M j) :=
    (opCoproductIsoProduct' (ModuleCat.coproductCoconeIsColimit M) (productIsProduct D)).unop
  haveI : Countable (⨁ j, M j) := inferInstanceAs (Countable (Π₀ j, M j))
  exact e.toLinearEquiv.injective.countable

instance : countableModule.IsClosedUnderFiniteProducts := by
  constructor
  intro J hJ
  constructor
  rintro X ⟨p⟩
  let D (j : J) := p.diag.obj (.mk j)
  let c : Fan D := Fan.mk X (fun j => p.π.app (.mk j))
  have hc : IsLimit c := by
    let e : p.diag ≅ Discrete.functor D := Discrete.natIsoFunctor
    exact IsLimit.ofIsoLimit ((IsLimit.postcomposeHomEquiv e p.cone).2 p.isLimit)
      (Cone.ext (Iso.refl _) (by rintro ⟨j⟩; simp [e, c]))

  exact countable_of_iso (hc.conePointUniqueUpToIso (productIsProduct D)).symm
    (countable_product D (fun j => (p.prop_diag_obj (.mk j))))

-- Quotients of one countably generated free module represent all countable modules.
instance : ObjectProperty.EssentiallySmall.{0} countableModule where
  exists_small_le' := by
    let q (S : Submodule R (ℕ →₀ R)) : A := op (ModuleCat.of R ((ℕ →₀ R) ⧸ S))
    refine ⟨ObjectProperty.ofObj q, inferInstance, fun M hM => ?_⟩
    letI : Countable M.unop := hM
    obtain ⟨f, hf⟩ := exists_surjective_nat M.unop
    let g := Finsupp.linearCombination R f
    let e := g.quotKerEquivOfSurjective (Finsupp.linearCombination_surjective R hf)
    exact ⟨q g.ker, ⟨g.ker⟩, ⟨e.toModuleIso.op⟩⟩

abbrev CountableModules := countableModule.FullSubcategory

universe s t

abbrev SmallModules : Type := SmallModel.{0} CountableModules

abbrev LiftedModules : Type s := ULiftHom.{t} (ULift.{s} SmallModules)

def smallEquivalence : LiftedModules.{s,t} ≌ CountableModules :=
  (ULiftHomULiftCategory.equiv.{t,s} SmallModules).symm.trans
    (equivSmallModel.{0} CountableModules).symm

instance : Preadditive LiftedModules.{s,t} :=
  .ofFullyFaithful smallEquivalence.fullyFaithfulFunctor

instance : smallEquivalence.{s,t}.functor.Additive :=
  smallEquivalence.fullyFaithfulFunctor.additive_ofFullyFaithful

instance : HasFiniteProducts LiftedModules.{s,t} where
  out _ := Adjunction.hasLimitsOfShape_of_equivalence smallEquivalence.functor

instance : Abelian LiftedModules.{s,t} :=
  abelianOfEquivalence smallEquivalence.functor

instance : PreservesFiniteLimits countableModule.ι := by
  letI {X Y : CountableModules} (f : X ⟶ Y) :
    PreservesLimit (parallelPair f 0) countableModule.ι := countableModule.preservesKernels_ι f
  exact CategoryTheory.Functor.preservesFiniteLimits_of_preservesKernels countableModule.ι

instance : PreservesFiniteColimits countableModule.ι := by
  letI {X Y : CountableModules} (f : X ⟶ Y) :
    PreservesColimit (parallelPair f 0) countableModule.ι := countableModule.preservesCokernels_ι f
  exact CategoryTheory.Functor.preservesFiniteColimits_of_preservesCokernels countableModule.ι

abbrev smallInclusion : LiftedModules.{s,t} ⥤ A :=
  smallEquivalence.functor ⋙ countableModule.ι

end Counterexample

open CategoryTheory CategoryTheory.Category Limits HomologicalComplex DerivedCategory
open OMA.S_mo_490367
open scoped ZeroObject

noncomputable section

namespace Counterexample

section DerivedTransfer

universe s t u v

variable {C : Type s} [Category.{t} C] [Abelian C]
  {D : Type u} [Category.{v} D] [Abelian D]
  [HasDerivedCategory C] [HasDerivedCategory D]
  (F : C ⥤ D) [F.Additive] [PreservesFiniteLimits F] [PreservesFiniteColimits F]

abbrev FC := F.mapHomologicalComplex (ComplexShape.up ℤ)
abbrev FH := F.mapHomotopyCategory (ComplexShape.up ℤ)
abbrev FQ := F.mapDerivedCategory

def chainHomologyIso (U : CochainComplex C ℤ) (i : ℤ) :
    ((FC F).obj U).homology i ≅ F.obj (U.homology i) :=
  (U.sc i).mapHomologyIso F

def derivedHomologyIso (X : DerivedCategory C) (i : ℤ) :
    (DerivedCategory.homologyFunctor D i).obj ((FQ F).obj X) ≅
      F.obj ((DerivedCategory.homologyFunctor C i).obj X) := by
  let U := (Q (C := C)).objPreimage X
  let e : Q.obj U ≅ X := Q.objObjPreimageIso X
  exact ((DerivedCategory.homologyFunctor D i).mapIso ((FQ F).mapIso e)).symm ≪≫
    (DerivedCategory.homologyFunctor D i).mapIso (F.mapDerivedCategoryFactors.app U) ≪≫
    (homologyFunctorFactors D i).app ((FC F).obj U) ≪≫ chainHomologyIso F U i ≪≫
    F.mapIso ((homologyFunctorFactors C i).app U).symm ≪≫
    F.mapIso ((DerivedCategory.homologyFunctor C i).mapIso e)

lemma acyclic_map {U : CochainComplex C ℤ} (hU : U.Acyclic) :
    ((FC F).obj U).Acyclic := by
  intro i
  rw [exactAt_iff_isZero_homology]
  exact (F.map_isZero ((hU i).isZero_homology)).of_iso (chainHomologyIso F U i)

lemma reflect_KInjective [F.Full] [F.Faithful] (V : CochainComplex C ℤ)
    [CochainComplex.IsKInjective ((FC F).obj V)] : V.IsKInjective where
  nonempty_homotopy_zero {U} f hU := by
    let Qc := HomotopyCategory.quotient C (ComplexShape.up ℤ)
    let Qd := HomotopyCategory.quotient D (ComplexShape.up ℤ)
    let e := F.mapHomotopyCategoryFactors (ComplexShape.up ℤ)
    have h := e.hom.naturality f
    change (FH F).map (Qc.map f) ≫ e.hom.app V =
      e.hom.app U ≫ Qd.map ((FC F).map f) at h
    have hh := HomotopyCategory.eq_of_homotopy _ _
      (CochainComplex.IsKInjective.homotopyZero ((FC F).map f) (acyclic_map F hU))
    have hz : Qd.map ((FC F).map f) = 0 := hh.trans (Qd.map_zero _ _)
    refine ⟨HomotopyCategory.homotopyOfEq f 0 ?_⟩
    change Qc.map f = Qc.map 0
    rw [Qc.map_zero]
    apply (FH F).map_injective
    rw [(FH F).map_zero]
    apply (cancel_mono (e.hom.app V)).1
    exact (h.trans (by rw [hz, comp_zero])).trans zero_comp.symm

-- Full faithfulness on complexes detects zero maps into this K-injective target.
lemma derived_map_zero_reflect [F.Full] [F.Faithful] (V : CochainComplex C ℤ)
    [CochainComplex.IsKInjective ((FC F).obj V)] (X : DerivedCategory C) (f : X ⟶ Q.obj V)
    (hf : (FQ F).map f = 0) : f = 0 := by
  haveI := reflect_KInjective F V
  let U := (Qh (C := C)).objPreimage X
  let e : Qh.obj U ≅ X := Qh.objObjPreimageIso X
  obtain ⟨g, hg⟩ := (CochainComplex.IsKInjective.Qh_map_bijective U V).surjective
    (e.hom ≫ f)
  let e' := F.mapDerivedCategoryFactorsh
  have h := e'.hom.naturality g
  change (FQ F).map (Qh.map g) ≫ e'.hom.app _ =
    e'.hom.app U ≫ Qh.map ((FH F).map g) at h
  have hz : Qh.map ((FH F).map g) = 0 := by
    have hmap : (FQ F).map (Qh.map g) = 0 := by
      calc
        _ = (FQ F).map (e.hom ≫ f) := congrArg (FQ F).map hg
        _ = (FQ F).map e.hom ≫ (FQ F).map f := (FQ F).map_comp e.hom f
        _ = (FQ F).map e.hom ≫ 0 := congrArg (fun k => (FQ F).map e.hom ≫ k) hf
        _ = 0 := comp_zero
    apply (cancel_epi (e'.hom.app U)).1
    exact h.symm.trans ((congrArg (fun k => k ≫ e'.hom.app _) hmap).trans
      (zero_comp.trans comp_zero.symm))
  have hg0 : g = 0 := by
    apply (FH F).map_injective
    rw [(FH F).map_zero]
    apply (CochainComplex.IsKInjective.Qh_map_bijective ((FH F).obj U) ((FC F).obj V)).injective
    exact hz.trans ((Qh (C := D)).map_zero _ _).symm
  rw [hg0, (Qh (C := C)).map_zero] at hg
  exact (cancel_epi e.hom).1 (hg.symm.trans comp_zero.symm)

lemma reflect_isZero [F.Faithful] (Y : C) (h : IsZero (F.obj Y)) : IsZero Y := by
  apply (IsZero.iff_id_eq_zero _).2
  apply F.map_injective
  rw [CategoryTheory.Functor.map_id, CategoryTheory.Functor.map_zero]
  exact (IsZero.iff_id_eq_zero _).1 h


lemma exists_preimage_complex [F.Full] [F.Faithful] (V : CochainComplex D ℤ)
    (hV : ∀ i : ℤ, ∃ U : C, Nonempty (F.obj U ≅ V.X i)) :
    ∃ U : CochainComplex C ℤ, Nonempty ((FC F).obj U ≅ V) := by
  choose X hX using hV
  let e (i : ℤ) := (hX i).some
  let g (i j : ℤ) : X i ⟶ X j := F.preimage ((e i).hom ≫ V.d i j ≫ (e j).inv)
  have hg (i j : ℤ) : F.map (g i j) = (e i).hom ≫ V.d i j ≫ (e j).inv :=
    F.map_preimage _
  let U : CochainComplex C ℤ :=
    { X := X
      d := g
      shape := by
        intro i j hij
        apply F.map_injective
        change F.map (g i j) = F.map 0
        rw [hg, Functor.map_zero, V.shape i j hij, zero_comp, comp_zero]
      d_comp_d' := by
        intro i j k hij hjk
        apply F.map_injective
        change F.map (g i j ≫ g j k) = F.map 0
        simp only [F.map_comp, F.map_zero, hg, assoc, Iso.inv_hom_id_assoc,
          V.d_comp_d_assoc, zero_comp, comp_zero] }
  refine ⟨U, ⟨HomologicalComplex.Hom.isoOfComponents e ?_⟩⟩
  intro i j hij
  change (e i).hom ≫ V.d i j = F.map (g i j) ≫ (e j).hom
  rw [hg]
  simp

end DerivedTransfer

end Counterexample

namespace Counterexample

open CategoryTheory.Category CategoryTheory.Preadditive HomologicalComplex
open DerivedCategory CategoryTheory.Pretriangulated

local instance : HasDerivedCategory A := HasDerivedCategory.standard A

lemma countable_biprod (X Y : A) (hX : countableModule X) (hY : countableModule Y) :
    countableModule (X ⊞ Y) := by
  letI : Countable X.unop := hX
  letI : Countable Y.unop := hY
  let e : (X ⊞ Y).unop ≅ ModuleCat.of R (X.unop × Y.unop) :=
    (biprod.opIso X.unop Y.unop).unop ≪≫ ModuleCat.biprodIsoProd X.unop Y.unop
  exact e.toLinearEquiv.injective.countable

lemma countable_stage (n : ℕ) (i : ℤ) : countableModule ((stage n).X i) := by
  induction n generalizing i with
  | zero =>
    by_cases hi : i = 0
    · subst i
      exact countable_of_iso
        (HomologicalComplex.singleObjXSelf (.up ℤ) 0 (op (ModuleCat.of R R))).symm countableR
    · exact countable_of_isZero (HomologicalComplex.isZero_single_obj_X (.up ℤ) 0 _ i hi)
  | succ n ih =>
    change countableModule ((stage n).X (i+1) ⊞ (stage n).X i)
    exact countable_biprod _ _ (ih (i+1)) (ih i)

abbrev P := prodComplex stage

-- The shifted cone represents the inverse limit and has countable terms.
abbrev coneModel : Co := (CochainComplex.mappingCone diff)⟦(-1 : ℤ)⟧

lemma countable_P (i : ℤ) : countableModule (P.X i) :=
  countable_product (fun n => (stage n).X i) (fun n => countable_stage n i)

lemma countable_coneModel (i : ℤ) : countableModule (coneModel.X i) := by
  change countableModule ((CochainComplex.mappingCone diff).X (i + -1))
  let j := i + -1
  exact countable_of_iso (HomologicalComplex.homotopyCofiber.XIsoBiprod diff j (j+1) rfl).symm
    (countable_biprod _ _ (countable_P (j+1)) (countable_P j))

instance diffCone_KInjective : (CochainComplex.mappingCone diff).IsKInjective := by
  rw [CochainComplex.isKInjective_iff_rightOrthogonal]
  exact (HomotopyCategory.subcategoryAcyclic A).rightOrthogonal.ext_of_isTriangulatedClosed₃
    (CochainComplex.mappingCone.triangleh diff)
    (HomotopyCategory.mappingCone_triangleh_distinguished diff)
    (CochainComplex.IsKInjective.rightOrthogonal P)
    (CochainComplex.IsKInjective.rightOrthogonal P)

def coneModelIso : Q.obj coneModel ≅ Q.obj K := by
  let T := (triangleOfSES tiltExact).rotate
  let T' := Q.mapTriangle.obj (CochainComplex.mappingCone.triangle diff)
  have hT : T ∈ distTriang (DerivedCategory A) :=
    rot_of_distTriang _ (triangleOfSES_distinguished tiltExact)
  have hT' : T' ∈ distTriang (DerivedCategory A) := mappingCone_triangle_distinguished diff
  let e := isoTriangleOfIso₁₂ T T' hT hT' (Iso.refl (Q.obj P)) (Iso.refl (Q.obj P))
    (by change Q.map diff ≫ 𝟙 _ = 𝟙 _ ≫ Q.map diff; simp)
  let e' : (Q.obj K)⟦(1 : ℤ)⟧ ≅ Q.obj (CochainComplex.mappingCone diff) :=
    Triangle.π₃.mapIso e
  exact ((Q (C := A)).commShiftIso (-1 : ℤ)).app (CochainComplex.mappingCone diff) ≪≫
    (shiftFunctor (DerivedCategory A) (-1 : ℤ)).mapIso e'.symm ≪≫
    (shiftEquiv (DerivedCategory A) (1 : ℤ)).unitIso.symm.app _

end Counterexample

namespace Counterexample

open CategoryTheory.Category DerivedCategory

universe s t

def smallB : ObjectProperty LiftedModules.{s,t} := fun M => B (smallInclusion.obj M)

lemma smallWeakSerre : IsWeakSerre smallB.{s,t} := by
  refine ⟨⟨0, B_zero (smallInclusion.map_isZero (isZero_zero _))⟩, ?_⟩
  intro M₀ M₁ M₂ M₃ M₄ f₀ f₁ f₂ f₃ h₀ h₁ h₂ he₀ he₁ he₂ hM₀ hM₁ hM₃ hM₄
  let S := (ShortComplex.mk f₁ f₂ h₁).map smallInclusion
  exact B_of_exact S.f S.g S.zero (he₁.map smallInclusion) hM₁ hM₃

local instance : HasDerivedCategory A := HasDerivedCategory.standard A
local instance : HasDerivedCategory LiftedModules.{s,t} := HasDerivedCategory.standard _

lemma lifted_counterexample :
    ∃ (Y : DerivedCategory LiftedModules.{s,t}), (∃ n : ℤ, Y.IsLE n) ∧
      HasCohomologyIn smallB.{s,t} Y ∧ ¬ IsZero Y ∧
      (∀ (X : DerivedCategory LiftedModules.{s,t}) (m n : ℤ), X.IsGE m → X.IsLE n →
        HasCohomologyIn smallB.{s,t} X → ∀ f : X ⟶ Y, f = 0) := by
  have hterms (i : ℤ) :
      ∃ U : LiftedModules.{s,t}, Nonempty (smallInclusion.{s,t}.obj U ≅ coneModel.X i) := by
    let V : CountableModules := ⟨coneModel.X i, countable_coneModel i⟩
    exact ⟨smallEquivalence.{s,t}.inverse.obj V,
      ⟨countableModule.ι.mapIso (smallEquivalence.{s,t}.counitIso.app V)⟩⟩
  obtain ⟨U, ⟨e⟩⟩ := exists_preimage_complex smallInclusion.{s,t} coneModel hterms
  haveI : CochainComplex.IsKInjective ((FC smallInclusion.{s,t}).obj U) :=
    CochainComplex.isKInjective_of_iso e.symm
  let Y := Q.obj U
  let eY : (FQ smallInclusion.{s,t}).obj Y ≅ Q.obj K :=
    smallInclusion.{s,t}.mapDerivedCategoryFactors.app U ≪≫ Q.mapIso e ≪≫ coneModelIso
  obtain ⟨hBK, hK0⟩ := limit_properties
  letI := K_strictLE
  have hYLE : Y.IsLE 0 := (DerivedCategory.isLE_iff Y 0).mpr (fun i hi =>
    reflect_isZero smallInclusion.{s,t} _ (
      ((DerivedCategory.isLE_iff (Q.obj K) 0).mp inferInstance i hi).of_iso
        ((derivedHomologyIso smallInclusion.{s,t} Y i).symm ≪≫
          (DerivedCategory.homologyFunctor A i).mapIso eY)))
  have hYB : HasCohomologyIn smallB.{s,t} Y := fun i =>
    B_iso (((DerivedCategory.homologyFunctor A i).mapIso eY).symm ≪≫
      derivedHomologyIso smallInclusion.{s,t} Y i) (hBK i)
  have hY0 : ¬ IsZero Y := fun h0 =>
    hK0 (((FQ smallInclusion.{s,t}).map_isZero h0).of_iso eY.symm)
  refine ⟨Y, ⟨0, hYLE⟩, hYB, hY0, ?_⟩
  intro X m n hXm hXn hXB f
  let W := (FQ smallInclusion.{s,t}).obj X
  have hWm : W.IsGE m := (DerivedCategory.isGE_iff W m).mpr (fun i hi =>
    (smallInclusion.{s,t}.map_isZero ((DerivedCategory.isGE_iff X m).mp hXm i hi)).of_iso
      (derivedHomologyIso smallInclusion.{s,t} X i))
  have hWn : W.IsLE n := (DerivedCategory.isLE_iff W n).mpr (fun i hi =>
    (smallInclusion.{s,t}.map_isZero ((DerivedCategory.isLE_iff X n).mp hXn i hi)).of_iso
      (derivedHomologyIso smallInclusion.{s,t} X i))
  have hWB : HasCohomologyIn B W := fun i =>
    B_iso (derivedHomologyIso smallInclusion.{s,t} X i).symm (hXB i)
  have hf := bounded_to_K_zero W m n hWm hWn hWB ((FQ smallInclusion.{s,t}).map f ≫ eY.hom)
  apply derived_map_zero_reflect smallInclusion.{s,t} U X f
  exact (cancel_mono eY.hom).1 (hf.trans zero_comp.symm)

end Counterexample

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_490367.main) := by
  intro h
  obtain ⟨Y, hY, hB, hnz, hzero⟩ := Counterexample.lifted_counterexample
  obtain ⟨X, m, n, hXm, hXn, hXB, f, hf⟩ :=
    h Counterexample.LiftedModules Counterexample.smallB Counterexample.smallWeakSerre Y hY hB hnz
  exact hf (hzero X m n hXm hXn hXB f)
