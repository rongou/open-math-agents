import OMAStatements.S_mo_405366
import Mathlib.Algebra.Category.ModuleCat.Simple

/- The crux is the following projection statement. For every field K, all K-vector
spaces V and W with a nonzero vector in at
least one of them, and all linear maps X : V → V, Y : W → W, F : V → W such that
∀ v, X (X v) = 0 and F (X v) = 0, ∀ w, Y (Y w) = 0, and ∀ v, Y (F v) = 0,
there exist linear maps P : V → V and Q : W → W such that P or Q is nonzero,
∀ v, P (P v) = P v, P (X v) = X (P v), Q (F v) = F (P v), and
∀ w, Q (Q w) = Q w, Q (Y w) = Y (Q w). There exist v₀ v₁ : V and w₀ w₁ : W
such that the images of P and Q lie in the spans of {v₀, v₁} and {w₀, w₁},
respectively. -/

open CategoryTheory CategoryTheory.Abelian CategoryTheory.Limits OMA.S_mo_405366
open scoped ModuleCat.Algebra

namespace OMA.Mo405366
noncomputable section

universe u

section Projection

variable {K V W : Type*} [Field K] [AddCommGroup V] [Module K V]
  [AddCommGroup W] [Module K W]

private lemma functional_one {v : V} (hv : v ≠ 0) : ∃ α : V →ₗ[K] K, α v = 1 := by
  have hv' : v ∉ (⊥ : Submodule K V) := by simpa using hv
  obtain ⟨α, _, h⟩ := LinearMap.exists_extend_of_notMem (0 : (⊥ : Submodule K V) →ₗ[K] K) hv' 1
  exact ⟨α, h⟩

private lemma lift_functional (X : V →ₗ[K] V) (α : V →ₗ[K] K) (v : V)
    (hx : ∀ z, X (X z) = 0) (hv : X v ≠ 0) (hα : ∀ z, X z = 0 → α z = 0) :
    ∃ β : V →ₗ[K] K, β v = 0 ∧ ∀ z, β (X z) = α z := by
  let b := ((LinearMap.ker X).liftQ α (fun z hz => hα z hz)).comp X.quotKerEquivRange.symm.toLinearMap
  have hn : v ∉ LinearMap.range X := by
    rintro ⟨z, rfl⟩
    exact hv (hx z)
  obtain ⟨β, hb, hvb⟩ := b.exists_extend_of_notMem hn 0
  refine ⟨β, hvb, fun z => ?_⟩
  have he := LinearMap.congr_fun hb (⟨X z, LinearMap.mem_range_self X z⟩ : LinearMap.range X)
  change β (X z) = b ⟨X z, LinearMap.mem_range_self X z⟩ at he
  refine he.trans ?_
  change (LinearMap.ker X).liftQ α (fun z hz => hα z hz) (X.quotKerEquivRange.symm
    ⟨X z, LinearMap.mem_range_self X z⟩) = α z
  rw [LinearMap.quotKerEquivRange_symm_apply_image X z (LinearMap.mem_range_self X z)]
  rfl

private def pairMap (α β : V →ₗ[K] K) (v w : V) : V →ₗ[K] V :=
  α.smulRight v + β.smulRight w

private lemma pairMap_apply (α β : V →ₗ[K] K) (v w z : V) :
    pairMap α β v w z = α z • v + β z • w := rfl

private lemma pairMap_mem (α β : V →ₗ[K] K) (v w z : V) :
    pairMap α β v w z ∈ Submodule.span K ({v, w} : Set V) := by
  rw [pairMap_apply]
  exact Submodule.add_mem _ (Submodule.smul_mem _ _ (Submodule.subset_span (by simp)))
    (Submodule.smul_mem _ _ (Submodule.subset_span (by simp)))

private lemma pairMap_idem (α β : V →ₗ[K] K) (v w : V)
    (hv : pairMap α β v w v = v) (hw : pairMap α β v w w = w) (z : V) :
    pairMap α β v w (pairMap α β v w z) = pairMap α β v w z := by
  conv_lhs => rw [pairMap_apply α β v w z]
  simp only [map_add, map_smul, hv, hw, pairMap_apply α β v w z]

private lemma right_functional (Y : W →ₗ[K] W) (z : W) (hz : z ≠ 0)
    (hzz : Y z = 0) :
    ∃ (γ : W →ₗ[K] K) (t : W), γ z = 1 ∧ γ t = 0 ∧ γ (Y t) • t = t ∧
      ∀ w, γ (Y w) • Y t = γ (Y w) • z := by
  by_cases hm : z ∈ LinearMap.range Y
  · obtain ⟨t, ht⟩ := hm
    obtain ⟨δ, hd⟩ := functional_one (K := K) hz
    let γ := δ - δ t • (δ.comp Y)
    have he : γ z = 1 := by simp [γ, hzz, hd]
    exact ⟨γ, t, he, by simp [γ, ht, hd], by simp [ht, he], fun w => by rw [ht]⟩
  · obtain ⟨γ, hg, hgz⟩ := LinearMap.exists_extend_of_notMem
      (0 : LinearMap.range Y →ₗ[K] K) hm 1
    refine ⟨γ, 0, hgz, map_zero γ, smul_zero _ , fun w => ?_⟩
    have hw := LinearMap.congr_fun hg (⟨Y w, LinearMap.mem_range_self Y w⟩ : LinearMap.range Y)
    have hw' : γ (Y w) = 0 := hw
    simp [hw']

private lemma left_functional (X : V →ₗ[K] V) (v : V) (α : V →ₗ[K] K)
    (hxx : ∀ z, X (X z) = 0) (h : X v = 0 ∨ ∀ z, X z = 0 → α z = 0) :
    ∃ β : V →ₗ[K] K, β v = 0 ∧ ∀ z, β (X z) • X v = α z • X v := by
  by_cases hv : X v = 0
  · exact ⟨0, rfl, fun z => by simp [hv]⟩
  obtain ⟨β, hb, hβ⟩ := lift_functional X α v hxx hv (h.resolve_left hv)
  exact ⟨β, hb, fun z => by rw [hβ]⟩

private lemma single_projection (X : V →ₗ[K] V) (hxx : ∀ v, X (X v) = 0)
    (hV : ∃ v : V, v ≠ 0) :
    ∃ (P : V →ₗ[K] V) (v w : V), P ≠ 0 ∧
      (∀ z, P (P z) = P z) ∧ (∀ z, P (X z) = X (P z)) ∧
      ∀ z, P z ∈ Submodule.span K ({v, w} : Set V) := by
  by_cases hn : ∃ v, X v ≠ 0
  · obtain ⟨v, hv⟩ := hn
    obtain ⟨δ, hδ⟩ := functional_one (K := K) hv
    let β := δ - δ v • δ.comp X
    have hb : β (X v) = 1 := by simp [β, hxx, hδ]
    have hbv : β v = 0 := by simp [β, hδ]
    let P := pairMap (β.comp X) β v (X v)
    have hp : P v = v := by simp [P, pairMap_apply, hb, hbv]
    refine ⟨P, v, X v, ?_, pairMap_idem _ _ _ _ hp ?_, ?_, pairMap_mem _ _ _ _⟩
    · intro hP
      have hv0 : v ≠ 0 := by intro hv0; simp [hv0] at hv
      exact hv0 (hp.symm.trans (by simp [hP]))
    · simp [pairMap_apply, hb, hxx]
    · intro z
      simp [P, pairMap_apply, hxx]
  · obtain ⟨v, hv⟩ := hV
    obtain ⟨α, hα⟩ := functional_one (K := K) hv
    have hX : X = 0 := by
      ext z
      simp only [LinearMap.zero_apply]
      by_contra hz
      exact hn ⟨z, hz⟩
    subst X
    let P := pairMap α 0 v 0
    have hp : P v = v := by simp [P, pairMap_apply, hα]
    refine ⟨P, v, 0, ?_, pairMap_idem _ _ _ _ hp (map_zero _), ?_, pairMap_mem _ _ _ _⟩
    · intro hP
      exact hv (hp.symm.trans (by simp [hP]))
    · simp

private lemma small_projection (X : V →ₗ[K] V) (Y : W →ₗ[K] W) (F : V →ₗ[K] W)
    (hXX : ∀ v, X (X v) = 0) (hYY : ∀ w, Y (Y w) = 0)
    (hFX : ∀ v, F (X v) = 0) (hYF : ∀ v, Y (F v) = 0)
    (hn : (∃ v : V, v ≠ 0) ∨ (∃ w : W, w ≠ 0)) :
    ∃ (P : V →ₗ[K] V) (Q : W →ₗ[K] W) (v₀ v₁ : V) (w₀ w₁ : W),
      (P ≠ 0 ∨ Q ≠ 0) ∧
      (∀ v, P (P v) = P v) ∧ (∀ w, Q (Q w) = Q w) ∧
      (∀ v, P (X v) = X (P v)) ∧ (∀ w, Q (Y w) = Y (Q w)) ∧
      (∀ v, Q (F v) = F (P v)) ∧
      (∀ v, P v ∈ Submodule.span K ({v₀, v₁} : Set V)) ∧
      (∀ w, Q w ∈ Submodule.span K ({w₀, w₁} : Set W)) := by
  by_cases hF : ∃ v, F v ≠ 0
  · have hpick : ∃ v, F v ≠ 0 ∧ (X v = 0 ∨ ∀ z, X z = 0 → F z = 0) := by
      by_cases h : ∃ v, X v = 0 ∧ F v ≠ 0
      · obtain ⟨v, hx, hf⟩ := h
        exact ⟨v, hf, Or.inl hx⟩
      · obtain ⟨v, hf⟩ := hF
        exact ⟨v, hf, Or.inr (fun z hz => Classical.byContradiction (fun h' => h ⟨z, hz, h'⟩))⟩
    obtain ⟨v, hv, h⟩ := hpick
    obtain ⟨γ, t, hγ, ht, htt, hY⟩ := right_functional Y (F v) hv (hYF v)
    let α := γ.comp F
    have hα : α v = 1 := hγ
    have ha : ∀ z, α (X z) = 0 := fun z => by simp [α, hFX]
    obtain ⟨β, hb, hX⟩ := left_functional X v α hXX
      (h.imp_right (fun hh z hz => by simp [α, hh z hz]))
    let P := pairMap α β v (X v)
    let Q := pairMap (γ.comp Y) γ t (F v)
    have hp : P v = v := by simp [P, pairMap_apply, hα, hb]
    have hp' : P (X v) = X v := by simpa [P, pairMap_apply, ha, hα] using hX v
    have hq : Q (F v) = F v := by simp [Q, pairMap_apply, hYF, hγ]
    have hq' : Q t = t := by simpa [Q, pairMap_apply, ht] using htt
    refine ⟨P, Q, v, X v, t, F v, Or.inr ?_,
      pairMap_idem _ _ _ _ hp hp', pairMap_idem _ _ _ _ hq' hq, ?_, ?_, ?_,
      pairMap_mem _ _ _ _, pairMap_mem _ _ _ _⟩
    · intro he
      exact hv (hq.symm.trans (by simp [he]))
    · intro z
      simpa [P, pairMap_apply, ha, hXX] using hX z
    · intro z
      simpa [Q, pairMap_apply, hYY, hYF] using (hY z).symm
    · intro z
      simp [P, Q, pairMap_apply, hYF, hFX, α]
  · have h0 : F = 0 := by
      ext v
      exact Classical.byContradiction (fun hv => hF ⟨v, hv⟩)
    subst F
    rcases hn with hn | hn
    · obtain ⟨P, v, w, hP, hp, hx, hm⟩ := single_projection X hXX hn
      exact ⟨P, 0, v, w, 0, 0, Or.inl hP, hp, by simp, hx, by simp, by simp, hm, by simp⟩
    · obtain ⟨Q, v, w, hQ, hq, hy, hm⟩ := single_projection Y hYY hn
      exact ⟨0, Q, 0, 0, v, w, Or.inr hQ, by simp, hq, by simp, hy, by simp, by simp, hm⟩

end Projection

/- The coordinates are the two vertex idempotents, the two loops, and the arrow
from the first vertex to the second. Every product of two arrows is zero. -/
private abbrev k : Type u := ULift.{u} (ZMod 2)
private abbrev A : Type u := WithConv (Fin 5 → k.{u})

private def mkA (a b x y z : k.{u}) : A.{u} := WithConv.toConv ![a, b, x, y, z]
private def co (a : A.{u}) (i : Fin 5) : k.{u} := a.ofConv i
private def mulA (a b : A.{u}) : A.{u} :=
  mkA (co a 0 * co b 0) (co a 1 * co b 1)
    (co a 0 * co b 2 + co a 2 * co b 0)
    (co a 1 * co b 3 + co a 3 * co b 1)
    (co a 0 * co b 4 + co a 4 * co b 1)

private instance : Mul A.{u} := ⟨mulA⟩
private instance : One A.{u} := ⟨mkA 1 1 0 0 0⟩

private lemma eq_A {a b : A.{u}} (h : ∀ i, co a i = co b i) : a = b :=
  WithConv.ofConv_injective (funext h)

private lemma one_A : (1 : A.{u}) = mkA 1 1 0 0 0 := rfl
private lemma mul_A (a b : A.{u}) : a * b = mulA a b := rfl

private instance : Ring A.{u} where
  __ := (inferInstance : AddCommGroup A.{u})
  __ := (inferInstance : Mul A.{u})
  __ := (inferInstance : One A.{u})
  zero_mul a := by apply eq_A; intro i; fin_cases i <;> simp [mul_A, mulA, mkA, co]
  mul_zero a := by apply eq_A; intro i; fin_cases i <;> simp [mul_A, mulA, mkA, co]
  one_mul a := by apply eq_A; intro i; fin_cases i <;> simp [mul_A, mulA, mkA, co, one_A]
  mul_one a := by apply eq_A; intro i; fin_cases i <;> simp [mul_A, mulA, mkA, co, one_A]
  mul_assoc a b c := by
    apply eq_A
    intro i
    fin_cases i <;> simp [mul_A, mulA, mkA, co] <;> ring
  left_distrib a b c := by
    apply eq_A
    intro i
    fin_cases i <;> simp [mul_A, mulA, mkA, co] <;> ring
  right_distrib a b c := by
    apply eq_A
    intro i
    fin_cases i <;> simp [mul_A, mulA, mkA, co] <;> ring

private instance : Algebra k.{u} A.{u} := Algebra.ofModule
  (fun c a b => by
    apply eq_A
    intro i
    fin_cases i <;> simp [mul_A, mulA, mkA, co])
  (fun c a b => by
    apply eq_A
    intro i
    fin_cases i <;> simp [mul_A, mulA, mkA, co])

private def basisA : Module.Basis (Fin 5) k.{u} A.{u} :=
  (Pi.basisFun k.{u} (Fin 5)).map (WithConv.linearEquiv k.{u} (Fin 5 → k.{u})).symm

private instance : Module.Finite k.{u} A.{u} := Module.Finite.of_basis basisA

private def unitAt (i : Fin 5) : A.{u} := WithConv.toConv (Pi.single i 1)

private lemma basisA_apply (i : Fin 5) : basisA i = unitAt i := by
  simp [basisA, unitAt, Pi.basisFun_apply]

private def e₀ := mkA 1 0 0 0 0
private def e₁ := mkA 0 1 0 0 0
private def x₀ := mkA 0 0 1 0 0
private def x₁ := mkA 0 0 0 1 0
private def f₀ := mkA 0 0 0 0 1

private lemma expand (a : A.{u}) :
    a = co a 0 • e₀ + co a 1 • e₁ + co a 2 • x₀ + co a 3 • x₁ + co a 4 • f₀ := by
  apply eq_A
  intro i
  fin_cases i <;> simp [e₀, e₁, x₀, x₁, f₀, mkA, co] <;> exact (mul_one _).symm

private lemma e_sum : e₀ + e₁ = 1 := by
  apply eq_A
  intro i
  fin_cases i <;> decide

private lemma e00 : e₀ * e₀ = e₀ := by decide
private lemma e11 : e₁ * e₁ = e₁ := by decide
private lemma e01 : e₀ * e₁ = 0 := by decide
private lemma e10 : e₁ * e₀ = 0 := by decide
private lemma e0x : e₀ * x₀ = x₀ := by decide
private lemma e1x : e₁ * x₁ = x₁ := by decide
private lemma xe0 : x₀ * e₀ = x₀ := by decide
private lemma xe1 : x₁ * e₁ = x₁ := by decide
private lemma e0f : e₀ * f₀ = f₀ := by decide
private lemma fe1 : f₀ * e₁ = f₀ := by decide
private lemma xe01 : x₀ * e₁ = 0 := by decide
private lemma xe10 : x₁ * e₀ = 0 := by decide
private lemma fe0 : f₀ * e₀ = 0 := by decide
private lemma xx0 : x₀ * x₀ = 0 := by decide
private lemma xx1 : x₁ * x₁ = 0 := by decide
private lemma fx1 : f₀ * x₁ = 0 := by decide
private lemma x0f : x₀ * f₀ = 0 := by decide

private inductive Vertex : Type u where
  | zero | one
  deriving DecidableEq

private instance : Finite Vertex.{u} :=
  Finite.of_injective (fun v : Vertex.{u} => match v with
    | .zero => false
    | .one => true) (by intro v w h; cases v <;> cases w <;> first | rfl | contradiction)

private inductive Arrow : Vertex.{u} → Vertex.{u} → Type u where
  | loop0 : Arrow .zero .zero
  | loop1 : Arrow .one .one
  | edge : Arrow .zero .one

private instance : Quiver Vertex.{u} := ⟨Arrow.{u}⟩

private def arrowIndex {i j : Vertex.{u}} : Arrow.{u} i j → Fin 5
  | .loop0 => 2
  | .loop1 => 3
  | .edge => 4

private def vertexIndex : Vertex.{u} → Fin 5
  | .zero => 0
  | .one => 1

private def idx {i j : Vertex.{u}} : Quiver.Path i j → Fin 5
  | .nil => vertexIndex i
  | .cons .nil a => arrowIndex a
  | .cons (.cons _ _) _ => 0

private def pathImg {i j : Vertex.{u}} (p : Quiver.Path i j) : A.{u} :=
  if p.length < 2 then unitAt (idx p) else 0

private lemma unitAt_ne (i : Fin 5) : unitAt.{u} i ≠ 0 := by
  intro h
  have h' := congrArg (fun a : A.{u} => co a i) h
  simp [co, unitAt] at h'

private lemma survives {i j : Vertex.{u}} (p : Quiver.Path i j) :
    pathImg p ≠ 0 ↔ p.length < 2 := by
  by_cases h : p.length < 2 <;> simp [pathImg, h, unitAt_ne]

private abbrev Surviving := {p : (Σ i j : Vertex.{u}, Quiver.Path i j) // pathImg p.2.2 ≠ 0}

private def unidx (i : Fin 5) : Σ s t : Vertex.{u}, Quiver.Path s t :=
  ![⟨.zero, .zero, .nil⟩, ⟨.one, .one, .nil⟩, ⟨.zero, .zero, .cons .nil Arrow.loop0⟩,
    ⟨.one, .one, .cons .nil Arrow.loop1⟩, ⟨.zero, .one, .cons .nil Arrow.edge⟩] i

private def pathEquiv : Surviving.{u} ≃ Fin 5 where
  toFun p := idx p.1.2.2
  invFun i := ⟨unidx i, (survives _).2 (by fin_cases i <;> decide)⟩
  left_inv := by
    rintro ⟨⟨i, j, p⟩, hp⟩
    apply Subtype.ext
    have h := (survives p).1 hp
    cases p with
    | nil => cases i <;> rfl
    | cons p a =>
      cases p with
      | nil => change Arrow.{u} _ _ at a; cases a <;> rfl
      | cons p b => simp only [Quiver.Path.length_cons] at h; omega
  right_inv i := by fin_cases i <;> rfl

private lemma path_mul {i j l : Vertex.{u}} (p : Quiver.Path i j) (q : Quiver.Path j l) :
    pathImg p * pathImg q = pathImg (p.comp q) := by
  by_cases hp : p.length < 2
  · by_cases hq : q.length < 2
    · cases p with
      | nil =>
        rw [Quiver.Path.nil_comp]
        cases q with
        | nil => cases i <;> decide
        | cons q a =>
          cases q with
          | nil => change Arrow.{u} _ _ at a; cases a <;> decide
          | cons q b => simp only [Quiver.Path.length_cons] at hq; omega
      | cons p a =>
        cases p with
        | cons p b => simp only [Quiver.Path.length_cons] at hp; omega
        | nil =>
          change Arrow.{u} _ _ at a
          cases a <;> cases q with
          | nil => decide
          | cons q b =>
            cases q with
            | nil => change Arrow.{u} _ _ at b; cases b <;> decide
            | cons q c => simp only [Quiver.Path.length_cons] at hq; omega
    · have h : ¬ (p.comp q).length < 2 := by rw [Quiver.Path.length_comp]; omega
      simp only [pathImg, if_neg hq, if_neg h, mul_zero]
  · have h : ¬ (p.comp q).length < 2 := by rw [Quiver.Path.length_comp]; omega
    simp only [pathImg, if_neg hp, if_neg h, zero_mul]

private lemma path_mul_ne {i j l m : Vertex.{u}} (p : Quiver.Path i j) (q : Quiver.Path l m)
    (hjl : j ≠ l) : pathImg p * pathImg q = 0 := by
  by_cases hp : p.length < 2
  · by_cases hq : q.length < 2
    · cases p with
      | nil =>
        cases q with
        | nil => cases i <;> cases l <;> first | contradiction | decide
        | cons q a =>
          cases q with
          | nil => change Arrow.{u} _ _ at a; cases a <;> cases i <;> first | contradiction | decide
          | cons q b => simp only [Quiver.Path.length_cons] at hq; omega
      | cons p a =>
        cases p with
        | cons p b => simp only [Quiver.Path.length_cons] at hp; omega
        | nil =>
          change Arrow.{u} _ _ at a
          cases a <;> cases q with
          | nil => cases l <;> first | contradiction | decide
          | cons q b =>
            cases q with
            | nil => change Arrow.{u} _ _ at b; cases b <;> decide
            | cons q c => simp only [Quiver.Path.length_cons] at hq; omega
    · simp [pathImg, hq]
  · simp [pathImg, hp]

private def outIdx {i j : Vertex.{u}} : Arrow.{u} i j → Fin 2
  | .loop0 => 0
  | .loop1 => 0
  | .edge => 1

private lemma algebra_string : IsStringAlgebra k.{u} A.{u} := by
  refine ⟨Vertex.{u}, inferInstance, inferInstance, ⟨Vertex.zero⟩, ?_, ⟨?_⟩⟩
  · constructor
    intro p q
    induction p using Quotient.inductionOn with
    | _ p =>
      induction q using Quotient.inductionOn with
      | _ q =>
        have he : Quiver.WeaklyConnectedComponent.mk (Vertex.zero : Vertex.{u}) =
            Quiver.WeaklyConnectedComponent.mk Vertex.one :=
          (Quiver.WeaklyConnectedComponent.eq Vertex.zero Vertex.one).2
            ⟨Quiver.Path.cons .nil (Sum.inl Arrow.edge)⟩
        change Quiver.WeaklyConnectedComponent.mk p = Quiver.WeaklyConnectedComponent.mk q
        cases p <;> cases q <;> first | rfl | exact he | exact he.symm
  · refine
      { pathImage := pathImg
        pathBasis := basisA.reindex pathEquiv.symm
        basis_eq := ?_
        short_ne_zero := fun p h => (survives p).2 h
        long_eq_zero := ⟨2, fun p h => if_neg (Nat.not_lt.mpr h)⟩
        mul_comp := path_mul
        mul_of_ne := path_mul_ne
        outgoing := ?_
        incoming := ?_
        successor := ?_
        predecessor := ?_ }
    · intro p
      change basisA.reindex pathEquiv.symm p = pathImg p.1.2.2
      rw [Module.Basis.reindex_apply, basisA_apply, pathImg, if_pos ((survives _).1 p.2)]
      rfl
    · intro i
      refine ⟨⟨fun a => outIdx a.2, ?_⟩⟩
      rintro ⟨j, a⟩ ⟨l, b⟩ h
      change Arrow.{u} _ _ at a b
      cases a <;> cases b <;> first | rfl | contradiction
    · intro j
      refine ⟨⟨fun a => outIdx a.2, ?_⟩⟩
      rintro ⟨i, a⟩ ⟨l, b⟩ h
      change Arrow.{u} _ _ at a b
      cases a <;> cases b <;> first | rfl | contradiction
    · intros
      exact ⟨fun p _ => (p.2 rfl).elim⟩
    · intros
      exact ⟨fun p _ => (p.2 rfl).elim⟩

private lemma e1x0 : e₁ * x₀ = 0 := by decide
private lemma e0x1 : e₀ * x₁ = 0 := by decide
private lemma e1f : e₁ * f₀ = 0 := by decide

private def rho (M : ModuleCat.{u} A.{u}) : A.{u} →ₐ[k.{u}] Module.End k.{u} M := Algebra.lsmul k.{u} k.{u} M

private abbrev At (M : ModuleCat.{u} A.{u}) (e : A.{u}) :=
  LinearMap.ker (rho M e - LinearMap.id)

private lemma fixed {M : ModuleCat.{u} A.{u}} {e : A.{u}} (z : At M e) :
    e • (z : M) = (z : M) := sub_eq_zero.mp z.2

private lemma across {M : ModuleCat.{u} A.{u}} {e b c : A.{u}} (h : b * e = c) (z : At M e) :
    b • (z : M) = c • (z : M) := by
  calc
    _ = b • (e • (z : M)) := by rw [fixed z]
    _ = _ := by rw [← mul_smul, h]

private def cut (M : ModuleCat.{u} A.{u}) (e : A.{u}) (he : e * e = e) : M →ₗ[k.{u}] At M e :=
  (rho M e).codRestrict _ (fun z => sub_eq_zero.mpr (by
    change e • (e • z) = e • z
    rw [← mul_smul, he]))

private def turn (M : ModuleCat.{u} A.{u}) (e e' b : A.{u}) (hb : e' * b = b) :
    At M e →ₗ[k.{u}] At M e' :=
  ((rho M b).comp (At M e).subtype).codRestrict _ (fun z => sub_eq_zero.mpr (by
    change e' • (b • (z : M)) = b • (z : M)
    rw [← mul_smul, hb]))

private lemma cut_turn (M : ModuleCat.{u} A.{u}) {e e' b : A.{u}} (he : e * e = e)
    (he' : e' * e' = e') (hl : e' * b = b) (hr : b * e = b) (z : M) :
    cut M e' he' (b • z) = turn M e e' b hl (cut M e he z) := by
  apply Subtype.ext
  change e' • (b • z) = b • (e • z)
  rw [← mul_smul, ← mul_smul, hl, hr]

private lemma cut_zero (M : ModuleCat.{u} A.{u}) {e b : A.{u}} (he : e * e = e)
    (h : e * b = 0) (z : M) : cut M e he (b • z) = 0 := by
  apply Subtype.ext
  change e • (b • z) = 0
  rw [← mul_smul, h, zero_smul]

private lemma cut_fixed (M : ModuleCat.{u} A.{u}) {e : A.{u}} (he : e * e = e)
    (z : At M e) : cut M e he (z : M) = z := Subtype.ext (fixed z)

private lemma idem_on_indec (M : ModuleCat.{u} A.{u}) (hM : Indecomposable M)
    (g : M →ₗ[A.{u}] M) (hg : ∀ z, g (g z) = g z) (hn : g ≠ 0) :
    ∀ z, g z = z := by
  have hci : IsCompl g.range g.ker :=
    LinearMap.IsProj.isCompl (show LinearMap.IsProj g.range g from
      ⟨LinearMap.mem_range_self g, by rintro _ ⟨z, rfl⟩; exact hg z⟩)
  let U := ModuleCat.of A.{u} g.range
  let V := ModuleCat.of A.{u} g.ker
  let e : M ≅ U ⊞ V :=
    (Submodule.prodEquivOfIsCompl g.range g.ker hci).symm.toModuleIso ≪≫
      (ModuleCat.biprodIsoProd U V).symm
  rcases hM.2 U V e with h | h
  · have : Subsingleton g.range := ModuleCat.subsingleton_of_isZero h
    exfalso
    apply hn
    ext z
    exact congrArg Subtype.val (Subsingleton.elim (⟨g z, LinearMap.mem_range_self g z⟩ : g.range) 0)
  · have : Subsingleton g.ker := ModuleCat.subsingleton_of_isZero h
    intro z
    apply sub_eq_zero.mp
    exact congrArg Subtype.val
      (Subsingleton.elim (⟨g z - z, by simp [hg]⟩ : g.ker) 0)

/- A module decomposes as a vector space into the two vertex subspaces.
The projection chosen on these subspaces commutes with all five basis elements,
so it gives a nonzero module projection. Indecomposability makes it the identity. -/
private lemma size_bound (M : ModuleCat.{u} A.{u}) [Module.Finite k.{u} M]
    (hM : Indecomposable M) : Module.finrank k.{u} M ≤ 4 := by
  classical
  let V := At M e₁
  let W := At M e₀
  let v := cut M e₁ e11
  let w := cut M e₀ e00
  let X := turn M e₁ e₁ x₁ e1x
  let Y := turn M e₀ e₀ x₀ e0x
  let F := turn M e₁ e₀ f₀ e0f
  have hsum (z : M) : (v z : M) + (w z : M) = z := by
    change e₁ • z + e₀ • z = z
    rw [add_comm, ← add_smul, e_sum, one_smul]
  have hn : (∃ z : V, z ≠ 0) ∨ (∃ z : W, z ≠ 0) := by
    by_contra h
    apply hM.1
    rw [ModuleCat.isZero_iff_subsingleton]
    push Not at h
    exact subsingleton_of_forall_eq 0 (fun z => by
      rw [← hsum z, h.1 (v z), h.2 (w z)]
      simp)
  have hXX (z : V) : X (X z) = 0 := by
    apply Subtype.ext
    change x₁ • (x₁ • (z : M)) = 0
    rw [← mul_smul, xx1, zero_smul]
  have hYY (z : W) : Y (Y z) = 0 := by
    apply Subtype.ext
    change x₀ • (x₀ • (z : M)) = 0
    rw [← mul_smul, xx0, zero_smul]
  have hFX (z : V) : F (X z) = 0 := by
    apply Subtype.ext
    change f₀ • (x₁ • (z : M)) = 0
    rw [← mul_smul, fx1, zero_smul]
  have hYF (z : V) : Y (F z) = 0 := by
    apply Subtype.ext
    change x₀ • (f₀ • (z : M)) = 0
    rw [← mul_smul, x0f, zero_smul]
  obtain ⟨P, Q, v₀, v₁, w₀, w₁, hPQ, hPP, hQQ, hPX, hQY, hQF, hPspan, hQspan⟩ :=
    small_projection X Y F hXX hYY hFX hYF hn
  let gk : M →ₗ[k.{u}] M := (V.subtype.comp (P.comp v)) + (W.subtype.comp (Q.comp w))
  have hgk (z : M) : gk z = (P (v z) : M) + (Q (w z) : M) := rfl
  have hV (z : V) : gk (z : M) = (P z : M) := by
    rw [hgk]
    have h : w (z : M) = 0 := Subtype.ext (by
      change e₀ • (z : M) = 0
      rw [across e01 z, zero_smul])
    rw [show v (z : M) = z from cut_fixed M e11 z, h, map_zero, Submodule.coe_zero, add_zero]
  have hW (z : W) : gk (z : M) = (Q z : M) := by
    rw [hgk]
    have h : v (z : M) = 0 := Subtype.ext (by
      change e₁ • (z : M) = 0
      rw [across e10 z, zero_smul])
    rw [show w (z : M) = z from cut_fixed M e00 z, h, map_zero, Submodule.coe_zero, zero_add]
  have he₁ (z : M) : gk (e₁ • z) = e₁ • gk z := by
    change gk (↑(v z) : M) = e₁ • gk z
    rw [hV, hgk, smul_add, fixed (P (v z)), across e10 (Q (w z)), zero_smul, add_zero]
  have he₀ (z : M) : gk (e₀ • z) = e₀ • gk z := by
    change gk (↑(w z) : M) = e₀ • gk z
    rw [hW, hgk, smul_add, fixed (Q (w z)), across e01 (P (v z)), zero_smul, zero_add]
  have hx₁ (z : M) : gk (x₁ • z) = x₁ • gk z := by
    rw [hgk, hgk, smul_add, across xe10 (Q (w z)), zero_smul, add_zero]
    rw [show w (x₁ • z) = 0 from cut_zero M e00 e0x1 z, map_zero, Submodule.coe_zero, add_zero]
    rw [show v (x₁ • z) = X (v z) from cut_turn M e11 e11 e1x xe1 z, hPX]
    rfl
  have hx₀ (z : M) : gk (x₀ • z) = x₀ • gk z := by
    rw [hgk, hgk, smul_add, across xe01 (P (v z)), zero_smul, zero_add]
    rw [show v (x₀ • z) = 0 from cut_zero M e11 e1x0 z, map_zero, Submodule.coe_zero, zero_add]
    rw [show w (x₀ • z) = Y (w z) from cut_turn M e00 e00 e0x xe0 z, hQY]
    rfl
  have hf₀ (z : M) : gk (f₀ • z) = f₀ • gk z := by
    rw [hgk, hgk, smul_add, across fe0 (Q (w z)), zero_smul, add_zero]
    rw [show v (f₀ • z) = 0 from cut_zero M e11 e1f z, map_zero, Submodule.coe_zero, zero_add]
    rw [show w (f₀ • z) = F (v z) from cut_turn M e11 e00 e0f fe1 z, hQF]
    rfl
  let g : M →ₗ[A.{u}] M :=
    { toFun := gk
      map_add' := gk.map_add
      map_smul' := by
        intro a z
        change gk (a • z) = a • gk z
        conv_lhs => rw [expand a]
        conv_rhs => rw [expand a]
        simp only [add_smul, smul_assoc, map_add, map_smul, he₀, he₁, hx₀, hx₁, hf₀] }
  have hgz (z : M) : g z = gk z := rfl
  have hg : ∀ z, g (g z) = g z := by
    intro z
    simp only [hgz]
    rw [hgk z, map_add, hV, hW, hPP, hQQ]
  have hgn : g ≠ 0 := by
    intro h
    have hh (z : M) : gk z = 0 := by simpa [h] using (hgz z).symm
    rcases hPQ with hp | hq
    · apply hp
      apply LinearMap.ext
      intro z
      apply Subtype.ext
      exact (hV z).symm.trans (hh z)
    · apply hq
      apply LinearMap.ext
      intro z
      apply Subtype.ext
      exact (hW z).symm.trans (hh z)
  have hid := idem_on_indec M hM g hg hgn
  have hPv (z : V) : P z = z := Subtype.ext ((hV z).symm.trans (hid z))
  have hQw (z : W) : Q z = z := Subtype.ext ((hW z).symm.trans (hid z))
  have span_bound {T : Type u} [AddCommGroup T] [Module k.{u} T] (a b : T)
      (h : ∀ z : T, z ∈ Submodule.span k.{u} ({a, b} : Set T)) : Module.finrank k.{u} T ≤ 2 := by
    let s : Finset T := {a, b}
    have hs : Submodule.span k.{u} (s : Set T) = ⊤ := by
      have hset : (s : Set T) = {a, b} := by simp [s]
      rw [hset]
      exact top_unique (fun z _ => h z)
    have hc : s.card ≤ 2 := by
      calc
        s.card ≤ ({b} : Finset T).card + 1 := Finset.card_insert_le _ _
        _ = 2 := by simp
    have hr := (finrank_span_finset_le_card (R := k.{u}) s).trans hc
    change Module.finrank k.{u} (Submodule.span k.{u} (s : Set T)) ≤ 2 at hr
    rwa [hs, finrank_top] at hr
  have h1 := span_bound v₀ v₁ (fun z => hPv z ▸ hPspan z)
  have h2 := span_bound w₀ w₁ (fun z => hQw z ▸ hQspan z)
  change Module.finrank k.{u} V ≤ 2 at h1
  change Module.finrank k.{u} W ≤ 2 at h2
  have hf : Function.Surjective (V.subtype.coprod W.subtype) :=
    fun z => ⟨(v z, w z), hsum z⟩
  have hb := LinearMap.finrank_le_finrank_of_surjective hf
  rw [Module.finrank_prod] at hb
  omega

private instance : Finite A.{u} :=
  Finite.of_injective WithConv.ofConv WithConv.ofConv_injective

private instance module_structures_finite (n : ℕ) : Finite (Module A.{u} (Fin n → k.{u})) :=
  Finite.of_injective (fun m : Module A.{u} (Fin n → k.{u}) =>
    fun (a : A.{u}) (x : Fin n → k.{u}) => @SMul.smul A.{u} (Fin n → k.{u}) m.toSMul a x)
    (fun m m' h => Module.ext' m m' (fun a x => congrFun (congrFun h a) x))

private def model (n : Fin 5) (m : Module A.{u} (Fin n.val → k.{u})) : ModuleCat.{u} A.{u} :=
  @ModuleCat.of A.{u} _ (Fin n.val → k.{u}) inferInstance m

private def Catalogue := {p : Σ n : Fin 5, Module A.{u} (Fin n.val → k.{u}) //
  Indecomposable (model p.1 p.2)}

private lemma indec_iso {M N : ModuleCat.{u} A.{u}} (e : M ≅ N) (h : Indecomposable M) :
    Indecomposable N := by
  refine ⟨fun hz => h.1 (hz.of_iso e), fun Y Z f => h.2 Y Z (e ≪≫ f)⟩

/- Over the two-element field, each of the five possible carrier spaces admits
only finitely many actions of the finite ring. -/
private lemma algebra_rep_finite : IsRepresentationFinite k.{u} A.{u} := by
  classical
  have : Finite Catalogue := inferInstanceAs (Finite {p : Σ n : Fin 5,
    Module A.{u} (Fin n.val → k.{u}) // Indecomposable (model p.1 p.2)})
  let : Fintype Catalogue := Fintype.ofFinite _
  let e := Fintype.equivFin Catalogue
  let reps (i : Fin (Fintype.card Catalogue)) := model (e.symm i).1.1 (e.symm i).1.2
  refine ⟨_, reps, fun i => ⟨?_, (e.symm i).2⟩, ?_⟩
  · have : Finite (reps i) := inferInstanceAs (Finite (Fin (e.symm i).1.1.val → k.{u}))
    infer_instance
  · intro M hM hi
    let := hM
    let n : Fin 5 := ⟨Module.finrank k.{u} M, by have := size_bound M hi; omega⟩
    let l : (Fin n.val → k.{u}) ≃ₗ[k.{u}] M := (Module.finBasis k.{u} M).equivFun.symm
    let m := l.toAddEquiv.module A.{u}
    let f : model n m ≅ M := (l.toAddEquiv.linearEquiv A.{u}).toModuleIso
    let p : Catalogue := ⟨⟨n, m⟩, indec_iso f.symm hi⟩
    refine ⟨e p, ?_⟩
    change Nonempty (M ≅ model (e.symm (e p)).1.1 (e.symm (e p)).1.2)
    rw [e.symm_apply_apply]
    exact ⟨f.symm⟩

private def chiIndex (i : Bool) : Fin 5 := if i then 1 else 0
private def loopIndex (i : Bool) : Fin 5 := if i then 3 else 2
private def loop (i : Bool) : A.{u} := if i then x₁ else x₀

private def chi (i : Bool) : A.{u} →+* k.{u} where
  toFun a := co a (chiIndex i)
  map_zero' := rfl
  map_one' := by cases i <;> rfl
  map_add' _ _ := rfl
  map_mul' a b := by cases i <;> rfl

private lemma derivative (i : Bool) (a b : A.{u}) :
    co (a * b) (loopIndex i) =
      chi.{u} i a * co b (loopIndex i) + co a (loopIndex i) * chi.{u} i b := by
  cases i <;> rfl

private lemma chi_loop (i : Bool) : chi.{u} i (loop.{u} i) = 0 := by
  cases i <;> decide

private lemma loop_coord (i : Bool) : co (loop.{u} i) (loopIndex i) = 1 := by
  cases i <;> decide

private def S (i : Bool) : ModuleCat.{u} A.{u} :=
  @ModuleCat.of A.{u} _ k.{u} inferInstance (Module.compHom k.{u} (chi.{u} i))

private lemma chi_algebraMap (i : Bool) (c : k.{u}) : chi.{u} i (algebraMap k.{u} A.{u} c) = c := by
  change chi.{u} i (c • (1 : A.{u})) = c
  cases i <;> exact mul_one c

private lemma S_indec (i : Bool) : Indecomposable (S.{u} i) := by
  let equiv : k.{u} ≃ₗ[k.{u}] S.{u} i :=
    { (AddEquiv.refl k.{u}) with
      map_smul' := fun c s => by
        change c * s = chi.{u} i (algebraMap k.{u} A.{u} c) * s
        rw [chi_algebraMap] }
  have hf : Module.finrank k.{u} (S.{u} i) = 1 := equiv.finrank_eq.symm.trans (Module.finrank_self k.{u})
  let := simple_of_finrank_eq_one hf
  exact indecomposable_of_simple (S.{u} i)

private instance (i : Bool) : Finite (S.{u} i) := inferInstanceAs (Finite k.{u})

private def onto (i : Bool) : A.{u} →ₗ[A.{u}] S.{u} i where
  toFun a := chi.{u} i a
  map_add' a b := map_add (chi.{u} i) a b
  map_smul' a b := map_mul (chi.{u} i) a b

private lemma onto_surj (i : Bool) : Function.Surjective (onto.{u} i) := by
  intro s
  refine ⟨mkA s s 0 0 0, ?_⟩
  cases i <;> rfl

private abbrev SES (i : Bool) : ShortComplex (ModuleCat.{u} A.{u}) := (onto.{u} i).shortComplexKer

private lemma ses_exact (i : Bool) : (SES.{u} i).ShortExact :=
  LinearMap.shortExact_shortComplexKer (onto_surj.{u} i)

private lemma ext_onto (i j : Bool) :
    Function.Surjective (fun f : Ext (SES.{u} i).X₁ (S.{u} j) 0 =>
      (ses_exact.{u} i).extClass.comp f (add_zero 1)) := by
  let : Projective (SES.{u} i).X₂ := inferInstanceAs (Projective (ModuleCat.of A.{u} A.{u}))
  exact precomp_extClass_surjective_of_projective_X₂ (S.{u} j) (ses_exact.{u} i) 0

private def loopKer (i : Bool) : (SES.{u} i).X₁ := ⟨loop.{u} i, chi_loop.{u} i⟩

private def loopMap (i : Bool) : (SES.{u} i).X₁ ⟶ S.{u} i :=
  ModuleCat.ofHom (R := A.{u}) (X := (SES.{u} i).X₁) (Y := S.{u} i)
    { toFun := fun z => (show S.{u} i from co (z : A.{u}) (loopIndex i))
      map_add' := fun _ _ => rfl
      map_smul' := by
        intro a z
        change co (a * (z : A.{u})) (loopIndex i) = chi.{u} i a * co (z : A.{u}) (loopIndex i)
        have hz : chi.{u} i (z : A.{u}) = 0 := z.2
        rw [derivative.{u}, hz, mul_zero, add_zero] }

/- The loop coefficient defines a map from the kernel to the vertex simple.
Every map from the regular module to that simple vanishes on the loop. -/
private lemma ext_self_pos (i : Bool) : 0 < Module.finrank k.{u} (Ext (S.{u} i) (S.{u} i) 1) := by
  have : Finite (SES.{u} i).X₁ := inferInstanceAs (Finite ((onto.{u} i).ker))
  have : Finite ((SES.{u} i).X₁ ⟶ S.{u} i) :=
    Finite.of_injective (fun f => fun z => f z)
      (fun f g h => ModuleCat.hom_ext (LinearMap.ext (congrFun h)))
  have : Finite (Ext (SES.{u} i).X₁ (S.{u} i) 0) :=
    Finite.of_equiv _ Ext.addEquiv₀.symm.toEquiv
  have : Finite (Ext (S.{u} i) (S.{u} i) 1) := Finite.of_surjective _ (ext_onto.{u} i i)
  have hn : (ses_exact.{u} i).extClass.comp (Ext.mk₀ (loopMap.{u} i)) (add_zero 1) ≠ 0 := by
    intro h
    obtain ⟨t, ht⟩ := Ext.contravariant_sequence_exact₁ (ses_exact.{u} i) (S.{u} i)
      (Ext.mk₀ (loopMap.{u} i)) (add_zero 1) h
    obtain ⟨g, rfl⟩ := Ext.mk₀_bijective _ _ |>.surjective t
    rw [Ext.mk₀_comp_mk₀] at ht
    have hf : (SES.{u} i).f ≫ g = loopMap.{u} i := (Ext.mk₀_bijective _ _).injective ht
    have hh := congrArg (fun f : (SES.{u} i).X₁ ⟶ S.{u} i => f (loopKer.{u} i)) hf
    change g (loop.{u} i) = co (loop.{u} i) (loopIndex i) at hh
    have hh' : g (loop.{u} i) = (show S.{u} i from (1 : k.{u})) := hh.trans (loop_coord.{u} i)
    have hval : g (loop.{u} i) = 0 := by
      calc
        g (loop.{u} i) = g (loop.{u} i • (1 : A.{u})) := by change _ = g (loop.{u} i * 1); rw [mul_one]
        _ = loop.{u} i • g (1 : A.{u}) := g.hom.map_smul _ _
        _ = 0 := by
          change chi.{u} i (loop.{u} i) * (show k.{u} from g (1 : A.{u})) = (0 : k.{u})
          rw [chi_loop.{u}, zero_mul]
    rw [hval] at hh'
    exact zero_ne_one (show (0 : k.{u}) = 1 from hh')
  let : Nontrivial (Ext (S.{u} i) (S.{u} i) 1) := ⟨⟨_, 0, hn⟩⟩
  exact (Module.finrank_pos_iff_of_free k.{u} _).2 inferInstance

private def otherVertex : (SES.{u} false).X₁ := ⟨e₁, rfl⟩

private lemma right_corner (a : A.{u}) : e₁ * (a * e₁) = e₁ * a := by
  apply eq_A
  intro i
  fin_cases i <;> simp [mul_A, mulA, e₁, mkA, co]

private lemma every_cross_restricts (f : (SES.{u} false).X₁ ⟶ S.{u} true) :
    ∃ g : (SES.{u} false).X₂ ⟶ S.{u} true, (SES.{u} false).f ≫ g = f := by
  let g : A.{u} →ₗ[A.{u}] S.{u} true := LinearMap.toSpanSingleton A.{u} (S.{u} true) (f otherVertex.{u})
  refine ⟨ModuleCat.ofHom (X := A.{u}) (Y := S.{u} true) g, ?_⟩
  apply ModuleCat.hom_ext
  apply LinearMap.ext
  intro z
  change (z : A.{u}) • f otherVertex.{u} = f z
  have he (s : S.{u} true) : e₁ • s = s := by
    change chi.{u} true e₁ * (show k.{u} from s) = (show k.{u} from s)
    rw [show chi.{u} true e₁ = (1 : k.{u}) from rfl, one_mul]
  have hz : e₁ • ((z : A.{u}) • otherVertex.{u}) = e₁ • z :=
    Subtype.ext (right_corner (z : A.{u}))
  calc
    _ = f ((z : A.{u}) • otherVertex.{u}) := (f.hom.map_smul _ _).symm
    _ = f (e₁ • ((z : A.{u}) • otherVertex.{u})) := ((f.hom.map_smul e₁ _).trans (he _)).symm
    _ = f (e₁ • z) := congrArg (fun a => f a) hz
    _ = f z := (f.hom.map_smul _ _).trans (he _)

private lemma ext_cross_zero : Module.finrank k.{u} (Ext (S.{u} false) (S.{u} true) 1) = 0 := by
  have : Subsingleton (Ext (S.{u} false) (S.{u} true) 1) := subsingleton_of_forall_eq 0 (by
    intro x
    obtain ⟨t, ht⟩ := ext_onto.{u} false true x
    obtain ⟨f, rfl⟩ := Ext.mk₀_bijective _ _ |>.surjective t
    obtain ⟨g, hg⟩ := every_cross_restricts f
    change (ses_exact.{u} false).extClass.comp (Ext.mk₀ f) (add_zero 1) = x at ht
    rw [← ht, ← hg, ← Ext.mk₀_comp_mk₀]
    exact (ses_exact.{u} false).extClass_comp_assoc (Ext.mk₀ g))
  exact Module.finrank_eq_zero_of_subsingleton k.{u} _

end
end OMA.Mo405366

open OMA.Mo405366 in
theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_405366.main) := by
  intro h
  have hh := h k A algebra_string algebra_rep_finite (S false) (S true)
    (S_indec false) (S_indec true)
  exact (Nat.not_lt_zero _)
    ((lt_min (ext_self_pos false) (ext_self_pos true)).trans_le (hh.trans_eq ext_cross_zero))


