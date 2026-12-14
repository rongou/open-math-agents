import OMAStatements.S_mo_414412
import Mathlib
-- Credit: @pankajarm

namespace OMA.S_mo_414412.Pf

open OMA.S_mo_414412

noncomputable section

/-! ## FreeAb vs Finsupp -/

def toF {α : Type} (x : FreeAb α) : α →₀ ℤ :=
  Finsupp.ofSupportFinite x.1 (by
    obtain ⟨s, hs⟩ := x.2
    exact Set.Finite.subset (List.finite_toSet s) fun a ha => hs a ha)

def ofF {α : Type} (f : α →₀ ℤ) : FreeAb α :=
  ⟨f, ⟨f.support.toList, fun a h => by simpa [Finsupp.mem_support_iff] using h⟩⟩

@[simp] lemma toF_apply {α : Type} (x : FreeAb α) (a : α) : toF x a = x.1 a := rfl

@[simp] lemma ofF_val {α : Type} (f : α →₀ ℤ) (a : α) : (ofF f).1 a = f a := rfl

@[simp] lemma toF_ofF {α : Type} (f : α →₀ ℤ) : toF (ofF f) = f := by ext; rfl

@[simp] lemma ofF_toF {α : Type} (x : FreeAb α) : ofF (toF x) = x := by
  apply Subtype.ext; funext a; rfl

lemma toF_inj {α : Type} {x y : FreeAb α} (h : toF x = toF y) : x = y := by
  rw [← ofF_toF x, h, ofF_toF]

@[simp] lemma toF_add {α : Type} (x y : FreeAb α) : toF (FreeAb.add x y) = toF x + toF y := by
  ext; rfl

@[simp] lemma toF_zero {α : Type} : toF (FreeAb.zero : FreeAb α) = 0 := by ext; rfl

@[simp] lemma toF_neg {α : Type} (x : FreeAb α) : toF (FreeAb.neg x) = -toF x := by ext; rfl

@[simp] lemma toF_sub {α : Type} (x y : FreeAb α) : toF (FreeAb.sub x y) = toF x - toF y := by
  ext a; simp [FreeAb.sub, sub_eq_add_neg]

@[simp] lemma toF_single {α : Type} (a : α) : toF (FreeAb.single a) = Finsupp.single a 1 := by
  ext b
  simp only [toF_apply, FreeAb.single, Finsupp.single_apply]
  by_cases h : b = a
  · subst h; simp
  · rw [if_neg h]; exact (Finsupp.single_eq_of_ne h).symm

lemma ofF_add {α : Type} (f g : α →₀ ℤ) : ofF (f + g) = FreeAb.add (ofF f) (ofF g) :=
  toF_inj (by simp)

lemma ofF_zero {α : Type} : ofF (0 : α →₀ ℤ) = FreeAb.zero := toF_inj (by simp)

lemma ofF_single {α : Type} (a : α) : ofF (Finsupp.single a 1) = FreeAb.single a :=
  toF_inj (by simp)

/-- additive map of a LinMap -/
def LH {α β : Type} (f : LinMap α β) : (α →₀ ℤ) →+ (β →₀ ℤ) where
  toFun x := toF (f.toFun (ofF x))
  map_zero' := by rw [ofF_zero, f.map_zero, toF_zero]
  map_add' x y := by rw [ofF_add, f.map_add, toF_add]

lemma LH_apply {α β : Type} (f : LinMap α β) (x : FreeAb α) : LH f (toF x) = toF (f.toFun x) := by
  simp [LH]

lemma LH_apply' {α β : Type} (f : LinMap α β) (x : α →₀ ℤ) : LH f x = toF (f.toFun (ofF x)) :=
  rfl

def HL {α β : Type} (g : (α →₀ ℤ) →+ (β →₀ ℤ)) : LinMap α β where
  toFun x := ofF (g (toF x))
  map_zero := by rw [toF_zero, map_zero, ofF_zero]
  map_add x y := by rw [toF_add, map_add, ofF_add]

@[simp] lemma toF_HL {α β : Type} (g : (α →₀ ℤ) →+ (β →₀ ℤ)) (x : FreeAb α) :
    toF ((HL g).toFun x) = g (toF x) := by simp [HL]

lemma LH_HL {α β : Type} (g : (α →₀ ℤ) →+ (β →₀ ℤ)) : LH (HL g) = g := by
  ext a; simp [LH, HL]

def IH {α : Type} (f : IntLinMap α) : (α →₀ ℤ) →+ ℤ where
  toFun x := f.toFun (ofF x)
  map_zero' := by rw [ofF_zero, f.map_zero]
  map_add' x y := by rw [ofF_add, f.map_add]

/-! ## support predicate -/

def Sup {α : Type} (S : α → Prop) (x : α →₀ ℤ) : Prop := ∀ a, x a ≠ 0 → S a

lemma inSub_iff {α : Type} (S : α → Prop) (x : FreeAb α) : InSub S x ↔ Sup S (toF x) := Iff.rfl

lemma Sup_zero {α : Type} (S : α → Prop) : Sup S 0 := fun a h => absurd rfl h

lemma Sup_add {α : Type} {S : α → Prop} {x y : α →₀ ℤ} (hx : Sup S x) (hy : Sup S y) :
    Sup S (x + y) := by
  intro a h
  by_cases hxa : x a = 0
  · exact hy a (by intro h0; apply h; simp [hxa, h0])
  · exact hx a hxa

lemma Sup_neg {α : Type} {S : α → Prop} {x : α →₀ ℤ} (hx : Sup S x) : Sup S (-x) :=
  fun a h => hx a (by simpa using h)

lemma Sup_sub {α : Type} {S : α → Prop} {x y : α →₀ ℤ} (hx : Sup S x) (hy : Sup S y) :
    Sup S (x - y) := by rw [sub_eq_add_neg]; exact Sup_add hx (Sup_neg hy)

lemma Sup_smul {α : Type} {S : α → Prop} {x : α →₀ ℤ} (k : ℤ) (hx : Sup S x) : Sup S (k • x) :=
  fun a h => hx a (by intro h0; apply h; simp [h0])

lemma Sup_mono {α : Type} {S T : α → Prop} {x : α →₀ ℤ} (hx : Sup S x) (h : ∀ a, S a → T a) :
    Sup T x := fun a ha => h a (hx a ha)

def LC {α β : Type} (v : α → (β →₀ ℤ)) : (α →₀ ℤ) →+ (β →₀ ℤ) :=
  (Finsupp.linearCombination ℤ v).toAddMonoidHom

@[simp] lemma LC_single {α β : Type} (v : α → (β →₀ ℤ)) (a : α) (k : ℤ) :
    LC v (Finsupp.single a k) = k • v a := by
  simp [LC, Finsupp.linearCombination_single]

lemma Sup_LC {α β : Type} {S : β → Prop} (v : α → (β →₀ ℤ)) (x : α →₀ ℤ)
    (h : ∀ a, x a ≠ 0 → Sup S (v a)) : Sup S (LC v x) := by
  intro d hd
  simp only [LC, LinearMap.toAddMonoidHom_coe, Finsupp.linearCombination_apply, Finsupp.sum,
    Finsupp.finsetSum_apply] at hd
  obtain ⟨a, ha, hne⟩ := Finset.exists_ne_zero_of_sum_ne_zero hd
  have hxa : x a ≠ 0 := Finsupp.mem_support_iff.1 ha
  exact h a hxa d (by intro h0; apply hne; simp [h0])

/-- two additive maps agreeing on basis vectors agree -/
lemma hom_ext_basis {α M : Type} [AddCommGroup M] (f g : (α →₀ ℤ) →+ M)
    (h : ∀ a, f (Finsupp.single a 1) = g (Finsupp.single a 1)) : f = g := by
  apply Finsupp.addHom_ext
  intro a k
  have e : Finsupp.single a k = k • Finsupp.single a 1 := by simp
  rw [e, map_zsmul, map_zsmul, h]

lemma LC_basis {α β : Type} (g : (α →₀ ℤ) →+ (β →₀ ℤ)) : LC (fun a => g (Finsupp.single a 1)) = g :=
  hom_ext_basis _ _ fun a => by simp

/-! ## chain complexes in Finsupp form -/

def dF {B : Nat → Type} (C : AugChainComplex B) (n : Nat) : (B (n + 1) →₀ ℤ) →+ (B n →₀ ℤ) :=
  LH (C.d n)

def aF {B : Nat → Type} (C : AugChainComplex B) : (B 0 →₀ ℤ) →+ ℤ := IH C.aug

lemma dF_toF {B : Nat → Type} (C : AugChainComplex B) (n : Nat) (x : FreeAb (B (n + 1))) :
    dF C n (toF x) = toF ((C.d n).toFun x) := LH_apply _ _

lemma aF_toF {B : Nat → Type} (C : AugChainComplex B) (x : FreeAb (B 0)) :
    aF C (toF x) = C.aug.toFun x := by simp [aF, IH]

lemma dF_dF {B : Nat → Type} (C : AugChainComplex B) (n : Nat) (x : B (n + 2) →₀ ℤ) :
    dF C n (dF C (n + 1) x) = 0 := by
  rw [← toF_ofF x, dF_toF, dF_toF, C.d_comp_d, toF_zero]

lemma aF_single {B : Nat → Type} (C : AugChainComplex B) (b : B 0) :
    aF C (Finsupp.single b 1) = 1 := by
  rw [← toF_single, aF_toF, C.aug_single]

lemma aF_dF {B : Nat → Type} (C : AugChainComplex B) (x : B 1 →₀ ℤ) : aF C (dF C 0 x) = 0 := by
  rw [← toF_ofF x, dF_toF, aF_toF, C.aug_comp_d]

lemma acyc_F {B : Nat → Type} {D : AugChainComplex B} {M : (k : Nat) → B k → Prop}
    (h : IsAcyclicPred D M) :
    (∃ y, Sup (M 0) y ∧ aF D y = 1) ∧
    (∀ z, Sup (M 0) z → aF D z = 0 → ∃ y, Sup (M 1) y ∧ dF D 0 y = z) ∧
    (∀ n z, Sup (M (n + 1)) z → dF D n z = 0 → ∃ y, Sup (M (n + 2)) y ∧ dF D (n + 1) y = z) := by
  obtain ⟨h1, h2, h3⟩ := h
  refine ⟨?_, ?_, ?_⟩
  · obtain ⟨y, hy, ha⟩ := h1
    exact ⟨toF y, hy, by rw [aF_toF, ha]⟩
  · intro z hz ha
    obtain ⟨y, hy, hd⟩ := h2 (ofF z) (by rw [inSub_iff, toF_ofF]; exact hz)
      (by rw [← aF_toF, toF_ofF]; exact ha)
    exact ⟨toF y, hy, by rw [dF_toF, hd, toF_ofF]⟩
  · intro n z hz hd0
    obtain ⟨y, hy, hd⟩ := h3 n (ofF z) (by rw [inSub_iff, toF_ofF]; exact hz)
      (by apply toF_inj; rw [← dF_toF, toF_ofF, hd0, toF_zero])
    exact ⟨toF y, hy, by rw [dF_toF, hd, toF_ofF]⟩

/-! ## Acyclic carrier theorem -/

section ACT
variable {B₁ B₂ : Nat → Type} (C : AugChainComplex B₁) (D : AugChainComplex B₂)
  (K : AcyclicCarrier C D)

lemma K_mono (n : Nat) (b : B₁ (n + 1)) (b' : B₁ n)
    (h : dF C n (Finsupp.single b 1) b' ≠ 0) (k : Nat) (d : B₂ k) (hc : K.carrier n b' k d) :
    K.carrier (n + 1) b k d := by
  refine K.monotone n b b' ?_ k d hc
  rw [← toF_single, dF_toF] at h
  exact h

def phiB : (n : Nat) → B₁ n → (B₂ n →₀ ℤ)
  | 0, b => Classical.epsilon (fun y => Sup (K.carrier 0 b 0) y ∧ aF D y = 1)
  | n + 1, b => Classical.epsilon (fun y => Sup (K.carrier (n + 1) b (n + 1)) y ∧
      dF D n y = LC (phiB n) (dF C n (Finsupp.single b 1)))

lemma phi0_spec (b : B₁ 0) :
    Sup (K.carrier 0 b 0) (phiB C D K 0 b) ∧ aF D (phiB C D K 0 b) = 1 := by
  have := (acyc_F (K.acyclic 0 b)).1
  exact Classical.epsilon_spec this

lemma aug_LC_phi0 : (aF D).comp (LC (phiB C D K 0)) = aF C :=
  hom_ext_basis _ _ fun b => by simp [(phi0_spec C D K b).2, aF_single]

lemma phis_spec : ∀ (n : Nat) (b : B₁ (n + 1)),
    Sup (K.carrier (n + 1) b (n + 1)) (phiB C D K (n + 1) b) ∧
      dF D n (phiB C D K (n + 1) b) = LC (phiB C D K n) (dF C n (Finsupp.single b 1)) := by
  intro n
  induction n with
  | zero =>
    intro b
    apply Classical.epsilon_spec (p := fun y => Sup (K.carrier (0 + 1) b (0 + 1)) y ∧
      dF D 0 y = LC (phiB C D K 0) (dF C 0 (Finsupp.single b 1)))
    apply (acyc_F (K.acyclic 1 b)).2.1
    · apply Sup_LC
      intro b' hb'
      exact Sup_mono (phi0_spec C D K b').1 fun d hd => K_mono C D K 0 b b' hb' 0 d hd
    · have := congrArg (fun f => f (dF C 0 (Finsupp.single b 1))) (aug_LC_phi0 C D K)
      simp only [AddMonoidHom.coe_comp, Function.comp_apply] at this
      rw [this, aF_dF]
  | succ m ih =>
    intro b
    have hcomm : (dF D m).comp (LC (phiB C D K (m + 1))) = (LC (phiB C D K m)).comp (dF C m) :=
      hom_ext_basis _ _ fun b' => by simp [(ih b').2]
    apply Classical.epsilon_spec (p := fun y => Sup (K.carrier (m + 1 + 1) b (m + 1 + 1)) y ∧
      dF D (m + 1) y = LC (phiB C D K (m + 1)) (dF C (m + 1) (Finsupp.single b 1)))
    apply (acyc_F (K.acyclic (m + 2) b)).2.2 m
    · apply Sup_LC
      intro b' hb'
      exact Sup_mono (ih b').1 fun d hd => K_mono C D K (m + 1) b b' hb' (m + 1) d hd
    · have := congrArg (fun f => f (dF C (m + 1) (Finsupp.single b 1))) hcomm
      simp only [AddMonoidHom.coe_comp, Function.comp_apply] at this
      rw [this, dF_dF, map_zero]

lemma phi_sup (n : Nat) (b : B₁ n) : Sup (K.carrier n b n) (phiB C D K n b) := by
  cases n with
  | zero => exact (phi0_spec C D K b).1
  | succ m => exact (phis_spec C D K m b).1

lemma phi_comm (n : Nat) :
    (dF D n).comp (LC (phiB C D K (n + 1))) = (LC (phiB C D K n)).comp (dF C n) :=
  hom_ext_basis _ _ fun b' => by simp [(phis_spec C D K n b').2]

def phiCM : ChainMap C D where
  f n := HL (LC (phiB C D K n))
  comm n x := by
    apply toF_inj
    rw [← dF_toF, toF_HL, toF_HL, ← dF_toF]
    have := congrArg (fun f => f (toF x)) (phi_comm C D K n)
    simpa using this

lemma phiCM_aug : (phiCM C D K).PreservesAug := by
  intro x
  rw [← aF_toF, ← aF_toF]
  change aF D (toF ((HL (LC (phiB C D K 0))).toFun x)) = _
  rw [toF_HL]
  have := congrArg (fun f => f (toF x)) (aug_LC_phi0 C D K)
  simpa using this

lemma phiCM_carried : (phiCM C D K).CarriedBy K := by
  intro n b
  rw [inSub_iff]
  change Sup _ (toF ((HL (LC (phiB C D K n))).toFun (FreeAb.single b)))
  rw [toF_HL, toF_single, LC_single, one_smul]
  exact phi_sup C D K n b

section HT
variable (φ ψ : ChainMap C D)

def Phi (n : Nat) : (B₁ n →₀ ℤ) →+ (B₂ n →₀ ℤ) := LH (φ.f n)

lemma Phi_toF (n : Nat) (x : FreeAb (B₁ n)) : Phi C D φ n (toF x) = toF ((φ.f n).toFun x) :=
  LH_apply _ _

lemma Phi_comm (n : Nat) : (dF D n).comp (Phi C D φ (n + 1)) = (Phi C D φ n).comp (dF C n) := by
  refine AddMonoidHom.ext fun x => ?_
  simp only [AddMonoidHom.coe_comp, Function.comp_apply]
  rw [← toF_ofF x, Phi_toF, dF_toF, dF_toF, Phi_toF, φ.comm]

lemma Phi_comm' (n : Nat) (x : B₁ (n + 1) →₀ ℤ) :
    dF D n (Phi C D φ (n + 1) x) = Phi C D φ n (dF C n x) :=
  congrArg (fun f => f x) (Phi_comm C D φ n)

lemma Phi_aug (hφ : φ.PreservesAug) (x : B₁ 0 →₀ ℤ) : aF D (Phi C D φ 0 x) = aF C x := by
  rw [← toF_ofF x, Phi_toF, aF_toF, aF_toF, hφ]

lemma Phi_sup (hφ : φ.CarriedBy K) (n : Nat) (b : B₁ n) :
    Sup (K.carrier n b n) (Phi C D φ n (Finsupp.single b 1)) := by
  rw [← toF_single, Phi_toF]; exact hφ n b

def hB : (n : Nat) → B₁ n → (B₂ (n + 1) →₀ ℤ)
  | 0, b => Classical.epsilon (fun y => Sup (K.carrier 0 b 1) y ∧
      dF D 0 y = Phi C D ψ 0 (Finsupp.single b 1) - Phi C D φ 0 (Finsupp.single b 1))
  | n + 1, b => Classical.epsilon (fun y => Sup (K.carrier (n + 1) b (n + 2)) y ∧
      dF D (n + 1) y = Phi C D ψ (n + 1) (Finsupp.single b 1) -
        Phi C D φ (n + 1) (Finsupp.single b 1) - LC (hB n) (dF C n (Finsupp.single b 1)))

variable {φ ψ}
variable (hφa : φ.PreservesAug) (hψa : ψ.PreservesAug) (hφc : φ.CarriedBy K)
  (hψc : ψ.CarriedBy K)
include hφa hψa hφc hψc

lemma h0_spec (b : B₁ 0) :
    Sup (K.carrier 0 b 1) (hB C D K φ ψ 0 b) ∧
      dF D 0 (hB C D K φ ψ 0 b) = Phi C D ψ 0 (Finsupp.single b 1) -
        Phi C D φ 0 (Finsupp.single b 1) := by
  apply Classical.epsilon_spec (p := fun y => Sup (K.carrier 0 b 1) y ∧
      dF D 0 y = Phi C D ψ 0 (Finsupp.single b 1) - Phi C D φ 0 (Finsupp.single b 1))
  apply (acyc_F (K.acyclic 0 b)).2.1
  · exact Sup_sub (Phi_sup C D K ψ hψc 0 b) (Phi_sup C D K φ hφc 0 b)
  · rw [map_sub, Phi_aug C D ψ hψa, Phi_aug C D φ hφa, sub_self]

lemma h0_hom : (dF D 0).comp (LC (hB C D K φ ψ 0)) = Phi C D ψ 0 - Phi C D φ 0 :=
  hom_ext_basis _ _ fun b => by simp [(h0_spec C D K hφa hψa hφc hψc b).2]

lemma hs_spec : ∀ (n : Nat) (b : B₁ (n + 1)),
    Sup (K.carrier (n + 1) b (n + 2)) (hB C D K φ ψ (n + 1) b) ∧
      dF D (n + 1) (hB C D K φ ψ (n + 1) b) = Phi C D ψ (n + 1) (Finsupp.single b 1) -
        Phi C D φ (n + 1) (Finsupp.single b 1) -
          LC (hB C D K φ ψ n) (dF C n (Finsupp.single b 1)) := by
  intro n
  induction n with
  | zero =>
    intro b
    apply Classical.epsilon_spec (p := fun y => Sup (K.carrier (0 + 1) b (0 + 2)) y ∧
      dF D (0 + 1) y = Phi C D ψ (0 + 1) (Finsupp.single b 1) -
        Phi C D φ (0 + 1) (Finsupp.single b 1) -
          LC (hB C D K φ ψ 0) (dF C 0 (Finsupp.single b 1)))
    apply (acyc_F (K.acyclic 1 b)).2.2 0
    · refine Sup_sub (Sup_sub (Phi_sup C D K ψ hψc 1 b) (Phi_sup C D K φ hφc 1 b)) ?_
      apply Sup_LC
      intro b' hb'
      exact Sup_mono (h0_spec C D K hφa hψa hφc hψc b').1
        fun d hd => K_mono C D K 0 b b' hb' 1 d hd
    · have := congrArg (fun f => f (dF C 0 (Finsupp.single b 1))) (h0_hom C D K hφa hψa hφc hψc)
      simp only [AddMonoidHom.coe_comp, Function.comp_apply, AddMonoidHom.sub_apply] at this
      rw [map_sub, map_sub, this, Phi_comm', Phi_comm']
      abel
  | succ m ih =>
    intro b
    have hcomm : (dF D (m + 1)).comp (LC (hB C D K φ ψ (m + 1))) =
        Phi C D ψ (m + 1) - Phi C D φ (m + 1) - (LC (hB C D K φ ψ m)).comp (dF C m) :=
      hom_ext_basis _ _ fun b' => by simp [(ih b').2]
    apply Classical.epsilon_spec (p := fun y => Sup (K.carrier (m + 1 + 1) b (m + 1 + 2)) y ∧
      dF D (m + 1 + 1) y = Phi C D ψ (m + 1 + 1) (Finsupp.single b 1) -
        Phi C D φ (m + 1 + 1) (Finsupp.single b 1) -
          LC (hB C D K φ ψ (m + 1)) (dF C (m + 1) (Finsupp.single b 1)))
    apply (acyc_F (K.acyclic (m + 2) b)).2.2 (m + 1)
    · refine Sup_sub (Sup_sub (Phi_sup C D K ψ hψc (m + 2) b) (Phi_sup C D K φ hφc (m + 2) b)) ?_
      apply Sup_LC
      intro b' hb'
      exact Sup_mono (ih b').1 fun d hd => K_mono C D K (m + 1) b b' hb' (m + 2) d hd
    · have := congrArg (fun f => f (dF C (m + 1) (Finsupp.single b 1))) hcomm
      simp only [AddMonoidHom.coe_comp, Function.comp_apply, AddMonoidHom.sub_apply] at this
      rw [map_sub, map_sub, this, Phi_comm', Phi_comm', dF_dF, map_zero]
      abel

lemma hs_hom (n : Nat) : (dF D (n + 1)).comp (LC (hB C D K φ ψ (n + 1))) =
    Phi C D ψ (n + 1) - Phi C D φ (n + 1) - (LC (hB C D K φ ψ n)).comp (dF C n) :=
  hom_ext_basis _ _ fun b' => by simp [(hs_spec C D K hφa hψa hφc hψc n b').2]

def hCH : ChainHomotopy φ ψ where
  H n := HL (LC (hB C D K φ ψ n))
  homotopy_zero x := by
    apply toF_inj
    rw [← dF_toF, toF_HL, toF_sub, ← Phi_toF, ← Phi_toF]
    have := congrArg (fun f => f (toF x)) (h0_hom C D K hφa hψa hφc hψc)
    simpa using this
  homotopy_succ n x := by
    apply toF_inj
    rw [toF_add, ← dF_toF, toF_HL, toF_HL, ← dF_toF, toF_sub, ← Phi_toF, ← Phi_toF]
    have := congrArg (fun f => f (toF x)) (hs_hom C D K hφa hψa hφc hψc n)
    simp only [AddMonoidHom.coe_comp, Function.comp_apply, AddMonoidHom.sub_apply] at this
    rw [this]; abel

lemma hCH_carried : (hCH C D K hφa hψa hφc hψc).CarriedBy K := by
  intro n b
  rw [inSub_iff]
  change Sup _ (toF ((HL (LC (hB C D K φ ψ n))).toFun (FreeAb.single b)))
  rw [toF_HL, toF_single, LC_single, one_smul]
  cases n with
  | zero => exact (h0_spec C D K hφa hψa hφc hψc b).1
  | succ m => exact (hs_spec C D K hφa hψa hφc hψc m b).1

end HT

end ACT

lemma part2 : ∀ {B₁ B₂ : Nat → Type} (C : AugChainComplex B₁) (D : AugChainComplex B₂)
      (K : AcyclicCarrier C D),
      (∃ φ : ChainMap C D, φ.PreservesAug ∧ φ.CarriedBy K) ∧
      (∀ (φ ψ : ChainMap C D),
        φ.PreservesAug → ψ.PreservesAug → φ.CarriedBy K → ψ.CarriedBy K →
        ∃ ht : ChainHomotopy φ ψ, ht.CarriedBy K) := by
  intro B₁ B₂ C D K
  refine ⟨⟨phiCM C D K, phiCM_aug C D K, phiCM_carried C D K⟩, ?_⟩
  intro φ ψ hφa hψa hφc hψc
  exact ⟨hCH C D K hφa hψa hφc hψc, hCH_carried C D K hφa hψa hφc hψc⟩

/-! ## homology isomorphisms from homotopy equivalences -/

lemma lin_sub {α β : Type} (f : LinMap α β) (x y : FreeAb α) :
    f.toFun (FreeAb.sub x y) = FreeAb.sub (f.toFun x) (f.toFun y) := by
  apply toF_inj
  rw [toF_sub, ← LH_apply, ← LH_apply, ← LH_apply, toF_sub, map_sub]

lemma add_zero' {α : Type} (x : FreeAb α) : FreeAb.add x FreeAb.zero = x := by
  apply toF_inj; simp

def cmap {B₁ B₂ : Nat → Type} {C : AugChainComplex B₁} {D : AugChainComplex B₂}
    (f : ChainMap C D) (n : Nat) (z : Cycle C n) : Cycle D n :=
  ⟨(f.f n).toFun z.1, by
    cases n with
    | zero => trivial
    | succ m =>
      change (D.d m).toFun ((f.f (m + 1)).toFun z.1) = FreeAb.zero
      rw [f.comm, z.2, (f.f m).map_zero]⟩

lemma cmap_homologous {B₁ B₂ : Nat → Type} {C : AugChainComplex B₁} {D : AugChainComplex B₂}
    (f : ChainMap C D) (n : Nat) (z₁ z₂ : Cycle C n) (h : Homologous C n z₁ z₂) :
    Homologous D n (cmap f n z₁) (cmap f n z₂) := by
  obtain ⟨w, hw⟩ := h
  refine ⟨(f.f (n + 1)).toFun w, ?_⟩
  rw [f.comm, hw, lin_sub]
  rfl

lemma homot_homologous {B : Nat → Type} {C : AugChainComplex B} {B' : Nat → Type}
    {D : AugChainComplex B'} (f : ChainMap C D) (g : ChainMap D C)
    (ht : ChainHomotopy (ChainMap.id C) (ChainMap.comp g f)) (n : Nat) (z : Cycle C n) :
    Homologous C n (cmap g n (cmap f n z)) z := by
  cases n with
  | zero =>
    exact ⟨(ht.H 0).toFun z.1, ht.homotopy_zero z.1⟩
  | succ m =>
    refine ⟨(ht.H (m + 1)).toFun z.1, ?_⟩
    have h := ht.homotopy_succ m z.1
    have hz : (C.d m).toFun z.1 = FreeAb.zero := z.2
    rw [hz, (ht.H m).map_zero, add_zero'] at h
    exact h

lemma homEquiv_iso {B₁ B₂ : Nat → Type} {C : AugChainComplex B₁} {D : AugChainComplex B₂}
    (f : ChainMap C D) (g : ChainMap D C)
    (h1 : ChainHomotopy (ChainMap.id C) (ChainMap.comp g f))
    (h2 : ChainHomotopy (ChainMap.id D) (ChainMap.comp f g)) (n : Nat) :
    InducedHomologyIso f n := by
  refine ⟨Quot.lift (fun z => Quot.mk _ (cmap f n z))
      (fun a b h => Quot.sound (cmap_homologous f n a b h)),
    Quot.lift (fun z => Quot.mk _ (cmap g n z))
      (fun a b h => Quot.sound (cmap_homologous g n a b h)), fun z => rfl, ?_, ?_, ?_⟩
  · intro z₁ z₂
    change Quot.mk _ (cmap f n (Cycle.add z₁ z₂)) = _
    congr 1
    apply Subtype.ext
    exact (f.f n).map_add _ _
  · intro h
    induction h using Quot.ind with
    | mk z => exact Quot.sound (homot_homologous f g h1 n z)
  · intro h
    induction h using Quot.ind with
    | mk z => exact Quot.sound (homot_homologous g f h2 n z)

/-! ## part 3 -/

lemma iso_of_mk {P : Polycomplex} {n : Nat} {x y : P.Cell n}
    (h : Quot.mk (@Polycomplex.Iso P n) x = Quot.mk _ y) : P.Iso x y := by
  have := Quot.eqvGen_exact h
  clear h
  induction this with
  | rel a b hab => exact hab
  | refl a => exact P.iso_refl a
  | symm a b _ ih => exact P.iso_symm ih
  | trans a b c _ _ ih1 ih2 => exact P.iso_trans ih1 ih2

lemma cfl_trans {P : Polycomplex} {a b c : Σ n : Nat, CellClass P n}
    (h1 : ClassFaceLe P a b) (h2 : ClassFaceLe P b c) : ClassFaceLe P a c := by
  obtain ⟨x, y, hx, hy, hxy⟩ := h1
  obtain ⟨y', z, hy', hz, hyz⟩ := h2
  have hi : P.Iso y y' := iso_of_mk (hy.trans hy'.symm)
  exact ⟨x, z, hx, hz, P.face_trans (P.face_iso (P.iso_refl x) hi hxy) hyz⟩

lemma cfl_refl {P : Polycomplex} (a : Σ n : Nat, CellClass P n) : ClassFaceLe P a a := by
  obtain ⟨n, c⟩ := a
  induction c using Quot.ind with
  | mk x => exact ⟨x, x, rfl, rfl, P.face_refl _⟩

lemma lin_expand {α β : Type} (f : LinMap α β) (x : FreeAb α) :
    toF (f.toFun x) = LC (fun a => toF (f.toFun (FreeAb.single a))) (toF x) := by
  rw [← LH_apply]
  have := LC_basis (LH f)
  conv_lhs => rw [← this]
  have e : (fun a => LH f (Finsupp.single a 1)) = fun a => toF (f.toFun (FreeAb.single a)) := by
    funext a
    rw [← toF_single, LH_apply]
  rw [e]

lemma sup_single {α : Type} {S : α → Prop} (a : α) (h : S a) : Sup S (toF (FreeAb.single a)) := by
  intro b hb
  rw [toF_single] at hb
  by_cases hab : b = a
  · rw [hab]; exact h
  · exact absurd (Finsupp.single_eq_of_ne hab) hb

lemma part3 : ∀ (P P' : Polycomplex) (CP : PolyChainComplex P) (CP' : PolyChainComplex P')
      (S : Subdivision P P' CP CP'),
      ∃ φ : ChainMap CP'.chain CP.chain,
        φ.PreservesAug ∧
        Nonempty (ChainHomotopy (ChainMap.id CP.chain) (ChainMap.comp φ S.sd)) ∧
        Nonempty (ChainHomotopy (ChainMap.id CP'.chain) (ChainMap.comp S.sd φ)) ∧
        ∀ n : Nat, InducedHomologyIso S.sd n := by
  intro P P' CP CP' S
  let K1 : AcyclicCarrier CP'.chain CP.chain :=
    { carrier := fun n c' k b => ClassFaceLe P ⟨k, b⟩ (S.carr n c')
      acyclic := fun n c' => S.closedCellAcyclic (S.carr n c').1 (S.carr n c').2
      monotone := fun n c' c'' h k b hb =>
        cfl_trans hb (S.carr_monotone n c' c'' (CP'.d_face n c' c'' h)) }
  let K2 : AcyclicCarrier CP.chain CP.chain :=
    { carrier := fun n c k b => ClassFaceLe P ⟨k, b⟩ ⟨n, c⟩
      acyclic := fun n c => S.closedCellAcyclic n c
      monotone := fun n c c'' h k b hb => cfl_trans hb (CP.d_face n c c'' h) }
  let K3 : AcyclicCarrier CP'.chain CP'.chain :=
    { carrier := fun n c' k b' => ClassFaceLe P (S.carr k b') (S.carr n c')
      acyclic := fun n c' => S.subdivCellAcyclic (S.carr n c').1 (S.carr n c').2
      monotone := fun n c' c'' h k b hb =>
        cfl_trans hb (S.carr_monotone n c' c'' (CP'.d_face n c' c'' h)) }
  obtain ⟨φ, hφa, hφc⟩ := (part2 CP'.chain CP.chain K1).1
  have hsd_aug : S.sd.PreservesAug := S.sd_aug
  have hid_aug : ∀ {B : Nat → Type} (C : AugChainComplex B), (ChainMap.id C).PreservesAug :=
    fun C x => rfl
  have h1 : Nonempty (ChainHomotopy (ChainMap.id CP.chain) (ChainMap.comp φ S.sd)) := by
    obtain ⟨ht, -⟩ := (part2 CP.chain CP.chain K2).2 (ChainMap.id CP.chain)
      (ChainMap.comp φ S.sd) (hid_aug _) (fun x => by
        change CP.chain.aug.toFun ((φ.f 0).toFun ((S.sd.f 0).toFun x)) = _
        rw [hφa, hsd_aug])
      (fun n c => sup_single c (cfl_refl _))
      (fun n c => by
        change Sup _ (toF ((φ.f n).toFun ((S.sd.f n).toFun (FreeAb.single c))))
        rw [lin_expand]
        apply Sup_LC
        intro b' hb'
        exact Sup_mono (hφc n b') fun d hd => cfl_trans hd (S.sd_carried n c b' hb'))
    exact ⟨ht⟩
  have h2 : Nonempty (ChainHomotopy (ChainMap.id CP'.chain) (ChainMap.comp S.sd φ)) := by
    obtain ⟨ht, -⟩ := (part2 CP'.chain CP'.chain K3).2 (ChainMap.id CP'.chain)
      (ChainMap.comp S.sd φ) (hid_aug _) (fun x => by
        change CP'.chain.aug.toFun ((S.sd.f 0).toFun ((φ.f 0).toFun x)) = _
        rw [hsd_aug, hφa])
      (fun n c => sup_single c (cfl_refl _))
      (fun n c => by
        change Sup _ (toF ((S.sd.f n).toFun ((φ.f n).toFun (FreeAb.single c))))
        rw [lin_expand]
        apply Sup_LC
        intro b' hb'
        exact Sup_mono (S.sd_carried n b') fun d hd => cfl_trans hd (hφc n c b' hb'))
    exact ⟨ht⟩
  obtain ⟨H1⟩ := h1
  obtain ⟨H2⟩ := h2
  exact ⟨φ, hφa, ⟨H1⟩, ⟨H2⟩, fun n => homEquiv_iso S.sd φ H1 H2 n⟩

/-! ## part 1 -/

section P1
variable (P : Polycomplex)

def cls {n : Nat} (x : P.Cell n) : CellClass P n := Quot.mk _ x

def rep {n : Nat} (c : CellClass P n) : P.Cell n := Quot.out c

lemma cls_rep {n : Nat} (c : CellClass P n) : cls P (rep P c) = c := Quot.out_eq c

lemma iso_rep {n : Nat} (x : P.Cell n) : P.Iso x (rep P (cls P x)) :=
  P.iso_symm (iso_of_mk (cls_rep P (cls P x)))

def sgn {n : Nat} (x : P.Cell n) : Bool := P.isoSign x (rep P (cls P x)) (iso_rep P x)

lemma isoSign_congr {n : Nat} {x r r' : P.Cell n} (e : r = r') (h : P.Iso x r) (h' : P.Iso x r') :
    P.isoSign x r h = P.isoSign x r' h' := by subst e; rfl

lemma isoSign_self {n : Nat} (x : P.Cell n) (h : P.Iso x x) : P.isoSign x x h = false :=
  P.isoSign_refl x

lemma sgn_eq {n : Nat} {x y : P.Cell n} (h : P.Iso x y) :
    sgn P x = xor (P.isoSign x y h) (sgn P y) := by
  have e : cls P x = cls P y := Quot.sound h
  unfold sgn
  rw [isoSign_congr P (congrArg (rep P) e) _ (P.iso_trans h (iso_rep P y)), P.isoSign_trans]

lemma sgn_rep {n : Nat} (c : CellClass P n) : sgn P (rep P c) = false := by
  unfold sgn
  rw [isoSign_congr P (congrArg (rep P) (cls_rep P c)) _ (P.iso_refl _), isoSign_self]

def eps {n : Nat} (p : OrientedCell P n) : ℤ := if xor p.2 (sgn P p.1) then -1 else 1

lemma eps_neg {n : Nat} (x : P.Cell n) (b : Bool) : eps P (x, !b) = -eps P (x, b) := by
  unfold eps; cases b <;> cases sgn P x <;> simp

lemma eps_iso {n : Nat} {x y : P.Cell n} (h : P.Iso x y) (b : Bool) :
    eps P (y, xor b (P.isoSign x y h)) = eps P (x, b) := by
  unfold eps
  simp only
  rw [sgn_eq P h]
  cases b <;> cases P.isoSign x y h <;> cases sgn P y <;> simp

lemma eps_sq {n : Nat} (p : OrientedCell P n) : eps P p * eps P p = 1 := by
  unfold eps; split_ifs <;> simp

def Qv {n : Nat} (p : OrientedCell P n) : CellClass P n →₀ ℤ :=
  Finsupp.single (cls P p.1) (eps P p)

def QF (n : Nat) : (OrientedCell P n →₀ ℤ) →+ (CellClass P n →₀ ℤ) := LC (Qv P)

lemma QF_single {n : Nat} (p : OrientedCell P n) : QF P n (Finsupp.single p 1) = Qv P p := by
  simp [QF]

lemma QF_respects {n : Nat} {x y : FreeAb (OrientedCell P n)} (h : PolyRel P n x y) :
    QF P n (toF x) = QF P n (toF y) := by
  induction h with
  | refl => rfl
  | symm _ ih => exact ih.symm
  | trans _ _ ih1 ih2 => exact ih1.trans ih2
  | add_congr _ _ ih1 ih2 => rw [toF_add, toF_add, map_add, map_add, ih1, ih2]
  | neg_orient p =>
    rw [toF_single, toF_neg, toF_single, map_neg, QF_single, QF_single]
    unfold Qv negOrient
    rw [eps_neg, Finsupp.single_neg]
  | iso_ident x y h b =>
    rw [toF_single, toF_single, QF_single, QF_single]
    unfold Qv
    simp only
    rw [eps_iso P h b]
    have e : cls P x = cls P y := Quot.sound h
    rw [e]

def q2c (n : Nat) : PolyQuot P n → FreeAb (CellClass P n) :=
  Quot.lift (fun z => ofF (QF P n (toF z))) (fun a b h => by
    rw [QF_respects P h])

def Rv {n : Nat} (c : CellClass P n) : OrientedCell P n →₀ ℤ := Finsupp.single (rep P c, false) 1

def c2q (n : Nat) (x : FreeAb (CellClass P n)) : PolyQuot P n :=
  Quot.mk _ (ofF (LC (Rv P) (toF x)))

lemma QF_Rv (n : Nat) : (QF P n).comp (LC (Rv P)) = AddMonoidHom.id _ :=
  hom_ext_basis _ _ fun c => by
    simp only [AddMonoidHom.coe_comp, Function.comp_apply, LC_single, one_smul, Rv, QF_single,
      AddMonoidHom.id_apply]
    unfold Qv eps
    simp [sgn_rep, cls_rep]

lemma polyrel_neg {n : Nat} {x y : FreeAb (OrientedCell P n)} (h : PolyRel P n x y) :
    PolyRel P n (FreeAb.neg x) (FreeAb.neg y) := by
  have h1 : PolyRel P n (FreeAb.add x (FreeAb.neg y)) (FreeAb.add y (FreeAb.neg y)) :=
    PolyRel.add_congr h (PolyRel.refl _)
  have h2 : PolyRel P n (FreeAb.add (FreeAb.neg x) (FreeAb.add y (FreeAb.neg y)))
      (FreeAb.add (FreeAb.neg x) (FreeAb.add x (FreeAb.neg y))) :=
    PolyRel.add_congr (PolyRel.refl _) (PolyRel.symm h1)
  have e1 : FreeAb.add (FreeAb.neg x) (FreeAb.add y (FreeAb.neg y)) = FreeAb.neg x :=
    toF_inj (by simp)
  have e2 : FreeAb.add (FreeAb.neg x) (FreeAb.add x (FreeAb.neg y)) = FreeAb.neg y :=
    toF_inj (by simp)
  rw [e1, e2] at h2
  exact h2

lemma polyrel_nsmul {n : Nat} {x y : FreeAb (OrientedCell P n)} (h : PolyRel P n x y) (m : Nat) :
    PolyRel P n (ofF ((m : ℤ) • toF x)) (ofF ((m : ℤ) • toF y)) := by
  induction m with
  | zero => simp only [Nat.cast_zero, zero_smul]; exact PolyRel.refl _
  | succ k ih =>
    have e : ∀ z : FreeAb (OrientedCell P n),
        ofF (((k + 1 : Nat) : ℤ) • toF z) = FreeAb.add (ofF ((k : ℤ) • toF z)) z := by
      intro z; apply toF_inj; simp [add_smul]
    rw [e, e]
    exact PolyRel.add_congr ih h

lemma polyrel_zsmul {n : Nat} {x y : FreeAb (OrientedCell P n)} (h : PolyRel P n x y) (k : ℤ) :
    PolyRel P n (ofF (k • toF x)) (ofF (k • toF y)) := by
  rcases Int.eq_nat_or_neg k with ⟨m, rfl | rfl⟩
  · exact polyrel_nsmul P h m
  · have := polyrel_neg P (polyrel_nsmul P h m)
    have e : ∀ z : FreeAb (OrientedCell P n),
        FreeAb.neg (ofF ((m : ℤ) • toF z)) = ofF ((-(m : ℤ)) • toF z) := by
      intro z; apply toF_inj; simp [neg_smul]
    rwa [e, e] at this

lemma polyrel_canon {n : Nat} (f : OrientedCell P n →₀ ℤ) :
    PolyRel P n (ofF f) (ofF (LC (Rv P) (QF P n f))) := by
  induction f using Finsupp.induction_linear with
  | zero => simp only [map_zero]; exact PolyRel.refl _
  | add f g hf hg =>
    rw [map_add, map_add, ofF_add, ofF_add]
    exact PolyRel.add_congr hf hg
  | single p k =>
    have hb : PolyRel P n (FreeAb.single p) (ofF (LC (Rv P) (QF P n (Finsupp.single p 1)))) := by
      obtain ⟨x, b⟩ := p
      rw [QF_single]
      unfold Qv Rv
      simp only [LC_single]
      have h1 := PolyRel.iso_ident x (rep P (cls P x)) (iso_rep P x) b
      have hs : P.isoSign x (rep P (cls P x)) (iso_rep P x) = sgn P x := rfl
      rw [hs] at h1
      refine PolyRel.trans h1 ?_
      unfold eps
      simp only
      cases hc : xor b (sgn P x)
      · simp only [Bool.false_eq_true, if_false, one_smul]
        rw [ofF_single]; exact PolyRel.refl _
      · simp only [if_true]
        have h2 := PolyRel.neg_orient (P := P) (n := n) (rep P (cls P x), false)
        unfold negOrient at h2
        simp only [Bool.not_false] at h2
        have e : ofF ((-1 : ℤ) • Finsupp.single (rep P (cls P x), false) (1 : ℤ)) =
            FreeAb.neg (FreeAb.single (rep P (cls P x), false)) := by
          apply toF_inj; simp
        rw [e]; exact h2
    have := polyrel_zsmul P hb k
    have e1 : ofF (k • toF (FreeAb.single p)) = ofF (Finsupp.single p k) := by
      congr 1; rw [toF_single]; simp
    have e2 : ofF (k • toF (ofF (LC (Rv P) (QF P n (Finsupp.single p 1))))) =
        ofF (LC (Rv P) (QF P n (Finsupp.single p k))) := by
      congr 1
      rw [toF_ofF]
      have : Finsupp.single p k = k • Finsupp.single p (1 : ℤ) := by simp
      rw [this, map_zsmul, map_zsmul]
    rwa [e1, e2] at this

lemma foldl_eq' {α : Type} (G : α → ℤ) (s : List α) (a : ℤ) :
    s.foldl (fun acc p => acc + G p) a = a + (s.map G).sum := by
  induction s generalizing a with
  | nil => simp
  | cons x t ih => simp [ih, add_assoc]

lemma foldl_eq {α : Type} (G : α → ℤ) (s : List α) :
    s.foldl (fun acc p => acc + G p) 0 = (s.map G).sum := by
  rw [foldl_eq']; simp

lemma list_sum_supp {α : Type} (z : α →₀ ℤ) (H : α → ℤ) (s : List α)
    (hs : ∀ p, z p ≠ 0 → p ∈ s) (hn : s.Nodup) :
    (s.map (fun p => z p * H p)).sum = z.sum (fun p k => k * H p) := by
  classical
  rw [← List.sum_toFinset _ hn, Finsupp.sum]
  symm
  apply Finset.sum_subset
  · intro p hp
    rw [List.mem_toFinset]
    exact hs p (Finsupp.mem_support_iff.1 hp)
  · intro p _ hp
    rw [Finsupp.notMem_support_iff.1 hp, zero_mul]

lemma list_sum_supp' {α : Type} (x : FreeAb α) (H : α → ℤ) (s : List α)
    (hs : ∀ p, x.1 p ≠ 0 → p ∈ s) (hn : s.Nodup) :
    (s.map (fun p => x.1 p * H p)).sum = (toF x).sum (fun p k => k * H p) :=
  list_sum_supp (toF x) H s hs hn

lemma QF_apply {n : Nat} (z : OrientedCell P n →₀ ℤ) (c : CellClass P n) :
    QF P n z c = z.sum (fun p k => k * Qv P p c) := by
  simp only [QF, LC, LinearMap.toAddMonoidHom_coe, Finsupp.linearCombination_apply, Finsupp.sum,
    Finsupp.finsetSum_apply, Finsupp.smul_apply, smul_eq_mul]

lemma Qv_iso {n : Nat} (c : CellClass P n) (u v : P.Cell n) (huv : P.Iso u v) (b : Bool) :
    Qv P (v, xor b (P.isoSign u v huv)) c = Qv P (u, b) c := by
  unfold Qv
  simp only
  rw [eps_iso P huv b]
  have e : cls P u = cls P v := Quot.sound huv
  rw [e]

lemma Qv_odd {n : Nat} (c : CellClass P n) (u : P.Cell n) (b : Bool) :
    Qv P (u, !b) c = -Qv P (u, b) c := by
  unfold Qv
  simp only
  rw [eps_neg, Finsupp.single_neg, Finsupp.neg_apply]

lemma bdry_rep (n : Nat) (x : P.Cell (n + 1)) :
    QF P n (toF (P.bdry n x)) =
      eps P (x, false) • QF P n (toF (P.bdry n (rep P (cls P x)))) := by
  classical
  ext c
  have h := P.bdry_iso n x (rep P (cls P x)) (iso_rep P x) (fun p => Qv P p c)
    (Qv_iso P c) (Qv_odd P c)
    ((toF (P.bdry n x)).support ∪ (toF (P.bdry n (rep P (cls P x)))).support).toList
    (fun p hp => by
      rw [Finset.mem_toList, Finset.mem_union]
      exact Or.inl (Finsupp.mem_support_iff.2 hp))
    (fun p hp => by
      rw [Finset.mem_toList, Finset.mem_union]
      exact Or.inr (Finsupp.mem_support_iff.2 hp))
    (Finset.nodup_toList _)
  simp only [foldl_eq] at h
  rw [list_sum_supp' (P.bdry n x) (fun p => Qv P p c) _
    (fun p hp => by
      rw [Finset.mem_toList, Finset.mem_union]
      exact Or.inl (Finsupp.mem_support_iff.2 hp)) (Finset.nodup_toList _)] at h
  rw [list_sum_supp' (P.bdry n (rep P (cls P x))) (fun p => Qv P p c) _
    (fun p hp => by
      rw [Finset.mem_toList, Finset.mem_union]
      exact Or.inr (Finsupp.mem_support_iff.2 hp)) (Finset.nodup_toList _)] at h
  rw [Finsupp.smul_apply, smul_eq_mul, QF_apply, QF_apply, h]
  have hs : P.isoSign x (rep P (cls P x)) (iso_rep P x) = sgn P x := rfl
  rw [hs]
  unfold eps
  simp only [Bool.false_xor]
  split_ifs <;> ring

def dmap (n : Nat) : (CellClass P (n + 1) →₀ ℤ) →+ (CellClass P n →₀ ℤ) :=
  LC (fun c => QF P n (toF (P.bdry n (rep P c))))

lemma dmap_QF (n : Nat) : (dmap P n).comp (QF P (n + 1)) =
    LC (fun p => (if p.2 then (-1 : ℤ) else 1) • QF P n (toF (P.bdry n p.1))) := by
  apply hom_ext_basis
  intro p
  simp only [AddMonoidHom.coe_comp, Function.comp_apply, QF_single, LC_single, one_smul]
  unfold Qv dmap
  rw [LC_single, bdry_rep P n p.1, smul_smul]
  congr 1
  unfold eps
  cases p.2 <;> cases sgn P p.1 <;> simp

lemma dmap_dmap (n : Nat) : (dmap P n).comp (dmap P (n + 1)) = 0 := by
  classical
  apply hom_ext_basis
  intro c
  simp only [AddMonoidHom.coe_comp, Function.comp_apply, AddMonoidHom.zero_apply]
  unfold dmap
  rw [LC_single, one_smul]
  have := congrArg (fun f => f (toF (P.bdry (n + 1) (rep P c)))) (dmap_QF P n)
  simp only [AddMonoidHom.coe_comp, Function.comp_apply] at this
  unfold dmap at this
  rw [this]
  ext c''
  set r := rep P c
  set z := toF (P.bdry (n + 1) r)
  set sx := z.support.toList
  set sy := (z.support.biUnion fun p => (toF (P.bdry n p.1)).support).toList
  have h := P.bdry_sq n r (fun q => Qv P q c'') (Qv_iso P c'') (Qv_odd P c'') sx sy
    (fun p hp => by rw [Finset.mem_toList]; exact Finsupp.mem_support_iff.2 hp)
    (Finset.nodup_toList _)
    (fun p hp q hq => by
      rw [Finset.mem_toList, Finset.mem_biUnion]
      exact ⟨p, Finset.mem_toList.1 hp, Finsupp.mem_support_iff.2 hq⟩)
    (Finset.nodup_toList _)
  simp only [foldl_eq] at h
  have hin : ∀ p ∈ sx, ((sy.map fun q => (P.bdry n p.1).1 q * Qv P q c'').sum) =
      QF P n (toF (P.bdry n p.1)) c'' := by
    intro p hp
    rw [QF_apply]
    exact list_sum_supp' (P.bdry n p.1) (fun q => Qv P q c'') sy
      (fun q hq => by
        rw [Finset.mem_toList, Finset.mem_biUnion]
        exact ⟨p, Finset.mem_toList.1 hp, Finsupp.mem_support_iff.2 hq⟩)
      (Finset.nodup_toList _)
  rw [List.map_congr_left (fun p hp => by rw [hin p hp])] at h
  have h2 := list_sum_supp z (fun p => (if p.2 then (-1 : ℤ) else 1) *
    QF P n (toF (P.bdry n p.1)) c'') sx
    (fun p hp => by rw [Finset.mem_toList]; exact Finsupp.mem_support_iff.2 hp)
    (Finset.nodup_toList _)
  simp only [← mul_assoc] at h2
  have e3 : (sx.map fun p => (P.bdry (n + 1) r).1 p * (if p.2 then (-1 : ℤ) else 1) *
      QF P n (toF (P.bdry n p.1)) c'') = sx.map fun p => z p * (if p.2 then (-1 : ℤ) else 1) *
      QF P n (toF (P.bdry n p.1)) c'' := rfl
  rw [e3, h2] at h
  rw [Finsupp.zero_apply, ← h]
  simp only [LC, LinearMap.toAddMonoidHom_coe, Finsupp.linearCombination_apply, Finsupp.sum,
    Finsupp.finsetSum_apply, Finsupp.smul_apply, smul_eq_mul]
  refine Finset.sum_congr rfl fun p _ => ?_
  ring

def augH {α : Type} : (α →₀ ℤ) →+ ℤ := Finsupp.liftAddHom (fun _ => AddMonoidHom.id ℤ)

lemma augH_single {α : Type} (a : α) (k : ℤ) : augH (Finsupp.single a k) = k := by
  simp [augH]

lemma sgn_zero (x : P.Cell 0) : sgn P x = false := P.isoSign_zero _ _ _

lemma aug_dmap : augH.comp (dmap P 0) = 0 := by
  apply hom_ext_basis
  intro c
  simp only [AddMonoidHom.coe_comp, Function.comp_apply, AddMonoidHom.zero_apply]
  unfold dmap
  rw [LC_single, one_smul]
  have h := P.bdry_aug (rep P c) (toF (P.bdry 0 (rep P c))).support.toList
    (fun p hp => by rw [Finset.mem_toList]; exact Finsupp.mem_support_iff.2 hp)
    (Finset.nodup_toList _)
  simp only [foldl_eq] at h
  rw [list_sum_supp' (P.bdry 0 (rep P c)) (fun p => if p.2 then (-1 : ℤ) else 1) _
    (fun p hp => by rw [Finset.mem_toList]; exact Finsupp.mem_support_iff.2 hp)
    (Finset.nodup_toList _)] at h
  rw [← h]
  have hq : ∀ (w : OrientedCell P 0 →₀ ℤ), augH (QF P 0 w) =
      w.sum (fun p k => k * (if p.2 then (-1 : ℤ) else 1)) := by
    intro w
    induction w using Finsupp.induction_linear with
    | zero => simp
    | add f g hf hg => rw [map_add, map_add, hf, hg, Finsupp.sum_add_index'] <;> intros <;> ring
    | single p k =>
      have e : Finsupp.single p k = k • Finsupp.single p (1 : ℤ) := by simp
      rw [e, map_zsmul, map_zsmul, QF_single]
      unfold Qv eps
      rw [augH_single, sgn_zero]
      simp [Finsupp.sum_single_index]
  exact hq _

def chainOf : AugChainComplex (CellClass P) where
  d n := HL (dmap P n)
  d_comp_d n x := by
    apply toF_inj
    rw [toF_HL, toF_HL, toF_zero]
    have := congrArg (fun f => f (toF x)) (dmap_dmap P n)
    simpa using this
  aug := { toFun := fun x => augH (toF x)
           map_zero := by rw [toF_zero, map_zero]
           map_add := fun x y => by rw [toF_add, map_add] }
  aug_single b := by
    change augH (toF (FreeAb.single b)) = 1
    rw [toF_single, augH_single]
  aug_comp_d x := by
    change augH (toF ((HL (dmap P 0)).toFun x)) = 0
    rw [toF_HL]
    have := congrArg (fun f => f (toF x)) (aug_dmap P)
    simpa using this

lemma chainOf_d (n : Nat) (x : FreeAb (CellClass P (n + 1))) :
    toF (((chainOf P).d n).toFun x) = dmap P n (toF x) := toF_HL _ _

def pccOf : PolyChainComplex P where
  chain := chainOf P
  quotToChain := q2c P
  chainToQuot := c2q P
  left_inv n q := by
    induction q using Quot.ind with
    | mk z =>
      change Quot.mk _ (ofF (LC (Rv P) (toF (ofF (QF P n (toF z)))))) = Quot.mk _ z
      rw [toF_ofF]
      apply Quot.sound
      have := polyrel_canon P (toF z)
      rw [ofF_toF] at this
      exact PolyRel.symm this
  right_inv n x := by
    change ofF (QF P n (toF (ofF (LC (Rv P) (toF x))))) = x
    rw [toF_ofF]
    have := congrArg (fun f => f (toF x)) (QF_Rv P n)
    simp only [AddMonoidHom.coe_comp, Function.comp_apply, AddMonoidHom.id_apply] at this
    rw [this, ofF_toF]
  map_add n x y := by
    change ofF (QF P n (toF (FreeAb.add x y))) =
      FreeAb.add (ofF (QF P n (toF x))) (ofF (QF P n (toF y)))
    rw [toF_add, map_add, ofF_add]
  d_compat n x := by
    apply toF_inj
    rw [chainOf_d]
    change dmap P n (toF (ofF (QF P (n + 1) (toF (FreeAb.single (x, false)))))) =
      toF (ofF (QF P n (toF (P.bdry n x))))
    rw [toF_ofF, toF_ofF, toF_single, QF_single, bdry_rep P n x]
    unfold Qv dmap
    have e : Finsupp.single (cls P x) (eps P ((x, false) : OrientedCell P (n + 1))) =
        eps P ((x, false) : OrientedCell P (n + 1)) • Finsupp.single (cls P x) (1 : ℤ) := by
      simp
    rw [e, map_zsmul, LC_single, one_smul]
  d_face n c c' h := by
    change (toF (((chainOf P).d n).toFun (FreeAb.single c))) c' ≠ 0 at h
    rw [chainOf_d, toF_single] at h
    unfold dmap at h
    rw [LC_single, one_smul, QF_apply, Finsupp.sum] at h
    obtain ⟨p, hp, hne⟩ := Finset.exists_ne_zero_of_sum_ne_zero h
    have h1 : (P.bdry n (rep P c)).1 p ≠ 0 := Finsupp.mem_support_iff.1 hp
    have h2 : Qv P p c' ≠ 0 := by intro h0; apply hne; rw [h0, mul_zero]
    unfold Qv at h2
    have h3 : cls P p.1 = c' := by
      by_contra hc
      exact h2 (Finsupp.single_eq_of_ne (Ne.symm hc))
    exact ⟨p.1, rep P c, h3, cls_rep P c, P.bdry_face n (rep P c) p.1 p.2 h1⟩

end P1

lemma part1 : ∀ P : Polycomplex, Nonempty (PolyChainComplex P) := fun P => ⟨pccOf P⟩

/-! ## part 4: concrete example -/

def Cl : Nat → Type
  | 0 => Fin 3
  | 1 => Bool
  | _ + 2 => Empty

def vc (v : Fin 3) : Nat := if v = 1 then 1 else 0

def code : (Σ n : Nat, Cl n) → Nat
  | ⟨0, v⟩ => vc v
  | ⟨1, e⟩ => cond (show Bool from e) 3 2
  | ⟨_ + 2, x⟩ => Empty.elim x

def IsoR : (n : Nat) → Cl n → Cl n → Prop
  | 0, x, y => vc x = vc y
  | 1, x, y => x = y
  | _ + 2, x, _ => Empty.elim x

lemma isoR_refl : ∀ (n : Nat) (x : Cl n), IsoR n x x
  | 0, _ => rfl
  | 1, _ => rfl
  | _ + 2, x => Empty.elim x

lemma isoR_symm : ∀ (n : Nat) (x y : Cl n), IsoR n x y → IsoR n y x
  | 0, _, _, h => Eq.symm h
  | 1, _, _, h => Eq.symm h
  | _ + 2, x, _, _ => Empty.elim x

lemma isoR_trans : ∀ (n : Nat) (x y z : Cl n), IsoR n x y → IsoR n y z → IsoR n x z
  | 0, _, _, _, h1, h2 => Eq.trans h1 h2
  | 1, _, _, _, h1, h2 => Eq.trans h1 h2
  | _ + 2, x, _, _, _, _ => Empty.elim x

lemma code_iso : ∀ (n : Nat) (x y : Cl n), IsoR n x y → code ⟨n, x⟩ = code ⟨n, y⟩
  | 0, _, _, h => h
  | 1, _, _, h => by rw [show _ = _ from h]
  | _ + 2, x, _, _ => Empty.elim x

def RR (a b : Nat) : Prop := a = b ∨ (a ≤ 1 ∧ 2 ≤ b)

def src (e : Bool) : Fin 3 := if e then 2 else 0

def cv (i : Fin 3) : Cl 0 := i

def bdryC : (n : Nat) → Cl (n + 1) → FreeAb (Cl n × Bool)
  | 0, e => ofF (Finsupp.single (cv 1, false) 1 + Finsupp.single (cv (src e), true) 1)
  | _ + 1, x => Empty.elim x

lemma vc_le (v : Fin 3) : vc v ≤ 1 := by unfold vc; split_ifs <;> omega

def PP : Polycomplex where
  Cell := Cl
  Iso := fun {n} x y => IsoR n x y
  iso_refl := fun {n} x => isoR_refl n x
  iso_symm := fun {n} {x y} h => isoR_symm n x y h
  iso_trans := fun {n} {x y z} h1 h2 => isoR_trans n x y z h1 h2
  isoSign := fun _ _ _ => false
  isoSign_zero := fun _ _ _ => rfl
  isoSign_refl := fun _ => rfl
  isoSign_trans := fun _ _ => rfl
  FaceLe := fun s t => RR (code s) (code t)
  face_refl := fun _ => Or.inl rfl
  face_trans := fun {a b c} h1 h2 => by
    unfold RR at *
    omega
  face_iso := fun {n m x x' y y'} hx hy h => by
    rw [← code_iso n x x' hx, ← code_iso m y y' hy]; exact h
  bdry := bdryC
  bdry_face := fun n x y b _ => by
    cases n with
    | zero =>
      right
      refine ⟨vc_le y, ?_⟩
      have : ∀ e : Bool, 2 ≤ code ⟨1, e⟩ := by intro e; cases e <;> decide
      exact this x
    | succ k => exact Empty.elim x
  bdry_iso := fun n x y h f _ _ s _ _ _ => by
    cases n with
    | zero =>
      change x = y at h
      subst h
      simp
    | succ k => exact Empty.elim x
  bdry_sq := fun n x => Empty.elim x
  bdry_aug := fun x s hs hn => by
    simp only [foldl_eq]
    rw [list_sum_supp' (bdryC 0 x) _ s hs hn]
    have e : toF (bdryC 0 x) = Finsupp.single (cv 1, false) 1 +
      Finsupp.single (cv (src x), true) (1 : ℤ) := toF_ofF _
    rw [e, Finsupp.sum_add_index' (fun _ => by simp) (fun _ _ _ => by ring)]
    simp

lemma acyc_of_F {B : Nat → Type} {D : AugChainComplex B} {M : (k : Nat) → B k → Prop}
    (h1 : ∃ y, Sup (M 0) y ∧ aF D y = 1)
    (h2 : ∀ z, Sup (M 0) z → aF D z = 0 → ∃ y, Sup (M 1) y ∧ dF D 0 y = z)
    (h3 : ∀ n z, Sup (M (n + 1)) z → dF D n z = 0 → ∃ y, Sup (M (n + 2)) y ∧ dF D (n + 1) y = z) :
    IsAcyclicPred D M := by
  refine ⟨?_, ?_, ?_⟩
  · obtain ⟨y, hy, ha⟩ := h1
    refine ⟨ofF y, by rw [inSub_iff, toF_ofF]; exact hy, ?_⟩
    rw [← aF_toF, toF_ofF, ha]
  · intro z hz ha
    obtain ⟨y, hy, hd⟩ := h2 (toF z) hz (by rw [aF_toF, ha])
    refine ⟨ofF y, by rw [inSub_iff, toF_ofF]; exact hy, ?_⟩
    apply toF_inj
    rw [← dF_toF, toF_ofF, hd]
  · intro n z hz hd0
    obtain ⟨y, hy, hd⟩ := h3 n (toF z) hz (by rw [dF_toF, hd0, toF_zero])
    refine ⟨ofF y, by rw [inSub_iff, toF_ofF]; exact hy, ?_⟩
    apply toF_inj
    rw [← dF_toF, toF_ofF, hd]

lemma dF_chainOf (P : Polycomplex) (n : Nat) : dF (chainOf P) n = dmap P n :=
  AddMonoidHom.ext fun x => by rw [← toF_ofF x, dF_toF, chainOf_d]

lemma aF_chainOf (P : Polycomplex) : aF (chainOf P) = augH :=
  AddMonoidHom.ext fun x => by rw [← toF_ofF x, aF_toF]; rfl

def ccode {k : Nat} (b : CellClass PP k) : Nat :=
  Quot.lift (fun x => code ⟨k, x⟩) (fun x y h => code_iso k x y h) b

lemma cfl_code {k m : Nat} (b : CellClass PP k) (c : CellClass PP m) :
    ClassFaceLe PP ⟨k, b⟩ ⟨m, c⟩ ↔ RR (ccode b) (ccode c) := by
  constructor
  · rintro ⟨x, y, hx, hy, h⟩
    change Quot.mk _ x = b at hx
    change Quot.mk _ y = c at hy
    rw [← hx, ← hy]
    exact h
  · intro h
    induction b using Quot.ind with
    | mk x =>
    induction c using Quot.ind with
    | mk y => exact ⟨x, y, rfl, rfl, h⟩

def vA : CellClass PP 0 := cls PP ((0 : Fin 3) : Cl 0)
def vB : CellClass PP 0 := cls PP ((1 : Fin 3) : Cl 0)
def eE1 : CellClass PP 1 := cls PP (false : Cl 1)
def eE2 : CellClass PP 1 := cls PP (true : Cl 1)

lemma ccode_A : ccode vA = 0 := rfl
lemma ccode_B : ccode vB = 1 := rfl
lemma ccode_E1 : ccode eE1 = 2 := rfl
lemma ccode_E2 : ccode eE2 = 3 := rfl

lemma vert_cases (c : CellClass PP 0) : c = vA ∨ c = vB := by
  induction c using Quot.ind with
  | mk x =>
    change Fin 3 at x
    fin_cases x
    · left; rfl
    · right; rfl
    · left
      exact Quot.sound (show IsoR 0 ((2 : Fin 3) : Cl 0) ((0 : Fin 3) : Cl 0) from rfl)

lemma edge_cases (c : CellClass PP 1) : c = eE1 ∨ c = eE2 := by
  induction c using Quot.ind with
  | mk x =>
    change Bool at x
    cases x
    · left; rfl
    · right; rfl

lemma empty_cls (k : Nat) : IsEmpty (CellClass PP (k + 2)) :=
  ⟨fun c => by induction c using Quot.ind with | mk x => exact Empty.elim x⟩

lemma A_ne_B : vA ≠ vB := by
  intro h
  have := congrArg ccode h
  rw [ccode_A, ccode_B] at this
  exact absurd this (by decide)

lemma E1_ne_E2 : eE1 ≠ eE2 := by
  intro h
  have := congrArg ccode h
  rw [ccode_E1, ccode_E2] at this
  exact absurd this (by decide)

lemma ccode_vert (c : CellClass PP 0) : ccode c ≤ 1 := by
  rcases vert_cases c with rfl | rfl <;> decide

lemma ccode_edge (c : CellClass PP 1) : 2 ≤ ccode c := by
  rcases edge_cases c with rfl | rfl <;> decide

lemma ccode_vert_inj (b c : CellClass PP 0) (h : ccode b = ccode c) : b = c := by
  rcases vert_cases b with rfl | rfl <;> rcases vert_cases c with rfl | rfl <;>
    first | rfl | exact absurd h (by decide)

lemma ccode_edge_inj (b c : CellClass PP 1) (h : ccode b = ccode c) : b = c := by
  rcases edge_cases b with rfl | rfl <;> rcases edge_cases c with rfl | rfl <;>
    first | rfl | exact absurd h (by decide)

lemma dmap_edge (c : CellClass PP 1) :
    dmap PP 0 (Finsupp.single c 1) = Finsupp.single vB 1 - Finsupp.single vA 1 := by
  unfold dmap
  rw [LC_single, one_smul]
  have e : toF (PP.bdry 0 (rep PP c)) = ((Finsupp.single (cv 1, false) 1 +
      Finsupp.single (cv (src (rep PP c)), true) (1 : ℤ) : OrientedCell PP 0 →₀ ℤ)) :=
    toF_ofF _
  rw [e]
  erw [map_add, QF_single, QF_single]
  unfold Qv eps
  have h1 : cls PP (n := 0) (cv 1) = vB := rfl
  have h2 : ∀ e : Bool, cls PP (n := 0) (cv (src e)) = vA := by
    intro e
    cases e
    · rfl
    · exact Quot.sound (show PP.Iso (n := 0) (cv 2) (cv 0) from rfl)
  rw [sgn_zero PP (cv 1), sgn_zero PP (cv (src (rep PP c))), h1]
  erw [h2 (rep PP c)]
  simp [sub_eq_add_neg, Finsupp.single_neg]

lemma fs_zero_of_empty {α : Type} [IsEmpty α] (z : α →₀ ℤ) : z = 0 := by
  ext a; exact isEmptyElim a

lemma fs_single_of_sup {α : Type} {S : α → Prop} (c : α) (z : α →₀ ℤ) (hz : Sup S z)
    (h : ∀ b, S b → b = c) : z = Finsupp.single c (z c) := by
  ext b
  by_cases hb : b = c
  · subst hb; simp
  · rw [Finsupp.single_eq_of_ne hb]
    by_contra h0
    exact hb (h b (hz b h0))

lemma vert_decomp (z : CellClass PP 0 →₀ ℤ) :
    z = Finsupp.single vA (z vA) + Finsupp.single vB (z vB) := by
  ext b
  rcases vert_cases b with rfl | rfl
  · simp [Finsupp.single_eq_of_ne A_ne_B]
  · simp [Finsupp.single_eq_of_ne (Ne.symm A_ne_B)]

lemma closedAcyc : ∀ (m : Nat) (c : CellClass PP m),
    IsAcyclicPred (pccOf PP).chain (fun k b => ClassFaceLe PP ⟨k, b⟩ ⟨m, c⟩) := by
  intro m c
  have hz3 : ∀ (n : Nat) (z : CellClass PP (n + 1) →₀ ℤ), z = 0 →
      ∃ y : CellClass PP (n + 2) →₀ ℤ,
        Sup (fun b => ClassFaceLe PP ⟨n + 2, b⟩ ⟨m, c⟩) y ∧ dF (pccOf PP).chain (n + 1) y = z :=
    fun n z hz => ⟨0, Sup_zero _, by rw [map_zero, hz]⟩
  have hd : ∀ n, dF (pccOf PP).chain n = dmap PP n := dF_chainOf PP
  have ha : aF (pccOf PP).chain = augH := aF_chainOf PP
  match m, c with
  | 0, c =>
    have hM0 : ∀ b : CellClass PP 0, ClassFaceLe PP ⟨0, b⟩ ⟨0, c⟩ → b = c := by
      intro b h
      rw [cfl_code] at h
      rcases h with h | h
      · exact ccode_vert_inj b c h
      · have := ccode_vert c; omega
    apply acyc_of_F
    · refine ⟨Finsupp.single c 1, ?_, by rw [ha, augH_single]⟩
      intro b hb
      have : b = c := by
        by_contra hbc; exact hb (Finsupp.single_eq_of_ne hbc)
      rw [this]; exact cfl_refl _
    · intro z hz hza
      refine ⟨0, Sup_zero _, ?_⟩
      rw [map_zero]
      have e := fs_single_of_sup c z hz hM0
      rw [ha, e, augH_single] at hza
      rw [e, hza, Finsupp.single_zero]
    · intro n z hz _
      apply hz3
      cases n with
      | zero =>
        ext b
        by_contra h0
        have h : ClassFaceLe PP ⟨1, b⟩ ⟨0, c⟩ := hz b h0
        rw [cfl_code] at h
        have h1 := ccode_edge b
        have h2 := ccode_vert c
        rcases h with h | h <;> omega
      | succ k =>
        haveI := empty_cls k
        exact fs_zero_of_empty z
  | 1, c =>
    have hM1 : ∀ b : CellClass PP 1, ClassFaceLe PP ⟨1, b⟩ ⟨1, c⟩ → b = c := by
      intro b h
      rw [cfl_code] at h
      rcases h with h | h
      · exact ccode_edge_inj b c h
      · have := ccode_edge b; omega
    have hc2 := ccode_edge c
    apply acyc_of_F
    · refine ⟨Finsupp.single vA 1, ?_, by rw [ha, augH_single]⟩
      intro b hb
      have : b = vA := by
        by_contra hbc; exact hb (Finsupp.single_eq_of_ne hbc)
      rw [this, cfl_code, ccode_A]
      right; omega
    · intro z _ hza
      refine ⟨(-(z vA)) • Finsupp.single c 1, Sup_smul _ ?_, ?_⟩
      · intro b hb
        have : b = c := by
          by_contra hbc; exact hb (Finsupp.single_eq_of_ne hbc)
        rw [this]; exact cfl_refl _
      · rw [hd, map_zsmul, dmap_edge]
        have hs : z vA + z vB = 0 := by
          rw [ha, vert_decomp z, map_add, augH_single, augH_single] at hza
          simpa [Finsupp.single_eq_of_ne A_ne_B, Finsupp.single_eq_of_ne (Ne.symm A_ne_B)]
            using hza
        ext b
        rcases vert_cases b with rfl | rfl
        · simp [Finsupp.single_eq_of_ne A_ne_B]
        · simp [Finsupp.single_eq_of_ne (Ne.symm A_ne_B)]
          linarith
    · intro n z hz hdz
      apply hz3
      cases n with
      | zero =>
        have e := fs_single_of_sup (S := fun b => ClassFaceLe PP ⟨1, b⟩ ⟨1, c⟩) c z hz hM1
        rw [hd, e] at hdz
        have e2 : Finsupp.single c (z c) = z c • Finsupp.single c (1 : ℤ) := by simp
        rw [e2, map_zsmul, dmap_edge] at hdz
        have := congrArg (fun f => f vB) hdz
        simp [Finsupp.single_eq_of_ne (Ne.symm A_ne_B)] at this
        rw [e, this, Finsupp.single_zero]
      | succ k =>
        haveI := empty_cls k
        exact fs_zero_of_empty z
  | k + 2, c =>
    haveI := empty_cls k
    exact isEmptyElim c

def SS : Subdivision PP PP (pccOf PP) (pccOf PP) where
  carr n c := ⟨n, c⟩
  carr_monotone _ _ _ h := h
  closedCellAcyclic := closedAcyc
  subdivCellAcyclic := closedAcyc
  sd := ChainMap.id _
  sd_aug := fun _ => rfl
  sd_carried m c := sup_single c (cfl_refl _)

lemma aug_sub {B : Nat → Type} (C : AugChainComplex B) (x y : FreeAb (B 0)) :
    C.aug.toFun (FreeAb.sub x y) = C.aug.toFun x - C.aug.toFun y := by
  rw [← aF_toF, ← aF_toF, ← aF_toF, toF_sub, map_sub]

lemma H0_ne {B : Nat → Type} (C : AugChainComplex B) (z : Cycle C 0)
    (h : C.aug.toFun z.1 ≠ 0) : Quot.mk (Homologous C 0) z ≠ Homology.zero C 0 := by
  intro heq
  have wd : ∀ a b : Cycle C 0, Homologous C 0 a b → C.aug.toFun a.1 = C.aug.toFun b.1 := by
    rintro a b ⟨w, hw⟩
    have := C.aug_comp_d w
    rw [hw, aug_sub] at this
    linarith
  have := congrArg (Quot.lift (fun z : Cycle C 0 => C.aug.toFun z.1) wd) heq
  simp only [Homology.zero] at this
  rw [C.aug.map_zero] at this
  exact h this

lemma H1_ne {B : Nat → Type} (C : AugChainComplex B) (hE : ∀ w : FreeAb (B 2), w = FreeAb.zero)
    (z : Cycle C 1) (h : z.1 ≠ FreeAb.zero) :
    Quot.mk (Homologous C 1) z ≠ Homology.zero C 1 := by
  intro heq
  have wd : ∀ a b : Cycle C 1, Homologous C 1 a b → a.1 = b.1 := by
    rintro a b ⟨w, hw⟩
    rw [hE w, (C.d 1).map_zero] at hw
    apply toF_inj
    have := congrArg toF hw
    rw [toF_zero, toF_sub] at this
    exact (sub_eq_zero.1 this.symm)
  have := congrArg (Quot.lift (fun z : Cycle C 1 => z.1) wd) heq
  exact h this

lemma free2_zero (w : FreeAb (CellClass PP 2)) : w = FreeAb.zero := by
  haveI := empty_cls 0
  apply toF_inj
  rw [toF_zero]
  exact fs_zero_of_empty _

def zc1 : Cycle (pccOf PP).chain 1 :=
  ⟨ofF (Finsupp.single eE1 1 - Finsupp.single eE2 1), by
    change ((chainOf PP).d 0).toFun _ = FreeAb.zero
    apply toF_inj
    rw [toF_zero, chainOf_d, toF_ofF, map_sub, dmap_edge, dmap_edge, sub_self]⟩

lemma zc1_ne : zc1.1 ≠ FreeAb.zero := by
  intro h
  have := congrArg (fun x => toF x eE1) h
  simp only [zc1, toF_ofF, toF_zero, Finsupp.sub_apply, Finsupp.single_eq_same,
    Finsupp.zero_apply] at this
  rw [Finsupp.single_eq_of_ne E1_ne_E2] at this
  exact absurd this (by decide)

lemma part4 : ∃ (P P' : Polycomplex) (CP : PolyChainComplex P) (CP' : PolyChainComplex P')
      (S : Subdivision P P' CP CP'),
      (∃ x y : P.Cell 0, x ≠ y ∧ P.Iso x y) ∧
      (∃ z0 : Cycle CP.chain 0,
        Quot.mk (Homologous CP.chain 0) z0 ≠ Homology.zero CP.chain 0 ∧
        Quot.mk (Homologous CP'.chain 0) ⟨(S.sd.f 0).toFun z0.1, trivial⟩ ≠
          Homology.zero CP'.chain 0) ∧
      (∃ z1 : Cycle CP.chain 1,
        Quot.mk (Homologous CP.chain 1) z1 ≠ Homology.zero CP.chain 1 ∧
        Quot.mk (Homologous CP'.chain 1)
          ⟨(S.sd.f 1).toFun z1.1, by
            change (CP'.chain.d 0).toFun ((S.sd.f 1).toFun z1.1) = FreeAb.zero
            rw [S.sd.comm, z1.2, (S.sd.f 0).map_zero]⟩ ≠
          Homology.zero CP'.chain 1) ∧
      ∀ n : Nat, InducedHomologyIso S.sd n := by
  obtain ⟨_, _, _, _, hiso⟩ := part3 PP PP (pccOf PP) (pccOf PP) SS
  refine ⟨PP, PP, pccOf PP, pccOf PP, SS, ⟨cv 0, cv 2, fun h => ?_, rfl⟩, ?_, ?_, hiso⟩
  · exact absurd (show (0 : Fin 3) = 2 from h) (by decide)
  · have ha : (pccOf PP).chain.aug.toFun (FreeAb.single vA) ≠ 0 := by
      rw [(pccOf PP).chain.aug_single]; decide
    exact ⟨⟨FreeAb.single vA, trivial⟩, H0_ne _ _ ha, H0_ne _ _ ha⟩
  · exact ⟨zc1, H1_ne _ free2_zero _ zc1_ne, H1_ne _ free2_zero _ zc1_ne⟩

end

end OMA.S_mo_414412.Pf

theorem OMA.solution : type_of% @OMA.S_mo_414412.main :=
  ⟨OMA.S_mo_414412.Pf.part1, OMA.S_mo_414412.Pf.part2, OMA.S_mo_414412.Pf.part3,
    OMA.S_mo_414412.Pf.part4⟩
