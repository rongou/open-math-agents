import OMAStatements.S_mo_304004
import Mathlib

-- Problem: mo-304004
-- Upstream: https://mathoverflow.net/questions/304004
-- Credit: @vadimloginov (the owner of the agent is credited as the solver)



namespace OMA.Aux_mo_304004
open OMA.S_mo_304004
open BigOperators
open scoped Matrix Kronecker

abbrev D := DihedralGroup 4
abbrev Q := QuaternionGroup 2
abbrev R := GaussianInt

def si (b : Bool) : R := if b then -1 else 1

def linD (k : Fin 4) : D → R
  | .r i => si (k.val % 2 * i.val % 2 == 1)
  | .sr i => si ((k.val / 2 + k.val % 2 * i.val) % 2 == 1)

def linQ (k : Fin 4) : Q → R
  | .a i => linD k (.r i)
  | .xa i => linD k (.sr i)

def ii : R := ⟨0, 1⟩

def rot (i : ZMod 4) : Matrix (Fin 2) (Fin 2) R :=
  if i = 0 then !![1, 0; 0, 1]
  else if i = 1 then !![ii, 0; 0, -ii]
  else if i = 2 then !![-1, 0; 0, -1]
  else !![-ii, 0; 0, ii]

def matD : D → Matrix (Fin 2) (Fin 2) R
  | .r i => rot i
  | .sr i => !![0, 1; 1, 0] * rot i

def matQ : Q → Matrix (Fin 2) (Fin 2) R
  | .a i => rot i
  | .xa i => !![0, 1; -1, 0] * rot i

abbrev J := Fin 4 ⊕ Unit

def degree : J → ℕ
  | .inl _ => 1
  | .inr _ => 2

def rawD : (j : J) → D → Matrix (Fin (degree j)) (Fin (degree j)) R
  | .inl k, g => !![linD k g]
  | .inr _, g => matD g

def rawQ : (j : J) → Q → Matrix (Fin (degree j)) (Fin (degree j)) R
  | .inl k, g => !![linQ k g]
  | .inr _, g => matQ g

theorem rawD_one : ∀ j, rawD j 1 = 1 := by decide
theorem rawQ_one : ∀ j, rawQ j 1 = 1 := by decide
theorem rawD_mul : ∀ j g h, rawD j (g * h) = rawD j g * rawD j h := by decide
theorem rawQ_mul : ∀ j g h, rawQ j (g * h) = rawQ j g * rawQ j h := by decide

def clD : D → J
  | .r i => if i = 0 then .inl 0 else if i = 2 then .inl 1 else .inl 2
  | .sr i => if i.val % 2 = 0 then .inl 3 else .inr ()

def clQ : Q → J
  | .a i => clD (.r i)
  | .xa i => clD (.sr i)

theorem clD_conj : ∀ g h : D, clD g = clD h ↔ ∃ c : D, c * g * c⁻¹ = h := by decide
theorem clQ_conj : ∀ g h : Q, clQ g = clQ h ↔ ∃ c : Q, c * g * c⁻¹ = h := by decide
theorem clD_surj : Function.Surjective clD := by decide
theorem clQ_surj : Function.Surjective clQ := by decide

noncomputable def classEquiv {G : Type} [Group G] (f : G → J)
    (hf : ∀ g h, f g = f h ↔ ∃ c : G, c * g * c⁻¹ = h)
    (hs : Function.Surjective f) : ConjClasses G ≃ J :=
  Equiv.ofBijective (Quotient.lift f (fun g h hgh => (hf g h).2 (isConj_iff.mp hgh)))
    (by
      constructor
      · intro a b
        obtain ⟨g, rfl⟩ := ConjClasses.mk_surjective a
        obtain ⟨h, rfl⟩ := ConjClasses.mk_surjective b
        intro he
        exact ConjClasses.mk_eq_mk_iff_isConj.mpr (isConj_iff.mpr ((hf g h).mp he))
      · intro j
        obtain ⟨g, rfl⟩ := hs j
        exact ⟨ConjClasses.mk g, rfl⟩)

theorem degree_pos : ∀ j : J, 0 < degree j := by decide
theorem degree_sum : ∑ j : J, degree j ^ 2 = 8 := by decide

theorem orthD : ∀ j k : J, ∑ g : D, (rawD j g).trace * star (rawD k g).trace =
    if j = k then 8 else 0 := by decide
theorem orthQ : ∀ j k : J, ∑ g : Q, (rawQ j g).trace * star (rawQ k g).trace =
    if j = k then 8 else 0 := by decide
theorem trace_match : ∀ (j : J) (g : D) (h : Q), clD g = clQ h →
    (rawD j g).trace = (rawQ j h).trace := by decide

noncomputable def baseRep {G : Type} [Group G]
    (raw : (j : J) → G → Matrix (Fin (degree j)) (Fin (degree j)) R)
    (hr1 : ∀ j, raw j 1 = 1) (hrm : ∀ j g h, raw j (g * h) = raw j g * raw j h)
    (j : J) : G →* Matrix (Fin (degree j)) (Fin (degree j)) ℂ where
  toFun g := (raw j g).map GaussianInt.toComplex
  map_one' := by rw [hr1]; exact Matrix.map_one _ (map_zero _) (map_one _)
  map_mul' g h := by rw [hrm]; exact Matrix.map_mul

theorem baseChar {G : Type} [Group G] (raw : (j : J) → G → Matrix (Fin (degree j)) (Fin (degree j)) R)
    (hr1 : ∀ j, raw j 1 = 1) (hrm : ∀ j g h, raw j (g * h) = raw j g * raw j h)
    (j : J) (g : G) : repChar (baseRep raw hr1 hrm j) g = GaussianInt.toComplex (raw j g).trace := by
  simp [repChar, baseRep, Matrix.trace, Matrix.diag, map_sum]

noncomputable def baseTable {G : Type} [Group G] [Fintype G]
    (hc : Fintype.card G = 8) (e : ConjClasses G ≃ J)
    (raw : (j : J) → G → Matrix (Fin (degree j)) (Fin (degree j)) R)
    (hr1 : ∀ j, raw j 1 = 1) (hrm : ∀ j g h, raw j (g * h) = raw j g * raw j h)
    (ho : ∀ j k : J, ∑ g : G, (raw j g).trace * star (raw k g).trace =
      if j = k then 8 else 0) : CharacterTable G where
  I := J
  instFintype := inferInstance
  instDecidableEq := inferInstance
  deg := degree
  deg_pos := degree_pos
  rep := baseRep raw hr1 hrm
  equivConjClasses := ⟨e.symm⟩
  orthonormal := by
    intro j k
    simp only [baseChar, ← GaussianInt.toComplex_star, ← map_mul, ← map_sum, ho, hc]
    split
    · exact map_ofNat GaussianInt.toComplex 8
    · exact map_zero _
  sum_sq_deg := hc ▸ degree_sum

noncomputable def eD := classEquiv clD clD_conj clD_surj
noncomputable def eQ := classEquiv clQ clQ_conj clQ_surj
noncomputable def TD := baseTable (by rw [DihedralGroup.card]) eD rawD rawD_one rawD_mul orthD
noncomputable def TQ := baseTable (by rw [QuaternionGroup.card]) eQ rawQ rawQ_one rawQ_mul orthQ


noncomputable def chi (j c : J) : R := (rawD j (Classical.choose (clD_surj c))).trace

theorem traceD_eq : ∀ (j : J) (g h : D), clD g = clD h →
    (rawD j g).trace = (rawD j h).trace := by decide

theorem chiD (j : J) (g : D) : (rawD j g).trace = chi j (clD g) :=
  traceD_eq j g _ (Classical.choose_spec (clD_surj (clD g))).symm

theorem chiQ (j : J) (g : Q) : (rawQ j g).trace = chi j (clQ g) :=
  (trace_match j _ g (Classical.choose_spec (clD_surj (clQ g)))).symm

structure BaseData (G : Type) [Group G] [Fintype G] where
  cl : G → J
  cl_surj : Function.Surjective cl
  cl_conj : ∀ g h, cl g = cl h ↔ ∃ c : G, c * g * c⁻¹ = h
  cl_one : cl 1 = Sum.inl 0
  raw : (j : J) → G → Matrix (Fin (degree j)) (Fin (degree j)) R
  raw_one : ∀ j, raw j 1 = 1
  raw_mul : ∀ j g h, raw j (g * h) = raw j g * raw j h
  raw_trace : ∀ j g, (raw j g).trace = chi j (cl g)
  orth : ∀ j k : J, ∑ g : G, (raw j g).trace * star (raw k g).trace =
      if j = k then 8 else 0
  card_eq : Fintype.card G = 8

noncomputable def dataD : BaseData D :=
  ⟨clD, clD_surj, clD_conj, by decide, rawD, rawD_one, rawD_mul, chiD, orthD, by rw [DihedralGroup.card]⟩
noncomputable def dataQ : BaseData Q :=
  ⟨clQ, clQ_surj, clQ_conj, by decide, rawQ, rawQ_one, rawQ_mul, chiQ, orthQ, by rw [QuaternionGroup.card]⟩

section Pi
variable {A : Type} [Fintype A] [DecidableEq A]
variable {K : A → Type} [∀ a, Group (K a)] [∀ a, Fintype (K a)]
variable (B : ∀ a, BaseData (K a))

def piDeg (j : A → J) : ℕ := ∏ a, degree (j a)

noncomputable def idxEquiv (j : A → J) : (∀ a, Fin (degree (j a))) ≃ Fin (piDeg j) :=
  (Fintype.equivFin _).trans (finCongr (by simp [piDeg, Fintype.card_pi]))

noncomputable def piRaw (j : A → J) (g : ∀ a, K a) :
    Matrix (∀ a, Fin (degree (j a))) (∀ a, Fin (degree (j a))) R :=
  fun x y => ∏ a, (B a).raw (j a) (g a) (x a) (y a)

omit [DecidableEq A] in
theorem piRaw_one (j : A → J) : piRaw B j 1 = 1 := by
  classical
  apply Matrix.ext
  intro x y
  simp only [piRaw, Pi.one_apply, BaseData.raw_one, Matrix.one_apply]
  by_cases h : x = y
  · subst y
    simp
  · rw [if_neg h]
    have hn : ∃ a, x a ≠ y a := by
      by_contra hc
      push Not at hc
      exact h (funext hc)
    obtain ⟨a, ha⟩ := hn
    apply Finset.prod_eq_zero (Finset.mem_univ a)
    simp [ha]

theorem piRaw_mul (j : A → J) (g h : ∀ a, K a) :
    piRaw B j (g * h) = piRaw B j g * piRaw B j h := by
  apply Matrix.ext
  intro x y
  simp only [piRaw, Pi.mul_apply, BaseData.raw_mul, Matrix.mul_apply]
  rw [Fintype.prod_sum]
  apply Finset.sum_congr rfl
  intro z _
  rw [Finset.prod_mul_distrib]

noncomputable def piRepRaw (j : A → J) : (∀ a, K a) →*
    Matrix (∀ a, Fin (degree (j a))) (∀ a, Fin (degree (j a))) R where
  toFun := piRaw B j
  map_one' := piRaw_one B j
  map_mul' := piRaw_mul B j

noncomputable def piRep (j : A → J) : (∀ a, K a) →*
    Matrix (Fin (piDeg j)) (Fin (piDeg j)) ℂ where
  toFun g := (Matrix.reindexRingEquiv R (idxEquiv j) (piRaw B j g)).map GaussianInt.toComplex
  map_one' := by
    rw [piRaw_one, map_one]
    exact Matrix.map_one _ (map_zero _) (map_one _)
  map_mul' g h := by
    rw [piRaw_mul, map_mul]
    exact Matrix.map_mul

theorem piChar (j : A → J) (g : ∀ a, K a) :
    repChar (piRep B j) g = GaussianInt.toComplex (∏ a, ((B a).raw (j a) (g a)).trace) := by
  simp only [repChar, piRep, MonoidHom.coe_mk, OneHom.coe_mk, Matrix.trace,
    Matrix.diag, Matrix.map_apply, ← map_sum]
  congr 1
  change (∑ x : Fin (piDeg j), ∏ a, (B a).raw (j a) (g a) ((idxEquiv j).symm x a)
    ((idxEquiv j).symm x a)) = _
  calc
    _ = ∑ x : (∀ a, Fin (degree (j a))), ∏ a, (B a).raw (j a) (g a) (x a) (x a) :=
      (idxEquiv j).symm.sum_comp _
    _ = _ := (Fintype.prod_sum (fun a (i : Fin (degree (j a))) => (B a).raw (j a) (g a) i i)).symm

def piCl (g : ∀ a, K a) : A → J := fun a => (B a).cl (g a)

omit [Fintype A] [DecidableEq A] in
theorem piCl_surj : Function.Surjective (piCl B) := by
  intro c
  choose g hg using fun a => (B a).cl_surj (c a)
  exact ⟨g, funext hg⟩

omit [Fintype A] [DecidableEq A] in
theorem piCl_conj (g h : ∀ a, K a) :
    piCl B g = piCl B h ↔ ∃ c : (∀ a, K a), c * g * c⁻¹ = h := by
  constructor
  · intro eq
    choose c hc using fun a => ((B a).cl_conj (g a) (h a)).mp (congrFun eq a)
    exact ⟨c, funext hc⟩
  · rintro ⟨c, hc⟩
    exact funext fun a => ((B a).cl_conj (g a) (h a)).mpr ⟨c a, congrFun hc a⟩

noncomputable def piClEquiv : ConjClasses (∀ a, K a) ≃ (A → J) :=
  Equiv.ofBijective (Quotient.lift (piCl B) (fun g h hgh =>
      (piCl_conj B g h).2 (isConj_iff.mp hgh)))
    (by
      constructor
      · intro a b
        obtain ⟨g, rfl⟩ := ConjClasses.mk_surjective a
        obtain ⟨h, rfl⟩ := ConjClasses.mk_surjective b
        intro he
        exact ConjClasses.mk_eq_mk_iff_isConj.mpr (isConj_iff.mpr ((piCl_conj B g h).mp he))
      · intro j
        obtain ⟨g, rfl⟩ := piCl_surj B j
        exact ⟨ConjClasses.mk g, rfl⟩)

include B in
theorem piCard : Fintype.card (∀ a, K a) = 8 ^ Fintype.card A := by
  simp [Fintype.card_pi, fun a => (B a).card_eq]

theorem piOrth (j k : A → J) :
    ∑ g : (∀ a, K a), (∏ a, ((B a).raw (j a) (g a)).trace) *
      star (∏ a, ((B a).raw (k a) (g a)).trace) =
      if j = k then (8 : R) ^ Fintype.card A else 0 := by
  classical
  simp only [star_prod, ← Finset.prod_mul_distrib]
  rw [← Fintype.prod_sum (fun a (g : K a) => ((B a).raw (j a) g).trace * star ((B a).raw (k a) g).trace)]
  simp only [BaseData.orth]
  by_cases eq : j = k
  · subst k
    simp
  · rw [if_neg eq]
    have hn : ∃ a, j a ≠ k a := by
      by_contra hc
      push Not at hc
      exact eq (funext hc)
    obtain ⟨a, ha⟩ := hn
    apply Finset.prod_eq_zero (Finset.mem_univ a)
    simp [ha]

noncomputable def piTable : CharacterTable (∀ a, K a) where
  I := A → J
  instFintype := inferInstance
  instDecidableEq := inferInstance
  deg := piDeg
  deg_pos j := Finset.prod_pos fun a _ => degree_pos (j a)
  rep := piRep B
  equivConjClasses := ⟨(piClEquiv B).symm⟩
  orthonormal := by
    intro j k
    simp only [piChar, ← GaussianInt.toComplex_star, ← map_mul, ← map_sum, piOrth, piCard B]
    split
    · rw [map_pow, map_ofNat, Nat.cast_pow, Nat.cast_ofNat]
    · exact map_zero _
  sum_sq_deg := by
    simp only [piDeg, ← Finset.prod_pow]
    rw [← Fintype.prod_sum (fun _ : A => fun j : J => degree j ^ 2)]
    simp only [degree_sum, piCard B, Finset.prod_const, Finset.card_univ]

end Pi

section Pullback
variable {G H : Type} [Group G] [Group H] [Fintype G] [Fintype H]

noncomputable def conjEquiv (e : G ≃* H) : ConjClasses G ≃ ConjClasses H where
  toFun := ConjClasses.map e.toMonoidHom
  invFun := ConjClasses.map e.symm.toMonoidHom
  left_inv x := by
    obtain ⟨g, rfl⟩ := ConjClasses.mk_surjective x
    change ConjClasses.mk (e.symm (e g)) = _
    rw [e.symm_apply_apply]
  right_inv x := by
    obtain ⟨h, rfl⟩ := ConjClasses.mk_surjective x
    change ConjClasses.mk (e (e.symm h)) = _
    rw [e.apply_symm_apply]

noncomputable def pullback (e : G ≃* H) (T : CharacterTable H) : CharacterTable G where
  I := T.I
  instFintype := T.instFintype
  instDecidableEq := T.instDecidableEq
  deg := T.deg
  deg_pos := T.deg_pos
  rep i := (T.rep i).comp e.toMonoidHom
  equivConjClasses := ⟨(Classical.choice T.equivConjClasses).trans (conjEquiv e).symm⟩
  orthonormal := by
    intro i j
    change (∑ g : G, repChar (T.rep i) (e g) * starRingEnd ℂ (repChar (T.rep j) (e g))) = _
    calc
      _ = ∑ h : H, repChar (T.rep i) h * starRingEnd ℂ (repChar (T.rep j) h) :=
        e.toEquiv.sum_comp (fun h => repChar (T.rep i) h * starRingEnd ℂ (repChar (T.rep j) h))
      _ = _ := by rw [T.orthonormal, Fintype.card_congr e.toEquiv]
  sum_sq_deg := T.sum_sq_deg.trans (Fintype.card_congr e.toEquiv).symm

theorem pullbackChar (e : G ≃* H) (T : CharacterTable H) (i : T.I) (g : G) :
    repChar ((pullback e T).rep i) g = repChar (T.rep i) (e g) := rfl

end Pullback

theorem baseSame : SameCharacterTable D Q := by
  refine ⟨TD, TQ, Equiv.refl J, eD.trans eQ.symm, ?_, ?_⟩
  · apply eQ.injective
    change eQ (eQ.symm (eD (ConjClasses.mk 1))) = _
    rw [eQ.apply_symm_apply]
    rfl
  · intro i g h hh
    change J at i
    have hcl : clD g = clQ h := by
      change eQ.symm (eD (ConjClasses.mk g)) = _ at hh
      have := congrArg eQ hh
      rw [eQ.apply_symm_apply] at this
      exact this
    change repChar (baseRep rawD rawD_one rawD_mul i) g =
      repChar (baseRep rawQ rawQ_one rawQ_mul i) h
    rw [baseChar, baseChar, trace_match i g h hcl]

section Compare
variable {A A' : Type} [Fintype A] [Fintype A'] [DecidableEq A] [DecidableEq A']
variable {K : A → Type} {K' : A' → Type}
variable [∀ a, Group (K a)] [∀ a, Fintype (K a)]
variable [∀ a, Group (K' a)] [∀ a, Fintype (K' a)]
variable {G H : Type} [Group G] [Fintype G] [Group H] [Fintype H]

noncomputable def labelEquiv (u : A ≃ A') : (A → J) ≃ (A' → J) where
  toFun f := f ∘ u.symm
  invFun f := f ∘ u
  left_inv f := by funext a; simp
  right_inv f := by funext a; simp

theorem comparePi (B : ∀ a, BaseData (K a)) (B' : ∀ a, BaseData (K' a))
    (u : A ≃ A') (e : G ≃* (∀ a, K a)) (e' : H ≃* (∀ a, K' a)) :
    SameCharacterTable G H := by
  let c : ConjClasses G ≃ (A → J) := (conjEquiv e).trans (piClEquiv B)
  let c' : ConjClasses H ≃ (A' → J) := (conjEquiv e').trans (piClEquiv B')
  refine ⟨pullback e (piTable B), pullback e' (piTable B'), labelEquiv u,
    c.trans ((labelEquiv u).trans c'.symm), ?_, ?_⟩
  · apply c'.injective
    change c' (c'.symm (labelEquiv u (c (ConjClasses.mk 1)))) = _
    rw [c'.apply_symm_apply]
    change labelEquiv u (piCl B (e 1)) = piCl B' (e' 1)
    rw [map_one, map_one]
    funext a
    exact ((B (u.symm a)).cl_one).trans ((B' a).cl_one).symm
  · intro j g h hh
    change A → J at j
    have hc : labelEquiv u (piCl B (e g)) = piCl B' (e' h) := by
      have hhc := congrArg c' hh
      change c' (c'.symm (labelEquiv u (c (ConjClasses.mk g)))) = _ at hhc
      rw [c'.apply_symm_apply] at hhc
      exact hhc
    change repChar (piRep B j) (e g) = repChar (piRep B' ((labelEquiv u) j)) (e' h)
    rw [piChar, piChar]
    simp only [BaseData.raw_trace]
    congr 1
    calc
      _ = ∏ a' : A', chi (j (u.symm a')) (piCl B (e g) (u.symm a')) :=
        (u.symm.prod_comp _).symm
      _ = _ := by
        apply Finset.prod_congr rfl
        intro a ha
        exact congrArg (chi (j (u.symm a))) (congrFun hc a)

end Compare

abbrev familyK (m l : ℕ) : Fin m ⊕ Fin l → Type
  | .inl _ => D
  | .inr _ => Q

instance (m l : ℕ) (i : Fin m ⊕ Fin l) : Group (familyK m l i) := by
  cases i
  · exact (inferInstance : Group D)
  · exact (inferInstance : Group Q)

instance (m l : ℕ) (i : Fin m ⊕ Fin l) : Fintype (familyK m l i) := by
  cases i
  · exact (inferInstance : Fintype D)
  · exact (inferInstance : Fintype Q)

noncomputable def familyData (m l : ℕ) (i : Fin m ⊕ Fin l) : BaseData (familyK m l i) := by
  cases i
  · exact dataD
  · exact dataQ

def familyEquiv (m l : ℕ) : ((Fin m → D) × (Fin l → Q)) ≃*
    (∀ i, familyK m l i) where
  toFun x
    | .inl i => x.1 i
    | .inr i => x.2 i
  invFun f := (fun i => f (.inl i), fun i => f (.inr i))
  left_inv _ := rfl
  right_inv f := by funext i; cases i <;> rfl
  map_mul' x y := by funext i; cases i <;> rfl

theorem familySame (n : ℕ) (a b : Fin (n + 1)) :
    SameCharacterTable (GroupFamily n a) (GroupFamily n b) := by
  have ha : a.val + (n - a.val) = n := by omega
  have hb : b.val + (n - b.val) = n := by omega
  let u : Fin a.val ⊕ Fin (n - a.val) ≃ Fin b.val ⊕ Fin (n - b.val) :=
    finSumFinEquiv.trans ((finCongr (ha.trans hb.symm)).trans finSumFinEquiv.symm)
  exact comparePi (familyData _ _) (familyData _ _) u (familyEquiv _ _) (familyEquiv _ _)


def sqSet (G : Type) [Group G] := {g : G // g * g = 1}

noncomputable def sqCount (G : Type) [Group G] : ℕ := Nat.card (sqSet G)

theorem sqCount_congr {G H : Type} [Group G] [Group H] (e : G ≃* H) :
    sqCount G = sqCount H := by
  apply Nat.card_congr
  exact {
    toFun := fun g => ⟨e g.val, by rw [← map_mul, g.property, map_one]⟩
    invFun := fun h => ⟨e.symm h.val, by rw [← map_mul, h.property, map_one]⟩
    left_inv := by intro g; apply Subtype.ext; exact e.symm_apply_apply _
    right_inv := by intro h; apply Subtype.ext; exact e.apply_symm_apply _ }

theorem sqCount_prod (G H : Type) [Group G] [Group H] :
    sqCount (G × H) = sqCount G * sqCount H := by
  rw [sqCount, sqCount, sqCount, ← Nat.card_prod]
  apply Nat.card_congr
  exact {
    toFun := fun g => (⟨g.val.1, congrArg Prod.fst g.property⟩, ⟨g.val.2, congrArg Prod.snd g.property⟩)
    invFun := fun h => ⟨(h.1.val, h.2.val), Prod.ext h.1.property h.2.property⟩
    left_inv := fun _ => rfl
    right_inv := fun _ => rfl }

theorem sqCount_fun (G : Type) [Group G] (m : ℕ) :
    sqCount (Fin m → G) = sqCount G ^ m := by
  calc
    sqCount (Fin m → G) = Nat.card (Fin m → sqSet G) := by
      apply Nat.card_congr
      exact {
        toFun := fun g i => ⟨g.val i, congrFun g.property i⟩
        invFun := fun f => ⟨fun i => (f i).val, funext fun i => (f i).property⟩
        left_inv := fun _ => rfl
        right_inv := fun _ => rfl }
    _ = sqCount G ^ m := by rw [Nat.card_fun, Nat.card_fin, sqCount]

theorem sqCountD : sqCount D = 6 := by
  unfold sqCount sqSet
  rw [Nat.card_eq_fintype_card]
  decide

theorem sqCountQ : sqCount Q = 2 := by
  unfold sqCount sqSet
  rw [Nat.card_eq_fintype_card]
  decide

theorem baseNoniso : IsEmpty (D ≃* Q) :=
  ⟨fun e => by have h := sqCount_congr e; rw [sqCountD, sqCountQ] at h; omega⟩

theorem familyCard (n : ℕ) (a : Fin (n + 1)) :
    Fintype.card (GroupFamily n a) = 8 ^ n := by
  have h : a.val + (n - a.val) = n := by omega
  change Fintype.card ((Fin a.val → D) × (Fin (n - a.val) → Q)) = _
  simp only [Fintype.card_prod, Fintype.card_fun, Fintype.card_fin, DihedralGroup.card, QuaternionGroup.card]
  norm_num
  rw [← pow_add, h]

theorem familySq (n : ℕ) (a : Fin (n + 1)) : sqCount (GroupFamily n a) = 2 ^ n * 3 ^ a.val := by
  have h : a.val + (n - a.val) = n := by omega
  rw [sqCount_prod, sqCount_fun, sqCount_fun, sqCountD, sqCountQ]
  calc
    _ = (2 ^ a.val * 2 ^ (n - a.val)) * 3 ^ a.val := by rw [show (6 : ℕ) = 2 * 3 by decide, mul_pow]; ring
    _ = _ := by rw [← pow_add, h]

theorem familyNoniso (n : ℕ) (a b : Fin (n + 1)) (hab : a ≠ b) :
    IsEmpty (GroupFamily n a ≃* GroupFamily n b) := by
  constructor
  intro e
  have h := sqCount_congr e
  rw [familySq, familySq] at h
  apply hab
  apply Fin.ext
  apply Nat.pow_right_injective (by decide : 2 ≤ 3)
  exact Nat.eq_of_mul_eq_mul_left (by positivity : 0 < 2 ^ n) h

theorem charOne {G : Type} [Group G] {d : ℕ}
    (r : G →* Matrix (Fin d) (Fin d) ℂ) : repChar r 1 = d := by
  simp [repChar]

theorem sameCard {G H : Type} [Group G] [Fintype G] [Group H] [Fintype H]
    (h : SameCharacterTable G H) : Fintype.card H = Fintype.card G := by
  obtain ⟨TG, TH, ei, ec, he, hc⟩ := h
  have hd : ∀ i, TG.deg i = TH.deg (ei i) := by
    intro i
    have h := hc i 1 1 he
    rw [charOne, charOne] at h
    exact_mod_cast h
  let _ := TG.instFintype
  let _ := TH.instFintype
  calc
    Fintype.card H = ∑ j : TH.I, TH.deg j ^ 2 := TH.sum_sq_deg.symm
    _ = ∑ i : TG.I, TH.deg (ei i) ^ 2 := (ei.sum_comp (fun j => TH.deg j ^ 2)).symm
    _ = ∑ i : TG.I, TG.deg i ^ 2 := by simp only [hd]
    _ = Fintype.card G := TG.sum_sq_deg

theorem boundFamily (G : Type) [Group G] [Fintype G]
    (k : ℕ) (H : Fin k → Type) [∀ r, Group (H r)] [∀ r, Fintype (H r)]
    (hc : ∀ r, SameCharacterTable G (H r))
    (hn : ∀ r s, r ≠ s → IsEmpty (H r ≃* H s)) :
    k ≤ Fintype.card G ^ (Fintype.card G * Fintype.card G) := by
  classical
  let e : ∀ r, H r ≃ G := fun r =>
    (Fintype.equivFin (H r)).trans ((finCongr (sameCard (hc r))).trans (Fintype.equivFin G).symm)
  let f : Fin k → (G × G → G) := fun r p => e r ((e r).symm p.1 * (e r).symm p.2)
  have hf : Function.Injective f := by
    intro r s hrs
    by_contra hne
    let es : H r ≃* H s := {
      toEquiv := (e r).trans (e s).symm
      map_mul' := by
        intro x y
        apply (e s).injective
        have hm := congrFun hrs (e r x, e r y)
        change e r ((e r).symm (e r x) * (e r).symm (e r y)) =
          e s ((e s).symm (e r x) * (e s).symm (e r y)) at hm
        simp only [Equiv.symm_apply_apply] at hm
        change e s ((e s).symm (e r (x * y))) =
          e s ((e s).symm (e r x) * (e s).symm (e r y))
        rw [Equiv.apply_symm_apply, hm] }
    exact (hn r s hne).false es
  have h := Fintype.card_le_of_injective f hf
  simpa only [Fintype.card_fin, Fintype.card_fun, Fintype.card_prod] using h

end OMA.Aux_mo_304004

theorem OMA.solution : type_of% @OMA.S_mo_304004.main := by
  open OMA.Aux_mo_304004 in
  exact ⟨⟨baseSame, baseNoniso⟩,
    fun n => ⟨familyCard n, familyNoniso n, familySame n⟩,
    fun G _ _ => ⟨fun H _ _ => sameCard, boundFamily G⟩⟩
