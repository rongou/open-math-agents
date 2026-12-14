import OMAStatements.S_mo_335093
import Mathlib

namespace OMA.Aux335093

open OMA.S_mo_335093

open MonoidAlgebra

/-! ## Generic truncation ideal and Magnus map -/
section Gen
variable {A : Type*} [Monoid A] (dg : A →* Multiplicative ℕ) (K : Type*) [CommRing K]

lemma JP_mul {a b : ℕ} {p q : MonoidAlgebra K A}
    (hp : ∀ u, Multiplicative.toAdd (dg u) < a → p.coeff u = 0)
    (hq : ∀ u, Multiplicative.toAdd (dg u) < b → q.coeff u = 0) :
    ∀ u, Multiplicative.toAdd (dg u) < a + b → (p * q).coeff u = 0 := by
  classical
  intro u hu
  rw [coeff_mul]
  apply Finset.sum_eq_zero
  intro v _
  apply Finset.sum_eq_zero
  intro w _
  dsimp only
  split_ifs with h
  · subst h
    have e : Multiplicative.toAdd (dg (v * w)) =
        Multiplicative.toAdd (dg v) + Multiplicative.toAdd (dg w) := by
      rw [map_mul, toAdd_mul]
    by_cases hv : Multiplicative.toAdd (dg v) < a
    · rw [hp v hv, zero_mul]
    · rw [hq w (by omega), mul_zero]
  · rfl

def Jd (n : ℕ) : Ideal (MonoidAlgebra K A) where
  carrier := {p | ∀ a, Multiplicative.toAdd (dg a) < n → p.coeff a = 0}
  add_mem' := by
    intro p q hp hq a ha
    simp [hp a ha, hq a ha]
  zero_mem' := by intro a _; simp
  smul_mem' := by
    intro c p hp
    have := JP_mul dg K (a := 0) (b := n) (p := c) (q := p) (fun u h => absurd h (Nat.not_lt_zero _)) hp
    simpa using this

lemma mem_Jd {n : ℕ} {p : MonoidAlgebra K A} :
    p ∈ Jd dg K n ↔ ∀ a, Multiplicative.toAdd (dg a) < n → p.coeff a = 0 := Iff.rfl

lemma mul_mem_Jd {a b : ℕ} {p q : MonoidAlgebra K A} (hp : p ∈ Jd dg K a) (hq : q ∈ Jd dg K b) :
    p * q ∈ Jd dg K (a + b) := JP_mul dg K hp hq

instance Jd_twoSided (n : ℕ) : (Jd dg K n).IsTwoSided :=
  ⟨fun b ha => by
    have := mul_mem_Jd dg K (b := 0) (q := b) ha (fun u h => absurd h (Nat.not_lt_zero _))
    simpa using this⟩

lemma single_mem_Jd {n : ℕ} {a : A} (c : K) (h : n ≤ Multiplicative.toAdd (dg a)) :
    single a c ∈ Jd dg K n := by
  classical
  intro b hb
  rw [coeff_single, Finsupp.single_apply, if_neg]
  rintro rfl
  omega

variable {X : Type*} (r : X → X → Prop) (ι : X → A)
  (hc : ∀ x y, r x y → ι x * ι y = ι y * ι x) (hd : ∀ x, dg (ι x) = Multiplicative.ofAdd 1)
include hc hd

abbrev Qt (N : ℕ) := MonoidAlgebra K A ⧸ Jd dg K N

lemma isUnit_gen (N : ℕ) (x : X) :
    IsUnit (Ideal.Quotient.mk (Jd dg K N) (1 + single (ι x) 1)) := by
  rw [map_add, map_one]
  apply IsNilpotent.isUnit_one_add
  refine ⟨N, ?_⟩
  rw [← map_pow, single_pow, one_pow, Ideal.Quotient.eq_zero_iff_mem]
  apply single_mem_Jd
  rw [map_pow, hd x, toAdd_pow, toAdd_ofAdd, smul_eq_mul, mul_one]

noncomputable def genU (N : ℕ) (x : X) : (Qt dg K N)ˣ := (isUnit_gen dg K r ι hc hd N x).unit

lemma genU_comm (N : ℕ) (x y : X) (h : r x y) :
    genU dg K r ι hc hd N x * genU dg K r ι hc hd N y = genU dg K r ι hc hd N y * genU dg K r ι hc hd N x := by
  ext
  simp only [genU, Units.val_mul, IsUnit.unit_spec, ← map_mul]
  congr 1
  simp only [mul_add, add_mul, one_mul, mul_one, single_mul_single, hc x y h]
  abel

noncomputable def magnusG (N : ℕ) : GroupOf r →* (Qt dg K N)ˣ :=
  PresentedGroup.toGroup (f := genU dg K r ι hc hd N) (by
    rintro _ ⟨x, y, h, rfl⟩
    simp only [map_mul, map_inv, FreeGroup.lift_apply_of]
    rw [genU_comm dg K r ι hc hd N x y h, mul_inv_cancel])

noncomputable def magnus (N : ℕ) : MonoidAlgebra K (GroupOf r) →ₐ[K] Qt dg K N :=
  MonoidAlgebra.lift K (Qt dg K N) (GroupOf r) ((Units.coeHom _).comp (magnusG dg K r ι hc hd N))

lemma magnus_of (N : ℕ) (x : X) :
    magnus dg K r ι hc hd N (MonoidAlgebra.of K _ (PresentedGroup.of x)) =
      Ideal.Quotient.mk _ (1 + single (ι x) 1) := by
  simp [magnus, magnusG, genU, PresentedGroup.toGroup.of]

end Gen

lemma presented_hom_ext {α M : Type*} [Monoid M] {rels : Set (FreeGroup α)}
    {f g : PresentedGroup rels →* M} (h : ∀ x, f (PresentedGroup.of x) = g (PresentedGroup.of x)) :
    f = g := by
  have := PresentedGroup.ext (φ := f.toHomUnits) (ψ := g.toHomUnits) (fun x => Units.ext (h x))
  ext a
  exact congrArg Units.val (DFunLike.congr_fun this a)

/-! ## The positive monoid -/
section Pos
variable {X : Type*} (r : X → X → Prop)

lemma of_comm {x y : X} (h : r x y) :
    (PresentedGroup.of x : GroupOf r) * PresentedGroup.of y =
      PresentedGroup.of y * PresentedGroup.of x := by
  have := PresentedGroup.one_of_mem (rels := relations r)
    (x := (FreeGroup.of x * FreeGroup.of y) * (FreeGroup.of y * FreeGroup.of x)⁻¹) ⟨x, y, h, rfl⟩
  rw [map_mul, map_inv, map_mul, map_mul, mul_inv_eq_one] at this
  exact this

lemma letter_comm (x y : X) (h : r x y) : letter r x * letter r y = letter r y * letter r x :=
  Subtype.ext (by simpa [letter] using of_comm r h)

lemma degree_of (x : X) : degree r (PresentedGroup.of x) = Multiplicative.ofAdd 1 := by
  simp [degree, PresentedGroup.toGroup.of]

lemma degree_nonneg' (g : GroupOf r) (hg : g ∈ positive r) : 0 ≤ Multiplicative.toAdd (degree r g) := by
  induction hg using Submonoid.closure_induction with
  | mem x hx => obtain ⟨y, rfl⟩ := hx; simp [degree_of]
  | one => simp
  | mul a b _ _ ha hb => rw [map_mul, toAdd_mul]; omega

lemma degree_nonneg (u : positive r) : 0 ≤ Multiplicative.toAdd (degree r u.1) :=
  degree_nonneg' r u.1 u.2

noncomputable def dgP : positive r →* Multiplicative ℕ where
  toFun u := Multiplicative.ofAdd (Multiplicative.toAdd (degree r u.1)).toNat
  map_one' := by simp
  map_mul' := by
    intro u v
    rw [Submonoid.coe_mul, map_mul, toAdd_mul, Int.toNat_add (degree_nonneg r u) (degree_nonneg r v),
      ofAdd_add]

lemma dgP_eq (u : positive r) :
    ((Multiplicative.toAdd (dgP r u) : ℕ) : ℤ) = Multiplicative.toAdd (degree r u.1) := by
  simp only [dgP, MonoidHom.coe_mk, OneHom.coe_mk, toAdd_ofAdd]
  exact Int.toNat_of_nonneg (degree_nonneg r u)

lemma dgP_letter (x : X) : dgP r (letter r x) = Multiplicative.ofAdd 1 := by
  simp [dgP, letter, degree_of]

lemma eq_one_of_degree (g : GroupOf r) (hg : g ∈ positive r) :
    Multiplicative.toAdd (degree r g) = 0 → g = 1 := by
  induction hg using Submonoid.closure_induction with
  | mem x hx => obtain ⟨y, rfl⟩ := hx; simp [degree_of]
  | one => simp
  | mul a b ha' hb' ha hb =>
    intro h
    have h1 := degree_nonneg' r a ha'
    have h2 := degree_nonneg' r b hb'
    rw [map_mul, toAdd_mul] at h
    rw [ha (by omega), hb (by omega), one_mul]

lemma eq_one_of_dgP (u : positive r) (h : Multiplicative.toAdd (dgP r u) = 0) : u = 1 := by
  have := dgP_eq r u
  rw [h] at this
  exact Subtype.ext (eq_one_of_degree r u.1 u.2 (by omega))

end Pos

/-! ## The trace monoid and injectivity -/
section Trace
variable {X : Type*} (r : X → X → Prop)

def relT : FreeMonoid X → FreeMonoid X → Prop := fun a b =>
  ∃ x y, r x y ∧ a = FreeMonoid.of x * FreeMonoid.of y ∧ b = FreeMonoid.of y * FreeMonoid.of x

abbrev TT := PresentedMonoid (relT r)

def dgT : TT r →* Multiplicative ℕ :=
  PresentedMonoid.lift (fun _ => Multiplicative.ofAdd 1) (by
    rintro _ _ ⟨x, y, _, rfl, rfl⟩
    simp only [map_mul, FreeMonoid.lift_eval_of])

def ιT : TT r →* positive r := PresentedMonoid.lift (letter r) (by
    rintro _ _ ⟨x, y, h, rfl, rfl⟩
    simp only [map_mul, FreeMonoid.lift_eval_of]
    exact letter_comm r x y h)

lemma ofT_comm (x y : X) (h : r x y) :
    PresentedMonoid.of (relT r) x * PresentedMonoid.of (relT r) y =
      PresentedMonoid.of (relT r) y * PresentedMonoid.of (relT r) x := by
  show PresentedMonoid.mk _ (FreeMonoid.of x) * PresentedMonoid.mk _ (FreeMonoid.of y) =
    PresentedMonoid.mk _ (FreeMonoid.of y) * PresentedMonoid.mk _ (FreeMonoid.of x)
  rw [← map_mul, ← map_mul]
  exact PresentedMonoid.mk_eq_mk_of_rel ⟨x, y, h, rfl, rfl⟩

lemma dgT_of (x : X) : dgT r (PresentedMonoid.of (relT r) x) = Multiplicative.ofAdd 1 :=
  PresentedMonoid.lift_of _ _

/-- word to trace -/
def tw (w : List X) : TT r := (w.map (PresentedMonoid.of (relT r))).prod

lemma tw_cons (x : X) (w : List X) :
    tw r (x :: w) = PresentedMonoid.of (relT r) x * tw r w := by
  simp [tw]

lemma tw_surj (t : TT r) : ∃ w, tw r w = t := by
  have ht : t ∈ Submonoid.closure (Set.range (PresentedMonoid.of (relT r))) := by
    rw [PresentedMonoid.closure_range_of]; trivial
  induction ht using Submonoid.closure_induction with
  | mem x hx =>
    obtain ⟨y, rfl⟩ := hx
    exact ⟨[y], by simp [tw]⟩
  | one => exact ⟨[], by simp [tw]⟩
  | mul a b _ _ ha hb =>
    obtain ⟨w1, rfl⟩ := ha
    obtain ⟨w2, rfl⟩ := hb
    exact ⟨w1 ++ w2, by simp [tw]⟩

lemma dgT_tw (w : List X) : Multiplicative.toAdd (dgT r (tw r w)) = w.length := by
  induction w with
  | nil => simp [tw]
  | cons x w ih =>
    rw [tw_cons, map_mul, toAdd_mul, ih, dgT_of]
    simp; omega

lemma ιT_tw_coe (x : X) (w : List X) :
    ((ιT r (tw r (x :: w)) : positive r) : GroupOf r) =
      PresentedGroup.of x * ((ιT r (tw r w) : positive r) : GroupOf r) := by
  rw [tw_cons, map_mul, Submonoid.coe_mul]
  rfl

lemma degree_tw (w : List X) :
    Multiplicative.toAdd (degree r ((ιT r (tw r w) : positive r) : GroupOf r)) = w.length := by
  induction w with
  | nil => simp [tw]
  | cons x w ih =>
    rw [ιT_tw_coe, map_mul, toAdd_mul, ih, degree_of]
    simp; omega

/-- product of `1 + [x]` over a word, in `ℤ[TT r]` -/
noncomputable def prodT (w : List X) : MonoidAlgebra ℤ (TT r) :=
  (w.map fun x => 1 + single (PresentedMonoid.of (relT r) x) 1).prod

open Classical in
lemma prodT_top (w : List X) : ∀ t : TT r, w.length ≤ Multiplicative.toAdd (dgT r t) →
    (prodT r w).coeff t = if t = tw r w then 1 else 0 := by
  classical
  induction w with
  | nil =>
    intro t _
    simp only [prodT, List.map_nil, List.prod_nil, MonoidAlgebra.one_def, tw]
    rw [coeff_single, Finsupp.single_apply]
    simp [eq_comm]
  | cons x w ih =>
    intro t ht
    simp only [List.length_cons] at ht
    have hp : prodT r (x :: w) = prodT r w +
        single (PresentedMonoid.of (relT r) x) 1 * prodT r w := by
      simp [prodT, add_mul]
    rw [hp, coeff_add, Finsupp.add_apply, ih t (by omega)]
    have hne : t ≠ tw r w := by
      rintro rfl; rw [dgT_tw] at ht; omega
    rw [if_neg hne, zero_add, coeff_mul, coeff_single, Finsupp.sum_single_index (by simp)]
    rw [Finsupp.sum_eq_single (tw r w)]
    · simp only [one_mul, tw_cons]
      rw [ih _ (by rw [dgT_tw])]
      by_cases h : PresentedMonoid.of (relT r) x * tw r w = t
      · simp [h]
      · simp [h, Ne.symm h]
    · intro b _ hb
      split_ifs with h
      · rw [one_mul, ih b ?_, if_neg hb]
        rw [← h, map_mul, toAdd_mul, dgT_of] at ht
        simp at ht; omega
      · rfl
    · intro _; simp

lemma magnusT_tw (N : ℕ) (w : List X) :
    magnus (dgT r) ℤ r (PresentedMonoid.of (relT r)) (ofT_comm r) (dgT_of r) N
      (MonoidAlgebra.of ℤ _ ((ιT r (tw r w) : positive r) : GroupOf r)) =
      Ideal.Quotient.mk _ (prodT r w) := by
  induction w with
  | nil =>
    rw [show tw r [] = 1 from rfl, map_one, OneMemClass.coe_one, map_one, map_one]
    simp [prodT]
  | cons x w ih =>
    rw [ιT_tw_coe, map_mul, map_mul, ih, magnus_of]
    simp [prodT, map_mul]

lemma ιT_injective : Function.Injective (ιT r) := by
  intro t t' h
  obtain ⟨w, rfl⟩ := tw_surj r t
  obtain ⟨w', rfl⟩ := tw_surj r t'
  have hlen : w.length = w'.length := by
    have := congrArg (fun u : positive r => Multiplicative.toAdd (degree r (u : GroupOf r))) h
    simp only [degree_tw] at this
    exact_mod_cast this
  have hm := congrArg (fun u : positive r =>
    magnus (dgT r) ℤ r (PresentedMonoid.of (relT r)) (ofT_comm r) (dgT_of r) (w.length + 1)
      (MonoidAlgebra.of ℤ _ (u : GroupOf r))) h
  simp only [magnusT_tw] at hm
  rw [Ideal.Quotient.eq, mem_Jd] at hm
  have := hm (tw r w) (by rw [dgT_tw]; omega)
  rw [coeff_sub, Finsupp.sub_apply, prodT_top r w _ (by rw [dgT_tw]), prodT_top r w' _ (by rw [dgT_tw]; omega)] at this
  by_contra hne
  rw [if_pos rfl, if_neg hne] at this
  simp at this

lemma ιT_surjective : Function.Surjective (ιT r) := by
  rintro ⟨u, hu⟩
  suffices ∃ t, ((ιT r t : positive r) : GroupOf r) = u by
    obtain ⟨t, ht⟩ := this; exact ⟨t, Subtype.ext ht⟩
  induction hu using Submonoid.closure_induction with
  | mem x hx =>
    obtain ⟨y, rfl⟩ := hx
    exact ⟨PresentedMonoid.of _ y, by simp [ιT, PresentedMonoid.lift_of]; rfl⟩
  | one => exact ⟨1, by simp⟩
  | mul a b _ _ ha hb =>
    obtain ⟨t1, h1⟩ := ha
    obtain ⟨t2, h2⟩ := hb
    exact ⟨t1 * t2, by rw [map_mul, Submonoid.coe_mul, h1, h2]⟩

noncomputable def eT : TT r ≃* positive r := MulEquiv.ofBijective (ιT r) ⟨ιT_injective r, ιT_surjective r⟩

end Trace

/-! ## phi -/
section Phi
variable (K : Type*) [CommRing K] {X : Type*} (r : X → X → Prop)

noncomputable abbrev Δ : Ideal (MonoidAlgebra K (GroupOf r)) := RingHom.ker (augmentation K r).toRingHom

noncomputable def hT : TT r →* MonoidAlgebra K (GroupOf r) :=
  PresentedMonoid.lift (fun x => MonoidAlgebra.of K _ (PresentedGroup.of x) - 1) (by
    rintro _ _ ⟨x, y, h, rfl, rfl⟩
    simp only [map_mul, FreeMonoid.lift_eval_of, sub_mul, mul_sub, one_mul, mul_one]
    rw [← map_mul, ← map_mul, of_comm r h]
    abel)

noncomputable def phiP : MonoidAlgebra K (positive r) →ₐ[K] MonoidAlgebra K (GroupOf r) :=
  MonoidAlgebra.lift K _ _ ((hT K r).comp (eT r).symm.toMonoidHom)

lemma hT_of (x : X) : hT K r (PresentedMonoid.of _ x) = MonoidAlgebra.of K _ (PresentedGroup.of x) - 1 := rfl

omit K in
lemma dgP_ιT (t : TT r) : dgP r (ιT r t) = dgT r t := by
  have : (dgP r).comp (ιT r) = dgT r := by
    apply PresentedMonoid.ext
    intro x
    simp [ιT, dgT, dgP_letter]
  exact DFunLike.congr_fun this t

omit K in
lemma eT_symm_letter (x : X) : (eT r).symm (letter r x) = PresentedMonoid.of _ x := by
  rw [MulEquiv.symm_apply_eq]; rfl

lemma mul_mem_pow_succ {a b : MonoidAlgebra K (GroupOf r)} {k : ℕ} (ha : a ∈ Δ K r) (hb : b ∈ Δ K r ^ k) :
    a * b ∈ Δ K r ^ (1 + k) := by
  rcases Nat.eq_zero_or_pos k with rfl | hk
  · rw [Nat.add_zero, Submodule.pow_one]
    exact Ideal.IsTwoSided.mul_mem_of_left b ha
  · rw [Submodule.pow_add _ (by omega), Submodule.pow_one]
    exact Submodule.mul_mem_mul ha hb

lemma hT_mem (t : TT r) : hT K r t ∈ Δ K r ^ (Multiplicative.toAdd (dgT r t)) := by
  induction t using PresentedMonoid.inductionOn with
  | h a =>
    induction a using FreeMonoid.inductionOn' with
    | one =>
      simp only [map_one, toAdd_one]
      rw [Submodule.pow_zero]
      exact Submodule.one_le.mp le_rfl
    | of_mul x xs ih =>
      rw [map_mul (PresentedMonoid.mk _), map_mul (hT K r), map_mul (dgT r), toAdd_mul]
      apply mul_mem_pow_succ K r _ ih
      have : (PresentedMonoid.mk (relT r)) (FreeMonoid.of x) = PresentedMonoid.of _ x := rfl
      rw [this, hT_of]
      simp [RingHom.mem_ker, augmentation]

lemma phiP_J (N : ℕ) : Jd (dgP r) K N ≤ Ideal.comap (phiP K r).toRingHom (Δ K r ^ N) := by
  intro p hp
  rw [Ideal.mem_comap, ← sum_coeff_single p]
  simp only [AlgHom.toRingHom_eq_coe, RingHom.coe_coe, Finsupp.sum, map_sum]
  apply Ideal.sum_mem
  intro u hu
  have hdeg : N ≤ Multiplicative.toAdd (dgP r u) := by
    by_contra hlt
    exact (Finsupp.mem_support_iff.1 hu) (hp u (by omega))
  rw [phiP, MonoidAlgebra.lift_single, Algebra.smul_def]
  apply Ideal.mul_mem_left
  have h1 := hT_mem K r ((eT r).symm u)
  have h2 : dgT r ((eT r).symm u) = dgP r u := by
    rw [← dgP_ιT]; congr 1; exact (eT r).apply_symm_apply u
  rw [h2] at h1
  exact Ideal.pow_le_pow_right hdeg h1

noncomputable def magnusP (N : ℕ) := magnus (dgP r) K r (letter r) (letter_comm r) (dgP_letter r) N

noncomputable def phiBar (N : ℕ) : Qt (dgP r) K N →+* MonoidAlgebra K (GroupOf r) ⧸ (Δ K r ^ N) :=
  Ideal.quotientMap _ (phiP K r).toRingHom (phiP_J K r N)

lemma phiBar_magnus (N : ℕ) (h : MonoidAlgebra K (GroupOf r)) :
    phiBar K r N (magnusP K r N h) = Ideal.Quotient.mk _ h := by
  have : (phiBar K r N).comp (magnusP K r N).toRingHom = Ideal.Quotient.mk _ := by
    apply MonoidAlgebra.ringHom_ext
    · intro c
      show phiBar K r N (magnusP K r N (algebraMap K _ c)) = Ideal.Quotient.mk _ (algebraMap K _ c)
      rw [AlgHom.commutes]
      show Ideal.Quotient.mk _ (phiP K r (algebraMap K _ c)) = _
      rw [AlgHom.commutes]
    · intro g
      have := presented_hom_ext
        (f := ((phiBar K r N).comp (magnusP K r N).toRingHom).toMonoidHom.comp (MonoidAlgebra.of K _))
        (g := (Ideal.Quotient.mk (Δ K r ^ N)).toMonoidHom.comp (MonoidAlgebra.of K _)) (by
          intro x
          simp only [MonoidHom.coe_comp, Function.comp_apply, RingHom.toMonoidHom_eq_coe,
            MonoidHom.coe_coe, RingHom.comp_apply, AlgHom.toRingHom_eq_coe, RingHom.coe_coe]
          rw [magnusP, magnus_of, phiBar, Ideal.quotientMap_mk]
          congr 1
          simp [phiP, MonoidAlgebra.lift_single, eT_symm_letter, hT_of])
      exact DFunLike.congr_fun this g
  exact DFunLike.congr_fun this h

open Classical in
noncomputable def chi : positive r →* K where
  toFun u := if u = 1 then 1 else 0
  map_one' := by simp
  map_mul' u v := by
    by_cases hu : u = 1
    · simp [hu]
    by_cases hv : v = 1
    · simp [hv]
    have : u * v ≠ 1 := by
      intro h
      have h2 := congrArg (fun z => Multiplicative.toAdd (dgP r z)) h
      simp only [map_mul, toAdd_mul, map_one, toAdd_one] at h2
      exact hu (eq_one_of_dgP r u (by omega))
    simp [hu, hv, this]

noncomputable def c0 : MonoidAlgebra K (positive r) →ₐ[K] K := MonoidAlgebra.lift K K _ (chi K r)

lemma c0_apply (p : MonoidAlgebra K (positive r)) : c0 K r p = p.coeff 1 := by
  classical
  induction p using MonoidAlgebra.induction_linear with
  | zero => simp
  | add p q hp hq => simp [hp, hq]
  | single u c =>
    simp only [c0, lift_single, chi, MonoidHom.coe_mk, OneHom.coe_mk, coeff_single,
      Finsupp.single_apply, smul_eq_mul]
    by_cases h : u = 1 <;> simp [h]

lemma magnus_coeff_one (N : ℕ) (hN : 0 < N) (h : MonoidAlgebra K (GroupOf r))
    (p : MonoidAlgebra K (positive r)) (hp : magnusP K r N h = Ideal.Quotient.mk _ p) :
    p.coeff 1 = augmentation K r h := by
  let c0bar : Qt (dgP r) K N →+* K := Ideal.Quotient.lift (Jd (dgP r) K N) (c0 K r).toRingHom
    (fun a ha => by
      show c0 K r a = 0
      rw [c0_apply]; exact ha 1 (by simpa using hN))
  have key : c0bar.comp (magnusP K r N).toRingHom = (augmentation K r).toRingHom := by
    apply MonoidAlgebra.ringHom_ext
    · intro c
      show c0bar (magnusP K r N (algebraMap K _ c)) = augmentation K r (algebraMap K _ c)
      rw [AlgHom.commutes, AlgHom.commutes]
      show c0 K r (algebraMap K _ c) = _
      rw [AlgHom.commutes]
    · intro g
      have := presented_hom_ext
        (f := (c0bar.comp (magnusP K r N).toRingHom).toMonoidHom.comp (MonoidAlgebra.of K _))
        (g := ((augmentation K r).toRingHom).toMonoidHom.comp (MonoidAlgebra.of K _)) (by
          intro x
          simp only [MonoidHom.coe_comp, Function.comp_apply, RingHom.toMonoidHom_eq_coe,
            MonoidHom.coe_coe, RingHom.comp_apply, AlgHom.toRingHom_eq_coe, RingHom.coe_coe]
          rw [magnusP, magnus_of]
          show c0 K r _ = _
          rw [c0_apply]
          have hl : letter r x ≠ 1 := by
            intro e
            have := congrArg (fun z => Multiplicative.toAdd (dgP r z)) e
            simp [dgP_letter] at this
          simp [augmentation, coeff_single, hl, coeff_one_one])
      exact DFunLike.congr_fun this g
  have e2 := DFunLike.congr_fun key h
  rw [← c0_apply]
  show c0bar (Ideal.Quotient.mk _ p) = _
  rw [← hp]
  exact e2

lemma magnus_pow (N k : ℕ) (h : MonoidAlgebra K (GroupOf r)) (hh : h ∈ Δ K r ^ k) :
    ∃ p ∈ Jd (dgP r) K k, magnusP K r N h = Ideal.Quotient.mk _ p := by
  induction k generalizing h with
  | zero =>
    obtain ⟨p, hp⟩ := Ideal.Quotient.mk_surjective (magnusP K r N h)
    exact ⟨p, fun a ha => absurd ha (Nat.not_lt_zero _), hp.symm⟩
  | succ k ih =>
    rw [Submodule.pow_succ] at hh
    refine Submodule.mul_induction_on hh ?_ ?_
    · intro m hm d hd
      obtain ⟨p, hpJ, hp⟩ := ih m hm
      have hq : ∃ q ∈ Jd (dgP r) K 1, magnusP K r N d = Ideal.Quotient.mk _ q := by
        obtain ⟨q, hq⟩ := Ideal.Quotient.mk_surjective (magnusP K r N d)
        rcases Nat.eq_zero_or_pos N with hN | hN
        · subst hN
          refine ⟨0, fun a ha => by simp, ?_⟩
          rw [← hq]
          exact Ideal.Quotient.eq.2 (fun a ha => absurd ha (Nat.not_lt_zero _))
        · refine ⟨q, ?_, hq.symm⟩
          intro a ha
          have ha1 : a = 1 := eq_one_of_dgP r a (by omega)
          subst ha1
          rw [magnus_coeff_one K r N hN d q hq.symm]
          exact hd
      obtain ⟨q, hqJ, hq⟩ := hq
      exact ⟨p * q, mul_mem_Jd _ K hpJ hqJ, by rw [map_mul, hp, hq, map_mul]⟩
    · rintro x y ⟨p, hpJ, hp⟩ ⟨q, hqJ, hq⟩
      exact ⟨p + q, add_mem hpJ hqJ, by rw [map_add, hp, hq, map_add]⟩

end Phi

/-! ## Fox calculus and the link -/
section Fox
open Classical
variable (K : Type*) [CommRing K] {X : Type*} (r : X → X → Prop)

lemma foxWord_nil (y : X) : foxWord K y [] = 0 := rfl

lemma foxWord_cons_true (y x : X) (L : List (X × Bool)) :
    foxWord K y ((x, true) :: L) =
      (if x = y then 1 else 0) + MonoidAlgebra.of K _ (FreeGroup.of x) * foxWord K y L := by
  classical
  simp only [foxWord]
  split_ifs <;> rfl

lemma foxWord_cons_false (y x : X) (L : List (X × Bool)) :
    foxWord K y ((x, false) :: L) =
      (if x = y then -MonoidAlgebra.of K _ (FreeGroup.of x)⁻¹ else 0) +
        MonoidAlgebra.of K _ (FreeGroup.of x)⁻¹ * foxWord K y L := by
  classical
  have h : (FreeGroup.mk [(x, false)] : FreeGroup X) = (FreeGroup.of x)⁻¹ := by
    rw [FreeGroup.of, FreeGroup.inv_mk]; rfl
  simp only [foxWord, h]
  split_ifs <;> first | rfl | contradiction

lemma foxWord_append (y : X) (L1 L2 : List (X × Bool)) :
    foxWord K y (L1 ++ L2) =
      foxWord K y L1 + MonoidAlgebra.of K _ (FreeGroup.mk L1) * foxWord K y L2 := by
  induction L1 with
  | nil =>
    rw [List.nil_append, foxWord_nil, zero_add, show (FreeGroup.mk [] : FreeGroup X) = 1 from rfl,
      map_one, one_mul]
  | cons a L1 ih =>
    obtain ⟨x, b⟩ := a
    have hm : (FreeGroup.mk ((x, b) :: L1) : FreeGroup X) =
        FreeGroup.mk [(x, b)] * FreeGroup.mk L1 := by rw [FreeGroup.mul_mk]; rfl
    cases b
    · have h : (FreeGroup.mk [(x, false)] : FreeGroup X) = (FreeGroup.of x)⁻¹ := by
        rw [FreeGroup.of, FreeGroup.inv_mk]; rfl
      rw [List.cons_append, foxWord_cons_false, foxWord_cons_false, ih, hm, h, map_mul]
      noncomm_ring
    · rw [List.cons_append, foxWord_cons_true, foxWord_cons_true, ih, hm, map_mul,
        show (FreeGroup.mk [(x, true)] : FreeGroup X) = FreeGroup.of x from rfl]
      noncomm_ring

lemma foxWord_pair (y x : X) (b : Bool) (L : List (X × Bool)) :
    foxWord K y ((x, b) :: (x, !b) :: L) = foxWord K y L := by
  have hinv : MonoidAlgebra.of K (FreeGroup X) (FreeGroup.of x) *
      MonoidAlgebra.of K _ (FreeGroup.of x)⁻¹ = 1 := by rw [← map_mul, mul_inv_cancel, map_one]
  have hinv' : MonoidAlgebra.of K (FreeGroup X) (FreeGroup.of x)⁻¹ *
      MonoidAlgebra.of K _ (FreeGroup.of x) = 1 := by rw [← map_mul, inv_mul_cancel, map_one]
  cases b
  · simp only [Bool.not_false, foxWord_cons_false, foxWord_cons_true]
    split_ifs
    · rw [mul_add, ← mul_assoc, hinv', one_mul, mul_one]; abel
    · rw [zero_add, zero_add, ← mul_assoc, hinv', one_mul]
  · simp only [Bool.not_true, foxWord_cons_false, foxWord_cons_true]
    split_ifs
    · rw [mul_add, ← mul_assoc, hinv, one_mul, mul_neg, hinv]; abel
    · rw [zero_add, zero_add, ← mul_assoc, hinv, one_mul]

lemma foxWord_step (y : X) {L L' : List (X × Bool)} (h : FreeGroup.Red.Step L L') :
    foxWord K y L = foxWord K y L' := by
  cases h with
  | not => rw [foxWord_append, foxWord_append, foxWord_pair]

lemma foxWord_red (y : X) {L L' : List (X × Bool)} (h : FreeGroup.Red L L') :
    foxWord K y L = foxWord K y L' := by
  induction h with
  | refl => rfl
  | tail _ hs ih => rw [ih, foxWord_step K y hs]

lemma foxWord_mul (y : X) (g h : FreeGroup X) :
    foxWord K y (g * h).toWord =
      foxWord K y g.toWord + MonoidAlgebra.of K _ g * foxWord K y h.toWord := by
  rw [FreeGroup.toWord_mul, ← foxWord_red K y FreeGroup.reduce.red, foxWord_append,
    FreeGroup.mk_toWord]

lemma foxDeriv_single (y : X) (g : FreeGroup X) (c : K) :
    foxDeriv K y (single g c) = c • foxWord K y g.toWord := by
  simp [foxDeriv, coeff_single, Finsupp.sum_single_index]

lemma foxDeriv_add (y : X) (f g : MonoidAlgebra K (FreeGroup X)) :
    foxDeriv K y (f + g) = foxDeriv K y f + foxDeriv K y g := by
  simp only [foxDeriv, coeff_add]
  exact Finsupp.sum_add_index' (fun _ => zero_smul _ _) (fun _ _ _ => add_smul _ _ _)

lemma foxDeriv_smul (y : X) (c : K) (f : MonoidAlgebra K (FreeGroup X)) :
    foxDeriv K y (c • f) = c • foxDeriv K y f := by
  simp only [foxDeriv, coeff_smul]
  rw [Finsupp.sum_smul_index (h := fun (g : FreeGroup X) (c : K) => c • foxWord K y g.toWord)
    (fun _ => zero_smul _ _), Finsupp.smul_sum]
  simp [mul_smul]

lemma foxDeriv_zero (y : X) : foxDeriv K y 0 = 0 := by
  simp [foxDeriv]



lemma of_eq_single {M : Type*} [Monoid M] (m : M) : MonoidAlgebra.of K M m = single m 1 := rfl

lemma eps_single (g : FreeGroup X) (c : K) :
    augmentation K r (forward K r (single g c)) = c := by
  simp [forward, augmentation, MonoidAlgebra.lift_single]

lemma eps_of (g : FreeGroup X) :
    augmentation K r (forward K r (MonoidAlgebra.of K _ g)) = 1 := by
  rw [of_eq_single, eps_single]

lemma foxDeriv_of (y x : X) :
    foxDeriv K y (MonoidAlgebra.of K _ (FreeGroup.of x)) = if x = y then 1 else 0 := by
  rw [of_eq_single, foxDeriv_single, FreeGroup.toWord_of, foxWord_cons_true, foxWord_nil, mul_zero,
    add_zero, one_smul]

lemma foxDeriv_one (y : X) : foxDeriv K y (1 : MonoidAlgebra K (FreeGroup X)) = 0 := by
  rw [one_def, foxDeriv_single, FreeGroup.toWord_one, foxWord_nil, smul_zero]

lemma foxDeriv_of_mul (y x : X) (k : MonoidAlgebra K (FreeGroup X)) :
    foxDeriv K y (MonoidAlgebra.of K _ (FreeGroup.of x) * k) =
      augmentation K r (forward K r k) • foxDeriv K y (MonoidAlgebra.of K _ (FreeGroup.of x)) +
        MonoidAlgebra.of K _ (FreeGroup.of x) * foxDeriv K y k := by
  induction k using MonoidAlgebra.induction_linear with
  | zero => simp [foxDeriv_zero]
  | add a b ha hb =>
    rw [mul_add, foxDeriv_add, ha, hb, foxDeriv_add, map_add, map_add, add_smul, mul_add]; abel
  | single g c =>
    rw [of_eq_single, single_mul_single, one_mul, foxDeriv_single, foxDeriv_single, foxDeriv_single,
      foxWord_mul, eps_single, one_smul, smul_add, ← of_eq_single, mul_smul_comm]

lemma foxIter_append_single (w : List X) (y : X) (f : MonoidAlgebra K (FreeGroup X)) :
    foxIter K (w ++ [y]) f = foxIter K w (foxDeriv K y f) := by
  simp [foxIter, List.foldr_append]

lemma foxIter_add (w : List X) (f g : MonoidAlgebra K (FreeGroup X)) :
    foxIter K w (f + g) = foxIter K w f + foxIter K w g := by
  induction w with
  | nil => rfl
  | cons y w ih => simp only [foxIter, List.foldr_cons] at ih ⊢; rw [ih, foxDeriv_add]

lemma foxIter_smul (w : List X) (c : K) (f : MonoidAlgebra K (FreeGroup X)) :
    foxIter K w (c • f) = c • foxIter K w f := by
  induction w with
  | nil => rfl
  | cons y w ih => simp only [foxIter, List.foldr_cons] at ih ⊢; rw [ih, foxDeriv_smul]

lemma foxIter_zero (w : List X) : foxIter K w (0 : MonoidAlgebra K (FreeGroup X)) = 0 := by
  induction w with
  | nil => rfl
  | cons y w ih => simp only [foxIter, List.foldr_cons] at ih ⊢; rw [ih, foxDeriv_zero]

lemma foxIter_one (w : List X) :
    foxIter K w (1 : MonoidAlgebra K (FreeGroup X)) = if w = [] then 1 else 0 := by
  induction w with
  | nil => rfl
  | cons y w ih =>
    simp only [foxIter, List.foldr_cons] at ih ⊢
    rw [ih]; by_cases h : w = [] <;> simp [h, foxDeriv_one, foxDeriv_zero]

/-- `headTerm x F w = F w'` if `w = x :: w'`, else `0`. -/
noncomputable def headTerm (x : X) (F : List X → K) : List X → K
  | [] => 0
  | y :: w' => if y = x then F w' else 0

lemma E_of_mul (x : X) (w : List X) (k : MonoidAlgebra K (FreeGroup X)) :
    augmentation K r (forward K r (foxIter K w (MonoidAlgebra.of K _ (FreeGroup.of x) * k))) =
      augmentation K r (forward K r (foxIter K w k)) +
        headTerm K x (fun v => augmentation K r (forward K r (foxIter K v k))) w := by
  induction w using List.reverseRecOn generalizing k with
  | nil =>
    simp only [foxIter, List.foldr_nil, map_mul, eps_of, one_mul, headTerm, add_zero]
  | append_singleton w y ih =>
    rw [foxIter_append_single, foxDeriv_of_mul K r, foxIter_add, foxIter_smul, map_add, map_add,
      map_smul, map_smul, ih, foxIter_append_single, foxDeriv_of]
    cases w with
    | nil =>
      simp only [foxIter, List.foldr_nil, headTerm, List.nil_append]
      by_cases h : x = y
      · subst h; simp [add_comm]
      · simp [h, Ne.symm h]
    | cons z w' =>
      have h0 : foxIter K (z :: w') (if x = y then (1 : MonoidAlgebra K (FreeGroup X)) else 0) = 0 := by
        split_ifs
        · rw [foxIter_one]; simp
        · exact foxIter_zero K _
      rw [h0]
      simp only [headTerm, List.cons_append, map_zero, smul_zero, zero_add]
      split_ifs
      · rw [foxIter_append_single]
      · rfl


lemma pw_nil : positiveWord r ([] : List X) = 1 := rfl

lemma pw_cons (x : X) (w : List X) :
    positiveWord r (x :: w) = letter r x * positiveWord r w := by
  simp [positiveWord]

noncomputable def cntG (y : X) : GroupOf r →* Multiplicative ℤ :=
  PresentedGroup.toGroup (f := fun x => if x = y then Multiplicative.ofAdd 1 else 1) (by
    rintro _ ⟨a, b, _, rfl⟩
    simp only [map_mul, map_inv, FreeGroup.lift_apply_of]
    exact mul_inv_eq_one.2 (mul_comm _ _))

lemma cnt_pw (y : X) (w : List X) :
    Multiplicative.toAdd (cntG r y (positiveWord r w : GroupOf r)) = (w.count y : ℤ) := by
  induction w with
  | nil => simp [pw_nil]
  | cons x w ih =>
    rw [pw_cons, Submonoid.coe_mul, map_mul, toAdd_mul, ih, List.count_cons]
    simp only [letter, cntG, PresentedGroup.toGroup.of]
    by_cases h : x = y
    · subst h; simp; ring
    · simp [h]

lemma fiber_finite (u : positive r) : Set.Finite {w : List X | positiveWord r w = u} := by
  by_cases h : ∃ w0, positiveWord r w0 = u
  · obtain ⟨w0, hw0⟩ := h
    apply (List.finite_toSet w0.permutations).subset
    intro w hw
    simp only [Set.mem_ofPred_eq] at hw
    show w ∈ {x | x ∈ w0.permutations}
    simp only [List.mem_permutations]
    show List.Perm w w0
    rw [List.perm_iff_count]
    intro y
    have h1 := cnt_pw r y w
    have h2 := cnt_pw r y w0
    rw [hw, ← hw0] at h1
    rw [h1] at h2
    exact_mod_cast h2
  · convert Set.finite_empty
    ext w; simp only [Set.mem_ofPred_eq, Set.mem_empty_iff_false, iff_false]
    exact fun hw => h ⟨w, hw⟩

instance fiber_fin (u : positive r) : Finite {w : List X // positiveWord r w = u} :=
  (fiber_finite r u).to_subtype

lemma gF_def (f : MonoidAlgebra K (FreeGroup X)) (u : positive r) :
    groupedFox K r f u = ∑ᶠ w : {w : List X // positiveWord r w = u},
      augmentation K r (forward K r (foxIter K w.1 f)) := rfl

lemma gF_add (f g : MonoidAlgebra K (FreeGroup X)) (u : positive r) :
    groupedFox K r (f + g) u = groupedFox K r f u + groupedFox K r g u := by
  simp only [gF_def, foxIter_add, map_add]
  exact finsum_add_distrib (Set.toFinite _) (Set.toFinite _)

lemma gF_smul (c : K) (f : MonoidAlgebra K (FreeGroup X)) (u : positive r) :
    groupedFox K r (c • f) u = c * groupedFox K r f u := by
  simp only [gF_def, foxIter_smul, map_smul, smul_eq_mul]
  exact (mul_finsum' _ _ (Set.toFinite _)).symm

lemma gF_one (u : positive r) :
    groupedFox K r 1 u = if u = 1 then 1 else 0 := by
  simp only [gF_def, foxIter_one]
  split_ifs with hu
  · subst hu
    rw [finsum_eq_single _ (⟨[], pw_nil r⟩ : {w : List X // positiveWord r w = 1})]
    · simp
    · intro w hw
      have : w.1 ≠ [] := fun h => hw (Subtype.ext h)
      simp [this]
  · apply finsum_eq_zero_of_forall_eq_zero
    intro w
    have : w.1 ≠ [] := by
      intro h; apply hu; rw [← w.2, h, pw_nil]
    simp [this]

lemma gF_of_mul (x : X) (k : MonoidAlgebra K (FreeGroup X)) (u : positive r) :
    groupedFox K r (MonoidAlgebra.of K _ (FreeGroup.of x) * k) u = groupedFox K r k u +
      ∑ᶠ w : {w : List X // positiveWord r w = u},
        headTerm K x (fun v => augmentation K r (forward K r (foxIter K v k))) w.1 := by
  simp only [gF_def, E_of_mul]
  exact finsum_add_distrib (Set.toFinite _) (Set.toFinite _)

lemma letter_cancel (x : X) {v v' : positive r} (h : letter r x * v = letter r x * v') : v = v' := by
  apply Subtype.ext
  have := congrArg Subtype.val h
  simpa using this

lemma headsum_some (x : X) (k : MonoidAlgebra K (FreeGroup X)) (u v : positive r)
    (huv : letter r x * v = u) :
    ∑ᶠ w : {w : List X // positiveWord r w = u},
        headTerm K x (fun v => augmentation K r (forward K r (foxIter K v k))) w.1 =
      groupedFox K r k v := by
  have := Fintype.ofFinite {w : List X // positiveWord r w = u}
  have := Fintype.ofFinite {w : List X // positiveWord r w = v}
  rw [gF_def, finsum_eq_sum_of_fintype, finsum_eq_sum_of_fintype]
  symm
  apply Fintype.sum_of_injective
    (fun w' : {w : List X // positiveWord r w = v} =>
      (⟨x :: w'.1, by rw [pw_cons, w'.2, huv]⟩ : {w : List X // positiveWord r w = u}))
  · intro a b hab
    apply Subtype.ext
    have := congrArg Subtype.val hab
    simpa using this
  · intro w hw
    obtain ⟨w, hwu⟩ := w
    cases w with
    | nil => simp [headTerm]
    | cons y w' =>
      simp only [headTerm]
      split_ifs with hy
      · exfalso; apply hw
        subst hy
        refine ⟨⟨w', ?_⟩, rfl⟩
        apply letter_cancel r y
        rw [← pw_cons, hwu, huv]
      · rfl
  · intro w'
    simp [headTerm]

lemma headsum_none (x : X) (k : MonoidAlgebra K (FreeGroup X)) (u : positive r)
    (hu : ∀ v, letter r x * v ≠ u) :
    ∑ᶠ w : {w : List X // positiveWord r w = u},
        headTerm K x (fun v => augmentation K r (forward K r (foxIter K v k))) w.1 = 0 := by
  apply finsum_eq_zero_of_forall_eq_zero
  rintro ⟨w, hwu⟩
  cases w with
  | nil => simp [headTerm]
  | cons y w' =>
    simp only [headTerm]
    split_ifs with hy
    · subst hy; exact absurd (by rw [← pw_cons, hwu]) (hu (positiveWord r w'))
    · rfl

lemma coeff_eq_of_mk_eq (N : ℕ) {p p' : MonoidAlgebra K (positive r)}
    (h : Ideal.Quotient.mk (Jd (dgP r) K N) p = Ideal.Quotient.mk _ p') (u : positive r)
    (hu : Multiplicative.toAdd (dgP r u) < N) : p.coeff u = p'.coeff u := by
  have := (mem_Jd (dgP r) K).1 (Ideal.Quotient.eq.1 h) u hu
  rw [coeff_sub, Finsupp.sub_apply, sub_eq_zero] at this
  exact this

lemma Mf_of (N : ℕ) (x : X) :
    magnusP K r N (forward K r (MonoidAlgebra.of K _ (FreeGroup.of x))) =
      Ideal.Quotient.mk _ (1 + single (letter r x) 1) := by
  have : forward K r (MonoidAlgebra.of K _ (FreeGroup.of x)) =
      MonoidAlgebra.of K _ (PresentedGroup.of x) := by
    simp [forward]; rfl
  rw [this, magnusP, magnus_of]

lemma coeff_L_some (x : X) (p : MonoidAlgebra K (positive r)) {u v : positive r}
    (huv : letter r x * v = u) :
    ((1 + single (letter r x) 1) * p).coeff u = p.coeff u + p.coeff v := by
  rw [add_mul, one_mul, coeff_add, Finsupp.add_apply,
    coeff_single_mul_eq_mul_coeff v, one_mul]
  intro m _
  constructor
  · intro h; exact letter_cancel r x (h.trans huv.symm)
  · rintro rfl; exact huv

lemma coeff_L_none (x : X) (p : MonoidAlgebra K (positive r)) {u : positive r}
    (hu : ∀ v, letter r x * v ≠ u) :
    ((1 + single (letter r x) 1) * p).coeff u = p.coeff u := by
  rw [add_mul, one_mul, coeff_add, Finsupp.add_apply, coeff_single_mul_of_forall_mul_ne _ _ hu,
    add_zero]

lemma deg_letter_mul (x : X) (v : positive r) :
    Multiplicative.toAdd (dgP r (letter r x * v)) = Multiplicative.toAdd (dgP r v) + 1 := by
  rw [map_mul, dgP_letter, toAdd_mul, toAdd_ofAdd, add_comm]

/-- The invariant: every representative's low coefficients are the grouped Fox sums. -/
def Pp (N : ℕ) (h : MonoidAlgebra K (FreeGroup X)) : Prop :=
  ∀ p, magnusP K r N (forward K r h) = Ideal.Quotient.mk _ p →
    ∀ u, Multiplicative.toAdd (dgP r u) < N → p.coeff u = groupedFox K r h u

lemma Pp_one (N : ℕ) : Pp K r N 1 := by
  intro p hp u hu
  rw [map_one, map_one, ← map_one (Ideal.Quotient.mk (Jd (dgP r) K N))] at hp
  rw [coeff_eq_of_mk_eq K r N hp.symm u hu, gF_one, one_def, coeff_single, Finsupp.single_apply]
  by_cases h : u = 1
  · simp [h]
  · simp [h, Ne.symm h]

lemma Pp_add (N : ℕ) (a b : MonoidAlgebra K (FreeGroup X)) (ha : Pp K r N a) (hb : Pp K r N b) :
    Pp K r N (a + b) := by
  intro p hp u hu
  obtain ⟨pa, hpa⟩ := Ideal.Quotient.mk_surjective (magnusP K r N (forward K r a))
  obtain ⟨pb, hpb⟩ := Ideal.Quotient.mk_surjective (magnusP K r N (forward K r b))
  rw [map_add, map_add, ← hpa, ← hpb, ← map_add] at hp
  rw [coeff_eq_of_mk_eq K r N hp.symm u hu, coeff_add, Finsupp.add_apply, gF_add,
    ha pa hpa.symm u hu, hb pb hpb.symm u hu]

lemma Pp_smul (N : ℕ) (c : K) (a : MonoidAlgebra K (FreeGroup X)) (ha : Pp K r N a) :
    Pp K r N (c • a) := by
  intro p hp u hu
  obtain ⟨pa, hpa⟩ := Ideal.Quotient.mk_surjective (magnusP K r N (forward K r a))
  rw [map_smul, map_smul, ← hpa, ← Ideal.Quotient.mkₐ_eq_mk K, ← map_smul,
    Ideal.Quotient.mkₐ_eq_mk] at hp
  rw [coeff_eq_of_mk_eq K r N hp.symm u hu, coeff_smul, Finsupp.smul_apply, smul_eq_mul, gF_smul,
    ha pa hpa.symm u hu]

lemma Pp_pos (N : ℕ) (x : X) (k : MonoidAlgebra K (FreeGroup X)) (hk : Pp K r N k) :
    Pp K r N (MonoidAlgebra.of K _ (FreeGroup.of x) * k) := by
  intro p hp u hu
  obtain ⟨pk, hpk⟩ := Ideal.Quotient.mk_surjective (magnusP K r N (forward K r k))
  rw [map_mul, map_mul, Mf_of, ← hpk, ← map_mul] at hp
  rw [coeff_eq_of_mk_eq K r N hp.symm u hu, gF_of_mul]
  by_cases hv : ∃ v, letter r x * v = u
  · obtain ⟨v, hv⟩ := hv
    have hdv : Multiplicative.toAdd (dgP r v) < N := by
      have := deg_letter_mul r x v; rw [hv] at this; omega
    rw [coeff_L_some K r x pk hv, headsum_some K r x k u v hv, hk pk hpk.symm u hu,
      hk pk hpk.symm v hdv]
  · push Not at hv
    rw [coeff_L_none K r x pk hv, headsum_none K r x k u hv, add_zero, hk pk hpk.symm u hu]

lemma Pp_inj (N : ℕ) (x : X) (k : MonoidAlgebra K (FreeGroup X))
    (hk : Pp K r N (MonoidAlgebra.of K _ (FreeGroup.of x) * k)) : Pp K r N k := by
  intro p hp
  have hM : magnusP K r N (forward K r (MonoidAlgebra.of K _ (FreeGroup.of x) * k)) =
      Ideal.Quotient.mk _ ((1 + single (letter r x) 1) * p) := by
    rw [map_mul, map_mul, Mf_of, hp, ← map_mul]
  have key := hk _ hM
  suffices H : ∀ n u, Multiplicative.toAdd (dgP r u) = n → n < N →
      p.coeff u = groupedFox K r k u by
    intro u hu; exact H _ u rfl hu
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    intro u hn hu
    have e := key u (hn ▸ hu)
    rw [gF_of_mul] at e
    by_cases hv : ∃ v, letter r x * v = u
    · obtain ⟨v, hv⟩ := hv
      have hd := deg_letter_mul r x v
      rw [hv] at hd
      rw [coeff_L_some K r x p hv, headsum_some K r x k u v hv,
        ih _ (by omega) v rfl (by omega)] at e
      exact add_right_cancel e
    · push Not at hv
      rw [coeff_L_none K r x p hv, headsum_none K r x k u hv, add_zero] at e
      exact e

lemma Pp_neg (N : ℕ) (x : X) (k : MonoidAlgebra K (FreeGroup X)) (hk : Pp K r N k) :
    Pp K r N (MonoidAlgebra.of K _ (FreeGroup.of x)⁻¹ * k) := by
  apply Pp_inj K r N x
  rw [← mul_assoc, ← map_mul, mul_inv_cancel, map_one, one_mul]
  exact hk

lemma Pp_word (N : ℕ) (L : List (X × Bool)) : Pp K r N (MonoidAlgebra.of K _ (FreeGroup.mk L)) := by
  induction L with
  | nil => rw [show (FreeGroup.mk [] : FreeGroup X) = 1 from rfl, map_one]; exact Pp_one K r N
  | cons a L ih =>
    obtain ⟨x, b⟩ := a
    rw [show ((x, b) :: L) = [(x, b)] ++ L from rfl, ← FreeGroup.mul_mk, map_mul]
    cases b
    · have h : (FreeGroup.mk [(x, false)] : FreeGroup X) = (FreeGroup.of x)⁻¹ := by
        rw [FreeGroup.of, FreeGroup.inv_mk]; rfl
      rw [h]; exact Pp_neg K r N x _ ih
    · exact Pp_pos K r N x _ ih

lemma link (N : ℕ) (f : MonoidAlgebra K (FreeGroup X)) (p : MonoidAlgebra K (positive r))
    (hp : magnusP K r N (forward K r f) = Ideal.Quotient.mk _ p) (u : positive r)
    (hu : Multiplicative.toAdd (dgP r u) < N) : p.coeff u = groupedFox K r f u := by
  have H : ∀ f, Pp K r N f := by
    intro f
    induction f using MonoidAlgebra.induction_on with
    | of g => rw [← FreeGroup.mk_toWord (x := g)]; exact Pp_word K r N _
    | add a b ha hb => exact Pp_add K r N a b ha hb
    | smul c a ha => exact Pp_smul K r N c a ha
  exact H f p hp u hu

end Fox

theorem main_thm : ∀ {K X : Type*} [CommRing K] (r : X → X → Prop) (n : ℕ)
    (f : MonoidAlgebra K (FreeGroup X)),
    forward K r f ∈ (RingHom.ker (augmentation K r).toRingHom) ^ n ↔
      ∀ w : positive r, Multiplicative.toAdd (degree r w.1) < (n : ℤ) →
        groupedFox K r f w = 0 := by
  intro K X _ r n f
  constructor
  · intro hf w hw
    obtain ⟨p, hpJ, hp⟩ := magnus_pow K r n n _ hf
    have hlt : Multiplicative.toAdd (dgP r w) < n := by
      have := dgP_eq r w; omega
    rw [← link K r n f p hp w hlt]
    exact hpJ w hlt
  · intro hf
    obtain ⟨p, hp⟩ := Ideal.Quotient.mk_surjective (magnusP K r n (forward K r f))
    have hpJ : p ∈ Jd (dgP r) K n := by
      intro u hu
      rw [link K r n f p hp.symm u hu]
      apply hf
      have := dgP_eq r u; omega
    have h0 : magnusP K r n (forward K r f) = 0 := by
      rw [← hp]; exact Ideal.Quotient.eq_zero_iff_mem.2 hpJ
    have := phiBar_magnus K r n (forward K r f)
    rw [h0, map_zero, eq_comm, Ideal.Quotient.eq_zero_iff_mem] at this
    exact this

end OMA.Aux335093

theorem OMA.solution : type_of% @OMA.S_mo_335093.main := OMA.Aux335093.main_thm
