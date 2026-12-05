import OMAStatements.S_mo_395170
import Mathlib

namespace Mo395170

open Monoid
open scoped commutatorElement

section base

variable {D Q : Type} [Group D] [Group Q]

def baseHom (D Q : Type) [Group D] [Group Q] : (Q → D) →* RegularWreathProduct D Q where
  toFun f := ⟨f, 1⟩
  map_one' := rfl
  map_mul' f g := by ext <;> simp

lemma base_mul_top (w : RegularWreathProduct D Q) :
    baseHom D Q w.left * RegularWreathProduct.inl w.right = w := by
  ext <;> simp [baseHom]

lemma conj_base (q : Q) (f : Q → D) :
    RegularWreathProduct.inl q * baseHom D Q f * (RegularWreathProduct.inl q)⁻¹
      = baseHom D Q (fun x => f (q⁻¹ * x)) := by
  ext <;> simp [baseHom]

abbrev K (D Q : Type) [Group D] [Group Q] : Subgroup (Coprod D Q) :=
  (Coprod.snd : Coprod D Q →* Q).ker

abbrev R (D Q : Type) [Group D] [Group Q] : Subgroup (Coprod D Q) := ⁅K D Q, K D Q⁆

abbrev L (D Q : Type) [Group D] [Group Q] := Coprod D Q ⧸ R D Q

lemma commK {a b : Coprod D Q} (ha : a ∈ K D Q) (hb : b ∈ K D Q) :
    Commute (QuotientGroup.mk a : L D Q) (QuotientGroup.mk b) := by
  rw [← commutatorElement_eq_one_iff_commute]
  have h : (QuotientGroup.mk ⁅a, b⁆ : L D Q) = 1 :=
    (QuotientGroup.eq_one_iff _).mpr (Subgroup.commutator_mem_commutator ha hb)
  rw [← h]
  exact (map_commutatorElement (QuotientGroup.mk' (R D Q)) a b).symm

lemma law_L (n : ℕ) (hn : ∀ q : Q, q ^ n = 1) (x y : L D Q) : Commute (x ^ n) (y ^ n) := by
  obtain ⟨a, rfl⟩ := QuotientGroup.mk_surjective x
  obtain ⟨b, rfl⟩ := QuotientGroup.mk_surjective y
  rw [← QuotientGroup.mk_pow, ← QuotientGroup.mk_pow]
  apply commK
  · rw [MonoidHom.mem_ker, map_pow, hn]
  · rw [MonoidHom.mem_ker, map_pow, hn]

end base

section iso0

variable {D Q : Type} [CommGroup D] [Group Q]

lemma comm_of_right_one {a b : RegularWreathProduct D Q} (ha : a.right = 1) (hb : b.right = 1) :
    a * b = b * a := by
  ext x
  · simp [ha, hb, mul_comm]
  · simp [ha, hb]

def conjHom (D Q : Type) [CommGroup D] [Group Q] (q : Q) : D →* L D Q :=
  (QuotientGroup.mk' (R D Q)).comp
    ((MulAut.conj (Coprod.inr q : Coprod D Q)).toMonoidHom.comp Coprod.inl)

lemma conjHom_apply (q : Q) (d : D) :
    conjHom D Q q d = QuotientGroup.mk (Coprod.inr q * Coprod.inl d * (Coprod.inr q)⁻¹) := rfl

lemma conj_mem_K (q : Q) (d : D) :
    (Coprod.inr q * Coprod.inl d * (Coprod.inr q)⁻¹ : Coprod D Q) ∈ K D Q := by
  simp [MonoidHom.mem_ker]

lemma conjHom_comm (i j : Q) (x y : D) : Commute (conjHom D Q i x) (conjHom D Q j y) :=
  commK (conj_mem_K i x) (conj_mem_K j y)

def shiftHom (D Q : Type) [CommGroup D] [Group Q] (q : Q) : (Q → D) →* (Q → D) where
  toFun f := fun x => f (q⁻¹ * x)
  map_one' := rfl
  map_mul' _ _ := rfl

def bwdBase (D Q : Type) [CommGroup D] [Group Q] [Fintype Q] : (Q → D) →* L D Q :=
  MonoidHom.noncommPiCoprod (fun q => conjHom D Q q) (fun i j _ x y => conjHom_comm i j x y)

end iso0

section iso

variable {D Q : Type} [CommGroup D] [Group Q] [DecidableEq Q]

lemma shift_single (q i : Q) (d : D) :
    (fun x => (Pi.mulSingle i d : Q → D) (q⁻¹ * x)) = Pi.mulSingle (q * i) d := by
  funext x
  simp only [Pi.mulSingle_apply]
  by_cases h : x = q * i
  · subst h; simp
  · rw [if_neg h, if_neg]
    intro h'
    apply h
    rw [← h']
    group

def fwd (D Q : Type) [CommGroup D] [Group Q] [DecidableEq Q] :
    Coprod D Q →* RegularWreathProduct D Q :=
  Coprod.lift ((baseHom D Q).comp (MonoidHom.mulSingle (fun _ : Q => D) 1))
    RegularWreathProduct.inl

lemma fwd_right (g : Coprod D Q) : (fwd D Q g).right = Coprod.snd g := by
  have : (RegularWreathProduct.rightHom).comp (fwd D Q) = Coprod.snd := by
    apply Coprod.hom_ext
    · ext d; simp [fwd, baseHom]
    · ext q; simp [fwd]
  exact DFunLike.congr_fun this g

lemma R_le_ker : R D Q ≤ (fwd D Q).ker := by
  rw [Subgroup.commutator_le]
  intro a ha b hb
  rw [MonoidHom.mem_ker, map_commutatorElement, commutatorElement_eq_one_iff_mul_comm]
  apply comm_of_right_one
  · rw [fwd_right]; exact ha
  · rw [fwd_right]; exact hb

def fwdBar (D Q : Type) [CommGroup D] [Group Q] [DecidableEq Q] :
    L D Q →* RegularWreathProduct D Q :=
  QuotientGroup.lift (R D Q) (fwd D Q) R_le_ker

variable [Fintype Q]

lemma bwdBase_single (i : Q) (d : D) : bwdBase D Q (Pi.mulSingle i d) = conjHom D Q i d :=
  MonoidHom.noncommPiCoprod_mulSingle (N := fun _ : Q => D) (fun q => conjHom D Q q) i d

lemma bwdBase_shift (q : Q) (f : Q → D) :
    bwdBase D Q (fun x => f (q⁻¹ * x))
      = QuotientGroup.mk (Coprod.inr q) * bwdBase D Q f * (QuotientGroup.mk (Coprod.inr q))⁻¹ := by
  have : (bwdBase D Q).comp (shiftHom D Q q)
      = (MulAut.conj (QuotientGroup.mk (Coprod.inr q) : L D Q)).toMonoidHom.comp (bwdBase D Q) := by
    apply MonoidHom.pi_ext
    intro i d
    show bwdBase D Q (fun x => (Pi.mulSingle i d : Q → D) (q⁻¹ * x))
      = QuotientGroup.mk (Coprod.inr q) * bwdBase D Q (Pi.mulSingle i d)
        * (QuotientGroup.mk (Coprod.inr q))⁻¹
    rw [shift_single, bwdBase_single, bwdBase_single, conjHom_apply, conjHom_apply]
    rw [← QuotientGroup.mk_inv, ← QuotientGroup.mk_mul, ← QuotientGroup.mk_mul]
    congr 1
    rw [map_mul]
    group
  exact DFunLike.congr_fun this f

def bwd (D Q : Type) [CommGroup D] [Group Q] [DecidableEq Q] [Fintype Q] :
    RegularWreathProduct D Q →* L D Q where
  toFun w := bwdBase D Q w.left * QuotientGroup.mk (Coprod.inr w.right)
  map_one' := by simp
  map_mul' a b := by
    simp only [RegularWreathProduct.mul_left, RegularWreathProduct.mul_right, map_mul]
    rw [bwdBase_shift, QuotientGroup.mk_mul]
    group

lemma bwd_fwd (g : Coprod D Q) : bwd D Q (fwd D Q g) = QuotientGroup.mk g := by
  have : (bwd D Q).comp (fwd D Q) = QuotientGroup.mk' (R D Q) := by
    apply Coprod.hom_ext
    · ext d
      show bwdBase D Q (Pi.mulSingle 1 d) * QuotientGroup.mk (Coprod.inr 1)
        = QuotientGroup.mk (Coprod.inl d)
      rw [bwdBase_single, conjHom_apply]
      simp
    · ext q
      show bwdBase D Q 1 * QuotientGroup.mk (Coprod.inr q) = QuotientGroup.mk (Coprod.inr q)
      simp
  exact DFunLike.congr_fun this g

lemma fwdBar_bwdBase (f : Q → D) : fwdBar D Q (bwdBase D Q f) = baseHom D Q f := by
  have : (fwdBar D Q).comp (bwdBase D Q) = baseHom D Q := by
    apply MonoidHom.pi_ext
    intro i d
    show fwdBar D Q (bwdBase D Q (Pi.mulSingle i d)) = baseHom D Q (Pi.mulSingle i d)
    rw [bwdBase_single, conjHom_apply]
    show fwd D Q (Coprod.inr i * Coprod.inl d * (Coprod.inr i)⁻¹) = _
    rw [map_mul, map_mul, map_inv]
    show RegularWreathProduct.inl i * baseHom D Q (Pi.mulSingle 1 d)
      * (RegularWreathProduct.inl i)⁻¹ = _
    rw [conj_base, shift_single, mul_one]
  exact DFunLike.congr_fun this f

lemma fwdBar_bwd (w : RegularWreathProduct D Q) : fwdBar D Q (bwd D Q w) = w := by
  show fwdBar D Q (bwdBase D Q w.left * QuotientGroup.mk (Coprod.inr w.right)) = w
  rw [map_mul, fwdBar_bwdBase]
  exact base_mul_top w

lemma bwd_fwdBar (x : L D Q) : bwd D Q (fwdBar D Q x) = x := by
  obtain ⟨g, rfl⟩ := QuotientGroup.mk_surjective x
  exact bwd_fwd g

def linkEquiv (D Q : Type) [CommGroup D] [Group Q] [DecidableEq Q] [Fintype Q] :
    L D Q ≃* RegularWreathProduct D Q :=
  { toFun := fwdBar D Q
    invFun := bwd D Q
    left_inv := bwd_fwdBar
    right_inv := fwdBar_bwd
    map_mul' := map_mul _ }

end iso


section part2

def shearA : Equiv.Perm (ℤ × ℤ) where
  toFun v := (v.1 + v.2, v.2)
  invFun v := (v.1 - v.2, v.2)
  left_inv v := by simp
  right_inv v := by simp

def shearB : Equiv.Perm (ℤ × ℤ) where
  toFun v := (v.1, v.2 + v.1)
  invFun v := (v.1, v.2 - v.1)
  left_inv v := by simp
  right_inv v := by simp

lemma shearA_pow (n : ℕ) (v : ℤ × ℤ) : (shearA ^ n) v = (v.1 + n * v.2, v.2) := by
  induction n generalizing v with
  | zero => simp
  | succ n ih =>
    rw [pow_succ, Equiv.Perm.mul_apply, ih]
    simp only [shearA, Equiv.coe_fn_mk, Prod.mk.injEq, and_true]
    push_cast
    ring

lemma shearB_pow (n : ℕ) (v : ℤ × ℤ) : (shearB ^ n) v = (v.1, v.2 + n * v.1) := by
  induction n generalizing v with
  | zero => simp
  | succ n ih =>
    rw [pow_succ, Equiv.Perm.mul_apply, ih]
    simp only [shearB, Equiv.coe_fn_mk, Prod.mk.injEq, true_and]
    push_cast
    ring

lemma shear_not_comm (n : ℕ) (hn : n ≠ 0) : shearA ^ n * shearB ^ n ≠ shearB ^ n * shearA ^ n := by
  intro h
  have h2 := congrArg (fun e : Equiv.Perm (ℤ × ℤ) => (e (1, 0)).1) h
  simp only [Equiv.Perm.mul_apply, shearA_pow, shearB_pow] at h2
  have h3 : (n : ℤ) * (n : ℤ) = 0 := by
    simpa using h2
  have h4 : (n : ℤ) = 0 := by simpa using h3
  exact hn (by exact_mod_cast h4)

lemma not_law (Q : Type) [Group Q] [DecidableEq Q] (c : Q) (hc : c ≠ 1) (n : ℕ) (hn : n ≠ 0) :
    ¬ ∀ x y : Coprod (Multiplicative ℤ) Q, Commute (x ^ n) (y ^ n) := by
  intro law
  let f : Q → Equiv.Perm (ℤ × ℤ) := fun x => if x = 1 then shearA else shearB
  let T : RegularWreathProduct (Equiv.Perm (ℤ × ℤ)) Q := baseHom _ Q f
  let θ : Coprod (Multiplicative ℤ) Q →* RegularWreathProduct (Equiv.Perm (ℤ × ℤ)) Q :=
    Coprod.lift (zpowersHom _ T) RegularWreathProduct.inl
  have h1 : θ (Coprod.inl (Multiplicative.ofAdd 1)) = T := by simp [θ]
  have h2 : θ (Coprod.inr c) = RegularWreathProduct.inl c := by simp [θ]
  have key := (law (Coprod.inl (Multiplicative.ofAdd 1))
    (Coprod.inr c * Coprod.inl (Multiplicative.ofAdd 1) * (Coprod.inr c)⁻¹)).map θ
  rw [map_pow, map_pow, map_mul, map_mul, map_inv, h1, h2, conj_pow, ← map_pow, conj_base] at key
  have key2 := key.eq
  rw [← map_mul, ← map_mul] at key2
  have key3 := congrArg (fun w : RegularWreathProduct (Equiv.Perm (ℤ × ℤ)) Q => w.left 1) key2
  have hc' : ¬ (c⁻¹ = 1) := by simpa using hc
  simp only [baseHom, MonoidHom.coe_mk, OneHom.coe_mk, Pi.mul_apply, Pi.pow_apply, mul_one, f,
    if_true, if_neg hc'] at key3
  exact shear_not_comm n hn key3

lemma equiv_of_subsingleton (D Q : Type) [CommGroup D] [Group Q] [Subsingleton Q] :
    Nonempty (L D Q ≃* Coprod D Q) := by
  have hinl : ∀ g : Coprod D Q, Coprod.inl (Coprod.fst g) = g := by
    intro g
    have : (Coprod.inl).comp Coprod.fst = MonoidHom.id (Coprod D Q) := by
      apply Coprod.hom_ext
      · ext d; simp
      · ext q
        obtain rfl := Subsingleton.elim q 1
        simp
    exact DFunLike.congr_fun this g
  have hR : R D Q = ⊥ := by
    rw [eq_bot_iff, Subgroup.commutator_le]
    intro a _ b _
    rw [Subgroup.mem_bot, commutatorElement_eq_one_iff_mul_comm, ← hinl a, ← hinl b,
      ← map_mul (Coprod.inl : D →* Coprod D Q), ← map_mul (Coprod.inl : D →* Coprod D Q), mul_comm]
  exact ⟨(QuotientGroup.quotientMulEquivOfEq hR).trans QuotientGroup.quotientBot⟩

lemma zmod_pow (p : ℕ) (q : Multiplicative (ZMod p)) : q ^ p = 1 := by
  apply Multiplicative.toAdd.injective
  simp

end part2

end Mo395170


theorem OMA.solution : type_of% @OMA.S_mo_395170.main := by
  intro p hp
  have : NeZero p := ⟨hp.ne'⟩
  refine ⟨⟨Mo395170.linkEquiv (Multiplicative ℤ) (Multiplicative (ZMod p))⟩, ?_, ?_⟩
  · rintro ⟨e⟩
    by_contra hne
    have hc : (Multiplicative.ofAdd (1 : ZMod p)) ≠ 1 := by
      intro h
      have h0 : (1 : ZMod p) = 0 := h
      have h1 : ((1 : ℕ) : ZMod p) = 0 := by simpa using h0
      rw [ZMod.natCast_eq_zero_iff] at h1
      exact hne (Nat.dvd_one.mp h1)
    refine Mo395170.not_law (Multiplicative (ZMod p)) _ hc p hp.ne' ?_
    intro x y
    have h := (Mo395170.law_L (D := Multiplicative ℤ) (Q := Multiplicative (ZMod p)) p
      (Mo395170.zmod_pow p) (e.symm x) (e.symm y)).map e
    simpa using h
  · rintro rfl
    exact Mo395170.equiv_of_subsingleton (Multiplicative ℤ) (Multiplicative (ZMod 1))
