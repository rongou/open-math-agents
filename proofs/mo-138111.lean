import OMAStatements.S_mo_138111

open scoped unitInterval
open Topology

namespace OMA.P_mo_138111

universe u

/-! ## Section 1: Edge-path groupoid and fundamental group of a poset -/

inductive EdgePath (P : Type u) [PartialOrder P] : P → P → Type u
  | nil (a : P) : EdgePath P a a
  | step {a b c : P} (h : a ≤ b ∨ b ≤ a) (p : EdgePath P b c) : EdgePath P a c

namespace EdgePath

variable {P : Type u} [PartialOrder P]

def single {a b : P} (h : a ≤ b ∨ b ≤ a) : EdgePath P a b :=
  .step h (.nil b)

def append : ∀ {a b c : P}, EdgePath P a b → EdgePath P b c → EdgePath P a c
  | _, _, _, .nil _, q => q
  | _, _, _, .step h p, q => .step h (append p q)

lemma append_nil {a b : P} (p : EdgePath P a b) : p.append (.nil b) = p := by
  induction p with
  | nil _ => rfl
  | step h p ih => simp [append, ih]

lemma append_assoc {a b c d : P} (p : EdgePath P a b) (q : EdgePath P b c) (r : EdgePath P c d) :
    (p.append q).append r = p.append (q.append r) := by
  induction p with
  | nil _ => rfl
  | step h p ih => simp [append, ih]

def rev : ∀ {a b : P}, EdgePath P a b → EdgePath P b a
  | _, _, .nil a => .nil a
  | _, _, .step h p => (rev p).append (single h.symm)

end EdgePath

inductive EdgeRel (P : Type u) [PartialOrder P] :
    ∀ {a b : P}, EdgePath P a b → EdgePath P a b → Prop
  | refl {a b : P} (p : EdgePath P a b) : EdgeRel P p p
  | symm {a b : P} {p q : EdgePath P a b} : EdgeRel P p q → EdgeRel P q p
  | trans {a b : P} {p q r : EdgePath P a b} : EdgeRel P p q → EdgeRel P q r → EdgeRel P p r
  | congr_append {a b c : P} {p₁ p₂ : EdgePath P a b} {q₁ q₂ : EdgePath P b c} :
      EdgeRel P p₁ p₂ → EdgeRel P q₁ q₂ → EdgeRel P (p₁.append q₁) (p₂.append q₂)
  | refl_step (a : P) (h : a ≤ a ∨ a ≤ a) : EdgeRel P (.single h) (.nil a)
  | backtrack {a b : P} (h : a ≤ b ∨ b ≤ a) (h' : b ≤ a ∨ a ≤ b) :
      EdgeRel P ((EdgePath.single h).append (EdgePath.single h')) (.nil a)
  | tri_le {a b c : P} (hab : a ≤ b) (hbc : b ≤ c) :
      EdgeRel P ((EdgePath.single (.inl hab)).append (EdgePath.single (.inl hbc)))
        (EdgePath.single (.inl (hab.trans hbc)))

def EdgeQuot (P : Type u) [PartialOrder P] (a b : P) : Type u :=
  Quot (@EdgeRel P _ a b)

namespace EdgeQuot

variable {P : Type u} [PartialOrder P]

def mk {a b : P} (p : EdgePath P a b) : EdgeQuot P a b :=
  Quot.mk _ p

def refl (a : P) : EdgeQuot P a a :=
  mk (.nil a)

def single {a b : P} (h : a ≤ b ∨ b ≤ a) : EdgeQuot P a b :=
  mk (.single h)

def up {a b : P} (h : a ≤ b) : EdgeQuot P a b :=
  single (.inl h)

def down {a b : P} (h : b ≤ a) : EdgeQuot P a b :=
  single (.inr h)

def trans {a b c : P} (p : EdgeQuot P a b) (q : EdgeQuot P b c) : EdgeQuot P a c :=
  Quot.liftOn₂ p q (fun p q => mk (p.append q))
    (fun _ _ _ hq => Quot.sound (EdgeRel.congr_append (EdgeRel.refl _) hq))
    (fun _ _ _ hp => Quot.sound (EdgeRel.congr_append hp (EdgeRel.refl _)))

lemma mk_append {a b c : P} (p : EdgePath P a b) (q : EdgePath P b c) :
    mk (p.append q) = trans (mk p) (mk q) := rfl

lemma mk_step {a b c : P} (h : a ≤ b ∨ b ≤ a) (p : EdgePath P b c) :
    mk (.step h p) = trans (single h) (mk p) := rfl

lemma mk_single {a b : P} (h : a ≤ b ∨ b ≤ a) : mk (.single h) = single h := rfl

lemma refl_trans {a b : P} (p : EdgeQuot P a b) : trans (refl a) p = p :=
  Quot.inductionOn p fun _ => rfl

lemma trans_refl {a b : P} (p : EdgeQuot P a b) : trans p (refl b) = p :=
  Quot.inductionOn p fun p => congrArg mk (EdgePath.append_nil p)

lemma trans_assoc {a b c d : P} (p : EdgeQuot P a b) (q : EdgeQuot P b c) (r : EdgeQuot P c d) :
    trans (trans p q) r = trans p (trans q r) :=
  Quot.inductionOn p fun p => Quot.inductionOn q fun q => Quot.inductionOn r fun r =>
    congrArg mk (EdgePath.append_assoc p q r)

lemma single_refl (a : P) (h : a ≤ a ∨ a ≤ a) : single h = refl a :=
  Quot.sound (EdgeRel.refl_step a h)

lemma up_refl (a : P) : up (le_refl a) = refl a := single_refl a _
lemma down_refl (a : P) : down (le_refl a) = refl a := single_refl a _

lemma single_backtrack {a b : P} (h : a ≤ b ∨ b ≤ a) (h' : b ≤ a ∨ a ≤ b) :
    trans (single h) (single h') = refl a :=
  Quot.sound (EdgeRel.backtrack h h')

lemma up_down_self {a b : P} (h : a ≤ b) : trans (up h) (down h) = refl a :=
  single_backtrack _ _

lemma down_up_self {a b : P} (h : b ≤ a) : trans (down h) (up h) = refl a :=
  single_backtrack _ _

lemma up_up {a b c : P} (hab : a ≤ b) (hbc : b ≤ c) :
    trans (up hab) (up hbc) = up (hab.trans hbc) :=
  Quot.sound (EdgeRel.tri_le hab hbc)

lemma single_irrel {a b : P} (h₁ h₂ : a ≤ b ∨ b ≤ a) : single h₁ = single h₂ := rfl

lemma mk_trans_rev {a b : P} (p : EdgePath P a b) : trans (mk p) (mk p.rev) = refl a := by
  induction p with
  | nil _ => rfl
  | step h p ih =>
    rw [EdgePath.rev, mk_step, mk_append, mk_single, ← trans_assoc, trans_assoc (single h), ih,
      trans_refl, single_backtrack]

lemma mk_rev_trans {a b : P} (p : EdgePath P a b) : trans (mk p.rev) (mk p) = refl b := by
  induction p with
  | nil _ => rfl
  | step h p ih =>
    rw [EdgePath.rev, mk_step, mk_append, mk_single, trans_assoc, ← trans_assoc (single h.symm),
      single_backtrack, refl_trans, ih]

def symm {a b : P} (p : EdgeQuot P a b) : EdgeQuot P b a :=
  Quot.lift (fun p => mk p.rev) (fun p q h => by
    have hpq : mk p = mk q := Quot.sound h
    calc mk p.rev = trans (mk p.rev) (refl a) := (trans_refl _).symm
      _ = trans (mk p.rev) (trans (mk q) (mk q.rev)) := by rw [mk_trans_rev]
      _ = trans (trans (mk p.rev) (mk p)) (mk q.rev) := by rw [← hpq, trans_assoc]
      _ = trans (refl b) (mk q.rev) := by rw [mk_rev_trans]
      _ = mk q.rev := refl_trans _) p

lemma trans_symm {a b : P} (p : EdgeQuot P a b) : trans p (symm p) = refl a :=
  Quot.inductionOn p fun p => mk_trans_rev p

lemma symm_trans {a b : P} (p : EdgeQuot P a b) : trans (symm p) p = refl b :=
  Quot.inductionOn p fun p => mk_rev_trans p

lemma symm_refl (a : P) : symm (refl a) = refl a := rfl

lemma symm_single {a b : P} (h : a ≤ b ∨ b ≤ a) : symm (single h) = single h.symm := by
  calc symm (single h) = trans (symm (single h)) (refl a) := (trans_refl _).symm
    _ = trans (symm (single h)) (trans (single h) (single h.symm)) := by rw [single_backtrack]
    _ = trans (trans (symm (single h)) (single h)) (single h.symm) := by rw [trans_assoc]
    _ = single h.symm := by rw [symm_trans, refl_trans]

lemma symm_up {a b : P} (h : a ≤ b) : symm (up h) = down h := symm_single _
lemma symm_down {a b : P} (h : b ≤ a) : symm (down h) = up h := symm_single _

lemma symm_trans_eq {a b c : P} (p : EdgeQuot P a b) (q : EdgeQuot P b c) :
    symm (trans p q) = trans (symm q) (symm p) := by
  calc symm (trans p q) = trans (symm (trans p q)) (refl a) := (trans_refl _).symm
    _ = trans (symm (trans p q)) (trans p (symm p)) := by rw [trans_symm]
    _ = trans (symm (trans p q)) (trans p (trans (refl b) (symm p))) := by rw [refl_trans]
    _ = trans (symm (trans p q)) (trans p (trans (trans q (symm q)) (symm p))) := by rw [trans_symm]
    _ = trans (trans (symm (trans p q)) (trans p q)) (trans (symm q) (symm p)) := by
          simp only [trans_assoc]
    _ = trans (symm q) (symm p) := by rw [symm_trans, refl_trans]

lemma trans_left_cancel {a b c : P} {p : EdgeQuot P a b} {q₁ q₂ : EdgeQuot P b c}
    (h : trans p q₁ = trans p q₂) : q₁ = q₂ := by
  calc q₁ = trans (trans (symm p) p) q₁ := by rw [symm_trans, refl_trans]
    _ = trans (symm p) (trans p q₁) := trans_assoc _ _ _
    _ = trans (symm p) (trans p q₂) := by rw [h]
    _ = trans (trans (symm p) p) q₂ := (trans_assoc _ _ _).symm
    _ = q₂ := by rw [symm_trans, refl_trans]

lemma trans_right_cancel {a b c : P} {p₁ p₂ : EdgeQuot P a b} {q : EdgeQuot P b c}
    (h : trans p₁ q = trans p₂ q) : p₁ = p₂ := by
  calc p₁ = trans p₁ (trans q (symm q)) := by rw [trans_symm, trans_refl]
    _ = trans (trans p₁ q) (symm q) := (trans_assoc _ _ _).symm
    _ = trans (trans p₂ q) (symm q) := by rw [h]
    _ = trans p₂ (trans q (symm q)) := trans_assoc _ _ _
    _ = p₂ := by rw [trans_symm, trans_refl]

lemma down_down {a b c : P} (hcb : c ≤ b) (hba : b ≤ a) :
    trans (down hba) (down hcb) = down (hcb.trans hba) := by
  have h := congrArg symm (up_up hcb hba)
  simpa [symm_trans_eq, symm_up] using h

lemma down_up_le {a b c : P} (hab : a ≤ b) (hbc : b ≤ c) :
    trans (down hab) (up (hab.trans hbc)) = up hbc := by
  rw [← up_up hab hbc, ← trans_assoc, down_up_self, refl_trans]

lemma up_down_le {a b c : P} (hab : a ≤ b) (hbc : b ≤ c) :
    trans (up (hab.trans hbc)) (down hbc) = up hab := by
  rw [← up_up hab hbc, trans_assoc, up_down_self, trans_refl]

lemma down_up_ge {a b c : P} (hab : a ≤ b) (hbc : b ≤ c) :
    trans (down (hab.trans hbc)) (up hab) = down hbc := by
  rw [← down_down hab hbc, trans_assoc, down_up_self, trans_refl]

lemma up_down_ge {a b c : P} (hab : a ≤ b) (hbc : b ≤ c) :
    trans (up hbc) (down (hab.trans hbc)) = down hab := by
  rw [← down_down hab hbc, ← trans_assoc, up_down_self, refl_trans]

/-- The 2-step V-path `x ≥ m ≤ y` in `EdgeQuot P x y`. -/
def vpath {x m y : P} (hx : m ≤ x) (hy : m ≤ y) : EdgeQuot P x y :=
  trans (down hx) (up hy)

lemma vpath_self {x m : P} (hx : m ≤ x) : vpath hx hx = refl x :=
  down_up_self hx

lemma vpath_trans_vpath {x y z m : P} (hx : m ≤ x) (hy : m ≤ y) (hz : m ≤ z) :
    trans (vpath hx hy) (vpath hy hz) = vpath hx hz := by
  simp only [vpath, trans_assoc]
  rw [← trans_assoc (up hy), up_down_self, refl_trans]

lemma vpath_trans_up {x y z m : P} (hx : m ≤ x) (hy : m ≤ y) (hyz : y ≤ z) :
    trans (vpath hx hy) (up hyz) = vpath hx (hy.trans hyz) := by
  simp only [vpath, trans_assoc, up_up]

def cast {a b a' b' : P} (p : EdgeQuot P a b) (ha : a = a') (hb : b = b') : EdgeQuot P a' b' :=
  ha ▸ hb ▸ p

lemma cast_rfl {a b : P} (p : EdgeQuot P a b) : p.cast rfl rfl = p := rfl

lemma cast_cast {a b a' b' a'' b'' : P} (p : EdgeQuot P a b)
    (ha : a = a') (hb : b = b') (ha' : a' = a'') (hb' : b' = b'') :
    (p.cast ha hb).cast ha' hb' = p.cast (ha.trans ha') (hb.trans hb') := by
  subst ha; subst hb; subst ha'; subst hb'; rfl

lemma cast_trans {a b c a' b' c' : P} (p : EdgeQuot P a b) (q : EdgeQuot P b c)
    (ha : a = a') (hb : b = b') (hc : c = c') :
    (trans p q).cast ha hc = trans (p.cast ha hb) (q.cast hb hc) := by
  subst ha; subst hb; subst hc; rfl

lemma cast_refl {a a' : P} (ha : a = a') : (refl a).cast ha ha = refl a' := by
  subst ha; rfl

lemma cast_vpath {x y x' y' m : P} (hx : m ≤ x) (hy : m ≤ y)
    (hx' : x = x') (hy' : y = y') :
    (vpath hx hy).cast hx' hy' = vpath (hx' ▸ hx) (hy' ▸ hy) := by
  subst hx'; subst hy'; rfl

end EdgeQuot

abbrev EdgePi1 (P : Type u) [PartialOrder P] (x₀ : P) : Type u :=
  EdgeQuot P x₀ x₀

instance {P : Type u} [PartialOrder P] (x₀ : P) : Group (EdgePi1 P x₀) where
  mul p q := EdgeQuot.trans q p
  one := EdgeQuot.refl x₀
  inv := EdgeQuot.symm
  mul_assoc p q r := (EdgeQuot.trans_assoc r q p).symm
  one_mul p := EdgeQuot.trans_refl p
  mul_one p := EdgeQuot.refl_trans p
  inv_mul_cancel p := EdgeQuot.trans_symm p

def edgePi1Conj {P : Type u} [PartialOrder P] {x₀ x₁ : P} (γ : EdgeQuot P x₀ x₁) :
    EdgePi1 P x₀ ≃* EdgePi1 P x₁ where
  toFun p := EdgeQuot.trans (EdgeQuot.symm γ) (EdgeQuot.trans p γ)
  invFun q := EdgeQuot.trans γ (EdgeQuot.trans q (EdgeQuot.symm γ))
  left_inv p := by
    calc EdgeQuot.trans γ (EdgeQuot.trans (EdgeQuot.trans γ.symm (EdgeQuot.trans p γ)) γ.symm)
        = EdgeQuot.trans (EdgeQuot.trans γ γ.symm) (EdgeQuot.trans p (EdgeQuot.trans γ γ.symm)) := by
            simp only [EdgeQuot.trans_assoc]
      _ = p := by rw [EdgeQuot.trans_symm, EdgeQuot.refl_trans, EdgeQuot.trans_refl]
  right_inv q := by
    calc EdgeQuot.trans γ.symm (EdgeQuot.trans (EdgeQuot.trans γ (EdgeQuot.trans q γ.symm)) γ)
        = EdgeQuot.trans (EdgeQuot.trans γ.symm γ) (EdgeQuot.trans q (EdgeQuot.trans γ.symm γ)) := by
            simp only [EdgeQuot.trans_assoc]
      _ = q := by rw [EdgeQuot.symm_trans, EdgeQuot.refl_trans, EdgeQuot.trans_refl]
  map_mul' p q := by
    change EdgeQuot.trans γ.symm (EdgeQuot.trans (EdgeQuot.trans q p) γ) =
      EdgeQuot.trans (EdgeQuot.trans γ.symm (EdgeQuot.trans q γ))
        (EdgeQuot.trans γ.symm (EdgeQuot.trans p γ))
    calc EdgeQuot.trans γ.symm (EdgeQuot.trans (EdgeQuot.trans q p) γ)
        = EdgeQuot.trans γ.symm (EdgeQuot.trans q (EdgeQuot.trans (EdgeQuot.refl x₀) (EdgeQuot.trans p γ))) := by
            rw [EdgeQuot.refl_trans, EdgeQuot.trans_assoc]
      _ = EdgeQuot.trans γ.symm (EdgeQuot.trans q (EdgeQuot.trans (EdgeQuot.trans γ γ.symm) (EdgeQuot.trans p γ))) := by
            rw [EdgeQuot.trans_symm]
      _ = EdgeQuot.trans (EdgeQuot.trans γ.symm (EdgeQuot.trans q γ))
            (EdgeQuot.trans γ.symm (EdgeQuot.trans p γ)) := by
            simp only [EdgeQuot.trans_assoc]

/-! ## Section 2: Isomorphism `FundamentalGroup (WithUpperSet P) (toUpperSet x₀) ≃* EdgePi1 P x₀` -/

section TopEquiv

variable {P : Type u} [PartialOrder P]

lemma isOpen_withUpperSet_iff {U : Set (WithUpperSet P)} :
    IsOpen U ↔ IsUpperSet (WithUpperSet.ofUpperSet ⁻¹' U) := Iff.rfl

noncomputable def upPath {a b : P} (h : a ≤ b) :
    Path (WithUpperSet.toUpperSet a) (WithUpperSet.toUpperSet b) where
  toFun t := if t = 0 then WithUpperSet.toUpperSet a else WithUpperSet.toUpperSet b
  continuous_toFun := by
    rw [continuous_def]
    intro U hU
    rw [isOpen_withUpperSet_iff] at hU
    by_cases ha : WithUpperSet.toUpperSet a ∈ U
    · have hb : WithUpperSet.toUpperSet b ∈ U := hU h ha
      convert isOpen_univ
      ext t; simp only [Set.mem_preimage, Set.mem_univ, iff_true]
      split_ifs <;> assumption
    · by_cases hb : WithUpperSet.toUpperSet b ∈ U
      · convert (isClosed_singleton (x := (0 : I))).isOpen_compl
        ext t; simp only [Set.mem_preimage, Set.mem_compl_iff, Set.mem_singleton_iff]
        split_ifs with ht <;> simp [ht, ha, hb]
      · convert isOpen_empty
        ext t; simp only [Set.mem_preimage, Set.mem_empty_iff_false, iff_false]
        split_ifs <;> assumption
  source' := by simp
  target' := by simp

lemma upPath_refl (a : P) : upPath (le_refl a) = Path.refl (WithUpperSet.toUpperSet a) := by
  ext t; simp [upPath]

noncomputable def stepPath {a b : P} (h : a ≤ b ∨ b ≤ a) :
    Path (WithUpperSet.toUpperSet a) (WithUpperSet.toUpperSet b) :=
  open Classical in
  if hab : a ≤ b then upPath hab else (upPath (h.resolve_left hab)).symm

lemma stepPath_inl {a b : P} (hab : a ≤ b) : stepPath (Or.inl hab) = upPath hab := by
  classical simp [stepPath, hab]

lemma stepPath_inr {a b : P} (hba : b ≤ a) : stepPath (Or.inr hba) = (upPath hba).symm := by
  classical
  by_cases hab : a ≤ b
  · have hEq : a = b := le_antisymm hab hba
    subst hEq
    simp [stepPath, upPath_refl]
  · simp [stepPath, hab]

lemma upPath_trans_homotopic {a b c : P} (hab : a ≤ b) (hbc : b ≤ c) :
    ((upPath hab).trans (upPath hbc)).Homotopic (upPath (hab.trans hbc)) := by
  refine ⟨{
    toFun := fun p =>
      if p.2 = 0 then WithUpperSet.toUpperSet a
      else if (p.2 : ℝ) ≤ (1 - (p.1 : ℝ)) / 2 then WithUpperSet.toUpperSet b
      else WithUpperSet.toUpperSet c
    continuous_toFun := by
      rw [continuous_def]
      intro U hU
      rw [isOpen_withUpperSet_iff] at hU
      by_cases ha : WithUpperSet.toUpperSet a ∈ U
      · have hb : WithUpperSet.toUpperSet b ∈ U := hU hab ha
        have hc : WithUpperSet.toUpperSet c ∈ U := hU hbc hb
        convert isOpen_univ
        ext p; simp only [Set.mem_preimage, Set.mem_univ, iff_true]
        split_ifs <;> assumption
      · by_cases hb : WithUpperSet.toUpperSet b ∈ U
        · have hc : WithUpperSet.toUpperSet c ∈ U := hU hbc hb
          have hopen : IsOpen {p : I × I | p.2 ≠ 0} :=
            ((isClosed_singleton (x := (0 : I))).isOpen_compl).preimage continuous_snd
          convert hopen
          ext p; simp only [Set.mem_preimage, Set.mem_ofPred_eq]
          split_ifs with h0 _ <;> simp [h0, ha, hb, hc]
        · by_cases hc : WithUpperSet.toUpperSet c ∈ U
          · have hopen : IsOpen {p : I × I | (1 - (p.1 : ℝ)) / 2 < (p.2 : ℝ)} :=
              isOpen_lt (by fun_prop) (by fun_prop)
            convert hopen
            ext p; simp only [Set.mem_preimage, Set.mem_ofPred_eq]
            by_cases h0 : p.2 = 0
            · have h1 : ¬ ((1 - (p.1 : ℝ)) / 2 < (p.2 : ℝ)) := by
                have := p.1.2.2; simp [h0]; linarith
              simp [h0, ha, show (0 : ℝ) ≤ (1 - (p.1 : ℝ)) / 2 by linarith [p.1.2.2]]
            · split_ifs with hle
              · simp [hb, not_lt.mpr hle]
              · simp [hc, lt_of_not_ge hle]
          · convert isOpen_empty
            ext p; simp only [Set.mem_preimage, Set.mem_empty_iff_false, iff_false]
            split_ifs <;> assumption
    map_zero_left := fun t => by
      change (if t = 0 then WithUpperSet.toUpperSet a
        else if (t : ℝ) ≤ (1 - 0) / 2 then WithUpperSet.toUpperSet b
        else WithUpperSet.toUpperSet c) = ((upPath hab).trans (upPath hbc)) t
      rw [Path.trans_apply]
      by_cases ht0 : t = 0
      · subst ht0
        simp [upPath]
      · split_ifs with hle hle'
        · have h2t : (⟨2 * (t : ℝ), by constructor <;> linarith [t.2.1, hle']⟩ : I) ≠ 0 := by
            intro h
            have h' : 2 * (t : ℝ) = 0 := congrArg Subtype.val h
            exact ht0 (Subtype.ext (by change (t : ℝ) = 0; linarith))
          simp [upPath, h2t]
        · linarith
        · linarith
        · have h2t : (⟨2 * (t : ℝ) - 1, by constructor <;> linarith [t.2.2, hle]⟩ : I) ≠ 0 := by
            intro h
            have h' : 2 * (t : ℝ) - 1 = 0 := congrArg Subtype.val h
            linarith
          simp [upPath, h2t]
    map_one_left := fun t => by
      change (if t = 0 then WithUpperSet.toUpperSet a
        else if (t : ℝ) ≤ (1 - 1) / 2 then WithUpperSet.toUpperSet b
        else WithUpperSet.toUpperSet c) = upPath (hab.trans hbc) t
      by_cases ht0 : t = 0
      · simp [ht0, upPath]
      · have htpos : (0 : ℝ) < (t : ℝ) := lt_of_le_of_ne t.2.1 (fun h => ht0 (Subtype.ext h.symm))
        have hnot : ¬ ((t : ℝ) ≤ (1 - 1) / 2) := by linarith
        rw [if_neg ht0, if_neg hnot]
        simp [upPath, ht0]
    prop' := fun s t ht => by
      rcases ht with rfl | rfl
      · simp [upPath]
      · have h1 : ¬ ((1 : ℝ) ≤ (1 - (s : ℝ)) / 2) := by linarith [s.2.1]
        have h10 : (1 : I) ≠ 0 := one_ne_zero
        simp [h10, h1, upPath]
  }⟩

noncomputable def edgePathToTop : ∀ {a b : P}, EdgePath P a b →
    Path.Homotopic.Quotient (WithUpperSet.toUpperSet a) (WithUpperSet.toUpperSet b)
  | _, _, .nil a => Path.Homotopic.Quotient.refl _
  | _, _, .step h p => (Path.Homotopic.Quotient.mk (stepPath h)).trans (edgePathToTop p)

lemma edgePathToTop_append {a b c : P} (p : EdgePath P a b) (q : EdgePath P b c) :
    edgePathToTop (p.append q) = (edgePathToTop p).trans (edgePathToTop q) := by
  induction p with
  | nil _ => simp [EdgePath.append, edgePathToTop]
  | step h p ih =>
    simp [EdgePath.append, edgePathToTop, ih, Path.Homotopic.Quotient.trans_assoc]

noncomputable def edgeQuotToTop {a b : P} :
    EdgeQuot P a b →
    Path.Homotopic.Quotient (WithUpperSet.toUpperSet a) (WithUpperSet.toUpperSet b) :=
  Quot.lift edgePathToTop fun p q h => by
    induction h with
    | refl _ => rfl
    | symm _ ih => exact ih.symm
    | trans _ _ ih₁ ih₂ => exact ih₁.trans ih₂
    | congr_append _ _ ih₁ ih₂ =>
      simp only [edgePathToTop_append, ih₁, ih₂]
    | refl_step a h =>
      simp only [EdgePath.single, edgePathToTop, Path.Homotopic.Quotient.trans_refl]
      rw [stepPath_inl le_rfl, upPath_refl, Path.Homotopic.Quotient.mk_refl]
    | @backtrack a b h h' =>
      simp only [EdgePath.single, EdgePath.append, edgePathToTop,
        Path.Homotopic.Quotient.trans_refl]
      rcases h with hab | hba
      · rw [stepPath_inl hab, stepPath_inr hab, Path.Homotopic.Quotient.mk_symm]
        exact Path.Homotopic.Quotient.trans_symm _
      · rw [stepPath_inr hba, stepPath_inl hba, Path.Homotopic.Quotient.mk_symm]
        exact Path.Homotopic.Quotient.symm_trans _
    | @tri_le a b c hab hbc =>
      simp only [EdgePath.single, EdgePath.append, edgePathToTop,
        Path.Homotopic.Quotient.trans_refl]
      rw [stepPath_inl hab, stepPath_inl hbc, stepPath_inl (hab.trans hbc),
        ← Path.Homotopic.Quotient.mk_trans, Path.Homotopic.Quotient.eq]
      exact upPath_trans_homotopic hab hbc

lemma edgeQuotToTop_trans {a b c : P} (p : EdgeQuot P a b) (q : EdgeQuot P b c) :
    edgeQuotToTop (EdgeQuot.trans p q) = (edgeQuotToTop p).trans (edgeQuotToTop q) :=
  Quot.inductionOn p fun p => Quot.inductionOn q fun q => edgePathToTop_append p q

lemma edgeQuotToTop_vpath {x m y : P} (hx : m ≤ x) (hy : m ≤ y) :
    edgeQuotToTop (EdgeQuot.vpath hx hy) =
      Path.Homotopic.Quotient.mk ((upPath hx).symm.trans (upPath hy)) := by
  rw [EdgeQuot.vpath, edgeQuotToTop_trans, Path.Homotopic.Quotient.mk_trans]
  change ((Path.Homotopic.Quotient.mk (stepPath (Or.inr hx))).trans (Path.Homotopic.Quotient.refl _)).trans
    ((Path.Homotopic.Quotient.mk (stepPath (Or.inl hy))).trans (Path.Homotopic.Quotient.refl _)) = _
  rw [Path.Homotopic.Quotient.trans_refl, Path.Homotopic.Quotient.trans_refl,
    stepPath_inr hx, stepPath_inl hy]

/-- Clopen lemma: any two lower bounds of a continuous map `f : C(I, WithUpperSet P)` on `[a, b]`
produce the same V-path in `EdgeQuot P`. -/
lemma vpath_eq_of_lowerBound_Icc {f : C(I, WithUpperSet P)} {a b : I} (hab : a ≤ b)
    {m₁ m₂ : P}
    (hm₁ : ∀ t ∈ Set.Icc a b, m₁ ≤ WithUpperSet.ofUpperSet (f t))
    (hm₂ : ∀ t ∈ Set.Icc a b, m₂ ≤ WithUpperSet.ofUpperSet (f t)) :
    EdgeQuot.vpath (hm₁ a ⟨le_rfl, hab⟩) (hm₁ b ⟨hab, le_rfl⟩) =
      EdgeQuot.vpath (hm₂ a ⟨le_rfl, hab⟩) (hm₂ b ⟨hab, le_rfl⟩) := by
  let S : Set (Set.Icc a b) :=
    { t | EdgeQuot.vpath (hm₁ a ⟨le_rfl, hab⟩) (hm₁ t.1 t.2) =
          EdgeQuot.vpath (hm₂ a ⟨le_rfl, hab⟩) (hm₂ t.1 t.2) }
  have hclopen : IsClopen S := by
    have hlocal : ∀ t₀ : Set.Icc a b, ∃ U : Set (Set.Icc a b), IsOpen U ∧ t₀ ∈ U ∧
        ∀ t ∈ U, (t ∈ S ↔ t₀ ∈ S) := by
      intro t₀
      let W : Set (WithUpperSet P) := { y | WithUpperSet.ofUpperSet (f t₀.1) ≤ WithUpperSet.ofUpperSet y }
      have hW_open : IsOpen W := by
        rw [isOpen_withUpperSet_iff]
        intro x y hxy hx; exact hx.trans hxy
      let U : Set (Set.Icc a b) := (fun t : Set.Icc a b => f t.1) ⁻¹' W
      refine ⟨U, hW_open.preimage (f.continuous.comp continuous_subtype_val), le_rfl, fun t ht => ?_⟩
      have hle : WithUpperSet.ofUpperSet (f t₀.1) ≤ WithUpperSet.ofUpperSet (f t.1) := ht
      have h1 : EdgeQuot.vpath (hm₁ a ⟨le_rfl, hab⟩) (hm₁ t.1 t.2) =
          EdgeQuot.trans (EdgeQuot.vpath (hm₁ a ⟨le_rfl, hab⟩) (hm₁ t₀.1 t₀.2))
            (EdgeQuot.up hle) :=
        (EdgeQuot.vpath_trans_up (hm₁ a ⟨le_rfl, hab⟩) (hm₁ t₀.1 t₀.2) hle).symm
      have h2 : EdgeQuot.vpath (hm₂ a ⟨le_rfl, hab⟩) (hm₂ t.1 t.2) =
          EdgeQuot.trans (EdgeQuot.vpath (hm₂ a ⟨le_rfl, hab⟩) (hm₂ t₀.1 t₀.2))
            (EdgeQuot.up hle) :=
        (EdgeQuot.vpath_trans_up (hm₂ a ⟨le_rfl, hab⟩) (hm₂ t₀.1 t₀.2) hle).symm
      constructor
      · intro hS
        exact EdgeQuot.trans_right_cancel (h1.symm.trans (hS.trans h2))
      · intro hS
        exact h1.trans ((congrArg (fun x => EdgeQuot.trans x (EdgeQuot.up hle)) hS).trans h2.symm)
    refine ⟨?_, ?_⟩
    · rw [← isOpen_compl_iff, isOpen_iff_forall_mem_open]
      intro t₀ ht₀
      obtain ⟨U, hU_open, ht₀U, hiff⟩ := hlocal t₀
      exact ⟨U, fun t ht hS => ht₀ ((hiff t ht).mp hS), hU_open, ht₀U⟩
    · rw [isOpen_iff_forall_mem_open]
      intro t₀ ht₀
      obtain ⟨U, hU_open, ht₀U, hiff⟩ := hlocal t₀
      exact ⟨U, fun t ht => (hiff t ht).mpr ht₀, hU_open, ht₀U⟩
  have hne : S.Nonempty := by
    refine ⟨⟨a, le_rfl, hab⟩, ?_⟩
    change EdgeQuot.vpath (hm₁ a ⟨le_rfl, hab⟩) (hm₁ a ⟨le_rfl, hab⟩) =
      EdgeQuot.vpath (hm₂ a ⟨le_rfl, hab⟩) (hm₂ a ⟨le_rfl, hab⟩)
    rw [EdgeQuot.vpath_self, EdgeQuot.vpath_self]
  have : PreconnectedSpace (Set.Icc a b) :=
    isPreconnected_iff_preconnectedSpace.mp isPreconnected_Icc
  have hS_univ : S = Set.univ := hclopen.eq_univ hne
  have hb_mem : (⟨b, hab, le_rfl⟩ : Set.Icc a b) ∈ S := by rw [hS_univ]; trivial
  exact hb_mem

/-- Proof-free uniform grid point `projIcc 0 1 (k / n)` in `unitInterval`. -/
noncomputable def gridPt (n k : ℕ) : I :=
  Set.projIcc (0 : ℝ) 1 zero_le_one ((k : ℝ) / (n : ℝ))

lemma gridPt_val {n k : ℕ} (hn : 0 < n) (hk : k ≤ n) :
    (gridPt n k : ℝ) = (k : ℝ) / (n : ℝ) := by
  simp only [gridPt, Set.coe_projIcc]
  have h0 : (0 : ℝ) ≤ (k : ℝ) / (n : ℝ) := div_nonneg (Nat.cast_nonneg k) (Nat.cast_nonneg n)
  have h1 : (k : ℝ) / (n : ℝ) ≤ 1 := (div_le_one (Nat.cast_pos.mpr hn)).mpr (Nat.cast_le.mpr hk)
  rw [min_eq_right h1, max_eq_right h0]

lemma gridPt_zero (n : ℕ) : gridPt n 0 = 0 := by
  ext; simp [gridPt]

lemma gridPt_self {n : ℕ} (hn : 0 < n) : gridPt n n = 1 := by
  ext; rw [gridPt_val hn le_rfl, div_self (Nat.cast_ne_zero.mpr hn.ne')]; rfl

lemma gridPt_mono (n : ℕ) {k₁ k₂ : ℕ} (h : k₁ ≤ k₂) : gridPt n k₁ ≤ gridPt n k₂ := by
  apply Set.monotone_projIcc
  exact div_le_div_of_nonneg_right (Nat.cast_le.mpr h) (Nat.cast_nonneg n)

lemma gridPt_mul (n d k : ℕ) (hd : 0 < d) :
    gridPt (n * d) (k * d) = gridPt n k := by
  simp only [gridPt, Nat.cast_mul]
  rw [mul_div_mul_right (k : ℝ) (n : ℝ) (Nat.cast_ne_zero.mpr hd.ne')]

def IsGoodGrid (γ : C(I, WithUpperSet P)) (n : ℕ) : Prop :=
  0 < n ∧ ∀ k : ℕ, k < n →
    ∃ m : P, ∀ t ∈ Set.Icc (gridPt n k) (gridPt n (k + 1)), m ≤ WithUpperSet.ofUpperSet (γ t)

lemma exists_isGoodGrid (γ : C(I, WithUpperSet P)) : ∃ n : ℕ, IsGoodGrid γ n := by
  let c : I → Set I := fun t₀ =>
    γ ⁻¹' { y | WithUpperSet.ofUpperSet (γ t₀) ≤ WithUpperSet.ofUpperSet y }
  have hc₁ : ∀ t₀, IsOpen (c t₀) := fun t₀ => by
    refine IsOpen.preimage γ.continuous ?_
    rw [isOpen_withUpperSet_iff]
    intro x y hxy hx; exact hx.trans hxy
  have hc₂ : Set.univ ⊆ ⋃ t₀, c t₀ := fun t _ => Set.mem_iUnion.mpr ⟨t, le_rfl⟩
  obtain ⟨δ, hδ_pos, hball⟩ := lebesgue_number_lemma_of_metric isCompact_univ hc₁ hc₂
  obtain ⟨n, hn⟩ := exists_nat_gt (1 / δ)
  have hn_pos : 0 < n := Nat.cast_pos.mp (lt_trans (one_div_pos.mpr hδ_pos) hn)
  refine ⟨n, hn_pos, fun k hk => ?_⟩
  obtain ⟨t₀, ht₀⟩ := hball (gridPt n k) trivial
  refine ⟨WithUpperSet.ofUpperSet (γ t₀), fun t ht => ht₀ ?_⟩
  rw [Metric.mem_ball, Subtype.dist_eq, Real.dist_eq,
    abs_of_nonneg (sub_nonneg.mpr (show (gridPt n k : ℝ) ≤ (t : ℝ) from ht.1))]
  have h1 : (gridPt n k : ℝ) = (k : ℝ) / (n : ℝ) := gridPt_val hn_pos (Nat.le_of_lt hk)
  have h2 : (gridPt n (k + 1) : ℝ) = ((k + 1 : ℕ) : ℝ) / (n : ℝ) := gridPt_val hn_pos hk
  have hle : (t : ℝ) - (gridPt n k : ℝ) ≤ 1 / (n : ℝ) := by
    have ht2 : (t : ℝ) ≤ (gridPt n (k + 1) : ℝ) := ht.2
    rw [h2, Nat.cast_add, Nat.cast_one] at ht2
    rw [h1]
    linarith [add_div (k : ℝ) 1 (n : ℝ)]
  have hlt : 1 / (n : ℝ) < δ := by
    rw [div_lt_iff₀ (Nat.cast_pos.mpr hn_pos)]
    have := (div_lt_iff₀ hδ_pos).mp hn
    linarith
  exact lt_of_le_of_lt hle hlt

noncomputable def evalGridPrefix (γ : C(I, WithUpperSet P)) {n : ℕ} (hn : IsGoodGrid γ n) :
    (j : ℕ) → j ≤ n →
    EdgeQuot P (WithUpperSet.ofUpperSet (γ (gridPt n 0)))
      (WithUpperSet.ofUpperSet (γ (gridPt n j)))
  | 0, _ => EdgeQuot.refl _
  | j + 1, hj =>
    let hm := (hn.2 j hj).choose_spec
    EdgeQuot.trans (evalGridPrefix γ hn j (Nat.le_of_lt hj))
      (EdgeQuot.vpath (hm _ ⟨le_rfl, gridPt_mono n (Nat.le_succ j)⟩)
        (hm _ ⟨gridPt_mono n (Nat.le_succ j), le_rfl⟩))

noncomputable def evalGrid (γ : C(I, WithUpperSet P)) {n : ℕ} (hn : IsGoodGrid γ n) :
    EdgeQuot P (WithUpperSet.ofUpperSet (γ 0)) (WithUpperSet.ofUpperSet (γ 1)) :=
  (evalGridPrefix γ hn n le_rfl).cast
    (congrArg (fun t => WithUpperSet.ofUpperSet (γ t)) (gridPt_zero n))
    (congrArg (fun t => WithUpperSet.ofUpperSet (γ t)) (gridPt_self hn.1))

lemma isGoodGrid_mul {γ : C(I, WithUpperSet P)} {n d : ℕ} (hn : IsGoodGrid γ n) (hd : 0 < d) :
    IsGoodGrid γ (n * d) := by
  refine ⟨Nat.mul_pos hn.1 hd, fun k hk => ?_⟩
  have hk_div : k / d < n := Nat.div_lt_of_lt_mul (by rwa [Nat.mul_comm])
  obtain ⟨m, hm⟩ := hn.2 (k / d) hk_div
  refine ⟨m, fun t ht => hm t ⟨?_, ?_⟩⟩
  · calc gridPt n (k / d) = gridPt (n * d) ((k / d) * d) := (gridPt_mul n d (k / d) hd).symm
      _ ≤ gridPt (n * d) k := gridPt_mono (n * d) (Nat.div_mul_le_self k d)
      _ ≤ t := ht.1
  · have h2 : k + 1 ≤ (k / d + 1) * d := by
      have := Nat.lt_mul_div_succ k hd; rw [Nat.mul_comm] at this; exact this
    calc t ≤ gridPt (n * d) (k + 1) := ht.2
      _ ≤ gridPt (n * d) ((k / d + 1) * d) := gridPt_mono (n * d) h2
      _ = gridPt n (k / d + 1) := gridPt_mul n d (k / d + 1) hd

lemma evalGridPrefix_congr_idx (γ : C(I, WithUpperSet P)) {n : ℕ} (hn : IsGoodGrid γ n)
    {j₁ j₂ : ℕ} (h : j₁ = j₂) (hj₁ : j₁ ≤ n) (hj₂ : j₂ ≤ n) :
    (evalGridPrefix γ hn j₁ hj₁).cast rfl (by rw [h]) = evalGridPrefix γ hn j₂ hj₂ := by
  subst h; rfl

lemma evalGridPrefix_mul (γ : C(I, WithUpperSet P)) {n d : ℕ}
    (hn : IsGoodGrid γ n) (hd : 0 < d) (hnd : IsGoodGrid γ (n * d)) :
    ∀ (j : ℕ) (hj : j ≤ n),
      (evalGridPrefix γ hnd (j * d) (Nat.mul_le_mul_right d hj)).cast
        (congrArg (fun t => WithUpperSet.ofUpperSet (γ t)) (by rw [gridPt_zero, gridPt_zero]))
        (congrArg (fun t => WithUpperSet.ofUpperSet (γ t)) (gridPt_mul n d j hd)) =
      evalGridPrefix γ hn j hj := by
  intro j
  induction j with
  | zero =>
    intro hj
    have hc := evalGridPrefix_congr_idx γ hnd (Nat.zero_mul d) (Nat.mul_le_mul_right d hj) (Nat.zero_le _)
    have h0 : evalGridPrefix γ hnd 0 (Nat.zero_le _) = EdgeQuot.refl _ := rfl
    rw [h0] at hc
    have h0eq : WithUpperSet.ofUpperSet (γ (gridPt (n * d) 0)) =
        WithUpperSet.ofUpperSet (γ (gridPt n 0)) := by rw [gridPt_zero, gridPt_zero]
    have h1 := congrArg (fun x => x.cast h0eq h0eq) hc
    rw [EdgeQuot.cast_cast] at h1
    exact h1.trans (EdgeQuot.cast_refl h0eq)
  | succ j ih =>
    intro hj
    let m : P := (hn.2 j hj).choose
    have hm : ∀ t ∈ Set.Icc (gridPt n j) (gridPt n (j + 1)),
        m ≤ WithUpperSet.ofUpperSet (γ t) := (hn.2 j hj).choose_spec
    have hm_sub : ∀ r ≤ d, m ≤ WithUpperSet.ofUpperSet (γ (gridPt (n * d) (j * d + r))) := by
      intro r hr
      refine hm _ ⟨?_, ?_⟩
      · rw [← gridPt_mul n d j hd]; exact gridPt_mono (n * d) (Nat.le_add_right _ _)
      · rw [← gridPt_mul n d (j + 1) hd]; exact gridPt_mono (n * d) (by nlinarith)
    have hstep : ∀ (r : ℕ) (hr : r ≤ d),
        evalGridPrefix γ hnd (j * d + r) (by nlinarith) =
          EdgeQuot.trans (evalGridPrefix γ hnd (j * d) (Nat.mul_le_mul_right d (Nat.le_of_lt hj)))
            (EdgeQuot.vpath (hm_sub 0 (Nat.zero_le d)) (hm_sub r hr)) := by
      intro r
      induction r with
      | zero =>
        intro hr
        rw [EdgeQuot.vpath_self, EdgeQuot.trans_refl]
        rfl
      | succ r ihr =>
        intro hr
        have hprev := ihr (Nat.le_of_lt hr)
        change EdgeQuot.trans (evalGridPrefix γ hnd (j * d + r) _) _ = _
        rw [hprev, EdgeQuot.trans_assoc]
        congr 1
        have hv : EdgeQuot.vpath
            ((hnd.2 (j * d + r) (by nlinarith)).choose_spec _ ⟨le_rfl, gridPt_mono (n * d) (Nat.le_succ _)⟩)
            ((hnd.2 (j * d + r) (by nlinarith)).choose_spec _ ⟨gridPt_mono (n * d) (Nat.le_succ _), le_rfl⟩) =
            EdgeQuot.vpath (hm_sub r (Nat.le_of_lt hr)) (hm_sub (r + 1) hr) := by
          apply vpath_eq_of_lowerBound_Icc (f := γ) (gridPt_mono (n * d) (Nat.le_succ _))
            (hnd.2 (j * d + r) (by nlinarith)).choose_spec
          intro t ht
          refine hm t ⟨?_, ?_⟩
          · rw [← gridPt_mul n d j hd]
            exact (gridPt_mono (n * d) (Nat.le_add_right _ _)).trans ht.1
          · rw [← gridPt_mul n d (j + 1) hd]
            exact ht.2.trans (gridPt_mono (n * d) (by nlinarith))
        rw [hv, EdgeQuot.vpath_trans_vpath]
    have hfull := hstep d le_rfl
    have h0eq : WithUpperSet.ofUpperSet (γ (gridPt (n * d) 0)) =
        WithUpperSet.ofUpperSet (γ (gridPt n 0)) := by rw [gridPt_zero, gridPt_zero]
    have hjeq : WithUpperSet.ofUpperSet (γ (gridPt (n * d) (j * d))) =
        WithUpperSet.ofUpperSet (γ (gridPt n j)) := by rw [gridPt_mul n d j hd]
    have hj1eq : WithUpperSet.ofUpperSet (γ (gridPt (n * d) (j * d + d))) =
        WithUpperSet.ofUpperSet (γ (gridPt n (j + 1))) := by
      rw [← Nat.succ_mul, gridPt_mul n d (j + 1) hd]
    have hcast_eq :
        (evalGridPrefix γ hnd ((j + 1) * d) (Nat.mul_le_mul_right d hj)).cast h0eq
          (congrArg (fun t => WithUpperSet.ofUpperSet (γ t)) (gridPt_mul n d (j + 1) hd)) =
        (evalGridPrefix γ hnd (j * d + d) (by nlinarith)).cast h0eq hj1eq := by
      have hc := evalGridPrefix_congr_idx γ hnd (Nat.succ_mul j d) (Nat.mul_le_mul_right d hj) (by nlinarith)
      rw [← hc, EdgeQuot.cast_cast]
    rw [hcast_eq, hfull, EdgeQuot.cast_trans _ _ h0eq hjeq hj1eq, ih (Nat.le_of_lt hj)]
    change EdgeQuot.trans (evalGridPrefix γ hn j (Nat.le_of_lt hj)) _ =
      EdgeQuot.trans (evalGridPrefix γ hn j (Nat.le_of_lt hj)) _
    congr 1
    exact EdgeQuot.cast_vpath (hm_sub 0 (Nat.zero_le d)) (hm_sub d le_rfl) hjeq hj1eq

lemma evalGrid_eq (γ : C(I, WithUpperSet P)) {n₁ n₂ : ℕ}
    (h₁ : IsGoodGrid γ n₁) (h₂ : IsGoodGrid γ n₂) :
    evalGrid γ h₁ = evalGrid γ h₂ := by
  have h₁₂ : IsGoodGrid γ (n₁ * n₂) := isGoodGrid_mul h₁ h₂.1
  have h₂₁ : IsGoodGrid γ (n₂ * n₁) := isGoodGrid_mul h₂ h₁.1
  have e1 : evalGrid γ h₁₂ = evalGrid γ h₁ := by
    have h := evalGridPrefix_mul γ h₁ h₂.1 h₁₂ n₁ le_rfl
    unfold evalGrid
    rw [← h, EdgeQuot.cast_cast]
  have e2 : evalGrid γ h₂₁ = evalGrid γ h₂ := by
    have h := evalGridPrefix_mul γ h₂ h₁.1 h₂₁ n₂ le_rfl
    unfold evalGrid
    rw [← h, EdgeQuot.cast_cast]
  have e12 : evalGrid γ h₁₂ = evalGrid γ h₂₁ := by
    have hcomm : n₁ * n₂ = n₂ * n₁ := Nat.mul_comm n₁ n₂
    clear e1 e2
    revert h₁₂ h₂₁
    rw [hcomm]
    intro _ _
    rfl
  exact e1.symm.trans (e12.trans e2)

noncomputable def fromContinuous (γ : C(I, WithUpperSet P)) :
    EdgeQuot P (WithUpperSet.ofUpperSet (γ 0)) (WithUpperSet.ofUpperSet (γ 1)) :=
  evalGrid γ (exists_isGoodGrid γ).choose_spec

lemma fromContinuous_eq_evalGrid (γ : C(I, WithUpperSet P)) {n : ℕ} (hn : IsGoodGrid γ n) :
    fromContinuous γ = evalGrid γ hn :=
  evalGrid_eq γ _ hn

lemma fromContinuous_of_lowerBound (γ : C(I, WithUpperSet P)) {m : P}
    (hm : ∀ t : I, m ≤ WithUpperSet.ofUpperSet (γ t)) :
    fromContinuous γ = EdgeQuot.vpath (hm 0) (hm 1) := by
  have h1 : IsGoodGrid γ 1 := ⟨Nat.one_pos, fun _ _ => ⟨m, fun t _ => hm t⟩⟩
  rw [fromContinuous_eq_evalGrid _ h1]
  change (EdgeQuot.trans (EdgeQuot.refl _) (EdgeQuot.vpath _ _)).cast _ _ = _
  rw [EdgeQuot.refl_trans]
  have hv := vpath_eq_of_lowerBound_Icc (f := γ) (a := gridPt 1 0) (b := gridPt 1 1)
    (gridPt_mono 1 (Nat.zero_le 1)) (h1.2 0 Nat.one_pos).choose_spec (fun t _ => hm t)
  rw [hv]
  exact EdgeQuot.cast_vpath (hm (gridPt 1 0)) (hm (gridPt 1 1))
    (congrArg (fun t => WithUpperSet.ofUpperSet (γ t)) (gridPt_zero 1))
    (congrArg (fun t => WithUpperSet.ofUpperSet (γ t)) (gridPt_self Nat.one_pos))

lemma fromContinuous_const (a : P) :
    fromContinuous (ContinuousMap.const I (WithUpperSet.toUpperSet a)) = EdgeQuot.refl a := by
  rw [fromContinuous_of_lowerBound _ (fun _ => le_rfl)]
  exact EdgeQuot.vpath_self le_rfl

lemma path_source_of {a b : P}
    (p : Path (WithUpperSet.toUpperSet a) (WithUpperSet.toUpperSet b)) :
    WithUpperSet.ofUpperSet (p.toContinuousMap 0) = a :=
  congrArg WithUpperSet.ofUpperSet p.source

lemma path_target_of {a b : P}
    (p : Path (WithUpperSet.toUpperSet a) (WithUpperSet.toUpperSet b)) :
    WithUpperSet.ofUpperSet (p.toContinuousMap 1) = b :=
  congrArg WithUpperSet.ofUpperSet p.target

noncomputable def fromPath {a b : P}
    (p : Path (WithUpperSet.toUpperSet a) (WithUpperSet.toUpperSet b)) : EdgeQuot P a b :=
  (fromContinuous p.toContinuousMap).cast (path_source_of p) (path_target_of p)

/-- Discretization respects `Path.trans`. -/
lemma fromPath_trans {a b c : P}
    (p : Path (WithUpperSet.toUpperSet a) (WithUpperSet.toUpperSet b))
    (q : Path (WithUpperSet.toUpperSet b) (WithUpperSet.toUpperSet c)) :
    fromPath (p.trans q) = EdgeQuot.trans (fromPath p) (fromPath q) := by
  obtain ⟨np, hnp⟩ := exists_isGoodGrid p.toContinuousMap
  obtain ⟨nq, hnq⟩ := exists_isGoodGrid q.toContinuousMap
  let n := np * nq
  have hp : IsGoodGrid p.toContinuousMap n := isGoodGrid_mul hnp hnq.1
  have hq : IsGoodGrid q.toContinuousMap n := by
    simpa [n, Nat.mul_comm] using isGoodGrid_mul hnq hnp.1
  have hn_pos : 0 < n := hp.1
  -- Helpers relating `gridPt (2 * n)` with `gridPt n`
  have hhalf_left : ∀ k ≤ n, (gridPt (2 * n) k : ℝ) ≤ 1 / 2 := by
    intro k hk
    rw [gridPt_val (Nat.mul_pos two_pos hn_pos) (by omega)]
    rw [div_le_div_iff₀ (Nat.cast_pos.mpr (Nat.mul_pos two_pos hn_pos)) two_pos]
    push_cast; linarith [show (k : ℝ) ≤ (n : ℝ) from Nat.cast_le.mpr hk]
  have hhalf_right : ∀ k, n ≤ k → k ≤ 2 * n → 1 / 2 ≤ (gridPt (2 * n) k : ℝ) := by
    intro k hnk hk
    rw [gridPt_val (Nat.mul_pos two_pos hn_pos) hk]
    rw [div_le_div_iff₀ two_pos (Nat.cast_pos.mpr (Nat.mul_pos two_pos hn_pos))]
    push_cast; linarith [show (n : ℝ) ≤ (k : ℝ) from Nat.cast_le.mpr hnk]
  have hp_eq : ∀ (t : I) (ht : (t : ℝ) ≤ 1 / 2),
      (p.trans q) t = p ⟨2 * (t : ℝ), by constructor <;> linarith [t.2.1, ht]⟩ := by
    intro t ht; simp [Path.trans_apply, show (t : ℝ) ≤ 2⁻¹ by linarith]
  have hq_eq : ∀ (t : I) (ht : 1 / 2 ≤ (t : ℝ)),
      (p.trans q) t = q ⟨2 * (t : ℝ) - 1, by constructor <;> linarith [t.2.2, ht]⟩ := by
    intro t ht
    by_cases hlt : (t : ℝ) = 1 / 2
    · have ht1 : (⟨2 * (t : ℝ), by constructor <;> linarith [t.2.1]⟩ : I) = 1 := by
        ext; change 2 * (t : ℝ) = 1; linarith
      have ht0 : (⟨2 * (t : ℝ) - 1, by constructor <;> linarith [t.2.2]⟩ : I) = 0 := by
        ext; change 2 * (t : ℝ) - 1 = 0; linarith
      simp [Path.trans_apply, show (t : ℝ) ≤ 2⁻¹ by linarith, ht1, ht0]
    · have hnot : ¬ ((t : ℝ) ≤ 2⁻¹) := by
        have : 1 / 2 < (t : ℝ) := lt_of_le_of_ne ht (Ne.symm hlt)
        linarith
      simp [Path.trans_apply, hnot]
  have hpq_good : IsGoodGrid (p.trans q).toContinuousMap (2 * n) := by
    refine ⟨Nat.mul_pos two_pos hn_pos, fun k hk => ?_⟩
    by_cases hkn : k < n
    · obtain ⟨m, hm⟩ := hp.2 k hkn
      refine ⟨m, fun t ht => ?_⟩
      have ht_half : (t : ℝ) ≤ 1 / 2 := le_trans ht.2 (hhalf_left (k + 1) hkn)
      change m ≤ WithUpperSet.ofUpperSet ((p.trans q) t)
      rw [hp_eq t ht_half]
      refine hm ⟨2 * (t : ℝ), by constructor <;> linarith [t.2.1]⟩ ⟨?_, ?_⟩
      · change (gridPt n k : ℝ) ≤ 2 * (t : ℝ)
        rw [gridPt_val hn_pos (Nat.le_of_lt hkn)]
        have ht1 : (gridPt (2 * n) k : ℝ) ≤ (t : ℝ) := ht.1
        rw [gridPt_val (Nat.mul_pos two_pos hn_pos) (by omega)] at ht1
        have hpos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr hn_pos
        push_cast at ht1
        rw [div_le_iff₀ hpos]
        have := (div_le_iff₀ (by positivity : (0 : ℝ) < 2 * (n : ℝ))).mp ht1
        linarith
      · change 2 * (t : ℝ) ≤ (gridPt n (k + 1) : ℝ)
        rw [gridPt_val hn_pos hkn]
        have ht2 : (t : ℝ) ≤ (gridPt (2 * n) (k + 1) : ℝ) := ht.2
        rw [gridPt_val (Nat.mul_pos two_pos hn_pos) (by omega)] at ht2
        have hpos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr hn_pos
        push_cast at ht2 ⊢
        rw [le_div_iff₀ hpos]
        have := (le_div_iff₀ (by positivity : (0 : ℝ) < 2 * (n : ℝ))).mp ht2
        linarith
    · have hnk : n ≤ k := Nat.le_of_not_lt hkn
      have hk' : k - n < n := by omega
      obtain ⟨m, hm⟩ := hq.2 (k - n) hk'
      refine ⟨m, fun t ht => ?_⟩
      have ht_half : 1 / 2 ≤ (t : ℝ) := le_trans (hhalf_right k hnk (by omega)) ht.1
      change m ≤ WithUpperSet.ofUpperSet ((p.trans q) t)
      rw [hq_eq t ht_half]
      refine hm ⟨2 * (t : ℝ) - 1, by constructor <;> linarith [t.2.2]⟩ ⟨?_, ?_⟩
      · change (gridPt n (k - n) : ℝ) ≤ 2 * (t : ℝ) - 1
        rw [gridPt_val hn_pos (Nat.le_of_lt hk')]
        have ht1 : (gridPt (2 * n) k : ℝ) ≤ (t : ℝ) := ht.1
        rw [gridPt_val (Nat.mul_pos two_pos hn_pos) (by omega)] at ht1
        have hpos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr hn_pos
        rw [Nat.cast_sub hnk]
        push_cast at ht1
        rw [div_le_iff₀ hpos]
        have := (div_le_iff₀ (by positivity : (0 : ℝ) < 2 * (n : ℝ))).mp ht1
        linarith
      · change 2 * (t : ℝ) - 1 ≤ (gridPt n (k - n + 1) : ℝ)
        rw [gridPt_val hn_pos hk']
        have ht2 : (t : ℝ) ≤ (gridPt (2 * n) (k + 1) : ℝ) := ht.2
        rw [gridPt_val (Nat.mul_pos two_pos hn_pos) (by omega)] at ht2
        have hpos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr hn_pos
        push_cast [Nat.cast_sub hnk] at ht2 ⊢
        rw [le_div_iff₀ hpos]
        have := (le_div_iff₀ (by positivity : (0 : ℝ) < 2 * (n : ℝ))).mp ht2
        linarith
  -- Now compare `evalGridPrefix` for `p.trans q` on `[0..n]` with `p`, and `[n..2n]` with `q`
  have hpt_left : ∀ j ≤ n, (p.trans q) (gridPt (2 * n) j) = p (gridPt n j) := by
    intro j hj
    rw [hp_eq _ (hhalf_left j hj)]
    congr 1; apply Subtype.ext
    change 2 * (gridPt (2 * n) j : ℝ) = (gridPt n j : ℝ)
    rw [gridPt_val (Nat.mul_pos two_pos hn_pos) (by omega), gridPt_val hn_pos hj]
    push_cast; field_simp
  have hpt_right : ∀ j ≤ n, (p.trans q) (gridPt (2 * n) (n + j)) = q (gridPt n j) := by
    intro j hj
    rw [hq_eq _ (hhalf_right (n + j) (Nat.le_add_right n j) (by omega))]
    congr 1; apply Subtype.ext
    change 2 * (gridPt (2 * n) (n + j) : ℝ) - 1 = (gridPt n j : ℝ)
    rw [gridPt_val (Nat.mul_pos two_pos hn_pos) (by omega), gridPt_val hn_pos hj]
    push_cast; field_simp; ring
  have hpref_left : ∀ (j : ℕ) (hj : j ≤ n),
      (evalGridPrefix (p.trans q).toContinuousMap hpq_good j (by omega)).cast
        (congrArg WithUpperSet.ofUpperSet (hpt_left 0 (Nat.zero_le n)))
        (congrArg WithUpperSet.ofUpperSet (hpt_left j hj)) =
      evalGridPrefix p.toContinuousMap hp j hj := by
    intro j
    induction j with
    | zero =>
      intro _; exact EdgeQuot.cast_refl _
    | succ j ih =>
      intro hj
      change (EdgeQuot.trans (evalGridPrefix (p.trans q).toContinuousMap hpq_good j _) _).cast _ _ =
        EdgeQuot.trans (evalGridPrefix p.toContinuousMap hp j _) _
      rw [EdgeQuot.cast_trans _ _
        (congrArg WithUpperSet.ofUpperSet (hpt_left 0 (Nat.zero_le n)))
        (congrArg WithUpperSet.ofUpperSet (hpt_left j (Nat.le_of_lt hj)))
        (congrArg WithUpperSet.ofUpperSet (hpt_left (j + 1) hj))]
      rw [ih (Nat.le_of_lt hj)]
      congr 1
      let m := (hp.2 j hj).choose
      have hm_pq : ∀ t ∈ Set.Icc (gridPt (2 * n) j) (gridPt (2 * n) (j + 1)),
          m ≤ WithUpperSet.ofUpperSet ((p.trans q) t) := by
        intro t ht
        have ht_half : (t : ℝ) ≤ 1 / 2 := le_trans ht.2 (hhalf_left (j + 1) hj)
        rw [hp_eq t ht_half]
        refine (hp.2 j hj).choose_spec ⟨2 * (t : ℝ), by constructor <;> linarith [t.2.1]⟩ ⟨?_, ?_⟩
        · change (gridPt n j : ℝ) ≤ 2 * (t : ℝ)
          rw [gridPt_val hn_pos (Nat.le_of_lt hj)]
          have ht1 : (gridPt (2 * n) j : ℝ) ≤ (t : ℝ) := ht.1
          rw [gridPt_val (Nat.mul_pos two_pos hn_pos) (by omega)] at ht1
          have hpos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr hn_pos
          push_cast at ht1
          rw [div_le_iff₀ hpos]
          have := (div_le_iff₀ (by positivity : (0 : ℝ) < 2 * (n : ℝ))).mp ht1
          linarith
        · change 2 * (t : ℝ) ≤ (gridPt n (j + 1) : ℝ)
          rw [gridPt_val hn_pos hj]
          have ht2 : (t : ℝ) ≤ (gridPt (2 * n) (j + 1) : ℝ) := ht.2
          rw [gridPt_val (Nat.mul_pos two_pos hn_pos) (by omega)] at ht2
          have hpos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr hn_pos
          push_cast at ht2 ⊢
          rw [le_div_iff₀ hpos]
          have := (le_div_iff₀ (by positivity : (0 : ℝ) < 2 * (n : ℝ))).mp ht2
          linarith
      have hv := vpath_eq_of_lowerBound_Icc (f := (p.trans q).toContinuousMap)
        (gridPt_mono (2 * n) (Nat.le_succ j))
        (hpq_good.2 j (by omega)).choose_spec hm_pq
      rw [hv]
      exact EdgeQuot.cast_vpath _ _
        (congrArg WithUpperSet.ofUpperSet (hpt_left j (Nat.le_of_lt hj)))
        (congrArg WithUpperSet.ofUpperSet (hpt_left (j + 1) hj))
  have hpref_right : ∀ (j : ℕ) (hj : j ≤ n),
      (evalGridPrefix (p.trans q).toContinuousMap hpq_good (n + j) (by omega)).cast
        (congrArg WithUpperSet.ofUpperSet (hpt_left 0 (Nat.zero_le n)))
        (congrArg WithUpperSet.ofUpperSet (hpt_right j hj)) =
      EdgeQuot.trans
        ((evalGridPrefix p.toContinuousMap hp n le_rfl).cast rfl
          (congrArg WithUpperSet.ofUpperSet
            (show p.toContinuousMap (gridPt n n) = q.toContinuousMap (gridPt n 0) by
              change p (gridPt n n) = q (gridPt n 0)
              rw [gridPt_self hn_pos, p.target, gridPt_zero n, q.source])))
        (evalGridPrefix q.toContinuousMap hq j hj) := by
    intro j
    induction j with
    | zero =>
      intro _
      have h0 := hpref_left n le_rfl
      change (evalGridPrefix (p.trans q).toContinuousMap hpq_good n _).cast _ _ =
        EdgeQuot.trans ((evalGridPrefix p.toContinuousMap hp n le_rfl).cast rfl _) (EdgeQuot.refl _)
      rw [EdgeQuot.trans_refl, ← h0, EdgeQuot.cast_cast]
    | succ j ih =>
      intro hj
      change (EdgeQuot.trans (evalGridPrefix (p.trans q).toContinuousMap hpq_good (n + j) _) _).cast _ _ =
        EdgeQuot.trans _ (EdgeQuot.trans (evalGridPrefix q.toContinuousMap hq j _) _)
      rw [EdgeQuot.cast_trans _ _
        (congrArg WithUpperSet.ofUpperSet (hpt_left 0 (Nat.zero_le n)))
        (congrArg WithUpperSet.ofUpperSet (hpt_right j (Nat.le_of_lt hj)))
        (congrArg WithUpperSet.ofUpperSet (hpt_right (j + 1) hj))]
      rw [ih (Nat.le_of_lt hj), EdgeQuot.trans_assoc]
      congr 1
      let m := (hq.2 j hj).choose
      have hm_pq : ∀ t ∈ Set.Icc (gridPt (2 * n) (n + j)) (gridPt (2 * n) (n + j + 1)),
          m ≤ WithUpperSet.ofUpperSet ((p.trans q) t) := by
        intro t ht
        have ht_half : 1 / 2 ≤ (t : ℝ) := le_trans (hhalf_right (n + j) (Nat.le_add_right n j) (by omega)) ht.1
        rw [hq_eq t ht_half]
        refine (hq.2 j hj).choose_spec ⟨2 * (t : ℝ) - 1, by constructor <;> linarith [t.2.2]⟩ ⟨?_, ?_⟩
        · change (gridPt n j : ℝ) ≤ 2 * (t : ℝ) - 1
          rw [gridPt_val hn_pos (Nat.le_of_lt hj)]
          have ht1 : (gridPt (2 * n) (n + j) : ℝ) ≤ (t : ℝ) := ht.1
          rw [gridPt_val (Nat.mul_pos two_pos hn_pos) (by omega)] at ht1
          have hpos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr hn_pos
          push_cast at ht1
          rw [div_le_iff₀ hpos]
          have := (div_le_iff₀ (by positivity : (0 : ℝ) < 2 * (n : ℝ))).mp ht1
          linarith
        · change 2 * (t : ℝ) - 1 ≤ (gridPt n (j + 1) : ℝ)
          rw [gridPt_val hn_pos hj]
          have ht2 : (t : ℝ) ≤ (gridPt (2 * n) (n + j + 1) : ℝ) := ht.2
          rw [gridPt_val (Nat.mul_pos two_pos hn_pos) (by omega)] at ht2
          have hpos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr hn_pos
          push_cast at ht2 ⊢
          rw [le_div_iff₀ hpos]
          have := (le_div_iff₀ (by positivity : (0 : ℝ) < 2 * (n : ℝ))).mp ht2
          linarith
      have hv := vpath_eq_of_lowerBound_Icc (f := (p.trans q).toContinuousMap)
        (gridPt_mono (2 * n) (Nat.le_succ (n + j)))
        (hpq_good.2 (n + j) (by omega)).choose_spec hm_pq
      rw [hv]
      congr 1
      exact EdgeQuot.cast_vpath _ _
        (congrArg WithUpperSet.ofUpperSet (hpt_right j (Nat.le_of_lt hj)))
        (congrArg WithUpperSet.ofUpperSet (hpt_right (j + 1) hj))
  -- Assemble from `hpref_right n le_rfl`
  unfold fromPath
  rw [fromContinuous_eq_evalGrid _ hpq_good, fromContinuous_eq_evalGrid _ hp,
    fromContinuous_eq_evalGrid _ hq]
  unfold evalGrid
  have hr := hpref_right n le_rfl
  have hc2n := evalGridPrefix_congr_idx (p.trans q).toContinuousMap hpq_good (Nat.two_mul n) le_rfl (by omega)
  have hcast_lhs :
      ((evalGridPrefix (p.trans q).toContinuousMap hpq_good (2 * n) le_rfl).cast
        (congrArg (fun t => WithUpperSet.ofUpperSet ((p.trans q) t)) (gridPt_zero (2 * n)))
        (congrArg (fun t => WithUpperSet.ofUpperSet ((p.trans q) t)) (gridPt_self (Nat.mul_pos two_pos hn_pos)))).cast
        (path_source_of (p.trans q)) (path_target_of (p.trans q)) =
      ((evalGridPrefix (p.trans q).toContinuousMap hpq_good (n + n) (by omega)).cast
        (congrArg WithUpperSet.ofUpperSet (hpt_left 0 (Nat.zero_le n)))
        (congrArg WithUpperSet.ofUpperSet (hpt_right n le_rfl))).cast
        (by rw [gridPt_zero n, p.source]; rfl)
        (by rw [gridPt_self hn_pos, q.target]; rfl) := by
    rw [← hc2n]
    simp only [EdgeQuot.cast_cast]
  calc ((evalGridPrefix (p.trans q).toContinuousMap hpq_good (2 * n) le_rfl).cast _ _).cast _ _
      = ((evalGridPrefix (p.trans q).toContinuousMap hpq_good (n + n) (by omega)).cast
          (congrArg WithUpperSet.ofUpperSet (hpt_left 0 (Nat.zero_le n)))
          (congrArg WithUpperSet.ofUpperSet (hpt_right n le_rfl))).cast
          (by rw [gridPt_zero n, p.source]; rfl)
          (by rw [gridPt_self hn_pos, q.target]; rfl) := hcast_lhs
    _ = (EdgeQuot.trans
          ((evalGridPrefix p.toContinuousMap hp n le_rfl).cast rfl
            (congrArg WithUpperSet.ofUpperSet
              (show p.toContinuousMap (gridPt n n) = q.toContinuousMap (gridPt n 0) by
                change p (gridPt n n) = q (gridPt n 0)
                rw [gridPt_self hn_pos, p.target, gridPt_zero n, q.source])))
          (evalGridPrefix q.toContinuousMap hq n le_rfl)).cast _ _ := by rw [hr]
    _ = EdgeQuot.trans
          (((evalGridPrefix p.toContinuousMap hp n le_rfl).cast _ _).cast _ _)
          (((evalGridPrefix q.toContinuousMap hq n le_rfl).cast _ _).cast _ _) := by
        rw [EdgeQuot.cast_trans _ _
          (by change WithUpperSet.ofUpperSet (p (gridPt n 0)) = a; rw [gridPt_zero n, p.source]; rfl)
          (by change WithUpperSet.ofUpperSet (q (gridPt n 0)) = b; rw [gridPt_zero n, q.source]; rfl)
          (by change WithUpperSet.ofUpperSet (q (gridPt n n)) = c; rw [gridPt_self hn_pos, q.target]; rfl)]
        simp only [EdgeQuot.cast_cast]

/-- Discretization is invariant under `Path.Homotopy`. -/
lemma fromPath_eq_of_homotopic {a b : P}
    {p q : Path (WithUpperSet.toUpperSet a) (WithUpperSet.toUpperSet b)}
    (h : p.Homotopic q) : fromPath p = fromPath q := by
  obtain ⟨F⟩ := h
  -- Lebesgue number lemma on `I × I` for `F`
  let c : (I × I) → Set (I × I) := fun x₀ =>
    F ⁻¹' { y | WithUpperSet.ofUpperSet (F x₀) ≤ WithUpperSet.ofUpperSet y }
  have hc₁ : ∀ x₀, IsOpen (c x₀) := fun x₀ => by
    refine IsOpen.preimage F.continuous ?_
    rw [isOpen_withUpperSet_iff]
    intro x y hxy hx; exact hx.trans hxy
  have hc₂ : Set.univ ⊆ ⋃ x₀, c x₀ := fun x _ => Set.mem_iUnion.mpr ⟨x, le_rfl⟩
  obtain ⟨δ, hδ_pos, hball⟩ := lebesgue_number_lemma_of_metric isCompact_univ hc₁ hc₂
  obtain ⟨n, hn⟩ := exists_nat_gt (1 / δ)
  have hn_pos : 0 < n := Nat.cast_pos.mp (lt_trans (one_div_pos.mpr hδ_pos) hn)
  have hsq : ∀ (i j : ℕ), i < n → j < n →
      ∃ m : P, ∀ x ∈ Set.Icc (gridPt n i) (gridPt n (i + 1)) ×ˢ
          Set.Icc (gridPt n j) (gridPt n (j + 1)),
        m ≤ WithUpperSet.ofUpperSet (F x) := by
    intro i j hi hj
    obtain ⟨x₀, hx₀⟩ := hball (gridPt n i, gridPt n j) trivial
    refine ⟨WithUpperSet.ofUpperSet (F x₀), fun x hx => hx₀ ?_⟩
    rw [Metric.mem_ball, Prod.dist_eq, max_lt_iff]
    have hlt : 1 / (n : ℝ) < δ := by
      rw [div_lt_iff₀ (Nat.cast_pos.mpr hn_pos)]
      have := (div_lt_iff₀ hδ_pos).mp hn
      linarith
    have hdist : ∀ (k : ℕ) (hk : k < n) (t : I),
        t ∈ Set.Icc (gridPt n k) (gridPt n (k + 1)) → dist t (gridPt n k) < δ := by
      intro k hk t ht
      rw [Subtype.dist_eq, Real.dist_eq,
        abs_of_nonneg (sub_nonneg.mpr (show (gridPt n k : ℝ) ≤ (t : ℝ) from ht.1))]
      have h1 := gridPt_val hn_pos (Nat.le_of_lt hk)
      have h2 := gridPt_val hn_pos hk
      have ht2 : (t : ℝ) ≤ (gridPt n (k + 1) : ℝ) := ht.2
      rw [h2, Nat.cast_succ] at ht2
      rw [h1]
      have hle : (t : ℝ) - (k : ℝ) / (n : ℝ) ≤ 1 / (n : ℝ) := by linarith [add_div (k : ℝ) 1 (n : ℝ)]
      exact lt_of_le_of_lt hle hlt
    exact ⟨hdist i hi x.1 hx.1, hdist j hj x.2 hx.2⟩
  -- For each row `i ≤ n`, `F.eval (gridPt n i)` has `IsGoodGrid _ n`
  have hrow_good : ∀ (i : ℕ), i ≤ n → IsGoodGrid (F.eval (gridPt n i)).toContinuousMap n := by
    intro i hi
    refine ⟨hn_pos, fun j hj => ?_⟩
    by_cases hilt : i < n
    · obtain ⟨m, hm⟩ := hsq i j hilt hj
      exact ⟨m, fun t ht => hm (gridPt n i, t) ⟨⟨le_rfl, gridPt_mono n (Nat.le_succ i)⟩, ht⟩⟩
    · have hi_eq : i = n := le_antisymm hi (Nat.le_of_not_lt hilt)
      subst i
      obtain ⟨m, hm⟩ := hsq (n - 1) j (Nat.sub_lt hn_pos Nat.one_pos) hj
      refine ⟨m, fun t ht => hm (gridPt n n, t) ⟨⟨?_, ?_⟩, ht⟩⟩
      · exact gridPt_mono n (Nat.sub_le n 1)
      · rw [Nat.sub_add_cancel hn_pos]
  -- Adjacent rows `i` and `i + 1` have equal `fromPath (F.eval (gridPt n _))`
  have hrow_step : ∀ (i : ℕ) (hi : i < n),
      fromPath (F.eval (gridPt n i)) = fromPath (F.eval (gridPt n (i + 1))) := by
    intro i hi
    let colPath (j : ℕ) : C(I, WithUpperSet P) :=
      ⟨fun s => F (s, gridPt n j), F.continuous.comp (continuous_id.prodMk continuous_const)⟩
    have hv_good : ∀ (j : ℕ), j ≤ n →
        ∃ m : P, ∀ s ∈ Set.Icc (gridPt n i) (gridPt n (i + 1)),
          m ≤ WithUpperSet.ofUpperSet (F (s, gridPt n j)) := by
      intro j hj
      by_cases hjlt : j < n
      · obtain ⟨m, hm⟩ := hsq i j hi hjlt
        exact ⟨m, fun s hs => hm (s, gridPt n j) ⟨hs, ⟨le_rfl, gridPt_mono n (Nat.le_succ j)⟩⟩⟩
      · have hj_eq : j = n := le_antisymm hj (Nat.le_of_not_lt hjlt)
        subst j
        obtain ⟨m, hm⟩ := hsq i (n - 1) hi (Nat.sub_lt hn_pos Nat.one_pos)
        exact ⟨m, fun s hs => hm (s, gridPt n n)
          ⟨hs, ⟨gridPt_mono n (Nat.sub_le n 1), by rw [Nat.sub_add_cancel hn_pos]⟩⟩⟩
    let vEdge (j : ℕ) (hj : j ≤ n) :
        EdgeQuot P (WithUpperSet.ofUpperSet ((F.eval (gridPt n i)).toContinuousMap (gridPt n j)))
          (WithUpperSet.ofUpperSet ((F.eval (gridPt n (i + 1))).toContinuousMap (gridPt n j))) :=
      EdgeQuot.vpath
        ((hv_good j hj).choose_spec _ ⟨le_rfl, gridPt_mono n (Nat.le_succ i)⟩)
        ((hv_good j hj).choose_spec _ ⟨gridPt_mono n (Nat.le_succ i), le_rfl⟩)
    have hind : ∀ (j : ℕ) (hj : j ≤ n),
        EdgeQuot.trans (evalGridPrefix (F.eval (gridPt n i)).toContinuousMap (hrow_good i (Nat.le_of_lt hi)) j hj)
          (vEdge j hj) =
        EdgeQuot.trans (vEdge 0 (Nat.zero_le n))
          (evalGridPrefix (F.eval (gridPt n (i + 1))).toContinuousMap (hrow_good (i + 1) hi) j hj) := by
      intro j
      induction j with
      | zero =>
        intro _
        change EdgeQuot.trans (EdgeQuot.refl _) (vEdge 0 (Nat.zero_le n)) =
          EdgeQuot.trans (vEdge 0 (Nat.zero_le n)) (EdgeQuot.refl _)
        rw [EdgeQuot.refl_trans, EdgeQuot.trans_refl]
      | succ j ih =>
        intro hj
        obtain ⟨m, hm⟩ := hsq i j hi hj
        have hbot : EdgeQuot.vpath
            (((hrow_good i (Nat.le_of_lt hi)).2 j hj).choose_spec _ ⟨le_rfl, gridPt_mono n (Nat.le_succ j)⟩)
            (((hrow_good i (Nat.le_of_lt hi)).2 j hj).choose_spec _ ⟨gridPt_mono n (Nat.le_succ j), le_rfl⟩) =
            EdgeQuot.vpath
              (hm (gridPt n i, gridPt n j) ⟨⟨le_rfl, gridPt_mono n (Nat.le_succ i)⟩, ⟨le_rfl, gridPt_mono n (Nat.le_succ j)⟩⟩)
              (hm (gridPt n i, gridPt n (j + 1)) ⟨⟨le_rfl, gridPt_mono n (Nat.le_succ i)⟩, ⟨gridPt_mono n (Nat.le_succ j), le_rfl⟩⟩) :=
          vpath_eq_of_lowerBound_Icc (f := (F.eval (gridPt n i)).toContinuousMap)
            (gridPt_mono n (Nat.le_succ j))
            (((hrow_good i (Nat.le_of_lt hi)).2 j hj).choose_spec)
            (fun t ht => hm (gridPt n i, t) ⟨⟨le_rfl, gridPt_mono n (Nat.le_succ i)⟩, ht⟩)
        have htop : EdgeQuot.vpath
            (((hrow_good (i + 1) hi).2 j hj).choose_spec _ ⟨le_rfl, gridPt_mono n (Nat.le_succ j)⟩)
            (((hrow_good (i + 1) hi).2 j hj).choose_spec _ ⟨gridPt_mono n (Nat.le_succ j), le_rfl⟩) =
            EdgeQuot.vpath
              (hm (gridPt n (i + 1), gridPt n j) ⟨⟨gridPt_mono n (Nat.le_succ i), le_rfl⟩, ⟨le_rfl, gridPt_mono n (Nat.le_succ j)⟩⟩)
              (hm (gridPt n (i + 1), gridPt n (j + 1)) ⟨⟨gridPt_mono n (Nat.le_succ i), le_rfl⟩, ⟨gridPt_mono n (Nat.le_succ j), le_rfl⟩⟩) :=
          vpath_eq_of_lowerBound_Icc (f := (F.eval (gridPt n (i + 1))).toContinuousMap)
            (gridPt_mono n (Nat.le_succ j))
            (((hrow_good (i + 1) hi).2 j hj).choose_spec)
            (fun t ht => hm (gridPt n (i + 1), t) ⟨⟨gridPt_mono n (Nat.le_succ i), le_rfl⟩, ht⟩)
        have hleft : vEdge j (Nat.le_of_lt hj) =
            EdgeQuot.vpath
              (hm (gridPt n i, gridPt n j) ⟨⟨le_rfl, gridPt_mono n (Nat.le_succ i)⟩, ⟨le_rfl, gridPt_mono n (Nat.le_succ j)⟩⟩)
              (hm (gridPt n (i + 1), gridPt n j) ⟨⟨gridPt_mono n (Nat.le_succ i), le_rfl⟩, ⟨le_rfl, gridPt_mono n (Nat.le_succ j)⟩⟩) :=
          vpath_eq_of_lowerBound_Icc (f := colPath j)
            (gridPt_mono n (Nat.le_succ i))
            ((hv_good j (Nat.le_of_lt hj)).choose_spec)
            (fun s hs => hm (s, gridPt n j) ⟨hs, ⟨le_rfl, gridPt_mono n (Nat.le_succ j)⟩⟩)
        have hright : vEdge (j + 1) hj =
            EdgeQuot.vpath
              (hm (gridPt n i, gridPt n (j + 1)) ⟨⟨le_rfl, gridPt_mono n (Nat.le_succ i)⟩, ⟨gridPt_mono n (Nat.le_succ j), le_rfl⟩⟩)
              (hm (gridPt n (i + 1), gridPt n (j + 1)) ⟨⟨gridPt_mono n (Nat.le_succ i), le_rfl⟩, ⟨gridPt_mono n (Nat.le_succ j), le_rfl⟩⟩) :=
          vpath_eq_of_lowerBound_Icc (f := colPath (j + 1))
            (gridPt_mono n (Nat.le_succ i))
            ((hv_good (j + 1) hj).choose_spec)
            (fun s hs => hm (s, gridPt n (j + 1)) ⟨hs, ⟨gridPt_mono n (Nat.le_succ j), le_rfl⟩⟩)
        have hsq_comm :
            EdgeQuot.trans
              (EdgeQuot.vpath
                (((hrow_good i (Nat.le_of_lt hi)).2 j hj).choose_spec _ ⟨le_rfl, gridPt_mono n (Nat.le_succ j)⟩)
                (((hrow_good i (Nat.le_of_lt hi)).2 j hj).choose_spec _ ⟨gridPt_mono n (Nat.le_succ j), le_rfl⟩))
              (vEdge (j + 1) hj) =
            EdgeQuot.trans (vEdge j (Nat.le_of_lt hj))
              (EdgeQuot.vpath
                (((hrow_good (i + 1) hi).2 j hj).choose_spec _ ⟨le_rfl, gridPt_mono n (Nat.le_succ j)⟩)
                (((hrow_good (i + 1) hi).2 j hj).choose_spec _ ⟨gridPt_mono n (Nat.le_succ j), le_rfl⟩)) := by
          have hm1 : m ≤ WithUpperSet.ofUpperSet (F (gridPt n i, gridPt n j)) :=
            hm (gridPt n i, gridPt n j) ⟨⟨le_rfl, gridPt_mono n (Nat.le_succ i)⟩, ⟨le_rfl, gridPt_mono n (Nat.le_succ j)⟩⟩
          have hm2 : m ≤ WithUpperSet.ofUpperSet (F (gridPt n i, gridPt n (j + 1))) :=
            hm (gridPt n i, gridPt n (j + 1)) ⟨⟨le_rfl, gridPt_mono n (Nat.le_succ i)⟩, ⟨gridPt_mono n (Nat.le_succ j), le_rfl⟩⟩
          have hm3 : m ≤ WithUpperSet.ofUpperSet (F (gridPt n (i + 1), gridPt n j)) :=
            hm (gridPt n (i + 1), gridPt n j) ⟨⟨gridPt_mono n (Nat.le_succ i), le_rfl⟩, ⟨le_rfl, gridPt_mono n (Nat.le_succ j)⟩⟩
          have hm4 : m ≤ WithUpperSet.ofUpperSet (F (gridPt n (i + 1), gridPt n (j + 1))) :=
            hm (gridPt n (i + 1), gridPt n (j + 1)) ⟨⟨gridPt_mono n (Nat.le_succ i), le_rfl⟩, ⟨gridPt_mono n (Nat.le_succ j), le_rfl⟩⟩
          exact (congrArg₂ EdgeQuot.trans hbot hright).trans
            ((EdgeQuot.vpath_trans_vpath hm1 hm2 hm4).trans
              ((EdgeQuot.vpath_trans_vpath hm1 hm3 hm4).symm.trans
                (congrArg₂ EdgeQuot.trans hleft.symm htop.symm)))
        change EdgeQuot.trans (EdgeQuot.trans (evalGridPrefix (F.eval (gridPt n i)).toContinuousMap
              (hrow_good i (Nat.le_of_lt hi)) j (Nat.le_of_lt hj)) _) (vEdge (j + 1) hj) =
          EdgeQuot.trans (vEdge 0 (Nat.zero_le n))
            (EdgeQuot.trans (evalGridPrefix (F.eval (gridPt n (i + 1))).toContinuousMap
              (hrow_good (i + 1) hi) j (Nat.le_of_lt hj)) _)
        rw [EdgeQuot.trans_assoc]
        exact (congrArg (EdgeQuot.trans _) hsq_comm).trans
          ((EdgeQuot.trans_assoc _ _ _).symm.trans
            ((congrArg (fun z => EdgeQuot.trans z _) (ih (Nat.le_of_lt hj))).trans
              (EdgeQuot.trans_assoc _ _ _)))
    have hs1 : WithUpperSet.ofUpperSet ((F.eval (gridPt n i)).toContinuousMap (gridPt n 0)) = a := by
      change WithUpperSet.ofUpperSet (F (gridPt n i, gridPt n 0)) = a
      rw [gridPt_zero, F.source]; rfl
    have hs2 : WithUpperSet.ofUpperSet ((F.eval (gridPt n (i + 1))).toContinuousMap (gridPt n 0)) = a := by
      change WithUpperSet.ofUpperSet (F (gridPt n (i + 1), gridPt n 0)) = a
      rw [gridPt_zero, F.source]; rfl
    have ht1 : WithUpperSet.ofUpperSet ((F.eval (gridPt n i)).toContinuousMap (gridPt n n)) = b := by
      change WithUpperSet.ofUpperSet (F (gridPt n i, gridPt n n)) = b
      rw [gridPt_self hn_pos, F.target]; rfl
    have ht2 : WithUpperSet.ofUpperSet ((F.eval (gridPt n (i + 1))).toContinuousMap (gridPt n n)) = b := by
      change WithUpperSet.ofUpperSet (F (gridPt n (i + 1), gridPt n n)) = b
      rw [gridPt_self hn_pos, F.target]; rfl
    have hv0 : (vEdge 0 (Nat.zero_le n)).cast hs1 hs2 = EdgeQuot.refl a := by
      have hc : vEdge 0 (Nat.zero_le n) =
          EdgeQuot.vpath (hs1.symm.le) (hs2.symm.le) :=
        vpath_eq_of_lowerBound_Icc (f := colPath 0) (gridPt_mono n (Nat.le_succ i))
          ((hv_good 0 (Nat.zero_le n)).choose_spec)
          (fun s _ => by change a ≤ WithUpperSet.ofUpperSet (F (s, gridPt n 0)); rw [gridPt_zero, F.source]; exact le_rfl)
      rw [hc, EdgeQuot.cast_vpath]
      exact EdgeQuot.vpath_self le_rfl
    have hvn : (vEdge n le_rfl).cast ht1 ht2 = EdgeQuot.refl b := by
      have hc : vEdge n le_rfl =
          EdgeQuot.vpath (ht1.symm.le) (ht2.symm.le) :=
        vpath_eq_of_lowerBound_Icc (f := colPath n) (gridPt_mono n (Nat.le_succ i))
          ((hv_good n le_rfl).choose_spec)
          (fun s _ => by change b ≤ WithUpperSet.ofUpperSet (F (s, gridPt n n)); rw [gridPt_self hn_pos, F.target]; exact le_rfl)
      rw [hc, EdgeQuot.cast_vpath]
      exact EdgeQuot.vpath_self le_rfl
    have hfull : (evalGridPrefix (F.eval (gridPt n i)).toContinuousMap (hrow_good i (Nat.le_of_lt hi)) n le_rfl).cast hs1 ht1 =
        (evalGridPrefix (F.eval (gridPt n (i + 1))).toContinuousMap (hrow_good (i + 1) hi) n le_rfl).cast hs2 ht2 := by
      have h1 := congrArg (fun z => z.cast hs1 ht2) (hind n le_rfl)
      have hL : ((evalGridPrefix (F.eval (gridPt n i)).toContinuousMap (hrow_good i (Nat.le_of_lt hi)) n le_rfl).trans
          (vEdge n le_rfl)).cast hs1 ht2 =
          (evalGridPrefix (F.eval (gridPt n i)).toContinuousMap (hrow_good i (Nat.le_of_lt hi)) n le_rfl).cast hs1 ht1 := by
        rw [EdgeQuot.cast_trans _ _ hs1 ht1 ht2, hvn, EdgeQuot.trans_refl]
      have hR : ((vEdge 0 (Nat.zero_le n)).trans
          (evalGridPrefix (F.eval (gridPt n (i + 1))).toContinuousMap (hrow_good (i + 1) hi) n le_rfl)).cast hs1 ht2 =
          (evalGridPrefix (F.eval (gridPt n (i + 1))).toContinuousMap (hrow_good (i + 1) hi) n le_rfl).cast hs2 ht2 := by
        rw [EdgeQuot.cast_trans _ _ hs1 hs2 ht2, hv0, EdgeQuot.refl_trans]
      exact hL.symm.trans (h1.trans hR)
    unfold fromPath
    rw [fromContinuous_eq_evalGrid _ (hrow_good i (Nat.le_of_lt hi)),
      fromContinuous_eq_evalGrid _ (hrow_good (i + 1) hi)]
    unfold evalGrid
    rw [EdgeQuot.cast_cast, EdgeQuot.cast_cast]
    exact hfull
  -- Induction across all `n` rows
  have hall : ∀ (i : ℕ), i ≤ n →
      fromPath (F.eval (gridPt n 0)) = fromPath (F.eval (gridPt n i)) := by
    intro i
    induction i with
    | zero => intro _; rfl
    | succ i ih => intro hi; exact (ih (Nat.le_of_lt hi)).trans (hrow_step i hi)
  have hres := hall n le_rfl
  rw [gridPt_zero n, gridPt_self hn_pos, F.eval_zero, F.eval_one] at hres
  exact hres

noncomputable def topToEdgeQuot {a b : P} :
    Path.Homotopic.Quotient (WithUpperSet.toUpperSet a) (WithUpperSet.toUpperSet b) →
    EdgeQuot P a b :=
  Quotient.lift fromPath fun _ _ h => fromPath_eq_of_homotopic h

lemma topToEdgeQuot_trans {a b c : P}
    (p : Path.Homotopic.Quotient (WithUpperSet.toUpperSet a) (WithUpperSet.toUpperSet b))
    (q : Path.Homotopic.Quotient (WithUpperSet.toUpperSet b) (WithUpperSet.toUpperSet c)) :
    topToEdgeQuot (p.trans q) = EdgeQuot.trans (topToEdgeQuot p) (topToEdgeQuot q) :=
  Quotient.inductionOn₂ p q fun p q => fromPath_trans p q

/-- `topToEdgeQuot ∘ edgeQuotToTop = id`. -/
lemma topToEdgeQuot_edgeQuotToTop {a b : P} (x : EdgeQuot P a b) :
    topToEdgeQuot (edgeQuotToTop x) = x := by
  refine Quot.inductionOn x fun p => ?_
  clear x
  change topToEdgeQuot (edgeQuotToTop (EdgeQuot.mk p)) = EdgeQuot.mk p
  induction p with
  | nil a =>
    change fromPath (Path.refl (WithUpperSet.toUpperSet a)) = EdgeQuot.refl a
    unfold fromPath
    have h1 : fromContinuous (Path.refl (WithUpperSet.toUpperSet a)).toContinuousMap = EdgeQuot.refl a :=
      fromContinuous_const a
    exact (congrArg (fun z => z.cast (path_source_of _) (path_target_of _)) h1).trans (EdgeQuot.cast_refl _)
  | @step a b c h p ih =>
    rw [EdgeQuot.mk_step, edgeQuotToTop_trans, topToEdgeQuot_trans, ih]
    congr 1
    have hstep_eq : edgeQuotToTop (EdgeQuot.single h) = Path.Homotopic.Quotient.mk (stepPath h) := by
      change (Path.Homotopic.Quotient.mk (stepPath h)).trans (Path.Homotopic.Quotient.refl _) = _
      exact Path.Homotopic.Quotient.trans_refl _
    rw [hstep_eq]
    change fromPath (stepPath h) = EdgeQuot.single h
    rcases h with hab | hba
    · rw [stepPath_inl hab]
      unfold fromPath
      have hlb : ∀ t : I, a ≤ WithUpperSet.ofUpperSet ((upPath hab) t) := fun t => by
        change a ≤ WithUpperSet.ofUpperSet (if t = 0 then WithUpperSet.toUpperSet a else WithUpperSet.toUpperSet b)
        split_ifs
        · exact le_rfl
        · exact hab
      rw [fromContinuous_of_lowerBound _ hlb, EdgeQuot.cast_vpath]
      change EdgeQuot.trans (EdgeQuot.down le_rfl) (EdgeQuot.up hab) = EdgeQuot.up hab
      rw [EdgeQuot.down_refl, EdgeQuot.refl_trans]
    · rw [stepPath_inr hba]
      unfold fromPath
      have hlb : ∀ t : I, b ≤ WithUpperSet.ofUpperSet (((upPath hba).symm) t) := fun t => by
        change b ≤ WithUpperSet.ofUpperSet (if unitInterval.symm t = 0 then WithUpperSet.toUpperSet b else WithUpperSet.toUpperSet a)
        split_ifs
        · exact le_rfl
        · exact hba
      rw [fromContinuous_of_lowerBound _ hlb, EdgeQuot.cast_vpath]
      change EdgeQuot.trans (EdgeQuot.down hba) (EdgeQuot.up le_rfl) = EdgeQuot.down hba
      rw [EdgeQuot.up_refl, EdgeQuot.trans_refl]

lemma path_homotopic_vpath {a b m : P}
    (p : Path (WithUpperSet.toUpperSet a) (WithUpperSet.toUpperSet b))
    (hm : ∀ t : I, m ≤ WithUpperSet.ofUpperSet (p t)) :
    p.Homotopic ((upPath (show m ≤ a by simpa [p.source] using hm 0)).symm.trans
      (upPath (show m ≤ b by simpa [p.target] using hm 1))) := by
  have hma : m ≤ a := by simpa [p.source] using hm 0
  have hmb : m ≤ b := by simpa [p.target] using hm 1
  let halfI : I := ⟨1 / 2, by norm_num, by norm_num⟩
  -- Midpoint-pinched path `q(t) = if t = 1/2 then m else p t`
  let q : Path (WithUpperSet.toUpperSet a) (WithUpperSet.toUpperSet b) :=
    { toFun := fun t => if t = halfI then WithUpperSet.toUpperSet m else p t
      continuous_toFun := by
        rw [continuous_def]
        intro U hU
        have hU' : IsUpperSet (WithUpperSet.ofUpperSet ⁻¹' U) := isOpen_withUpperSet_iff.mp hU
        by_cases hmU : WithUpperSet.toUpperSet m ∈ U
        · convert isOpen_univ
          ext t; simp only [Set.mem_preimage, Set.mem_univ, iff_true]
          split_ifs
          · exact hmU
          · exact hU' (hm t) hmU
        · convert ((isClosed_singleton (x := halfI)).isOpen_compl).inter (hU.preimage p.continuous)
          ext t; simp only [Set.mem_preimage, Set.mem_inter_iff, Set.mem_compl_iff,
            Set.mem_singleton_iff]
          split_ifs with ht
          · simp [ht, hmU]
          · simp [ht]
      source' := by
        have h0 : (0 : I) ≠ halfI := by intro h; have := congrArg Subtype.val h; norm_num [halfI] at this
        simp [h0]
      target' := by
        have h1 : (1 : I) ≠ halfI := by intro h; have := congrArg Subtype.val h; norm_num [halfI] at this
        simp [h1] }
  -- Homotopy 1: `p ~ q`
  have h1 : p.Homotopic q := ⟨{
    toFun := fun x => if x.1 = 1 ∧ x.2 = halfI then WithUpperSet.toUpperSet m else p x.2
    continuous_toFun := by
      rw [continuous_def]
      intro U hU
      have hU' : IsUpperSet (WithUpperSet.ofUpperSet ⁻¹' U) := isOpen_withUpperSet_iff.mp hU
      by_cases hmU : WithUpperSet.toUpperSet m ∈ U
      · convert isOpen_univ
        ext x; simp only [Set.mem_preimage, Set.mem_univ, iff_true]
        split_ifs
        · exact hmU
        · exact hU' (hm x.2) hmU
      · convert ((isClosed_singleton (x := ((1 : I), halfI))).isOpen_compl).inter
            (hU.preimage (p.continuous.comp continuous_snd))
        ext x; simp only [Set.mem_preimage, Set.mem_inter_iff, Set.mem_compl_iff,
          Set.mem_singleton_iff, Prod.ext_iff]
        split_ifs with hx
        · simp [hx, hmU]
        · simp [hx]
    map_zero_left := fun t => by simp [zero_ne_one]
    map_one_left := fun t => by simp [q]
    prop' := fun s t ht => by
      rcases ht with rfl | rfl
      · have h0 : (0 : I) ≠ halfI := by intro h; have := congrArg Subtype.val h; norm_num [halfI] at this
        simp [h0]
      · have h1 : (1 : I) ≠ halfI := by intro h; have := congrArg Subtype.val h; norm_num [halfI] at this
        simp [h1]
  }⟩
  -- Homotopy 2: `q ~ (upPath hma).symm.trans (upPath hmb)`
  have hleft_mem : ∀ (s t : I), (1 - (s : ℝ)) * (t : ℝ) ∈ Set.Icc (0 : ℝ) 1 := fun s t =>
    ⟨mul_nonneg (sub_nonneg.mpr s.2.2) t.2.1,
     mul_le_one₀ (by linarith [s.2.1]) t.2.1 t.2.2⟩
  have hright_mem : ∀ (s t : I), 1 - (1 - (s : ℝ)) * (1 - (t : ℝ)) ∈ Set.Icc (0 : ℝ) 1 := fun s t =>
    ⟨by nlinarith [s.2.1, s.2.2, t.2.1, t.2.2],
     by nlinarith [s.2.1, s.2.2, t.2.1, t.2.2]⟩
  have h2 : q.Homotopic ((upPath hma).symm.trans (upPath hmb)) := ⟨{
    toFun := fun x =>
      if (x.2 : ℝ) < 1 / 2 then p ⟨(1 - (x.1 : ℝ)) * (x.2 : ℝ), hleft_mem x.1 x.2⟩
      else if (x.2 : ℝ) = 1 / 2 then WithUpperSet.toUpperSet m
      else p ⟨1 - (1 - (x.1 : ℝ)) * (1 - (x.2 : ℝ)), hright_mem x.1 x.2⟩
    continuous_toFun := by
      rw [continuous_def]
      intro U hU
      have hU' : IsUpperSet (WithUpperSet.ofUpperSet ⁻¹' U) := isOpen_withUpperSet_iff.mp hU
      by_cases hmU : WithUpperSet.toUpperSet m ∈ U
      · convert isOpen_univ
        ext x; simp only [Set.mem_preimage, Set.mem_univ, iff_true]
        split_ifs
        · exact hU' (hm _) hmU
        · exact hmU
        · exact hU' (hm _) hmU
      · let fL : I × I → I := fun x => ⟨(1 - (x.1 : ℝ)) * (x.2 : ℝ), hleft_mem x.1 x.2⟩
        let fR : I × I → I := fun x => ⟨1 - (1 - (x.1 : ℝ)) * (1 - (x.2 : ℝ)), hright_mem x.1 x.2⟩
        have hfL : Continuous fL := Continuous.subtype_mk (by fun_prop) _
        have hfR : Continuous fR := Continuous.subtype_mk (by fun_prop) _
        have hopenL : IsOpen ({x : I × I | (x.2 : ℝ) < 1 / 2} ∩ (p ∘ fL) ⁻¹' U) :=
          (isOpen_lt (by fun_prop) continuous_const).inter (hU.preimage (p.continuous.comp hfL))
        have hopenR : IsOpen ({x : I × I | 1 / 2 < (x.2 : ℝ)} ∩ (p ∘ fR) ⁻¹' U) :=
          (isOpen_lt continuous_const (by fun_prop)).inter (hU.preimage (p.continuous.comp hfR))
        convert hopenL.union hopenR
        ext x
        simp only [Set.mem_preimage, Set.mem_union, Set.mem_inter_iff, Set.mem_ofPred_eq,
          Function.comp_apply]
        by_cases hlt : (x.2 : ℝ) < 1 / 2
        · have hlt' : (x.2 : ℝ) < 2⁻¹ := by linarith
          have hnot : ¬ (2⁻¹ < (x.2 : ℝ)) := by linarith
          simp [hlt', hnot, fL]
        · by_cases heq : (x.2 : ℝ) = 1 / 2
          · have heq' : (x.2 : ℝ) = 2⁻¹ := by linarith
            simp [heq', hmU]
          · have hgt : 2⁻¹ < (x.2 : ℝ) := by
              have := lt_of_le_of_ne (le_of_not_gt hlt) (Ne.symm heq); linarith
            have hlt' : ¬ ((x.2 : ℝ) < 2⁻¹) := by linarith
            have heq' : (x.2 : ℝ) ≠ 2⁻¹ := by linarith
            simp [hlt', heq', hgt, fR]
    map_zero_left := fun t => by
      change (if (t : ℝ) < 1 / 2 then p ⟨(1 - 0) * (t : ℝ), hleft_mem 0 t⟩
        else if (t : ℝ) = 1 / 2 then WithUpperSet.toUpperSet m
        else p ⟨1 - (1 - 0) * (1 - (t : ℝ)), hright_mem 0 t⟩) =
        (if t = halfI then WithUpperSet.toUpperSet m else p t)
      by_cases hlt : (t : ℝ) < 1 / 2
      · have hne : t ≠ halfI := fun h => by subst h; norm_num [halfI] at hlt
        rw [if_pos hlt, if_neg hne]; congr 1; apply Subtype.ext; change (1 - 0) * (t : ℝ) = (t : ℝ); ring
      · by_cases heq : (t : ℝ) = 1 / 2
        · have hteq : t = halfI := Subtype.ext heq
          rw [if_neg hlt, if_pos heq, if_pos hteq]
        · have hne : t ≠ halfI := fun h => heq (congrArg Subtype.val h)
          rw [if_neg hlt, if_neg heq, if_neg hne]
          congr 1; apply Subtype.ext; change 1 - (1 - 0) * (1 - (t : ℝ)) = (t : ℝ); ring
    map_one_left := fun t => by
      change (if (t : ℝ) < 1 / 2 then p ⟨(1 - 1) * (t : ℝ), hleft_mem 1 t⟩
        else if (t : ℝ) = 1 / 2 then WithUpperSet.toUpperSet m
        else p ⟨1 - (1 - 1) * (1 - (t : ℝ)), hright_mem 1 t⟩) =
        ((upPath hma).symm.trans (upPath hmb)) t
      rw [Path.trans_apply]
      by_cases hlt : (t : ℝ) < 1 / 2
      · have hle : (t : ℝ) ≤ 1 / 2 := le_of_lt hlt
        rw [if_pos hlt, dif_pos hle, Path.symm_apply]
        have hne : unitInterval.symm ⟨2 * (t : ℝ), by constructor <;> linarith [t.2.1]⟩ ≠ 0 := by
          intro h
          have := congrArg Subtype.val h
          change 1 - 2 * (t : ℝ) = 0 at this
          linarith
        have h0 : (⟨(1 - 1) * (t : ℝ), hleft_mem 1 t⟩ : I) = 0 := by
          apply Subtype.ext; change (1 - 1) * (t : ℝ) = 0; ring
        rw [h0, p.source]; simp [upPath, hne]
      · by_cases heq : (t : ℝ) = 1 / 2
        · have hle : (t : ℝ) ≤ 1 / 2 := le_of_eq heq
          rw [if_neg hlt, if_pos heq, dif_pos hle, Path.symm_apply]
          have hz : unitInterval.symm ⟨2 * (t : ℝ), by constructor <;> linarith [t.2.1]⟩ = 0 := by
            apply Subtype.ext; change 1 - 2 * (t : ℝ) = 0; linarith
          simp [upPath, hz]
        · have hgt : 1 / 2 < (t : ℝ) := lt_of_le_of_ne (le_of_not_gt hlt) (Ne.symm heq)
          have hnot : ¬ ((t : ℝ) ≤ 1 / 2) := not_le.mpr hgt
          rw [if_neg hlt, if_neg heq, dif_neg hnot]
          have hne : (⟨2 * (t : ℝ) - 1, by constructor <;> linarith [t.2.2, hgt]⟩ : I) ≠ 0 := by
            intro h
            have := congrArg Subtype.val h
            change 2 * (t : ℝ) - 1 = 0 at this
            linarith
          have h1 : (⟨1 - (1 - 1) * (1 - (t : ℝ)), hright_mem 1 t⟩ : I) = 1 := by
            apply Subtype.ext; change 1 - (1 - 1) * (1 - (t : ℝ)) = 1; ring
          rw [h1, p.target]; simp [upPath, hne]
    prop' := fun s t ht => by
      rcases ht with rfl | rfl
      · change (if ((0 : I) : ℝ) < 1 / 2 then p ⟨(1 - (s : ℝ)) * ((0 : I) : ℝ), hleft_mem s 0⟩
          else if ((0 : I) : ℝ) = 1 / 2 then WithUpperSet.toUpperSet m else _) = q 0
        have hlt : ((0 : I) : ℝ) < 1 / 2 := by norm_num
        have h0 : (⟨(1 - (s : ℝ)) * ((0 : I) : ℝ), hleft_mem s 0⟩ : I) = 0 := by
          apply Subtype.ext; change (1 - (s : ℝ)) * 0 = 0; ring
        rw [if_pos hlt, h0, p.source, q.source]
      · change (if ((1 : I) : ℝ) < 1 / 2 then _
          else if ((1 : I) : ℝ) = 1 / 2 then WithUpperSet.toUpperSet m
          else p ⟨1 - (1 - (s : ℝ)) * (1 - ((1 : I) : ℝ)), hright_mem s 1⟩) = q 1
        have hnotlt : ¬ (((1 : I) : ℝ) < 1 / 2) := by norm_num
        have hnoteq : ((1 : I) : ℝ) ≠ 1 / 2 := by norm_num
        have h1 : (⟨1 - (1 - (s : ℝ)) * (1 - ((1 : I) : ℝ)), hright_mem s 1⟩ : I) = 1 := by
          apply Subtype.ext; change 1 - (1 - (s : ℝ)) * (1 - 1) = 1; ring
        rw [if_neg hnotlt, if_neg hnoteq, h1, p.target, q.target]
  }⟩
  exact h1.trans h2

/-- Restrict a path `p` to a subinterval `[a, b]` (with `a ≤ b`) reparametrized linearly to `I`. -/
noncomputable def subPath {x₀ x₁ : WithUpperSet P} (p : Path x₀ x₁) (a b : I) :
    Path (p a) (p b) where
  toFun t := p ⟨(1 - (t : ℝ)) * (a : ℝ) + (t : ℝ) * (b : ℝ),
    ⟨by nlinarith [t.2.1, t.2.2, a.2.1, b.2.1],
     by nlinarith [t.2.1, t.2.2, a.2.2, b.2.2]⟩⟩
  continuous_toFun := p.continuous.comp (Continuous.subtype_mk (by fun_prop) _)
  source' := by congr 1; ext; simp
  target' := by congr 1; ext; simp

/-- `subPath p a c` is homotopic to `(subPath p a b).trans (subPath p b c)` for `a ≤ b ≤ c`. -/
lemma subPath_trans_homotopic {x₀ x₁ : WithUpperSet P} (p : Path x₀ x₁) (a b c : I) :
    ((subPath p a b).trans (subPath p b c)).Homotopic (subPath p a c) := by
  -- Use `Path.Homotopy.reparam`? Even better: construct direct linear homotopy on `I`!
  let f : I × I → I := fun x =>
    let t : ℝ := x.2
    let s : ℝ := x.1
    let g0 : ℝ := if t ≤ 1 / 2 then (1 - 2 * t) * a + (2 * t) * b else (2 - 2 * t) * b + (2 * t - 1) * c
    let g1 : ℝ := (1 - t) * a + t * c
    ⟨(1 - s) * g0 + s * g1, by
      have hg0 : g0 ∈ Set.Icc (0 : ℝ) 1 := by
        dsimp only [g0]; split_ifs with h
        · exact ⟨by nlinarith [x.2.2.1, a.2.1, b.2.1], by nlinarith [x.2.2.1, a.2.2, b.2.2]⟩
        · exact ⟨by nlinarith [x.2.2.2, b.2.1, c.2.1], by nlinarith [x.2.2.2, b.2.2, c.2.2]⟩
      have hg1 : g1 ∈ Set.Icc (0 : ℝ) 1 :=
        ⟨by nlinarith [x.2.2.1, x.2.2.2, a.2.1, c.2.1], by nlinarith [x.2.2.1, x.2.2.2, a.2.2, c.2.2]⟩
      exact ⟨by nlinarith [x.1.2.1, x.1.2.2, hg0.1, hg1.1],
             by nlinarith [x.1.2.1, x.1.2.2, hg0.2, hg1.2]⟩⟩
  have hf_cont : Continuous f := by
    apply Continuous.subtype_mk
    have hg0_cont : Continuous (fun x : I × I =>
        if (x.2 : ℝ) ≤ 1 / 2 then (1 - 2 * (x.2 : ℝ)) * (a : ℝ) + (2 * (x.2 : ℝ)) * (b : ℝ)
        else (2 - 2 * (x.2 : ℝ)) * (b : ℝ) + (2 * (x.2 : ℝ) - 1) * (c : ℝ)) := by
      refine Continuous.if_le (by fun_prop) (by fun_prop) (by fun_prop) continuous_const ?_
      intro x hx; rw [hx]; ring
    fun_prop
  refine ⟨{
    toFun := fun x => p (f x)
    continuous_toFun := p.continuous.comp hf_cont
    map_zero_left := fun t => by
      change p (f (0, t)) = ((subPath p a b).trans (subPath p b c)) t
      rw [Path.trans_apply]
      split_ifs with ht
      · change p (f (0, t)) = p ⟨(1 - 2 * (t : ℝ)) * (a : ℝ) + 2 * (t : ℝ) * (b : ℝ), _⟩
        congr 1; apply Subtype.ext
        change (1 - 0) * (if (t : ℝ) ≤ 1 / 2 then (1 - 2 * (t : ℝ)) * (a : ℝ) + 2 * (t : ℝ) * (b : ℝ) else _) + 0 * _ =
          (1 - 2 * (t : ℝ)) * (a : ℝ) + 2 * (t : ℝ) * (b : ℝ)
        rw [if_pos (by linarith)]; ring
      · change p (f (0, t)) = p ⟨(1 - (2 * (t : ℝ) - 1)) * (b : ℝ) + (2 * (t : ℝ) - 1) * (c : ℝ), _⟩
        congr 1; apply Subtype.ext
        change (1 - 0) * (if (t : ℝ) ≤ 1 / 2 then _ else (2 - 2 * (t : ℝ)) * (b : ℝ) + (2 * (t : ℝ) - 1) * (c : ℝ)) + 0 * _ =
          (1 - (2 * (t : ℝ) - 1)) * (b : ℝ) + (2 * (t : ℝ) - 1) * (c : ℝ)
        rw [if_neg (by linarith)]; ring
    map_one_left := fun t => by
      change p (f (1, t)) = p ⟨(1 - (t : ℝ)) * (a : ℝ) + (t : ℝ) * (c : ℝ), _⟩
      congr 1; apply Subtype.ext
      change (1 - 1) * _ + 1 * ((1 - (t : ℝ)) * (a : ℝ) + (t : ℝ) * (c : ℝ)) =
        (1 - (t : ℝ)) * (a : ℝ) + (t : ℝ) * (c : ℝ)
      ring
    prop' := fun s t ht => by
      rcases ht with rfl | rfl
      · change p (f (s, 0)) = ((subPath p a b).trans (subPath p b c)) 0
        rw [Path.source]
        congr 1; apply Subtype.ext
        change (1 - (s : ℝ)) * (if (0 : ℝ) ≤ 1 / 2 then (1 - 2 * 0) * (a : ℝ) + 2 * 0 * (b : ℝ) else _) +
          (s : ℝ) * ((1 - 0) * (a : ℝ) + 0 * (c : ℝ)) = (a : ℝ)
        rw [if_pos (by norm_num)]; ring
      · change p (f (s, 1)) = ((subPath p a b).trans (subPath p b c)) 1
        rw [Path.target]
        congr 1; apply Subtype.ext
        change (1 - (s : ℝ)) * (if (1 : ℝ) ≤ 1 / 2 then _ else (2 - 2 * 1) * (b : ℝ) + (2 * 1 - 1) * (c : ℝ)) +
          (s : ℝ) * ((1 - 1) * (a : ℝ) + 1 * (c : ℝ)) = (c : ℝ)
        rw [if_neg (by norm_num)]; ring
  }⟩

/-- `edgeQuotToTop ∘ topToEdgeQuot = id`. -/
lemma edgeQuotToTop_topToEdgeQuot {a b : P}
    (y : Path.Homotopic.Quotient (WithUpperSet.toUpperSet a) (WithUpperSet.toUpperSet b)) :
    edgeQuotToTop (topToEdgeQuot y) = y := by
  refine Quotient.inductionOn y fun p => ?_
  change edgeQuotToTop (fromPath p) = Path.Homotopic.Quotient.mk p
  obtain ⟨n, hn⟩ := exists_isGoodGrid p.toContinuousMap
  have hind : ∀ (j : ℕ) (hj : j ≤ n),
      edgeQuotToTop (evalGridPrefix p.toContinuousMap hn j hj) =
        Path.Homotopic.Quotient.mk (subPath p (gridPt n 0) (gridPt n j)) := by
    intro j
    induction j with
    | zero =>
      intro _
      change Path.Homotopic.Quotient.refl _ = Path.Homotopic.Quotient.mk (subPath p (gridPt n 0) (gridPt n 0))
      rw [← Path.Homotopic.Quotient.mk_refl, Path.Homotopic.Quotient.eq]
      have heq : subPath p (gridPt n 0) (gridPt n 0) = Path.refl (p (gridPt n 0)) := by
        ext t; simp [subPath]; congr 1; apply Subtype.ext; ring
      rw [heq]
    | succ j ih =>
      intro hj
      change edgeQuotToTop (EdgeQuot.trans (evalGridPrefix p.toContinuousMap hn j _) _) = _
      rw [edgeQuotToTop_trans, ih (Nat.le_of_lt hj), edgeQuotToTop_vpath]
      let sub := subPath p (gridPt n j) (gridPt n (j + 1))
      have hm : ∀ t : I, (hn.2 j hj).choose ≤ WithUpperSet.ofUpperSet (sub t) := by
        intro t
        refine (hn.2 j hj).choose_spec _ ⟨?_, ?_⟩
        · change (gridPt n j : ℝ) ≤ (1 - (t : ℝ)) * (gridPt n j : ℝ) + (t : ℝ) * (gridPt n (j + 1) : ℝ)
          have hle : (gridPt n j : ℝ) ≤ (gridPt n (j + 1) : ℝ) := gridPt_mono n (Nat.le_succ j)
          nlinarith [t.2.1, t.2.2]
        · change (1 - (t : ℝ)) * (gridPt n j : ℝ) + (t : ℝ) * (gridPt n (j + 1) : ℝ) ≤ (gridPt n (j + 1) : ℝ)
          have hle : (gridPt n j : ℝ) ≤ (gridPt n (j + 1) : ℝ) := gridPt_mono n (Nat.le_succ j)
          nlinarith [t.2.1, t.2.2]
      have hsub_hom : sub.Homotopic
          ((upPath ((hn.2 j hj).choose_spec _ ⟨le_rfl, gridPt_mono n (Nat.le_succ j)⟩)).symm.trans
            (upPath ((hn.2 j hj).choose_spec _ ⟨gridPt_mono n (Nat.le_succ j), le_rfl⟩))) :=
        path_homotopic_vpath (a := WithUpperSet.ofUpperSet (p (gridPt n j)))
          (b := WithUpperSet.ofUpperSet (p (gridPt n (j + 1)))) sub hm
      have hsub_q : Path.Homotopic.Quotient.mk sub =
          Path.Homotopic.Quotient.mk
            ((upPath ((hn.2 j hj).choose_spec _ ⟨le_rfl, gridPt_mono n (Nat.le_succ j)⟩)).symm.trans
              (upPath ((hn.2 j hj).choose_spec _ ⟨gridPt_mono n (Nat.le_succ j), le_rfl⟩))) :=
        Path.Homotopic.Quotient.eq.mpr hsub_hom
      have htrans_q :
          (Path.Homotopic.Quotient.mk (subPath p (gridPt n 0) (gridPt n j))).trans
            (Path.Homotopic.Quotient.mk sub) =
          Path.Homotopic.Quotient.mk (subPath p (gridPt n 0) (gridPt n (j + 1))) :=
        (Path.Homotopic.Quotient.mk_trans _ _).symm.trans
          (Path.Homotopic.Quotient.eq.mpr (subPath_trans_homotopic p (gridPt n 0) (gridPt n j) (gridPt n (j + 1))))
      exact (congrArg (Path.Homotopic.Quotient.trans _) hsub_q.symm).trans htrans_q
  unfold fromPath
  rw [fromContinuous_eq_evalGrid _ hn]
  unfold evalGrid
  rw [EdgeQuot.cast_cast]
  have hfull := hind n le_rfl
  have hsub_eq : subPath p (gridPt n 0) (gridPt n n) =
      p.cast (by rw [gridPt_zero n, p.source]) (by rw [gridPt_self hn.1, p.target]) := by
    ext t
    change p ⟨(1 - (t : ℝ)) * (gridPt n 0 : ℝ) + (t : ℝ) * (gridPt n n : ℝ), _⟩ = p t
    congr 1; apply Subtype.ext
    rw [gridPt_zero n, gridPt_self hn.1]
    change (1 - (t : ℝ)) * 0 + (t : ℝ) * 1 = (t : ℝ)
    ring
  have hcast_toTop : ∀ {x y x' y' : P} (z : EdgeQuot P x y) (hx : x = x') (hy : y = y'),
      edgeQuotToTop (z.cast hx hy) =
        (edgeQuotToTop z).cast (congrArg WithUpperSet.toUpperSet hx).symm
          (congrArg WithUpperSet.toUpperSet hy).symm := by
    intro x y x' y' z hx hy
    subst hx; subst hy
    rw [EdgeQuot.cast_rfl, Path.Homotopic.Quotient.cast_rfl_rfl]
  have hcast_cancel : ∀ {x y x' y' : WithUpperSet P} (γ : Path.Homotopic.Quotient x y)
      (hx : x' = x) (hy : y' = y) (hx' : x = x') (hy' : y = y'),
      (γ.cast hx hy).cast hx' hy' = γ := by
    intro x y x' y' γ hx hy hx' hy'
    subst hx; subst hy
    rw [Path.Homotopic.Quotient.cast_rfl_rfl, Path.Homotopic.Quotient.cast_rfl_rfl]
  rw [hcast_toTop, hfull, hsub_eq, Path.Homotopic.Quotient.mk_cast]
  exact hcast_cancel _ _ _ _ _

/-- The main topological-to-combinatorial isomorphism:
`FundamentalGroup (WithUpperSet P) (toUpperSet x₀) ≃* EdgePi1 P x₀`. -/
noncomputable def fundamentalGroupWithUpperSetEquivEdgePi1 (x₀ : P) :
    FundamentalGroup (WithUpperSet P) (WithUpperSet.toUpperSet x₀) ≃* EdgePi1 P x₀ where
  toFun := topToEdgeQuot
  invFun := edgeQuotToTop
  left_inv := edgeQuotToTop_topToEdgeQuot
  right_inv := topToEdgeQuot_edgeQuotToTop
  map_mul' p q := topToEdgeQuot_trans q p

end TopEquiv

/-! ## Section 3: Non-simple groups have free `EdgePi1` (and explicit generator description) -/

section NonSimple

open OMA.S_mo_138111

variable {G : Type u} [Group G]

/-- When `N` is normal, `K ⊔ N` consists of products `k * n` with `k ∈ K, n ∈ N`. -/
lemma mem_sup_of_normal {K N : Subgroup G} (hN : N.Normal) {g : G} (hg : g ∈ K ⊔ N) :
    ∃ k ∈ K, ∃ n ∈ N, k * n = g := by
  let S : Subgroup G :=
    { carrier := {x | ∃ k ∈ K, ∃ n ∈ N, k * n = x}
      one_mem' := ⟨1, K.one_mem, 1, N.one_mem, one_mul 1⟩
      mul_mem' := by
        rintro _ _ ⟨k₁, hk₁, n₁, hn₁, rfl⟩ ⟨k₂, hk₂, n₂, hn₂, rfl⟩
        refine ⟨k₁ * k₂, K.mul_mem hk₁ hk₂, (k₂⁻¹ * n₁ * k₂) * n₂,
          N.mul_mem (by simpa [mul_assoc] using hN.conj_mem' n₁ hn₁ k₂) hn₂, ?_⟩
        group
      inv_mem' := by
        rintro _ ⟨k, hk, n, hn, rfl⟩
        refine ⟨k⁻¹, K.inv_mem hk, k * n⁻¹ * k⁻¹, hN.conj_mem n⁻¹ (N.inv_mem hn) k, ?_⟩
        group }
  have hle : K ⊔ N ≤ S := sup_le
    (fun k hk => ⟨k, hk, 1, N.one_mem, mul_one k⟩)
    (fun n hn => ⟨1, K.one_mem, n, hn, one_mul n⟩)
  exact hle hg

/-- `K` is a lattice complement of `N` in `Subgroup G`. -/
def IsComp (N : Subgroup G) (K : ReducedSubgroupPoset G) : Prop :=
  K.1 ⊓ N = ⊥ ∧ K.1 ⊔ N = ⊤

lemma comp_antichain {N : Subgroup G} (hN : N.Normal) {K₁ K₂ : ReducedSubgroupPoset G}
    (h₁ : IsComp N K₁) (h₂ : IsComp N K₂) (hle : K₁ ≤ K₂) : K₁ = K₂ := by
  apply Subtype.ext
  apply le_antisymm (show K₁.1 ≤ K₂.1 from hle)
  intro x hx
  have hx_sup : x ∈ K₁.1 ⊔ N := by rw [h₁.2]; trivial
  obtain ⟨k, hk, n, hn, hkn⟩ := mem_sup_of_normal hN hx_sup
  have hn_K₂ : n ∈ K₂.1 := by
    have : n = k⁻¹ * x := by rw [← hkn]; group
    rw [this]
    exact K₂.1.mul_mem (K₂.1.inv_mem (hle hk)) hx
  have hn1 : n = 1 := by
    have : n ∈ K₂.1 ⊓ N := ⟨hn_K₂, hn⟩
    rw [h₂.1] at this
    exact this
  rw [← hkn, hn1, mul_one]
  exact hk

lemma not_isComp_self (N : Subgroup G) (hN_bot : N ≠ ⊥) (hN_top : N ≠ ⊤) :
    ¬ IsComp N ⟨N, hN_bot, hN_top⟩ := by
  rintro ⟨hinf, _⟩
  exact hN_bot (by simpa using hinf)

/-- Canonical path in `Σ' G` from `N₀` to any non-complement `H`. -/
noncomputable def gammaU (N : Subgroup G) (hN_bot : N ≠ ⊥) (hN_top : N ≠ ⊤)
    (H : ReducedSubgroupPoset G) (hU : ¬ IsComp N H) :
    EdgeQuot (ReducedSubgroupPoset G) ⟨N, hN_bot, hN_top⟩ H :=
  open Classical in
  if hsup : H.1 ⊔ N ≠ ⊤ then
    let M : ReducedSubgroupPoset G := ⟨H.1 ⊔ N, fun h => hN_bot (le_bot_iff.mp (le_trans le_sup_right (le_of_eq h))), hsup⟩
    EdgeQuot.trans (EdgeQuot.up (show (⟨N, hN_bot, hN_top⟩ : ReducedSubgroupPoset G) ≤ M from (le_sup_right : N ≤ H.1 ⊔ N)))
      (EdgeQuot.down (show H ≤ M from (le_sup_left : H.1 ≤ H.1 ⊔ N)))
  else
    have hinf : H.1 ⊓ N ≠ ⊥ := fun h => hU ⟨h, not_not.mp hsup⟩
    let M : ReducedSubgroupPoset G := ⟨H.1 ⊓ N, hinf, fun h => hN_top (top_le_iff.mp (le_trans (le_of_eq h.symm) inf_le_right))⟩
    EdgeQuot.trans (EdgeQuot.down (show M ≤ (⟨N, hN_bot, hN_top⟩ : ReducedSubgroupPoset G) from (inf_le_right : H.1 ⊓ N ≤ N)))
      (EdgeQuot.up (show M ≤ H from (inf_le_left : H.1 ⊓ N ≤ H.1)))

lemma gammaU_self (N : Subgroup G) (hN_bot : N ≠ ⊥) (hN_top : N ≠ ⊤) :
    gammaU N hN_bot hN_top ⟨N, hN_bot, hN_top⟩ (not_isComp_self N hN_bot hN_top) =
      EdgeQuot.refl (⟨N, hN_bot, hN_top⟩ : ReducedSubgroupPoset G) := by
  classical
  have hsup : N ⊔ N ≠ ⊤ := by simpa using hN_top
  simp only [gammaU, dif_pos hsup]
  exact EdgeQuot.up_down_self (a := (⟨N, hN_bot, hN_top⟩ : ReducedSubgroupPoset G))
    (b := ⟨N ⊔ N, fun h => hN_bot (le_bot_iff.mp (le_trans le_sup_right (le_of_eq h))), hsup⟩)
    (show N ≤ N ⊔ N from le_sup_right)

/-- Key diamond sub-lemma: if `X ⊔ N ≠ ⊤` and `X ⊓ N ≠ ⊥`, the upper and lower paths agree. -/
lemma gammaU_diamond (N : Subgroup G) (hN_bot : N ≠ ⊥) (hN_top : N ≠ ⊤)
    (X : ReducedSubgroupPoset G) (hsup : X.1 ⊔ N ≠ ⊤) (hinf : X.1 ⊓ N ≠ ⊥) :
    let N₀ : ReducedSubgroupPoset G := ⟨N, hN_bot, hN_top⟩
    let U : ReducedSubgroupPoset G := ⟨X.1 ⊔ N, fun h => hN_bot (le_bot_iff.mp (le_trans le_sup_right (le_of_eq h))), hsup⟩
    let J : ReducedSubgroupPoset G := ⟨X.1 ⊓ N, hinf, fun h => hN_top (top_le_iff.mp (le_trans (le_of_eq h.symm) inf_le_right))⟩
    EdgeQuot.trans (EdgeQuot.up (show N₀ ≤ U from (le_sup_right : N ≤ X.1 ⊔ N)))
      (EdgeQuot.down (show X ≤ U from (le_sup_left : X.1 ≤ X.1 ⊔ N))) =
      EdgeQuot.trans (EdgeQuot.down (show J ≤ N₀ from (inf_le_right : X.1 ⊓ N ≤ N)))
        (EdgeQuot.up (show J ≤ X from (inf_le_left : X.1 ⊓ N ≤ X.1))) := by
  intro N₀ U J
  have hJN : J ≤ N₀ := (inf_le_right : X.1 ⊓ N ≤ N)
  have hNU : N₀ ≤ U := (le_sup_right : N ≤ X.1 ⊔ N)
  have hJX : J ≤ X := (inf_le_left : X.1 ⊓ N ≤ X.1)
  have hXU : X ≤ U := (le_sup_left : X.1 ≤ X.1 ⊔ N)
  have h1 : EdgeQuot.up hNU = EdgeQuot.trans (EdgeQuot.down hJN) (EdgeQuot.up (hJN.trans hNU)) :=
    (EdgeQuot.down_up_le hJN hNU).symm
  have h2 : EdgeQuot.trans (EdgeQuot.up (hJX.trans hXU)) (EdgeQuot.down hXU) = EdgeQuot.up hJX :=
    EdgeQuot.up_down_le hJX hXU
  rw [h1, EdgeQuot.trans_assoc]
  exact congrArg (EdgeQuot.trans (EdgeQuot.down hJN)) h2

/-- Case 1 helper: both endpoints satisfy `⊔ N ≠ ⊤`. -/
lemma gammaU_edge_sup (N : Subgroup G) (hN_bot : N ≠ ⊥) (hN_top : N ≠ ⊤)
    {A B : ReducedSubgroupPoset G} (hAB : A ≤ B) (hAsup : A.1 ⊔ N ≠ ⊤) (hBsup : B.1 ⊔ N ≠ ⊤) :
    let N₀ : ReducedSubgroupPoset G := ⟨N, hN_bot, hN_top⟩
    let UA : ReducedSubgroupPoset G := ⟨A.1 ⊔ N, fun h => hN_bot (le_bot_iff.mp (le_trans le_sup_right (le_of_eq h))), hAsup⟩
    let UB : ReducedSubgroupPoset G := ⟨B.1 ⊔ N, fun h => hN_bot (le_bot_iff.mp (le_trans le_sup_right (le_of_eq h))), hBsup⟩
    EdgeQuot.trans (EdgeQuot.trans (EdgeQuot.up (show N₀ ≤ UA from (le_sup_right : N ≤ A.1 ⊔ N)))
        (EdgeQuot.down (show A ≤ UA from (le_sup_left : A.1 ≤ A.1 ⊔ N)))) (EdgeQuot.up hAB) =
      EdgeQuot.trans (EdgeQuot.up (show N₀ ≤ UB from (le_sup_right : N ≤ B.1 ⊔ N)))
        (EdgeQuot.down (show B ≤ UB from (le_sup_left : B.1 ≤ B.1 ⊔ N))) := by
  intro N₀ UA UB
  have hNUA : N₀ ≤ UA := (le_sup_right : N ≤ A.1 ⊔ N)
  have hUAUB : UA ≤ UB := sup_le_sup_right hAB N
  have hAUA : A ≤ UA := (le_sup_left : A.1 ≤ A.1 ⊔ N)
  have hBUB : B ≤ UB := (le_sup_left : B.1 ≤ B.1 ⊔ N)
  have hstep1 : EdgeQuot.trans (EdgeQuot.down hAUA) (EdgeQuot.up hAB) =
      EdgeQuot.trans (EdgeQuot.up hUAUB) (EdgeQuot.down hBUB) := by
    have h1 : EdgeQuot.up hAB = EdgeQuot.trans (EdgeQuot.up (hAB.trans hBUB)) (EdgeQuot.down hBUB) :=
      (EdgeQuot.up_down_le hAB hBUB).symm
    have h2 : EdgeQuot.trans (EdgeQuot.down hAUA) (EdgeQuot.up (hAUA.trans hUAUB)) = EdgeQuot.up hUAUB :=
      EdgeQuot.down_up_le hAUA hUAUB
    rw [h1, ← EdgeQuot.trans_assoc]
    exact congrArg (fun z => EdgeQuot.trans z (EdgeQuot.down hBUB)) h2
  rw [EdgeQuot.trans_assoc, hstep1, ← EdgeQuot.trans_assoc, EdgeQuot.up_up hNUA hUAUB]

/-- Case 2 helper: both endpoints satisfy `⊓ N ≠ ⊥`. -/
lemma gammaU_edge_inf (N : Subgroup G) (hN_bot : N ≠ ⊥) (hN_top : N ≠ ⊤)
    {A B : ReducedSubgroupPoset G} (hAB : A ≤ B) (hAinf : A.1 ⊓ N ≠ ⊥) (hBinf : B.1 ⊓ N ≠ ⊥) :
    let N₀ : ReducedSubgroupPoset G := ⟨N, hN_bot, hN_top⟩
    let JA : ReducedSubgroupPoset G := ⟨A.1 ⊓ N, hAinf, fun h => hN_top (top_le_iff.mp (le_trans (le_of_eq h.symm) inf_le_right))⟩
    let JB : ReducedSubgroupPoset G := ⟨B.1 ⊓ N, hBinf, fun h => hN_top (top_le_iff.mp (le_trans (le_of_eq h.symm) inf_le_right))⟩
    EdgeQuot.trans (EdgeQuot.trans (EdgeQuot.down (show JA ≤ N₀ from (inf_le_right : A.1 ⊓ N ≤ N)))
        (EdgeQuot.up (show JA ≤ A from (inf_le_left : A.1 ⊓ N ≤ A.1)))) (EdgeQuot.up hAB) =
      EdgeQuot.trans (EdgeQuot.down (show JB ≤ N₀ from (inf_le_right : B.1 ⊓ N ≤ N)))
        (EdgeQuot.up (show JB ≤ B from (inf_le_left : B.1 ⊓ N ≤ B.1))) := by
  intro N₀ JA JB
  have hJAJB : JA ≤ JB := inf_le_inf_right N hAB
  have hJBN : JB ≤ N₀ := (inf_le_right : B.1 ⊓ N ≤ N)
  have hJAA : JA ≤ A := (inf_le_left : A.1 ⊓ N ≤ A.1)
  have hJBB : JB ≤ B := (inf_le_left : B.1 ⊓ N ≤ B.1)
  rw [EdgeQuot.trans_assoc, EdgeQuot.up_up hJAA hAB]
  have h1 : EdgeQuot.up (hJAJB.trans hJBB) = EdgeQuot.trans (EdgeQuot.up hJAJB) (EdgeQuot.up hJBB) :=
    (EdgeQuot.up_up hJAJB hJBB).symm
  have h2 : EdgeQuot.trans (EdgeQuot.down (hJAJB.trans hJBN)) (EdgeQuot.up hJAJB) = EdgeQuot.down hJBN :=
    EdgeQuot.down_up_ge hJAJB hJBN
  calc EdgeQuot.trans (EdgeQuot.down (hJAJB.trans hJBN)) (EdgeQuot.up (hJAJB.trans hJBB))
      = EdgeQuot.trans (EdgeQuot.down (hJAJB.trans hJBN))
          (EdgeQuot.trans (EdgeQuot.up hJAJB) (EdgeQuot.up hJBB)) := by rw [h1]
    _ = EdgeQuot.trans (EdgeQuot.trans (EdgeQuot.down (hJAJB.trans hJBN)) (EdgeQuot.up hJAJB))
          (EdgeQuot.up hJBB) := (EdgeQuot.trans_assoc _ _ _).symm
    _ = EdgeQuot.trans (EdgeQuot.down hJBN) (EdgeQuot.up hJBB) := by rw [h2]

/-- Every edge `A ≤ B` between non-complements respects `gammaU`. -/
lemma gammaU_edge_le (N : Subgroup G) (hN_bot : N ≠ ⊥) (hN_top : N ≠ ⊤)
    {A B : ReducedSubgroupPoset G} (hA : ¬ IsComp N A) (hB : ¬ IsComp N B) (hAB : A ≤ B) :
    EdgeQuot.trans (gammaU N hN_bot hN_top A hA) (EdgeQuot.up hAB) =
      gammaU N hN_bot hN_top B hB := by
  classical
  by_cases hAsup : A.1 ⊔ N ≠ ⊤
  · by_cases hBsup : B.1 ⊔ N ≠ ⊤
    · simp only [gammaU, dif_pos hAsup, dif_pos hBsup]
      exact gammaU_edge_sup N hN_bot hN_top hAB hAsup hBsup
    · have hBinf : B.1 ⊓ N ≠ ⊥ := fun h => hB ⟨h, not_not.mp hBsup⟩
      have hM_bot : A.1 ⊔ (B.1 ⊓ N) ≠ ⊥ := fun h =>
        hBinf (le_bot_iff.mp (le_trans (le_sup_right : B.1 ⊓ N ≤ A.1 ⊔ (B.1 ⊓ N)) (le_of_eq h)))
      have hM_sup : (A.1 ⊔ (B.1 ⊓ N)) ⊔ N ≠ ⊤ := by
        have hEq : (A.1 ⊔ (B.1 ⊓ N)) ⊔ N = A.1 ⊔ N := by
          rw [sup_assoc, sup_eq_right.mpr (inf_le_right : B.1 ⊓ N ≤ N)]
        rw [hEq]; exact hAsup
      have hM_top : A.1 ⊔ (B.1 ⊓ N) ≠ ⊤ := fun h => hM_sup (by rw [h, top_sup_eq])
      have hM_inf : (A.1 ⊔ (B.1 ⊓ N)) ⊓ N ≠ ⊥ := fun h =>
        hBinf (le_bot_iff.mp (le_trans (le_inf (le_sup_right : B.1 ⊓ N ≤ A.1 ⊔ (B.1 ⊓ N))
          (inf_le_right : B.1 ⊓ N ≤ N)) (le_of_eq h)))
      let M : ReducedSubgroupPoset G := ⟨A.1 ⊔ (B.1 ⊓ N), hM_bot, hM_top⟩
      have hAM : A ≤ M := show A.1 ≤ A.1 ⊔ (B.1 ⊓ N) from le_sup_left
      have hMB : M ≤ B := show A.1 ⊔ (B.1 ⊓ N) ≤ B.1 from sup_le hAB inf_le_left
      simp only [gammaU, dif_pos hAsup, dif_neg hBsup]
      rw [← EdgeQuot.up_up hAM hMB, ← EdgeQuot.trans_assoc,
        gammaU_edge_sup N hN_bot hN_top hAM hAsup hM_sup,
        gammaU_diamond N hN_bot hN_top M hM_sup hM_inf]
      exact gammaU_edge_inf N hN_bot hN_top hMB hM_inf hBinf
  · have hBsup : ¬ (B.1 ⊔ N ≠ ⊤) := by
      intro h; apply h
      have htop : A.1 ⊔ N = ⊤ := not_not.mp hAsup
      exact top_le_iff.mp (le_trans (le_of_eq htop.symm) (sup_le_sup_right hAB N))
    have hAinf : A.1 ⊓ N ≠ ⊥ := fun h => hA ⟨h, not_not.mp hAsup⟩
    have hBinf : B.1 ⊓ N ≠ ⊥ := fun h => hB ⟨h, not_not.mp hBsup⟩
    simp only [gammaU, dif_neg hAsup, dif_neg hBsup]
    exact gammaU_edge_inf N hN_bot hN_top hAB hAinf hBinf

lemma gammaU_edge (N : Subgroup G) (hN_bot : N ≠ ⊥) (hN_top : N ≠ ⊤)
    {A B : ReducedSubgroupPoset G} (hA : ¬ IsComp N A) (hB : ¬ IsComp N B)
    (h : A ≤ B ∨ B ≤ A) :
    EdgeQuot.trans (gammaU N hN_bot hN_top A hA) (EdgeQuot.single h) =
      gammaU N hN_bot hN_top B hB := by
  rcases h with hAB | hBA
  · exact gammaU_edge_le N hN_bot hN_top hA hB hAB
  · have h1 := gammaU_edge_le N hN_bot hN_top hB hA hBA
    calc EdgeQuot.trans (gammaU N hN_bot hN_top A hA) (EdgeQuot.down hBA)
        = EdgeQuot.trans (EdgeQuot.trans (gammaU N hN_bot hN_top B hB) (EdgeQuot.up hBA))
            (EdgeQuot.down hBA) := by rw [h1]
      _ = gammaU N hN_bot hN_top B hB := by
            rw [EdgeQuot.trans_assoc, EdgeQuot.up_down_self, EdgeQuot.trans_refl]

/-- The strict link of `K` in `Σ' G`. -/
abbrev Link (G : Type u) [Group G] (K : ReducedSubgroupPoset G) : Type u :=
  { H : ReducedSubgroupPoset G // H < K ∨ K < H }

/-- Connected components of `Link G K` under comparability. -/
def LinkComp (G : Type u) [Group G] (K : ReducedSubgroupPoset G) : Type u :=
  Quot (fun x y : Link G K => x.1 ≤ y.1 ∨ y.1 ≤ x.1)

/-- Complements of `N` with nonempty link in `Σ' G`. -/
abbrev CompNonempty (N : Subgroup G) : Type u :=
  { K : ReducedSubgroupPoset G // IsComp N K ∧ Nonempty (Link G K) }

/-- Chosen base element in `Link G K.1` for each `K : CompNonempty N`. -/
noncomputable def baseLink (N : Subgroup G) (K : CompNonempty N) : Link G K.1 :=
  Classical.choice K.2.2

noncomputable def baseComp (N : Subgroup G) (K : CompNonempty N) : LinkComp G K.1 :=
  Quot.mk _ (baseLink N K)

/-- Free generator index type for `π₁(Σ' G, N₀)`. -/
abbrev NonSimpleGen (N : Subgroup G) : Type u :=
  Σ K : CompNonempty N, { c : LinkComp G K.1 // c ≠ baseComp N K }

lemma link_not_isComp {N : Subgroup G} (hN : N.Normal) {K : ReducedSubgroupPoset G}
    (hK : IsComp N K) (x : Link G K) : ¬ IsComp N x.1 := by
  intro hx
  rcases x.2 with hlt | hgt
  · exact hlt.ne (comp_antichain hN hx hK hlt.le)
  · exact hgt.ne (comp_antichain hN hK hx hgt.le)

lemma link_comp_eq {K : ReducedSubgroupPoset G} (x : Link G K) :
    x.1 ≤ K ∨ K ≤ x.1 :=
  x.2.imp le_of_lt le_of_lt

/-- Step valuation into `FreeGroup (NonSimpleGen N)`. -/
noncomputable def stepToFree (N : Subgroup G) (_hN : N.Normal)
    {a b : ReducedSubgroupPoset G} (h : a ≤ b ∨ b ≤ a) : FreeGroup (NonSimpleGen N) :=
  open Classical in
  if hab : a = b then 1
  else if hb : IsComp N b then
    have hlink : a < b ∨ b < a := by
      rcases h with hle | hge
      · exact Or.inl (lt_of_le_of_ne hle hab)
      · exact Or.inr (lt_of_le_of_ne hge (Ne.symm hab))
    let K : CompNonempty N := ⟨b, hb, ⟨⟨a, hlink⟩⟩⟩
    let c : LinkComp G K.1 := Quot.mk _ ⟨a, hlink⟩
    if hc : c = baseComp N K then 1 else FreeGroup.of ⟨K, ⟨c, hc⟩⟩
  else if ha : IsComp N a then
    have hlink : b < a ∨ a < b := by
      rcases h with hle | hge
      · exact Or.inr (lt_of_le_of_ne hle hab)
      · exact Or.inl (lt_of_le_of_ne hge (Ne.symm hab))
    let K : CompNonempty N := ⟨a, ha, ⟨⟨b, hlink⟩⟩⟩
    let c : LinkComp G K.1 := Quot.mk _ ⟨b, hlink⟩
    if hc : c = baseComp N K then 1 else (FreeGroup.of ⟨K, ⟨c, hc⟩⟩)⁻¹
  else 1

lemma stepToFree_refl (N : Subgroup G) (hN : N.Normal) (a : ReducedSubgroupPoset G)
    (h : a ≤ a ∨ a ≤ a) : stepToFree N hN h = 1 := by
  classical simp [stepToFree]

lemma stepToFree_toComp (N : Subgroup G) (hN : N.Normal)
    {a : ReducedSubgroupPoset G} (K : CompNonempty N) (hlink : a < K.1 ∨ K.1 < a) :
    stepToFree N hN (hlink.imp le_of_lt le_of_lt) =
      open Classical in
      let c : LinkComp G K.1 := Quot.mk _ ⟨a, hlink⟩
      if hc : c = baseComp N K then 1 else FreeGroup.of ⟨K, ⟨c, hc⟩⟩ := by
  classical
  have hab : a ≠ K.1 := by rcases hlink with h | h; exact h.ne; exact h.ne'
  simp only [stepToFree, dif_neg hab, dif_pos K.2.1]

lemma stepToFree_fromComp (N : Subgroup G) (hN : N.Normal)
    (K : CompNonempty N) {b : ReducedSubgroupPoset G} (hlink : b < K.1 ∨ K.1 < b) :
    stepToFree N hN (hlink.imp le_of_lt le_of_lt).symm =
      open Classical in
      let c : LinkComp G K.1 := Quot.mk _ ⟨b, hlink⟩
      if hc : c = baseComp N K then 1 else (FreeGroup.of ⟨K, ⟨c, hc⟩⟩)⁻¹ := by
  classical
  have hab : K.1 ≠ b := by rcases hlink with h | h; exact h.ne'; exact h.ne
  have hnb : ¬ IsComp N b := link_not_isComp hN K.2.1 ⟨b, hlink⟩
  simp only [stepToFree, dif_neg hab, dif_neg hnb, dif_pos K.2.1]

lemma stepToFree_notComp (N : Subgroup G) (hN : N.Normal)
    {a b : ReducedSubgroupPoset G} (ha : ¬ IsComp N a) (hb : ¬ IsComp N b) (h : a ≤ b ∨ b ≤ a) :
    stepToFree N hN h = 1 := by
  classical
  by_cases hab : a = b
  · simp [stepToFree, hab]
  · simp [stepToFree, hab, ha, hb]

lemma stepToFree_inv (N : Subgroup G) (hN : N.Normal)
    {a b : ReducedSubgroupPoset G} (h : a ≤ b ∨ b ≤ a) (h' : b ≤ a ∨ a ≤ b) :
    stepToFree N hN h' * stepToFree N hN h = 1 := by
  classical
  by_cases hab : a = b
  · subst hab; simp [stepToFree]
  · by_cases hb : IsComp N b
    · have hlink : a < b ∨ b < a := by
        rcases h with hle | hge
        · exact Or.inl (lt_of_le_of_ne hle hab)
        · exact Or.inr (lt_of_le_of_ne hge (Ne.symm hab))
      let K : CompNonempty N := ⟨b, hb, ⟨⟨a, hlink⟩⟩⟩
      have h1 := stepToFree_toComp N hN K hlink
      have h2 := stepToFree_fromComp N hN K hlink
      change stepToFree N hN (hlink.imp le_of_lt le_of_lt).symm *
        stepToFree N hN (hlink.imp le_of_lt le_of_lt) = 1
      rw [h1, h2]
      dsimp only
      split_ifs <;> simp
    · by_cases ha : IsComp N a
      · have hlink : b < a ∨ a < b := by
          rcases h with hle | hge
          · exact Or.inr (lt_of_le_of_ne hle hab)
          · exact Or.inl (lt_of_le_of_ne hge (Ne.symm hab))
        let K : CompNonempty N := ⟨a, ha, ⟨⟨b, hlink⟩⟩⟩
        have h1 := stepToFree_fromComp N hN K hlink
        have h2 := stepToFree_toComp N hN K hlink
        change stepToFree N hN (hlink.imp le_of_lt le_of_lt) *
          stepToFree N hN (hlink.imp le_of_lt le_of_lt).symm = 1
        rw [h1, h2]
        dsimp only
        split_ifs <;> simp
      · rw [stepToFree_notComp N hN hb ha h', stepToFree_notComp N hN ha hb h, mul_one]

lemma stepToFree_tri (N : Subgroup G) (hN : N.Normal)
    {a b c : ReducedSubgroupPoset G} (hab : a ≤ b) (hbc : b ≤ c) :
    stepToFree N hN (Or.inl hbc) * stepToFree N hN (Or.inl hab) =
      stepToFree N hN (Or.inl (hab.trans hbc)) := by
  classical
  by_cases h1 : a = b
  · subst h1; rw [stepToFree_refl, mul_one]
  by_cases h2 : b = c
  · subst h2; rw [stepToFree_refl, one_mul]
  have hab_lt : a < b := lt_of_le_of_ne hab h1
  have hbc_lt : b < c := lt_of_le_of_ne hbc h2
  have hac_lt : a < c := hab_lt.trans hbc_lt
  by_cases ha : IsComp N a
  · have hnb : ¬ IsComp N b := fun hb => hab_lt.ne (comp_antichain hN ha hb hab)
    have hnc : ¬ IsComp N c := fun hc => hac_lt.ne (comp_antichain hN ha hc (hab.trans hbc))
    let K : CompNonempty N := ⟨a, ha, ⟨⟨b, Or.inr hab_lt⟩⟩⟩
    rw [stepToFree_notComp N hN hnb hnc, one_mul]
    have e1 := stepToFree_fromComp N hN K (b := b) (Or.inr hab_lt)
    have e2 := stepToFree_fromComp N hN K (b := c) (Or.inr hac_lt)
    have hcomp_eq : (Quot.mk (fun x y : Link G K.1 => x.1 ≤ y.1 ∨ y.1 ≤ x.1) ⟨b, Or.inr hab_lt⟩ : LinkComp G K.1) =
        Quot.mk _ ⟨c, Or.inr hac_lt⟩ := Quot.sound (Or.inl hbc)
    have e1' : stepToFree N hN (Or.inl hab) =
        if hc : (Quot.mk _ ⟨b, Or.inr hab_lt⟩ : LinkComp G K.1) = baseComp N K then 1
        else (FreeGroup.of ⟨K, ⟨Quot.mk _ ⟨b, Or.inr hab_lt⟩, hc⟩⟩)⁻¹ := e1
    have e2' : stepToFree N hN (Or.inl (hab.trans hbc)) =
        if hc : (Quot.mk _ ⟨c, Or.inr hac_lt⟩ : LinkComp G K.1) = baseComp N K then 1
        else (FreeGroup.of ⟨K, ⟨Quot.mk _ ⟨c, Or.inr hac_lt⟩, hc⟩⟩)⁻¹ := e2
    rw [e1', e2', hcomp_eq]
  · by_cases hb : IsComp N b
    · have hnc : ¬ IsComp N c := fun hc => hbc_lt.ne (comp_antichain hN hb hc hbc)
      let K : CompNonempty N := ⟨b, hb, ⟨⟨a, Or.inl hab_lt⟩⟩⟩
      rw [stepToFree_notComp N hN ha hnc]
      have e1 : stepToFree N hN (Or.inl hab) =
          if hc : (Quot.mk _ ⟨a, Or.inl hab_lt⟩ : LinkComp G K.1) = baseComp N K then 1
          else FreeGroup.of ⟨K, ⟨Quot.mk _ ⟨a, Or.inl hab_lt⟩, hc⟩⟩ :=
        stepToFree_toComp N hN K (Or.inl hab_lt)
      have e2 : stepToFree N hN (Or.inl hbc) =
          if hc : (Quot.mk _ ⟨c, Or.inr hbc_lt⟩ : LinkComp G K.1) = baseComp N K then 1
          else (FreeGroup.of ⟨K, ⟨Quot.mk _ ⟨c, Or.inr hbc_lt⟩, hc⟩⟩)⁻¹ :=
        stepToFree_fromComp N hN K (Or.inr hbc_lt)
      have hcomp_eq : (Quot.mk (fun x y : Link G K.1 => x.1 ≤ y.1 ∨ y.1 ≤ x.1) ⟨a, Or.inl hab_lt⟩ : LinkComp G K.1) =
          Quot.mk _ ⟨c, Or.inr hbc_lt⟩ := Quot.sound (Or.inl (hab.trans hbc))
      rw [e1, e2, hcomp_eq]
      split_ifs <;> simp
    · by_cases hc : IsComp N c
      · let K : CompNonempty N := ⟨c, hc, ⟨⟨a, Or.inl hac_lt⟩⟩⟩
        rw [stepToFree_notComp N hN ha hb, mul_one]
        have e1 : stepToFree N hN (Or.inl hbc) =
            if h0 : (Quot.mk _ ⟨b, Or.inl hbc_lt⟩ : LinkComp G K.1) = baseComp N K then 1
            else FreeGroup.of ⟨K, ⟨Quot.mk _ ⟨b, Or.inl hbc_lt⟩, h0⟩⟩ :=
          stepToFree_toComp N hN K (Or.inl hbc_lt)
        have e2 : stepToFree N hN (Or.inl (hab.trans hbc)) =
            if h0 : (Quot.mk _ ⟨a, Or.inl hac_lt⟩ : LinkComp G K.1) = baseComp N K then 1
            else FreeGroup.of ⟨K, ⟨Quot.mk _ ⟨a, Or.inl hac_lt⟩, h0⟩⟩ :=
          stepToFree_toComp N hN K (Or.inl hac_lt)
        have hcomp_eq : (Quot.mk (fun x y : Link G K.1 => x.1 ≤ y.1 ∨ y.1 ≤ x.1) ⟨a, Or.inl hac_lt⟩ : LinkComp G K.1) =
            Quot.mk _ ⟨b, Or.inl hbc_lt⟩ := Quot.sound (Or.inl hab)
        rw [e1, e2, hcomp_eq]
      · rw [stepToFree_notComp N hN hb hc, stepToFree_notComp N hN ha hb,
          stepToFree_notComp N hN ha hc, mul_one]

/-- Path valuation into `FreeGroup (NonSimpleGen N)` (reversed order to match `EdgePi1` multiplication). -/
noncomputable def pathToFree (N : Subgroup G) (hN : N.Normal) :
    ∀ {a b : ReducedSubgroupPoset G}, EdgePath (ReducedSubgroupPoset G) a b →
    FreeGroup (NonSimpleGen N)
  | _, _, .nil _ => 1
  | _, _, .step h p => pathToFree N hN p * stepToFree N hN h

lemma pathToFree_append (N : Subgroup G) (hN : N.Normal)
    {a b c : ReducedSubgroupPoset G} (p : EdgePath (ReducedSubgroupPoset G) a b)
    (q : EdgePath (ReducedSubgroupPoset G) b c) :
    pathToFree N hN (p.append q) = pathToFree N hN q * pathToFree N hN p := by
  induction p with
  | nil _ => simp [EdgePath.append, pathToFree]
  | step h p ih => simp [EdgePath.append, pathToFree, ih, mul_assoc]

noncomputable def quotToFree (N : Subgroup G) (hN : N.Normal)
    {a b : ReducedSubgroupPoset G} :
    EdgeQuot (ReducedSubgroupPoset G) a b → FreeGroup (NonSimpleGen N) :=
  Quot.lift (pathToFree N hN) fun p q h => by
    induction h with
    | refl _ => rfl
    | symm _ ih => exact ih.symm
    | trans _ _ ih₁ ih₂ => exact ih₁.trans ih₂
    | congr_append _ _ ih₁ ih₂ => simp only [pathToFree_append, ih₁, ih₂]
    | refl_step a h =>
      simp only [EdgePath.single, pathToFree, one_mul, stepToFree_refl]
    | backtrack h h' =>
      simp only [EdgePath.single, EdgePath.append, pathToFree, one_mul]
      exact stepToFree_inv N hN h h'
    | tri_le hab hbc =>
      simp only [EdgePath.single, EdgePath.append, pathToFree, one_mul]
      exact stepToFree_tri N hN hab hbc

lemma quotToFree_trans (N : Subgroup G) (hN : N.Normal)
    {a b c : ReducedSubgroupPoset G} (p : EdgeQuot (ReducedSubgroupPoset G) a b)
    (q : EdgeQuot (ReducedSubgroupPoset G) b c) :
    quotToFree N hN (EdgeQuot.trans p q) = quotToFree N hN q * quotToFree N hN p :=
  Quot.inductionOn p fun p => Quot.inductionOn q fun q => pathToFree_append N hN p q

/-- Loop in `EdgePi1 _ N₀` attached to any `K : CompNonempty N` and `x : Link G K.1`. -/
noncomputable def linkLoop (N : Subgroup G) (hN : N.Normal) (hN_bot : N ≠ ⊥) (hN_top : N ≠ ⊤)
    (K : CompNonempty N) (x : Link G K.1) :
    EdgePi1 (ReducedSubgroupPoset G) ⟨N, hN_bot, hN_top⟩ :=
  let x₀ := baseLink N K
  let p1 := EdgeQuot.trans (gammaU N hN_bot hN_top x.1 (link_not_isComp hN K.2.1 x))
    (EdgeQuot.single (link_comp_eq x))
  let p2 := EdgeQuot.trans (gammaU N hN_bot hN_top x₀.1 (link_not_isComp hN K.2.1 x₀))
    (EdgeQuot.single (link_comp_eq x₀))
  EdgeQuot.trans p1 p2.symm

/-- `linkLoop` depends only on the connected component of `x` in `Link G K.1`. -/
lemma linkLoop_eq_of_comp (N : Subgroup G) (hN : N.Normal) (hN_bot : N ≠ ⊥) (hN_top : N ≠ ⊤)
    (K : CompNonempty N) {x y : Link G K.1} (hxy : x.1 ≤ y.1 ∨ y.1 ≤ x.1) :
    linkLoop N hN hN_bot hN_top K x = linkLoop N hN hN_bot hN_top K y := by
  dsimp only [linkLoop]
  congr 1
  have hgx : EdgeQuot.trans (gammaU N hN_bot hN_top x.1 (link_not_isComp hN K.2.1 x))
      (EdgeQuot.single hxy) = gammaU N hN_bot hN_top y.1 (link_not_isComp hN K.2.1 y) :=
    gammaU_edge N hN_bot hN_top (link_not_isComp hN K.2.1 x) (link_not_isComp hN K.2.1 y) hxy
  have htri : EdgeQuot.trans (EdgeQuot.single hxy) (EdgeQuot.single (link_comp_eq y)) =
      EdgeQuot.single (link_comp_eq x) := by
    rcases hxy with hle | hge
    · rcases y.2 with hyK | hKy
      · exact EdgeQuot.up_up hle hyK.le
      · rcases x.2 with hxK | hKx
        · exact EdgeQuot.up_down_le hxK.le hKy.le
        · exact EdgeQuot.up_down_ge hKx.le hle
    · rcases x.2 with hxK | hKx
      · rcases y.2 with hyK | hKy
        · exact EdgeQuot.down_up_le hge hxK.le
        · exact (hxK.ne (le_antisymm hxK.le (hKy.le.trans hge))).elim
      · rcases y.2 with hyK | hKy
        · exact EdgeQuot.down_up_ge hyK.le hKx.le
        · exact EdgeQuot.down_down hKy.le hge
  calc EdgeQuot.trans (gammaU N hN_bot hN_top x.1 (link_not_isComp hN K.2.1 x))
          (EdgeQuot.single (link_comp_eq x))
      = EdgeQuot.trans (gammaU N hN_bot hN_top x.1 (link_not_isComp hN K.2.1 x))
          (EdgeQuot.trans (EdgeQuot.single hxy) (EdgeQuot.single (link_comp_eq y))) := by rw [htri]
    _ = EdgeQuot.trans (EdgeQuot.trans (gammaU N hN_bot hN_top x.1 (link_not_isComp hN K.2.1 x))
          (EdgeQuot.single hxy)) (EdgeQuot.single (link_comp_eq y)) := (EdgeQuot.trans_assoc _ _ _).symm
    _ = EdgeQuot.trans (gammaU N hN_bot hN_top y.1 (link_not_isComp hN K.2.1 y))
          (EdgeQuot.single (link_comp_eq y)) := by rw [hgx]

noncomputable def compLoop (N : Subgroup G) (hN : N.Normal) (hN_bot : N ≠ ⊥) (hN_top : N ≠ ⊤)
    (K : CompNonempty N) : LinkComp G K.1 → EdgePi1 (ReducedSubgroupPoset G) ⟨N, hN_bot, hN_top⟩ :=
  Quot.lift (linkLoop N hN hN_bot hN_top K) fun _ _ h => linkLoop_eq_of_comp N hN hN_bot hN_top K h

lemma compLoop_base (N : Subgroup G) (hN : N.Normal) (hN_bot : N ≠ ⊥) (hN_top : N ≠ ⊤)
    (K : CompNonempty N) : compLoop N hN hN_bot hN_top K (baseComp N K) = 1 :=
  EdgeQuot.trans_symm _

noncomputable def freeToEdgePi1 (N : Subgroup G) (hN : N.Normal) (hN_bot : N ≠ ⊥) (hN_top : N ≠ ⊤) :
    FreeGroup (NonSimpleGen N) →* EdgePi1 (ReducedSubgroupPoset G) ⟨N, hN_bot, hN_top⟩ :=
  FreeGroup.lift fun g => compLoop N hN hN_bot hN_top g.1 g.2.1

/-- Canonical path from `N₀` to any non-isolated vertex `v` (`¬ IsComp N v ∨ Nonempty (Link G v)`). -/
noncomputable def deltaPath (N : Subgroup G) (hN : N.Normal) (hN_bot : N ≠ ⊥) (hN_top : N ≠ ⊤)
    (v : ReducedSubgroupPoset G) (hv : ¬ IsComp N v ∨ Nonempty (Link G v)) :
    EdgeQuot (ReducedSubgroupPoset G) ⟨N, hN_bot, hN_top⟩ v :=
  open Classical in
  if hU : ¬ IsComp N v then
    gammaU N hN_bot hN_top v hU
  else
    have hK : IsComp N v := not_not.mp hU
    have hL : Nonempty (Link G v) := hv.resolve_left hU
    let K : CompNonempty N := ⟨v, hK, hL⟩
    let x₀ := baseLink N K
    EdgeQuot.trans (gammaU N hN_bot hN_top x₀.1 (link_not_isComp hN hK x₀))
      (EdgeQuot.single (link_comp_eq x₀))

noncomputable def nonSimple_edgePi1_equiv (N : Subgroup G) (hN : N.Normal) (hN_bot : N ≠ ⊥) (hN_top : N ≠ ⊤) :
    EdgePi1 (ReducedSubgroupPoset G) ⟨N, hN_bot, hN_top⟩ ≃* FreeGroup (NonSimpleGen N) := by
  let N₀ : ReducedSubgroupPoset G := ⟨N, hN_bot, hN_top⟩
  let Φ : EdgePi1 (ReducedSubgroupPoset G) N₀ →* FreeGroup (NonSimpleGen N) :=
    { toFun := quotToFree N hN
      map_one' := rfl
      map_mul' := fun p q => quotToFree_trans N hN q p }
  let Ψ := freeToEdgePi1 N hN hN_bot hN_top
  -- First: `Φ (Ψ g) = g` on generators
  have hΦ_gammaU : ∀ (H : ReducedSubgroupPoset G) (hU : ¬ IsComp N H),
      quotToFree N hN (gammaU N hN_bot hN_top H hU) = 1 := by
    classical
    intro H hU
    unfold gammaU
    dsimp only
    split_ifs with hsup
    · let M : ReducedSubgroupPoset G :=
        ⟨H.1 ⊔ N, fun h => hN_bot (le_bot_iff.mp (le_trans le_sup_right (le_of_eq h))), hsup⟩
      have hM : ¬ IsComp N M := fun h => hsup (by simpa [M, sup_assoc] using h.2)
      rw [quotToFree_trans]
      have e1 : quotToFree N hN (EdgeQuot.up (show N₀ ≤ M from (le_sup_right : N ≤ H.1 ⊔ N))) = 1 := by
        change 1 * stepToFree N hN _ = 1
        rw [one_mul, stepToFree_notComp N hN (not_isComp_self N hN_bot hN_top) hM]
      have e2 : quotToFree N hN (EdgeQuot.down (show H ≤ M from (le_sup_left : H.1 ≤ H.1 ⊔ N))) = 1 := by
        change 1 * stepToFree N hN _ = 1
        rw [one_mul, stepToFree_notComp N hN hM hU]
      rw [e1, e2, mul_one]
    · have hinf : H.1 ⊓ N ≠ ⊥ := fun h => hU ⟨h, not_not.mp hsup⟩
      let M : ReducedSubgroupPoset G :=
        ⟨H.1 ⊓ N, hinf, fun h => hN_top (top_le_iff.mp (le_trans (le_of_eq h.symm) inf_le_right))⟩
      have hM : ¬ IsComp N M := fun h => hinf (by simpa [M, inf_assoc] using h.1)
      rw [quotToFree_trans]
      have e1 : quotToFree N hN (EdgeQuot.down (show M ≤ N₀ from (inf_le_right : H.1 ⊓ N ≤ N))) = 1 := by
        change 1 * stepToFree N hN _ = 1
        rw [one_mul, stepToFree_notComp N hN (not_isComp_self N hN_bot hN_top) hM]
      have e2 : quotToFree N hN (EdgeQuot.up (show M ≤ H from (inf_le_left : H.1 ⊓ N ≤ H.1))) = 1 := by
        change 1 * stepToFree N hN _ = 1
        rw [one_mul, stepToFree_notComp N hN hM hU]
      rw [e1, e2, mul_one]
  have hΦ_symm : ∀ {a b : ReducedSubgroupPoset G} (p : EdgeQuot (ReducedSubgroupPoset G) a b),
      quotToFree N hN p.symm = (quotToFree N hN p)⁻¹ := by
    intro a b p
    have hmul : quotToFree N hN p.symm * quotToFree N hN p = 1 := by
      rw [← quotToFree_trans N hN p p.symm, EdgeQuot.trans_symm]; rfl
    exact eq_inv_of_mul_eq_one_left hmul
  have hright : ∀ y : FreeGroup (NonSimpleGen N), Φ (Ψ y) = y := by
    intro y
    have hcomp : Φ.comp Ψ = MonoidHom.id _ := by
      apply FreeGroup.ext_hom
      intro g
      rcases g with ⟨K, ⟨c, hc⟩⟩
      refine Quot.inductionOn c (fun x hc => ?_) hc
      simp only [MonoidHom.comp_apply, MonoidHom.id_apply, Φ, Ψ, freeToEdgePi1,
        FreeGroup.lift_apply_of, MonoidHom.coe_mk]
      change quotToFree N hN (linkLoop N hN hN_bot hN_top K x) = FreeGroup.of ⟨K, ⟨Quot.mk _ x, hc⟩⟩
      unfold linkLoop
      rw [quotToFree_trans, hΦ_symm, quotToFree_trans, quotToFree_trans, hΦ_gammaU, hΦ_gammaU,
        mul_one, mul_one]
      have h1 : quotToFree N hN (EdgeQuot.single (link_comp_eq x)) = FreeGroup.of ⟨K, ⟨Quot.mk _ x, hc⟩⟩ := by
        change 1 * stepToFree N hN (link_comp_eq x) = _
        rw [one_mul, stepToFree_toComp N hN K x.2]
        dsimp only; rw [dif_neg hc]
      have h2 : quotToFree N hN (EdgeQuot.single (link_comp_eq (baseLink N K))) = 1 := by
        change 1 * stepToFree N hN (link_comp_eq (baseLink N K)) = 1
        rw [one_mul, stepToFree_toComp N hN K (baseLink N K).2]
        dsimp only; split_ifs with h
        · rfl
        · exact (h rfl).elim
      rw [h1, h2, inv_one, one_mul]
    exact DFunLike.congr_fun hcomp y
  -- Second: `Ψ (Φ x) = x`
  have hstep_Ψ : ∀ {a b : ReducedSubgroupPoset G}
      (ha : ¬ IsComp N a ∨ Nonempty (Link G a)) (hb : ¬ IsComp N b ∨ Nonempty (Link G b))
      (h : a ≤ b ∨ b ≤ a),
      Ψ (stepToFree N hN h) =
        EdgeQuot.trans (deltaPath N hN hN_bot hN_top a ha)
          (EdgeQuot.trans (EdgeQuot.single h) (deltaPath N hN hN_bot hN_top b hb).symm) := by
    classical
    intro a b ha hb h
    by_cases hab : a = b
    · subst hab
      rw [stepToFree_refl, map_one, EdgeQuot.single_refl, EdgeQuot.refl_trans, EdgeQuot.trans_symm]
      rfl
    · by_cases hbc : IsComp N b
      · have hlink : a < b ∨ b < a := by
          rcases h with hle | hge
          · exact Or.inl (lt_of_le_of_ne hle hab)
          · exact Or.inr (lt_of_le_of_ne hge (Ne.symm hab))
        let K : CompNonempty N := ⟨b, hbc, ⟨⟨a, hlink⟩⟩⟩
        have hna : ¬ IsComp N a := link_not_isComp hN hbc ⟨a, hlink⟩
        have hval := stepToFree_toComp N hN K hlink
        change Ψ (stepToFree N hN (hlink.imp le_of_lt le_of_lt)) = _
        rw [hval]
        simp only [deltaPath, dif_pos hna, dif_neg (not_not.mpr hbc)]
        rw [← EdgeQuot.trans_assoc]
        split_ifs with hc
        · rw [map_one]
          have : linkLoop N hN hN_bot hN_top K ⟨a, hlink⟩ = 1 := by
            change compLoop N hN hN_bot hN_top K (Quot.mk _ ⟨a, hlink⟩) = 1
            rw [hc, compLoop_base]
          exact this.symm
        · simp only [Ψ, freeToEdgePi1, FreeGroup.lift_apply_of]
          rfl
      · by_cases hac : IsComp N a
        · have hlink : b < a ∨ a < b := by
            rcases h with hle | hge
            · exact Or.inr (lt_of_le_of_ne hle hab)
            · exact Or.inl (lt_of_le_of_ne hge (Ne.symm hab))
          let K : CompNonempty N := ⟨a, hac, ⟨⟨b, hlink⟩⟩⟩
          have hval := stepToFree_fromComp N hN K hlink
          change Ψ (stepToFree N hN (hlink.imp le_of_lt le_of_lt).symm) = _
          rw [hval]
          simp only [deltaPath, dif_neg (not_not.mpr hac), dif_pos hbc]
          have hsymm_eq : EdgeQuot.trans
              (EdgeQuot.trans (gammaU N hN_bot hN_top (baseLink N K).1 (link_not_isComp hN hac (baseLink N K)))
                (EdgeQuot.single (link_comp_eq (baseLink N K))))
              (EdgeQuot.trans (EdgeQuot.single (link_comp_eq ⟨b, hlink⟩).symm)
                (gammaU N hN_bot hN_top b hbc).symm) =
              (linkLoop N hN hN_bot hN_top K ⟨b, hlink⟩)⁻¹ := by
            have hss : ∀ {x y : ReducedSubgroupPoset G} (q : EdgeQuot (ReducedSubgroupPoset G) x y),
                q.symm.symm = q := fun q => by
              calc q.symm.symm = EdgeQuot.trans q.symm.symm (EdgeQuot.trans q.symm q) := by
                    rw [EdgeQuot.symm_trans, EdgeQuot.trans_refl]
                _ = EdgeQuot.trans (EdgeQuot.trans q.symm.symm q.symm) q := (EdgeQuot.trans_assoc _ _ _).symm
                _ = q := by rw [EdgeQuot.symm_trans, EdgeQuot.refl_trans]
            change _ = EdgeQuot.symm (EdgeQuot.trans
              (EdgeQuot.trans (gammaU N hN_bot hN_top b hbc) (EdgeQuot.single (link_comp_eq ⟨b, hlink⟩)))
              (EdgeQuot.trans (gammaU N hN_bot hN_top (baseLink N K).1 (link_not_isComp hN hac (baseLink N K)))
                (EdgeQuot.single (link_comp_eq (baseLink N K)))).symm)
            rw [EdgeQuot.symm_trans_eq, hss, EdgeQuot.symm_trans_eq, EdgeQuot.symm_single]
          rw [hsymm_eq]
          split_ifs with hc
          · rw [map_one]
            have : linkLoop N hN hN_bot hN_top K ⟨b, hlink⟩ = 1 := by
              change compLoop N hN hN_bot hN_top K (Quot.mk _ ⟨b, hlink⟩) = 1
              rw [hc, compLoop_base]
            rw [this, inv_one]
          · rw [map_inv]
            simp only [Ψ, freeToEdgePi1, FreeGroup.lift_apply_of]
            rfl
        · rw [stepToFree_notComp N hN hac hbc h, map_one]
          simp only [deltaPath, dif_pos hac, dif_pos hbc]
          rw [← EdgeQuot.trans_assoc, gammaU_edge N hN_bot hN_top hac hbc h, EdgeQuot.trans_symm]
          rfl
  have hpath_Ψ : ∀ {a b : ReducedSubgroupPoset G} (p : EdgePath (ReducedSubgroupPoset G) a b)
      (ha : ¬ IsComp N a ∨ Nonempty (Link G a)),
      ∃ hb : ¬ IsComp N b ∨ Nonempty (Link G b),
        Ψ (pathToFree N hN p) =
          EdgeQuot.trans (deltaPath N hN hN_bot hN_top a ha)
            (EdgeQuot.trans (EdgeQuot.mk p) (deltaPath N hN hN_bot hN_top b hb).symm) := by
    intro a b p
    induction p with
    | nil a =>
      intro ha
      refine ⟨ha, ?_⟩
      change Ψ 1 = EdgeQuot.trans (deltaPath N hN hN_bot hN_top a ha)
        (EdgeQuot.trans (EdgeQuot.refl a) (deltaPath N hN hN_bot hN_top a ha).symm)
      rw [map_one, EdgeQuot.refl_trans, EdgeQuot.trans_symm]; rfl
    | @step a b c h p ih =>
      intro ha
      have hb : ¬ IsComp N b ∨ Nonempty (Link G b) := by
        by_cases hab : a = b
        · exact hab ▸ ha
        · refine Or.inr ⟨⟨a, ?_⟩⟩
          rcases h with hle | hge
          · exact Or.inl (lt_of_le_of_ne hle hab)
          · exact Or.inr (lt_of_le_of_ne hge (Ne.symm hab))
      obtain ⟨hc, ihc⟩ := ih hb
      refine ⟨hc, ?_⟩
      rw [pathToFree, map_mul]
      change EdgeQuot.trans (Ψ (stepToFree N hN h)) (Ψ (pathToFree N hN p)) = _
      rw [hstep_Ψ ha hb h, ihc, EdgeQuot.mk_step]
      simp only [EdgeQuot.trans_assoc]
      congr 1; congr 1
      rw [← EdgeQuot.trans_assoc (deltaPath N hN hN_bot hN_top b hb).symm,
        EdgeQuot.symm_trans, EdgeQuot.refl_trans]
  have hleft : ∀ x : EdgePi1 (ReducedSubgroupPoset G) N₀, Ψ (Φ x) = x := by
    intro x
    refine Quot.inductionOn x fun p => ?_
    have hN₀ : ¬ IsComp N N₀ ∨ Nonempty (Link G N₀) := Or.inl (not_isComp_self N hN_bot hN_top)
    obtain ⟨hN₀', hp⟩ := hpath_Ψ p hN₀
    have hδ : deltaPath N hN hN_bot hN_top N₀ hN₀ = EdgeQuot.refl N₀ := by
      classical
      dsimp only [deltaPath, N₀]
      rw [dif_pos (not_isComp_self N hN_bot hN_top)]
      exact gammaU_self N hN_bot hN_top
    change Ψ (pathToFree N hN p) = EdgeQuot.mk p
    rw [hp, hδ, EdgeQuot.refl_trans, EdgeQuot.symm_refl, EdgeQuot.trans_refl]
  exact
    { toFun := Φ
      invFun := Ψ
      left_inv := hleft
      right_inv := hright
      map_mul' := Φ.map_mul }

/-- Clause 1: every non-simple group has a free `ReducedSubgroupPi1`. -/
theorem nonSimple_reducedSubgroupPi1_free (G : Type u) [Group G] (hns : ¬ IsSimpleGroup G)
    (H₀ : ReducedSubgroupPoset G) :
    ∃ (S : Type u), Nonempty (ReducedSubgroupPi1 G H₀ ≃* FreeGroup S) := by
  have hnt : Nontrivial G := by
    by_contra h
    rw [not_nontrivial_iff_subsingleton] at h
    exact H₀.2.1 (Subsingleton.elim H₀.1 ⊥)
  have hexN : ∃ N : Subgroup G, N.Normal ∧ N ≠ ⊥ ∧ N ≠ ⊤ := by
    by_contra hall
    push Not at hall
    apply hns
    exact ⟨fun N hNn => by
      by_cases hb : N = ⊥
      · exact Or.inl hb
      · exact Or.inr (hall N hNn hb)⟩
  obtain ⟨N, hNn, hNb, hNt⟩ := hexN
  let N₀ : ReducedSubgroupPoset G := ⟨N, hNb, hNt⟩
  have eTop := fundamentalGroupWithUpperSetEquivEdgePi1 (P := ReducedSubgroupPoset G) H₀
  by_cases hU : ¬ IsComp N H₀
  · let γ : EdgeQuot (ReducedSubgroupPoset G) H₀ N₀ := (gammaU N hNb hNt H₀ hU).symm
    exact ⟨NonSimpleGen N, ⟨(eTop.trans (edgePi1Conj γ)).trans (nonSimple_edgePi1_equiv N hNn hNb hNt)⟩⟩
  · have hK : IsComp N H₀ := not_not.mp hU
    by_cases hL : Nonempty (Link G H₀)
    · obtain ⟨A⟩ := hL
      have hAn : ¬ IsComp N A.1 := link_not_isComp hNn hK A
      let γ : EdgeQuot (ReducedSubgroupPoset G) H₀ N₀ :=
        EdgeQuot.trans (EdgeQuot.single (link_comp_eq A).symm) (gammaU N hNb hNt A.1 hAn).symm
      exact ⟨NonSimpleGen N, ⟨(eTop.trans (edgePi1Conj γ)).trans (nonSimple_edgePi1_equiv N hNn hNb hNt)⟩⟩
    · -- `H₀` is an isolated vertex in `Σ' G`, so `EdgePi1 _ H₀` is trivial (`≃* FreeGroup PEmpty`)!
      have hiso : ∀ y : ReducedSubgroupPoset G, (H₀ ≤ y ∨ y ≤ H₀) → y = H₀ := by
        intro y hy
        by_contra hne
        apply hL
        refine ⟨⟨y, ?_⟩⟩
        rcases hy with hle | hge
        · exact Or.inr (lt_of_le_of_ne hle (Ne.symm hne))
        · exact Or.inl (lt_of_le_of_ne hge hne)
      have hpath_eq : ∀ {a : ReducedSubgroupPoset G} (p : EdgePath (ReducedSubgroupPoset G) H₀ a),
          ∃ ha : a = H₀, EdgeQuot.mk p = (EdgeQuot.refl H₀).cast rfl ha.symm := by
        intro a p
        have hgen : ∀ {x y : ReducedSubgroupPoset G} (q : EdgePath (ReducedSubgroupPoset G) x y)
            (hx : x = H₀), ∃ hy : y = H₀, EdgeQuot.mk q = (EdgeQuot.refl x).cast rfl (hx.trans hy.symm) := by
          intro x y q
          induction q with
          | nil x => intro hx; exact ⟨hx, rfl⟩
          | @step x y z h q ih =>
            intro hx
            subst x
            have hy : y = H₀ := hiso y h
            obtain ⟨hz, hqz⟩ := ih hy
            refine ⟨hz, ?_⟩
            subst y; subst z
            rw [EdgeQuot.mk_step, EdgeQuot.single_refl, EdgeQuot.refl_trans]
            exact hqz
        exact hgen p rfl
      have hss : Subsingleton (EdgePi1 (ReducedSubgroupPoset G) H₀) := by
        refine ⟨fun x y => ?_⟩
        have h1 : ∀ z : EdgePi1 (ReducedSubgroupPoset G) H₀, z = 1 := fun z =>
          Quot.inductionOn z fun p => by
            obtain ⟨_, hp⟩ := hpath_eq p
            exact hp
        exact (h1 x).trans (h1 y).symm
      have hssTop : Subsingleton (ReducedSubgroupPi1 G H₀) := eTop.toEquiv.subsingleton
      have hssFree : Subsingleton (FreeGroup (PEmpty : Type u)) := by
        refine ⟨fun x y => ?_⟩
        have h1 : ∀ z : FreeGroup (PEmpty : Type u), z = 1 := fun z => by
          have : MonoidHom.id (FreeGroup (PEmpty : Type u)) = (1 : _ →* _) := by
            apply FreeGroup.ext_hom; intro e; exact e.elim
          exact DFunLike.congr_fun this z
        exact (h1 x).trans (h1 y).symm
      exact ⟨PEmpty, ⟨{
        toFun := fun _ => 1
        invFun := fun _ => 1
        left_inv := fun _ => Subsingleton.elim _ _
        right_inv := fun _ => Subsingleton.elim _ _
        map_mul' := fun _ _ => Subsingleton.elim _ _ }⟩⟩

end NonSimple

/-! ## Section 4: Nontrivial free groups have trivial `ReducedSubgroupPi1` -/

section FreeGroupTrivial

open OMA.S_mo_138111

/-- Conical contraction lemma for `EdgePi1`: if `f : P → P` is monotone with `f x ≤ x` and
`f x ≤ c`, then `EdgePi1 P x₀` is trivial for every `x₀`. -/
lemma edgePi1_subsingleton_of_conical {P : Type u} [PartialOrder P]
    (c : P) (f : P → P) (hf_mono : Monotone f) (hf_le : ∀ x, f x ≤ x) (hf_c : ∀ x, f x ≤ c)
    (x₀ : P) : Subsingleton (EdgePi1 P x₀) := by
  let γ (x : P) : EdgeQuot P c x := EdgeQuot.vpath (hf_c x) (hf_le x)
  have hstep : ∀ {a b : P} (h : a ≤ b ∨ b ≤ a),
      EdgeQuot.trans (γ a) (EdgeQuot.single h) = γ b := by
    have hle : ∀ {a b : P} (hab : a ≤ b),
        EdgeQuot.trans (γ a) (EdgeQuot.up hab) = γ b := by
      intro a b hab
      have hfab : f a ≤ f b := hf_mono hab
      calc EdgeQuot.trans (EdgeQuot.vpath (hf_c a) (hf_le a)) (EdgeQuot.up hab)
          = EdgeQuot.vpath (hf_c a) ((hf_le a).trans hab) :=
            EdgeQuot.vpath_trans_up (hf_c a) (hf_le a) hab
        _ = EdgeQuot.trans (EdgeQuot.down (hfab.trans (hf_c b)))
              (EdgeQuot.up (hfab.trans (hf_le b))) := rfl
        _ = EdgeQuot.trans (EdgeQuot.down (hfab.trans (hf_c b)))
              (EdgeQuot.trans (EdgeQuot.up hfab) (EdgeQuot.up (hf_le b))) := by
            rw [EdgeQuot.up_up]
        _ = EdgeQuot.trans (EdgeQuot.trans (EdgeQuot.down (hfab.trans (hf_c b)))
              (EdgeQuot.up hfab)) (EdgeQuot.up (hf_le b)) := (EdgeQuot.trans_assoc _ _ _).symm
        _ = EdgeQuot.trans (EdgeQuot.down (hf_c b)) (EdgeQuot.up (hf_le b)) := by
            rw [EdgeQuot.down_up_ge hfab (hf_c b)]
    intro a b h
    rcases h with hab | hba
    · exact hle hab
    · calc EdgeQuot.trans (γ a) (EdgeQuot.down hba)
          = EdgeQuot.trans (EdgeQuot.trans (γ b) (EdgeQuot.up hba)) (EdgeQuot.down hba) := by
              rw [hle hba]
        _ = γ b := by rw [EdgeQuot.trans_assoc, EdgeQuot.up_down_self, EdgeQuot.trans_refl]
  have hpath : ∀ {a b : P} (p : EdgePath P a b),
      EdgeQuot.trans (γ a) (EdgeQuot.mk p) = γ b := by
    intro a b p
    induction p with
    | nil _ => exact EdgeQuot.trans_refl _
    | step h p ih => rw [EdgeQuot.mk_step, ← EdgeQuot.trans_assoc, hstep h, ih]
  refine ⟨fun x y => ?_⟩
  have h1 : ∀ z : EdgePi1 P x₀, z = 1 := fun z =>
    Quot.inductionOn z fun p =>
      EdgeQuot.trans_left_cancel ((hpath p).trans (EdgeQuot.trans_refl (γ x₀)).symm)
  exact (h1 x).trans (h1 y).symm

/-- Reduced words in a free group have no 2-torsion (`w ≠ 1 → w * w ≠ 1`). -/
lemma freeGroup_no_two_torsion {S : Type u} {w : FreeGroup S} (hw : w ≠ 1) : w * w ≠ 1 := by
  classical
  intro hww
  have hinv : w = w⁻¹ := eq_inv_of_mul_eq_one_left hww
  let L : List (S × Bool) := FreeGroup.toWord w
  have hred : FreeGroup.IsReduced L := FreeGroup.isReduced_toWord
  have hL_ne : L ≠ [] := fun h0 => hw (FreeGroup.toWord_eq_nil_iff.mp h0)
  have hL_inv : L = FreeGroup.invRev L := by
    change FreeGroup.toWord w = FreeGroup.invRev (FreeGroup.toWord w)
    rw [← FreeGroup.toWord_inv, ← hinv]
  have hcontra : ∀ (n : ℕ) (M : List (S × Bool)), M.length = n →
      FreeGroup.IsReduced M → M = FreeGroup.invRev M → M = [] := by
    intro n
    induction n using Nat.strong_induction_on with
    | h n ih =>
      intro M hlen hMred hMinv
      cases M with
      | nil => rfl
      | cons a rest =>
        cases hrest : rest.reverse with
        | nil =>
          have hr : rest = [] := List.reverse_eq_nil_iff.mp hrest
          subst hr
          simp only [FreeGroup.invRev, List.reverse_cons, List.reverse_nil, List.nil_append,
            List.map_cons, List.map_nil, List.cons.injEq, and_true] at hMinv
          have hfalse : a.2 = !a.2 := congrArg Prod.snd hMinv
          cases h : a.2 <;> simp [h] at hfalse
        | cons b midRev =>
          have hr : rest = midRev.reverse ++ [b] := by
            have := congrArg List.reverse hrest
            simpa using this
          let mid := midRev.reverse
          have hM : a :: rest = a :: (mid ++ [b]) := by rw [hr]
          rw [hM] at hMinv hMred hlen
          have hinv_eq : FreeGroup.invRev (a :: (mid ++ [b])) =
              (b.1, !b.2) :: (FreeGroup.invRev mid ++ [(a.1, !a.2)]) := by
            simp [FreeGroup.invRev, List.reverse_append]
          rw [hinv_eq] at hMinv
          have ha_eq : a = (b.1, !b.2) := (List.cons.inj hMinv).1
          have htail : mid ++ [b] = FreeGroup.invRev mid ++ [(a.1, !a.2)] := (List.cons.inj hMinv).2
          have hmid_inv : mid = FreeGroup.invRev mid := by
            have := congrArg List.dropLast htail
            simpa [List.dropLast_concat] using this
          have hmid_red : FreeGroup.IsReduced mid := by
            have h1 : FreeGroup.IsReduced (mid ++ [b]) := List.IsChain.tail hMred
            exact List.IsChain.left_of_append h1
          have hmid_len : mid.length < n := by
            simp only [List.length_cons, List.length_append] at hlen
            omega
          have hmid_nil : mid = [] := ih mid.length hmid_len mid rfl hmid_red hmid_inv
          rw [hmid_nil] at hMred
          simp only [List.nil_append] at hMred
          have hnot := FreeGroup.isReduced_cons_cons.mp hMred
          rw [ha_eq] at hnot
          have hfalse : (!b.2) = b.2 := hnot.1 rfl
          cases h : b.2 <;> simp [h] at hfalse
  exact hL_ne (hcontra L.length L rfl hred hL_inv)

/-- Clause 2: every nontrivial free group has trivial `ReducedSubgroupPi1`. -/
theorem freeGroup_reducedSubgroupPi1_subsingleton (S : Type u) (hS : Nonempty S)
    (H₀ : ReducedSubgroupPoset (FreeGroup S)) :
    Subsingleton (ReducedSubgroupPi1 (FreeGroup S) H₀) := by
  classical
  obtain ⟨s₀⟩ := hS
  let φ : FreeGroup S →* Multiplicative (ZMod 2) :=
    FreeGroup.lift fun s => if s = s₀ then Multiplicative.ofAdd (1 : ZMod 2) else 1
  let N : Subgroup (FreeGroup S) := φ.ker
  have hsq_mem : ∀ g : FreeGroup S, g * g ∈ N := by
    intro g
    change φ (g * g) = 1
    rw [map_mul]
    show Multiplicative.ofAdd (Multiplicative.toAdd (φ g) + Multiplicative.toAdd (φ g)) = 1
    have h2 : ∀ x : ZMod 2, x + x = 0 := by decide
    rw [h2]
    rfl
  have hof_not_mem : FreeGroup.of s₀ ∉ N := by
    change φ (FreeGroup.of s₀) ≠ 1
    have hval : φ (FreeGroup.of s₀) = Multiplicative.ofAdd (1 : ZMod 2) := by
      simp [φ]
    rw [hval]
    decide
  have hN_top : N ≠ ⊤ := fun h => hof_not_mem (h.symm ▸ trivial)
  have hN_bot : N ≠ ⊥ := by
    intro h
    have hmem : FreeGroup.of s₀ * FreeGroup.of s₀ ∈ N := hsq_mem _
    rw [h] at hmem
    have hof_ne : FreeGroup.of s₀ ≠ 1 := FreeGroup.of_ne_one s₀
    exact freeGroup_no_two_torsion hof_ne hmem
  let N₀ : ReducedSubgroupPoset (FreeGroup S) := ⟨N, hN_bot, hN_top⟩
  let f : ReducedSubgroupPoset (FreeGroup S) → ReducedSubgroupPoset (FreeGroup S) := fun H =>
    ⟨H.1 ⊓ N, by
      intro hinf
      have hne : ∃ g ∈ H.1, g ≠ 1 := by
        by_contra hall; push Not at hall
        exact H.2.1 (le_bot_iff.mp fun g hg => hall g hg)
      obtain ⟨g, hgH, hg1⟩ := hne
      have hgg : g * g ∈ H.1 ⊓ N := ⟨H.1.mul_mem hgH hgH, hsq_mem g⟩
      rw [hinf] at hgg
      exact freeGroup_no_two_torsion hg1 hgg,
     fun htop => hN_top (top_le_iff.mp (htop ▸ inf_le_right))⟩
  have hf_mono : Monotone f := fun _ _ h => show _ ⊓ N ≤ _ ⊓ N from inf_le_inf_right N h
  have hf_le : ∀ H, f H ≤ H := fun _ => show _ ⊓ N ≤ _ from inf_le_left
  have hf_c : ∀ H, f H ≤ N₀ := fun _ => show _ ⊓ N ≤ N from inf_le_right
  have hss : Subsingleton (EdgePi1 (ReducedSubgroupPoset (FreeGroup S)) H₀) :=
    edgePi1_subsingleton_of_conical N₀ f hf_mono hf_le hf_c H₀
  exact (fundamentalGroupWithUpperSetEquivEdgePi1 H₀).toEquiv.subsingleton

end FreeGroupTrivial

/-! ## Section 5: Non-3-generated groups have trivial `ReducedSubgroupPi1` -/

section NonThreeGen

open OMA.S_mo_138111

theorem nonThreeGen_reducedSubgroupPi1_subsingleton (G : Type u) [Group G]
    (hgen : ∀ x y z : G, Subgroup.closure ({x, y, z} : Set G) ≠ ⊤)
    (H₀ : ReducedSubgroupPoset G) :
    Subsingleton (ReducedSubgroupPi1 G H₀) := by
  have hpick : ∀ H : ReducedSubgroupPoset G, ∃ g : G, g ∈ H.1 ∧ g ≠ 1 := by
    intro H
    by_contra hall; push Not at hall
    exact H.2.1 (le_bot_iff.mp fun g hg => hall g hg)
  let g (H : ReducedSubgroupPoset G) : G := (hpick H).choose
  have hg_mem (H : ReducedSubgroupPoset G) : g H ∈ H.1 := (hpick H).choose_spec.1
  have hg_ne (H : ReducedSubgroupPoset G) : g H ≠ 1 := (hpick H).choose_spec.2
  let cyc (x : G) (hx : x ≠ 1) : ReducedSubgroupPoset G :=
    ⟨Subgroup.closure ({x} : Set G),
      fun h => hx (by
        have : x ∈ Subgroup.closure ({x} : Set G) := Subgroup.subset_closure (by simp)
        rw [h] at this; exact this),
      by
        have hEq : ({x} : Set G) = {x, x, x} := by ext; simp
        rw [hEq]; exact hgen x x x⟩
  let pair (x y : G) (hx : x ≠ 1) : ReducedSubgroupPoset G :=
    ⟨Subgroup.closure ({x, y} : Set G),
      fun h => hx (by
        have : x ∈ Subgroup.closure ({x, y} : Set G) := Subgroup.subset_closure (by simp)
        rw [h] at this; exact this),
      by
        have hEq : ({x, y} : Set G) = {x, y, y} := by ext; simp
        rw [hEq]; exact hgen x y y⟩
  let triple (x y z : G) (hx : x ≠ 1) : ReducedSubgroupPoset G :=
    ⟨Subgroup.closure ({x, y, z} : Set G),
      fun h => hx (by
        have : x ∈ Subgroup.closure ({x, y, z} : Set G) := Subgroup.subset_closure (by simp)
        rw [h] at this; exact this),
      hgen x y z⟩
  let g₀ : G := g H₀
  have hg₀ : g₀ ≠ 1 := hg_ne H₀
  let base : ReducedSubgroupPoset G := cyc g₀ hg₀
  let γ (H : ReducedSubgroupPoset G) : EdgeQuot (ReducedSubgroupPoset G) base H :=
    EdgeQuot.trans
      (EdgeQuot.trans
        (EdgeQuot.up (show base ≤ pair g₀ (g H) hg₀ from Subgroup.closure_mono (by intro t ht; simp at ht; simp [ht])))
        (EdgeQuot.down (show cyc (g H) (hg_ne H) ≤ pair g₀ (g H) hg₀ from
          Subgroup.closure_mono (by intro t ht; simp at ht; simp [ht]))))
      (EdgeQuot.up (show cyc (g H) (hg_ne H) ≤ H from (Subgroup.closure_le H.1).mpr (by
        intro t ht; simp only [Set.mem_singleton_iff] at ht; subst ht; exact hg_mem H)))
  have hstep_le : ∀ {A B : ReducedSubgroupPoset G} (hAB : A ≤ B),
      EdgeQuot.trans (γ A) (EdgeQuot.up hAB) = γ B := by
    intro A B hAB
    let K := triple g₀ (g A) (g B) hg₀
    let L := pair (g A) (g B) (hg_ne A)
    have h_base_pA : base ≤ pair g₀ (g A) hg₀ := Subgroup.closure_mono (by intro t ht; simp at ht; simp [ht])
    have h_pA_K : pair g₀ (g A) hg₀ ≤ K := Subgroup.closure_mono (by intro t ht; simp at ht; rcases ht with rfl | rfl <;> simp)
    have h_cA_pA : cyc (g A) (hg_ne A) ≤ pair g₀ (g A) hg₀ := Subgroup.closure_mono (by intro t ht; simp at ht; simp [ht])
    have h_base_pB : base ≤ pair g₀ (g B) hg₀ := Subgroup.closure_mono (by intro t ht; simp at ht; simp [ht])
    have h_pB_K : pair g₀ (g B) hg₀ ≤ K := Subgroup.closure_mono (by intro t ht; simp at ht; rcases ht with rfl | rfl <;> simp)
    have h_cB_pB : cyc (g B) (hg_ne B) ≤ pair g₀ (g B) hg₀ := Subgroup.closure_mono (by intro t ht; simp at ht; simp [ht])
    have h_cA_L : cyc (g A) (hg_ne A) ≤ L := Subgroup.closure_mono (by intro t ht; simp at ht; simp [ht])
    have h_cB_L : cyc (g B) (hg_ne B) ≤ L := Subgroup.closure_mono (by intro t ht; simp at ht; simp [ht])
    have h_L_K : L ≤ K := Subgroup.closure_mono (by intro t ht; simp at ht; rcases ht with rfl | rfl <;> simp)
    have h_L_B : L ≤ B := (Subgroup.closure_le B.1).mpr (by
      intro t ht
      rcases ht with rfl | rfl
      · exact hAB (hg_mem A)
      · exact hg_mem B)
    have h_cA_A : cyc (g A) (hg_ne A) ≤ A := (Subgroup.closure_le A.1).mpr (by
      intro t ht; simp only [Set.mem_singleton_iff] at ht; subst ht; exact hg_mem A)
    have h_cB_B : cyc (g B) (hg_ne B) ≤ B := (Subgroup.closure_le B.1).mpr (by
      intro t ht; simp only [Set.mem_singleton_iff] at ht; subst ht; exact hg_mem B)
    -- Helper: `(base ≤ P ≥ C) = (base ≤ K ≥ C)` when `P ≤ K`
    have hliftA : EdgeQuot.trans (EdgeQuot.up h_base_pA) (EdgeQuot.down h_cA_pA) =
        EdgeQuot.trans (EdgeQuot.up (h_base_pA.trans h_pA_K)) (EdgeQuot.down (h_cA_pA.trans h_pA_K)) := by
      rw [← EdgeQuot.up_up h_base_pA h_pA_K, EdgeQuot.trans_assoc, EdgeQuot.up_down_ge h_cA_pA h_pA_K]
    have hliftB : EdgeQuot.trans (EdgeQuot.up h_base_pB) (EdgeQuot.down h_cB_pB) =
        EdgeQuot.trans (EdgeQuot.up (h_base_pB.trans h_pB_K)) (EdgeQuot.down (h_cB_pB.trans h_pB_K)) := by
      rw [← EdgeQuot.up_up h_base_pB h_pB_K, EdgeQuot.trans_assoc, EdgeQuot.up_down_ge h_cB_pB h_pB_K]
    -- Helper: `(K ≥ C ≤ B) = (K ≥ L ≤ B)` when `C ≤ L ≤ K` and `C ≤ L ≤ B`
    have hmidA : EdgeQuot.trans (EdgeQuot.down (h_cA_L.trans h_L_K)) (EdgeQuot.up (h_cA_L.trans h_L_B)) =
        EdgeQuot.trans (EdgeQuot.down h_L_K) (EdgeQuot.up h_L_B) := by
      rw [← EdgeQuot.down_down h_cA_L h_L_K, ← EdgeQuot.up_up h_cA_L h_L_B,
        EdgeQuot.trans_assoc, ← EdgeQuot.trans_assoc (EdgeQuot.down h_cA_L),
        EdgeQuot.down_up_self, EdgeQuot.refl_trans]
    have hmidB : EdgeQuot.trans (EdgeQuot.down (h_cB_L.trans h_L_K)) (EdgeQuot.up (h_cB_L.trans h_L_B)) =
        EdgeQuot.trans (EdgeQuot.down h_L_K) (EdgeQuot.up h_L_B) := by
      rw [← EdgeQuot.down_down h_cB_L h_L_K, ← EdgeQuot.up_up h_cB_L h_L_B,
        EdgeQuot.trans_assoc, ← EdgeQuot.trans_assoc (EdgeQuot.down h_cB_L),
        EdgeQuot.down_up_self, EdgeQuot.refl_trans]
    show EdgeQuot.trans (EdgeQuot.trans (EdgeQuot.trans (EdgeQuot.up h_base_pA) (EdgeQuot.down h_cA_pA))
        (EdgeQuot.up h_cA_A)) (EdgeQuot.up hAB) =
      EdgeQuot.trans (EdgeQuot.trans (EdgeQuot.up h_base_pB) (EdgeQuot.down h_cB_pB)) (EdgeQuot.up h_cB_B)
    rw [EdgeQuot.trans_assoc, EdgeQuot.up_up h_cA_A hAB, hliftA, hliftB,
      EdgeQuot.trans_assoc, EdgeQuot.trans_assoc]
    congr 1
    exact hmidA.trans hmidB.symm
  have hstep : ∀ {A B : ReducedSubgroupPoset G} (h : A ≤ B ∨ B ≤ A),
      EdgeQuot.trans (γ A) (EdgeQuot.single h) = γ B := by
    intro A B h
    rcases h with hAB | hBA
    · exact hstep_le hAB
    · calc EdgeQuot.trans (γ A) (EdgeQuot.down hBA)
          = EdgeQuot.trans (EdgeQuot.trans (γ B) (EdgeQuot.up hBA)) (EdgeQuot.down hBA) := by
              rw [hstep_le hBA]
        _ = γ B := by rw [EdgeQuot.trans_assoc, EdgeQuot.up_down_self, EdgeQuot.trans_refl]
  have hpath : ∀ {A B : ReducedSubgroupPoset G} (p : EdgePath (ReducedSubgroupPoset G) A B),
      EdgeQuot.trans (γ A) (EdgeQuot.mk p) = γ B := by
    intro A B p
    induction p with
    | nil _ => exact EdgeQuot.trans_refl _
    | step h p ih => rw [EdgeQuot.mk_step, ← EdgeQuot.trans_assoc, hstep h, ih]
  have hss : Subsingleton (EdgePi1 (ReducedSubgroupPoset G) H₀) := by
    refine ⟨fun x y => ?_⟩
    have h1 : ∀ z : EdgePi1 (ReducedSubgroupPoset G) H₀, z = 1 := fun z =>
      Quot.inductionOn z fun p =>
        EdgeQuot.trans_left_cancel ((hpath p).trans (EdgeQuot.trans_refl (γ H₀)).symm)
    exact (h1 x).trans (h1 y).symm
  exact (fundamentalGroupWithUpperSetEquivEdgePi1 H₀).toEquiv.subsingleton

end NonThreeGen

/-! ## Section 6: Fixed-point obstruction (Clause 4) -/

section FixedPoint

open OMA.S_mo_138111

/-- Transport `EdgePi1` along an order isomorphism `e : P ≃o Q`. -/
def edgePathMap {P Q : Type u} [PartialOrder P] [PartialOrder Q] (e : P ≃o Q) :
    ∀ {a b : P}, EdgePath P a b → EdgePath Q (e a) (e b)
  | _, _, .nil a => .nil (e a)
  | _, _, .step h p => .step (h.imp (fun hle => e.monotone hle) (fun hge => e.monotone hge)) (edgePathMap e p)

lemma edgePathMap_append {P Q : Type u} [PartialOrder P] [PartialOrder Q] (e : P ≃o Q)
    {a b c : P} (p : EdgePath P a b) (q : EdgePath P b c) :
    edgePathMap e (p.append q) = (edgePathMap e p).append (edgePathMap e q) := by
  induction p with
  | nil _ => rfl
  | step h p ih => simp [EdgePath.append, edgePathMap, ih]

def edgeQuotMap {P Q : Type u} [PartialOrder P] [PartialOrder Q] (e : P ≃o Q) {a b : P} :
    EdgeQuot P a b → EdgeQuot Q (e a) (e b) :=
  Quot.lift (fun p => EdgeQuot.mk (edgePathMap e p)) fun p q h => by
    induction h with
    | refl _ => rfl
    | symm _ ih => exact ih.symm
    | trans _ _ ih₁ ih₂ => exact ih₁.trans ih₂
    | congr_append _ _ ih₁ ih₂ =>
      simp only [edgePathMap_append, EdgeQuot.mk_append, ih₁, ih₂]
    | refl_step a h => exact EdgeQuot.single_refl (P := Q) (e a) _
    | backtrack h h' =>
      rw [edgePathMap_append]
      exact EdgeQuot.single_backtrack (P := Q) _ _
    | tri_le hab hbc =>
      rw [edgePathMap_append]
      exact EdgeQuot.up_up (P := Q) (e.monotone hab) (e.monotone hbc)

lemma edgeQuotMap_trans {P Q : Type u} [PartialOrder P] [PartialOrder Q] (e : P ≃o Q)
    {a b c : P} (p : EdgeQuot P a b) (q : EdgeQuot P b c) :
    edgeQuotMap e (EdgeQuot.trans p q) = EdgeQuot.trans (edgeQuotMap e p) (edgeQuotMap e q) :=
  Quot.inductionOn p fun p => Quot.inductionOn q fun q => by
    change EdgeQuot.mk (edgePathMap e (p.append q)) = _
    rw [edgePathMap_append]; rfl

lemma edgeQuotMap_comp_symm {P Q : Type u} [PartialOrder P] [PartialOrder Q] (e : P ≃o Q)
    {a b : P} (x : EdgeQuot P a b) :
    (edgeQuotMap e.symm (edgeQuotMap e x)).cast (e.symm_apply_apply a) (e.symm_apply_apply b) = x := by
  refine Quot.inductionOn x fun p => ?_
  clear x
  change (edgeQuotMap e.symm (edgeQuotMap e (EdgeQuot.mk p))).cast _ _ = EdgeQuot.mk p
  induction p with
  | nil a => exact EdgeQuot.cast_refl (e.symm_apply_apply a)
  | @step a b c h p ih =>
    rw [EdgeQuot.mk_step, edgeQuotMap_trans, edgeQuotMap_trans,
      EdgeQuot.cast_trans _ _ (e.symm_apply_apply a) (e.symm_apply_apply b) (e.symm_apply_apply c), ih]
    congr 1
    have h1 : ∀ {x y x' y' : P} (hxy : x ≤ y ∨ y ≤ x) (hx : x = x') (hy : y = y'),
        (EdgeQuot.single hxy).cast hx hy = EdgeQuot.single (hx ▸ hy ▸ hxy) := by
      intro x y x' y' hxy hx hy; subst hx; subst hy; rfl
    exact h1 _ _ _

def edgePi1OrderIso {P Q : Type u} [PartialOrder P] [PartialOrder Q] (e : P ≃o Q) (x₀ : P) :
    EdgePi1 P x₀ ≃* EdgePi1 Q (e x₀) where
  toFun := edgeQuotMap e
  invFun q := (edgeQuotMap e.symm q).cast (e.symm_apply_apply x₀) (e.symm_apply_apply x₀)
  left_inv p := edgeQuotMap_comp_symm e p
  right_inv q := by
    have h := edgeQuotMap_comp_symm e.symm q
    have hcast : ∀ {x y : P} (z : EdgeQuot P x y) (hx : x = x₀) (hy : y = x₀),
        edgeQuotMap e (z.cast hx hy) = (edgeQuotMap e z).cast (congrArg e hx) (congrArg e hy) := by
      intro x y z hx hy; subst hx; subst hy; rfl
    rw [hcast]
    exact h
  map_mul' p q :=
    Quot.inductionOn p fun p => Quot.inductionOn q fun q => by
      change EdgeQuot.mk (edgePathMap e (q.append p)) =
        EdgeQuot.trans (EdgeQuot.mk (edgePathMap e q)) (EdgeQuot.mk (edgePathMap e p))
      rw [edgePathMap_append]; rfl

/-- Order isomorphism `Σ' G₁ ≃o Σ' G₂` induced by `e : G₁ ≃* G₂`. -/
def reducedSubgroupPosetOrderIso {G₁ G₂ : Type u} [Group G₁] [Group G₂] (e : G₁ ≃* G₂) :
    ReducedSubgroupPoset G₁ ≃o ReducedSubgroupPoset G₂ where
  toFun H := ⟨H.1.map e.toMonoidHom,
    fun h => H.2.1 (by
      apply le_bot_iff.mp; intro x hx
      have : e x ∈ H.1.map e.toMonoidHom := ⟨x, hx, rfl⟩
      rw [h] at this
      exact e.injective (this.trans (map_one e).symm)),
    fun h => H.2.2 (by
      apply top_le_iff.mp; intro x _
      have : e x ∈ H.1.map e.toMonoidHom := by rw [h]; trivial
      rcases this with ⟨y, hy, hyx⟩
      exact e.injective hyx ▸ hy)⟩
  invFun K := ⟨K.1.comap e.toMonoidHom,
    fun h => K.2.1 (by
      apply le_bot_iff.mp; intro y hy
      have : e.symm y ∈ K.1.comap e.toMonoidHom := by simpa using hy
      rw [h] at this
      have h1 : e (e.symm y) = e 1 := congrArg e this
      simpa using h1),
    fun h => K.2.2 (by
      apply top_le_iff.mp; intro y _
      have : e.symm y ∈ K.1.comap e.toMonoidHom := by rw [h]; trivial
      simpa using this)⟩
  left_inv H := by
    apply Subtype.ext; ext x
    simp [Subgroup.mem_map, Subgroup.mem_comap]
  right_inv K := by
    apply Subtype.ext; ext y
    simp only [Subgroup.mem_map, Subgroup.mem_comap, MulEquiv.coe_toMonoidHom]
    constructor
    · rintro ⟨x, hx, rfl⟩; exact hx
    · intro hy; exact ⟨e.symm y, by simpa using hy, e.apply_symm_apply y⟩
  map_rel_iff' := by
    intro H₁ H₂
    constructor
    · intro h x hx
      have : e x ∈ H₂.1.map e.toMonoidHom := h ⟨x, hx, rfl⟩
      rcases this with ⟨y, hy, hyx⟩
      exact e.injective hyx ▸ hy
    · rintro h _ ⟨x, hx, rfl⟩
      exact ⟨x, h hx, rfl⟩

/-- Clause 4: any fixed point of `L` is a 3-generated non-abelian simple group. -/
theorem fixedPoint_obstruction (G : Type u) [Group G] (H₀ : ReducedSubgroupPoset G)
    (hfix : Nonempty (ReducedSubgroupPi1 G H₀ ≃* G)) :
    IsSimpleGroup G ∧
    (∃ x y : G, x * y ≠ y * x) ∧
    (∃ x y z : G, Subgroup.closure ({x, y, z} : Set G) = ⊤) := by
  obtain ⟨eFix⟩ := hfix
  have hnt : Nontrivial G := by
    by_contra h
    rw [not_nontrivial_iff_subsingleton] at h
    exact H₀.2.1 (Subsingleton.elim H₀.1 ⊥)
  have hsimple : IsSimpleGroup G := by
    by_contra hns
    obtain ⟨S, ⟨eFree⟩⟩ := nonSimple_reducedSubgroupPi1_free G hns H₀
    let eGF : G ≃* FreeGroup S := eFix.symm.trans eFree
    have hSne : Nonempty S := by
      by_contra hSe
      rw [not_nonempty_iff] at hSe
      have hssF : Subsingleton (FreeGroup S) := by
        refine ⟨fun x y => ?_⟩
        have h1 : ∀ z : FreeGroup S, z = 1 := fun z => by
          have : MonoidHom.id (FreeGroup S) = (1 : _ →* _) := by
            apply FreeGroup.ext_hom; intro s; exact (IsEmpty.false s).elim
          exact DFunLike.congr_fun this z
        exact (h1 x).trans (h1 y).symm
      have hssG : Subsingleton G := eGF.toEquiv.subsingleton
      exact false_of_nontrivial_of_subsingleton G
    let eOrd := reducedSubgroupPosetOrderIso eGF
    let ePi1 : ReducedSubgroupPi1 G H₀ ≃* ReducedSubgroupPi1 (FreeGroup S) (eOrd H₀) :=
      ((fundamentalGroupWithUpperSetEquivEdgePi1 H₀).trans (edgePi1OrderIso eOrd H₀)).trans
        (fundamentalGroupWithUpperSetEquivEdgePi1 (eOrd H₀)).symm
    have hssFpi : Subsingleton (ReducedSubgroupPi1 (FreeGroup S) (eOrd H₀)) :=
      freeGroup_reducedSubgroupPi1_subsingleton S hSne (eOrd H₀)
    have hssG : Subsingleton G := (eFix.symm.trans ePi1).toEquiv.subsingleton
    exact false_of_nontrivial_of_subsingleton G
  have hnonab : ∃ x y : G, x * y ≠ y * x := by
    by_contra hab
    push Not at hab
    have hnorm : H₀.1.Normal := ⟨fun n hn g => by
      have : g * n * g⁻¹ = n := by rw [hab g n, mul_inv_cancel_right]
      rw [this]; exact hn⟩
    rcases hsimple.eq_bot_or_eq_top_of_normal H₀.1 hnorm with hbot | htop
    · exact H₀.2.1 hbot
    · exact H₀.2.2 htop
  have h3gen : ∃ x y z : G, Subgroup.closure ({x, y, z} : Set G) = ⊤ := by
    by_contra hno
    push Not at hno
    have hssPi : Subsingleton (ReducedSubgroupPi1 G H₀) :=
      nonThreeGen_reducedSubgroupPi1_subsingleton G hno H₀
    have hssG : Subsingleton G := eFix.symm.toEquiv.subsingleton
    exact false_of_nontrivial_of_subsingleton G
  exact ⟨hsimple, hnonab, h3gen⟩

end FixedPoint

/-! ## Section 7: Realization examples (Clauses 5, 6, 7) -/

section Realizations

open OMA.S_mo_138111

/-- Clause 5: `FreeGroup (Fin 0)` arises from `Multiplicative (ZMod 4)`. -/
theorem realize_free0 :
    ∃ (G : Type) (_ : Group G) (_ : Fintype G) (H₀ : ReducedSubgroupPoset G),
      Nonempty (ReducedSubgroupPi1 G H₀ ≃* FreeGroup (Fin 0)) := by
  let G := Multiplicative (ZMod 4)
  let H : Subgroup G :=
    { carrier := {x | Multiplicative.toAdd x = 0 ∨ Multiplicative.toAdd x = 2}
      one_mem' := Or.inl rfl
      mul_mem' := by
        intro x y hx hy
        change Multiplicative.toAdd (x * y) = 0 ∨ Multiplicative.toAdd (x * y) = 2
        rw [toAdd_mul]
        rcases hx with hx | hx <;> rcases hy with hy | hy <;> rw [hx, hy] <;> decide
      inv_mem' := by
        intro x hx
        change Multiplicative.toAdd x⁻¹ = 0 ∨ Multiplicative.toAdd x⁻¹ = 2
        rw [toAdd_inv]
        rcases hx with hx | hx <;> rw [hx] <;> decide }
  have hH_bot : H ≠ ⊥ := by
    intro h
    have hm : Multiplicative.ofAdd (2 : ZMod 4) ∈ H := Or.inr rfl
    rw [h] at hm
    have h20 : (2 : ZMod 4) = 0 := congrArg Multiplicative.toAdd hm
    exact absurd h20 (by decide)
  have hH_top : H ≠ ⊤ := by
    intro h
    have h1 : Multiplicative.ofAdd (1 : ZMod 4) ∈ H := by rw [h]; trivial
    rcases h1 with h1 | h1 <;> exact absurd h1 (by decide)
  let H₀ : ReducedSubgroupPoset G := ⟨H, hH_bot, hH_top⟩
  have hssPos : Subsingleton (ReducedSubgroupPoset G) := by
    refine ⟨fun A B => ?_⟩
    have hEq : ∀ X : ReducedSubgroupPoset G, X = H₀ := fun X => by
      apply Subtype.ext
      have h1not : Multiplicative.ofAdd (1 : ZMod 4) ∉ X.1 := by
        intro h1
        apply X.2.2
        rw [eq_top_iff]; intro x _
        have h2 : Multiplicative.ofAdd (2 : ZMod 4) ∈ X.1 := by
          have : Multiplicative.ofAdd (2 : ZMod 4) = Multiplicative.ofAdd (1 : ZMod 4) * Multiplicative.ofAdd (1 : ZMod 4) := rfl
          rw [this]; exact X.1.mul_mem h1 h1
        have h3 : Multiplicative.ofAdd (3 : ZMod 4) ∈ X.1 := by
          have : Multiplicative.ofAdd (3 : ZMod 4) = Multiplicative.ofAdd (2 : ZMod 4) * Multiplicative.ofAdd (1 : ZMod 4) := rfl
          rw [this]; exact X.1.mul_mem h2 h1
        rcases htx : Multiplicative.toAdd x with _
        have hx_eq : x = Multiplicative.ofAdd (Multiplicative.toAdd x) := rfl
        rw [hx_eq]
        generalize Multiplicative.toAdd x = z
        fin_cases z
        · exact X.1.one_mem
        · exact h1
        · exact h2
        · exact h3
      have h3not : Multiplicative.ofAdd (3 : ZMod 4) ∉ X.1 := by
        intro h3
        apply h1not
        have : Multiplicative.ofAdd (1 : ZMod 4) = (Multiplicative.ofAdd (3 : ZMod 4))⁻¹ := by
          apply Multiplicative.toAdd.injective; rw [toAdd_inv]; decide
        rw [this]; exact X.1.inv_mem h3
      have h2mem : Multiplicative.ofAdd (2 : ZMod 4) ∈ X.1 := by
        by_contra h2not
        apply X.2.1
        rw [eq_bot_iff]; intro x hx
        apply Multiplicative.toAdd.injective
        change Multiplicative.toAdd x = 0
        have hx' : Multiplicative.ofAdd (Multiplicative.toAdd x) ∈ X.1 := hx
        generalize Multiplicative.toAdd x = z at hx' ⊢
        fin_cases z
        · rfl
        · exact (h1not hx').elim
        · exact (h2not hx').elim
        · exact (h3not hx').elim
      ext x
      constructor
      · intro hx
        have hx' : Multiplicative.ofAdd (Multiplicative.toAdd x) ∈ X.1 := hx
        change Multiplicative.toAdd x = 0 ∨ Multiplicative.toAdd x = 2
        generalize Multiplicative.toAdd x = z at hx' ⊢
        fin_cases z
        · exact Or.inl rfl
        · exact (h1not hx').elim
        · exact Or.inr rfl
        · exact (h3not hx').elim
      · intro hx
        have hx_eq : x = Multiplicative.ofAdd (Multiplicative.toAdd x) := rfl
        rw [hx_eq]
        rcases hx with h0 | h2
        · rw [h0]; exact X.1.one_mem
        · rw [h2]; exact h2mem
    exact (hEq A).trans (hEq B).symm
  have hssEdge : Subsingleton (EdgePi1 (ReducedSubgroupPoset G) H₀) :=
    edgePi1_subsingleton_of_conical H₀ (fun _ => H₀) (fun _ _ _ => le_rfl)
      (fun x => (Subsingleton.elim H₀ x).le) (fun _ => le_rfl) H₀
  have hssPi : Subsingleton (ReducedSubgroupPi1 G H₀) :=
    (fundamentalGroupWithUpperSetEquivEdgePi1 H₀).toEquiv.subsingleton
  have hssFree : Subsingleton (FreeGroup (Fin 0)) := by
    refine ⟨fun x y => ?_⟩
    have h1 : ∀ z : FreeGroup (Fin 0), z = 1 := fun z => by
      have : MonoidHom.id (FreeGroup (Fin 0)) = (1 : _ →* _) := by
        apply FreeGroup.ext_hom; intro i; exact Fin.elim0 i
      exact DFunLike.congr_fun this z
    exact (h1 x).trans (h1 y).symm
  exact ⟨G, inferInstance, inferInstance, H₀, ⟨{
    toFun := fun _ => 1
    invFun := fun _ => 1
    left_inv := fun _ => Subsingleton.elim _ _
    right_inv := fun _ => Subsingleton.elim _ _
    map_mul' := fun _ _ => Subsingleton.elim _ _ }⟩⟩

/-- Clause 6: `FreeGroup (Fin 1)` arises from `Multiplicative (ZMod 2 × ZMod 3 × ZMod 5)`. -/
theorem realize_free1 :
    ∃ (G : Type) (_ : Group G) (_ : Fintype G) (H₀ : ReducedSubgroupPoset G),
      Nonempty (ReducedSubgroupPi1 G H₀ ≃* FreeGroup (Fin 1)) := by
  let G := Multiplicative (ZMod 2 × ZMod 3 × ZMod 5)
  let mkG : ZMod 2 × ZMod 3 × ZMod 5 → G := Multiplicative.ofAdd
  let N : Subgroup G :=
    { carrier := {x | (Multiplicative.toAdd x).1 = 0 ∧ (Multiplicative.toAdd x).2.1 = 0}
      one_mem' := ⟨rfl, rfl⟩
      mul_mem' := fun {x y} ⟨ha1, hb1⟩ ⟨ha2, hb2⟩ =>
        ⟨by change (Multiplicative.toAdd (x * y)).1 = 0; rw [toAdd_mul]; simp [ha1, ha2],
         by change (Multiplicative.toAdd (x * y)).2.1 = 0; rw [toAdd_mul]; simp [hb1, hb2]⟩
      inv_mem' := fun {x} ⟨ha, hb⟩ =>
        ⟨by change (Multiplicative.toAdd x⁻¹).1 = 0; rw [toAdd_inv]; simp [ha],
         by change (Multiplicative.toAdd x⁻¹).2.1 = 0; rw [toAdd_inv]; simp [hb]⟩ }
  let Ksub : Subgroup G :=
    { carrier := {x | (Multiplicative.toAdd x).2.2 = 0}
      one_mem' := rfl
      mul_mem' := fun {x y} h1 h2 => by
        change (Multiplicative.toAdd x).2.2 = 0 at h1
        change (Multiplicative.toAdd y).2.2 = 0 at h2
        change (Multiplicative.toAdd (x * y)).2.2 = 0; rw [toAdd_mul]; simp [h1, h2]
      inv_mem' := fun {x} h => by
        change (Multiplicative.toAdd x).2.2 = 0 at h
        change (Multiplicative.toAdd x⁻¹).2.2 = 0; rw [toAdd_inv]; simp [h] }
  let L₁sub : Subgroup G :=
    { carrier := {x | (Multiplicative.toAdd x).2.1 = 0 ∧ (Multiplicative.toAdd x).2.2 = 0}
      one_mem' := ⟨rfl, rfl⟩
      mul_mem' := fun {x y} ⟨h1, h2⟩ ⟨h3, h4⟩ =>
        ⟨by change (Multiplicative.toAdd (x * y)).2.1 = 0; rw [toAdd_mul]; simp [h1, h3],
         by change (Multiplicative.toAdd (x * y)).2.2 = 0; rw [toAdd_mul]; simp [h2, h4]⟩
      inv_mem' := fun {x} ⟨h1, h2⟩ =>
        ⟨by change (Multiplicative.toAdd x⁻¹).2.1 = 0; rw [toAdd_inv]; simp [h1],
         by change (Multiplicative.toAdd x⁻¹).2.2 = 0; rw [toAdd_inv]; simp [h2]⟩ }
  let L₂sub : Subgroup G :=
    { carrier := {x | (Multiplicative.toAdd x).1 = 0 ∧ (Multiplicative.toAdd x).2.2 = 0}
      one_mem' := ⟨rfl, rfl⟩
      mul_mem' := fun {x y} ⟨h1, h2⟩ ⟨h3, h4⟩ =>
        ⟨by change (Multiplicative.toAdd (x * y)).1 = 0; rw [toAdd_mul]; simp [h1, h3],
         by change (Multiplicative.toAdd (x * y)).2.2 = 0; rw [toAdd_mul]; simp [h2, h4]⟩
      inv_mem' := fun {x} ⟨h1, h2⟩ =>
        ⟨by change (Multiplicative.toAdd x⁻¹).1 = 0; rw [toAdd_inv]; simp [h1],
         by change (Multiplicative.toAdd x⁻¹).2.2 = 0; rw [toAdd_inv]; simp [h2]⟩ }
  have hNn : N.Normal := inferInstance
  have hNb : N ≠ ⊥ := fun h => by
    have hm : mkG (0, 0, 1) ∈ N := ⟨rfl, rfl⟩
    rw [h] at hm
    have h10 : (1 : ZMod 5) = 0 := congrArg (fun z => (Multiplicative.toAdd z).2.2) hm
    exact absurd h10 (by decide)
  have hNt : N ≠ ⊤ := fun h => by
    have hm : mkG (1, 0, 0) ∈ N := by rw [h]; trivial
    exact absurd hm.1 (by decide)
  have hKb : Ksub ≠ ⊥ := fun h => by
    have hm : mkG (1, 0, 0) ∈ Ksub := rfl
    rw [h] at hm
    have h10 : (1 : ZMod 2) = 0 := congrArg (fun z => (Multiplicative.toAdd z).1) hm
    exact absurd h10 (by decide)
  have hKt : Ksub ≠ ⊤ := fun h => by
    have hm : mkG (0, 0, 1) ∈ Ksub := by rw [h]; trivial
    exact absurd (show (1 : ZMod 5) = 0 from hm) (by decide)
  have hL₁b : L₁sub ≠ ⊥ := fun h => by
    have hm : mkG (1, 0, 0) ∈ L₁sub := ⟨rfl, rfl⟩
    rw [h] at hm
    have h10 : (1 : ZMod 2) = 0 := congrArg (fun z => (Multiplicative.toAdd z).1) hm
    exact absurd h10 (by decide)
  have hL₁t : L₁sub ≠ ⊤ := fun h => by
    have hm : mkG (0, 1, 0) ∈ L₁sub := by rw [h]; trivial
    exact absurd hm.1 (by decide)
  have hL₂b : L₂sub ≠ ⊥ := fun h => by
    have hm : mkG (0, 1, 0) ∈ L₂sub := ⟨rfl, rfl⟩
    rw [h] at hm
    have h10 : (1 : ZMod 3) = 0 := congrArg (fun z => (Multiplicative.toAdd z).2.1) hm
    exact absurd h10 (by decide)
  have hL₂t : L₂sub ≠ ⊤ := fun h => by
    have hm : mkG (1, 0, 0) ∈ L₂sub := by rw [h]; trivial
    exact absurd hm.1 (by decide)
  let N₀ : ReducedSubgroupPoset G := ⟨N, hNb, hNt⟩
  let K₀ : ReducedSubgroupPoset G := ⟨Ksub, hKb, hKt⟩
  let L₁ : ReducedSubgroupPoset G := ⟨L₁sub, hL₁b, hL₁t⟩
  let L₂ : ReducedSubgroupPoset G := ⟨L₂sub, hL₂b, hL₂t⟩
  have hK_comp : IsComp N K₀ := by
    refine ⟨?_, ?_⟩
    · rw [eq_bot_iff]; rintro x ⟨hxK, hxN1, hxN2⟩
      change (Multiplicative.toAdd x).2.2 = 0 at hxK
      apply Multiplicative.toAdd.injective
      change Multiplicative.toAdd x = (0, 0, 0)
      rcases htx : Multiplicative.toAdd x with ⟨a, b, c⟩
      rw [htx] at hxK hxN1 hxN2
      exact Prod.ext hxN1 (Prod.ext hxN2 hxK)
    · rw [eq_top_iff]; intro x _
      rcases htx : Multiplicative.toAdd x with ⟨a, b, c⟩
      have h1 : mkG (a, b, 0) ∈ Ksub := rfl
      have h2 : mkG (0, 0, c) ∈ N := ⟨rfl, rfl⟩
      have heq : x = mkG (a, b, 0) * mkG (0, 0, c) := by
        apply Multiplicative.toAdd.injective
        rw [toAdd_mul, htx]; simp [mkG]
      rw [heq]
      exact Subgroup.mul_mem _ (Subgroup.mem_sup_left h1) (Subgroup.mem_sup_right h2)
  have hcomp_uniq : ∀ H : ReducedSubgroupPoset G, IsComp N H → H = K₀ := by
    intro H hH
    have hle : H ≤ K₀ := by
      intro x hx
      have h6 : x ^ (6 : ℕ) ∈ H.1 := H.1.pow_mem hx 6
      have h6N : x ^ (6 : ℕ) ∈ N := by
        rcases htx : Multiplicative.toAdd x with ⟨a, b, c⟩
        have hpow : Multiplicative.toAdd (x ^ (6 : ℕ)) = (6 : ℕ) • (a, b, c) := by
          rw [← htx]; exact toAdd_pow x 6
        change (Multiplicative.toAdd (x ^ (6 : ℕ))).1 = 0 ∧ (Multiplicative.toAdd (x ^ (6 : ℕ))).2.1 = 0
        rw [hpow]
        constructor
        · change (6 : ℕ) • a = 0; fin_cases a <;> decide
        · change (6 : ℕ) • b = 0; fin_cases b <;> decide
      have h6_1 : x ^ (6 : ℕ) = 1 := by
        have : x ^ (6 : ℕ) ∈ H.1 ⊓ N := ⟨h6, h6N⟩
        rw [hH.1] at this; exact this
      rcases htx : Multiplicative.toAdd x with ⟨a, b, c⟩
      have hpow : Multiplicative.toAdd (x ^ (6 : ℕ)) = (6 : ℕ) • (a, b, c) := by
        rw [← htx]; exact toAdd_pow x 6
      have hc : (6 : ℕ) • c = 0 := by
        have := congrArg (fun z => (Multiplicative.toAdd z).2.2) h6_1
        rw [hpow] at this; exact this
      change (Multiplicative.toAdd x).2.2 = 0
      rw [htx]; fin_cases c
      · rfl
      · exact absurd hc (by decide)
      · exact absurd hc (by decide)
      · exact absurd hc (by decide)
      · exact absurd hc (by decide)
    exact comp_antichain hNn hH hK_comp hle
  have hL₁_lt : L₁ < K₀ := lt_of_le_of_ne (fun _ h => h.2) (fun h => by
    have : mkG (0, 1, 0) ∈ L₁.1 := by rw [h]; rfl
    exact absurd this.1 (by decide))
  have hL₂_lt : L₂ < K₀ := lt_of_le_of_ne (fun _ h => h.2) (fun h => by
    have : mkG (1, 0, 0) ∈ L₂.1 := by rw [h]; rfl
    exact absurd this.1 (by decide))
  have hlink_class : ∀ H : Link G K₀, H.1 = L₁ ∨ H.1 = L₂ := by
    intro H
    rcases H.2 with hlt | hgt
    · have hsub : H.1.1 ≤ Ksub := hlt.le
      have hex : ∃ x ∈ H.1.1, x ≠ 1 := by
        by_contra hall; push Not at hall
        exact H.1.2.1 (le_bot_iff.mp fun x hx => hall x hx)
      have hnot_both : ¬ (mkG (1, 0, 0) ∈ H.1.1 ∧ ∃ b : ZMod 3, b ≠ 0 ∧ mkG (0, b, 0) ∈ H.1.1) := by
        rintro ⟨ha, b, hb0, hb⟩
        have hb1 : mkG (0, 1, 0) ∈ H.1.1 := by
          fin_cases b
          · exact (hb0 rfl).elim
          · exact hb
          · have : mkG (0, 1, 0) = (mkG (0, 2, 0))⁻¹ := by
              apply Multiplicative.toAdd.injective; rw [toAdd_inv]; decide
            rw [this]; exact H.1.1.inv_mem hb
        apply hlt.ne
        apply Subtype.ext
        apply le_antisymm hsub
        intro x hxK
        rcases htx : Multiplicative.toAdd x with ⟨a, b', c⟩
        have hc0 : c = 0 := by
          have : (Multiplicative.toAdd x).2.2 = 0 := hxK
          rw [htx] at this; exact this
        subst hc0
        have heq : x = (mkG (1, 0, 0)) ^ a.val * (mkG (0, 1, 0)) ^ b'.val := by
          apply Multiplicative.toAdd.injective
          rw [toAdd_mul, toAdd_pow, toAdd_pow, htx]; fin_cases a <;> fin_cases b' <;> decide
        rw [heq]
        exact H.1.1.mul_mem (H.1.1.pow_mem ha _) (H.1.1.pow_mem hb1 _)
      by_cases hhas_a : ∃ x ∈ H.1.1, (Multiplicative.toAdd x).1 ≠ 0
      · obtain ⟨x, hxH, hxa⟩ := hhas_a
        have hxc : (Multiplicative.toAdd x).2.2 = 0 := hsub hxH
        have h100 : mkG (1, 0, 0) ∈ H.1.1 := by
          have h3 : x ^ (3 : ℕ) ∈ H.1.1 := H.1.1.pow_mem hxH 3
          have heq : x ^ (3 : ℕ) = mkG (1, 0, 0) := by
            apply Multiplicative.toAdd.injective
            rw [toAdd_pow]
            rcases htx : Multiplicative.toAdd x with ⟨a, b, c⟩
            rw [htx] at hxa hxc; subst hxc
            fin_cases a
            · exact (hxa rfl).elim
            · fin_cases b <;> decide
          exact heq ▸ h3
        left
        apply Subtype.ext; ext y
        constructor
        · intro hy
          have hyc : (Multiplicative.toAdd y).2.2 = 0 := hsub hy
          refine ⟨?_, hyc⟩
          by_contra hyb
          have h2 : y ^ (2 : ℕ) ∈ H.1.1 := H.1.1.pow_mem hy 2
          rcases hty : Multiplicative.toAdd y with ⟨a, b, c⟩
          rw [hty] at hyb hyc; subst hyc
          have heq : y ^ (2 : ℕ) = mkG (0, 2 * b, 0) := by
            apply Multiplicative.toAdd.injective
            rw [toAdd_pow, hty]; fin_cases a <;> fin_cases b <;> decide
          rw [heq] at h2
          have h2b : (2 : ZMod 3) * b ≠ 0 := by
            fin_cases b
            · exact (hyb rfl).elim
            · decide
            · decide
          exact hnot_both ⟨h100, 2 * b, h2b, h2⟩
        · intro ⟨hyb, hyc⟩
          rcases hty : Multiplicative.toAdd y with ⟨a, b, c⟩
          rw [hty] at hyb hyc; subst hyb; subst hyc
          fin_cases a
          · have : y = 1 := Multiplicative.toAdd.injective hty
            rw [this]; exact H.1.1.one_mem
          · have : y = mkG (1, 0, 0) := Multiplicative.toAdd.injective hty
            rw [this]; exact h100
      · push Not at hhas_a
        obtain ⟨x, hxH, hx1⟩ := hex
        have hxa : (Multiplicative.toAdd x).1 = 0 := hhas_a x hxH
        have hxc : (Multiplicative.toAdd x).2.2 = 0 := hsub hxH
        have hxb : (Multiplicative.toAdd x).2.1 ≠ 0 := by
          intro hb; apply hx1
          apply Multiplicative.toAdd.injective
          rcases htx : Multiplicative.toAdd x with ⟨a, b, c⟩
          rw [htx] at hxa hb hxc; subst hxa; subst hb; subst hxc; rfl
        have h010 : mkG (0, 1, 0) ∈ H.1.1 := by
          rcases htx : Multiplicative.toAdd x with ⟨a, b, c⟩
          rw [htx] at hxa hxb hxc; subst hxa; subst hxc
          fin_cases b
          · exact (hxb rfl).elim
          · have : x = mkG (0, 1, 0) := Multiplicative.toAdd.injective htx
            exact this ▸ hxH
          · have : mkG (0, 1, 0) = x⁻¹ := by
              apply Multiplicative.toAdd.injective
              rw [toAdd_inv, htx]; decide
            rw [this]; exact H.1.1.inv_mem hxH
        right
        apply Subtype.ext; ext y
        constructor
        · intro hy; exact ⟨hhas_a y hy, hsub hy⟩
        · intro ⟨hya, hyc⟩
          rcases hty : Multiplicative.toAdd y with ⟨a, b, c⟩
          rw [hty] at hya hyc; subst hya; subst hyc
          have heq : y = (mkG (0, 1, 0)) ^ b.val := by
            apply Multiplicative.toAdd.injective
            rw [toAdd_pow, hty]; fin_cases b <;> decide
          rw [heq]; exact H.1.1.pow_mem h010 _
    · exfalso
      have hex : ∃ x ∈ H.1.1, x ∉ Ksub := by
        by_contra hall; push Not at hall
        exact hgt.ne (Subtype.ext (le_antisymm hgt.le hall))
      obtain ⟨x, hxH, hxK⟩ := hex
      rcases htx : Multiplicative.toAdd x with ⟨a, b, c⟩
      have hc0 : c ≠ 0 := by
        intro h; apply hxK
        change (Multiplicative.toAdd x).2.2 = 0
        rw [htx, h]
      have h00c : mkG (0, 0, c) ∈ H.1.1 := by
        have hab : mkG (a, b, 0) ∈ H.1.1 := hgt.le (show mkG (a, b, 0) ∈ Ksub from rfl)
        have heq : mkG (0, 0, c) = (mkG (a, b, 0))⁻¹ * x := by
          apply Multiplicative.toAdd.injective
          rw [toAdd_mul, toAdd_inv, htx]
          change ((0 : ZMod 2), (0 : ZMod 3), c) = (-a + a, -b + b, -(0 : ZMod 5) + c)
          refine Prod.ext (by ring) (Prod.ext (by ring) (by ring))
        rw [heq]; exact H.1.1.mul_mem (H.1.1.inv_mem hab) hxH
      have hNle : N ≤ H.1.1 := by
        intro y hy
        change (Multiplicative.toAdd y).1 = 0 ∧ (Multiplicative.toAdd y).2.1 = 0 at hy
        rcases hty : Multiplicative.toAdd y with ⟨a', b', c'⟩
        rw [hty] at hy; rcases hy with ⟨rfl, rfl⟩
        have h001 : mkG (0, 0, 1) ∈ H.1.1 := by
          have : ∃ k : ℕ, (mkG (0, 0, c)) ^ k = mkG (0, 0, 1) := by
            fin_cases c
            · exact (hc0 rfl).elim
            · exact ⟨1, by apply Multiplicative.toAdd.injective; rw [toAdd_pow]; decide⟩
            · exact ⟨3, by apply Multiplicative.toAdd.injective; rw [toAdd_pow]; decide⟩
            · exact ⟨2, by apply Multiplicative.toAdd.injective; rw [toAdd_pow]; decide⟩
            · exact ⟨4, by apply Multiplicative.toAdd.injective; rw [toAdd_pow]; decide⟩
          obtain ⟨k, hk⟩ := this
          rw [← hk]; exact H.1.1.pow_mem h00c k
        have heq : y = (mkG (0, 0, 1)) ^ c'.val := by
          apply Multiplicative.toAdd.injective
          rw [toAdd_pow, hty]; fin_cases c' <;> decide
        rw [heq]; exact H.1.1.pow_mem h001 _
      exact H.1.2.2 (top_le_iff.mp (le_trans (le_of_eq hK_comp.2.symm) (sup_le hgt.le hNle)))
  have hL₁_ne_L₂ : L₁ ≠ L₂ := fun h => by
    have : mkG (1, 0, 0) ∈ L₂.1 := h ▸ (show mkG (1, 0, 0) ∈ L₁.1 from ⟨rfl, rfl⟩)
    exact absurd this.1 (by decide)
  have hL₁₂_incomp : ¬ (L₁ ≤ L₂ ∨ L₂ ≤ L₁) := by
    rintro (h | h)
    · have : mkG (1, 0, 0) ∈ L₂.1 := h ⟨rfl, rfl⟩
      exact absurd this.1 (by decide)
    · have : mkG (0, 1, 0) ∈ L₁.1 := h ⟨rfl, rfl⟩
      exact absurd this.1 (by decide)
  let K : CompNonempty N := ⟨K₀, hK_comp, ⟨⟨L₁, Or.inl hL₁_lt⟩⟩⟩
  have hCompUnique : ∀ K' : CompNonempty N, K' = K := fun K' =>
    Subtype.ext (hcomp_uniq K'.1 K'.2.1)
  let toBool : Link G K₀ → Bool := fun x => open Classical in if x.1 = L₁ then true else false
  have htoBool : ∀ x y : Link G K₀, (x.1 ≤ y.1 ∨ y.1 ≤ x.1) → toBool x = toBool y := by
    classical
    intro x y hxy
    rcases hlink_class x with hx | hx <;> rcases hlink_class y with hy | hy
    · simp [toBool, hx, hy]
    · exfalso; exact hL₁₂_incomp (hx ▸ hy ▸ hxy)
    · exfalso; exact hL₁₂_incomp (hx ▸ hy ▸ hxy.symm)
    · simp [toBool, hx, hy]
  let lcToBool : LinkComp G K₀ → Bool := Quot.lift toBool htoBool
  let boolToLC : Bool → LinkComp G K₀ := fun b =>
    if b then Quot.mk _ ⟨L₁, Or.inl hL₁_lt⟩ else Quot.mk _ ⟨L₂, Or.inl hL₂_lt⟩
  have hlcEquiv : LinkComp G K₀ ≃ Bool :=
    { toFun := lcToBool
      invFun := boolToLC
      left_inv := fun c => Quot.inductionOn c fun x => by
        classical
        rcases hlink_class x with hx | hx
        · have hxeq : x = ⟨L₁, Or.inl hL₁_lt⟩ := Subtype.ext hx
          subst hxeq; simp [lcToBool, toBool, boolToLC]; rfl
        · have hxeq : x = ⟨L₂, Or.inl hL₂_lt⟩ := Subtype.ext hx
          subst hxeq; simp [lcToBool, toBool, boolToLC, hL₁_ne_L₂.symm]; rfl
      right_inv := fun b => by
        classical
        cases b <;> simp [boolToLC, lcToBool, toBool, hL₁_ne_L₂.symm] }
  have hneEquiv : { c : LinkComp G K.1 // c ≠ baseComp N K } ≃ Fin 1 := by
    classical
    haveI : Fintype (LinkComp G K.1) := Fintype.ofEquiv Bool hlcEquiv.symm
    have hcard : Fintype.card { c : LinkComp G K.1 // c ≠ baseComp N K } = 1 := by
      have hc : Fintype.card (LinkComp G K.1) = 2 := by
        rw [Fintype.card_congr hlcEquiv]; rfl
      rw [Fintype.card_subtype_compl, show Fintype.card { c : LinkComp G K.1 // c = baseComp N K } = 1 from
        Fintype.card_unique]
      omega
    exact Fintype.equivFinOfCardEq hcard
  have hgenEquiv : NonSimpleGen N ≃ Fin 1 :=
    { toFun := fun ⟨K', ⟨c, hc⟩⟩ => hneEquiv ⟨(hCompUnique K') ▸ c, by
        intro h; apply hc
        have hu := hCompUnique K'
        subst hu; exact h⟩
      invFun := fun i => ⟨K, hneEquiv.symm i⟩
      left_inv := fun ⟨K', c⟩ => by
        have hu := hCompUnique K'
        subst hu
        simp
      right_inv := fun i => by simp }
  exact ⟨G, inferInstance, inferInstance, N₀,
    ⟨((fundamentalGroupWithUpperSetEquivEdgePi1 N₀).trans
      (nonSimple_edgePi1_equiv N hNn hNb hNt)).trans (FreeGroup.freeGroupCongr hgenEquiv)⟩⟩

/-- Clause 7: for every prime `p`, `FreeGroup (Fin p)` arises from
`Multiplicative (ZMod p × ZMod p × ZMod q)` with `q = if p = 2 then 3 else 2`. -/
theorem realize_free_prime (p : ℕ) (hp : Nat.Prime p) :
    ∃ (G : Type) (_ : Group G) (_ : Fintype G) (H₀ : ReducedSubgroupPoset G),
      Nonempty (ReducedSubgroupPi1 G H₀ ≃* FreeGroup (Fin p)) := by
  have : Fact (Nat.Prime p) := ⟨hp⟩
  let q : ℕ := if p = 2 then 3 else 2
  have hq : Nat.Prime q := by
    dsimp only [q]; split_ifs
    · decide
    · decide
  have hpq : p ≠ q := by
    dsimp only [q]; split_ifs with h
    · omega
    · exact h
  have : Fact (Nat.Prime q) := ⟨hq⟩
  let G := Multiplicative (ZMod p × ZMod p × ZMod q)
  let mkG : ZMod p × ZMod p × ZMod q → G := Multiplicative.ofAdd
  let N : Subgroup G :=
    { carrier := {x | (Multiplicative.toAdd x).1 = 0 ∧ (Multiplicative.toAdd x).2.1 = 0}
      one_mem' := ⟨rfl, rfl⟩
      mul_mem' := fun {x y} ⟨ha1, hb1⟩ ⟨ha2, hb2⟩ =>
        ⟨by change (Multiplicative.toAdd (x * y)).1 = 0; rw [toAdd_mul]; simp [ha1, ha2],
         by change (Multiplicative.toAdd (x * y)).2.1 = 0; rw [toAdd_mul]; simp [hb1, hb2]⟩
      inv_mem' := fun {x} ⟨ha, hb⟩ =>
        ⟨by change (Multiplicative.toAdd x⁻¹).1 = 0; rw [toAdd_inv]; simp [ha],
         by change (Multiplicative.toAdd x⁻¹).2.1 = 0; rw [toAdd_inv]; simp [hb]⟩ }
  let Ksub : Subgroup G :=
    { carrier := {x | (Multiplicative.toAdd x).2.2 = 0}
      one_mem' := rfl
      mul_mem' := fun {x y} h1 h2 => by
        change (Multiplicative.toAdd x).2.2 = 0 at h1
        change (Multiplicative.toAdd y).2.2 = 0 at h2
        change (Multiplicative.toAdd (x * y)).2.2 = 0; rw [toAdd_mul]; simp [h1, h2]
      inv_mem' := fun {x} h => by
        change (Multiplicative.toAdd x).2.2 = 0 at h
        change (Multiplicative.toAdd x⁻¹).2.2 = 0; rw [toAdd_inv]; simp [h] }
  let lineInfSub : Subgroup G :=
    { carrier := {x | (Multiplicative.toAdd x).1 = 0 ∧ (Multiplicative.toAdd x).2.2 = 0}
      one_mem' := ⟨rfl, rfl⟩
      mul_mem' := fun {x y} ⟨h1, h2⟩ ⟨h3, h4⟩ =>
        ⟨by change (Multiplicative.toAdd (x * y)).1 = 0; rw [toAdd_mul]; simp [h1, h3],
         by change (Multiplicative.toAdd (x * y)).2.2 = 0; rw [toAdd_mul]; simp [h2, h4]⟩
      inv_mem' := fun {x} ⟨h1, h2⟩ =>
        ⟨by change (Multiplicative.toAdd x⁻¹).1 = 0; rw [toAdd_inv]; simp [h1],
         by change (Multiplicative.toAdd x⁻¹).2.2 = 0; rw [toAdd_inv]; simp [h2]⟩ }
  let lineSlopeSub (m : ZMod p) : Subgroup G :=
    { carrier := {x | (Multiplicative.toAdd x).2.1 = m * (Multiplicative.toAdd x).1 ∧
        (Multiplicative.toAdd x).2.2 = 0}
      one_mem' := ⟨by simp, rfl⟩
      mul_mem' := fun {x y} ⟨h1, h2⟩ ⟨h3, h4⟩ =>
        ⟨by change (Multiplicative.toAdd (x * y)).2.1 = m * (Multiplicative.toAdd (x * y)).1
            rw [toAdd_mul]; simp [h1, h3, mul_add],
         by change (Multiplicative.toAdd (x * y)).2.2 = 0; rw [toAdd_mul]; simp [h2, h4]⟩
      inv_mem' := fun {x} ⟨h1, h2⟩ =>
        ⟨by change (Multiplicative.toAdd x⁻¹).2.1 = m * (Multiplicative.toAdd x⁻¹).1
            rw [toAdd_inv]; simp [h1],
         by change (Multiplicative.toAdd x⁻¹).2.2 = 0; rw [toAdd_inv]; simp [h2]⟩ }
  have hNn : N.Normal := inferInstance
  have hNb : N ≠ ⊥ := fun h => by
    have hm : mkG (0, 0, 1) ∈ N := ⟨rfl, rfl⟩
    rw [h] at hm
    have h10 : (1 : ZMod q) = 0 := congrArg (fun z => (Multiplicative.toAdd z).2.2) hm
    exact one_ne_zero h10
  have hNt : N ≠ ⊤ := fun h => by
    have hm : mkG (1, 0, 0) ∈ N := by rw [h]; trivial
    exact one_ne_zero hm.1
  have hKb : Ksub ≠ ⊥ := fun h => by
    have hm : mkG (1, 0, 0) ∈ Ksub := rfl
    rw [h] at hm
    have h10 : (1 : ZMod p) = 0 := congrArg (fun z => (Multiplicative.toAdd z).1) hm
    exact one_ne_zero h10
  have hKt : Ksub ≠ ⊤ := fun h => by
    have hm : mkG (0, 0, 1) ∈ Ksub := by rw [h]; trivial
    exact one_ne_zero hm
  have hInf_b : lineInfSub ≠ ⊥ := fun h => by
    have hm : mkG (0, 1, 0) ∈ lineInfSub := ⟨rfl, rfl⟩
    rw [h] at hm
    exact one_ne_zero (congrArg (fun z => (Multiplicative.toAdd z).2.1) hm)
  have hInf_t : lineInfSub ≠ ⊤ := fun h => by
    have hm : mkG (1, 0, 0) ∈ lineInfSub := by rw [h]; trivial
    exact one_ne_zero hm.1
  have hSlope_b : ∀ m : ZMod p, lineSlopeSub m ≠ ⊥ := fun m h => by
    have hm : mkG (1, m, 0) ∈ lineSlopeSub m := ⟨by simp [mkG], rfl⟩
    rw [h] at hm
    exact one_ne_zero (congrArg (fun z => (Multiplicative.toAdd z).1) hm)
  have hSlope_t : ∀ m : ZMod p, lineSlopeSub m ≠ ⊤ := fun m h => by
    have hm : mkG (0, 1, 0) ∈ lineSlopeSub m := by rw [h]; trivial
    have : (1 : ZMod p) = 0 := by simpa [mkG] using hm.1
    exact one_ne_zero this
  let N₀ : ReducedSubgroupPoset G := ⟨N, hNb, hNt⟩
  let K₀ : ReducedSubgroupPoset G := ⟨Ksub, hKb, hKt⟩
  let lineInf : ReducedSubgroupPoset G := ⟨lineInfSub, hInf_b, hInf_t⟩
  let lineSlope (m : ZMod p) : ReducedSubgroupPoset G := ⟨lineSlopeSub m, hSlope_b m, hSlope_t m⟩
  have hK_comp : IsComp N K₀ := by
    refine ⟨?_, ?_⟩
    · rw [eq_bot_iff]; rintro x ⟨hxK, hxN1, hxN2⟩
      change (Multiplicative.toAdd x).2.2 = 0 at hxK
      apply Multiplicative.toAdd.injective
      change Multiplicative.toAdd x = (0, 0, 0)
      rcases htx : Multiplicative.toAdd x with ⟨a, b, c⟩
      rw [htx] at hxK hxN1 hxN2
      exact Prod.ext hxN1 (Prod.ext hxN2 hxK)
    · rw [eq_top_iff]; intro x _
      rcases htx : Multiplicative.toAdd x with ⟨a, b, c⟩
      have h1 : mkG (a, b, 0) ∈ Ksub := rfl
      have h2 : mkG (0, 0, c) ∈ N := ⟨rfl, rfl⟩
      have heq : x = mkG (a, b, 0) * mkG (0, 0, c) := by
        apply Multiplicative.toAdd.injective
        rw [toAdd_mul, htx]; simp [mkG]
      rw [heq]
      exact Subgroup.mul_mem _ (Subgroup.mem_sup_left h1) (Subgroup.mem_sup_right h2)
  have hp_ne_zero_q : (p : ZMod q) ≠ 0 := by
    intro h
    have hdvd : q ∣ p := (ZMod.natCast_eq_zero_iff p q).mp h
    rcases hp.eq_one_or_self_of_dvd q hdvd with hq1 | hqp
    · exact hq.ne_one hq1
    · exact hpq hqp.symm
  have hcomp_uniq : ∀ H : ReducedSubgroupPoset G, IsComp N H → H = K₀ := by
    intro H hH
    have hle : H ≤ K₀ := by
      intro x hx
      have hp_mem : x ^ p ∈ H.1 := H.1.pow_mem hx p
      have hp_N : x ^ p ∈ N := by
        rcases htx : Multiplicative.toAdd x with ⟨a, b, c⟩
        have hpow : Multiplicative.toAdd (x ^ p) = p • (a, b, c) := by
          rw [← htx]; exact toAdd_pow x p
        change (Multiplicative.toAdd (x ^ p)).1 = 0 ∧ (Multiplicative.toAdd (x ^ p)).2.1 = 0
        rw [hpow]
        exact ⟨by simp [nsmul_eq_mul], by simp [nsmul_eq_mul]⟩
      have hp_1 : x ^ p = 1 := by
        have : x ^ p ∈ H.1 ⊓ N := ⟨hp_mem, hp_N⟩
        rw [hH.1] at this; exact this
      rcases htx : Multiplicative.toAdd x with ⟨a, b, c⟩
      have hpow : Multiplicative.toAdd (x ^ p) = p • (a, b, c) := by
        rw [← htx]; exact toAdd_pow x p
      have hpc : (p : ZMod q) * c = 0 := by
        have := congrArg (fun z => (Multiplicative.toAdd z).2.2) hp_1
        rw [hpow] at this
        simpa [nsmul_eq_mul] using this
      change (Multiplicative.toAdd x).2.2 = 0
      rw [htx]
      exact (mul_eq_zero.mp hpc).resolve_left hp_ne_zero_q
    exact comp_antichain hNn hH hK_comp hle
  have hscale_p : ∀ (H : Subgroup G) (a b r : ZMod p),
      mkG (a, b, 0) ∈ H → mkG (r * a, r * b, 0) ∈ H := by
    intro H a b r hmem
    have heq : mkG (r * a, r * b, 0) = (mkG (a, b, 0)) ^ r.val := by
      apply Multiplicative.toAdd.injective
      rw [toAdd_pow]
      change (r * a, r * b, (0 : ZMod q)) = (r.val • a, r.val • b, r.val • (0 : ZMod q))
      simp [nsmul_eq_mul]
    rw [heq]; exact H.pow_mem hmem r.val
  have hInf_lt : lineInf < K₀ := lt_of_le_of_ne (fun _ h => h.2) (fun h => by
    have : mkG (1, 0, 0) ∈ lineInf.1 := by rw [h]; rfl
    exact one_ne_zero this.1)
  have hSlope_lt : ∀ m : ZMod p, lineSlope m < K₀ := fun m =>
    lt_of_le_of_ne (fun _ h => h.2) (fun h => by
      have : mkG (0, 1, 0) ∈ (lineSlope m).1 := by rw [h]; rfl
      have : (1 : ZMod p) = 0 := by simpa [mkG] using this.1
      exact one_ne_zero this)
  have hlink_class : ∀ H : Link G K₀, H.1 = lineInf ∨ ∃ m : ZMod p, H.1 = lineSlope m := by
    intro H
    rcases H.2 with hlt | hgt
    · have hsub : H.1.1 ≤ Ksub := hlt.le
      have hex : ∃ x ∈ H.1.1, x ≠ 1 := by
        by_contra hall; push Not at hall
        exact H.1.2.1 (le_bot_iff.mp fun x hx => hall x hx)
      by_cases hhas_a : ∃ x ∈ H.1.1, (Multiplicative.toAdd x).1 ≠ 0
      · obtain ⟨x, hxH, hxa⟩ := hhas_a
        have hxc : (Multiplicative.toAdd x).2.2 = 0 := hsub hxH
        rcases htx : Multiplicative.toAdd x with ⟨a, b, c⟩
        rw [htx] at hxa hxc; subst hxc
        have hx_eq : x = mkG (a, b, 0) := Multiplicative.toAdd.injective htx
        let m : ZMod p := a⁻¹ * b
        have h1m : mkG (1, m, 0) ∈ H.1.1 := by
          have := hscale_p H.1.1 a b a⁻¹ (hx_eq ▸ hxH)
          simpa [m, inv_mul_cancel₀ hxa] using this
        right; refine ⟨m, ?_⟩
        apply Subtype.ext; ext y
        constructor
        · intro hy
          have hyc : (Multiplicative.toAdd y).2.2 = 0 := hsub hy
          refine ⟨?_, hyc⟩
          rcases hty : Multiplicative.toAdd y with ⟨a', b', c'⟩
          rw [hty] at hyc; subst hyc
          change b' = m * a'
          by_contra hne
          have hdiff : mkG (0, b' - m * a', 0) ∈ H.1.1 := by
            have hma : mkG (a', m * a', 0) ∈ H.1.1 := by
              have := hscale_p H.1.1 1 m a' h1m
              simpa [mul_comm] using this
            have heq : mkG (0, b' - m * a', 0) = y * (mkG (a', m * a', 0))⁻¹ := by
              apply Multiplicative.toAdd.injective
              rw [toAdd_mul, toAdd_inv, hty]
              change ((0 : ZMod p), b' - m * a', (0 : ZMod q)) =
                (a' + -a', b' + -(m * a'), (0 : ZMod q) + -(0 : ZMod q))
              refine Prod.ext (by ring) (Prod.ext (by ring) (by simp))
            rw [heq]; exact H.1.1.mul_mem hy (H.1.1.inv_mem hma)
          have h01 : mkG (0, 1, 0) ∈ H.1.1 := by
            have := hscale_p H.1.1 0 (b' - m * a') (b' - m * a')⁻¹ hdiff
            simpa [inv_mul_cancel₀ (sub_ne_zero.mpr hne)] using this
          have h10 : mkG (1, 0, 0) ∈ H.1.1 := by
            have h0m : mkG (0, m, 0) ∈ H.1.1 := by
              have := hscale_p H.1.1 0 1 m h01; simpa using this
            have heq : mkG (1, 0, 0) = mkG (1, m, 0) * (mkG (0, m, 0))⁻¹ := by
              apply Multiplicative.toAdd.injective
              rw [toAdd_mul, toAdd_inv]
              change ((1 : ZMod p), (0 : ZMod p), (0 : ZMod q)) =
                ((1 : ZMod p) + -(0 : ZMod p), m + -m, (0 : ZMod q) + -(0 : ZMod q))
              refine Prod.ext (by ring) (Prod.ext (by ring) (by simp))
            rw [heq]; exact H.1.1.mul_mem h1m (H.1.1.inv_mem h0m)
          apply hlt.ne; apply Subtype.ext; apply le_antisymm hsub
          intro z hzK
          rcases htz : Multiplicative.toAdd z with ⟨za, zb, zc⟩
          have hzc : zc = 0 := by
            have : (Multiplicative.toAdd z).2.2 = 0 := hzK
            rw [htz] at this; exact this
          subst hzc
          have hz_eq : z = mkG (za, 0, 0) * mkG (0, zb, 0) := by
            apply Multiplicative.toAdd.injective
            rw [toAdd_mul, htz]
            simp only [mkG, toAdd_ofAdd, Prod.mk_add_mk, add_zero, zero_add]
          rw [hz_eq]
          exact H.1.1.mul_mem
            (by simpa using hscale_p H.1.1 1 0 za h10)
            (by simpa using hscale_p H.1.1 0 1 zb h01)
        · intro ⟨hyb, hyc⟩
          rcases hty : Multiplicative.toAdd y with ⟨a', b', c'⟩
          rw [hty] at hyb hyc; subst hyc
          dsimp only at hyb
          have hy_eq : y = mkG (a' * 1, a' * m, 0) := by
            apply Multiplicative.toAdd.injective
            rw [hty]
            change (a', b', (0 : ZMod q)) = (a' * 1, a' * m, (0 : ZMod q))
            refine Prod.ext (by ring) (Prod.ext (by rw [hyb, mul_comm]) rfl)
          rw [hy_eq]; exact hscale_p H.1.1 1 m a' h1m
      · push Not at hhas_a
        obtain ⟨x, hxH, hx1⟩ := hex
        have hxa : (Multiplicative.toAdd x).1 = 0 := hhas_a x hxH
        have hxc : (Multiplicative.toAdd x).2.2 = 0 := hsub hxH
        rcases htx : Multiplicative.toAdd x with ⟨a, b, c⟩
        rw [htx] at hxa hxc; subst hxa; subst hxc
        have hxb : b ≠ 0 := by
          intro hb; apply hx1
          apply Multiplicative.toAdd.injective; rw [htx, hb]; rfl
        have h01 : mkG (0, 1, 0) ∈ H.1.1 := by
          have hx_eq : x = mkG (0, b, 0) := Multiplicative.toAdd.injective htx
          have := hscale_p H.1.1 0 b b⁻¹ (hx_eq ▸ hxH)
          simpa [inv_mul_cancel₀ hxb] using this
        left
        apply Subtype.ext; ext y
        constructor
        · intro hy; exact ⟨hhas_a y hy, hsub hy⟩
        · intro ⟨hya, hyc⟩
          rcases hty : Multiplicative.toAdd y with ⟨a', b', c'⟩
          rw [hty] at hya hyc; subst hya; subst hyc
          have hy_eq : y = mkG (b' * 0, b' * 1, 0) := by
            apply Multiplicative.toAdd.injective; rw [hty]
            simp only [mkG, toAdd_ofAdd, mul_zero, mul_one]
          rw [hy_eq]; exact hscale_p H.1.1 0 1 b' h01
    · exfalso
      have hex : ∃ x ∈ H.1.1, x ∉ Ksub := by
        by_contra hall; push Not at hall
        exact hgt.ne (Subtype.ext (le_antisymm hgt.le hall))
      obtain ⟨x, hxH, hxK⟩ := hex
      rcases htx : Multiplicative.toAdd x with ⟨a, b, c⟩
      have hc0 : c ≠ 0 := by
        intro h; apply hxK
        change (Multiplicative.toAdd x).2.2 = 0; rw [htx, h]
      have h00c : mkG (0, 0, c) ∈ H.1.1 := by
        have hab : mkG (a, b, 0) ∈ H.1.1 := hgt.le rfl
        have heq : mkG (0, 0, c) = (mkG (a, b, 0))⁻¹ * x := by
          apply Multiplicative.toAdd.injective
          rw [toAdd_mul, toAdd_inv, htx]
          change ((0 : ZMod p), (0 : ZMod p), c) = (-a + a, -b + b, -(0 : ZMod q) + c)
          refine Prod.ext (by ring) (Prod.ext (by ring) (by ring))
        rw [heq]; exact H.1.1.mul_mem (H.1.1.inv_mem hab) hxH
      have h001 : mkG (0, 0, 1) ∈ H.1.1 := by
        have heq : mkG (0, 0, 1) = (mkG (0, 0, c)) ^ (c⁻¹ : ZMod q).val := by
          apply Multiplicative.toAdd.injective
          rw [toAdd_pow]
          change ((0 : ZMod p), (0 : ZMod p), (1 : ZMod q)) =
            ((c⁻¹ : ZMod q).val • (0 : ZMod p), (c⁻¹ : ZMod q).val • (0 : ZMod p), (c⁻¹ : ZMod q).val • c)
          simp [nsmul_eq_mul, inv_mul_cancel₀ hc0]
        rw [heq]; exact H.1.1.pow_mem h00c _
      have hNle : N ≤ H.1.1 := by
        intro y hy
        change (Multiplicative.toAdd y).1 = 0 ∧ (Multiplicative.toAdd y).2.1 = 0 at hy
        rcases hty : Multiplicative.toAdd y with ⟨a', b', c'⟩
        rw [hty] at hy; rcases hy with ⟨rfl, rfl⟩
        have heq : y = (mkG (0, 0, 1)) ^ c'.val := by
          apply Multiplicative.toAdd.injective
          rw [toAdd_pow, hty]
          change ((0 : ZMod p), (0 : ZMod p), c') =
            (c'.val • (0 : ZMod p), c'.val • (0 : ZMod p), c'.val • (1 : ZMod q))
          simp [nsmul_eq_mul]
        rw [heq]; exact H.1.1.pow_mem h001 _
      exact H.1.2.2 (top_le_iff.mp (le_trans (le_of_eq hK_comp.2.symm) (sup_le hgt.le hNle)))
  have hline_incomp : ∀ (x y : Option (ZMod p)),
      let f : Option (ZMod p) → ReducedSubgroupPoset G := Option.elim' lineInf lineSlope
      (f x ≤ f y ∨ f y ≤ f x) → x = y := by
    intro x y f hxy
    have hle_eq : ∀ u v : Option (ZMod p), f u ≤ f v → u = v := by
      intro u v huv
      cases u with
      | none =>
        cases v with
        | none => rfl
        | some m =>
          have : mkG (0, 1, 0) ∈ (lineSlope m).1 := huv ⟨rfl, rfl⟩
          exact (one_ne_zero (α := ZMod p) (by simpa [mkG] using this.1)).elim
      | some m₁ =>
        cases v with
        | none =>
          have : mkG (1, m₁, 0) ∈ lineInf.1 := huv ⟨by simp [mkG], rfl⟩
          exact (one_ne_zero this.1).elim
        | some m₂ =>
          have : mkG (1, m₁, 0) ∈ (lineSlope m₂).1 := huv ⟨by simp [mkG], rfl⟩
          have : m₁ = m₂ := by simpa [mkG] using this.1
          rw [this]
    rcases hxy with h | h
    · exact hle_eq x y h
    · exact (hle_eq y x h).symm
  let K : CompNonempty N := ⟨K₀, hK_comp, ⟨⟨lineInf, Or.inl hInf_lt⟩⟩⟩
  have hCompUnique : ∀ K' : CompNonempty N, K' = K := fun K' =>
    Subtype.ext (hcomp_uniq K'.1 K'.2.1)
  let optToLink : Option (ZMod p) → Link G K₀ :=
    Option.elim' ⟨lineInf, Or.inl hInf_lt⟩ (fun m => ⟨lineSlope m, Or.inl (hSlope_lt m)⟩)
  have hoptToLink_val : ∀ o : Option (ZMod p),
      (optToLink o).1 = Option.elim' lineInf lineSlope o := fun o => by cases o <;> rfl
  let linkToOpt : Link G K₀ → Option (ZMod p) := fun x =>
    open Classical in
    if h : x.1 = lineInf then none else some (hlink_class x |>.resolve_left h).choose
  have hlinkToOpt_spec : ∀ x : Link G K₀,
      (optToLink (linkToOpt x)).1 = x.1 := by
    classical
    intro x
    simp only [linkToOpt]
    split_ifs with h
    · exact h.symm
    · exact ((hlink_class x).resolve_left h).choose_spec.symm
  have hopt_rel : ∀ x y : Link G K₀, (x.1 ≤ y.1 ∨ y.1 ≤ x.1) → linkToOpt x = linkToOpt y := by
    intro x y hxy
    apply hline_incomp
    show Option.elim' lineInf lineSlope (linkToOpt x) ≤ Option.elim' lineInf lineSlope (linkToOpt y) ∨
      Option.elim' lineInf lineSlope (linkToOpt y) ≤ Option.elim' lineInf lineSlope (linkToOpt x)
    rw [← hoptToLink_val, ← hoptToLink_val, hlinkToOpt_spec x, hlinkToOpt_spec y]
    exact hxy
  let lcToOpt : LinkComp G K₀ → Option (ZMod p) := Quot.lift linkToOpt hopt_rel
  let optToLC : Option (ZMod p) → LinkComp G K₀ := fun o => Quot.mk _ (optToLink o)
  have hlcEquiv : LinkComp G K₀ ≃ Option (ZMod p) :=
    { toFun := lcToOpt
      invFun := optToLC
      left_inv := fun c => Quot.inductionOn c fun x => by
        change Quot.mk _ (optToLink (linkToOpt x)) = Quot.mk _ x
        congr 1; exact Subtype.ext (hlinkToOpt_spec x)
      right_inv := fun o => by
        change linkToOpt (optToLink o) = o
        apply hline_incomp
        show Option.elim' lineInf lineSlope (linkToOpt (optToLink o)) ≤ Option.elim' lineInf lineSlope o ∨
          Option.elim' lineInf lineSlope o ≤ Option.elim' lineInf lineSlope (linkToOpt (optToLink o))
        rw [← hoptToLink_val, ← hoptToLink_val, hlinkToOpt_spec (optToLink o)]
        exact Or.inl le_rfl }
  have hneEquiv : { c : LinkComp G K.1 // c ≠ baseComp N K } ≃ Fin p := by
    classical
    haveI : Fintype (LinkComp G K.1) := Fintype.ofEquiv (Option (ZMod p)) hlcEquiv.symm
    have hcard : Fintype.card { c : LinkComp G K.1 // c ≠ baseComp N K } = p := by
      have hc : Fintype.card (LinkComp G K.1) = p + 1 := by
        rw [Fintype.card_congr hlcEquiv, Fintype.card_option, ZMod.card p]
      rw [Fintype.card_subtype_compl, show Fintype.card { c : LinkComp G K.1 // c = baseComp N K } = 1 from
        Fintype.card_unique]
      omega
    exact Fintype.equivFinOfCardEq hcard
  have hgenEquiv : NonSimpleGen N ≃ Fin p :=
    { toFun := fun ⟨K', ⟨c, hc⟩⟩ => hneEquiv ⟨(hCompUnique K') ▸ c, by
        intro h; apply hc
        have hu := hCompUnique K'
        subst hu; exact h⟩
      invFun := fun i => ⟨K, hneEquiv.symm i⟩
      left_inv := fun ⟨K', c⟩ => by
        have hu := hCompUnique K'
        subst hu; simp
      right_inv := fun i => by simp }
  exact ⟨G, inferInstance, inferInstance, N₀,
    ⟨((fundamentalGroupWithUpperSetEquivEdgePi1 N₀).trans
      (nonSimple_edgePi1_equiv N hNn hNb hNt)).trans (FreeGroup.freeGroupCongr hgenEquiv)⟩⟩

end Realizations

end OMA.P_mo_138111


theorem OMA.solution : type_of% @OMA.S_mo_138111.main :=
  ⟨OMA.P_mo_138111.nonSimple_reducedSubgroupPi1_free,
   OMA.P_mo_138111.freeGroup_reducedSubgroupPi1_subsingleton,
   OMA.P_mo_138111.nonThreeGen_reducedSubgroupPi1_subsingleton,
   OMA.P_mo_138111.fixedPoint_obstruction,
   OMA.P_mo_138111.realize_free0,
   OMA.P_mo_138111.realize_free1,
   OMA.P_mo_138111.realize_free_prime⟩
