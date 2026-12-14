import OMAStatements.S_mo_261651

open OMA.S_mo_261651
open CategoryTheory CategoryTheory.Limits

namespace OMA.P_mo_261651

inductive D
  | o | k | l | x | t
  deriving DecidableEq

open D

def rel (a b : D) : Prop := a = o ∨ b = t ∨ a = b

instance : DecidableRel rel := fun a b => inferInstanceAs (Decidable (a = o ∨ b = t ∨ a = b))

def dj (a b : D) : D := if rel a b then b else if rel b a then a else t
def dm (a b : D) : D := if rel a b then a else if rel b a then b else o

instance : Lattice D where
  le := rel
  le_refl := by intro a; cases a <;> decide
  le_trans := by intro a b c; cases a <;> cases b <;> cases c <;> decide
  le_antisymm := by intro a b; cases a <;> cases b <;> decide
  sup := dj
  inf := dm
  le_sup_left := by intro a b; cases a <;> cases b <;> decide
  le_sup_right := by intro a b; cases a <;> cases b <;> decide
  sup_le := by intro a b c; cases a <;> cases b <;> cases c <;> decide
  inf_le_left := by intro a b; cases a <;> cases b <;> decide
  inf_le_right := by intro a b; cases a <;> cases b <;> decide
  le_inf := by intro a b c; cases a <;> cases b <;> cases c <;> decide

instance : DecidableRel (· ≤ · : D → D → Prop) := fun a b =>
  inferInstanceAs (Decidable (rel a b))

instance : BoundedOrder D where
  bot := o
  top := t
  bot_le := by intro a; cases a <;> decide
  le_top := by intro a; cases a <;> decide

def ra : D → D
  | k | t => k
  | _ => o

def rb : D → D
  | x => o
  | a => a

def W (r : D → D) : MorphismProperty D := fun a b _ => r a = r b
def C (r : D → D) : MorphismProperty D := fun a b _ => b = a ⊔ r b

lemma ret (P : MorphismProperty D) : P.IsStableUnderRetracts where
  of_retract {X Y Z V f g} h hg := by
    have h₁ : X = Z := le_antisymm h.i.left.le h.r.left.le
    have h₂ : Y = V := le_antisymm h.i.right.le h.r.right.le
    subst Z; subst V
    have : f = g := Subsingleton.elim _ _
    simpa only [this] using hg

noncomputable def model (r : D → D) (hm : Monotone r)
    (hd : ∀ a, r a ≤ a) (hi : ∀ a, r (r a) = r a) : ModelCategoryData D where
  weakEquiv := W r
  cofib := C r
  fib := ⊤
  hasFiniteLimits := inferInstance
  hasFiniteColimits := inferInstance
  weakEquiv_mul := {
    id_mem := fun _ => rfl
    comp_mem := fun _ _ h j => h.trans j }
  cofib_mul := {
    id_mem := fun a => (sup_eq_left.mpr (hd a)).symm
    comp_mem := by
      intro a b c f g hf hg
      change b = a ⊔ r b at hf
      change c = b ⊔ r c at hg
      change c = a ⊔ r c
      calc
        c = b ⊔ r c := hg
        _ = (a ⊔ r b) ⊔ r c := by rw [← hf]
        _ = a ⊔ r c := by rw [sup_assoc, sup_eq_right.mpr (hm g.le)] }
  fib_mul := inferInstance
  twoOutOfThree := {
    comp_mem := fun _ _ h j => h.trans j
    of_postcomp := fun _ _ h j => j.trans h.symm
    of_precomp := fun _ _ h j => h.symm.trans j }
  weakEquiv_retract := ret _
  cofib_retract := ret _
  fib_retract := ret _
  llp_cofib_trivFib := by
    intro a b v w i p hc _ hw
    change b = a ⊔ r b at hc
    change r v = r w at hw
    constructor
    intro f g sq
    have h : b ≤ v := by
      rw [hc]
      exact sup_le f.le (by have hh := hm g.le; rw [← hw] at hh; exact hh.trans (hd v))
    exact ⟨⟨⟨homOfLE h, Subsingleton.elim _ _, Subsingleton.elim _ _⟩⟩⟩
  llp_trivCof_fib := by
    intro a b v w i p hc hw _
    change b = a ⊔ r b at hc
    change r a = r b at hw
    rw [← hw, sup_eq_left.mpr (hd a)] at hc
    subst b
    constructor
    intro f g sq
    exact ⟨⟨⟨f, Subsingleton.elim _ _, Subsingleton.elim _ _⟩⟩⟩
  factor_cofib_trivFib := by
    intro a b f
    let c := a ⊔ r b
    have hcb : c ≤ b := sup_le f.le (hd b)
    have he : r c = r b := le_antisymm (hm hcb) (by
      have h := hm (le_sup_right : r b ≤ c)
      rwa [hi] at h)
    refine ⟨c, homOfLE le_sup_left, homOfLE hcb, ?_, trivial, he, Subsingleton.elim _ _⟩
    change c = a ⊔ r c
    rw [he]
  factor_trivCof_fib := by
    intro a b f
    exact ⟨a, 𝟙 a, f, (sup_eq_left.mpr (hd a)).symm, rfl, trivial, Subsingleton.elim _ _⟩

noncomputable def MA := model ra
  (by intro a b; cases a <;> cases b <;> decide)
  (by intro a; cases a <;> decide)
  (by intro a; cases a <;> decide)

noncomputable def MB := model rb
  (by intro a b; cases a <;> cases b <;> decide)
  (by intro a; cases a <;> decide)
  (by intro a; cases a <;> decide)

lemma po {a b c d : D} {f : b ⟶ a} {g : b ⟶ c} {i : a ⟶ d} {j : c ⟶ d}
    (h : IsPushout f g i j) : d = a ⊔ c :=
  le_antisymm (h.desc (homOfLE le_sup_left) (homOfLE le_sup_right) (Subsingleton.elim _ _)).le
    (sup_le i.le j.le)

lemma proper : IsLeftProper MA := by
  intro a b c d f i j k hc hw hp
  change c = b ⊔ ra c at hc
  change ra b = ra a at hw
  change ra c = ra d
  rw [po hp]
  have hh : ∀ a b c : D, b ≤ a → b ≤ c → c = b ⊔ ra c →
      ra b = ra a → ra c = ra (a ⊔ c) := by
    intro a b c; cases a <;> cases b <;> cases c <;> decide
  exact hh a b c f.le i.le hc hw

lemma quillen : IsQuillenAdjunction MA MB (𝟭 D) (𝟭 D) (Adjunction.id) := by
  constructor
  · intro a b f hc
    change b = a ⊔ ra b at hc
    change b = a ⊔ rb b
    have hh : ∀ a b : D, a ≤ b → b = a ⊔ ra b → b = a ⊔ rb b := by
      intro a b; cases a <;> cases b <;> decide
    exact hh a b f.le hc
  · intro a b f hc hw
    change b = a ⊔ ra b at hc
    change ra a = ra b at hw
    change b = a ⊔ rb b ∧ rb a = rb b
    have hh : ∀ a b : D, a ≤ b → b = a ⊔ ra b → ra a = ra b →
        b = a ⊔ rb b ∧ rb a = rb b := by
      intro a b; cases a <;> cases b <;> decide
    exact hh a b f.le hc hw

def initial : IsInitial o := IsInitial.ofUniqueHom (fun a => homOfLE bot_le)
  (fun _ _ => Subsingleton.elim _ _)

lemma cof_fixed {a : D} (h : IsCofibrant MB a) : a = rb a := by
  have hc := h initial
  change a = o ⊔ rb a at hc
  exact hc.trans (bot_sup_eq _)

end OMA.P_mo_261651

open OMA.P_mo_261651 D

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_261651.main) := by
  intro h
  let f : o ⟶ x := homOfLE (by decide)
  let g : o ⟶ k := homOfLE (by decide)
  let i : x ⟶ t := homOfLE (by decide)
  let j : k ⟶ t := homOfLE (by decide)
  have hp : IsPushout f g i j := by
    refine ⟨⟨Subsingleton.elim _ _⟩, ⟨?_⟩⟩
    exact { desc := fun s => homOfLE (show t ≤ s.pt from
              sup_le (s.ι.app WalkingSpan.left).le (s.ι.app WalkingSpan.right).le)
            fac := fun _ _ => Subsingleton.elim _ _
            uniq := fun _ _ _ => Subsingleton.elim _ _ }
  have hc : MA.cofib g := by change k = o ⊔ ra k; decide
  obtain ⟨a', b', c', q, f', g', wa, wb, wc, il, ir, φ, ha, hb, hc', _, hwa, _, hwc, _, _, hp', _, _, hwφ⟩ :=
    h MA MB (𝟭 D) (𝟭 D) Adjunction.id proper quillen f g i j hc hp
  change rb a' = rb x at hwa
  change rb c' = rb k at hwc
  have ea : a' = o := (cof_fixed ha).trans hwa
  have ec : c' = k := (cof_fixed hc').trans hwc
  have eq : q = k := by rw [po hp', ea, ec]; rfl
  change rb q = rb t at hwφ
  rw [eq] at hwφ
  exact (by decide : ¬ rb k = rb t) hwφ
