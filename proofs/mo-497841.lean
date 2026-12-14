import OMAStatements.S_mo_497841

-- ===== module Defs =====
/-!
# mo-497841 — shared definitions

Every big step is a named statement; the glue between them is proved here.
All leaves are proved (see Main.lean).
-/

namespace MO497841

open Classical

/-! ## Basic definitions -/

def ChainsFinite (C : Type) [PartialOrder C] : Prop :=
  ∀ s : Set C, IsChain (· ≤ ·) s → s.Finite

/-- Directly indecomposable (as a property of the decompositions; nontriviality is separate). -/
def DirIndec (C : Type) [PartialOrder C] : Prop :=
  ∀ (X Y : Type) [PartialOrder X] [PartialOrder Y], Nonempty (C ≃o X × Y) →
    Subsingleton X ∨ Subsingleton Y

/-- `C` cancels as an exponent for all bounded bases. -/
def Cancels (C : Type) [PartialOrder C] : Prop :=
  ∀ (A B : Type) [PartialOrder A] [BoundedOrder A] [PartialOrder B] [BoundedOrder B],
    Nonempty ((C →o A) ≃o (C →o B)) → Nonempty (A ≃o B)

section JMdefs
variable {A B C : Type} [PartialOrder A] [PartialOrder B] [PartialOrder C]

/-- `Δ(φ) = φ⁻¹(constants)`. -/
def Delta (φ : (C →o A) ≃o (C →o B)) : Set (C →o A) :=
  {f | ∃ b : B, φ f = OrderHom.const C b}

/-- Indicator of an up-set: `⊤` on `U`, `⊥` off `U`. -/
noncomputable def ind [BoundedOrder A] (U : UpperSet C) : C →o A :=
  ⟨fun c => if c ∈ U then ⊤ else ⊥, by
    intro a b hab
    by_cases ha : a ∈ U
    · have hb : b ∈ U := U.upper hab ha
      simp [ha, hb]
    · by_cases hb : b ∈ U <;> simp [ha, hb]⟩

/-- JM's step (1) for `φ`: if `f ∈ Δ(φ)` then every `{f ⊥, f ⊤}`-valued monotone map is in `Δ(φ)`. -/
def StepOne [BoundedOrder C] (φ : (C →o A) ≃o (C →o B)) : Prop :=
  ∀ f ∈ Delta φ, ∀ g : C →o A, (∀ c, g c = f ⊥ ∨ g c = f ⊤) → g ∈ Delta φ

end JMdefs

/-- (★) for the exponent `C` and the bases in a class given by the instance arguments. -/
def Star (C : Type) [PartialOrder C] [BoundedOrder C] : Prop :=
  ∀ (A B : Type) [PartialOrder A] [BoundedOrder A] [PartialOrder B] [BoundedOrder B]
    (φ : (C →o A) ≃o (C →o B)) (f : C →o A), f ∈ Delta φ → f ⊥ = ⊥ → f ⊤ = ⊤ →
    ∀ U : UpperSet C, (ind U : C →o A) ∈ Delta φ

/-- (★) restricted to bounded distributive lattices. -/
def StarDist (C : Type) [PartialOrder C] [BoundedOrder C] : Prop :=
  ∀ (A B : Type) [DistribLattice A] [BoundedOrder A] [DistribLattice B] [BoundedOrder B]
    (φ : (C →o A) ≃o (C →o B)) (f : C →o A), f ∈ Delta φ → f ⊥ = ⊥ → f ⊤ = ⊤ →
    ∀ U : UpperSet C, (ind U : C →o A) ∈ Delta φ

end MO497841

-- ===== module Factor =====
/-!
# §1: reduction to directly indecomposable exponents

`cancels_of_factor`: if every directly indecomposable nontrivial bounded chain-finite exponent
cancels, then every bounded chain-finite exponent cancels. Induction on the size of a finite
maximal chain; a product decomposition `C ≅ X × Y` with both factors nontrivial strictly
shrinks it (`proj_maxChain`).
-/

namespace MO497841

open Classical Set

instance instBoundedOrderOrderHom {α β : Type} [Preorder α] [Preorder β] [BoundedOrder β] :
    BoundedOrder (α →o β) :=
  { OrderHom.orderTop, OrderHom.orderBot with }

section transport

/-- Precomposition with an order isomorphism. -/
def precomp {C C' A : Type} [PartialOrder C] [PartialOrder C'] [Preorder A] (e : C ≃o C') :
    (C' →o A) ≃o (C →o A) where
  toFun g := ⟨fun x => g (e x), fun _ _ h => g.monotone (e.monotone h)⟩
  invFun g := ⟨fun x => g (e.symm x), fun _ _ h => g.monotone (e.symm.monotone h)⟩
  left_inv g := by ext x; show g (e (e.symm x)) = g x; simp
  right_inv g := by ext x; show g (e.symm (e x)) = g x; simp
  map_rel_iff' := by
    intro g h
    constructor
    · intro H x
      have := H (e.symm x)
      change g (e (e.symm x)) ≤ h (e (e.symm x)) at this
      simpa using this
    · intro H x
      exact H (e x)

theorem cancels_congr {C C' : Type} [PartialOrder C] [PartialOrder C'] (e : C ≃o C')
    (h : Cancels C) : Cancels C' := by
  intro A B _ _ _ _ ⟨φ⟩
  exact h A B ⟨((precomp e).symm.trans φ).trans (precomp e)⟩

theorem cancels_prod {X Y : Type} [PartialOrder X] [PartialOrder Y] (hX : Cancels X)
    (hY : Cancels Y) : Cancels (X × Y) := by
  intro A B _ _ _ _ ⟨φ⟩
  have ψ : (X →o (Y →o A)) ≃o (X →o (Y →o B)) :=
    (OrderHom.curry.symm.trans φ).trans OrderHom.curry
  obtain ⟨χ⟩ := hX (Y →o A) (Y →o B) ⟨ψ⟩
  exact hY A B ⟨χ⟩

/-- Evaluation at the unique point. -/
def evalIso {C A : Type} [PartialOrder C] [Preorder A] [Subsingleton C] (c0 : C) :
    (C →o A) ≃o A where
  toFun g := g c0
  invFun a := OrderHom.const C a
  left_inv g := by ext x; simp [Subsingleton.elim x c0]
  right_inv a := rfl
  map_rel_iff' := by
    intro g h
    constructor
    · intro H x; rw [Subsingleton.elim x c0]; exact H
    · intro H; exact H c0

theorem cancels_of_subsingleton {C : Type} [PartialOrder C] [Subsingleton C] (c0 : C) :
    Cancels C := by
  intro A B _ _ _ _ ⟨φ⟩
  exact ⟨((evalIso c0).symm.trans φ).trans (evalIso c0)⟩

end transport

section chains

variable {α : Type} [PartialOrder α]

theorem mem_of_comparable {t : Set α} (ht : IsMaxChain (· ≤ ·) t) {a : α}
    (h : ∀ z ∈ t, z ≤ a ∨ a ≤ z) : a ∈ t := by
  have hc : IsChain (· ≤ ·) (insert a t) :=
    ht.1.insert fun b hb _ => (h b hb).symm
  have := ht.2 hc (subset_insert _ _)
  rw [this]; exact mem_insert _ _

/-- In a finite chain, a maximal element of a subset is its maximum. -/
theorem le_of_maximal_chain {t S : Set α} (ht : IsChain (· ≤ ·) t) (hS : S ⊆ t) {m : α}
    (hm : Maximal (· ∈ S) m) {z : α} (hz : z ∈ S) : z ≤ m := by
  by_cases hzm : z = m
  · exact hzm ▸ le_rfl
  rcases ht (hS hz) (hS hm.1) hzm with h | h
  · exact h
  · exact hm.2 hz h

theorem ge_of_minimal_chain {t S : Set α} (ht : IsChain (· ≤ ·) t) (hS : S ⊆ t) {m : α}
    (hm : Minimal (· ∈ S) m) {z : α} (hz : z ∈ S) : m ≤ z := by
  by_cases hzm : z = m
  · exact hzm ▸ le_rfl
  rcases ht (hS hz) (hS hm.1) hzm with h | h
  · exact hm.2 hz h
  · exact h

end chains

section proj

variable {X Y : Type} [PartialOrder X] [PartialOrder Y] [BoundedOrder X] [BoundedOrder Y]

theorem proj_isMaxChain {t : Set (X × Y)} (ht : IsMaxChain (· ≤ ·) t) (hf : t.Finite) :
    IsMaxChain (· ≤ ·) (Prod.fst '' t) := by
  refine ⟨IsChain.image_of_map_rel _ _ Prod.fst (fun a b h => h.1) ht.1, ?_⟩
  intro u hu hsub
  refine Subset.antisymm hsub ?_
  intro x hx
  by_contra hxt
  -- every element of the projection is comparable with x
  have hcmp : ∀ z ∈ t, z.1 ≤ x ∨ x ≤ z.1 := by
    intro z hz
    have hz1 : z.1 ∈ u := hsub ⟨z, hz, rfl⟩
    have hne : z.1 ≠ x := fun h => hxt ⟨z, hz, h⟩
    exact hu hz1 hx hne
  set S := {z ∈ t | z.1 ≤ x} with hSdef
  have hbot : ((⊥ : X), (⊥ : Y)) ∈ t := ht.bot_mem
  have hSne : S.Nonempty := ⟨(⊥, ⊥), hbot, bot_le⟩
  have hSfin : S.Finite := hf.subset (sep_subset _ _)
  obtain ⟨m, hm⟩ := hSfin.exists_maximal hSne
  have hSt : S ⊆ t := sep_subset _ _
  have hw : (x, m.2) ∈ t := by
    apply mem_of_comparable ht
    intro z hz
    by_cases hzx : z.1 ≤ x
    · have hzS : z ∈ S := ⟨hz, hzx⟩
      have hzm := le_of_maximal_chain ht.1 hSt hm hzS
      exact Or.inl ⟨hzx, hzm.2⟩
    · have hxz : x ≤ z.1 := (hcmp z hz).resolve_left hzx
      -- z is above m in the chain
      have hmz : m ≤ z := by
        by_cases hzm : z = m
        · exact absurd (hzm ▸ hm.1.2) hzx
        rcases ht.1 hz (hSt hm.1) hzm with h | h
        · exact absurd (le_trans h.1 hm.1.2) hzx
        · exact h
      exact Or.inr ⟨hxz, hmz.2⟩
  exact hxt ⟨(x, m.2), hw, rfl⟩

theorem proj_ncard_lt [Nontrivial Y] {t : Set (X × Y)} (ht : IsMaxChain (· ≤ ·) t)
    (hf : t.Finite) : (Prod.fst '' t).ncard < t.ncard := by
  rcases (ncard_image_le (f := Prod.fst) hf).lt_or_eq with h | h
  · exact h
  exfalso
  have hinj : InjOn Prod.fst t := injOn_of_ncard_image_eq h hf
  have htop : ((⊤ : X), (⊤ : Y)) ∈ t := ht.top_mem
  have hbot : ((⊥ : X), (⊥ : Y)) ∈ t := ht.bot_mem
  set T := {z ∈ t | z.2 = ⊤}
  have hTt : T ⊆ t := sep_subset _ _
  obtain ⟨zj, hzj⟩ := (hf.subset hTt).exists_minimal ⟨(⊤, ⊤), htop, rfl⟩
  set P := {z ∈ t | z < zj}
  have hPt : P ⊆ t := sep_subset _ _
  have hbz : ((⊥ : X), (⊥ : Y)) < zj := by
    refine lt_of_le_of_ne bot_le ?_
    intro h
    have h2 : (⊥ : Y) = ⊤ := by
      have := congrArg Prod.snd h; simp at this; rw [this]; exact hzj.1.2
    exact bot_ne_top h2
  obtain ⟨z', hz'⟩ := (hf.subset hPt).exists_maximal ⟨(⊥, ⊥), hbot, hbz⟩
  have hz'top : z'.2 ≠ ⊤ := by
    intro h
    have hz'T : z' ∈ T := ⟨hz'.1.1, h⟩
    exact (lt_irrefl _ (lt_of_lt_of_le hz'.1.2 (ge_of_minimal_chain ht.1 hTt hzj hz'T)))
  have hw : (zj.1, z'.2) ∈ t := by
    apply mem_of_comparable ht
    intro z hz
    by_cases hzz : zj ≤ z
    · right
      refine ⟨hzz.1, ?_⟩
      have : z.2 = ⊤ := top_le_iff.1 (hzj.1.2 ▸ hzz.2)
      rw [this]; exact le_top
    · have hlt : z < zj := by
        by_cases he : z = zj
        · exact absurd (he ▸ le_rfl) hzz
        rcases ht.1 hz (hTt hzj.1) he with h | h
        · exact lt_of_le_of_ne h he
        · exact absurd h hzz
      have hzP : z ∈ P := ⟨hz, hlt⟩
      have hle := le_of_maximal_chain ht.1 hPt hz' hzP
      left
      exact ⟨le_trans hle.1 hz'.1.2.le.1, hle.2⟩
  have : (zj.1, z'.2) = zj := hinj hw (hTt hzj.1) rfl
  apply hz'top
  rw [show z'.2 = (zj.1, z'.2).2 from rfl, this]
  exact hzj.1.2

end proj

section boundedFactors

variable {C X Y : Type} [PartialOrder C] [PartialOrder X] [PartialOrder Y] [BoundedOrder C]

/-- The left factor of a bounded poset is bounded. -/
def boundedLeft (e : C ≃o X × Y) : BoundedOrder X where
  top := (e ⊤).1
  le_top x := by
    have h : e.symm (x, (e ⊥).2) ≤ ⊤ := le_top
    have h' := e.monotone h
    simp only [OrderIso.apply_symm_apply] at h'
    exact h'.1
  bot := (e ⊥).1
  bot_le x := by
    have h : ⊥ ≤ e.symm (x, (e ⊥).2) := bot_le
    have h' := e.monotone h
    simp only [OrderIso.apply_symm_apply] at h'
    exact h'.1

theorem chainsFinite_left (hC : ChainsFinite C) (e : C ≃o X × Y) : ChainsFinite X := by
  intro s hs
  set y0 := (e ⊥).2
  let g : X → C := fun x => e.symm (x, y0)
  have hg : Function.Injective g := by
    intro a b h
    have := congrArg (fun c => (e c).1) h
    simpa [g] using this
  have hch : IsChain (· ≤ ·) (g '' s) := by
    refine IsChain.image_of_map_rel _ _ g ?_ hs
    intro a b hab
    exact e.symm.monotone ⟨hab, le_rfl⟩
  exact (hC _ hch).of_finite_image hg.injOn

end boundedFactors

theorem not_subsingleton_nontrivial {X : Type} (h : ¬ Subsingleton X) : Nontrivial X :=
  not_subsingleton_iff_nontrivial.1 h

/-- Strong induction on the size of a finite maximal chain. -/
theorem cancels_of_factor_aux
    (hind : ∀ (C : Type) [PartialOrder C] [BoundedOrder C], ChainsFinite C → DirIndec C →
      Nontrivial C → Cancels C) :
    ∀ n : ℕ, ∀ (C : Type) [PartialOrder C] [BoundedOrder C], ChainsFinite C →
      ∀ s : Set C, IsMaxChain (· ≤ ·) s → s.ncard ≤ n → Cancels C := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
  intro C _ _ hC s hs hsn
  by_cases hsub : Subsingleton C
  · exact cancels_of_subsingleton (⊥ : C)
  have hnt : Nontrivial C := not_subsingleton_nontrivial hsub
  by_cases hI : DirIndec C
  · exact hind C hC hI hnt
  simp only [DirIndec, not_forall] at hI
  obtain ⟨X, Y, iX, iY, ⟨e⟩, hXY⟩ := hI
  have hX : ¬ Subsingleton X := fun h => hXY (Or.inl h)
  have hY : ¬ Subsingleton Y := fun h => hXY (Or.inr h)
  have := not_subsingleton_nontrivial hX
  have := not_subsingleton_nontrivial hY
  let e' : C ≃o Y × X := e.trans (OrderIso.prodComm)
  let bX : BoundedOrder X := boundedLeft e
  let bY : BoundedOrder Y := boundedLeft e'
  have hfin : s.Finite := hC s hs.1
  -- transport the chain
  set t : Set (X × Y) := e '' s
  have ht : IsMaxChain (· ≤ ·) t :=
    IsMaxChain.image (r := fun a b : C => a ≤ b) (s := fun a b : X × Y => a ≤ b) e hs
  have htf : t.Finite := hfin.image _
  have htn : t.ncard = s.ncard := ncard_image_of_injective _ e.injective
  have hX1 := proj_isMaxChain ht htf
  have hX2 := proj_ncard_lt ht htf
  set t' : Set (Y × X) := e' '' s
  have ht' : IsMaxChain (· ≤ ·) t' :=
    IsMaxChain.image (r := fun a b : C => a ≤ b) (s := fun a b : Y × X => a ≤ b) e' hs
  have ht'f : t'.Finite := hfin.image _
  have ht'n : t'.ncard = s.ncard := ncard_image_of_injective _ e'.injective
  have hY1 := proj_isMaxChain ht' ht'f
  have hY2 := proj_ncard_lt ht' ht'f
  have cX : Cancels X := ih _ (by omega) X (chainsFinite_left hC e) _ hX1 le_rfl
  have cY : Cancels Y := ih _ (by omega) Y (chainsFinite_left hC e') _ hY1 le_rfl
  exact cancels_congr e.symm (cancels_prod cX cY)

theorem cancels_of_factor'
    (hind : ∀ (C : Type) [PartialOrder C] [BoundedOrder C], ChainsFinite C → DirIndec C →
      Nontrivial C → Cancels C)
    (C : Type) [PartialOrder C] [BoundedOrder C] (hC : ChainsFinite C) : Cancels C := by
  have hs := maxChain_spec (r := ((· ≤ ·) : C → C → Prop))
  exact cancels_of_factor_aux hind _ C hC _ hs le_rfl

end MO497841

-- ===== module JM1 =====
/-!
# §4 part 1: constants, JM Lemma 4.4 (cofinal filter `{⊤}`), Lemma 4.9, localisation

`stepOne_of_star`: (★) for `C` implies JM's step (1) for every `φ : A^C ≅ B^C`.
-/

namespace MO497841

open Classical

section basic

variable {A B C : Type} [PartialOrder A] [PartialOrder B] [PartialOrder C] [BoundedOrder C]


@[simp] theorem const_apply' (a : A) (c : C) : ((OrderHom.const C) a) c = a := rfl

theorem const_le_const_iff {a a' : A} : (OrderHom.const C) a ≤ (OrderHom.const C) a' ↔ a ≤ a' :=
  ⟨fun h => h ⊥, fun h _ => h⟩

theorem const_injective : Function.Injective (fun a : A => (OrderHom.const C) a) := by
  intro a a' h
  have := congrArg (fun u : C →o A => u ⊥) h
  simpa using this

theorem le_const_top (u : C →o A) : u ≤ (OrderHom.const C) (u ⊤) := fun _ => u.monotone le_top

theorem const_bot_le (u : C →o A) : (OrderHom.const C) (u ⊥) ≤ u := fun _ => u.monotone bot_le

/-- `f` with its value at `⊤` raised to `v`. -/
noncomputable def patchTop (f : C →o A) (v : A) (hv : f ⊤ ≤ v) : C →o A :=
  ⟨fun c => if c = ⊤ then v else f c, by
    intro c c' hcc'
    by_cases h : c = ⊤
    · have h' : c' = ⊤ := top_le_iff.1 (h ▸ hcc')
      simp [h, h']
    · by_cases h' : c' = ⊤
      · simp only [h, h', if_true, if_false]; exact le_trans (f.monotone le_top) hv
      · simp only [h, h', if_false]; exact f.monotone hcc'⟩

theorem patchTop_top (f : C →o A) (v : A) (hv : f ⊤ ≤ v) : patchTop f v hv ⊤ = v := by
  show (if (⊤ : C) = ⊤ then v else f ⊤) = v
  exact if_pos rfl

theorem patchTop_ne (f : C →o A) (v : A) (hv : f ⊤ ≤ v) {c : C} (hc : c ≠ ⊤) :
    patchTop f v hv c = f c := by
  show (if c = ⊤ then v else f c) = f c
  exact if_neg hc

theorem le_patchTop (f : C →o A) (v : A) (hv : f ⊤ ≤ v) : f ≤ patchTop f v hv := by
  intro c
  by_cases hc : c = ⊤
  · subst hc; rw [patchTop_top]; exact hv
  · rw [patchTop_ne f v hv hc]

/-- `f` with its value at `⊥` lowered to `v`. -/
noncomputable def patchBot (f : C →o A) (v : A) (hv : v ≤ f ⊥) : C →o A :=
  ⟨fun c => if c = ⊥ then v else f c, by
    intro c c' hcc'
    by_cases h' : c' = ⊥
    · have h : c = ⊥ := le_bot_iff.1 (h' ▸ hcc')
      simp [h, h']
    · by_cases h : c = ⊥
      · simp only [h, h', if_true, if_false]; exact le_trans hv (f.monotone bot_le)
      · simp only [h, h', if_false]; exact f.monotone hcc'⟩

theorem patchBot_bot (f : C →o A) (v : A) (hv : v ≤ f ⊥) : patchBot f v hv ⊥ = v := by
  show (if (⊥ : C) = ⊥ then v else f ⊥) = v
  exact if_pos rfl

theorem patchBot_ne (f : C →o A) (v : A) (hv : v ≤ f ⊥) {c : C} (hc : c ≠ ⊥) :
    patchBot f v hv c = f c := by
  show (if c = ⊥ then v else f c) = f c
  exact if_neg hc

theorem patchBot_le (f : C →o A) (v : A) (hv : v ≤ f ⊥) : patchBot f v hv ≤ f := by
  intro c
  by_cases hc : c = ⊥
  · subst hc; rw [patchBot_bot]; exact hv
  · rw [patchBot_ne f v hv hc]

theorem exists_ne_of_const_lt {x : A} {f : C →o A} (hf : (OrderHom.const C) x < f) : x < f ⊤ := by
  obtain ⟨c, hc⟩ : ∃ c, f c ≠ x := by
    by_contra h
    simp only [ne_eq, not_exists, not_not] at h
    exact hf.ne (OrderHom.ext _ _ (funext fun c => (h c).symm))
  exact lt_of_lt_of_le (lt_of_le_of_ne (hf.le c) (Ne.symm hc)) (f.monotone le_top)

theorem exists_ne_of_lt_const {x : A} {f : C →o A} (hf : f < (OrderHom.const C) x) : f ⊥ < x := by
  obtain ⟨c, hc⟩ : ∃ c, f c ≠ x := by
    by_contra h
    simp only [ne_eq, not_exists, not_not] at h
    exact hf.ne (OrderHom.ext _ _ (funext fun c => h c))
  exact lt_of_le_of_lt (f.monotone bot_le) (lt_of_le_of_ne (hf.le c) hc)

/-- JM Lemma 4.4 with the cofinal filter `{⊤}`. -/
theorem lemma44_top {x : A} {f g : C →o A} (hf : (OrderHom.const C) x < f) (hg : (OrderHom.const C) x ≤ g) (hfg : f ⊤ ≤ g ⊤) :
    ∃ u : C →o A, (OrderHom.const C) x < u ∧ u ≤ f ∧ u ≤ g := by
  have hxf := exists_ne_of_const_lt hf
  have hxf' : ((OrderHom.const C) x) ⊤ ≤ f ⊤ := hxf.le
  refine ⟨patchTop ((OrderHom.const C) x) (f ⊤) hxf', lt_of_le_of_ne (le_patchTop _ _ _) ?_, ?_, ?_⟩
  · intro h
    have := congrArg (fun v : C →o A => v ⊤) h
    simp only [patchTop_top, const_apply'] at this
    exact hxf.ne this
  · intro c
    by_cases hc : c = ⊤
    · subst hc; rw [patchTop_top]
    · rw [patchTop_ne _ _ _ hc]; exact hf.le c
  · intro c
    by_cases hc : c = ⊤
    · subst hc; rw [patchTop_top]; exact hfg
    · rw [patchTop_ne _ _ _ hc]; exact hg c

/-- Dual of JM Lemma 4.4 with the coinitial ideal `{⊥}`. -/
theorem lemma44_bot {x : A} {f g : C →o A} (hf : f < (OrderHom.const C) x) (hg : g ≤ (OrderHom.const C) x) (hfg : g ⊥ ≤ f ⊥) :
    ∃ u : C →o A, u < (OrderHom.const C) x ∧ f ≤ u ∧ g ≤ u := by
  have hxf := exists_ne_of_lt_const hf
  have hxf' : f ⊥ ≤ ((OrderHom.const C) x) ⊥ := hxf.le
  refine ⟨patchBot ((OrderHom.const C) x) (f ⊥) hxf', lt_of_le_of_ne (patchBot_le _ _ _) ?_, ?_, ?_⟩
  · intro h
    have := congrArg (fun v : C →o A => v ⊥) h
    simp only [patchBot_bot, const_apply'] at this
    exact hxf.ne this
  · intro c
    by_cases hc : c = ⊥
    · subst hc; rw [patchBot_bot]
    · rw [patchBot_ne _ _ _ hc]; exact hf.le c
  · intro c
    by_cases hc : c = ⊥
    · subst hc; rw [patchBot_bot]; exact hfg
    · rw [patchBot_ne _ _ _ hc]; exact hg c

variable (φ : (C →o A) ≃o (C →o B))

/-- Order isomorphisms preserve binary greatest lower bounds (stated elementwise). -/
theorem glb_map {f g h : C →o A} (_hfg : f ≤ g) (_hfh : f ≤ h)
    (hglb : ∀ u, u ≤ g → u ≤ h → u ≤ f) :
    ∀ v, v ≤ φ g → v ≤ φ h → v ≤ φ f := by
  intro v hv1 hv2
  have := hglb (φ.symm v) (by simpa using (φ.symm.monotone hv1))
    (by simpa using (φ.symm.monotone hv2))
  simpa using φ.monotone this

theorem lub_map {f g h : C →o A} (_hfg : g ≤ f) (_hfh : h ≤ f)
    (hlub : ∀ u, g ≤ u → h ≤ u → f ≤ u) :
    ∀ v, φ g ≤ v → φ h ≤ v → φ f ≤ v := by
  intro v hv1 hv2
  have := hlub (φ.symm v) (by simpa using (φ.symm.monotone hv1))
    (by simpa using (φ.symm.monotone hv2))
  simpa using φ.monotone this

/-- JM Lemma 4.9, top half: `f ∈ Δ(φ) ⇒ f(⊤) ∈ R(φ)`. -/
theorem lemma49_top {f : C →o A} (hf : f ∈ Delta φ) : (OrderHom.const C) (f ⊤) ∈ Delta φ := by
  obtain ⟨b, hb⟩ := hf
  set a := f ⊤ with ha
  set g : C →o A := (OrderHom.const C) a with hg
  set g1 : C →o A := φ.symm ((OrderHom.const C) ((φ g) ⊤)) with hg1
  have hgg1 : g ≤ g1 := by
    have := φ.symm.monotone (le_const_top (φ g))
    simpa [g1] using this
  have hg1top : f ⊤ ≤ g1 ⊤ := hgg1 ⊤
  set h := patchTop f (g1 ⊤) hg1top with hh
  have hfg : f ≤ g := fun c => f.monotone le_top
  have hfh : f ≤ h := le_patchTop _ _ _
  have hhg1 : h ≤ g1 := by
    intro c
    by_cases hc : c = ⊤
    · subst hc; rw [hh, patchTop_top]
    · rw [hh, patchTop_ne _ _ _ hc]; exact le_trans (f.monotone le_top) (hgg1 c)
  have hglb : ∀ u, u ≤ g → u ≤ h → u ≤ f := by
    intro u hu1 hu2 c
    by_cases hc : c = ⊤
    · subst hc; exact hu1 ⊤
    · have := hu2 c; rwa [hh, patchTop_ne _ _ _ hc] at this
  have hglb' := glb_map φ hfg hfh hglb
  by_cases hgc : φ g = (OrderHom.const C) b
  · exact ⟨b, hgc⟩
  have hbh : φ h = (OrderHom.const C) b := by
    by_contra hne
    have hlt1 : (OrderHom.const C) b < φ h := lt_of_le_of_ne (hb ▸ φ.monotone hfh) (Ne.symm hne)
    have hle2 : (OrderHom.const C) b ≤ φ g := hb ▸ φ.monotone hfg
    have htop : (φ h) ⊤ ≤ (φ g) ⊤ := by
      have := φ.monotone hhg1
      rw [hg1, OrderIso.apply_symm_apply] at this
      exact this ⊤
    obtain ⟨u, hu1, hu2, hu3⟩ := lemma44_top hlt1 hle2 htop
    have := hglb' u hu3 hu2
    rw [hb] at this
    exact (not_le_of_gt hu1) this
  have hhf : h = f := φ.injective (hbh.trans hb.symm)
  have hg1a : g1 ⊤ = a := by
    have := congrArg (fun v : C →o A => v ⊤) hhf
    simp only [hh, patchTop_top] at this
    exact this
  have hg1g : g1 = g :=
    le_antisymm (fun c => le_trans (g1.monotone le_top) (le_of_eq hg1a)) hgg1
  refine ⟨(φ g) ⊤, ?_⟩
  have key : φ g1 = (OrderHom.const C) ((φ g) ⊤) := by rw [hg1, OrderIso.apply_symm_apply]
  rw [hg1g] at key; exact key

/-- JM Lemma 4.9, bottom half: `f ∈ Δ(φ) ⇒ f(⊥) ∈ R(φ)`. -/
theorem lemma49_bot {f : C →o A} (hf : f ∈ Delta φ) : (OrderHom.const C) (f ⊥) ∈ Delta φ := by
  obtain ⟨b, hb⟩ := hf
  set a := f ⊥ with ha
  set g : C →o A := (OrderHom.const C) a with hg
  set g1 : C →o A := φ.symm ((OrderHom.const C) ((φ g) ⊥)) with hg1
  have hg1g : g1 ≤ g := by
    have := φ.symm.monotone (const_bot_le (φ g))
    simpa [g1] using this
  have hg1bot : g1 ⊥ ≤ f ⊥ := hg1g ⊥
  set h := patchBot f (g1 ⊥) hg1bot with hh
  have hgf : g ≤ f := fun c => f.monotone bot_le
  have hhf : h ≤ f := patchBot_le _ _ _
  have hg1h : g1 ≤ h := by
    intro c
    by_cases hc : c = ⊥
    · subst hc; rw [hh, patchBot_bot]
    · rw [hh, patchBot_ne _ _ _ hc]; exact le_trans (hg1g c) (f.monotone bot_le)
  have hlub : ∀ u, g ≤ u → h ≤ u → f ≤ u := by
    intro u hu1 hu2 c
    by_cases hc : c = ⊥
    · subst hc; exact hu1 ⊥
    · have := hu2 c; rwa [hh, patchBot_ne _ _ _ hc] at this
  have hlub' := lub_map φ hgf hhf hlub
  by_cases hgc : φ g = (OrderHom.const C) b
  · exact ⟨b, hgc⟩
  have hbh : φ h = (OrderHom.const C) b := by
    by_contra hne
    have hlt1 : φ h < (OrderHom.const C) b := lt_of_le_of_ne (hb ▸ φ.monotone hhf) hne
    have hle2 : φ g ≤ (OrderHom.const C) b := hb ▸ φ.monotone hgf
    have hbot : (φ g) ⊥ ≤ (φ h) ⊥ := by
      have := φ.monotone hg1h
      rw [hg1, OrderIso.apply_symm_apply] at this
      exact this ⊥
    obtain ⟨u, hu1, hu2, hu3⟩ := lemma44_bot hlt1 hle2 hbot
    have := hlub' u hu3 hu2
    rw [hb] at this
    exact (not_le_of_gt hu1) this
  have hhf' : h = f := φ.injective (hbh.trans hb.symm)
  have hg1a : g1 ⊥ = a := by
    have := congrArg (fun v : C →o A => v ⊥) hhf'
    simp only [hh, patchBot_bot] at this
    exact this
  have hgg1 : g1 = g :=
    le_antisymm hg1g (fun c => le_trans (le_of_eq hg1a.symm) (g1.monotone bot_le))
  refine ⟨(φ g) ⊥, ?_⟩
  have key : φ g1 = (OrderHom.const C) ((φ g) ⊥) := by rw [hg1, OrderIso.apply_symm_apply]
  rw [hgg1] at key; exact key

end basic

end MO497841

-- ===== module Local =====
/-!
# §4 reduction: localisation `[x,y]^C ≅ [x̄,ȳ]^C`, so (★) gives JM's step (1)
-/

namespace MO497841

open Classical

variable {A B C : Type} [PartialOrder A] [PartialOrder B] [PartialOrder C] [BoundedOrder C]


section icc

variable {x y : A}

/-- An interval-valued map viewed as an `A`-valued map. -/
def toA (u : C →o Set.Icc x y) : C →o A := ⟨fun c => (u c : A), fun _ _ h => u.monotone h⟩

/-- An `A`-valued map between `⟨x⟩` and `⟨y⟩` viewed as an interval-valued map. -/
def ofA (v : C →o A) (h1 : (OrderHom.const C) x ≤ v) (h2 : v ≤ (OrderHom.const C) y) : C →o Set.Icc x y :=
  ⟨fun c => ⟨v c, h1 c, h2 c⟩, fun _ _ h => v.monotone h⟩

@[simp] theorem toA_apply (u : C →o Set.Icc x y) (c : C) : toA u c = (u c : A) := rfl

@[simp] theorem ofA_apply (v : C →o A) (h1 : (OrderHom.const C) x ≤ v) (h2 : v ≤ (OrderHom.const C) y) (c : C) :
    ((ofA v h1 h2) c : A) = v c := rfl

theorem toA_ofA (v : C →o A) (h1 : (OrderHom.const C) x ≤ v) (h2 : v ≤ (OrderHom.const C) y) : toA (ofA v h1 h2) = v := by
  ext c; rfl

theorem ofA_toA (u : C →o Set.Icc x y) (h1 h2) : ofA (toA u) h1 h2 = u := by
  ext c; rfl

theorem const_le_toA (u : C →o Set.Icc x y) : (OrderHom.const C) x ≤ toA u := fun c => (u c).2.1

theorem toA_le_const (u : C →o Set.Icc x y) : toA u ≤ (OrderHom.const C) y := fun c => (u c).2.2

theorem toA_le_iff (u u' : C →o Set.Icc x y) : toA u ≤ toA u' ↔ u ≤ u' :=
  ⟨fun h c => h c, fun h c => h c⟩

end icc

/-- The localisation of `φ` to `[⟨x⟩, ⟨y⟩] ≅ [⟨x'⟩, ⟨y'⟩]`. -/
def locIso (φ : (C →o A) ≃o (C →o B)) {x y : A} {x' y' : B} (hx : φ ((OrderHom.const C) x) = (OrderHom.const C) x')
    (hy : φ ((OrderHom.const C) y) = (OrderHom.const C) y') : (C →o Set.Icc x y) ≃o (C →o Set.Icc x' y') where
  toFun u := ofA (φ (toA u)) (by rw [← hx]; exact φ.monotone (const_le_toA u))
    (by rw [← hy]; exact φ.monotone (toA_le_const u))
  invFun w := ofA (φ.symm (toA w))
    (by
      have h := φ.symm.monotone (const_le_toA w)
      rwa [show φ.symm ((OrderHom.const C) x') = (OrderHom.const C) x from φ.symm_apply_eq.2 hx.symm] at h)
    (by
      have h := φ.symm.monotone (toA_le_const w)
      rwa [show φ.symm ((OrderHom.const C) y') = (OrderHom.const C) y from φ.symm_apply_eq.2 hy.symm] at h)
  left_inv u := by
    apply OrderHom.ext; funext c; apply Subtype.ext
    simp [toA_ofA]
  right_inv w := by
    apply OrderHom.ext; funext c; apply Subtype.ext
    simp [toA_ofA]
  map_rel_iff' := by
    intro u u'
    constructor
    · intro h
      rw [← toA_le_iff, ← φ.le_iff_le]
      intro c; exact h c
    · intro h c
      exact (φ.le_iff_le.2 ((toA_le_iff u u').2 h)) c

theorem toA_locIso (φ : (C →o A) ≃o (C →o B)) {x y : A} {x' y' : B} (hx : φ ((OrderHom.const C) x) = (OrderHom.const C) x')
    (hy : φ ((OrderHom.const C) y) = (OrderHom.const C) y') (u : C →o Set.Icc x y) : toA (locIso φ hx hy u) = φ (toA u) :=
  by ext c; rfl

theorem ind_of_mem {E : Type} [PartialOrder E] [BoundedOrder E] {U : UpperSet C} {c : C}
    (h : c ∈ U) : (ind U : C →o E) c = ⊤ := by
  show (if c ∈ U then ⊤ else ⊥) = ⊤
  exact if_pos h

theorem ind_of_not_mem {E : Type} [PartialOrder E] [BoundedOrder E] {U : UpperSet C} {c : C}
    (h : c ∉ U) : (ind U : C →o E) c = ⊥ := by
  show (if c ∈ U then ⊤ else ⊥) = ⊥
  exact if_neg h

/-- §4: (★) for `C` implies JM's step (1) for every `φ`. -/
theorem stepOne_of_star' (hS : Star C) (φ : (C →o A) ≃o (C →o B)) : StepOne φ := by
  intro f hf g hg
  have hxy : f ⊥ ≤ f ⊤ := f.monotone bot_le
  obtain ⟨x', hx⟩ := lemma49_bot φ hf
  obtain ⟨y', hy⟩ := lemma49_top φ hf
  obtain ⟨b, hb⟩ := hf
  by_cases hxy' : f ⊥ = f ⊤
  · have hgx : g = (OrderHom.const C) (f ⊥) := by
      ext c
      rcases hg c with h | h
      · exact h
      · rw [h, hxy']; rfl
    exact ⟨x', hgx ▸ hx⟩
  have : Fact (f ⊥ ≤ f ⊤) := ⟨hxy⟩
  have hx'y' : x' ≤ y' := by
    have h := φ.monotone (const_le_const_iff.2 hxy : (OrderHom.const C) (f ⊥) ≤ (OrderHom.const C) (f ⊤))
    rw [hx, hy] at h
    exact const_le_const_iff.1 h
  have : Fact (x' ≤ y') := ⟨hx'y'⟩
  have hbI : b ∈ Set.Icc x' y' := by
    have h1 := φ.monotone (const_bot_le f)
    have h2 := φ.monotone (le_const_top f)
    rw [hx, hb] at h1; rw [hy, hb] at h2
    exact ⟨h1 ⊥, h2 ⊥⟩
  set ψ := locIso φ hx hy with hψ
  set fI := ofA f (const_bot_le f) (le_const_top f) with hfI
  have hfΔ : fI ∈ Delta ψ := by
    refine ⟨⟨b, hbI⟩, ?_⟩
    apply OrderHom.ext; funext c; apply Subtype.ext
    have := congrArg (fun v : C →o B => v c) (toA_locIso φ hx hy fI)
    simp only [toA_apply] at this
    rw [this, hfI, toA_ofA, hb]
    rfl
  have hbot : fI ⊥ = ⊥ := Subtype.ext rfl
  have htop : fI ⊤ = ⊤ := Subtype.ext rfl
  let U : UpperSet C := ⟨{c | g c = f ⊤}, by
    intro c c' hcc' hc
    simp only [Set.mem_setOf_eq] at hc ⊢
    rcases hg c' with h | h
    · exfalso; apply hxy'
      exact le_antisymm hxy (by rw [← hc, ← h]; exact g.monotone hcc')
    · exact h⟩
  obtain ⟨β, hβ⟩ := hS _ _ ψ fI hfΔ hbot htop U
  have hgU : toA (ind U : C →o Set.Icc (f ⊥) (f ⊤)) = g := by
    ext c
    rw [toA_apply]
    by_cases hc : c ∈ U
    · rw [ind_of_mem hc]; exact hc.symm
    · rw [ind_of_not_mem hc]
      rcases hg c with h | h
      · exact h.symm
      · exact absurd h hc
  refine ⟨(β : B), ?_⟩
  rw [← hgU, ← toA_locIso φ hx hy, ← hψ, hβ]
  rfl

end MO497841

-- ===== module JM2 =====
/-!
# §4 part 2: JM Lemmas 4.6, 4.10 (3) + Case 2, 4.5 and Theorem 3.2 for bounded `C`

`jm'`: if JM's step (1) holds for `φ` and `φ⁻¹`, then `A ≅ B`.
For bounded `C` only comparisons with `⊤` are needed, so JM's Lemma 4.1 is not used.
-/

namespace MO497841

open Classical

variable {A B C : Type} [PartialOrder A] [PartialOrder B] [PartialOrder C] [BoundedOrder C]


/-- `x ≤_φ y` without the order condition: every `{x,y}`-valued monotone map is in `Δ(φ)`. -/
def LeP (φ : (C →o A) ≃o (C →o B)) (x y : A) : Prop :=
  ∀ g : C →o A, (∀ c, g c = x ∨ g c = y) → g ∈ Delta φ

variable (φ : (C →o A) ≃o (C →o B))

theorem LeP.left {x y : A} (h : LeP φ x y) : (OrderHom.const C) x ∈ Delta φ := h _ (fun _ => Or.inl rfl)

theorem LeP.right {x y : A} (h : LeP φ x y) : (OrderHom.const C) y ∈ Delta φ := h _ (fun _ => Or.inr rfl)

/-- `Δ(φ)` is closed under existing greatest lower bounds (uses `⊤ ∈ C`). -/
theorem delta_glb {ι : Type} (gs : ι → C →o A) (hgs : ∀ i, gs i ∈ Delta φ) (f : C →o A)
    (hf1 : ∀ i, f ≤ gs i) (hf2 : ∀ u, (∀ i, u ≤ gs i) → u ≤ f) : f ∈ Delta φ := by
  refine ⟨(φ f) ⊤, le_antisymm (le_const_top _) ?_⟩
  have hv : ∀ i, φ.symm ((OrderHom.const C) ((φ f) ⊤)) ≤ gs i := by
    intro i
    obtain ⟨b, hb⟩ := hgs i
    rw [φ.symm_apply_le, hb]
    intro c
    have := φ.monotone (hf1 i)
    rw [hb] at this
    exact this ⊤
  have := hf2 _ hv
  rwa [φ.symm_apply_le] at this

/-- JM Lemma 4.6 (only comparisons with `⊤`). -/
theorem lemma46 (f : C →o A) (hf : ∀ m, LeP φ (f m) (f ⊤)) : f ∈ Delta φ := by
  let gs : C → C →o A := fun m => ⟨fun c => if c ≤ m then f m else f ⊤, by
    intro c c' hcc'
    by_cases h' : c' ≤ m
    · have h : c ≤ m := le_trans hcc' h'
      simp only [h, h', if_true]; exact le_rfl
    · by_cases h : c ≤ m
      · simp only [h, h', if_true, if_false]; exact f.monotone le_top
      · simp only [h, h', if_false]; exact le_rfl⟩
  have hgs_apply : ∀ m c, gs m c = if c ≤ m then f m else f ⊤ := fun _ _ => rfl
  refine delta_glb φ gs ?_ f ?_ ?_
  · intro m
    apply hf m
    intro c
    rw [hgs_apply]
    by_cases h : c ≤ m
    · left; rw [if_pos h]
    · right; rw [if_neg h]
  · intro m c
    rw [hgs_apply]
    by_cases h : c ≤ m
    · rw [if_pos h]; exact f.monotone h
    · rw [if_neg h]; exact f.monotone le_top
  · intro u hu c
    have := hu c c
    rwa [hgs_apply, if_pos le_rfl] at this

/-- JM Lemma 4.10, statement (3) (needs only `⊤ ∈ C`). -/
theorem statement3 {f g h : C →o A} (hf : f ∈ Delta φ) (m : C) (hhf : h ≤ f) (hhg : h ≤ g)
    (hfg : ∀ k, m ≤ k → f k = g k) (hgh : ∀ k, m ≤ k → g k = h k) :
    ∀ k, m ≤ k → (φ.symm ((OrderHom.const C) ((φ g) ⊤))) k = f k := by
  obtain ⟨b, hb⟩ := hf
  set g1 := φ.symm ((OrderHom.const C) ((φ g) ⊤)) with hg1
  have hgg1 : g ≤ g1 := by
    rw [hg1, φ.le_symm_apply]; exact le_const_top _
  -- h1 = h off ↑m, g1 on ↑m
  let h1 : C →o A := ⟨fun c => if m ≤ c then g1 c else h c, by
    intro c c' hcc'
    by_cases hc : m ≤ c
    · have hc' : m ≤ c' := le_trans hc hcc'
      simp only [hc, hc', if_true]; exact g1.monotone hcc'
    · by_cases hc' : m ≤ c'
      · simp only [hc, hc', if_true, if_false]
        exact le_trans (h.monotone hcc') (by rw [← hgh c' hc']; exact hgg1 c')
      · simp only [hc, hc', if_false]; exact h.monotone hcc'⟩
  have h1_apply : ∀ c, h1 c = if m ≤ c then g1 c else h c := fun _ => rfl
  have hhh1 : h ≤ h1 := by
    intro c; rw [h1_apply]
    by_cases hc : m ≤ c
    · rw [if_pos hc, ← hgh c hc]; exact hgg1 c
    · rw [if_neg hc]
  have hh1g1 : h1 ≤ g1 := by
    intro c; rw [h1_apply]
    by_cases hc : m ≤ c
    · rw [if_pos hc]
    · rw [if_neg hc]; exact le_trans (hhg c) (hgg1 c)
  -- g ∧ h1 = h
  have hglb : ∀ u, u ≤ g → u ≤ h1 → u ≤ h := by
    intro u hu1 hu2 c
    by_cases hc : m ≤ c
    · rw [← hgh c hc]; exact hu1 c
    · have := hu2 c; rwa [h1_apply, if_neg hc] at this
  -- h2 = φ⁻¹ (h̄ patched at ⊤ with h̄1(⊤))
  have hle : (φ h) ⊤ ≤ (φ h1) ⊤ := φ.monotone hhh1 ⊤
  set h2 := φ.symm (patchTop (φ h) ((φ h1) ⊤) hle) with hh2
  have hhh2 : h ≤ h2 := by rw [hh2, φ.le_symm_apply]; exact le_patchTop _ _ _
  have hh2g : h2 ≤ g := by
    rw [hh2, φ.symm_apply_le]
    intro c
    by_cases hc : c = ⊤
    · subst hc; rw [patchTop_top]
      have := φ.monotone hh1g1
      rw [hg1, OrderIso.apply_symm_apply] at this
      exact this ⊤
    · rw [patchTop_ne _ _ _ hc]; exact φ.monotone hhg c
  have hh2h1 : h2 ≤ h1 := by
    rw [hh2, φ.symm_apply_le]
    intro c
    by_cases hc : c = ⊤
    · subst hc; rw [patchTop_top]
    · rw [patchTop_ne _ _ _ hc]; exact φ.monotone hhh1 c
  have hh2h : h2 = h := le_antisymm (hglb _ hh2g hh2h1) hhh2
  have htop : (φ h1) ⊤ = (φ h) ⊤ := by
    have := congrArg (fun v : C →o A => (φ v) ⊤) hh2h
    simp only [hh2, OrderIso.apply_symm_apply, patchTop_top] at this
    exact this
  have hh1f : h1 ≤ f := by
    rw [← φ.le_iff_le, hb]
    intro c
    calc (φ h1) c ≤ (φ h1) ⊤ := (φ h1).monotone le_top
      _ = (φ h) ⊤ := htop
      _ ≤ (φ f) ⊤ := φ.monotone hhf ⊤
      _ = b := by rw [hb]; rfl
  intro k hk
  apply le_antisymm
  · have := hh1f k; rwa [h1_apply, if_pos hk] at this
  · rw [hfg k hk]; exact hgg1 k

/-- JM Lemma 4.10 Case 2 + step (1): `f ∈ Δ(φ) ⇒ f(m) ≤_φ f(⊤)` for every `m`. -/
theorem lemma410 (h1 : StepOne φ) {f : C →o A} (hf : f ∈ Delta φ) (m : C) :
    LeP φ (f m) (f ⊤) := by
  -- g = f(m) off ↑m, f on ↑m ;  h = f(⊥) off ↑m, f on ↑m
  let g : C →o A := ⟨fun c => if m ≤ c then f c else f m, by
    intro c c' hcc'
    by_cases hc : m ≤ c
    · have hc' : m ≤ c' := le_trans hc hcc'
      simp only [hc, hc', if_true]; exact f.monotone hcc'
    · by_cases hc' : m ≤ c'
      · simp only [hc, hc', if_true, if_false]; exact f.monotone hc'
      · simp only [hc, hc', if_false]; exact le_rfl⟩
  let h : C →o A := ⟨fun c => if m ≤ c then f c else f ⊥, by
    intro c c' hcc'
    by_cases hc : m ≤ c
    · have hc' : m ≤ c' := le_trans hc hcc'
      simp only [hc, hc', if_true]; exact f.monotone hcc'
    · by_cases hc' : m ≤ c'
      · simp only [hc, hc', if_true, if_false]; exact f.monotone bot_le
      · simp only [hc, hc', if_false]; exact le_rfl⟩
  have g_apply : ∀ c, g c = if m ≤ c then f c else f m := fun _ => rfl
  have h_apply : ∀ c, h c = if m ≤ c then f c else f ⊥ := fun _ => rfl
  have hhf : h ≤ f := by
    intro c; rw [h_apply]
    by_cases hc : m ≤ c
    · rw [if_pos hc]
    · rw [if_neg hc]; exact f.monotone bot_le
  have hhg : h ≤ g := by
    intro c; rw [h_apply, g_apply]
    by_cases hc : m ≤ c
    · rw [if_pos hc, if_pos hc]
    · rw [if_neg hc, if_neg hc]; exact f.monotone bot_le
  have hfg : ∀ k, m ≤ k → f k = g k := fun k hk => by rw [g_apply, if_pos hk]
  have hgh : ∀ k, m ≤ k → g k = h k := fun k hk => by rw [g_apply, h_apply, if_pos hk, if_pos hk]
  have key := statement3 φ hf m hhf hhg hfg hgh
  set g1 := φ.symm ((OrderHom.const C) ((φ g) ⊤)) with hg1
  have hg1Δ : g1 ∈ Delta φ := ⟨(φ g) ⊤, by rw [hg1, OrderIso.apply_symm_apply]⟩
  have hgg1 : g ≤ g1 := by rw [hg1, φ.le_symm_apply]; exact le_const_top _
  have hg1m : g1 m = f m := key m le_rfl
  have hg1top : g1 ⊤ = f ⊤ := key ⊤ le_top
  have hg1bot : g1 ⊥ = f m := by
    apply le_antisymm
    · rw [← hg1m]; exact g1.monotone bot_le
    · have := hgg1 ⊥
      rw [g_apply] at this
      by_cases hb : m ≤ ⊥
      · rw [if_pos hb] at this
        have hm : m = ⊥ := le_bot_iff.1 hb
        rw [hm]; exact this
      · rw [if_neg hb] at this; exact this
  intro g' hg'
  apply h1 g1 hg1Δ g'
  intro c
  rw [hg1bot, hg1top]
  exact hg' c

/-- JM Lemma 4.5 (one direction of (φ,2)), with the cofinal filter `{⊤}`. -/
theorem lemma45 {x y : A} {x' y' : B} (hxy : x ≤ y) (hP : LeP φ x y) (hx : φ ((OrderHom.const C) x) = (OrderHom.const C) x')
    (hy : φ ((OrderHom.const C) y) = (OrderHom.const C) y') : LeP φ.symm x' y' := by
  intro h' hh'
  by_contra hnot
  set f := φ.symm h' with hfdef
  have hφf : φ f = h' := by rw [hfdef, OrderIso.apply_symm_apply]
  have hx'y' : x' ≤ y' := by
    have := φ.monotone (const_le_const_iff.2 hxy : (OrderHom.const C) x ≤ (OrderHom.const C) y)
    rw [hx, hy] at this; exact const_le_const_iff.1 this
  have hlo : (OrderHom.const C) x' ≤ φ f := by
    intro c; rw [hφf]
    rcases hh' c with h | h
    · rw [h]; exact le_rfl
    · rw [h]; exact hx'y'
  have hhi : φ f ≤ (OrderHom.const C) y' := by
    intro c; rw [hφf]
    rcases hh' c with h | h
    · rw [h]; exact hx'y'
    · rw [h]; exact le_rfl
  have hxf : (OrderHom.const C) x ≤ f := by rw [← φ.le_iff_le, hx]; exact hlo
  have hfy : f ≤ (OrderHom.const C) y := by rw [← φ.le_iff_le, hy]; exact hhi
  set g : C →o A := (OrderHom.const C) (f ⊤) with hg
  have hfg : f ≤ g := le_const_top f
  have hfneg : f ≠ g := by
    intro h
    apply hnot
    refine ⟨f ⊤, ?_⟩
    show φ.symm h' = (OrderHom.const C) (f ⊤)
    rw [← hfdef]; exact h
  have hφfg : φ f < φ g := φ.lt_iff_lt.2 (lt_of_le_of_ne hfg hfneg)
  obtain ⟨p, hp⟩ : ∃ p, (φ f) p < (φ g) p := by
    by_contra hcon
    push_neg at hcon
    exact hφfg.ne (OrderHom.ext _ _ (funext fun c => eq_of_le_of_not_lt (hφfg.le c) (hcon c)))
  have hgy : g ≤ (OrderHom.const C) y := fun c => hfy ⊤
  have hφgy : φ g ≤ (OrderHom.const C) y' := by rw [← hy]; exact φ.monotone hgy
  have hfp : (φ f) p = x' := by
    rcases hh' p with h | h
    · rw [hφf]; exact h
    · exfalso
      have h1 : (φ f) p = y' := by rw [hφf]; exact h
      have := lt_of_lt_of_le hp (hφgy p)
      rw [h1] at this
      exact lt_irrefl _ this
  -- the {x,y}-valued map hfun = x off ⊤, y at ⊤
  have hxy' : ((OrderHom.const C) x) ⊤ ≤ y := hxy
  set hfun := patchTop ((OrderHom.const C) x) y hxy' with hhfun
  have hfunΔ : hfun ∈ Delta φ := by
    apply hP
    intro c
    by_cases hc : c = ⊤
    · right; rw [hc, hhfun, patchTop_top]
    · left; rw [hhfun, patchTop_ne _ _ _ hc]; rfl
  obtain ⟨u, hu⟩ := hfunΔ
  -- m = x off ⊤, f(⊤) at ⊤ is the meet of g and hfun
  have hxft : ((OrderHom.const C) x) ⊤ ≤ f ⊤ := hxf ⊤
  set mm := patchTop ((OrderHom.const C) x) (f ⊤) hxft with hmm
  have hmg : mm ≤ g := by
    intro c
    by_cases hc : c = ⊤
    · subst hc; rw [hmm, patchTop_top]; rfl
    · rw [hmm, patchTop_ne _ _ _ hc]; exact hxft
  have hmh : mm ≤ hfun := by
    intro c
    by_cases hc : c = ⊤
    · subst hc; rw [hmm, hhfun, patchTop_top, patchTop_top]; exact hfy ⊤
    · rw [hmm, hhfun, patchTop_ne _ _ _ hc, patchTop_ne _ _ _ hc]
  have hglb : ∀ w, w ≤ g → w ≤ hfun → w ≤ mm := by
    intro w hw1 hw2 c
    by_cases hc : c = ⊤
    · subst hc; rw [hmm, patchTop_top]; exact hw1 ⊤
    · have := hw2 c
      rw [hhfun, patchTop_ne _ _ _ hc] at this
      rw [hmm, patchTop_ne _ _ _ hc]; exact this
  have hglb' := glb_map φ hmg hmh hglb
  rw [hu] at hglb'
  have hmf : mm ≤ f := by
    intro c
    by_cases hc : c = ⊤
    · subst hc; rw [hmm, patchTop_top]
    · rw [hmm, patchTop_ne _ _ _ hc]; exact hxf c
  have hxm : (OrderHom.const C) x ≤ mm := le_patchTop _ _ _
  have hmp : (φ mm) p = x' := by
    apply le_antisymm
    · rw [← hfp]; exact φ.monotone hmf p
    · have := φ.monotone hxm; rw [hx] at this; exact this p
  have hxu : x' ≤ u := by
    have := φ.monotone (le_patchTop ((OrderHom.const C) x) y hxy'); rw [hx, ← hhfun, hu] at this; exact this ⊥
  -- x' is a maximal lower bound of (φ g) p and u
  have hmax : ∀ v, x' ≤ v → v ≤ (φ g) p → v ≤ u → v = x' := by
    intro v hxv hvg hvu
    let w : C →o B := ⟨fun r => if p ≤ r then v else x', by
      intro r r' hrr'
      by_cases hr : p ≤ r
      · have hr' : p ≤ r' := le_trans hr hrr'
        simp only [hr, hr', if_true]; exact le_rfl
      · by_cases hr' : p ≤ r'
        · simp only [hr, hr', if_true, if_false]; exact hxv
        · simp only [hr, hr', if_false]; exact le_rfl⟩
    have w_apply : ∀ r, w r = if p ≤ r then v else x' := fun _ => rfl
    have hwg : w ≤ φ g := by
      intro r; rw [w_apply]
      by_cases hr : p ≤ r
      · rw [if_pos hr]; exact le_trans hvg ((φ g).monotone hr)
      · rw [if_neg hr]
        have := φ.monotone (le_trans hxf hfg); rw [hx] at this; exact this r
    have hwu : w ≤ (OrderHom.const C) u := by
      intro r; rw [w_apply]
      by_cases hr : p ≤ r
      · rw [if_pos hr]; exact hvu
      · rw [if_neg hr]; exact hxu
    have := hglb' w hwg hwu p
    rw [w_apply, if_pos le_rfl, hmp] at this
    exact le_antisymm this hxv
  -- contradiction with Lemma 4.4
  set g1 := φ.symm ((OrderHom.const C) ((φ g) p)) with hg1
  have hxg1 : (OrderHom.const C) x < g1 := by
    rw [hg1, φ.lt_symm_apply, hx]
    refine lt_of_le_of_ne (const_le_const_iff.2 (hfp ▸ hp.le)) ?_
    intro h
    have := const_injective h
    rw [← hfp] at this
    exact hp.ne this
  have hxh : (OrderHom.const C) x ≤ hfun := le_patchTop _ _ _
  have hg1h : g1 ⊤ ≤ hfun ⊤ := by
    rw [hhfun, patchTop_top]
    have : g1 ≤ (OrderHom.const C) y := by
      rw [hg1, φ.symm_apply_le, hy]; exact const_le_const_iff.2 (hφgy p)
    exact this ⊤
  obtain ⟨w, hw1, hw2, hw3⟩ := lemma44_top hxg1 hxh hg1h
  have hw1' : (OrderHom.const C) x' < φ w := by rw [← hx]; exact φ.lt_iff_lt.2 hw1
  have hw2' : φ w ≤ (OrderHom.const C) ((φ g) p) := by
    have := φ.monotone hw2; rwa [hg1, OrderIso.apply_symm_apply] at this
  have hw3' : φ w ≤ (OrderHom.const C) u := by have := φ.monotone hw3; rwa [hu] at this
  obtain ⟨r, hr⟩ : ∃ r, (φ w) r ≠ x' := by
    by_contra hcon
    push_neg at hcon
    exact hw1'.ne (OrderHom.ext _ _ (funext fun r => (hcon r).symm))
  exact hr (hmax _ (hw1'.le r) (hw2' r) (hw3' r))

end MO497841

-- ===== module JM3 =====
/-!
# §4 part 3: JM Theorem 3.2 for bounded `C`

`jm'`: step (1) for `φ` and for `φ⁻¹` gives `A ≅ B`. The map sends `a` to the constant value of
`φ(f_a)`, where `f_a(m) = ĝ(m)` for `g = φ⟨a⟩` and `ĝ` the `φ⁻¹`-transport of constants.
-/

namespace MO497841

open Classical

variable {A B C : Type} [PartialOrder A] [PartialOrder B] [PartialOrder C] [BoundedOrder C]


section transfer

variable (φ : (C →o A) ≃o (C →o B))

theorem const_mem_delta_symm (a : A) : φ ((OrderHom.const C) a) ∈ Delta φ.symm := ⟨a, by simp⟩

/-- `f_a(m)` = the value of the constant `φ⁻¹⟨φ⟨a⟩(m)⟩` (read off at `⊤`). -/
noncomputable def fA (a : A) : C →o A :=
  ⟨fun m => (φ.symm ((OrderHom.const C) ((φ ((OrderHom.const C) a)) m))) ⊤, by
    intro m m' h
    exact φ.symm.monotone (const_le_const_iff.2 ((φ ((OrderHom.const C) a)).monotone h)) ⊤⟩

theorem fA_apply (a : A) (m : C) : fA φ a m = (φ.symm ((OrderHom.const C) ((φ ((OrderHom.const C) a)) m))) ⊤ := rfl

/-- The transfer map `A → B`. -/
noncomputable def psi (a : A) : B := (φ (fA φ a)) ⊤

variable (h2 : StepOne φ.symm)
include h2

theorem fA_const (a : A) (m : C) : φ.symm ((OrderHom.const C) ((φ ((OrderHom.const C) a)) m)) = (OrderHom.const C) (fA φ a m) := by
  obtain ⟨a', ha'⟩ := (lemma410 φ.symm h2 (const_mem_delta_symm φ a) m).left
  rw [fA_apply, ha']
  rfl

theorem fA_mem (a : A) : fA φ a ∈ Delta φ := by
  apply lemma46
  intro m
  have hP := lemma410 φ.symm h2 (const_mem_delta_symm φ a) m
  have := lemma45 φ.symm ((φ ((OrderHom.const C) a)).monotone le_top) hP (fA_const φ h2 a m)
    (fA_const φ h2 a ⊤)
  simpa using this

theorem psi_spec (a : A) : φ (fA φ a) = (OrderHom.const C) (psi φ a) := by
  obtain ⟨b, hb⟩ := fA_mem φ h2 a
  rw [psi, hb]; rfl

theorem psi_mono : Monotone (psi φ) := by
  intro a a' h
  have h1 : fA φ a ≤ fA φ a' := by
    intro m
    rw [fA_apply, fA_apply]
    exact φ.symm.monotone (const_le_const_iff.2 (φ.monotone (const_le_const_iff.2 h) m)) ⊤
  exact φ.monotone h1 ⊤

end transfer

theorem psi_symm_psi (φ : (C →o A) ≃o (C →o B)) (_h1 : StepOne φ) (h2 : StepOne φ.symm)
    (h1' : StepOne φ.symm.symm) (a : A) : psi φ.symm (psi φ a) = a := by
  set b := psi φ a with hb
  have hspec := psi_spec φ h2 a
  -- φ⁻¹⟨b⟩ = f_a
  have hinv : φ.symm ((OrderHom.const C) b) = fA φ a := by rw [← hspec, OrderIso.symm_apply_apply]
  -- f'_b = φ⟨a⟩
  have hf' : fA φ.symm b = φ ((OrderHom.const C) a) := by
    ext m
    rw [fA_apply, hinv, OrderIso.symm_symm]
    have := fA_const φ h2 a m
    rw [φ.symm_apply_eq] at this
    rw [← this]
    rfl
  have := psi_spec φ.symm h1' b
  rw [hf', OrderIso.symm_apply_apply] at this
  exact (const_injective this).symm

/-- JM Theorem 3.2 (bounded `C`): step (1) for `φ` and `φ⁻¹` implies `A ≅ B`. -/
theorem jm' (φ : (C →o A) ≃o (C →o B)) (h1 : StepOne φ) (h2 : StepOne φ.symm) :
    Nonempty (A ≃o B) := by
  have h1' : StepOne φ.symm.symm := by simpa using h1
  refine ⟨⟨⟨psi φ, psi φ.symm, ?_, ?_⟩, ?_⟩⟩
  · intro a; exact psi_symm_psi φ h1 h2 h1' a
  · intro b
    have h2' : StepOne φ.symm.symm.symm := by simpa using h2
    have := psi_symm_psi φ.symm h2 h1' h2' b
    simpa using this
  · intro a a'
    constructor
    · intro h
      have := psi_mono φ.symm h1' (show psi φ a ≤ psi φ a' from h)
      rwa [psi_symm_psi φ h1 h2 h1', psi_symm_psi φ h1 h2 h1'] at this
    · intro h; exact psi_mono φ h2 h

end MO497841

-- ===== module DM =====
/-!
# §5 part 1: (★) for posets from (★) for bounded lattices, via the MacNeille completion

`A^C` sits join- and meet-densely in `DM(A)^C` (a complete lattice), so `φ : A^C ≅ B^C` extends to
`Φ : DM(A)^C ≅ DM(B)^C` with `Φ ∘ ι = ι ∘ φ` (`extIso`). Constants and indicators are preserved.
-/

namespace MO497841

open Classical

/-- (★) for bounded lattices. -/
def StarLat (C : Type) [PartialOrder C] [BoundedOrder C] : Prop :=
  ∀ (A B : Type) [Lattice A] [BoundedOrder A] [Lattice B] [BoundedOrder B]
    (φ : (C →o A) ≃o (C →o B)) (f : C →o A), f ∈ Delta φ → f ⊥ = ⊥ → f ⊤ = ⊤ →
    ∀ U : UpperSet C, (ind U : C →o A) ∈ Delta φ

section ext

/-- A join- and meet-dense order embedding into a complete lattice. -/
structure DenseEmb (P L : Type) [PartialOrder P] [CompleteLattice L] where
  ι : P ↪o L
  jd : ∀ m x : L, (∀ p, ι p ≤ m → ι p ≤ x) → m ≤ x
  md : ∀ m x : L, (∀ p, m ≤ ι p → x ≤ ι p) → x ≤ m

variable {P P' L L' : Type} [PartialOrder P] [PartialOrder P'] [CompleteLattice L]
  [CompleteLattice L']

/-- The extension of `φ` along dense embeddings. -/
noncomputable def extFun (e : DenseEmb P L) (e' : DenseEmb P' L') (φ : P ≃o P') (x : L) : L' :=
  sSup {y | ∃ p, e.ι p ≤ x ∧ y = e'.ι (φ p)}

variable (e : DenseEmb P L) (e' : DenseEmb P' L') (φ : P ≃o P')

theorem le_extFun_iff (p : P) (x : L) : e'.ι (φ p) ≤ extFun e e' φ x ↔ e.ι p ≤ x := by
  constructor
  · intro h
    apply e.md x (e.ι p)
    intro r hr
    have hle : extFun e e' φ x ≤ e'.ι (φ r) := by
      apply sSup_le
      rintro y ⟨q, hq, rfl⟩
      have : q ≤ r := e.ι.le_iff_le.1 (le_trans hq hr)
      exact e'.ι.le_iff_le.2 (φ.le_iff_le.2 this)
    have := le_trans h hle
    exact e.ι.le_iff_le.2 (φ.le_iff_le.1 (e'.ι.le_iff_le.1 this))
  · intro h
    exact le_sSup ⟨p, h, rfl⟩

theorem extFun_mono : Monotone (extFun e e' φ) := by
  intro x x' h
  apply sSup_le_sSup
  rintro y ⟨p, hp, rfl⟩
  exact ⟨p, le_trans hp h, rfl⟩

theorem extFun_ι (p : P) : extFun e e' φ (e.ι p) = e'.ι (φ p) := by
  apply le_antisymm
  · apply sSup_le
    rintro y ⟨q, hq, rfl⟩
    exact e'.ι.le_iff_le.2 (φ.le_iff_le.2 (e.ι.le_iff_le.1 hq))
  · exact le_sSup ⟨p, le_rfl, rfl⟩

theorem extFun_symm_extFun (x : L) : extFun e' e φ.symm (extFun e e' φ x) = x := by
  apply le_antisymm
  · apply sSup_le
    rintro y ⟨p', hp', rfl⟩
    have h : e'.ι (φ (φ.symm p')) ≤ extFun e e' φ x := by simpa using hp'
    exact (le_extFun_iff e e' φ _ x).1 h
  · apply e.jd
    intro p hp
    have h := (le_extFun_iff e e' φ p x).2 hp
    exact le_sSup ⟨φ p, h, by simp⟩

/-- The extension as an order isomorphism. -/
noncomputable def extIso : L ≃o L' where
  toFun := extFun e e' φ
  invFun := extFun e' e φ.symm
  left_inv x := extFun_symm_extFun e e' φ x
  right_inv y := by
    have := extFun_symm_extFun e' e φ.symm y
    simpa using this
  map_rel_iff' := by
    intro x x'
    constructor
    · intro h
      have := extFun_mono e' e φ.symm (show extFun e e' φ x ≤ extFun e e' φ x' from h)
      rwa [extFun_symm_extFun, extFun_symm_extFun] at this
    · intro h; exact extFun_mono e e' φ h

theorem extIso_ι (p : P) : extIso e e' φ (e.ι p) = e'.ι (φ p) := extFun_ι e e' φ p

end ext

section dm

open DedekindCut

variable {A C : Type} [PartialOrder A] [BoundedOrder A] [PartialOrder C] [BoundedOrder C]

theorem bot_mem_left (c : DedekindCut A) : (⊥ : A) ∈ c.left := by
  rw [← lowerBounds_right]; exact fun _ _ => bot_le

theorem top_mem_right (c : DedekindCut A) : (⊤ : A) ∈ c.right := by
  rw [← upperBounds_left]; exact fun _ _ => le_top

theorem principal_bot : principal (⊥ : A) = ⊥ :=
  le_antisymm (principal_le_iff.2 (bot_mem_left _)) bot_le

theorem principal_top : principal (⊤ : A) = ⊤ :=
  le_antisymm le_top (le_principal_iff.2 (top_mem_right _))

/-- `a` on `↑c`, `⊥` elsewhere. -/
noncomputable def upAt (c : C) (a : A) : C →o A :=
  ⟨fun d => if c ≤ d then a else ⊥, by
    intro d d' h
    by_cases hd : c ≤ d
    · have hd' : c ≤ d' := le_trans hd h
      simp only [hd, hd', if_true]; exact le_rfl
    · by_cases hd' : c ≤ d'
      · simp only [hd, hd', if_true, if_false]; exact bot_le
      · simp only [hd, hd', if_false]; exact le_rfl⟩

theorem upAt_apply (c : C) (a : A) (d : C) : upAt c a d = if c ≤ d then a else ⊥ := rfl

/-- `a` on `↓c`, `⊤` elsewhere. -/
noncomputable def downAt (c : C) (a : A) : C →o A :=
  ⟨fun d => if d ≤ c then a else ⊤, by
    intro d d' h
    by_cases hd' : d' ≤ c
    · have hd : d ≤ c := le_trans h hd'
      simp only [hd, hd', if_true]; exact le_rfl
    · by_cases hd : d ≤ c
      · simp only [hd, hd', if_true, if_false]; exact le_top
      · simp only [hd, hd', if_false]; exact le_rfl⟩

theorem downAt_apply (c : C) (a : A) (d : C) : downAt c a d = if d ≤ c then a else ⊤ := rfl

/-- Pointwise principal embedding `A^C → DM(A)^C`. -/
def iotaC (k : C →o A) : C →o DedekindCut A :=
  ⟨fun c => principal (k c), fun _ _ h => principal_le_principal.2 (k.monotone h)⟩

theorem iotaC_apply (k : C →o A) (c : C) : iotaC k c = principal (k c) := rfl

def iotaCEmb : (C →o A) ↪o (C →o DedekindCut A) where
  toFun := iotaC
  inj' := by
    intro k k' h
    ext c
    have := congrArg (fun v : C →o DedekindCut A => v c) h
    simpa [iotaC_apply] using this
  map_rel_iff' := by
    intro k k'
    constructor
    · intro h c; exact principal_le_principal.1 (h c)
    · intro h c; exact principal_le_principal.2 (h c)

/-- `A^C` is join- and meet-dense in `DM(A)^C`. -/
noncomputable def denseC : DenseEmb (C →o A) (C →o DedekindCut A) where
  ι := iotaCEmb
  jd := by
    intro m x h c
    show m c ≤ x c
    rw [← Concept.extent_subset_extent_iff]
    intro a ha
    have hpa : principal a ≤ m c := principal_le_iff.2 ha
    have hk : iotaC (upAt c a) ≤ m := by
      intro d
      rw [iotaC_apply, upAt_apply]
      by_cases hd : c ≤ d
      · rw [if_pos hd]; exact le_trans hpa (m.monotone hd)
      · rw [if_neg hd, principal_bot]; exact bot_le
    have := h (upAt c a) hk c
    change principal (upAt c a c) ≤ x c at this
    rw [upAt_apply, if_pos le_rfl] at this
    exact principal_le_iff.1 this
  md := by
    intro m x h c
    show x c ≤ m c
    rw [← Concept.intent_subset_intent_iff]
    intro a ha
    have hpa : m c ≤ principal a := le_principal_iff.2 ha
    have hk : m ≤ iotaC (downAt c a) := by
      intro d
      rw [iotaC_apply, downAt_apply]
      by_cases hd : d ≤ c
      · rw [if_pos hd]; exact le_trans (m.monotone hd) hpa
      · rw [if_neg hd, principal_top]; exact le_top
    have := h (downAt c a) hk c
    change x c ≤ principal (downAt c a c) at this
    rw [downAt_apply, if_pos le_rfl] at this
    exact le_principal_iff.1 this

end dm

/-- §5 part 1: (★) for bounded lattices implies (★) for bounded posets. -/
theorem star_of_starLat (C : Type) [PartialOrder C] [BoundedOrder C] (h : StarLat C) :
    Star C := by
  intro A B _ _ _ _ φ f hf hbot htop U
  set Φ := extIso (denseC (A := A) (C := C)) (denseC (A := B) (C := C)) φ with hΦdef
  have hΦ : ∀ k, Φ (iotaC k) = iotaC (φ k) := fun k => extIso_ι _ _ φ k
  obtain ⟨b, hb⟩ := hf
  have hF : iotaC f ∈ Delta Φ := by
    refine ⟨DedekindCut.principal b, ?_⟩
    rw [hΦ, hb]; rfl
  have hF0 : iotaC f ⊥ = ⊥ := by rw [iotaC_apply, hbot, principal_bot]
  have hF1 : iotaC f ⊤ = ⊤ := by rw [iotaC_apply, htop, principal_top]
  obtain ⟨m, hm⟩ := h _ _ Φ (iotaC f) hF hF0 hF1 U
  have hind : (ind U : C →o DedekindCut A) = iotaC (ind U) := by
    ext1; funext c
    rw [iotaC_apply]
    by_cases hc : c ∈ U
    · rw [ind_of_mem hc, ind_of_mem hc, principal_top]
    · rw [ind_of_not_mem hc, ind_of_not_mem hc, principal_bot]
  rw [hind, hΦ] at hm
  refine ⟨(φ (ind U)) ⊥, ?_⟩
  ext1; funext c
  have h1 := congrArg (fun v : C →o DedekindCut B => v c) hm
  have h2 := congrArg (fun v : C →o DedekindCut B => v ⊥) hm
  simp only [iotaC_apply] at h1 h2
  exact DedekindCut.principal_inj.1 (h1.trans h2.symm)

end MO497841

-- ===== module Neut =====
/-!
# §5 part 2: (★) for bounded lattices from (★) for bounded distributive lattices

`IsN a`: `a` distributes over `⊓` and `⊔` from both sides and is cancellative
(`x ⊓ a = y ⊓ a`, `x ⊔ a = y ⊔ a` ⇒ `x = y`). These elements form a bounded distributive
sublattice `NSub L`, lattice isomorphisms preserve them, and `IsN k ↔ ∀ c, IsN (k c)` in `L^C`.
-/

namespace MO497841

open Classical

section isN

variable {L : Type} [Lattice L]

def IsN (a : L) : Prop :=
  (∀ x y : L, a ⊔ (x ⊓ y) = (a ⊔ x) ⊓ (a ⊔ y)) ∧
  (∀ x y : L, a ⊓ (x ⊔ y) = (a ⊓ x) ⊔ (a ⊓ y)) ∧
  (∀ x y : L, x ⊓ a = y ⊓ a → x ⊔ a = y ⊔ a → x = y)

theorem isN_bot [OrderBot L] : IsN (⊥ : L) :=
  ⟨fun x y => by simp, fun x y => by simp, fun x y _ h2 => by simpa using h2⟩

theorem isN_top [OrderTop L] : IsN (⊤ : L) :=
  ⟨fun x y => by simp, fun x y => by simp, fun x y h1 _ => by simpa using h1⟩

theorem isN_inf {a b : L} (ha : IsN a) (hb : IsN b) : IsN (a ⊓ b) := by
  set n := a ⊓ b with hn
  have hna : n ≤ a := inf_le_left
  have e2 : ∀ x, a ⊓ (n ⊔ x) = a ⊓ (b ⊔ x) := by
    intro x
    rw [ha.2.1, ha.2.1, inf_eq_right.2 hna, hn]
  -- (i) for n
  have hi : ∀ x y : L, n ⊔ (x ⊓ y) = (n ⊔ x) ⊓ (n ⊔ y) := by
    intro x y
    apply ha.2.2
    · have e1 : (n ⊔ (x ⊓ y)) ⊓ a = n ⊔ (a ⊓ (x ⊓ y)) := by
        rw [inf_comm, ha.2.1, inf_eq_right.2 hna]
      have e3 : ((n ⊔ x) ⊓ (n ⊔ y)) ⊓ a = n ⊔ (a ⊓ (x ⊓ y)) := by
        calc ((n ⊔ x) ⊓ (n ⊔ y)) ⊓ a = (a ⊓ (n ⊔ x)) ⊓ (a ⊓ (n ⊔ y)) := by
              rw [inf_comm, inf_inf_distrib_left]
          _ = (a ⊓ (b ⊔ x)) ⊓ (a ⊓ (b ⊔ y)) := by rw [e2, e2]
          _ = a ⊓ ((b ⊔ x) ⊓ (b ⊔ y)) := (inf_inf_distrib_left _ _ _).symm
          _ = a ⊓ (b ⊔ (x ⊓ y)) := by rw [hb.1]
          _ = n ⊔ (a ⊓ (x ⊓ y)) := by rw [ha.2.1]
      rw [e1, e3]
    · have e1 : (n ⊔ (x ⊓ y)) ⊔ a = a ⊔ (x ⊓ y) := by
        rw [sup_comm, ← sup_assoc, sup_eq_left.2 hna]
      have e3 : ((n ⊔ x) ⊓ (n ⊔ y)) ⊔ a = a ⊔ (x ⊓ y) := by
        rw [sup_comm, ha.1, ← sup_assoc, ← sup_assoc, sup_eq_left.2 hna, ha.1]
      rw [e1, e3]
  refine ⟨hi, ?_, ?_⟩
  · -- (ii) for n
    intro x y
    rw [hn, inf_assoc, hb.2.1, ha.2.1, ← inf_assoc, ← inf_assoc]
  · -- (iii) for n
    intro x y H1 H2
    have hxa : x ⊔ a = y ⊔ a := by
      rw [← sup_eq_right.2 hna, ← sup_assoc, ← sup_assoc, H2]
    set u := x ⊓ a with hu
    set v := y ⊓ a with hv
    have hua : u ≤ a := inf_le_right
    have hva : v ≤ a := inf_le_right
    have h2a : u ⊓ b = v ⊓ b := by
      rw [hu, hv, inf_assoc, inf_assoc, ← hn, H1]
    have h2b : u ⊔ n = v ⊔ n := by
      rw [sup_comm, sup_comm v, hi, hi, sup_eq_right.2 hna, sup_comm n x, sup_comm n y, H2]
    have h2c : u ⊔ b = v ⊔ b := by
      have key : ∀ w, w ≤ a → (w ⊔ b) ⊓ a = w ⊔ n := fun w hw => by
        rw [inf_comm, ha.2.1, inf_eq_right.2 hw, hn]
      have key2 : ∀ w, w ≤ a → (w ⊔ b) ⊔ a = a ⊔ b := fun w hw => by
        rw [sup_assoc, sup_comm b a, ← sup_assoc, sup_eq_right.2 hw]
      apply ha.2.2
      · rw [key u hua, key v hva, h2b]
      · rw [key2 u hua, key2 v hva]
    have huv : u = v := hb.2.2 u v h2a h2c
    exact ha.2.2 x y (by rw [← hu, ← hv, huv]) hxa

theorem isN_toDual {a : L} : IsN (OrderDual.toDual a) ↔ IsN a := by
  constructor
  · intro h
    exact ⟨fun x y => h.2.1 (OrderDual.toDual x) (OrderDual.toDual y),
      fun x y => h.1 (OrderDual.toDual x) (OrderDual.toDual y),
      fun x y h1 h2 => h.2.2 (OrderDual.toDual x) (OrderDual.toDual y) h2 h1⟩
  · intro h
    exact ⟨fun x y => h.2.1 (OrderDual.ofDual x) (OrderDual.ofDual y),
      fun x y => h.1 (OrderDual.ofDual x) (OrderDual.ofDual y),
      fun x y h1 h2 => h.2.2 (OrderDual.ofDual x) (OrderDual.ofDual y) h2 h1⟩

theorem isN_sup {a b : L} (ha : IsN a) (hb : IsN b) : IsN (a ⊔ b) := by
  have := isN_inf (isN_toDual.2 ha) (isN_toDual.2 hb)
  exact isN_toDual.1 this

/-- Lattice isomorphisms preserve `IsN`. -/
theorem isN_map {M : Type} [Lattice M] (e : L ≃o M) {a : L} (ha : IsN a) : IsN (e a) := by
  refine ⟨?_, ?_, ?_⟩
  · intro x y
    obtain ⟨x', rfl⟩ := e.surjective x
    obtain ⟨y', rfl⟩ := e.surjective y
    rw [← e.map_inf, ← e.map_sup, ha.1, e.map_inf, e.map_sup, e.map_sup]
  · intro x y
    obtain ⟨x', rfl⟩ := e.surjective x
    obtain ⟨y', rfl⟩ := e.surjective y
    rw [← e.map_sup, ← e.map_inf, ha.2.1, e.map_sup, e.map_inf, e.map_inf]
  · intro x y h1 h2
    obtain ⟨x', rfl⟩ := e.surjective x
    obtain ⟨y', rfl⟩ := e.surjective y
    rw [← e.map_inf, ← e.map_inf] at h1
    rw [← e.map_sup, ← e.map_sup] at h2
    rw [ha.2.2 x' y' (e.injective h1) (e.injective h2)]

end isN

section nsub

variable (L : Type) [Lattice L] [BoundedOrder L]

/-- The sublattice of `IsN` elements. -/
def NSub : Sublattice L where
  carrier := {a | IsN a}
  supClosed' := fun _ ha _ hb => isN_sup ha hb
  infClosed' := fun _ ha _ hb => isN_inf ha hb

instance : DistribLattice (NSub L) :=
  { (inferInstance : Lattice (NSub L)) with
    le_sup_inf := fun x y z => by
      have h := x.2.1 (y : L) z
      show ((x : L) ⊔ y) ⊓ ((x : L) ⊔ z) ≤ (x : L) ⊔ ((y : L) ⊓ z)
      rw [h] }

instance : BoundedOrder (NSub L) where
  top := ⟨⊤, isN_top⟩
  le_top x := show (x : L) ≤ ⊤ from le_top
  bot := ⟨⊥, isN_bot⟩
  bot_le x := show ⊥ ≤ (x : L) from bot_le

@[simp] theorem NSub.coe_top : ((⊤ : NSub L) : L) = ⊤ := rfl
@[simp] theorem NSub.coe_bot : ((⊥ : NSub L) : L) = ⊥ := rfl

end nsub

section pointwise

variable {L C : Type} [Lattice L] [BoundedOrder L] [PartialOrder C] [BoundedOrder C]

/-- The test function: `x` at `c`, `x ⊔ k d` above `c`, `⊥` elsewhere. -/
noncomputable def testFn (k : C →o L) (c : C) (x : L) : C →o L :=
  ⟨fun d => if d = c then x else if c ≤ d then x ⊔ k d else ⊥, by
    intro d d' h
    by_cases hd : d = c
    · subst hd
      by_cases hd' : d' = d
      · subst hd'; exact le_rfl
      · simp only [hd', if_true, if_false, h]; exact le_sup_left
    · by_cases hd' : d' = c
      · subst hd'
        have : ¬ d' ≤ d := fun h' => hd (le_antisymm h h')
        by_cases hcd : d' ≤ d
        · exact absurd hcd this
        · simp only [hd, hcd, if_true, if_false]; exact bot_le
      · by_cases hcd : c ≤ d
        · have hcd' : c ≤ d' := le_trans hcd h
          simp only [hd, hd', hcd, hcd', if_false, if_true]
          exact sup_le_sup_left (k.monotone h) _
        · simp only [hd, hcd, if_false]; exact bot_le⟩

theorem testFn_apply (k : C →o L) (c : C) (x : L) (d : C) :
    testFn k c x d = if d = c then x else if c ≤ d then x ⊔ k d else ⊥ := rfl

theorem isN_pointwise (k : C →o L) : IsN k ↔ ∀ c, IsN (k c) := by
  constructor
  · intro hk c
    refine ⟨?_, ?_, ?_⟩
    · intro x y
      have := congrArg (fun v : C →o L => v c) (hk.1 (upAt c x) (upAt c y))
      simpa [upAt_apply] using this
    · intro x y
      have := congrArg (fun v : C →o L => v c) (hk.2.1 (upAt c x) (upAt c y))
      simpa [upAt_apply] using this
    · intro x y h1 h2
      have key : testFn k c x = testFn k c y := by
        apply hk.2.2
        · ext d
          show testFn k c x d ⊓ k d = testFn k c y d ⊓ k d
          rw [testFn_apply, testFn_apply]
          by_cases hd : d = c
          · subst hd; simp only [if_true]; exact h1
          · by_cases hcd : c ≤ d
            · simp only [hd, hcd, if_false, if_true]
              rw [inf_eq_right.2 le_sup_right, inf_eq_right.2 le_sup_right]
            · simp only [hd, hcd, if_false]
        · ext d
          show testFn k c x d ⊔ k d = testFn k c y d ⊔ k d
          rw [testFn_apply, testFn_apply]
          by_cases hd : d = c
          · subst hd; simp only [if_true]; exact h2
          · by_cases hcd : c ≤ d
            · simp only [hd, hcd, if_false, if_true]
              have hk' : k c ≤ k d := k.monotone hcd
              calc x ⊔ k d ⊔ k d = x ⊔ k d := by rw [sup_assoc, sup_idem]
                _ = (x ⊔ k c) ⊔ k d := by rw [sup_assoc, sup_eq_right.2 hk']
                _ = (y ⊔ k c) ⊔ k d := by rw [h2]
                _ = y ⊔ k d := by rw [sup_assoc, sup_eq_right.2 hk']
                _ = y ⊔ k d ⊔ k d := by rw [sup_assoc, sup_idem]
            · simp only [hd, hcd, if_false]
      have := congrArg (fun v : C →o L => v c) key
      simpa [testFn_apply] using this
  · intro hk
    refine ⟨?_, ?_, ?_⟩
    · intro x y; ext c; exact (hk c).1 (x c) (y c)
    · intro x y; ext c; exact (hk c).2.1 (x c) (y c)
    · intro x y h1 h2
      ext c
      exact (hk c).2.2 (x c) (y c) (congrArg (fun v : C →o L => v c) h1)
        (congrArg (fun v : C →o L => v c) h2)

/-- `N(L)`-valued maps viewed as `L`-valued maps. -/
def toNC (u : C →o NSub L) : C →o L := ⟨fun c => (u c : L), fun _ _ h => u.monotone h⟩

def ofNC (k : C →o L) (hk : ∀ c, IsN (k c)) : C →o NSub L :=
  ⟨fun c => ⟨k c, hk c⟩, fun _ _ h => k.monotone h⟩

@[simp] theorem toNC_apply (u : C →o NSub L) (c : C) : toNC u c = (u c : L) := rfl

theorem toNC_ofNC (k : C →o L) (hk) : toNC (ofNC k hk) = k := by ext c; rfl

theorem toNC_le_iff (u u' : C →o NSub L) : toNC u ≤ toNC u' ↔ u ≤ u' :=
  ⟨fun h c => h c, fun h c => h c⟩

theorem isN_toNC (u : C →o NSub L) : IsN (toNC u) := (isN_pointwise _).2 fun c => (u c).2

end pointwise

/-- The restriction of a lattice isomorphism `L^C ≅ M^C` to `N(L)^C ≅ N(M)^C`. -/
def nIso {L M C : Type} [Lattice L] [BoundedOrder L] [Lattice M] [BoundedOrder M]
    [PartialOrder C] [BoundedOrder C] (φ : (C →o L) ≃o (C →o M)) :
    (C →o NSub L) ≃o (C →o NSub M) where
  toFun u := ofNC (φ (toNC u)) ((isN_pointwise _).1 (isN_map φ (isN_toNC u)))
  invFun w := ofNC (φ.symm (toNC w)) ((isN_pointwise _).1 (isN_map φ.symm (isN_toNC w)))
  left_inv u := by
    apply OrderHom.ext; funext c; apply Subtype.ext
    show (φ.symm (toNC (ofNC (φ (toNC u)) _))) c = (u c : L)
    rw [toNC_ofNC, OrderIso.symm_apply_apply]; rfl
  right_inv w := by
    apply OrderHom.ext; funext c; apply Subtype.ext
    show (φ (toNC (ofNC (φ.symm (toNC w)) _))) c = (w c : M)
    rw [toNC_ofNC, OrderIso.apply_symm_apply]; rfl
  map_rel_iff' := by
    intro u u'
    constructor
    · intro h
      rw [← toNC_le_iff, ← φ.le_iff_le]
      intro c; exact h c
    · intro h c
      exact (φ.le_iff_le.2 ((toNC_le_iff u u').2 h)) c

theorem toNC_nIso {L M C : Type} [Lattice L] [BoundedOrder L] [Lattice M] [BoundedOrder M]
    [PartialOrder C] [BoundedOrder C] (φ : (C →o L) ≃o (C →o M)) (u : C →o NSub L) :
    toNC (nIso φ u) = φ (toNC u) := by ext c; rfl

/-- §5 part 2 (Prop 5.3): (★) for distributive lattices implies (★) for lattices. -/
theorem starLat_of_starDist (C : Type) [PartialOrder C] [BoundedOrder C] (h : StarDist C) :
    StarLat C := by
  intro L M _ _ _ _ φ f hf hbot htop U
  obtain ⟨b, hb⟩ := hf
  let Utop : UpperSet C := ⟨{⊤}, by
    intro c c' hcc' hc
    simp only [Set.mem_singleton_iff] at hc ⊢
    exact top_le_iff.1 (hc ▸ hcc')⟩
  set t : C →o L := ind Utop with ht
  have htN : IsN t := by
    rw [isN_pointwise]; intro c
    by_cases hc : c ∈ Utop
    · rw [ht, ind_of_mem hc]; exact isN_top
    · rw [ht, ind_of_not_mem hc]; exact isN_bot
  have htf : t ≤ f := by
    intro c
    by_cases hc : c ∈ Utop
    · rw [ht, ind_of_mem hc]
      have : c = ⊤ := hc
      rw [this, htop]
    · rw [ht, ind_of_not_mem hc]; exact bot_le
  set β := (φ t) ⊤ with hβ
  have hβN : IsN β := (isN_pointwise _).1 (isN_map φ htN) ⊤
  set ρ := φ.symm (OrderHom.const C β) with hρ
  have hρN : IsN ρ := isN_map φ.symm ((isN_pointwise _).2 fun _ => hβN)
  have htρ : t ≤ ρ := by rw [hρ, φ.le_symm_apply]; exact le_const_top _
  have hρf : ρ ≤ f := by
    rw [hρ, φ.symm_apply_le, hb]
    intro c
    have := φ.monotone htf
    rw [hb] at this
    exact this ⊤
  set ρN := ofNC ρ ((isN_pointwise _).1 hρN) with hρNdef
  have hρNΔ : ρN ∈ Delta (nIso φ) := by
    refine ⟨⟨β, hβN⟩, ?_⟩
    apply OrderHom.ext; funext c; apply Subtype.ext
    have := congrArg (fun v : C →o M => v c) (toNC_nIso φ ρN)
    simp only [toNC_apply] at this
    rw [this, hρNdef, toNC_ofNC, hρ, OrderIso.apply_symm_apply]
    rfl
  have hρN0 : ρN ⊥ = ⊥ := by
    apply Subtype.ext
    show ρ ⊥ = ⊥
    exact le_bot_iff.1 (le_trans (hρf ⊥) (le_of_eq hbot))
  have hρN1 : ρN ⊤ = ⊤ := by
    apply Subtype.ext
    show ρ ⊤ = ⊤
    have h1 := htρ ⊤
    rw [ht, ind_of_mem (show (⊤ : C) ∈ Utop from rfl)] at h1
    exact top_le_iff.1 h1
  obtain ⟨m, hm⟩ := h _ _ (nIso φ) ρN hρNΔ hρN0 hρN1 U
  have hind : toNC (ind U : C →o NSub L) = ind U := by
    ext c
    rw [toNC_apply]
    by_cases hc : c ∈ U
    · rw [ind_of_mem hc, ind_of_mem hc]; rfl
    · rw [ind_of_not_mem hc, ind_of_not_mem hc]; rfl
  refine ⟨(m : M), ?_⟩
  rw [← hind, ← toNC_nIso, hm]
  rfl

end MO497841

-- ===== module Gen =====
/-!
# §6 part 1: abstract sub-power structures, points, shifts, generic points (Rasiowa–Sikorski)

`P` is a bounded distributive lattice carrying a *side* `S : Side P L A`: evaluations
`ev c : P → A` (bounded lattice homs, monotone in `c`), constants `cst`, indicators of `↑c` and
`↑c ∖ c`, and separation. Points are prime filters (`Pt`).
-/

namespace MO497841

open Classical

/-- A prime filter of a bounded lattice. -/
structure Pt (P : Type) [Lattice P] [BoundedOrder P] where
  mem : P → Prop
  top : mem ⊤
  bot : ¬ mem ⊥
  inf : ∀ x y, mem (x ⊓ y) ↔ mem x ∧ mem y
  sup : ∀ x y, mem (x ⊔ y) ↔ mem x ∨ mem y

namespace Pt

variable {P : Type} [Lattice P] [BoundedOrder P]

theorem ext' {Q Q' : Pt P} (h : ∀ x, Q.mem x ↔ Q'.mem x) : Q = Q' := by
  cases Q; cases Q'
  congr
  funext x
  exact propext (h x)

theorem mono (Q : Pt P) {x y : P} (h : x ≤ y) (hx : Q.mem x) : Q.mem y := by
  have h2 := (Q.sup x y).2 (Or.inl hx)
  rwa [sup_eq_right.2 h] at h2

theorem not_le (Q : Pt P) {x y : P} (hx : Q.mem x) (hy : ¬ Q.mem y) : ¬ x ≤ y :=
  fun h => hy (Q.mono h hx)

/-- Pull back along a bounded lattice hom. -/
def comap {P' : Type} [Lattice P'] [BoundedOrder P'] (Q : Pt P') (h : BoundedLatticeHom P P') :
    Pt P where
  mem x := Q.mem (h x)
  top := by rw [map_top]; exact Q.top
  bot := by rw [map_bot]; exact Q.bot
  inf x y := by rw [map_inf]; exact Q.inf _ _
  sup x y := by rw [map_sup]; exact Q.sup _ _

@[simp] theorem comap_mem {P' : Type} [Lattice P'] [BoundedOrder P'] (Q : Pt P')
    (h : BoundedLatticeHom P P') (x : P) : (Q.comap h).mem x ↔ Q.mem (h x) := Iff.rfl

theorem comap_comap {P' P'' : Type} [Lattice P'] [BoundedOrder P'] [Lattice P'']
    [BoundedOrder P''] (Q : Pt P'') (h : BoundedLatticeHom P' P'') (g : BoundedLatticeHom P P') :
    (Q.comap h).comap g = Q.comap (h.comp g) := rfl

/-- Inclusion of prime filters. -/
def Le (Q Q' : Pt P) : Prop := ∀ x, Q.mem x → Q'.mem x

theorem Le.trans {Q Q' Q'' : Pt P} (h : Le Q Q') (h' : Le Q' Q'') : Le Q Q'' :=
  fun x hx => h' x (h x hx)

theorem Le.antisymm {Q Q' : Pt P} (h : Le Q Q') (h' : Le Q' Q) : Q = Q' := by
  apply Pt.ext'; intro x; exact ⟨h x, h' x⟩

theorem mem_top_iff (Q : Pt P) : Q.mem ⊤ ↔ True := iff_true_intro Q.top
theorem mem_bot_iff (Q : Pt P) : Q.mem ⊥ ↔ False := iff_false_intro Q.bot

end Pt

section exists_pt

variable {P : Type} [DistribLattice P] [BoundedOrder P]

/-- Prime filter theorem: a filter-like set `F` and an ideal-like set `I`, disjoint, are
separated by a prime filter. -/
theorem exists_pt_of (F I : P → Prop) (hF0 : ∃ x, F x) (hF1 : ∀ x y, x ≤ y → F x → F y)
    (hF2 : ∀ x y, F x → F y → F (x ⊓ y)) (hI0 : ∃ x, I x) (hI1 : ∀ x y, x ≤ y → I y → I x)
    (hI2 : ∀ x y, I x → I y → I (x ⊔ y)) (hFI : ∀ x, F x → I x → False) :
    ∃ Q : Pt P, (∀ x, F x → Q.mem x) ∧ (∀ x, I x → ¬ Q.mem x) := by
  have hFp : Order.IsPFilter {x | F x} := by
    refine Order.IsPFilter.of_def ?_ ?_ ?_
    · obtain ⟨x, hx⟩ := hF0; exact ⟨x, hx⟩
    · intro x hx y hy
      exact ⟨x ⊓ y, hF2 x y hx hy, inf_le_left, inf_le_right⟩
    · intro x y hxy hx; exact hF1 x y hxy hx
  have hIi : Order.IsIdeal {x | I x} := by
    refine ⟨?_, ?_, ?_⟩
    · intro x y hxy hy; exact hI1 y x hxy hy
    · obtain ⟨x, hx⟩ := hI0; exact ⟨x, hx⟩
    · intro x hx y hy
      exact ⟨x ⊔ y, hI2 x y hx hy, le_sup_left, le_sup_right⟩
  set F' := hFp.toPFilter
  set I' := hIi.toIdeal
  have hdis : Disjoint (F' : Set P) (I' : Set P) := by
    rw [Set.disjoint_left]
    intro x hx hx'
    exact hFI x hx hx'
  obtain ⟨J, hJ, hIJ, hFJ⟩ := DistribLattice.prime_ideal_of_disjoint_filter_ideal hdis
  have hFJ' : ∀ x, F x → x ∉ J := by
    intro x hx hxJ
    exact Set.disjoint_left.1 hFJ (show x ∈ (F' : Set P) from hx) hxJ
  obtain ⟨x0, hx0⟩ := hF0
  refine ⟨⟨fun x => x ∉ J, ?_, ?_, ?_, ?_⟩, ?_, ?_⟩
  · exact hFJ' ⊤ (hF1 x0 ⊤ le_top hx0)
  · simp only [not_not]; exact J.bot_mem
  · intro x y
    constructor
    · intro h
      exact ⟨fun hx => h (J.lower inf_le_left hx), fun hy => h (J.lower inf_le_right hy)⟩
    · rintro ⟨hx, hy⟩ h
      rcases hJ.mem_or_mem h with h' | h'
      · exact hx h'
      · exact hy h'
  · intro x y
    constructor
    · intro h
      by_contra h'
      push_neg at h'
      exact h (J.sup_mem h'.1 h'.2)
    · rintro (hx | hy) h
      · exact hx (J.lower le_sup_left h)
      · exact hy (J.lower le_sup_right h)
  · exact hFJ'
  · intro x hx
    simp only [not_not]
    exact hIJ (show x ∈ (I' : Set P) from hx)

theorem exists_pt {x y : P} (h : ¬ x ≤ y) : ∃ Q : Pt P, Q.mem x ∧ ¬ Q.mem y := by
  obtain ⟨Q, h1, h2⟩ := exists_pt_of (fun u => x ≤ u) (fun u => u ≤ y) ⟨x, le_rfl⟩
    (fun _ _ h1 h2 => le_trans h2 h1) (fun _ _ h1 h2 => le_inf h1 h2) ⟨y, le_rfl⟩
    (fun _ _ h1 h2 => le_trans h1 h2) (fun _ _ h1 h2 => sup_le h1 h2)
    (fun u h1 h2 => h (le_trans h1 h2))
  exact ⟨Q, h1 x le_rfl, h2 y le_rfl⟩

end exists_pt

/-- A sub-power structure ("side") on `P` with levels `L` and base `A`. -/
structure Side (P L A : Type) [DistribLattice P] [BoundedOrder P] [PartialOrder L]
    [DistribLattice A] [BoundedOrder A] where
  ev : L → BoundedLatticeHom P A
  ev_mono : ∀ {c d : L}, c ≤ d → ∀ k, ev c k ≤ ev d k
  cst : BoundedLatticeHom A P
  ev_cst : ∀ c a, ev c (cst a) = a
  ind : L → P
  ev_ind : ∀ c d, ev d (ind c) = if c ≤ d then ⊤ else ⊥
  indS : L → P
  ev_indS : ∀ c d, ev d (indS c) = if c < d then ⊤ else ⊥
  sep : ∀ k k', (∀ c, ev c k ≤ ev c k') → k ≤ k'

namespace Side

variable {P L A : Type} [DistribLattice P] [BoundedOrder P] [PartialOrder L]
  [DistribLattice A] [BoundedOrder A] (S : Side P L A)

theorem exists_ev_not_le {k k' : P} (h : ¬ k ≤ k') : ∃ c, ¬ S.ev c k ≤ S.ev c k' := by
  by_contra hc
  push_neg at hc
  exact h (S.sep k k' hc)

/-- The evaluation point `P_{c,p}`. -/
def pt (c : L) (p : Pt A) : Pt P := p.comap (S.ev c)

@[simp] theorem pt_mem (c : L) (p : Pt A) (x : P) : (S.pt c p).mem x ↔ p.mem (S.ev c x) :=
  Iff.rfl

/-- `Σ_c = [1_{↑c}] ∖ [1_{↑c∖c}]`. -/
def Sig (c : L) (Q : Pt P) : Prop := Q.mem (S.ind c) ∧ ¬ Q.mem (S.indS c)

theorem sig_pt (c : L) (p : Pt A) : S.Sig c (S.pt c p) := by
  constructor
  · show p.mem (S.ev c (S.ind c))
    rw [S.ev_ind, if_pos le_rfl]; exact p.top
  · show ¬ p.mem (S.ev c (S.indS c))
    rw [S.ev_indS, if_neg (lt_irrefl c)]; exact p.bot

theorem sandwich1 (c : L) (k : P) : k ⊓ S.ind c ≤ S.cst (S.ev c k) ⊔ S.indS c := by
  apply S.sep
  intro d
  rw [map_inf, map_sup, S.ev_cst, S.ev_ind, S.ev_indS]
  by_cases hcd : c ≤ d
  · by_cases hlt : c < d
    · rw [if_pos hlt, sup_top_eq]; exact le_top
    · have : c = d := by
        by_contra hne; exact hlt (lt_of_le_of_ne hcd hne)
      subst this
      rw [if_pos le_rfl, if_neg (lt_irrefl c), inf_top_eq, sup_bot_eq]
  · rw [if_neg hcd, inf_bot_eq]; exact bot_le

theorem sandwich2 (c : L) (k : P) : S.cst (S.ev c k) ⊓ S.ind c ≤ k ⊔ S.indS c := by
  apply S.sep
  intro d
  rw [map_inf, map_sup, S.ev_cst, S.ev_ind, S.ev_indS]
  by_cases hcd : c ≤ d
  · by_cases hlt : c < d
    · rw [if_pos hlt, sup_top_eq]; exact le_top
    · have : c = d := by
        by_contra hne; exact hlt (lt_of_le_of_ne hcd hne)
      subst this
      rw [if_pos le_rfl, if_neg (lt_irrefl c), inf_top_eq, sup_bot_eq]
  · rw [if_neg hcd, inf_bot_eq]; exact bot_le

/-- Every point of `Σ_c` is the evaluation point `P_{c, Q ∘ cst}`. -/
theorem pt_of_sig {c : L} {Q : Pt P} (h : S.Sig c Q) : Q = S.pt c (Q.comap S.cst) := by
  apply Pt.ext'; intro x
  show Q.mem x ↔ Q.mem (S.cst (S.ev c x))
  constructor
  · intro hx
    have h1 : Q.mem (x ⊓ S.ind c) := (Q.inf _ _).2 ⟨hx, h.1⟩
    rcases (Q.sup _ _).1 (Q.mono (S.sandwich1 c x) h1) with h2 | h2
    · exact h2
    · exact absurd h2 h.2
  · intro hx
    have h1 : Q.mem (S.cst (S.ev c x) ⊓ S.ind c) := (Q.inf _ _).2 ⟨hx, h.1⟩
    rcases (Q.sup _ _).1 (Q.mono (S.sandwich2 c x) h1) with h2 | h2
    · exact h2
    · exact absurd h2 h.2

theorem pt_le_iff (c c' : L) (p p' : Pt A) :
    Pt.Le (S.pt c p) (S.pt c' p') ↔ c ≤ c' ∧ Pt.Le p p' := by
  constructor
  · intro h
    constructor
    · by_contra hc
      have h1 := h (S.ind c) (by
        show p.mem (S.ev c (S.ind c)); rw [S.ev_ind, if_pos le_rfl]; exact p.top)
      change p'.mem (S.ev c' (S.ind c)) at h1
      rw [S.ev_ind, if_neg hc] at h1
      exact p'.bot h1
    · intro a ha
      have h1 := h (S.cst a) (by show p.mem (S.ev c (S.cst a)); rw [S.ev_cst]; exact ha)
      change p'.mem (S.ev c' (S.cst a)) at h1
      rwa [S.ev_cst] at h1
  · rintro ⟨hc, hp⟩ x hx
    exact hp _ (p.mono (S.ev_mono hc x) hx)

theorem pt_inj {c c' : L} {p p' : Pt A} (h : S.pt c p = S.pt c' p') : c = c' ∧ p = p' := by
  have h1 := (S.pt_le_iff c c' p p').1 (by rw [h]; exact fun _ hx => hx)
  have h2 := (S.pt_le_iff c' c p' p).1 (by rw [h]; exact fun _ hx => hx)
  exact ⟨le_antisymm h1.1 h2.1, Pt.Le.antisymm h1.2 h2.2⟩

theorem sig_unique {c c' : L} {Q : Pt P} (h : S.Sig c Q) (h' : S.Sig c' Q) : c = c' := by
  have e1 := S.pt_of_sig h
  have e2 := S.pt_of_sig h'
  exact (S.pt_inj (e1.symm.trans e2)).1

/-- The shift `k ↦ ⟨k(d)⟩`. -/
def sh (d : L) : BoundedLatticeHom P P := S.cst.comp (S.ev d)

theorem pt_comap_sh (c d : L) (p : Pt A) : (S.pt c p).comap (S.sh d) = S.pt d p := by
  apply Pt.ext'; intro x
  show p.mem (S.ev c (S.cst (S.ev d x))) ↔ p.mem (S.ev d x)
  rw [S.ev_cst]

end Side

end MO497841

-- ===== module RS =====
/-!
# §6 part 2: two sides on one lattice, shift words, generic points (Rasiowa–Sikorski)
-/

namespace MO497841

open Classical

section gen

variable {P L A B : Type} [DistribLattice P] [BoundedOrder P] [PartialOrder L]
  [DistribLattice A] [BoundedOrder A] [DistribLattice B] [BoundedOrder B]

theorem claim0_gen (S : Side P L A) (T : Side P L B) (y z : P) (h : ¬ y ≤ z) :
    ∃ Q : Pt P, Q.mem y ∧ ¬ Q.mem z ∧ (∃ c, S.Sig c Q) ∧ (∃ e, T.Sig e Q) := by
  obtain ⟨c, hc⟩ := S.exists_ev_not_le h
  obtain ⟨p, hp1, hp2⟩ := exists_pt hc
  have hsig := S.sig_pt c p
  have h0 : ¬ y ⊓ S.ind c ≤ z ⊔ S.indS c := by
    apply (S.pt c p).not_le
    · exact ((S.pt c p).inf _ _).2 ⟨hp1, hsig.1⟩
    · intro hm
      rcases ((S.pt c p).sup _ _).1 hm with h1 | h1
      · exact hp2 h1
      · exact hsig.2 h1
  obtain ⟨e, he⟩ := T.exists_ev_not_le h0
  obtain ⟨q, hq1, hq2⟩ := exists_pt he
  have hy0 : (T.pt e q).mem (y ⊓ S.ind c) := hq1
  have hz0 : ¬ (T.pt e q).mem (z ⊔ S.indS c) := hq2
  rw [Pt.inf] at hy0
  rw [Pt.sup, not_or] at hz0
  exact ⟨T.pt e q, hy0.1, hz0.1, ⟨c, hy0.2, hz0.2⟩, ⟨e, T.sig_pt e q⟩⟩

theorem step_gen (S : Side P L A) (T : Side P L B) (d : L) (R : Pt P → Prop)
    (ih : ∀ y z : P, ¬ y ≤ z → ∃ Q : Pt P, Q.mem y ∧ ¬ Q.mem z ∧ R Q) (y z : P)
    (h : ¬ y ≤ z) :
    ∃ Q : Pt P, Q.mem y ∧ ¬ Q.mem z ∧ (∃ c, S.Sig c Q) ∧ (∃ e, T.Sig e Q) ∧
      R (Q.comap (S.sh d)) := by
  obtain ⟨Q0, hy, hz, ⟨c, hc⟩, ⟨e, he⟩⟩ := claim0_gen S T y z h
  have hQ0 : Q0 = S.pt c (Q0.comap S.cst) := S.pt_of_sig hc
  have hy0 : Q0.mem (y ⊓ S.ind c ⊓ T.ind e) :=
    (Q0.inf _ _).2 ⟨(Q0.inf _ _).2 ⟨hy, hc.1⟩, he.1⟩
  have hz0 : ¬ Q0.mem (z ⊔ S.indS c ⊔ T.indS e) := by
    intro hm
    rcases (Q0.sup _ _).1 hm with h1 | h1
    · rcases (Q0.sup _ _).1 h1 with h2 | h2
      · exact hz h2
      · exact hc.2 h2
    · exact he.2 h1
  have hy0' : (Q0.comap S.cst).mem (S.ev c (y ⊓ S.ind c ⊓ T.ind e)) := by
    rw [hQ0] at hy0; exact hy0
  have hz0' : ¬ (Q0.comap S.cst).mem (S.ev c (z ⊔ S.indS c ⊔ T.indS e)) := by
    intro hm; apply hz0; rw [hQ0]; exact hm
  have hsd := S.sig_pt d (Q0.comap S.cst)
  have h1 : ¬ S.cst (S.ev c (y ⊓ S.ind c ⊓ T.ind e)) ⊓ S.ind d ≤
      S.cst (S.ev c (z ⊔ S.indS c ⊔ T.indS e)) ⊔ S.indS d := by
    apply (S.pt d (Q0.comap S.cst)).not_le
    · refine ((S.pt d _).inf _ _).2 ⟨?_, hsd.1⟩
      show (Q0.comap S.cst).mem (S.ev d (S.cst (S.ev c (y ⊓ S.ind c ⊓ T.ind e))))
      rw [S.ev_cst]; exact hy0'
    · intro hm
      rcases ((S.pt d _).sup _ _).1 hm with h2 | h2
      · change (Q0.comap S.cst).mem (S.ev d (S.cst (S.ev c (z ⊔ S.indS c ⊔ T.indS e)))) at h2
        rw [S.ev_cst] at h2
        exact hz0' h2
      · exact hsd.2 h2
  obtain ⟨Q1, hy1, hz1, hR⟩ := ih _ _ h1
  rw [Pt.inf] at hy1
  rw [Pt.sup, not_or] at hz1
  have hS1 : S.Sig d Q1 := ⟨hy1.2, hz1.2⟩
  have hQ1 : Q1 = S.pt d (Q1.comap S.cst) := S.pt_of_sig hS1
  have hQy0 : (S.pt c (Q1.comap S.cst)).mem (y ⊓ S.ind c ⊓ T.ind e) := hy1.1
  have hQz0 : ¬ (S.pt c (Q1.comap S.cst)).mem (z ⊔ S.indS c ⊔ T.indS e) := hz1.1
  rw [Pt.inf, Pt.inf] at hQy0
  rw [Pt.sup, Pt.sup, not_or, not_or] at hQz0
  refine ⟨S.pt c (Q1.comap S.cst), hQy0.1.1, hQz0.1.1, ⟨c, S.sig_pt c _⟩,
    ⟨e, hQy0.2, hQz0.2⟩, ?_⟩
  rw [S.pt_comap_sh, ← hQ1]; exact hR

end gen

section two

variable {P L A B : Type} [DistribLattice P] [BoundedOrder P] [PartialOrder L]
  [DistribLattice A] [BoundedOrder A] [DistribLattice B] [BoundedOrder B]
  (K : Side P L A) (D : Side P L B)

/-- One shift step: `true` = K-shift, `false` = Δ-shift. -/
def hs : Bool × L → BoundedLatticeHom P P
  | (true, d) => K.sh d
  | (false, d) => D.sh d

/-- The lattice endomorphism of a word (first letter applied last to the point). -/
def Hw : List (Bool × L) → BoundedLatticeHom P P
  | [] => BoundedLatticeHom.id P
  | s :: w => (hs K D s).comp (Hw w)

def wrd (w : List (Bool × L)) (Q : Pt P) : Pt P := Q.comap (Hw K D w)

theorem wrd_cons (s : Bool × L) (w : List (Bool × L)) (Q : Pt P) :
    wrd K D (s :: w) Q = wrd K D w (Q.comap (hs K D s)) := rfl

theorem wrd_nil (Q : Pt P) : wrd K D [] Q = Q := rfl

/-- Evaluation point on both sides. -/
def Qd (Q : Pt P) : Prop := (∃ c, K.Sig c Q) ∧ (∃ d, D.Sig d Q)

/-- Generic: every shift word keeps the point an evaluation point on both sides. -/
def Good (Q : Pt P) : Prop := ∀ w, Qd K D (wrd K D w Q)

theorem good_comap (s : Bool × L) {Q : Pt P} (h : Good K D Q) : Good K D (Q.comap (hs K D s)) :=
  fun w => h (s :: w)

theorem claimW (w : List (Bool × L)) : ∀ y z : P, ¬ y ≤ z →
    ∃ Q : Pt P, Q.mem y ∧ ¬ Q.mem z ∧ Qd K D Q ∧ Qd K D (wrd K D w Q) := by
  induction w with
  | nil =>
    intro y z h
    obtain ⟨Q, h1, h2, h3, h4⟩ := claim0_gen K D y z h
    exact ⟨Q, h1, h2, ⟨h3, h4⟩, ⟨h3, h4⟩⟩
  | cons s w ih =>
    intro y z h
    obtain ⟨b, d⟩ := s
    cases b with
    | true =>
      obtain ⟨Q, h1, h2, hc, he, hR⟩ :=
        step_gen K D d (fun Q => Qd K D Q ∧ Qd K D (wrd K D w Q)) ih y z h
      exact ⟨Q, h1, h2, ⟨hc, he⟩, hR.2⟩
    | false =>
      obtain ⟨Q, h1, h2, he, hc, hR⟩ :=
        step_gen D K d (fun Q => Qd K D Q ∧ Qd K D (wrd K D w Q)) ih y z h
      exact ⟨Q, h1, h2, ⟨hc, he⟩, hR.2⟩

/-- The requirement attached to an index `(w, side)`. -/
def Req : List (Bool × L) × Bool → P → P → Prop
  | (w, true), y, z => ∃ c, y ≤ Hw K D w (K.ind c) ∧ Hw K D w (K.indS c) ≤ z
  | (w, false), y, z => ∃ c, y ≤ Hw K D w (D.ind c) ∧ Hw K D w (D.indS c) ≤ z

theorem refine_req (i : List (Bool × L) × Bool) (y z : P) (h : ¬ y ≤ z) :
    ∃ y' z' : P, y' ≤ y ∧ z ≤ z' ∧ ¬ y' ≤ z' ∧ Req K D i y' z' := by
  obtain ⟨w, b⟩ := i
  obtain ⟨Q, hy, hz, _, ⟨c, hc⟩, ⟨e, he⟩⟩ := claimW K D w y z h
  cases b with
  | true =>
    refine ⟨y ⊓ Hw K D w (K.ind c), z ⊔ Hw K D w (K.indS c), inf_le_left, le_sup_left, ?_,
      ⟨c, inf_le_right, le_sup_right⟩⟩
    apply Q.not_le ((Q.inf _ _).2 ⟨hy, hc.1⟩)
    rw [Pt.sup, not_or]; exact ⟨hz, hc.2⟩
  | false =>
    refine ⟨y ⊓ Hw K D w (D.ind e), z ⊔ Hw K D w (D.indS e), inf_le_left, le_sup_left, ?_,
      ⟨e, inf_le_right, le_sup_right⟩⟩
    apply Q.not_le ((Q.inf _ _).2 ⟨hy, he.1⟩)
    rw [Pt.sup, not_or]; exact ⟨hz, he.2⟩

/-- Rasiowa–Sikorski: generic points are dense. -/
theorem rs [Countable L] (y z : P) (h : ¬ y ≤ z) :
    ∃ Q : Pt P, Good K D Q ∧ Q.mem y ∧ ¬ Q.mem z := by
  obtain ⟨en, hen⟩ := exists_surjective_nat (List (Bool × L) × Bool)
  have key : ∀ (i : List (Bool × L) × Bool) (p : {p : P × P // ¬ p.1 ≤ p.2}),
      ∃ q : {p : P × P // ¬ p.1 ≤ p.2}, q.1.1 ≤ p.1.1 ∧ p.1.2 ≤ q.1.2 ∧ Req K D i q.1.1 q.1.2 := by
    intro i p
    obtain ⟨y', z', h1, h2, h3, h4⟩ := refine_req K D i p.1.1 p.1.2 p.2
    exact ⟨⟨(y', z'), h3⟩, h1, h2, h4⟩
  choose nx hnx using key
  let sq : ℕ → {p : P × P // ¬ p.1 ≤ p.2} := fun n =>
    Nat.rec ⟨(y, z), h⟩ (fun m q => nx (en m) q) n
  have hsucc : ∀ n, sq (n + 1) = nx (en n) (sq n) := fun n => rfl
  have hanti : Antitone (fun n => (sq n).1.1) := by
    apply antitone_nat_of_succ_le
    intro n; rw [hsucc]; exact (hnx _ _).1
  have hmono : Monotone (fun n => (sq n).1.2) := by
    apply monotone_nat_of_le_succ
    intro n; rw [hsucc]; exact (hnx _ _).2.1
  obtain ⟨Q, hQF, hQI⟩ := exists_pt_of (fun x => ∃ n, (sq n).1.1 ≤ x)
    (fun x => ∃ n, x ≤ (sq n).1.2) ⟨_, 0, le_rfl⟩
    (fun x x' hxx' ⟨n, hn⟩ => ⟨n, le_trans hn hxx'⟩)
    (fun x x' ⟨n, hn⟩ ⟨m, hm⟩ => ⟨max n m, le_inf (le_trans (hanti (le_max_left n m)) hn)
      (le_trans (hanti (le_max_right n m)) hm)⟩)
    ⟨_, 0, le_rfl⟩
    (fun x x' hxx' ⟨n, hn⟩ => ⟨n, le_trans hxx' hn⟩)
    (fun x x' ⟨n, hn⟩ ⟨m, hm⟩ => ⟨max n m, sup_le (le_trans hn (hmono (le_max_left n m)))
      (le_trans hm (hmono (le_max_right n m)))⟩)
    (fun x ⟨n, hn⟩ ⟨m, hm⟩ => (sq (max n m)).2 (le_trans (hanti (le_max_left n m))
      (le_trans hn (le_trans hm (hmono (le_max_right n m))))))
  have hy : ∀ n, Q.mem (sq n).1.1 := fun n => hQF _ ⟨n, le_rfl⟩
  have hz : ∀ n, ¬ Q.mem (sq n).1.2 := fun n => hQI _ ⟨n, le_rfl⟩
  refine ⟨Q, ?_, hy 0, hz 0⟩
  intro w
  constructor
  · obtain ⟨n, hn⟩ := hen (w, true)
    have hr := (hnx (en n) (sq n)).2.2
    rw [← hsucc, hn] at hr
    obtain ⟨c, hc1, hc2⟩ := hr
    exact ⟨c, Q.mono hc1 (hy (n + 1)), fun hm => hz (n + 1) (Q.mono hc2 hm)⟩
  · obtain ⟨n, hn⟩ := hen (w, false)
    have hr := (hnx (en n) (sq n)).2.2
    rw [← hsucc, hn] at hr
    obtain ⟨c, hc1, hc2⟩ := hr
    exact ⟨c, Q.mono hc1 (hy (n + 1)), fun hm => hz (n + 1) (Q.mono hc2 hm)⟩

end two

end MO497841

-- ===== module Fib =====
/-!
# §6 part 3: the fibre lemma (replaces Hashimoto) and the abstract form of (★)

For a set `G` of points closed under both kinds of shift and consisting of evaluation points on
both sides, the `T`-coordinates of an `S`-fibre `c ↦ P^S_{c,x}` give `L ≅ range u × range v`.
-/

namespace MO497841

open Classical

instance Pt.instPartialOrder {P : Type} [Lattice P] [BoundedOrder P] : PartialOrder (Pt P) where
  le := Pt.Le
  le_refl := fun _ _ h => h
  le_trans := fun _ _ _ h h' => Pt.Le.trans h h'
  le_antisymm := fun _ _ h h' => Pt.Le.antisymm h h'

section fib

variable {P L A B : Type} [DistribLattice P] [BoundedOrder P] [PartialOrder L] [BoundedOrder L]
  [DistribLattice A] [BoundedOrder A] [DistribLattice B] [BoundedOrder B]

/-- The level of an evaluation point. -/
noncomputable def lev (S : Side P L A) (Q : Pt P) : L :=
  if h : ∃ c, S.Sig c Q then h.choose else ⊥

theorem sig_lev (S : Side P L A) {Q : Pt P} (h : ∃ c, S.Sig c Q) : S.Sig (lev S Q) Q := by
  unfold lev; rw [dif_pos h]; exact h.choose_spec

theorem eq_pt_lev (S : Side P L A) {Q : Pt P} (h : ∃ c, S.Sig c Q) :
    Q = S.pt (lev S Q) (Q.comap S.cst) := S.pt_of_sig (sig_lev S h)

theorem lev_pt (S : Side P L A) (c : L) (p : Pt A) : lev S (S.pt c p) = c :=
  S.sig_unique (sig_lev S ⟨c, S.sig_pt c p⟩) (S.sig_pt c p)

theorem ev_le (S : Side P L A) (c : L) {k k' : P} (h : k ≤ k') : S.ev c k ≤ S.ev c k' := by
  have : S.ev c (k ⊓ k') = S.ev c k ⊓ S.ev c k' := map_inf _ _ _
  rw [inf_eq_left.2 h] at this
  exact inf_eq_left.1 this.symm

theorem fibre_dich (S : Side P L A) (T : Side P L B) (G : Pt P → Prop)
    (hG1 : ∀ Q, G Q → ∃ c, S.Sig c Q) (hG2 : ∀ Q, G Q → ∃ d, T.Sig d Q)
    (hGS : ∀ Q d, G Q → G (Q.comap (S.sh d))) (hGT : ∀ Q d, G Q → G (Q.comap (T.sh d)))
    (hI : DirIndec L) (x : Pt A) (hx : G (S.pt ⊥ x)) :
    (∀ c c', lev T (S.pt c x) = lev T (S.pt c' x)) ∨
    (∀ c c', (S.pt c x).comap T.cst = (S.pt c' x).comap T.cst) := by
  have hGc : ∀ c, G (S.pt c x) := fun c => by
    rw [← S.pt_comap_sh ⊥ c x]; exact hGS _ c hx
  set u : L → L := fun c => lev T (S.pt c x) with hu
  set v : L → Pt B := fun c => (S.pt c x).comap T.cst with hv
  have he : ∀ c, S.pt c x = T.pt (u c) (v c) := fun c => eq_pt_lev T (hG2 _ (hGc c))
  have hord : ∀ c c', c ≤ c' ↔ u c ≤ u c' ∧ v c ≤ v c' := by
    intro c c'
    have h1 := S.pt_le_iff c c' x x
    rw [he c, he c', T.pt_le_iff] at h1
    constructor
    · intro h; exact h1.2 ⟨h, fun _ hx => hx⟩
    · intro h; exact (h1.1 h).1
  have hsurj : ∀ c1 c2, ∃ c, u c = u c1 ∧ v c = v c2 := by
    intro c1 c2
    have hz : G (T.pt (u c1) (v c2)) := by
      rw [← T.pt_comap_sh (u c2) (u c1) (v c2), ← he c2]; exact hGT _ _ (hGc c2)
    obtain ⟨c', hc'⟩ := hG1 _ hz
    have hz' := S.pt_of_sig hc'
    have hlo : Pt.Le (S.pt ⊥ x) (T.pt (u c1) (v c2)) := by
      rw [he ⊥, T.pt_le_iff]
      exact ⟨((hord ⊥ c1).1 bot_le).1, ((hord ⊥ c2).1 bot_le).2⟩
    have hhi : Pt.Le (T.pt (u c1) (v c2)) (S.pt ⊤ x) := by
      rw [he ⊤, T.pt_le_iff]
      exact ⟨((hord c1 ⊤).1 le_top).1, ((hord c2 ⊤).1 le_top).2⟩
    rw [hz', S.pt_le_iff] at hlo hhi
    have hxx := Pt.Le.antisymm hhi.2 hlo.2
    refine ⟨c', ?_⟩
    have : T.pt (u c') (v c') = T.pt (u c1) (v c2) := by
      rw [← he c', hz', hxx]
    exact T.pt_inj this
  let F : L → {d : L // ∃ c, u c = d} × {q : Pt B // ∃ c, v c = q} :=
    fun c => (⟨u c, c, rfl⟩, ⟨v c, c, rfl⟩)
  have hFb : Function.Bijective F := by
    constructor
    · intro c c' h
      have h1 : u c = u c' := congrArg (fun p => p.1.1) h
      have h2 : v c = v c' := congrArg (fun p => p.2.1) h
      exact le_antisymm ((hord c c').2 ⟨h1.le, h2.le⟩) ((hord c' c).2 ⟨h1.ge, h2.ge⟩)
    · rintro ⟨⟨d, c1, rfl⟩, ⟨q, c2, rfl⟩⟩
      obtain ⟨c, h1, h2⟩ := hsurj c1 c2
      refine ⟨c, ?_⟩
      apply Prod.ext
      · exact Subtype.ext h1
      · exact Subtype.ext h2
  let iso : L ≃o {d : L // ∃ c, u c = d} × {q : Pt B // ∃ c, v c = q} :=
    { Equiv.ofBijective F hFb with
      map_rel_iff' := by
        intro c c'
        show F c ≤ F c' ↔ c ≤ c'
        rw [hord c c']
        exact Iff.rfl }
  rcases hI _ _ ⟨iso⟩ with hU | hV
  · left; intro c c'
    exact congrArg Subtype.val
      (Subsingleton.elim (⟨u c, c, rfl⟩ : {d : L // ∃ c, u c = d}) ⟨u c', c', rfl⟩)
  · right; intro c c'
    exact congrArg Subtype.val
      (Subsingleton.elim (⟨v c, c, rfl⟩ : {q : Pt B // ∃ c, v c = q}) ⟨v c', c', rfl⟩)

/-- Abstract (★): two sides on `P`, `f` K-vertical and Δ-constant, `iU` a K-indicator. -/
theorem abstract_star [Countable L] (K : Side P L A) (D : Side P L B) (hI : DirIndec L)
    (hN : (⊥ : L) ≠ ⊤) (f : P) (hf1 : K.ev ⊤ f = ⊤) (hf0 : K.ev ⊥ f = ⊥) (b0 : B)
    (hfb : f = D.cst b0) (iU : P) (U : Set L)
    (hU : ∀ c, K.ev c iU = if c ∈ U then ⊤ else ⊥) : ∃ b, iU = D.cst b := by
  have hG1 : ∀ Q, Good K D Q → ∃ c, K.Sig c Q := fun Q h => (h []).1
  have hG2 : ∀ Q, Good K D Q → ∃ d, D.Sig d Q := fun Q h => (h []).2
  have hGK : ∀ Q d, Good K D Q → Good K D (Q.comap (K.sh d)) :=
    fun Q d h => good_comap K D (true, d) h
  have hGD : ∀ Q d, Good K D Q → Good K D (Q.comap (D.sh d)) :=
    fun Q d h => good_comap K D (false, d) h
  -- Step 1: on every K-fibre the Δ-level is constant.
  have step1 : ∀ x : Pt A, Good K D (K.pt ⊥ x) →
      ∀ c c', lev D (K.pt c x) = lev D (K.pt c' x) := by
    intro x hx
    rcases fibre_dich K D (Good K D) hG1 hG2 hGK hGD hI x hx with h | h
    · exact h
    · exfalso
      have hGc : ∀ c, Good K D (K.pt c x) := fun c => by
        rw [← K.pt_comap_sh ⊥ c x]; exact hGK _ c hx
      have e1 := eq_pt_lev D (hG2 _ (hGc ⊤))
      have e0 := eq_pt_lev D (hG2 _ (hGc ⊥))
      have m1 : (K.pt ⊤ x).mem f := by
        show x.mem (K.ev ⊤ f); rw [hf1]; exact x.top
      have m0 : ¬ (K.pt ⊥ x).mem f := by
        show ¬ x.mem (K.ev ⊥ f); rw [hf0]; exact x.bot
      rw [e1] at m1
      rw [e0] at m0
      change ((K.pt ⊤ x).comap D.cst).mem (D.ev _ f) at m1
      change ¬ ((K.pt ⊥ x).comap D.cst).mem (D.ev _ f) at m0
      rw [hfb, D.ev_cst] at m1 m0
      rw [h ⊤ ⊥] at m1
      exact m0 m1
  -- Step 2: on every Δ-fibre the K-level is constant.
  have step2 : ∀ q : Pt B, Good K D (D.pt ⊥ q) →
      ∀ d d', lev K (D.pt d q) = lev K (D.pt d' q) := by
    intro q hq
    rcases fibre_dich D K (Good K D) hG2 hG1 hGD hGK hI q hq with h | h
    · exact h
    · exfalso
      have hGd : ∀ d, Good K D (D.pt d q) := fun d => by
        rw [← D.pt_comap_sh ⊥ d q]; exact hGD _ d hq
      set x := (D.pt ⊥ q).comap K.cst
      have he : ∀ d, D.pt d q = K.pt (lev K (D.pt d q)) x := by
        intro d
        have := eq_pt_lev K (hG1 _ (hGd d))
        rw [h d ⊥] at this
        exact this
      have hx : Good K D (K.pt ⊥ x) := by
        rw [← K.pt_comap_sh (lev K (D.pt ⊥ q)) ⊥ x, ← he ⊥]; exact hGK _ _ (hGd ⊥)
      have hc := step1 x hx (lev K (D.pt ⊥ q)) (lev K (D.pt ⊤ q))
      rw [← he ⊥, ← he ⊤, lev_pt, lev_pt] at hc
      exact hN hc
  -- Step 3: `iU` is Δ-constant.
  have hle : ∀ d d', D.ev d iU ≤ D.ev d' iU := by
    intro d d'
    by_contra hdd
    have hyz : ¬ D.cst (D.ev d iU) ≤ D.cst (D.ev d' iU) := by
      intro h
      have := ev_le D ⊥ h
      rw [D.ev_cst, D.ev_cst] at this
      exact hdd this
    obtain ⟨Q, hQ, hy, hz⟩ := rs K D _ _ hyz
    obtain ⟨e, he⟩ := hG2 Q hQ
    have hQe := D.pt_of_sig he
    set q := Q.comap D.cst
    have hq : Good K D (D.pt ⊥ q) := by
      rw [← D.pt_comap_sh e ⊥ q, ← hQe]; exact hGD _ _ hQ
    have hGd : ∀ d, Good K D (D.pt d q) := fun d => by
      rw [← D.pt_comap_sh ⊥ d q]; exact hGD _ d hq
    have hm : ∀ d, (D.pt d q).mem iU ↔ lev K (D.pt d q) ∈ U := by
      intro d0
      rw [eq_pt_lev K (hG1 _ (hGd d0))]
      rw [lev_pt]
      show ((D.pt d0 q).comap K.cst).mem (K.ev _ iU) ↔ _
      rw [hU]
      split_ifs with hc
      · exact iff_of_true (Pt.top _) hc
      · exact iff_of_false (Pt.bot _) hc
    have h1 : (D.pt d q).mem iU := by
      rw [hQe] at hy
      change q.mem (D.ev e (D.cst (D.ev d iU))) at hy
      rw [D.ev_cst] at hy
      exact hy
    have h2 : ¬ (D.pt d' q).mem iU := by
      rw [hQe] at hz
      change ¬ q.mem (D.ev e (D.cst (D.ev d' iU))) at hz
      rw [D.ev_cst] at hz
      exact hz
    rw [hm, step2 q hq d d', ← hm] at h1
    exact h2 h1
  refine ⟨D.ev ⊥ iU, le_antisymm ?_ ?_⟩
  · apply D.sep; intro c; rw [D.ev_cst]; exact hle c ⊥
  · apply D.sep; intro c; rw [D.ev_cst]; exact hle ⊥ c

end fib

end MO497841

-- ===== module Indec =====
/-!
# §7 part 1: direct indecomposability passes to a sub-poset closed under witnesses

A decomposition of a bounded poset is determined by `e = (⊤,⊥)`, `e' = (⊥,⊤)` through
`c ↦ (c ⊓ e, c ⊓ e')`; `DecAt` is the local form of this condition at two test points.
-/

namespace MO497841

open Classical

section

variable {C : Type} [PartialOrder C]

/-- `g` is the greatest lower bound of `a` and `b`. -/
def Glb (a b g : C) : Prop := (g ≤ a ∧ g ≤ b) ∧ ∀ h, h ≤ a → h ≤ b → h ≤ g

theorem Glb.unique {a b g g' : C} (h : Glb a b g) (h' : Glb a b g') : g = g' :=
  le_antisymm (h'.2 g h.1.1 h.1.2) (h.2 g' h'.1.1 h'.1.2)

/-- The decomposition condition for `(e, e')` tested at `w1, w2`. -/
def DecAt (e e' w1 w2 : C) : Prop :=
  ((∃ g, Glb w1 e g) ∧ (∃ h, Glb w1 e' h)) ∧
  (w1 ≤ e → w2 ≤ e' → ∃ c, Glb c e w1 ∧ Glb c e' w2) ∧
  (∀ g g' h h', Glb w1 e g → Glb w2 e g' → Glb w1 e' h → Glb w2 e' h' → g ≤ g' → h ≤ h' →
    w1 ≤ w2)

theorem dec_nonempty_iso (e e' : C) (hd : ∀ w1 w2, DecAt e e' w1 w2) :
    Nonempty (C ≃o Set.Iic e × Set.Iic e') := by
  choose g hg using fun c => (hd c c).1.1
  choose h hh using fun c => (hd c c).1.2
  let F : C → Set.Iic e × Set.Iic e' := fun c => (⟨g c, (hg c).1.2⟩, ⟨h c, (hh c).1.2⟩)
  have hmono : ∀ c c', c ≤ c' → F c ≤ F c' := by
    intro c c' hcc'
    exact ⟨(hg c').2 (g c) (le_trans (hg c).1.1 hcc') (hg c).1.2,
      (hh c').2 (h c) (le_trans (hh c).1.1 hcc') (hh c).1.2⟩
  have hrefl : ∀ c c', F c ≤ F c' → c ≤ c' := by
    intro c c' hF
    exact (hd c c').2.2 (g c) (g c') (h c) (h c') (hg c) (hg c') (hh c) (hh c') hF.1 hF.2
  have hFb : Function.Bijective F := by
    constructor
    · intro c c' hcc'
      exact le_antisymm (hrefl c c' hcc'.le) (hrefl c' c hcc'.ge)
    · rintro ⟨⟨a, ha⟩, ⟨b, hb⟩⟩
      obtain ⟨c, hc1, hc2⟩ := (hd a b).2.1 ha hb
      refine ⟨c, ?_⟩
      apply Prod.ext
      · exact Subtype.ext ((hg c).unique hc1)
      · exact Subtype.ext ((hh c).unique hc2)
  exact ⟨{ Equiv.ofBijective F hFb with
    map_rel_iff' := fun {c c'} => ⟨hrefl c c', hmono c c'⟩ }⟩

theorem dirIndec_sub [BoundedOrder C] (hI : DirIndec C) (S : Set C) (hbot : ⊥ ∈ S)
    (htop : ⊤ ∈ S)
    (hglb : ∀ c e g, c ∈ S → e ∈ S → g ∈ S → g ≤ c → g ≤ e → ¬ Glb c e g →
      ∃ h ∈ S, h ≤ c ∧ h ≤ e ∧ ¬ h ≤ g)
    (hdec : ∀ e e', e ∈ S → e' ∈ S → (∃ w1 w2, ¬ DecAt e e' w1 w2) →
      ∃ w1 ∈ S, ∃ w2 ∈ S, ¬ DecAt e e' w1 w2) :
    DirIndec S := by
  intro X Y _ _ ⟨ι⟩
  let bS : S := ⟨⊥, hbot⟩
  let tS : S := ⟨⊤, htop⟩
  have hb : ∀ s : S, bS ≤ s := fun s => (bot_le : (⊥ : C) ≤ s.1)
  have ht : ∀ s : S, s ≤ tS := fun s => (le_top : s.1 ≤ ⊤)
  have hxB : ∀ s, (ι bS).1 ≤ (ι s).1 := fun s => (ι.monotone (hb s)).1
  have hyB : ∀ s, (ι bS).2 ≤ (ι s).2 := fun s => (ι.monotone (hb s)).2
  have hxT : ∀ s, (ι s).1 ≤ (ι tS).1 := fun s => (ι.monotone (ht s)).1
  have hyT : ∀ s, (ι s).2 ≤ (ι tS).2 := fun s => (ι.monotone (ht s)).2
  let e : S := ι.symm ((ι tS).1, (ι bS).2)
  let e' : S := ι.symm ((ι bS).1, (ι tS).2)
  have hιe : ι e = ((ι tS).1, (ι bS).2) := ι.apply_symm_apply _
  have hιe' : ι e' = ((ι bS).1, (ι tS).2) := ι.apply_symm_apply _
  -- the meets with `e` and `e'`, computed in `S`, are meets in `C`
  have glbE : ∀ c : S, Glb (c : C) (e : C) (ι.symm ((ι c).1, (ι bS).2) : C) := by
    intro c
    by_contra hng
    have hlow1 : ι.symm ((ι c).1, (ι bS).2) ≤ c := by
      rw [← ι.le_iff_le, ι.apply_symm_apply]; exact ⟨le_rfl, hyB c⟩
    have hlow2 : ι.symm ((ι c).1, (ι bS).2) ≤ e := by
      rw [← ι.le_iff_le, ι.apply_symm_apply, hιe]; exact ⟨hxT c, le_rfl⟩
    obtain ⟨h, hS, h1, h2, h3⟩ := hglb c e _ c.2 e.2 (ι.symm _).2 hlow1 hlow2 hng
    apply h3
    have h1' : (⟨h, hS⟩ : S) ≤ c := h1
    have h2' : (⟨h, hS⟩ : S) ≤ e := h2
    have : (⟨h, hS⟩ : S) ≤ ι.symm ((ι c).1, (ι bS).2) := by
      rw [← ι.le_iff_le] at h1' h2' ⊢
      rw [hιe] at h2'
      rw [ι.apply_symm_apply]
      exact ⟨h1'.1, h2'.2⟩
    exact this
  have glbE' : ∀ c : S, Glb (c : C) (e' : C) (ι.symm ((ι bS).1, (ι c).2) : C) := by
    intro c
    by_contra hng
    have hlow1 : ι.symm ((ι bS).1, (ι c).2) ≤ c := by
      rw [← ι.le_iff_le, ι.apply_symm_apply]; exact ⟨hxB c, le_rfl⟩
    have hlow2 : ι.symm ((ι bS).1, (ι c).2) ≤ e' := by
      rw [← ι.le_iff_le, ι.apply_symm_apply, hιe']; exact ⟨le_rfl, hyT c⟩
    obtain ⟨h, hS, h1, h2, h3⟩ := hglb c e' _ c.2 e'.2 (ι.symm _).2 hlow1 hlow2 hng
    apply h3
    have h1' : (⟨h, hS⟩ : S) ≤ c := h1
    have h2' : (⟨h, hS⟩ : S) ≤ e' := h2
    have : (⟨h, hS⟩ : S) ≤ ι.symm ((ι bS).1, (ι c).2) := by
      rw [← ι.le_iff_le] at h1' h2' ⊢
      rw [hιe'] at h2'
      rw [ι.apply_symm_apply]
      exact ⟨h2'.1, h1'.2⟩
    exact this
  have hDec : ∀ w1 w2 : S, DecAt (e : C) (e' : C) w1 w2 := by
    intro w1 w2
    refine ⟨⟨⟨_, glbE w1⟩, ⟨_, glbE' w1⟩⟩, ?_, ?_⟩
    · intro h1 h2
      have h1' : w1 ≤ e := h1
      have h2' : w2 ≤ e' := h2
      rw [← ι.le_iff_le, hιe] at h1'
      rw [← ι.le_iff_le, hιe'] at h2'
      have hw1 : ι.symm ((ι w1).1, (ι bS).2) = w1 := by
        rw [ι.symm_apply_eq]
        exact Prod.ext rfl (le_antisymm (hyB w1) h1'.2)
      have hw2 : ι.symm ((ι bS).1, (ι w2).2) = w2 := by
        rw [ι.symm_apply_eq]
        exact Prod.ext (le_antisymm (hxB w2) h2'.1) rfl
      refine ⟨(ι.symm ((ι w1).1, (ι w2).2) : C), ?_, ?_⟩
      · have := glbE (ι.symm ((ι w1).1, (ι w2).2))
        simp only [OrderIso.apply_symm_apply] at this
        rw [hw1] at this; exact this
      · have := glbE' (ι.symm ((ι w1).1, (ι w2).2))
        simp only [OrderIso.apply_symm_apply] at this
        rw [hw2] at this; exact this
    · intro g g' h h' hg hg' hh hh' hgg hhh
      rw [hg.unique (glbE w1), hg'.unique (glbE w2)] at hgg
      rw [hh.unique (glbE' w1), hh'.unique (glbE' w2)] at hhh
      have hgg' : ι.symm ((ι w1).1, (ι bS).2) ≤ ι.symm ((ι w2).1, (ι bS).2) := hgg
      have hhh' : ι.symm ((ι bS).1, (ι w1).2) ≤ ι.symm ((ι bS).1, (ι w2).2) := hhh
      rw [ι.symm.le_iff_le] at hgg' hhh'
      show w1 ≤ w2
      rw [← ι.le_iff_le]
      exact ⟨hgg'.1, hhh'.2⟩
  have hDecC : ∀ w1 w2 : C, DecAt (e : C) (e' : C) w1 w2 := by
    by_contra hn
    push_neg at hn
    obtain ⟨w1, h1, w2, h2, hw⟩ := hdec e e' e.2 e'.2 hn
    exact hw (hDec ⟨w1, h1⟩ ⟨w2, h2⟩)
  obtain ⟨iso⟩ := dec_nonempty_iso (e : C) (e' : C) hDecC
  rcases hI _ _ ⟨iso⟩ with h | h
  · left
    have he0 : (e : C) = ⊥ := congrArg Subtype.val
      (Subsingleton.elim (⟨e, le_rfl⟩ : Set.Iic (e : C)) ⟨⊥, bot_le⟩)
    have he0' : e = bS := Subtype.ext he0
    have hxx : (ι tS).1 = (ι bS).1 := by
      have := congrArg (fun s => (ι s).1) he0'
      simp only [hιe] at this
      exact this
    have hx : ∀ x : X, x = (ι bS).1 := by
      intro x
      apply le_antisymm
      · have := hxT (ι.symm (x, (ι bS).2))
        simp only [OrderIso.apply_symm_apply] at this
        rw [← hxx]; exact this
      · have := hxB (ι.symm (x, (ι bS).2))
        simp only [OrderIso.apply_symm_apply] at this
        exact this
    exact ⟨fun x x' => (hx x).trans (hx x').symm⟩
  · right
    have he0 : (e' : C) = ⊥ := congrArg Subtype.val
      (Subsingleton.elim (⟨e', le_rfl⟩ : Set.Iic (e' : C)) ⟨⊥, bot_le⟩)
    have he0' : e' = bS := Subtype.ext he0
    have hyy : (ι tS).2 = (ι bS).2 := by
      have := congrArg (fun s => (ι s).2) he0'
      simp only [hιe'] at this
      exact this
    have hy : ∀ y : Y, y = (ι bS).2 := by
      intro y
      apply le_antisymm
      · have := hyT (ι.symm ((ι bS).1, y))
        simp only [OrderIso.apply_symm_apply] at this
        rw [← hyy]; exact this
      · have := hyB (ι.symm ((ι bS).1, y))
        simp only [OrderIso.apply_symm_apply] at this
        exact this
    exact ⟨fun y y' => (hy y).trans (hy y').symm⟩

end

end MO497841

-- ===== module Clo =====
/-!
# §7 part 2: countable closure and the proof of `StarDist`

Close a countable seed under all operations in the sum type `A ⊕ B ⊕ C ⊕ A^C ⊕ B^C`, then apply
`abstract_star` to the countable sub-structure.
-/

namespace MO497841

open Classical

/-! ## Generic countable closure -/

section clo

variable {S : Type} (F : ℕ → S → S → S → List S) (T0 : Set S)

def cloIter : ℕ → Set S
  | 0 => T0
  | n + 1 => cloIter n ∪
      {w | ∃ j, ∃ x ∈ cloIter n, ∃ y ∈ cloIter n, ∃ z ∈ cloIter n, w ∈ F j x y z}

def clo : Set S := ⋃ n, cloIter F T0 n

theorem cloIter_mono : Monotone (cloIter F T0) :=
  monotone_nat_of_le_succ fun _ => Set.subset_union_left

theorem cloIter_countable (h0 : T0.Countable) (n : ℕ) : (cloIter F T0 n).Countable := by
  induction n with
  | zero => exact h0
  | succ n ih =>
    apply ih.union
    have hsub : {w | ∃ j, ∃ x ∈ cloIter F T0 n, ∃ y ∈ cloIter F T0 n, ∃ z ∈ cloIter F T0 n,
        w ∈ F j x y z} ⊆ ⋃ j, ⋃ x ∈ cloIter F T0 n, ⋃ y ∈ cloIter F T0 n,
          ⋃ z ∈ cloIter F T0 n, {w | w ∈ F j x y z} := by
      rintro w ⟨j, x, hx, y, hy, z, hz, hw⟩
      simp only [Set.mem_iUnion]
      exact ⟨j, x, hx, y, hy, z, hz, hw⟩
    refine Set.Countable.mono hsub ?_
    exact Set.countable_iUnion fun j => ih.biUnion fun x _ => ih.biUnion fun y _ =>
      ih.biUnion fun z _ => (List.finite_toSet (F j x y z)).countable

theorem clo_countable (h0 : T0.Countable) : (clo F T0).Countable :=
  Set.countable_iUnion (cloIter_countable F T0 h0)

theorem seed_sub_clo {x : S} (hx : x ∈ T0) : x ∈ clo F T0 := Set.mem_iUnion.2 ⟨0, hx⟩

theorem clo_closed (j : ℕ) {x y z w : S} (hx : x ∈ clo F T0) (hy : y ∈ clo F T0)
    (hz : z ∈ clo F T0) (hw : w ∈ F j x y z) : w ∈ clo F T0 := by
  obtain ⟨a, ha⟩ := Set.mem_iUnion.1 hx
  obtain ⟨b, hb⟩ := Set.mem_iUnion.1 hy
  obtain ⟨c, hc⟩ := Set.mem_iUnion.1 hz
  refine Set.mem_iUnion.2 ⟨max a (max b c) + 1, Or.inr ⟨j, x,
    cloIter_mono F T0 (le_max_left _ _) ha,
    y, cloIter_mono F T0 (le_trans (le_max_left b c) (le_max_right _ _)) hb,
    z, cloIter_mono F T0 (le_trans (le_max_right b c) (le_max_right _ _)) hc, hw⟩⟩

end clo

/-! ## Pointwise distributivity and bounded subtypes -/

instance instDistribLatticeOrderHom' {C A : Type} [Preorder C] [DistribLattice A] :
    DistribLattice (C →o A) :=
  { OrderHom.lattice with le_sup_inf := fun _ _ _ _ => le_sup_inf }

/-- Bounded order on a subtype containing `⊥` and `⊤`. -/
def subBO {α : Type} [Preorder α] [BoundedOrder α] (p : α → Prop) (ht : p ⊤) (hb : p ⊥) :
    BoundedOrder {x // p x} where
  top := ⟨⊤, ht⟩
  le_top x := (le_top : x.1 ≤ ⊤)
  bot := ⟨⊥, hb⟩
  bot_le x := (bot_le : ⊥ ≤ x.1)

/-- `⊤` on `↑c ∖ c`, `⊥` elsewhere. -/
noncomputable def upS {C A : Type} [PartialOrder C] [PartialOrder A] [BoundedOrder A] (c : C) :
    C →o A :=
  ⟨fun d => if c < d then ⊤ else ⊥, by
    intro d d' h
    by_cases hd : c < d
    · have hd' : c < d' := lt_of_lt_of_le hd h
      simp only [hd, hd', if_true]; exact le_rfl
    · by_cases hd' : c < d'
      · simp only [hd, hd', if_true, if_false]; exact bot_le
      · simp only [hd, hd', if_false]; exact le_rfl⟩

theorem upS_apply {C A : Type} [PartialOrder C] [PartialOrder A] [BoundedOrder A] (c d : C) :
    (upS c : C →o A) d = if c < d then ⊤ else ⊥ := rfl

/-! ## The closure for a given `φ` -/

section inst

variable {A B C : Type} [DistribLattice A] [BoundedOrder A] [DistribLattice B] [BoundedOrder B]
  [PartialOrder C] [BoundedOrder C]

abbrev Sm (A B C : Type) [Preorder C] [Preorder A] [Preorder B] :=
  A ⊕ B ⊕ C ⊕ (C →o A) ⊕ (C →o B)

def iA (a : A) : Sm A B C := Sum.inl a
def iB (b : B) : Sm A B C := Sum.inr (Sum.inl b)
def iC (c : C) : Sm A B C := Sum.inr (Sum.inr (Sum.inl c))
def iK (k : C →o A) : Sm A B C := Sum.inr (Sum.inr (Sum.inr (Sum.inl k)))
def iD (m : C →o B) : Sm A B C := Sum.inr (Sum.inr (Sum.inr (Sum.inr m)))

theorem iC_injective : Function.Injective (iC : C → Sm A B C) := by
  intro c c' h
  simpa [iC] using h

noncomputable def sepw {E : Type} [PartialOrder E] (k k' : C →o E) : C :=
  if h : ∃ c, ¬ k c ≤ k' c then h.choose else ⊥

theorem sepw_spec {E : Type} [PartialOrder E] {k k' : C →o E} (h : ¬ k ≤ k') :
    ¬ k (sepw k k') ≤ k' (sepw k k') := by
  have h' : ∃ c, ¬ k c ≤ k' c := by
    by_contra hn
    push_neg at hn
    exact h hn
  unfold sepw; rw [dif_pos h']; exact h'.choose_spec

noncomputable def decw (e e' : C) : C × C :=
  if h : ∃ w1 w2, ¬ DecAt e e' w1 w2 then (h.choose, h.choose_spec.choose) else (⊥, ⊥)

theorem decw_spec {e e' : C} (h : ∃ w1 w2, ¬ DecAt e e' w1 w2) :
    ¬ DecAt e e' (decw e e').1 (decw e e').2 := by
  unfold decw; rw [dif_pos h]; exact h.choose_spec.choose_spec

noncomputable def glbw (c e g : C) : C :=
  if h : ∃ h, h ≤ c ∧ h ≤ e ∧ ¬ h ≤ g then h.choose else ⊥

theorem glbw_spec {c e g : C} (h : ∃ h, h ≤ c ∧ h ≤ e ∧ ¬ h ≤ g) :
    glbw c e g ≤ c ∧ glbw c e g ≤ e ∧ ¬ glbw c e g ≤ g := by
  unfold glbw; rw [dif_pos h]; exact h.choose_spec

variable (φ : (C →o A) ≃o (C →o B)) (f : C →o A) (U : UpperSet C)

def gA : Sm A B C → List A
  | Sum.inl a => [a]
  | _ => []
def gB : Sm A B C → List B
  | Sum.inr (Sum.inl b) => [b]
  | _ => []
def gC : Sm A B C → List C
  | Sum.inr (Sum.inr (Sum.inl c)) => [c]
  | _ => []
def gK : Sm A B C → List (C →o A)
  | Sum.inr (Sum.inr (Sum.inr (Sum.inl k))) => [k]
  | _ => []
def gD : Sm A B C → List (C →o B)
  | Sum.inr (Sum.inr (Sum.inr (Sum.inr m))) => [m]
  | _ => []

/-- The closure operations, indexed by `ℕ`. -/
noncomputable def Fop : ℕ → Sm A B C → Sm A B C → Sm A B C → List (Sm A B C)
  | 0, x, _, _ => (gA x).map fun a => iK (OrderHom.const C a)
  | 1, x, _, _ => (gB x).map fun b => iD (OrderHom.const C b)
  | 2, x, _, _ => (gC x).flatMap fun c => [iK (upAt c ⊤), iK (upS c), iD (upAt c ⊤), iD (upS c)]
  | 3, x, _, _ => (gK x).map fun k => iD (φ k)
  | 4, x, _, _ => (gD x).map fun m => iK (φ.symm m)
  | 5, x, y, _ => (gA x).flatMap fun a => (gA y).flatMap fun a' => [iA (a ⊓ a'), iA (a ⊔ a')]
  | 6, x, y, _ => (gB x).flatMap fun b => (gB y).flatMap fun b' => [iB (b ⊓ b'), iB (b ⊔ b')]
  | 7, x, y, _ => (gC x).flatMap fun e => (gC y).flatMap fun e' =>
      [iC (decw e e').1, iC (decw e e').2]
  | 8, x, y, _ => (gK x).flatMap fun k => (gK y).flatMap fun k' =>
      [iK (k ⊓ k'), iK (k ⊔ k'), iC (sepw k k')]
  | 9, x, y, _ => (gD x).flatMap fun m => (gD y).flatMap fun m' =>
      [iD (m ⊓ m'), iD (m ⊔ m'), iC (sepw m m')]
  | 10, x, y, _ => (gK x).flatMap fun k => (gC y).map fun c => iA (k c)
  | 11, x, y, _ => (gD x).flatMap fun m => (gC y).map fun c => iB (m c)
  | 12, x, y, z => (gC x).flatMap fun c => (gC y).flatMap fun e => (gC z).map fun g =>
      iC (glbw c e g)
  | _, _, _, _ => []

noncomputable def seedL : List (Sm A B C) :=
  [iC ⊥, iC ⊤, iA ⊥, iA ⊤, iB ⊥, iB ⊤, iK ⊥, iK ⊤, iD ⊥, iD ⊤, iK f, iK (ind U)]

noncomputable def Nset : Set (Sm A B C) := clo (Fop φ) {x | x ∈ seedL f U}

theorem Nset_countable : (Nset φ f U).Countable :=
  clo_countable _ _ (List.finite_toSet _).countable

theorem seed_mem {x : Sm A B C} (h : x ∈ seedL f U) : x ∈ Nset φ f U := seed_sub_clo _ _ h

theorem op_mem (j : ℕ) {x y z w : Sm A B C} (hx : x ∈ Nset φ f U) (hy : y ∈ Nset φ f U)
    (hz : z ∈ Nset φ f U) (hw : w ∈ Fop φ j x y z) : w ∈ Nset φ f U :=
  clo_closed _ _ j hx hy hz hw

end inst

end MO497841

-- ===== module Clo2 =====
/-!
# §7 part 3: closure properties of `Nset` and the proof of `StarDist`
-/

namespace MO497841

open Classical

section mem

variable {A B C : Type} [DistribLattice A] [BoundedOrder A] [DistribLattice B] [BoundedOrder B]
  [PartialOrder C] [BoundedOrder C] (φ : (C →o A) ≃o (C →o B)) (f : C →o A) (U : UpperSet C)


variable {φ f U}

theorem memA_inf {a a' : A} (ha : iA (B := B) (C := C) a ∈ Nset φ f U)
    (ha' : iA (B := B) (C := C) a' ∈ Nset φ f U) : iA (B := B) (C := C) (a ⊓ a') ∈ Nset φ f U :=
  op_mem φ f U 5 ha ha' ha (by simp [Fop, gA, iA])
theorem memA_sup {a a' : A} (ha : iA (B := B) (C := C) a ∈ Nset φ f U)
    (ha' : iA (B := B) (C := C) a' ∈ Nset φ f U) : iA (B := B) (C := C) (a ⊔ a') ∈ Nset φ f U :=
  op_mem φ f U 5 ha ha' ha (by simp [Fop, gA, iA])
theorem memB_inf {b b' : B} (hb : iB (A := A) (C := C) b ∈ Nset φ f U)
    (hb' : iB (A := A) (C := C) b' ∈ Nset φ f U) : iB (A := A) (C := C) (b ⊓ b') ∈ Nset φ f U :=
  op_mem φ f U 6 hb hb' hb (by simp [Fop, gB, iB])
theorem memB_sup {b b' : B} (hb : iB (A := A) (C := C) b ∈ Nset φ f U)
    (hb' : iB (A := A) (C := C) b' ∈ Nset φ f U) : iB (A := A) (C := C) (b ⊔ b') ∈ Nset φ f U :=
  op_mem φ f U 6 hb hb' hb (by simp [Fop, gB, iB])
theorem memK_inf {k k' : C →o A} (hk : iK (B := B) k ∈ Nset φ f U)
    (hk' : iK (B := B) k' ∈ Nset φ f U) : iK (B := B) (k ⊓ k') ∈ Nset φ f U :=
  op_mem φ f U 8 hk hk' hk (by simp [Fop, gK, iK])
theorem memK_sup {k k' : C →o A} (hk : iK (B := B) k ∈ Nset φ f U)
    (hk' : iK (B := B) k' ∈ Nset φ f U) : iK (B := B) (k ⊔ k') ∈ Nset φ f U :=
  op_mem φ f U 8 hk hk' hk (by simp [Fop, gK, iK])
theorem memC_sepK {k k' : C →o A} (hk : iK (B := B) k ∈ Nset φ f U)
    (hk' : iK (B := B) k' ∈ Nset φ f U) : iC (A := A) (B := B) (sepw k k') ∈ Nset φ f U :=
  op_mem φ f U 8 hk hk' hk (by simp [Fop, gK, iK, iC])
theorem memD_inf {m m' : C →o B} (hm : iD (A := A) m ∈ Nset φ f U)
    (hm' : iD (A := A) m' ∈ Nset φ f U) : iD (A := A) (m ⊓ m') ∈ Nset φ f U :=
  op_mem φ f U 9 hm hm' hm (by simp [Fop, gD, iD])
theorem memD_sup {m m' : C →o B} (hm : iD (A := A) m ∈ Nset φ f U)
    (hm' : iD (A := A) m' ∈ Nset φ f U) : iD (A := A) (m ⊔ m') ∈ Nset φ f U :=
  op_mem φ f U 9 hm hm' hm (by simp [Fop, gD, iD])
theorem memC_sepD {m m' : C →o B} (hm : iD (A := A) m ∈ Nset φ f U)
    (hm' : iD (A := A) m' ∈ Nset φ f U) : iC (A := A) (B := B) (sepw m m') ∈ Nset φ f U :=
  op_mem φ f U 9 hm hm' hm (by simp [Fop, gD, iD, iC])
theorem memA_eval {k : C →o A} {c : C} (hk : iK (B := B) k ∈ Nset φ f U)
    (hc : iC (A := A) (B := B) c ∈ Nset φ f U) : iA (B := B) (C := C) (k c) ∈ Nset φ f U :=
  op_mem φ f U 10 hk hc hk (by simp [Fop, gK, gC, iK, iC, iA])
theorem memB_eval {m : C →o B} {c : C} (hm : iD (A := A) m ∈ Nset φ f U)
    (hc : iC (A := A) (B := B) c ∈ Nset φ f U) : iB (A := A) (C := C) (m c) ∈ Nset φ f U :=
  op_mem φ f U 11 hm hc hm (by simp [Fop, gD, gC, iD, iC, iB])
theorem memK_const {a : A} (ha : iA (B := B) (C := C) a ∈ Nset φ f U) :
    iK (B := B) (OrderHom.const C a) ∈ Nset φ f U :=
  op_mem φ f U 0 ha ha ha (by simp [Fop, gA, iA, iK])
theorem memD_const {b : B} (hb : iB (A := A) (C := C) b ∈ Nset φ f U) :
    iD (A := A) (OrderHom.const C b) ∈ Nset φ f U :=
  op_mem φ f U 1 hb hb hb (by simp [Fop, gB, iB, iD])
theorem memK_up {c : C} (hc : iC (A := A) (B := B) c ∈ Nset φ f U) :
    iK (B := B) (upAt c ⊤) ∈ Nset φ f U := op_mem φ f U 2 hc hc hc (by simp [Fop, gC, iC, iK, iD])
theorem memK_upS {c : C} (hc : iC (A := A) (B := B) c ∈ Nset φ f U) :
    iK (B := B) (upS c) ∈ Nset φ f U := op_mem φ f U 2 hc hc hc (by simp [Fop, gC, iC, iK, iD])
theorem memD_up {c : C} (hc : iC (A := A) (B := B) c ∈ Nset φ f U) :
    iD (A := A) (upAt c ⊤) ∈ Nset φ f U := op_mem φ f U 2 hc hc hc (by simp [Fop, gC, iC, iK, iD])
theorem memD_upS {c : C} (hc : iC (A := A) (B := B) c ∈ Nset φ f U) :
    iD (A := A) (upS c) ∈ Nset φ f U := op_mem φ f U 2 hc hc hc (by simp [Fop, gC, iC, iK, iD])
theorem memD_phi {k : C →o A} (hk : iK (B := B) k ∈ Nset φ f U) :
    iD (A := A) (φ k) ∈ Nset φ f U := op_mem φ f U 3 hk hk hk (by simp [Fop, gK, iK, iD])
theorem memK_phiSymm {m : C →o B} (hm : iD (A := A) m ∈ Nset φ f U) :
    iK (B := B) (φ.symm m) ∈ Nset φ f U := op_mem φ f U 4 hm hm hm (by simp [Fop, gD, iD, iK])
theorem memC_decw1 {e e' : C} (he : iC (A := A) (B := B) e ∈ Nset φ f U)
    (he' : iC (A := A) (B := B) e' ∈ Nset φ f U) :
    iC (A := A) (B := B) (decw e e').1 ∈ Nset φ f U := op_mem φ f U 7 he he' he (by simp [Fop, gC, iC])
theorem memC_decw2 {e e' : C} (he : iC (A := A) (B := B) e ∈ Nset φ f U)
    (he' : iC (A := A) (B := B) e' ∈ Nset φ f U) :
    iC (A := A) (B := B) (decw e e').2 ∈ Nset φ f U := op_mem φ f U 7 he he' he (by simp [Fop, gC, iC])
theorem memC_glbw {c e g : C} (hc : iC (A := A) (B := B) c ∈ Nset φ f U)
    (he : iC (A := A) (B := B) e ∈ Nset φ f U) (hg : iC (A := A) (B := B) g ∈ Nset φ f U) :
    iC (A := A) (B := B) (glbw c e g) ∈ Nset φ f U := op_mem φ f U 12 hc he hg (by simp [Fop, gC, iC])

variable (φ f U)

theorem memC_bot : iC (A := A) (B := B) (⊥ : C) ∈ Nset φ f U := seed_mem φ f U (by simp [seedL])
theorem memC_top : iC (A := A) (B := B) (⊤ : C) ∈ Nset φ f U := seed_mem φ f U (by simp [seedL])
theorem memA_bot : iA (B := B) (C := C) (⊥ : A) ∈ Nset φ f U := seed_mem φ f U (by simp [seedL])
theorem memA_top : iA (B := B) (C := C) (⊤ : A) ∈ Nset φ f U := seed_mem φ f U (by simp [seedL])
theorem memB_bot : iB (A := A) (C := C) (⊥ : B) ∈ Nset φ f U := seed_mem φ f U (by simp [seedL])
theorem memB_top : iB (A := A) (C := C) (⊤ : B) ∈ Nset φ f U := seed_mem φ f U (by simp [seedL])
theorem memK_bot : iK (B := B) (⊥ : C →o A) ∈ Nset φ f U := seed_mem φ f U (by simp [seedL])
theorem memK_top : iK (B := B) (⊤ : C →o A) ∈ Nset φ f U := seed_mem φ f U (by simp [seedL])
theorem memK_f : iK (B := B) f ∈ Nset φ f U := seed_mem φ f U (by simp [seedL])
theorem memK_ind : iK (B := B) (ind U : C →o A) ∈ Nset φ f U :=
  seed_mem φ f U (by simp [seedL])

end mem

end MO497841

-- ===== module Star =====
/-!
# §7 part 4: the two sides on the countable sub-structure, and `StarDist`
-/

namespace MO497841

open Classical

section sides

variable {A B C : Type} [DistribLattice A] [BoundedOrder A] [DistribLattice B] [BoundedOrder B]
  [PartialOrder C] [BoundedOrder C] (φ : (C →o A) ≃o (C →o B)) (f : C →o A) (U : UpperSet C)

abbrev TA := {a : A // iA (B := B) (C := C) a ∈ Nset φ f U}
abbrev TB := {b : B // iB (A := A) (C := C) b ∈ Nset φ f U}
abbrev TK := {k : C →o A // iK (B := B) k ∈ Nset φ f U}
abbrev TC := ↥{c : C | iC (A := A) (B := B) c ∈ Nset φ f U}

instance instDLTA : DistribLattice (TA φ f U) :=
  Subtype.distribLattice (fun _ _ hs ht => memA_sup hs ht) (fun _ _ hs ht => memA_inf hs ht)
instance instBOTA : BoundedOrder (TA φ f U) := subBO _ (memA_top φ f U) (memA_bot φ f U)
instance instDLTB : DistribLattice (TB φ f U) :=
  Subtype.distribLattice (fun _ _ hs ht => memB_sup hs ht) (fun _ _ hs ht => memB_inf hs ht)
instance instBOTB : BoundedOrder (TB φ f U) := subBO _ (memB_top φ f U) (memB_bot φ f U)
instance instDLTK : DistribLattice (TK φ f U) :=
  Subtype.distribLattice (fun _ _ hs ht => memK_sup hs ht) (fun _ _ hs ht => memK_inf hs ht)
instance instBOTK : BoundedOrder (TK φ f U) := subBO _ (memK_top φ f U) (memK_bot φ f U)
instance instBOTC : BoundedOrder (TC φ f U) := subBO _ (memC_top φ f U) (memC_bot φ f U)

instance instCountableTC : Countable (TC φ f U) :=
  ((Nset_countable φ f U).preimage iC_injective).to_subtype

/-- The K-side: evaluation of maps `C → A`. -/
noncomputable def sideK : Side (TK φ f U) (TC φ f U) (TA φ f U) where
  ev c :=
    { toFun := fun k => ⟨k.1 c.1, memA_eval k.2 c.2⟩
      map_sup' := fun _ _ => Subtype.ext rfl
      map_inf' := fun _ _ => Subtype.ext rfl
      map_top' := Subtype.ext rfl
      map_bot' := Subtype.ext rfl }
  ev_mono := fun hcd k => k.1.monotone hcd
  cst :=
    { toFun := fun a => ⟨OrderHom.const C a.1, memK_const a.2⟩
      map_sup' := fun _ _ => Subtype.ext rfl
      map_inf' := fun _ _ => Subtype.ext rfl
      map_top' := Subtype.ext rfl
      map_bot' := Subtype.ext rfl }
  ev_cst := fun _ _ => Subtype.ext rfl
  ind c := ⟨upAt c.1 ⊤, memK_up c.2⟩
  ev_ind := fun c d => by
    split_ifs with h
    · exact Subtype.ext (if_pos h)
    · exact Subtype.ext (if_neg h)
  indS c := ⟨upS c.1, memK_upS c.2⟩
  ev_indS := fun c d => by
    split_ifs with h
    · exact Subtype.ext (if_pos h)
    · exact Subtype.ext (if_neg h)
  sep := by
    intro k k' h
    by_contra hkk
    have hkk' : ¬ k.1 ≤ k'.1 := hkk
    exact sepw_spec hkk' (h ⟨sepw k.1 k'.1, memC_sepK k.2 k'.2⟩)

/-- The Δ-side: evaluation after `φ`. -/
noncomputable def sideD : Side (TK φ f U) (TC φ f U) (TB φ f U) where
  ev d :=
    { toFun := fun k => ⟨(φ k.1) d.1, memB_eval (memD_phi k.2) d.2⟩
      map_sup' := fun k k' => Subtype.ext (by
        show (φ (k.1 ⊔ k'.1)) d.1 = (φ k.1) d.1 ⊔ (φ k'.1) d.1
        rw [OrderIso.map_sup]; rfl)
      map_inf' := fun k k' => Subtype.ext (by
        show (φ (k.1 ⊓ k'.1)) d.1 = (φ k.1) d.1 ⊓ (φ k'.1) d.1
        rw [OrderIso.map_inf]; rfl)
      map_top' := Subtype.ext (by
        show (φ ⊤) d.1 = ⊤
        rw [OrderIso.map_top]; rfl)
      map_bot' := Subtype.ext (by
        show (φ ⊥) d.1 = ⊥
        rw [OrderIso.map_bot]; rfl) }
  ev_mono := fun hcd k => (φ k.1).monotone hcd
  cst :=
    { toFun := fun b => ⟨φ.symm (OrderHom.const C b.1), memK_phiSymm (memD_const b.2)⟩
      map_sup' := fun b b' => Subtype.ext (by
        show φ.symm (OrderHom.const C (b.1 ⊔ b'.1)) =
          φ.symm (OrderHom.const C b.1) ⊔ φ.symm (OrderHom.const C b'.1)
        rw [← OrderIso.map_sup]; rfl)
      map_inf' := fun b b' => Subtype.ext (by
        show φ.symm (OrderHom.const C (b.1 ⊓ b'.1)) =
          φ.symm (OrderHom.const C b.1) ⊓ φ.symm (OrderHom.const C b'.1)
        rw [← OrderIso.map_inf]; rfl)
      map_top' := Subtype.ext (by
        show φ.symm (OrderHom.const C ⊤) = ⊤
        exact φ.symm.map_top)
      map_bot' := Subtype.ext (by
        show φ.symm (OrderHom.const C ⊥) = ⊥
        exact φ.symm.map_bot) }
  ev_cst := fun d b => Subtype.ext (by
    show (φ (φ.symm (OrderHom.const C b.1))) d.1 = b.1
    rw [OrderIso.apply_symm_apply]; rfl)
  ind c := ⟨φ.symm (upAt c.1 ⊤), memK_phiSymm (memD_up c.2)⟩
  ev_ind := fun c d => by
    split_ifs with h
    · apply Subtype.ext
      show (φ (φ.symm (upAt c.1 ⊤))) d.1 = ⊤
      rw [OrderIso.apply_symm_apply]; exact if_pos h
    · apply Subtype.ext
      show (φ (φ.symm (upAt c.1 ⊤))) d.1 = ⊥
      rw [OrderIso.apply_symm_apply]; exact if_neg h
  indS c := ⟨φ.symm (upS c.1), memK_phiSymm (memD_upS c.2)⟩
  ev_indS := fun c d => by
    split_ifs with h
    · apply Subtype.ext
      show (φ (φ.symm (upS c.1))) d.1 = ⊤
      rw [OrderIso.apply_symm_apply]; exact if_pos h
    · apply Subtype.ext
      show (φ (φ.symm (upS c.1))) d.1 = ⊥
      rw [OrderIso.apply_symm_apply]; exact if_neg h
  sep := by
    intro k k' h
    by_contra hkk
    have hkk' : ¬ φ k.1 ≤ φ k'.1 := fun h' => hkk (φ.le_iff_le.1 h')
    exact sepw_spec hkk' (h ⟨sepw (φ k.1) (φ k'.1), memC_sepD (memD_phi k.2) (memD_phi k'.2)⟩)

end sides

/-- §6–§7: (★) for bounded distributive lattices, for every bounded, nontrivial, directly
indecomposable `C` (chain-finiteness is not needed here). -/
theorem starDist_proof (C : Type) [PartialOrder C] [BoundedOrder C] (hI : DirIndec C)
    (hNt : Nontrivial C) : StarDist C := by
  intro A B _ _ _ _ φ f hf hf0 hf1 U
  obtain ⟨b, hb⟩ := hf
  have hIN : DirIndec (TC φ f U) := by
    refine dirIndec_sub hI _ (memC_bot φ f U) (memC_top φ f U) ?_ ?_
    · intro c e g hc he hg hgc hge hng
      have hex : ∃ h, h ≤ c ∧ h ≤ e ∧ ¬ h ≤ g := by
        by_contra hn
        push_neg at hn
        exact hng ⟨⟨hgc, hge⟩, hn⟩
      exact ⟨glbw c e g, memC_glbw hc he hg, glbw_spec hex⟩
    · intro e e' he he' hex
      exact ⟨_, memC_decw1 he he', _, memC_decw2 he he', decw_spec hex⟩
  have hN : (⊥ : TC φ f U) ≠ ⊤ := fun h => bot_ne_top (congrArg Subtype.val h)
  have hfb : (⟨f, memK_f φ f U⟩ : TK φ f U) =
      (sideD φ f U).cst ⟨(φ f) ⊥, memB_eval (memD_phi (memK_f φ f U)) (memC_bot φ f U)⟩ := by
    apply Subtype.ext
    show f = φ.symm (OrderHom.const C ((φ f) ⊥))
    rw [hb]
    exact (φ.symm_apply_eq.2 hb.symm).symm
  have hU : ∀ c : TC φ f U, (sideK φ f U).ev c ⟨ind U, memK_ind φ f U⟩ =
      if c ∈ {c : TC φ f U | c.1 ∈ U} then ⊤ else ⊥ := by
    intro c
    split_ifs with h
    · exact Subtype.ext (ind_of_mem h)
    · exact Subtype.ext (ind_of_not_mem h)
  obtain ⟨b', hb'⟩ := abstract_star (sideK φ f U) (sideD φ f U) hIN hN ⟨f, memK_f φ f U⟩
    (Subtype.ext hf1) (Subtype.ext hf0) _ hfb ⟨ind U, memK_ind φ f U⟩ _ hU
  have h1 : (ind U : C →o A) = φ.symm (OrderHom.const C b'.1) := congrArg Subtype.val hb'
  exact ⟨b'.1, (φ.symm_apply_eq.1 h1.symm).symm⟩

end MO497841

-- ===== module Main =====
/-!
# mo-497841 — assembly. Proved: §1 (Factor), §4 (JM1, Local, JM2, JM3), §5 (DM, Neut).
§6–§7: Gen, RS, Fib, Indec, Clo, Clo2, Star.
-/

namespace MO497841

/-- §6–§7 (leaf). -/
theorem starDist (C : Type) [PartialOrder C] [BoundedOrder C] (hC : ChainsFinite C)
    (hI : DirIndec C) (hN : Nontrivial C) : StarDist C :=
  starDist_proof C hI hN

/-- §5 (proved in DM.lean + Neut.lean). -/
theorem star_of_starDist (C : Type) [PartialOrder C] [BoundedOrder C] (h : StarDist C) :
    Star C :=
  star_of_starLat C (starLat_of_starDist C h)

theorem cancels_of_indec (C : Type) [PartialOrder C] [BoundedOrder C] (hC : ChainsFinite C)
    (hI : DirIndec C) (hN : Nontrivial C) : Cancels C := by
  intro A B _ _ _ _ ⟨φ⟩
  have hS : Star C := star_of_starDist C (starDist C hC hI hN)
  exact jm' φ (stepOne_of_star' hS φ) (stepOne_of_star' hS φ.symm)

theorem solution : ∀ (A B C : Type) [PartialOrder A] [BoundedOrder A] [PartialOrder B]
    [BoundedOrder B] [PartialOrder C] [BoundedOrder C], ChainsFinite C →
    Nonempty ((C →o A) ≃o (C →o B)) → Nonempty (A ≃o B) := by
  intro A B C _ _ _ _ _ _ hC h
  exact cancels_of_factor' cancels_of_indec C hC A B h

end MO497841

theorem OMA.solution : type_of% @OMA.S_mo_497841.main := MO497841.solution
