import OMAStatements.S_mo_358124
import Mathlib.Order.Filter.Ultrafilter.Basic
import Mathlib.Data.Fintype.EquivFin
import Mathlib.Data.Fintype.Pi

open OMA.S_mo_358124

namespace OMA.P_mo_358124

/-! ### Section 0: Group, Action, and Homomorphism Helpers -/

lemma mul_inv_cancel_left (G : ProfiniteGrp) (a b : G.carrier) :
    G.mul (G.inv a) (G.mul a b) = b := by
  rw [← G.mul_assoc, G.inv_mul_cancel, G.one_mul]

lemma mul_inv_cancel (G : ProfiniteGrp) (a : G.carrier) :
    G.mul a (G.inv a) = G.one := by
  have h1 : G.mul (G.inv (G.inv a)) (G.inv a) = G.one := G.inv_mul_cancel (G.inv a)
  have h2 : G.mul (G.inv (G.inv a)) (G.mul (G.inv a) a) = G.mul (G.inv (G.inv a)) G.one := by
    rw [G.inv_mul_cancel]
  rw [← G.mul_assoc, h1, G.one_mul, G.mul_one] at h2
  calc G.mul a (G.inv a)
      = G.mul (G.inv (G.inv a)) (G.inv a) := congrArg (fun x => G.mul x (G.inv a)) h2
    _ = G.one := h1

lemma inv_inv (G : ProfiniteGrp) (a : G.carrier) : G.inv (G.inv a) = a := by
  have h : G.mul (G.inv (G.inv a)) (G.mul (G.inv a) a) = G.mul (G.inv (G.inv a)) G.one := by
    rw [G.inv_mul_cancel]
  rw [← G.mul_assoc, G.inv_mul_cancel, G.one_mul, G.mul_one] at h
  exact h.symm

lemma inv_one (G : ProfiniteGrp) : G.inv G.one = G.one := by
  simpa [G.mul_one] using G.inv_mul_cancel G.one

lemma inv_mul (G : ProfiniteGrp) (a b : G.carrier) :
    G.inv (G.mul a b) = G.mul (G.inv b) (G.inv a) := by
  have h : G.mul (G.inv (G.mul a b)) (G.mul (G.mul a b) (G.mul (G.inv b) (G.inv a))) =
      G.mul (G.inv (G.mul a b)) G.one := by
    rw [G.mul_assoc a b, ← G.mul_assoc b (G.inv b) (G.inv a), mul_inv_cancel, G.one_mul,
      mul_inv_cancel]
  rw [← G.mul_assoc, G.inv_mul_cancel, G.one_mul, G.mul_one] at h
  exact h.symm

lemma mul_inv_cancel_right (G : ProfiniteGrp) (a b : G.carrier) :
    G.mul (G.mul a b) (G.inv b) = a := by
  rw [G.mul_assoc, mul_inv_cancel, G.mul_one]

lemma inv_mul_cancel_right (G : ProfiniteGrp) (a b : G.carrier) :
    G.mul (G.mul a (G.inv b)) b = a := by
  rw [G.mul_assoc, G.inv_mul_cancel, G.mul_one]

lemma mul_inv_cancel_left' (G : ProfiniteGrp) (a b : G.carrier) :
    G.mul a (G.mul (G.inv a) b) = b := by
  rw [← G.mul_assoc, mul_inv_cancel, G.one_mul]

lemma eq_of_inv_mul_eq_one (G : ProfiniteGrp) {a b : G.carrier}
    (h : G.mul (G.inv a) b = G.one) : a = b := by
  have h' := congrArg (G.mul a) h
  rw [mul_inv_cancel_left', G.mul_one] at h'
  exact h'.symm

lemma openNormal_conj_inv (G : ProfiniteGrp) {N : G.carrier → Prop} (hN : G.IsOpenNormal N)
    (g : G.carrier) {a : G.carrier} (ha : N a) :
    N (G.mul (G.mul (G.inv g) a) g) := by
  simpa [inv_inv] using G.openNormal_conj hN (G.inv g) ha

lemma hom_map_one {G₁ G₂ : ProfiniteGrp} (p : ProfiniteGrpHom G₁ G₂) :
    p.toFun G₁.one = G₂.one := by
  have h : p.toFun G₁.one = G₂.mul (p.toFun G₁.one) (p.toFun G₁.one) := by
    calc p.toFun G₁.one
        = p.toFun (G₁.mul G₁.one G₁.one) := by rw [G₁.one_mul]
      _ = G₂.mul (p.toFun G₁.one) (p.toFun G₁.one) := p.map_mul _ _
  have h2 := congrArg (G₂.mul (G₂.inv (p.toFun G₁.one))) h
  rw [G₂.inv_mul_cancel, ← G₂.mul_assoc, G₂.inv_mul_cancel, G₂.one_mul] at h2
  exact h2.symm

lemma hom_map_inv {G₁ G₂ : ProfiniteGrp} (p : ProfiniteGrpHom G₁ G₂) (a : G₁.carrier) :
    p.toFun (G₁.inv a) = G₂.inv (p.toFun a) := by
  have h : G₂.mul (p.toFun (G₁.inv a)) (p.toFun a) = G₂.one := by
    rw [← p.map_mul, G₁.inv_mul_cancel, hom_map_one]
  have h2 := congrArg (fun x => G₂.mul x (G₂.inv (p.toFun a))) h
  rw [G₂.mul_assoc, mul_inv_cancel, G₂.mul_one, G₂.one_mul] at h2
  exact h2

lemma act_inv_eq_iff {G : ProfiniteGrp} (Y : ProFinGSet G) (g : G.carrier) (y₁ y₂ : Y.carrier) :
    Y.act (G.inv g) y₁ = y₂ ↔ Y.act g y₂ = y₁ := by
  constructor
  · intro h
    rw [← h, ← Y.act_mul, mul_inv_cancel, Y.act_one]
  · intro h
    rw [← h, ← Y.act_mul, G.inv_mul_cancel, Y.act_one]

lemma proFinGMap_ext {G : ProfiniteGrp} {Y₁ Y₂ : ProFinGSet G}
    {f₁ f₂ : ProFinGMap Y₁ Y₂} (h : f₁.toFun = f₂.toFun) : f₁ = f₂ := by
  cases f₁
  cases f₂
  simp only at h
  subst h
  rfl

lemma proFinGIso_ext {G : ProfiniteGrp} {Y₁ Y₂ : ProFinGSet G}
    {φ₁ φ₂ : ProFinGIso Y₁ Y₂} (h : φ₁.toFun = φ₂.toFun) : φ₁ = φ₂ := by
  cases φ₁ with | mk f₁ g₁ l₁ r₁ =>
  cases φ₂ with | mk f₂ g₂ l₂ r₂ =>
  simp only at h
  subst h
  have hg : g₁ = g₂ := by
    apply proFinGMap_ext
    funext y
    calc g₁.toFun y
        = g₁.toFun (f₁.toFun (g₂.toFun y)) := by rw [r₂]
      _ = g₂.toFun y := l₁ _
  subst hg
  rfl

def proFinGMapId {G : ProfiniteGrp} (Y : ProFinGSet G) : ProFinGMap Y Y where
  toFun := id
  map_act := fun _ _ => rfl
  continuous := fun _ hR => hR

def proFinGIsoId {G : ProfiniteGrp} (Y : ProFinGSet G) : ProFinGIso Y Y where
  toFun := proFinGMapId Y
  invFun := proFinGMapId Y
  left_inv := fun _ => rfl
  right_inv := fun _ => rfl

def proFinGIsoSymm {G : ProfiniteGrp} {Y₁ Y₂ : ProFinGSet G}
    (φ : ProFinGIso Y₁ Y₂) : ProFinGIso Y₂ Y₁ where
  toFun := φ.invFun
  invFun := φ.toFun
  left_inv := φ.right_inv
  right_inv := φ.left_inv

lemma autComp_assoc {G : ProfiniteGrp} {Y : ProFinGSet G}
    (a b c : ProFinGAut G Y) :
    autComp (autComp a b) c = autComp a (autComp b c) := by
  apply proFinGIso_ext
  apply proFinGMap_ext
  rfl

lemma id_autComp {G : ProfiniteGrp} {Y : ProFinGSet G} (a : ProFinGAut G Y) :
    autComp (proFinGIsoId Y) a = a := by
  apply proFinGIso_ext
  apply proFinGMap_ext
  rfl

lemma autComp_id {G : ProfiniteGrp} {Y : ProFinGSet G} (a : ProFinGAut G Y) :
    autComp a (proFinGIsoId Y) = a := by
  apply proFinGIso_ext
  apply proFinGMap_ext
  rfl

lemma autInv_comp {G : ProfiniteGrp} {Y : ProFinGSet G} (a : ProFinGAut G Y) :
    autComp (proFinGIsoSymm a) a = proFinGIsoId Y := by
  apply proFinGIso_ext
  apply proFinGMap_ext
  funext y
  exact a.left_inv y

lemma autComp_inv {G : ProfiniteGrp} {Y : ProFinGSet G} (a : ProFinGAut G Y) :
    autComp a (proFinGIsoSymm a) = proFinGIsoId Y := by
  apply proFinGIso_ext
  apply proFinGMap_ext
  funext y
  exact a.right_inv y

/-! ### Section 1: Finite Quotients and Ultrafilter Limit -/

lemma finQuot_of_finSurj {α : Type} (R : α → α → Prop)
    (hrefl : ∀ x, R x x) (hsymm : ∀ {x y}, R x y → R y x)
    (htrans : ∀ {x y z}, R x y → R y z → R x z)
    {n : Nat} (f : Fin n → α) (hf : ∀ a, ∃ i, R (f i) a) :
    ∃ (m : Nat) (q : α → Fin m),
      Function.Surjective q ∧ ∀ a b, q a = q b ↔ R a b := by
  let s : Setoid α := ⟨R, ⟨hrefl, @hsymm, @htrans⟩⟩
  let g : Fin n → Quotient s := fun i => Quotient.mk s (f i)
  have hg : Function.Surjective g := by
    intro x
    obtain ⟨a, rfl⟩ := Quotient.exists_rep x
    obtain ⟨i, hi⟩ := hf a
    exact ⟨i, Quotient.sound hi⟩
  haveI : Finite (Quotient s) := Finite.of_surjective g hg
  obtain ⟨m, ⟨e⟩⟩ := Finite.exists_equiv_fin (Quotient s)
  have hsurj : Function.Surjective (fun a => e (Quotient.mk s a)) := by
    intro j
    obtain ⟨a, ha⟩ := Quotient.exists_rep (e.symm j)
    exact ⟨a, by simp [ha]⟩
  exact ⟨m, fun a => e (Quotient.mk s a), hsurj, fun a b => e.apply_eq_iff_eq.trans Quotient.eq⟩

lemma finQuot_of_refined {α : Type} (R : α → α → Prop)
    (hrefl : ∀ x, R x x) (hsymm : ∀ {x y}, R x y → R y x)
    (htrans : ∀ {x y z}, R x y → R y z → R x z)
    {n : Nat} (q₀ : α → Fin n) (hq₀ : Function.Surjective q₀)
    (href : ∀ a b, q₀ a = q₀ b → R a b) :
    ∃ (m : Nat) (q : α → Fin m),
      Function.Surjective q ∧ ∀ a b, q a = q b ↔ R a b :=
  finQuot_of_finSurj R hrefl hsymm htrans (fun i => Classical.choose (hq₀ i))
    (fun a => ⟨q₀ a, href _ a (Classical.choose_spec (hq₀ (q₀ a)))⟩)

lemma exists_limit_of_fip (G : ProfiniteGrp) (S : Set (Set G.carrier))
    (hS : ∀ T : Finset (Set G.carrier), (↑T : Set (Set G.carrier)) ⊆ S →
      (⋂₀ (↑T : Set (Set G.carrier))).Nonempty) :
    ∃ g : G.carrier, ∀ A ∈ S, ∀ N, G.IsOpenNormal N →
      ∃ a ∈ A, N (G.mul (G.inv g) a) := by
  obtain ⟨F, hSF⟩ := Ultrafilter.exists_ultrafilter_of_finite_inter_nonempty S hS
  let q_of : ∀ N, G.IsOpenNormal N → Σ n : Nat, { q : G.carrier → Fin n //
      Function.Surjective q ∧ ∀ a b, q a = q b ↔ N (G.mul (G.inv a) b) } := fun N hN =>
    ⟨Classical.choose (G.openNormal_finIndex hN),
      ⟨Classical.choose (Classical.choose_spec (G.openNormal_finIndex hN)),
       Classical.choose_spec (Classical.choose_spec (G.openNormal_finIndex hN))⟩⟩
  let idx_of : ∀ N (hN : G.IsOpenNormal N), Fin (q_of N hN).1 := fun N hN =>
    Classical.choose (Ultrafilter.eq_pure_of_finite (F.map (q_of N hN).2.1))
  have hmem_idx : ∀ N (hN : G.IsOpenNormal N),
      { x : G.carrier | (q_of N hN).2.1 x = idx_of N hN } ∈ F := by
    intro N hN
    have hmap : F.map (q_of N hN).2.1 = pure (idx_of N hN) :=
      Classical.choose_spec (Ultrafilter.eq_pure_of_finite (F.map (q_of N hN).2.1))
    have h1 : ({idx_of N hN} : Set (Fin (q_of N hN).1)) ∈ F.map (q_of N hN).2.1 := by
      rw [hmap]
      exact Set.mem_singleton _
    exact h1
  let f : (N : G.carrier → Prop) → G.IsOpenNormal N → G.carrier := fun N hN =>
    Classical.choose (F.nonempty_of_mem (hmem_idx N hN))
  have hf_idx : ∀ N hN, (q_of N hN).2.1 (f N hN) = idx_of N hN := fun N hN =>
    Classical.choose_spec (F.nonempty_of_mem (hmem_idx N hN))
  have hcompat : ∀ N₁ (h₁ : G.IsOpenNormal N₁) N₂ (h₂ : G.IsOpenNormal N₂),
      (∀ x, N₁ x → N₂ x) → N₂ (G.mul (G.inv (f N₁ h₁)) (f N₂ h₂)) := by
    intro N₁ h₁ N₂ h₂ hsub
    have hinter : ({ x | (q_of N₁ h₁).2.1 x = idx_of N₁ h₁ } ∩
        { x | (q_of N₂ h₂).2.1 x = idx_of N₂ h₂ }) ∈ F :=
      F.inter_sets (hmem_idx N₁ h₁) (hmem_idx N₂ h₂)
    obtain ⟨z, hz₁, hz₂⟩ := F.nonempty_of_mem hinter
    have hq₁ : (q_of N₁ h₁).2.1 (f N₁ h₁) = (q_of N₁ h₁).2.1 z := (hf_idx N₁ h₁).trans hz₁.symm
    have hq₂ : (q_of N₂ h₂).2.1 z = (q_of N₂ h₂).2.1 (f N₂ h₂) := hz₂.trans (hf_idx N₂ h₂).symm
    have hN₁ : N₁ (G.mul (G.inv (f N₁ h₁)) z) := ((q_of N₁ h₁).2.2.2 _ _).1 hq₁
    have hN₂a : N₂ (G.mul (G.inv (f N₁ h₁)) z) := hsub _ hN₁
    have hN₂b : N₂ (G.mul (G.inv z) (f N₂ h₂)) := ((q_of N₂ h₂).2.2.2 _ _).1 hq₂
    have hmul := G.openNormal_mul h₂ hN₂a hN₂b
    have heq : G.mul (G.mul (G.inv (f N₁ h₁)) z) (G.mul (G.inv z) (f N₂ h₂)) =
        G.mul (G.inv (f N₁ h₁)) (f N₂ h₂) := by
      rw [G.mul_assoc, mul_inv_cancel_left']
    rwa [heq] at hmul
  obtain ⟨g, hg⟩ := G.complete f hcompat
  have hg' : ∀ A ∈ S, ∀ N, G.IsOpenNormal N → ∃ a ∈ A, N (G.mul (G.inv g) a) := by
    intro A hA N hN
    have hAF : A ∈ F := hSF hA
    have hinter : (A ∩ { x | (q_of N hN).2.1 x = idx_of N hN }) ∈ F :=
      F.inter_sets hAF (hmem_idx N hN)
    obtain ⟨a, haA, haidx⟩ := F.nonempty_of_mem hinter
    have hqa : (q_of N hN).2.1 (f N hN) = (q_of N hN).2.1 a := (hf_idx N hN).trans haidx.symm
    have hfa : N (G.mul (G.inv (f N hN)) a) := ((q_of N hN).2.2.2 _ _).1 hqa
    have hgf := hg N hN
    have hmul := G.openNormal_mul hN hgf hfa
    have heq : G.mul (G.mul (G.inv g) (f N hN)) (G.mul (G.inv (f N hN)) a) =
        G.mul (G.inv g) a := by
      rw [G.mul_assoc, mul_inv_cancel_left']
    rw [heq] at hmul
    exact ⟨a, haA, hmul⟩
  exact ⟨g, hg'⟩

lemma fip_of_antitone {α : Type} {Idx : Type} {P : Idx → Prop}
    {topIdx : Idx} (Pun : P topIdx)
    {interIdx : Idx → Idx → Idx}
    (Pinter : ∀ {R₁ R₂}, P R₁ → P R₂ → P (interIdx R₁ R₂))
    (E : ∀ R : Idx, P R → Set α)
    (hne : ∀ R hR, (E R hR).Nonempty)
    (hanti : ∀ R₁ h₁ R₂ h₂,
      E (interIdx R₁ R₂) (Pinter h₁ h₂) ⊆ E R₁ h₁ ∩ E R₂ h₂) :
    ∀ T : Finset (Set α), (↑T : Set (Set α)) ⊆ { A | ∃ R hR, A = E R hR } →
      (⋂₀ (↑T : Set (Set α))).Nonempty := by
  intro T hT
  have hsub : ∃ R hR, E R hR ⊆ ⋂₀ (↑T : Set (Set α)) := by
    classical
    induction T using Finset.induction_on with
    | empty =>
      exact ⟨topIdx, Pun, by simp⟩
    | insert A T hAT ih =>
      have hA : A ∈ { A | ∃ R hR, A = E R hR } :=
        hT (Finset.mem_coe.mpr (Finset.mem_insert_self A T))
      obtain ⟨R₁, h₁, rfl⟩ := hA
      have hTsub : (↑T : Set (Set α)) ⊆ { A | ∃ R hR, A = E R hR } := by
        intro B hB
        exact hT (Finset.mem_coe.mpr (Finset.mem_insert_of_mem (Finset.mem_coe.mp hB)))
      obtain ⟨R₂, h₂, hE₂⟩ := ih hTsub
      have hsub' : E (interIdx R₁ R₂) (Pinter h₁ h₂) ⊆ ⋂₀ (↑(insert (E R₁ h₁) T) : Set (Set α)) := by
        intro x hx
        have hx' := hanti R₁ h₁ R₂ h₂ hx
        rw [Finset.coe_insert, Set.sInter_insert]
        exact ⟨hx'.1, hE₂ hx'.2⟩
      exact ⟨interIdx R₁ R₂, Pinter h₁ h₂, hsub'⟩
  obtain ⟨R, hR, hER⟩ := hsub
  exact (hne R hR).mono hER

/-! ### Section 2: Part 1 (Discrete G-sets and (Z/2Z)^N) -/

lemma part1a (G : ProfiniteGrp) (D : DiscreteGSet G) (y : D.carrier) :
    IsOpenSubgroup G (fun g => D.act g y = y) := by
  constructor
  · constructor
    · exact D.act_one y
    · constructor
      · intro a b ha hb
        rw [D.act_mul, hb, ha]
      · intro a ha
        have h := congrArg (D.act (G.inv a)) ha
        rw [← D.act_mul, G.inv_mul_cancel, D.act_one] at h
        exact h.symm
  · exact D.continuous y

def z2One : Nat → Bool := fun _ => false

def z2Mul : (Nat → Bool) → (Nat → Bool) → (Nat → Bool) := fun a b n => xor (a n) (b n)

def z2IsOpenNormal (N : (Nat → Bool) → Prop) : Prop :=
  N z2One ∧
  (∀ a b, N a → N b → N (z2Mul a b)) ∧
  (∃ M : Nat, ∀ f : Nat → Bool, (∀ k < M, f k = false) → N f)

lemma z2Mul_assoc (a b c : Nat → Bool) :
    z2Mul (z2Mul a b) c = z2Mul a (z2Mul b c) := by
  funext n
  simp [z2Mul, Bool.xor_assoc]

lemma z2One_mul (a : Nat → Bool) : z2Mul z2One a = a := by
  funext n
  simp [z2Mul, z2One]

lemma z2Mul_one (a : Nat → Bool) : z2Mul a z2One = a := by
  funext n
  simp [z2Mul, z2One]

lemma z2Mul_self (a : Nat → Bool) : z2Mul a a = z2One := by
  funext n
  simp [z2Mul, z2One]

def z2ProfiniteGrp : ProfiniteGrp where
  carrier := Nat → Bool
  one := z2One
  mul := z2Mul
  inv := id
  mul_assoc := z2Mul_assoc
  one_mul := z2One_mul
  mul_one := z2Mul_one
  inv_mul_cancel := z2Mul_self
  IsOpenNormal := z2IsOpenNormal
  openNormal_one := fun hN => hN.1
  openNormal_mul := by intro _ hN _ _ ha hb; exact hN.2.1 _ _ ha hb
  openNormal_inv := by intro _ _ _ ha; exact ha
  openNormal_conj := by
    intro N _ g a ha
    have heq : z2Mul (z2Mul g a) g = a := by
      funext n
      simp [z2Mul, Bool.xor_comm, Bool.xor_assoc]
    change N (z2Mul (z2Mul g a) g)
    rwa [heq]
  openNormal_finIndex := by
    intro N ⟨h1, hmul, M, hM⟩
    let q₀ : (Nat → Bool) → (Fin M → Bool) := fun f k => f k.1
    have hq₀ : Function.Surjective q₀ := by
      intro v
      exact ⟨fun n => if h : n < M then v ⟨n, h⟩ else false, by funext k; simp [q₀, k.isLt]⟩
    obtain ⟨k₀, ⟨e₀⟩⟩ := Finite.exists_equiv_fin (Fin M → Bool)
    have hq₁ : Function.Surjective (fun f => e₀ (q₀ f)) := e₀.surjective.comp hq₀
    have hrefl : ∀ x, N (z2Mul x x) := fun x => by rw [z2Mul_self]; exact h1
    have hsymm : ∀ {x y}, N (z2Mul x y) → N (z2Mul y x) := fun {x y} hxy => by
      have hcomm : z2Mul y x = z2Mul x y := by funext n; simp [z2Mul, Bool.xor_comm]
      rwa [hcomm]
    have htrans : ∀ {x y z}, N (z2Mul x y) → N (z2Mul y z) → N (z2Mul x z) := by
      intro x y z hxy hyz
      have heq : z2Mul x z = z2Mul (z2Mul x y) (z2Mul y z) := by
        funext n
        simp only [z2Mul]
        cases x n <;> cases y n <;> cases z n <;> rfl
      rw [heq]
      exact hmul _ _ hxy hyz
    have href : ∀ a b, e₀ (q₀ a) = e₀ (q₀ b) → N (z2Mul a b) := by
      intro a b hab
      apply hM
      intro k hk
      have hqab : q₀ a = q₀ b := e₀.injective hab
      have hk' := congrFun hqab ⟨k, hk⟩
      simp [z2Mul, q₀] at hk' ⊢
      exact hk'
    exact finQuot_of_refined (fun a b => N (z2Mul a b)) hrefl hsymm htrans (fun f => e₀ (q₀ f)) hq₁ href
  openNormal_univ := ⟨trivial, fun _ _ _ _ => trivial, ⟨0, fun _ _ => trivial⟩⟩
  openNormal_inter := by
    intro N₁ N₂ ⟨h₁1, h₁m, M₁, hM₁⟩ ⟨h₂1, h₂m, M₂, hM₂⟩
    exact ⟨⟨h₁1, h₂1⟩, fun a b ha hb => ⟨h₁m _ _ ha.1 hb.1, h₂m _ _ ha.2 hb.2⟩,
      ⟨max M₁ M₂, fun f hf => ⟨hM₁ f (fun k hk => hf k (lt_of_lt_of_le hk (le_max_left _ _))),
        hM₂ f (fun k hk => hf k (lt_of_lt_of_le hk (le_max_right _ _)))⟩⟩⟩
  openNormal_superset := by
    intro N M ⟨_, _, K, hK⟩ hsub h1 hm _ _
    exact ⟨h1, fun a b ha hb => hm ha hb, ⟨K, fun f hf => hsub f (hK f hf)⟩⟩
  separated := by
    intro g hg
    funext k
    let Nk : (Nat → Bool) → Prop := fun f => f k = false
    have hNk : z2IsOpenNormal Nk :=
      ⟨rfl, fun a b ha hb => by simp [Nk, z2Mul, ha, hb],
        ⟨k + 1, fun f hf => hf k (Nat.lt_succ_self k)⟩⟩
    exact hg Nk hNk
  complete := by
    intro f hcompat
    let Nk : Nat → (Nat → Bool) → Prop := fun k h => h k = false
    have hNk : ∀ k, z2IsOpenNormal (Nk k) := fun k =>
      ⟨rfl, fun a b ha hb => by simp [Nk, z2Mul, ha, hb],
        ⟨k + 1, fun h hh => hh k (Nat.lt_succ_self k)⟩⟩
    let g : Nat → Bool := fun k => (f (Nk k) (hNk k)) k
    have hg : ∀ (N : (Nat → Bool) → Prop) (hN : z2IsOpenNormal N), N (z2Mul (id g) (f N hN)) := by
      intro N hN
      have hNmul := hN.2.1
      obtain ⟨M, hM⟩ := hN.2.2
      let KM : (Nat → Bool) → Prop := fun h => ∀ j < M, h j = false
      have hKM : z2IsOpenNormal KM :=
        ⟨fun _ _ => rfl, fun a b ha hb j hj => by simp [z2Mul, ha j hj, hb j hj],
          ⟨M, fun _ hh => hh⟩⟩
      have h1 : N (z2Mul (f KM hKM) (f N hN)) :=
        hcompat KM hKM N hN (fun x hx => hM x hx)
      have h2 : KM (z2Mul g (f KM hKM)) := by
        intro j hj
        have hjk : Nk j (z2Mul (f KM hKM) (f (Nk j) (hNk j))) :=
          hcompat KM hKM (Nk j) (hNk j) (fun x hx => hx j hj)
        change xor ((f KM hKM) j) (g j) = false at hjk
        change xor (g j) ((f KM hKM) j) = false
        rw [Bool.xor_comm]
        exact hjk
      have h3 : N (z2Mul g (f KM hKM)) := hM _ h2
      have hmul := hNmul _ _ h3 h1
      have heq : z2Mul (z2Mul g (f KM hKM)) (z2Mul (f KM hKM) (f N hN)) = z2Mul g (f N hN) := by
        funext k
        simp [z2Mul, Bool.xor_assoc]
      rwa [heq] at hmul
    exact ⟨g, hg⟩

lemma part1b :
    ∃ (G : ProfiniteGrp) (e : G.carrier ≃ (Nat → Bool)),
      e G.one = (fun _ => false) ∧
      (∀ a b n, e (G.mul a b) n = xor (e a n) (e b n)) ∧
      IsClosedNormalSubgroup G (fun g => g = G.one) ∧
      ¬ IsOpenSubgroup G (fun g => g = G.one) ∧
      (∀ (D : DiscreteGSet G) (y : D.carrier),
        (fun g => D.act g y = y) ≠ (fun g => g = G.one)) := by
  have hcn : IsClosedNormalSubgroup z2ProfiniteGrp (fun g => g = z2ProfiniteGrp.one) := by
    constructor
    · constructor
      · constructor
        · rfl
        · constructor
          · intro a b ha hb; subst ha; subst hb; exact z2One_mul z2One
          · intro a ha; exact ha
      · intro g hg
        apply z2ProfiniteGrp.separated
        intro N hN
        obtain ⟨h, hh, hNgh⟩ := hg N hN
        subst hh
        change N (z2ProfiniteGrp.mul g z2ProfiniteGrp.one) at hNgh
        rwa [z2ProfiniteGrp.mul_one] at hNgh
    · intro g a ha; subst ha
      let g' : Nat → Bool := g
      have heq : z2Mul (z2Mul g' z2One) g' = z2One := by
        rw [z2Mul_one, z2Mul_self]
      exact heq
  have hnot : ¬ IsOpenSubgroup z2ProfiniteGrp (fun g => g = z2ProfiniteGrp.one) := by
    intro ⟨_, N, hN, hsub⟩
    obtain ⟨_, _, M, hM⟩ := hN
    let w : Nat → Bool := fun k => decide (k = M)
    have hw : ∀ k < M, w k = false := by
      intro k hk
      simp [w, Nat.ne_of_lt hk]
    have hNw : N w := hM w hw
    have hw1 : w = z2One := hsub w hNw
    have hMval := congrFun hw1 M
    simp [w, z2One] at hMval
  have hdisc : ∀ (D : DiscreteGSet z2ProfiniteGrp) (y : D.carrier),
      (fun g => D.act g y = y) ≠ (fun g => g = z2ProfiniteGrp.one) := by
    intro D y heq
    have hopen : IsOpenSubgroup z2ProfiniteGrp (fun g => D.act g y = y) := part1a z2ProfiniteGrp D y
    rw [heq] at hopen
    exact hnot hopen
  exact ⟨z2ProfiniteGrp, Equiv.refl _, rfl, fun _ _ _ => rfl, hcn, hnot, hdisc⟩

/-! ### Section 3: Part 2 (Infinite Galois Correspondence) -/

lemma part2a (G : ProfiniteGrp) (Y : ProFinGSet G) :
    IsConnected Y ↔ Nonempty Y.carrier ∧ ∀ y₁ y₂, ∃ g, Y.act g y₁ = y₂ := by
  constructor
  · intro ⟨hne, htrans⟩
    constructor
    · exact hne
    · intro y₁ y₂
      let E : ∀ R : Y.carrier → Y.carrier → Prop, Y.IsOpenRel R → Set G.carrier :=
        fun R _ => { g : G.carrier | R (Y.act g y₁) y₂ }
      let S : Set (Set G.carrier) := { A | ∃ R hR, A = E R hR }
      have hfip := fip_of_antitone Y.openRel_univ Y.openRel_inter E
        (fun R hR => htrans R hR y₁ y₂)
        (fun _ _ _ _ g hg => hg)
      obtain ⟨g, hg⟩ := exists_limit_of_fip G S hfip
      have hg' : Y.act g y₁ = y₂ := by
        apply Y.separated
        intro R hR
        obtain ⟨N, hN, hact⟩ := Y.openRel_contAct hR
        obtain ⟨a, ha, hNga⟩ := hg (E R hR) ⟨R, hR, rfl⟩ N hN
        have hNag : N (G.mul (G.inv a) g) := by
          have hi := G.openNormal_inv hN hNga
          rwa [inv_mul, inv_inv] at hi
        have hR1 : R (Y.act (G.mul (G.inv a) g) y₁) y₁ := hact _ y₁ hNag
        have hR2 : R (Y.act a (Y.act (G.inv a) (Y.act g y₁))) (Y.act a y₁) := by
          simpa [Y.act_mul] using Y.openRel_equivariant hR a hR1
        rw [← Y.act_mul, mul_inv_cancel, Y.act_one] at hR2
        exact Y.openRel_trans hR hR2 ha
      exact ⟨g, hg'⟩
  · intro ⟨hne, htrans⟩
    constructor
    · exact hne
    · intro R hR y₁ y₂
      obtain ⟨g, rfl⟩ := htrans y₁ y₂
      exact ⟨g, Y.openRel_refl hR _⟩

lemma part2c (G : ProfiniteGrp) (Y : ProFinGSet G) (y₀ : Y.carrier) :
    IsClosedSubgroup G (Stab G Y y₀) := by
  constructor
  · constructor
    · exact Y.act_one y₀
    · constructor
      · intro a b ha hb
        change Y.act (G.mul a b) y₀ = y₀
        rw [Y.act_mul, hb, ha]
      · intro a ha
        change Y.act (G.inv a) y₀ = y₀
        exact (act_inv_eq_iff Y a y₀ y₀).mpr ha
  · intro g hg
    change Y.act g y₀ = y₀
    apply Y.separated
    intro R hR
    obtain ⟨N, hN, hact⟩ := Y.openRel_contAct hR
    obtain ⟨h, hh, hNgh⟩ := hg N hN
    have hR1 : R (Y.act (G.mul (G.inv g) h) y₀) y₀ := hact _ y₀ hNgh
    rw [Y.act_mul, hh] at hR1
    have hR2 : R (Y.act g (Y.act (G.inv g) y₀)) (Y.act g y₀) :=
      Y.openRel_equivariant hR g hR1
    rw [← Y.act_mul, mul_inv_cancel, Y.act_one] at hR2
    exact Y.openRel_symm hR hR2

section CosetConstruction

def cosetSetoid (G : ProfiniteGrp) (H : G.carrier → Prop) (hH : IsClosedSubgroup G H) :
    Setoid G.carrier where
  r a b := H (G.mul (G.inv a) b)
  iseqv :=
    { refl := fun a => by rw [G.inv_mul_cancel]; exact hH.1.1
      symm := fun {a b} hab => by
        have hi := hH.1.2.2 _ hab
        rwa [inv_mul, inv_inv] at hi
      trans := fun {a b c} hab hbc => by
        have hm := hH.1.2.1 _ _ hab hbc
        have heq : G.mul (G.mul (G.inv a) b) (G.mul (G.inv b) c) = G.mul (G.inv a) c := by
          rw [G.mul_assoc, mul_inv_cancel_left']
        rwa [heq] at hm }

def cosetAct (G : ProfiniteGrp) (H : G.carrier → Prop) (hH : IsClosedSubgroup G H)
    (g : G.carrier) : Quotient (cosetSetoid G H hH) → Quotient (cosetSetoid G H hH) :=
  Quotient.lift (fun a => Quotient.mk (cosetSetoid G H hH) (G.mul g a)) (by
    intro a b hab
    apply Quotient.sound
    change H (G.mul (G.inv (G.mul g a)) (G.mul g b))
    rw [inv_mul, G.mul_assoc, ← G.mul_assoc (G.inv g) g b, G.inv_mul_cancel, G.one_mul]
    exact hab)

lemma cosetAct_mk (G : ProfiniteGrp) (H : G.carrier → Prop) (hH : IsClosedSubgroup G H)
    (g a : G.carrier) :
    cosetAct G H hH g (Quotient.mk (cosetSetoid G H hH) a) =
      Quotient.mk (cosetSetoid G H hH) (G.mul g a) := rfl

lemma cosetAct_one (G : ProfiniteGrp) (H : G.carrier → Prop) (hH : IsClosedSubgroup G H)
    (y : Quotient (cosetSetoid G H hH)) : cosetAct G H hH G.one y = y := by
  obtain ⟨a, rfl⟩ := Quotient.exists_rep y
  rw [cosetAct_mk, G.one_mul]

lemma cosetAct_mul (G : ProfiniteGrp) (H : G.carrier → Prop) (hH : IsClosedSubgroup G H)
    (g₁ g₂ : G.carrier) (y : Quotient (cosetSetoid G H hH)) :
    cosetAct G H hH (G.mul g₁ g₂) y = cosetAct G H hH g₁ (cosetAct G H hH g₂ y) := by
  obtain ⟨a, rfl⟩ := Quotient.exists_rep y
  simp [cosetAct_mk, G.mul_assoc]

def relOfN (G : ProfiniteGrp) (H : G.carrier → Prop) (hH : IsClosedSubgroup G H)
    (N : G.carrier → Prop) (y₁ y₂ : Quotient (cosetSetoid G H hH)) : Prop :=
  ∃ n, N n ∧ cosetAct G H hH n y₁ = y₂

lemma relOfN_refl (G : ProfiniteGrp) (H : G.carrier → Prop) (hH : IsClosedSubgroup G H)
    {N} (hN : G.IsOpenNormal N) (y : Quotient (cosetSetoid G H hH)) :
    relOfN G H hH N y y :=
  ⟨G.one, G.openNormal_one hN, cosetAct_one G H hH y⟩

lemma relOfN_symm (G : ProfiniteGrp) (H : G.carrier → Prop) (hH : IsClosedSubgroup G H)
    {N} (hN : G.IsOpenNormal N) {y₁ y₂ : Quotient (cosetSetoid G H hH)}
    (h : relOfN G H hH N y₁ y₂) : relOfN G H hH N y₂ y₁ := by
  obtain ⟨n, hn, rfl⟩ := h
  exact ⟨G.inv n, G.openNormal_inv hN hn, by rw [← cosetAct_mul, G.inv_mul_cancel, cosetAct_one]⟩

lemma relOfN_trans (G : ProfiniteGrp) (H : G.carrier → Prop) (hH : IsClosedSubgroup G H)
    {N} (hN : G.IsOpenNormal N) {y₁ y₂ y₃ : Quotient (cosetSetoid G H hH)}
    (h₁₂ : relOfN G H hH N y₁ y₂) (h₂₃ : relOfN G H hH N y₂ y₃) :
    relOfN G H hH N y₁ y₃ := by
  obtain ⟨n₁, hn₁, rfl⟩ := h₁₂
  obtain ⟨n₂, hn₂, rfl⟩ := h₂₃
  exact ⟨G.mul n₂ n₁, G.openNormal_mul hN hn₂ hn₁, by rw [cosetAct_mul]⟩

lemma relOfN_equivariant (G : ProfiniteGrp) (H : G.carrier → Prop) (hH : IsClosedSubgroup G H)
    {N} (hN : G.IsOpenNormal N) (g : G.carrier) {y₁ y₂ : Quotient (cosetSetoid G H hH)}
    (h : relOfN G H hH N y₁ y₂) :
    relOfN G H hH N (cosetAct G H hH g y₁) (cosetAct G H hH g y₂) := by
  obtain ⟨n, hn, rfl⟩ := h
  exact ⟨G.mul (G.mul g n) (G.inv g), G.openNormal_conj hN g hn,
    by rw [← cosetAct_mul, ← cosetAct_mul, G.mul_assoc g n, G.mul_assoc g _ g,
      inv_mul_cancel_right]⟩

def cosetIsOpenRel (G : ProfiniteGrp) (H : G.carrier → Prop) (hH : IsClosedSubgroup G H)
    (R : Quotient (cosetSetoid G H hH) → Quotient (cosetSetoid G H hH) → Prop) : Prop :=
  (∀ y, R y y) ∧
  (∀ {y₁ y₂}, R y₁ y₂ → R y₂ y₁) ∧
  (∀ {y₁ y₂ y₃}, R y₁ y₂ → R y₂ y₃ → R y₁ y₃) ∧
  (∀ g {y₁ y₂}, R y₁ y₂ → R (cosetAct G H hH g y₁) (cosetAct G H hH g y₂)) ∧
  ∃ N, G.IsOpenNormal N ∧ ∀ y₁ y₂, relOfN G H hH N y₁ y₂ → R y₁ y₂

lemma relOfN_isOpenRel (G : ProfiniteGrp) (H : G.carrier → Prop) (hH : IsClosedSubgroup G H)
    {N} (hN : G.IsOpenNormal N) :
    cosetIsOpenRel G H hH (relOfN G H hH N) :=
  ⟨relOfN_refl G H hH hN, relOfN_symm G H hH hN, relOfN_trans G H hH hN,
    relOfN_equivariant G H hH hN, ⟨N, hN, fun _ _ h => h⟩⟩

lemma cosetOpenRelUniv (G : ProfiniteGrp) (H : G.carrier → Prop) (hH : IsClosedSubgroup G H) :
    cosetIsOpenRel G H hH (fun _ _ => True) :=
  ⟨fun _ => trivial, fun _ => trivial, fun _ _ => trivial,
    fun _ {_ _} _ => trivial, ⟨_, G.openNormal_univ, fun _ _ _ => trivial⟩⟩

lemma cosetOpenRelInter (G : ProfiniteGrp) (H : G.carrier → Prop) (hH : IsClosedSubgroup G H)
    {R₁ R₂ : Quotient (cosetSetoid G H hH) → Quotient (cosetSetoid G H hH) → Prop}
    (h₁ : cosetIsOpenRel G H hH R₁) (h₂ : cosetIsOpenRel G H hH R₂) :
    cosetIsOpenRel G H hH (fun y₁ y₂ => R₁ y₁ y₂ ∧ R₂ y₁ y₂) := by
  obtain ⟨r₁, s₁, t₁, e₁, N₁, hN₁, hNR₁⟩ := h₁
  obtain ⟨r₂, s₂, t₂, e₂, N₂, hN₂, hNR₂⟩ := h₂
  exact ⟨fun y => ⟨r₁ y, r₂ y⟩, fun h => ⟨s₁ h.1, s₂ h.2⟩,
    fun ha hb => ⟨t₁ ha.1 hb.1, t₂ ha.2 hb.2⟩,
    fun g {_ _} h => ⟨e₁ g h.1, e₂ g h.2⟩,
    ⟨fun x => N₁ x ∧ N₂ x, G.openNormal_inter hN₁ hN₂, fun y₁ y₂ ⟨n, hn, hy⟩ =>
      ⟨hNR₁ y₁ y₂ ⟨n, hn.1, hy⟩, hNR₂ y₁ y₂ ⟨n, hn.2, hy⟩⟩⟩⟩

lemma cosetGSet_complete (G : ProfiniteGrp) (H : G.carrier → Prop) (hH : IsClosedSubgroup G H)
    (f : (R : Quotient (cosetSetoid G H hH) → Quotient (cosetSetoid G H hH) → Prop) →
      cosetIsOpenRel G H hH R → Quotient (cosetSetoid G H hH))
    (hcompat : ∀ R₁ (h₁ : cosetIsOpenRel G H hH R₁) R₂ (h₂ : cosetIsOpenRel G H hH R₂),
      (∀ y₁ y₂, R₁ y₁ y₂ → R₂ y₁ y₂) → R₂ (f R₁ h₁) (f R₂ h₂)) :
    ∃ y : Quotient (cosetSetoid G H hH), ∀ R (h : cosetIsOpenRel G H hH R), R y (f R h) := by
  let E : (R : Quotient (cosetSetoid G H hH) → Quotient (cosetSetoid G H hH) → Prop) →
      cosetIsOpenRel G H hH R → Set G.carrier :=
    fun R hR => { x : G.carrier | R (Quotient.mk (cosetSetoid G H hH) x) (f R hR) }
  let S : Set (Set G.carrier) :=
    { A | ∃ (R : Quotient (cosetSetoid G H hH) → Quotient (cosetSetoid G H hH) → Prop)
      (hR : cosetIsOpenRel G H hH R), A = E R hR }
  have hne : ∀ (R : Quotient (cosetSetoid G H hH) → Quotient (cosetSetoid G H hH) → Prop)
      (hR : cosetIsOpenRel G H hH R), (E R hR).Nonempty := by
    intro R hR
    obtain ⟨x, hx⟩ := Quotient.exists_rep (f R hR)
    have hx' : R (Quotient.mk (cosetSetoid G H hH) x) (f R hR) := by
      rw [hx]; exact hR.1 _
    exact ⟨x, hx'⟩
  have hanti : ∀ (R₁ : Quotient (cosetSetoid G H hH) → Quotient (cosetSetoid G H hH) → Prop)
      (h₁ : cosetIsOpenRel G H hH R₁)
      (R₂ : Quotient (cosetSetoid G H hH) → Quotient (cosetSetoid G H hH) → Prop)
      (h₂ : cosetIsOpenRel G H hH R₂),
      E (fun y₁ y₂ => R₁ y₁ y₂ ∧ R₂ y₁ y₂) (cosetOpenRelInter G H hH h₁ h₂) ⊆
      E R₁ h₁ ∩ E R₂ h₂ := by
    intro R₁ h₁ R₂ h₂ x hx
    have h12 := hcompat (fun y₁ y₂ => R₁ y₁ y₂ ∧ R₂ y₁ y₂)
      (cosetOpenRelInter G H hH h₁ h₂) R₁ h₁ (fun _ _ h => h.1)
    have h21 := hcompat (fun y₁ y₂ => R₁ y₁ y₂ ∧ R₂ y₁ y₂)
      (cosetOpenRelInter G H hH h₁ h₂) R₂ h₂ (fun _ _ h => h.2)
    exact ⟨h₁.2.2.1 hx.1 h12, h₂.2.2.1 hx.2 h21⟩
  have hfip := fip_of_antitone (interIdx := fun R₁ R₂ y₁ y₂ => R₁ y₁ y₂ ∧ R₂ y₁ y₂)
    (cosetOpenRelUniv G H hH) (fun {R₁ R₂} h₁ h₂ => cosetOpenRelInter G H hH h₁ h₂) E hne hanti
  obtain ⟨g, hg⟩ := exists_limit_of_fip G S hfip
  have hg' : ∀ (R : Quotient (cosetSetoid G H hH) → Quotient (cosetSetoid G H hH) → Prop)
      (hR : cosetIsOpenRel G H hH R),
      R (Quotient.mk (cosetSetoid G H hH) g) (f R hR) := by
    intro R hR
    obtain ⟨N, hN, hNR⟩ := hR.2.2.2.2
    obtain ⟨a, ha, hNga⟩ := hg (E R hR) ⟨R, hR, rfl⟩ N hN
    have hrel : relOfN G H hH N (Quotient.mk (cosetSetoid G H hH) g)
        (Quotient.mk (cosetSetoid G H hH) a) :=
      ⟨G.mul (G.mul g (G.mul (G.inv g) a)) (G.inv g), G.openNormal_conj hN g hNga,
        by rw [cosetAct_mk, mul_inv_cancel_left', inv_mul_cancel_right]⟩
    exact hR.2.2.1 (hNR _ _ hrel) ha
  exact ⟨Quotient.mk (cosetSetoid G H hH) g, hg'⟩

noncomputable def cosetGSet (G : ProfiniteGrp) (H : G.carrier → Prop)
    (hH : IsClosedSubgroup G H) : ProFinGSet G where
  carrier := Quotient (cosetSetoid G H hH)
  act := cosetAct G H hH
  act_one := cosetAct_one G H hH
  act_mul := cosetAct_mul G H hH
  IsOpenRel := cosetIsOpenRel G H hH
  openRel_refl := fun hR => hR.1
  openRel_symm := fun hR => hR.2.1
  openRel_trans := fun hR => hR.2.2.1
  openRel_equivariant := fun hR => hR.2.2.2.1
  openRel_finQuot := by
    intro R ⟨hrefl, hsymm, htrans, _, N, hN, hNR⟩
    obtain ⟨n, q, hq, hiff⟩ := G.openNormal_finIndex hN
    have hf : ∀ y : Quotient (cosetSetoid G H hH),
        ∃ i, R (Quotient.mk (cosetSetoid G H hH) (Classical.choose (hq i))) y := by
      intro y
      obtain ⟨a, rfl⟩ := Quotient.exists_rep y
      have hqba : q (Classical.choose (hq (q a))) = q a := Classical.choose_spec (hq (q a))
      have hNba : N (G.mul (G.inv (Classical.choose (hq (q a)))) a) := (hiff _ _).1 hqba
      let b := Classical.choose (hq (q a))
      have hrel : relOfN G H hH N (Quotient.mk (cosetSetoid G H hH) b)
          (Quotient.mk (cosetSetoid G H hH) a) :=
        ⟨G.mul (G.mul b (G.mul (G.inv b) a)) (G.inv b), G.openNormal_conj hN b hNba,
          by rw [cosetAct_mk, mul_inv_cancel_left', inv_mul_cancel_right]⟩
      exact ⟨q a, hNR _ _ hrel⟩
    exact finQuot_of_finSurj R hrefl @hsymm @htrans
      (fun i => Quotient.mk (cosetSetoid G H hH) (Classical.choose (hq i))) hf
  openRel_contAct := by
    intro R ⟨_, _, _, _, N, hN, hNR⟩
    exact ⟨N, hN, fun g y hg => hNR _ _ ⟨G.inv g, G.openNormal_inv hN hg,
      by rw [← cosetAct_mul, G.inv_mul_cancel, cosetAct_one]⟩⟩
  openRel_univ := cosetOpenRelUniv G H hH
  openRel_inter := cosetOpenRelInter G H hH
  openRel_superset := by
    intro R S hR hsub hrefl hsymm htrans heq
    obtain ⟨_, _, _, _, N, hN, hNR⟩ := hR
    exact ⟨hrefl, hsymm, htrans, heq, ⟨N, hN, fun y₁ y₂ h => hsub y₁ y₂ (hNR y₁ y₂ h)⟩⟩
  separated := by
    intro y₁ y₂ hy
    obtain ⟨a, rfl⟩ := Quotient.exists_rep y₁
    obtain ⟨b, rfl⟩ := Quotient.exists_rep y₂
    apply Quotient.sound
    change H (G.mul (G.inv a) b)
    apply hH.2
    intro N hN
    have hrel : relOfN G H hH N (Quotient.mk (cosetSetoid G H hH) a)
        (Quotient.mk (cosetSetoid G H hH) b) :=
      hy (relOfN G H hH N) (relOfN_isOpenRel G H hH hN)
    obtain ⟨n, hn, heq⟩ := hrel
    rw [cosetAct_mk] at heq
    have hmem : H (G.mul (G.inv (G.mul n a)) b) := Quotient.exact heq
    have heq' : G.mul (G.inv (G.mul (G.inv a) b)) (G.mul (G.inv (G.mul n a)) b) =
        G.mul (G.mul (G.inv b) (G.inv n)) b := by
      rw [inv_mul, inv_mul, inv_inv, G.mul_assoc, G.mul_assoc (G.inv a),
        mul_inv_cancel_left', ← G.mul_assoc]
    have hNmem : N (G.mul (G.inv (G.mul (G.inv a) b)) (G.mul (G.inv (G.mul n a)) b)) := by
      rw [heq']
      exact openNormal_conj_inv G hN b (G.openNormal_inv hN hn)
    exact ⟨G.mul (G.inv (G.mul n a)) b, hmem, hNmem⟩
  complete := cosetGSet_complete G H hH

end CosetConstruction

lemma part2b (G : ProfiniteGrp) (H : G.carrier → Prop) (hH : IsClosedSubgroup G H) :
    ∃ (Y : ProFinGSet G) (y₀ : Y.carrier), IsConnected Y ∧ Stab G Y y₀ = H := by
  let Y := cosetGSet G H hH
  let y₀ : Y.carrier := Quotient.mk (cosetSetoid G H hH) G.one
  have hconn : IsConnected Y := by
    constructor
    · exact ⟨y₀⟩
    · intro R hR y₁ y₂
      obtain ⟨a, ha⟩ := Quotient.exists_rep (y₁ : Quotient (cosetSetoid G H hH))
      obtain ⟨b, hb⟩ := Quotient.exists_rep (y₂ : Quotient (cosetSetoid G H hH))
      rw [← ha, ← hb]
      have hR' : R (cosetAct G H hH (G.mul b (G.inv a)) (Quotient.mk _ a)) (Quotient.mk _ b) := by
        rw [cosetAct_mk, inv_mul_cancel_right]
        exact Y.openRel_refl hR _
      exact ⟨G.mul b (G.inv a), hR'⟩
  have hstab : Stab G Y y₀ = H := by
    funext g
    apply propext
    dsimp only [Stab]
    change cosetAct G H hH g (Quotient.mk (cosetSetoid G H hH) G.one) =
      Quotient.mk (cosetSetoid G H hH) G.one ↔ H g
    rw [cosetAct_mk, G.mul_one]
    constructor
    · intro h
      have h' : H (G.mul (G.inv g) G.one) := Quotient.exact h
      rw [G.mul_one] at h'
      have h'' := hH.1.2.2 _ h'
      rwa [inv_inv] at h''
    · intro hg
      apply Quotient.sound
      change H (G.mul (G.inv g) G.one)
      rw [G.mul_one]
      exact hH.1.2.2 _ hg
  exact ⟨Y, y₀, hconn, hstab⟩

lemma map_ext_of_connected {G : ProfiniteGrp} {Y₁ Y₂ : ProFinGSet G}
    (y₁ : Y₁.carrier) (hconn₁ : IsConnected Y₁)
    {f₁ f₂ : ProFinGMap Y₁ Y₂} (h : f₁.toFun y₁ = f₂.toFun y₁) :
    f₁.toFun = f₂.toFun := by
  have htrans := ((part2a G Y₁).1 hconn₁).2
  funext y
  obtain ⟨g, rfl⟩ := htrans y₁ y
  rw [f₁.map_act, f₂.map_act, h]

lemma exists_map_of_stab_le {G : ProfiniteGrp} (Y₁ Y₂ : ProFinGSet G)
    (y₁ : Y₁.carrier) (y₂ : Y₂.carrier)
    (hconn₁ : IsConnected Y₁)
    (hle : ∀ g, Stab G Y₁ y₁ g → Stab G Y₂ y₂ g) :
    ∃ f : ProFinGMap Y₁ Y₂, f.toFun y₁ = y₂ := by
  have htrans := ((part2a G Y₁).1 hconn₁).2
  let pickG : Y₁.carrier → G.carrier := fun y => Classical.choose (htrans y₁ y)
  have hpickG : ∀ y, Y₁.act (pickG y) y₁ = y := fun y => Classical.choose_spec (htrans y₁ y)
  let fn : Y₁.carrier → Y₂.carrier := fun y => Y₂.act (pickG y) y₂
  have hfn_act_eq : ∀ g y, Y₁.act g y₁ = y → fn y = Y₂.act g y₂ := by
    intro g y hgy
    have hstab1 : Stab G Y₁ y₁ (G.mul (G.inv (pickG y)) g) := by
      change Y₁.act (G.mul (G.inv (pickG y)) g) y₁ = y₁
      rw [Y₁.act_mul, hgy]
      exact (act_inv_eq_iff Y₁ (pickG y) y y₁).mpr (hpickG y)
    have hstab2 : Y₂.act (G.mul (G.inv (pickG y)) g) y₂ = y₂ := hle _ hstab1
    rw [Y₂.act_mul] at hstab2
    exact (act_inv_eq_iff Y₂ (pickG y) (Y₂.act g y₂) y₂).mp hstab2
  have hfn_y1 : fn y₁ = y₂ := by
    rw [hfn_act_eq G.one y₁ (Y₁.act_one y₁), Y₂.act_one]
  have hfn_map : ∀ g y, fn (Y₁.act g y) = Y₂.act g (fn y) := by
    intro g y
    have h1 : Y₁.act (G.mul g (pickG y)) y₁ = Y₁.act g y := by
      rw [Y₁.act_mul, hpickG y]
    rw [hfn_act_eq (G.mul g (pickG y)) (Y₁.act g y) h1, Y₂.act_mul]
  have hfn_cont : ∀ R₂, Y₂.IsOpenRel R₂ →
      Y₁.IsOpenRel (fun a b => R₂ (fn a) (fn b)) := by
    intro R₂ hR₂
    have hex : ∃ R₁, Y₁.IsOpenRel R₁ ∧ ∀ a b, R₁ a b → R₂ (fn a) (fn b) := by
      by_contra hnot
      push_neg at hnot
      let E : ∀ R₁ : Y₁.carrier → Y₁.carrier → Prop, Y₁.IsOpenRel R₁ → Set G.carrier :=
        fun R₁ _ => { g : G.carrier | R₁ (Y₁.act g y₁) y₁ ∧ ¬ R₂ (Y₂.act g y₂) y₂ }
      let S : Set (Set G.carrier) := { A | ∃ R₁ hR₁, A = E R₁ hR₁ }
      have hne : ∀ R₁ hR₁, (E R₁ hR₁).Nonempty := by
        intro R₁ hR₁
        obtain ⟨a, b, hab, hnab⟩ := hnot R₁ hR₁
        obtain ⟨ga, rfl⟩ := htrans y₁ a
        obtain ⟨gb, rfl⟩ := htrans y₁ b
        have h1 : R₁ (Y₁.act (G.mul (G.inv gb) ga) y₁) y₁ := by
          have heq := Y₁.openRel_equivariant hR₁ (G.inv gb) hab
          rwa [← Y₁.act_mul, ← Y₁.act_mul, G.inv_mul_cancel, Y₁.act_one] at heq
        have h2 : ¬ R₂ (Y₂.act (G.mul (G.inv gb) ga) y₂) y₂ := by
          intro hR2
          apply hnab
          rw [hfn_act_eq ga _ rfl, hfn_act_eq gb _ rfl]
          have heq := Y₂.openRel_equivariant hR₂ gb hR2
          rw [← Y₂.act_mul, mul_inv_cancel_left'] at heq
          exact heq
        exact ⟨G.mul (G.inv gb) ga, h1, h2⟩
      have hfip := fip_of_antitone Y₁.openRel_univ Y₁.openRel_inter E hne
        (fun _ _ _ _ g hg => ⟨⟨hg.1.1, hg.2⟩, ⟨hg.1.2, hg.2⟩⟩)
      obtain ⟨g₀, hg₀⟩ := exists_limit_of_fip G S hfip
      have hg₀_stab1 : Stab G Y₁ y₁ g₀ := by
        change Y₁.act g₀ y₁ = y₁
        apply Y₁.separated
        intro R₁ hR₁
        obtain ⟨M₁, hM₁, hact₁⟩ := Y₁.openRel_contAct hR₁
        obtain ⟨a, ha, hM₁ga⟩ := hg₀ (E R₁ hR₁) ⟨R₁, hR₁, rfl⟩ M₁ hM₁
        have hM₁ag : M₁ (G.mul (G.inv a) g₀) := by
          have hi := G.openNormal_inv hM₁ hM₁ga
          rwa [inv_mul, inv_inv] at hi
        have h1 : R₁ (Y₁.act (G.mul (G.inv a) g₀) y₁) y₁ := hact₁ _ y₁ hM₁ag
        have h2 : R₁ (Y₁.act a (Y₁.act (G.mul (G.inv a) g₀) y₁)) (Y₁.act a y₁) :=
          Y₁.openRel_equivariant hR₁ a h1
        rw [← Y₁.act_mul, mul_inv_cancel_left'] at h2
        exact Y₁.openRel_trans hR₁ h2 ha.1
      have hg₀_stab2 : Y₂.act g₀ y₂ = y₂ := hle g₀ hg₀_stab1
      obtain ⟨N, hN, hact₂⟩ := Y₂.openRel_contAct hR₂
      obtain ⟨a, ha, hNga⟩ := hg₀ (E _ Y₁.openRel_univ) ⟨_, Y₁.openRel_univ, rfl⟩ N hN
      have h1 : R₂ (Y₂.act (G.mul (G.inv g₀) a) y₂) y₂ := hact₂ _ y₂ hNga
      have h2 : R₂ (Y₂.act g₀ (Y₂.act (G.mul (G.inv g₀) a) y₂)) (Y₂.act g₀ y₂) :=
        Y₂.openRel_equivariant hR₂ g₀ h1
      rw [← Y₂.act_mul, mul_inv_cancel_left', hg₀_stab2] at h2
      exact ha.2 h2
    obtain ⟨R₁, hR₁, hsub⟩ := hex
    exact Y₁.openRel_superset hR₁ hsub
      (fun a => Y₂.openRel_refl hR₂ _)
      (fun hab => Y₂.openRel_symm hR₂ hab)
      (fun hab hbc => Y₂.openRel_trans hR₂ hab hbc)
      (fun g {_ _} hab => by rw [hfn_map, hfn_map]; exact Y₂.openRel_equivariant hR₂ g hab)
  exact ⟨⟨fn, hfn_map, hfn_cont⟩, hfn_y1⟩

lemma part2d (G : ProfiniteGrp) (Y₁ Y₂ : ProFinGSet G) (y₁ : Y₁.carrier) (y₂ : Y₂.carrier)
    (hconn₁ : IsConnected Y₁) (hconn₂ : IsConnected Y₂) :
    ((∃ f : ProFinGMap Y₁ Y₂, f.toFun y₁ = y₂) ↔
      (∀ g, Stab G Y₁ y₁ g → Stab G Y₂ y₂ g)) ∧
    (∀ f₁ f₂ : ProFinGMap Y₁ Y₂,
      f₁.toFun y₁ = y₂ → f₂.toFun y₁ = y₂ → f₁.toFun = f₂.toFun) ∧
    (Stab G Y₁ y₁ = Stab G Y₂ y₂ →
      ∃ φ : ProFinGIso Y₁ Y₂, φ.toFun.toFun y₁ = y₂) := by
  constructor
  · constructor
    · intro ⟨f, hf⟩ g hg
      change Y₂.act g y₂ = y₂
      rw [← hf, ← f.map_act, hg]
    · exact exists_map_of_stab_le Y₁ Y₂ y₁ y₂ hconn₁
  · constructor
    · intro f₁ f₂ h₁ h₂
      exact map_ext_of_connected y₁ hconn₁ (h₁.trans h₂.symm)
    · intro heq
      have hle12 : ∀ g, Stab G Y₁ y₁ g → Stab G Y₂ y₂ g := fun g hg => heq ▸ hg
      have hle21 : ∀ g, Stab G Y₂ y₂ g → Stab G Y₁ y₁ g := fun g hg => heq.symm ▸ hg
      obtain ⟨f, hf⟩ := exists_map_of_stab_le Y₁ Y₂ y₁ y₂ hconn₁ hle12
      obtain ⟨h, hh⟩ := exists_map_of_stab_le Y₂ Y₁ y₂ y₁ hconn₂ hle21
      have hleft : ∀ y, h.toFun (f.toFun y) = y := by
        have hcomp := map_ext_of_connected y₁ hconn₁ (f₁ := proFinGMapComp h f)
          (f₂ := proFinGMapId Y₁) (by simp [proFinGMapComp, proFinGMapId, hf, hh])
        exact congrFun hcomp
      have hright : ∀ y, f.toFun (h.toFun y) = y := by
        have hcomp := map_ext_of_connected y₂ hconn₂ (f₁ := proFinGMapComp f h)
          (f₂ := proFinGMapId Y₂) (by simp [proFinGMapComp, proFinGMapId, hf, hh])
        exact congrFun hcomp
      exact ⟨⟨f, h, hleft, hright⟩, hf⟩

noncomputable def part2e_equiv (G : ProfiniteGrp) (Y₁ Y₂ : ProFinGSet G) (y₁ : Y₁.carrier)
    (hconn₁ : IsConnected Y₁) :
    ProFinGMap Y₁ Y₂ ≃ { y : Y₂.carrier // ∀ h, Stab G Y₁ y₁ h → Y₂.act h y = y } where
  toFun f := ⟨f.toFun y₁, fun h hh => by rw [← f.map_act, hh]⟩
  invFun y := Classical.choose (exists_map_of_stab_le Y₁ Y₂ y₁ y.1 hconn₁ y.2)
  left_inv f := by
    apply proFinGMap_ext
    apply map_ext_of_connected y₁ hconn₁
    dsimp only
    exact Classical.choose_spec (exists_map_of_stab_le Y₁ Y₂ y₁ (f.toFun y₁) hconn₁
      (fun h hh => by change Y₂.act h (f.toFun y₁) = f.toFun y₁; rw [← f.map_act, hh]))
  right_inv y := by
    ext
    exact Classical.choose_spec (exists_map_of_stab_le Y₁ Y₂ y₁ y.1 hconn₁ y.2)

lemma part2e (G : ProfiniteGrp) (Y₁ Y₂ : ProFinGSet G) (y₁ : Y₁.carrier)
    (hconn₁ : IsConnected Y₁) :
    ∃ e : ProFinGMap Y₁ Y₂ ≃
        { y : Y₂.carrier // ∀ h, Stab G Y₁ y₁ h → Y₂.act h y = y },
      ∀ f, (e f).1 = f.toFun y₁ :=
  ⟨part2e_equiv G Y₁ Y₂ y₁ hconn₁, fun _ => rfl⟩

lemma openRel_finAll {G : ProfiniteGrp} (Y : ProFinGSet G) :
    ∀ (k : Nat) (f : Fin k → (Y.carrier → Y.carrier → Prop)),
      (∀ i, Y.IsOpenRel (f i)) →
      Y.IsOpenRel (fun a b => ∀ i, f i a b) := by
  intro k
  induction k with
  | zero =>
    intro f _
    exact Y.openRel_superset Y.openRel_univ (fun _ _ _ i => Fin.elim0 i)
      (fun _ i => Fin.elim0 i) (fun _ i => Fin.elim0 i)
      (fun _ _ i => Fin.elim0 i) (fun _ {_ _} _ i => Fin.elim0 i)
  | succ k ih =>
    intro f hf
    have hhead : Y.IsOpenRel (fun a b => ∀ i : Fin k, f i.castSucc a b) :=
      ih (fun i => f i.castSucc) (fun i => hf i.castSucc)
    have hlast : Y.IsOpenRel (f (Fin.last k)) := hf (Fin.last k)
    have hinter := Y.openRel_inter hhead hlast
    exact Y.openRel_superset hinter
      (fun a b ⟨h1, h2⟩ i => Fin.lastCases (motive := fun j => f j a b) h2 h1 i)
      (fun a i => Y.openRel_refl (hf i) a)
      (fun h i => Y.openRel_symm (hf i) (h i))
      (fun hab hbc i => Y.openRel_trans (hf i) (hab i) (hbc i))
      (fun g {_ _} h i => Y.openRel_equivariant (hf i) g (h i))

lemma exists_openRel_not {G : ProfiniteGrp} (Y : ProFinGSet G) {a b : Y.carrier} (hab : a ≠ b) :
    ∃ R, Y.IsOpenRel R ∧ ¬ R a b := by
  by_contra h
  apply hab
  apply Y.separated
  intro R hR
  by_contra hnot
  exact h ⟨R, hR, hnot⟩

lemma part2f (G : ProfiniteGrp) (Y : ProFinGSet G) (y₀ : Y.carrier)
    (hconn : IsConnected Y) :
    (∃ n : Nat, Nonempty (Y.carrier ≃ Fin n)) ↔ IsOpenSubgroup G (Stab G Y y₀) := by
  constructor
  · intro ⟨n, ⟨e⟩⟩
    let Rpair : Fin n → Fin n → (Y.carrier → Y.carrier → Prop) := fun i j =>
      if h : i = j then (fun _ _ => True)
      else Classical.choose (exists_openRel_not Y (fun heq => h (e.symm.injective heq)))
    have hRpair : ∀ i j, Y.IsOpenRel (Rpair i j) := by
      intro i j
      by_cases h : i = j
      · simp [Rpair, h]; exact Y.openRel_univ
      · simp only [Rpair, dif_neg h]
        exact (Classical.choose_spec (exists_openRel_not Y (fun heq => h (e.symm.injective heq)))).1
    have hRrow : ∀ i : Fin n, Y.IsOpenRel (fun a b => ∀ j : Fin n, Rpair i j a b) :=
      fun i => openRel_finAll Y n (Rpair i) (hRpair i)
    have hReq : Y.IsOpenRel (fun a b => ∀ i j : Fin n, Rpair i j a b) :=
      openRel_finAll Y n (fun i a b => ∀ j : Fin n, Rpair i j a b) hRrow
    obtain ⟨N, hN, hact⟩ := Y.openRel_contAct hReq
    have hsub : ∀ g, N g → Stab G Y y₀ g := by
      intro g hg
      change Y.act g y₀ = y₀
      have h1 := hact g y₀ hg (e (Y.act g y₀)) (e y₀)
      by_contra hne
      have hij : e (Y.act g y₀) ≠ e y₀ := fun h => hne (e.injective h)
      have hnot : ¬ Rpair (e (Y.act g y₀)) (e y₀) (e.symm (e (Y.act g y₀))) (e.symm (e y₀)) := by
        simp only [Rpair, dif_neg hij]
        exact (Classical.choose_spec (exists_openRel_not Y
          (fun heq => hij (e.symm.injective heq)))).2
      simp only [Equiv.symm_apply_apply] at hnot
      exact hnot h1
    exact ⟨(part2c G Y y₀).1, ⟨N, hN, hsub⟩⟩
  · intro ⟨_, N, hN, hsub⟩
    obtain ⟨n, q, hq, hiff⟩ := G.openNormal_finIndex hN
    have htrans := ((part2a G Y).1 hconn).2
    let f : Fin n → Y.carrier := fun i => Y.act (Classical.choose (hq i)) y₀
    have hf : Function.Surjective f := by
      intro y
      obtain ⟨g, rfl⟩ := htrans y₀ y
      have hqg : q (Classical.choose (hq (q g))) = q g := Classical.choose_spec (hq (q g))
      have hNg : N (G.mul (G.inv (Classical.choose (hq (q g)))) g) := (hiff _ _).1 hqg
      have hstab : Y.act (G.mul (G.inv (Classical.choose (hq (q g)))) g) y₀ = y₀ :=
        hsub _ hNg
      rw [Y.act_mul] at hstab
      exact ⟨q g, (act_inv_eq_iff Y _ (Y.act g y₀) y₀).mp hstab⟩
    haveI : Finite Y.carrier := Finite.of_surjective f hf
    exact Finite.exists_equiv_fin Y.carrier

/-! ### Section 4: Part 3 (Automorphism Groups, Galois Coverings, Universal Covering) -/

lemma normalizer_inv {G : ProfiniteGrp} {H : G.carrier → Prop} {g : G.carrier}
    (hg : Normalizer G H g) : Normalizer G H (G.inv g) := by
  intro h
  have h' := (hg (G.mul (G.mul (G.inv g) h) g)).symm
  rw [G.mul_assoc g, mul_inv_cancel_right, mul_inv_cancel_left'] at h'
  rwa [inv_inv]

lemma normalizer_mul {G : ProfiniteGrp} {H : G.carrier → Prop} {g₁ g₂ : G.carrier}
    (h₁ : Normalizer G H g₁) (h₂ : Normalizer G H g₂) :
    Normalizer G H (G.mul g₁ g₂) := by
  intro h
  rw [h₂ h, h₁ (G.mul (G.mul g₂ h) (G.inv g₂)), inv_mul]
  simp only [G.mul_assoc]

lemma stab_act_inv {G : ProfiniteGrp} (Y : ProFinGSet G) (y₀ : Y.carrier)
    (g : G.carrier) (hg : Normalizer G (Stab G Y y₀) g) :
    Stab G Y (Y.act (G.inv g) y₀) = Stab G Y y₀ := by
  funext x
  apply propext
  change Y.act x (Y.act (G.inv g) y₀) = Y.act (G.inv g) y₀ ↔ Stab G Y y₀ x
  rw [eq_comm, act_inv_eq_iff, ← Y.act_mul, ← Y.act_mul]
  exact (hg x).symm

lemma part3a (G : ProfiniteGrp) (Y : ProFinGSet G) (y₀ : Y.carrier)
    (hconn : IsConnected Y) :
    ∃ ψ : { g : G.carrier // Normalizer G (Stab G Y y₀) g } → ProFinGAut G Y,
      Function.Surjective ψ ∧
      (∀ g₁ g₂, ∃ h₁₂ : Normalizer G (Stab G Y y₀) (G.mul g₁.1 g₂.1),
        ψ ⟨G.mul g₁.1 g₂.1, h₁₂⟩ = autComp (ψ g₁) (ψ g₂)) ∧
      (∀ g₁ g₂, ψ g₁ = ψ g₂ ↔ Stab G Y y₀ (G.mul (G.inv g₁.1) g₂.1)) := by
  let H := Stab G Y y₀
  have hex : ∀ g : { g : G.carrier // Normalizer G H g },
      ∃ φ : ProFinGAut G Y, φ.toFun.toFun y₀ = Y.act (G.inv g.1) y₀ := by
    intro g
    exact (part2d G Y Y y₀ (Y.act (G.inv g.1) y₀) hconn hconn).2.2
      (stab_act_inv Y y₀ g.1 g.2).symm
  let ψ : { g : G.carrier // Normalizer G H g } → ProFinGAut G Y :=
    fun g => Classical.choose (hex g)
  have hψ : ∀ g, (ψ g).toFun.toFun y₀ = Y.act (G.inv g.1) y₀ :=
    fun g => Classical.choose_spec (hex g)
  have hsurj : Function.Surjective ψ := by
    intro φ
    have htrans := ((part2a G Y).1 hconn).2
    obtain ⟨g, hg⟩ := htrans y₀ (φ.toFun.toFun y₀)
    have hnorm : Normalizer G H (G.inv g) := by
      intro a
      change Y.act a y₀ = y₀ ↔ Y.act (G.mul (G.mul (G.inv g) a) (G.inv (G.inv g))) y₀ = y₀
      rw [inv_inv, Y.act_mul, Y.act_mul, hg, act_inv_eq_iff, ← φ.toFun.map_act]
      constructor
      · intro ha; rw [ha]; exact hg
      · intro ha
        have h' := congrArg φ.invFun.toFun ha
        rw [hg, φ.left_inv, φ.left_inv] at h'
        exact h'.symm
    have heq : ψ ⟨G.inv g, hnorm⟩ = φ := by
      apply proFinGIso_ext
      apply proFinGMap_ext
      apply map_ext_of_connected y₀ hconn
      rw [hψ, inv_inv, hg]
    exact ⟨⟨G.inv g, hnorm⟩, heq⟩
  have hmul : ∀ g₁ g₂, ∃ h₁₂ : Normalizer G H (G.mul g₁.1 g₂.1),
      ψ ⟨G.mul g₁.1 g₂.1, h₁₂⟩ = autComp (ψ g₁) (ψ g₂) := by
    intro g₁ g₂
    have heq : ψ ⟨G.mul g₁.1 g₂.1, normalizer_mul g₁.2 g₂.2⟩ = autComp (ψ g₁) (ψ g₂) := by
      apply proFinGIso_ext
      apply proFinGMap_ext
      apply map_ext_of_connected y₀ hconn
      change (ψ ⟨G.mul g₁.1 g₂.1, _⟩).toFun.toFun y₀ = (ψ g₁).toFun.toFun ((ψ g₂).toFun.toFun y₀)
      rw [hψ, hψ, (ψ g₁).toFun.map_act, hψ, ← Y.act_mul, inv_mul]
    exact ⟨normalizer_mul g₁.2 g₂.2, heq⟩
  have hker : ∀ g₁ g₂, ψ g₁ = ψ g₂ ↔ H (G.mul (G.inv g₁.1) g₂.1) := by
    intro g₁ g₂
    constructor
    · intro heq
      have hy0 : (ψ g₁).toFun.toFun y₀ = (ψ g₂).toFun.toFun y₀ := by rw [heq]
      rw [hψ, hψ] at hy0
      have h1 : Y.act (G.mul g₂.1 (G.inv g₁.1)) y₀ = y₀ := by
        rw [Y.act_mul, hy0, ← Y.act_mul, mul_inv_cancel, Y.act_one]
      have h2 : H (G.mul g₂.1 (G.inv g₁.1)) := h1
      have h3 : H (G.mul (G.mul (G.inv g₁.1) (G.mul g₂.1 (G.inv g₁.1))) (G.inv (G.inv g₁.1))) :=
        (normalizer_inv g₁.2 _).1 h2
      rw [inv_inv] at h3
      have h4 : G.mul (G.mul (G.inv g₁.1) (G.mul g₂.1 (G.inv g₁.1))) g₁.1 =
          G.mul (G.inv g₁.1) g₂.1 := by
        rw [G.mul_assoc (G.inv g₁.1), G.mul_assoc g₂.1, G.inv_mul_cancel, G.mul_one]
      rwa [h4] at h3
    · intro hmem
      apply proFinGIso_ext
      apply proFinGMap_ext
      apply map_ext_of_connected y₀ hconn
      rw [hψ, hψ]
      have h1 : H (G.mul (G.mul g₁.1 (G.mul (G.inv g₁.1) g₂.1)) (G.inv g₁.1)) :=
        (g₁.2 _).1 hmem
      rw [mul_inv_cancel_left'] at h1
      change Y.act (G.mul g₂.1 (G.inv g₁.1)) y₀ = y₀ at h1
      rw [Y.act_mul] at h1
      exact ((act_inv_eq_iff Y g₂.1 y₀ (Y.act (G.inv g₁.1) y₀)).mpr h1).symm
  exact ⟨ψ, hsurj, hmul, hker⟩

lemma part3b (G : ProfiniteGrp) (Y : ProFinGSet G) (y₀ : Y.carrier)
    (hconn : IsConnected Y) :
    IsGaloisCovering G Y ↔ IsClosedNormalSubgroup G (Stab G Y y₀) := by
  constructor
  · intro ⟨_, haut⟩
    constructor
    · exact part2c G Y y₀
    · intro g a ha
      obtain ⟨φ, hφ⟩ := haut y₀ (Y.act (G.inv g) y₀)
      change Y.act (G.mul (G.mul g a) (G.inv g)) y₀ = y₀
      rw [Y.act_mul, Y.act_mul, ← hφ, ← φ.toFun.map_act]
      change Y.act a y₀ = y₀ at ha
      rw [ha, hφ, ← Y.act_mul, mul_inv_cancel, Y.act_one]
  · intro ⟨_, hnorm⟩
    constructor
    · exact hconn
    · intro y₁ y₂
      have hnormAll : ∀ g : G.carrier, Normalizer G (Stab G Y y₀) g := by
        intro g a
        constructor
        · exact hnorm g a
        · intro h
          have h' := hnorm (G.inv g) _ h
          rw [inv_inv, ← G.mul_assoc (G.inv g), mul_inv_cancel_left G, inv_mul_cancel_right G] at h'
          exact h'
      have htrans := ((part2a G Y).1 hconn).2
      obtain ⟨g₁, rfl⟩ := htrans y₀ y₁
      obtain ⟨g₂, rfl⟩ := htrans y₀ y₂
      have hstab : Stab G Y (Y.act g₁ y₀) = Stab G Y (Y.act g₂ y₀) := by
        funext x
        apply propext
        change Y.act x (Y.act g₁ y₀) = Y.act g₁ y₀ ↔ Y.act x (Y.act g₂ y₀) = Y.act g₂ y₀
        have hL : Y.act x (Y.act g₁ y₀) = Y.act g₁ y₀ ↔
            Stab G Y y₀ (G.mul (G.mul (G.inv g₁) x) g₁) := by
          rw [eq_comm, ← act_inv_eq_iff, ← Y.act_mul, ← Y.act_mul]
          rfl
        have hR : Y.act x (Y.act g₂ y₀) = Y.act g₂ y₀ ↔
            Stab G Y y₀ (G.mul (G.mul (G.inv g₂) x) g₂) := by
          rw [eq_comm, ← act_inv_eq_iff, ← Y.act_mul, ← Y.act_mul]
          rfl
        have hN₁ : Stab G Y y₀ (G.mul (G.mul (G.inv g₁) x) g₁) ↔ Stab G Y y₀ x := by
          simpa [inv_inv] using (normalizer_inv (hnormAll g₁) x).symm
        have hN₂ : Stab G Y y₀ (G.mul (G.mul (G.inv g₂) x) g₂) ↔ Stab G Y y₀ x := by
          simpa [inv_inv] using (normalizer_inv (hnormAll g₂) x).symm
        exact hL.trans (hN₁.trans (hN₂.symm.trans hR.symm))
      exact (part2d G Y Y (Y.act g₁ y₀) (Y.act g₂ y₀) hconn hconn).2.2 hstab

def qIsOpenNormal {G : ProfiniteGrp} (Y : ProFinGSet G) (qFun : G.carrier → ProFinGAut G Y)
    (M : ProFinGAut G Y → Prop) : Prop :=
  M (proFinGIsoId Y) ∧
  (∀ a b, M a → M b → M (autComp a b)) ∧
  (∀ a, M a → M (proFinGIsoSymm a)) ∧
  (∀ g a, M a → M (autComp (autComp g a) (proFinGIsoSymm g))) ∧
  ∃ N, G.IsOpenNormal N ∧ ∀ x, N x → M (qFun x)

lemma galoisCompleteUniv {G : ProfiniteGrp} (Y : ProFinGSet G) (qFun : G.carrier → ProFinGAut G Y) :
    qIsOpenNormal Y qFun (fun _ => True) :=
  ⟨trivial, fun _ _ _ _ => trivial, fun _ _ => trivial,
    fun _ _ _ => trivial, ⟨fun _ => True, G.openNormal_univ, fun _ _ => trivial⟩⟩

lemma galoisCompleteInter {G : ProfiniteGrp} (Y : ProFinGSet G) (qFun : G.carrier → ProFinGAut G Y)
    {M₁ M₂ : ProFinGAut G Y → Prop}
    (h₁ : qIsOpenNormal Y qFun M₁) (h₂ : qIsOpenNormal Y qFun M₂) :
    qIsOpenNormal Y qFun (fun x => M₁ x ∧ M₂ x) := by
  obtain ⟨o₁, m₁, i₁, c₁, N₁, hN₁, hNM₁⟩ := h₁
  obtain ⟨o₂, m₂, i₂, c₂, N₂, hN₂, hNM₂⟩ := h₂
  exact ⟨⟨o₁, o₂⟩, fun _ _ ha hb => ⟨m₁ _ _ ha.1 hb.1, m₂ _ _ ha.2 hb.2⟩,
    fun _ ha => ⟨i₁ _ ha.1, i₂ _ ha.2⟩,
    fun g a ha => ⟨c₁ g a ha.1, c₂ g a ha.2⟩,
    ⟨fun x => N₁ x ∧ N₂ x, G.openNormal_inter hN₁ hN₂,
      fun x hx => ⟨hNM₁ x hx.1, hNM₂ x hx.2⟩⟩⟩

lemma galoisQuotGrp_complete (G : ProfiniteGrp) (Y : ProFinGSet G)
    (qFun : G.carrier → ProFinGAut G Y)
    (hqFun_surj : Function.Surjective qFun)
    (hqFun_mul : ∀ a b, qFun (G.mul a b) = autComp (qFun a) (qFun b))
    (hqFun_inv : ∀ x, qFun (G.inv x) = proFinGIsoSymm (qFun x))
    (f : (N : ProFinGAut G Y → Prop) → qIsOpenNormal Y qFun N → ProFinGAut G Y)
    (hcompat : ∀ N₁ (h₁ : qIsOpenNormal Y qFun N₁) N₂ (h₂ : qIsOpenNormal Y qFun N₂),
      (∀ x, N₁ x → N₂ x) → N₂ (autComp (proFinGIsoSymm (f N₁ h₁)) (f N₂ h₂))) :
    ∃ g : ProFinGAut G Y, ∀ N (h : qIsOpenNormal Y qFun N),
      N (autComp (proFinGIsoSymm g) (f N h)) := by
  let E : (M : ProFinGAut G Y → Prop) → qIsOpenNormal Y qFun M → Set G.carrier :=
    fun M hM => { g : G.carrier | M (autComp (proFinGIsoSymm (qFun g)) (f M hM)) }
  let S : Set (Set G.carrier) :=
    { A | ∃ (M : ProFinGAut G Y → Prop) (hM : qIsOpenNormal Y qFun M), A = E M hM }
  have hne : ∀ (M : ProFinGAut G Y → Prop) (hM : qIsOpenNormal Y qFun M), (E M hM).Nonempty := by
    intro M hM
    obtain ⟨g, hg⟩ := hqFun_surj (f M hM)
    have hmem : M (autComp (proFinGIsoSymm (qFun g)) (f M hM)) := by
      rw [hg, autInv_comp]; exact hM.1
    exact ⟨g, hmem⟩
  have hanti : ∀ (M₁ : ProFinGAut G Y → Prop) (h₁ : qIsOpenNormal Y qFun M₁)
      (M₂ : ProFinGAut G Y → Prop) (h₂ : qIsOpenNormal Y qFun M₂),
      E (fun x => M₁ x ∧ M₂ x) (galoisCompleteInter Y qFun h₁ h₂) ⊆ E M₁ h₁ ∩ E M₂ h₂ := by
    intro M₁ h₁ M₂ h₂ g hg
    have h12 := hcompat (fun x => M₁ x ∧ M₂ x) (galoisCompleteInter Y qFun h₁ h₂) M₁ h₁ (fun _ h => h.1)
    have h21 := hcompat (fun x => M₁ x ∧ M₂ x) (galoisCompleteInter Y qFun h₁ h₂) M₂ h₂ (fun _ h => h.2)
    have hm1 := h₁.2.1 _ _ hg.1 h12
    have hm2 := h₂.2.1 _ _ hg.2 h21
    have heq : ∀ (φ₁ φ₂ φ₃ : ProFinGAut G Y),
        autComp (autComp (proFinGIsoSymm φ₁) φ₂) (autComp (proFinGIsoSymm φ₂) φ₃) =
          autComp (proFinGIsoSymm φ₁) φ₃ := by
      intro φ₁ φ₂ φ₃
      rw [autComp_assoc, ← autComp_assoc φ₂, autComp_inv, id_autComp]
    rw [heq] at hm1 hm2
    exact ⟨hm1, hm2⟩
  have hfip := fip_of_antitone (interIdx := fun M₁ M₂ x => M₁ x ∧ M₂ x)
    (galoisCompleteUniv Y qFun) (fun {M₁ M₂} h₁ h₂ => galoisCompleteInter Y qFun h₁ h₂) E hne hanti
  obtain ⟨g, hg⟩ := exists_limit_of_fip G S hfip
  have hg' : ∀ (M : ProFinGAut G Y → Prop) (hM : qIsOpenNormal Y qFun M),
      M (autComp (proFinGIsoSymm (qFun g)) (f M hM)) := by
    intro M hM
    have ⟨_, hMmul, _, _, N, hN, hNM⟩ := hM
    obtain ⟨a, ha, hNga⟩ := hg (E M hM) ⟨M, hM, rfl⟩ N hN
    have hM1 : M (qFun (G.mul (G.inv g) a)) := hNM _ hNga
    rw [hqFun_mul, hqFun_inv] at hM1
    have hm := hMmul _ _ hM1 ha
    have heq : autComp (autComp (proFinGIsoSymm (qFun g)) (qFun a))
        (autComp (proFinGIsoSymm (qFun a)) (f M hM)) =
        autComp (proFinGIsoSymm (qFun g)) (f M hM) := by
      rw [autComp_assoc, ← autComp_assoc (qFun a), autComp_inv, id_autComp]
    rwa [heq] at hm
  exact ⟨qFun g, hg'⟩

noncomputable def galoisQuotGrp (G : ProfiniteGrp) (Y : ProFinGSet G) (y₀ : Y.carrier)
    (hclosed : IsClosedSubgroup G (Stab G Y y₀))
    (qFun : G.carrier → ProFinGAut G Y)
    (hqFun_surj : Function.Surjective qFun)
    (hqFun_mul : ∀ a b, qFun (G.mul a b) = autComp (qFun a) (qFun b))
    (hqFun_one : qFun G.one = proFinGIsoId Y)
    (hqFun_ker : ∀ g, qFun g = proFinGIsoId Y ↔ Stab G Y y₀ g)
    (hqFun_inv : ∀ x, qFun (G.inv x) = proFinGIsoSymm (qFun x))
    (hqFun_ker_diff : ∀ n g, qFun n = qFun g → Stab G Y y₀ (G.mul (G.inv n) g)) :
    ProfiniteGrp where
  carrier := ProFinGAut G Y
  one := proFinGIsoId Y
  mul := autComp
  inv := proFinGIsoSymm
  mul_assoc := autComp_assoc
  one_mul := id_autComp
  mul_one := autComp_id
  inv_mul_cancel := autInv_comp
  IsOpenNormal := qIsOpenNormal Y qFun
  openNormal_one := fun hM => hM.1
  openNormal_mul := fun {M} hM {a b} ha hb => hM.2.1 a b ha hb
  openNormal_inv := fun {M} hM {a} ha => hM.2.2.1 a ha
  openNormal_conj := fun {M} hM g {a} ha => hM.2.2.2.1 g a ha
  openNormal_finIndex := by
    intro M ⟨hM1, hMmul, hMinv, _, N, hN, hNM⟩
    obtain ⟨n, qG, hqG, hiffG⟩ := G.openNormal_finIndex hN
    have hrefl : ∀ x, M (autComp (proFinGIsoSymm x) x) := fun x => by rw [autInv_comp]; exact hM1
    have hsymm : ∀ {x y}, M (autComp (proFinGIsoSymm x) y) →
        M (autComp (proFinGIsoSymm y) x) := by
      intro x y hxy
      have hi := hMinv _ hxy
      have heq : proFinGIsoSymm (autComp (proFinGIsoSymm x) y) =
          autComp (proFinGIsoSymm y) x := by
        apply proFinGIso_ext; apply proFinGMap_ext; rfl
      rwa [heq] at hi
    have htrans : ∀ {x y z}, M (autComp (proFinGIsoSymm x) y) →
        M (autComp (proFinGIsoSymm y) z) → M (autComp (proFinGIsoSymm x) z) := by
      intro x y z hxy hyz
      have hm := hMmul _ _ hxy hyz
      have heq : autComp (autComp (proFinGIsoSymm x) y) (autComp (proFinGIsoSymm y) z) =
          autComp (proFinGIsoSymm x) z := by
        rw [autComp_assoc, ← autComp_assoc y, autComp_inv, id_autComp]
      rwa [heq] at hm
    have hf : ∀ a, ∃ i, M (autComp (proFinGIsoSymm (qFun (Classical.choose (hqG i)))) a) := by
      intro a
      obtain ⟨g, rfl⟩ := hqFun_surj a
      have hmem : M (qFun (G.mul (G.inv (Classical.choose (hqG (qG g)))) g)) :=
        hNM _ ((hiffG _ _).1 (Classical.choose_spec (hqG (qG g))))
      rw [hqFun_mul, hqFun_inv] at hmem
      exact ⟨qG g, hmem⟩
    exact finQuot_of_finSurj (fun a b => M (autComp (proFinGIsoSymm a) b))
      hrefl hsymm htrans (fun i => qFun (Classical.choose (hqG i))) hf
  openNormal_univ := galoisCompleteUniv Y qFun
  openNormal_inter := fun h₁ h₂ => galoisCompleteInter Y qFun h₁ h₂
  openNormal_superset := by
    intro M₁ M₂ ⟨_, _, _, _, N, hN, hNM⟩ hsub h1 hm hi hc
    exact ⟨h1, fun _ _ ha hb => hm ha hb, fun _ ha => hi ha, fun g _ ha => hc g ha,
      ⟨N, hN, fun x hx => hsub _ (hNM x hx)⟩⟩
  separated := by
    intro φ hφ
    obtain ⟨g, rfl⟩ := hqFun_surj φ
    have hg_inv_stab : Stab G Y y₀ (G.inv g) := by
      apply hclosed.2
      intro N hN
      let MN : ProFinGAut G Y → Prop := fun x => ∃ n, N n ∧ qFun n = x
      have hMN : qIsOpenNormal Y qFun MN := by
        have hMN1 : MN (proFinGIsoId Y) := ⟨G.one, G.openNormal_one hN, hqFun_one⟩
        have hMNm : ∀ a b, MN a → MN b → MN (autComp a b) := by
          rintro _ _ ⟨n₁, hn₁, rfl⟩ ⟨n₂, hn₂, rfl⟩
          exact ⟨G.mul n₁ n₂, G.openNormal_mul hN hn₁ hn₂, hqFun_mul n₁ n₂⟩
        have hMNi : ∀ a, MN a → MN (proFinGIsoSymm a) := by
          rintro _ ⟨n, hn, rfl⟩
          exact ⟨G.inv n, G.openNormal_inv hN hn, hqFun_inv n⟩
        have hMNc : ∀ γ a, MN a → MN (autComp (autComp γ a) (proFinGIsoSymm γ)) := by
          rintro γ _ ⟨n, hn, rfl⟩
          obtain ⟨g₀, rfl⟩ := hqFun_surj γ
          have heq' : qFun (G.mul (G.mul g₀ n) (G.inv g₀)) =
              autComp (autComp (qFun g₀) (qFun n)) (proFinGIsoSymm (qFun g₀)) := by
            rw [hqFun_mul, hqFun_mul, hqFun_inv]
          exact ⟨G.mul (G.mul g₀ n) (G.inv g₀), G.openNormal_conj hN g₀ hn, heq'⟩
        exact ⟨hMN1, hMNm, hMNi, hMNc, ⟨N, hN, fun x hx => ⟨x, hx, rfl⟩⟩⟩
      obtain ⟨n, hn, hqn⟩ := hφ MN hMN
      have hker_ng : Stab G Y y₀ (G.mul (G.inv n) g) := hqFun_ker_diff n g hqn
      have hker_gn : Stab G Y y₀ (G.mul (G.inv g) n) := by
        have hi := hclosed.1.2.2 _ hker_ng
        rwa [inv_mul, inv_inv] at hi
      have hn' : N (G.mul (G.inv (G.inv g)) (G.mul (G.inv g) n)) := by
        rwa [inv_inv, mul_inv_cancel_left']
      exact ⟨G.mul (G.inv g) n, hker_gn, hn'⟩
    have hg_stab : Stab G Y y₀ g := by
      have h := hclosed.1.2.2 _ hg_inv_stab
      rwa [inv_inv] at h
    exact (hqFun_ker g).2 hg_stab
  complete := galoisQuotGrp_complete G Y qFun hqFun_surj hqFun_mul hqFun_inv

noncomputable def galoisQuotHom (G : ProfiniteGrp) (Y : ProFinGSet G) (y₀ : Y.carrier)
    (hclosed : IsClosedSubgroup G (Stab G Y y₀))
    (qFun : G.carrier → ProFinGAut G Y)
    (hqFun_surj : Function.Surjective qFun)
    (hqFun_mul : ∀ a b, qFun (G.mul a b) = autComp (qFun a) (qFun b))
    (hqFun_one : qFun G.one = proFinGIsoId Y)
    (hqFun_ker : ∀ g, qFun g = proFinGIsoId Y ↔ Stab G Y y₀ g)
    (hqFun_inv : ∀ x, qFun (G.inv x) = proFinGIsoSymm (qFun x))
    (hqFun_ker_diff : ∀ n g, qFun n = qFun g → Stab G Y y₀ (G.mul (G.inv n) g)) :
    ProfiniteGrpHom G (galoisQuotGrp G Y y₀ hclosed qFun hqFun_surj hqFun_mul hqFun_one
      hqFun_ker hqFun_inv hqFun_ker_diff) where
  toFun := qFun
  map_mul := hqFun_mul
  continuous := by
    intro M ⟨hM1, hMmul, hMinv, hMconj, N, hN, hNM⟩
    have h1 : M (qFun G.one) := by rw [hqFun_one]; exact hM1
    have h2 : ∀ {a b}, M (qFun a) → M (qFun b) → M (qFun (G.mul a b)) := by
      intro a b ha hb; rw [hqFun_mul]; exact hMmul _ _ ha hb
    have h3 : ∀ {a}, M (qFun a) → M (qFun (G.inv a)) := by
      intro a ha
      rw [hqFun_inv]; exact hMinv _ ha
    have h4 : ∀ g {a}, M (qFun a) → M (qFun (G.mul (G.mul g a) (G.inv g))) := by
      intro g a ha
      rw [hqFun_mul, hqFun_mul, hqFun_inv]
      exact hMconj _ _ ha
    exact G.openNormal_superset hN hNM h1 h2 h3 h4

lemma part3c (G : ProfiniteGrp) (Y : ProFinGSet G) (y₀ : Y.carrier)
    (hgal : IsGaloisCovering G Y) :
    ∃ (Q : ProfiniteGrp) (q : ProfiniteGrpHom G Q) (e : Q.carrier ≃ ProFinGAut G Y),
      Function.Surjective q.toFun ∧
      (∀ g, q.toFun g = Q.one ↔ Stab G Y y₀ g) ∧
      (∀ a b, e (Q.mul a b) = autComp (e a) (e b)) := by
  have hconn := hgal.1
  obtain ⟨hclosed, hnorm⟩ := (part3b G Y y₀ hconn).1 hgal
  have hnormAll : ∀ g : G.carrier, Normalizer G (Stab G Y y₀) g := by
    intro g a
    constructor
    · exact hnorm g a
    · intro h
      have h' := hnorm (G.inv g) _ h
      rw [inv_inv, ← G.mul_assoc (G.inv g), mul_inv_cancel_left G, inv_mul_cancel_right G] at h'
      exact h'
  obtain ⟨ψ, hsurj, hmul, hker⟩ := part3a G Y y₀ hconn
  let qFun : G.carrier → ProFinGAut G Y := fun g => ψ ⟨g, hnormAll g⟩
  have hqFun_surj : Function.Surjective qFun := by
    intro φ
    obtain ⟨⟨g, hg⟩, rfl⟩ := hsurj φ
    exact ⟨g, rfl⟩
  have hqFun_mul : ∀ a b, qFun (G.mul a b) = autComp (qFun a) (qFun b) := by
    intro a b
    obtain ⟨h12, heq⟩ := hmul ⟨a, hnormAll a⟩ ⟨b, hnormAll b⟩
    exact heq
  have hqFun_one : qFun G.one = proFinGIsoId Y := by
    have h1 : qFun G.one = autComp (qFun G.one) (qFun G.one) := by
      simpa [G.one_mul] using hqFun_mul G.one G.one
    have h2 := congrArg (autComp (proFinGIsoSymm (qFun G.one))) h1
    rw [autInv_comp, ← autComp_assoc, autInv_comp, id_autComp] at h2
    exact h2.symm
  have hqFun_ker : ∀ g, qFun g = proFinGIsoId Y ↔ Stab G Y y₀ g := by
    intro g
    rw [← hqFun_one]
    have hk := hker ⟨G.one, hnormAll G.one⟩ ⟨g, hnormAll g⟩
    rw [inv_one, G.one_mul] at hk
    exact eq_comm.trans hk
  have hqFun_inv : ∀ x, qFun (G.inv x) = proFinGIsoSymm (qFun x) := by
    intro x
    have heq : autComp (qFun (G.inv x)) (qFun x) = proFinGIsoId Y := by
      rw [← hqFun_mul, G.inv_mul_cancel, hqFun_one]
    have h2 := congrArg (fun z => autComp z (proFinGIsoSymm (qFun x))) heq
    rw [autComp_assoc, autComp_inv, autComp_id, id_autComp] at h2
    exact h2
  have hqFun_ker_diff : ∀ n g, qFun n = qFun g → Stab G Y y₀ (G.mul (G.inv n) g) :=
    fun n g h => (hker ⟨n, hnormAll n⟩ ⟨g, hnormAll g⟩).1 h
  let Q := galoisQuotGrp G Y y₀ hclosed qFun hqFun_surj hqFun_mul hqFun_one
    hqFun_ker hqFun_inv hqFun_ker_diff
  let q := galoisQuotHom G Y y₀ hclosed qFun hqFun_surj hqFun_mul hqFun_one
    hqFun_ker hqFun_inv hqFun_ker_diff
  exact ⟨Q, q, Equiv.refl _, hqFun_surj, hqFun_ker, fun _ _ => rfl⟩

lemma part3d (G : ProfiniteGrp) :
    ∃ (Y_univ : ProFinGSet G) (y₀ : Y_univ.carrier)
        (e : G.carrier ≃ ProFinGAut G Y_univ),
      IsGaloisCovering G Y_univ ∧
      Stab G Y_univ y₀ = (fun g => g = G.one) ∧
      (∀ a b, e (G.mul a b) = autComp (e a) (e b)) := by
  have h1_closed : IsClosedSubgroup G (fun g => g = G.one) := by
    constructor
    · constructor
      · rfl
      · constructor
        · intro a b ha hb; subst ha; subst hb; exact G.one_mul G.one
        · intro a ha; subst ha; exact inv_one G
    · intro g hg
      apply G.separated
      intro N hN
      obtain ⟨h, hh, hNgh⟩ := hg N hN
      subst hh
      rw [G.mul_one] at hNgh
      have hi := G.openNormal_inv hN hNgh
      rwa [inv_inv] at hi
  obtain ⟨Y, y₀, hconn, hstab⟩ := part2b G (fun g => g = G.one) h1_closed
  have hnorm : IsClosedNormalSubgroup G (Stab G Y y₀) := by
    rw [hstab]
    constructor
    · exact h1_closed
    · intro g a ha
      subst ha
      rw [G.mul_one, mul_inv_cancel]
  have hgal : IsGaloisCovering G Y := (part3b G Y y₀ hconn).2 hnorm
  obtain ⟨ψ, hsurj, hmul, hker⟩ := part3a G Y y₀ hconn
  have hnormAll : ∀ g : G.carrier, Normalizer G (Stab G Y y₀) g := by
    intro g h
    rw [hstab]
    constructor
    · intro hh; subst hh; rw [G.mul_one, mul_inv_cancel]
    · intro hh
      have h1 := congrArg (fun z => G.mul (G.inv g) (G.mul z g)) hh
      rw [inv_mul_cancel_right G, ← G.mul_assoc, G.inv_mul_cancel, G.one_mul,
        G.one_mul, G.inv_mul_cancel] at h1
      exact h1
  let f : G.carrier → ProFinGAut G Y := fun g => ψ ⟨g, hnormAll g⟩
  have hbij : Function.Bijective f := by
    constructor
    · intro a b hab
      have hk := (hker ⟨a, hnormAll a⟩ ⟨b, hnormAll b⟩).1 hab
      have hk' : G.mul (G.inv a) b = G.one := by
        simpa [hstab] using hk
      exact eq_of_inv_mul_eq_one G hk'
    · intro φ
      obtain ⟨⟨g, hg⟩, rfl⟩ := hsurj φ
      exact ⟨g, rfl⟩
  exact ⟨Y, y₀, Equiv.ofBijective f hbij, hgal, hstab,
    fun a b => (hmul ⟨a, hnormAll a⟩ ⟨b, hnormAll b⟩).2⟩

/-! ### Section 5: Part 4 (Milne's X_{k^sep} -> X) -/

def sepIsOpenRel (G Gk : ProfiniteGrp) (p : ProfiniteGrpHom G Gk)
    (R : Gk.carrier → Gk.carrier → Prop) : Prop :=
  (∀ y, R y y) ∧
  (∀ {y₁ y₂}, R y₁ y₂ → R y₂ y₁) ∧
  (∀ {y₁ y₂ y₃}, R y₁ y₂ → R y₂ y₃ → R y₁ y₃) ∧
  (∀ g {y₁ y₂}, R y₁ y₂ → R (Gk.mul (p.toFun g) y₁) (Gk.mul (p.toFun g) y₂)) ∧
  ∃ M, Gk.IsOpenNormal M ∧ ∀ y₁ y₂, M (Gk.mul (Gk.inv y₁) y₂) → R y₁ y₂

lemma sepRelOfM (G Gk : ProfiniteGrp) (p : ProfiniteGrpHom G Gk)
    {M : Gk.carrier → Prop} (hM : Gk.IsOpenNormal M) :
    sepIsOpenRel G Gk p (fun a b => M (Gk.mul (Gk.inv a) b)) := by
  have hr : ∀ y, M (Gk.mul (Gk.inv y) y) := fun y => by
    simp only [Gk.inv_mul_cancel]; exact Gk.openNormal_one hM
  have hs : ∀ {a b}, M (Gk.mul (Gk.inv a) b) → M (Gk.mul (Gk.inv b) a) := by
    intro a b hab
    have hi := Gk.openNormal_inv hM hab
    rwa [inv_mul, inv_inv] at hi
  have ht : ∀ {a b c}, M (Gk.mul (Gk.inv a) b) → M (Gk.mul (Gk.inv b) c) →
      M (Gk.mul (Gk.inv a) c) := by
    intro a b c hab hbc
    have hm := Gk.openNormal_mul hM hab hbc
    have heq : Gk.mul (Gk.mul (Gk.inv a) b) (Gk.mul (Gk.inv b) c) =
        Gk.mul (Gk.inv a) c := by
      rw [Gk.mul_assoc, mul_inv_cancel_left']
    rwa [heq] at hm
  have he : ∀ g {a b}, M (Gk.mul (Gk.inv a) b) →
      M (Gk.mul (Gk.inv (Gk.mul (p.toFun g) a)) (Gk.mul (p.toFun g) b)) := by
    intro g a b hab
    rwa [inv_mul, Gk.mul_assoc, ← Gk.mul_assoc (Gk.inv (p.toFun g)) (p.toFun g) b,
      Gk.inv_mul_cancel, Gk.one_mul]
  exact ⟨hr, hs, ht, he, ⟨M, hM, fun _ _ h => h⟩⟩

noncomputable def sepGSet (G Gk : ProfiniteGrp) (p : ProfiniteGrpHom G Gk) :
    ProFinGSet G where
  carrier := Gk.carrier
  act := fun g y => Gk.mul (p.toFun g) y
  act_one := fun y => by rw [hom_map_one, Gk.one_mul]
  act_mul := fun g₁ g₂ y => by rw [p.map_mul, Gk.mul_assoc]
  IsOpenRel := sepIsOpenRel G Gk p
  openRel_refl := fun hR => hR.1
  openRel_symm := fun hR => hR.2.1
  openRel_trans := fun hR => hR.2.2.1
  openRel_equivariant := fun hR => hR.2.2.2.1
  openRel_finQuot := by
    intro R ⟨hrefl, hsymm, htrans, _, M, hM, hMR⟩
    obtain ⟨n, q, hq, hiff⟩ := Gk.openNormal_finIndex hM
    exact finQuot_of_refined R hrefl @hsymm @htrans q hq
      (fun a b hab => hMR a b ((hiff a b).1 hab))
  openRel_contAct := by
    intro R ⟨_, _, _, _, M, hM, hMR⟩
    have hact : ∀ g y, M (p.toFun g) → R (Gk.mul (p.toFun g) y) y := by
      intro g y hg
      apply hMR
      rw [inv_mul]
      exact openNormal_conj_inv Gk hM y (Gk.openNormal_inv hM hg)
    exact ⟨fun g => M (p.toFun g), p.continuous M hM, hact⟩
  openRel_univ := ⟨fun _ => trivial, fun {_ _} _ => trivial, fun {_ _ _} _ _ => trivial,
    fun _ {_ _} _ => trivial, ⟨_, Gk.openNormal_univ, fun _ _ _ => trivial⟩⟩
  openRel_inter := by
    intro R₁ R₂ h₁ h₂
    obtain ⟨r₁, s₁, t₁, e₁, M₁, hM₁, hMR₁⟩ := h₁
    obtain ⟨r₂, s₂, t₂, e₂, M₂, hM₂, hMR₂⟩ := h₂
    exact ⟨fun y => ⟨r₁ y, r₂ y⟩, fun h => ⟨s₁ h.1, s₂ h.2⟩,
      fun ha hb => ⟨t₁ ha.1 hb.1, t₂ ha.2 hb.2⟩,
      fun g _ _ h => ⟨e₁ g h.1, e₂ g h.2⟩,
      ⟨fun x => M₁ x ∧ M₂ x, Gk.openNormal_inter hM₁ hM₂,
        fun y₁ y₂ h => ⟨hMR₁ y₁ y₂ h.1, hMR₂ y₁ y₂ h.2⟩⟩⟩
  openRel_superset := by
    intro R S hR hsub hrefl hsymm htrans heq
    obtain ⟨_, _, _, _, M, hM, hMR⟩ := hR
    exact ⟨hrefl, hsymm, htrans, heq, ⟨M, hM, fun y₁ y₂ h => hsub y₁ y₂ (hMR y₁ y₂ h)⟩⟩
  separated := by
    intro y₁ y₂ hy
    apply eq_of_inv_mul_eq_one Gk
    apply Gk.separated
    intro M hM
    exact hy _ (sepRelOfM G Gk p hM)
  complete := by
    intro f hcompat
    let RM : (M : Gk.carrier → Prop) → Gk.IsOpenNormal M → Gk.carrier → Gk.carrier → Prop :=
      fun M _ a b => M (Gk.mul (Gk.inv a) b)
    have hRM : ∀ M hM, sepIsOpenRel G Gk p (RM M hM) := fun _ hM => sepRelOfM G Gk p hM
    let fGk : (M : Gk.carrier → Prop) → Gk.IsOpenNormal M → Gk.carrier :=
      fun M hM => f (RM M hM) (hRM M hM)
    have hcompatGk : ∀ (M₁ : Gk.carrier → Prop) (h₁ : Gk.IsOpenNormal M₁)
        (M₂ : Gk.carrier → Prop) (h₂ : Gk.IsOpenNormal M₂), (∀ x, M₁ x → M₂ x) →
        M₂ (Gk.mul (Gk.inv (fGk M₁ h₁)) (fGk M₂ h₂)) := by
      intro M₁ h₁ M₂ h₂ hsub
      exact hcompat (RM M₁ h₁) (hRM M₁ h₁) (RM M₂ h₂) (hRM M₂ h₂) (fun _ _ h => hsub _ h)
    obtain ⟨y, hy⟩ := Gk.complete fGk hcompatGk
    have hy' : ∀ (R : Gk.carrier → Gk.carrier → Prop) (hR : sepIsOpenRel G Gk p R),
        R y (f R hR) := by
      intro R hR
      have ⟨_, _, htrans, _, M, hM, hMR⟩ := hR
      have hyM : RM M hM y (fGk M hM) := hy M hM
      have h1 : R y (fGk M hM) := hMR _ _ hyM
      have h2 : R (fGk M hM) (f R hR) :=
        hcompat (RM M hM) (hRM M hM) R hR hMR
      exact htrans h1 h2
    exact ⟨y, hy'⟩

noncomputable def sepAutMap (G Gk : ProfiniteGrp) (p : ProfiniteGrpHom G Gk)
    (a : Gk.carrier) : ProFinGMap (sepGSet G Gk p) (sepGSet G Gk p) where
  toFun := fun y => Gk.mul y (Gk.inv a)
  map_act := fun g y => Gk.mul_assoc (p.toFun g) y (Gk.inv a)
  continuous := by
    intro R ⟨hrefl, hsymm, htrans, heq, M, hM, hMR⟩
    have hr : ∀ y, R (Gk.mul y (Gk.inv a)) (Gk.mul y (Gk.inv a)) := fun y => hrefl _
    have hs : ∀ {y₁ y₂}, R (Gk.mul y₁ (Gk.inv a)) (Gk.mul y₂ (Gk.inv a)) →
        R (Gk.mul y₂ (Gk.inv a)) (Gk.mul y₁ (Gk.inv a)) := fun h => hsymm h
    have ht : ∀ {y₁ y₂ y₃}, R (Gk.mul y₁ (Gk.inv a)) (Gk.mul y₂ (Gk.inv a)) →
        R (Gk.mul y₂ (Gk.inv a)) (Gk.mul y₃ (Gk.inv a)) →
        R (Gk.mul y₁ (Gk.inv a)) (Gk.mul y₃ (Gk.inv a)) := fun h₁₂ h₂₃ => htrans h₁₂ h₂₃
    have he : ∀ g {y₁ y₂}, R (Gk.mul y₁ (Gk.inv a)) (Gk.mul y₂ (Gk.inv a)) →
        R (Gk.mul (Gk.mul (p.toFun g) y₁) (Gk.inv a))
          (Gk.mul (Gk.mul (p.toFun g) y₂) (Gk.inv a)) := by
      intro g y₁ y₂ h
      rw [Gk.mul_assoc, Gk.mul_assoc]
      exact heq g h
    have hsub : ∀ y₁ y₂, M (Gk.mul (Gk.inv y₁) y₂) →
        R (Gk.mul y₁ (Gk.inv a)) (Gk.mul y₂ (Gk.inv a)) := by
      intro y₁ y₂ h
      apply hMR
      have hc := Gk.openNormal_conj hM a h
      rw [← Gk.mul_assoc a, Gk.mul_assoc] at hc
      rw [inv_mul Gk, inv_inv Gk]
      exact hc
    exact ⟨hr, hs, ht, he, ⟨M, hM, hsub⟩⟩

noncomputable def sepAut (G Gk : ProfiniteGrp) (p : ProfiniteGrpHom G Gk)
    (a : Gk.carrier) : ProFinGAut G (sepGSet G Gk p) where
  toFun := sepAutMap G Gk p a
  invFun := sepAutMap G Gk p (Gk.inv a)
  left_inv := fun (y : Gk.carrier) => by
    change Gk.mul (Gk.mul y (Gk.inv a)) (Gk.inv (Gk.inv a)) = y
    rw [inv_inv Gk, inv_mul_cancel_right Gk]
  right_inv := fun (y : Gk.carrier) => by
    change Gk.mul (Gk.mul y (Gk.inv (Gk.inv a))) (Gk.inv a) = y
    rw [inv_inv Gk, mul_inv_cancel_right Gk]

lemma part4 (G Gk : ProfiniteGrp) (p : ProfiniteGrpHom G Gk)
    (hp : Function.Surjective p.toFun) :
    IsClosedNormalSubgroup G (fun g => p.toFun g = Gk.one) ∧
    ∃ (Y_sep : ProFinGSet G) (e_carrier : Y_sep.carrier ≃ Gk.carrier)
      (e_aut : Gk.carrier ≃ ProFinGAut G Y_sep),
      (∀ g y, e_carrier (Y_sep.act g y) = Gk.mul (p.toFun g) (e_carrier y)) ∧
      IsGaloisCovering G Y_sep ∧
      Stab G Y_sep (e_carrier.symm Gk.one) = (fun g => p.toFun g = Gk.one) ∧
      (∀ a b, e_aut (Gk.mul a b) = autComp (e_aut a) (e_aut b)) := by
  constructor
  · constructor
    · constructor
      · constructor
        · exact hom_map_one p
        · constructor
          · intro a b ha hb
            rw [p.map_mul, ha, hb, Gk.one_mul]
          · intro a ha
            rw [hom_map_inv, ha, inv_one]
      · intro g hg
        apply Gk.separated
        intro M hM
        obtain ⟨h, hh, hNgh⟩ := hg (fun x => M (p.toFun x)) (p.continuous M hM)
        change M (p.toFun (G.mul (G.inv g) h)) at hNgh
        rw [p.map_mul, hom_map_inv, hh, Gk.mul_one] at hNgh
        have hi := Gk.openNormal_inv hM hNgh
        rwa [inv_inv] at hi
    · intro g a ha
      rw [p.map_mul, p.map_mul, ha, Gk.mul_one, hom_map_inv, mul_inv_cancel]
  · have hbij : Function.Bijective (sepAut G Gk p) := by
      constructor
      · intro a b hab
        have h1 : (sepAut G Gk p a).toFun.toFun Gk.one =
            (sepAut G Gk p b).toFun.toFun Gk.one := by rw [hab]
        change Gk.mul Gk.one (Gk.inv a) = Gk.mul Gk.one (Gk.inv b) at h1
        rw [Gk.one_mul, Gk.one_mul] at h1
        have h2 := congrArg Gk.inv h1
        rwa [inv_inv, inv_inv] at h2
      · intro φ
        have heq : sepAut G Gk p (Gk.inv (φ.toFun.toFun Gk.one)) = φ := by
          apply proFinGIso_ext
          apply proFinGMap_ext
          funext (y : Gk.carrier)
          obtain ⟨g, hg⟩ := hp y
          change Gk.mul y (Gk.inv (Gk.inv (φ.toFun.toFun Gk.one))) = φ.toFun.toFun y
          rw [inv_inv Gk (φ.toFun.toFun Gk.one), ← hg]
          have hmap := φ.toFun.map_act g Gk.one
          change φ.toFun.toFun (Gk.mul (p.toFun g) Gk.one) =
            Gk.mul (p.toFun g) (φ.toFun.toFun Gk.one) at hmap
          rw [Gk.mul_one] at hmap
          exact hmap.symm
        exact ⟨Gk.inv (φ.toFun.toFun Gk.one), heq⟩
    have hconn_sep : IsConnected (sepGSet G Gk p) := by
      constructor
      · exact ⟨Gk.one⟩
      · intro R hR (y₁ : Gk.carrier) (y₂ : Gk.carrier)
        obtain ⟨g, hg⟩ := hp (Gk.mul y₂ (Gk.inv y₁))
        have hR' : R (Gk.mul (p.toFun g) y₁) y₂ := by
          rw [hg, inv_mul_cancel_right Gk]
          exact (sepGSet G Gk p).openRel_refl hR _
        exact ⟨g, hR'⟩
    have hgal_sep : IsGaloisCovering G (sepGSet G Gk p) := by
      constructor
      · exact hconn_sep
      · intro (y₁ : Gk.carrier) (y₂ : Gk.carrier)
        have heq : (sepAut G Gk p (Gk.mul (Gk.inv y₂) y₁)).toFun.toFun y₁ = y₂ := by
          change Gk.mul y₁ (Gk.inv (Gk.mul (Gk.inv y₂) y₁)) = y₂
          rw [inv_mul Gk, inv_inv Gk, mul_inv_cancel_left' Gk]
        exact ⟨sepAut G Gk p (Gk.mul (Gk.inv y₂) y₁), heq⟩
    have hstab_sep : Stab G (sepGSet G Gk p) ((Equiv.refl Gk.carrier).symm Gk.one) =
        (fun g => p.toFun g = Gk.one) := by
      funext g
      apply propext
      change Gk.mul (p.toFun g) Gk.one = Gk.one ↔ p.toFun g = Gk.one
      rw [Gk.mul_one]
    have heaut_mul : ∀ a b,
        (Equiv.ofBijective (sepAut G Gk p) hbij) (Gk.mul a b) =
          autComp ((Equiv.ofBijective (sepAut G Gk p) hbij) a)
            ((Equiv.ofBijective (sepAut G Gk p) hbij) b) := by
      intro a b
      apply proFinGIso_ext
      apply proFinGMap_ext
      funext (y : Gk.carrier)
      change Gk.mul y (Gk.inv (Gk.mul a b)) = Gk.mul (Gk.mul y (Gk.inv b)) (Gk.inv a)
      rw [inv_mul Gk, Gk.mul_assoc]
    exact ⟨sepGSet G Gk p, Equiv.refl Gk.carrier, Equiv.ofBijective (sepAut G Gk p) hbij,
      fun _ _ => rfl, hgal_sep, hstab_sep, heaut_mul⟩

end OMA.P_mo_358124

theorem OMA.solution : type_of% @OMA.S_mo_358124.main :=
  ⟨OMA.P_mo_358124.part1a, OMA.P_mo_358124.part1b,
    fun G => ⟨OMA.P_mo_358124.part2a G, OMA.P_mo_358124.part2b G,
      fun Y y₀ _ => OMA.P_mo_358124.part2c G Y y₀, OMA.P_mo_358124.part2d G,
      OMA.P_mo_358124.part2e G, OMA.P_mo_358124.part2f G⟩,
    fun G => ⟨OMA.P_mo_358124.part3a G, OMA.P_mo_358124.part3b G,
      OMA.P_mo_358124.part3c G, OMA.P_mo_358124.part3d G⟩,
    OMA.P_mo_358124.part4⟩
