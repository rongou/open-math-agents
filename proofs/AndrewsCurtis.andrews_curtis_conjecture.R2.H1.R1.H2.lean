import OMAReductions.R_AndrewsCurtis_andrews_curtis_conjecture_R2_H1_R1
import Mathlib.Data.ZMod.Basic

/-!
# The rank-two Andrews–Curtis case with a short relator

A reduced word of length at most two either belongs to a signed Nielsen basis
or has trivial image under every map to the group of order two. In the latter
case the other relator cannot make the pair normally generate. A basis change
in the former case lets us use @MBimrose's reducible-case theorem in the parent reduction.
-/

open AndrewsCurtis Function Relation

private abbrev F := FreeGroup (Fin 2)
private abbrev C₂ := Multiplicative (ZMod 2)

private def signLetter {G : Type*} [Group G] (g : G) (positive : Bool) : G :=
  cond positive g g⁻¹

private theorem acMap (f : F →* F) {r s : RelatorTuple 2} (h : Equivalent r s) :
    Equivalent (f ∘ r) (f ∘ s) := by
  induction h with
  | rel x y h =>
    apply EqvGen.rel
    cases h with
    | invert i =>
      simpa only [comp_update, map_inv, comp_apply] using Move.invert (f ∘ x) i
    | multiply i j hij =>
      simpa only [comp_update, map_mul, comp_apply] using Move.multiply (f ∘ x) i j hij
    | swap i j => exact Move.swap (f ∘ x) i j
    | conjugate i w =>
      simpa only [comp_update, map_mul, map_inv, comp_apply] using
        Move.conjugate (f ∘ x) i (f w)
  | refl x => exact EqvGen.refl _
  | symm x y h ih => exact EqvGen.symm _ _ ih
  | trans x y z h₁ h₂ ih₁ ih₂ => exact EqvGen.trans _ _ _ ih₁ ih₂

private theorem signedUpdate (r : RelatorTuple 2) (i : Fin 2) (ε : Bool) :
    Equivalent r (update r i (signLetter (r i) ε)) := by
  cases ε
  · exact EqvGen.rel _ _ (Move.invert r i)
  · simp only [signLetter, Bool.cond_true, update_eq_self]
    exact EqvGen.refl _

private theorem complementary {a b : Fin 2} (hab : a ≠ b) (k : Fin 2) :
    k = a ∨ k = b := by
  fin_cases a <;> fin_cases b <;> fin_cases k <;> simp_all

/-- A signed pair, optionally with the first generator multiplied by the second,
can replace the standard basis by elementary moves. -/
private theorem solveSignedBasis (r : RelatorTuple 2) (hr : NormallyGenerates r)
    (i a b : Fin 2) (hab : a ≠ b) (ε δ pair : Bool)
    (hi : r i = signLetter (FreeGroup.of a) ε *
      cond pair (signLetter (FreeGroup.of b) δ) 1) :
    Equivalent r (standardRelators 2) := by
  let base : RelatorTuple 2 := fun k => if k = 0 then FreeGroup.of a else FreeGroup.of b
  have hbase : Equivalent (standardRelators 2) base := by
    by_cases ha : a = 0
    · have hb : b = 1 := by omega
      have heq : base = standardRelators 2 := by
        funext k
        fin_cases k <;> simp [base, standardRelators, ha, hb]
      rw [heq]
      exact EqvGen.refl _
    · have ha1 : a = 1 := by omega
      have hb : b = 0 := by omega
      have heq : base = fun k => standardRelators 2 (Equiv.swap 0 1 k) := by
        funext k
        fin_cases k <;> simp [base, standardRelators, ha1, hb]
      rw [heq]
      exact EqvGen.rel _ _ (Move.swap (standardRelators 2) 0 1)
  let s := update base 0 (signLetter (base 0) ε)
  let t := update s 1 (signLetter (s 1) δ)
  let u : RelatorTuple 2 := fun k =>
    if k = 0 then signLetter (FreeGroup.of a) ε *
      cond pair (signLetter (FreeGroup.of b) δ) 1 else signLetter (FreeGroup.of b) δ
  have htu : Equivalent t u := by
    cases pair
    · have heq : t = u := by
        funext k
        fin_cases k <;> simp [t, s, u, base]
      rw [← heq]
      exact EqvGen.refl _
    · have heq : update t 0 (t 0 * t 1) = u := by
        funext k
        fin_cases k <;> simp [t, s, u, base]
      rw [← heq]
      exact EqvGen.rel _ _ (Move.multiply t 0 1 (by decide))
  have hstd : Equivalent u (standardRelators 2) :=
    EqvGen.symm _ _ <| EqvGen.trans _ _ _ hbase <|
      EqvGen.trans _ _ _ (signedUpdate base 0 ε) <|
        EqvGen.trans _ _ _ (signedUpdate s 1 δ) htu
  let g : F →* F := FreeGroup.lift u
  let f : F →* F := FreeGroup.lift fun k =>
    if k = a then signLetter (FreeGroup.of 0 *
      cond pair (FreeGroup.of 1)⁻¹ 1) ε
    else signLetter (FreeGroup.of 1) δ
  have hfg : f.comp g = MonoidHom.id F := by
    apply FreeGroup.lift.symm.injective
    funext k
    change f (g (FreeGroup.of k)) = FreeGroup.of k
    fin_cases k <;> cases pair <;> cases ε <;> cases δ <;>
      simp [g, f, u, signLetter, hab.symm]
  have hgf : g.comp f = MonoidHom.id F := by
    apply FreeGroup.lift.symm.injective
    funext k
    change g (f (FreeGroup.of k)) = FreeGroup.of k
    rcases complementary hab k with rfl | rfl <;> cases pair <;> cases ε <;> cases δ <;>
      simp [g, f, u, signLetter, hab.symm]
  have hsurj : Surjective f := fun x => ⟨g x, DFunLike.congr_fun hfg x⟩
  have hnormal : NormallyGenerates (f ∘ r) := by
    have hset : Set.range (f ∘ r) = f '' Set.range r := Set.range_comp f r
    rw [NormallyGenerates, hset, ← Subgroup.map_normalClosure _ f hsurj, hr,
      Subgroup.map_top_of_surjective f hsurj]
  have hfirst : (f ∘ r) i = FreeGroup.of 0 := by
    have h0 : r i = g (FreeGroup.of 0) := by simpa [g, u] using hi
    exact (congrArg f h0).trans (DFunLike.congr_fun hfg (FreeGroup.of 0))
  have hreduced := OMA.R_AndrewsCurtis_andrews_curtis_conjecture_R2_H1_R1.reducible_case
    (f ∘ r) hnormal ⟨i, 1, Or.inl (by simpa using hfirst)⟩
  have hback : g ∘ (f ∘ r) = r := funext fun j => DFunLike.congr_fun hgf (r j)
  have htarget : g ∘ standardRelators 2 = u := by
    funext k
    simp [g, standardRelators]
  have transported := acMap g hreduced
  rw [hback, htarget] at transported
  exact EqvGen.trans _ _ _ transported hstd

/-- A relator killed by every map to the group of order two cannot occur
in a normally generating pair. -/
private theorem someSignDetects (r : RelatorTuple 2) (hr : NormallyGenerates r) (i : Fin 2)
    (hi : ∀ f : F →* C₂, f (r i) = 1) : False := by
  let j : Fin 2 := if i = 0 then 1 else 0
  have hij : i ≠ j := by fin_cases i <;> decide
  have contradiction (f : F →* C₂) (k : Fin 2) (hj : f (r j) = 1)
      (hk : f (FreeGroup.of k) ≠ 1) : False := by
    have hle : Subgroup.normalClosure (Set.range r) ≤ f.ker := by
      apply Subgroup.normalClosure_le_normal
      rintro _ ⟨x, rfl⟩
      change f (r x) = 1
      rcases complementary hij x with rfl | rfl
      · exact hi f
      · exact hj
    rw [hr] at hle
    exact hk (MonoidHom.mem_ker.mp (hle (Subgroup.mem_top _)))
  let τ : C₂ := Multiplicative.ofAdd 1
  have ht : τ ≠ 1 := by decide
  have hcases (x : C₂) : x = 1 ∨ x = τ := by
    change x.toAdd = 0 ∨ x.toAdd = 1
    exact (by decide : ∀ y : ZMod 2, y = 0 ∨ y = 1) x.toAdd
  let f₀ : F →* C₂ := FreeGroup.lift fun k => if k = 0 then τ else 1
  let f₁ : F →* C₂ := FreeGroup.lift fun k => if k = 1 then τ else 1
  rcases hcases (f₀ (r j)) with h₀ | h₀
  · exact contradiction f₀ 0 h₀ (by simpa [f₀] using ht)
  rcases hcases (f₁ (r j)) with h₁ | h₁
  · exact contradiction f₁ 1 h₁ (by simpa [f₁] using ht)
  exact contradiction (f₀ * f₁) 0 (by
    rw [MonoidHom.mul_apply, h₀, h₁]
    decide) (by simpa [MonoidHom.mul_apply, f₀, f₁] using ht)

theorem OMA.solution : OMA.R_AndrewsCurtis_andrews_curtis_conjecture_R2_H1_R1.H2 := by
  intro r hr _ hshort
  obtain ⟨i, hnorm⟩ : ∃ i : Fin 2, (r i).norm ≤ 2 := by
    rcases hshort with h | h
    · exact ⟨0, h⟩
    · exact ⟨1, h⟩
  have hlen : (r i).toWord.length ≤ 2 := hnorm
  generalize hw : (r i).toWord = w at hlen
  have hrep : FreeGroup.mk w = r i := hw ▸ FreeGroup.mk_toWord
  rcases w with _ | ⟨⟨a, ε⟩, w⟩
  · exact (someSignDetects r hr i (fun f => by rw [← hrep]; exact map_one f)).elim
  rcases w with _ | ⟨⟨b, δ⟩, w⟩
  · let b : Fin 2 := if a = 0 then 1 else 0
    have hab : a ≠ b := by fin_cases a <;> decide
    apply solveSignedBasis r hr i a b hab ε true false
    rw [← hrep]
    cases ε <;> rfl
  have hw' : w = [] := by
    cases w with
    | nil => rfl
    | cons x s => simp at hlen
  subst w
  by_cases hab : a = b
  · subst b
    apply (someSignDetects r hr i ?_).elim
    intro f
    have heval : f (FreeGroup.mk [(a, ε), (a, δ)]) =
        signLetter (f (FreeGroup.of a)) ε * signLetter (f (FreeGroup.of a)) δ := by
      calc
        _ = FreeGroup.lift (fun k => f (FreeGroup.of k))
            (FreeGroup.mk [(a, ε), (a, δ)]) := FreeGroup.lift_unique f (fun _ => rfl)
        _ = _ := by simp [signLetter, FreeGroup.lift_mk]
    have hinv : ∀ z : C₂, z⁻¹ = z := by decide
    have hsq : ∀ z : C₂, z * z = 1 := by decide
    rw [← hrep, heval]
    cases ε <;> cases δ <;> simp [signLetter, hinv, hsq]
  · apply solveSignedBasis r hr i a b hab ε δ true
    rw [← hrep]
    cases ε <;> cases δ <;> rfl
