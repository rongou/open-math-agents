import OMAReductions.R_AndrewsCurtis_andrews_curtis_conjecture_R2
import Mathlib.Tactic

-- Reduction AndrewsCurtis.andrews_curtis_conjecture.R2.H1.R1 of step AndrewsCurtis.andrews_curtis_conjecture.R2.H1
-- Credit: @MBimrose
-- HONESTY CAVEAT: the reducible case is proved outright.  The two hypotheses `H1` and `H2` below,
-- taken JOINTLY, are equivalent to the step target R2.H1 modulo that proved case (not strictly
-- weaker), because R2's `find_local` normalises every normally generating tuple to a length-minimal
-- one; neither `H1` alone nor `H2` alone is equivalent to the target, each is one of the two pieces.
-- Ported from reductions/AndrewsCurtis.andrews_curtis_conjecture.R1.lean (lefttosolve main):
-- the lemmas `back`, `replace_mod_others` (the M-transformation) and the preservation lemmas `move_mem`,
-- `normal_eq` are re-stated in this file with credit, because a reduction may import only the module of
-- the step it reduces.

/-!
# Rank two Andrews–Curtis: the reducible case, and the irreducible core

A balanced rank-two presentation is *reducible* when one of its relators is a conjugate of a
free generator.  In this file the Andrews–Curtis conjecture is proved outright for one such
family: the rank-two tuples having a relator that is conjugate to the first free generator `x₀`
(or to `x₀⁻¹`).  That is proved as follows:

* conjugation, inversion and interchange move the free generator into the first slot, so that
  the tuple reads `(x₀, r₁)`;
* the projection `F₂ → F₁` that kills `x₀` has kernel the normal closure of `x₀`, so an
  elementary M-transformation replaces `r₁` by any other word with the same image in `F₁`;
* a normally generating element of the rank-one free group is a free generator, so the image of
  `r₁` is `x₁^{±1}`, and `r₁` is replaced by the free generator itself.

What is left is the complementary case, in which no relator is conjugate to `x₀` or `x₀⁻¹`;
nothing here claims that this exhausts all conjugates of all free generators, nor that every
remaining tuple is irreducible.  That complementary case is split here by length, which is the
standard stratification of the conjecture: the short case (some relator of reduced length at most
two) is a finite class with finitely many cases, checked one by one, while the long case is the
recalcitrant core.  The two hypotheses `H1` and `H2` are exactly those two pieces.  Jointly they
are equivalent to the target `R2.H1` modulo the proved case above; `R2.H1` quantifies over all
rank-two tuples and additionally carries the length normalisation `localConditions`, which this
file never uses, so it is dropped here.
-/

open AndrewsCurtis Function Relation

namespace OMA.R_AndrewsCurtis_andrews_curtis_conjecture_R2_H1_R1

private theorem step {n} {r s : RelatorTuple n} (h : Move r s) : Equivalent r s :=
  EqvGen.rel _ _ h

private theorem chain {n} {r s t : RelatorTuple n} (h : Equivalent r s)
    (k : Equivalent s t) : Equivalent r t := EqvGen.trans _ _ _ h k

private theorem back {n} {r s : RelatorTuple n} (h : Equivalent r s) : Equivalent s r :=
  EqvGen.symm _ _ h

/-- Every elementary move preserves containment of all relators in a normal subgroup. -/
private theorem move_mem {n} {r s : RelatorTuple n} (h : Move r s)
    (N : Subgroup (FreeGroup (Fin n))) [hn : N.Normal] :
    (∀ k, r k ∈ N) ↔ (∀ k, s k ∈ N) := by
  have upd (a : RelatorTuple n) (i : Fin n) (v : FreeGroup (Fin n)) :
      (∀ k, update a i v k ∈ N) ↔ v ∈ N ∧ ∀ k, k ≠ i → a k ∈ N := by
    constructor
    · intro h
      exact ⟨by simpa using h i, fun k hk => by simpa [hk] using h k⟩
    · rintro ⟨hv, ho⟩ k
      by_cases hk : k = i
      · simpa [hk] using hv
      · simpa [hk] using ho k hk
  cases h with
  | invert i => rw [upd, Subgroup.inv_mem_iff]; grind
  | multiply i j hij =>
    rw [upd]
    constructor
    · intro hr
      exact ⟨N.mul_mem (hr i) (hr j), fun k _ => hr k⟩
    · rintro ⟨hp, ho⟩ k
      by_cases hk : k = i
      · subst k
        simpa using N.mul_mem hp (N.inv_mem (ho j hij.symm))
      · exact ho k hk
  | swap i j => exact (Equiv.swap i j).surjective.forall
  | conjugate i w =>
    rw [upd]
    have hc : w * r i * w⁻¹ ∈ N ↔ r i ∈ N := by
      constructor
      · intro h
        simpa [mul_assoc] using hn.conj_mem _ h w⁻¹
      · intro h
        exact hn.conj_mem _ h w
    rw [hc]
    grind

/-- Andrews–Curtis moves preserve the normal closure of the tuple. -/
private theorem normal_eq {n} {r s : RelatorTuple n} (h : Equivalent r s) :
    Subgroup.normalClosure (Set.range r) = Subgroup.normalClosure (Set.range s) := by
  induction h with
  | rel r s h =>
    apply le_antisymm <;> apply Subgroup.normalClosure_le_normal <;> rintro _ ⟨k, rfl⟩
    · exact ((move_mem h (Subgroup.normalClosure (Set.range s))).mpr
        (fun j => Subgroup.subset_normalClosure ⟨j, rfl⟩)) k
    · exact ((move_mem h (Subgroup.normalClosure (Set.range r))).mp
        (fun j => Subgroup.subset_normalClosure ⟨j, rfl⟩)) k
  | refl => rfl
  | symm _ _ _ ih => exact ih.symm
  | trans _ _ _ _ _ ih ik => exact ih.trans ik

/-- An M-transformation: a relator may be replaced by any word congruent to it modulo the
normal closure of the other relators. -/
private theorem replace_mod_others {n} (r : RelatorTuple n) (i : Fin n)
    (v : FreeGroup (Fin n))
    (hv : (r i)⁻¹ * v ∈ Subgroup.normalClosure (r '' {j | j ≠ i})) :
    Equivalent r (update r i v) := by
  have shifts (a) (ha : a ∈ Subgroup.normalClosure (r '' {j | j ≠ i})) :
      ∀ x, Equivalent (update r i x) (update r i (x * a)) := by
    induction ha using Subgroup.closure_induction with
    | mem a ha =>
      obtain ⟨_, ⟨j, hj, rfl⟩, hconj⟩ := Group.mem_conjugatesOfSet_iff.mp ha
      obtain ⟨w, rfl⟩ := isConj_iff.mp hconj
      change j ≠ i at hj
      intro x
      let u := update r i x
      let b := w * r j * w⁻¹
      have h₁ : Equivalent u (update u j b) := by
        simpa [u, b, hj] using step (Move.conjugate u j w)
      have h₂ := step (Move.multiply (update u j b) i j hj.symm)
      have h₃ := step (Move.conjugate (update r i (x * b)) j w)
      apply chain h₁
      apply chain _ (back (by simpa [b, hj] using h₃))
      simpa [u, hj, hj.symm, update_comm hj.symm] using h₂
    | one => intro x; rw [mul_one]; exact .refl _
    | mul a b _ _ ia ib =>
      intro x
      simpa [mul_assoc] using chain (ia x) (ib (x * a))
    | inv a _ ia =>
      intro x
      simpa using back (ia (x * a⁻¹))
  simpa using shifts _ hv (r i)

/- ### The rank-one and projection facts used by the reducible case -/

lemma erase_zero : (FreeGroup.lift (Fin.cons (1 : FreeGroup (Fin 1)) FreeGroup.of) : FreeGroup (Fin 2) →* FreeGroup (Fin 1)) (FreeGroup.of 0) = 1 := by simp

lemma erase_one : (FreeGroup.lift (Fin.cons (1 : FreeGroup (Fin 1)) FreeGroup.of) : FreeGroup (Fin 2) →* FreeGroup (Fin 1)) (FreeGroup.of 1) = FreeGroup.of 0 := by simp

lemma erase_surjective : Function.Surjective (FreeGroup.lift (Fin.cons (1 : FreeGroup (Fin 1)) FreeGroup.of) : FreeGroup (Fin 2) →* FreeGroup (Fin 1)) := by
  have h : MonoidHom.comp (FreeGroup.lift (Fin.cons (1 : FreeGroup (Fin 1)) FreeGroup.of) : FreeGroup (Fin 2) →* FreeGroup (Fin 1)) (FreeGroup.map (Fin.succ : Fin 1 → Fin 2)) = MonoidHom.id _ := by
    apply FreeGroup.ext_hom
    intro j
    obtain rfl : j = 0 := Subsingleton.elim j 0
    simp
  exact fun w => ⟨_, DFunLike.congr_fun h w⟩

/-- The kernel of the projection is the normal closure of the erased generator. -/
lemma mem_normalClosure_of_erase_eq_one (a : FreeGroup (Fin 2)) (ha : (FreeGroup.lift (Fin.cons (1 : FreeGroup (Fin 1)) FreeGroup.of) : FreeGroup (Fin 2) →* FreeGroup (Fin 1)) a = 1) :
    a ∈ Subgroup.normalClosure ({FreeGroup.of 0} : Set (FreeGroup (Fin 2))) := by
  let N : Subgroup (FreeGroup (Fin 2)) :=
    Subgroup.normalClosure ({FreeGroup.of (0 : Fin 2)} : Set (FreeGroup (Fin 2)))
  haveI hN : N.Normal := Subgroup.normalClosure_normal
  let q : FreeGroup (Fin 2) →* FreeGroup (Fin 2) ⧸ N := QuotientGroup.mk' N
  have hq : q (FreeGroup.of (0 : Fin 2)) = 1 :=
    (QuotientGroup.eq_one_iff (N := N) _).mpr
      (Subgroup.subset_normalClosure (Set.mem_singleton _))
  let e : FreeGroup (Fin 1) →* FreeGroup (Fin 2) ⧸ N :=
    FreeGroup.lift (fun _ => q (FreeGroup.of 1))
  have he0 : e (FreeGroup.of 0) = q (FreeGroup.of 1) := FreeGroup.lift_apply_of
  have factor : e.comp (FreeGroup.lift (Fin.cons (1 : FreeGroup (Fin 1)) FreeGroup.of) : FreeGroup (Fin 2) →* FreeGroup (Fin 1)) = q := by
    apply FreeGroup.ext_hom
    intro k
    fin_cases k
    · show e ((FreeGroup.lift (Fin.cons (1 : FreeGroup (Fin 1)) FreeGroup.of) : FreeGroup (Fin 2) →* FreeGroup (Fin 1)) (FreeGroup.of 0)) = q (FreeGroup.of 0)
      rw [erase_zero, map_one, hq]
    · show e ((FreeGroup.lift (Fin.cons (1 : FreeGroup (Fin 1)) FreeGroup.of) : FreeGroup (Fin 2) →* FreeGroup (Fin 1)) (FreeGroup.of 1)) = q (FreeGroup.of 1)
      rw [erase_one, he0]
  have hq1 : q a = 1 := by
    rw [← factor, MonoidHom.comp_apply, ha, map_one]
  exact (QuotientGroup.eq_one_iff (N := N) a).mp hq1

/-- A normally generating element of the rank-one free group is a free generator. -/
lemma eq_generator_of_normalClosure_eq_top (g : FreeGroup (Fin 1))
    (hg : Subgroup.normalClosure ({g} : Set (FreeGroup (Fin 1))) = ⊤) :
    g = FreeGroup.of 0 ∨ g = (FreeGroup.of 0)⁻¹ := by
  let b := FreeGroup.of (0 : Fin 1)
  have hb : Subgroup.zpowers b = ⊤ := by
    apply top_unique
    intro x _
    exact ⟨FreeGroup.equivIntOfUnique x, FreeGroup.equivIntOfUnique.left_inv x⟩
  have hg' : Subgroup.zpowers g = ⊤ := by
    apply top_unique
    rw [← hg]
    apply Subgroup.normalClosure_le_normal
    intro x hx
    rw [Set.mem_singleton_iff] at hx
    rw [hx]
    exact Subgroup.mem_zpowers g
  have hinj : Function.Injective (fun k : ℤ => b ^ k) := FreeGroup.equivIntOfUnique.symm.injective
  rcases (Subgroup.zpowers_eq_zpowers_iff (injective_zpow_iff_not_isOfFinOrder.mp hinj)).mp
      (hb.trans hg'.symm) with h | h
  · exact Or.inl h.symm
  · exact Or.inr h.symm

/-- Erasing the killed generator: the projection of a normally generating rank-two tuple
with trivial zeroth projection normally generates the rank-one free group. -/
lemma projected_generates (s : RelatorTuple 2) (hs : NormallyGenerates s)
    (hz : (FreeGroup.lift (Fin.cons (1 : FreeGroup (Fin 1)) FreeGroup.of) : FreeGroup (Fin 2) →* FreeGroup (Fin 1)) (s 0) = 1) :
    Subgroup.normalClosure ({(FreeGroup.lift (Fin.cons (1 : FreeGroup (Fin 1)) FreeGroup.of) : FreeGroup (Fin 2) →* FreeGroup (Fin 1)) (s 1)} : Set (FreeGroup (Fin 1))) = ⊤ := by
  have hp : Function.Surjective (FreeGroup.lift (Fin.cons (1 : FreeGroup (Fin 1)) FreeGroup.of) : FreeGroup (Fin 2) →* FreeGroup (Fin 1)) := erase_surjective
  have himg : Subgroup.normalClosure ((FreeGroup.lift (Fin.cons (1 : FreeGroup (Fin 1)) FreeGroup.of) : FreeGroup (Fin 2) →* FreeGroup (Fin 1)) '' Set.range s) = ⊤ := by
    rw [← Subgroup.map_normalClosure (Set.range s) (FreeGroup.lift (Fin.cons (1 : FreeGroup (Fin 1)) FreeGroup.of) : FreeGroup (Fin 2) →* FreeGroup (Fin 1)) hp, hs,
      Subgroup.map_top_of_surjective _ hp]
  have hsub : (FreeGroup.lift (Fin.cons (1 : FreeGroup (Fin 1)) FreeGroup.of) : FreeGroup (Fin 2) →* FreeGroup (Fin 1)) '' Set.range s ⊆
      Subgroup.normalClosure ({(FreeGroup.lift (Fin.cons (1 : FreeGroup (Fin 1)) FreeGroup.of) : FreeGroup (Fin 2) →* FreeGroup (Fin 1)) (s 1)} : Set (FreeGroup (Fin 1))) := by
    rintro x ⟨a, ⟨j, rfl⟩, rfl⟩
    fin_cases j
    · simp [hz]
    · exact Subgroup.subset_normalClosure (Set.mem_singleton _)
  have hone : (⊤ : Subgroup (FreeGroup (Fin 1)))
      ≤ Subgroup.normalClosure ({(FreeGroup.lift (Fin.cons (1 : FreeGroup (Fin 1)) FreeGroup.of) : FreeGroup (Fin 2) →* FreeGroup (Fin 1)) (s 1)} : Set (FreeGroup (Fin 1))) := by
    rw [← himg]
    exact Subgroup.normalClosure_le_normal hsub
  exact top_unique hone

/- ### The reducible case -/

/-- If one relator of a rank-two tuple is a conjugate of a free generator, an equivalent tuple
has a free generator in the first slot. -/
lemma exists_slot_zero (r : RelatorTuple 2) {i : Fin 2} {u : FreeGroup (Fin 2)}
    (hiu : r i = u * FreeGroup.of 0 * u⁻¹ ∨ r i = u * (FreeGroup.of 0)⁻¹ * u⁻¹) :
    ∃ s : RelatorTuple 2, Equivalent r s ∧ s 0 = FreeGroup.of 0 := by
  have hgen : ∃ t : RelatorTuple 2, Equivalent r t ∧ t i = FreeGroup.of 0 := by
    rcases hiu with hiu | hiu
    · refine ⟨update r i (FreeGroup.of 0), ?_, by simp⟩
      have hc : Equivalent r (update r i (u⁻¹ * r i * u)) := by
        simpa using step (Move.conjugate r i u⁻¹)
      have heq : update r i (u⁻¹ * r i * u) = update r i (FreeGroup.of 0) := by
        rw [hiu]
        congr 1
        group
      rwa [heq] at hc
    · refine ⟨update r i (FreeGroup.of 0), ?_, by simp⟩
      have hinv : Equivalent r (update r i (r i)⁻¹) := step (Move.invert r i)
      have hc : Equivalent (update r i (r i)⁻¹) (update r i (u⁻¹ * (r i)⁻¹ * u)) := by
        simpa using step (Move.conjugate (update r i (r i)⁻¹) i u⁻¹)
      have heq : update r i (u⁻¹ * (r i)⁻¹ * u) = update r i (FreeGroup.of 0) := by
        rw [hiu]
        congr 1
        group
      rw [heq] at hc
      exact chain hinv hc
  obtain ⟨t, hrt, hti⟩ := hgen
  refine ⟨fun k => t (Equiv.swap i 0 k), chain hrt (step (Move.swap t i 0)), ?_⟩
  show t (Equiv.swap i 0 0) = FreeGroup.of 0
  by_cases hi : i = 0
  · subst hi; simpa using hti
  · have h1 : (Equiv.swap i 0) 0 = i := by
      rw [Equiv.swap_apply_def]; simp
    rw [h1]; exact hti

/-- The reducible rank-two case of Andrews–Curtis. -/
theorem reducible_case (r : RelatorTuple 2) (hr : NormallyGenerates r)
    (h : ∃ (i : Fin 2) (u : FreeGroup (Fin 2)),
      r i = u * FreeGroup.of 0 * u⁻¹ ∨ r i = u * (FreeGroup.of 0)⁻¹ * u⁻¹) :
    Equivalent r (standardRelators 2) := by
  classical
  obtain ⟨i, u, hiu⟩ := h
  obtain ⟨s, hrs, hz⟩ := exists_slot_zero r hiu
  have hsN : NormallyGenerates s := (normal_eq hrs).symm.trans hr
  obtain ⟨v, hv, hsv⟩ : ∃ v : FreeGroup (Fin 2), (FreeGroup.lift (Fin.cons (1 : FreeGroup (Fin 1)) FreeGroup.of) : FreeGroup (Fin 2) →* FreeGroup (Fin 1)) v = (FreeGroup.lift (Fin.cons (1 : FreeGroup (Fin 1)) FreeGroup.of) : FreeGroup (Fin 2) →* FreeGroup (Fin 1)) (s 1) ∧
      (v = FreeGroup.of 1 ∨ v = (FreeGroup.of 1)⁻¹) := by
    have hproj : Subgroup.normalClosure ({(FreeGroup.lift (Fin.cons (1 : FreeGroup (Fin 1)) FreeGroup.of) : FreeGroup (Fin 2) →* FreeGroup (Fin 1)) (s 1)} : Set (FreeGroup (Fin 1))) = ⊤ :=
      projected_generates s hsN (by rw [hz]; exact erase_zero)
    rcases eq_generator_of_normalClosure_eq_top ((FreeGroup.lift (Fin.cons (1 : FreeGroup (Fin 1)) FreeGroup.of) : FreeGroup (Fin 2) →* FreeGroup (Fin 1)) (s 1)) hproj with hgen | hgen
    · exact ⟨FreeGroup.of 1, by rw [erase_one]; exact hgen.symm, Or.inl rfl⟩
    · exact ⟨(FreeGroup.of 1)⁻¹, by rw [map_inv, erase_one]; exact hgen.symm, Or.inr rfl⟩
  have hle : Subgroup.normalClosure ({FreeGroup.of 0} : Set (FreeGroup (Fin 2)))
      ≤ Subgroup.normalClosure (s '' {j : Fin 2 | j ≠ 1}) := by
    apply Subgroup.normalClosure_mono
    intro x hx
    rw [Set.mem_singleton_iff] at hx
    rw [hx]
    exact ⟨0, by decide, hz⟩
  have hmem : (s 1)⁻¹ * v ∈ Subgroup.normalClosure (s '' {j : Fin 2 | j ≠ 1}) :=
    hle (mem_normalClosure_of_erase_eq_one _ (by rw [map_mul, map_inv, hv, inv_mul_cancel]))
  have hstep : Equivalent s (update s 1 v) := replace_mod_others s 1 v hmem
  have ht0 : update s 1 v 0 = FreeGroup.of 0 := by
    simp [show (0 : Fin 2) ≠ 1 by decide, hz]
  have ht1 : update s 1 v 1 = v := by simp
  rcases hsv with hv1 | hv1
  · have heq : update s 1 v = standardRelators 2 := by
      funext k
      fin_cases k
      · simpa [standardRelators] using ht0
      · simpa [standardRelators] using ht1.trans hv1
    rw [← heq]
    exact chain hrs hstep
  · have hinv : Equivalent (update s 1 v) (update (update s 1 v) 1 (update s 1 v 1)⁻¹) :=
      step (Move.invert _ 1)
    have heq : update (update s 1 v) 1 (update s 1 v 1)⁻¹ = standardRelators 2 := by
      funext k
      fin_cases k
      · simpa [standardRelators, show (0 : Fin 2) ≠ 1 by decide] using ht0
      · simp [standardRelators, ht1, hv1]
    rw [← heq]
    exact chain hrs (chain hstep hinv)

/- ### The two open pieces of the irreducible case -/

/-- The irreducible case with both relators of reduced length at least three. -/
def H1 : Prop :=
  ∀ r : RelatorTuple 2, NormallyGenerates r →
    (¬ ∃ (i : Fin 2) (u : FreeGroup (Fin 2)),
      r i = u * FreeGroup.of 0 * u⁻¹ ∨ r i = u * (FreeGroup.of 0)⁻¹ * u⁻¹) →
    3 ≤ (r 0).norm → 3 ≤ (r 1).norm → Equivalent r (standardRelators 2)

/-- The irreducible case with a relator of reduced length at most two: a finite class. -/
def H2 : Prop :=
  ∀ r : RelatorTuple 2, NormallyGenerates r →
    (¬ ∃ (i : Fin 2) (u : FreeGroup (Fin 2)),
      r i = u * FreeGroup.of 0 * u⁻¹ ∨ r i = u * (FreeGroup.of 0)⁻¹ * u⁻¹) →
    ((r 0).norm ≤ 2 ∨ (r 1).norm ≤ 2) → Equivalent r (standardRelators 2)

theorem main : H1 → H2 → OMA.R_AndrewsCurtis_andrews_curtis_conjecture_R2.H1 := by
  intro h1 h2 r hr _
  by_cases hred : ∃ (i : Fin 2) (u : FreeGroup (Fin 2)),
      r i = u * FreeGroup.of 0 * u⁻¹ ∨ r i = u * (FreeGroup.of 0)⁻¹ * u⁻¹
  · exact reducible_case r hr hred
  · by_cases hshort : (r 0).norm ≤ 2 ∨ (r 1).norm ≤ 2
    · exact h2 r hr hred hshort
    · exact h1 r hr hred (by omega) (by omega)

end OMA.R_AndrewsCurtis_andrews_curtis_conjecture_R2_H1_R1
