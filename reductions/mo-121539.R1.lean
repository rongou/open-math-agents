import OMAStatements.S_mo_121539

/-!
# The even-label case of generalized von Dyck residual finiteness

For a generalized von Dyck group with vertex labels 2k, adjoin an involution
that inverts the generators. The resulting group contains the Coxeter group
on two signed copies of the vertex set with index two. The two copies of a
vertex are joined by an edge labelled k. An original edge gives two edges
between opposite signs, both with its original edge label. When k = 1
the two copies of that vertex are identified. The generalized von Dyck group
embeds in a semidirect product of this Coxeter group by a group of order two.

The reduction uses residual finiteness of finite-rank Coxeter groups, which
follows from Tits' faithful representation and Mal'cev's theorem. It leaves
the Artin and Shephard questions and the odd-label part of the generalized
von Dyck question.

Original question: https://mathoverflow.net/questions/121539
Coxeter representation: https://people.math.osu.edu/davis.12/second_edition.pdf
Credit: @UlteriorAI.
-/

namespace OMA.R_mo_121539_R1

open OMA.S_mo_121539

open SemidirectProduct

private abbrev Two := Multiplicative (ZMod 2)
private abbrev flip : Two := Multiplicative.ofAdd 1

private theorem flip_sq : flip * flip = 1 := by decide
private theorem two_cases (b : Two) : b = 1 ∨ b = flip := by decide +revert

private def action {G : Type*} [Group G] (f : MulAut G)
    (hf : Function.Involutive f) : Two →* MulAut G where
  toFun b := if b = 1 then 1 else f
  map_one' := if_pos rfl
  map_mul' a b := by
    rcases two_cases a with rfl | rfl
    · simp
    rcases two_cases b with rfl | rfl
    · simp
    rw [flip_sq]
    have hn : flip ≠ 1 := by decide
    simp only [hn, if_false]
    ext x
    exact (hf x).symm

private theorem inverseSquare {G : Type*} [Group G] {a b : G} {k : ℕ}
    (h : (b * a) ^ k = 1) : (a⁻¹ * b⁻¹) ^ k = 1 := by
  rw [← mul_inv_rev, inv_pow, h, inv_one]

variable {V : Type} (Γ : SimpleGraph V) (m : Sym2 V → ℕ) (n : V → ℕ)

private abbrev gen (x : V) : VonDyckGroup Γ m n := PresentedGroup.of x

@[simp] private theorem genPow (x : V) : gen Γ m n x ^ n x = 1 := by
  simpa only [gen, PresentedGroup.of, map_mul, map_pow] using
    (PresentedGroup.one_of_mem
      (rels := dyckEdgeRels Γ m ∪ vertexRels n)
      (x := FreeGroup.of x ^ n x) (Or.inr ⟨x, rfl⟩))

private theorem genEdge {x y : V} (h : Γ.Adj x y) :
    (gen Γ m n x * gen Γ m n y) ^ m s(x, y) = 1 := by
  simpa only [gen, PresentedGroup.of, map_mul, map_pow] using
    (PresentedGroup.one_of_mem
      (rels := dyckEdgeRels Γ m ∪ vertexRels n)
      (x := (FreeGroup.of x * FreeGroup.of y) ^ m s(x, y)) (Or.inl ⟨x, y, h, rfl⟩))

private def invertGens : VonDyckGroup Γ m n →* VonDyckGroup Γ m n :=
  PresentedGroup.toGroup (f := fun x => (gen Γ m n x)⁻¹) (by
    intro word hr
    rcases hr with ⟨x, y, h, rfl⟩ | ⟨x, rfl⟩
    · simp only [map_pow, map_mul, FreeGroup.lift_apply_of]
      apply inverseSquare
      simpa [Sym2.eq_swap] using genEdge Γ m n h.symm
    · simp [inv_pow])

@[simp] private theorem invertGens_apply (x : V) :
    invertGens Γ m n (gen Γ m n x) = (gen Γ m n x)⁻¹ := PresentedGroup.toGroup.of _

private theorem invertGens_involutive : Function.Involutive (invertGens Γ m n) := by
  have h : (invertGens Γ m n).comp (invertGens Γ m n) = MonoidHom.id _ := by
    apply PresentedGroup.ext
    intro x
    change invertGens Γ m n (invertGens Γ m n (gen Γ m n x)) = gen Γ m n x
    simp
  exact DFunLike.congr_fun h

private def dyckAut : MulAut (VonDyckGroup Γ m n) :=
  { invertGens Γ m n with
    invFun := invertGens Γ m n
    left_inv := invertGens_involutive Γ m n
    right_inv := invertGens_involutive Γ m n }

private def dyckAction : Two →* MulAut (VonDyckGroup Γ m n) :=
  action (dyckAut Γ m n) (invertGens_involutive Γ m n)

@[simp] private theorem dyckAction_flip (x : V) :
    dyckAction Γ m n flip (gen Γ m n x) = (gen Γ m n x)⁻¹ := by
  simp only [dyckAction, action, MonoidHom.coe_mk, OneHom.coe_mk,
    show flip ≠ 1 by decide, if_false]
  exact invertGens_apply Γ m n x

private abbrev letter (b : Bool) (x : V) : FreeGroup (Bool × V) := FreeGroup.of (b, x)

private def doubleRels (k : V → ℕ) : Set (FreeGroup (Bool × V)) :=
  {r | (∃ b x, r = letter b x ^ 2) ∨
    (∃ b x, r = (letter b x * letter (!b) x) ^ k x) ∨
    (∃ b x y, Γ.Adj x y ∧ r = (letter b x * letter (!b) y) ^ m s(x, y))}

private abbrev doubleGroup (k : V → ℕ) := PresentedGroup (doubleRels Γ m k)

private abbrev dbl (k : V → ℕ) (b : Bool) (x : V) : doubleGroup Γ m k :=
  PresentedGroup.of (b, x)

@[simp] private theorem dblSq (k : V → ℕ) (b : Bool) (x : V) :
    dbl Γ m k b x ^ 2 = 1 := by
  simpa only [dbl, letter, PresentedGroup.of, map_mul, map_pow] using (PresentedGroup.one_of_mem (rels := doubleRels Γ m k)
    (x := letter b x ^ 2) (Or.inl ⟨b, x, rfl⟩))

private theorem dblVert (k : V → ℕ) (b : Bool) (x : V) :
    (dbl Γ m k b x * dbl Γ m k (!b) x) ^ k x = 1 := by
  simpa only [dbl, letter, PresentedGroup.of, map_mul, map_pow] using (PresentedGroup.one_of_mem (rels := doubleRels Γ m k)
    (x := (letter b x * letter (!b) x) ^ k x) (Or.inr (Or.inl ⟨b, x, rfl⟩)))

private theorem dblEdge (k : V → ℕ) (b : Bool) {x y : V} (h : Γ.Adj x y) :
    (dbl Γ m k b x * dbl Γ m k (!b) y) ^ m s(x, y) = 1 := by
  simpa only [dbl, letter, PresentedGroup.of, map_mul, map_pow] using (PresentedGroup.one_of_mem (rels := doubleRels Γ m k)
    (x := (letter b x * letter (!b) y) ^ m s(x, y)) (Or.inr (Or.inr ⟨b, x, y, h, rfl⟩)))

private def swapGens (k : V → ℕ) : doubleGroup Γ m k →* doubleGroup Γ m k :=
  PresentedGroup.toGroup (f := fun p => dbl Γ m k (!p.1) p.2) (by
    intro word hr
    rcases hr with ⟨b, x, rfl⟩ | ⟨b, x, rfl⟩ | ⟨b, x, y, hadj, rfl⟩
    · simpa only [letter, map_pow, FreeGroup.lift_apply_of] using dblSq Γ m k (!b) x
    · simpa only [letter, map_pow, map_mul, FreeGroup.lift_apply_of] using dblVert Γ m k (!b) x
    · simpa only [letter, map_pow, map_mul, FreeGroup.lift_apply_of] using dblEdge Γ m k (!b) hadj)

@[simp] private theorem swapGens_apply (k : V → ℕ) (b : Bool) (x : V) :
    swapGens Γ m k (dbl Γ m k b x) = dbl Γ m k (!b) x := PresentedGroup.toGroup.of _

private theorem swapGens_involutive (k : V → ℕ) : Function.Involutive (swapGens Γ m k) := by
  have h : (swapGens Γ m k).comp (swapGens Γ m k) = MonoidHom.id _ := by
    apply PresentedGroup.ext
    rintro ⟨b, x⟩
    change swapGens Γ m k (swapGens Γ m k (dbl Γ m k b x)) = dbl Γ m k b x
    simp
  exact DFunLike.congr_fun h

private def doubleAut (k : V → ℕ) : MulAut (doubleGroup Γ m k) :=
  { swapGens Γ m k with
    invFun := swapGens Γ m k
    left_inv := swapGens_involutive Γ m k
    right_inv := swapGens_involutive Γ m k }

private def doubleAction (k : V → ℕ) : Two →* MulAut (doubleGroup Γ m k) :=
  action (doubleAut Γ m k) (swapGens_involutive Γ m k)

@[simp] private theorem doubleAction_flip (k : V → ℕ) (b : Bool) (x : V) :
    doubleAction Γ m k flip (dbl Γ m k b x) = dbl Γ m k (!b) x := by
  simp only [doubleAction, action, MonoidHom.coe_mk, OneHom.coe_mk,
    show flip ≠ 1 by decide, if_false]
  exact swapGens_apply Γ m k b x

private theorem timesFlip {G : Type*} [Group G] {φ : Two →* MulAut G} (a b : G) :
    (⟨a, flip⟩ : G ⋊[φ] Two) * (⟨b, flip⟩ : G ⋊[φ] Two) = inl (a * φ flip b) :=
  SemidirectProduct.ext rfl flip_sq

private def intoDouble (k : V → ℕ) (hn : ∀ x, n x = 2 * k x) :
    VonDyckGroup Γ m n →* doubleGroup Γ m k ⋊[doubleAction Γ m k] Two :=
  PresentedGroup.toGroup (f := fun x => ⟨dbl Γ m k false x, flip⟩) (by
    intro word hr
    rcases hr with ⟨x, y, ha, rfl⟩ | ⟨x, rfl⟩
    · simp only [map_pow, map_mul, FreeGroup.lift_apply_of]
      rw [timesFlip, doubleAction_flip, ← map_pow]
      simpa only [map_one] using congrArg (inl : doubleGroup Γ m k →* _) (dblEdge Γ m k false ha)
    · simp only [map_pow, FreeGroup.lift_apply_of]
      rw [hn x, pow_mul, pow_two, timesFlip, doubleAction_flip, ← map_pow]
      simpa only [map_one] using congrArg (inl : doubleGroup Γ m k →* _) (dblVert Γ m k false x))

private abbrev signedGen (b : Bool) (x : V) : VonDyckGroup Γ m n :=
  if b then (gen Γ m n x)⁻¹ else gen Γ m n x

private theorem dyckAction_signed (b : Bool) (x : V) :
    dyckAction Γ m n flip (signedGen Γ m n b x) = signedGen Γ m n (!b) x := by
  cases b <;> simp [signedGen]

private def backFromDouble (k : V → ℕ) (hn : ∀ x, n x = 2 * k x) :
    doubleGroup Γ m k →* VonDyckGroup Γ m n ⋊[dyckAction Γ m n] Two :=
  PresentedGroup.toGroup (f := fun p => ⟨signedGen Γ m n p.1 p.2, flip⟩) (by
    intro word hr
    rcases hr with ⟨b, x, rfl⟩ | ⟨b, x, rfl⟩ | ⟨b, x, y, ha, rfl⟩
    · simp only [letter, map_pow, FreeGroup.lift_apply_of]
      rw [pow_two, timesFlip, dyckAction_signed]
      cases b <;> simp [signedGen]
    · simp only [letter, map_pow, map_mul, FreeGroup.lift_apply_of]
      rw [timesFlip, dyckAction_signed, Bool.not_not, ← map_pow,
        ← pow_two, ← pow_mul, ← hn]
      cases b <;> simp [signedGen, inv_pow]
    · simp only [letter, map_pow, map_mul, FreeGroup.lift_apply_of]
      rw [timesFlip, dyckAction_signed, Bool.not_not, ← map_pow]
      cases b
      · simpa [signedGen] using congrArg (inl : VonDyckGroup Γ m n →* _) (genEdge Γ m n ha)
      · have h := inverseSquare (k := m s(x, y)) (a := gen Γ m n x) (b := gen Γ m n y)
            (by simpa [Sym2.eq_swap] using genEdge Γ m n ha.symm)
        simpa [signedGen] using congrArg (inl : VonDyckGroup Γ m n →* _) h)

@[simp] private theorem backFromDouble_apply (k : V → ℕ) (hn : ∀ x, n x = 2 * k x)
    (b : Bool) (x : V) : backFromDouble Γ m n k hn (dbl Γ m k b x) =
      ⟨signedGen Γ m n b x, flip⟩ := PresentedGroup.toGroup.of _

private def backFromExtension (k : V → ℕ) (hn : ∀ x, n x = 2 * k x) :
    doubleGroup Γ m k ⋊[doubleAction Γ m k] Two →*
      VonDyckGroup Γ m n ⋊[dyckAction Γ m n] Two :=
  SemidirectProduct.lift (backFromDouble Γ m n k hn) inr (by
    intro g
    rcases two_cases g with rfl | rfl
    · ext1 z
      simp
    apply PresentedGroup.ext
    rintro ⟨b, x⟩
    change backFromDouble Γ m n k hn (doubleAction Γ m k flip (dbl Γ m k b x)) =
      inr flip * backFromDouble Γ m n k hn (dbl Γ m k b x) * (inr flip)⁻¹
    rw [doubleAction_flip, backFromDouble_apply, backFromDouble_apply, ← map_inv]
    cases b <;> ext <;> simp [signedGen, mul_assoc])

private theorem intoDouble_injective (k : V → ℕ) (hn : ∀ x, n x = 2 * k x) :
    Function.Injective (intoDouble Γ m n k hn) := by
  have h : (backFromExtension Γ m n k hn).comp (intoDouble Γ m n k hn) = inl := by
    apply PresentedGroup.ext
    intro x
    change backFromExtension Γ m n k hn (intoDouble Γ m n k hn (gen Γ m n x)) = inl (gen Γ m n x)
    have hInto : intoDouble Γ m n k hn (gen Γ m n x) =
        (⟨dbl Γ m k false x, flip⟩ : doubleGroup Γ m k ⋊[doubleAction Γ m k] Two) :=
      PresentedGroup.toGroup.of _
    rw [hInto, mk_eq_inl_mul_inr, map_mul]
    simp only [backFromExtension, lift_inl, lift_inr, backFromDouble_apply]
    ext <;> simp [signedGen, flip_sq]
  intro x y hxy
  apply (inl_injective (φ := dyckAction Γ m n))
  exact (DFunLike.congr_fun h x).symm.trans
    ((congrArg (backFromExtension Γ m n k hn) hxy).trans (DFunLike.congr_fun h y))

private theorem residuallyFinite_extension {G F : Type*} [Group G] [Group F] [Finite F]
    [Group.ResiduallyFinite G] (φ : F →* MulAut G) :
    Group.ResiduallyFinite (G ⋊[φ] F) := by
  rw [Group.residuallyFinite_iff_exists_finiteIndex]
  intro g hg
  let f : G →* G ⋊[φ] F := inl
  have hker : f.range = (rightHom : G ⋊[φ] F →* F).ker := range_inl_eq_ker_rightHom
  have hfinite : f.range.FiniteIndex := by rw [hker]; infer_instance
  by_cases h : g ∈ f.range
  · obtain ⟨x, rfl⟩ := h
    have hx : x ≠ 1 := fun h => hg (by simp [h])
    obtain ⟨H, hH, hn⟩ := Group.residuallyFinite_iff_exists_finiteIndex.mp ‹_› x hx
    refine ⟨H.map f, ⟨?_⟩, ?_⟩
    · rw [H.index_map_of_injective (inl_injective (φ := φ))]
      exact Nat.mul_ne_zero hH.index_ne_zero hfinite.index_ne_zero
    · rintro ⟨y, hy, he⟩
      exact hn ((inl_injective (φ := φ) he) ▸ hy)
  · exact ⟨f.range, hfinite, h⟩

/-- The even-label generalized von Dyck group is residually finite if its doubled
involution presentation is residually finite. -/
private theorem vonDyck_residuallyFinite_of_doubleGroup (k : V → ℕ) (hn : ∀ x, n x = 2 * k x)
    [Group.ResiduallyFinite (doubleGroup Γ m k)] :
    Group.ResiduallyFinite (VonDyckGroup Γ m n) := by
  haveI := residuallyFinite_extension (doubleAction Γ m k)
  rw [Group.residuallyFinite_iff_forall_finiteIndexNormalSubgroup]
  intro x hx
  let f := intoDouble Γ m n k hn
  apply intoDouble_injective Γ m n k hn
  rw [map_one]
  apply Group.eq_one_iff_forall_finiteIndexNormalSubroup
  intro H
  exact hx (H.comap f)


noncomputable section

private abbrev Node (k : V → ℕ) := {p : Bool × V // k p.2 = 1 → p.1 = false}

private def node (k : V → ℕ) (b : Bool) (x : V) : Node k :=
  ⟨(if k x = 1 then false else b, x), fun h => by simp [h]⟩

@[simp] private theorem node_second (k : V → ℕ) (b : Bool) (x : V) :
    (node k b x).1.2 = x := rfl

private def label (k : V → ℕ) (p q : Node k) : ℕ := by
  classical
  exact if p = q then 1 else
    if p.1.2 = q.1.2 then k p.1.2 else
      if Γ.Adj p.1.2 q.1.2 ∧ (p.1.1 ≠ q.1.1 ∨ k p.1.2 = 1 ∨ k q.1.2 = 1)
      then m s(p.1.2, q.1.2) else 0

private def doubledMatrix (k : V → ℕ)
    (hm : ∀ e ∈ Γ.edgeSet, 2 ≤ m e) : CoxeterMatrix (Node k) where
  M := label Γ m k
  isSymm := by
    classical
    ext q p
    change label Γ m k p q = label Γ m k q p
    by_cases heq : p = q
    · subst q
      rfl
    by_cases hx : p.1.2 = q.1.2
    · unfold label
      rw [if_neg heq, if_neg (Ne.symm heq), if_pos hx, if_pos hx.symm, hx]
    · simp only [label, heq, Ne.symm heq, hx, Ne.symm hx, if_false]
      have hCond : (Γ.Adj p.1.2 q.1.2 ∧
          (p.1.1 ≠ q.1.1 ∨ k p.1.2 = 1 ∨ k q.1.2 = 1)) ↔
          (Γ.Adj q.1.2 p.1.2 ∧ (q.1.1 ≠ p.1.1 ∨ k q.1.2 = 1 ∨ k p.1.2 = 1)) := by
        rw [Γ.adj_comm, ne_comm (a := p.1.1), or_comm (a := k p.1.2 = 1)]
      by_cases h : Γ.Adj p.1.2 q.1.2 ∧ (p.1.1 ≠ q.1.1 ∨ k p.1.2 = 1 ∨ k q.1.2 = 1)
      · rw [if_pos h, if_pos (hCond.mp h), Sym2.eq_swap]
      · rw [if_neg h, if_neg (hCond.not.mp h)]
  diagonal p := by simp [label]
  off_diagonal p q h := by
    classical
    simp only [label, h, if_false]
    split
    · intro hk
      apply h
      apply Subtype.ext
      have hq : k q.1.2 = 1 := by simpa only [← ‹p.1.2 = q.1.2›] using hk
      exact Prod.ext ((p.2 hk).trans (q.2 hq).symm) ‹p.1.2 = q.1.2›
    · split
      · exact ne_of_gt (hm _ (by simpa using ‹Γ.Adj p.1.2 q.1.2 ∧ _›.1))
      · decide

private theorem dbl_sign_eq {k : V → ℕ} (b : Bool) (x : V) (hx : k x = 1) :
    dbl Γ m k b x = dbl Γ m k (!b) x := by
  have h := dblVert Γ m k b x
  rw [hx, pow_one] at h
  have hs := dblSq Γ m k (!b) x
  rw [pow_two] at hs
  calc
    dbl Γ m k b x = (dbl Γ m k b x * dbl Γ m k (!b) x) * dbl Γ m k (!b) x := by
      rw [mul_assoc, hs, mul_one]
    _ = dbl Γ m k (!b) x := by rw [h, one_mul]

private theorem dbl_node (k : V → ℕ) (b : Bool) (x : V) :
    dbl Γ m k (node k b x).1.1 x = dbl Γ m k b x := by
  by_cases h : k x = 1
  · cases b
    · simp [node, h]
    · simpa [node, h] using dbl_sign_eq Γ m (k := k) false x h
  · simp [node, h]

private def toCoxeter (k : V → ℕ) (hm : ∀ e ∈ Γ.edgeSet, 2 ≤ m e) :
    doubleGroup Γ m k →* (doubledMatrix Γ m k hm).Group :=
  let M := doubledMatrix Γ m k hm
  PresentedGroup.toGroup (f := fun p => M.simple (node k p.1 p.2)) (by
    classical
    have hPower := M.toCoxeterSystem.simple_mul_simple_pow
    intro word hr
    rcases hr with ⟨b, x, rfl⟩ | ⟨b, x, rfl⟩ | ⟨b, x, y, ha, rfl⟩
    · simp only [letter, map_pow, FreeGroup.lift_apply_of]
      exact M.toCoxeterSystem.simple_sq _
    · simp only [letter, map_pow, map_mul, FreeGroup.lift_apply_of]
      by_cases hx : k x = 1
      · simpa only [CoxeterMatrix.toCoxeterSystem_simple, hx, pow_one, show node k (!b) x = node k b x by simp [node, hx]]
          using M.toCoxeterSystem.simple_mul_simple_self (node k b x)
      · have hNe : node k b x ≠ node k (!b) x := by
          cases b <;> simp [node, hx, Subtype.ext_iff]
        have hLabel : M.M (node k b x) (node k (!b) x) = k x := by
          change label Γ m k (node k b x) (node k (!b) x) = k x
          simp only [label, hNe, if_false, node_second, if_true]
        simpa only [hLabel, CoxeterMatrix.toCoxeterSystem_simple] using hPower (node k b x) (node k (!b) x)
    · simp only [letter, map_pow, map_mul, FreeGroup.lift_apply_of]
      have hNe : node k b x ≠ node k (!b) y :=
        fun h => ha.ne (congrArg (fun (p : Node k) => p.1.2) h)
      have hs : (node k b x).1.1 ≠ (node k (!b) y).1.1 ∨ k x = 1 ∨ k y = 1 := by
        by_cases hx : k x = 1
        · exact Or.inr (Or.inl hx)
        by_cases hy : k y = 1
        · exact Or.inr (Or.inr hy)
        · cases b <;> simp [node, hx, hy]
      have hLabel : M.M (node k b x) (node k (!b) y) = m s(x, y) := by
        change label Γ m k (node k b x) (node k (!b) y) = m s(x, y)
        simp only [label, hNe, if_false, node_second, ha.ne, ha, true_and, hs, if_true]
      simpa only [hLabel, CoxeterMatrix.toCoxeterSystem_simple] using hPower (node k b x) (node k (!b) y))

private theorem fromCoxeter_liftable (k : V → ℕ) (hm : ∀ e ∈ Γ.edgeSet, 2 ≤ m e) :
    (doubledMatrix Γ m k hm).IsLiftable (fun p => dbl Γ m k p.1.1 p.1.2) := by
  classical
  intro p q
  change (dbl Γ m k p.1.1 p.1.2 * dbl Γ m k q.1.1 q.1.2) ^ label Γ m k p q = 1
  unfold label
  split
  · subst q
    simp only [pow_one, ← pow_two, dblSq]
  rename_i hne
  split
  · rename_i hv
    have hSign : q.1.1 = !p.1.1 := by
      have hSigNe : q.1.1 ≠ p.1.1 :=
        fun hb => hne (Subtype.ext (Prod.ext hb.symm hv))
      cases hp : p.1.1 <;> cases hq : q.1.1 <;> simp_all
    rw [hSign, ← hv]
    exact dblVert Γ m k p.1.1 p.1.2
  · split
    · rename_i ha
      rcases ha with ⟨ha, hsign | hp | hq⟩
      · have hSign : q.1.1 = !p.1.1 := by
          cases hp : p.1.1 <;> cases hq : q.1.1 <;> simp_all
        rw [hSign]
        exact dblEdge Γ m k p.1.1 ha
      · by_cases hs : q.1.1 = !p.1.1
        · rw [hs]
          exact dblEdge Γ m k p.1.1 ha
        · have he : q.1.1 = p.1.1 := by
            cases h1 : p.1.1 <;> cases h2 : q.1.1 <;> simp_all
          rw [he, dbl_sign_eq Γ m p.1.1 p.1.2 hp]
          simpa only [Bool.not_not] using dblEdge Γ m k (!p.1.1) ha
      · by_cases hs : q.1.1 = !p.1.1
        · rw [hs]
          exact dblEdge Γ m k p.1.1 ha
        · have he : q.1.1 = p.1.1 := by
            cases h1 : p.1.1 <;> cases h2 : q.1.1 <;> simp_all
          rw [dbl_sign_eq Γ m q.1.1 q.1.2 hq, he]
          exact dblEdge Γ m k p.1.1 ha
    · exact pow_zero _

private def fromCoxeter (k : V → ℕ) (hm : ∀ e ∈ Γ.edgeSet, 2 ≤ m e) :
    (doubledMatrix Γ m k hm).Group →* doubleGroup Γ m k :=
  (doubledMatrix Γ m k hm).toCoxeterSystem.lift
    ⟨fun p => dbl Γ m k p.1.1 p.1.2, fromCoxeter_liftable Γ m k hm⟩

private theorem toCoxeter_injective (k : V → ℕ) (hm : ∀ e ∈ Γ.edgeSet, 2 ≤ m e) :
    Function.Injective (toCoxeter Γ m k hm) := by
  have h : (fromCoxeter Γ m k hm).comp (toCoxeter Γ m k hm) = MonoidHom.id _ := by
    apply PresentedGroup.ext
    rintro ⟨b, x⟩
    change fromCoxeter Γ m k hm (toCoxeter Γ m k hm (dbl Γ m k b x)) = dbl Γ m k b x
    have hto : toCoxeter Γ m k hm (dbl Γ m k b x) =
          (doubledMatrix Γ m k hm).simple (node k b x) := by
      rw [toCoxeter, PresentedGroup.toGroup.of]
    rw [hto]
    unfold fromCoxeter
    rw [← CoxeterMatrix.toCoxeterSystem_simple, CoxeterSystem.lift_apply_simple]
    exact dbl_node Γ m k b x
  intro x y he
  exact (DFunLike.congr_fun h x).symm.trans
    ((congrArg (fromCoxeter Γ m k hm) he).trans (DFunLike.congr_fun h y))

/-- Residual finiteness of finite-rank Coxeter groups implies the case of
generalized von Dyck groups with even vertex labels. -/
private theorem vonDyck_even_residuallyFinite [Finite V]
    (coxeterRF : ∀ (B : Type) [Finite B] (M : CoxeterMatrix B), Group.ResiduallyFinite M.Group)
    (hm : ∀ e ∈ Γ.edgeSet, 2 ≤ m e) (heven : ∀ x, Even (n x)) :
    Group.ResiduallyFinite (VonDyckGroup Γ m n) := by
  classical
  choose k hk using heven
  have hn : ∀ x, n x = 2 * k x := fun x => by rw [two_mul, ← hk x]
  haveI : Group.ResiduallyFinite (doubledMatrix Γ m k hm).Group := coxeterRF _ _
  haveI : Group.ResiduallyFinite (doubleGroup Γ m k) := by
    rw [Group.residuallyFinite_iff_forall_finiteIndexNormalSubgroup]
    intro x hx
    let f := toCoxeter Γ m k hm
    apply toCoxeter_injective Γ m k hm
    rw [map_one]
    exact Group.eq_one_iff_forall_finiteIndexNormalSubroup (f x) fun H => hx (H.comap f)
  exact vonDyck_residuallyFinite_of_doubleGroup Γ m n k hn


end

/-- Residual finiteness for all Artin groups. -/
def H1 : Prop := ArtinRF

/-- Residual finiteness for all Shephard groups. -/
def H2 : Prop := ShephardRF

/-- Residual finiteness for finite-rank Coxeter groups. -/
def H3 : Prop :=
  ∀ (B : Type) [Finite B] (M : CoxeterMatrix B), Group.ResiduallyFinite M.Group

/-- Residual finiteness for generalized von Dyck groups with at least one odd vertex label. -/
def H4 : Prop :=
  ∀ (V : Type) [Finite V] (Γ : SimpleGraph V) (m : Sym2 V → ℕ) (n : V → ℕ),
    (∀ e ∈ Γ.edgeSet, 2 ≤ m e) → (∀ x, 2 ≤ n x) → (∃ x, Odd (n x)) →
      Group.ResiduallyFinite (VonDyckGroup Γ m n)

theorem main : H1 → H2 → H3 → H4 → type_of% @OMA.S_mo_121539.main := by
  intro ha hs hc ho
  refine ⟨ha, hs, ?_⟩
  intro V _ Γ m n hm hn
  by_cases he : ∀ x, Even (n x)
  · exact vonDyck_even_residuallyFinite Γ m n hc hm he
  · have ho' : ∃ x, Odd (n x) := by simpa only [not_forall, Nat.not_even_iff_odd] using he
    exact ho V Γ m n hm hn ho'

end OMA.R_mo_121539_R1
