import Mathlib.GroupTheory.QuotientGroup.Basic

/-!
# Bockstein cohomology (`mo-224640`)

Formalization of the Bockstein homomorphism `β : H^n(C; ℤ/pℤ) → H^{n+1}(C; ℤ/pℤ)` associated to
the short exact sequence `0 → ℤ/pℤ → ℤ/p²ℤ → ℤ/pℤ → 0` for a cochain complex of torsion-free
abelian groups, together with its Bockstein cohomology (the `E₂`-page of the Bockstein spectral
sequence):
1. Exactness of the Bockstein long exact sequence (`ker β = im red` and `im β = ker mulP`).
2. `β ∘ β = 0`, making `(H^•(C; ℤ/pℤ), β)` a cochain complex with well-defined Bockstein
   cohomology.
3. For a torsion-free differential graded algebra, the induced cup product on `H^•(C; ℤ/pℤ)`
   satisfies the graded Leibniz rule with respect to `β`.
4. For every `p ≥ 2`, Bockstein cohomology can vanish identically while `H^•(C; ℤ/pℤ)` is
   nontrivial (pure `p`-torsion), can be nontrivial with `β = 0` (`p²`-torsion), and can be
   nontrivial even when `β ≠ 0`.
-/

namespace OMA.S_mo_224640

/-- An `ℕ`-graded cochain complex of torsion-free abelian groups. -/
structure IntCochainComplex where
  obj : ℕ → Type
  [addCommGroup : ∀ n, AddCommGroup (obj n)]
  d : ∀ n, obj n →+ obj (n + 1)
  d_comp : ∀ n (x : obj n), d (n + 1) (d n x) = 0
  torsionFree : ∀ n (m : ℕ), m ≠ 0 → ∀ (x : obj n), m • x = 0 → x = 0

instance (C : IntCochainComplex) (n : ℕ) : AddCommGroup (C.obj n) := C.addCommGroup n

/-- Predicate that `y ∈ C^n` is an integral coboundary (`y = 0` in degree 0, `y = d w` in degree
`n + 1`). -/
def IsCoboundary (C : IntCochainComplex) : ∀ n : ℕ, C.obj n → Prop
  | 0, y => y = 0
  | n + 1, y => ∃ w : C.obj n, C.d n w = y

/-- Elements `x ∈ C^n` whose coboundary `d x` is divisible by `m` (mod-`m` cocycles). -/
def ModCocycle (C : IntCochainComplex) (m n : ℕ) : AddSubgroup (C.obj n) where
  carrier := { x | ∃ y : C.obj (n + 1), C.d n x = m • y }
  zero_mem' := ⟨0, by simp⟩
  add_mem' := by
    rintro a b ⟨ya, ha⟩ ⟨yb, hb⟩
    exact ⟨ya + yb, by rw [map_add, ha, hb, nsmul_add]⟩
  neg_mem' := by
    rintro a ⟨ya, ha⟩
    have hn : ∀ (k : ℕ) (z : C.obj (n + 1)), k • (-z) = -(k • z) := by
      intro k z
      induction k with
      | zero => simp
      | succ k ih => rw [succ_nsmul, succ_nsmul, ih, neg_add]
    exact ⟨-ya, by rw [map_neg, ha, hn]⟩

/-- Mod-`m` coboundaries inside `ModCocycle C m n` (`d(C^{n-1}) + m C^n`). -/
def ModCoboundary (C : IntCochainComplex) (m n : ℕ) : AddSubgroup (ModCocycle C m n) where
  carrier := { x | ∃ (y u : C.obj n), IsCoboundary C n y ∧ x.1 = y + m • u }
  zero_mem' :=
    ⟨0, 0, by cases n with | zero => rfl | succ k => exact ⟨0, map_zero _⟩, by simp⟩
  add_mem' := by
    rintro a b ⟨ya, ua, hya, ha⟩ ⟨yb, ub, hyb, hb⟩
    refine ⟨ya + yb, ua + ub, ?_, ?_⟩
    · cases n with
      | zero => rw [hya, hyb, add_zero]; rfl
      | succ k =>
        rcases hya with ⟨wa, hwa⟩
        rcases hyb with ⟨wb, hwb⟩
        exact ⟨wa + wb, by rw [map_add, hwa, hwb]⟩
    · change a.1 + b.1 = (ya + yb) + m • (ua + ub)
      rw [ha, hb, nsmul_add, add_add_add_comm]
  neg_mem' := by
    rintro a ⟨ya, ua, hya, ha⟩
    have hn : ∀ (k : ℕ) (z : C.obj n), k • (-z) = -(k • z) := by
      intro k z
      induction k with
      | zero => simp
      | succ k ih => rw [succ_nsmul, succ_nsmul, ih, neg_add]
    refine ⟨-ya, -ua, ?_, ?_⟩
    · cases n with
      | zero => rw [hya, neg_zero]; rfl
      | succ k =>
        rcases hya with ⟨wa, hwa⟩
        exact ⟨-wa, by rw [map_neg, hwa]⟩
    · change -a.1 = -ya + m • (-ua)
      rw [ha, hn, neg_add]

/-- Cohomology `H^n(C; ℤ/mℤ)` of a torsion-free cochain complex with coefficients in `ℤ/mℤ`. -/
abbrev ModCohom (C : IntCochainComplex) (m n : ℕ) : Type :=
  ModCocycle C m n ⧸ ModCoboundary C m n

/-- The reduction homomorphism `H^n(C; ℤ/p²ℤ) → H^n(C; ℤ/pℤ)`. -/
def redMap (C : IntCochainComplex) (p n : ℕ) :
    ModCohom C (p * p) n →+ ModCohom C p n :=
  QuotientAddGroup.lift (ModCoboundary C (p * p) n)
    ((QuotientAddGroup.mk' (ModCoboundary C p n)).comp
      { toFun := fun x => ⟨x.1, by
          rcases x.2 with ⟨y, hy⟩
          exact ⟨p • y, by rw [hy, mul_nsmul]⟩⟩
        map_zero' := rfl
        map_add' := fun _ _ => rfl })
    (by
      intro x hx
      rw [AddMonoidHom.mem_ker]
      change QuotientAddGroup.mk _ = (0 : ModCohom C p n)
      rw [QuotientAddGroup.eq_zero_iff]
      rcases hx with ⟨y, u, hy, hx⟩
      exact ⟨y, p • u, hy, by change x.1 = y + p • (p • u); rw [hx, mul_nsmul]⟩)

/-- The multiplication-by-`p` homomorphism `H^n(C; ℤ/pℤ) → H^n(C; ℤ/p²ℤ)`. -/
def mulPMap (C : IntCochainComplex) (p n : ℕ) :
    ModCohom C p n →+ ModCohom C (p * p) n :=
  QuotientAddGroup.lift (ModCoboundary C p n)
    ((QuotientAddGroup.mk' (ModCoboundary C (p * p) n)).comp
      { toFun := fun x => ⟨p • x.1, by
          rcases x.2 with ⟨y, hy⟩
          exact ⟨y, by rw [map_nsmul, hy, mul_nsmul]⟩⟩
        map_zero' := by ext; simp
        map_add' := fun _ _ => by ext; exact nsmul_add _ _ p })
    (by
      intro x hx
      rw [AddMonoidHom.mem_ker]
      change QuotientAddGroup.mk _ = (0 : ModCohom C (p * p) n)
      rw [QuotientAddGroup.eq_zero_iff]
      rcases hx with ⟨y, u, hy, hx⟩
      refine ⟨p • y, u, ?_, ?_⟩
      · cases n with
        | zero => rw [hy, nsmul_zero]; rfl
        | succ k =>
          rcases hy with ⟨w, hw⟩
          exact ⟨p • w, by rw [map_nsmul, hw]⟩
      · change p • x.1 = p • y + (p * p) • u
        rw [hx, nsmul_add, mul_nsmul])

/-- Auxiliary choice of the unique `y ∈ C^{n+1}` with `d x = p • y` for a mod-`p` cocycle `x`. -/
noncomputable def bocksteinLift (C : IntCochainComplex) (p : ℕ) (hp : p ≠ 0) (n : ℕ)
    (x : ModCocycle C p n) : ModCocycle C p (n + 1) :=
  ⟨Classical.choose x.2, ⟨0, by
    have hy : C.d n x.1 = p • Classical.choose x.2 := Classical.choose_spec x.2
    have h0 : p • C.d (n + 1) (Classical.choose x.2) = 0 := by
      rw [← map_nsmul, ← hy, C.d_comp]
    rw [C.torsionFree (n + 1 + 1) p hp _ h0, nsmul_zero]⟩⟩

/-- The Bockstein homomorphism `β : H^n(C; ℤ/pℤ) → H^{n+1}(C; ℤ/pℤ)`. -/
noncomputable def bockstein (C : IntCochainComplex) (p : ℕ) (hp : p ≠ 0) (n : ℕ) :
    ModCohom C p n →+ ModCohom C p (n + 1) :=
  have nsmul_sub_eq : ∀ {G : Type} [AddCommGroup G] (k : ℕ) (u v : G),
      k • (u - v) = k • u - k • v := by
    intro G _ k u v
    have hn : ∀ (z : G), k • (-z) = -(k • z) := by
      intro z
      induction k with
      | zero => simp
      | succ k ih => rw [succ_nsmul, succ_nsmul, ih, neg_add]
    rw [sub_eq_add_neg, nsmul_add, hn, ← sub_eq_add_neg]
  QuotientAddGroup.lift (ModCoboundary C p n)
    ((QuotientAddGroup.mk' (ModCoboundary C p (n + 1))).comp
      { toFun := bocksteinLift C p hp n
        map_zero' := by
          ext
          have hspec : C.d n (0 : C.obj n) = p • (bocksteinLift C p hp n 0).1 :=
            Classical.choose_spec (0 : ModCocycle C p n).2
          rw [map_zero] at hspec
          exact C.torsionFree (n + 1) p hp _ hspec.symm
        map_add' := fun a b => by
          ext
          have ha : C.d n a.1 = p • (bocksteinLift C p hp n a).1 := Classical.choose_spec a.2
          have hb : C.d n b.1 = p • (bocksteinLift C p hp n b).1 := Classical.choose_spec b.2
          have hab : C.d n (a.1 + b.1) = p • (bocksteinLift C p hp n (a + b)).1 :=
            Classical.choose_spec (a + b).2
          have hdiff : p • ((bocksteinLift C p hp n (a + b)).1 -
              ((bocksteinLift C p hp n a).1 + (bocksteinLift C p hp n b).1)) = 0 := by
            rw [nsmul_sub_eq, nsmul_add, ← hab, ← ha, ← hb, map_add, sub_self]
          exact sub_eq_zero.mp (C.torsionFree (n + 1) p hp _ hdiff) })
    (by
      intro x hx
      rw [AddMonoidHom.mem_ker]
      change QuotientAddGroup.mk (bocksteinLift C p hp n x) = (0 : ModCohom C p (n + 1))
      rw [QuotientAddGroup.eq_zero_iff]
      have hspec : C.d n x.1 = p • (bocksteinLift C p hp n x).1 := Classical.choose_spec x.2
      rcases hx with ⟨y, u, hy, hxu⟩
      have hdy : C.d n y = 0 := by
        cases n with
        | zero => rw [hy, map_zero]
        | succ k => rcases hy with ⟨w, hw⟩; rw [← hw, C.d_comp]
      refine ⟨C.d n u, 0, ⟨u, rfl⟩, ?_⟩
      have hdiff : p • ((bocksteinLift C p hp n x).1 - C.d n u) = 0 := by
        rw [nsmul_sub_eq, ← hspec, hxu, map_add, hdy, zero_add, map_nsmul, sub_self]
      have heq := sub_eq_zero.mp (C.torsionFree (n + 1) p hp _ hdiff)
      rw [heq, nsmul_zero, add_zero])

/-- Image of `β : H^n(C; ℤ/pℤ) → H^{n+1}(C; ℤ/pℤ)` viewed as a subgroup of `ker(β^{n+1})`. -/
noncomputable def bocksteinImage (C : IntCochainComplex) (p : ℕ) (hp : p ≠ 0) (n : ℕ) :
    AddSubgroup (bockstein C p hp (n + 1)).ker where
  carrier := { z | ∃ y : ModCohom C p n, bockstein C p hp n y = z.1 }
  zero_mem' := ⟨0, map_zero _⟩
  add_mem' := by
    rintro a b ⟨ya, ha⟩ ⟨yb, hb⟩
    exact ⟨ya + yb, by change bockstein C p hp n (ya + yb) = a.1 + b.1; rw [map_add, ha, hb]⟩
  neg_mem' := by
    rintro a ⟨ya, ha⟩
    exact ⟨-ya, by change bockstein C p hp n (-ya) = -a.1; rw [map_neg, ha]⟩

/-- The Bockstein cohomology `H^n_β(C; ℤ/pℤ)` (the `E₂`-page of the Bockstein spectral
sequence). -/
noncomputable def BocksteinCohom (C : IntCochainComplex) (p : ℕ) (hp : p ≠ 0) : ℕ → Type
  | 0 => (bockstein C p hp 0).ker
  | n + 1 => (bockstein C p hp (n + 1)).ker ⧸ bocksteinImage C p hp n

/-- A torsion-free differential graded algebra (DGA) over `ℤ`, modeling cochains with cup
product. -/
structure IntDGAlgebra extends IntCochainComplex where
  mul : ∀ {i j : ℕ}, obj i → obj j → obj (i + j)
  mul_add_left : ∀ {i j} (x₁ x₂ : obj i) (y : obj j), mul (x₁ + x₂) y = mul x₁ y + mul x₂ y
  mul_add_right : ∀ {i j} (x : obj i) (y₁ y₂ : obj j), mul x (y₁ + y₂) = mul x y₁ + mul x y₂
  leibniz : ∀ {i j} (x : obj i) (y : obj j),
    d (i + j) (mul x y) =
      (Nat.add_right_comm i 1 j ▸ mul (d i x) y) +
      (if i % 2 = 0 then mul x (d j y) else -(mul x (d j y)))

/-- The induced cup product `H^i(A; ℤ/pℤ) × H^j(A; ℤ/pℤ) → H^{i+j}(A; ℤ/pℤ)` on mod-`p`
cohomology of a torsion-free DGA `A`. -/
def modCup (A : IntDGAlgebra) (p : ℕ) {i j : ℕ} :
    ModCohom A.toIntCochainComplex p i →
    ModCohom A.toIntCochainComplex p j →
    ModCohom A.toIntCochainComplex p (i + j) :=
  have nsmul_neg_eq : ∀ {G : Type} [AddCommGroup G] (k : ℕ) (z : G), k • (-z) = -(k • z) := by
    intro G _ k z
    induction k with
    | zero => simp
    | succ k ih => rw [succ_nsmul, succ_nsmul, ih, neg_add]
  have nsmul_sub_eq : ∀ {G : Type} [AddCommGroup G] (k : ℕ) (u v : G),
      k • (u - v) = k • u - k • v := by
    intro G _ k u v
    rw [sub_eq_add_neg, nsmul_add, nsmul_neg_eq, ← sub_eq_add_neg]
  have mul_zero_l : ∀ {r s : ℕ} (v : A.obj s), A.mul (0 : A.obj r) v = 0 := by
    intro r s v
    have h := A.mul_add_left (0 : A.obj r) 0 v
    rw [add_zero] at h
    exact add_left_cancel (a := A.mul 0 v) (by rw [add_zero]; exact h.symm)
  have mul_zero_r : ∀ {r s : ℕ} (u : A.obj r), A.mul u (0 : A.obj s) = 0 := by
    intro r s u
    have h := A.mul_add_right u (0 : A.obj s) 0
    rw [add_zero] at h
    exact add_left_cancel (a := A.mul u 0) (by rw [add_zero]; exact h.symm)
  have mul_neg_l : ∀ {r s : ℕ} (u : A.obj r) (v : A.obj s), A.mul (-u) v = -(A.mul u v) := by
    intro r s u v
    apply eq_neg_of_add_eq_zero_left
    rw [← A.mul_add_left, neg_add_cancel, mul_zero_l]
  have mul_neg_r : ∀ {r s : ℕ} (u : A.obj r) (v : A.obj s), A.mul u (-v) = -(A.mul u v) := by
    intro r s u v
    apply eq_neg_of_add_eq_zero_left
    rw [← A.mul_add_right, neg_add_cancel, mul_zero_r]
  have mul_nsmul_l : ∀ {r s : ℕ} (k : ℕ) (u : A.obj r) (v : A.obj s),
      A.mul (k • u) v = k • A.mul u v := by
    intro r s k u v
    induction k with
    | zero => simp [mul_zero_l]
    | succ k ih => rw [succ_nsmul, succ_nsmul, A.mul_add_left, ih]
  have mul_nsmul_r : ∀ {r s : ℕ} (k : ℕ) (u : A.obj r) (v : A.obj s),
      A.mul u (k • v) = k • A.mul u v := by
    intro r s k u v
    induction k with
    | zero => simp [mul_zero_r]
    | succ k ih => rw [succ_nsmul, succ_nsmul, A.mul_add_right, ih]
  have cast_nsmul : ∀ {r s : ℕ} (h : r = s) (k : ℕ) (z : A.obj r),
      (h ▸ (k • z)) = k • (h ▸ z) := by
    intro r s h k z; cases h; rfl
  have cast_add : ∀ {r s : ℕ} (h : r = s) (x₁ x₂ : A.obj r),
      (h ▸ (x₁ + x₂)) = (h ▸ x₁) + (h ▸ x₂) := by
    intro r s h x₁ x₂; cases h; rfl
  let cupRaw : ModCocycle A.toIntCochainComplex p i →
      ModCocycle A.toIntCochainComplex p j →
      ModCocycle A.toIntCochainComplex p (i + j) := fun a b =>
    ⟨A.mul a.1 b.1, by
      rcases a.2 with ⟨ua, hua⟩
      rcases b.2 with ⟨ub, hub⟩
      refine ⟨(Nat.add_right_comm i 1 j ▸ A.mul ua b.1) +
          (if i % 2 = 0 then A.mul a.1 ub else -(A.mul a.1 ub)), ?_⟩
      rw [A.leibniz, hua, hub, mul_nsmul_l, mul_nsmul_r, cast_nsmul, nsmul_add]
      split_ifs
      · rfl
      · rw [nsmul_neg_eq]⟩
  Quotient.lift₂
    (fun a b => QuotientAddGroup.mk (s := ModCoboundary A.toIntCochainComplex p (i + j)) (cupRaw a b))
    (by
      intro a₁ b₁ a₂ b₂ ha hb
      have ha' : -a₁ + a₂ ∈ ModCoboundary A.toIntCochainComplex p i :=
        QuotientAddGroup.leftRel_apply.mp ha
      have hb' : -b₁ + b₂ ∈ ModCoboundary A.toIntCochainComplex p j :=
        QuotientAddGroup.leftRel_apply.mp hb
      rw [QuotientAddGroup.eq]
      have hdiff_eq : (-cupRaw a₁ b₁ + cupRaw a₂ b₂).1 =
          A.mul (-a₁ + a₂).1 b₁.1 + A.mul a₂.1 (-b₁ + b₂).1 := by
        simp only [AddSubgroup.coe_add, AddSubgroup.coe_neg, cupRaw]
        rw [A.mul_add_left, mul_neg_l, A.mul_add_right, mul_neg_r,
          add_assoc, ← add_assoc (A.mul a₂.1 b₁.1), add_neg_cancel, zero_add]
      have hL : ∃ (yL uL : A.obj (i + j)),
          IsCoboundary A.toIntCochainComplex (i + j) yL ∧
          A.mul (-a₁ + a₂).1 b₁.1 = yL + p • uL := by
        rcases ha' with ⟨ya, ua, hya, hda⟩
        rcases b₁.2 with ⟨ub, hub⟩
        cases i with
        | zero =>
          refine ⟨0, A.mul ua b₁.1, ?_, ?_⟩
          · cases j with | zero => rfl | succ j' => exact ⟨0, map_zero _⟩
          · rw [hda, hya, zero_add (p • ua), mul_nsmul_l, zero_add (p • A.mul ua b₁.1)]
        | succ i' =>
          rcases hya with ⟨w, hw⟩
          have hleib := A.leibniz w b₁.1
          rw [hw, hub, mul_nsmul_r] at hleib
          have hadd : i' + 1 + j = (i' + j) + 1 := Nat.add_right_comm i' 1 j
          have h1 : (hadd ▸ A.mul ya b₁.1) =
              A.d (i' + j) (A.mul w b₁.1) -
                (if i' % 2 = 0 then p • A.mul w ub else -(p • A.mul w ub)) := by
            rw [hleib, add_sub_cancel_right]
          have hcb : ∀ (n k : ℕ) (hk : n = k + 1) (z : A.obj n),
              (∃ (w' : A.obj k) (u' : A.obj (k + 1)), (hk ▸ z) = A.d k w' + p • u') →
              ∃ (y u : A.obj n),
                IsCoboundary A.toIntCochainComplex n y ∧ z = y + p • u := by
            intro n k hk z hmem
            cases hk
            rcases hmem with ⟨w', u', hzu⟩
            exact ⟨A.d k w', u', ⟨w', rfl⟩, hzu⟩
          refine hcb (i' + 1 + j) (i' + j) hadd (A.mul (-a₁ + a₂).1 b₁.1) ?_
          by_cases hpar : i' % 2 = 0
          · rw [if_pos hpar] at h1
            refine ⟨A.mul w b₁.1, (hadd ▸ A.mul ua b₁.1) - A.mul w ub, ?_⟩
            rw [hda, A.mul_add_left, mul_nsmul_l, cast_add, h1, cast_nsmul, nsmul_sub_eq,
              sub_eq_add_neg, sub_eq_add_neg]
            exact (add_assoc _ _ _).trans (congrArg _ (add_comm _ _))
          · rw [if_neg hpar] at h1
            refine ⟨A.mul w b₁.1, (hadd ▸ A.mul ua b₁.1) + A.mul w ub, ?_⟩
            rw [hda, A.mul_add_left, mul_nsmul_l, cast_add, h1, cast_nsmul, nsmul_add,
              sub_neg_eq_add]
            exact (add_assoc _ _ _).trans (congrArg _ (add_comm _ _))
      have hR : ∃ (yR uR : A.obj (i + j)),
          IsCoboundary A.toIntCochainComplex (i + j) yR ∧
          A.mul a₂.1 (-b₁ + b₂).1 = yR + p • uR := by
        rcases hb' with ⟨yb, ub, hyb, hdb⟩
        rcases a₂.2 with ⟨ua, hua⟩
        cases j with
        | zero =>
          refine ⟨0, A.mul a₂.1 ub, ?_, ?_⟩
          · cases i with | zero => rfl | succ i' => exact ⟨0, map_zero _⟩
          · rw [hdb, hyb, zero_add, mul_nsmul_r, zero_add]
        | succ j' =>
          rcases hyb with ⟨w, hw⟩
          have hleib := A.leibniz a₂.1 w
          rw [hua, hw, mul_nsmul_l, cast_nsmul] at hleib
          by_cases hpar : i % 2 = 0
          · rw [if_pos hpar] at hleib
            refine ⟨A.d (i + j') (A.mul a₂.1 w),
              A.mul a₂.1 ub - (Nat.add_right_comm i 1 j' ▸ A.mul ua w), ⟨A.mul a₂.1 w, rfl⟩, ?_⟩
            rw [hdb, A.mul_add_right, mul_nsmul_r, hleib, nsmul_sub_eq]
            have hcancel : ∀ (x y z : A.obj (i + (j' + 1))), x + y = (z + x) + (y - z) := by
              intro x y z
              rw [add_comm z x, add_assoc, add_sub_cancel]
            exact hcancel _ _ _
          · rw [if_neg hpar] at hleib
            refine ⟨A.d (i + j') (-(A.mul a₂.1 w)),
              A.mul a₂.1 ub + (Nat.add_right_comm i 1 j' ▸ A.mul ua w), ⟨-(A.mul a₂.1 w), rfl⟩, ?_⟩
            rw [hdb, A.mul_add_right, mul_nsmul_r, map_neg, hleib, neg_add, neg_neg, nsmul_add]
            have hcancel : ∀ (x y z : A.obj (i + (j' + 1))), x + y = (-z + x) + (y + z) := by
              intro x y z
              rw [add_comm (-z) x, add_assoc, add_comm y z, neg_add_cancel_left]
            exact hcancel _ _ _
      rcases hL with ⟨yL, uL, hyL, hEqL⟩
      rcases hR with ⟨yR, uR, hyR, hEqR⟩
      refine ⟨yL + yR, uL + uR, ?_, ?_⟩
      · have hcb_add : ∀ (m : ℕ) (x y : A.obj m),
            IsCoboundary A.toIntCochainComplex m x →
            IsCoboundary A.toIntCochainComplex m y →
            IsCoboundary A.toIntCochainComplex m (x + y) := by
          intro m x y hx hy
          cases m with
          | zero => rw [hx, hy, add_zero]; rfl
          | succ k =>
            rcases hx with ⟨wx, hwx⟩
            rcases hy with ⟨wy, hwy⟩
            exact ⟨wx + wy, by rw [map_add, hwx, hwy]⟩
        exact hcb_add (i + j) yL yR hyL hyR
      · rw [hdiff_eq, hEqL, hEqR, nsmul_add, add_add_add_comm])

/-- Main theorem on Bockstein cohomology (`mo-224640`):
1. Exactness of the Bockstein long exact sequence (`ker β = im red` and `im β = ker mulP`).
2. `β ∘ β = 0` in all degrees.
3. For any torsion-free DGA `A`, `β` satisfies the graded Leibniz rule with respect to `modCup`.
4. For every `p ≥ 2`, there exist torsion-free cochain complexes demonstrating all three regimes:
   (a) pure `p`-torsion where `H^0, H^1` mod `p` are nontrivial, `β^0` is bijective, and Bockstein
       cohomology vanishes in all degrees;
   (b) `p²`-torsion where `β = 0` and Bockstein cohomology is nontrivial in degrees `0` and `1`;
   (c) a mixed complex where `β^0 ≠ 0` yet `H^0_β` is still nontrivial. -/
theorem main :
    (∀ (C : IntCochainComplex) (p : ℕ) (hp : p ≠ 0) (n : ℕ),
      (∀ z : ModCohom C p n,
        bockstein C p hp n z = 0 ↔ ∃ x : ModCohom C (p * p) n, redMap C p n x = z) ∧
      (∀ z : ModCohom C p (n + 1),
        mulPMap C p (n + 1) z = 0 ↔ ∃ y : ModCohom C p n, bockstein C p hp n y = z)) ∧
    (∀ (C : IntCochainComplex) (p : ℕ) (hp : p ≠ 0) (n : ℕ) (x : ModCohom C p n),
      bockstein C p hp (n + 1) (bockstein C p hp n x) = 0) ∧
    (∀ (A : IntDGAlgebra) (p : ℕ) (hp : p ≠ 0) (i j : ℕ)
      (x : ModCohom A.toIntCochainComplex p i) (y : ModCohom A.toIntCochainComplex p j),
      bockstein A.toIntCochainComplex p hp (i + j) (modCup A p x y) =
        (Nat.add_right_comm i 1 j ▸ modCup A p (bockstein A.toIntCochainComplex p hp i x) y) +
        (if i % 2 = 0 then modCup A p x (bockstein A.toIntCochainComplex p hp j y)
         else -(modCup A p x (bockstein A.toIntCochainComplex p hp j y)))) ∧
    (∀ (p : ℕ) (hp2 : 2 ≤ p),
      let hp : p ≠ 0 := by omega
      (∃ C₁ : IntCochainComplex,
        Nontrivial (ModCohom C₁ p 0) ∧
        Nontrivial (ModCohom C₁ p 1) ∧
        Function.Bijective (bockstein C₁ p hp 0) ∧
        ∀ n, Subsingleton (BocksteinCohom C₁ p hp n)) ∧
      (∃ C₂ : IntCochainComplex,
        (∀ n x, bockstein C₂ p hp n x = 0) ∧
        Nontrivial (BocksteinCohom C₂ p hp 0) ∧
        Nontrivial (BocksteinCohom C₂ p hp 1)) ∧
      (∃ C₃ : IntCochainComplex,
        (∃ x, bockstein C₃ p hp 0 x ≠ 0) ∧
        Nontrivial (BocksteinCohom C₃ p hp 0))) := by
  sorry

end OMA.S_mo_224640
