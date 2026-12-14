import OMAStatements.S_mo_256078

/-!
A single inversion preserves a fiber over the Klein group. It reverses the
square of a Nielsen twist. Lifting both to the abelian subgroup of outer
automorphisms forces the twist-square class to have order at most two.

After quotienting by the elements of order dividing two in that subgroup,
the two Nielsen generators are involutions and their product has order
dividing three. Their six normal forms have different images in the Klein
group. Therefore the quotient identifies every member of each fiber, and
the entire acting subgroup must have exponent dividing two.

Source: https://mathoverflow.net/questions/256078/looking-for-a-finite-group-satisfying-certain-properties
Credit: @Ho2ru
-/

namespace MO256078

open OMA.S_mo_256078

def genX : F₂ := FreeGroup.of (0 : Fin 2)
def genY : F₂ := FreeGroup.of (1 : Fin 2)

variable {G : Type} [Group G]

theorem pairExt {a b : SurjHom G}
    (hx : a.val genX = b.val genX) (hy : a.val genY = b.val genY) : a = b :=
  Subtype.ext (FreeGroup.ext_hom a.val b.val (Fin.forall_fin_two.mpr ⟨hx, hy⟩))

private def wordMap (x y : F₂) : F₂ →* F₂ := FreeGroup.lift ![x, y]

@[simp] private theorem wordMap_x (x y : F₂) : wordMap x y genX = x := by
  simp [wordMap, genX]

@[simp] private theorem wordMap_y (x y : F₂) : wordMap x y genY = y := by
  simp [wordMap, genY]

private theorem wordMap_surjective (x y u v : F₂)
    (hx : wordMap x y u = genX) (hy : wordMap x y v = genY) :
    Function.Surjective (wordMap x y) := by
  have inverse : (wordMap x y).comp (wordMap u v) = MonoidHom.id F₂ := by
    apply FreeGroup.ext_hom
    intro i
    fin_cases i
    · change wordMap x y (wordMap u v genX) = genX
      simpa only [wordMap_x] using hx
    · change wordMap x y (wordMap u v genY) = genY
      simpa only [wordMap_y] using hy
  intro g
  exact ⟨wordMap u v g, DFunLike.congr_fun inverse g⟩

/-- The Nielsen move sending the generating pair `(x, y)` to `(y⁻¹, x)`. -/
def moveS (a : SurjHom G) : SurjHom G :=
  ⟨a.val.comp (wordMap genY⁻¹ genX),
    a.property.comp (wordMap_surjective genY⁻¹ genX genY genX⁻¹ (by simp) (by simp))⟩

/-- The Nielsen move sending `(x, y)` to `(x, x*y)`. -/
def moveT (a : SurjHom G) : SurjHom G :=
  ⟨a.val.comp (wordMap genX (genX * genY)),
    a.property.comp
      (wordMap_surjective genX (genX * genY) genX (genX⁻¹ * genY)
        (by simp) (by simp))⟩

/-- Invert the first generator of a generating pair. -/
def moveI (a : SurjHom G) : SurjHom G :=
  ⟨a.val.comp (wordMap genX⁻¹ genY),
    a.property.comp (wordMap_surjective genX⁻¹ genY genX⁻¹ genY (by simp) (by simp))⟩

@[simp] theorem moveS_x (a : SurjHom G) : (moveS a).val genX = (a.val genY)⁻¹ := by
  simp [moveS]

@[simp] theorem moveS_y (a : SurjHom G) : (moveS a).val genY = a.val genX := by
  simp [moveS]

@[simp] theorem moveT_x (a : SurjHom G) : (moveT a).val genX = a.val genX := by
  simp [moveT]

@[simp] theorem moveT_y (a : SurjHom G) : (moveT a).val genY = a.val genX * a.val genY := by
  simp [moveT]

@[simp] theorem moveI_x (a : SurjHom G) : (moveI a).val genX = (a.val genX)⁻¹ := by
  simp [moveI]

@[simp] theorem moveI_y (a : SurjHom G) : (moveI a).val genY = a.val genY := by
  simp [moveI]

theorem generatorCases {a b : SurjHom G} (h : generatorStep a b) :
    conjugate a b ∨ b = moveS a ∨ b = moveT a := by
  change conjugate a b ∨ (b.val genX = (a.val genY)⁻¹ ∧ b.val genY = a.val genX) ∨
    (b.val genX = a.val genX ∧ b.val genY = a.val genX * a.val genY) at h
  rcases h with hc | ⟨hx, hy⟩ | ⟨hx, hy⟩
  · exact Or.inl hc
  · exact Or.inr (Or.inl (pairExt (by simpa only [moveS_x] using hx)
      (by simpa only [moveS_y] using hy)))
  · exact Or.inr (Or.inr (pairExt (by simpa only [moveT_x] using hx)
      (by simpa only [moveT_y] using hy)))

theorem moveCycle (a : SurjHom G) :
    moveS (moveT (moveS (moveT (moveS (moveT a))))) = a := by
  apply pairExt <;> simp

end MO256078

namespace MO256078

/-- Two involutions whose composition has cube equal to the identity have orbits
contained in the six displayed states. -/
theorem orbitSix {X : Type*} (s t : X → X)
    (hs : Function.Involutive s) (ht : Function.Involutive t)
    (hc : ∀ x, s (t (s (t (s (t x))))) = x) {a b : X}
    (h : Relation.EqvGen (fun u v => v = s u ∨ v = t u) a b) :
    b = a ∨ b = s a ∨ b = t a ∨ b = s (t a) ∨
      b = t (s a) ∨ b = s (t (s a)) := by
  have s_sq (x : X) : s (s x) = x := hs x
  have t_sq (x : X) : t (t x) = x := ht x
  have braid (x : X) : t (s (t x)) = s (t (s x)) := by
    symm
    simpa only [t_sq, s_sq] using hc (t (s (t x)))
  let inOrbit (x : X) : Prop :=
    x = a ∨ x = s a ∨ x = t a ∨ x = s (t a) ∨
      x = t (s a) ∨ x = s (t (s a))
  have stepS {x : X} (hx : inOrbit x) : inOrbit (s x) := by
    dsimp only [inOrbit] at hx ⊢
    rcases hx with rfl | rfl | rfl | rfl | rfl | rfl <;> simp [s_sq]
  have stepT {x : X} (hx : inOrbit x) : inOrbit (t x) := by
    dsimp only [inOrbit] at hx ⊢
    rcases hx with rfl | rfl | rfl | rfl | rfl | rfl <;> simp [s_sq, t_sq, braid]
  have preserve {u v : X}
      (huv : Relation.EqvGen (fun x y => y = s x ∨ y = t x) u v) :
      inOrbit u ↔ inOrbit v := by
    induction huv with
    | rel x y hxy =>
        rcases hxy with rfl | rfl
        · exact ⟨stepS, fun hy => by simpa only [s_sq] using stepS hy⟩
        · exact ⟨stepT, fun hy => by simpa only [t_sq] using stepT hy⟩
    | refl => rfl
    | symm _ _ _ ih => exact ih.symm
    | trans _ _ _ _ _ ih₁ ih₂ => exact ih₁.trans ih₂
  exact (preserve h).mp (Or.inl rfl)

end MO256078

namespace MO256078

open OMA.S_mo_256078

private def kleinX : Klein := Multiplicative.ofAdd ((1 : ZMod 2), 0)
private def kleinY : Klein := Multiplicative.ofAdd ((0 : ZMod 2), 1)

private theorem kleinCases : ∀ g : Klein,
    g = 1 ∨ g = kleinX ∨ g = kleinY ∨ g = kleinX * kleinY := by
  decide

theorem kleinSquare (x : Klein) : x ^ 2 = 1 :=
  (by decide : ∀ g : Klein, g ^ 2 = 1) x

theorem kleinInv (x : Klein) : x⁻¹ = x :=
  inv_eq_of_mul_eq_one_right (by simpa only [pow_two] using kleinSquare x)

theorem nonemptySurjK : Nonempty (SurjHom Klein) := by
  let assignments (i : Fin 2) := if i = 0 then kleinX else kleinY
  let f : F₂ →* Klein := FreeGroup.lift assignments
  have hx : f genX = kleinX := by simp [f, assignments, genX]
  have hy : f genY = kleinY := by simp [f, assignments, genY]
  refine ⟨⟨f, ?_⟩⟩
  intro g
  rcases kleinCases g with hg | hg | hg | hg
  · exact ⟨1, (map_one f).trans hg.symm⟩
  · exact ⟨genX, hx.trans hg.symm⟩
  · exact ⟨genY, hy.trans hg.symm⟩
  · exact ⟨genX * genY, by rw [map_mul, hx, hy, ← hg]⟩

private theorem kleinRangePair (q : SurjHom Klein) (a : Klein)
    (hx : q.val genX = 1 ∨ q.val genX = a)
    (hy : q.val genY = 1 ∨ q.val genY = a) : False := by
  have images (w : F₂) : q.val w = 1 ∨ q.val w = a := by
    refine FreeGroup.induction_on (C := fun z => q.val z = 1 ∨ q.val z = a)
      w (Or.inl (map_one q.val)) ?_ ?_ ?_
    · intro i
      fin_cases i
      · exact hx
      · exact hy
    · intro i hi
      rcases hi with hi | hi
      · exact Or.inl (by rw [map_inv, hi, inv_one])
      · exact Or.inr (by rw [map_inv, hi, kleinInv])
    · intro u v hu hv
      have ha : a * a = 1 := by simpa only [pow_two] using kleinSquare a
      rcases hu with hu | hu <;> rcases hv with hv | hv <;> simp [map_mul, hu, hv, ha]
  have missing : ∀ a : Klein, ∃ b : Klein, b ≠ 1 ∧ b ≠ a := by decide
  obtain ⟨b, hb, hba⟩ := missing a
  obtain ⟨w, hw⟩ := q.property b
  rcases images w with h | h
  · exact hb (hw.symm.trans h)
  · exact hba (hw.symm.trans h)

theorem kleinBasis (q : SurjHom Klein) :
    q.val genX ≠ 1 ∧ q.val genY ≠ 1 ∧ q.val genX ≠ q.val genY := by
  refine ⟨?_, ?_, ?_⟩
  · intro hx
    exact kleinRangePair q (q.val genY) (Or.inl hx) (Or.inr rfl)
  · intro hy
    exact kleinRangePair q (q.val genX) (Or.inr rfl) (Or.inl hy)
  · intro hxy
    exact kleinRangePair q (q.val genY) (Or.inr hxy) (Or.inr rfl)

theorem nLeTwo {n : ℕ} (_hn : 0 < n)
    (h : ∀ g : Multiplicative (ZMod n × ZMod n), g ^ 2 = 1) : n ≤ 2 := by
  let x : Multiplicative (ZMod n × ZMod n) := Multiplicative.ofAdd ((1 : ZMod n), 0)
  have hx := h x
  rw [pow_two] at hx
  have heq := congrArg (fun g : Multiplicative (ZMod n × ZMod n) => g.toAdd.1) hx
  change (1 : ZMod n) + 1 = 0 at heq
  have hcast : ((2 : ℕ) : ZMod n) = 0 := by
    calc
      _ = (1 : ZMod n) + 1 := by norm_num
      _ = 0 := heq
  exact Nat.le_of_dvd (by decide) ((ZMod.natCast_eq_zero_iff 2 n).mp hcast)

theorem kleinDistinct (q : SurjHom Klein) :
    moveS q ≠ q ∧ moveT q ≠ q ∧ moveS (moveT q) ≠ q ∧
    moveT (moveS q) ≠ q ∧ moveS (moveT (moveS q)) ≠ q := by
  obtain ⟨hx, hy, hxy⟩ := kleinBasis q
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · intro h
    have he := congrArg (fun p : SurjHom Klein => p.val genX) h
    rw [moveS_x, kleinInv] at he
    exact hxy he.symm
  · intro h
    have he := congrArg (fun p : SurjHom Klein => p.val genY) h
    rw [moveT_y] at he
    exact hx (mul_right_cancel (he.trans (one_mul _).symm))
  · intro h
    have he := congrArg (fun p : SurjHom Klein => p.val genX) h
    rw [moveS_x, kleinInv, moveT_y] at he
    exact hy (mul_left_cancel (he.trans (mul_one _).symm))
  · intro h
    have he := congrArg (fun p : SurjHom Klein => p.val genX) h
    rw [moveT_x, moveS_x, kleinInv] at he
    exact hxy he.symm
  · intro h
    have he := congrArg (fun p : SurjHom Klein => p.val genX) h
    rw [moveS_x, kleinInv, moveT_y, moveS_x, moveS_y, kleinInv] at he
    exact hy (mul_right_cancel (he.trans (one_mul _).symm))

end MO256078

namespace MO256078

open OMA.S_mo_256078

private abbrev out {G : Type} [Group G] : MulAut G →* Outer G :=
  QuotientGroup.mk' (inner G)

private def postAut {G : Type} [Group G] (φ : MulAut G) (a : SurjHom G) : SurjHom G :=
  postcompose φ.toMonoidHom φ.surjective a

private theorem postEval {G H : Type} [Group G] [Group H]
    (f : G →* H) (hf : Function.Surjective f) (a : SurjHom G) (w : F₂) :
    (postcompose f hf a).val w = f (a.val w) := rfl

private theorem postAutEval {G : Type} [Group G]
    (φ : MulAut G) (a : SurjHom G) (w : F₂) :
    (postAut φ a).val w = φ (a.val w) := rfl

private theorem postOne {G : Type} [Group G] (a : SurjHom G) : postAut 1 a = a := by
  apply Subtype.ext
  exact MonoidHom.ext fun _ => rfl

private theorem postMul {G : Type} [Group G] (φ ψ : MulAut G) (a : SurjHom G) :
    postAut (φ * ψ) a = postAut φ (postAut ψ a) := by
  apply Subtype.ext
  exact MonoidHom.ext fun _ => rfl

private theorem innerOut {G : Type} [Group G] (g : G) : out (MulAut.conj g) = 1 :=
  (QuotientGroup.eq_one_iff (N := inner G) (MulAut.conj g)).mpr ⟨g, rfl⟩

private theorem postConj {G : Type} [Group G] {a b : SurjHom G} (g : G)
    (h : ∀ w : F₂, b.val w = g * a.val w * g⁻¹) : postAut (MulAut.conj g) a = b := by
  apply Subtype.ext
  exact MonoidHom.ext fun w => (h w).symm

private theorem postMoveS {G H : Type} [Group G] [Group H] (f : G →* H)
    (hf : Function.Surjective f) (a : SurjHom G) :
    postcompose f hf (moveS a) = moveS (postcompose f hf a) := by
  apply pairExt <;> simp only [postEval, moveS_x, moveS_y, map_inv]

private theorem postMoveT {G H : Type} [Group G] [Group H] (f : G →* H)
    (hf : Function.Surjective f) (a : SurjHom G) :
    postcompose f hf (moveT a) = moveT (postcompose f hf a) := by
  apply pairExt <;> simp only [postEval, moveT_x, moveT_y, map_mul]

private theorem autExt {G : Type} [Group G] (a : SurjHom G) {φ ψ : MulAut G}
    (hx : φ (a.val genX) = ψ (a.val genX)) (hy : φ (a.val genY) = ψ (a.val genY)) : φ = ψ := by
  have h : postAut φ a = postAut ψ a := pairExt hx hy
  ext g
  obtain ⟨w, rfl⟩ := a.property g
  exact congrArg (fun b : SurjHom G => b.val w) h

private theorem outerComm {G : Type} [Group G] {n : ℕ} {P : Subgroup (Outer G)}
    (e : P ≃* Multiplicative (ZMod n × ZMod n)) :
    ∀ u v : Outer G, u ∈ P → v ∈ P → Commute u v := by
  intro u v hu hv
  have h : (⟨u, hu⟩ : P) * (⟨v, hv⟩ : P) = ⟨v, hv⟩ * ⟨u, hu⟩ := by
    apply e.injective
    simp only [map_mul]
    exact mul_comm _ _
  exact congrArg Subtype.val h

private theorem liftFiber {G : Type} [Group G] {P : Subgroup (Outer G)}
    {f : G →* Klein} {hf : Function.Surjective f}
    (reg : regularOnFibers f hf P) {a b : SurjHom G}
    (same : postcompose f hf a = postcompose f hf b) :
    ∃ φ : MulAut G, out φ ∈ P ∧ postAut φ a = b := by
  let qa : GenClasses G := Quotient.mk _ a
  let qb : GenClasses G := Quotient.mk _ b
  have h : induced f hf qa = induced f hf qb := same
  obtain ⟨p, ⟨φ, hφ, heq⟩, _⟩ := reg.2 qa qb h
  have conj : conjugate (postAut φ a) b := Quotient.exact heq
  obtain ⟨g, hg⟩ := conj
  refine ⟨MulAut.conj g * φ, ?_, ?_⟩
  · rw [map_mul, innerOut, one_mul, show out φ = p.val from hφ]
    exact p.property
  · rw [postMul]
    exact postConj g hg

/-- Two epimorphisms are related if an outer automorphism of exponent at
most two in P carries one to the other. Inner conjugation is included. -/
private def small {G : Type} [Group G] (P : Subgroup (Outer G)) (a b : SurjHom G) : Prop :=
  ∃ φ : MulAut G, out φ ∈ P ∧ (out φ)^2 = 1 ∧ postAut φ a = b

private theorem smallOfConj {G : Type} [Group G] {P : Subgroup (Outer G)}
    {a b : SurjHom G} (h : conjugate a b) : small P a b := by
  obtain ⟨g, hg⟩ := h
  refine ⟨MulAut.conj g, ?_, ?_, postConj g hg⟩
  · rw [innerOut]
    exact P.one_mem
  · rw [innerOut, one_pow]

private def smallSetoid {G : Type} [Group G] (P : Subgroup (Outer G))
    (comm : ∀ u v : Outer G, u ∈ P → v ∈ P → Commute u v) : Setoid (SurjHom G) where
  r := small P
  iseqv := by
    constructor
    · intro a
      exact ⟨1, by simpa only [map_one] using P.one_mem, by simp, postOne a⟩
    · intro a b hab
      obtain ⟨φ, hφ, hs, rfl⟩ := hab
      refine ⟨φ⁻¹, ?_, ?_, ?_⟩
      · rw [map_inv]
        exact P.inv_mem hφ
      · rw [map_inv, inv_pow, hs, inv_one]
      · rw [← postMul, inv_mul_cancel, postOne]
    · intro a b c hab hbc
      obtain ⟨φ, hφ, hsφ, heqφ⟩ := hab
      obtain ⟨ψ, hψ, hsψ, heqψ⟩ := hbc
      refine ⟨ψ * φ, ?_, ?_, ?_⟩
      · rw [map_mul]
        exact P.mul_mem hψ hφ
      · rw [map_mul, (comm _ _ hψ hφ).mul_pow, hsψ, hsφ, one_mul]
      · rw [postMul, heqφ, heqψ]

private theorem sameOnSmall {G : Type} [Group G] {P : Subgroup (Outer G)}
    {f : G →* Klein} {hf : Function.Surjective f}
    (reg : regularOnFibers f hf P) {a b : SurjHom G} (h : small P a b) :
    postcompose f hf a = postcompose f hf b := by
  obtain ⟨φ, hφ, _, rfl⟩ := h
  exact (reg.1 φ hφ (Quotient.mk _ a)).symm

private theorem smallMoveS {G : Type} [Group G] {P : Subgroup (Outer G)}
    {a b : SurjHom G} (h : small P a b) : small P (moveS a) (moveS b) := by
  obtain ⟨φ, hφ, hs, rfl⟩ := h
  exact ⟨φ, hφ, hs, postMoveS φ.toMonoidHom φ.surjective a⟩

private theorem smallMoveT {G : Type} [Group G] {P : Subgroup (Outer G)}
    {a b : SurjHom G} (h : small P a b) : small P (moveT a) (moveT b) := by
  obtain ⟨φ, hφ, hs, rfl⟩ := h
  exact ⟨φ, hφ, hs, postMoveT φ.toMonoidHom φ.surjective a⟩

private theorem smallSquareS {G : Type} [Group G] {P : Subgroup (Outer G)}
    {f : G →* Klein} {hf : Function.Surjective f}
    (reg : regularOnFibers f hf P) (a : SurjHom G) : small P a (moveS (moveS a)) := by
  have same : postcompose f hf a = postcompose f hf (moveS (moveS a)) := by
    apply pairExt <;> simp only [postEval, moveS_x, moveS_y, map_inv, kleinInv]
  obtain ⟨φ, hφ, heq⟩ := liftFiber reg same
  have hx : φ (a.val genX) = (a.val genX)⁻¹ := by
    simpa only [postAutEval, moveS_x, moveS_y] using congrArg (fun p : SurjHom G => p.val genX) heq
  have hy : φ (a.val genY) = (a.val genY)⁻¹ := by
    simpa only [postAutEval, moveS_x, moveS_y] using congrArg (fun p : SurjHom G => p.val genY) heq
  have square : φ^2 = 1 := by
    apply autExt a
    · change φ (φ (a.val genX)) = a.val genX
      rw [hx, map_inv, hx, inv_inv]
    · change φ (φ (a.val genY)) = a.val genY
      rw [hy, map_inv, hy, inv_inv]
  exact ⟨φ, hφ, by simpa only [map_pow, map_one] using congrArg out square, heq⟩

private theorem smallSquareT {G : Type} [Group G] {P : Subgroup (Outer G)}
    {f : G →* Klein} {hf : Function.Surjective f}
    (comm : ∀ u v : Outer G, u ∈ P → v ∈ P → Commute u v)
    (reg : regularOnFibers f hf P) (a : SurjHom G) : small P a (moveT (moveT a)) := by
  have sameI : postcompose f hf a = postcompose f hf (moveI a) := by
    apply pairExt <;> simp only [postEval, moveI_x, moveI_y, map_inv, kleinInv]
  have sameT : postcompose f hf a = postcompose f hf (moveT (moveT a)) := by
    apply pairExt
    · simp only [postEval, moveT_x]
    · simp only [postEval, moveT_x, moveT_y, map_mul]
      rw [← mul_assoc, ← pow_two, kleinSquare, one_mul]
  obtain ⟨ρ, hρ, heqρ⟩ := liftFiber reg sameI
  obtain ⟨τ, hτ, heqτ⟩ := liftFiber reg sameT
  have hxρ : ρ (a.val genX) = (a.val genX)⁻¹ := by
    simpa only [postAutEval, moveI_x] using congrArg (fun p : SurjHom G => p.val genX) heqρ
  have hyρ : ρ (a.val genY) = a.val genY := by
    simpa only [postAutEval, moveI_y] using congrArg (fun p : SurjHom G => p.val genY) heqρ
  have hxτ : τ (a.val genX) = a.val genX := by
    simpa only [postAutEval, moveT_x] using congrArg (fun p : SurjHom G => p.val genX) heqτ
  have hyτ : τ (a.val genY) = (a.val genX)^2 * a.val genY := by
    simpa only [postAutEval, moveT_x, moveT_y, pow_two, mul_assoc] using
      congrArg (fun p : SurjHom G => p.val genY) heqτ
  have squareρ : ρ^2 = 1 := by
    apply autExt a
    · change ρ (ρ (a.val genX)) = a.val genX
      rw [hxρ, map_inv, hxρ, inv_inv]
    · change ρ (ρ (a.val genY)) = a.val genY
      rw [hyρ, hyρ]
  let θ := τ * ρ
  have hθx : θ (a.val genX) = (a.val genX)⁻¹ := by
    change τ (ρ (a.val genX)) = (a.val genX)⁻¹
    rw [hxρ, map_inv, hxτ]
  have hθy : θ (a.val genY) = (a.val genX)^2 * a.val genY := by
    change τ (ρ (a.val genY)) = _
    rw [hyρ, hyτ]
  have squareθ : θ^2 = 1 := by
    apply autExt a
    · change θ (θ (a.val genX)) = a.val genX
      rw [hθx, map_inv, hθx, inv_inv]
    · change θ (θ (a.val genY)) = a.val genY
      rw [hθy, map_mul, map_pow, hθx, hθy]
      group
  have qρ : (out ρ)^2 = 1 := by simpa only [map_pow, map_one] using congrArg out squareρ
  have qθ : (out τ * out ρ)^2 = 1 := by
    simpa only [θ, map_pow, map_mul, map_one] using congrArg out squareθ
  rw [(comm _ _ hτ hρ).mul_pow, qρ, mul_one] at qθ
  exact ⟨τ, hτ, qθ, heqτ⟩

end MO256078

namespace MO256078

open OMA.S_mo_256078

private theorem sameFiberSmall {G : Type} [Group G] {P : Subgroup (Outer G)}
    {f : G →* Klein} {hf : Function.Surjective f}
    (comm : ∀ u v : Outer G, u ∈ P → v ∈ P → Commute u v)
    (reg : regularOnFibers f hf P) (connected : ∀ a b : SurjHom G, Relation.EqvGen generatorStep a b)
    (a b : SurjHom G) (same : postcompose f hf a = postcompose f hf b) :
    small P a b := by
  let K := smallSetoid P comm
  let cls : SurjHom G → Quotient K := Quotient.mk K
  let s : Quotient K → Quotient K := Quotient.map moveS (fun _ _ h => smallMoveS h)
  let t : Quotient K → Quotient K := Quotient.map moveT (fun _ _ h => smallMoveT h)
  have hs : Function.Involutive s := by
    intro u
    refine Quotient.inductionOn u ?_
    intro w
    change cls (moveS (moveS w)) = cls w
    exact (Quotient.sound (smallSquareS reg w)).symm
  have ht : Function.Involutive t := by
    intro u
    refine Quotient.inductionOn u ?_
    intro w
    change cls (moveT (moveT w)) = cls w
    exact (Quotient.sound (smallSquareT comm reg w)).symm
  have hc (u : Quotient K) : s (t (s (t (s (t u))))) = u := by
    refine Quotient.inductionOn u ?_
    intro w
    exact congrArg cls (moveCycle w)
  let q : Quotient K → SurjHom Klein :=
    Quotient.lift (postcompose f hf) (fun _ _ h => sameOnSmall reg h)
  have qs (u : Quotient K) : q (s u) = moveS (q u) := by
    refine Quotient.inductionOn u ?_
    exact postMoveS f hf
  have qt (u : Quotient K) : q (t u) = moveT (q u) := by
    refine Quotient.inductionOn u ?_
    exact postMoveT f hf
  have reachable (u v : SurjHom G) (h : Relation.EqvGen generatorStep u v) :
      Relation.EqvGen (fun p r : Quotient K => r = s p ∨ r = t p) (cls u) (cls v) := by
    induction h with
    | rel x y h =>
      rcases generatorCases h with hc | hs | ht
      · have eq : cls x = cls y := Quotient.sound (smallOfConj hc)
        rw [← eq]
        exact .refl _
      · subst y
        exact .rel _ _ (Or.inl rfl)
      · subst y
        exact .rel _ _ (Or.inr rfl)
    | refl x => exact .refl _
    | symm _ _ _ ih => exact .symm _ _ ih
    | trans _ _ _ _ _ ih1 ih2 => exact .trans _ _ _ ih1 ih2
  have hq : q (cls b) = q (cls a) := same.symm
  obtain ⟨ds, dt, dst, dts, dsts⟩ := kleinDistinct (q (cls a))
  rcases orbitSix s t hs ht hc (reachable a b (connected a b)) with e | e | e | e | e | e
  · exact Quotient.exact e.symm
  · exact (ds (by simpa only [qs] using (congrArg q e).symm.trans hq)).elim
  · exact (dt (by simpa only [qt] using (congrArg q e).symm.trans hq)).elim
  · exact (dst (by simpa only [qs, qt] using (congrArg q e).symm.trans hq)).elim
  · exact (dts (by simpa only [qs, qt] using (congrArg q e).symm.trans hq)).elim
  · exact (dsts (by simpa only [qs, qt] using (congrArg q e).symm.trans hq)).elim

theorem disprove : ¬ (type_of% @OMA.S_mo_256078.main) := by
  rintro ⟨G, groupG, finiteG, n, hn, hn1, hn2, _, _, f, hf, surj, _, ⟨P, ⟨e⟩, reg⟩, connected⟩
  letI : Group G := groupG
  letI : Fintype G := finiteG
  obtain ⟨q⟩ := nonemptySurjK
  obtain ⟨c, _⟩ := surj q
  have existsA : Nonempty (SurjHom G) := Quotient.inductionOn c fun a => ⟨a⟩
  obtain ⟨a⟩ := existsA
  have expP : ∀ u : P, u^2 = 1 := by
    intro u
    obtain ⟨φ, hφ⟩ := (QuotientGroup.mk'_surjective (inner G)) (u : Outer G)
    have hp : out φ ∈ P := by rw [hφ]; exact u.property
    have same : postcompose f hf a = postcompose f hf (postAut φ a) :=
      (reg.1 φ hp (Quotient.mk _ a)).symm
    obtain ⟨ψ, _, hpow, hpost⟩ := sameFiberSmall (outerComm e) reg connected a (postAut φ a) same
    have eq : ψ = φ := autExt a (congrArg (fun b : SurjHom G => b.val genX) hpost)
      (congrArg (fun b : SurjHom G => b.val genY) hpost)
    apply Subtype.ext
    change (u : Outer G)^2 = 1
    rw [← hφ, ← eq]
    exact hpow
  have expTarget : ∀ u : Multiplicative (ZMod n × ZMod n), u^2 = 1 := by
    intro u
    obtain ⟨p, rfl⟩ := e.surjective u
    simpa only [map_pow, map_one] using congrArg e (expP p)
  have hn' := nLeTwo hn expTarget
  omega

end MO256078

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_256078.main) := MO256078.disprove
