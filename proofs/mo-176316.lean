import OMAStatements.S_mo_176316
import Mathlib
-- Credit: @pankajarm

namespace OMA.S_mo_176316.Pf

/-- vector-level q -/
def qv (a b : Fin 3 → ZMod 3) : Fin 3 → ZMod 3 := if a + b ≠ 0 then normalizeVec (a + b) else a
/-- vector-level r -/
def rv (a b : Fin 3 → ZMod 3) : Fin 3 → ZMod 3 := if a - b ≠ 0 then normalizeVec (a - b) else b
/-- vector-level swap -/
def sw (a b x : Fin 3 → ZMod 3) : Fin 3 → ZMod 3 := if x = a then b else if x = b then a else x
/-- vector-level move -/
def cm (a b x : Fin 3 → ZMod 3) : Fin 3 → ZMod 3 :=
  if a = b then x else sw a b (sw (qv a b) (rv a b) x)
/-- vector-level line -/
def ltv (a b : Fin 3 → ZMod 3) : Fin 3 → ZMod 3 :=
  if cross3 a b ≠ 0 then normalizeVec (cross3 a b) else a
/-- vector-level incidence -/
def incv (a b : Fin 3 → ZMod 3) : Prop := ∑ k : Fin 3, a k * b k = 0

instance (a b : Fin 3 → ZMod 3) : Decidable (incv a b) :=
  inferInstanceAs (Decidable (∑ k : Fin 3, a k * b k = 0))

theorem D8 : ∀ p₀ p q x : PG23Point,
    (p₀ ≠ p ∧ p₀ ≠ q ∧ p ≠ q ∧ incv q.vec (ltv p₀.vec p.vec)) →
    cm p.vec q.vec (cm p₀.vec p.vec x.vec) = cm p₀.vec q.vec x.vec := by
  decide +kernel

theorem D1 : ∀ p q x : PG23Point, cm p.vec q.vec (cm p.vec q.vec x.vec) = x.vec := by
  decide +kernel

theorem D2 : ∀ p q x : PG23Point, cm p.vec q.vec x.vec = cm q.vec p.vec x.vec := by
  decide +kernel

theorem D3 : ∀ p q : PG23Point, cm p.vec q.vec p.vec = q.vec ∧ cm p.vec q.vec q.vec = p.vec := by
  decide +kernel

theorem D5 : ∀ p q : PG23Point, p ≠ q → qv p.vec q.vec ≠ rv p.vec q.vec := by
  decide +kernel

theorem D6 : ∀ p q x : PG23Point, p ≠ q →
    (incv x.vec (ltv p.vec q.vec) ↔ cm p.vec q.vec x.vec ≠ x.vec) := by
  decide +kernel

theorem P4a : ∀ p q : PG23Point, p ≠ q →
    incv p.vec (ltv p.vec q.vec) ∧ incv q.vec (ltv p.vec q.vec) := by
  decide +kernel

theorem P4b : ∀ p q l : PG23Point, (p ≠ q ∧ incv p.vec l.vec ∧ incv q.vec l.vec) →
    l.vec = ltv p.vec q.vec := by
  decide +kernel

theorem N1 : ∀ c : ZMod 3, c ≠ 0 → ∀ v : Fin 3 → ZMod 3,
    normalizeVec (c • v) = normalizeVec v := by
  decide +kernel

theorem N2 : ∀ v : Fin 3 → ZMod 3, v ≠ 0 → normalizeVec v = v ∨ normalizeVec v = -v := by
  decide +kernel

theorem N4 : ∀ p q : PG23Point, p.vec ≠ -q.vec := by
  decide +kernel

theorem N5 : ∀ p q : PG23Point, p ≠ q → p.vec + q.vec ≠ 0 ∧ p.vec - q.vec ≠ 0 := by
  decide +kernel

theorem N6 : ∀ p : PG23Point, p.vec ≠ 0 := by
  decide +kernel

theorem N7 : ∀ u v : Fin 3 → ZMod 3, u ≠ 0 → v ≠ 0 → normalizeVec u = normalizeVec v →
    u = v ∨ u = -v := by
  decide +kernel

theorem card13 : Fintype.card PG23Point = 13 := by decide

theorem lines4 : ∀ l : PG23Point,
    (Finset.univ.filter (fun p : PG23Point => incident p l)).card = 4 := by
  decide

theorem pts4 : ∀ p : PG23Point,
    (Finset.univ.filter (fun l : PG23Point => incident p l)).card = 4 := by
  decide


theorem ext' {p q : PG23Point} (h : p.vec = q.vec) : p = q := by
  cases p; cases q; cases h; rfl

theorem eq_iff' (p q : PG23Point) : p = q ↔ p.vec = q.vec := ⟨fun h => h ▸ rfl, ext'⟩

/-- the point q of a move -/
def qpt (p₀ p : PG23Point) : PG23Point :=
  if hq : p₀.vec + p.vec ≠ 0 then mkPoint (p₀.vec + p.vec) hq else p₀

/-- the point r of a move -/
def rpt (p₀ p : PG23Point) : PG23Point :=
  if hr : p₀.vec - p.vec ≠ 0 then mkPoint (p₀.vec - p.vec) hr else p

theorem qpt_vec (a b : PG23Point) : (qpt a b).vec = qv a.vec b.vec := by
  unfold qpt qv; split_ifs <;> rfl

theorem rpt_vec (a b : PG23Point) : (rpt a b).vec = rv a.vec b.vec := by
  unfold rpt rv; split_ifs <;> rfl

theorem lt_vec (a b : PG23Point) : (lineThrough a b).vec = ltv a.vec b.vec := by
  unfold lineThrough ltv; split_ifs <;> rfl

theorem conway_eq {p₀ p : PG23Point} (h : p₀ ≠ p) :
    conwayMove p₀ p = Equiv.swap p₀ p * Equiv.swap (qpt p₀ p) (rpt p₀ p) := by
  unfold conwayMove; rw [dif_pos h]; rfl

theorem conway_self (p : PG23Point) : conwayMove p p = 1 := by
  unfold conwayMove; rw [dif_neg (not_not.mpr rfl)]

theorem V1 (p q x : PG23Point) : (conwayMove p q x).vec = cm p.vec q.vec x.vec := by
  by_cases h : p = q
  · subst h; rw [conway_self]; simp [cm]
  · rw [conway_eq h, Equiv.Perm.mul_apply]
    unfold cm; rw [if_neg (fun e => h (ext' e))]
    simp only [Equiv.swap_apply_def, sw, eq_iff', apply_ite PG23Point.vec, qpt_vec, rpt_vec]
    split_ifs <;> rfl

theorem inc_symm {p l : PG23Point} (h : incident p l) : incident l p := by
  unfold incident at *
  simpa [mul_comm] using h

theorem part4 : ∀ p q : PG23Point, p ≠ q →
      incident p (lineThrough p q) ∧ incident q (lineThrough p q) ∧
      ∀ l : PG23Point, incident p l → incident q l → l = lineThrough p q := by
  intro p q h
  obtain ⟨a, b⟩ := P4a p q h
  refine ⟨?_, ?_, fun l h1 h2 => ext' ?_⟩
  · show incv _ _; rw [lt_vec]; exact a
  · show incv _ _; rw [lt_vec]; exact b
  · rw [lt_vec]; exact P4b p q l ⟨h, h1, h2⟩

theorem part5 : ∀ l₁ l₂ : PG23Point, l₁ ≠ l₂ →
      ∃! p : PG23Point, incident p l₁ ∧ incident p l₂ := by
  intro l₁ l₂ h
  obtain ⟨a, b, c⟩ := part4 l₁ l₂ h
  exact ⟨lineThrough l₁ l₂, ⟨inc_symm a, inc_symm b⟩,
    fun p ⟨h1, h2⟩ => c p (inc_symm h1) (inc_symm h2)⟩

theorem move_p0 (p₀ p : PG23Point) : conwayMove p₀ p p₀ = p := ext' (by rw [V1, (D3 p₀ p).1])

theorem sign_move (p₀ p : PG23Point) : Equiv.Perm.sign (conwayMove p₀ p) = 1 := by
  by_cases h : p₀ = p
  · subst h; rw [conway_self, map_one]
  · have hqr : qpt p₀ p ≠ rpt p₀ p := fun e => D5 p₀ p h (by rw [← qpt_vec, ← rpt_vec, e])
    rw [conway_eq h, map_mul, Equiv.Perm.sign_swap h, Equiv.Perm.sign_swap hqr]
    rfl

theorem part6 : ∀ p₀ p : PG23Point, p₀ ≠ p →
      conwayMove p₀ p ^ 2 = 1 ∧
      conwayMove p₀ p = conwayMove p p₀ ∧
      conwayMove p₀ p p₀ = p ∧
      conwayMove p₀ p p = p₀ ∧
      Equiv.Perm.sign (conwayMove p₀ p) = 1 ∧
      (∀ x : PG23Point, incident x (lineThrough p₀ p) → conwayMove p₀ p x ≠ x) ∧
      (∀ x : PG23Point, ¬ incident x (lineThrough p₀ p) → conwayMove p₀ p x = x) := by
  intro p₀ p h
  refine ⟨?_, ?_, move_p0 p₀ p, ext' (by rw [V1, (D3 p₀ p).2]), sign_move p₀ p, ?_, ?_⟩
  · ext1 x
    rw [pow_two, Equiv.Perm.mul_apply, Equiv.Perm.one_apply]
    exact ext' (by rw [V1, V1, D1])
  · ext1 x
    exact ext' (by rw [V1, V1, D2])
  · intro x hx e
    have hx' : incv x.vec (ltv p₀.vec p.vec) := by rw [← lt_vec]; exact hx
    exact (D6 p₀ p x h).mp hx' (by rw [← V1, e])
  · intro x hx
    apply ext'
    rw [V1]
    by_contra hne
    have := (D6 p₀ p x h).mpr hne
    rw [← lt_vec] at this
    exact hx this

theorem part7 : ∀ l p₀ p q : PG23Point,
      p₀ ≠ p → p₀ ≠ q → p ≠ q →
      incident p₀ l → incident p l → incident q l →
      conwayMove p q * conwayMove p₀ p = conwayMove p₀ q := by
  intro l p₀ p q h1 h2 h3 i0 i1 i2
  have hl : l = lineThrough p₀ p := (part4 p₀ p h1).2.2 l i0 i1
  subst hl
  ext1 x
  rw [Equiv.Perm.mul_apply]
  apply ext'
  rw [V1, V1, V1]
  exact D8 p₀ p q x ⟨h1, h2, h3, by rw [← lt_vec]; exact i2⟩

theorem walk_sign : ∀ (w : List PG23Point) (p₀ : PG23Point),
    Equiv.Perm.sign (walkPerm p₀ w) = 1 := by
  intro w
  induction w with
  | nil => intro p₀; exact map_one _
  | cons p₁ rest ih =>
    intro p₀
    show Equiv.Perm.sign (walkPerm p₁ rest * conwayMove p₀ p₁) = 1
    rw [map_mul, ih, sign_move, mul_one]

theorem walk_val : ∀ (w : List PG23Point) (p₀ z : PG23Point),
    w.getLast? = some z → walkPerm p₀ w p₀ = z := by
  intro w
  induction w with
  | nil => intro p₀ z h; simp at h
  | cons p₁ rest ih =>
    intro p₀ z h
    show (walkPerm p₁ rest * conwayMove p₀ p₁) p₀ = z
    rw [Equiv.Perm.mul_apply, move_p0]
    cases rest with
    | nil =>
      simp at h
      subst h
      rfl
    | cons p₂ rest' =>
      rw [List.getLast?_cons_cons] at h
      exact ih p₁ z h

theorem part8 : ∀ (p₀ : PG23Point) (w : List PG23Point),
      w ≠ [] → w.getLast? = some p₀ →
      walkPerm p₀ w p₀ = p₀ ∧ Equiv.Perm.sign (walkPerm p₀ w) = 1 :=
  fun p₀ w _ h => ⟨walk_val w p₀ p₀ h, walk_sign w p₀⟩

theorem Nneg (v : Fin 3 → ZMod 3) : normalizeVec (-v) = normalizeVec v := by
  rw [← neg_one_smul (ZMod 3) v]
  exact N1 (-1) (by decide) v

theorem part9 : ∀ (M : Matrix (Fin 3) (Fin 3) (ZMod 3)), IsUnit M.det →
      Function.Bijective (projActFun M) ∧
      ∀ p₀ p x : PG23Point,
        projActFun M (conwayMove p₀ p x) =
          conwayMove (projActFun M p₀) (projActFun M p) (projActFun M x) := by
  intro M hM
  have injM : ∀ v, M.mulVec v = 0 → v = 0 := by
    intro v h
    have : M⁻¹.mulVec (M.mulVec v) = v := by
      rw [Matrix.mulVec_mulVec, Matrix.nonsing_inv_mul _ hM, Matrix.one_mulVec]
    rw [← this, h, Matrix.mulVec_zero]
  have σvec : ∀ p : PG23Point, (projActFun M p).vec = normalizeVec (M.mulVec p.vec) := by
    intro p
    unfold projActFun
    rw [dif_pos (fun h => N6 p (injM _ h))]
    rfl
  have inj : Function.Injective (projActFun M) := by
    intro p q h
    have h' := congrArg PG23Point.vec h
    rw [σvec, σvec] at h'
    rcases N7 _ _ (fun e => N6 p (injM _ e)) (fun e => N6 q (injM _ e)) h' with e | e
    · apply ext'
      have := injM (p.vec - q.vec) (by rw [Matrix.mulVec_sub, e, sub_self])
      exact sub_eq_zero.mp this
    · exfalso
      apply N4 p q
      have := injM (p.vec + q.vec) (by rw [Matrix.mulVec_add, e, neg_add_cancel])
      exact eq_neg_of_add_eq_zero_left this
  refine ⟨⟨inj, Finite.injective_iff_surjective.mp inj⟩, ?_⟩
  have NMN : ∀ u : Fin 3 → ZMod 3, u ≠ 0 →
      normalizeVec (M.mulVec (normalizeVec u)) = normalizeVec (M.mulVec u) := by
    intro u hu
    rcases N2 u hu with e | e
    · rw [e]
    · rw [e, Matrix.mulVec_neg, Nneg]
  intro p₀ p x
  by_cases h : p₀ = p
  · subst h
    rw [conway_self, conway_self]
    rfl
  have hσ : projActFun M p₀ ≠ projActFun M p := inj.ne h
  rw [conway_eq h, conway_eq hσ, Equiv.Perm.mul_apply, Equiv.Perm.mul_apply, inj.map_swap,
    inj.map_swap]
  congr 1
  set A := M.mulVec p₀.vec with hA
  set B := M.mulVec p.vec with hB
  have hA0 : A ≠ 0 := fun e => N6 p₀ (injM _ e)
  have hB0 : B ≠ 0 := fun e => N6 p (injM _ e)
  have hq : (projActFun M (qpt p₀ p)).vec = normalizeVec (A + B) := by
    rw [σvec, qpt_vec, qv, if_pos (N5 p₀ p h).1, NMN _ (N5 p₀ p h).1, Matrix.mulVec_add]
  have hr : (projActFun M (rpt p₀ p)).vec = normalizeVec (A - B) := by
    rw [σvec, rpt_vec, rv, if_pos (N5 p₀ p h).2, NMN _ (N5 p₀ p h).2, Matrix.mulVec_sub]
  have hq' : (qpt (projActFun M p₀) (projActFun M p)).vec =
      normalizeVec (normalizeVec A + normalizeVec B) := by
    rw [qpt_vec, qv, if_pos (N5 _ _ hσ).1, σvec, σvec]
  have hr' : (rpt (projActFun M p₀) (projActFun M p)).vec =
      normalizeVec (normalizeVec A - normalizeVec B) := by
    rw [rpt_vec, rv, if_pos (N5 _ _ hσ).2, σvec, σvec]
  have key : (projActFun M (qpt p₀ p) = qpt (projActFun M p₀) (projActFun M p) ∧
      projActFun M (rpt p₀ p) = rpt (projActFun M p₀) (projActFun M p)) ∨
      (projActFun M (qpt p₀ p) = rpt (projActFun M p₀) (projActFun M p) ∧
      projActFun M (rpt p₀ p) = qpt (projActFun M p₀) (projActFun M p)) := by
    simp only [eq_iff', hq, hr, hq', hr']
    rcases N2 A hA0 with eA | eA <;> rcases N2 B hB0 with eB | eB <;> rw [eA, eB]
    · left; exact ⟨rfl, rfl⟩
    · right
      refine ⟨?_, ?_⟩
      · rw [show A - -B = A + B by abel]
      · rw [show A + -B = A - B by abel]
    · right
      refine ⟨?_, ?_⟩
      · rw [show -A - B = -(A + B) by abel, Nneg]
      · rw [show -A + B = -(A - B) by abel, Nneg]
    · left
      refine ⟨?_, ?_⟩
      · rw [show -A + -B = -(A + B) by abel, Nneg]
      · rw [show -A - -B = -(A - B) by abel, Nneg]
  rcases key with ⟨e1, e2⟩ | ⟨e1, e2⟩
  · rw [e1, e2]
  · rw [e1, e2, Equiv.swap_comm]

end OMA.S_mo_176316.Pf

theorem OMA.solution : type_of% @OMA.S_mo_176316.main :=
  ⟨OMA.S_mo_176316.Pf.card13, OMA.S_mo_176316.Pf.lines4, OMA.S_mo_176316.Pf.pts4,
    OMA.S_mo_176316.Pf.part4, OMA.S_mo_176316.Pf.part5, OMA.S_mo_176316.Pf.part6,
    OMA.S_mo_176316.Pf.part7, OMA.S_mo_176316.Pf.part8, OMA.S_mo_176316.Pf.part9⟩
