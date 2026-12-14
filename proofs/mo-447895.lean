import OMAStatements.S_mo_447895

/- Crux (the largest invertible segment is an initial field).
For all ordinals Δ Γ, if IsNimSubring Δ,
¬ (∀ b < Δ, b ≠ 0 → HasNimInverseBelow Δ b), and
IsLargestInvertibleSegment Δ Γ, then
IsNimSubring Γ ∧ ∀ b < Γ, b ≠ 0 → HasNimInverseBelow Γ b.
The coefficient reduction modulo the first nonunit follows in coeff_of_field.
-/

open OMA.S_mo_447895

universe u

namespace OMA.Nim447895

private theorem mex_spec {S : Set Ordinal.{u}} (h : BddAbove S) :
    IsLeast Sᶜ (mex S) := by
  obtain ⟨b, hb⟩ := h
  have hn : Sᶜ.Nonempty := ⟨b + 1, fun hm => (not_le_of_gt (lt_add_one b)) (hb hm)⟩
  exact ⟨csInf_mem hn, fun _ hx => csInf_le (OrderBot.bddBelow _) hx⟩

private theorem mex_lt_mem {S : Set Ordinal.{u}} {x : Ordinal.{u}}
    (h : x < mex S) : x ∈ S := by
  by_contra hn
  exact (not_le_of_gt h) (csInf_le (OrderBot.bddBelow _) (show x ∈ Sᶜ from hn))

private def addOptions (a b : Ordinal.{u}) : Set Ordinal.{u} :=
  Set.range (fun x : Set.Iio a => nimAdd x.val b) ∪
    Set.range (fun y : Set.Iio b => nimAdd a y.val)

private theorem add_def (a b : Ordinal.{u}) : nimAdd a b = mex (addOptions a b) := by
  rw [nimAdd]
  congr 1
  ext x
  simp only [addOptions, Set.mem_union, Set.mem_range, Set.mem_setOf_eq]
  constructor <;> rintro (⟨c, hc⟩ | ⟨c, hc⟩)
  · exact Or.inl ⟨c, hc.symm⟩
  · exact Or.inr ⟨c, hc.symm⟩
  · exact Or.inl ⟨c, hc.symm⟩
  · exact Or.inr ⟨c, hc.symm⟩

private theorem add_spec (a b : Ordinal.{u}) : IsLeast (addOptions a b)ᶜ (nimAdd a b) := by
  rw [add_def]
  unfold addOptions
  exact mex_spec (Ordinal.bddAbove_of_small.union Ordinal.bddAbove_of_small)

private theorem add_cover {a b x : Ordinal.{u}} (h : x < nimAdd a b) :
    x ∈ addOptions a b :=
  mex_lt_mem ((add_def a b) ▸ h)

private theorem add_left_ne {a b x : Ordinal.{u}} (h : x < a) :
    nimAdd x b ≠ nimAdd a b :=
  fun he => (add_spec a b).1 (Or.inl ⟨⟨x, h⟩, he⟩)

private theorem add_right_ne {a b y : Ordinal.{u}} (h : y < b) :
    nimAdd a y ≠ nimAdd a b :=
  fun he => (add_spec a b).1 (Or.inr ⟨⟨y, h⟩, he⟩)

private theorem add_comm' (a b : Ordinal.{u}) : nimAdd a b = nimAdd b a := by
  induction a using WellFoundedLT.induction generalizing b with
  | ind a ha =>
    induction b using WellFoundedLT.induction with
    | ind b hb =>
      rw [add_def a b, add_def b a]
      congr 1
      ext x
      simp only [addOptions, Set.mem_union, Set.mem_range]
      constructor <;> rintro (⟨c, hc⟩ | ⟨c, hc⟩)
      · exact Or.inr ⟨c, (ha c.val c.property b).symm.trans hc⟩
      · exact Or.inl ⟨c, (hb c.val c.property).symm.trans hc⟩
      · exact Or.inr ⟨c, (hb c.val c.property).trans hc⟩
      · exact Or.inl ⟨c, (ha c.val c.property b).trans hc⟩

private theorem add_zero' (a : Ordinal.{u}) : nimAdd a 0 = a := by
  induction a using WellFoundedLT.induction with
  | ind a ih =>
    apply le_antisymm
    · apply (add_spec a 0).2
      rintro (⟨x, hx⟩ | ⟨x, _⟩)
      · dsimp only at hx
        rw [ih x.val x.property] at hx
        exact (ne_of_lt x.property) hx
      · exact not_lt_zero (show x.val < 0 from x.property)
    · by_contra hn
      have hlt : nimAdd a 0 < a := lt_of_not_ge hn
      exact (add_spec a 0).1 (Or.inl ⟨⟨nimAdd a 0, hlt⟩, ih _ hlt⟩)

private theorem zero_add' (a : Ordinal.{u}) : nimAdd 0 a = a := by
  rw [add_comm', add_zero']

private theorem add_self' (a : Ordinal.{u}) : nimAdd a a = 0 := by
  induction a using WellFoundedLT.induction with
  | ind a ih =>
    apply le_antisymm _ zero_le
    apply (add_spec a a).2
    rintro (⟨b, hb⟩ | ⟨b, hb⟩)
    · exact add_right_ne b.property ((ih b.val b.property).trans hb.symm)
    · exact add_right_ne b.property ((ih b.val b.property).trans
        (hb.symm.trans (add_comm' a b.val)))

private theorem add_left_inj (b : Ordinal.{u}) :
    Function.Injective (fun a : Ordinal.{u} => nimAdd a b) := by
  intro a x he
  rcases lt_trichotomy a x with hl | heq | hg
  · exact (add_left_ne hl he).elim
  · exact heq
  · exact (add_left_ne hg he.symm).elim

private theorem add_right_inj (a : Ordinal.{u}) :
    Function.Injective (nimAdd a) := by
  intro b x he
  exact add_left_inj a (by simpa only [add_comm' a] using he)

private theorem add_assoc' (a b c : Ordinal.{u}) :
    nimAdd (nimAdd a b) c = nimAdd a (nimAdd b c) := by
  induction a using WellFoundedLT.induction generalizing b c with
  | ind a ha =>
    induction b using WellFoundedLT.induction generalizing c with
    | ind b hb =>
      induction c using WellFoundedLT.induction with
      | ind c hc =>
        apply le_antisymm
        · apply (add_spec (nimAdd a b) c).2
          rintro (⟨x, hx⟩ | ⟨z, hz⟩) <;> dsimp only at *
          · rcases add_cover x.property with ⟨y, hy⟩ | ⟨y, hy⟩ <;> dsimp only at hy
            · rw [← hy, ha y.val y.property b c] at hx
              exact add_left_ne y.property hx
            · rw [← hy, hb y.val y.property c] at hx
              exact add_left_ne y.property (add_right_inj a hx)
          · rw [hc z.val z.property] at hz
            exact add_right_ne z.property (add_right_inj a hz)
        · apply (add_spec a (nimAdd b c)).2
          rintro (⟨x, hx⟩ | ⟨z, hz⟩) <;> dsimp only at *
          · rw [← ha x.val x.property b c] at hx
            exact add_left_ne x.property (add_left_inj c hx)
          · rcases add_cover z.property with ⟨y, hy⟩ | ⟨y, hy⟩ <;> dsimp only at hy
            · rw [← hy, ← hb y.val y.property c] at hz
              exact add_right_ne y.property (add_left_inj c hz)
            · rw [← hy, ← hc y.val y.property] at hz
              exact add_right_ne y.property hz

private theorem add_swap (a b c : Ordinal.{u}) :
    nimAdd a (nimAdd b c) = nimAdd b (nimAdd a c) := by
  rw [← add_assoc', add_comm' a b, add_assoc']

private theorem add_cancel (a b : Ordinal.{u}) : nimAdd a (nimAdd a b) = b := by
  rw [← add_assoc', add_self', zero_add']

private noncomputable def mulOption (a b x y : Ordinal.{u}) : Ordinal.{u} :=
  nimAdd (nimAdd (nimMul x b) (nimMul a y)) (nimMul x y)

private def mulOptions (a b : Ordinal.{u}) : Set Ordinal.{u} :=
  Set.range (fun z : Set.Iio a × Set.Iio b => mulOption a b z.1.val z.2.val)

private theorem mul_def (a b : Ordinal.{u}) : nimMul a b = mex (mulOptions a b) := by
  rw [nimMul]
  congr 1
  ext x
  simp only [mulOptions, Set.mem_range, Set.mem_setOf_eq, mulOption]
  constructor
  · rintro ⟨c, d, h⟩
    exact ⟨(c, d), h.symm⟩
  · rintro ⟨⟨c, d⟩, h⟩
    exact ⟨c, d, h.symm⟩

private theorem mul_spec (a b : Ordinal.{u}) : IsLeast (mulOptions a b)ᶜ (nimMul a b) := by
  rw [mul_def]
  unfold mulOptions
  exact mex_spec Ordinal.bddAbove_of_small

private theorem mul_cover {a b x : Ordinal.{u}} (h : x < nimMul a b) :
    x ∈ mulOptions a b :=
  mex_lt_mem ((mul_def a b) ▸ h)

private theorem mul_zero' (a : Ordinal.{u}) : nimMul a 0 = 0 := by
  apply le_antisymm _ zero_le
  apply (mul_spec a 0).2
  rintro ⟨⟨_, y⟩, _⟩
  exact not_lt_zero (show y.val < 0 from y.property)

private theorem zero_mul' (a : Ordinal.{u}) : nimMul 0 a = 0 := by
  apply le_antisymm _ zero_le
  apply (mul_spec 0 a).2
  rintro ⟨⟨x, _⟩, _⟩
  exact not_lt_zero (show x.val < 0 from x.property)

private theorem mul_one' (a : Ordinal.{u}) : nimMul a 1 = a := by
  induction a using WellFoundedLT.induction with
  | ind a ih =>
    have opt (x : Set.Iio a) (y : Set.Iio (1 : Ordinal.{u})) :
        mulOption a 1 x.val y.val = x.val := by
      have hy : y.val = 0 := Ordinal.lt_one_iff_zero.mp y.property
      simp only [mulOption, hy, mul_zero', add_zero', ih x.val x.property]
    apply le_antisymm
    · apply (mul_spec a 1).2
      rintro ⟨⟨x,y⟩, e⟩
      exact (ne_of_lt x.property) ((opt x y).symm.trans e)
    · by_contra hn
      have hlt : nimMul a 1 < a := lt_of_not_ge hn
      exact (mul_spec a 1).1 ⟨(⟨_, hlt⟩, ⟨0, (show (0 : Ordinal.{u}) < 1 from zero_lt_one)⟩), opt ⟨_, hlt⟩ _⟩

private theorem mul_comm' (a b : Ordinal.{u}) : nimMul a b = nimMul b a := by
  induction a using WellFoundedLT.induction generalizing b with
  | ind a ha =>
    induction b using WellFoundedLT.induction with
    | ind b hb =>
      have opt (x : Set.Iio a) (y : Set.Iio b) :
          mulOption a b x.val y.val = mulOption b a y.val x.val := by
        unfold mulOption
        rw [ha x.val x.property b, ha x.val x.property y.val, hb y.val y.property]
        rw [add_comm' (nimMul b x.val)]
      rw [mul_def a b, mul_def b a]
      congr 1
      ext z
      constructor
      · rintro ⟨⟨x,y⟩, he⟩
        exact ⟨(y,x), (opt x y).symm.trans he⟩
      · rintro ⟨⟨y,x⟩, he⟩
        exact ⟨(x,y), (opt x y).trans he⟩

private theorem one_mul' (a : Ordinal.{u}) : nimMul 1 a = a := by
  rw [mul_comm', mul_one']

local instance : Std.Associative (@nimAdd.{u}) := ⟨add_assoc'⟩
local instance : Std.Commutative (@nimAdd.{u}) := ⟨add_comm'⟩

private theorem add_eq_zero_iff (a b : Ordinal.{u}) : nimAdd a b = 0 ↔ a = b := by
  constructor
  · intro h
    exact add_left_inj b (h.trans (add_self' b).symm)
  · rintro rfl
    exact add_self' a

private theorem rect_ne {a b x y : Ordinal.{u}} (hx : x ≠ a) (hy : y ≠ b) :
    mulOption a b x y ≠ nimMul a b := by
  have excl (a b x y : Ordinal.{u}) (hxa : x < a) (hyb : y < b) :
      nimAdd (mulOption a b x y) (nimMul a b) ≠ 0 := by
    intro he
    exact (mul_spec a b).1 ⟨(⟨x, hxa⟩, ⟨y, hyb⟩), (add_eq_zero_iff _ _).1 he⟩
  have swapL (a b x y : Ordinal.{u}) :
      nimAdd (mulOption a b x y) (nimMul a b) =
        nimAdd (mulOption x b a y) (nimMul x b) := by
    unfold mulOption
    ac_rfl
  have swapR (a b x y : Ordinal.{u}) :
      nimAdd (mulOption a b x y) (nimMul a b) =
        nimAdd (mulOption a y x b) (nimMul a y) := by
    unfold mulOption
    ac_rfl
  intro he
  have hz := (add_eq_zero_iff _ _).2 he
  rcases lt_or_gt_of_ne hx with hxa | hax <;> rcases lt_or_gt_of_ne hy with hyb | hby
  · exact excl a b x y hxa hyb hz
  · rw [swapR a b x y] at hz
    exact excl a y x b hxa hby hz
  · rw [swapL a b x y] at hz
    exact excl x b a y hax hyb hz
  · rw [swapL a b x y, swapR x b a y] at hz
    exact excl x y a b hax hby hz

private theorem mul_inj (b : Ordinal.{u}) (hb : b ≠ 0) :
    Function.Injective (fun a : Ordinal.{u} => nimMul a b) := by
  intro a x he
  by_contra hn
  apply rect_ne (Ne.symm hn) (Ne.symm hb)
  simpa only [mulOption, mul_zero', add_zero'] using he.symm

private theorem add_six_cancel (a b c d e : Ordinal.{u}) :
    nimAdd (nimAdd (nimAdd a b) (nimAdd c d)) (nimAdd e d) =
      nimAdd (nimAdd a c) (nimAdd e b) := by
  calc
    _ = nimAdd (nimAdd (nimAdd a c) (nimAdd e b)) (nimAdd d d) := by ac_rfl
    _ = _ := by rw [add_self', add_zero']

private theorem mul_add_right (a b c : Ordinal.{u}) :
    nimMul (nimAdd a b) c = nimAdd (nimMul a c) (nimMul b c) := by
  induction a using WellFoundedLT.induction generalizing b c with
  | ind a ha =>
    induction b using WellFoundedLT.induction generalizing c with
    | ind b hb =>
      induction c using WellFoundedLT.induction with
      | ind c hc =>
        have left (x : Set.Iio a) (y : Set.Iio c) :
            mulOption (nimAdd a b) c (nimAdd x.val b) y.val =
              nimAdd (mulOption a c x.val y.val) (nimMul b c) := by
          unfold mulOption
          rw [ha x.val x.property b c, hc y.val y.property, ha x.val x.property b y.val,
            add_six_cancel]
          ac_rfl
        have right (x : Set.Iio b) (y : Set.Iio c) :
            mulOption (nimAdd a b) c (nimAdd a x.val) y.val =
              nimAdd (nimMul a c) (mulOption b c x.val y.val) := by
          unfold mulOption
          rw [hb x.val x.property c, hc y.val y.property, hb x.val x.property y.val]
          calc
            _ = nimAdd (nimAdd (nimAdd (nimMul x.val c) (nimMul a c))
                (nimAdd (nimMul x.val y.val) (nimMul a y.val)))
                (nimAdd (nimMul b y.val) (nimMul a y.val)) := by ac_rfl
            _ = _ := by rw [add_six_cancel]; ac_rfl
        apply le_antisymm
        · apply (mul_spec (nimAdd a b) c).2
          rintro ⟨⟨x, y⟩, he⟩
          dsimp only at he
          rcases add_cover x.property with ⟨z, hz⟩ | ⟨z, hz⟩ <;> dsimp only at hz
          · rw [← hz, left z y] at he
            exact rect_ne (ne_of_lt z.property) (ne_of_lt y.property)
              (add_left_inj _ he)
          · rw [← hz, right z y] at he
            exact rect_ne (ne_of_lt z.property) (ne_of_lt y.property)
              (add_right_inj _ he)
        · apply (add_spec (nimMul a c) (nimMul b c)).2
          rintro (⟨x, hx⟩ | ⟨x, hx⟩) <;> dsimp only at hx
          · rcases mul_cover x.property with ⟨⟨z,y⟩, hz⟩
            dsimp only at hz
            rw [← hz, ← left z y] at hx
            exact rect_ne (add_left_ne z.property) (ne_of_lt y.property) hx
          · rcases mul_cover x.property with ⟨⟨z,y⟩, hz⟩
            dsimp only at hz
            rw [← hz, ← right z y] at hx
            exact rect_ne (add_right_ne z.property) (ne_of_lt y.property) hx

private theorem mul_add_left (a b c : Ordinal.{u}) :
    nimMul a (nimAdd b c) = nimAdd (nimMul a b) (nimMul a c) := by
  rw [mul_comm' a, mul_add_right, mul_comm' b a, mul_comm' c a]

private theorem mul_assoc' (a b c : Ordinal.{u}) :
    nimMul (nimMul a b) c = nimMul a (nimMul b c) := by
  induction a using WellFoundedLT.induction generalizing b c with
  | ind a ha =>
    induction b using WellFoundedLT.induction generalizing c with
    | ind b hb =>
      induction c using WellFoundedLT.induction with
      | ind c hc =>
        have cube (x : Set.Iio a) (y : Set.Iio b) (z : Set.Iio c) :
            mulOption (nimMul a b) c (mulOption a b x.val y.val) z.val =
              mulOption a (nimMul b c) x.val (mulOption b c y.val z.val) := by
          simp only [mulOption, mul_add_left, mul_add_right, ha x.val x.property,
            hb y.val y.property, hc z.val z.property]
          ac_rfl
        apply le_antisymm
        · apply (mul_spec (nimMul a b) c).2
          rintro ⟨⟨p, z⟩, h⟩
          dsimp only at h
          rcases mul_cover p.property with ⟨⟨x,y⟩, he⟩
          dsimp only at he
          rw [← he, cube x y z] at h
          exact rect_ne (ne_of_lt x.property)
            (rect_ne (ne_of_lt y.property) (ne_of_lt z.property)) h
        · apply (mul_spec a (nimMul b c)).2
          rintro ⟨⟨x, p⟩, h⟩
          dsimp only at h
          rcases mul_cover p.property with ⟨⟨y,z⟩, he⟩
          dsimp only at he
          rw [← he, ← cube x y z] at h
          exact rect_ne (rect_ne (ne_of_lt x.property) (ne_of_lt y.property))
            (ne_of_lt z.property) h

private theorem first_nonunit {D : Ordinal.{u}}
    (hD : ¬ ∀ a < D, a ≠ 0 → HasNimInverseBelow D a) :
    ∃ a < D, a ≠ 0 ∧ ¬ HasNimInverseBelow D a ∧
      ∀ b < a, b ≠ 0 → HasNimInverseBelow D b := by
  classical
  push_neg at hD
  let S : Set Ordinal.{u} := {a | a < D ∧ a ≠ 0 ∧ ¬ HasNimInverseBelow D a}
  have hn : S.Nonempty := hD
  have hm := csInf_mem hn
  refine ⟨sInf S, hm.1, hm.2.1, hm.2.2, ?_⟩
  intro b hb hb0
  by_contra hbi
  exact (not_le_of_gt hb) (csInf_le (OrderBot.bddBelow _)
    (show b ∈ S from ⟨hb.trans hm.1, hb0, hbi⟩))

private theorem mul_first_nonunit {D a : Ordinal.{u}}
    (hD : IsNimSubring D) (haD : a < D) (ha : a ≠ 0) (hna : ¬ HasNimInverseBelow D a)
    (hprev : ∀ b < a, b ≠ 0 → HasNimInverseBelow D b) :
    nimMul D a = 1 := by
  have hD0 := hD.1.1
  have opt (x y : Ordinal.{u}) :
      mulOption D a x y = nimAdd (nimMul D y) (nimMul x (nimAdd a y)) := by
    rw [mul_add_left]
    unfold mulOption
    ac_rfl
  apply le_antisymm
  · apply (mul_spec D a).2
    rintro ⟨⟨x,y⟩, he⟩
    dsimp only at he
    rw [opt] at he
    by_cases hy : y.val = 0
    · rw [hy, mul_zero', zero_add', add_zero', mul_comm'] at he
      exact hna ⟨x.val, x.property, he⟩
    · obtain ⟨z, hz, hz1⟩ := hprev y.val y.property hy
      have ht := hD.2.2 x.val x.property _ (hD.1.2 a haD y.val (y.property.trans haD))
      have he' : nimMul D y.val = nimAdd 1 (nimMul x.val (nimAdd a y.val)) := by
        rw [← he, add_assoc', add_self', add_zero']
      have hlt := hD.2.2 _ (hD.1.2 _ hD.2.1 _ ht) z hz
      rw [← he', mul_assoc', hz1, mul_one'] at hlt
      exact (lt_irrefl D) hlt
  · by_contra hn
    have he := Order.lt_one_iff.mp (lt_of_not_ge hn)
    exact (mul_spec D a).1 ⟨(⟨0,hD0⟩, ⟨0,pos_iff_ne_zero.mpr ha⟩),
      by simpa only [mulOption, mul_zero', zero_mul', add_zero'] using he.symm⟩

private theorem pair_lt {D q r x y : Ordinal.{u}}
    (hD : 0 < D) (hx : x < D) (hy : y < D) :
    D * q + x < D * r + y ↔ q < r ∨ q = r ∧ x < y := by
  have lower (q r x y : Ordinal.{u}) (hq : q < r) (hx : x < D) :
      D * q + x < D * r + y := by
    calc
      _ < D * q + D := add_lt_add_right hx _
      _ = D * (q + 1) := by rw [mul_add, mul_one]
      _ ≤ D * r := mul_le_mul_right (Order.add_one_le_iff.mpr hq) _
      _ ≤ _ := le_add_right le_rfl
  rcases lt_trichotomy q r with hl | rfl | hg
  · exact iff_of_true (lower q r x y hl hx) (Or.inl hl)
  · simp only [lt_irrefl, false_or, true_and, add_lt_add_iff_left]
  · exact iff_of_false (not_lt_of_gt (lower r q y x hg hy))
      (fun h => h.elim (not_lt_of_gt hg) (fun e => (ne_of_gt hg) e.1))

private theorem block_translate {D : Ordinal.{u}} (hD : IsNimAddSubgroup D)
    (q x y : Ordinal.{u}) (hx : x < D) (hy : y < D) :
    nimAdd (D * q + x) y = D * q + nimAdd x y := by
  induction q using WellFoundedLT.induction generalizing x y with
  | ind q hq =>
    induction x using WellFoundedLT.induction generalizing y with
    | ind x hp =>
      induction y using WellFoundedLT.induction with
      | ind y hr =>
        have hn := hD.2 x hx y hy
        apply le_antisymm
        · apply (add_spec (D * q + x) y).2
          rintro (⟨a, he⟩ | ⟨b, he⟩) <;> dsimp only at he
          · let r := a.val / D
            let z := a.val % D
            have hz : z < D := Ordinal.mod_lt _ hD.1.ne'
            have ha : D * r + z = a.val := Ordinal.div_add_mod _ _
            have hal : D * r + z < D * q + x := ha ▸ a.property
            rcases (pair_lt hD.1 hz hx).mp hal with hl | ⟨er, el⟩
            · rw [← ha, hq r hl z y hz hy] at he
              exact (ne_of_lt ((pair_lt hD.1 (hD.2 z hz y hy) hn).2 (Or.inl hl))) he
            · rw [← ha, er, hp z el y hz hy] at he
              exact add_left_ne el ((add_right_injective _) he)
          · rw [hr b.val b.property (b.property.trans hy)] at he
            exact add_right_ne b.property ((add_right_injective _) he)
        · by_contra h
          let a := nimAdd (D * q + x) y
          let r := a / D
          let z := a % D
          have hz : z < D := Ordinal.mod_lt _ hD.1.ne'
          have ha : D * r + z = a := Ordinal.div_add_mod _ _
          have hal : D * r + z < D * q + nimAdd x y := ha ▸ lt_of_not_ge h
          apply (add_spec (D * q + x) y).1
          rcases (pair_lt hD.1 hz hn).mp hal with hl | ⟨er, el⟩
          · have hd := hD.2 y hy z hz
            have hh := (pair_lt hD.1 hd hx).2 (Or.inl hl)
            refine Or.inl ⟨⟨D * r + nimAdd y z, hh⟩, ?_⟩
            change nimAdd (D * r + nimAdd y z) y = a
            rw [hq r hl _ y hd hy, add_comm' (nimAdd y z) y, add_cancel, ha]
          · rcases add_cover el with ⟨p, he⟩ | ⟨p, he⟩ <;> dsimp only at he
            · have hd := p.property.trans hx
              have hh : D * q + p.val < D * q + x := (pair_lt hD.1 hd hx).2 (Or.inr ⟨rfl, p.property⟩)
              refine Or.inl ⟨⟨D * q + p.val, hh⟩, ?_⟩
              change nimAdd (D * q + p.val) y = a
              rw [hp p.val p.property y hd hy, he, ← er, ha]
            · refine Or.inr ⟨p, ?_⟩
              change nimAdd (D * q + x) p.val = a
              rw [hr p.val p.property (p.property.trans hy), he, ← er, ha]

private theorem block_add {D : Ordinal.{u}} (hD : IsNimAddSubgroup D)
    (q : Ordinal.{u}) {x : Ordinal.{u}} (hx : x < D) :
    nimAdd (D * q) x = D * q + x := by
  simpa only [add_zero, zero_add'] using
    block_translate hD q 0 x hD.1 hx

private theorem mul_option_alt (a b x y : Ordinal.{u}) :
    mulOption a b x y = nimAdd (nimMul a y) (nimMul x (nimAdd b y)) := by
  rw [mul_add_left]
  unfold mulOption
  ac_rfl

private theorem mul_digit {D G : Ordinal.{u}} (hD : IsNimAddSubgroup D)
    (hG : IsNimAddSubgroup G)
    (surj : ∀ b < G, b ≠ 0 →
      (∀ x < D, nimMul x b < D) ∧ (∀ z < D, ∃ x < D, nimMul x b = z))
    (b : Ordinal.{u}) (hb : b < G) :
    nimMul D b = D * b := by
  induction b using WellFoundedLT.induction with
  | ind b ih =>
    have option_val (y : Ordinal.{u}) (hy : y < b) (x : Ordinal.{u}) (hx : x < D) :
        mulOption D b x y = D * y + nimMul x (nimAdd b y) := by
      rw [mul_option_alt, ih y hy (hy.trans hb), block_add hD]
      exact (surj _ (hG.2 b hb y (hy.trans hb))
        (mt (add_eq_zero_iff b y).1 (ne_of_gt hy))).1 _ hx
    apply le_antisymm
    · apply (mul_spec D b).2
      rintro ⟨⟨x,y⟩, he⟩
      dsimp only at he
      rw [option_val y.val y.property x.val x.property] at he
      have hh := (surj _ (hG.2 b hb y.val (y.property.trans hb))
        (mt (add_eq_zero_iff b y.val).1 (ne_of_gt y.property))).1 _ x.property
      have hl := (pair_lt hD.1 hh hD.1).2 (Or.inl y.property)
      exact (ne_of_lt (by simpa only [add_zero] using hl)) he
    · by_contra h
      let z := nimMul D b
      let y := z / D
      let r := z % D
      have hr : r < D := Ordinal.mod_lt _ hD.1.ne'
      have hz : D * y + r = z := Ordinal.div_add_mod _ _
      have hyb : D * y + r < D * b + 0 := by
        rw [hz, add_zero]
        exact lt_of_not_ge h
      have hy : y < b := ((pair_lt hD.1 hr hD.1).1 hyb).resolve_right
        (fun e => not_lt_zero e.2)
      obtain ⟨x, hx, he⟩ := (surj _ (hG.2 b hb y (hy.trans hb))
        (mt (add_eq_zero_iff b y).1 (ne_of_gt hy))).2 r hr
      exact (mul_spec D b).1 ⟨(⟨x,hx⟩,⟨y,hy⟩),
        (option_val y hy x hx).trans (he ▸ hz)⟩

private def stageBound (D G : Ordinal.{u}) (n : ℕ) : Ordinal.{u} := D * G ^ n

private theorem stage_succ (D G : Ordinal.{u}) (n : ℕ) :
    stageBound D G (n + 1) = stageBound D G n * G := by
  simp only [stageBound, pow_succ, mul_assoc]

private theorem shift_mem {D X A B : Ordinal.{u}} (hA : IsNimAddSubgroup A)
    (hs : ∀ y, y < B ↔ ∃ z < A, nimMul X z = y)
    (hstable : ∀ r < D, ∀ z < A, nimMul r z < A) :
    IsNimAddSubgroup B ∧ ∀ r < D, ∀ y < B, nimMul r y < B := by
  constructor
  · constructor
    · exact (hs 0).2 ⟨0, hA.1, mul_zero' _⟩
    · intro y hy z hz
      obtain ⟨p, hp, rfl⟩ := (hs y).1 hy
      obtain ⟨q, hq, rfl⟩ := (hs z).1 hz
      exact (hs _).2 ⟨nimAdd p q, hA.2 p hp q hq, mul_add_left _ _ _⟩
  · intro r hr y hy
    obtain ⟨p, hp, rfl⟩ := (hs y).1 hy
    exact (hs _).2 ⟨nimMul r p, hstable r hr p hp, by
      rw [← mul_assoc', mul_comm' X r, mul_assoc']⟩

private theorem stage_digit {D G A : Ordinal.{u}}
    (hG : IsNimAddSubgroup G) (hi : ∀ b < G, b ≠ 0 → HasNimInverseBelow D b)
    (hGD : G ≤ D) (hA : IsNimAddSubgroup A)
    (hstable : ∀ r < D, ∀ z < A, nimMul r z < A) (b : Ordinal.{u}) (hb : b < G) :
    nimMul A b = A * b := by
  apply mul_digit hA hG _ b hb
  intro y hy h0
  obtain ⟨z, hz, hz1⟩ := hi y hy h0
  constructor
  · intro x hx
    simpa only [mul_comm' x] using hstable y (hy.trans_le hGD) x hx
  · intro w hw
    exact ⟨nimMul w z, by simpa only [mul_comm' w] using hstable z hz w hw, by
      rw [mul_assoc', mul_comm' z y, hz1, mul_one']⟩

private theorem stage_image {D G C A B : Ordinal.{u}}
    (hC : IsNimAddSubgroup C) (hA : IsNimAddSubgroup A) (hG : 0 < G)
    (ha : A = C * G) (hb : B = A * G)
    (hshift : ∀ z, z < A ↔ ∃ p < C, nimMul D p = z)
    (hbase : nimMul D C = A)
    (hlow : ∀ g < G, nimMul C g = C * g)
    (hhigh : ∀ g < G, nimMul A g = A * g) :
    ∀ y, y < B ↔ ∃ z < A, nimMul D z = y := by
  have shift (g p : Ordinal.{u}) (hg : g < G) (hp : p < C) :
      nimMul D (C * g + p) = A * g + nimMul D p := by
    rw [← block_add hC g hp, mul_add_left, ← hlow g hg,
      ← mul_assoc', hbase, hhigh g hg, block_add hA]
    exact (hshift _).2 ⟨p, hp, rfl⟩
  intro y
  constructor
  · intro hy
    let g := y / A
    let p := y % A
    have hp := Ordinal.mod_lt y hA.1.ne'
    have he : A * g + p = y := Ordinal.div_add_mod _ _
    have hg : g < G := by
      have h := (pair_lt hA.1 hp hA.1).1 (show A * g + p < A * G + 0 from by
        rw [he, add_zero, ← hb]
        exact hy)
      exact h.resolve_right (fun e => not_lt_zero e.2)
    obtain ⟨q, hq, hqeq⟩ := (hshift p).1 hp
    refine ⟨C * g + q, ?_, ?_⟩
    · rw [ha, ← add_zero (C * G)]
      exact (pair_lt hC.1 hq hC.1).2 (Or.inl hg)
    · rw [shift g q hg hq, hqeq, he]
  · rintro ⟨z,hz,rfl⟩
    let g := z / C
    let p := z % C
    have hp := Ordinal.mod_lt z hC.1.ne'
    have he : C * g + p = z := Ordinal.div_add_mod _ _
    have hg : g < G := by
      have h := (pair_lt hC.1 hp hC.1).1 (show C * g + p < C * G + 0 from by
        rw [he, add_zero, ← ha]
        exact hz)
      exact h.resolve_right (fun e => not_lt_zero e.2)
    rw [← he, shift g p hg hp, hb, ← add_zero (A * G)]
    exact (pair_lt hA.1 ((hshift _).2 ⟨p,hp,rfl⟩) hA.1).2 (Or.inl hg)

private theorem stage_power {D A B : Ordinal.{u}} (hD : 0 < D)
    (hB : IsNimAddSubgroup B) (hAB : A ≤ B)
    (hshift : ∀ z, z < B ↔ ∃ p < A, nimMul D p = z)
    (hstable : ∀ r < D, ∀ z < B, nimMul r z < B)
    (hpure : ∀ r < D, nimMul r A < B) :
    nimMul D A = B := by
  apply le_antisymm
  · apply (mul_spec D A).2
    rintro ⟨⟨r,p⟩, he⟩
    change mulOption D A r.val p.val = B at he
    exact (ne_of_lt (hB.2 _
      (hB.2 _ (hpure r.val r.property) _
        ((hshift _).2 ⟨p.val,p.property,rfl⟩)) _
      (hstable r.val r.property p.val (p.property.trans_le hAB)))) he
  · by_contra hn
    obtain ⟨p,hp,he⟩ := (hshift _).1 (lt_of_not_ge hn)
    exact (mul_spec D A).1 ⟨(⟨0,hD⟩,⟨p,hp⟩), by
      simpa only [mulOption, zero_mul', zero_add', add_zero'] using he⟩

private theorem stage_eval {D G a : Ordinal.{u}}
    (hD : IsNimSubring D) (hG : IsNimAddSubgroup G)
    (hGD : G ≤ D) (hG1 : 1 ≤ G)
    (hi : ∀ b < G, b ≠ 0 → HasNimInverseBelow D b)
    (haD : a < D) (ha : nimMul D a = 1)
    (coeff : ∀ r < D, ∃ g < G, ∃ q < D, r = nimAdd g (nimMul a q))
    (n : ℕ) :
    IsNimAddSubgroup (stageBound D G n) ∧
    (∀ r < D, ∀ z < stageBound D G n, nimMul r z < stageBound D G n) ∧
    (∀ b < G, nimMul (stageBound D G n) b = stageBound D G n * b) ∧
    nimPow D (n + 1) = stageBound D G n ∧
    (∀ z, z < stageBound D G (n + 1) ↔ ∃ p < stageBound D G n, nimMul D p = z) ∧
    (∀ r < D, nimMul r (stageBound D G n) < stageBound D G (n + 1)) := by
  induction n with
  | zero =>
    simp only [stageBound, pow_zero, mul_one, Nat.zero_add, pow_one]
    have digit := stage_digit hG hi hGD hD.1 hD.2.2
    have shift : ∀ z, z < D * G ↔ ∃ p < D, nimMul D p = z := by
      have decode (g q : Ordinal.{u}) (hg : g < G) (hq : q < D) :
          nimMul D (nimAdd g (nimMul a q)) = D * g + q := by
        rw [mul_add_left, ← mul_assoc', ha, one_mul', digit g hg, block_add hD.1 g hq]
      intro z
      constructor
      · intro hz
        let g := z / D
        let q := z % D
        have hq : q < D := Ordinal.mod_lt _ hD.1.1.ne'
        have he : D * g + q = z := Ordinal.div_add_mod _ _
        have hg : g < G := by
          have ht := (pair_lt hD.1.1 hq hD.1.1).1
            (show D * g + q < D * G + 0 from by rw [he, add_zero]; exact hz)
          exact ht.resolve_right (fun e => not_lt_zero e.2)
        exact ⟨_, hD.1.2 g (hg.trans_le hGD) _ (hD.2.2 a haD q hq),
          (decode g q hg hq).trans he⟩
      · rintro ⟨p,hp,rfl⟩
        obtain ⟨g,hg,q,hq,hp'⟩ := coeff p hp
        rw [hp', decode g q hg hq, ← add_zero (D * G)]
        exact (pair_lt hD.1.1 hq hD.1.1).2 (Or.inl hg)
    exact ⟨hD.1, hD.2.2, digit, one_mul' D, shift, fun r hr => by
      rw [mul_comm' r]
      exact (shift _).2 ⟨r,hr,rfl⟩⟩
  | succ n ih =>
    obtain ⟨hA,stable,digit,power,shift,pure⟩ := ih
    obtain ⟨hB,stable'⟩ := shift_mem hA shift stable
    have digit' := stage_digit hG hi hGD hB stable'
    have leAB : stageBound D G n ≤ stageBound D G (n + 1) := by
      rw [stage_succ]
      simpa only [mul_one] using (mul_le_mul_right hG1 (stageBound D G n))
    have next := stage_power hD.1.1 hB leAB shift stable' pure
    have shift' := stage_image hA hB hG.1 (stage_succ D G n)
      (stage_succ D G (n + 1)) shift next digit digit'
    refine ⟨hB,stable',digit',?_,shift',?_⟩
    · rw [nimPow, power, mul_comm', next]
    · intro r hr
      rw [← next, ← mul_assoc', mul_comm' r D, mul_assoc']
      exact (shift' _).2 ⟨_, pure r hr, rfl⟩

private theorem stage_digits {D G a : Ordinal.{u}}
    (hD : IsNimSubring D) (hG : IsNimAddSubgroup G)
    (hGD : G ≤ D) (hG1 : 1 ≤ G)
    (hi : ∀ b < G, b ≠ 0 → HasNimInverseBelow D b)
    (haD : a < D) (ha : nimMul D a = 1)
    (coeff : ∀ r < D, ∃ g < G, ∃ q < D, r = nimAdd g (nimMul a q))
    (n : ℕ) (γ : Fin n → Ordinal.{u}) (hγ : ∀ i, γ i < G) (δ : Ordinal.{u})
    (hδ : δ < D) :
    (nimAdd
      ((List.ofFn fun i : Fin n => nimMul (nimPow D (i.rev.val + 1)) (γ i.rev)).foldr
        nimAdd 0) δ =
      D * (List.ofFn fun i : Fin n => G ^ i.rev.val * γ i.rev).sum + δ) ∧
    (nimAdd
      ((List.ofFn fun i : Fin n => nimMul (nimPow D (i.rev.val + 1)) (γ i.rev)).foldr
        nimAdd 0) δ < stageBound D G n) := by
  induction n with
  | zero =>
    simpa only [List.ofFn_zero, List.foldr_nil, List.sum_nil, zero_add', mul_zero,
      zero_add, stageBound, pow_zero, mul_one] using And.intro (rfl : δ = δ) hδ
  | succ n ih =>
    obtain ⟨hA, _, digit, power, _, _⟩ := stage_eval hD hG hGD hG1 hi haD ha coeff n
    let γ' : Fin n → Ordinal.{u} := fun i => γ i.castSucc
    have hγ' (i : Fin n) : γ' i < G := hγ i.castSucc
    obtain ⟨ht, hlt⟩ := ih γ' hγ'
    let q := (List.ofFn fun i : Fin n => G ^ i.rev.val * γ' i.rev).sum
    let tail := (List.ofFn fun i : Fin n =>
      nimMul (nimPow D (i.rev.val + 1)) (γ' i.rev)).foldr nimAdd 0
    change nimAdd tail δ = D * q + δ at ht
    change nimAdd tail δ < stageBound D G n at hlt
    simp only [List.ofFn_succ, List.foldr_cons, List.sum_cons, Fin.rev_zero,
      Fin.val_last, Fin.rev_succ, add_assoc']
    change (nimAdd (nimMul (nimPow D (n + 1)) (γ (Fin.last n))) (nimAdd tail δ) =
        D * (G ^ n * γ (Fin.last n) + q) + δ) ∧
      (nimAdd (nimMul (nimPow D (n + 1)) (γ (Fin.last n))) (nimAdd tail δ) <
        stageBound D G (n + 1))
    rw [power, digit _ (hγ _), block_add hA _ hlt]
    constructor
    · rw [ht, mul_add, add_assoc, stageBound, mul_assoc]
    · rw [stage_succ, ← add_zero (stageBound D G n * G)]
      exact (pair_lt hA.1 hlt hA.1).2 (Or.inl (hγ _))

private theorem double_repr {G : Ordinal.{u}} (hG : IsNimAddSubgroup G)
    (a : Ordinal.{u}) :
    a < G + G ↔ ∃ b < G, a = b ∨ a = nimAdd G b := by
  have ord (b : Ordinal.{u}) (hb : b < G) : nimAdd G b = G + b := by
    simpa only [mul_one] using block_add hG 1 hb
  constructor
  · intro ha
    rcases lt_or_ge a G with h | h
    · exact ⟨a,h,Or.inl rfl⟩
    · have he := Ordinal.add_sub_cancel_of_le h
      have hl : a - G < G := by
        apply (add_lt_add_iff_left G).1
        rwa [he]
      exact ⟨a-G,hl,Or.inr ((ord _ hl).trans he).symm⟩
  · rintro ⟨b,hb,rfl | rfl⟩
    · exact hb.trans_le (le_add_right (le_rfl : G ≤ G))
    · rw [ord b hb]
      exact add_lt_add_right hb _

private theorem double_group {G : Ordinal.{u}} (hG : IsNimAddSubgroup G) :
    IsNimAddSubgroup (G + G) := by
  refine ⟨hG.1.trans_le (le_add_right (le_rfl : G ≤ G)), ?_⟩
  intro x hx y hy
  obtain ⟨a,ha,hxa⟩ := (double_repr hG x).1 hx
  obtain ⟨b,hb,hyb⟩ := (double_repr hG y).1 hy
  apply (double_repr hG _).2
  refine ⟨_,hG.2 a ha b hb,?_⟩
  rcases hxa with hxa | hxa <;> rw [hxa] <;>
    rcases hyb with hyb | hyb <;> rw [hyb]
  · exact Or.inl rfl
  · exact Or.inr (by ac_rfl)
  · exact Or.inr (by ac_rfl)
  · apply Or.inl
    calc
      _ = nimAdd (nimAdd G G) (nimAdd a b) := by ac_rfl
      _ = _ := by rw [add_self',zero_add']

private theorem segment_first_nonunit {D G a : Ordinal.{u}} (hG : IsLargestInvertibleSegment D G)
    (ha : a ≠ 0) (hna : ¬ HasNimInverseBelow D a)
    (hprev : ∀ b < a, b ≠ 0 → HasNimInverseBelow D b) :
    G ≤ a ∧ a < G + G := by
  refine ⟨le_of_not_gt (fun h => hna (hG.1.2 _ h ha)), ?_⟩
  by_contra hn
  have hh : G + G ≤ G :=
    hG.2 ⟨double_group hG.1.1, fun b hb h0 => hprev b (hb.trans_le (le_of_not_gt hn)) h0⟩
  exact (not_le_of_gt (show G < G + G from by
    simpa only [add_zero] using add_lt_add_right hG.1.1.1 G)) hh

private theorem first_missing_ring {S : Set Ordinal.{u}} {e : Ordinal.{u}}
    (hm : IsLeast Sᶜ e) (h0 : 0 ∈ S) (h1 : 1 ∈ S)
    (hadd : ∀ x ∈ S, ∀ y ∈ S, nimAdd x y ∈ S)
    (hmul : ∀ x ∈ S, ∀ y ∈ S, nimMul x y ∈ S) :
    IsNimSubring e := by
  have below {b : Ordinal.{u}} (h : b < e) : b ∈ S := by
    by_contra hn
    exact (not_le_of_gt h) (hm.2 hn)
  have one : 1 < e := by
    by_contra hn
    have he := Order.lt_one_iff (x := e)
    rcases lt_or_eq_of_le (le_of_not_gt hn) with hl | rfl
    · exact hm.1 (by rwa [he.mp hl])
    · exact hm.1 h1
  refine ⟨⟨zero_lt_one.trans one, ?_⟩, one, ?_⟩
  · intro x hx y hy
    have hn := hadd _ (below hx) _ (below hy)
    refine lt_of_le_of_ne ((add_spec x y).2 ?_) (fun he => hm.1 (he ▸ hn))
    rintro (⟨p,hp⟩ | ⟨q,hq⟩)
    · exact hm.1 (hp ▸ hadd _ (below (p.property.trans hx)) _ (below hy))
    · exact hm.1 (hq ▸ hadd _ (below hx) _ (below (q.property.trans hy)))
  · intro x hx y hy
    have hn := hmul _ (below hx) _ (below hy)
    refine lt_of_le_of_ne ((mul_spec x y).2 ?_) (fun he => hm.1 (he ▸ hn))
    rintro ⟨⟨p,q⟩,hp⟩
    exact hm.1 (hp ▸ hadd _
      (hadd _ (hmul _ (below (p.property.trans hx)) _ (below hy)) _
        (hmul _ (below hx) _ (below (q.property.trans hy)))) _
      (hmul _ (below (p.property.trans hx)) _ (below (q.property.trans hy))))

private structure NimOrdinal where
  val : Ordinal.{u}

private instance : Zero NimOrdinal.{u} := ⟨⟨0⟩⟩
private noncomputable instance : Add NimOrdinal.{u} := ⟨fun a b => ⟨nimAdd a.val b.val⟩⟩
private instance : Neg NimOrdinal.{u} := ⟨id⟩

private noncomputable instance : CommRing NimOrdinal.{u} where
  one := ⟨1⟩
  mul a b := ⟨nimMul a.val b.val⟩
  add_assoc a b c := congrArg NimOrdinal.mk (add_assoc' a.val b.val c.val)
  zero_add a := congrArg NimOrdinal.mk (zero_add' a.val)
  add_zero a := congrArg NimOrdinal.mk (add_zero' a.val)
  add_comm a b := congrArg NimOrdinal.mk (add_comm' a.val b.val)
  neg_add_cancel a := congrArg NimOrdinal.mk (add_self' a.val)
  mul_assoc a b c := congrArg NimOrdinal.mk (mul_assoc' a.val b.val c.val)
  one_mul a := congrArg NimOrdinal.mk (one_mul' a.val)
  mul_one a := congrArg NimOrdinal.mk (mul_one' a.val)
  mul_comm a b := congrArg NimOrdinal.mk (mul_comm' a.val b.val)
  zero_mul a := congrArg NimOrdinal.mk (zero_mul' a.val)
  mul_zero a := congrArg NimOrdinal.mk (mul_zero' a.val)
  left_distrib a b c := congrArg NimOrdinal.mk (mul_add_left a.val b.val c.val)
  right_distrib a b c := congrArg NimOrdinal.mk (mul_add_right a.val b.val c.val)
  nsmul := nsmulRec
  zsmul := zsmulRec

private theorem coeff_of_field {D G a : Ordinal.{u}}
    (hD : IsNimSubring D) (hG : IsLargestInvertibleSegment D G)
    (hGr : IsNimSubring G) (hGi : ∀ b < G, b ≠ 0 → HasNimInverseBelow G b)
    (haD : a < D) (ha : a ≠ 0) (hna : ¬ HasNimInverseBelow D a)
    (hprev : ∀ b < a, b ≠ 0 → HasNimInverseBelow D b) :
    ∀ r < D, ∃ g < G, ∃ q < D, r = nimAdd g (nimMul a q) := by
  classical
  obtain ⟨hGa,ha2⟩ := segment_first_nonunit hG ha hna hprev
  have hGD := hGa.trans_lt haD
  let S : Set Ordinal.{u} := {r | ∃ g < G, ∃ q < D, r = nimAdd g (nimMul a q)}
  have incl (g : Ordinal.{u}) (hg : g < G) : g ∈ S :=
    ⟨g,hg,0,hD.1.1,by rw [mul_zero',add_zero']⟩
  have hadd : ∀ x ∈ S, ∀ y ∈ S, nimAdd x y ∈ S := by
    rintro x ⟨g,hg,p,hp,rfl⟩ y ⟨h,hh,q,hq,rfl⟩
    refine ⟨nimAdd g h,hGr.1.2 g hg h hh,nimAdd p q,hD.1.2 p hp q hq,?_⟩
    rw [mul_add_left]
    ac_rfl
  have hmul : ∀ x ∈ S, ∀ y ∈ S, nimMul x y ∈ S := by
    rintro x ⟨g,hg,p,hp,rfl⟩ y ⟨h,hh,q,hq,rfl⟩
    have hgD := hg.trans hGD
    have hhD := hh.trans hGD
    refine ⟨nimMul g h,hGr.2.2 g hg h hh,
      nimAdd (nimAdd (nimMul g q) (nimMul p h)) (nimMul a (nimMul p q)), ?_, ?_⟩
    · exact hD.1.2 _
        (hD.1.2 _ (hD.2.2 _ hgD _ hq) _ (hD.2.2 _ hp _ hhD)) _
        (hD.2.2 _ haD _ (hD.2.2 _ hp _ hq))
    · exact congrArg NimOrdinal.val (show
          (⟨g⟩ + (⟨a⟩ * ⟨p⟩) : NimOrdinal) * (⟨h⟩ + ⟨a⟩ * ⟨q⟩) =
            ⟨g⟩ * ⟨h⟩ + ⟨a⟩ * ((⟨g⟩ * ⟨q⟩ + ⟨p⟩ * ⟨h⟩) + ⟨a⟩ * (⟨p⟩ * ⟨q⟩)) by ring)
  have hSinv (b : Ordinal.{u}) (hb : b < a) (hb0 : b ≠ 0)
      (w : Ordinal.{u}) (hw : w < D) (hei : nimMul b w = 1) : w ∈ S := by
    by_cases h : b < G
    · obtain ⟨v,hv,hv1⟩ := hGi b h hb0
      have : w = v := mul_inj b hb0 (by
        change nimMul w b = nimMul v b
        rwa [mul_comm' w b, mul_comm' v b, hv1])
      exact this ▸ incl v hv
    · obtain ⟨p,hp,hep⟩ := (double_repr hG.1.1 a).1 ha2
      have hap : a = nimAdd G p := hep.resolve_left (fun e => (not_lt_of_ge hGa) (e ▸ hp))
      obtain ⟨q,hq,heq⟩ := (double_repr hG.1.1 b).1 (hb.trans ha2)
      have hbq : b = nimAdd G q := heq.resolve_left fun e => h (e ▸ hq)
      let c := nimAdd a b
      have hc : c < G := by
        have he : c = nimAdd p q := by
          unfold c
          rw [hap,hbq]
          calc
            _ = nimAdd (nimAdd G G) (nimAdd p q) := by ac_rfl
            _ = _ := by rw [add_self',zero_add']
        rw [he]
        exact hGr.1.2 p hp q hq
      have hc0 : c ≠ 0 := mt (add_eq_zero_iff a b).1 (ne_of_gt hb)
      obtain ⟨v,hv,hv1⟩ := hGi c hc hc0
      refine ⟨v,hv,nimMul w v,hD.2.2 w hw v (hv.trans hGD),?_⟩
      have ha' : a = nimAdd b c := by
        unfold c
        rw [add_comm' a b, add_cancel]
      have hh : nimMul a (nimMul w v) = nimAdd v w := by
        rw [ha', ← mul_assoc', mul_add_right, hei, mul_add_right, one_mul',
          mul_comm' c w, mul_assoc', hv1, mul_one']
      rw [hh,add_cancel]
  intro r hr
  change r ∈ S
  by_contra hn
  let e := mex S
  have hm : IsLeast Sᶜ e := ⟨csInf_mem ⟨r,hn⟩, fun _ hx => csInf_le (OrderBot.bddBelow _) hx⟩
  have heD : e < D := (hm.2 hn).trans_lt hr
  have heRing := first_missing_ring hm (incl 0 hGr.1.1) (incl 1 hGr.2.1) hadd hmul
  have heField : ∀ b < e, b ≠ 0 → HasNimInverseBelow e b := by
    by_contra hh
    obtain ⟨b,hbe,hb0,hnb,hprevb⟩ := first_nonunit hh
    have hbInv : nimMul e b = 1 := mul_first_nonunit heRing hbe hb0 hnb hprevb
    have hc : b < a := by
      by_contra hn'
      have hab : a ≤ b := le_of_not_gt hn'
      rcases lt_or_eq_of_le hab with hl | he
      · obtain ⟨v,hv,hv1⟩ := hprevb a hl ha
        exact hna ⟨v,hv.trans heD,hv1⟩
      · exact hna ⟨e,heD,(mul_comm' a e).trans (he.symm ▸ hbInv)⟩
    have heS := hSinv b hc hb0 e heD ((mul_comm' b e).trans hbInv)
    exact hm.1 heS
  have ha_lt : a < e := by
    by_contra hn'
    have hg : G ≤ e := le_of_not_gt fun hl => hm.1 (incl _ hl)
    have eh : e < G + G := (le_of_not_gt hn').trans_lt ha2
    obtain ⟨p,hp,et⟩ := (double_repr hG.1.1 e).1 eh
    obtain ⟨q,hq,hAt⟩ := (double_repr hG.1.1 a).1 ha2
    have ep : e = nimAdd G p := et.resolve_left (fun h => (not_lt_of_ge hg) (h ▸ hp))
    have aq : a = nimAdd G q := hAt.resolve_left (fun h => (not_lt_of_ge hGa) (h ▸ hq))
    have heq : e = nimAdd (nimAdd p q) (nimMul a 1) := by
      rw [ep,mul_one',aq]
      calc
        nimAdd G p = nimAdd (nimAdd G p) (nimAdd q q) := by rw [add_self',add_zero']
        _ = _ := by ac_rfl
    exact hm.1 ⟨_,hGr.1.2 p hp q hq,1,hD.2.1,heq⟩
  obtain ⟨w,hw,hei⟩ := heField a ha_lt ha
  exact hna ⟨w,hw.trans heD,hei⟩

private def NimFieldSegment (K : Ordinal.{u}) : Prop :=
  IsNimSubring K ∧ ∀ b < K, b ≠ 0 → HasNimInverseBelow K b

private theorem two_field : NimFieldSegment (1 + 1 : Ordinal.{u}) := by
  have one : (1 : Ordinal.{u}) < 1 + 1 := lt_add_one _
  have zero := (zero_lt_one : (0 : Ordinal.{u}) < 1).trans one
  have elem (x : Ordinal.{u}) (hx : x < 1 + 1) : x = 0 ∨ x = 1 := by
    rcases lt_or_eq_of_le (Order.lt_add_one_iff.mp hx) with hl | he
    · exact Or.inl (Order.lt_one_iff.mp hl)
    · exact Or.inr he
  refine ⟨⟨⟨zero,?_⟩,one,?_⟩,?_⟩
  · intro a ha b hb
    rcases elem a ha with rfl | rfl <;> rcases elem b hb with rfl | rfl <;>
      simp only [zero_add',add_zero',add_self'] <;> assumption
  · intro a ha b hb
    rcases elem a ha with rfl | rfl <;> rcases elem b hb with rfl | rfl <;>
      simp only [zero_mul',mul_zero',one_mul'] <;> assumption
  · intro a ha ha0
    rcases elem a ha with he | rfl
    · exact (ha0 he).elim
    · exact ⟨1,one,one_mul' 1⟩

private theorem maximal_field {D : Ordinal.{u}} (hD : IsNimSubring D) :
    ∃ K ≤ D, NimFieldSegment K ∧ ∀ L ≤ D, NimFieldSegment L → L ≤ K := by
  let T : Set Ordinal.{u} := {K | K ≤ D ∧ NimFieldSegment K}
  have memTwo : (1 + 1 : Ordinal.{u}) ∈ T :=
    ⟨Order.add_one_le_iff.mpr hD.2.1,two_field⟩
  have bdd : BddAbove T := ⟨D, fun _ h => h.1⟩
  let K := sSup T
  have emb (L : Ordinal.{u}) (h : L ∈ T) : L ≤ K := le_csSup bdd h
  refine ⟨K,csSup_le ⟨_,memTwo⟩ (fun _ h => h.1),?_,fun L hL hF => emb L ⟨hL,hF⟩⟩
  have get (x : Ordinal.{u}) (h : x < K) : ∃ L ∈ T, x < L :=
    (lt_csSup_iff bdd ⟨_,memTwo⟩).mp h
  have one : 1 < K := two_field.1.2.1.trans_le (emb _ memTwo)
  have lift₂ (a b : Ordinal.{u}) (ha : a < K) (hb : b < K) :
      ∃ L ∈ T, a < L ∧ b < L := by
    obtain ⟨L,hL,h⟩ := get (max a b) (max_lt ha hb)
    exact ⟨L,hL,(le_max_left a b).trans_lt h,(le_max_right a b).trans_lt h⟩
  refine ⟨⟨⟨zero_lt_one.trans one,?_⟩,one,?_⟩,?_⟩
  · intro a ha b hb
    obtain ⟨L,hL,ha',hb'⟩ := lift₂ a b ha hb
    exact (hL.2.1.1.2 a ha' b hb').trans_le (emb L hL)
  · intro a ha b hb
    obtain ⟨L,hL,ha',hb'⟩ := lift₂ a b ha hb
    exact (hL.2.1.2.2 a ha' b hb').trans_le (emb L hL)
  · intro a ha ha0
    obtain ⟨L,hL,ha'⟩ := get a ha
    obtain ⟨b,hb,he⟩ := hL.2.2 a ha' ha0
    exact ⟨b,hb.trans_le (emb L hL),he⟩

private theorem first_missing_field {S : Set Ordinal.{u}} {e : Ordinal.{u}}
    (hm : IsLeast Sᶜ e) (h0 : 0 ∈ S) (h1 : 1 ∈ S)
    (hadd : ∀ x ∈ S, ∀ y ∈ S, nimAdd x y ∈ S)
    (hmul : ∀ x ∈ S, ∀ y ∈ S, nimMul x y ∈ S)
    (hinv : ∀ x ∈ S, x ≠ 0 → ∃ y ∈ S, nimMul x y = 1) :
    NimFieldSegment e := by
  have hr := first_missing_ring hm h0 h1 hadd hmul
  refine ⟨hr,?_⟩
  by_contra h
  obtain ⟨a,ha,ha0,hna,hprev⟩ := first_nonunit h
  have hea := mul_first_nonunit hr ha ha0 hna hprev
  have haS : a ∈ S := by
    by_contra h
    exact (not_le_of_gt ha) (hm.2 h)
  obtain ⟨y,hy,hy1⟩ := hinv a haS ha0
  have hey : e = y := mul_inj a ha0 (show nimMul e a = nimMul y a from
    hea.trans ((mul_comm' y a).trans hy1).symm)
  exact hm.1 (hey ▸ hy)

private theorem no_larger_field_set {D K : Ordinal.{u}} {S : Set Ordinal.{u}}
    (hmax : ∀ L ≤ D, NimFieldSegment L → L ≤ K)
    (hSD : ∀ x ∈ S, x < D) (hKS : ∀ x ≤ K, x ∈ S)
    (h0 : 0 ∈ S) (h1 : 1 ∈ S)
    (hadd : ∀ x ∈ S, ∀ y ∈ S, nimAdd x y ∈ S)
    (hmul : ∀ x ∈ S, ∀ y ∈ S, nimMul x y ∈ S)
    (hinv : ∀ x ∈ S, x ≠ 0 → ∃ y ∈ S, nimMul x y = 1) : False := by
  let e := mex S
  have hm := mex_spec (show BddAbove S from ⟨D,fun x hx => (hSD x hx).le⟩)
  have heD : e ≤ D := hm.2 (fun h => (lt_irrefl D) (hSD D h))
  exact hm.1 (hKS e (hmax e heD (first_missing_field hm h0 h1 hadd hmul hinv)))

private theorem maximal_field_le_invertible {D G K : Ordinal.{u}}
    (hG : IsLargestInvertibleSegment D G) (hKD : K ≤ D) (hK : NimFieldSegment K) :
    K ≤ G := by
  apply hG.2
  refine ⟨hK.1.1,?_⟩
  intro x hx hx0
  obtain ⟨y,hy,he⟩ := hK.2 x hx hx0
  exact ⟨y,hy.trans_le hKD,he⟩

private theorem NimOrdinal.ext {a b : NimOrdinal.{u}} (h : a.val = b.val) : a = b := by
  cases a
  cases b
  cases h
  rfl

private instance : Nontrivial NimOrdinal.{u} :=
  ⟨⟨0,1,fun h => zero_ne_one (congrArg NimOrdinal.val h)⟩⟩

private instance : NoZeroDivisors NimOrdinal.{u} where
  eq_zero_or_eq_zero_of_mul_eq_zero {a b} h := by
    by_cases hb : b.val = 0
    · right
      exact NimOrdinal.ext hb
    · left
      apply NimOrdinal.ext
      exact mul_inj b.val hb ((congrArg NimOrdinal.val h).trans (zero_mul' b.val).symm)

private instance : IsDomain NimOrdinal.{u} := NoZeroDivisors.to_isDomain _

private def segmentRing {K : Ordinal.{u}} (hK : IsNimSubring K) : Subring NimOrdinal.{u} where
  carrier := {x | x.val < K}
  zero_mem' := hK.1.1
  add_mem' ha hb := hK.1.2 _ ha _ hb
  neg_mem' ha := ha
  one_mem' := hK.2.1
  mul_mem' ha hb := hK.2.2 _ ha _ hb

private noncomputable abbrev segmentField {K : Ordinal.{u}} (hK : NimFieldSegment K) :
    Field (segmentRing hK.1) :=
  Field.ofIsUnitOrEqZero (fun x => by
    by_cases hx : x.val.val = 0
    · exact Or.inr (Subtype.ext (NimOrdinal.ext hx))
    · obtain ⟨y,hy,he⟩ := hK.2 x.val.val x.property hx
      exact Or.inl (isUnit_iff_exists_inv.mpr
        ⟨⟨⟨y⟩,hy⟩,Subtype.ext (NimOrdinal.ext he)⟩))

private theorem maximal_transcendental {D K : Ordinal.{u}} (hD : IsNimSubring D)
    (hK : NimFieldSegment K) (hKD : K < D)
    (hmax : ∀ L ≤ D, NimFieldSegment L → L ≤ K) :
    letI : Algebra (segmentRing hK.1) NimOrdinal := (segmentRing hK.1).subtype.toAlgebra
    Transcendental (segmentRing hK.1) (NimOrdinal.mk K) := by
  let C := segmentRing hK.1
  letI : Field C := segmentField hK
  letI : Algebra C NimOrdinal := C.subtype.toAlgebra
  let t : NimOrdinal := ⟨K⟩
  change Transcendental C t
  by_contra hn
  have ht : IsIntegral C t :=
    (isAlgebraic_iff_isIntegral (K := C)).mp (not_not.mp hn)
  let A := Algebra.adjoin C ({t} : Set NimOrdinal)
  letI : Algebra.IsIntegral C A := Algebra.IsIntegral.adjoin fun a ha => by
    rw [Set.mem_singleton_iff.mp ha]
    exact ht
  have inside {a : NimOrdinal} (ha : a ∈ A) : a.val < D := by
    induction ha using Algebra.adjoin_induction with
    | mem a ha =>
      rw [Set.mem_singleton_iff.mp ha]
      exact hKD
    | algebraMap a => exact a.property.trans hKD
    | add a b ha hb ihA ihB => exact hD.1.2 _ ihA _ ihB
    | mul a b ha hb ihA ihB => exact hD.2.2 _ ihA _ ihB
  let S : Set Ordinal.{u} := {x | NimOrdinal.mk x ∈ A}
  apply no_larger_field_set hmax (S := S) (fun _ hx => inside hx)
  · intro x hx
    rcases lt_or_eq_of_le hx with hl | rfl
    · exact A.algebraMap_mem (⟨⟨x⟩,hl⟩ : C)
    · exact Algebra.subset_adjoin (Set.mem_singleton t)
  · exact A.zero_mem
  · exact A.one_mem
  · intro a ha b hb
    exact A.add_mem ha hb
  · intro a ha b hb
    exact A.mul_mem ha hb
  · intro a ha ha0
    let a' : A := ⟨⟨a⟩,ha⟩
    have ha' : a' ≠ 0 := fun he => ha0 (congrArg (fun b : A => b.val.val) he)
    have hu : IsUnit a' := (Algebra.IsIntegral.isIntegral (R := C) a').isUnit ha'
    obtain ⟨v,hv⟩ := isUnit_iff_exists_inv.mp hu
    exact ⟨v.val.val,v.property,congrArg (fun b : A => b.val.val) hv⟩

private theorem no_larger_unit_ring {D K : Ordinal.{u}} (hD : IsNimSubring D)
    (hmax : ∀ L ≤ D, NimFieldSegment L → L ≤ K) (P : Subring NimOrdinal.{u})
    (hP : ∀ p ∈ P, p.val < D) (hKP : ∀ x ≤ K, NimOrdinal.mk x ∈ P)
    (hu : ∀ p ∈ P, p ≠ 0 → HasNimInverseBelow D p.val) : False := by
  let S : Set Ordinal.{u} := {x | x < D ∧
    ∃ p ∈ P, ∃ q ∈ P, q ≠ 0 ∧ NimOrdinal.mk x * q = p}
  have incl (x : Ordinal.{u}) (hx : NimOrdinal.mk x ∈ P) : x ∈ S :=
    ⟨hP _ hx,_,hx,1,P.one_mem,one_ne_zero,mul_one _⟩
  apply no_larger_field_set hmax (S := S) (fun _ hx => hx.1)
  · exact fun x hx => incl x (hKP x hx)
  · exact incl 0 P.zero_mem
  · exact incl 1 P.one_mem
  · rintro x ⟨hx,p,hp,q,hq,hq0,he⟩ y ⟨hy,r,hr,s,hs,hs0,hf⟩
    refine ⟨hD.1.2 x hx y hy, p*s+r*q, P.add_mem (P.mul_mem hp hs) (P.mul_mem hr hq),
      q*s,P.mul_mem hq hs,mul_ne_zero hq0 hs0,?_⟩
    change ((⟨x⟩ : NimOrdinal) + ⟨y⟩) * (q*s) = _
    rw [← he, ← hf]
    ring
  · rintro x ⟨hx,p,hp,q,hq,hq0,he⟩ y ⟨hy,r,hr,s,hs,hs0,hf⟩
    refine ⟨hD.2.2 x hx y hy,p*r,P.mul_mem hp hr,q*s,P.mul_mem hq hs,mul_ne_zero hq0 hs0,?_⟩
    change ((⟨x⟩ : NimOrdinal) * ⟨y⟩) * (q*s) = _
    rw [← he, ← hf]
    ring
  · rintro x ⟨hx,p,hp,q,hq,hq0,he⟩ hx0
    have hx' : (⟨x⟩ : NimOrdinal) ≠ 0 := fun h => hx0 (congrArg NimOrdinal.val h)
    have hp0 : p ≠ 0 := he ▸ mul_ne_zero hx' hq0
    obtain ⟨z,hz,hz1⟩ := hu p hp hp0
    have hz' : p * (⟨z⟩ : NimOrdinal) = 1 := NimOrdinal.ext hz1
    have hmul : q * (⟨z⟩ : NimOrdinal) * p = q := by rw [mul_assoc, mul_comm (⟨z⟩ : NimOrdinal) p, hz', mul_one]
    refine ⟨nimMul q.val z,⟨hD.2.2 _ (hP _ hq) _ hz,q,hq,p,hp,hp0,hmul⟩,?_⟩
    have h : (⟨x⟩ : NimOrdinal) * (q * ⟨z⟩) = 1 := by rwa [← mul_assoc, he]
    exact congrArg NimOrdinal.val h

section PolynomialFiltration

open Polynomial

variable {K : Ordinal.{u}} (hK : NimFieldSegment K)

private noncomputable abbrev nimEval :
    Polynomial (segmentRing hK.1) →+* NimOrdinal.{u} :=
  Polynomial.eval₂RingHom (segmentRing hK.1).subtype (NimOrdinal.mk K)

private theorem nimEval_C (c : segmentRing hK.1) :
    nimEval hK (C c) = c.val := Polynomial.eval₂_C _ _

private theorem nimEval_X : nimEval hK X = NimOrdinal.mk K :=
  Polynomial.eval₂_X _ _

private theorem nimEval_injective
    (ht : letI : Algebra (segmentRing hK.1) NimOrdinal := (segmentRing hK.1).subtype.toAlgebra
      Transcendental (segmentRing hK.1) (NimOrdinal.mk K)) :
    Function.Injective (nimEval hK) := by
  letI : Algebra (segmentRing hK.1) NimOrdinal := (segmentRing hK.1).subtype.toAlgebra
  exact transcendental_iff_injective.mp ht

private theorem poly_degree_mul_C (p : Polynomial (segmentRing hK.1))
    (c : segmentRing hK.1) : (p * C c).degree ≤ p.degree := by
  have hc : (C c).degree ≤ (0 : WithBot ℕ) := degree_C_le
  calc
    _ ≤ p.degree + (C c).degree := degree_mul_le p _
    _ ≤ p.degree + 0 := add_le_add_right hc _
    _ = _ := add_zero _

private theorem poly_degree_join {n : ℕ} {p : Polynomial (segmentRing hK.1)}
    (hp : p.degree < (n : WithBot ℕ)) (c : segmentRing hK.1) :
    (p + C c * X ^ n).degree < ((n + 1 : ℕ) : WithBot ℕ) := by
  have htop : (C c * X ^ n).degree ≤ (n : WithBot ℕ) := by
    rw [mul_comm]
    simpa only [degree_X_pow] using poly_degree_mul_C hK (X ^ n) c
  exact (degree_add_le _ _).trans_lt
    ((max_le hp.le htop).trans_lt (WithBot.coe_lt_coe.mpr (Nat.lt_succ_self n)))

private theorem poly_degree_split {n : ℕ} (p : Polynomial (segmentRing hK.1))
    (hp : p.degree < ((n + 1 : ℕ) : WithBot ℕ)) :
    ∃ q : Polynomial (segmentRing hK.1), q.degree < (n : WithBot ℕ) ∧
      ∃ c : segmentRing hK.1, p = q + C c * X ^ n := by
  by_cases h : p.degree < (n : WithBot ℕ)
  · exact ⟨p, h, 0, by simp⟩
  have he : p.degree = (n : WithBot ℕ) := by
    obtain ⟨m, hm⟩ := WithBot.ne_bot_iff_exists.mp
      (show p.degree ≠ ⊥ from fun he => h (he ▸ WithBot.bot_lt_coe n))
    have hmn : m = n := by
      rw [← hm] at hp h
      have hlt : m < n + 1 := WithBot.coe_lt_coe.mp hp
      have hnlt : ¬ m < n := fun hh => h (WithBot.coe_lt_coe.mpr hh)
      omega
    exact hm.symm.trans (congrArg (fun j : ℕ => (j : WithBot ℕ)) hmn)
  have hn := natDegree_eq_of_degree_eq_some he
  have hp0 : p ≠ 0 := fun he0 => by simpa [he0] using he
  refine ⟨p.eraseLead, he ▸ degree_eraseLead_lt hp0, p.leadingCoeff, ?_⟩
  rw [← hn, eraseLead_add_C_mul_X_pow]

private noncomputable def nimPolyOption (n : ℕ) (p : Polynomial (segmentRing hK.1))
    (c : segmentRing hK.1) : Polynomial (segmentRing hK.1) :=
  p * X + X ^ n * C c + p * C c

private theorem nimPolyOption_degree {n : ℕ} {p : Polynomial (segmentRing hK.1)}
    (hp : p.degree < (n : WithBot ℕ)) (c : segmentRing hK.1) :
    (nimPolyOption hK n p c).degree < ((n + 1 : ℕ) : WithBot ℕ) := by
  have h1 : (p * X).degree < ((n + 1 : ℕ) : WithBot ℕ) := by
    refine (degree_mul_le p X).trans_lt ?_
    rw [degree_X]
    have h := WithBot.add_lt_add_right (z := ((1 : ℕ) : WithBot ℕ)) (by simp) hp
    exact h.trans_le (le_of_eq (WithBot.coe_add n 1).symm)
  have hs : (n : WithBot ℕ) < ((n + 1 : ℕ) : WithBot ℕ) :=
    WithBot.coe_lt_coe.mpr (Nat.lt_succ_self n)
  have h2 : (X ^ n * C c).degree < ((n + 1 : ℕ) : WithBot ℕ) := by
    apply (poly_degree_mul_C hK _ c).trans_lt
    rwa [degree_X_pow]
  have h3 := (poly_degree_mul_C hK p c).trans_lt (hp.trans hs)
  exact (degree_add_le _ _).trans_lt (max_lt ((degree_add_le _ _).trans_lt (max_lt h1 h2)) h3)

private theorem nimPolyOption_eval {n : ℕ} (hn : (nimEval hK (X ^ n)).val = K ^ n)
    (p : Polynomial (segmentRing hK.1)) (c : segmentRing hK.1) :
    (nimEval hK (nimPolyOption hK n p c)).val =
      mulOption (K ^ n) K (nimEval hK p).val c.val.val := by
  simp only [nimPolyOption, map_add, map_mul, nimEval_C, nimEval_X]
  change nimAdd (nimAdd (nimMul (nimEval hK p).val K)
    (nimMul (nimEval hK (X ^ n)).val c.val.val)) (nimMul (nimEval hK p).val c.val.val) = _
  rw [hn]
  rfl

/- The degree bound describes an initial segment of the nim ordinals. At the next
stage each leading coefficient labels a block of length K ^ n. -/
private theorem poly_filtration (ht : Function.Injective (nimEval hK)) (n : ℕ) :
    (∀ y : Ordinal.{u}, y < K ^ n ↔
      ∃ p : Polynomial (segmentRing hK.1), p.degree < (n : WithBot ℕ) ∧
        (nimEval hK p).val = y) ∧
    (nimEval hK (X ^ n)).val = K ^ n := by
  induction n with
  | zero =>
    have hz (p : Polynomial (segmentRing hK.1)) : p.degree < (0 : WithBot ℕ) ↔ p = 0 := by
      rw [← degree_eq_bot]
      exact WithBot.lt_coe_bot
    constructor
    · intro y
      simp only [pow_zero, Nat.cast_zero, Order.lt_one_iff, hz]
      constructor
      · rintro rfl
        exact ⟨0, rfl, congrArg NimOrdinal.val ((nimEval hK).map_zero)⟩
      · rintro ⟨p, rfl, hp⟩
        exact hp.symm.trans (congrArg NimOrdinal.val ((nimEval hK).map_zero))
    · simp only [pow_zero, map_one]
      rfl
  | succ n ih =>
    obtain ⟨ih, hX⟩ := ih
    have hA : IsNimAddSubgroup (K ^ n) := by
      refine ⟨pow_pos hK.1.1.1 _, ?_⟩
      intro x hx y hy
      obtain ⟨p, hp, rfl⟩ := (ih x).mp hx
      obtain ⟨q, hq, rfl⟩ := (ih y).mp hy
      refine (ih _).mpr ⟨p + q, (degree_add_le _ _).trans_lt (max_lt hp hq), ?_⟩
      rw [map_add]
      rfl
    have stable (c : Ordinal.{u}) (hc : c < K) (x : Ordinal.{u}) (hx : x < K ^ n) :
        nimMul x c < K ^ n := by
      obtain ⟨p,hp,rfl⟩ := (ih x).mp hx
      let d : segmentRing hK.1 := ⟨⟨c⟩, hc⟩
      refine (ih _).mpr ⟨p * C d, (poly_degree_mul_C hK p d).trans_lt hp, ?_⟩
      rw [map_mul, nimEval_C]
      rfl
    have hdigit (c : Ordinal.{u}) (hc : c < K) : nimMul (K ^ n) c = K ^ n * c := by
      apply mul_digit hA hK.1.1 _ c hc
      intro b hb hb0
      obtain ⟨v,hv,hvb⟩ := hK.2 b hb hb0
      refine ⟨stable b hb, fun z hz => ⟨nimMul z v, stable v hv z hz, ?_⟩⟩
      rw [mul_assoc', mul_comm' v b, hvb, mul_one']
    have hjoin {p : Polynomial (segmentRing hK.1)} (hp : p.degree < (n : WithBot ℕ))
        (c : segmentRing hK.1) :
        (nimEval hK (p + C c * X ^ n)).val =
          K ^ n * c.val.val + (nimEval hK p).val := by
      rw [map_add, map_mul, nimEval_C, mul_comm c.val]
      change nimAdd (nimEval hK p).val (nimMul (nimEval hK (X ^ n)).val c.val.val) = _
      rw [hX, hdigit _ c.property, add_comm', block_add hA _ ((ih _).mpr ⟨p,hp,rfl⟩)]
    have hs (y : Ordinal.{u}) : y < K ^ (n+1) ↔
        ∃ p : Polynomial (segmentRing hK.1), p.degree < ((n+1 : ℕ) : WithBot ℕ) ∧
          (nimEval hK p).val = y := by
      rw [pow_succ]
      constructor
      · intro hy
        let c := y / K ^ n
        let x := y % K ^ n
        have hx : x < K ^ n := Ordinal.mod_lt _ hA.1.ne'
        have he : K ^ n * c + x = y := Ordinal.div_add_mod _ _
        have hc : c < K := by
          apply ((pair_lt hA.1 hx hA.1).mp ?_).resolve_right (fun h => not_lt_zero h.2)
          rwa [he, add_zero]
        obtain ⟨p,hp,hpx⟩ := (ih x).mp hx
        let d : segmentRing hK.1 := ⟨⟨c⟩,hc⟩
        exact ⟨p + C d * X^n, poly_degree_join hK hp d, (hjoin hp d).trans (hpx ▸ he)⟩
      · rintro ⟨p,hp,rfl⟩
        obtain ⟨q,hq,c,rfl⟩ := poly_degree_split hK p hp
        have hx := (ih _).mpr ⟨q,hq,rfl⟩
        rw [hjoin hq c, ← add_zero (K ^ n * K)]
        exact (pair_lt hA.1 hx hA.1).mpr (Or.inl c.property)
    refine ⟨hs, ?_⟩
    have he : (nimEval hK (X ^ (n + 1))).val = nimMul (K ^ n) K := by
      rw [pow_succ, map_mul, nimEval_X]
      change nimMul (nimEval hK (X ^ n)).val K = _
      rw [hX]
    rw [he]
    apply le_antisymm
    · apply (mul_spec (K ^ n) K).2
      rintro ⟨⟨x,y⟩,h⟩
      obtain ⟨p,hp,hpx⟩ := (ih _).mp x.property
      let c : segmentRing hK.1 := ⟨⟨y.val⟩, y.property⟩
      have hlt := (hs _).mpr ⟨_, nimPolyOption_degree hK hp c, rfl⟩
      rw [nimPolyOption_eval hK hX p c, hpx] at hlt
      exact (ne_of_lt hlt) h
    · apply le_of_not_gt
      intro hlt
      rw [← he] at hlt
      obtain ⟨p,hp,hpe⟩ := (hs _).mp hlt
      have eq := ht (NimOrdinal.ext hpe)
      rw [eq, degree_X_pow] at hp
      exact (lt_irrefl _) hp

/- A lower polynomial occurs as a mex option for the product of K and its nth nim power.
The option and the leading monomial together give a linear factor. -/
private theorem poly_monic_factor (ht : Function.Injective (nimEval hK))
    {n : ℕ} (p : Polynomial (segmentRing hK.1)) (hp : p.Monic)
    (hn : p.natDegree = n + 1) :
    ∃ q : Polynomial (segmentRing hK.1), q.degree < (n : WithBot ℕ) ∧
      ∃ c : segmentRing hK.1, p = (X ^ n + q) * (X + C c) := by
  let r := p.eraseLead
  have hr : r.degree < ((n + 1 : ℕ) : WithBot ℕ) := by
    rw [← hn, ← degree_eq_natDegree hp.ne_zero]
    exact degree_eraseLead_lt hp.ne_zero
  have hpr : p = X ^ (n + 1) + r := by
    have hh := eraseLead_add_C_mul_X_pow p
    rw [hp.leadingCoeff, map_one, one_mul, hn, add_comm] at hh
    exact hh.symm
  obtain ⟨lower, hX⟩ := poly_filtration hK ht n
  obtain ⟨upper, hXX⟩ := poly_filtration hK ht (n+1)
  have hmul : nimMul (K^n) K = K^(n+1) := by
    rw [← hXX, pow_succ, map_mul, nimEval_X]
    change nimMul (K^n) K = nimMul (nimEval hK (X^n)).val K
    rw [hX]
  have hlt := (upper _).mpr ⟨r, hr, rfl⟩
  rw [← hmul] at hlt
  obtain ⟨⟨a,b⟩, he⟩ := mul_cover hlt
  obtain ⟨q, hq, hqa⟩ := (lower _).mp a.property
  let c : segmentRing hK.1 := ⟨⟨b.val⟩, b.property⟩
  have heval := nimPolyOption_eval hK hX q c
  rw [hqa] at heval
  have hrect : nimPolyOption hK n q c = r := ht (NimOrdinal.ext (heval.trans he))
  refine ⟨q,hq,c,?_⟩
  rw [hpr, ← hrect, nimPolyOption, pow_succ]
  ring

private theorem transcendental_segment_maximal {D G : Ordinal.{u}}
    (hD : IsNimSubring D) (hKD : K < D) (hKG : K < G)
    (hG : IsLargestInvertibleSegment D G)
    (hmax : ∀ L ≤ D, NimFieldSegment L → L ≤ K)
    (ht : Function.Injective (nimEval hK)) : False := by
  let F := segmentRing hK.1
  letI : Field F := segmentField hK
  let A := segmentRing hD
  let i : F →+* A := Subring.inclusion (show segmentRing hK.1 ≤ segmentRing hD from
    fun _ ha => ha.trans hKD)
  let t : A := ⟨⟨K⟩, hKD⟩
  let E : Polynomial F →+* A := eval₂RingHom i t
  have hE_C (c : F) : E (C c) = i c := eval₂_C _ _
  have hE_X : E X = t := eval₂_X _ _
  have hc : A.subtype.comp E = nimEval hK := by
    apply Polynomial.ringHom_ext
    · intro c
      rw [RingHom.comp_apply, hE_C, nimEval_C]
      rfl
    · rw [RingHom.comp_apply, hE_X, nimEval_X]
      rfl
  have hval (p : Polynomial F) : (E p).val = nimEval hK p := RingHom.congr_fun hc p
  have hunit_linear (c : F) : IsUnit (E (X + C c)) := by
    have hcg : c.val.val < G := c.property.trans hKG
    have hlt := hG.1.1.2 K hKG _ hcg
    have hnz : nimAdd K c.val.val ≠ 0 := fun he =>
      (ne_of_gt c.property) ((add_eq_zero_iff K c.val.val).mp he)
    obtain ⟨v, hv, he⟩ := hG.1.2 _ hlt hnz
    refine isUnit_iff_exists_inv.mpr ⟨⟨⟨v⟩, hv⟩, Subtype.ext (NimOrdinal.ext ?_)⟩
    change nimMul (E (X + C c)).val.val v = 1
    rw [hval, map_add, nimEval_X, nimEval_C]
    exact he
  have hunit (n : ℕ) (p : Polynomial F) (hd : p.natDegree = n) (hp : p ≠ 0) :
      IsUnit (E p) := by
    induction n using Nat.strong_induction_on generalizing p with
    | h n ih =>
      cases n with
      | zero =>
        have he := eq_C_of_natDegree_eq_zero hd
        have hnz : p.coeff 0 ≠ 0 := fun h => hp (by simpa [h] using he)
        rw [he, hE_C]
        exact (isUnit_iff_ne_zero.mpr hnz).map i
      | succ n =>
        have hlc : p.leadingCoeff ≠ 0 := leadingCoeff_ne_zero.mpr hp
        let m := C p.leadingCoeff⁻¹ * p
        have hm : m.Monic := monic_C_mul_of_mul_leadingCoeff_eq_one (inv_mul_cancel₀ hlc)
        have hmd : m.natDegree = n + 1 := (natDegree_C_mul (inv_ne_zero hlc)).trans hd
        obtain ⟨q, hq, c, hfac⟩ := poly_monic_factor hK ht m hm hmd
        let f : Polynomial F := X ^ n + q
        have hf : f ≠ 0 := fun he => hm.ne_zero (by
          change m = 0
          rw [show m = f * (X + C c) from hfac, he, zero_mul])
        have hfd : f.natDegree ≤ n := by
          have hle : f.degree ≤ (n : WithBot ℕ) :=
            (degree_add_le _ _).trans (max_le (degree_X_pow n).le hq.le)
          rw [degree_eq_natDegree hf] at hle
          exact WithBot.coe_le_coe.mp hle
        have hf' := ih f.natDegree (hfd.trans_lt (Nat.lt_succ_self n)) f rfl hf
        have hu : IsUnit (E m) := by
          rw [hfac, map_mul]
          exact hf'.mul (hunit_linear c)
        have hep : p = C p.leadingCoeff * m := by
          dsimp only [m]
          rw [← mul_assoc, ← map_mul, mul_inv_cancel₀ hlc, map_one, one_mul]
        have hl : IsUnit (E (C p.leadingCoeff)) := by
          rw [hE_C]
          exact (isUnit_iff_ne_zero.mpr hlc).map i
        rw [hep, map_mul]
        exact hl.mul hu
  apply no_larger_unit_ring hD hmax (nimEval hK).range
  · rintro _ ⟨p, rfl⟩
    rw [← hval]
    exact (E p).property
  · intro x hx
    rcases lt_or_eq_of_le hx with h | rfl
    · exact ⟨C (⟨⟨x⟩,h⟩ : F), nimEval_C hK _⟩
    · exact ⟨X, nimEval_X hK⟩
  · rintro _ ⟨p, rfl⟩ hp
    have hp' : p ≠ 0 := fun he => hp (he ▸ map_zero _)
    obtain ⟨v,hv⟩ := isUnit_iff_exists_inv.mp (hunit _ p rfl hp')
    rw [← hval]
    exact ⟨v.val.val, v.property, congrArg (fun z : A => z.val.val) hv⟩

end PolynomialFiltration

private theorem largest_is_field (D G : Ordinal.{u})
    (hD : IsNimSubring D)
    (hn : ¬ ∀ b < D, b ≠ 0 → HasNimInverseBelow D b)
    (hG : IsLargestInvertibleSegment D G) :
    IsNimSubring G ∧ ∀ b < G, b ≠ 0 → HasNimInverseBelow G b := by
  obtain ⟨K,hKD,hK,hmax⟩ := maximal_field hD
  have hKG := maximal_field_le_invertible hG hKD hK
  rcases lt_or_eq_of_le hKG with hlt | rfl
  · have hKlt : K < D := lt_of_le_of_ne hKD (fun he => hn (he ▸ hK.2))
    exact (transcendental_segment_maximal hK hD hKlt hlt hG hmax
      (nimEval_injective hK (maximal_transcendental hD hK hKlt hmax))).elim
  · exact hK

theorem solution_aux (D G : Ordinal.{u})
    (hD : IsNimSubring D)
    (hn : ¬ ∀ b < D, b ≠ 0 → HasNimInverseBelow D b)
    (hG : IsLargestInvertibleSegment D G)
    (n : ℕ) (γ : Fin n → Ordinal.{u}) (hγ : ∀ i, γ i < G) (δ : Ordinal.{u})
    (hδ : δ < D) :
    nimAdd
      ((List.ofFn fun i : Fin n => nimMul (nimPow D (i.rev.val + 1)) (γ i.rev)).foldr
        nimAdd 0) δ =
      D * (List.ofFn fun i : Fin n => G ^ i.rev.val * γ i.rev).sum + δ := by
  obtain ⟨a,haD,ha,hna,hprev⟩ := first_nonunit hn
  obtain ⟨hGr,hGi⟩ := largest_is_field D G hD hn hG
  have hGD := ((segment_first_nonunit hG ha hna hprev).1.trans_lt haD).le
  exact (stage_digits hD hG.1.1 hGD hGr.2.1.le hG.1.2 haD
    (mul_first_nonunit hD haD ha hna hprev)
    (coeff_of_field hD hG hGr hGi haD ha hna hprev) n γ hγ δ hδ).1

end OMA.Nim447895

theorem OMA.solution : type_of% @OMA.S_mo_447895.main :=
  OMA.Nim447895.solution_aux
