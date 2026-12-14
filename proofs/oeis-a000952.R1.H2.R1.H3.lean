import OMAReductions.R_oeis_a000952_R1_H2_R1

-- Step oeis-a000952.R1.H2.R1.H3: hypothesis H3 of reduction oeis-a000952.R1.H2.R1
-- Credit: @zepedroc

/-!
# Mathon's conference matrices

The core uses a block for each pair of elements of the field of order `q + 2`.
The blocks are indexed internally by the affine plane over the field of order `q`.
Diagonal blocks are signed sums of line equality kernels. Off-diagonal blocks
use opposite directions at their two endpoints and the Paley signs of the larger field.

The construction follows Mathon (1978), DOI 10.4153/CJM-1978-029-1, in the
signed-matrix formulation of Seberry and Whiteman.
-/

namespace OMA.P_oeis_a000952_R1_H2_R1_H3

open scoped BigOperators

noncomputable section

private def delta {α : Type*} (a b : α) : ℤ := by
  classical
  exact if a = b then 1 else 0

@[local simp] private lemma delta_self {α : Type*} (a : α) : delta a a = 1 := by
  simp [delta]

private lemma delta_ne {α : Type*} {a b : α} (h : a ≠ b) : delta a b = 0 := by
  simp [delta, h]

private lemma delta_comm {α : Type*} (a b : α) : delta a b = delta b a := by
  by_cases h : a = b
  · subst b; rfl
  · simp [delta, h, Ne.symm h]

private lemma sum_delta_mul {α : Type*} [Fintype α] (a : α) (f : α → ℤ) :
    ∑ b, delta a b * f b = f a := by
  classical
  rw [Finset.sum_eq_single a]
  · simp
  · intro b _ h
    rw [delta_ne h.symm, zero_mul]
  · simp

private lemma sum_mul_separate {α β : Type*} [Fintype α] [Fintype β]
    (f : α → ℤ) (g : β → ℤ) :
    ∑ z : α × β, f z.1 * g z.2 = (∑ a, f a) * ∑ b, g b := by
  rw [Fintype.sum_prod_type, Finset.sum_mul]
  simp only [Finset.mul_sum]

section Character

variable {F : Type*} [Field F] [Fintype F] [DecidableEq F]

private lemma chi_neg (x : F) :
    quadraticChar F (-x) = quadraticChar F (-1) * quadraticChar F x := by
  rw [← map_mul, neg_one_mul]

private lemma chi_shift_sum (hF : ringChar F ≠ 2) (a : F) :
    ∑ x, quadraticChar F (a + x) = 0 := by
  rw [← quadraticChar_sum_zero hF]
  exact Fintype.sum_equiv (Equiv.addLeft a) _ _ (fun _ => rfl)

-- The Jacobi sum substitution is adapted from @7fff-zip's proof of H1.
private lemma chi_corr_ne (hF : ringChar F ≠ 2) (d : F) (hd : d ≠ 0) :
    ∑ x : F, quadraticChar F x * quadraticChar F (x + d) = -1 := by
  have hinv : (quadraticChar F)⁻¹ = quadraticChar F := (quadraticChar_isQuadratic F).inv
  have hJ : jacobiSum (quadraticChar F) (quadraticChar F) = -quadraticChar F (-1) := by
    have := jacobiSum_nontrivial_inv (quadraticChar_ne_one hF)
    rwa [hinv] at this
  have hsub : ∑ x : F, quadraticChar F x * quadraticChar F (x + d) =
      ∑ t : F, quadraticChar F (-d * t) * quadraticChar F (-d * t + d) :=
    (Fintype.sum_bijective (fun t => -d * t) (mulLeft_bijective₀ (-d) (neg_ne_zero.mpr hd))
      _ _ (fun _ => rfl)).symm
  have hd2 : quadraticChar F (-d) * quadraticChar F d = quadraticChar F (-1) := by
    rw [← map_mul, show -d * d = -1 * d ^ 2 by ring, map_mul, quadraticChar_sq_one' hd,
      mul_one]
  have hterm (t : F) : quadraticChar F (-d * t) * quadraticChar F (-d * t + d) =
      quadraticChar F (-1) * (quadraticChar F t * quadraticChar F (1 - t)) := by
    rw [show -d * t + d = d * (1 - t) by ring, map_mul, map_mul, ← hd2]
    ring
  rw [hsub]
  simp_rw [hterm]
  rw [← Finset.mul_sum]
  change quadraticChar F (-1) * jacobiSum (quadraticChar F) (quadraticChar F) = -1
  rw [hJ]
  have h1 : quadraticChar F (-1) ^ 2 = 1 := quadraticChar_sq_one (neg_ne_zero.mpr one_ne_zero)
  linear_combination -h1

private lemma chi_corr (hF : ringChar F ≠ 2) (a b : F) :
    ∑ x, quadraticChar F (a + x) * quadraticChar F (b + x) =
      (Fintype.card F : ℤ) * delta a b - 1 := by
  classical
  have hshift : ∑ x, quadraticChar F (a + x) * quadraticChar F (b + x) =
      ∑ x, quadraticChar F x * quadraticChar F (x + (b - a)) := by
    refine Fintype.sum_equiv (Equiv.addLeft a) _ _ (fun x => ?_)
    change quadraticChar F (a + x) * quadraticChar F (b + x) =
      quadraticChar F (a + x) * quadraticChar F (a + x + (b - a))
    congr 2
    ring
  rw [hshift]
  by_cases hab : a = b
  · subst b
    have hsq (x : F) : quadraticChar F x * quadraticChar F x = 1 - delta (0 : F) x := by
      by_cases hx : x = 0
      · simp [hx]
      · rw [← sq, quadraticChar_sq_one hx, delta_ne (Ne.symm hx), sub_zero]
    simp only [sub_self, add_zero, hsq, Finset.sum_sub_distrib, Finset.sum_const,
      Finset.card_univ, nsmul_eq_mul, mul_one, delta_self]
    have h := sum_delta_mul (0 : F) (fun _ => 1)
    simpa only [mul_one] using congrArg (fun z => (Fintype.card F : ℤ) - z) h
  · rw [chi_corr_ne hF _ (sub_ne_zero.mpr (Ne.symm hab)), delta_ne hab]
    ring

-- This sign function replaces the zero of the quadratic character by +1.
private def signWord (x : F) : ℤ := quadraticChar F x + delta x 0

private lemma signWord_val (x : F) : signWord x = -1 ∨ signWord x = 1 := by
  by_cases hx : x = 0
  · right
    simp [signWord, hx]
  · rcases quadraticChar_dichotomy hx with h | h
    · right; simp [signWord, delta_ne hx, h]
    · left; simp [signWord, delta_ne hx, h]

private lemma signWord_sum (hF : ringChar F ≠ 2) (a : F) : ∑ x, signWord (a + x) = 1 := by
  calc
    ∑ x, signWord (a + x) = ∑ x : F, signWord (0 + x) :=
      Fintype.sum_equiv (Equiv.addLeft a) _ _ (fun x => by simp)
    _ = 1 := by
      simp only [zero_add, signWord, Finset.sum_add_distrib, quadraticChar_sum_zero hF, zero_add]
      simpa only [delta_comm (b := (0 : F)), mul_one] using sum_delta_mul (0 : F) (fun _ => 1)

private lemma signWord_corr (hF : ringChar F ≠ 2) (hneg : quadraticChar F (-1) = -1)
    (a b : F) : ∑ x, signWord (a + x) * signWord (b + x) =
      ((Fintype.card F : ℤ) + 1) * delta a b - 1 := by
  classical
  have hshift : ∑ x, signWord (a + x) * signWord (b + x) =
      ∑ x, signWord (0 + x) * signWord (b - a + x) := by
    refine Fintype.sum_equiv (Equiv.addLeft a) _ _ (fun x => ?_)
    change signWord (a + x) * signWord (b + x) =
      signWord (0 + (a + x)) * signWord (b - a + (a + x))
    rw [zero_add]
    congr 2
    ring
  let c := b - a
  have hd (x : F) : delta (c + x) 0 = delta (-c) x := by
    rw [delta, delta, add_comm c x, add_eq_zero_iff_eq_neg, eq_comm (a := x) (b := -c)]
  have hterm (x : F) : signWord (0 + x) * signWord (c + x) =
      quadraticChar F (0 + x) * quadraticChar F (c + x) +
      (delta (-c) x * quadraticChar F x + delta 0 x * quadraticChar F (c + x)) +
      delta 0 x * delta (-c) x := by
    rw [signWord, signWord, zero_add, delta_comm x 0, hd]
    ring
  rw [hshift]
  change ∑ x, signWord (0 + x) * signWord (c + x) = _
  simp_rw [hterm, Finset.sum_add_distrib, chi_corr hF, sum_delta_mul]
  simp only [add_zero, chi_neg, hneg, neg_one_mul]
  have hδ₁ : delta (0 : F) c = delta a b := by simp [delta, c, sub_eq_zero, eq_comm]
  have hδ₂ : delta (-c) (0 : F) = delta a b := by simp [delta, c, sub_eq_zero]
  rw [hδ₁, hδ₂]
  ring

end Character

section Directions

variable {F : Type*} [Field F] [Fintype F] [DecidableEq F]

/-- The `q + 1` directions of the affine plane, represented by linear forms. -/
private def form : Option F → F × F → F
  | none, u => u.1
  | some t, u => u.2 + t * u.1

omit [DecidableEq F] in
private lemma sum_form_pair (d e : Option F) (hne : d ≠ e) (f g : F → ℤ) :
    ∑ z, f (form d z) * g (form e z) = (∑ a, f a) * ∑ b, g b := by
  let pair : F × F → F × F := fun z => (form d z, form e z)
  have hinj : Function.Injective pair := by
    intro u v h
    have h₁ := congrArg Prod.fst h
    have h₂ := congrArg Prod.snd h
    change form d u = form d v at h₁
    change form e u = form e v at h₂
    apply Prod.ext
    · rcases d with _ | d <;> rcases e with _ | e
      · exact (hne rfl).elim
      · exact h₁
      · exact h₂
      · have ht : d - e ≠ 0 := sub_ne_zero.mpr (fun h => hne (congrArg some h))
        have hprod : (d - e) * (u.1 - v.1) = 0 := by
          simp only [form] at h₁ h₂
          linear_combination h₁ - h₂
        exact sub_eq_zero.mp ((mul_eq_zero.mp hprod).resolve_left ht)
    · rcases d with _ | d <;> rcases e with _ | e
      · exact (hne rfl).elim
      · change u.1 = v.1 at h₁
        simpa [form, h₁] using h₂
      · change u.1 = v.1 at h₂
        simpa [form, h₂] using h₁
      · have ht : d - e ≠ 0 := sub_ne_zero.mpr (fun h => hne (congrArg some h))
        have hprod : (d - e) * (u.2 - v.2) = 0 := by
          simp only [form] at h₁ h₂
          linear_combination -e * h₁ + d * h₂
        exact sub_eq_zero.mp ((mul_eq_zero.mp hprod).resolve_left ht)
  rw [← sum_mul_separate]
  exact Fintype.sum_bijective pair ⟨hinj, Finite.injective_iff_surjective.mp hinj⟩ _ _ (fun _ => rfl)

omit [DecidableEq F] in
private lemma sum_form (d : Option F) (f : F → ℤ) :
    ∑ z, f (form d z) = (Fintype.card F : ℤ) * ∑ a, f a := by
  let e : Option F := if d = none then some 0 else none
  have h : d ≠ e := by rcases d with _ | d <;> simp [e]
  have hs := sum_form_pair d e h f (fun _ => 1)
  simpa [mul_comm] using hs

omit [Fintype F] in
private lemma unique_direction {u v : F × F} (h : u ≠ v) :
    ∃ d : Option F, ∀ e, form e u = form e v ↔ e = d := by
  by_cases hx : u.1 = v.1
  · have hy : u.2 ≠ v.2 := fun hy => h (Prod.ext hx hy)
    refine ⟨none, ?_⟩
    rintro (_ | e) <;> simp [form, hx, hy]
  · let t := (v.2 - u.2) / (u.1 - v.1)
    refine ⟨some t, ?_⟩
    rintro (_ | e)
    · simp [form, hx]
    · simp only [form, Option.some.injEq, t, eq_div_iff (sub_ne_zero.mpr hx)]
      constructor <;> intro he <;> linear_combination he

private lemma sum_direction (u v : F × F) :
    ∑ d : Option F, delta (form d u) (form d v) = 1 + (Fintype.card F : ℤ) * delta u v := by
  classical
  by_cases h : u = v
  · subst v
    simp [add_comm]
  · obtain ⟨d, hd⟩ := unique_direction h
    simp only [delta, hd, if_neg h, mul_zero, add_zero]
    simp

private def opposite : Option F → Option F
  | none => some 0
  | some t => if t = 0 then none else some (-t)

omit [Fintype F] in
private lemma opposite_involutive : Function.Involutive (opposite : Option F → Option F) := by
  intro d
  rcases d with _ | t
  · simp [opposite]
  · by_cases ht : t = 0 <;> simp [opposite, ht]

private def dirSign (d : Option F) : ℤ :=
  match d with
  | none => 1
  | some t => if t = 0 then -1 else quadraticChar F (-t)

private lemma dirSign_val (d : Option F) : dirSign d = -1 ∨ dirSign d = 1 := by
  rcases d with _ | t
  · exact Or.inr rfl
  · by_cases ht : t = 0
    · simp [dirSign, ht]
    · simpa only [dirSign, if_neg ht, or_comm] using quadraticChar_dichotomy (neg_ne_zero.mpr ht)

private lemma dirSign_opposite (hneg : quadraticChar F (-1) = -1) (d : Option F) :
    dirSign (opposite d) = -dirSign d := by
  rcases d with _ | t
  · simp [opposite, dirSign]
  · by_cases ht : t = 0
    · simp [opposite, dirSign, ht]
    · simp [opposite, dirSign, ht, chi_neg t, hneg]

private lemma dirSign_sum (hneg : quadraticChar F (-1) = -1) : ∑ d : Option F, dirSign d = 0 := by
  have h : ∑ d : Option F, dirSign d = ∑ d : Option F, -dirSign d :=
    Fintype.sum_bijective opposite opposite_involutive.bijective _ _
      (fun d => by rw [dirSign_opposite hneg, neg_neg])
  rw [Finset.sum_neg_distrib] at h
  omega

/-- The diagonal block is a signed sum of the equality kernels of the directions. -/
private def diagBlock (u v : F × F) : ℤ :=
  ∑ d : Option F, dirSign d * delta (form d u) (form d v)

private lemma diagBlock_val (hneg : quadraticChar F (-1) = -1) (u v : F × F) :
    diagBlock u v = -1 ∨ diagBlock u v = 0 ∨ diagBlock u v = 1 := by
  classical
  by_cases h : u = v
  · subst v
    exact Or.inr (Or.inl (by simpa [diagBlock] using dirSign_sum hneg))
  · obtain ⟨d, hd⟩ := unique_direction h
    have hv : diagBlock u v = dirSign d := by
      simp only [diagBlock, delta, hd]
      simp
    rw [hv]
    exact (dirSign_val d).imp_right Or.inr

private lemma diagBlock_form (hneg : quadraticChar F (-1) = -1)
    (u : F × F) (e : Option F) (f : F → ℤ) :
    ∑ z, diagBlock u z * f (form e z) =
      dirSign e * ((Fintype.card F : ℤ) * f (form e u) - ∑ a, f a) := by
  classical
  let c := (Fintype.card F : ℤ) * f (form e u) - ∑ a, f a
  have hterm (d : Option F) : ∑ z, delta (form d u) (form d z) * f (form e z) =
      delta e d * c + ∑ a, f a := by
    by_cases h : d = e
    · subst d
      rw [sum_form e (fun x => delta (form e u) x * f x), sum_delta_mul]
      simp [c]
    · rw [sum_form_pair d e h, delta_ne (Ne.symm h), zero_mul, zero_add]
      have hsum : ∑ a, delta (form d u) a = 1 := by
        simpa using sum_delta_mul (form d u) (fun _ => 1)
      rw [hsum, one_mul]
  calc
    ∑ z, diagBlock u z * f (form e z) =
        ∑ d, dirSign d * ∑ z, delta (form d u) (form d z) * f (form e z) := by
      simp only [diagBlock, Finset.sum_mul]
      rw [Finset.sum_comm]
      simp only [Finset.mul_sum, mul_assoc]
    _ = ∑ d, delta e d * (dirSign d * c) + ∑ d : Option F, dirSign d * (∑ a, f a) := by
      simp only [hterm, mul_add, Finset.sum_add_distrib]
      congr 1
      apply Finset.sum_congr rfl
      intro d _
      ring
    _ = _ := by rw [sum_delta_mul, ← Finset.sum_mul, dirSign_sum hneg, zero_mul, add_zero]

private lemma diagBlock_sum (hneg : quadraticChar F (-1) = -1) (u : F × F) :
    ∑ z, diagBlock u z = 0 := by
  simpa using diagBlock_form hneg u none (fun _ => 1)

private lemma diagBlock_corr (hneg : quadraticChar F (-1) = -1) (u v : F × F) :
    ∑ z, diagBlock u z * diagBlock v z = (Fintype.card F : ℤ)^2 * delta u v - 1 := by
  classical
  have hexpand (z : F × F) : diagBlock u z * diagBlock v z =
      ∑ d : Option F, dirSign d * (diagBlock u z * delta (form d v) (form d z)) := by
    rw [show diagBlock v z = ∑ d : Option F, dirSign d * delta (form d v) (form d z) from rfl,
      Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro d _
    ring
  calc
    ∑ z, diagBlock u z * diagBlock v z =
        ∑ d, dirSign d * ∑ z, diagBlock u z * delta (form d v) (form d z) := by
      simp only [hexpand, Finset.mul_sum]
      rw [Finset.sum_comm]
    _ = ∑ d : Option F, ((Fintype.card F : ℤ) * delta (form d v) (form d u) - 1) := by
      apply Finset.sum_congr rfl
      intro d _
      rw [diagBlock_form hneg u d (delta (form d v))]
      have hs : ∑ a, delta (form d v) a = 1 := by
        simpa using sum_delta_mul (form d v) (fun _ => 1)
      rw [hs]
      rcases dirSign_val d with h | h <;> rw [h] <;> ring
    _ = _ := by
      rw [Finset.sum_sub_distrib, ← Finset.mul_sum, sum_direction]
      simp only [Finset.sum_const, Finset.card_univ, Fintype.card_option, Nat.cast_add,
        Nat.cast_one, nsmul_eq_mul, mul_one, delta_comm v u]
      ring

private def offBlock (d e : Option F) (u v : F × F) : ℤ :=
  signWord (form d u + form e v)

private lemma offBlock_sum (hF : ringChar F ≠ 2) (d e : Option F) (u : F × F) :
    ∑ z, offBlock d e u z = Fintype.card F := by
  simp only [offBlock]
  rw [sum_form e (fun x => signWord (form d u + x)), signWord_sum hF, mul_one]

private lemma diagBlock_offBlock (hF : ringChar F ≠ 2) (hneg : quadraticChar F (-1) = -1)
    (d e : Option F) (u v : F × F) :
    ∑ z, diagBlock u z * offBlock d e v z =
      dirSign e * ((Fintype.card F : ℤ) * offBlock d e v u - 1) := by
  simp only [offBlock]
  rw [diagBlock_form hneg u e (fun x => signWord (form d v + x)), signWord_sum hF]

private lemma offBlock_corr_ne (hF : ringChar F ≠ 2) (d e d' e' : Option F) (hne : e ≠ e')
    (u v : F × F) : ∑ z, offBlock d e u z * offBlock d' e' v z = 1 := by
  simp only [offBlock]
  rw [sum_form_pair e e' hne (fun x => signWord (form d u + x))
    (fun x => signWord (form d' v + x)), signWord_sum hF, signWord_sum hF, one_mul]

private lemma offBlock_corr (hF : ringChar F ≠ 2) (hneg : quadraticChar F (-1) = -1)
    (d e : Option F) (u v : F × F) : ∑ z, offBlock d e u z * offBlock d e v z =
      (Fintype.card F : ℤ) * (((Fintype.card F : ℤ) + 1) * delta (form d u) (form d v) - 1) := by
  simp only [offBlock]
  rw [sum_form e (fun x => signWord (form d u + x) * signWord (form d v + x)), signWord_corr hF hneg]

end Directions

section Matching

variable {α β : Type*} [Fintype α] [Fintype β]

private def orbitCoordinates (f : α → α) (hf : Function.Involutive f) (p : α → Prop)
    [DecidablePred p] (hp : ∀ a, p (f a) ↔ ¬ p a) : α ≃ {a // p a} × Bool where
  toFun a := if h : p a then (⟨a, h⟩, false) else (⟨f a, (hp a).2 h⟩, true)
  invFun x := if x.2 then f x.1 else x.1
  left_inv a := by by_cases h : p a <;> simp [h, hf a]
  right_inv := by
    rintro ⟨⟨a, ha⟩, b⟩
    cases b <;> simp [ha, hf a, hp a]

omit [Fintype α] in
private lemma orbitCoordinates_flip (f : α → α) (hf : Function.Involutive f) (p : α → Prop)
    [DecidablePred p] (hp : ∀ a, p (f a) ↔ ¬ p a) (a : α) :
    orbitCoordinates f hf p hp (f a) =
      ((orbitCoordinates f hf p hp a).1, !(orbitCoordinates f hf p hp a).2) := by
  by_cases ha : p a <;> simp [orbitCoordinates, hp a, ha, hf a]

-- A bijection of the two-element orbits, with a choice of one element in each orbit,
-- gives a bijection that commutes with the two involutions.
private lemma match_involutions (f : α → α) (g : β → β) (hf : Function.Involutive f)
    (hg : Function.Involutive g) (hf' : ∀ a, f a ≠ a) (hg' : ∀ b, g b ≠ b)
    (hcard : Fintype.card α = Fintype.card β) : ∃ L : α ≃ β, ∀ a, L (f a) = g (L a) := by
  classical
  let aOrder := Fintype.equivFin α
  let bOrder := Fintype.equivFin β
  let p := fun a => aOrder a < aOrder (f a)
  let q := fun b => bOrder b < bOrder (g b)
  have hp (a : α) : p (f a) ↔ ¬ p a := by
    dsimp [p]
    rw [hf a]
    exact lt_iff_not_ge.trans (not_congr (le_iff_lt_or_eq.trans
      (or_iff_left (fun h => hf' a (aOrder.injective h.symm)))))
  have hq (b : β) : q (g b) ↔ ¬ q b := by
    dsimp [q]
    rw [hg b]
    exact lt_iff_not_ge.trans (not_congr (le_iff_lt_or_eq.trans
      (or_iff_left (fun h => hg' b (bOrder.injective h.symm)))))
  let e := orbitCoordinates f hf p hp
  let e' := orbitCoordinates g hg q hq
  have he := Fintype.card_congr e
  have he' := Fintype.card_congr e'
  simp only [Fintype.card_prod, Fintype.card_bool] at he he'
  let k : {a // p a} ≃ {b // q b} := Fintype.equivOfCardEq (by omega)
  let L := e.trans ((k.prodCongr (Equiv.refl Bool)).trans e'.symm)
  refine ⟨L, fun a => e'.injective ?_⟩
  have ha (x : α) : e' (L x) = (k (e x).1, (e x).2) := by
    simp [L]
    cases e x
    rfl
  rw [ha, orbitCoordinates_flip g hg q hq, ha]
  change (k (e (f a)).1, (e (f a)).2) = _
  rw [show e (f a) = ((e a).1, !(e a).2) from orbitCoordinates_flip f hf p hp a]

end Matching

section Assembly

variable {F G : Type*} [Field F] [Fintype F] [DecidableEq F]
  [Field G] [Fintype G] [DecidableEq G]

private lemma direction_matching (hG : ringChar G ≠ 2) (hneg : quadraticChar F (-1) = -1)
    (hcard : Fintype.card G = Fintype.card F + 2) :
    ∃ L : Gˣ ≃ Option F, ∀ a, L (-a) = opposite (L a) := by
  apply match_involutions (fun a : Gˣ => -a) opposite (fun a => neg_neg a) opposite_involutive
  · intro a ha
    have h : -(a : G) = (a : G) := congrArg (fun x : Gˣ => (x : G)) ha
    exact a.ne_zero ((Ring.eq_self_iff_eq_zero_of_char_ne_two hG).mp h)
  · intro d hd
    have hs := dirSign_opposite hneg d
    rw [hd] at hs
    rcases dirSign_val d with h | h <;> omega
  · rw [Fintype.card_units, Fintype.card_option, hcard]
    omega

private def label (L : Gˣ ≃ Option F) (i j : G) (h : i ≠ j) : Option F :=
  L (Units.mk0 (j - i) (sub_ne_zero.mpr (Ne.symm h)))

omit [Fintype F] [Fintype G] [DecidableEq G] in
private lemma label_swap (L : Gˣ ≃ Option F) (hL : ∀ a, L (-a) = opposite (L a))
    {i j : G} (h : i ≠ j) : label L j i (Ne.symm h) = opposite (label L i j h) := by
  unfold label
  rw [← hL]
  congr 1
  apply Units.ext
  exact (neg_sub j i).symm

omit [Field F] [Fintype F] [DecidableEq F] [Fintype G] [DecidableEq G] in
private lemma label_inj (L : Gˣ ≃ Option F) {k i j : G} (hi : k ≠ i) (hj : k ≠ j) :
    label L k i hi = label L k j hj → i = j := by
  intro h
  have h' := congrArg (fun x : Gˣ => (x : G)) (L.injective h)
  exact sub_left_inj.mp h'

omit [Field F] [DecidableEq F] in
private lemma sum_neighbors (L : Gˣ ≃ Option F) (i : G) (f : G → ℤ) :
    ∑ k, f k = f i + ∑ d : Option F, f ((L.symm d : G) + i) := by
  let e : Option (Option F) ≃ G :=
    (Equiv.optionCongr (L.symm.trans unitsEquivNeZero)).trans
      ((Equiv.optionSubtypeNe (0 : G)).trans (Equiv.addRight i))
  rw [(Fintype.sum_equiv e (fun x => f (e x)) f (fun _ => rfl)).symm, Fintype.sum_option]
  have hnone : e none = i := zero_add i
  have hsome (d : Option F) : e (some d) = (L.symm d : G) + i := rfl
  simp only [hnone, hsome]

omit [Field F] [Fintype F] [DecidableEq F] [Fintype G] [DecidableEq G] in
private lemma neighbor_ne (L : Gˣ ≃ Option F) (i : G) (d : Option F) :
    i ≠ (L.symm d : G) + i := by
  have h := (L.symm d).ne_zero
  intro he
  apply h
  linear_combination -he

omit [Field F] [Fintype F] [DecidableEq F] [Fintype G] [DecidableEq G] in
private lemma label_neighbor (L : Gˣ ≃ Option F) (i : G) (d : Option F) :
    label L i ((L.symm d : G) + i) (neighbor_ne L i d) = d := by
  unfold label
  have h : Units.mk0 (((L.symm d : G) + i) - i)
      (sub_ne_zero.mpr (Ne.symm (neighbor_ne L i d))) = L.symm d := by
    apply Units.ext
    change (L.symm d : G) + i - i = _
    exact add_sub_cancel_right _ _
  rw [h, Equiv.apply_symm_apply]

private def block (L : Gˣ ≃ Option F) (i j : G) (u v : F × F) : ℤ :=
  if h : i = j then diagBlock u v
  else quadraticChar G (j - i) * offBlock (label L i j h) (label L j i (Ne.symm h)) u v

private lemma block_sum (hF : ringChar F ≠ 2) (hneg : quadraticChar F (-1) = -1)
    (L : Gˣ ≃ Option F) (i k : G) (u : F × F) :
    ∑ z, block L i k u z = quadraticChar G (k - i) * (Fintype.card F : ℤ) := by
  by_cases h : i = k
  · subst k
    simp [block, diagBlock_sum hneg]
  · simp only [block, dif_neg h, ← Finset.mul_sum, offBlock_sum hF]

private lemma block_corr_same (hF : ringChar F ≠ 2) (hneg : quadraticChar F (-1) = -1)
    (hcard : Fintype.card G = Fintype.card F + 2) (L : Gˣ ≃ Option F) (i : G) (u v : F × F) :
    ∑ k : G, ∑ z, block L i k u z * block L i k v z =
      (Fintype.card G : ℤ) * (Fintype.card F : ℤ)^2 * delta u v - 1 := by
  classical
  let q : ℤ := Fintype.card F
  have hdiag : ∑ z, block L i i u z * block L i i v z = q^2 * delta u v - 1 := by
    simpa [block] using diagBlock_corr hneg u v
  have hterm (d : Option F) :
      ∑ z, block L i ((L.symm d : G) + i) u z * block L i ((L.symm d : G) + i) v z =
        q * ((q + 1) * delta (form d u) (form d v) - 1) := by
    let k := (L.symm d : G) + i
    have h := neighbor_ne L i d
    have hs := quadraticChar_sq_one (sub_ne_zero.mpr (Ne.symm h))
    simp only [block, dif_neg h, label_neighbor]
    have hmul (a b : ℤ) : quadraticChar G (k - i) * a * (quadraticChar G (k - i) * b) = a * b := by
      calc
        _ = quadraticChar G (k - i)^2 * (a * b) := by ring
        _ = a * b := by rw [hs, one_mul]
    dsimp only [k] at hmul
    simp_rw [hmul, offBlock_corr hF hneg, q]
  rw [sum_neighbors L i, hdiag]
  simp only [hterm]
  rw [← Finset.mul_sum, Finset.sum_sub_distrib, ← Finset.mul_sum, sum_direction]
  simp only [Finset.sum_const, Finset.card_univ, Fintype.card_option, Nat.cast_add,
    Nat.cast_one, nsmul_eq_mul, mul_one, hcard, q]
  ring

private lemma offBlock_swap (d e : Option F) (u v : F × F) : offBlock d e u v = offBlock e d v u := by
  simp only [offBlock, add_comm]

private lemma block_corr_at_left (hF : ringChar F ≠ 2) (hneg : quadraticChar F (-1) = -1)
    (L : Gˣ ≃ Option F) {i j : G} (h : i ≠ j) (u v : F × F) :
    ∑ z, block L i i u z * block L j i v z =
      quadraticChar G (i - j) * (dirSign (label L i j h) *
        ((Fintype.card F : ℤ) * offBlock (label L j i (Ne.symm h)) (label L i j h) v u - 1)) := by
  simp only [block, dif_neg (Ne.symm h), dite_true]
  rw [← diagBlock_offBlock hF hneg]
  rw [Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro z _
  ring

private lemma block_corr_cross (hF : ringChar F ≠ 2) (hG : ringChar G ≠ 2)
    (hneg : quadraticChar F (-1) = -1) (hpos : quadraticChar G (-1) = 1)
    (L : Gˣ ≃ Option F) (hL : ∀ a, L (-a) = opposite (L a)) {i j : G} (h : i ≠ j)
    (u v : F × F) : ∑ k : G, ∑ z, block L i k u z * block L j k v z = -1 := by
  classical
  let c := quadraticChar G (j - i) * (dirSign (label L i j h) *
    ((Fintype.card F : ℤ) * offBlock (label L i j h) (label L j i (Ne.symm h)) u v - 1))
  have hchar : quadraticChar G (i - j) = quadraticChar G (j - i) := by
    rw [← neg_sub j i, chi_neg, hpos, one_mul]
  have hterm (k : G) : ∑ z, block L i k u z * block L j k v z =
      quadraticChar G (k - i) * quadraticChar G (k - j) + delta i k * c - delta j k * c := by
    rcases eq_or_ne i k with rfl | hi
    · rw [block_corr_at_left hF hneg L h u v, hchar, offBlock_swap _ _ v u]
      simp [delta_ne (Ne.symm h), c]
    rcases eq_or_ne j k with rfl | hj
    · simp_rw [mul_comm (block L i j u _)]
      rw [block_corr_at_left hF hneg L (Ne.symm h) v u, label_swap L hL h, dirSign_opposite hneg]
      -- Only the direction sign changes in the transposed block.
      simp [delta_ne h, c, label_swap L hL h]
    · simp only [block, dif_neg hi, dif_neg hj, delta_ne hi, delta_ne hj, zero_mul, add_zero, sub_zero]
      have hne : label L k i (Ne.symm hi) ≠ label L k j (Ne.symm hj) :=
        fun he => h (label_inj L (Ne.symm hi) (Ne.symm hj) he)
      have hmul (a b c d : ℤ) : a * b * (c * d) = (a * c) * (b * d) := by ring
      simp_rw [hmul (quadraticChar G (k - i)) _ (quadraticChar G (k - j)) _,
        ← Finset.mul_sum, offBlock_corr_ne hF _ _ _ _ hne, mul_one]
  simp_rw [hterm, Finset.sum_sub_distrib, Finset.sum_add_distrib, sum_delta_mul]
  rw [add_sub_cancel_right]
  have hc := chi_corr hG (-i) (-j)
  rw [delta_ne (fun he => h (neg_injective he)), mul_zero, zero_sub] at hc
  simpa only [← sub_eq_neg_add] using hc

-- The border and the change to Fin indices follow @7fff-zip's Paley proof in the parent reduction.
private theorem field_conference (hF : ringChar F ≠ 2) (hG : ringChar G ≠ 2)
    (hneg : quadraticChar F (-1) = -1) (hpos : quadraticChar G (-1) = 1)
    (hcard : Fintype.card G = Fintype.card F + 2)
    (n : ℕ) (hn : n = Fintype.card F ^ 2 * Fintype.card G + 1) :
    ∃ M : Matrix (Fin n) (Fin n) ℤ,
      (∀ i j, M i j = -1 ∨ M i j = 0 ∨ M i j = 1) ∧
      M * M.transpose = ((n : ℤ) - 1) • (1 : Matrix (Fin n) (Fin n) ℤ) := by
  classical
  obtain ⟨L, hL⟩ := direction_matching hG hneg hcard
  let T := G × (F × F)
  let M : Matrix (Option T) (Option T) ℤ := fun i j =>
    match i, j with
    | none, none => 0
    | none, some _ => 1
    | some _, none => 1
    | some (i, u), some (j, v) => block L i j u v
  have hval (x y : Option T) : M x y = -1 ∨ M x y = 0 ∨ M x y = 1 := by
    rcases x with _ | ⟨i,u⟩ <;> rcases y with _ | ⟨j,v⟩
    · exact Or.inr (Or.inl rfl)
    · exact Or.inr (Or.inr rfl)
    · exact Or.inr (Or.inr rfl)
    change block L i j u v = -1 ∨ block L i j u v = 0 ∨ block L i j u v = 1
    by_cases h : i = j
    · simp only [block, dif_pos h]
      exact diagBlock_val hneg u v
    · simp only [block, dif_neg h, offBlock]
      rcases quadraticChar_dichotomy (F := G) (sub_ne_zero.mpr (Ne.symm h)) with hc | hc <;>
        rcases signWord_val (form (label L i j h) u + form (label L j i (Ne.symm h)) v) with hs | hs <;>
        rw [hc, hs] <;> decide
  let N := (Fintype.card G : ℤ) * (Fintype.card F : ℤ)^2
  have hrow (i : G) (u : F × F) : ∑ k : T, block L i k.1 u k.2 = 0 := by
    rw [Fintype.sum_prod_type]
    simp only [block_sum hF hneg, ← Finset.sum_mul]
    have h := chi_shift_sum hG (-i)
    simp only [← sub_eq_neg_add] at h
    rw [h, zero_mul]
  have hMM : M * M.transpose = N • (1 : Matrix (Option T) (Option T) ℤ) := by
    ext x y
    rw [Matrix.mul_apply, Fintype.sum_option]
    simp only [Matrix.transpose_apply, Matrix.smul_apply, smul_eq_mul]
    rcases x with _ | ⟨i,u⟩ <;> rcases y with _ | ⟨j,v⟩
    · change 0 * 0 + ∑ _ : T, (1 : ℤ) * 1 = _
      simp [N, T, pow_two]
    · change 0 * 1 + ∑ k : T, 1 * block L j k.1 v k.2 = _
      simp [hrow]
    · change 1 * 0 + ∑ k : T, block L i k.1 u k.2 * 1 = _
      simp [hrow]
    · change 1 * 1 + ∑ k : T, block L i k.1 u k.2 * block L j k.1 v k.2 = _
      rw [Fintype.sum_prod_type]
      by_cases h : i = j
      · subst j
        rw [block_corr_same hF hneg hcard L]
        by_cases huv : u = v
        · subst v; simp [N]
        · have hs : (some ((i, u) : T) : Option T) ≠ some (i, v) :=
            fun he => huv (congrArg Prod.snd (Option.some.inj he))
          simp [delta_ne huv, Matrix.one_apply_ne hs]
      · rw [block_corr_cross hF hG hneg hpos L hL h]
        have hs : (some ((i, u) : T) : Option T) ≠ some (j, v) := by
          intro he
          exact h (congrArg Prod.fst (Option.some.inj he))
        simp [Matrix.one_apply_ne hs]
  have hnCard : Fintype.card (Fin n) = Fintype.card (Option T) := by
    simp [hn, T, pow_two, mul_comm, mul_left_comm]
  let e := Fintype.equivOfCardEq hnCard
  refine ⟨M.submatrix e e, fun i j => hval (e i) (e j), ?_⟩
  rw [Matrix.transpose_submatrix, Matrix.submatrix_mul_equiv, hMM]
  have hnN : (n : ℤ) - 1 = N := by rw [hn]; push_cast; dsimp [N]; ring
  ext i j
  simp only [Matrix.submatrix_apply, Matrix.smul_apply, Matrix.one_apply, e.apply_eq_iff_eq,
    smul_eq_mul, hnN]

private theorem mathon (q : ℕ) (hq : IsPrimePow q) (hq4 : q % 4 = 3) (hq' : IsPrimePow (q + 2)) :
    ∃ M : Matrix (Fin (q ^ 2 * (q + 2) + 1)) (Fin (q ^ 2 * (q + 2) + 1)) ℤ,
      (∀ i j, M i j = -1 ∨ M i j = 0 ∨ M i j = 1) ∧
      M * M.transpose = (((q ^ 2 * (q + 2) + 1 : ℕ) : ℤ) - 1) • 1 := by
  classical
  obtain ⟨p, m, hp, hm, hpm⟩ := (isPrimePow_nat_iff q).mp hq
  obtain ⟨r, n, hr, hn, hrn⟩ := (isPrimePow_nat_iff (q + 2)).mp hq'
  let _ : Fact p.Prime := ⟨hp⟩
  let _ : Fact r.Prime := ⟨hr⟩
  let F := GaloisField p m
  let G := GaloisField r n
  let _ : Fintype F := Fintype.ofFinite F
  let _ : Fintype G := Fintype.ofFinite G
  have hFcard : Fintype.card F = q := by
    rw [← Nat.card_eq_fintype_card]
    exact (GaloisField.card p m (Nat.ne_of_gt hm)).trans hpm
  have hGcard : Fintype.card G = q + 2 := by
    rw [← Nat.card_eq_fintype_card]
    exact (GaloisField.card r n (Nat.ne_of_gt hn)).trans hrn
  have hF : ringChar F ≠ 2 := by
    rw [ringChar.eq F p]
    rintro rfl
    have h : 2 ∣ q := hpm ▸ dvd_pow_self 2 (Nat.ne_of_gt hm)
    omega
  have hG : ringChar G ≠ 2 := by
    rw [ringChar.eq G r]
    rintro rfl
    have h : 2 ∣ q + 2 := hrn ▸ dvd_pow_self 2 (Nat.ne_of_gt hn)
    omega
  have hneg : quadraticChar F (-1) = -1 := by
    rw [quadraticChar_neg_one hF, ZMod.χ₄_nat_mod_four, hFcard, hq4]
    decide
  have hpos : quadraticChar G (-1) = 1 := by
    rw [quadraticChar_neg_one hG, ZMod.χ₄_nat_mod_four, hGcard, show (q + 2) % 4 = 1 by omega]
    decide
  exact field_conference hF hG hneg hpos (by rw [hFcard, hGcard]) _ (by rw [hFcard, hGcard])

end Assembly

end

end OMA.P_oeis_a000952_R1_H2_R1_H3

theorem OMA.solution : OMA.R_oeis_a000952_R1_H2_R1.H3 :=
  OMA.P_oeis_a000952_R1_H2_R1_H3.mathon
