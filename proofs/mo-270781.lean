import OMAStatements.S_mo_270781

open OMA.S_mo_270781 Finset

section Helpers

variable {F : Type} [Field F]

lemma fiber_card_aux {G H : Type} [AddCommGroup G] [Fintype G] [AddCommGroup H] [Fintype H]
    [DecidableEq H] (f : G →+ H) (hf : Function.Surjective f) (c : H) :
    (univ.filter fun g => f g = c).card * Fintype.card H = Fintype.card G := by
  classical
  have key : ∀ c, (univ.filter fun g => f g = c).card = (univ.filter fun g => f g = 0).card := by
    intro c
    obtain ⟨g0, hg0⟩ := hf c
    apply Finset.card_bij (fun g _ => g - g0)
    · intro g hg
      simp only [mem_filter, mem_univ, true_and] at hg ⊢
      rw [map_sub, hg, hg0, sub_self]
    · intro a _ b _ h
      simpa using h
    · intro b hb
      refine ⟨b + g0, ?_, by simp⟩
      simp only [mem_filter, mem_univ, true_and] at hb ⊢
      rw [map_add, hb, hg0, zero_add]
  have h1 := Finset.card_eq_sum_card_fiberwise (f := f) (s := (univ : Finset G)) (t := (univ : Finset H))
    (fun _ _ => mem_coe.2 (mem_univ _))
  have h2 : ∑ b : H, (univ.filter fun g => f g = b).card
      = Fintype.card H * (univ.filter fun g => f g = 0).card := by
    rw [Finset.sum_congr rfl (fun b _ => key b)]
    simp
  rw [key c, mul_comm]
  rw [← h2, ← h1]
  simp

def dotHom (p : Fin 3 → F) : (Fin 3 → F) →+ F where
  toFun v := dotProduct p v
  map_zero' := by simp
  map_add' := by intro a b; simp [dotProduct_add]

lemma card_hyperplane [Fintype F] [DecidableEq F] (p : Fin 3 → F) (hp : p ≠ 0) (c : F) :
    (univ.filter fun v : Fin 3 → F => dotProduct p v = c).card = Fintype.card F ^ 2 := by
  have hsurj : Function.Surjective (dotHom p) := by
    obtain ⟨i, hi⟩ := Function.ne_iff.mp hp
    intro c
    refine ⟨Pi.single i (c / p i), ?_⟩
    have : p i ≠ 0 := hi
    simp only [dotHom, AddMonoidHom.coe_mk, ZeroHom.coe_mk, dotProduct_single]
    field_simp
  have h : (univ.filter fun v : Fin 3 → F => dotProduct p v = c).card * Fintype.card F
      = Fintype.card (Fin 3 → F) := fiber_card_aux (dotHom p) hsurj c
  have hc : Fintype.card (Fin 3 → F) = Fintype.card F ^ 3 := by simp
  rw [hc] at h
  have hpos : 0 < Fintype.card F := Fintype.card_pos
  have : (univ.filter fun v : Fin 3 → F => dotProduct p v = c).card * Fintype.card F
      = Fintype.card F ^ 2 * Fintype.card F := by
    rw [h]; ring
  exact Nat.eq_of_mul_eq_mul_right hpos this

lemma dot_cross_aux1 (p r w : Fin 3 → F) :
    dotProduct p (crossProduct r w) = dotProduct w (crossProduct p r) := by
  simp [crossProduct, dotProduct, Fin.sum_univ_three]; ring

def dotHom2 (p r : Fin 3 → F) : (Fin 3 → F) →+ F × F where
  toFun v := (dotProduct p v, dotProduct r v)
  map_zero' := by simp
  map_add' := by intro a b; simp [dotProduct_add]

lemma card_two_planes [Fintype F] [DecidableEq F] (p r : Fin 3 → F) (h : crossProduct p r ≠ 0) (c1 c2 : F) :
    (univ.filter fun v : Fin 3 → F => dotProduct p v = c1 ∧ dotProduct r v = c2).card
      = Fintype.card F := by
  have hsurj : Function.Surjective (dotHom2 p r) := by
    obtain ⟨i, hi⟩ := Function.ne_iff.mp h
    have hD : dotProduct (Pi.single i (1 : F)) (crossProduct p r) ≠ 0 := by
      rw [single_dotProduct]; simpa using hi
    set w : Fin 3 → F := Pi.single i 1 with hw
    set D := dotProduct w (crossProduct p r) with hDdef
    rintro ⟨c1, c2⟩
    refine ⟨D⁻¹ • (c1 • crossProduct r w + c2 • crossProduct w p), ?_⟩
    simp only [dotHom2, AddMonoidHom.coe_mk, ZeroHom.coe_mk, dotProduct_smul, dotProduct_add,
      dot_cross_aux1, smul_eq_mul, cross_self, dotProduct_zero]
    ext
    · simp only [← hDdef]; field_simp; ring
    · simp only [← hDdef]; field_simp; ring
  have h1 : (univ.filter fun g => dotHom2 p r g = (c1, c2)).card * Fintype.card (F × F)
      = Fintype.card (Fin 3 → F) := fiber_card_aux (dotHom2 p r) hsurj (c1, c2)
  have hc : Fintype.card (Fin 3 → F) = Fintype.card F ^ 3 := by simp
  have hc2 : Fintype.card (F × F) = Fintype.card F ^ 2 := by simp [sq]
  rw [hc, hc2] at h1
  have hpos : 0 < Fintype.card F ^ 2 := by have := (Fintype.card_pos (α := F)); positivity
  have h2 : (univ.filter fun v : Fin 3 → F => dotProduct p v = c1 ∧ dotProduct r v = c2).card
      * Fintype.card F ^ 2 = Fintype.card F * Fintype.card F ^ 2 := by
    have e : (univ.filter fun v : Fin 3 → F => dotProduct p v = c1 ∧ dotProduct r v = c2)
        = (univ.filter fun g => dotHom2 p r g = (c1, c2)) := by
      apply Finset.filter_congr
      intro v _
      simp [dotHom2, Prod.ext_iff]
    rw [e, h1]; ring
  exact Nat.eq_of_mul_eq_mul_right hpos h2

end Helpers


section SumSquares

variable {F : Type} [Field F] [Fintype F] [DecidableEq F]

omit [DecidableEq F] in
lemma exists_sq_add_sq' (hF : ringChar F ≠ 2) (c : F) : ∃ a b : F, a ^ 2 + b ^ 2 = c := by
  have hodd : Fintype.card F % 2 = 1 := FiniteField.odd_card_of_char_ne_two hF
  obtain ⟨a, b, hab⟩ := FiniteField.exists_root_sum_quadratic
    (f := (Polynomial.X ^ 2 : Polynomial F)) (g := Polynomial.X ^ 2 - Polynomial.C c)
    (Polynomial.degree_X_pow 2) (Polynomial.degree_X_pow_sub_C (by decide) _) hodd
  refine ⟨a, b, ?_⟩
  simp only [Polynomial.eval_pow, Polynomial.eval_X, Polynomial.eval_sub, Polynomial.eval_C] at hab
  linear_combination hab

def N2 (c : F) : ℕ := (univ.filter fun x : F × F => x.1 ^ 2 + x.2 ^ 2 = c).card

lemma N2_le (c a b : F) (hd : a ^ 2 + b ^ 2 ≠ 0) : N2 c ≤ N2 (c * (a ^ 2 + b ^ 2)) := by
  unfold N2
  apply Finset.card_le_card_of_injOn (fun x : F × F => (x.1 * a - x.2 * b, x.1 * b + x.2 * a))
  · intro x hx
    simp only [coe_filter, mem_univ, true_and, Set.mem_ofPred_eq] at hx ⊢
    rw [← hx]; ring
  · intro x _ y _ h
    simp only [Prod.mk.injEq] at h
    obtain ⟨h1, h2⟩ := h
    have e1 : (x.1 - y.1) * (a ^ 2 + b ^ 2) = 0 := by linear_combination a * h1 + b * h2
    have e2 : (x.2 - y.2) * (a ^ 2 + b ^ 2) = 0 := by linear_combination a * h2 - b * h1
    have f1 := (mul_eq_zero.mp e1).resolve_right hd
    have f2 := (mul_eq_zero.mp e2).resolve_right hd
    exact Prod.ext (sub_eq_zero.mp f1) (sub_eq_zero.mp f2)

lemma N2_const (hF : ringChar F ≠ 2) (c : F) (hc : c ≠ 0) : N2 c = N2 (1 : F) := by
  obtain ⟨a, b, hab⟩ := exists_sq_add_sq' hF c
  obtain ⟨a', b', hab'⟩ := exists_sq_add_sq' hF c⁻¹
  have h1 := N2_le (1 : F) a b (by rw [hab]; exact hc)
  have h2 := N2_le c a' b' (by rw [hab']; exact inv_ne_zero hc)
  rw [hab, one_mul] at h1
  rw [hab', mul_inv_cancel₀ hc] at h2
  exact le_antisymm h2 h1

lemma card_sqrt_neg_one (hF : ringChar F ≠ 2) :
    (univ.filter fun s : F => s ^ 2 = -1).card = if IsSquare (-1 : F) then 2 else 0 := by
  have h2 : (2 : F) ≠ 0 := Ring.two_ne_zero hF
  split_ifs with h
  · obtain ⟨s, hs⟩ := h
    have hs' : s ^ 2 = -1 := by rw [sq]; exact hs.symm
    have hs0 : s ≠ 0 := by
      intro h0; rw [h0] at hs'; norm_num at hs'
    have hne : s ≠ -s := by
      intro h'
      apply hs0
      have : 2 * s = 0 := by linear_combination h'
      exact (mul_eq_zero.mp this).resolve_left h2
    have : (univ.filter fun s : F => s ^ 2 = -1) = {s, -s} := by
      ext t
      simp only [mem_filter, mem_univ, true_and, mem_insert, mem_singleton]
      constructor
      · intro ht
        have : t ^ 2 = s ^ 2 := by rw [ht, hs']
        exact sq_eq_sq_iff_eq_or_eq_neg.mp this
      · rintro (rfl | rfl)
        · exact hs'
        · rw [neg_sq]; exact hs'
    rw [this, Finset.card_pair hne]
  · rw [Finset.card_eq_zero, Finset.filter_eq_empty_iff]
    intro s _ hs
    exact h ⟨s, by rw [← sq]; exact hs.symm⟩

lemma N2_zero (hF : ringChar F ≠ 2) :
    N2 (0 : F) = 1 + (Fintype.card F - 1) * (if IsSquare (-1 : F) then 2 else 0) := by
  have e : N2 (0 : F) = ∑ l : F, (univ.filter fun t : F => t ^ 2 + l ^ 2 = 0).card := by
    simp only [N2, Finset.card_filter, Fintype.sum_prod_type_right]
  rw [e, ← Finset.add_sum_erase univ _ (mem_univ (0 : F))]
  have h0 : (univ.filter fun t : F => t ^ 2 + (0 : F) ^ 2 = 0).card = 1 := by
    rw [Finset.card_eq_one]
    refine ⟨0, ?_⟩
    ext t
    simp
  have h1 : ∀ l ∈ (univ : Finset F).erase 0,
      (univ.filter fun t : F => t ^ 2 + l ^ 2 = 0).card =
        if IsSquare (-1 : F) then 2 else 0 := by
    intro l hl
    have hl0 : l ≠ 0 := Finset.ne_of_mem_erase hl
    rw [← card_sqrt_neg_one hF]
    apply Finset.card_bij (fun t _ => t / l)
    · intro t ht
      simp only [mem_filter, mem_univ, true_and] at ht ⊢
      rw [div_pow]
      field_simp
      linear_combination ht
    · intro a _ b _ h
      exact (div_left_inj' hl0).mp h
    · intro s hs
      refine ⟨s * l, ?_, by field_simp⟩
      simp only [mem_filter, mem_univ, true_and] at hs ⊢
      linear_combination l ^ 2 * hs
  rw [h0, Finset.sum_congr rfl h1]
  simp [Finset.card_erase_of_mem]

lemma card_neg_one_sumsq (hF : ringChar F ≠ 2) :
    ((univ.filter fun x : F × F => x.1 ^ 2 + x.2 ^ 2 = -1).card : ℤ) =
      Fintype.card F - (if IsSquare (-1 : F) then 1 else -1) := by
  have hq : 0 < Fintype.card F := Fintype.card_pos
  have h2 : (2 : F) ≠ 0 := Ring.two_ne_zero hF
  have hm1 : (-1 : F) ≠ 0 := neg_ne_zero.mpr one_ne_zero
  have hsum : Fintype.card (F × F) = ∑ c : F, N2 c := by
    have := Finset.card_eq_sum_card_fiberwise
      (f := fun x : F × F => x.1 ^ 2 + x.2 ^ 2) (s := (univ : Finset (F × F)))
      (t := (univ : Finset F)) (fun _ _ => mem_coe.2 (mem_univ _))
    simpa [N2] using this
  rw [← Finset.add_sum_erase univ _ (mem_univ (0 : F))] at hsum
  have hrest : ∑ c ∈ (univ : Finset F).erase 0, N2 c = (Fintype.card F - 1) * N2 (1 : F) := by
    rw [Finset.sum_congr rfl (fun c hc => N2_const hF c (Finset.ne_of_mem_erase hc))]
    simp [Finset.card_erase_of_mem]
  rw [hrest, N2_zero hF] at hsum
  have hc : Fintype.card (F × F) = Fintype.card F ^ 2 := by simp [sq]
  rw [hc] at hsum
  have e : N2 (-1 : F) = N2 (1 : F) := N2_const hF (-1) hm1
  have hq1 : 1 ≤ Fintype.card F := hq
  have key : ((Fintype.card F : ℤ) - 1) * (N2 (1 : F) : ℤ) =
      ((Fintype.card F : ℤ) - 1) * (Fintype.card F + 1 - (if IsSquare (-1 : F) then 2 else 0)) := by
    have hz : ((Fintype.card F ^ 2 : ℕ) : ℤ) =
        ((1 + (Fintype.card F - 1) * (if IsSquare (-1 : F) then 2 else 0) +
          (Fintype.card F - 1) * N2 (1 : F) : ℕ) : ℤ) := by rw [hsum]
    push_cast [Nat.cast_sub hq1] at hz
    split_ifs at hz ⊢ <;> linear_combination -hz
  have hq2 : (Fintype.card F : ℤ) - 1 ≠ 0 := by
    have := Fintype.one_lt_card (α := F)
    omega
  have key2 := mul_left_cancel₀ hq2 key
  show (N2 (-1 : F) : ℤ) = _
  rw [e, key2]
  split_ifs <;> ring

end SumSquares


section CaseI

variable {F : Type} [Field F] [Fintype F] [DecidableEq F]

def Tcnt (a0 : F) (u0 v0 : Fin 3 → F) : ℕ :=
  (univ.filter fun x : F × (Fin 3 → F) × (Fin 3 → F) =>
    x.1 ^ 2 + dotProduct x.2.1 x.2.2 = -1 ∧
      2 * x.1 * a0 + dotProduct x.2.1 v0 + dotProduct x.2.2 u0 = 0).card

omit [Fintype F] [DecidableEq F] in
lemma cross_zero_iff (u0 u : Fin 3 → F) (hu0 : u0 ≠ 0) :
    crossProduct u0 u = 0 ↔ ∃ l : F, l • u0 = u := by
  constructor
  · intro h
    by_contra hne
    push Not at hne
    exact (crossProduct_ne_zero_iff_linearIndependent (v := u0) (w := u)).mpr
      ((LinearIndependent.pair_iff' hu0).mpr hne) h
  · rintro ⟨l, rfl⟩
    rw [map_smul, cross_self, smul_zero]

def cc (a0 : F) (u0 v0 : Fin 3 → F) (a : F) (u : Fin 3 → F) : ℕ :=
  (univ.filter fun v : Fin 3 → F => dotProduct u0 v = -(2 * a * a0) - dotProduct u v0 ∧
     dotProduct u v = -1 - a ^ 2).card

lemma Tcnt_eq_sum (a0 : F) (u0 v0 : Fin 3 → F) :
    Tcnt a0 u0 v0 = ∑ a : F, ∑ u : Fin 3 → F, cc a0 u0 v0 a u := by
  unfold Tcnt cc
  rw [Finset.card_filter]
  simp only [Fintype.sum_prod_type]
  refine Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun u _ => ?_
  rw [Finset.card_filter]
  refine Finset.sum_congr rfl fun v _ => ?_
  apply if_congr _ rfl rfl
  rw [dotProduct_comm v u0]
  constructor
  · rintro ⟨h1, h2⟩
    exact ⟨by linear_combination h2, by linear_combination h1⟩
  · rintro ⟨h1, h2⟩
    exact ⟨by linear_combination h2, by linear_combination h1⟩

lemma cc_smul (a0 : F) (u0 v0 : Fin 3 → F) (hu0 : u0 ≠ 0) (a l : F) :
    cc a0 u0 v0 a (l • u0) =
      if l * (-(2 * a * a0) - l * dotProduct u0 v0) = -1 - a ^ 2
        then Fintype.card F ^ 2 else 0 := by
  unfold cc
  simp only [smul_dotProduct, smul_eq_mul]
  by_cases hc : l * (-(2 * a * a0) - l * dotProduct u0 v0) = -1 - a ^ 2
  · rw [if_pos hc]
    have : (univ.filter fun v : Fin 3 → F =>
        dotProduct u0 v = -(2 * a * a0) - l * dotProduct u0 v0 ∧
          l * dotProduct u0 v = -1 - a ^ 2) =
        univ.filter fun v : Fin 3 → F =>
          dotProduct u0 v = -(2 * a * a0) - l * dotProduct u0 v0 := by
      apply Finset.filter_congr
      intro v _
      constructor
      · rintro ⟨h1, _⟩; exact h1
      · intro h1
        refine ⟨h1, ?_⟩
        rw [h1]; exact hc
    rw [this]
    exact card_hyperplane u0 hu0 _
  · rw [if_neg hc, Finset.card_eq_zero, Finset.filter_eq_empty_iff]
    rintro v _ ⟨h1, h2⟩
    apply hc
    rw [h1] at h2
    exact h2

lemma sum_u (a0 : F) (u0 v0 : Fin 3 → F) (hu0 : u0 ≠ 0) (a : F) :
    ∑ u : Fin 3 → F, cc a0 u0 v0 a u =
      (∑ l : F, if l * (-(2 * a * a0) - l * dotProduct u0 v0) = -1 - a ^ 2
        then Fintype.card F ^ 2 else 0) +
      (Fintype.card F ^ 3 - Fintype.card F) * Fintype.card F := by
  rw [← Finset.sum_filter_add_sum_filter_not univ (fun u => crossProduct u0 u = 0)]
  have hinj : Function.Injective (fun l : F => l • u0) := by
    intro l m h
    exact smul_left_injective F hu0 h
  have hSp : (univ.filter fun u : Fin 3 → F => crossProduct u0 u = 0) =
      univ.image (fun l : F => l • u0) := by
    ext u
    simp [cross_zero_iff u0 u hu0]
  have hcardSp : (univ.filter fun u : Fin 3 → F => crossProduct u0 u = 0).card = Fintype.card F := by
    rw [hSp, Finset.card_image_of_injective _ hinj]
    simp
  have hcardNot : (univ.filter fun u : Fin 3 → F => ¬ crossProduct u0 u = 0).card
      = Fintype.card F ^ 3 - Fintype.card F := by
    have := Finset.card_filter_add_card_filter_not (s := (univ : Finset (Fin 3 → F)))
      (fun u => crossProduct u0 u = 0)
    rw [hcardSp] at this
    have hc : (univ : Finset (Fin 3 → F)).card = Fintype.card F ^ 3 := by simp
    omega
  congr 1
  · rw [hSp, Finset.sum_image (fun l _ m _ h => hinj h)]
    exact Finset.sum_congr rfl fun l _ => cc_smul a0 u0 v0 hu0 a l
  · have : ∀ u ∈ (univ.filter fun u : Fin 3 → F => ¬ crossProduct u0 u = 0),
        cc a0 u0 v0 a u = Fintype.card F := by
      intro u hu
      simp only [mem_filter, mem_univ, true_and] at hu
      exact card_two_planes u0 u hu _ _
    rw [Finset.sum_congr rfl this, Finset.sum_const, hcardNot, smul_eq_mul]

lemma count_cond (a0 s : F) (hs : a0 ^ 2 + s = -1) :
    (univ.filter fun x : F × F => x.2 * (-(2 * x.1 * a0) - x.2 * s) = -1 - x.1 ^ 2).card =
      (univ.filter fun x : F × F => x.1 ^ 2 + x.2 ^ 2 = -1).card := by
  have hs' : s = -1 - a0 ^ 2 := by linear_combination hs
  apply Finset.card_bij (fun x _ => (x.1 - a0 * x.2, x.2))
  · intro x hx
    simp only [mem_filter, mem_univ, true_and] at hx ⊢
    rw [hs'] at hx
    linear_combination hx
  · intro x _ y _ h
    simp only [Prod.mk.injEq] at h
    obtain ⟨h1, h2⟩ := h
    refine Prod.ext ?_ h2
    rw [h2] at h1
    linear_combination h1
  · intro y hy
    refine ⟨(y.1 + a0 * y.2, y.2), ?_, by simp⟩
    simp only [mem_filter, mem_univ, true_and] at hy ⊢
    rw [hs']
    linear_combination hy

lemma caseI (hF : ringChar F ≠ 2) (a0 : F) (u0 v0 : Fin 3 → F) (hu0 : u0 ≠ 0)
    (h : a0 ^ 2 + dotProduct u0 v0 = -1) :
    (Tcnt a0 u0 v0 : ℤ) = (Fintype.card F : ℤ) ^ 5 -
      (if IsSquare (-1 : F) then 1 else -1) * (Fintype.card F : ℤ) ^ 2 := by
  rw [Tcnt_eq_sum, Finset.sum_congr rfl (fun a _ => sum_u a0 u0 v0 hu0 a), Finset.sum_add_distrib]
  have h1 : ∑ a : F, ∑ l : F, (if l * (-(2 * a * a0) - l * dotProduct u0 v0) = -1 - a ^ 2
        then Fintype.card F ^ 2 else 0) =
      Fintype.card F ^ 2 * (univ.filter fun x : F × F =>
        x.2 * (-(2 * x.1 * a0) - x.2 * dotProduct u0 v0) = -1 - x.1 ^ 2).card := by
    rw [Finset.card_filter, Finset.mul_sum, Fintype.sum_prod_type]
    refine Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun l _ => ?_
    split_ifs <;> simp
  rw [h1, count_cond a0 _ h]
  have h2 := card_neg_one_sumsq (F := F) hF
  have hq : 1 ≤ Fintype.card F := Fintype.card_pos
  have hle : Fintype.card F ≤ Fintype.card F ^ 3 := by
    calc Fintype.card F = Fintype.card F ^ 1 := (pow_one _).symm
      _ ≤ Fintype.card F ^ 3 := Nat.pow_le_pow_right hq (by norm_num)
  push_cast [Nat.cast_sub hle]
  simp only [Finset.sum_const, Finset.card_univ]
  rw [h2]
  ring

end CaseI


section CaseIII

variable {F : Type} [Field F] [Fintype F] [DecidableEq F]

lemma cc_zero (hF : ringChar F ≠ 2) (a0 : F) (ha0 : a0 ≠ 0) (a : F) (u : Fin 3 → F) :
    cc a0 0 0 a u = if a = 0 then (if u = 0 then 0 else Fintype.card F ^ 2) else 0 := by
  have h2 : (2 : F) ≠ 0 := Ring.two_ne_zero hF
  unfold cc
  by_cases ha : a = 0
  · subst ha
    rw [if_pos rfl]
    by_cases hu : u = 0
    · subst hu
      rw [if_pos rfl, Finset.card_eq_zero, Finset.filter_eq_empty_iff]
      rintro v _ ⟨_, h2⟩
      simp at h2
    · rw [if_neg hu]
      have : (univ.filter fun v : Fin 3 → F => dotProduct (0 : Fin 3 → F) v =
          -(2 * (0 : F) * a0) - dotProduct u 0 ∧ dotProduct u v = -1 - (0 : F) ^ 2) =
          univ.filter fun v : Fin 3 → F => dotProduct u v = -1 := by
        apply Finset.filter_congr
        intro v _
        simp
      rw [this]
      exact card_hyperplane u hu _
  · rw [if_neg ha, Finset.card_eq_zero, Finset.filter_eq_empty_iff]
    rintro v _ ⟨h1, _⟩
    simp only [zero_dotProduct, dotProduct_zero, sub_zero] at h1
    have : 2 * a * a0 = 0 := by linear_combination h1
    rcases mul_eq_zero.mp this with h | h
    · rcases mul_eq_zero.mp h with h | h
      · exact h2 h
      · exact ha h
    · exact ha0 h

lemma caseIII (hF : ringChar F ≠ 2) (a0 : F) (h : a0 ^ 2 + dotProduct (0 : Fin 3 → F) 0 = -1) :
    (Tcnt a0 (0 : Fin 3 → F) 0 : ℤ) = (Fintype.card F : ℤ) ^ 5 -
      (if IsSquare (-1 : F) then 1 else -1) * (Fintype.card F : ℤ) ^ 2 := by
  have h' : a0 ^ 2 = -1 := by simpa using h
  have ha0 : a0 ≠ 0 := by
    intro h0
    rw [h0] at h'
    norm_num at h'
  have hsq : IsSquare (-1 : F) := ⟨a0, by rw [← sq]; exact h'.symm⟩
  rw [if_pos hsq, Tcnt_eq_sum, Finset.sum_congr rfl (fun a _ => Finset.sum_congr rfl
    (fun u _ => cc_zero hF a0 ha0 a u))]
  rw [Finset.sum_eq_single (0 : F)]
  · have hne : ∀ u ∈ (univ : Finset (Fin 3 → F)).erase 0,
        (if (0 : F) = 0 then (if u = 0 then 0 else Fintype.card F ^ 2) else 0) =
          Fintype.card F ^ 2 := by
      intro u hu
      rw [if_pos rfl, if_neg (Finset.ne_of_mem_erase hu)]
    rw [← Finset.add_sum_erase univ _ (mem_univ (0 : Fin 3 → F)), Finset.sum_congr rfl hne]
    simp only [if_pos, Finset.sum_const, Finset.card_erase_of_mem (mem_univ _),
      Finset.card_univ, smul_eq_mul, zero_add]
    have hc : Fintype.card (Fin 3 → F) = Fintype.card F ^ 3 := by simp
    have hq : 1 ≤ Fintype.card F ^ 3 := Nat.one_le_pow _ _ Fintype.card_pos
    rw [hc]
    push_cast [Nat.cast_sub hq]
    ring
  · intro a _ ha
    simp [ha]
  · intro h; exact absurd (mem_univ _) h

end CaseIII


section Assembly

variable {F : Type} [Field F] [Fintype F] [DecidableEq F]

lemma Tcnt_swap (a0 : F) (u0 v0 : Fin 3 → F) : Tcnt a0 u0 v0 = Tcnt a0 v0 u0 := by
  unfold Tcnt
  apply Finset.card_bij (fun x _ => (x.1, x.2.2, x.2.1))
  · intro x hx
    simp only [mem_filter, mem_univ, true_and] at hx ⊢
    obtain ⟨h1, h2⟩ := hx
    refine ⟨by rw [dotProduct_comm]; exact h1, by linear_combination h2⟩
  · intro x _ y _ h
    simp only [Prod.mk.injEq] at h
    obtain ⟨h1, h2, h3⟩ := h
    exact Prod.ext h1 (Prod.ext h3 h2)
  · intro y hy
    refine ⟨(y.1, y.2.2, y.2.1), ?_, by simp⟩
    simp only [mem_filter, mem_univ, true_and] at hy ⊢
    obtain ⟨h1, h2⟩ := hy
    refine ⟨by rw [dotProduct_comm]; exact h1, by linear_combination h2⟩

lemma Tcnt_formula (hF : ringChar F ≠ 2) (a0 : F) (u0 v0 : Fin 3 → F)
    (h : a0 ^ 2 + dotProduct u0 v0 = -1) :
    (Tcnt a0 u0 v0 : ℤ) = (Fintype.card F : ℤ) ^ 5 -
      (if IsSquare (-1 : F) then 1 else -1) * (Fintype.card F : ℤ) ^ 2 := by
  by_cases hu : u0 = 0
  · by_cases hv : v0 = 0
    · subst hu; subst hv
      exact caseIII hF a0 h
    · subst hu
      rw [Tcnt_swap]
      exact caseI hF a0 v0 0 hv (by simpa using h)
  · exact caseI hF a0 u0 v0 hu h

omit [Fintype F] [DecidableEq F] in
lemma isImag_iff (hF : ringChar F ≠ 2) (a b : F) (U V : Fin 3 → F) :
    OMA.S_mo_270781.IsImag (a, U, V, b) ↔ b = -a ∧ a ^ 2 + dotProduct U V = -1 := by
  have h2 : (2 : F) ≠ 0 := Ring.two_ne_zero hF
  unfold OMA.S_mo_270781.IsImag OMA.S_mo_270781.conj OMA.S_mo_270781.mul OMA.S_mo_270781.one
  simp only [Prod.mk.injEq, Prod.neg_mk, smul_neg, map_neg, cross_self, dotProduct_neg,
    add_neg_cancel, ne_eq]
  constructor
  · rintro ⟨⟨hb, -, -, -⟩, ⟨h1, -, -, -⟩, -⟩
    refine ⟨hb, ?_⟩
    rw [hb] at h1
    linear_combination -h1
  · rintro ⟨hb, h⟩
    refine ⟨⟨hb, trivial, trivial, by rw [hb]; ring⟩, ⟨?_, by simp, trivial, ?_⟩, ?_⟩
    · rw [hb]; linear_combination -h
    · rw [hb, dotProduct_comm V U]; linear_combination -h
    · rintro ⟨ha, -, -, hb1⟩
      rw [hb, ha] at hb1
      exact h2 (by linear_combination -hb1)

omit [Fintype F] [DecidableEq F] in
lemma perp_iff (a b a0 b0 : F) (U V u0 v0 : Fin 3 → F) (hb : b = -a) (hb0 : b0 = -a0) :
    OMA.S_mo_270781.conj (OMA.S_mo_270781.mul (a, U, V, b) (a0, u0, v0, b0)) =
      -(OMA.S_mo_270781.mul (a, U, V, b) (a0, u0, v0, b0)) ↔
    2 * a * a0 + dotProduct U v0 + dotProduct V u0 = 0 := by
  subst hb hb0
  unfold OMA.S_mo_270781.conj OMA.S_mo_270781.mul
  simp only [Prod.mk.injEq, Prod.neg_mk]
  constructor
  · rintro ⟨h1, -, -, -⟩
    linear_combination h1
  · intro h
    exact ⟨by linear_combination h, trivial, trivial, by linear_combination h⟩

end Assembly

theorem OMA.solution : type_of% @OMA.S_mo_270781.main := by
  intro F _ _ hF u hu
  have : Fintype F := Fintype.ofFinite F
  classical
  obtain ⟨a0, u0, v0, b0⟩ := u
  rw [isImag_iff hF] at hu
  obtain ⟨hb0, h⟩ := hu
  have hcount : Nat.card {x : OMA.S_mo_270781.Oct F //
      OMA.S_mo_270781.IsImag x ∧
        OMA.S_mo_270781.conj (OMA.S_mo_270781.mul x (a0, u0, v0, b0)) =
          -(OMA.S_mo_270781.mul x (a0, u0, v0, b0))} = Tcnt a0 u0 v0 := by
    rw [Nat.card_eq_fintype_card, Fintype.card_subtype]
    unfold Tcnt
    apply Finset.card_bij (fun x _ => (x.1, x.2.1, x.2.2.1))
    · intro x hx
      obtain ⟨a, U, V, b⟩ := x
      simp only [mem_filter, mem_univ, true_and] at hx ⊢
      obtain ⟨hI, hP⟩ := hx
      rw [isImag_iff hF] at hI
      rw [perp_iff a b a0 b0 U V u0 v0 hI.1 hb0] at hP
      exact ⟨hI.2, hP⟩
    · rintro ⟨a, U, V, b⟩ hx ⟨a', U', V', b'⟩ hy hxy
      simp only [mem_filter, mem_univ, true_and] at hx hy
      rw [isImag_iff hF] at hx hy
      simp only [Prod.mk.injEq] at hxy ⊢
      obtain ⟨h1, h2, h3⟩ := hxy
      subst h1 h2 h3
      exact ⟨rfl, rfl, rfl, by rw [hx.1.1, hy.1.1]⟩
    · intro t ht
      refine ⟨(t.1, t.2.1, t.2.2, -t.1), ?_, rfl⟩
      simp only [mem_filter, mem_univ, true_and] at ht ⊢
      obtain ⟨h1, h2⟩ := ht
      exact ⟨(isImag_iff hF _ _ _ _).mpr ⟨rfl, h1⟩,
        (perp_iff _ _ _ _ _ _ _ _ rfl hb0).mpr h2⟩
  rw [hcount, Tcnt_formula hF a0 u0 v0 h, Nat.card_eq_fintype_card]
  have hodd : Fintype.card F % 2 = 1 := FiniteField.odd_card_of_char_ne_two hF
  have hsq := FiniteField.isSquare_neg_one_iff (F := F)
  by_cases hs : IsSquare (-1 : F)
  · have h4 : Fintype.card F % 4 = 1 := by have := hsq.mp hs; omega
    have hodd' : Odd ((Fintype.card F + 1) / 2) := ⟨(Fintype.card F - 1) / 4, by omega⟩
    rw [if_pos hs, hodd'.neg_one_pow]
    ring
  · have h4 : Fintype.card F % 4 = 3 := by
      by_contra hne
      exact hs (hsq.mpr hne)
    have heven : Even ((Fintype.card F + 1) / 2) := ⟨(Fintype.card F + 1) / 4, by omega⟩
    rw [if_neg hs, heven.neg_one_pow]
    ring
