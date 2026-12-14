import OMAStatements.S_mo_138495

/- References:
Paul Monsky, Are these two subspaces of Z/2[[x]] the same?, 2013, https://mathoverflow.net/questions/138495/are-these-two-subspaces-of-mathbbz-2x-the-same
Paul Monsky, Does this space of mod 2 modular forms admit a (Z/8)* degree decomposition?, 2013, https://mathoverflow.net/questions/131653/does-this-space-of-mod-2-modular-forms-admit-a-z-8-degree-decomposition
-/

open OMA.S_mo_138495
open scoped BigOperators Classical

namespace Monsky

-- Choose one sign for the first coordinate and keep the second coordinate positive.
private def admissible (p : ℤ × ℤ) : Prop :=
  p.2 % 2 = 1 ∧ (p.1 + p.2) % 4 = 0

private def norm3 (p : ℤ × ℤ) : ℤ := p.1 ^ 2 + 3 * p.2 ^ 2

-- This reflection preserves the quadratic form on admissible pairs.
private def rotate (p : ℤ × ℤ) : ℤ × ℤ :=
  ((p.1 + 3 * p.2) / 2, (p.1 - p.2) / 2)

private def flip (p : ℤ × ℤ) : ℤ × ℤ := (-p.1, -p.2)

private def mate (p : ℤ × ℤ) : ℤ × ℤ :=
  if 0 < (rotate p).2 then rotate p else flip (rotate p)

private lemma rotate_coordinates {p : ℤ × ℤ} (hp : admissible p) :
    2 * (rotate p).1 = p.1 + 3 * p.2 ∧ 2 * (rotate p).2 = p.1 - p.2 := by
  rcases hp with ⟨ho, hm⟩
  dsimp [rotate]
  omega

private lemma admissible_rotate {p : ℤ × ℤ} (hp : admissible p) :
    admissible (rotate p) := by
  obtain ⟨h₁, h₂⟩ := rotate_coordinates hp
  rcases hp with ⟨ho, hm⟩
  unfold admissible
  omega

private lemma admissible_flip {p : ℤ × ℤ} (hp : admissible p) : admissible (flip p) := by
  rcases hp with ⟨ho, hm⟩
  dsimp [admissible, flip]
  omega

private lemma rotate_rotate {p : ℤ × ℤ} (hp : admissible p) : rotate (rotate p) = p := by
  obtain ⟨h₁, h₂⟩ := rotate_coordinates hp
  obtain ⟨h₃, h₄⟩ := rotate_coordinates (admissible_rotate hp)
  exact Prod.ext (by omega) (by omega)

private lemma rotate_flip {p : ℤ × ℤ} (hp : admissible p) : rotate (flip p) = flip (rotate p) := by
  obtain ⟨h₁, h₂⟩ := rotate_coordinates hp
  obtain ⟨h₃, h₄⟩ := rotate_coordinates (admissible_flip hp)
  dsimp [flip] at h₃ h₄
  exact Prod.ext (by dsimp [flip]; omega) (by dsimp [flip]; omega)

private lemma norm3_rotate {p : ℤ × ℤ} (hp : admissible p) : norm3 (rotate p) = norm3 p := by
  obtain ⟨h₁, h₂⟩ := rotate_coordinates hp
  suffices 4 * norm3 (rotate p) = 4 * norm3 p by omega
  calc
    4 * norm3 (rotate p) = (2 * (rotate p).1)^2 + 3 * (2 * (rotate p).2)^2 := by
      unfold norm3
      ring
    _ = 4 * norm3 p := by rw [h₁, h₂]; unfold norm3; ring

private lemma norm3_flip (p : ℤ × ℤ) : norm3 (flip p) = norm3 p := by
  dsimp [norm3, flip]
  ring

private lemma mate_spec {p : ℤ × ℤ} (hp : admissible p) :
    admissible (mate p) ∧ 0 < (mate p).2 ∧ norm3 (mate p) = norm3 p := by
  have hr := admissible_rotate hp
  by_cases h : 0 < (rotate p).2
  · rw [mate, if_pos h]
    exact ⟨hr, h, norm3_rotate hp⟩
  · rw [mate, if_neg h, norm3_flip]
    refine ⟨admissible_flip hr, ?_, norm3_rotate hp⟩
    have ho := hr.1
    dsimp [flip]
    omega

private lemma mate_mate {p : ℤ × ℤ} (hp : admissible p) (hb : 0 < p.2) :
    mate (mate p) = p := by
  by_cases h : 0 < (rotate p).2
  · unfold mate
    rw [if_pos h, rotate_rotate hp, if_pos hb]
  · unfold mate
    rw [if_neg h, rotate_flip (admissible_rotate hp), rotate_rotate hp,
      if_neg (show ¬ 0 < (flip p).2 by dsimp [flip]; omega)]
    exact Prod.ext (neg_neg _) (neg_neg _)

private lemma mate_fixed {p : ℤ × ℤ} (hp : admissible p) (hb : 0 < p.2) :
    mate p = p ↔ p.1 = -p.2 ∨ p.1 = 3 * p.2 := by
  obtain ⟨h₁, h₂⟩ := rotate_coordinates hp
  constructor
  · intro h
    by_cases hr : 0 < (rotate p).2
    · rw [mate, if_pos hr] at h
      right
      rw [h] at h₂
      omega
    · rw [mate, if_neg hr] at h
      have e := congrArg Prod.snd h
      dsimp [flip] at e
      left
      omega
  · rintro (h | h)
    · have hh : ¬ 0 < (rotate p).2 := by omega
      rw [mate, if_neg hh]
      exact Prod.ext (by dsimp [flip]; omega) (by dsimp [flip]; omega)
    · have hh : 0 < (rotate p).2 := by omega
      rw [mate, if_pos hh]
      exact Prod.ext (by omega) (by omega)

end Monsky

namespace Monsky

private lemma odd_natAbs {b : ℤ} (h : b % 2 = 1) : Odd b.natAbs := by
  rw [Nat.odd_iff]
  omega

private lemma odd_square_nat (k : ℕ) (hk : Odd k) : 0 < k := by
  rcases hk with ⟨j, hj⟩
  omega

private lemma f_coeff (n : ℕ) :
    PowerSeries.coeff n F = if ∃ k : ℕ, Odd k ∧ n = k ^ 2 then 1 else 0 := by
  classical
  simp [F]

private lemma g_coeff (d n : ℕ) (hd : d ≠ 0) :
    PowerSeries.coeff n (G d) = if ∃ k : ℕ, Odd k ∧ n = d * k ^ 2 then 1 else 0 := by
  classical
  by_cases hp : d ∣ n
  · have de : d * (n / d) = n := Nat.mul_div_cancel' hp
    rw [G, PowerSeries.coeff_mk, if_pos hp, f_coeff]
    congr 1
    apply propext
    constructor
    · rintro ⟨k, hk, he⟩
      exact ⟨k, hk, by rw [← he, de]⟩
    · rintro ⟨k, hk, he⟩
      exact ⟨k, hk, Nat.div_eq_of_eq_mul_left (by omega) (by rw [he, mul_comm])⟩
  · rw [G, PowerSeries.coeff_mk, if_neg hp, if_neg]
    rintro ⟨k, hk, rfl⟩
    exact hp (dvd_mul_right _ _)

private lemma sq_f2 (x : ZMod 2) : x ^ 2 = x := by
  fin_cases x
  · change (0 : ZMod 2) ^ 2 = 0
    simp
  · change (1 : ZMod 2) ^ 2 = 1
    simp

private lemma expand_two (f : Series) :
    PowerSeries.expand 2 (by decide) f = f ^ 2 := by
  classical
  ext n
  rw [PowerSeries.coeff_expand, pow_two, PowerSeries.coeff_mul]
  let s := Finset.HasAntidiagonal.antidiagonal n
  let w := fun p : ℕ × ℕ => PowerSeries.coeff p.1 f * PowerSeries.coeff p.2 f
  change _ = ∑ p ∈ s, w p
  rw [← Finset.sum_filter_add_sum_filter_not s (fun p => p.1 = p.2) w]
  have hzero : ∑ p ∈ s.filter (fun p => ¬ p.1 = p.2), w p = 0 := by
    refine Finset.sum_involution (fun p _ => p.swap) ?_ ?_ ?_ ?_
    · intro p hp
      change w p + w p.swap = 0
      have hw : w p.swap = w p := mul_comm _ _
      rw [hw]
      exact CharTwo.add_self_eq_zero _
    · intro p hp _ he
      exact (Finset.mem_filter.mp hp).2 (congrArg Prod.snd he)
    · intro p hp
      simp only [Finset.mem_filter, s, Finset.HasAntidiagonal.mem_antidiagonal, Prod.fst_swap, Prod.snd_swap] at hp ⊢
      exact ⟨by omega, Ne.symm hp.2⟩
    · intros
      rfl
  rw [hzero, add_zero]
  split_ifs with hn
  · let k := n / 2
    have he : k + k = n := by omega
    rw [Finset.sum_eq_single (k, k)]
    · change PowerSeries.coeff k f = _
      simpa [w, ← pow_two] using (sq_f2 (PowerSeries.coeff k f)).symm
    · intro p hp hpne
      simp only [Finset.mem_filter, s, Finset.HasAntidiagonal.mem_antidiagonal] at hp
      exact (hpne (Prod.ext (by omega) (by omega))).elim
    · simp [s, Finset.HasAntidiagonal.mem_antidiagonal, he]
  · symm
    apply Finset.sum_eq_zero
    intro p hp
    simp only [Finset.mem_filter, s, Finset.HasAntidiagonal.mem_antidiagonal] at hp
    exact (hn (by omega)).elim

private lemma expand_four (f : Series) :
    PowerSeries.expand 4 (by decide) f = f ^ 4 := by
  rw [show PowerSeries.expand 4 (by decide) f =
    PowerSeries.expand 2 (by decide) (PowerSeries.expand 2 (by decide) f) from
      PowerSeries.expand_mul 2 (by decide) 2 (by decide) f,
    expand_two, expand_two, ← pow_mul]

private noncomputable def reps (n : ℕ) : Finset (ℤ × ℤ) := by
  classical
  exact ((Finset.Icc (-(n : ℤ)) n) ×ˢ (Finset.Icc 1 (n : ℤ))).filter
    (fun p => admissible p ∧ norm3 p = n)

private lemma mem_reps {n : ℕ} {p : ℤ × ℤ} :
    p ∈ reps n ↔ admissible p ∧ 0 < p.2 ∧ norm3 p = n := by
  classical
  simp only [reps, Finset.mem_filter, Finset.mem_product, Finset.mem_Icc]
  constructor
  · rintro ⟨⟨_, hb, _⟩, ha, hn⟩
    exact ⟨ha, by omega, hn⟩
  · rintro ⟨ha, hb, hn⟩
    have ha' := Int.le_self_sq p.1
    have ha'' := Int.le_self_sq (-p.1)
    have hb' := Int.le_self_sq p.2
    dsimp [norm3] at hn
    refine ⟨⟨⟨?_, ?_⟩, by omega, ?_⟩, ha, hn⟩ <;> nlinarith [sq_nonneg p.1, sq_nonneg p.2]

private lemma signed_odd {a b : ℕ} (ha : Odd a) (hb : Odd b) :
    ∃ t : ℤ, t.natAbs = a ∧ admissible (t, b) := by
  have ha' : (a : ℤ) % 2 = 1 := by rw [Nat.odd_iff] at ha; omega
  have hb' : (b : ℤ) % 2 = 1 := by rw [Nat.odd_iff] at hb; omega
  by_cases h : ((a : ℤ) + b) % 4 = 0
  · exact ⟨a, by simp, hb', h⟩
  · refine ⟨-(a : ℤ), by simp, hb', ?_⟩
    dsimp
    omega

private lemma reps_sum (n : ℕ) :
    PowerSeries.coeff n (F * G 3) = ∑ _ ∈ reps n, (1 : ZMod 2) := by
  classical
  rw [PowerSeries.coeff_mul]
  symm
  refine Finset.sum_bij_ne_zero
    (fun p _ _ => (p.1.natAbs ^ 2, 3 * p.2.natAbs ^ 2)) ?_ ?_ ?_ ?_
  · intro p hp _
    have hn := (mem_reps.mp hp).2.2
    rw [Finset.HasAntidiagonal.mem_antidiagonal]
    exact_mod_cast (show (↑p.1.natAbs : ℤ)^2 + 3 * (↑p.2.natAbs : ℤ)^2 = n by
      simpa only [Int.natAbs_sq, norm3] using hn)
  · intro p hp _ q hq _ h
    obtain ⟨⟨hpo, hpm⟩, hpb, _⟩ := mem_reps.mp hp
    obtain ⟨⟨hqo, hqm⟩, hqb, _⟩ := mem_reps.mp hq
    have ha := congrArg Prod.fst h
    have hb := congrArg Prod.snd h
    dsimp at ha hb
    have ha' : (p.1.natAbs : ℤ) ^ 2 = (q.1.natAbs : ℤ) ^ 2 := by
      exact_mod_cast ha
    have hb' : (p.2.natAbs : ℤ) ^ 2 = (q.2.natAbs : ℤ) ^ 2 := by
      have he : p.2.natAbs ^ 2 = q.2.natAbs ^ 2 := by omega
      exact_mod_cast he
    simp only [Int.natAbs_sq] at ha' hb'
    have he : p.2 = q.2 := by
      rcases sq_eq_sq_iff_eq_or_eq_neg.mp hb' with h | h <;> omega
    apply Prod.ext _ he
    rcases sq_eq_sq_iff_eq_or_eq_neg.mp ha' with h | h <;> omega
  · intro p hp h
    rw [f_coeff, g_coeff 3 _ (by decide)] at h
    split_ifs at h with ha hb <;> try simp at h
    obtain ⟨a, ha, ea⟩ := ha
    obtain ⟨b, hb, eb⟩ := hb
    obtain ⟨t, ht, hto⟩ := signed_odd ha hb
    have hn := Finset.HasAntidiagonal.mem_antidiagonal.mp hp
    refine ⟨(t, (b : ℤ)), mem_reps.mpr ⟨hto, ?_, ?_⟩, one_ne_zero, ?_⟩
    · change (0 : ℤ) < (b : ℤ)
      exact_mod_cast odd_square_nat b hb
    · change t ^ 2 + 3 * (b : ℤ) ^ 2 = n
      rw [← Int.natAbs_sq, ht]
      exact_mod_cast (by omega : a ^ 2 + 3 * b ^ 2 = n)
    · exact Prod.ext (by simpa [ht] using ea.symm) (by simpa using eb.symm)
  · intro p hp _
    obtain ⟨⟨ho, hm⟩, _, _⟩ := mem_reps.mp hp
    have ha : Odd p.1.natAbs := odd_natAbs (by omega)
    have hb : Odd p.2.natAbs := odd_natAbs ho
    simp only [f_coeff, g_coeff 3 _ (by decide), if_pos (show ∃ k : ℕ, Odd k ∧ p.1.natAbs ^ 2 = k ^ 2 from
      ⟨_, ha, rfl⟩), if_pos (show ∃ k : ℕ, Odd k ∧ 3 * p.2.natAbs ^ 2 = 3 * k ^ 2 from
      ⟨_, hb, rfl⟩), mul_one]

end Monsky

namespace Monsky

private lemma slope_sum (n d : ℕ) (c : ℤ) (hd : (d : ℤ) = c ^ 2 + 3)
    (hd0 : d ≠ 0) (hm : ∀ b : ℤ, (c * b + b) % 4 = 0) :
    (∑ _ ∈ (reps n).filter (fun p => p.1 = c * p.2), (1 : ZMod 2)) =
      PowerSeries.coeff n (G d) := by
  rw [g_coeff d n hd0]
  split_ifs with h
  · obtain ⟨k, hk, hnk⟩ := h
    have hko : (k : ℤ) % 2 = 1 := by rw [Nat.odd_iff] at hk; omega
    have hkp : (0 : ℤ) < k := by exact_mod_cast odd_square_nat k hk
    have hq : (c * (k : ℤ), (k : ℤ)) ∈ (reps n).filter (fun p => p.1 = c * p.2) := by
      refine Finset.mem_filter.mpr ⟨mem_reps.mpr ⟨⟨hko, hm _⟩, hkp, ?_⟩, rfl⟩
      have he : (n : ℤ) = (d : ℤ) * (k : ℤ) ^ 2 := by exact_mod_cast hnk
      rw [he, hd]
      dsimp [norm3]
      ring
    refine Finset.sum_eq_single (c * (k : ℤ), (k : ℤ)) ?_ (fun hh => (hh hq).elim)
    intro p hp hne
    obtain ⟨hp, hs⟩ := Finset.mem_filter.mp hp
    obtain ⟨_, hp0, hnp⟩ := mem_reps.mp hp
    have he : (d : ℤ) * p.2 ^ 2 = n := by
      rw [hd, ← hnp]
      dsimp [norm3]
      rw [hs]
      ring
    have hk' : (d : ℤ) * (k : ℤ) ^ 2 = n := by exact_mod_cast hnk.symm
    have hd' : (d : ℤ) ≠ 0 := by exact_mod_cast hd0
    have hsq : p.2 ^ 2 = (k : ℤ) ^ 2 := mul_left_cancel₀ hd' (he.trans hk'.symm)
    have hpk : p.2 = k := by rcases sq_eq_sq_iff_eq_or_eq_neg.mp hsq with h | h <;> omega
    exact (hne (Prod.ext (hs.trans (congrArg (c * ·) hpk)) hpk)).elim
  · apply Finset.sum_eq_zero
    intro p hp
    obtain ⟨hp, hs⟩ := Finset.mem_filter.mp hp
    obtain ⟨ha, _, hnp⟩ := mem_reps.mp hp
    exfalso
    apply h
    refine ⟨p.2.natAbs, odd_natAbs ha.1, ?_⟩
    have he : (d : ℤ) * p.2 ^ 2 = n := by
      rw [hd, ← hnp]
      dsimp [norm3]
      rw [hs]
      ring
    rw [← Int.natAbs_sq] at he
    exact_mod_cast he.symm

private lemma fg_identity_expanded : F * G 3 = G 4 + G 12 := by
  ext n
  rw [map_add, reps_sum]
  classical
  rw [← Finset.sum_filter_add_sum_filter_not (reps n) (fun p => mate p = p) (fun _ => (1 : ZMod 2))]
  have hcancel : (∑ _ ∈ (reps n).filter (fun p => ¬ mate p = p), (1 : ZMod 2)) = 0 := by
    refine Finset.sum_involution (fun p _ => mate p) ?_ ?_ ?_ ?_
    · intros
      exact CharTwo.add_self_eq_zero _
    · intro p hp _
      exact (Finset.mem_filter.mp hp).2
    · intro p hp
      obtain ⟨hp, hne⟩ := Finset.mem_filter.mp hp
      obtain ⟨ha, hb, hn⟩ := mem_reps.mp hp
      obtain ⟨ha', hb', hn'⟩ := mate_spec ha
      refine Finset.mem_filter.mpr ⟨mem_reps.mpr ⟨ha', hb', hn'.trans hn⟩, ?_⟩
      intro he
      exact hne (he.symm.trans (mate_mate ha hb))
    · intro p hp
      obtain ⟨ha, hb, _⟩ := mem_reps.mp (Finset.mem_filter.mp hp).1
      exact mate_mate ha hb
  rw [hcancel, add_zero]
  have hsets : (reps n).filter (fun p => mate p = p) =
    (reps n).filter (fun p => p.1 = (-1) * p.2) ∪
      (reps n).filter (fun p => p.1 = 3 * p.2) := by
    ext p
    by_cases hp : p ∈ reps n
    · obtain ⟨ha, hb, _⟩ := mem_reps.mp hp
      simp [hp, mate_fixed ha hb]
    · simp [hp]
  have hdisj : Disjoint ((reps n).filter (fun p => p.1 = (-1) * p.2))
                         ((reps n).filter (fun p => p.1 = 3 * p.2)) := by
    rw [Finset.disjoint_left]
    intro p hp hq
    obtain ⟨hp, h₁⟩ := Finset.mem_filter.mp hp
    have h₂ := (Finset.mem_filter.mp hq).2
    have hb := (mem_reps.mp hp).2.1
    omega
  rw [hsets, Finset.sum_union hdisj,
    slope_sum n 4 (-1) (by norm_num) (by decide) (by intro b; omega),
    slope_sum n 12 3 (by norm_num) (by decide) (by intro b; omega)]

private lemma expand_F (d : ℕ) (hd : d ≠ 0) : PowerSeries.expand d hd F = G d := by
  ext n
  rw [PowerSeries.coeff_expand, G, PowerSeries.coeff_mk]

private lemma cubic_expand : PowerSeries.expand 3 (by decide) (G 3) = G 9 := by
  rw [← expand_F 3 (by decide), ← PowerSeries.expand_mul]
  exact expand_F 9 (by decide)

private lemma fg_identity : F * G 3 = F ^ 4 + (G 3) ^ 4 := by
  rw [← expand_four, ← expand_four, expand_F, ← expand_F 3 (by decide),
    ← PowerSeries.expand_mul, expand_F 12, expand_F 3]
  exact fg_identity_expanded

private lemma gh_identity : G 3 * G 9 = (G 3) ^ 4 + (G 9) ^ 4 := by
  have h := congrArg (PowerSeries.expand 3 (by decide)) fg_identity
  simpa only [map_mul, map_add, map_pow, expand_F, cubic_expand] using h

end Monsky

open OMA.S_mo_138495 Polynomial
open scoped IntermediateField

noncomputable local instance : Algebra (ZMod 2) SeriesField :=
  ((algebraMap Series SeriesField).comp PowerSeries.C).toAlgebra

namespace Monsky

private noncomputable def quartic {R : Type*} [CommRing R] (g : R) : R[X] :=
  X ^ 4 + C g * X + C (g ^ 4)

private lemma quartic_degree {R : Type*} [CommRing R] [Nontrivial R] (g : R) :
    (quartic g).natDegree = 4 := by
  unfold quartic
  have h₁ : (C g * X).natDegree ≤ 1 := (natDegree_mul_le).trans (by simp)
  have hd : (X ^ 4 + C g * X : R[X]).natDegree = 4 := by
    rw [natDegree_add_eq_left_of_natDegree_lt (by simpa using (show (C g * X).natDegree < 4 by omega))]
    simp
  rw [natDegree_add_eq_left_of_natDegree_lt (by rw [natDegree_C, hd]; decide), hd]

private lemma quartic_monic {R : Type*} [CommRing R] [Nontrivial R] (g : R) :
    (quartic g).Monic := by
  rw [Monic.def, leadingCoeff, quartic_degree]
  simp only [quartic, coeff_add, coeff_X_pow, coeff_C_mul, coeff_X, coeff_C] <;> norm_num

private lemma f2_cases (x : ZMod 2) : x = 0 ∨ x = 1 := by
  fin_cases x
  · exact Or.inl rfl
  · exact Or.inr rfl

private lemma quartic_f2_irreducible : Irreducible (quartic (1 : ZMod 2)) := by
  rw [irreducible_iff]
  constructor
  · intro h
    have z := natDegree_eq_zero_of_isUnit h
    rw [quartic_degree] at z
    omega
  intro p q hpq
  by_contra h
  push Not at h
  have hp : p ≠ 0 := by
    intro hz
    have he := (quartic_monic (1 : ZMod 2)).ne_zero
    exact he (by simp [hpq, hz])
  have hq : q ≠ 0 := by
    intro hz
    have he := (quartic_monic (1 : ZMod 2)).ne_zero
    exact he (by simp [hpq, hz])
  have hm (r : (ZMod 2)[X]) (hr : r ≠ 0) : r.Monic := by
    rcases f2_cases r.leadingCoeff with hz | ho
    · exact (hr (leadingCoeff_eq_zero.mp hz)).elim
    · exact ho
  have hpos (r : (ZMod 2)[X]) (hr : r.Monic) (hu : ¬ IsUnit r) : 0 < r.natDegree :=
    hr.natDegree_pos.mpr (fun he => hu (he ▸ isUnit_one))
  have hdp := hpos p (hm p hp) h.1
  have hdq := hpos q (hm q hq) h.2
  have hsum : p.natDegree + q.natDegree = 4 := by
    rw [← natDegree_mul hp hq, ← hpq, quartic_degree]
  have hnoroot (a : ZMod 2) : (quartic 1).eval a ≠ 0 := by
    rcases f2_cases a with rfl | rfl
    · simp [quartic]
    · simpa [quartic] using (show (1 + 1 + 1 : ZMod 2) ≠ 0 by decide)
  have hnp (a : ZMod 2) : p.eval a ≠ 0 := by
    intro hz
    exact hnoroot a (by simp [hpq, hz])
  have hnq (a : ZMod 2) : q.eval a ≠ 0 := by
    intro hz
    exact hnoroot a (by simp [hpq, hz])
  have hnotone (r : (ZMod 2)[X]) (hr : r.Monic) (hn : ∀ a : ZMod 2, r.eval a ≠ 0) :
      r.natDegree ≠ 1 := by
    intro he
    have heq := hr.eq_X_add_C he
    have hz : (r.coeff 0 : ZMod 2) + r.coeff 0 = 0 := CharTwo.add_self_eq_zero _
    have hv : (X + C (r.coeff 0)).eval (r.coeff 0) = 0 := by
      simpa only [eval_add, eval_X, eval_C] using hz
    exact hn _ ((congrArg (eval (r.coeff 0)) heq).trans hv)
  have htwo (r : (ZMod 2)[X]) (hr : r.Monic) (hn : ∀ a : ZMod 2, r.eval a ≠ 0)
      (hd : r.natDegree = 2) : r = X ^ 2 + X + 1 := by
    have hc : r.coeff 2 = 1 := by simpa only [hd] using hr.coeff_natDegree
    have h0 : r.coeff 0 = 1 := by
      rcases f2_cases (r.coeff 0) with hz | ho
      · exact (hn 0 (by simpa only [coeff_zero_eq_eval_zero] using hz)).elim
      · exact ho
    have he : r = X ^ 2 + C (r.coeff 1) * X + 1 := by
      ext i
      have hf : ∀ j > 2, r.coeff j = 0 := fun j hj => coeff_eq_zero_of_natDegree_lt (by omega)
      rcases i with _ | i
      · simp [h0]
      rcases i with _ | i
      · simp [coeff_X_pow, coeff_one]
      rcases i with _ | i
      · simp [hc, coeff_X_pow, coeff_one]
      · have hz := hf (i + 1 + 1 + 1) (by omega)
        simp [hz, coeff_X_pow, coeff_one, coeff_X]
    have h1 : r.coeff 1 = 1 := by
      rcases f2_cases (r.coeff 1) with hz | ho
      · exact (hn 1 (by rw [he, hz]; simp [show (1 + 1 : ZMod 2) = 0 by decide])).elim
      · exact ho
    simpa [h1] using he
  have hp2 : p.natDegree = 2 := by have := hnotone p (hm p hp) hnp; have := hnotone q (hm q hq) hnq; omega
  have hq2 : q.natDegree = 2 := by omega
  rw [htwo p (hm p hp) hnp hp2, htwo q (hm q hq) hnq hq2, ← pow_two] at hpq
  have hc := congrArg (fun r : (ZMod 2)[X] => r.coeff 1) hpq
  rw [add_pow_char, add_pow_char] at hc
  simp [quartic, coeff_X_pow, ← pow_mul] at hc

end Monsky

namespace Monsky

private abbrev K := ↥(baseField 3)
private abbrev E := ↥(extensionField 3)

private noncomputable def fg : Series →ₐ[ZMod 2] SeriesField :=
  { algebraMap Series SeriesField with commutes' := fun _ => rfl }

private noncomputable def gK : K :=
  ⟨inFractionField (G 3), IntermediateField.subset_adjoin (ZMod 2) _ (Set.mem_singleton _)⟩

private noncomputable def fE : E :=
  ⟨inFractionField F, IntermediateField.subset_adjoin K _ (Set.mem_singleton _)⟩

private lemma aeval_series_inj {g : Series} (hg : g ≠ 0)
    (hc : PowerSeries.constantCoeff g = 0) :
    Function.Injective (aeval g : (ZMod 2)[X] →ₐ[ZMod 2] Series) := by
  let f : (ZMod 2)[X] →ₐ[ZMod 2] Series := aeval g
  have hf : Function.Injective f.toRingHom := (RingHom.injective_iff_ker_eq_bot f.toRingHom).mpr (by
    ext p
    change (aeval g) p = 0 ↔ p = 0
    constructor
    · intro hp
      by_contra hn
      have hAlg : IsAlgebraic (ZMod 2) g := ⟨p, hn, hp⟩
      have hu := (hAlg.isIntegral.isUnit hg).map PowerSeries.constantCoeff
      rw [hc] at hu
      exact not_isUnit_zero hu
    · rintro rfl
      exact map_zero _)
  exact hf

private lemma aeval_gK_inj (hg : G 3 ≠ 0) (hc : PowerSeries.constantCoeff (G 3) = 0) :
    Function.Injective (aeval gK : (ZMod 2)[X] →ₐ[ZMod 2] K) := by
  intro p q h
  apply aeval_series_inj hg hc
  apply IsFractionRing.injective Series SeriesField
  change fg ((aeval (G 3)) p) = fg ((aeval (G 3)) q)
  rw [← aeval_algHom_apply fg, ← aeval_algHom_apply fg]
  have hh := congrArg (baseField 3).val h
  have he : (baseField 3).val gK = fg (G 3) := rfl
  simpa only [← aeval_algHom_apply (baseField 3).val, he] using hh

private lemma aeval_gK_div (z : K) :
    ∃ p q : (ZMod 2)[X], z = aeval gK p / aeval gK q := by
  obtain ⟨p, q, hpq⟩ := (IntermediateField.mem_adjoin_simple_iff (ZMod 2) (z : SeriesField)).mp z.2
  refine ⟨p, q, Subtype.ext ?_⟩
  change (z : SeriesField) = ((aeval gK p : K) : SeriesField) / ((aeval gK q : K) : SeriesField)
  have hEval (r : (ZMod 2)[X]) :
      aeval (inFractionField (G 3)) r = ((aeval gK r : K) : SeriesField) :=
    aeval_algHom_apply (baseField 3).val gK r
  rw [← hEval, ← hEval]
  exact hpq

private lemma quartic_poly_irreducible : Irreducible (quartic (X : (ZMod 2)[X])) := by
  refine (quartic_monic _).irreducible_of_irreducible_map (evalRingHom 1) _ ?_
  simpa only [quartic, Polynomial.map_add, Polynomial.map_mul, Polynomial.map_pow,
    Polynomial.map_X, Polynomial.map_C, coe_evalRingHom, eval_X, eval_pow] using quartic_f2_irreducible

private lemma cubic_poly_irreducible : Irreducible ((X ^ 3 - C X) : ((ZMod 2)[X])[X]) := by
  let I : Ideal ((ZMod 2)[X]) := Ideal.span {(X : (ZMod 2)[X])}
  let p : ((ZMod 2)[X])[X] := X ^ 3 - C X
  have hmon : p.Monic := monic_X_pow_sub_C _ (by decide)
  have hdeg : p.degree = 3 := by
    rw [degree_eq_natDegree hmon.ne_zero, show p.natDegree = 3 from natDegree_X_pow_sub_C] <;> rfl
  have hprime : I.IsPrime := (Ideal.span_singleton_prime (by simp)).mpr prime_X
  have hX : (X : (ZMod 2)[X]) ∈ I := Ideal.subset_span (Set.mem_singleton _)
  refine irreducible_of_eisenstein_criterion hprime ?_ ?_ ?_ ?_ hmon.isPrimitive
  · rw [hmon.leadingCoeff]
    exact (Ideal.ne_top_iff_one I).mp hprime.ne_top
  · intro i hi
    rw [hdeg] at hi
    have hi' : i < 3 := WithBot.coe_lt_coe.mp hi
    simp only [p, coeff_sub, coeff_X_pow, if_neg (ne_of_lt hi'), zero_sub, coeff_C]
    split_ifs
    · exact I.neg_mem hX
    · simp
  · rw [hdeg]
    decide
  · simp only [p, coeff_sub, coeff_X_pow, show (0 : ℕ) ≠ 3 by decide, if_false, coeff_C_zero, zero_sub]
    intro hh
    have hpos : (X : (ZMod 2)[X]) ∈ I ^ 2 := by simpa using (I ^ 2).neg_mem hh
    have hv : (X : (ZMod 2)[X]) ^ 2 ∣ X := by
      simpa only [I, Ideal.span_singleton_pow, Ideal.mem_span_singleton] using hpos
    have hz := (X_pow_dvd_iff.mp hv) 1 (by decide)
    simp at hz

-- Evaluation at G identifies the base field with the fraction field of a polynomial ring.
private lemma base_irreducibles (hg : G 3 ≠ 0) (hc : PowerSeries.constantCoeff (G 3) = 0) :
    Irreducible (quartic gK) ∧ Irreducible ((X ^ 3 - C gK) : K[X]) := by
  letI : Algebra ((ZMod 2)[X]) K := (aeval gK).toRingHom.toAlgebra
  letI : FaithfulSMul ((ZMod 2)[X]) K := (faithfulSMul_iff_algebraMap_injective _ _).mpr
    (aeval_gK_inj hg hc)
  letI : IsFractionRing ((ZMod 2)[X]) K := IsFractionRing.of_field _ _ aeval_gK_div
  have hX : algebraMap ((ZMod 2)[X]) K X = gK := aeval_X gK
  have h₁ := ((quartic_monic (X : (ZMod 2)[X])).irreducible_iff_irreducible_map_fraction_map
    (K := K)).mp quartic_poly_irreducible
  have h₂ := ((monic_X_pow_sub_C (X : (ZMod 2)[X]) (n := 3) (by decide)).irreducible_iff_irreducible_map_fraction_map
    (K := K)).mp cubic_poly_irreducible
  constructor
  · simpa only [quartic, Polynomial.map_add, Polynomial.map_mul, Polynomial.map_pow,
      Polynomial.map_X, Polynomial.map_C, map_pow, hX] using h₁
  · simpa only [Polynomial.map_sub, Polynomial.map_pow, Polynomial.map_X, Polynomial.map_C, hX] using h₂

end Monsky

namespace Monsky

private lemma fraction_inj : Function.Injective inFractionField :=
  IsFractionRing.injective Series SeriesField

private lemma base_mem : inFractionField (G 3) ∈ extensionField 3 :=
  (extensionField 3).algebraMap_mem gK

private noncomputable def gE : E := algebraMap K E gK

private lemma quartic_aeval_zero_of {R : Type*} [CommRing R] [Algebra R SeriesField]
    (g : R) (hg : algebraMap R SeriesField g = inFractionField (G 3))
    (hf : F ^ 4 + (G 3) ^ 4 = F * G 3) :
    aeval (inFractionField F) (quartic g) = 0 := by
  letI : CharP SeriesField 2 := CharP.of_ringHom_of_ne_zero (algebraMap (ZMod 2) SeriesField) 2 (by decide)
  have hh := congrArg (algebraMap Series SeriesField) hf
  change inFractionField (F ^ 4 + (G 3) ^ 4) = inFractionField (F * G 3) at hh
  have he : inFractionField F ^ 4 + inFractionField (G 3) ^ 4 =
      inFractionField F * inFractionField (G 3) := by
    simpa only [inFractionField, map_add, map_pow, map_mul] using hh
  simp only [quartic, map_add, map_pow, aeval_X, map_mul, aeval_C, hg]
  rw [add_right_comm, he, mul_comm (inFractionField (G 3))]
  exact CharTwo.add_self_eq_zero _

private lemma quartic_aeval_zero (hf : F ^ 4 + (G 3) ^ 4 = F * G 3) :
    aeval (inFractionField F) (quartic gK) = 0 :=
  quartic_aeval_zero_of gK rfl hf

private lemma extension_minpoly (hg : G 3 ≠ 0) (hc : PowerSeries.constantCoeff (G 3) = 0)
    (hf : F ^ 4 + (G 3) ^ 4 = F * G 3) :
    IsIntegral K (inFractionField F) ∧ (minpoly K (inFractionField F)).natDegree = 4 := by
  refine ⟨⟨quartic gK, quartic_monic _, quartic_aeval_zero hf⟩, ?_⟩
  rw [← minpoly.eq_of_irreducible_of_monic (base_irreducibles hg hc).1 (quartic_aeval_zero hf)
    (quartic_monic _), quartic_degree]

private lemma minpoly_degree_dvd {k l : Type*} [Field k] [Field l] [Algebra k l]
    (x : l) (hx : IsIntegral k x) : (minpoly k x).natDegree ∣ Module.finrank k l := by
  refine ⟨Module.finrank ↥k⟮x⟯ l, ?_⟩
  rw [← IntermediateField.adjoin.finrank hx, Module.finrank_mul_finrank]

private lemma cube_outside (hg : G 3 ≠ 0) (hc : PowerSeries.constantCoeff (G 3) = 0)
    (hf : F ^ 4 + (G 3) ^ 4 = F * G 3) {u : SeriesField}
    (hu : u ^ 3 = inFractionField (G 3)) :
    u ∉ extensionField 3 := by
  intro huE
  obtain ⟨hi, hd⟩ := extension_minpoly hg hc hf
  letI : FiniteDimensional K E := IntermediateField.adjoin.finiteDimensional hi
  have hrank : Module.finrank K E = 4 := (IntermediateField.adjoin.finrank hi).trans hd
  let x : E := ⟨u, huE⟩
  let p : K[X] := X ^ 3 - C gK
  have hp : p.Monic := monic_X_pow_sub_C _ (by decide)
  have hEval : aeval x p = 0 := by
    apply (extensionField 3).val.injective
    simp only [p, map_sub, map_pow, aeval_X, aeval_C, map_zero]
    change u ^ 3 - inFractionField (G 3) = 0
    rw [hu, sub_self]
  have hx : IsIntegral K x := ⟨p, hp, hEval⟩
  have hmin := minpoly.eq_of_irreducible_of_monic (base_irreducibles hg hc).2 hEval hp
  have hdiv := minpoly_degree_dvd x hx
  rw [← hmin, hrank, show p.natDegree = 3 from natDegree_X_pow_sub_C] at hdiv
  omega

-- Multiplication by the witness has zero diagonal in the power basis.
private lemma trace_in_quartic_power_basis {k l : Type*} [Field k] [Field l] [Algebra k l]
    (pb : PowerBasis k l) (hdim : pb.dim = 4) (g : k)
    (h4 : pb.gen ^ 4 = (algebraMap k l g) * pb.gen + (algebraMap k l g) ^ 4) :
    Algebra.trace k l (pb.gen ^ 2 * algebraMap k l g) = 0 := by
  let f := pb.gen
  let gL := algebraMap k l g
  change Algebra.trace k l (f ^ 2 * gL) = 0
  let b : Module.Basis (Fin 4) k l := pb.basis.reindex (finCongr hdim)
  have hb (i : Fin 4) : b i = f ^ (i : ℕ) := by
    rw [Module.Basis.reindex_apply, pb.basis_eq_pow] <;> rfl
  have hoff {i j : Fin 4} (hij : j ≠ i) : b.repr (f ^ (j : ℕ)) i = 0 := by
    rw [← hb j, Module.Basis.repr_self_apply]
    simp [hij]
  rw [Algebra.trace_eq_matrix_trace b, Matrix.trace]
  refine Finset.sum_eq_zero fun i _ => ?_
  rw [Matrix.diag_apply, Algebra.leftMulMatrix_apply, LinearMap.toMatrix_apply]
  change b.repr ((f ^ 2 * gL) * b i) i = 0
  rw [hb]
  have hrewrite : (f ^ 2 * gL) * f ^ (i : ℕ) = g • f ^ (2 + (i : ℕ)) := by
    rw [Algebra.smul_def, pow_add]
    change f ^ 2 * gL * f ^ (i : ℕ) = gL * (f ^ 2 * f ^ (i : ℕ))
    ac_rfl
  rw [hrewrite, map_smul, Finsupp.smul_apply, smul_eq_mul]
  suffices hz : b.repr (f ^ (2 + (i : ℕ))) i = 0 by rw [hz, mul_zero]
  fin_cases i
  · exact hoff (i := 0) (j := 2) (by decide)
  · exact hoff (i := 1) (j := 3) (by decide)
  · change b.repr (f ^ 4) 2 = 0
    rw [h4, map_add, Finsupp.add_apply]
    have h₁ : b.repr (gL * f) 2 = 0 := by
      change b.repr ((algebraMap k l g) * f) 2 = 0
      rw [← Algebra.smul_def, map_smul, Finsupp.smul_apply]
      have hh := hoff (i := 2) (j := 1) (by decide)
      change b.repr (f ^ 1) 2 = 0 at hh
      rw [pow_one] at hh
      rw [hh, smul_zero]
    have h₂ : b.repr (gL ^ 4) 2 = 0 := by
      change b.repr ((algebraMap k l g) ^ 4) 2 = 0
      rw [← map_pow, ← mul_one (algebraMap k l (g ^ 4)), ← Algebra.smul_def, map_smul,
        Finsupp.smul_apply]
      have hh := hoff (i := 2) (j := 0) (by decide)
      change b.repr (f ^ 0) 2 = 0 at hh
      rw [pow_zero] at hh
      rw [hh, smul_zero]
    rw [h₁, h₂, add_zero]
  · change b.repr (f ^ 5) 3 = 0
    rw [pow_succ, h4, add_mul, mul_assoc (gL : l), ← pow_two, map_add, Finsupp.add_apply]
    have h₁ : b.repr (gL * f ^ 2) 3 = 0 := by
      change b.repr ((algebraMap k l g) * f ^ 2) 3 = 0
      rw [← Algebra.smul_def, map_smul, Finsupp.smul_apply]
      have hh : b.repr (f ^ (2 : ℕ)) (3 : Fin 4) = 0 := hoff (i := 3) (j := 2) (by decide)
      rw [hh, smul_zero]
    have h₂ : b.repr (gL ^ 4 * f) 3 = 0 := by
      change b.repr ((algebraMap k l g) ^ 4 * f) 3 = 0
      rw [← map_pow, ← Algebra.smul_def, map_smul, Finsupp.smul_apply]
      have hh := hoff (i := 3) (j := 1) (by decide)
      change b.repr (f ^ 1) 3 = 0 at hh
      rw [pow_one] at hh
      rw [hh, smul_zero]
    rw [h₁, h₂, add_zero]

private lemma trace_f_sq_mul_g
    (hg : G 3 ≠ 0) (hc : PowerSeries.constantCoeff (G 3) = 0)
    (hf : F ^ 4 + (G 3) ^ 4 = F * G 3) :
    Algebra.trace K E (fE ^ 2 * gE) = 0 := by
  letI : CharP SeriesField 2 := CharP.of_ringHom_of_ne_zero (algebraMap (ZMod 2) SeriesField) 2 (by decide)
  obtain ⟨hi, hd⟩ := extension_minpoly hg hc hf
  let pb : PowerBasis K E := IntermediateField.adjoin.powerBasis hi
  have hdim : pb.dim = 4 := (IntermediateField.adjoin.powerBasis_dim hi).trans hd
  have hgen : pb.gen = fE := by
    apply Subtype.ext
    rfl
  have h4 : fE ^ 4 = gE * fE + gE ^ 4 := by
    apply (extensionField 3).val.injective
    simp only [map_pow, map_mul, map_add]
    change inFractionField F ^ 4 = inFractionField (G 3) * inFractionField F +
      inFractionField (G 3) ^ 4
    have he := congrArg (fun t => (algebraMap Series SeriesField) t) hf
    simp only [map_add, map_pow, map_mul] at he
    change inFractionField F ^ 4 + inFractionField (G 3) ^ 4 =
      inFractionField F * inFractionField (G 3) at he
    rw [mul_comm (inFractionField (G 3)), ← he, add_assoc, CharTwo.add_self_eq_zero, add_zero]
  have hp : pb.gen ^ 4 = (algebraMap K E gK) * pb.gen + (algebraMap K E gK) ^ 4 := by
    rw [hgen]
    exact h4
  simpa only [hgen, gE] using trace_in_quartic_power_basis pb hdim gK hp

end Monsky

namespace Monsky

local instance : CharP Series 2 :=
  CharP.of_ringHom_of_ne_zero (PowerSeries.C (R := ZMod 2)) 2 (by decide)

private lemma f_nonzero_coeff {n : ℕ} (h : PowerSeries.coeff n F ≠ 0) :
    ∃ k : ℕ, Odd k ∧ n = k ^ 2 := by
  rw [f_coeff] at h
  split_ifs at h with hh
  · exact hh
  · exact (h rfl).elim

private lemma g_nonzero_coeff {d n : ℕ} (hd : d ≠ 0) (h : PowerSeries.coeff n (G d) ≠ 0) :
    ∃ k : ℕ, Odd k ∧ n = d * k ^ 2 := by
  rw [g_coeff d n hd] at h
  split_ifs at h with hh
  · exact hh
  · exact (h rfl).elim

private lemma g_constant_zero : PowerSeries.constantCoeff (G 3) = 0 := by
  rw [← PowerSeries.coeff_zero_eq_constantCoeff, g_coeff 3 0 (by decide), if_neg]
  rintro ⟨k, hk, he⟩
  have hs : 0 < k ^ 2 := pow_pos (odd_square_nat k hk) _
  omega

private lemma g_nonzero : G 3 ≠ 0 := by
  intro h
  have hn : ∃ k : ℕ, Odd k ∧ 3 = 3 * k ^ 2 := ⟨1, by decide, by decide⟩
  have e := congrArg (PowerSeries.coeff 3) h
  rw [g_coeff 3 3 (by decide), if_pos hn, map_zero] at e
  exact one_ne_zero e

private lemma f_plus_h_nonzero : F + G 9 ≠ 0 := by
  intro h
  have hn : ∃ k : ℕ, Odd k ∧ 1 = k ^ 2 := ⟨1, by decide, by decide⟩
  have hh : ¬ ∃ k : ℕ, Odd k ∧ 1 = 9 * k ^ 2 := by
    rintro ⟨k, hk, he⟩
    omega
  have e := congrArg (PowerSeries.coeff 1) h
  rw [map_add, f_coeff, if_pos hn, g_coeff 9 1 (by decide), if_neg hh, add_zero, map_zero] at e
  exact one_ne_zero e

private lemma product_coeff_ne_zero {s t : Series} {n : ℕ}
    (h : PowerSeries.coeff n (s * t) ≠ 0) :
    ∃ i j : ℕ, i + j = n ∧ PowerSeries.coeff i s ≠ 0 ∧ PowerSeries.coeff j t ≠ 0 := by
  rw [PowerSeries.coeff_mul] at h
  obtain ⟨p, hp, hn⟩ := Finset.exists_ne_zero_of_sum_ne_zero h
  exact ⟨p.1, p.2, Finset.HasAntidiagonal.mem_antidiagonal.mp hp, (mul_ne_zero_iff.mp hn).1,
    (mul_ne_zero_iff.mp hn).2⟩

private lemma f_mod_three_proj (n : ℕ) (hn : 3 ∣ n) :
    PowerSeries.coeff n F = PowerSeries.coeff n (G 9) := by
  rw [f_coeff, g_coeff 9 n (by decide)]
  congr 1
  apply propext
  constructor
  · rintro ⟨k, hk, rfl⟩
    obtain ⟨l, hl⟩ := Nat.prime_three.dvd_of_dvd_pow hn
    refine ⟨l, ?_, ?_⟩
    · rw [Nat.odd_iff] at hk ⊢
      omega
    · rw [hl]
      ring
  · rintro ⟨l, hl, rfl⟩
    refine ⟨3 * l, ?_, by ring⟩
    rw [Nat.odd_iff] at hl ⊢
    omega

private lemma f_plus_h_support {n : ℕ} (hn : PowerSeries.coeff n (F + G 9) ≠ 0) :
    n % 3 = 1 := by
  rw [map_add] at hn
  have hnd : ¬ 3 ∣ n := by
    intro hd
    rw [f_mod_three_proj n hd, CharTwo.add_self_eq_zero] at hn
    exact hn rfl
  have hh : PowerSeries.coeff n (G 9) = 0 := by
    by_contra hz
    obtain ⟨k, _, rfl⟩ := g_nonzero_coeff (by decide) hz
    exact hnd ⟨3 * k ^ 2, by ring⟩
  rw [hh, add_zero] at hn
  obtain ⟨k, _, rfl⟩ := f_nonzero_coeff hn
  have hk : ¬ 3 ∣ k := fun h => hnd (dvd_pow h (by decide))
  have hm : k % 3 = 1 ∨ k % 3 = 2 := by
    have hz := Nat.mod_lt k (by decide : 0 < 3)
    omega
  rw [Nat.pow_mod]
  rcases hm with h | h <;> rw [h] <;> decide

private lemma gh_square_support :
    supportedOn 3 IsSquare ((G 9) ^ 2 * G 3) := by
  intro n hn
  rw [pow_two] at hn
  obtain ⟨i, j, hsum, hi, hj⟩ := product_coeff_ne_zero hn
  obtain ⟨a, b, hab, ha, hb⟩ := product_coeff_ne_zero hi
  obtain ⟨ka, _, ea⟩ := g_nonzero_coeff (by decide) ha
  obtain ⟨kb, _, eb⟩ := g_nonzero_coeff (by decide) hb
  obtain ⟨kj, _, ej⟩ := g_nonzero_coeff (by decide) hj
  have he : (n : ZMod 3) = 0 := (ZMod.natCast_eq_zero_iff n 3).mpr (by omega)
  rw [he]
  exact ⟨0, by simp⟩

private lemma not_square_two : ¬ IsSquare (2 : ZMod 3) := by
  rintro ⟨x, hx⟩
  fin_cases x
  · exact (by decide : (2 : ZMod 3) ≠ 0 * 0) hx
  · exact (by decide : (2 : ZMod 3) ≠ 1 * 1) hx
  · exact (by decide : (2 : ZMod 3) ≠ 2 * 2) hx

private lemma remainder_support :
    supportedOn 3 (fun r => ¬ IsSquare r) ((F + G 9) ^ 2 * G 3) := by
  intro n hn
  rw [pow_two] at hn
  obtain ⟨i, j, hsum, hi, hj⟩ := product_coeff_ne_zero hn
  obtain ⟨a, b, hab, ha, hb⟩ := product_coeff_ne_zero hi
  have ha' := f_plus_h_support ha
  have hb' := f_plus_h_support hb
  obtain ⟨kj, _, ej⟩ := g_nonzero_coeff (by decide) hj
  have hmod : n % 3 = 2 := by omega
  have he : (n : ZMod 3) = 2 := (ZMod.natCast_eq_natCast_iff n 2 3).mpr hmod
  rw [he]
  exact not_square_two

-- The two disjoint residue conditions uniquely determine the summands.
private lemma forced_component {a b : Series} (ha : supportedOn 3 IsSquare a)
    (hb : supportedOn 3 (fun r => ¬ IsSquare r) b) (hsum : a + b = F ^ 2 * G 3) :
    a = (G 9) ^ 2 * G 3 := by
  have hsplit : (G 9) ^ 2 * G 3 + (F + G 9) ^ 2 * G 3 = F ^ 2 * G 3 := by
    rw [add_pow_char F (G 9) 2, ← add_mul]
    have he : (G 9) ^ 2 + (F ^ 2 + (G 9) ^ 2) = F ^ 2 := by
      calc
        _ = F ^ 2 + ((G 9) ^ 2 + (G 9) ^ 2) := by ac_rfl
        _ = F ^ 2 := by rw [CharTwo.add_self_eq_zero, add_zero]
    rw [he]
  ext n
  by_cases hs : IsSquare (n : ZMod 3)
  · have hb0 : PowerSeries.coeff n b = 0 := by
      by_contra h
      exact (hb n h) hs
    have hd0 : PowerSeries.coeff n ((F + G 9) ^ 2 * G 3) = 0 := by
      by_contra h
      exact (remainder_support n h) hs
    have he := congrArg (PowerSeries.coeff n) (hsum.trans hsplit.symm)
    simpa only [map_add, hb0, hd0, add_zero] using he
  · have ha0 : PowerSeries.coeff n a = 0 := by
      by_contra h
      exact hs (ha n h)
    have hc0 : PowerSeries.coeff n ((G 9) ^ 2 * G 3) = 0 := by
      by_contra h
      exact hs (gh_square_support n h)
    simp only [ha0, hc0]

-- The forced component would put a cubic subextension inside the quartic extension.
private lemma component_outside :
    inFractionField ((G 9) ^ 2 * G 3) ∉ extensionField 3 := by
  intro hin
  letI : CharP SeriesField 2 := CharP.of_ringHom_of_ne_zero (algebraMap (ZMod 2) SeriesField) 2 (by decide)
  have hg0 : inFractionField (G 3) ≠ 0 := fun h =>
    g_nonzero (fraction_inj (h.trans (map_zero (algebraMap Series SeriesField)).symm))
  have hcoe₁ : inFractionField ((G 9) ^ 2 * G 3) =
      inFractionField (G 9) ^ 2 * inFractionField (G 3) := by simp [inFractionField]
  rw [hcoe₁] at hin
  have he₂ := (extensionField 3).div_mem hin base_mem
  rw [mul_div_cancel_right₀ _ hg0] at he₂
  have he₄ : inFractionField (G 9) ^ 4 ∈ extensionField 3 := by
    change inFractionField (G 9) ^ (2 * 2) ∈ extensionField 3
    rw [pow_mul]
    exact (extensionField 3).pow_mem he₂ 2
  have hbase₄ := (extensionField 3).pow_mem base_mem 4
  have hgh : inFractionField (G 3) * inFractionField (G 9) =
      inFractionField (G 3) ^ 4 + inFractionField (G 9) ^ 4 := by
    simpa only [inFractionField, map_mul, map_add, map_pow] using congrArg inFractionField gh_identity
  have hm := (extensionField 3).div_mem ((extensionField 3).add_mem hbase₄ he₄) base_mem
  have hvalue : (inFractionField (G 3) ^ 4 + inFractionField (G 9) ^ 4) /
      inFractionField (G 3) = inFractionField (G 9) := by
    rw [← hgh, mul_comm, mul_div_cancel_right₀ _ hg0]
  have hH : inFractionField (G 9) ∈ extensionField 3 := hvalue ▸ hm
  have hmem := (extensionField 3).add_mem fE.property hH
  have hquad : (F + G 9) ^ 4 = (F + G 9) * G 3 := by
    calc
      _ = F ^ 4 + (G 9) ^ 4 := add_pow_char_pow F (G 9) 2 2
      _ = (F ^ 4 + (G 3) ^ 4) + ((G 3) ^ 4 + (G 9) ^ 4) := by
        rw [← add_assoc, add_assoc (F ^ 4), CharTwo.add_self_eq_zero, add_zero]
      _ = (F + G 9) * G 3 := by
        rw [← fg_identity, ← gh_identity, mul_comm (G 3), ← add_mul]
  have hcube : (F + G 9) ^ 3 = G 3 := by
    apply mul_right_cancel₀ f_plus_h_nonzero
    rw [← pow_succ, hquad, mul_comm]
  have ht := congrArg (algebraMap Series SeriesField) hcube
  simp only [map_pow, map_add] at ht
  exact cube_outside g_nonzero g_constant_zero fg_identity.symm ht hmem

private lemma witness_odd_integral : oddIntegral 3 (F ^ 2 * G 3) := by
  have he : inFractionField (F ^ 2 * G 3) = (fE ^ 2 * gE : E) := by
    simp only [inFractionField, map_mul, map_pow] <;> rfl
  refine ⟨?_, ?_, ?_⟩
  · rw [he]
    exact (fE ^ 2 * gE).property
  · let gP : polynomialBase 3 := ⟨inFractionField (G 3), Algebra.subset_adjoin (Set.mem_singleton _)⟩
    have hi : IsIntegral (polynomialBase 3) (inFractionField F) :=
      ⟨quartic gP, quartic_monic _, quartic_aeval_zero_of gP rfl fg_identity.symm⟩
    have hg : IsIntegral (polynomialBase 3) (inFractionField (G 3)) := isIntegral_algebraMap (x := gP)
    simpa only [inFractionField, map_mul, map_pow] using (hi.pow 2).mul hg
  · intro n hn
    rw [pow_two] at hn
    obtain ⟨i, j, hij, hi, hj⟩ := product_coeff_ne_zero hn
    obtain ⟨a, b, hab, ha, hb⟩ := product_coeff_ne_zero hi
    obtain ⟨ka, hka, ea⟩ := f_nonzero_coeff ha
    obtain ⟨kb, hkb, eb⟩ := f_nonzero_coeff hb
    obtain ⟨kj, hkj, ej⟩ := g_nonzero_coeff (by decide) hj
    have h₁ : Odd a := ea ▸ hka.pow
    have h₂ : Odd b := eb ▸ hkb.pow
    have h₃ : Odd j := ej ▸ (show Odd (3 : ℕ) by decide).mul hkj.pow
    rw [Nat.odd_iff] at h₁ h₂ h₃ ⊢
    omega

private lemma witness_trace_zero : traceZero 3 (F ^ 2 * G 3) := by
  refine ⟨witness_odd_integral, witness_odd_integral.1, ?_⟩
  have he : (⟨inFractionField (F ^ 2 * G 3), witness_odd_integral.1⟩ : E) = fE ^ 2 * gE := by
    apply Subtype.ext
    simp only [inFractionField, map_mul, map_pow] <;> rfl
  rw [he]
  exact trace_f_sq_mul_g g_nonzero g_constant_zero fg_identity.symm

end Monsky

open Monsky in
theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_138495.main) := by
  intro h
  have hs := h 3 Nat.prime_three (by decide)
  have ht : F ^ 2 * G 3 ∈ {g : Series | traceZero 3 g} := witness_trace_zero
  rw [hs] at ht
  obtain ⟨a, b, ha, has, hb, hbs, he⟩ := ht
  exact component_outside ((forced_component has hbs he) ▸ ha.1)
