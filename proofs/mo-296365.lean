import OMAStatements.S_mo_296365

open OMA.S_mo_296365

namespace OMA.P_mo_296365

lemma deg_add {P : Type*} (d : P → ℕ) (A B : P →₀ ℤ) :
    degree d (A + B) = degree d A + degree d B := by
  unfold degree
  exact Finsupp.sum_add_index' (fun _ => by simp) (fun _ _ _ => by ring)

lemma deg_single {P : Type*} (d : P → ℕ) (p : P) (n : ℤ) :
    degree d (Finsupp.single p n) = n * d p := by
  unfold degree
  exact Finsupp.sum_single_index (by simp)

lemma term_le {P : Type*} (d : P → ℕ) (E : P →₀ ℤ) (hE : ∀ p, 0 ≤ E p) (p : P) :
    E p * d p ≤ degree d E := by
  unfold degree Finsupp.sum
  by_cases hp : p ∈ E.support
  · exact Finset.single_le_sum (f := fun q => E q * (d q : ℤ))
      (fun q _ => mul_nonneg (hE q) (by positivity)) hp
  · have : E p = 0 := by simpa using hp
    rw [this, zero_mul]
    exact Finset.sum_nonneg (fun q _ => mul_nonneg (hE q) (by positivity))

lemma finite_eff {P : Type*} (d : P → ℕ) (hd : ∀ p, 0 < d p)
    (hfin : ∀ n : ℕ, Set.Finite {p | d p ≤ n}) (N : ℕ) :
    Set.Finite {E : P →₀ ℤ | (∀ p, 0 ≤ E p) ∧ degree d E = N} := by
  set S := {p | d p ≤ N}
  haveI : Finite S := (hfin N).to_subtype
  have key : ∀ E : P →₀ ℤ, (∀ p, 0 ≤ E p) ∧ degree d E = N → ∀ p,
      E p ≠ 0 → p ∈ S ∧ E p ≤ N := by
    intro E hE p hp
    have h1 := term_le d E hE.1 p
    rw [hE.2] at h1
    have hd1 : (1 : ℤ) ≤ d p := by exact_mod_cast hd p
    have hpos : 1 ≤ E p := by have := hE.1 p; omega
    constructor
    · show d p ≤ N
      have : (d p : ℤ) ≤ E p * d p := by nlinarith
      exact_mod_cast this.trans h1
    · nlinarith
  apply Set.Finite.of_finite_image (f := fun E : P →₀ ℤ => fun x : S => E x)
  · apply (Set.Finite.pi (t := fun _ : S => Set.Icc (0 : ℤ) N)
      (fun _ => Set.finite_Icc _ _)).subset
    rintro _ ⟨E, hE, rfl⟩
    simp only [Set.mem_pi, Set.mem_univ, Set.mem_Icc, true_implies]
    intro x
    refine ⟨hE.1 x, ?_⟩
    by_cases h : E x = 0
    · rw [h]; positivity
    · exact (key E hE x h).2
  · intro E1 h1 E2 h2 heq
    ext p
    by_cases hp : p ∈ S
    · exact congrFun heq ⟨p, hp⟩
    · have a : E1 p = 0 := by
        by_contra h; exact hp (key E1 h1 p h).1
      have b : E2 p = 0 := by
        by_contra h; exact hp (key E2 h2 p h).1
      rw [a, b]

end OMA.P_mo_296365

open OMA.P_mo_296365 in
theorem OMA.solution : type_of% @OMA.S_mo_296365.main := by
  intro P _ d hd hfin principal g hRR
  obtain ⟨p0⟩ := ‹Nonempty P›
  let F : P →₀ ℤ := Finsupp.single p0 (g : ℤ)
  apply ((finite_eff d hd hfin (g * d p0)).image
    (fun E => QuotientAddGroup.mk' principal (E - F))).subset
  rintro _ ⟨D, hD, rfl⟩
  have hD : degree d D = 0 := hD
  have hdeg : degree d (D + F) = ((g * d p0 : ℕ) : ℤ) := by
    rw [deg_add, deg_single, hD]; push_cast; ring
  have hge : (g : ℤ) ≤ degree d (D + F) := by
    rw [hdeg]
    have := hd p0
    have : g ≤ g * d p0 := Nat.le_mul_of_pos_right g this
    exact_mod_cast this
  obtain ⟨E, hE, hEdeg, hmem⟩ := hRR (D + F) hge
  refine ⟨E, ⟨hE, hEdeg.trans hdeg⟩, ?_⟩
  simp only [QuotientAddGroup.mk'_apply]
  rw [QuotientAddGroup.eq_iff_sub_mem]
  have : E - F - D = -(D + F - E) := by abel
  rw [this]
  exact principal.neg_mem hmem
