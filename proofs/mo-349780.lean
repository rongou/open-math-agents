import OMAStatements.S_mo_349780

open OMA.S_mo_349780

namespace OMA.P_mo_349780

lemma cUniv (m : ℕ) : Constructible m (Set.univ) := by
  convert Constructible.zero (0 : Poly m) using 1
  ext y
  simp

lemma cInter {m : ℕ} {ι : Type} (s : Finset ι) (f : ι → Set (Aff m))
    (h : ∀ i, Constructible m (f i)) : Constructible m {y | ∀ i ∈ s, y ∈ f i} := by
  classical
  refine Finset.induction_on s ?_ ?_
  · convert cUniv m using 1
    ext y
    simp
  · intro a s ha ih
    convert (h a).inter ih using 1
    ext y
    simp

lemma cUnion {m : ℕ} {ι : Type} (s : Finset ι) (f : ι → Set (Aff m))
    (h : ∀ i, Constructible m (f i)) : Constructible m {y | ∃ i ∈ s, y ∈ f i} := by
  classical
  refine Finset.induction_on s ?_ ?_
  · convert (cUniv m).compl using 1
    ext y
    simp
  · intro a s ha ih
    convert (h a).union ih using 1
    ext y
    simp

lemma sumeq {n : ℕ} (p q : Fin n → ℝ) (s t : ℝ) (x : Fin n → ℝ) :
    ∑ j, (s * p j - t * q j) * x j = s * ∑ j, p j * x j - t * ∑ j, q j * x j := by
  rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_sub_distrib]
  exact Finset.sum_congr rfl (fun j _ => by ring)

lemma elim {k n : ℕ} (a : Fin k → Fin (n + 1) → ℝ) (β : Fin k → ℝ) :
    (∃ x : Fin (n + 1) → ℝ, ∀ i, ∑ j, a i j * x j = β i) ↔
    ((∀ i, a i 0 = 0) ∧ ∃ x' : Fin n → ℝ, ∀ i, ∑ j : Fin n, a i j.succ * x' j = β i) ∨
    ∃ i0, a i0 0 ≠ 0 ∧ ∃ x' : Fin n → ℝ, ∀ i,
      ∑ j : Fin n, (a i0 0 * a i j.succ - a i 0 * a i0 j.succ) * x' j
        = a i0 0 * β i - a i 0 * β i0 := by
  constructor
  · rintro ⟨x, hx⟩
    have hx' : ∀ i, a i 0 * x 0 + ∑ j : Fin n, a i j.succ * x j.succ = β i := by
      intro i
      rw [← hx i, Fin.sum_univ_succ]
    by_cases h : ∀ i, a i 0 = 0
    · left
      refine ⟨h, fun j => x j.succ, fun i => ?_⟩
      have h1 := hx' i
      rw [h i] at h1
      linarith
    · right
      push_neg at h
      obtain ⟨i0, hi0⟩ := h
      refine ⟨i0, hi0, fun j => x j.succ, fun i => ?_⟩
      rw [sumeq (fun j => a i j.succ) (fun j => a i0 j.succ) (a i0 0) (a i 0) (fun j => x j.succ)]
      linear_combination a i0 0 * hx' i - a i 0 * hx' i0
  · rintro (⟨h, x', hx'⟩ | ⟨i0, hi0, x', hx'⟩)
    · refine ⟨Fin.cons 0 x', fun i => ?_⟩
      rw [Fin.sum_univ_succ]
      simp only [Fin.cons_zero, Fin.cons_succ]
      rw [hx' i]
      ring
    · have hx0 : a i0 0 * ((β i0 - ∑ j : Fin n, a i0 j.succ * x' j) / a i0 0)
          = β i0 - ∑ j : Fin n, a i0 j.succ * x' j := by
        field_simp
      refine ⟨Fin.cons ((β i0 - ∑ j : Fin n, a i0 j.succ * x' j) / a i0 0) x', fun i => ?_⟩
      rw [Fin.sum_univ_succ]
      simp only [Fin.cons_zero, Fin.cons_succ]
      have h1 := hx' i
      rw [sumeq (fun j => a i j.succ) (fun j => a i0 j.succ) (a i0 0) (a i 0) x'] at h1
      apply mul_left_cancel₀ hi0
      linear_combination h1 + a i 0 * hx0

lemma key (m k : ℕ) : ∀ (n : ℕ) (A : Fin k → Fin n → Poly m) (b : Fin k → Poly m),
    Constructible m {y | ∃ x : Fin n → ℝ, ∀ i,
      ∑ j, MvPolynomial.eval y (A i j) * x j = MvPolynomial.eval y (b i)} := by
  intro n
  induction n with
  | zero =>
    intro A b
    have h := cInter (Finset.univ : Finset (Fin k))
      (fun i => {y : Aff m | MvPolynomial.eval y (b i) = 0})
      (fun i => Constructible.zero (b i))
    convert h using 1
    ext y
    constructor
    · rintro ⟨x, hx⟩
      intro i _
      show MvPolynomial.eval y (b i) = 0
      rw [← hx i]
      simp
    · intro h
      refine ⟨fun _ => 0, fun i => ?_⟩
      have h2 : MvPolynomial.eval y (b i) = 0 := h i (Finset.mem_univ i)
      rw [h2]
      simp
  | succ n ih =>
    intro A b
    have h0 := cInter (Finset.univ : Finset (Fin k))
      (fun i => {y : Aff m | MvPolynomial.eval y (A i 0) = 0})
      (fun i => Constructible.zero (A i 0))
    have hT0 := ih (fun i j => A i j.succ) b
    have hU := cUnion (Finset.univ : Finset (Fin k))
      (fun i0 => {y : Aff m | MvPolynomial.eval y (A i0 0) = 0}ᶜ ∩
        {y : Aff m | ∃ x : Fin n → ℝ, ∀ i,
          ∑ j, MvPolynomial.eval y (A i0 0 * A i j.succ - A i 0 * A i0 j.succ) * x j
            = MvPolynomial.eval y (A i0 0 * b i - A i 0 * b i0)})
      (fun i0 => (Constructible.zero (A i0 0)).compl.inter
        (ih (fun i j => A i0 0 * A i j.succ - A i 0 * A i0 j.succ)
          (fun i => A i0 0 * b i - A i 0 * b i0)))
    convert (h0.inter hT0).union hU using 1
    ext y
    refine (elim (fun i j => MvPolynomial.eval y (A i j))
      (fun i => MvPolynomial.eval y (b i))).trans ?_
    simp

end OMA.P_mo_349780

theorem OMA.solution : type_of% @OMA.S_mo_349780.main := by
  intro n m F E k A b h
  convert OMA.P_mo_349780.key m k n A b using 1
  ext y
  constructor
  · rintro ⟨x, hx, rfl⟩
    exact ⟨x, (h (fun j => MvPolynomial.eval x (F j)) x).mp ⟨hx, fun j => rfl⟩⟩
  · rintro ⟨x, hx⟩
    obtain ⟨hE, hF⟩ := (h y x).mpr hx
    exact ⟨x, hE, funext hF⟩
