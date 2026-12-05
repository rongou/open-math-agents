import OMAStatements.S_mo_314403
import Mathlib

open OMA.S_mo_314403 Matrix

noncomputable def OMA.eta (n : ℕ) (c : ℝ) : Fin (n + 1) → ℝ :=
  fun k => if k = Fin.last n then -c ^ 2 else 1

noncomputable def OMA.B (n : ℕ) (c : ℝ) (u v : Fin (n + 1) → ℝ) : ℝ :=
  ∑ k, OMA.eta n c k * u k * v k

lemma OMA.Q_eq (n : ℕ) (c : ℝ) (v : Fin (n + 1) → ℝ) : Q n c v = OMA.B n c v v := by
  unfold Q OMA.B OMA.eta
  rw [Fin.sum_univ_castSucc, if_pos rfl]
  have h : ∀ i : Fin n, (if i.castSucc = Fin.last n then -c ^ 2 else 1) * v i.castSucc
      * v i.castSucc = v i.castSucc ^ 2 := by
    intro i
    rw [if_neg (Fin.castSucc_ne_last i)]
    ring
  rw [Finset.sum_congr rfl (fun i _ => h i)]
  ring

lemma OMA.B_add (n : ℕ) (c : ℝ) (u1 u2 v : Fin (n + 1) → ℝ) :
    OMA.B n c (u1 + u2) v = OMA.B n c u1 v + OMA.B n c u2 v := by
  unfold OMA.B
  rw [← Finset.sum_add_distrib]
  exact Finset.sum_congr rfl (fun k _ => by simp only [Pi.add_apply]; ring)

lemma OMA.B_smul (n : ℕ) (c t : ℝ) (u v : Fin (n + 1) → ℝ) :
    OMA.B n c (t • u) v = t * OMA.B n c u v := by
  unfold OMA.B
  rw [Finset.mul_sum]
  exact Finset.sum_congr rfl (fun k _ => by simp only [Pi.smul_apply, smul_eq_mul]; ring)

lemma OMA.B_sub (n : ℕ) (c : ℝ) (u v : Fin (n + 1) → ℝ) :
    OMA.B n c (u - v) (u - v) = OMA.B n c u u + OMA.B n c v v - 2 * OMA.B n c u v := by
  unfold OMA.B
  rw [Finset.mul_sum, ← Finset.sum_add_distrib, ← Finset.sum_sub_distrib]
  exact Finset.sum_congr rfl (fun k _ => by simp only [Pi.sub_apply]; ring)

lemma OMA.B_single (n : ℕ) (c : ℝ) (i j : Fin (n + 1)) :
    OMA.B n c (Pi.single i 1) (Pi.single j 1) = Matrix.diagonal (OMA.eta n c) i j := by
  unfold OMA.B
  by_cases hij : i = j
  · subst hij
    rw [Matrix.diagonal_apply_eq, Finset.sum_eq_single i]
    · simp
    · intro k _ hk
      simp [Pi.single_apply, hk]
    · intro h
      exact absurd (Finset.mem_univ i) h
  · rw [Matrix.diagonal_apply_ne _ hij]
    apply Finset.sum_eq_zero
    intro k _
    by_cases hk : k = i
    · subst hk
      simp [Pi.single_apply, hij]
    · simp [Pi.single_apply, hk]

lemma OMA.eta_ne (n : ℕ) (c : ℝ) (hc : 0 < c) (k : Fin (n + 1)) : OMA.eta n c k ≠ 0 := by
  unfold OMA.eta
  by_cases hk : k = Fin.last n
  · rw [if_pos hk]
    have : 0 < c ^ 2 := by positivity
    linarith
  · rw [if_neg hk]
    exact one_ne_zero

theorem OMA.solution : type_of% @OMA.S_mo_314403.main := by
  intro n c hc φ hφ
  have hQ : ∀ x y, Q n c (φ x - φ y) = Q n c (x - y) := by
    intro x y
    have h := hφ x y
    unfold I at h
    have key : ∀ z : ℂ, (z ^ (1 / 2 : ℂ)) ^ 2 = z := by
      intro z
      have h2 := Complex.cpow_nat_inv_pow z (two_ne_zero)
      simpa [one_div] using h2
    have h3 := congrArg (fun z : ℂ => z ^ 2) h
    simp only [key] at h3
    exact_mod_cast h3
  obtain ⟨g, hg⟩ : ∃ g : (Fin (n + 1) → ℝ) → (Fin (n + 1) → ℝ), ∀ x, g x = φ x - φ 0 :=
    ⟨fun x => φ x - φ 0, fun x => rfl⟩
  have hg0 : g 0 = 0 := by rw [hg, sub_self]
  have hgQ : ∀ x y, OMA.B n c (g x - g y) (g x - g y) = OMA.B n c (x - y) (x - y) := by
    intro x y
    have h1 : g x - g y = φ x - φ y := by rw [hg, hg, sub_sub_sub_cancel_right]
    rw [h1, ← OMA.Q_eq, ← OMA.Q_eq, hQ]
  have hgQ1 : ∀ x, OMA.B n c (g x) (g x) = OMA.B n c x x := by
    intro x
    have h1 := hgQ x 0
    rwa [hg0, sub_zero, sub_zero] at h1
  have hgB : ∀ x y, OMA.B n c (g x) (g y) = OMA.B n c x y := by
    intro x y
    have h1 := hgQ x y
    rw [OMA.B_sub, OMA.B_sub, hgQ1, hgQ1] at h1
    linarith
  obtain ⟨F, hFdef⟩ : ∃ F : Matrix (Fin (n + 1)) (Fin (n + 1)) ℝ,
      ∀ i j, F i j = g (Pi.single j 1) i := ⟨Matrix.of fun i j => g (Pi.single j 1) i, fun i j => rfl⟩
  have hF : Fᵀ * Matrix.diagonal (OMA.eta n c) * F = Matrix.diagonal (OMA.eta n c) := by
    ext i j
    rw [← OMA.B_single, ← hgB, Matrix.mul_apply]
    unfold OMA.B
    refine Finset.sum_congr rfl (fun k _ => ?_)
    rw [Matrix.mul_diagonal, Matrix.transpose_apply, hFdef, hFdef]
    ring
  have hdet : F.det ≠ 0 := by
    intro h0
    have h2 := congrArg Matrix.det hF
    rw [Matrix.det_mul, Matrix.det_mul, h0, mul_zero, Matrix.det_diagonal] at h2
    have h3 : ∏ i, OMA.eta n c i ≠ 0 :=
      Finset.prod_ne_zero_iff.mpr (fun i _ => OMA.eta_ne n c hc i)
    exact h3 h2.symm
  have hnd : ∀ w : Fin (n + 1) → ℝ, (∀ j, OMA.B n c w (g (Pi.single j 1)) = 0) → w = 0 := by
    intro w hw
    have h1 : Fᵀ *ᵥ (fun k => OMA.eta n c k * w k) = 0 := by
      ext j
      rw [Pi.zero_apply, ← hw j]
      unfold OMA.B
      simp only [Matrix.mulVec, dotProduct, Matrix.transpose_apply]
      refine Finset.sum_congr rfl (fun k _ => ?_)
      rw [hFdef]
      ring
    have h2 := Matrix.eq_zero_of_mulVec_eq_zero (by rwa [Matrix.det_transpose]) h1
    ext k
    have h3 := congrFun h2 k
    simp only [Pi.zero_apply] at h3
    rcases mul_eq_zero.mp h3 with h | h
    · exact absurd h (OMA.eta_ne n c hc k)
    · exact h
  have hadd : ∀ x y, g (x + y) = g x + g y := by
    intro x y
    have h1 : g (x + y) + ((-1 : ℝ) • g x + (-1 : ℝ) • g y) = 0 := by
      apply hnd
      intro j
      rw [OMA.B_add, OMA.B_add, OMA.B_smul, OMA.B_smul, hgB, hgB, hgB, OMA.B_add]
      ring
    have h2 : g (x + y) = g (x + y) + ((-1 : ℝ) • g x + (-1 : ℝ) • g y) + (g x + g y) := by
      simp only [neg_smul, one_smul]
      abel
    rw [h2, h1, zero_add]
  have hsmul : ∀ (t : ℝ) x, g (t • x) = t • g x := by
    intro t x
    have h1 : g (t • x) + (-t) • g x = 0 := by
      apply hnd
      intro j
      rw [OMA.B_add, OMA.B_smul, hgB, hgB, OMA.B_smul]
      ring
    have h2 : g (t • x) = g (t • x) + (-t) • g x + t • g x := by
      simp only [neg_smul]
      abel
    rw [h2, h1, zero_add]
  refine ⟨φ 0, { toFun := g, map_add' := hadd, map_smul' := fun t x => hsmul t x }, ?_, ?_, ?_⟩
  · intro x
    show φ x = g x + φ 0
    rw [hg, sub_add_cancel]
  · intro v
    show Q n c (g v) = Q n c v
    rw [OMA.Q_eq, OMA.Q_eq, hgQ1]
  · intro a' ψ' h
    have ha : φ 0 = a' := by
      have h0 := h 0
      rwa [map_zero, zero_add] at h0
    refine ⟨ha.symm, LinearMap.ext fun x => ?_⟩
    show ψ' x = g x
    rw [hg, ha, h x, add_sub_cancel_right]
