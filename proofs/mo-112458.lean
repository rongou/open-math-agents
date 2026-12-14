import OMAStatements.S_mo_112458
import Mathlib

/-!
Disproof of `OMA.S_mo_112458.main`.
Credit: @bigdegenenergy

Counterexample over `ℚ_2`: `Cv = {X^3, 2 X^3, 4 X^9, 32 X^9, 256 X^9}`.
Every unit of `ℤ_2` is a cube and a ninth power (Hensel at `1`), so the image of `2^k X^n`
(`n = 3, 9`) is `{0} ∪ {y | v(y) ≡ k mod n}`. The residues `0, 1 mod 3` and `2, 5, 8 mod 9`
form a minimal covering system, so `Cv` is a minimal cover. Its members have degrees 3 and 9,
whereas an obvious change of `s X^n` has degree `n`; hence `main` fails.
-/

namespace MoDisproof112458

open Polynomial OMA.S_mo_112458

lemma two_root (n : ℕ) (hn : ‖(n : ℤ_[2])‖ = 1) (u : ℚ_[2]) (hu : ‖u‖ = 1) :
    ∃ z : ℚ_[2], z ^ n = u := by
  let w : ℤ_[2] := ⟨u, hu.le⟩
  have hw : ‖w‖ = 1 := hu
  have hsub : ‖(1 : ℤ_[2]) - w‖ < 1 := by
    obtain ⟨m, hm, hmem⟩ := PadicInt.exists_mem_range w
    rw [IsLocalRing.mem_maximalIdeal, PadicInt.mem_nonunits] at hmem
    interval_cases m
    · simp [hw] at hmem
    · rw [norm_sub_rev]; simpa using hmem
  have hF : ∀ t : ℤ_[2], (X ^ n - C w : ℤ_[2][X]).aeval t = t ^ n - w := by
    intro t; simp
  have hD : (derivative (X ^ n - C w : ℤ_[2][X])).aeval (1 : ℤ_[2]) = (n : ℤ_[2]) := by
    simp [derivative_X_pow]
  obtain ⟨z, hz, -⟩ := hensels_lemma (p := 2) (F := (X ^ n - C w : ℤ_[2][X])) (a := 1) (by
    rw [hF, hD, hn, one_pow]; simpa using hsub)
  have h2 : z ^ n = w := sub_eq_zero.mp (by rw [← hF]; exact hz)
  refine ⟨z, ?_⟩
  show ((z : ℚ_[2])) ^ n = ((w : ℤ_[2]) : ℚ_[2])
  rw [← PadicInt.coe_pow, h2]

lemma val_two : (2 : ℚ_[2]).valuation = 1 := by
  have := Padic.valuation_p (p := 2)
  simpa using this

lemma surj (n k : ℕ) (hn : ‖(n : ℤ_[2])‖ = 1) (y : ℚ_[2]) (hy : y ≠ 0)
    (hv : (n : ℤ) ∣ y.valuation - k) : ∃ x : ℚ_[2], (2 : ℚ_[2]) ^ k * x ^ n = y := by
  obtain ⟨m, hm⟩ := hv
  have h2 : (2 : ℚ_[2]) ≠ 0 := two_ne_zero
  have hpv : (2 : ℚ_[2]) ^ y.valuation ≠ 0 := zpow_ne_zero _ h2
  have hu : ‖y / (2 : ℚ_[2]) ^ y.valuation‖ = 1 := by
    have hu0 : y / (2 : ℚ_[2]) ^ y.valuation ≠ 0 := div_ne_zero hy hpv
    rw [Padic.norm_eq_zpow_neg_valuation hu0]
    have : (y / (2 : ℚ_[2]) ^ y.valuation).valuation = 0 := by
      rw [div_eq_mul_inv, Padic.valuation_mul hy (inv_ne_zero hpv), Padic.valuation_inv,
        Padic.valuation_zpow, val_two]
      ring
    rw [this]; simp
  obtain ⟨z, hz⟩ := two_root n hn _ hu
  refine ⟨(2 : ℚ_[2]) ^ m * z, ?_⟩
  have e : (2 : ℚ_[2]) ^ k * ((2 : ℚ_[2]) ^ m) ^ n = (2 : ℚ_[2]) ^ y.valuation := by
    rw [← zpow_natCast (2 : ℚ_[2]) k, ← zpow_natCast ((2 : ℚ_[2]) ^ m) n, ← zpow_mul,
      ← zpow_add₀ h2]
    congr 1
    linarith
  calc (2 : ℚ_[2]) ^ k * ((2 : ℚ_[2]) ^ m * z) ^ n
      = ((2 : ℚ_[2]) ^ k * ((2 : ℚ_[2]) ^ m) ^ n) * z ^ n := by ring
    _ = (2 : ℚ_[2]) ^ y.valuation * (y / (2 : ℚ_[2]) ^ y.valuation) := by rw [e, hz]
    _ = y := by field_simp

lemma val_dvd (k j n : ℕ) (x : ℚ_[2]) (hn : 0 < n)
    (h : (2 : ℚ_[2]) ^ k * x ^ n = 2 ^ j) : (n : ℤ) ∣ (j : ℤ) - k := by
  have hx : x ≠ 0 := by
    rintro rfl
    rw [zero_pow hn.ne', mul_zero] at h
    exact (pow_ne_zero j (two_ne_zero : (2 : ℚ_[2]) ≠ 0)) h.symm
  have := congrArg Padic.valuation h
  rw [Padic.valuation_mul (pow_ne_zero _ two_ne_zero) (pow_ne_zero _ hx)] at this
  simp only [Padic.valuation_pow, val_two] at this
  exact ⟨x.valuation, by linarith⟩

lemma deg_change (n : ℕ) (s α β γ δ : ℚ_[2]) (hs : s ≠ 0) (hα : α ≠ 0) (hγ : γ ≠ 0) :
    (C γ * (C s * X ^ n).comp (C α * X + C β) + C δ).natDegree = n := by
  rw [natDegree_add_C, natDegree_C_mul hγ, natDegree_comp, natDegree_C_mul_X_pow n s hs,
    natDegree_linear hα, mul_one]

open Classical in
noncomputable def Cv : Finset ℚ_[2][X] :=
  {C ((2 : ℚ_[2]) ^ 0) * X ^ 3, C ((2 : ℚ_[2]) ^ 1) * X ^ 3, C ((2 : ℚ_[2]) ^ 2) * X ^ 9,
    C ((2 : ℚ_[2]) ^ 5) * X ^ 9, C ((2 : ℚ_[2]) ^ 8) * X ^ 9}

lemma mem_Cv (f : ℚ_[2][X]) : f ∈ Cv ↔ f = C ((2 : ℚ_[2]) ^ 0) * X ^ 3 ∨
    f = C ((2 : ℚ_[2]) ^ 1) * X ^ 3 ∨ f = C ((2 : ℚ_[2]) ^ 2) * X ^ 9 ∨
    f = C ((2 : ℚ_[2]) ^ 5) * X ^ 9 ∨ f = C ((2 : ℚ_[2]) ^ 8) * X ^ 9 := by
  unfold Cv
  simp only [Finset.mem_insert, Finset.mem_singleton]

lemma h3 : ‖((3 : ℕ) : ℤ_[2])‖ = 1 := by
  rw [PadicInt.norm_natCast_eq_one_iff]; norm_num

lemma h9 : ‖((9 : ℕ) : ℤ_[2])‖ = 1 := by
  rw [PadicInt.norm_natCast_eq_one_iff]; norm_num

lemma cov_of (n k : ℕ) (hn : ‖(n : ℤ_[2])‖ = 1) (y : ℚ_[2]) (hy : y ≠ 0)
    (hv : (n : ℤ) ∣ y.valuation - k) (hmem : C ((2 : ℚ_[2]) ^ k) * X ^ n ∈ Cv) :
    ∃ f ∈ Cv, ∃ x : ℚ_[2], f.eval x = y := by
  obtain ⟨x, hx⟩ := surj n k hn y hy hv
  exact ⟨_, hmem, x, by simpa using hx⟩

lemma isCover : IsCover ℚ_[2] Cv := by
  intro y
  by_cases hy : y = 0
  · exact ⟨_, (mem_Cv _).2 (Or.inl rfl), 0, by simp [hy]⟩
  have hr : y.valuation % 9 = 0 ∨ y.valuation % 9 = 1 ∨ y.valuation % 9 = 2 ∨
      y.valuation % 9 = 3 ∨ y.valuation % 9 = 4 ∨ y.valuation % 9 = 5 ∨
      y.valuation % 9 = 6 ∨ y.valuation % 9 = 7 ∨ y.valuation % 9 = 8 := by omega
  have m1 := (mem_Cv (C ((2 : ℚ_[2]) ^ 0) * X ^ 3)).2 (Or.inl rfl)
  have m2 := (mem_Cv (C ((2 : ℚ_[2]) ^ 1) * X ^ 3)).2 (Or.inr (Or.inl rfl))
  have m3 := (mem_Cv (C ((2 : ℚ_[2]) ^ 2) * X ^ 9)).2 (Or.inr (Or.inr (Or.inl rfl)))
  have m4 := (mem_Cv (C ((2 : ℚ_[2]) ^ 5) * X ^ 9)).2 (Or.inr (Or.inr (Or.inr (Or.inl rfl))))
  have m5 := (mem_Cv (C ((2 : ℚ_[2]) ^ 8) * X ^ 9)).2 (Or.inr (Or.inr (Or.inr (Or.inr rfl))))
  rcases hr with h|h|h|h|h|h|h|h|h
  · exact cov_of 3 0 h3 y hy (by push_cast; omega) m1
  · exact cov_of 3 1 h3 y hy (by push_cast; omega) m2
  · exact cov_of 9 2 h9 y hy (by push_cast; omega) m3
  · exact cov_of 3 0 h3 y hy (by push_cast; omega) m1
  · exact cov_of 3 1 h3 y hy (by push_cast; omega) m2
  · exact cov_of 9 5 h9 y hy (by push_cast; omega) m4
  · exact cov_of 3 0 h3 y hy (by push_cast; omega) m1
  · exact cov_of 3 1 h3 y hy (by push_cast; omega) m2
  · exact cov_of 9 8 h9 y hy (by push_cast; omega) m5

lemma not_hit (k j n : ℕ) (x : ℚ_[2]) (hx : (C ((2 : ℚ_[2]) ^ k) * X ^ n).eval x = 2 ^ j)
    (hn : 0 < n) (hd : ((j : ℤ) - k) % (n : ℤ) ≠ 0) : False := by
  rw [eval_mul, eval_C, eval_pow, eval_X] at hx
  exact hd (Int.emod_eq_zero_of_dvd (val_dvd k j n x hn hx))

lemma isMin : IsMinimalCover ℚ_[2] Cv := by
  refine ⟨isCover, ?_⟩
  intro D hD hcov
  obtain ⟨f, hfC, hfD⟩ := Finset.exists_of_ssubset hD
  rw [mem_Cv] at hfC
  rcases hfC with rfl|rfl|rfl|rfl|rfl
  · obtain ⟨g, hgD, x, hx⟩ := hcov ((2 : ℚ_[2]) ^ 0)
    rcases (mem_Cv g).1 (hD.subset hgD) with h|h|h|h|h <;> rw [h] at hx hgD <;>
      first
      | exact not_hit _ _ _ x hx (by norm_num) (by decide)
      | exact hfD hgD
  · obtain ⟨g, hgD, x, hx⟩ := hcov ((2 : ℚ_[2]) ^ 1)
    rcases (mem_Cv g).1 (hD.subset hgD) with h|h|h|h|h <;> rw [h] at hx hgD <;>
      first
      | exact not_hit _ _ _ x hx (by norm_num) (by decide)
      | exact hfD hgD
  · obtain ⟨g, hgD, x, hx⟩ := hcov ((2 : ℚ_[2]) ^ 2)
    rcases (mem_Cv g).1 (hD.subset hgD) with h|h|h|h|h <;> rw [h] at hx hgD <;>
      first
      | exact not_hit _ _ _ x hx (by norm_num) (by decide)
      | exact hfD hgD
  · obtain ⟨g, hgD, x, hx⟩ := hcov ((2 : ℚ_[2]) ^ 5)
    rcases (mem_Cv g).1 (hD.subset hgD) with h|h|h|h|h <;> rw [h] at hx hgD <;>
      first
      | exact not_hit _ _ _ x hx (by norm_num) (by decide)
      | exact hfD hgD
  · obtain ⟨g, hgD, x, hx⟩ := hcov ((2 : ℚ_[2]) ^ 8)
    rcases (mem_Cv g).1 (hD.subset hgD) with h|h|h|h|h <;> rw [h] at hx hgD <;>
      first
      | exact not_hit _ _ _ x hx (by norm_num) (by decide)
      | exact hfD hgD

end MoDisproof112458

open Polynomial MoDisproof112458 in
theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_112458.main) := by
  intro h
  obtain ⟨n, -, S, hS, h1, -⟩ := h 2 Cv isMin
  obtain ⟨s, hs, α, β, γ, δ, hα, hγ, e⟩ := h1 _ ((mem_Cv _).2 (Or.inl rfl))
  obtain ⟨s', hs', α', β', γ', δ', hα', hγ', e'⟩ :=
    h1 _ ((mem_Cv _).2 (Or.inr (Or.inr (Or.inl rfl))))
  have d1 := congrArg natDegree e
  have d2 := congrArg natDegree e'
  rw [deg_change n s α β γ δ (hS.1 s hs) hα hγ,
    natDegree_C_mul_X_pow 3 _ (pow_ne_zero _ two_ne_zero)] at d1
  rw [deg_change n s' α' β' γ' δ' (hS.1 s' hs') hα' hγ',
    natDegree_C_mul_X_pow 9 _ (pow_ne_zero _ two_ne_zero)] at d2
  omega
