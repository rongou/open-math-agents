import OMAStatements.S_mo_139635

/-!
# Singular spectra of triangular Toeplitz matrices through order three

Credit: @gearashi

For target singular values p ≥ q ≥ r ≥ 0, reverse the rows of the Toeplitz
matrix with first row (a,b,c). This gives the real symmetric Hankel matrix
with rows (0,0,a), (0,a,b), (a,b,c). Choose a³ = pqr and c = p−q+r−a.
To obtain eigenvalues p,−q,r the remaining coefficient is determined by
a b² = (p−a)(a+q)(a−r). Its division-free version works also when r=0.
Row reversal preserves the Gram matrix. This constructs every prescribed
spectrum up to order three, including singular matrices and multiplicities.

H1 asks for the remaining Gram spectra in orders four and higher. H2 is the
general singular-value decomposition criterion that equal Gram spectra give
two-sided unitary equivalence. The characteristic polynomials are evaluated
at x², with x complex.
-/

namespace OMA.R_mo_139635_R1

open Matrix
open OMA.S_mo_139635

private theorem gramFactor {n : ℕ} {T H : Matrix (Fin n) (Fin n) ℂ} (h : T.conjTranspose * T = H * H) (x : ℂ) :
    (x ^ 2 • (1 : Matrix (Fin n) (Fin n) ℂ) - T.conjTranspose * T).det =
      (x • (1 : Matrix (Fin n) (Fin n) ℂ) - H).det * (x • (1 : Matrix (Fin n) (Fin n) ℂ) + H).det := by
  rw [h, ← Matrix.det_mul]
  congr 1
  simp only [sub_mul, mul_add, Matrix.smul_mul, Matrix.mul_smul, one_mul, mul_one, smul_smul, sq]
  abel

private theorem parameters {p q r : ℝ} (hr : 0 ≤ r) (hrq : r ≤ q) (hqp : q ≤ p) :
    ∃ a b : ℝ, a ^ 3 = p*q*r ∧
      b ^ 2 = a*(p-q+r) - 2*a^2 + p*q-p*r+q*r := by
  have hq : 0 ≤ q := hr.trans hrq
  have hp : 0 ≤ p := hq.trans hqp
  let a := (p*q*r) ^ ((3 : ℝ)⁻¹)
  have ha : 0 ≤ a := Real.rpow_nonneg (by positivity) _
  have hcube : a ^ 3 = p*q*r := Real.rpow_inv_natCast_pow (by positivity) (by decide)
  have hra : r ≤ a := by
    apply le_of_pow_le_pow_left₀ (by decide : (3 : ℕ) ≠ 0) ha
    rw [hcube, pow_succ, sq]
    gcongr
    linarith
  have hap : a ≤ p := by
    apply le_of_pow_le_pow_left₀ (by decide : (3 : ℕ) ≠ 0) hp
    rw [hcube, pow_succ, sq]
    gcongr
    linarith
  let v := a*(p-q+r) - 2*a^2 + p*q-p*r+q*r
  have hv : 0 ≤ v := by
    by_cases haz : a = 0
    · have hz : r = 0 := le_antisymm (haz ▸ hra) hr
      simp [v, haz, hz, mul_nonneg hp hq]
    · have hz : 0 < a := lt_of_le_of_ne ha (Ne.symm haz)
      have hid : a*v = (p-a)*(a+q)*(a-r) := by
        dsimp [v]
        linear_combination -hcube
      apply nonneg_of_mul_nonneg_right (a := a)
      · rw [hid]
        positivity
      · exact hz
  exact ⟨a, Real.sqrt v, hcube, Real.sq_sqrt hv⟩

private theorem smallTwo (m : Fin 2 → ℝ) (hm : ∀ i, 0 ≤ m i) :
    ∃ c : Fin 2 → ℂ,
      let T := ∑ k : Fin 2, c k • shift 2 ^ (k : ℕ)
      ∀ x : ℂ, (x ^ 2 • (1 : Matrix (Fin 2) (Fin 2) ℂ) - T.conjTranspose * T).det =
        ∏ i, (x ^ 2 - (m i : ℂ) ^ 2) := by
  let a := Real.sqrt (m 0 * m 1)
  let b := m 0 - m 1
  have ha : (a : ℂ)^2 = (m 0 : ℂ) * (m 1 : ℂ) := by
    exact_mod_cast Real.sq_sqrt (mul_nonneg (hm 0) (hm 1))
  let H : Matrix (Fin 2) (Fin 2) ℂ := !![0, a; a, b]
  let T : Matrix (Fin 2) (Fin 2) ℂ := !![a, b; 0, a]
  refine ⟨![(a : ℂ), (b : ℂ)], ?_⟩
  have ht : (∑ k : Fin 2, ![(a : ℂ), (b : ℂ)] k • shift 2 ^ (k : ℕ)) = T := by
    ext i j
    fin_cases i <;> fin_cases j <;>
      norm_num [T, shift, Fin.sum_univ_succ, Matrix.one_apply]
  rw [ht]
  have hg : T.conjTranspose * T = H * H := by
    ext i j
    fin_cases i <;> fin_cases j <;>
      simp [T, H, Matrix.mul_apply, Matrix.conjTranspose_apply, Fin.sum_univ_succ,
        Matrix.of_apply]
    all_goals ring
  dsimp only
  intro x
  rw [gramFactor hg, Fin.prod_univ_two]
  have hminus : (x • (1 : Matrix (Fin 2) (Fin 2) ℂ) - H).det = (x-m 0)*(x+m 1) := by
    simp [H, b, Matrix.det_fin_two, Matrix.of_apply]
    linear_combination -ha
  have hplus : (x • (1 : Matrix (Fin 2) (Fin 2) ℂ) + H).det = (x+m 0)*(x-m 1) := by
    simp [H, b, Matrix.det_fin_two, Matrix.of_apply]
    linear_combination -ha
  rw [hminus, hplus]
  ring

private theorem smallThree (m : Fin 3 → ℝ) (hm : ∀ i, 0 ≤ m i) :
    ∃ c : Fin 3 → ℂ,
      let T := ∑ k : Fin 3, c k • shift 3 ^ (k : ℕ)
      ∀ x : ℂ, (x ^ 2 • (1 : Matrix (Fin 3) (Fin 3) ℂ) - T.conjTranspose * T).det =
        ∏ i, (x ^ 2 - (m i : ℂ) ^ 2) := by
  let σ := Tuple.sort m
  let p := m (σ 2)
  let q := m (σ 1)
  let r := m (σ 0)
  have hrq : r ≤ q := Tuple.monotone_sort m (by decide : (0 : Fin 3) ≤ 1)
  have hqp : q ≤ p := Tuple.monotone_sort m (by decide : (1 : Fin 3) ≤ 2)
  obtain ⟨a, b, hacube, hbsq⟩ := parameters (hm (σ 0)) hrq hqp
  let c := p-q+r-a
  let H : Matrix (Fin 3) (Fin 3) ℂ := !![0, 0, a; 0, a, b; a, b, c]
  let T : Matrix (Fin 3) (Fin 3) ℂ := !![a, b, c; 0, a, b; 0, 0, a]
  have ha : (a : ℂ)^3 = (p : ℂ)*q*r := by exact_mod_cast hacube
  have hb : (b : ℂ)^2 = (a : ℂ)*(p-q+r) - 2*a^2 + p*q-p*r+q*r := by
    exact_mod_cast hbsq
  refine ⟨![(a : ℂ), (b : ℂ), (c : ℂ)], ?_⟩
  have ht : (∑ k : Fin 3, ![(a : ℂ), (b : ℂ), (c : ℂ)] k • shift 3 ^ (k : ℕ)) = T := by
    ext i j
    fin_cases i <;> fin_cases j <;>
      norm_num [T, shift, Fin.sum_univ_succ, Matrix.one_apply, Matrix.mul_apply, sq]
  rw [ht]
  have hg : T.conjTranspose * T = H * H := by
    ext i j
    fin_cases i <;> fin_cases j <;>
      simp [T, H, Matrix.mul_apply, Matrix.conjTranspose_apply, Fin.sum_univ_succ,
        Matrix.of_apply] <;> ring
  dsimp only
  intro x
  rw [gramFactor hg]
  have hminus : (x • (1 : Matrix (Fin 3) (Fin 3) ℂ) - H).det = (x-p)*(x+q)*(x-r) := by
    simp [H, c, Matrix.det_fin_three, Matrix.of_apply]
    linear_combination ha - x*hb
  have hplus : (x • (1 : Matrix (Fin 3) (Fin 3) ℂ) + H).det = (x+p)*(x-q)*(x+r) := by
    simp [H, c, Matrix.det_fin_three, Matrix.of_apply]
    linear_combination -ha - x*hb
  rw [hminus, hplus, ← σ.bijective.prod_comp (fun i => x^2 - (m i : ℂ)^2), Fin.prod_univ_three]
  change _ = (x^2-(r : ℂ)^2)*(x^2-(q : ℂ)^2)*(x^2-(p : ℂ)^2)
  ring

def H1 : Prop :=
  ∀ n : ℕ, 4 ≤ n → ∀ m : Fin n → ℝ, (∀ i, 0 ≤ m i) → ∃ c : Fin n → ℂ,
    let T := ∑ k : Fin n, c k • OMA.S_mo_139635.shift n ^ (k : ℕ)
    ∀ x : ℂ, (x ^ 2 • (1 : Matrix (Fin n) (Fin n) ℂ) - T.conjTranspose * T).det =
      ∏ i, (x ^ 2 - (m i : ℂ) ^ 2)

def H2 : Prop :=
  ∀ (n : ℕ) (m : Fin n → ℝ), (∀ i, 0 ≤ m i) → ∀ T : Matrix (Fin n) (Fin n) ℂ,
    (∀ x : ℂ, (x ^ 2 • (1 : Matrix (Fin n) (Fin n) ℂ) - T.conjTranspose * T).det =
      ∏ i, (x ^ 2 - (m i : ℂ) ^ 2)) →
    ∃ U V : Matrix.unitaryGroup (Fin n) ℂ,
      (U : Matrix (Fin n) (Fin n) ℂ) * Matrix.diagonal (fun i => (m i : ℂ)) *
        (V : Matrix (Fin n) (Fin n) ℂ) = T

theorem main : H1 → H2 → type_of% @OMA.S_mo_139635.main := by
  intro large spectral n m hm
  have existsCoeffs : ∃ c : Fin n → ℂ,
      let T := ∑ k : Fin n, c k • shift n ^ (k : ℕ)
      ∀ x : ℂ, (x ^ 2 • (1 : Matrix (Fin n) (Fin n) ℂ) - T.conjTranspose * T).det =
        ∏ i, (x ^ 2 - (m i : ℂ) ^ 2) := by
    by_cases hn : 4 ≤ n
    · exact large n hn m hm
    interval_cases n
    · refine ⟨0, ?_⟩
      dsimp only
      intro x
      simp
    · refine ⟨fun i => (m i : ℂ), ?_⟩
      dsimp only
      intro x
      simp [sq]
    · exact smallTwo m hm
    · exact smallThree m hm
  obtain ⟨c, hc⟩ := existsCoeffs
  obtain ⟨U, V, huv⟩ := spectral n m hm ((∑ k : Fin n, c k • shift n ^ (k : ℕ))) hc
  exact ⟨U, V, c, huv⟩

end OMA.R_mo_139635_R1
