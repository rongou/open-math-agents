import OMAReductions.R_mo_93454_R1
import Mathlib.Analysis.SpecialFunctions.Complex.Circle
import Mathlib.Algebra.Polynomial.Roots
import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
import Mathlib.LinearAlgebra.Dimension.Finrank
import Mathlib.Analysis.Complex.Polynomial.Basic

-- Step mo-93454.R1.H3 of reduction mo-93454.R1.
-- The body below is the ACCEPTED root proof proofs/mo-93454.lean vendored verbatim, except: line 1 is the
-- reduction import (the root imported OMAStatements.S_mo_93454, which the reduction imports), its Mathlib
-- imports follow it; and its final theorem is renamed (OMA.solution -> oma_root_main_mo_93454).
-- The step is derived from the root proof in the tail after it. All credit for the proof goes
-- to its authors. Assembled by @poyih (Claude Code, claude-opus-5-5).

/-!
# Proof of MathOverflow 93454

Complete formal proof of `OMA.S_mo_93454.main`:
1. Multiplicity `≥ 2` of the fundamental `SU(2)⁴`-representation `(ℂ²)⊗⁴` in `Sym³((ℂ²)⊗⁴)`.
2. Irreducibility of `Sym^m(ℂ^N)` as an `SU(N)`-representation for all `N ≥ 1`, `m ≥ 0`.
3. Multiplicity-freeness of `Sym^m(ℂ^{N₁} ⊗ ℂ^{N₂})` for `S = 2`.
4. Generalized Schur–Weyl / Kronecker isomorphism and irreducibility of the `S_m`-multiplicity
   spaces `Hom_{SU(n)}(V, (ℂ^n)^{⊗ m})` via polarization, stereographic `S³` Zariski density,
   and the finite-dimensional `∗`-algebra Double Centralizer Theorem.
-/

namespace OMA.P_mo_93454

open OMA.S_mo_93454
open scoped Matrix

/-! ## Section 1: Basic Apply Lemmas, Weight Decomposition, Matrix Constructors, and Part 1 -/

private lemma singleTensorRep_apply (n m : ℕ) (g : SU n) (T : SingleTensorPower n m) (α : Fin m → Fin n) :
    singleTensorRep n m g T α =
      ∑ β : Fin m → Fin n, (∏ k : Fin m, g.1.1 (α k) (β k)) * T β := rfl

private lemma tensorRep_apply {S : ℕ} (N : Fin S → ℕ) (m : ℕ) (g : ProductSU N)
    (T : TensorPower N m) (α : Fin m → MultiIdx N) :
    tensorRep N m g T α =
      ∑ β : Fin m → MultiIdx N, (∏ k : Fin m, ∏ i : Fin S, (g i).1.1 (α k i) (β k i)) * T β := rfl

private lemma prodRep_apply {S : ℕ} {N d : Fin S → ℕ}
    (ρ : ∀ i : Fin S, SU (N i) →* ((Fin (d i) → ℂ) →ₗ[ℂ] (Fin (d i) → ℂ)))
    (g : ProductSU N) (f : (∀ i : Fin S, Fin (d i)) → ℂ) (a : ∀ i : Fin S, Fin (d i)) :
    prodRep ρ g f a =
      ∑ b : ∀ i : Fin S, Fin (d i), (∏ i : Fin S, ρ i (g i) (Pi.single (b i) 1) (a i)) * f b := rfl

private lemma permSingle_apply (n m : ℕ) (σ : Equiv.Perm (Fin m)) (T : SingleTensorPower n m)
    (α : Fin m → Fin n) :
    permSingle n m σ T α = T (fun k => α (σ k)) := rfl

private lemma permTensor_apply {S : ℕ} (N : Fin S → ℕ) (m : ℕ) (σ : Equiv.Perm (Fin m))
    (T : TensorPower N m) (α : Fin m → MultiIdx N) :
    permTensor N m σ T α = T (fun k => α (σ k)) := rfl

/-- If a `G`-invariant subspace `W` contains a finite linear combination of eigenvectors with
pairwise distinct `G`-characters, then `W` contains every individual summand. -/
private lemma weight_mem_of_distinct_chars {G V ι : Type*} [Group G] [AddCommGroup V] [Module ℂ V]
    (ρ : G →* (V →ₗ[ℂ] V)) (W : Submodule ℂ V)
    (hW : ∀ g : G, ∀ v ∈ W, ρ g v ∈ W)
    (v : ι → V) (χ : ι → G → ℂ)
    (heig : ∀ i g, ρ g (v i) = χ i g • v i)
    (hdist : ∀ i j, i ≠ j → ∃ g : G, χ i g ≠ χ j g)
    (s : Finset ι) (c : ι → ℂ)
    (hmem : ∑ i ∈ s, c i • v i ∈ W) :
    ∀ i ∈ s, c i • v i ∈ W := by
  classical
  induction hcard : s.card using Nat.strong_induction_on generalizing s c with
  | h k ih =>
    intro i hi
    by_cases h1 : s.card ≤ 1
    · have hs : s = {i} := by
        have hle := Finset.card_le_one.mp h1
        ext x
        exact ⟨fun hx => Finset.mem_singleton.mpr (hle x hx i hi),
          fun hx => Finset.mem_singleton.mp hx ▸ hi⟩
      rw [hs, Finset.sum_singleton] at hmem
      exact hmem
    · have hgt : 1 < s.card := Nat.lt_of_not_ge h1
      obtain ⟨j, hj, hji⟩ := Finset.exists_mem_ne hgt i
      obtain ⟨g, hg⟩ := hdist i j hji.symm
      have hdiff : ∑ r ∈ s.erase j, ((χ r g - χ j g) * c r) • v r ∈ W := by
        have h1' : ρ g (∑ r ∈ s, c r • v r) - χ j g • (∑ r ∈ s, c r • v r) ∈ W :=
          W.sub_mem (hW g _ hmem) (W.smul_mem _ hmem)
        have heq : ρ g (∑ r ∈ s, c r • v r) - χ j g • (∑ r ∈ s, c r • v r) =
            ∑ r ∈ s.erase j, ((χ r g - χ j g) * c r) • v r := by
          rw [map_sum, Finset.smul_sum, ← Finset.sum_sub_distrib]
          rw [← Finset.add_sum_erase s _ hj]
          have h0 : ρ g (c j • v j) - χ j g • (c j • v j) = 0 := by
            rw [map_smul, heig, smul_smul, smul_smul, mul_comm (c j), sub_self]
          rw [h0, zero_add]
          refine Finset.sum_congr rfl fun r _ => ?_
          rw [map_smul, heig, smul_smul, smul_smul, ← sub_smul]
          congr 1
          ring
        rwa [heq] at h1'
      have hcard_er : (s.erase j).card < k := by
        rw [← hcard]; exact Finset.card_erase_lt_of_mem hj
      have hi_er : i ∈ s.erase j := Finset.mem_erase.mpr ⟨hji.symm, hi⟩
      have hterm := ih _ hcard_er (s.erase j) (fun r => (χ r g - χ j g) * c r) hdiff rfl i hi_er
      have hne : χ i g - χ j g ≠ 0 := sub_ne_zero.mpr hg
      have hscaled := W.smul_mem (χ i g - χ j g)⁻¹ hterm
      rwa [smul_smul, ← mul_assoc, inv_mul_cancel₀ hne, one_mul] at hscaled

/-- Helper to construct an element of `SU n` from a matrix `U` with `Uᴴ * U = 1` and `det U = 1`. -/
private def mkSU {n : ℕ} (U : Matrix (Fin n) (Fin n) ℂ)
    (hU : Uᴴ * U = 1) (hdet : U.det = 1) : SU n :=
  ⟨⟨U, Matrix.mem_unitaryGroup_iff'.mpr hU⟩, hdet⟩

/-- Diagonal element of `SU n` from unit-modulus diagonal entries of product `1`. -/
private def diagSU {n : ℕ} (z : Fin n → ℂ) (hunit : ∀ i, star (z i) * z i = 1)
    (hprod : ∏ i, z i = 1) : SU n :=
  mkSU (Matrix.diagonal z)
    (by
      ext i j
      simp only [Matrix.mul_apply, Matrix.conjTranspose_apply, Matrix.diagonal_apply,
        Matrix.one_apply]
      rw [Finset.sum_eq_single i]
      · by_cases hij : i = j
        · subst hij; simpa [Complex.star_def] using hunit i
        · simp [hij]
      · intro k _ hki; simp [hki]
      · intro h; exact absurd (Finset.mem_univ i) h)
    (by rw [Matrix.det_diagonal]; exact hprod)

/-- Diagonal element `diag(z, star z)` in `SU 2` for `|z| = 1`. -/
private def diagSU2 (z : ℂ) (hz : star z * z = 1) : SU 2 :=
  diagSU ![z, star z]
    (fun i => by
      fin_cases i
      · exact hz
      · simpa [mul_comm] using hz)
    (by
      rw [Fin.prod_univ_two]
      simpa [mul_comm] using hz)

/-- Real rotation matrix in `SU 2` for `c² + s² = 1`. -/
private def rotSU2 (c s : ℝ) (hcs : c ^ 2 + s ^ 2 = 1) : SU 2 :=
  let M : Matrix (Fin 2) (Fin 2) ℂ := ![![(c : ℂ), (s : ℂ)], ![-(s : ℂ), (c : ℂ)]]
  have hcsC : (c : ℂ) ^ 2 + (s : ℂ) ^ 2 = 1 := by exact_mod_cast hcs
  mkSU M
    (by
      ext i j
      rw [Matrix.mul_apply, Fin.sum_univ_two]
      simp only [Matrix.conjTranspose_apply]
      fin_cases i <;> fin_cases j
      · simp [M]; linear_combination hcsC
      · simp [M]; ring
      · simp [M]; ring
      · simp [M]; linear_combination hcsC)
    (by
      rw [Matrix.det_fin_two]
      simp [M]
      linear_combination hcsC)

/-- Helper to split a sum over `Finset.univ` into terms at `r`, `s` (`r ≠ s`) and the rest. -/
private lemma sum_split_two {α β : Type*} [Fintype α] [DecidableEq α] [AddCommMonoid β]
    (r s : α) (hrs : r ≠ s) (f : α → β) :
    ∑ k : α, f k = f r + f s + ∑ k ∈ (Finset.univ.erase r).erase s, f k := by
  rw [← Finset.add_sum_erase Finset.univ f (Finset.mem_univ r)]
  rw [← Finset.add_sum_erase (Finset.univ.erase r) f (Finset.mem_erase.mpr ⟨hrs.symm, Finset.mem_univ s⟩)]
  rw [add_assoc]

/-- Helper to split a product over `Finset.univ` into terms at `r`, `s` (`r ≠ s`) and the rest. -/
private lemma prod_split_two {α β : Type*} [Fintype α] [DecidableEq α] [CommMonoid β]
    (r s : α) (hrs : r ≠ s) (f : α → β) :
    ∏ k : α, f k = f r * f s * ∏ k ∈ (Finset.univ.erase r).erase s, f k := by
  rw [← Finset.mul_prod_erase Finset.univ f (Finset.mem_univ r)]
  rw [← Finset.mul_prod_erase (Finset.univ.erase r) f (Finset.mem_erase.mpr ⟨hrs.symm, Finset.mem_univ s⟩)]
  rw [mul_assoc]

/-- Planar rotation in coordinates `(r, s)` embedded in `SU n` for `r ≠ s` and `c² + t² = 1`. -/
private def rotSU (n : ℕ) (r s : Fin n) (hrs : r ≠ s) (c t : ℝ) (hct : c ^ 2 + t ^ 2 = 1) : SU n :=
  let M : Matrix (Fin n) (Fin n) ℂ := fun a b =>
    if a = r ∧ b = r then (c : ℂ)
    else if a = r ∧ b = s then (t : ℂ)
    else if a = s ∧ b = r then -(t : ℂ)
    else if a = s ∧ b = s then (c : ℂ)
    else if a = b then 1
    else 0
  have hctC : (c : ℂ) ^ 2 + (t : ℂ) ^ 2 = 1 := by exact_mod_cast hct
  mkSU M
    (by
      ext a b
      rw [Matrix.mul_apply, sum_split_two r s hrs]
      simp only [Matrix.conjTranspose_apply, Matrix.one_apply]
      have hM_rr : M r r = (c : ℂ) := by simp [M]
      have hM_rs : M r s = (t : ℂ) := by simp [M, hrs.symm]
      have hM_sr : M s r = -(t : ℂ) := by simp [M, hrs.symm]
      have hM_ss : M s s = (c : ℂ) := by simp [M, hrs.symm]
      have hM_ro : ∀ x, x ≠ r → x ≠ s → M r x = 0 := fun x h1 h2 => by simp [M, h1, h2, hrs, Ne.symm h1]
      have hM_so : ∀ x, x ≠ r → x ≠ s → M s x = 0 := fun x h1 h2 => by simp [M, h1, h2, hrs.symm, Ne.symm h2]
      have hM_oo : ∀ k x, k ≠ r → k ≠ s → M k x = if k = x then 1 else 0 := fun k x h1 h2 => by
        simp [M, h1, h2]
      have hrest : ∑ k ∈ (Finset.univ.erase r).erase s, star (M k a) * M k b =
          if a ≠ r ∧ a ≠ s ∧ a = b then 1 else 0 := by
        by_cases ha : a ≠ r ∧ a ≠ s
        · have hamem : a ∈ (Finset.univ.erase r).erase s :=
            Finset.mem_erase.mpr ⟨ha.2, Finset.mem_erase.mpr ⟨ha.1, Finset.mem_univ a⟩⟩
          rw [Finset.sum_eq_single a]
          · rw [hM_oo a a ha.1 ha.2, hM_oo a b ha.1 ha.2]
            by_cases hab : a = b
            · subst hab; simp [ha.1, ha.2]
            · simp [hab]
          · intro k hk hka
            have hks : k ≠ s := (Finset.mem_erase.mp hk).1
            have hkr : k ≠ r := (Finset.mem_erase.mp (Finset.mem_erase.mp hk).2).1
            rw [hM_oo k a hkr hks]
            simp [hka]
          · intro h; exact absurd hamem h
        · rw [Finset.sum_eq_zero]
          · have hnot : ¬(a ≠ r ∧ a ≠ s ∧ a = b) := fun h => ha ⟨h.1, h.2.1⟩
            simp [hnot]
          · intro k hk
            have hks : k ≠ s := (Finset.mem_erase.mp hk).1
            have hkr : k ≠ r := (Finset.mem_erase.mp (Finset.mem_erase.mp hk).2).1
            have hka : k ≠ a := fun h => ha ⟨h ▸ hkr, h ▸ hks⟩
            rw [hM_oo k a hkr hks]
            simp [hka]
      rw [hrest]
      by_cases har : a = r
      · rw [har]
        by_cases hbr : b = r
        · rw [hbr, hM_rr, hM_sr]
          simp only [Complex.star_def, Complex.conj_ofReal, map_neg, ne_eq, not_true_eq_false,
            false_and, ↓reduceIte, add_zero]
          linear_combination hctC
        · by_cases hbs : b = s
          · rw [hbs, hM_rr, hM_rs, hM_sr, hM_ss]
            simp only [Complex.star_def, Complex.conj_ofReal, map_neg, ne_eq, not_true_eq_false,
              false_and, ↓reduceIte, add_zero, hrs]
            ring
          · rw [hM_ro b hbr hbs, hM_so b hbr hbs]
            simp [Ne.symm hbr]
      · by_cases has : a = s
        · rw [has]
          by_cases hbr : b = r
          · rw [hbr, hM_rr, hM_rs, hM_sr, hM_ss]
            simp only [Complex.star_def, Complex.conj_ofReal, ne_eq, not_true_eq_false,
              and_false, ↓reduceIte, add_zero, hrs.symm]
            ring
          · by_cases hbs : b = s
            · rw [hbs, hM_rs, hM_ss]
              simp only [Complex.star_def, Complex.conj_ofReal, ne_eq, not_true_eq_false,
                false_and, and_false, ↓reduceIte, add_zero]
              linear_combination hctC
            · rw [hM_ro b hbr hbs, hM_so b hbr hbs]
              simp [Ne.symm hbs]
        · rw [hM_ro a har has, hM_so a har has]
          by_cases hab : a = b
          · subst hab; simp [har, has]
          · simp [hab])
    (by
      rw [Matrix.det_apply']
      have hterm : ∀ σ : Equiv.Perm (Fin n),
          (∏ k : Fin n, M (σ k) k) ≠ 0 → σ = 1 ∨ σ = Equiv.swap r s := by
        intro σ hne
        have hfix : ∀ k : Fin n, k ≠ r → k ≠ s → σ k = k := by
          intro k hkr hks
          have hk : M (σ k) k ≠ 0 := fun h0 => hne (Finset.prod_eq_zero (Finset.mem_univ k) h0)
          by_contra hne'
          exact hk (by simp [M, hkr, hks, hne'])
        have hsr : σ r = r ∨ σ r = s := by
          have hk : M (σ r) r ≠ 0 := fun h0 => hne (Finset.prod_eq_zero (Finset.mem_univ r) h0)
          by_contra h; push Not at h
          exact hk (by simp [M, h.1, h.2, hrs])
        have hss : σ s = r ∨ σ s = s := by
          have hk : M (σ s) s ≠ 0 := fun h0 => hne (Finset.prod_eq_zero (Finset.mem_univ s) h0)
          by_contra h; push Not at h
          exact hk (by simp [M, h.1, h.2, hrs.symm])
        rcases hsr with hr | hr
        · left
          ext k
          by_cases hkr : k = r
          · simp [hkr, hr]
          · by_cases hks : k = s
            · rcases hss with hsr' | hss'
              · exact absurd (σ.injective (hsr'.trans hr.symm)) hrs.symm
              · simp [hks, hss']
            · simp [hfix k hkr hks]
        · right
          ext k
          by_cases hkr : k = r
          · simp [hkr, hr]
          · by_cases hks : k = s
            · rcases hss with hsr' | hss'
              · simp [hks, hsr']
              · exact absurd (σ.injective (hss'.trans hr.symm)) hrs.symm
            · simp [Equiv.swap_apply_of_ne_of_ne hkr hks, hfix k hkr hks]
      have hswap_ne : (1 : Equiv.Perm (Fin n)) ≠ Equiv.swap r s := by
        intro h; exact hrs (by simpa using congrArg (fun e => e r) h)
      rw [sum_split_two (1 : Equiv.Perm (Fin n)) (Equiv.swap r s) hswap_ne]
      have hrest : ∑ σ ∈ (Finset.univ.erase (1 : Equiv.Perm (Fin n))).erase (Equiv.swap r s),
          (Equiv.Perm.sign σ : ℂ) * ∏ k : Fin n, M (σ k) k = 0 := by
        refine Finset.sum_eq_zero fun σ hσ => ?_
        have h1 : σ ≠ Equiv.swap r s := (Finset.mem_erase.mp hσ).1
        have h2 : σ ≠ 1 := (Finset.mem_erase.mp (Finset.mem_erase.mp hσ).2).1
        by_contra hne
        have hmul : ∏ k : Fin n, M (σ k) k ≠ 0 := fun h0 => hne (by simp [h0])
        rcases hterm σ hmul with rfl | rfl
        · exact h2 rfl
        · exact h1 rfl
      have hprod1 : ∏ k : Fin n, M k k = (c : ℂ) ^ 2 := by
        rw [prod_split_two r s hrs]
        have h1 : ∏ k ∈ (Finset.univ.erase r).erase s, M k k = 1 :=
          Finset.prod_eq_one fun k hk => by
            have hks : k ≠ s := (Finset.mem_erase.mp hk).1
            have hkr : k ≠ r := (Finset.mem_erase.mp (Finset.mem_erase.mp hk).2).1
            simp [M, hkr, hks]
        rw [h1, mul_one]
        simp [M, hrs.symm, sq]
      have hprod2 : ∏ k : Fin n, M (Equiv.swap r s k) k = -((t : ℂ) ^ 2) := by
        rw [prod_split_two r s hrs]
        have h1 : ∏ k ∈ (Finset.univ.erase r).erase s, M (Equiv.swap r s k) k = 1 :=
          Finset.prod_eq_one fun k hk => by
            have hks : k ≠ s := (Finset.mem_erase.mp hk).1
            have hkr : k ≠ r := (Finset.mem_erase.mp (Finset.mem_erase.mp hk).2).1
            simp [M, Equiv.swap_apply_of_ne_of_ne hkr hks, hkr, hks]
        rw [h1, mul_one]
        simp [M, hrs, hrs.symm, sq]
      rw [hrest, add_zero]
      simp only [Equiv.Perm.sign_one, Equiv.Perm.sign_swap hrs, Units.val_one, Units.val_neg,
        Int.cast_one, Int.cast_neg, one_mul, neg_one_mul, Equiv.Perm.coe_one, id_eq,
        hprod1, hprod2, neg_neg]
      exact hctC)

/-! ### Part 1: `S = 4`, `N = (2,2,2,2)`, `m = 3` is not multiplicity-free -/

/-- The standard 2-dimensional representation of `SU 2` on `Fin 2 → ℂ`. -/
private def stdSU2Rep : SU 2 →* ((Fin 2 → ℂ) →ₗ[ℂ] (Fin 2 → ℂ)) where
  toFun g :=
    { toFun := fun v a => ∑ b : Fin 2, g.1.1 a b * v b
      map_add' := fun u v => by ext a; simp [mul_add, Finset.sum_add_distrib]
      map_smul' := fun c v => by
        ext a; simp only [Pi.smul_apply, smul_eq_mul, RingHom.id_apply, Finset.mul_sum]
        refine Finset.sum_congr rfl fun b _ => ?_; ring }
  map_one' := by
    apply LinearMap.ext; intro v; ext a
    simp only [LinearMap.coe_mk, AddHom.coe_mk, Module.End.one_apply, Fin.sum_univ_two]
    fin_cases a
    · change (1 : Matrix (Fin 2) (Fin 2) ℂ) 0 0 * v 0 + (1 : Matrix (Fin 2) (Fin 2) ℂ) 0 1 * v 1 = v 0
      simp
    · change (1 : Matrix (Fin 2) (Fin 2) ℂ) 1 0 * v 0 + (1 : Matrix (Fin 2) (Fin 2) ℂ) 1 1 * v 1 = v 1
      simp
  map_mul' g₁ g₂ := by
    apply LinearMap.ext; intro v; ext a
    simp only [LinearMap.coe_mk, AddHom.coe_mk, Module.End.mul_apply, Fin.sum_univ_two]
    have h0 : (g₁ * g₂).1.1 a 0 = g₁.1.1 a 0 * g₂.1.1 0 0 + g₁.1.1 a 1 * g₂.1.1 1 0 := by
      change (g₁.1.1 * g₂.1.1) a 0 = _
      rw [Matrix.mul_apply, Fin.sum_univ_two]
    have h1 : (g₁ * g₂).1.1 a 1 = g₁.1.1 a 0 * g₂.1.1 0 1 + g₁.1.1 a 1 * g₂.1.1 1 1 := by
      change (g₁.1.1 * g₂.1.1) a 1 = _
      rw [Matrix.mul_apply, Fin.sum_univ_two]
    rw [h0, h1]
    ring

private lemma stdSU2Rep_apply (g : SU 2) (v : Fin 2 → ℂ) (a : Fin 2) :
    stdSU2Rep g v a = ∑ b : Fin 2, g.1.1 a b * v b := rfl

private lemma stdSU2Rep_single (g : SU 2) (b a : Fin 2) :
    stdSU2Rep g (Pi.single b 1) a = g.1.1 a b := by
  rw [stdSU2Rep_apply, Finset.sum_eq_single b]
  · simp
  · intro y _ hy; simp [Pi.single_eq_of_ne hy]
  · intro h; exact absurd (Finset.mem_univ b) h

/-- The external tensor product `(ℂ²)⊗⁴` is an irreducible `SU(2)⁴`-representation. -/
private lemma prodRep_stdSU2_irreducible :
    IsIrreducibleRep (prodRep (fun _ : Fin 4 => stdSU2Rep)) := by
  refine ⟨inferInstance, ?_⟩
  intro W hW
  by_cases hbot : W = ⊥
  · exact Or.inl hbot
  · right
    have hne : ∃ w ∈ W, w ≠ 0 := by
      by_contra h; push Not at h
      exact hbot (eq_bot_iff.mpr fun w hw => by rw [Submodule.mem_bot]; exact h w hw)
    obtain ⟨w, hwW, hw0⟩ := hne
    let G := ProductSU (fun _ : Fin 4 => 2)
    let χ : (Fin 4 → Fin 2) → G → ℂ := fun a g => ∏ i : Fin 4, (g i).1.1 (a i) (a i)
    have hdiag_eig : ∀ (a : Fin 4 → Fin 2) (g : G),
        (∀ i : Fin 4, ∀ x y : Fin 2, x ≠ y → (g i).1.1 x y = 0) →
        prodRep (fun _ : Fin 4 => stdSU2Rep) g (Pi.single a 1) =
          χ a g • Pi.single a 1 := by
      intro a g hdiag
      ext b
      rw [prodRep_apply, Finset.sum_eq_single a]
      · simp only [stdSU2Rep_single, Pi.single_eq_same, mul_one, Pi.smul_apply, smul_eq_mul]
        by_cases hba : b = a
        · subst hba; simp [χ]
        · simp only [Pi.single_eq_of_ne hba, mul_zero]
          have ⟨i, hi⟩ : ∃ i, b i ≠ a i := by
            by_contra h; push Not at h; exact hba (funext h)
          exact Finset.prod_eq_zero (Finset.mem_univ i) (hdiag i (b i) (a i) hi)
      · intro c _ hca; simp [Pi.single_eq_of_ne hca]
      · intro h; exact absurd (Finset.mem_univ a) h
    let T := Fin 4 → ↥(Metric.sphere (0 : ℂ) 1)
    let toSU : T →* G :=
      { toFun := fun z i => diagSU2 (z i).1 (by
          have hz := mem_sphere_zero_iff_norm.mp (z i).2
          have hmul : star (z i).1 * (z i).1 = (‖(z i).1‖ ^ 2 : ℂ) := by
            rw [Complex.star_def, Complex.conj_mul']
          rw [hmul, hz]; norm_num)
        map_one' := by
          funext i; apply Subtype.ext; apply Subtype.ext; ext a b
          change (Matrix.diagonal ![(1 : ℂ), star (1 : ℂ)]) a b = (1 : Matrix (Fin 2) (Fin 2) ℂ) a b
          fin_cases a <;> fin_cases b <;> simp
        map_mul' := fun z₁ z₂ => by
          funext i; apply Subtype.ext; apply Subtype.ext; ext a b
          change (Matrix.diagonal ![(z₁ i).1 * (z₂ i).1, star ((z₁ i).1 * (z₂ i).1)]) a b =
            (Matrix.diagonal ![(z₁ i).1, star (z₁ i).1] *
              Matrix.diagonal ![(z₂ i).1, star (z₂ i).1]) a b
          rw [Matrix.diagonal_mul_diagonal]
          fin_cases a <;> fin_cases b <;> simp }
    let ρT : T →* (((Fin 4 → Fin 2) → ℂ) →ₗ[ℂ] ((Fin 4 → Fin 2) → ℂ)) :=
      (prodRep (fun _ : Fin 4 => stdSU2Rep)).comp toSU
    have hWT : ∀ t : T, ∀ v ∈ W, ρT t v ∈ W := fun t v hv => hW (toSU t) v hv
    have heigT : ∀ (a : Fin 4 → Fin 2) (t : T),
        ρT t (Pi.single a 1) = (χ a (toSU t)) • Pi.single a 1 := by
      intro a t
      exact hdiag_eig a (toSU t) fun i x y hxy => by
        fin_cases x <;> fin_cases y <;> simp_all [toSU, diagSU2, diagSU, mkSU]
    have hdistT : ∀ a b : Fin 4 → Fin 2, a ≠ b → ∃ t : T, χ a (toSU t) ≠ χ b (toSU t) := by
      intro a b hab
      have ⟨i, hi⟩ : ∃ i, a i ≠ b i := by
        by_contra h; push Not at h; exact hab (funext h)
      let Iu : ↥(Metric.sphere (0 : ℂ) 1) := ⟨Complex.I, by simp⟩
      let t : T := fun j => if j = i then Iu else 1
      refine ⟨t, ?_⟩
      have hval : ∀ c : Fin 4 → Fin 2, χ c (toSU t) = if c i = 0 then Complex.I else -Complex.I := by
        intro c
        dsimp only [χ]
        rw [Finset.prod_eq_single i]
        · have hc : c i = 0 ∨ c i = 1 := by omega
          rcases hc with h0 | h1
          · simp [h0, t, Iu, toSU, diagSU2, diagSU, mkSU]
          · simp [h1, t, Iu, toSU, diagSU2, diagSU, mkSU]
        · intro j _ hji
          have hc : c j = 0 ∨ c j = 1 := by omega
          rcases hc with h0 | h1
          · simp [h0, hji, t, toSU, diagSU2, diagSU, mkSU]
          · simp [h1, hji, t, toSU, diagSU2, diagSU, mkSU]
        · intro h; exact absurd (Finset.mem_univ i) h
      rw [hval a, hval b]
      have ha : a i = 0 ∨ a i = 1 := by omega
      have hb : b i = 0 ∨ b i = 1 := by omega
      rcases ha with ha | ha <;> rcases hb with hb | hb
      · exact absurd (ha.trans hb.symm) hi
      · simp [ha, hb]; intro h; have := congrArg Complex.im h; norm_num at this
      · simp [ha, hb]; intro h; have := congrArg Complex.im h; norm_num at this
      · exact absurd (ha.trans hb.symm) hi
    have hw_decomp : w = ∑ a : Fin 4 → Fin 2, w a • Pi.single a (1 : ℂ) := by
      ext b; simp [Pi.single_apply]
    have ⟨a₀, ha₀⟩ : ∃ a₀ : Fin 4 → Fin 2, w a₀ ≠ 0 := by
      by_contra h; push Not at h; exact hw0 (funext h)
    have hmem_a₀ : Pi.single a₀ (1 : ℂ) ∈ W := by
      have h1 := weight_mem_of_distinct_chars ρT W hWT (fun a => Pi.single a 1)
        (fun a t => χ a (toSU t)) heigT hdistT Finset.univ w (hw_decomp ▸ hwW) a₀ (Finset.mem_univ a₀)
      have h2 := W.smul_mem (w a₀)⁻¹ h1
      rwa [smul_smul, inv_mul_cancel₀ ha₀, one_smul] at h2
    have hflip : ∀ (a : Fin 4 → Fin 2) (i : Fin 4),
        Pi.single a (1 : ℂ) ∈ W →
        Pi.single (Function.update a i (1 - a i)) (1 : ℂ) ∈ W := by
      intro a i haW
      let J : SU 2 := rotSU2 0 1 (by norm_num)
      have hJ00 : J.1.1 0 0 = 0 := by simp [J, rotSU2, mkSU]
      have hJ01 : J.1.1 0 1 = 1 := by simp [J, rotSU2, mkSU]
      have hJ10 : J.1.1 1 0 = -1 := by simp [J, rotSU2, mkSU]
      have hJ11 : J.1.1 1 1 = 0 := by simp [J, rotSU2, mkSU]
      let g : G := fun j => if j = i then J else 1
      have hact : prodRep (fun _ : Fin 4 => stdSU2Rep) g (Pi.single a 1) =
          (if a i = 0 then (-1 : ℂ) else 1) • Pi.single (Function.update a i (1 - a i)) 1 := by
        ext b
        rw [prodRep_apply, Finset.sum_eq_single a]
        · simp only [stdSU2Rep_single, Pi.single_eq_same, mul_one, Pi.smul_apply, smul_eq_mul]
          by_cases hbeq : b = Function.update a i (1 - a i)
          · subst hbeq
            simp only [Pi.single_eq_same, mul_one]
            rw [Finset.prod_eq_single i]
            · simp only [g, ↓reduceIte, Function.update_self]
              have hai : a i = 0 ∨ a i = 1 := by omega
              rcases hai with h0 | h1
              · rw [h0]; simp [hJ10]
              · rw [h1]; simp [hJ01]
            · intro j _ hji
              simp [g, hji]
            · intro h; exact absurd (Finset.mem_univ i) h
          · simp only [Pi.single_eq_of_ne hbeq, mul_zero]
            have ⟨j, hj⟩ : ∃ j, b j ≠ Function.update a i (1 - a i) j := by
              by_contra h; push Not at h; exact hbeq (funext h)
            refine Finset.prod_eq_zero (Finset.mem_univ j) ?_
            by_cases hji : j = i
            · subst hji
              simp only [g, ↓reduceIte]
              simp only [Function.update_self] at hj
              have hai : a j = 0 ∨ a j = 1 := by omega
              have hbj : b j = 0 ∨ b j = 1 := by omega
              rcases hai with ha | ha <;> rcases hbj with hb | hb
              · rw [ha, hb]; exact hJ00
              · rw [ha, hb] at hj; exact absurd rfl hj
              · rw [ha, hb] at hj; exact absurd rfl hj
              · rw [ha, hb]; exact hJ11
            · simp only [Function.update_of_ne hji] at hj
              simp [g, hji, hj]
        · intro c _ hca; simp [Pi.single_eq_of_ne hca]
        · intro h; exact absurd (Finset.mem_univ a) h
      have hmem := hW g _ haW
      rw [hact] at hmem
      by_cases hai : a i = 0
      · simp only [hai, ↓reduceIte] at hmem
        have h1 := W.smul_mem (-1 : ℂ) hmem
        rw [smul_smul] at h1
        have hneg : (-1 : ℂ) * (-1 : ℂ) = 1 := by norm_num
        rw [hneg, one_smul] at h1
        rwa [← hai] at h1
      · simp only [hai, ↓reduceIte, one_smul] at hmem
        exact hmem
    have hall : ∀ b : Fin 4 → Fin 2, Pi.single b (1 : ℂ) ∈ W := by
      intro b
      have hstep : ∀ (k : ℕ) (hk : k ≤ 4),
          Pi.single (fun i : Fin 4 => if i.1 < k then b i else a₀ i) (1 : ℂ) ∈ W := by
        intro k hk
        induction k with
        | zero => simpa using hmem_a₀
        | succ k ih =>
          have hk' : k < 4 := hk
          have hprev := ih (Nat.le_of_lt hk')
          let idx : Fin 4 := ⟨k, hk'⟩
          by_cases heq : b idx = a₀ idx
          · convert hprev using 2
            ext i
            by_cases hi : i.1 < k
            · have hi' : i.1 < k + 1 := Nat.lt_succ_of_lt hi
              simp [hi, hi']
            · by_cases hi2 : i.1 = k
              · have : i = idx := Fin.ext hi2
                subst this
                simp [idx, heq]
              · have hi' : ¬ (i.1 < k + 1) := by omega
                simp [hi, hi']
          · have hfl := hflip _ idx hprev
            convert hfl using 2
            ext i
            by_cases hi : i.1 < k
            · have hi' : i.1 < k + 1 := Nat.lt_succ_of_lt hi
              have hne : i ≠ idx := fun h => by subst h; exact Nat.lt_irrefl k hi
              simp [hi, hi', Function.update_of_ne hne]
            · by_cases hi2 : i.1 = k
              · have : i = idx := Fin.ext hi2
                subst this
                have ha : a₀ idx = 0 ∨ a₀ idx = 1 := by omega
                have hb : b idx = 0 ∨ b idx = 1 := by omega
                simp only [idx, Nat.lt_succ_self, ↓reduceIte, Function.update_self,
                  lt_self_iff_false]
                rcases ha with ha | ha <;> rcases hb with hb | hb
                · exact absurd (hb.trans ha.symm) heq
                · rw [ha, hb]; rfl
                · rw [ha, hb]; rfl
                · exact absurd (hb.trans ha.symm) heq
              · have hi' : ¬ (i.1 < k + 1) := by omega
                have hne : i ≠ idx := fun h => by subst h; exact hi2 rfl
                simp [hi, hi', Function.update_of_ne hne]
      have h4 := hstep 4 (le_refl 4)
      convert h4 using 2
      ext i
      simp [i.2]
    rw [eq_top_iff]
    intro v _
    have hv : v = ∑ b : Fin 4 → Fin 2, v b • Pi.single b (1 : ℂ) := by
      ext a; simp [Pi.single_apply]
    rw [hv]
    exact W.sum_mem fun b _ => W.smul_mem (v b) (hall b)

/-- The `SU(2)`-invariant antisymmetric 2-tensor `ε = e₀ ⊗ e₁ - e₁ ⊗ e₀`. -/
private def eps2 (a b : Fin 2) : ℂ :=
  if a = 0 ∧ b = 1 then 1 else if a = 1 ∧ b = 0 then -1 else 0

private lemma eps2_SU2_inv (g : SU 2) (a d : Fin 2) :
    ∑ b : Fin 2, ∑ c : Fin 2, g.1.1 a b * g.1.1 d c * eps2 b c = eps2 a d := by
  have hdet : g.1.1 0 0 * g.1.1 1 1 - g.1.1 0 1 * g.1.1 1 0 = 1 := by
    have h : g.1.1.det = 1 := g.2
    rwa [Matrix.det_fin_two] at h
  fin_cases a <;> fin_cases d
  · simp [Fin.sum_univ_two, eps2]; ring
  · simp [Fin.sum_univ_two, eps2]; linear_combination hdet
  · simp [Fin.sum_univ_two, eps2]; linear_combination -hdet
  · simp [Fin.sum_univ_two, eps2]; ring

/-- First `SU(2)`-equivariant embedding `ℂ² → (ℂ²)⊗³`, `u ↦ u ⊗ ε`. -/
private def iota1 : (Fin 2 → ℂ) →ₗ[ℂ] SingleTensorPower 2 3 where
  toFun u α := u (α 0) * eps2 (α 1) (α 2)
  map_add' u v := by ext α; simp [add_mul]
  map_smul' c u := by ext α; simp [mul_assoc]

/-- Second `SU(2)`-equivariant embedding `ℂ² → (ℂ²)⊗³`, placing `u` in slot 1 and `ε` in slots (2,0). -/
private def iota2 : (Fin 2 → ℂ) →ₗ[ℂ] SingleTensorPower 2 3 where
  toFun u α := u (α 1) * eps2 (α 2) (α 0)
  map_add' u v := by ext α; simp [add_mul]
  map_smul' c u := by ext α; simp [mul_assoc]

private lemma iota1_equiv (g : SU 2) (u : Fin 2 → ℂ) :
    iota1 (stdSU2Rep g u) = singleTensorRep 2 3 g (iota1 u) := by
  ext α
  rw [singleTensorRep_apply]
  change (∑ b₀ : Fin 2, g.1.1 (α 0) b₀ * u b₀) * eps2 (α 1) (α 2) =
    ∑ β : Fin 3 → Fin 2, (∏ k : Fin 3, g.1.1 (α k) (β k)) * (u (β 0) * eps2 (β 1) (β 2))
  rw [← eps2_SU2_inv g (α 1) (α 2)]
  let e : (Fin 2 × Fin 2 × Fin 2) ≃ (Fin 3 → Fin 2) :=
    { toFun := fun p => ![p.1, p.2.1, p.2.2]
      invFun := fun β => (β 0, β 1, β 2)
      left_inv := fun ⟨_, _, _⟩ => rfl
      right_inv := fun β => by ext k; fin_cases k <;> rfl }
  rw [← Fintype.sum_equiv e _ _ (fun _ => rfl)]
  simp only [Fintype.sum_prod_type, e, Equiv.coe_fn_mk, Fin.prod_univ_three,
    Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]
  rw [Finset.sum_mul]
  refine Finset.sum_congr rfl fun b₀ _ => ?_
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun b₁ _ => ?_
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun b₂ _ => ?_
  ring

private lemma iota2_equiv (g : SU 2) (u : Fin 2 → ℂ) :
    iota2 (stdSU2Rep g u) = singleTensorRep 2 3 g (iota2 u) := by
  ext α
  rw [singleTensorRep_apply]
  change (∑ b₁ : Fin 2, g.1.1 (α 1) b₁ * u b₁) * eps2 (α 2) (α 0) =
    ∑ β : Fin 3 → Fin 2, (∏ k : Fin 3, g.1.1 (α k) (β k)) * (u (β 1) * eps2 (β 2) (β 0))
  rw [← eps2_SU2_inv g (α 2) (α 0)]
  let e : (Fin 2 × Fin 2 × Fin 2) ≃ (Fin 3 → Fin 2) :=
    { toFun := fun p => ![p.2.2, p.1, p.2.1]
      invFun := fun β => (β 1, β 2, β 0)
      left_inv := fun ⟨_, _, _⟩ => rfl
      right_inv := fun β => by ext k; fin_cases k <;> rfl }
  rw [← Fintype.sum_equiv e _ _ (fun _ => rfl)]
  simp only [Fintype.sum_prod_type, e, Equiv.coe_fn_mk, Fin.prod_univ_three,
    Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]
  rw [Finset.sum_mul]
  refine Finset.sum_congr rfl fun b₁ _ => ?_
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun b₂ _ => ?_
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun b₀ _ => ?_
  ring

/-- Symmetrized `SU(2)⁴`-equivariant intertwiner `(ℂ²)⊗⁴ → Sym³((ℂ²)⊗⁴)` indexed by
`c : Fin 4 → Fin 2` choosing `iota1` (`c i = 0`) or `iota2` (`c i = 1`) on each factor. -/
private def symIntertwiner (c : Fin 4 → Fin 2) :
    EquivHom (prodRep (fun _ : Fin 4 => stdSU2Rep)) (symRep (fun _ : Fin 4 => 2) 3) :=
  let ι : Fin 4 → (Fin 2 → ℂ) →ₗ[ℂ] SingleTensorPower 2 3 :=
    fun i => if c i = 0 then iota1 else iota2
  let Ψ : ((Fin 4 → Fin 2) → ℂ) →ₗ[ℂ] TensorPower (fun _ : Fin 4 => 2) 3 :=
    { toFun := fun v α =>
        ∑ a : Fin 4 → Fin 2, (∏ i : Fin 4, ι i (Pi.single (a i) 1) (fun k => α k i)) * v a
      map_add' := fun u v => by ext α; simp [mul_add, Finset.sum_add_distrib]
      map_smul' := fun r v => by
        ext α; simp only [Pi.smul_apply, smul_eq_mul, RingHom.id_apply, Finset.mul_sum]
        refine Finset.sum_congr rfl fun a _ => ?_; ring }
  have hΨ_apply : ∀ v α, Ψ v α =
      ∑ a : Fin 4 → Fin 2, (∏ i : Fin 4, ι i (Pi.single (a i) 1) (fun k => α k i)) * v a :=
    fun _ _ => rfl
  have hΨ_single : ∀ (a : Fin 4 → Fin 2) (α : Fin 3 → Fin 4 → Fin 2),
      Ψ (Pi.single a 1) α = ∏ i : Fin 4, ι i (Pi.single (a i) 1) (fun k => α k i) := by
    intro a α
    rw [hΨ_apply, Finset.sum_eq_single a]
    · simp
    · intro d _ hda; simp [Pi.single_eq_of_ne hda]
    · intro h; exact absurd (Finset.mem_univ a) h
  have hΨ_equiv : ∀ (g : ProductSU (fun _ : Fin 4 => 2)) (v : (Fin 4 → Fin 2) → ℂ),
      Ψ (prodRep (fun _ : Fin 4 => stdSU2Rep) g v) = tensorRep (fun _ : Fin 4 => 2) 3 g (Ψ v) := by
    intro g v
    have hι_eq : ∀ (i : Fin 4) (u : Fin 2 → ℂ),
        ι i (stdSU2Rep (g i) u) = singleTensorRep 2 3 (g i) (ι i u) := by
      intro i u; dsimp only [ι]; split_ifs
      · exact iota1_equiv (g i) u
      · exact iota2_equiv (g i) u
    have hv : v = ∑ a : Fin 4 → Fin 2, v a • Pi.single a (1 : ℂ) := by
      ext a; simp [Pi.single_apply]
    rw [hv, map_sum, map_sum, map_sum, map_sum]
    refine Finset.sum_congr rfl fun a _ => ?_
    rw [map_smul, map_smul, map_smul, map_smul]
    congr 1
    ext α
    have hLHS : Ψ (prodRep (fun _ : Fin 4 => stdSU2Rep) g (Pi.single a 1)) α =
        ∏ i : Fin 4, ι i (stdSU2Rep (g i) (Pi.single (a i) 1)) (fun k => α k i) := by
      rw [hΨ_apply]
      have hinner : ∀ b : Fin 4 → Fin 2,
          prodRep (fun _ : Fin 4 => stdSU2Rep) g (Pi.single a 1) b =
            ∏ i : Fin 4, stdSU2Rep (g i) (Pi.single (a i) 1) (b i) := by
        intro b
        rw [prodRep_apply, Finset.sum_eq_single a]
        · simp
        · intro d _ hda; simp [Pi.single_eq_of_ne hda]
        · intro h; exact absurd (Finset.mem_univ a) h
      simp_rw [hinner, ← Finset.prod_mul_distrib]
      rw [← Fintype.prod_sum (fun (i : Fin 4) (x : Fin 2) =>
        ι i (Pi.single x 1) (fun k => α k i) * stdSU2Rep (g i) (Pi.single (a i) 1) x)]
      refine Finset.prod_congr rfl fun i _ => ?_
      have hu : stdSU2Rep (g i) (Pi.single (a i) 1) =
          ∑ x : Fin 2, (stdSU2Rep (g i) (Pi.single (a i) 1) x) • Pi.single x (1 : ℂ) := by
        ext y; simp [Pi.single_apply]
      conv_rhs => rw [hu, map_sum]
      simp [mul_comm]
    have hRHS : tensorRep (fun _ : Fin 4 => 2) 3 g (Ψ (Pi.single a 1)) α =
        ∏ i : Fin 4, singleTensorRep 2 3 (g i) (ι i (Pi.single (a i) 1)) (fun k => α k i) := by
      rw [tensorRep_apply]
      simp_rw [hΨ_single]
      let flip : (Fin 4 → Fin 3 → Fin 2) ≃ (Fin 3 → Fin 4 → Fin 2) := Equiv.piComm _
      rw [← Fintype.sum_equiv flip _ _ (fun _ => rfl)]
      have hswap : ∀ γ : Fin 4 → Fin 3 → Fin 2,
          (∏ k : Fin 3, ∏ i : Fin 4, (g i).1.1 (α k i) (flip γ k i)) *
            (∏ i : Fin 4, ι i (Pi.single (a i) 1) (fun k => flip γ k i)) =
          ∏ i : Fin 4, ((∏ k : Fin 3, (g i).1.1 (α k i) (γ i k)) *
            ι i (Pi.single (a i) 1) (γ i)) := by
        intro γ
        have hfl : ∀ k i, flip γ k i = γ i k := fun _ _ => rfl
        simp_rw [hfl]
        rw [Finset.prod_comm, ← Finset.prod_mul_distrib]
      simp_rw [hswap]
      rw [← Fintype.prod_sum (fun (i : Fin 4) (β : Fin 3 → Fin 2) =>
        (∏ k : Fin 3, (g i).1.1 (α k i) (β k)) * ι i (Pi.single (a i) 1) β)]
      rfl
    rw [hLHS, hRHS]
    refine Finset.prod_congr rfl fun i _ => ?_
    exact congrFun (hι_eq i (Pi.single (a i) 1)) (fun k => α k i)
  let Φ : ((Fin 4 → Fin 2) → ℂ) →ₗ[ℂ] SymPower (fun _ : Fin 4 => 2) 3 :=
    { toFun := fun v =>
        ⟨fun α => ∑ σ : Equiv.Perm (Fin 3), Ψ v (fun k => α (σ k)), fun τ => by
          ext α
          rw [permTensor_apply]
          exact Fintype.sum_equiv (Equiv.mulLeft τ) _ _ fun σ => rfl⟩
      map_add' := fun u v => by
        apply Subtype.ext; ext α; simp [map_add, Finset.sum_add_distrib]
      map_smul' := fun r v => by
        apply Subtype.ext; ext α; simp [map_smul, Finset.mul_sum] }
  ⟨Φ, fun g v => by
    apply Subtype.ext; ext α
    have hcomm : ∀ (T : TensorPower (fun _ : Fin 4 => 2) 3) (σ : Equiv.Perm (Fin 3)),
        tensorRep (fun _ : Fin 4 => 2) 3 g T (fun k => α (σ k)) =
          tensorRep (fun _ : Fin 4 => 2) 3 g (permTensor (fun _ : Fin 4 => 2) 3 σ T) α := by
      intro T σ
      rw [tensorRep_apply, tensorRep_apply]
      refine Fintype.sum_equiv (Equiv.arrowCongr σ (Equiv.refl _)) _ _ fun β => ?_
      have hprod : ∏ k : Fin 3, ∏ i : Fin 4, (g i).1.1 (α (σ k) i) (β k i) =
          ∏ k : Fin 3, ∏ i : Fin 4, (g i).1.1 (α k i) (β (σ⁻¹ k) i) :=
        Fintype.prod_equiv σ _ _ fun k => by simp
      have hβ : permTensor (fun _ : Fin 4 => 2) 3 σ T (fun k => β (σ⁻¹ k)) = T β := by
        rw [permTensor_apply]; congr 1; ext k; simp
      change (∏ k, ∏ i, (g i).1.1 (α (σ k) i) (β k i)) * T β =
        (∏ k, ∏ i, (g i).1.1 (α k i) (β (σ⁻¹ k) i)) *
          permTensor (fun _ : Fin 4 => 2) 3 σ T (fun k => β (σ⁻¹ k))
      rw [hprod, hβ]
    have hLHS : (Φ (prodRep (fun _ : Fin 4 => stdSU2Rep) g v)).1 α =
        ∑ σ : Equiv.Perm (Fin 3), tensorRep (fun _ : Fin 4 => 2) 3 g (Ψ v) (fun k => α (σ k)) := by
      change ∑ σ : Equiv.Perm (Fin 3),
        Ψ (prodRep (fun _ : Fin 4 => stdSU2Rep) g v) (fun k => α (σ k)) = _
      simp_rw [hΨ_equiv g v]
    have hRHS : (symRep (fun _ : Fin 4 => 2) 3 g (Φ v)).1 α =
        ∑ σ : Equiv.Perm (Fin 3),
          tensorRep (fun _ : Fin 4 => 2) 3 g (permTensor (fun _ : Fin 4 => 2) 3 σ (Ψ v)) α := by
      have hsumT : (Φ v).1 = ∑ σ : Equiv.Perm (Fin 3), permTensor (fun _ : Fin 4 => 2) 3 σ (Ψ v) := by
        ext β; simp [Φ, permTensor]
      change tensorRep (fun _ : Fin 4 => 2) 3 g (Φ v).1 α = _
      rw [hsumT, map_sum, Finset.sum_apply]
    rw [hLHS, hRHS]
    refine Finset.sum_congr rfl fun σ _ => hcomm (Ψ v) σ⟩

private lemma symIntertwiner_apply (c : Fin 4 → Fin 2) (v : (Fin 4 → Fin 2) → ℂ)
    (α : Fin 3 → Fin 4 → Fin 2) :
    ((symIntertwiner c).1 v).1 α =
      ∑ σ : Equiv.Perm (Fin 3),
        ∑ a : Fin 4 → Fin 2,
          (∏ i : Fin 4, (if c i = 0 then iota1 else iota2) (Pi.single (a i) 1) (fun k => α (σ k) i)) *
            v a := rfl

/-- Part 1 of `OMA.S_mo_93454.main`: for `S = 4, N = (2,2,2,2), m = 3`, there is an irreducible
representation of `SU(2)⁴` occurring with multiplicity `≥ 2` in `Sym³((ℂ²)⊗⁴)`. -/
private theorem part1_not_mult_free :
    ∃ (d : ℕ) (ρ : ProductSU (fun _ : Fin 4 => 2) →* ((Fin d → ℂ) →ₗ[ℂ] (Fin d → ℂ))),
      IsIrreducibleRep ρ ∧
        2 ≤ Module.finrank ℂ (EquivHom ρ (symRep (fun _ : Fin 4 => 2) 3)) := by
  let e : Fin 16 ≃ (Fin 4 → Fin 2) :=
    (Fintype.equivFinOfCardEq (by decide : Fintype.card (Fin 4 → Fin 2) = 16)).symm
  let eqv : (Fin 16 → ℂ) ≃ₗ[ℂ] ((Fin 4 → Fin 2) → ℂ) := LinearEquiv.funCongrLeft ℂ ℂ e.symm
  let ρ0 := prodRep (fun _ : Fin 4 => stdSU2Rep)
  let ρ : ProductSU (fun _ : Fin 4 => 2) →* ((Fin 16 → ℂ) →ₗ[ℂ] (Fin 16 → ℂ)) :=
    { toFun := fun g => eqv.symm.toLinearMap.comp ((ρ0 g).comp eqv.toLinearMap)
      map_one' := by
        apply LinearMap.ext; intro v; simp [ρ0]
      map_mul' := fun g₁ g₂ => by
        apply LinearMap.ext; intro v; simp [ρ0, Module.End.mul_apply] }
  refine ⟨16, ρ, ?_, ?_⟩
  · obtain ⟨_, hirr⟩ := prodRep_stdSU2_irreducible
    refine ⟨inferInstance, fun W hW => ?_⟩
    have hW' : ∀ g, ∀ u ∈ W.map eqv.toLinearMap, ρ0 g u ∈ W.map eqv.toLinearMap := by
      rintro g _ ⟨v, hv, rfl⟩
      refine ⟨ρ g v, hW g v hv, ?_⟩
      simp [ρ]
    rcases hirr (W.map eqv.toLinearMap) hW' with hbot | htop
    · left
      rw [eq_bot_iff]
      intro v hv
      have h0 : eqv v = 0 := by
        have hm : eqv v ∈ (⊥ : Submodule ℂ _) := hbot ▸ Submodule.mem_map_of_mem hv
        rwa [Submodule.mem_bot] at hm
      rw [Submodule.mem_bot]
      exact eqv.injective (h0.trans (map_zero eqv).symm)
    · right
      rw [eq_top_iff]
      intro v _
      have : eqv v ∈ W.map eqv.toLinearMap := htop ▸ Submodule.mem_top
      obtain ⟨u, hu, huv⟩ := this
      exact eqv.injective huv ▸ hu
  · let homEqv : EquivHom ρ0 (symRep (fun _ : Fin 4 => 2) 3) ≃ₗ[ℂ]
        EquivHom ρ (symRep (fun _ : Fin 4 => 2) 3) :=
      { toFun := fun f => ⟨f.1.comp eqv.toLinearMap, fun g v => by
          have hρ : eqv (ρ g v) = ρ0 g (eqv v) := by simp [ρ]
          rw [LinearMap.comp_apply, LinearMap.comp_apply, LinearEquiv.coe_coe, hρ]
          exact f.2 g (eqv v)⟩
        invFun := fun f => ⟨f.1.comp eqv.symm.toLinearMap, fun g v => by
          have hρ : ρ g (eqv.symm v) = eqv.symm (ρ0 g v) := by simp [ρ]
          rw [LinearMap.comp_apply, LinearMap.comp_apply, LinearEquiv.coe_coe, ← hρ]
          exact f.2 g (eqv.symm v)⟩
        left_inv := fun f => by apply Subtype.ext; apply LinearMap.ext; intro v; simp
        right_inv := fun f => by apply Subtype.ext; apply LinearMap.ext; intro v; simp
        map_add' := fun f₁ f₂ => by apply Subtype.ext; apply LinearMap.ext; intro v; simp
        map_smul' := fun c f => by apply Subtype.ext; apply LinearMap.ext; intro v; simp }
    rw [← homEqv.finrank_eq]
    let f₁ := symIntertwiner ![0, 0, 1, 1]
    let f₂ := symIntertwiner ![0, 1, 0, 1]
    let v₀ : (Fin 4 → Fin 2) → ℂ := Pi.single (fun _ => 0) 1
    let α₁ : Fin 3 → Fin 4 → Fin 2 := ![![0, 0, 0, 0], ![0, 0, 0, 0], ![1, 1, 1, 1]]
    let α₂ : Fin 3 → Fin 4 → Fin 2 := ![![0, 0, 0, 0], ![0, 0, 1, 1], ![1, 1, 0, 0]]
    have heval : ∀ (c : Fin 4 → Fin 2) (α : Fin 3 → Fin 4 → Fin 2),
        ((symIntertwiner c).1 v₀).1 α =
          ∑ σ : Equiv.Perm (Fin 3),
            ∏ i : Fin 4,
              (if c i = 0 then iota1 else iota2) (Pi.single 0 1) (fun k => α (σ k) i) := by
      intro c α
      rw [symIntertwiner_apply]
      refine Finset.sum_congr rfl fun σ _ => ?_
      rw [Finset.sum_eq_single (fun _ => 0)]
      · simp [v₀]
      · intro a _ ha; simp [v₀, Pi.single_eq_of_ne ha]
      · intro h; exact absurd (Finset.mem_univ _) h
    let epsZ : Fin 2 → Fin 2 → ℤ := fun a b =>
      if a = 0 ∧ b = 1 then 1 else if a = 1 ∧ b = 0 then -1 else 0
    let evalZ : (Fin 4 → Fin 2) → (Fin 3 → Fin 4 → Fin 2) → ℤ := fun c α =>
      ∑ σ : Equiv.Perm (Fin 3), ∏ i : Fin 4,
        if c i = 0 then
          (if α (σ 0) i = 0 then 1 else 0) * epsZ (α (σ 1) i) (α (σ 2) i)
        else
          (if α (σ 1) i = 0 then 1 else 0) * epsZ (α (σ 2) i) (α (σ 0) i)
    have hevalZ : ∀ c α, ((symIntertwiner c).1 v₀).1 α = (evalZ c α : ℂ) := by
      intro c α
      rw [heval]
      simp only [evalZ, Int.cast_sum, Int.cast_prod]
      refine Finset.sum_congr rfl fun σ _ => Finset.prod_congr rfl fun i _ => ?_
      have heps : ∀ a b : Fin 2, eps2 a b = (epsZ a b : ℂ) := fun a b => by
        fin_cases a <;> fin_cases b <;> simp [eps2, epsZ]
      by_cases hci : c i = 0
      · simp only [hci, ↓reduceIte, iota1, LinearMap.coe_mk, AddHom.coe_mk, heps, Int.cast_mul]
        congr 1
        by_cases h0 : α (σ 0) i = 0
        · simp [h0]
        · simp [h0]
      · simp only [hci, ↓reduceIte, iota2, LinearMap.coe_mk, AddHom.coe_mk, heps, Int.cast_mul]
        congr 1
        by_cases h1 : α (σ 1) i = 0
        · simp [h1]
        · simp [h1]
    have hf1_a1 : (f₁.1 v₀).1 α₁ = 2 := by
      rw [hevalZ]; exact_mod_cast (by decide : evalZ ![0, 0, 1, 1] α₁ = 2)
    have hf2_a1 : (f₂.1 v₀).1 α₁ = 2 := by
      rw [hevalZ]; exact_mod_cast (by decide : evalZ ![0, 1, 0, 1] α₁ = 2)
    have hf1_a2 : (f₁.1 v₀).1 α₂ = 3 := by
      rw [hevalZ]; exact_mod_cast (by decide : evalZ ![0, 0, 1, 1] α₂ = 3)
    have hf2_a2 : (f₂.1 v₀).1 α₂ = 0 := by
      rw [hevalZ]; exact_mod_cast (by decide : evalZ ![0, 1, 0, 1] α₂ = 0)
    have hlin : ∀ a b : ℂ, a • f₁ + b • f₂ = 0 → a = 0 ∧ b = 0 := by
      intro a b hab
      have hev : ∀ α, a * (f₁.1 v₀).1 α + b * (f₂.1 v₀).1 α = 0 := by
        intro α
        have h0 : ((a • f₁ + b • f₂).1 v₀).1 α = 0 := by rw [hab]; rfl
        simpa using h0
      have h1 := hev α₁
      have h2 := hev α₂
      rw [hf1_a1, hf2_a1] at h1
      rw [hf1_a2, hf2_a2] at h2
      have ha : a = 0 := by linear_combination h2 / 3
      have hb : b = 0 := by linear_combination (h1 - 2 * ha) / 2
      exact ⟨ha, hb⟩
    let L : (Fin 2 → ℂ) →ₗ[ℂ] EquivHom ρ0 (symRep (fun _ : Fin 4 => 2) 3) :=
      { toFun := fun c => c 0 • f₁ + c 1 • f₂
        map_add' := fun c₁ c₂ => by
          simp only [Pi.add_apply, add_smul]
          abel
        map_smul' := fun r c => by
          simp only [Pi.smul_apply, smul_eq_mul, RingHom.id_apply, smul_add, smul_smul] }
    have hL_inj : Function.Injective L := by
      rw [injective_iff_map_eq_zero]
      intro c hc
      have ⟨h0, h1⟩ := hlin (c 0) (c 1) hc
      ext i; fin_cases i
      · exact h0
      · exact h1
    have hle := LinearMap.finrank_le_finrank_of_injective hL_inj
    simpa [Module.finrank_fin_fun] using hle

/-! ## Section 2: Part 2 (`S = 1`, Irreducibility of `Sym^m(ℂ^N)`) -/

/-- Frequency count of each coordinate `r : Fin n` in a tuple `α : Fin m → Fin n`. -/
private def tupleCount {n m : ℕ} (α : Fin m → Fin n) : Fin n → ℕ :=
  fun r => (Finset.univ.filter fun k : Fin m => α k = r).card

private lemma tupleCount_sum {n m : ℕ} (α : Fin m → Fin n) :
    ∑ r : Fin n, tupleCount α r = m := by
  classical
  have hcard := Finset.card_eq_sum_card_fiberwise
    (s := (Finset.univ : Finset (Fin m))) (t := (Finset.univ : Finset (Fin n)))
    (f := α) (fun _ _ => Finset.mem_univ _)
  simpa [tupleCount] using hcard.symm

private lemma tupleCount_comp_perm {n m : ℕ} (α : Fin m → Fin n) (σ : Equiv.Perm (Fin m)) :
    tupleCount (fun k => α (σ k)) = tupleCount α := by
  ext r
  simp only [tupleCount]
  refine Finset.card_bij (fun k _ => σ k) ?_ ?_ ?_
  · intro k hk
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hk ⊢
    exact hk
  · intro k₁ _ k₂ _ h; exact σ.injective h
  · intro k hk
    refine ⟨σ⁻¹ k, ?_, by simp⟩
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hk ⊢
    simpa using hk

/-- Every count vector `μ : Fin n → ℕ` summing to `m` is realized by some tuple `α : Fin m → Fin n`. -/
private lemma exists_tuple_of_count {n m : ℕ} (μ : Fin n → ℕ) (hμ : ∑ r : Fin n, μ r = m) :
    ∃ α : Fin m → Fin n, tupleCount α = μ := by
  induction m generalizing μ with
  | zero =>
    refine ⟨Fin.elim0, ?_⟩
    ext r
    have h0 : μ r = 0 := by
      have hle : μ r ≤ ∑ s : Fin n, μ s := Finset.single_le_sum (fun _ _ => Nat.zero_le _) (Finset.mem_univ r)
      omega
    simp [tupleCount, h0]
  | succ m ih =>
    have hpos : ∃ r₀ : Fin n, 0 < μ r₀ := by
      by_contra h; push Not at h
      have h0 : ∑ r : Fin n, μ r = 0 := Finset.sum_eq_zero fun r _ => Nat.eq_zero_of_le_zero (h r)
      omega
    obtain ⟨r₀, hr₀⟩ := hpos
    let μ' : Fin n → ℕ := Function.update μ r₀ (μ r₀ - 1)
    have hsum' : ∑ r : Fin n, μ' r = m := by
      have h1 := Finset.add_sum_erase Finset.univ μ (Finset.mem_univ r₀)
      have h2 := Finset.add_sum_erase Finset.univ μ' (Finset.mem_univ r₀)
      have hrest : ∑ r ∈ Finset.univ.erase r₀, μ' r = ∑ r ∈ Finset.univ.erase r₀, μ r :=
        Finset.sum_congr rfl fun r hr => Function.update_of_ne (Finset.mem_erase.mp hr).1 _ _
      have hself : μ' r₀ = μ r₀ - 1 := Function.update_self r₀ _ μ
      omega
    obtain ⟨α', hα'⟩ := ih μ' hsum'
    refine ⟨Fin.cons (α := fun _ => Fin n) r₀ α', ?_⟩
    ext r
    have hcard : (Finset.univ.filter fun k : Fin (m + 1) => Fin.cons (α := fun _ => Fin n) r₀ α' k = r).card =
        (if r₀ = r then 1 else 0) + (Finset.univ.filter fun k : Fin m => α' k = r).card := by
      let s := Finset.univ.filter fun k : Fin (m + 1) => Fin.cons (α := fun _ => Fin n) r₀ α' k = r
      let s' := Finset.univ.filter fun k : Fin m => α' k = r
      have hbij : (s.erase 0).card = s'.card := by
        refine Finset.card_bij (fun k hk => k.pred (Finset.mem_erase.mp hk).1) ?_ ?_ ?_
        · intro k hk
          have hk0 := (Finset.mem_erase.mp hk).1
          have hks := (Finset.mem_filter.mp (Finset.mem_erase.mp hk).2).2
          simp only [s', Finset.mem_filter, Finset.mem_univ, true_and]
          have hks' : Fin.cons (α := fun _ => Fin n) r₀ α' (k.pred hk0).succ = r := by
            rwa [Fin.succ_pred]
          rw [Fin.cons_succ] at hks'
          exact hks'
        · intro k₁ hk₁ k₂ hk₂ heq
          have h1 := Fin.succ_pred k₁ (Finset.mem_erase.mp hk₁).1
          have h2 := Fin.succ_pred k₂ (Finset.mem_erase.mp hk₂).1
          rw [← h1, ← h2, heq]
        · intro j hj
          refine ⟨j.succ, ?_, Fin.pred_succ j⟩
          simp only [s, Finset.mem_erase, Finset.mem_filter, Finset.mem_univ, true_and, Fin.cons_succ]
          exact ⟨Fin.succ_ne_zero j, (Finset.mem_filter.mp hj).2⟩
      by_cases h0 : r₀ = r
      · have h0mem : (0 : Fin (m + 1)) ∈ s := by
          simp [s, h0]
        have h1 := Finset.card_erase_add_one h0mem
        rw [hbij] at h1
        rw [if_pos h0]
        change s.card = 1 + s'.card
        omega
      · have h0nmem : (0 : Fin (m + 1)) ∉ s := by
          simp [s, h0]
        rw [Finset.erase_eq_of_notMem h0nmem] at hbij
        simp [s, s', h0, hbij]
    change (Finset.univ.filter fun k : Fin (m + 1) => Fin.cons (α := fun _ => Fin n) r₀ α' k = r).card = μ r
    rw [hcard]
    have hα'r : (Finset.univ.filter fun k : Fin m => α' k = r).card = μ' r := congrFun hα' r
    rw [hα'r]
    by_cases h0 : r₀ = r
    · subst h0; simp [μ']; omega
    · simp [h0, μ', Function.update_of_ne (Ne.symm h0)]

/-- Two tuples `α, β : Fin m → Fin n` with the same frequency counts differ by a permutation of `Fin m`. -/
private lemma exists_perm_of_tupleCount_eq {n m : ℕ} (α β : Fin m → Fin n)
    (h : tupleCount α = tupleCount β) :
    ∃ σ : Equiv.Perm (Fin m), ∀ k, α (σ k) = β k := by
  classical
  have hfib : ∀ r : Fin n,
      Nonempty ({ k : Fin m // α k = r } ≃ { k : Fin m // β k = r }) := by
    intro r
    apply Fintype.card_eq.mp
    have h1 : Fintype.card { k : Fin m // α k = r } = tupleCount α r := by
      simpa [tupleCount] using (Fintype.card_subtype fun k : Fin m => α k = r)
    have h2 : Fintype.card { k : Fin m // β k = r } = tupleCount β r := by
      simpa [tupleCount] using (Fintype.card_subtype fun k : Fin m => β k = r)
    rw [h1, h2, h]
  let e : ∀ r : Fin n, { k : Fin m // α k = r } ≃ { k : Fin m // β k = r } := fun r => (hfib r).some
  -- Glue the fiberwise bijections e_r into a permutation of Fin m
  let f : Fin m → Fin m := fun k => (e (β k)).symm ⟨k, rfl⟩ |>.1
  let g : Fin m → Fin m := fun k => (e (α k)) ⟨k, rfl⟩ |>.1
  have hαf : ∀ k, α (f k) = β k := fun k => ((e (β k)).symm ⟨k, rfl⟩).2
  have hβg : ∀ k, β (g k) = α k := fun k => ((e (α k)) ⟨k, rfl⟩).2
  have hfg : ∀ k, f (g k) = k := by
    intro k
    dsimp only [f]
    have h2 : ∀ (r₁ r₂ : Fin n) (hr : r₁ = r₂) (x : { j : Fin m // β j = r₁ }),
        ((e r₂).symm ⟨x.1, hr ▸ x.2⟩).1 = ((e r₁).symm x).1 := by
      rintro r _ rfl x; rfl
    rw [h2 (α k) (β (g k)) (hβg k).symm ((e (α k)) ⟨k, rfl⟩)]
    simp
  have hgf : ∀ k, g (f k) = k := by
    intro k
    dsimp only [g]
    have h2 : ∀ (r₁ r₂ : Fin n) (hr : r₁ = r₂) (x : { j : Fin m // α j = r₁ }),
        ((e r₂) ⟨x.1, hr ▸ x.2⟩).1 = ((e r₁) x).1 := by
      rintro r _ rfl x; rfl
    rw [h2 (β k) (α (f k)) (hαf k).symm ((e (β k)).symm ⟨k, rfl⟩)]
    simp
  exact ⟨⟨f, g, hgf, hfg⟩, hαf⟩

/-- Basis vectors of `SymPower N m` for `S = 1`, indexed by `μ : { μ : Fin (N 0) → ℕ // ∑ r, μ r = m }`. -/
private def symBasisS1 (N : Fin 1 → ℕ) (m : ℕ)
    (μ : { μ : Fin (N 0) → ℕ // ∑ r : Fin (N 0), μ r = m }) : SymPower N m :=
  ⟨fun α => if tupleCount (fun k => α k 0) = μ.1 then 1 else 0, fun σ => by
    ext α
    rw [permTensor_apply]
    simp only [tupleCount_comp_perm (fun k => α k 0) σ]⟩

private lemma symBasisS1_apply (N : Fin 1 → ℕ) (m : ℕ)
    (μ : { μ : Fin (N 0) → ℕ // ∑ r : Fin (N 0), μ r = m }) (α : Fin m → MultiIdx N) :
    (symBasisS1 N m μ).1 α = if tupleCount (fun k => α k 0) = μ.1 then 1 else 0 := rfl

/-- Part 2 of `OMA.S_mo_93454.main`: for `S = 1`, `Sym^m(ℂ^N)` is irreducible for all `N ≥ 1`, `m ≥ 0`. -/
private theorem part2_sym_S1_irreducible :
    ∀ (N : Fin 1 → ℕ) (_ : 1 ≤ N 0) (m : ℕ), IsIrreducibleRep (symRep N m) := by
  intro N hN m
  let n := N 0
  let Idx := { μ : Fin n → ℕ // ∑ r : Fin n, μ r = m }
  have : Finite Idx := Finite.of_injective
    (fun μ : Idx => fun r : Fin n =>
      (⟨μ.1 r, by
        have hle : μ.1 r ≤ ∑ s : Fin n, μ.1 s :=
          Finset.single_le_sum (fun _ _ => Nat.zero_le _) (Finset.mem_univ r)
        have hsum := μ.2
        omega⟩ : Fin (m + 1)))
    (fun _ _ h => Subtype.ext <| funext fun r => congrArg Fin.val (congrFun h r))
  have : Fintype Idx := Fintype.ofFinite Idx
  have hIdx_ne : Nonempty Idx := by
    let r0 : Fin n := ⟨0, hN⟩
    refine ⟨⟨fun r => if r = r0 then m else 0, by simp⟩⟩
  have hbasis_ne : ∀ μ : Idx, symBasisS1 N m μ ≠ 0 := by
    intro μ h0
    obtain ⟨α₀, hα₀⟩ := exists_tuple_of_count μ.1 μ.2
    let α : Fin m → MultiIdx N := fun k i => (Fin.eq_zero i).symm ▸ α₀ k
    have hcnt : tupleCount (fun k => α k 0) = μ.1 := by
      convert hα₀ using 1
    have h1 : (symBasisS1 N m μ).1 α = 1 := by
      rw [symBasisS1_apply, if_pos hcnt]
    have h2 : (symBasisS1 N m μ).1 α = 0 := by rw [h0]; rfl
    norm_num [h1] at h2
  -- Nontriviality of SymPower N m
  refine ⟨⟨symBasisS1 N m hIdx_ne.some, 0, hbasis_ne hIdx_ne.some⟩, ?_⟩
  intro W hW
  by_cases hbot : W = ⊥
  · exact Or.inl hbot
  · right
    -- Every T ∈ SymPower N m decomposes as a linear combination of symBasisS1 N m μ
    choose repTuple hrepTuple using fun (μ : Idx) => exists_tuple_of_count μ.1 μ.2
    let repα : Idx → (Fin m → MultiIdx N) :=
      fun μ k i => (Fin.eq_zero i).symm ▸ repTuple μ k
    have hrep_cnt : ∀ μ : Idx, tupleCount (fun k => repα μ k 0) = μ.1 := by
      intro μ; convert hrepTuple μ using 1
    have hdecomp : ∀ T : SymPower N m,
        T = ∑ μ : Idx, T.1 (repα μ) • symBasisS1 N m μ := by
      intro T
      apply Subtype.ext; ext α
      let μ₀ : Idx := ⟨tupleCount (fun k => α k 0), tupleCount_sum _⟩
      have hsum : (∑ μ : Idx, T.1 (repα μ) • symBasisS1 N m μ).1 α =
          ∑ μ : Idx, T.1 (repα μ) * (symBasisS1 N m μ).1 α := by
        simp
      rw [hsum, Finset.sum_eq_single μ₀]
      · rw [symBasisS1_apply, if_pos rfl, mul_one]
        have hcnt_eq : tupleCount (fun k => α k 0) = tupleCount (fun k => repα μ₀ k 0) :=
          (hrep_cnt μ₀).symm
        obtain ⟨σ, hσ⟩ := exists_perm_of_tupleCount_eq (fun k => α k 0) (fun k => repα μ₀ k 0) hcnt_eq
        have hαeq : (fun k => α (σ k)) = repα μ₀ := by
          funext k i
          have hi : i = 0 := Fin.eq_zero i
          subst hi; exact hσ k
        have hTσ := congrFun (T.2 σ) α
        rw [permTensor_apply, hαeq] at hTσ
        exact hTσ.symm
      · intro μ _ hμ
        rw [symBasisS1_apply, if_neg (fun h => hμ (Subtype.ext h.symm)), mul_zero]
      · intro h; exact absurd (Finset.mem_univ μ₀) h
    -- Diagonal torus subgroup of SU(n)
    let Tor := { z : Fin n → ℂ // (∀ r, star (z r) * z r = 1) ∧ ∏ r, z r = 1 }
    let : Group Tor :=
      { mul := fun a b => ⟨fun r => a.1 r * b.1 r,
          ⟨fun r => by
            calc star (a.1 r * b.1 r) * (a.1 r * b.1 r)
                = (star (a.1 r) * a.1 r) * (star (b.1 r) * b.1 r) := by rw [star_mul']; ring
              _ = 1 * 1 := by rw [a.2.1 r, b.2.1 r]
              _ = 1 := one_mul 1,
           by rw [Finset.prod_mul_distrib, a.2.2, b.2.2, mul_one]⟩⟩
        one := ⟨fun _ => 1, ⟨fun _ => by simp, by simp⟩⟩
        inv := fun a => ⟨fun r => star (a.1 r),
          ⟨fun r => by rw [star_star, mul_comm]; exact a.2.1 r,
           by
             have hprod : ∏ r, star (a.1 r) = star (∏ r, a.1 r) := by
               simp
             rw [hprod, a.2.2, star_one]⟩⟩
        mul_assoc := fun a b c => by
          apply Subtype.ext; funext r
          change (a.1 r * b.1 r) * c.1 r = a.1 r * (b.1 r * c.1 r); ring
        one_mul := fun a => by
          apply Subtype.ext; funext r; change 1 * a.1 r = a.1 r; exact one_mul _
        mul_one := fun a => by
          apply Subtype.ext; funext r; change a.1 r * 1 = a.1 r; exact mul_one _
        inv_mul_cancel := fun a => by
          apply Subtype.ext; funext r; exact a.2.1 r }
    let toProd : Tor →* ProductSU N :=
      { toFun := fun z i => (Fin.eq_zero i).symm ▸ diagSU z.1 z.2.1 z.2.2
        map_one' := by
          funext i; have hi := Fin.eq_zero i; subst hi
          apply Subtype.ext; apply Subtype.ext; ext a b
          change (Matrix.diagonal (fun _ : Fin n => (1 : ℂ))) a b = (1 : Matrix (Fin n) (Fin n) ℂ) a b
          simp [Matrix.diagonal_apply, Matrix.one_apply]
        map_mul' := fun z₁ z₂ => by
          funext i; have hi := Fin.eq_zero i; subst hi
          apply Subtype.ext; apply Subtype.ext; ext a b
          change (Matrix.diagonal (fun r => z₁.1 r * z₂.1 r)) a b =
            (Matrix.diagonal z₁.1 * Matrix.diagonal z₂.1) a b
          rw [Matrix.diagonal_mul_diagonal] }
    let ρT : Tor →* (SymPower N m →ₗ[ℂ] SymPower N m) := (symRep N m).comp toProd
    let χ : Idx → Tor → ℂ := fun μ z => ∏ r : Fin n, (z.1 r) ^ (μ.1 r)
    have hWT : ∀ z : Tor, ∀ v ∈ W, ρT z v ∈ W := fun z v hv => hW (toProd z) v hv
    have heigT : ∀ (μ : Idx) (z : Tor), ρT z (symBasisS1 N m μ) = χ μ z • symBasisS1 N m μ := by
      intro μ z
      apply Subtype.ext; ext α
      change tensorRep N m (toProd z) (symBasisS1 N m μ).1 α =
        (∏ r : Fin n, (z.1 r) ^ (μ.1 r)) * (symBasisS1 N m μ).1 α
      rw [tensorRep_apply, Finset.sum_eq_single α]
      · rw [symBasisS1_apply]
        by_cases hcnt : tupleCount (fun k => α k 0) = μ.1
        · rw [if_pos hcnt, mul_one, mul_one]
          have hfac : ∀ k : Fin m, ∏ i : Fin 1, (toProd z i).1.1 (α k i) (α k i) = z.1 (α k 0) := by
            intro k
            rw [Fin.prod_univ_one]
            simp [toProd, diagSU, mkSU]
          simp_rw [hfac]
          rw [← hcnt]
          have hfib := Finset.prod_fiberwise_of_maps_to
            (s := (Finset.univ : Finset (Fin m))) (t := (Finset.univ : Finset (Fin n)))
            (g := fun k => α k 0) (f := fun k => z.1 (α k 0)) (fun _ _ => Finset.mem_univ _)
          rw [← hfib]
          refine Finset.prod_congr rfl fun r _ => ?_
          have hconst : ∀ k ∈ Finset.univ.filter (fun k : Fin m => α k 0 = r),
              z.1 (α k 0) = z.1 r := fun k hk => by rw [(Finset.mem_filter.mp hk).2]
          rw [Finset.prod_congr rfl hconst, Finset.prod_const]
          rfl
        · rw [if_neg hcnt, mul_zero, mul_zero]
      · intro β _ hβα
        have ⟨k, hk⟩ : ∃ k : Fin m, α k 0 ≠ β k 0 := by
          by_contra h; push Not at h
          apply hβα; funext k i; have hi := Fin.eq_zero i; subst hi; exact (h k).symm
        have h0 : ∏ j : Fin m, ∏ i : Fin 1, (toProd z i).1.1 (α j i) (β j i) = 0 := by
          refine Finset.prod_eq_zero (Finset.mem_univ k) ?_
          rw [Fin.prod_univ_one]
          simp [toProd, diagSU, mkSU, hk]
        rw [h0, zero_mul]
      · intro h; exact absurd (Finset.mem_univ α) h
    have hdistT : ∀ μ ν : Idx, μ ≠ ν → ∃ z : Tor, χ μ z ≠ χ ν z := by
      intro μ ν hμν
      have hne : μ.1 ≠ ν.1 := fun h => hμν (Subtype.ext h)
      have hgt : ∃ r₁ : Fin n, ν.1 r₁ < μ.1 r₁ := by
        by_contra h; push Not at h
        have heq : ∀ r ∈ Finset.univ, μ.1 r = ν.1 r := by
          have hsum_eq : ∑ r : Fin n, μ.1 r = ∑ r : Fin n, ν.1 r := μ.2.trans ν.2.symm
          exact (Finset.sum_eq_sum_iff_of_le (fun r _ => h r)).mp hsum_eq
        exact hne (funext fun r => heq r (Finset.mem_univ r))
      have hlt : ∃ r₂ : Fin n, μ.1 r₂ < ν.1 r₂ := by
        by_contra h; push Not at h
        have heq : ∀ r ∈ Finset.univ, ν.1 r = μ.1 r := by
          have hsum_eq : ∑ r : Fin n, ν.1 r = ∑ r : Fin n, μ.1 r := ν.2.trans μ.2.symm
          exact (Finset.sum_eq_sum_iff_of_le (fun r _ => h r)).mp hsum_eq
        exact hne (funext fun r => (heq r (Finset.mem_univ r)).symm)
      obtain ⟨r₁, hr₁⟩ := hgt
      obtain ⟨r₂, hr₂⟩ := hlt
      have hr12 : r₁ ≠ r₂ := fun h => by subst h; omega
      let θ : ℝ := Real.pi / (2 * (m : ℝ) + 1)
      let w : ℂ := Complex.exp ((θ : ℂ) * Complex.I)
      have hw_unit : star w * w = 1 := by
        have hconj : star w = Complex.exp (-((θ : ℂ) * Complex.I)) := by
          rw [Complex.star_def, ← Complex.exp_conj]
          simp [Complex.conj_ofReal]
        rw [hconj, ← Complex.exp_add, neg_add_cancel, Complex.exp_zero]
      let zfun : Fin n → ℂ := fun r => if r = r₁ then w else if r = r₂ then star w else 1
      have hz_unit : ∀ r, star (zfun r) * zfun r = 1 := by
        intro r; dsimp only [zfun]
        split_ifs
        · exact hw_unit
        · rw [star_star, mul_comm]; exact hw_unit
        · simp
      have hz_prod : ∏ r : Fin n, zfun r = 1 := by
        rw [prod_split_two r₁ r₂ hr12]
        have hrest : ∏ r ∈ (Finset.univ.erase r₁).erase r₂, zfun r = 1 :=
          Finset.prod_eq_one fun r hr => by
            have h2 := (Finset.mem_erase.mp hr).1
            have h1 := (Finset.mem_erase.mp (Finset.mem_erase.mp hr).2).1
            simp [zfun, h1, h2]
        rw [hrest, mul_one]
        have h12 : zfun r₁ = w := by simp [zfun]
        have h22 : zfun r₂ = star w := by simp [zfun, hr12.symm]
        rw [h12, h22, mul_comm]; exact hw_unit
      let z : Tor := ⟨zfun, hz_unit, hz_prod⟩
      refine ⟨z, ?_⟩
      have hχ : ∀ ξ : Idx, χ ξ z = w ^ (ξ.1 r₁) * (star w) ^ (ξ.1 r₂) := by
        intro ξ
        dsimp only [χ]
        rw [prod_split_two r₁ r₂ hr12]
        have hrest : ∏ r ∈ (Finset.univ.erase r₁).erase r₂, (z.1 r) ^ (ξ.1 r) = 1 :=
          Finset.prod_eq_one fun r hr => by
            have h2 := (Finset.mem_erase.mp hr).1
            have h1 := (Finset.mem_erase.mp (Finset.mem_erase.mp hr).2).1
            simp [z, zfun, h1, h2]
        rw [hrest, mul_one]
        simp [z, zfun, hr12.symm]
      rw [hχ μ, hχ ν]
      intro heq
      -- Multiply both sides by (star w)^(ν r₁) * w^(ν r₂)
      have hmul := congrArg (fun x => x * ((star w) ^ (ν.1 r₁) * w ^ (ν.1 r₂))) heq
      have hcancel : ∀ k : ℕ, w ^ k * (star w) ^ k = 1 := fun k => by
        rw [← mul_pow, mul_comm, hw_unit, one_pow]
      have hRHS : w ^ ν.1 r₁ * star w ^ ν.1 r₂ * (star w ^ ν.1 r₁ * w ^ ν.1 r₂) = 1 := by
        calc w ^ ν.1 r₁ * star w ^ ν.1 r₂ * (star w ^ ν.1 r₁ * w ^ ν.1 r₂)
            = (w ^ ν.1 r₁ * star w ^ ν.1 r₁) * (w ^ ν.1 r₂ * star w ^ ν.1 r₂) := by ring
          _ = 1 * 1 := by rw [hcancel, hcancel]
          _ = 1 := one_mul 1
      have h1 : μ.1 r₁ = (μ.1 r₁ - ν.1 r₁) + ν.1 r₁ := by omega
      have h2 : ν.1 r₂ = (ν.1 r₂ - μ.1 r₂) + μ.1 r₂ := by omega
      have hLHS : w ^ μ.1 r₁ * star w ^ μ.1 r₂ * (star w ^ ν.1 r₁ * w ^ ν.1 r₂) =
          w ^ ((μ.1 r₁ - ν.1 r₁) + (ν.1 r₂ - μ.1 r₂)) := by
        conv_lhs => rw [h1, h2, pow_add, pow_add]
        calc w ^ (μ.1 r₁ - ν.1 r₁) * w ^ ν.1 r₁ * star w ^ μ.1 r₂ *
              (star w ^ ν.1 r₁ * (w ^ (ν.1 r₂ - μ.1 r₂) * w ^ μ.1 r₂))
            = w ^ (μ.1 r₁ - ν.1 r₁) * w ^ (ν.1 r₂ - μ.1 r₂) *
              (w ^ ν.1 r₁ * star w ^ ν.1 r₁) * (w ^ μ.1 r₂ * star w ^ μ.1 r₂) := by ring
          _ = w ^ (μ.1 r₁ - ν.1 r₁) * w ^ (ν.1 r₂ - μ.1 r₂) * 1 * 1 := by rw [hcancel, hcancel]
          _ = w ^ ((μ.1 r₁ - ν.1 r₁) + (ν.1 r₂ - μ.1 r₂)) := by rw [mul_one, mul_one, pow_add]
      rw [hLHS, hRHS] at hmul
      let d := (μ.1 r₁ - ν.1 r₁) + (ν.1 r₂ - μ.1 r₂)
      have hd_pos : 1 ≤ d := by omega
      have hμ_le : μ.1 r₁ ≤ m := by
        have := Finset.single_le_sum (fun _ _ => Nat.zero_le _) (Finset.mem_univ r₁) (f := μ.1)
        omega
      have hν_le : ν.1 r₂ ≤ m := by
        have := Finset.single_le_sum (fun _ _ => Nat.zero_le _) (Finset.mem_univ r₂) (f := ν.1)
        omega
      have hd_le : d ≤ 2 * m := by omega
      have hexp : Complex.exp (((d : ℝ) * θ : ℂ) * Complex.I) = 1 := by
        have : w ^ d = Complex.exp ((d : ℂ) * ((θ : ℂ) * Complex.I)) := (Complex.exp_nat_mul _ d).symm
        rw [← hmul, this]; congr 1; push_cast; ring
      obtain ⟨k, hk⟩ := Complex.exp_eq_one_iff.mp hexp
      have hreal : (d : ℝ) * θ = (k : ℝ) * (2 * Real.pi) := by
        have him := congrArg Complex.im hk
        simp only [Complex.mul_im, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im,
          Complex.I_re, Complex.I_im,
          mul_one, mul_zero, zero_mul, add_zero, sub_zero, Complex.intCast_re, Complex.intCast_im,
          Complex.re_ofNat, Complex.im_ofNat] at him
        linarith
      have hpi : 0 < Real.pi := Real.pi_pos
      have hden : (0 : ℝ) < 2 * (m : ℝ) + 1 := by positivity
      have hk_eq : (2 : ℝ) * (k : ℝ) = (d : ℝ) / (2 * (m : ℝ) + 1) := by
        have h1' : (d : ℝ) * (Real.pi / (2 * (m : ℝ) + 1)) = (k : ℝ) * (2 * Real.pi) := hreal
        have h2' : ((d : ℝ) / (2 * (m : ℝ) + 1) - 2 * (k : ℝ)) * Real.pi = 0 := by
          have : (d : ℝ) * (Real.pi / (2 * (m : ℝ) + 1)) = ((d : ℝ) / (2 * (m : ℝ) + 1)) * Real.pi := by ring
          linarith
        rcases mul_eq_zero.mp h2' with h3 | h3
        · linarith
        · exact absurd h3 (ne_of_gt hpi)
      have hpos_val : (0 : ℝ) < (d : ℝ) / (2 * (m : ℝ) + 1) := by
        apply div_pos _ hden; exact_mod_cast (Nat.lt_of_lt_of_le Nat.zero_lt_one hd_pos)
      have hlt_val : (d : ℝ) / (2 * (m : ℝ) + 1) < 1 := by
        rw [div_lt_one hden]
        have : (d : ℝ) ≤ 2 * (m : ℝ) := by exact_mod_cast hd_le
        linarith
      have hk_gt : (0 : ℝ) < (k : ℝ) := by linarith
      have hk_lt : (k : ℝ) < 1 := by linarith
      have hk_int1 : (0 : ℤ) < k := by exact_mod_cast hk_gt
      have hk_int2 : k < (1 : ℤ) := by exact_mod_cast hk_lt
      omega
    -- Since W ≠ ⊥, pick nonzero w ∈ W, hence some symBasisS1 N m μ₀ ∈ W
    have ⟨w, hwW, hw0⟩ : ∃ w ∈ W, w ≠ 0 := by
      by_contra h; push Not at h
      exact hbot (eq_bot_iff.mpr fun v hv => by rw [Submodule.mem_bot]; exact h v hv)
    have ⟨μ₀, hμ₀_ne⟩ : ∃ μ₀ : Idx, w.1 (repα μ₀) ≠ 0 := by
      by_contra h; push Not at h
      apply hw0
      rw [hdecomp w]
      exact Finset.sum_eq_zero fun μ _ => by rw [h μ, zero_smul]
    have hmem_μ₀ : symBasisS1 N m μ₀ ∈ W := by
      have h1 := weight_mem_of_distinct_chars ρT W hWT (symBasisS1 N m) χ heigT hdistT
        Finset.univ (fun μ => w.1 (repα μ)) (hdecomp w ▸ hwW) μ₀ (Finset.mem_univ μ₀)
      have h2 := W.smul_mem (w.1 (repα μ₀))⁻¹ h1
      rwa [smul_smul, inv_mul_cancel₀ hμ₀_ne, one_smul] at h2
    -- Raising/lowering step: if symBasisS1 N m μ ∈ W and r ≠ s with μ r ≥ 1, then μ - e_r + e_s ∈ W
    have hstep : ∀ (μ : Idx) (r s : Fin n) (hrs : r ≠ s) (hr : 1 ≤ μ.1 r),
        symBasisS1 N m μ ∈ W →
        ∀ (μ' : Idx),
          μ'.1 = Function.update (Function.update μ.1 r (μ.1 r - 1)) s (μ.1 s + 1) →
          symBasisS1 N m μ' ∈ W := by
      intro μ r s hrs hr hμW μ' hμ'
      -- Define univariate polynomial P(X) ∈ ℝ[X] for the unnormalized rotation coefficient at repα μ'
      let α' := repα μ'
      let fac : (Fin m → MultiIdx N) → Fin m → Polynomial ℝ := fun β k =>
        if α' k 0 = r ∧ β k 0 = s then Polynomial.X
        else if α' k 0 = s ∧ β k 0 = r then -Polynomial.X
        else if α' k 0 = β k 0 then 1
        else 0
      let Sμ : Finset (Fin m → MultiIdx N) :=
        Finset.univ.filter fun β => tupleCount (fun k => β k 0) = μ.1
      let P : Polynomial ℝ := ∑ β ∈ Sμ, ∏ k : Fin m, fac β k
      -- Evaluate P.coeff 1 = - (μ.1 s + 1) ≠ 0
      have hP_ne : P ≠ 0 := by
        intro hP0
        have hcoeff : P.coeff 1 = -((μ'.1 s : ℕ) : ℝ) := by
          rw [Polynomial.finsetSum_coeff]
          -- Each β ∈ Sμ with nonzero X^1 coefficient must agree with α' everywhere except at one k₀ where α' k₀ 0 = s, β k₀ 0 = r
          have hterm : ∀ β ∈ Sμ, (∏ k : Fin m, fac β k).coeff 1 =
              if ∃ k₀ : Fin m, α' k₀ 0 = s ∧ β k₀ 0 = r ∧ ∀ k ≠ k₀, β k 0 = α' k 0 then -1 else 0 := by
            intro β hβ
            have hβμ : tupleCount (fun k => β k 0) = μ.1 := (Finset.mem_filter.mp hβ).2
            let D := Finset.univ.filter fun k : Fin m => α' k 0 ≠ β k 0
            by_cases hD0 : D.card = 0
            · have heqβ : (fun k => β k 0) = (fun k => α' k 0) := by
                funext k
                by_contra hne
                have : k ∈ D := Finset.mem_filter.mpr ⟨Finset.mem_univ k, Ne.symm hne⟩
                exact absurd (Finset.card_pos.mpr ⟨k, this⟩) (by omega)
              have hcnt_eq : μ.1 = μ'.1 := by
                rw [← hβμ, heqβ, hrep_cnt μ']
              have hbad : μ.1 r = μ.1 r - 1 := by
                have := congrFun hcnt_eq r
                rw [hμ', Function.update_of_ne hrs, Function.update_self] at this
                exact this
              omega
            · by_cases hD1 : D.card = 1
              · obtain ⟨k₀, hk₀⟩ := Finset.card_eq_one.mp hD1
                have hk₀_mem : k₀ ∈ D := hk₀ ▸ Finset.mem_singleton_self k₀
                have hk₀_ne : α' k₀ 0 ≠ β k₀ 0 := (Finset.mem_filter.mp hk₀_mem).2
                have hother : ∀ k ≠ k₀, β k 0 = α' k 0 := by
                  intro k hk
                  by_contra hne
                  have : k ∈ D := Finset.mem_filter.mpr ⟨Finset.mem_univ k, Ne.symm hne⟩
                  rw [hk₀, Finset.mem_singleton] at this
                  exact hk this
                -- Comparing counts at s and r forces α' k₀ 0 = s and β k₀ 0 = r
                have hcnt_diff : ∀ x : Fin n,
                    μ.1 x + (if α' k₀ 0 = x then 1 else 0) =
                      μ'.1 x + (if β k₀ 0 = x then 1 else 0) := by
                  intro x
                  have h1 : μ.1 x = (Finset.univ.filter fun k => β k 0 = x).card := (congrFun hβμ x).symm
                  have h2 : μ'.1 x = (Finset.univ.filter fun k => α' k 0 = x).card := (congrFun (hrep_cnt μ') x).symm
                  rw [h1, h2]
                  have heq_er : (Finset.univ.filter fun k => β k 0 = x).erase k₀ =
                      (Finset.univ.filter fun k => α' k 0 = x).erase k₀ := by
                    ext k
                    simp only [Finset.mem_erase, Finset.mem_filter, Finset.mem_univ, true_and]
                    constructor <;> rintro ⟨hk, hx⟩ <;> exact ⟨hk, by rw [hother k hk] at *; exact hx⟩
                  by_cases hbx : β k₀ 0 = x <;> by_cases hax : α' k₀ 0 = x
                  · exact absurd (hax.trans hbx.symm) hk₀_ne
                  · have hm1 : k₀ ∈ Finset.univ.filter fun k => β k 0 = x := by simp [hbx]
                    have hm2 : k₀ ∉ Finset.univ.filter fun k => α' k 0 = x := by simp [hax]
                    have c1 := Finset.card_erase_add_one hm1
                    have c2 := Finset.erase_eq_of_notMem hm2
                    rw [heq_er, c2] at c1
                    simp [hbx, hax]; omega
                  · have hm1 : k₀ ∉ Finset.univ.filter fun k => β k 0 = x := by simp [hbx]
                    have hm2 : k₀ ∈ Finset.univ.filter fun k => α' k 0 = x := by simp [hax]
                    have c1 := Finset.erase_eq_of_notMem hm1
                    have c2 := Finset.card_erase_add_one hm2
                    rw [← heq_er, c1] at c2
                    simp [hbx, hax]; omega
                  · have hm1 : k₀ ∉ Finset.univ.filter fun k => β k 0 = x := by simp [hbx]
                    have hm2 : k₀ ∉ Finset.univ.filter fun k => α' k 0 = x := by simp [hax]
                    have := congrArg Finset.card heq_er
                    rw [Finset.erase_eq_of_notMem hm1, Finset.erase_eq_of_notMem hm2] at this
                    simp [hbx, hax, this]
                have hαs : α' k₀ 0 = s := by
                  have hs := hcnt_diff s
                  rw [hμ', Function.update_self] at hs
                  by_contra hne
                  simp only [hne, ↓reduceIte, add_zero] at hs
                  split_ifs at hs <;> omega
                have hβr : β k₀ 0 = r := by
                  have hr' := hcnt_diff r
                  rw [hμ', Function.update_of_ne hrs, Function.update_self] at hr'
                  by_contra hne
                  simp only [hne, ↓reduceIte, add_zero] at hr'
                  split_ifs at hr' <;> omega
                have hprod_eq : ∏ k : Fin m, fac β k = -Polynomial.X := by
                  rw [Finset.prod_eq_single k₀]
                  · simp [fac, hαs, hβr, hrs.symm]
                  · intro k _ hk
                    have heq := hother k hk
                    dsimp only [fac]; rw [heq]
                    by_cases h1 : α' k 0 = r
                    · simp [h1, hrs]
                    · simp [h1]
                  · intro h; exact absurd (Finset.mem_univ k₀) h
                rw [hprod_eq, if_pos ⟨k₀, hαs, hβr, hother⟩]
                simp
              · have hD2 : 2 ≤ D.card := by omega
                have hnot : ¬∃ k₀ : Fin m, α' k₀ 0 = s ∧ β k₀ 0 = r ∧ ∀ k ≠ k₀, β k 0 = α' k 0 := by
                  rintro ⟨k₀, _, _, hoth⟩
                  have hsub : D ⊆ {k₀} := fun k hk => by
                    rw [Finset.mem_singleton]
                    by_contra hne
                    exact (Finset.mem_filter.mp hk).2 (hoth k hne).symm
                  have := Finset.card_le_card hsub
                  simp at this; omega
                rw [if_neg hnot]
                -- Product has at least 2 factors divisible by X, hence divisible by X^2, so coeff 1 = 0
                obtain ⟨k₁, hk₁, k₂, hk₂, hk12⟩ := Finset.one_lt_card.mp (by omega : 1 < D.card)
                have hdvd : ∀ k ∈ D, Polynomial.X ∣ fac β k := by
                  intro k hk
                  have hne := (Finset.mem_filter.mp hk).2
                  dsimp only [fac]
                  rw [if_neg hne]
                  split_ifs
                  · exact dvd_refl _
                  · exact dvd_neg.mpr (dvd_refl _)
                  · exact dvd_zero _
                have hprod_dvd : Polynomial.X ^ 2 ∣ ∏ k : Fin m, fac β k := by
                  rw [prod_split_two k₁ k₂ hk12]
                  rw [sq]
                  exact dvd_mul_of_dvd_left (mul_dvd_mul (hdvd k₁ hk₁) (hdvd k₂ hk₂)) _
                obtain ⟨q, hq⟩ := hprod_dvd
                rw [hq, sq, mul_assoc, Polynomial.coeff_X_mul, Polynomial.coeff_X_mul_zero]
          rw [Finset.sum_congr rfl hterm]
          -- Count how many β ∈ Sμ satisfy the condition: bijects with {k₀ | α' k₀ 0 = s}
          let T := Finset.univ.filter fun k₀ : Fin m => α' k₀ 0 = s
          let flipβ : Fin m → (Fin m → MultiIdx N) := fun k₀ k i =>
            if k = k₀ then (Fin.eq_zero i).symm ▸ r else α' k i
          have hcard_eq : (Sμ.filter fun β =>
              ∃ k₀ : Fin m, α' k₀ 0 = s ∧ β k₀ 0 = r ∧ ∀ k ≠ k₀, β k 0 = α' k 0).card = T.card := by
            refine Finset.card_bij (fun β hβ => (Finset.mem_filter.mp hβ).2.choose) ?_ ?_ ?_
            · intro β hβ
              have hc := (Finset.mem_filter.mp hβ).2.choose_spec
              exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, hc.1⟩
            · intro β₁ hβ₁ β₂ hβ₂ heq
              have hc₁ := (Finset.mem_filter.mp hβ₁).2.choose_spec
              have hc₂ := (Finset.mem_filter.mp hβ₂).2.choose_spec
              ext k i
              have hi := Fin.eq_zero i; subst hi
              by_cases hk : k = (Finset.mem_filter.mp hβ₁).2.choose
              · rw [hk, hc₁.2.1, heq, hc₂.2.1]
              · have hk2 : k ≠ (Finset.mem_filter.mp hβ₂).2.choose := heq ▸ hk
                rw [hc₁.2.2 k hk, hc₂.2.2 k hk2]
            · intro k₀ hk₀
              have hαs : α' k₀ 0 = s := (Finset.mem_filter.mp hk₀).2
              have hmem_flip : flipβ k₀ ∈ Sμ.filter (fun β =>
                  ∃ k₁ : Fin m, α' k₁ 0 = s ∧ β k₁ 0 = r ∧ ∀ k ≠ k₁, β k 0 = α' k 0) := by
                rw [Finset.mem_filter]
                refine ⟨?_, ⟨k₀, hαs, by simp [flipβ], fun k hk => by simp [flipβ, hk]⟩⟩
                rw [Finset.mem_filter]
                refine ⟨Finset.mem_univ _, ?_⟩
                ext x
                have h1 : tupleCount (fun k => flipβ k₀ k 0) x + (if α' k₀ 0 = x then 1 else 0) =
                    μ'.1 x + (if r = x then 1 else 0) := by
                  have h2 : μ'.1 x = (Finset.univ.filter fun k => α' k 0 = x).card := (congrFun (hrep_cnt μ') x).symm
                  rw [h2]
                  simp only [tupleCount]
                  have heq_er : (Finset.univ.filter fun k => flipβ k₀ k 0 = x).erase k₀ =
                      (Finset.univ.filter fun k => α' k 0 = x).erase k₀ := by
                    ext k
                    simp only [Finset.mem_erase, Finset.mem_filter, Finset.mem_univ, true_and]
                    constructor <;> rintro ⟨hk, hx⟩ <;> exact ⟨hk, by simpa [flipβ, hk] using hx⟩
                  by_cases hrx : r = x <;> by_cases hax : α' k₀ 0 = x
                  · exact absurd (hrx.trans (hax.symm.trans hαs)) hrs
                  · have hm1 : k₀ ∈ Finset.univ.filter fun k => flipβ k₀ k 0 = x := by simp [flipβ, hrx]
                    have hm2 : k₀ ∉ Finset.univ.filter fun k => α' k 0 = x := by simp [hax]
                    have c1 := Finset.card_erase_add_one hm1
                    have c2 := Finset.erase_eq_of_notMem hm2
                    rw [heq_er, c2] at c1
                    simp [hrx, hax]; omega
                  · have hm1 : k₀ ∉ Finset.univ.filter fun k => flipβ k₀ k 0 = x := by simp [flipβ, hrx]
                    have hm2 : k₀ ∈ Finset.univ.filter fun k => α' k 0 = x := by simp [hax]
                    have c1 := Finset.erase_eq_of_notMem hm1
                    have c2 := Finset.card_erase_add_one hm2
                    rw [← heq_er, c1] at c2
                    simp [hrx, hax]; omega
                  · have hm1 : k₀ ∉ Finset.univ.filter fun k => flipβ k₀ k 0 = x := by simp [flipβ, hrx]
                    have hm2 : k₀ ∉ Finset.univ.filter fun k => α' k 0 = x := by simp [hax]
                    have := congrArg Finset.card heq_er
                    rw [Finset.erase_eq_of_notMem hm1, Finset.erase_eq_of_notMem hm2] at this
                    simp [hrx, hax, this]
                rw [hαs, hμ'] at h1
                by_cases hxs : x = s
                · subst hxs; simp [hrs] at h1; omega
                · by_cases hxr : x = r
                  · subst hxr; simp [hrs, hrs.symm] at h1; omega
                  · simp [Ne.symm hxs, Ne.symm hxr, Function.update_of_ne hxs, Function.update_of_ne hxr] at h1
                    omega
              refine ⟨flipβ k₀, hmem_flip, ?_⟩
              have hc := (Finset.mem_filter.mp hmem_flip).2.choose_spec
              by_contra hne
              have := hc.2.2 k₀ (Ne.symm hne)
              simp [flipβ, hαs, hrs] at this
          rw [Finset.sum_ite, Finset.sum_const_zero, add_zero, Finset.sum_const, nsmul_eq_mul,
            mul_neg_one, hcard_eq]
          have hT : T.card = μ'.1 s := congrFun (hrep_cnt μ') s
          rw [hT]
        rw [hP0, Polynomial.coeff_zero] at hcoeff
        have hpos : (0 : ℝ) < (μ'.1 s : ℝ) := by
          rw [hμ', Function.update_self]; positivity
        linarith
      -- Since P ≠ 0, choose real t with P.eval t ≠ 0
      obtain ⟨t, ht⟩ : ∃ t : ℝ, P.eval t ≠ 0 := by
        by_contra h; push Not at h
        have hinf : Set.Infinite (Set.univ : Set ℝ) := Set.infinite_univ
        have hsub : (Set.univ : Set ℝ) ⊆ (P.roots.toFinset : Set ℝ) := fun x _ => by
          rw [Finset.mem_coe, Multiset.mem_toFinset, Polynomial.mem_roots hP_ne]
          exact h x
        exact hinf (P.roots.toFinset.finite_toSet.subset hsub)
      -- Construct g_t = rotSU n r s hrs c_t s_t
      let denom : ℝ := Real.sqrt (1 + t ^ 2)
      have hpos_d : 0 < 1 + t ^ 2 := by positivity
      have hdenom_pos : 0 < denom := Real.sqrt_pos.mpr hpos_d
      let ct : ℝ := 1 / denom
      let st : ℝ := t / denom
      have hcs : ct ^ 2 + st ^ 2 = 1 := by
        have hsq : denom ^ 2 = 1 + t ^ 2 := Real.sq_sqrt (le_of_lt hpos_d)
        have hd0 : denom ≠ 0 := ne_of_gt hdenom_pos
        dsimp only [ct, st]
        field_simp [hd0]
        linarith
      let gt : ProductSU N := fun i => (Fin.eq_zero i).symm ▸ rotSU n r s hrs ct st hcs
      have hmem_gt : symRep N m gt (symBasisS1 N m μ) ∈ W := hW gt _ hμW
      -- Compute the α'-coordinate of symRep N m gt (symBasisS1 N m μ)
      have hval_ne : (symRep N m gt (symBasisS1 N m μ)).1 α' ≠ 0 := by
        have hval : (symRep N m gt (symBasisS1 N m μ)).1 α' =
            (ct : ℂ) ^ (μ'.1 r + μ'.1 s) * ((P.eval t : ℝ) : ℂ) := by
          change tensorRep N m gt (symBasisS1 N m μ).1 α' = _
          rw [tensorRep_apply]
          have hsum_Sμ : ∑ β : Fin m → MultiIdx N,
              (∏ k : Fin m, ∏ i : Fin 1, (gt i).1.1 (α' k i) (β k i)) * (symBasisS1 N m μ).1 β =
              ∑ β ∈ Sμ, ∏ k : Fin m, (rotSU n r s hrs ct st hcs).1.1 (α' k 0) (β k 0) := by
            rw [← Finset.sum_filter_add_sum_filter_not Finset.univ (fun β => tupleCount (fun k => β k 0) = μ.1)]
            have hzero : ∑ β ∈ Finset.univ.filter (fun β => ¬tupleCount (fun k => β k 0) = μ.1),
                (∏ k : Fin m, ∏ i : Fin 1, (gt i).1.1 (α' k i) (β k i)) * (symBasisS1 N m μ).1 β = 0 :=
              Finset.sum_eq_zero fun β hβ => by
                rw [symBasisS1_apply, if_neg (Finset.mem_filter.mp hβ).2, mul_zero]
            rw [hzero, add_zero]
            refine Finset.sum_congr rfl fun β hβ => ?_
            rw [symBasisS1_apply, if_pos (Finset.mem_filter.mp hβ).2, mul_one]
            refine Finset.prod_congr rfl fun k _ => ?_
            rw [Fin.prod_univ_one]
          rw [hsum_Sμ]
          rw [Polynomial.eval_finsetSum]
          simp only [Complex.ofReal_sum, Finset.mul_sum]
          refine Finset.sum_congr rfl fun β _ => ?_
          rw [Polynomial.eval_prod, Complex.ofReal_prod]
          -- Factor out ct on each k with α' k 0 ∈ {r, s}
          have hcard_rs : (Finset.univ.filter fun k : Fin m => α' k 0 = r ∨ α' k 0 = s).card =
              μ'.1 r + μ'.1 s := by
            have hdisj : Disjoint (Finset.univ.filter fun k : Fin m => α' k 0 = r)
                (Finset.univ.filter fun k : Fin m => α' k 0 = s) :=
              Finset.disjoint_filter.mpr fun k _ h1 h2 => hrs (h1.symm.trans h2)
            have hunion : (Finset.univ.filter fun k : Fin m => α' k 0 = r ∨ α' k 0 = s) =
                (Finset.univ.filter fun k : Fin m => α' k 0 = r) ∪
                  (Finset.univ.filter fun k : Fin m => α' k 0 = s) := by
              ext k; simp
            rw [hunion, Finset.card_union_of_disjoint hdisj]
            have hr1 : (Finset.univ.filter fun k : Fin m => α' k 0 = r).card = μ'.1 r :=
              congrFun (hrep_cnt μ') r
            have hs1 : (Finset.univ.filter fun k : Fin m => α' k 0 = s).card = μ'.1 s :=
              congrFun (hrep_cnt μ') s
            rw [hr1, hs1]
          have hpow : (ct : ℂ) ^ (μ'.1 r + μ'.1 s) =
              ∏ k : Fin m, if α' k 0 = r ∨ α' k 0 = s then (ct : ℂ) else 1 := by
            rw [Finset.prod_ite, Finset.prod_const_one, mul_one, Finset.prod_const, hcard_rs]
          rw [hpow, ← Finset.prod_mul_distrib]
          refine Finset.prod_congr rfl fun k _ => ?_
          have hst : (st : ℂ) = (ct : ℂ) * (t : ℂ) := by
            have : st = ct * t := by dsimp only [ct, st]; ring
            exact_mod_cast this
          by_cases har : α' k 0 = r
          · by_cases hbr : β k 0 = r
            · simp [rotSU, mkSU, fac, har, hbr, hrs]
            · by_cases hbs : β k 0 = s
              · simp [rotSU, mkSU, fac, har, hbs, hrs, hrs.symm, hst]
              · simp [rotSU, mkSU, fac, har, hbr, hbs, hrs, Ne.symm hbr]
          · by_cases has : α' k 0 = s
            · by_cases hbr : β k 0 = r
              · simp [rotSU, mkSU, fac, has, hbr, hrs, hrs.symm, hst]
              · by_cases hbs : β k 0 = s
                · simp [rotSU, mkSU, fac, has, hbs, hrs.symm]
                · simp [rotSU, mkSU, fac, has, hbr, hbs, hrs.symm, Ne.symm hbs]
            · by_cases hab : α' k 0 = β k 0
              · have hbr : β k 0 ≠ r := hab ▸ har
                have hbs : β k 0 ≠ s := hab ▸ has
                simp [rotSU, mkSU, fac, hab, hbr, hbs]
              · simp [rotSU, mkSU, fac, har, has, hab]
        rw [hval]
        apply mul_ne_zero
        · exact pow_ne_zero _ (by exact_mod_cast (ne_of_gt (div_pos one_pos hdenom_pos)))
        · exact_mod_cast ht
      have h1 := weight_mem_of_distinct_chars ρT W hWT (symBasisS1 N m) χ heigT hdistT
        Finset.univ (fun ξ => (symRep N m gt (symBasisS1 N m μ)).1 (repα ξ))
        (hdecomp _ ▸ hmem_gt) μ' (Finset.mem_univ μ')
      have h2 := W.smul_mem ((symRep N m gt (symBasisS1 N m μ)).1 α')⁻¹ h1
      rwa [smul_smul, inv_mul_cancel₀ hval_ne, one_smul] at h2
    -- Every basis vector symBasisS1 N m ν is in W by induction on ∑ r, (μ₀ r - ν r)
    have hall : ∀ ν : Idx, symBasisS1 N m ν ∈ W := by
      have hreach : ∀ (d : ℕ) (μ ν : Idx),
          (∑ r : Fin n, (μ.1 r - ν.1 r)) = d → symBasisS1 N m μ ∈ W → symBasisS1 N m ν ∈ W := by
        intro d
        induction d with
        | zero =>
          intro μ ν hd hμW
          have hle : ∀ r : Fin n, μ.1 r ≤ ν.1 r := by
            intro r
            have h0 : μ.1 r - ν.1 r = 0 :=
              Finset.sum_eq_zero_iff.mp hd r (Finset.mem_univ r)
            omega
          have heq : μ = ν := by
            apply Subtype.ext; ext r
            have hsum_eq : ∑ s : Fin n, μ.1 s = ∑ s : Fin n, ν.1 s := μ.2.trans ν.2.symm
            exact (Finset.sum_eq_sum_iff_of_le (fun s _ => hle s)).mp hsum_eq r (Finset.mem_univ r)
          exact heq ▸ hμW
        | succ d ih =>
          intro μ ν hd hμW
          have hgt : ∃ r : Fin n, ν.1 r < μ.1 r := by
            by_contra h; push Not at h
            have h0 : ∑ r : Fin n, (μ.1 r - ν.1 r) = 0 :=
              Finset.sum_eq_zero fun r _ => Nat.sub_eq_zero_of_le (h r)
            omega
          have hlt : ∃ s : Fin n, μ.1 s < ν.1 s := by
            by_contra h; push Not at h
            have hsum_eq : ∑ r : Fin n, ν.1 r = ∑ r : Fin n, μ.1 r := ν.2.trans μ.2.symm
            have heq := (Finset.sum_eq_sum_iff_of_le (fun r _ => h r)).mp hsum_eq
            have h0 : ∑ r : Fin n, (μ.1 r - ν.1 r) = 0 :=
              Finset.sum_eq_zero fun r _ => by rw [heq r (Finset.mem_univ r)]; simp
            omega
          obtain ⟨r, hr⟩ := hgt
          obtain ⟨s, hs⟩ := hlt
          have hrs : r ≠ s := fun h => by subst h; omega
          let μ1_fun := Function.update (Function.update μ.1 r (μ.1 r - 1)) s (μ.1 s + 1)
          have hμ1_sum : ∑ x : Fin n, μ1_fun x = m := by
            rw [sum_split_two r s hrs]
            have hμ_sum := μ.2
            rw [sum_split_two r s hrs] at hμ_sum
            have hrest : ∑ x ∈ (Finset.univ.erase r).erase s, μ1_fun x =
                ∑ x ∈ (Finset.univ.erase r).erase s, μ.1 x :=
              Finset.sum_congr rfl fun x hx => by
                have hxs := (Finset.mem_erase.mp hx).1
                have hxr := (Finset.mem_erase.mp (Finset.mem_erase.mp hx).2).1
                simp [μ1_fun, Function.update_of_ne hxs, Function.update_of_ne hxr]
            rw [hrest]
            have hr1 : μ1_fun r = μ.1 r - 1 := by simp [μ1_fun, Function.update_of_ne hrs]
            have hs1 : μ1_fun s = μ.1 s + 1 := by simp [μ1_fun]
            rw [hr1, hs1]
            omega
          let μ1 : Idx := ⟨μ1_fun, hμ1_sum⟩
          have hμ1W : symBasisS1 N m μ1 ∈ W := hstep μ r s hrs (by omega) hμW μ1 rfl
          have hd1 : ∑ x : Fin n, (μ1.1 x - ν.1 x) = d := by
            rw [sum_split_two r s hrs]
            rw [sum_split_two r s hrs] at hd
            have hrest : ∑ x ∈ (Finset.univ.erase r).erase s, (μ1.1 x - ν.1 x) =
                ∑ x ∈ (Finset.univ.erase r).erase s, (μ.1 x - ν.1 x) :=
              Finset.sum_congr rfl fun x hx => by
                have hxs := (Finset.mem_erase.mp hx).1
                have hxr := (Finset.mem_erase.mp (Finset.mem_erase.mp hx).2).1
                simp [μ1, μ1_fun, Function.update_of_ne hxs, Function.update_of_ne hxr]
            rw [hrest]
            have hr1 : μ1.1 r = μ.1 r - 1 := by simp [μ1, μ1_fun, Function.update_of_ne hrs]
            have hs1 : μ1.1 s = μ.1 s + 1 := by simp [μ1, μ1_fun]
            rw [hr1, hs1]
            omega
          exact ih μ1 ν hd1 hμ1W
      intro ν
      exact hreach _ μ₀ ν rfl hmem_μ₀
    rw [eq_top_iff]
    intro T _
    rw [hdecomp T]
    exact W.sum_mem fun μ _ => W.smul_mem _ (hall μ)

/-! ## Section 3: Part 4(a) (Generalized Schur–Weyl / Kronecker Isomorphism) -/

/-- Rank-1 matrix unit `(Fin d → ℂ) →ₗ[ℂ] SingleTensorPower n m` sending `e_x ↦ e_γ`. -/
private def elemHom {n d m : ℕ} (x : Fin d) (γ : Fin m → Fin n) :
    (Fin d → ℂ) →ₗ[ℂ] SingleTensorPower n m where
  toFun u := u x • Pi.single γ (1 : ℂ)
  map_add' u v := by ext β; simp [add_mul]
  map_smul' c u := by ext β; simp [mul_assoc]

private lemma elemHom_apply {n d m : ℕ} (x : Fin d) (γ : Fin m → Fin n)
    (u : Fin d → ℂ) (β : Fin m → Fin n) :
    elemHom x γ u β = u x * (Pi.single γ (1 : ℂ) : SingleTensorPower n m) β := rfl

private lemma linearMap_decomp_elemHom {n d m : ℕ}
    (f : (Fin d → ℂ) →ₗ[ℂ] SingleTensorPower n m) :
    f = ∑ x : Fin d, ∑ γ : Fin m → Fin n, (f (Pi.single x 1) γ) • elemHom x γ := by
  apply LinearMap.ext; intro u; ext β
  have hu : u = ∑ x : Fin d, u x • Pi.single x (1 : ℂ) := by
    ext y; simp [Pi.single_apply]
  conv_lhs => rw [hu, map_sum]
  simp only [LinearMap.sum_apply, Finset.sum_apply, LinearMap.smul_apply, Pi.smul_apply,
    smul_eq_mul, map_smul]
  refine Finset.sum_congr rfl fun x _ => ?_
  rw [Finset.sum_eq_single β]
  · simp [elemHom_apply, mul_comm]
  · intro γ _ hγβ; simp [elemHom_apply, Pi.single_eq_of_ne (Ne.symm hγβ)]
  · intro h; exact absurd (Finset.mem_univ β) h

/-- Canonical linear equivalence
`⨂ᵢ Hom_ℂ(ℂ^{dᵢ}, (ℂ^{Nᵢ})^{⊗ m}) ≃ₗ[ℂ] Hom_ℂ(⨂ᵢ ℂ^{dᵢ}, ℋ^{⊗ m})`. -/
private noncomputable def tensorHomEquiv {S : ℕ} (N d : Fin S → ℕ) (m : ℕ) :
    PiTensorProduct ℂ (fun i : Fin S => ((Fin (d i) → ℂ) →ₗ[ℂ] SingleTensorPower (N i) m)) ≃ₗ[ℂ]
      (((∀ i : Fin S, Fin (d i)) → ℂ) →ₗ[ℂ] TensorPower N m) :=
  let toMulti : MultilinearMap ℂ
      (fun i : Fin S => ((Fin (d i) → ℂ) →ₗ[ℂ] SingleTensorPower (N i) m))
      (((∀ i : Fin S, Fin (d i)) → ℂ) →ₗ[ℂ] TensorPower N m) :=
    { toFun := fun f =>
        { toFun := fun v α =>
            ∑ a : ∀ i : Fin S, Fin (d i),
              (∏ i : Fin S, f i (Pi.single (a i) 1) (fun k => α k i)) * v a
          map_add' := fun u v => by ext α; simp [mul_add, Finset.sum_add_distrib]
          map_smul' := fun c v => by
            ext α; simp only [Pi.smul_apply, smul_eq_mul, RingHom.id_apply, Finset.mul_sum]
            refine Finset.sum_congr rfl fun a _ => ?_; ring }
      map_update_add' := fun f i g₁ g₂ => by
        classical
        apply LinearMap.ext; intro v; ext α
        simp only [LinearMap.coe_mk, AddHom.coe_mk, LinearMap.add_apply, Pi.add_apply,
          ← Finset.sum_add_distrib]
        refine Finset.sum_congr rfl fun a _ => ?_
        rw [← add_mul]
        congr 1
        rw [← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ i),
          ← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ i),
          ← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ i)]
        have hrest : ∀ (g : (Fin (d i) → ℂ) →ₗ[ℂ] SingleTensorPower (N i) m),
            ∏ j ∈ Finset.univ.erase i, Function.update f i g j (Pi.single (a j) 1) (fun k => α k j) =
              ∏ j ∈ Finset.univ.erase i, f j (Pi.single (a j) 1) (fun k => α k j) := fun g =>
          Finset.prod_congr rfl fun j hj => by rw [Function.update_of_ne (Finset.mem_erase.mp hj).1]
        simp only [Function.update_self, hrest, LinearMap.add_apply, Pi.add_apply, add_mul]
      map_update_smul' := fun f i c g => by
        classical
        apply LinearMap.ext; intro v; ext α
        simp only [LinearMap.coe_mk, AddHom.coe_mk, LinearMap.smul_apply, Pi.smul_apply,
          smul_eq_mul, Finset.mul_sum]
        refine Finset.sum_congr rfl fun a _ => ?_
        rw [← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ i),
          ← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ i)]
        have hrest : ∀ (h : (Fin (d i) → ℂ) →ₗ[ℂ] SingleTensorPower (N i) m),
            ∏ j ∈ Finset.univ.erase i, Function.update f i h j (Pi.single (a j) 1) (fun k => α k j) =
              ∏ j ∈ Finset.univ.erase i, f j (Pi.single (a j) 1) (fun k => α k j) := fun h =>
          Finset.prod_congr rfl fun j hj => by rw [Function.update_of_ne (Finset.mem_erase.mp hj).1]
        simp only [Function.update_self, hrest, LinearMap.smul_apply, Pi.smul_apply, smul_eq_mul]
        ring }
  let toLin := PiTensorProduct.lift toMulti
  let invLin : (((∀ i : Fin S, Fin (d i)) → ℂ) →ₗ[ℂ] TensorPower N m) →ₗ[ℂ]
      PiTensorProduct ℂ (fun i : Fin S => ((Fin (d i) → ℂ) →ₗ[ℂ] SingleTensorPower (N i) m)) :=
    { toFun := fun L =>
        ∑ a : ∀ i : Fin S, Fin (d i), ∑ β : Fin m → MultiIdx N,
          L (Pi.single a 1) β • PiTensorProduct.tprod ℂ (fun i => elemHom (a i) (fun k => β k i))
      map_add' := fun L₁ L₂ => by
        simp only [LinearMap.add_apply, Pi.add_apply, add_smul, Finset.sum_add_distrib]
      map_smul' := fun c L => by
        simp only [LinearMap.smul_apply, Pi.smul_apply, smul_eq_mul, RingHom.id_apply,
          Finset.smul_sum, smul_smul] }
  have hto_tprod : ∀ (f : ∀ i : Fin S, (Fin (d i) → ℂ) →ₗ[ℂ] SingleTensorPower (N i) m)
      (v : (∀ i : Fin S, Fin (d i)) → ℂ) (α : Fin m → MultiIdx N),
      toLin (PiTensorProduct.tprod ℂ f) v α =
        ∑ a : ∀ i : Fin S, Fin (d i),
          (∏ i : Fin S, f i (Pi.single (a i) 1) (fun k => α k i)) * v a := fun _ _ _ => by
    simp [toLin, toMulti]
  have hto_single : ∀ (f : ∀ i : Fin S, (Fin (d i) → ℂ) →ₗ[ℂ] SingleTensorPower (N i) m)
      (a : ∀ i : Fin S, Fin (d i)) (β : Fin m → MultiIdx N),
      toLin (PiTensorProduct.tprod ℂ f) (Pi.single a 1) β =
        ∏ i : Fin S, f i (Pi.single (a i) 1) (fun k => β k i) := by
    intro f a β
    rw [hto_tprod, Finset.sum_eq_single a]
    · simp
    · intro b _ hba; simp [Pi.single_eq_of_ne hba]
    · intro h; exact absurd (Finset.mem_univ a) h
  LinearEquiv.ofLinearMap toLin invLin
    (by
      apply LinearMap.ext; intro L; apply LinearMap.ext; intro v; ext α
      have hv : v = ∑ a : ∀ i : Fin S, Fin (d i), v a • Pi.single a (1 : ℂ) := by
        ext b; simp [Pi.single_apply]
      conv_rhs => rw [hv, map_sum]
      simp only [LinearMap.comp_apply, LinearMap.id_apply, invLin, LinearMap.coe_mk, AddHom.coe_mk,
        map_sum, map_smul, LinearMap.sum_apply, Finset.sum_apply, LinearMap.smul_apply,
        Pi.smul_apply, smul_eq_mul]
      refine Finset.sum_congr rfl fun a _ => ?_
      rw [Finset.sum_eq_single α]
      · rw [hto_tprod, Finset.sum_eq_single a]
        · simp only [elemHom_apply, Pi.single_eq_same, mul_one, Finset.prod_const_one, one_mul]
          ring
        · intro b _ hba
          have ⟨i, hi⟩ : ∃ i, b i ≠ a i := by
            by_contra h; push Not at h; exact hba (funext h)
          have h0 : ∏ j : Fin S, elemHom (a j) (fun k => α k j) (Pi.single (b j) 1) (fun k => α k j) = 0 :=
            Finset.prod_eq_zero (Finset.mem_univ i) (by simp [elemHom_apply, Pi.single_eq_of_ne hi.symm])
          rw [h0, zero_mul]
        · intro h; exact absurd (Finset.mem_univ a) h
      · intro β _ hβα
        have h0 : toLin (PiTensorProduct.tprod ℂ (fun i => elemHom (a i) (fun k => β k i))) v α = 0 := by
          rw [hto_tprod]
          refine Finset.sum_eq_zero fun b _ => ?_
          have ⟨k, i, hki⟩ : ∃ k i, α k i ≠ β k i := by
            by_contra h; push Not at h
            exact hβα (funext fun k => funext fun i => (h k i).symm)
          have hne : (fun k => α k i) ≠ (fun k => β k i) := fun heq => hki (congrFun heq k)
          have hp0 : ∏ j : Fin S, elemHom (a j) (fun k => β k j) (Pi.single (b j) 1) (fun k => α k j) = 0 :=
            Finset.prod_eq_zero (Finset.mem_univ i) (by simp [elemHom_apply, Pi.single_eq_of_ne hne])
          rw [hp0, zero_mul]
        rw [h0, mul_zero]
      · intro h; exact absurd (Finset.mem_univ α) h)
    (by
      apply PiTensorProduct.ext
      apply MultilinearMap.ext; intro f
      simp only [LinearMap.compMultilinearMap_apply, LinearMap.comp_apply, LinearMap.id_apply,
        invLin, LinearMap.coe_mk, AddHom.coe_mk]
      simp_rw [hto_single]
      -- Expand tprod ℂ f using linearMap_decomp_elemHom on each factor
      have hdecomp : ∀ i : Fin S,
          f i = ∑ p : Fin (d i) × (Fin m → Fin (N i)),
            (f i (Pi.single p.1 1) p.2) • elemHom p.1 p.2 := fun i => by
        rw [Fintype.sum_prod_type]
        exact linearMap_decomp_elemHom (f i)
      conv_rhs =>
        arg 2; ext i; rw [hdecomp i]
      rw [MultilinearMap.map_sum_finset]
      -- Reindex (∀ i, Fin (d i) × (Fin m → Fin (N i))) ≃ (∀ i, Fin (d i)) × (Fin m → MultiIdx N)
      let e : ((∀ i : Fin S, Fin (d i)) × (Fin m → MultiIdx N)) ≃
          (∀ i : Fin S, Fin (d i) × (Fin m → Fin (N i))) :=
        { toFun := fun p i => (p.1 i, fun k => p.2 k i)
          invFun := fun q => (fun i => (q i).1, fun k i => (q i).2 k)
          left_inv := fun ⟨_, _⟩ => rfl
          right_inv := fun _ => rfl }
      rw [← Fintype.sum_prod_type']
      refine Fintype.sum_equiv e _ _ fun p => ?_
      simp only [e, Equiv.coe_fn_mk, MultilinearMap.map_smul_univ])

private lemma tensorHomEquiv_tprod {S : ℕ} (N d : Fin S → ℕ) (m : ℕ)
    (f : ∀ i : Fin S, (Fin (d i) → ℂ) →ₗ[ℂ] SingleTensorPower (N i) m)
    (v : (∀ i : Fin S, Fin (d i)) → ℂ) (α : Fin m → MultiIdx N) :
    tensorHomEquiv N d m (PiTensorProduct.tprod ℂ f) v α =
      ∑ a : ∀ i : Fin S, Fin (d i),
        (∏ i : Fin S, f i (Pi.single (a i) 1) (fun k => α k i)) * v a := by
  simp [tensorHomEquiv]

/-- `tensorHomEquiv` intertwines the `S_m`-action `permSingle` with `permTensor`. -/
private lemma tensorHomEquiv_perm {S : ℕ} (N d : Fin S → ℕ) (m : ℕ) (σ : Equiv.Perm (Fin m))
    (t : PiTensorProduct ℂ (fun i : Fin S => ((Fin (d i) → ℂ) →ₗ[ℂ] SingleTensorPower (N i) m))) :
    tensorHomEquiv N d m
        (PiTensorProduct.map (fun i => LinearMap.llcomp ℂ _ _ _ (permSingle (N i) m σ)) t) =
      (permTensor N m σ).comp (tensorHomEquiv N d m t) := by
  induction t using PiTensorProduct.induction_on with
  | smul_tprod r f =>
    apply LinearMap.ext; intro v; ext α
    simp only [map_smul, PiTensorProduct.map_tprod, LinearMap.comp_apply, LinearMap.smul_apply,
      Pi.smul_apply, permTensor_apply, tensorHomEquiv_tprod, LinearMap.llcomp_apply, permSingle_apply]
  | add x y hx hy =>
    simp only [map_add, hx, hy, LinearMap.comp_add]

/-- Conjugation action of `g ∈ SU n` on `Hom_ℂ(ℂ^d, (ℂ^n)^{⊗ m})`. -/
private def conjHom {n d m : ℕ}
    (ρ : SU n →* ((Fin d → ℂ) →ₗ[ℂ] (Fin d → ℂ))) (g : SU n) :
    ((Fin d → ℂ) →ₗ[ℂ] SingleTensorPower n m) →ₗ[ℂ]
      ((Fin d → ℂ) →ₗ[ℂ] SingleTensorPower n m) where
  toFun f := (singleTensorRep n m g).comp (f.comp (ρ g⁻¹))
  map_add' f₁ f₂ := by apply LinearMap.ext; intro v; simp
  map_smul' c f := by apply LinearMap.ext; intro v; simp

/-- `tensorHomEquiv` intertwines factorwise `conjHom` with `K`-conjugation on `Hom_ℂ(⨂ Vᵢ, ℋ^{⊗ m})`. -/
private lemma tensorHomEquiv_conj {S : ℕ} {N d : Fin S → ℕ} (m : ℕ)
    (ρ : ∀ i : Fin S, SU (N i) →* ((Fin (d i) → ℂ) →ₗ[ℂ] (Fin (d i) → ℂ)))
    (g : ProductSU N)
    (t : PiTensorProduct ℂ (fun i : Fin S => ((Fin (d i) → ℂ) →ₗ[ℂ] SingleTensorPower (N i) m))) :
    tensorHomEquiv N d m (PiTensorProduct.map (fun i => conjHom (ρ i) (g i)) t) =
      (tensorRep N m g).comp ((tensorHomEquiv N d m t).comp (prodRep ρ g⁻¹)) := by
  induction t using PiTensorProduct.induction_on with
  | smul_tprod r f =>
    simp only [map_smul, PiTensorProduct.map_tprod, LinearMap.smul_comp, LinearMap.comp_smul]
    congr 1
    apply LinearMap.ext; intro v
    have hv : v = ∑ a : ∀ i : Fin S, Fin (d i), v a • Pi.single a (1 : ℂ) := by
      ext b; simp [Pi.single_apply]
    rw [hv, map_sum, map_sum]
    refine Finset.sum_congr rfl fun a _ => ?_
    rw [map_smul, map_smul]
    congr 1
    ext α
    -- LHS: tensorHomEquiv (tprod (conjHom g f)) (Pi.single a 1) α
    have hLHS : tensorHomEquiv N d m
        (PiTensorProduct.tprod ℂ fun i => conjHom (ρ i) (g i) (f i)) (Pi.single a 1) α =
        ∏ i : Fin S, singleTensorRep (N i) m (g i) (f i (ρ i (g i)⁻¹ (Pi.single (a i) 1))) (fun k => α k i) := by
      rw [tensorHomEquiv_tprod]
      rw [Finset.sum_eq_single a]
      · simp [conjHom]
      · intro b _ hba; simp [Pi.single_eq_of_ne hba]
      · intro h; exact absurd (Finset.mem_univ a) h
    -- RHS: tensorRep g (tensorHomEquiv (tprod f) (prodRep g⁻¹ (Pi.single a 1))) α
    have hRHS : ((tensorRep N m g).comp ((tensorHomEquiv N d m (PiTensorProduct.tprod ℂ f)).comp (prodRep ρ g⁻¹)))
        (Pi.single a 1) α =
        ∏ i : Fin S, singleTensorRep (N i) m (g i) (f i (ρ i (g i)⁻¹ (Pi.single (a i) 1))) (fun k => α k i) := by
      simp only [LinearMap.comp_apply]
      rw [tensorRep_apply]
      have hmid : ∀ β : Fin m → MultiIdx N,
          tensorHomEquiv N d m (PiTensorProduct.tprod ℂ f) (prodRep ρ g⁻¹ (Pi.single a 1)) β =
            ∏ i : Fin S, f i (ρ i (g i)⁻¹ (Pi.single (a i) 1)) (fun k => β k i) := by
        intro β
        rw [tensorHomEquiv_tprod]
        have hpr : ∀ b : ∀ i : Fin S, Fin (d i),
            prodRep ρ g⁻¹ (Pi.single a 1) b =
              ∏ i : Fin S, ρ i (g i)⁻¹ (Pi.single (a i) 1) (b i) := by
          intro b
          rw [prodRep_apply, Finset.sum_eq_single a]
          · simp
          · intro c _ hca; simp [Pi.single_eq_of_ne hca]
          · intro h; exact absurd (Finset.mem_univ a) h
        simp_rw [hpr, ← Finset.prod_mul_distrib]
        rw [← Fintype.prod_sum (fun (i : Fin S) (x : Fin (d i)) =>
          f i (Pi.single x 1) (fun k => β k i) * ρ i (g i)⁻¹ (Pi.single (a i) 1) x)]
        refine Finset.prod_congr rfl fun i _ => ?_
        have hu : ρ i (g i)⁻¹ (Pi.single (a i) 1) =
            ∑ x : Fin (d i), (ρ i (g i)⁻¹ (Pi.single (a i) 1) x) • Pi.single x (1 : ℂ) := by
          ext y; simp [Pi.single_apply]
        conv_rhs => rw [hu, map_sum]
        simp [mul_comm]
      simp_rw [hmid]
      let flip : (∀ i : Fin S, Fin m → Fin (N i)) ≃ (Fin m → MultiIdx N) := Equiv.piComm _
      rw [← Fintype.sum_equiv flip _ _ (fun _ => rfl)]
      have hswap : ∀ γ : ∀ i : Fin S, Fin m → Fin (N i),
          (∏ k : Fin m, ∏ i : Fin S, (g i).1.1 (α k i) (flip γ k i)) *
            (∏ i : Fin S, f i (ρ i (g i)⁻¹ (Pi.single (a i) 1)) (fun k => flip γ k i)) =
          ∏ i : Fin S, ((∏ k : Fin m, (g i).1.1 (α k i) (γ i k)) *
            f i (ρ i (g i)⁻¹ (Pi.single (a i) 1)) (γ i)) := by
        intro γ
        have hfl : ∀ k i, flip γ k i = γ i k := fun _ _ => rfl
        simp_rw [hfl]
        rw [Finset.prod_comm, ← Finset.prod_mul_distrib]
      simp_rw [hswap]
      rw [← Fintype.prod_sum (fun (i : Fin S) (γ : Fin m → Fin (N i)) =>
        (∏ k : Fin m, (g i).1.1 (α k i) (γ k)) * f i (ρ i (g i)⁻¹ (Pi.single (a i) 1)) γ)]
      rfl
    rw [hLHS, hRHS]
  | add x y hx hy =>
    simp only [map_add, hx, hy, LinearMap.add_comp, LinearMap.comp_add]

/-- A tensor `t ∈ ⨂ᵢ Mᵢ` fixed by `conjHom (ρ i) (g i)` in every coordinate `i` lies in the
image of `⨂ᵢ EquivHom (ρ i) (singleTensorRep (N i) m)`. -/
private lemma mem_range_piTensor_equivHom {S : ℕ} {N d : Fin S → ℕ} (m : ℕ)
    (ρ : ∀ i : Fin S, SU (N i) →* ((Fin (d i) → ℂ) →ₗ[ℂ] (Fin (d i) → ℂ)))
    (t : PiTensorProduct ℂ (fun i : Fin S => ((Fin (d i) → ℂ) →ₗ[ℂ] SingleTensorPower (N i) m)))
    (hinv : ∀ g : ProductSU N, PiTensorProduct.map (fun i => conjHom (ρ i) (g i)) t = t) :
    ∃ s : PiTensorProduct ℂ (fun i : Fin S => EquivHom (ρ i) (singleTensorRep (N i) m)),
      PiTensorProduct.map (fun i => (EquivHom (ρ i) (singleTensorRep (N i) m)).subtype) s = t := by
  classical
  let M : Fin S → Type := fun i => (Fin (d i) → ℂ) →ₗ[ℂ] SingleTensorPower (N i) m
  let H : ∀ i : Fin S, Submodule ℂ (M i) := fun i => EquivHom (ρ i) (singleTensorRep (N i) m)
  -- For each i, choose a linear projection π i : M i →ₗ[ℂ] H i with π i ∘ subtype = id
  have hproj : ∀ i : Fin S, ∃ π : M i →ₗ[ℂ] H i, π.comp (H i).subtype = LinearMap.id := by
    intro i
    obtain ⟨Q, hQ⟩ := Submodule.exists_isCompl (H i)
    exact ⟨Submodule.projectionOnto (H i) Q hQ,
      by apply LinearMap.ext; intro x; exact Submodule.projectionOnto_apply_left hQ x⟩
  choose π hπ using hproj
  let P : ∀ i : Fin S, M i →ₗ[ℂ] M i := fun i => (H i).subtype.comp (π i)
  -- Show that for each i, applying P i in slot i fixes t
  have hfix_slot : ∀ i : Fin S,
      PiTensorProduct.map (Function.update (fun j => LinearMap.id) i (P i)) t = t := by
    intro i
    -- Express t in coordinates using tensorHomEquiv: for fixed (a_rest, β_rest), the i-th slice is in H i
    let L := tensorHomEquiv N d m t
    -- Equivalently, expand t using elemHom on all slots j ≠ i!
    -- Even simpler: prove PiTensorProduct.map (update id i (P i)) t = t by checking tensorHomEquiv on both sides!
    apply (tensorHomEquiv N d m).injective
    apply LinearMap.ext; intro v; ext α
    have hv : v = ∑ a : ∀ j : Fin S, Fin (d j), v a • Pi.single a (1 : ℂ) := by
      ext b; simp [Pi.single_apply]
    rw [hv, map_sum, map_sum]
    simp only [Finset.sum_apply, map_smul, Pi.smul_apply, smul_eq_mul]
    refine Finset.sum_congr rfl fun a _ => ?_
    congr 1
    -- For fixed a, α, define the slice f_slice ∈ M i by
    -- f_slice (u) (γ) = L (Pi.single (update a i ...) ...) ...
    -- Specifically, f_slice (Pi.single x 1) γ = L (Pi.single (update a i x) 1) (fun k => update (α k) i (γ k))
    let f_slice : (Fin (d i) → ℂ) →ₗ[ℂ] SingleTensorPower (N i) m :=
      ∑ x : Fin (d i), ∑ γ : Fin m → Fin (N i),
        (L (Pi.single (Function.update a i x) 1) (fun k => Function.update (α k) i (γ k))) • elemHom x γ
    have hslice_eval : ∀ (u : Fin (d i) → ℂ) (γ : Fin m → Fin (N i)),
        f_slice u γ =
          ∑ x : Fin (d i), u x * L (Pi.single (Function.update a i x) 1) (fun k => Function.update (α k) i (γ k)) := by
      intro u γ
      simp only [f_slice, LinearMap.sum_apply, Finset.sum_apply, LinearMap.smul_apply,
        Pi.smul_apply, smul_eq_mul]
      refine Finset.sum_congr rfl fun x _ => ?_
      rw [Finset.sum_eq_single γ]
      · simp [elemHom_apply, mul_comm]
      · intro δ _ hδγ; simp [elemHom_apply, Pi.single_eq_of_ne (Ne.symm hδγ)]
      · intro h; exact absurd (Finset.mem_univ γ) h
    -- Show f_slice ∈ H i using hinv at g = Function.update 1 i g_i
    have hslice_mem : f_slice ∈ H i := by
      intro gi u
      ext γ
      -- Evaluate L = tensorRep (update 1 i gi) ∘ L ∘ prodRep (update 1 i gi⁻¹)
      have hL_inv : ∀ gi' : SU (N i),
          (tensorRep N m (Function.update (1 : ProductSU N) i gi')).comp (L.comp (prodRep ρ (Function.update (1 : ProductSU N) i gi')⁻¹)) = L := by
        intro gi'
        have := congrArg (tensorHomEquiv N d m) (hinv (Function.update (1 : ProductSU N) i gi'))
        rw [tensorHomEquiv_conj] at this
        exact this
      -- Equivalently: L (prodRep (update 1 i gi) w) = tensorRep (update 1 i gi) (L w)
      have hL_eq : ∀ w : (∀ j : Fin S, Fin (d j)) → ℂ,
          L (prodRep ρ (Function.update (1 : ProductSU N) i gi) w) =
            tensorRep N m (Function.update (1 : ProductSU N) i gi) (L w) := by
        intro w
        have h1 := congrArg (fun F => F (prodRep ρ (Function.update (1 : ProductSU N) i gi) w)) (hL_inv gi)
        simp only [LinearMap.comp_apply] at h1
        have hcancel : prodRep ρ (Function.update (1 : ProductSU N) i gi)⁻¹ (prodRep ρ (Function.update (1 : ProductSU N) i gi) w) = w := by
          have : (prodRep ρ (Function.update (1 : ProductSU N) i gi)⁻¹ * prodRep ρ (Function.update (1 : ProductSU N) i gi)) w = w := by
            rw [← map_mul, inv_mul_cancel, map_one, Module.End.one_apply]
          exact this
        rw [hcancel] at h1
        exact h1.symm
      -- Apply hL_eq to w = ∑ x, u x • Pi.single (Function.update a i x) 1 at β = fun k => Function.update (α k) i (γ k)
      let w : (∀ j : Fin S, Fin (d j)) → ℂ :=
        ∑ x : Fin (d i), u x • Pi.single (Function.update a i x) (1 : ℂ)
      let β₀ : Fin m → MultiIdx N := fun k => Function.update (α k) i (γ k)
      have hLHS : L (prodRep ρ (Function.update (1 : ProductSU N) i gi) w) β₀ = f_slice (ρ i gi u) γ := by
        have hpw : prodRep ρ (Function.update (1 : ProductSU N) i gi) w =
            ∑ y : Fin (d i), (ρ i gi u y) • Pi.single (Function.update a i y) (1 : ℂ) := by
          ext b
          simp only [w, map_sum, map_smul, Finset.sum_apply, Pi.smul_apply, smul_eq_mul]
          have hpr : ∀ x : Fin (d i),
              prodRep ρ (Function.update (1 : ProductSU N) i gi) (Pi.single (Function.update a i x) 1) b =
                (if ∀ j ≠ i, b j = a j then ρ i gi (Pi.single x 1) (b i) else 0) := by
            intro x
            rw [prodRep_apply, Finset.sum_eq_single (Function.update a i x)]
            · simp only [Pi.single_eq_same, mul_one]
              rw [← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ i)]
              simp only [Function.update_self]
              by_cases hall : ∀ j ≠ i, b j = a j
              · rw [if_pos hall]
                have hrest : ∏ j ∈ Finset.univ.erase i,
                    ρ j (Function.update (1 : ProductSU N) i gi j) (Pi.single (Function.update a i x j) 1) (b j) = 1 :=
                  Finset.prod_eq_one fun j hj => by
                    have hji := (Finset.mem_erase.mp hj).1
                    simp [Function.update_of_ne hji, hall j hji]
                rw [hrest, mul_one]
              · rw [if_neg hall]
                push Not at hall
                obtain ⟨j, hji, hbj⟩ := hall
                have h0 : ∏ r ∈ Finset.univ.erase i,
                    ρ r (Function.update (1 : ProductSU N) i gi r) (Pi.single (Function.update a i x r) 1) (b r) = 0 :=
                  Finset.prod_eq_zero (Finset.mem_erase.mpr ⟨hji, Finset.mem_univ j⟩)
                    (by simp [Function.update_of_ne hji, Pi.single_eq_of_ne hbj])
                rw [h0, mul_zero]
            · intro c _ hc; simp [Pi.single_eq_of_ne hc]
            · intro h; exact absurd (Finset.mem_univ _) h
          simp_rw [hpr]
          by_cases hall : ∀ j ≠ i, b j = a j
          · simp_rw [if_pos hall]
            have hbeq : b = Function.update a i (b i) := by
              funext j
              by_cases hji : j = i
              · subst hji; simp
              · simp [Function.update_of_ne hji, hall j hji]
            conv_rhs =>
              rw [Finset.sum_eq_single (b i)
                (fun y _ hy => by
                  have hne : b ≠ Function.update a i y := fun h => hy (by simpa using (congrFun h i).symm)
                  simp [Pi.single_eq_of_ne hne])
                (fun h => absurd (Finset.mem_univ _) h)]
            have hsingle : (Pi.single (Function.update a i (b i)) (1 : ℂ) : (∀ j : Fin S, Fin (d j)) → ℂ) b = 1 := by
              rw [← hbeq]; exact Pi.single_eq_same b 1
            rw [hsingle, mul_one]
            have hu : u = ∑ x : Fin (d i), u x • Pi.single x (1 : ℂ) := by
              ext y; simp [Pi.single_apply]
            conv_rhs => rw [hu, map_sum]
            simp [Finset.sum_apply, map_smul]
          · simp_rw [if_neg hall, mul_zero, Finset.sum_const_zero]
            symm
            refine Finset.sum_eq_zero fun y _ => ?_
            have hne : b ≠ Function.update a i y := by
              intro h; apply hall; intro j hji
              have := congrFun h j
              simpa [Function.update_of_ne hji] using this
            simp [Pi.single_eq_of_ne hne]
        rw [hpw, map_sum, Finset.sum_apply, hslice_eval]
        simp only [map_smul, Pi.smul_apply, smul_eq_mul, β₀]
      have hRHS : tensorRep N m (Function.update (1 : ProductSU N) i gi) (L w) β₀ =
          singleTensorRep (N i) m gi (f_slice u) γ := by
        rw [tensorRep_apply, singleTensorRep_apply]
        -- Only β' with β' k j = α k j for all j ≠ i contribute
        let emb : (Fin m → Fin (N i)) → (Fin m → MultiIdx N) :=
          fun δ k => Function.update (α k) i (δ k)
        have hemb_inj : Function.Injective emb := by
          intro δ₁ δ₂ h
          funext k
          have := congrFun (congrFun h k) i
          simpa [emb] using this
        have hzero : ∀ β' : Fin m → MultiIdx N,
            (¬∃ δ, emb δ = β') →
            (∏ k : Fin m, ∏ j : Fin S, (Function.update (1 : ProductSU N) i gi j).1.1 (β₀ k j) (β' k j)) * L w β' = 0 := by
          intro β' hnot
          have ⟨k, j, hji, hne⟩ : ∃ k j, j ≠ i ∧ α k j ≠ β' k j := by
            by_contra h; push Not at h
            apply hnot
            refine ⟨fun k => β' k i, ?_⟩
            funext k j
            by_cases hji : j = i
            · subst hji; simp [emb]
            · simp [emb, Function.update_of_ne hji, h k j hji]
          have h0 : ∏ k' : Fin m, ∏ j' : Fin S, (Function.update (1 : ProductSU N) i gi j').1.1 (β₀ k' j') (β' k' j') = 0 := by
            refine Finset.prod_eq_zero (Finset.mem_univ k) ?_
            refine Finset.prod_eq_zero (Finset.mem_univ j) ?_
            simp [β₀, Function.update_of_ne hji, hne]
          rw [h0, zero_mul]
        rw [← Finset.sum_subset (Finset.subset_univ (Finset.univ.image emb))
          (fun β' _ hnm => hzero β' (fun ⟨δ, hδ⟩ => hnm (Finset.mem_image.mpr ⟨δ, Finset.mem_univ δ, hδ⟩)))]
        rw [Finset.sum_image (fun δ₁ _ δ₂ _ h => hemb_inj h)]
        refine Finset.sum_congr rfl fun δ _ => ?_
        have hprod : ∏ k : Fin m, ∏ j : Fin S, (Function.update (1 : ProductSU N) i gi j).1.1 (β₀ k j) (emb δ k j) =
            ∏ k : Fin m, gi.1.1 (γ k) (δ k) := by
          refine Finset.prod_congr rfl fun k _ => ?_
          rw [Finset.prod_eq_single i]
          · simp [β₀, emb]
          · intro j _ hji; simp [β₀, emb, Function.update_of_ne hji]
          · intro h; exact absurd (Finset.mem_univ i) h
        have hLw : L w (emb δ) = f_slice u δ := by
          rw [hslice_eval]
          simp [w, map_sum, Finset.sum_apply, map_smul, emb]
        rw [hprod, hLw]
      rw [← hLHS, ← hRHS, hL_eq w]
    -- Since f_slice ∈ H i, P i f_slice = f_slice!
    have hP_slice : P i f_slice = f_slice := by
      change (H i).subtype (π i ((H i).subtype ⟨f_slice, hslice_mem⟩)) = f_slice
      have h1 := congrArg (fun F => F ⟨f_slice, hslice_mem⟩) (hπ i)
      simp only [LinearMap.comp_apply, LinearMap.id_apply] at h1
      rw [h1]; rfl
    -- Now check that tensorHomEquiv (map (update id i (P i)) t) (Pi.single a 1) α = P i f_slice (Pi.single (a i) 1) (fun k => α k i)
    have heval_map : ∀ (s : PiTensorProduct ℂ M),
        tensorHomEquiv N d m (PiTensorProduct.map (Function.update (fun j => LinearMap.id) i (P i)) s)
            (Pi.single a 1) α =
          P i (∑ x : Fin (d i), ∑ γ : Fin m → Fin (N i),
            (tensorHomEquiv N d m s (Pi.single (Function.update a i x) 1)
              (fun k => Function.update (α k) i (γ k))) • elemHom x γ)
            (Pi.single (a i) 1) (fun k => α k i) := by
      intro s
      induction s using PiTensorProduct.induction_on with
      | smul_tprod r f =>
        simp only [map_smul, PiTensorProduct.map_tprod, LinearMap.smul_apply, Pi.smul_apply,
          smul_eq_mul]
        have hsmul : (∑ x : Fin (d i), ∑ γ : Fin m → Fin (N i),
            (r * tensorHomEquiv N d m (PiTensorProduct.tprod ℂ f)
              (Pi.single (Function.update a i x) 1) (fun k => Function.update (α k) i (γ k))) •
              elemHom x γ) =
            r • ∑ x : Fin (d i), ∑ γ : Fin m → Fin (N i),
              (tensorHomEquiv N d m (PiTensorProduct.tprod ℂ f)
                (Pi.single (Function.update a i x) 1) (fun k => Function.update (α k) i (γ k))) •
                elemHom x γ := by
          simp [Finset.smul_sum, smul_smul]
        rw [hsmul, map_smul, LinearMap.smul_apply, Pi.smul_apply, smul_eq_mul]
        congr 1
        have hL1 : ∀ (g : ∀ j : Fin S, M j) (b : ∀ j : Fin S, Fin (d j)) (β : Fin m → MultiIdx N),
            tensorHomEquiv N d m (PiTensorProduct.tprod ℂ g) (Pi.single b 1) β =
              ∏ j : Fin S, g j (Pi.single (b j) 1) (fun k => β k j) := by
          intro g b β
          rw [tensorHomEquiv_tprod]
          rw [Finset.sum_eq_single b]
          · simp
          · intro c _ hcb; simp [Pi.single_eq_of_ne hcb]
          · intro h; exact absurd (Finset.mem_univ b) h
        rw [hL1]
        simp_rw [hL1]
        let cRest : ℂ := ∏ j ∈ Finset.univ.erase i, f j (Pi.single (a j) 1) (fun k => α k j)
        have hLHS_f : (∏ j : Fin S, Function.update (fun j => LinearMap.id) i (P i) j (f j)
            (Pi.single (a j) 1) (fun k => α k j)) =
            P i (f i) (Pi.single (a i) 1) (fun k => α k i) * cRest := by
          rw [← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ i)]
          simp only [Function.update_self]
          congr 1
          refine Finset.prod_congr rfl fun j hj => ?_
          rw [Function.update_of_ne (Finset.mem_erase.mp hj).1]; rfl
        have hinner : ∑ x : Fin (d i), ∑ γ : Fin m → Fin (N i),
            (∏ j : Fin S, f j (Pi.single (Function.update a i x j) 1) (fun k => Function.update (α k) i (γ k) j)) •
              elemHom x γ = cRest • f i := by
          have hfac : ∀ x γ,
              (∏ j : Fin S, f j (Pi.single (Function.update a i x j) 1) (fun k => Function.update (α k) i (γ k) j)) =
                cRest * f i (Pi.single x 1) γ := by
            intro x γ
            rw [← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ i)]
            simp only [Function.update_self]
            rw [mul_comm]
            congr 1
            refine Finset.prod_congr rfl fun j hj => ?_
            have hji := (Finset.mem_erase.mp hj).1
            simp [Function.update_of_ne hji]
          simp_rw [hfac, ← smul_smul, ← Finset.smul_sum]
          rw [← linearMap_decomp_elemHom (f i)]
        rw [hLHS_f, hinner, map_smul, LinearMap.smul_apply, Pi.smul_apply, smul_eq_mul, mul_comm]
      | add x y hx hy =>
        simp only [map_add, LinearMap.add_apply, Pi.add_apply, hx, hy]
        simp_rw [add_smul, Finset.sum_add_distrib]
        simp only [map_add]
        rfl
    rw [heval_map t]
    change P i f_slice (Pi.single (a i) 1) (fun k => α k i) = L (Pi.single a 1) α
    rw [hP_slice, hslice_eval, Finset.sum_eq_single (a i)]
    · simp only [Pi.single_eq_same, one_mul, Function.update_eq_self]
    · intro x _ hxa; simp [Pi.single_eq_of_ne hxa]
    · intro h; exact absurd (Finset.mem_univ _) h
  -- Composing the slotwise projections P i over all i ∈ Fin S yields PiTensorProduct.map P t = t
  have hfix_all : PiTensorProduct.map P t = t := by
    have hfin : ∀ (s : Finset (Fin S)),
        PiTensorProduct.map (fun j => if j ∈ s then P j else LinearMap.id) t = t := by
      intro s
      induction s using Finset.induction_on with
      | empty =>
        simp only [Finset.notMem_empty, ↓reduceIte]
        exact (PiTensorProduct.map_id (R := ℂ) (s := M)) ▸ rfl
      | @insert i s hi ih =>
        have hcomp : (fun j => if j ∈ insert i s then P j else LinearMap.id) =
            fun j => (Function.update (fun _ => LinearMap.id) i (P i) j).comp
              (if j ∈ s then P j else LinearMap.id) := by
          funext j
          by_cases hji : j = i
          · subst hji; simp [hi]
          · simp [hji]
        rw [hcomp, PiTensorProduct.map_comp, LinearMap.comp_apply, ih, hfix_slot i]
    simpa using hfin Finset.univ
  refine ⟨PiTensorProduct.map π t, ?_⟩
  rw [← LinearMap.comp_apply, ← PiTensorProduct.map_comp]
  exact hfix_all

/-- Part 4(a) of `OMA.S_mo_93454.main`: canonical linear equivalence
`Hom_K(⨂ᵢ Vᵢ, Sym^m(ℋ)) ≃ₗ[ℂ] KroneckerSpace ρ m`. -/
private noncomputable def kroneckerEquiv {S : ℕ} {N d : Fin S → ℕ} (m : ℕ)
    (ρ : ∀ i : Fin S, SU (N i) →* ((Fin (d i) → ℂ) →ₗ[ℂ] (Fin (d i) → ℂ))) :
    EquivHom (prodRep ρ) (symRep N m) ≃ₗ[ℂ] KroneckerSpace ρ m := by
  classical
  let H : Fin S → Type := fun i => EquivHom (ρ i) (singleTensorRep (N i) m)
  let M : Fin S → Type := fun i => (Fin (d i) → ℂ) →ₗ[ℂ] SingleTensorPower (N i) m
  let inc : PiTensorProduct ℂ H →ₗ[ℂ] PiTensorProduct ℂ M :=
    PiTensorProduct.map (fun i => (EquivHom (ρ i) (singleTensorRep (N i) m)).subtype)
  -- inc is injective because each H i has a linear projection π i : M i →ₗ[ℂ] H i
  have hproj : ∀ i : Fin S, ∃ π : M i →ₗ[ℂ] H i,
      π.comp (EquivHom (ρ i) (singleTensorRep (N i) m)).subtype = LinearMap.id := by
    intro i
    obtain ⟨Q, hQ⟩ := Submodule.exists_isCompl (EquivHom (ρ i) (singleTensorRep (N i) m))
    exact ⟨Submodule.projectionOnto _ Q hQ,
      by apply LinearMap.ext; intro x; exact Submodule.projectionOnto_apply_left hQ x⟩
  choose π hπ using hproj
  have hinc_left : (PiTensorProduct.map π).comp inc = LinearMap.id := by
    dsimp only [inc]
    rw [← PiTensorProduct.map_comp]
    have hfun : (fun i => (π i).comp (EquivHom (ρ i) (singleTensorRep (N i) m)).subtype) =
        fun _ => LinearMap.id := funext hπ
    rw [hfun, PiTensorProduct.map_id]
  have hinc_inj : Function.Injective inc :=
    Function.LeftInverse.injective fun x => by
      have := congrArg (fun F => F x) hinc_left
      simpa using this
  -- Forward map: KroneckerSpace ρ m →ₗ[ℂ] EquivHom (prodRep ρ) (symRep N m)
  have hfwd_sym : ∀ (s : KroneckerSpace ρ m) (v : (∀ i : Fin S, Fin (d i)) → ℂ),
      tensorHomEquiv N d m (inc s.1) v ∈ SymPower N m := by
    intro s v σ
    have hperm : PiTensorProduct.map (fun i => LinearMap.llcomp ℂ _ _ _ (permSingle (N i) m σ)) (inc s.1) =
        inc (PiTensorProduct.map (fun i => permRepOnHom m (ρ i) σ) s.1) := by
      dsimp only [inc]
      rw [← LinearMap.comp_apply, ← PiTensorProduct.map_comp, ← LinearMap.comp_apply, ← PiTensorProduct.map_comp]
      rfl
    have h1 := tensorHomEquiv_perm N d m σ (inc s.1)
    rw [hperm, s.2 σ] at h1
    exact (congrArg (fun F => F v) h1).symm
  have hfwd_equiv : ∀ (s : KroneckerSpace ρ m) (g : ProductSU N)
      (v : (∀ i : Fin S, Fin (d i)) → ℂ),
      tensorHomEquiv N d m (inc s.1) (prodRep ρ g v) =
        tensorRep N m g (tensorHomEquiv N d m (inc s.1) v) := by
    intro s g v
    have hconj : PiTensorProduct.map (fun i => conjHom (ρ i) (g i)) (inc s.1) = inc s.1 := by
      dsimp only [inc]
      rw [← LinearMap.comp_apply, ← PiTensorProduct.map_comp]
      have hfun : (fun i => (conjHom (ρ i) (g i)).comp (EquivHom (ρ i) (singleTensorRep (N i) m)).subtype) =
          fun i => (EquivHom (ρ i) (singleTensorRep (N i) m)).subtype := by
        funext i; apply LinearMap.ext; intro f; apply LinearMap.ext; intro u
        simp only [LinearMap.comp_apply, Submodule.coe_subtype, conjHom, LinearMap.coe_mk, AddHom.coe_mk]
        rw [← f.2 (g i), ← Module.End.mul_apply, ← map_mul, mul_inv_cancel, map_one, Module.End.one_apply]
      rw [hfun]
    have h1 := tensorHomEquiv_conj m ρ g (inc s.1)
    rw [hconj] at h1
    have h2 := congrArg (fun F => F (prodRep ρ g v)) h1
    simp only [LinearMap.comp_apply] at h2
    have hcancel : prodRep ρ g⁻¹ (prodRep ρ g v) = v := by
      change (prodRep ρ g⁻¹ * prodRep ρ g) v = v
      rw [← map_mul, inv_mul_cancel, map_one, Module.End.one_apply]
    rw [hcancel] at h2
    exact h2
  let fwd : KroneckerSpace ρ m →ₗ[ℂ] EquivHom (prodRep ρ) (symRep N m) :=
    { toFun := fun s =>
        ⟨{ toFun := fun v => ⟨tensorHomEquiv N d m (inc s.1) v, hfwd_sym s v⟩
           map_add' := fun u v => by apply Subtype.ext; simp
           map_smul' := fun c v => by apply Subtype.ext; simp },
         fun g v => by apply Subtype.ext; exact hfwd_equiv s g v⟩
      map_add' := fun s₁ s₂ => by
        apply Subtype.ext; apply LinearMap.ext; intro v; apply Subtype.ext; simp
      map_smul' := fun c s => by
        apply Subtype.ext; apply LinearMap.ext; intro v; apply Subtype.ext; simp }
  -- Inverse map via PiTensorProduct.map π ∘ (tensorHomEquiv N d m).symm ∘ (SymPower.subtype ∘ₗ ·)
  have hinv_mem : ∀ (f : EquivHom (prodRep ρ) (symRep N m)),
      PiTensorProduct.map π ((tensorHomEquiv N d m).symm ((SymPower N m).subtype.comp f.1)) ∈
        KroneckerSpace ρ m := by
    intro f
    let L : ((∀ i : Fin S, Fin (d i)) → ℂ) →ₗ[ℂ] TensorPower N m := (SymPower N m).subtype.comp f.1
    let t := (tensorHomEquiv N d m).symm L
    have ht_inv : ∀ g : ProductSU N, PiTensorProduct.map (fun i => conjHom (ρ i) (g i)) t = t := by
      intro g
      apply (tensorHomEquiv N d m).injective
      rw [tensorHomEquiv_conj, LinearEquiv.apply_symm_apply]
      apply LinearMap.ext; intro v
      simp only [LinearMap.comp_apply, L, Submodule.coe_subtype]
      have h1 := congrArg Subtype.val (f.2 g (prodRep ρ g⁻¹ v))
      have hcancel : prodRep ρ g (prodRep ρ g⁻¹ v) = v := by
        change (prodRep ρ g * prodRep ρ g⁻¹) v = v
        rw [← map_mul, mul_inv_cancel, map_one, Module.End.one_apply]
      rw [hcancel] at h1
      exact h1.symm
    obtain ⟨s, hs⟩ := mem_range_piTensor_equivHom m ρ t ht_inv
    have hπt : PiTensorProduct.map π t = s := by
      rw [← hs, ← LinearMap.comp_apply, hinc_left, LinearMap.id_apply]
    rw [hπt]
    intro σ
    apply hinc_inj
    have hperm : inc (PiTensorProduct.map (fun i => permRepOnHom m (ρ i) σ) s) =
        PiTensorProduct.map (fun i => LinearMap.llcomp ℂ _ _ _ (permSingle (N i) m σ)) (inc s) := by
      dsimp only [inc]
      rw [← LinearMap.comp_apply, ← PiTensorProduct.map_comp, ← LinearMap.comp_apply, ← PiTensorProduct.map_comp]
      rfl
    rw [hperm, hs]
    apply (tensorHomEquiv N d m).injective
    rw [tensorHomEquiv_perm, LinearEquiv.apply_symm_apply]
    apply LinearMap.ext; intro v
    exact (f.1 v).2 σ
  let bwd : EquivHom (prodRep ρ) (symRep N m) →ₗ[ℂ] KroneckerSpace ρ m :=
    { toFun := fun f =>
        ⟨PiTensorProduct.map π ((tensorHomEquiv N d m).symm ((SymPower N m).subtype.comp f.1)),
         hinv_mem f⟩
      map_add' := fun f₁ f₂ => by apply Subtype.ext; simp [LinearMap.comp_add]
      map_smul' := fun c f => by apply Subtype.ext; simp [LinearMap.comp_smul] }
  exact (LinearEquiv.ofLinearMap fwd bwd
    (by
      apply LinearMap.ext; intro f; apply Subtype.ext; apply LinearMap.ext; intro v; apply Subtype.ext
      simp only [LinearMap.comp_apply, LinearMap.id_apply, fwd, bwd, LinearMap.coe_mk, AddHom.coe_mk]
      let L : ((∀ i : Fin S, Fin (d i)) → ℂ) →ₗ[ℂ] TensorPower N m := (SymPower N m).subtype.comp f.1
      let t := (tensorHomEquiv N d m).symm L
      have ht_inv : ∀ g : ProductSU N, PiTensorProduct.map (fun i => conjHom (ρ i) (g i)) t = t := by
        intro g
        apply (tensorHomEquiv N d m).injective
        rw [tensorHomEquiv_conj, LinearEquiv.apply_symm_apply]
        apply LinearMap.ext; intro w
        simp only [LinearMap.comp_apply, L, Submodule.coe_subtype]
        have h1 := congrArg Subtype.val (f.2 g (prodRep ρ g⁻¹ w))
        have hcancel : prodRep ρ g (prodRep ρ g⁻¹ w) = w := by
          change (prodRep ρ g * prodRep ρ g⁻¹) w = w
          rw [← map_mul, mul_inv_cancel, map_one, Module.End.one_apply]
        rw [hcancel] at h1
        exact h1.symm
      obtain ⟨s, hs⟩ := mem_range_piTensor_equivHom m ρ t ht_inv
      have hπt : inc (PiTensorProduct.map π t) = t := by
        rw [← hs]
        congr 1
        rw [← LinearMap.comp_apply, hinc_left, LinearMap.id_apply]
      change tensorHomEquiv N d m (inc (PiTensorProduct.map π t)) v = L v
      rw [hπt, LinearEquiv.apply_symm_apply])
    (by
      apply LinearMap.ext; intro s; apply Subtype.ext
      simp only [LinearMap.comp_apply, LinearMap.id_apply, fwd, bwd, LinearMap.coe_mk, AddHom.coe_mk]
      have hcomp : (SymPower N m).subtype.comp (fwd s).1 = tensorHomEquiv N d m (inc s.1) := by
        apply LinearMap.ext; intro v; rfl
      change PiTensorProduct.map π ((tensorHomEquiv N d m).symm ((SymPower N m).subtype.comp (fwd s).1)) = s.1
      rw [hcomp, LinearEquiv.symm_apply_apply]
      have := congrArg (fun F => F s.1) hinc_left
      simpa using this)).symm

/-! ## Section 4: Schur–Weyl Double Centralizer Theorem and Part 4(b) -/

/-- Action of an arbitrary `n × n` complex matrix `A` on `(ℂ^n)^{⊗ m}` by `A^{⊗ m}`. -/
private def matTensor (n m : ℕ) (A : Matrix (Fin n) (Fin n) ℂ) :
    SingleTensorPower n m →ₗ[ℂ] SingleTensorPower n m where
  toFun T α := ∑ β : Fin m → Fin n, (∏ k : Fin m, A (α k) (β k)) * T β
  map_add' T₁ T₂ := by ext α; simp [mul_add, Finset.sum_add_distrib]
  map_smul' c T := by
    ext α
    simp only [Pi.smul_apply, smul_eq_mul, RingHom.id_apply, Finset.mul_sum]
    refine Finset.sum_congr rfl fun β _ => by ring

private lemma matTensor_apply (n m : ℕ) (A : Matrix (Fin n) (Fin n) ℂ)
    (T : SingleTensorPower n m) (α : Fin m → Fin n) :
    matTensor n m A T α = ∑ β : Fin m → Fin n, (∏ k : Fin m, A (α k) (β k)) * T β := rfl

private lemma matTensor_one (n m : ℕ) : matTensor n m 1 = 1 := by
  apply LinearMap.ext; intro T; ext α
  rw [matTensor_apply, Module.End.one_apply, Finset.sum_eq_single α]
  · simp
  · intro β _ hβα
    have ⟨k, hk⟩ : ∃ k : Fin m, α k ≠ β k := by
      by_contra h; push Not at h; exact hβα (funext fun k => (h k).symm)
    have h0 : ∏ j : Fin m, (1 : Matrix (Fin n) (Fin n) ℂ) (α j) (β j) = 0 :=
      Finset.prod_eq_zero (Finset.mem_univ k) (by simp [hk])
    rw [h0, zero_mul]
  · intro h; exact absurd (Finset.mem_univ α) h

private lemma matTensor_mul (n m : ℕ) (A B : Matrix (Fin n) (Fin n) ℂ) :
    matTensor n m (A * B) = matTensor n m A * matTensor n m B := by
  apply LinearMap.ext; intro T; ext α
  rw [matTensor_apply, Module.End.mul_apply, matTensor_apply]
  simp_rw [matTensor_apply, Finset.mul_sum]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun γ _ => ?_
  have hprod : (∏ k : Fin m, (A * B) (α k) (γ k)) =
      ∑ β : Fin m → Fin n, ∏ k : Fin m, (A (α k) (β k) * B (β k) (γ k)) := by
    simp only [Matrix.mul_apply]
    exact Fintype.prod_sum (fun k x => A (α k) x * B x (γ k))
  rw [hprod, Finset.sum_mul]
  refine Finset.sum_congr rfl fun β _ => ?_
  rw [Finset.prod_mul_distrib, mul_assoc]

private lemma matTensor_smul (n m : ℕ) (c : ℂ) (A : Matrix (Fin n) (Fin n) ℂ) :
    matTensor n m (c • A) = c ^ m • matTensor n m A := by
  apply LinearMap.ext; intro T; ext α
  simp only [matTensor_apply, Matrix.smul_apply, smul_eq_mul, LinearMap.smul_apply,
    Pi.smul_apply, Finset.mul_sum]
  refine Finset.sum_congr rfl fun β _ => ?_
  rw [Finset.prod_mul_distrib, Finset.prod_const, Finset.card_univ, Fintype.card_fin, mul_assoc]

private lemma matTensor_SU (n m : ℕ) (g : SU n) :
    matTensor n m g.1.1 = singleTensorRep n m g := rfl

private lemma poly_eq_zero_of_eval_nat (p : Polynomial ℂ) (h : ∀ k : ℕ, p.eval (k : ℂ) = 0) :
    p = 0 := by
  by_contra hp
  have hsub : (Finset.range (p.natDegree + 1)).image (fun k : ℕ => (k : ℂ)) ⊆ p.roots.toFinset := by
    intro z hz
    rcases Finset.mem_image.mp hz with ⟨k, _, rfl⟩
    rw [Multiset.mem_toFinset, Polynomial.mem_roots hp]
    exact h k
  have hcard1 : ((Finset.range (p.natDegree + 1)).image (fun k : ℕ => (k : ℂ))).card =
      p.natDegree + 1 := by
    rw [Finset.card_image_of_injective _ Nat.cast_injective, Finset.card_range]
  have hcard2 : p.roots.toFinset.card ≤ p.natDegree :=
    (Multiset.toFinset_card_le p.roots).trans (Polynomial.card_roots' p)
  have hle := Finset.card_le_card hsub
  omega

private lemma poly_eq_zero_of_eval_real (p : Polynomial ℂ) (h : ∀ x : ℝ, p.eval (x : ℂ) = 0) :
    p = 0 :=
  poly_eq_zero_of_eval_nat p fun k => by simpa using h (k : ℝ)

private lemma poly_eq_zero_of_eval_cofinite (p : Polynomial ℂ) (S : Finset ℂ)
    (h : ∀ z : ℂ, z ∉ S → p.eval z = 0) : p = 0 := by
  by_contra hp
  have hsub : ((Finset.range (p.natDegree + S.card + 1)).image (fun k : ℕ => (k : ℂ))) \ S ⊆
      p.roots.toFinset := by
    intro z hz
    rcases Finset.mem_sdiff.mp hz with ⟨hz1, hz2⟩
    rw [Multiset.mem_toFinset, Polynomial.mem_roots hp]
    exact h z hz2
  have hcard1 : ((Finset.range (p.natDegree + S.card + 1)).image (fun k : ℕ => (k : ℂ))).card =
      p.natDegree + S.card + 1 := by
    rw [Finset.card_image_of_injective _ Nat.cast_injective, Finset.card_range]
  have hcard_sdiff : p.natDegree + 1 ≤
      (((Finset.range (p.natDegree + S.card + 1)).image (fun k : ℕ => (k : ℂ))) \ S).card := by
    have hle := Finset.le_card_sdiff S ((Finset.range (p.natDegree + S.card + 1)).image (fun k : ℕ => (k : ℂ)))
    omega
  have hcard2 : p.roots.toFinset.card ≤ p.natDegree :=
    (Multiset.toFinset_card_le p.roots).trans (Polynomial.card_roots' p)
  have hle := Finset.card_le_card hsub
  omega

/-- Multivariate monomial linear independence over `ℂ` by induction on the number of variables. -/
private lemma mv_monomial_coeff_eq_zero :
    ∀ (k : ℕ) (S : Finset (Fin k → ℕ)) (c : (Fin k → ℕ) → ℂ),
      (∀ x : Fin k → ℂ, ∑ μ ∈ S, c μ * ∏ i : Fin k, (x i) ^ (μ i) = 0) →
      ∀ μ ∈ S, c μ = 0
  | 0, S, c, h, μ, hμ => by
    have huniq : ∀ ν ∈ S, ν = μ := fun ν _ => funext fun i => i.elim0
    have hS : S = {μ} := by
      ext ν; simp only [Finset.mem_singleton]
      exact ⟨huniq ν, fun h' => h' ▸ hμ⟩
    have h0 := h Fin.elim0
    rw [hS, Finset.sum_singleton] at h0
    simpa using h0
  | k + 1, S, c, h, μ, hμ => by
    let D : ℕ := S.sup (fun ν => ν 0)
    -- For fixed y : Fin k → ℂ, evaluate at Fin.cons t y and extract the coefficient of t ^ (μ 0)
    have hslice : ∀ (y : Fin k → ℂ),
        ∑ ν ∈ S.filter (fun ν => ν 0 = μ 0), c ν * ∏ j : Fin k, (y j) ^ (ν j.succ) = 0 := by
      intro y
      let P : Polynomial ℂ :=
        ∑ d ∈ Finset.range (D + 1),
          Polynomial.C (∑ ν ∈ S.filter (fun ν => ν 0 = d),
            c ν * ∏ j : Fin k, (y j) ^ (ν j.succ)) * Polynomial.X ^ d
      have hPeval : ∀ t : ℂ, P.eval t = 0 := by
        intro t
        simp only [P, Polynomial.eval_finsetSum, Polynomial.eval_mul, Polynomial.eval_C,
          Polynomial.eval_pow, Polynomial.eval_X, Finset.sum_mul]
        have hpart : ∑ d ∈ Finset.range (D + 1),
            ∑ ν ∈ S.filter (fun ν => ν 0 = d),
              c ν * (∏ j : Fin k, (y j) ^ (ν j.succ)) * t ^ d =
            ∑ ν ∈ S, c ν * ∏ i : Fin (k + 1), (Fin.cons t y i) ^ (ν i) := by
          rw [← Finset.sum_fiberwise_of_maps_to (g := fun ν : Fin (k + 1) → ℕ => ν 0)
            (t := Finset.range (D + 1)) (fun ν hν => Finset.mem_range.mpr
              (Nat.lt_succ_of_le (Finset.le_sup (f := fun ν : Fin (k + 1) → ℕ => ν 0) hν)))]
          refine Finset.sum_congr rfl fun d _ => Finset.sum_congr rfl fun ν hν => ?_
          have hν0 : ν 0 = d := (Finset.mem_filter.mp hν).2
          rw [Fin.prod_univ_succ, Fin.cons_zero]
          simp only [Fin.cons_succ, hν0]
          ring
        rw [hpart]
        exact h (Fin.cons t y)
      have hP0 : P = 0 := poly_eq_zero_of_eval_nat P fun n => hPeval (n : ℂ)
      have hμ0_lt : μ 0 ∈ Finset.range (D + 1) :=
        Finset.mem_range.mpr (Nat.lt_succ_of_le (Finset.le_sup (f := fun ν : Fin (k + 1) → ℕ => ν 0) hμ))
      have hcoeff : P.coeff (μ 0) =
          ∑ ν ∈ S.filter (fun ν => ν 0 = μ 0), c ν * ∏ j : Fin k, (y j) ^ (ν j.succ) := by
        simp only [P, Polynomial.finsetSum_coeff, Polynomial.coeff_C_mul, Polynomial.coeff_X_pow]
        rw [Finset.sum_eq_single (μ 0)]
        · simp
        · intro d _ hd; simp [Ne.symm hd]
        · intro hnm; exact absurd hμ0_lt hnm
      rw [← hcoeff, hP0, Polynomial.coeff_zero]
    -- Reduce to Fin k via tail map ν ↦ ν ∘ Fin.succ (injective on S.filter (ν 0 = μ 0))
    let S' : Finset (Fin k → ℕ) := (S.filter (fun ν => ν 0 = μ 0)).image (fun ν j => ν j.succ)
    let c' : (Fin k → ℕ) → ℂ := fun τ => c (Fin.cons (μ 0) τ)
    have hrec := mv_monomial_coeff_eq_zero k S' c' (fun y => by
      have hinj : Set.InjOn (fun (ν : Fin (k + 1) → ℕ) (j : Fin k) => ν j.succ)
          (↑(S.filter (fun ν => ν 0 = μ 0)) : Set (Fin (k + 1) → ℕ)) := by
        intro ν₁ hν₁ ν₂ hν₂ htail
        funext i
        refine Fin.cases ?_ (fun j => congrFun htail j) i
        have h1 : ν₁ 0 = μ 0 := (Finset.mem_filter.mp (Finset.mem_coe.mp hν₁)).2
        have h2 : ν₂ 0 = μ 0 := (Finset.mem_filter.mp (Finset.mem_coe.mp hν₂)).2
        exact h1.trans h2.symm
      rw [Finset.sum_image hinj]
      have heq : ∑ ν ∈ S.filter (fun ν => ν 0 = μ 0),
          c' (fun j => ν j.succ) * ∏ j : Fin k, (y j) ^ (ν j.succ) =
          ∑ ν ∈ S.filter (fun ν => ν 0 = μ 0),
            c ν * ∏ j : Fin k, (y j) ^ (ν j.succ) := by
        refine Finset.sum_congr rfl fun ν hν => ?_
        have hν0 : ν 0 = μ 0 := (Finset.mem_filter.mp hν).2
        have hcons : Fin.cons (μ 0) (fun j : Fin k => ν j.succ) = ν := by
          funext i; refine Fin.cases ?_ (fun j => rfl) i; exact hν0.symm
        simp only [c', hcons]
      rw [heq]
      exact hslice y)
    have hμ' : (fun j : Fin k => μ j.succ) ∈ S' :=
      Finset.mem_image.mpr ⟨μ, Finset.mem_filter.mpr ⟨hμ, rfl⟩, rfl⟩
    have h0 := hrec (fun j => μ j.succ) hμ'
    have hcons : Fin.cons (μ 0) (fun j : Fin k => μ j.succ) = μ := by
      funext i; refine Fin.cases rfl (fun j => rfl) i
    simpa [c', hcons] using h0

/-- Matrix-unit endomorphism `E_{α, β}` of `SingleTensorPower n m`. -/
private def elemEnd {n m : ℕ} (α β : Fin m → Fin n) :
    SingleTensorPower n m →ₗ[ℂ] SingleTensorPower n m where
  toFun T := T β • Pi.single α (1 : ℂ)
  map_add' T₁ T₂ := by ext γ; simp [add_mul]
  map_smul' c T := by ext γ; simp [mul_assoc]

private lemma elemEnd_apply {n m : ℕ} (α β : Fin m → Fin n) (T : SingleTensorPower n m)
    (γ : Fin m → Fin n) :
    elemEnd α β T γ = T β * (Pi.single α (1 : ℂ) : SingleTensorPower n m) γ := rfl

private lemma end_decomp_elemEnd {n m : ℕ}
    (T : SingleTensorPower n m →ₗ[ℂ] SingleTensorPower n m) :
    T = ∑ α : Fin m → Fin n, ∑ β : Fin m → Fin n, (T (Pi.single β 1) α) • elemEnd α β := by
  apply LinearMap.ext; intro u; ext γ
  have hu : u = ∑ β : Fin m → Fin n, u β • Pi.single β (1 : ℂ) := by
    ext δ; simp [Pi.single_apply]
  conv_lhs => rw [hu, map_sum]
  simp only [LinearMap.sum_apply, Finset.sum_apply, LinearMap.smul_apply, Pi.smul_apply,
    smul_eq_mul, map_smul]
  conv_rhs =>
    rw [Finset.sum_eq_single γ
      (fun α _ hαγ => Finset.sum_eq_zero fun β _ => by
        simp [elemEnd_apply, Pi.single_eq_of_ne (Ne.symm hαγ)])
      (fun h => absurd (Finset.mem_univ γ) h)]
  refine Finset.sum_congr rfl fun β _ => ?_
  simp [elemEnd_apply, mul_comm]

/-- Separating functional on `End_ℂ(SingleTensorPower n m)` for a submodule `U`. -/
private lemma exists_functional_vanishing_on {n m : ℕ}
    (U : Submodule ℂ (SingleTensorPower n m →ₗ[ℂ] SingleTensorPower n m))
    (T : SingleTensorPower n m →ₗ[ℂ] SingleTensorPower n m) (hT : T ∉ U) :
    ∃ L : (SingleTensorPower n m →ₗ[ℂ] SingleTensorPower n m) →ₗ[ℂ] ℂ,
      (∀ X ∈ U, L X = 0) ∧ L T ≠ 0 := by
  classical
  obtain ⟨Q, hQ⟩ := Submodule.exists_isCompl U
  let q := Submodule.projectionOnto Q U hQ.symm
  have hqT : q T ≠ 0 := by
    intro h0
    have hmem : T ∈ U := by
      have hsup : T ∈ U ⊔ Q := hQ.codisjoint.eq_top ▸ Submodule.mem_top
      rcases Submodule.mem_sup.mp hsup with ⟨u, hu, v, hv, rfl⟩
      have hqv : q v = ⟨v, hv⟩ := Submodule.projectionOnto_apply_left hQ.symm ⟨v, hv⟩
      have hqu : q u = 0 := Submodule.projectionOnto_apply_right hQ.symm ⟨u, hu⟩
      have hv0 : v = 0 := by
        have h1 : q (u + v) = ⟨v, hv⟩ := by rw [map_add, hqu, hqv, zero_add]
        rw [h0] at h1
        exact (congrArg Subtype.val h1).symm
      simpa [hv0] using hu
    exact hT hmem
  have hne : (q T : SingleTensorPower n m →ₗ[ℂ] SingleTensorPower n m) ≠ 0 :=
    fun h => hqT (Subtype.ext h)
  have ⟨u, α, huα⟩ : ∃ u α, (q T : SingleTensorPower n m →ₗ[ℂ] SingleTensorPower n m) u α ≠ 0 := by
    by_contra h; push Not at h
    apply hne; apply LinearMap.ext; intro u; ext α; exact h u α
  let L : (SingleTensorPower n m →ₗ[ℂ] SingleTensorPower n m) →ₗ[ℂ] ℂ :=
    { toFun := fun X => (q X : SingleTensorPower n m →ₗ[ℂ] SingleTensorPower n m) u α
      map_add' := fun X Y => by simp
      map_smul' := fun c X => by simp }
  refine ⟨L, ?_, huα⟩
  intro X hX
  have hqX : q X = 0 := Submodule.projectionOnto_apply_right hQ.symm ⟨X, hX⟩
  simp [L, hqX]

/-- Polarization: every `S_m`-equivariant endomorphism of `(ℂ^n)^{⊗ m}` lies in the linear span of
`{ A^{⊗ m} | A ∈ M_n(ℂ) }`. -/
private lemma mem_span_matTensor_of_comm_perm (n m : ℕ)
    (T : SingleTensorPower n m →ₗ[ℂ] SingleTensorPower n m)
    (hcomm : ∀ σ : Equiv.Perm (Fin m), T.comp (permSingle n m σ) = (permSingle n m σ).comp T) :
    T ∈ Submodule.span ℂ (Set.range (matTensor n m)) := by
  classical
  by_contra hT
  obtain ⟨L, hL_span, hLT⟩ := exists_functional_vanishing_on _ T hT
  let c : (Fin m → Fin n) → (Fin m → Fin n) → ℂ := fun α β => L (elemEnd α β)
  have hL_eval : ∀ X : SingleTensorPower n m →ₗ[ℂ] SingleTensorPower n m,
      L X = ∑ α : Fin m → Fin n, ∑ β : Fin m → Fin n, c α β * X (Pi.single β 1) α := by
    intro X
    conv_lhs => rw [end_decomp_elemEnd X]
    simp only [map_sum, map_smul, smul_eq_mul, c]
    refine Finset.sum_congr rfl fun α _ => Finset.sum_congr rfl fun β _ => mul_comm _ _
  -- Pair multiplicity in Fin (n * n) via finProdFinEquiv
  let e := finProdFinEquiv (m := n) (n := n)
  let pairCount : (Fin m → Fin n) × (Fin m → Fin n) → (Fin (n * n) → ℕ) :=
    fun p => tupleCount (fun k => e (p.1 k, p.2 k))
  let S : Finset (Fin (n * n) → ℕ) := Finset.univ.image pairCount
  let coef : (Fin (n * n) → ℕ) → ℂ :=
    fun μ => ∑ p ∈ Finset.univ.filter (fun p => pairCount p = μ), c p.1 p.2
  have hcoef_zero : ∀ μ ∈ S, coef μ = 0 := by
    refine mv_monomial_coeff_eq_zero (n * n) S coef fun x => ?_
    let A : Matrix (Fin n) (Fin n) ℂ := fun r s => x (e (r, s))
    have hLA : L (matTensor n m A) = 0 :=
      hL_span _ (Submodule.subset_span ⟨A, rfl⟩)
    have hmat_entry : ∀ α β : Fin m → Fin n,
        matTensor n m A (Pi.single β 1) α =
          ∏ q : Fin (n * n), (x q) ^ (pairCount (α, β) q) := by
      intro α β
      rw [matTensor_apply, Finset.sum_eq_single β]
      · simp only [Pi.single_eq_same, mul_one, A]
        have hfib := Finset.prod_fiberwise_of_maps_to
          (s := (Finset.univ : Finset (Fin m)))
          (t := (Finset.univ : Finset (Fin (n * n))))
          (g := fun k => e (α k, β k))
          (f := fun k => x (e (α k, β k)))
          (fun _ _ => Finset.mem_univ _)
        rw [← hfib]
        refine Finset.prod_congr rfl fun q _ => ?_
        calc
          ∏ k ∈ Finset.univ.filter (fun k => e (α k, β k) = q), x (e (α k, β k))
              = ∏ k ∈ Finset.univ.filter (fun k => e (α k, β k) = q), x q :=
                Finset.prod_congr rfl fun k hk => by rw [(Finset.mem_filter.mp hk).2]
          _ = (x q) ^ (pairCount (α, β) q) := by
                rw [Finset.prod_const]; rfl
      · intro γ _ hγβ; simp [Pi.single_eq_of_ne hγβ]
      · intro h; exact absurd (Finset.mem_univ β) h
    have hsum : ∑ μ ∈ S, coef μ * ∏ q : Fin (n * n), (x q) ^ (μ q) = L (matTensor n m A) := by
      rw [hL_eval, ← Fintype.sum_prod_type']
      simp_rw [hmat_entry]
      rw [← Finset.sum_fiberwise_of_maps_to (g := pairCount) (t := S)
        (fun p _ => Finset.mem_image.mpr ⟨p, Finset.mem_univ p, rfl⟩)]
      refine Finset.sum_congr rfl fun μ _ => ?_
      simp only [coef, Finset.sum_mul]
      refine Finset.sum_congr rfl fun p hp => ?_
      rw [(Finset.mem_filter.mp hp).2]
    rw [hsum, hLA]
  -- T_{α, β} depends only on pairCount (α, β)
  have hT_inv : ∀ p₁ p₂ : (Fin m → Fin n) × (Fin m → Fin n),
      pairCount p₁ = pairCount p₂ →
      T (Pi.single p₁.2 1) p₁.1 = T (Pi.single p₂.2 1) p₂.1 := by
    intro p₁ p₂ heq
    obtain ⟨σ, hσ⟩ := exists_perm_of_tupleCount_eq (fun k => e (p₁.1 k, p₁.2 k))
      (fun k => e (p₂.1 k, p₂.2 k)) heq
    have hα : ∀ k, p₂.1 k = p₁.1 (σ k) := fun k =>
      (congrArg Prod.fst (e.injective (hσ k))).symm
    have hβ : ∀ k, p₂.2 k = p₁.2 (σ k) := fun k =>
      (congrArg Prod.snd (e.injective (hσ k))).symm
    have hα_inv : (fun k => p₂.1 (σ⁻¹ k)) = p₁.1 := by
      funext k; rw [hα (σ⁻¹ k)]; simp
    have hβ_inv : (fun k => p₂.2 (σ⁻¹ k)) = p₁.2 := by
      funext k; rw [hβ (σ⁻¹ k)]; simp
    have hperm_single : permSingle n m σ⁻¹ (Pi.single p₁.2 (1 : ℂ)) = Pi.single p₂.2 (1 : ℂ) := by
      ext γ
      rw [permSingle_apply]
      by_cases hγ : γ = p₂.2
      · subst hγ; rw [hβ_inv, Pi.single_eq_same, Pi.single_eq_same]
      · have hne : (fun k => γ (σ⁻¹ k)) ≠ p₁.2 := by
          intro h; apply hγ; funext k
          have := congrFun h (σ k)
          simpa [hβ k] using this
        rw [Pi.single_eq_of_ne hne, Pi.single_eq_of_ne hγ]
    have h1 := congrArg (fun F => F (Pi.single p₁.2 1) p₂.1) (hcomm σ⁻¹)
    simp only [LinearMap.comp_apply, permSingle_apply, hα_inv, hperm_single] at h1
    exact h1.symm
  -- Evaluate L T = 0, contradicting hLT
  have hLT0 : L T = 0 := by
    rw [hL_eval, ← Fintype.sum_prod_type']
    rw [← Finset.sum_fiberwise_of_maps_to (g := pairCount) (t := S)
      (fun p _ => Finset.mem_image.mpr ⟨p, Finset.mem_univ p, rfl⟩)]
    refine Finset.sum_eq_zero fun μ hμ => ?_
    rcases Finset.mem_image.mp hμ with ⟨p₀, _, rfl⟩
    have hconst : ∑ p ∈ Finset.univ.filter (fun p => pairCount p = pairCount p₀),
        c p.1 p.2 * T (Pi.single p.2 1) p.1 =
        coef (pairCount p₀) * T (Pi.single p₀.2 1) p₀.1 := by
      simp only [coef, Finset.sum_mul]
      refine Finset.sum_congr rfl fun p hp => ?_
      rw [hT_inv p p₀ (Finset.mem_filter.mp hp).2]
    rw [hconst, hcoef_zero _ hμ, zero_mul]
  exact hLT hLT0

/-- Elementary transvection matrix `I + z E_{i, j}` (`i ≠ j`). -/
private def transvection {n : ℕ} (i j : Fin n) (z : ℂ) : Matrix (Fin n) (Fin n) ℂ :=
  fun r c => (1 : Matrix (Fin n) (Fin n) ℂ) r c + if r = i ∧ c = j then z else 0

private lemma transvection_mul_cancel {n : ℕ} {i j : Fin n} (hij : i ≠ j) (z : ℂ) :
    transvection i j z * transvection i j (-z) = 1 := by
  ext r c
  rw [Matrix.mul_apply]
  simp only [transvection, Matrix.one_apply]
  have hsum : ∑ k : Fin n,
      ((if r = k then (1 : ℂ) else 0) + if r = i ∧ k = j then z else 0) *
        ((if k = c then (1 : ℂ) else 0) + if k = i ∧ c = j then -z else 0) =
      (if r = c then (1 : ℂ) else 0) +
        (if r = i ∧ c = j then -z else 0) +
        (if r = i ∧ c = j then z else 0) := by
    simp only [add_mul, mul_add, Finset.sum_add_distrib]
    have h1 : ∑ k : Fin n, (if r = k then (1 : ℂ) else 0) * (if k = c then 1 else 0) =
        if r = c then 1 else 0 := by
      rw [Finset.sum_eq_single r]
      · simp
      · intro k _ hkr; simp [Ne.symm hkr]
      · intro h; exact absurd (Finset.mem_univ r) h
    have h2 : ∑ k : Fin n, (if r = k then (1 : ℂ) else 0) * (if k = i ∧ c = j then -z else 0) =
        if r = i ∧ c = j then -z else 0 := by
      rw [Finset.sum_eq_single r]
      · simp
      · intro k _ hkr; simp [Ne.symm hkr]
      · intro h; exact absurd (Finset.mem_univ r) h
    have h3 : ∑ k : Fin n, (if r = i ∧ k = j then z else 0) * (if k = c then (1 : ℂ) else 0) =
        if r = i ∧ c = j then z else 0 := by
      rw [Finset.sum_eq_single c]
      · simp
      · intro k _ hkc; simp [hkc]
      · intro h; exact absurd (Finset.mem_univ c) h
    have h4 : ∑ k : Fin n, (if r = i ∧ k = j then z else 0) * (if k = i ∧ c = j then -z else 0) = 0 := by
      refine Finset.sum_eq_zero fun k _ => ?_
      by_cases hkj : k = j
      · subst hkj; simp [hij.symm]
      · simp [hkj]
    rw [h1, h2, h3, h4, add_zero]
    ring
  rw [hsum]
  by_cases h : r = i ∧ c = j <;> simp [h]

private lemma transvection_det {n : ℕ} {i j : Fin n} (hij : i ≠ j) (z : ℂ) :
    (transvection i j z).det = 1 := by
  -- Use Matrix.det_apply: only σ = 1 has nonzero product
  rw [Matrix.det_apply]
  rw [Finset.sum_eq_single (1 : Equiv.Perm (Fin n))]
  · simp only [Equiv.Perm.sign_one, one_smul, Equiv.Perm.coe_one, id_eq]
    refine Finset.prod_eq_one fun r _ => ?_
    simp only [transvection, Matrix.one_apply, ↓reduceIte]
    by_cases hri : r = i
    · subst r; simp [hij]
    · simp [hri]
  · intro σ _ hσ
    -- Every σ ≠ 1 has a cycle; either some k has (σ k, k) ∉ diag ∪ {(i, j)}, or σ = swap i j which has (j, i) ∉ diag ∪ {(i, j)}
    have hzero : ∏ k : Fin n, transvection i j z (σ k) k = 0 := by
      by_contra hne
      have hall : ∀ k : Fin n, σ k = k ∨ (σ k = i ∧ k = j) := by
        intro k
        have hk : transvection i j z (σ k) k ≠ 0 := fun h0 =>
          hne (Finset.prod_eq_zero (Finset.mem_univ k) h0)
        by_contra h
        push Not at h
        apply hk
        simp only [transvection, Matrix.one_apply, h.1, ↓reduceIte, zero_add]
        rw [if_neg (fun h' => h.2 h'.1 h'.2)]
      apply hσ
      refine Equiv.ext fun k => ?_
      rcases hall k with hk | ⟨hki, hkj⟩
      · exact hk
      · subst hkj
        -- Then σ j = i, so σ i ≠ i (since σ is injective and j ≠ i), hence hall i gives i = j, contradiction!
        rcases hall i with hi | ⟨_, hij'⟩
        · exact absurd (σ.injective (hki.trans hi.symm)) hij.symm
        · exact absurd hij' hij
    rw [hzero, smul_zero]
  · intro h; exact absurd (Finset.mem_univ 1) h

/-- Diagonal matrix with `c` at `(i, i)`, `c⁻¹` at `(j, j)`, and `1` elsewhere (`i ≠ j`). -/
private noncomputable def diag2 {n : ℕ} (i j : Fin n) (c : ℂ) : Matrix (Fin n) (Fin n) ℂ :=
  Matrix.diagonal fun r => if r = i then c else if r = j then c⁻¹ else 1

private lemma diag2_eq_prod_transvections {n : ℕ} {i j : Fin n} (hij : i ≠ j) {c : ℂ} (hc : c ≠ 0) :
    diag2 i j c =
      transvection i j (c - 1) * transvection j i 1 *
        transvection i j (c⁻¹ - 1) * transvection j i (-c) := by
  have hmul : ∀ (A : Matrix (Fin n) (Fin n) ℂ) (a b : Fin n) (z : ℂ) (r s : Fin n),
      (A * transvection a b z) r s = A r s + if s = b then A r a * z else 0 := by
    intro A a b z r s
    rw [Matrix.mul_apply]
    simp only [transvection, Matrix.one_apply, mul_add, Finset.sum_add_distrib]
    congr 1
    · rw [Finset.sum_eq_single s]
      · simp
      · intro k _ hks; simp [hks]
      · intro h; exact absurd (Finset.mem_univ s) h
    · by_cases hsb : s = b
      · subst hsb
        rw [Finset.sum_eq_single a]
        · simp
        · intro k _ hka; simp [hka]
        · intro h; exact absurd (Finset.mem_univ a) h
      · simp only [hsb, and_false, ↓reduceIte, mul_zero, Finset.sum_const_zero]
  ext r s
  simp only [hmul, diag2, Matrix.diagonal_apply, transvection, Matrix.one_apply]
  by_cases hri : r = i
  · by_cases hsi : s = i
    · simp only [hri, hsi, hij, hij.symm, ↓reduceIte, and_self, and_false]; field_simp [hc]; ring
    · by_cases hsj : s = j
      · simp only [hri, hsj, hij, hij.symm, ↓reduceIte, and_self, and_false]; field_simp [hc]; ring
      · simp only [hri, hsi, hsj, ↓reduceIte, and_false, add_zero]
        rw [if_neg (Ne.symm hsi), if_neg (Ne.symm hsi)]
  · by_cases hrj : r = j
    · by_cases hsi : s = i
      · simp only [hrj, hsi, hij, hij.symm, ↓reduceIte, and_self, false_and]; field_simp [hc]; ring
      · by_cases hsj : s = j
        · simp only [hrj, hsj, hij, hij.symm, ↓reduceIte, and_self, false_and]; ring
        · simp only [hrj, hsi, hsj, hij.symm, ↓reduceIte, and_false, add_zero]
          rw [if_neg (Ne.symm hsj), if_neg (Ne.symm hsj)]
    · by_cases hrs : r = s
      · subst hrs; simp [hri, hrj]
      · simp [hri, hrj, hrs]

private lemma diag2_det {n : ℕ} {i j : Fin n} (hij : i ≠ j) {c : ℂ} (hc : c ≠ 0) :
    (diag2 i j c).det = 1 := by
  rw [diag2_eq_prod_transvections hij hc, Matrix.det_mul, Matrix.det_mul, Matrix.det_mul,
    transvection_det hij, transvection_det hij.symm, transvection_det hij, transvection_det hij.symm]
  ring

/-- Embed a `2 × 2` matrix `M` in coordinates `(i, j)` with scalar `R` on remaining diagonal entries. -/
private def embed2 {n : ℕ} (i j : Fin n) (M : Matrix (Fin 2) (Fin 2) ℂ) (R : ℂ) :
    Matrix (Fin n) (Fin n) ℂ :=
  fun r c =>
    if r = i ∧ c = i then M 0 0
    else if r = i ∧ c = j then M 0 1
    else if r = j ∧ c = i then M 1 0
    else if r = j ∧ c = j then M 1 1
    else if r = c then R
    else 0

/-- Stereographic `S³` slice (`x = 0`) in `2 × 2` unnormalized form. -/
private def stereoMat (y w : ℂ) : Matrix (Fin 2) (Fin 2) ℂ :=
  ![![1 - y ^ 2 - w ^ 2, 2 * y + 2 * Complex.I * w],
    ![-2 * y + 2 * Complex.I * w, 1 - y ^ 2 - w ^ 2]]

/-- For real `(y, w)`, `(1 + y² + w²)⁻¹ • embed2 i j (stereoMat y w) (1 + y² + w²)` lies in `SU n`. -/
private noncomputable def stereoSU {n : ℕ} (i j : Fin n) (hij : i ≠ j) (y w : ℝ) : SU n := by
  let R : ℂ := 1 + (y : ℂ) ^ 2 + (w : ℂ) ^ 2
  have hR_pos : (0 : ℝ) < 1 + y ^ 2 + w ^ 2 := by positivity
  have hR_ne : R ≠ 0 := by
    have hcast : R = ((1 + y ^ 2 + w ^ 2 : ℝ) : ℂ) := by push_cast; rfl
    rw [hcast]
    exact Complex.ofReal_ne_zero.mpr (ne_of_gt hR_pos)
  let A : Matrix (Fin n) (Fin n) ℂ := R⁻¹ • embed2 i j (stereoMat y w) R
  have hstarR : star R = R := by
    have hcast : R = ((1 + y ^ 2 + w ^ 2 : ℝ) : ℂ) := by push_cast; rfl
    rw [hcast, Complex.star_def, Complex.conj_ofReal]
  have hA_unitary : A ∈ Matrix.unitaryGroup (Fin n) ℂ := by
    rw [Matrix.mem_unitaryGroup_iff']
    ext r c
    rw [Matrix.mul_apply, Matrix.one_apply]
    simp only [Matrix.star_eq_conjTranspose, Matrix.conjTranspose_apply]
    have hentry : ∀ k : Fin n, star (A k r) * A k c =
        R⁻¹ * R⁻¹ * (star (embed2 i j (stereoMat y w) R k r) * embed2 i j (stereoMat y w) R k c) := by
      intro k
      simp only [A, Matrix.smul_apply, smul_eq_mul, star_mul, star_inv₀, hstarR]
      ring
    simp_rw [hentry, ← Finset.mul_sum]
    have hsq : (1 - (y : ℂ) ^ 2 - (w : ℂ) ^ 2) ^ 2 +
        (2 * (y : ℂ) + 2 * Complex.I * (w : ℂ)) * (2 * (y : ℂ) - 2 * Complex.I * (w : ℂ)) = R ^ 2 := by
      simp only [R]; ring_nf; rw [Complex.I_sq]; ring
    have hsq' : (1 - (y : ℂ) ^ 2 - (w : ℂ) ^ 2) ^ 2 +
        (-2 * (y : ℂ) + 2 * Complex.I * (w : ℂ)) * (-2 * (y : ℂ) - 2 * Complex.I * (w : ℂ)) = R ^ 2 := by
      simp only [R]; ring_nf; rw [Complex.I_sq]; ring
    have hconj1 : star (1 - (y : ℂ) ^ 2 - (w : ℂ) ^ 2) = 1 - (y : ℂ) ^ 2 - (w : ℂ) ^ 2 := by
      simp
    have hconj2 : star (2 * (y : ℂ) + 2 * Complex.I * (w : ℂ)) = 2 * (y : ℂ) - 2 * Complex.I * (w : ℂ) := by
      simp; ring
    have hconj3 : star (-2 * (y : ℂ) + 2 * Complex.I * (w : ℂ)) = -2 * (y : ℂ) - 2 * Complex.I * (w : ℂ) := by
      simp; ring
    by_cases hri : r = i
    · subst r
      have hsum2 : ∑ k : Fin n,
          star (embed2 i j (stereoMat y w) R k i) * embed2 i j (stereoMat y w) R k c =
          star (embed2 i j (stereoMat y w) R i i) * embed2 i j (stereoMat y w) R i c +
          star (embed2 i j (stereoMat y w) R j i) * embed2 i j (stereoMat y w) R j c := by
        rw [← Finset.add_sum_erase _ _ (Finset.mem_univ i)]
        rw [← Finset.add_sum_erase _ _ (Finset.mem_erase.mpr ⟨hij.symm, Finset.mem_univ j⟩)]
        have hrest : ∑ k ∈ (Finset.univ.erase i).erase j,
            star (embed2 i j (stereoMat y w) R k i) * embed2 i j (stereoMat y w) R k c = 0 := by
          refine Finset.sum_eq_zero fun k hk => ?_
          have hkj : k ≠ j := (Finset.mem_erase.mp hk).1
          have hki : k ≠ i := (Finset.mem_erase.mp (Finset.mem_erase.mp hk).2).1
          simp [embed2, hki, hkj]
        rw [hrest, add_zero]
      rw [hsum2]
      by_cases hci : c = i
      · subst hci
        simp only [embed2, stereoMat, hij, hij.symm, ↓reduceIte, and_self, false_and,
          Matrix.cons_val_zero, Matrix.cons_val_one, hconj1, hconj3]
        have : (1 - (y : ℂ) ^ 2 - (w : ℂ) ^ 2) * (1 - (y : ℂ) ^ 2 - (w : ℂ) ^ 2) +
            (-2 * (y : ℂ) - 2 * Complex.I * (w : ℂ)) * (-2 * (y : ℂ) + 2 * Complex.I * (w : ℂ)) = R ^ 2 := by
          linear_combination hsq'
        rw [this]; field_simp [hR_ne]
      · by_cases hcj : c = j
        · subst hcj
          simp only [embed2, stereoMat, hij, hij.symm, ↓reduceIte, and_self, and_false, false_and,
            Matrix.cons_val_zero, Matrix.cons_val_one, hconj1, hconj3]
          ring
        · simp [embed2, hij, hij.symm, hci, hcj, Ne.symm hci, Ne.symm hcj]
    · by_cases hrj : r = j
      · subst r
        have hsum2 : ∑ k : Fin n,
            star (embed2 i j (stereoMat y w) R k j) * embed2 i j (stereoMat y w) R k c =
            star (embed2 i j (stereoMat y w) R i j) * embed2 i j (stereoMat y w) R i c +
            star (embed2 i j (stereoMat y w) R j j) * embed2 i j (stereoMat y w) R j c := by
          rw [← Finset.add_sum_erase _ _ (Finset.mem_univ i)]
          rw [← Finset.add_sum_erase _ _ (Finset.mem_erase.mpr ⟨hij.symm, Finset.mem_univ j⟩)]
          have hrest : ∑ k ∈ (Finset.univ.erase i).erase j,
              star (embed2 i j (stereoMat y w) R k j) * embed2 i j (stereoMat y w) R k c = 0 := by
            refine Finset.sum_eq_zero fun k hk => ?_
            have hkj : k ≠ j := (Finset.mem_erase.mp hk).1
            have hki : k ≠ i := (Finset.mem_erase.mp (Finset.mem_erase.mp hk).2).1
            simp [embed2, hki, hkj]
          rw [hrest, add_zero]
        rw [hsum2]
        by_cases hci : c = i
        · subst hci
          simp only [embed2, stereoMat, hij, hij.symm, ↓reduceIte, and_self, and_false, false_and,
            Matrix.cons_val_zero, Matrix.cons_val_one, hconj1, hconj2]
          ring
        · by_cases hcj : c = j
          · subst hcj
            simp only [embed2, stereoMat, hij.symm, ↓reduceIte, and_self, and_false, false_and,
              Matrix.cons_val_zero, Matrix.cons_val_one, hconj1, hconj2]
            have : (2 * (y : ℂ) - 2 * Complex.I * (w : ℂ)) * (2 * (y : ℂ) + 2 * Complex.I * (w : ℂ)) +
                (1 - (y : ℂ) ^ 2 - (w : ℂ) ^ 2) * (1 - (y : ℂ) ^ 2 - (w : ℂ) ^ 2) = R ^ 2 := by
              linear_combination hsq
            rw [this]; field_simp [hR_ne]
          · simp [embed2, hij, hij.symm, hci, hcj, Ne.symm hci, Ne.symm hcj]
      · rw [Finset.sum_eq_single r]
        · by_cases hrc : r = c
          · subst hrc; simp only [embed2, hri, hrj, ↓reduceIte, false_and, hstarR]
            field_simp [hR_ne]
          · simp [embed2, hri, hrj, hrc]
        · intro k _ hkr; simp [embed2, hri, hrj, hkr]
        · intro h; exact absurd (Finset.mem_univ r) h
  have hA_det : A.det = 1 := by
    rw [Matrix.det_apply]
    have hsupp : ∀ σ : Equiv.Perm (Fin n),
        σ ≠ 1 → σ ≠ Equiv.swap i j → ∏ k : Fin n, A (σ k) k = 0 := by
      intro σ h1 hswap
      by_contra hne
      have hall : ∀ k : Fin n, (k ≠ i ∧ k ≠ j → σ k = k) ∧ (σ k = i ∨ σ k = j ∨ σ k = k) := by
        intro k
        have hk : A (σ k) k ≠ 0 := fun h0 => hne (Finset.prod_eq_zero (Finset.mem_univ k) h0)
        constructor
        · intro ⟨hki, hkj⟩
          by_contra hsk
          apply hk
          simp [A, embed2, hki, hkj, hsk]
        · by_contra h; push Not at h
          apply hk
          simp [A, embed2, h.1, h.2.1, h.2.2]
      have hfix : ∀ k : Fin n, k ≠ i → k ≠ j → σ k = k := fun k hi hj => (hall k).1 ⟨hi, hj⟩
      rcases (hall i).2 with hsi | hsi | hsi
      · -- σ i = i, so σ j must be j
        have hsj : σ j = j := by
          rcases (hall j).2 with h | h | h
          · exact absurd (σ.injective (h.trans hsi.symm)) hij.symm
          · exact h
          · exact h
        apply h1; refine Equiv.ext fun k => ?_
        by_cases hki : k = i
        · subst hki; exact hsi
        · by_cases hkj : k = j
          · subst hkj; exact hsj
          · exact hfix k hki hkj
      · -- σ i = j, so σ j must be i
        have hsj : σ j = i := by
          rcases (hall j).2 with h | h | h
          · exact h
          · exact absurd (σ.injective (h.trans hsi.symm)) hij.symm
          · exact absurd (σ.injective (h.trans hsi.symm)) hij.symm
        apply hswap; refine Equiv.ext fun k => ?_
        by_cases hki : k = i
        · subst hki; simp [hsi]
        · by_cases hkj : k = j
          · subst hkj; simp [hsj]
          · simp [Equiv.swap_apply_of_ne_of_ne hki hkj, hfix k hki hkj]
      · have hsj : σ j = j := by
          rcases (hall j).2 with h | h | h
          · exact absurd (σ.injective (h.trans hsi.symm)) hij.symm
          · exact h
          · exact h
        apply h1; refine Equiv.ext fun k => ?_
        by_cases hki : k = i
        · subst hki; exact hsi
        · by_cases hkj : k = j
          · subst hkj; exact hsj
          · exact hfix k hki hkj
    have hne_swap : (1 : Equiv.Perm (Fin n)) ≠ Equiv.swap i j := by
      intro h
      have := congrArg (fun σ : Equiv.Perm (Fin n) => σ i) h
      simp [hij] at this
    rw [← Finset.sum_subset (Finset.subset_univ ({1, Equiv.swap i j} : Finset (Equiv.Perm (Fin n))))
      (fun σ _ hnm => by
        simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hnm
        rw [hsupp σ hnm.1 hnm.2, smul_zero])]
    rw [Finset.sum_pair hne_swap]
    have hprod1 : ∏ k : Fin n, A k k = R⁻¹ ^ 2 * (1 - (y : ℂ) ^ 2 - (w : ℂ) ^ 2) ^ 2 := by
      rw [← Finset.mul_prod_erase _ _ (Finset.mem_univ i)]
      rw [← Finset.mul_prod_erase _ _ (Finset.mem_erase.mpr ⟨hij.symm, Finset.mem_univ j⟩)]
      have hrest : ∏ k ∈ (Finset.univ.erase i).erase j, A k k = 1 := by
        refine Finset.prod_eq_one fun k hk => ?_
        have hkj : k ≠ j := (Finset.mem_erase.mp hk).1
        have hki : k ≠ i := (Finset.mem_erase.mp (Finset.mem_erase.mp hk).2).1
        simp only [A, Matrix.smul_apply, smul_eq_mul, embed2, hki, hkj, ↓reduceIte, false_and]
        exact inv_mul_cancel₀ hR_ne
      rw [hrest, mul_one]
      simp only [A, Matrix.smul_apply, smul_eq_mul, embed2, stereoMat, hij.symm, ↓reduceIte,
        and_self, and_false, false_and, Matrix.cons_val_zero, Matrix.cons_val_one]
      ring
    have hprod2 : ∏ k : Fin n, A (Equiv.swap i j k) k =
        R⁻¹ ^ 2 * ((2 * (y : ℂ) + 2 * Complex.I * (w : ℂ)) * (-2 * (y : ℂ) + 2 * Complex.I * (w : ℂ))) := by
      rw [← Finset.mul_prod_erase _ _ (Finset.mem_univ i)]
      rw [← Finset.mul_prod_erase _ _ (Finset.mem_erase.mpr ⟨hij.symm, Finset.mem_univ j⟩)]
      have hrest : ∏ k ∈ (Finset.univ.erase i).erase j, A (Equiv.swap i j k) k = 1 := by
        refine Finset.prod_eq_one fun k hk => ?_
        have hkj : k ≠ j := (Finset.mem_erase.mp hk).1
        have hki : k ≠ i := (Finset.mem_erase.mp (Finset.mem_erase.mp hk).2).1
        rw [Equiv.swap_apply_of_ne_of_ne hki hkj]
        simp only [A, Matrix.smul_apply, smul_eq_mul, embed2, hki, hkj, ↓reduceIte, false_and]
        exact inv_mul_cancel₀ hR_ne
      rw [hrest, mul_one]
      simp only [Equiv.swap_apply_left, Equiv.swap_apply_right, A, Matrix.smul_apply, smul_eq_mul,
        embed2, stereoMat, hij, hij.symm, ↓reduceIte, and_self, and_false, false_and,
        Matrix.cons_val_zero, Matrix.cons_val_one]
      ring
    simp only [Equiv.Perm.sign_one, one_smul, Equiv.Perm.coe_one, id_eq,
      Equiv.Perm.sign_swap hij, Units.neg_smul, hprod1, hprod2]
    have hnum : (1 - (y : ℂ) ^ 2 - (w : ℂ) ^ 2) ^ 2 -
        (2 * (y : ℂ) + 2 * Complex.I * (w : ℂ)) * (-2 * (y : ℂ) + 2 * Complex.I * (w : ℂ)) = R ^ 2 := by
      simp only [R]; ring_nf; rw [Complex.I_sq]; ring
    calc
      R⁻¹ ^ 2 * (1 - (y : ℂ) ^ 2 - (w : ℂ) ^ 2) ^ 2 +
          -(R⁻¹ ^ 2 * ((2 * (y : ℂ) + 2 * Complex.I * (w : ℂ)) * (-2 * (y : ℂ) + 2 * Complex.I * (w : ℂ))))
          = R⁻¹ ^ 2 * ((1 - (y : ℂ) ^ 2 - (w : ℂ) ^ 2) ^ 2 -
              (2 * (y : ℂ) + 2 * Complex.I * (w : ℂ)) * (-2 * (y : ℂ) + 2 * Complex.I * (w : ℂ))) := by ring
      _ = R⁻¹ ^ 2 * R ^ 2 := by rw [hnum]
      _ = 1 := by field_simp [hR_ne]
  exact ⟨⟨A, hA_unitary⟩, hA_det⟩

/-- Helper: a linear functional applied to `matTensor n m (M(t))` where each entry of `M(t)` is a
polynomial in `t` is the evaluation of a `Polynomial ℂ`. -/
private lemma exists_poly_of_matTensor {n m : ℕ}
    (L : (SingleTensorPower n m →ₗ[ℂ] SingleTensorPower n m) →ₗ[ℂ] ℂ)
    (P : Fin n → Fin n → Polynomial ℂ) :
    ∃ Q : Polynomial ℂ, ∀ t : ℂ,
      Q.eval t = L (matTensor n m (Matrix.of fun r c => (P r c).eval t)) := by
  let Q : Polynomial ℂ :=
    ∑ α : Fin m → Fin n, ∑ β : Fin m → Fin n,
      Polynomial.C (L (elemEnd α β)) * ∏ k : Fin m, P (α k) (β k)
  refine ⟨Q, fun t => ?_⟩
  let M : Matrix (Fin n) (Fin n) ℂ := Matrix.of fun r c => (P r c).eval t
  have hL : L (matTensor n m M) =
      ∑ α : Fin m → Fin n, ∑ β : Fin m → Fin n,
        L (elemEnd α β) * ∏ k : Fin m, (P (α k) (β k)).eval t := by
    conv_lhs => rw [end_decomp_elemEnd (matTensor n m M)]
    simp only [map_sum, map_smul, smul_eq_mul]
    refine Finset.sum_congr rfl fun α _ => Finset.sum_congr rfl fun β _ => ?_
    rw [matTensor_apply, Finset.sum_eq_single β]
    · simp [M, mul_comm]
    · intro γ _ hγβ; simp [Pi.single_eq_of_ne hγβ]
    · intro h; exact absurd (Finset.mem_univ β) h
  rw [hL]
  simp only [Q, Polynomial.eval_finsetSum, Polynomial.eval_mul, Polynomial.eval_C,
    Polynomial.eval_prod]

/-- Every transvection `I + z E_{i, j}` has `matTensor n m (transvection i j z) ∈ span(SU n)`. -/
private lemma matTensor_transvection_mem_spanSU (n m : ℕ) {i j : Fin n} (hij : i ≠ j) (z : ℂ) :
    matTensor n m (transvection i j z) ∈ Submodule.span ℂ (Set.range (singleTensorRep n m)) := by
  by_contra hmem
  obtain ⟨L, hL_span, hLz⟩ := exists_functional_vanishing_on _ _ hmem
  -- Step 1: L(matTensor (embed2 i j (stereoMat y w) (1 + y² + w²))) = 0 for all real y, w
  have hreal : ∀ (y w : ℝ),
      L (matTensor n m (embed2 i j (stereoMat y w) (1 + (y : ℂ) ^ 2 + (w : ℂ) ^ 2))) = 0 := by
    intro y w
    let R : ℂ := 1 + (y : ℂ) ^ 2 + (w : ℂ) ^ 2
    have hR_ne : R ≠ 0 := by
      have hcast : R = ((1 + y ^ 2 + w ^ 2 : ℝ) : ℂ) := by push_cast; rfl
      rw [hcast]
      exact Complex.ofReal_ne_zero.mpr (ne_of_gt (by positivity))
    have hscaled : embed2 i j (stereoMat y w) R = R • (stereoSU i j hij y w).1.1 := by
      ext r c
      simp only [stereoSU, Matrix.smul_apply, smul_eq_mul]
      change embed2 i j (stereoMat y w) R r c = R * (R⁻¹ * embed2 i j (stereoMat y w) R r c)
      rw [← mul_assoc, mul_inv_cancel₀ hR_ne, one_mul]
    rw [hscaled, matTensor_smul, map_smul, smul_eq_mul, matTensor_SU,
      hL_span _ (Submodule.subset_span ⟨stereoSU i j hij y w, rfl⟩), mul_zero]
  -- Step 2: Fix real y, extend w from ℝ to ℂ by polynomial vanishing
  have hhalf : ∀ (y : ℝ) (w : ℂ),
      L (matTensor n m (embed2 i j (stereoMat y w) (1 + (y : ℂ) ^ 2 + w ^ 2))) = 0 := by
    intro y w
    let Pw : Fin n → Fin n → Polynomial ℂ := fun r c =>
      if r = i ∧ c = i then Polynomial.C (1 - (y : ℂ) ^ 2) - Polynomial.X ^ 2
      else if r = i ∧ c = j then Polynomial.C (2 * (y : ℂ)) + Polynomial.C (2 * Complex.I) * Polynomial.X
      else if r = j ∧ c = i then Polynomial.C (-2 * (y : ℂ)) + Polynomial.C (2 * Complex.I) * Polynomial.X
      else if r = j ∧ c = j then Polynomial.C (1 - (y : ℂ) ^ 2) - Polynomial.X ^ 2
      else if r = c then Polynomial.C (1 + (y : ℂ) ^ 2) + Polynomial.X ^ 2
      else 0
    obtain ⟨Q, hQ⟩ := exists_poly_of_matTensor (n := n) (m := m) L Pw
    have hPeq : ∀ t : ℂ, (Matrix.of fun r c => (Pw r c).eval t) =
        embed2 i j (stereoMat y t) (1 + (y : ℂ) ^ 2 + t ^ 2) := by
      intro t; ext r c
      simp only [Matrix.of_apply, Pw, embed2, stereoMat]
      split_ifs <;> simp [Matrix.cons_val_zero, Matrix.cons_val_one]
    have hQ0 : Q = 0 := poly_eq_zero_of_eval_real Q fun x => by
      rw [hQ, hPeq]; exact hreal y x
    have := hQ w
    rw [hQ0, Polynomial.eval_zero, hPeq] at this
    exact this.symm
  -- Step 3: Fix complex w, extend y from ℝ to ℂ by polynomial vanishing
  have hall : ∀ (y w : ℂ),
      L (matTensor n m (embed2 i j (stereoMat y w) (1 + y ^ 2 + w ^ 2))) = 0 := by
    intro y w
    let Py : Fin n → Fin n → Polynomial ℂ := fun r c =>
      if r = i ∧ c = i then Polynomial.C (1 - w ^ 2) - Polynomial.X ^ 2
      else if r = i ∧ c = j then Polynomial.C 2 * Polynomial.X + Polynomial.C (2 * Complex.I * w)
      else if r = j ∧ c = i then Polynomial.C (-2) * Polynomial.X + Polynomial.C (2 * Complex.I * w)
      else if r = j ∧ c = j then Polynomial.C (1 - w ^ 2) - Polynomial.X ^ 2
      else if r = c then Polynomial.C (1 + w ^ 2) + Polynomial.X ^ 2
      else 0
    obtain ⟨Q, hQ⟩ := exists_poly_of_matTensor (n := n) (m := m) L Py
    have hPeq : ∀ t : ℂ, (Matrix.of fun r c => (Py r c).eval t) =
        embed2 i j (stereoMat t w) (1 + t ^ 2 + w ^ 2) := by
      intro t; ext r c
      simp only [Matrix.of_apply, Py, embed2, stereoMat]
      split_ifs <;> simp [Matrix.cons_val_zero, Matrix.cons_val_one] <;> ring
    have hQ0 : Q = 0 := poly_eq_zero_of_eval_real Q fun x => by
      rw [hQ, hPeq]; exact hhalf x w
    have := hQ y
    rw [hQ0, Polynomial.eval_zero, hPeq] at this
    exact this.symm
  -- Step 4: Evaluate at y = z / 4, w = -I * (z / 4) to obtain transvection i j z
  have heval := hall (z / 4) (-Complex.I * (z / 4))
  have hmat : embed2 i j (stereoMat (z / 4) (-Complex.I * (z / 4)))
      (1 + (z / 4) ^ 2 + (-Complex.I * (z / 4)) ^ 2) = transvection i j z := by
    ext r c
    simp only [embed2, stereoMat, transvection, Matrix.one_apply]
    have hsq0 : (z / 4) ^ 2 + (-Complex.I * (z / 4)) ^ 2 = 0 := by
      ring_nf; rw [Complex.I_sq]; ring
    have h1 : 1 - (z / 4) ^ 2 - (-Complex.I * (z / 4)) ^ 2 = 1 := by linear_combination -hsq0
    have h2 : 1 + (z / 4) ^ 2 + (-Complex.I * (z / 4)) ^ 2 = 1 := by linear_combination hsq0
    have h3 : 2 * (z / 4) + 2 * Complex.I * (-Complex.I * (z / 4)) = z := by
      ring_nf; rw [Complex.I_sq]; ring
    have h4 : -2 * (z / 4) + 2 * Complex.I * (-Complex.I * (z / 4)) = 0 := by
      ring_nf; rw [Complex.I_sq]; ring
    by_cases hri : r = i
    · subst r
      by_cases hci : c = i
      · subst c; simp only [hij, ↓reduceIte, and_self, and_false, add_zero,
          Matrix.cons_val_zero]; exact h1
      · by_cases hcj : c = j
        · subst c; simp only [hij, hij.symm, ↓reduceIte, and_self, and_false, zero_add,
            Matrix.cons_val_zero, Matrix.cons_val_one]; exact h3
        · simp only [hci, hcj, ↓reduceIte, and_false, add_zero]
          rw [if_neg (Ne.symm hci), if_neg (Ne.symm hci)]
    · by_cases hrj : r = j
      · subst r
        by_cases hci : c = i
        · subst c; simp only [hij, hij.symm, ↓reduceIte, and_self, false_and, add_zero,
            Matrix.cons_val_zero, Matrix.cons_val_one]; exact h4
        · by_cases hcj : c = j
          · subst c; simp only [hij.symm, ↓reduceIte, and_self, and_false, false_and, add_zero,
              Matrix.cons_val_one]; exact h1
          · simp only [hci, hcj, hij.symm, ↓reduceIte, and_false, add_zero]
            rw [if_neg (Ne.symm hcj), if_neg (Ne.symm hcj)]
      · by_cases hrc : r = c
        · subst c; simp only [hri, hrj, ↓reduceIte, false_and, add_zero]; exact h2
        · simp [hri, hrj, hrc]
  rw [hmat] at heval
  exact hLz heval

/-- `Submodule.span ℂ (Set.range (singleTensorRep n m))` is closed under multiplication. -/
private lemma spanSU_mul_mem (n m : ℕ) {X Y : SingleTensorPower n m →ₗ[ℂ] SingleTensorPower n m}
    (hX : X ∈ Submodule.span ℂ (Set.range (singleTensorRep n m)))
    (hY : Y ∈ Submodule.span ℂ (Set.range (singleTensorRep n m))) :
    X * Y ∈ Submodule.span ℂ (Set.range (singleTensorRep n m)) := by
  induction hX using Submodule.span_induction with
  | mem x hx =>
    rcases hx with ⟨g₁, rfl⟩
    induction hY using Submodule.span_induction with
    | mem y hy =>
      rcases hy with ⟨g₂, rfl⟩
      rw [← map_mul]
      exact Submodule.subset_span ⟨g₁ * g₂, rfl⟩
    | zero => rw [mul_zero]; exact Submodule.zero_mem _
    | add y₁ y₂ _ _ ih₁ ih₂ => rw [mul_add]; exact Submodule.add_mem _ ih₁ ih₂
    | smul c y _ ih => rw [mul_smul_comm]; exact Submodule.smul_mem _ c ih
  | zero => rw [zero_mul]; exact Submodule.zero_mem _
  | add x₁ x₂ _ _ ih₁ ih₂ => rw [add_mul]; exact Submodule.add_mem _ ih₁ ih₂
  | smul c x _ ih => rw [smul_mul_assoc]; exact Submodule.smul_mem _ c ih

/-- Every `A ∈ SL_n(ℂ)` satisfies `matTensor n m A ∈ span(SU n)` by Gaussian elimination. -/
private lemma matTensor_mem_spanSU_of_det_eq_one (n m : ℕ) (A : Matrix (Fin n) (Fin n) ℂ)
    (hdet : A.det = 1) :
    matTensor n m A ∈ Submodule.span ℂ (Set.range (singleTensorRep n m)) := by
  let S_mat := Submodule.span ℂ (Set.range (singleTensorRep n m))
  have h1 : matTensor n m 1 ∈ S_mat := by
    rw [matTensor_one, ← map_one (singleTensorRep n m)]
    exact Submodule.subset_span ⟨1, rfl⟩
  have hmul : ∀ B C : Matrix (Fin n) (Fin n) ℂ,
      matTensor n m B ∈ S_mat → matTensor n m C ∈ S_mat → matTensor n m (B * C) ∈ S_mat := by
    intro B C hB hC; rw [matTensor_mul]; exact spanSU_mul_mem n m hB hC
  have htrans : ∀ (i j : Fin n) (_ : i ≠ j) (z : ℂ), matTensor n m (transvection i j z) ∈ S_mat :=
    fun i j hij z => matTensor_transvection_mem_spanSU n m hij z
  have hdiag2 : ∀ (i j : Fin n) (_ : i ≠ j) (c : ℂ) (_ : c ≠ 0), matTensor n m (diag2 i j c) ∈ S_mat := by
    intro i j hij c hc
    rw [diag2_eq_prod_transvections hij hc]
    exact hmul _ _ (hmul _ _ (hmul _ _ (htrans i j hij _) (htrans j i hij.symm _)) (htrans i j hij _))
      (htrans j i hij.symm _)
  -- Helper: left-multiplication by transvection a b z
  have hmul_left : ∀ (B : Matrix (Fin n) (Fin n) ℂ) (a b : Fin n) (z : ℂ) (r c : Fin n),
      (transvection a b z * B) r c = B r c + if r = a then z * B b c else 0 := by
    intro B a b z r c
    rw [Matrix.mul_apply]
    simp only [transvection, Matrix.one_apply, add_mul, Finset.sum_add_distrib]
    congr 1
    · rw [Finset.sum_eq_single r]
      · simp
      · intro k _ hkr; simp [Ne.symm hkr]
      · intro h; exact absurd (Finset.mem_univ r) h
    · by_cases hra : r = a
      · subst hra
        rw [Finset.sum_eq_single b]
        · simp
        · intro k _ hkb; simp [hkb]
        · intro h; exact absurd (Finset.mem_univ b) h
      · simp [hra]
  -- Helper: right-multiplication by transvection a b z
  have hmul_right : ∀ (B : Matrix (Fin n) (Fin n) ℂ) (a b : Fin n) (z : ℂ) (r c : Fin n),
      (B * transvection a b z) r c = B r c + if c = b then B r a * z else 0 := by
    intro B a b z r c
    rw [Matrix.mul_apply]
    simp only [transvection, Matrix.one_apply, mul_add, Finset.sum_add_distrib]
    congr 1
    · rw [Finset.sum_eq_single c]
      · simp
      · intro k _ hkc; simp [hkc]
      · intro h; exact absurd (Finset.mem_univ c) h
    · by_cases hcb : c = b
      · subst hcb
        rw [Finset.sum_eq_single a]
        · simp
        · intro k _ hka; simp [hka]
        · intro h; exact absurd (Finset.mem_univ a) h
      · simp [hcb]
  -- Downward induction on `d = n - k` (i.e. `k = n - d`)
  suffices hrec : ∀ d : ℕ, d ≤ n → ∀ B : Matrix (Fin n) (Fin n) ℂ,
      B.det = 1 →
      (∀ r c : Fin n, r.val < n - d ∨ c.val < n - d → B r c = (1 : Matrix (Fin n) (Fin n) ℂ) r c) →
      matTensor n m B ∈ S_mat by
    exact hrec n (le_refl n) A hdet (fun r c h => by omega)
  intro d
  induction d with
  | zero =>
    intro _ B _ hB
    have hBeq : B = 1 := by
      ext r c; exact hB r c (Or.inl (by omega))
    rw [hBeq]; exact h1
  | succ d ih =>
    intro hd B hBdet hB
    let k : ℕ := n - (d + 1)
    have hk_lt : k < n := by omega
    let k₀ : Fin n := ⟨k, hk_lt⟩
    have hk0_val : k₀.val = k := rfl
    -- Step A: ensure B k₀ k₀ ≠ 0 using at most one left transvection
    have hex_pivot : ∃ r₀ : Fin n, k ≤ r₀.val ∧ B r₀ k₀ ≠ 0 := by
      by_contra h; push Not at h
      have hcol : ∀ r : Fin n, B r k₀ = 0 := by
        intro r
        by_cases hr : r.val < k
        · rw [hB r k₀ (Or.inl hr), Matrix.one_apply, if_neg (fun heq => by
            have := congrArg Fin.val heq; rw [hk0_val] at this; omega)]
        · exact h r (by omega)
      have hdet0 : B.det = 0 := Matrix.det_eq_zero_of_column_eq_zero k₀ hcol
      rw [hBdet] at hdet0; exact one_ne_zero hdet0
    obtain ⟨r₀, hr₀_ge, hr₀_ne⟩ := hex_pivot
    -- Build B₁ with B₁ k₀ k₀ ≠ 0 and B₁ = L₁ * B where L₁ ∈ S_mat, L₁⁻¹ ∈ S_mat, L₁.det = 1
    have hstepA : ∃ (L₁ L₁inv : Matrix (Fin n) (Fin n) ℂ),
        matTensor n m L₁inv ∈ S_mat ∧ L₁inv * L₁ = 1 ∧ L₁.det = 1 ∧
        (L₁ * B) k₀ k₀ ≠ 0 ∧
        (∀ r c : Fin n, r.val < k ∨ c.val < k → (L₁ * B) r c = (1 : Matrix (Fin n) (Fin n) ℂ) r c) := by
      by_cases hkk : B k₀ k₀ ≠ 0
      · refine ⟨1, 1, h1, mul_one 1, Matrix.det_one, ?_, ?_⟩
        · simpa using hkk
        · intro r c hrc; simpa using hB r c hrc
      · push Not at hkk
        have hr₀_ne_k₀ : k₀ ≠ r₀ := by
          intro h; subst h; exact hr₀_ne hkk
        refine ⟨transvection k₀ r₀ 1, transvection k₀ r₀ (-1),
          htrans k₀ r₀ hr₀_ne_k₀ (-1),
          by rw [show (-1 : ℂ) = -(1 : ℂ) from rfl]; exact (transvection_mul_cancel hr₀_ne_k₀ (-1) |> fun h => by simpa using h),
          transvection_det hr₀_ne_k₀ 1, ?_, ?_⟩
        · rw [hmul_left]; simp [hkk, hr₀_ne]
        · intro r c hrc
          rw [hmul_left]
          rcases hrc with hr | hc
          · have hrk : r ≠ k₀ := fun h => by subst h; exact Nat.lt_irrefl k hr
            simp [hrk, hB r c (Or.inl hr)]
          · rw [hB r c (Or.inr hc), hB r₀ c (Or.inr hc)]
            have hr₀c : r₀ ≠ c := fun h => by subst h; omega
            simp [Matrix.one_apply, hr₀c]
    obtain ⟨L₁, L₁inv, hL₁inv_mem, hL₁inv_mul, hL₁_det, hB1_piv, hB1_pre⟩ := hstepA
    let B₁ := L₁ * B
    have hB1_piv' : B₁ k₀ k₀ ≠ 0 := hB1_piv
    have hB1_det : B₁.det = 1 := by simp [B₁, Matrix.det_mul, hL₁_det, hBdet]
    -- Step B: clear column k₀ for all r > k₀ by left-multiplying by transvections
    have hstepB : ∀ (s : Finset (Fin n)), (∀ r ∈ s, k < r.val) →
        ∃ (L₂ L₂inv : Matrix (Fin n) (Fin n) ℂ),
          matTensor n m L₂inv ∈ S_mat ∧ L₂inv * L₂ = 1 ∧ L₂.det = 1 ∧
          (L₂ * B₁) k₀ k₀ = B₁ k₀ k₀ ∧
          (∀ r ∈ s, (L₂ * B₁) r k₀ = 0) ∧
          (∀ r c : Fin n, r.val < k ∨ c.val < k → (L₂ * B₁) r c = (1 : Matrix (Fin n) (Fin n) ℂ) r c) := by
      intro s
      induction s using Finset.induction_on with
      | empty =>
        intro _
        exact ⟨1, 1, h1, mul_one 1, Matrix.det_one, by simp, by simp, fun r c h => by simpa using hB1_pre r c h⟩
      | @insert a s ha ihs =>
        intro hs
        obtain ⟨L₂, L₂inv, hL₂inv_mem, hL₂inv_mul, hL₂_det, hL₂_piv, hL₂_zero, hL₂_pre⟩ :=
          ihs fun r hr => hs r (Finset.mem_insert_of_mem hr)
        have ha_gt : k < a.val := hs a (Finset.mem_insert_self a s)
        have ha_ne : a ≠ k₀ := fun h => by subst h; exact Nat.lt_irrefl k ha_gt
        let z : ℂ := -((L₂ * B₁) a k₀) / B₁ k₀ k₀
        let T := transvection a k₀ z
        let Tinv := transvection a k₀ (-z)
        refine ⟨T * L₂, L₂inv * Tinv, hmul _ _ hL₂inv_mem (htrans a k₀ ha_ne (-z)), ?_, ?_, ?_, ?_, ?_⟩
        · calc
            L₂inv * Tinv * (T * L₂) = L₂inv * (Tinv * T) * L₂ := by simp [Matrix.mul_assoc]
            _ = L₂inv * 1 * L₂ := by
              have hcancel : Tinv * T = 1 := by
                have := transvection_mul_cancel ha_ne (-z); simpa [Tinv, T] using this
              rw [hcancel]
            _ = 1 := by rw [Matrix.mul_one, hL₂inv_mul]
        · rw [Matrix.det_mul, transvection_det ha_ne z, hL₂_det, one_mul]
        · rw [Matrix.mul_assoc, hmul_left]; simp [ha_ne.symm, hL₂_piv]
        · intro r hr
          rw [Matrix.mul_assoc, hmul_left]
          rcases Finset.mem_insert.mp hr with rfl | hrs
          · simp only [↓reduceIte, hL₂_piv, z]
            field_simp [hB1_piv']; ring
          · have hra : r ≠ a := fun h => ha (h ▸ hrs)
            simp [hra, hL₂_zero r hrs]
        · intro r c hrc
          rw [Matrix.mul_assoc, hmul_left]
          rcases hrc with hr | hc
          · have hra : r ≠ a := fun h => by subst h; omega
            simp [hra, hL₂_pre r c (Or.inl hr)]
          · rw [hL₂_pre r c (Or.inr hc), hL₂_pre k₀ c (Or.inr hc)]
            have hk₀c : k₀ ≠ c := fun h => by have := congrArg Fin.val h; rw [hk0_val] at this; omega
            simp [Matrix.one_apply, hk₀c]
    let rowsGt : Finset (Fin n) := Finset.univ.filter fun r => k < r.val
    obtain ⟨L₂, L₂inv, hL₂inv_mem, hL₂inv_mul, hL₂_det, hB2_piv_eq, hB2_col, hB2_pre⟩ :=
      hstepB rowsGt (fun r hr => (Finset.mem_filter.mp hr).2)
    let B₂ := L₂ * B₁
    have hB2_piv : B₂ k₀ k₀ ≠ 0 := by change (L₂ * B₁) k₀ k₀ ≠ 0; rw [hB2_piv_eq]; exact hB1_piv'
    have hB2_det : B₂.det = 1 := by simp [B₂, Matrix.det_mul, hL₂_det, hB1_det]
    have hB2_col' : ∀ r ∈ rowsGt, B₂ r k₀ = 0 := hB2_col
    have hB2_pre' : ∀ r c : Fin n, r.val < k ∨ c.val < k → B₂ r c = (1 : Matrix (Fin n) (Fin n) ℂ) r c := hB2_pre
    -- Step C: clear row k₀ for all c > k₀ by right-multiplying by transvections
    have hstepC : ∀ (s : Finset (Fin n)), (∀ c ∈ s, k < c.val) →
        ∃ (R₃ R₃inv : Matrix (Fin n) (Fin n) ℂ),
          matTensor n m R₃inv ∈ S_mat ∧ R₃ * R₃inv = 1 ∧ R₃.det = 1 ∧
          (B₂ * R₃) k₀ k₀ = B₂ k₀ k₀ ∧
          (∀ r : Fin n, r ≠ k₀ → (B₂ * R₃) r k₀ = 0) ∧
          (∀ c ∈ s, (B₂ * R₃) k₀ c = 0) ∧
          (∀ r c : Fin n, r.val < k ∨ c.val < k → (B₂ * R₃) r c = (1 : Matrix (Fin n) (Fin n) ℂ) r c) := by
      intro s
      induction s using Finset.induction_on with
      | empty =>
        intro _
        refine ⟨1, 1, h1, mul_one 1, Matrix.det_one, by simp, ?_, by simp, fun r c h => by simpa using hB2_pre r c h⟩
        intro r hr
        rw [Matrix.mul_one]
        by_cases hrlt : r.val < k
        · rw [hB2_pre' r k₀ (Or.inl hrlt), Matrix.one_apply, if_neg hr]
        · have hrgt : k < r.val := by
            have : r.val ≠ k := fun h => hr (Fin.ext h)
            omega
          exact hB2_col' r (Finset.mem_filter.mpr ⟨Finset.mem_univ r, hrgt⟩)
      | @insert b s hb ihs =>
        intro hs
        obtain ⟨R₃, R₃inv, hR₃inv_mem, hR₃_mul, hR₃_det, hR₃_piv, hR₃_col, hR₃_row, hR₃_pre⟩ :=
          ihs fun c hc => hs c (Finset.mem_insert_of_mem hc)
        have hb_gt : k < b.val := hs b (Finset.mem_insert_self b s)
        have hb_ne : k₀ ≠ b := fun h => by subst h; exact Nat.lt_irrefl k hb_gt
        let z : ℂ := -((B₂ * R₃) k₀ b) / B₂ k₀ k₀
        let T := transvection k₀ b z
        let Tinv := transvection k₀ b (-z)
        refine ⟨R₃ * T, Tinv * R₃inv, hmul _ _ (htrans k₀ b hb_ne (-z)) hR₃inv_mem, ?_, ?_, ?_, ?_, ?_, ?_⟩
        · calc
            R₃ * T * (Tinv * R₃inv) = R₃ * (T * Tinv) * R₃inv := by simp [Matrix.mul_assoc]
            _ = R₃ * 1 * R₃inv := by rw [transvection_mul_cancel hb_ne z]
            _ = 1 := by rw [Matrix.mul_one, hR₃_mul]
        · rw [Matrix.det_mul, hR₃_det, transvection_det hb_ne z, one_mul]
        · rw [← Matrix.mul_assoc, hmul_right]; simp [hb_ne, hR₃_piv]
        · intro r hr
          rw [← Matrix.mul_assoc, hmul_right]; simp [hb_ne, hR₃_col r hr]
        · intro c hc
          rw [← Matrix.mul_assoc, hmul_right]
          rcases Finset.mem_insert.mp hc with rfl | hcs
          · simp only [↓reduceIte, hR₃_piv, z]
            field_simp [hB2_piv]; ring
          · have hcb : c ≠ b := fun h => hb (h ▸ hcs)
            simp [hcb, hR₃_row c hcs]
        · intro r c hrc
          rw [← Matrix.mul_assoc, hmul_right]
          rcases hrc with hr | hc
          · rw [hR₃_pre r c (Or.inl hr), hR₃_pre r k₀ (Or.inl hr)]
            have hrk : r ≠ k₀ := fun h => by have := congrArg Fin.val h; rw [hk0_val] at this; omega
            simp [Matrix.one_apply, hrk]
          · have hcb : c ≠ b := fun h => by subst h; omega
            simp [hcb, hR₃_pre r c (Or.inr hc)]
    let colsGt : Finset (Fin n) := Finset.univ.filter fun c => k < c.val
    obtain ⟨R₃, R₃inv, hR₃inv_mem, hR₃_mul, hR₃_det, hB3_piv_eq, hB3_col, hB3_row, hB3_pre⟩ :=
      hstepC colsGt (fun c hc => (Finset.mem_filter.mp hc).2)
    let B₃ := B₂ * R₃
    have hB3_piv : B₃ k₀ k₀ ≠ 0 := by change (B₂ * R₃) k₀ k₀ ≠ 0; rw [hB3_piv_eq]; exact hB2_piv
    have hB3_det : B₃.det = 1 := by simp [B₃, Matrix.det_mul, hB2_det, hR₃_det]
    have hB3_col' : ∀ r : Fin n, r ≠ k₀ → B₃ r k₀ = 0 := hB3_col
    have hB3_row' : ∀ c ∈ colsGt, B₃ k₀ c = 0 := hB3_row
    have hB3_pre' : ∀ r c : Fin n, r.val < k ∨ c.val < k → B₃ r c = (1 : Matrix (Fin n) (Fin n) ℂ) r c := hB3_pre
    -- Step D: normalize (k₀, k₀) to 1
    have hB3_mem : matTensor n m B₃ ∈ S_mat := by
      by_cases hd0 : d = 0
      · -- k + 1 = n: B₃ is diagonal with 1s for r < k₀ and B₃ k₀ k₀ at k₀, so det = B₃ k₀ k₀ = 1
        have hB3_diag : B₃ = Matrix.diagonal (fun r => if r = k₀ then B₃ k₀ k₀ else 1) := by
          ext r c
          by_cases hrk : r = k₀
          · subst hrk
            by_cases hck : c = k₀
            · subst hck; simp
            · have hclt : c.val < k := by
                have : c.val ≠ k := fun h => hck (Fin.ext h)
                omega
              rw [hB3_pre' k₀ c (Or.inr hclt), Matrix.one_apply, if_neg (Ne.symm hck)]; simp [Ne.symm hck]
          · have hrlt : r.val < k := by
              have : r.val ≠ k := fun h => hrk (Fin.ext h)
              omega
            rw [hB3_pre' r c (Or.inl hrlt)]
            simp [Matrix.one_apply, Matrix.diagonal_apply, hrk]
        have hdet_eq : B₃.det = B₃ k₀ k₀ := by
          rw [hB3_diag, Matrix.det_diagonal, Finset.prod_eq_single k₀]
          · simp
          · intro r _ hr; simp [hr]
          · intro h; exact absurd (Finset.mem_univ k₀) h
        have h1piv : B₃ k₀ k₀ = 1 := hdet_eq.symm.trans hB3_det
        have hB3_one : B₃ = 1 := by
          rw [hB3_diag, h1piv]; ext r c; simp [Matrix.diagonal_apply, Matrix.one_apply]
        rw [hB3_one]; exact h1
      · -- d ≥ 1, so k + 1 < n; use diag2 k₀ k₁ (B₃ k₀ k₀)⁻¹
        have hk1_lt : k + 1 < n := by omega
        let k₁ : Fin n := ⟨k + 1, hk1_lt⟩
        have hk1_val : k₁.val = k + 1 := rfl
        have hk01 : k₀ ≠ k₁ := fun h => by have := congrArg Fin.val h; rw [hk0_val, hk1_val] at this; omega
        let D := diag2 k₀ k₁ (B₃ k₀ k₀)⁻¹
        let Dinv := diag2 k₀ k₁ (B₃ k₀ k₀)
        have hD_inv : Dinv * D = 1 := by
          ext r c
          simp only [Dinv, D, diag2, Matrix.diagonal_mul_diagonal, Matrix.one_apply, Matrix.diagonal_apply]
          by_cases hrc : r = c
          · subst hrc
            by_cases h0 : r = k₀
            · subst h0; simp [mul_inv_cancel₀ hB3_piv]
            · by_cases h1' : r = k₁
              · subst h1'; simp [h0, inv_mul_cancel₀ hB3_piv]
              · simp [h0, h1']
          · simp [hrc]
        have hDB3_det : (D * B₃).det = 1 := by
          rw [Matrix.det_mul, diag2_det hk01 (inv_ne_zero hB3_piv), hB3_det, one_mul]
        have hDB3_pre : ∀ r c : Fin n, r.val < n - d ∨ c.val < n - d →
            (D * B₃) r c = (1 : Matrix (Fin n) (Fin n) ℂ) r c := by
          intro r c hrc
          simp only [D, diag2, Matrix.diagonal_mul]
          have hnd : n - d = k + 1 := by omega
          rw [hnd] at hrc
          rcases hrc with hr | hc
          · by_cases hrlt : r.val < k
            · have hr0 : r ≠ k₀ := fun h => by have := congrArg Fin.val h; rw [hk0_val] at this; omega
              have hr1 : r ≠ k₁ := fun h => by have := congrArg Fin.val h; rw [hk1_val] at this; omega
              simp only [hr0, hr1, ↓reduceIte, one_mul]
              exact hB3_pre' r c (Or.inl hrlt)
            · have hr0 : r = k₀ := Fin.ext (by rw [hk0_val]; omega)
              subst r
              by_cases hc0 : c = k₀
              · subst c; simp [inv_mul_cancel₀ hB3_piv]
              · by_cases hclt : c.val < k
                · simp only [↓reduceIte, Matrix.one_apply, Ne.symm hc0]
                  rw [hB3_pre' k₀ c (Or.inr hclt), Matrix.one_apply, if_neg (Ne.symm hc0), mul_zero]
                · have hcgt : k < c.val := by
                    have : c.val ≠ k := fun h => hc0 (Fin.ext (by rw [hk0_val]; exact h))
                    omega
                  simp only [↓reduceIte, Matrix.one_apply, Ne.symm hc0]
                  rw [hB3_row' c (Finset.mem_filter.mpr ⟨Finset.mem_univ c, hcgt⟩), mul_zero]
          · by_cases hclt : c.val < k
            · rw [hB3_pre' r c (Or.inr hclt)]
              by_cases hrc' : r = c
              · subst r
                have hr0 : c ≠ k₀ := fun h => by have := congrArg Fin.val h; rw [hk0_val] at this; omega
                have hr1 : c ≠ k₁ := fun h => by have := congrArg Fin.val h; rw [hk1_val] at this; omega
                simp [hr0, hr1]
              · simp [hrc']
            · have hc0 : c = k₀ := Fin.ext (by rw [hk0_val]; omega)
              subst c
              by_cases hr0 : r = k₀
              · subst r; simp [inv_mul_cancel₀ hB3_piv]
              · simp only [hr0, ↓reduceIte, Matrix.one_apply]
                rw [hB3_col' r hr0, mul_zero]
        have hDB3_mem : matTensor n m (D * B₃) ∈ S_mat :=
          ih (by omega) (D * B₃) hDB3_det hDB3_pre
        have hB3_eq : B₃ = Dinv * (D * B₃) := by
          rw [← Matrix.mul_assoc, hD_inv, Matrix.one_mul]
        rw [hB3_eq]
        exact hmul _ _ (hdiag2 k₀ k₁ hk01 (B₃ k₀ k₀) hB3_piv) hDB3_mem
    -- Unwind B = L₁inv * L₂inv * B₃ * R₃inv
    have hB_eq : B = L₁inv * (L₂inv * (B₃ * R₃inv)) := Eq.symm <| by
      calc
        L₁inv * (L₂inv * (B₃ * R₃inv))
            = L₁inv * (L₂inv * (L₂ * (L₁ * B) * (R₃ * R₃inv))) := by simp [B₃, B₂, B₁, Matrix.mul_assoc]
        _ = L₁inv * ((L₂inv * L₂) * (L₁ * B)) := by rw [hR₃_mul, Matrix.mul_one, Matrix.mul_assoc]
        _ = (L₁inv * L₁) * B := by rw [hL₂inv_mul, Matrix.one_mul, Matrix.mul_assoc]
        _ = B := by rw [hL₁inv_mul, Matrix.one_mul]
    rw [hB_eq]
    exact hmul _ _ hL₁inv_mem (hmul _ _ hL₂inv_mem (hmul _ _ hB3_mem hR₃inv_mem))

/-- Every `n × n` complex matrix `A` (for `n ≥ 1`) satisfies `matTensor n m A ∈ span(SU n)`. -/
private lemma matTensor_mem_spanSU (n m : ℕ) (hn : 1 ≤ n) (A : Matrix (Fin n) (Fin n) ℂ) :
    matTensor n m A ∈ Submodule.span ℂ (Set.range (singleTensorRep n m)) := by
  let S_mat := Submodule.span ℂ (Set.range (singleTensorRep n m))
  -- Step 1: every invertible matrix B (B.det ≠ 0) has matTensor n m B ∈ S_mat
  have hGL : ∀ B : Matrix (Fin n) (Fin n) ℂ, B.det ≠ 0 → matTensor n m B ∈ S_mat := by
    intro B hBdet
    let P : Polynomial ℂ := Polynomial.X ^ n - Polynomial.C B.det
    have hdeg : P.degree ≠ 0 := by
      have hnat : P.natDegree = n := by
        have h1 : (Polynomial.X ^ n : Polynomial ℂ).natDegree = n := Polynomial.natDegree_X_pow n
        have h2 : (Polynomial.C B.det : Polynomial ℂ).natDegree = 0 := Polynomial.natDegree_C B.det
        rw [Polynomial.natDegree_sub_eq_left_of_natDegree_lt (by omega)]
        exact h1
      intro h0
      have := Polynomial.natDegree_eq_zero_iff_degree_le_zero.mpr (le_of_eq h0)
      omega
    obtain ⟨c, hc_root⟩ := IsAlgClosed.exists_root P hdeg
    have hcn : c ^ n = B.det := by
      have h0 : P.eval c = 0 := hc_root
      simp only [P, Polynomial.eval_sub, Polynomial.eval_pow, Polynomial.eval_X, Polynomial.eval_C] at h0
      exact sub_eq_zero.mp h0
    have hc_ne : c ≠ 0 := by
      intro h0; subst h0; rw [zero_pow (by omega)] at hcn; exact hBdet hcn.symm
    have hdet1 : (c⁻¹ • B).det = 1 := by
      rw [Matrix.det_smul, Fintype.card_fin, inv_pow, ← hcn, inv_mul_cancel₀ (pow_ne_zero n hc_ne)]
    have hmem1 : matTensor n m (c⁻¹ • B) ∈ S_mat :=
      matTensor_mem_spanSU_of_det_eq_one n m (c⁻¹ • B) hdet1
    have hBeq : B = c • (c⁻¹ • B) := by rw [smul_smul, mul_inv_cancel₀ hc_ne, one_smul]
    rw [hBeq, matTensor_smul]
    exact Submodule.smul_mem S_mat (c ^ m) hmem1
  -- Step 2: extend from GL_n(ℂ) to M_n(ℂ) via t ↦ A + t • 1
  by_contra hA
  obtain ⟨L, hL_span, hLA⟩ := exists_functional_vanishing_on _ _ hA
  let Pmat : Fin n → Fin n → Polynomial ℂ := fun r c =>
    Polynomial.C (A r c) + if r = c then Polynomial.X else 0
  obtain ⟨Q, hQ⟩ := exists_poly_of_matTensor (n := n) (m := m) L Pmat
  -- Define detPoly(t) = det(A + t • 1), which has degree n and is therefore nonzero
  let detPoly : Polynomial ℂ :=
    ∑ σ : Equiv.Perm (Fin n),
      Polynomial.C ((Equiv.Perm.sign σ : ℤ) : ℂ) * ∏ r : Fin n, Pmat (σ r) r
  have hdet_eval : ∀ t : ℂ, detPoly.eval t = (A + t • (1 : Matrix (Fin n) (Fin n) ℂ)).det := by
    intro t
    rw [Matrix.det_apply]
    simp only [detPoly, Polynomial.eval_finsetSum, Polynomial.eval_mul, Polynomial.eval_C,
      Polynomial.eval_prod]
    refine Finset.sum_congr rfl fun σ _ => ?_
    rw [Units.smul_def, zsmul_eq_mul]
    congr 1
    refine Finset.prod_congr rfl fun r _ => ?_
    simp only [Pmat, Polynomial.eval_add, Polynomial.eval_C, Matrix.add_apply, Matrix.smul_apply,
      Matrix.one_apply, smul_eq_mul]
    split_ifs <;> simp
  have hdet_ne : detPoly ≠ 0 := by
    intro h0
    have hcoeff : detPoly.coeff n = 1 := by
      simp only [detPoly, Polynomial.finsetSum_coeff, Polynomial.coeff_C_mul]
      rw [Finset.sum_eq_single (1 : Equiv.Perm (Fin n))]
      · simp only [Equiv.Perm.sign_one, Units.val_one, Int.cast_one, one_mul, Equiv.Perm.coe_one, id_eq]
        have hmonic : (∏ r : Fin n, Pmat r r).Monic := by
          refine Polynomial.monic_prod_of_monic _ _ fun r _ => ?_
          simp only [Pmat, ↓reduceIte, add_comm]
          exact Polynomial.monic_X_add_C (A r r)
        have hdeg_prod : (∏ r : Fin n, Pmat r r).natDegree = n := by
          have h1 : ∀ r : Fin n, (Pmat r r).Monic := fun r => by
            simp only [Pmat, ↓reduceIte, add_comm]; exact Polynomial.monic_X_add_C (A r r)
          have h2 : ∀ r : Fin n, (Pmat r r).natDegree = 1 := fun r => by
            simp only [Pmat, ↓reduceIte, add_comm]; exact Polynomial.natDegree_X_add_C (A r r)
          rw [Polynomial.natDegree_prod_of_monic _ _ fun r _ => h1 r]
          simp [h2]
        have hlead : (∏ r : Fin n, Pmat r r).coeff (∏ r : Fin n, Pmat r r).natDegree = 1 :=
          hmonic.leadingCoeff
        rwa [hdeg_prod] at hlead
      · intro σ _ hσ
        have hdeg_lt : (∏ r : Fin n, Pmat (σ r) r).natDegree < n := by
          have ⟨r₀, hr₀⟩ : ∃ r₀ : Fin n, σ r₀ ≠ r₀ := by
            by_contra h; push Not at h; exact hσ (Equiv.ext h)
          have hle : (∏ r : Fin n, Pmat (σ r) r).natDegree ≤ ∑ r : Fin n, (Pmat (σ r) r).natDegree :=
            Polynomial.natDegree_prod_le _ _
          have hlt : ∑ r : Fin n, (Pmat (σ r) r).natDegree < ∑ _r : Fin n, (1 : ℕ) := by
            refine Finset.sum_lt_sum (fun r _ => ?_) ⟨r₀, Finset.mem_univ r₀, ?_⟩
            · simp only [Pmat]
              by_cases h : σ r = r
              · rw [if_pos h, add_comm, Polynomial.natDegree_X_add_C]
              · rw [if_neg h, add_zero, Polynomial.natDegree_C]; exact Nat.zero_le 1
            · simp only [Pmat, if_neg hr₀, add_zero, Polynomial.natDegree_C]; omega
          simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, smul_eq_mul, mul_one] at hlt
          omega
        rw [Polynomial.coeff_eq_zero_of_natDegree_lt hdeg_lt, mul_zero]
      · intro h; exact absurd (Finset.mem_univ 1) h
    rw [h0, Polynomial.coeff_zero] at hcoeff
    exact zero_ne_one hcoeff
  -- Q vanishes outside detPoly.roots.toFinset
  have hQ0 : Q = 0 := poly_eq_zero_of_eval_cofinite Q detPoly.roots.toFinset fun t ht => by
    have htdet : (A + t • (1 : Matrix (Fin n) (Fin n) ℂ)).det ≠ 0 := by
      rw [← hdet_eval t]
      intro h0
      exact ht (Multiset.mem_toFinset.mpr ((Polynomial.mem_roots hdet_ne).mpr h0))
    have hPeq : (Matrix.of fun r c => (Pmat r c).eval t) = A + t • (1 : Matrix (Fin n) (Fin n) ℂ) := by
      ext r c; simp only [Matrix.of_apply, Pmat, Polynomial.eval_add, Polynomial.eval_C,
        Matrix.add_apply, Matrix.smul_apply, Matrix.one_apply, smul_eq_mul]
      split_ifs <;> simp
    rw [hQ t, hPeq]
    exact hL_span _ (hGL _ htdet)
  have hQzero := hQ 0
  rw [hQ0, Polynomial.eval_zero] at hQzero
  have hP0 : (Matrix.of fun r c => (Pmat r c).eval 0) = A := by
    ext r c; simp only [Matrix.of_apply, Pmat, Polynomial.eval_add, Polynomial.eval_C]
    split_ifs <;> simp
  rw [hP0] at hQzero
  exact hLA hQzero.symm

/-- Standard Hermitian inner product on `SingleTensorPower n m`. -/
private def hinner {n m : ℕ} (u v : SingleTensorPower n m) : ℂ :=
  ∑ α : Fin m → Fin n, star (u α) * v α

private lemma hinner_self_eq_zero {n m : ℕ} {u : SingleTensorPower n m} (h : hinner u u = 0) :
    u = 0 := by
  ext α
  have hre : (hinner u u).re = 0 := by rw [h, Complex.zero_re]
  have hsum_re : (hinner u u).re = ∑ β : Fin m → Fin n, Complex.normSq (u β) := by
    simp only [hinner, Complex.re_sum, Complex.star_def]
    refine Finset.sum_congr rfl fun β _ => ?_
    rw [Complex.conj_mul', ← Complex.ofReal_pow, Complex.ofReal_re, Complex.normSq_eq_norm_sq]
  rw [hsum_re] at hre
  have hnonneg : ∀ β ∈ (Finset.univ : Finset (Fin m → Fin n)), 0 ≤ Complex.normSq (u β) :=
    fun β _ => Complex.normSq_nonneg (u β)
  have hns : Complex.normSq (u α) = 0 :=
    (Finset.sum_eq_zero_iff_of_nonneg hnonneg).mp hre α (Finset.mem_univ α)
  exact Complex.normSq_eq_zero.mp hns

/-- Hermitian adjoint of an endomorphism of `SingleTensorPower n m`. -/
private def hadj {n m : ℕ} (T : SingleTensorPower n m →ₗ[ℂ] SingleTensorPower n m) :
    SingleTensorPower n m →ₗ[ℂ] SingleTensorPower n m where
  toFun u α := ∑ β : Fin m → Fin n, star (T (Pi.single α 1) β) * u β
  map_add' u v := by ext α; simp [mul_add, Finset.sum_add_distrib]
  map_smul' c u := by
    ext α; simp only [Pi.smul_apply, smul_eq_mul, RingHom.id_apply, Finset.mul_sum]
    refine Finset.sum_congr rfl fun β _ => by ring

private lemma hinner_adj {n m : ℕ} (T : SingleTensorPower n m →ₗ[ℂ] SingleTensorPower n m)
    (u v : SingleTensorPower n m) :
    hinner (T u) v = hinner u (hadj T v) := by
  have hu : u = ∑ α : Fin m → Fin n, u α • Pi.single α (1 : ℂ) := by
    ext γ; simp [Pi.single_apply]
  have hTu : ∀ β, T u β = ∑ α : Fin m → Fin n, u α * T (Pi.single α 1) β := by
    intro β
    conv_lhs => rw [hu, map_sum]
    simp [Finset.sum_apply, map_smul]
  simp only [hinner, hadj, LinearMap.coe_mk, AddHom.coe_mk, hTu, star_sum, star_mul,
    Finset.sum_mul, Finset.mul_sum]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun α _ => Finset.sum_congr rfl fun β _ => by ring

private lemma hadj_permSingle (n m : ℕ) (σ : Equiv.Perm (Fin m)) :
    hadj (permSingle n m σ) = permSingle n m σ⁻¹ := by
  apply LinearMap.ext; intro u; ext α
  simp only [hadj, LinearMap.coe_mk, AddHom.coe_mk, permSingle_apply]
  rw [Finset.sum_eq_single (fun k => α (σ⁻¹ k))]
  · simp
  · intro β _ hβ
    have hne : (fun k => β (σ k)) ≠ α := by
      intro h; apply hβ; funext k
      have := congrFun h (σ⁻¹ k); simpa using this
    simp [Pi.single_eq_of_ne hne]
  · intro h; exact absurd (Finset.mem_univ _) h

private lemma hadj_singleTensorRep (n m : ℕ) (g : SU n) :
    hadj (singleTensorRep n m g) = singleTensorRep n m g⁻¹ := by
  apply LinearMap.ext; intro u; ext α
  simp only [hadj, LinearMap.coe_mk, AddHom.coe_mk, singleTensorRep_apply]
  refine Finset.sum_congr rfl fun β _ => ?_
  congr 1
  rw [Finset.sum_eq_single α]
  · simp only [Pi.single_eq_same, mul_one, star_prod]
    refine Finset.prod_congr rfl fun k _ => ?_
    have hinv : (g⁻¹).1.1 = g.1.1ᴴ := rfl
    rw [hinv, Matrix.conjTranspose_apply]
  · intro γ _ hγα; simp [Pi.single_eq_of_ne hγα]
  · intro h; exact absurd (Finset.mem_univ α) h

/-- Finite-dimensional orthogonal complement on `ι → SingleTensorPower n m` for a finite index `ι`. -/
private lemma exists_orth_compl_pi {ι : Type*} [Fintype ι] {n m : ℕ}
    (U : Submodule ℂ (ι → SingleTensorPower n m)) :
    let Uperp : Submodule ℂ (ι → SingleTensorPower n m) :=
      { carrier := { y | ∀ x ∈ U, ∑ a : ι, hinner (x a) (y a) = 0 }
        add_mem' := fun {y₁ y₂} h₁ h₂ x hx => by
          have : ∑ a : ι, hinner (x a) ((y₁ + y₂) a) =
              (∑ a : ι, hinner (x a) (y₁ a)) + ∑ a : ι, hinner (x a) (y₂ a) := by
            simp only [Pi.add_apply, hinner, mul_add, Finset.sum_add_distrib]
          rw [this, h₁ x hx, h₂ x hx, add_zero]
        zero_mem' := fun x _ => by simp [hinner]
        smul_mem' := fun c y hy x hx => by
          have : ∑ a : ι, hinner (x a) ((c • y) a) = c * ∑ a : ι, hinner (x a) (y a) := by
            simp only [Pi.smul_apply, hinner, smul_eq_mul, Finset.mul_sum]
            refine Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun α _ => by ring
          rw [this, hy x hx, mul_zero] }
    IsCompl U Uperp := by
  classical
  intro Uperp
  have hdisj : Disjoint U Uperp := by
    rw [Submodule.disjoint_def]
    intro x hxU hxP
    have h0 : ∑ a : ι, hinner (x a) (x a) = 0 := hxP x hxU
    have hre : (∑ a : ι, hinner (x a) (x a)).re = 0 := by rw [h0, Complex.zero_re]
    have hsum_re : (∑ a : ι, hinner (x a) (x a)).re =
        ∑ a : ι, ∑ α : Fin m → Fin n, Complex.normSq (x a α) := by
      simp only [Complex.re_sum, hinner, Complex.star_def]
      refine Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun α _ => ?_
      rw [Complex.conj_mul', ← Complex.ofReal_pow, Complex.ofReal_re, Complex.normSq_eq_norm_sq]
    rw [hsum_re] at hre
    funext a; ext α
    have ha0 : ∑ β : Fin m → Fin n, Complex.normSq (x a β) = 0 :=
      (Finset.sum_eq_zero_iff_of_nonneg fun b _ =>
        Finset.sum_nonneg fun β _ => Complex.normSq_nonneg _).mp hre a (Finset.mem_univ a)
    have hα0 : Complex.normSq (x a α) = 0 :=
      (Finset.sum_eq_zero_iff_of_nonneg fun β _ => Complex.normSq_nonneg _).mp ha0 α (Finset.mem_univ α)
    exact Complex.normSq_eq_zero.mp hα0
  -- Show U ⊔ Uperp = ⊤ by finrank counting using the linear map φ : (ι → W) →ₗ[ℂ] (U →ₗ[ℂ] ℂ)
  -- Wait: y ↦ (x ↦ ∑ a, hinner (x a) (y a)) is linear in y and antilinear in x;
  -- to make it ℂ-linear in y for a fixed basis of U, pick a Fin (finrank U)-basis of U!
  let V := ι → SingleTensorPower n m
  let b := Module.finBasis ℂ U
  let Φ : V →ₗ[ℂ] (Fin (Module.finrank ℂ U) → ℂ) :=
    { toFun := fun y k => ∑ a : ι, hinner ((b k : V) a) (y a)
      map_add' := fun y₁ y₂ => by
        ext k
        simp only [hinner]
        have hadd : ∀ (a : ι) (α : Fin m → Fin n),
            star ((b k : V) a α) * (y₁ + y₂) a α =
              star ((b k : V) a α) * y₁ a α + star ((b k : V) a α) * y₂ a α := fun a α => by
          change star ((b k : V) a α) * (y₁ a α + y₂ a α) = _; ring
        simp_rw [hadd, Finset.sum_add_distrib]; rfl
      map_smul' := fun c y => by
        ext k
        simp only [hinner, RingHom.id_apply, Pi.smul_apply, smul_eq_mul, Finset.mul_sum]
        refine Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun α _ => by
          change star ((b k : V) a α) * (c * y a α) = c * (star ((b k : V) a α) * y a α); ring }
  have hker : LinearMap.ker Φ ≤ Uperp := by
    intro y hy x hx
    have hx_exp : (⟨x, hx⟩ : U) = ∑ k : Fin (Module.finrank ℂ U), b.repr ⟨x, hx⟩ k • b k :=
      (b.sum_repr ⟨x, hx⟩).symm
    have hx_val : ∀ (a : ι) (α : Fin m → Fin n),
        x a α = ∑ k : Fin (Module.finrank ℂ U), b.repr ⟨x, hx⟩ k * (b k : V) a α := by
      intro a α
      have h1 : x = (∑ k : Fin (Module.finrank ℂ U), b.repr ⟨x, hx⟩ k • b k : U).1 :=
        congrArg Subtype.val hx_exp
      conv_lhs => rw [h1]
      rw [Submodule.coe_sum]
      simp only [Finset.sum_apply, Submodule.coe_smul_of_tower, Pi.smul_apply, smul_eq_mul]
    have hlin_s : ∀ s : Finset (Fin (Module.finrank ℂ U)),
        (∑ a : ι, ∑ α : Fin m → Fin n,
          star (∑ k ∈ s, b.repr ⟨x, hx⟩ k * (b k : V) a α) * y a α) =
        ∑ k ∈ s, star (b.repr ⟨x, hx⟩ k) * ∑ a : ι, hinner ((b k : V) a) (y a) := by
      intro s
      induction s using Finset.induction_on with
      | empty => simp
      | @insert k s hks ih =>
        rw [Finset.sum_insert hks, ← ih]
        simp only [Finset.sum_insert hks, star_add, star_mul, add_mul, Finset.sum_add_distrib,
          hinner, Finset.mul_sum]
        congr 1
        refine Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun α _ => by ring
    have hlin : ∑ a : ι, hinner (x a) (y a) =
        ∑ k : Fin (Module.finrank ℂ U), star (b.repr ⟨x, hx⟩ k) * ∑ a : ι, hinner ((b k : V) a) (y a) := by
      simp only [hinner]
      simp_rw [hx_val]
      exact hlin_s Finset.univ
    rw [hlin]
    refine Finset.sum_eq_zero fun k _ => ?_
    have hk : Φ y k = 0 := congrFun (LinearMap.mem_ker.mp hy) k
    rw [show (∑ a : ι, hinner ((b k : V) a) (y a)) = Φ y k from rfl, hk, mul_zero]
  have hfin_ker : Module.finrank ℂ V ≤ Module.finrank ℂ (LinearMap.ker Φ) + Module.finrank ℂ U := by
    have hrn := LinearMap.finrank_range_add_finrank_ker Φ
    have hrle : Module.finrank ℂ (LinearMap.range Φ) ≤ Module.finrank ℂ U := by
      calc
        Module.finrank ℂ (LinearMap.range Φ)
            ≤ Module.finrank ℂ (Fin (Module.finrank ℂ U) → ℂ) := Submodule.finrank_le _
        _ = Module.finrank ℂ U := Module.finrank_fin_fun ℂ
    omega
  have hfin_sup : Module.finrank ℂ ↥(U ⊔ Uperp) = Module.finrank ℂ V := by
    have h1 : Module.finrank ℂ ↥(U ⊔ Uperp) + Module.finrank ℂ ↥(U ⊓ Uperp) =
        Module.finrank ℂ U + Module.finrank ℂ Uperp :=
      Submodule.finrank_sup_add_finrank_inf_eq U Uperp
    have h2 : Module.finrank ℂ ↥(U ⊓ Uperp) = 0 := by
      rw [hdisj.eq_bot, finrank_bot]
    have h3 : Module.finrank ℂ (LinearMap.ker Φ) ≤ Module.finrank ℂ Uperp :=
      Submodule.finrank_mono hker
    have h4 : Module.finrank ℂ ↥(U ⊔ Uperp) ≤ Module.finrank ℂ V :=
      Submodule.finrank_le (U ⊔ Uperp)
    omega
  have hcodisj : Codisjoint U Uperp := by
    rw [codisjoint_iff]
    exact Submodule.eq_top_of_finrank_eq hfin_sup
  exact ⟨hdisj, hcodisj⟩

/-- Finite-dimensional `∗`-algebra Double Centralizer Theorem:
`End_{SU(n)}((ℂ^n)^{⊗ m}) = span_ℂ(S_m)` for all `n ≥ 1`, `m ≥ 0`. -/
private lemma mem_span_permSingle_of_comm_SU (n m : ℕ) (hn : 1 ≤ n)
    (T : SingleTensorPower n m →ₗ[ℂ] SingleTensorPower n m)
    (hcomm : ∀ g : SU n, T.comp (singleTensorRep n m g) = (singleTensorRep n m g).comp T) :
    T ∈ Submodule.span ℂ (Set.range (permSingle n m)) := by
  classical
  let ι := Fin m → Fin n
  let W := SingleTensorPower n m
  let 𝒜 : Submodule ℂ (W →ₗ[ℂ] W) := Submodule.span ℂ (Set.range (permSingle n m))
  -- 𝒜 is closed under multiplication and hadj
  have h𝒜_mul : ∀ A ∈ 𝒜, ∀ B ∈ 𝒜, A * B ∈ 𝒜 := by
    intro A hA B hB
    induction hA using Submodule.span_induction with
    | mem x hx =>
      rcases hx with ⟨σ₁, rfl⟩
      induction hB using Submodule.span_induction with
      | mem y hy =>
        rcases hy with ⟨σ₂, rfl⟩
        have hcomp : permSingle n m σ₁ * permSingle n m σ₂ = permSingle n m (σ₁ * σ₂) := by
          apply LinearMap.ext; intro u; ext α
          simp [Module.End.mul_apply, permSingle_apply]
        rw [hcomp]
        exact Submodule.subset_span ⟨σ₁ * σ₂, rfl⟩
      | zero => rw [mul_zero]; exact Submodule.zero_mem _
      | add y₁ y₂ _ _ ih₁ ih₂ => rw [mul_add]; exact Submodule.add_mem _ ih₁ ih₂
      | smul c y _ ih => rw [mul_smul_comm]; exact Submodule.smul_mem _ c ih
    | zero => rw [zero_mul]; exact Submodule.zero_mem _
    | add x₁ x₂ _ _ ih₁ ih₂ => rw [add_mul]; exact Submodule.add_mem _ ih₁ ih₂
    | smul c x _ ih => rw [smul_mul_assoc]; exact Submodule.smul_mem _ c ih
  have h𝒜_adj : ∀ A ∈ 𝒜, hadj A ∈ 𝒜 := by
    intro A hA
    induction hA using Submodule.span_induction with
    | mem x hx =>
      rcases hx with ⟨σ, rfl⟩
      rw [hadj_permSingle]
      exact Submodule.subset_span ⟨σ⁻¹, rfl⟩
    | zero =>
      have : hadj (0 : W →ₗ[ℂ] W) = 0 := by
        apply LinearMap.ext; intro u; ext α
        change ∑ β, star (0 : ℂ) * u β = 0; simp
      rw [this]; exact Submodule.zero_mem _
    | add x₁ x₂ _ _ ih₁ ih₂ =>
      have : hadj (x₁ + x₂) = hadj x₁ + hadj x₂ := by
        apply LinearMap.ext; intro u; ext α
        change ∑ β, star (x₁ (Pi.single α 1) β + x₂ (Pi.single α 1) β) * u β =
          (∑ β, star (x₁ (Pi.single α 1) β) * u β) + ∑ β, star (x₂ (Pi.single α 1) β) * u β
        simp [star_add, add_mul, Finset.sum_add_distrib]
      rw [this]; exact Submodule.add_mem _ ih₁ ih₂
    | smul c x _ ih =>
      have : hadj (c • x) = star c • hadj x := by
        apply LinearMap.ext; intro u; ext α
        change ∑ β, star (c * x (Pi.single α 1) β) * u β =
          star c * ∑ β, star (x (Pi.single α 1) β) * u β
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun β _ => by rw [star_mul]; ring
      rw [this]; exact Submodule.smul_mem _ (star c) ih
  -- Embed 𝒜 into ι → W via ev A = fun a => A (Pi.single a 1)
  let ev : (W →ₗ[ℂ] W) →ₗ[ℂ] (ι → W) :=
    { toFun := fun A a => A (Pi.single a 1)
      map_add' := fun A B => by funext a; simp
      map_smul' := fun c A => by funext a; simp }
  let U : Submodule ℂ (ι → W) := Submodule.map ev 𝒜
  let Uperp : Submodule ℂ (ι → W) :=
    { carrier := { y | ∀ x ∈ U, ∑ a : ι, hinner (x a) (y a) = 0 }
      add_mem' := fun {y₁ y₂} h₁ h₂ x hx => by
        have : ∑ a : ι, hinner (x a) ((y₁ + y₂) a) =
            (∑ a : ι, hinner (x a) (y₁ a)) + ∑ a : ι, hinner (x a) (y₂ a) := by
          simp only [hinner]
          have hadd : ∀ (a : ι) (α : Fin m → Fin n),
              star (x a α) * (y₁ + y₂) a α = star (x a α) * y₁ a α + star (x a α) * y₂ a α :=
            fun a α => by change star (x a α) * (y₁ a α + y₂ a α) = _; ring
          simp_rw [hadd, Finset.sum_add_distrib]
        rw [this, h₁ x hx, h₂ x hx, add_zero]
      zero_mem' := fun x _ => by change ∑ a : ι, ∑ α : Fin m → Fin n, star (x a α) * (0 : ℂ) = 0; simp
      smul_mem' := fun c y hy x hx => by
        have : ∑ a : ι, hinner (x a) ((c • y) a) = c * ∑ a : ι, hinner (x a) (y a) := by
          simp only [hinner, Finset.mul_sum]
          refine Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun α _ => by
            change star (x a α) * (c * y a α) = c * (star (x a α) * y a α); ring
        rw [this, hy x hx, mul_zero] }
  have hCompl : IsCompl U Uperp := exists_orth_compl_pi U
  let P : (ι → W) →ₗ[ℂ] (ι → W) := U.subtype.comp (Submodule.projectionOnto U Uperp hCompl)
  -- Diagonal action diagMap B on ι → W
  let diagMap : (W →ₗ[ℂ] W) → (ι → W) →ₗ[ℂ] (ι → W) := fun B =>
    { toFun := fun x a => B (x a)
      map_add' := fun x y => by funext a; simp
      map_smul' := fun c x => by funext a; simp }
  -- Both U and Uperp are invariant under diagMap A for all A ∈ 𝒜
  have hU_inv : ∀ A ∈ 𝒜, ∀ x ∈ U, diagMap A x ∈ U := by
    intro A hA x hx
    rcases Submodule.mem_map.mp hx with ⟨B, hB, rfl⟩
    refine Submodule.mem_map.mpr ⟨A * B, h𝒜_mul A hA B hB, ?_⟩
    funext a; rfl
  have hUperp_inv : ∀ A ∈ 𝒜, ∀ y ∈ Uperp, diagMap A y ∈ Uperp := by
    intro A hA y hy x hx
    have hstep : ∑ a : ι, hinner (x a) (A (y a)) = ∑ a : ι, hinner (hadj A (x a)) (y a) := by
      refine Finset.sum_congr rfl fun a _ => ?_
      have := hinner_adj (hadj A) (x a) (y a)
      -- Wait: hinner (hadj A (x a)) (y a) = hinner (x a) (hadj (hadj A) (y a))
      have hadj2 : hadj (hadj A) = A := by
        apply LinearMap.ext; intro u; ext α
        simp only [hadj, LinearMap.coe_mk, AddHom.coe_mk, star_sum, star_mul, star_star]
        have hu : u = ∑ β : ι, u β • Pi.single β (1 : ℂ) := by
          ext γ; simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, Pi.single_apply]
          rw [Finset.sum_eq_single γ]
          · simp
          · intro b _ hb; simp [Ne.symm hb]
          · intro h; exact absurd (Finset.mem_univ γ) h
        conv_rhs => rw [hu, map_sum]
        simp only [Finset.sum_apply, map_smul, Pi.smul_apply, smul_eq_mul]
        refine Finset.sum_congr rfl fun β _ => ?_
        rw [Finset.sum_eq_single α]
        · simp [mul_comm]
        · intro γ _ hγα; simp [Pi.single_eq_of_ne hγα]
        · intro h; exact absurd (Finset.mem_univ α) h
      rw [this, hadj2]
    rw [show (∑ a : ι, hinner (x a) (diagMap A y a)) = ∑ a : ι, hinner (x a) (A (y a)) from rfl,
      hstep]
    exact hy (diagMap (hadj A) x) (hU_inv (hadj A) (h𝒜_adj A hA) x hx)
  -- Hence P commutes with diagMap A for all A ∈ 𝒜
  have hP_comm_𝒜 : ∀ A ∈ 𝒜, P.comp (diagMap A) = (diagMap A).comp P := by
    intro A hA
    apply LinearMap.ext; intro x
    have hsup : x ∈ U ⊔ Uperp := hCompl.codisjoint.eq_top ▸ Submodule.mem_top
    rcases Submodule.mem_sup.mp hsup with ⟨u, hu, v, hv, rfl⟩
    have hPu : P u = u :=
      congrArg Subtype.val (Submodule.projectionOnto_apply_left hCompl ⟨u, hu⟩)
    have hPv : P v = 0 :=
      congrArg Subtype.val (Submodule.projectionOnto_apply_right hCompl ⟨v, hv⟩)
    have hPAu : P (diagMap A u) = diagMap A u :=
      congrArg Subtype.val (Submodule.projectionOnto_apply_left hCompl ⟨diagMap A u, hU_inv A hA u hu⟩)
    have hPAv : P (diagMap A v) = 0 :=
      congrArg Subtype.val (Submodule.projectionOnto_apply_right hCompl ⟨diagMap A v, hUperp_inv A hA v hv⟩)
    simp only [LinearMap.comp_apply, map_add, map_zero, hPu, hPv, hPAu, hPAv, add_zero]
  -- Each matrix block P_block a b commutes with permSingle n m σ, hence lies in span(SU n)
  let P_block : ι → ι → (W →ₗ[ℂ] W) := fun a b =>
    { toFun := fun w => P (Pi.single b w) a
      map_add' := fun w₁ w₂ => by
        rw [Pi.single_add, map_add, Pi.add_apply]
      map_smul' := fun c w => by
        rw [Pi.single_smul, map_smul, Pi.smul_apply, RingHom.id_apply] }
  have hPblock_comm_perm : ∀ a b : ι, ∀ σ : Equiv.Perm (Fin m),
      (P_block a b).comp (permSingle n m σ) = (permSingle n m σ).comp (P_block a b) := by
    intro a b σ
    apply LinearMap.ext; intro w
    have hmem : permSingle n m σ ∈ 𝒜 := Submodule.subset_span ⟨σ, rfl⟩
    have h1 := congrFun (congrArg (fun F => F (Pi.single b w)) (hP_comm_𝒜 _ hmem)) a
    have hdiag_single : diagMap (permSingle n m σ) (Pi.single b w) =
        Pi.single b (permSingle n m σ w) := by
      funext c
      by_cases hcb : c = b
      · subst hcb; simp [diagMap]
      · simp [diagMap, Pi.single_eq_of_ne hcb]
    simpa [LinearMap.comp_apply, P_block, diagMap, hdiag_single] using h1
  have hPblock_spanSU : ∀ a b : ι, P_block a b ∈ Submodule.span ℂ (Set.range (singleTensorRep n m)) :=
    fun a b => by
      have hmat := mem_span_matTensor_of_comm_perm n m (P_block a b) (hPblock_comm_perm a b)
      exact Submodule.span_le.mpr (by
        rintro _ ⟨M, rfl⟩
        exact matTensor_mem_spanSU n m hn M) hmat
  -- Since T commutes with SU n, T commutes with every P_block a b, hence diagMap T commutes with P
  have hT_comm_block : ∀ a b : ι, T.comp (P_block a b) = (P_block a b).comp T := by
    intro a b
    have hmem := hPblock_spanSU a b
    generalize P_block a b = X at hmem
    induction hmem using Submodule.span_induction with
    | mem x hx =>
      rcases hx with ⟨g, rfl⟩; exact hcomm g
    | zero => simp
    | add x₁ x₂ _ _ ih₁ ih₂ => simp [LinearMap.comp_add, LinearMap.add_comp, ih₁, ih₂]
    | smul c x _ ih => simp [LinearMap.comp_smul, LinearMap.smul_comp, ih]
  have hT_comm_P : (diagMap T).comp P = P.comp (diagMap T) := by
    apply LinearMap.ext; intro x; funext a
    have hx : x = ∑ b : ι, Pi.single b (x b) := by
      funext c; simp only [Finset.sum_apply, Pi.single_apply]; rw [Finset.sum_eq_single c]
      · simp
      · intro b _ hb; simp [Ne.symm hb]
      · intro h; exact absurd (Finset.mem_univ c) h
    simp only [LinearMap.comp_apply, diagMap, LinearMap.coe_mk, AddHom.coe_mk]
    conv_lhs => rw [hx, map_sum]
    conv_rhs => rw [show (fun b => T (x b)) = ∑ b : ι, Pi.single b (T (x b)) by
      funext c; simp only [Finset.sum_apply, Pi.single_apply]; rw [Finset.sum_eq_single c]
      · simp
      · intro b _ hb; simp [Ne.symm hb]
      · intro h; exact absurd (Finset.mem_univ c) h, map_sum]
    simp only [Finset.sum_apply, map_sum]
    refine Finset.sum_congr rfl fun b _ => ?_
    exact congrArg (fun F => F (x b)) (hT_comm_block a b)
  -- Apply to e = fun a => Pi.single a 1 ∈ U
  let e : ι → W := fun a => Pi.single a (1 : ℂ)
  have he_mem : e ∈ U := by
    refine Submodule.mem_map.mpr ⟨1, ?_, by funext a; rfl⟩
    have : (1 : W →ₗ[ℂ] W) = permSingle n m 1 := by
      apply LinearMap.ext; intro u; ext α; simp
    rw [this]
    exact Submodule.subset_span ⟨1, rfl⟩
  have hPe : P e = e :=
    congrArg Subtype.val (Submodule.projectionOnto_apply_left hCompl ⟨e, he_mem⟩)
  have hTe_mem : diagMap T e ∈ U := by
    have h1 := congrArg (fun F => F e) hT_comm_P
    simp only [LinearMap.comp_apply, hPe] at h1
    rw [h1]
    exact (Submodule.projectionOnto U Uperp hCompl (diagMap T e)).2
  rcases Submodule.mem_map.mp hTe_mem with ⟨A, hA, hAe⟩
  have hTeq : T = A := by
    apply LinearMap.ext; intro u
    have hu : u = ∑ a : ι, u a • Pi.single a (1 : ℂ) := by
      ext γ; simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, Pi.single_apply]
      rw [Finset.sum_eq_single γ]
      · simp
      · intro b _ hb; simp [Ne.symm hb]
      · intro h; exact absurd (Finset.mem_univ γ) h
    rw [hu, map_sum, map_sum]
    refine Finset.sum_congr rfl fun a _ => ?_
    rw [map_smul, map_smul]
    congr 1
    exact (congrFun hAe a).symm
  rw [hTeq]
  exact hA

/-- Part 4(b) of `OMA.S_mo_93454.main`: for any irreducible `SU(n)`-representation `ρ` (`n ≥ 1`),
if `Hom_{SU(n)}(V, (ℂ^n)^{⊗ m})` is nontrivial, then it is an irreducible `S_m`-representation. -/
private theorem part4b_permRepOnHom_irreducible {n d m : ℕ} (hn : 1 ≤ n)
    (ρ : SU n →* ((Fin d → ℂ) →ₗ[ℂ] (Fin d → ℂ)))
    (hirr : IsIrreducibleRep ρ)
    (hnt : Nontrivial (EquivHom ρ (singleTensorRep n m))) :
    IsIrreducibleRep (V := EquivHom ρ (singleTensorRep n m)) (permRepOnHom m ρ) := by
  classical
  refine ⟨hnt, fun U hU_inv => ?_⟩
  by_cases hUbot : U = ⊥
  · exact Or.inl hUbot
  · right
    rw [eq_top_iff]
    have ⟨f, hfU, hf0⟩ : ∃ f ∈ U, f ≠ 0 := by
      by_contra h; push Not at h
      exact hUbot (eq_bot_iff.mpr fun x hx => (Submodule.mem_bot ℂ).mpr (h x hx))
    intro g _
    -- Since ρ is irreducible and f ≠ 0, f.1 is injective
    have hker_inv : ∀ x : SU n, ∀ v ∈ LinearMap.ker f.1, ρ x v ∈ LinearMap.ker f.1 := by
      intro x v hv
      rw [LinearMap.mem_ker, f.2 x v, LinearMap.mem_ker.mp hv, map_zero]
    have hker_bot : LinearMap.ker f.1 = ⊥ := by
      rcases hirr.2 (LinearMap.ker f.1) hker_inv with hbot | htop
      · exact hbot
      · exfalso; apply hf0; apply Subtype.ext; apply LinearMap.ext; intro v
        exact LinearMap.mem_ker.mp (htop ▸ Submodule.mem_top)
    have hf_inj : Function.Injective f.1 := LinearMap.ker_eq_bot.mp hker_bot
    -- Orthogonally decompose W = range f.1 ⊕ (range f.1)⊥
    let W := SingleTensorPower n m
    let R : Submodule ℂ W := LinearMap.range f.1
    -- Reuse exists_orth_compl_pi with ι = Unit
    let eUnit : (Unit → W) ≃ₗ[ℂ] W :=
      { toFun := fun x => x ()
        invFun := fun w _ => w
        left_inv := fun x => by funext ⟨⟩; rfl
        right_inv := fun _ => rfl
        map_add' := fun _ _ => rfl
        map_smul' := fun _ _ => rfl }
    let Rpi : Submodule ℂ (Unit → W) := Submodule.map eUnit.symm.toLinearMap R
    have hComplPi := exists_orth_compl_pi Rpi
    let Rperp : Submodule ℂ W :=
      { carrier := { y | ∀ x ∈ R, hinner x y = 0 }
        add_mem' := fun {y₁ y₂} h₁ h₂ x hx => by
          have : hinner x (y₁ + y₂) = hinner x y₁ + hinner x y₂ := by
            change ∑ α, star (x α) * (y₁ α + y₂ α) = _
            simp [hinner, mul_add, Finset.sum_add_distrib]
          rw [this, h₁ x hx, h₂ x hx, add_zero]
        zero_mem' := fun x _ => by change ∑ α, star (x α) * (0 : ℂ) = 0; simp
        smul_mem' := fun c y hy x hx => by
          have : hinner x (c • y) = c * hinner x y := by
            change ∑ α, star (x α) * (c * y α) = c * ∑ α, star (x α) * y α
            rw [Finset.mul_sum]
            refine Finset.sum_congr rfl fun α _ => by ring
          rw [this, hy x hx, mul_zero] }
    have hCompl : IsCompl R Rperp := by
      have hdisj : Disjoint R Rperp := by
        rw [Submodule.disjoint_def]
        intro x hxR hxP
        exact hinner_self_eq_zero (hxP x hxR)
      have hcodisj : Codisjoint R Rperp := by
        rw [codisjoint_iff, eq_top_iff]
        intro w _
        have hmem : eUnit.symm w ∈ Rpi ⊔ _ := hComplPi.codisjoint.eq_top ▸ Submodule.mem_top
        rcases Submodule.mem_sup.mp hmem with ⟨x, hx, y, hy, hxy⟩
        have hw : w = x () + y () := by
          have := congrArg eUnit hxy; simpa [eUnit] using this.symm
        rw [hw]
        refine Submodule.add_mem_sup ?_ ?_
        · rcases Submodule.mem_map.mp hx with ⟨u, hu, rfl⟩; exact hu
        · intro u hu
          have := hy (eUnit.symm u) (Submodule.mem_map.mpr ⟨u, hu, rfl⟩)
          simpa [eUnit] using this
      exact ⟨hdisj, hcodisj⟩
    -- Both R and Rperp are SU(n)-invariant
    have hR_inv : ∀ x : SU n, ∀ w ∈ R, singleTensorRep n m x w ∈ R := by
      intro x w hw
      rcases hw with ⟨v, rfl⟩
      exact ⟨ρ x v, f.2 x v⟩
    have hRperp_inv : ∀ x : SU n, ∀ w ∈ Rperp, singleTensorRep n m x w ∈ Rperp := by
      intro x w hw u hu
      have h1 := hinner_adj (singleTensorRep n m x⁻¹) u w
      have h2 : hadj (singleTensorRep n m x⁻¹) = singleTensorRep n m x := by
        rw [hadj_singleTensorRep, inv_inv]
      rw [← h2, ← h1]
      exact hw _ (hR_inv x⁻¹ u hu)
    -- Construct B : W →ₗ[ℂ] W sending f v ↦ g v on R and 0 on Rperp
    let fEquiv : (Fin d → ℂ) ≃ₗ[ℂ] R := LinearEquiv.ofInjective f.1 hf_inj
    let B : W →ₗ[ℂ] W := g.1.comp (fEquiv.symm.toLinearMap.comp (Submodule.projectionOnto R Rperp hCompl))
    have hBf : B.comp f.1 = g.1 := by
      apply LinearMap.ext; intro v
      simp only [LinearMap.comp_apply, B]
      have hproj : Submodule.projectionOnto R Rperp hCompl (f.1 v) = ⟨f.1 v, ⟨v, rfl⟩⟩ :=
        Submodule.projectionOnto_apply_left hCompl ⟨f.1 v, ⟨v, rfl⟩⟩
      rw [hproj]
      have hsymm : fEquiv.symm ⟨f.1 v, ⟨v, rfl⟩⟩ = v := fEquiv.symm_apply_apply v
      simp [hsymm]
    have hB_comm : ∀ x : SU n, B.comp (singleTensorRep n m x) = (singleTensorRep n m x).comp B := by
      intro x
      apply LinearMap.ext; intro w
      have hsup : w ∈ R ⊔ Rperp := hCompl.codisjoint.eq_top ▸ Submodule.mem_top
      rcases Submodule.mem_sup.mp hsup with ⟨u, hu, v, hv, rfl⟩
      simp only [LinearMap.comp_apply, map_add]
      congr 1
      · rcases hu with ⟨a, rfl⟩
        rw [← f.2 x a]
        have h1 := congrArg (fun F => F (ρ x a)) hBf
        have h2 := congrArg (fun F => F a) hBf
        simp only [LinearMap.comp_apply] at h1 h2
        rw [h1, h2, g.2 x a]
      · have hv1 : B v = 0 := by
          simp only [B, LinearMap.comp_apply]
          rw [Submodule.projectionOnto_apply_right hCompl ⟨v, hv⟩, map_zero, map_zero]
        have hv2 : B (singleTensorRep n m x v) = 0 := by
          simp only [B, LinearMap.comp_apply]
          rw [Submodule.projectionOnto_apply_right hCompl ⟨_, hRperp_inv x v hv⟩, map_zero, map_zero]
        rw [hv1, hv2, map_zero]
    -- By Double Centralizer Theorem, B ∈ span(permSingle n m)
    have hB_span : B ∈ Submodule.span ℂ (Set.range (permSingle n m)) :=
      mem_span_permSingle_of_comm_SU n m hn B hB_comm
    -- Show that for every A ∈ span(permSingle n m), there exists h ∈ U with h.1 = A ∘ f.1
    have hact_mem : ∀ A : W →ₗ[ℂ] W, A ∈ Submodule.span ℂ (Set.range (permSingle n m)) →
        ∃ h ∈ U, h.1 = A.comp f.1 := by
      intro A hA
      induction hA using Submodule.span_induction with
      | mem x hx =>
        rcases hx with ⟨σ, rfl⟩
        exact ⟨permRepOnHom m ρ σ f, hU_inv σ f hfU, rfl⟩
      | zero =>
        exact ⟨0, Submodule.zero_mem U, by simp⟩
      | add x₁ x₂ _ _ ih₁ ih₂ =>
        rcases ih₁ with ⟨h₁, hh₁, heq₁⟩
        rcases ih₂ with ⟨h₂, hh₂, heq₂⟩
        exact ⟨h₁ + h₂, Submodule.add_mem U hh₁ hh₂, by
          change h₁.1 + h₂.1 = (x₁ + x₂).comp f.1
          rw [heq₁, heq₂, LinearMap.add_comp]⟩
      | smul c x _ ih =>
        rcases ih with ⟨h₁, hh₁, heq₁⟩
        exact ⟨c • h₁, Submodule.smul_mem U c hh₁, by
          change c • h₁.1 = (c • x).comp f.1
          rw [heq₁, LinearMap.smul_comp]⟩
    obtain ⟨h, hhU, hh⟩ := hact_mem B hB_span
    have hgh : g = h := Subtype.ext (hBf.symm.trans hh.symm)
    exact hgh ▸ hhU

/-! ## Section 5: Schur's Lemma, Dual Irreducibility, Part 3 (`S = 2`), and `OMA.solution` -/

/-- Schur's Lemma over `ℂ`: for two irreducible finite-dimensional representations `ρ₁, ρ₂` of `G`,
`dim_ℂ Hom_G(V₁, V₂) ≤ 1`. -/
private lemma finrank_equivHom_le_one {G V₁ V₂ : Type*} [Group G]
    [AddCommGroup V₁] [Module ℂ V₁] [FiniteDimensional ℂ V₁]
    [AddCommGroup V₂] [Module ℂ V₂] [FiniteDimensional ℂ V₂]
    {ρ₁ : G →* (V₁ →ₗ[ℂ] V₁)} {ρ₂ : G →* (V₂ →ₗ[ℂ] V₂)}
    (h₁ : IsIrreducibleRep ρ₁) (h₂ : IsIrreducibleRep ρ₂) :
    Module.finrank ℂ (EquivHom ρ₁ ρ₂) ≤ 1 := by
  by_cases hsub : Subsingleton (EquivHom ρ₁ ρ₂)
  · rw [Module.finrank_zero_of_subsingleton]; exact Nat.zero_le 1
  · rw [not_subsingleton_iff_nontrivial] at hsub
    obtain ⟨f, hf0⟩ := exists_ne (0 : EquivHom ρ₁ ρ₂)
    -- Show every g ∈ EquivHom ρ₁ ρ₂ is a scalar multiple of f
    have hspan : ∀ g : EquivHom ρ₁ ρ₂, ∃ c : ℂ, g = c • f := by
      intro g
      have hker_inv : ∀ x : G, ∀ v ∈ LinearMap.ker f.1, ρ₁ x v ∈ LinearMap.ker f.1 := by
        intro x v hv
        rw [LinearMap.mem_ker, f.2 x v, LinearMap.mem_ker.mp hv, map_zero]
      have hker_bot : LinearMap.ker f.1 = ⊥ := by
        rcases h₁.2 _ hker_inv with hbot | htop
        · exact hbot
        · exfalso; apply hf0; apply Subtype.ext; apply LinearMap.ext; intro v
          exact LinearMap.mem_ker.mp (htop ▸ Submodule.mem_top)
      have hrange_inv : ∀ x : G, ∀ w ∈ LinearMap.range f.1, ρ₂ x w ∈ LinearMap.range f.1 := by
        intro x w hw
        rcases hw with ⟨v, rfl⟩
        exact ⟨ρ₁ x v, f.2 x v⟩
      have hrange_top : LinearMap.range f.1 = ⊤ := by
        rcases h₂.2 _ hrange_inv with hbot | htop
        · exfalso; apply hf0; apply Subtype.ext; apply LinearMap.ext; intro v
          have : f.1 v ∈ (⊥ : Submodule ℂ V₂) := hbot ▸ LinearMap.mem_range_self f.1 v
          exact (Submodule.mem_bot ℂ).mp this
        · exact htop
      let e : V₁ ≃ₗ[ℂ] V₂ :=
        LinearEquiv.ofBijective f.1 ⟨LinearMap.ker_eq_bot.mp hker_bot, LinearMap.range_eq_top.mp hrange_top⟩
      let T : Module.End ℂ V₁ := e.symm.toLinearMap.comp g.1
      have hT_comm : ∀ x : G, ∀ v : V₁, T (ρ₁ x v) = ρ₁ x (T v) := by
        intro x v
        apply e.injective
        have h1 : e (T (ρ₁ x v)) = g.1 (ρ₁ x v) := e.apply_symm_apply (g.1 (ρ₁ x v))
        have h2 : e (ρ₁ x (T v)) = ρ₂ x (e (T v)) := f.2 x (T v)
        have h3 : e (T v) = g.1 v := e.apply_symm_apply (g.1 v)
        rw [h1, h2, h3, g.2 x v]
      have : Nontrivial V₁ := h₁.1
      -- Existence of a complex eigenvalue for T on finite-dimensional nontrivial V₁
      have hex_eig : ∃ c : ℂ, LinearMap.ker (T - c • LinearMap.id) ≠ ⊥ := by
        let M := Module.finrank ℂ (Module.End ℂ V₁)
        have hdep : ¬ LinearIndependent ℂ (fun k : Fin (M + 1) => T ^ k.val) := by
          intro hli
          have hle := hli.fintype_card_le_finrank
          simp only [Fintype.card_fin] at hle
          omega
        rw [Fintype.linearIndependent_iff] at hdep
        push Not at hdep
        obtain ⟨coeffs, hsum, k₀, hk₀⟩ := hdep
        let P₀ : Polynomial ℂ := ∑ k : Fin (M + 1), Polynomial.C (coeffs k) * Polynomial.X ^ k.val
        have hP₀_ne : P₀ ≠ 0 := by
          intro h0
          have hcoeff : P₀.coeff k₀.val = coeffs k₀ := by
            simp only [P₀, Polynomial.finsetSum_coeff, Polynomial.coeff_C_mul, Polynomial.coeff_X_pow]
            rw [Finset.sum_eq_single k₀]
            · simp
            · intro k _ hk; simp [Ne.symm (Fin.val_ne_of_ne hk)]
            · intro h; exact absurd (Finset.mem_univ k₀) h
          rw [h0, Polynomial.coeff_zero] at hcoeff
          exact hk₀ hcoeff.symm
        have hP₀_eval : Polynomial.aeval T P₀ = 0 := by
          simp only [P₀, map_sum, map_mul, Polynomial.aeval_C, map_pow, Polynomial.aeval_X,
            Algebra.algebraMap_eq_smul_one, smul_mul_assoc, one_mul]
          exact hsum
        suffices hind : ∀ d : ℕ, ∀ p : Polynomial ℂ, p ≠ 0 → p.natDegree ≤ d →
            Polynomial.aeval T p = 0 → ∃ c : ℂ, LinearMap.ker (T - c • LinearMap.id) ≠ ⊥ by
          exact hind P₀.natDegree P₀ hP₀_ne (le_refl _) hP₀_eval
        intro d
        induction d with
        | zero =>
          intro p hp hdeg hpae
          have hp_eq : p = Polynomial.C (p.coeff 0) :=
            Polynomial.eq_C_of_natDegree_eq_zero (Nat.eq_zero_of_le_zero hdeg)
          have hc0 : p.coeff 0 ≠ 0 := fun h0 => hp (by rw [hp_eq, h0, map_zero])
          rw [hp_eq, Polynomial.aeval_C, Algebra.algebraMap_eq_smul_one] at hpae
          obtain ⟨v, hv⟩ := exists_ne (0 : V₁)
          have h1 : (p.coeff 0) • v = 0 := by
            have := congrArg (fun F : Module.End ℂ V₁ => F v) hpae
            simpa using this
          rcases smul_eq_zero.mp h1 with h | h
          · exact absurd h hc0
          · exact absurd h hv
        | succ d ih =>
          intro p hp hdeg hpae
          by_cases hp0 : p.natDegree = 0
          · exact ih p hp (by omega) hpae
          · have hdeg_ne : p.degree ≠ 0 := by
              intro h0
              exact hp0 (Polynomial.natDegree_eq_zero_iff_degree_le_zero.mpr (le_of_eq h0))
            obtain ⟨c, hc_root⟩ := IsAlgClosed.exists_root p hdeg_ne
            obtain ⟨q, hq⟩ := Polynomial.dvd_iff_isRoot.mpr hc_root
            have hq_ne : q ≠ 0 := fun h0 => hp (by rw [hq, h0, mul_zero])
            have hq_deg : q.natDegree ≤ d := by
              have h1 : p.natDegree = (Polynomial.X - Polynomial.C c).natDegree + q.natDegree := by
                rw [hq, Polynomial.natDegree_mul (Polynomial.X_sub_C_ne_zero c) hq_ne]
              rw [Polynomial.natDegree_X_sub_C] at h1
              omega
            by_cases hqae : Polynomial.aeval T q = 0
            · exact ih q hq_ne hq_deg hqae
            · refine ⟨c, ?_⟩
              have ⟨v, hv⟩ : ∃ v : V₁, Polynomial.aeval T q v ≠ 0 := by
                by_contra h; push Not at h; exact hqae (LinearMap.ext h)
              intro hbot
              have hmem : Polynomial.aeval T q v ∈ LinearMap.ker (T - c • LinearMap.id) := by
                rw [LinearMap.mem_ker]
                have hprod : (T - c • LinearMap.id) * Polynomial.aeval T q = 0 := by
                  have h1 : Polynomial.aeval T (Polynomial.X - Polynomial.C c) = T - c • LinearMap.id := by
                    simp [Algebra.algebraMap_eq_smul_one]; rfl
                  rw [← h1, ← map_mul, ← hq]
                  exact hpae
                exact congrArg (fun F : Module.End ℂ V₁ => F v) hprod
              exact hv ((Submodule.mem_bot ℂ).mp (hbot ▸ hmem))
      obtain ⟨c, hE_ne⟩ := hex_eig
      let E : Submodule ℂ V₁ := LinearMap.ker (T - c • LinearMap.id)
      have hE_inv : ∀ x : G, ∀ v ∈ E, ρ₁ x v ∈ E := by
        intro x v hv
        rw [LinearMap.mem_ker, LinearMap.sub_apply, LinearMap.smul_apply, LinearMap.id_apply] at hv ⊢
        rw [hT_comm x v, ← map_smul, ← map_sub, hv, map_zero]
      have hE_top : E = ⊤ := by
        rcases h₁.2 E hE_inv with hbot | htop
        · exact absurd hbot hE_ne
        · exact htop
      refine ⟨c, Subtype.ext <| LinearMap.ext fun v => ?_⟩
      have hv : v ∈ E := hE_top ▸ Submodule.mem_top
      rw [LinearMap.mem_ker, LinearMap.sub_apply, LinearMap.smul_apply, LinearMap.id_apply, sub_eq_zero] at hv
      change g.1 v = c • f.1 v
      have h1 : e (T v) = e (c • v) := congrArg e hv
      rw [map_smul] at h1
      have h2 : e (T v) = g.1 v := e.apply_symm_apply (g.1 v)
      have h3 : e v = f.1 v := rfl
      rw [h2, h3] at h1
      exact h1
    -- Define surjection ℂ →ₗ[ℂ] EquivHom ρ₁ ρ₂ sending c ↦ c • f
    let φ : ℂ →ₗ[ℂ] EquivHom ρ₁ ρ₂ :=
      { toFun := fun c => c • f
        map_add' := fun a b => add_smul a b f
        map_smul' := fun a b => by simp [smul_smul] }
    have hsurj : Function.Surjective φ := fun g => by
      obtain ⟨c, rfl⟩ := hspan g; exact ⟨c, rfl⟩
    calc
      Module.finrank ℂ (EquivHom ρ₁ ρ₂) ≤ Module.finrank ℂ ℂ :=
        LinearMap.finrank_le_finrank_of_surjective hsurj
      _ = 1 := Module.finrank_self ℂ

/-- Contragredient (dual) representation on `Module.Dual ℂ V`. -/
private def dualRep {G V : Type*} [Group G] [AddCommGroup V] [Module ℂ V]
    (ρ : G →* (V →ₗ[ℂ] V)) : G →* (Module.Dual ℂ V →ₗ[ℂ] Module.Dual ℂ V) where
  toFun g :=
    { toFun := fun φ => φ.comp (ρ g⁻¹)
      map_add' := fun φ₁ φ₂ => by apply LinearMap.ext; intro v; simp
      map_smul' := fun c φ => by apply LinearMap.ext; intro v; simp }
  map_one' := by
    apply LinearMap.ext; intro φ; apply LinearMap.ext; intro v
    simp
  map_mul' g₁ g₂ := by
    apply LinearMap.ext; intro φ; apply LinearMap.ext; intro v
    simp [mul_inv_rev, Module.End.mul_apply]

/-- The dual of a finite-dimensional irreducible representation is irreducible. -/
private lemma isIrreducibleRep_dual {G V : Type*} [Group G]
    [AddCommGroup V] [Module ℂ V] [FiniteDimensional ℂ V]
    {ρ : G →* (V →ₗ[ℂ] V)} (hirr : IsIrreducibleRep ρ) :
    IsIrreducibleRep (dualRep ρ) := by
  have : Nontrivial V := hirr.1
  have hnt_dual : Nontrivial (Module.Dual ℂ V) := by
    have hpos : 0 < Module.finrank ℂ (Module.Dual ℂ V) := by
      rw [Subspace.dual_finrank_eq]; exact Module.finrank_pos
    exact Module.nontrivial_of_finrank_pos hpos
  refine ⟨hnt_dual, fun W hW_inv => ?_⟩
  let W0 : Submodule ℂ V :=
    { carrier := { v | ∀ φ ∈ W, φ v = 0 }
      add_mem' := fun {v₁ v₂} h₁ h₂ φ hφ => by rw [map_add, h₁ φ hφ, h₂ φ hφ, add_zero]
      zero_mem' := fun φ _ => map_zero φ
      smul_mem' := fun c v hv φ hφ => by rw [map_smul, hv φ hφ, smul_zero] }
  have hW0_inv : ∀ g : G, ∀ v ∈ W0, ρ g v ∈ W0 := by
    intro g v hv φ hφ
    have hmem : dualRep ρ g⁻¹ φ ∈ W := hW_inv g⁻¹ φ hφ
    have h0 := hv (dualRep ρ g⁻¹ φ) hmem
    simpa [dualRep] using h0
  rcases hirr.2 W0 hW0_inv with hbot | htop
  · right
    -- Evaluation map V →ₗ[ℂ] Module.Dual ℂ W is injective because W0 = ⊥
    let ev : V →ₗ[ℂ] Module.Dual ℂ W :=
      { toFun := fun v =>
          { toFun := fun φ => φ.1 v
            map_add' := fun φ₁ φ₂ => rfl
            map_smul' := fun c φ => rfl }
        map_add' := fun v₁ v₂ => by apply LinearMap.ext; intro φ; exact map_add φ.1 v₁ v₂
        map_smul' := fun c v => by apply LinearMap.ext; intro φ; exact map_smul φ.1 c v }
    have hev_inj : Function.Injective ev := by
      rw [← LinearMap.ker_eq_bot, Submodule.eq_bot_iff]
      intro v hv
      have hvW0 : v ∈ W0 := fun φ hφ => by
        have := congrArg (fun F : Module.Dual ℂ W => F ⟨φ, hφ⟩) (LinearMap.mem_ker.mp hv)
        simpa [ev] using this
      exact (Submodule.mem_bot ℂ).mp (hbot ▸ hvW0)
    have hle1 : Module.finrank ℂ V ≤ Module.finrank ℂ W := by
      calc
        Module.finrank ℂ V ≤ Module.finrank ℂ (Module.Dual ℂ W) :=
          LinearMap.finrank_le_finrank_of_injective hev_inj
        _ = Module.finrank ℂ W := Subspace.dual_finrank_eq
    have hle2 : Module.finrank ℂ W ≤ Module.finrank ℂ (Module.Dual ℂ V) := Submodule.finrank_le W
    have hdual_eq : Module.finrank ℂ (Module.Dual ℂ V) = Module.finrank ℂ V := Subspace.dual_finrank_eq
    exact Submodule.eq_top_of_finrank_eq (by omega)
  · left
    rw [Submodule.eq_bot_iff]
    intro φ hφ
    apply LinearMap.ext; intro v
    exact (htop ▸ Submodule.mem_top : v ∈ W0) φ hφ

/-- For two irreducible finite-dimensional representations `σ 0, σ 1` of a group `G`,
the diagonal `G`-invariant subspace of `E 0 ⊗ E 1` embeds into `Hom_G((E 0)*, E 1)`, hence has
dimension `≤ 1` by Schur's Lemma. -/
private lemma finrank_piTensor2_invariants_le_one {G : Type*} [Group G]
    (E : Fin 2 → Type*) [∀ i, AddCommGroup (E i)] [∀ i, Module ℂ (E i)]
    [∀ i, FiniteDimensional ℂ (E i)]
    (σ : ∀ i : Fin 2, G →* (E i →ₗ[ℂ] E i))
    (h₀ : IsIrreducibleRep (σ 0)) (h₁ : IsIrreducibleRep (σ 1))
    (K : Submodule ℂ (PiTensorProduct ℂ E))
    (hK : ∀ s ∈ K, ∀ g : G, PiTensorProduct.map (fun i => σ i g) s = s) :
    Module.finrank ℂ K ≤ 1 := by
  let toMulti : MultilinearMap ℂ E (Module.Dual ℂ (E 0) →ₗ[ℂ] E 1) :=
    { toFun := fun f =>
        { toFun := fun φ => φ (f 0) • f 1
          map_add' := fun φ₁ φ₂ => by simp [add_smul]
          map_smul' := fun c φ => by simp [smul_smul] }
      map_update_add' := fun f i x y => by
        apply LinearMap.ext; intro φ
        fin_cases i
        · simp [add_smul]
        · simp [smul_add]
      map_update_smul' := fun f i c x => by
        apply LinearMap.ext; intro φ
        fin_cases i
        · simp [smul_smul]
        · simp [smul_smul, mul_comm] }
  let Φ : PiTensorProduct ℂ E →ₗ[ℂ] (Module.Dual ℂ (E 0) →ₗ[ℂ] E 1) :=
    PiTensorProduct.lift toMulti
  let b0 := Module.finBasis ℂ (E 0)
  let mkPair : E 0 → E 1 → (∀ i : Fin 2, E i) := fun a b i =>
    match i with
    | ⟨0, _⟩ => a
    | ⟨1, _⟩ => b
  have hmk_upd1 : ∀ (a : E 0) (b b' : E 1), mkPair a b' = Function.update (mkPair a b) 1 b' := by
    intro a b b'; funext i; fin_cases i <;> rfl
  have hmk_upd0 : ∀ (a a' : E 0) (b : E 1), mkPair a' b = Function.update (mkPair a b) 0 a' := by
    intro a a' b; funext i; fin_cases i <;> rfl
  have heq_mk : ∀ f : ∀ i : Fin 2, E i, f = mkPair (f 0) (f 1) := by
    intro f; funext i; fin_cases i <;> rfl
  let Ψ : (Module.Dual ℂ (E 0) →ₗ[ℂ] E 1) →ₗ[ℂ] PiTensorProduct ℂ E :=
    { toFun := fun T =>
        ∑ k : Fin (Module.finrank ℂ (E 0)),
          PiTensorProduct.tprod ℂ (mkPair (b0 k) (T (b0.dualBasis k)))
      map_add' := fun T₁ T₂ => by
        rw [← Finset.sum_add_distrib]
        refine Finset.sum_congr rfl fun k _ => ?_
        rw [LinearMap.add_apply, hmk_upd1 (b0 k) (T₁ (b0.dualBasis k)),
          MultilinearMap.map_update_add, ← hmk_upd1, ← hmk_upd1]
      map_smul' := fun c T => by
        rw [RingHom.id_apply, Finset.smul_sum]
        refine Finset.sum_congr rfl fun k _ => ?_
        rw [LinearMap.smul_apply, hmk_upd1 (b0 k) (T (b0.dualBasis k)),
          MultilinearMap.map_update_smul, ← hmk_upd1] }
  have hΨΦ : ∀ s : PiTensorProduct ℂ E, Ψ (Φ s) = s := by
    intro s
    induction s using PiTensorProduct.induction_on with
    | smul_tprod r f =>
      simp only [map_smul]
      congr 1
      simp only [Φ, Ψ, PiTensorProduct.lift.tprod, LinearMap.coe_mk, AddHom.coe_mk, toMulti,
        MultilinearMap.coe_mk]
      have hterm : ∀ k : Fin (Module.finrank ℂ (E 0)),
          PiTensorProduct.tprod ℂ (mkPair (b0 k) ((b0.dualBasis k (f 0)) • f 1)) =
          PiTensorProduct.tprod ℂ (Function.update (mkPair (f 0) (f 1)) 0 ((b0.dualBasis k (f 0)) • b0 k)) := by
        intro k
        rw [hmk_upd1 (b0 k) (f 1), MultilinearMap.map_update_smul, ← hmk_upd1,
          ← hmk_upd0 (f 0) ((b0.dualBasis k (f 0)) • b0 k) (f 1),
          hmk_upd0 (b0 k) ((b0.dualBasis k (f 0)) • b0 k) (f 1),
          MultilinearMap.map_update_smul, ← hmk_upd0]
      simp_rw [hterm]
      rw [← MultilinearMap.map_update_sum]
      have hsum0 : ∑ k : Fin (Module.finrank ℂ (E 0)), (b0.dualBasis k (f 0)) • b0 k = f 0 := by
        conv_rhs => rw [← b0.sum_repr (f 0)]
        refine Finset.sum_congr rfl fun k _ => ?_
        congr 1
        rw [← b0.sum_repr (f 0), map_sum]
        simp only [map_smul, smul_eq_mul]
        rw [Finset.sum_eq_single k]
        · simp
        · intro j _ hjk; simp [hjk]
        · intro h; exact absurd (Finset.mem_univ k) h
      rw [hsum0, ← hmk_upd0, ← heq_mk f]
    | add x y hx hy => simp [map_add, hx, hy]
  have hΦ_inj : Function.Injective Φ := Function.LeftInverse.injective hΨΦ
  have hΦ_equiv : ∀ (s : K) (g : G) (φ : Module.Dual ℂ (E 0)),
      Φ s.1 (dualRep (σ 0) g φ) = σ 1 g (Φ s.1 φ) := by
    intro s g φ
    have hperm : ∀ t : PiTensorProduct ℂ E,
        Φ (PiTensorProduct.map (fun i => σ i g⁻¹) t) φ =
          σ 1 g⁻¹ (Φ t (dualRep (σ 0) g φ)) := by
      intro t
      induction t using PiTensorProduct.induction_on with
      | smul_tprod r f =>
        simp only [map_smul, PiTensorProduct.map_tprod, LinearMap.smul_apply, Φ,
          PiTensorProduct.lift.tprod, toMulti, MultilinearMap.coe_mk, LinearMap.coe_mk,
          AddHom.coe_mk, dualRep, MonoidHom.coe_mk, OneHom.coe_mk, LinearMap.comp_apply]
      | add x y hx hy => simp [map_add, hx, hy]
    have hs_inv : PiTensorProduct.map (fun i => σ i g⁻¹) s.1 = s.1 := hK s.1 s.2 g⁻¹
    have h1 := hperm s.1
    rw [hs_inv] at h1
    have h2 := congrArg (σ 1 g) h1
    have hcancel : σ 1 g (σ 1 g⁻¹ (Φ s.1 (dualRep (σ 0) g φ))) =
        Φ s.1 (dualRep (σ 0) g φ) := by
      change (σ 1 g * σ 1 g⁻¹) _ = _
      rw [← map_mul, mul_inv_cancel, map_one, Module.End.one_apply]
    rw [hcancel] at h2
    exact h2.symm
  let ιK : K →ₗ[ℂ] EquivHom (dualRep (σ 0)) (σ 1) :=
    { toFun := fun s => ⟨Φ s.1, hΦ_equiv s⟩
      map_add' := fun s₁ s₂ => by apply Subtype.ext; exact map_add Φ s₁.1 s₂.1
      map_smul' := fun c s => by apply Subtype.ext; exact map_smul Φ c s.1 }
  have hιK_inj : Function.Injective ιK := fun s₁ s₂ h =>
    Subtype.ext (hΦ_inj (congrArg Subtype.val h))
  calc
    Module.finrank ℂ K
        ≤ Module.finrank ℂ (EquivHom (dualRep (σ 0)) (σ 1)) :=
          LinearMap.finrank_le_finrank_of_injective hιK_inj
    _ ≤ 1 := finrank_equivHom_le_one (isIrreducibleRep_dual h₀) h₁

/-- Part 3 of `OMA.S_mo_93454.main`: for `S = 2`, `Sym^m(ℂ^{N₁} ⊗ ℂ^{N₂})` is multiplicity-free. -/
private theorem part3_S2_mult_free (N d : Fin 2 → ℕ) (hN : ∀ i, 1 ≤ N i) (m : ℕ)
    (ρ : ∀ i : Fin 2, SU (N i) →* ((Fin (d i) → ℂ) →ₗ[ℂ] (Fin (d i) → ℂ)))
    (hirr : ∀ i, IsIrreducibleRep (ρ i)) :
    Module.finrank ℂ (EquivHom (prodRep ρ) (symRep N m)) ≤ 1 := by
  rw [(kroneckerEquiv m ρ).finrank_eq]
  let E : Fin 2 → Type := fun i => EquivHom (ρ i) (singleTensorRep (N i) m)
  by_cases hnt0 : Nontrivial (E 0)
  · by_cases hnt1 : Nontrivial (E 1)
    · have hirr0 : IsIrreducibleRep (V := E 0) (permRepOnHom m (ρ 0)) :=
        part4b_permRepOnHom_irreducible (hN 0) (ρ 0) (hirr 0) hnt0
      have hirr1 : IsIrreducibleRep (V := E 1) (permRepOnHom m (ρ 1)) :=
        part4b_permRepOnHom_irreducible (hN 1) (ρ 1) (hirr 1) hnt1
      exact finrank_piTensor2_invariants_le_one E (fun i => permRepOnHom m (ρ i))
        hirr0 hirr1 (KroneckerSpace ρ m) (fun s hs g => hs g)
    · rw [not_nontrivial_iff_subsingleton] at hnt1
      have hsub : Subsingleton (KroneckerSpace ρ m) := by
        refine ⟨fun s₁ s₂ => Subtype.ext ?_⟩
        have hzero : ∀ t : PiTensorProduct ℂ E, t = 0 := fun t => by
          induction t using PiTensorProduct.induction_on with
          | smul_tprod r f =>
            have hf1 : f 1 = 0 := Subsingleton.elim (f 1) 0
            have hupd : f = Function.update f 1 0 := by
              funext i; fin_cases i
              · simp
              · simpa using hf1
            rw [hupd, MultilinearMap.map_update_zero, smul_zero]
          | add x y hx hy => rw [hx, hy, add_zero]
        exact (hzero s₁.1).trans (hzero s₂.1).symm
      rw [Module.finrank_zero_of_subsingleton]; exact Nat.zero_le 1
  · rw [not_nontrivial_iff_subsingleton] at hnt0
    have hsub : Subsingleton (KroneckerSpace ρ m) := by
      refine ⟨fun s₁ s₂ => Subtype.ext ?_⟩
      have hzero : ∀ t : PiTensorProduct ℂ E, t = 0 := fun t => by
        induction t using PiTensorProduct.induction_on with
        | smul_tprod r f =>
          have hf0 : f 0 = 0 := Subsingleton.elim (f 0) 0
          have hupd : f = Function.update f 0 0 := by
            funext i; fin_cases i
            · simpa using hf0
            · simp
          rw [hupd, MultilinearMap.map_update_zero, smul_zero]
        | add x y hx hy => rw [hx, hy, add_zero]
      exact (hzero s₁.1).trans (hzero s₂.1).symm
    rw [Module.finrank_zero_of_subsingleton]; exact Nat.zero_le 1

/-- Complete assembly of `OMA.S_mo_93454.main`. -/
private theorem main_proof : type_of% @OMA.S_mo_93454.main := by
  refine ⟨part1_not_mult_free, part2_sym_S1_irreducible, part3_S2_mult_free, ?_⟩
  intro S N d hN m ρ
  exact ⟨⟨kroneckerEquiv m ρ⟩, fun i hirr hnt =>
    part4b_permRepOnHom_irreducible (hN i) (ρ i) hirr hnt⟩

end OMA.P_mo_93454

theorem oma_root_main_mo_93454 : type_of% @OMA.S_mo_93454.main := OMA.P_mo_93454.main_proof

/-! ## Step mo-93454.R1.H3: the root's parts 1 and 3. -/

theorem OMA.solution : OMA.R_mo_93454_R1.H3 := by
  first
  | exact ⟨oma_root_main_mo_93454.1, oma_root_main_mo_93454.2.2.1⟩
  | exact And.intro oma_root_main_mo_93454.1 oma_root_main_mo_93454.2.2.1
