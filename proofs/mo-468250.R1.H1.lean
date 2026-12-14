import OMAReductions.R_mo_468250_R1
import Mathlib.Analysis.Polynomial.MahlerMeasure
import Mathlib.FieldTheory.Separable
import Mathlib.LinearAlgebra.Vandermonde
import Mathlib.RingTheory.Polynomial.Resultant.Basic

/-!
# Mahler's Root-Separation Bound (`mo-468250.R1.H1`)

We prove that for every integer polynomial `p` of degree `d ≥ 3` and height `≤ H` (`0 < H`)
that is irreducible over `ℚ`, any two distinct complex roots `z ≠ w` satisfy
`((d + 1) * H) ^ (-(2 * d)) < ‖z - w‖`.

## Proof outline
1. **Discriminant–Vandermonde identity**: Since `p` is irreducible over `ℚ` (char 0), it is
   separable, so its complex roots `α : Fin d → ℂ` are distinct and we can arrange `α 0 = z`,
   `α 1 = w`. Relating `Polynomial.resultant p p.derivative` both to `p.discr` (over `ℤ`) and
   to `∏ i, p'(α i)` (over `ℂ`) yields `(p.discr : ℂ) = a ^ (2 * d - 2) * (det V) ^ 2` where
   `a = p.leadingCoeff` and `V = Matrix.vandermonde α`. Because `p.discr ∈ ℤ \ {0}`, we obtain
   `1 ≤ ‖(a : ℂ)‖ ^ (d - 1) * ‖V.det‖`.
2. **Modified Vandermonde & Leibniz bound**: Subtracting row `1` from row `0` in `V` factors
   out `z - w`, leaving a matrix `W` whose determinant is bounded via the Leibniz expansion by
   `d! * d * (max 1 ‖w‖) ^ (d - 2) * (∏ i, max 1 ‖α i‖) ^ (d - 1)`.
3. **Mahler measure & Landau's inequality**: Multiplying by `‖(a : ℂ)‖ ^ (d - 1)` turns the
   root product into `M(p) ^ (d - 1)` and `max 1 ‖w‖ ≤ M(p)`, giving
   `1 ≤ ‖z - w‖ * d! * d * M(p) ^ (2 * d - 3)`. Landau's inequality `M(p) ≤ √(d + 1) * H`
   and `d! ≤ d ^ d < (d + 1) ^ d` then yield `d! * d * M(p) ^ (2 * d - 3) < ((d + 1) * H) ^ (2 * d)`.
-/

-- Credit: @Typelin

open Polynomial Matrix Finset

private lemma sum_card_Ioi (d : ℕ) :
    ∑ i : Fin d, (Finset.Ioi i).card = d * (d - 1) / 2 := by
  induction d with
  | zero => simp
  | succ n ih =>
    rw [Fin.sum_univ_succ]
    have h0 : (Finset.Ioi (0 : Fin (n + 1))).card = n := by simp
    have hsucc : ∀ i : Fin n, (Finset.Ioi i.succ).card = (Finset.Ioi i).card := by
      intro i
      simp only [Fin.card_Ioi, Fin.val_succ]
      omega
    simp_rw [h0, hsucc, ih]
    have hmul : (n + 1) * n = 2 * n + n * (n - 1) := by
      cases n with
      | zero => simp
      | succ k => simp only [Nat.add_sub_cancel]; ring
    rw [Nat.add_sub_cancel, hmul, Nat.mul_add_div (by norm_num : 0 < 2)]

private lemma prod_off_diag_sub_eq_vandermonde_sq {d : ℕ} (α : Fin d → ℂ) :
    ∏ i : Fin d, ∏ j ∈ Finset.univ.erase i, (α i - α j) =
      (-1 : ℂ) ^ (d * (d - 1) / 2) * (Matrix.vandermonde α).det ^ 2 := by
  have hcompl : ∀ i : Fin d, Finset.univ.erase i = ({i}ᶜ : Finset (Fin d)) := by
    intro i; ext j; simp [ne_comm]
  simp_rw [hcompl]
  rw [← Finset.prod_prod_Ioi_mul_eq_prod_prod_off_diag (fun j i => α i - α j)]
  have hpair : ∀ i : Fin d, ∀ j ∈ Finset.Ioi i,
      (α i - α j) * (α j - α i) = (-1 : ℂ) * (α j - α i) ^ 2 := by
    intro i j _; ring
  calc
    ∏ i : Fin d, ∏ j ∈ Finset.Ioi i, (α i - α j) * (α j - α i)
        = ∏ i : Fin d, ∏ j ∈ Finset.Ioi i, ((-1 : ℂ) * (α j - α i) ^ 2) := by
          refine Finset.prod_congr rfl fun i _ => Finset.prod_congr rfl fun j hj => hpair i j hj
    _ = (∏ i : Fin d, ∏ _j ∈ Finset.Ioi i, (-1 : ℂ)) *
          (∏ i : Fin d, ∏ j ∈ Finset.Ioi i, (α j - α i) ^ 2) := by
          simp_rw [Finset.prod_mul_distrib]
    _ = (-1 : ℂ) ^ (d * (d - 1) / 2) * (Matrix.vandermonde α).det ^ 2 := by
          congr 1
          · simp only [Finset.prod_const, Finset.prod_pow_eq_pow_sum, sum_card_Ioi]
          · rw [Matrix.det_vandermonde, ← Finset.prod_pow]
            refine Finset.prod_congr rfl fun i _ => ?_
            rw [← Finset.prod_pow]

private lemma multiset_map_prod_ofFn {d : ℕ} {R : Type*} [CommMonoid R]
    (α : Fin d → ℂ) (f : ℂ → R) :
    ((List.ofFn α : Multiset ℂ).map f).prod = ∏ i : Fin d, f (α i) := by
  rw [Multiset.map_coe, Multiset.prod_coe, List.map_ofFn, List.prod_ofFn]
  rfl

private lemma discr_eq_leadingCoeff_pow_mul_vandermonde_sq {d : ℕ} {p : Polynomial ℤ}
    (hd : 0 < d) (hdeg : p.natDegree = d) (α : Fin d → ℂ)
    (hroots : (List.ofFn α : Multiset ℂ) = (p.map (Int.castRingHom ℂ)).roots) :
    (p.discr : ℂ) = (p.leadingCoeff : ℂ) ^ (2 * d - 2) * (Matrix.vandermonde α).det ^ 2 := by
  set pC : Polynomial ℂ := p.map (Int.castRingHom ℂ)
  have hp0 : p ≠ 0 := by
    intro h0; rw [h0, Polynomial.natDegree_zero] at hdeg; omega
  have ha0 : p.leadingCoeff ≠ 0 := Polynomial.leadingCoeff_ne_zero.mpr hp0
  have ha0C : (p.leadingCoeff : ℂ) ≠ 0 := Int.cast_ne_zero.mpr ha0
  have hpC_deg : pC.natDegree = d := by
    rw [Polynomial.natDegree_map_eq_of_injective Int.cast_injective, hdeg]
  have hpC_lc : pC.leadingCoeff = (p.leadingCoeff : ℂ) := by
    rw [Polynomial.leadingCoeff_map_of_injective Int.cast_injective]; rfl
  have hsplit : pC.Splits := IsAlgClosed.splits pC
  have hpC_prod : pC = Polynomial.C (p.leadingCoeff : ℂ) * ∏ i : Fin d, (X - Polynomial.C (α i)) := by
    conv_lhs => rw [hsplit.eq_prod_roots, hpC_lc, ← hroots]
    rw [multiset_map_prod_ofFn]
  have hderiv_eval : ∀ i : Fin d,
      pC.derivative.eval (α i) =
        (p.leadingCoeff : ℂ) * ∏ j ∈ Finset.univ.erase i, (α i - α j) := by
    intro i
    rw [hpC_prod, Polynomial.derivative_C_mul, Polynomial.derivative_prod_finset,
      Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_finsetSum]
    congr 1
    rw [Finset.sum_eq_single i]
    · simp [Polynomial.eval_prod]
    · intro k _ hki
      rw [Polynomial.eval_mul, Polynomial.eval_prod]
      have hzero : ∏ j ∈ Finset.univ.erase k, (X - Polynomial.C (α j)).eval (α i) = 0 :=
        Finset.prod_eq_zero (Finset.mem_erase.mpr ⟨hki.symm, Finset.mem_univ i⟩) (by simp)
      rw [hzero, zero_mul]
    · intro hi; exact absurd (Finset.mem_univ i) hi
  have hprod_deriv :
      (pC.roots.map pC.derivative.eval).prod =
        (p.leadingCoeff : ℂ) ^ d *
          ((-1 : ℂ) ^ (d * (d - 1) / 2) * (Matrix.vandermonde α).det ^ 2) := by
    rw [← hroots, multiset_map_prod_ofFn]
    simp_rw [hderiv_eval]
    rw [Finset.prod_mul_distrib, Finset.prod_const, Finset.card_fin,
      prod_off_diag_sub_eq_vandermonde_sq]
  have hres_int := Polynomial.resultant_deriv (f := p) (by
    rw [Polynomial.degree_eq_natDegree hp0]; exact_mod_cast (hdeg ▸ hd))
  rw [hdeg] at hres_int
  have hres_C : pC.resultant pC.derivative d (d - 1) =
      (-1 : ℂ) ^ (d * (d - 1) / 2) * (p.leadingCoeff : ℂ) * (p.discr : ℂ) := by
    have hmap := congrArg (Int.castRingHom ℂ) hres_int
    rw [← Polynomial.resultant_map_map, ← Polynomial.derivative_map] at hmap
    simpa [pC] using hmap
  have hres_eval : pC.resultant pC.derivative d (d - 1) =
      (p.leadingCoeff : ℂ) ^ (d - 1) * (pC.roots.map pC.derivative.eval).prod := by
    have := Polynomial.resultant_eq_prod_eval pC pC.derivative (d - 1)
      (by rw [← hpC_deg]; exact Polynomial.natDegree_derivative_le pC) hsplit
    rwa [hpC_deg, hpC_lc] at this
  have hcomb :
      (-1 : ℂ) ^ (d * (d - 1) / 2) * (p.leadingCoeff : ℂ) * (p.discr : ℂ) =
        (-1 : ℂ) ^ (d * (d - 1) / 2) * (p.leadingCoeff : ℂ) *
          ((p.leadingCoeff : ℂ) ^ (2 * d - 2) * (Matrix.vandermonde α).det ^ 2) := by
    rw [← hres_C, hres_eval, hprod_deriv]
    have hexp : (d - 1) + d = 1 + (2 * d - 2) := by omega
    have hpow : (p.leadingCoeff : ℂ) ^ (d - 1) * (p.leadingCoeff : ℂ) ^ d =
        (p.leadingCoeff : ℂ) * (p.leadingCoeff : ℂ) ^ (2 * d - 2) := by
      rw [← pow_add, hexp, pow_add, pow_one]
    calc
      (p.leadingCoeff : ℂ) ^ (d - 1) *
          ((p.leadingCoeff : ℂ) ^ d *
            ((-1 : ℂ) ^ (d * (d - 1) / 2) * (Matrix.vandermonde α).det ^ 2))
          = ((p.leadingCoeff : ℂ) ^ (d - 1) * (p.leadingCoeff : ℂ) ^ d) *
              ((-1 : ℂ) ^ (d * (d - 1) / 2) * (Matrix.vandermonde α).det ^ 2) := by ring
      _ = ((p.leadingCoeff : ℂ) * (p.leadingCoeff : ℂ) ^ (2 * d - 2)) *
              ((-1 : ℂ) ^ (d * (d - 1) / 2) * (Matrix.vandermonde α).det ^ 2) := by rw [hpow]
      _ = (-1 : ℂ) ^ (d * (d - 1) / 2) * (p.leadingCoeff : ℂ) *
              ((p.leadingCoeff : ℂ) ^ (2 * d - 2) * (Matrix.vandermonde α).det ^ 2) := by ring
  have hfac_ne : (-1 : ℂ) ^ (d * (d - 1) / 2) * (p.leadingCoeff : ℂ) ≠ 0 :=
    mul_ne_zero (pow_ne_zero _ (by norm_num)) ha0C
  exact mul_left_cancel₀ hfac_ne hcomb

private lemma exists_root_enum {d : ℕ} {p : Polynomial ℤ} (hd : 2 ≤ d)
    (hdeg : p.natDegree = d) (hirr : Irreducible (p.map (Int.castRingHom ℚ)))
    {z w : ℂ} (hzw : z ≠ w)
    (hz : p.eval₂ (Int.castRingHom ℂ) z = 0)
    (hw : p.eval₂ (Int.castRingHom ℂ) w = 0) :
    ∃ α : Fin d → ℂ,
      α ⟨0, by omega⟩ = z ∧ α ⟨1, by omega⟩ = w ∧
      Function.Injective α ∧
      (List.ofFn α : Multiset ℂ) = (p.map (Int.castRingHom ℂ)).roots := by
  set pQ : Polynomial ℚ := p.map (Int.castRingHom ℚ)
  set pC : Polynomial ℂ := p.map (Int.castRingHom ℂ)
  have hpC_eq : pC = pQ.map (algebraMap ℚ ℂ) := by
    dsimp [pC, pQ]
    rw [Polynomial.map_map]
    congr 1
  have hsep : pC.Separable := by
    rw [hpC_eq]
    exact hirr.separable.map
  have hnodup : pC.roots.Nodup := Polynomial.nodup_roots hsep
  have hp0 : p ≠ 0 := by
    intro h0; rw [h0, Polynomial.natDegree_zero] at hdeg; omega
  have hpC0 : pC ≠ 0 :=
    (Polynomial.map_ne_zero_iff Int.cast_injective).mpr hp0
  have hcard : pC.roots.card = d := by
    rw [← (IsAlgClosed.splits pC).natDegree_eq_card_roots,
      Polynomial.natDegree_map_eq_of_injective Int.cast_injective, hdeg]
  have hz_mem : z ∈ pC.roots := by
    rw [Polynomial.mem_roots hpC0, Polynomial.IsRoot.def, Polynomial.eval_map]
    exact hz
  have hw_mem : w ∈ pC.roots := by
    rw [Polynomial.mem_roots hpC0, Polynomial.IsRoot.def, Polynomial.eval_map]
    exact hw
  have hw_mem_erase : w ∈ pC.roots.erase z :=
    (Multiset.mem_erase_of_ne hzw.symm).mpr hw_mem
  let rest : Multiset ℂ := (pC.roots.erase z).erase w
  let L : List ℂ := z :: w :: rest.toList
  have hL_coe : (L : Multiset ℂ) = pC.roots := by
    change z ::ₘ w ::ₘ (rest.toList : Multiset ℂ) = pC.roots
    rw [Multiset.coe_toList, Multiset.cons_erase hw_mem_erase, Multiset.cons_erase hz_mem]
  have hL_len : L.length = d := by
    have hcard_L : (L : Multiset ℂ).card = L.length := Multiset.coe_card L
    rw [hL_coe, hcard] at hcard_L
    exact hcard_L.symm
  have hL_nodup : L.Nodup := by
    rw [← Multiset.coe_nodup, hL_coe]
    exact hnodup
  let α : Fin d → ℂ := fun i => L[i.1]'(by omega)
  refine ⟨α, rfl, rfl, ?_, ?_⟩
  · intro i j hij
    have := (List.Nodup.getElem_inj_iff hL_nodup).mp hij
    exact Fin.ext this
  · have hofFn : List.ofFn α = L := by
      refine List.ext_getElem (by simp [hL_len]) fun i hi1 hi2 => ?_
      simp [α]
    rw [hofFn, hL_coe]

private lemma norm_vandermonde_det_le {d : ℕ} (hd : 2 ≤ d) (α : Fin d → ℂ) :
    ‖(Matrix.vandermonde α).det‖ ≤
      ‖α ⟨0, by omega⟩ - α ⟨1, by omega⟩‖ *
        ((d.factorial : ℝ) * (d : ℝ) *
          (max 1 ‖α ⟨1, by omega⟩‖) ^ (d - 2) *
          (∏ i : Fin d, max 1 ‖α i‖) ^ (d - 1)) := by
  let i0 : Fin d := ⟨0, by omega⟩
  let i1 : Fin d := ⟨1, by omega⟩
  have h01 : i0 ≠ i1 := by simp [i0, i1, Fin.ext_iff]
  let z : ℂ := α i0
  let w : ℂ := α i1
  let V : Matrix (Fin d) (Fin d) ℂ := Matrix.vandermonde α
  let W : Matrix (Fin d) (Fin d) ℂ := Matrix.of fun i j =>
    if i = i0 then ∑ r ∈ Finset.range (j : ℕ), z ^ r * w ^ ((j : ℕ) - 1 - r)
    else α i ^ (j : ℕ)
  have hV_eq : V.updateRow i0 (V i0 + (-1 : ℂ) • V i1) =
      W.updateRow i0 ((z - w) • W i0) := by
    ext i j
    by_cases hi : i = i0
    · subst hi
      simp only [Matrix.updateRow_self, Pi.add_apply, Pi.smul_apply, smul_eq_mul,
        neg_one_mul, ← sub_eq_add_neg, V, W, Matrix.vandermonde_apply, Matrix.of_apply,
        ↓reduceIte, z, w]
      rw [mul_comm, geom_sum₂_mul]
    · simp [V, W, hi]
  have hdet_V : V.det = (z - w) * W.det := by
    have h1 : (V.updateRow i0 (V i0 + (-1 : ℂ) • V i1)).det = V.det :=
      Matrix.det_updateRow_add_smul_self V h01 (-1)
    have h2 : (W.updateRow i0 ((z - w) • W i0)).det = (z - w) * W.det := by
      rw [Matrix.det_updateRow_smul, Matrix.updateRow_eq_self]
    rw [← h1, hV_eq, h2]
  rw [show (Matrix.vandermonde α).det = V.det from rfl, hdet_V, norm_mul]
  gcongr
  let m : Fin d → ℝ := fun i => max 1 ‖α i‖
  have hm1 : ∀ i, (1 : ℝ) ≤ m i := fun i => le_max_left 1 ‖α i‖
  have hm0 : ∀ i, (0 : ℝ) ≤ m i := fun i => le_trans zero_le_one (hm1 i)
  have hnorm_le_m : ∀ i, ‖α i‖ ≤ m i := fun i => le_max_right 1 ‖α i‖
  let B : Fin d → ℝ := fun i =>
    if i = i0 then (d : ℝ) * m i0 ^ (d - 1) * m i1 ^ (d - 2)
    else m i ^ (d - 1)
  have hB_nonneg : ∀ i, 0 ≤ B i := by
    intro i
    dsimp [B]
    split_ifs <;> positivity
  have hW_le : ∀ i j : Fin d, ‖W i j‖ ≤ B i := by
    intro i j
    by_cases hi : i = i0
    · subst hi
      simp only [W, B, Matrix.of_apply, ↓reduceIte]
      have hj_le : (j : ℕ) ≤ d - 1 := Nat.le_sub_one_of_lt j.2
      calc
        ‖∑ r ∈ Finset.range (j : ℕ), z ^ r * w ^ ((j : ℕ) - 1 - r)‖
            ≤ ∑ r ∈ Finset.range (j : ℕ), ‖z ^ r * w ^ ((j : ℕ) - 1 - r)‖ :=
              norm_sum_le _ _
        _ ≤ ∑ _r ∈ Finset.range (j : ℕ), (m i0 ^ (d - 1) * m i1 ^ (d - 2)) := by
              refine Finset.sum_le_sum fun r hr => ?_
              have hr_lt : r < (j : ℕ) := Finset.mem_range.mp hr
              rw [norm_mul, norm_pow, norm_pow]
              have h1 : ‖z‖ ^ r ≤ m i0 ^ (d - 1) :=
                (pow_le_pow_left₀ (norm_nonneg _) (hnorm_le_m i0) r).trans
                  (pow_le_pow_right₀ (hm1 i0) (by omega))
              have h2 : ‖w‖ ^ ((j : ℕ) - 1 - r) ≤ m i1 ^ (d - 2) :=
                (pow_le_pow_left₀ (norm_nonneg _) (hnorm_le_m i1) _).trans
                  (pow_le_pow_right₀ (hm1 i1) (by omega))
              exact mul_le_mul h1 h2 (by positivity) (by positivity)
        _ = ((j : ℕ) : ℝ) * (m i0 ^ (d - 1) * m i1 ^ (d - 2)) := by
              simp [nsmul_eq_mul]
        _ ≤ (d : ℝ) * (m i0 ^ (d - 1) * m i1 ^ (d - 2)) := by
              gcongr; exact_mod_cast (le_of_lt j.2)
        _ = (d : ℝ) * m i0 ^ (d - 1) * m i1 ^ (d - 2) := by ring
    · simp only [W, B, Matrix.of_apply, hi, ↓reduceIte, norm_pow]
      exact (pow_le_pow_left₀ (norm_nonneg _) (hnorm_le_m i) _).trans
        (pow_le_pow_right₀ (hm1 i) (Nat.le_sub_one_of_lt j.2))
  have hprod_B : ∏ i : Fin d, B i =
      (d : ℝ) * m i1 ^ (d - 2) * (∏ i : Fin d, m i) ^ (d - 1) := by
    rw [← Finset.mul_prod_erase Finset.univ B (Finset.mem_univ i0)]
    have hrest : ∏ i ∈ Finset.univ.erase i0, B i =
        ∏ i ∈ Finset.univ.erase i0, m i ^ (d - 1) := by
      refine Finset.prod_congr rfl fun i hi => ?_
      simp [B, (Finset.mem_erase.mp hi).1]
    rw [hrest]
    simp only [B, ↓reduceIte]
    have hpow : (∏ i : Fin d, m i) ^ (d - 1) =
        m i0 ^ (d - 1) * ∏ i ∈ Finset.univ.erase i0, m i ^ (d - 1) := by
      rw [← Finset.prod_pow, ← Finset.mul_prod_erase Finset.univ (fun i => m i ^ (d - 1))
        (Finset.mem_univ i0)]
    rw [hpow]
    ring
  calc
    ‖W.det‖ = ‖∑ σ : Equiv.Perm (Fin d), (Equiv.Perm.sign σ : ℂ) * ∏ i : Fin d, W (σ i) i‖ := by
          rw [Matrix.det_apply']
    _ ≤ ∑ σ : Equiv.Perm (Fin d), ‖(Equiv.Perm.sign σ : ℂ) * ∏ i : Fin d, W (σ i) i‖ :=
          norm_sum_le _ _
    _ ≤ ∑ _σ : Equiv.Perm (Fin d), (∏ i : Fin d, B i) := by
          refine Finset.sum_le_sum fun σ _ => ?_
          have hsign : ‖(Equiv.Perm.sign σ : ℂ)‖ = 1 := by
            rcases Int.units_eq_one_or (Equiv.Perm.sign σ) with h | h <;> simp [h]
          rw [norm_mul, hsign, one_mul, norm_prod]
          calc
            ∏ i : Fin d, ‖W (σ i) i‖ ≤ ∏ i : Fin d, B (σ i) :=
              Finset.prod_le_prod (fun i _ => norm_nonneg _) (fun i _ => hW_le (σ i) i)
            _ = ∏ i : Fin d, B i := Equiv.prod_comp σ B
    _ = (d.factorial : ℝ) * (∏ i : Fin d, B i) := by
          simp [Fintype.card_perm, Fintype.card_fin]
    _ = (d.factorial : ℝ) * (d : ℝ) * m i1 ^ (d - 2) * (∏ i : Fin d, m i) ^ (d - 1) := by
          rw [hprod_B]; ring

private lemma mahlerMeasure_le_sqrt_mul_H {d H : ℕ} {p : Polynomial ℤ}
    (hdeg : p.natDegree = d) (hht : ∀ i : ℕ, (p.coeff i).natAbs ≤ H) :
    (p.map (Int.castRingHom ℂ)).mahlerMeasure ≤ Real.sqrt ((d : ℝ) + 1) * (H : ℝ) := by
  set pC : Polynomial ℂ := p.map (Int.castRingHom ℂ)
  have hsupp_card : pC.support.card ≤ d + 1 := by
    have h1 := pC.card_supp_le_succ_natDegree
    have h2 : pC.natDegree ≤ d := by
      rw [← hdeg]; exact Polynomial.natDegree_map_le
    omega
  have hcoeff_le : ∀ i : ℕ, ‖pC.coeff i‖ ≤ (H : ℝ) := by
    intro i
    simp only [pC, Polynomial.coeff_map, eq_intCast, Complex.norm_intCast]
    have hnat : ((p.coeff i).natAbs : ℝ) ≤ (H : ℝ) := Nat.cast_le.mpr (hht i)
    simpa [Int.cast_abs] using hnat
  have hsum_le : ∑ i ∈ pC.support, ‖pC.coeff i‖ ^ 2 ≤ ((d : ℝ) + 1) * (H : ℝ) ^ 2 := by
    calc
      ∑ i ∈ pC.support, ‖pC.coeff i‖ ^ 2
          ≤ ∑ _i ∈ pC.support, (H : ℝ) ^ 2 :=
            Finset.sum_le_sum fun i _ =>
              pow_le_pow_left₀ (norm_nonneg _) (hcoeff_le i) 2
      _ = (pC.support.card : ℝ) * (H : ℝ) ^ 2 := by simp [nsmul_eq_mul]
      _ ≤ ((d : ℝ) + 1) * (H : ℝ) ^ 2 := by
            gcongr; exact_mod_cast hsupp_card
  calc
    pC.mahlerMeasure ≤ Real.sqrt (∑ i ∈ pC.support, ‖pC.coeff i‖ ^ 2) :=
      pC.mahlerMeasure_le_sqrt_sum_sq_norm_coeff
    _ ≤ Real.sqrt (((d : ℝ) + 1) * (H : ℝ) ^ 2) := Real.sqrt_le_sqrt hsum_le
    _ = Real.sqrt ((d : ℝ) + 1) * (H : ℝ) := by
      rw [Real.sqrt_mul (by positivity), Real.sqrt_sq (Nat.cast_nonneg H)]

theorem OMA.solution : OMA.R_mo_468250_R1.H1 := by
  intro d H p hd3 hH hdeg hht hirr z w hzw hz hw
  set pC : Polynomial ℂ := p.map (Int.castRingHom ℂ)
  have hp0 : p ≠ 0 := by
    intro h0; rw [h0, Polynomial.natDegree_zero] at hdeg; omega
  have ha0 : p.leadingCoeff ≠ 0 := Polynomial.leadingCoeff_ne_zero.mpr hp0
  have ha1 : (1 : ℝ) ≤ ‖(p.leadingCoeff : ℂ)‖ := by
    rw [Complex.norm_intCast]
    exact_mod_cast Int.one_le_abs ha0
  have hpC_lc : pC.leadingCoeff = (p.leadingCoeff : ℂ) := by
    rw [Polynomial.leadingCoeff_map_of_injective Int.cast_injective]; rfl
  -- Step 1: Enumerate roots with α 0 = z, α 1 = w
  obtain ⟨α, hα0, hα1, hα_inj, hroots⟩ :=
    exists_root_enum (by omega) hdeg hirr hzw hz hw
  -- Step 2: Integral nonzero discriminant gives 1 ≤ ‖a‖^(d-1) * ‖det V‖
  have hdiscr_eq := discr_eq_leadingCoeff_pow_mul_vandermonde_sq (by omega) hdeg α hroots
  have hdet_ne : (Matrix.vandermonde α).det ≠ 0 :=
    Matrix.det_vandermonde_ne_zero_iff.mpr hα_inj
  have hdiscr_ne : p.discr ≠ 0 := by
    intro h0
    have hC0 : (p.discr : ℂ) = 0 := by exact_mod_cast h0
    rw [hdiscr_eq] at hC0
    exact mul_ne_zero (pow_ne_zero _ (Int.cast_ne_zero.mpr ha0)) (pow_ne_zero _ hdet_ne) hC0
  have hdiscr_ge : (1 : ℝ) ≤ ‖(p.discr : ℂ)‖ := by
    rw [Complex.norm_intCast]
    exact_mod_cast Int.one_le_abs hdiscr_ne
  have hnorm_discr :
      ‖(p.discr : ℂ)‖ = (‖(p.leadingCoeff : ℂ)‖ ^ (d - 1) * ‖(Matrix.vandermonde α).det‖) ^ 2 := by
    rw [hdiscr_eq, norm_mul, norm_pow, norm_pow, mul_pow, ← pow_mul]
    congr 2
    omega
  have hlower_prod : (1 : ℝ) ≤ ‖(p.leadingCoeff : ℂ)‖ ^ (d - 1) * ‖(Matrix.vandermonde α).det‖ := by
    have hnn : 0 ≤ ‖(p.leadingCoeff : ℂ)‖ ^ (d - 1) * ‖(Matrix.vandermonde α).det‖ := by positivity
    nlinarith [hdiscr_ge, hnorm_discr]
  -- Step 3: Relate root product to Mahler measure
  have hM_eq : pC.mahlerMeasure =
      ‖(p.leadingCoeff : ℂ)‖ * ∏ i : Fin d, max 1 ‖α i‖ := by
    rw [Polynomial.mahlerMeasure_eq_leadingCoeff_mul_prod_roots, hpC_lc, ← hroots,
      multiset_map_prod_ofFn]
  have hw_le_M : max 1 ‖w‖ ≤ pC.mahlerMeasure := by
    rw [hM_eq, ← hα1]
    have hmem : max 1 ‖α ⟨1, by omega⟩‖ ≤ ∏ i : Fin d, max 1 ‖α i‖ := by
      rw [← Finset.mul_prod_erase Finset.univ (fun i => max 1 ‖α i‖)
        (Finset.mem_univ ⟨1, by omega⟩)]
      have hrest1 : (1 : ℝ) ≤ ∏ i ∈ Finset.univ.erase ⟨1, by omega⟩, max 1 ‖α i‖ :=
        Finset.one_le_prod fun i _ => le_max_left 1 ‖α i‖
      nlinarith [le_max_left 1 ‖α ⟨1, by omega⟩‖]
    calc
      max 1 ‖α ⟨1, by omega⟩‖ ≤ ∏ i : Fin d, max 1 ‖α i‖ := hmem
      _ = 1 * ∏ i : Fin d, max 1 ‖α i‖ := (one_mul _).symm
      _ ≤ ‖(p.leadingCoeff : ℂ)‖ * ∏ i : Fin d, max 1 ‖α i‖ :=
        mul_le_mul_of_nonneg_right ha1 (Finset.prod_nonneg fun i _ => le_trans zero_le_one (le_max_left 1 _))
  -- Step 4: Combine Vandermonde–Leibniz bound with Mahler measure
  have hvand := norm_vandermonde_det_le (by omega) α
  rw [hα0, hα1] at hvand
  have hM_nonneg : 0 ≤ pC.mahlerMeasure := pC.mahlerMeasure_nonneg
  have h1_le_K :
      (1 : ℝ) ≤ ‖z - w‖ * ((d.factorial : ℝ) * (d : ℝ) * pC.mahlerMeasure ^ (2 * d - 3)) := by
    have hstep1 :
        ‖(p.leadingCoeff : ℂ)‖ ^ (d - 1) * ‖(Matrix.vandermonde α).det‖ ≤
          ‖z - w‖ *
            ((d.factorial : ℝ) * (d : ℝ) * (max 1 ‖w‖) ^ (d - 2) * pC.mahlerMeasure ^ (d - 1)) := by
      have hmul := mul_le_mul_of_nonneg_left hvand (by positivity : 0 ≤ ‖(p.leadingCoeff : ℂ)‖ ^ (d - 1))
      calc
        ‖(p.leadingCoeff : ℂ)‖ ^ (d - 1) * ‖(Matrix.vandermonde α).det‖
            ≤ ‖(p.leadingCoeff : ℂ)‖ ^ (d - 1) *
                (‖z - w‖ * ((d.factorial : ℝ) * (d : ℝ) *
                  (max 1 ‖w‖) ^ (d - 2) * (∏ i : Fin d, max 1 ‖α i‖) ^ (d - 1))) := hmul
        _ = ‖z - w‖ *
              ((d.factorial : ℝ) * (d : ℝ) * (max 1 ‖w‖) ^ (d - 2) *
                (‖(p.leadingCoeff : ℂ)‖ * ∏ i : Fin d, max 1 ‖α i‖) ^ (d - 1)) := by
              rw [mul_pow]; ring
        _ = ‖z - w‖ *
              ((d.factorial : ℝ) * (d : ℝ) * (max 1 ‖w‖) ^ (d - 2) * pC.mahlerMeasure ^ (d - 1)) := by
              rw [hM_eq]
    have hstep2 :
        (max 1 ‖w‖) ^ (d - 2) * pC.mahlerMeasure ^ (d - 1) ≤ pC.mahlerMeasure ^ (2 * d - 3) := by
      have hexp : (d - 2) + (d - 1) = 2 * d - 3 := by omega
      calc
        (max 1 ‖w‖) ^ (d - 2) * pC.mahlerMeasure ^ (d - 1)
            ≤ pC.mahlerMeasure ^ (d - 2) * pC.mahlerMeasure ^ (d - 1) := by
              gcongr
        _ = pC.mahlerMeasure ^ (2 * d - 3) := by rw [← pow_add, hexp]
    calc
      (1 : ℝ) ≤ ‖(p.leadingCoeff : ℂ)‖ ^ (d - 1) * ‖(Matrix.vandermonde α).det‖ := hlower_prod
      _ ≤ ‖z - w‖ *
            ((d.factorial : ℝ) * (d : ℝ) * (max 1 ‖w‖) ^ (d - 2) * pC.mahlerMeasure ^ (d - 1)) :=
          hstep1
      _ = ‖z - w‖ *
            ((d.factorial : ℝ) * (d : ℝ) * ((max 1 ‖w‖) ^ (d - 2) * pC.mahlerMeasure ^ (d - 1))) := by
          ring
      _ ≤ ‖z - w‖ * ((d.factorial : ℝ) * (d : ℝ) * pC.mahlerMeasure ^ (2 * d - 3)) := by
          gcongr
  -- Step 5: Landau's inequality and elementary bound K < ((d + 1) * H)^(2 * d)
  have hM_landau := mahlerMeasure_le_sqrt_mul_H hdeg hht
  have hH1 : (1 : ℝ) ≤ (H : ℝ) := by exact_mod_cast hH
  have hd1_ge : (1 : ℝ) ≤ (d : ℝ) + 1 := by
    have : (0 : ℝ) ≤ (d : ℝ) := Nat.cast_nonneg d; linarith
  have hsqrt_ge1 : (1 : ℝ) ≤ Real.sqrt ((d : ℝ) + 1) := by
    conv_lhs => rw [← Real.sqrt_one]
    exact Real.sqrt_le_sqrt hd1_ge
  have hM_pow_le :
      pC.mahlerMeasure ^ (2 * d - 3) ≤ ((d : ℝ) + 1) ^ (d - 1) * (H : ℝ) ^ (2 * d) := by
    calc
      pC.mahlerMeasure ^ (2 * d - 3)
          ≤ (Real.sqrt ((d : ℝ) + 1) * (H : ℝ)) ^ (2 * d - 3) :=
            pow_le_pow_left₀ hM_nonneg hM_landau _
      _ = Real.sqrt ((d : ℝ) + 1) ^ (2 * d - 3) * (H : ℝ) ^ (2 * d - 3) := mul_pow _ _ _
      _ ≤ Real.sqrt ((d : ℝ) + 1) ^ (2 * (d - 1)) * (H : ℝ) ^ (2 * d) := by
            gcongr
            · omega
            · omega
      _ = ((d : ℝ) + 1) ^ (d - 1) * (H : ℝ) ^ (2 * d) := by
            rw [pow_mul, Real.sq_sqrt (by positivity)]
  have hfac_lt : (d.factorial : ℝ) < ((d : ℝ) + 1) ^ d := by
    have h1 : (d.factorial : ℝ) ≤ (d : ℝ) ^ d := by exact_mod_cast Nat.factorial_le_pow d
    have h2 : (d : ℝ) ^ d < ((d : ℝ) + 1) ^ d :=
      pow_lt_pow_left₀ (by linarith) (Nat.cast_nonneg d) (by omega)
    exact lt_of_le_of_lt h1 h2
  have hd_lt : (d : ℝ) < (d : ℝ) + 1 := by linarith
  have hK_lt :
      (d.factorial : ℝ) * (d : ℝ) * pC.mahlerMeasure ^ (2 * d - 3) <
        (((d : ℝ) + 1) * (H : ℝ)) ^ (2 * d) := by
    have hfac_pos : (0 : ℝ) < (d.factorial : ℝ) := by
      exact_mod_cast Nat.factorial_pos d
    have hprod_lt : (d.factorial : ℝ) * (d : ℝ) < ((d : ℝ) + 1) ^ d * ((d : ℝ) + 1) :=
      mul_lt_mul'' hfac_lt hd_lt (le_of_lt hfac_pos) (Nat.cast_nonneg d)
    have hpow_d : ((d : ℝ) + 1) ^ d * ((d : ℝ) + 1) * ((d : ℝ) + 1) ^ (d - 1) =
        ((d : ℝ) + 1) ^ (2 * d) := by
      have hexp : d + 1 + (d - 1) = 2 * d := by omega
      rw [← pow_succ, ← pow_add, hexp]
    calc
      (d.factorial : ℝ) * (d : ℝ) * pC.mahlerMeasure ^ (2 * d - 3)
          ≤ (d.factorial : ℝ) * (d : ℝ) * (((d : ℝ) + 1) ^ (d - 1) * (H : ℝ) ^ (2 * d)) := by
            gcongr
      _ < (((d : ℝ) + 1) ^ d * ((d : ℝ) + 1)) * (((d : ℝ) + 1) ^ (d - 1) * (H : ℝ) ^ (2 * d)) := by
            exact mul_lt_mul_of_pos_right hprod_lt (by positivity)
      _ = (((d : ℝ) + 1) ^ d * ((d : ℝ) + 1) * ((d : ℝ) + 1) ^ (d - 1)) * (H : ℝ) ^ (2 * d) := by
            ring
      _ = ((d : ℝ) + 1) ^ (2 * d) * (H : ℝ) ^ (2 * d) := by rw [hpow_d]
      _ = (((d : ℝ) + 1) * (H : ℝ)) ^ (2 * d) := (mul_pow _ _ _).symm
  -- Step 6: Convert to rpow inequality
  have hbase_pos : (0 : ℝ) < ((d : ℝ) + 1) * (H : ℝ) := by positivity
  have hrpow_eq :
      Real.rpow ((d + 1 : ℝ) * (H : ℝ)) (-(2 * (d : ℝ))) =
        ((((d : ℝ) + 1) * (H : ℝ)) ^ (2 * d))⁻¹ := by
    change (((d : ℝ) + 1) * (H : ℝ)) ^ (-(2 * (d : ℝ))) = _
    rw [Real.rpow_neg (le_of_lt hbase_pos)]
    congr 1
    rw [show (2 * (d : ℝ)) = ((2 * d : ℕ) : ℝ) by push_cast; ring, Real.rpow_natCast]
  rw [hrpow_eq]
  have hzw_pos : (0 : ℝ) < ‖z - w‖ := norm_pos_iff.mpr (sub_ne_zero.mpr hzw)
  have hprod_lt : (1 : ℝ) < ‖z - w‖ * (((d : ℝ) + 1) * (H : ℝ)) ^ (2 * d) :=
    lt_of_le_of_lt h1_le_K (mul_lt_mul_of_pos_left hK_lt hzw_pos)
  rw [inv_lt_iff_one_lt_mul₀ (by positivity)]
  linarith
