import OMAReductions.R_ComplexityTheory_P_ne_NP_R1_H2_R1

-- Step ComplexityTheory.P_ne_NP.R1.H2.R1.H1
-- Credit: @Oceanswave

/-!
# Proof of `ComplexityTheory.P_ne_NP.R1.H2.R1.H1`

Proves the three ingredients connecting fixed-length verifiers and monomial TM2 lower bounds:
1. **Finite-search witness equivalence**: any `w : List Bool` of length `m` is `List.ofFn f` for
   `f : Fin m → Bool := fun i => w.get (i.cast hw.symm)`, giving the exact `iff` for `L`.
2. **Exact bitstring length**: for every `x : List Bool`, `(BitstringEncoding.bitEncode x).length = 3 * x.length`
   since each boolean encodes as a 1-bit list delimited into 3 bits `[true, b, false]`.
3. **Polynomial-to-monomial domination**: for every `p : Polynomial ℕ`, setting
   `C = (∑ i ∈ Finset.range (p.natDegree + 1), p.coeff i)` and `D = p.natDegree`, every `n : ℕ`
   satisfies `p.eval (3 * n) ≤ C * (3 * n + 1) ^ D ≤ (n + 2) ^ (C + 2 * D)`. Monotonicity of
   `Turing.TM2OutputsInTime` in the step bound then turns any `IsPolyTime L` witness into a
   machine running in time `(x.length + 2) ^ (C + 2 * D)`, contradicting the monomial lower bound.
-/

namespace OMA.PvsNPMonomialTM2H1

open ComplexityTheory
open scoped Classical

private lemma bitEncode_list_bool_length (x : List Bool) :
    (BitstringEncoding.bitEncode x).length = 3 * x.length := by
  induction x with
  | nil => rfl
  | cons b t ih =>
    have hstep : BitstringEncoding.bitEncode (b :: t) =
        BitstringEncoding.delimit [b] ++ BitstringEncoding.bitEncode t := rfl
    rw [hstep, List.length_append, ih]
    have h3 : (BitstringEncoding.delimit [b]).length = 3 := by
      simp [BitstringEncoding.delimit]
    rw [h3, List.length_cons]
    omega

private lemma nat_le_pow_two_add (C n : ℕ) : C ≤ (n + 2) ^ C := by
  induction C with
  | zero => simp
  | succ k ih =>
    have h2 : 2 ≤ n + 2 := by omega
    have h1 : k + 1 ≤ 2 * (n + 2) ^ k := by
      have hpos : 1 ≤ (n + 2) ^ k := Nat.one_le_pow k (n + 2) (by omega)
      omega
    have hmul : 2 * (n + 2) ^ k ≤ (n + 2) * (n + 2) ^ k :=
      Nat.mul_le_mul_right ((n + 2) ^ k) h2
    rw [pow_succ']
    omega

private lemma poly_eval_three_mul_le_monomial (p : Polynomial ℕ) :
    ∃ c : ℕ, ∀ n : ℕ, p.eval (3 * n) ≤ (n + 2) ^ c := by
  let D : ℕ := p.natDegree
  let C : ℕ := ∑ i ∈ Finset.range (D + 1), p.coeff i
  refine ⟨C + 2 * D, fun n => ?_⟩
  rw [Polynomial.eval_eq_sum_range]
  have h1 : ∑ i ∈ Finset.range (D + 1), p.coeff i * (3 * n) ^ i ≤
      ∑ i ∈ Finset.range (D + 1), p.coeff i * (3 * n + 1) ^ D := by
    refine Finset.sum_le_sum fun i hi => ?_
    have hiD : i ≤ D := Nat.lt_succ_iff.mp (Finset.mem_range.mp hi)
    have hpow : (3 * n) ^ i ≤ (3 * n + 1) ^ D := by
      calc (3 * n) ^ i ≤ (3 * n + 1) ^ i := Nat.pow_le_pow_left (Nat.le_succ _) i
        _ ≤ (3 * n + 1) ^ D := Nat.pow_le_pow_right (Nat.succ_pos _) hiD
    exact Nat.mul_le_mul_left (p.coeff i) hpow
  have h2 : ∑ i ∈ Finset.range (D + 1), p.coeff i * (3 * n + 1) ^ D =
      C * (3 * n + 1) ^ D := (Finset.sum_mul _ _ _).symm
  have hbase : 3 * n + 1 ≤ (n + 2) ^ 2 := by
    have hsq : (n + 2) ^ 2 = n * n + 4 * n + 4 := by ring
    omega
  have hpowD : (3 * n + 1) ^ D ≤ (n + 2) ^ (2 * D) := by
    calc (3 * n + 1) ^ D ≤ ((n + 2) ^ 2) ^ D := Nat.pow_le_pow_left hbase D
      _ = (n + 2) ^ (2 * D) := (pow_mul (n + 2) 2 D).symm
  have hC : C ≤ (n + 2) ^ C := nat_le_pow_two_add C n
  calc ∑ i ∈ Finset.range (D + 1), p.coeff i * (3 * n) ^ i
      ≤ C * (3 * n + 1) ^ D := h2 ▸ h1
    _ ≤ (n + 2) ^ C * (n + 2) ^ (2 * D) := Nat.mul_le_mul hC hpowD
    _ = (n + 2) ^ (C + 2 * D) := (pow_add (n + 2) C (2 * D)).symm

private def tm2OutputsInTime_mono {tm : Turing.FinTM2} {l : List (tm.Γ tm.k₀)}
    {l' : Option (List (tm.Γ tm.k₁))} {m₁ m₂ : ℕ} (hle : m₁ ≤ m₂)
    (h : Turing.TM2OutputsInTime tm l l' m₁) :
    Turing.TM2OutputsInTime tm l l' m₂ :=
  ⟨h.toEvalsTo, h.steps_le_m.trans hle⟩

end OMA.PvsNPMonomialTM2H1

open ComplexityTheory OMA.PvsNPMonomialTM2H1 in
open scoped Classical in
theorem OMA.solution : OMA.R_ComplexityTheory_P_ne_NP_R1_H2_R1.H1 := by
  intro d R L
  constructor
  · intro x
    dsimp only [L]
    constructor
    · intro h
      by_cases hex : ∃ w : Fin (x.length ^ d + d) → Bool, R (x, List.ofFn w) = true
      · obtain ⟨w, hw⟩ := hex
        exact ⟨List.ofFn w, List.length_ofFn, hw⟩
      · rw [if_neg hex] at h
        exact absurd h Bool.false_ne_true
    · rintro ⟨w, hlen, hRw⟩
      have hex : ∃ f : Fin (x.length ^ d + d) → Bool, R (x, List.ofFn f) = true := by
        let f : Fin (x.length ^ d + d) → Bool := fun i => w.get (i.cast hlen.symm)
        refine ⟨f, ?_⟩
        have hof : List.ofFn f = w :=
          (List.ofFn_congr hlen w.get).symm.trans (List.ofFn_get w)
        rwa [hof]
      rw [if_pos hex]
  · intro hlb hpoly
    obtain ⟨M⟩ := hpoly
    obtain ⟨c, hc⟩ := poly_eval_three_mul_le_monomial M.time
    obtain ⟨x, hx⟩ := hlb M.toTM2ComputableAux c
    apply hx
    have hrun := M.outputsFun x
    have hlen_enc : ((BitstringEncoding.toEncoding (α := List Bool)).encode x).length =
        3 * x.length := bitEncode_list_bool_length x
    have hle : M.time.eval ((BitstringEncoding.toEncoding (α := List Bool)).encode x).length ≤
        (x.length + 2) ^ c := by
      rw [hlen_enc]
      exact hc x.length
    exact ⟨tm2OutputsInTime_mono hle hrun⟩
