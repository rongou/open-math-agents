import OMAReductions.R_wpc_omega_equals_two_R2

/-!
# Universal quadratic lower bound on the matrix multiplication exponent

Credit: @bigdegenenergy

We prove `OMA.R_wpc_omega_equals_two_R2.H1`: for every small field `K : Type`,
`2 ≤ OMA.S_wpc_omega_equals_two.omega K`.

This splits into two parts:
1. Nonemptiness of `{τ | Admissible K τ}`: the naive cubic matrix multiplication algorithm gives an
   explicit division-free straight-line program of length `2 * n^3` for every `n`, showing
   `Admissible K 3`.
2. Universal lower bound `2 ≤ τ` whenever `Admissible K τ`: for `n ≥ 1`, the `n^2` output
   polynomials `∑ j, X (inl (i, j)) * X (inr (j, k))` are pairwise distinct and have nonzero
   degree-2 coefficients, so they cannot be constants or input variables and must all appear in
   any valid multiplying program, forcing `n^2 ≤ program.length ≤ c * n^τ`.
-/

namespace OMA.P_wpc_omega_equals_two_R2_H1

open MvPolynomial OMA.S_wpc_omega_equals_two

private lemma available_cons {K : Type} [Field K] {n : ℕ}
    {prior : List (Wire K n)} {q p : Wire K n}
    (hp : Available prior p) : Available (q :: prior) p := by
  rcases hp with hmem | hC | hX
  · exact Or.inl (List.mem_cons_of_mem q hmem)
  · exact Or.inr (Or.inl hC)
  · exact Or.inr (Or.inr hX)

private lemma available_mono {K : Type} [Field K] {n : ℕ}
    {prog₁ prog₂ : List (Wire K n)} (hsub : ∀ p ∈ prog₁, p ∈ prog₂)
    {p : Wire K n} (hp : Available prog₁ p) : Available prog₂ p := by
  rcases hp with hmem | hC | hX
  · exact Or.inl (hsub p hmem)
  · exact Or.inr (Or.inl hC)
  · exact Or.inr (Or.inr hX)

private noncomputable def rowColProg {K : Type} [Field K] {n : ℕ} (i k : Fin n) :
    List (Fin n) → Wire K n → List (Wire K n) → Wire K n × List (Wire K n)
  | [], acc, prog => (acc, prog)
  | j :: js, acc, prog =>
      let t : Wire K n := X (Sum.inl (i, j)) * X (Sum.inr (j, k))
      let s : Wire K n := acc + t
      rowColProg i k js s (s :: t :: prog)

private lemma rowColProg_spec {K : Type} [Field K] {n : ℕ} (i k : Fin n) :
    ∀ (js : List (Fin n)) (acc : Wire K n) (prog : List (Wire K n)),
      ValidProgram prog →
      Available prog acc →
      let res := rowColProg i k js acc prog
      ValidProgram res.2 ∧
        Available res.2 res.1 ∧
        (∀ p ∈ prog, p ∈ res.2) ∧
        res.2.length = prog.length + 2 * js.length ∧
        res.1 = acc + (js.map fun j => X (Sum.inl (i, j)) * X (Sum.inr (j, k))).sum
  | [], acc, prog, hvalid, hacc => by
      simp [rowColProg, hvalid, hacc]
  | j :: js, acc, prog, hvalid, hacc => by
      dsimp only [rowColProg]
      set t : Wire K n := X (Sum.inl (i, j)) * X (Sum.inr (j, k))
      set s : Wire K n := acc + t
      have ht_valid : ValidProgram (t :: prog) :=
        ⟨hvalid, X (Sum.inl (i, j)), X (Sum.inr (j, k)),
          Or.inr (Or.inr ⟨_, rfl⟩), Or.inr (Or.inr ⟨_, rfl⟩), Or.inr (Or.inr rfl)⟩
      have hs_valid : ValidProgram (s :: t :: prog) :=
        ⟨ht_valid, acc, t, available_cons hacc, Or.inl List.mem_cons_self, Or.inl rfl⟩
      have hs_avail : Available (s :: t :: prog) s := Or.inl List.mem_cons_self
      have ih := rowColProg_spec i k js s (s :: t :: prog) hs_valid hs_avail
      rcases ih with ⟨h1, h2, h3, h4, h5⟩
      refine ⟨h1, h2, fun p hp => h3 p (List.mem_cons_of_mem s (List.mem_cons_of_mem t hp)), ?_, ?_⟩
      · simp only [List.length_cons] at h4 ⊢
        omega
      · rw [h5]
        simp only [List.map_cons, List.sum_cons, s, t, add_assoc]

private noncomputable def matMulProgList {K : Type} [Field K] {n : ℕ} :
    List (Fin n × Fin n) → List (Wire K n) → List (Wire K n)
  | [], prog => prog
  | (i, k) :: rest, prog =>
      matMulProgList rest (rowColProg i k (List.finRange n) 0 prog).2

private lemma matMulProgList_spec {K : Type} [Field K] {n : ℕ} :
    ∀ (pairs : List (Fin n × Fin n)) (prog : List (Wire K n)),
      ValidProgram prog →
      let prog' := matMulProgList pairs prog
      ValidProgram prog' ∧
        (∀ p ∈ prog, p ∈ prog') ∧
        (∀ ik ∈ pairs, Available prog'
          (∑ j : Fin n, X (Sum.inl (ik.1, j)) * X (Sum.inr (j, ik.2)))) ∧
        prog'.length = prog.length + 2 * n * pairs.length
  | [], prog, hvalid => by
      simp [matMulProgList, hvalid]
  | (i, k) :: rest, prog, hvalid => by
      dsimp only [matMulProgList]
      have h0 : Available prog (0 : Wire K n) := Or.inr (Or.inl ⟨0, by simp⟩)
      have hrc := rowColProg_spec i k (List.finRange n) 0 prog hvalid h0
      rcases hrc with ⟨h1, h2, h3, h4, h5⟩
      have ih := matMulProgList_spec rest (rowColProg i k (List.finRange n) 0 prog).2 h1
      rcases ih with ⟨g1, g2, g3, g4⟩
      refine ⟨g1, fun p hp => g2 p (h3 p hp), fun ik hik => ?_, ?_⟩
      · rcases List.mem_cons.mp hik with rfl | hik_rest
        · have hsum : (rowColProg i k (List.finRange n) 0 prog).1 =
              ∑ j : Fin n, X (Sum.inl (i, j)) * X (Sum.inr (j, k)) := by
            rw [h5, zero_add]
            simpa using (Fin.sum_univ_def (fun j => X (Sum.inl (i, j)) * X (Sum.inr (j, k)))).symm
          rw [← hsum]
          exact available_mono g2 h2
        · exact g3 ik hik_rest
      · rw [g4, h4, List.length_finRange]
        simp only [List.length_cons]
        ring

lemma admissible_three (K : Type) [Field K] : Admissible K 3 := by
  refine ⟨2, by norm_num, fun n hn => ?_⟩
  let pairs : List (Fin n × Fin n) :=
    (List.finRange n).flatMap fun i => (List.finRange n).map fun k => (i, k)
  let prog := matMulProgList pairs ([] : List (Wire K n))
  have hspec := matMulProgList_spec pairs ([] : List (Wire K n)) trivial
  rcases hspec with ⟨hvalid, _, hout, hlen⟩
  refine ⟨prog, ⟨hvalid, fun i k => hout (i, k) ?_⟩, ?_⟩
  · refine List.mem_flatMap.mpr ⟨i, List.mem_finRange i, ?_⟩
    exact List.mem_map.mpr ⟨k, List.mem_finRange k, rfl⟩
  · have hpairs : pairs.length = n * n := by
      simp [pairs, List.length_flatMap, List.map_const', List.sum_replicate]
    have hprog : prog.length = 2 * n ^ 3 := by
      rw [hlen, hpairs]
      simp [pow_succ, mul_assoc]
    rw [hprog]
    push_cast
    rw [show (3 : ℝ) = ((3 : ℕ) : ℝ) by norm_num, Real.rpow_natCast]

private noncomputable def outPoly {K : Type} [Field K] {n : ℕ} (i k : Fin n) : Wire K n :=
  ∑ j : Fin n, X (Sum.inl (i, j)) * X (Sum.inr (j, k))

private noncomputable def witnessMonom {n : ℕ} (z i k : Fin n) : Entry n →₀ ℕ :=
  Finsupp.single (Sum.inl (i, z)) 1 + Finsupp.single (Sum.inr (z, k)) 1

private lemma coeff_witnessMonom_outPoly {K : Type} [Field K] {n : ℕ}
    (z i k i' k' : Fin n) :
    coeff (witnessMonom z i k) (outPoly (K := K) i' k') =
      if (i', k') = (i, k) then 1 else 0 := by
  have hXmul : ∀ j : Fin n,
      (X (Sum.inl (i', j)) * X (Sum.inr (j, k')) : Wire K n) =
        monomial (Finsupp.single (Sum.inl (i', j)) 1 + Finsupp.single (Sum.inr (j, k')) 1) 1 := by
    intro j
    rw [X, X, monomial_mul, one_mul]
  simp only [outPoly, coeff_sum, hXmul, coeff_monomial]
  have heq : ∀ j : Fin n,
      (Finsupp.single (Sum.inl (i', j)) (1 : ℕ) + Finsupp.single (Sum.inr (j, k')) 1 =
        witnessMonom z i k) ↔ (i' = i ∧ k' = k ∧ j = z) := by
    intro j
    constructor
    · intro h
      have h1 := congr_arg (fun f : Entry n →₀ ℕ => f (Sum.inl (i, z))) h
      have h2 := congr_arg (fun f : Entry n →₀ ℕ => f (Sum.inr (z, k))) h
      simp only [witnessMonom, Finsupp.add_apply, Finsupp.single_apply] at h1 h2
      have h1' : (if Sum.inl (i', j) = (Sum.inl (i, z) : Entry n) then (1 : ℕ) else 0) = 1 := by
        simpa using h1
      have h2' : (if Sum.inr (j, k') = (Sum.inr (z, k) : Entry n) then (1 : ℕ) else 0) = 1 := by
        simpa using h2
      by_cases he1 : Sum.inl (i', j) = (Sum.inl (i, z) : Entry n)
      · by_cases he2 : Sum.inr (j, k') = (Sum.inr (z, k) : Entry n)
        · simp only [Sum.inl.injEq, Sum.inr.injEq, Prod.mk.injEq] at he1 he2
          rcases he1 with ⟨rfl, rfl⟩
          rcases he2 with ⟨_, rfl⟩
          exact ⟨rfl, rfl, rfl⟩
        · simp [he2] at h2'
      · simp [he1] at h1'
    · rintro ⟨rfl, rfl, rfl⟩
      rfl
  by_cases hik : (i', k') = (i, k)
  · rcases Prod.mk.inj hik with ⟨rfl, rfl⟩
    simp only [↓reduceIte]
    rw [Finset.sum_eq_single z]
    · simp [witnessMonom]
    · intro j _ hj
      have hne : ¬ (Finsupp.single (Sum.inl (i', j)) (1 : ℕ) + Finsupp.single (Sum.inr (j, k')) 1 =
          witnessMonom z i' k') := by
        intro h
        exact hj ((heq j).mp h).2.2
      simp [hne]
    · intro hz
      exact absurd (Finset.mem_univ z) hz
  · simp only [hik, ↓reduceIte]
    refine Finset.sum_eq_zero fun j _ => ?_
    have hne : ¬ (Finsupp.single (Sum.inl (i', j)) (1 : ℕ) + Finsupp.single (Sum.inr (j, k')) 1 =
        witnessMonom z i k) := by
      intro h
      rcases (heq j).mp h with ⟨rfl, rfl, _⟩
      exact hik rfl
    simp [hne]

private lemma witnessMonom_ne_zero {n : ℕ} (z i k : Fin n) : witnessMonom z i k ≠ 0 := by
  intro h
  have h1 := congr_arg (fun f : Entry n →₀ ℕ => f (Sum.inl (i, z))) h
  simp [witnessMonom] at h1

private lemma witnessMonom_ne_single {n : ℕ} (z i k : Fin n) (e : Entry n) :
    Finsupp.single e 1 ≠ witnessMonom z i k := by
  intro h
  have h1 := congr_arg (fun f : Entry n →₀ ℕ => f (Sum.inl (i, z))) h
  have h2 := congr_arg (fun f : Entry n →₀ ℕ => f (Sum.inr (z, k))) h
  simp only [witnessMonom, Finsupp.add_apply, Finsupp.single_apply] at h1 h2
  have h1' : (if e = Sum.inl (i, z) then (1 : ℕ) else 0) = 1 := by simpa using h1
  have h2' : (if e = Sum.inr (z, k) then (1 : ℕ) else 0) = 1 := by simpa using h2
  by_cases he1 : e = Sum.inl (i, z)
  · subst he1
    simp at h2'
  · simp [he1] at h1'

lemma two_le_of_admissible {K : Type} [Field K] {τ : ℝ}
    (h : Admissible K τ) : 2 ≤ τ := by
  rcases h with ⟨c, hc, hprog⟩
  have hbound : ∀ n : ℕ, 1 ≤ n → ((n : ℝ) ^ (2 : ℝ) ≤ c * (n : ℝ) ^ τ) := by
    intro n hn
    rcases hprog n hn with ⟨prog, hmul, hlen⟩
    let z : Fin n := ⟨0, hn⟩
    have hinj : Function.Injective (fun p : Fin n × Fin n => outPoly (K := K) p.1 p.2) := by
      intro p q hpq
      have hc1 := congr_arg (coeff (witnessMonom z p.1 p.2)) hpq
      rw [coeff_witnessMonom_outPoly, coeff_witnessMonom_outPoly] at hc1
      simp only [↓reduceIte] at hc1
      by_cases hpq' : p = q
      · exact hpq'
      · have hne : (q.1, q.2) ≠ (p.1, p.2) := fun heq => hpq' (Prod.ext (congr_arg Prod.fst heq).symm (congr_arg Prod.snd heq).symm)
        simp [hne] at hc1
    have hmem : ∀ p : Fin n × Fin n, outPoly (K := K) p.1 p.2 ∈ prog := by
      intro p
      have hav : Available prog (outPoly (K := K) p.1 p.2) := hmul.2 p.1 p.2
      rcases hav with hin | ⟨a, ha⟩ | ⟨e, he⟩
      · exact hin
      · exfalso
        have hc1 := congr_arg (coeff (witnessMonom z p.1 p.2)) ha
        rw [coeff_witnessMonom_outPoly, coeff_C] at hc1
        simp [(witnessMonom_ne_zero z p.1 p.2).symm] at hc1
      · exfalso
        have hc1 := congr_arg (coeff (witnessMonom z p.1 p.2)) he
        rw [coeff_witnessMonom_outPoly, coeff_X] at hc1
        simp [witnessMonom_ne_single z p.1 p.2 e] at hc1
    let _ := Classical.decEq (Wire K n)
    have hcard : n * n ≤ prog.length := by
      have hsub : Finset.univ.image (fun p : Fin n × Fin n => outPoly (K := K) p.1 p.2) ⊆
          prog.toFinset := by
        intro w hw
        rcases Finset.mem_image.mp hw with ⟨p, _, rfl⟩
        exact List.mem_toFinset.mpr (hmem p)
      calc
        n * n = Fintype.card (Fin n × Fin n) := by simp
        _ = (Finset.univ.image (fun p : Fin n × Fin n => outPoly (K := K) p.1 p.2)).card := by
            rw [Finset.card_image_of_injective _ hinj, Finset.card_univ]
        _ ≤ prog.toFinset.card := Finset.card_le_card hsub
        _ ≤ prog.length := List.toFinset_card_le prog
    have hcardR : (n : ℝ) ^ (2 : ℝ) ≤ (prog.length : ℝ) := by
      rw [show (2 : ℝ) = ((2 : ℕ) : ℝ) by norm_num, Real.rpow_natCast]
      have : (n : ℝ) ^ 2 = ((n * n : ℕ) : ℝ) := by push_cast; ring
      rw [this]
      exact Nat.cast_le.mpr hcard
    exact le_trans hcardR hlen
  by_contra hlt
  push Not at hlt
  have hpos : 0 < 2 - τ := sub_pos.mpr hlt
  have htend : Filter.Tendsto (fun n : ℕ => (n : ℝ) ^ (2 - τ)) Filter.atTop Filter.atTop :=
    (tendsto_rpow_atTop hpos).comp tendsto_natCast_atTop_atTop
  rcases (Filter.tendsto_atTop.mp htend (c + 1)).exists_forall_of_atTop with ⟨N, hN⟩
  let n : ℕ := max N 1
  have hn : 1 ≤ n := le_max_right N 1
  have hnc : c + 1 ≤ (n : ℝ) ^ (2 - τ) := hN n (le_max_left N 1)
  have hnpos : (0 : ℝ) < n := by exact_mod_cast hn
  have hpow : (n : ℝ) ^ (2 : ℝ) = (n : ℝ) ^ (2 - τ) * (n : ℝ) ^ τ := by
    rw [← Real.rpow_add hnpos]
    ring_nf
  have hle : (n : ℝ) ^ (2 - τ) * (n : ℝ) ^ τ ≤ c * (n : ℝ) ^ τ := by
    rw [← hpow]
    exact hbound n hn
  have hτpos : (0 : ℝ) < (n : ℝ) ^ τ := Real.rpow_pos_of_pos hnpos τ
  have hle' : (n : ℝ) ^ (2 - τ) ≤ c := le_of_mul_le_mul_right hle hτpos
  linarith

end OMA.P_wpc_omega_equals_two_R2_H1

theorem OMA.solution : OMA.R_wpc_omega_equals_two_R2.H1 := by
  intro K _
  exact le_csInf ⟨3, OMA.P_wpc_omega_equals_two_R2_H1.admissible_three K⟩
    fun _ hτ => OMA.P_wpc_omega_equals_two_R2_H1.two_le_of_admissible hτ
