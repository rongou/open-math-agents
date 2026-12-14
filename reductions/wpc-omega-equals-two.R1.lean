import OMAStatements.S_wpc_omega_equals_two

/-!
Reduction R1 for the matrix multiplication exponent conjecture (`wpc-omega-equals-two`).

In `main`, we prove:
* `exists_prod_prog`, `exists_sum_prog`, `exists_fold_prog`, `admissible_three`:
  the constructive `O(n^3)` schoolbook straight-line program witnesses `Admissible F 3`
  (so the admissible exponent set is nonempty and `omega F ≤ 3`);
* `two_le_of_admissible`, `two_le_omega`:
  every `n × n` matrix-multiplying program for `n ≥ 2` must contain all `n^2` distinct
  degree-2 output polynomials, forcing `program.length ≥ n^2` and hence `2 ≤ omega F`.

This reduces `∀ (F : Type*) [Field F], omega F = 2` to two characteristic regimes:
* `H1`: fields of characteristic zero (`CharZero F`), where `omega F ≤ 2`;
* `H2`: fields of prime characteristic `p` (`CharP F p`), where `omega F ≤ 2`.

The hypotheses are stated for small fields. Every admissible program over the prime field
lifts to an arbitrary field of the same characteristic by mapping its coefficients.
This proves the reduction at every universe of the catalogue theorem.
-/

namespace OMA.R_wpc_omega_equals_two_R1

open MvPolynomial
open OMA.S_wpc_omega_equals_two

def H1 : Prop :=
  ∀ (F : Type) [Field F] [CharZero F], omega F ≤ 2

def H2 : Prop :=
  ∀ (F : Type) [Field F] (p : ℕ) [Fact p.Prime] [CharP F p], omega F ≤ 2

lemma available_mono {F : Type*} [Field F] {n : ℕ} {p q : List (Wire F n)}
    (hsub : ∀ x ∈ p, x ∈ q) {w : Wire F n} (hw : Available p w) : Available q w := by
  rcases hw with hmem | hconst | hvar
  · exact Or.inl (hsub w hmem)
  · exact Or.inr (Or.inl hconst)
  · exact Or.inr (Or.inr hvar)

lemma exists_prod_prog {F : Type*} [Field F] {n : ℕ}
    (pairs : List (Entry n × Entry n)) :
    ∃ p : List (Wire F n), ValidProgram p ∧
      (∀ e ∈ pairs, Available p (X e.1 * X e.2)) ∧ p.length ≤ pairs.length := by
  induction pairs with
  | nil => exact ⟨[], trivial, fun _ h => by simp at h, by simp⟩
  | cons e es ih =>
    obtain ⟨p, hp_valid, hp_avail, hp_len⟩ := ih
    refine ⟨(X e.1 * X e.2) :: p, ⟨hp_valid, X e.1, X e.2,
      Or.inr (Or.inr ⟨e.1, rfl⟩), Or.inr (Or.inr ⟨e.2, rfl⟩), Or.inr (Or.inr rfl)⟩, ?_, ?_⟩
    · intro x hx
      rcases List.mem_cons.mp hx with rfl | hxs
      · exact Or.inl (by simp)
      · exact available_mono (fun _ hw => List.mem_cons_of_mem _ hw) (hp_avail x hxs)
    · simp only [List.length_cons]
      omega

lemma exists_sum_prog {F : Type*} [Field F] {n : ℕ}
    (p : List (Wire F n)) (hp : ValidProgram p) (terms : List (Wire F n))
    (ht : ∀ t ∈ terms, Available p t) :
    ∃ q : List (Wire F n), ValidProgram q ∧ (∀ x, Available p x → Available q x) ∧
      Available q terms.sum ∧ q.length ≤ p.length + terms.length := by
  induction terms with
  | nil =>
    refine ⟨p, hp, fun _ h => h, Or.inr (Or.inl ⟨0, by simp⟩), by simp⟩
  | cons t ts ih =>
    obtain ⟨q, hq_valid, hq_avail, hq_sum, hq_len⟩ :=
      ih (fun u hu => ht u (List.mem_cons_of_mem t hu))
    have ht_q : Available q t := hq_avail t (ht t (by simp))
    refine ⟨(t + ts.sum) :: q, ⟨hq_valid, t, ts.sum, ht_q, hq_sum, Or.inl rfl⟩, ?_, ?_, ?_⟩
    · intro x hx
      exact available_mono (fun _ hw => List.mem_cons_of_mem _ hw) (hq_avail x hx)
    · rw [List.sum_cons]
      exact Or.inl (by simp)
    · simp only [List.length_cons]
      omega

lemma exists_fold_prog {F : Type*} [Field F] {n : ℕ}
    (p : List (Wire F n)) (hp : ValidProgram p)
    (hprod : ∀ i j k : Fin n, Available p (X (Sum.inl (i, j)) * X (Sum.inr (j, k))))
    (outs : List (Fin n × Fin n)) :
    ∃ q : List (Wire F n), ValidProgram q ∧ (∀ x, Available p x → Available q x) ∧
      (∀ ik ∈ outs, Available q (∑ j : Fin n, X (Sum.inl (ik.1, j)) * X (Sum.inr (j, ik.2)))) ∧
      q.length ≤ p.length + outs.length * n := by
  induction outs with
  | nil =>
    exact ⟨p, hp, fun _ h => h, fun _ h => by simp at h, by simp⟩
  | cons ik rest ih =>
    obtain ⟨q, hq_valid, hq_avail, hq_outs, hq_len⟩ := ih
    let terms : List (Wire F n) :=
      (List.finRange n).map fun j => X (Sum.inl (ik.1, j)) * X (Sum.inr (j, ik.2))
    have hterms : ∀ t ∈ terms, Available q t := by
      intro t ht
      rcases List.mem_map.mp ht with ⟨j, _, rfl⟩
      exact hq_avail _ (hprod ik.1 j ik.2)
    obtain ⟨r, hr_valid, hr_avail, hr_sum, hr_len⟩ := exists_sum_prog q hq_valid terms hterms
    refine ⟨r, hr_valid, fun x hx => hr_avail x (hq_avail x hx), ?_, ?_⟩
    · intro ab hab
      rcases List.mem_cons.mp hab with rfl | hrest
      · rw [Fin.sum_univ_def]
        exact hr_sum
      · exact hr_avail _ (hq_outs ab hrest)
    · have hlen_terms : terms.length = n := by simp [terms]
      simp only [List.length_cons, hlen_terms] at hr_len ⊢
      nlinarith

lemma admissible_three (F : Type*) [Field F] : Admissible F 3 := by
  refine ⟨2, by norm_num, fun n hn => ?_⟩
  let triples : List (Entry n × Entry n) :=
    (List.finRange n).flatMap fun i =>
      (List.finRange n).flatMap fun j =>
        (List.finRange n).map fun k => (Sum.inl (i, j), Sum.inr (j, k))
  obtain ⟨p, hp_valid, hp_avail, hp_len⟩ := exists_prod_prog (F := F) triples
  have hprod : ∀ i j k : Fin n, Available p (X (Sum.inl (i, j)) * X (Sum.inr (j, k))) := by
    intro i j k
    apply hp_avail (Sum.inl (i, j), Sum.inr (j, k))
    simp only [triples, List.mem_flatMap, List.mem_map, List.mem_finRange, true_and]
    exact ⟨i, j, k, rfl⟩
  let outs : List (Fin n × Fin n) :=
    (List.finRange n).flatMap fun i => (List.finRange n).map fun k => (i, k)
  obtain ⟨q, hq_valid, _, hq_outs, hq_len⟩ := exists_fold_prog p hp_valid hprod outs
  refine ⟨q, ⟨hq_valid, fun i k => ?_⟩, ?_⟩
  · apply hq_outs (i, k)
    simp only [outs, List.mem_flatMap, List.mem_map, List.mem_finRange, true_and]
    exact ⟨i, k, rfl⟩
  · have htriples_len : triples.length = n * (n * n) := by
      simp [triples, List.length_flatMap, Function.comp_def, List.sum_const_nat]
    have houts_len : outs.length = n * n := by
      simp [outs, List.length_flatMap, Function.comp_def, List.sum_const_nat]
    have hq_nat : q.length ≤ 2 * n ^ 3 := by
      rw [htriples_len] at hp_len
      rw [houts_len] at hq_len
      nlinarith [pow_three n]
    have hq_real : (q.length : ℝ) ≤ 2 * (n : ℝ) ^ (3 : ℕ) := by exact_mod_cast hq_nat
    simpa [Real.rpow_natCast] using hq_real

lemma coeff_output {F : Type*} [Field F] {n : ℕ} (hn : 1 ≤ n) (i k i' k' : Fin n) :
    let z : Fin n := ⟨0, by omega⟩
    let m : Entry n →₀ ℕ := Finsupp.single (Sum.inl (i, z)) 1 + Finsupp.single (Sum.inr (z, k)) 1
    coeff m (∑ j : Fin n, (X (Sum.inl (i', j)) : Wire F n) * X (Sum.inr (j, k'))) =
      if i' = i ∧ k' = k then (1 : F) else 0 := by
  intro z m
  rw [MvPolynomial.coeff_sum]
  have hterm : ∀ j : Fin n,
      coeff m ((X (Sum.inl (i', j)) : Wire F n) * X (Sum.inr (j, k'))) =
        if i' = i ∧ j = z ∧ k' = k then (1 : F) else 0 := by
    intro j
    have hdegree :
        (Finsupp.single (Sum.inl (i', j)) 1 + Finsupp.single (Sum.inr (j, k')) 1 :
          Entry n →₀ ℕ) = m ↔ i' = i ∧ j = z ∧ k' = k := by
      constructor
      · intro h
        have hleft : (Sum.inl (i', j) : Entry n) = Sum.inl (i, z) := by
          by_contra hne
          have heval := DFunLike.congr_fun h (Sum.inl (i', j))
          have hleftOther : (Sum.inl (i', j) : Entry n) ≠ Sum.inr (j, k') := Sum.inl_ne_inr
          have hrightOther : (Sum.inl (i', j) : Entry n) ≠ Sum.inr (z, k) := Sum.inl_ne_inr
          have impossible : (1 : ℕ) = 0 := by
            simpa only [m, Finsupp.add_apply, Finsupp.single_eq_same,
              Finsupp.single_eq_of_ne hne, Finsupp.single_eq_of_ne hleftOther,
              Finsupp.single_eq_of_ne hrightOther, add_zero] using heval
          omega
        have hright : (Sum.inr (j, k') : Entry n) = Sum.inr (z, k) := by
          by_contra hne
          have heval := DFunLike.congr_fun h (Sum.inr (j, k'))
          have hleftOther : (Sum.inr (j, k') : Entry n) ≠ Sum.inl (i', j) := Sum.inr_ne_inl
          have hrightOther : (Sum.inr (j, k') : Entry n) ≠ Sum.inl (i, z) := Sum.inr_ne_inl
          have impossible : (1 : ℕ) = 0 := by
            simpa only [m, Finsupp.add_apply, Finsupp.single_eq_same,
              Finsupp.single_eq_of_ne hne, Finsupp.single_eq_of_ne hleftOther,
              Finsupp.single_eq_of_ne hrightOther, zero_add] using heval
          omega
        exact ⟨congrArg Prod.fst (Sum.inl.inj hleft),
          congrArg Prod.snd (Sum.inl.inj hleft), congrArg Prod.snd (Sum.inr.inj hright)⟩
      · rintro ⟨rfl, rfl, rfl⟩
        rfl
    simp only [MvPolynomial.X, MvPolynomial.monomial_mul, one_mul,
      MvPolynomial.coeff_monomial, hdegree]
  simp_rw [hterm]
  by_cases hi : i' = i
  · subst hi
    simp only [true_and]
    rw [Finset.sum_eq_single z]
    · simp
    · intro j _ hj
      simp [hj]
    · intro hz
      exact absurd (Finset.mem_univ z) hz
  · simp [hi]

lemma card_le_length_of_mem {α : Type*} [DecidableEq α] (s : Finset α) (l : List α)
    (h : ∀ x ∈ s, x ∈ l) : s.card ≤ l.length := by
  induction l generalizing s with
  | nil =>
    rcases Finset.eq_empty_or_nonempty s with rfl | ⟨x, hx⟩
    · simp
    · exact absurd (h x hx) List.not_mem_nil
  | cons a t ih =>
    have h1 : (s.erase a).card ≤ t.length := ih (s.erase a) fun x hx => by
      rcases Finset.mem_erase.mp hx with ⟨hne, hxs⟩
      rcases List.mem_cons.mp (h x hxs) with rfl | hxt
      · exact absurd rfl hne
      · exact hxt
    by_cases ha : a ∈ s
    · have hc := Finset.card_erase_add_one ha
      simp only [List.length_cons]
      omega
    · have hsub : s ⊆ s.erase a := fun x hx => Finset.mem_erase.mpr ⟨fun h => ha (h ▸ hx), hx⟩
      have hc := Finset.card_le_card hsub
      simp only [List.length_cons]
      omega

lemma two_le_of_admissible {F : Type*} [Field F] {τ : ℝ} (hτ : Admissible F τ) : 2 ≤ τ := by
  classical
  obtain ⟨c, hc_pos, hc⟩ := hτ
  by_contra hlt
  push Not at hlt
  have hy : 0 < 2 - τ := by linarith
  obtain ⟨n, hn_ge⟩ := exists_nat_ge ((max c 1 + 1) ^ (1 / (2 - τ)))
  let N : ℕ := max n 2
  have hN1 : 1 ≤ N := by omega
  have hN_real : (max c 1 + 1) ^ (1 / (2 - τ)) ≤ (N : ℝ) :=
    le_trans hn_ge (Nat.cast_le.mpr (le_max_left n 2))
  obtain ⟨program, hmult, hlen⟩ := hc N hN1
  let out : Fin N × Fin N → Wire F N := fun ik =>
    ∑ j : Fin N, X (Sum.inl (ik.1, j)) * X (Sum.inr (j, ik.2))
  have hout_mem : ∀ ik : Fin N × Fin N, out ik ∈ program := by
    intro ik
    rcases hmult.2 ik.1 ik.2 with hmem | ⟨d, hd⟩ | ⟨e, he⟩
    · exact hmem
    · exfalso
      have hc1 := coeff_output (F := F) hN1 ik.1 ik.2 ik.1 ik.2
      simp only [and_self, ↓reduceIte] at hc1
      change out ik = C d at hd
      change coeff _ (out ik) = 1 at hc1
      rw [hd, MvPolynomial.coeff_C] at hc1
      have hne0 : (0 : Entry N →₀ ℕ) ≠
          Finsupp.single (Sum.inl (ik.1, (⟨0, by omega⟩ : Fin N))) 1 +
            Finsupp.single (Sum.inr ((⟨0, by omega⟩ : Fin N), ik.2)) 1 := by
        intro heq
        have hval := DFunLike.congr_fun heq (Sum.inl (ik.1, ⟨0, by omega⟩))
        simp at hval
      simp [hne0] at hc1
    · exfalso
      have hc1 := coeff_output (F := F) hN1 ik.1 ik.2 ik.1 ik.2
      simp only [and_self, ↓reduceIte] at hc1
      change out ik = X e at he
      change coeff _ (out ik) = 1 at hc1
      rw [he, MvPolynomial.coeff_X] at hc1
      have hneX : Finsupp.single e 1 ≠
          Finsupp.single (Sum.inl (ik.1, (⟨0, by omega⟩ : Fin N))) 1 +
            Finsupp.single (Sum.inr ((⟨0, by omega⟩ : Fin N), ik.2)) 1 := by
        intro heq
        have h1 := DFunLike.congr_fun heq (Sum.inl (ik.1, ⟨0, by omega⟩))
        have h2 := DFunLike.congr_fun heq (Sum.inr (⟨0, by omega⟩, ik.2))
        simp only [Finsupp.add_apply, Finsupp.single_apply, ↓reduceIte,
          Sum.inl.injEq, Sum.inr.injEq] at h1 h2
        have he1 : e = Sum.inl (ik.1, ⟨0, by omega⟩) := by
          by_contra hne
          simp [hne] at h1
        have he2 : e = Sum.inr (⟨0, by omega⟩, ik.2) := by
          by_contra hne
          simp [hne] at h2
        rw [he1] at he2
        exact Sum.inl_ne_inr he2
      simp [hneX] at hc1
  have hout_inj : Function.Injective out := by
    intro ⟨i, k⟩ ⟨i', k'⟩ heq
    have hc1 := coeff_output (F := F) hN1 i k i k
    have hc2 := coeff_output (F := F) hN1 i k i' k'
    simp only [and_self, ↓reduceIte] at hc1
    change coeff _ (out (i, k)) = 1 at hc1
    change coeff _ (out (i', k')) = _ at hc2
    rw [heq] at hc1
    rw [hc1] at hc2
    have hcond : i' = i ∧ k' = k := by
      by_contra hne
      simp [hne] at hc2
    ext <;> simp [hcond.1, hcond.2]
  have hcard : N * N ≤ program.length := by
    have himg : ((Finset.univ : Finset (Fin N × Fin N)).image out).card = N * N := by
      rw [Finset.card_image_of_injective _ hout_inj, Finset.card_univ, Fintype.card_prod,
        Fintype.card_fin]
    rw [← himg]
    apply card_le_length_of_mem
    intro w hw
    rcases Finset.mem_image.mp hw with ⟨ik, _, rfl⟩
    exact hout_mem ik
  have hN_pos : (0 : ℝ) < (N : ℝ) := by positivity
  have hpow : max c 1 + 1 ≤ (N : ℝ) ^ (2 - τ) := by
    have hbase_nonneg : 0 ≤ (max c 1 + 1) ^ (1 / (2 - τ)) := by positivity
    have h1 := Real.rpow_le_rpow hbase_nonneg hN_real (le_of_lt hy)
    have h2 : ((max c 1 + 1) ^ (1 / (2 - τ))) ^ (2 - τ) = max c 1 + 1 := by
      rw [← Real.rpow_mul (by positivity), one_div_mul_cancel (ne_of_gt hy), Real.rpow_one]
    linarith
  have hc_lt : c < (N : ℝ) ^ (2 - τ) := by linarith [le_max_left c 1]
  have hN2 : (N : ℝ) ^ (2 : ℝ) ≤ c * (N : ℝ) ^ τ := by
    have hcard_r : (N : ℝ) ^ (2 : ℕ) ≤ (program.length : ℝ) := by
      have : N ^ 2 ≤ program.length := by simpa [pow_two] using hcard
      exact_mod_cast this
    rw [← Real.rpow_natCast] at hcard_r
    exact le_trans hcard_r hlen
  have hsplit : (N : ℝ) ^ (2 : ℝ) = (N : ℝ) ^ (2 - τ) * (N : ℝ) ^ τ := by
    rw [← Real.rpow_add hN_pos]
    ring_nf
  have hstrict : c * (N : ℝ) ^ τ < (N : ℝ) ^ (2 - τ) * (N : ℝ) ^ τ :=
    mul_lt_mul_of_pos_right hc_lt (Real.rpow_pos_of_pos hN_pos τ)
  linarith

lemma two_le_omega (F : Type*) [Field F] : 2 ≤ omega F := by
  apply le_csInf
  · exact ⟨3, admissible_three F⟩
  · intro τ hτ
    exact two_le_of_admissible hτ

noncomputable section

variable {K F : Type*} [Field K] [Field F]

private abbrev mapWire (f : K →+* F) {n : ℕ} : Wire K n → Wire F n :=
  MvPolynomial.map f

lemma available_map (f : K →+* F) {n : ℕ} {prior : List (Wire K n)} {p : Wire K n}
    (h : Available prior p) : Available (prior.map (mapWire f)) (mapWire f p) := by
  rcases h with hp | ⟨c, rfl⟩ | ⟨e, rfl⟩
  · exact Or.inl (List.mem_map.mpr ⟨p, hp, rfl⟩)
  · exact Or.inr (Or.inl ⟨f c, by simp [mapWire]⟩)
  · exact Or.inr (Or.inr ⟨e, by simp [mapWire]⟩)

lemma validProgram_map (f : K →+* F) {n : ℕ} {program : List (Wire K n)}
    (h : ValidProgram program) : ValidProgram (program.map (mapWire f)) := by
  induction program with
  | nil => simp [ValidProgram]
  | cons p prior ih =>
      rw [List.map_cons]
      rw [ValidProgram] at h ⊢
      rcases h with ⟨hprior, x, y, hx, hy, hp⟩
      refine ⟨ih hprior, mapWire f x, mapWire f y, available_map f hx,
        available_map f hy, ?_⟩
      rcases hp with rfl | rfl | rfl
      · exact Or.inl (by simp [mapWire])
      · exact Or.inr (Or.inl (by simp [mapWire]))
      · exact Or.inr (Or.inr (by simp [mapWire]))

lemma multiplies_map (f : K →+* F) {n : ℕ} {program : List (Wire K n)}
    (h : Multiplies program) : Multiplies (program.map (mapWire f)) := by
  refine ⟨validProgram_map f h.1, ?_⟩
  intro i k
  simpa [mapWire] using available_map f (h.2 i k)

lemma admissible_map (f : K →+* F) {τ : ℝ} (h : Admissible K τ) : Admissible F τ := by
  rcases h with ⟨c, hc, h⟩
  refine ⟨c, hc, ?_⟩
  intro n hn
  rcases h n hn with ⟨program, hprogram, hlength⟩
  exact ⟨program.map (mapWire f), multiplies_map f hprogram, by simpa using hlength⟩

lemma omega_le_of_hom (f : K →+* F) : omega F ≤ omega K := by
  unfold omega
  refine le_csInf ⟨3, admissible_three K⟩ ?_
  intro τ hτ
  apply csInf_le
  · exact ⟨2, fun _ h => two_le_of_admissible h⟩
  · exact admissible_map f hτ

end

theorem main : H1 → H2 → type_of% @OMA.S_wpc_omega_equals_two.main := by
  intro h1 h2 F _
  apply le_antisymm _ (two_le_omega F)
  let p := ringChar F
  have hp : Nat.Prime p ∨ p = 0 := CharP.char_is_prime_or_zero F p
  rcases hp with hp_prime | hp_zero
  · letI : Fact p.Prime := ⟨hp_prime⟩
    letI : CharP F p := ringChar.charP F
    have hω : omega (ZMod p) ≤ 2 := h2 (ZMod p) p
    exact (omega_le_of_hom (ZMod.castHom (dvd_refl p) F)).trans hω
  · letI : CharP F 0 := hp_zero ▸ ringChar.charP F
    letI : CharZero F := CharP.charP_to_charZero F
    exact (omega_le_of_hom (Rat.castHom F)).trans (h1 ℚ)

end OMA.R_wpc_omega_equals_two_R1
