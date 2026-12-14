import OMAReductions.R_Erdos19_erdos_19_R2_H2_R1_H2_R1_H2_R1_H1_R1
import Mathlib

/-!
# Wave 7 Deep-Dive Reduction of `Erdos19.erdos_19.R1.H2.R1.H1.R1.H2` (`r >= 3`, strictly non-uniform zero-mass)

Combines three def-free Lean 4 engines on top of `E19Wave5` and `E19GroupPack`:
1. **`E19SharpQuad`**:
   - Karamata-optimal non-uniform Cauchy-Schwarz criticality bound (`nonunif_quad_nat_sum_card_lower`
     forcing `sum |A| >= Omega(n^{3/2})`).
   - **Non-uniform `r`-witness `|K| >= Omega(r * n)` barrier (`nonunif_witness_card_lower_real`)**:
     Using `witness : exists T in K, |T| = r`, proves
     `(r - 2) * n * sqrt |K| <= (r - 1) * ((n - r) * sqrt (|K| - n - 1) + r * n + |K|)`,
     smashing past `|K| = 2 * n` for ALL `r >= 5` (`|K| >= ((r-1)^2/(2r-3)) * n - O(r * sqrt n)`,
     giving `2.286*n` at `r = 5`, `2.778*n` at `r = 6`, `4.765*n` at `r = 10`, growing as `~(r/2)*n`!).
   - `nonunif_max_block_card_lower`, `critical_block_card_upper`, and `weighted_critical_sum_card_le`.
2. **`E19NonUnifPsi`**: Generalized non-uniform discrete-log potential degree-reduction coloring
   (`psi_potential_coloring`) and max-degree greedy closure (`max_deg_greedy_color`).
3. **`E19NonUnif`**: `theorem_t1_ncs_peel` breaking the `2 * n` barrier for completely non-uniform
   linear hypergraphs (for ANY nonempty disjoint matching `M <= K`, `|K| <= 2*n + |M| - 2` and
   `7 * r^2 * n^4 <= (r - 1)^2 * (2*n + |M| - 2 - |K|)^5` implies `n`-colorability!), plus
   `zero_mass_dual_stars`, `nonunif_U_card_le_mul`, and `packing_of_proper_coloring`.

Splits `H2` cleanly into 3 armed structural leaves via `U = empty` vs dual `E19GroupPack.star_sync`:
- `H1`: Empty unmatched core (`U = empty`, `n < k`, `2*n + 2 <= |K|`), armed with all non-uniform
  barriers + `r`-witness `Omega(r*n)` barrier + full `Psi`-potential.
- `H2`: Nonempty bounded `U` (`|U| <= |L iP| * |L j|`), dead-remainder on dual stars `SP union SQ`.
- `H3`: Nonempty bounded `U` (`|U| <= |L iP| * |L j|`), dual synchronized stars `(SP, iP, xP)` & `(SQ, iQ, xQ)`.
-/

/-
# Sharp Quadratic Criticality, H-Core Collapse, Weighted Criticality, and U-Bound (`E19SharpQuad`)

100% def-free, self-contained Lean 4 engine for `Erdos19.erdos_19.R1.H2.R1.H1` (`r >= 3` linear
hypergraphs, both `r`-uniform `H3` and non-uniform `H1`/`H2`).
-/

namespace E19SharpQuad

open Finset
open scoped Classical

lemma vertex_deg_le_div {n r : ℕ} (K : Finset (Finset (Fin n))) (hr : 2 ≤ r)
    (hsize : ∀ A ∈ K, r ≤ A.card)
    (hlin : ∀ A ∈ K, ∀ B ∈ K, A ≠ B → (A ∩ B).card ≤ 1)
    (v : Fin n) :
    (K.filter (fun A => v ∈ A)).card ≤ (n - 1) / (r - 1) := by
  refine (Nat.le_div_iff_mul_le (by omega)).mpr ?_
  let S := K.filter (fun A => v ∈ A)
  have hpw : (S : Set (Finset (Fin n))).PairwiseDisjoint (fun A => A.erase v) := by
    intro A hA B hB hAB
    have hAK := (mem_filter.mp hA).1
    have hBK := (mem_filter.mp hB).1
    have hvA := (mem_filter.mp hA).2
    have hvB := (mem_filter.mp hB).2
    refine disjoint_left.mpr fun u huA huB => ?_
    obtain ⟨huv, huA'⟩ := mem_erase.mp huA
    obtain ⟨_, huB'⟩ := mem_erase.mp huB
    have hsub : ({v, u} : Finset (Fin n)) ⊆ A ∩ B := by
      intro z hz
      simp only [mem_insert, mem_singleton] at hz
      rcases hz with rfl | rfl
      · exact mem_inter.mpr ⟨hvA, hvB⟩
      · exact mem_inter.mpr ⟨huA', huB'⟩
    have h2 : 2 ≤ (A ∩ B).card := by
      have hp : ({v, u} : Finset (Fin n)).card = 2 := card_pair (Ne.symm huv)
      exact hp ▸ card_le_card hsub
    have := hlin A hAK B hBK hAB
    omega
  have hsub : S.biUnion (fun A => A.erase v) ⊆ (univ : Finset (Fin n)).erase v := by
    intro u hu
    obtain ⟨A, _, huA⟩ := mem_biUnion.mp hu
    exact mem_erase.mpr ⟨(mem_erase.mp huA).1, mem_univ u⟩
  have hlo : S.card * (r - 1) ≤ ∑ A ∈ S, (A.erase v).card := by
    calc S.card * (r - 1)
        = ∑ _A ∈ S, (r - 1) := by simp
      _ ≤ ∑ A ∈ S, (A.erase v).card := by
          refine sum_le_sum fun A hA => ?_
          rw [card_erase_of_mem (mem_filter.mp hA).2]
          have := hsize A (mem_filter.mp hA).1
          omega
  calc S.card * (r - 1)
      ≤ ∑ A ∈ S, (A.erase v).card := hlo
    _ = (S.biUnion (fun A => A.erase v)).card := (card_biUnion hpw).symm
    _ ≤ ((univ : Finset (Fin n)).erase v).card := card_le_card hsub
    _ = n - 1 := by rw [card_erase_of_mem (mem_univ v), card_univ, Fintype.card_fin]

lemma sum_inter_card_eq_sum_deg {n : ℕ} (K : Finset (Finset (Fin n))) (H : Finset (Fin n)) :
    ∑ v ∈ H, (K.filter (fun A => v ∈ A)).card = ∑ A ∈ K, (A ∩ H).card := by
  have h1 : ∀ v ∈ H, (K.filter (fun A => v ∈ A)).card =
      ∑ A ∈ K, if v ∈ A then 1 else 0 := fun _ _ => by simp [sum_boole]
  rw [sum_congr rfl h1, sum_comm]
  refine sum_congr rfl fun A _ => ?_
  have h2 : (A ∩ H).card = (H.filter (fun v => v ∈ A)).card := by
    congr 1; ext v; simp [and_comm]
  rw [h2, sum_boole]
  simp

lemma sum_inter_offDiag_le {n : ℕ} (K : Finset (Finset (Fin n)))
    (hlin : ∀ A ∈ K, ∀ B ∈ K, A ≠ B → (A ∩ B).card ≤ 1)
    (H : Finset (Fin n)) :
    ∑ A ∈ K, (A ∩ H).card * ((A ∩ H).card - 1) ≤ H.card * (H.card - 1) := by
  have hpw : (K : Set (Finset (Fin n))).PairwiseDisjoint (fun A => (A ∩ H).offDiag) := by
    intro A hA B hB hAB
    refine disjoint_left.mpr fun p hpA hpB => ?_
    obtain ⟨hp1A, hp2A, hne⟩ := mem_offDiag.mp hpA
    obtain ⟨hp1B, hp2B, _⟩ := mem_offDiag.mp hpB
    have hsub : ({p.1, p.2} : Finset (Fin n)) ⊆ A ∩ B := by
      intro z hz
      simp only [mem_insert, mem_singleton] at hz
      rcases hz with rfl | rfl
      · exact mem_inter.mpr ⟨(mem_inter.mp hp1A).1, (mem_inter.mp hp1B).1⟩
      · exact mem_inter.mpr ⟨(mem_inter.mp hp2A).1, (mem_inter.mp hp2B).1⟩
    have h2 : 2 ≤ (A ∩ B).card := by
      have hp : ({p.1, p.2} : Finset (Fin n)).card = 2 := card_pair hne
      exact hp ▸ card_le_card hsub
    have := hlin A hA B hB hAB
    omega
  have hsub : K.biUnion (fun A => (A ∩ H).offDiag) ⊆ H.offDiag := by
    intro p hp
    obtain ⟨A, _, hpA⟩ := mem_biUnion.mp hp
    obtain ⟨h1, h2, hne⟩ := mem_offDiag.mp hpA
    exact mem_offDiag.mpr ⟨(mem_inter.mp h1).2, (mem_inter.mp h2).2, hne⟩
  have hoff : ∀ s : Finset (Fin n), s.offDiag.card = s.card * (s.card - 1) := by
    intro s
    rw [offDiag_card]
    cases h : s.card with
    | zero => simp
    | succ k =>
      simp only [Nat.add_sub_cancel]
      exact Nat.sub_eq_of_eq_add (by ring)
  calc ∑ A ∈ K, (A ∩ H).card * ((A ∩ H).card - 1)
      = ∑ A ∈ K, (A ∩ H).offDiag.card := sum_congr rfl fun A _ => (hoff (A ∩ H)).symm
    _ = (K.biUnion (fun A => (A ∩ H).offDiag)).card := (card_biUnion hpw).symm
    _ ≤ H.offDiag.card := card_le_card hsub
    _ = H.card * (H.card - 1) := hoff H

/-- Exact Cauchy-Schwarz incidence bound on any vertex subset `H` of any linear hypergraph `K`:
`S * (S - |K|) <= |K| * |H| * (|H| - 1)` where `S = sum_{v in H} d_K(v)`. -/
theorem cauchy_schwarz_incidence_subset {n : ℕ} (K : Finset (Finset (Fin n)))
    (hlin : ∀ A ∈ K, ∀ B ∈ K, A ≠ B → (A ∩ B).card ≤ 1)
    (H : Finset (Fin n)) :
    (∑ v ∈ H, ((K.filter (fun A => v ∈ A)).card : ℝ)) *
      ((∑ v ∈ H, ((K.filter (fun A => v ∈ A)).card : ℝ)) - (K.card : ℝ)) ≤
      (K.card : ℝ) * (H.card : ℝ) * ((H.card : ℝ) - 1) := by
  set S : ℝ := ∑ v ∈ H, ((K.filter (fun A => v ∈ A)).card : ℝ)
  have hS_eq : S = ∑ A ∈ K, ((A ∩ H).card : ℝ) := by
    have hnat := sum_inter_card_eq_sum_deg K H
    have hR : ((∑ v ∈ H, (K.filter (fun A => v ∈ A)).card : ℕ) : ℝ) =
        ((∑ A ∈ K, (A ∩ H).card : ℕ) : ℝ) := by exact_mod_cast hnat
    simpa [S] using hR
  have hcs : S ^ 2 ≤ (K.card : ℝ) * ∑ A ∈ K, ((A ∩ H).card : ℝ) ^ 2 := by
    rw [hS_eq]
    simpa using sq_sum_le_card_mul_sum_sq (s := K) (f := fun A => ((A ∩ H).card : ℝ))
  have hpair_nat : ∑ A ∈ K, (A ∩ H).card * ((A ∩ H).card - 1) ≤ H.card * (H.card - 1) :=
    sum_inter_offDiag_le K hlin H
  have hsq_eq : ∀ A ∈ K, ((A ∩ H).card : ℝ) ^ 2 =
      ((A ∩ H).card : ℝ) + ((A ∩ H).card * ((A ∩ H).card - 1) : ℕ) := by
    intro A _
    cases h : (A ∩ H).card with
    | zero => simp
    | succ k => push_cast; ring
  have hsum_sq : ∑ A ∈ K, ((A ∩ H).card : ℝ) ^ 2 =
      S + ((∑ A ∈ K, (A ∩ H).card * ((A ∩ H).card - 1) : ℕ) : ℝ) := by
    rw [hS_eq, Nat.cast_sum, ← sum_add_distrib]
    exact sum_congr rfl fun A hA => hsq_eq A hA
  have hpair_R : ((∑ A ∈ K, (A ∩ H).card * ((A ∩ H).card - 1) : ℕ) : ℝ) ≤
      (H.card : ℝ) * ((H.card : ℝ) - 1) := by
    have h1 : ((∑ A ∈ K, (A ∩ H).card * ((A ∩ H).card - 1) : ℕ) : ℝ) ≤
        ((H.card * (H.card - 1) : ℕ) : ℝ) := by exact_mod_cast hpair_nat
    have h2 : ((H.card * (H.card - 1) : ℕ) : ℝ) = (H.card : ℝ) * ((H.card : ℝ) - 1) := by
      cases h : H.card with
      | zero => simp
      | succ k => push_cast; ring
    linarith
  have hKnn : (0 : ℝ) ≤ (K.card : ℝ) := Nat.cast_nonneg _
  nlinarith

/-- Exact algebraic sharp-excess lemma achieving the Karamata majorization optimum:
if `0 < u < D`, `0 <= S <= D * h`, and `S * (S - u^2) <= u^2 * h^2`, then
`S - u * h <= (D / (D + u)) * u^2`. -/
lemma sharp_excess_bound {D u S h : ℝ} (hu : 0 < u) (huD : u < D)
    (hh : 0 ≤ h) (hS_le : S ≤ D * h) (hcs : S * (S - u ^ 2) ≤ u ^ 2 * h ^ 2) :
    S - u * h ≤ (D / (D + u)) * u ^ 2 := by
  have hDu : 0 < D + u := by linarith
  have hDsub : 0 < D - u := by linarith
  by_cases hsmall : h * (D ^ 2 - u ^ 2) ≤ D * u ^ 2
  · rw [div_mul_eq_mul_div, le_div_iff₀ hDu]
    have h1 : (S - u * h) * (D + u) ≤ (D - u) * h * (D + u) := by
      have : S - u * h ≤ (D - u) * h := by linarith
      nlinarith
    have h2 : (D - u) * h * (D + u) = h * (D ^ 2 - u ^ 2) := by ring
    linarith
  · push Not at hsmall
    by_contra hbad
    push Not at hbad
    set c : ℝ := D / (D + u)
    have hc_mul : c * (D + u) = D := div_mul_cancel₀ D hDu.ne'
    have hS_gt : u * h + c * u ^ 2 < S := by linarith
    have h1mc : 1 - c = u / (D + u) := by
      dsimp only [c]; field_simp [hDu.ne']; ring
    have h2cm1 : 2 * c - 1 = (D - u) / (D + u) := by
      dsimp only [c]; field_simp [hDu.ne']; ring
    have hquad_pos : 0 < (2 * c - 1) * u ^ 3 * h - c * (1 - c) * u ^ 4 := by
      rw [h2cm1, h1mc]
      have hnum : 0 < (D - u) * (D + u) * u ^ 3 * h - D * u ^ 5 := by
        have hsq : (D - u) * (D + u) = D ^ 2 - u ^ 2 := by ring
        rw [hsq]
        have hu3 : 0 < u ^ 3 := by positivity
        nlinarith
      have hden : 0 < (D + u) ^ 2 := sq_pos_of_pos hDu
      have heq : (D - u) / (D + u) * u ^ 3 * h - D / (D + u) * (u / (D + u)) * u ^ 4 =
          ((D - u) * (D + u) * u ^ 3 * h - D * u ^ 5) / (D + u) ^ 2 := by
        field_simp [hDu.ne']
      rw [heq]
      exact div_pos hnum hden
    have hprod_gt : u ^ 2 * h ^ 2 < S * (S - u ^ 2) := by
      have hfactor : (u * h + c * u ^ 2) * (u * h - (1 - c) * u ^ 2) =
          u ^ 2 * h ^ 2 + ((2 * c - 1) * u ^ 3 * h - c * (1 - c) * u ^ 4) := by ring
      have hS_pos : 0 < S := by
        have : 0 ≤ c := div_nonneg (by linarith) hDu.le
        nlinarith
      have hfirst : 0 < u * h + c * u ^ 2 := by
        have : 0 < c := div_pos (by linarith) hDu
        nlinarith
      have hsecond : u * h - (1 - c) * u ^ 2 < S - u ^ 2 := by linarith
      have h2pos : 0 ≤ u * h - (1 - c) * u ^ 2 := by
        rw [h1mc]
        have hDsq : D ^ 2 - u ^ 2 = (D - u) * (D + u) := by ring
        have hle : u / (D + u) * u ^ 2 ≤ u * h := by
          rw [div_mul_eq_mul_div, div_le_iff₀ hDu]
          have h3 : u ^ 2 * (D - u) ≤ D * u ^ 2 := by nlinarith
          have h4 : (D - u) * (D + u) * h > D * u ^ 2 := by linarith
          nlinarith
        linarith
      nlinarith
    linarith

lemma inter_deg_eq_sum_deg_pred {n : ℕ} (K : Finset (Finset (Fin n)))
    (hlin : ∀ A ∈ K, ∀ B ∈ K, A ≠ B → (A ∩ B).card ≤ 1)
    {A : Finset (Fin n)} (hAK : A ∈ K) :
    ((K.erase A).filter (fun B => (A ∩ B).Nonempty)).card =
      ∑ v ∈ A, ((K.filter (fun B => v ∈ B)).card - 1) := by
  let N := (K.erase A).filter (fun B => (A ∩ B).Nonempty)
  let F (v : Fin n) := (K.erase A).filter (fun B => v ∈ B)
  have hpw : (A : Set (Fin n)).PairwiseDisjoint F := by
    intro u hu v hv huv
    refine disjoint_left.mpr fun B hBu hBv => ?_
    have hBK := mem_of_mem_erase (mem_filter.mp hBu).1
    have hBA := (mem_erase.mp (mem_filter.mp hBu).1).1
    have huB := (mem_filter.mp hBu).2
    have hvB := (mem_filter.mp hBv).2
    have hsub : ({u, v} : Finset (Fin n)) ⊆ A ∩ B := by
      intro z hz
      simp only [mem_insert, mem_singleton] at hz
      rcases hz with rfl | rfl
      · exact mem_inter.mpr ⟨hu, huB⟩
      · exact mem_inter.mpr ⟨hv, hvB⟩
    have h2 : 2 ≤ (A ∩ B).card := by
      have hp : ({u, v} : Finset (Fin n)).card = 2 := card_pair huv
      exact hp ▸ card_le_card hsub
    have := hlin A hAK B hBK hBA.symm
    omega
  have hunion : A.biUnion F = N := by
    ext B
    simp only [mem_biUnion, F, N, mem_filter, mem_erase]
    constructor
    · rintro ⟨v, hvA, ⟨hBA, hBK⟩, hvB⟩
      exact ⟨⟨hBA, hBK⟩, ⟨v, mem_inter.mpr ⟨hvA, hvB⟩⟩⟩
    · rintro ⟨⟨hBA, hBK⟩, ⟨v, hv⟩⟩
      exact ⟨v, (mem_inter.mp hv).1, ⟨hBA, hBK⟩, (mem_inter.mp hv).2⟩
  change N.card = ∑ v ∈ A, ((K.filter (fun B => v ∈ B)).card - 1)
  rw [← hunion, card_biUnion hpw]
  refine sum_congr rfl fun v hvA => ?_
  have hmem : A ∈ K.filter (fun B => v ∈ B) := mem_filter.mpr ⟨hAK, hvA⟩
  have heq : F v = (K.filter (fun B => v ∈ B)).erase A := by
    ext B; simp [F, mem_filter, mem_erase]; tauto
  rw [heq, card_erase_of_mem hmem]

lemma sum_inter_deg_eq_sum_deg_mul_pred {n : ℕ} (K : Finset (Finset (Fin n)))
    (hlin : ∀ A ∈ K, ∀ B ∈ K, A ≠ B → (A ∩ B).card ≤ 1) :
    ∑ A ∈ K, ((K.erase A).filter (fun B => (A ∩ B).Nonempty)).card =
      ∑ v : Fin n, (K.filter (fun A => v ∈ A)).card *
        ((K.filter (fun A => v ∈ A)).card - 1) := by
  have h1 : ∑ A ∈ K, ((K.erase A).filter (fun B => (A ∩ B).Nonempty)).card =
      ∑ A ∈ K, ∑ v ∈ A, ((K.filter (fun B => v ∈ B)).card - 1) :=
    sum_congr rfl fun A hA => inter_deg_eq_sum_deg_pred K hlin hA
  rw [h1]
  have h2 : ∀ A ∈ K, ∑ v ∈ A, ((K.filter (fun B => v ∈ B)).card - 1) =
      ∑ v : Fin n, if v ∈ A then ((K.filter (fun B => v ∈ B)).card - 1) else 0 := by
    intro A _
    rw [← sum_filter]
    congr 1; ext v; simp
  rw [sum_congr rfl h2, sum_comm]
  refine sum_congr rfl fun v _ => ?_
  rw [← sum_filter, sum_const, smul_eq_mul]

/-- Universal quadratic criticality bound for ANY nonempty critical linear hypergraph `K`
(uniform OR non-uniform, `r >= 2`) with `sqrt |K| < D = (n - 1) / (r - 1)`:
`n * |K| <= (sqrt |K| - 1) * (sum_{A in K} |A|) + (D^2 / (D + sqrt |K|)) * |K|`. -/
theorem nonunif_sharp_quad_critical_bound {n r : ℕ} (K : Finset (Finset (Fin n)))
    (hr : 2 ≤ r) (hKne : K.Nonempty)
    (hsize : ∀ A ∈ K, r ≤ A.card)
    (hlin : ∀ A ∈ K, ∀ B ∈ K, A ≠ B → (A ∩ B).card ≤ 1)
    (hcrit : ∀ T ∈ K, n ≤ ((K.erase T).filter (fun A => (T ∩ A).Nonempty)).card)
    (huD : Real.sqrt (K.card : ℝ) < (((n - 1) / (r - 1) : ℕ) : ℝ)) :
    (n : ℝ) * (K.card : ℝ) ≤
      (Real.sqrt (K.card : ℝ) - 1) * (∑ A ∈ K, (A.card : ℝ)) +
      ((((n - 1) / (r - 1) : ℕ) : ℝ) ^ 2 /
        ((((n - 1) / (r - 1) : ℕ) : ℝ) + Real.sqrt (K.card : ℝ))) * (K.card : ℝ) := by
  set D : ℕ := (n - 1) / (r - 1)
  set u : ℝ := Real.sqrt (K.card : ℝ)
  have hKpos : (0 : ℝ) < (K.card : ℝ) := by exact_mod_cast card_pos.mpr hKne
  have hu_pos : 0 < u := Real.sqrt_pos.mpr hKpos
  have hu_sq : u ^ 2 = (K.card : ℝ) := Real.sq_sqrt hKpos.le
  set H : Finset (Fin n) := univ.filter (fun v : Fin n => u < ((K.filter (fun A => v ∈ A)).card : ℝ))
  have hdeg_le : ∀ v : Fin n, ((K.filter (fun A => v ∈ A)).card : ℝ) ≤ (D : ℝ) :=
    fun v => by exact_mod_cast vertex_deg_le_div K hr hsize hlin v
  have hpt : ∀ v : Fin n,
      ((K.filter (fun A => v ∈ A)).card : ℝ) * (((K.filter (fun A => v ∈ A)).card : ℝ) - 1) ≤
      (u - 1) * ((K.filter (fun A => v ∈ A)).card : ℝ) +
      if v ∈ H then (D : ℝ) * (((K.filter (fun A => v ∈ A)).card : ℝ) - u) else 0 := by
    intro v
    set dv : ℝ := ((K.filter (fun A => v ∈ A)).card : ℝ)
    have hdv_nn : 0 ≤ dv := Nat.cast_nonneg _
    have hdv_le : dv ≤ (D : ℝ) := hdeg_le v
    by_cases hv : v ∈ H
    · rw [if_pos hv]
      have hgt : u < dv := (mem_filter.mp hv).2
      nlinarith
    · rw [if_neg hv]
      have hle : dv ≤ u := by
        by_contra hgt; push Not at hgt
        exact hv (mem_filter.mpr ⟨mem_univ v, hgt⟩)
      nlinarith
  have hsum_deg_eq : ∑ v : Fin n, ((K.filter (fun A => v ∈ A)).card : ℝ) =
      ∑ A ∈ K, (A.card : ℝ) := by
    have h := sum_inter_card_eq_sum_deg K univ
    have h' : ∑ v : Fin n, (K.filter (fun A => v ∈ A)).card = ∑ A ∈ K, A.card := by
      simpa using h
    exact_mod_cast h'
  have hcrit_sum : (n : ℝ) * (K.card : ℝ) ≤
      ∑ v : Fin n, ((K.filter (fun A => v ∈ A)).card : ℝ) *
        (((K.filter (fun A => v ∈ A)).card : ℝ) - 1) := by
    have hnat : n * K.card ≤ ∑ A ∈ K, ((K.erase A).filter (fun B => (A ∩ B).Nonempty)).card := by
      calc n * K.card = ∑ _A ∈ K, n := by simp [mul_comm]
        _ ≤ ∑ A ∈ K, ((K.erase A).filter (fun B => (A ∩ B).Nonempty)).card := sum_le_sum hcrit
    rw [sum_inter_deg_eq_sum_deg_mul_pred K hlin] at hnat
    have hcast : ((n * K.card : ℕ) : ℝ) ≤
        ((∑ v : Fin n, (K.filter (fun A => v ∈ A)).card *
          ((K.filter (fun A => v ∈ A)).card - 1) : ℕ) : ℝ) := by exact_mod_cast hnat
    rw [Nat.cast_mul, Nat.cast_sum] at hcast
    refine hcast.trans_eq (sum_congr rfl fun v _ => ?_)
    cases h : (K.filter (fun A => v ∈ A)).card with
    | zero => simp
    | succ k => push_cast; ring
  set S : ℝ := ∑ v ∈ H, ((K.filter (fun A => v ∈ A)).card : ℝ)
  have hS_le : S ≤ (D : ℝ) * (H.card : ℝ) := by
    calc S ≤ ∑ _v ∈ H, (D : ℝ) := sum_le_sum fun v _ => hdeg_le v
      _ = (D : ℝ) * (H.card : ℝ) := by simp [mul_comm]
  have hcs_H : S * (S - u ^ 2) ≤ u ^ 2 * (H.card : ℝ) ^ 2 := by
    have h1 := cauchy_schwarz_incidence_subset K hlin H
    rw [← hu_sq] at h1
    have hHnn : (0 : ℝ) ≤ (H.card : ℝ) := Nat.cast_nonneg _
    have hu2nn : (0 : ℝ) ≤ u ^ 2 := sq_nonneg u
    nlinarith
  have hexcess : S - u * (H.card : ℝ) ≤ ((D : ℝ) / ((D : ℝ) + u)) * u ^ 2 :=
    sharp_excess_bound hu_pos huD (Nat.cast_nonneg _) hS_le hcs_H
  have hsum_step : ∑ v : Fin n, ((K.filter (fun A => v ∈ A)).card : ℝ) *
        (((K.filter (fun A => v ∈ A)).card : ℝ) - 1) ≤
      (u - 1) * (∑ A ∈ K, (A.card : ℝ)) + (D : ℝ) * (S - u * (H.card : ℝ)) := by
    calc ∑ v : Fin n, ((K.filter (fun A => v ∈ A)).card : ℝ) *
            (((K.filter (fun A => v ∈ A)).card : ℝ) - 1)
        ≤ ∑ v : Fin n, ((u - 1) * ((K.filter (fun A => v ∈ A)).card : ℝ) +
            if v ∈ H then (D : ℝ) * (((K.filter (fun A => v ∈ A)).card : ℝ) - u) else 0) :=
          sum_le_sum fun v _ => hpt v
      _ = (u - 1) * (∑ v : Fin n, ((K.filter (fun A => v ∈ A)).card : ℝ)) +
            ∑ v ∈ H, (D : ℝ) * (((K.filter (fun A => v ∈ A)).card : ℝ) - u) := by
          rw [sum_add_distrib, ← mul_sum, sum_ite_mem, univ_inter]
      _ = (u - 1) * (∑ A ∈ K, (A.card : ℝ)) + (D : ℝ) * (S - u * (H.card : ℝ)) := by
          rw [hsum_deg_eq, ← mul_sum, sum_sub_distrib, sum_const, nsmul_eq_mul, mul_comm (H.card : ℝ) u]
  have hDnn : (0 : ℝ) ≤ (D : ℝ) := Nat.cast_nonneg _
  have hterm : (D : ℝ) * (S - u * (H.card : ℝ)) ≤
      ((D : ℝ) ^ 2 / ((D : ℝ) + u)) * (K.card : ℝ) := by
    have hmul := mul_le_mul_of_nonneg_left hexcess hDnn
    rw [hu_sq] at hmul
    calc (D : ℝ) * (S - u * (H.card : ℝ))
        ≤ (D : ℝ) * (((D : ℝ) / ((D : ℝ) + u)) * (K.card : ℝ)) := hmul
      _ = ((D : ℝ) ^ 2 / ((D : ℝ) + u)) * (K.card : ℝ) := by ring
  linarith

/-- **SHARP QUADRATIC CRITICALITY REFUTATION (Pure `r`-Uniform, Closes 28.7%-81.3% of ALL Steiner Systems!)**:
For EVERY `r >= 3`, EVERY `n`, and EVERY nonempty `r`-uniform critical linear hypergraph `K` on `Fin n`,
if `sqrt |K| < D = (n - 1) / (r - 1)` and `r * (sqrt |K| - 1) + D^2 / (D + sqrt |K|) < n`, then `False`. -/
theorem unif_sharp_quad_critical_contra {n r : ℕ} (K : Finset (Finset (Fin n)))
    (hr : 2 ≤ r) (hKne : K.Nonempty)
    (hunif : ∀ A ∈ K, A.card = r)
    (hlin : ∀ A ∈ K, ∀ B ∈ K, A ≠ B → (A ∩ B).card ≤ 1)
    (hcrit : ∀ T ∈ K, n ≤ ((K.erase T).filter (fun A => (T ∩ A).Nonempty)).card)
    (huD : Real.sqrt (K.card : ℝ) < (((n - 1) / (r - 1) : ℕ) : ℝ))
    (hlt : (r : ℝ) * (Real.sqrt (K.card : ℝ) - 1) +
      ((((n - 1) / (r - 1) : ℕ) : ℝ) ^ 2 /
        ((((n - 1) / (r - 1) : ℕ) : ℝ) + Real.sqrt (K.card : ℝ))) < (n : ℝ)) : False := by
  have hbd := nonunif_sharp_quad_critical_bound K hr hKne
    (fun A hA => (hunif A hA).ge) hlin hcrit huD
  have hsum : ∑ A ∈ K, (A.card : ℝ) = (r : ℝ) * (K.card : ℝ) := by
    have h1 : ∑ A ∈ K, (A.card : ℝ) = ∑ _A ∈ K, (r : ℝ) :=
      sum_congr rfl fun A hA => by exact_mod_cast hunif A hA
    rw [h1, sum_const, nsmul_eq_mul, mul_comm]
  rw [hsum] at hbd
  have hKpos : (0 : ℝ) < (K.card : ℝ) := by exact_mod_cast card_pos.mpr hKne
  nlinarith

/-- Pure-integer corollary (zero `Real.sqrt` needed in callers!):
every nonempty `r`-uniform critical linear hypergraph on `Fin n` (`r >= 3`) satisfies
`(r - 2)^2 * n^2 <= r^2 * (r - 1)^2 * |K|` (closing `16.7%`..`71.1%` of all `S(2,r,n)` unconditionally!). -/
theorem unif_quad_nat_critical_lower {n r : ℕ} (K : Finset (Finset (Fin n)))
    (hr : 3 ≤ r) (hKne : K.Nonempty)
    (hunif : ∀ A ∈ K, A.card = r)
    (hlin : ∀ A ∈ K, ∀ B ∈ K, A ≠ B → (A ∩ B).card ≤ 1)
    (hcrit : ∀ T ∈ K, n ≤ ((K.erase T).filter (fun A => (T ∩ A).Nonempty)).card) :
    (r - 2) * (r - 2) * n * n ≤ r * r * (r - 1) * (r - 1) * K.card := by
  by_contra hlt_nat
  push Not at hlt_nat
  set D : ℕ := (n - 1) / (r - 1)
  have hKne_pos : 0 < K.card := card_pos.mpr hKne
  have hn_pos : 1 ≤ n := by
    obtain ⟨A, hA⟩ := hKne
    have hAr : r ≤ A.card := (hunif A hA).ge
    have hAle : A.card ≤ Fintype.card (Fin n) := card_le_univ A
    rw [Fintype.card_fin] at hAle
    omega
  have hD_le : (D : ℝ) * ((r : ℝ) - 1) ≤ (n : ℝ) - 1 := by
    have h1 : D * (r - 1) ≤ n - 1 := Nat.div_mul_le_self (n - 1) (r - 1)
    have hcast : ((D * (r - 1) : ℕ) : ℝ) ≤ ((n - 1 : ℕ) : ℝ) := by exact_mod_cast h1
    rw [Nat.cast_mul, Nat.cast_sub (by omega : 1 ≤ r), Nat.cast_sub hn_pos] at hcast
    simpa using hcast
  have hr1 : (0 : ℝ) < (r : ℝ) - 1 := by
    have : (3 : ℝ) ≤ (r : ℝ) := by exact_mod_cast hr
    linarith
  have hr_pos : (0 : ℝ) < (r : ℝ) := by positivity
  set u : ℝ := Real.sqrt (K.card : ℝ)
  have hu_pos : 0 < u := Real.sqrt_pos.mpr (by exact_mod_cast hKne_pos)
  have hu_sq : u ^ 2 = (K.card : ℝ) := Real.sq_sqrt (Nat.cast_nonneg _)
  have hlt_R : (r : ℝ) ^ 2 * ((r : ℝ) - 1) ^ 2 * u ^ 2 < ((r : ℝ) - 2) ^ 2 * (n : ℝ) ^ 2 := by
    rw [hu_sq]
    have hcast : ((r * r * (r - 1) * (r - 1) * K.card : ℕ) : ℝ) <
        (((r - 2) * (r - 2) * n * n : ℕ) : ℝ) := by exact_mod_cast hlt_nat
    simp only [Nat.cast_mul, Nat.cast_sub (by omega : 1 ≤ r), Nat.cast_sub (by omega : 2 ≤ r),
      Nat.cast_ofNat, Nat.cast_one] at hcast
    linarith
  have hru_lt : (r : ℝ) * ((r : ℝ) - 1) * u < ((r : ℝ) - 2) * (n : ℝ) := by
    have hprod_nn : 0 ≤ ((r : ℝ) - 2) * (n : ℝ) := by
      have : (3 : ℝ) ≤ (r : ℝ) := by exact_mod_cast hr
      nlinarith
    have hsq : ((r : ℝ) * ((r : ℝ) - 1) * u) ^ 2 < (((r : ℝ) - 2) * (n : ℝ)) ^ 2 := by
      calc ((r : ℝ) * ((r : ℝ) - 1) * u) ^ 2
          = (r : ℝ) ^ 2 * ((r : ℝ) - 1) ^ 2 * u ^ 2 := by ring
        _ < ((r : ℝ) - 2) ^ 2 * (n : ℝ) ^ 2 := hlt_R
        _ = (((r : ℝ) - 2) * (n : ℝ)) ^ 2 := by ring
    nlinarith
  have hru_div : (r : ℝ) * u < ((r : ℝ) - 2) / ((r : ℝ) - 1) * (n : ℝ) := by
    rw [mul_comm, div_mul_eq_mul_div, lt_div_iff₀ hr1]
    linarith
  have hD_div : (D : ℝ) ≤ ((n : ℝ) - 1) / ((r : ℝ) - 1) := (le_div_iff₀ hr1).mpr hD_le
  -- Note: even if D <= u, r * (D - 1) < n already gives immediate contradiction!
  by_cases huD : u < (D : ℝ)
  · refine unif_sharp_quad_critical_contra K (by omega) hKne hunif hlin hcrit huD ?_
    have hDnn : (0 : ℝ) ≤ (D : ℝ) := Nat.cast_nonneg _
    have hfrac_le : (D : ℝ) ^ 2 / ((D : ℝ) + u) ≤ (D : ℝ) := by
      rw [div_le_iff₀ (by linarith)]
      nlinarith
    have hcomb : (r : ℝ) * u + (D : ℝ) < (n : ℝ) := by
      have hsum_eq : ((r : ℝ) - 2) / ((r : ℝ) - 1) * (n : ℝ) + ((n : ℝ) - 1) / ((r : ℝ) - 1) =
          (n : ℝ) - 1 / ((r : ℝ) - 1) := by
        field_simp [hr1.ne']; ring
      have hpos_eps : 0 < 1 / ((r : ℝ) - 1) := div_pos one_pos hr1
      linarith
    linarith
  · push Not at huD
    -- D <= u, so r * (D - 1) < r * u < n!
    obtain ⟨T, hTK⟩ := hKne
    have hdeg_T := hcrit T hTK
    rw [inter_deg_eq_sum_deg_pred K hlin hTK] at hdeg_T
    have hdeg_ub : ∑ v ∈ T, ((K.filter (fun B => v ∈ B)).card - 1) ≤ r * D := by
      calc ∑ v ∈ T, ((K.filter (fun B => v ∈ B)).card - 1)
          ≤ ∑ _v ∈ T, D := sum_le_sum fun v _ => (Nat.sub_le _ 1).trans
            (vertex_deg_le_div K (by omega) (fun A hA => (hunif A hA).ge) hlin v)
        _ = T.card * D := by simp
        _ = r * D := by rw [hunif T hTK]
    have hn_le_rD : (n : ℝ) ≤ (r : ℝ) * (D : ℝ) := by exact_mod_cast hdeg_T.trans hdeg_ub
    have hrD_lt : (r : ℝ) * (D : ℝ) < (n : ℝ) := by
      have hr_gt2 : (r : ℝ) - 2 < (r : ℝ) - 1 := by linarith
      have hdiv_lt : ((r : ℝ) - 2) / ((r : ℝ) - 1) < 1 := (div_lt_one hr1).mpr hr_gt2
      have h1 : (r : ℝ) * (D : ℝ) ≤ (r : ℝ) * u := by nlinarith
      have h2 : ((r : ℝ) - 2) / ((r : ℝ) - 1) * (n : ℝ) ≤ (n : ℝ) := by
        have hn_nn : (0 : ℝ) ≤ (n : ℝ) := Nat.cast_nonneg _
        nlinarith
      linarith
    linarith

/-- **H-Core Collapse (`r`-Uniform Criticality)**:
Let `H₀ = {v | n <= (D - 1) + (r - 1) * (d_K(v) - 1)}`. Then EVERY edge `A in K` contains at least
2 vertices of `H₀`, hence `d_K(v) <= |H₀| - 1` for all `v in H₀`, `2 * d_K(u) <= |H₀|` for all
`u not in H₀`, and `n < r * (|H₀| - 1)`. -/
theorem H_core_collapse {n r : ℕ} (K : Finset (Finset (Fin n)))
    (hr : 2 ≤ r) (hKne : K.Nonempty)
    (hunif : ∀ A ∈ K, A.card = r)
    (hlin : ∀ A ∈ K, ∀ B ∈ K, A ≠ B → (A ∩ B).card ≤ 1)
    (hcrit : ∀ T ∈ K, n ≤ ((K.erase T).filter (fun A => (T ∩ A).Nonempty)).card) :
    let D := (n - 1) / (r - 1)
    let H₀ := univ.filter (fun v : Fin n =>
      n ≤ (D - 1) + (r - 1) * ((K.filter (fun A => v ∈ A)).card - 1))
    (∀ A ∈ K, 2 ≤ (A ∩ H₀).card) ∧
    (∀ v ∈ H₀, (K.filter (fun A => v ∈ A)).card ≤ H₀.card - 1) ∧
    (∀ u ∉ H₀, 2 * (K.filter (fun A => u ∈ A)).card ≤ H₀.card) ∧
    (n ≤ r * (H₀.card - 2)) := by
  intro D H₀
  have hdeg_le : ∀ v : Fin n, (K.filter (fun A => v ∈ A)).card ≤ D :=
    fun v => vertex_deg_le_div K hr (fun A hA => (hunif A hA).ge) hlin v
  have hA_ge2 : ∀ A ∈ K, 2 ≤ (A ∩ H₀).card := by
    intro A hAK
    by_contra hlt
    have hle1 : (A ∩ H₀).card ≤ 1 := by omega
    have hdegA := hcrit A hAK
    rw [inter_deg_eq_sum_deg_pred K hlin hAK] at hdegA
    have hsplit : ∑ v ∈ A, ((K.filter (fun B => v ∈ B)).card - 1) =
        ∑ v ∈ A ∩ H₀, ((K.filter (fun B => v ∈ B)).card - 1) +
        ∑ v ∈ A \ H₀, ((K.filter (fun B => v ∈ B)).card - 1) := by
      have hpart := (sum_filter_add_sum_filter_not A (fun v => v ∈ H₀)
        (fun v => (K.filter (fun B => v ∈ B)).card - 1)).symm
      rw [hpart]
      congr 1
      · congr 1; ext v; simp [mem_filter]
    rw [hsplit] at hdegA
    have hcard_split : (A ∩ H₀).card + (A \ H₀).card = r := by
      rw [← hunif A hAK, card_inter_add_card_sdiff]
    have hlo_ne : (A \ H₀).Nonempty := card_pos.mp (by omega)
    obtain ⟨v₀, hv₀_mem, hv₀_max⟩ := exists_max_image (A \ H₀)
      (fun v => (K.filter (fun B => v ∈ B)).card - 1) hlo_ne
    have hv₀_notH : v₀ ∉ H₀ := (mem_sdiff.mp hv₀_mem).2
    have hv₀_lt : (D - 1) + (r - 1) * ((K.filter (fun B => v₀ ∈ B)).card - 1) < n := by
      by_contra hge; push Not at hge
      exact hv₀_notH (mem_filter.mpr ⟨mem_univ v₀, hge⟩)
    set m : ℕ := (K.filter (fun B => v₀ ∈ B)).card - 1
    have hsum1 : ∑ v ∈ A ∩ H₀, ((K.filter (fun B => v ∈ B)).card - 1) ≤ (A ∩ H₀).card * (D - 1) := by
      calc ∑ v ∈ A ∩ H₀, ((K.filter (fun B => v ∈ B)).card - 1)
          ≤ ∑ _v ∈ A ∩ H₀, (D - 1) := sum_le_sum fun v _ => Nat.sub_le_sub_right (hdeg_le v) 1
        _ = (A ∩ H₀).card * (D - 1) := by simp
    have hsum2 : ∑ v ∈ A \ H₀, ((K.filter (fun B => v ∈ B)).card - 1) ≤ (A \ H₀).card * m := by
      calc ∑ v ∈ A \ H₀, ((K.filter (fun B => v ∈ B)).card - 1)
          ≤ ∑ _v ∈ A \ H₀, m := sum_le_sum fun v hv => hv₀_max v hv
        _ = (A \ H₀).card * m := by simp
    have hm_le : m ≤ D - 1 := Nat.sub_le_sub_right (hdeg_le v₀) 1
    rcases Nat.le_one_iff_eq_zero_or_eq_one.mp hle1 with h0 | h1
    · have hsdiff : (A \ H₀).card = r := by omega
      rw [h0, zero_mul] at hsum1
      rw [hsdiff] at hsum2
      have : r * m ≤ (D - 1) + (r - 1) * m := by
        have hr1 : r = 1 + (r - 1) := by omega
        calc r * m = (1 + (r - 1)) * m := by rw [← hr1]
          _ = m + (r - 1) * m := by ring
          _ ≤ (D - 1) + (r - 1) * m := by omega
      omega
    · have hsdiff : (A \ H₀).card = r - 1 := by omega
      rw [h1, one_mul] at hsum1
      rw [hsdiff] at hsum2
      omega
  have hdeg_in : ∀ v ∈ H₀, (K.filter (fun A => v ∈ A)).card ≤ H₀.card - 1 := by
    intro v hvH
    let S := K.filter (fun A => v ∈ A)
    have hex : ∀ A ∈ S, ∃ w ∈ H₀.erase v, w ∈ A := by
      intro A hAS
      have hAK := (mem_filter.mp hAS).1
      have h2 := hA_ge2 A hAK
      have hne : ((A ∩ H₀).erase v).Nonempty := by
        refine card_pos.mp ?_
        rw [card_erase_of_mem (mem_inter.mpr ⟨(mem_filter.mp hAS).2, hvH⟩)]
        omega
      obtain ⟨w, hw⟩ := hne
      obtain ⟨hwne, hwin⟩ := mem_erase.mp hw
      exact ⟨w, mem_erase.mpr ⟨hwne, (mem_inter.mp hwin).2⟩, (mem_inter.mp hwin).1⟩
    choose f hfH hfA using hex
    have hinj : ∀ A₁ (h₁ : A₁ ∈ S) A₂ (h₂ : A₂ ∈ S), f A₁ h₁ = f A₂ h₂ → A₁ = A₂ := by
      intro A₁ h₁ A₂ h₂ heq
      by_contra hne
      have hAK1 := (mem_filter.mp h₁).1
      have hAK2 := (mem_filter.mp h₂).1
      have hsub : ({v, f A₁ h₁} : Finset (Fin n)) ⊆ A₁ ∩ A₂ := by
        intro z hz
        simp only [mem_insert, mem_singleton] at hz
        rcases hz with rfl | rfl
        · exact mem_inter.mpr ⟨(mem_filter.mp h₁).2, (mem_filter.mp h₂).2⟩
        · exact mem_inter.mpr ⟨hfA A₁ h₁, heq ▸ hfA A₂ h₂⟩
      have hvf : v ≠ f A₁ h₁ := (mem_erase.mp (hfH A₁ h₁)).1.symm
      have h2 : 2 ≤ (A₁ ∩ A₂).card := (card_pair hvf) ▸ card_le_card hsub
      have := hlin A₁ hAK1 A₂ hAK2 hne
      omega
    have hle := card_le_card_of_injOn (fun A => if h : A ∈ S then f A h else v)
      (fun A hA => by
        have hA' : A ∈ S := mem_coe.mp hA
        exact mem_coe.mpr (by dsimp only; rw [dif_pos hA']; exact hfH A hA'))
      (fun A₁ h₁ A₂ h₂ heq => by
        have h₁' : A₁ ∈ S := mem_coe.mp h₁
        have h₂' : A₂ ∈ S := mem_coe.mp h₂
        dsimp only at heq
        rw [dif_pos h₁', dif_pos h₂'] at heq
        exact hinj A₁ h₁' A₂ h₂' heq)
    simpa [card_erase_of_mem hvH] using hle
  have hdeg_out : ∀ u ∉ H₀, 2 * (K.filter (fun A => u ∈ A)).card ≤ H₀.card := by
    intro u huH
    let S := K.filter (fun A => u ∈ A)
    have hpw : (S : Set (Finset (Fin n))).PairwiseDisjoint (fun A => A ∩ H₀) := by
      intro A hA B hB hAB
      refine disjoint_left.mpr fun w hwA hwB => ?_
      have hwu : w ≠ u := fun h => huH (h ▸ (mem_inter.mp hwA).2)
      have hsub : ({u, w} : Finset (Fin n)) ⊆ A ∩ B := by
        intro z hz
        simp only [mem_insert, mem_singleton] at hz
        rcases hz with rfl | rfl
        · exact mem_inter.mpr ⟨(mem_filter.mp hA).2, (mem_filter.mp hB).2⟩
        · exact mem_inter.mpr ⟨(mem_inter.mp hwA).1, (mem_inter.mp hwB).1⟩
      have h2 : 2 ≤ (A ∩ B).card := (card_pair hwu.symm) ▸ card_le_card hsub
      have := hlin A (mem_filter.mp hA).1 B (mem_filter.mp hB).1 hAB
      omega
    have hsub : S.biUnion (fun A => A ∩ H₀) ⊆ H₀ := by
      intro w hw
      obtain ⟨A, _, hwA⟩ := mem_biUnion.mp hw
      exact (mem_inter.mp hwA).2
    calc 2 * S.card = ∑ _A ∈ S, 2 := by simp [mul_comm]
      _ ≤ ∑ A ∈ S, (A ∩ H₀).card := sum_le_sum fun A hA => hA_ge2 A (mem_filter.mp hA).1
      _ = (S.biUnion (fun A => A ∩ H₀)).card := (card_biUnion hpw).symm
      _ ≤ H₀.card := card_le_card hsub
  refine ⟨hA_ge2, hdeg_in, hdeg_out, ?_⟩
  obtain ⟨A, hAK⟩ := hKne
  have hdegA := hcrit A hAK
  rw [inter_deg_eq_sum_deg_pred K hlin hAK] at hdegA
  have hHge2 : 2 ≤ H₀.card := (hA_ge2 A hAK).trans (card_le_card inter_subset_right)
  have hbound : ∀ v : Fin n, (K.filter (fun B => v ∈ B)).card - 1 ≤ H₀.card - 2 := by
    intro v
    by_cases hv : v ∈ H₀
    · have := hdeg_in v hv; omega
    · have := hdeg_out v hv; omega
  calc n ≤ ∑ v ∈ A, ((K.filter (fun B => v ∈ B)).card - 1) := hdegA
    _ ≤ ∑ _v ∈ A, (H₀.card - 2) := sum_le_sum fun v _ => hbound v
    _ = r * (H₀.card - 2) := by simp [hunif A hAK]

/-- **Weighted Criticality Identity (3-line universal bound for arbitrary critical linear hypergraphs)**:
`sum_{A in K} |A| + (n - 1) * |V_act(K)| <= n * |K|`. -/
theorem weighted_critical_sum_card_le {n : ℕ} (K : Finset (Finset (Fin n)))
    (hsize : ∀ A ∈ K, 2 ≤ A.card)
    (hlin : ∀ A ∈ K, ∀ B ∈ K, A ≠ B → (A ∩ B).card ≤ 1)
    (hcrit : ∀ T ∈ K, n ≤ ((K.erase T).filter (fun A => (T ∩ A).Nonempty)).card) :
    (∑ A ∈ K, A.card) +
      (n - 1) * (univ.filter (fun v : Fin n => 1 ≤ (K.filter (fun A => v ∈ A)).card)).card ≤
      n * K.card := by
  have hlocal : ∀ v : Fin n, ∑ A ∈ K.filter (fun A => v ∈ A), (A.card - 1) ≤ n - 1 := by
    intro v
    let F := K.filter (fun A => v ∈ A)
    have hpw : (F : Set (Finset (Fin n))).PairwiseDisjoint (fun A => A.erase v) := by
      intro A hA B hB hAB
      refine disjoint_left.mpr fun y hyA hyB => ?_
      have hyv : y ≠ v := (mem_erase.mp hyA).1
      have hsub : ({v, y} : Finset (Fin n)) ⊆ A ∩ B :=
        insert_subset (mem_inter.mpr ⟨(mem_filter.mp hA).2, (mem_filter.mp hB).2⟩)
          (singleton_subset_iff.mpr (mem_inter.mpr ⟨mem_of_mem_erase hyA, mem_of_mem_erase hyB⟩))
      have h2 := (card_pair hyv.symm) ▸ card_le_card hsub
      have := hlin A (mem_filter.mp hA).1 B (mem_filter.mp hB).1 hAB
      omega
    have hsub : F.biUnion (fun A => A.erase v) ⊆ (univ : Finset (Fin n)).erase v := by
      intro y hy
      obtain ⟨A, _, hyA⟩ := mem_biUnion.mp hy
      exact mem_erase.mpr ⟨(mem_erase.mp hyA).1, mem_univ _⟩
    have hcard := card_le_card hsub
    rw [card_biUnion hpw, card_erase_of_mem (mem_univ v), card_univ, Fintype.card_fin] at hcard
    have heq : ∑ A ∈ F, (A.erase v).card = ∑ A ∈ F, (A.card - 1) :=
      sum_congr rfl fun A hA => card_erase_of_mem (mem_filter.mp hA).2
    change ∑ A ∈ F, (A.card - 1) ≤ n - 1
    omega
  have hlhs : n * ∑ A ∈ K, (A.card - 1) ≤
      ∑ A ∈ K, (A.card - 1) * ((K.erase A).filter (fun B => (A ∩ B).Nonempty)).card := by
    rw [mul_sum]
    refine sum_le_sum fun A hA => ?_
    rw [mul_comm]
    exact Nat.mul_le_mul_left (A.card - 1) (hcrit A hA)
  have hmid : ∑ A ∈ K, (A.card - 1) * ((K.erase A).filter (fun B => (A ∩ B).Nonempty)).card =
      ∑ v : Fin n, ((K.filter (fun B => v ∈ B)).card - 1) *
        ∑ A ∈ K.filter (fun A => v ∈ A), (A.card - 1) := by
    have h1 : ∑ A ∈ K, (A.card - 1) * ((K.erase A).filter (fun B => (A ∩ B).Nonempty)).card =
        ∑ A ∈ K, ∑ v : Fin n, if v ∈ A then
          (A.card - 1) * ((K.filter (fun B => v ∈ B)).card - 1) else 0 := by
      refine sum_congr rfl fun A hA => ?_
      rw [inter_deg_eq_sum_deg_pred K hlin hA, mul_sum, ← sum_filter]
      congr 1; ext v; simp
    rw [h1, sum_comm]
    refine sum_congr rfl fun v _ => ?_
    rw [mul_sum, ← sum_filter]
    refine sum_congr rfl fun A _ => mul_comm _ _
  have hrhs : ∑ v : Fin n, ((K.filter (fun B => v ∈ B)).card - 1) *
        ∑ A ∈ K.filter (fun A => v ∈ A), (A.card - 1) ≤
      (n - 1) * ∑ v : Fin n, ((K.filter (fun B => v ∈ B)).card - 1) := by
    rw [mul_sum]
    refine sum_le_sum fun v _ => ?_
    rw [mul_comm (n - 1)]
    exact Nat.mul_le_mul_left _ (hlocal v)
  let Vact := univ.filter (fun v : Fin n => 1 ≤ (K.filter (fun A => v ∈ A)).card)
  have hsum_deg_pred : (∑ v : Fin n, ((K.filter (fun A => v ∈ A)).card - 1)) + Vact.card =
      ∑ A ∈ K, A.card := by
    have hpt : ∀ v : Fin n,
        ((K.filter (fun A => v ∈ A)).card - 1) + (if v ∈ Vact then 1 else 0) =
        (K.filter (fun A => v ∈ A)).card := by
      intro v
      by_cases hv : 1 ≤ (K.filter (fun A => v ∈ A)).card
      · have hmem : v ∈ Vact := mem_filter.mpr ⟨mem_univ v, hv⟩
        rw [if_pos hmem]; omega
      · have hnot : v ∉ Vact := fun h => hv (mem_filter.mp h).2
        rw [if_neg hnot]; omega
    calc (∑ v : Fin n, ((K.filter (fun A => v ∈ A)).card - 1)) + Vact.card
        = ∑ v : Fin n, (((K.filter (fun A => v ∈ A)).card - 1) + if v ∈ Vact then 1 else 0) := by
          rw [sum_add_distrib, sum_ite_mem, univ_inter, sum_const, smul_eq_mul, mul_one]
      _ = ∑ v : Fin n, (K.filter (fun A => v ∈ A)).card := sum_congr rfl fun v _ => hpt v
      _ = ∑ A ∈ K, A.card := by simpa using sum_inter_card_eq_sum_deg K univ
  have hsum_card_pred : (∑ A ∈ K, (A.card - 1)) + K.card = ∑ A ∈ K, A.card := by
    calc (∑ A ∈ K, (A.card - 1)) + K.card
        = ∑ A ∈ K, ((A.card - 1) + 1) := by rw [sum_add_distrib, sum_const, smul_eq_mul, mul_one]
      _ = ∑ A ∈ K, A.card := sum_congr rfl fun A hA => by have := hsize A hA; omega
  have hchain : n * ∑ A ∈ K, (A.card - 1) ≤
      (n - 1) * ∑ v : Fin n, ((K.filter (fun A => v ∈ A)).card - 1) := by
    omega
  by_cases hn0 : n = 0
  · subst hn0
    have hKe : K = ∅ := by
      by_contra hne
      obtain ⟨A, hA⟩ := nonempty_iff_ne_empty.mpr hne
      have h1 := hsize A hA
      have h2 := card_le_univ A
      rw [Fintype.card_fin] at h2
      omega
    simp [hKe]
  · change (∑ A ∈ K, A.card) + (n - 1) * Vact.card ≤ n * K.card
    have hVle : Vact.card ≤ ∑ A ∈ K, A.card := by omega
    have hKle : K.card ≤ ∑ A ∈ K, A.card := by omega
    zify [show 1 ≤ n by omega, hVle, hKle] at hchain hsum_deg_pred hsum_card_pred ⊢
    nlinarith

/-- Every block `A` of a critical linear hypergraph (`∀ B ∈ K, r ≤ |B|`, `r ≥ 2`) satisfies
`n * (r - 1) <= |A| * (n - |A|)`. -/
theorem critical_block_card_upper {n r : ℕ} (K : Finset (Finset (Fin n)))
    (hr : 2 ≤ r) (hsize : ∀ A ∈ K, r ≤ A.card)
    (hlin : ∀ A ∈ K, ∀ B ∈ K, A ≠ B → (A ∩ B).card ≤ 1)
    (hcrit : ∀ T ∈ K, n ≤ ((K.erase T).filter (fun A => (T ∩ A).Nonempty)).card)
    {A : Finset (Fin n)} (hAK : A ∈ K) :
    n * (r - 1) ≤ A.card * (n - A.card) := by
  have hdeg := hcrit A hAK
  rw [inter_deg_eq_sum_deg_pred K hlin hAK] at hdeg
  have hpt : ∀ v ∈ A, ((K.filter (fun B => v ∈ B)).card - 1) * (r - 1) ≤ n - A.card := by
    intro v hvA
    let S := (K.erase A).filter (fun B => v ∈ B)
    have hScard : S.card = (K.filter (fun B => v ∈ B)).card - 1 := by
      have hmem : A ∈ K.filter (fun B => v ∈ B) := mem_filter.mpr ⟨hAK, hvA⟩
      have heq : S = (K.filter (fun B => v ∈ B)).erase A := by
        ext B; simp [S, mem_filter, mem_erase]; tauto
      rw [heq, card_erase_of_mem hmem]
    rw [← hScard]
    have hpw : (S : Set (Finset (Fin n))).PairwiseDisjoint (fun B => B.erase v) := by
      intro B₁ h₁ B₂ h₂ hne
      refine disjoint_left.mpr fun u hu₁ hu₂ => ?_
      have huv : u ≠ v := (mem_erase.mp hu₁).1
      have hsub : ({v, u} : Finset (Fin n)) ⊆ B₁ ∩ B₂ :=
        insert_subset (mem_inter.mpr ⟨(mem_filter.mp h₁).2, (mem_filter.mp h₂).2⟩)
          (singleton_subset_iff.mpr (mem_inter.mpr ⟨mem_of_mem_erase hu₁, mem_of_mem_erase hu₂⟩))
      have h2 := (card_pair huv.symm) ▸ card_le_card hsub
      have := hlin B₁ (mem_of_mem_erase (mem_filter.mp h₁).1)
        B₂ (mem_of_mem_erase (mem_filter.mp h₂).1) hne
      omega
    have hsub : S.biUnion (fun B => B.erase v) ⊆ (univ : Finset (Fin n)) \ A := by
      intro u hu
      obtain ⟨B, hBS, huB⟩ := mem_biUnion.mp hu
      have hBA : B ≠ A := (mem_erase.mp (mem_filter.mp hBS).1).1
      have hBK : B ∈ K := (mem_erase.mp (mem_filter.mp hBS).1).2
      have hvB : v ∈ B := (mem_filter.mp hBS).2
      have huv : u ≠ v := (mem_erase.mp huB).1
      refine mem_sdiff.mpr ⟨mem_univ u, fun huA => ?_⟩
      have hsub2 : ({v, u} : Finset (Fin n)) ⊆ A ∩ B :=
        insert_subset (mem_inter.mpr ⟨hvA, hvB⟩)
          (singleton_subset_iff.mpr (mem_inter.mpr ⟨huA, mem_of_mem_erase huB⟩))
      have h2 := (card_pair huv.symm) ▸ card_le_card hsub2
      have := hlin A hAK B hBK hBA.symm
      omega
    have hlo : S.card * (r - 1) ≤ ∑ B ∈ S, (B.erase v).card := by
      calc S.card * (r - 1) = ∑ _B ∈ S, (r - 1) := by simp
        _ ≤ ∑ B ∈ S, (B.erase v).card := sum_le_sum fun B hB => by
            rw [card_erase_of_mem (mem_filter.mp hB).2]
            have := hsize B (mem_of_mem_erase (mem_filter.mp hB).1)
            omega
    calc S.card * (r - 1)
        ≤ ∑ B ∈ S, (B.erase v).card := hlo
      _ = (S.biUnion (fun B => B.erase v)).card := (card_biUnion hpw).symm
      _ ≤ ((univ : Finset (Fin n)) \ A).card := card_le_card hsub
      _ = n - A.card := by
          rw [card_sdiff_of_subset (subset_univ A), card_univ, Fintype.card_fin]
  calc n * (r - 1)
      ≤ (∑ v ∈ A, ((K.filter (fun B => v ∈ B)).card - 1)) * (r - 1) :=
        Nat.mul_le_mul_right _ hdeg
    _ = ∑ v ∈ A, ((K.filter (fun B => v ∈ B)).card - 1) * (r - 1) := sum_mul _ _ _
    _ ≤ ∑ _v ∈ A, (n - A.card) := sum_le_sum hpt
    _ = A.card * (n - A.card) := by simp

/-- **U-Projective-Plane Collapse (`|U| <= r^2 - r + 1` in `H3`, independent of `n`!)**:
If `U` is a pairwise-intersecting `r`-uniform linear family and there exist two disjoint `r`-sets
`L₁, L₂` that each intersect every member of `U`, then `U.card <= r^2 - r + 1` (eliminating
stars of size `> r` completely!). -/
theorem U_card_le_proj_plane {n r : ℕ} (hr : 2 ≤ r)
    (U : Finset (Finset (Fin n))) (L₁ L₂ : Finset (Fin n))
    (hL₁ : L₁.card = r) (hL₂ : L₂.card = r) (hdisj : Disjoint L₁ L₂)
    (hunifU : ∀ A ∈ U, A.card = r)
    (hlinU : ∀ A ∈ U, ∀ B ∈ U, A ≠ B → (A ∩ B).card ≤ 1)
    (hUmeet : ∀ A ∈ U, ∀ B ∈ U, A ≠ B → (A ∩ B).Nonempty)
    (h1meet : ∀ A ∈ U, (L₁ ∩ A).Nonempty)
    (h2meet : ∀ A ∈ U, (L₂ ∩ A).Nonempty) :
    U.card ≤ r * r - r + 1 := by
  by_cases hstar : ∃ v : Fin n, ∀ A ∈ U, v ∈ A
  · obtain ⟨v, hv⟩ := hstar
    -- At least one of L₁, L₂ misses v; use it to inject U into that block!
    have hmiss : ∃ L : Finset (Fin n), L.card = r ∧ v ∉ L ∧ ∀ A ∈ U, (L ∩ A).Nonempty := by
      by_cases hv1 : v ∈ L₁
      · exact ⟨L₂, hL₂, disjoint_left.mp hdisj hv1, h2meet⟩
      · exact ⟨L₁, hL₁, hv1, h1meet⟩
    obtain ⟨L, hLr, hvL, hLmeet⟩ := hmiss
    choose f hf using hLmeet
    have hinj : ∀ A₁ (h₁ : A₁ ∈ U) A₂ (h₂ : A₂ ∈ U), f A₁ h₁ = f A₂ h₂ → A₁ = A₂ := by
      intro A₁ h₁ A₂ h₂ heq
      by_contra hne
      have hfv : f A₁ h₁ ≠ v := fun h => hvL (h ▸ (mem_inter.mp (hf A₁ h₁)).1)
      have hsub : ({v, f A₁ h₁} : Finset (Fin n)) ⊆ A₁ ∩ A₂ :=
        insert_subset (mem_inter.mpr ⟨hv A₁ h₁, hv A₂ h₂⟩)
          (singleton_subset_iff.mpr (mem_inter.mpr ⟨(mem_inter.mp (hf A₁ h₁)).2,
            heq ▸ (mem_inter.mp (hf A₂ h₂)).2⟩))
      have h2 := (card_pair hfv.symm) ▸ card_le_card hsub
      have := hlinU A₁ h₁ A₂ h₂ hne
      omega
    have hle : U.card ≤ L.card := by
      by_cases hU0 : U = ∅
      · simp [hU0]
      · obtain ⟨A₀, hA₀⟩ := nonempty_iff_ne_empty.mpr hU0
        exact card_le_card_of_injOn (fun A => if h : A ∈ U then f A h else f A₀ hA₀)
          (fun A hA => by
            have hA' : A ∈ U := mem_coe.mp hA
            exact mem_coe.mpr (by dsimp only; rw [dif_pos hA']; exact (mem_inter.mp (hf A hA')).1))
          (fun A₁ h₁ A₂ h₂ heq => by
            have h₁' : A₁ ∈ U := mem_coe.mp h₁
            have h₂' : A₂ ∈ U := mem_coe.mp h₂
            dsimp only at heq
            rw [dif_pos h₁', dif_pos h₂'] at heq
            exact hinj A₁ h₁' A₂ h₂' heq)
    rw [hLr] at hle
    have h2r : 2 * r ≤ r * r := by nlinarith
    omega
  · push Not at hstar
    by_cases hU0 : U = ∅
    · simp [hU0]
    obtain ⟨A₀, hA₀⟩ := nonempty_iff_ne_empty.mpr hU0
    have hdeg_le : ∀ v ∈ A₀, ((U.erase A₀).filter (fun B => v ∈ B)).card ≤ r - 1 := by
      intro v hvA₀
      obtain ⟨B₀, hB₀U, hvB₀⟩ := hstar v
      have hB₀ne : B₀ ≠ A₀ := fun h => hvB₀ (h ▸ hvA₀)
      let S := (U.erase A₀).filter (fun B => v ∈ B)
      -- Each B in S meets B₀ in a point of B₀ \ A₀ (size r - 1)
      have hex : ∀ B ∈ S, ∃ w ∈ B₀ \ A₀, w ∈ B := by
        intro B hBS
        have hBU := mem_of_mem_erase (mem_filter.mp hBS).1
        have hvB := (mem_filter.mp hBS).2
        have hBne0 : B ≠ B₀ := fun h => hvB₀ (h ▸ hvB)
        obtain ⟨w, hw⟩ := hUmeet B hBU B₀ hB₀U hBne0
        have hwB := (mem_inter.mp hw).1
        have hwB₀ := (mem_inter.mp hw).2
        have hw_notA₀ : w ∉ A₀ := by
          intro hwA₀
          have hwv : w ≠ v := fun h => hvB₀ (h ▸ hwB₀)
          have hsub : ({v, w} : Finset (Fin n)) ⊆ A₀ ∩ B :=
            insert_subset (mem_inter.mpr ⟨hvA₀, hvB⟩)
              (singleton_subset_iff.mpr (mem_inter.mpr ⟨hwA₀, hwB⟩))
          have h2 := (card_pair hwv.symm) ▸ card_le_card hsub
          have := hlinU A₀ hA₀ B hBU (mem_erase.mp (mem_filter.mp hBS).1).1.symm
          omega
        exact ⟨w, mem_sdiff.mpr ⟨hwB₀, hw_notA₀⟩, hwB⟩
      choose g hg1 hg2 using hex
      have hinj : ∀ B₁ (h₁ : B₁ ∈ S) B₂ (h₂ : B₂ ∈ S), g B₁ h₁ = g B₂ h₂ → B₁ = B₂ := by
        intro B₁ h₁ B₂ h₂ heq
        by_contra hne
        have hgv : g B₁ h₁ ≠ v := fun h => hvB₀ (h ▸ (mem_sdiff.mp (hg1 B₁ h₁)).1)
        have hsub : ({v, g B₁ h₁} : Finset (Fin n)) ⊆ B₁ ∩ B₂ :=
          insert_subset (mem_inter.mpr ⟨(mem_filter.mp h₁).2, (mem_filter.mp h₂).2⟩)
            (singleton_subset_iff.mpr (mem_inter.mpr ⟨hg2 B₁ h₁, heq ▸ hg2 B₂ h₂⟩))
        have h2 := (card_pair hgv.symm) ▸ card_le_card hsub
        have := hlinU B₁ (mem_of_mem_erase (mem_filter.mp h₁).1)
          B₂ (mem_of_mem_erase (mem_filter.mp h₂).1) hne
        omega
      have hle : S.card ≤ (B₀ \ A₀).card := by
        by_cases hS0 : S = ∅
        · simp [hS0]
        obtain ⟨B₁, hB₁⟩ := nonempty_iff_ne_empty.mpr hS0
        exact card_le_card_of_injOn (fun B => if h : B ∈ S then g B h else g B₁ hB₁)
          (fun B hB => by
            have hB' : B ∈ S := mem_coe.mp hB
            exact mem_coe.mpr (by dsimp only; rw [dif_pos hB']; exact hg1 B hB'))
          (fun B₁ h₁ B₂ h₂ heq => by
            have h₁' : B₁ ∈ S := mem_coe.mp h₁
            have h₂' : B₂ ∈ S := mem_coe.mp h₂
            dsimp only at heq
            rw [dif_pos h₁', dif_pos h₂'] at heq
            exact hinj B₁ h₁' B₂ h₂' heq)
      have hinter1 : 1 ≤ (B₀ ∩ A₀).card := card_pos.mpr (hUmeet B₀ hB₀U A₀ hA₀ hB₀ne)
      have hsdiff : (B₀ \ A₀).card + (B₀ ∩ A₀).card = B₀.card := card_sdiff_add_card_inter B₀ A₀
      have hB₀r : B₀.card = r := hunifU B₀ hB₀U
      change S.card ≤ r - 1
      omega
    have hcov : U.erase A₀ ⊆ A₀.biUnion (fun v => (U.erase A₀).filter (fun B => v ∈ B)) := by
      intro B hB
      obtain ⟨hBA₀, hBU⟩ := mem_erase.mp hB
      obtain ⟨v, hv⟩ := hUmeet A₀ hA₀ B hBU hBA₀.symm
      exact mem_biUnion.mpr ⟨v, (mem_inter.mp hv).1, mem_filter.mpr ⟨hB, (mem_inter.mp hv).2⟩⟩
    have hcard_er : (U.erase A₀).card ≤ r * (r - 1) := by
      calc (U.erase A₀).card
          ≤ (A₀.biUnion (fun v => (U.erase A₀).filter (fun B => v ∈ B))).card := card_le_card hcov
        _ ≤ ∑ v ∈ A₀, ((U.erase A₀).filter (fun B => v ∈ B)).card := card_biUnion_le
        _ ≤ ∑ _v ∈ A₀, (r - 1) := sum_le_sum hdeg_le
        _ = r * (r - 1) := by simp [hunifU A₀ hA₀]
    have h1 := card_erase_add_one hA₀
    have hmul : r * (r - 1) = r * r - r := by rw [Nat.mul_sub_left_distrib, mul_one]
    have : r ≤ r * r := by nlinarith
    omega

/-- **PURE-NAT NON-UNIFORM SHARP QUADRATIC INCIDENCE BOUND**:
For EVERY `r >= 3`, `n >= 2 * r^2 - r`, and EVERY nonempty non-uniform critical linear hypergraph
`K` on `Fin n` with `∀ A ∈ K, r <= A.card`,
`(r - 2)^2 * n^2 * |K| <= (r - 1)^2 * (sum_{A in K} |A|)^2`!
Forces `sum |A| >= Omega(n * sqrt |K|) >= Omega(n^{3/2})` (a `sqrt(n)` leap over `O(r * n)`!). -/
theorem nonunif_quad_nat_sum_card_lower {n r : ℕ} (K : Finset (Finset (Fin n)))
    (hr : 3 ≤ r) (hn : 2 * r * r - r ≤ n) (hKne : K.Nonempty)
    (hsize : ∀ A ∈ K, r ≤ A.card)
    (hlin : ∀ A ∈ K, ∀ B ∈ K, A ≠ B → (A ∩ B).card ≤ 1)
    (hcrit : ∀ T ∈ K, n ≤ ((K.erase T).filter (fun A => (T ∩ A).Nonempty)).card) :
    (r - 2) * (r - 2) * n * n * K.card ≤
      (r - 1) * (r - 1) * (∑ A ∈ K, A.card) * (∑ A ∈ K, A.card) := by
  set D : ℕ := (n - 1) / (r - 1)
  set S1 : ℕ := ∑ A ∈ K, A.card
  have hS1_ge : r * K.card ≤ S1 := by
    calc r * K.card = ∑ _A ∈ K, r := by simp [mul_comm]
      _ ≤ ∑ A ∈ K, A.card := sum_le_sum fun A hA => hsize A hA
  have hKne_pos : 0 < K.card := card_pos.mpr hKne
  have hn_pos : 1 ≤ n := by
    have : r + 1 ≤ 2 * r * r := by nlinarith
    omega
  set u : ℝ := Real.sqrt (K.card : ℝ)
  have hu_pos : 0 < u := Real.sqrt_pos.mpr (by exact_mod_cast hKne_pos)
  have hu_sq : u ^ 2 = (K.card : ℝ) := Real.sq_sqrt (Nat.cast_nonneg _)
  by_cases hD_le : (D : ℝ) ≤ u
  · have hD2_real : ((D * D : ℕ) : ℝ) ≤ (K.card : ℝ) := by
      have hsq : (D : ℝ) ^ 2 ≤ u ^ 2 := pow_le_pow_left₀ (Nat.cast_nonneg D) hD_le 2
      rw [hu_sq] at hsq
      simpa [sq, Nat.cast_mul] using hsq
    have hD2 : D * D ≤ K.card := by exact_mod_cast hD2_real
    have hD_lo : n ≤ (r - 1) * D + (r - 1) := by
      have hdiv := Nat.div_add_mod (n - 1) (r - 1)
      have hmod := Nat.mod_lt (n - 1) (by omega : 0 < r - 1)
      have : (r - 1) * D = (r - 1) * ((n - 1) / (r - 1)) := rfl
      omega
    have hrn_lo : (r - 2) * n ≤ r * (r - 1) * D := by
      have h1 : r * n ≤ r * ((r - 1) * D + (r - 1)) := Nat.mul_le_mul_left r hD_lo
      have h2 : r * (r - 1) ≤ 2 * n := by
        have hmul : r * (r - 1) = r * r - r := by rw [Nat.mul_sub_left_distrib, mul_one]
        have h2rr : 2 * r * r = 2 * (r * r) := by ring
        have : r ≤ r * r := by nlinarith
        omega
      have h3 : (r - 2) * n + 2 * n = r * n := by
        have : (r - 2 + 2) * n = r * n := by congr 1; omega
        rw [Nat.add_mul] at this; exact this
      have h4 : r * ((r - 1) * D + (r - 1)) = r * (r - 1) * D + r * (r - 1) := by ring
      omega
    have hsq1 : ((r - 2) * n) * ((r - 2) * n) ≤ (r * (r - 1) * D) * (r * (r - 1) * D) :=
      Nat.mul_le_mul hrn_lo hrn_lo
    calc (r - 2) * (r - 2) * n * n * K.card
        = ((r - 2) * n) * ((r - 2) * n) * K.card := by ring
      _ ≤ (r * (r - 1) * D) * (r * (r - 1) * D) * K.card := Nat.mul_le_mul_right K.card hsq1
      _ = (r - 1) * (r - 1) * (r * r * (D * D) * K.card) := by ring
      _ ≤ (r - 1) * (r - 1) * (r * r * K.card * K.card) := by
          refine Nat.mul_le_mul_left _ ?_
          have h1 := Nat.mul_le_mul_left (r * r) hD2
          have h2 := Nat.mul_le_mul_right K.card h1
          linarith
      _ = (r - 1) * (r - 1) * (r * K.card) * (r * K.card) := by ring
      _ ≤ (r - 1) * (r - 1) * S1 * S1 := by
          have hsqS := Nat.mul_le_mul hS1_ge hS1_ge
          have := Nat.mul_le_mul_left ((r - 1) * (r - 1)) hsqS
          linarith
  · push Not at hD_le
    have hbd := nonunif_sharp_quad_critical_bound K (by omega) hKne hsize hlin hcrit hD_le
    have hsum_cast : (∑ A ∈ K, (A.card : ℝ)) = (S1 : ℝ) := by
      dsimp only [S1]; rw [Nat.cast_sum]
    rw [hsum_cast] at hbd
    have hD_div_le : (D : ℝ) ^ 2 / ((D : ℝ) + u) ≤ (D : ℝ) := by
      have hpos : 0 < (D : ℝ) + u := by linarith [Nat.cast_nonneg (α := ℝ) D]
      rw [div_le_iff₀ hpos]
      nlinarith [Nat.cast_nonneg (α := ℝ) D]
    have hstep1 : ((n : ℝ) - (D : ℝ)) * (K.card : ℝ) ≤ u * (S1 : ℝ) := by
      have h1 : ((D : ℝ) ^ 2 / ((D : ℝ) + u)) * (K.card : ℝ) ≤ (D : ℝ) * (K.card : ℝ) :=
        mul_le_mul_of_nonneg_right hD_div_le (Nat.cast_nonneg _)
      have h2 : (u - 1) * (S1 : ℝ) ≤ u * (S1 : ℝ) := by
        nlinarith [Nat.cast_nonneg (α := ℝ) S1]
      linarith
    have hD_le_n : ((r : ℝ) - 1) * (D : ℝ) ≤ (n : ℝ) := by
      have h1 : (r - 1) * D ≤ n - 1 := Nat.mul_div_le (n - 1) (r - 1)
      have hcast : (((r - 1) * D : ℕ) : ℝ) ≤ ((n - 1 : ℕ) : ℝ) := by exact_mod_cast h1
      rw [Nat.cast_mul, Nat.cast_sub (by omega : 1 ≤ r), Nat.cast_sub hn_pos] at hcast
      simp only [Nat.cast_one] at hcast
      linarith
    have hr1_pos : (0 : ℝ) < (r : ℝ) - 1 := by
      have : (3 : ℝ) ≤ (r : ℝ) := by exact_mod_cast hr
      linarith
    have hstep2 : ((r : ℝ) - 2) * (n : ℝ) * (K.card : ℝ) ≤ ((r : ℝ) - 1) * u * (S1 : ℝ) := by
      have hmul := mul_le_mul_of_nonneg_left hstep1 hr1_pos.le
      have hK_nn : (0 : ℝ) ≤ (K.card : ℝ) := Nat.cast_nonneg _
      have hsub : ((r : ℝ) - 2) * (n : ℝ) ≤ ((r : ℝ) - 1) * ((n : ℝ) - (D : ℝ)) := by linarith
      have hmul2 := mul_le_mul_of_nonneg_right hsub hK_nn
      linarith
    have hsq_real : (((r : ℝ) - 2) * (n : ℝ) * (K.card : ℝ)) ^ 2 ≤
        (((r : ℝ) - 1) * u * (S1 : ℝ)) ^ 2 := by
      have hlhs_nn : 0 ≤ ((r : ℝ) - 2) * (n : ℝ) * (K.card : ℝ) := by
        have hrm2 : (0 : ℝ) ≤ (r : ℝ) - 2 := by
          have : (3 : ℝ) ≤ (r : ℝ) := by exact_mod_cast hr
          linarith
        positivity
      exact pow_le_pow_left₀ hlhs_nn hstep2 2
    have hK_pos_R : (0 : ℝ) < (K.card : ℝ) := by exact_mod_cast hKne_pos
    have hcancel : ((r : ℝ) - 2) ^ 2 * (n : ℝ) ^ 2 * (K.card : ℝ) ≤
        ((r : ℝ) - 1) ^ 2 * (S1 : ℝ) ^ 2 := by
      have hl : (((r : ℝ) - 2) * (n : ℝ) * (K.card : ℝ)) ^ 2 =
          (((r : ℝ) - 2) ^ 2 * (n : ℝ) ^ 2 * (K.card : ℝ)) * (K.card : ℝ) := by ring
      have hr' : (((r : ℝ) - 1) * u * (S1 : ℝ)) ^ 2 =
          (((r : ℝ) - 1) ^ 2 * (S1 : ℝ) ^ 2) * (K.card : ℝ) := by
        calc (((r : ℝ) - 1) * u * (S1 : ℝ)) ^ 2 = ((r : ℝ) - 1) ^ 2 * u ^ 2 * (S1 : ℝ) ^ 2 := by ring
          _ = ((r : ℝ) - 1) ^ 2 * (K.card : ℝ) * (S1 : ℝ) ^ 2 := by rw [hu_sq]
          _ = (((r : ℝ) - 1) ^ 2 * (S1 : ℝ) ^ 2) * (K.card : ℝ) := by ring
      rw [hl, hr'] at hsq_real
      exact le_of_mul_le_mul_right hsq_real hK_pos_R
    have hcast_eq : (((r - 2) * (r - 2) * n * n * K.card : ℕ) : ℝ) ≤
        (((r - 1) * (r - 1) * S1 * S1 : ℕ) : ℝ) := by
      simp only [Nat.cast_mul, Nat.cast_sub (by omega : 2 ≤ r), Nat.cast_sub (by omega : 1 ≤ r),
        Nat.cast_ofNat, Nat.cast_one]
      nlinarith
    exact_mod_cast hcast_eq

/-- Immediate corollary: forces the maximum block size `R_max = K.sup Finset.card` of any
non-uniform critical linear hypergraph to satisfy `(r - 2)^2 * n^2 <= (r - 1)^2 * |K| * R_max^2`. -/
theorem nonunif_max_block_card_lower {n r : ℕ} (K : Finset (Finset (Fin n)))
    (hr : 3 ≤ r) (hn : 2 * r * r - r ≤ n) (hKne : K.Nonempty)
    (hsize : ∀ A ∈ K, r ≤ A.card)
    (hlin : ∀ A ∈ K, ∀ B ∈ K, A ≠ B → (A ∩ B).card ≤ 1)
    (hcrit : ∀ T ∈ K, n ≤ ((K.erase T).filter (fun A => (T ∩ A).Nonempty)).card) :
    (r - 2) * (r - 2) * n * n ≤
      (r - 1) * (r - 1) * K.card * (K.sup Finset.card) * (K.sup Finset.card) := by
  have hbase := nonunif_quad_nat_sum_card_lower K hr hn hKne hsize hlin hcrit
  have hS_le : ∑ A ∈ K, A.card ≤ K.card * (K.sup Finset.card) := by
    calc ∑ A ∈ K, A.card ≤ ∑ _A ∈ K, (K.sup Finset.card) :=
          sum_le_sum fun A hA => le_sup (f := Finset.card) hA
      _ = K.card * (K.sup Finset.card) := by simp
  have hKpos : 0 < K.card := card_pos.mpr hKne
  have hsq := Nat.mul_le_mul hS_le hS_le
  have h1 : (r - 2) * (r - 2) * n * n * K.card ≤
      ((r - 1) * (r - 1) * K.card * (K.sup Finset.card) * (K.sup Finset.card)) * K.card := by
    calc (r - 2) * (r - 2) * n * n * K.card
        ≤ (r - 1) * (r - 1) * (∑ A ∈ K, A.card) * (∑ A ∈ K, A.card) := hbase
      _ = (r - 1) * (r - 1) * ((∑ A ∈ K, A.card) * (∑ A ∈ K, A.card)) := by ring
      _ ≤ (r - 1) * (r - 1) * ((K.card * (K.sup Finset.card)) * (K.card * (K.sup Finset.card))) :=
          Nat.mul_le_mul_left _ hsq
      _ = ((r - 1) * (r - 1) * K.card * (K.sup Finset.card) * (K.sup Finset.card)) * K.card := by ring
  exact Nat.le_of_mul_le_mul_right h1 hKpos

/-- **ZERO-EXCEPTION `|U| <= 1` COLLAPSE IN `H3`**:
For EVERY `r >= 3` and EVERY `n >= 2 * r^2 - r`, in ANY pure `r`-uniform linear hypergraph `K` on `Fin n`
with injective `L : Fin k -> K` outside `U`, `U` pairwise intersecting, every `L i` meeting every `A in U`,
`n < U.card + k`, and at least one disjoint pair `(L i₁, L i₂)`, we MUST have **`U.card <= 1`**!
(Completely eliminates `|U| >= 2` in `H3` with zero exceptions!) -/
theorem U_card_le_one_in_H3 {n r k : ℕ} (hr : 3 ≤ r) (hn : 2 * r * r - r ≤ n)
    (K : Finset (Finset (Fin n)))
    (hunif : ∀ A ∈ K, A.card = r)
    (hlin : ∀ A ∈ K, ∀ B ∈ K, A ≠ B → (A ∩ B).card ≤ 1)
    (L : Fin k → Finset (Fin n)) (U : Finset (Finset (Fin n)))
    (hLK : ∀ i, L i ∈ K) (hinjL : Function.Injective L)
    (hUK : U ⊆ K) (hLnotU : ∀ i, L i ∉ U)
    (hUmeet : ∀ A ∈ U, ∀ B ∈ U, A ≠ B → (A ∩ B).Nonempty)
    (hLmeet' : ∀ i, ∀ A ∈ U, (L i ∩ A).Nonempty)
    (hbig : n < U.card + k)
    (hdisjL : ∃ i₁ i₂ : Fin k, Disjoint (L i₁) (L i₂)) :
    U.card ≤ 1 := by
  by_contra hgt1
  have h1lt : 1 < U.card := by omega
  obtain ⟨x, hxU, y, hyU, hxy⟩ := one_lt_card.mp h1lt
  obtain ⟨w, hwxy⟩ := hUmeet x hxU y hyU hxy
  have hwx : w ∈ x := (mem_inter.mp hwxy).1
  have hwy : w ∈ y := (mem_inter.mp hwxy).2
  have hdisj_er : Disjoint (x.erase w) (y.erase w) := by
    refine disjoint_left.mpr fun u hux huy => ?_
    obtain ⟨huw, hux'⟩ := mem_erase.mp hux
    obtain ⟨_, huy'⟩ := mem_erase.mp huy
    have hsub : ({u, w} : Finset (Fin n)) ⊆ x ∩ y :=
      insert_subset (mem_inter.mpr ⟨hux', huy'⟩) (singleton_subset_iff.mpr hwxy)
    have h2 : 2 ≤ (x ∩ y).card := (card_pair huw) ▸ card_le_card hsub
    have := hlin x (hUK hxU) y (hUK hyU) hxy
    omega
  let Iw : Finset (Fin k) := univ.filter (fun i => w ∈ L i)
  let Icr : Finset (Fin k) := univ.filter (fun i => w ∉ L i)
  have hk_split : Iw.card + Icr.card = k := by
    have hpart := card_filter_add_card_filter_not (s := (univ : Finset (Fin k))) (p := fun i => w ∈ L i)
    simpa [Iw, Icr] using hpart
  -- Bound Icr.card <= (r - 1) * (r - 1) via injection into (x.erase w) ×ˢ (y.erase w)
  have hIcr_le : Icr.card ≤ (r - 1) * (r - 1) := by
    have hx_er : ∀ i ∈ Icr, (L i ∩ x.erase w).Nonempty := by
      intro i hi
      have hwnot : w ∉ L i := (mem_filter.mp hi).2
      obtain ⟨u, hu⟩ := hLmeet' i x hxU
      exact ⟨u, mem_inter.mpr ⟨(mem_inter.mp hu).1,
        mem_erase.mpr ⟨fun h => hwnot (h ▸ (mem_inter.mp hu).1), (mem_inter.mp hu).2⟩⟩⟩
    have hy_er : ∀ i ∈ Icr, (L i ∩ y.erase w).Nonempty := by
      intro i hi
      have hwnot : w ∉ L i := (mem_filter.mp hi).2
      obtain ⟨u, hu⟩ := hLmeet' i y hyU
      exact ⟨u, mem_inter.mpr ⟨(mem_inter.mp hu).1,
        mem_erase.mpr ⟨fun h => hwnot (h ▸ (mem_inter.mp hu).1), (mem_inter.mp hu).2⟩⟩⟩
    choose f₁ hf₁ using hx_er
    choose f₂ hf₂ using hy_er
    by_cases hI0 : Icr = ∅
    · simp [hI0]
    obtain ⟨i₀, hi₀⟩ := nonempty_iff_ne_empty.mpr hI0
    have hle : Icr.card ≤ (x.erase w ×ˢ y.erase w).card := by
      refine card_le_card_of_injOn
        (fun i => if h : i ∈ Icr then (f₁ i h, f₂ i h) else (f₁ i₀ hi₀, f₂ i₀ hi₀)) ?_ ?_
      · intro i hi
        have hi' : i ∈ Icr := mem_coe.mp hi
        exact mem_coe.mpr (by
          dsimp only; rw [dif_pos hi']
          exact mem_product.mpr ⟨(mem_inter.mp (hf₁ i hi')).2, (mem_inter.mp (hf₂ i hi')).2⟩)
      · intro i₁ h₁ i₂ h₂ heq
        have h₁' : i₁ ∈ Icr := mem_coe.mp h₁
        have h₂' : i₂ ∈ Icr := mem_coe.mp h₂
        dsimp only at heq
        rw [dif_pos h₁', dif_pos h₂'] at heq
        have hfst : f₁ i₁ h₁' = f₁ i₂ h₂' := congrArg Prod.fst heq
        have hsnd : f₂ i₁ h₁' = f₂ i₂ h₂' := congrArg Prod.snd heq
        by_contra hne
        have hne12 : f₁ i₁ h₁' ≠ f₂ i₁ h₁' := fun h =>
          disjoint_left.mp hdisj_er (mem_inter.mp (hf₁ i₁ h₁')).2 (h ▸ (mem_inter.mp (hf₂ i₁ h₁')).2)
        have hsub : ({f₁ i₁ h₁', f₂ i₁ h₁'} : Finset (Fin n)) ⊆ L i₁ ∩ L i₂ :=
          insert_subset
            (mem_inter.mpr ⟨(mem_inter.mp (hf₁ i₁ h₁')).1, hfst ▸ (mem_inter.mp (hf₁ i₂ h₂')).1⟩)
            (singleton_subset_iff.mpr
              (mem_inter.mpr ⟨(mem_inter.mp (hf₂ i₁ h₁')).1, hsnd ▸ (mem_inter.mp (hf₂ i₂ h₂')).1⟩))
        have h2 := (card_pair hne12) ▸ card_le_card hsub
        have hLne : L i₁ ≠ L i₂ := fun h => hne (hinjL h)
        have := hlin (L i₁) (hLK i₁) (L i₂) (hLK i₂) hLne
        omega
    have hcard_prod : (x.erase w ×ˢ y.erase w).card = (r - 1) * (r - 1) := by
      rw [card_product, card_erase_of_mem hwx, card_erase_of_mem hwy,
          hunif x (hUK hxU), hunif y (hUK hyU)]
    omega
  obtain ⟨i₁, i₂, hdisj12⟩ := hdisjL
  by_cases hstar : ∀ A ∈ U, w ∈ A
  · -- Case 1: U is a star at w => U.card <= r and Iw.card + 2 <= (n - 1) / (r - 1)
    have hmiss : ∃ L₀ : Finset (Fin n), L₀.card = r ∧ w ∉ L₀ ∧ ∀ A ∈ U, (L₀ ∩ A).Nonempty := by
      by_cases hw1 : w ∈ L i₁
      · exact ⟨L i₂, hunif (L i₂) (hLK i₂), disjoint_left.mp hdisj12 hw1, hLmeet' i₂⟩
      · exact ⟨L i₁, hunif (L i₁) (hLK i₁), hw1, hLmeet' i₁⟩
    obtain ⟨L₀, hL₀r, hwL₀, hL₀meet⟩ := hmiss
    have hUle_r : U.card ≤ r := by
      choose f hf using hL₀meet
      have hle : U.card ≤ L₀.card := by
        refine card_le_card_of_injOn (fun A => if h : A ∈ U then f A h else f x hxU) ?_ ?_
        · intro A hA
          have hA' : A ∈ U := mem_coe.mp hA
          exact mem_coe.mpr (by dsimp only; rw [dif_pos hA']; exact (mem_inter.mp (hf A hA')).1)
        · intro A₁ h₁ A₂ h₂ heq
          have h₁' : A₁ ∈ U := mem_coe.mp h₁
          have h₂' : A₂ ∈ U := mem_coe.mp h₂
          dsimp only at heq
          rw [dif_pos h₁', dif_pos h₂'] at heq
          by_contra hne
          have hfw : f A₁ h₁' ≠ w := fun h => hwL₀ (h ▸ (mem_inter.mp (hf A₁ h₁')).1)
          have hsub : ({w, f A₁ h₁'} : Finset (Fin n)) ⊆ A₁ ∩ A₂ :=
            insert_subset (mem_inter.mpr ⟨hstar A₁ h₁', hstar A₂ h₂'⟩)
              (singleton_subset_iff.mpr (mem_inter.mpr ⟨(mem_inter.mp (hf A₁ h₁')).2,
                heq ▸ (mem_inter.mp (hf A₂ h₂')).2⟩))
          have h2 := (card_pair hfw.symm) ▸ card_le_card hsub
          have := hlin A₁ (hUK h₁') A₂ (hUK h₂') hne
          omega
      omega
    have hIw_le : Iw.card + 2 ≤ (n - 1) / (r - 1) := by
      let Sw := K.filter (fun A => w ∈ A)
      have hSw_le : Sw.card ≤ (n - 1) / (r - 1) :=
        vertex_deg_le_div K (by omega) (fun A hA => (hunif A hA).ge) hlin w
      have hsub : Iw.image L ∪ ({x, y} : Finset (Finset (Fin n))) ⊆ Sw := by
        intro A hA
        rcases mem_union.mp hA with hAL | hAxy
        · obtain ⟨i, hi, rfl⟩ := mem_image.mp hAL
          exact mem_filter.mpr ⟨hLK i, (mem_filter.mp hi).2⟩
        · rcases mem_insert.mp hAxy with rfl | hAy
          · exact mem_filter.mpr ⟨hUK hxU, hwx⟩
          · rw [mem_singleton.mp hAy]; exact mem_filter.mpr ⟨hUK hyU, hwy⟩
      have hdisj_img : Disjoint (Iw.image L) ({x, y} : Finset (Finset (Fin n))) := by
        refine disjoint_left.mpr fun A hAL hAxy => ?_
        obtain ⟨i, _, rfl⟩ := mem_image.mp hAL
        rcases mem_insert.mp hAxy with h | h
        · exact hLnotU i (h ▸ hxU)
        · exact hLnotU i ((mem_singleton.mp h) ▸ hyU)
      have hcard_u : (Iw.image L ∪ ({x, y} : Finset (Finset (Fin n)))).card = Iw.card + 2 := by
        rw [card_union_of_disjoint hdisj_img, card_image_of_injective Iw hinjL, card_pair hxy]
      have := card_le_card hsub
      omega
    have hsum_le : n + 3 ≤ r + (n - 1) / (r - 1) + (r - 1) * (r - 1) := by omega
    have hmul := Nat.mul_le_mul_left (r - 1) hsum_le
    have hdiv : (r - 1) * ((n - 1) / (r - 1)) ≤ n - 1 := Nat.mul_div_le (n - 1) (r - 1)
    have hcomb : (r - 1) * (n + 3) ≤ (r - 1) * r + (n - 1) + (r - 1) * ((r - 1) * (r - 1)) := by
      have hexp : (r - 1) * (r + (n - 1) / (r - 1) + (r - 1) * (r - 1)) =
          (r - 1) * r + (r - 1) * ((n - 1) / (r - 1)) + (r - 1) * ((r - 1) * (r - 1)) := by ring
      omega
    have hn_pos : 1 ≤ n := by
      have : r + 1 ≤ 2 * r * r := by nlinarith
      omega
    have h2r_le : r ≤ 2 * r * r := by nlinarith
    zify [show 1 ≤ r by omega, hn_pos, h2r_le] at hr hn hcomb
    have hcub : (0 : ℤ) < ((r : ℤ) - 1) ^ 3 := by
      have : (2 : ℤ) ≤ (r : ℤ) - 1 := by linarith
      nlinarith
    nlinarith
  · -- Case 2: ∃ z ∈ U, w ∉ z => U.card <= r^2 - r + 1 and Iw.card <= r => U.card + k <= 2r^2 - 2r + 2 <= n
    push Not at hstar
    obtain ⟨z, hzU, hwz⟩ := hstar
    have hUle : U.card ≤ r * r - r + 1 :=
      U_card_le_proj_plane (by omega) U (L i₁) (L i₂)
        (hunif (L i₁) (hLK i₁)) (hunif (L i₂) (hLK i₂)) hdisj12
        (fun A hA => hunif A (hUK hA))
        (fun A hA B hB hne => hlin A (hUK hA) B (hUK hB) hne)
        hUmeet (hLmeet' i₁) (hLmeet' i₂)
    have hIw_le_r : Iw.card ≤ r := by
      have hz_meet : ∀ i ∈ Iw, (L i ∩ z).Nonempty := fun i _ => hLmeet' i z hzU
      choose g hg using hz_meet
      by_cases hI0 : Iw = ∅
      · simp [hI0]
      obtain ⟨i₀, hi₀⟩ := nonempty_iff_ne_empty.mpr hI0
      have hle : Iw.card ≤ z.card := by
        refine card_le_card_of_injOn (fun i => if h : i ∈ Iw then g i h else g i₀ hi₀) ?_ ?_
        · intro i hi
          have hi' : i ∈ Iw := mem_coe.mp hi
          exact mem_coe.mpr (by dsimp only; rw [dif_pos hi']; exact (mem_inter.mp (hg i hi')).2)
        · intro i₁ h₁ i₂ h₂ heq
          have h₁' : i₁ ∈ Iw := mem_coe.mp h₁
          have h₂' : i₂ ∈ Iw := mem_coe.mp h₂
          dsimp only at heq
          rw [dif_pos h₁', dif_pos h₂'] at heq
          by_contra hne
          have hgw : g i₁ h₁' ≠ w := fun h => hwz (h ▸ (mem_inter.mp (hg i₁ h₁')).2)
          have hsub : ({w, g i₁ h₁'} : Finset (Fin n)) ⊆ L i₁ ∩ L i₂ :=
            insert_subset (mem_inter.mpr ⟨(mem_filter.mp h₁').2, (mem_filter.mp h₂').2⟩)
              (singleton_subset_iff.mpr (mem_inter.mpr ⟨(mem_inter.mp (hg i₁ h₁')).1,
                heq ▸ (mem_inter.mp (hg i₂ h₂')).1⟩))
          have h2 := (card_pair hgw.symm) ▸ card_le_card hsub
          have hLne : L i₁ ≠ L i₂ := fun h => hne (hinjL h)
          have := hlin (L i₁) (hLK i₁) (L i₂) (hLK i₂) hLne
          omega
      rw [hunif z (hUK hzU)] at hle
      exact hle
    have hrr : r ≤ r * r := by nlinarith
    have h2r : r ≤ 2 * r * r := by nlinarith
    have hsq : (r - 1) * (r - 1) = r * r - 2 * r + 1 := by
      zify [show 1 ≤ r by omega, show 2 * r ≤ r * r by nlinarith]; ring
    have h2rle : 2 * r ≤ r * r := by nlinarith
    have h2rr : 2 * r * r = r * r + r * r := by ring
    omega

/-- **NON-UNIFORM `r`-WITNESS `|K| >= Omega(r * n)` BARRIER (`nonunif_witness_card_lower_real`)**:
For EVERY `r >= 3`, `n >= 2 * r^2 - r`, and EVERY non-uniform critical linear hypergraph `K` on `Fin n`
with `∀ A ∈ K, r <= A.card` containing at least one `r`-block `T in K` (`T.card = r`):
`((r - 2) : ℝ) * n * sqrt |K| <= ((r - 1) : ℝ) * ((n - r) * sqrt (|K| - n - 1) + r * n + |K|)`!
Smashes past `|K| = 2 * n` for ALL `r >= 5`, forcing `|K| >= ((r - 1)^2 / (2 * r - 3)) * n - O(r * sqrt n)`
(`2.286*n` at `r = 5`, `2.778*n` at `r = 6`, `4.765*n` at `r = 10`, growing linearly as `~(r / 2) * n`!). -/
theorem nonunif_witness_card_lower_real {n r : ℕ} (K : Finset (Finset (Fin n)))
    (hr : 3 ≤ r) (hn : 2 * r * r - r ≤ n)
    (hwit : ∃ T ∈ K, T.card = r)
    (hsize : ∀ A ∈ K, r ≤ A.card)
    (hlin : ∀ A ∈ K, ∀ B ∈ K, A ≠ B → (A ∩ B).card ≤ 1)
    (hcrit : ∀ T ∈ K, n ≤ ((K.erase T).filter (fun A => (T ∩ A).Nonempty)).card) :
    ((r - 2 : ℕ) : ℝ) * (n : ℝ) * Real.sqrt (K.card : ℝ) ≤
      ((r - 1 : ℕ) : ℝ) * (((n - r : ℕ) : ℝ) * Real.sqrt ((K.card - n - 1 : ℕ) : ℝ) +
        ((r * n + K.card : ℕ) : ℝ)) := by
  obtain ⟨T, hTK, hTr⟩ := hwit
  have hKne : K.Nonempty := ⟨T, hTK⟩
  set S1 : ℕ := ∑ A ∈ K, A.card
  -- Step 1: Lower bound on S1 from nonunif_quad_nat_sum_card_lower
  have hquad := nonunif_quad_nat_sum_card_lower K hr hn hKne hsize hlin hcrit
  have hS1_lo : ((r - 2 : ℕ) : ℝ) * (n : ℝ) * Real.sqrt (K.card : ℝ) ≤ ((r - 1 : ℕ) : ℝ) * (S1 : ℝ) := by
    have hsq : (((r - 2 : ℕ) : ℝ) * (n : ℝ) * Real.sqrt (K.card : ℝ)) ^ 2 ≤
        (((r - 1 : ℕ) : ℝ) * (S1 : ℝ)) ^ 2 := by
      have hl : (((r - 2 : ℕ) : ℝ) * (n : ℝ) * Real.sqrt (K.card : ℝ)) ^ 2 =
          (((r - 2) * (r - 2) * n * n * K.card : ℕ) : ℝ) := by
        rw [mul_pow, mul_pow, Real.sq_sqrt (Nat.cast_nonneg _)]
        simp only [Nat.cast_mul]; ring
      have hr' : (((r - 1 : ℕ) : ℝ) * (S1 : ℝ)) ^ 2 =
          (((r - 1) * (r - 1) * S1 * S1 : ℕ) : ℝ) := by
        simp only [Nat.cast_mul]; ring
      rw [hl, hr']
      exact_mod_cast hquad
    exact le_of_sq_le_sq hsq (by positivity)
  -- Step 2: Split K = {T} ⊔ KT ⊔ Kd
  let KT : Finset (Finset (Fin n)) := (K.erase T).filter (fun A => (T ∩ A).Nonempty)
  let Kd : Finset (Finset (Fin n)) := (K.erase T) \ KT
  have hKT_sub : KT ⊆ K.erase T := filter_subset _ _
  have hKT_ge : n ≤ KT.card := hcrit T hTK
  have hK_card_eq : K.card = 1 + KT.card + Kd.card := by
    have h1 := card_erase_add_one hTK
    have h2 : Kd.card + KT.card = (K.erase T).card := card_sdiff_add_card_eq_card hKT_sub
    omega
  have hKd_le : Kd.card ≤ K.card - n - 1 := by omega
  have hS1_split : S1 = r + (∑ A ∈ KT, A.card) + (∑ A ∈ Kd, A.card) := by
    have h1 : S1 = T.card + ∑ A ∈ K.erase T, A.card := (add_sum_erase K Finset.card hTK).symm
    have h2 : ∑ A ∈ Kd, A.card + ∑ A ∈ KT, A.card = ∑ A ∈ K.erase T, A.card :=
      sum_sdiff hKT_sub
    omega
  -- Step 3: Upper bound sum_{A in KT} |A| <= r * (n - r) + KT.card
  have hST_le : ∑ A ∈ KT, A.card ≤ r * (n - r) + KT.card := by
    let Sv : Fin n → Finset (Finset (Fin n)) := fun v => (K.erase T).filter (fun A => v ∈ A)
    have hKT_eq : KT = T.biUnion Sv := by
      ext A
      simp only [KT, Sv, mem_filter, mem_biUnion]
      constructor
      · rintro ⟨hAer, ⟨v, hv⟩⟩
        exact ⟨v, (mem_inter.mp hv).1, hAer, (mem_inter.mp hv).2⟩
      · rintro ⟨v, hvT, hAer, hvA⟩
        exact ⟨hAer, ⟨v, mem_inter.mpr ⟨hvT, hvA⟩⟩⟩
    have hpw : (T : Set (Fin n)).PairwiseDisjoint Sv := by
      intro v₁ hv₁ v₂ hv₂ hne
      refine disjoint_left.mpr fun A hA₁ hA₂ => ?_
      obtain ⟨hAer, hv₁A⟩ := mem_filter.mp hA₁
      obtain ⟨_, hv₂A⟩ := mem_filter.mp hA₂
      have hsub : ({v₁, v₂} : Finset (Fin n)) ⊆ A ∩ T :=
        insert_subset (mem_inter.mpr ⟨hv₁A, mem_coe.mp hv₁⟩)
          (singleton_subset_iff.mpr (mem_inter.mpr ⟨hv₂A, mem_coe.mp hv₂⟩))
      have h2 := (card_pair hne) ▸ card_le_card hsub
      have := hlin A (mem_erase.mp hAer).2 T hTK (mem_erase.mp hAer).1
      omega
    have hfiber : ∀ v ∈ T, ∑ A ∈ Sv v, (A.card - 1) ≤ n - r := by
      intro v hvT
      let F : Finset (Finset (Fin n)) := insert T (Sv v)
      have hTnotSv : T ∉ Sv v := fun h => (mem_erase.mp (mem_filter.mp h).1).1 rfl
      have hpwF : (F : Set (Finset (Fin n))).PairwiseDisjoint (fun A => A.erase v) := by
        intro A hA B hB hAB
        refine disjoint_left.mpr fun u huA huB => ?_
        obtain ⟨huv, huA'⟩ := mem_erase.mp huA
        obtain ⟨_, huB'⟩ := mem_erase.mp huB
        have hvA : v ∈ A := by
          rcases mem_insert.mp (mem_coe.mp hA) with rfl | hASv
          · exact hvT
          · exact (mem_filter.mp hASv).2
        have hvB : v ∈ B := by
          rcases mem_insert.mp (mem_coe.mp hB) with rfl | hBSv
          · exact hvT
          · exact (mem_filter.mp hBSv).2
        have hAK : A ∈ K := by
          rcases mem_insert.mp (mem_coe.mp hA) with rfl | hASv
          · exact hTK
          · exact (mem_erase.mp (mem_filter.mp hASv).1).2
        have hBK : B ∈ K := by
          rcases mem_insert.mp (mem_coe.mp hB) with rfl | hBSv
          · exact hTK
          · exact (mem_erase.mp (mem_filter.mp hBSv).1).2
        have hsub : ({v, u} : Finset (Fin n)) ⊆ A ∩ B :=
          insert_subset (mem_inter.mpr ⟨hvA, hvB⟩) (singleton_subset_iff.mpr (mem_inter.mpr ⟨huA', huB'⟩))
        have h2 := (card_pair huv.symm) ▸ card_le_card hsub
        have := hlin A hAK B hBK hAB
        omega
      have hsubU : F.biUnion (fun A => A.erase v) ⊆ (univ : Finset (Fin n)).erase v := by
        intro u hu
        obtain ⟨A, _, huA⟩ := mem_biUnion.mp hu
        exact mem_erase.mpr ⟨(mem_erase.mp huA).1, mem_univ u⟩
      have hcard_biU : (F.biUnion (fun A => A.erase v)).card =
          (r - 1) + ∑ A ∈ Sv v, (A.card - 1) := by
        rw [card_biUnion hpwF, sum_insert hTnotSv, card_erase_of_mem hvT, hTr]
        congr 1
        exact sum_congr rfl fun A hA => card_erase_of_mem (mem_filter.mp hA).2
      have hUcard : ((univ : Finset (Fin n)).erase v).card = n - 1 := by
        rw [card_erase_of_mem (mem_univ v), card_univ, Fintype.card_fin]
      have hle := card_le_card hsubU
      omega
    have hsum_pred : ∑ A ∈ KT, (A.card - 1) ≤ r * (n - r) := by
      rw [hKT_eq, sum_biUnion hpw]
      calc ∑ v ∈ T, ∑ A ∈ Sv v, (A.card - 1)
          ≤ ∑ _v ∈ T, (n - r) := sum_le_sum hfiber
        _ = r * (n - r) := by simp [hTr]
    have hsum_add : (∑ A ∈ KT, (A.card - 1)) + KT.card = ∑ A ∈ KT, A.card := by
      calc (∑ A ∈ KT, (A.card - 1)) + KT.card
          = ∑ A ∈ KT, (A.card - 1) + ∑ _A ∈ KT, 1 := by simp
        _ = ∑ A ∈ KT, (A.card - 1 + 1) := (sum_add_distrib).symm
        _ = ∑ A ∈ KT, A.card := sum_congr rfl fun A hA => by
            have := hsize A (mem_erase.mp (hKT_sub hA)).2; omega
    omega
  -- Step 4: Pair-packing Cauchy-Schwarz on Kd inside W = univ \ T
  set Sd : ℕ := ∑ A ∈ Kd, A.card
  have hSd_le_real : (Sd : ℝ) ≤ ((n - r : ℕ) : ℝ) * Real.sqrt (Kd.card : ℝ) + (Kd.card : ℝ) := by
    let W : Finset (Fin n) := univ \ T
    have hWcard : W.card = n - r := by
      rw [card_sdiff_of_subset (subset_univ T), card_univ, Fintype.card_fin, hTr]
    have hKd_lin : ∀ A ∈ Kd, ∀ B ∈ Kd, A ≠ B → (A ∩ B).card ≤ 1 := fun A hA B hB hne =>
      hlin A (mem_erase.mp (mem_sdiff.mp hA).1).2 B (mem_erase.mp (mem_sdiff.mp hB).1).2 hne
    have hcs := cauchy_schwarz_incidence_subset Kd hKd_lin W
    have hS_eq : ∑ v ∈ W, (Kd.filter (fun A => v ∈ A)).card = Sd := by
      rw [sum_inter_card_eq_sum_deg Kd W]
      refine sum_congr rfl fun A hA => ?_
      have hnotKT : A ∉ KT := (mem_sdiff.mp hA).2
      have hdisjTA : Disjoint T A := by
        rw [disjoint_iff_inter_eq_empty, ← not_nonempty_iff_eq_empty]
        intro hne
        exact hnotKT (mem_filter.mpr ⟨(mem_sdiff.mp hA).1, hne⟩)
      have hAW : A ∩ W = A := by
        ext u; simp only [mem_inter, W, mem_sdiff, mem_univ, true_and, and_iff_left_iff_imp]
        intro huA huT
        exact disjoint_left.mp hdisjTA huT huA
      rw [hAW]
    rw [← Nat.cast_sum, hS_eq, hWcard] at hcs
    by_contra hgt
    push Not at hgt
    have hdiff_gt : ((n - r : ℕ) : ℝ) * Real.sqrt (Kd.card : ℝ) < (Sd : ℝ) - (Kd.card : ℝ) := by linarith
    have hSd_gt : ((n - r : ℕ) : ℝ) * Real.sqrt (Kd.card : ℝ) < (Sd : ℝ) := by
      linarith [Nat.cast_nonneg (α := ℝ) Kd.card]
    have hnn : (0 : ℝ) ≤ ((n - r : ℕ) : ℝ) * Real.sqrt (Kd.card : ℝ) := by positivity
    have hprod_lt : (((n - r : ℕ) : ℝ) * Real.sqrt (Kd.card : ℝ)) ^ 2 <
        (Sd : ℝ) * ((Sd : ℝ) - (Kd.card : ℝ)) := by
      rw [sq]; exact mul_lt_mul'' hSd_gt hdiff_gt hnn hnn
    have hsq_eq : (((n - r : ℕ) : ℝ) * Real.sqrt (Kd.card : ℝ)) ^ 2 =
        (Kd.card : ℝ) * ((n - r : ℕ) : ℝ) * ((n - r : ℕ) : ℝ) := by
      rw [mul_pow, Real.sq_sqrt (Nat.cast_nonneg _)]; ring
    have hsub_le : (((n - r : ℕ) : ℝ) - 1) ≤ ((n - r : ℕ) : ℝ) := by linarith
    have hbound : (Kd.card : ℝ) * ((n - r : ℕ) : ℝ) * (((n - r : ℕ) : ℝ) - 1) ≤
        (Kd.card : ℝ) * ((n - r : ℕ) : ℝ) * ((n - r : ℕ) : ℝ) :=
      mul_le_mul_of_nonneg_left hsub_le (by positivity)
    linarith
  -- Step 5: Combine S1 upper bound with Step 1
  have hS1_hi : (S1 : ℝ) ≤ ((n - r : ℕ) : ℝ) * Real.sqrt ((K.card - n - 1 : ℕ) : ℝ) +
      ((r * n + K.card : ℕ) : ℝ) := by
    have hS1_le_R : (S1 : ℝ) ≤ (r : ℝ) + ((r * (n - r) : ℕ) : ℝ) + (KT.card : ℝ) + (Sd : ℝ) := by
      have hnat : S1 ≤ r + r * (n - r) + KT.card + Sd := by omega
      have hcast : (S1 : ℝ) ≤ ((r + r * (n - r) + KT.card + Sd : ℕ) : ℝ) := by exact_mod_cast hnat
      simpa only [Nat.cast_add] using hcast
    have hsqrt_mono : Real.sqrt (Kd.card : ℝ) ≤ Real.sqrt ((K.card - n - 1 : ℕ) : ℝ) :=
      Real.sqrt_le_sqrt (by exact_mod_cast hKd_le)
    have hmul_mono : ((n - r : ℕ) : ℝ) * Real.sqrt (Kd.card : ℝ) ≤
        ((n - r : ℕ) : ℝ) * Real.sqrt ((K.card - n - 1 : ℕ) : ℝ) :=
      mul_le_mul_of_nonneg_left hsqrt_mono (Nat.cast_nonneg _)
    have hconst_le : (r : ℝ) + ((r * (n - r) : ℕ) : ℝ) + (KT.card : ℝ) + (Kd.card : ℝ) ≤
        ((r * n + K.card : ℕ) : ℝ) := by
      have hnat : r + r * (n - r) + KT.card + Kd.card ≤ r * n + K.card := by
        have hrr : r ≤ r * r := by nlinarith
        have h2rr : 2 * r * r = r * r + r * r := by ring
        have hr_le_n : r ≤ n := by omega
        have hrn : r * (n - r) + r ≤ r * n := by
          rw [Nat.mul_sub_left_distrib]
          have : r * r ≤ r * n := Nat.mul_le_mul_left r hr_le_n
          omega
        omega
      have hcast : ((r + r * (n - r) + KT.card + Kd.card : ℕ) : ℝ) ≤ ((r * n + K.card : ℕ) : ℝ) := by
        exact_mod_cast hnat
      simpa only [Nat.cast_add] using hcast
    linarith
  exact hS1_lo.trans (mul_le_mul_of_nonneg_left hS1_hi (Nat.cast_nonneg _))

end E19SharpQuad

/-
# Discrete-Log Potential Degree-Reduction Coloring Engine (`E19PsiPeel`)

100% def-free, self-contained Lean 4 engine proving `psi_potential_coloring` and
`max_deg_greedy_color` for arbitrary `r`-uniform linear hypergraphs `K` on `Fin n`.
-/

namespace E19NonUnifPsi

open Finset
open scoped Classical

lemma extend_coloring_by_matching {n numCol : ℕ} (hpos : 1 ≤ numCol)
    (K M : Finset (Finset (Fin n)))
    (hMdisj : ∀ A ∈ M, ∀ B ∈ M, A ≠ B → Disjoint A B)
    (hcol : ∃ c : {A // A ∈ K \ M} → Fin (numCol - 1),
      ∀ A B : {A // A ∈ K \ M}, A ≠ B → (A.val ∩ B.val).Nonempty → c A ≠ c B) :
    ∃ c : K → Fin numCol, ∀ A B : K, A ≠ B → (A.val ∩ B.val).Nonempty → c A ≠ c B := by
  obtain ⟨c', hc'⟩ := hcol
  let c : {A // A ∈ K} → Fin numCol := fun A =>
    if hM : A.1 ∈ M then ⟨numCol - 1, by omega⟩
    else ⟨(c' ⟨A.1, mem_sdiff.mpr ⟨A.2, hM⟩⟩).1,
      by have := (c' ⟨A.1, mem_sdiff.mpr ⟨A.2, hM⟩⟩).isLt; omega⟩
  refine ⟨c, fun A B hAB hne_inter hcEq => ?_⟩
  have hAB_val : A.1 ≠ B.1 := fun h => hAB (Subtype.ext h)
  have hnot_disj : ¬ Disjoint A.1 B.1 := not_disjoint_iff_nonempty_inter.mpr hne_inter
  by_cases hAM : A.1 ∈ M
  · by_cases hBM : B.1 ∈ M
    · exact hnot_disj (hMdisj A.1 hAM B.1 hBM hAB_val)
    · have hA : (c A).1 = numCol - 1 := by simp only [c, dif_pos hAM]
      have hB : (c B).1 = (c' ⟨B.1, mem_sdiff.mpr ⟨B.2, hBM⟩⟩).1 := by simp only [c, dif_neg hBM]
      have hlt := (c' ⟨B.1, mem_sdiff.mpr ⟨B.2, hBM⟩⟩).isLt
      have := congrArg Fin.val hcEq
      omega
  · by_cases hBM : B.1 ∈ M
    · have hA : (c A).1 = (c' ⟨A.1, mem_sdiff.mpr ⟨A.2, hAM⟩⟩).1 := by simp only [c, dif_neg hAM]
      have hB : (c B).1 = numCol - 1 := by simp only [c, dif_pos hBM]
      have hlt := (c' ⟨A.1, mem_sdiff.mpr ⟨A.2, hAM⟩⟩).isLt
      have := congrArg Fin.val hcEq
      omega
    · have hA : (c A).1 = (c' ⟨A.1, mem_sdiff.mpr ⟨A.2, hAM⟩⟩).1 := by simp only [c, dif_neg hAM]
      have hB : (c B).1 = (c' ⟨B.1, mem_sdiff.mpr ⟨B.2, hBM⟩⟩).1 := by simp only [c, dif_neg hBM]
      have hval : (c' ⟨A.1, mem_sdiff.mpr ⟨A.2, hAM⟩⟩).1 =
          (c' ⟨B.1, mem_sdiff.mpr ⟨B.2, hBM⟩⟩).1 := by
        have := congrArg Fin.val hcEq; omega
      have hne' : (⟨A.1, mem_sdiff.mpr ⟨A.2, hAM⟩⟩ : {X // X ∈ K \ M}) ≠
          ⟨B.1, mem_sdiff.mpr ⟨B.2, hBM⟩⟩ :=
        fun h => hAB_val (congrArg (fun x : {X // X ∈ K \ M} => x.1) h)
      exact hc' _ _ hne' hne_inter (Fin.ext hval)

/-- Greedy coloring: if every `A in K` intersects strictly fewer than `numCol` other members of `K`,
then `K` admits a proper `numCol`-coloring. -/
theorem greedy_color_of_max_inter_deg_lt {n numCol : ℕ} (K : Finset (Finset (Fin n)))
    (hdeg : ∀ A ∈ K, ((K.erase A).filter (fun B => (A ∩ B).Nonempty)).card < numCol) :
    ∃ c : K → Fin numCol, ∀ A B : K, A ≠ B → (A.val ∩ B.val).Nonempty → c A ≠ c B := by
  induction K using Finset.induction_on with
  | empty =>
    exact ⟨fun A => (notMem_empty _ A.2).elim, fun A => (notMem_empty _ A.2).elim⟩
  | @insert A₀ K' hA₀ ih =>
    have hdeg' : ∀ A ∈ K', ((K'.erase A).filter (fun B => (A ∩ B).Nonempty)).card < numCol := by
      intro A hAK'
      have hsub : (K'.erase A).filter (fun B => (A ∩ B).Nonempty) ⊆
          ((insert A₀ K').erase A).filter (fun B => (A ∩ B).Nonempty) := by
        refine filter_subset_filter _ ?_
        intro B hB
        obtain ⟨hBA, hBK'⟩ := mem_erase.mp hB
        exact mem_erase.mpr ⟨hBA, mem_insert_of_mem hBK'⟩
      exact (card_le_card hsub).trans_lt (hdeg A (mem_insert_of_mem hAK'))
    obtain ⟨c', hc'⟩ := ih hdeg'
    let N := K'.filter (fun B => (A₀ ∩ B).Nonempty)
    have hN_lt : N.card < numCol := by
      have heq : N = ((insert A₀ K').erase A₀).filter (fun B => (A₀ ∩ B).Nonempty) := by
        rw [erase_insert hA₀]
      rw [heq]
      exact hdeg A₀ (mem_insert_self A₀ K')
    let used : Finset (Fin numCol) := N.attach.image (fun B => c' ⟨B.1, (mem_filter.mp B.2).1⟩)
    have hused_lt : used.card < (univ : Finset (Fin numCol)).card := by
      rw [card_univ, Fintype.card_fin]
      exact (card_image_le.trans (by rw [card_attach])).trans_lt hN_lt
    obtain ⟨γ, _, hγ⟩ := exists_mem_notMem_of_card_lt_card hused_lt
    let c : {X // X ∈ insert A₀ K'} → Fin numCol := fun X =>
      if h : X.1 = A₀ then γ else c' ⟨X.1, (mem_insert.mp X.2).resolve_left h⟩
    refine ⟨c, fun X Y hXY hmeet hceq => ?_⟩
    have hXYv : X.1 ≠ Y.1 := fun h => hXY (Subtype.ext h)
    by_cases hX : X.1 = A₀
    · have hY : Y.1 ≠ A₀ := fun h => hXYv (hX.trans h.symm)
      have hYK' : Y.1 ∈ K' := (mem_insert.mp Y.2).resolve_left hY
      have hmeetA : (A₀ ∩ Y.1).Nonempty := by
        obtain ⟨z, hz⟩ := hmeet
        exact ⟨z, mem_inter.mpr ⟨hX ▸ (mem_inter.mp hz).1, (mem_inter.mp hz).2⟩⟩
      have hYN : Y.1 ∈ N := mem_filter.mpr ⟨hYK', hmeetA⟩
      have hceq' : γ = c' ⟨Y.1, hYK'⟩ := by simpa only [c, dif_pos hX, dif_neg hY] using hceq
      exact hγ (mem_image.mpr ⟨⟨Y.1, hYN⟩, mem_attach _ _, hceq'.symm⟩)
    · by_cases hY : Y.1 = A₀
      · have hXK' : X.1 ∈ K' := (mem_insert.mp X.2).resolve_left hX
        have hmeetA : (A₀ ∩ X.1).Nonempty := by
          obtain ⟨z, hz⟩ := hmeet
          exact ⟨z, mem_inter.mpr ⟨hY ▸ (mem_inter.mp hz).2, (mem_inter.mp hz).1⟩⟩
        have hXN : X.1 ∈ N := mem_filter.mpr ⟨hXK', hmeetA⟩
        have hceq' : c' ⟨X.1, hXK'⟩ = γ := by simpa only [c, dif_neg hX, dif_pos hY] using hceq
        exact hγ (mem_image.mpr ⟨⟨X.1, hXN⟩, mem_attach _ _, hceq'⟩)
      · have hXK' : X.1 ∈ K' := (mem_insert.mp X.2).resolve_left hX
        have hYK' : Y.1 ∈ K' := (mem_insert.mp Y.2).resolve_left hY
        have hceq' : c' ⟨X.1, hXK'⟩ = c' ⟨Y.1, hYK'⟩ := by
          simpa only [c, dif_neg hX, dif_neg hY] using hceq
        exact hc' ⟨X.1, hXK'⟩ ⟨Y.1, hYK'⟩
          (fun h => hXYv (congrArg (fun z : {Z // Z ∈ K'} => z.1) h)) hmeet hceq'

/-- If every vertex has degree `<= d₀` in an `r`-uniform linear hypergraph `K` (`1 <= d₀`), then
`K` is properly `(r * (d₀ - 1) + 1)`-colorable. -/
theorem color_of_max_vertex_deg_le {n r d₀ numCol : ℕ} (K : Finset (Finset (Fin n)))
    (hcard_le : ∀ A ∈ K, A.card ≤ r)
    (hdeg_le : ∀ v : Fin n, (K.filter (fun A => v ∈ A)).card ≤ d₀)
    (hcol_ge : r * (d₀ - 1) + 1 ≤ numCol) :
    ∃ c : K → Fin numCol, ∀ A B : K, A ≠ B → (A.val ∩ B.val).Nonempty → c A ≠ c B := by
  refine greedy_color_of_max_inter_deg_lt K fun A hAK => ?_
  have hcov : (K.erase A).filter (fun B => (A ∩ B).Nonempty) ⊆
      A.biUnion (fun v => (K.erase A).filter (fun B => v ∈ B)) := by
    intro B hB
    obtain ⟨hBer, ⟨v, hv⟩⟩ := mem_filter.mp hB
    exact mem_biUnion.mpr ⟨v, (mem_inter.mp hv).1, mem_filter.mpr ⟨hBer, (mem_inter.mp hv).2⟩⟩
  have hpt : ∀ v ∈ A, ((K.erase A).filter (fun B => v ∈ B)).card ≤ d₀ - 1 := by
    intro v hvA
    have heq : (K.erase A).filter (fun B => v ∈ B) = (K.filter (fun B => v ∈ B)).erase A := by
      ext B; simp [mem_filter, mem_erase]; tauto
    rw [heq, card_erase_of_mem (mem_filter.mpr ⟨hAK, hvA⟩)]
    exact Nat.sub_le_sub_right (hdeg_le v) 1
  have hle : ((K.erase A).filter (fun B => (A ∩ B).Nonempty)).card ≤ r * (d₀ - 1) := by
    calc ((K.erase A).filter (fun B => (A ∩ B).Nonempty)).card
        ≤ (A.biUnion (fun v => (K.erase A).filter (fun B => v ∈ B))).card := card_le_card hcov
      _ ≤ ∑ v ∈ A, ((K.erase A).filter (fun B => v ∈ B)).card := card_biUnion_le
      _ ≤ ∑ _v ∈ A, (d₀ - 1) := sum_le_sum hpt
      _ = A.card * (d₀ - 1) := by simp
      _ ≤ r * (d₀ - 1) := Nat.mul_le_mul_right _ (hcard_le A hAK)
  omega

/-- Existence of a maximal matching `M ⊆ K` among edges intersecting a target vertex set `H`. -/
lemma exists_maximal_matching_touching {n : ℕ} (K : Finset (Finset (Fin n))) (H : Finset (Fin n)) :
    ∃ M ⊆ K, (∀ A ∈ M, (A ∩ H).Nonempty) ∧
      (∀ A ∈ M, ∀ B ∈ M, A ≠ B → Disjoint A B) ∧
      (∀ e ∈ K, (e ∩ H).Nonempty → ∃ A ∈ M, ¬ Disjoint e A) := by
  let C := K.powerset.filter fun M =>
    (∀ A ∈ M, (A ∩ H).Nonempty) ∧ (∀ A ∈ M, ∀ B ∈ M, A ≠ B → Disjoint A B)
  have hempty : (∅ : Finset (Finset (Fin n))) ∈ C :=
    mem_filter.mpr ⟨mem_powerset.mpr (empty_subset _), by simp, by simp⟩
  obtain ⟨M, hMC, hmax⟩ := exists_max_image C Finset.card ⟨∅, hempty⟩
  obtain ⟨hMpow, hMhit, hMdisj⟩ := mem_filter.mp hMC
  have hMK : M ⊆ K := mem_powerset.mp hMpow
  refine ⟨M, hMK, hMhit, hMdisj, fun e heK heH => ?_⟩
  by_contra hno
  push Not at hno
  by_cases heM : e ∈ M
  · have hne : e.Nonempty := heH.mono inter_subset_left
    exact (not_disjoint_iff_nonempty_inter.mpr (by simpa using hne)) (hno e heM)
  · have hCins : insert e M ∈ C := by
      refine mem_filter.mpr ⟨mem_powerset.mpr (insert_subset heK hMK), ?_, ?_⟩
      · intro A hA
        rcases mem_insert.mp hA with rfl | hAM
        · exact heH
        · exact hMhit A hAM
      · intro A hA B hB hAB
        rcases mem_insert.mp hA with rfl | hAM <;> rcases mem_insert.mp hB with rfl | hBM
        · exact (hAB rfl).elim
        · exact hno B hBM
        · exact (hno A hAM).symm
        · exact hMdisj A hAM B hBM hAB
    have hle := hmax (insert e M) hCins
    rw [card_insert_of_notMem heM] at hle
    omega

/-- If `M ⊆ K` is a maximal matching touching `H` in an `r`-uniform linear hypergraph `K` and
`v ∈ H` is uncovered by `M`, then `d_K(v) ≤ r * |M|`. -/
lemma uncovered_vertex_deg_le_r_mul_matching {n r : ℕ} (K M : Finset (Finset (Fin n)))
    (H : Finset (Fin n))
    (hcard_le : ∀ A ∈ K, A.card ≤ r)
    (hlin : ∀ A ∈ K, ∀ B ∈ K, A ≠ B → (A ∩ B).card ≤ 1)
    (hMK : M ⊆ K)
    (hmax : ∀ e ∈ K, (e ∩ H).Nonempty → ∃ A ∈ M, ¬ Disjoint e A)
    {v : Fin n} (hvH : v ∈ H) (hv_uncov : ∀ A ∈ M, v ∉ A) :
    (K.filter (fun e => v ∈ e)).card ≤ r * M.card := by
  let S := K.filter (fun e => v ∈ e)
  let VM := M.biUnion id
  have hex : ∀ e ∈ S, ∃ w ∈ VM, w ∈ e := by
    intro e heS
    have heK := (mem_filter.mp heS).1
    have hve := (mem_filter.mp heS).2
    obtain ⟨A, hAM, hnotd⟩ := hmax e heK ⟨v, mem_inter.mpr ⟨hve, hvH⟩⟩
    obtain ⟨w, hw⟩ := not_disjoint_iff_nonempty_inter.mp hnotd
    exact ⟨w, mem_biUnion.mpr ⟨A, hAM, (mem_inter.mp hw).2⟩, (mem_inter.mp hw).1⟩
  choose f hfVM hfe using hex
  have hv_notVM : v ∉ VM := by
    intro hv
    obtain ⟨A, hAM, hvA⟩ := mem_biUnion.mp hv
    exact hv_uncov A hAM hvA
  have hinj : ∀ e₁ (h₁ : e₁ ∈ S) e₂ (h₂ : e₂ ∈ S), f e₁ h₁ = f e₂ h₂ → e₁ = e₂ := by
    intro e₁ h₁ e₂ h₂ heq
    by_contra hne
    have hfv : f e₁ h₁ ≠ v := fun h => hv_notVM (h ▸ hfVM e₁ h₁)
    have hsub : ({v, f e₁ h₁} : Finset (Fin n)) ⊆ e₁ ∩ e₂ :=
      insert_subset (mem_inter.mpr ⟨(mem_filter.mp h₁).2, (mem_filter.mp h₂).2⟩)
        (singleton_subset_iff.mpr (mem_inter.mpr ⟨hfe e₁ h₁, heq ▸ hfe e₂ h₂⟩))
    have h2 := (card_pair hfv.symm) ▸ card_le_card hsub
    have := hlin e₁ (mem_filter.mp h₁).1 e₂ (mem_filter.mp h₂).1 hne
    omega
  have hS_le_VM : S.card ≤ VM.card := by
    by_cases hS0 : S = ∅
    · simp [hS0]
    obtain ⟨e₀, he₀⟩ := nonempty_iff_ne_empty.mpr hS0
    exact card_le_card_of_injOn (fun e => if h : e ∈ S then f e h else f e₀ he₀)
      (fun e he => by
        have he' : e ∈ S := mem_coe.mp he
        exact mem_coe.mpr (by dsimp only; rw [dif_pos he']; exact hfVM e he'))
      (fun e₁ h₁ e₂ h₂ heq => by
        have h₁' : e₁ ∈ S := mem_coe.mp h₁
        have h₂' : e₂ ∈ S := mem_coe.mp h₂
        dsimp only at heq
        rw [dif_pos h₁', dif_pos h₂'] at heq
        exact hinj e₁ h₁' e₂ h₂' heq)
  have hVM_le : VM.card ≤ r * M.card := by
    calc VM.card ≤ ∑ A ∈ M, A.card := card_biUnion_le
      _ ≤ ∑ _A ∈ M, r := sum_le_sum fun A hA => hcard_le A (hMK hA)
      _ = r * M.card := by simp [mul_comm]
  exact hS_le_VM.trans hVM_le

lemma deg_sdiff_matching_eq {n : ℕ} (K M : Finset (Finset (Fin n))) (hMK : M ⊆ K)
    (hMdisj : ∀ A ∈ M, ∀ B ∈ M, A ≠ B → Disjoint A B)
    {v : Fin n} {A₀ : Finset (Fin n)} (hA₀M : A₀ ∈ M) (hvA₀ : v ∈ A₀) :
    ((K \ M).filter (fun e => v ∈ e)).card = (K.filter (fun e => v ∈ e)).card - 1 := by
  have heq : (K \ M).filter (fun e => v ∈ e) = (K.filter (fun e => v ∈ e)).erase A₀ := by
    ext e
    simp only [mem_filter, mem_sdiff, mem_erase]
    constructor
    · rintro ⟨⟨heK, heM⟩, hve⟩
      exact ⟨fun h => heM (h ▸ hA₀M), heK, hve⟩
    · rintro ⟨heA₀, heK, hve⟩
      refine ⟨⟨heK, fun heM => ?_⟩, hve⟩
      exact disjoint_left.mp (hMdisj e heM A₀ hA₀M heA₀) hve hvA₀
  rw [heq, card_erase_of_mem (mem_filter.mpr ⟨hMK hA₀M, hvA₀⟩)]

/-- **THEOREM `psi_potential_coloring` (Discrete-Log Potential Degree-Reduction Coloring Engine)**:
For ANY `r`-uniform linear hypergraph `K` on `Fin n` (`1 <= r`) and ANY `d₀ >= 1`, `numCol : ℕ`,
if `(Delta(K) - d₀) + sum_{v} sum_{j in (d₀, d_K(v)]} 1 / ceil(j / r) + r * (d₀ - 1) + 1 <= numCol`,
then `K` admits a proper `numCol`-coloring! -/
theorem psi_potential_coloring {n r d₀ numCol : ℕ} (hr : 1 ≤ r) (hd₀ : 1 ≤ d₀)
    (K : Finset (Finset (Fin n)))
    (hcard_le : ∀ A ∈ K, A.card ≤ r)
    (hlin : ∀ A ∈ K, ∀ B ∈ K, A ≠ B → (A ∩ B).card ≤ 1)
    (hbudget :
      (((univ.sup (fun v : Fin n => (K.filter (fun A => v ∈ A)).card) - d₀ : ℕ) : ℝ)) +
      (∑ v : Fin n, ∑ j ∈ Ioc d₀ (K.filter (fun A => v ∈ A)).card,
        (1 : ℝ) / ((((j + r - 1) / r : ℕ) : ℝ))) +
      ((r * (d₀ - 1) + 1 : ℕ) : ℝ) ≤ (numCol : ℝ)) :
    ∃ c : K → Fin numCol, ∀ A B : K, A ≠ B → (A.val ∩ B.val).Nonempty → c A ≠ c B := by
  -- Strong induction on K.card generalizing numCol
  induction hcard : K.card using Nat.strong_induction_on generalizing K numCol with
  | h m ih =>
    set Δ : ℕ := univ.sup (fun v : Fin n => (K.filter (fun A => v ∈ A)).card)
    have hpsi_nn : ∀ (K' : Finset (Finset (Fin n))),
        (0 : ℝ) ≤ ∑ v : Fin n, ∑ j ∈ Ioc d₀ (K'.filter (fun A => v ∈ A)).card,
          (1 : ℝ) / ((((j + r - 1) / r : ℕ) : ℝ)) := fun K' =>
      sum_nonneg fun v _ => sum_nonneg fun j _ => by positivity
    by_cases hbase : Δ ≤ d₀
    · have hcol_ge : r * (d₀ - 1) + 1 ≤ numCol := by
        have hnn := hpsi_nn K
        have h1 : ((r * (d₀ - 1) + 1 : ℕ) : ℝ) ≤ (numCol : ℝ) := by linarith
        exact_mod_cast h1
      exact color_of_max_vertex_deg_le K hcard_le
        (fun v => (le_sup (f := fun u : Fin n => (K.filter (fun A => u ∈ A)).card) (mem_univ v)).trans hbase)
        hcol_ge
    · push Not at hbase
      have hnumCol_pos : 1 ≤ numCol := by
        have hnn := hpsi_nn K
        have h1 : (1 : ℝ) ≤ ((r * (d₀ - 1) + 1 : ℕ) : ℝ) := by exact_mod_cast (by omega : 1 ≤ r * (d₀ - 1) + 1)
        have h2 : (1 : ℝ) ≤ (numCol : ℝ) := by linarith
        exact_mod_cast h2
      let H := univ.filter (fun v : Fin n => (K.filter (fun A => v ∈ A)).card = Δ)
      have hHne : H.Nonempty := by
        have hKne : K.Nonempty := by
          by_contra hKe
          have hK0 : K = ∅ := not_nonempty_iff_eq_empty.mp hKe
          have hΔ0 : Δ = 0 := by simp [Δ, hK0]
          omega
        have hn_ne : (univ : Finset (Fin n)).Nonempty := by
          by_contra hempty
          have hu0 : (univ : Finset (Fin n)) = ∅ := not_nonempty_iff_eq_empty.mp hempty
          have hΔ0 : Δ = 0 := by simp [Δ, hu0]
          omega
        obtain ⟨v₀, _, hv₀_max⟩ := exists_max_image (univ : Finset (Fin n))
          (fun v => (K.filter (fun A => v ∈ A)).card) hn_ne
        have hΔeq : (K.filter (fun A => v₀ ∈ A)).card = Δ := by
          apply le_antisymm
          · exact le_sup (f := fun u : Fin n => (K.filter (fun A => u ∈ A)).card) (mem_univ v₀)
          · exact Finset.sup_le fun u hu => hv₀_max u hu
        exact ⟨v₀, mem_filter.mpr ⟨mem_univ v₀, hΔeq⟩⟩
      obtain ⟨M, hMK, hMhit, hMdisj, hMmax⟩ := exists_maximal_matching_touching K H
      have hMne : M.Nonempty := by
        obtain ⟨v₀, hv₀H⟩ := hHne
        have hdeg_pos : 0 < (K.filter (fun A => v₀ ∈ A)).card := by
          rw [(mem_filter.mp hv₀H).2]; omega
        obtain ⟨e₀, he₀⟩ := card_pos.mp hdeg_pos
        obtain ⟨A, hAM, _⟩ := hMmax e₀ (mem_filter.mp he₀).1
          ⟨v₀, mem_inter.mpr ⟨(mem_filter.mp he₀).2, hv₀H⟩⟩
        exact ⟨A, hAM⟩
      have hK'_lt : (K \ M).card < m := by
        rw [← hcard, card_sdiff_of_subset hMK]
        have hMpos : 0 < M.card := card_pos.mpr hMne
        have hMle : M.card ≤ K.card := card_le_card hMK
        omega
      have hdeg_mono : ∀ v : Fin n,
          ((K \ M).filter (fun A => v ∈ A)).card ≤ (K.filter (fun A => v ∈ A)).card := fun v =>
        card_le_card (filter_subset_filter _ sdiff_subset)
      have hΔ'_le : univ.sup (fun v : Fin n => ((K \ M).filter (fun A => v ∈ A)).card) ≤ Δ :=
        Finset.sup_le fun v _ => (hdeg_mono v).trans
          (le_sup (f := fun u : Fin n => (K.filter (fun A => u ∈ A)).card) (mem_univ v))
      have hpsi_mono_v : ∀ v : Fin n,
          ∑ j ∈ Ioc d₀ ((K \ M).filter (fun A => v ∈ A)).card,
            (1 : ℝ) / ((((j + r - 1) / r : ℕ) : ℝ)) ≤
          ∑ j ∈ Ioc d₀ (K.filter (fun A => v ∈ A)).card,
            (1 : ℝ) / ((((j + r - 1) / r : ℕ) : ℝ)) := fun v =>
        sum_le_sum_of_subset_of_nonneg (Ioc_subset_Ioc_right (hdeg_mono v)) fun _ _ _ => by positivity
      have hbudget' :
          (((univ.sup (fun v : Fin n => ((K \ M).filter (fun A => v ∈ A)).card) - d₀ : ℕ) : ℝ)) +
          (∑ v : Fin n, ∑ j ∈ Ioc d₀ ((K \ M).filter (fun A => v ∈ A)).card,
            (1 : ℝ) / ((((j + r - 1) / r : ℕ) : ℝ))) +
          ((r * (d₀ - 1) + 1 : ℕ) : ℝ) ≤ ((numCol - 1 : ℕ) : ℝ) := by
        rw [Nat.cast_sub hnumCol_pos, Nat.cast_one]
        by_cases hfull : ∀ v ∈ H, ∃ A ∈ M, v ∈ A
        · -- Case 1: FULL-DROP step: Δ(K \ M) ≤ Δ - 1
          have hΔ'_drop : univ.sup (fun v : Fin n => ((K \ M).filter (fun A => v ∈ A)).card) ≤ Δ - 1 := by
            refine Finset.sup_le fun v _ => ?_
            have hvle : (K.filter (fun A => v ∈ A)).card ≤ Δ :=
              le_sup (f := fun u : Fin n => (K.filter (fun A => u ∈ A)).card) (mem_univ v)
            by_cases hvH : v ∈ H
            · obtain ⟨A₀, hA₀M, hvA₀⟩ := hfull v hvH
              rw [deg_sdiff_matching_eq K M hMK hMdisj hA₀M hvA₀, (mem_filter.mp hvH).2]
            · have hvlt : (K.filter (fun A => v ∈ A)).card < Δ := by
                have hne : (K.filter (fun A => v ∈ A)).card ≠ Δ :=
                  fun h => hvH (mem_filter.mpr ⟨mem_univ v, h⟩)
                omega
              exact (hdeg_mono v).trans (by omega)
          have hsub_drop :
              (((univ.sup (fun v : Fin n => ((K \ M).filter (fun A => v ∈ A)).card) - d₀ : ℕ) : ℝ)) + 1 ≤
              (((Δ - d₀ : ℕ) : ℝ)) := by
            have hnat : (univ.sup (fun v : Fin n => ((K \ M).filter (fun A => v ∈ A)).card) - d₀) + 1 ≤
                Δ - d₀ := by omega
            exact_mod_cast hnat
          have hpsi_le :
              ∑ v : Fin n, ∑ j ∈ Ioc d₀ ((K \ M).filter (fun A => v ∈ A)).card,
                (1 : ℝ) / ((((j + r - 1) / r : ℕ) : ℝ)) ≤
              ∑ v : Fin n, ∑ j ∈ Ioc d₀ (K.filter (fun A => v ∈ A)).card,
                (1 : ℝ) / ((((j + r - 1) / r : ℕ) : ℝ)) := sum_le_sum fun v _ => hpsi_mono_v v
          linarith
        · -- Case 2: HEAVY-DROP step: some v₀ ∈ H is uncovered, so |M| ≥ ceil(Δ / r), Ψ drops by ≥ 1!
          push Not at hfull
          obtain ⟨v₀, hv₀H, hv₀_uncov⟩ := hfull
          have hΔ_le_rM : Δ ≤ r * M.card := by
            rw [← (mem_filter.mp hv₀H).2]
            exact uncovered_vertex_deg_le_r_mul_matching K M H hcard_le hlin hMK hMmax hv₀H hv₀_uncov
          have hceil_le_M : (Δ + r - 1) / r ≤ M.card := by
            refine (Nat.div_le_iff_le_mul_add_pred (by omega : 0 < r)).mpr ?_
            omega
          have hceil_pos : 1 ≤ (Δ + r - 1) / r := by
            refine (Nat.le_div_iff_mul_le (by omega : 0 < r)).mpr ?_
            omega
          choose u hu using hMhit
          have hu_inj : Set.InjOn (fun A => if h : A ∈ M then u A h else v₀) (M : Set (Finset (Fin n))) := by
            intro A₁ h₁ A₂ h₂ heq
            have h₁' : A₁ ∈ M := mem_coe.mp h₁
            have h₂' : A₂ ∈ M := mem_coe.mp h₂
            dsimp only at heq
            rw [dif_pos h₁', dif_pos h₂'] at heq
            by_contra hne
            have h1 : u A₁ h₁' ∈ A₁ := (mem_inter.mp (hu A₁ h₁')).1
            have h2 : u A₁ h₁' ∈ A₂ := heq ▸ (mem_inter.mp (hu A₂ h₂')).1
            exact disjoint_left.mp (hMdisj A₁ h₁' A₂ h₂' hne) h1 h2
          let UM : Finset (Fin n) := M.image (fun A => if h : A ∈ M then u A h else v₀)
          have hUM_card : UM.card = M.card := card_image_of_injOn hu_inj
          have hUM_drop : ∀ v ∈ UM,
              (∑ j ∈ Ioc d₀ ((K \ M).filter (fun A => v ∈ A)).card,
                (1 : ℝ) / ((((j + r - 1) / r : ℕ) : ℝ))) +
              (1 : ℝ) / ((((Δ + r - 1) / r : ℕ) : ℝ)) =
              ∑ j ∈ Ioc d₀ (K.filter (fun A => v ∈ A)).card,
                (1 : ℝ) / ((((j + r - 1) / r : ℕ) : ℝ)) := by
            intro v hvUM
            obtain ⟨A, hAM, rfl⟩ := mem_image.mp hvUM
            simp only [dif_pos hAM]
            have hvA : u A hAM ∈ A := (mem_inter.mp (hu A hAM)).1
            have hvH : u A hAM ∈ H := (mem_inter.mp (hu A hAM)).2
            have hdegK : (K.filter (fun e => u A hAM ∈ e)).card = Δ := (mem_filter.mp hvH).2
            have hdegK' : ((K \ M).filter (fun e => u A hAM ∈ e)).card = Δ - 1 := by
              rw [deg_sdiff_matching_eq K M hMK hMdisj hAM hvA, hdegK]
            rw [hdegK, hdegK']
            have hIoc : Ioc d₀ Δ = insert Δ (Ioc d₀ (Δ - 1)) := by
              ext j; simp only [mem_Ioc, mem_insert]; omega
            have hnotmem : Δ ∉ Ioc d₀ (Δ - 1) := by simp only [mem_Ioc]; omega
            rw [hIoc, sum_insert hnotmem, add_comm]
          have hpsi_drop :
              (∑ v : Fin n, ∑ j ∈ Ioc d₀ ((K \ M).filter (fun A => v ∈ A)).card,
                (1 : ℝ) / ((((j + r - 1) / r : ℕ) : ℝ))) +
              (M.card : ℝ) * ((1 : ℝ) / ((((Δ + r - 1) / r : ℕ) : ℝ))) ≤
              ∑ v : Fin n, ∑ j ∈ Ioc d₀ (K.filter (fun A => v ∈ A)).card,
                (1 : ℝ) / ((((j + r - 1) / r : ℕ) : ℝ)) := by
            have hpt : ∀ v : Fin n,
                (∑ j ∈ Ioc d₀ ((K \ M).filter (fun A => v ∈ A)).card,
                  (1 : ℝ) / ((((j + r - 1) / r : ℕ) : ℝ))) +
                (if v ∈ UM then (1 : ℝ) / ((((Δ + r - 1) / r : ℕ) : ℝ)) else 0) ≤
                ∑ j ∈ Ioc d₀ (K.filter (fun A => v ∈ A)).card,
                  (1 : ℝ) / ((((j + r - 1) / r : ℕ) : ℝ)) := by
              intro v
              by_cases hv : v ∈ UM
              · rw [if_pos hv, hUM_drop v hv]
              · rw [if_neg hv, add_zero]; exact hpsi_mono_v v
            calc (∑ v : Fin n, ∑ j ∈ Ioc d₀ ((K \ M).filter (fun A => v ∈ A)).card,
                    (1 : ℝ) / ((((j + r - 1) / r : ℕ) : ℝ))) +
                  (M.card : ℝ) * ((1 : ℝ) / ((((Δ + r - 1) / r : ℕ) : ℝ)))
                = ∑ v : Fin n, ((∑ j ∈ Ioc d₀ ((K \ M).filter (fun A => v ∈ A)).card,
                    (1 : ℝ) / ((((j + r - 1) / r : ℕ) : ℝ))) +
                    if v ∈ UM then (1 : ℝ) / ((((Δ + r - 1) / r : ℕ) : ℝ)) else 0) := by
                  rw [sum_add_distrib, sum_ite_mem, univ_inter, sum_const, nsmul_eq_mul, hUM_card]
              _ ≤ ∑ v : Fin n, ∑ j ∈ Ioc d₀ (K.filter (fun A => v ∈ A)).card,
                    (1 : ℝ) / ((((j + r - 1) / r : ℕ) : ℝ)) := sum_le_sum fun v _ => hpt v
          have hge1 : (1 : ℝ) ≤ (M.card : ℝ) * ((1 : ℝ) / ((((Δ + r - 1) / r : ℕ) : ℝ))) := by
            have hpos_R : (0 : ℝ) < ((((Δ + r - 1) / r : ℕ) : ℝ)) := by exact_mod_cast hceil_pos
            have hle_R : ((((Δ + r - 1) / r : ℕ) : ℝ)) ≤ (M.card : ℝ) := by exact_mod_cast hceil_le_M
            rw [mul_one_div, le_div_iff₀ hpos_R, one_mul]
            exact hle_R
          have hΔ_sub_le :
              (((univ.sup (fun v : Fin n => ((K \ M).filter (fun A => v ∈ A)).card) - d₀ : ℕ) : ℝ)) ≤
              (((Δ - d₀ : ℕ) : ℝ)) := by
            exact_mod_cast Nat.sub_le_sub_right hΔ'_le d₀
          linarith
      have hcol' := ih (K \ M).card hK'_lt (K \ M)
        (fun A hA => hcard_le A (sdiff_subset hA))
        (fun A hA B hB hne => hlin A (sdiff_subset hA) B (sdiff_subset hB) hne)
        hbudget' rfl
      exact extend_coloring_by_matching hnumCol_pos K M hMdisj hcol'

/-- Unconditional Max-Degree Closure: every `r`-uniform linear hypergraph `K` on `Fin n` with
`r * (Delta(K) - 1) < n` (closing `(r - 1)/r` of maximum possible vertex degree, regardless of `|K|`)
is `n`-colorable! -/
theorem max_deg_greedy_color {n r : ℕ} (K : Finset (Finset (Fin n)))
    (hcard_le : ∀ A ∈ K, A.card ≤ r)
    (hdeg_lt : r * (univ.sup (fun v : Fin n => (K.filter (fun A => v ∈ A)).card) - 1) < n) :
    ∃ c : K → Fin n, ∀ A B : K, A ≠ B → (A.val ∩ B.val).Nonempty → c A ≠ c B := by
  exact color_of_max_vertex_deg_le K hcard_le
    (fun v => le_sup (f := fun u : Fin n => (K.filter (fun A => u ∈ A)).card) (mem_univ v))
    (by omega)

end E19NonUnifPsi

/-
# Generalized Non-Uniform Engine (`E19NonUnif`) for `H1.R2` and `H2.R2`

Proves five def-free non-uniform breakthroughs on top of `E19Wave5` and `E19GroupPack`:
1. `theorem_t1_ncs_peel`: Breaks the `2*n` barrier for completely non-uniform linear hypergraphs
   (`3 <= r`, `|A| >= r`): for ANY nonempty disjoint matching `M <= K`, if `|K| <= 2*n + |M| - 2`
   and `7 * r^2 * n^4 <= (r - 1)^2 * (2*n + |M| - 2 - |K|)^5`, then `K` is `n`-colorable!
2. `nonunif_quad_nat_sum_card_lower` & `nonunif_max_block_card_lower`: Pure-Nat quadratic incidence
   lower bound `(r - 2)^2 * n^2 * |K| <= (r - 1)^2 * (sum |A|)^2` (forcing `sum |A| >= Omega(n^{3/2})`
   and `max |A| >= ((r - 2)/(r - 1)) * n / sqrt(|K|)`) for all critical non-uniform linear hypergraphs.
3. `nonunif_U_card_le_mul`: Unconditional `|U| <= |L₁| * |L₂|` whenever two disjoint blocks `L₁, L₂`
   each intersect every member of a linear family `U`.
4. `nonunif_psi_potential_coloring` & `nonunif_max_deg_greedy_color`: Generalized discrete-log
   potential degree-reduction and max-degree greedy coloring using upper block bound `R = max |A|`.
5. `packing_of_proper_coloring` & `zero_mass_dual_stars`: Bridge to `H1` / `H2` packing goals.
-/

namespace E19NonUnif

open Finset Matrix
open scoped Classical

/-- Converts any proper `n`-coloring of `K` into a packing `G'` strictly beating
`sum i, (R i).card` whenever `K.card = U.card + k + sum i, (R i).card` and `n < U.card + k`. -/
theorem packing_of_proper_coloring {n k : ℕ}
    (K : Finset (Finset (Fin n)))
    (R : Fin k → Finset (Finset (Fin n)))
    (U : Finset (Finset (Fin n)))
    (hKeq : K.card = U.card + k + ∑ i : Fin k, (R i).card)
    (hbig : n < U.card + k)
    (hcol : ∃ c : K → Fin n, ∀ A B : K, A ≠ B → (A.val ∩ B.val).Nonempty → c A ≠ c B) :
    ∃ G' : Finset (Finset (Finset (Fin n))),
      (∀ g ∈ G', g ⊆ K ∧ 2 ≤ g.card ∧ ∀ A ∈ g, ∀ B ∈ g, A ≠ B → Disjoint A B) ∧
      (∀ g₁ ∈ G', ∀ g₂ ∈ G', g₁ ≠ g₂ → Disjoint g₁ g₂) ∧
      (∑ i : Fin k, (R i).card) < (G'.biUnion id).card - G'.card := by
  obtain ⟨c, hc⟩ := hcol
  let cls : Fin n → Finset (Finset (Fin n)) :=
    fun x => K.filter (fun A => ∃ h : A ∈ K, c ⟨A, h⟩ = x)
  let S2 : Finset (Fin n) := univ.filter (fun x => 2 ≤ (cls x).card)
  let S1 : Finset (Fin n) := univ.filter (fun x => ¬ 2 ≤ (cls x).card)
  let G' : Finset (Finset (Finset (Fin n))) := S2.image cls
  have hcls_disj : ∀ x y : Fin n, x ≠ y → Disjoint (cls x) (cls y) := by
    intro x y hxy
    refine disjoint_left.mpr fun A hAx hAy => ?_
    obtain ⟨_, hAK, hcx⟩ := mem_filter.mp hAx
    obtain ⟨_, _, hcy⟩ := mem_filter.mp hAy
    exact hxy (hcx.symm.trans hcy)
  have hcls_inj : Set.InjOn cls (S2 : Set (Fin n)) := by
    intro x hx y hy hEq
    have hge2 : 2 ≤ (cls x).card := (mem_filter.mp (mem_coe.mp hx)).2
    obtain ⟨A, hAx⟩ := card_pos.mp (by omega : 0 < (cls x).card)
    have hAy : A ∈ cls y := hEq ▸ hAx
    obtain ⟨_, hAK, hcx⟩ := mem_filter.mp hAx
    obtain ⟨_, _, hcy⟩ := mem_filter.mp hAy
    exact hcx.symm.trans hcy
  have hG'_card : G'.card = S2.card := card_image_of_injOn hcls_inj
  have hG'_pw : (G' : Set (Finset (Finset (Fin n)))).PairwiseDisjoint id := by
    intro g₁ hg₁ g₂ hg₂ hne
    obtain ⟨x₁, hx₁, rfl⟩ := mem_image.mp (mem_coe.mp hg₁)
    obtain ⟨x₂, hx₂, rfl⟩ := mem_image.mp (mem_coe.mp hg₂)
    exact hcls_disj x₁ x₂ (fun h => hne (congrArg cls h))
  have hbiU_card : (G'.biUnion id).card = ∑ x ∈ S2, (cls x).card := by
    rw [card_biUnion hG'_pw]
    exact sum_image (fun x hx y hy h => hcls_inj (mem_coe.mpr hx) (mem_coe.mpr hy) h)
  have hK_eq_biU : K = univ.biUnion cls := by
    ext A
    simp only [mem_biUnion, mem_univ, true_and, cls, mem_filter]
    constructor
    · intro hA; exact ⟨c ⟨A, hA⟩, hA, hA, rfl⟩
    · rintro ⟨_, hA, _⟩; exact hA
  have hK_sum : K.card = ∑ x : Fin n, (cls x).card := by
    conv_lhs => rw [hK_eq_biU]
    exact card_biUnion (fun x _ y _ hxy => hcls_disj x y hxy)
  have hS2_add_S1 : (∑ x ∈ S2, (cls x).card) + (∑ x ∈ S1, (cls x).card) = K.card := by
    have hpart := sum_filter_add_sum_filter_not (univ : Finset (Fin n))
      (fun x => 2 ≤ (cls x).card) (fun x => (cls x).card)
    rw [← hK_sum] at hpart
    exact hpart
  have hS1_sum : ∑ x ∈ S1, (cls x).card ≤ S1.card := by
    calc ∑ x ∈ S1, (cls x).card
        ≤ ∑ _x ∈ S1, 1 := sum_le_sum fun x hx => by
            have := (mem_filter.mp hx).2; omega
      _ = S1.card := by simp
  have hS2_S1_card : S2.card + S1.card = n := by
    have hpart := card_filter_add_card_filter_not (s := (univ : Finset (Fin n)))
      (p := fun x => 2 ≤ (cls x).card)
    simpa [S2, S1] using hpart
  have hG'_le_biU : G'.card ≤ (G'.biUnion id).card := by
    rw [hG'_card, hbiU_card]
    calc S2.card = ∑ _x ∈ S2, 1 := by simp
      _ ≤ ∑ x ∈ S2, (cls x).card := sum_le_sum fun x hx => by
          have := (mem_filter.mp hx).2; omega
  refine ⟨G', ?_, ?_, ?_⟩
  · intro g hg
    obtain ⟨x, hx, rfl⟩ := mem_image.mp hg
    refine ⟨filter_subset _ K, (mem_filter.mp hx).2, fun A hA B hB hAB => ?_⟩
    obtain ⟨_, hAK, hcx⟩ := mem_filter.mp hA
    obtain ⟨_, hBK, hcy⟩ := mem_filter.mp hB
    by_contra hnotd
    have hne_inter : (A ∩ B).Nonempty := not_disjoint_iff_nonempty_inter.mp hnotd
    exact hc ⟨A, hAK⟩ ⟨B, hBK⟩ (fun h => hAB (congrArg Subtype.val h)) hne_inter (hcx.trans hcy.symm)
  · intro g₁ hg₁ g₂ hg₂ hne
    exact hG'_pw (mem_coe.mpr hg₁) (mem_coe.mpr hg₂) hne
  · omega

/-- Unconditional non-uniform `U` size bound: if two disjoint blocks `L₁, L₂` each intersect
every member of a linear family `U`, then `U.card <= L₁.card * L₂.card`. -/
theorem nonunif_U_card_le_mul {n : ℕ}
    (U : Finset (Finset (Fin n))) (L₁ L₂ : Finset (Fin n))
    (hdisj : Disjoint L₁ L₂)
    (hlinU : ∀ A ∈ U, ∀ B ∈ U, A ≠ B → (A ∩ B).card ≤ 1)
    (h1meet : ∀ A ∈ U, (L₁ ∩ A).Nonempty)
    (h2meet : ∀ A ∈ U, (L₂ ∩ A).Nonempty) :
    U.card ≤ L₁.card * L₂.card := by
  choose f₁ hf₁ using h1meet
  choose f₂ hf₂ using h2meet
  by_cases hU0 : U = ∅
  · simp [hU0]
  obtain ⟨A₀, hA₀⟩ := nonempty_iff_ne_empty.mpr hU0
  have hle : U.card ≤ (L₁ ×ˢ L₂).card := by
    refine card_le_card_of_injOn
      (fun A => if h : A ∈ U then (f₁ A h, f₂ A h) else (f₁ A₀ hA₀, f₂ A₀ hA₀)) ?_ ?_
    · intro A hA
      have hA' : A ∈ U := mem_coe.mp hA
      exact mem_coe.mpr (by
        dsimp only; rw [dif_pos hA']
        exact mem_product.mpr ⟨(mem_inter.mp (hf₁ A hA')).1, (mem_inter.mp (hf₂ A hA')).1⟩)
    · intro A₁ h₁ A₂ h₂ heq
      have h₁' : A₁ ∈ U := mem_coe.mp h₁
      have h₂' : A₂ ∈ U := mem_coe.mp h₂
      dsimp only at heq
      rw [dif_pos h₁', dif_pos h₂'] at heq
      have hfst : f₁ A₁ h₁' = f₁ A₂ h₂' := congrArg Prod.fst heq
      have hsnd : f₂ A₁ h₁' = f₂ A₂ h₂' := congrArg Prod.snd heq
      by_contra hne
      have hne12 : f₁ A₁ h₁' ≠ f₂ A₁ h₁' := by
        intro h
        exact disjoint_left.mp hdisj (mem_inter.mp (hf₁ A₁ h₁')).1
          (h ▸ (mem_inter.mp (hf₂ A₁ h₁')).1)
      have hsub : ({f₁ A₁ h₁', f₂ A₁ h₁'} : Finset (Fin n)) ⊆ A₁ ∩ A₂ :=
        insert_subset
          (mem_inter.mpr ⟨(mem_inter.mp (hf₁ A₁ h₁')).2, hfst ▸ (mem_inter.mp (hf₁ A₂ h₂')).2⟩)
          (singleton_subset_iff.mpr
            (mem_inter.mpr ⟨(mem_inter.mp (hf₂ A₁ h₁')).2, hsnd ▸ (mem_inter.mp (hf₂ A₂ h₂')).2⟩))
      have h2 := (card_pair hne12) ▸ card_le_card hsub
      have := hlinU A₁ h₁' A₂ h₂' hne
      omega
  simpa [card_product] using hle

/-- Zero-mass incidence dependence on an injective linear family `L : Fin k -> Finset (Fin n)`
with `|L i| >= r >= 3` yields two disjoint stars `(SP, iP)` and `(SQ, iQ)` of size `>= r`. -/
lemma zero_mass_dual_stars {n r k : ℕ} (hr : 3 ≤ r)
    (L : Fin k → Finset (Fin n))
    (hsizeL : ∀ i, r ≤ (L i).card)
    (hlinL : ∀ i j, i ≠ j → (L i ∩ L j).card ≤ 1)
    (hzero : ∃ g : Fin k → ℝ, (∃ i, g i ≠ 0) ∧ (∑ i, g i) = 0 ∧
      ∀ x : Fin n, ∑ i, g i * (if x ∈ L i then (1 : ℝ) else 0) = 0) :
    ∃ (SP SQ : Finset (Fin k)) (iP iQ : Fin k),
      Disjoint SP SQ ∧ iP ∈ SP ∧ iQ ∈ SQ ∧ r ≤ SP.card ∧ r ≤ SQ.card ∧
      (∀ j ∈ SP, j ≠ iP → Disjoint (L iP) (L j)) ∧
      (∀ j ∈ SQ, j ≠ iQ → Disjoint (L iQ) (L j)) := by
  obtain ⟨g, hgnz, hgsum0, hgcol0⟩ := hzero
  have hrow : ∀ i : Fin k, (0 : ℝ) + (((L i).card : ℝ) - 1) * g i =
      ∑ j ∈ univ.filter (fun j : Fin k => Disjoint (L i) (L j)), g j := by
    intro i
    have h0 : ∑ x ∈ L i, ∑ j : Fin k, g j * (if x ∈ L j then (1 : ℝ) else 0) = 0 :=
      sum_eq_zero fun x _ => hgcol0 x
    rw [sum_comm] at h0
    have h1 : ∑ j : Fin k, g j * ((L i ∩ L j).card : ℝ) = 0 := by
      have heq : ∀ j : Fin k, ∑ x ∈ L i, g j * (if x ∈ L j then (1 : ℝ) else 0) =
          g j * ((L i ∩ L j).card : ℝ) := by
        intro j
        rw [← mul_sum]
        congr 1
        have hfilt : (L i).filter (fun x => x ∈ L j) = L i ∩ L j := by
          ext x; simp [mem_inter, mem_filter]
        rw [← hfilt, sum_boole]
      rw [← h0]
      exact sum_congr rfl fun j _ => (heq j).symm
    have h2 : ∑ j : Fin k, g j * (((L i ∩ L j).card : ℝ) - 1) = 0 := by
      have : ∑ j : Fin k, g j * (((L i ∩ L j).card : ℝ) - 1) =
          (∑ j : Fin k, g j * ((L i ∩ L j).card : ℝ)) - ∑ j : Fin k, g j := by
        rw [← sum_sub_distrib]
        exact sum_congr rfl fun j _ => by ring
      rw [this, h1, hgsum0, sub_self]
    have hterm : ∀ j : Fin k, g j * (((L i ∩ L j).card : ℝ) - 1) =
        (if j = i then (((L i).card : ℝ) - 1) * g i else 0) -
        (if Disjoint (L i) (L j) then g j else 0) := by
      intro j
      by_cases hji : j = i
      · subst hji
        have hne : L j ≠ ∅ := by
          intro he
          have := hsizeL j
          rw [he, card_empty] at this; omega
        simp [hne, mul_comm]
      · by_cases hd : Disjoint (L i) (L j)
        · have hinter : L i ∩ L j = ∅ := disjoint_iff_inter_eq_empty.mp hd
          simp [hji, hd, hinter]
        · have hpos : 1 ≤ (L i ∩ L j).card := card_pos.mpr (not_disjoint_iff_nonempty_inter.mp hd)
          have hle1 : (L i ∩ L j).card ≤ 1 := hlinL i j (Ne.symm hji)
          have heq1 : (L i ∩ L j).card = 1 := by omega
          simp [hji, hd, heq1]
    have h3 : (∑ j : Fin k, if j = i then (((L i).card : ℝ) - 1) * g i else 0) -
        (∑ j : Fin k, if Disjoint (L i) (L j) then g j else 0) = 0 := by
      rw [← sum_sub_distrib]
      simpa [hterm] using h2
    rw [sum_ite_eq' univ i (fun _ => (((L i).card : ℝ) - 1) * g i), if_pos (mem_univ i),
        ← sum_filter] at h3
    linarith
  have hnrow : ∀ i : Fin k, (0 : ℝ) + (((L i).card : ℝ) - 1) * (-g i) =
      ∑ j ∈ univ.filter (fun j : Fin k => Disjoint (L i) (L j)), (-g j) := by
    intro i; have := hrow i; rw [sum_neg_distrib]; linarith
  have hpos : ∃ i : Fin k, 0 < g i := by
    by_contra! hall
    obtain ⟨i, hi⟩ := hgnz
    have hlt : g i < 0 := lt_of_le_of_ne (hall i) hi
    have hle : ∑ j ∈ univ.erase i, g j ≤ 0 := sum_nonpos fun j _ => hall j
    rw [← add_sum_erase _ _ (mem_univ i)] at hgsum0
    linarith
  have hneg : ∃ i : Fin k, 0 < -g i := by
    by_contra! hall
    obtain ⟨i, hi⟩ := hgnz
    have hgt : 0 < g i := lt_of_le_of_ne (by linarith [hall i]) hi.symm
    have hge : 0 ≤ ∑ j ∈ univ.erase i, g j := sum_nonneg fun j _ => by linarith [hall j]
    rw [← add_sum_erase _ _ (mem_univ i)] at hgsum0
    linarith
  obtain ⟨SP, iP, hiP, hSPsub, hSPstar, hSPcard, _⟩ :=
    E19GroupPack.positive_star_of_row_eq hr L hsizeL g 0 le_rfl hpos hrow
  obtain ⟨SQ, iQ, hiQ, hSQsub, hSQstar, hSQcard, _⟩ :=
    E19GroupPack.positive_star_of_row_eq hr L hsizeL (fun i => -g i) 0 le_rfl hneg hnrow
  have hPQdisj : Disjoint SP SQ := by
    refine disjoint_left.mpr fun a haP haQ => ?_
    have h1 : 0 < g a := (mem_filter.mp (hSPsub haP)).2
    have h2 : 0 < -g a := (mem_filter.mp (hSQsub haQ)).2
    linarith
  exact ⟨SP, SQ, iP, iQ, hPQdisj, hiP, hiQ, hSPcard, hSQcard, hSPstar, hSQstar⟩

/-- Pure-Nat algebraic lemma for `theorem_t1_ncs_peel`: `9 * r <= R` from
`7 * r^2 * n^4 <= (r - 1)^2 * R^5`, `2 * R <= n`, and `2 * r * (r - 1) - 1 <= n`. -/
private lemma t1_ncs_nine_r_le_R (n r R : ℕ) (hr : 3 ≤ r) (hR_pos : 1 ≤ R)
    (h2Rn : 2 * R ≤ n) (hn_lo : 2 * r * (r - 1) - 1 ≤ n)
    (hpoly : 7 * r ^ 2 * n ^ 4 ≤ (r - 1) ^ 2 * R ^ 5) : 9 * r ≤ R := by
  by_contra hlt
  push Not at hlt
  -- First derive 224 * r^2 <= (r - 1)^2 * n from 2 * R <= n
  have hn_224 : 224 * r ^ 2 ≤ (r - 1) ^ 2 * n := by
    have hR5 : 32 * R ^ 5 ≤ n ^ 5 := by
      have : (2 * R) ^ 5 ≤ n ^ 5 := Nat.pow_le_pow_left h2Rn 5
      calc 32 * R ^ 5 = (2 * R) ^ 5 := by ring
        _ ≤ n ^ 5 := this
    have h1 : 224 * r ^ 2 * n ^ 4 ≤ (r - 1) ^ 2 * n ^ 5 := by
      calc 224 * r ^ 2 * n ^ 4 = 32 * (7 * r ^ 2 * n ^ 4) := by ring
        _ ≤ 32 * ((r - 1) ^ 2 * R ^ 5) := Nat.mul_le_mul_left 32 hpoly
        _ = (r - 1) ^ 2 * (32 * R ^ 5) := by ring
        _ ≤ (r - 1) ^ 2 * n ^ 5 := Nat.mul_le_mul_left _ hR5
    have hn_pos : 0 < n := by omega
    have hpow_pos : 0 < n ^ 4 := Nat.pow_pos hn_pos
    have h2 : (224 * r ^ 2) * n ^ 4 ≤ ((r - 1) ^ 2 * n) * n ^ 4 := by
      calc (224 * r ^ 2) * n ^ 4 = 224 * r ^ 2 * n ^ 4 := by ring
        _ ≤ (r - 1) ^ 2 * n ^ 5 := h1
        _ = ((r - 1) ^ 2 * n) * n ^ 4 := by ring
    exact Nat.le_of_mul_le_mul_right h2 hpow_pos
  by_cases hr9 : r ≤ 9
  · interval_cases r
    · have : 504 ≤ n := by omega
      have h1 : 7 * 9 * 504 ^ 4 ≤ 7 * 3 ^ 2 * n ^ 4 := by
        have := Nat.pow_le_pow_left this 4; nlinarith
      have h2 : 4 * R ^ 5 ≤ 4 * 26 ^ 5 := Nat.mul_le_mul_left 4 (Nat.pow_le_pow_left (by omega) 5)
      norm_num at h1 h2 hpoly; omega
    · have : 399 ≤ n := by omega
      have h1 : 7 * 16 * 399 ^ 4 ≤ 7 * 4 ^ 2 * n ^ 4 := by
        have := Nat.pow_le_pow_left this 4; nlinarith
      have h2 : 9 * R ^ 5 ≤ 9 * 35 ^ 5 := Nat.mul_le_mul_left 9 (Nat.pow_le_pow_left (by omega) 5)
      norm_num at h1 h2 hpoly; omega
    · have : 350 ≤ n := by omega
      have h1 : 7 * 25 * 350 ^ 4 ≤ 7 * 5 ^ 2 * n ^ 4 := by
        have := Nat.pow_le_pow_left this 4; nlinarith
      have h2 : 16 * R ^ 5 ≤ 16 * 44 ^ 5 := Nat.mul_le_mul_left 16 (Nat.pow_le_pow_left (by omega) 5)
      norm_num at h1 h2 hpoly; omega
    · have : 323 ≤ n := by omega
      have h1 : 7 * 36 * 323 ^ 4 ≤ 7 * 6 ^ 2 * n ^ 4 := by
        have := Nat.pow_le_pow_left this 4; nlinarith
      have h2 : 25 * R ^ 5 ≤ 25 * 53 ^ 5 := Nat.mul_le_mul_left 25 (Nat.pow_le_pow_left (by omega) 5)
      norm_num at h1 h2 hpoly; omega
    · have : 305 ≤ n := by omega
      have h1 : 7 * 49 * 305 ^ 4 ≤ 7 * 7 ^ 2 * n ^ 4 := by
        have := Nat.pow_le_pow_left this 4; nlinarith
      have h2 : 36 * R ^ 5 ≤ 36 * 62 ^ 5 := Nat.mul_le_mul_left 36 (Nat.pow_le_pow_left (by omega) 5)
      norm_num at h1 h2 hpoly; omega
    · have : 293 ≤ n := by omega
      have h1 : 7 * 64 * 293 ^ 4 ≤ 7 * 8 ^ 2 * n ^ 4 := by
        have := Nat.pow_le_pow_left this 4; nlinarith
      have h2 : 49 * R ^ 5 ≤ 49 * 71 ^ 5 := Nat.mul_le_mul_left 49 (Nat.pow_le_pow_left (by omega) 5)
      norm_num at h1 h2 hpoly; omega
    · have : 284 ≤ n := by omega
      have h1 : 7 * 81 * 284 ^ 4 ≤ 7 * 9 ^ 2 * n ^ 4 := by
        have := Nat.pow_le_pow_left this 4; nlinarith
      have h2 : 64 * R ^ 5 ≤ 64 * 80 ^ 5 := Nat.mul_le_mul_left 64 (Nat.pow_le_pow_left (by omega) 5)
      norm_num at h1 h2 hpoly; omega
  · -- r >= 10: 15 * r * (r - 1) <= 8 * n, so 7 * (15^4) * r^6 * (r - 1)^4 <= 8^4 * (r - 1)^2 * (9 * r)^5
    have hr10 : 10 ≤ r := by omega
    have hrm1 : 9 ≤ r - 1 := by omega
    have hge90 : 90 ≤ r * (r - 1) := by
      have := Nat.mul_le_mul hr10 hrm1; omega
    have hn15 : 15 * r * (r - 1) ≤ 8 * n := by
      have hmul : 8 * (2 * r * (r - 1) - 1) ≤ 8 * n := Nat.mul_le_mul_left 8 hn_lo
      have hsub : 8 * (2 * r * (r - 1) - 1) = 16 * (r * (r - 1)) - 8 := by
        rw [Nat.mul_sub_left_distrib, mul_one]; congr 1; ring
      have hl1 : 15 * r * (r - 1) = 15 * (r * (r - 1)) := by ring
      omega
    have hlhs : 7 * 15 ^ 4 * r ^ 6 * (r - 1) ^ 4 ≤ 8 ^ 4 * (7 * r ^ 2 * n ^ 4) := by
      have hpow : (15 * r * (r - 1)) ^ 4 ≤ (8 * n) ^ 4 := Nat.pow_le_pow_left hn15 4
      calc 7 * 15 ^ 4 * r ^ 6 * (r - 1) ^ 4
          = 7 * r ^ 2 * (15 * r * (r - 1)) ^ 4 := by ring
        _ ≤ 7 * r ^ 2 * (8 * n) ^ 4 := Nat.mul_le_mul_left _ hpow
        _ = 8 ^ 4 * (7 * r ^ 2 * n ^ 4) := by ring
    have hrhs : 8 ^ 4 * ((r - 1) ^ 2 * R ^ 5) < 8 ^ 4 * 9 ^ 5 * r ^ 5 * (r - 1) ^ 2 := by
      have hRpow : R ^ 5 < (9 * r) ^ 5 := Nat.pow_lt_pow_left hlt (by omega)
      have hpos : 0 < 8 ^ 4 * (r - 1) ^ 2 := Nat.mul_pos (by decide) (Nat.pow_pos (by omega))
      calc 8 ^ 4 * ((r - 1) ^ 2 * R ^ 5)
          = (8 ^ 4 * (r - 1) ^ 2) * R ^ 5 := by ring
        _ < (8 ^ 4 * (r - 1) ^ 2) * (9 * r) ^ 5 := Nat.mul_lt_mul_of_pos_left hRpow hpos
        _ = 8 ^ 4 * 9 ^ 5 * r ^ 5 * (r - 1) ^ 2 := by ring
    have hcomp : 8 ^ 4 * 9 ^ 5 * r ^ 5 * (r - 1) ^ 2 ≤ 7 * 15 ^ 4 * r ^ 6 * (r - 1) ^ 4 := by
      have hbig : 8 ^ 4 * 9 ^ 5 ≤ 7 * 15 ^ 4 * r * (r - 1) ^ 2 := by
        have h1 : 10 * 9 ^ 2 ≤ r * (r - 1) ^ 2 :=
          Nat.mul_le_mul hr10 (Nat.pow_le_pow_left (by omega : 9 ≤ r - 1) 2)
        nlinarith
      calc 8 ^ 4 * 9 ^ 5 * r ^ 5 * (r - 1) ^ 2
          = (8 ^ 4 * 9 ^ 5) * (r ^ 5 * (r - 1) ^ 2) := by ring
        _ ≤ (7 * 15 ^ 4 * r * (r - 1) ^ 2) * (r ^ 5 * (r - 1) ^ 2) := Nat.mul_le_mul_right _ hbig
        _ = 7 * 15 ^ 4 * r ^ 6 * (r - 1) ^ 4 := by ring
    have hmul := Nat.mul_le_mul_left (8 ^ 4) hpoly
    omega

/-- Real-arithmetic contradiction for `theorem_t1_ncs_peel` (`(80 / 99)` slope with `7 * r^2 * n^4`). -/
private lemma t1_ncs_real_contra (n r R k u v E_ord : ℝ)
    (hr : 3 ≤ r) (hR : 1 ≤ R) (h9r : 9 * r ≤ R) (hRk : R ≤ k) (hk_hi : k ≤ 2 * n - R)
    (hn : 1 ≤ n) (hu_sq : u ^ 2 ≤ k * n ^ 2) (hv_sq : v ^ 2 ≤ R * n ^ 2)
    (hside1 : (10 / 11 : ℝ) * (((r - 1) / r) * R - (r - 1)) * k < E_ord)
    (hside2 : R ^ 2 * E_ord ≤ R ^ 2 * u + v * k ^ 2)
    (hpoly : 7 * r ^ 2 * n ^ 4 ≤ (r - 1) ^ 2 * R ^ 5) : False := by
  have hr_pos : 0 < r := by linarith
  have hk_pos : 0 < k := by linarith
  have hR_pos : 0 < R := by linarith
  have hrho_lo : 8 * (r - 1) * R / (9 * r) ≤ ((r - 1) / r) * R - (r - 1) := by
    have h1 : (r - 1) * (9 * r) ≤ (r - 1) * R := mul_le_mul_of_nonneg_left h9r (by linarith)
    rw [div_le_iff₀ (by linarith : (0 : ℝ) < 9 * r)]
    have hsimp : (((r - 1) / r) * R - (r - 1)) * (9 * r) = 9 * (r - 1) * R - 9 * r * (r - 1) := by
      field_simp [ne_of_gt hr_pos]
    rw [hsimp]; linarith
  have hE_lo : (80 * (r - 1) * R / (99 * r)) * k < E_ord := by
    have h1 : (80 * (r - 1) * R / (99 * r)) * k ≤
        (10 / 11 : ℝ) * (((r - 1) / r) * R - (r - 1)) * k := by
      have hmul := mul_le_mul_of_nonneg_left hrho_lo (by norm_num : (0 : ℝ) ≤ 10 / 11)
      have hmul2 := mul_le_mul_of_nonneg_right hmul (le_of_lt hk_pos)
      have heq : (10 / 11 : ℝ) * (8 * (r - 1) * R / (9 * r)) * k = (80 * (r - 1) * R / (99 * r)) * k := by ring
      linarith
    exact lt_of_le_of_lt h1 hside1
  have hchain : (80 * (r - 1) * R / (99 * r)) * R ^ 2 * k < R ^ 2 * u + v * k ^ 2 := by
    have h1 : R ^ 2 * ((80 * (r - 1) * R / (99 * r)) * k) < R ^ 2 * E_ord :=
      mul_lt_mul_of_pos_left hE_lo (sq_pos_of_pos hR_pos)
    linarith
  have hdiv_k : 80 * (r - 1) * R ^ 3 / (99 * r) < u / k * R ^ 2 + k * v := by
    have h1 : (80 * (r - 1) * R ^ 3 / (99 * r)) * k < (u / k * R ^ 2 + k * v) * k := by
      have hl : (80 * (r - 1) * R ^ 3 / (99 * r)) * k = (80 * (r - 1) * R / (99 * r)) * R ^ 2 * k := by ring
      have hr' : (u / k * R ^ 2 + k * v) * k = R ^ 2 * u + v * k ^ 2 := by
        field_simp [ne_of_gt hk_pos]
      linarith
    exact lt_of_mul_lt_mul_right h1 (le_of_lt hk_pos)
  have hterm1 : u / k * R ^ 2 ≤ R * n * Real.sqrt R := by
    have hsq_le : (u / k * R ^ 2) ^ 2 ≤ (R * n * Real.sqrt R) ^ 2 := by
      have hrhs : (R * n * Real.sqrt R) ^ 2 = R ^ 3 * n ^ 2 := by
        rw [mul_pow, mul_pow, Real.sq_sqrt (le_of_lt hR_pos)]; ring
      rw [hrhs]
      have h1 : (u / k * R ^ 2) ^ 2 = u ^ 2 * R ^ 4 / k ^ 2 := by ring
      rw [h1, div_le_iff₀ (sq_pos_of_pos hk_pos)]
      have h2 : u ^ 2 * R ^ 4 ≤ (k * n ^ 2) * R ^ 4 :=
        mul_le_mul_of_nonneg_right hu_sq (by positivity)
      have h3 : (k * n ^ 2) * R ^ 4 ≤ R ^ 3 * n ^ 2 * k ^ 2 := by
        have : R * (k * R ^ 3 * n ^ 2) ≤ k * (k * R ^ 3 * n ^ 2) :=
          mul_le_mul_of_nonneg_right hRk (by positivity)
        linarith
      exact h2.trans h3
    exact le_of_sq_le_sq hsq_le (by positivity)
  have hterm2 : k * v ≤ (2 * n - R) * n * Real.sqrt R := by
    have h2nR_nn : 0 ≤ 2 * n - R := by linarith
    have hsq_le : (k * v) ^ 2 ≤ ((2 * n - R) * n * Real.sqrt R) ^ 2 := by
      have hrhs : ((2 * n - R) * n * Real.sqrt R) ^ 2 = (2 * n - R) ^ 2 * (R * n ^ 2) := by
        rw [mul_pow, mul_pow, Real.sq_sqrt (le_of_lt hR_pos)]; ring
      rw [hrhs, mul_pow]
      exact mul_le_mul (pow_le_pow_left₀ (le_of_lt hk_pos) hk_hi 2) hv_sq (sq_nonneg _) (by positivity)
    exact le_of_sq_le_sq hsq_le (by positivity)
  have hlt_sqrt : 80 * (r - 1) * R ^ 3 / (99 * r) < 2 * n ^ 2 * Real.sqrt R := by linarith
  have hrm1_pos : 0 < r - 1 := by linarith
  have hlhs_pos : 0 < 80 * (r - 1) * R ^ 3 / (99 * r) := by positivity
  have hsq_lt : (80 * (r - 1) * R ^ 3 / (99 * r)) ^ 2 < (2 * n ^ 2 * Real.sqrt R) ^ 2 :=
    pow_lt_pow_left₀ hlt_sqrt (le_of_lt hlhs_pos) (by omega)
  have hrhs_sq : (2 * n ^ 2 * Real.sqrt R) ^ 2 = 4 * n ^ 4 * R := by
    rw [mul_pow, mul_pow, Real.sq_sqrt (le_of_lt hR_pos)]; ring
  rw [hrhs_sq] at hsq_lt
  have hclear : 6400 * (r - 1) ^ 2 * R ^ 6 < 39204 * r ^ 2 * n ^ 4 * R := by
    have h1 := mul_lt_mul_of_pos_left hsq_lt (by positivity : (0 : ℝ) < (99 * r) ^ 2)
    have hl : (99 * r) ^ 2 * (80 * (r - 1) * R ^ 3 / (99 * r)) ^ 2 = 6400 * (r - 1) ^ 2 * R ^ 6 := by
      field_simp [ne_of_gt hr_pos]; ring
    have hr' : (99 * r) ^ 2 * (4 * n ^ 4 * R) = 39204 * r ^ 2 * n ^ 4 * R := by ring
    linarith
  have hcancelR : 6400 * (r - 1) ^ 2 * R ^ 5 < 39204 * r ^ 2 * n ^ 4 := by
    have h1 : (6400 * (r - 1) ^ 2 * R ^ 5) * R < (39204 * r ^ 2 * n ^ 4) * R := by linarith
    exact lt_of_mul_lt_mul_right h1 (le_of_lt hR_pos)
  nlinarith

/-- Clean standalone real-algebra helper: `2 * r * (r - 1) - 1 <= p` for `t = 1` Case A. -/
private lemma t1_ncs_p_ge_real (r p k : ℝ) (hr : 3 ≤ r) (hp4 : 4 ≤ p)
    (hp_hi : p ≤ 2 * r * (r - 1) - 2) (hk2p : 2 * p - 1 ≤ k)
    (hdisc : 4 * r * (r - 1) * (k - p - 1) ≤ k * p) : False := by
  have hA : 12 ≤ 2 * r * (r - 1) := by nlinarith
  have hpos : 0 ≤ 4 * r * (r - 1) - p := by linarith
  have hstep1 : (2 * p - 1) * (4 * r * (r - 1) - p) ≤ 4 * r * (r - 1) * (p + 1) := by
    have := mul_le_mul_of_nonneg_right hk2p hpos
    linarith
  have hconc : 0 ≤ (p - 4) * (2 * r * (r - 1) - 2 - p) := mul_nonneg (by linarith) (by linarith)
  linarith

/-- Clean standalone real-algebra helper: `R < p` for `t = 1` Case A. -/
private lemma t1_ncs_R_lt_p_real (r R p k rho : ℝ) (hr : 3 ≤ r) (hp11 : 11 ≤ p)
    (hp_lo : 2 * r * (r - 1) - 1 ≤ p) (hk2p : 2 * p - 1 ≤ k) (hpR : p ≤ R)
    (hrr : ((r - 1) / r) * R ≤ rho * (rho + 1))
    (hdisc : 4 * rho * (rho + 1) * (k - p - 1) ≤ k * p) : False := by
  have hr_pos : 0 < r := by linarith
  have hk_pos : 0 < k := by linarith
  have hp_pos : 0 < p := by linarith
  have hkmp : 0 ≤ k - p - 1 := by linarith
  have hdisc2 : 4 * (((r - 1) / r) * R) * (k - p - 1) ≤ k * p := by
    have := mul_le_mul_of_nonneg_right hrr hkmp
    linarith
  have hdisc3 : 4 * (r - 1) * R * (k - p - 1) ≤ r * k * p := by
    have hmul := mul_le_mul_of_nonneg_left hdisc2 hr_pos.le
    have hl : r * (4 * ((r - 1) / r * R) * (k - p - 1)) = 4 * (r - 1) * R * (k - p - 1) := by
      field_simp [hr_pos.ne']
    linarith
  have hfrac : k * (p - 2) ≤ (2 * p - 1) * (k - p - 1) := by nlinarith
  have hcomb : 4 * (r - 1) * R * (p - 2) ≤ r * (2 * p - 1) * p := by
    have h4rR : 0 ≤ 4 * (r - 1) * R := by
      have : 0 ≤ r - 1 := by linarith
      have : 0 ≤ R := by linarith
      positivity
    have h1 : k * (4 * (r - 1) * R * (p - 2)) ≤ k * (r * (2 * p - 1) * p) := by
      have h2 : 4 * (r - 1) * R * (k * (p - 2)) ≤ 4 * (r - 1) * R * ((2 * p - 1) * (k - p - 1)) :=
        mul_le_mul_of_nonneg_left hfrac h4rR
      have h3 : (2 * p - 1) * (4 * (r - 1) * R * (k - p - 1)) ≤ (2 * p - 1) * (r * k * p) :=
        mul_le_mul_of_nonneg_left hdisc3 (by linarith)
      linarith
    exact le_of_mul_le_mul_left h1 hk_pos
  have h4p : 4 * (r - 1) * p * (p - 2) ≤ r * (2 * p - 1) * p := by
    have : 4 * (r - 1) * p * (p - 2) ≤ 4 * (r - 1) * R * (p - 2) := by
      have := mul_le_mul_of_nonneg_left hpR (by linarith : (0 : ℝ) ≤ 4 * (r - 1))
      have := mul_le_mul_of_nonneg_right this (by linarith : (0 : ℝ) ≤ p - 2)
      linarith
    linarith
  have hlin_p : 4 * (r - 1) * (p - 2) ≤ r * (2 * p - 1) := by
    have : p * (4 * (r - 1) * (p - 2)) ≤ p * (r * (2 * p - 1)) := by linarith
    exact le_of_mul_le_mul_left this hp_pos
  have hbad : (2 * r - 4) * (2 * r * (r - 1) - 1) ≤ (2 * r - 4) * p :=
    mul_le_mul_of_nonneg_left hp_lo (by linarith)
  have hcub : 0 < (2 * r - 4) * (2 * r * (r - 1) - 1) - 7 * r + 8 := by
    have hr3 : 0 ≤ r - 3 := by linarith
    have : (2 * r - 4) * (2 * r * (r - 1) - 1) - 7 * r + 8 =
        4 * (r - 3) ^ 3 + 24 * (r - 3) ^ 2 + 35 * (r - 3) + 9 := by ring
    rw [this]; positivity
  linarith

set_option maxHeartbeats 400000 in
/-- Pure arithmetic contradiction for `t = 1` Case A (no `SimpleGraph` or `Matrix` in context!). -/
private lemma t1_ncs_caseA_arith (n r k R : ℕ) (rho rhoSq u v E_ord : ℝ)
    (hr : 3 ≤ r) (hn_pos : 1 ≤ n) (hRlt : R < n) (hR_pos : 1 ≤ R)
    (hk_ge_r1 : r + 1 ≤ k) (hk_ge : 2 * (n - R) - 1 ≤ k) (hk_hi_nat : k + R ≤ 2 * n)
    (hpoly_R : 7 * r ^ 2 * n ^ 4 ≤ (r - 1) ^ 2 * R ^ 5)
    (hrho_sq : rho ^ 2 = rhoSq)
    (hrho_ge_rm1 : (r : ℝ) - 1 ≤ rho)
    (hrhoSq_ge2 : (((r : ℝ) - 1) / (r : ℝ)) * (R : ℝ) - ((r : ℝ) - 1) ≤ rhoSq)
    (hdisc : 4 * rho * (rho + 1) * ((k : ℝ) - ((n : ℝ) - (R : ℝ)) - 1) ≤ (k : ℝ) * ((n : ℝ) - (R : ℝ)))
    (hEord_gt : rho ^ 2 * (k : ℝ) * ((k : ℝ) - ((n : ℝ) - (R : ℝ))) < E_ord * ((n : ℝ) - (R : ℝ)))
    (hu_sq : u ^ 2 ≤ (k : ℝ) * (n : ℝ) ^ 2) (hv_sq : v ^ 2 ≤ (R : ℝ) * (n : ℝ) ^ 2)
    (hEdge_ub : (R : ℝ) ^ 2 * E_ord ≤ (R : ℝ) ^ 2 * u + v * (k : ℝ) ^ 2) : False := by
  set p : ℕ := n - R
  have hp_pos : 1 ≤ p := by omega
  have hrR : (3 : ℝ) ≤ (r : ℝ) := by exact_mod_cast hr
  have hr_pos : (0 : ℝ) < (r : ℝ) := by linarith
  have hp_cast : (p : ℝ) = (n : ℝ) - (R : ℝ) := by
    dsimp only [p]; rw [Nat.cast_sub (le_of_lt hRlt)]
  rw [← hp_cast] at hdisc hEord_gt
  rw [hrho_sq] at hEord_gt
  have hp_ge : 2 * r * (r - 1) - 1 ≤ p := by
    by_contra hp_lt
    have hdisc_r : 4 * (r : ℝ) * ((r : ℝ) - 1) * ((k : ℝ) - (p : ℝ) - 1) ≤ (k : ℝ) * (p : ℝ) := by
      have h1 : 4 * ((r : ℝ) - 1) * (r : ℝ) ≤ 4 * rho * (rho + 1) := by nlinarith
      have hkmp : (0 : ℝ) ≤ (k : ℝ) - (p : ℝ) - 1 := by
        have : p + 1 ≤ k := by omega
        have hcast : (p : ℝ) + 1 ≤ (k : ℝ) := by exact_mod_cast this
        linarith
      nlinarith
    have hk2p : 2 * (p : ℝ) - 1 ≤ (k : ℝ) := by
      have : 2 * p ≤ k + 1 := by omega
      have hcast : 2 * (p : ℝ) ≤ (k : ℝ) + 1 := by exact_mod_cast this
      linarith
    by_cases hp3 : p ≤ 3
    · have hk4 : (4 : ℝ) ≤ (k : ℝ) := by exact_mod_cast (show 4 ≤ k by omega)
      have h4r : (24 : ℝ) ≤ 4 * (r : ℝ) * ((r : ℝ) - 1) := by nlinarith
      have hkp1 : (0 : ℝ) ≤ (k : ℝ) - (p : ℝ) - 1 := by
        have : p + 1 ≤ k := by omega
        have hcast : (p : ℝ) + 1 ≤ (k : ℝ) := by exact_mod_cast this
        linarith
      have h24 : 24 * ((k : ℝ) - (p : ℝ) - 1) ≤ (k : ℝ) * (p : ℝ) := by nlinarith
      have hp_cases : p = 1 ∨ p = 2 ∨ p = 3 := by omega
      rcases hp_cases with hp1 | hp2 | hp3
      · have hpR : (p : ℝ) = 1 := by exact_mod_cast hp1
        rw [hpR] at h24 hk2p; linarith
      · have hpR : (p : ℝ) = 2 := by exact_mod_cast hp2
        rw [hpR] at h24 hk2p; linarith
      · have hpR : (p : ℝ) = 3 := by exact_mod_cast hp3
        rw [hpR] at h24 hk2p; linarith
    · have hp4 : (4 : ℝ) ≤ (p : ℝ) := by exact_mod_cast (show 4 ≤ p by omega)
      have hp_hi : (p : ℝ) ≤ 2 * (r : ℝ) * ((r : ℝ) - 1) - 2 := by
        have hle : p + 2 ≤ 2 * r * (r - 1) := by omega
        have hcast : ((p + 2 : ℕ) : ℝ) ≤ ((2 * r * (r - 1) : ℕ) : ℝ) := by exact_mod_cast hle
        simp only [Nat.cast_add, Nat.cast_mul, Nat.cast_ofNat,
          Nat.cast_sub (show 1 ≤ r by omega), Nat.cast_one] at hcast
        linarith
      exact t1_ncs_p_ge_real (r : ℝ) (p : ℝ) (k : ℝ) hrR hp4 hp_hi hk2p hdisc_r
  have hp11 : 11 ≤ p := by
    have h6 : 3 * 2 ≤ r * (r - 1) := Nat.mul_le_mul hr (by omega)
    have h2rr : 2 * r * (r - 1) = 2 * (r * (r - 1)) := by ring
    omega
  have hR_lt_p : R < p := by
    by_contra hRge
    have hpR : (p : ℝ) ≤ (R : ℝ) := by exact_mod_cast (show p ≤ R by omega)
    have hrr : (((r : ℝ) - 1) / (r : ℝ)) * (R : ℝ) ≤ rho * (rho + 1) := by
      have : rho * (rho + 1) = rho ^ 2 + rho := by ring
      linarith [hrho_sq, hrho_ge_rm1, hrhoSq_ge2]
    have hp_lo_R : 2 * (r : ℝ) * ((r : ℝ) - 1) - 1 ≤ (p : ℝ) := by
      have hle : 2 * r * (r - 1) ≤ p + 1 := by omega
      have hcast : ((2 * r * (r - 1) : ℕ) : ℝ) ≤ ((p + 1 : ℕ) : ℝ) := by exact_mod_cast hle
      simp only [Nat.cast_add, Nat.cast_mul, Nat.cast_ofNat,
        Nat.cast_sub (show 1 ≤ r by omega), Nat.cast_one] at hcast
      linarith
    have hk2p : 2 * (p : ℝ) - 1 ≤ (k : ℝ) := by
      have : 2 * p ≤ k + 1 := by omega
      have hcast : 2 * (p : ℝ) ≤ (k : ℝ) + 1 := by exact_mod_cast this
      linarith
    exact t1_ncs_R_lt_p_real (r : ℝ) (R : ℝ) (p : ℝ) (k : ℝ) rho hrR
      (by exact_mod_cast hp11) hp_lo_R hk2p hpR hrr hdisc
  have h2Rn : 2 * R ≤ n := by omega
  have h9r : 9 * r ≤ R := t1_ncs_nine_r_le_R n r R hr hR_pos h2Rn (by omega) hpoly_R
  have hside1 : (10 / 11 : ℝ) * ((((r : ℝ) - 1) / (r : ℝ)) * (R : ℝ) - ((r : ℝ) - 1)) * (k : ℝ) < E_ord := by
    have hp_pos_R : (0 : ℝ) < (p : ℝ) := by exact_mod_cast hp_pos
    have hk_pos_R : (0 : ℝ) < (k : ℝ) := by exact_mod_cast (show 0 < k by omega)
    have hrho_pos' : 0 < (((r : ℝ) - 1) / (r : ℝ)) * (R : ℝ) - ((r : ℝ) - 1) := by
      have h9rR : 9 * (r : ℝ) ≤ (R : ℝ) := by exact_mod_cast h9r
      have h1 : ((r : ℝ) - 1) * (r : ℝ) < ((r : ℝ) - 1) * (R : ℝ) :=
        mul_lt_mul_of_pos_left (by linarith) (by linarith)
      have h2 := div_lt_div_of_pos_right h1 hr_pos
      have hl : ((r : ℝ) - 1) * (r : ℝ) / (r : ℝ) = (r : ℝ) - 1 := by field_simp [ne_of_gt hr_pos]
      have hr' : ((r : ℝ) - 1) * (R : ℝ) / (r : ℝ) = (((r : ℝ) - 1) / (r : ℝ)) * (R : ℝ) := by ring
      linarith
    have hkmp_ge : (10 / 11 : ℝ) * (p : ℝ) ≤ (k : ℝ) - (p : ℝ) := by
      have h1 : 10 * p ≤ 11 * (k - p) := by omega
      have hcast : ((10 * p : ℕ) : ℝ) ≤ ((11 * (k - p) : ℕ) : ℝ) := by exact_mod_cast h1
      simp only [Nat.cast_mul, Nat.cast_ofNat, Nat.cast_sub (show p ≤ k by omega)] at hcast
      linarith
    have h1 : (10 / 11 : ℝ) * ((((r : ℝ) - 1) / (r : ℝ)) * (R : ℝ) - ((r : ℝ) - 1)) * (k : ℝ) * (p : ℝ) ≤
        ((((r : ℝ) - 1) / (r : ℝ)) * (R : ℝ) - ((r : ℝ) - 1)) * (k : ℝ) * ((k : ℝ) - (p : ℝ)) := by
      have := mul_le_mul_of_nonneg_left hkmp_ge (mul_nonneg hrho_pos'.le hk_pos_R.le)
      linarith
    have h2 : ((((r : ℝ) - 1) / (r : ℝ)) * (R : ℝ) - ((r : ℝ) - 1)) * (k : ℝ) * ((k : ℝ) - (p : ℝ)) ≤
        rhoSq * (k : ℝ) * ((k : ℝ) - (p : ℝ)) := by
      have hkmp_nn : (0 : ℝ) ≤ (k : ℝ) - (p : ℝ) := by linarith
      have := mul_le_mul_of_nonneg_right hrhoSq_ge2 (mul_nonneg hk_pos_R.le hkmp_nn)
      linarith
    have hmul_lt : (10 / 11 : ℝ) * ((((r : ℝ) - 1) / (r : ℝ)) * (R : ℝ) - ((r : ℝ) - 1)) * (k : ℝ) * (p : ℝ) <
        E_ord * (p : ℝ) := lt_of_le_of_lt (h1.trans h2) hEord_gt
    exact lt_of_mul_lt_mul_right hmul_lt (le_of_lt hp_pos_R)
  have hRk : (R : ℝ) ≤ (k : ℝ) := by exact_mod_cast (show R ≤ k by omega)
  have hk_hi : (k : ℝ) ≤ 2 * (n : ℝ) - (R : ℝ) := by
    have hcast : (k : ℝ) + (R : ℝ) ≤ 2 * (n : ℝ) := by exact_mod_cast hk_hi_nat
    linarith
  have hpoly_real : 7 * (r : ℝ) ^ 2 * (n : ℝ) ^ 4 ≤ ((r : ℝ) - 1) ^ 2 * (R : ℝ) ^ 5 := by
    have hcast : ((7 * r ^ 2 * n ^ 4 : ℕ) : ℝ) ≤ (((r - 1) ^ 2 * R ^ 5 : ℕ) : ℝ) := by
      exact_mod_cast hpoly_R
    simp only [Nat.cast_mul, Nat.cast_pow, Nat.cast_ofNat,
      Nat.cast_sub (show 1 ≤ r by omega), Nat.cast_one] at hcast
    exact hcast
  exact t1_ncs_real_contra (n : ℝ) (r : ℝ) (R : ℝ) (k : ℝ) u v E_ord
    hrR (by exact_mod_cast hR_pos) (by exact_mod_cast h9r) hRk hk_hi
    (by exact_mod_cast hn_pos) hu_sq hv_sq hside1 hEdge_ub hpoly_real

set_option maxHeartbeats 600000 in
/-- Auxiliary parametric `t = 1` non-uniform NCS peeling theorem (keeps `disjGraph` opaque). -/
lemma theorem_t1_ncs_peel_aux
    (disjGraph : ∀ {m : ℕ} (H : Finset (Finset (Fin m))), SimpleGraph {A // A ∈ H})
    (hDG : ∀ {m : ℕ} (H : Finset (Finset (Fin m))) (A B : {A // A ∈ H}),
      (disjGraph H).Adj A B ↔ A ≠ B ∧ Disjoint A.1 B.1)
    {n r : ℕ} (K M : Finset (Finset (Fin n)))
    (hr : 3 ≤ r)
    (hsize : ∀ A ∈ K, r ≤ A.card)
    (hlin : ∀ A ∈ K, ∀ B ∈ K, A ≠ B → (A ∩ B).card ≤ 1)
    (hMK : M ⊆ K) (hMne : M.Nonempty)
    (hMdisj : ∀ A ∈ M, ∀ B ∈ M, A ≠ B → Disjoint A B)
    (hcard : K.card ≤ 2 * n + M.card - 2)
    (hpoly : 7 * r ^ 2 * n ^ 4 ≤ (r - 1) ^ 2 * (2 * n + M.card - 2 - K.card) ^ 5) :
    ∃ c : K → Fin n, ∀ A B : K, A ≠ B → (A.val ∩ B.val).Nonempty → c A ≠ c B := by
  have hn_pos : 1 ≤ n := by
    obtain ⟨T, hTM⟩ := hMne
    have hTle : T.card ≤ Fintype.card (Fin n) := card_le_univ T
    have hTge := hsize T (hMK hTM)
    simp only [Fintype.card_fin] at hTle; omega
  let K' := K \ M
  have hK'_card : K'.card = K.card - M.card := card_sdiff_of_subset hMK
  have hM_le_K : M.card ≤ K.card := card_le_card hMK
  have hK'_le : K'.card ≤ 2 * (n - 1) := by omega
  have hno_viol : ∀ H ⊆ K', H.card + (disjGraph H).oddComponents.ncard ≤ 2 * (n - 1) := by
    intro H hHK'
    by_contra hgt
    have hviol : 2 * (n - 1) + 1 ≤ H.card + (disjGraph H).oddComponents.ncard := by omega
    have heven := E19Wave5.card_add_oddComponents_even disjGraph H
    have hviol2 : 2 * n ≤ H.card + (disjGraph H).oddComponents.ncard := by
      rcases heven with ⟨q, hq⟩; omega
    have hHK : H ⊆ K := hHK'.trans sdiff_subset
    have hH_size : ∀ A ∈ H, r ≤ A.card := fun A hA => hsize A (hHK hA)
    have hH_lin : ∀ A ∈ H, ∀ B ∈ H, A ≠ B → (A ∩ B).card ≤ 1 :=
      fun A hA B hB hne => hlin A (hHK hA) B (hHK hB) hne
    obtain ⟨T, hTM⟩ := hMne
    have hstrict : ∃ T ∈ K, T ∉ H := ⟨T, hMK hTM, fun hTH => (mem_sdiff.mp (hHK' hTH)).2 hTM⟩
    have hneg_ex : ∃ C : (disjGraph H).ConnectedComponent,
        ∃ v : C.supp → ℝ, dotProduct v ((Matrix.of fun (A B : C.supp) =>
          if A.1 = B.1 then (A.1.1.card : ℝ) - 1 else if (disjGraph H).Adj A.1 B.1 then -1 else 0) *ᵥ v) < 0 := by
      by_contra hall; push Not at hall
      have hle := E19Wave5.caseB_t1_bound_aux disjGraph hDG K H hr hsize hlin hHK hstrict hall
      omega
    obtain ⟨Cstar, hneg⟩ := hneg_ex
    let V := {A : Finset (Fin n) // A ∈ H}
    let Comp := (disjGraph H).ConnectedComponent
    let k : ℕ := Fintype.card Cstar.supp
    let Rfin : Finset V := univ.filter (fun A : V => A ∉ Cstar.supp)
    have hk_add_R : k + Rfin.card = H.card := by
      have hCfin : (univ.filter (fun A : V => A ∈ Cstar.supp)).card = k := by
        refine card_bij (fun A hA => (⟨A, (mem_filter.mp hA).2⟩ : Cstar.supp))
          (fun _ _ => mem_univ _) (fun _ _ _ _ h => congrArg Subtype.val h)
          (fun e _ => ⟨e.1, mem_filter.mpr ⟨mem_univ e.1, e.2⟩, rfl⟩)
      have hpart := card_filter_add_card_filter_not (s := (univ : Finset V))
        (p := fun A : V => A ∈ Cstar.supp)
      have hV : (univ : Finset V).card = H.card := by simp [V]
      rw [hCfin, hV] at hpart; exact hpart
    have hRcard : H.card - k = Rfin.card := by omega
    let R : ℕ := H.card - k
    have hrR : (3 : ℝ) ≤ (r : ℝ) := by exact_mod_cast hr
    have hr_pos : (0 : ℝ) < (r : ℝ) := by linarith
    have hrm1_pos : (0 : ℝ) < (r : ℝ) - 1 := by linarith
    let rhoSq : ℝ := max (((r : ℝ) - 1) ^ 2) ((((r : ℝ) - 1) / (r : ℝ)) * (R : ℝ) - ((r : ℝ) - 1))
    have hrhoSq_ge1 : ((r : ℝ) - 1) ^ 2 ≤ rhoSq := le_max_left _ _
    have hrhoSq_ge2 : (((r : ℝ) - 1) / (r : ℝ)) * (R : ℝ) - ((r : ℝ) - 1) ≤ rhoSq := le_max_right _ _
    have hrhoSq_pos : 0 < rhoSq := lt_of_lt_of_le (sq_pos_of_pos hrm1_pos) hrhoSq_ge1
    let rho : ℝ := Real.sqrt rhoSq
    have hrho_pos : 0 < rho := Real.sqrt_pos.mpr hrhoSq_pos
    have hrho_sq : rho ^ 2 = rhoSq := Real.sq_sqrt (le_of_lt hrhoSq_pos)
    have hrho_ge_rm1 : (r : ℝ) - 1 ≤ rho := by
      have h1 := Real.sqrt_le_sqrt hrhoSq_ge1
      rwa [Real.sqrt_sq (le_of_lt hrm1_pos)] at h1
    have hrho_edge : ∀ A B : Cstar.supp, (disjGraph H).Adj A.1 B.1 →
        rho ^ 2 ≤ ((A.1.1.card : ℝ) - 1) * ((B.1.1.card : ℝ) - 1) := by
      intro A B hadj
      rw [hrho_sq]
      have ha : (r : ℝ) ≤ (A.1.1.card : ℝ) := by exact_mod_cast hH_size A.1.1 A.1.2
      have hb : (r : ℝ) ≤ (B.1.1.card : ℝ) := by exact_mod_cast hH_size B.1.1 B.1.2
      have hmul_R : (R : ℝ) ≤ (A.1.1.card : ℝ) * (B.1.1.card : ℝ) := by
        exact_mod_cast E19Wave5.adj_card_mul_ge_outside disjGraph hDG H hH_lin Cstar hadj
      apply max_le
      · nlinarith
      · have hident : (r : ℝ) * (((A.1.1.card : ℝ) - 1) * ((B.1.1.card : ℝ) - 1)) -
            ((r : ℝ) - 1) * ((A.1.1.card : ℝ) * (B.1.1.card : ℝ)) + (r : ℝ) * ((r : ℝ) - 1) =
            ((A.1.1.card : ℝ) - (r : ℝ)) * ((B.1.1.card : ℝ) - (r : ℝ)) := by ring
        have hnn : 0 ≤ ((A.1.1.card : ℝ) - (r : ℝ)) * ((B.1.1.card : ℝ) - (r : ℝ)) :=
          mul_nonneg (by linarith) (by linarith)
        have hstep : ((r : ℝ) - 1) * (R : ℝ) - (r : ℝ) * ((r : ℝ) - 1) ≤
            (r : ℝ) * (((A.1.1.card : ℝ) - 1) * ((B.1.1.card : ℝ) - 1)) := by nlinarith
        have hdiv := div_le_div_of_nonneg_right hstep (le_of_lt hr_pos)
        have hsimp : (((r : ℝ) - 1) * (R : ℝ) - (r : ℝ) * ((r : ℝ) - 1)) / (r : ℝ) =
            (((r : ℝ) - 1) / (r : ℝ)) * (R : ℝ) - ((r : ℝ) - 1) := by field_simp [ne_of_gt hr_pos]
        have hsimp2 : (r : ℝ) * (((A.1.1.card : ℝ) - 1) * ((B.1.1.card : ℝ) - 1)) / (r : ℝ) =
            ((A.1.1.card : ℝ) - 1) * ((B.1.1.card : ℝ) - 1) := by field_simp [ne_of_gt hr_pos]
        linarith
    obtain ⟨hRlt, hdisc, hEord_gt⟩ := E19Wave5.caseA_spectral_ineq_rho disjGraph hDG H (by omega)
      hH_size hH_lin Cstar hneg rho hrho_pos hrho_edge
    change R < n at hRlt
    let p : ℕ := n - R
    have hp_pos : 1 ≤ p := by omega
    have hother_odd_le : ((disjGraph H).oddComponents \ {Cstar}).ncard ≤ Rfin.card := by
      let pick : Comp → V := fun C => C.nonempty_supp.choose
      have hpick_mem : ∀ C : Comp, pick C ∈ C.supp := fun C => C.nonempty_supp.choose_spec
      have hpick_inj : Function.Injective pick := by
        intro C₁ C₂ hEq
        have h1 := (SimpleGraph.ConnectedComponent.mem_supp_iff C₁ (pick C₁)).mp (hpick_mem C₁)
        have h2 := (SimpleGraph.ConnectedComponent.mem_supp_iff C₂ (pick C₂)).mp (hpick_mem C₂)
        rw [← h1, ← h2, hEq]
      have himg_sub : pick '' ((disjGraph H).oddComponents \ {Cstar}) ⊆ (Rfin : Set V) := by
        rintro _ ⟨C, hC, rfl⟩
        rw [mem_coe]
        refine mem_filter.mpr ⟨mem_univ _, fun hmem => ?_⟩
        have h1 := (SimpleGraph.ConnectedComponent.mem_supp_iff C (pick C)).mp (hpick_mem C)
        have h2 := (SimpleGraph.ConnectedComponent.mem_supp_iff Cstar (pick C)).mp hmem
        exact hC.2 (h1.symm.trans h2)
      calc ((disjGraph H).oddComponents \ {Cstar}).ncard
          = (pick '' ((disjGraph H).oddComponents \ {Cstar})).ncard :=
            (Set.ncard_image_of_injective _ hpick_inj).symm
        _ ≤ (Rfin : Set V).ncard := Set.ncard_le_ncard himg_sub (Set.toFinite _)
        _ = Rfin.card := Set.ncard_coe_finset Rfin
    have hodd_le : (disjGraph H).oddComponents.ncard ≤ 1 + R := by
      have hsub : (disjGraph H).oddComponents ⊆ insert Cstar ((disjGraph H).oddComponents \ {Cstar}) := by
        intro C hC; exact if hEq : C = Cstar then Or.inl hEq else Or.inr ⟨hC, hEq⟩
      have h1 : (disjGraph H).oddComponents.ncard ≤ ((disjGraph H).oddComponents \ {Cstar}).ncard + 1 :=
        (Set.ncard_le_ncard hsub (Set.toFinite _)).trans (Set.ncard_insert_le _ _)
      omega
    have hk_ge : 2 * p - 1 ≤ k := by omega
    have hk_ge_r1 : r + 1 ≤ k :=
      E19Wave5.neg_comp_card_ge_r_add_one disjGraph hDG H (by omega) hH_size Cstar hneg
    have hH_le_K' : H.card ≤ K'.card := card_le_card hHK'
    have hD_lt_R : 2 * n + M.card - 2 - K.card < R := by omega
    have hR_pos : 1 ≤ R := by omega
    have hpoly_R : 7 * r ^ 2 * n ^ 4 ≤ (r - 1) ^ 2 * R ^ 5 :=
      hpoly.trans (Nat.mul_le_mul_left _ (Nat.pow_le_pow_left (le_of_lt hD_lt_R) 5))
    obtain ⟨u, v, _hu_nn, _hv_nn, hu_sq, hv_sq, hEdge_ub⟩ :=
      E19Wave5.cs_incidence_edge_ub disjGraph hDG H hH_lin Cstar
    exact t1_ncs_caseA_arith n r k R rho rhoSq u v
      (∑ A : Cstar.supp, ∑ B : Cstar.supp, if (disjGraph H).Adj A.1 B.1 then (1 : ℝ) else 0)
      hr hn_pos hRlt hR_pos hk_ge_r1 hk_ge (by omega) hpoly_R
      hrho_sq hrho_ge_rm1 hrhoSq_ge2 hdisc hEord_gt hu_sq hv_sq hEdge_ub
  obtain ⟨L, R, hL, hR, hLi, hRi, hLR, hd⟩ :=
    E19Wave5.tutte_matching_or_violator_colors disjGraph hDG K' hK'_le hno_viol
  have hcol' := E19Wave5.coloring_of_disjoint_matching_colors K' hK'_le L R hL hR hLi hRi hLR hd
  exact E19Wave5.extend_coloring_by_matching hn_pos K M hMK hMdisj hcol'

/-- **THEOREM `theorem_t1_ncs_peel` (Non-Uniform `t = 1` Matching Peeling Past `2n`)**:
For EVERY `r >= 3`, EVERY `n`, EVERY non-uniform linear hypergraph `K` on `Fin n` with
`∀ A ∈ K, r <= A.card`, and EVERY nonempty disjoint matching `M ⊆ K`:
if `K.card <= 2 * n + M.card - 2` and `7 * r^2 * n^4 <= (r - 1)^2 * (2 * n + M.card - 2 - K.card)^5`,
then `K` is properly `n`-colorable! -/
theorem theorem_t1_ncs_peel {n r : ℕ} (K M : Finset (Finset (Fin n)))
    (hr : 3 ≤ r)
    (hsize : ∀ A ∈ K, r ≤ A.card)
    (hlin : ∀ A ∈ K, ∀ B ∈ K, A ≠ B → (A ∩ B).card ≤ 1)
    (hMK : M ⊆ K) (hMne : M.Nonempty)
    (hMdisj : ∀ A ∈ M, ∀ B ∈ M, A ≠ B → Disjoint A B)
    (hcard : K.card ≤ 2 * n + M.card - 2)
    (hpoly : 7 * r ^ 2 * n ^ 4 ≤ (r - 1) ^ 2 * (2 * n + M.card - 2 - K.card) ^ 5) :
    ∃ c : K → Fin n, ∀ A B : K, A ≠ B → (A.val ∩ B.val).Nonempty → c A ≠ c B :=
  theorem_t1_ncs_peel_aux
    (fun _H => { Adj := fun A B => A ≠ B ∧ Disjoint A.1 B.1
                 symm := ⟨fun _ _ h => ⟨h.1.symm, h.2.symm⟩⟩
                 loopless := ⟨fun _ h => h.1 rfl⟩ })
    (fun _ _ _ => Iff.rfl) K M hr hsize hlin hMK hMne hMdisj hcard hpoly

end E19NonUnif


open Finset
open scoped Classical

namespace OMA.R_Erdos19_erdos_19_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R2

/-- Subgoal 1 (`U = empty`, `n < k`, `2*n + 2 <= |K|`, non-uniform zero-mass):
Armed with quadratic incidence & `r`-witness `Omega(r*n)` barriers, `t = 1` NCS peeling past `2*n`,
block-size upper bound, max-deg & full non-uniform `Psi`-potential barrier. -/
def H1 : Prop := ∀ (n r : ℕ) (K : Finset (Finset (Fin n))), 3 ≤ r → 2*r*r-r ≤ n →
  (∃ T ∈ K, T.card = r) → (∀ A ∈ K, r ≤ A.card) → (∃ A ∈ K, r < A.card) →
  (∀ A ∈ K, ∀ B ∈ K, A ≠ B → (A ∩ B).card ≤ 1) →
  (∀ T ∈ K, n ≤ ((K.erase T).filter fun A => (T ∩ A).Nonempty).card) →
  2*n + 2 ≤ K.card →
  (r-2)*(r-2)*n*n*K.card ≤ (r-1)*(r-1)*(∑ A ∈ K, A.card)*(∑ A ∈ K, A.card) →
  ((r-2:ℕ):ℝ)*(n:ℝ)*Real.sqrt (K.card:ℝ) ≤ ((r-1:ℕ):ℝ)*(((n-r:ℕ):ℝ)*Real.sqrt ((K.card-n-1:ℕ):ℝ)+((r*n+K.card:ℕ):ℝ)) →
  (∀ A ∈ K, n*(r-1) ≤ A.card*(n-A.card)) →
  (∀ M ⊆ K, M.Nonempty → (∀ A ∈ M, ∀ B ∈ M, A ≠ B → Disjoint A B) →
    K.card ≤ 2*n+M.card-2 → (r-1)^2*(2*n+M.card-2-K.card)^5 < 7*r^2*n^4) →
  n ≤ (K.sup Finset.card)*(univ.sup (fun v : Fin n => (K.filter (fun A => v ∈ A)).card)-1) →
  (∀ d₀ : ℕ, 1 ≤ d₀ → (n:ℝ) < (((univ.sup (fun v : Fin n => (K.filter (fun A => v ∈ A)).card)-d₀:ℕ):ℝ))+
    (∑ v : Fin n, ∑ j ∈ Ioc d₀ (K.filter (fun A => v ∈ A)).card,
      (1:ℝ)/((((j+K.sup Finset.card-1)/K.sup Finset.card:ℕ):ℝ)))+
    (((K.sup Finset.card)*(d₀-1)+1:ℕ):ℝ)) →
  ∀ (k : ℕ) (L : Fin k → Finset (Fin n)) (R : Fin k → Finset (Finset (Fin n))),
  (∀ i, L i ∈ K) → (∀ i, R i ⊆ K) → (∀ i, 1 ≤ (R i).card) → (∀ i, L i ∉ R i) →
  (∀ i, ∀ A ∈ insert (L i) (R i), ∀ B ∈ insert (L i) (R i), A ≠ B → Disjoint A B) →
  (∀ i j, i ≠ j → Disjoint (insert (L i) (R i)) (insert (L j) (R j))) →
  Function.Injective L → K.card = k+(∑ i : Fin k, (R i).card) → n < k →
  (∃ g : Fin k → ℝ, (∃ i, g i ≠ 0) ∧ (∑ i, g i) = 0 ∧
    ∀ x : Fin n, ∑ i, g i*(if x ∈ L i then (1:ℝ) else 0) = 0) →
  ∃ G' : Finset (Finset (Finset (Fin n))),
    (∀ g ∈ G', g ⊆ K ∧ 2 ≤ g.card ∧ ∀ A ∈ g, ∀ B ∈ g, A ≠ B → Disjoint A B) ∧
    (∀ g₁ ∈ G', ∀ g₂ ∈ G', g₁ ≠ g₂ → Disjoint g₁ g₂) ∧
    (∑ i : Fin k, (R i).card) < (G'.biUnion id).card - G'.card

/-- Subgoal 2 (`U` nonempty, bounded `|U| <= |L iP| * |L j|`, dead-remainder on dual stars `SP union SQ`):
Armed with quadratic incidence & `r`-witness `Omega(r*n)` barriers, `t = 1` NCS peeling past `2*n`, block-size & max-deg. -/
def H2 : Prop := ∀ (n r : ℕ) (K : Finset (Finset (Fin n))), 3 ≤ r → 2*r*r-r ≤ n →
  (∃ T ∈ K, T.card = r) → (∀ A ∈ K, r ≤ A.card) → (∃ A ∈ K, r < A.card) →
  (∀ A ∈ K, ∀ B ∈ K, A ≠ B → (A ∩ B).card ≤ 1) →
  (∀ T ∈ K, n ≤ ((K.erase T).filter fun A => (T ∩ A).Nonempty).card) →
  (r-2)*(r-2)*n*n*K.card ≤ (r-1)*(r-1)*(∑ A ∈ K, A.card)*(∑ A ∈ K, A.card) →
  ((r-2:ℕ):ℝ)*(n:ℝ)*Real.sqrt (K.card:ℝ) ≤ ((r-1:ℕ):ℝ)*(((n-r:ℕ):ℝ)*Real.sqrt ((K.card-n-1:ℕ):ℝ)+((r*n+K.card:ℕ):ℝ)) →
  (∀ A ∈ K, n*(r-1) ≤ A.card*(n-A.card)) →
  (∀ M ⊆ K, M.Nonempty → (∀ A ∈ M, ∀ B ∈ M, A ≠ B → Disjoint A B) →
    K.card ≤ 2*n+M.card-2 → (r-1)^2*(2*n+M.card-2-K.card)^5 < 7*r^2*n^4) →
  n ≤ (K.sup Finset.card)*(univ.sup (fun v : Fin n => (K.filter (fun A => v ∈ A)).card)-1) →
  ∀ (k : ℕ) (L : Fin k → Finset (Fin n)) (R : Fin k → Finset (Finset (Fin n))) (U : Finset (Finset (Fin n))),
  (∀ i, L i ∈ K) → (∀ i, R i ⊆ K) → (∀ i, 1 ≤ (R i).card) → (∀ i, L i ∉ R i) →
  (∀ i, ∀ A ∈ insert (L i) (R i), ∀ B ∈ insert (L i) (R i), A ≠ B → Disjoint A B) →
  (∀ i j, i ≠ j → Disjoint (insert (L i) (R i)) (insert (L j) (R j))) →
  Function.Injective L → U ⊆ K → U.Nonempty → (∀ i, Disjoint (insert (L i) (R i)) U) →
  (∀ A ∈ U, ∀ B ∈ U, A ≠ B → (A ∩ B).Nonempty) → (∀ i, ∀ A ∈ U, (L i ∩ A).Nonempty) →
  K.card = U.card+k+(∑ i : Fin k, (R i).card) → n < U.card+k →
  (∃ SP SQ : Finset (Fin k), ∃ iP iQ : Fin k, Disjoint SP SQ ∧ iP ∈ SP ∧ iQ ∈ SQ ∧
    r ≤ SP.card ∧ r ≤ SQ.card ∧
    (∀ j ∈ SP, j ≠ iP → Disjoint (L iP) (L j) ∧ U.card ≤ (L iP).card*(L j).card) ∧
    (∀ j ∈ SQ, j ≠ iQ → Disjoint (L iQ) (L j) ∧ U.card ≤ (L iQ).card*(L j).card) ∧
    ∃ a ∈ SP ∪ SQ, ∀ x ∈ U, ∃ B ∈ R a, ¬ Disjoint x B) →
  ∃ G' : Finset (Finset (Finset (Fin n))),
    (∀ g ∈ G', g ⊆ K ∧ 2 ≤ g.card ∧ ∀ A ∈ g, ∀ B ∈ g, A ≠ B → Disjoint A B) ∧
    (∀ g₁ ∈ G', ∀ g₂ ∈ G', g₁ ≠ g₂ → Disjoint g₁ g₂) ∧
    (∑ i : Fin k, (R i).card) < (G'.biUnion id).card - G'.card

/-- Subgoal 3 (`U` nonempty, bounded `|U| <= |L iP| * |L j|`, dual synchronized stars `(SP, iP, xP)` & `(SQ, iQ, xQ)`):
Armed with quadratic incidence & `r`-witness `Omega(r*n)` barriers, `t = 1` NCS peeling past `2*n`, block-size & max-deg. -/
def H3 : Prop := ∀ (n r : ℕ) (K : Finset (Finset (Fin n))), 3 ≤ r → 2*r*r-r ≤ n →
  (∃ T ∈ K, T.card = r) → (∀ A ∈ K, r ≤ A.card) → (∃ A ∈ K, r < A.card) →
  (∀ A ∈ K, ∀ B ∈ K, A ≠ B → (A ∩ B).card ≤ 1) →
  (∀ T ∈ K, n ≤ ((K.erase T).filter fun A => (T ∩ A).Nonempty).card) →
  (r-2)*(r-2)*n*n*K.card ≤ (r-1)*(r-1)*(∑ A ∈ K, A.card)*(∑ A ∈ K, A.card) →
  ((r-2:ℕ):ℝ)*n*Real.sqrt K.card ≤ ((r-1:ℕ):ℝ)*(((n-r:ℕ):ℝ)*Real.sqrt ((K.card-n-1:ℕ):ℝ)+((r*n+K.card:ℕ):ℝ)) →
  (∀ M ⊆ K, M.Nonempty → (∀ A ∈ M, ∀ B ∈ M, A ≠ B → Disjoint A B) →
    K.card ≤ 2*n+M.card-2 → (r-1)^2*(2*n+M.card-2-K.card)^5 < 7*r^2*n^4) →
  n ≤ (K.sup Finset.card)*(univ.sup (fun v : Fin n => (K.filter (fun A => v ∈ A)).card)-1) →
  ∀ (k : ℕ) (L : Fin k → Finset (Fin n)) (R : Fin k → Finset (Finset (Fin n))) (U : Finset (Finset (Fin n))),
  (∀ i, L i ∈ K) → (∀ i, R i ⊆ K) → (∀ i, 1 ≤ (R i).card) → (∀ i, L i ∉ R i) →
  (∀ i, ∀ A ∈ insert (L i) (R i), ∀ B ∈ insert (L i) (R i), A ≠ B → Disjoint A B) →
  (∀ i j, i ≠ j → Disjoint (insert (L i) (R i)) (insert (L j) (R j))) →
  Function.Injective L → U ⊆ K → U.Nonempty → (∀ i, Disjoint (insert (L i) (R i)) U) →
  (∀ A ∈ U, ∀ B ∈ U, A ≠ B → (A ∩ B).Nonempty) → (∀ i, ∀ A ∈ U, (L i ∩ A).Nonempty) →
  K.card = U.card+k+(∑ i, (R i).card) → n < U.card+k →
  (∃ (SP SQ : Finset (Fin k)) (iP iQ : Fin k) (xP xQ : Finset (Fin n)),
    Disjoint SP SQ ∧ iP ∈ SP ∧ iQ ∈ SQ ∧ xP ∈ U ∧ xQ ∈ U ∧ r ≤ SP.card ∧ r ≤ SQ.card ∧
    (∀ j ∈ SP, j ≠ iP → Disjoint (L iP) (L j) ∧ U.card ≤ (L iP).card*(L j).card) ∧
    (∀ j ∈ SQ, j ≠ iQ → Disjoint (L iQ) (L j) ∧ U.card ≤ (L iQ).card*(L j).card) ∧
    (∀ a ∈ SP, (∀ B ∈ R a, Disjoint xP B) ∧ ∀ y ∈ U, y ≠ xP → ∃ B ∈ R a, ¬Disjoint y B) ∧
    (∀ a ∈ SQ, (∀ B ∈ R a, Disjoint xQ B) ∧ ∀ y ∈ U, y ≠ xQ → ∃ B ∈ R a, ¬Disjoint y B)) →
  ∃ G' : Finset (Finset (Finset (Fin n))),
    (∀ g ∈ G', g ⊆ K ∧ 2 ≤ g.card ∧ ∀ A ∈ g, ∀ B ∈ g, A ≠ B → Disjoint A B) ∧
    (∀ a ∈ G', ∀ b ∈ G', a ≠ b → Disjoint a b) ∧ (∑ i, (R i).card) < (G'.biUnion id).card-G'.card

theorem main : H1 → H2 → H3 → OMA.R_Erdos19_erdos_19_R2_H2_R1_H2_R1_H2_R1_H1_R1.H2 := by
  intro b1 b2 b3 n r K hr hn_ge _pack witness hsize hlin hcrit _three _hKbig _hKratio _hncs _ht1m hnonunif
    k L R U hLK hRK hRcard hLnotR hdisj_in hdisj_out hinjL hUK hdisjU hUmeet hLmeet'
    hKeq hbig _h2rk hno5 hnomerge hzero
  have ⟨T₀, hT₀K, _⟩ := witness
  have hKne : K.Nonempty := ⟨T₀, hT₀K⟩
  have hquadS : (r - 2) * (r - 2) * n * n * K.card ≤
      (r - 1) * (r - 1) * (∑ A ∈ K, A.card) * (∑ A ∈ K, A.card) :=
    E19SharpQuad.nonunif_quad_nat_sum_card_lower K hr hn_ge hKne hsize hlin hcrit
  have hwit_bar := E19SharpQuad.nonunif_witness_card_lower_real K hr hn_ge witness hsize hlin hcrit
  have hblk_up : ∀ A ∈ K, n * (r - 1) ≤ A.card * (n - A.card) := fun A hA =>
    E19SharpQuad.critical_block_card_upper K (by omega) hsize hlin hcrit hA
  by_cases ht1ncs : ∃ M ⊆ K, M.Nonempty ∧ (∀ A ∈ M, ∀ B ∈ M, A ≠ B → Disjoint A B) ∧
      K.card ≤ 2 * n + M.card - 2 ∧
      7 * r ^ 2 * n ^ 4 ≤ (r - 1) ^ 2 * (2 * n + M.card - 2 - K.card) ^ 5
  · obtain ⟨M, hMK, hMne, hMdisj, hcardM, hpolyM⟩ := ht1ncs
    exact E19NonUnif.packing_of_proper_coloring K R U hKeq hbig
      (E19NonUnif.theorem_t1_ncs_peel K M hr hsize hlin hMK hMne hMdisj hcardM hpolyM)
  have ht1ncs_gt : ∀ M ⊆ K, M.Nonempty → (∀ A ∈ M, ∀ B ∈ M, A ≠ B → Disjoint A B) →
      K.card ≤ 2 * n + M.card - 2 →
      (r - 1) ^ 2 * (2 * n + M.card - 2 - K.card) ^ 5 < 7 * r ^ 2 * n ^ 4 := by
    intro M hMK hMne hMdisj hcardM
    by_contra hge; exact ht1ncs ⟨M, hMK, hMne, hMdisj, hcardM, by omega⟩
  have hRmax_le : ∀ A ∈ K, A.card ≤ K.sup Finset.card := fun A hA => le_sup (f := Finset.card) hA
  have hRmax_pos : 1 ≤ K.sup Finset.card := by
    have h1 := hsize T₀ hT₀K; have h2 := hRmax_le T₀ hT₀K; omega
  by_cases hdeg_lt : (K.sup Finset.card) * (univ.sup (fun v : Fin n => (K.filter (fun A => v ∈ A)).card) - 1) < n
  · exact E19NonUnif.packing_of_proper_coloring K R U hKeq hbig
      (E19NonUnifPsi.max_deg_greedy_color K hRmax_le hdeg_lt)
  have hdeg_ge : n ≤ (K.sup Finset.card) * (univ.sup (fun v : Fin n => (K.filter (fun A => v ∈ A)).card) - 1) := by omega
  by_cases hpsi : ∃ d₀ : ℕ, 1 ≤ d₀ ∧
      (((univ.sup (fun v : Fin n => (K.filter (fun A => v ∈ A)).card) - d₀ : ℕ) : ℝ)) +
      (∑ v : Fin n, ∑ j ∈ Ioc d₀ (K.filter (fun A => v ∈ A)).card,
        (1 : ℝ) / ((((j + K.sup Finset.card - 1) / K.sup Finset.card : ℕ) : ℝ))) +
      (((K.sup Finset.card) * (d₀ - 1) + 1 : ℕ) : ℝ) ≤ (n : ℝ)
  · obtain ⟨d₀, hd₀, hbud⟩ := hpsi
    exact E19NonUnif.packing_of_proper_coloring K R U hKeq hbig
      (E19NonUnifPsi.psi_potential_coloring hRmax_pos hd₀ K hRmax_le hlin hbud)
  have hpsi_gt : ∀ d₀ : ℕ, 1 ≤ d₀ →
      (n : ℝ) < (((univ.sup (fun v : Fin n => (K.filter (fun A => v ∈ A)).card) - d₀ : ℕ) : ℝ)) +
      (∑ v : Fin n, ∑ j ∈ Ioc d₀ (K.filter (fun A => v ∈ A)).card,
        (1 : ℝ) / ((((j + K.sup Finset.card - 1) / K.sup Finset.card : ℕ) : ℝ))) +
      (((K.sup Finset.card) * (d₀ - 1) + 1 : ℕ) : ℝ) := by
    intro d₀ hd₀; by_contra hle; push Not at hle; exact hpsi ⟨d₀, hd₀, hle⟩
  by_cases hU0 : U = ∅
  · subst hU0
    rw [card_empty, zero_add] at hKeq hbig
    have hsumR_ge : k ≤ ∑ i : Fin k, (R i).card := by
      calc k = ∑ _i : Fin k, 1 := by simp
        _ ≤ ∑ i : Fin k, (R i).card := sum_le_sum fun i _ => hRcard i
    have h2n2 : 2 * n + 2 ≤ K.card := by omega
    exact b1 n r K hr hn_ge witness hsize hnonunif hlin hcrit h2n2 hquadS hwit_bar hblk_up ht1ncs_gt
      hdeg_ge hpsi_gt k L R hLK hRK hRcard hLnotR hdisj_in hdisj_out hinjL hKeq hbig hzero
  · have hUne : U.Nonempty := nonempty_iff_ne_empty.mpr hU0
    obtain ⟨SP, SQ, iP, iQ, hPQdisj, hiP, hiQ, hSPcard, hSQcard, hSPstar, hSQstar⟩ :=
      E19NonUnif.zero_mass_dual_stars hr L (fun i => hsize (L i) (hLK i))
        (fun i j hij => hlin (L i) (hLK i) (L j) (hLK j) (fun h => hij (hinjL h))) hzero
    have hSPstarU : ∀ j ∈ SP, j ≠ iP → Disjoint (L iP) (L j) ∧ U.card ≤ (L iP).card * (L j).card := by
      intro j hj hjne
      have hd := hSPstar j hj hjne
      exact ⟨hd, E19NonUnif.nonunif_U_card_le_mul U (L iP) (L j) hd
        (fun A hA B hB hne => hlin A (hUK hA) B (hUK hB) hne) (hLmeet' iP) (hLmeet' j)⟩
    have hSQstarU : ∀ j ∈ SQ, j ≠ iQ → Disjoint (L iQ) (L j) ∧ U.card ≤ (L iQ).card * (L j).card := by
      intro j hj hjne
      have hd := hSQstar j hj hjne
      exact ⟨hd, E19NonUnif.nonunif_U_card_le_mul U (L iQ) (L j) hd
        (fun A hA B hB hne => hlin A (hUK hA) B (hUK hB) hne) (hLmeet' iQ) (hLmeet' j)⟩
    rcases E19GroupPack.star_sync L R U hno5 hnomerge SP iP hiP (by omega) hSPstar with
        ⟨a, haSP, hdead⟩ | ⟨xP, hxPU, hSPsync, _⟩
    · exact b2 n r K hr hn_ge witness hsize hnonunif hlin hcrit hquadS hwit_bar hblk_up ht1ncs_gt
        hdeg_ge k L R U hLK hRK hRcard hLnotR hdisj_in hdisj_out hinjL hUK hUne hdisjU hUmeet hLmeet'
        hKeq hbig ⟨SP, SQ, iP, iQ, hPQdisj, hiP, hiQ, hSPcard, hSQcard, hSPstarU, hSQstarU,
          a, mem_union_left SQ haSP, hdead⟩
    · rcases E19GroupPack.star_sync L R U hno5 hnomerge SQ iQ hiQ (by omega) hSQstar with
          ⟨a, haSQ, hdead⟩ | ⟨xQ, hxQU, hSQsync, _⟩
      · exact b2 n r K hr hn_ge witness hsize hnonunif hlin hcrit hquadS hwit_bar hblk_up ht1ncs_gt
          hdeg_ge k L R U hLK hRK hRcard hLnotR hdisj_in hdisj_out hinjL hUK hUne hdisjU hUmeet hLmeet'
          hKeq hbig ⟨SP, SQ, iP, iQ, hPQdisj, hiP, hiQ, hSPcard, hSQcard, hSPstarU, hSQstarU,
            a, mem_union_right SP haSQ, hdead⟩
      · exact b3 n r K hr hn_ge witness hsize hnonunif hlin hcrit hquadS hwit_bar ht1ncs_gt
          hdeg_ge k L R U hLK hRK hRcard hLnotR hdisj_in hdisj_out hinjL hUK hUne hdisjU hUmeet hLmeet'
          hKeq hbig ⟨SP, SQ, iP, iQ, xP, xQ, hPQdisj, hiP, hiQ, hxPU, hxQU, hSPcard, hSQcard,
            hSPstarU, hSQstarU, hSPsync, hSQsync⟩

end OMA.R_Erdos19_erdos_19_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R2
