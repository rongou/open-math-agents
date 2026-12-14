import OMAReductions.R_arxiv_2010_11112_R1

/-!
# Proof of Step H1 of `arxiv-2010.11112.R1`

For `n = 2` variables and any degree `d : ℕ`, the monomial graph `G₂(d)` is
isomorphic to the path on `0, 1, ..., d`, where two exponent vectors are
adjacent iff their first coordinates differ by `1`. Both the domination number
`gamma 2 d` and the independent domination number `indDom 2 d` equal
`d / 3 + 1`.
-/

namespace OMA.ProofArxiv201011112R1H1

open OMA.S_arxiv_2010_11112

private def q0 (d x : ℕ) : Fin 2 → ℕ :=
  fun i => if i = 0 then x else d - x

private lemma q1 (d x : ℕ) : q0 d x 0 = x := rfl

private lemma q2 (d x : ℕ) : q0 d x 1 = d - x := rfl

private lemma q3 {d : ℕ} {v : Fin 2 → ℕ} :
    v ∈ verts 2 d ↔ v 0 ≤ d ∧ v 1 = d - v 0 := by
  simp only [verts, Finset.mem_filter, Fintype.mem_piFinset, Finset.mem_range,
    Fin.forall_fin_two, Fin.sum_univ_two]
  omega

private lemma q4 {d x : ℕ} (hx : x ≤ d) : q0 d x ∈ verts 2 d := by
  rw [q3]
  simp [q1, q2, hx]

private lemma q5 {d : ℕ} {v : Fin 2 → ℕ} (hv : v ∈ verts 2 d) :
    v = q0 d (v 0) := by
  have hv' := q3.mp hv
  funext i
  fin_cases i
  · rfl
  · simp [q0, hv'.2]

private lemma q6 {d : ℕ} {u v : Fin 2 → ℕ} (hu : u ∈ verts 2 d) (hv : v ∈ verts 2 d) :
    adj 2 d u v ↔ (u 0 + 1 = v 0 ∨ v 0 + 1 = u 0) := by
  have hu' := q3.mp hu
  have hv' := q3.mp hv
  unfold adj
  rw [Fin.sum_univ_two, hu'.2, hv'.2]
  omega

private def q7 (d : ℕ) : Finset (Fin 2 → ℕ) :=
  (Finset.range (d / 3 + 1)).image (fun k => q0 d (min d (3 * k + 1)))

private lemma q8 (d : ℕ) : q7 d ⊆ verts 2 d := by
  intro u hu
  rcases Finset.mem_image.mp hu with ⟨k, -, rfl⟩
  exact q4 (min_le_left d _)

private lemma q9 (d : ℕ) : IsDominating 2 d (q7 d) := by
  refine ⟨q8 d, fun v hv => ?_⟩
  have hv0 : v 0 ≤ d := (q3.mp hv).1
  let k := v 0 / 3
  have hk : k ∈ Finset.range (d / 3 + 1) := by
    rw [Finset.mem_range]
    dsimp [k]
    omega
  let u := q0 d (min d (3 * k + 1))
  have huD : u ∈ q7 d := Finset.mem_image.mpr ⟨k, hk, rfl⟩
  have huV : u ∈ verts 2 d := q8 d huD
  have hu0 : u 0 = min d (3 * (v 0 / 3) + 1) := rfl
  by_cases heq : u 0 = v 0
  · left
    have huv : u = v := by
      rw [q5 huV, q5 hv, heq]
    exact huv ▸ huD
  · right
    refine ⟨u, huD, (q6 huV hv).mpr ?_⟩
    omega

private lemma q10 (d : ℕ) : IsIndep 2 d (q7 d) := by
  intro u hu v hv hadj
  have huV : u ∈ verts 2 d := q8 d hu
  have hvV : v ∈ verts 2 d := q8 d hv
  rcases Finset.mem_image.mp hu with ⟨i, hi, rfl⟩
  rcases Finset.mem_image.mp hv with ⟨j, hj, rfl⟩
  rw [Finset.mem_range] at hi hj
  rw [q6 huV hvV] at hadj
  simp only [q1] at hadj
  omega

private lemma q11 (d : ℕ) : (q7 d).card ≤ d / 3 + 1 := by
  unfold q7
  exact le_trans Finset.card_image_le (by simp)

private def q12 (u : Fin 2 → ℕ) : Finset ℕ :=
  {u 0 - 1, u 0, u 0 + 1}

private lemma q13 (u : Fin 2 → ℕ) : (q12 u).card ≤ 3 := by
  unfold q12
  exact le_trans (Finset.card_insert_le _ _)
    (Nat.succ_le_succ (le_trans (Finset.card_insert_le _ _) (by simp)))

private lemma q14 {d : ℕ} {D : Finset (Fin 2 → ℕ)}
    (hD : IsDominating 2 d D) : d / 3 + 1 ≤ D.card := by
  have hcov : Finset.range (d + 1) ⊆ D.biUnion q12 := by
    intro x hx
    rw [Finset.mem_range] at hx
    have hxv : q0 d x ∈ verts 2 d := q4 (by omega)
    rcases hD.2 (q0 d x) hxv with hin | ⟨u, huD, hadj⟩
    · refine Finset.mem_biUnion.mpr ⟨q0 d x, hin, ?_⟩
      simp [q12, q1]
    · have huV : u ∈ verts 2 d := hD.1 huD
      have hd : u 0 + 1 = x ∨ x + 1 = u 0 := by
        simpa [q1] using (q6 huV hxv).mp hadj
      refine Finset.mem_biUnion.mpr ⟨u, huD, ?_⟩
      simp only [q12, Finset.mem_insert, Finset.mem_singleton]
      omega
  have h1 : d + 1 ≤ (D.biUnion q12).card := by
    simpa using Finset.card_le_card hcov
  have h2 : (D.biUnion q12).card ≤ ∑ u ∈ D, (q12 u).card :=
    Finset.card_biUnion_le
  have h3 : ∑ u ∈ D, (q12 u).card ≤ ∑ _u ∈ D, 3 :=
    Finset.sum_le_sum (fun u _ => q13 u)
  have h4 : ∑ _u ∈ D, 3 = 3 * D.card := by
    simp [mul_comm]
  omega

theorem q15 : OMA.R_arxiv_2010_11112_R1.H1 := by
  intro d
  have hind_le : indDom 2 d ≤ d / 3 + 1 := by
    have hex : (q7 d).card ∈
        {k | ∃ D : Finset (Fin 2 → ℕ), IsDominating 2 d D ∧ IsIndep 2 d D ∧ D.card = k} :=
      ⟨q7 d, q9 d, q10 d, rfl⟩
    exact le_trans (Nat.sInf_le hex) (q11 d)
  have hgam_ge : d / 3 + 1 ≤ gamma 2 d := by
    have hne : {k | ∃ D : Finset (Fin 2 → ℕ), IsDominating 2 d D ∧ D.card = k}.Nonempty :=
      ⟨(q7 d).card, q7 d, q9 d, rfl⟩
    rcases Nat.sInf_mem hne with ⟨D, hD, hcard⟩
    change d / 3 + 1 ≤ sInf {k | ∃ D : Finset (Fin 2 → ℕ), IsDominating 2 d D ∧ D.card = k}
    rw [← hcard]
    exact q14 hD
  have hgam_le_ind : gamma 2 d ≤ indDom 2 d := by
    have hne : {k | ∃ D : Finset (Fin 2 → ℕ), IsDominating 2 d D ∧ IsIndep 2 d D ∧ D.card = k}.Nonempty :=
      ⟨(q7 d).card, q7 d, q9 d, q10 d, rfl⟩
    rcases Nat.sInf_mem hne with ⟨D, hD, _, hcard⟩
    have hmem : D.card ∈ {k | ∃ D : Finset (Fin 2 → ℕ), IsDominating 2 d D ∧ D.card = k} :=
      ⟨D, hD, rfl⟩
    calc
      gamma 2 d ≤ D.card := Nat.sInf_le hmem
      _ = indDom 2 d := hcard
  omega

end OMA.ProofArxiv201011112R1H1

theorem OMA.solution : OMA.R_arxiv_2010_11112_R1.H1 :=
  OMA.ProofArxiv201011112R1H1.q15
