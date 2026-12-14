import OMAStatements.S_burdzy_twin_peaks_grid
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Data.Fintype.Perm

/-!
Reduction R1 for Burdzy's twin-peaks conjecture on the square grid (`burdzy-twin-peaks-grid`).

In `main`, we prove:
* `chordGain_eq_twoPeakPairCount`: for every `n` and distinct vertices `p ≠ q` on the `n × n`
  grid, adding the single chord `pq` to `grid n` removes `q` from the peak set of any labeling
  whose global maximum is `p` while preserving all other peaks. Consequently, the chord gain
  `chordOnePeakCount n p q - onePeakCount n p` counts *exact* bijective labelings with global
  maximum `p` and peak set `{p, q}`.
* `probFar_eq_interior_add_boundary`: summing the exact chord-gain identity over ordered
  distinct pairs `(p, q)` decomposes `probFar n (1 / (k + 1))` into the interior-interior far
  chord-gain ratio (`interiorFarRatio n k`) plus the boundary-involved far chord-gain ratio
  (`boundaryFarRatio n k`).
* `probFar_antitone`: monotonicity of `probFar n ε` in `ε` reduces `∀ ε > 0` to `ε = 1 / (k + 1)`
  via the squeeze theorem.

This reduces `burdzy-twin-peaks-grid` to two geometric regimes for the chord-gain ratios:
* `H1`: for every `k : ℕ`, the interior-interior far chord-gain ratio tends to `0`;
* `H2`: for every `k : ℕ`, the boundary-involved far chord-gain ratio tends to `0`.
-/

namespace OMA.R_burdzy_twin_peaks_grid_R1

open Filter
open scoped Topology Classical
open OMA.S_burdzy_twin_peaks_grid

def H1 : Prop :=
  let IsGlobalMax {n : ℕ} (f : Labeling n) (p : Fin n × Fin n) : Prop :=
    ∀ v, f v ≤ f p
  let IsUniquePeak {n : ℕ} (G : SimpleGraph (Fin n × Fin n)) (f : Labeling n)
      (p : Fin n × Fin n) : Prop :=
    ∀ v, (∀ w, G.Adj v w → f w < f v) ↔ v = p
  let gridWithChord (n : ℕ) (p q : Fin n × Fin n) : SimpleGraph (Fin n × Fin n) := {
    Adj u v := (grid n).Adj u v ∨ (u ≠ v ∧ ((u = p ∧ v = q) ∨ (u = q ∧ v = p)))
    symm := ⟨fun u v h => by
      rcases h with h | ⟨hne, ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩⟩
      · exact Or.inl (((grid n).adj_comm u v).mp h)
      · exact Or.inr ⟨hne.symm, Or.inr ⟨rfl, rfl⟩⟩
      · exact Or.inr ⟨hne.symm, Or.inl ⟨rfl, rfl⟩⟩⟩
    loopless := ⟨fun u h => by
      rcases h with h | ⟨hne, _⟩
      · exact (grid n).loopless.irrefl u h
      · exact hne rfl⟩ }
  let onePeakCount (n : ℕ) (p : Fin n × Fin n) : ℕ :=
    Nat.card {f : Labeling n // IsGlobalMax f p ∧ IsUniquePeak (grid n) f p}
  let chordOnePeakCount (n : ℕ) (p q : Fin n × Fin n) : ℕ :=
    Nat.card {f : Labeling n // IsGlobalMax f p ∧ IsUniquePeak (gridWithChord n p q) f p}
  let chordGain (n : ℕ) (p q : Fin n × Fin n) : ℕ :=
    chordOnePeakCount n p q - onePeakCount n p
  let IsInterior (n : ℕ) (v : Fin n × Fin n) : Prop :=
    0 < v.1.val ∧ v.1.val + 1 < n ∧ 0 < v.2.val ∧ v.2.val + 1 < n
  let totalChordGain (n : ℕ) : ℝ :=
    ∑ p : Fin n × Fin n, ∑ q : Fin n × Fin n,
      if p ≠ q then (chordGain n p q : ℝ) else 0
  let interiorFarRatio (n k : ℕ) : ℝ :=
    (∑ p : Fin n × Fin n, ∑ q : Fin n × Fin n,
      if p ≠ q ∧ (1 : ℝ) / ((k : ℝ) + 1) < ((grid n).dist p q : ℝ) / n ∧
          IsInterior n p ∧ IsInterior n q
      then (chordGain n p q : ℝ) else 0) / totalChordGain n
  ∀ k : ℕ, Tendsto (fun n : ℕ => interiorFarRatio n k) atTop (𝓝 0)

def H2 : Prop :=
  let IsGlobalMax {n : ℕ} (f : Labeling n) (p : Fin n × Fin n) : Prop :=
    ∀ v, f v ≤ f p
  let IsUniquePeak {n : ℕ} (G : SimpleGraph (Fin n × Fin n)) (f : Labeling n)
      (p : Fin n × Fin n) : Prop :=
    ∀ v, (∀ w, G.Adj v w → f w < f v) ↔ v = p
  let gridWithChord (n : ℕ) (p q : Fin n × Fin n) : SimpleGraph (Fin n × Fin n) := {
    Adj u v := (grid n).Adj u v ∨ (u ≠ v ∧ ((u = p ∧ v = q) ∨ (u = q ∧ v = p)))
    symm := ⟨fun u v h => by
      rcases h with h | ⟨hne, ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩⟩
      · exact Or.inl (((grid n).adj_comm u v).mp h)
      · exact Or.inr ⟨hne.symm, Or.inr ⟨rfl, rfl⟩⟩
      · exact Or.inr ⟨hne.symm, Or.inl ⟨rfl, rfl⟩⟩⟩
    loopless := ⟨fun u h => by
      rcases h with h | ⟨hne, _⟩
      · exact (grid n).loopless.irrefl u h
      · exact hne rfl⟩ }
  let onePeakCount (n : ℕ) (p : Fin n × Fin n) : ℕ :=
    Nat.card {f : Labeling n // IsGlobalMax f p ∧ IsUniquePeak (grid n) f p}
  let chordOnePeakCount (n : ℕ) (p q : Fin n × Fin n) : ℕ :=
    Nat.card {f : Labeling n // IsGlobalMax f p ∧ IsUniquePeak (gridWithChord n p q) f p}
  let chordGain (n : ℕ) (p q : Fin n × Fin n) : ℕ :=
    chordOnePeakCount n p q - onePeakCount n p
  let IsInterior (n : ℕ) (v : Fin n × Fin n) : Prop :=
    0 < v.1.val ∧ v.1.val + 1 < n ∧ 0 < v.2.val ∧ v.2.val + 1 < n
  let totalChordGain (n : ℕ) : ℝ :=
    ∑ p : Fin n × Fin n, ∑ q : Fin n × Fin n,
      if p ≠ q then (chordGain n p q : ℝ) else 0
  let boundaryFarRatio (n k : ℕ) : ℝ :=
    (∑ p : Fin n × Fin n, ∑ q : Fin n × Fin n,
      if p ≠ q ∧ (1 : ℝ) / ((k : ℝ) + 1) < ((grid n).dist p q : ℝ) / n ∧
          ¬ (IsInterior n p ∧ IsInterior n q)
      then (chordGain n p q : ℝ) else 0) / totalChordGain n
  ∀ k : ℕ, Tendsto (fun n : ℕ => boundaryFarRatio n k) atTop (𝓝 0)

theorem main : H1 → H2 → type_of% @OMA.S_burdzy_twin_peaks_grid.main := by
  let IsGlobalMax {n : ℕ} (f : Labeling n) (p : Fin n × Fin n) : Prop :=
    ∀ v, f v ≤ f p
  let IsUniquePeak {n : ℕ} (G : SimpleGraph (Fin n × Fin n)) (f : Labeling n)
      (p : Fin n × Fin n) : Prop :=
    ∀ v, (∀ w, G.Adj v w → f w < f v) ↔ v = p
  let gridWithChord (n : ℕ) (p q : Fin n × Fin n) : SimpleGraph (Fin n × Fin n) := {
    Adj u v := (grid n).Adj u v ∨ (u ≠ v ∧ ((u = p ∧ v = q) ∨ (u = q ∧ v = p)))
    symm := ⟨fun u v h => by
      rcases h with h | ⟨hne, ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩⟩
      · exact Or.inl (((grid n).adj_comm u v).mp h)
      · exact Or.inr ⟨hne.symm, Or.inr ⟨rfl, rfl⟩⟩
      · exact Or.inr ⟨hne.symm, Or.inl ⟨rfl, rfl⟩⟩⟩
    loopless := ⟨fun u h => by
      rcases h with h | ⟨hne, _⟩
      · exact (grid n).loopless.irrefl u h
      · exact hne rfl⟩ }
  let onePeakCount (n : ℕ) (p : Fin n × Fin n) : ℕ :=
    Nat.card {f : Labeling n // IsGlobalMax f p ∧ IsUniquePeak (grid n) f p}
  let chordOnePeakCount (n : ℕ) (p q : Fin n × Fin n) : ℕ :=
    Nat.card {f : Labeling n // IsGlobalMax f p ∧ IsUniquePeak (gridWithChord n p q) f p}
  let chordGain (n : ℕ) (p q : Fin n × Fin n) : ℕ :=
    chordOnePeakCount n p q - onePeakCount n p
  let IsInterior (n : ℕ) (v : Fin n × Fin n) : Prop :=
    0 < v.1.val ∧ v.1.val + 1 < n ∧ 0 < v.2.val ∧ v.2.val + 1 < n
  let totalChordGain (n : ℕ) : ℝ :=
    ∑ p : Fin n × Fin n, ∑ q : Fin n × Fin n,
      if p ≠ q then (chordGain n p q : ℝ) else 0
  let interiorFarRatio (n k : ℕ) : ℝ :=
    (∑ p : Fin n × Fin n, ∑ q : Fin n × Fin n,
      if p ≠ q ∧ (1 : ℝ) / ((k : ℝ) + 1) < ((grid n).dist p q : ℝ) / n ∧
          IsInterior n p ∧ IsInterior n q
      then (chordGain n p q : ℝ) else 0) / totalChordGain n
  let boundaryFarRatio (n k : ℕ) : ℝ :=
    (∑ p : Fin n × Fin n, ∑ q : Fin n × Fin n,
      if p ≠ q ∧ (1 : ℝ) / ((k : ℝ) + 1) < ((grid n).dist p q : ℝ) / n ∧
          ¬ (IsInterior n p ∧ IsInterior n q)
      then (chordGain n p q : ℝ) else 0) / totalChordGain n

  have globalMax_lt {n : ℕ} {f : Labeling n} {p w : Fin n × Fin n}
      (hp : IsGlobalMax f p) (hne : w ≠ p) : f w < f p :=
    lt_of_le_of_ne (hp w) (fun h => hne (f.injective h))

  have globalMax_unique {n : ℕ} {f : Labeling n} {p p' : Fin n × Fin n}
      (hp : IsGlobalMax f p) (hp' : IsGlobalMax f p') : p = p' :=
    f.injective (le_antisymm (hp' p) (hp p'))

  have globalMax_mem_peaks {n : ℕ} {f : Labeling n} {p : Fin n × Fin n}
      (hp : IsGlobalMax f p) : p ∈ peaks f := by
    intro w hadj
    exact globalMax_lt hp ((grid n).ne_of_adj hadj).symm

  have exists_globalMax {n : ℕ} (f : Labeling n) (hne : Nonempty (Fin n × Fin n)) :
      ∃ p : Fin n × Fin n, IsGlobalMax f p := by
    have huniv : (Finset.univ : Finset (Fin n × Fin n)).Nonempty := Finset.univ_nonempty_iff.mpr hne
    obtain ⟨p, _, hp⟩ := Finset.exists_max_image Finset.univ f huniv
    exact ⟨p, fun v => hp v (Finset.mem_univ v)⟩

  have isUniquePeak_iff_peaks_eq {n : ℕ} {f : Labeling n} {p : Fin n × Fin n} :
      IsUniquePeak (grid n) f p ↔ peaks f = {p} := by
    constructor
    · intro h
      ext v
      exact h v
    · intro h v
      have hv : v ∈ peaks f ↔ v ∈ ({p} : Set (Fin n × Fin n)) := by rw [h]
      simpa [peaks] using hv

  have chordGain_eq_twoPeakPairCount {n : ℕ} {p q : Fin n × Fin n} (hpq : p ≠ q) :
      chordGain n p q = Nat.card {f : Labeling n // IsGlobalMax f p ∧ peaks f = {p, q}} := by
    classical
    let A : Finset (Labeling n) :=
      Finset.univ.filter (fun f => IsGlobalMax f p ∧ IsUniquePeak (grid n) f p)
    let B : Finset (Labeling n) :=
      Finset.univ.filter (fun f => IsGlobalMax f p ∧ peaks f = {p, q})
    let C : Finset (Labeling n) :=
      Finset.univ.filter (fun f => IsGlobalMax f p ∧ IsUniquePeak (gridWithChord n p q) f p)
    have hA : onePeakCount n p = A.card := by
      simp [onePeakCount, A, Nat.card_eq_fintype_card, Fintype.card_subtype]
    have hC : chordOnePeakCount n p q = C.card := by
      simp [chordOnePeakCount, C, Nat.card_eq_fintype_card, Fintype.card_subtype]
    have hB : Nat.card {f : Labeling n // IsGlobalMax f p ∧ peaks f = {p, q}} = B.card := by
      simp [B, Nat.card_eq_fintype_card, Fintype.card_subtype]
    have hdisj : Disjoint A B := by
      rw [Finset.disjoint_left]
      intro f hfA hfB
      simp only [A, B, Finset.mem_filter, Finset.mem_univ, true_and] at hfA hfB
      have hq_mem : q ∈ peaks f := by rw [hfB.2]; simp
      have hqp : q = p := (hfA.2 q).mp hq_mem
      exact hpq hqp.symm
    have hunion : C = A ∪ B := by
      ext f
      simp only [C, A, B, Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and]
      constructor
      · rintro ⟨hmax, huniq⟩
        have hp_mem : p ∈ peaks f := globalMax_mem_peaks hmax
        have hsub : peaks f ⊆ {p, q} := by
          intro v hv
          by_cases hvq : v = q
          · simp [hvq]
          · have hv_chord : ∀ w, (gridWithChord n p q).Adj v w → f w < f v := by
              intro w hadj
              rcases hadj with hgrid | ⟨hne, ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩⟩
              · exact hv w hgrid
              · exact globalMax_lt hmax hne.symm
              · exact absurd rfl hvq
            have hvp : v = p := (huniq v).mp hv_chord
            simp [hvp]
        by_cases hq_mem : q ∈ peaks f
        · right
          refine ⟨hmax, Set.Subset.antisymm hsub ?_⟩
          intro v hv
          rcases hv with rfl | rfl
          · exact hp_mem
          · exact hq_mem
        · left
          refine ⟨hmax, isUniquePeak_iff_peaks_eq.mpr (Set.Subset.antisymm ?_ ?_)⟩
          · intro v hv
            rcases hsub hv with rfl | rfl
            · rfl
            · exact absurd hv hq_mem
          · intro v hv
            rcases hv with rfl
            exact hp_mem
      · rintro (⟨hmax, huniq⟩ | ⟨hmax, hpeaks⟩)
        · refine ⟨hmax, fun v => ⟨fun hv => ?_, fun hvp => ?_⟩⟩
          · exact (huniq v).mp (fun w hw => hv w (Or.inl hw))
          · rw [hvp]
            intro w hadj
            exact globalMax_lt hmax ((gridWithChord n p q).ne_of_adj hadj).symm
        · refine ⟨hmax, fun v => ⟨fun hv => ?_, fun hvp => ?_⟩⟩
          · have hv_mem : v ∈ peaks f := fun w hw => hv w (Or.inl hw)
            rw [hpeaks] at hv_mem
            rcases hv_mem with hv_eq | hv_eq
            · exact hv_eq
            · subst hv_eq
              have hlt : f p < f v := hv p (Or.inr ⟨hpq.symm, Or.inr ⟨rfl, rfl⟩⟩)
              exact absurd hlt (not_lt_of_ge (hmax v))
          · rw [hvp]
            intro w hadj
            exact globalMax_lt hmax ((gridWithChord n p q).ne_of_adj hadj).symm
    simp only [chordGain]
    rw [hC, hA, hB, hunion, Finset.card_union_of_disjoint hdisj]
    omega

  have hasTwoPeaks_iff_exists_unique_pair {n : ℕ} (f : Labeling n) :
      HasTwoPeaks f ↔ ∃ p q : Fin n × Fin n, p ≠ q ∧ IsGlobalMax f p ∧ peaks f = {p, q} := by
    constructor
    · intro htwo
      have hne_peaks : (peaks f).Nonempty := by
        by_contra hempty
        rw [Set.not_nonempty_iff_eq_empty] at hempty
        simp [HasTwoPeaks, hempty] at htwo
      obtain ⟨v0, _⟩ := hne_peaks
      obtain ⟨p, hp⟩ := exists_globalMax f ⟨v0⟩
      have hp_mem : p ∈ peaks f := globalMax_mem_peaks hp
      have hdiff_card : (peaks f \ {p}).ncard = 1 := by
        have h := Set.ncard_sdiff_singleton_add_one hp_mem (Set.toFinite (peaks f))
        rw [HasTwoPeaks] at htwo
        omega
      obtain ⟨q, hq_eq⟩ := Set.ncard_eq_one.mp hdiff_card
      have hq_mem : q ∈ peaks f \ {p} := by rw [hq_eq]; simp
      have hpq : p ≠ q := fun h => hq_mem.2 (by simp [h])
      refine ⟨p, q, hpq, hp, ?_⟩
      ext v
      by_cases hvp : v = p
      · subst hvp; simp [hp_mem]
      · have hv_iff : v ∈ peaks f \ {p} ↔ v = q := by rw [hq_eq]; simp
        simpa [hvp] using hv_iff
    · rintro ⟨p, q, hpq, _, hpeaks⟩
      rw [HasTwoPeaks, hpeaks, Set.ncard_pair hpq]

  have peaksApart_iff_of_peaks_eq {n : ℕ} {f : Labeling n} {p q : Fin n × Fin n} {ε : ℝ}
      (hpq : p ≠ q) (hpeaks : peaks f = {p, q}) :
      PeaksApart ε f ↔ ε < ((grid n).dist p q : ℝ) / n := by
    constructor
    · rintro ⟨a, ha, b, hb, hab, hdist⟩
      rw [hpeaks] at ha hb
      rcases ha with rfl | rfl <;> rcases hb with rfl | rfl
      · exact absurd rfl hab
      · exact hdist
      · simpa [SimpleGraph.dist_comm] using hdist
      · exact absurd rfl hab
    · intro hdist
      refine ⟨p, ?_, q, ?_, hpq, hdist⟩
      · rw [hpeaks]; simp
      · rw [hpeaks]; simp

  have card_filter_hasTwoPeaks_eq_sum {n : ℕ} (P : (Fin n × Fin n) → (Fin n × Fin n) → Prop)
      (Q : Labeling n → Prop)
      (hPQ : ∀ f p q, p ≠ q → IsGlobalMax f p → peaks f = {p, q} → (Q f ↔ P p q)) :
      Nat.card {f : Labeling n // HasTwoPeaks f ∧ Q f} =
        ∑ p : Fin n × Fin n, ∑ q : Fin n × Fin n,
          if p ≠ q ∧ P p q then chordGain n p q else 0 := by
    classical
    let S : Finset (Labeling n) := Finset.univ.filter (fun f => HasTwoPeaks f ∧ Q f)
    let pairs : Finset ((Fin n × Fin n) × (Fin n × Fin n)) :=
      Finset.univ.filter (fun pq => pq.1 ≠ pq.2 ∧ P pq.1 pq.2)
    let bucket : (Fin n × Fin n) × (Fin n × Fin n) → Finset (Labeling n) := fun pq =>
      Finset.univ.filter (fun f => IsGlobalMax f pq.1 ∧ peaks f = {pq.1, pq.2})
    have hS_eq : S = pairs.biUnion bucket := by
      ext f
      simp only [S, pairs, bucket, Finset.mem_biUnion, Finset.mem_filter, Finset.mem_univ, true_and]
      constructor
      · rintro ⟨htwo, hQ⟩
        obtain ⟨p, q, hpq, hmax, hpeaks⟩ := (hasTwoPeaks_iff_exists_unique_pair f).mp htwo
        exact ⟨(p, q), ⟨hpq, (hPQ f p q hpq hmax hpeaks).mp hQ⟩, hmax, hpeaks⟩
      · rintro ⟨⟨p, q⟩, ⟨hpq, hP⟩, hmax, hpeaks⟩
        refine ⟨(hasTwoPeaks_iff_exists_unique_pair f).mpr ⟨p, q, hpq, hmax, hpeaks⟩,
          (hPQ f p q hpq hmax hpeaks).mpr hP⟩
    have hdisj : Set.PairwiseDisjoint (pairs : Set ((Fin n × Fin n) × (Fin n × Fin n))) bucket := by
      intro pq1 hpq1 pq2 hpq2 hne
      change Disjoint (bucket pq1) (bucket pq2)
      rw [Finset.disjoint_left]
      intro f hf1 hf2
      simp only [pairs, Finset.mem_coe, Finset.mem_filter, Finset.mem_univ, true_and] at hpq1 hpq2
      simp only [bucket, Finset.mem_filter, Finset.mem_univ, true_and] at hf1 hf2
      have h1 : pq1.1 = pq2.1 := globalMax_unique hf1.1 hf2.1
      have hset : ({pq1.1, pq1.2} : Set (Fin n × Fin n)) = {pq2.1, pq2.2} :=
        hf1.2.symm.trans hf2.2
      have hq2_in : pq1.2 ∈ ({pq2.1, pq2.2} : Set (Fin n × Fin n)) := by
        rw [← hset]; simp
      rcases hq2_in with h12 | h22
      · exact hpq1.1 (h1.trans h12.symm)
      · exact hne (Prod.ext h1 h22)
    have hcard : Nat.card {f : Labeling n // HasTwoPeaks f ∧ Q f} = S.card := by
      simp [S, Nat.card_eq_fintype_card, Fintype.card_subtype]
    rw [hcard, hS_eq, Finset.card_biUnion hdisj]
    have hbucket_card : ∀ pq ∈ pairs, (bucket pq).card = chordGain n pq.1 pq.2 := by
      intro pq hpq
      simp only [pairs, Finset.mem_filter, Finset.mem_univ, true_and] at hpq
      rw [chordGain_eq_twoPeakPairCount hpq.1]
      simp [bucket, Nat.card_eq_fintype_card, Fintype.card_subtype]
    rw [Finset.sum_congr rfl hbucket_card, Finset.sum_filter, Fintype.sum_prod_type]

  have card_twoPeaks_eq_totalChordGain (n : ℕ) :
      (Nat.card {f : Labeling n // HasTwoPeaks f} : ℝ) = totalChordGain n := by
    classical
    have h1 : Nat.card {f : Labeling n // HasTwoPeaks f} =
        Nat.card {f : Labeling n // HasTwoPeaks f ∧ True} := by
      refine Nat.card_congr ⟨fun x => ⟨x.1, x.2, trivial⟩, fun x => ⟨x.1, x.2.1⟩, ?_, ?_⟩ <;>
        intro x <;> rfl
    rw [h1, card_filter_hasTwoPeaks_eq_sum (fun _ _ => True) (fun _ => True)
      (fun _ _ _ _ _ _ => Iff.rfl)]
    simp only [and_true, totalChordGain, Nat.cast_sum, Nat.cast_ite, Nat.cast_zero]

  have probFar_eq_interior_add_boundary (n k : ℕ) :
      probFar n (1 / ((k : ℝ) + 1)) = interiorFarRatio n k + boundaryFarRatio n k := by
    classical
    rw [probFar, card_twoPeaks_eq_totalChordGain]
    have hnum := card_filter_hasTwoPeaks_eq_sum
      (n := n)
      (fun p q => (1 : ℝ) / ((k : ℝ) + 1) < ((grid n).dist p q : ℝ) / n)
      (PeaksApart (1 / ((k : ℝ) + 1)))
      (fun _ _ _ hpq _ hpeaks => peaksApart_iff_of_peaks_eq hpq hpeaks)
    rw [hnum]
    simp only [interiorFarRatio, boundaryFarRatio]
    rw [← add_div]
    congr 1
    rw [Nat.cast_sum, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun p _ => ?_
    rw [Nat.cast_sum, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun q _ => ?_
    by_cases hpq : p ≠ q
    · by_cases hdist : (1 : ℝ) / ((k : ℝ) + 1) < ((grid n).dist p q : ℝ) / n
      · by_cases hint : IsInterior n p ∧ IsInterior n q
        · rw [if_pos ⟨hpq, hdist⟩, if_pos ⟨hpq, hdist, hint⟩, if_neg (by tauto)]
          simp
        · rw [if_pos ⟨hpq, hdist⟩, if_neg (by tauto), if_pos ⟨hpq, hdist, hint⟩]
          simp
      · rw [if_neg (by tauto), if_neg (by tauto), if_neg (by tauto)]
        simp
    · rw [if_neg (by tauto), if_neg (by tauto), if_neg (by tauto)]
      simp

  have probFar_nonneg (n : ℕ) (ε : ℝ) : 0 ≤ probFar n ε := by
    unfold probFar
    positivity

  have probFar_antitone (n : ℕ) {ε₁ ε₂ : ℝ} (hε : ε₁ ≤ ε₂) :
      probFar n ε₂ ≤ probFar n ε₁ := by
    classical
    unfold probFar
    apply div_le_div_of_nonneg_right _ (Nat.cast_nonneg _)
    exact_mod_cast
      (Nat.card_le_card_of_injective
        (fun x : {f : Labeling n // HasTwoPeaks f ∧ PeaksApart ε₂ f} =>
          (⟨x.1, x.2.1, by
            rcases x.2.2 with ⟨p, hp, q, hq, hpq, hdist⟩
            exact ⟨p, hp, q, hq, hpq, lt_of_le_of_lt hε hdist⟩⟩ :
            {f : Labeling n // HasTwoPeaks f ∧ PeaksApart ε₁ f}))
        (fun x y h => Subtype.ext (by simpa using congrArg Subtype.val h)))

  intro h1 h2 ε hε
  obtain ⟨k, hk⟩ := exists_nat_one_div_lt hε
  have hsum : Tendsto (fun n : ℕ => probFar n (1 / ((k : ℝ) + 1))) atTop (𝓝 0) := by
    have hadd : Tendsto (fun n : ℕ => interiorFarRatio n k + boundaryFarRatio n k) atTop
        (𝓝 (0 + 0)) := (h1 k).add (h2 k)
    rw [zero_add] at hadd
    exact hadd.congr (fun n => (probFar_eq_interior_add_boundary n k).symm)
  exact tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hsum
    (fun n => probFar_nonneg n ε)
    (fun n => probFar_antitone n (le_of_lt hk))

end OMA.R_burdzy_twin_peaks_grid_R1
