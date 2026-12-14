import OMAReductions.R_Erdos101_erdos_101_R12_H2_R3_H2_R3

-- Step Erdos101.erdos_101.R12.H2.R3.H2.R3.H1: hypothesis H1 of reduction Erdos101.erdos_101.R12.H2.R3.H2.R3
-- Credit: @YevhenDiachenko0 (retargeted copy; the proof itself is by @PhantasticUniverse, PR 210045)
-- H1 has the same text as hypothesis H1 of reduction Erdos101.erdos_101.R12.H2.R3.H2.R2, proved on main.
-- Source: https://github.com/lefttosolve2/open-math-agents/blob/main/proofs/Erdos101.erdos_101.R12.H2.R3.H2.R2.H1.lean (author @PhantasticUniverse)

/-!
# Proof of Erdos101.erdos_101.R12.H2.R3.H2.R2.H1

Selects a dense subfamily `T ⊆ Q` separated by three parallel lines `f(p) = u * p 0 + v * p 1`:
choose a generic direction `(1, s)` making `f` injective on `U`, pick the orientation
`(1, s)` or `(-1, -s)` carrying at least `|Q| / 2` strictly increasing quadruples,
bucket `U` into `M` rank blocks of size `≤ n / M + 1`, discard quadruples repeating a block
(at most `M * (n / M + 1)^2` by `C_4`-freeness), and pigeonhole over ordered 4-tuples of blocks.
-/

open EuclideanGeometry
open scoped Classical Finset

set_option maxHeartbeats 800000 in
theorem OMA.solution : OMA.R_Erdos101_erdos_101_R12_H2_R3_H2_R3.H1 := by
  intro ρ hρ
  obtain ⟨B, hB_eq⟩ : ∃ B : ℕ, B = Nat.ceil (8 / ρ) + 4 := ⟨_, rfl⟩
  have hB_pos : 0 < B := by omega
  have hB_real : (8 : ℝ) / ρ ≤ (B : ℝ) := by
    have h1 : 8 / ρ ≤ (Nat.ceil (8 / ρ) : ℝ) := Nat.le_ceil _
    have h2 : (Nat.ceil (8 / ρ) : ℝ) ≤ (B : ℝ) := by
      exact_mod_cast (show Nat.ceil (8 / ρ) ≤ B by omega)
    linarith
  let δ : ℝ := ρ / (4 * (B : ℝ) ^ 4)
  have hδ : 0 < δ := by positivity
  let M : ℕ := Nat.ceil (64 * (B : ℝ) / ρ) + 1
  refine ⟨δ, hδ, M, ?_⟩
  intro P0 P1 P2 P3 Q U hM hd01 hd02 hd03 hd12 hd13 hd23 hQmem hQuniq hQdense
  let n : ℕ := U.card
  have hn_pos : 0 < n := by
    have : 1 ≤ M := by omega
    omega
  have hn_ge : 64 * (B : ℝ) / ρ ≤ (n : ℝ) := by
    have h1 : 64 * (B : ℝ) / ρ ≤ (Nat.ceil (64 * (B : ℝ) / ρ) : ℝ) := Nat.le_ceil _
    have h2 : (Nat.ceil (64 * (B : ℝ) / ρ) : ℝ) ≤ (n : ℝ) := by
      exact_mod_cast (show Nat.ceil (64 * (B : ℝ) / ρ) ≤ n by omega)
    linarith
  -- Choose s : ℝ so that p ↦ p 0 + s * p 1 is injective on U.
  let Bad : Finset ℝ :=
    ((U ×ˢ U).filter (fun pq => pq.1 1 ≠ pq.2 1)).image
      (fun pq => (pq.2 0 - pq.1 0) / (pq.1 1 - pq.2 1))
  obtain ⟨s, hs⟩ := Infinite.exists_notMem_finset Bad
  have hg_inj : ∀ p ∈ U, ∀ q ∈ U, p ≠ q → p 0 + s * p 1 ≠ q 0 + s * q 1 := by
    intro p hp q hq hpq heq
    by_cases h1 : p 1 = q 1
    · have h0 : p 0 = q 0 := by rw [h1] at heq; linarith
      apply hpq
      ext i
      fin_cases i
      · exact h0
      · exact h1
    · apply hs
      refine Finset.mem_image.mpr ⟨(p, q),
        Finset.mem_filter.mpr ⟨Finset.mem_product.mpr ⟨hp, hq⟩, h1⟩, ?_⟩
      have hsub : p 1 - q 1 ≠ 0 := sub_ne_zero.mpr h1
      field_simp [hsub]
      linarith
  -- For any q ∈ Q, its 4 points are pairwise distinct and lie in U.
  have hq_pts : ∀ q ∈ Q, q.1 ∈ U ∧ q.2.1 ∈ U ∧ q.2.2.1 ∈ U ∧ q.2.2.2 ∈ U ∧ q.1 ≠ q.2.2.2 := by
    intro q hq
    rcases hQmem q hq with ⟨h0, h1, h2, h3, _⟩
    have hne : q.1 ≠ q.2.2.2 := fun h => Finset.disjoint_left.mp hd03 h0 (h ▸ h3)
    exact ⟨Finset.mem_union_left _ (Finset.mem_union_left _ (Finset.mem_union_left _ h0)),
      Finset.mem_union_left _ (Finset.mem_union_left _ (Finset.mem_union_right _ h1)),
      Finset.mem_union_left _ (Finset.mem_union_right _ h2),
      Finset.mem_union_right _ h3, hne⟩
  -- Pick orientation (u, v) ∈ {(1, s), (-1, -s)} so ≥ |Q| / 2 quadruples have f q.1 < f q.2.2.2.
  let g : ℝ² → ℝ := fun p => p 0 + s * p 1
  let Qpos := Q.filter (fun q => g q.1 < g q.2.2.2)
  let Qneg := Q.filter (fun q => g q.2.2.2 < g q.1)
  have hQsplit : Q.card = Qpos.card + Qneg.card := by
    have hpart : Q = Qpos ∪ Qneg := by
      ext q
      simp only [Finset.mem_union, Qpos, Qneg, Finset.mem_filter]
      constructor
      · intro hq
        have hp := hq_pts q hq
        have hne := hg_inj q.1 hp.1 q.2.2.2 hp.2.2.2.1 hp.2.2.2.2
        rcases lt_or_gt_of_ne hne with hlt | hgt
        · left; exact ⟨hq, hlt⟩
        · right; exact ⟨hq, hgt⟩
      · rintro (⟨hq, _⟩ | ⟨hq, _⟩) <;> exact hq
    have hdisj : Disjoint Qpos Qneg := Finset.disjoint_left.mpr fun q h1 h2 => by
      have a := (Finset.mem_filter.mp h1).2
      have b := (Finset.mem_filter.mp h2).2
      linarith
    rw [hpart, Finset.card_union_of_disjoint hdisj]
  have horient : ∃ (u v : ℝ) (Q1 : Finset (ℝ² × ℝ² × ℝ² × ℝ²)),
      Q1 ⊆ Q ∧ ρ / 2 * (n : ℝ) ^ 2 ≤ (Q1.card : ℝ) ∧
      (∀ p ∈ U, ∀ q ∈ U, p ≠ q → u * p 0 + v * p 1 ≠ u * q 0 + v * q 1) ∧
      (∀ q ∈ Q1,
        let f := fun p : ℝ² => u * p 0 + v * p 1
        f q.1 < f q.2.1 ∧ f q.2.1 < f q.2.2.1 ∧ f q.2.2.1 < f q.2.2.2) := by
    have hmono : ∀ (u v : ℝ) (q : ℝ² × ℝ² × ℝ² × ℝ²), q ∈ Q →
        u * q.1 0 + v * q.1 1 < u * q.2.2.2 0 + v * q.2.2.2 1 →
        let f := fun p : ℝ² => u * p 0 + v * p 1
        f q.1 < f q.2.1 ∧ f q.2.1 < f q.2.2.1 ∧ f q.2.2.1 < f q.2.2.2 := by
      intro u v q hq hlt
      rcases hQmem q hq with ⟨_, _, _, _, t1, t2, ht1, ht12, ht2, hq21, hq221⟩
      have hf21 : u * q.2.1 0 + v * q.2.1 1 =
          (1 - t1) * (u * q.1 0 + v * q.1 1) + t1 * (u * q.2.2.2 0 + v * q.2.2.2 1) := by
        rw [hq21]; simp [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]; ring
      have hf221 : u * q.2.2.1 0 + v * q.2.2.1 1 =
          (1 - t2) * (u * q.1 0 + v * q.1 1) + t2 * (u * q.2.2.2 0 + v * q.2.2.2 1) := by
        rw [hq221]; simp [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]; ring
      refine ⟨by dsimp only; rw [hf21]; nlinarith,
        by dsimp only; rw [hf21, hf221]; nlinarith,
        by dsimp only; rw [hf221]; nlinarith⟩
    by_cases hge : Qneg.card ≤ Qpos.card
    · refine ⟨1, s, Qpos, Finset.filter_subset _ _, ?_, ?_, ?_⟩
      · have h2 : (Q.card : ℝ) ≤ 2 * (Qpos.card : ℝ) := by
          have : Q.card ≤ 2 * Qpos.card := by omega
          exact_mod_cast this
        linarith
      · intro p hp q hq hpq
        simpa [one_mul] using hg_inj p hp q hq hpq
      · intro q hq
        exact hmono 1 s q (Finset.mem_filter.mp hq).1 (by simpa [g] using (Finset.mem_filter.mp hq).2)
    · refine ⟨-1, -s, Qneg, Finset.filter_subset _ _, ?_, ?_, ?_⟩
      · have h2 : (Q.card : ℝ) ≤ 2 * (Qneg.card : ℝ) := by
          have : Q.card ≤ 2 * Qneg.card := by omega
          exact_mod_cast this
        linarith
      · intro p hp q hq hpq heq
        apply hg_inj p hp q hq hpq
        linarith
      · intro q hq
        have hlt : g q.2.2.2 < g q.1 := (Finset.mem_filter.mp hq).2
        exact hmono (-1) (-s) q (Finset.mem_filter.mp hq).1 (by dsimp only [g] at hlt; linarith)
  obtain ⟨u, v, Q1, hQ1_sub, hQ1_ge, hf_inj, hQ1_inc⟩ := horient
  let f : ℝ² → ℝ := fun p => u * p 0 + v * p 1
  -- Rank-based monotone block assignment β : ℝ → Fin B.
  let rank : ℝ → ℕ := fun x => (U.filter (fun p => f p < x)).card
  have hrank_mono : Monotone rank := fun x y hxy =>
    Finset.card_le_card fun _ hp =>
      Finset.mem_filter.mpr ⟨(Finset.mem_filter.mp hp).1, lt_of_lt_of_le (Finset.mem_filter.mp hp).2 hxy⟩
  have hrank_le : ∀ x : ℝ, rank x ≤ n := fun x => Finset.card_filter_le _ _
  let β : ℝ → Fin B := fun x => ⟨min (B - 1) (rank x * B / n), by omega⟩
  have hβ_mono : Monotone β := by
    intro x y hxy
    show min (B - 1) (rank x * B / n) ≤ min (B - 1) (rank y * B / n)
    exact min_le_min_left _ (Nat.div_le_div_right (Nat.mul_le_mul_right B (hrank_mono hxy)))
  -- Each block fiber Fj = {p ∈ U | β (f p) = j} has card ≤ n / B + 1 (since f is injective on U).
  have hfiber_le : ∀ j : Fin B, (U.filter (fun p => β (f p) = j)).card ≤ n / B + 1 := by
    intro j
    let Fj := U.filter (fun p => β (f p) = j)
    change Fj.card ≤ n / B + 1
    by_cases hne : Fj.Nonempty
    · obtain ⟨pmin, hpmin_mem, hpmin_le⟩ := Finset.exists_min_image Fj f hne
      obtain ⟨pmax, hpmax_mem, hpmax_ge⟩ := Finset.exists_max_image Fj f hne
      have hsub_union : Fj ⊆ ((U.filter (fun p => f p < f pmax)) \
          (U.filter (fun p => f p < f pmin))) ∪ {pmax} := by
        intro p hp
        have hpU : p ∈ U := (Finset.mem_filter.mp hp).1
        have hle_max : f p ≤ f pmax := hpmax_ge p hp
        have hge_min : f pmin ≤ f p := hpmin_le p hp
        rcases lt_or_eq_of_le hle_max with hlt | heq
        · exact Finset.mem_union_left _ (Finset.mem_sdiff.mpr
            ⟨Finset.mem_filter.mpr ⟨hpU, hlt⟩, by simp [Finset.mem_filter, not_lt.mpr hge_min]⟩)
        · have hpmaxU : pmax ∈ U := (Finset.mem_filter.mp hpmax_mem).1
          have hpeq : p = pmax := by
            by_contra hne'
            exact hf_inj p hpU pmax hpmaxU hne' heq
          exact Finset.mem_union_right _ (Finset.mem_singleton.mpr hpeq)
      have hle_sum : Fj.card ≤ (rank (f pmax) - rank (f pmin)) + 1 := by
        have h1 := Finset.card_le_card hsub_union
        have h2 := Finset.card_union_le
          ((U.filter (fun p => f p < f pmax)) \ (U.filter (fun p => f p < f pmin))) {pmax}
        have hsub_lt : U.filter (fun p => f p < f pmin) ⊆ U.filter (fun p => f p < f pmax) :=
          fun _ hp => Finset.mem_filter.mpr ⟨(Finset.mem_filter.mp hp).1,
            lt_of_lt_of_le (Finset.mem_filter.mp hp).2 (hpmax_ge pmin hpmin_mem)⟩
        have h3 := Finset.card_sdiff_of_subset hsub_lt
        simp only [Finset.card_singleton] at h2
        dsimp only [rank]
        omega
      have hjmin : min (B - 1) (rank (f pmin) * B / n) = j.val :=
        congrArg Fin.val (Finset.mem_filter.mp hpmin_mem).2
      have hjmax : min (B - 1) (rank (f pmax) * B / n) = j.val :=
        congrArg Fin.val (Finset.mem_filter.mp hpmax_mem).2
      have hdiff_le : rank (f pmax) - rank (f pmin) ≤ n / B := by
        have hrmax_le : rank (f pmax) ≤ n := hrank_le (f pmax)
        have hr_le : rank (f pmin) ≤ rank (f pmax) := hrank_mono (hpmax_ge pmin hpmin_mem)
        by_cases hjm : j.val < B - 1
        · have hdiv_min : rank (f pmin) * B / n = j.val := by omega
          have hdiv_max : rank (f pmax) * B / n = j.val := by omega
          have hlow : j.val * n ≤ rank (f pmin) * B := by
            have := Nat.div_mul_le_self (rank (f pmin) * B) n
            rw [hdiv_min] at this; exact this
          have hhigh : rank (f pmax) * B < (j.val + 1) * n := by
            have := Nat.lt_div_mul_add (a := rank (f pmax) * B) hn_pos
            rw [hdiv_max] at this; linarith
          have hmul : (rank (f pmax) - rank (f pmin)) * B ≤ n := by
            rw [Nat.sub_mul]
            have hstep : (j.val + 1) * n = j.val * n + n := by ring
            exact Nat.sub_le_of_le_add (by linarith)
          exact (Nat.le_div_iff_mul_le hB_pos).mpr hmul
        · have hj_eq : j.val = B - 1 := by omega
          have hdiv_min : B - 1 ≤ rank (f pmin) * B / n := by omega
          have hlow : (B - 1) * n ≤ rank (f pmin) * B := by
            have h1 := Nat.mul_le_mul_right n hdiv_min
            have h2 := Nat.div_mul_le_self (rank (f pmin) * B) n
            omega
          have hmul : (rank (f pmax) - rank (f pmin)) * B ≤ n := by
            rw [Nat.sub_mul]
            have h1 : rank (f pmax) * B ≤ n * B := Nat.mul_le_mul_right B hrmax_le
            have h2 : (B - 1) * n + n = n * B := by
              have hB1 : B - 1 + 1 = B := by omega
              calc (B - 1) * n + n = (B - 1 + 1) * n := by ring
                _ = B * n := by rw [hB1]
                _ = n * B := mul_comm B n
            exact Nat.sub_le_of_le_add (by linarith)
          exact (Nat.le_div_iff_mul_le hB_pos).mpr hmul
      omega
    · rw [Finset.not_nonempty_iff_eq_empty.mp hne]
      simp
  -- Filter out bad quadruples in Q1 that have two points in the same block.
  let Qbad := Q1.filter (fun q =>
    β (f q.1) = β (f q.2.1) ∨ β (f q.2.1) = β (f q.2.2.1) ∨ β (f q.2.2.1) = β (f q.2.2.2))
  let Qgood := Q1 \ Qbad
  -- Bound Qbad.card ≤ B * (n / B + 1)^2 via injective map to same-block ordered pairs.
  have hQbad_card : Qbad.card ≤ B * (n / B + 1) ^ 2 := by
    let P_same := (U ×ˢ U).filter (fun pq => pq.1 ≠ pq.2 ∧ β (f pq.1) = β (f pq.2))
    let pickPair : (ℝ² × ℝ² × ℝ² × ℝ²) → ℝ² × ℝ² := fun q =>
      if β (f q.1) = β (f q.2.1) then (q.1, q.2.1)
      else if β (f q.2.1) = β (f q.2.2.1) then (q.2.1, q.2.2.1)
      else (q.2.2.1, q.2.2.2)
    have hmaps : ∀ q ∈ Qbad, pickPair q ∈ P_same ∧
        (pickPair q).1 ∈ ({q.1, q.2.1, q.2.2.1, q.2.2.2} : Finset ℝ²) ∧
        (pickPair q).2 ∈ ({q.1, q.2.1, q.2.2.1, q.2.2.2} : Finset ℝ²) ∧
        (pickPair q).1 ≠ (pickPair q).2 := by
      intro q hq
      rcases Finset.mem_filter.mp hq with ⟨hq1, hbad⟩
      have hqQ : q ∈ Q := hQ1_sub hq1
      have hpts := hq_pts q hqQ
      have hinc := hQ1_inc q hq1
      dsimp only [pickPair]
      split_ifs with h1 h2
      · have hne : q.1 ≠ q.2.1 := fun h => ne_of_lt hinc.1 (by rw [h])
        exact ⟨Finset.mem_filter.mpr ⟨Finset.mem_product.mpr ⟨hpts.1, hpts.2.1⟩, hne, h1⟩,
          by simp, by simp, hne⟩
      · have hne : q.2.1 ≠ q.2.2.1 := fun h => ne_of_lt hinc.2.1 (by rw [h])
        exact ⟨Finset.mem_filter.mpr ⟨Finset.mem_product.mpr ⟨hpts.2.1, hpts.2.2.1⟩, hne, h2⟩,
          by simp, by simp, hne⟩
      · have h3 : β (f q.2.2.1) = β (f q.2.2.2) := by tauto
        have hne : q.2.2.1 ≠ q.2.2.2 := fun h => ne_of_lt hinc.2.2 (by rw [h])
        exact ⟨Finset.mem_filter.mpr ⟨Finset.mem_product.mpr ⟨hpts.2.2.1, hpts.2.2.2.1⟩, hne, h3⟩,
          by simp, by simp, hne⟩
    have hinj : Set.InjOn pickPair (Qbad : Set _) := by
      intro q hq r hr heq
      have hmq := hmaps q hq
      have hmr := hmaps r hr
      have hpair_sub : ({(pickPair q).1, (pickPair q).2} : Finset ℝ²) ⊆
          ({q.1, q.2.1, q.2.2.1, q.2.2.2} : Finset ℝ²) ∩ ({r.1, r.2.1, r.2.2.1, r.2.2.2} : Finset ℝ²) := by
        intro x hx
        simp only [Finset.mem_insert, Finset.mem_singleton] at hx
        rcases hx with rfl | rfl
        · exact Finset.mem_inter.mpr ⟨hmq.2.1, heq ▸ hmr.2.1⟩
        · exact Finset.mem_inter.mpr ⟨hmq.2.2.1, heq ▸ hmr.2.2.1⟩
      have hcard2 : 2 ≤ (({q.1, q.2.1, q.2.2.1, q.2.2.2} : Finset ℝ²) ∩
          ({r.1, r.2.1, r.2.2.1, r.2.2.2} : Finset ℝ²)).card := by
        have h1 := Finset.card_le_card hpair_sub
        rw [Finset.card_pair hmq.2.2.2] at h1
        exact h1
      exact hQuniq q (hQ1_sub (Finset.mem_filter.mp hq).1) r (hQ1_sub (Finset.mem_filter.mp hr).1) hcard2
    have hQbad_le_P : Qbad.card ≤ P_same.card := by
      rw [← Finset.card_image_of_injOn hinj]
      exact Finset.card_le_card (Finset.image_subset_iff.mpr fun q hq => (hmaps q hq).1)
    have hP_le : P_same.card ≤ ∑ j : Fin B, (U.filter (fun p => β (f p) = j)).card ^ 2 := by
      have hsub : P_same ⊆ Finset.univ.biUnion (fun j : Fin B =>
          (U.filter (fun p => β (f p) = j)) ×ˢ (U.filter (fun p => β (f p) = j))) := by
        intro pq hpq
        rcases Finset.mem_filter.mp hpq with ⟨hprod, _, hβeq⟩
        rcases Finset.mem_product.mp hprod with ⟨hpU, hqU⟩
        exact Finset.mem_biUnion.mpr ⟨β (f pq.1), Finset.mem_univ _,
          Finset.mem_product.mpr ⟨Finset.mem_filter.mpr ⟨hpU, rfl⟩,
            Finset.mem_filter.mpr ⟨hqU, hβeq.symm⟩⟩⟩
      calc P_same.card
          ≤ (Finset.univ.biUnion (fun j : Fin B =>
              (U.filter (fun p => β (f p) = j)) ×ˢ (U.filter (fun p => β (f p) = j)))).card :=
            Finset.card_le_card hsub
        _ ≤ ∑ j : Fin B, ((U.filter (fun p => β (f p) = j)) ×ˢ
              (U.filter (fun p => β (f p) = j))).card := Finset.card_biUnion_le
        _ = ∑ j : Fin B, (U.filter (fun p => β (f p) = j)).card ^ 2 := by
            refine Finset.sum_congr rfl fun j _ => ?_
            rw [Finset.card_product, sq]
    calc Qbad.card
        ≤ P_same.card := hQbad_le_P
      _ ≤ ∑ j : Fin B, (U.filter (fun p => β (f p) = j)).card ^ 2 := hP_le
      _ ≤ ∑ _j : Fin B, (n / B + 1) ^ 2 :=
          Finset.sum_le_sum fun j _ => Nat.pow_le_pow_left (hfiber_le j) 2
      _ = B * (n / B + 1) ^ 2 := by
          rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, smul_eq_mul]
  -- Show (Qgood.card : ℝ) ≥ (ρ / 4) * n^2.
  have hQgood_ge : ρ / 4 * (n : ℝ) ^ 2 ≤ (Qgood.card : ℝ) := by
    have hQbad_real : (Qbad.card : ℝ) ≤ ρ / 4 * (n : ℝ) ^ 2 := by
      have hcast : (Qbad.card : ℝ) ≤ (B : ℝ) * (((n / B : ℕ) : ℝ) + 1) ^ 2 := by
        exact_mod_cast hQbad_card
      have hdiv_le : ((n / B : ℕ) : ℝ) ≤ (n : ℝ) / (B : ℝ) := by
        rw [le_div_iff₀ (by positivity : (0 : ℝ) < (B : ℝ))]
        exact_mod_cast Nat.div_mul_le_self n B
      have hsq : (((n / B : ℕ) : ℝ) + 1) ^ 2 ≤ ((n : ℝ) / (B : ℝ) + 1) ^ 2 := by
        nlinarith [show (0 : ℝ) ≤ ((n / B : ℕ) : ℝ) by positivity]
      have h1 : (Qbad.card : ℝ) ≤ (B : ℝ) * ((n : ℝ) / (B : ℝ) + 1) ^ 2 :=
        hcast.trans (mul_le_mul_of_nonneg_left hsq (by positivity))
      have hB_ne : (B : ℝ) ≠ 0 := by positivity
      have hexpand : (B : ℝ) * ((n : ℝ) / (B : ℝ) + 1) ^ 2 =
          (n : ℝ) ^ 2 / (B : ℝ) + 2 * (n : ℝ) + (B : ℝ) := by
        field_simp [hB_ne]; ring
      rw [hexpand] at h1
      have ht1 : (n : ℝ) ^ 2 / (B : ℝ) ≤ ρ / 8 * (n : ℝ) ^ 2 := by
        rw [div_le_iff₀ (by positivity : (0 : ℝ) < (B : ℝ))]
        have hB8 : 8 ≤ (B : ℝ) * ρ := (div_le_iff₀ hρ).mp hB_real
        nlinarith [sq_nonneg (n : ℝ)]
      have hρn : 64 * (B : ℝ) ≤ (n : ℝ) * ρ := (div_le_iff₀ hρ).mp hn_ge
      have hn1 : (1 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn_pos
      have hB1 : (1 : ℝ) ≤ (B : ℝ) := by exact_mod_cast hB_pos
      have ht2 : 2 * (n : ℝ) ≤ ρ / 16 * (n : ℝ) ^ 2 := by nlinarith
      have ht3 : (B : ℝ) ≤ ρ / 16 * (n : ℝ) ^ 2 := by nlinarith
      linarith
    have hsub : Qbad ⊆ Q1 := Finset.filter_subset _ _
    have hcard_sdiff : Qgood.card = Q1.card - Qbad.card := Finset.card_sdiff_of_subset hsub
    have hcard_le : Qbad.card ≤ Q1.card := Finset.card_le_card hsub
    have hR : (Qgood.card : ℝ) = (Q1.card : ℝ) - (Qbad.card : ℝ) := by
      rw [hcard_sdiff, Nat.cast_sub hcard_le]
    linarith
  -- Pigeonhole over ordered 4-tuples of blocks (b0 < b1 < b2 < b3).
  let Tuples : Finset (Fin B × Fin B × Fin B × Fin B) :=
    Finset.univ.filter (fun t => t.1 < t.2.1 ∧ t.2.1 < t.2.2.1 ∧ t.2.2.1 < t.2.2.2)
  let Qt : (Fin B × Fin B × Fin B × Fin B) → Finset (ℝ² × ℝ² × ℝ² × ℝ²) := fun t =>
    Qgood.filter (fun q =>
      β (f q.1) = t.1 ∧ β (f q.2.1) = t.2.1 ∧ β (f q.2.2.1) = t.2.2.1 ∧ β (f q.2.2.2) = t.2.2.2)
  have hcover : Qgood ⊆ Tuples.biUnion Qt := by
    intro q hq
    have hq1 : q ∈ Q1 := (Finset.mem_sdiff.mp hq).1
    have hnotbad : q ∉ Qbad := (Finset.mem_sdiff.mp hq).2
    have hinc := hQ1_inc q hq1
    have hle1 : β (f q.1) ≤ β (f q.2.1) := hβ_mono (le_of_lt hinc.1)
    have hle2 : β (f q.2.1) ≤ β (f q.2.2.1) := hβ_mono (le_of_lt hinc.2.1)
    have hle3 : β (f q.2.2.1) ≤ β (f q.2.2.2) := hβ_mono (le_of_lt hinc.2.2)
    have hne : β (f q.1) ≠ β (f q.2.1) ∧ β (f q.2.1) ≠ β (f q.2.2.1) ∧ β (f q.2.2.1) ≠ β (f q.2.2.2) := by
      simp only [Qbad, Finset.mem_filter, hq1, true_and, not_or] at hnotbad
      exact hnotbad
    let t := (β (f q.1), β (f q.2.1), β (f q.2.2.1), β (f q.2.2.2))
    exact Finset.mem_biUnion.mpr ⟨t,
      Finset.mem_filter.mpr ⟨Finset.mem_univ _,
        lt_of_le_of_ne hle1 hne.1, lt_of_le_of_ne hle2 hne.2.1, lt_of_le_of_ne hle3 hne.2.2⟩,
      Finset.mem_filter.mpr ⟨hq, rfl, rfl, rfl, rfl⟩⟩
  have hTup_card : Tuples.card ≤ B ^ 4 := by
    calc Tuples.card ≤ (Finset.univ : Finset (Fin B × Fin B × Fin B × Fin B)).card :=
          Finset.card_le_card (Finset.filter_subset _ _)
      _ = B ^ 4 := by simp [Fintype.card_prod]; ring
  have hex_t : ∃ t ∈ Tuples, δ * (n : ℝ) ^ 2 ≤ ((Qt t).card : ℝ) := by
    by_contra hall
    push Not at hall
    have hsum_le : (Qgood.card : ℝ) ≤ ∑ t ∈ Tuples, ((Qt t).card : ℝ) := by
      have h1 : Qgood.card ≤ ∑ t ∈ Tuples, (Qt t).card :=
        (Finset.card_le_card hcover).trans Finset.card_biUnion_le
      exact_mod_cast h1
    have hTne : Tuples.Nonempty := ⟨(⟨0, by omega⟩, ⟨1, by omega⟩, ⟨2, by omega⟩, ⟨3, by omega⟩),
      Finset.mem_filter.mpr ⟨Finset.mem_univ _, by simp [Fin.lt_def], by simp [Fin.lt_def], by simp [Fin.lt_def]⟩⟩
    have hstrict : ∑ t ∈ Tuples, ((Qt t).card : ℝ) < ∑ _t ∈ Tuples, (δ * (n : ℝ) ^ 2) :=
      Finset.sum_lt_sum_of_nonempty hTne hall
    rw [Finset.sum_const, nsmul_eq_mul] at hstrict
    have hTleR : (Tuples.card : ℝ) ≤ (B : ℝ) ^ 4 := by exact_mod_cast hTup_card
    have hprod : (Tuples.card : ℝ) * (δ * (n : ℝ) ^ 2) ≤ ρ / 4 * (n : ℝ) ^ 2 := by
      have hδeq : (B : ℝ) ^ 4 * (δ * (n : ℝ) ^ 2) = ρ / 4 * (n : ℝ) ^ 2 := by
        dsimp only [δ]
        have hB4ne : (B : ℝ) ^ 4 ≠ 0 := by positivity
        field_simp [hB4ne]
      calc (Tuples.card : ℝ) * (δ * (n : ℝ) ^ 2)
          ≤ (B : ℝ) ^ 4 * (δ * (n : ℝ) ^ 2) := mul_le_mul_of_nonneg_right hTleR (by positivity)
        _ = ρ / 4 * (n : ℝ) ^ 2 := hδeq
    linarith only [hQgood_ge, hsum_le, hstrict, hprod]
  obtain ⟨⟨b0, b1, b2, b3⟩, htMem, hQt_ge⟩ := hex_t
  rcases (Finset.mem_filter.mp htMem).2 with ⟨hb01, hb12, hb23⟩
  let T := Qt (b0, b1, b2, b3)
  have hT_sub : T ⊆ Q := ((Finset.filter_subset _ _).trans Finset.sdiff_subset).trans hQ1_sub
  have hT_ne : T.Nonempty := by
    refine Finset.card_pos.mp ?_
    have hpos : (0 : ℝ) < δ * (n : ℝ) ^ 2 := mul_pos hδ (sq_pos_of_pos (Nat.cast_pos.mpr hn_pos))
    exact_mod_cast lt_of_lt_of_le hpos hQt_ge
  -- Extract max of block b_i and min of block b_{i+1} on T to get strict separators a, b, c.
  let S0 := T.image (fun q => f q.1)
  let S1 := T.image (fun q => f q.2.1)
  let S2 := T.image (fun q => f q.2.2.1)
  let S3 := T.image (fun q => f q.2.2.2)
  have hS0_ne : S0.Nonempty := hT_ne.image _
  have hS1_ne : S1.Nonempty := hT_ne.image _
  have hS2_ne : S2.Nonempty := hT_ne.image _
  have hS3_ne : S3.Nonempty := hT_ne.image _
  let a : ℝ := (S0.max' hS0_ne + S1.min' hS1_ne) / 2
  let b : ℝ := (S1.max' hS1_ne + S2.min' hS2_ne) / 2
  let c : ℝ := (S2.max' hS2_ne + S3.min' hS3_ne) / 2
  have hlt_blocks : ∀ x y : ℝ, β x < β y → x < y := by
    intro x y hlt
    by_contra hle
    push Not at hle
    exact not_lt_of_ge (hβ_mono hle) hlt
  have h01_lt : S0.max' hS0_ne < S1.min' hS1_ne := by
    rcases Finset.mem_image.mp (Finset.max'_mem S0 hS0_ne) with ⟨q0, hq0, hq0_eq⟩
    rcases Finset.mem_image.mp (Finset.min'_mem S1 hS1_ne) with ⟨q1, hq1, hq1_eq⟩
    rw [← hq0_eq, ← hq1_eq]
    apply hlt_blocks
    rw [(Finset.mem_filter.mp hq0).2.1, (Finset.mem_filter.mp hq1).2.2.1]
    exact hb01
  have h12_lt : S1.max' hS1_ne < S2.min' hS2_ne := by
    rcases Finset.mem_image.mp (Finset.max'_mem S1 hS1_ne) with ⟨q1, hq1, hq1_eq⟩
    rcases Finset.mem_image.mp (Finset.min'_mem S2 hS2_ne) with ⟨q2, hq2, hq2_eq⟩
    rw [← hq1_eq, ← hq2_eq]
    apply hlt_blocks
    rw [(Finset.mem_filter.mp hq1).2.2.1, (Finset.mem_filter.mp hq2).2.2.2.1]
    exact hb12
  have h23_lt : S2.max' hS2_ne < S3.min' hS3_ne := by
    rcases Finset.mem_image.mp (Finset.max'_mem S2 hS2_ne) with ⟨q2, hq2, hq2_eq⟩
    rcases Finset.mem_image.mp (Finset.min'_mem S3 hS3_ne) with ⟨q3, hq3, hq3_eq⟩
    rw [← hq2_eq, ← hq3_eq]
    apply hlt_blocks
    rw [(Finset.mem_filter.mp hq2).2.2.2.1, (Finset.mem_filter.mp hq3).2.2.2.2]
    exact hb23
  refine ⟨T, hT_sub, hQt_ge, u, v, a, b, c, fun q hq => ?_⟩
  have h0 : f q.1 ≤ S0.max' hS0_ne := Finset.le_max' S0 (f q.1) (Finset.mem_image.mpr ⟨q, hq, rfl⟩)
  have h1l : S1.min' hS1_ne ≤ f q.2.1 := Finset.min'_le S1 (f q.2.1) (Finset.mem_image.mpr ⟨q, hq, rfl⟩)
  have h1u : f q.2.1 ≤ S1.max' hS1_ne := Finset.le_max' S1 (f q.2.1) (Finset.mem_image.mpr ⟨q, hq, rfl⟩)
  have h2l : S2.min' hS2_ne ≤ f q.2.2.1 := Finset.min'_le S2 (f q.2.2.1) (Finset.mem_image.mpr ⟨q, hq, rfl⟩)
  have h2u : f q.2.2.1 ≤ S2.max' hS2_ne := Finset.le_max' S2 (f q.2.2.1) (Finset.mem_image.mpr ⟨q, hq, rfl⟩)
  have h3l : S3.min' hS3_ne ≤ f q.2.2.2 := Finset.min'_le S3 (f q.2.2.2) (Finset.mem_image.mpr ⟨q, hq, rfl⟩)
  exact ⟨by dsimp only [a]; linarith, by dsimp only [a]; linarith,
    by dsimp only [b]; linarith, by dsimp only [b]; linarith,
    by dsimp only [c]; linarith, by dsimp only [c]; linarith⟩
