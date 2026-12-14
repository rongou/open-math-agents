import OMAReductions.R_mo_373240_R1

/-!
Proof of `OMA.R_mo_373240_R1.H3` for `mo-373240` (Vilhelm Agdur, noise in the
proposer-optimal stable matching).

The proof establishes the triangle-witness lower bound at a single time slice:
1. Deterministic McVitie-Wilson Gale-Shapley shows `partner p` is proposer-optimal
   (hence stable) and bounds the expected total proposer rank `avg totalProposals`
   by `n * (1 + log n)` via the deferred-decision coupon collector recursion.
2. Continuous i.i.d. uniform coupling on `(Fin n × Fin n) → (ℝ × ℝ)` identifies
   `avg totalProposals / (n + 1)` and `avg totalManRanks / (n + 1)` with the
   expected matched sums `E[X]` and `E[Y]`.
3. Pittel stability integration over all `n!` matchings (using `Measure.pi_pi`
   on off-diagonal blocking pairs and exact simplex-sum / Gamma-tail bounds)
   shows `P(X ≤ (1 - ε) log n) → 0` and
   `P((1 - ε) log n ≤ X ≤ √n ∧ Y ≥ (1 + 2ε) n / log n) → 0`, yielding
   `limsup (log n / n^2) * avg totalManRanks ≤ 1 + 3ε` for every `ε ∈ (0, 1/4)`.
4. Exact uniform-rank decomposition of `energy k` (upper bound `≤ 4/3 + o(1)` and
   positive lower bound `≥ 1/8` eventually), the pointwise bound `max 0 t ≥ t`
   on `mass k` giving `mass k ≥ 1/2 - o(1)`, and the spectral limit
   `eigen k ^ (2 * (ticks (k + 2) c / 2)) → exp (-2c)` close `H3`.
-/

namespace OMA.Proof_mo_373240_R1_H3

open OMA.S_mo_373240 OMA.R_mo_373240_R1 Filter MeasureTheory
open scoped Topology BigOperators ENNReal

private noncomputable def totalProposals {n : ℕ} (p : Profile n) : ℝ :=
  ∑ i : Fin n, (((p.1 i (partner p i)).1 + 1 : ℕ) : ℝ)

private noncomputable def totalManRanks {n : ℕ} (p : Profile n) : ℝ :=
  ∑ j : Fin n, (((p.2 j ((partner p).symm j)).1 + 1 : ℕ) : ℝ)

-- Section 1: Gale-Shapley proposer-optimality and coupon collector bound

private def isMatched {n : ℕ} (engaged : Fin n → Option (Fin n)) (i : Fin n) : Prop :=
  ∃ j : Fin n, engaged j = some i

private structure GSState (n : ℕ) where
  hist : Fin n → List (Fin n)
  engaged : Fin n → Option (Fin n)

private def compatOne {n : ℕ} (L : List (Fin n)) (π : Matching n) : Prop :=
  ∀ (r : ℕ) (hr : r < L.length) (hrn : r < n), π.symm ⟨r, hrn⟩ = L[r]'hr

private noncomputable def compat {n : ℕ} (hist : Fin n → List (Fin n)) : Finset (Fin n → Matching n) := by
  classical
  exact Finset.univ.filter fun W => ∀ i : Fin n, compatOne (hist i) (W i)

private def validGS {n : ℕ} (M : Fin n → Matching n) (st : GSState n) : Prop :=
  (∀ i, (st.hist i).Nodup) ∧
  (∀ i, (st.hist i).length ≤ n) ∧
  (∀ j i, st.engaged j = some i →
    ∃ hpos : 0 < (st.hist i).length, (st.hist i)[(st.hist i).length - 1]'(by omega) = j) ∧
  (∀ j₁ j₂ i, st.engaged j₁ = some i → st.engaged j₂ = some i → j₁ = j₂) ∧
  (∀ i j, j ∈ st.hist i → ∃ i', st.engaged j = some i' ∧ M j i' ≤ M j i)

private lemma validGS_unmatched_lt {n : ℕ} {M : Fin n → Matching n} {st : GSState n}
    (hv : validGS M st) {i : Fin n} (hi : ¬ isMatched st.engaged i) :
    (st.hist i).length < n := by
  rcases hv with ⟨hnodup, hlen, -, hinj, hprop⟩
  by_contra hge
  have heq : (st.hist i).length = n := le_antisymm (hlen i) (by omega)
  have hall_mem : ∀ j : Fin n, j ∈ st.hist i := by
    have hcard : (st.hist i).toFinset.card = n := by
      rw [List.toFinset_card_of_nodup (hnodup i), heq]
    have htop : (st.hist i).toFinset = Finset.univ :=
      Finset.eq_univ_of_card _ (by rwa [Fintype.card_fin])
    intro j
    exact List.mem_toFinset.mp (htop ▸ Finset.mem_univ j)
  have hall_eng : ∀ j : Fin n, ∃ i', st.engaged j = some i' := fun j =>
    let ⟨i', h1, _⟩ := hprop i j (hall_mem j); ⟨i', h1⟩
  let f : Fin n → Fin n := fun j => (hall_eng j).choose
  have hf_eq : ∀ j, st.engaged j = some (f j) := fun j => (hall_eng j).choose_spec
  have hf_inj : Function.Injective f := fun j₁ j₂ h => hinj j₁ j₂ (f j₁) (hf_eq j₁) (h ▸ hf_eq j₂)
  have hf_surj : Function.Surjective f := Finite.injective_iff_surjective.mp hf_inj
  obtain ⟨j, hj⟩ := hf_surj i
  exact hi ⟨j, by rw [hf_eq j, hj]⟩

private noncomputable def firstUnmatched {n : ℕ} (engaged : Fin n → Option (Fin n)) : Option (Fin n) := by
  classical
  let U : Finset (Fin n) := Finset.univ.filter fun i => ¬ isMatched engaged i
  exact if h : U.Nonempty then some (U.min' h) else none

private lemma firstUnmatched_none_iff {n : ℕ} (engaged : Fin n → Option (Fin n)) :
    firstUnmatched engaged = none ↔ ∀ i : Fin n, isMatched engaged i := by
  classical
  unfold firstUnmatched
  dsimp only
  split_ifs with h
  · simp only [false_iff]
    rcases h with ⟨i, hi⟩
    push Not
    exact ⟨i, (Finset.mem_filter.mp hi).2⟩
  · simp only [true_iff]
    intro i
    by_contra hnot
    exact h ⟨i, Finset.mem_filter.mpr ⟨Finset.mem_univ i, hnot⟩⟩

private lemma firstUnmatched_some_not_matched {n : ℕ} {engaged : Fin n → Option (Fin n)} {i : Fin n}
    (h : firstUnmatched engaged = some i) : ¬ isMatched engaged i := by
  classical
  unfold firstUnmatched at h
  dsimp only at h
  split_ifs at h with hne
  have heq : Finset.min' _ hne = i := Option.some.inj h
  have hmem := Finset.min'_mem _ hne
  rw [heq] at hmem
  exact (Finset.mem_filter.mp hmem).2

private def gsNextState {n : ℕ} (M : Fin n → Matching n) (st : GSState n) (i j : Fin n) : GSState n :=
  let hist' := Function.update st.hist i (st.hist i ++ [j])
  let engaged' := match st.engaged j with
    | none => Function.update st.engaged j (some i)
    | some i' => if M j i < M j i' then Function.update st.engaged j (some i) else st.engaged
  ⟨hist', engaged'⟩

private lemma validGS_next {n : ℕ} {M : Fin n → Matching n} {st : GSState n}
    (hv : validGS M st) {i j : Fin n} (hi : ¬ isMatched st.engaged i) (hj : j ∉ st.hist i) :
    validGS M (gsNextState M st i j) := by
  have hlt : (st.hist i).length < n := validGS_unmatched_lt hv hi
  rcases hv with ⟨hnodup, hlen, hlast, hinj, hprop⟩
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · intro u
    dsimp only [gsNextState]
    by_cases hui : u = i
    · subst hui
      rw [Function.update_self, List.nodup_append]
      exact ⟨hnodup u, List.nodup_singleton j, fun a ha b hb => by
        simp only [List.mem_singleton] at hb; subst hb; exact fun h => hj (h ▸ ha)⟩
    · simp [Function.update_of_ne hui, hnodup u]
  · intro u
    dsimp only [gsNextState]
    by_cases hui : u = i
    · subst hui; simp; omega
    · simp [Function.update_of_ne hui, hlen u]
  · intro m u hmu
    dsimp only [gsNextState] at hmu ⊢
    cases hcur : st.engaged j with
    | none =>
      rw [hcur] at hmu
      dsimp only at hmu
      by_cases hmj : m = j
      · subst hmj
        simp only [Function.update_self, Option.some.injEq] at hmu
        subst hmu
        refine ⟨by simp, ?_⟩
        simp
      · rw [Function.update_of_ne hmj] at hmu
        have hui : u ≠ i := fun h => hi ⟨m, h ▸ hmu⟩
        obtain ⟨hpos, hl⟩ := hlast m u hmu
        exact ⟨by simpa [Function.update_of_ne hui] using hpos,
          by simpa [Function.update_of_ne hui] using hl⟩
    | some i' =>
      rw [hcur] at hmu
      dsimp only at hmu
      by_cases hpref : M j i < M j i'
      · rw [if_pos hpref] at hmu
        by_cases hmj : m = j
        · subst hmj
          simp only [Function.update_self, Option.some.injEq] at hmu
          subst hmu
          refine ⟨by simp, ?_⟩
          simp
        · rw [Function.update_of_ne hmj] at hmu
          have hui : u ≠ i := fun h => hi ⟨m, h ▸ hmu⟩
          obtain ⟨hpos, hl⟩ := hlast m u hmu
          exact ⟨by simpa [Function.update_of_ne hui] using hpos,
            by simpa [Function.update_of_ne hui] using hl⟩
      · rw [if_neg hpref] at hmu
        have hui : u ≠ i := fun h => hi ⟨m, h ▸ hmu⟩
        obtain ⟨hpos, hl⟩ := hlast m u hmu
        exact ⟨by simpa [Function.update_of_ne hui] using hpos,
          by simpa [Function.update_of_ne hui] using hl⟩
  · intro m₁ m₂ u hm₁ hm₂
    dsimp only [gsNextState] at hm₁ hm₂
    cases hcur : st.engaged j with
    | none =>
      rw [hcur] at hm₁ hm₂
      dsimp only at hm₁ hm₂
      by_cases h1 : m₁ = j <;> by_cases h2 : m₂ = j
      · exact h1.trans h2.symm
      · subst h1; simp only [Function.update_self, Option.some.injEq] at hm₁
        rw [Function.update_of_ne h2] at hm₂
        exact absurd ⟨m₂, hm₁ ▸ hm₂⟩ hi
      · subst h2; simp only [Function.update_self, Option.some.injEq] at hm₂
        rw [Function.update_of_ne h1] at hm₁
        exact absurd ⟨m₁, hm₂ ▸ hm₁⟩ hi
      · rw [Function.update_of_ne h1] at hm₁
        rw [Function.update_of_ne h2] at hm₂
        exact hinj m₁ m₂ u hm₁ hm₂
    | some i' =>
      rw [hcur] at hm₁ hm₂
      dsimp only at hm₁ hm₂
      by_cases hpref : M j i < M j i'
      · rw [if_pos hpref] at hm₁ hm₂
        by_cases h1 : m₁ = j <;> by_cases h2 : m₂ = j
        · exact h1.trans h2.symm
        · subst h1; simp only [Function.update_self, Option.some.injEq] at hm₁
          rw [Function.update_of_ne h2] at hm₂
          exact absurd ⟨m₂, hm₁ ▸ hm₂⟩ hi
        · subst h2; simp only [Function.update_self, Option.some.injEq] at hm₂
          rw [Function.update_of_ne h1] at hm₁
          exact absurd ⟨m₁, hm₂ ▸ hm₁⟩ hi
        · rw [Function.update_of_ne h1] at hm₁
          rw [Function.update_of_ne h2] at hm₂
          exact hinj m₁ m₂ u hm₁ hm₂
      · rw [if_neg hpref] at hm₁ hm₂
        exact hinj m₁ m₂ u hm₁ hm₂
  · intro u m hum
    dsimp only [gsNextState] at hum ⊢
    by_cases hmj : m = j
    · subst hmj
      cases hcur : st.engaged m with
      | none =>
        have hui : u = i := by
          by_contra hne
          rw [Function.update_of_ne hne] at hum
          obtain ⟨i', hi', -⟩ := hprop u m hum
          rw [hcur] at hi'; simp at hi'
        subst hui
        exact ⟨u, by simp, le_rfl⟩
      | some i' =>
        dsimp only
        by_cases hpref : M m i < M m i'
        · rw [if_pos hpref]
          refine ⟨i, by simp, ?_⟩
          by_cases hui : u = i
          · subst hui; exact le_rfl
          · rw [Function.update_of_ne hui] at hum
            obtain ⟨i'', hi'', hle⟩ := hprop u m hum
            rw [hcur] at hi''; cases hi''
            exact le_trans hpref.le hle
        · rw [if_neg hpref]
          refine ⟨i', hcur, ?_⟩
          by_cases hui : u = i
          · subst hui; exact le_of_not_gt hpref
          · rw [Function.update_of_ne hui] at hum
            obtain ⟨i'', hi'', hle⟩ := hprop u m hum
            rw [hcur] at hi''; cases hi''
            exact hle
    · have hum' : m ∈ st.hist u := by
        by_cases hui : u = i
        · subst hui
          simp only [Function.update_self, List.mem_append, List.mem_singleton] at hum
          exact hum.resolve_right hmj
        · rwa [Function.update_of_ne hui] at hum
      obtain ⟨i', hi', hle⟩ := hprop u m hum'
      refine ⟨i', ?_, hle⟩
      cases hcur : st.engaged j with
      | none => simp [Function.update_of_ne hmj, hi']
      | some i'' =>
        by_cases hpref : M j i < M j i''
        · simp [hpref, Function.update_of_ne hmj, hi']
        · simp [hpref, hi']

private def noStableReject {n : ℕ} (W M : Fin n → Matching n) (st : GSState n) : Prop :=
  ∀ m' : Matching n, stable (W, M) m' → ∀ i j : Fin n,
    j ∈ st.hist i → st.engaged j ≠ some i → m' i ≠ j

private lemma noStableReject_next {n : ℕ} {W M : Fin n → Matching n} {st : GSState n}
    (hv : validGS M st) (hcomp : ∀ u, compatOne (st.hist u) (W u))
    (hnr : noStableReject W M st) {i : Fin n} (hi : ¬ isMatched st.engaged i)
    (hlt : (st.hist i).length < n) :
    let j := (W i).symm ⟨(st.hist i).length, hlt⟩
    noStableReject W M (gsNextState M st i j) := by
  intro j m' hm' u m hum hnot_eng hm'_eq
  have hj_not : j ∉ st.hist i := by
    intro hmem
    obtain ⟨r, hr, heq⟩ := List.getElem_of_mem hmem
    have h1 := hcomp i r hr (lt_trans hr hlt)
    have h2 : (W i).symm ⟨r, lt_trans hr hlt⟩ = (W i).symm ⟨(st.hist i).length, hlt⟩ :=
      h1.trans heq
    have h3 := congrArg Fin.val ((W i).symm.injective h2)
    dsimp only at h3
    omega
  -- Helper: if u' is engaged to j, then u' prefers j over any later proposals, and every j' better than j for u' was already proposed
  have hprefer_better : ∀ (v : Fin n) (a : Fin n),
      W v a < W v j → v = i → a ∈ st.hist i := by
    intro v a hwa hvi
    subst hvi
    have hrank : (W v a).1 < (st.hist v).length := by
      have : W v j = ⟨(st.hist v).length, hlt⟩ := (W v).apply_symm_apply _
      rw [this] at hwa
      exact hwa
    have h1 := hcomp v (W v a).1 hrank (W v a).2
    have h2 : (W v).symm ⟨(W v a).1, (W v a).2⟩ = a := by
      simp
    rw [h2] at h1
    rw [h1]
    exact List.getElem_mem hrank
  have hprefer_eng : ∀ (v : Fin n) (a : Fin n), st.engaged j = some v →
      W v a < W v j → a ∈ st.hist v := by
    intro v a hv_eng hwa
    obtain ⟨hpos, hlast⟩ := hv.2.2.1 j v hv_eng
    have hlen_v := hv.2.1 v
    have h1 := hcomp v ((st.hist v).length - 1) (by omega) (by omega)
    rw [hlast] at h1
    have hrank_j : (W v j).1 = (st.hist v).length - 1 := by
      have := congrArg (W v) h1
      rw [(W v).apply_symm_apply] at this
      exact congrArg Fin.val this.symm
    have hrank_a : (W v a).1 < (st.hist v).length := by
      have : (W v a).1 < (W v j).1 := hwa
      omega
    have h2 := hcomp v (W v a).1 hrank_a (W v a).2
    have h3 : (W v).symm ⟨(W v a).1, (W v a).2⟩ = a := by
      simp
    rw [h3] at h2
    rw [h2]
    exact List.getElem_mem hrank_a
  -- Check if (u, m) is newly rejected at this step
  dsimp only [gsNextState] at hum hnot_eng
  by_cases hmj : m = j
  · subst hmj
    cases hcur : st.engaged j with
    | none =>
      rw [hcur] at hnot_eng
      dsimp only at hnot_eng
      have hui : u ≠ i := fun h => hnot_eng (by simp [h])
      rw [Function.update_of_ne hui] at hum
      obtain ⟨i', hi', -⟩ := hv.2.2.2.2 u j hum
      rw [hcur] at hi'; simp at hi'
    | some i' =>
      rw [hcur] at hnot_eng
      dsimp only at hnot_eng
      by_cases hpref : M j i < M j i'
      · rw [if_pos hpref] at hnot_eng
        have hui : u ≠ i := fun h => hnot_eng (by simp [h])
        rw [Function.update_of_ne hui] at hum
        by_cases hui' : u = i'
        · subst hui'
          have hm'_i_gt : W i j < W i (m' i) → False := by
            intro hlt_wi
            have hsym : m'.symm j = u := by rw [← hm'_eq, m'.symm_apply_apply]
            exact hm' i j ⟨hlt_wi, by rw [hsym]; exact hpref⟩
          have hm'_i_ne : m' i ≠ j := fun h => hui (m'.injective (h.trans hm'_eq.symm)).symm
          have hlt_im : W i (m' i) < W i j :=
            lt_of_le_of_ne (le_of_not_gt hm'_i_gt) (fun h => hm'_i_ne ((W i).injective h))
          have hmem_hi : m' i ∈ st.hist i := hprefer_better i (m' i) hlt_im rfl
          have hnot_i_eng : st.engaged (m' i) ≠ some i := fun h => hi ⟨m' i, h⟩
          exact hnr m' hm' i (m' i) hmem_hi hnot_i_eng rfl
        · exact hnr m' hm' u j hum (by rw [hcur]; intro h; exact hui' (Option.some.inj h).symm) hm'_eq
      · rw [if_neg hpref] at hnot_eng
        by_cases hui : u = i
        · subst hui
          have hi'_ne : i' ≠ u := fun h => hi ⟨j, h ▸ hcur⟩
          have hpref' : M j i' < M j u :=
            lt_of_le_of_ne (le_of_not_gt hpref) (fun h => hi'_ne ((M j).injective h))
          have hm'_i'_gt : W i' j < W i' (m' i') → False := by
            intro hlt_wi'
            have hsym : m'.symm j = u := by rw [← hm'_eq, m'.symm_apply_apply]
            exact hm' i' j ⟨hlt_wi', by rw [hsym]; exact hpref'⟩
          have hm'_i'_ne : m' i' ≠ j := fun h => hi'_ne (m'.injective (h.trans hm'_eq.symm))
          have hlt_i'm : W i' (m' i') < W i' j :=
            lt_of_le_of_ne (le_of_not_gt hm'_i'_gt) (fun h => hm'_i'_ne ((W i').injective h))
          have hmem_hi' : m' i' ∈ st.hist i' := hprefer_eng i' (m' i') hcur hlt_i'm
          have hnot_i'_eng : st.engaged (m' i') ≠ some i' := fun h =>
            hm'_i'_ne (hv.2.2.2.1 (m' i') j i' h hcur)
          exact hnr m' hm' i' (m' i') hmem_hi' hnot_i'_eng rfl
        · rw [Function.update_of_ne hui] at hum
          exact hnr m' hm' u j hum hnot_eng hm'_eq
  · have hum' : m ∈ st.hist u := by
      by_cases hui : u = i
      · subst hui
        simp only [Function.update_self, List.mem_append, List.mem_singleton] at hum
        exact hum.resolve_right hmj
      · rwa [Function.update_of_ne hui] at hum
    have hnot_eng' : st.engaged m ≠ some u := by
      cases hcur : st.engaged j with
      | none => simpa [hcur, Function.update_of_ne hmj] using hnot_eng
      | some i' =>
        by_cases hpref : M j i < M j i'
        · simpa [hcur, hpref, Function.update_of_ne hmj] using hnot_eng
        · simpa [hcur, hpref] using hnot_eng
    exact hnr m' hm' u m hum' hnot_eng' hm'_eq

private noncomputable def gsRunAux {n : ℕ} (W M : Fin n → Matching n) :
    ℕ → GSState n → GSState n
  | 0, st => st
  | fuel + 1, st =>
    match firstUnmatched st.engaged with
    | none => st
    | some i =>
      if hlt : (st.hist i).length < n then
        gsRunAux W M fuel (gsNextState M st i ((W i).symm ⟨(st.hist i).length, hlt⟩))
      else st

private def initGS (n : ℕ) : GSState n := ⟨fun _ => [], fun _ => none⟩

private noncomputable def gsRun {n : ℕ} (p : Profile n) : GSState n :=
  gsRunAux p.1 p.2 (n * n) (initGS n)

private lemma gsRunAux_spec {n : ℕ} (W M : Fin n → Matching n) :
    ∀ (fuel : ℕ) (st : GSState n),
      validGS M st →
      (∀ u, compatOne (st.hist u) (W u)) →
      noStableReject W M st →
      n * n - (∑ u : Fin n, (st.hist u).length) ≤ fuel →
      let fin := gsRunAux W M fuel st
      validGS M fin ∧
      (∀ u, compatOne (fin.hist u) (W u)) ∧
      noStableReject W M fin ∧
      (∀ u : Fin n, isMatched fin.engaged u) := by
  intro fuel
  induction fuel with
  | zero =>
    intro st hv hcomp hnr hfuel
    dsimp only [gsRunAux]
    refine ⟨hv, hcomp, hnr, fun u => ?_⟩
    by_contra hu
    have hlt := validGS_unmatched_lt hv hu
    have hsum_lt : ∑ v : Fin n, (st.hist v).length < n * n := by
      calc ∑ v : Fin n, (st.hist v).length
          < ∑ _v : Fin n, n := Finset.sum_lt_sum (fun v _ => hv.2.1 v) ⟨u, Finset.mem_univ u, hlt⟩
        _ = n * n := by simp
    omega
  | succ fuel ih =>
    intro st hv hcomp hnr hfuel
    dsimp only [gsRunAux]
    cases hfu : firstUnmatched st.engaged with
    | none =>
      exact ⟨hv, hcomp, hnr, (firstUnmatched_none_iff st.engaged).mp hfu⟩
    | some i =>
      dsimp only
      have hi : ¬ isMatched st.engaged i := firstUnmatched_some_not_matched hfu
      have hlt : (st.hist i).length < n := validGS_unmatched_lt hv hi
      rw [dif_pos hlt]
      let j := (W i).symm ⟨(st.hist i).length, hlt⟩
      have hj_not : j ∉ st.hist i := by
        intro hmem
        obtain ⟨r, hr, heq⟩ := List.getElem_of_mem hmem
        have h1 := hcomp i r hr (lt_trans hr hlt)
        have h2 : (W i).symm ⟨r, lt_trans hr hlt⟩ = (W i).symm ⟨(st.hist i).length, hlt⟩ :=
          h1.trans heq
        have h3 := congrArg Fin.val ((W i).symm.injective h2)
        dsimp only at h3
        omega
      have hv' : validGS M (gsNextState M st i j) := validGS_next hv hi hj_not
      have hcomp' : ∀ u, compatOne ((gsNextState M st i j).hist u) (W u) := by
        intro u
        dsimp only [gsNextState]
        by_cases hui : u = i
        · subst hui
          rw [Function.update_self]
          intro r hr hrn
          simp only [List.length_append, List.length_singleton] at hr
          by_cases hrl : r < (st.hist u).length
          · rw [List.getElem_append_left hrl]
            exact hcomp u r hrl hrn
          · have hreq : r = (st.hist u).length := by omega
            subst hreq
            simp [j]
        · rw [Function.update_of_ne hui]
          exact hcomp u
      have hnr' : noStableReject W M (gsNextState M st i j) :=
        noStableReject_next hv hcomp hnr hi hlt
      have hsum_inc : ∑ u : Fin n, ((gsNextState M st i j).hist u).length =
          (∑ u : Fin n, (st.hist u).length) + 1 := by
        dsimp only [gsNextState]
        rw [← Finset.add_sum_erase _ _ (Finset.mem_univ i),
            ← Finset.add_sum_erase _ (fun u => (st.hist u).length) (Finset.mem_univ i)]
        simp only [Function.update_self, List.length_append, List.length_singleton]
        have hrest : ∑ u ∈ Finset.univ.erase i, (Function.update st.hist i (st.hist i ++ [j]) u).length =
            ∑ u ∈ Finset.univ.erase i, (st.hist u).length :=
          Finset.sum_congr rfl fun u hu => by rw [Function.update_of_ne (Finset.ne_of_mem_erase hu)]
        rw [hrest]
        omega
      have hsum_le : ∑ u : Fin n, (st.hist u).length < n * n := by
        calc ∑ u : Fin n, (st.hist u).length
            < ∑ _u : Fin n, n := Finset.sum_lt_sum (fun u _ => hv.2.1 u) ⟨i, Finset.mem_univ i, hlt⟩
          _ = n * n := by simp
      exact ih (gsNextState M st i j) hv' hcomp' hnr' (by omega)

private lemma gsRun_proposerOptimal {n : ℕ} (p : Profile n) :
    let fin := gsRun p
    proposerOptimal p (partner p) ∧
    (∀ i : Fin n, fin.engaged (partner p i) = some i) ∧
    (∀ i : Fin n, (fin.hist i).length = (p.1 i (partner p i)).1 + 1) ∧
    (∀ i j : Fin n, j ∈ fin.hist i ↔ (p.1 i j).1 ≤ (p.1 i (partner p i)).1) := by
  have hv0 : validGS p.2 (initGS n) := by
    refine ⟨fun _ => List.nodup_nil, fun _ => Nat.zero_le n, ?_, ?_, ?_⟩ <;> simp [initGS]
  have hcomp0 : ∀ u, compatOne ((initGS n).hist u) (p.1 u) := fun u r hr _ => by simp [initGS] at hr
  have hnr0 : noStableReject p.1 p.2 (initGS n) := fun _ _ _ _ hm _ _ => by simp [initGS] at hm
  let fin := gsRun p
  obtain ⟨hv, hcomp, hnr, hall⟩ :
      validGS p.2 fin ∧
      (∀ u, compatOne (fin.hist u) (p.1 u)) ∧
      noStableReject p.1 p.2 fin ∧
      (∀ u : Fin n, isMatched fin.engaged u) :=
    gsRunAux_spec p.1 p.2 (n * n) (initGS n) hv0 hcomp0 hnr0 (by simp [initGS])
  let f : Fin n → Fin n := fun i => (hall i).choose
  have hf_eng : ∀ i, fin.engaged (f i) = some i := fun i => (hall i).choose_spec
  have hf_inj : Function.Injective f := by
    intro i₁ i₂ h
    have h1 := hf_eng i₁
    rw [h, hf_eng i₂] at h1
    exact (Option.some.inj h1).symm
  have hf_bij : Function.Bijective f := ⟨hf_inj, Finite.injective_iff_surjective.mp hf_inj⟩
  let m : Matching n := Equiv.ofBijective f hf_bij
  have hm_eng : ∀ i, fin.engaged (m i) = some i := fun i => hf_eng i
  have hm_len : ∀ i, (fin.hist i).length = (p.1 i (m i)).1 + 1 := by
    intro i
    obtain ⟨hpos, hlast⟩ := hv.2.2.1 (m i) i (hm_eng i)
    have h1 := hcomp i ((fin.hist i).length - 1) (by omega) (by have := hv.2.1 i; omega)
    rw [hlast] at h1
    have h2 := congrArg (p.1 i) h1
    rw [(p.1 i).apply_symm_apply] at h2
    have h3 := congrArg Fin.val h2
    dsimp only at h3
    omega
  have hm_hist : ∀ i j, j ∈ fin.hist i ↔ (p.1 i j).1 ≤ (p.1 i (m i)).1 := by
    intro i j
    constructor
    · intro hj
      obtain ⟨r, hr, heq⟩ := List.getElem_of_mem hj
      have h1 := hcomp i r hr (lt_of_lt_of_le hr (hv.2.1 i))
      rw [heq] at h1
      have h2 := congrArg (p.1 i) h1
      rw [(p.1 i).apply_symm_apply] at h2
      have h3 := congrArg Fin.val h2
      dsimp only at h3
      have := hm_len i
      omega
    · intro hle
      have hlt : (p.1 i j).1 < (fin.hist i).length := by rw [hm_len i]; omega
      have h1 := hcomp i (p.1 i j).1 hlt (p.1 i j).2
      have h2 : (p.1 i).symm ⟨(p.1 i j).1, (p.1 i j).2⟩ = j := by simp
      rw [h2] at h1
      rw [h1]
      exact List.getElem_mem hlt
  have hm_opt : proposerOptimal p m := by
    refine ⟨?_, ?_⟩
    · intro i j ⟨h1, h2⟩
      have hmem : j ∈ fin.hist i := (hm_hist i j).mpr (le_of_lt h1)
      obtain ⟨i', hi', hle⟩ := hv.2.2.2.2 i j hmem
      have hi'_eq : i' = m.symm j := by
        have h3 := hm_eng (m.symm j)
        rw [m.apply_symm_apply, hi'] at h3
        exact Option.some.inj h3
      subst hi'_eq
      exact not_le_of_gt h2 hle
    · intro m' hm' i
      by_contra hlt
      push Not at hlt
      have hmem : m' i ∈ fin.hist i := (hm_hist i (m' i)).mpr (le_of_lt hlt)
      have hne : m' i ≠ m i := fun h => ne_of_lt hlt (congrArg (p.1 i) h)
      have hnot_eng : fin.engaged (m' i) ≠ some i := fun h => hne (hv.2.2.2.1 (m' i) (m i) i h (hm_eng i))
      exact hnr m' hm' i (m' i) hmem hnot_eng rfl
  have hpartner_eq : partner p = m := by
    unfold partner
    rw [dif_pos ⟨m, hm_opt⟩]
    have hopt' := (⟨m, hm_opt⟩ : ∃ m, proposerOptimal p m).choose_spec
    refine Equiv.ext fun i => ?_
    apply (p.1 i).injective
    exact le_antisymm (hopt'.2 m hm_opt.1 i) (hm_opt.2 _ hopt'.1 i)
  rw [hpartner_eq]
  exact ⟨hm_opt, hm_eng, hm_len, hm_hist⟩

private lemma compatOne_append_iff {n : ℕ} {L : List (Fin n)} {j : Fin n} (hlt : L.length < n)
    (π : Matching n) :
    compatOne (L ++ [j]) π ↔ compatOne L π ∧ π.symm ⟨L.length, hlt⟩ = j := by
  constructor
  · intro h
    refine ⟨fun r hr hrn => ?_, ?_⟩
    · have h1 := h r (by simp; omega) hrn
      rwa [List.getElem_append_left hr] at h1
    · have h1 := h L.length (by simp) hlt
      simpa using h1
  · rintro ⟨hL, hj⟩ r hr hrn
    simp only [List.length_append, List.length_singleton] at hr
    by_cases hrl : r < L.length
    · rw [List.getElem_append_left hrl]
      exact hL r hrl hrn
    · have hreq : r = L.length := by omega
      subst hreq
      simpa using hj

private lemma compat_partition_equal {n : ℕ} (hist : Fin n → List (Fin n)) (i₀ : Fin n)
    (hnodup : (hist i₀).Nodup) (hlt : (hist i₀).length < n) :
    let avail : Finset (Fin n) := Finset.univ.filter fun j => j ∉ hist i₀
    avail.card = n - (hist i₀).length ∧
    compat hist = avail.biUnion (fun j => compat (Function.update hist i₀ (hist i₀ ++ [j]))) ∧
    (avail : Set (Fin n)).PairwiseDisjoint (fun j => compat (Function.update hist i₀ (hist i₀ ++ [j]))) ∧
    ∀ j₁ ∈ avail, ∀ j₂ ∈ avail,
      (compat (Function.update hist i₀ (hist i₀ ++ [j₁]))).card =
        (compat (Function.update hist i₀ (hist i₀ ++ [j₂]))).card := by
  classical
  intro avail
  have havail_card : avail.card = n - (hist i₀).length := by
    have hdisj : Disjoint avail (hist i₀).toFinset := by
      refine Finset.disjoint_left.mpr fun j hj1 hj2 => (Finset.mem_filter.mp hj1).2 (List.mem_toFinset.mp hj2)
    have hun : avail ∪ (hist i₀).toFinset = Finset.univ := by
      ext j
      simp only [Finset.mem_union, avail, Finset.mem_filter, Finset.mem_univ, true_and,
        List.mem_toFinset, iff_true]
      exact (Classical.em (j ∈ hist i₀)).symm
    have hsum := Finset.card_union_of_disjoint hdisj
    rw [hun, Finset.card_univ, Fintype.card_fin, List.toFinset_card_of_nodup hnodup] at hsum
    omega
  have hpart : compat hist = avail.biUnion (fun j => compat (Function.update hist i₀ (hist i₀ ++ [j]))) := by
    ext W
    simp only [compat, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_biUnion, avail]
    constructor
    · intro hW
      let j := (W i₀).symm ⟨(hist i₀).length, hlt⟩
      have hj_not : j ∉ hist i₀ := by
        intro hmem
        obtain ⟨r, hr, heq⟩ := List.getElem_of_mem hmem
        have h1 := hW i₀ r hr (lt_trans hr hlt)
        have h2 : (W i₀).symm ⟨r, lt_trans hr hlt⟩ = (W i₀).symm ⟨(hist i₀).length, hlt⟩ := h1.trans heq
        have h3 := congrArg Fin.val ((W i₀).symm.injective h2)
        dsimp only at h3
        omega
      refine ⟨j, hj_not, fun u => ?_⟩
      by_cases hui : u = i₀
      · subst hui
        rw [Function.update_self, compatOne_append_iff hlt]
        exact ⟨hW u, rfl⟩
      · rw [Function.update_of_ne hui]; exact hW u
    · rintro ⟨j, -, hW⟩ u
      by_cases hui : u = i₀
      · subst hui
        have h1 := hW u
        rw [Function.update_self, compatOne_append_iff hlt] at h1
        exact h1.1
      · have h1 := hW u; rwa [Function.update_of_ne hui] at h1
  have hdisj_bi : (avail : Set (Fin n)).PairwiseDisjoint
      (fun j => compat (Function.update hist i₀ (hist i₀ ++ [j]))) := by
    intro j₁ _ j₂ _ hne
    refine Finset.disjoint_left.mpr fun W hW1 hW2 => hne ?_
    have h1 := (Finset.mem_filter.mp hW1).2 i₀
    have h2 := (Finset.mem_filter.mp hW2).2 i₀
    rw [Function.update_self, compatOne_append_iff hlt] at h1 h2
    exact h1.2.symm.trans h2.2
  have heq_card : ∀ j₁ ∈ avail, ∀ j₂ ∈ avail,
      (compat (Function.update hist i₀ (hist i₀ ++ [j₁]))).card =
        (compat (Function.update hist i₀ (hist i₀ ++ [j₂]))).card := by
    intro j₁ hj₁ j₂ hj₂
    have hj₁_not : j₁ ∉ hist i₀ := (Finset.mem_filter.mp hj₁).2
    have hj₂_not : j₂ ∉ hist i₀ := (Finset.mem_filter.mp hj₂).2
    let τ : Matching n := Equiv.swap j₁ j₂
    let f : (Fin n → Matching n) → (Fin n → Matching n) :=
      fun W => Function.update W i₀ (τ.trans (W i₀))
    refine Finset.card_bij (fun W _ => f W) ?_ ?_ ?_
    · intro W hW
      refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, fun u => ?_⟩
      by_cases hui : u = i₀
      · subst hui
        have h1 := (Finset.mem_filter.mp hW).2 u
        rw [Function.update_self, compatOne_append_iff hlt] at h1 ⊢
        simp only [f, Function.update_self]
        refine ⟨fun r hr hrn => ?_, ?_⟩
        · rw [Equiv.symm_trans_apply, Equiv.symm_swap, h1.1 r hr hrn]
          have hmem : (hist u)[r]'hr ∈ hist u := List.getElem_mem hr
          have hne1 : (hist u)[r]'hr ≠ j₁ := fun h => hj₁_not (h ▸ hmem)
          have hne2 : (hist u)[r]'hr ≠ j₂ := fun h => hj₂_not (h ▸ hmem)
          exact Equiv.swap_apply_of_ne_of_ne hne1 hne2
        · rw [Equiv.symm_trans_apply, Equiv.symm_swap, h1.2, Equiv.swap_apply_left]
      · have h1 := (Finset.mem_filter.mp hW).2 u
        rw [Function.update_of_ne hui] at h1 ⊢
        simpa [f, Function.update_of_ne hui] using h1
    · intro W₁ _ W₂ _ h
      funext u
      refine Equiv.ext fun a => ?_
      by_cases hui : u = i₀
      · subst hui
        have h1 := Equiv.congr_fun (congrFun h u) (τ a)
        simp only [f, Function.update_self, Equiv.trans_apply] at h1
        simpa [τ] using h1
      · have h1 := Equiv.congr_fun (congrFun h u) a
        simpa [f, Function.update_of_ne hui] using h1
    · intro W hW
      refine ⟨f W, Finset.mem_filter.mpr ⟨Finset.mem_univ _, fun u => ?_⟩, ?_⟩
      · by_cases hui : u = i₀
        · subst hui
          have h1 := (Finset.mem_filter.mp hW).2 u
          rw [Function.update_self, compatOne_append_iff hlt] at h1 ⊢
          simp only [f, Function.update_self]
          refine ⟨fun r hr hrn => ?_, ?_⟩
          · rw [Equiv.symm_trans_apply, Equiv.symm_swap, h1.1 r hr hrn]
            have hmem : (hist u)[r]'hr ∈ hist u := List.getElem_mem hr
            have hne1 : (hist u)[r]'hr ≠ j₁ := fun h => hj₁_not (h ▸ hmem)
            have hne2 : (hist u)[r]'hr ≠ j₂ := fun h => hj₂_not (h ▸ hmem)
            exact Equiv.swap_apply_of_ne_of_ne hne1 hne2
          · rw [Equiv.symm_trans_apply, Equiv.symm_swap, h1.2, Equiv.swap_apply_right]
        · have h1 := (Finset.mem_filter.mp hW).2 u
          rw [Function.update_of_ne hui] at h1 ⊢
          simpa [f, Function.update_of_ne hui] using h1
      · ext u a
        by_cases hui : u = i₀
        · subst hui; simp [f, τ]
        · simp [f, Function.update_of_ne hui]
  exact ⟨havail_card, hpart, hdisj_bi, heq_card⟩

private def matchedMenCount {n : ℕ} (engaged : Fin n → Option (Fin n)) : ℕ :=
  (Finset.univ.filter fun j : Fin n => (engaged j).isSome).card

private noncomputable def couponBound (n m : ℕ) : ℝ :=
  ∑ k ∈ Finset.Ico m n, (n : ℝ) / ((n - k : ℕ) : ℝ)

private lemma couponBound_succ {n m : ℕ} (hm : m < n) :
    couponBound n m = (n : ℝ) / ((n - m : ℕ) : ℝ) + couponBound n (m + 1) := by
  unfold couponBound
  have hIco : Finset.Ico m n = insert m (Finset.Ico (m + 1) n) := by
    ext k; simp only [Finset.mem_Ico, Finset.mem_insert]; omega
  rw [hIco, Finset.sum_insert (by simp)]

private lemma couponCollector_aux {n : ℕ} (M : Fin n → Matching n) :
    ∀ (fuel : ℕ) (st : GSState n),
      validGS M st →
      n * n - (∑ u : Fin n, (st.hist u).length) ≤ fuel →
      0 < (compat st.hist).card →
      (∑ W ∈ compat st.hist,
          (((∑ u : Fin n, ((gsRunAux W M fuel st).hist u).length : ℕ) : ℝ) -
          ((∑ u : Fin n, (st.hist u).length : ℕ) : ℝ))) / ((compat st.hist).card : ℝ) ≤
        couponBound n (matchedMenCount st.engaged) := by
  classical
  intro fuel
  induction fuel with
  | zero =>
    intro st _ _ _
    simp only [gsRunAux, sub_self, Finset.sum_const_zero, zero_div]
    unfold couponBound
    exact Finset.sum_nonneg fun _ _ => by positivity
  | succ fuel ih =>
    intro st hv hfuel hcard_pos
    cases hfu : firstUnmatched st.engaged with
    | none =>
      have hconst : ∀ W ∈ compat st.hist, gsRunAux W M (fuel + 1) st = st := fun W _ => by
        simp [gsRunAux, hfu]
      have hzero : ∑ W ∈ compat st.hist,
          (((∑ u : Fin n, ((gsRunAux W M (fuel + 1) st).hist u).length : ℕ) : ℝ) -
            ((∑ u : Fin n, (st.hist u).length : ℕ) : ℝ)) = 0 := by
        refine Finset.sum_eq_zero fun W hW => by rw [hconst W hW, sub_self]
      rw [hzero, zero_div]
      unfold couponBound
      exact Finset.sum_nonneg fun _ _ => by positivity
    | some i =>
      have hi : ¬ isMatched st.engaged i := firstUnmatched_some_not_matched hfu
      have hlt : (st.hist i).length < n := validGS_unmatched_lt hv hi
      obtain ⟨havail_card, hpart, hdisj_bi, heq_card⟩ :=
        compat_partition_equal st.hist i (hv.1 i) hlt
      let avail : Finset (Fin n) := Finset.univ.filter fun j => j ∉ st.hist i
      have havail_pos : 0 < avail.card := by rw [havail_card]; omega
      obtain ⟨j₀, hj₀⟩ := Finset.card_pos.mp havail_pos
      have hcard_split : (compat st.hist).card =
          avail.card * (compat (Function.update st.hist i (st.hist i ++ [j₀]))).card := by
        rw [hpart, Finset.card_biUnion hdisj_bi]
        have hconst : ∑ j ∈ avail, (compat (Function.update st.hist i (st.hist i ++ [j]))).card =
            ∑ _j ∈ avail, (compat (Function.update st.hist i (st.hist i ++ [j₀]))).card :=
          Finset.sum_congr rfl fun j hj => heq_card j hj j₀ hj₀
        rw [hconst, Finset.sum_const, smul_eq_mul]
      have hblock_pos : ∀ j ∈ avail, 0 < (compat (Function.update st.hist i (st.hist i ++ [j]))).card := by
        intro j hj
        rw [heq_card j hj j₀ hj₀]
        by_contra h0
        have heq0 : (compat (Function.update st.hist i (st.hist i ++ [j₀]))).card = 0 := by omega
        rw [heq0, mul_zero] at hcard_split
        omega
      -- Every unmatched man is in avail!
      let unmMen : Finset (Fin n) := Finset.univ.filter fun j => st.engaged j = none
      have hunm_sub : unmMen ⊆ avail := by
        intro j hj
        have hnone : st.engaged j = none := (Finset.mem_filter.mp hj).2
        refine Finset.mem_filter.mpr ⟨Finset.mem_univ j, fun hmem => ?_⟩
        obtain ⟨i', hi', -⟩ := hv.2.2.2.2 i j hmem
        rw [hnone] at hi'; simp at hi'
      let m := matchedMenCount st.engaged
      have hunm_card : unmMen.card = n - m := by
        have hdisj : Disjoint unmMen (Finset.univ.filter fun j : Fin n => (st.engaged j).isSome) := by
          refine Finset.disjoint_filter.mpr fun j _ h1 h2 => ?_
          rw [h1] at h2; simp at h2
        have hun : unmMen ∪ (Finset.univ.filter fun j : Fin n => (st.engaged j).isSome) = Finset.univ := by
          ext j
          simp only [Finset.mem_union, unmMen, Finset.mem_filter, Finset.mem_univ, true_and, iff_true]
          cases st.engaged j <;> simp
        have hsum := Finset.card_union_of_disjoint hdisj
        rw [hun, Finset.card_univ, Fintype.card_fin] at hsum
        change n = unmMen.card + m at hsum
        omega
      have hm_lt_n : m < n := by
        have hpos_unm : 0 < unmMen.card := by
          by_contra h0
          have hempty : unmMen = ∅ := Finset.card_eq_zero.mp (by omega)
          have hall_eng : ∀ j : Fin n, ∃ i', st.engaged j = some i' := fun j => by
            cases h : st.engaged j with
            | none =>
              have : j ∈ unmMen := Finset.mem_filter.mpr ⟨Finset.mem_univ j, h⟩
              rw [hempty] at this; simp at this
            | some i' => exact ⟨i', rfl⟩
          let f : Fin n → Fin n := fun j => (hall_eng j).choose
          have hf_eq : ∀ j, st.engaged j = some (f j) := fun j => (hall_eng j).choose_spec
          have hf_inj : Function.Injective f := fun j₁ j₂ h =>
            hv.2.2.2.1 j₁ j₂ (f j₁) (hf_eq j₁) (h ▸ hf_eq j₂)
          obtain ⟨j, hj⟩ := (Finite.injective_iff_surjective.mp hf_inj) i
          exact hi ⟨j, by rw [hf_eq j, hj]⟩
        omega
      -- Average over blocks j ∈ avail
      have havg_step : ∀ j ∈ avail,
          (∑ W ∈ compat (Function.update st.hist i (st.hist i ++ [j])),
            (((∑ u : Fin n, ((gsRunAux W M (fuel + 1) st).hist u).length : ℕ) : ℝ) -
              ((∑ u : Fin n, (st.hist u).length : ℕ) : ℝ))) /
            ((compat (Function.update st.hist i (st.hist i ++ [j]))).card : ℝ) ≤
          1 + (if j ∈ unmMen then couponBound n (m + 1) else couponBound n m) := by
        intro j hj
        let st' := gsNextState M st i j
        have hj_not : j ∉ st.hist i := (Finset.mem_filter.mp hj).2
        have hv' : validGS M st' := validGS_next hv hi hj_not
        have hsum_inc : ∑ u : Fin n, (st'.hist u).length = (∑ u : Fin n, (st.hist u).length) + 1 := by
          dsimp only [st', gsNextState]
          rw [← Finset.add_sum_erase _ _ (Finset.mem_univ i),
              ← Finset.add_sum_erase _ (fun u => (st.hist u).length) (Finset.mem_univ i)]
          simp only [Function.update_self, List.length_append, List.length_singleton]
          have hrest : ∑ u ∈ Finset.univ.erase i, (Function.update st.hist i (st.hist i ++ [j]) u).length =
              ∑ u ∈ Finset.univ.erase i, (st.hist u).length :=
            Finset.sum_congr rfl fun u hu => by rw [Function.update_of_ne (Finset.ne_of_mem_erase hu)]
          rw [hrest]; omega
        have hsum_lt : ∑ u : Fin n, (st.hist u).length < n * n := by
          calc ∑ u : Fin n, (st.hist u).length
              < ∑ _u : Fin n, n := Finset.sum_lt_sum (fun u _ => hv.2.1 u) ⟨i, Finset.mem_univ i, hlt⟩
            _ = n * n := by simp
        have hrun_eq : ∀ W ∈ compat st'.hist, gsRunAux W M (fuel + 1) st = gsRunAux W M fuel st' := by
          intro W hW
          have hW_i := (Finset.mem_filter.mp hW).2 i
          dsimp only [st', gsNextState] at hW_i
          rw [Function.update_self, compatOne_append_iff hlt] at hW_i
          simp only [gsRunAux, hfu, dif_pos hlt, hW_i.2]
          rfl
        have hih := ih st' hv' (by omega) (hblock_pos j hj)
        have hrewrite :
            (∑ W ∈ compat st'.hist,
              (((∑ u : Fin n, ((gsRunAux W M (fuel + 1) st).hist u).length : ℕ) : ℝ) -
                ((∑ u : Fin n, (st.hist u).length : ℕ) : ℝ))) / ((compat st'.hist).card : ℝ) =
            1 + (∑ W ∈ compat st'.hist,
              (((∑ u : Fin n, ((gsRunAux W M fuel st').hist u).length : ℕ) : ℝ) -
                ((∑ u : Fin n, (st'.hist u).length : ℕ) : ℝ))) / ((compat st'.hist).card : ℝ) := by
          have hterm : ∀ W ∈ compat st'.hist,
              (((∑ u : Fin n, ((gsRunAux W M (fuel + 1) st).hist u).length : ℕ) : ℝ) -
                ((∑ u : Fin n, (st.hist u).length : ℕ) : ℝ)) =
              1 + (((∑ u : Fin n, ((gsRunAux W M fuel st').hist u).length : ℕ) : ℝ) -
                ((∑ u : Fin n, (st'.hist u).length : ℕ) : ℝ)) := by
            intro W hW
            rw [hrun_eq W hW, hsum_inc]
            push_cast
            ring
          rw [Finset.sum_congr rfl hterm, Finset.sum_add_distrib, Finset.sum_const, nsmul_eq_mul,
            mul_one, add_div, div_self (Nat.cast_ne_zero.mpr (hblock_pos j hj).ne')]
        have hm'_eq : matchedMenCount st'.engaged = if j ∈ unmMen then m + 1 else m := by
          by_cases hju : j ∈ unmMen
          · rw [if_pos hju]
            have hnone : st.engaged j = none := (Finset.mem_filter.mp hju).2
            have hfilt : (Finset.univ.filter fun b : Fin n => (st'.engaged b).isSome) =
                insert j (Finset.univ.filter fun b : Fin n => (st.engaged b).isSome) := by
              ext b
              simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert]
              dsimp only [st', gsNextState]
              rw [hnone]
              dsimp only
              by_cases hbj : b = j
              · subst hbj; simp
              · simp [hbj]
            have hj_not_in : j ∉ Finset.univ.filter fun b : Fin n => (st.engaged b).isSome := by
              simp [hnone]
            unfold matchedMenCount
            rw [hfilt, Finset.card_insert_of_notMem hj_not_in]
            rfl
          · rw [if_neg hju]
            have hsome : ∃ i', st.engaged j = some i' := by
              cases h : st.engaged j with
              | none => exact absurd (Finset.mem_filter.mpr ⟨Finset.mem_univ j, h⟩) hju
              | some i' => exact ⟨i', rfl⟩
            rcases hsome with ⟨i', hi'⟩
            have hfilt : (Finset.univ.filter fun b : Fin n => (st'.engaged b).isSome) =
                (Finset.univ.filter fun b : Fin n => (st.engaged b).isSome) := by
              ext b
              simp only [Finset.mem_filter, Finset.mem_univ, true_and]
              dsimp only [st', gsNextState]
              rw [hi']
              dsimp only
              by_cases hpref : M j i < M j i'
              · rw [if_pos hpref]
                by_cases hbj : b = j
                · subst hbj; simp [hi']
                · simp [hbj]
              · rw [if_neg hpref]
            unfold matchedMenCount
            rw [hfilt]
            rfl
        have hst'_hist : st'.hist = Function.update st.hist i (st.hist i ++ [j]) := rfl
        rw [← hst'_hist, hrewrite]
        rw [hm'_eq] at hih
        split_ifs at hih ⊢ <;> linarith
      -- Combine averages over avail
      have htotal_avg :
          (∑ W ∈ compat st.hist,
            (((∑ u : Fin n, ((gsRunAux W M (fuel + 1) st).hist u).length : ℕ) : ℝ) -
              ((∑ u : Fin n, (st.hist u).length : ℕ) : ℝ))) / ((compat st.hist).card : ℝ) =
          (∑ j ∈ avail,
            (∑ W ∈ compat (Function.update st.hist i (st.hist i ++ [j])),
              (((∑ u : Fin n, ((gsRunAux W M (fuel + 1) st).hist u).length : ℕ) : ℝ) -
                ((∑ u : Fin n, (st.hist u).length : ℕ) : ℝ))) /
              ((compat (Function.update st.hist i (st.hist i ++ [j]))).card : ℝ)) / (avail.card : ℝ) := by
        have heq_r : ∀ j ∈ avail,
            ((compat (Function.update st.hist i (st.hist i ++ [j]))).card : ℝ) =
              ((compat (Function.update st.hist i (st.hist i ++ [j₀]))).card : ℝ) := fun j hj =>
          congrArg Nat.cast (heq_card j hj j₀ hj₀)
        have hrhs : (∑ j ∈ avail,
            (∑ W ∈ compat (Function.update st.hist i (st.hist i ++ [j])),
              (((∑ u : Fin n, ((gsRunAux W M (fuel + 1) st).hist u).length : ℕ) : ℝ) -
                ((∑ u : Fin n, (st.hist u).length : ℕ) : ℝ))) /
              ((compat (Function.update st.hist i (st.hist i ++ [j]))).card : ℝ)) / (avail.card : ℝ) =
            (∑ j ∈ avail,
              ∑ W ∈ compat (Function.update st.hist i (st.hist i ++ [j])),
                (((∑ u : Fin n, ((gsRunAux W M (fuel + 1) st).hist u).length : ℕ) : ℝ) -
                  ((∑ u : Fin n, (st.hist u).length : ℕ) : ℝ))) /
              ((avail.card : ℝ) * ((compat (Function.update st.hist i (st.hist i ++ [j₀]))).card : ℝ)) := by
          rw [Finset.sum_congr rfl fun j hj => by rw [heq_r j hj], ← Finset.sum_div, div_div, mul_comm]
        rw [hrhs]
        rw [hpart, Finset.sum_biUnion hdisj_bi, ← hpart, hcard_split, Nat.cast_mul]
      rw [htotal_avg]
      have hsum_le : (∑ j ∈ avail,
          (∑ W ∈ compat (Function.update st.hist i (st.hist i ++ [j])),
            (((∑ u : Fin n, ((gsRunAux W M (fuel + 1) st).hist u).length : ℕ) : ℝ) -
              ((∑ u : Fin n, (st.hist u).length : ℕ) : ℝ))) /
            ((compat (Function.update st.hist i (st.hist i ++ [j]))).card : ℝ)) ≤
          (avail.card : ℝ) + (unmMen.card : ℝ) * couponBound n (m + 1) +
            ((avail.card : ℝ) - (unmMen.card : ℝ)) * couponBound n m := by
        calc _ ≤ ∑ j ∈ avail, (1 + if j ∈ unmMen then couponBound n (m + 1) else couponBound n m) :=
              Finset.sum_le_sum havg_step
          _ = (avail.card : ℝ) +
              (∑ j ∈ avail.filter (· ∈ unmMen), couponBound n (m + 1)) +
              (∑ j ∈ avail.filter (· ∉ unmMen), couponBound n m) := by
              rw [Finset.sum_add_distrib, Finset.sum_const, nsmul_eq_mul, mul_one,
                Finset.sum_ite, add_assoc]
          _ = (avail.card : ℝ) + (unmMen.card : ℝ) * couponBound n (m + 1) +
              ((avail.card : ℝ) - (unmMen.card : ℝ)) * couponBound n m := by
              have hf1 : avail.filter (· ∈ unmMen) = unmMen := by
                ext j; simp only [Finset.mem_filter]; exact ⟨fun h => h.2, fun h => ⟨hunm_sub h, h⟩⟩
              have hf2 : (avail.filter (· ∉ unmMen)).card = avail.card - unmMen.card := by
                have hdisj : Disjoint (avail.filter (· ∈ unmMen)) (avail.filter (· ∉ unmMen)) :=
                  Finset.disjoint_filter.mpr fun _ _ h1 h2 => h2 h1
                have hun : avail.filter (· ∈ unmMen) ∪ avail.filter (· ∉ unmMen) = avail := by
                  ext j; by_cases h : j ∈ unmMen <;> simp [h]
                have hc := Finset.card_union_of_disjoint hdisj
                rw [hun, hf1] at hc
                omega
              rw [hf1, Finset.sum_const, Finset.sum_const, nsmul_eq_mul, nsmul_eq_mul, hf2,
                Nat.cast_sub (Finset.card_le_card hunm_sub)]
      have hdiv_le : ((avail.card : ℝ) + (unmMen.card : ℝ) * couponBound n (m + 1) +
          ((avail.card : ℝ) - (unmMen.card : ℝ)) * couponBound n m) / (avail.card : ℝ) ≤
          couponBound n m := by
        have hav_rpos : (0 : ℝ) < (avail.card : ℝ) := Nat.cast_pos.mpr havail_pos
        have hav_le_n : (avail.card : ℝ) ≤ (n : ℝ) := by
          rw [havail_card]; exact_mod_cast Nat.sub_le n (st.hist i).length
        have hnm_pos : (0 : ℝ) < ((n - m : ℕ) : ℝ) := by exact_mod_cast (by omega : 0 < n - m)
        have hcb := couponBound_succ hm_lt_n
        have hunm_r : (unmMen.card : ℝ) = ((n - m : ℕ) : ℝ) := by exact_mod_cast hunm_card
        rw [div_le_iff₀ hav_rpos, hunm_r]
        have hdiff : ((n - m : ℕ) : ℝ) * (couponBound n m - couponBound n (m + 1)) = (n : ℝ) := by
          rw [hcb, add_sub_cancel_right, mul_div_cancel₀ _ hnm_pos.ne']
        nlinarith
      exact (div_le_div_of_nonneg_right hsum_le (Nat.cast_nonneg _)).trans hdiv_le

private lemma harmonic_le_one_add_log (n : ℕ) (hn : 1 ≤ n) :
    (∑ k ∈ Finset.Ico 0 n, (1 : ℝ) / ((n - k : ℕ) : ℝ)) ≤ 1 + Real.log (n : ℝ) := by
  have hrev : (∑ k ∈ Finset.Ico 0 n, (1 : ℝ) / ((n - k : ℕ) : ℝ)) =
      ∑ j ∈ Finset.range n, (1 : ℝ) / ((j + 1 : ℕ) : ℝ) := by
    refine Finset.sum_bij (fun k _ => n - 1 - k) ?_ ?_ ?_ ?_
    · intro k hk; simp only [Finset.mem_Ico] at hk; exact Finset.mem_range.mpr (by omega)
    · intro k₁ hk₁ k₂ hk₂ h
      simp only [Finset.mem_Ico] at hk₁ hk₂; omega
    · intro j hj
      have hlt : j < n := Finset.mem_range.mp hj
      exact ⟨n - 1 - j, Finset.mem_Ico.mpr ⟨Nat.zero_le _, by omega⟩, by omega⟩
    · intro k hk
      simp only [Finset.mem_Ico] at hk
      congr 2; omega
  rw [hrev]
  clear hrev
  induction n with
  | zero => omega
  | succ m ih =>
    cases m with
    | zero => simp
    | succ m' =>
      rw [Finset.sum_range_succ]
      have ihm := ih (by omega)
      have hstep : (1 : ℝ) / ((m' + 1 + 1 : ℕ) : ℝ) ≤
          Real.log ((m' + 1 + 1 : ℕ) : ℝ) - Real.log ((m' + 1 : ℕ) : ℝ) := by
        have hpos1 : (0 : ℝ) < ((m' + 1 : ℕ) : ℝ) := by positivity
        have hpos2 : (0 : ℝ) < ((m' + 1 + 1 : ℕ) : ℝ) := by positivity
        have hlog := Real.log_le_sub_one_of_pos (div_pos hpos1 hpos2)
        rw [Real.log_div hpos1.ne' hpos2.ne'] at hlog
        have hdiff : ((m' + 1 : ℕ) : ℝ) / ((m' + 1 + 1 : ℕ) : ℝ) - 1 =
            -(1 / ((m' + 1 + 1 : ℕ) : ℝ)) := by
          push_cast
          field_simp [hpos2.ne']
          ring
        linarith
      linarith

private lemma avg_totalProposals_le {n : ℕ} (hn : 1 ≤ n) :
    avg (totalProposals (n := n)) ≤ (n : ℝ) * (1 + Real.log (n : ℝ)) := by
  have hfixed_M : ∀ M : Fin n → Matching n,
      (∑ W : Fin n → Matching n, totalProposals (W, M)) / (Fintype.card (Fin n → Matching n) : ℝ) ≤
        (n : ℝ) * (1 + Real.log (n : ℝ)) := by
    intro M
    have hv0 : validGS M (initGS n) := by
      refine ⟨fun _ => List.nodup_nil, fun _ => Nat.zero_le n, ?_, ?_, ?_⟩ <;> simp [initGS]
    have hcomp_univ : compat (initGS n).hist = Finset.univ := by
      ext W
      simp only [compat, Finset.mem_filter, Finset.mem_univ, true_and, iff_true]
      intro i r hr _; simp [initGS] at hr
    have hcard_pos : 0 < (compat (initGS n).hist).card := by
      rw [hcomp_univ, Finset.card_univ]; exact Fintype.card_pos
    have hcc := couponCollector_aux M (n * n) (initGS n) hv0 (by simp [initGS]) hcard_pos
    have hmatched0 : matchedMenCount (initGS n).engaged = 0 := by
      unfold matchedMenCount initGS; simp
    rw [hcomp_univ, Finset.card_univ, hmatched0] at hcc
    have hsum_eq : ∑ W : Fin n → Matching n, totalProposals (W, M) =
        ∑ W ∈ (Finset.univ : Finset (Fin n → Matching n)),
          (((∑ u : Fin n, ((gsRunAux W M (n * n) (initGS n)).hist u).length : ℕ) : ℝ) -
            ((∑ u : Fin n, ((initGS n).hist u).length : ℕ) : ℝ)) := by
      refine Finset.sum_congr rfl fun W _ => ?_
      obtain ⟨-, -, hlen, -⟩ := gsRun_proposerOptimal (W, M)
      have h0 : ∑ u : Fin n, ((initGS n).hist u).length = 0 := by simp [initGS]
      rw [h0, Nat.cast_zero, sub_zero, Nat.cast_sum]
      unfold totalProposals
      refine Finset.sum_congr rfl fun u _ => ?_
      change _ = (((gsRun (W, M)).hist u).length : ℝ)
      rw [hlen u]
    rw [hsum_eq]
    refine hcc.trans ?_
    unfold couponBound
    have hpull : ∑ k ∈ Finset.Ico 0 n, (n : ℝ) / ((n - k : ℕ) : ℝ) =
        (n : ℝ) * ∑ k ∈ Finset.Ico 0 n, (1 : ℝ) / ((n - k : ℕ) : ℝ) := by
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun k _ => by ring
    rw [hpull]
    exact mul_le_mul_of_nonneg_left (harmonic_le_one_add_log n hn) (Nat.cast_nonneg n)
  unfold avg
  have hcard : (Fintype.card (Profile n) : ℝ) =
      (Fintype.card (Fin n → Matching n) : ℝ) * (Fintype.card (Fin n → Matching n) : ℝ) := by
    simp [Profile, Fintype.card_prod]
  rw [Fintype.sum_prod_type, Finset.sum_comm, hcard, ← div_div, Finset.sum_div]
  have hpos : (0 : ℝ) < (Fintype.card (Fin n → Matching n) : ℝ) := by
    exact_mod_cast Fintype.card_pos (α := Fin n → Matching n)
  calc (∑ M : Fin n → Matching n,
          (∑ W : Fin n → Matching n, totalProposals (W, M)) / (Fintype.card (Fin n → Matching n) : ℝ)) /
        (Fintype.card (Fin n → Matching n) : ℝ)
      ≤ (∑ _M : Fin n → Matching n, ((n : ℝ) * (1 + Real.log (n : ℝ)))) /
          (Fintype.card (Fin n → Matching n) : ℝ) :=
        div_le_div_of_nonneg_right (Finset.sum_le_sum fun M _ => hfixed_M M) hpos.le
    _ = (n : ℝ) * (1 + Real.log (n : ℝ)) := by
        rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, mul_div_cancel_left₀ _ hpos.ne']

-- Section 4: Asymptotic limits closing all three clauses of H4

-- Section 2: Uniform-rank identities and triangle-witness bounds

private lemma avg_perm_eval {n : ℕ} (j : Fin n) (f : Fin n → ℝ) :
    (∑ π : Matching n, f (π j)) / (Fintype.card (Matching n) : ℝ) =
      (∑ r : Fin n, f r) / (n : ℝ) := by
  by_cases hn0 : n = 0
  · subst hn0; exact Fin.elim0 j
  have hfiber : ∀ r : Fin n,
      (Finset.univ.filter fun π : Matching n => π j = r).card * n =
        Fintype.card (Matching n) := by
    intro r
    have heq : ∀ r₁ r₂ : Fin n,
        (Finset.univ.filter fun π : Matching n => π j = r₁).card =
          (Finset.univ.filter fun π : Matching n => π j = r₂).card := by
      intro r₁ r₂
      refine Finset.card_bij (fun π _ => π.trans (Equiv.swap r₁ r₂)) ?_ ?_ ?_
      · intro π hπ
        simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hπ ⊢
        simp [hπ]
      · intro π₁ _ π₂ _ h
        refine Equiv.ext fun a => ?_
        have h1 := Equiv.congr_fun h a
        simp only [Equiv.trans_apply] at h1
        exact (Equiv.swap r₁ r₂).injective h1
      · intro π hπ
        refine ⟨π.trans (Equiv.swap r₁ r₂), ?_, ?_⟩
        · simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hπ ⊢
          simp [hπ]
        · ext a; simp
    have hsum : ∑ r' : Fin n, (Finset.univ.filter fun π : Matching n => π j = r').card =
        Fintype.card (Matching n) := by
      rw [← Finset.card_biUnion]
      · have hun : Finset.univ.biUnion (fun r' : Fin n => Finset.univ.filter fun π : Matching n => π j = r') =
            Finset.univ := by
          ext π; simp
        rw [hun, Finset.card_univ]
      · intro r₁ _ r₂ _ hne
        refine Finset.disjoint_left.mpr fun π h1 h2 => hne ?_
        exact ((Finset.mem_filter.mp h1).2).symm.trans (Finset.mem_filter.mp h2).2
    have hconst : ∑ r' : Fin n, (Finset.univ.filter fun π : Matching n => π j = r').card =
        ∑ _r' : Fin n, (Finset.univ.filter fun π : Matching n => π j = r).card :=
      Finset.sum_congr rfl fun r' _ => heq r' r
    rw [hconst, Finset.sum_const, Finset.card_univ, Fintype.card_fin, smul_eq_mul, mul_comm] at hsum
    exact hsum
  have hsum_split : ∑ π : Matching n, f (π j) =
      ∑ r : Fin n, ((Finset.univ.filter fun π : Matching n => π j = r).card : ℝ) * f r := by
    rw [← Finset.sum_fiberwise_of_maps_to (g := fun π : Matching n => π j)
      (t := Finset.univ) (fun _ _ => Finset.mem_univ _)]
    refine Finset.sum_congr rfl fun r _ => ?_
    have hcongr : ∑ π ∈ Finset.univ.filter (fun π : Matching n => π j = r), f (π j) =
        ∑ _π ∈ Finset.univ.filter (fun π : Matching n => π j = r), f r :=
      Finset.sum_congr rfl fun π hπ => by rw [(Finset.mem_filter.mp hπ).2]
    rw [hcongr, Finset.sum_const, nsmul_eq_mul]
  have hn_pos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast Nat.pos_of_ne_zero hn0
  have hcard_pos : (0 : ℝ) < (Fintype.card (Matching n) : ℝ) := by
    exact_mod_cast (Fintype.card_pos (α := Matching n))
  rw [hsum_split]
  have hcoef : ∀ r : Fin n,
      ((Finset.univ.filter fun π : Matching n => π j = r).card : ℝ) =
        (Fintype.card (Matching n) : ℝ) / (n : ℝ) := by
    intro r
    have h1 : ((Finset.univ.filter fun π : Matching n => π j = r).card : ℝ) * (n : ℝ) =
        (Fintype.card (Matching n) : ℝ) := by exact_mod_cast hfiber r
    exact eq_div_of_mul_eq hn_pos.ne' h1
  simp_rw [hcoef]
  rw [← Finset.mul_sum]
  field_simp [hn_pos.ne', hcard_pos.ne']

private lemma avg_coord_eval {n : ℕ} (i j : Fin n) (f : Fin n → ℝ) :
    (∑ W : Fin n → Matching n, f (W i j)) / (Fintype.card (Fin n → Matching n) : ℝ) =
      (∑ r : Fin n, f r) / (n : ℝ) := by
  classical
  let e : (Fin n → Matching n) ≃ Matching n × ({u : Fin n // u ≠ i} → Matching n) :=
    (Equiv.piEquivPiSubtypeProd (fun u : Fin n => u = i) (fun _ => Matching n)).trans
      (Equiv.prodCongr (Equiv.funUnique {u : Fin n // u = i} (Matching n)) (Equiv.refl _))
  have hsum : ∑ W : Fin n → Matching n, f (W i j) =
      (Fintype.card ({u : Fin n // u ≠ i} → Matching n) : ℝ) * ∑ π : Matching n, f (π j) := by
    rw [← Equiv.sum_comp e.symm]
    rw [Fintype.sum_prod_type]
    have hval : ∀ (π : Matching n) (rest : {u : Fin n // u ≠ i} → Matching n),
        e.symm (π, rest) i = π := by
      intro π rest
      simp [e]
    simp_rw [hval]
    rw [Finset.sum_comm]
    simp only [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
  have hcard : (Fintype.card (Fin n → Matching n) : ℝ) =
      (Fintype.card (Matching n) : ℝ) * (Fintype.card ({u : Fin n // u ≠ i} → Matching n) : ℝ) := by
    exact_mod_cast (Fintype.card_congr e).trans (Fintype.card_prod _ _)
  have hrest_pos : (0 : ℝ) < (Fintype.card ({u : Fin n // u ≠ i} → Matching n) : ℝ) := by
    exact_mod_cast (Fintype.card_pos (α := {u : Fin n // u ≠ i} → Matching n))
  rw [hsum, hcard, mul_comm (Fintype.card (Matching n) : ℝ), mul_div_mul_left _ _ hrest_pos.ne']
  exact avg_perm_eval j f

private lemma avg_tagged_ranks {n : ℕ} (hn : 1 ≤ n) (F : Fin n → Fin n → ℝ) :
    avg (fun x : TaggedState n => F (x.2.1 x.1.1 x.1.2) (x.2.2 x.1.2 x.1.1)) =
      (∑ r : Fin n, ∑ s : Fin n, F r s) / ((n : ℝ) * (n : ℝ)) := by
  have hn_pos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast (by omega : 0 < n)
  have hfixed_ij : ∀ (i j : Fin n),
      (∑ p : Profile n, F (p.1 i j) (p.2 j i)) / (Fintype.card (Profile n) : ℝ) =
        (∑ r : Fin n, ∑ s : Fin n, F r s) / ((n : ℝ) * (n : ℝ)) := by
    intro i j
    have hcard : (Fintype.card (Profile n) : ℝ) =
        (Fintype.card (Fin n → Matching n) : ℝ) * (Fintype.card (Fin n → Matching n) : ℝ) := by
      simp [Profile, Fintype.card_prod]
    rw [Fintype.sum_prod_type, hcard, ← div_div, Finset.sum_div]
    have hinner : ∀ W : Fin n → Matching n,
        (∑ M : Fin n → Matching n, F (W i j) (M j i)) / (Fintype.card (Fin n → Matching n) : ℝ) =
          (∑ s : Fin n, F (W i j) s) / (n : ℝ) :=
      fun W => avg_coord_eval j i (fun s => F (W i j) s)
    simp_rw [hinner]
    rw [← Finset.sum_div, div_right_comm]
    rw [avg_coord_eval i j (fun r => ∑ s : Fin n, F r s), div_div]
  unfold avg
  have hcard_tag : (Fintype.card (TaggedState n) : ℝ) =
      (Fintype.card (Profile n) : ℝ) * ((n : ℝ) * (n : ℝ)) := by
    simp [TaggedState, Fintype.card_prod, Fintype.card_fin, mul_comm]
  rw [Fintype.sum_prod_type, hcard_tag, ← div_div, Finset.sum_div]
  have hinner : ∀ ij : Fin n × Fin n,
      (∑ p : Profile n, F (p.1 ij.1 ij.2) (p.2 ij.2 ij.1)) / (Fintype.card (Profile n) : ℝ) =
        (∑ r : Fin n, ∑ s : Fin n, F r s) / ((n : ℝ) * (n : ℝ)) :=
    fun ij => hfixed_ij ij.1 ij.2
  simp_rw [hinner]
  rw [Finset.sum_const, Finset.card_univ, Fintype.card_prod, Fintype.card_fin, nsmul_eq_mul,
    Nat.cast_mul]
  field_simp [hn_pos.ne']

private noncomputable def hbar1 (n : ℕ) (r : Fin n) : ℝ := avg (triangle n r)
private noncomputable def hbar2 (n : ℕ) (s : Fin n) : ℝ := avg (fun r : Fin n => triangle n r s)
private noncomputable def hbar0 (n : ℕ) : ℝ := avg (fun r : Fin n => avg (triangle n r))

private lemma triangle_nonneg (n : ℕ) (r s : Fin n) : 0 ≤ triangle n r s := le_max_left _ _
private lemma triangle_le_one {n : ℕ} (hn : 2 ≤ n) (r s : Fin n) : triangle n r s ≤ 1 := by
  unfold triangle
  have hlog_pos : 0 < Real.log (n : ℝ) := Real.log_pos (by exact_mod_cast (by omega : 1 < n))
  have hn_pos : (0 : ℝ) < (n : ℝ) := by positivity
  have hterm : 0 ≤ (((r.val + 1 : ℕ) : ℝ) / Real.log (n : ℝ) +
      ((s.val + 1 : ℕ) : ℝ) * Real.log (n : ℝ) / (n : ℝ)) / 4 := by positivity
  exact max_le (by norm_num) (by linarith)

private lemma hbar1_le {n : ℕ} (hn : 2 ≤ n) (r : Fin n) :
    hbar1 n r ≤ 4 / Real.log (n : ℝ) := by
  have hlog_pos : 0 < Real.log (n : ℝ) := Real.log_pos (by exact_mod_cast (by omega : 1 < n))
  have hn_pos : (0 : ℝ) < (n : ℝ) := by positivity
  unfold hbar1 avg
  rw [Fintype.card_fin]
  let S : Finset (Fin n) := Finset.univ.filter fun s : Fin n =>
    ((s.val + 1 : ℕ) : ℝ) * Real.log (n : ℝ) / (n : ℝ) ≤ 4
  have hzero : ∀ s : Fin n, s ∉ S → triangle n r s = 0 := by
    intro s hs
    have hgt : 4 < ((s.val + 1 : ℕ) : ℝ) * Real.log (n : ℝ) / (n : ℝ) := by
      simpa [S] using hs
    have hr_nn : 0 ≤ ((r.val + 1 : ℕ) : ℝ) / Real.log (n : ℝ) := by positivity
    unfold triangle
    exact max_eq_left (by linarith)
  have hsum_le : ∑ s : Fin n, triangle n r s ≤ (S.card : ℝ) := by
    calc ∑ s : Fin n, triangle n r s
        = ∑ s ∈ S, triangle n r s := by
          symm
          exact Finset.sum_subset (Finset.subset_univ S) fun s _ hs => hzero s hs
      _ ≤ ∑ _s ∈ S, (1 : ℝ) := Finset.sum_le_sum fun s _ => triangle_le_one hn r s
      _ = (S.card : ℝ) := by simp
  have hcard_le : (S.card : ℝ) ≤ 4 * (n : ℝ) / Real.log (n : ℝ) := by
    let M : ℕ := ⌊4 * (n : ℝ) / Real.log (n : ℝ)⌋₊
    have hsub : S.image Fin.val ⊆ Finset.range M := by
      intro x hx
      rcases Finset.mem_image.mp hx with ⟨s, hs, rfl⟩
      have hle : ((s.val + 1 : ℕ) : ℝ) * Real.log (n : ℝ) / (n : ℝ) ≤ 4 := (Finset.mem_filter.mp hs).2
      have hle2 : ((s.val + 1 : ℕ) : ℝ) ≤ 4 * (n : ℝ) / Real.log (n : ℝ) := by
        rw [le_div_iff₀ hlog_pos]
        rw [div_le_iff₀ hn_pos] at hle
        linarith
      have hnat : s.val + 1 ≤ M := Nat.le_floor hle2
      exact Finset.mem_range.mpr (by omega)
    have h1 : S.card ≤ M := by
      calc S.card = (S.image Fin.val).card := (Finset.card_image_of_injective _ Fin.val_injective).symm
        _ ≤ (Finset.range M).card := Finset.card_le_card hsub
        _ = M := Finset.card_range M
    calc (S.card : ℝ) ≤ (M : ℝ) := Nat.cast_le.mpr h1
      _ ≤ 4 * (n : ℝ) / Real.log (n : ℝ) := Nat.floor_le (by positivity)
  calc (∑ s : Fin n, triangle n r s) / (n : ℝ)
      ≤ (S.card : ℝ) / (n : ℝ) := div_le_div_of_nonneg_right hsum_le hn_pos.le
    _ ≤ (4 * (n : ℝ) / Real.log (n : ℝ)) / (n : ℝ) := div_le_div_of_nonneg_right hcard_le hn_pos.le
    _ = 4 / Real.log (n : ℝ) := by field_simp [hn_pos.ne', hlog_pos.ne']

private lemma hbar2_le {n : ℕ} (hn : 2 ≤ n) (s : Fin n) :
    hbar2 n s ≤ 4 * Real.log (n : ℝ) / (n : ℝ) := by
  have hlog_pos : 0 < Real.log (n : ℝ) := Real.log_pos (by exact_mod_cast (by omega : 1 < n))
  have hn_pos : (0 : ℝ) < (n : ℝ) := by positivity
  unfold hbar2 avg
  rw [Fintype.card_fin]
  let R : Finset (Fin n) := Finset.univ.filter fun r : Fin n =>
    ((r.val + 1 : ℕ) : ℝ) / Real.log (n : ℝ) ≤ 4
  have hzero : ∀ r : Fin n, r ∉ R → triangle n r s = 0 := by
    intro r hr
    have hgt : 4 < ((r.val + 1 : ℕ) : ℝ) / Real.log (n : ℝ) := by simpa [R] using hr
    have hs_nn : 0 ≤ ((s.val + 1 : ℕ) : ℝ) * Real.log (n : ℝ) / (n : ℝ) := by positivity
    unfold triangle
    exact max_eq_left (by linarith)
  have hsum_le : ∑ r : Fin n, triangle n r s ≤ (R.card : ℝ) := by
    calc ∑ r : Fin n, triangle n r s
        = ∑ r ∈ R, triangle n r s := by
          symm
          exact Finset.sum_subset (Finset.subset_univ R) fun r _ hr => hzero r hr
      _ ≤ ∑ _r ∈ R, (1 : ℝ) := Finset.sum_le_sum fun r _ => triangle_le_one hn r s
      _ = (R.card : ℝ) := by simp
  have hcard_le : (R.card : ℝ) ≤ 4 * Real.log (n : ℝ) := by
    let M : ℕ := ⌊4 * Real.log (n : ℝ)⌋₊
    have hsub : R.image Fin.val ⊆ Finset.range M := by
      intro x hx
      rcases Finset.mem_image.mp hx with ⟨r, hr, rfl⟩
      have hle : ((r.val + 1 : ℕ) : ℝ) / Real.log (n : ℝ) ≤ 4 := (Finset.mem_filter.mp hr).2
      have hle2 : ((r.val + 1 : ℕ) : ℝ) ≤ 4 * Real.log (n : ℝ) := (div_le_iff₀ hlog_pos).mp hle
      have hnat : r.val + 1 ≤ M := Nat.le_floor hle2
      exact Finset.mem_range.mpr (by omega)
    have h1 : R.card ≤ M := by
      calc R.card = (R.image Fin.val).card := (Finset.card_image_of_injective _ Fin.val_injective).symm
        _ ≤ (Finset.range M).card := Finset.card_le_card hsub
        _ = M := Finset.card_range M
    calc (R.card : ℝ) ≤ (M : ℝ) := Nat.cast_le.mpr h1
      _ ≤ 4 * Real.log (n : ℝ) := Nat.floor_le (by positivity)
  exact div_le_div_of_nonneg_right (hsum_le.trans hcard_le) hn_pos.le

private lemma hbar0_le {n : ℕ} (hn : 2 ≤ n) : hbar0 n ≤ 16 / (n : ℝ) := by
  have hlog_pos : 0 < Real.log (n : ℝ) := Real.log_pos (by exact_mod_cast (by omega : 1 < n))
  have hn_pos : (0 : ℝ) < (n : ℝ) := by positivity
  unfold hbar0
  rw [avg, Fintype.card_fin]
  let R : Finset (Fin n) := Finset.univ.filter fun r : Fin n =>
    ((r.val + 1 : ℕ) : ℝ) / Real.log (n : ℝ) ≤ 4
  have hzero : ∀ r : Fin n, r ∉ R → hbar1 n r = 0 := by
    intro r hr
    have hgt : 4 < ((r.val + 1 : ℕ) : ℝ) / Real.log (n : ℝ) := by simpa [R] using hr
    unfold hbar1 avg
    have h0 : ∀ s : Fin n, triangle n r s = 0 := fun s => by
      have hs_nn : 0 ≤ ((s.val + 1 : ℕ) : ℝ) * Real.log (n : ℝ) / (n : ℝ) := by positivity
      unfold triangle
      exact max_eq_left (by linarith)
    simp [h0]
  have hcard_le : (R.card : ℝ) ≤ 4 * Real.log (n : ℝ) := by
    let M : ℕ := ⌊4 * Real.log (n : ℝ)⌋₊
    have hsub : R.image Fin.val ⊆ Finset.range M := by
      intro x hx
      rcases Finset.mem_image.mp hx with ⟨r, hr, rfl⟩
      have hle : ((r.val + 1 : ℕ) : ℝ) / Real.log (n : ℝ) ≤ 4 := (Finset.mem_filter.mp hr).2
      have hle2 : ((r.val + 1 : ℕ) : ℝ) ≤ 4 * Real.log (n : ℝ) := (div_le_iff₀ hlog_pos).mp hle
      have hnat : r.val + 1 ≤ M := Nat.le_floor hle2
      exact Finset.mem_range.mpr (by omega)
    have h1 : R.card ≤ M := by
      calc R.card = (R.image Fin.val).card := (Finset.card_image_of_injective _ Fin.val_injective).symm
        _ ≤ (Finset.range M).card := Finset.card_le_card hsub
        _ = M := Finset.card_range M
    calc (R.card : ℝ) ≤ (M : ℝ) := Nat.cast_le.mpr h1
      _ ≤ 4 * Real.log (n : ℝ) := Nat.floor_le (by positivity)
  have hsum_le : ∑ r : Fin n, avg (triangle n r) ≤ (R.card : ℝ) * (4 / Real.log (n : ℝ)) := by
    calc ∑ r : Fin n, avg (triangle n r)
        = ∑ r ∈ R, hbar1 n r := by
          symm
          exact Finset.sum_subset (Finset.subset_univ R) fun r _ hr => hzero r hr
      _ ≤ ∑ _r ∈ R, (4 / Real.log (n : ℝ)) := Finset.sum_le_sum fun r _ => hbar1_le hn r
      _ = (R.card : ℝ) * (4 / Real.log (n : ℝ)) := by rw [Finset.sum_const, nsmul_eq_mul]
  calc (∑ r : Fin n, avg (triangle n r)) / (n : ℝ)
      ≤ ((R.card : ℝ) * (4 / Real.log (n : ℝ))) / (n : ℝ) := div_le_div_of_nonneg_right hsum_le hn_pos.le
    _ ≤ ((4 * Real.log (n : ℝ)) * (4 / Real.log (n : ℝ))) / (n : ℝ) :=
        div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_right hcard_le (by positivity)) hn_pos.le
    _ = 16 / (n : ℝ) := by field_simp [hn_pos.ne', hlog_pos.ne']; ring

private lemma sum_hbar1_sq_le {n : ℕ} (hn : 2 ≤ n) :
    ∑ r : Fin n, hbar1 n r ^ 2 ≤ 64 / Real.log (n : ℝ) := by
  have hlog_pos : 0 < Real.log (n : ℝ) := Real.log_pos (by exact_mod_cast (by omega : 1 < n))
  let R : Finset (Fin n) := Finset.univ.filter fun r : Fin n =>
    ((r.val + 1 : ℕ) : ℝ) / Real.log (n : ℝ) ≤ 4
  have hzero : ∀ r : Fin n, r ∉ R → hbar1 n r ^ 2 = 0 := by
    intro r hr
    have hgt : 4 < ((r.val + 1 : ℕ) : ℝ) / Real.log (n : ℝ) := by simpa [R] using hr
    have h0 : hbar1 n r = 0 := by
      unfold hbar1 avg
      have ht : ∀ s : Fin n, triangle n r s = 0 := fun s => by
        have hs_nn : 0 ≤ ((s.val + 1 : ℕ) : ℝ) * Real.log (n : ℝ) / (n : ℝ) := by positivity
        unfold triangle; exact max_eq_left (by linarith)
      simp [ht]
    simp [h0]
  have hcard_le : (R.card : ℝ) ≤ 4 * Real.log (n : ℝ) := by
    let M : ℕ := ⌊4 * Real.log (n : ℝ)⌋₊
    have hsub : R.image Fin.val ⊆ Finset.range M := by
      intro x hx
      rcases Finset.mem_image.mp hx with ⟨r, hr, rfl⟩
      have hle : ((r.val + 1 : ℕ) : ℝ) / Real.log (n : ℝ) ≤ 4 := (Finset.mem_filter.mp hr).2
      have hle2 : ((r.val + 1 : ℕ) : ℝ) ≤ 4 * Real.log (n : ℝ) := (div_le_iff₀ hlog_pos).mp hle
      exact Finset.mem_range.mpr (by have := Nat.le_floor hle2; omega)
    have h1 : R.card ≤ M := by
      calc R.card = (R.image Fin.val).card := (Finset.card_image_of_injective _ Fin.val_injective).symm
        _ ≤ (Finset.range M).card := Finset.card_le_card hsub
        _ = M := Finset.card_range M
    exact (Nat.cast_le.mpr h1).trans (Nat.floor_le (by positivity))
  have hnn : ∀ r : Fin n, 0 ≤ hbar1 n r := fun r =>
    div_nonneg (Finset.sum_nonneg fun s _ => triangle_nonneg n r s) (Nat.cast_nonneg _)
  calc ∑ r : Fin n, hbar1 n r ^ 2
      = ∑ r ∈ R, hbar1 n r ^ 2 := by
        symm; exact Finset.sum_subset (Finset.subset_univ R) fun r _ hr => hzero r hr
    _ ≤ ∑ _r ∈ R, (4 / Real.log (n : ℝ)) ^ 2 :=
        Finset.sum_le_sum fun r _ => sq_le_sq' (by linarith [hnn r, hbar1_le hn r]) (hbar1_le hn r)
    _ = (R.card : ℝ) * (4 / Real.log (n : ℝ)) ^ 2 := by rw [Finset.sum_const, nsmul_eq_mul]
    _ ≤ (4 * Real.log (n : ℝ)) * (4 / Real.log (n : ℝ)) ^ 2 :=
        mul_le_mul_of_nonneg_right hcard_le (sq_nonneg _)
    _ = 64 / Real.log (n : ℝ) := by field_simp [hlog_pos.ne']; ring

private lemma sum_hbar2_sq_le {n : ℕ} (hn : 2 ≤ n) :
    ∑ s : Fin n, hbar2 n s ^ 2 ≤ 64 * Real.log (n : ℝ) / (n : ℝ) := by
  have hlog_pos : 0 < Real.log (n : ℝ) := Real.log_pos (by exact_mod_cast (by omega : 1 < n))
  have hn_pos : (0 : ℝ) < (n : ℝ) := by positivity
  let S : Finset (Fin n) := Finset.univ.filter fun s : Fin n =>
    ((s.val + 1 : ℕ) : ℝ) * Real.log (n : ℝ) / (n : ℝ) ≤ 4
  have hzero : ∀ s : Fin n, s ∉ S → hbar2 n s ^ 2 = 0 := by
    intro s hs
    have hgt : 4 < ((s.val + 1 : ℕ) : ℝ) * Real.log (n : ℝ) / (n : ℝ) := by simpa [S] using hs
    have h0 : hbar2 n s = 0 := by
      unfold hbar2 avg
      have ht : ∀ r : Fin n, triangle n r s = 0 := fun r => by
        have hr_nn : 0 ≤ ((r.val + 1 : ℕ) : ℝ) / Real.log (n : ℝ) := by positivity
        unfold triangle; exact max_eq_left (by linarith)
      simp [ht]
    simp [h0]
  have hcard_le : (S.card : ℝ) ≤ 4 * (n : ℝ) / Real.log (n : ℝ) := by
    let M : ℕ := ⌊4 * (n : ℝ) / Real.log (n : ℝ)⌋₊
    have hsub : S.image Fin.val ⊆ Finset.range M := by
      intro x hx
      rcases Finset.mem_image.mp hx with ⟨s, hs, rfl⟩
      have hle : ((s.val + 1 : ℕ) : ℝ) * Real.log (n : ℝ) / (n : ℝ) ≤ 4 := (Finset.mem_filter.mp hs).2
      have hle2 : ((s.val + 1 : ℕ) : ℝ) ≤ 4 * (n : ℝ) / Real.log (n : ℝ) := by
        rw [le_div_iff₀ hlog_pos]; rw [div_le_iff₀ hn_pos] at hle; linarith
      exact Finset.mem_range.mpr (by have := Nat.le_floor hle2; omega)
    have h1 : S.card ≤ M := by
      calc S.card = (S.image Fin.val).card := (Finset.card_image_of_injective _ Fin.val_injective).symm
        _ ≤ (Finset.range M).card := Finset.card_le_card hsub
        _ = M := Finset.card_range M
    exact (Nat.cast_le.mpr h1).trans (Nat.floor_le (by positivity))
  have hnn : ∀ s : Fin n, 0 ≤ hbar2 n s := fun s =>
    div_nonneg (Finset.sum_nonneg fun r _ => triangle_nonneg n r s) (Nat.cast_nonneg _)
  calc ∑ s : Fin n, hbar2 n s ^ 2
      = ∑ s ∈ S, hbar2 n s ^ 2 := by
        symm; exact Finset.sum_subset (Finset.subset_univ S) fun s _ hs => hzero s hs
    _ ≤ ∑ _s ∈ S, (4 * Real.log (n : ℝ) / (n : ℝ)) ^ 2 :=
        Finset.sum_le_sum fun s _ => sq_le_sq' (by linarith [hnn s, hbar2_le hn s]) (hbar2_le hn s)
    _ = (S.card : ℝ) * (4 * Real.log (n : ℝ) / (n : ℝ)) ^ 2 := by rw [Finset.sum_const, nsmul_eq_mul]
    _ ≤ (4 * (n : ℝ) / Real.log (n : ℝ)) * (4 * Real.log (n : ℝ) / (n : ℝ)) ^ 2 :=
        mul_le_mul_of_nonneg_right hcard_le (sq_nonneg _)
    _ = 64 * Real.log (n : ℝ) / (n : ℝ) := by field_simp [hn_pos.ne', hlog_pos.ne']; ring

private lemma triangle_sq_sum_le {n : ℕ} (hn : 2 ≤ n) :
    (∑ r : Fin n, ∑ s : Fin n, triangle n r s ^ 2) / (n : ℝ) ≤ 4 / 3 := by
  have hlog_pos : 0 < Real.log (n : ℝ) := Real.log_pos (by exact_mod_cast (by omega : 1 < n))
  have hn_pos : (0 : ℝ) < (n : ℝ) := by positivity
  let dx : ℝ := 1 / (4 * Real.log (n : ℝ))
  let dy : ℝ := Real.log (n : ℝ) / (4 * (n : ℝ))
  have hdx_pos : 0 < dx := by positivity
  have hdy_pos : 0 < dy := by positivity
  have hcube_step : ∀ (u h : ℝ), 0 ≤ h →
      3 * h * max 0 (u - h) ^ 2 ≤ max 0 u ^ 3 - max 0 (u - h) ^ 3 := by
    intro u h hh
    by_cases hu : h ≤ u
    · have h1 : max 0 u = u := max_eq_right (by linarith)
      have h2 : max 0 (u - h) = u - h := max_eq_right (by linarith)
      rw [h1, h2]
      nlinarith [sq_nonneg (u - h), sq_nonneg h]
    · have h2 : max 0 (u - h) = 0 := max_eq_left (by linarith)
      rw [h2]
      have h1 : 0 ≤ max 0 u := le_max_left _ _
      nlinarith [sq_nonneg (max 0 u)]
  have hquart_step : ∀ (u h : ℝ), 0 ≤ h →
      4 * h * max 0 (u - h) ^ 3 ≤ max 0 u ^ 4 - max 0 (u - h) ^ 4 := by
    intro u h hh
    by_cases hu : h ≤ u
    · have h1 : max 0 u = u := max_eq_right (by linarith)
      have h2 : max 0 (u - h) = u - h := max_eq_right (by linarith)
      rw [h1, h2]
      have hb : 0 ≤ u - h := by linarith
      have hdiff : u ^ 4 - (u - h) ^ 4 - 4 * h * (u - h) ^ 3 =
          h ^ 2 * (6 * (u - h) ^ 2 + 4 * h * (u - h) + h ^ 2) := by ring
      nlinarith [sq_nonneg h, sq_nonneg (u - h), mul_nonneg hh hb]
    · have h2 : max 0 (u - h) = 0 := max_eq_left (by linarith)
      rw [h2]
      have h1 : 0 ≤ max 0 u := le_max_left _ _
      have hsq : 0 ≤ max 0 u ^ 2 := sq_nonneg _
      nlinarith
  have hinner : ∀ r : Fin n,
      3 * dy * (∑ s : Fin n, triangle n r s ^ 2) ≤ max 0 (1 - ((r.val + 1 : ℕ) : ℝ) * dx) ^ 3 := by
    intro r
    rw [Finset.mul_sum]
    have hrew : ∑ s : Fin n, 3 * dy * triangle n r s ^ 2 =
        ∑ s ∈ Finset.range n, 3 * dy * max 0 ((1 - ((r.val + 1 : ℕ) : ℝ) * dx - (s : ℝ) * dy) - dy) ^ 2 := by
      unfold triangle
      rw [Fin.sum_univ_eq_sum_range (fun s => 3 * dy * max 0 (1 - (((r.val + 1 : ℕ) : ℝ) / Real.log (n : ℝ) +
          ((s + 1 : ℕ) : ℝ) * Real.log (n : ℝ) / (n : ℝ)) / 4) ^ 2)]
      refine Finset.sum_congr rfl fun s _ => ?_
      congr 2
      simp only [dx, dy, Nat.cast_add, Nat.cast_one]
      ring
    rw [hrew]
    have htele : ∑ s ∈ Finset.range n,
        (max 0 (1 - ((r.val + 1 : ℕ) : ℝ) * dx - (s : ℝ) * dy) ^ 3 -
         max 0 (1 - ((r.val + 1 : ℕ) : ℝ) * dx - ((s + 1 : ℕ) : ℝ) * dy) ^ 3) =
        max 0 (1 - ((r.val + 1 : ℕ) : ℝ) * dx - (0 : ℝ) * dy) ^ 3 -
        max 0 (1 - ((r.val + 1 : ℕ) : ℝ) * dx - (n : ℝ) * dy) ^ 3 := by
      simpa using Finset.sum_range_sub' (fun s => max 0 (1 - ((r.val + 1 : ℕ) : ℝ) * dx - (s : ℝ) * dy) ^ 3) n
    have hle : ∑ s ∈ Finset.range n,
          3 * dy * max 0 ((1 - ((r.val + 1 : ℕ) : ℝ) * dx - (s : ℝ) * dy) - dy) ^ 2 ≤
        ∑ s ∈ Finset.range n,
          (max 0 (1 - ((r.val + 1 : ℕ) : ℝ) * dx - (s : ℝ) * dy) ^ 3 -
           max 0 (1 - ((r.val + 1 : ℕ) : ℝ) * dx - ((s + 1 : ℕ) : ℝ) * dy) ^ 3) := by
      refine Finset.sum_le_sum fun s _ => ?_
      have h1 := hcube_step (1 - ((r.val + 1 : ℕ) : ℝ) * dx - (s : ℝ) * dy) dy hdy_pos.le
      have heq : 1 - ((r.val + 1 : ℕ) : ℝ) * dx - (s : ℝ) * dy - dy =
          1 - ((r.val + 1 : ℕ) : ℝ) * dx - ((s + 1 : ℕ) : ℝ) * dy := by
        push_cast; ring
      rwa [← heq]
    have hnn3 : 0 ≤ max 0 (1 - ((r.val + 1 : ℕ) : ℝ) * dx - (n : ℝ) * dy) ^ 3 :=
      pow_nonneg (le_max_left _ _) 3
    calc _ ≤ _ := hle
      _ = _ := htele
      _ ≤ max 0 (1 - ((r.val + 1 : ℕ) : ℝ) * dx) ^ 3 := by simp only [zero_mul, sub_zero]; linarith
  have houter : 4 * dx * ∑ r : Fin n, max 0 (1 - ((r.val + 1 : ℕ) : ℝ) * dx) ^ 3 ≤ 1 := by
    rw [Finset.mul_sum, Fin.sum_univ_eq_sum_range (fun r => 4 * dx * max 0 (1 - ((r + 1 : ℕ) : ℝ) * dx) ^ 3)]
    have hle : ∑ r ∈ Finset.range n, 4 * dx * max 0 (1 - ((r + 1 : ℕ) : ℝ) * dx) ^ 3 ≤
        ∑ r ∈ Finset.range n, (max 0 (1 - (r : ℝ) * dx) ^ 4 - max 0 (1 - ((r + 1 : ℕ) : ℝ) * dx) ^ 4) := by
      refine Finset.sum_le_sum fun r _ => ?_
      have h1 := hquart_step (1 - (r : ℝ) * dx) dx hdx_pos.le
      have heq : 1 - (r : ℝ) * dx - dx = 1 - ((r + 1 : ℕ) : ℝ) * dx := by push_cast; ring
      rwa [heq] at h1
    have htele := Finset.sum_range_sub' (fun r => max 0 (1 - (r : ℝ) * dx) ^ 4) n
    have hnn4 : 0 ≤ max 0 (1 - (n : ℝ) * dx) ^ 4 := pow_nonneg (le_max_left _ _) 4
    have h0 : max 0 (1 - ((0 : ℕ) : ℝ) * dx) ^ 4 = 1 := by simp
    calc _ ≤ _ := hle
      _ = max 0 (1 - ((0 : ℕ) : ℝ) * dx) ^ 4 - max 0 (1 - (n : ℝ) * dx) ^ 4 := htele
      _ ≤ 1 := by rw [h0]; linarith
  have hprod : 4 * dx * (3 * dy) * (∑ r : Fin n, ∑ s : Fin n, triangle n r s ^ 2) ≤ 1 := by
    calc 4 * dx * (3 * dy) * (∑ r : Fin n, ∑ s : Fin n, triangle n r s ^ 2)
        = 4 * dx * ∑ r : Fin n, (3 * dy * ∑ s : Fin n, triangle n r s ^ 2) := by
          rw [mul_assoc, Finset.mul_sum]
      _ ≤ 4 * dx * ∑ r : Fin n, max 0 (1 - ((r.val + 1 : ℕ) : ℝ) * dx) ^ 3 :=
          mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun r _ => hinner r) (by positivity)
      _ ≤ 1 := houter
  have hcoef : 4 * dx * (3 * dy) = (3 / 4 : ℝ) / (n : ℝ) := by
    simp only [dx, dy]
    field_simp [hn_pos.ne', hlog_pos.ne']
  rw [hcoef] at hprod
  have hprod2 : (3 / 4 : ℝ) * ((∑ r : Fin n, ∑ s : Fin n, triangle n r s ^ 2) / (n : ℝ)) =
      (3 / 4 : ℝ) / (n : ℝ) * (∑ r : Fin n, ∑ s : Fin n, triangle n r s ^ 2) := by ring
  linarith

private lemma energy_eq_decomp (k : ℕ) :
    let n := k + 2
    energy k = (∑ r : Fin n, ∑ s : Fin n, triangle n r s ^ 2) / (n : ℝ) -
      ∑ r : Fin n, hbar1 n r ^ 2 - ∑ s : Fin n, hbar2 n s ^ 2 + (n : ℝ) * hbar0 n ^ 2 := by
  intro n
  have hn_pos : (0 : ℝ) < (n : ℝ) := by positivity
  unfold energy moment
  have havg := avg_tagged_ranks (n := n) (by omega)
    (fun r s => (triangle n r s - hbar1 n r - hbar2 n s + hbar0 n) ^ 2)
  have hcongr : avg (fun x : TaggedState n => witness k x * witness k x) =
      avg (fun x : TaggedState n =>
        (triangle n (x.2.1 x.1.1 x.1.2) (x.2.2 x.1.2 x.1.1) -
         hbar1 n (x.2.1 x.1.1 x.1.2) -
         hbar2 n (x.2.2 x.1.2 x.1.1) + hbar0 n) ^ 2) := by
    congr 1; ext x; unfold witness hbar1 hbar2 hbar0; ring
  rw [hcongr, havg]
  have hsum1 : ∀ r : Fin n, ∑ s : Fin n, triangle n r s = (n : ℝ) * hbar1 n r := by
    intro r; unfold hbar1 avg; rw [Fintype.card_fin, mul_div_cancel₀ _ hn_pos.ne']
  have hsum2 : ∀ s : Fin n, ∑ r : Fin n, triangle n r s = (n : ℝ) * hbar2 n s := by
    intro s; unfold hbar2 avg; rw [Fintype.card_fin, mul_div_cancel₀ _ hn_pos.ne']
  have hsum_h1 : ∑ r : Fin n, hbar1 n r = (n : ℝ) * hbar0 n := by
    unfold hbar0 hbar1 avg; rw [Fintype.card_fin, mul_div_cancel₀ _ hn_pos.ne']
  have hsum_h2 : ∑ s : Fin n, hbar2 n s = (n : ℝ) * hbar0 n := by
    have htot : ∑ r : Fin n, ∑ s : Fin n, triangle n r s = (n : ℝ) * ((n : ℝ) * hbar0 n) := by
      simp_rw [hsum1]; rw [← Finset.mul_sum, hsum_h1]
    have htot2 : ∑ r : Fin n, ∑ s : Fin n, triangle n r s = (n : ℝ) * ∑ s : Fin n, hbar2 n s := by
      rw [Finset.sum_comm]; simp_rw [hsum2]; rw [← Finset.mul_sum]
    exact mul_left_cancel₀ hn_pos.ne' (htot2.symm.trans htot)
  have hexpand : ∑ r : Fin n, ∑ s : Fin n, (triangle n r s - hbar1 n r - hbar2 n s + hbar0 n) ^ 2 =
      (∑ r : Fin n, ∑ s : Fin n, triangle n r s ^ 2) -
      (n : ℝ) * (∑ r : Fin n, hbar1 n r ^ 2) -
      (n : ℝ) * (∑ s : Fin n, hbar2 n s ^ 2) +
      (n : ℝ) * (n : ℝ) * hbar0 n ^ 2 := by
    have hterm : ∀ r s : Fin n,
        (triangle n r s - hbar1 n r - hbar2 n s + hbar0 n) ^ 2 =
        triangle n r s ^ 2 + hbar1 n r ^ 2 + hbar2 n s ^ 2 + hbar0 n ^ 2
        - 2 * triangle n r s * hbar1 n r - 2 * triangle n r s * hbar2 n s
        + 2 * triangle n r s * hbar0 n + 2 * hbar1 n r * hbar2 n s
        - 2 * hbar1 n r * hbar0 n - 2 * hbar2 n s * hbar0 n := by intros; ring
    simp_rw [hterm]
    simp only [Finset.sum_add_distrib, Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ,
      Fintype.card_fin, nsmul_eq_mul]
    have hc1 : ∑ r : Fin n, ∑ s : Fin n, 2 * triangle n r s * hbar1 n r =
        2 * (n : ℝ) * ∑ r : Fin n, hbar1 n r ^ 2 := by
      have : ∀ r : Fin n, ∑ s : Fin n, 2 * triangle n r s * hbar1 n r = 2 * (n : ℝ) * hbar1 n r ^ 2 := by
        intro r
        have h1 : ∀ s : Fin n, 2 * triangle n r s * hbar1 n r = (2 * hbar1 n r) * triangle n r s := fun _ => by ring
        simp_rw [h1]; rw [← Finset.mul_sum, hsum1]; ring
      simp_rw [this]; rw [← Finset.mul_sum]
    have hc2 : ∑ r : Fin n, ∑ s : Fin n, 2 * triangle n r s * hbar2 n s =
        2 * (n : ℝ) * ∑ s : Fin n, hbar2 n s ^ 2 := by
      rw [Finset.sum_comm]
      have : ∀ s : Fin n, ∑ r : Fin n, 2 * triangle n r s * hbar2 n s = 2 * (n : ℝ) * hbar2 n s ^ 2 := by
        intro s
        have h1 : ∀ r : Fin n, 2 * triangle n r s * hbar2 n s = (2 * hbar2 n s) * triangle n r s := fun _ => by ring
        simp_rw [h1]; rw [← Finset.mul_sum, hsum2]; ring
      simp_rw [this]; rw [← Finset.mul_sum]
    have hc3 : ∑ r : Fin n, ∑ s : Fin n, 2 * triangle n r s * hbar0 n =
        2 * (n : ℝ) * (n : ℝ) * hbar0 n ^ 2 := by
      have h1 : ∀ r s : Fin n, 2 * triangle n r s * hbar0 n = (2 * hbar0 n) * triangle n r s := fun _ _ => by ring
      simp_rw [h1, ← Finset.mul_sum, hsum1, ← Finset.mul_sum, hsum_h1]; ring
    have hc4 : ∑ r : Fin n, ∑ s : Fin n, 2 * hbar1 n r * hbar2 n s =
        2 * (n : ℝ) * (n : ℝ) * hbar0 n ^ 2 := by
      have h1 : ∀ r : Fin n, ∑ s : Fin n, 2 * hbar1 n r * hbar2 n s = (2 * hbar1 n r) * ∑ s : Fin n, hbar2 n s :=
        fun r => by rw [Finset.mul_sum]
      simp_rw [h1, hsum_h2]
      have h2 : ∀ r : Fin n, 2 * hbar1 n r * ((n : ℝ) * hbar0 n) = (2 * (n : ℝ) * hbar0 n) * hbar1 n r := fun _ => by ring
      simp_rw [h2]; rw [← Finset.mul_sum, hsum_h1]; ring
    have hc5 : ∑ r : Fin n, (n : ℝ) * (2 * hbar1 n r * hbar0 n) =
        2 * (n : ℝ) * (n : ℝ) * hbar0 n ^ 2 := by
      have h1 : ∀ r : Fin n, (n : ℝ) * (2 * hbar1 n r * hbar0 n) = (2 * (n : ℝ) * hbar0 n) * hbar1 n r := fun _ => by ring
      simp_rw [h1]; rw [← Finset.mul_sum, hsum_h1]; ring
    have hc6 : ∑ s : Fin n, 2 * hbar2 n s * hbar0 n =
        2 * (n : ℝ) * hbar0 n ^ 2 := by
      have h1 : ∀ s : Fin n, 2 * hbar2 n s * hbar0 n = (2 * hbar0 n) * hbar2 n s := fun _ => by ring
      simp_rw [h1]; rw [← Finset.mul_sum, hsum_h2]; ring
    have hs1 : ∑ r : Fin n, (n : ℝ) * hbar1 n r ^ 2 = (n : ℝ) * ∑ r : Fin n, hbar1 n r ^ 2 := by
      rw [← Finset.mul_sum]
    rw [hc1, hc2, hc3, hc4, hc5, hc6, hs1]
    ring
  rw [hexpand]
  field_simp [hn_pos.ne']
  ring

private lemma energy_upper (k : ℕ) :
    energy k ≤ 4 / 3 + 256 / ((k + 2 : ℕ) : ℝ) := by
  have hn : 2 ≤ k + 2 := by omega
  have hn_pos : (0 : ℝ) < ((k + 2 : ℕ) : ℝ) := by positivity
  rw [energy_eq_decomp k]
  have h1 := triangle_sq_sum_le hn
  have h2 : 0 ≤ ∑ r : Fin (k + 2), hbar1 (k + 2) r ^ 2 := Finset.sum_nonneg fun _ _ => sq_nonneg _
  have h3 : 0 ≤ ∑ s : Fin (k + 2), hbar2 (k + 2) s ^ 2 := Finset.sum_nonneg fun _ _ => sq_nonneg _
  have h0_nn : 0 ≤ hbar0 (k + 2) := by
    unfold hbar0 avg
    exact div_nonneg (Finset.sum_nonneg fun r _ =>
      div_nonneg (Finset.sum_nonneg fun s _ => triangle_nonneg _ r s) (Nat.cast_nonneg _)) (Nat.cast_nonneg _)
  have h0_le := hbar0_le hn
  have h4 : ((k + 2 : ℕ) : ℝ) * hbar0 (k + 2) ^ 2 ≤ 256 / ((k + 2 : ℕ) : ℝ) := by
    have hsq : hbar0 (k + 2) ^ 2 ≤ (16 / ((k + 2 : ℕ) : ℝ)) ^ 2 :=
      sq_le_sq' (by linarith) h0_le
    calc ((k + 2 : ℕ) : ℝ) * hbar0 (k + 2) ^ 2
        ≤ ((k + 2 : ℕ) : ℝ) * (16 / ((k + 2 : ℕ) : ℝ)) ^ 2 :=
          mul_le_mul_of_nonneg_left hsq hn_pos.le
      _ = 256 / ((k + 2 : ℕ) : ℝ) := by field_simp [hn_pos.ne']; ring
  linarith

private lemma energy_pos_eventually : ∀ᶠ k : ℕ in atTop, 0 < energy k := by
  have hlog_inf : Tendsto (fun k : ℕ => Real.log ((k + 2 : ℕ) : ℝ)) atTop atTop :=
    Real.tendsto_log_atTop.comp (tendsto_natCast_atTop_atTop.comp (tendsto_add_atTop_nat 2))
  have hlog_div_n : Tendsto (fun k : ℕ => Real.log ((k + 2 : ℕ) : ℝ) / ((k + 2 : ℕ) : ℝ)) atTop (𝓝 0) := by
    have hsq : Tendsto (fun k : ℕ => (2 : ℝ) / Real.sqrt ((k + 2 : ℕ) : ℝ)) atTop (𝓝 0) := by
      have hsr : Tendsto Real.sqrt atTop atTop := by
        have : Real.sqrt = fun x => x ^ (1 / 2 : ℝ) := funext Real.sqrt_eq_rpow
        rw [this]; exact tendsto_rpow_atTop (by norm_num)
      exact tendsto_const_nhds.div_atTop
        (hsr.comp (tendsto_natCast_atTop_atTop.comp (tendsto_add_atTop_nat 2)))
    refine squeeze_zero (fun k => ?_) (fun k => ?_) hsq
    · have : 0 ≤ Real.log ((k + 2 : ℕ) : ℝ) :=
        Real.log_nonneg (by exact_mod_cast (by omega : 1 ≤ k + 2))
      positivity
    · have hn_pos : (0 : ℝ) < ((k + 2 : ℕ) : ℝ) := by positivity
      have hsr_pos : (0 : ℝ) < Real.sqrt ((k + 2 : ℕ) : ℝ) := Real.sqrt_pos.mpr hn_pos
      have hlog_le : Real.log ((k + 2 : ℕ) : ℝ) ≤ 2 * Real.sqrt ((k + 2 : ℕ) : ℝ) := by
        have h := Real.log_le_sub_one_of_pos hsr_pos
        rw [Real.log_sqrt hn_pos.le] at h; linarith
      have hsq2 : Real.sqrt ((k + 2 : ℕ) : ℝ) * Real.sqrt ((k + 2 : ℕ) : ℝ) = ((k + 2 : ℕ) : ℝ) :=
        Real.mul_self_sqrt hn_pos.le
      calc Real.log ((k + 2 : ℕ) : ℝ) / ((k + 2 : ℕ) : ℝ)
          ≤ (2 * Real.sqrt ((k + 2 : ℕ) : ℝ)) / ((k + 2 : ℕ) : ℝ) :=
            div_le_div_of_nonneg_right hlog_le hn_pos.le
        _ = 2 / Real.sqrt ((k + 2 : ℕ) : ℝ) := by field_simp [hn_pos.ne', hsr_pos.ne']; linarith
  filter_upwards [hlog_inf.eventually_gt_atTop (4000 : ℝ),
      hlog_div_n.eventually (gt_mem_nhds (by norm_num : (0 : ℝ) < 1 / 4000))] with k hk1 hk2
  have hn : 2 ≤ k + 2 := by omega
  have hn_pos : (0 : ℝ) < ((k + 2 : ℕ) : ℝ) := by positivity
  have hlog_pos : 0 < Real.log ((k + 2 : ℕ) : ℝ) := by linarith
  rw [energy_eq_decomp k]
  let n := k + 2
  let M1 : ℕ := ⌊Real.log (n : ℝ)⌋₊
  let M2 : ℕ := ⌊(n : ℝ) / Real.log (n : ℝ)⌋₊
  have hM1_ge : (Real.log (n : ℝ)) / 2 ≤ (M1 : ℝ) := by
    have hlt := Nat.lt_floor_add_one (Real.log (n : ℝ))
    linarith
  have hM2_ge : ((n : ℝ) / Real.log (n : ℝ)) / 2 ≤ (M2 : ℝ) := by
    have hdiv_gt : (4000 : ℝ) < (n : ℝ) / Real.log (n : ℝ) := by
      rw [lt_div_iff₀ hlog_pos]
      have h1 : Real.log (n : ℝ) < (n : ℝ) / 4000 := by
        have := (div_lt_iff₀ hn_pos).mp hk2
        linarith
      linarith
    have hlt := Nat.lt_floor_add_one ((n : ℝ) / Real.log (n : ℝ))
    linarith
  have hM1_le_n : M1 ≤ n := by
    have h1 : (M1 : ℝ) ≤ Real.log (n : ℝ) := Nat.floor_le hlog_pos.le
    have h2 : Real.log (n : ℝ) ≤ (n : ℝ) := by
      have := (div_lt_iff₀ hn_pos).mp hk2; linarith
    exact_mod_cast (h1.trans h2)
  have hM2_le_n : M2 ≤ n := by
    have h1 : (M2 : ℝ) ≤ (n : ℝ) / Real.log (n : ℝ) := Nat.floor_le (by positivity)
    have h2 : (n : ℝ) / Real.log (n : ℝ) ≤ (n : ℝ) := by
      rw [div_le_iff₀ hlog_pos]; nlinarith
    exact_mod_cast (h1.trans h2)
  let R1 : Finset (Fin n) := Finset.univ.filter fun r : Fin n => r.val < M1
  let S1 : Finset (Fin n) := Finset.univ.filter fun s : Fin n => s.val < M2
  have hR1_card : R1.card = M1 := by
    have hbij : R1.card = (Finset.range M1).card := by
      refine Finset.card_bij (fun r _ => r.val) ?_ ?_ ?_
      · intro r hr; exact Finset.mem_range.mpr (Finset.mem_filter.mp hr).2
      · intro r₁ _ r₂ _ h; exact Fin.ext h
      · intro x hx
        have hx' : x < M1 := Finset.mem_range.mp hx
        exact ⟨⟨x, lt_of_lt_of_le hx' hM1_le_n⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hx'⟩, rfl⟩
    rw [hbij, Finset.card_range]
  have hS1_card : S1.card = M2 := by
    have hbij : S1.card = (Finset.range M2).card := by
      refine Finset.card_bij (fun s _ => s.val) ?_ ?_ ?_
      · intro s hs; exact Finset.mem_range.mpr (Finset.mem_filter.mp hs).2
      · intro s₁ _ s₂ _ h; exact Fin.ext h
      · intro x hx
        have hx' : x < M2 := Finset.mem_range.mp hx
        exact ⟨⟨x, lt_of_lt_of_le hx' hM2_le_n⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hx'⟩, rfl⟩
    rw [hbij, Finset.card_range]
  have htri_ge : ∀ r ∈ R1, ∀ s ∈ S1, (1 / 2 : ℝ) ≤ triangle n r s := by
    intro r hr s hs
    have hr' : r.val + 1 ≤ M1 := Finset.mem_filter.mp hr |>.2
    have hs' : s.val + 1 ≤ M2 := Finset.mem_filter.mp hs |>.2
    have hr_le : ((r.val + 1 : ℕ) : ℝ) / Real.log (n : ℝ) ≤ 1 := by
      rw [div_le_one hlog_pos]
      exact (Nat.cast_le.mpr hr').trans (Nat.floor_le hlog_pos.le)
    have hs_le : ((s.val + 1 : ℕ) : ℝ) * Real.log (n : ℝ) / (n : ℝ) ≤ 1 := by
      rw [div_le_one hn_pos]
      have h1 : ((s.val + 1 : ℕ) : ℝ) ≤ (n : ℝ) / Real.log (n : ℝ) :=
        (Nat.cast_le.mpr hs').trans (Nat.floor_le (by positivity))
      exact (mul_le_mul_of_nonneg_right h1 hlog_pos.le).trans_eq (div_mul_cancel₀ _ hlog_pos.ne')
    unfold triangle
    exact le_trans (by linarith) (le_max_right _ _)
  have hmain_ge : (1 / 16 : ℝ) ≤ (∑ r : Fin n, ∑ s : Fin n, triangle n r s ^ 2) / (n : ℝ) := by
    have hsum_ge : (1 / 4 : ℝ) * (M1 : ℝ) * (M2 : ℝ) ≤ ∑ r : Fin n, ∑ s : Fin n, triangle n r s ^ 2 := by
      calc (1 / 4 : ℝ) * (M1 : ℝ) * (M2 : ℝ)
          = ∑ _r ∈ R1, ∑ _s ∈ S1, (1 / 4 : ℝ) := by
            simp only [Finset.sum_const, nsmul_eq_mul, hR1_card, hS1_card]; ring
        _ ≤ ∑ r ∈ R1, ∑ s ∈ S1, triangle n r s ^ 2 := by
            refine Finset.sum_le_sum fun r hr => Finset.sum_le_sum fun s hs => ?_
            have := htri_ge r hr s hs
            nlinarith
        _ ≤ ∑ r ∈ R1, ∑ s : Fin n, triangle n r s ^ 2 :=
            Finset.sum_le_sum fun r _ => Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ S1)
              fun s _ _ => sq_nonneg _
        _ ≤ ∑ r : Fin n, ∑ s : Fin n, triangle n r s ^ 2 :=
            Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ R1)
              fun r _ _ => Finset.sum_nonneg fun s _ => sq_nonneg _
    have hMprod : (n : ℝ) / 4 ≤ (M1 : ℝ) * (M2 : ℝ) := by
      have hlog_ne : Real.log (n : ℝ) ≠ 0 := hlog_pos.ne'
      calc (n : ℝ) / 4 = (Real.log (n : ℝ) / 2) * (((n : ℝ) / Real.log (n : ℝ)) / 2) := by
            field_simp [hlog_ne]; ring
        _ ≤ (M1 : ℝ) * (M2 : ℝ) := mul_le_mul hM1_ge hM2_ge (by positivity) (by positivity)
    rw [le_div_iff₀ hn_pos]
    linarith
  have he1 : ∑ r : Fin n, hbar1 n r ^ 2 ≤ 64 / 4000 := by
    refine (sum_hbar1_sq_le hn).trans ?_
    exact div_le_div_of_nonneg_left (by norm_num) (by norm_num) hk1.le
  have he2 : ∑ s : Fin n, hbar2 n s ^ 2 ≤ 64 / 4000 := by
    refine (sum_hbar2_sq_le hn).trans ?_
    have : 64 * Real.log (n : ℝ) / (n : ℝ) = 64 * (Real.log (n : ℝ) / (n : ℝ)) := by ring
    rw [this]; linarith
  have he0 : 0 ≤ (n : ℝ) * hbar0 n ^ 2 := by positivity
  linarith

private lemma mass_lower_bound (k : ℕ) :
    let n := k + 2
    1 - (avg (totalProposals (n := n)) / ((n : ℝ) * Real.log (n : ℝ)) +
         Real.log (n : ℝ) * avg (totalManRanks (n := n)) / ((n : ℝ) * (n : ℝ))) / 4 -
        4 / Real.log (n : ℝ) - 4 * Real.log (n : ℝ) / (n : ℝ) ≤ mass k := by
  intro n
  have hn : 2 ≤ n := by omega
  have hn_pos : (0 : ℝ) < (n : ℝ) := by positivity
  have hlog_pos : 0 < Real.log (n : ℝ) := Real.log_pos (by exact_mod_cast (by omega : 1 < n))
  have hmass_eq : mass k =
      avg (fun p : Profile n =>
        (∑ i : Fin n, (triangle n (p.1 i (partner p i)) (p.2 (partner p i) i) -
          hbar1 n (p.1 i (partner p i)) -
          hbar2 n (p.2 (partner p i) i) + hbar0 n)) / (n : ℝ)) := by
    unfold mass moment tagged matched witness hbar1 hbar2 hbar0
    dsimp only
    conv_lhs => rw [avg]
    conv_rhs => rw [avg]
    have hcard_tag : (Fintype.card (TaggedState n) : ℝ) =
        ((n : ℝ) * (n : ℝ)) * (Fintype.card (Profile n) : ℝ) := by
      simp [TaggedState, Fintype.card_prod, Fintype.card_fin]
    rw [hcard_tag, Fintype.sum_prod_type_right]
    have hinner : ∀ p : Profile n,
        ∑ ij : Fin n × Fin n,
          (if partner p ij.1 = ij.2 then (1 : ℝ) else 0) *
            (triangle n (p.1 ij.1 ij.2) (p.2 ij.2 ij.1) - avg (triangle n (p.1 ij.1 ij.2)) -
              avg (fun r => triangle n r (p.2 ij.2 ij.1)) + avg (fun r => avg (triangle n r))) =
        ∑ i : Fin n,
          (triangle n (p.1 i (partner p i)) (p.2 (partner p i) i) - avg (triangle n (p.1 i (partner p i))) -
            avg (fun r => triangle n r (p.2 (partner p i) i)) + avg (fun r => avg (triangle n r))) := by
      intro p
      rw [Fintype.sum_prod_type]
      refine Finset.sum_congr rfl fun i _ => ?_
      simp only [ite_mul, one_mul, zero_mul, Finset.sum_ite_eq, Finset.mem_univ, ↓reduceIte]
    have hsum_eq : (∑ p : Profile n, ∑ ij : Fin n × Fin n,
          (if partner p ij.1 = ij.2 then (1 : ℝ) else 0) *
            (triangle n (p.1 ij.1 ij.2) (p.2 ij.2 ij.1) - avg (triangle n (p.1 ij.1 ij.2)) -
              avg (fun r => triangle n r (p.2 ij.2 ij.1)) + avg (fun r => avg (triangle n r)))) =
        ∑ p : Profile n, ∑ i : Fin n,
          (triangle n (p.1 i (partner p i)) (p.2 (partner p i) i) - avg (triangle n (p.1 i (partner p i))) -
            avg (fun r => triangle n r (p.2 (partner p i) i)) + avg (fun r => avg (triangle n r))) :=
      Finset.sum_congr rfl fun p _ => hinner p
    change (n : ℝ) * ((∑ p : Profile n, ∑ ij : Fin n × Fin n, _) / _) = _
    rw [hsum_eq, ← Finset.sum_div]
    field_simp [hn_pos.ne']
  rw [hmass_eq]
  have hbar0_nn : 0 ≤ hbar0 n := by
    unfold hbar0 avg
    exact div_nonneg (Finset.sum_nonneg fun r _ =>
      div_nonneg (Finset.sum_nonneg fun s _ => triangle_nonneg _ r s) (Nat.cast_nonneg _)) (Nat.cast_nonneg _)
  have hpt : ∀ p : Profile n,
      1 - (totalProposals p / ((n : ℝ) * Real.log (n : ℝ)) +
           Real.log (n : ℝ) * totalManRanks p / ((n : ℝ) * (n : ℝ))) / 4 -
          4 / Real.log (n : ℝ) - 4 * Real.log (n : ℝ) / (n : ℝ) ≤
      (∑ i : Fin n, (triangle n (p.1 i (partner p i)) (p.2 (partner p i) i) -
        hbar1 n (p.1 i (partner p i)) - hbar2 n (p.2 (partner p i) i) + hbar0 n)) / (n : ℝ) := by
    intro p
    have hterm : ∀ i : Fin n,
        1 - ((((p.1 i (partner p i)).1 + 1 : ℕ) : ℝ) / Real.log (n : ℝ) +
             (((p.2 (partner p i) i).1 + 1 : ℕ) : ℝ) * Real.log (n : ℝ) / (n : ℝ)) / 4 -
          4 / Real.log (n : ℝ) - 4 * Real.log (n : ℝ) / (n : ℝ) ≤
        triangle n (p.1 i (partner p i)) (p.2 (partner p i) i) -
          hbar1 n (p.1 i (partner p i)) - hbar2 n (p.2 (partner p i) i) + hbar0 n := by
      intro i
      have ht : 1 - ((((p.1 i (partner p i)).1 + 1 : ℕ) : ℝ) / Real.log (n : ℝ) +
          (((p.2 (partner p i) i).1 + 1 : ℕ) : ℝ) * Real.log (n : ℝ) / (n : ℝ)) / 4 ≤
          triangle n (p.1 i (partner p i)) (p.2 (partner p i) i) := le_max_right _ _
      have h1 := hbar1_le hn (p.1 i (partner p i))
      have h2 := hbar2_le hn (p.2 (partner p i) i)
      linarith
    have hsum_man : ∑ i : Fin n, (((p.2 (partner p i) i).1 + 1 : ℕ) : ℝ) = totalManRanks p := by
      unfold totalManRanks
      rw [← Equiv.sum_comp (partner p) (fun j => (((p.2 j ((partner p).symm j)).1 + 1 : ℕ) : ℝ))]
      refine Finset.sum_congr rfl fun i _ => ?_
      simp
    have hsum_le := Finset.sum_le_sum fun i (_ : i ∈ Finset.univ) => hterm i
    have hlhs : (∑ i : Fin n, (1 - ((((p.1 i (partner p i)).1 + 1 : ℕ) : ℝ) / Real.log (n : ℝ) +
          (((p.2 (partner p i) i).1 + 1 : ℕ) : ℝ) * Real.log (n : ℝ) / (n : ℝ)) / 4 -
          4 / Real.log (n : ℝ) - 4 * Real.log (n : ℝ) / (n : ℝ))) / (n : ℝ) =
        1 - (totalProposals p / ((n : ℝ) * Real.log (n : ℝ)) +
             Real.log (n : ℝ) * totalManRanks p / ((n : ℝ) * (n : ℝ))) / 4 -
          4 / Real.log (n : ℝ) - 4 * Real.log (n : ℝ) / (n : ℝ) := by
      have hconst1 : ∑ _i : Fin n, (1 : ℝ) = (n : ℝ) := by simp
      have hconst2 : ∑ _i : Fin n, (4 / Real.log (n : ℝ)) = (n : ℝ) * (4 / Real.log (n : ℝ)) := by simp
      have hconst3 : ∑ _i : Fin n, (4 * Real.log (n : ℝ) / (n : ℝ)) = (n : ℝ) * (4 * Real.log (n : ℝ) / (n : ℝ)) := by simp
      have hsum_w : ∑ i : Fin n, (((p.1 i (partner p i)).1 + 1 : ℕ) : ℝ) / Real.log (n : ℝ) =
          totalProposals p / Real.log (n : ℝ) := by
        rw [← Finset.sum_div]; rfl
      have hsum_m : ∑ i : Fin n, (((p.2 (partner p i) i).1 + 1 : ℕ) : ℝ) * Real.log (n : ℝ) / (n : ℝ) =
          totalManRanks p * Real.log (n : ℝ) / (n : ℝ) := by
        rw [← Finset.sum_div, ← Finset.sum_mul, hsum_man]
      have hsum_mid : ∑ i : Fin n, ((((p.1 i (partner p i)).1 + 1 : ℕ) : ℝ) / Real.log (n : ℝ) +
            (((p.2 (partner p i) i).1 + 1 : ℕ) : ℝ) * Real.log (n : ℝ) / (n : ℝ)) / 4 =
          (totalProposals p / Real.log (n : ℝ) + totalManRanks p * Real.log (n : ℝ) / (n : ℝ)) / 4 := by
        rw [← Finset.sum_div, Finset.sum_add_distrib, hsum_w, hsum_m]
      rw [Finset.sum_sub_distrib, Finset.sum_sub_distrib, Finset.sum_sub_distrib,
        hconst1, hconst2, hconst3, hsum_mid]
      field_simp [hn_pos.ne', hlog_pos.ne']
    rw [← hlhs]
    exact div_le_div_of_nonneg_right hsum_le hn_pos.le
  have hp_pos : (0 : ℝ) < (Fintype.card (Profile n) : ℝ) := by
    exact_mod_cast (Fintype.card_pos (α := Profile n))
  have havg_le : avg (fun p : Profile n =>
        1 - (totalProposals p / ((n : ℝ) * Real.log (n : ℝ)) +
             Real.log (n : ℝ) * totalManRanks p / ((n : ℝ) * (n : ℝ))) / 4 -
          4 / Real.log (n : ℝ) - 4 * Real.log (n : ℝ) / (n : ℝ)) ≤
      avg (fun p : Profile n =>
        (∑ i : Fin n, (triangle n (p.1 i (partner p i)) (p.2 (partner p i) i) -
          hbar1 n (p.1 i (partner p i)) - hbar2 n (p.2 (partner p i) i) + hbar0 n)) / (n : ℝ)) := by
    unfold avg
    exact div_le_div_of_nonneg_right (Finset.sum_le_sum fun p _ => hpt p) hp_pos.le
  refine le_trans (le_of_eq ?_) havg_le
  unfold avg
  have hc1 : ∑ _p : Profile n, (1 : ℝ) = (Fintype.card (Profile n) : ℝ) := by simp
  have hc2 : ∑ _p : Profile n, (4 / Real.log (n : ℝ)) = (Fintype.card (Profile n) : ℝ) * (4 / Real.log (n : ℝ)) := by simp
  have hc3 : ∑ _p : Profile n, (4 * Real.log (n : ℝ) / (n : ℝ)) = (Fintype.card (Profile n) : ℝ) * (4 * Real.log (n : ℝ) / (n : ℝ)) := by simp
  have hm1 : ∑ p : Profile n, (totalProposals p / ((n : ℝ) * Real.log (n : ℝ)) +
        Real.log (n : ℝ) * totalManRanks p / ((n : ℝ) * (n : ℝ))) / 4 =
      ((∑ p : Profile n, totalProposals p) / ((n : ℝ) * Real.log (n : ℝ)) +
        Real.log (n : ℝ) * (∑ p : Profile n, totalManRanks p) / ((n : ℝ) * (n : ℝ))) / 4 := by
    rw [← Finset.sum_div, Finset.sum_add_distrib, ← Finset.sum_div, ← Finset.sum_div, ← Finset.mul_sum]
  rw [Finset.sum_sub_distrib, Finset.sum_sub_distrib, Finset.sum_sub_distrib, hc1, hc2, hc3, hm1]
  field_simp [hp_pos.ne', hn_pos.ne', hlog_pos.ne']

private lemma eigen_pow_tendsto (c : ℝ) (hc : 0 < c) :
    ∀ η : ℝ, 0 < η → ∀ᶠ k : ℕ in atTop,
      Real.exp (-(2 * c)) - η ≤ eigen k ^ (2 * (ticks (k + 2) c / 2)) := by
  intro η hη
  have hrel_inf : Tendsto (fun k : ℕ => relaxation (k + 2)) atTop atTop := by
    have h1 : Tendsto (fun k : ℕ => ((k + 2 : ℕ) : ℝ)) atTop atTop :=
      tendsto_natCast_atTop_atTop.comp (tendsto_add_atTop_nat 2)
    refine tendsto_atTop_mono (fun k => ?_) h1
    unfold relaxation
    have : (2 : ℝ) ≤ ((k + 2 : ℕ) : ℝ) := by exact_mod_cast (by omega : 2 ≤ k + 2)
    nlinarith
  have hlim : Tendsto (fun k : ℕ => Real.exp (-(2 * c * relaxation (k + 2) / (relaxation (k + 2) - 2))))
      atTop (𝓝 (Real.exp (-(2 * c)))) := by
    have hratio : Tendsto (fun k : ℕ => -(2 * c / (1 - 2 / relaxation (k + 2)))) atTop (𝓝 (-(2 * c))) := by
      have hinv : Tendsto (fun k : ℕ => 2 / relaxation (k + 2)) atTop (𝓝 0) :=
        tendsto_const_nhds.div_atTop hrel_inf
      have hsub : Tendsto (fun k : ℕ => 1 - 2 / relaxation (k + 2)) atTop (𝓝 (1 - 0)) :=
        tendsto_const_nhds.sub hinv
      simp only [sub_zero] at hsub
      have hdiv := (tendsto_const_nhds (x := 2 * c)).div hsub one_ne_zero
      simp only [div_one] at hdiv
      exact hdiv.neg
    have hexp := (Real.continuous_exp.tendsto (-(2 * c))).comp hratio
    refine hexp.congr' ?_
    filter_upwards [hrel_inf.eventually_gt_atTop (4 : ℝ)] with k hk
    have hR_ne : relaxation (k + 2) ≠ 0 := by linarith
    have hRm2_ne : relaxation (k + 2) - 2 ≠ 0 := by linarith
    simp only [Function.comp_apply]
    congr 1
    field_simp [hR_ne, hRm2_ne]
  filter_upwards [hrel_inf.eventually_gt_atTop (4 : ℝ),
      hlim.eventually (lt_mem_nhds (by linarith : Real.exp (-(2 * c)) - η < Real.exp (-(2 * c))))] with k hkR hklim
  have heig_pos : 0 < eigen k := by
    unfold eigen
    have : 2 / relaxation (k + 2) < 1 := by rw [div_lt_one (by linarith)]; linarith
    linarith
  have hlog_ge : -(2 / (relaxation (k + 2) - 2)) ≤ Real.log (eigen k) := by
    have h1 := Real.log_le_sub_one_of_pos (inv_pos.mpr heig_pos)
    rw [Real.log_inv] at h1
    have hinv_sub : (eigen k)⁻¹ - 1 = 2 / (relaxation (k + 2) - 2) := by
      unfold eigen
      have hR_ne : relaxation (k + 2) ≠ 0 := by linarith
      have hRm2_ne : relaxation (k + 2) - 2 ≠ 0 := by linarith
      field_simp [hR_ne, hRm2_ne]
      ring
    linarith
  have ht_le : ((2 * (ticks (k + 2) c / 2) : ℕ) : ℝ) ≤ c * relaxation (k + 2) := by
    have h1 : 2 * (ticks (k + 2) c / 2) ≤ ticks (k + 2) c := Nat.mul_div_le _ 2
    have h2 : (ticks (k + 2) c : ℝ) ≤ c * relaxation (k + 2) :=
      Nat.floor_le (by nlinarith)
    exact (Nat.cast_le.mpr h1).trans h2
  have hexp_le : Real.exp (-(2 * c * relaxation (k + 2) / (relaxation (k + 2) - 2))) ≤
      eigen k ^ (2 * (ticks (k + 2) c / 2)) := by
    rw [← Real.exp_log (pow_pos heig_pos _), Real.log_pow]
    apply Real.exp_le_exp.mpr
    have hRm2_pos : 0 < relaxation (k + 2) - 2 := by linarith
    calc -(2 * c * relaxation (k + 2) / (relaxation (k + 2) - 2))
        = (c * relaxation (k + 2)) * (-(2 / (relaxation (k + 2) - 2))) := by ring
      _ ≤ ((2 * (ticks (k + 2) c / 2) : ℕ) : ℝ) * (-(2 / (relaxation (k + 2) - 2))) := by
          have hneg : -(2 / (relaxation (k + 2) - 2)) ≤ 0 := by
            have : 0 ≤ 2 / (relaxation (k + 2) - 2) := by positivity
            linarith
          exact mul_le_mul_of_nonpos_right ht_le hneg
      _ ≤ ((2 * (ticks (k + 2) c / 2) : ℕ) : ℝ) * Real.log (eigen k) :=
          mul_le_mul_of_nonneg_left hlog_ge (Nat.cast_nonneg _)
  linarith

-- Section 3: Continuous i.i.d. uniform coupling and exact order-statistic means

private noncomputable def unitMeas : Measure ℝ :=
  volume.restrict (Set.Ioo (0 : ℝ) 1)

private lemma unitMeas_univ : unitMeas Set.univ = 1 := by
  simp [unitMeas, Real.volume_Ioo]

private lemma unitMeas_isProb : IsProbabilityMeasure unitMeas :=
  ⟨unitMeas_univ⟩

private lemma unitMeas_lt {a : ℝ} (_ha0 : 0 ≤ a) (ha1 : a ≤ 1) :
    unitMeas {x : ℝ | x < a} = ENNReal.ofReal a := by
  unfold unitMeas
  have hm : MeasurableSet {x : ℝ | x < a} := measurableSet_Iio
  rw [Measure.restrict_apply hm]
  have hinter : {x : ℝ | x < a} ∩ Set.Ioo (0 : ℝ) 1 = Set.Ioo (0 : ℝ) a := by
    ext x
    simp only [Set.mem_inter_iff, Set.mem_ofPred_eq, Set.mem_Ioo]
    constructor
    · rintro ⟨h1, h2, _⟩; exact ⟨h2, h1⟩
    · rintro ⟨h1, h2⟩; exact ⟨h2, h1, lt_of_lt_of_le h2 ha1⟩
  rw [hinter, Real.volume_Ioo, sub_zero]

private lemma pairMeas_not_block {x y : ℝ} (hx0 : 0 ≤ x) (hx1 : x ≤ 1)
    (hy0 : 0 ≤ y) (hy1 : y ≤ 1) :
    (unitMeas.prod unitMeas) {z : ℝ × ℝ | ¬ (z.1 < x ∧ z.2 < y)} = ENNReal.ofReal (1 - x * y) := by
  have : IsProbabilityMeasure unitMeas := unitMeas_isProb
  have hcomp : {z : ℝ × ℝ | ¬ (z.1 < x ∧ z.2 < y)} = ({a : ℝ | a < x} ×ˢ {b : ℝ | b < y})ᶜ := by
    ext ⟨a, b⟩; simp
  have hmeas : MeasurableSet ({a : ℝ | a < x} ×ˢ {b : ℝ | b < y}) :=
    measurableSet_Iio.prod measurableSet_Iio
  rw [hcomp, measure_compl hmeas (measure_ne_top _ _), measure_univ, Measure.prod_prod,
    unitMeas_lt hx0 hx1, unitMeas_lt hy0 hy1, ← ENNReal.ofReal_mul hx0]
  rw [← ENNReal.ofReal_one, ← ENNReal.ofReal_sub _ (mul_nonneg hx0 hy0)]

private noncomputable def cubeMeas (n : ℕ) : Measure (Fin n → ℝ) :=
  Measure.pi (fun _ : Fin n => unitMeas)

private lemma cubeMeas_isProb (n : ℕ) : IsProbabilityMeasure (cubeMeas n) := by
  have : IsProbabilityMeasure unitMeas := unitMeas_isProb
  unfold cubeMeas
  infer_instance

private def simplexCell {n : ℕ} (π : Matching n) : Set (Fin n → ℝ) :=
  {u | (∀ j, u j ∈ Set.Ioo (0 : ℝ) 1) ∧ ∀ j₁ j₂, π j₁ < π j₂ → u j₁ < u j₂}

private lemma simplexCell_measurable {n : ℕ} (π : Matching n) :
    MeasurableSet (simplexCell π) := by
  have h1 : MeasurableSet {u : Fin n → ℝ | ∀ j, u j ∈ Set.Ioo (0 : ℝ) 1} := by
    have : {u : Fin n → ℝ | ∀ j, u j ∈ Set.Ioo (0 : ℝ) 1} = ⋂ j : Fin n, {u | u j ∈ Set.Ioo (0 : ℝ) 1} := by
      ext u; simp
    rw [this]
    exact MeasurableSet.iInter fun j => measurableSet_Ioo.preimage (measurable_pi_apply j)
  have h2 : MeasurableSet {u : Fin n → ℝ | ∀ j₁ j₂, π j₁ < π j₂ → u j₁ < u j₂} := by
    have : {u : Fin n → ℝ | ∀ j₁ j₂, π j₁ < π j₂ → u j₁ < u j₂} =
        ⋂ j₁ : Fin n, ⋂ j₂ : Fin n, ⋂ (_ : π j₁ < π j₂), {u | u j₁ < u j₂} := by
      ext u; simp
    rw [this]
    exact MeasurableSet.iInter fun j₁ => MeasurableSet.iInter fun j₂ => MeasurableSet.iInter fun _ =>
      measurableSet_lt (measurable_pi_apply j₁) (measurable_pi_apply j₂)
  exact h1.inter h2

private lemma strictMono_perm_eq_refl {n : ℕ} (σ : Matching n)
    (hmono : ∀ a b : Fin n, a < b → σ a < σ b) : σ = Equiv.refl _ := by
  have hval : ∀ k : ℕ, ∀ (hk : k < n), (σ ⟨k, hk⟩).1 = k := by
    intro k
    induction k using Nat.strong_induction_on with
    | h k ih =>
      intro hk
      have hge : k ≤ (σ ⟨k, hk⟩).1 := by
        cases k with
        | zero => exact Nat.zero_le _
        | succ k' =>
          have hprev := ih k' (Nat.lt_succ_self k') (Nat.lt_of_succ_lt hk)
          have hlt : σ ⟨k', Nat.lt_of_succ_lt hk⟩ < σ ⟨k' + 1, hk⟩ := hmono _ _ (by simp [Fin.lt_def])
          have hlt' : (σ ⟨k', Nat.lt_of_succ_lt hk⟩).1 < (σ ⟨k' + 1, hk⟩).1 := hlt
          omega
      by_contra hne
      have hgt : k < (σ ⟨k, hk⟩).1 := lt_of_le_of_ne hge (Ne.symm hne)
      let j := σ.symm ⟨k, hk⟩
      have hjk : (σ j).1 = k := by simp [j]
      by_cases hjlt : j.1 < k
      · have := ih j.1 hjlt j.2
        have heq : σ ⟨j.1, j.2⟩ = σ j := rfl
        rw [heq] at this
        omega
      · have hjgt : k < j.1 := by
          by_contra hle
          have hjeq : j = ⟨k, hk⟩ := Fin.ext (show j.1 = k by omega)
          rw [hjeq] at hjk
          omega
        have hlt : σ ⟨k, hk⟩ < σ j := hmono _ _ (Fin.lt_def.mpr hjgt)
        have hlt' : (σ ⟨k, hk⟩).1 < (σ j).1 := hlt
        omega
  refine Equiv.ext fun a => Fin.ext (hval a.1 a.2)

private lemma simplexCell_disjoint {n : ℕ} {π₁ π₂ : Matching n} (hne : π₁ ≠ π₂) :
    Disjoint (simplexCell π₁) (simplexCell π₂) := by
  refine Set.disjoint_left.mpr fun u hu1 hu2 => hne ?_
  have hmono : ∀ a b : Fin n, a < b → (π₁.symm.trans π₂) a < (π₁.symm.trans π₂) b := by
    intro a b hab
    have h1 : π₁ (π₁.symm a) < π₁ (π₁.symm b) := by simpa using hab
    have hu : u (π₁.symm a) < u (π₁.symm b) := hu1.2 _ _ h1
    by_contra hle
    push Not at hle
    rcases eq_or_lt_of_le hle with heq | hlt
    · have hab' : b = a := π₁.symm.injective (π₂.injective heq)
      exact ne_of_lt hab hab'.symm
    · have hu' : u (π₁.symm b) < u (π₁.symm a) := hu2.2 _ _ hlt
      exact lt_asymm hu hu'
  have heq := strictMono_perm_eq_refl (π₁.symm.trans π₂) hmono
  refine Equiv.ext fun j => ?_
  have h := Equiv.congr_fun heq (π₁ j)
  simpa using h.symm

private lemma cubeMeas_eq_diag_zero {n : ℕ} {j₁ j₂ : Fin n} (hne : j₁ ≠ j₂) :
    cubeMeas n {u : Fin n → ℝ | u j₁ = u j₂} = 0 := by
  have : IsProbabilityMeasure unitMeas := unitMeas_isProb
  cases n with
  | zero => exact Fin.elim0 j₁
  | succ m =>
    have hmp := measurePreserving_piFinSuccAbove (fun _ : Fin (m + 1) => unitMeas) j₁
    obtain ⟨k, rfl⟩ := Fin.exists_succAbove_eq hne.symm
    have hpre : {u : Fin (m + 1) → ℝ | u j₁ = u (j₁.succAbove k)} =
        (MeasurableEquiv.piFinSuccAbove (fun _ : Fin (m + 1) => ℝ) j₁) ⁻¹'
          {z : ℝ × (Fin m → ℝ) | z.1 = z.2 k} := by
      ext u; rfl
    have hms : MeasurableSet {z : ℝ × (Fin m → ℝ) | z.1 = z.2 k} :=
      measurableSet_eq_fun measurable_fst ((measurable_pi_apply k).comp measurable_snd)
    unfold cubeMeas
    rw [hpre, hmp.measure_preimage hms.nullMeasurableSet]
    rw [Measure.prod_apply_symm hms]
    have hinner2 : ∀ v : Fin m → ℝ, unitMeas {v k} = 0 := by
      intro v
      simp only [unitMeas, Measure.restrict_apply (measurableSet_singleton (v k))]
      exact measure_mono_null Set.inter_subset_left Real.volume_singleton
    simp [hinner2]

private lemma cubeMeas_iUnion_simplexCell (n : ℕ) :
    cubeMeas n (⋃ π : Matching n, simplexCell π) = 1 := by
  have : IsProbabilityMeasure unitMeas := unitMeas_isProb
  have : IsProbabilityMeasure (cubeMeas n) := cubeMeas_isProb n
  let box : Set (Fin n → ℝ) := Set.univ.pi (fun _ : Fin n => Set.Ioo (0 : ℝ) 1)
  have hbox : cubeMeas n box = 1 := by
    unfold cubeMeas box
    rw [Measure.pi_pi]
    have h1 : unitMeas (Set.Ioo (0 : ℝ) 1) = 1 := by
      simp [unitMeas, Measure.restrict_apply measurableSet_Ioo, Real.volume_Ioo]
    simp [h1]
  let bad : Set (Fin n → ℝ) := ⋃ j₁ : Fin n, ⋃ j₂ : Fin n, ⋃ (_ : j₁ ≠ j₂), {u | u j₁ = u j₂}
  have hbad : cubeMeas n bad = 0 :=
    measure_iUnion_null fun j₁ => measure_iUnion_null fun j₂ => measure_iUnion_null fun hne =>
      cubeMeas_eq_diag_zero hne
  have hsub : box \ bad ⊆ ⋃ π : Matching n, simplexCell π := by
    intro u ⟨hubox, hunotbad⟩
    have hdist : ∀ j₁ j₂ : Fin n, j₁ ≠ j₂ → u j₁ ≠ u j₂ := by
      intro j₁ j₂ hne heq
      apply hunotbad
      exact Set.mem_iUnion.mpr ⟨j₁, Set.mem_iUnion.mpr ⟨j₂, Set.mem_iUnion.mpr ⟨hne, heq⟩⟩⟩
    let rankFn : Fin n → Fin n := fun j =>
      ⟨(Finset.univ.filter fun j' : Fin n => u j' < u j).card, by
        have hlt : (Finset.univ.filter fun j' : Fin n => u j' < u j) ⊂ Finset.univ := by
          refine Finset.ssubset_iff_subset_ne.mpr ⟨Finset.subset_univ _, fun h => ?_⟩
          have hj : j ∈ Finset.univ.filter fun j' : Fin n => u j' < u j := by
            rw [h]; exact Finset.mem_univ j
          exact lt_irrefl _ (Finset.mem_filter.mp hj).2
        simpa using Finset.card_lt_card hlt⟩
    have hstrict : ∀ j₁ j₂ : Fin n, u j₁ < u j₂ → rankFn j₁ < rankFn j₂ := by
      intro j₁ j₂ hlt
      change (Finset.univ.filter fun j' : Fin n => u j' < u j₁).card <
        (Finset.univ.filter fun j' : Fin n => u j' < u j₂).card
      refine Finset.card_lt_card (Finset.ssubset_iff_subset_ne.mpr ⟨?_, ?_⟩)
      · intro j' hj'
        exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, lt_trans (Finset.mem_filter.mp hj').2 hlt⟩
      · intro heq
        have hj1 : j₁ ∈ Finset.univ.filter fun j' : Fin n => u j' < u j₁ :=
          heq ▸ Finset.mem_filter.mpr ⟨Finset.mem_univ _, hlt⟩
        exact lt_irrefl _ (Finset.mem_filter.mp hj1).2
    have hinj : Function.Injective rankFn := by
      intro j₁ j₂ h
      by_contra hne
      rcases lt_or_gt_of_ne (hdist j₁ j₂ hne) with hlt | hgt
      · exact ne_of_lt (hstrict j₁ j₂ hlt) h
      · exact ne_of_gt (hstrict j₂ j₁ hgt) h
    let π : Matching n := Equiv.ofBijective rankFn ⟨hinj, Finite.injective_iff_surjective.mp hinj⟩
    refine Set.mem_iUnion.mpr ⟨π, fun j => hubox j (Set.mem_univ j), fun j₁ j₂ hπ => ?_⟩
    by_contra hle
    push Not at hle
    rcases eq_or_lt_of_le hle with heq | hlt
    · have hjeq : j₁ = j₂ := by
        by_contra hne; exact hdist j₁ j₂ hne heq.symm
      subst hjeq; exact lt_irrefl _ hπ
    · exact lt_asymm hπ (hstrict j₂ j₁ hlt)
  have hle1 : cubeMeas n (⋃ π : Matching n, simplexCell π) ≤ 1 := by
    rw [← measure_univ (μ := cubeMeas n)]; exact measure_mono (Set.subset_univ _)
  have hge1 : 1 ≤ cubeMeas n (⋃ π : Matching n, simplexCell π) := by
    calc (1 : ℝ≥0∞) = cubeMeas n box := hbox.symm
      _ ≤ cubeMeas n (box \ bad) + cubeMeas n bad := by
          have : box ⊆ (box \ bad) ∪ bad := fun x hx => by by_cases h : x ∈ bad <;> [exact Or.inr h; exact Or.inl ⟨hx, h⟩]
          exact (measure_mono this).trans (measure_union_le _ _)
      _ = cubeMeas n (box \ bad) := by rw [hbad, add_zero]
      _ ≤ cubeMeas n (⋃ π : Matching n, simplexCell π) := measure_mono hsub
  exact le_antisymm hle1 hge1

private lemma piCongrLeft_const_apply {ι ι' α : Type*} [MeasurableSpace α]
    (f : ι' ≃ ι) (u : ι' → α) (i : ι) :
    MeasurableEquiv.piCongrLeft (fun _ : ι => α) f u i = u (f.symm i) := by
  simp [MeasurableEquiv.piCongrLeft, Equiv.piCongrLeft_apply_eq_cast]

private lemma cubeMeas_simplexCell_eq {n : ℕ} (π : Matching n) :
    cubeMeas n (simplexCell π) = cubeMeas n (simplexCell (Equiv.refl (Fin n))) := by
  have : IsProbabilityMeasure unitMeas := unitMeas_isProb
  have hmp := measurePreserving_piCongrLeft (fun _ : Fin n => unitMeas) π
  have hpre : simplexCell π =
      (MeasurableEquiv.piCongrLeft (fun _ : Fin n => ℝ) π) ⁻¹' simplexCell (Equiv.refl (Fin n)) := by
    ext u
    simp only [Set.mem_preimage, simplexCell, Set.mem_ofPred_eq, piCongrLeft_const_apply, Equiv.refl_apply]
    constructor
    · rintro ⟨hbox, hord⟩
      exact ⟨fun j => hbox (π.symm j), fun j₁ j₂ hlt => hord (π.symm j₁) (π.symm j₂) (by simpa using hlt)⟩
    · rintro ⟨hbox, hord⟩
      refine ⟨fun j => by simpa using hbox (π j), fun j₁ j₂ hlt => ?_⟩
      simpa using hord (π j₁) (π j₂) hlt
  rw [hpre]
  exact hmp.measure_preimage (simplexCell_measurable (Equiv.refl (Fin n))).nullMeasurableSet

private lemma cubeMeas_simplexCell {n : ℕ} (π : Matching n) :
    cubeMeas n (simplexCell π) = (Nat.factorial n : ℝ≥0∞)⁻¹ := by
  have hun := cubeMeas_iUnion_simplexCell n
  have hsum : cubeMeas n (⋃ π' : Matching n, simplexCell π') =
      ∑ π' : Matching n, cubeMeas n (simplexCell π') := by
    rw [measure_iUnion (fun _ _ hne => simplexCell_disjoint hne) simplexCell_measurable,
      tsum_fintype]
  rw [hsum] at hun
  have hconst : ∑ π' : Matching n, cubeMeas n (simplexCell π') =
      (Nat.factorial n : ℝ≥0∞) * cubeMeas n (simplexCell π) := by
    have h1 : ∀ π' : Matching n, cubeMeas n (simplexCell π') = cubeMeas n (simplexCell π) := fun π' =>
      (cubeMeas_simplexCell_eq π').trans (cubeMeas_simplexCell_eq π).symm
    simp_rw [h1]
    rw [Finset.sum_const, Finset.card_univ, Fintype.card_perm, Fintype.card_fin, nsmul_eq_mul]
  rw [hconst] at hun
  have hfac_ne : (Nat.factorial n : ℝ≥0∞) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero n)
  have hfac_top : (Nat.factorial n : ℝ≥0∞) ≠ ⊤ := ENNReal.natCast_ne_top _
  calc cubeMeas n (simplexCell π)
      = (Nat.factorial n : ℝ≥0∞)⁻¹ * ((Nat.factorial n : ℝ≥0∞) * cubeMeas n (simplexCell π)) := by
        rw [← mul_assoc, ENNReal.inv_mul_cancel hfac_ne hfac_top, one_mul]
    _ = (Nat.factorial n : ℝ≥0∞)⁻¹ := by rw [hun, mul_one]

private lemma lintegral_simplexCell_coord_refl {n : ℕ} (r : Fin n) :
    ∫⁻ u in simplexCell (Equiv.refl (Fin n)), ENNReal.ofReal (u r) ∂(cubeMeas n) =
      ((r.val + 1 : ℕ) : ℝ≥0∞) * (Nat.factorial (n + 1) : ℝ≥0∞)⁻¹ := by
  have : IsProbabilityMeasure unitMeas := unitMeas_isProb
  have : IsProbabilityMeasure (cubeMeas n) := cubeMeas_isProb n
  have hval : ∀ u ∈ simplexCell (Equiv.refl (Fin n)),
      ENNReal.ofReal (u r) = ∫⁻ t : ℝ, ({t : ℝ | t < u r}).indicator (fun _ => 1) t ∂unitMeas := by
    intro u hu
    change ENNReal.ofReal (u r) = ∫⁻ t : ℝ, (Set.Iio (u r)).indicator (fun _ => 1) t ∂unitMeas
    rw [lintegral_indicator measurableSet_Iio, setLIntegral_one]
    exact (unitMeas_lt (hu.1 r).1.le (hu.1 r).2.le).symm
  rw [setLIntegral_congr_fun (simplexCell_measurable _) hval]
  let S : Set (ℝ × (Fin n → ℝ)) := {z | z.2 ∈ simplexCell (Equiv.refl (Fin n)) ∧ z.1 < z.2 r}
  have hS_meas : MeasurableSet S :=
    ((simplexCell_measurable _).preimage measurable_snd).inter
      (measurableSet_lt measurable_fst ((measurable_pi_apply r).comp measurable_snd))
  have htonelli : ∫⁻ u in simplexCell (Equiv.refl (Fin n)),
        (∫⁻ t : ℝ, ({t : ℝ | t < u r}).indicator (fun _ => 1) t ∂unitMeas) ∂(cubeMeas n) =
      (unitMeas.prod (cubeMeas n)) S := by
    rw [← lintegral_indicator (simplexCell_measurable _)]
    have heq : ∀ u : Fin n → ℝ,
        (simplexCell (Equiv.refl (Fin n))).indicator
          (fun u => ∫⁻ t : ℝ, ({t : ℝ | t < u r}).indicator (fun _ => 1) t ∂unitMeas) u =
        ∫⁻ t : ℝ, S.indicator (fun _ => 1) (t, u) ∂unitMeas := by
      intro u
      by_cases hu : u ∈ simplexCell (Equiv.refl (Fin n))
      · rw [Set.indicator_of_mem hu]
        refine lintegral_congr fun t => ?_
        by_cases hlt : t < u r <;> simp [S, hu, hlt]
      · rw [Set.indicator_of_notMem hu]
        symm
        refine lintegral_eq_zero_iff (measurable_const.indicator (hS_meas.preimage (measurable_id.prodMk measurable_const))) |>.mpr ?_
        filter_upwards with t
        simp [S, hu]
    simp_rw [heq]
    rw [← lintegral_prod_symm (S.indicator (fun _ => 1)) (measurable_const.indicator hS_meas).aemeasurable,
      lintegral_indicator hS_meas, setLIntegral_one]
  rw [htonelli]
  have hmp := measurePreserving_piFinSuccAbove (fun _ : Fin (n + 1) => unitMeas) (0 : Fin (n + 1))
  let T : Set (Fin (n + 1) → ℝ) := (MeasurableEquiv.piFinSuccAbove (fun _ : Fin (n + 1) => ℝ) 0) ⁻¹' S
  have hST : (unitMeas.prod (cubeMeas n)) S = cubeMeas (n + 1) T :=
    (hmp.measure_preimage hS_meas.nullMeasurableSet).symm
  rw [hST]
  let insertFn : Fin (r.val + 1) → Fin (n + 1) → Fin (n + 1) := fun k =>
    Fin.cases ⟨k.val, by omega⟩ (fun j =>
      if j.val < k.val then ⟨j.val, by omega⟩ else ⟨j.val + 1, by omega⟩)
  let insertPerm : Fin (r.val + 1) → Matching (n + 1) := fun k =>
    have hf_inj : Function.Injective (insertFn k) := by
      intro a b
      refine Fin.cases ?_ ?_ a
      · refine Fin.cases (fun _ => rfl) (fun j h => ?_) b
        dsimp only [insertFn, Fin.cases_zero, Fin.cases_succ] at h
        split_ifs at h with hlt
        · have := congrArg Fin.val h; dsimp only at this; omega
        · have := congrArg Fin.val h; dsimp only at this; omega
      · intro i
        refine Fin.cases (fun h => ?_) (fun j h => ?_) b
        · dsimp only [insertFn, Fin.cases_zero, Fin.cases_succ] at h
          split_ifs at h with hlt
          · have := congrArg Fin.val h; dsimp only at this; omega
          · have := congrArg Fin.val h; dsimp only at this; omega
        · dsimp only [insertFn, Fin.cases_succ] at h
          split_ifs at h with h1 h2 h2
          · exact congrArg Fin.succ (Fin.ext (by have := congrArg Fin.val h; simpa using this))
          · have := congrArg Fin.val h; dsimp only at this; omega
          · have := congrArg Fin.val h; dsimp only at this; omega
          · exact congrArg Fin.succ (Fin.ext (Nat.succ.inj (by simpa using congrArg Fin.val h)))
    Equiv.ofBijective (insertFn k) ⟨hf_inj, Finite.injective_iff_surjective.mp hf_inj⟩
  have hinsert_apply : ∀ (k : Fin (r.val + 1)) (a : Fin (n + 1)), insertPerm k a = insertFn k a :=
    fun _ _ => rfl
  have hinsert0 : ∀ k : Fin (r.val + 1), (insertPerm k 0).val = k.val := fun k => by
    rw [hinsert_apply]; rfl
  have hinsertS : ∀ (k : Fin (r.val + 1)) (j : Fin n),
      (insertPerm k j.succ).val = if j.val < k.val then j.val else j.val + 1 := fun k j => by
    rw [hinsert_apply]
    dsimp only [insertFn, Fin.cases_succ]
    split_ifs <;> rfl
  have hinsert_inj : Function.Injective insertPerm := by
    intro k₁ k₂ h
    have h0 := congrArg Fin.val (Equiv.congr_fun h 0)
    rw [hinsert0 k₁, hinsert0 k₂] at h0
    exact Fin.ext h0
  have hsub1 : (⋃ k : Fin (r.val + 1), simplexCell (insertPerm k)) ⊆ T := by
    intro v hv
    rcases Set.mem_iUnion.mp hv with ⟨k, hvk⟩
    refine ⟨⟨fun j => hvk.1 j.succ, fun j₁ j₂ hlt => ?_⟩, ?_⟩
    · apply hvk.2 j₁.succ j₂.succ
      change (insertPerm k j₁.succ).val < (insertPerm k j₂.succ).val
      rw [hinsertS k j₁, hinsertS k j₂]
      have hlt' : j₁.val < j₂.val := hlt
      split_ifs <;> omega
    · apply hvk.2 0 r.succ
      change (insertPerm k 0).val < (insertPerm k r.succ).val
      rw [hinsert0 k, hinsertS k r]
      have hkr : k.val ≤ r.val := by omega
      split_ifs <;> omega
  let bad : Set (Fin (n + 1) → ℝ) :=
    ⋃ j : Fin n, {v : Fin (n + 1) → ℝ | v 0 = v j.succ}
  have hbad_zero : cubeMeas (n + 1) bad = 0 :=
    measure_iUnion_null fun j => cubeMeas_eq_diag_zero (Fin.succ_ne_zero j).symm
  have hsub2 : (T ∩ {v : Fin (n + 1) → ℝ | v 0 ∈ Set.Ioo (0 : ℝ) 1}) \ bad ⊆
      ⋃ k : Fin (r.val + 1), simplexCell (insertPerm k) := by
    intro v ⟨⟨⟨hvS, hv0r⟩, hv0box⟩, hnotbad⟩
    let kNat := (Finset.univ.filter fun j : Fin n => v j.succ < v 0).card
    have hk_le : kNat ≤ r.val := by
      have hsub_r : (Finset.univ.filter fun j : Fin n => v j.succ < v 0).image Fin.val ⊆ Finset.range r.val := by
        intro x hx
        rcases Finset.mem_image.mp hx with ⟨j, hj, rfl⟩
        have hvj : v j.succ < v 0 := (Finset.mem_filter.mp hj).2
        have hlt_r : v j.succ < v r.succ := lt_trans hvj hv0r
        refine Finset.mem_range.mpr ?_
        by_contra hge
        push Not at hge
        rcases eq_or_lt_of_le hge with heq | hgt
        · have : j = r := Fin.ext heq.symm
          subst this; exact lt_irrefl _ hlt_r
        · exact lt_asymm hlt_r (hvS.2 r j hgt)
      calc kNat = ((Finset.univ.filter fun j : Fin n => v j.succ < v 0).image Fin.val).card :=
            (Finset.card_image_of_injective _ Fin.val_injective).symm
        _ ≤ (Finset.range r.val).card := Finset.card_le_card hsub_r
        _ = r.val := Finset.card_range r.val
    let k : Fin (r.val + 1) := ⟨kNat, by omega⟩
    have hlt_iff : ∀ j : Fin n, v j.succ < v 0 ↔ j.val < k.val := by
      intro j
      constructor
      · intro hvj
        have hsub_j : (Finset.range (j.val + 1)) ⊆
            (Finset.univ.filter fun j' : Fin n => v j'.succ < v 0).image Fin.val := by
          intro x hx
          have hxj : x ≤ j.val := Nat.lt_succ_iff.mp (Finset.mem_range.mp hx)
          let j' : Fin n := ⟨x, lt_of_le_of_lt hxj j.2⟩
          refine Finset.mem_image.mpr ⟨j', Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩, rfl⟩
          rcases eq_or_lt_of_le hxj with rfl | hlt
          · exact hvj
          · exact lt_trans (hvS.2 j' j hlt) hvj
        have hcard := Finset.card_le_card hsub_j
        rw [Finset.card_range, Finset.card_image_of_injective _ Fin.val_injective] at hcard
        exact hcard
      · intro hjk
        by_contra hge
        push Not at hge
        have hne : v 0 ≠ v j.succ := fun h => hnotbad (Set.mem_iUnion.mpr ⟨j, h⟩)
        have hlt0 : v 0 < v j.succ := lt_of_le_of_ne hge hne
        have hsub_j : (Finset.univ.filter fun j' : Fin n => v j'.succ < v 0).image Fin.val ⊆
            Finset.range j.val := by
          intro x hx
          rcases Finset.mem_image.mp hx with ⟨j', hj', rfl⟩
          have hvj' : v j'.succ < v 0 := (Finset.mem_filter.mp hj').2
          have hlt' : v j'.succ < v j.succ := lt_trans hvj' hlt0
          refine Finset.mem_range.mpr ?_
          by_contra hge'
          push Not at hge'
          rcases eq_or_lt_of_le hge' with heq | hgt
          · have : j' = j := Fin.ext heq.symm; subst this; exact lt_irrefl _ hlt'
          · exact lt_asymm hlt' (hvS.2 j j' hgt)
        have hcard := Finset.card_le_card hsub_j
        rw [Finset.card_range, Finset.card_image_of_injective _ Fin.val_injective] at hcard
        change k.val ≤ j.val at hcard
        omega
    refine Set.mem_iUnion.mpr ⟨k, ?_, ?_⟩
    · intro a
      refine Fin.cases hv0box (fun j => hvS.1 j) a
    · intro a b
      refine Fin.cases ?_ ?_ a
      · refine Fin.cases (fun h => absurd h (lt_irrefl _)) (fun j h => ?_) b
        change (insertPerm k 0).val < (insertPerm k j.succ).val at h
        rw [hinsert0 k, hinsertS k j] at h
        have hge : ¬ j.val < k.val := by split_ifs at h with hj <;> omega
        have hvge : ¬ v j.succ < v 0 := fun hlt => hge ((hlt_iff j).mp hlt)
        have hne : v 0 ≠ v j.succ := fun heq => hnotbad (Set.mem_iUnion.mpr ⟨j, heq⟩)
        exact lt_of_le_of_ne (not_lt.mp hvge) hne
      · intro i
        refine Fin.cases (fun h => ?_) (fun j h => ?_) b
        · change (insertPerm k i.succ).val < (insertPerm k 0).val at h
          rw [hinsert0 k, hinsertS k i] at h
          have hlt : i.val < k.val := by split_ifs at h with hi <;> omega
          exact (hlt_iff i).mpr hlt
        · change (insertPerm k i.succ).val < (insertPerm k j.succ).val at h
          rw [hinsertS k i, hinsertS k j] at h
          have hij : i < j := by split_ifs at h <;> exact Fin.lt_def.mpr (by omega)
          exact hvS.2 i j hij
  have hv0_full : cubeMeas (n + 1) ({v : Fin (n + 1) → ℝ | v 0 ∈ Set.Ioo (0 : ℝ) 1}ᶜ) = 0 := by
    have hpre : {v : Fin (n + 1) → ℝ | v 0 ∈ Set.Ioo (0 : ℝ) 1} =
        Set.univ.pi (Function.update (fun _ : Fin (n + 1) => (Set.univ : Set ℝ)) 0 (Set.Ioo (0 : ℝ) 1)) := by
      ext v; simp only [Set.mem_ofPred_eq, Set.mem_univ_pi]
      constructor
      · intro h a
        by_cases ha : a = 0
        · subst ha; simpa using h
        · simp [Function.update_of_ne ha]
      · intro h; simpa using h 0
    have hmeas : MeasurableSet {v : Fin (n + 1) → ℝ | v 0 ∈ Set.Ioo (0 : ℝ) 1} :=
      measurableSet_Ioo.preimage (measurable_pi_apply 0)
    have : IsProbabilityMeasure (cubeMeas (n + 1)) := cubeMeas_isProb (n + 1)
    rw [measure_compl hmeas (measure_ne_top _ _), measure_univ, hpre]
    unfold cubeMeas
    rw [Measure.pi_pi]
    have h1 : ∀ a : Fin (n + 1),
        unitMeas (Function.update (fun _ : Fin (n + 1) => (Set.univ : Set ℝ)) 0 (Set.Ioo (0 : ℝ) 1) a) = 1 := by
      intro a
      by_cases ha : a = 0
      · subst ha; simp [unitMeas, Measure.restrict_apply measurableSet_Ioo, Real.volume_Ioo]
      · simp [Function.update_of_ne ha]
    simp [h1]
  have hTeq : cubeMeas (n + 1) T = cubeMeas (n + 1) (⋃ k : Fin (r.val + 1), simplexCell (insertPerm k)) := by
    refine le_antisymm ?_ (measure_mono hsub1)
    have hcov : T ⊆ (⋃ k : Fin (r.val + 1), simplexCell (insertPerm k)) ∪ bad ∪
        {v : Fin (n + 1) → ℝ | v 0 ∈ Set.Ioo (0 : ℝ) 1}ᶜ := by
      intro v hv
      by_cases hbox : v 0 ∈ Set.Ioo (0 : ℝ) 1
      · by_cases hb : v ∈ bad
        · exact Or.inl (Or.inr hb)
        · exact Or.inl (Or.inl (hsub2 ⟨⟨hv, hbox⟩, hb⟩))
      · exact Or.inr hbox
    calc cubeMeas (n + 1) T
        ≤ cubeMeas (n + 1) ((⋃ k : Fin (r.val + 1), simplexCell (insertPerm k)) ∪ bad) +
            cubeMeas (n + 1) ({v : Fin (n + 1) → ℝ | v 0 ∈ Set.Ioo (0 : ℝ) 1}ᶜ) :=
          (measure_mono hcov).trans (measure_union_le _ _)
      _ ≤ cubeMeas (n + 1) (⋃ k : Fin (r.val + 1), simplexCell (insertPerm k)) +
            cubeMeas (n + 1) bad + 0 := by
          rw [hv0_full]; gcongr; exact measure_union_le _ _
      _ = cubeMeas (n + 1) (⋃ k : Fin (r.val + 1), simplexCell (insertPerm k)) := by
          rw [hbad_zero, add_zero, add_zero]
  rw [hTeq, measure_iUnion (fun _ _ hne => simplexCell_disjoint (fun h => hne (hinsert_inj h)))
    (fun k => simplexCell_measurable (insertPerm k)), tsum_fintype]
  simp_rw [cubeMeas_simplexCell]
  rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]

private lemma lintegral_simplexCell_coord {n : ℕ} (π : Matching n) (j : Fin n) :
    ∫⁻ u in simplexCell π, ENNReal.ofReal (u j) ∂(cubeMeas n) =
      (((π j).val + 1 : ℕ) : ℝ≥0∞) * (Nat.factorial (n + 1) : ℝ≥0∞)⁻¹ := by
  have : IsProbabilityMeasure unitMeas := unitMeas_isProb
  have hmp := measurePreserving_piCongrLeft (fun _ : Fin n => unitMeas) π
  have hpre : simplexCell π =
      (MeasurableEquiv.piCongrLeft (fun _ : Fin n => ℝ) π) ⁻¹' simplexCell (Equiv.refl (Fin n)) := by
    ext u
    simp only [Set.mem_preimage, simplexCell, Set.mem_ofPred_eq, piCongrLeft_const_apply, Equiv.refl_apply]
    constructor
    · rintro ⟨hbox, hord⟩
      exact ⟨fun i => hbox (π.symm i), fun j₁ j₂ hlt => hord (π.symm j₁) (π.symm j₂) (by simpa using hlt)⟩
    · rintro ⟨hbox, hord⟩
      exact ⟨fun i => by simpa using hbox (π i), fun j₁ j₂ hlt => by simpa using hord (π j₁) (π j₂) hlt⟩
  have heval : ∀ u : Fin n → ℝ, u j = (MeasurableEquiv.piCongrLeft (fun _ : Fin n => ℝ) π u) (π j) := fun u => by
    rw [piCongrLeft_const_apply, Equiv.symm_apply_apply]
  rw [← lintegral_indicator (simplexCell_measurable π)]
  have hind : ∀ u : Fin n → ℝ,
      (simplexCell π).indicator (fun u => ENNReal.ofReal (u j)) u =
      ((simplexCell (Equiv.refl (Fin n))).indicator (fun v => ENNReal.ofReal (v (π j))))
        (MeasurableEquiv.piCongrLeft (fun _ : Fin n => ℝ) π u) := by
    intro u
    by_cases hu : u ∈ simplexCell π
    · have hu' : MeasurableEquiv.piCongrLeft (fun _ : Fin n => ℝ) π u ∈ simplexCell (Equiv.refl (Fin n)) := by
        rwa [hpre] at hu
      rw [Set.indicator_of_mem hu, Set.indicator_of_mem hu', heval u]
    · have hu' : MeasurableEquiv.piCongrLeft (fun _ : Fin n => ℝ) π u ∉ simplexCell (Equiv.refl (Fin n)) := by
        rwa [hpre] at hu
      rw [Set.indicator_of_notMem hu, Set.indicator_of_notMem hu']
  simp_rw [hind]
  unfold cubeMeas
  rw [hmp.lintegral_comp_emb (MeasurableEquiv.piCongrLeft (fun _ : Fin n => ℝ) π).measurableEmbedding]
  rw [lintegral_indicator (simplexCell_measurable _)]
  exact lintegral_simplexCell_coord_refl (π j)

-- Profile probability space Ω n = (Fin n × Fin n) → (ℝ × ℝ)

private abbrev ProfSpace (n : ℕ) := (Fin n × Fin n) → (ℝ × ℝ)

private noncomputable def profMeas (n : ℕ) : Measure (ProfSpace n) :=
  Measure.pi (fun _ : Fin n × Fin n => unitMeas.prod unitMeas)

private lemma profMeas_isProb (n : ℕ) : IsProbabilityMeasure (profMeas n) := by
  have : IsProbabilityMeasure unitMeas := unitMeas_isProb
  unfold profMeas
  infer_instance

private noncomputable def matMeas (n : ℕ) : Measure (Fin n → Fin n → ℝ) :=
  Measure.pi (fun _ : Fin n => cubeMeas n)

private lemma matMeas_isProb (n : ℕ) : IsProbabilityMeasure (matMeas n) := by
  have : IsProbabilityMeasure (cubeMeas n) := cubeMeas_isProb n
  unfold matMeas
  infer_instance

private def profToMats (n : ℕ) : ProfSpace n ≃ᵐ (Fin n → Fin n → ℝ) × (Fin n → Fin n → ℝ) :=
  (MeasurableEquiv.arrowProdEquivProdArrow ℝ ℝ (Fin n × Fin n)).trans
    (MeasurableEquiv.prodCongr
      (MeasurableEquiv.curry (Fin n) (Fin n) ℝ)
      ((MeasurableEquiv.piCongrLeft (fun _ : Fin n × Fin n => ℝ) (Equiv.prodComm (Fin n) (Fin n))).trans
        (MeasurableEquiv.curry (Fin n) (Fin n) ℝ)))

private lemma profToMats_apply (n : ℕ) (ω : ProfSpace n) :
    profToMats n ω = (fun i j => (ω (i, j)).1, fun j i => (ω (i, j)).2) := rfl

private lemma measurePreserving_curry_cube (n : ℕ) :
    MeasurePreserving (MeasurableEquiv.curry (Fin n) (Fin n) ℝ)
      (Measure.pi (fun _ : Fin n × Fin n => unitMeas)) (matMeas n) := by
  have : IsProbabilityMeasure unitMeas := unitMeas_isProb
  have : IsProbabilityMeasure (cubeMeas n) := cubeMeas_isProb n
  refine ⟨(MeasurableEquiv.curry (Fin n) (Fin n) ℝ).measurable, ?_⟩
  have hsymm : Measure.map (MeasurableEquiv.curry (Fin n) (Fin n) ℝ).symm (matMeas n) =
      Measure.pi (fun _ : Fin n × Fin n => unitMeas) := by
    symm
    refine Measure.pi_eq fun s hs => ?_
    rw [Measure.map_apply (MeasurableEquiv.curry (Fin n) (Fin n) ℝ).symm.measurable (MeasurableSet.univ_pi hs)]
    have hpre : (MeasurableEquiv.curry (Fin n) (Fin n) ℝ).symm ⁻¹' Set.univ.pi s =
        Set.univ.pi (fun i : Fin n => Set.univ.pi (fun j : Fin n => s (i, j))) := by
      ext f; simp [MeasurableEquiv.curry]
    rw [hpre]
    unfold matMeas cubeMeas
    rw [Measure.pi_pi]
    simp_rw [Measure.pi_pi]
    exact (Fintype.prod_prod_type (fun p : Fin n × Fin n => unitMeas (s p))).symm
  rw [← hsymm, Measure.map_map (MeasurableEquiv.curry (Fin n) (Fin n) ℝ).measurable
    (MeasurableEquiv.curry (Fin n) (Fin n) ℝ).symm.measurable]
  simp

private lemma profToMats_measurePreserving (n : ℕ) :
    MeasurePreserving (profToMats n) (profMeas n) ((matMeas n).prod (matMeas n)) := by
  have : IsProbabilityMeasure unitMeas := unitMeas_isProb
  have : IsProbabilityMeasure (cubeMeas n) := cubeMeas_isProb n
  have : IsProbabilityMeasure (matMeas n) := matMeas_isProb n
  have h1 := measurePreserving_arrowProdEquivProdArrow ℝ ℝ (Fin n × Fin n)
    (fun _ => unitMeas) (fun _ => unitMeas)
  have h2 := measurePreserving_curry_cube n
  have h3 := h2.comp (measurePreserving_piCongrLeft (fun _ : Fin n × Fin n => unitMeas) (Equiv.prodComm (Fin n) (Fin n)))
  exact (h2.prod h3).comp h1

private def profCell {n : ℕ} (p : Profile n) : Set (ProfSpace n) :=
  {ω | (∀ i : Fin n, (fun j => (ω (i, j)).1) ∈ simplexCell (p.1 i)) ∧
       (∀ j : Fin n, (fun i => (ω (i, j)).2) ∈ simplexCell (p.2 j))}

private lemma profCell_preimage {n : ℕ} (p : Profile n) :
    profCell p = (profToMats n) ⁻¹'
      ((Set.univ.pi fun i => simplexCell (p.1 i)) ×ˢ (Set.univ.pi fun j => simplexCell (p.2 j))) := by
  ext ω
  simp [profCell, profToMats_apply]

private lemma profCell_measurable {n : ℕ} (p : Profile n) : MeasurableSet (profCell p) := by
  rw [profCell_preimage]
  exact ((MeasurableSet.univ_pi fun i => simplexCell_measurable (p.1 i)).prod
    (MeasurableSet.univ_pi fun j => simplexCell_measurable (p.2 j))).preimage (profToMats n).measurable

private lemma profCell_disjoint {n : ℕ} {p₁ p₂ : Profile n} (hne : p₁ ≠ p₂) :
    Disjoint (profCell p₁) (profCell p₂) := by
  refine Set.disjoint_left.mpr fun ω h1 h2 => hne ?_
  ext1
  · funext i
    by_contra hne'
    exact Set.disjoint_left.mp (simplexCell_disjoint hne') (h1.1 i) (h2.1 i)
  · funext j
    by_contra hne'
    exact Set.disjoint_left.mp (simplexCell_disjoint hne') (h1.2 j) (h2.2 j)

private lemma profMeas_profCell {n : ℕ} (p : Profile n) :
    profMeas n (profCell p) = (Fintype.card (Profile n) : ℝ≥0∞)⁻¹ := by
  have : IsProbabilityMeasure (cubeMeas n) := cubeMeas_isProb n
  have : IsProbabilityMeasure (matMeas n) := matMeas_isProb n
  rw [profCell_preimage]
  have hms : MeasurableSet ((Set.univ.pi fun i => simplexCell (p.1 i)) ×ˢ
      (Set.univ.pi fun j => simplexCell (p.2 j))) :=
    (MeasurableSet.univ_pi fun i => simplexCell_measurable (p.1 i)).prod
      (MeasurableSet.univ_pi fun j => simplexCell_measurable (p.2 j))
  rw [(profToMats_measurePreserving n).measure_preimage hms.nullMeasurableSet, Measure.prod_prod]
  unfold matMeas
  rw [Measure.pi_pi, Measure.pi_pi]
  simp_rw [cubeMeas_simplexCell]
  simp only [Finset.prod_const, Finset.card_univ, Fintype.card_fin]
  have hcard : Fintype.card (Profile n) = Nat.factorial n ^ n * Nat.factorial n ^ n := by
    simp [Profile, Fintype.card_prod, Fintype.card_pi, Fintype.card_perm, Fintype.card_fin]
  rw [hcard, Nat.cast_mul, Nat.cast_pow, ENNReal.mul_inv (Or.inl (pow_ne_zero _ (Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero n))))
    (Or.inl (ENNReal.pow_ne_top (ENNReal.natCast_ne_top _))), ENNReal.inv_pow]

private lemma profMeas_iUnion_profCell (n : ℕ) :
    profMeas n (⋃ p : Profile n, profCell p) = 1 := by
  rw [measure_iUnion (fun _ _ hne => profCell_disjoint hne) profCell_measurable, tsum_fintype]
  simp_rw [profMeas_profCell]
  rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul,
    ENNReal.mul_inv_cancel (Nat.cast_ne_zero.mpr (Fintype.card_pos (α := Profile n)).ne')
      (ENNReal.natCast_ne_top _)]

private noncomputable def matchedX {n : ℕ} (ω : ProfSpace n) : ℝ :=
  ∑ p : Profile n, (profCell p).indicator (fun ω => ∑ i : Fin n, (ω (i, partner p i)).1) ω

private noncomputable def matchedY {n : ℕ} (ω : ProfSpace n) : ℝ :=
  ∑ p : Profile n, (profCell p).indicator (fun ω => ∑ j : Fin n, (ω ((partner p).symm j, j)).2) ω

private lemma matchedX_on_profCell {n : ℕ} {p : Profile n} {ω : ProfSpace n} (hω : ω ∈ profCell p) :
    matchedX ω = ∑ i : Fin n, (ω (i, partner p i)).1 := by
  unfold matchedX
  rw [Finset.sum_eq_single p]
  · exact Set.indicator_of_mem hω _
  · intro q _ hqp
    exact Set.indicator_of_notMem (Set.disjoint_left.mp (profCell_disjoint hqp.symm) hω) _
  · intro h; exact absurd (Finset.mem_univ p) h

private lemma matchedY_on_profCell {n : ℕ} {p : Profile n} {ω : ProfSpace n} (hω : ω ∈ profCell p) :
    matchedY ω = ∑ j : Fin n, (ω ((partner p).symm j, j)).2 := by
  unfold matchedY
  rw [Finset.sum_eq_single p]
  · exact Set.indicator_of_mem hω _
  · intro q _ hqp
    exact Set.indicator_of_notMem (Set.disjoint_left.mp (profCell_disjoint hqp.symm) hω) _
  · intro h; exact absurd (Finset.mem_univ p) h

private lemma matchedX_measurable (n : ℕ) : Measurable (matchedX (n := n)) := by
  unfold matchedX
  refine Finset.measurable_sum Finset.univ fun p _ => ?_
  refine Measurable.indicator ?_ (profCell_measurable p)
  exact Finset.measurable_sum Finset.univ fun i _ => measurable_fst.comp (measurable_pi_apply (i, partner p i))

private lemma matchedY_measurable (n : ℕ) : Measurable (matchedY (n := n)) := by
  unfold matchedY
  refine Finset.measurable_sum Finset.univ fun p _ => ?_
  refine Measurable.indicator ?_ (profCell_measurable p)
  exact Finset.measurable_sum Finset.univ fun j _ => measurable_snd.comp (measurable_pi_apply ((partner p).symm j, j))

private lemma lintegral_matMeas_row_coord {n : ℕ} (W : Fin n → Matching n) (i₀ j₀ : Fin n) :
    ∫⁻ U in Set.univ.pi (fun i => simplexCell (W i)), ENNReal.ofReal (U i₀ j₀) ∂(matMeas n) =
      (((W i₀ j₀).val + 1 : ℕ) : ℝ≥0∞) * ((n + 1 : ℕ) : ℝ≥0∞)⁻¹ *
        matMeas n (Set.univ.pi fun i => simplexCell (W i)) := by
  cases n with
  | zero => exact Fin.elim0 i₀
  | succ m =>
    have : IsProbabilityMeasure (cubeMeas (m + 1)) := cubeMeas_isProb (m + 1)
    have : IsProbabilityMeasure (matMeas (m + 1)) := matMeas_isProb (m + 1)
    have hmp := measurePreserving_piFinSuccAbove (fun _ : Fin (m + 1) => cubeMeas (m + 1)) i₀
    let e := MeasurableEquiv.piFinSuccAbove (fun _ : Fin (m + 1) => Fin (m + 1) → ℝ) i₀
    let S1 : Set (Fin (m + 1) → ℝ) := simplexCell (W i₀)
    let S2 : Set (Fin m → Fin (m + 1) → ℝ) := Set.univ.pi fun k => simplexCell (W (i₀.succAbove k))
    have hpre : Set.univ.pi (fun i => simplexCell (W i)) = e ⁻¹' (S1 ×ˢ S2) := by
      ext U
      simp only [Set.mem_univ_pi, Set.mem_preimage, Set.mem_prod, S1, S2, e,
        MeasurableEquiv.piFinSuccAbove_apply]
      constructor
      · intro hU; exact ⟨hU i₀, fun k => hU (i₀.succAbove k)⟩
      · rintro ⟨h0, hrest⟩ i
        by_cases hi : i = i₀
        · subst hi; exact h0
        · obtain ⟨k, rfl⟩ := Fin.exists_succAbove_eq hi
          exact hrest k
    have hS1m : MeasurableSet S1 := simplexCell_measurable (W i₀)
    have hS2m : MeasurableSet S2 := MeasurableSet.univ_pi fun k => simplexCell_measurable (W (i₀.succAbove k))
    have hfullm : MeasurableSet (Set.univ.pi fun i => simplexCell (W i)) :=
      MeasurableSet.univ_pi fun i => simplexCell_measurable (W i)
    rw [← lintegral_indicator hfullm]
    have hind : ∀ U : Fin (m + 1) → Fin (m + 1) → ℝ,
        (Set.univ.pi fun i => simplexCell (W i)).indicator (fun U => ENNReal.ofReal (U i₀ j₀)) U =
        ((S1 ×ˢ S2).indicator (fun z => ENNReal.ofReal (z.1 j₀))) (e U) := by
      intro U
      by_cases hU : U ∈ Set.univ.pi (fun i => simplexCell (W i))
      · have hU' : e U ∈ S1 ×ˢ S2 := by rwa [hpre] at hU
        rw [Set.indicator_of_mem hU, Set.indicator_of_mem hU']; rfl
      · have hU' : e U ∉ S1 ×ˢ S2 := by rwa [hpre] at hU
        rw [Set.indicator_of_notMem hU, Set.indicator_of_notMem hU']
    simp_rw [hind]
    unfold matMeas
    rw [hmp.lintegral_comp_emb e.measurableEmbedding]
    rw [lintegral_indicator (hS1m.prod hS2m)]
    have hprod_int : ∫⁻ z in S1 ×ˢ S2, ENNReal.ofReal (z.1 j₀)
          ∂((cubeMeas (m + 1)).prod (Measure.pi fun _ : Fin m => cubeMeas (m + 1))) =
        (∫⁻ u in S1, ENNReal.ofReal (u j₀) ∂(cubeMeas (m + 1))) *
          (Measure.pi fun _ : Fin m => cubeMeas (m + 1)) S2 := by
      rw [← lintegral_indicator (hS1m.prod hS2m), lintegral_prod]
      · have hrow : ∀ u : Fin (m + 1) → ℝ,
            ∫⁻ rest : Fin m → Fin (m + 1) → ℝ,
              (S1 ×ˢ S2).indicator (fun z => ENNReal.ofReal (z.1 j₀)) (u, rest)
              ∂(Measure.pi fun _ : Fin m => cubeMeas (m + 1)) =
            S1.indicator (fun u => ENNReal.ofReal (u j₀)) u *
              (Measure.pi fun _ : Fin m => cubeMeas (m + 1)) S2 := by
          intro u
          by_cases hu : u ∈ S1
          · rw [Set.indicator_of_mem hu]
            have hslice : ∀ rest, (S1 ×ˢ S2).indicator (fun z => ENNReal.ofReal (z.1 j₀)) (u, rest) =
                S2.indicator (fun _ => ENNReal.ofReal (u j₀)) rest := fun rest => by
              by_cases hr : rest ∈ S2 <;> simp [hu, hr]
            simp_rw [hslice]
            rw [lintegral_indicator hS2m, setLIntegral_const]
          · rw [Set.indicator_of_notMem hu, zero_mul]
            have h0 : ∀ rest, (S1 ×ˢ S2).indicator (fun z => ENNReal.ofReal (z.1 j₀)) (u, rest) = 0 := fun rest => by
              simp [hu]
            simp [h0]
        simp_rw [hrow]
        rw [lintegral_mul_const _ (by measurability), lintegral_indicator hS1m]
      · exact ((ENNReal.measurable_ofReal.comp ((measurable_pi_apply j₀).comp measurable_fst)).indicator
          (hS1m.prod hS2m)).aemeasurable
    rw [hprod_int, lintegral_simplexCell_coord (W i₀) j₀]
    have hmeas_eq : (Measure.pi fun _ : Fin (m + 1) => cubeMeas (m + 1)) (Set.univ.pi fun i => simplexCell (W i)) =
        cubeMeas (m + 1) S1 * (Measure.pi fun _ : Fin m => cubeMeas (m + 1)) S2 := by
      rw [hpre, hmp.measure_preimage (hS1m.prod hS2m).nullMeasurableSet, Measure.prod_prod]
    rw [hmeas_eq, cubeMeas_simplexCell (W i₀)]
    have hfac : (Nat.factorial (m + 1 + 1) : ℝ≥0∞)⁻¹ =
        ((m + 1 + 1 : ℕ) : ℝ≥0∞)⁻¹ * (Nat.factorial (m + 1) : ℝ≥0∞)⁻¹ := by
      rw [Nat.factorial_succ, Nat.cast_mul, ENNReal.mul_inv
        (Or.inl (Nat.cast_ne_zero.mpr (Nat.succ_ne_zero (m + 1))))
        (Or.inl (ENNReal.natCast_ne_top _))]
    rw [hfac]
    ring

private lemma lintegral_matchedX {n : ℕ} :
    ∫⁻ ω : ProfSpace n, ENNReal.ofReal (matchedX ω) ∂(profMeas n) =
      ENNReal.ofReal (avg (totalProposals (n := n)) / ((n + 1 : ℕ) : ℝ)) := by
  have : IsProbabilityMeasure (matMeas n) := matMeas_isProb n
  have : IsProbabilityMeasure (profMeas n) := profMeas_isProb n
  have hun := profMeas_iUnion_profCell n
  have hcompl : profMeas n ((⋃ p : Profile n, profCell p)ᶜ) = 0 := by
    rw [measure_compl (MeasurableSet.iUnion profCell_measurable) (measure_ne_top _ _), measure_univ, hun, tsub_self]
  have hsplit : ∫⁻ ω : ProfSpace n, ENNReal.ofReal (matchedX ω) ∂(profMeas n) =
      ∑ p : Profile n, ∫⁻ ω in profCell p, ENNReal.ofReal (∑ i : Fin n, (ω (i, partner p i)).1) ∂(profMeas n) := by
    have hae : (fun ω : ProfSpace n => ENNReal.ofReal (matchedX ω)) =ᵐ[profMeas n]
        (⋃ p : Profile n, profCell p).indicator (fun ω => ENNReal.ofReal (matchedX ω)) := by
      filter_upwards [mem_ae_iff.mpr hcompl] with ω hω
      exact (Set.indicator_of_mem hω (fun ω => ENNReal.ofReal (matchedX ω))).symm
    rw [lintegral_congr_ae hae, lintegral_indicator (MeasurableSet.iUnion profCell_measurable),
      lintegral_iUnion profCell_measurable (fun _ _ hne => profCell_disjoint hne), tsum_fintype]
    refine Finset.sum_congr rfl fun p _ => setLIntegral_congr_fun (profCell_measurable p) fun ω hω => ?_
    rw [matchedX_on_profCell hω]
  rw [hsplit]
  have hcell : ∀ p : Profile n,
      ∫⁻ ω in profCell p, ENNReal.ofReal (∑ i : Fin n, (ω (i, partner p i)).1) ∂(profMeas n) =
        ENNReal.ofReal (totalProposals p) * ((n + 1 : ℕ) : ℝ≥0∞)⁻¹ * (Fintype.card (Profile n) : ℝ≥0∞)⁻¹ := by
    intro p
    have hsum_ofReal : ∀ ω ∈ profCell p,
        ENNReal.ofReal (∑ i : Fin n, (ω (i, partner p i)).1) =
          ∑ i : Fin n, ENNReal.ofReal ((ω (i, partner p i)).1) := by
      intro ω hω
      exact ENNReal.ofReal_sum_of_nonneg fun i _ => (hω.1 i).1 (partner p i) |>.1.le
    rw [setLIntegral_congr_fun (profCell_measurable p) hsum_ofReal,
      lintegral_finsetSum Finset.univ fun i _ => by measurability]
    have hcoord : ∀ i : Fin n,
        ∫⁻ ω in profCell p, ENNReal.ofReal ((ω (i, partner p i)).1) ∂(profMeas n) =
          (((p.1 i (partner p i)).val + 1 : ℕ) : ℝ≥0∞) * ((n + 1 : ℕ) : ℝ≥0∞)⁻¹ *
            (Fintype.card (Profile n) : ℝ≥0∞)⁻¹ := by
      intro i
      let S1 : Set (Fin n → Fin n → ℝ) := Set.univ.pi fun u => simplexCell (p.1 u)
      let S2 : Set (Fin n → Fin n → ℝ) := Set.univ.pi fun v => simplexCell (p.2 v)
      have hS1m : MeasurableSet S1 := MeasurableSet.univ_pi fun u => simplexCell_measurable (p.1 u)
      have hS2m : MeasurableSet S2 := MeasurableSet.univ_pi fun v => simplexCell_measurable (p.2 v)
      rw [← lintegral_indicator (profCell_measurable p)]
      have hind : ∀ ω : ProfSpace n,
          (profCell p).indicator (fun ω => ENNReal.ofReal ((ω (i, partner p i)).1)) ω =
          ((S1 ×ˢ S2).indicator (fun z => ENNReal.ofReal (z.1 i (partner p i)))) (profToMats n ω) := by
        intro ω
        by_cases hω : ω ∈ profCell p
        · have hω' : profToMats n ω ∈ S1 ×ˢ S2 := by rwa [profCell_preimage] at hω
          rw [Set.indicator_of_mem hω, Set.indicator_of_mem hω', profToMats_apply]
        · have hω' : profToMats n ω ∉ S1 ×ˢ S2 := by rwa [profCell_preimage] at hω
          rw [Set.indicator_of_notMem hω, Set.indicator_of_notMem hω']
      simp_rw [hind]
      rw [(profToMats_measurePreserving n).lintegral_comp_emb (profToMats n).measurableEmbedding]
      rw [lintegral_prod]
      · have hrow : ∀ U : Fin n → Fin n → ℝ,
            ∫⁻ V : Fin n → Fin n → ℝ, (S1 ×ˢ S2).indicator (fun z => ENNReal.ofReal (z.1 i (partner p i))) (U, V) ∂(matMeas n) =
            S1.indicator (fun U => ENNReal.ofReal (U i (partner p i))) U * matMeas n S2 := by
          intro U
          by_cases hU : U ∈ S1
          · rw [Set.indicator_of_mem hU]
            have hslice : ∀ V, (S1 ×ˢ S2).indicator (fun z => ENNReal.ofReal (z.1 i (partner p i))) (U, V) =
                S2.indicator (fun _ => ENNReal.ofReal (U i (partner p i))) V := fun V => by
              by_cases hV : V ∈ S2 <;> simp [hU, hV]
            simp_rw [hslice]
            rw [lintegral_indicator hS2m, setLIntegral_const]
          · rw [Set.indicator_of_notMem hU, zero_mul]
            have h0 : ∀ V, (S1 ×ˢ S2).indicator (fun z => ENNReal.ofReal (z.1 i (partner p i))) (U, V) = 0 := fun V => by
              simp [hU]
            simp [h0]
        simp_rw [hrow]
        rw [lintegral_mul_const _ (by measurability), lintegral_indicator hS1m]
        rw [lintegral_matMeas_row_coord p.1 i (partner p i)]
        have hprod_m : matMeas n S1 * matMeas n S2 = (Fintype.card (Profile n) : ℝ≥0∞)⁻¹ := by
          rw [← Measure.prod_prod, ← (profToMats_measurePreserving n).measure_preimage (hS1m.prod hS2m).nullMeasurableSet,
            ← profCell_preimage p, profMeas_profCell p]
        rw [mul_assoc, hprod_m]
      · exact ((ENNReal.measurable_ofReal.comp ((measurable_pi_apply (partner p i)).comp
          ((measurable_pi_apply i).comp measurable_fst))).indicator (hS1m.prod hS2m)).aemeasurable
    simp_rw [hcoord]
    rw [← Finset.sum_mul, ← Finset.sum_mul]
    congr 2
    unfold totalProposals
    rw [ENNReal.ofReal_sum_of_nonneg fun i _ => Nat.cast_nonneg _]
    refine Finset.sum_congr rfl fun i _ => by rw [ENNReal.ofReal_natCast]
  simp_rw [hcell]
  rw [← Finset.sum_mul, ← Finset.sum_mul]
  have hnn : ∀ p : Profile n, 0 ≤ totalProposals p := fun p =>
    Finset.sum_nonneg fun i _ => Nat.cast_nonneg _
  rw [← ENNReal.ofReal_sum_of_nonneg (fun p _ => hnn p)]
  unfold avg
  rw [div_div, ENNReal.ofReal_div_of_pos (by positivity)]
  rw [ENNReal.ofReal_mul (Nat.cast_nonneg _), ENNReal.ofReal_natCast, ENNReal.ofReal_natCast,
    ENNReal.div_eq_inv_mul, ENNReal.mul_inv (Or.inl (Nat.cast_ne_zero.mpr (Fintype.card_pos (α := Profile n)).ne'))
      (Or.inl (ENNReal.natCast_ne_top _))]
  ring

private lemma lintegral_matchedY {n : ℕ} :
    ∫⁻ ω : ProfSpace n, ENNReal.ofReal (matchedY ω) ∂(profMeas n) =
      ENNReal.ofReal (avg (totalManRanks (n := n)) / ((n + 1 : ℕ) : ℝ)) := by
  have : IsProbabilityMeasure (matMeas n) := matMeas_isProb n
  have : IsProbabilityMeasure (profMeas n) := profMeas_isProb n
  have hun := profMeas_iUnion_profCell n
  have hcompl : profMeas n ((⋃ p : Profile n, profCell p)ᶜ) = 0 := by
    rw [measure_compl (MeasurableSet.iUnion profCell_measurable) (measure_ne_top _ _), measure_univ, hun, tsub_self]
  have hsplit : ∫⁻ ω : ProfSpace n, ENNReal.ofReal (matchedY ω) ∂(profMeas n) =
      ∑ p : Profile n, ∫⁻ ω in profCell p, ENNReal.ofReal (∑ j : Fin n, (ω ((partner p).symm j, j)).2) ∂(profMeas n) := by
    have hae : (fun ω : ProfSpace n => ENNReal.ofReal (matchedY ω)) =ᵐ[profMeas n]
        (⋃ p : Profile n, profCell p).indicator (fun ω => ENNReal.ofReal (matchedY ω)) := by
      filter_upwards [mem_ae_iff.mpr hcompl] with ω hω
      exact (Set.indicator_of_mem hω (fun ω => ENNReal.ofReal (matchedY ω))).symm
    rw [lintegral_congr_ae hae, lintegral_indicator (MeasurableSet.iUnion profCell_measurable),
      lintegral_iUnion profCell_measurable (fun _ _ hne => profCell_disjoint hne), tsum_fintype]
    refine Finset.sum_congr rfl fun p _ => setLIntegral_congr_fun (profCell_measurable p) fun ω hω => ?_
    rw [matchedY_on_profCell hω]
  rw [hsplit]
  have hcell : ∀ p : Profile n,
      ∫⁻ ω in profCell p, ENNReal.ofReal (∑ j : Fin n, (ω ((partner p).symm j, j)).2) ∂(profMeas n) =
        ENNReal.ofReal (totalManRanks p) * ((n + 1 : ℕ) : ℝ≥0∞)⁻¹ * (Fintype.card (Profile n) : ℝ≥0∞)⁻¹ := by
    intro p
    have hsum_ofReal : ∀ ω ∈ profCell p,
        ENNReal.ofReal (∑ j : Fin n, (ω ((partner p).symm j, j)).2) =
          ∑ j : Fin n, ENNReal.ofReal ((ω ((partner p).symm j, j)).2) := by
      intro ω hω
      exact ENNReal.ofReal_sum_of_nonneg fun j _ => (hω.2 j).1 ((partner p).symm j) |>.1.le
    rw [setLIntegral_congr_fun (profCell_measurable p) hsum_ofReal,
      lintegral_finsetSum Finset.univ fun j _ => by measurability]
    have hcoord : ∀ j : Fin n,
        ∫⁻ ω in profCell p, ENNReal.ofReal ((ω ((partner p).symm j, j)).2) ∂(profMeas n) =
          (((p.2 j ((partner p).symm j)).val + 1 : ℕ) : ℝ≥0∞) * ((n + 1 : ℕ) : ℝ≥0∞)⁻¹ *
            (Fintype.card (Profile n) : ℝ≥0∞)⁻¹ := by
      intro j
      let S1 : Set (Fin n → Fin n → ℝ) := Set.univ.pi fun u => simplexCell (p.1 u)
      let S2 : Set (Fin n → Fin n → ℝ) := Set.univ.pi fun v => simplexCell (p.2 v)
      have hS1m : MeasurableSet S1 := MeasurableSet.univ_pi fun u => simplexCell_measurable (p.1 u)
      have hS2m : MeasurableSet S2 := MeasurableSet.univ_pi fun v => simplexCell_measurable (p.2 v)
      rw [← lintegral_indicator (profCell_measurable p)]
      have hind : ∀ ω : ProfSpace n,
          (profCell p).indicator (fun ω => ENNReal.ofReal ((ω ((partner p).symm j, j)).2)) ω =
          ((S1 ×ˢ S2).indicator (fun z => ENNReal.ofReal (z.2 j ((partner p).symm j)))) (profToMats n ω) := by
        intro ω
        by_cases hω : ω ∈ profCell p
        · have hω' : profToMats n ω ∈ S1 ×ˢ S2 := by rwa [profCell_preimage] at hω
          rw [Set.indicator_of_mem hω, Set.indicator_of_mem hω', profToMats_apply]
        · have hω' : profToMats n ω ∉ S1 ×ˢ S2 := by rwa [profCell_preimage] at hω
          rw [Set.indicator_of_notMem hω, Set.indicator_of_notMem hω']
      simp_rw [hind]
      rw [(profToMats_measurePreserving n).lintegral_comp_emb (profToMats n).measurableEmbedding]
      rw [lintegral_prod_symm]
      · have hcol : ∀ V : Fin n → Fin n → ℝ,
            ∫⁻ U : Fin n → Fin n → ℝ, (S1 ×ˢ S2).indicator (fun z => ENNReal.ofReal (z.2 j ((partner p).symm j))) (U, V) ∂(matMeas n) =
            S2.indicator (fun V => ENNReal.ofReal (V j ((partner p).symm j))) V * matMeas n S1 := by
          intro V
          by_cases hV : V ∈ S2
          · rw [Set.indicator_of_mem hV]
            have hslice : ∀ U, (S1 ×ˢ S2).indicator (fun z => ENNReal.ofReal (z.2 j ((partner p).symm j))) (U, V) =
                S1.indicator (fun _ => ENNReal.ofReal (V j ((partner p).symm j))) U := fun U => by
              by_cases hU : U ∈ S1 <;> simp [hU, hV]
            simp_rw [hslice]
            rw [lintegral_indicator hS1m, setLIntegral_const]
          · rw [Set.indicator_of_notMem hV, zero_mul]
            have h0 : ∀ U, (S1 ×ˢ S2).indicator (fun z => ENNReal.ofReal (z.2 j ((partner p).symm j))) (U, V) = 0 := fun U => by
              simp [hV]
            simp [h0]
        simp_rw [hcol]
        rw [lintegral_mul_const _ (by measurability), lintegral_indicator hS2m]
        rw [lintegral_matMeas_row_coord p.2 j ((partner p).symm j)]
        have hprod_m : matMeas n S2 * matMeas n S1 = (Fintype.card (Profile n) : ℝ≥0∞)⁻¹ := by
          rw [mul_comm, ← Measure.prod_prod, ← (profToMats_measurePreserving n).measure_preimage (hS1m.prod hS2m).nullMeasurableSet,
            ← profCell_preimage p, profMeas_profCell p]
        rw [mul_assoc, hprod_m]
      · exact ((ENNReal.measurable_ofReal.comp ((measurable_pi_apply ((partner p).symm j)).comp
          ((measurable_pi_apply j).comp measurable_snd))).indicator (hS1m.prod hS2m)).aemeasurable
    simp_rw [hcoord]
    rw [← Finset.sum_mul, ← Finset.sum_mul]
    congr 2
    unfold totalManRanks
    rw [ENNReal.ofReal_sum_of_nonneg fun j _ => Nat.cast_nonneg _]
    refine Finset.sum_congr rfl fun j _ => by rw [ENNReal.ofReal_natCast]
  simp_rw [hcell]
  rw [← Finset.sum_mul, ← Finset.sum_mul]
  have hnn : ∀ p : Profile n, 0 ≤ totalManRanks p := fun p =>
    Finset.sum_nonneg fun j _ => Nat.cast_nonneg _
  rw [← ENNReal.ofReal_sum_of_nonneg (fun p _ => hnn p)]
  unfold avg
  rw [div_div, ENNReal.ofReal_div_of_pos (by positivity)]
  rw [ENNReal.ofReal_mul (Nat.cast_nonneg _), ENNReal.ofReal_natCast, ENNReal.ofReal_natCast,
    ENNReal.div_eq_inv_mul, ENNReal.mul_inv (Or.inl (Nat.cast_ne_zero.mpr (Fintype.card_pos (α := Profile n)).ne'))
      (Or.inl (ENNReal.natCast_ne_top _))]
  ring

-- Section 4: Simplex-sum lintegral identity and Gamma tail bound

private lemma lintegral_Ioc_sub_pow (m : ℕ) {t : ℝ} (ht : 0 ≤ t) :
    ∫⁻ y in Set.Ioc (0 : ℝ) t, ENNReal.ofReal ((t - y) ^ m) =
      ENNReal.ofReal (t ^ (m + 1) / ((m + 1 : ℕ) : ℝ)) := by
  have hint : IntervalIntegrable (fun y : ℝ => (t - y) ^ m) volume 0 t :=
    ((continuous_const.sub continuous_id).pow m).intervalIntegrable 0 t
  have h1 : ∫ y in (0 : ℝ)..t, (t - y) ^ m = t ^ (m + 1) / ((m + 1 : ℕ) : ℝ) := by
    rw [intervalIntegral.integral_comp_sub_left (fun u => u ^ m) t, sub_self, sub_zero, integral_pow]
    simp
  rw [← h1, intervalIntegral.integral_of_le ht]
  rw [ofReal_integral_eq_lintegral_ofReal (intervalIntegrable_iff_integrableOn_Ioc_of_le ht |>.mp hint)]
  filter_upwards [ae_restrict_mem measurableSet_Ioc] with y hy
  exact pow_nonneg (sub_nonneg.mpr hy.2) m

private lemma lintegral_simplex_sum : ∀ (m : ℕ) (f : ℝ → ℝ≥0∞), Measurable f →
    ∫⁻ x : Fin (m + 1) → ℝ,
      ({x : Fin (m + 1) → ℝ | ∀ i, 0 ≤ x i}.indicator (fun x => f (∑ i, x i)) x)
      ∂(Measure.pi fun _ : Fin (m + 1) => volume) =
    (Nat.factorial m : ℝ≥0∞)⁻¹ * ∫⁻ t in Set.Ici (0 : ℝ), f t * ENNReal.ofReal (t ^ m) := by
  intro m
  induction m with
  | zero =>
    intro f hf
    have hmp := measurePreserving_funUnique (volume : Measure ℝ) (Fin 1)
    have hind : ∀ x : Fin 1 → ℝ,
        ({x : Fin 1 → ℝ | ∀ i, 0 ≤ x i}.indicator (fun x => f (∑ i, x i)) x) =
        ((Set.Ici (0 : ℝ)).indicator (fun t => f t * ENNReal.ofReal (t ^ 0)))
          (MeasurableEquiv.funUnique (Fin 1) ℝ x) := by
      intro x
      by_cases hx : 0 ≤ x 0
      · have hmem : x ∈ {x : Fin 1 → ℝ | ∀ i, 0 ≤ x i} := fun i => by fin_cases i; exact hx
        rw [Set.indicator_of_mem hmem, Set.indicator_of_mem (show MeasurableEquiv.funUnique (Fin 1) ℝ x ∈ Set.Ici (0 : ℝ) from hx)]
        simp
      · have hnot : x ∉ {x : Fin 1 → ℝ | ∀ i, 0 ≤ x i} := fun h => hx (h 0)
        rw [Set.indicator_of_notMem hnot, Set.indicator_of_notMem (show MeasurableEquiv.funUnique (Fin 1) ℝ x ∉ Set.Ici (0 : ℝ) from hx)]
    simp_rw [hind]
    have hpi : (Measure.pi fun _ : Fin 1 => (volume : Measure ℝ)) =
        (@Measure.pi (Fin 1) (fun _ => ℝ) Unique.fintype _ fun _ => volume) := by
      congr 1
    change (∫⁻ x : Fin 1 → ℝ, (Set.Ici (0 : ℝ)).indicator (fun t => f t * ENNReal.ofReal (t ^ 0))
      (MeasurableEquiv.funUnique (Fin 1) ℝ x) ∂(Measure.pi fun _ : Fin 1 => volume)) = _
    rw [hpi, hmp.lintegral_comp_emb (MeasurableEquiv.funUnique (Fin 1) ℝ).measurableEmbedding,
      lintegral_indicator measurableSet_Ici]
    simp
  | succ m ih =>
    intro f hf
    have hmp := measurePreserving_piFinSuccAbove (fun _ : Fin (m + 2) => (volume : Measure ℝ)) (0 : Fin (m + 2))
    let P : Set (ℝ × (Fin (m + 1) → ℝ)) := Set.Ici (0 : ℝ) ×ˢ {v : Fin (m + 1) → ℝ | ∀ i, 0 ≤ v i}
    have hPm : MeasurableSet P := by
      have hset : {v : Fin (m + 1) → ℝ | ∀ i, 0 ≤ v i} =
          ⋂ i : Fin (m + 1), (fun v : Fin (m + 1) → ℝ => v i) ⁻¹' Set.Ici (0 : ℝ) := by
        ext v; simp
      exact measurableSet_Ici.prod (hset ▸ MeasurableSet.iInter fun i => measurableSet_Ici.preimage (measurable_pi_apply i))
    have hind : ∀ x : Fin (m + 2) → ℝ,
        ({x : Fin (m + 2) → ℝ | ∀ i, 0 ≤ x i}.indicator (fun x => f (∑ i, x i)) x) =
        (P.indicator (fun z => f (z.1 + ∑ i, z.2 i)))
          (MeasurableEquiv.piFinSuccAbove (fun _ : Fin (m + 2) => ℝ) 0 x) := by
      intro x
      have hmem_iff : x ∈ {x : Fin (m + 2) → ℝ | ∀ i, 0 ≤ x i} ↔
          MeasurableEquiv.piFinSuccAbove (fun _ : Fin (m + 2) => ℝ) 0 x ∈ P := by
        simp only [P, Set.mem_prod, Set.mem_Ici, Set.mem_ofPred_eq, MeasurableEquiv.piFinSuccAbove_apply]
        constructor
        · intro hx; exact ⟨hx 0, fun i => hx i.succ⟩
        · rintro ⟨h0, hrest⟩ i; exact Fin.cases h0 hrest i
      by_cases hx : x ∈ {x : Fin (m + 2) → ℝ | ∀ i, 0 ≤ x i}
      · rw [Set.indicator_of_mem hx, Set.indicator_of_mem (hmem_iff.mp hx)]
        simp [Fin.sum_univ_succ, Fin.tail]
      · rw [Set.indicator_of_notMem hx, Set.indicator_of_notMem (fun h => hx (hmem_iff.mpr h))]
    simp_rw [hind]
    rw [hmp.lintegral_comp_emb (MeasurableEquiv.piFinSuccAbove (fun _ : Fin (m + 2) => ℝ) 0).measurableEmbedding]
    have hmeas_sum : Measurable (fun z : ℝ × (Fin (m + 1) → ℝ) => f (z.1 + ∑ i, z.2 i)) :=
      hf.comp (measurable_fst.add (Finset.measurable_sum Finset.univ fun i _ =>
        (measurable_pi_apply i).comp measurable_snd))
    rw [lintegral_prod _ (hmeas_sum.indicator hPm).aemeasurable]
    have hinner : ∀ y : ℝ,
        ∫⁻ v : Fin (m + 1) → ℝ, P.indicator (fun z => f (z.1 + ∑ i, z.2 i)) (y, v)
          ∂(Measure.pi fun _ : Fin (m + 1) => volume) =
        (Set.Ici (0 : ℝ)).indicator
          (fun y => (Nat.factorial m : ℝ≥0∞)⁻¹ * ∫⁻ s in Set.Ici (0 : ℝ), f (y + s) * ENNReal.ofReal (s ^ m)) y := by
      intro y
      by_cases hy : y ∈ Set.Ici (0 : ℝ)
      · rw [Set.indicator_of_mem hy]
        have hslice : ∀ v : Fin (m + 1) → ℝ,
            P.indicator (fun z => f (z.1 + ∑ i, z.2 i)) (y, v) =
            {v : Fin (m + 1) → ℝ | ∀ i, 0 ≤ v i}.indicator (fun v => f (y + ∑ i, v i)) v := fun v => by
          by_cases hv : ∀ i, 0 ≤ v i <;> simp [P, Set.mem_Ici.mp hy, hv]
        simp_rw [hslice]
        exact ih (fun s => f (y + s)) (hf.comp (measurable_const.add measurable_id))
      · rw [Set.indicator_of_notMem hy]
        have h0 : ∀ v, P.indicator (fun z => f (z.1 + ∑ i, z.2 i)) (y, v) = 0 := fun v => by
          simp [P, hy]
        simp [h0]
    simp_rw [hinner]
    rw [lintegral_indicator measurableSet_Ici, lintegral_const_mul _]
    · have hshift : ∀ y : ℝ,
          ∫⁻ s in Set.Ici (0 : ℝ), f (y + s) * ENNReal.ofReal (s ^ m) =
          ∫⁻ t : ℝ, ({t : ℝ | y ≤ t}.indicator (fun t => f t * ENNReal.ofReal ((t - y) ^ m)) t) := by
        intro y
        rw [← lintegral_indicator measurableSet_Ici]
        have htr := lintegral_add_right_eq_self (μ := (volume : Measure ℝ))
          (fun t => ({t : ℝ | y ≤ t}.indicator (fun t => f t * ENNReal.ofReal ((t - y) ^ m)) t)) y
        rw [← htr]
        refine lintegral_congr fun s => ?_
        by_cases hs : s ∈ Set.Ici (0 : ℝ)
        · have hmem : s + y ∈ {t : ℝ | y ≤ t} := by simp only [Set.mem_ofPred_eq]; linarith [Set.mem_Ici.mp hs]
          rw [Set.indicator_of_mem hs, Set.indicator_of_mem hmem]
          simp [add_comm]
        · have hnot : s + y ∉ {t : ℝ | y ≤ t} := by simp only [Set.mem_ofPred_eq]; linarith [show ¬ (0 : ℝ) ≤ s from hs]
          rw [Set.indicator_of_notMem hs, Set.indicator_of_notMem hnot]
      simp_rw [hshift]
      let Q : Set (ℝ × ℝ) := {z : ℝ × ℝ | 0 ≤ z.1 ∧ z.1 ≤ z.2}
      have hQm : MeasurableSet Q :=
        (measurableSet_Ici.preimage measurable_fst).inter (measurableSet_le measurable_fst measurable_snd)
      have hswap : ∫⁻ y in Set.Ici (0 : ℝ),
            (∫⁻ t : ℝ, {t : ℝ | y ≤ t}.indicator (fun t => f t * ENNReal.ofReal ((t - y) ^ m)) t) =
          ∫⁻ t in Set.Ici (0 : ℝ), f t * ∫⁻ y in Set.Ioc (0 : ℝ) t, ENNReal.ofReal ((t - y) ^ m) := by
        rw [← lintegral_indicator measurableSet_Ici]
        have hlhs : ∀ y : ℝ,
            (Set.Ici (0 : ℝ)).indicator
              (fun y => ∫⁻ t : ℝ, {t : ℝ | y ≤ t}.indicator (fun t => f t * ENNReal.ofReal ((t - y) ^ m)) t) y =
            ∫⁻ t : ℝ, Q.indicator (fun z => f z.2 * ENNReal.ofReal ((z.2 - z.1) ^ m)) (y, t) := by
          intro y
          by_cases hy : y ∈ Set.Ici (0 : ℝ)
          · rw [Set.indicator_of_mem hy]
            refine lintegral_congr fun t => ?_
            by_cases hyt : y ≤ t <;> simp [Q, Set.mem_Ici.mp hy, hyt]
          · rw [Set.indicator_of_notMem hy]
            have h0 : ∀ t, Q.indicator (fun z => f z.2 * ENNReal.ofReal ((z.2 - z.1) ^ m)) (y, t) = 0 := fun t => by
              simp [Q, show ¬ (0 : ℝ) ≤ y from hy]
            simp [h0]
        simp_rw [hlhs]
        have hQmeas : Measurable (Q.indicator (fun z : ℝ × ℝ => f z.2 * ENNReal.ofReal ((z.2 - z.1) ^ m))) :=
          ((hf.comp measurable_snd).mul (ENNReal.measurable_ofReal.comp ((measurable_snd.sub measurable_fst).pow_const m))).indicator hQm
        rw [← lintegral_prod _ hQmeas.aemeasurable, lintegral_prod_symm _ hQmeas.aemeasurable]
        rw [← lintegral_indicator measurableSet_Ici]
        refine lintegral_congr fun t => ?_
        by_cases ht : t ∈ Set.Ici (0 : ℝ)
        · rw [Set.indicator_of_mem ht]
          have hslice : ∀ y : ℝ,
              Q.indicator (fun z => f z.2 * ENNReal.ofReal ((z.2 - z.1) ^ m)) (y, t) =
              f t * (Set.Icc (0 : ℝ) t).indicator (fun y => ENNReal.ofReal ((t - y) ^ m)) y := fun y => by
            by_cases hy : 0 ≤ y ∧ y ≤ t <;> simp [Q, hy]
          simp_rw [hslice]
          rw [lintegral_const_mul _ (by measurability), lintegral_indicator measurableSet_Icc]
          congr 1
          have hae : (Set.Icc (0 : ℝ) t : Set ℝ) =ᵐ[volume] Set.Ioc (0 : ℝ) t := Ioc_ae_eq_Icc.symm
          exact Measure.restrict_congr_set hae ▸ rfl
        · rw [Set.indicator_of_notMem ht]
          have h0 : ∀ y, Q.indicator (fun z => f z.2 * ENNReal.ofReal ((z.2 - z.1) ^ m)) (y, t) = 0 := fun y => by
            simp only [Set.indicator_apply, Q, Set.mem_ofPred_eq, ite_eq_right_iff]
            rintro ⟨h1, h2⟩; exact absurd (le_trans h1 h2) ht
          simp [h0]
      rw [hswap]
      have heval : ∀ t ∈ Set.Ici (0 : ℝ),
          f t * (∫⁻ y in Set.Ioc (0 : ℝ) t, ENNReal.ofReal ((t - y) ^ m)) =
          ((m + 1 : ℕ) : ℝ≥0∞)⁻¹ * (f t * ENNReal.ofReal (t ^ (m + 1))) := by
        intro t ht
        rw [lintegral_Ioc_sub_pow m ht, ENNReal.ofReal_div_of_pos (by positivity), ENNReal.ofReal_natCast,
          ENNReal.div_eq_inv_mul]
        ring
      rw [setLIntegral_congr_fun measurableSet_Ici heval, lintegral_const_mul _ (by measurability)]
      rw [← mul_assoc]
      congr 1
      rw [Nat.factorial_succ, Nat.cast_mul, ENNReal.mul_inv
        (Or.inl (Nat.cast_ne_zero.mpr (Nat.succ_ne_zero m)))
        (Or.inl (ENNReal.natCast_ne_top _)), mul_comm]
    · have hm_prod : Measurable (fun z : ℝ × ℝ => f (z.1 + z.2) * ENNReal.ofReal (z.2 ^ m)) :=
        (hf.comp (measurable_fst.add measurable_snd)).mul
          (ENNReal.measurable_ofReal.comp (measurable_snd.pow_const m))
      exact Measurable.lintegral_prod_right hm_prod

private lemma lintegral_pow_exp_mul (m : ℕ) {a : ℝ} (ha : 0 < a) :
    ∫⁻ t in Set.Ici (0 : ℝ), ENNReal.ofReal (t ^ m * Real.exp (-(a * t))) =
      ENNReal.ofReal ((Nat.factorial m : ℝ) / a ^ (m + 1)) := by
  have hIoi : ∫⁻ t in Set.Ici (0 : ℝ), ENNReal.ofReal (t ^ m * Real.exp (-(a * t))) =
      ∫⁻ t in Set.Ioi (0 : ℝ), ENNReal.ofReal (t ^ m * Real.exp (-(a * t))) := by
    rw [Measure.restrict_congr_set Ioi_ae_eq_Ici.symm]
  rw [hIoi]
  have hgam : ∫ x in Set.Ioi (0 : ℝ), Real.exp (-x) * x ^ ((m : ℝ)) = (Nat.factorial m : ℝ) := by
    have h1 := Real.Gamma_eq_integral (by positivity : (0 : ℝ) < (m : ℝ) + 1)
    rw [Real.Gamma_nat_eq_factorial m] at h1
    simpa [add_sub_cancel_right] using h1.symm
  have hconv : IntegrableOn (fun x : ℝ => Real.exp (-x) * x ^ (m : ℝ)) (Set.Ioi (0 : ℝ)) volume := by
    simpa [add_sub_cancel_right] using Real.GammaIntegral_convergent (by positivity : (0 : ℝ) < (m : ℝ) + 1)
  have hchange : ∫ t in Set.Ioi (0 : ℝ), (a * t) ^ m * Real.exp (-(a * t)) =
      a⁻¹ * (Nat.factorial m : ℝ) := by
    have h1 := integral_comp_mul_left_Ioi (fun u : ℝ => u ^ m * Real.exp (-u)) 0 ha
    rw [mul_zero] at h1
    have heq : ∫ u in Set.Ioi (0 : ℝ), u ^ m * Real.exp (-u) = (Nat.factorial m : ℝ) := by
      rw [← hgam]
      refine setIntegral_congr_fun measurableSet_Ioi fun u _ => ?_
      rw [Real.rpow_natCast, mul_comm]
    rw [h1, heq, smul_eq_mul]
  have hpow : ∀ t : ℝ, t ^ m * Real.exp (-(a * t)) = (a ^ m)⁻¹ * ((a * t) ^ m * Real.exp (-(a * t))) := by
    intro t
    rw [mul_pow]
    field_simp [ha.ne']
  have hint_a : IntegrableOn (fun t : ℝ => t ^ m * Real.exp (-(a * t))) (Set.Ioi (0 : ℝ)) volume := by
    have hcomp : IntegrableOn (fun t : ℝ => Real.exp (-(a * t)) * (a * t) ^ (m : ℝ)) (Set.Ioi (0 : ℝ)) volume := by
      have hconv_ind : Integrable ((Set.Ioi (0 : ℝ)).indicator (fun x : ℝ => Real.exp (-x) * x ^ (m : ℝ))) volume :=
        (integrable_indicator_iff measurableSet_Ioi).mpr hconv
      have hscaled := hconv_ind.comp_mul_left' ha.ne'
      have heq_ind : ∀ t : ℝ,
          ((Set.Ioi (0 : ℝ)).indicator (fun x : ℝ => Real.exp (-x) * x ^ (m : ℝ))) (a * t) =
          (Set.Ioi (0 : ℝ)).indicator (fun t : ℝ => Real.exp (-(a * t)) * (a * t) ^ (m : ℝ)) t := fun t => by
        by_cases ht : 0 < t
        · have hat : 0 < a * t := mul_pos ha ht
          simp [Set.mem_Ioi, ht, hat]
        · have hat : ¬ 0 < a * t := by rw [mul_pos_iff_of_pos_left ha]; exact ht
          simp [Set.mem_Ioi, ht, hat]
      exact (integrable_indicator_iff measurableSet_Ioi).mp (hscaled.congr (ae_of_all _ heq_ind))
    have hsm : IntegrableOn (fun t : ℝ => (a ^ m)⁻¹ * (Real.exp (-(a * t)) * (a * t) ^ (m : ℝ)))
        (Set.Ioi (0 : ℝ)) volume := hcomp.const_mul (a ^ m)⁻¹
    refine Integrable.congr hsm ?_
    filter_upwards with t
    rw [hpow t, Real.rpow_natCast, mul_comm (Real.exp (-(a * t)))]
  have hint_val : ∫ t in Set.Ioi (0 : ℝ), t ^ m * Real.exp (-(a * t)) = (Nat.factorial m : ℝ) / a ^ (m + 1) := by
    have h1 : ∫ t in Set.Ioi (0 : ℝ), t ^ m * Real.exp (-(a * t)) =
        (a ^ m)⁻¹ * ∫ t in Set.Ioi (0 : ℝ), (a * t) ^ m * Real.exp (-(a * t)) := by
      rw [← integral_const_mul]
      exact setIntegral_congr_fun measurableSet_Ioi fun t _ => hpow t
    rw [h1, hchange, pow_succ]
    field_simp [ha.ne']
  rw [← hint_val, ofReal_integral_eq_lintegral_ofReal hint_a]
  filter_upwards [ae_restrict_mem measurableSet_Ioi] with t ht
  exact mul_nonneg (pow_nonneg ht.le m) (Real.exp_nonneg _)

private lemma gamma_tail_bound (m : ℕ) {A lam : ℝ} (hA : 0 ≤ A) (hlam0 : 0 < lam) (hlam1 : lam < 1) :
    (Nat.factorial m : ℝ≥0∞)⁻¹ * ∫⁻ t in Set.Ici A, ENNReal.ofReal (t ^ m * Real.exp (-t)) ≤
      ENNReal.ofReal (Real.exp (-(lam * A)) / (1 - lam) ^ (m + 1)) := by
  have h1ml_pos : 0 < 1 - lam := by linarith
  have hpt : ∀ t ∈ Set.Ici A,
      ENNReal.ofReal (t ^ m * Real.exp (-t)) ≤
      ENNReal.ofReal (Real.exp (-(lam * A))) * ENNReal.ofReal (t ^ m * Real.exp (-((1 - lam) * t))) := by
    intro t ht
    rw [← ENNReal.ofReal_mul (Real.exp_nonneg _)]
    apply ENNReal.ofReal_le_ofReal
    have ht0 : 0 ≤ t := le_trans hA ht
    have hexp : Real.exp (-t) ≤ Real.exp (-(lam * A)) * Real.exp (-((1 - lam) * t)) := by
      rw [← Real.exp_add]
      apply Real.exp_le_exp.mpr
      have h1 : lam * A ≤ lam * t := mul_le_mul_of_nonneg_left ht hlam0.le
      linarith
    have hmul := mul_le_mul_of_nonneg_left hexp (pow_nonneg ht0 m)
    linarith
  calc (Nat.factorial m : ℝ≥0∞)⁻¹ * ∫⁻ t in Set.Ici A, ENNReal.ofReal (t ^ m * Real.exp (-t))
      ≤ (Nat.factorial m : ℝ≥0∞)⁻¹ *
          ∫⁻ t in Set.Ici A, ENNReal.ofReal (Real.exp (-(lam * A))) *
            ENNReal.ofReal (t ^ m * Real.exp (-((1 - lam) * t))) := by
        exact mul_le_mul_of_nonneg_left (setLIntegral_mono' measurableSet_Ici hpt) bot_le
    _ ≤ (Nat.factorial m : ℝ≥0∞)⁻¹ *
          ∫⁻ t in Set.Ici (0 : ℝ), ENNReal.ofReal (Real.exp (-(lam * A))) *
            ENNReal.ofReal (t ^ m * Real.exp (-((1 - lam) * t))) := by
        gcongr
    _ = (Nat.factorial m : ℝ≥0∞)⁻¹ * (ENNReal.ofReal (Real.exp (-(lam * A))) *
          ENNReal.ofReal ((Nat.factorial m : ℝ) / (1 - lam) ^ (m + 1))) := by
        rw [lintegral_const_mul _ (by measurability), lintegral_pow_exp_mul m h1ml_pos]
    _ = ENNReal.ofReal (Real.exp (-(lam * A)) / (1 - lam) ^ (m + 1)) := by
        rw [← ENNReal.ofReal_mul (Real.exp_nonneg _)]
        have hfac_pos : (0 : ℝ) < (Nat.factorial m : ℝ) := by exact_mod_cast Nat.factorial_pos m
        have hfac_eq : (Nat.factorial m : ℝ≥0∞)⁻¹ = ENNReal.ofReal ((Nat.factorial m : ℝ)⁻¹) := by
          rw [ENNReal.ofReal_inv_of_pos hfac_pos, ENNReal.ofReal_natCast]
        rw [hfac_eq, ← ENNReal.ofReal_mul (inv_nonneg.mpr hfac_pos.le)]
        congr 1
        field_simp [hfac_pos.ne', h1ml_pos.ne']

-- Section 5: Pittel stability bound and completion of H3

private lemma lintegral_cubeMeas_prod (n : ℕ) (g : ℝ → ℝ≥0∞) (hg : Measurable g) :
    ∫⁻ y : Fin n → ℝ, ∏ k : Fin n, g (y k) ∂(cubeMeas n) = (∫⁻ t : ℝ, g t ∂unitMeas) ^ n := by
  have : IsProbabilityMeasure unitMeas := unitMeas_isProb
  induction n with
  | zero =>
    have : IsProbabilityMeasure (cubeMeas 0) := cubeMeas_isProb 0
    simp
  | succ m ih =>
    have hmp := measurePreserving_piFinSuccAbove (fun _ : Fin (m + 1) => unitMeas) (0 : Fin (m + 1))
    have hrew : ∀ y : Fin (m + 1) → ℝ,
        ∏ k : Fin (m + 1), g (y k) =
        (fun z : ℝ × (Fin m → ℝ) => g z.1 * ∏ k : Fin m, g (z.2 k))
          (MeasurableEquiv.piFinSuccAbove (fun _ : Fin (m + 1) => ℝ) 0 y) := fun y => by
      simp [Fin.prod_univ_succ, Fin.tail]
    unfold cubeMeas
    rw [lintegral_congr hrew]
    rw [hmp.lintegral_comp_emb (MeasurableEquiv.piFinSuccAbove (fun _ : Fin (m + 1) => ℝ) 0).measurableEmbedding
      (f := fun z : ℝ × (Fin m → ℝ) => g z.1 * ∏ k : Fin m, g (z.2 k))]
    rw [lintegral_prod _ (by measurability)]
    have hinner : ∀ t : ℝ,
        ∫⁻ rest : Fin m → ℝ, g t * ∏ k : Fin m, g (rest k) ∂(Measure.pi fun _ : Fin m => unitMeas) =
        g t * (∫⁻ s : ℝ, g s ∂unitMeas) ^ m := by
      intro t
      rw [lintegral_const_mul _ (by measurability)]
      exact congrArg (g t * ·) ih
    simp_rw [hinner]
    rw [lintegral_mul_const _ hg, pow_succ']

private lemma lintegral_unitMeas_exp_neg {X : ℝ} (hX : 0 < X) :
    ∫⁻ t : ℝ, ENNReal.ofReal (Real.exp (-(X * t))) ∂unitMeas =
      ENNReal.ofReal ((1 - Real.exp (-X)) / X) := by
  unfold unitMeas
  have h1 : ∫ t in (0 : ℝ)..1, Real.exp (-(X * t)) = (1 - Real.exp (-X)) / X := by
    have hderiv : ∀ t ∈ Set.uIcc (0 : ℝ) 1,
        HasDerivAt (fun u : ℝ => -(Real.exp (-(X * u)) / X)) (Real.exp (-(X * t))) t := by
      intro t _
      have hd1 : HasDerivAt (fun u : ℝ => -(X * u)) (-X) t := by
        have h := (hasDerivAt_id t).const_mul (-X)
        simpa [neg_mul] using h
      have hd2 : HasDerivAt (fun u : ℝ => Real.exp (-(X * u))) (Real.exp (-(X * t)) * (-X)) t :=
        hd1.exp
      have hd3 : HasDerivAt (fun u : ℝ => -(Real.exp (-(X * u)) / X))
          (-(Real.exp (-(X * t)) * (-X) / X)) t := (hd2.div_const X).neg
      convert hd3 using 1
      field_simp [hX.ne']
    have hint : IntervalIntegrable (fun t : ℝ => Real.exp (-(X * t))) volume 0 1 :=
      (Real.continuous_exp.comp (continuous_const.mul continuous_id |>.neg)).intervalIntegrable 0 1
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv hint]
    simp only [mul_one, mul_zero, neg_zero, Real.exp_zero]
    ring
  rw [← h1, intervalIntegral.integral_of_le (zero_le_one : (0 : ℝ) ≤ 1)]
  have hint : IntegrableOn (fun t : ℝ => Real.exp (-(X * t))) (Set.Ioc (0 : ℝ) 1) volume :=
    ((Real.continuous_exp.comp (continuous_const.mul continuous_id |>.neg)).intervalIntegrable 0 1 |>
      (intervalIntegrable_iff_integrableOn_Ioc_of_le (zero_le_one : (0 : ℝ) ≤ 1)).mp)
  rw [ofReal_integral_eq_lintegral_ofReal hint (ae_of_all _ fun t => Real.exp_nonneg _),
    Measure.restrict_congr_set Ioo_ae_eq_Ioc]

private lemma cubeMeas_le_pi_volume : ∀ n : ℕ,
    cubeMeas n ≤ Measure.pi (fun _ : Fin n => (volume : Measure ℝ)) := by
  have : IsProbabilityMeasure unitMeas := unitMeas_isProb
  intro n
  induction n with
  | zero =>
    refine Measure.le_intro fun s _ _ => ?_
    have h1 : ∀ t : Set (Fin 0 → ℝ), cubeMeas 0 t = Measure.pi (fun _ : Fin 0 => (volume : Measure ℝ)) t := by
      intro t
      by_cases ht : (Fin.elim0 : Fin 0 → ℝ) ∈ t
      · have htop : t = Set.univ := by
          ext f; simp only [Set.mem_univ, iff_true]
          have : f = Fin.elim0 := funext fun i => Fin.elim0 i
          rwa [this]
        rw [htop]
        have : IsProbabilityMeasure (cubeMeas 0) := cubeMeas_isProb 0
        rw [measure_univ]
        have hvol0 : (Measure.pi fun _ : Fin 0 => (volume : Measure ℝ)) Set.univ = 1 := by
          have : (Set.univ : Set (Fin 0 → ℝ)) = Set.univ.pi (fun _ => Set.univ) := by ext; simp
          rw [this, Measure.pi_pi]; simp
        rw [hvol0]
      · have hemp : t = ∅ := by
          ext f; simp only [Set.mem_empty_iff_false, iff_false]
          have : f = Fin.elim0 := funext fun i => Fin.elim0 i
          rwa [this]
        rw [hemp, measure_empty, measure_empty]
    rw [h1 s]
  | succ m ih =>
    refine Measure.le_intro fun s hs _ => ?_
    have hmp1 := measurePreserving_piFinSuccAbove (fun _ : Fin (m + 1) => unitMeas) (0 : Fin (m + 1))
    have hmp2 := measurePreserving_piFinSuccAbove (fun _ : Fin (m + 1) => (volume : Measure ℝ)) (0 : Fin (m + 1))
    let e := MeasurableEquiv.piFinSuccAbove (fun _ : Fin (m + 1) => ℝ) 0
    have hpre : s = e ⁻¹' (e.symm ⁻¹' s) := by ext x; simp
    have hms : MeasurableSet (e.symm ⁻¹' s) := hs.preimage e.symm.measurable
    unfold cubeMeas
    rw [hpre, hmp1.measure_preimage hms.nullMeasurableSet, hmp2.measure_preimage hms.nullMeasurableSet]
    exact Measure.prod_mono Measure.restrict_le_self ih (e.symm ⁻¹' s)

private lemma cubeMeas_le_volume_pi (n : ℕ) :
    cubeMeas n ≤ (Measure.pi (fun _ : Fin n => (volume : Measure ℝ))).restrict
      {x : Fin n → ℝ | ∀ i, 0 ≤ x i} := by
  have : IsProbabilityMeasure unitMeas := unitMeas_isProb
  have : IsProbabilityMeasure (cubeMeas n) := cubeMeas_isProb n
  refine Measure.le_intro fun s hs _ => ?_
  have hcompl : cubeMeas n ((Set.univ.pi (fun _ : Fin n => Set.Ioo (0 : ℝ) 1))ᶜ) = 0 := by
    rw [measure_compl (MeasurableSet.univ_pi fun _ => measurableSet_Ioo) (measure_ne_top _ _),
      measure_univ]
    unfold cubeMeas
    rw [Measure.pi_pi]
    have h1 : unitMeas (Set.Ioo (0 : ℝ) 1) = 1 := by
      simp [unitMeas, Measure.restrict_apply measurableSet_Ioo, Real.volume_Ioo]
    simp [h1]
  have hbox : cubeMeas n s ≤ cubeMeas n (s ∩ Set.univ.pi (fun _ => Set.Ioo (0 : ℝ) 1)) := by
    have hcov : s ⊆ (s ∩ Set.univ.pi (fun _ => Set.Ioo (0 : ℝ) 1)) ∪
        (Set.univ.pi (fun _ : Fin n => Set.Ioo (0 : ℝ) 1))ᶜ := fun x hx => by
      by_cases h : x ∈ Set.univ.pi (fun _ : Fin n => Set.Ioo (0 : ℝ) 1)
      · exact Or.inl ⟨hx, h⟩
      · exact Or.inr h
    calc cubeMeas n s
        ≤ cubeMeas n (s ∩ Set.univ.pi (fun _ => Set.Ioo (0 : ℝ) 1)) +
            cubeMeas n ((Set.univ.pi (fun _ : Fin n => Set.Ioo (0 : ℝ) 1))ᶜ) :=
          (measure_mono hcov).trans (measure_union_le _ _)
      _ = cubeMeas n (s ∩ Set.univ.pi (fun _ => Set.Ioo (0 : ℝ) 1)) := by rw [hcompl, add_zero]
  have hsub : s ∩ Set.univ.pi (fun _ => Set.Ioo (0 : ℝ) 1) ⊆ s ∩ {x : Fin n → ℝ | ∀ i, 0 ≤ x i} :=
    fun x ⟨hx1, hx2⟩ => ⟨hx1, fun i => (hx2 i (Set.mem_univ i)).1.le⟩
  rw [Measure.restrict_apply hs]
  exact hbox.trans ((cubeMeas_le_pi_volume n _).trans (measure_mono hsub))

private lemma sum_offdiag_add_diag {n : ℕ} (f : Fin n → Fin n → ℝ) :
    (∑ p ∈ Finset.univ.filter (fun p : Fin n × Fin n => p.1 ≠ p.2), f p.1 p.2) +
    ∑ i : Fin n, f i i = ∑ p : Fin n × Fin n, f p.1 p.2 := by
  have hdisj : Disjoint (Finset.univ.filter fun p : Fin n × Fin n => p.1 ≠ p.2)
      (Finset.univ.filter fun p : Fin n × Fin n => p.1 = p.2) :=
    Finset.disjoint_filter.mpr fun _ _ h1 h2 => h1 h2
  have hun : (Finset.univ.filter fun p : Fin n × Fin n => p.1 ≠ p.2) ∪
      (Finset.univ.filter fun p : Fin n × Fin n => p.1 = p.2) = Finset.univ := by
    ext p; by_cases h : p.1 = p.2 <;> simp [h]
  have hdiag : ∑ p ∈ Finset.univ.filter (fun p : Fin n × Fin n => p.1 = p.2), f p.1 p.2 =
      ∑ i : Fin n, f i i := by
    refine Finset.sum_bij (fun p _ => p.1) ?_ ?_ ?_ ?_
    · intro _ _; exact Finset.mem_univ _
    · intro ⟨a₁, b₁⟩ h1 ⟨a₂, b₂⟩ h2 ha
      have hb1 : a₁ = b₁ := (Finset.mem_filter.mp h1).2
      have hb2 : a₂ = b₂ := (Finset.mem_filter.mp h2).2
      exact Prod.ext ha (hb1.symm.trans (ha.trans hb2))
    · intro i _; exact ⟨(i, i), Finset.mem_filter.mpr ⟨Finset.mem_univ _, rfl⟩, rfl⟩
    · intro ⟨a, b⟩ h; have hab : a = b := (Finset.mem_filter.mp h).2; simp [hab]
  rw [← hdiag, ← Finset.sum_union hdisj, hun]

private def stabSet {n : ℕ} (m : Matching n) : Set (ProfSpace n) :=
  {ω | (∀ i j, ω (i, j) ∈ Set.Ioo (0 : ℝ) 1 ×ˢ Set.Ioo (0 : ℝ) 1) ∧
       (∀ i j, ¬ ((ω (i, j)).1 < (ω (i, m i)).1 ∧ (ω (i, j)).2 < (ω (m.symm j, j)).2))}

private lemma profCell_subset_stabSet {n : ℕ} (p : Profile n) :
    profCell p ⊆ stabSet (partner p) := by
  intro ω hω
  have hstab : stable p (partner p) := (gsRun_proposerOptimal p).1.1
  refine ⟨fun i j => ⟨(hω.1 i).1 j, (hω.2 j).1 i⟩, fun i j ⟨h1, h2⟩ => ?_⟩
  apply hstab i j
  constructor
  · by_contra hle
    push Not at hle
    rcases eq_or_lt_of_le hle with heq | hlt
    · have : partner p i = j := (p.1 i).injective heq
      subst this; exact lt_irrefl _ h1
    · exact lt_asymm h1 ((hω.1 i).2 _ _ hlt)
  · by_contra hle
    push Not at hle
    rcases eq_or_lt_of_le hle with heq | hlt
    · have : (partner p).symm j = i := (p.2 j).injective heq
      subst this; exact lt_irrefl _ h2
    · exact lt_asymm h2 ((hω.2 j).2 _ _ hlt)

private lemma pittel_stability_bound {n : ℕ} (m : Matching n)
    (Q : Set ((Fin n → ℝ) × (Fin n → ℝ))) (hQ : MeasurableSet Q) :
    profMeas n (stabSet m ∩ {ω : ProfSpace n | (fun i => (ω (i, m i)).1, fun i => (ω (i, m i)).2) ∈ Q}) ≤
      ∫⁻ z : (Fin n → ℝ) × (Fin n → ℝ),
        (Q ∩ (Set.univ.pi fun _ : Fin n => Set.Ioo (0 : ℝ) 1) ×ˢ
              (Set.univ.pi fun _ : Fin n => Set.Ioo (0 : ℝ) 1)).indicator
          (fun z => ENNReal.ofReal (∏ p ∈ Finset.univ.filter (fun p : Fin n × Fin n => p.1 ≠ p.2),
            (1 - z.1 p.1 * z.2 p.2))) z ∂((cubeMeas n).prod (cubeMeas n)) := by
  have : IsProbabilityMeasure unitMeas := unitMeas_isProb
  have : IsProbabilityMeasure (cubeMeas n) := cubeMeas_isProb n
  let pairM : Measure (ℝ × ℝ) := unitMeas.prod unitMeas
  have : IsProbabilityMeasure pairM := by unfold pairM; infer_instance
  let permIdx : Fin n × Fin n ≃ Fin n × Fin n := Equiv.prodCongr (Equiv.refl (Fin n)) m.symm
  let e1 := MeasurableEquiv.piCongrLeft (fun _ : Fin n × Fin n => ℝ × ℝ) permIdx
  let e2 := MeasurableEquiv.piEquivPiSubtypeProd (fun _ : Fin n × Fin n => ℝ × ℝ)
    (fun p : Fin n × Fin n => p.1 = p.2)
  let diagEquiv : {p : Fin n × Fin n // p.1 = p.2} ≃ Fin n :=
    { toFun := fun p => p.1.1
      invFun := fun i => ⟨(i, i), rfl⟩
      left_inv := fun ⟨⟨i, j⟩, h⟩ => by dsimp only at h; subst h; rfl
      right_inv := fun _ => rfl }
  let e3d := (MeasurableEquiv.piCongrLeft (fun _ : Fin n => ℝ × ℝ) diagEquiv).trans
    (MeasurableEquiv.arrowProdEquivProdArrow ℝ ℝ (Fin n))
  let e3 := MeasurableEquiv.prodCongr e3d
    (MeasurableEquiv.refl ({p : Fin n × Fin n // ¬ (p.1 = p.2)} → ℝ × ℝ))
  let e := (e1.trans e2).trans e3
  have hmp1 := measurePreserving_piCongrLeft (fun _ : Fin n × Fin n => pairM) permIdx
  have hmp2 := measurePreserving_piEquivPiSubtypeProd (fun _ : Fin n × Fin n => pairM)
    (fun p : Fin n × Fin n => p.1 = p.2)
  have hmp3d := (measurePreserving_arrowProdEquivProdArrow ℝ ℝ (Fin n) (fun _ => unitMeas) (fun _ => unitMeas)).comp
    (measurePreserving_piCongrLeft (fun _ : Fin n => pairM) diagEquiv)
  have hmp3 := hmp3d.prod (MeasurePreserving.id (Measure.pi fun _ : {p : Fin n × Fin n // ¬ (p.1 = p.2)} => pairM))
  have hmp : MeasurePreserving e (profMeas n)
      (((cubeMeas n).prod (cubeMeas n)).prod
        (Measure.pi fun _ : {p : Fin n × Fin n // ¬ (p.1 = p.2)} => pairM)) :=
    hmp3.comp (hmp2.comp hmp1)
  have he_fst : ∀ ω : ProfSpace n, (e ω).1 = (fun i => (ω (i, m i)).1, fun i => (ω (i, m i)).2) := by
    intro ω
    ext i
    · change (e1 ω (i, i)).1 = (ω (i, m i)).1
      rw [piCongrLeft_const_apply]; rfl
    · change (e1 ω (i, i)).2 = (ω (i, m i)).2
      rw [piCongrLeft_const_apply]; rfl
  have he_snd : ∀ (ω : ProfSpace n) (p : {p : Fin n × Fin n // ¬ (p.1 = p.2)}),
      (e ω).2 p = ω (p.1.1, m p.1.2) := by
    intro ω p
    change e1 ω p.1 = ω (p.1.1, m p.1.2)
    rw [piCongrLeft_const_apply]; rfl
  let Qbox : Set ((Fin n → ℝ) × (Fin n → ℝ)) :=
    Q ∩ (Set.univ.pi fun _ : Fin n => Set.Ioo (0 : ℝ) 1) ×ˢ
        (Set.univ.pi fun _ : Fin n => Set.Ioo (0 : ℝ) 1)
  have hQbox_m : MeasurableSet Qbox :=
    hQ.inter ((MeasurableSet.univ_pi fun _ => measurableSet_Ioo).prod
      (MeasurableSet.univ_pi fun _ => measurableSet_Ioo))
  let R : Set (((Fin n → ℝ) × (Fin n → ℝ)) × ({p : Fin n × Fin n // ¬ (p.1 = p.2)} → ℝ × ℝ)) :=
    {w | w.1 ∈ Qbox ∧ ∀ p : {p : Fin n × Fin n // ¬ (p.1 = p.2)},
      ¬ ((w.2 p).1 < w.1.1 p.1.1 ∧ (w.2 p).2 < w.1.2 p.1.2)}
  have hRm : MeasurableSet R := by
    have h1 : MeasurableSet {w : ((Fin n → ℝ) × (Fin n → ℝ)) × ({p : Fin n × Fin n // ¬ (p.1 = p.2)} → ℝ × ℝ) |
        w.1 ∈ Qbox} := hQbox_m.preimage measurable_fst
    have h2 : MeasurableSet {w : ((Fin n → ℝ) × (Fin n → ℝ)) × ({p : Fin n × Fin n // ¬ (p.1 = p.2)} → ℝ × ℝ) |
        ∀ p : {p : Fin n × Fin n // ¬ (p.1 = p.2)}, ¬ ((w.2 p).1 < w.1.1 p.1.1 ∧ (w.2 p).2 < w.1.2 p.1.2)} := by
      have : {w : ((Fin n → ℝ) × (Fin n → ℝ)) × ({p : Fin n × Fin n // ¬ (p.1 = p.2)} → ℝ × ℝ) |
          ∀ p, ¬ ((w.2 p).1 < w.1.1 p.1.1 ∧ (w.2 p).2 < w.1.2 p.1.2)} =
          ⋂ p : {p : Fin n × Fin n // ¬ (p.1 = p.2)},
            ({w | (w.2 p).1 < w.1.1 p.1.1} ∩ {w | (w.2 p).2 < w.1.2 p.1.2})ᶜ := by
        ext w; simp
      rw [this]
      exact MeasurableSet.iInter fun p =>
        ((measurableSet_lt (measurable_fst.comp ((measurable_pi_apply p).comp measurable_snd))
            ((measurable_pi_apply p.1.1).comp (measurable_fst.comp measurable_fst))).inter
         (measurableSet_lt (measurable_snd.comp ((measurable_pi_apply p).comp measurable_snd))
            ((measurable_pi_apply p.1.2).comp (measurable_snd.comp measurable_fst)))).compl
    exact h1.inter h2
  have hsub : stabSet m ∩ {ω : ProfSpace n | (fun i => (ω (i, m i)).1, fun i => (ω (i, m i)).2) ∈ Q} ⊆ e ⁻¹' R := by
    intro ω ⟨⟨hbox, hstab⟩, hQω⟩
    refine ⟨?_, fun p => ?_⟩
    · rw [he_fst]
      exact ⟨hQω, fun i _ => (hbox i (m i)).1, fun i _ => (hbox i (m i)).2⟩
    · rw [he_snd, he_fst]
      have h := hstab p.1.1 (m p.1.2)
      simpa using h
  calc profMeas n (stabSet m ∩ {ω : ProfSpace n | (fun i => (ω (i, m i)).1, fun i => (ω (i, m i)).2) ∈ Q})
      ≤ profMeas n (e ⁻¹' R) := measure_mono hsub
    _ = (((cubeMeas n).prod (cubeMeas n)).prod
          (Measure.pi fun _ : {p : Fin n × Fin n // ¬ (p.1 = p.2)} => pairM)) R :=
        hmp.measure_preimage hRm.nullMeasurableSet
    _ = ∫⁻ z : (Fin n → ℝ) × (Fin n → ℝ),
          Qbox.indicator
            (fun z => ENNReal.ofReal (∏ p ∈ Finset.univ.filter (fun p : Fin n × Fin n => p.1 ≠ p.2),
              (1 - z.1 p.1 * z.2 p.2))) z ∂((cubeMeas n).prod (cubeMeas n)) := by
        rw [Measure.prod_apply hRm]
        refine lintegral_congr fun z => ?_
        by_cases hz : z ∈ Qbox
        · rw [Set.indicator_of_mem hz]
          have hpre : Prod.mk z ⁻¹' R = Set.univ.pi fun p : {p : Fin n × Fin n // ¬ (p.1 = p.2)} =>
              {ab : ℝ × ℝ | ¬ (ab.1 < z.1 p.1.1 ∧ ab.2 < z.2 p.1.2)} := by
            ext o; simp [R, hz]
          rw [hpre, Measure.pi_pi]
          have hfactor : ∀ p : {p : Fin n × Fin n // ¬ (p.1 = p.2)},
              pairM {ab : ℝ × ℝ | ¬ (ab.1 < z.1 p.1.1 ∧ ab.2 < z.2 p.1.2)} =
                ENNReal.ofReal (1 - z.1 p.1.1 * z.2 p.1.2) := fun p =>
            pairMeas_not_block (hz.2.1 p.1.1 (Set.mem_univ _)).1.le (hz.2.1 p.1.1 (Set.mem_univ _)).2.le
              (hz.2.2 p.1.2 (Set.mem_univ _)).1.le (hz.2.2 p.1.2 (Set.mem_univ _)).2.le
          simp_rw [hfactor]
          rw [← ENNReal.ofReal_prod_of_nonneg fun p _ => by
            have hx := hz.2.1 p.1.1 (Set.mem_univ _)
            have hy := hz.2.2 p.1.2 (Set.mem_univ _)
            nlinarith [hx.1, hx.2, hy.1, hy.2]]
          congr 1
          exact (Finset.prod_subtype (Finset.univ.filter fun p : Fin n × Fin n => p.1 ≠ p.2)
            (fun p => by simp) (fun p => 1 - z.1 p.1 * z.2 p.2)).symm
        · rw [Set.indicator_of_notMem hz]
          have hpre : Prod.mk z ⁻¹' R = ∅ := by ext o; simp [R, hz]
          rw [hpre, measure_empty]

private lemma profMeas_matchedX_le {n : ℕ} (hn : 2 ≤ n) {B : ℝ} (_hB : 0 < B) :
    profMeas n {ω : ProfSpace n | matchedX ω ≤ B} ≤
      ENNReal.ofReal ((n : ℝ) * B * Real.exp B * Real.exp (-(((n - 1 : ℕ) : ℝ) * Real.exp (-B)))) := by
  have : IsProbabilityMeasure unitMeas := unitMeas_isProb
  have : IsProbabilityMeasure (cubeMeas n) := cubeMeas_isProb n
  have : IsProbabilityMeasure (profMeas n) := profMeas_isProb n
  let Q : Set ((Fin n → ℝ) × (Fin n → ℝ)) := {z | ∑ i : Fin n, z.1 i ≤ B}
  have hQ : MeasurableSet Q :=
    measurableSet_le (Finset.measurable_sum Finset.univ fun i _ =>
      (measurable_pi_apply i).comp measurable_fst) measurable_const
  have hcov : {ω : ProfSpace n | matchedX ω ≤ B} ⊆
      (⋃ m : Matching n, stabSet m ∩ {ω | (fun i => (ω (i, m i)).1, fun i => (ω (i, m i)).2) ∈ Q}) ∪
      (⋃ p : Profile n, profCell p)ᶜ := by
    intro ω hω
    by_cases hcell : ω ∈ ⋃ p : Profile n, profCell p
    · rcases Set.mem_iUnion.mp hcell with ⟨p, hp⟩
      left
      refine Set.mem_iUnion.mpr ⟨partner p, profCell_subset_stabSet p hp, ?_⟩
      change ∑ i : Fin n, (ω (i, partner p i)).1 ≤ B
      rwa [← matchedX_on_profCell hp]
    · exact Or.inr hcell
  have hcompl : profMeas n ((⋃ p : Profile n, profCell p)ᶜ) = 0 := by
    rw [measure_compl (MeasurableSet.iUnion profCell_measurable) (measure_ne_top _ _),
      measure_univ, profMeas_iUnion_profCell n, tsub_self]
  have hunion : profMeas n {ω : ProfSpace n | matchedX ω ≤ B} ≤
      (Nat.factorial n : ℝ≥0∞) *
        ∫⁻ z : (Fin n → ℝ) × (Fin n → ℝ),
          (Q ∩ (Set.univ.pi fun _ : Fin n => Set.Ioo (0 : ℝ) 1) ×ˢ
                (Set.univ.pi fun _ : Fin n => Set.Ioo (0 : ℝ) 1)).indicator
            (fun z => ENNReal.ofReal (∏ p ∈ Finset.univ.filter (fun p : Fin n × Fin n => p.1 ≠ p.2),
              (1 - z.1 p.1 * z.2 p.2))) z ∂((cubeMeas n).prod (cubeMeas n)) := by
    calc profMeas n {ω : ProfSpace n | matchedX ω ≤ B}
        ≤ profMeas n (⋃ m : Matching n, stabSet m ∩ {ω | (fun i => (ω (i, m i)).1, fun i => (ω (i, m i)).2) ∈ Q}) +
            profMeas n ((⋃ p : Profile n, profCell p)ᶜ) :=
          (measure_mono hcov).trans (measure_union_le _ _)
      _ = profMeas n (⋃ m : Matching n, stabSet m ∩ {ω | (fun i => (ω (i, m i)).1, fun i => (ω (i, m i)).2) ∈ Q}) := by
          rw [hcompl, add_zero]
      _ ≤ ∑ m : Matching n, profMeas n (stabSet m ∩ {ω | (fun i => (ω (i, m i)).1, fun i => (ω (i, m i)).2) ∈ Q}) :=
          (measure_iUnion_le _).trans_eq (tsum_fintype _)
      _ ≤ ∑ _m : Matching n, ∫⁻ z : (Fin n → ℝ) × (Fin n → ℝ),
            (Q ∩ (Set.univ.pi fun _ : Fin n => Set.Ioo (0 : ℝ) 1) ×ˢ
                  (Set.univ.pi fun _ : Fin n => Set.Ioo (0 : ℝ) 1)).indicator
              (fun z => ENNReal.ofReal (∏ p ∈ Finset.univ.filter (fun p : Fin n × Fin n => p.1 ≠ p.2),
                (1 - z.1 p.1 * z.2 p.2))) z ∂((cubeMeas n).prod (cubeMeas n)) :=
          Finset.sum_le_sum fun m _ => pittel_stability_bound m Q hQ
      _ = _ := by rw [Finset.sum_const, Finset.card_univ, Fintype.card_perm, Fintype.card_fin, nsmul_eq_mul]
  -- Pointwise bound on the off-diagonal product: ∏_{i ≠ k} (1 - x_i y_k) ≤ exp(X) * ∏_k exp(-X y_k)
  let box1 : Set (Fin n → ℝ) := Set.univ.pi fun _ : Fin n => Set.Ioo (0 : ℝ) 1
  have hbox1_m : MeasurableSet box1 := MeasurableSet.univ_pi fun _ => measurableSet_Ioo
  have hQbox_m : MeasurableSet (Q ∩ box1 ×ˢ box1) := hQ.inter (hbox1_m.prod hbox1_m)
  have hpt : ∀ z : (Fin n → ℝ) × (Fin n → ℝ),
      (Q ∩ box1 ×ˢ box1).indicator
        (fun z => ENNReal.ofReal (∏ p ∈ Finset.univ.filter (fun p : Fin n × Fin n => p.1 ≠ p.2),
          (1 - z.1 p.1 * z.2 p.2))) z ≤
      ({x : Fin n → ℝ | (∀ i, 0 < x i) ∧ ∑ i, x i ≤ B}.indicator
        (fun x => ENNReal.ofReal (Real.exp (∑ i, x i))) z.1) *
        (∏ k : Fin n, ENNReal.ofReal (Real.exp (-((∑ i, z.1 i) * z.2 k)))) := by
    intro ⟨x, y⟩
    by_cases hmem : (x, y) ∈ Q ∩ box1 ×ˢ box1
    · rw [Set.indicator_of_mem hmem]
      have hxpos : ∀ i : Fin n, 0 < x i := fun i => (hmem.2.1 i (Set.mem_univ i)).1
      have hxle1 : ∀ i : Fin n, x i ≤ 1 := fun i => (hmem.2.1 i (Set.mem_univ i)).2.le
      have hypos : ∀ k : Fin n, 0 < y k := fun k => (hmem.2.2 k (Set.mem_univ k)).1
      have hyle1 : ∀ k : Fin n, y k ≤ 1 := fun k => (hmem.2.2 k (Set.mem_univ k)).2.le
      have hxmem : x ∈ {x : Fin n → ℝ | (∀ i, 0 < x i) ∧ ∑ i, x i ≤ B} := ⟨hxpos, hmem.1⟩
      rw [Set.indicator_of_mem hxmem, ← ENNReal.ofReal_prod_of_nonneg (fun k _ => Real.exp_nonneg _),
        ← ENNReal.ofReal_mul (Real.exp_nonneg _)]
      apply ENNReal.ofReal_le_ofReal
      calc ∏ p ∈ Finset.univ.filter (fun p : Fin n × Fin n => p.1 ≠ p.2), (1 - x p.1 * y p.2)
          ≤ ∏ p ∈ Finset.univ.filter (fun p : Fin n × Fin n => p.1 ≠ p.2), Real.exp (-(x p.1 * y p.2)) := by
            refine Finset.prod_le_prod (fun p _ => by nlinarith [hxpos p.1, hxle1 p.1, hypos p.2, hyle1 p.2])
              (fun p _ => by linarith [Real.add_one_le_exp (-(x p.1 * y p.2))])
        _ = Real.exp (∑ p ∈ Finset.univ.filter (fun p : Fin n × Fin n => p.1 ≠ p.2), -(x p.1 * y p.2)) :=
            (Real.exp_sum _ _).symm
        _ ≤ Real.exp (∑ i, x i) * ∏ k : Fin n, Real.exp (-((∑ i, x i) * y k)) := by
            rw [← Real.exp_sum, ← Real.exp_add]
            apply Real.exp_le_exp.mpr
            have hsum_all := (sum_offdiag_add_diag (fun i k => x i * y k)).symm
            have hprod_sum : ∑ p : Fin n × Fin n, x p.1 * y p.2 = ∑ k : Fin n, (∑ i : Fin n, x i) * y k := by
              rw [Fintype.sum_prod_type_right]
              refine Finset.sum_congr rfl fun k _ => by rw [Finset.sum_mul]
            have hdiag_le : ∑ i : Fin n, x i * y i ≤ ∑ i : Fin n, x i :=
              Finset.sum_le_sum fun i _ => by nlinarith [hxpos i, hyle1 i]
            rw [Finset.sum_neg_distrib, Finset.sum_neg_distrib]
            linarith
    · rw [Set.indicator_of_notMem hmem]; exact bot_le
  have hint_step : ∫⁻ z : (Fin n → ℝ) × (Fin n → ℝ),
        (Q ∩ box1 ×ˢ box1).indicator
          (fun z => ENNReal.ofReal (∏ p ∈ Finset.univ.filter (fun p : Fin n × Fin n => p.1 ≠ p.2),
            (1 - z.1 p.1 * z.2 p.2))) z ∂((cubeMeas n).prod (cubeMeas n)) ≤
      ∫⁻ x : Fin n → ℝ,
        {x : Fin n → ℝ | (∀ i, 0 < x i) ∧ ∑ i, x i ≤ B}.indicator
          (fun x => ENNReal.ofReal (Real.exp (∑ i, x i) * ((1 - Real.exp (-(∑ i, x i))) / (∑ i, x i)) ^ n)) x
        ∂(cubeMeas n) := by
    refine (lintegral_mono hpt).trans_eq ?_
    have hsum_m1 : Measurable (fun z : (Fin n → ℝ) × (Fin n → ℝ) => ∑ i : Fin n, z.1 i) :=
      Finset.measurable_sum Finset.univ fun i _ => (measurable_pi_apply i).comp measurable_fst
    have hmeas_rhs : Measurable (fun z : (Fin n → ℝ) × (Fin n → ℝ) =>
        ({x : Fin n → ℝ | (∀ i, 0 < x i) ∧ ∑ i, x i ≤ B}.indicator
          (fun x => ENNReal.ofReal (Real.exp (∑ i, x i))) z.1) *
        (∏ k : Fin n, ENNReal.ofReal (Real.exp (-((∑ i, z.1 i) * z.2 k))))) := by
      have hm1 : MeasurableSet {x : Fin n → ℝ | (∀ i, 0 < x i) ∧ ∑ i, x i ≤ B} := by
        have hpos_m : MeasurableSet {x : Fin n → ℝ | ∀ i, 0 < x i} := by
          have : {x : Fin n → ℝ | ∀ i, 0 < x i} = ⋂ i : Fin n, (fun x : Fin n → ℝ => x i) ⁻¹' Set.Ioi (0 : ℝ) := by
            ext x; simp
          exact this ▸ MeasurableSet.iInter fun i => measurableSet_Ioi.preimage (measurable_pi_apply i)
        exact hpos_m.inter (measurableSet_le (Finset.measurable_sum Finset.univ fun i _ => measurable_pi_apply i)
          measurable_const)
      refine Measurable.mul ?_ ?_
      · exact ((ENNReal.measurable_ofReal.comp (Real.measurable_exp.comp
          (Finset.measurable_sum Finset.univ fun i _ => measurable_pi_apply i))).indicator hm1).comp measurable_fst
      · exact Finset.measurable_prod Finset.univ fun k _ =>
          ENNReal.measurable_ofReal.comp (Real.measurable_exp.comp
            ((hsum_m1.mul ((measurable_pi_apply k).comp measurable_snd)).neg))
    rw [lintegral_prod _ hmeas_rhs.aemeasurable]
    refine lintegral_congr fun x => ?_
    dsimp only
    have hmk : ∀ k : Fin n, Measurable (fun y : Fin n → ℝ => ENNReal.ofReal (Real.exp (-((∑ i, x i) * y k)))) :=
      fun k => ENNReal.measurable_ofReal.comp (Real.measurable_exp.comp
        ((measurable_const.mul (measurable_pi_apply k)).neg))
    rw [lintegral_const_mul _ (Finset.measurable_prod Finset.univ fun k _ => hmk k),
      lintegral_cubeMeas_prod n (fun t => ENNReal.ofReal (Real.exp (-((∑ i, x i) * t))))
        (ENNReal.measurable_ofReal.comp (Real.measurable_exp.comp
          ((measurable_const.mul measurable_id).neg)))]
    by_cases hx : x ∈ {x : Fin n → ℝ | (∀ i, 0 < x i) ∧ ∑ i, x i ≤ B}
    · rw [Set.indicator_of_mem hx, Set.indicator_of_mem hx]
      have hXpos : 0 < ∑ i : Fin n, x i :=
        Finset.sum_pos (fun i _ => hx.1 i) ⟨⟨0, by omega⟩, Finset.mem_univ _⟩
      rw [lintegral_unitMeas_exp_neg hXpos]
      have h1me_nn : 0 ≤ (1 - Real.exp (-(∑ i, x i))) / (∑ i, x i) := by
        have : Real.exp (-(∑ i, x i)) ≤ 1 := Real.exp_le_one_iff.mpr (by linarith)
        exact div_nonneg (by linarith) hXpos.le
      rw [← ENNReal.ofReal_pow h1me_nn, ← ENNReal.ofReal_mul (Real.exp_nonneg _)]
    · rw [Set.indicator_of_notMem hx, Set.indicator_of_notMem hx, zero_mul]
  -- Now apply cubeMeas_le_volume_pi + lintegral_simplex_sum (n - 1)!
  obtain ⟨m, rfl⟩ : ∃ m : ℕ, n = m + 1 := ⟨n - 1, by omega⟩
  let g : ℝ → ℝ≥0∞ := (Set.Ioc (0 : ℝ) B).indicator
    (fun X => ENNReal.ofReal (Real.exp X * ((1 - Real.exp (-X)) / X) ^ (m + 1)))
  have hg_meas : Measurable g :=
    (ENNReal.measurable_ofReal.comp
      ((Real.measurable_exp).mul
        ((((measurable_const.sub (Real.measurable_exp.comp measurable_neg)).div measurable_id).pow_const (m + 1))))).indicator
      measurableSet_Ioc
  have hle_simp : ∫⁻ x : Fin (m + 1) → ℝ,
        {x : Fin (m + 1) → ℝ | (∀ i, 0 < x i) ∧ ∑ i, x i ≤ B}.indicator
          (fun x => ENNReal.ofReal (Real.exp (∑ i, x i) * ((1 - Real.exp (-(∑ i, x i))) / (∑ i, x i)) ^ (m + 1))) x
        ∂(cubeMeas (m + 1)) ≤
      (Nat.factorial m : ℝ≥0∞)⁻¹ *
        ∫⁻ X in Set.Ici (0 : ℝ), g X * ENNReal.ofReal (X ^ m) := by
    rw [← lintegral_simplex_sum m g hg_meas]
    have hstep1 : ∫⁻ x : Fin (m + 1) → ℝ,
          {x : Fin (m + 1) → ℝ | (∀ i, 0 < x i) ∧ ∑ i, x i ≤ B}.indicator
            (fun x => ENNReal.ofReal (Real.exp (∑ i, x i) * ((1 - Real.exp (-(∑ i, x i))) / (∑ i, x i)) ^ (m + 1))) x
          ∂(cubeMeas (m + 1)) ≤
        ∫⁻ x : Fin (m + 1) → ℝ,
          {x : Fin (m + 1) → ℝ | ∀ i, 0 ≤ x i}.indicator (fun x => g (∑ i, x i)) x
          ∂(cubeMeas (m + 1)) := by
      refine lintegral_mono fun x => ?_
      by_cases hx : x ∈ {x : Fin (m + 1) → ℝ | (∀ i, 0 < x i) ∧ ∑ i, x i ≤ B}
      · have hnn : x ∈ {x : Fin (m + 1) → ℝ | ∀ i, 0 ≤ x i} := fun i => (hx.1 i).le
        have hXpos : 0 < ∑ i : Fin (m + 1), x i :=
          Finset.sum_pos (fun i _ => hx.1 i) ⟨0, Finset.mem_univ _⟩
        have hIoc : ∑ i : Fin (m + 1), x i ∈ Set.Ioc (0 : ℝ) B := ⟨hXpos, hx.2⟩
        rw [Set.indicator_of_mem hx, Set.indicator_of_mem hnn]
        simp [g, hIoc]
      · rw [Set.indicator_of_notMem hx]; exact bot_le
    refine hstep1.trans ?_
    have h2 := lintegral_mono' (cubeMeas_le_volume_pi (m + 1)) le_rfl
      (f := {x : Fin (m + 1) → ℝ | ∀ i, 0 ≤ x i}.indicator (fun x => g (∑ i, x i)))
    refine h2.trans ?_
    have hnonneg_m : MeasurableSet {x : Fin (m + 1) → ℝ | ∀ i, 0 ≤ x i} := by
      have : {x : Fin (m + 1) → ℝ | ∀ i, 0 ≤ x i} =
          ⋂ i : Fin (m + 1), (fun x : Fin (m + 1) → ℝ => x i) ⁻¹' Set.Ici (0 : ℝ) := by ext x; simp
      exact this ▸ MeasurableSet.iInter fun i => measurableSet_Ici.preimage (measurable_pi_apply i)
    rw [setLIntegral_indicator hnonneg_m, Set.inter_self, ← lintegral_indicator hnonneg_m]
  have hint_bound : ∫⁻ X in Set.Ici (0 : ℝ), g X * ENNReal.ofReal (X ^ m) ≤
      ENNReal.ofReal (B * Real.exp B * Real.exp (-((m : ℝ) * Real.exp (-B)))) := by
    have hpt2 : ∀ X ∈ Set.Ici (0 : ℝ),
        g X * ENNReal.ofReal (X ^ m) ≤
          (Set.Ioc (0 : ℝ) B).indicator
            (fun _ => ENNReal.ofReal (Real.exp B * Real.exp (-((m : ℝ) * Real.exp (-B))))) X := by
      intro X _
      by_cases hX : X ∈ Set.Ioc (0 : ℝ) B
      · simp only [g, Set.indicator_of_mem hX]
        have hXpos : 0 < X := hX.1
        have hXB : X ≤ B := hX.2
        have h1me_nn : 0 ≤ 1 - Real.exp (-X) := by linarith [Real.exp_le_one_iff.mpr (by linarith : -X ≤ 0)]
        rw [← ENNReal.ofReal_mul (mul_nonneg (Real.exp_nonneg _) (pow_nonneg (div_nonneg h1me_nn hXpos.le) _))]
        apply ENNReal.ofReal_le_ofReal
        have hratio_le : (1 - Real.exp (-X)) / X ≤ 1 := by
          rw [div_le_one hXpos]
          linarith [Real.add_one_le_exp (-X)]
        have hpow_le : (1 - Real.exp (-X)) ^ m ≤ Real.exp (-((m : ℝ) * Real.exp (-B))) := by
          have hbase : 1 - Real.exp (-X) ≤ Real.exp (-(Real.exp (-B))) := by
            have h1 : Real.exp (-B) ≤ Real.exp (-X) := Real.exp_le_exp.mpr (by linarith)
            have h2 := Real.add_one_le_exp (-(Real.exp (-B)))
            linarith
          calc (1 - Real.exp (-X)) ^ m
              ≤ (Real.exp (-(Real.exp (-B)))) ^ m := pow_le_pow_left₀ h1me_nn hbase m
            _ = Real.exp ((m : ℝ) * (-(Real.exp (-B)))) := (Real.exp_nat_mul _ m).symm
            _ = Real.exp (-((m : ℝ) * Real.exp (-B))) := by ring_nf
        have hexp_le : Real.exp X ≤ Real.exp B := Real.exp_le_exp.mpr hXB
        have hsimp : ((1 - Real.exp (-X)) / X) ^ (m + 1) * X ^ m =
            ((1 - Real.exp (-X)) / X) * (1 - Real.exp (-X)) ^ m := by
          rw [pow_succ', div_pow]
          field_simp [hXpos.ne']
        calc Real.exp X * ((1 - Real.exp (-X)) / X) ^ (m + 1) * X ^ m
            = Real.exp X * (((1 - Real.exp (-X)) / X) * (1 - Real.exp (-X)) ^ m) := by rw [mul_assoc, hsimp]
          _ ≤ Real.exp X * (1 * Real.exp (-((m : ℝ) * Real.exp (-B)))) := by
              refine mul_le_mul_of_nonneg_left ?_ (Real.exp_nonneg _)
              exact mul_le_mul hratio_le hpow_le (pow_nonneg h1me_nn m) zero_le_one
          _ ≤ Real.exp B * Real.exp (-((m : ℝ) * Real.exp (-B))) := by
              rw [one_mul]
              exact mul_le_mul_of_nonneg_right hexp_le (Real.exp_nonneg _)
      · simp [g, Set.indicator_of_notMem hX]
    calc ∫⁻ X in Set.Ici (0 : ℝ), g X * ENNReal.ofReal (X ^ m)
        ≤ ∫⁻ X in Set.Ici (0 : ℝ), (Set.Ioc (0 : ℝ) B).indicator
            (fun _ => ENNReal.ofReal (Real.exp B * Real.exp (-((m : ℝ) * Real.exp (-B))))) X :=
          setLIntegral_mono' measurableSet_Ici hpt2
      _ ≤ ∫⁻ X : ℝ, (Set.Ioc (0 : ℝ) B).indicator
            (fun _ => ENNReal.ofReal (Real.exp B * Real.exp (-((m : ℝ) * Real.exp (-B))))) X :=
          lintegral_mono' Measure.restrict_le_self le_rfl
      _ = ENNReal.ofReal (Real.exp B * Real.exp (-((m : ℝ) * Real.exp (-B)))) * volume (Set.Ioc (0 : ℝ) B) := by
          rw [lintegral_indicator measurableSet_Ioc, setLIntegral_const]
      _ = ENNReal.ofReal (B * Real.exp B * Real.exp (-((m : ℝ) * Real.exp (-B)))) := by
          rw [Real.volume_Ioc, sub_zero, ← ENNReal.ofReal_mul (mul_nonneg (Real.exp_nonneg _) (Real.exp_nonneg _))]
          congr 1; ring
  have hfac_cancel : (Nat.factorial (m + 1) : ℝ≥0∞) * (Nat.factorial m : ℝ≥0∞)⁻¹ = ((m + 1 : ℕ) : ℝ≥0∞) := by
    rw [Nat.factorial_succ, Nat.cast_mul, mul_assoc,
      ENNReal.mul_inv_cancel (Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero m)) (ENNReal.natCast_ne_top _),
      mul_one]
  calc profMeas (m + 1) {ω : ProfSpace (m + 1) | matchedX ω ≤ B}
      ≤ (Nat.factorial (m + 1) : ℝ≥0∞) * ((Nat.factorial m : ℝ≥0∞)⁻¹ *
          ENNReal.ofReal (B * Real.exp B * Real.exp (-((m : ℝ) * Real.exp (-B))))) :=
        hunion.trans (mul_le_mul_of_nonneg_left (hint_step.trans (hle_simp.trans
          (mul_le_mul_of_nonneg_left hint_bound bot_le))) bot_le)
    _ = ((m + 1 : ℕ) : ℝ≥0∞) * ENNReal.ofReal (B * Real.exp B * Real.exp (-((m : ℝ) * Real.exp (-B)))) := by
        rw [← mul_assoc, hfac_cancel]
    _ = ENNReal.ofReal (((m + 1 : ℕ) : ℝ) * B * Real.exp B * Real.exp (-(((m + 1 - 1 : ℕ) : ℝ) * Real.exp (-B)))) := by
        rw [← ENNReal.ofReal_natCast (m + 1), ← ENNReal.ofReal_mul (Nat.cast_nonneg _)]
        congr 1; simp [mul_assoc]

private lemma profMeas_matchedY_ge {n : ℕ} (hn : 2 ≤ n) {A B C u : ℝ}
    (hB : 0 < B) (hBC : B < C) (hA : 0 < A) (hu : 0 < u) (hAB : (1 + u) * (n : ℝ) ≤ A * B) :
    profMeas n {ω : ProfSpace n | B ≤ matchedX ω ∧ matchedX ω ≤ C ∧ A ≤ matchedY ω} ≤
      ENNReal.ofReal ((n : ℝ) * Real.log (C / B) * Real.exp C * ((1 + u) * Real.exp (-u)) ^ n) := by
  have : IsProbabilityMeasure unitMeas := unitMeas_isProb
  have : IsProbabilityMeasure (cubeMeas n) := cubeMeas_isProb n
  have : IsProbabilityMeasure (profMeas n) := profMeas_isProb n
  let Q : Set ((Fin n → ℝ) × (Fin n → ℝ)) :=
    {z | B ≤ ∑ i : Fin n, z.1 i ∧ (∑ i : Fin n, z.1 i) ≤ C ∧ A ≤ ∑ i : Fin n, z.2 i}
  have hQ : MeasurableSet Q := by
    have hm1 : Measurable (fun z : (Fin n → ℝ) × (Fin n → ℝ) => ∑ i : Fin n, z.1 i) :=
      Finset.measurable_sum Finset.univ fun i _ => (measurable_pi_apply i).comp measurable_fst
    have hm2 : Measurable (fun z : (Fin n → ℝ) × (Fin n → ℝ) => ∑ i : Fin n, z.2 i) :=
      Finset.measurable_sum Finset.univ fun i _ => (measurable_pi_apply i).comp measurable_snd
    exact (measurableSet_le measurable_const hm1).inter
      ((measurableSet_le hm1 measurable_const).inter (measurableSet_le measurable_const hm2))
  have hcov : {ω : ProfSpace n | B ≤ matchedX ω ∧ matchedX ω ≤ C ∧ A ≤ matchedY ω} ⊆
      (⋃ m : Matching n, stabSet m ∩ {ω | (fun i => (ω (i, m i)).1, fun i => (ω (i, m i)).2) ∈ Q}) ∪
      (⋃ p : Profile n, profCell p)ᶜ := by
    intro ω hω
    by_cases hcell : ω ∈ ⋃ p : Profile n, profCell p
    · rcases Set.mem_iUnion.mp hcell with ⟨p, hp⟩
      left
      refine Set.mem_iUnion.mpr ⟨partner p, profCell_subset_stabSet p hp, ?_⟩
      have hX : ∑ i : Fin n, (ω (i, partner p i)).1 = matchedX ω := (matchedX_on_profCell hp).symm
      have hY : ∑ i : Fin n, (ω (i, partner p i)).2 = matchedY ω := by
        rw [matchedY_on_profCell hp]
        rw [← Equiv.sum_comp (partner p) (fun j => (ω ((partner p).symm j, j)).2)]
        refine Finset.sum_congr rfl fun i _ => by simp
      exact ⟨hX ▸ hω.1, hX ▸ hω.2.1, hY ▸ hω.2.2⟩
    · exact Or.inr hcell
  have hcompl : profMeas n ((⋃ p : Profile n, profCell p)ᶜ) = 0 := by
    rw [measure_compl (MeasurableSet.iUnion profCell_measurable) (measure_ne_top _ _),
      measure_univ, profMeas_iUnion_profCell n, tsub_self]
  let box1 : Set (Fin n → ℝ) := Set.univ.pi fun _ : Fin n => Set.Ioo (0 : ℝ) 1
  have hunion : profMeas n {ω : ProfSpace n | B ≤ matchedX ω ∧ matchedX ω ≤ C ∧ A ≤ matchedY ω} ≤
      (Nat.factorial n : ℝ≥0∞) *
        ∫⁻ z : (Fin n → ℝ) × (Fin n → ℝ),
          (Q ∩ box1 ×ˢ box1).indicator
            (fun z => ENNReal.ofReal (∏ p ∈ Finset.univ.filter (fun p : Fin n × Fin n => p.1 ≠ p.2),
              (1 - z.1 p.1 * z.2 p.2))) z ∂((cubeMeas n).prod (cubeMeas n)) := by
    calc profMeas n {ω : ProfSpace n | B ≤ matchedX ω ∧ matchedX ω ≤ C ∧ A ≤ matchedY ω}
        ≤ profMeas n (⋃ m : Matching n, stabSet m ∩ {ω | (fun i => (ω (i, m i)).1, fun i => (ω (i, m i)).2) ∈ Q}) +
            profMeas n ((⋃ p : Profile n, profCell p)ᶜ) :=
          (measure_mono hcov).trans (measure_union_le _ _)
      _ = profMeas n (⋃ m : Matching n, stabSet m ∩ {ω | (fun i => (ω (i, m i)).1, fun i => (ω (i, m i)).2) ∈ Q}) := by
          rw [hcompl, add_zero]
      _ ≤ ∑ m : Matching n, profMeas n (stabSet m ∩ {ω | (fun i => (ω (i, m i)).1, fun i => (ω (i, m i)).2) ∈ Q}) :=
          (measure_iUnion_le _).trans_eq (tsum_fintype _)
      _ ≤ ∑ _m : Matching n, ∫⁻ z : (Fin n → ℝ) × (Fin n → ℝ),
            (Q ∩ box1 ×ˢ box1).indicator
              (fun z => ENNReal.ofReal (∏ p ∈ Finset.univ.filter (fun p : Fin n × Fin n => p.1 ≠ p.2),
                (1 - z.1 p.1 * z.2 p.2))) z ∂((cubeMeas n).prod (cubeMeas n)) :=
          Finset.sum_le_sum fun m _ => pittel_stability_bound m Q hQ
      _ = _ := by rw [Finset.sum_const, Finset.card_univ, Fintype.card_perm, Fintype.card_fin, nsmul_eq_mul]
  obtain ⟨m, rfl⟩ : ∃ m : ℕ, n = m + 1 := ⟨n - 1, by omega⟩
  -- Pointwise bound: on Q ∩ box1 ×ˢ box1, ∏_{i ≠ k} (1 - x_i y_k) ≤ exp C * exp(-(∑ x) * (∑ y))
  let F : (Fin (m + 1) → ℝ) × (Fin (m + 1) → ℝ) → ℝ≥0∞ := fun z =>
    ({x : Fin (m + 1) → ℝ | ∀ i, 0 ≤ x i}.indicator (fun x => (Set.Icc B C).indicator (fun _ => 1) (∑ i, x i)) z.1) *
    ({y : Fin (m + 1) → ℝ | ∀ i, 0 ≤ y i}.indicator
      (fun y => (Set.Ici A).indicator (fun Y => ENNReal.ofReal (Real.exp C * Real.exp (-((∑ i, z.1 i) * Y)))) (∑ i, y i)) z.2)
  have hpt : ∀ z : (Fin (m + 1) → ℝ) × (Fin (m + 1) → ℝ),
      (Q ∩ box1 ×ˢ box1).indicator
        (fun z => ENNReal.ofReal (∏ p ∈ Finset.univ.filter (fun p : Fin (m + 1) × Fin (m + 1) => p.1 ≠ p.2),
          (1 - z.1 p.1 * z.2 p.2))) z ≤ F z := by
    intro ⟨x, y⟩
    by_cases hmem : (x, y) ∈ Q ∩ box1 ×ˢ box1
    · rw [Set.indicator_of_mem hmem]
      have hx0 : ∀ i, 0 ≤ x i := fun i => (hmem.2.1 i (Set.mem_univ i)).1.le
      have hx1 : ∀ i, x i ≤ 1 := fun i => (hmem.2.1 i (Set.mem_univ i)).2.le
      have hy0 : ∀ i, 0 ≤ y i := fun i => (hmem.2.2 i (Set.mem_univ i)).1.le
      have hy1 : ∀ i, y i ≤ 1 := fun i => (hmem.2.2 i (Set.mem_univ i)).2.le
      have hXmem : ∑ i, x i ∈ Set.Icc B C := ⟨hmem.1.1, hmem.1.2.1⟩
      have hYmem : ∑ i, y i ∈ Set.Ici A := hmem.1.2.2
      simp only [F, Set.indicator_of_mem (show x ∈ {x : Fin (m + 1) → ℝ | ∀ i, 0 ≤ x i} from hx0),
        Set.indicator_of_mem hXmem, one_mul,
        Set.indicator_of_mem (show y ∈ {y : Fin (m + 1) → ℝ | ∀ i, 0 ≤ y i} from hy0),
        Set.indicator_of_mem hYmem]
      apply ENNReal.ofReal_le_ofReal
      calc ∏ p ∈ Finset.univ.filter (fun p : Fin (m + 1) × Fin (m + 1) => p.1 ≠ p.2), (1 - x p.1 * y p.2)
          ≤ ∏ p ∈ Finset.univ.filter (fun p : Fin (m + 1) × Fin (m + 1) => p.1 ≠ p.2), Real.exp (-(x p.1 * y p.2)) :=
            Finset.prod_le_prod (fun p _ => by nlinarith [hx0 p.1, hx1 p.1, hy0 p.2, hy1 p.2])
              (fun p _ => by linarith [Real.add_one_le_exp (-(x p.1 * y p.2))])
        _ = Real.exp (∑ p ∈ Finset.univ.filter (fun p : Fin (m + 1) × Fin (m + 1) => p.1 ≠ p.2), -(x p.1 * y p.2)) :=
            (Real.exp_sum _ _).symm
        _ ≤ Real.exp C * Real.exp (-((∑ i, x i) * ∑ i, y i)) := by
            rw [← Real.exp_add]
            apply Real.exp_le_exp.mpr
            have hsum_all := (sum_offdiag_add_diag (fun i k => x i * y k)).symm
            have hprod_sum : ∑ p : Fin (m + 1) × Fin (m + 1), x p.1 * y p.2 = (∑ i, x i) * ∑ i, y i := by
              rw [Fintype.sum_prod_type, Finset.sum_mul]
              refine Finset.sum_congr rfl fun i _ => by rw [Finset.mul_sum]
            have hdiag_le : ∑ i : Fin (m + 1), x i * y i ≤ C :=
              (Finset.sum_le_sum fun i _ => by nlinarith [hx0 i, hy1 i]).trans hmem.1.2.1
            rw [Finset.sum_neg_distrib]
            linarith
    · rw [Set.indicator_of_notMem hmem]; exact bot_le
  have hnonneg_m : MeasurableSet {x : Fin (m + 1) → ℝ | ∀ i, 0 ≤ x i} := by
    have : {x : Fin (m + 1) → ℝ | ∀ i, 0 ≤ x i} =
        ⋂ i : Fin (m + 1), (fun x : Fin (m + 1) → ℝ => x i) ⁻¹' Set.Ici (0 : ℝ) := by ext x; simp
    exact this ▸ MeasurableSet.iInter fun i => measurableSet_Ici.preimage (measurable_pi_apply i)
  have hF_meas : Measurable F := by
    unfold F
    have hsm1 : Measurable (fun z : (Fin (m + 1) → ℝ) × (Fin (m + 1) → ℝ) => ∑ i : Fin (m + 1), z.1 i) :=
      Finset.measurable_sum Finset.univ fun i _ => (measurable_pi_apply i).comp measurable_fst
    have hsm2 : Measurable (fun z : (Fin (m + 1) → ℝ) × (Fin (m + 1) → ℝ) => ∑ i : Fin (m + 1), z.2 i) :=
      Finset.measurable_sum Finset.univ fun i _ => (measurable_pi_apply i).comp measurable_snd
    refine Measurable.mul ?_ ?_
    · exact ((measurable_const.indicator measurableSet_Icc).comp
        (Finset.measurable_sum Finset.univ fun i _ => measurable_pi_apply i) |>.indicator hnonneg_m).comp measurable_fst
    · have h1 : Measurable (fun z : (Fin (m + 1) → ℝ) × (Fin (m + 1) → ℝ) =>
          (Set.Ici A).indicator (fun Y => ENNReal.ofReal (Real.exp C * Real.exp (-((∑ i, z.1 i) * Y)))) (∑ i, z.2 i)) := by
        have hmem_m : MeasurableSet {z : (Fin (m + 1) → ℝ) × (Fin (m + 1) → ℝ) | ∑ i, z.2 i ∈ Set.Ici A} :=
          measurableSet_Ici.preimage hsm2
        have hfn : Measurable (fun z : (Fin (m + 1) → ℝ) × (Fin (m + 1) → ℝ) =>
            ENNReal.ofReal (Real.exp C * Real.exp (-((∑ i, z.1 i) * ∑ i, z.2 i)))) :=
          ENNReal.measurable_ofReal.comp (measurable_const.mul (Real.measurable_exp.comp (hsm1.mul hsm2).neg))
        have heq : (fun z : (Fin (m + 1) → ℝ) × (Fin (m + 1) → ℝ) =>
            (Set.Ici A).indicator (fun Y => ENNReal.ofReal (Real.exp C * Real.exp (-((∑ i, z.1 i) * Y)))) (∑ i, z.2 i)) =
            {z | ∑ i, z.2 i ∈ Set.Ici A}.indicator
              (fun z => ENNReal.ofReal (Real.exp C * Real.exp (-((∑ i, z.1 i) * ∑ i, z.2 i)))) := by
          ext z
          by_cases hz : ∑ i, z.2 i ∈ Set.Ici A
          · rw [Set.indicator_of_mem hz, Set.indicator_of_mem (show z ∈ {z | ∑ i, z.2 i ∈ Set.Ici A} from hz)]
          · rw [Set.indicator_of_notMem hz, Set.indicator_of_notMem (show z ∉ {z | ∑ i, z.2 i ∈ Set.Ici A} from hz)]
        rw [heq]; exact hfn.indicator hmem_m
      have heq2 : (fun z : (Fin (m + 1) → ℝ) × (Fin (m + 1) → ℝ) =>
          {y : Fin (m + 1) → ℝ | ∀ i, 0 ≤ y i}.indicator
            (fun y => (Set.Ici A).indicator (fun Y => ENNReal.ofReal (Real.exp C * Real.exp (-((∑ i, z.1 i) * Y)))) (∑ i, y i)) z.2) =
          ((Prod.snd : (Fin (m + 1) → ℝ) × (Fin (m + 1) → ℝ) → Fin (m + 1) → ℝ) ⁻¹'
            {y : Fin (m + 1) → ℝ | ∀ i, 0 ≤ y i}).indicator
            (fun z => (Set.Ici A).indicator (fun Y => ENNReal.ofReal (Real.exp C * Real.exp (-((∑ i, z.1 i) * Y)))) (∑ i, z.2 i)) := by
        ext z
        by_cases hz : z.2 ∈ {y : Fin (m + 1) → ℝ | ∀ i, 0 ≤ y i}
        · rw [Set.indicator_of_mem hz, Set.indicator_of_mem (show z ∈ Prod.snd ⁻¹' {y : Fin (m + 1) → ℝ | ∀ i, 0 ≤ y i} from hz)]
        · rw [Set.indicator_of_notMem hz, Set.indicator_of_notMem (show z ∉ Prod.snd ⁻¹' {y : Fin (m + 1) → ℝ | ∀ i, 0 ≤ y i} from hz)]
      rw [heq2]; exact h1.indicator (hnonneg_m.preimage measurable_snd)
  -- Bound the double lintegral via cubeMeas ≤ volume_pi and lintegral_simplex_sum TWICE!
  have hprod_le : (cubeMeas (m + 1)).prod (cubeMeas (m + 1)) ≤
      ((Measure.pi fun _ : Fin (m + 1) => (volume : Measure ℝ)).prod
       (Measure.pi fun _ : Fin (m + 1) => (volume : Measure ℝ))) := by
    have h1 : cubeMeas (m + 1) ≤ Measure.pi fun _ : Fin (m + 1) => (volume : Measure ℝ) :=
      (cubeMeas_le_volume_pi (m + 1)).trans Measure.restrict_le_self
    exact Measure.prod_mono h1 h1
  have hdouble : ∫⁻ z : (Fin (m + 1) → ℝ) × (Fin (m + 1) → ℝ), F z ∂((cubeMeas (m + 1)).prod (cubeMeas (m + 1))) ≤
      (Nat.factorial m : ℝ≥0∞)⁻¹ *
        ENNReal.ofReal (Real.log (C / B) * Real.exp C * ((1 + u) * Real.exp (-u)) ^ (m + 1)) := by
    refine (lintegral_mono' hprod_le le_rfl).trans ?_
    rw [lintegral_prod _ hF_meas.aemeasurable]
    -- Inner integral over y using lintegral_simplex_sum m!
    have hinner : ∀ x : Fin (m + 1) → ℝ,
        ∫⁻ y : Fin (m + 1) → ℝ, F (x, y) ∂(Measure.pi fun _ : Fin (m + 1) => volume) =
        {x : Fin (m + 1) → ℝ | ∀ i, 0 ≤ x i}.indicator
          (fun x => (Set.Icc B C).indicator
            (fun X => (Nat.factorial m : ℝ≥0∞)⁻¹ *
              ∫⁻ Y in Set.Ici (0 : ℝ),
                (Set.Ici A).indicator (fun Y => ENNReal.ofReal (Real.exp C * Real.exp (-(X * Y)))) Y *
                  ENNReal.ofReal (Y ^ m)) (∑ i, x i)) x := by
      intro x
      dsimp only [F]
      rw [lintegral_const_mul _ (by
        exact (((ENNReal.measurable_ofReal.comp (measurable_const.mul (Real.measurable_exp.comp
          (measurable_const.mul measurable_id |>.neg)))).indicator measurableSet_Ici).comp
          (Finset.measurable_sum Finset.univ fun i _ => measurable_pi_apply i)).indicator hnonneg_m)]
      rw [lintegral_simplex_sum m
        (fun Y => (Set.Ici A).indicator (fun Y => ENNReal.ofReal (Real.exp C * Real.exp (-((∑ i, x i) * Y)))) Y)
        ((ENNReal.measurable_ofReal.comp (measurable_const.mul (Real.measurable_exp.comp
          (measurable_const.mul measurable_id |>.neg)))).indicator measurableSet_Ici)]
      by_cases hx : x ∈ {x : Fin (m + 1) → ℝ | ∀ i, 0 ≤ x i}
      · rw [Set.indicator_of_mem hx, Set.indicator_of_mem hx]
        by_cases hX : ∑ i, x i ∈ Set.Icc B C
        · rw [Set.indicator_of_mem hX, Set.indicator_of_mem hX, one_mul]
        · rw [Set.indicator_of_notMem hX, Set.indicator_of_notMem hX, zero_mul]
      · rw [Set.indicator_of_notMem hx, Set.indicator_of_notMem hx, zero_mul]
    simp_rw [hinner]
    -- Apply lintegral_simplex_sum m on x!
    let innerFn : ℝ → ℝ≥0∞ := (Set.Icc B C).indicator
      (fun X => (Nat.factorial m : ℝ≥0∞)⁻¹ *
        ∫⁻ Y in Set.Ici (0 : ℝ),
          (Set.Ici A).indicator (fun Y => ENNReal.ofReal (Real.exp C * Real.exp (-(X * Y)))) Y *
            ENNReal.ofReal (Y ^ m))
    have hinner_meas : Measurable innerFn := by
      refine Measurable.indicator ?_ measurableSet_Icc
      refine Measurable.const_mul ?_ _
      have hm_prod : Measurable (fun z : ℝ × ℝ =>
          (Set.Ici A).indicator (fun Y => ENNReal.ofReal (Real.exp C * Real.exp (-(z.1 * Y)))) z.2 *
            ENNReal.ofReal (z.2 ^ m)) := by
        have hmem_m : MeasurableSet {z : ℝ × ℝ | z.2 ∈ Set.Ici A} := measurableSet_Ici.preimage measurable_snd
        have heq : (fun z : ℝ × ℝ => (Set.Ici A).indicator (fun Y => ENNReal.ofReal (Real.exp C * Real.exp (-(z.1 * Y)))) z.2) =
            {z : ℝ × ℝ | z.2 ∈ Set.Ici A}.indicator (fun z => ENNReal.ofReal (Real.exp C * Real.exp (-(z.1 * z.2)))) := by
          ext z
          by_cases hz : z.2 ∈ Set.Ici A
          · rw [Set.indicator_of_mem hz, Set.indicator_of_mem (show z ∈ {z : ℝ × ℝ | z.2 ∈ Set.Ici A} from hz)]
          · rw [Set.indicator_of_notMem hz, Set.indicator_of_notMem (show z ∉ {z : ℝ × ℝ | z.2 ∈ Set.Ici A} from hz)]
        refine Measurable.mul ?_ (ENNReal.measurable_ofReal.comp (measurable_snd.pow_const m))
        rw [heq]
        exact (ENNReal.measurable_ofReal.comp (measurable_const.mul
          (Real.measurable_exp.comp (measurable_fst.mul measurable_snd).neg))).indicator hmem_m
      exact Measurable.lintegral_prod_right hm_prod
    rw [lintegral_simplex_sum m innerFn hinner_meas]
    gcongr
    -- Bound innerFn X * ofReal (X ^ m) for X ∈ [B, C]!
    have hX_bound : ∀ X ∈ Set.Ici (0 : ℝ),
        innerFn X * ENNReal.ofReal (X ^ m) ≤
          (Set.Icc B C).indicator
            (fun X => ENNReal.ofReal (X⁻¹) *
              ENNReal.ofReal (Real.exp C * ((1 + u) * Real.exp (-u)) ^ (m + 1))) X := by
      intro X _
      by_cases hX : X ∈ Set.Icc B C
      · simp only [innerFn, Set.indicator_of_mem hX]
        have hXpos : 0 < X := lt_of_lt_of_le hB hX.1
        have hIci_sub : ∫⁻ Y in Set.Ici (0 : ℝ),
              (Set.Ici A).indicator (fun Y => ENNReal.ofReal (Real.exp C * Real.exp (-(X * Y)))) Y *
                ENNReal.ofReal (Y ^ m) =
            ENNReal.ofReal (Real.exp C) *
              ∫⁻ Y in Set.Ioi A, ENNReal.ofReal (Y ^ m * Real.exp (-(X * Y))) := by
          have hrew : ∀ Y ∈ Set.Ici (0 : ℝ),
              (Set.Ici A).indicator (fun Y => ENNReal.ofReal (Real.exp C * Real.exp (-(X * Y)))) Y *
                ENNReal.ofReal (Y ^ m) =
              (Set.Ici A).indicator (fun Y => ENNReal.ofReal (Real.exp C) * ENNReal.ofReal (Y ^ m * Real.exp (-(X * Y)))) Y := by
            intro Y hY
            by_cases hYA : Y ∈ Set.Ici A
            · rw [Set.indicator_of_mem hYA, Set.indicator_of_mem hYA,
                ← ENNReal.ofReal_mul (mul_nonneg (Real.exp_nonneg _) (Real.exp_nonneg _)),
                ← ENNReal.ofReal_mul (Real.exp_nonneg _)]
              congr 1; ring
            · rw [Set.indicator_of_notMem hYA, Set.indicator_of_notMem hYA, zero_mul]
          rw [setLIntegral_congr_fun measurableSet_Ici hrew, setLIntegral_indicator measurableSet_Ici]
          have hinter : Set.Ici A ∩ Set.Ici (0 : ℝ) = Set.Ici A :=
            Set.inter_eq_left.mpr (Set.Ici_subset_Ici.mpr hA.le)
          have hm_ye : Measurable (fun Y : ℝ => ENNReal.ofReal (Y ^ m * Real.exp (-(X * Y)))) :=
            ENNReal.measurable_ofReal.comp ((measurable_id.pow_const m).mul
              (Real.measurable_exp.comp (measurable_const.mul measurable_id |>.neg)))
          rw [hinter, lintegral_const_mul _ hm_ye,
            Measure.restrict_congr_set Ioi_ae_eq_Ici.symm]
        rw [hIci_sub]
        -- Substitute t = X * Y via lintegral_image_eq_lintegral_abs_deriv_mul!
        have hsub_t : ENNReal.ofReal (X ^ m) * ∫⁻ Y in Set.Ioi A, ENNReal.ofReal (Y ^ m * Real.exp (-(X * Y))) =
            ENNReal.ofReal X⁻¹ * ∫⁻ t in Set.Ioi (X * A), ENNReal.ofReal (t ^ m * Real.exp (-t)) := by
          have himg : (fun Y : ℝ => X * Y) '' Set.Ioi A = Set.Ioi (X * A) := by
            ext t; simp only [Set.mem_image, Set.mem_Ioi]
            constructor
            · rintro ⟨Y, hY, rfl⟩; exact mul_lt_mul_of_pos_left hY hXpos
            · intro ht; exact ⟨t / X, (lt_div_iff₀' hXpos).mpr ht, mul_div_cancel₀ t hXpos.ne'⟩
          have hderiv : ∀ Y ∈ Set.Ioi A, HasDerivWithinAt (fun Y => X * Y) X (Set.Ioi A) Y := fun Y _ => by
            simpa using (hasDerivAt_id Y |>.const_mul X).hasDerivWithinAt
          have hinj : Set.InjOn (fun Y => X * Y) (Set.Ioi A) := fun _ _ _ _ h => mul_left_cancel₀ hXpos.ne' h
          have hch := lintegral_image_eq_lintegral_abs_deriv_mul measurableSet_Ioi hderiv hinj
            (fun t => ENNReal.ofReal (t ^ m * Real.exp (-t)))
          rw [himg, abs_of_pos hXpos] at hch
          have hm1 : Measurable (fun Y : ℝ => ENNReal.ofReal (Y ^ m * Real.exp (-(X * Y)))) :=
            ENNReal.measurable_ofReal.comp ((measurable_id.pow_const m).mul
              (Real.measurable_exp.comp (measurable_const.mul measurable_id |>.neg)))
          have hm2 : Measurable (fun Y : ℝ => ENNReal.ofReal X * ENNReal.ofReal ((X * Y) ^ m * Real.exp (-(X * Y)))) :=
            measurable_const.mul (ENNReal.measurable_ofReal.comp
              (((measurable_const.mul measurable_id).pow_const m).mul
                (Real.measurable_exp.comp (measurable_const.mul measurable_id |>.neg))))
          rw [hch, ← lintegral_const_mul _ hm1, ← lintegral_const_mul _ hm2]
          refine setLIntegral_congr_fun measurableSet_Ioi fun Y hY => ?_
          have hY0 : 0 ≤ Y := (lt_trans hA hY).le
          rw [← ENNReal.ofReal_mul (pow_nonneg hXpos.le m),
              ← ENNReal.ofReal_mul hXpos.le,
              ← ENNReal.ofReal_mul (inv_nonneg.mpr hXpos.le)]
          congr 1
          rw [mul_pow]
          field_simp [hXpos.ne']
        have hrearr : (Nat.factorial m : ℝ≥0∞)⁻¹ *
              (ENNReal.ofReal (Real.exp C) * ∫⁻ Y in Set.Ioi A, ENNReal.ofReal (Y ^ m * Real.exp (-(X * Y)))) *
              ENNReal.ofReal (X ^ m) =
            ENNReal.ofReal X⁻¹ * ENNReal.ofReal (Real.exp C) *
              ((Nat.factorial m : ℝ≥0∞)⁻¹ * ∫⁻ t in Set.Ici (X * A), ENNReal.ofReal (t ^ m * Real.exp (-t))) := by
          have h1 : (Nat.factorial m : ℝ≥0∞)⁻¹ *
                (ENNReal.ofReal (Real.exp C) * ∫⁻ Y in Set.Ioi A, ENNReal.ofReal (Y ^ m * Real.exp (-(X * Y)))) *
                ENNReal.ofReal (X ^ m) =
              (Nat.factorial m : ℝ≥0∞)⁻¹ * ENNReal.ofReal (Real.exp C) *
                (ENNReal.ofReal (X ^ m) * ∫⁻ Y in Set.Ioi A, ENNReal.ofReal (Y ^ m * Real.exp (-(X * Y)))) := by ring
          rw [h1, hsub_t, Measure.restrict_congr_set Ioi_ae_eq_Ici]
          ring
        rw [hrearr]
        have hXA_ge : (1 + u) * ((m + 1 : ℕ) : ℝ) ≤ X * A := by
          calc (1 + u) * ((m + 1 : ℕ) : ℝ) ≤ A * B := hAB
            _ = B * A := mul_comm A B
            _ ≤ X * A := mul_le_mul_of_nonneg_right hX.1 hA.le
        have htail : (Nat.factorial m : ℝ≥0∞)⁻¹ * ∫⁻ t in Set.Ici (X * A), ENNReal.ofReal (t ^ m * Real.exp (-t)) ≤
            ENNReal.ofReal (((1 + u) * Real.exp (-u)) ^ (m + 1)) := by
          have hmono := lintegral_mono_set (Set.Ici_subset_Ici.mpr hXA_ge)
            (μ := volume) (f := fun t => ENNReal.ofReal (t ^ m * Real.exp (-t)))
          have hlam0 : 0 < u / (1 + u) := div_pos hu (by linarith)
          have hlam1 : u / (1 + u) < 1 := by rw [div_lt_one (by linarith)]; linarith
          refine (mul_le_mul_of_nonneg_left hmono bot_le).trans ?_
          refine (gamma_tail_bound m (by positivity) hlam0 hlam1).trans_eq ?_
          congr 1
          have h1mu : 1 - u / (1 + u) = 1 / (1 + u) := by field_simp [(by linarith : 1 + u ≠ 0)]; ring
          have hexp_arg : -(u / (1 + u) * ((1 + u) * ((m + 1 : ℕ) : ℝ))) = ((m + 1 : ℕ) : ℝ) * (-u) := by
            field_simp [(by linarith : 1 + u ≠ 0)]
          rw [h1mu, hexp_arg, Real.exp_nat_mul, mul_pow, one_div, inv_pow, div_inv_eq_mul, mul_comm]
        calc ENNReal.ofReal X⁻¹ * ENNReal.ofReal (Real.exp C) *
              ((Nat.factorial m : ℝ≥0∞)⁻¹ * ∫⁻ t in Set.Ici (X * A), ENNReal.ofReal (t ^ m * Real.exp (-t)))
            ≤ ENNReal.ofReal X⁻¹ * ENNReal.ofReal (Real.exp C) *
                ENNReal.ofReal (((1 + u) * Real.exp (-u)) ^ (m + 1)) :=
              mul_le_mul_of_nonneg_left htail bot_le
          _ = ENNReal.ofReal X⁻¹ * ENNReal.ofReal (Real.exp C * ((1 + u) * Real.exp (-u)) ^ (m + 1)) := by
              rw [mul_assoc, ← ENNReal.ofReal_mul (Real.exp_nonneg _)]
      · simp [innerFn, Set.indicator_of_notMem hX]
    calc ∫⁻ X in Set.Ici (0 : ℝ), innerFn X * ENNReal.ofReal (X ^ m)
        ≤ ∫⁻ X in Set.Ici (0 : ℝ), (Set.Icc B C).indicator
            (fun X => ENNReal.ofReal X⁻¹ * ENNReal.ofReal (Real.exp C * ((1 + u) * Real.exp (-u)) ^ (m + 1))) X :=
          setLIntegral_mono' measurableSet_Ici hX_bound
      _ ≤ ∫⁻ X : ℝ, (Set.Icc B C).indicator
            (fun X => ENNReal.ofReal X⁻¹ * ENNReal.ofReal (Real.exp C * ((1 + u) * Real.exp (-u)) ^ (m + 1))) X :=
          lintegral_mono' Measure.restrict_le_self le_rfl
      _ = (∫⁻ X in Set.Ioc B C, ENNReal.ofReal X⁻¹) *
            ENNReal.ofReal (Real.exp C * ((1 + u) * Real.exp (-u)) ^ (m + 1)) := by
          have hm_inv : Measurable (fun X : ℝ => ENNReal.ofReal X⁻¹) :=
            ENNReal.measurable_ofReal.comp measurable_inv
          rw [lintegral_indicator measurableSet_Icc,
            lintegral_mul_const _ hm_inv,
            Measure.restrict_congr_set Ioc_ae_eq_Icc.symm]
      _ = ENNReal.ofReal (Real.log (C / B) * Real.exp C * ((1 + u) * Real.exp (-u)) ^ (m + 1)) := by
          have hlog_int : ∫⁻ X in Set.Ioc B C, ENNReal.ofReal X⁻¹ = ENNReal.ofReal (Real.log (C / B)) := by
            have hint : IntervalIntegrable (fun X : ℝ => X⁻¹) volume B C :=
              intervalIntegral.intervalIntegrable_inv (fun X hX => by
                have : B ≤ X := by rw [Set.uIcc_of_le hBC.le] at hX; exact hX.1
                linarith) continuousOn_id
            have hval : ∫ X in B..C, X⁻¹ = Real.log (C / B) := integral_inv_of_pos hB (lt_trans hB hBC)
            rw [← hval, intervalIntegral.integral_of_le hBC.le]
            rw [ofReal_integral_eq_lintegral_ofReal
              ((intervalIntegrable_iff_integrableOn_Ioc_of_le hBC.le).mp hint)]
            filter_upwards [ae_restrict_mem measurableSet_Ioc] with X hX
            exact inv_nonneg.mpr (lt_trans hB hX.1).le
          rw [hlog_int, ← ENNReal.ofReal_mul (Real.log_nonneg ((one_le_div hB).mpr hBC.le))]
          congr 1; ring
  have hfac_cancel : (Nat.factorial (m + 1) : ℝ≥0∞) * (Nat.factorial m : ℝ≥0∞)⁻¹ = ((m + 1 : ℕ) : ℝ≥0∞) := by
    rw [Nat.factorial_succ, Nat.cast_mul, mul_assoc,
      ENNReal.mul_inv_cancel (Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero m)) (ENNReal.natCast_ne_top _),
      mul_one]
  calc profMeas (m + 1) {ω : ProfSpace (m + 1) | B ≤ matchedX ω ∧ matchedX ω ≤ C ∧ A ≤ matchedY ω}
      ≤ (Nat.factorial (m + 1) : ℝ≥0∞) * ((Nat.factorial m : ℝ≥0∞)⁻¹ *
          ENNReal.ofReal (Real.log (C / B) * Real.exp C * ((1 + u) * Real.exp (-u)) ^ (m + 1))) :=
        hunion.trans (mul_le_mul_of_nonneg_left ((lintegral_mono hpt).trans hdouble) bot_le)
    _ = ((m + 1 : ℕ) : ℝ≥0∞) * ENNReal.ofReal (Real.log (C / B) * Real.exp C * ((1 + u) * Real.exp (-u)) ^ (m + 1)) := by
        rw [← mul_assoc, hfac_cancel]
    _ = ENNReal.ofReal (((m + 1 : ℕ) : ℝ) * Real.log (C / B) * Real.exp C * ((1 + u) * Real.exp (-u)) ^ (m + 1)) := by
        rw [← ENNReal.ofReal_natCast (m + 1), ← ENNReal.ofReal_mul (Nat.cast_nonneg _)]
        congr 1; ring

private lemma err_lower_tail_eventually (ε : ℝ) (hε0 : 0 < ε) (hε1 : ε < 1 / 4) :
    ∀ᶠ k : ℕ in atTop,
      let n : ℝ := ((k + 2 : ℕ) : ℝ)
      let B : ℝ := (1 - ε) * Real.log n
      Real.log n * (n * B * Real.exp B * Real.exp (-(((k + 1 : ℕ) : ℝ) * Real.exp (-B)))) ≤ ε / 6 := by
  have hnat : Tendsto (fun k : ℕ => ((k + 2 : ℕ) : ℝ)) atTop atTop :=
    tendsto_natCast_atTop_atTop.comp (tendsto_add_atTop_nat 2)
  let M : ℕ := Nat.ceil (4 / ε) + 1
  have hM_eps : (4 : ℝ) < (M : ℝ) * ε := by
    have h1 : 4 / ε ≤ (Nat.ceil (4 / ε) : ℝ) := Nat.le_ceil _
    have h2 : 4 ≤ (Nat.ceil (4 / ε) : ℝ) * ε := (div_le_iff₀ hε0).mp h1
    have h3 : (M : ℝ) = (Nat.ceil (4 / ε) : ℝ) + 1 := by simp [M]
    nlinarith
  have hpow_lim : Tendsto (fun k : ℕ =>
      (((Nat.factorial M : ℝ) * 2 ^ M) / (((k + 2 : ℕ) : ℝ) ^ ((M : ℝ) * ε - 4)))) atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop ((tendsto_rpow_atTop (by linarith : (0 : ℝ) < (M : ℝ) * ε - 4)).comp hnat)
  filter_upwards [hnat.eventually_gt_atTop (4 : ℝ),
      hpow_lim.eventually (gt_mem_nhds (by positivity : (0 : ℝ) < ε / 6))] with k hk4 hkpow
  dsimp only
  set n : ℝ := ((k + 2 : ℕ) : ℝ)
  set B : ℝ := (1 - ε) * Real.log n
  have hn_pos : 0 < n := by linarith
  have hlog_pos : 0 < Real.log n := Real.log_pos (by linarith)
  have hlog_le_n : Real.log n ≤ n := by linarith [Real.log_le_sub_one_of_pos hn_pos]
  have hB_le : B ≤ n := by nlinarith
  have hexpB : Real.exp B = n ^ (1 - ε) := by
    rw [Real.rpow_def_of_pos hn_pos]; congr 1; ring
  have hexpB_le : Real.exp B ≤ n := by
    rw [hexpB]
    calc n ^ (1 - ε) ≤ n ^ (1 : ℝ) := Real.rpow_le_rpow_of_exponent_le (by linarith) (by linarith)
      _ = n := Real.rpow_one n
  have harg_ge : (1 / 2 : ℝ) * n ^ ε ≤ ((k + 1 : ℕ) : ℝ) * Real.exp (-B) := by
    have hk1_ge : n / 2 ≤ ((k + 1 : ℕ) : ℝ) := by
      have : ((k + 1 : ℕ) : ℝ) = n - 1 := by simp only [n]; push_cast; ring
      linarith
    have hexp_negB : Real.exp (-B) = n ^ (ε - 1) := by
      rw [Real.rpow_def_of_pos hn_pos]; congr 1; ring
    rw [hexp_negB]
    calc (1 / 2 : ℝ) * n ^ ε = (n / 2) * n ^ (ε - 1) := by
          have : n ^ (1 : ℝ) * n ^ (ε - 1) = n ^ ε := by rw [← Real.rpow_add hn_pos]; ring_nf
          rw [Real.rpow_one] at this
          linarith [show (n / 2) * n ^ (ε - 1) = (1 / 2) * (n * n ^ (ε - 1)) by ring]
      _ ≤ ((k + 1 : ℕ) : ℝ) * n ^ (ε - 1) := mul_le_mul_of_nonneg_right hk1_ge (Real.rpow_nonneg hn_pos.le _)
  have hexp_neg_le : Real.exp (-(((k + 1 : ℕ) : ℝ) * Real.exp (-B))) ≤
      (Nat.factorial M : ℝ) * 2 ^ M / n ^ ((M : ℝ) * ε) := by
    have hx_pos : 0 < (1 / 2 : ℝ) * n ^ ε := by positivity
    have h1 : Real.exp (-(((k + 1 : ℕ) : ℝ) * Real.exp (-B))) ≤ Real.exp (-((1 / 2 : ℝ) * n ^ ε)) :=
      Real.exp_le_exp.mpr (by linarith)
    have h2 : ((1 / 2 : ℝ) * n ^ ε) ^ M / (Nat.factorial M : ℝ) ≤ Real.exp ((1 / 2 : ℝ) * n ^ ε) :=
      Real.pow_div_factorial_le_exp _ hx_pos.le M
    have h3 : Real.exp (-((1 / 2 : ℝ) * n ^ ε)) ≤ (Nat.factorial M : ℝ) / ((1 / 2 : ℝ) * n ^ ε) ^ M := by
      rw [Real.exp_neg, inv_eq_one_div, div_le_div_iff₀ (Real.exp_pos _) (pow_pos hx_pos M)]
      rw [div_le_iff₀ (by exact_mod_cast Nat.factorial_pos M : (0 : ℝ) < Nat.factorial M)] at h2
      linarith
    refine h1.trans (h3.trans_eq ?_)
    rw [mul_pow, ← Real.rpow_natCast (n ^ ε), ← Real.rpow_mul hn_pos.le, mul_comm ε (M : ℝ)]
    have hne : n ^ ((M : ℝ) * ε) ≠ 0 := (Real.rpow_pos_of_pos hn_pos _).ne'
    field_simp [hne]
    rw [← mul_pow]; norm_num
  have hpre_le : Real.log n * (n * B * Real.exp B) ≤ n ^ (4 : ℝ) := by
    have h4 : n ^ (4 : ℝ) = n * n * n * n := by
      rw [show (4 : ℝ) = ((4 : ℕ) : ℝ) by norm_num, Real.rpow_natCast]; ring
    rw [h4]
    have h1 : Real.log n * n ≤ n * n := mul_le_mul_of_nonneg_right hlog_le_n hn_pos.le
    have h2 : B * Real.exp B ≤ n * n := mul_le_mul hB_le hexpB_le (Real.exp_nonneg _) hn_pos.le
    nlinarith [mul_nonneg hlog_pos.le hn_pos.le, mul_nonneg (show 0 ≤ B by nlinarith) (Real.exp_nonneg B)]
  calc Real.log n * (n * B * Real.exp B * Real.exp (-(((k + 1 : ℕ) : ℝ) * Real.exp (-B))))
      = (Real.log n * (n * B * Real.exp B)) * Real.exp (-(((k + 1 : ℕ) : ℝ) * Real.exp (-B))) := by ring
    _ ≤ n ^ (4 : ℝ) * ((Nat.factorial M : ℝ) * 2 ^ M / n ^ ((M : ℝ) * ε)) :=
        mul_le_mul hpre_le hexp_neg_le (Real.exp_nonneg _) (Real.rpow_nonneg hn_pos.le _)
    _ = (Nat.factorial M : ℝ) * 2 ^ M / n ^ ((M : ℝ) * ε - 4) := by
        have hsub : n ^ ((M : ℝ) * ε) = n ^ (4 : ℝ) * n ^ ((M : ℝ) * ε - 4) := by
          rw [← Real.rpow_add hn_pos]; congr 1; ring
        rw [hsub]
        have hne1 : n ^ (4 : ℝ) ≠ 0 := (Real.rpow_pos_of_pos hn_pos _).ne'
        have hne2 : n ^ ((M : ℝ) * ε - 4) ≠ 0 := (Real.rpow_pos_of_pos hn_pos _).ne'
        field_simp [hne1, hne2]
    _ ≤ ε / 6 := hkpow.le

private lemma err_markov_eventually (ε : ℝ) (hε0 : 0 < ε) :
    ∀ᶠ k : ℕ in atTop,
      let n : ℝ := ((k + 2 : ℕ) : ℝ)
      Real.log n * ((1 + Real.log n) / Real.sqrt n) ≤ ε / 6 := by
  have hnat : Tendsto (fun k : ℕ => ((k + 2 : ℕ) : ℝ)) atTop atTop :=
    tendsto_natCast_atTop_atTop.comp (tendsto_add_atTop_nat 2)
  have hlog_inf : Tendsto (fun k : ℕ => Real.log ((k + 2 : ℕ) : ℝ)) atTop atTop :=
    Real.tendsto_log_atTop.comp hnat
  have hlim : Tendsto (fun k : ℕ =>
      Real.log ((k + 2 : ℕ) : ℝ) * ((1 + Real.log ((k + 2 : ℕ) : ℝ)) / Real.sqrt ((k + 2 : ℕ) : ℝ)))
      atTop (𝓝 0) := by
    have h8 : Tendsto (fun k : ℕ => (128 : ℝ) / (((k + 2 : ℕ) : ℝ) ^ (1 / 4 : ℝ))) atTop (𝓝 0) :=
      tendsto_const_nhds.div_atTop ((tendsto_rpow_atTop (by norm_num : (0 : ℝ) < 1 / 4)).comp hnat)
    refine squeeze_zero' ?_ ?_ h8
    · filter_upwards [hnat.eventually_gt_atTop (4 : ℝ)] with k hk
      have : 0 ≤ Real.log ((k + 2 : ℕ) : ℝ) := Real.log_nonneg (by linarith)
      positivity
    · filter_upwards [hlog_inf.eventually_gt_atTop (1 : ℝ), hnat.eventually_gt_atTop (4 : ℝ)] with k hklog hk4
      set n : ℝ := ((k + 2 : ℕ) : ℝ)
      have hn_pos : 0 < n := by linarith
      have hrp_pos : 0 < n ^ (1 / 8 : ℝ) := Real.rpow_pos_of_pos hn_pos _
      have hlog_le : Real.log n ≤ 8 * n ^ (1 / 8 : ℝ) := by
        have h := Real.log_le_sub_one_of_pos hrp_pos
        rw [Real.log_rpow hn_pos] at h; linarith
      have h1 : Real.log n * (1 + Real.log n) ≤ 2 * (Real.log n) ^ 2 := by nlinarith
      have h2 : (Real.log n) ^ 2 ≤ 64 * n ^ (1 / 4 : ℝ) := by
        have hsq : (n ^ (1 / 8 : ℝ)) ^ 2 = n ^ (1 / 4 : ℝ) := by
          rw [sq, ← Real.rpow_add hn_pos]; norm_num
        have hlog_nn : 0 ≤ Real.log n := by linarith
        have hsq2 : (Real.log n) ^ 2 ≤ (8 * n ^ (1 / 8 : ℝ)) ^ 2 :=
          pow_le_pow_left₀ hlog_nn hlog_le 2
        rw [mul_pow, hsq] at hsq2
        linarith
      have hrp4_pos : 0 < n ^ (1 / 4 : ℝ) := Real.rpow_pos_of_pos hn_pos _
      have hsq_sqrt : n ^ (1 / 4 : ℝ) * n ^ (1 / 4 : ℝ) = Real.sqrt n := by
        rw [← Real.rpow_add hn_pos, Real.sqrt_eq_rpow]; norm_num
      calc Real.log n * ((1 + Real.log n) / Real.sqrt n)
          = (Real.log n * (1 + Real.log n)) / Real.sqrt n := by ring
        _ ≤ (128 * n ^ (1 / 4 : ℝ)) / Real.sqrt n :=
            div_le_div_of_nonneg_right (by linarith) (Real.sqrt_nonneg _)
        _ = 128 / n ^ (1 / 4 : ℝ) := by
            rw [← hsq_sqrt, mul_div_mul_right _ _ hrp4_pos.ne']
  filter_upwards [hlim.eventually (gt_mem_nhds (by positivity : (0 : ℝ) < ε / 6))] with k hk
  exact hk.le

private lemma err_upper_tail_eventually (ε : ℝ) (hε0 : 0 < ε) (hε1 : ε < 1 / 4) :
    ∀ᶠ k : ℕ in atTop,
      let n : ℝ := ((k + 2 : ℕ) : ℝ)
      let B : ℝ := (1 - ε) * Real.log n
      Real.log n * (n * Real.log (Real.sqrt n / B) * Real.exp (Real.sqrt n) *
        ((1 + ε / 2) * Real.exp (-(ε / 2))) ^ (k + 2)) ≤ ε / 6 := by
  have hnat : Tendsto (fun k : ℕ => ((k + 2 : ℕ) : ℝ)) atTop atTop :=
    tendsto_natCast_atTop_atTop.comp (tendsto_add_atTop_nat 2)
  have hlog_inf : Tendsto (fun k : ℕ => Real.log ((k + 2 : ℕ) : ℝ)) atTop atTop :=
    Real.tendsto_log_atTop.comp hnat
  have hsqrt_inf : Tendsto (fun k : ℕ => Real.sqrt ((k + 2 : ℕ) : ℝ)) atTop atTop := by
    have : Real.sqrt = fun x => x ^ (1 / 2 : ℝ) := funext Real.sqrt_eq_rpow
    rw [this]; exact (tendsto_rpow_atTop (by norm_num)).comp hnat
  have hu_pos : 0 < ε / 2 := by linarith
  have hrho_pos : 0 < (1 + ε / 2) * Real.exp (-(ε / 2)) := by positivity
  have hrho_lt1 : (1 + ε / 2) * Real.exp (-(ε / 2)) < 1 := by
    have hlt : 1 + ε / 2 < Real.exp (ε / 2) := by linarith [Real.add_one_lt_exp hu_pos.ne']
    rw [Real.exp_neg]
    exact (mul_inv_lt_iff₀ (Real.exp_pos _)).mpr (by linarith)
  set c0 : ℝ := -Real.log ((1 + ε / 2) * Real.exp (-(ε / 2)))
  have hc0_pos : 0 < c0 := neg_pos.mpr (Real.log_neg hrho_pos hrho_lt1)
  have hlim_n : Tendsto (fun k : ℕ => (24 : ℝ) / ((c0 / 2) ^ 4 * ((k + 2 : ℕ) : ℝ))) atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop (hnat.const_mul_atTop (by positivity : 0 < (c0 / 2) ^ 4))
  filter_upwards [hnat.eventually_gt_atTop (16 : ℝ),
      hlog_inf.eventually_gt_atTop (2 : ℝ),
      hsqrt_inf.eventually_gt_atTop (2 / c0 + 4),
      hlim_n.eventually (gt_mem_nhds (by positivity : (0 : ℝ) < ε / 6))] with k hk16 hklog hksq hklim
  dsimp only
  set n : ℝ := ((k + 2 : ℕ) : ℝ)
  set B : ℝ := (1 - ε) * Real.log n
  have hn_pos : 0 < n := by linarith
  have hB_ge1 : 1 ≤ B := by nlinarith
  have hlog_le_n : Real.log n ≤ n := by linarith [Real.log_le_sub_one_of_pos hn_pos]
  have hlog_rat_le : Real.log (Real.sqrt n / B) ≤ n := by
    have h1 : Real.sqrt n / B ≤ n := by
      have hsq_le : Real.sqrt n ≤ n := by
        rw [Real.sqrt_le_left hn_pos.le]; nlinarith
      exact (div_le_self (Real.sqrt_nonneg _) hB_ge1).trans hsq_le
    have hpos : 0 < Real.sqrt n / B := by positivity
    exact (Real.log_le_sub_one_of_pos hpos).trans (by linarith)
  have hrho_pow : ((1 + ε / 2) * Real.exp (-(ε / 2))) ^ (k + 2) = Real.exp (-(c0 * n)) := by
    rw [← Real.exp_log hrho_pos, ← Real.exp_nat_mul]
    congr 1; simp only [c0, n]; ring
  have hexp_comb : Real.exp (Real.sqrt n) * Real.exp (-(c0 * n)) ≤ Real.exp (-((c0 / 2) * n)) := by
    rw [← Real.exp_add]
    apply Real.exp_le_exp.mpr
    have hsq_sq : Real.sqrt n * Real.sqrt n = n := Real.mul_self_sqrt hn_pos.le
    have h1 : Real.sqrt n ≤ (c0 / 2) * n := by
      have : 2 / c0 ≤ Real.sqrt n := by linarith
      have : 1 ≤ (c0 / 2) * Real.sqrt n := by
        have hmul := mul_le_mul_of_nonneg_left this (by positivity : 0 ≤ c0 / 2)
        have hcan : (c0 / 2) * (2 / c0) = 1 := by field_simp [hc0_pos.ne']
        linarith
      nlinarith [Real.sqrt_nonneg n]
    linarith
  have hexp_dec : Real.exp (-((c0 / 2) * n)) ≤ 24 / ((c0 / 2) * n) ^ 4 := by
    have hpos : 0 < (c0 / 2) * n := by positivity
    have h1 := Real.pow_div_factorial_le_exp ((c0 / 2) * n) hpos.le 4
    have hfac : (Nat.factorial 4 : ℝ) = 24 := by norm_num [Nat.factorial]
    rw [hfac] at h1
    rw [Real.exp_neg, inv_eq_one_div, div_le_div_iff₀ (Real.exp_pos _) (pow_pos hpos 4)]
    linarith
  have hpre_le : Real.log n * (n * Real.log (Real.sqrt n / B)) ≤ n ^ 3 := by
    have h1 : Real.log n * n ≤ n * n := mul_le_mul_of_nonneg_right hlog_le_n hn_pos.le
    have h2 : Real.log n * (n * Real.log (Real.sqrt n / B)) ≤ Real.log n * (n * n) :=
      mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hlog_rat_le hn_pos.le) (by linarith)
    nlinarith
  calc Real.log n * (n * Real.log (Real.sqrt n / B) * Real.exp (Real.sqrt n) *
          ((1 + ε / 2) * Real.exp (-(ε / 2))) ^ (k + 2))
      = (Real.log n * (n * Real.log (Real.sqrt n / B))) * (Real.exp (Real.sqrt n) * Real.exp (-(c0 * n))) := by
        rw [hrho_pow]; ring
    _ ≤ n ^ 3 * (Real.exp (Real.sqrt n) * Real.exp (-(c0 * n))) :=
        mul_le_mul_of_nonneg_right hpre_le (by positivity)
    _ ≤ n ^ 3 * (24 / ((c0 / 2) * n) ^ 4) :=
        mul_le_mul_of_nonneg_left (hexp_comb.trans hexp_dec) (by positivity)
    _ = 24 / ((c0 / 2) ^ 4 * n) := by
        rw [mul_pow]; field_simp [hn_pos.ne', hc0_pos.ne']
    _ ≤ ε / 6 := hklim.le

private lemma avg_totalManRanks_eventually (ε : ℝ) (hε0 : 0 < ε) (hε1 : ε < 1 / 4) :
    ∀ᶠ k : ℕ in atTop,
      Real.log ((k + 2 : ℕ) : ℝ) * avg (totalManRanks (n := k + 2)) / (((k + 2 : ℕ) : ℝ) ^ 2) ≤
        1 + 3 * ε := by
  have hnat : Tendsto (fun k : ℕ => ((k + 2 : ℕ) : ℝ)) atTop atTop :=
    tendsto_natCast_atTop_atTop.comp (tendsto_add_atTop_nat 2)
  have hlog_inf : Tendsto (fun k : ℕ => Real.log ((k + 2 : ℕ) : ℝ)) atTop atTop :=
    Real.tendsto_log_atTop.comp hnat
  have hlog_div_sqrt : Tendsto (fun k : ℕ => Real.log ((k + 2 : ℕ) : ℝ) / Real.sqrt ((k + 2 : ℕ) : ℝ)) atTop (𝓝 0) := by
    have h4 : Tendsto (fun k : ℕ => (4 : ℝ) / (((k + 2 : ℕ) : ℝ) ^ (1 / 4 : ℝ))) atTop (𝓝 0) :=
      tendsto_const_nhds.div_atTop ((tendsto_rpow_atTop (by norm_num : (0 : ℝ) < 1 / 4)).comp hnat)
    refine squeeze_zero (fun k => ?_) (fun k => ?_) h4
    · have : 0 ≤ Real.log ((k + 2 : ℕ) : ℝ) := Real.log_nonneg (by exact_mod_cast (by omega : 1 ≤ k + 2))
      positivity
    · have hn_pos : (0 : ℝ) < ((k + 2 : ℕ) : ℝ) := by positivity
      have hrp_pos : 0 < ((k + 2 : ℕ) : ℝ) ^ (1 / 4 : ℝ) := Real.rpow_pos_of_pos hn_pos _
      have hlog_le : Real.log ((k + 2 : ℕ) : ℝ) ≤ 4 * ((k + 2 : ℕ) : ℝ) ^ (1 / 4 : ℝ) := by
        have h := Real.log_le_sub_one_of_pos hrp_pos
        rw [Real.log_rpow hn_pos] at h; linarith
      have hrp_sq : ((k + 2 : ℕ) : ℝ) ^ (1 / 4 : ℝ) * ((k + 2 : ℕ) : ℝ) ^ (1 / 4 : ℝ) =
          Real.sqrt ((k + 2 : ℕ) : ℝ) := by
        rw [← Real.rpow_add hn_pos, Real.sqrt_eq_rpow]; norm_num
      calc Real.log ((k + 2 : ℕ) : ℝ) / Real.sqrt ((k + 2 : ℕ) : ℝ)
          ≤ (4 * ((k + 2 : ℕ) : ℝ) ^ (1 / 4 : ℝ)) / Real.sqrt ((k + 2 : ℕ) : ℝ) :=
            div_le_div_of_nonneg_right hlog_le (Real.sqrt_nonneg _)
        _ = 4 / ((k + 2 : ℕ) : ℝ) ^ (1 / 4 : ℝ) := by
            rw [← hrp_sq, mul_div_mul_right _ _ hrp_pos.ne']
  have hu_pos : 0 < ε / 2 := by linarith
  filter_upwards [hnat.eventually_gt_atTop (16 : ℝ),
      hlog_inf.eventually_gt_atTop (4 / ε + 4),
      hlog_div_sqrt.eventually (gt_mem_nhds (by positivity : (0 : ℝ) < 1 / 2)),
      err_lower_tail_eventually ε hε0 hε1,
      err_markov_eventually ε hε0,
      err_upper_tail_eventually ε hε0 hε1] with k hk16 hklog hkls h1 h2 h3
  set n : ℕ := k + 2
  have hn : 2 ≤ n := by omega
  have hn_r : (16 : ℝ) < (n : ℝ) := hk16
  have hn_pos : (0 : ℝ) < (n : ℝ) := by linarith
  have hlog_pos : 0 < Real.log (n : ℝ) := Real.log_pos (by linarith)
  set B : ℝ := (1 - ε) * Real.log (n : ℝ)
  set A : ℝ := (1 + 2 * ε) * (n : ℝ) / Real.log (n : ℝ)
  have hB_pos : 0 < B := by nlinarith
  have hA_pos : 0 < A := by positivity
  have hBC : B < Real.sqrt (n : ℝ) := by
    have h1' : Real.log (n : ℝ) < (1 / 2) * Real.sqrt (n : ℝ) :=
      (div_lt_iff₀ (Real.sqrt_pos.mpr hn_pos)).mp hkls
    nlinarith
  have hAB : (1 + ε / 2) * (n : ℝ) ≤ A * B := by
    have heq : A * B = (1 + 2 * ε) * (1 - ε) * (n : ℝ) := by
      simp only [A, B]; field_simp [hlog_pos.ne']
    rw [heq]
    have hquad : 1 + ε / 2 ≤ (1 + 2 * ε) * (1 - ε) := by nlinarith
    exact mul_le_mul_of_nonneg_right hquad hn_pos.le
  have : IsProbabilityMeasure (profMeas n) := profMeas_isProb n
  -- Pointwise decomposition of matchedY ≤ A + n * (1_{X ≤ B} + 1_{√n < X} + 1_{B ≤ X ≤ √n ∧ A ≤ Y})
  let E1 : Set (ProfSpace n) := {ω | matchedX ω ≤ B}
  let E2 : Set (ProfSpace n) := {ω | Real.sqrt (n : ℝ) < matchedX ω}
  let E3 : Set (ProfSpace n) := {ω | B ≤ matchedX ω ∧ matchedX ω ≤ Real.sqrt (n : ℝ) ∧ A ≤ matchedY ω}
  have hE1m : MeasurableSet E1 := measurableSet_le (matchedX_measurable n) measurable_const
  have hE2m : MeasurableSet E2 := measurableSet_lt measurable_const (matchedX_measurable n)
  have hE3m : MeasurableSet E3 :=
    (measurableSet_le measurable_const (matchedX_measurable n)).inter
      ((measurableSet_le (matchedX_measurable n) measurable_const).inter
        (measurableSet_le measurable_const (matchedY_measurable n)))
  have hY_le_n : ∀ ω : ProfSpace n, matchedY ω ≤ (n : ℝ) := by
    intro ω
    by_cases hcell : ω ∈ ⋃ p : Profile n, profCell p
    · rcases Set.mem_iUnion.mp hcell with ⟨p, hp⟩
      rw [matchedY_on_profCell hp]
      calc ∑ j : Fin n, (ω ((partner p).symm j, j)).2
          ≤ ∑ _j : Fin n, (1 : ℝ) := Finset.sum_le_sum fun j _ => (hp.2 j).1 ((partner p).symm j) |>.2.le
        _ = (n : ℝ) := by simp
    · have h0 : matchedY ω = 0 := by
        unfold matchedY
        refine Finset.sum_eq_zero fun p _ => Set.indicator_of_notMem (fun hp => hcell (Set.mem_iUnion.mpr ⟨p, hp⟩)) _
      rw [h0]; exact hn_pos.le
  have hpt_Y : ∀ ω : ProfSpace n,
      ENNReal.ofReal (matchedY ω) ≤
        ENNReal.ofReal A +
        ENNReal.ofReal (n : ℝ) * E1.indicator (fun _ => (1 : ℝ≥0∞)) ω +
        ENNReal.ofReal (n : ℝ) * E2.indicator (fun _ => (1 : ℝ≥0∞)) ω +
        ENNReal.ofReal (n : ℝ) * E3.indicator (fun _ => (1 : ℝ≥0∞)) ω := by
    intro ω
    by_cases hA_le : A ≤ matchedY ω
    · have hle : ENNReal.ofReal (matchedY ω) ≤ ENNReal.ofReal (n : ℝ) := ENNReal.ofReal_le_ofReal (hY_le_n ω)
      by_cases h1' : matchedX ω ≤ B
      · have h1m : E1.indicator (fun _ => (1 : ℝ≥0∞)) ω = 1 := Set.indicator_of_mem h1' (fun _ => 1)
        rw [h1m, mul_one]
        exact hle.trans (le_add_self.trans (le_self_add.trans le_self_add))
      · by_cases h2' : Real.sqrt (n : ℝ) < matchedX ω
        · have h2m : E2.indicator (fun _ => (1 : ℝ≥0∞)) ω = 1 := Set.indicator_of_mem h2' (fun _ => 1)
          rw [h2m, mul_one]
          exact hle.trans (le_add_self.trans le_self_add)
        · have h3' : ω ∈ E3 := ⟨le_of_not_ge h1', le_of_not_gt h2', hA_le⟩
          have h3m : E3.indicator (fun _ => (1 : ℝ≥0∞)) ω = 1 := Set.indicator_of_mem h3' (fun _ => 1)
          rw [h3m, mul_one]
          exact hle.trans le_add_self
    · have hle : ENNReal.ofReal (matchedY ω) ≤ ENNReal.ofReal A := ENNReal.ofReal_le_ofReal (le_of_not_ge hA_le)
      exact hle.trans (le_self_add.trans (le_self_add.trans le_self_add))
  -- Integrate hpt_Y over profMeas n!
  have hmarkov : profMeas n E2 ≤ ENNReal.ofReal ((1 + Real.log (n : ℝ)) / Real.sqrt (n : ℝ)) := by
    have hsub : E2 ⊆ {ω : ProfSpace n | ENNReal.ofReal (Real.sqrt (n : ℝ)) ≤ ENNReal.ofReal (matchedX ω)} :=
      fun ω hω => ENNReal.ofReal_le_ofReal hω.le
    have hmk := mul_meas_ge_le_lintegral₀ (μ := profMeas n)
      (ENNReal.measurable_ofReal.comp (matchedX_measurable n)).aemeasurable
      (ENNReal.ofReal (Real.sqrt (n : ℝ)))
    dsimp only [Function.comp_apply] at hmk
    rw [lintegral_matchedX] at hmk
    have hX_le : ENNReal.ofReal (avg (totalProposals (n := n)) / ((n + 1 : ℕ) : ℝ)) ≤
        ENNReal.ofReal (1 + Real.log (n : ℝ)) := by
      apply ENNReal.ofReal_le_ofReal
      have hcc := avg_totalProposals_le (n := n) (by omega)
      calc avg (totalProposals (n := n)) / ((n + 1 : ℕ) : ℝ)
          ≤ ((n : ℝ) * (1 + Real.log (n : ℝ))) / ((n + 1 : ℕ) : ℝ) :=
            div_le_div_of_nonneg_right hcc (by positivity)
        _ ≤ 1 + Real.log (n : ℝ) := by
            rw [div_le_iff₀ (by positivity)]
            have : ((n + 1 : ℕ) : ℝ) = (n : ℝ) + 1 := by push_cast; ring
            nlinarith
    have hsq_pos : 0 < Real.sqrt (n : ℝ) := Real.sqrt_pos.mpr hn_pos
    have hsq_ne0 : ENNReal.ofReal (Real.sqrt (n : ℝ)) ≠ 0 := (ENNReal.ofReal_pos.mpr hsq_pos).ne'
    have hsq_top : ENNReal.ofReal (Real.sqrt (n : ℝ)) ≠ ⊤ := ENNReal.ofReal_ne_top
    have h1' : ENNReal.ofReal (Real.sqrt (n : ℝ)) * profMeas n E2 ≤ ENNReal.ofReal (1 + Real.log (n : ℝ)) :=
      (mul_le_mul_of_nonneg_left (measure_mono hsub) bot_le).trans (hmk.trans hX_le)
    rw [ENNReal.ofReal_div_of_pos hsq_pos, ENNReal.le_div_iff_mul_le (Or.inl hsq_ne0) (Or.inl hsq_top), mul_comm]
    exact h1'
  have hE1_le := profMeas_matchedX_le hn hB_pos
  have hE3_le := profMeas_matchedY_ge hn hB_pos hBC hA_pos hu_pos hAB
  have hint_Y : ENNReal.ofReal (avg (totalManRanks (n := n)) / ((n + 1 : ℕ) : ℝ)) ≤
      ENNReal.ofReal A +
      ENNReal.ofReal (n : ℝ) * profMeas n E1 +
      ENNReal.ofReal (n : ℝ) * profMeas n E2 +
      ENNReal.ofReal (n : ℝ) * profMeas n E3 := by
    rw [← lintegral_matchedY]
    refine (lintegral_mono hpt_Y).trans_eq ?_
    have hm1 : Measurable (fun ω : ProfSpace n => ENNReal.ofReal (n : ℝ) * E1.indicator (fun _ => (1 : ℝ≥0∞)) ω) :=
      (measurable_const.indicator hE1m).const_mul _
    have hm2 : Measurable (fun ω : ProfSpace n => ENNReal.ofReal (n : ℝ) * E2.indicator (fun _ => (1 : ℝ≥0∞)) ω) :=
      (measurable_const.indicator hE2m).const_mul _
    have hm3 : Measurable (fun ω : ProfSpace n => ENNReal.ofReal (n : ℝ) * E3.indicator (fun _ => (1 : ℝ≥0∞)) ω) :=
      (measurable_const.indicator hE3m).const_mul _
    have hm01 : Measurable (fun ω : ProfSpace n =>
        ENNReal.ofReal A + ENNReal.ofReal (n : ℝ) * E1.indicator (fun _ => (1 : ℝ≥0∞)) ω) :=
      measurable_const.add hm1
    have hm012 : Measurable (fun ω : ProfSpace n =>
        ENNReal.ofReal A + ENNReal.ofReal (n : ℝ) * E1.indicator (fun _ => (1 : ℝ≥0∞)) ω +
        ENNReal.ofReal (n : ℝ) * E2.indicator (fun _ => (1 : ℝ≥0∞)) ω) :=
      hm01.add hm2
    rw [lintegral_add_left hm012, lintegral_add_left hm01, lintegral_add_left measurable_const]
    simp only [lintegral_const, Measure.restrict_apply_univ, measure_univ, one_mul, mul_one,
      lintegral_const_mul _ (measurable_const.indicator hE1m),
      lintegral_const_mul _ (measurable_const.indicator hE2m),
      lintegral_const_mul _ (measurable_const.indicator hE3m),
      lintegral_indicator hE1m, lintegral_indicator hE2m, lintegral_indicator hE3m]
  have hreal_Y : avg (totalManRanks (n := n)) / ((n + 1 : ℕ) : ℝ) ≤
      A + (n : ℝ) * ((n : ℝ) * B * Real.exp B * Real.exp (-(((k + 1 : ℕ) : ℝ) * Real.exp (-B)))) +
          (n : ℝ) * ((1 + Real.log (n : ℝ)) / Real.sqrt (n : ℝ)) +
          (n : ℝ) * ((n : ℝ) * Real.log (Real.sqrt (n : ℝ) / B) * Real.exp (Real.sqrt (n : ℝ)) *
            ((1 + ε / 2) * Real.exp (-(ε / 2))) ^ n) := by
    have hbound : ENNReal.ofReal (avg (totalManRanks (n := n)) / ((n + 1 : ℕ) : ℝ)) ≤
        ENNReal.ofReal (A +
          (n : ℝ) * ((n : ℝ) * B * Real.exp B * Real.exp (-(((k + 1 : ℕ) : ℝ) * Real.exp (-B)))) +
          (n : ℝ) * ((1 + Real.log (n : ℝ)) / Real.sqrt (n : ℝ)) +
          (n : ℝ) * ((n : ℝ) * Real.log (Real.sqrt (n : ℝ) / B) * Real.exp (Real.sqrt (n : ℝ)) *
            ((1 + ε / 2) * Real.exp (-(ε / 2))) ^ n)) := by
      have hnn1 : 0 ≤ (n : ℝ) * B * Real.exp B * Real.exp (-(((k + 1 : ℕ) : ℝ) * Real.exp (-B))) := by positivity
      have hnn2 : 0 ≤ (1 + Real.log (n : ℝ)) / Real.sqrt (n : ℝ) := by positivity
      have hnn3 : 0 ≤ (n : ℝ) * Real.log (Real.sqrt (n : ℝ) / B) * Real.exp (Real.sqrt (n : ℝ)) *
          ((1 + ε / 2) * Real.exp (-(ε / 2))) ^ n := by
        have h1' : 0 ≤ Real.log (Real.sqrt (n : ℝ) / B) := Real.log_nonneg ((one_le_div hB_pos).mpr hBC.le)
        positivity
      rw [ENNReal.ofReal_add (by positivity) (by positivity),
          ENNReal.ofReal_add (by positivity) (by positivity),
          ENNReal.ofReal_add hA_pos.le (by positivity),
          ENNReal.ofReal_mul hn_pos.le, ENNReal.ofReal_mul hn_pos.le, ENNReal.ofReal_mul hn_pos.le]
      exact hint_Y.trans (add_le_add (add_le_add (add_le_add le_rfl
        (mul_le_mul_of_nonneg_left hE1_le bot_le))
        (mul_le_mul_of_nonneg_left hmarkov bot_le))
        (mul_le_mul_of_nonneg_left hE3_le bot_le))
    exact (ENNReal.ofReal_le_ofReal_iff (by
      have h1' : 0 ≤ Real.log (Real.sqrt (n : ℝ) / B) := Real.log_nonneg ((one_le_div hB_pos).mpr hBC.le)
      positivity)).mp hbound
  -- Multiply by ((n + 1) * log n) / n^2!
  have hratio_le : ((n + 1 : ℕ) : ℝ) / (n : ℝ) ≤ 1 + ε / 4 := by
    rw [div_le_iff₀ hn_pos]
    have : ((n + 1 : ℕ) : ℝ) = (n : ℝ) + 1 := by push_cast; ring
    have : 4 / ε < (n : ℝ) := by linarith [Real.log_le_sub_one_of_pos hn_pos]
    have : 4 < (n : ℝ) * ε := (div_lt_iff₀ hε0).mp this
    nlinarith
  have hmul_log : Real.log (n : ℝ) / (n : ℝ) * (avg (totalManRanks (n := n)) / ((n + 1 : ℕ) : ℝ)) ≤
      1 + 2 * ε + ε / 2 := by
    have hstep := mul_le_mul_of_nonneg_left hreal_Y (div_nonneg hlog_pos.le hn_pos.le)
    have hA_term : Real.log (n : ℝ) / (n : ℝ) * A = 1 + 2 * ε := by
      simp only [A]; field_simp [hn_pos.ne', hlog_pos.ne']
    have h1' : Real.log (n : ℝ) / (n : ℝ) *
        ((n : ℝ) * ((n : ℝ) * B * Real.exp B * Real.exp (-(((k + 1 : ℕ) : ℝ) * Real.exp (-B))))) =
        Real.log (n : ℝ) * ((n : ℝ) * B * Real.exp B * Real.exp (-(((k + 1 : ℕ) : ℝ) * Real.exp (-B)))) := by
      field_simp [hn_pos.ne']
    have h2' : Real.log (n : ℝ) / (n : ℝ) * ((n : ℝ) * ((1 + Real.log (n : ℝ)) / Real.sqrt (n : ℝ))) =
        Real.log (n : ℝ) * ((1 + Real.log (n : ℝ)) / Real.sqrt (n : ℝ)) := by
      field_simp [hn_pos.ne']
    have h3' : Real.log (n : ℝ) / (n : ℝ) *
        ((n : ℝ) * ((n : ℝ) * Real.log (Real.sqrt (n : ℝ) / B) * Real.exp (Real.sqrt (n : ℝ)) *
          ((1 + ε / 2) * Real.exp (-(ε / 2))) ^ n)) =
        Real.log (n : ℝ) * ((n : ℝ) * Real.log (Real.sqrt (n : ℝ) / B) * Real.exp (Real.sqrt (n : ℝ)) *
          ((1 + ε / 2) * Real.exp (-(ε / 2))) ^ n) := by
      field_simp [hn_pos.ne']
    rw [mul_add, mul_add, mul_add, hA_term, h1', h2', h3'] at hstep
    linarith
  have hfinal_eq : Real.log (n : ℝ) * avg (totalManRanks (n := n)) / ((n : ℝ) ^ 2) =
      (((n + 1 : ℕ) : ℝ) / (n : ℝ)) * (Real.log (n : ℝ) / (n : ℝ) * (avg (totalManRanks (n := n)) / ((n + 1 : ℕ) : ℝ))) := by
    have hnp1_ne : ((n + 1 : ℕ) : ℝ) ≠ 0 := by positivity
    field_simp [hn_pos.ne', hnp1_ne]
  rw [hfinal_eq]
  have hnn_avg : 0 ≤ Real.log (n : ℝ) / (n : ℝ) * (avg (totalManRanks (n := n)) / ((n + 1 : ℕ) : ℝ)) := by
    have h1' : 0 ≤ avg (totalManRanks (n := n)) :=
      div_nonneg (Finset.sum_nonneg fun p _ => Finset.sum_nonneg fun j _ => Nat.cast_nonneg _) (Nat.cast_nonneg _)
    positivity
  calc (((n + 1 : ℕ) : ℝ) / (n : ℝ)) *
        (Real.log (n : ℝ) / (n : ℝ) * (avg (totalManRanks (n := n)) / ((n + 1 : ℕ) : ℝ)))
      ≤ (1 + ε / 4) * (1 + 2 * ε + ε / 2) :=
        mul_le_mul hratio_le hmul_log hnn_avg (by linarith)
    _ ≤ 1 + 3 * ε := by nlinarith

private lemma main_H3 : OMA.R_mo_373240_R1.H3 := by
  intro c hc δ hδ
  have hnat : Tendsto (fun k : ℕ => ((k + 2 : ℕ) : ℝ)) atTop atTop :=
    tendsto_natCast_atTop_atTop.comp (tendsto_add_atTop_nat 2)
  have hlog_inf : Tendsto (fun k : ℕ => Real.log ((k + 2 : ℕ) : ℝ)) atTop atTop :=
    Real.tendsto_log_atTop.comp hnat
  have hlog_div_n : Tendsto (fun k : ℕ => Real.log ((k + 2 : ℕ) : ℝ) / ((k + 2 : ℕ) : ℝ)) atTop (𝓝 0) := by
    have hsq : Tendsto (fun k : ℕ => (2 : ℝ) / Real.sqrt ((k + 2 : ℕ) : ℝ)) atTop (𝓝 0) := by
      have hsr : Tendsto Real.sqrt atTop atTop := by
        have : Real.sqrt = fun x => x ^ (1 / 2 : ℝ) := funext Real.sqrt_eq_rpow
        rw [this]; exact tendsto_rpow_atTop (by norm_num)
      exact tendsto_const_nhds.div_atTop (hsr.comp hnat)
    refine squeeze_zero (fun k => ?_) (fun k => ?_) hsq
    · have : 0 ≤ Real.log ((k + 2 : ℕ) : ℝ) := Real.log_nonneg (by exact_mod_cast (by omega : 1 ≤ k + 2))
      positivity
    · have hn_pos : (0 : ℝ) < ((k + 2 : ℕ) : ℝ) := by positivity
      have hsr_pos : (0 : ℝ) < Real.sqrt ((k + 2 : ℕ) : ℝ) := Real.sqrt_pos.mpr hn_pos
      have hlog_le : Real.log ((k + 2 : ℕ) : ℝ) ≤ 2 * Real.sqrt ((k + 2 : ℕ) : ℝ) := by
        have h := Real.log_le_sub_one_of_pos hsr_pos
        rw [Real.log_sqrt hn_pos.le] at h; linarith
      have hsq2 : Real.sqrt ((k + 2 : ℕ) : ℝ) * Real.sqrt ((k + 2 : ℕ) : ℝ) = ((k + 2 : ℕ) : ℝ) :=
        Real.mul_self_sqrt hn_pos.le
      calc Real.log ((k + 2 : ℕ) : ℝ) / ((k + 2 : ℕ) : ℝ)
          ≤ (2 * Real.sqrt ((k + 2 : ℕ) : ℝ)) / ((k + 2 : ℕ) : ℝ) :=
            div_le_div_of_nonneg_right hlog_le hn_pos.le
        _ = 2 / Real.sqrt ((k + 2 : ℕ) : ℝ) := by field_simp [hn_pos.ne', hsr_pos.ne']; linarith
  -- Choose small η ∈ (0, 1/8) so that (3/16 * exp(-2c) - δ) * (4/3 + η) ≤ (exp(-2c) - η) * (1/2 - η)^2
  set E : ℝ := Real.exp (-(2 * c))
  have hE_pos : 0 < E := Real.exp_pos _
  have hE_le1 : E ≤ 1 := Real.exp_le_one_iff.mpr (by linarith)
  set η : ℝ := min (1 / 16) (min (δ / 4) (E / 4))
  have hη_pos : 0 < η := lt_min (by norm_num) (lt_min (by linarith) (by linarith))
  have hη_le16 : η ≤ 1 / 16 := min_le_left _ _
  have hη_leδ : η ≤ δ / 4 := (min_le_right _ _).trans (min_le_left _ _)
  have hη_leE : η ≤ E / 4 := (min_le_right _ _).trans (min_le_right _ _)
  set ε : ℝ := min (1 / 8) (η / 2)
  have hε0 : 0 < ε := lt_min (by norm_num) (by linarith)
  have hε1 : ε < 1 / 4 := lt_of_le_of_lt (min_le_left _ _) (by norm_num)
  have hε_le : ε ≤ η / 2 := min_le_right _ _
  filter_upwards [energy_pos_eventually,
      eigen_pow_tendsto c hc η hη_pos,
      avg_totalManRanks_eventually ε hε0 hε1,
      hnat.eventually_gt_atTop (256 / η),
      hlog_inf.eventually_gt_atTop (32 / η),
      hlog_div_n.eventually (gt_mem_nhds (by positivity : (0 : ℝ) < η / 32))] with k hk_pos hk_eig hk_man hk_n hk_log hk_ldn
  refine ⟨hk_pos, ?_⟩
  have hE_upper : energy k ≤ 4 / 3 + η := by
    refine (energy_upper k).trans ?_
    have hn_pos : (0 : ℝ) < ((k + 2 : ℕ) : ℝ) := by positivity
    have h1 : 256 / ((k + 2 : ℕ) : ℝ) ≤ η := by
      rw [div_le_iff₀ hn_pos]
      have := (div_lt_iff₀ hη_pos).mp hk_n
      linarith
    linarith
  have hmass_ge : 1 / 2 - η ≤ mass k := by
    have hm := mass_lower_bound k
    have hn_pos : (0 : ℝ) < ((k + 2 : ℕ) : ℝ) := by positivity
    have hlog_pos : 0 < Real.log ((k + 2 : ℕ) : ℝ) := by
      have : 0 < 32 / η := by positivity
      linarith
    have hprop : avg (totalProposals (n := k + 2)) / (((k + 2 : ℕ) : ℝ) * Real.log ((k + 2 : ℕ) : ℝ)) ≤
        1 + 1 / Real.log ((k + 2 : ℕ) : ℝ) := by
      have hcc := avg_totalProposals_le (n := k + 2) (by omega)
      calc avg (totalProposals (n := k + 2)) / (((k + 2 : ℕ) : ℝ) * Real.log ((k + 2 : ℕ) : ℝ))
          ≤ (((k + 2 : ℕ) : ℝ) * (1 + Real.log ((k + 2 : ℕ) : ℝ))) /
              (((k + 2 : ℕ) : ℝ) * Real.log ((k + 2 : ℕ) : ℝ)) :=
            div_le_div_of_nonneg_right hcc (by positivity)
        _ = 1 + 1 / Real.log ((k + 2 : ℕ) : ℝ) := by
            field_simp [hn_pos.ne', hlog_pos.ne']; ring
    have hman' : Real.log ((k + 2 : ℕ) : ℝ) * avg (totalManRanks (n := k + 2)) /
        (((k + 2 : ℕ) : ℝ) * ((k + 2 : ℕ) : ℝ)) ≤ 1 + 3 * ε := by
      simpa [sq] using hk_man
    have h1log : 1 / Real.log ((k + 2 : ℕ) : ℝ) ≤ η / 32 := by
      rw [div_le_iff₀ hlog_pos]
      have := (div_lt_iff₀ hη_pos).mp hk_log
      linarith
    have h4log : 4 / Real.log ((k + 2 : ℕ) : ℝ) ≤ η / 8 := by
      have : 4 / Real.log ((k + 2 : ℕ) : ℝ) = 4 * (1 / Real.log ((k + 2 : ℕ) : ℝ)) := by ring
      linarith
    have h4ldn : 4 * Real.log ((k + 2 : ℕ) : ℝ) / ((k + 2 : ℕ) : ℝ) ≤ η / 8 := by
      have : 4 * Real.log ((k + 2 : ℕ) : ℝ) / ((k + 2 : ℕ) : ℝ) =
          4 * (Real.log ((k + 2 : ℕ) : ℝ) / ((k + 2 : ℕ) : ℝ)) := by ring
      linarith
    linarith
  have hmass_nn : 0 ≤ 1 / 2 - η := by linarith
  have heig_nn : 0 ≤ E - η := by linarith
  have hprod_ge : (E - η) * (1 / 2 - η) ^ 2 ≤ eigen k ^ (2 * (ticks (k + 2) c / 2)) * mass k ^ 2 := by
    have hmsq : (1 / 2 - η) ^ 2 ≤ mass k ^ 2 :=
      pow_le_pow_left₀ hmass_nn hmass_ge 2
    exact mul_le_mul hk_eig hmsq (sq_nonneg _) (le_trans heig_nn hk_eig)
  have halg : (3 / 16 * E - δ) * energy k ≤ (E - η) * (1 / 2 - η) ^ 2 := by
    by_cases hneg : 3 / 16 * E - δ ≤ 0
    · exact le_trans (mul_nonpos_of_nonpos_of_nonneg hneg hk_pos.le) (mul_nonneg heig_nn (sq_nonneg _))
    · push Not at hneg
      have h1 : (3 / 16 * E - δ) * energy k ≤ (3 / 16 * E - δ) * (4 / 3 + η) :=
        mul_le_mul_of_nonneg_left hE_upper hneg.le
      refine h1.trans ?_
      -- Compare (3/16 E - δ)(4/3 + η) = E/4 + 3/16 E η - 4/3 δ - δ η
      -- with (E - η)(1/4 - η + η^2) = E/4 - E η + E η^2 - η/4 + η^2 - η^3
      -- Difference RHS - LHS = 4/3 δ + δ η - 19/16 E η - η/4 + E η^2 + η^2 - η^3
      -- Since E ≤ 1 and η ≤ δ/4 and η ≤ 1/16: 19/16 E η + η/4 + η^3 ≤ (19/16 + 1/4 + 1/256) η ≤ 2 η ≤ δ/2 < 4/3 δ!
      have hcube : η ^ 3 ≤ η / 16 := by nlinarith [sq_nonneg η]
      nlinarith [sq_nonneg η, mul_nonneg hE_pos.le (sq_nonneg η), mul_nonneg hδ.le hη_pos.le]
  exact halg.trans hprod_ge

end OMA.Proof_mo_373240_R1_H3

theorem OMA.solution : OMA.R_mo_373240_R1.H3 :=
  OMA.Proof_mo_373240_R1_H3.main_H3
