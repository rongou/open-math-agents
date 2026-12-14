import OMAStatements.S_erdos_620

/-!
# Root Reduction of Erdős Problem #620 (Erdős–Rogers Problem, 1962)

Decomposes `OMA.S_erdos_620.main`:
  `(fun n : ℕ => (f n : ℝ)) =Θ[atTop] (fun n : ℕ => Real.sqrt ((n : ℝ) * Real.log n))`
into its two exact asymptotic halves:

- `H1` (Lower bound, Ω(√(n log n))): Every `K₄`-free graph on `n` vertices contains a
  triangle-free induced subgraph of size at least `c * √(n log n)` (Joret–Micek–Reed–Smid 2021,
  *Electron. J. Combin.* 28(3), #P3.51, arXiv:2006.11353).
- `H2` (Upper bound, O(√(n log n))): For all sufficiently large `n`, there exists a `K₄`-free
  graph on `n` vertices in which every triangle-free induced subgraph has size at most
  `C * √(n log n)` (Morris–Sahasrabudhe–Verstraëte, July 2026, arXiv:2607.16118).
-/

namespace OMA.R_erdos_620_R1

open Filter Asymptotics OMA.S_erdos_620

/-- Lower bound: every `K₄`-free graph on `n` vertices has a triangle-free induced subgraph
of size at least `c * √(n log n)`. -/
def H1 : Prop :=
  ∃ c : ℝ, 0 < c ∧ ∃ N₀ : ℕ, ∀ n : ℕ, N₀ ≤ n →
    ∀ G : SimpleGraph (Fin n), G.CliqueFree 4 →
      ∃ s : Finset (Fin n), IsTriangleFreeSet G s ∧ c * Real.sqrt ((n : ℝ) * Real.log n) ≤ (s.card : ℝ)

/-- Upper bound: for all sufficiently large `n`, there exists a `K₄`-free graph on `n` vertices
in which every triangle-free induced subgraph has size at most `C * √(n log n)`. -/
def H2 : Prop :=
  ∃ C : ℝ, 0 < C ∧ ∃ N₀ : ℕ, ∀ n : ℕ, N₀ ≤ n →
    ∃ G : SimpleGraph (Fin n), G.CliqueFree 4 ∧
      ∀ s : Finset (Fin n), IsTriangleFreeSet G s → (s.card : ℝ) ≤ C * Real.sqrt ((n : ℝ) * Real.log n)

section Proof

private lemma bddAbove_f_set (n : ℕ) :
    BddAbove {m : ℕ | ∀ G : SimpleGraph (Fin n), G.CliqueFree 4 →
      ∃ s : Finset (Fin n), s.card = m ∧ IsTriangleFreeSet G s} := by
  refine ⟨n, fun m hm => ?_⟩
  obtain ⟨s, rfl, _⟩ := hm ⊥ (fun t ht => by
    have hcard : t.card = 4 := ht.card_eq
    have h2 : 1 < t.card := by omega
    obtain ⟨u, hu, v, hv, huv⟩ := Finset.one_lt_card.mp h2
    exact ht.1 hu hv huv)
  exact s.card_le_univ.trans_eq (Fintype.card_fin n)

private lemma le_f_of_forall {n m : ℕ}
    (h : ∀ G : SimpleGraph (Fin n), G.CliqueFree 4 →
      ∃ s : Finset (Fin n), IsTriangleFreeSet G s ∧ m ≤ s.card) :
    m ≤ f n := by
  refine le_csSup (bddAbove_f_set n) ?_
  intro G hG
  obtain ⟨s, htf, hle⟩ := h G hG
  obtain ⟨t, hts, hcard⟩ := Finset.exists_subset_card_eq hle
  exact ⟨t, hcard, fun u hu => htf u (hu.trans hts)⟩

private lemma f_le_of_exists {n M : ℕ}
    (h : ∃ G : SimpleGraph (Fin n), G.CliqueFree 4 ∧
      ∀ s : Finset (Fin n), IsTriangleFreeSet G s → s.card ≤ M) :
    f n ≤ M := by
  obtain ⟨G, hG, hbound⟩ := h
  refine csSup_le ?_ ?_
  · refine ⟨0, fun G' _ => ⟨∅, rfl, fun t ht => ?_⟩⟩
    rw [Finset.subset_empty.mp ht]
    intro h3
    have := h3.card_eq
    simp at this
  · intro m hm
    obtain ⟨s, rfl, htf⟩ := hm G hG
    exact hbound s htf

theorem main : H1 → H2 → type_of% @OMA.S_erdos_620.main := by
  rintro ⟨c, hc, N₁, hlow⟩ ⟨C, hC, N₂, hhigh⟩
  constructor
  · rw [Asymptotics.isBigO_iff]
    refine ⟨C, Filter.eventually_atTop.mpr ⟨max N₂ 2, fun n hn => ?_⟩⟩
    have hn2 : 2 ≤ n := le_trans (le_max_right _ _) hn
    have hlog : 0 < Real.log (n : ℝ) := Real.log_pos (by exact_mod_cast (show 1 < n by omega))
    have hsqrt_nn : 0 ≤ Real.sqrt ((n : ℝ) * Real.log (n : ℝ)) := Real.sqrt_nonneg _
    rw [Real.norm_of_nonneg (Nat.cast_nonneg _), Real.norm_of_nonneg hsqrt_nn]
    obtain ⟨G, hG, hbound⟩ := hhigh n (le_trans (le_max_left _ _) hn)
    have hle_fl : f n ≤ ⌊C * Real.sqrt ((n : ℝ) * Real.log (n : ℝ))⌋₊ :=
      f_le_of_exists ⟨G, hG, fun s hs => Nat.le_floor (hbound s hs)⟩
    exact (Nat.cast_le.mpr hle_fl).trans (Nat.floor_le (by positivity))
  · rw [Asymptotics.isBigO_iff]
    obtain ⟨N₃, hN₃⟩ : ∃ N₃ : ℕ, ∀ n : ℕ, N₃ ≤ n → 2 ≤ c * Real.sqrt ((n : ℝ) * Real.log (n : ℝ)) := by
      refine ⟨max 3 ⌈(2 / c) ^ 2⌉₊, fun n hn => ?_⟩
      have hn3 : 3 ≤ n := le_trans (le_max_left _ _) hn
      have hlog1 : 1 ≤ Real.log (n : ℝ) := by
        have hn3' : (3 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn3
        have h1 : Real.exp 1 ≤ (n : ℝ) := Real.exp_one_lt_d9.le.trans (by linarith)
        exact (Real.le_log_iff_exp_le (by positivity)).mpr h1
      have hsq : (2 / c) ^ 2 ≤ (n : ℝ) * Real.log (n : ℝ) := by
        have h1 : (2 / c) ^ 2 ≤ (n : ℝ) := (Nat.le_ceil _).trans (by exact_mod_cast le_trans (le_max_right _ _) hn)
        nlinarith [show (0 : ℝ) ≤ (n : ℝ) by positivity]
      have hrt : 2 / c ≤ Real.sqrt ((n : ℝ) * Real.log (n : ℝ)) := by
        rw [← Real.sqrt_sq (by positivity : 0 ≤ 2 / c)]
        exact Real.sqrt_le_sqrt hsq
      calc (2 : ℝ) = c * (2 / c) := by field_simp [hc.ne']
        _ ≤ c * Real.sqrt ((n : ℝ) * Real.log (n : ℝ)) := mul_le_mul_of_nonneg_left hrt hc.le
    refine ⟨2 / c, Filter.eventually_atTop.mpr ⟨max N₁ N₃, fun n hn => ?_⟩⟩
    have hsqrt_nn : 0 ≤ Real.sqrt ((n : ℝ) * Real.log (n : ℝ)) := Real.sqrt_nonneg _
    rw [Real.norm_of_nonneg hsqrt_nn, Real.norm_of_nonneg (Nat.cast_nonneg _)]
    have hge2 := hN₃ n (le_trans (le_max_right _ _) hn)
    have hm_le : ⌊c * Real.sqrt ((n : ℝ) * Real.log (n : ℝ))⌋₊ ≤ f n :=
      le_f_of_forall fun G hG => by
        obtain ⟨s, htf, hcard⟩ := hlow n (le_trans (le_max_left _ _) hn) G hG
        exact ⟨s, htf, Nat.floor_le_of_le hcard⟩
    have hfl_ge : (c / 2) * Real.sqrt ((n : ℝ) * Real.log (n : ℝ)) ≤
        (⌊c * Real.sqrt ((n : ℝ) * Real.log (n : ℝ))⌋₊ : ℝ) := by
      have hsub := Nat.sub_one_lt_floor (c * Real.sqrt ((n : ℝ) * Real.log (n : ℝ)))
      linarith
    have hf_ge : (c / 2) * Real.sqrt ((n : ℝ) * Real.log (n : ℝ)) ≤ (f n : ℝ) :=
      hfl_ge.trans (Nat.cast_le.mpr hm_le)
    calc Real.sqrt ((n : ℝ) * Real.log (n : ℝ))
        = (2 / c) * ((c / 2) * Real.sqrt ((n : ℝ) * Real.log (n : ℝ))) := by field_simp [hc.ne']
      _ ≤ (2 / c) * (f n : ℝ) := mul_le_mul_of_nonneg_left hf_ge (by positivity)

end Proof

end OMA.R_erdos_620_R1
