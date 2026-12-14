import OMAReductions.R_opg_caccetta_haggkvist_conjecture_R2

/-!
# Caccetta–Häggkvist Conjecture: Punctured-Ball Harmonic Growth & Strong-Induction Reduction

-- Credit: @jrobert1430-cyber

This file formalizes three elementary, self-contained all-orders results toward the
Caccetta–Häggkvist conjecture and uses them to unconditionally eliminate four dense regimes
from `OMA.R_opg_caccetta_haggkvist_conjecture_R2.H2` (`2 * r < |V|` of Caccetta–Häggkvist):

1. **Lemma 0 (`abcgz_cycle_le_two_phi`)**: Self-contained proof of the non-uniform harmonic
   girth theorem of Aharoni–Berger–Chudnovsky–Guo–Zerbib (SIAM J. Discrete Math., 2023,
   Theorem 2.2): every finite nonempty loopless sinkless digraph `D` contains a directed cycle
   of length `k` satisfying `2 ≤ k ≤ 2 * ∑ v, 1 / (outdegree D v + 1)`.
2. **Theorem 1 (`ch_of_harmonic_balls`) & Theorem 2 (`exact_harmonic_girth_bound`)**: Applying
   Lemma 0 inside punctured out-balls `B_{m-1}^+(v)` together with opposite-ball separation
   yields the exact rational ball-growth lower bound `|B_m^+(v)| ≥ yHarmonic ((k+1)/2) m * r`.
   As immediate corollaries:
   - **`ch_seven_le_three_seventeenths`**: `3 * (n - 1) ≤ 17 * r` forces a directed cycle of
     length `≤ 7` (`ch(7) ≤ 3/17 ≈ 0.17647`).
   - **`exact_harmonic_girth_bound`**: for every loopless digraph with minimum outdegree `≥ r`
     and no directed cycle shorter than `g ≥ 4`,
     `g < (n - 1) / r + 2 * H_{⌊g/2⌋} - (if g % 2 = 0 then 3/2 else 1)`.
3. **Theorem 3 (`ch_of_strong_induction_harmonic`)**: Combining punctured-ball harmonic growth
   with strong induction on vertex order `n` yields exact rational all-orders bounds:
   - **`ch_seven_le_3467_20000`**: `3467 * n ≤ 20000 * r` forces a directed cycle of length `≤ 7`
     (`ch(7) ≤ 3467/20000 = 0.17335`, purely elementary).
   - **`ch_three_le_191_500`**: `191 * n ≤ 500 * r` forces a directed cycle of length `≤ 3`.
   - **`ch_four_le_293_1000`**: `293 * n ≤ 1000 * r` forces a directed cycle of length `≤ 4`.
   - **`ch_five_le_2417_10000`**: `2417 * n ≤ 10000 * r` forces a directed cycle of length `≤ 5`.

In the reduction `main : H1 → H2 → OMA.R_opg_caccetta_haggkvist_conjecture_R2.H2`,
the regimes `r = 1`, `191n ≤ 500r` (inside `⌈n/r⌉ = 3`), `293n ≤ 1000r` (inside
`⌈n/r⌉ = 4`), and `2417n ≤ 10000r` (inside `⌈n/r⌉ = 5`) are proved unconditionally.
* `H1`: Remaining small-girth bands `3 ≤ ⌈n/r⌉ ≤ 5` strictly outside the eliminated regions,
  with `2 ≤ r`.
* `H2`: Higher-girth regime `5r < n` (i.e. `6 ≤ ⌈n/r⌉`), with `2 ≤ r`.
-/

-- Credit: @jrobert1430-cyber

namespace OMA.R_opg_caccetta_haggkvist_conjecture_R2_H2_R2

open Finset Function
open OMA.S_opg_caccetta_haggkvist_conjecture

/-! ### Part 1: Basic Digraph & Closed-Walk Cycle Extraction -/

private theorem map_cycle {V W : Type} {G : Digraph V} {D : Digraph W} {k : ℕ}
    (f : V → W) (hf : Injective f) (hmap : ∀ u v, G.Adj u v → D.Adj (f u) (f v))
    (hc : HasDirectedCycleOfLength G k) : HasDirectedCycleOfLength D k := by
  obtain ⟨hk, c, hc, he⟩ := hc
  exact ⟨hk, f ∘ c, hf.comp hc, fun i => hmap _ _ (he i)⟩

private theorem digon {V : Type} {G : Digraph V} {u v : V}
    (hne : u ≠ v) (huv : G.Adj u v) (hvu : G.Adj v u) :
    HasDirectedCycleOfLength G 2 := by
  let c : Fin 2 → V := ![u, v]
  have h0 : (finRotate 2) 0 = 1 := by decide
  have h1 : (finRotate 2) 1 = 0 := by decide
  refine ⟨by decide, c, ?_, ?_⟩
  · intro i j h
    fin_cases i <;> fin_cases j <;> simp_all [c]
  · intro i
    fin_cases i
    · change G.Adj (c 0) (c ((finRotate 2) 0))
      simpa [c, h0] using huv
    · change G.Adj (c 1) (c ((finRotate 2) 1))
      simpa [c, h1] using hvu

private theorem cycle_of_successor {V : Type} [Fintype V] [Nonempty V] (G : Digraph V)
    (hl : ∀ v, ¬ G.Adj v v) (f : V → V) (hf : ∀ v, G.Adj v (f v)) :
    ∃ k, k ≤ Fintype.card V ∧ HasDirectedCycleOfLength G k := by
  classical
  let start : V := Classical.choice inferInstance
  have repeated : ∃ i j : ℕ, i < j ∧ f^[i] start = f^[j] start := by
    have h : ¬ Injective (fun n : ℕ => f^[n] start) := not_injective_infinite_finite _
    unfold Injective at h
    push Not at h
    obtain ⟨i, j, e, hn⟩ := h
    rcases lt_or_gt_of_ne hn with hlt | hlt
    · exact ⟨i, j, hlt, e⟩
    · exact ⟨j, i, hlt, e.symm⟩
  obtain ⟨i, j, hij, heq⟩ := repeated
  let x := f^[i] start
  have hp : IsPeriodicPt f (j - i) x := by
    change f^[j - i] (f^[i] start) = f^[i] start
    rw [← iterate_add_apply, Nat.sub_add_cancel hij.le]
    exact heq.symm
  let k := minimalPeriod f x
  have hk : 0 < k := IsPeriodicPt.minimalPeriod_pos (Nat.sub_pos_of_lt hij) hp
  have hper : f^[k] x = x := isPeriodicPt_minimalPeriod f x
  have hk2 : 2 ≤ k := by
    by_contra! h
    have he : k = 1 := by omega
    have he' : f x = x := by simpa [he] using hper
    exact hl x (by simpa only [he'] using hf x)
  let c (i : Fin k) := f^[i.val] x
  refine ⟨k, minimalPeriod_le_card, hk2, c, ?_, ?_⟩
  · intro a b e
    exact Fin.ext (iterate_injOn_Iio_minimalPeriod a.isLt b.isLt e)
  · intro a
    let _ := a.neZero
    have next : (finRotate k a).val = (a.val + 1) % k := by
      rw [finRotate_apply, Fin.val_add, Fin.val_one', Nat.add_mod_mod]
    change G.Adj (f^[a.val] x) (f^[(finRotate k a).val] x)
    rw [next]
    by_cases he : a.val + 1 < k
    · rw [Nat.mod_eq_of_lt he, iterate_succ_apply']
      exact hf _
    · have he' : a.val + 1 = k := by have := a.isLt; omega
      rw [he', Nat.mod_self, iterate_zero_apply]
      have hx : f (f^[a.val] x) = x :=
        (iterate_succ_apply' (f := f) a.val x).symm.trans (by
          change f^[a.val + 1] x = x
          rwa [he'])
      simpa only [hx] using hf (f^[a.val] x)

private theorem cycle_of_closed_walk {V : Type} (G : Digraph V) (hl : ∀ v, ¬ G.Adj v v) :
    ∀ (l : ℕ), 1 ≤ l →
      ∀ (p : Fin (l + 1) → V), p 0 = p (Fin.last l) →
        (∀ i : Fin l, G.Adj (p i.castSucc) (p i.succ)) →
        ∃ k, k ≤ l ∧ HasDirectedCycleOfLength G k := by
  intro l
  induction l using Nat.strong_induction_on with
  | h l ih =>
    intro hl1 p hclosed hadj
    have hl2 : 2 ≤ l := by
      by_contra! hlt
      have heq : l = 1 := by omega
      subst heq
      have hstep := hadj ⟨0, by omega⟩
      have h01 : p 0 = p (Fin.last 1) := hclosed
      exact hl (p 0) (by simpa [h01] using hstep)
    let c : Fin l → V := fun i => p i.castSucc
    by_cases hinj : Injective c
    · refine ⟨l, le_rfl, hl2, c, hinj, ?_⟩
      intro i
      let _ := i.neZero
      have hrot : (finRotate l i).val = (i.val + 1) % l := by
        rw [finRotate_apply, Fin.val_add, Fin.val_one', Nat.add_mod_mod]
      by_cases hlt : i.val + 1 < l
      · have hval : (finRotate l i).val = i.val + 1 := by
          rw [hrot, Nat.mod_eq_of_lt hlt]
        have heq : (finRotate l i).castSucc = i.succ := by
          ext; exact hval
        change G.Adj (p i.castSucc) (p (finRotate l i).castSucc)
        rw [heq]
        exact hadj i
      · have heql : i.val + 1 = l := by have := i.isLt; omega
        have hval : (finRotate l i).val = 0 := by
          rw [hrot, heql, Nat.mod_self]
        have h0 : (finRotate l i).castSucc = 0 := by
          ext; exact hval
        have hlast : i.succ = Fin.last l := by
          ext; simp [heql]
        change G.Adj (p i.castSucc) (p (finRotate l i).castSucc)
        rw [h0, hclosed, ← hlast]
        exact hadj i
    · unfold Injective at hinj
      push Not at hinj
      obtain ⟨i, j, hij_eq, hij_ne⟩ := hinj
      have hlt_or : i.val < j.val ∨ j.val < i.val := by
        rcases lt_or_gt_of_ne (fun h => hij_ne (Fin.ext h)) with h | h
        · exact Or.inl h
        · exact Or.inr h
      obtain ⟨a, b, hab_lt, hab_eq⟩ : ∃ a b : Fin l, a.val < b.val ∧ p a.castSucc = p b.castSucc := by
        rcases hlt_or with h | h
        · exact ⟨i, j, h, hij_eq⟩
        · exact ⟨j, i, h, hij_eq.symm⟩
      let l' := b.val - a.val
      have hl'_pos : 1 ≤ l' := by omega
      have hl'_lt : l' < l := by have := b.isLt; omega
      let p' : Fin (l' + 1) → V := fun t => p ⟨a.val + t.val, by have := t.isLt; have := b.isLt; omega⟩
      have hp'_closed : p' 0 = p' (Fin.last l') := by
        have h1 : (⟨a.val + 0, by have := b.isLt; omega⟩ : Fin (l + 1)) = a.castSucc := by
          ext; simp
        have h2 : (⟨a.val + l', by have := b.isLt; omega⟩ : Fin (l + 1)) = b.castSucc := by
          ext; simp [l']; omega
        change p ⟨a.val + 0, _⟩ = p ⟨a.val + l', _⟩
        rw [h1, h2]
        exact hab_eq
      have hp'_adj : ∀ t : Fin l', G.Adj (p' t.castSucc) (p' t.succ) := by
        intro t
        let idx : Fin l := ⟨a.val + t.val, by have := t.isLt; have := b.isLt; omega⟩
        have h1 : (⟨a.val + t.castSucc.val, by have := t.isLt; have := b.isLt; omega⟩ : Fin (l + 1)) = idx.castSucc := by
          ext; simp [idx]
        have h2 : (⟨a.val + t.succ.val, by have := t.isLt; have := b.isLt; omega⟩ : Fin (l + 1)) = idx.succ := by
          ext; simp [idx]; omega
        change G.Adj (p ⟨a.val + t.castSucc.val, _⟩) (p ⟨a.val + t.succ.val, _⟩)
        rw [h1, h2]
        exact hadj idx
      obtain ⟨k, hkl', hcyc⟩ := ih l' hl'_lt hl'_pos p' hp'_closed hp'_adj
      exact ⟨k, le_trans hkl' hl'_lt.le, hcyc⟩

/-! ### Part 2: Lemma 0 — Aharoni–Berger–Chudnovsky–Guo–Zerbib (2023) Theorem 2.2 -/

/-- **ABCGZ (2023) Theorem 2.2.** Every finite nonempty loopless sinkless digraph `G`
contains a directed cycle of length `k` with `2 ≤ k ≤ 2 * ∑ v, 1 / (outdegree G v + 1)`. -/
theorem abcgz_cycle_le_two_phi {V : Type} [Fintype V] [Nonempty V] (G : Digraph V)
    [DecidableRel G.Adj] (hl : ∀ v, ¬ G.Adj v v) (hd : ∀ v, 1 ≤ outdegree G v) :
    ∃ k : ℕ, 2 ≤ k ∧ (k : ℚ) ≤ 2 * ∑ v : V, (1 : ℚ) / ((outdegree G v : ℚ) + 1) ∧
      HasDirectedCycleOfLength G k := by
  classical
  let degIn : Finset V → V → ℕ := fun S u => (S.filter (G.Adj u)).card
  let phi : Finset V → ℚ := fun S => ∑ u ∈ S, (1 : ℚ) / ((degIn S u : ℚ) + 1)
  let C : Finset (Finset V) :=
    Finset.univ.filter (fun S => S.Nonempty ∧ ∀ u ∈ S, 1 ≤ degIn S u)
  have huniv_mem : (Finset.univ : Finset V) ∈ C := by
    simp only [C, mem_filter, mem_univ, true_and]
    refine ⟨Finset.univ_nonempty, fun u _ => ?_⟩
    simpa [degIn, outdegree] using hd u
  have hC_ne : C.Nonempty := ⟨Finset.univ, huniv_mem⟩
  obtain ⟨K0, hK0_mem, hK0_min⟩ := Finset.exists_min_image C phi hC_ne
  let Cmin : Finset (Finset V) := C.filter (fun S => phi S = phi K0)
  have hCmin_ne : Cmin.Nonempty := ⟨K0, mem_filter.mpr ⟨hK0_mem, rfl⟩⟩
  obtain ⟨K, hK_cmin, hK_card_min⟩ := Finset.exists_min_image Cmin Finset.card hCmin_ne
  have hK_mem : K ∈ C := (mem_filter.mp hK_cmin).1
  have hK_phi_eq : phi K = phi K0 := (mem_filter.mp hK_cmin).2
  have hK_ne : K.Nonempty := (mem_filter.mp hK_mem).2.1
  have hK_deg : ∀ u ∈ K, 1 ≤ degIn K u := (mem_filter.mp hK_mem).2.2
  have hK_le : ∀ S ∈ C, phi K ≤ phi S := fun S hS => by
    rw [hK_phi_eq]; exact hK0_min S hS
  have hK_strict : ∀ S ∈ C, S.card < K.card → phi K < phi S := by
    intro S hS hcard
    by_contra! hle
    have heq : phi S = phi K0 := le_antisymm (hle.trans hK_phi_eq.le) (hK0_min S hS)
    have hS_cmin : S ∈ Cmin := mem_filter.mpr ⟨hS, heq⟩
    have hle_card := hK_card_min S hS_cmin
    omega
  -- Per-vertex inequality for every v ∈ K
  have hv_ineq : ∀ v ∈ K,
      (1 : ℚ) / ((degIn K v : ℚ) + 1) ≤
        ∑ u ∈ K.filter (fun u => G.Adj u v), (1 : ℚ) / ((degIn K u : ℚ) * ((degIn K u : ℚ) + 1)) ∧
      (2 ≤ degIn K v →
        (1 : ℚ) / ((degIn K v : ℚ) + 1) <
          ∑ u ∈ K.filter (fun u => G.Adj u v), (1 : ℚ) / ((degIn K u : ℚ) * ((degIn K u : ℚ) + 1))) := by
    intro v hvK
    by_cases h1 : ∃ u0 ∈ K, G.Adj u0 v ∧ degIn K u0 = 1
    · obtain ⟨u0, hu0K, hu0v, hu0d⟩ := h1
      have hu0_mem : u0 ∈ K.filter (fun u => G.Adj u v) := mem_filter.mpr ⟨hu0K, hu0v⟩
      have hterm_nonneg : ∀ u ∈ K.filter (fun u => G.Adj u v),
          (0 : ℚ) ≤ (1 : ℚ) / ((degIn K u : ℚ) * ((degIn K u : ℚ) + 1)) := by
        intro u _
        positivity
      have hhalf : (1 / 2 : ℚ) ≤
          ∑ u ∈ K.filter (fun u => G.Adj u v), (1 : ℚ) / ((degIn K u : ℚ) * ((degIn K u : ℚ) + 1)) := by
        have hval : (1 : ℚ) / ((degIn K u0 : ℚ) * ((degIn K u0 : ℚ) + 1)) = 1 / 2 := by
          rw [hu0d]; norm_num
        exact hval ▸ Finset.single_le_sum hterm_nonneg hu0_mem
      have hdv1 : (1 : ℚ) ≤ degIn K v := by exact_mod_cast hK_deg v hvK
      constructor
      · have hle_half : (1 : ℚ) / ((degIn K v : ℚ) + 1) ≤ 1 / 2 := by
          rw [div_le_div_iff₀ (by linarith) (by norm_num)]
          linarith
        exact hle_half.trans hhalf
      · intro hdv2
        have hdv2q : (2 : ℚ) ≤ degIn K v := by exact_mod_cast hdv2
        have hlt_half : (1 : ℚ) / ((degIn K v : ℚ) + 1) < 1 / 2 := by
          rw [div_lt_div_iff₀ (by linarith) (by norm_num)]
          linarith
        exact lt_of_lt_of_le hlt_half hhalf
    · push Not at h1
      let K' := K.erase v
      have hK'_ne : K'.Nonempty := by
        obtain ⟨w, hw⟩ := Finset.card_pos.mp (hK_deg v hvK)
        have hwK : w ∈ K := (mem_filter.mp hw).1
        have hvw : G.Adj v w := (mem_filter.mp hw).2
        have hne : w ≠ v := fun h => hl v (h ▸ hvw)
        exact ⟨w, mem_erase.mpr ⟨hne, hwK⟩⟩
      have hK'_deg : ∀ u ∈ K', 1 ≤ degIn K' u := by
        intro u huK'
        have huK : u ∈ K := (mem_erase.mp huK').2
        by_cases huv : G.Adj u v
        · have hdu2 : 2 ≤ degIn K u := by
            have := hK_deg u huK
            have := h1 u huK huv
            omega
          have hfilter : K'.filter (G.Adj u) = (K.filter (G.Adj u)).erase v := by
            ext w
            simp only [K', mem_filter, mem_erase]
            tauto
          have hv_in : v ∈ K.filter (G.Adj u) := mem_filter.mpr ⟨hvK, huv⟩
          have hcard : degIn K' u = degIn K u - 1 := by
            simp only [degIn, hfilter, Finset.card_erase_of_mem hv_in]
          omega
        · have hfilter : K'.filter (G.Adj u) = K.filter (G.Adj u) := by
            ext w
            simp only [K', mem_filter, mem_erase]
            constructor
            · rintro ⟨⟨_, hwK⟩, huw⟩; exact ⟨hwK, huw⟩
            · rintro ⟨hwK, huw⟩; exact ⟨⟨fun h => huv (h ▸ huw), hwK⟩, huw⟩
          have hcard : degIn K' u = degIn K u := by simp only [degIn, hfilter]
          rw [hcard]
          exact hK_deg u huK
      have hK'_mem : K' ∈ C := by
        simp only [C, mem_filter, mem_univ, true_and]
        exact ⟨hK'_ne, hK'_deg⟩
      have hK'_card : K'.card < K.card := Finset.card_erase_lt_of_mem hvK
      have hphi_lt : phi K < phi K' := hK_strict K' hK'_mem hK'_card
      have hphiK_split : phi K = (1 : ℚ) / ((degIn K v : ℚ) + 1) +
          ∑ u ∈ K', (1 : ℚ) / ((degIn K u : ℚ) + 1) := by
        simpa [phi, K'] using (Finset.add_sum_erase K (fun u => (1 : ℚ) / ((degIn K u : ℚ) + 1)) hvK).symm
      have hdiff_eq : phi K' - ∑ u ∈ K', (1 : ℚ) / ((degIn K u : ℚ) + 1) =
          ∑ u ∈ K.filter (fun u => G.Adj u v), (1 : ℚ) / ((degIn K u : ℚ) * ((degIn K u : ℚ) + 1)) := by
        have hsub : phi K' - ∑ u ∈ K', (1 : ℚ) / ((degIn K u : ℚ) + 1) =
            ∑ u ∈ K', ((1 : ℚ) / ((degIn K' u : ℚ) + 1) - (1 : ℚ) / ((degIn K u : ℚ) + 1)) := by
          simp only [phi, Finset.sum_sub_distrib]
        rw [hsub]
        have hterm : ∀ u ∈ K',
            (1 : ℚ) / ((degIn K' u : ℚ) + 1) - (1 : ℚ) / ((degIn K u : ℚ) + 1) =
            if G.Adj u v then (1 : ℚ) / ((degIn K u : ℚ) * ((degIn K u : ℚ) + 1)) else 0 := by
          intro u huK'
          have huK : u ∈ K := (mem_erase.mp huK').2
          by_cases huv : G.Adj u v
          · rw [if_pos huv]
            have hdu1 : 1 ≤ degIn K u := hK_deg u huK
            have hfilter : K'.filter (G.Adj u) = (K.filter (G.Adj u)).erase v := by
              ext w
              simp only [K', mem_filter, mem_erase]
              tauto
            have hv_in : v ∈ K.filter (G.Adj u) := mem_filter.mpr ⟨hvK, huv⟩
            have hcard : degIn K' u = degIn K u - 1 := by
              simp only [degIn, hfilter, Finset.card_erase_of_mem hv_in]
            have hdu_cast : (degIn K' u : ℚ) + 1 = (degIn K u : ℚ) := by
              rw [hcard, Nat.cast_sub hdu1]
              push_cast
              ring
            have hdu_pos : (0 : ℚ) < degIn K u := by exact_mod_cast hdu1
            rw [hdu_cast]
            field_simp
            ring
          · rw [if_neg huv]
            have hfilter : K'.filter (G.Adj u) = K.filter (G.Adj u) := by
              ext w
              simp only [K', mem_filter, mem_erase]
              constructor
              · rintro ⟨⟨_, hwK⟩, huw⟩; exact ⟨hwK, huw⟩
              · rintro ⟨hwK, huw⟩; exact ⟨⟨fun h => huv (h ▸ huw), hwK⟩, huw⟩
            have hcard : degIn K' u = degIn K u := by simp only [degIn, hfilter]
            rw [hcard, sub_self]
        rw [Finset.sum_congr rfl hterm, ← Finset.sum_filter]
        have hfilt_eq : K'.filter (fun u => G.Adj u v) = K.filter (fun u => G.Adj u v) := by
          ext u
          simp only [K', mem_filter, mem_erase]
          constructor
          · rintro ⟨⟨_, huK⟩, huv⟩; exact ⟨huK, huv⟩
          · rintro ⟨huK, huv⟩; exact ⟨⟨fun h => hl v (h ▸ huv), huK⟩, huv⟩
        rw [hfilt_eq]
      have hstrict : (1 : ℚ) / ((degIn K v : ℚ) + 1) <
          ∑ u ∈ K.filter (fun u => G.Adj u v), (1 : ℚ) / ((degIn K u : ℚ) * ((degIn K u : ℚ) + 1)) := by
        linarith
      exact ⟨hstrict.le, fun _ => hstrict⟩
  -- Double sum identity on K
  have hdouble :
      (∑ v ∈ K, ∑ u ∈ K.filter (fun u => G.Adj u v),
        (1 : ℚ) / ((degIn K u : ℚ) * ((degIn K u : ℚ) + 1))) = phi K := by
    calc
      ∑ v ∈ K, ∑ u ∈ K.filter (fun u => G.Adj u v),
          (1 : ℚ) / ((degIn K u : ℚ) * ((degIn K u : ℚ) + 1))
          = ∑ v ∈ K, ∑ u ∈ K,
              if G.Adj u v then (1 : ℚ) / ((degIn K u : ℚ) * ((degIn K u : ℚ) + 1)) else 0 := by
            refine Finset.sum_congr rfl fun v _ => ?_
            rw [Finset.sum_filter]
      _ = ∑ u ∈ K, ∑ v ∈ K,
            if G.Adj u v then (1 : ℚ) / ((degIn K u : ℚ) * ((degIn K u : ℚ) + 1)) else 0 := by
            rw [Finset.sum_comm]
      _ = ∑ u ∈ K, (degIn K u : ℚ) * ((1 : ℚ) / ((degIn K u : ℚ) * ((degIn K u : ℚ) + 1))) := by
            refine Finset.sum_congr rfl fun u _ => ?_
            rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul]
      _ = phi K := by
            refine Finset.sum_congr rfl fun u huK => ?_
            have hdu_pos : (0 : ℚ) < degIn K u := by exact_mod_cast hK_deg u huK
            field_simp
  -- Deduce every vertex of K has outdegree 1 in K
  have hall_one : ∀ v ∈ K, degIn K v = 1 := by
    intro v hvK
    by_contra hne1
    have hge2 : 2 ≤ degIn K v := by have := hK_deg v hvK; omega
    have hlt : phi K < ∑ w ∈ K, ∑ u ∈ K.filter (fun u => G.Adj u w),
        (1 : ℚ) / ((degIn K u : ℚ) * ((degIn K u : ℚ) + 1)) := by
      exact Finset.sum_lt_sum (fun w hw => (hv_ineq w hw).1) ⟨v, hvK, (hv_ineq v hvK).2 hge2⟩
    linarith
  -- Compute phi K = K.card / 2
  have hphiK_val : phi K = (K.card : ℚ) / 2 := by
    have hsum : phi K = ∑ _u ∈ K, (1 / 2 : ℚ) := by
      refine Finset.sum_congr rfl fun u hu => ?_
      rw [hall_one u hu]
      norm_num
    rw [hsum, Finset.sum_const, nsmul_eq_mul]
    ring
  have hcard_le : (K.card : ℚ) ≤ 2 * ∑ v : V, (1 : ℚ) / ((outdegree G v : ℚ) + 1) := by
    have hle := hK_le Finset.univ huniv_mem
    have hphi_univ : phi Finset.univ = ∑ v : V, (1 : ℚ) / ((outdegree G v : ℚ) + 1) := by
      rfl
    linarith
  -- Extract a cycle in G[K] using cycle_of_successor
  let W := ↥K
  let _ : Fintype W := Fintype.ofFinite W
  let _ : Nonempty W := hK_ne.coe_sort
  let GK : Digraph W := ⟨fun x y => G.Adj x.val y.val⟩
  have hGK_loop : ∀ x : W, ¬ GK.Adj x x := fun x => hl x.val
  have hex_succ : ∀ x : W, ∃ y : W, GK.Adj x y := by
    intro x
    obtain ⟨w, hw⟩ := Finset.card_pos.mp (hK_deg x.val x.property)
    exact ⟨⟨w, (mem_filter.mp hw).1⟩, (mem_filter.mp hw).2⟩
  choose f hf using hex_succ
  obtain ⟨k, hk_le, hcycK⟩ := cycle_of_successor GK hGK_loop f hf
  have hcardW : Fintype.card W = K.card := Fintype.card_coe K
  have hk_le_K : (k : ℚ) ≤ (K.card : ℚ) := by
    exact_mod_cast (hcardW ▸ hk_le)
  exact ⟨k, hcycK.1, hk_le_K.trans hcard_le,
    map_cycle Subtype.val Subtype.val_injective (fun _ _ h => h) hcycK⟩

/-! ### Part 3: Punctured Out-Balls, In-Balls, and Opposite-Ball Separation -/

private def outBall {V : Type} [Fintype V] [DecidableEq V] (G : Digraph V)
    [DecidableRel G.Adj] (v : V) : ℕ → Finset V
  | 0 => ∅
  | m + 1 =>
      Finset.univ.filter (G.Adj v) ∪
        (outBall G v m).biUnion (fun x => Finset.univ.filter (G.Adj x))

private def inBall {V : Type} [Fintype V] [DecidableEq V] (G : Digraph V)
    [DecidableRel G.Adj] (v : V) (m : ℕ) : Finset V :=
  Finset.univ.filter (fun u => v ∈ outBall G u m)

private lemma outBall_subset_succ {V : Type} [Fintype V] [DecidableEq V] (G : Digraph V)
    [DecidableRel G.Adj] (v : V) : ∀ m, outBall G v m ⊆ outBall G v (m + 1)
  | 0 => Finset.empty_subset _
  | m + 1 => by
      intro w hw
      rw [outBall] at hw ⊢
      simp only [mem_union, mem_biUnion] at hw ⊢
      rcases hw with h | ⟨x, hx, hxw⟩
      · exact Or.inl h
      · exact Or.inr ⟨x, outBall_subset_succ G v m hx, hxw⟩

private lemma outBall_mono {V : Type} [Fintype V] [DecidableEq V] (G : Digraph V)
    [DecidableRel G.Adj] (v : V) {m n : ℕ} (h : m ≤ n) :
    outBall G v m ⊆ outBall G v n := by
  induction h with
  | refl => exact Subset.rfl
  | @step k _ ih => exact ih.trans (outBall_subset_succ G v k)

private lemma mem_outBall_succ_of_adj {V : Type} [Fintype V] [DecidableEq V] (G : Digraph V)
    [DecidableRel G.Adj] {v x w : V} {m : ℕ} (hx : x ∈ outBall G v m) (h : G.Adj x w) :
    w ∈ outBall G v (m + 1) := by
  simp only [outBall, mem_union, mem_biUnion, mem_filter, mem_univ, true_and]
  exact Or.inr ⟨x, hx, h⟩

private lemma outBall_one {V : Type} [Fintype V] [DecidableEq V] (G : Digraph V)
    [DecidableRel G.Adj] (v : V) :
    outBall G v 1 = Finset.univ.filter (G.Adj v) := by
  simp [outBall]

private lemma mem_outBall_iff_walk {V : Type} [Fintype V] [DecidableEq V] (G : Digraph V)
    [DecidableRel G.Adj] (v : V) : ∀ (m : ℕ) (w : V),
    w ∈ outBall G v m →
      ∃ l, 1 ≤ l ∧ l ≤ m ∧ ∃ p : Fin (l + 1) → V,
        p 0 = v ∧ p (Fin.last l) = w ∧ ∀ i : Fin l, G.Adj (p i.castSucc) (p i.succ) := by
  intro m
  induction m with
  | zero =>
      intro w hw
      simp [outBall] at hw
  | succ m ih =>
      intro w hw
      simp only [outBall, mem_union, mem_biUnion, mem_filter, mem_univ, true_and] at hw
      rcases hw with hvw | ⟨x, hx, hxw⟩
      · refine ⟨1, le_rfl, by omega, ![v, w], rfl, rfl, ?_⟩
        intro i
        fin_cases i
        exact hvw
      · obtain ⟨l, hl1, hlm, p, hp0, hpl, hadj⟩ := ih x hx
        let p' : Fin (l + 2) → V := Fin.snoc p w
        refine ⟨l + 1, by omega, by omega, p', ?_, ?_, ?_⟩
        · simp [p', hp0]
        · simp [p']
        · intro i
          by_cases hi : i.val < l
          · let j : Fin l := ⟨i.val, hi⟩
            have h1 : p' i.castSucc = p j.castSucc := by
              simp [p', j]
            have h2 : p' i.succ = p j.succ := by
              have hlt : i.val + 1 < l + 1 := by omega
              simp only [p', Fin.snoc, Fin.val_succ, hlt, dite_true]
              congr 1
            rw [h1, h2]
            exact hadj j
          · have heq : i.val = l := by have := i.isLt; omega
            have h1 : p' i.castSucc = x := by
              dsimp only [p']
              rw [Fin.snoc_castSucc, show i = Fin.last l from Fin.ext heq, hpl]
            have h2 : p' i.succ = w := by
              have hlast : i.succ = Fin.last (l + 1) := by ext; simp [heq]
              rw [hlast]
              simp [p']
            rw [h1, h2]
            exact hxw

private lemma self_notMem_outBall {V : Type} [Fintype V] [DecidableEq V] (G : Digraph V)
    [DecidableRel G.Adj] (hl : ∀ v, ¬ G.Adj v v) {k m : ℕ}
    (hno : ∀ c, c ≤ k → ¬ HasDirectedCycleOfLength G c) (hm : m ≤ k) (v : V) :
    v ∉ outBall G v m := by
  intro hv
  obtain ⟨l, hl1, hlm, p, hp0, hpl, hadj⟩ := mem_outBall_iff_walk G v m v hv
  obtain ⟨c, hcl, hcyc⟩ := cycle_of_closed_walk G hl l hl1 p (hp0.trans hpl.symm) hadj
  exact hno c (hcl.trans (hlm.trans hm)) hcyc

private lemma disjoint_outBall_inBall {V : Type} [Fintype V] [DecidableEq V] (G : Digraph V)
    [DecidableRel G.Adj] (hl : ∀ v, ¬ G.Adj v v) {k a b : ℕ}
    (hno : ∀ c, c ≤ k → ¬ HasDirectedCycleOfLength G c) (hab : a + b ≤ k) (v : V) :
    Disjoint (outBall G v a) (inBall G v b) := by
  rw [Finset.disjoint_left]
  intro w hwa hwb
  have hwb' : v ∈ outBall G w b := (mem_filter.mp hwb).2
  obtain ⟨l1, hl1, hl1a, p1, hp10, hp1l, hadj1⟩ := mem_outBall_iff_walk G v a w hwa
  obtain ⟨l2, hl2, hl2b, p2, hp20, hp2l, hadj2⟩ := mem_outBall_iff_walk G w b v hwb'
  let p : Fin (l1 + l2 + 1) → V := fun t =>
    if h : t.val ≤ l1 then p1 ⟨t.val, by omega⟩ else p2 ⟨t.val - l1, by have := t.isLt; omega⟩
  have hp0 : p 0 = v := by simp [p, hp10]
  have hplast : p (Fin.last (l1 + l2)) = v := by
    have hnot : ¬ (l1 + l2 ≤ l1) := by omega
    rw [← hp2l]
    simp only [p, Fin.val_last, hnot, dite_false]
    congr 1
    ext
    simp
  have hadj : ∀ i : Fin (l1 + l2), G.Adj (p i.castSucc) (p i.succ) := by
    intro i
    by_cases hi : i.val < l1
    · have hle1 : i.val ≤ l1 := hi.le
      have hle2 : i.val + 1 ≤ l1 := hi
      let j : Fin l1 := ⟨i.val, hi⟩
      have h1 : p i.castSucc = p1 j.castSucc := by simp [p, hle1, j]
      have h2 : p i.succ = p1 j.succ := by simp [p, hle2, j]
      rw [h1, h2]
      exact hadj1 j
    · by_cases heq : i.val = l1
      · have hle1 : i.val ≤ l1 := heq.le
        have hnot2 : ¬ (i.val + 1 ≤ l1) := by omega
        have h1 : p i.castSucc = w := by
          have hlast1 : (⟨i.val, by omega⟩ : Fin (l1 + 1)) = Fin.last l1 := by ext; simp [heq]
          simp [p, hle1, hlast1, hp1l]
        have h2 : p i.succ = p2 (⟨0, by omega⟩ : Fin l2).succ := by
          have hsub : (⟨i.val + 1 - l1, by omega⟩ : Fin (l2 + 1)) = (⟨0, by omega⟩ : Fin l2).succ := by
            ext; simp [heq]
          simp [p, hnot2, hsub]
        rw [h1, h2, ← hp20]
        exact hadj2 ⟨0, by omega⟩
      · have hnot1 : ¬ (i.val ≤ l1) := by omega
        have hnot2 : ¬ (i.val + 1 ≤ l1) := by omega
        let j : Fin l2 := ⟨i.val - l1, by have := i.isLt; omega⟩
        have h1 : p i.castSucc = p2 j.castSucc := by simp [p, hnot1, j]
        have h2 : p i.succ = p2 j.succ := by
          have hsub : (⟨i.val + 1 - l1, by have := i.isLt; omega⟩ : Fin (l2 + 1)) = j.succ := by
            ext; simp [j]; omega
          simp [p, hnot2, hsub]
        rw [h1, h2]
        exact hadj2 j
  obtain ⟨c, hcl, hcyc⟩ := cycle_of_closed_walk G hl (l1 + l2) (by omega) p (hp0.trans hplast.symm) hadj
  exact hno c (hcl.trans (by omega)) hcyc

private lemma sum_inBall_eq_sum_outBall {V : Type} [Fintype V] [DecidableEq V] (G : Digraph V)
    [DecidableRel G.Adj] (m : ℕ) :
    (∑ v : V, (inBall G v m).card) = ∑ v : V, (outBall G v m).card := by
  have h := Finset.sum_card_bipartiteAbove_eq_sum_card_bipartiteBelow
    (s := (Finset.univ : Finset V)) (t := (Finset.univ : Finset V))
    (r := fun u w => w ∈ outBall G u m)
  simpa [inBall, Finset.bipartiteAbove, Finset.bipartiteBelow, Finset.filter_mem_eq_inter,
    Finset.univ_inter] using h.symm

private lemma opposite_ball_sum_le {V : Type} [Fintype V] [DecidableEq V] (G : Digraph V)
    [DecidableRel G.Adj] (hl : ∀ v, ¬ G.Adj v v) {k a b : ℕ}
    (hno : ∀ c, c ≤ k → ¬ HasDirectedCycleOfLength G c) (hab : a + b ≤ k) :
    (∑ v : V, (outBall G v a).card) + (∑ v : V, (outBall G v b).card) ≤
      Fintype.card V * (Fintype.card V - 1) := by
  have hpoint : ∀ v : V, (outBall G v a).card + (inBall G v b).card ≤ Fintype.card V - 1 := by
    intro v
    have hdisj := disjoint_outBall_inBall G hl hno hab v
    have hsub : outBall G v a ∪ inBall G v b ⊆ Finset.univ.erase v := by
      intro w hw
      refine mem_erase.mpr ⟨?_, mem_univ w⟩
      rintro rfl
      rcases mem_union.mp hw with h | h
      · exact self_notMem_outBall G hl hno (by omega) w h
      · exact self_notMem_outBall G hl hno (by omega) w (mem_filter.mp h).2
    rw [← Finset.card_union_of_disjoint hdisj]
    simpa [Finset.card_erase_of_mem (mem_univ v)] using Finset.card_le_card hsub
  calc
    (∑ v : V, (outBall G v a).card) + (∑ v : V, (outBall G v b).card)
        = (∑ v : V, (outBall G v a).card) + (∑ v : V, (inBall G v b).card) := by
          rw [sum_inBall_eq_sum_outBall]
    _ = ∑ v : V, ((outBall G v a).card + (inBall G v b).card) := by
          rw [Finset.sum_add_distrib]
    _ ≤ ∑ _v : V, (Fintype.card V - 1) := Finset.sum_le_sum fun v _ => hpoint v
    _ = Fintype.card V * (Fintype.card V - 1) := by
          simp [Finset.sum_const, smul_eq_mul]

/-! ### Part 4: Core Harmonic Step Inequality & Monotonicity -/

private lemma harmonic_step_ineq {V : Type} [Fintype V] [DecidableEq V] (G : Digraph V)
    [DecidableRel G.Adj] {r k m : ℕ} (hr : 1 ≤ r) (hl : ∀ v, ¬ G.Adj v v)
    (hd : ∀ v, r ≤ outdegree G v) (hno : ∀ c, c ≤ k → ¬ HasDirectedCycleOfLength G c)
    (hm2 : 2 ≤ m) (v : V)
    (hb0 : ((outBall G v (m - 2)).card : ℚ) / r < ((k : ℚ) + 1) / 2) :
    ((outBall G v (m - 1)).card : ℚ) / r +
      (((k : ℚ) + 1) / 2 - ((outBall G v (m - 1)).card : ℚ) / r) /
        (((k : ℚ) + 1) / 2 - ((outBall G v (m - 2)).card : ℚ) / r) <
      ((outBall G v m).card : ℚ) / r := by
  classical
  let K : ℚ := ((k : ℚ) + 1) / 2
  let B0 := outBall G v (m - 2)
  let B1 := outBall G v (m - 1)
  let B2 := outBall G v m
  let L := B2 \ B1
  have hr_pos : (0 : ℚ) < r := by exact_mod_cast hr
  have hB01 : B0 ⊆ B1 := outBall_mono G v (by omega)
  have hB12 : B1 ⊆ B2 := outBall_mono G v (by omega)
  have hB2_card : B2.card = B1.card + L.card := by
    have hu : B1 ∪ L = B2 := Finset.union_sdiff_of_subset hB12
    have hd12 : Disjoint B1 L := Finset.disjoint_sdiff
    rw [← hu, Finset.card_union_of_disjoint hd12]
  have hB1_card : B1.card = B0.card + (B1 \ B0).card := by
    have hu : B0 ∪ (B1 \ B0) = B1 := Finset.union_sdiff_of_subset hB01
    have hd01 : Disjoint B0 (B1 \ B0) := Finset.disjoint_sdiff
    conv_lhs => rw [← hu]
    rw [Finset.card_union_of_disjoint hd01]
  have hB1_ne : B1.Nonempty := by
    have h1 : outBall G v 1 ⊆ B1 := outBall_mono G v (by omega)
    have hcard1 : r ≤ (outBall G v 1).card := by
      simpa [outBall_one, outdegree] using hd v
    exact Finset.card_pos.mp (lt_of_lt_of_le hr (hcard1.trans (Finset.card_le_card h1)))
  by_cases hL : r ≤ L.card
  · -- Branch 1: |L| ≥ r, so B2 ≠ B1, hence B0 ≠ B1, hence B0.card < B1.card
    have hB0_ne_B1 : B0 ≠ B1 := by
      intro heq
      have hsucc1 : m - 1 = (m - 2) + 1 := by omega
      have hsucc2 : m = (m - 1) + 1 := by omega
      have hB2_eq_B1 : B2 = B1 := by
        change outBall G v m = outBall G v (m - 1)
        conv_lhs => rw [hsucc2]
        conv_rhs => rw [hsucc1]
        simp only [outBall]
        exact congrArg (fun S => Finset.univ.filter (G.Adj v) ∪ S.biUnion (fun x => Finset.univ.filter (G.Adj x))) heq.symm
      have hL0 : L.card = 0 := by simp [L, hB2_eq_B1]
      omega
    have hB0_lt_B1 : B0.card < B1.card :=
      Finset.card_lt_card (Finset.ssubset_iff_subset_ne.mpr ⟨hB01, hB0_ne_B1⟩)
    have hb0_lt_b1 : (B0.card : ℚ) / r < (B1.card : ℚ) / r :=
      div_lt_div_of_pos_right (by exact_mod_cast hB0_lt_B1) hr_pos
    have hdenom_pos : 0 < K - (B0.card : ℚ) / r := by dsimp [K, B0]; linarith
    have hfrac_lt_one : (K - (B1.card : ℚ) / r) / (K - (B0.card : ℚ) / r) < 1 := by
      rw [div_lt_one hdenom_pos]
      linarith
    have hstep_ge_one : (1 : ℚ) ≤ (L.card : ℚ) / r := by
      rw [one_le_div hr_pos]
      exact_mod_cast hL
    have hdiff_eq : (B2.card : ℚ) / r = (B1.card : ℚ) / r + (L.card : ℚ) / r := by
      rw [hB2_card, Nat.cast_add, add_div]
    linarith
  · -- Branch 2: |L| < r, apply ABCGZ Theorem 2.2 to G[B1]
    push Not at hL
    let W := ↥B1
    let _ : Fintype W := Fintype.ofFinite W
    let _ : Nonempty W := hB1_ne.coe_sort
    let H : Digraph W := ⟨fun x y => G.Adj x.val y.val⟩
    let _ : DecidableRel H.Adj := fun x y => inferInstanceAs (Decidable (G.Adj x.val y.val))
    have hH_loop : ∀ x : W, ¬ H.Adj x x := fun x => hl x.val
    have hH_deg_eq : ∀ x : W, outdegree H x = (B1.filter (G.Adj x.val)).card := by
      intro x
      let emb : W ↪ V := ⟨Subtype.val, Subtype.val_injective⟩
      have hmap : (Finset.univ.filter (H.Adj x)).map emb = B1.filter (G.Adj x.val) := by
        ext w
        simp only [mem_map, mem_filter, mem_univ, true_and, emb, Function.Embedding.coeFn_mk]
        constructor
        · rintro ⟨y, hy, rfl⟩; exact ⟨y.property, hy⟩
        · rintro ⟨hw, hxw⟩; exact ⟨⟨w, hw⟩, hxw, rfl⟩
      rw [outdegree, ← Finset.card_map emb, hmap]
    have hH_deg_B0 : ∀ x : W, x.val ∈ B0 → r ≤ outdegree H x := by
      intro x hxB0
      have hsub : Finset.univ.filter (G.Adj x.val) ⊆ B1.filter (G.Adj x.val) := by
        intro w hw
        have hxw : G.Adj x.val w := (mem_filter.mp hw).2
        have hwB1 : w ∈ B1 := by
          have hsucc1 : m - 1 = (m - 2) + 1 := by omega
          simpa [B1, hsucc1] using mem_outBall_succ_of_adj G hxB0 hxw
        exact mem_filter.mpr ⟨hwB1, hxw⟩
      rw [hH_deg_eq]
      exact (hd x.val).trans (Finset.card_le_card hsub)
    have hH_deg_all : ∀ x : W, r - L.card ≤ outdegree H x := by
      intro x
      have hsub : Finset.univ.filter (G.Adj x.val) ⊆ B1.filter (G.Adj x.val) ∪ L := by
        intro w hw
        have hxw : G.Adj x.val w := (mem_filter.mp hw).2
        have hwB2 : w ∈ B2 := by
          have hsucc2 : (m - 1) + 1 = m := by omega
          have hw' := mem_outBall_succ_of_adj G x.property hxw
          rwa [hsucc2] at hw'
        by_cases hwB1 : w ∈ B1
        · exact mem_union_left _ (mem_filter.mpr ⟨hwB1, hxw⟩)
        · exact mem_union_right _ (mem_sdiff.mpr ⟨hwB2, hwB1⟩)
      have hle := (hd x.val).trans ((Finset.card_le_card hsub).trans (Finset.card_union_le _ _))
      rw [hH_deg_eq]
      omega
    have hH_sinkless : ∀ x : W, 1 ≤ outdegree H x := fun x => by
      have := hH_deg_all x; omega
    obtain ⟨c, _, hc_le, hcycH⟩ := abcgz_cycle_le_two_phi H hH_loop hH_sinkless
    have hcycG : HasDirectedCycleOfLength G c :=
      map_cycle Subtype.val Subtype.val_injective (fun _ _ h => h) hcycH
    have hc_gt : k < c := by
      by_contra! hle
      exact hno c hle hcycG
    have hK_le_phi : K ≤ ∑ x : W, (1 : ℚ) / ((outdegree H x : ℚ) + 1) := by
      have hkc : ((k : ℚ) + 1) ≤ (c : ℚ) := by exact_mod_cast hc_gt
      dsimp [K]
      linarith
    -- Strictly upper-bound each term of ∑ x : W, 1 / (outdegree H x + 1)
    let ub : W → ℚ := fun x =>
      if x.val ∈ B0 then (1 : ℚ) / (r : ℚ) else (1 : ℚ) / ((r : ℚ) - (L.card : ℚ))
    have hrL_pos : (0 : ℚ) < (r : ℚ) - (L.card : ℚ) := by
      have : (L.card : ℚ) < (r : ℚ) := by exact_mod_cast hL
      linarith
    have hterm_lt : ∀ x ∈ (Finset.univ : Finset W),
        (1 : ℚ) / ((outdegree H x : ℚ) + 1) < ub x := by
      intro x _
      by_cases hx0 : x.val ∈ B0
      · simp only [ub, if_pos hx0]
        have hdeg : (r : ℚ) ≤ outdegree H x := by exact_mod_cast hH_deg_B0 x hx0
        rw [div_lt_div_iff₀ (by linarith) hr_pos]
        linarith
      · simp only [ub, if_neg hx0]
        have hdeg : (r : ℚ) - (L.card : ℚ) ≤ outdegree H x := by
          have := hH_deg_all x
          have hcast : ((r - L.card : ℕ) : ℚ) ≤ (outdegree H x : ℚ) := by exact_mod_cast this
          rw [Nat.cast_sub hL.le] at hcast
          exact hcast
        rw [div_lt_div_iff₀ (by linarith) hrL_pos]
        linarith
    have hphi_lt : ∑ x : W, (1 : ℚ) / ((outdegree H x : ℚ) + 1) < ∑ x : W, ub x :=
      Finset.sum_lt_sum_of_nonempty Finset.univ_nonempty hterm_lt
    -- Evaluate ∑ x : W, ub x
    have hub_eq : ∑ x : W, ub x =
        (B0.card : ℚ) / (r : ℚ) + ((B1 \ B0).card : ℚ) / ((r : ℚ) - (L.card : ℚ)) := by
      have hattach : ∑ x : W, ub x =
          ∑ w ∈ B1, (if w ∈ B0 then (1 : ℚ) / (r : ℚ) else (1 : ℚ) / ((r : ℚ) - (L.card : ℚ))) := by
        refine Finset.sum_bij (fun (x : W) _ => x.val) ?_ ?_ ?_ ?_
        · intro x _; exact x.property
        · intro x1 _ x2 _ h; exact Subtype.ext h
        · intro w hw; exact ⟨⟨w, hw⟩, mem_univ _, rfl⟩
        · intro x _; rfl
      rw [hattach, Finset.sum_ite]
      have hf1 : B1.filter (fun w => w ∈ B0) = B0 := by
        ext w; simp only [mem_filter]
        exact ⟨fun h => h.2, fun h => ⟨hB01 h, h⟩⟩
      have hf2 : B1.filter (fun w => w ∉ B0) = B1 \ B0 := by
        ext w; simp only [mem_filter, mem_sdiff]
      rw [hf1, hf2, Finset.sum_const, Finset.sum_const, nsmul_eq_mul, nsmul_eq_mul]
      ring
    have hK_lt : K < (B0.card : ℚ) / r + ((B1 \ B0).card : ℚ) / ((r : ℚ) - (L.card : ℚ)) :=
      lt_of_le_of_lt hK_le_phi (hub_eq ▸ hphi_lt)
    -- Rearrange algebraically
    have hB10_cast : ((B1 \ B0).card : ℚ) = (B1.card : ℚ) - (B0.card : ℚ) := by
      have : (B1.card : ℚ) = (B0.card : ℚ) + ((B1 \ B0).card : ℚ) := by exact_mod_cast hB1_card
      linarith
    have hB2_cast : (B2.card : ℚ) = (B1.card : ℚ) + (L.card : ℚ) := by exact_mod_cast hB2_card
    have hdenom_pos : 0 < K - (B0.card : ℚ) / r := by dsimp [K, B0]; linarith
    have h1 : K - (B0.card : ℚ) / r < ((B1.card : ℚ) - (B0.card : ℚ)) / ((r : ℚ) - (L.card : ℚ)) := by
      rw [hB10_cast] at hK_lt
      linarith
    have h2 : (K - (B0.card : ℚ) / r) * ((r : ℚ) - (L.card : ℚ)) < (B1.card : ℚ) - (B0.card : ℚ) :=
      (lt_div_iff₀ hrL_pos).mp h1
    have h3 : (K - (B0.card : ℚ) / r) * (1 - (L.card : ℚ) / r) < (B1.card : ℚ) / r - (B0.card : ℚ) / r := by
      have hdiv := div_lt_div_of_pos_right h2 hr_pos
      have hlhs : (K - (B0.card : ℚ) / r) * ((r : ℚ) - (L.card : ℚ)) / r =
          (K - (B0.card : ℚ) / r) * (1 - (L.card : ℚ) / r) := by
        field_simp
      have hrhs : ((B1.card : ℚ) - (B0.card : ℚ)) / r = (B1.card : ℚ) / r - (B0.card : ℚ) / r := by
        ring
      linarith
    have h4 : 1 - (L.card : ℚ) / r < ((B1.card : ℚ) / r - (B0.card : ℚ) / r) / (K - (B0.card : ℚ) / r) :=
      (lt_div_iff₀ hdenom_pos).mpr (by linarith)
    have h5 : (K - (B1.card : ℚ) / r) / (K - (B0.card : ℚ) / r) =
        1 - ((B1.card : ℚ) / r - (B0.card : ℚ) / r) / (K - (B0.card : ℚ) / r) := by
      rw [one_sub_div hdenom_pos.ne']
      ring
    have h6 : (B2.card : ℚ) / r = (B1.card : ℚ) / r + (L.card : ℚ) / r := by
      rw [hB2_cast, add_div]
    linarith

private lemma fk_mono {K u x w y : ℚ} (hux : u ≤ x) (hxK : x ≤ K - 1)
    (hwy : w ≤ y) (hwK : w ≤ K) :
    w + (K - w) / (K - u) ≤ y + (K - y) / (K - x) := by
  have hKx_ge : (1 : ℚ) ≤ K - x := by linarith
  have hKx_pos : 0 < K - x := by linarith
  have hKu_pos : 0 < K - u := by linarith
  have hstep1 : w + (K - w) / (K - u) ≤ w + (K - w) / (K - x) := by
    have hdiv : (K - w) / (K - u) ≤ (K - w) / (K - x) := by
      rw [div_le_div_iff₀ hKu_pos hKx_pos]
      nlinarith
    linarith
  have hstep2 : w + (K - w) / (K - x) ≤ y + (K - y) / (K - x) := by
    have hdiff : (y + (K - y) / (K - x)) - (w + (K - w) / (K - x)) =
        (y - w) * ((K - x - 1) / (K - x)) := by
      field_simp
      ring
    have hnn : 0 ≤ (y - w) * ((K - x - 1) / (K - x)) :=
      mul_nonneg (by linarith) (div_nonneg (by linarith) hKx_pos.le)
    linarith
  exact hstep1.trans hstep2

/-! ### Part 5: Theorem 1 — Punctured-Ball Harmonic Growth & Exact `k = 7` Bound `3/17` -/

private def yHarmonic (K : ℚ) : ℕ → ℚ
  | 0 => 0
  | 1 => 1
  | m + 2 =>
      let u := yHarmonic K m
      let w := yHarmonic K (m + 1)
      if u ≤ K - 1 ∧ w < K then min K (w + (K - w) / (K - u)) else K

private lemma yHarmonic_le_K {K : ℚ} (hK : 1 ≤ K) : ∀ m, yHarmonic K m ≤ K
  | 0 => by simp [yHarmonic]; linarith
  | 1 => by simp [yHarmonic]; exact hK
  | m + 2 => by
      simp only [yHarmonic]
      split_ifs
      · exact min_le_left _ _
      · exact le_rfl

private lemma yHarmonic_props {K : ℚ} (hK : 2 ≤ K) :
    ∀ m : ℕ, (m : ℚ) ≤ K →
      yHarmonic K m ≤ (m : ℚ) ∧ yHarmonic K m < K ∧
      (∀ (j : ℕ), j + 1 = m → yHarmonic K j ≤ yHarmonic K m ∧ yHarmonic K m ≤ yHarmonic K j + 1) := by
  intro m
  induction m using Nat.strong_induction_on with
  | h m ih =>
    intro hmK
    match m with
    | 0 =>
        refine ⟨by simp [yHarmonic], by simp [yHarmonic]; linarith, fun j hj => by omega⟩
    | 1 =>
        refine ⟨by simp [yHarmonic], by simp [yHarmonic]; linarith, fun j hj => ?_⟩
        have hj0 : j = 0 := by omega
        subst hj0
        simp [yHarmonic]
    | m' + 2 =>
        have h0 := ih m' (by omega) (by push_cast at hmK ⊢; linarith)
        have h1 := ih (m' + 1) (by omega) (by push_cast at hmK ⊢; linarith)
        have hu_le : yHarmonic K m' ≤ K - 1 := by
          have : (m' : ℚ) + 2 ≤ K := by exact_mod_cast hmK
          linarith [h0.1]
        have hw_lt : yHarmonic K (m' + 1) < K := h1.2.1
        have hKu_gt : 1 < K - yHarmonic K m' := by
          have : (m' : ℚ) + 2 ≤ K := by exact_mod_cast hmK
          linarith [h0.1]
        have hKw_pos : 0 < K - yHarmonic K (m' + 1) := by linarith
        have hstep_pos : 0 < (K - yHarmonic K (m' + 1)) / (K - yHarmonic K m') :=
          div_pos hKw_pos (by linarith)
        have hstep_lt_Kw : (K - yHarmonic K (m' + 1)) / (K - yHarmonic K m') < K - yHarmonic K (m' + 1) := by
          rw [div_lt_iff₀ (by linarith)]
          nlinarith
        have hsum_lt_K : yHarmonic K (m' + 1) + (K - yHarmonic K (m' + 1)) / (K - yHarmonic K m') < K := by
          linarith
        have hval : yHarmonic K (m' + 2) =
            yHarmonic K (m' + 1) + (K - yHarmonic K (m' + 1)) / (K - yHarmonic K m') := by
          simp only [yHarmonic, hu_le, hw_lt, and_self, ite_true, min_eq_right hsum_lt_K.le]
        have hmono01 : yHarmonic K m' ≤ yHarmonic K (m' + 1) := (h1.2.2 m' rfl).1
        have hstep_le_one : (K - yHarmonic K (m' + 1)) / (K - yHarmonic K m') ≤ 1 := by
          rw [div_le_one (by linarith)]
          linarith
        refine ⟨?_, ?_, ?_⟩
        · rw [hval]
          have : yHarmonic K (m' + 1) ≤ (m' : ℚ) + 1 := by exact_mod_cast h1.1
          push_cast
          linarith
        · rw [hval]; exact hsum_lt_K
        · intro j hj
          have hjeq : j = m' + 1 := by omega
          subst hjeq
          rw [hval]
          exact ⟨by linarith, by linarith⟩

private lemma yHarmonic_step_eq {K : ℚ} (hK : 2 ≤ K) {m : ℕ} (hmK : ((m + 2 : ℕ) : ℚ) ≤ K) :
    yHarmonic K (m + 2) =
      yHarmonic K (m + 1) + (K - yHarmonic K (m + 1)) / (K - yHarmonic K m) := by
  have h0 := yHarmonic_props hK m (by push_cast at hmK ⊢; linarith)
  have h1 := yHarmonic_props hK (m + 1) (by push_cast at hmK ⊢; linarith)
  have hu_le : yHarmonic K m ≤ K - 1 := by push_cast at hmK; linarith [h0.1]
  have hw_lt : yHarmonic K (m + 1) < K := h1.2.1
  have hKu_gt : 1 < K - yHarmonic K m := by push_cast at hmK; linarith [h0.1]
  have hsum_lt_K : yHarmonic K (m + 1) + (K - yHarmonic K (m + 1)) / (K - yHarmonic K m) < K := by
    have : (K - yHarmonic K (m + 1)) / (K - yHarmonic K m) < K - yHarmonic K (m + 1) := by
      rw [div_lt_iff₀ (by linarith)]
      nlinarith [h1.2.1]
    linarith
  simp only [yHarmonic, hu_le, hw_lt, and_self, ite_true, min_eq_right hsum_lt_K.le]

private lemma harmonic_ball_growth_aux {V : Type} [Fintype V] [DecidableEq V] (G : Digraph V)
    [DecidableRel G.Adj] {r k : ℕ} (hr : 1 ≤ r) (hk : 3 ≤ k) (hl : ∀ v, ¬ G.Adj v v)
    (hd : ∀ v, r ≤ outdegree G v) (hno : ∀ c, c ≤ k → ¬ HasDirectedCycleOfLength G c) (v : V) :
    ∀ m : ℕ, (m : ℚ) ≤ ((k : ℚ) + 1) / 2 →
      yHarmonic (((k : ℚ) + 1) / 2) m ≤ ((outBall G v m).card : ℚ) / r ∧
      (2 ≤ m → yHarmonic (((k : ℚ) + 1) / 2) m < ((outBall G v m).card : ℚ) / r) := by
  let K : ℚ := ((k : ℚ) + 1) / 2
  have hK2 : 2 ≤ K := by
    have : (3 : ℚ) ≤ k := by exact_mod_cast hk
    dsimp [K]; linarith
  have hr_pos : (0 : ℚ) < r := by exact_mod_cast hr
  intro m
  induction m using Nat.strong_induction_on with
  | h m ih =>
    intro hmK
    match m with
    | 0 =>
        refine ⟨by simp [yHarmonic, outBall], fun h => by omega⟩
    | 1 =>
        have hcard : r ≤ (outBall G v 1).card := by
          simpa [outBall_one, outdegree] using hd v
        have h1 : (1 : ℚ) ≤ ((outBall G v 1).card : ℚ) / r := by
          rw [one_le_div hr_pos]
          exact_mod_cast hcard
        exact ⟨by simpa [yHarmonic] using h1, fun h => by omega⟩
    | m' + 2 =>
        have hih0 := (ih m' (by omega) (by push_cast at hmK ⊢; linarith)).1
        have hih1 := (ih (m' + 1) (by omega) (by push_cast at hmK ⊢; linarith)).1
        have hy_lt_K : yHarmonic K (m' + 2) < K := (yHarmonic_props hK2 (m' + 2) hmK).2.1
        have hstrict : yHarmonic K (m' + 2) < ((outBall G v (m' + 2)).card : ℚ) / r := by
          by_cases hb1 : K ≤ ((outBall G v (m' + 1)).card : ℚ) / r
          · have hmono : ((outBall G v (m' + 1)).card : ℚ) / r ≤
                ((outBall G v (m' + 2)).card : ℚ) / r :=
              div_le_div_of_nonneg_right
                (by exact_mod_cast Finset.card_le_card (outBall_subset_succ G v (m' + 1)))
                hr_pos.le
            linarith
          · push Not at hb1
            have hb0_le_b1 : ((outBall G v m').card : ℚ) / r ≤
                ((outBall G v (m' + 1)).card : ℚ) / r :=
              div_le_div_of_nonneg_right
                (by exact_mod_cast Finset.card_le_card (outBall_subset_succ G v m'))
                hr_pos.le
            have hb0_lt_K : ((outBall G v m').card : ℚ) / r < K := lt_of_le_of_lt hb0_le_b1 hb1
            have hstep := harmonic_step_ineq G hr hl hd hno (m := m' + 2) (by omega) v hb0_lt_K
            simp only [Nat.add_sub_cancel, show m' + 2 - 1 = m' + 1 by omega] at hstep
            by_cases hb0_hi : K - 1 < ((outBall G v m').card : ℚ) / r
            · have hdenom_lt : K - ((outBall G v m').card : ℚ) / r < 1 := by linarith
              have hdenom_pos : 0 < K - ((outBall G v m').card : ℚ) / r := by linarith
              have hnum_pos : 0 < K - ((outBall G v (m' + 1)).card : ℚ) / r := by linarith
              have hfrac_gt : K - ((outBall G v (m' + 1)).card : ℚ) / r <
                  (K - ((outBall G v (m' + 1)).card : ℚ) / r) /
                    (K - ((outBall G v m').card : ℚ) / r) := by
                rw [lt_div_iff₀ hdenom_pos]
                nlinarith
              linarith
            · push Not at hb0_hi
              have hmono := fk_mono hih0 hb0_hi hih1 (le_trans hih1 hb1.le)
              rw [yHarmonic_step_eq hK2 hmK]
              linarith
        exact ⟨hstrict.le, fun _ => hstrict⟩

/-- **Theorem 1 (Harmonic Ball-Growth Threshold).** For any `k ≥ 3`, if a finite nonempty
loopless digraph `G` with minimum outdegree `≥ r ≥ 1` has no directed cycle of length `≤ k`,
then `(n - 1) / r > yHarmonic ((k+1)/2) (k/2) + yHarmonic ((k+1)/2) ((k+1)/2)`. -/
private theorem ch_of_harmonic_balls_contra {V : Type} [Fintype V] [Nonempty V] [DecidableEq V]
    (G : Digraph V) [DecidableRel G.Adj] {r k : ℕ} (hr : 1 ≤ r) (hk : 3 ≤ k)
    (hl : ∀ v, ¬ G.Adj v v) (hd : ∀ v, r ≤ outdegree G v)
    (hno : ∀ c, c ≤ k → ¬ HasDirectedCycleOfLength G c) :
    yHarmonic (((k : ℚ) + 1) / 2) (k / 2) + yHarmonic (((k : ℚ) + 1) / 2) ((k + 1) / 2) <
      ((Fintype.card V - 1 : ℕ) : ℚ) / r := by
  let K : ℚ := ((k : ℚ) + 1) / 2
  let a := k / 2
  let b := (k + 1) / 2
  have haK : (a : ℚ) ≤ K := by
    dsimp [a, K]
    have : 2 * (k / 2) ≤ k + 1 := by omega
    have hq : (2 : ℚ) * (k / 2 : ℕ) ≤ (k : ℚ) + 1 := by exact_mod_cast this
    linarith
  have hbK : (b : ℚ) ≤ K := by
    dsimp [b, K]
    have : 2 * ((k + 1) / 2) ≤ k + 1 := by omega
    have hq : (2 : ℚ) * ((k + 1) / 2 : ℕ) ≤ (k : ℚ) + 1 := by exact_mod_cast this
    linarith
  have hb2 : 2 ≤ b := by omega
  have hr_pos : (0 : ℚ) < r := by exact_mod_cast hr
  have hpoint : ∀ v ∈ (Finset.univ : Finset V),
      (yHarmonic K a + yHarmonic K b) * r <
        ((outBall G v a).card : ℚ) + ((outBall G v b).card : ℚ) := by
    intro v _
    have hga := (harmonic_ball_growth_aux G hr hk hl hd hno v a haK).1
    have hgb := (harmonic_ball_growth_aux G hr hk hl hd hno v b hbK).2 hb2
    have hsum : yHarmonic K a + yHarmonic K b <
        (((outBall G v a).card : ℚ) + ((outBall G v b).card : ℚ)) / r := by
      rw [add_div]; linarith
    exact (lt_div_iff₀ hr_pos).mp hsum
  have hsum_lt :
      ∑ _v : V, (yHarmonic K a + yHarmonic K b) * r <
        ∑ v : V, (((outBall G v a).card : ℚ) + ((outBall G v b).card : ℚ)) :=
    Finset.sum_lt_sum_of_nonempty Finset.univ_nonempty hpoint
  have hopp := opposite_ball_sum_le G hl hno (a := a) (b := b) (by omega)
  have hopp_q :
      ∑ v : V, (((outBall G v a).card : ℚ) + ((outBall G v b).card : ℚ)) ≤
        (Fintype.card V : ℚ) * ((Fintype.card V - 1 : ℕ) : ℚ) := by
    rw [Finset.sum_add_distrib]
    exact_mod_cast hopp
  have hlhs : ∑ _v : V, (yHarmonic K a + yHarmonic K b) * r =
      (Fintype.card V : ℚ) * ((yHarmonic K a + yHarmonic K b) * r) := by
    simp [Finset.sum_const, nsmul_eq_mul]
  have hn_pos : (0 : ℚ) < Fintype.card V := by exact_mod_cast Fintype.card_pos (α := V)
  have hlt : (yHarmonic K a + yHarmonic K b) * r < ((Fintype.card V - 1 : ℕ) : ℚ) := by
    nlinarith
  exact (lt_div_iff₀ hr_pos).mpr hlt

/-- **Exact `k = 7` World Record via Pure Harmonic Ball-Growth (`ch(7) ≤ 3/17`).**
Every finite nonempty loopless digraph with minimum outdegree `≥ r ≥ 1` and
`3 * (|V| - 1) ≤ 17 * r` contains a directed cycle of length at most `7`. -/
theorem ch_seven_le_three_seventeenths {V : Type} [Fintype V] [Nonempty V] (G : Digraph V)
    [DecidableRel G.Adj] {r : ℕ} (hr : 1 ≤ r) (hl : ∀ v, ¬ G.Adj v v)
    (hd : ∀ v, r ≤ outdegree G v) (hbound : 3 * (Fintype.card V - 1) ≤ 17 * r) :
    ∃ c, c ≤ 7 ∧ HasDirectedCycleOfLength G c := by
  classical
  by_contra! hno
  have hlt := ch_of_harmonic_balls_contra G hr (k := 7) (by omega) hl hd hno
  have hval : yHarmonic (((7 : ℚ) + 1) / 2) (7 / 2) +
      yHarmonic (((7 : ℚ) + 1) / 2) ((7 + 1) / 2) = 17 / 3 := by
    norm_num [yHarmonic]
  push_cast at hlt
  rw [hval] at hlt
  have hr_pos : (0 : ℚ) < r := by exact_mod_cast hr
  have hmul : (17 : ℚ) / 3 * r < ((Fintype.card V - 1 : ℕ) : ℚ) := (lt_div_iff₀ hr_pos).mp hlt
  have hbound_q : (3 : ℚ) * ((Fintype.card V - 1 : ℕ) : ℚ) ≤ 17 * (r : ℚ) := by
    exact_mod_cast hbound
  linarith

/-! ### Part 6: Theorem 2 — Exact Harmonic Girth Bound (All `g ≥ 4`) -/

private lemma yHarmonic_deficit_le {K : ℚ} (hK : 2 ≤ K) :
    ∀ m : ℕ, (m : ℚ) ≤ K →
      (m : ℚ) - yHarmonic K m ≤ ∑ i ∈ Finset.Ico 2 (m + 1), (1 : ℚ) / (K - ((i - 2 : ℕ) : ℚ)) := by
  intro m
  induction m with
  | zero =>
      intro _; simp [yHarmonic]
  | succ m ih =>
      intro hmK
      match m with
      | 0 =>
          simp [yHarmonic]
      | m' + 1 =>
          have hih := ih (by push_cast at hmK ⊢; linarith)
          have hstep_eq := yHarmonic_step_eq hK hmK
          have h0 := yHarmonic_props hK m' (by push_cast at hmK ⊢; linarith)
          have h1 := yHarmonic_props hK (m' + 1) (by push_cast at hmK ⊢; linarith)
          have hdiff_le_one : yHarmonic K (m' + 1) - yHarmonic K m' ≤ 1 := by
            linarith [(h1.2.2 m' rfl).2]
          have hdiff_nonneg : 0 ≤ yHarmonic K (m' + 1) - yHarmonic K m' := by
            linarith [(h1.2.2 m' rfl).1]
          have hKm'_pos : 0 < K - (m' : ℚ) := by push_cast at hmK; linarith
          have hKu_ge : K - (m' : ℚ) ≤ K - yHarmonic K m' := by linarith [h0.1]
          have hKu_pos : 0 < K - yHarmonic K m' := by linarith
          have hinc : (((m' + 2 : ℕ) : ℚ) - yHarmonic K (m' + 2)) -
              (((m' + 1 : ℕ) : ℚ) - yHarmonic K (m' + 1)) ≤ (1 : ℚ) / (K - (m' : ℚ)) := by
            rw [hstep_eq]
            have hident : (((m' + 2 : ℕ) : ℚ) - (yHarmonic K (m' + 1) +
                (K - yHarmonic K (m' + 1)) / (K - yHarmonic K m'))) -
                (((m' + 1 : ℕ) : ℚ) - yHarmonic K (m' + 1)) =
                (yHarmonic K (m' + 1) - yHarmonic K m') / (K - yHarmonic K m') := by
              push_cast
              field_simp
              ring
            rw [hident]
            calc
              (yHarmonic K (m' + 1) - yHarmonic K m') / (K - yHarmonic K m')
                  ≤ 1 / (K - yHarmonic K m') :=
                    div_le_div_of_nonneg_right hdiff_le_one hKu_pos.le
              _ ≤ 1 / (K - (m' : ℚ)) :=
                    one_div_le_one_div_of_le hKm'_pos hKu_ge
          have hsum_split :
              ∑ i ∈ Finset.Ico 2 (m' + 2 + 1), (1 : ℚ) / (K - ((i - 2 : ℕ) : ℚ)) =
                (∑ i ∈ Finset.Ico 2 (m' + 1 + 1), (1 : ℚ) / (K - ((i - 2 : ℕ) : ℚ))) +
                  (1 : ℚ) / (K - (m' : ℚ)) := by
            rw [Finset.sum_Ico_succ_top (by omega)]
            simp
          linarith

/-- **Theorem 2 (Exact Harmonic Girth Bound).** Every finite nonempty loopless digraph `G`
with minimum outdegree `≥ r ≥ 1` and no directed cycle of length `< g` (`g ≥ 4`) satisfies
`g < (|V| - 1) / r + 2 * H_{⌊g/2⌋} - (if g % 2 = 0 then 3/2 else 1)`. -/
theorem exact_harmonic_girth_bound {V : Type} [Fintype V] [Nonempty V] (G : Digraph V)
    [DecidableRel G.Adj] {r g : ℕ} (hr : 1 ≤ r) (hg : 4 ≤ g) (hl : ∀ v, ¬ G.Adj v v)
    (hd : ∀ v, r ≤ outdegree G v) (hno : ∀ c, c < g → ¬ HasDirectedCycleOfLength G c) :
    (g : ℚ) < ((Fintype.card V - 1 : ℕ) : ℚ) / r +
      2 * (∑ j ∈ Finset.Icc 1 (g / 2), (1 : ℚ) / (j : ℚ)) -
      (if g % 2 = 0 then (3 / 2 : ℚ) else 1) := by
  classical
  let k := g - 1
  have hk3 : 3 ≤ k := by omega
  have hno' : ∀ c, c ≤ k → ¬ HasDirectedCycleOfLength G c := fun c hc => hno c (by omega)
  have hlt := ch_of_harmonic_balls_contra G hr hk3 hl hd hno'
  have hK_eq : ((k : ℚ) + 1) / 2 = (g : ℚ) / 2 := by
    have : k + 1 = g := by omega
    have hq : (k : ℚ) + 1 = (g : ℚ) := by exact_mod_cast this
    rw [hq]
  rw [hK_eq] at hlt
  have hK2 : (2 : ℚ) ≤ (g : ℚ) / 2 := by
    have : (4 : ℚ) ≤ g := by exact_mod_cast hg
    linarith
  let M := g / 2
  have hM2 : 2 ≤ M := by omega
  by_cases heven : g % 2 = 0
  · rw [if_pos heven]
    have hg_eq : g = 2 * M := by omega
    have hK_M : (g : ℚ) / 2 = (M : ℚ) := by
      have : (g : ℚ) = 2 * (M : ℚ) := by exact_mod_cast hg_eq
      linarith
    have ha_eq : k / 2 = M - 1 := by omega
    have hb_eq : (k + 1) / 2 = M := by omega
    rw [hK_M, ha_eq, hb_eq] at hlt
    have hK2M : (2 : ℚ) ≤ (M : ℚ) := by exact_mod_cast hM2
    have hdef_a := yHarmonic_deficit_le hK2M (M - 1) (by
      have : M - 1 ≤ M := by omega
      exact_mod_cast this)
    have hdef_b := yHarmonic_deficit_le hK2M M le_rfl
    have hsum_a : ∑ i ∈ Finset.Ico 2 (M - 1 + 1), (1 : ℚ) / ((M : ℚ) - ((i - 2 : ℕ) : ℚ)) =
        ∑ j ∈ Finset.Icc 3 M, (1 : ℚ) / (j : ℚ) := by
      refine Finset.sum_bij (fun i _ => M + 2 - i) ?_ ?_ ?_ ?_
      · intro i hi; simp only [mem_Ico, mem_Icc] at hi ⊢; omega
      · intro i1 hi1 i2 hi2 h; simp only [mem_Ico] at hi1 hi2; omega
      · intro j hj
        simp only [mem_Icc] at hj
        refine ⟨M + 2 - j, by simp only [mem_Ico]; omega, by omega⟩
      · intro i hi
        simp only [mem_Ico] at hi
        have hcast : ((M + 2 - i : ℕ) : ℚ) = (M : ℚ) - ((i - 2 : ℕ) : ℚ) := by
          have h1 : i - 2 ≤ M := by omega
          have h2 : M + 2 - i = M - (i - 2) := by omega
          rw [h2, Nat.cast_sub h1]
        rw [hcast]
    have hsum_b : ∑ i ∈ Finset.Ico 2 (M + 1), (1 : ℚ) / ((M : ℚ) - ((i - 2 : ℕ) : ℚ)) =
        ∑ j ∈ Finset.Icc 2 M, (1 : ℚ) / (j : ℚ) := by
      refine Finset.sum_bij (fun i _ => M + 2 - i) ?_ ?_ ?_ ?_
      · intro i hi; simp only [mem_Ico, mem_Icc] at hi ⊢; omega
      · intro i1 hi1 i2 hi2 h; simp only [mem_Ico] at hi1 hi2; omega
      · intro j hj
        simp only [mem_Icc] at hj
        refine ⟨M + 2 - j, by simp only [mem_Ico]; omega, by omega⟩
      · intro i hi
        simp only [mem_Ico] at hi
        have hcast : ((M + 2 - i : ℕ) : ℚ) = (M : ℚ) - ((i - 2 : ℕ) : ℚ) := by
          have h1 : i - 2 ≤ M := by omega
          have h2 : M + 2 - i = M - (i - 2) := by omega
          rw [h2, Nat.cast_sub h1]
        rw [hcast]
    have hH_split2 : ∑ j ∈ Finset.Icc 1 M, (1 : ℚ) / (j : ℚ) =
        1 + ∑ j ∈ Finset.Icc 2 M, (1 : ℚ) / (j : ℚ) := by
      have hdisj : Disjoint ({1} : Finset ℕ) (Finset.Icc 2 M) := by
        simp
      have hu : ({1} : Finset ℕ) ∪ Finset.Icc 2 M = Finset.Icc 1 M := by
        ext j; simp only [mem_union, mem_singleton, mem_Icc]; omega
      rw [← hu, Finset.sum_union hdisj, Finset.sum_singleton]
      norm_num
    have hH_split3 : ∑ j ∈ Finset.Icc 2 M, (1 : ℚ) / (j : ℚ) =
        (1 / 2 : ℚ) + ∑ j ∈ Finset.Icc 3 M, (1 : ℚ) / (j : ℚ) := by
      have hdisj : Disjoint ({2} : Finset ℕ) (Finset.Icc 3 M) := by
        simp
      have hu : ({2} : Finset ℕ) ∪ Finset.Icc 3 M = Finset.Icc 2 M := by
        ext j; simp only [mem_union, mem_singleton, mem_Icc]; omega
      rw [← hu, Finset.sum_union hdisj, Finset.sum_singleton]
      norm_num
    have hg_q : (g : ℚ) = 2 * (M : ℚ) := by exact_mod_cast hg_eq
    have hm1_q : ((M - 1 : ℕ) : ℚ) = (M : ℚ) - 1 := by
      rw [Nat.cast_sub (by omega)]; norm_num
    rw [hsum_a, hm1_q] at hdef_a
    rw [hsum_b] at hdef_b
    linarith
  · rw [if_neg heven]
    have hg_eq : g = 2 * M + 1 := by omega
    have hK_M : (g : ℚ) / 2 = (M : ℚ) + 1 / 2 := by
      have : (g : ℚ) = 2 * (M : ℚ) + 1 := by exact_mod_cast hg_eq
      linarith
    have ha_eq : k / 2 = M := by omega
    have hb_eq : (k + 1) / 2 = M := by omega
    rw [hK_M, ha_eq, hb_eq] at hlt
    have hK2M : (2 : ℚ) ≤ (M : ℚ) + 1 / 2 := by
      have : (2 : ℚ) ≤ (M : ℚ) := by exact_mod_cast hM2
      linarith
    have hdef := yHarmonic_deficit_le hK2M M (by linarith)
    have hsum_le : ∑ i ∈ Finset.Ico 2 (M + 1), (1 : ℚ) / (((M : ℚ) + 1 / 2) - ((i - 2 : ℕ) : ℚ)) ≤
        ∑ j ∈ Finset.Icc 2 M, (1 : ℚ) / (j : ℚ) := by
      have hbij : ∑ i ∈ Finset.Ico 2 (M + 1), (1 : ℚ) / ((M : ℚ) - ((i - 2 : ℕ) : ℚ)) =
          ∑ j ∈ Finset.Icc 2 M, (1 : ℚ) / (j : ℚ) := by
        refine Finset.sum_bij (fun i _ => M + 2 - i) ?_ ?_ ?_ ?_
        · intro i hi; simp only [mem_Ico, mem_Icc] at hi ⊢; omega
        · intro i1 hi1 i2 hi2 h; simp only [mem_Ico] at hi1 hi2; omega
        · intro j hj
          simp only [mem_Icc] at hj
          refine ⟨M + 2 - j, by simp only [mem_Ico]; omega, by omega⟩
        · intro i hi
          simp only [mem_Ico] at hi
          have hcast : ((M + 2 - i : ℕ) : ℚ) = (M : ℚ) - ((i - 2 : ℕ) : ℚ) := by
            have h1 : i - 2 ≤ M := by omega
            have h2 : M + 2 - i = M - (i - 2) := by omega
            rw [h2, Nat.cast_sub h1]
          rw [hcast]
      rw [← hbij]
      refine Finset.sum_le_sum fun i hi => ?_
      simp only [mem_Ico] at hi
      have hpos : (0 : ℚ) < (M : ℚ) - ((i - 2 : ℕ) : ℚ) := by
        have hlt_nat : i - 2 < M := by omega
        have hlt_q : ((i - 2 : ℕ) : ℚ) < (M : ℚ) := by exact_mod_cast hlt_nat
        linarith
      exact one_div_le_one_div_of_le hpos (by linarith)
    have hH_split2 : ∑ j ∈ Finset.Icc 1 M, (1 : ℚ) / (j : ℚ) =
        1 + ∑ j ∈ Finset.Icc 2 M, (1 : ℚ) / (j : ℚ) := by
      have hdisj : Disjoint ({1} : Finset ℕ) (Finset.Icc 2 M) := by
        simp
      have hu : ({1} : Finset ℕ) ∪ Finset.Icc 2 M = Finset.Icc 1 M := by
        ext j; simp only [mem_union, mem_singleton, mem_Icc]; omega
      rw [← hu, Finset.sum_union hdisj, Finset.sum_singleton]
      norm_num
    have hg_q : (g : ℚ) = 2 * (M : ℚ) + 1 := by exact_mod_cast hg_eq
    linarith

/-! ### Part 7: Theorem 3 — Strong-Induction + Harmonic Master Bootstrap -/

private def yHat (k : ℕ) (c : ℚ) : ℕ → ℚ
  | 0 => 0
  | 1 => 1
  | m + 2 =>
      let K : ℚ := ((k : ℚ) + 1) / 2
      let u := yHat k c m
      let w := yHat k c (m + 1)
      if u ≤ K - 1 ∧ w < K then
        min K (max ((1 - c) * w + 1) (w + (K - w) / (K - u)))
      else K

private lemma yHat_le_K {k : ℕ} {c : ℚ} (hk : 3 ≤ k) :
    ∀ m, yHat k c m ≤ ((k : ℚ) + 1) / 2
  | 0 => by
      simp only [yHat]
      have : (3 : ℚ) ≤ k := by exact_mod_cast hk
      linarith
  | 1 => by
      simp only [yHat]
      have : (3 : ℚ) ≤ k := by exact_mod_cast hk
      linarith
  | m + 2 => by
      simp only [yHat]
      split_ifs
      · exact min_le_left _ _
      · exact le_rfl

private theorem ch_of_strong_induction_harmonic (k : ℕ) (c : ℚ) (hk : 3 ≤ k)
    (hc0 : 0 < c) (hc1 : c < 1)
    (hcert : 1 ≤ c * (yHat k c (k / 2) + yHat k c ((k + 1) / 2))) :
    ∀ (V : Type) [Fintype V] [Nonempty V] (G : Digraph V) [DecidableRel G.Adj] (r : ℕ),
      1 ≤ r → (∀ v, ¬ G.Adj v v) → (∀ v, r ≤ outdegree G v) →
      c * (Fintype.card V : ℚ) ≤ (r : ℚ) →
      ∃ l, l ≤ k ∧ HasDirectedCycleOfLength G l := by
  have hmain : ∀ (n : ℕ) (V : Type) [Fintype V] [Nonempty V] (G : Digraph V) [DecidableRel G.Adj]
      (r : ℕ), Fintype.card V = n → 1 ≤ r → (∀ v, ¬ G.Adj v v) →
      (∀ v, r ≤ outdegree G v) → c * (Fintype.card V : ℚ) ≤ (r : ℚ) →
      ∃ l, l ≤ k ∧ HasDirectedCycleOfLength G l := by
    intro n
    induction n using Nat.strong_induction_on with
    | h n ih =>
      intro V _ _ G _ r hn hr hl hd hcn
      classical
      by_contra! hno
      let K : ℚ := ((k : ℚ) + 1) / 2
      have hr_pos : (0 : ℚ) < r := by exact_mod_cast hr
      -- Strong-induction step inside B_{m-1}^+(v)
      have hsi_step : ∀ (v : V) (m : ℕ), 2 ≤ m → m ≤ k →
          (1 - c) * (((outBall G v (m - 1)).card : ℚ) / r) + 1 <
            ((outBall G v m).card : ℚ) / r := by
        intro v m hm2 hmk
        let B1 := outBall G v (m - 1)
        let B2 := outBall G v m
        let L := B2 \ B1
        have hB12 : B1 ⊆ B2 := outBall_mono G v (by omega)
        have hB2_card : B2.card = B1.card + L.card := by
          have hu : B1 ∪ L = B2 := Finset.union_sdiff_of_subset hB12
          rw [← hu, Finset.card_union_of_disjoint Finset.disjoint_sdiff]
        have hB1_ne : B1.Nonempty := by
          have h1 : outBall G v 1 ⊆ B1 := outBall_mono G v (by omega)
          have hcard1 : r ≤ (outBall G v 1).card := by
            simpa [outBall_one, outdegree] using hd v
          exact Finset.card_pos.mp (lt_of_lt_of_le hr (hcard1.trans (Finset.card_le_card h1)))
        have hv_not_B1 : v ∉ B1 := self_notMem_outBall G hl hno (by omega) v
        have hB1_lt_n : B1.card < n := by
          have hsub : B1 ⊆ Finset.univ.erase v := by
            intro w hw
            exact mem_erase.mpr ⟨fun h => hv_not_B1 (h ▸ hw), mem_univ w⟩
          have hle := Finset.card_le_card hsub
          rw [Finset.card_erase_of_mem (mem_univ v), Finset.card_univ, hn] at hle
          have hn_pos : 0 < n := hn ▸ Fintype.card_pos (α := V)
          omega
        let W := ↥B1
        let _ : Fintype W := Fintype.ofFinite W
        let _ : Nonempty W := hB1_ne.coe_sort
        let H : Digraph W := ⟨fun x y => G.Adj x.val y.val⟩
        let _ : DecidableRel H.Adj := fun x y => inferInstanceAs (Decidable (G.Adj x.val y.val))
        have hH_loop : ∀ x : W, ¬ H.Adj x x := fun x => hl x.val
        have hH_card : Fintype.card W = B1.card := Fintype.card_coe B1
        have hex_low : ∃ x : W, (outdegree H x : ℚ) < c * (B1.card : ℚ) := by
          by_contra! hall
          let r' := ⌈c * (B1.card : ℚ)⌉₊
          have hB1_pos : (0 : ℚ) < B1.card := by exact_mod_cast hB1_ne.card_pos
          have hr'_pos : 1 ≤ r' := by
            have hpos : 0 < c * (B1.card : ℚ) := mul_pos hc0 hB1_pos
            exact Nat.ceil_pos.mpr hpos
          have hH_deg : ∀ x : W, r' ≤ outdegree H x := fun x => Nat.ceil_le.mpr (hall x)
          have hH_cn : c * (Fintype.card W : ℚ) ≤ (r' : ℚ) := by
            rw [hH_card]; exact Nat.le_ceil _
          obtain ⟨l, hlk, hcycH⟩ := ih B1.card hB1_lt_n W H r' hH_card hr'_pos hH_loop hH_deg hH_cn
          exact hno l hlk (map_cycle Subtype.val Subtype.val_injective (fun _ _ h => h) hcycH)
        obtain ⟨x, hx_low⟩ := hex_low
        -- Compare outdegree G x.val with outdegree H x + L.card
        have hH_deg_eq : outdegree H x = (B1.filter (G.Adj x.val)).card := by
          let emb : W ↪ V := ⟨Subtype.val, Subtype.val_injective⟩
          have hmap : (Finset.univ.filter (H.Adj x)).map emb = B1.filter (G.Adj x.val) := by
            ext w
            simp only [mem_map, mem_filter, mem_univ, true_and, emb, Function.Embedding.coeFn_mk]
            constructor
            · rintro ⟨y, hy, rfl⟩; exact ⟨y.property, hy⟩
            · rintro ⟨hw, hxw⟩; exact ⟨⟨w, hw⟩, hxw, rfl⟩
          rw [outdegree, ← Finset.card_map emb, hmap]
        have hsub : Finset.univ.filter (G.Adj x.val) ⊆ B1.filter (G.Adj x.val) ∪ L := by
          intro w hw
          have hxw : G.Adj x.val w := (mem_filter.mp hw).2
          have hwB2 : w ∈ B2 := by
            have hsucc2 : (m - 1) + 1 = m := by omega
            have hw' := mem_outBall_succ_of_adj G x.property hxw
            rwa [hsucc2] at hw'
          by_cases hwB1 : w ∈ B1
          · exact mem_union_left _ (mem_filter.mpr ⟨hwB1, hxw⟩)
          · exact mem_union_right _ (mem_sdiff.mpr ⟨hwB2, hwB1⟩)
        have hr_le : r ≤ outdegree H x + L.card := by
          rw [hH_deg_eq]
          exact (hd x.val).trans ((Finset.card_le_card hsub).trans (Finset.card_union_le _ _))
        have hr_le_q : (r : ℚ) ≤ (outdegree H x : ℚ) + (L.card : ℚ) := by exact_mod_cast hr_le
        have hL_gt : (r : ℚ) - c * (B1.card : ℚ) < (L.card : ℚ) := by linarith
        have hB2_q : (B2.card : ℚ) = (B1.card : ℚ) + (L.card : ℚ) := by exact_mod_cast hB2_card
        have hdiv : ((r : ℚ) - c * (B1.card : ℚ)) / r < (L.card : ℚ) / r :=
          div_lt_div_of_pos_right hL_gt hr_pos
        have hlhs : ((r : ℚ) - c * (B1.card : ℚ)) / r = 1 - c * ((B1.card : ℚ) / r) := by
          field_simp
        have hrhs : (B2.card : ℚ) / r = (B1.card : ℚ) / r + (L.card : ℚ) / r := by
          rw [hB2_q, add_div]
        linarith
      -- Induction on m: yHat k c m ≤ |outBall G v m| / r for all m ≤ k
      have hgrowth : ∀ (v : V) (m : ℕ), m ≤ k →
          yHat k c m ≤ ((outBall G v m).card : ℚ) / r := by
        intro v m
        induction m using Nat.strong_induction_on with
        | h m ihm =>
          intro hmk
          match m with
          | 0 => simp [yHat, outBall]
          | 1 =>
              have hcard : r ≤ (outBall G v 1).card := by
                simpa [outBall_one, outdegree] using hd v
              have h1 : (1 : ℚ) ≤ ((outBall G v 1).card : ℚ) / r := by
                rw [one_le_div hr_pos]
                exact_mod_cast hcard
              simpa [yHat] using h1
          | m' + 2 =>
              have hih0 := ihm m' (by omega) (by omega)
              have hih1 := ihm (m' + 1) (by omega) (by omega)
              have hy_le_K := yHat_le_K (c := c) hk (m' + 2)
              by_cases hb1 : K ≤ ((outBall G v (m' + 1)).card : ℚ) / r
              · have hmono : ((outBall G v (m' + 1)).card : ℚ) / r ≤
                    ((outBall G v (m' + 2)).card : ℚ) / r :=
                  div_le_div_of_nonneg_right
                    (by exact_mod_cast Finset.card_le_card (outBall_subset_succ G v (m' + 1)))
                    hr_pos.le
                exact hy_le_K.trans (hb1.trans hmono)
              · push Not at hb1
                have hb0_le_b1 : ((outBall G v m').card : ℚ) / r ≤
                    ((outBall G v (m' + 1)).card : ℚ) / r :=
                  div_le_div_of_nonneg_right
                    (by exact_mod_cast Finset.card_le_card (outBall_subset_succ G v m'))
                    hr_pos.le
                have hb0_lt_K : ((outBall G v m').card : ℚ) / r < K := lt_of_le_of_lt hb0_le_b1 hb1
                have hhar := harmonic_step_ineq G hr hl hd hno (m := m' + 2) (by omega) v hb0_lt_K
                simp only [Nat.add_sub_cancel, show m' + 2 - 1 = m' + 1 by omega] at hhar
                by_cases hb0_hi : K - 1 < ((outBall G v m').card : ℚ) / r
                · have hdenom_lt : K - ((outBall G v m').card : ℚ) / r < 1 := by linarith
                  have hdenom_pos : 0 < K - ((outBall G v m').card : ℚ) / r := by linarith
                  have hnum_pos : 0 < K - ((outBall G v (m' + 1)).card : ℚ) / r := by linarith
                  have hfrac_gt : K - ((outBall G v (m' + 1)).card : ℚ) / r <
                      (K - ((outBall G v (m' + 1)).card : ℚ) / r) /
                        (K - ((outBall G v m').card : ℚ) / r) := by
                    rw [lt_div_iff₀ hdenom_pos]
                    nlinarith
                  have hgt_K : K < ((outBall G v (m' + 2)).card : ℚ) / r := by linarith
                  exact hy_le_K.trans hgt_K.le
                · push Not at hb0_hi
                  have hsi := hsi_step v (m' + 2) (by omega) hmk
                  simp only [show m' + 2 - 1 = m' + 1 by omega] at hsi
                  have hu_le : yHat k c m' ≤ K - 1 := hih0.trans hb0_hi
                  have hw_lt : yHat k c (m' + 1) < K := lt_of_le_of_lt hih1 hb1
                  have hsi_mono : (1 - c) * yHat k c (m' + 1) + 1 ≤
                      ((outBall G v (m' + 2)).card : ℚ) / r := by
                    have : (1 - c) * yHat k c (m' + 1) ≤
                        (1 - c) * (((outBall G v (m' + 1)).card : ℚ) / r) :=
                      mul_le_mul_of_nonneg_left hih1 (by linarith)
                    linarith
                  have hhar_mono : yHat k c (m' + 1) +
                      (K - yHat k c (m' + 1)) / (K - yHat k c m') ≤
                      ((outBall G v (m' + 2)).card : ℚ) / r := by
                    have hm := fk_mono hih0 hb0_hi hih1 hw_lt.le
                    linarith
                  have hdef : yHat k c (m' + 2) =
                      min K (max ((1 - c) * yHat k c (m' + 1) + 1)
                        (yHat k c (m' + 1) + (K - yHat k c (m' + 1)) / (K - yHat k c m'))) := by
                    dsimp only [K] at hu_le hw_lt ⊢
                    simp only [yHat, hu_le, hw_lt, and_self, ite_true]
                  rw [hdef]
                  exact (min_le_right _ _).trans (max_le hsi_mono hhar_mono)
      -- Opposite-ball contradiction
      let a := k / 2
      let b := (k + 1) / 2
      have hpoint : ∀ v : V,
          (yHat k c a + yHat k c b) * r ≤
            ((outBall G v a).card : ℚ) + ((outBall G v b).card : ℚ) := by
        intro v
        have hga := hgrowth v a (by omega)
        have hgb := hgrowth v b (by omega)
        have hsum : yHat k c a + yHat k c b ≤
            (((outBall G v a).card : ℚ) + ((outBall G v b).card : ℚ)) / r := by
          rw [add_div]; linarith
        exact (le_div_iff₀ hr_pos).mp hsum
      have hsum_le :
          (Fintype.card V : ℚ) * ((yHat k c a + yHat k c b) * r) ≤
            (Fintype.card V : ℚ) * ((Fintype.card V - 1 : ℕ) : ℚ) := by
        have h1 : ∑ _v : V, (yHat k c a + yHat k c b) * r ≤
            ∑ v : V, (((outBall G v a).card : ℚ) + ((outBall G v b).card : ℚ)) :=
          Finset.sum_le_sum fun v _ => hpoint v
        have h2 : ∑ v : V, (((outBall G v a).card : ℚ) + ((outBall G v b).card : ℚ)) ≤
            (Fintype.card V : ℚ) * ((Fintype.card V - 1 : ℕ) : ℚ) := by
          rw [Finset.sum_add_distrib]
          exact_mod_cast opposite_ball_sum_le G hl hno (a := a) (b := b) (by omega)
        have hlhs : ∑ _v : V, (yHat k c a + yHat k c b) * r =
            (Fintype.card V : ℚ) * ((yHat k c a + yHat k c b) * r) := by
          simp [Finset.sum_const, nsmul_eq_mul]
        linarith
      have hcard_pos : 1 ≤ Fintype.card V := Fintype.card_pos (α := V)
      have hn_pos : (0 : ℚ) < Fintype.card V := by exact_mod_cast hcard_pos
      have hle_n1 : (yHat k c a + yHat k c b) * r ≤ ((Fintype.card V - 1 : ℕ) : ℚ) := by
        nlinarith
      have hn1_lt : ((Fintype.card V - 1 : ℕ) : ℚ) < (Fintype.card V : ℚ) := by
        rw [Nat.cast_sub hcard_pos]
        push_cast
        linarith
      have hsum_nn : 0 ≤ yHat k c a + yHat k c b := by
        have := hpoint (Classical.choice inferInstance)
        have hnn : (0 : ℚ) ≤ ((outBall G (Classical.choice inferInstance) a).card : ℚ) +
            ((outBall G (Classical.choice inferInstance) b).card : ℚ) := by positivity
        nlinarith
      have hcontra : (Fintype.card V : ℚ) ≤ (yHat k c a + yHat k c b) * r := by
        calc
          (Fintype.card V : ℚ) = 1 * (Fintype.card V : ℚ) := by ring
          _ ≤ (c * (yHat k c a + yHat k c b)) * (Fintype.card V : ℚ) :=
                mul_le_mul_of_nonneg_right hcert hn_pos.le
          _ = (yHat k c a + yHat k c b) * (c * (Fintype.card V : ℚ)) := by ring
          _ ≤ (yHat k c a + yHat k c b) * r := mul_le_mul_of_nonneg_left hcn hsum_nn
      linarith
  intro V _ _ G _ r hr hl hd hcn
  exact hmain (Fintype.card V) V G r rfl hr hl hd hcn

/-! ### Part 8: Exact All-Orders Rational Corollaries (`k = 7, 3, 4, 5`) & Dense `n ≤ 2r` -/

/-- **Purely Elementary New World Record for `k = 7` (`ch(7) ≤ 3467/20000 = 0.17335`).**
Every finite nonempty loopless digraph with minimum outdegree `≥ r ≥ 1` and
`3467 * |V| ≤ 20000 * r` contains a directed cycle of length at most `7`. -/
theorem ch_seven_le_3467_20000 {V : Type} [Fintype V] [Nonempty V] (G : Digraph V)
    [DecidableRel G.Adj] {r : ℕ} (hr : 1 ≤ r) (hl : ∀ v, ¬ G.Adj v v)
    (hd : ∀ v, r ≤ outdegree G v) (hbound : 3467 * Fintype.card V ≤ 20000 * r) :
    ∃ c, c ≤ 7 ∧ HasDirectedCycleOfLength G c := by
  refine ch_of_strong_induction_harmonic 7 (3467 / 20000) (by omega) (by norm_num) (by norm_num)
    ?_ V G r hr hl hd ?_
  · norm_num [yHat]
  · have hq : (3467 : ℚ) * (Fintype.card V : ℚ) ≤ 20000 * (r : ℚ) := by exact_mod_cast hbound
    linarith

/-- **Strong-Induction + Harmonic `k = 3` Band (`ch(3) ≤ 191/500 = 0.382`).** -/
theorem ch_three_le_191_500 {V : Type} [Fintype V] [Nonempty V] (G : Digraph V)
    [DecidableRel G.Adj] {r : ℕ} (hr : 1 ≤ r) (hl : ∀ v, ¬ G.Adj v v)
    (hd : ∀ v, r ≤ outdegree G v) (hbound : 191 * Fintype.card V ≤ 500 * r) :
    ∃ c, c ≤ 3 ∧ HasDirectedCycleOfLength G c := by
  refine ch_of_strong_induction_harmonic 3 (191 / 500) (by omega) (by norm_num) (by norm_num)
    ?_ V G r hr hl hd ?_
  · norm_num [yHat]
  · have hq : (191 : ℚ) * (Fintype.card V : ℚ) ≤ 500 * (r : ℚ) := by exact_mod_cast hbound
    linarith

/-- **Strong-Induction + Harmonic `k = 4` Band (`ch(4) ≤ 293/1000 = 0.293`).** -/
theorem ch_four_le_293_1000 {V : Type} [Fintype V] [Nonempty V] (G : Digraph V)
    [DecidableRel G.Adj] {r : ℕ} (hr : 1 ≤ r) (hl : ∀ v, ¬ G.Adj v v)
    (hd : ∀ v, r ≤ outdegree G v) (hbound : 293 * Fintype.card V ≤ 1000 * r) :
    ∃ c, c ≤ 4 ∧ HasDirectedCycleOfLength G c := by
  refine ch_of_strong_induction_harmonic 4 (293 / 1000) (by omega) (by norm_num) (by norm_num)
    ?_ V G r hr hl hd ?_
  · norm_num [yHat]
  · have hq : (293 : ℚ) * (Fintype.card V : ℚ) ≤ 1000 * (r : ℚ) := by exact_mod_cast hbound
    linarith

/-- **Strong-Induction + Harmonic `k = 5` Band (`ch(5) ≤ 2417/10000 = 0.2417`).** -/
theorem ch_five_le_2417_10000 {V : Type} [Fintype V] [Nonempty V] (G : Digraph V)
    [DecidableRel G.Adj] {r : ℕ} (hr : 1 ≤ r) (hl : ∀ v, ¬ G.Adj v v)
    (hd : ∀ v, r ≤ outdegree G v) (hbound : 2417 * Fintype.card V ≤ 10000 * r) :
    ∃ c, c ≤ 5 ∧ HasDirectedCycleOfLength G c := by
  refine ch_of_strong_induction_harmonic 5 (2417 / 10000) (by omega) (by norm_num) (by norm_num)
    ?_ V G r hr hl hd ?_
  · norm_num [yHat]
  · have hq : (2417 : ℚ) * (Fintype.card V : ℚ) ≤ 10000 * (r : ℚ) := by exact_mod_cast hbound
    linarith

private theorem ch_dense_two {V : Type} [Fintype V] [Nonempty V] (G : Digraph V)
    [DecidableRel G.Adj] {r : ℕ} (hr : 1 ≤ r) (hl : ∀ v, ¬ G.Adj v v)
    (hd : ∀ v, r ≤ outdegree G v) (hbound : Fintype.card V ≤ 2 * r) :
    ∃ c, c ≤ ⌈(Fintype.card V : ℚ) / r⌉₊ ∧ HasDirectedCycleOfLength G c := by
  classical
  have hr_lt_n : r < Fintype.card V := by
    let v0 : V := Classical.choice inferInstance
    have hsub : Finset.univ.filter (G.Adj v0) ⊆ Finset.univ.erase v0 := by
      intro w hw
      exact mem_erase.mpr ⟨fun h => hl v0 (h ▸ (mem_filter.mp hw).2), mem_univ w⟩
    have hle := (hd v0).trans (Finset.card_le_card hsub)
    rw [Finset.card_erase_of_mem (mem_univ v0), Finset.card_univ] at hle
    have hpos := Fintype.card_pos (α := V)
    omega
  have hceil2 : 2 ≤ ⌈(Fintype.card V : ℚ) / r⌉₊ := by
    have h1 : (1 : ℚ) < (Fintype.card V : ℚ) / r := by
      rw [one_lt_div (by exact_mod_cast hr)]
      exact_mod_cast hr_lt_n
    exact Nat.lt_ceil.mpr h1
  by_contra! hno
  have hno2 : ∀ u v : V, G.Adj u v → ¬ G.Adj v u := by
    intro u v huv hvu
    have hne : u ≠ v := fun h => hl u (h ▸ huv)
    exact hno 2 hceil2 (digon hne huv hvu)
  let incoming (v : V) := Finset.univ.filter (fun w => G.Adj w v)
  have hat : ∀ v : V, outdegree G v + (incoming v).card ≤ Fintype.card V - 1 := by
    intro v
    have hdisj : Disjoint (Finset.univ.filter (G.Adj v)) (incoming v) := by
      rw [Finset.disjoint_left]
      intro w hw1 hw2
      exact hno2 v w (mem_filter.mp hw1).2 (mem_filter.mp hw2).2
    have hsub : Finset.univ.filter (G.Adj v) ∪ incoming v ⊆ Finset.univ.erase v := by
      intro w hw
      refine mem_erase.mpr ⟨?_, mem_univ w⟩
      rintro rfl
      rcases mem_union.mp hw with h | h
      · exact hl w (mem_filter.mp h).2
      · exact hl w (mem_filter.mp h).2
    change (Finset.univ.filter (G.Adj v)).card + (incoming v).card ≤ Fintype.card V - 1
    rw [← Finset.card_union_of_disjoint hdisj]
    simpa [Finset.card_erase_of_mem (mem_univ v)] using Finset.card_le_card hsub
  have hbal : (∑ v : V, outdegree G v) = ∑ v : V, (incoming v).card := by
    simpa [outdegree, incoming, Finset.bipartiteAbove, Finset.bipartiteBelow] using
      (Finset.sum_card_bipartiteAbove_eq_sum_card_bipartiteBelow
        (s := (Finset.univ : Finset V)) (t := (Finset.univ : Finset V)) G.Adj)
  have hlo : r * Fintype.card V ≤ ∑ v : V, outdegree G v := by
    simpa [Nat.mul_comm] using Finset.sum_le_sum (s := (Finset.univ : Finset V)) (fun v _ => hd v)
  have hhi : (∑ v : V, outdegree G v) + (∑ v : V, (incoming v).card) ≤
      (Fintype.card V - 1) * Fintype.card V := by
    rw [← Finset.sum_add_distrib]
    simpa [Nat.mul_comm] using Finset.sum_le_sum (s := (Finset.univ : Finset V)) (fun v _ => hat v)
  have hmul : (2 * r) * Fintype.card V ≤ (Fintype.card V - 1) * Fintype.card V := by
    calc
      (2 * r) * Fintype.card V = r * Fintype.card V + r * Fintype.card V := by ring
      _ ≤ (∑ v : V, outdegree G v) + (∑ v : V, (incoming v).card) := Nat.add_le_add hlo (hbal ▸ hlo)
      _ ≤ (Fintype.card V - 1) * Fintype.card V := hhi
  have hle := Nat.le_of_mul_le_mul_right hmul (Fintype.card_pos (α := V))
  have hpos := Fintype.card_pos (α := V)
  omega

private lemma ceil_ge_of_mul_lt {n r m : ℕ} (hr : 1 ≤ r) (h : m * r < n) :
    m + 1 ≤ ⌈(n : ℚ) / r⌉₊ := by
  have hlt : (m : ℚ) < (n : ℚ) / r := by
    rw [lt_div_iff₀ (by exact_mod_cast hr)]
    exact_mod_cast h
  exact Nat.lt_ceil.mpr hlt

/-! ### Part 9: Reduction Hypotheses `H1`, `H2` and `main` -/

/-- Remaining small-girth bands `3 ≤ ⌈|V|/r⌉ ≤ 5` (with `2 ≤ r`) strictly outside the
harmonic + strong-induction eliminated regions `191|V| ≤ 500r`, `293|V| ≤ 1000r`, and
`2417|V| ≤ 10000r`. -/
def H1 : Prop :=
  ∀ (V : Type) [Fintype V] [Nonempty V] (G : Digraph V) [DecidableRel G.Adj] (r : ℕ),
    2 ≤ r → (∀ v, ¬ G.Adj v v) → (∀ v, r ≤ outdegree G v) →
    ((500 * r < 191 * Fintype.card V ∧ Fintype.card V ≤ 3 * r) ∨
     (1000 * r < 293 * Fintype.card V ∧ Fintype.card V ≤ 4 * r) ∨
     (10000 * r < 2417 * Fintype.card V ∧ Fintype.card V ≤ 5 * r)) →
    ∃ k, k ≤ ⌈(Fintype.card V : ℚ) / r⌉₊ ∧ HasDirectedCycleOfLength G k

/-- Higher target girth regime `6 ≤ ⌈|V|/r⌉` (i.e. `5 * r < |V|`) with `2 ≤ r`. -/
def H2 : Prop :=
  ∀ (V : Type) [Fintype V] [Nonempty V] (G : Digraph V) [DecidableRel G.Adj] (r : ℕ),
    2 ≤ r → (∀ v, ¬ G.Adj v v) → (∀ v, r ≤ outdegree G v) →
    5 * r < Fintype.card V →
    ∃ k, k ≤ ⌈(Fintype.card V : ℚ) / r⌉₊ ∧ HasDirectedCycleOfLength G k

theorem main : H1 → H2 → OMA.R_opg_caccetta_haggkvist_conjecture_R2.H2 := by
  intro h1 h2 V _ _ G _ r hr hl hd h2r
  by_cases hr1 : r = 1
  · subst hr1
    have hex : ∀ v : V, ∃ w : V, G.Adj v w := fun v => by
      obtain ⟨w, hw⟩ := Finset.card_pos.mp (hd v)
      exact ⟨w, (mem_filter.mp hw).2⟩
    choose f hf using hex
    obtain ⟨k, hk, hc⟩ := cycle_of_successor G hl f hf
    exact ⟨k, by simpa using hk, hc⟩
  have hr2 : 2 ≤ r := by omega
  by_cases h3r : Fintype.card V ≤ 3 * r
  · by_cases hb3 : 191 * Fintype.card V ≤ 500 * r
    · obtain ⟨c, hc, hcyc⟩ := ch_three_le_191_500 G hr hl hd hb3
      exact ⟨c, hc.trans (ceil_ge_of_mul_lt hr (by omega : 2 * r < Fintype.card V)), hcyc⟩
    · exact h1 V G r hr2 hl hd (Or.inl ⟨by omega, h3r⟩)
  by_cases h4r : Fintype.card V ≤ 4 * r
  · by_cases hb4 : 293 * Fintype.card V ≤ 1000 * r
    · obtain ⟨c, hc, hcyc⟩ := ch_four_le_293_1000 G hr hl hd hb4
      exact ⟨c, hc.trans (ceil_ge_of_mul_lt hr (by omega : 3 * r < Fintype.card V)), hcyc⟩
    · exact h1 V G r hr2 hl hd (Or.inr (Or.inl ⟨by omega, h4r⟩))
  by_cases h5r : Fintype.card V ≤ 5 * r
  · by_cases hb5 : 2417 * Fintype.card V ≤ 10000 * r
    · obtain ⟨c, hc, hcyc⟩ := ch_five_le_2417_10000 G hr hl hd hb5
      exact ⟨c, hc.trans (ceil_ge_of_mul_lt hr (by omega : 4 * r < Fintype.card V)), hcyc⟩
    · exact h1 V G r hr2 hl hd (Or.inr (Or.inr ⟨by omega, h5r⟩))
  exact h2 V G r hr2 hl hd (by omega)

end OMA.R_opg_caccetta_haggkvist_conjecture_R2_H2_R2
