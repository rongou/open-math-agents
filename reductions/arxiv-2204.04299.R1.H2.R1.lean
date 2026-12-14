import OMAReductions.R_arxiv_2204_04299_R1
import Mathlib

/-!
# Reduction of Kundu-type 1-factor packing (`arxiv-2204.04299.R1.H2`)

This file reduces `OMA.R_arxiv_2204_04299_R1.H2` (the sufficiency direction of the Brualdi /
Busch–Ferrara–Hartke–Jacobson–Kaul–West conjecture outside constant degree two and `k = 0`)
by proving unconditionally:

1. **Kundu's k-factor theorem** (`kundu_k_factor`): whenever `d` and `d - k` are graphic
   (`0 < k`, `∀ v, k ≤ d v`), there exist realizations `G` of `d` and `H` of `d - k` with
   `H ≤ G`. The proof chooses `(G, H)` minimizing the blue discrepancy `|E(H) \ E(G)|` and
   eliminates every blue edge via alternating 2-switches and a maximum red-degree vertex.
2. **Resolution of `k = 1`**: setting `M = G \ H` in Kundu's theorem yields a realization of
   `d` containing a 1-factor unconditionally.
3. **Resolution of all `k`-regular sequences (`∀ v, d v = k`)**: via the explicit 1-factorization
   of `K_{2m}` (circle method), taking the union of `k` disjoint 1-factors yields a `k`-regular
   realization with `k` pairwise edge-disjoint 1-factors.

This reduces the remaining non-regular `k ≥ 2` cases cleanly into two hypotheses:
* `H1`: `2 ≤ k ≤ 5` (the regime established by Seacrest).
* `H2`: `6 ≤ k` (the open general regime).
-/

namespace OMA.R_arxiv_2204_04299_R1_H2_R1

open OMA.S_arxiv_2204_04299
open scoped BigOperators

/-! ### Part 1: Degree-preserving 2-switches and Kundu's k-factor theorem -/

private lemma card_neighborFinset_eq_of_isRealization {n : ℕ} {G : SimpleGraph (Fin n)}
    [DecidableRel G.Adj] {d : Fin n → ℕ} (hG : IsRealization G d) (v : Fin n) :
    (G.neighborFinset v).card = d v := by
  have h1 := hG v
  rw [← G.coe_neighborFinset, Set.ncard_coe_finset] at h1
  exact h1

private def twoSwitch {n : ℕ} (F : SimpleGraph (Fin n)) (a b c e : Fin n)
    (hac : a ≠ c) (hbe : b ≠ e) : SimpleGraph (Fin n) where
  Adj p q :=
    (¬ (s(p, q) = s(a, b) ∨ s(p, q) = s(c, e))) ∧
      (s(p, q) = s(a, c) ∨ s(p, q) = s(b, e) ∨ F.Adj p q)
  symm := ⟨fun p q ⟨h1, h2⟩ => by
    refine ⟨by simpa [Sym2.eq_swap] using h1, ?_⟩
    rcases h2 with h | h | h
    · exact Or.inl (by simpa [Sym2.eq_swap] using h)
    · exact Or.inr (Or.inl (by simpa [Sym2.eq_swap] using h))
    · exact Or.inr (Or.inr h.symm)⟩
  loopless := ⟨fun p ⟨_, h2⟩ => by
    rcases h2 with h | h | h
    · rw [Sym2.eq_iff] at h
      rcases h with ⟨rfl, h'⟩ | ⟨rfl, h'⟩
      · exact hac h'
      · exact hac h'.symm
    · rw [Sym2.eq_iff] at h
      rcases h with ⟨rfl, h'⟩ | ⟨rfl, h'⟩
      · exact hbe h'
      · exact hbe h'.symm
    · exact F.loopless.irrefl p h⟩

private lemma twoSwitch_adj_iff {n : ℕ} (F : SimpleGraph (Fin n)) (a b c e : Fin n)
    (hac : a ≠ c) (hbe : b ≠ e) (p q : Fin n) :
    (twoSwitch F a b c e hac hbe).Adj p q ↔
      (¬ (s(p, q) = s(a, b) ∨ s(p, q) = s(c, e))) ∧
        (s(p, q) = s(a, c) ∨ s(p, q) = s(b, e) ∨ F.Adj p q) :=
  Iff.rfl

private lemma card_insert_erase_eq {α : Type*} [DecidableEq α] (S : Finset α) {x y : α}
    (hx : x ∈ S) (hy : y ∉ S) : (insert y (S.erase x)).card = S.card := by
  have hy' : y ∉ S.erase x := fun h => hy (Finset.mem_of_mem_erase h)
  rw [Finset.card_insert_of_notMem hy', Finset.card_erase_of_mem hx]
  have hpos : 0 < S.card := Finset.card_pos.mpr ⟨x, hx⟩
  omega

private lemma twoSwitch_isRealization {n : ℕ} {F : SimpleGraph (Fin n)} {d : Fin n → ℕ}
    (hF : IsRealization F d) {a b c e : Fin n}
    (hab : a ≠ b) (hac : a ≠ c) (hae : a ≠ e) (hbc : b ≠ c) (hbe : b ≠ e) (hce : c ≠ e)
    (hFab : F.Adj a b) (hFce : F.Adj c e) (hFac : ¬ F.Adj a c) (hFbe : ¬ F.Adj b e) :
    IsRealization (twoSwitch F a b c e hac hbe) d := by
  classical
  let F' := twoSwitch F a b c e hac hbe
  intro v
  rw [← F'.coe_neighborFinset, Set.ncard_coe_finset]
  rw [← card_neighborFinset_eq_of_isRealization hF v]
  by_cases hva : v = a
  · subst v
    have heq : F'.neighborFinset a = insert c ((F.neighborFinset a).erase b) := by
      ext w
      simp only [F', SimpleGraph.mem_neighborFinset, twoSwitch_adj_iff, Finset.mem_insert,
        Finset.mem_erase, Sym2.eq_iff]
      constructor
      · rintro ⟨hno, hyes⟩
        rcases hyes with (⟨_, rfl⟩ | ⟨h1, _⟩) | (⟨h1, _⟩ | ⟨h1, _⟩) | hFw
        · exact Or.inl rfl
        · exact absurd h1 hac
        · exact absurd h1 hab
        · exact absurd h1 hae
        · refine Or.inr ⟨?_, hFw⟩
          intro hwb
          subst hwb
          exact hno (by simp)
      · rintro (rfl | ⟨hwb, hFw⟩)
        · refine ⟨?_, by simp⟩
          rintro ((⟨_, h1⟩ | ⟨h1, _⟩) | (⟨h1, _⟩ | ⟨h1, _⟩))
          · exact hbc.symm h1
          · exact hab h1
          · exact hac h1
          · exact hae h1
        · refine ⟨?_, Or.inr (Or.inr hFw)⟩
          rintro ((⟨_, h1⟩ | ⟨h1, _⟩) | (⟨h1, _⟩ | ⟨h1, _⟩))
          · exact hwb h1
          · exact hab h1
          · exact hac h1
          · exact hae h1
    rw [heq]
    exact card_insert_erase_eq _ (by simpa using hFab) (by simpa using hFac)
  · by_cases hvb : v = b
    · subst v
      have heq : F'.neighborFinset b = insert e ((F.neighborFinset b).erase a) := by
        ext w
        simp only [F', SimpleGraph.mem_neighborFinset, twoSwitch_adj_iff, Finset.mem_insert,
          Finset.mem_erase, Sym2.eq_iff]
        constructor
        · rintro ⟨hno, hyes⟩
          rcases hyes with (⟨h1, _⟩ | ⟨h1, _⟩) | (⟨_, rfl⟩ | ⟨h1, _⟩) | hFw
          · exact absurd h1 hab.symm
          · exact absurd h1 hbc
          · exact Or.inl rfl
          · exact absurd h1 hbe
          · refine Or.inr ⟨?_, hFw⟩
            intro hwa
            subst hwa
            exact hno (by simp)
        · rintro (rfl | ⟨hwa, hFw⟩)
          · refine ⟨?_, by simp⟩
            rintro ((⟨h1, _⟩ | ⟨_, h1⟩) | (⟨h1, _⟩ | ⟨h1, _⟩))
            · exact hab.symm h1
            · exact hae.symm h1
            · exact hbc h1
            · exact hbe h1
          · refine ⟨?_, Or.inr (Or.inr hFw)⟩
            rintro ((⟨h1, _⟩ | ⟨_, h1⟩) | (⟨h1, _⟩ | ⟨h1, _⟩))
            · exact hab.symm h1
            · exact hwa h1
            · exact hbc h1
            · exact hbe h1
      rw [heq]
      exact card_insert_erase_eq _ (by simpa using hFab.symm) (by simpa using hFbe)
    · by_cases hvc : v = c
      · subst v
        have heq : F'.neighborFinset c = insert a ((F.neighborFinset c).erase e) := by
          ext w
          simp only [F', SimpleGraph.mem_neighborFinset, twoSwitch_adj_iff, Finset.mem_insert,
            Finset.mem_erase, Sym2.eq_iff]
          constructor
          · rintro ⟨hno, hyes⟩
            rcases hyes with (⟨h1, _⟩ | ⟨_, rfl⟩) | (⟨h1, _⟩ | ⟨h1, _⟩) | hFw
            · exact absurd h1 hac.symm
            · exact Or.inl rfl
            · exact absurd h1 hbc.symm
            · exact absurd h1 hce
            · refine Or.inr ⟨?_, hFw⟩
              intro hwe
              subst hwe
              exact hno (by simp)
          · rintro (rfl | ⟨hwe, hFw⟩)
            · refine ⟨?_, by simp⟩
              rintro ((⟨h1, _⟩ | ⟨h1, _⟩) | (⟨_, h1⟩ | ⟨h1, _⟩))
              · exact hac.symm h1
              · exact hbc.symm h1
              · exact hae h1
              · exact hce h1
            · refine ⟨?_, Or.inr (Or.inr hFw)⟩
              rintro ((⟨h1, _⟩ | ⟨h1, _⟩) | (⟨_, h1⟩ | ⟨h1, _⟩))
              · exact hac.symm h1
              · exact hbc.symm h1
              · exact hwe h1
              · exact hce h1
        rw [heq]
        exact card_insert_erase_eq _ (by simpa using hFce) (by simpa using fun h => hFac h.symm)
      · by_cases hve : v = e
        · subst v
          have heq : F'.neighborFinset e = insert b ((F.neighborFinset e).erase c) := by
            ext w
            simp only [F', SimpleGraph.mem_neighborFinset, twoSwitch_adj_iff, Finset.mem_insert,
              Finset.mem_erase, Sym2.eq_iff]
            constructor
            · rintro ⟨hno, hyes⟩
              rcases hyes with (⟨h1, _⟩ | ⟨h1, _⟩) | (⟨h1, _⟩ | ⟨_, rfl⟩) | hFw
              · exact absurd h1 hae.symm
              · exact absurd h1 hce.symm
              · exact absurd h1 hbe.symm
              · exact Or.inl rfl
              · refine Or.inr ⟨?_, hFw⟩
                intro hwc
                subst hwc
                exact hno (by simp)
            · rintro (rfl | ⟨hwc, hFw⟩)
              · refine ⟨?_, by simp⟩
                rintro ((⟨h1, _⟩ | ⟨h1, _⟩) | (⟨h1, _⟩ | ⟨_, h1⟩))
                · exact hae.symm h1
                · exact hbe.symm h1
                · exact hce.symm h1
                · exact hbc h1
              · refine ⟨?_, Or.inr (Or.inr hFw)⟩
                rintro ((⟨h1, _⟩ | ⟨h1, _⟩) | (⟨h1, _⟩ | ⟨_, h1⟩))
                · exact hae.symm h1
                · exact hbe.symm h1
                · exact hce.symm h1
                · exact hwc h1
          rw [heq]
          exact card_insert_erase_eq _ (by simpa using hFce.symm)
            (by simpa using fun h => hFbe h.symm)
        · have heq : F'.neighborFinset v = F.neighborFinset v := by
            ext w
            simp only [F', SimpleGraph.mem_neighborFinset, twoSwitch_adj_iff, Sym2.eq_iff]
            constructor
            · rintro ⟨_, (⟨h1, _⟩ | ⟨h1, _⟩) | (⟨h1, _⟩ | ⟨h1, _⟩) | hFw⟩
              · exact absurd h1 hva
              · exact absurd h1 hvc
              · exact absurd h1 hvb
              · exact absurd h1 hve
              · exact hFw
            · intro hFw
              refine ⟨?_, Or.inr (Or.inr hFw)⟩
              rintro ((⟨h1, _⟩ | ⟨h1, _⟩) | (⟨h1, _⟩ | ⟨h1, _⟩))
              · exact hva h1
              · exact hvb h1
              · exact hvc h1
              · exact hve h1
          rw [heq]

private noncomputable def bluePairs {n : ℕ} (G H : SimpleGraph (Fin n)) :
    Finset (Fin n × Fin n) := by
  classical
  exact Finset.univ.filter (fun p => H.Adj p.1 p.2 ∧ ¬ G.Adj p.1 p.2)

private lemma kundu_k_factor {n k : ℕ} (hk : 0 < k) {d : Fin n → ℕ}
    (hdk : ∀ v, k ≤ d v) (hg : IsGraphic d) (hr : IsGraphic (fun v => d v - k)) :
    ∃ G H : SimpleGraph (Fin n),
      IsRealization G d ∧ IsRealization H (fun v => d v - k) ∧ H ≤ G := by
  classical
  have hex : ∃ m : ℕ, ∃ G H : SimpleGraph (Fin n),
      IsRealization G d ∧ IsRealization H (fun v => d v - k) ∧ (bluePairs G H).card = m := by
    obtain ⟨G, hG⟩ := hg
    obtain ⟨H, hH⟩ := hr
    exact ⟨(bluePairs G H).card, G, H, hG, hH, rfl⟩
  let m₀ := Nat.find hex
  obtain ⟨G, H, hG, hH, hm₀⟩ := Nat.find_spec hex
  have hmin : ∀ G' H' : SimpleGraph (Fin n),
      IsRealization G' d → IsRealization H' (fun v => d v - k) →
      m₀ ≤ (bluePairs G' H').card := fun G' H' hG' hH' =>
    Nat.find_min' hex ⟨G', H', hG', hH', rfl⟩
  let redNbhd : Fin n → Finset (Fin n) :=
    fun v => Finset.univ.filter (fun w => G.Adj v w ∧ ¬ H.Adj v w)
  let blueNbhd : Fin n → Finset (Fin n) :=
    fun v => Finset.univ.filter (fun w => H.Adj v w ∧ ¬ G.Adj v w)
  have hdeg_rel : ∀ v : Fin n, (redNbhd v).card = (blueNbhd v).card + k := by
    intro v
    let common := Finset.univ.filter (fun w => G.Adj v w ∧ H.Adj v w)
    have hGsplit : G.neighborFinset v = common ∪ redNbhd v := by
      ext w
      simp only [SimpleGraph.mem_neighborFinset, Finset.mem_union, common, redNbhd,
        Finset.mem_filter, Finset.mem_univ, true_and]
      tauto
    have hGdisj : Disjoint common (redNbhd v) := by
      rw [Finset.disjoint_left]
      intro w hw1 hw2
      simp only [common, redNbhd, Finset.mem_filter, Finset.mem_univ, true_and] at hw1 hw2
      exact hw2.2 hw1.2
    have hHsplit : H.neighborFinset v = common ∪ blueNbhd v := by
      ext w
      simp only [SimpleGraph.mem_neighborFinset, Finset.mem_union, common, blueNbhd,
        Finset.mem_filter, Finset.mem_univ, true_and]
      tauto
    have hHdisj : Disjoint common (blueNbhd v) := by
      rw [Finset.disjoint_left]
      intro w hw1 hw2
      simp only [common, blueNbhd, Finset.mem_filter, Finset.mem_univ, true_and] at hw1 hw2
      exact hw2.2 hw1.1
    have hGcard : d v = common.card + (redNbhd v).card := by
      rw [← card_neighborFinset_eq_of_isRealization hG v, hGsplit,
        Finset.card_union_of_disjoint hGdisj]
    have hHcard : d v - k = common.card + (blueNbhd v).card := by
      rw [← card_neighborFinset_eq_of_isRealization hH v, hHsplit,
        Finset.card_union_of_disjoint hHdisj]
    have hv := hdk v
    omega
  have hbridge : ∀ u v x y : Fin n,
      (H.Adj u v ∧ ¬ G.Adj u v) → (G.Adj u x ∧ ¬ H.Adj u x) → (G.Adj v y ∧ ¬ H.Adj v y) →
      x ≠ y → (G.Adj x y ∧ ¬ H.Adj x y) := by
    intro u v x y hBuv hRux hRvy hxy
    have huv : u ≠ v := H.ne_of_adj hBuv.1
    have hux : u ≠ x := G.ne_of_adj hRux.1
    have hvy : v ≠ y := G.ne_of_adj hRvy.1
    have hvx : v ≠ x := fun h => hRux.2 (h ▸ hBuv.1)
    have huy : u ≠ y := fun h => hRvy.2 (h ▸ hBuv.1.symm)
    by_contra hnotR
    by_cases hHxy : H.Adj x y
    · let H' := twoSwitch H u v x y hux hvy
      have hH' : IsRealization H' (fun w => d w - k) :=
        twoSwitch_isRealization hH huv hux huy hvx hvy hxy hBuv.1 hHxy hRux.2 hRvy.2
      have hsub : bluePairs G H' ⊂ bluePairs G H := by
        rw [Finset.ssubset_iff_subset_ne]
        refine ⟨?_, ?_⟩
        · intro ⟨p, q⟩ hpq
          simp only [bluePairs, Finset.mem_filter, Finset.mem_univ, true_and, H',
            twoSwitch_adj_iff] at hpq ⊢
          rcases hpq with ⟨⟨hno, hyes⟩, hnG⟩
          refine ⟨?_, hnG⟩
          rcases hyes with h1 | h2 | hHpq
          · exfalso
            rw [Sym2.eq_iff] at h1
            rcases h1 with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
            · exact hnG hRux.1
            · exact hnG hRux.1.symm
          · exfalso
            rw [Sym2.eq_iff] at h2
            rcases h2 with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
            · exact hnG hRvy.1
            · exact hnG hRvy.1.symm
          · exact hHpq
        · intro heq
          have hmem : (u, v) ∈ bluePairs G H := by
            simp only [bluePairs, Finset.mem_filter, Finset.mem_univ, true_and]
            exact hBuv
          rw [← heq] at hmem
          simp only [bluePairs, Finset.mem_filter, Finset.mem_univ, true_and, H',
            twoSwitch_adj_iff] at hmem
          exact hmem.1.1 (Or.inl trivial)
      have hlt : (bluePairs G H').card < m₀ := by
        dsimp only [m₀]; rw [← hm₀]; exact Finset.card_lt_card hsub
      exact not_lt_of_ge (hmin G H' hG hH') hlt
    · have hnGxy : ¬ G.Adj x y := fun hGxy => hnotR ⟨hGxy, hHxy⟩
      let G' := twoSwitch G u x v y huv hxy
      have hG' : IsRealization G' d :=
        twoSwitch_isRealization hG hux huv huy hvx.symm hxy hvy hRux.1 hRvy.1 hBuv.2 hnGxy
      have hsub : bluePairs G' H ⊂ bluePairs G H := by
        rw [Finset.ssubset_iff_subset_ne]
        refine ⟨?_, ?_⟩
        · intro ⟨p, q⟩ hpq
          simp only [bluePairs, Finset.mem_filter, Finset.mem_univ, true_and, G',
            twoSwitch_adj_iff] at hpq ⊢
          rcases hpq with ⟨hHpq, hnG'⟩
          refine ⟨hHpq, ?_⟩
          intro hGpq
          apply hnG'
          refine ⟨?_, Or.inr (Or.inr hGpq)⟩
          rintro (h1 | h2)
          · rw [Sym2.eq_iff] at h1
            rcases h1 with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
            · exact hRux.2 hHpq
            · exact hRux.2 hHpq.symm
          · rw [Sym2.eq_iff] at h2
            rcases h2 with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
            · exact hRvy.2 hHpq
            · exact hRvy.2 hHpq.symm
        · intro heq
          have hmem : (u, v) ∈ bluePairs G H := by
            simp only [bluePairs, Finset.mem_filter, Finset.mem_univ, true_and]
            exact hBuv
          rw [← heq] at hmem
          simp only [bluePairs, Finset.mem_filter, Finset.mem_univ, true_and, G',
            twoSwitch_adj_iff] at hmem
          apply hmem.2
          refine ⟨?_, Or.inl trivial⟩
          rintro (h1 | h2)
          · rw [Sym2.eq_iff] at h1
            rcases h1 with ⟨_, h⟩ | ⟨h, _⟩
            · exact hvx h
            · exact hux h
          · rw [Sym2.eq_iff] at h2
            rcases h2 with ⟨h, _⟩ | ⟨h, _⟩
            · exact huv h
            · exact huy h
      have hlt : (bluePairs G' H).card < m₀ := by
        dsimp only [m₀]; rw [← hm₀]; exact Finset.card_lt_card hsub
      exact not_lt_of_ge (hmin G' H hG' hH) hlt
  have hle : H ≤ G := by
    intro a b hHab
    by_contra hnGab
    have hne_univ : (Finset.univ : Finset (Fin n)).Nonempty := ⟨a, Finset.mem_univ a⟩
    obtain ⟨u, _, humax⟩ := Finset.exists_max_image Finset.univ (fun w => (redNbhd w).card) hne_univ
    have ha_blue : 1 ≤ (blueNbhd a).card := Finset.card_pos.mpr
      ⟨b, by simp [blueNbhd, hHab, hnGab]⟩
    have ha_red := hdeg_rel a
    have hu_red_ge : k + 1 ≤ (redNbhd u).card := by
      have := humax a (Finset.mem_univ a)
      omega
    have hu_blue_pos : 0 < (blueNbhd u).card := by
      have := hdeg_rel u
      omega
    obtain ⟨v, hv_mem⟩ := Finset.card_pos.mp hu_blue_pos
    have hBuv : H.Adj u v ∧ ¬ G.Adj u v := by
      simpa [blueNbhd] using hv_mem
    have hv_blue_pos : 1 ≤ (blueNbhd v).card := Finset.card_pos.mpr
      ⟨u, by simp [blueNbhd, hBuv.1.symm]; exact fun h => hBuv.2 h.symm⟩
    have hv_red_pos : 0 < (redNbhd v).card := by
      have := hdeg_rel v
      omega
    obtain ⟨y, hy_mem⟩ := Finset.card_pos.mp hv_red_pos
    have hRvy : G.Adj v y ∧ ¬ H.Adj v y := by
      simpa [redNbhd] using hy_mem
    have hy_le : (redNbhd y).card ≤ (redNbhd u).card := humax y (Finset.mem_univ y)
    have hv_not_u : v ∉ redNbhd u := by
      simp [redNbhd, hBuv.2]
    have hu_not_u : u ∉ redNbhd u := by
      simp [redNbhd]
    have huv_ne : u ≠ v := H.ne_of_adj hBuv.1
    by_cases hyu : y ∈ redNbhd u
    · have hRuy : G.Adj u y ∧ ¬ H.Adj u y := by simpa [redNbhd] using hyu
      have hsub : insert u (insert v ((redNbhd u).erase y)) ⊆ redNbhd y := by
        intro z hz
        simp only [Finset.mem_insert, Finset.mem_erase] at hz
        rcases hz with rfl | rfl | ⟨hzy, hzu⟩
        · simp [redNbhd, hRuy.1.symm]; exact fun h => hRuy.2 h.symm
        · simp [redNbhd, hRvy.1.symm]; exact fun h => hRvy.2 h.symm
        · have hRuz : G.Adj u z ∧ ¬ H.Adj u z := by simpa [redNbhd] using hzu
          have hRzy := hbridge u v z y hBuv hRuz hRvy hzy
          simp [redNbhd, hRzy.1.symm]; exact fun h => hRzy.2 h.symm
      have hv_not : v ∉ (redNbhd u).erase y := fun h => hv_not_u (Finset.mem_of_mem_erase h)
      have hu_not : u ∉ insert v ((redNbhd u).erase y) := by
        simp only [Finset.mem_insert, not_or]
        exact ⟨huv_ne, fun h => hu_not_u (Finset.mem_of_mem_erase h)⟩
      have hcard := Finset.card_le_card hsub
      rw [Finset.card_insert_of_notMem hu_not, Finset.card_insert_of_notMem hv_not,
        Finset.card_erase_of_mem hyu] at hcard
      omega
    · have hsub : insert v (redNbhd u) ⊆ redNbhd y := by
        intro z hz
        simp only [Finset.mem_insert] at hz
        rcases hz with rfl | hzu
        · simp [redNbhd, hRvy.1.symm]; exact fun h => hRvy.2 h.symm
        · have hzy : z ≠ y := fun h => hyu (h ▸ hzu)
          have hRuz : G.Adj u z ∧ ¬ H.Adj u z := by simpa [redNbhd] using hzu
          have hRzy := hbridge u v z y hBuv hRuz hRvy hzy
          simp [redNbhd, hRzy.1.symm]; exact fun h => hRzy.2 h.symm
      have hcard := Finset.card_le_card hsub
      rw [Finset.card_insert_of_notMem hv_not_u] at hcard
      omega
  exact ⟨G, H, hG, hH, hle⟩

private lemma k_eq_one_case {n : ℕ} {d : Fin n → ℕ}
    (hdk : ∀ v, 1 ≤ d v) (hg : IsGraphic d) (hr : IsGraphic (fun v => d v - 1)) :
    ∃ G : SimpleGraph (Fin n), IsRealization G d ∧ HasDisjointOneFactors G 1 := by
  classical
  obtain ⟨G, H, hG, hH, hle⟩ := kundu_k_factor (by omega : 0 < 1) hdk hg hr
  let M : SimpleGraph (Fin n) :=
    { Adj := fun u v => G.Adj u v ∧ ¬ H.Adj u v
      symm := ⟨fun _ _ h => ⟨h.1.symm, fun hh => h.2 hh.symm⟩⟩
      loopless := ⟨fun _ h => G.loopless.irrefl _ h.1⟩ }
  have hM_le : M ≤ G := fun _ _ h => h.1
  have hM_one : IsOneFactorOf M G := by
    refine ⟨hM_le, fun v => ?_⟩
    have hsplit : G.neighborFinset v = H.neighborFinset v ∪ M.neighborFinset v := by
      ext w
      simp only [SimpleGraph.mem_neighborFinset, Finset.mem_union, M]
      constructor
      · intro hGw
        by_cases hHw : H.Adj v w
        · exact Or.inl hHw
        · exact Or.inr ⟨hGw, hHw⟩
      · rintro (hHw | ⟨hGw, _⟩)
        · exact hle hHw
        · exact hGw
    have hdisj : Disjoint (H.neighborFinset v) (M.neighborFinset v) := by
      rw [Finset.disjoint_left]
      intro w h1 h2
      simp only [SimpleGraph.mem_neighborFinset, M] at h1 h2
      exact h2.2 h1
    have hGcard := card_neighborFinset_eq_of_isRealization hG v
    have hHcard := card_neighborFinset_eq_of_isRealization hH v
    have hMcard : (M.neighborFinset v).card = 1 := by
      have hsum : (G.neighborFinset v).card =
          (H.neighborFinset v).card + (M.neighborFinset v).card := by
        rw [hsplit, Finset.card_union_of_disjoint hdisj]
      have hv := hdk v
      omega
    obtain ⟨w, hw⟩ := Finset.card_eq_one.mp hMcard
    refine ⟨w, ?_, ?_⟩
    · have : w ∈ M.neighborFinset v := hw.symm ▸ Finset.mem_singleton_self w
      exact (SimpleGraph.mem_neighborFinset M v w).mp this
    · intro u hu
      have : u ∈ M.neighborFinset v := (SimpleGraph.mem_neighborFinset M v u).mpr hu
      rw [hw, Finset.mem_singleton] at this
      exact this
  refine ⟨G, hG, ⟨fun _ => M, fun _ => hM_one, fun i j hij => absurd (Subsingleton.elim i j) hij⟩⟩

/-! ### Part 2: Circle-method 1-factorization of `K_{2m}` (all `k`-regular sequences) -/

private def circlePartner (m : ℕ) (hm : 0 < m) (c : Fin (2 * m - 1)) (x : Fin (2 * m)) :
    Fin (2 * m) :=
  if hx : x.val = 2 * m - 1 then ⟨c.val, by omega⟩
  else if hxc : x.val = c.val then ⟨2 * m - 1, by omega⟩
  else ⟨(2 * c.val + (2 * m - 1) - x.val) % (2 * m - 1), by
    have hpos : 0 < 2 * m - 1 := by omega
    have hlt := Nat.mod_lt (2 * c.val + (2 * m - 1) - x.val) hpos
    omega⟩

private lemma circlePartner_inv (m : ℕ) (hm : 0 < m) (c : Fin (2 * m - 1)) (x : Fin (2 * m)) :
    circlePartner m hm c (circlePartner m hm c x) = x := by
  have hmod_pos : 0 < 2 * m - 1 := by omega
  have hc_lt : c.val < 2 * m - 1 := c.isLt
  have hx_lt : x.val < 2 * m := x.isLt
  by_cases hx : x.val = 2 * m - 1
  · have h1 : circlePartner m hm c x = ⟨c.val, by omega⟩ := by
      unfold circlePartner; rw [dif_pos hx]
    rw [h1]
    unfold circlePartner
    have hc_ne : c.val ≠ 2 * m - 1 := by omega
    rw [dif_neg hc_ne, dif_pos rfl]
    exact Fin.ext hx.symm
  · by_cases hxc : x.val = c.val
    · have h1 : circlePartner m hm c x = ⟨2 * m - 1, by omega⟩ := by
        unfold circlePartner; rw [dif_neg hx, dif_pos hxc]
      rw [h1]
      unfold circlePartner
      rw [dif_pos rfl]
      exact Fin.ext hxc.symm
    · let q := 2 * m - 1
      let y := (2 * c.val + q - x.val) % q
      have h1 : circlePartner m hm c x =
          ⟨y, by have := Nat.mod_lt (2 * c.val + q - x.val) (show 0 < q by omega); omega⟩ := by
        unfold circlePartner; rw [dif_neg hx, dif_neg hxc]
      rw [h1]
      have hlt_y : y < q := Nat.mod_lt _ hmod_pos
      have hy_ne1 : y ≠ q := ne_of_lt hlt_y
      have hy_ne2 : y ≠ c.val := by
        intro heq
        have h1' : y = c.val % q := by rw [heq, Nat.mod_eq_of_lt hc_lt]
        have h2 : (2 * c.val + q - x.val) + x.val = 2 * c.val + q := by omega
        have h3 : (2 * c.val + q) % q = (c.val + x.val) % q := by
          calc (2 * c.val + q) % q
              = ((2 * c.val + q - x.val) + x.val) % q := by rw [h2]
            _ = (y + x.val % q) % q := Nat.add_mod _ _ _
            _ = (c.val % q + x.val % q) % q := by rw [h1']
            _ = (c.val + x.val) % q := (Nat.add_mod _ _ _).symm
        have h4 : (2 * c.val + q) % q = (c.val + c.val) % q := by
          rw [show 2 * c.val + q = (c.val + c.val) + q by omega, Nat.add_mod_right]
        rw [h4] at h3
        by_cases hle : x.val ≤ c.val
        · have hdiv : q ∣ (c.val - x.val) := by
            have := Nat.modEq_iff_dvd' (by omega : c.val + x.val ≤ c.val + c.val) |>.mp h3.symm
            simpa [show c.val + c.val - (c.val + x.val) = c.val - x.val by omega] using this
          have hzero : c.val - x.val = 0 := Nat.eq_zero_of_dvd_of_lt hdiv (by omega)
          exact hxc (by omega)
        · have hdiv : q ∣ (x.val - c.val) := by
            have := Nat.modEq_iff_dvd' (by omega : c.val + c.val ≤ c.val + x.val) |>.mp h3
            simpa [show c.val + x.val - (c.val + c.val) = x.val - c.val by omega] using this
          have hzero : x.val - c.val = 0 := Nat.eq_zero_of_dvd_of_lt hdiv (by omega)
          exact hxc (by omega)
      unfold circlePartner
      rw [dif_neg hy_ne1, dif_neg hy_ne2]
      apply Fin.ext
      dsimp only
      have hsum_mod : (y + x.val) % q = (2 * c.val) % q := by
        have h2 : (2 * c.val + q - x.val) + x.val = 2 * c.val + q := by omega
        calc (y + x.val) % q
            = (y % q + x.val % q) % q := Nat.add_mod _ _ _
          _ = ((2 * c.val + q - x.val) % q + x.val % q) % q := by rw [Nat.mod_mod]
          _ = ((2 * c.val + q - x.val) + x.val) % q := (Nat.add_mod _ _ _).symm
          _ = (2 * c.val + q) % q := by rw [h2]
          _ = (2 * c.val) % q := Nat.add_mod_right _ _
      let z := (2 * c.val + q - y) % q
      have hres_mod : (z + y) % q = (2 * c.val) % q := by
        have h2 : (2 * c.val + q - y) + y = 2 * c.val + q := by omega
        calc (z + y) % q
            = (z % q + y % q) % q := Nat.add_mod _ _ _
          _ = ((2 * c.val + q - y) % q + y % q) % q := by rw [Nat.mod_mod]
          _ = ((2 * c.val + q - y) + y) % q := (Nat.add_mod _ _ _).symm
          _ = (2 * c.val + q) % q := by rw [h2]
          _ = (2 * c.val) % q := Nat.add_mod_right _ _
      have hz_lt : z < q := Nat.mod_lt _ hmod_pos
      have hzx : (z + y) % q = (x.val + y) % q := by
        rw [hres_mod, Nat.add_comm x.val y, hsum_mod]
      change z = x.val
      by_cases hle : z ≤ x.val
      · have hdiv : q ∣ (x.val - z) := by
          have := Nat.modEq_iff_dvd' (by omega : z + y ≤ x.val + y) |>.mp hzx
          simpa [show x.val + y - (z + y) = x.val - z by omega] using this
        have hzero : x.val - z = 0 := Nat.eq_zero_of_dvd_of_lt hdiv (by omega)
        omega
      · have hdiv : q ∣ (z - x.val) := by
          have := Nat.modEq_iff_dvd' (by omega : x.val + y ≤ z + y) |>.mp hzx.symm
          simpa [show z + y - (x.val + y) = z - x.val by omega] using this
        have hzero : z - x.val = 0 := Nat.eq_zero_of_dvd_of_lt hdiv (by omega)
        omega

private lemma circlePartner_ne_self (m : ℕ) (hm : 0 < m) (c : Fin (2 * m - 1)) (x : Fin (2 * m)) :
    circlePartner m hm c x ≠ x := by
  have hmod_pos : 0 < 2 * m - 1 := by omega
  have hc_lt : c.val < 2 * m - 1 := c.isLt
  have hx_lt : x.val < 2 * m := x.isLt
  intro heq
  have hval := congrArg Fin.val heq
  by_cases hx : x.val = 2 * m - 1
  · unfold circlePartner at hval; rw [dif_pos hx] at hval; dsimp only at hval; omega
  · by_cases hxc : x.val = c.val
    · unfold circlePartner at hval; rw [dif_neg hx, dif_pos hxc] at hval; dsimp only at hval; omega
    · unfold circlePartner at hval; rw [dif_neg hx, dif_neg hxc] at hval; dsimp only at hval
      let q := 2 * m - 1
      have h2 : (2 * c.val + q - x.val) + x.val = 2 * c.val + q := by omega
      have h3 : (2 * x.val) % q = (2 * c.val) % q := by
        calc (2 * x.val) % q
            = (x.val + x.val) % q := by ring_nf
          _ = ((2 * c.val + q - x.val) % q + x.val) % q := by
              congr 1; exact congrArg (· + x.val) hval.symm
          _ = ((2 * c.val + q - x.val) % q % q + x.val % q) % q := Nat.add_mod _ _ _
          _ = ((2 * c.val + q - x.val) % q + x.val % q) % q := by rw [Nat.mod_mod]
          _ = ((2 * c.val + q - x.val) + x.val) % q := (Nat.add_mod _ _ _).symm
          _ = (2 * c.val + q) % q := by rw [h2]
          _ = (2 * c.val) % q := Nat.add_mod_right _ _
      have hcop : Nat.Coprime 2 q :=
        Nat.coprime_two_left.mpr (Nat.odd_iff.mpr (by omega : q % 2 = 1))
      by_cases hle : x.val ≤ c.val
      · have hdiv2 : q ∣ 2 * (c.val - x.val) := by
          have := Nat.modEq_iff_dvd' (by omega : 2 * x.val ≤ 2 * c.val) |>.mp h3
          simpa [show 2 * c.val - 2 * x.val = 2 * (c.val - x.val) by omega] using this
        have hdiv : q ∣ (c.val - x.val) := hcop.symm.dvd_of_dvd_mul_left hdiv2
        have hzero : c.val - x.val = 0 := Nat.eq_zero_of_dvd_of_lt hdiv (by omega)
        exact hxc (by omega)
      · have hdiv2 : q ∣ 2 * (x.val - c.val) := by
          have := Nat.modEq_iff_dvd' (by omega : 2 * c.val ≤ 2 * x.val) |>.mp h3.symm
          simpa [show 2 * x.val - 2 * c.val = 2 * (x.val - c.val) by omega] using this
        have hdiv : q ∣ (x.val - c.val) := hcop.symm.dvd_of_dvd_mul_left hdiv2
        have hzero : x.val - c.val = 0 := Nat.eq_zero_of_dvd_of_lt hdiv (by omega)
        exact hxc (by omega)

private lemma circlePartner_inj_color (m : ℕ) (hm : 0 < m) {c₁ c₂ : Fin (2 * m - 1)}
    (hne : c₁ ≠ c₂) (x : Fin (2 * m)) :
    circlePartner m hm c₁ x ≠ circlePartner m hm c₂ x := by
  have hmod_pos : 0 < 2 * m - 1 := by omega
  have hc₁_lt : c₁.val < 2 * m - 1 := c₁.isLt
  have hc₂_lt : c₂.val < 2 * m - 1 := c₂.isLt
  have hx_lt : x.val < 2 * m := x.isLt
  intro heq
  have hval := congrArg Fin.val heq
  by_cases hx : x.val = 2 * m - 1
  · unfold circlePartner at hval; rw [dif_pos hx, dif_pos hx] at hval; dsimp only at hval
    exact hne (Fin.ext hval)
  · by_cases hxc₁ : x.val = c₁.val
    · have hxc₂ : x.val ≠ c₂.val := fun h => hne (Fin.ext (hxc₁.symm.trans h))
      unfold circlePartner at hval
      rw [dif_neg hx, dif_pos hxc₁, dif_neg hx, dif_neg hxc₂] at hval
      dsimp only at hval
      have hlt := Nat.mod_lt (2 * c₂.val + (2 * m - 1) - x.val) hmod_pos
      omega
    · by_cases hxc₂ : x.val = c₂.val
      · unfold circlePartner at hval
        rw [dif_neg hx, dif_neg hxc₁, dif_neg hx, dif_pos hxc₂] at hval
        dsimp only at hval
        have hlt := Nat.mod_lt (2 * c₁.val + (2 * m - 1) - x.val) hmod_pos
        omega
      · unfold circlePartner at hval
        rw [dif_neg hx, dif_neg hxc₁, dif_neg hx, dif_neg hxc₂] at hval
        dsimp only at hval
        let q := 2 * m - 1
        have hsum1 : ((2 * c₁.val + q - x.val) % q + x.val) % q = (2 * c₁.val) % q := by
          have h2 : (2 * c₁.val + q - x.val) + x.val = 2 * c₁.val + q := by omega
          calc ((2 * c₁.val + q - x.val) % q + x.val) % q
              = ((2 * c₁.val + q - x.val) % q % q + x.val % q) % q := Nat.add_mod _ _ _
            _ = ((2 * c₁.val + q - x.val) % q + x.val % q) % q := by rw [Nat.mod_mod]
            _ = ((2 * c₁.val + q - x.val) + x.val) % q := (Nat.add_mod _ _ _).symm
            _ = (2 * c₁.val + q) % q := by rw [h2]
            _ = (2 * c₁.val) % q := Nat.add_mod_right _ _
        have hsum2 : ((2 * c₂.val + q - x.val) % q + x.val) % q = (2 * c₂.val) % q := by
          have h2 : (2 * c₂.val + q - x.val) + x.val = 2 * c₂.val + q := by omega
          calc ((2 * c₂.val + q - x.val) % q + x.val) % q
              = ((2 * c₂.val + q - x.val) % q % q + x.val % q) % q := Nat.add_mod _ _ _
            _ = ((2 * c₂.val + q - x.val) % q + x.val % q) % q := by rw [Nat.mod_mod]
            _ = ((2 * c₂.val + q - x.val) + x.val) % q := (Nat.add_mod _ _ _).symm
            _ = (2 * c₂.val + q) % q := by rw [h2]
            _ = (2 * c₂.val) % q := Nat.add_mod_right _ _
        have h3 : (2 * c₁.val) % q = (2 * c₂.val) % q := by
          rw [← hsum1, hval, hsum2]
        have hcop : Nat.Coprime 2 q :=
          Nat.coprime_two_left.mpr (Nat.odd_iff.mpr (by omega : q % 2 = 1))
        by_cases hle : c₁.val ≤ c₂.val
        · have hdiv2 : q ∣ 2 * (c₂.val - c₁.val) := by
            have := Nat.modEq_iff_dvd' (by omega : 2 * c₁.val ≤ 2 * c₂.val) |>.mp h3
            simpa [show 2 * c₂.val - 2 * c₁.val = 2 * (c₂.val - c₁.val) by omega] using this
          have hdiv : q ∣ (c₂.val - c₁.val) := hcop.symm.dvd_of_dvd_mul_left hdiv2
          have hzero : c₂.val - c₁.val = 0 := Nat.eq_zero_of_dvd_of_lt hdiv (by omega)
          exact hne (Fin.ext (by omega))
        · have hdiv2 : q ∣ 2 * (c₁.val - c₂.val) := by
            have := Nat.modEq_iff_dvd' (by omega : 2 * c₂.val ≤ 2 * c₁.val) |>.mp h3.symm
            simpa [show 2 * c₁.val - 2 * c₂.val = 2 * (c₁.val - c₂.val) by omega] using this
          have hdiv : q ∣ (c₁.val - c₂.val) := hcop.symm.dvd_of_dvd_mul_left hdiv2
          have hzero : c₁.val - c₂.val = 0 := Nat.eq_zero_of_dvd_of_lt hdiv (by omega)
          exact hne (Fin.ext (by omega))

private def circleFactor (m : ℕ) (hm : 0 < m) (c : Fin (2 * m - 1)) :
    SimpleGraph (Fin (2 * m)) where
  Adj x y := y = circlePartner m hm c x
  symm := ⟨fun x y h => by
    subst h
    exact (circlePartner_inv m hm c x).symm⟩
  loopless := ⟨fun x h => circlePartner_ne_self m hm c x h.symm⟩

private lemma regular_case {n k : ℕ} (he : Even n) (hg : IsGraphic (fun _ : Fin n => k)) :
    ∃ G : SimpleGraph (Fin n), IsRealization G (fun _ => k) ∧ HasDisjointOneFactors G k := by
  classical
  obtain ⟨m, hm_eq⟩ := he
  have hn_eq : n = 2 * m := by omega
  subst hn_eq
  by_cases hm0 : m = 0
  · subst hm0
    refine ⟨⊥, fun v => Fin.elim0 v, ⟨fun _ => ⊥, fun _ => ⟨le_rfl, fun v => Fin.elim0 v⟩,
      fun _ _ _ => disjoint_bot_left⟩⟩
  · have hm : 0 < m := Nat.pos_of_ne_zero hm0
    obtain ⟨G₀, hG₀⟩ := hg
    have hk_le : k ≤ 2 * m - 1 := by
      let v0 : Fin (2 * m) := ⟨0, by omega⟩
      have hcard := card_neighborFinset_eq_of_isRealization hG₀ v0
      have hsub : G₀.neighborFinset v0 ⊆ Finset.univ.erase v0 := by
        intro w hw
        exact Finset.mem_erase.mpr ⟨(G₀.ne_of_adj ((SimpleGraph.mem_neighborFinset G₀ v0 w).mp hw)).symm,
          Finset.mem_univ w⟩
      have hle := Finset.card_le_card hsub
      rw [Finset.card_erase_of_mem (Finset.mem_univ v0), Finset.card_univ, Fintype.card_fin] at hle
      omega
    let M : Fin k → SimpleGraph (Fin (2 * m)) := fun i =>
      circleFactor m hm ⟨i.val, by omega⟩
    let G : SimpleGraph (Fin (2 * m)) := ⨆ i : Fin k, M i
    have hdisj : Pairwise fun i j : Fin k => Disjoint (M i) (M j) := by
      intro i j hij
      rw [disjoint_iff]
      ext x y
      simp only [SimpleGraph.inf_adj, SimpleGraph.bot_adj, iff_false, not_and]
      intro h1 h2
      have hcne : (⟨i.val, by omega⟩ : Fin (2 * m - 1)) ≠ ⟨j.val, by omega⟩ := by
        intro h
        exact hij (Fin.ext (congrArg (fun z : Fin (2 * m - 1) => z.val) h))
      exact circlePartner_inj_color m hm hcne x ((Eq.symm h1).trans h2)
    have hreal : IsRealization G (fun _ => k) := by
      intro v
      rw [← G.coe_neighborFinset, Set.ncard_coe_finset]
      have himg : G.neighborFinset v =
          Finset.univ.image (fun i : Fin k => circlePartner m hm ⟨i.val, by omega⟩ v) := by
        ext w
        simp only [G, SimpleGraph.mem_neighborFinset, Finset.mem_image, Finset.mem_univ, true_and]
        rw [SimpleGraph.iSup_adj]
        simp only [M, circleFactor]
        exact ⟨fun ⟨i, h⟩ => ⟨i, h.symm⟩, fun ⟨i, h⟩ => ⟨i, h.symm⟩⟩
      rw [himg, Finset.card_image_of_injective]
      · simp
      · intro i j hij
        by_contra hne
        have hcne : (⟨i.val, by omega⟩ : Fin (2 * m - 1)) ≠ ⟨j.val, by omega⟩ := by
          intro h
          exact hne (Fin.ext (congrArg (fun z : Fin (2 * m - 1) => z.val) h))
        exact circlePartner_inj_color m hm hcne v hij
    refine ⟨G, hreal, ⟨M, ?_, hdisj⟩⟩
    intro i
    refine ⟨le_iSup M i, fun v => ⟨circlePartner m hm ⟨i.val, by omega⟩ v, rfl, fun w hw => hw⟩⟩

/-! ### Part 3: Remaining non-regular `k ≥ 2` hypotheses -/

/-- Small-factor regime (`2 ≤ k ≤ 5`) for non-regular graphic degree sequences (Seacrest). -/
def H1 : Prop :=
  ∀ n : ℕ, Even n → ∀ d : Fin n → ℕ, IsGraphic d → (∃ v, d v ≠ 2) →
    ∀ k : ℕ, 2 ≤ k → k ≤ 5 → (∀ v, k ≤ d v) → (∃ v, d v ≠ k) → IsGraphic (fun v => d v - k) →
      ∃ G : SimpleGraph (Fin n), IsRealization G d ∧ HasDisjointOneFactors G k

/-- Open general regime (`6 ≤ k`) for non-regular graphic degree sequences. -/
def H2 : Prop :=
  ∀ n : ℕ, Even n → ∀ d : Fin n → ℕ, IsGraphic d → (∃ v, d v ≠ 2) →
    ∀ k : ℕ, 6 ≤ k → (∀ v, k ≤ d v) → (∃ v, d v ≠ k) → IsGraphic (fun v => d v - k) →
      ∃ G : SimpleGraph (Fin n), IsRealization G d ∧ HasDisjointOneFactors G k

theorem main : H1 → H2 → OMA.R_arxiv_2204_04299_R1.H2 := by
  intro h1 h2 n he d hg hd2 k hkpos hdk hr
  by_cases hk1 : k = 1
  · subst hk1
    exact k_eq_one_case hdk hg hr
  · by_cases hreg : ∀ v, d v = k
    · have hdeq : d = fun _ => k := funext hreg
      subst d
      exact regular_case he hg
    · have hnotreg : ∃ v, d v ≠ k := not_forall.mp hreg
      by_cases hk5 : k ≤ 5
      · exact h1 n he d hg hd2 k (by omega) hk5 hdk hnotreg hr
      · exact h2 n he d hg hd2 k (by omega) hdk hnotreg hr

end OMA.R_arxiv_2204_04299_R1_H2_R1
