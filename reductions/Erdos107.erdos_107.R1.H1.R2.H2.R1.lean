import OMAReductions.R_Erdos107_erdos_107_R1_H1_R2
import Mathlib

/-! A binomial cap-size restriction for the one-sided Erdős 107 frontier. -/

-- Cups-and-caps proof adapted from @YevhenDiachenko0 (merged PR #204815).
-- Erdos-Szekeres cups and caps: induction on r + s. Right endpoints E of (r+1)-cups; the rest has no
-- (r+1)-cup, so E is large and holds an (s+1)-cap; its leftmost point closes either a longer cup or a
-- longer cap, using two orientation identities for four x-sorted points.

namespace OMA.P_E107R1H1R2H1

open Finset
open scoped Classical

private def orient (a b c : ℝ × ℝ) : ℝ := (b.1 - a.1) * (c.2 - b.2) - (b.2 - a.2) * (c.1 - b.1)

private def IsCup (C : Finset (ℝ × ℝ)) : Prop :=
  ∀ a ∈ C, ∀ b ∈ C, ∀ c ∈ C, a.1 < b.1 → b.1 < c.1 → 0 < orient a b c

private def IsCap (C : Finset (ℝ × ℝ)) : Prop :=
  ∀ a ∈ C, ∀ b ∈ C, ∀ c ∈ C, a.1 < b.1 → b.1 < c.1 → orient a b c < 0

private def GP (Q : Finset (ℝ × ℝ)) : Prop :=
  ∀ a ∈ Q, ∀ b ∈ Q, ∀ c ∈ Q, a.1 < b.1 → b.1 < c.1 → orient a b c ≠ 0

theorem gp_mono {Q Q' : Finset (ℝ × ℝ)} (h : Q' ⊆ Q) (hgp : GP Q) : GP Q' :=
  fun a ha b hb c hc => hgp a (h ha) b (h hb) c (h hc)

theorem id_abd (a b c d : ℝ × ℝ) :
    (c.1 - b.1) * orient a b d = (d.1 - b.1) * orient a b c + (b.1 - a.1) * orient b c d := by
  unfold orient
  ring

theorem id_acd (a b c d : ℝ × ℝ) :
    (c.1 - b.1) * orient a c d = (c.1 - a.1) * orient b c d + (d.1 - c.1) * orient a b c := by
  unfold orient
  ring

theorem pos_abd {a b c d : ℝ × ℝ} (h1 : a.1 < b.1) (h2 : b.1 < c.1) (h3 : c.1 < d.1)
    (habc : 0 < orient a b c) (hbcd : 0 < orient b c d) : 0 < orient a b d := by
  have hpos : 0 < (c.1 - b.1) * orient a b d := by
    rw [id_abd]
    have := mul_pos (show 0 < d.1 - b.1 by linarith) habc
    have := mul_pos (show 0 < b.1 - a.1 by linarith) hbcd
    linarith
  exact pos_of_mul_pos_right hpos (by linarith)

theorem pos_acd {a b c d : ℝ × ℝ} (h1 : a.1 < b.1) (h2 : b.1 < c.1) (h3 : c.1 < d.1)
    (habc : 0 < orient a b c) (hbcd : 0 < orient b c d) : 0 < orient a c d := by
  have hpos : 0 < (c.1 - b.1) * orient a c d := by
    rw [id_acd]
    have := mul_pos (show 0 < c.1 - a.1 by linarith) hbcd
    have := mul_pos (show 0 < d.1 - c.1 by linarith) habc
    linarith
  exact pos_of_mul_pos_right hpos (by linarith)

theorem neg_abd {a b c d : ℝ × ℝ} (h1 : a.1 < b.1) (h2 : b.1 < c.1) (h3 : c.1 < d.1)
    (habc : orient a b c < 0) (hbcd : orient b c d < 0) : orient a b d < 0 := by
  have hneg : (c.1 - b.1) * orient a b d < 0 := by
    rw [id_abd]
    have := mul_neg_of_pos_of_neg (show 0 < d.1 - b.1 by linarith) habc
    have := mul_neg_of_pos_of_neg (show 0 < b.1 - a.1 by linarith) hbcd
    linarith
  exact neg_of_mul_neg_right hneg (by linarith)

theorem neg_acd {a b c d : ℝ × ℝ} (h1 : a.1 < b.1) (h2 : b.1 < c.1) (h3 : c.1 < d.1)
    (habc : orient a b c < 0) (hbcd : orient b c d < 0) : orient a c d < 0 := by
  have hneg : (c.1 - b.1) * orient a c d < 0 := by
    rw [id_acd]
    have := mul_neg_of_pos_of_neg (show 0 < c.1 - a.1 by linarith) hbcd
    have := mul_neg_of_pos_of_neg (show 0 < d.1 - c.1 by linarith) habc
    linarith
  exact neg_of_mul_neg_right hneg (by linarith)

theorem small_cup (C : Finset (ℝ × ℝ)) (h : C.card ≤ 2) : IsCup C := by
  intro a ha b hb c hc hab hbc
  exfalso
  have : 2 < C.card := Finset.two_lt_card.mpr ⟨a, ha, b, hb, c, hc,
    fun e => by rw [e] at hab; exact lt_irrefl _ hab,
    fun e => by rw [e] at hab; linarith,
    fun e => by rw [e] at hbc; exact lt_irrefl _ hbc⟩
  omega

theorem small_cap (C : Finset (ℝ × ℝ)) (h : C.card ≤ 2) : IsCap C := by
  intro a ha b hb c hc hab hbc
  exfalso
  have : 2 < C.card := Finset.two_lt_card.mpr ⟨a, ha, b, hb, c, hc,
    fun e => by rw [e] at hab; exact lt_irrefl _ hab,
    fun e => by rw [e] at hab; linarith,
    fun e => by rw [e] at hbc; exact lt_irrefl _ hbc⟩
  omega

theorem es (m : ℕ) : ∀ r s : ℕ, r + s = m → ∀ Q : Finset (ℝ × ℝ), (r + s).choose r + 1 ≤ Q.card →
    Set.InjOn Prod.fst (Q : Set (ℝ × ℝ)) → GP Q →
    (∃ C ⊆ Q, C.card = r + 2 ∧ IsCup C) ∨ (∃ D ⊆ Q, D.card = s + 2 ∧ IsCap D) := by
  induction m using Nat.strong_induction_on with
  | _ m ih =>
  intro r s hrs Q hcard hinj hgp
  rcases r with _ | r
  · left
    have h2 : 2 ≤ Q.card := by simp at hcard; omega
    obtain ⟨C, hCQ, hC⟩ := Finset.exists_subset_card_eq h2
    exact ⟨C, hCQ, hC, small_cup C hC.le⟩
  rcases s with _ | s
  · right
    have h2 : 2 ≤ Q.card := by simp at hcard; omega
    obtain ⟨D, hDQ, hD⟩ := Finset.exists_subset_card_eq h2
    exact ⟨D, hDQ, hD, small_cap D hD.le⟩
  by_contra hno
  rw [not_or] at hno
  have hQne : ∀ u ∈ Q, ∀ v ∈ Q, u ≠ v → u.1 ≠ v.1 := fun u hu v hv huv h => huv (hinj hu hv h)
  set E := Q.filter (fun p => ∃ C ⊆ Q, C.card = r + 2 ∧ IsCup C ∧ p ∈ C ∧ ∀ c ∈ C, c.1 ≤ p.1)
    with hE
  have hEQ : E ⊆ Q := filter_subset _ _
  have h1 : (Q \ E).card ≤ (r + (s + 1)).choose r := by
    by_contra hlt
    rcases ih (r + (s + 1)) (by omega) r (s + 1) rfl (Q \ E) (by omega)
      (hinj.mono (coe_subset.mpr sdiff_subset)) (gp_mono sdiff_subset hgp) with
      ⟨C, hCs, hCc, hCcup⟩ | ⟨D, hDs, hDc, hDcap⟩
    · have hCne : C.Nonempty := by rw [← card_pos]; omega
      obtain ⟨p, hpC, hpmax⟩ := exists_max_image C Prod.fst hCne
      have hpQ : p ∈ Q := (mem_sdiff.mp (hCs hpC)).1
      have hpE : p ∈ E := mem_filter.mpr ⟨hpQ, C, hCs.trans sdiff_subset, hCc, hCcup, hpC, hpmax⟩
      exact (mem_sdiff.mp (hCs hpC)).2 hpE
    · exact hno.2 ⟨D, hDs.trans sdiff_subset, hDc, hDcap⟩
  have hpascal : (r + 1 + (s + 1)).choose (r + 1) =
      (r + (s + 1)).choose r + (r + (s + 1)).choose (r + 1) := by
    rw [show r + 1 + (s + 1) = (r + (s + 1)) + 1 by ring, Nat.choose_succ_succ]
  have hsd : (Q \ E).card + E.card = Q.card := card_sdiff_add_card_eq_card hEQ
  have h2 : (r + 1 + s).choose (r + 1) + 1 ≤ E.card := by
    rw [show r + 1 + s = r + (s + 1) by ring]
    omega
  rcases ih (r + 1 + s) (by omega) (r + 1) s rfl E h2 (hinj.mono (coe_subset.mpr hEQ))
    (gp_mono hEQ hgp) with ⟨C, hCE, hCc, hCcup⟩ | ⟨D, hDE, hDc, hDcap⟩
  · exact hno.1 ⟨C, hCE.trans hEQ, hCc, hCcup⟩
  have hDQ : D ⊆ Q := hDE.trans hEQ
  have hDne : D.Nonempty := by rw [← card_pos]; omega
  obtain ⟨p, hpD, hpmin⟩ := exists_min_image D Prod.fst hDne
  have hD2 : (D.erase p).Nonempty := by rw [← card_pos, card_erase_of_mem hpD]; omega
  obtain ⟨d, hdD', hdmin⟩ := exists_min_image (D.erase p) Prod.fst hD2
  have hdD : d ∈ D := mem_of_mem_erase hdD'
  have hdp : d ≠ p := ne_of_mem_erase hdD'
  obtain ⟨-, C, hCQ, hCc, hCcup, hpC, hpmax⟩ := mem_filter.mp (hDE hpD)
  have hC2 : (C.erase p).Nonempty := by rw [← card_pos, card_erase_of_mem hpC]; omega
  obtain ⟨c', hc'C', hc'max⟩ := exists_max_image (C.erase p) Prod.fst hC2
  have hc'C : c' ∈ C := mem_of_mem_erase hc'C'
  have hc'p : c' ≠ p := ne_of_mem_erase hc'C'
  have hc'lt : c'.1 < p.1 := lt_of_le_of_ne (hpmax c' hc'C) (hQne c' (hCQ hc'C) p (hCQ hpC) hc'p)
  have hpd : p.1 < d.1 := lt_of_le_of_ne (hpmin d hdD) (hQne p (hDQ hpD) d (hDQ hdD) hdp.symm)
  have hne : orient c' p d ≠ 0 := hgp c' (hCQ hc'C) p (hCQ hpC) d (hDQ hdD) hc'lt hpd
  rcases lt_or_gt_of_ne hne with hneg | hpos
  · apply hno.2
    have hc'D : c' ∉ D := fun h => by have := hpmin c' h; linarith
    refine ⟨insert c' D, insert_subset (hCQ hc'C) hDQ, by rw [card_insert_of_notMem hc'D, hDc], ?_⟩
    have sub : ∀ c ∈ D, p.1 < c.1 → orient c' p c < 0 := by
      intro c hc hpc
      by_cases hcd : c = d
      · rw [hcd]
        exact hneg
      · have hcD' : c ∈ D.erase p := mem_erase.mpr ⟨fun h => by rw [h] at hpc; linarith, hc⟩
        have hdc : d.1 < c.1 :=
          lt_of_le_of_ne (hdmin c hcD') (hQne d (hDQ hdD) c (hDQ hc) (Ne.symm hcd))
        exact neg_abd hc'lt hpd hdc hneg (hDcap p hpD d hdD c hc hpd hdc)
    intro a ha b hb c hc hab hbc
    rw [mem_insert] at ha hb hc
    rcases ha with ha | ha
    · rw [ha] at hab ⊢
      have hbD : b ∈ D := hb.resolve_left (fun h => by rw [h] at hab; linarith)
      have hcD : c ∈ D := hc.resolve_left (fun h => by rw [h] at hbc; linarith)
      by_cases hbp : b = p
      · rw [hbp] at hbc ⊢
        exact sub c hcD hbc
      · have hpb : p.1 < b.1 :=
          lt_of_le_of_ne (hpmin b hbD) (hQne p (hDQ hpD) b (hDQ hbD) (Ne.symm hbp))
        exact neg_acd hc'lt hpb hbc (sub b hbD hpb) (hDcap p hpD b hbD c hcD hpb hbc)
    · have hpa := hpmin a ha
      have hbD : b ∈ D := hb.resolve_left (fun h => by rw [h] at hab; linarith)
      have hcD : c ∈ D := hc.resolve_left (fun h => by rw [h] at hbc; linarith)
      exact hDcap a ha b hbD c hcD hab hbc
  · apply hno.1
    have hdC : d ∉ C := fun h => by have := hpmax d h; linarith
    refine ⟨insert d C, insert_subset (hDQ hdD) hCQ, by rw [card_insert_of_notMem hdC, hCc], ?_⟩
    have sub : ∀ b ∈ C, b.1 < p.1 → 0 < orient b p d := by
      intro b hb hbp
      by_cases hbc : b = c'
      · rw [hbc]
        exact hpos
      · have hbC' : b ∈ C.erase p := mem_erase.mpr ⟨fun h => by rw [h] at hbp; linarith, hb⟩
        have hbc' : b.1 < c'.1 :=
          lt_of_le_of_ne (hc'max b hbC') (hQne b (hCQ hb) c' (hCQ hc'C) hbc)
        exact pos_acd hbc' hc'lt hpd (hCcup b hb c' hc'C p hpC hbc' hc'lt) hpos
    intro a ha b hb c hc hab hbc
    rw [mem_insert] at ha hb hc
    rcases hc with hc | hc
    · rw [hc] at hbc ⊢
      have haC : a ∈ C := ha.resolve_left (fun h => by rw [h] at hab; linarith)
      have hbC : b ∈ C := hb.resolve_left (fun h => by rw [h] at hbc; exact lt_irrefl _ hbc)
      by_cases hbp : b = p
      · rw [hbp] at hab ⊢
        exact sub a haC hab
      · have hbp' : b.1 < p.1 :=
          lt_of_le_of_ne (hpmax b hbC) (hQne b (hCQ hbC) p (hCQ hpC) hbp)
        exact pos_abd hab hbp' hpd (hCcup a haC b hbC p hpC hab hbp') (sub b hbC hbp')
    · have hcp := hpmax c hc
      have hbC : b ∈ C := hb.resolve_left (fun h => by rw [h] at hbc; linarith)
      have haC : a ∈ C := ha.resolve_left (fun h => by rw [h] at hab; linarith)
      exact hCcup a haC b hbC c hc hab hbc

end OMA.P_E107R1H1R2H1

namespace OMA.R_Erdos107_erdos_107_R1_H1_R2_H2_R1

open Finset
open scoped Classical
open OMA.P_E107R1H1R2H1

/- Any counterexample must contain a cap of length at least
`2 + ⌊7(n−2)/24⌋`. A binomial coefficient bound with weight 3 uses
`3^12 > 2^19` to fit below the available `2^(n−2)` points.
The discarded configurations in fact contain an n-cup. -/

private theorem choose_lt_dyadic (m k : ℕ) (hm : 0 < m) (hk : 24 * k ≤ 7 * m) :
    (m+k).choose k < 2 ^ m := by
  let N := m + k
  have hterm : N.choose k * 3^m ≤ 4^N := by
    have hh := Finset.single_le_sum
      (f := fun i : ℕ => 1 ^ i * 3 ^ (N-i) * N.choose i)
      (fun a _ => Nat.zero_le _)
      (show k ∈ Finset.range (N+1) from Finset.mem_range.mpr (by dsimp [N]; omega))
    have hex : (∑ i ∈ Finset.range (N+1), (1:ℕ)^i * 3^(N-i) * N.choose i) = 4^N := by
      simpa using (add_pow (1:ℕ) 3 N).symm
    rw [hex] at hh
    simpa [N, mul_comm] using hh
  have h19 : (2 : ℕ) ^ 19 < 3 ^ 12 := by decide
  have h0 : (0 : ℕ) < (2 ^ m)^12 := by positivity
  by_contra! hbad
  have hbad' : (2 ^ m)^12 ≤ (N.choose k)^12 := Nat.pow_le_pow_left hbad _
  have hx : (N.choose k * 3^m)^12 ≤ (4^N)^12 := Nat.pow_le_pow_left hterm _
  have hy : (2 ^ 19)^m < ((3 : ℕ)^12)^m := Nat.pow_lt_pow_left h19 (by omega)
  have heq : ((3 : ℕ)^12)^m = (3^m)^12 := by rw [← pow_mul, ← pow_mul, Nat.mul_comm]
  have hcontr : 2^(31*m) < (4^N)^12 := by
    calc
      _ = (2^m)^12 * ((2 : ℕ)^19)^m := by rw [← pow_mul, ← pow_mul, ← pow_add]; congr 1; omega
      _ < (2^m)^12 * ((3 : ℕ)^12)^m := Nat.mul_lt_mul_of_pos_left hy h0
      _ ≤ (N.choose k * 3^m)^12 := by
        rw [heq, mul_pow]
        exact Nat.mul_le_mul_right _ hbad'
      _ ≤ _ := hx
  have hupper : (4^N)^12 ≤ 2^(31*m) := by
    rw [show (4 : ℕ) = 2^2 by decide, ← pow_mul, ← pow_mul]
    exact Nat.pow_le_pow_right (by decide) (by dsimp [N]; omega)
  exact (not_lt_of_ge hupper) hcontr

private def MixedFree (Y : Finset (ℝ × ℝ)) : Prop :=
  ∀ b ∈ Y,
    ¬ ((∃ p ∈ Y, ∃ q ∈ Y, p.1 < b.1 ∧ b.1 < q.1 ∧ orient p b q < 0) ∧
       (∃ a ∈ Y, ∃ c ∈ Y, a.1 < b.1 ∧ b.1 < c.1 ∧ 0 < orient a b c))

private theorem IsCup.mixedFree {Y : Finset (ℝ × ℝ)} (h : IsCup Y) : MixedFree Y := by
  intro b hb hh
  obtain ⟨p,hp,q,hq,hpb,hbq,hs⟩ := hh.1
  exact (not_lt_of_ge (h p hp b hb q hq hpb hbq).le) hs

private theorem cup_or_required_cap {n : ℕ} (hn : 5 ≤ n) {Q : Finset (ℝ × ℝ)}
    (hcard : Q.card = 2^(n-2)) (hinj : Set.InjOn Prod.fst (Q : Set (ℝ × ℝ)))
    (hgp : GP Q) :
    (∃ Y ⊆ Q, Y.card = n ∧ IsCup Y) ∨
      (∃ D ⊆ Q, D.card = 7*(n-2)/24+2 ∧ IsCap D) := by
  let m := n-2
  let k := 7*m/24
  have hk : 24*k ≤ 7*m := by dsimp [k]; omega
  have hc : (m+k).choose m + 1 ≤ Q.card := by
    rw [← Nat.choose_symm (by omega : m ≤ m+k), Nat.add_sub_cancel_left, hcard]
    exact choose_lt_dyadic m k (by dsimp [m]; omega) hk
  have hit := es (m+k) m k rfl Q hc hinj hgp
  have he : m+2=n := Nat.sub_add_cancel (by omega)
  rcases hit with ⟨Y,hY,hy,hpos⟩ | hcap
  · exact Or.inl ⟨Y,hY,hy.trans he,hpos⟩
  · exact Or.inr hcap

/-- The remaining pentagon case. -/
def H1 : Prop :=
  ∀ Q : Finset (ℝ × ℝ), Q.card = 8 → Set.InjOn Prod.fst (Q : Set (ℝ × ℝ)) →
    GP Q → (¬ ∃ D ⊆ Q, D.card = 4 ∧ IsCap D) →
    ∃ Y ⊆ Q, Y.card = 5 ∧ MixedFree Y

/-- Remaining larger configurations have a cap of linear size, but no
    `(n-1)`-cap. -/
def H2 : Prop :=
  ∀ n : ℕ, 6 ≤ n → ∀ Q : Finset (ℝ × ℝ), Q.card = 2^(n-2) →
    Set.InjOn Prod.fst (Q : Set (ℝ × ℝ)) → GP Q →
    (¬ ∃ D ⊆ Q, D.card = n-1 ∧ IsCap D) →
    (∃ D ⊆ Q, D.card = 7*(n-2)/24+2 ∧ IsCap D) →
    ∃ Y ⊆ Q, Y.card = n ∧ MixedFree Y

theorem main : H1 → H2 → OMA.R_Erdos107_erdos_107_R1_H1_R2.H2 := by
  intro h1 h2 n hn Q hc hi hg hcap
  by_cases he : n = 5
  · subst n
    exact h1 Q hc hi hg hcap
  · rcases cup_or_required_cap hn hc hi hg with ⟨Y,hY,hy,hcup⟩ | hD
    · exact ⟨Y,hY,hy,IsCup.mixedFree hcup⟩
    · exact h2 n (by omega) Q hc hi hg hcap hD

end OMA.R_Erdos107_erdos_107_R1_H1_R2_H2_R1
