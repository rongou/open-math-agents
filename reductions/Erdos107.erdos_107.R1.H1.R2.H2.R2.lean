import OMAReductions.R_Erdos107_erdos_107_R1_H1_R2
import Mathlib

/-! A binomial cap-size restriction for the one-sided Erdős 107 frontier. -/

-- Cups-and-caps proof adapted from @YevhenDiachenko0 (merged PR #204815).
-- Erdos-Szekeres cups and caps: induction on r + s. Right endpoints E of (r+1)-cups; the rest has no
-- (r+1)-cup, so E is large and holds an (s+1)-cap; its leftmost point closes either a longer cup or a
-- longer cap, using two orientation identities for four x-sorted points.

namespace OMA.E107CapSizeCombined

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

end OMA.E107CapSizeCombined

namespace OMA.Erdos107PentagonCombined
open Finset OMA.E107CapSizeCombined
open scoped Classical
private def orient (a b c : ℝ × ℝ) : ℝ := (b.1 - a.1) * (c.2 - b.2) - (b.2 - a.2) * (c.1 - b.1)
private def IsCap (C : Finset (ℝ × ℝ)) : Prop :=
  ∀ a ∈ C, ∀ b ∈ C, ∀ c ∈ C, a.1 < b.1 → b.1 < c.1 → orient a b c < 0

private def GP (Q : Finset (ℝ × ℝ)) : Prop :=
  ∀ a ∈ Q, ∀ b ∈ Q, ∀ c ∈ Q, a.1 < b.1 → b.1 < c.1 → orient a b c ≠ 0
private def MixedFree (Y : Finset (ℝ × ℝ)) : Prop :=
  ∀ b ∈ Y,
    ¬ ((∃ p ∈ Y, ∃ q ∈ Y, p.1 < b.1 ∧ b.1 < q.1 ∧ orient p b q < 0) ∧
       (∃ a ∈ Y, ∃ c ∈ Y, a.1 < b.1 ∧ b.1 < c.1 ∧ 0 < orient a b c))

-- Replay of a CaDiCaL reverse unit propagation certificate, checked by Lean.

private abbrev Assignment := Nat → Bool
private abbrev Clause := List Nat

-- Literal 2*v is negative; literal 2*v+1 is positive.
private def opp (l : Nat) : Nat := if l % 2 = 0 then l+1 else l-1

private def value (h : Assignment) (l : Nat) : Bool :=
  if l % 2 = 0 then !h (l/2) else h (l/2)

private theorem value_flip (h : Assignment) (l : Nat) : value h (opp l) = !value h l := by
  have hc : opp l / 2 = l / 2 := by unfold opp; split_ifs <;> omega
  unfold value
  rw [hc]
  by_cases hp : l % 2 = 0
  · have hh : opp l % 2 ≠ 0 := by unfold opp; rw [if_pos hp]; omega
    simp [hp, hh]
  · have hh : opp l % 2 = 0 := by unfold opp; rw [if_neg hp]; omega
    simp [hp, hh]
private def FalseOn (h : Assignment) (c : Clause) : Prop :=
  ∀ l ∈ c, value h l = false

private abbrev Valid (h : Assignment) (c : Clause) : Prop := ¬ FalseOn h c

private inductive ValidList (h : Assignment) : List Clause → Prop where
  | nil : ValidList h []
  | cons {c : Clause} {cs : List Clause} : Valid h c → ValidList h cs → ValidList h (c :: cs)

private abbrev K {h : Assignment} {c : Clause} {cs : List Clause} :=
  @ValidList.cons h c cs

private def remaining (fs c : Clause) : Clause := c.filter (fun l => !fs.contains l)

private def rupCheck (fs : Clause) : List Clause → Bool
  | [] => false
  | c :: cs =>
    match remaining fs c with
    | [] => true
    | [u] => rupCheck (opp u :: fs) cs
    | _ => false

private theorem alreadyFalse {h : Assignment} {fs c : Clause} (ht : FalseOn h fs)
    (l : Nat) (hl : l ∈ c) (hn : l ∉ remaining fs c) : value h l = false := by
  apply ht
  by_contra hm
  apply hn
  simp [remaining, hl, hm]

private theorem rupSound {h : Assignment} {fs : Clause} {cs : List Clause} (hc : ValidList h cs)
    (ht : FalseOn h fs) (hok : rupCheck fs cs = true) : False := by
  induction hc generalizing fs with
  | nil => simp [rupCheck] at hok
  | @cons c cs hv hs ih =>
    rw [rupCheck] at hok
    cases he : remaining fs c with
    | nil =>
      apply hv
      intro l hl
      apply alreadyFalse ht l hl
      simp [he]
    | cons u us =>
      cases us with
      | nil =>
        have vu : value h u = true := by
          by_contra hnu
          have vf : value h u = false := Bool.eq_false_of_not_eq_true hnu
          apply hv
          intro l hl
          by_cases eq : l = u
          · simpa [eq] using vf
          · apply alreadyFalse ht l hl
            simp [he, eq]
        apply ih (fs := opp u :: fs) _ (by simpa [he] using hok)
        intro l hl
        simp only [List.mem_cons] at hl
        rcases hl with rfl | hl
        · simp [value_flip, vu]
        · exact ht l hl
      | cons v vs => simp [he] at hok

private theorem R {h : Assignment} (c : Clause) {cs : List Clause}
    (hs : ValidList h cs) (hc : rupCheck c cs = true) : Valid h c :=
  fun hp => rupSound hs hp hc


private def Satisfies (h : Assignment) : Clause → Prop
  | [] => False
  | l :: ls => value h l = true ∨ Satisfies h ls

private theorem fromSat {h : Assignment} {c : Clause} (hp : Satisfies h c) : Valid h c := by
  induction c with
  | nil => exact False.elim hp
  | cons l ls ih =>
    intro hf
    rcases hp with hl | hls
    · exact Bool.noConfusion (hl.symm.trans (hf l (by simp)))
    · exact ih hls (fun a ha => hf a (by simp [ha]))

private def Quad (x y z t : Bool) : Prop :=
  (x = t → y = x ∧ z = x) ∧ (x = z → y = x) ∧ (y = t → z = y)

private def Pent {m : ℕ} (s : Fin m → Fin m → Fin m → Bool) (a b c d e : Fin m) : Prop :=
  (s a b c = s a b d ∧ s a b c = s a b e) ∧
  (s a c d = s a c e ∧ s a c d = s b c d ∧ s a c d = s b c e) ∧
  (s a d e = s b d e ∧ s a d e = s c d e)


private def assignment (s : Fin 8 → Fin 8 → Fin 8 → Bool) : Assignment :=
  fun i => ([
    false, s 0 1 2,
    s 0 1 3,
    s 0 1 4,
    s 0 1 5,
    s 0 1 6,
    s 0 1 7,
    s 0 2 3,
    s 0 2 4,
    s 0 2 5,
    s 0 2 6,
    s 0 2 7,
    s 0 3 4,
    s 0 3 5,
    s 0 3 6,
    s 0 3 7,
    s 0 4 5,
    s 0 4 6,
    s 0 4 7,
    s 0 5 6,
    s 0 5 7,
    s 0 6 7,
    s 1 2 3,
    s 1 2 4,
    s 1 2 5,
    s 1 2 6,
    s 1 2 7,
    s 1 3 4,
    s 1 3 5,
    s 1 3 6,
    s 1 3 7,
    s 1 4 5,
    s 1 4 6,
    s 1 4 7,
    s 1 5 6,
    s 1 5 7,
    s 1 6 7,
    s 2 3 4,
    s 2 3 5,
    s 2 3 6,
    s 2 3 7,
    s 2 4 5,
    s 2 4 6,
    s 2 4 7,
    s 2 5 6,
    s 2 5 7,
    s 2 6 7,
    s 3 4 5,
    s 3 4 6,
    s 3 4 7,
    s 3 5 6,
    s 3 5 7,
    s 3 6 7,
    s 4 5 6,
    s 4 5 7,
    s 4 6 7,
    s 5 6 7,
    !(s 0 1 2 == s 0 1 3),
    !(s 0 1 2 == s 0 1 4),
    !(s 0 2 3 == s 0 2 4),
    !(s 0 2 3 == s 1 2 3),
    !(s 0 2 3 == s 1 2 4),
    !(s 0 3 4 == s 1 3 4),
    !(s 0 3 4 == s 2 3 4),
    !(s 0 1 2 == s 0 1 5),
    !(s 0 2 3 == s 0 2 5),
    !(s 0 2 3 == s 1 2 5),
    !(s 0 3 5 == s 1 3 5),
    !(s 0 3 5 == s 2 3 5),
    !(s 0 1 2 == s 0 1 6),
    !(s 0 2 3 == s 0 2 6),
    !(s 0 2 3 == s 1 2 6),
    !(s 0 3 6 == s 1 3 6),
    !(s 0 3 6 == s 2 3 6),
    !(s 0 1 2 == s 0 1 7),
    !(s 0 2 3 == s 0 2 7),
    !(s 0 2 3 == s 1 2 7),
    !(s 0 3 7 == s 1 3 7),
    !(s 0 3 7 == s 2 3 7),
    !(s 0 2 4 == s 0 2 5),
    !(s 0 2 4 == s 1 2 4),
    !(s 0 2 4 == s 1 2 5),
    !(s 0 4 5 == s 1 4 5),
    !(s 0 4 5 == s 2 4 5),
    !(s 0 2 4 == s 0 2 6),
    !(s 0 2 4 == s 1 2 6),
    !(s 0 4 6 == s 1 4 6),
    !(s 0 4 6 == s 2 4 6),
    !(s 0 2 4 == s 0 2 7),
    !(s 0 2 4 == s 1 2 7),
    !(s 0 4 7 == s 1 4 7),
    !(s 0 4 7 == s 2 4 7),
    !(s 0 2 5 == s 0 2 6),
    !(s 0 2 5 == s 1 2 5),
    !(s 0 2 5 == s 1 2 6),
    !(s 0 5 6 == s 1 5 6),
    !(s 0 5 6 == s 2 5 6),
    !(s 0 2 5 == s 0 2 7),
    !(s 0 2 5 == s 1 2 7),
    !(s 0 5 7 == s 1 5 7),
    !(s 0 5 7 == s 2 5 7),
    !(s 0 2 6 == s 0 2 7),
    !(s 0 2 6 == s 1 2 6),
    !(s 0 2 6 == s 1 2 7),
    !(s 0 6 7 == s 1 6 7),
    !(s 0 6 7 == s 2 6 7),
    !(s 0 1 3 == s 0 1 4),
    !(s 0 1 3 == s 0 1 5),
    !(s 0 3 4 == s 0 3 5),
    !(s 0 3 4 == s 1 3 5),
    !(s 0 4 5 == s 3 4 5),
    !(s 0 1 3 == s 0 1 6),
    !(s 0 3 4 == s 0 3 6),
    !(s 0 3 4 == s 1 3 6),
    !(s 0 4 6 == s 3 4 6),
    !(s 0 1 3 == s 0 1 7),
    !(s 0 3 4 == s 0 3 7),
    !(s 0 3 4 == s 1 3 7),
    !(s 0 4 7 == s 3 4 7),
    !(s 0 3 5 == s 0 3 6),
    !(s 0 3 5 == s 1 3 6),
    !(s 0 5 6 == s 3 5 6),
    !(s 0 3 5 == s 0 3 7),
    !(s 0 3 5 == s 1 3 7),
    !(s 0 5 7 == s 3 5 7),
    !(s 0 3 6 == s 0 3 7),
    !(s 0 3 6 == s 1 3 7),
    !(s 0 6 7 == s 3 6 7),
    !(s 0 1 4 == s 0 1 5),
    !(s 0 1 4 == s 0 1 6),
    !(s 0 4 5 == s 0 4 6),
    !(s 0 4 5 == s 1 4 6),
    !(s 0 5 6 == s 4 5 6),
    !(s 0 1 4 == s 0 1 7),
    !(s 0 4 5 == s 0 4 7),
    !(s 0 4 5 == s 1 4 7),
    !(s 0 5 7 == s 4 5 7),
    !(s 0 4 6 == s 0 4 7),
    !(s 0 4 6 == s 1 4 7),
    !(s 0 6 7 == s 4 6 7),
    !(s 0 1 5 == s 0 1 6),
    !(s 0 1 5 == s 0 1 7),
    !(s 0 5 6 == s 0 5 7),
    !(s 0 5 6 == s 1 5 7),
    !(s 0 6 7 == s 5 6 7),
    !(s 0 3 4 == s 2 3 5),
    !(s 0 3 4 == s 2 3 6),
    !(s 0 3 4 == s 2 3 7),
    !(s 0 3 5 == s 2 3 6),
    !(s 0 3 5 == s 2 3 7),
    !(s 0 3 6 == s 2 3 7),
    !(s 0 4 5 == s 2 4 6),
    !(s 0 4 5 == s 2 4 7),
    !(s 0 4 6 == s 2 4 7),
    !(s 0 5 6 == s 2 5 7),
    !(s 0 4 5 == s 3 4 6),
    !(s 0 4 5 == s 3 4 7),
    !(s 0 4 6 == s 3 4 7),
    !(s 0 5 6 == s 3 5 7),
    !(s 0 5 6 == s 4 5 7),
    !(s 1 2 3 == s 1 2 4),
    !(s 1 2 3 == s 1 2 5),
    !(s 1 3 4 == s 1 3 5),
    !(s 1 3 4 == s 2 3 4),
    !(s 1 3 4 == s 2 3 5),
    !(s 1 4 5 == s 2 4 5),
    !(s 1 4 5 == s 3 4 5),
    !(s 1 2 3 == s 1 2 6),
    !(s 1 3 4 == s 1 3 6),
    !(s 1 3 4 == s 2 3 6),
    !(s 1 4 6 == s 2 4 6),
    !(s 1 4 6 == s 3 4 6),
    !(s 1 2 3 == s 1 2 7),
    !(s 1 3 4 == s 1 3 7),
    !(s 1 3 4 == s 2 3 7),
    !(s 1 4 7 == s 2 4 7),
    !(s 1 4 7 == s 3 4 7),
    !(s 1 3 5 == s 1 3 6),
    !(s 1 3 5 == s 2 3 5),
    !(s 1 3 5 == s 2 3 6),
    !(s 1 5 6 == s 2 5 6),
    !(s 1 5 6 == s 3 5 6),
    !(s 1 3 5 == s 1 3 7),
    !(s 1 3 5 == s 2 3 7),
    !(s 1 5 7 == s 2 5 7),
    !(s 1 5 7 == s 3 5 7),
    !(s 1 3 6 == s 1 3 7),
    !(s 1 3 6 == s 2 3 6),
    !(s 1 3 6 == s 2 3 7),
    !(s 1 6 7 == s 2 6 7),
    !(s 1 6 7 == s 3 6 7),
    !(s 1 2 4 == s 1 2 5),
    !(s 1 2 4 == s 1 2 6),
    !(s 1 4 5 == s 1 4 6),
    !(s 1 4 5 == s 2 4 6),
    !(s 1 5 6 == s 4 5 6),
    !(s 1 2 4 == s 1 2 7),
    !(s 1 4 5 == s 1 4 7),
    !(s 1 4 5 == s 2 4 7),
    !(s 1 5 7 == s 4 5 7),
    !(s 1 4 6 == s 1 4 7),
    !(s 1 4 6 == s 2 4 7),
    !(s 1 6 7 == s 4 6 7),
    !(s 1 2 5 == s 1 2 6),
    !(s 1 2 5 == s 1 2 7),
    !(s 1 5 6 == s 1 5 7),
    !(s 1 5 6 == s 2 5 7),
    !(s 1 6 7 == s 5 6 7),
    !(s 1 4 5 == s 3 4 6),
    !(s 1 4 5 == s 3 4 7),
    !(s 1 4 6 == s 3 4 7),
    !(s 1 5 6 == s 3 5 7),
    !(s 1 5 6 == s 4 5 7),
    !(s 2 3 4 == s 2 3 5),
    !(s 2 3 4 == s 2 3 6),
    !(s 2 4 5 == s 2 4 6),
    !(s 2 4 5 == s 3 4 5),
    !(s 2 4 5 == s 3 4 6),
    !(s 2 5 6 == s 3 5 6),
    !(s 2 5 6 == s 4 5 6),
    !(s 2 3 4 == s 2 3 7),
    !(s 2 4 5 == s 2 4 7),
    !(s 2 4 5 == s 3 4 7),
    !(s 2 5 7 == s 3 5 7),
    !(s 2 5 7 == s 4 5 7),
    !(s 2 4 6 == s 2 4 7),
    !(s 2 4 6 == s 3 4 6),
    !(s 2 4 6 == s 3 4 7),
    !(s 2 6 7 == s 3 6 7),
    !(s 2 6 7 == s 4 6 7),
    !(s 2 3 5 == s 2 3 6),
    !(s 2 3 5 == s 2 3 7),
    !(s 2 5 6 == s 2 5 7),
    !(s 2 5 6 == s 3 5 7),
    !(s 2 6 7 == s 5 6 7),
    !(s 2 5 6 == s 4 5 7),
    !(s 3 4 5 == s 3 4 6),
    !(s 3 4 5 == s 3 4 7),
    !(s 3 5 6 == s 3 5 7),
    !(s 3 5 6 == s 4 5 6),
    !(s 3 5 6 == s 4 5 7),
    !(s 3 6 7 == s 4 6 7),
    !(s 3 6 7 == s 5 6 7)].getD i false)

private theorem qcl0 (x y z t : Bool) (h : Quad x y z t) :
    (!(x)) = true ∨ (!(t)) = true ∨ (y) = true ∨ False := by
  cases x <;> cases y <;> cases z <;> cases t <;> simp_all [Quad]

private theorem qcl1 (x y z t : Bool) (h : Quad x y z t) :
    (!(x)) = true ∨ (!(t)) = true ∨ (z) = true ∨ False := by
  cases x <;> cases y <;> cases z <;> cases t <;> simp_all [Quad]

private theorem qcl2 (x y z t : Bool) (h : Quad x y z t) :
    (!(x)) = true ∨ (!(z)) = true ∨ (y) = true ∨ False := by
  cases x <;> cases y <;> cases z <;> cases t <;> simp_all [Quad]

private theorem qcl3 (x y z t : Bool) (h : Quad x y z t) :
    (!(y)) = true ∨ (!(t)) = true ∨ (z) = true ∨ False := by
  cases x <;> cases y <;> cases z <;> cases t <;> simp_all [Quad]

private theorem qcl4 (x y z t : Bool) (h : Quad x y z t) :
    (x) = true ∨ (t) = true ∨ (!(y)) = true ∨ False := by
  cases x <;> cases y <;> cases z <;> cases t <;> simp_all [Quad]

private theorem qcl5 (x y z t : Bool) (h : Quad x y z t) :
    (x) = true ∨ (t) = true ∨ (!(z)) = true ∨ False := by
  cases x <;> cases y <;> cases z <;> cases t <;> simp_all [Quad]

private theorem qcl6 (x y z t : Bool) (h : Quad x y z t) :
    (x) = true ∨ (z) = true ∨ (!(y)) = true ∨ False := by
  cases x <;> cases y <;> cases z <;> cases t <;> simp_all [Quad]

private theorem qcl7 (x y z t : Bool) (h : Quad x y z t) :
    (y) = true ∨ (t) = true ∨ (!(z)) = true ∨ False := by
  cases x <;> cases y <;> cases z <;> cases t <;> simp_all [Quad]

private theorem xcl0 (x y : Bool) : (!(!(x == y))) = true ∨ (x) = true ∨ (y) = true ∨ False := by
  cases x <;> cases y <;> decide

private theorem xcl1 (x y : Bool) : (!(!(x == y))) = true ∨ (!(x)) = true ∨ (!(y)) = true ∨ False := by
  cases x <;> cases y <;> decide

private theorem xcl2 (x y : Bool) : (!(x == y)) = true ∨ (x) = true ∨ (!(y)) = true ∨ False := by
  cases x <;> cases y <;> decide

private theorem xcl3 (x y : Bool) : (!(x == y)) = true ∨ (!(x)) = true ∨ (y) = true ∨ False := by
  cases x <;> cases y <;> decide

private theorem ccl (x y : Bool) (h : x = true ∨ y = true) :
    x = true ∨ y = true ∨ False := by simpa only [or_false] using h

private theorem pcl (s : Fin 8 → Fin 8 → Fin 8 → Bool) (a b c d e : Fin 8)
    (h : ¬ Pent s a b c d e) :
    (!(s a b c == s a b d)) = true ∨
    (!(s a b c == s a b e)) = true ∨
    (!(s a c d == s a c e)) = true ∨
    (!(s a c d == s b c d)) = true ∨
    (!(s a c d == s b c e)) = true ∨
    (!(s a d e == s b d e)) = true ∨
    (!(s a d e == s c d e)) = true ∨
    False := by
  simpa only [Bool.not_eq_true', beq_eq_false_iff_ne, or_false, Pent, not_and_or, or_assoc] using h
set_option maxHeartbeats 6000000 in
set_option maxRecDepth 3500 in
private theorem abstract_five (s : Fin 8 → Fin 8 → Fin 8 → Bool)
    (hq : ∀ a b c d, a < b → b < c → c < d → Quad (s a b c) (s a b d) (s a c d) (s b c d))
    (hc : ∀ a b c d, a < b → b < c → c < d → s a b c = true ∨ s b c d = true) :
    ∃ a b c d e, a < b ∧ b < c ∧ c < d ∧ d < e ∧ Pent s a b c d e := by
  by_contra! h
  let v := assignment s
  have cl1 : Valid v [2, 44, 5] := fromSat (qcl0 (s 0 1 2) (s 0 1 3) (s 0 2 3) (s 1 2 3) (hq 0 1 2 3 (by decide) (by decide) (by decide)))
  have cl2 : Valid v [2, 44, 15] := fromSat (qcl1 (s 0 1 2) (s 0 1 3) (s 0 2 3) (s 1 2 3) (hq 0 1 2 3 (by decide) (by decide) (by decide)))
  have cl4 : Valid v [4, 44, 15] := fromSat (qcl3 (s 0 1 2) (s 0 1 3) (s 0 2 3) (s 1 2 3) (hq 0 1 2 3 (by decide) (by decide) (by decide)))
  have cl7 : Valid v [3, 15, 4] := fromSat (qcl6 (s 0 1 2) (s 0 1 3) (s 0 2 3) (s 1 2 3) (hq 0 1 2 3 (by decide) (by decide) (by decide)))
  have cl9 : Valid v [2, 46, 7] := fromSat (qcl0 (s 0 1 2) (s 0 1 4) (s 0 2 4) (s 1 2 4) (hq 0 1 2 4 (by decide) (by decide) (by decide)))
  have cl11 : Valid v [2, 16, 7] := fromSat (qcl2 (s 0 1 2) (s 0 1 4) (s 0 2 4) (s 1 2 4) (hq 0 1 2 4 (by decide) (by decide) (by decide)))
  have cl12 : Valid v [6, 46, 17] := fromSat (qcl3 (s 0 1 2) (s 0 1 4) (s 0 2 4) (s 1 2 4) (hq 0 1 2 4 (by decide) (by decide) (by decide)))
  have cl15 : Valid v [3, 17, 6] := fromSat (qcl6 (s 0 1 2) (s 0 1 4) (s 0 2 4) (s 1 2 4) (hq 0 1 2 4 (by decide) (by decide) (by decide)))
  have cl16 : Valid v [7, 47, 16] := fromSat (qcl7 (s 0 1 2) (s 0 1 4) (s 0 2 4) (s 1 2 4) (hq 0 1 2 4 (by decide) (by decide) (by decide)))
  have cl17 : Valid v [2, 48, 9] := fromSat (qcl0 (s 0 1 2) (s 0 1 5) (s 0 2 5) (s 1 2 5) (hq 0 1 2 5 (by decide) (by decide) (by decide)))
  have cl18 : Valid v [2, 48, 19] := fromSat (qcl1 (s 0 1 2) (s 0 1 5) (s 0 2 5) (s 1 2 5) (hq 0 1 2 5 (by decide) (by decide) (by decide)))
  have cl19 : Valid v [2, 18, 9] := fromSat (qcl2 (s 0 1 2) (s 0 1 5) (s 0 2 5) (s 1 2 5) (hq 0 1 2 5 (by decide) (by decide) (by decide)))
  have cl20 : Valid v [8, 48, 19] := fromSat (qcl3 (s 0 1 2) (s 0 1 5) (s 0 2 5) (s 1 2 5) (hq 0 1 2 5 (by decide) (by decide) (by decide)))
  have cl23 : Valid v [3, 19, 8] := fromSat (qcl6 (s 0 1 2) (s 0 1 5) (s 0 2 5) (s 1 2 5) (hq 0 1 2 5 (by decide) (by decide) (by decide)))
  have cl25 : Valid v [2, 50, 11] := fromSat (qcl0 (s 0 1 2) (s 0 1 6) (s 0 2 6) (s 1 2 6) (hq 0 1 2 6 (by decide) (by decide) (by decide)))
  have cl26 : Valid v [2, 50, 21] := fromSat (qcl1 (s 0 1 2) (s 0 1 6) (s 0 2 6) (s 1 2 6) (hq 0 1 2 6 (by decide) (by decide) (by decide)))
  have cl35 : Valid v [2, 22, 13] := fromSat (qcl2 (s 0 1 2) (s 0 1 7) (s 0 2 7) (s 1 2 7) (hq 0 1 2 7 (by decide) (by decide) (by decide)))
  have cl41 : Valid v [4, 54, 7] := fromSat (qcl0 (s 0 1 3) (s 0 1 4) (s 0 3 4) (s 1 3 4) (hq 0 1 3 4 (by decide) (by decide) (by decide)))
  have cl44 : Valid v [6, 54, 25] := fromSat (qcl3 (s 0 1 3) (s 0 1 4) (s 0 3 4) (s 1 3 4) (hq 0 1 3 4 (by decide) (by decide) (by decide)))
  have cl49 : Valid v [4, 56, 9] := fromSat (qcl0 (s 0 1 3) (s 0 1 5) (s 0 3 5) (s 1 3 5) (hq 0 1 3 5 (by decide) (by decide) (by decide)))
  have cl50 : Valid v [4, 56, 27] := fromSat (qcl1 (s 0 1 3) (s 0 1 5) (s 0 3 5) (s 1 3 5) (hq 0 1 3 5 (by decide) (by decide) (by decide)))
  have cl57 : Valid v [4, 58, 11] := fromSat (qcl0 (s 0 1 3) (s 0 1 6) (s 0 3 6) (s 1 3 6) (hq 0 1 3 6 (by decide) (by decide) (by decide)))
  have cl58 : Valid v [4, 58, 29] := fromSat (qcl1 (s 0 1 3) (s 0 1 6) (s 0 3 6) (s 1 3 6) (hq 0 1 3 6 (by decide) (by decide) (by decide)))
  have cl59 : Valid v [4, 28, 11] := fromSat (qcl2 (s 0 1 3) (s 0 1 6) (s 0 3 6) (s 1 3 6) (hq 0 1 3 6 (by decide) (by decide) (by decide)))
  have cl60 : Valid v [10, 58, 29] := fromSat (qcl3 (s 0 1 3) (s 0 1 6) (s 0 3 6) (s 1 3 6) (hq 0 1 3 6 (by decide) (by decide) (by decide)))
  have cl62 : Valid v [5, 59, 28] := fromSat (qcl5 (s 0 1 3) (s 0 1 6) (s 0 3 6) (s 1 3 6) (hq 0 1 3 6 (by decide) (by decide) (by decide)))
  have cl65 : Valid v [4, 60, 13] := fromSat (qcl0 (s 0 1 3) (s 0 1 7) (s 0 3 7) (s 1 3 7) (hq 0 1 3 7 (by decide) (by decide) (by decide)))
  have cl66 : Valid v [4, 60, 31] := fromSat (qcl1 (s 0 1 3) (s 0 1 7) (s 0 3 7) (s 1 3 7) (hq 0 1 3 7 (by decide) (by decide) (by decide)))
  have cl67 : Valid v [4, 30, 13] := fromSat (qcl2 (s 0 1 3) (s 0 1 7) (s 0 3 7) (s 1 3 7) (hq 0 1 3 7 (by decide) (by decide) (by decide)))
  have cl73 : Valid v [6, 62, 9] := fromSat (qcl0 (s 0 1 4) (s 0 1 5) (s 0 4 5) (s 1 4 5) (hq 0 1 4 5 (by decide) (by decide) (by decide)))
  have cl74 : Valid v [6, 62, 33] := fromSat (qcl1 (s 0 1 4) (s 0 1 5) (s 0 4 5) (s 1 4 5) (hq 0 1 4 5 (by decide) (by decide) (by decide)))
  have cl75 : Valid v [6, 32, 9] := fromSat (qcl2 (s 0 1 4) (s 0 1 5) (s 0 4 5) (s 1 4 5) (hq 0 1 4 5 (by decide) (by decide) (by decide)))
  have cl76 : Valid v [8, 62, 33] := fromSat (qcl3 (s 0 1 4) (s 0 1 5) (s 0 4 5) (s 1 4 5) (hq 0 1 4 5 (by decide) (by decide) (by decide)))
  have cl80 : Valid v [9, 63, 32] := fromSat (qcl7 (s 0 1 4) (s 0 1 5) (s 0 4 5) (s 1 4 5) (hq 0 1 4 5 (by decide) (by decide) (by decide)))
  have cl81 : Valid v [6, 64, 11] := fromSat (qcl0 (s 0 1 4) (s 0 1 6) (s 0 4 6) (s 1 4 6) (hq 0 1 4 6 (by decide) (by decide) (by decide)))
  have cl82 : Valid v [6, 64, 35] := fromSat (qcl1 (s 0 1 4) (s 0 1 6) (s 0 4 6) (s 1 4 6) (hq 0 1 4 6 (by decide) (by decide) (by decide)))
  have cl83 : Valid v [6, 34, 11] := fromSat (qcl2 (s 0 1 4) (s 0 1 6) (s 0 4 6) (s 1 4 6) (hq 0 1 4 6 (by decide) (by decide) (by decide)))
  have cl89 : Valid v [6, 66, 13] := fromSat (qcl0 (s 0 1 4) (s 0 1 7) (s 0 4 7) (s 1 4 7) (hq 0 1 4 7 (by decide) (by decide) (by decide)))
  have cl90 : Valid v [6, 66, 37] := fromSat (qcl1 (s 0 1 4) (s 0 1 7) (s 0 4 7) (s 1 4 7) (hq 0 1 4 7 (by decide) (by decide) (by decide)))
  have cl91 : Valid v [6, 36, 13] := fromSat (qcl2 (s 0 1 4) (s 0 1 7) (s 0 4 7) (s 1 4 7) (hq 0 1 4 7 (by decide) (by decide) (by decide)))
  have cl97 : Valid v [8, 68, 11] := fromSat (qcl0 (s 0 1 5) (s 0 1 6) (s 0 5 6) (s 1 5 6) (hq 0 1 5 6 (by decide) (by decide) (by decide)))
  have cl98 : Valid v [8, 68, 39] := fromSat (qcl1 (s 0 1 5) (s 0 1 6) (s 0 5 6) (s 1 5 6) (hq 0 1 5 6 (by decide) (by decide) (by decide)))
  have cl100 : Valid v [10, 68, 39] := fromSat (qcl3 (s 0 1 5) (s 0 1 6) (s 0 5 6) (s 1 5 6) (hq 0 1 5 6 (by decide) (by decide) (by decide)))
  have cl105 : Valid v [8, 70, 13] := fromSat (qcl0 (s 0 1 5) (s 0 1 7) (s 0 5 7) (s 1 5 7) (hq 0 1 5 7 (by decide) (by decide) (by decide)))
  have cl106 : Valid v [8, 70, 41] := fromSat (qcl1 (s 0 1 5) (s 0 1 7) (s 0 5 7) (s 1 5 7) (hq 0 1 5 7 (by decide) (by decide) (by decide)))
  have cl113 : Valid v [10, 72, 13] := fromSat (qcl0 (s 0 1 6) (s 0 1 7) (s 0 6 7) (s 1 6 7) (hq 0 1 6 7 (by decide) (by decide) (by decide)))
  have cl114 : Valid v [10, 72, 43] := fromSat (qcl1 (s 0 1 6) (s 0 1 7) (s 0 6 7) (s 1 6 7) (hq 0 1 6 7 (by decide) (by decide) (by decide)))
  have cl115 : Valid v [10, 42, 13] := fromSat (qcl2 (s 0 1 6) (s 0 1 7) (s 0 6 7) (s 1 6 7) (hq 0 1 6 7 (by decide) (by decide) (by decide)))
  have cl121 : Valid v [14, 74, 17] := fromSat (qcl0 (s 0 2 3) (s 0 2 4) (s 0 3 4) (s 2 3 4) (hq 0 2 3 4 (by decide) (by decide) (by decide)))
  have cl123 : Valid v [14, 24, 17] := fromSat (qcl2 (s 0 2 3) (s 0 2 4) (s 0 3 4) (s 2 3 4) (hq 0 2 3 4 (by decide) (by decide) (by decide)))
  have cl129 : Valid v [14, 76, 19] := fromSat (qcl0 (s 0 2 3) (s 0 2 5) (s 0 3 5) (s 2 3 5) (hq 0 2 3 5 (by decide) (by decide) (by decide)))
  have cl131 : Valid v [14, 26, 19] := fromSat (qcl2 (s 0 2 3) (s 0 2 5) (s 0 3 5) (s 2 3 5) (hq 0 2 3 5 (by decide) (by decide) (by decide)))
  have cl132 : Valid v [18, 76, 27] := fromSat (qcl3 (s 0 2 3) (s 0 2 5) (s 0 3 5) (s 2 3 5) (hq 0 2 3 5 (by decide) (by decide) (by decide)))
  have cl136 : Valid v [19, 77, 26] := fromSat (qcl7 (s 0 2 3) (s 0 2 5) (s 0 3 5) (s 2 3 5) (hq 0 2 3 5 (by decide) (by decide) (by decide)))
  have cl137 : Valid v [14, 78, 21] := fromSat (qcl0 (s 0 2 3) (s 0 2 6) (s 0 3 6) (s 2 3 6) (hq 0 2 3 6 (by decide) (by decide) (by decide)))
  have cl138 : Valid v [14, 78, 29] := fromSat (qcl1 (s 0 2 3) (s 0 2 6) (s 0 3 6) (s 2 3 6) (hq 0 2 3 6 (by decide) (by decide) (by decide)))
  have cl139 : Valid v [14, 28, 21] := fromSat (qcl2 (s 0 2 3) (s 0 2 6) (s 0 3 6) (s 2 3 6) (hq 0 2 3 6 (by decide) (by decide) (by decide)))
  have cl145 : Valid v [14, 80, 23] := fromSat (qcl0 (s 0 2 3) (s 0 2 7) (s 0 3 7) (s 2 3 7) (hq 0 2 3 7 (by decide) (by decide) (by decide)))
  have cl146 : Valid v [14, 80, 31] := fromSat (qcl1 (s 0 2 3) (s 0 2 7) (s 0 3 7) (s 2 3 7) (hq 0 2 3 7 (by decide) (by decide) (by decide)))
  have cl153 : Valid v [16, 82, 19] := fromSat (qcl0 (s 0 2 4) (s 0 2 5) (s 0 4 5) (s 2 4 5) (hq 0 2 4 5 (by decide) (by decide) (by decide)))
  have cl154 : Valid v [16, 82, 33] := fromSat (qcl1 (s 0 2 4) (s 0 2 5) (s 0 4 5) (s 2 4 5) (hq 0 2 4 5 (by decide) (by decide) (by decide)))
  have cl155 : Valid v [16, 32, 19] := fromSat (qcl2 (s 0 2 4) (s 0 2 5) (s 0 4 5) (s 2 4 5) (hq 0 2 4 5 (by decide) (by decide) (by decide)))
  have cl156 : Valid v [18, 82, 33] := fromSat (qcl3 (s 0 2 4) (s 0 2 5) (s 0 4 5) (s 2 4 5) (hq 0 2 4 5 (by decide) (by decide) (by decide)))
  have cl158 : Valid v [17, 83, 32] := fromSat (qcl5 (s 0 2 4) (s 0 2 5) (s 0 4 5) (s 2 4 5) (hq 0 2 4 5 (by decide) (by decide) (by decide)))
  have cl159 : Valid v [17, 33, 18] := fromSat (qcl6 (s 0 2 4) (s 0 2 5) (s 0 4 5) (s 2 4 5) (hq 0 2 4 5 (by decide) (by decide) (by decide)))
  have cl160 : Valid v [19, 83, 32] := fromSat (qcl7 (s 0 2 4) (s 0 2 5) (s 0 4 5) (s 2 4 5) (hq 0 2 4 5 (by decide) (by decide) (by decide)))
  have cl162 : Valid v [16, 84, 35] := fromSat (qcl1 (s 0 2 4) (s 0 2 6) (s 0 4 6) (s 2 4 6) (hq 0 2 4 6 (by decide) (by decide) (by decide)))
  have cl163 : Valid v [16, 34, 21] := fromSat (qcl2 (s 0 2 4) (s 0 2 6) (s 0 4 6) (s 2 4 6) (hq 0 2 4 6 (by decide) (by decide) (by decide)))
  have cl170 : Valid v [16, 86, 37] := fromSat (qcl1 (s 0 2 4) (s 0 2 7) (s 0 4 7) (s 2 4 7) (hq 0 2 4 7 (by decide) (by decide) (by decide)))
  have cl171 : Valid v [16, 36, 23] := fromSat (qcl2 (s 0 2 4) (s 0 2 7) (s 0 4 7) (s 2 4 7) (hq 0 2 4 7 (by decide) (by decide) (by decide)))
  have cl177 : Valid v [18, 88, 21] := fromSat (qcl0 (s 0 2 5) (s 0 2 6) (s 0 5 6) (s 2 5 6) (hq 0 2 5 6 (by decide) (by decide) (by decide)))
  have cl178 : Valid v [18, 88, 39] := fromSat (qcl1 (s 0 2 5) (s 0 2 6) (s 0 5 6) (s 2 5 6) (hq 0 2 5 6 (by decide) (by decide) (by decide)))
  have cl185 : Valid v [18, 90, 23] := fromSat (qcl0 (s 0 2 5) (s 0 2 7) (s 0 5 7) (s 2 5 7) (hq 0 2 5 7 (by decide) (by decide) (by decide)))
  have cl186 : Valid v [18, 90, 41] := fromSat (qcl1 (s 0 2 5) (s 0 2 7) (s 0 5 7) (s 2 5 7) (hq 0 2 5 7 (by decide) (by decide) (by decide)))
  have cl187 : Valid v [18, 40, 23] := fromSat (qcl2 (s 0 2 5) (s 0 2 7) (s 0 5 7) (s 2 5 7) (hq 0 2 5 7 (by decide) (by decide) (by decide)))
  have cl193 : Valid v [20, 92, 23] := fromSat (qcl0 (s 0 2 6) (s 0 2 7) (s 0 6 7) (s 2 6 7) (hq 0 2 6 7 (by decide) (by decide) (by decide)))
  have cl194 : Valid v [20, 92, 43] := fromSat (qcl1 (s 0 2 6) (s 0 2 7) (s 0 6 7) (s 2 6 7) (hq 0 2 6 7 (by decide) (by decide) (by decide)))
  have cl201 : Valid v [24, 94, 27] := fromSat (qcl0 (s 0 3 4) (s 0 3 5) (s 0 4 5) (s 3 4 5) (hq 0 3 4 5 (by decide) (by decide) (by decide)))
  have cl202 : Valid v [24, 94, 33] := fromSat (qcl1 (s 0 3 4) (s 0 3 5) (s 0 4 5) (s 3 4 5) (hq 0 3 4 5 (by decide) (by decide) (by decide)))
  have cl203 : Valid v [24, 32, 27] := fromSat (qcl2 (s 0 3 4) (s 0 3 5) (s 0 4 5) (s 3 4 5) (hq 0 3 4 5 (by decide) (by decide) (by decide)))
  have cl207 : Valid v [25, 33, 26] := fromSat (qcl6 (s 0 3 4) (s 0 3 5) (s 0 4 5) (s 3 4 5) (hq 0 3 4 5 (by decide) (by decide) (by decide)))
  have cl208 : Valid v [27, 95, 32] := fromSat (qcl7 (s 0 3 4) (s 0 3 5) (s 0 4 5) (s 3 4 5) (hq 0 3 4 5 (by decide) (by decide) (by decide)))
  have cl209 : Valid v [24, 96, 29] := fromSat (qcl0 (s 0 3 4) (s 0 3 6) (s 0 4 6) (s 3 4 6) (hq 0 3 4 6 (by decide) (by decide) (by decide)))
  have cl213 : Valid v [25, 97, 28] := fromSat (qcl4 (s 0 3 4) (s 0 3 6) (s 0 4 6) (s 3 4 6) (hq 0 3 4 6 (by decide) (by decide) (by decide)))
  have cl216 : Valid v [29, 97, 34] := fromSat (qcl7 (s 0 3 4) (s 0 3 6) (s 0 4 6) (s 3 4 6) (hq 0 3 4 6 (by decide) (by decide) (by decide)))
  have cl217 : Valid v [24, 98, 31] := fromSat (qcl0 (s 0 3 4) (s 0 3 7) (s 0 4 7) (s 3 4 7) (hq 0 3 4 7 (by decide) (by decide) (by decide)))
  have cl218 : Valid v [24, 98, 37] := fromSat (qcl1 (s 0 3 4) (s 0 3 7) (s 0 4 7) (s 3 4 7) (hq 0 3 4 7 (by decide) (by decide) (by decide)))
  have cl220 : Valid v [30, 98, 37] := fromSat (qcl3 (s 0 3 4) (s 0 3 7) (s 0 4 7) (s 3 4 7) (hq 0 3 4 7 (by decide) (by decide) (by decide)))
  have cl225 : Valid v [26, 100, 29] := fromSat (qcl0 (s 0 3 5) (s 0 3 6) (s 0 5 6) (s 3 5 6) (hq 0 3 5 6 (by decide) (by decide) (by decide)))
  have cl226 : Valid v [26, 100, 39] := fromSat (qcl1 (s 0 3 5) (s 0 3 6) (s 0 5 6) (s 3 5 6) (hq 0 3 5 6 (by decide) (by decide) (by decide)))
  have cl227 : Valid v [26, 38, 29] := fromSat (qcl2 (s 0 3 5) (s 0 3 6) (s 0 5 6) (s 3 5 6) (hq 0 3 5 6 (by decide) (by decide) (by decide)))
  have cl233 : Valid v [26, 102, 31] := fromSat (qcl0 (s 0 3 5) (s 0 3 7) (s 0 5 7) (s 3 5 7) (hq 0 3 5 7 (by decide) (by decide) (by decide)))
  have cl234 : Valid v [26, 102, 41] := fromSat (qcl1 (s 0 3 5) (s 0 3 7) (s 0 5 7) (s 3 5 7) (hq 0 3 5 7 (by decide) (by decide) (by decide)))
  have cl235 : Valid v [26, 40, 31] := fromSat (qcl2 (s 0 3 5) (s 0 3 7) (s 0 5 7) (s 3 5 7) (hq 0 3 5 7 (by decide) (by decide) (by decide)))
  have cl236 : Valid v [30, 102, 41] := fromSat (qcl3 (s 0 3 5) (s 0 3 7) (s 0 5 7) (s 3 5 7) (hq 0 3 5 7 (by decide) (by decide) (by decide)))
  have cl241 : Valid v [28, 104, 31] := fromSat (qcl0 (s 0 3 6) (s 0 3 7) (s 0 6 7) (s 3 6 7) (hq 0 3 6 7 (by decide) (by decide) (by decide)))
  have cl242 : Valid v [28, 104, 43] := fromSat (qcl1 (s 0 3 6) (s 0 3 7) (s 0 6 7) (s 3 6 7) (hq 0 3 6 7 (by decide) (by decide) (by decide)))
  have cl249 : Valid v [32, 106, 35] := fromSat (qcl0 (s 0 4 5) (s 0 4 6) (s 0 5 6) (s 4 5 6) (hq 0 4 5 6 (by decide) (by decide) (by decide)))
  have cl250 : Valid v [32, 106, 39] := fromSat (qcl1 (s 0 4 5) (s 0 4 6) (s 0 5 6) (s 4 5 6) (hq 0 4 5 6 (by decide) (by decide) (by decide)))
  have cl256 : Valid v [35, 107, 38] := fromSat (qcl7 (s 0 4 5) (s 0 4 6) (s 0 5 6) (s 4 5 6) (hq 0 4 5 6 (by decide) (by decide) (by decide)))
  have cl257 : Valid v [32, 108, 37] := fromSat (qcl0 (s 0 4 5) (s 0 4 7) (s 0 5 7) (s 4 5 7) (hq 0 4 5 7 (by decide) (by decide) (by decide)))
  have cl258 : Valid v [32, 108, 41] := fromSat (qcl1 (s 0 4 5) (s 0 4 7) (s 0 5 7) (s 4 5 7) (hq 0 4 5 7 (by decide) (by decide) (by decide)))
  have cl260 : Valid v [36, 108, 41] := fromSat (qcl3 (s 0 4 5) (s 0 4 7) (s 0 5 7) (s 4 5 7) (hq 0 4 5 7 (by decide) (by decide) (by decide)))
  have cl261 : Valid v [33, 109, 36] := fromSat (qcl4 (s 0 4 5) (s 0 4 7) (s 0 5 7) (s 4 5 7) (hq 0 4 5 7 (by decide) (by decide) (by decide)))
  have cl264 : Valid v [37, 109, 40] := fromSat (qcl7 (s 0 4 5) (s 0 4 7) (s 0 5 7) (s 4 5 7) (hq 0 4 5 7 (by decide) (by decide) (by decide)))
  have cl265 : Valid v [34, 110, 37] := fromSat (qcl0 (s 0 4 6) (s 0 4 7) (s 0 6 7) (s 4 6 7) (hq 0 4 6 7 (by decide) (by decide) (by decide)))
  have cl266 : Valid v [34, 110, 43] := fromSat (qcl1 (s 0 4 6) (s 0 4 7) (s 0 6 7) (s 4 6 7) (hq 0 4 6 7 (by decide) (by decide) (by decide)))
  have cl272 : Valid v [37, 111, 42] := fromSat (qcl7 (s 0 4 6) (s 0 4 7) (s 0 6 7) (s 4 6 7) (hq 0 4 6 7 (by decide) (by decide) (by decide)))
  have cl274 : Valid v [38, 112, 43] := fromSat (qcl1 (s 0 5 6) (s 0 5 7) (s 0 6 7) (s 5 6 7) (hq 0 5 6 7 (by decide) (by decide) (by decide)))
  have cl275 : Valid v [38, 42, 41] := fromSat (qcl2 (s 0 5 6) (s 0 5 7) (s 0 6 7) (s 5 6 7) (hq 0 5 6 7 (by decide) (by decide) (by decide)))
  have cl280 : Valid v [41, 113, 42] := fromSat (qcl7 (s 0 5 6) (s 0 5 7) (s 0 6 7) (s 5 6 7) (hq 0 5 6 7 (by decide) (by decide) (by decide)))
  have cl283 : Valid v [44, 54, 47] := fromSat (qcl2 (s 1 2 3) (s 1 2 4) (s 1 3 4) (s 2 3 4) (hq 1 2 3 4 (by decide) (by decide) (by decide)))
  have cl284 : Valid v [46, 74, 55] := fromSat (qcl3 (s 1 2 3) (s 1 2 4) (s 1 3 4) (s 2 3 4) (hq 1 2 3 4 (by decide) (by decide) (by decide)))
  have cl288 : Valid v [47, 75, 54] := fromSat (qcl7 (s 1 2 3) (s 1 2 4) (s 1 3 4) (s 2 3 4) (hq 1 2 3 4 (by decide) (by decide) (by decide)))
  have cl289 : Valid v [44, 76, 49] := fromSat (qcl0 (s 1 2 3) (s 1 2 5) (s 1 3 5) (s 2 3 5) (hq 1 2 3 5 (by decide) (by decide) (by decide)))
  have cl290 : Valid v [44, 76, 57] := fromSat (qcl1 (s 1 2 3) (s 1 2 5) (s 1 3 5) (s 2 3 5) (hq 1 2 3 5 (by decide) (by decide) (by decide)))
  have cl292 : Valid v [48, 76, 57] := fromSat (qcl3 (s 1 2 3) (s 1 2 5) (s 1 3 5) (s 2 3 5) (hq 1 2 3 5 (by decide) (by decide) (by decide)))
  have cl298 : Valid v [44, 78, 59] := fromSat (qcl1 (s 1 2 3) (s 1 2 6) (s 1 3 6) (s 2 3 6) (hq 1 2 3 6 (by decide) (by decide) (by decide)))
  have cl299 : Valid v [44, 58, 51] := fromSat (qcl2 (s 1 2 3) (s 1 2 6) (s 1 3 6) (s 2 3 6) (hq 1 2 3 6 (by decide) (by decide) (by decide)))
  have cl300 : Valid v [50, 78, 59] := fromSat (qcl3 (s 1 2 3) (s 1 2 6) (s 1 3 6) (s 2 3 6) (hq 1 2 3 6 (by decide) (by decide) (by decide)))
  have cl305 : Valid v [44, 80, 53] := fromSat (qcl0 (s 1 2 3) (s 1 2 7) (s 1 3 7) (s 2 3 7) (hq 1 2 3 7 (by decide) (by decide) (by decide)))
  have cl306 : Valid v [44, 80, 61] := fromSat (qcl1 (s 1 2 3) (s 1 2 7) (s 1 3 7) (s 2 3 7) (hq 1 2 3 7 (by decide) (by decide) (by decide)))
  have cl313 : Valid v [46, 82, 49] := fromSat (qcl0 (s 1 2 4) (s 1 2 5) (s 1 4 5) (s 2 4 5) (hq 1 2 4 5 (by decide) (by decide) (by decide)))
  have cl314 : Valid v [46, 82, 63] := fromSat (qcl1 (s 1 2 4) (s 1 2 5) (s 1 4 5) (s 2 4 5) (hq 1 2 4 5 (by decide) (by decide) (by decide)))
  have cl315 : Valid v [46, 62, 49] := fromSat (qcl2 (s 1 2 4) (s 1 2 5) (s 1 4 5) (s 2 4 5) (hq 1 2 4 5 (by decide) (by decide) (by decide)))
  have cl316 : Valid v [48, 82, 63] := fromSat (qcl3 (s 1 2 4) (s 1 2 5) (s 1 4 5) (s 2 4 5) (hq 1 2 4 5 (by decide) (by decide) (by decide)))
  have cl320 : Valid v [49, 83, 62] := fromSat (qcl7 (s 1 2 4) (s 1 2 5) (s 1 4 5) (s 2 4 5) (hq 1 2 4 5 (by decide) (by decide) (by decide)))
  have cl321 : Valid v [46, 84, 51] := fromSat (qcl0 (s 1 2 4) (s 1 2 6) (s 1 4 6) (s 2 4 6) (hq 1 2 4 6 (by decide) (by decide) (by decide)))
  have cl322 : Valid v [46, 84, 65] := fromSat (qcl1 (s 1 2 4) (s 1 2 6) (s 1 4 6) (s 2 4 6) (hq 1 2 4 6 (by decide) (by decide) (by decide)))
  have cl323 : Valid v [46, 64, 51] := fromSat (qcl2 (s 1 2 4) (s 1 2 6) (s 1 4 6) (s 2 4 6) (hq 1 2 4 6 (by decide) (by decide) (by decide)))
  have cl324 : Valid v [50, 84, 65] := fromSat (qcl3 (s 1 2 4) (s 1 2 6) (s 1 4 6) (s 2 4 6) (hq 1 2 4 6 (by decide) (by decide) (by decide)))
  have cl329 : Valid v [46, 86, 53] := fromSat (qcl0 (s 1 2 4) (s 1 2 7) (s 1 4 7) (s 2 4 7) (hq 1 2 4 7 (by decide) (by decide) (by decide)))
  have cl330 : Valid v [46, 86, 67] := fromSat (qcl1 (s 1 2 4) (s 1 2 7) (s 1 4 7) (s 2 4 7) (hq 1 2 4 7 (by decide) (by decide) (by decide)))
  have cl339 : Valid v [48, 68, 51] := fromSat (qcl2 (s 1 2 5) (s 1 2 6) (s 1 5 6) (s 2 5 6) (hq 1 2 5 6 (by decide) (by decide) (by decide)))
  have cl345 : Valid v [48, 90, 53] := fromSat (qcl0 (s 1 2 5) (s 1 2 7) (s 1 5 7) (s 2 5 7) (hq 1 2 5 7 (by decide) (by decide) (by decide)))
  have cl346 : Valid v [48, 90, 71] := fromSat (qcl1 (s 1 2 5) (s 1 2 7) (s 1 5 7) (s 2 5 7) (hq 1 2 5 7 (by decide) (by decide) (by decide)))
  have cl347 : Valid v [48, 70, 53] := fromSat (qcl2 (s 1 2 5) (s 1 2 7) (s 1 5 7) (s 2 5 7) (hq 1 2 5 7 (by decide) (by decide) (by decide)))
  have cl354 : Valid v [50, 92, 73] := fromSat (qcl1 (s 1 2 6) (s 1 2 7) (s 1 6 7) (s 2 6 7) (hq 1 2 6 7 (by decide) (by decide) (by decide)))
  have cl355 : Valid v [50, 72, 53] := fromSat (qcl2 (s 1 2 6) (s 1 2 7) (s 1 6 7) (s 2 6 7) (hq 1 2 6 7 (by decide) (by decide) (by decide)))
  have cl362 : Valid v [54, 94, 63] := fromSat (qcl1 (s 1 3 4) (s 1 3 5) (s 1 4 5) (s 3 4 5) (hq 1 3 4 5 (by decide) (by decide) (by decide)))
  have cl363 : Valid v [54, 62, 57] := fromSat (qcl2 (s 1 3 4) (s 1 3 5) (s 1 4 5) (s 3 4 5) (hq 1 3 4 5 (by decide) (by decide) (by decide)))
  have cl366 : Valid v [55, 95, 62] := fromSat (qcl5 (s 1 3 4) (s 1 3 5) (s 1 4 5) (s 3 4 5) (hq 1 3 4 5 (by decide) (by decide) (by decide)))
  have cl367 : Valid v [55, 63, 56] := fromSat (qcl6 (s 1 3 4) (s 1 3 5) (s 1 4 5) (s 3 4 5) (hq 1 3 4 5 (by decide) (by decide) (by decide)))
  have cl368 : Valid v [57, 95, 62] := fromSat (qcl7 (s 1 3 4) (s 1 3 5) (s 1 4 5) (s 3 4 5) (hq 1 3 4 5 (by decide) (by decide) (by decide)))
  have cl369 : Valid v [54, 96, 59] := fromSat (qcl0 (s 1 3 4) (s 1 3 6) (s 1 4 6) (s 3 4 6) (hq 1 3 4 6 (by decide) (by decide) (by decide)))
  have cl370 : Valid v [54, 96, 65] := fromSat (qcl1 (s 1 3 4) (s 1 3 6) (s 1 4 6) (s 3 4 6) (hq 1 3 4 6 (by decide) (by decide) (by decide)))
  have cl371 : Valid v [54, 64, 59] := fromSat (qcl2 (s 1 3 4) (s 1 3 6) (s 1 4 6) (s 3 4 6) (hq 1 3 4 6 (by decide) (by decide) (by decide)))
  have cl372 : Valid v [58, 96, 65] := fromSat (qcl3 (s 1 3 4) (s 1 3 6) (s 1 4 6) (s 3 4 6) (hq 1 3 4 6 (by decide) (by decide) (by decide)))
  have cl373 : Valid v [55, 97, 58] := fromSat (qcl4 (s 1 3 4) (s 1 3 6) (s 1 4 6) (s 3 4 6) (hq 1 3 4 6 (by decide) (by decide) (by decide)))
  have cl376 : Valid v [59, 97, 64] := fromSat (qcl7 (s 1 3 4) (s 1 3 6) (s 1 4 6) (s 3 4 6) (hq 1 3 4 6 (by decide) (by decide) (by decide)))
  have cl377 : Valid v [54, 98, 61] := fromSat (qcl0 (s 1 3 4) (s 1 3 7) (s 1 4 7) (s 3 4 7) (hq 1 3 4 7 (by decide) (by decide) (by decide)))
  have cl378 : Valid v [54, 98, 67] := fromSat (qcl1 (s 1 3 4) (s 1 3 7) (s 1 4 7) (s 3 4 7) (hq 1 3 4 7 (by decide) (by decide) (by decide)))
  have cl385 : Valid v [56, 100, 59] := fromSat (qcl0 (s 1 3 5) (s 1 3 6) (s 1 5 6) (s 3 5 6) (hq 1 3 5 6 (by decide) (by decide) (by decide)))
  have cl387 : Valid v [56, 68, 59] := fromSat (qcl2 (s 1 3 5) (s 1 3 6) (s 1 5 6) (s 3 5 6) (hq 1 3 5 6 (by decide) (by decide) (by decide)))
  have cl388 : Valid v [58, 100, 69] := fromSat (qcl3 (s 1 3 5) (s 1 3 6) (s 1 5 6) (s 3 5 6) (hq 1 3 5 6 (by decide) (by decide) (by decide)))
  have cl389 : Valid v [57, 101, 58] := fromSat (qcl4 (s 1 3 5) (s 1 3 6) (s 1 5 6) (s 3 5 6) (hq 1 3 5 6 (by decide) (by decide) (by decide)))
  have cl393 : Valid v [56, 102, 61] := fromSat (qcl0 (s 1 3 5) (s 1 3 7) (s 1 5 7) (s 3 5 7) (hq 1 3 5 7 (by decide) (by decide) (by decide)))
  have cl394 : Valid v [56, 102, 71] := fromSat (qcl1 (s 1 3 5) (s 1 3 7) (s 1 5 7) (s 3 5 7) (hq 1 3 5 7 (by decide) (by decide) (by decide)))
  have cl395 : Valid v [56, 70, 61] := fromSat (qcl2 (s 1 3 5) (s 1 3 7) (s 1 5 7) (s 3 5 7) (hq 1 3 5 7 (by decide) (by decide) (by decide)))
  have cl396 : Valid v [60, 102, 71] := fromSat (qcl3 (s 1 3 5) (s 1 3 7) (s 1 5 7) (s 3 5 7) (hq 1 3 5 7 (by decide) (by decide) (by decide)))
  have cl401 : Valid v [58, 104, 61] := fromSat (qcl0 (s 1 3 6) (s 1 3 7) (s 1 6 7) (s 3 6 7) (hq 1 3 6 7 (by decide) (by decide) (by decide)))
  have cl402 : Valid v [58, 104, 73] := fromSat (qcl1 (s 1 3 6) (s 1 3 7) (s 1 6 7) (s 3 6 7) (hq 1 3 6 7 (by decide) (by decide) (by decide)))
  have cl404 : Valid v [60, 104, 73] := fromSat (qcl3 (s 1 3 6) (s 1 3 7) (s 1 6 7) (s 3 6 7) (hq 1 3 6 7 (by decide) (by decide) (by decide)))
  have cl409 : Valid v [62, 106, 65] := fromSat (qcl0 (s 1 4 5) (s 1 4 6) (s 1 5 6) (s 4 5 6) (hq 1 4 5 6 (by decide) (by decide) (by decide)))
  have cl410 : Valid v [62, 106, 69] := fromSat (qcl1 (s 1 4 5) (s 1 4 6) (s 1 5 6) (s 4 5 6) (hq 1 4 5 6 (by decide) (by decide) (by decide)))
  have cl417 : Valid v [62, 108, 67] := fromSat (qcl0 (s 1 4 5) (s 1 4 7) (s 1 5 7) (s 4 5 7) (hq 1 4 5 7 (by decide) (by decide) (by decide)))
  have cl418 : Valid v [62, 108, 71] := fromSat (qcl1 (s 1 4 5) (s 1 4 7) (s 1 5 7) (s 4 5 7) (hq 1 4 5 7 (by decide) (by decide) (by decide)))
  have cl425 : Valid v [64, 110, 67] := fromSat (qcl0 (s 1 4 6) (s 1 4 7) (s 1 6 7) (s 4 6 7) (hq 1 4 6 7 (by decide) (by decide) (by decide)))
  have cl426 : Valid v [64, 110, 73] := fromSat (qcl1 (s 1 4 6) (s 1 4 7) (s 1 6 7) (s 4 6 7) (hq 1 4 6 7 (by decide) (by decide) (by decide)))
  have cl433 : Valid v [68, 112, 71] := fromSat (qcl0 (s 1 5 6) (s 1 5 7) (s 1 6 7) (s 5 6 7) (hq 1 5 6 7 (by decide) (by decide) (by decide)))
  have cl434 : Valid v [68, 112, 73] := fromSat (qcl1 (s 1 5 6) (s 1 5 7) (s 1 6 7) (s 5 6 7) (hq 1 5 6 7 (by decide) (by decide) (by decide)))
  have cl441 : Valid v [74, 94, 77] := fromSat (qcl0 (s 2 3 4) (s 2 3 5) (s 2 4 5) (s 3 4 5) (hq 2 3 4 5 (by decide) (by decide) (by decide)))
  have cl442 : Valid v [74, 94, 83] := fromSat (qcl1 (s 2 3 4) (s 2 3 5) (s 2 4 5) (s 3 4 5) (hq 2 3 4 5 (by decide) (by decide) (by decide)))
  have cl443 : Valid v [74, 82, 77] := fromSat (qcl2 (s 2 3 4) (s 2 3 5) (s 2 4 5) (s 3 4 5) (hq 2 3 4 5 (by decide) (by decide) (by decide)))
  have cl447 : Valid v [75, 83, 76] := fromSat (qcl6 (s 2 3 4) (s 2 3 5) (s 2 4 5) (s 3 4 5) (hq 2 3 4 5 (by decide) (by decide) (by decide)))
  have cl448 : Valid v [77, 95, 82] := fromSat (qcl7 (s 2 3 4) (s 2 3 5) (s 2 4 5) (s 3 4 5) (hq 2 3 4 5 (by decide) (by decide) (by decide)))
  have cl449 : Valid v [74, 96, 79] := fromSat (qcl0 (s 2 3 4) (s 2 3 6) (s 2 4 6) (s 3 4 6) (hq 2 3 4 6 (by decide) (by decide) (by decide)))
  have cl450 : Valid v [74, 96, 85] := fromSat (qcl1 (s 2 3 4) (s 2 3 6) (s 2 4 6) (s 3 4 6) (hq 2 3 4 6 (by decide) (by decide) (by decide)))
  have cl451 : Valid v [74, 84, 79] := fromSat (qcl2 (s 2 3 4) (s 2 3 6) (s 2 4 6) (s 3 4 6) (hq 2 3 4 6 (by decide) (by decide) (by decide)))
  have cl452 : Valid v [78, 96, 85] := fromSat (qcl3 (s 2 3 4) (s 2 3 6) (s 2 4 6) (s 3 4 6) (hq 2 3 4 6 (by decide) (by decide) (by decide)))
  have cl453 : Valid v [75, 97, 78] := fromSat (qcl4 (s 2 3 4) (s 2 3 6) (s 2 4 6) (s 3 4 6) (hq 2 3 4 6 (by decide) (by decide) (by decide)))
  have cl456 : Valid v [79, 97, 84] := fromSat (qcl7 (s 2 3 4) (s 2 3 6) (s 2 4 6) (s 3 4 6) (hq 2 3 4 6 (by decide) (by decide) (by decide)))
  have cl457 : Valid v [74, 98, 81] := fromSat (qcl0 (s 2 3 4) (s 2 3 7) (s 2 4 7) (s 3 4 7) (hq 2 3 4 7 (by decide) (by decide) (by decide)))
  have cl458 : Valid v [74, 98, 87] := fromSat (qcl1 (s 2 3 4) (s 2 3 7) (s 2 4 7) (s 3 4 7) (hq 2 3 4 7 (by decide) (by decide) (by decide)))
  have cl465 : Valid v [76, 100, 79] := fromSat (qcl0 (s 2 3 5) (s 2 3 6) (s 2 5 6) (s 3 5 6) (hq 2 3 5 6 (by decide) (by decide) (by decide)))
  have cl466 : Valid v [76, 100, 89] := fromSat (qcl1 (s 2 3 5) (s 2 3 6) (s 2 5 6) (s 3 5 6) (hq 2 3 5 6 (by decide) (by decide) (by decide)))
  have cl467 : Valid v [76, 88, 79] := fromSat (qcl2 (s 2 3 5) (s 2 3 6) (s 2 5 6) (s 3 5 6) (hq 2 3 5 6 (by decide) (by decide) (by decide)))
  have cl468 : Valid v [78, 100, 89] := fromSat (qcl3 (s 2 3 5) (s 2 3 6) (s 2 5 6) (s 3 5 6) (hq 2 3 5 6 (by decide) (by decide) (by decide)))
  have cl469 : Valid v [77, 101, 78] := fromSat (qcl4 (s 2 3 5) (s 2 3 6) (s 2 5 6) (s 3 5 6) (hq 2 3 5 6 (by decide) (by decide) (by decide)))
  have cl470 : Valid v [77, 101, 88] := fromSat (qcl5 (s 2 3 5) (s 2 3 6) (s 2 5 6) (s 3 5 6) (hq 2 3 5 6 (by decide) (by decide) (by decide)))
  have cl471 : Valid v [77, 89, 78] := fromSat (qcl6 (s 2 3 5) (s 2 3 6) (s 2 5 6) (s 3 5 6) (hq 2 3 5 6 (by decide) (by decide) (by decide)))
  have cl473 : Valid v [76, 102, 81] := fromSat (qcl0 (s 2 3 5) (s 2 3 7) (s 2 5 7) (s 3 5 7) (hq 2 3 5 7 (by decide) (by decide) (by decide)))
  have cl474 : Valid v [76, 102, 91] := fromSat (qcl1 (s 2 3 5) (s 2 3 7) (s 2 5 7) (s 3 5 7) (hq 2 3 5 7 (by decide) (by decide) (by decide)))
  have cl475 : Valid v [76, 90, 81] := fromSat (qcl2 (s 2 3 5) (s 2 3 7) (s 2 5 7) (s 3 5 7) (hq 2 3 5 7 (by decide) (by decide) (by decide)))
  have cl476 : Valid v [80, 102, 91] := fromSat (qcl3 (s 2 3 5) (s 2 3 7) (s 2 5 7) (s 3 5 7) (hq 2 3 5 7 (by decide) (by decide) (by decide)))
  have cl478 : Valid v [77, 103, 90] := fromSat (qcl5 (s 2 3 5) (s 2 3 7) (s 2 5 7) (s 3 5 7) (hq 2 3 5 7 (by decide) (by decide) (by decide)))
  have cl481 : Valid v [78, 104, 81] := fromSat (qcl0 (s 2 3 6) (s 2 3 7) (s 2 6 7) (s 3 6 7) (hq 2 3 6 7 (by decide) (by decide) (by decide)))
  have cl482 : Valid v [78, 104, 93] := fromSat (qcl1 (s 2 3 6) (s 2 3 7) (s 2 6 7) (s 3 6 7) (hq 2 3 6 7 (by decide) (by decide) (by decide)))
  have cl489 : Valid v [82, 106, 85] := fromSat (qcl0 (s 2 4 5) (s 2 4 6) (s 2 5 6) (s 4 5 6) (hq 2 4 5 6 (by decide) (by decide) (by decide)))
  have cl490 : Valid v [82, 106, 89] := fromSat (qcl1 (s 2 4 5) (s 2 4 6) (s 2 5 6) (s 4 5 6) (hq 2 4 5 6 (by decide) (by decide) (by decide)))
  have cl491 : Valid v [82, 88, 85] := fromSat (qcl2 (s 2 4 5) (s 2 4 6) (s 2 5 6) (s 4 5 6) (hq 2 4 5 6 (by decide) (by decide) (by decide)))
  have cl496 : Valid v [85, 107, 88] := fromSat (qcl7 (s 2 4 5) (s 2 4 6) (s 2 5 6) (s 4 5 6) (hq 2 4 5 6 (by decide) (by decide) (by decide)))
  have cl497 : Valid v [82, 108, 87] := fromSat (qcl0 (s 2 4 5) (s 2 4 7) (s 2 5 7) (s 4 5 7) (hq 2 4 5 7 (by decide) (by decide) (by decide)))
  have cl498 : Valid v [82, 108, 91] := fromSat (qcl1 (s 2 4 5) (s 2 4 7) (s 2 5 7) (s 4 5 7) (hq 2 4 5 7 (by decide) (by decide) (by decide)))
  have cl505 : Valid v [84, 110, 87] := fromSat (qcl0 (s 2 4 6) (s 2 4 7) (s 2 6 7) (s 4 6 7) (hq 2 4 6 7 (by decide) (by decide) (by decide)))
  have cl506 : Valid v [84, 110, 93] := fromSat (qcl1 (s 2 4 6) (s 2 4 7) (s 2 6 7) (s 4 6 7) (hq 2 4 6 7 (by decide) (by decide) (by decide)))
  have cl513 : Valid v [88, 112, 91] := fromSat (qcl0 (s 2 5 6) (s 2 5 7) (s 2 6 7) (s 5 6 7) (hq 2 5 6 7 (by decide) (by decide) (by decide)))
  have cl514 : Valid v [88, 112, 93] := fromSat (qcl1 (s 2 5 6) (s 2 5 7) (s 2 6 7) (s 5 6 7) (hq 2 5 6 7 (by decide) (by decide) (by decide)))
  have cl515 : Valid v [88, 92, 91] := fromSat (qcl2 (s 2 5 6) (s 2 5 7) (s 2 6 7) (s 5 6 7) (hq 2 5 6 7 (by decide) (by decide) (by decide)))
  have cl518 : Valid v [89, 113, 92] := fromSat (qcl5 (s 2 5 6) (s 2 5 7) (s 2 6 7) (s 5 6 7) (hq 2 5 6 7 (by decide) (by decide) (by decide)))
  have cl521 : Valid v [94, 106, 97] := fromSat (qcl0 (s 3 4 5) (s 3 4 6) (s 3 5 6) (s 4 5 6) (hq 3 4 5 6 (by decide) (by decide) (by decide)))
  have cl522 : Valid v [94, 106, 101] := fromSat (qcl1 (s 3 4 5) (s 3 4 6) (s 3 5 6) (s 4 5 6) (hq 3 4 5 6 (by decide) (by decide) (by decide)))
  have cl523 : Valid v [94, 100, 97] := fromSat (qcl2 (s 3 4 5) (s 3 4 6) (s 3 5 6) (s 4 5 6) (hq 3 4 5 6 (by decide) (by decide) (by decide)))
  have cl528 : Valid v [97, 107, 100] := fromSat (qcl7 (s 3 4 5) (s 3 4 6) (s 3 5 6) (s 4 5 6) (hq 3 4 5 6 (by decide) (by decide) (by decide)))
  have cl529 : Valid v [94, 108, 99] := fromSat (qcl0 (s 3 4 5) (s 3 4 7) (s 3 5 7) (s 4 5 7) (hq 3 4 5 7 (by decide) (by decide) (by decide)))
  have cl530 : Valid v [94, 108, 103] := fromSat (qcl1 (s 3 4 5) (s 3 4 7) (s 3 5 7) (s 4 5 7) (hq 3 4 5 7 (by decide) (by decide) (by decide)))
  have cl531 : Valid v [94, 102, 99] := fromSat (qcl2 (s 3 4 5) (s 3 4 7) (s 3 5 7) (s 4 5 7) (hq 3 4 5 7 (by decide) (by decide) (by decide)))
  have cl537 : Valid v [96, 110, 99] := fromSat (qcl0 (s 3 4 6) (s 3 4 7) (s 3 6 7) (s 4 6 7) (hq 3 4 6 7 (by decide) (by decide) (by decide)))
  have cl538 : Valid v [96, 110, 105] := fromSat (qcl1 (s 3 4 6) (s 3 4 7) (s 3 6 7) (s 4 6 7) (hq 3 4 6 7 (by decide) (by decide) (by decide)))
  have cl542 : Valid v [97, 111, 104] := fromSat (qcl5 (s 3 4 6) (s 3 4 7) (s 3 6 7) (s 4 6 7) (hq 3 4 6 7 (by decide) (by decide) (by decide)))
  have cl544 : Valid v [99, 111, 104] := fromSat (qcl7 (s 3 4 6) (s 3 4 7) (s 3 6 7) (s 4 6 7) (hq 3 4 6 7 (by decide) (by decide) (by decide)))
  have cl546 : Valid v [100, 112, 105] := fromSat (qcl1 (s 3 5 6) (s 3 5 7) (s 3 6 7) (s 5 6 7) (hq 3 5 6 7 (by decide) (by decide) (by decide)))
  have cl547 : Valid v [100, 104, 103] := fromSat (qcl2 (s 3 5 6) (s 3 5 7) (s 3 6 7) (s 5 6 7) (hq 3 5 6 7 (by decide) (by decide) (by decide)))
  have cl550 : Valid v [101, 113, 104] := fromSat (qcl5 (s 3 5 6) (s 3 5 7) (s 3 6 7) (s 5 6 7) (hq 3 5 6 7 (by decide) (by decide) (by decide)))
  have cl551 : Valid v [101, 105, 102] := fromSat (qcl6 (s 3 5 6) (s 3 5 7) (s 3 6 7) (s 5 6 7) (hq 3 5 6 7 (by decide) (by decide) (by decide)))
  have cl552 : Valid v [103, 113, 104] := fromSat (qcl7 (s 3 5 6) (s 3 5 7) (s 3 6 7) (s 5 6 7) (hq 3 5 6 7 (by decide) (by decide) (by decide)))
  have cl553 : Valid v [106, 112, 109] := fromSat (qcl0 (s 4 5 6) (s 4 5 7) (s 4 6 7) (s 5 6 7) (hq 4 5 6 7 (by decide) (by decide) (by decide)))
  have cl554 : Valid v [106, 112, 111] := fromSat (qcl1 (s 4 5 6) (s 4 5 7) (s 4 6 7) (s 5 6 7) (hq 4 5 6 7 (by decide) (by decide) (by decide)))
  have cl555 : Valid v [106, 110, 109] := fromSat (qcl2 (s 4 5 6) (s 4 5 7) (s 4 6 7) (s 5 6 7) (hq 4 5 6 7 (by decide) (by decide) (by decide)))
  have cl556 : Valid v [108, 112, 111] := fromSat (qcl3 (s 4 5 6) (s 4 5 7) (s 4 6 7) (s 5 6 7) (hq 4 5 6 7 (by decide) (by decide) (by decide)))
  have cl561 : Valid v [3, 45] := fromSat (ccl (s 0 1 2) (s 1 2 3) (hc 0 1 2 3 (by decide) (by decide) (by decide)))
  have cl562 : Valid v [3, 47] := fromSat (ccl (s 0 1 2) (s 1 2 4) (hc 0 1 2 4 (by decide) (by decide) (by decide)))
  have cl563 : Valid v [3, 49] := fromSat (ccl (s 0 1 2) (s 1 2 5) (hc 0 1 2 5 (by decide) (by decide) (by decide)))
  have cl564 : Valid v [3, 51] := fromSat (ccl (s 0 1 2) (s 1 2 6) (hc 0 1 2 6 (by decide) (by decide) (by decide)))
  have cl565 : Valid v [3, 53] := fromSat (ccl (s 0 1 2) (s 1 2 7) (hc 0 1 2 7 (by decide) (by decide) (by decide)))
  have cl566 : Valid v [5, 55] := fromSat (ccl (s 0 1 3) (s 1 3 4) (hc 0 1 3 4 (by decide) (by decide) (by decide)))
  have cl567 : Valid v [5, 57] := fromSat (ccl (s 0 1 3) (s 1 3 5) (hc 0 1 3 5 (by decide) (by decide) (by decide)))
  have cl568 : Valid v [5, 59] := fromSat (ccl (s 0 1 3) (s 1 3 6) (hc 0 1 3 6 (by decide) (by decide) (by decide)))
  have cl570 : Valid v [7, 63] := fromSat (ccl (s 0 1 4) (s 1 4 5) (hc 0 1 4 5 (by decide) (by decide) (by decide)))
  have cl571 : Valid v [7, 65] := fromSat (ccl (s 0 1 4) (s 1 4 6) (hc 0 1 4 6 (by decide) (by decide) (by decide)))
  have cl576 : Valid v [15, 75] := fromSat (ccl (s 0 2 3) (s 2 3 4) (hc 0 2 3 4 (by decide) (by decide) (by decide)))
  have cl577 : Valid v [15, 77] := fromSat (ccl (s 0 2 3) (s 2 3 5) (hc 0 2 3 5 (by decide) (by decide) (by decide)))
  have cl578 : Valid v [15, 79] := fromSat (ccl (s 0 2 3) (s 2 3 6) (hc 0 2 3 6 (by decide) (by decide) (by decide)))
  have cl579 : Valid v [15, 81] := fromSat (ccl (s 0 2 3) (s 2 3 7) (hc 0 2 3 7 (by decide) (by decide) (by decide)))
  have cl580 : Valid v [17, 83] := fromSat (ccl (s 0 2 4) (s 2 4 5) (hc 0 2 4 5 (by decide) (by decide) (by decide)))
  have cl581 : Valid v [17, 85] := fromSat (ccl (s 0 2 4) (s 2 4 6) (hc 0 2 4 6 (by decide) (by decide) (by decide)))
  have cl583 : Valid v [19, 89] := fromSat (ccl (s 0 2 5) (s 2 5 6) (hc 0 2 5 6 (by decide) (by decide) (by decide)))
  have cl584 : Valid v [19, 91] := fromSat (ccl (s 0 2 5) (s 2 5 7) (hc 0 2 5 7 (by decide) (by decide) (by decide)))
  have cl586 : Valid v [25, 95] := fromSat (ccl (s 0 3 4) (s 3 4 5) (hc 0 3 4 5 (by decide) (by decide) (by decide)))
  have cl587 : Valid v [25, 97] := fromSat (ccl (s 0 3 4) (s 3 4 6) (hc 0 3 4 6 (by decide) (by decide) (by decide)))
  have cl589 : Valid v [27, 101] := fromSat (ccl (s 0 3 5) (s 3 5 6) (hc 0 3 5 6 (by decide) (by decide) (by decide)))
  have cl591 : Valid v [29, 105] := fromSat (ccl (s 0 3 6) (s 3 6 7) (hc 0 3 6 7 (by decide) (by decide) (by decide)))
  have cl592 : Valid v [33, 107] := fromSat (ccl (s 0 4 5) (s 4 5 6) (hc 0 4 5 6 (by decide) (by decide) (by decide)))
  have cl593 : Valid v [33, 109] := fromSat (ccl (s 0 4 5) (s 4 5 7) (hc 0 4 5 7 (by decide) (by decide) (by decide)))
  have cl594 : Valid v [35, 111] := fromSat (ccl (s 0 4 6) (s 4 6 7) (hc 0 4 6 7 (by decide) (by decide) (by decide)))
  have cl595 : Valid v [39, 113] := fromSat (ccl (s 0 5 6) (s 5 6 7) (hc 0 5 6 7 (by decide) (by decide) (by decide)))
  have cl596 : Valid v [45, 75] := fromSat (ccl (s 1 2 3) (s 2 3 4) (hc 1 2 3 4 (by decide) (by decide) (by decide)))
  have cl597 : Valid v [45, 77] := fromSat (ccl (s 1 2 3) (s 2 3 5) (hc 1 2 3 5 (by decide) (by decide) (by decide)))
  have cl598 : Valid v [45, 79] := fromSat (ccl (s 1 2 3) (s 2 3 6) (hc 1 2 3 6 (by decide) (by decide) (by decide)))
  have cl600 : Valid v [47, 83] := fromSat (ccl (s 1 2 4) (s 2 4 5) (hc 1 2 4 5 (by decide) (by decide) (by decide)))
  have cl601 : Valid v [47, 85] := fromSat (ccl (s 1 2 4) (s 2 4 6) (hc 1 2 4 6 (by decide) (by decide) (by decide)))
  have cl602 : Valid v [47, 87] := fromSat (ccl (s 1 2 4) (s 2 4 7) (hc 1 2 4 7 (by decide) (by decide) (by decide)))
  have cl603 : Valid v [49, 89] := fromSat (ccl (s 1 2 5) (s 2 5 6) (hc 1 2 5 6 (by decide) (by decide) (by decide)))
  have cl604 : Valid v [49, 91] := fromSat (ccl (s 1 2 5) (s 2 5 7) (hc 1 2 5 7 (by decide) (by decide) (by decide)))
  have cl606 : Valid v [55, 95] := fromSat (ccl (s 1 3 4) (s 3 4 5) (hc 1 3 4 5 (by decide) (by decide) (by decide)))
  have cl607 : Valid v [55, 97] := fromSat (ccl (s 1 3 4) (s 3 4 6) (hc 1 3 4 6 (by decide) (by decide) (by decide)))
  have cl608 : Valid v [55, 99] := fromSat (ccl (s 1 3 4) (s 3 4 7) (hc 1 3 4 7 (by decide) (by decide) (by decide)))
  have cl609 : Valid v [57, 101] := fromSat (ccl (s 1 3 5) (s 3 5 6) (hc 1 3 5 6 (by decide) (by decide) (by decide)))
  have cl610 : Valid v [57, 103] := fromSat (ccl (s 1 3 5) (s 3 5 7) (hc 1 3 5 7 (by decide) (by decide) (by decide)))
  have cl611 : Valid v [59, 105] := fromSat (ccl (s 1 3 6) (s 3 6 7) (hc 1 3 6 7 (by decide) (by decide) (by decide)))
  have cl612 : Valid v [63, 107] := fromSat (ccl (s 1 4 5) (s 4 5 6) (hc 1 4 5 6 (by decide) (by decide) (by decide)))
  have cl613 : Valid v [63, 109] := fromSat (ccl (s 1 4 5) (s 4 5 7) (hc 1 4 5 7 (by decide) (by decide) (by decide)))
  have cl614 : Valid v [65, 111] := fromSat (ccl (s 1 4 6) (s 4 6 7) (hc 1 4 6 7 (by decide) (by decide) (by decide)))
  have cl615 : Valid v [69, 113] := fromSat (ccl (s 1 5 6) (s 5 6 7) (hc 1 5 6 7 (by decide) (by decide) (by decide)))
  have cl616 : Valid v [75, 95] := fromSat (ccl (s 2 3 4) (s 3 4 5) (hc 2 3 4 5 (by decide) (by decide) (by decide)))
  have cl617 : Valid v [75, 97] := fromSat (ccl (s 2 3 4) (s 3 4 6) (hc 2 3 4 6 (by decide) (by decide) (by decide)))
  have cl618 : Valid v [75, 99] := fromSat (ccl (s 2 3 4) (s 3 4 7) (hc 2 3 4 7 (by decide) (by decide) (by decide)))
  have cl619 : Valid v [77, 101] := fromSat (ccl (s 2 3 5) (s 3 5 6) (hc 2 3 5 6 (by decide) (by decide) (by decide)))
  have cl620 : Valid v [77, 103] := fromSat (ccl (s 2 3 5) (s 3 5 7) (hc 2 3 5 7 (by decide) (by decide) (by decide)))
  have cl621 : Valid v [79, 105] := fromSat (ccl (s 2 3 6) (s 3 6 7) (hc 2 3 6 7 (by decide) (by decide) (by decide)))
  have cl622 : Valid v [83, 107] := fromSat (ccl (s 2 4 5) (s 4 5 6) (hc 2 4 5 6 (by decide) (by decide) (by decide)))
  have cl623 : Valid v [83, 109] := fromSat (ccl (s 2 4 5) (s 4 5 7) (hc 2 4 5 7 (by decide) (by decide) (by decide)))
  have cl624 : Valid v [85, 111] := fromSat (ccl (s 2 4 6) (s 4 6 7) (hc 2 4 6 7 (by decide) (by decide) (by decide)))
  have cl625 : Valid v [89, 113] := fromSat (ccl (s 2 5 6) (s 5 6 7) (hc 2 5 6 7 (by decide) (by decide) (by decide)))
  have cl626 : Valid v [95, 107] := fromSat (ccl (s 3 4 5) (s 4 5 6) (hc 3 4 5 6 (by decide) (by decide) (by decide)))
  have cl627 : Valid v [95, 109] := fromSat (ccl (s 3 4 5) (s 4 5 7) (hc 3 4 5 7 (by decide) (by decide) (by decide)))
  have cl628 : Valid v [97, 111] := fromSat (ccl (s 3 4 6) (s 4 6 7) (hc 3 4 6 7 (by decide) (by decide) (by decide)))
  have cl629 : Valid v [101, 113] := fromSat (ccl (s 3 5 6) (s 5 6 7) (hc 3 5 6 7 (by decide) (by decide) (by decide)))
  have cl630 : Valid v [107, 113] := fromSat (ccl (s 4 5 6) (s 5 6 7) (hc 4 5 6 7 (by decide) (by decide) (by decide)))
  have cl631 : Valid v [114, 3, 5] := fromSat (xcl0 (s 0 1 2) (s 0 1 3))
  have cl632 : Valid v [114, 2, 4] := fromSat (xcl1 (s 0 1 2) (s 0 1 3))
  have cl635 : Valid v [116, 3, 7] := fromSat (xcl0 (s 0 1 2) (s 0 1 4))
  have cl636 : Valid v [116, 2, 6] := fromSat (xcl1 (s 0 1 2) (s 0 1 4))
  have cl639 : Valid v [118, 15, 17] := fromSat (xcl0 (s 0 2 3) (s 0 2 4))
  have cl640 : Valid v [118, 14, 16] := fromSat (xcl1 (s 0 2 3) (s 0 2 4))
  have cl642 : Valid v [119, 14, 17] := fromSat (xcl3 (s 0 2 3) (s 0 2 4))
  have cl643 : Valid v [120, 15, 45] := fromSat (xcl0 (s 0 2 3) (s 1 2 3))
  have cl644 : Valid v [120, 14, 44] := fromSat (xcl1 (s 0 2 3) (s 1 2 3))
  have cl647 : Valid v [122, 15, 47] := fromSat (xcl0 (s 0 2 3) (s 1 2 4))
  have cl648 : Valid v [122, 14, 46] := fromSat (xcl1 (s 0 2 3) (s 1 2 4))
  have cl651 : Valid v [124, 25, 55] := fromSat (xcl0 (s 0 3 4) (s 1 3 4))
  have cl652 : Valid v [124, 24, 54] := fromSat (xcl1 (s 0 3 4) (s 1 3 4))
  have cl655 : Valid v [126, 25, 75] := fromSat (xcl0 (s 0 3 4) (s 2 3 4))
  have cl656 : Valid v [126, 24, 74] := fromSat (xcl1 (s 0 3 4) (s 2 3 4))
  have cl659 : Valid v [115, 117, 119, 121, 123, 125, 127] := fromSat (pcl s 0 1 2 3 4 (h 0 1 2 3 4 (by decide) (by decide) (by decide) (by decide)))
  have cl660 : Valid v [128, 3, 9] := fromSat (xcl0 (s 0 1 2) (s 0 1 5))
  have cl661 : Valid v [128, 2, 8] := fromSat (xcl1 (s 0 1 2) (s 0 1 5))
  have cl664 : Valid v [130, 15, 19] := fromSat (xcl0 (s 0 2 3) (s 0 2 5))
  have cl665 : Valid v [130, 14, 18] := fromSat (xcl1 (s 0 2 3) (s 0 2 5))
  have cl668 : Valid v [132, 15, 49] := fromSat (xcl0 (s 0 2 3) (s 1 2 5))
  have cl669 : Valid v [132, 14, 48] := fromSat (xcl1 (s 0 2 3) (s 1 2 5))
  have cl672 : Valid v [134, 27, 57] := fromSat (xcl0 (s 0 3 5) (s 1 3 5))
  have cl673 : Valid v [134, 26, 56] := fromSat (xcl1 (s 0 3 5) (s 1 3 5))
  have cl676 : Valid v [136, 27, 77] := fromSat (xcl0 (s 0 3 5) (s 2 3 5))
  have cl677 : Valid v [136, 26, 76] := fromSat (xcl1 (s 0 3 5) (s 2 3 5))
  have cl680 : Valid v [115, 129, 131, 121, 133, 135, 137] := fromSat (pcl s 0 1 2 3 5 (h 0 1 2 3 5 (by decide) (by decide) (by decide) (by decide)))
  have cl681 : Valid v [138, 3, 11] := fromSat (xcl0 (s 0 1 2) (s 0 1 6))
  have cl682 : Valid v [138, 2, 10] := fromSat (xcl1 (s 0 1 2) (s 0 1 6))
  have cl685 : Valid v [140, 15, 21] := fromSat (xcl0 (s 0 2 3) (s 0 2 6))
  have cl686 : Valid v [140, 14, 20] := fromSat (xcl1 (s 0 2 3) (s 0 2 6))
  have cl690 : Valid v [142, 14, 50] := fromSat (xcl1 (s 0 2 3) (s 1 2 6))
  have cl694 : Valid v [144, 28, 58] := fromSat (xcl1 (s 0 3 6) (s 1 3 6))
  have cl698 : Valid v [146, 28, 78] := fromSat (xcl1 (s 0 3 6) (s 2 3 6))
  have cl701 : Valid v [115, 139, 141, 121, 143, 145, 147] := fromSat (pcl s 0 1 2 3 6 (h 0 1 2 3 6 (by decide) (by decide) (by decide) (by decide)))
  have cl703 : Valid v [148, 2, 12] := fromSat (xcl1 (s 0 1 2) (s 0 1 7))
  have cl706 : Valid v [150, 15, 23] := fromSat (xcl0 (s 0 2 3) (s 0 2 7))
  have cl707 : Valid v [150, 14, 22] := fromSat (xcl1 (s 0 2 3) (s 0 2 7))
  have cl711 : Valid v [152, 14, 52] := fromSat (xcl1 (s 0 2 3) (s 1 2 7))
  have cl715 : Valid v [154, 30, 60] := fromSat (xcl1 (s 0 3 7) (s 1 3 7))
  have cl719 : Valid v [156, 30, 80] := fromSat (xcl1 (s 0 3 7) (s 2 3 7))
  have cl722 : Valid v [115, 149, 151, 121, 153, 155, 157] := fromSat (pcl s 0 1 2 3 7 (h 0 1 2 3 7 (by decide) (by decide) (by decide) (by decide)))
  have cl723 : Valid v [158, 17, 19] := fromSat (xcl0 (s 0 2 4) (s 0 2 5))
  have cl724 : Valid v [158, 16, 18] := fromSat (xcl1 (s 0 2 4) (s 0 2 5))
  have cl726 : Valid v [159, 16, 19] := fromSat (xcl3 (s 0 2 4) (s 0 2 5))
  have cl728 : Valid v [160, 16, 46] := fromSat (xcl1 (s 0 2 4) (s 1 2 4))
  have cl732 : Valid v [162, 16, 48] := fromSat (xcl1 (s 0 2 4) (s 1 2 5))
  have cl734 : Valid v [163, 16, 49] := fromSat (xcl3 (s 0 2 4) (s 1 2 5))
  have cl735 : Valid v [164, 33, 63] := fromSat (xcl0 (s 0 4 5) (s 1 4 5))
  have cl736 : Valid v [164, 32, 62] := fromSat (xcl1 (s 0 4 5) (s 1 4 5))
  have cl739 : Valid v [166, 33, 83] := fromSat (xcl0 (s 0 4 5) (s 2 4 5))
  have cl740 : Valid v [166, 32, 82] := fromSat (xcl1 (s 0 4 5) (s 2 4 5))
  have cl741 : Valid v [167, 33, 82] := fromSat (xcl2 (s 0 4 5) (s 2 4 5))
  have cl742 : Valid v [167, 32, 83] := fromSat (xcl3 (s 0 4 5) (s 2 4 5))
  have cl743 : Valid v [117, 129, 159, 161, 163, 165, 167] := fromSat (pcl s 0 1 2 4 5 (h 0 1 2 4 5 (by decide) (by decide) (by decide) (by decide)))
  have cl745 : Valid v [168, 16, 20] := fromSat (xcl1 (s 0 2 4) (s 0 2 6))
  have cl749 : Valid v [170, 16, 50] := fromSat (xcl1 (s 0 2 4) (s 1 2 6))
  have cl752 : Valid v [172, 35, 65] := fromSat (xcl0 (s 0 4 6) (s 1 4 6))
  have cl753 : Valid v [172, 34, 64] := fromSat (xcl1 (s 0 4 6) (s 1 4 6))
  have cl757 : Valid v [174, 34, 84] := fromSat (xcl1 (s 0 4 6) (s 2 4 6))
  have cl760 : Valid v [117, 139, 169, 161, 171, 173, 175] := fromSat (pcl s 0 1 2 4 6 (h 0 1 2 4 6 (by decide) (by decide) (by decide) (by decide)))
  have cl761 : Valid v [176, 17, 23] := fromSat (xcl0 (s 0 2 4) (s 0 2 7))
  have cl762 : Valid v [176, 16, 22] := fromSat (xcl1 (s 0 2 4) (s 0 2 7))
  have cl766 : Valid v [178, 16, 52] := fromSat (xcl1 (s 0 2 4) (s 1 2 7))
  have cl770 : Valid v [180, 36, 66] := fromSat (xcl1 (s 0 4 7) (s 1 4 7))
  have cl774 : Valid v [182, 36, 86] := fromSat (xcl1 (s 0 4 7) (s 2 4 7))
  have cl777 : Valid v [117, 149, 177, 161, 179, 181, 183] := fromSat (pcl s 0 1 2 4 7 (h 0 1 2 4 7 (by decide) (by decide) (by decide) (by decide)))
  have cl779 : Valid v [184, 18, 20] := fromSat (xcl1 (s 0 2 5) (s 0 2 6))
  have cl783 : Valid v [186, 18, 48] := fromSat (xcl1 (s 0 2 5) (s 1 2 5))
  have cl787 : Valid v [188, 18, 50] := fromSat (xcl1 (s 0 2 5) (s 1 2 6))
  have cl791 : Valid v [190, 38, 68] := fromSat (xcl1 (s 0 5 6) (s 1 5 6))
  have cl795 : Valid v [192, 38, 88] := fromSat (xcl1 (s 0 5 6) (s 2 5 6))
  have cl798 : Valid v [129, 139, 185, 187, 189, 191, 193] := fromSat (pcl s 0 1 2 5 6 (h 0 1 2 5 6 (by decide) (by decide) (by decide) (by decide)))
  have cl800 : Valid v [194, 18, 22] := fromSat (xcl1 (s 0 2 5) (s 0 2 7))
  have cl804 : Valid v [196, 18, 52] := fromSat (xcl1 (s 0 2 5) (s 1 2 7))
  have cl808 : Valid v [198, 40, 70] := fromSat (xcl1 (s 0 5 7) (s 1 5 7))
  have cl812 : Valid v [200, 40, 90] := fromSat (xcl1 (s 0 5 7) (s 2 5 7))
  have cl815 : Valid v [129, 149, 195, 187, 197, 199, 201] := fromSat (pcl s 0 1 2 5 7 (h 0 1 2 5 7 (by decide) (by decide) (by decide) (by decide)))
  have cl817 : Valid v [202, 20, 22] := fromSat (xcl1 (s 0 2 6) (s 0 2 7))
  have cl821 : Valid v [204, 20, 50] := fromSat (xcl1 (s 0 2 6) (s 1 2 6))
  have cl825 : Valid v [206, 20, 52] := fromSat (xcl1 (s 0 2 6) (s 1 2 7))
  have cl829 : Valid v [208, 42, 72] := fromSat (xcl1 (s 0 6 7) (s 1 6 7))
  have cl833 : Valid v [210, 42, 92] := fromSat (xcl1 (s 0 6 7) (s 2 6 7))
  have cl836 : Valid v [139, 149, 203, 205, 207, 209, 211] := fromSat (pcl s 0 1 2 6 7 (h 0 1 2 6 7 (by decide) (by decide) (by decide) (by decide)))
  have cl837 : Valid v [212, 5, 7] := fromSat (xcl0 (s 0 1 3) (s 0 1 4))
  have cl838 : Valid v [212, 4, 6] := fromSat (xcl1 (s 0 1 3) (s 0 1 4))
  have cl842 : Valid v [214, 4, 8] := fromSat (xcl1 (s 0 1 3) (s 0 1 5))
  have cl845 : Valid v [216, 25, 27] := fromSat (xcl0 (s 0 3 4) (s 0 3 5))
  have cl846 : Valid v [216, 24, 26] := fromSat (xcl1 (s 0 3 4) (s 0 3 5))
  have cl853 : Valid v [220, 33, 95] := fromSat (xcl0 (s 0 4 5) (s 3 4 5))
  have cl854 : Valid v [220, 32, 94] := fromSat (xcl1 (s 0 4 5) (s 3 4 5))
  have cl856 : Valid v [221, 32, 95] := fromSat (xcl3 (s 0 4 5) (s 3 4 5))
  have cl858 : Valid v [222, 5, 11] := fromSat (xcl0 (s 0 1 3) (s 0 1 6))
  have cl859 : Valid v [222, 4, 10] := fromSat (xcl1 (s 0 1 3) (s 0 1 6))
  have cl860 : Valid v [223, 5, 10] := fromSat (xcl2 (s 0 1 3) (s 0 1 6))
  have cl862 : Valid v [224, 25, 29] := fromSat (xcl0 (s 0 3 4) (s 0 3 6))
  have cl863 : Valid v [224, 24, 28] := fromSat (xcl1 (s 0 3 4) (s 0 3 6))
  have cl867 : Valid v [226, 24, 58] := fromSat (xcl1 (s 0 3 4) (s 1 3 6))
  have cl870 : Valid v [228, 35, 97] := fromSat (xcl0 (s 0 4 6) (s 3 4 6))
  have cl871 : Valid v [228, 34, 96] := fromSat (xcl1 (s 0 4 6) (s 3 4 6))
  have cl874 : Valid v [213, 223, 225, 125, 227, 173, 229] := fromSat (pcl s 0 1 3 4 6 (h 0 1 3 4 6 (by decide) (by decide) (by decide) (by decide)))
  have cl876 : Valid v [230, 4, 12] := fromSat (xcl1 (s 0 1 3) (s 0 1 7))
  have cl879 : Valid v [232, 25, 31] := fromSat (xcl0 (s 0 3 4) (s 0 3 7))
  have cl880 : Valid v [232, 24, 30] := fromSat (xcl1 (s 0 3 4) (s 0 3 7))
  have cl888 : Valid v [236, 36, 98] := fromSat (xcl1 (s 0 4 7) (s 3 4 7))
  have cl893 : Valid v [238, 26, 28] := fromSat (xcl1 (s 0 3 5) (s 0 3 6))
  have cl897 : Valid v [240, 26, 58] := fromSat (xcl1 (s 0 3 5) (s 1 3 6))
  have cl901 : Valid v [242, 38, 100] := fromSat (xcl1 (s 0 5 6) (s 3 5 6))
  have cl904 : Valid v [215, 223, 239, 135, 241, 191, 243] := fromSat (pcl s 0 1 3 5 6 (h 0 1 3 5 6 (by decide) (by decide) (by decide) (by decide)))
  have cl906 : Valid v [244, 26, 30] := fromSat (xcl1 (s 0 3 5) (s 0 3 7))
  have cl914 : Valid v [248, 40, 102] := fromSat (xcl1 (s 0 5 7) (s 3 5 7))
  have cl919 : Valid v [250, 28, 30] := fromSat (xcl1 (s 0 3 6) (s 0 3 7))
  have cl923 : Valid v [252, 28, 60] := fromSat (xcl1 (s 0 3 6) (s 1 3 7))
  have cl927 : Valid v [254, 42, 104] := fromSat (xcl1 (s 0 6 7) (s 3 6 7))
  have cl930 : Valid v [223, 231, 251, 145, 253, 209, 255] := fromSat (pcl s 0 1 3 6 7 (h 0 1 3 6 7 (by decide) (by decide) (by decide) (by decide)))
  have cl936 : Valid v [258, 6, 10] := fromSat (xcl1 (s 0 1 4) (s 0 1 6))
  have cl939 : Valid v [260, 33, 35] := fromSat (xcl0 (s 0 4 5) (s 0 4 6))
  have cl940 : Valid v [260, 32, 34] := fromSat (xcl1 (s 0 4 5) (s 0 4 6))
  have cl948 : Valid v [264, 38, 106] := fromSat (xcl1 (s 0 5 6) (s 4 5 6))
  have cl953 : Valid v [266, 6, 12] := fromSat (xcl1 (s 0 1 4) (s 0 1 7))
  have cl956 : Valid v [268, 33, 37] := fromSat (xcl0 (s 0 4 5) (s 0 4 7))
  have cl957 : Valid v [268, 32, 36] := fromSat (xcl1 (s 0 4 5) (s 0 4 7))
  have cl965 : Valid v [272, 40, 108] := fromSat (xcl1 (s 0 5 7) (s 4 5 7))
  have cl970 : Valid v [274, 34, 36] := fromSat (xcl1 (s 0 4 6) (s 0 4 7))
  have cl974 : Valid v [276, 34, 66] := fromSat (xcl1 (s 0 4 6) (s 1 4 7))
  have cl978 : Valid v [278, 42, 110] := fromSat (xcl1 (s 0 6 7) (s 4 6 7))
  have cl981 : Valid v [259, 267, 275, 173, 277, 209, 279] := fromSat (pcl s 0 1 4 6 7 (h 0 1 4 6 7 (by decide) (by decide) (by decide) (by decide)))
  have cl983 : Valid v [280, 8, 10] := fromSat (xcl1 (s 0 1 5) (s 0 1 6))
  have cl987 : Valid v [282, 8, 12] := fromSat (xcl1 (s 0 1 5) (s 0 1 7))
  have cl991 : Valid v [284, 38, 40] := fromSat (xcl1 (s 0 5 6) (s 0 5 7))
  have cl995 : Valid v [286, 38, 70] := fromSat (xcl1 (s 0 5 6) (s 1 5 7))
  have cl999 : Valid v [288, 42, 112] := fromSat (xcl1 (s 0 6 7) (s 5 6 7))
  have cl1002 : Valid v [281, 283, 285, 191, 287, 209, 289] := fromSat (pcl s 0 1 5 6 7 (h 0 1 5 6 7 (by decide) (by decide) (by decide) (by decide)))
  have cl1004 : Valid v [290, 24, 76] := fromSat (xcl1 (s 0 3 4) (s 2 3 5))
  have cl1007 : Valid v [119, 131, 217, 127, 291, 167, 221] := fromSat (pcl s 0 2 3 4 5 (h 0 2 3 4 5 (by decide) (by decide) (by decide) (by decide)))
  have cl1009 : Valid v [292, 24, 78] := fromSat (xcl1 (s 0 3 4) (s 2 3 6))
  have cl1012 : Valid v [119, 141, 225, 127, 293, 175, 229] := fromSat (pcl s 0 2 3 4 6 (h 0 2 3 4 6 (by decide) (by decide) (by decide) (by decide)))
  have cl1014 : Valid v [294, 24, 80] := fromSat (xcl1 (s 0 3 4) (s 2 3 7))
  have cl1017 : Valid v [119, 151, 233, 127, 295, 183, 237] := fromSat (pcl s 0 2 3 4 7 (h 0 2 3 4 7 (by decide) (by decide) (by decide) (by decide)))
  have cl1024 : Valid v [298, 26, 80] := fromSat (xcl1 (s 0 3 5) (s 2 3 7))
  have cl1027 : Valid v [131, 151, 245, 137, 299, 201, 249] := fromSat (pcl s 0 2 3 5 7 (h 0 2 3 5 7 (by decide) (by decide) (by decide) (by decide)))
  have cl1029 : Valid v [300, 28, 80] := fromSat (xcl1 (s 0 3 6) (s 2 3 7))
  have cl1032 : Valid v [141, 151, 251, 147, 301, 211, 255] := fromSat (pcl s 0 2 3 6 7 (h 0 2 3 6 7 (by decide) (by decide) (by decide) (by decide)))
  have cl1034 : Valid v [302, 32, 84] := fromSat (xcl1 (s 0 4 5) (s 2 4 6))
  have cl1037 : Valid v [159, 169, 261, 167, 303, 193, 265] := fromSat (pcl s 0 2 4 5 6 (h 0 2 4 5 6 (by decide) (by decide) (by decide) (by decide)))
  have cl1039 : Valid v [304, 32, 86] := fromSat (xcl1 (s 0 4 5) (s 2 4 7))
  have cl1042 : Valid v [159, 177, 269, 167, 305, 201, 273] := fromSat (pcl s 0 2 4 5 7 (h 0 2 4 5 7 (by decide) (by decide) (by decide) (by decide)))
  have cl1044 : Valid v [306, 34, 86] := fromSat (xcl1 (s 0 4 6) (s 2 4 7))
  have cl1047 : Valid v [169, 177, 275, 175, 307, 211, 279] := fromSat (pcl s 0 2 4 6 7 (h 0 2 4 6 7 (by decide) (by decide) (by decide) (by decide)))
  have cl1049 : Valid v [308, 38, 90] := fromSat (xcl1 (s 0 5 6) (s 2 5 7))
  have cl1052 : Valid v [185, 195, 285, 193, 309, 211, 289] := fromSat (pcl s 0 2 5 6 7 (h 0 2 5 6 7 (by decide) (by decide) (by decide) (by decide)))
  have cl1053 : Valid v [310, 33, 97] := fromSat (xcl0 (s 0 4 5) (s 3 4 6))
  have cl1054 : Valid v [310, 32, 96] := fromSat (xcl1 (s 0 4 5) (s 3 4 6))
  have cl1057 : Valid v [217, 225, 261, 221, 311, 243, 265] := fromSat (pcl s 0 3 4 5 6 (h 0 3 4 5 6 (by decide) (by decide) (by decide) (by decide)))
  have cl1058 : Valid v [312, 33, 99] := fromSat (xcl0 (s 0 4 5) (s 3 4 7))
  have cl1059 : Valid v [312, 32, 98] := fromSat (xcl1 (s 0 4 5) (s 3 4 7))
  have cl1062 : Valid v [217, 233, 269, 221, 313, 249, 273] := fromSat (pcl s 0 3 4 5 7 (h 0 3 4 5 7 (by decide) (by decide) (by decide) (by decide)))
  have cl1069 : Valid v [316, 38, 102] := fromSat (xcl1 (s 0 5 6) (s 3 5 7))
  have cl1072 : Valid v [239, 245, 285, 243, 317, 255, 289] := fromSat (pcl s 0 3 5 6 7 (h 0 3 5 6 7 (by decide) (by decide) (by decide) (by decide)))
  have cl1074 : Valid v [318, 38, 108] := fromSat (xcl1 (s 0 5 6) (s 4 5 7))
  have cl1077 : Valid v [261, 269, 285, 265, 319, 279, 289] := fromSat (pcl s 0 4 5 6 7 (h 0 4 5 6 7 (by decide) (by decide) (by decide) (by decide)))
  have cl1078 : Valid v [320, 45, 47] := fromSat (xcl0 (s 1 2 3) (s 1 2 4))
  have cl1079 : Valid v [320, 44, 46] := fromSat (xcl1 (s 1 2 3) (s 1 2 4))
  have cl1082 : Valid v [322, 45, 49] := fromSat (xcl0 (s 1 2 3) (s 1 2 5))
  have cl1083 : Valid v [322, 44, 48] := fromSat (xcl1 (s 1 2 3) (s 1 2 5))
  have cl1086 : Valid v [324, 55, 57] := fromSat (xcl0 (s 1 3 4) (s 1 3 5))
  have cl1087 : Valid v [324, 54, 56] := fromSat (xcl1 (s 1 3 4) (s 1 3 5))
  have cl1088 : Valid v [325, 55, 56] := fromSat (xcl2 (s 1 3 4) (s 1 3 5))
  have cl1090 : Valid v [326, 55, 75] := fromSat (xcl0 (s 1 3 4) (s 2 3 4))
  have cl1091 : Valid v [326, 54, 74] := fromSat (xcl1 (s 1 3 4) (s 2 3 4))
  have cl1094 : Valid v [328, 55, 77] := fromSat (xcl0 (s 1 3 4) (s 2 3 5))
  have cl1095 : Valid v [328, 54, 76] := fromSat (xcl1 (s 1 3 4) (s 2 3 5))
  have cl1098 : Valid v [330, 63, 83] := fromSat (xcl0 (s 1 4 5) (s 2 4 5))
  have cl1099 : Valid v [330, 62, 82] := fromSat (xcl1 (s 1 4 5) (s 2 4 5))
  have cl1102 : Valid v [332, 63, 95] := fromSat (xcl0 (s 1 4 5) (s 3 4 5))
  have cl1103 : Valid v [332, 62, 94] := fromSat (xcl1 (s 1 4 5) (s 3 4 5))
  have cl1106 : Valid v [321, 323, 325, 327, 329, 331, 333] := fromSat (pcl s 1 2 3 4 5 (h 1 2 3 4 5 (by decide) (by decide) (by decide) (by decide)))
  have cl1107 : Valid v [334, 45, 51] := fromSat (xcl0 (s 1 2 3) (s 1 2 6))
  have cl1108 : Valid v [334, 44, 50] := fromSat (xcl1 (s 1 2 3) (s 1 2 6))
  have cl1111 : Valid v [336, 55, 59] := fromSat (xcl0 (s 1 3 4) (s 1 3 6))
  have cl1112 : Valid v [336, 54, 58] := fromSat (xcl1 (s 1 3 4) (s 1 3 6))
  have cl1113 : Valid v [337, 55, 58] := fromSat (xcl2 (s 1 3 4) (s 1 3 6))
  have cl1114 : Valid v [337, 54, 59] := fromSat (xcl3 (s 1 3 4) (s 1 3 6))
  have cl1115 : Valid v [338, 55, 79] := fromSat (xcl0 (s 1 3 4) (s 2 3 6))
  have cl1116 : Valid v [338, 54, 78] := fromSat (xcl1 (s 1 3 4) (s 2 3 6))
  have cl1119 : Valid v [340, 65, 85] := fromSat (xcl0 (s 1 4 6) (s 2 4 6))
  have cl1120 : Valid v [340, 64, 84] := fromSat (xcl1 (s 1 4 6) (s 2 4 6))
  have cl1123 : Valid v [342, 65, 97] := fromSat (xcl0 (s 1 4 6) (s 3 4 6))
  have cl1124 : Valid v [342, 64, 96] := fromSat (xcl1 (s 1 4 6) (s 3 4 6))
  have cl1127 : Valid v [321, 335, 337, 327, 339, 341, 343] := fromSat (pcl s 1 2 3 4 6 (h 1 2 3 4 6 (by decide) (by decide) (by decide) (by decide)))
  have cl1128 : Valid v [344, 45, 53] := fromSat (xcl0 (s 1 2 3) (s 1 2 7))
  have cl1129 : Valid v [344, 44, 52] := fromSat (xcl1 (s 1 2 3) (s 1 2 7))
  have cl1132 : Valid v [346, 55, 61] := fromSat (xcl0 (s 1 3 4) (s 1 3 7))
  have cl1133 : Valid v [346, 54, 60] := fromSat (xcl1 (s 1 3 4) (s 1 3 7))
  have cl1149 : Valid v [354, 57, 59] := fromSat (xcl0 (s 1 3 5) (s 1 3 6))
  have cl1150 : Valid v [354, 56, 58] := fromSat (xcl1 (s 1 3 5) (s 1 3 6))
  have cl1153 : Valid v [356, 57, 77] := fromSat (xcl0 (s 1 3 5) (s 2 3 5))
  have cl1154 : Valid v [356, 56, 76] := fromSat (xcl1 (s 1 3 5) (s 2 3 5))
  have cl1157 : Valid v [358, 57, 79] := fromSat (xcl0 (s 1 3 5) (s 2 3 6))
  have cl1158 : Valid v [358, 56, 78] := fromSat (xcl1 (s 1 3 5) (s 2 3 6))
  have cl1161 : Valid v [360, 69, 89] := fromSat (xcl0 (s 1 5 6) (s 2 5 6))
  have cl1162 : Valid v [360, 68, 88] := fromSat (xcl1 (s 1 5 6) (s 2 5 6))
  have cl1165 : Valid v [362, 69, 101] := fromSat (xcl0 (s 1 5 6) (s 3 5 6))
  have cl1166 : Valid v [362, 68, 100] := fromSat (xcl1 (s 1 5 6) (s 3 5 6))
  have cl1169 : Valid v [323, 335, 355, 357, 359, 361, 363] := fromSat (pcl s 1 2 3 5 6 (h 1 2 3 5 6 (by decide) (by decide) (by decide) (by decide)))
  have cl1171 : Valid v [364, 56, 60] := fromSat (xcl1 (s 1 3 5) (s 1 3 7))
  have cl1175 : Valid v [366, 56, 80] := fromSat (xcl1 (s 1 3 5) (s 2 3 7))
  have cl1179 : Valid v [368, 70, 90] := fromSat (xcl1 (s 1 5 7) (s 2 5 7))
  have cl1183 : Valid v [370, 70, 102] := fromSat (xcl1 (s 1 5 7) (s 3 5 7))
  have cl1186 : Valid v [323, 345, 365, 357, 367, 369, 371] := fromSat (pcl s 1 2 3 5 7 (h 1 2 3 5 7 (by decide) (by decide) (by decide) (by decide)))
  have cl1204 : Valid v [380, 72, 104] := fromSat (xcl1 (s 1 6 7) (s 3 6 7))
  have cl1208 : Valid v [382, 47, 49] := fromSat (xcl0 (s 1 2 4) (s 1 2 5))
  have cl1209 : Valid v [382, 46, 48] := fromSat (xcl1 (s 1 2 4) (s 1 2 5))
  have cl1212 : Valid v [384, 47, 51] := fromSat (xcl0 (s 1 2 4) (s 1 2 6))
  have cl1213 : Valid v [384, 46, 50] := fromSat (xcl1 (s 1 2 4) (s 1 2 6))
  have cl1216 : Valid v [386, 63, 65] := fromSat (xcl0 (s 1 4 5) (s 1 4 6))
  have cl1217 : Valid v [386, 62, 64] := fromSat (xcl1 (s 1 4 5) (s 1 4 6))
  have cl1221 : Valid v [388, 62, 84] := fromSat (xcl1 (s 1 4 5) (s 2 4 6))
  have cl1224 : Valid v [390, 69, 107] := fromSat (xcl0 (s 1 5 6) (s 4 5 6))
  have cl1225 : Valid v [390, 68, 106] := fromSat (xcl1 (s 1 5 6) (s 4 5 6))
  have cl1228 : Valid v [383, 385, 387, 331, 389, 361, 391] := fromSat (pcl s 1 2 4 5 6 (h 1 2 4 5 6 (by decide) (by decide) (by decide) (by decide)))
  have cl1229 : Valid v [392, 47, 53] := fromSat (xcl0 (s 1 2 4) (s 1 2 7))
  have cl1234 : Valid v [394, 62, 66] := fromSat (xcl1 (s 1 4 5) (s 1 4 7))
  have cl1238 : Valid v [396, 62, 86] := fromSat (xcl1 (s 1 4 5) (s 2 4 7))
  have cl1242 : Valid v [398, 70, 108] := fromSat (xcl1 (s 1 5 7) (s 4 5 7))
  have cl1245 : Valid v [383, 393, 395, 331, 397, 369, 399] := fromSat (pcl s 1 2 4 5 7 (h 1 2 4 5 7 (by decide) (by decide) (by decide) (by decide)))
  have cl1247 : Valid v [400, 64, 66] := fromSat (xcl1 (s 1 4 6) (s 1 4 7))
  have cl1255 : Valid v [404, 72, 110] := fromSat (xcl1 (s 1 6 7) (s 4 6 7))
  have cl1268 : Valid v [410, 68, 70] := fromSat (xcl1 (s 1 5 6) (s 1 5 7))
  have cl1276 : Valid v [414, 72, 112] := fromSat (xcl1 (s 1 6 7) (s 5 6 7))
  have cl1280 : Valid v [416, 63, 97] := fromSat (xcl0 (s 1 4 5) (s 3 4 6))
  have cl1281 : Valid v [416, 62, 96] := fromSat (xcl1 (s 1 4 5) (s 3 4 6))
  have cl1284 : Valid v [325, 337, 387, 333, 417, 363, 391] := fromSat (pcl s 1 3 4 5 6 (h 1 3 4 5 6 (by decide) (by decide) (by decide) (by decide)))
  have cl1286 : Valid v [418, 62, 98] := fromSat (xcl1 (s 1 4 5) (s 3 4 7))
  have cl1289 : Valid v [325, 347, 395, 333, 419, 371, 399] := fromSat (pcl s 1 3 4 5 7 (h 1 3 4 5 7 (by decide) (by decide) (by decide) (by decide)))
  have cl1291 : Valid v [420, 64, 98] := fromSat (xcl1 (s 1 4 6) (s 3 4 7))
  have cl1294 : Valid v [337, 347, 401, 343, 421, 381, 405] := fromSat (pcl s 1 3 4 6 7 (h 1 3 4 6 7 (by decide) (by decide) (by decide) (by decide)))
  have cl1296 : Valid v [422, 68, 102] := fromSat (xcl1 (s 1 5 6) (s 3 5 7))
  have cl1299 : Valid v [355, 365, 411, 363, 423, 381, 415] := fromSat (pcl s 1 3 5 6 7 (h 1 3 5 6 7 (by decide) (by decide) (by decide) (by decide)))
  have cl1301 : Valid v [424, 68, 108] := fromSat (xcl1 (s 1 5 6) (s 4 5 7))
  have cl1304 : Valid v [387, 395, 411, 391, 425, 405, 415] := fromSat (pcl s 1 4 5 6 7 (h 1 4 5 6 7 (by decide) (by decide) (by decide) (by decide)))
  have cl1305 : Valid v [426, 75, 77] := fromSat (xcl0 (s 2 3 4) (s 2 3 5))
  have cl1306 : Valid v [426, 74, 76] := fromSat (xcl1 (s 2 3 4) (s 2 3 5))
  have cl1309 : Valid v [428, 75, 79] := fromSat (xcl0 (s 2 3 4) (s 2 3 6))
  have cl1310 : Valid v [428, 74, 78] := fromSat (xcl1 (s 2 3 4) (s 2 3 6))
  have cl1313 : Valid v [430, 83, 85] := fromSat (xcl0 (s 2 4 5) (s 2 4 6))
  have cl1314 : Valid v [430, 82, 84] := fromSat (xcl1 (s 2 4 5) (s 2 4 6))
  have cl1317 : Valid v [432, 83, 95] := fromSat (xcl0 (s 2 4 5) (s 3 4 5))
  have cl1318 : Valid v [432, 82, 94] := fromSat (xcl1 (s 2 4 5) (s 3 4 5))
  have cl1321 : Valid v [434, 83, 97] := fromSat (xcl0 (s 2 4 5) (s 3 4 6))
  have cl1322 : Valid v [434, 82, 96] := fromSat (xcl1 (s 2 4 5) (s 3 4 6))
  have cl1325 : Valid v [436, 89, 101] := fromSat (xcl0 (s 2 5 6) (s 3 5 6))
  have cl1326 : Valid v [436, 88, 100] := fromSat (xcl1 (s 2 5 6) (s 3 5 6))
  have cl1329 : Valid v [438, 89, 107] := fromSat (xcl0 (s 2 5 6) (s 4 5 6))
  have cl1330 : Valid v [438, 88, 106] := fromSat (xcl1 (s 2 5 6) (s 4 5 6))
  have cl1331 : Valid v [439, 89, 106] := fromSat (xcl2 (s 2 5 6) (s 4 5 6))
  have cl1333 : Valid v [427, 429, 431, 433, 435, 437, 439] := fromSat (pcl s 2 3 4 5 6 (h 2 3 4 5 6 (by decide) (by decide) (by decide) (by decide)))
  have cl1334 : Valid v [440, 75, 81] := fromSat (xcl0 (s 2 3 4) (s 2 3 7))
  have cl1335 : Valid v [440, 74, 80] := fromSat (xcl1 (s 2 3 4) (s 2 3 7))
  have cl1338 : Valid v [442, 83, 87] := fromSat (xcl0 (s 2 4 5) (s 2 4 7))
  have cl1339 : Valid v [442, 82, 86] := fromSat (xcl1 (s 2 4 5) (s 2 4 7))
  have cl1342 : Valid v [444, 83, 99] := fromSat (xcl0 (s 2 4 5) (s 3 4 7))
  have cl1343 : Valid v [444, 82, 98] := fromSat (xcl1 (s 2 4 5) (s 3 4 7))
  have cl1347 : Valid v [446, 90, 102] := fromSat (xcl1 (s 2 5 7) (s 3 5 7))
  have cl1351 : Valid v [448, 90, 108] := fromSat (xcl1 (s 2 5 7) (s 4 5 7))
  have cl1354 : Valid v [427, 441, 443, 433, 445, 447, 449] := fromSat (pcl s 2 3 4 5 7 (h 2 3 4 5 7 (by decide) (by decide) (by decide) (by decide)))
  have cl1368 : Valid v [456, 92, 104] := fromSat (xcl1 (s 2 6 7) (s 3 6 7))
  have cl1371 : Valid v [458, 93, 111] := fromSat (xcl0 (s 2 6 7) (s 4 6 7))
  have cl1372 : Valid v [458, 92, 110] := fromSat (xcl1 (s 2 6 7) (s 4 6 7))
  have cl1376 : Valid v [460, 77, 79] := fromSat (xcl0 (s 2 3 5) (s 2 3 6))
  have cl1377 : Valid v [460, 76, 78] := fromSat (xcl1 (s 2 3 5) (s 2 3 6))
  have cl1380 : Valid v [462, 77, 81] := fromSat (xcl0 (s 2 3 5) (s 2 3 7))
  have cl1381 : Valid v [462, 76, 80] := fromSat (xcl1 (s 2 3 5) (s 2 3 7))
  have cl1384 : Valid v [464, 89, 91] := fromSat (xcl0 (s 2 5 6) (s 2 5 7))
  have cl1385 : Valid v [464, 88, 90] := fromSat (xcl1 (s 2 5 6) (s 2 5 7))
  have cl1389 : Valid v [466, 88, 102] := fromSat (xcl1 (s 2 5 6) (s 3 5 7))
  have cl1392 : Valid v [468, 93, 113] := fromSat (xcl0 (s 2 6 7) (s 5 6 7))
  have cl1393 : Valid v [468, 92, 112] := fromSat (xcl1 (s 2 6 7) (s 5 6 7))
  have cl1396 : Valid v [461, 463, 465, 437, 467, 457, 469] := fromSat (pcl s 2 3 5 6 7 (h 2 3 5 6 7 (by decide) (by decide) (by decide) (by decide)))
  have cl1397 : Valid v [470, 89, 109] := fromSat (xcl0 (s 2 5 6) (s 4 5 7))
  have cl1398 : Valid v [470, 88, 108] := fromSat (xcl1 (s 2 5 6) (s 4 5 7))
  have cl1401 : Valid v [431, 443, 465, 439, 471, 459, 469] := fromSat (pcl s 2 4 5 6 7 (h 2 4 5 6 7 (by decide) (by decide) (by decide) (by decide)))
  have cl1402 : Valid v [472, 95, 97] := fromSat (xcl0 (s 3 4 5) (s 3 4 6))
  have cl1403 : Valid v [472, 94, 96] := fromSat (xcl1 (s 3 4 5) (s 3 4 6))
  have cl1406 : Valid v [474, 95, 99] := fromSat (xcl0 (s 3 4 5) (s 3 4 7))
  have cl1407 : Valid v [474, 94, 98] := fromSat (xcl1 (s 3 4 5) (s 3 4 7))
  have cl1410 : Valid v [476, 101, 103] := fromSat (xcl0 (s 3 5 6) (s 3 5 7))
  have cl1411 : Valid v [476, 100, 102] := fromSat (xcl1 (s 3 5 6) (s 3 5 7))
  have cl1414 : Valid v [478, 101, 107] := fromSat (xcl0 (s 3 5 6) (s 4 5 6))
  have cl1415 : Valid v [478, 100, 106] := fromSat (xcl1 (s 3 5 6) (s 4 5 6))
  have cl1416 : Valid v [479, 101, 106] := fromSat (xcl2 (s 3 5 6) (s 4 5 6))
  have cl1417 : Valid v [479, 100, 107] := fromSat (xcl3 (s 3 5 6) (s 4 5 6))
  have cl1418 : Valid v [480, 101, 109] := fromSat (xcl0 (s 3 5 6) (s 4 5 7))
  have cl1419 : Valid v [480, 100, 108] := fromSat (xcl1 (s 3 5 6) (s 4 5 7))
  have cl1420 : Valid v [481, 101, 108] := fromSat (xcl2 (s 3 5 6) (s 4 5 7))
  have cl1421 : Valid v [481, 100, 109] := fromSat (xcl3 (s 3 5 6) (s 4 5 7))
  have cl1422 : Valid v [482, 105, 111] := fromSat (xcl0 (s 3 6 7) (s 4 6 7))
  have cl1423 : Valid v [482, 104, 110] := fromSat (xcl1 (s 3 6 7) (s 4 6 7))
  have cl1424 : Valid v [483, 105, 110] := fromSat (xcl2 (s 3 6 7) (s 4 6 7))
  have cl1425 : Valid v [483, 104, 111] := fromSat (xcl3 (s 3 6 7) (s 4 6 7))
  have cl1426 : Valid v [484, 105, 113] := fromSat (xcl0 (s 3 6 7) (s 5 6 7))
  have cl1427 : Valid v [484, 104, 112] := fromSat (xcl1 (s 3 6 7) (s 5 6 7))
  have cl1428 : Valid v [485, 105, 112] := fromSat (xcl2 (s 3 6 7) (s 5 6 7))
  have cl1429 : Valid v [485, 104, 113] := fromSat (xcl3 (s 3 6 7) (s 5 6 7))
  have cl1430 : Valid v [473, 475, 477, 479, 481, 483, 485] := fromSat (pcl s 3 4 5 6 7 (h 3 4 5 6 7 (by decide) (by decide) (by decide) (by decide)))
  have cl1436 : Valid v [113, 478] := R [113, 478]
    (K cl629 (K cl630 (K cl1415 (ValidList.nil (h := v))))) (by decide)
  have cl1439 : Valid v [63, 321, 323, 83, 327, 325, 329, 95] := R [63, 321, 323, 83, 327, 325, 329, 95]
    (K cl1098 (K cl1102 (K cl1106 (ValidList.nil (h := v))))) (by decide)
  have cl1441 : Valid v [68, 8, 10, 112] := R [68, 8, 10, 112]
    (K cl983 (K cl433 (K cl434 (K cl100 (K cl105 (K cl106 (K cl114 (K cl791 (K cl995 (K cl987 (K cl991 (K cl829 (K cl999 (K cl1002 (ValidList.nil (h := v)))))))))))))))) (by decide)
  have cl1443 : Valid v [33, 63, 117, 129, 161, 159, 163, 83] := R [33, 63, 117, 129, 161, 159, 163, 83]
    (K cl735 (K cl739 (K cl743 (ValidList.nil (h := v))))) (by decide)
  have cl1444 : Valid v [42, 269, 285, 319, 265, 261, 110, 112] := R [42, 269, 285, 319, 265, 261, 110, 112]
    (K cl978 (K cl999 (K cl1077 (ValidList.nil (h := v))))) (by decide)
  have cl1445 : Valid v [32, 108, 106, 110, 112] := R [32, 108, 106, 110, 112]
    (K cl249 (K cl250 (K cl257 (K cl258 (K cl940 (K cl948 (K cl1074 (K cl991 (K cl957 (K cl1444 (K cl266 (ValidList.nil (h := v))))))))))))) (by decide)
  have cl1446 : Valid v [44, 48, 83, 63, 327, 325, 329, 95] := R [44, 48, 83, 63, 327, 325, 329, 95]
    (K cl600 (K cl1083 (K cl1079 (K cl1439 (ValidList.nil (h := v)))))) (by decide)
  have cl1447 : Valid v [159, 2, 163, 83, 63, 33] := R [159, 2, 163, 83, 63, 33]
    (K cl570 (K cl636 (K cl580 (K cl600 (K cl728 (K cl726 (K cl19 (K cl661 (K cl1443 (ValidList.nil (h := v))))))))))) (by decide)
  have cl1448 : Valid v [163, 83, 63, 33, 327, 325, 329, 95] := R [163, 83, 63, 33, 327, 325, 329, 95]
    (K cl580 (K cl734 (K cl1446 (K cl561 (K cl1447 (K cl18 (K cl724 (ValidList.nil (h := v))))))))) (by decide)
  have cl1449 : Valid v [86, 149, 117, 46, 16, 36] := R [86, 149, 117, 46, 16, 36]
    (K cl171 (K cl762 (K cl728 (K cl329 (K cl330 (K cl774 (K cl766 (K cl770 (K cl777 (ValidList.nil (h := v))))))))))) (by decide)
  have cl1450 : Valid v [83, 63, 36, 327, 325, 329, 95, 108, 106, 110, 112] := R [83, 63, 36, 327, 325, 329, 95, 108, 106, 110, 112]
    (K cl570 (K cl91 (K cl1445 (K cl580 (K cl600 (K cl1448 (K cl732 (K cl563 (K cl603 (K cl604 (K cl636 (K cl703 (K cl1398 (K cl514 (K cl1330 (K cl1385 (K cl1393 (K cl1372 (K cl1449 (K cl505 (K cl1338 (K cl1313 (K cl1401 (ValidList.nil (h := v))))))))))))))))))))))))) (by decide)
  have cl1451 : Valid v [82, 108, 106, 110, 112] := R [82, 108, 106, 110, 112]
    (K cl489 (K cl497 (K cl490 (K cl498 (K cl1314 (K cl506 (K cl1339 (K cl1398 (K cl1330 (K cl1385 (K cl1393 (K cl1372 (K cl1401 (ValidList.nil (h := v))))))))))))))) (by decide)
  have cl1452 : Valid v [62, 108, 106, 110, 112] := R [62, 108, 106, 110, 112]
    (K cl409 (K cl410 (K cl417 (K cl418 (K cl426 (K cl1217 (K cl1225 (K cl1301 (K cl1234 (K cl1268 (K cl1276 (K cl1255 (K cl1304 (ValidList.nil (h := v))))))))))))))) (by decide)
  have cl1454 : Valid v [478, 480, 482, 484] := R [478, 480, 482, 484]
    (K cl1436 (K cl1427 (K cl611 (K cl621 (K cl1422 (K cl546 (K cl538 (K cl389 (K cl469 (K cl1414 (K cl1418 (K cl373 (K cl453 (K cl521 (K cl1095 (K cl1087 (K cl1091 (K cl1445 (K cl1451 (K cl580 (K cl1452 (K cl1450 (K cl1448 (K cl170 (K cl732 (K cl505 (K cl1338 (K cl603 (K cl604 (K cl1313 (K cl1398 (K cl514 (K cl1330 (K cl1385 (K cl1393 (K cl1372 (K cl1401 (ValidList.nil (h := v))))))))))))))))))))))))))))))))))))))) (by decide)
  have cl1455 : Valid v [106, 37, 479, 480, 484] := R [106, 37, 479, 480, 484]
    (K cl1416 (K cl1419 (K cl593 (K cl627 (K cl553 (K cl555 (K cl264 (K cl249 (K cl250 (K cl521 (K cl854 (K cl1426 (K cl272 (K cl544 (K cl940 (K cl948 (K cl901 (K cl1054 (K cl547 (K cl242 (K cl218 (K cl234 (K cl862 (K cl845 (K cl1057 (ValidList.nil (h := v))))))))))))))))))))))))))) (by decide)
  have cl1456 : Valid v [37, 479, 484, 480] := R [37, 479, 484, 480]
    (K cl1455 (K cl592 (K cl1417 (K cl257 (K cl1418 (ValidList.nil (h := v))))))) (by decide)
  have cl1457 : Valid v [107, 479, 480, 484] := R [107, 479, 480, 484]
    (K cl626 (K cl630 (K cl1417 (K cl1427 (K cl551 (K cl1418 (K cl530 (ValidList.nil (h := v))))))))) (by decide)
  have cl1458 : Valid v [29, 311, 243, 265, 261, 221, 96, 100] := R [29, 311, 243, 265, 261, 221, 96, 100]
    (K cl209 (K cl225 (K cl862 (K cl845 (K cl1057 (ValidList.nil (h := v))))))) (by decide)
  have cl1460 : Valid v [16, 193, 303, 265, 261, 167, 34, 82] := R [16, 193, 303, 265, 261, 167, 34, 82]
    (K cl153 (K cl163 (K cl724 (K cl745 (K cl1037 (ValidList.nil (h := v))))))) (by decide)
  have cl1461 : Valid v [54, 336, 64] := R [54, 336, 64]
    (K cl1112 (K cl371 (ValidList.nil (h := v)))) (by decide)
  have cl1462 : Valid v [336, 28, 104, 64] := R [336, 28, 104, 64]
    (K cl242 (K cl927 (K cl241 (K cl919 (K cl1461 (K cl566 (K cl1111 (K cl59 (K cl67 (K cl694 (K cl401 (K cl402 (K cl859 (K cl876 (K cl923 (K cl829 (K cl930 (ValidList.nil (h := v))))))))))))))))))) (by decide)
  have cl1463 : Valid v [55, 324, 337, 68] := R [55, 324, 337, 68]
    (K cl1086 (K cl1113 (K cl387 (ValidList.nil (h := v))))) (by decide)
  have cl1464 : Valid v [479, 480, 484] := R [479, 480, 484]
    (K cl1456 (K cl1457 (K cl1416 (K cl1419 (K cl261 (K cl613 (K cl627 (K cl553 (K cl249 (K cl250 (K cl409 (K cl410 (K cl521 (K cl1103 (K cl854 (K cl1426 (K cl940 (K cl948 (K cl901 (K cl1217 (K cl1225 (K cl1166 (K cl1281 (K cl1054 (K cl1458 (K cl1462 (K cl1284 (K cl1463 (K cl1087 (K cl363 (ValidList.nil (h := v)))))))))))))))))))))))))))))))) (by decide)
  have cl1465 : Valid v [480, 482, 484] := R [480, 482, 484]
    (K cl1454 (K cl1464 (ValidList.nil (h := v)))) (by decide)
  have cl1466 : Valid v [54, 324, 62] := R [54, 324, 62]
    (K cl1087 (K cl363 (ValidList.nil (h := v)))) (by decide)
  have cl1467 : Valid v [324, 68, 62, 100] := R [324, 68, 62, 100]
    (K cl1466 (K cl566 (K cl1086 (K cl49 (K cl50 (K cl673 (K cl387 (K cl97 (K cl98 (K cl842 (K cl225 (K cl893 (K cl897 (K cl859 (K cl901 (K cl791 (K cl904 (ValidList.nil (h := v))))))))))))))))))) (by decide)
  have cl1468 : Valid v [105, 100, 484] := R [105, 100, 484]
    (K cl1426 (K cl546 (ValidList.nil (h := v)))) (by decide)
  have cl1469 : Valid v [223, 12, 10, 209, 253, 145, 255, 251] := R [223, 12, 10, 209, 253, 145, 255, 251]
    (K cl860 (K cl930 (K cl876 (ValidList.nil (h := v))))) (by decide)
  have cl1470 : Valid v [2, 189, 187, 185, 8, 10, 191, 193] := R [2, 189, 187, 185, 8, 10, 191, 193]
    (K cl682 (K cl661 (K cl798 (ValidList.nil (h := v))))) (by decide)
  have cl1471 : Valid v [48, 185, 18, 357, 8, 10, 359, 355, 361, 191, 363, 68, 193] := R [48, 185, 18, 357, 8, 10, 359, 355, 361, 191, 363, 68, 193]
    (K cl339 (K cl783 (K cl787 (K cl1470 (K cl561 (K cl1083 (K cl1108 (K cl1169 (ValidList.nil (h := v)))))))))) (by decide)
  have cl1472 : Valid v [49, 203, 20, 331, 82, 12, 10, 369, 211, 209, 397, 389, 361, 399, 395, 391, 387] := R [49, 203, 20, 331, 82, 12, 10, 369, 211, 209, 397, 389, 361, 399, 395, 391, 387]
    (K cl563 (K cl313 (K cl1208 (K cl682 (K cl703 (K cl1228 (K cl1245 (K cl1212 (K cl1229 (K cl821 (K cl825 (K cl836 (ValidList.nil (h := v)))))))))))))) (by decide)
  have cl1473 : Valid v [82, 357, 303, 8, 12, 10, 369, 211, 209, 183, 397, 295, 359, 293, 355, 127, 233, 225, 24, 237, 389, 361, 191, 399, 395, 363, 391, 387, 68, 62, 175, 229, 193, 265, 34] := R [82, 357, 303, 8, 12, 10, 369, 211, 209, 183, 397, 295, 359, 293, 355, 127, 233, 225, 24, 237, 389, 361, 191, 399, 395, 363, 391, 387, 68, 62, 175, 229, 193, 265, 34]
    (K cl76 (K cl940 (K cl1099 (K cl740 (K cl1460 (K cl123 (K cl639 (K cl1012 (K cl1017 (K cl685 (K cl706 (K cl817 (K cl1472 (K cl20 (K cl1471 (K cl779 (ValidList.nil (h := v)))))))))))))))))) (by decide)
  have cl1474 : Valid v [357, 303, 8, 12, 10, 369, 211, 209, 183, 397, 295, 359, 293, 355, 127, 233, 225, 24, 237, 389, 361, 191, 399, 395, 363, 391, 387, 68, 62, 175, 229, 193, 265, 34] := R [357, 303, 8, 12, 10, 369, 211, 209, 183, 397, 295, 359, 293, 355, 127, 233, 225, 24, 237, 389, 361, 191, 399, 395, 363, 391, 387, 68, 62, 175, 229, 193, 265, 34]
    (K cl76 (K cl1473 (K cl158 (K cl160 (K cl320 (K cl163 (K cl779 (K cl1471 (ValidList.nil (h := v)))))))))) (by decide)
  have cl1475 : Valid v [14, 293, 127, 225, 74, 28, 175, 229] := R [14, 293, 127, 225, 74, 28, 175, 229]
    (K cl121 (K cl640 (K cl139 (K cl1012 (K cl686 (ValidList.nil (h := v))))))) (by decide)
  have cl1476 : Valid v [8, 12, 10, 357, 369, 211, 209, 183, 397, 295, 359, 293, 355, 127, 233, 225, 24, 237, 361, 191, 399, 395, 363, 391, 387, 68, 62, 229, 193, 265, 84, 34] := R [8, 12, 10, 357, 369, 211, 209, 183, 397, 295, 359, 293, 355, 127, 233, 225, 24, 237, 361, 191, 399, 395, 363, 391, 387, 68, 62, 229, 193, 265, 84, 34]
    (K cl1221 (K cl757 (K cl76 (K cl1474 (K cl1034 (ValidList.nil (h := v))))))) (by decide)
  have cl1477 : Valid v [16, 7, 357, 359, 355, 361, 363, 64, 62] := R [16, 7, 357, 359, 355, 361, 363, 64, 62]
    (K cl16 (K cl11 (K cl315 (K cl323 (K cl561 (K cl1083 (K cl1108 (K cl1169 (ValidList.nil (h := v)))))))))) (by decide)
  have cl1478 : Valid v [10, 357, 15, 369, 211, 209, 183, 397, 295, 359, 293, 355, 127, 233, 225, 24, 237, 42, 361, 191, 399, 395, 363, 391, 68, 64, 62, 229, 193, 265, 84, 34] := R [10, 357, 15, 369, 211, 209, 183, 397, 295, 359, 293, 355, 127, 233, 225, 24, 237, 42, 361, 191, 399, 395, 363, 391, 68, 64, 62, 229, 193, 265, 84, 34]
    (K cl1221 (K cl1217 (K cl757 (K cl115 (K cl1476 (K cl73 (K cl1477 (K cl580 (K cl639 (K cl1099 (K cl1012 (K cl1017 (K cl685 (K cl706 (K cl817 (K cl1472 (K cl339 (K cl17 (K cl561 (K cl1083 (K cl1108 (K cl1169 (ValidList.nil (h := v)))))))))))))))))))))))) (by decide)
  have cl1479 : Valid v [28, 417, 361, 191, 325, 399, 395, 363, 391, 70, 68, 64, 62, 229, 193, 265, 84, 34, 98, 102, 104] := R [28, 417, 361, 191, 325, 399, 395, 363, 391, 70, 68, 64, 62, 229, 193, 265, 84, 34, 98, 102, 104]
    (K cl753 (K cl1217 (K cl757 (K cl241 (K cl1462 (K cl242 (K cl220 (K cl1284 (K cl888 (K cl1103 (K cl366 (K cl368 (K cl586 (K cl616 (K cl371 (K cl863 (K cl880 (K cl652 (K cl867 (K cl656 (K cl451 (K cl457 (K cl458 (K cl1150 (K cl402 (K cl482 (K cl1009 (K cl1158 (K cl1014 (K cl476 (K cl1238 (K cl774 (K cl829 (K cl833 (K cl1179 (K cl1475 (K cl577 (K cl1154 (K cl1478 (K cl57 (K cl81 (K cl858 (K cl837 (K cl874 (ValidList.nil (h := v)))))))))))))))))))))))))))))))))))))))))))))) (by decide)
  have cl1480 : Valid v [62, 84, 34, 98, 96, 88, 38, 104, 108, 100, 106] := R [62, 84, 34, 98, 96, 88, 38, 104, 108, 100, 106]
    (K cl871 (K cl795 (K cl948 (K cl547 (K cl409 (K cl410 (K cl417 (K cl418 (K cl1217 (K cl1225 (K cl1166 (K cl1234 (K cl1242 (K cl1467 (K cl791 (K cl1162 (K cl1281 (K cl1479 (K cl209 (K cl586 (K cl1103 (K cl1284 (K cl1461 (K cl1111 (K cl566 (K cl58 (ValidList.nil (h := v)))))))))))))))))))))))))))) (by decide)
  have cl1481 : Valid v [17, 369, 15, 211, 183, 367, 295, 359, 293, 365, 355, 127, 233, 225, 5, 237, 371, 12, 209, 10, 363, 361, 63, 175, 229] := R [17, 369, 15, 211, 183, 367, 295, 359, 293, 365, 355, 127, 233, 225, 5, 237, 371, 12, 209, 10, 363, 361, 63, 175, 229]
    (K cl567 (K cl577 (K cl1154 (K cl570 (K cl580 (K cl639 (K cl15 (K cl316 (K cl1012 (K cl1017 (K cl1 (K cl682 (K cl703 (K cl685 (K cl706 (K cl1082 (K cl817 (K cl1169 (K cl1186 (K cl1107 (K cl1128 (K cl821 (K cl825 (K cl836 (ValidList.nil (h := v)))))))))))))))))))))))))) (by decide)
  have cl1482 : Valid v [33, 169, 16, 329, 325, 327, 95, 10, 173, 64, 63, 175] := R [33, 169, 16, 329, 325, 327, 95, 10, 173, 64, 63, 175]
    (K cl570 (K cl154 (K cl600 (K cl1448 (K cl728 (K cl323 (K cl732 (K cl749 (K cl563 (K cl682 (K cl636 (K cl760 (ValidList.nil (h := v)))))))))))))) (by decide)
  have cl1483 : Valid v [58, 363, 361, 191, 64, 68, 63, 229, 193, 84, 34, 98, 102, 104, 108] := R [58, 363, 361, 191, 64, 68, 63, 229, 193, 84, 34, 98, 102, 104, 108]
    (K cl570 (K cl83 (K cl753 (K cl757 (K cl60 (K cl401 (K cl402 (K cl241 (K cl1462 (K cl242 (K cl694 (K cl923 (K cl396 (K cl829 (K cl113 (K cl919 (K cl220 (K cl236 (K cl1113 (K cl927 (K cl1183 (K cl1469 (K cl888 (K cl965 (K cl44 (K cl362 (K cl859 (K cl863 (K cl880 (K cl616 (K cl567 (K cl1091 (K cl656 (K cl451 (K cl457 (K cl458 (K cl1087 (K cl1150 (K cl1171 (K cl482 (K cl1009 (K cl1158 (K cl1014 (K cl476 (K cl1175 (K cl774 (K cl833 (K cl1475 (K cl812 (K cl1179 (K cl577 (K cl1095 (K cl1154 (K cl1481 (K cl163 (K cl171 (K cl745 (K cl762 (K cl1482 (K cl155 (K cl80 (K cl957 (K cl1039 (K cl779 (K cl724 (K cl1471 (K cl1042 (K cl563 (K cl740 (K cl703 (K cl636 (K cl600 (K cl1449 (ValidList.nil (h := v))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))) (by decide)
  have cl1485 : Valid v [24, 94, 98, 102, 108] := R [24, 94, 98, 102, 108]
    (K cl201 (K cl202 (K cl217 (K cl218 (K cl880 (K cl234 (K cl846 (K cl957 (K cl854 (K cl1059 (K cl965 (K cl914 (K cl1062 (ValidList.nil (h := v))))))))))))))) (by decide)
  have cl1486 : Valid v [16, 86, 201, 117, 149, 18, 32, 22, 273, 36] := R [16, 86, 201, 117, 149, 18, 32, 22, 273, 36]
    (K cl1039 (K cl957 (K cl762 (K cl724 (K cl1449 (K cl1042 (K cl600 (K cl740 (ValidList.nil (h := v)))))))))) (by decide)
  have cl1487 : Valid v [82, 427, 429, 94, 437, 439, 84, 96] := R [82, 427, 429, 94, 437, 439, 84, 96]
    (K cl1318 (K cl1322 (K cl1314 (K cl1333 (ValidList.nil (h := v)))))) (by decide)
  have cl1488 : Valid v [2, 119, 123, 127, 121, 125, 4, 6] := R [2, 119, 123, 127, 121, 125, 4, 6]
    (K cl632 (K cl636 (K cl659 (ValidList.nil (h := v))))) (by decide)
  have cl1489 : Valid v [79, 337, 55, 64, 437, 439, 84, 96, 88] := R [79, 337, 55, 64, 437, 439, 84, 96, 88]
    (K cl606 (K cl1120 (K cl1124 (K cl598 (K cl1115 (K cl449 (K cl467 (K cl1090 (K cl1309 (K cl1305 (K cl1487 (K cl600 (K cl323 (K cl1079 (K cl1108 (K cl1127 (ValidList.nil (h := v)))))))))))))))))) (by decide)
  have cl1490 : Valid v [106, 479, 482, 484] := R [106, 479, 482, 484]
    (K cl1465 (K cl1416 (K cl1421 (K cl1468 (K cl547 (K cl1427 (K cl1423 (K cl595 (K cl625 (K cl542 (K cl544 (K cl594 (K cl624 (K cl795 (K cl1330 (K cl1326 (K cl871 (K cl1480 (K cl615 (K cl614 (K cl791 (K cl1162 (K cl1166 (K cl1483 (K cl369 (K cl1111 (K cl606 (K cl1489 (K cl298 (K cl596 (K cl597 (K cl442 (K cl1310 (K cl1306 (K cl1487 (ValidList.nil (h := v))))))))))))))))))))))))))))))))))))) (by decide)
  have cl1491 : Valid v [35, 88, 84, 127, 291, 217, 24, 107] := R [35, 88, 84, 127, 291, 217, 24, 107]
    (K cl622 (K cl592 (K cl740 (K cl626 (K cl854 (K cl256 (K cl162 (K cl178 (K cl123 (K cl639 (K cl664 (K cl1007 (ValidList.nil (h := v)))))))))))))) (by decide)
  have cl1492 : Valid v [19, 127, 291, 217, 76, 167, 221, 82] := R [19, 127, 291, 217, 76, 167, 221, 82]
    (K cl129 (K cl153 (K cl664 (K cl639 (K cl1007 (ValidList.nil (h := v))))))) (by decide)
  have cl1493 : Valid v [88, 84, 18, 127, 291, 217, 24, 110, 107] := R [88, 84, 18, 127, 291, 217, 24, 110, 107]
    (K cl506 (K cl630 (K cl513 (K cl1491 (K cl266 (K cl999 (K cl833 (K cl177 (K cl178 (K cl185 (K cl186 (K cl779 (K cl800 (K cl795 (K cl1049 (K cl991 (K cl1052 (ValidList.nil (h := v))))))))))))))))))) (by decide)
  have cl1494 : Valid v [84, 2, 18, 127, 291, 217, 24, 110, 109, 107] := R [84, 2, 18, 127, 291, 217, 24, 110, 109, 107]
    (K cl19 (K cl661 (K cl630 (K cl622 (K cl505 (K cl506 (K cl1314 (K cl1339 (K cl1393 (K cl1372 (K cl1493 (K cl603 (K cl1397 (K cl1329 (K cl783 (K cl1401 (K cl1384 (K cl185 (K cl186 (K cl345 (K cl346 (K cl35 (K cl800 (K cl812 (K cl804 (K cl808 (K cl703 (K cl815 (ValidList.nil (h := v)))))))))))))))))))))))))))))) (by decide)
  have cl1495 : Valid v [2, 18, 127, 291, 217, 24, 110, 109, 107] := R [2, 18, 127, 291, 217, 24, 110, 109, 107]
    (K cl622 (K cl592 (K cl740 (K cl612 (K cl736 (K cl19 (K cl661 (K cl1494 (K cl496 (K cl581 (K cl601 (K cl603 (K cl11 (K cl724 (K cl732 (K cl728 (K cl636 (K cl743 (ValidList.nil (h := v)))))))))))))))))))) (by decide)
  have cl1496 : Valid v [479, 482, 484] := R [479, 482, 484]
    (K cl1465 (K cl1490 (K cl592 (K cl612 (K cl622 (K cl626 (K cl630 (K cl1417 (K cl854 (K cl740 (K cl1099 (K cl1103 (K cl1427 (K cl589 (K cl619 (K cl1420 (K cl591 (K cl611 (K cl621 (K cl1422 (K cl538 (K cl213 (K cl373 (K cl453 (K cl846 (K cl1004 (K cl1466 (K cl1095 (K cl1091 (K cl656 (K cl1492 (K cl1495 (K cl561 (K cl562 (K cl563 (K cl1079 (K cl1083 (K cl1106 (ValidList.nil (h := v)))))))))))))))))))))))))))))))))))))))) (by decide)
  have cl1497 : Valid v [482, 484] := R [482, 484]
    (K cl1465 (K cl1496 (K cl1436 (K cl1427 (K cl546 (K cl1414 (K cl1420 (K cl553 (ValidList.nil (h := v)))))))))) (by decide)
  have cl1498 : Valid v [112, 106, 484] := R [112, 106, 484]
    (K cl1497 (K cl1427 (K cl554 (K cl1424 (ValidList.nil (h := v)))))) (by decide)
  have cl1499 : Valid v [94, 24, 108, 102] := R [94, 24, 108, 102]
    (K cl531 (K cl1485 (ValidList.nil (h := v)))) (by decide)
  have cl1500 : Valid v [96, 381, 405, 98, 54] := R [96, 381, 405, 98, 54]
    (K cl377 (K cl1133 (K cl378 (K cl370 (K cl1124 (K cl1461 (K cl1247 (K cl1291 (K cl1294 (ValidList.nil (h := v))))))))))) (by decide)
  have cl1501 : Valid v [98, 433, 177, 169, 83, 33, 221, 211, 279, 225, 217, 54, 24, 429, 427, 74, 110, 437, 439, 243, 265, 104] := R [98, 433, 177, 169, 83, 33, 221, 211, 279, 225, 217, 54, 24, 429, 427, 74, 110, 437, 439, 243, 265, 104]
    (K cl458 (K cl218 (K cl377 (K cl404 (K cl1255 (K cl1204 (K cl1500 (K cl1053 (K cl1321 (K cl1057 (K cl1333 (K cl939 (K cl1313 (K cl757 (K cl1044 (K cl970 (K cl1047 (ValidList.nil (h := v))))))))))))))))))) (by decide)
  have cl1502 : Valid v [221, 167, 22, 20, 18, 211, 279, 249, 273, 233, 225, 217, 95, 24, 447, 449, 441, 429, 427, 74, 110, 437, 439, 243, 265, 104] := R [221, 167, 22, 20, 18, 211, 279, 249, 273, 233, 225, 217, 95, 24, 447, 449, 441, 429, 427, 74, 110, 437, 439, 243, 265, 104]
    (K cl606 (K cl856 (K cl159 (K cl741 (K cl745 (K cl762 (K cl1317 (K cl1501 (K cl537 (K cl1058 (K cl1342 (K cl1053 (K cl1321 (K cl1062 (K cl1354 (K cl1057 (K cl1333 (K cl956 (K cl1338 (K cl939 (K cl1313 (K cl757 (K cl1044 (K cl970 (K cl1047 (ValidList.nil (h := v))))))))))))))))))))))))))) (by decide)
  have cl1505 : Valid v [59, 97, 119, 15, 84, 28, 125, 54, 127, 78] := R [59, 97, 119, 15, 84, 28, 125, 54, 127, 78]
    (K cl62 (K cl376 (K cl298 (K cl41 (K cl7 (K cl322 (K cl643 (K cl647 (K cl1488 (ValidList.nil (h := v))))))))))) (by decide)
  have cl1508 : Valid v [167, 59, 22, 20, 18, 249, 273, 233, 217, 28, 95, 24, 447, 449, 441, 427, 78, 74, 110, 437, 439, 193, 243, 265, 104, 106] := R [167, 59, 22, 20, 18, 249, 273, 233, 217, 28, 95, 24, 447, 449, 441, 427, 78, 74, 110, 437, 439, 193, 243, 265, 104, 106]
    (K cl606 (K cl369 (K cl482 (K cl242 (K cl833 (K cl978 (K cl863 (K cl652 (K cl656 (K cl1310 (K cl1502 (K cl853 (K cl249 (K cl742 (K cl940 (K cl489 (K cl1034 (K cl1460 (K cl123 (K cl639 (K cl1505 (ValidList.nil (h := v))))))))))))))))))))))) (by decide)
  have cl1509 : Valid v [82, 166, 18] := R [82, 166, 18]
    (K cl156 (K cl740 (ValidList.nil (h := v)))) (by decide)
  have cl1511 : Valid v [55, 427, 74, 78, 437, 439] := R [55, 427, 74, 78, 437, 439]
    (K cl1310 (K cl606 (K cl607 (K cl442 (K cl452 (K cl1487 (ValidList.nil (h := v)))))))) (by decide)
  have cl1512 : Valid v [82, 95, 110, 22, 28, 78, 18, 106, 59] := R [82, 95, 110, 22, 28, 78, 18, 106, 59]
    (K cl611 (K cl241 (K cl586 (K cl880 (K cl298 (K cl597 (K cl132 (K cl846 (K cl555 (K cl242 (K cl481 (K cl596 (K cl1335 (K cl1306 (K cl490 (K cl1451 (K cl498 (K cl1509 (K cl1330 (K cl178 (K cl177 (K cl629 (K cl552 (K cl280 (K cl1351 (K cl1347 (K cl948 (K cl901 (K cl795 (K cl1326 (K cl965 (K cl914 (K cl1508 (ValidList.nil (h := v))))))))))))))))))))))))))))))))))) (by decide)
  have cl1513 : Valid v [439, 193, 185, 431, 435, 433, 195, 42, 429, 427, 92, 18, 106, 104] := R [439, 193, 185, 431, 435, 433, 195, 42, 429, 427, 92, 18, 106, 104]
    (K cl833 (K cl1331 (K cl1333 (K cl178 (K cl515 (K cl1326 (K cl275 (K cl1049 (K cl550 (K cl991 (K cl1052 (K cl999 (ValidList.nil (h := v)))))))))))))) (by decide)
  have cl1514 : Valid v [89, 159, 83, 63, 110, 2, 92, 106] := R [89, 159, 83, 63, 110, 2, 92, 106]
    (K cl580 (K cl555 (K cl518 (K cl603 (K cl1445 (K cl732 (K cl1447 (ValidList.nil (h := v))))))))) (by decide)
  have cl1515 : Valid v [95, 110, 22, 28, 78, 18, 106, 59] := R [95, 110, 22, 28, 78, 18, 106, 59]
    (K cl800 (K cl611 (K cl242 (K cl298 (K cl596 (K cl1310 (K cl597 (K cl1306 (K cl561 (K cl300 (K cl482 (K cl606 (K cl369 (K cl371 (K cl409 (K cl1512 (K cl580 (K cl600 (K cl1317 (K cl1321 (K cl724 (K cl321 (K cl1313 (K cl1514 (K cl1330 (K cl178 (K cl795 (K cl177 (K cl1513 (K cl779 (ValidList.nil (h := v)))))))))))))))))))))))))))))))) (by decide)
  have cl1516 : Valid v [94, 427, 74, 78, 106] := R [94, 427, 74, 78, 106]
    (K cl1310 (K cl521 (K cl522 (K cl442 (K cl452 (K cl468 (K cl1326 (K cl1487 (K cl1330 (ValidList.nil (h := v))))))))))) (by decide)
  have cl1517 : Valid v [28, 78, 18, 106, 59] := R [28, 78, 18, 106, 59]
    (K cl298 (K cl596 (K cl597 (K cl1306 (K cl1516 (K cl606 (K cl369 (K cl628 (K cl611 (K cl482 (K cl481 (K cl241 (K cl242 (K cl698 (K cl1029 (K cl919 (K cl927 (K cl833 (K cl1515 (K cl145 (K cl193 (K cl706 (K cl685 (K cl1032 (ValidList.nil (h := v)))))))))))))))))))))))))) (by decide)
  have cl1518 : Valid v [78, 18, 106, 59] := R [78, 18, 106, 59]
    (K cl611 (K cl482 (K cl298 (K cl561 (K cl596 (K cl597 (K cl1306 (K cl132 (K cl1516 (K cl606 (K cl369 (K cl371 (K cl628 (K cl409 (K cl1517 (K cl216 (K cl227 (K cl249 (K cl178 (K cl159 (K cl156 (K cl1514 (K cl724 (ValidList.nil (h := v))))))))))))))))))))))))) (by decide)
  have cl1519 : Valid v [76, 167, 221, 119, 127, 24, 131, 18] := R [76, 167, 221, 119, 127, 24, 131, 18]
    (K cl132 (K cl1004 (K cl846 (K cl1007 (ValidList.nil (h := v)))))) (by decide)
  have cl1520 : Valid v [98, 95, 14] := R [98, 95, 14]
    (K cl586 (K cl123 (K cl640 (K cl616 (K cl656 (K cl457 (K cl458 (K cl217 (K cl220 (K cl888 (K cl145 (K cl1014 (K cl774 (K cl880 (K cl1017 (K cl707 (ValidList.nil (h := v)))))))))))))))))) (by decide)
  have cl1523 : Valid v [112, 477, 479, 481, 106, 104, 475, 473] := R [112, 477, 479, 481, 106, 104, 475, 473]
    (K cl1427 (K cl554 (K cl1430 (K cl1423 (ValidList.nil (h := v)))))) (by decide)
  have cl1524 : Valid v [3, 357, 359, 355, 361, 363, 44] := R [3, 357, 359, 355, 361, 363, 44]
    (K cl563 (K cl564 (K cl1083 (K cl1108 (K cl1169 (ValidList.nil (h := v))))))) (by decide)
  have cl1525 : Valid v [59, 361, 363, 123, 77, 79, 119, 25, 75] := R [59, 361, 363, 123, 77, 79, 119, 25, 75]
    (K cl619 (K cl576 (K cl642 (K cl655 (K cl596 (K cl644 (K cl617 (K cl568 (K cl369 (K cl385 (K cl651 (K cl1149 (K cl1157 (K cl1153 (K cl1524 (K cl1488 (K cl11 (ValidList.nil (h := v))))))))))))))))))) (by decide)
  have cl1526 : Valid v [83, 79, 119, 25, 475, 473, 75] := R [83, 79, 119, 25, 475, 473, 75]
    (K cl621 (K cl618 (K cl617 (K cl576 (K cl447 (K cl600 (K cl622 (K cl623 (K cl619 (K cl620 (K cl648 (K cl1419 (K cl1415 (K cl1411 (K cl1523 (K cl615 (K cl625 (K cl1429 (K cl1166 (K cl1162 (K cl1497 (K cl1425 (K cl1525 (K cl402 (K cl372 (K cl1255 (K cl1204 (K cl1500 (K cl1113 (K cl566 (K cl1462 (K cl58 (ValidList.nil (h := v)))))))))))))))))))))))))))))))))) (by decide)
  have cl1527 : Valid v [4, 58, 104] := R [4, 58, 104]
    (K cl402 (K cl401 (K cl57 (K cl58 (K cl65 (K cl66 (K cl114 (K cl859 (K cl694 (K cl923 (K cl876 (K cl919 (K cl927 (K cl829 (K cl930 (ValidList.nil (h := v))))))))))))))))) (by decide)
  have cl1528 : Valid v [58, 75, 100, 104] := R [58, 75, 100, 104]
    (K cl617 (K cl616 (K cl547 (K cl388 (K cl401 (K cl402 (K cl372 (K cl1166 (K cl1296 (K cl396 (K cl1204 (K cl1268 (K cl1527 (K cl566 (K cl567 (K cl362 (K cl1112 (K cl1150 (K cl1087 (K cl1171 (K cl1103 (K cl1281 (K cl1217 (K cl1299 (K cl1284 (K cl1276 (K cl1225 (K cl630 (ValidList.nil (h := v)))))))))))))))))))))))))))))) (by decide)
  have cl1529 : Valid v [113, 119, 88, 75, 100, 79] := R [113, 119, 88, 75, 100, 79]
    (K cl1326 (K cl616 (K cl618 (K cl1407 (K cl617 (K cl1403 (K cl465 (K cl1305 (K cl1309 (K cl621 (K cl547 (K cl630 (K cl1429 (K cl1436 (K cl1330 (K cl1464 (K cl1421 (K cl1499 (K cl1526 (K cl491 (K cl1487 (ValidList.nil (h := v))))))))))))))))))))))) (by decide)
  have cl1530 : Valid v [106, 112, 75, 100, 104] := R [106, 112, 75, 100, 104]
    (K cl616 (K cl618 (K cl1407 (K cl617 (K cl1403 (K cl547 (K cl1411 (K cl1415 (K cl553 (K cl1523 (K cl1419 (ValidList.nil (h := v))))))))))))) (by decide)
  have cl1533 : Valid v [2, 153, 155, 157, 12, 151, 4, 121] := R [2, 153, 155, 157, 12, 151, 4, 121]
    (K cl632 (K cl703 (K cl722 (ValidList.nil (h := v))))) (by decide)
  have cl1534 : Valid v [32, 19, 14, 108, 112] := R [32, 19, 14, 108, 112]
    (K cl129 (K cl597 (K cl644 (K cl583 (K cl470 (K cl546 (K cl584 (K cl1351 (K cl478 (K cl1347 (K cl131 (K cl556 (K cl208 (K cl854 (K cl1445 (K cl257 (K cl258 (K cl160 (K cl155 (K cl203 (K cl523 (K cl531 (K cl441 (K cl612 (K cl957 (K cl914 (K cl965 (K cl812 (K cl1318 (K cl1343 (K cl497 (K cl740 (K cl723 (K cl845 (K cl1059 (K cl1305 (K cl1528 (K cl1103 (K cl1286 (K cl1099 (K cl417 (K cl418 (K cl1039 (K cl1339 (K cl1042 (K cl1062 (K cl568 (K cl369 (K cl385 (K cl1234 (K cl1183 (K cl1242 (K cl1354 (K cl761 (K cl879 (K cl1090 (K cl1094 (K cl1086 (K cl1289 (K cl1334 (K cl707 (K cl67 (K cl1132 (K cl305 (K cl719 (K cl715 (K cl711 (K cl1533 (K cl562 (K cl563 (K cl1079 (K cl1083 (K cl1106 (ValidList.nil (h := v))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))) (by decide)
  have cl1535 : Valid v [19, 14, 108, 112] := R [19, 14, 108, 112]
    (K cl556 (K cl583 (K cl584 (K cl129 (K cl470 (K cl478 (K cl546 (K cl1419 (K cl1411 (K cl1427 (K cl1423 (K cl1534 (K cl592 (K cl1415 (K cl1530 (K cl441 (K cl1520 (K cl537 (K cl1406 (K cl1402 (K cl1430 (ValidList.nil (h := v))))))))))))))))))))))) (by decide)
  have cl1536 : Valid v [100, 89, 106, 14, 108, 112] := R [100, 89, 106, 14, 108, 112]
    (K cl1498 (K cl1428 (K cl547 (K cl468 (K cl465 (K cl1419 (K cl1415 (K cl1530 (K cl1411 (K cl449 (K cl441 (K cl1402 (K cl1520 (K cl1523 (K cl1406 (ValidList.nil (h := v))))))))))))))))) (by decide)
  have cl1537 : Valid v [101, 119, 33, 131, 18] := R [101, 119, 33, 131, 18]
    (K cl156 (K cl739 (K cl592 (K cl589 (K cl619 (K cl522 (K cl207 (K cl447 (K cl853 (K cl656 (K cl1519 (ValidList.nil (h := v))))))))))))) (by decide)
  have cl1538 : Valid v [88, 18, 112] := R [88, 18, 112]
    (K cl514 (K cl513 (K cl178 (K cl177 (K cl186 (K cl185 (K cl274 (K cl795 (K cl991 (K cl1049 (K cl779 (K cl800 (K cl999 (K cl833 (K cl1052 (ValidList.nil (h := v))))))))))))))))) (by decide)
  have cl1539 : Valid v [100, 14, 108, 112] := R [100, 14, 108, 112]
    (K cl1535 (K cl1538 (K cl603 (K cl546 (K cl547 (K cl1536 (K cl468 (K cl466 (K cl592 (K cl612 (K cl622 (K cl626 (K cl528 (K cl598 (K cl258 (K cl1103 (K cl1099 (K cl418 (K cl443 (K cl1318 (K cl497 (K cl498 (K cl531 (K cl644 (K cl1083 (K cl187 (K cl347 (K cl1305 (K cl1528 (K cl1339 (K cl1351 (K cl1347 (K cl1343 (K cl707 (K cl711 (K cl568 (K cl369 (K cl385 (K cl1354 (K cl1090 (K cl1094 (K cl1086 (K cl1334 (K cl1106 (K cl146 (K cl306 (K cl719 (K cl1079 (K cl67 (K cl715 (K cl562 (K cl1533 (ValidList.nil (h := v)))))))))))))))))))))))))))))))))))))))))))))))))))))) (by decide)
  have cl1540 : Valid v [107, 76, 26, 18, 14, 108] := R [107, 76, 26, 18, 14, 108]
    (K cl677 (K cl665 (K cl592 (K cl622 (K cl626 (K cl258 (K cl498 (K cl530 (K cl812 (K cl187 (K cl914 (K cl235 (K cl475 (K cl707 (K cl906 (K cl1024 (K cl1027 (ValidList.nil (h := v))))))))))))))))))) (by decide)
  have cl1541 : Valid v [14, 108, 112] := R [14, 108, 112]
    (K cl556 (K cl1535 (K cl665 (K cl1539 (K cl589 (K cl619 (K cl1540 (K cl1451 (K cl1445 (K cl580 (K cl1537 (K cl640 (ValidList.nil (h := v)))))))))))))) (by decide)
  have cl1542 : Valid v [106, 89, 108, 112] := R [106, 89, 108, 112]
    (K cl1541 (K cl577 (K cl603 (K cl292 (K cl466 (K cl576 (K cl556 (K cl1451 (K cl1452 (K cl1445 (K cl522 (K cl580 (K cl367 (K cl732 (K cl1091 (K cl1087 (K cl1095 (K cl1448 (ValidList.nil (h := v)))))))))))))))))))) (by decide)
  have cl1543 : Valid v [89, 108, 112] := R [89, 108, 112]
    (K cl1541 (K cl577 (K cl576 (K cl1306 (K cl578 (K cl603 (K cl466 (K cl292 (K cl1325 (K cl1542 (K cl612 (K cl626 (K cl1329 (K cl1103 (K cl417 (K cl418 (K cl529 (K cl530 (K cl1511 (K cl1234 (K cl1242 (K cl1183 (K cl395 (K cl1286 (K cl1466 (K cl1133 (K cl1289 (ValidList.nil (h := v))))))))))))))))))))))))))))) (by decide)
  have cl1544 : Valid v [107, 90, 441, 427, 108] := R [107, 90, 441, 427, 108]
    (K cl1351 (K cl622 (K cl626 (K cl1318 (K cl497 (K cl529 (K cl530 (K cl1339 (K cl1343 (K cl1347 (K cl1354 (ValidList.nil (h := v))))))))))))) (by decide)
  have cl1545 : Valid v [37, 439, 83, 459, 469, 465, 471, 110] := R [37, 439, 83, 459, 469, 465, 471, 110]
    (K cl580 (K cl265 (K cl170 (K cl162 (K cl1338 (K cl1313 (K cl1401 (ValidList.nil (h := v))))))))) (by decide)
  have cl1546 : Valid v [108, 112] := R [108, 112]
    (K cl556 (K cl1541 (K cl576 (K cl577 (K cl578 (K cl579 (K cl1306 (K cl1377 (K cl1335 (K cl1381 (K cl1543 (K cl514 (K cl513 (K cl1398 (K cl1385 (K cl1393 (K cl1372 (K cl1544 (K cl1498 (K cl1451 (K cl1452 (K cl1330 (K cl1428 (K cl600 (K cl1368 (K cl1545 (K cl1516 (K cl284 (K cl1091 (K cl1095 (K cl1450 (K cl1087 (K cl609 (K cl610 (K cl1326 (K cl1389 (K cl1396 (ValidList.nil (h := v))))))))))))))))))))))))))))))))))))))) (by decide)
  have cl1547 : Valid v [324, 19, 62] := R [324, 19, 62]
    (K cl1466 (K cl1086 (K cl566 (K cl50 (K cl49 (K cl136 (K cl131 (K cl673 (K cl20 (K cl23 (K cl677 (K cl664 (K cl4 (K cl668 (K cl632 (K cl661 (K cl643 (K cl680 (ValidList.nil (h := v)))))))))))))))))))) (by decide)
  have cl1548 : Valid v [57, 76, 88, 112] := R [57, 76, 88, 112]
    (K cl513 (K cl475 (K cl1381 (K cl467 (K cl1377 (K cl514 (K cl1393 (K cl1385 (K cl609 (K cl610 (K cl546 (K cl1326 (K cl1389 (K cl1368 (K cl1396 (ValidList.nil (h := v))))))))))))))))) (by decide)
  have cl1549 : Valid v [49, 329, 327, 76, 325, 109] := R [49, 329, 327, 76, 325, 109]
    (K cl623 (K cl613 (K cl1099 (K cl627 (K cl1103 (K cl289 (K cl1082 (K cl313 (K cl1106 (K cl1078 (ValidList.nil (h := v)))))))))))) (by decide)
  have cl1551 : Valid v [76, 88, 112] := R [76, 88, 112]
    (K cl1546 (K cl613 (K cl1538 (K cl1547 (K cl623 (K cl1099 (K cl627 (K cl1103 (K cl129 (K cl576 (K cl1548 (K cl1088 (K cl1091 (K cl1095 (K cl1549 (K cl18 (K cl561 (K cl562 (K cl1083 (K cl1079 (K cl1106 (ValidList.nil (h := v))))))))))))))))))))))) (by decide)
  have cl1552 : Valid v [88, 112] := R [88, 112]
    (K cl1546 (K cl623 (K cl613 (K cl1099 (K cl627 (K cl1103 (K cl514 (K cl513 (K cl1385 (K cl1538 (K cl1393 (K cl1547 (K cl1551 (K cl577 (K cl597 (K cl619 (K cl620 (K cl443 (K cl644 (K cl546 (K cl1326 (K cl523 (K cl1389 (K cl1528 (K cl1368 (K cl568 (K cl298 (K cl369 (K cl1376 (K cl1094 (K cl1090 (K cl1396 (K cl1380 (K cl145 (K cl146 (K cl306 (K cl305 (K cl707 (K cl719 (K cl715 (K cl67 (K cl711 (K cl1533 (K cl562 (K cl563 (K cl1079 (K cl1083 (K cl1106 (ValidList.nil (h := v)))))))))))))))))))))))))))))))))))))))))))))))))) (by decide)
  have cl1554 : Valid v [50, 209, 52, 211, 22, 2] := R [50, 209, 52, 211, 22, 2]
    (K cl35 (K cl703 (K cl25 (K cl26 (K cl682 (K cl817 (K cl825 (K cl821 (K cl836 (ValidList.nil (h := v))))))))))) (by decide)
  have cl1555 : Valid v [27, 129, 115, 57, 133, 131, 77] := R [27, 129, 115, 57, 133, 131, 77]
    (K cl577 (K cl597 (K cl644 (K cl676 (K cl672 (K cl680 (ValidList.nil (h := v)))))))) (by decide)
  have cl1556 : Valid v [42, 77, 112] := R [42, 77, 112]
    (K cl620 (K cl1552 (K cl583 (K cl577 (K cl665 (K cl603 (K cl669 (K cl619 (K cl471 (K cl621 (K cl1546 (K cl623 (K cl443 (K cl1528 (K cl385 (K cl568 (K cl597 (K cl627 (K cl523 (K cl369 (K cl1086 (K cl1083 (K cl613 (K cl1103 (K cl1090 (K cl1099 (K cl1094 (K cl1106 (K cl1079 (K cl562 (K cl632 (K cl19 (K cl661 (K cl1555 (K cl234 (K cl226 (K cl991 (K cl233 (K cl906 (K cl1069 (K cl901 (K cl225 (K cl893 (K cl927 (K cl999 (K cl1072 (ValidList.nil (h := v)))))))))))))))))))))))))))))))))))))))))))))))) (by decide)
  have cl1557 : Valid v [77, 112] := R [77, 112]
    (K cl1552 (K cl603 (K cl583 (K cl1546 (K cl623 (K cl613 (K cl1099 (K cl627 (K cl1103 (K cl471 (K cl577 (K cl597 (K cl619 (K cl443 (K cl621 (K cl665 (K cl669 (K cl1083 (K cl523 (K cl1528 (K cl568 (K cl369 (K cl385 (K cl1094 (K cl1090 (K cl1086 (K cl1106 (K cl1079 (K cl562 (K cl19 (K cl632 (K cl661 (K cl1555 (K cl225 (K cl1556 (K cl242 (ValidList.nil (h := v)))))))))))))))))))))))))))))))))))))) (by decide)
  have cl1564 : Valid v [111, 391, 361, 385, 383, 109] := R [111, 391, 361, 385, 383, 109]
    (K cl623 (K cl613 (K cl1099 (K cl614 (K cl624 (K cl1217 (K cl1221 (K cl1228 (ValidList.nil (h := v)))))))))) (by decide)
  have cl1566 : Valid v [55, 483, 485, 477, 112] := R [55, 483, 485, 477, 112]
    (K cl1546 (K cl553 (K cl1552 (K cl1557 (K cl466 (K cl1414 (K cl1418 (K cl627 (K cl607 (K cl608 (K cl1403 (K cl1407 (K cl1430 (ValidList.nil (h := v))))))))))))))) (by decide)
  have cl1568 : Valid v [69, 325, 111, 112] := R [69, 325, 111, 112]
    (K cl614 (K cl1552 (K cl603 (K cl1557 (K cl292 (K cl1088 (K cl1461 (K cl1546 (K cl613 (K cl628 (K cl1281 (K cl1217 (K cl466 (K cl627 (K cl1103 (K cl553 (K cl1165 (K cl1224 (K cl1284 (ValidList.nil (h := v))))))))))))))))))))) (by decide)
  have cl1572 : Valid v [46, 111, 69, 112] := R [46, 111, 69, 112]
    (K cl624 (K cl1546 (K cl553 (K cl1224 (K cl1552 (K cl1161 (K cl603 (K cl321 (K cl1209 (K cl1213 (K cl1564 (ValidList.nil (h := v))))))))))))) (by decide)
  have cl1573 : Valid v [44, 115, 129, 2, 112] := R [44, 115, 129, 2, 112]
    (K cl1557 (K cl1552 (K cl583 (K cl132 (K cl677 (K cl603 (K cl292 (K cl673 (K cl2 (K cl665 (K cl669 (K cl644 (K cl680 (ValidList.nil (h := v))))))))))))))) (by decide)
  have cl1574 : Valid v [45, 55, 112] := R [45, 55, 112]
    (K cl1552 (K cl1557 (K cl466 (K cl1325 (K cl1546 (K cl553 (K cl1329 (K cl596 (K cl598 (K cl1306 (K cl1511 (ValidList.nil (h := v))))))))))))) (by decide)
  have cl1575 : Valid v [2, 55, 112] := R [2, 55, 112]
    (K cl1574 (K cl1552 (K cl603 (K cl1557 (K cl292 (K cl566 (K cl49 (K cl661 (K cl632 (K cl1573 (ValidList.nil (h := v)))))))))))) (by decide)
  have cl1577 : Valid v [102, 55, 112] := R [102, 55, 112]
    (K cl1574 (K cl1575 (K cl565 (K cl1129 (K cl1552 (K cl603 (K cl1083 (K cl1557 (K cl292 (K cl1154 (K cl474 (K cl473 (K cl394 (K cl393 (K cl1175 (K cl1179 (K cl1183 (K cl1171 (K cl1186 (ValidList.nil (h := v))))))))))))))))))))) (by decide)
  have cl1578 : Valid v [110, 55, 112] := R [110, 55, 112]
    (K cl1552 (K cl1557 (K cl466 (K cl1577 (K cl1410 (K cl607 (K cl538 (K cl1423 (K cl1427 (K cl1566 (ValidList.nil (h := v)))))))))))) (by decide)
  have cl1579 : Valid v [68, 8, 112] := R [68, 8, 112]
    (K cl1441 (K cl97 (ValidList.nil (h := v)))) (by decide)
  have cl1580 : Valid v [55, 112] := R [55, 112]
    (K cl1552 (K cl603 (K cl1557 (K cl292 (K cl566 (K cl49 (K cl1575 (K cl562 (K cl1578 (K cl1572 (K cl1579 (ValidList.nil (h := v))))))))))))) (by decide)
  have cl1581 : Valid v [9, 112] := R [9, 112]
    (K cl1557 (K cl1580 (K cl1095 (K cl1546 (K cl613 (K cl1466 (K cl1552 (K cl583 (K cl132 (K cl677 (K cl603 (K cl292 (K cl673 (K cl623 (K cl1099 (K cl627 (K cl1103 (K cl49 (K cl19 (K cl660 (K cl561 (K cl562 (K cl631 (K cl1083 (K cl1079 (K cl1106 (K cl1091 (K cl576 (K cl665 (K cl669 (K cl644 (K cl680 (ValidList.nil (h := v)))))))))))))))))))))))))))))))))) (by decide)
  have cl1582 : Valid v [96, 337, 112] := R [96, 337, 112]
    (K cl1546 (K cl553 (K cl1581 (K cl1579 (K cl1224 (K cl1552 (K cl1557 (K cl466 (K cl1165 (K cl613 (K cl1580 (K cl1466 (K cl627 (K cl1103 (K cl1281 (K cl370 (K cl1284 (K cl1217 (ValidList.nil (h := v)))))))))))))))))))) (by decide)
  have cl1583 : Valid v [97, 46, 112] := R [97, 46, 112]
    (K cl1546 (K cl613 (K cl1580 (K cl1466 (K cl1581 (K cl1579 (K cl1568 (K cl1557 (K cl1095 (K cl1552 (K cl583 (K cl132 (K cl603 (K cl623 (K cl1099 (K cl627 (K cl1103 (K cl553 (K cl587 (K cl617 (K cl1004 (K cl846 (K cl1091 (K cl656 (K cl1495 (K cl561 (K cl1083 (K cl1079 (K cl1106 (ValidList.nil (h := v))))))))))))))))))))))))))))))) (by decide)
  have cl1584 : Valid v [96, 112] := R [96, 112]
    (K cl1580 (K cl369 (K cl1582 (K cl1112 (ValidList.nil (h := v)))))) (by decide)
  have cl1585 : Valid v [112] := R [112]
    (K cl1546 (K cl613 (K cl553 (K cl1552 (K cl583 (K cl1557 (K cl132 (K cl1580 (K cl1466 (K cl1581 (K cl1579 (K cl1568 (K cl1584 (K cl587 (K cl617 (K cl1583 (K cl1004 (K cl846 (K cl656 (K cl562 (K cl1495 (ValidList.nil (h := v))))))))))))))))))))))) (by decide)
  have cl1586 : Valid v [39] := R [39]
    (K cl1585 (K cl595 (ValidList.nil (h := v)))) (by decide)
  have cl1587 : Valid v [69] := R [69]
    (K cl1585 (K cl615 (ValidList.nil (h := v)))) (by decide)
  have cl1588 : Valid v [89] := R [89]
    (K cl1585 (K cl625 (ValidList.nil (h := v)))) (by decide)
  have cl1589 : Valid v [101] := R [101]
    (K cl1585 (K cl629 (ValidList.nil (h := v)))) (by decide)
  have cl1590 : Valid v [107] := R [107]
    (K cl1585 (K cl630 (ValidList.nil (h := v)))) (by decide)
  have cl1591 : Valid v [478] := R [478]
    (K cl1585 (K cl1436 (ValidList.nil (h := v)))) (by decide)
  have cl1593 : Valid v [192] := R [192]
    (K cl1586 (K cl1588 (K cl795 (ValidList.nil (h := v))))) (by decide)
  have cl1595 : Valid v [190] := R [190]
    (K cl1586 (K cl1587 (K cl791 (ValidList.nil (h := v))))) (by decide)
  have cl1596 : Valid v [360] := R [360]
    (K cl1587 (K cl1588 (K cl1162 (ValidList.nil (h := v))))) (by decide)
  have cl1597 : Valid v [390] := R [390]
    (K cl1587 (K cl1590 (K cl1225 (ValidList.nil (h := v))))) (by decide)
  have cl1598 : Valid v [362] := R [362]
    (K cl1587 (K cl1589 (K cl1166 (ValidList.nil (h := v))))) (by decide)
  have cl1599 : Valid v [436] := R [436]
    (K cl1589 (K cl1588 (K cl1326 (ValidList.nil (h := v))))) (by decide)
  have cl1600 : Valid v [438] := R [438]
    (K cl1590 (K cl1588 (K cl1330 (ValidList.nil (h := v))))) (by decide)
  have cl1601 : Valid v [47, 336, 97, 54] := R [47, 336, 97, 54]
    (K cl1589 (K cl1590 (K cl1112 (K cl568 (K cl1461 (K cl571 (K cl587 (K cl617 (K cl656 (K cl652 (K cl523 (K cl562 (K cl600 (K cl601 (K cl283 (K cl448 (K cl456 (K cl1518 (K cl153 (K cl129 (K cl639 (K cl647 (K cl643 (K cl1488 (ValidList.nil (h := v)))))))))))))))))))))))))) (by decide)
  have cl1602 : Valid v [45, 431, 433, 435, 74] := R [45, 431, 433, 435, 74]
    (K cl1599 (K cl1600 (K cl597 (K cl598 (K cl1306 (K cl1310 (K cl1333 (ValidList.nil (h := v))))))))) (by decide)
  have cl1603 : Valid v [2, 119, 123, 121, 4, 6, 127, 125] := R [2, 119, 123, 121, 4, 6, 127, 125]
    (K cl632 (K cl636 (K cl659 (ValidList.nil (h := v))))) (by decide)
  have cl1604 : Valid v [336, 97, 54] := R [336, 97, 54]
    (K cl1590 (K cl1589 (K cl1598 (K cl1596 (K cl587 (K cl617 (K cl656 (K cl652 (K cl523 (K cl1461 (K cl1112 (K cl571 (K cl409 (K cl568 (K cl385 (K cl1149 (K cl1601 (K cl314 (K cl322 (K cl12 (K cl1321 (K cl1317 (K cl1313 (K cl1602 (K cl4 (K cl290 (K cl298 (K cl644 (K cl648 (K cl640 (K cl1153 (K cl1157 (K cl1603 (K cl1524 (ValidList.nil (h := v)))))))))))))))))))))))))))))))))))) (by decide)
  have cl1605 : Valid v [65, 339, 335, 321, 50, 337, 327, 97] := R [65, 339, 335, 321, 50, 337, 327, 97]
    (K cl1123 (K cl324 (K cl1127 (K cl1119 (ValidList.nil (h := v)))))) (by decide)
  have cl1606 : Valid v [4, 44, 97, 54] := R [4, 44, 97, 54]
    (K cl1604 (K cl1114 (K cl299 (K cl1108 (K cl283 (K cl1079 (K cl617 (K cl1091 (K cl628 (K cl41 (K cl1527 (K cl57 (K cl621 (K cl936 (K cl1116 (K cl1605 (K cl425 (K cl426 (K cl82 (K cl89 (K cl90 (K cl114 (K cl753 (K cl974 (K cl953 (K cl970 (K cl978 (K cl829 (K cl981 (ValidList.nil (h := v))))))))))))))))))))))))))))))) (by decide)
  have cl1607 : Valid v [78, 64, 115, 3, 56, 46, 44, 58, 127, 125, 110, 74] := R [78, 64, 115, 3, 56, 46, 44, 58, 127, 125, 110, 74]
    (K cl1598 (K cl1596 (K cl426 (K cl425 (K cl1150 (K cl299 (K cl1158 (K cl1524 (K cl1154 (K cl577 (K cl121 (K cl644 (K cl648 (K cl138 (K cl137 (K cl640 (K cl690 (K cl694 (K cl698 (K cl686 (K cl659 (K cl701 (K cl635 (K cl681 (K cl82 (K cl89 (K cl90 (K cl936 (K cl114 (K cl753 (K cl974 (K cl953 (K cl970 (K cl978 (K cl829 (K cl981 (ValidList.nil (h := v)))))))))))))))))))))))))))))))))))))) (by decide)
  have cl1608 : Valid v [64, 115, 3, 56, 46, 44, 58, 127, 125, 110, 74] := R [64, 115, 3, 56, 46, 44, 58, 127, 125, 110, 74]
    (K cl425 (K cl426 (K cl1607 (K cl578 (K cl121 (K cl644 (K cl648 (K cl640 (K cl659 (K cl635 (K cl81 (K cl82 (K cl89 (K cl90 (K cl936 (K cl114 (K cl753 (K cl974 (K cl953 (K cl970 (K cl978 (K cl829 (K cl981 (ValidList.nil (h := v))))))))))))))))))))))))) (by decide)
  have cl1609 : Valid v [65, 325, 337, 97] := R [65, 325, 337, 97]
    (K cl1589 (K cl1590 (K cl1598 (K cl1597 (K cl523 (K cl409 (K cl1216 (K cl1280 (K cl1102 (K cl1284 (ValidList.nil (h := v)))))))))))) (by decide)
  have cl1610 : Valid v [44, 97, 54] := R [44, 97, 54]
    (K cl1604 (K cl1114 (K cl587 (K cl617 (K cl656 (K cl652 (K cl628 (K cl283 (K cl1606 (K cl567 (K cl1087 (K cl1609 (K cl1 (K cl631 (K cl1608 (ValidList.nil (h := v))))))))))))))))) (by decide)
  have cl1611 : Valid v [6, 64, 110] := R [6, 64, 110]
    (K cl426 (K cl425 (K cl81 (K cl82 (K cl89 (K cl90 (K cl936 (K cl114 (K cl753 (K cl974 (K cl953 (K cl970 (K cl978 (K cl829 (K cl981 (ValidList.nil (h := v))))))))))))))))) (by decide)
  have cl1612 : Valid v [50, 42, 92, 72, 2] := R [50, 42, 92, 72, 2]
    (K cl833 (K cl829 (K cl26 (K cl355 (K cl193 (K cl1554 (ValidList.nil (h := v)))))))) (by decide)
  have cl1613 : Valid v [51, 389, 331, 387, 47] := R [51, 389, 331, 387, 47]
    (K cl1587 (K cl1596 (K cl1597 (K cl339 (K cl1212 (K cl1208 (K cl1228 (ValidList.nil (h := v))))))))) (by decide)
  have cl1614 : Valid v [64, 2, 110] := R [64, 2, 110]
    (K cl426 (K cl1611 (K cl570 (K cl11 (K cl9 (K cl1217 (K cl580 (K cl581 (K cl1099 (K cl1221 (K cl506 (K cl1613 (K cl25 (K cl1612 (K cl114 (ValidList.nil (h := v))))))))))))))))) (by decide)
  have cl1615 : Valid v [35, 225, 223, 213, 65, 227, 125, 97] := R [35, 225, 223, 213, 65, 227, 125, 97]
    (K cl870 (K cl752 (K cl874 (ValidList.nil (h := v))))) (by decide)
  have cl1617 : Valid v [85, 45, 97] := R [85, 45, 97]
    (K cl1589 (K cl1590 (K cl523 (K cl617 (K cl489 (K cl1313 (K cl1321 (K cl1317 (K cl1602 (ValidList.nil (h := v))))))))))) (by decide)
  have cl1618 : Valid v [16, 82, 86, 149, 201, 273, 36, 117] := R [16, 82, 86, 149, 201, 273, 36, 117]
    (K cl154 (K cl171 (K cl153 (K cl1486 (ValidList.nil (h := v)))))) (by decide)
  have cl1619 : Valid v [97, 54] := R [97, 54]
    (K cl1590 (K cl587 (K cl617 (K cl628 (K cl652 (K cl656 (K cl555 (K cl1604 (K cl1114 (K cl867 (K cl1610 (K cl561 (K cl597 (K cl1614 (K cl571 (K cl1609 (K cl636 (K cl1087 (K cl567 (K cl610 (K cl58 (K cl57 (K cl838 (K cl859 (K cl474 (K cl863 (K cl1615 (K cl265 (K cl260 (K cl91 (K cl965 (K cl812 (K cl703 (K cl1617 (K cl505 (K cl322 (K cl600 (K cl1618 (K cl123 (K cl639 (K cl647 (K cl643 (K cl1488 (ValidList.nil (h := v))))))))))))))))))))))))))))))))))))))))))))) (by decide)
  have cl1624 : Valid v [93, 465, 471, 443, 111, 431] := R [93, 465, 471, 443, 111, 431]
    (K cl1585 (K cl1600 (K cl1392 (K cl1371 (K cl1401 (ValidList.nil (h := v))))))) (by decide)
  have cl1625 : Valid v [47, 431, 82, 341, 54] := R [47, 431, 82, 341, 54]
    (K cl1588 (K cl1619 (K cl1322 (K cl369 (K cl1112 (K cl370 (K cl1124 (K cl288 (K cl562 (K cl602 (K cl283 (K cl1078 (K cl449 (K cl1091 (K cl1614 (K cl1339 (K cl1602 (K cl1116 (K cl1318 (K cl1127 (K cl627 (K cl1107 (K cl1398 (K cl498 (K cl26 (K cl1385 (K cl1624 (K cl354 (K cl194 (K cl1612 (ValidList.nil (h := v)))))))))))))))))))))))))))))))) (by decide)
  have cl1626 : Valid v [82, 84, 54] := R [82, 84, 54]
    (K cl1596 (K cl1597 (K cl1619 (K cl370 (K cl1120 (K cl1314 (K cl1625 (K cl323 (K cl314 (K cl313 (K cl1213 (K cl1217 (K cl1221 (K cl1099 (K cl1209 (K cl1228 (ValidList.nil (h := v)))))))))))))))))) (by decide)
  have cl1627 : Valid v [62, 84, 54] := R [62, 84, 54]
    (K cl1589 (K cl1597 (K cl1593 (K cl1587 (K cl1595 (K cl1596 (K cl1598 (K cl1626 (K cl580 (K cl162 (K cl757 (K cl1619 (K cl871 (K cl163 (K cl600 (K cl369 (K cl1112 (K cl370 (K cl1467 (K cl363 (K cl315 (K cl1217 (K cl1281 (K cl1150 (K cl1284 (K cl1103 (K cl586 (K cl616 (K cl209 (K cl656 (K cl449 (K cl863 (K cl1158 (K cl1009 (K cl1475 (K cl577 (K cl1154 (K cl1477 (K cl81 (K cl74 (K cl73 (K cl160 (K cl779 (K cl1471 (ValidList.nil (h := v)))))))))))))))))))))))))))))))))))))))))))))) (by decide)
  have cl1628 : Valid v [48, 84, 54] := R [48, 84, 54]
    (K cl1593 (K cl1587 (K cl1595 (K cl1596 (K cl1598 (K cl1627 (K cl362 (K cl616 (K cl570 (K cl44 (K cl656 (K cl1626 (K cl580 (K cl162 (K cl757 (K cl1619 (K cl871 (K cl369 (K cl370 (K cl81 (K cl60 (K cl863 (K cl449 (K cl1009 (K cl1475 (K cl577 (K cl1095 (K cl1091 (K cl163 (K cl292 (K cl732 (K cl1087 (K cl1150 (K cl1158 (K cl1154 (K cl1448 (K cl160 (K cl75 (K cl779 (K cl1471 (ValidList.nil (h := v)))))))))))))))))))))))))))))))))))))))))) (by decide)
  have cl1629 : Valid v [84, 54] := R [84, 54]
    (K cl1619 (K cl370 (K cl1626 (K cl580 (K cl600 (K cl728 (K cl162 (K cl163 (K cl745 (K cl323 (K cl753 (K cl757 (K cl749 (K cl1627 (K cl570 (K cl81 (K cl1628 (K cl563 (K cl636 (K cl682 (K cl760 (ValidList.nil (h := v))))))))))))))))))))))) (by decide)
  have cl1630 : Valid v [96, 54] := R [96, 54]
    (K cl1589 (K cl369 (K cl1629 (K cl624 (K cl450 (K cl538 (K cl1528 (ValidList.nil (h := v))))))))) (by decide)
  have cl1631 : Valid v [54] := R [54]
    (K cl1619 (K cl1630 (ValidList.nil (h := v)))) (by decide)
  have cl1632 : Valid v [5] := R [5]
    (K cl1631 (K cl566 (ValidList.nil (h := v)))) (by decide)
  have cl1633 : Valid v [95] := R [95]
    (K cl1631 (K cl606 (ValidList.nil (h := v)))) (by decide)
  have cl1634 : Valid v [97] := R [97]
    (K cl1631 (K cl607 (ValidList.nil (h := v)))) (by decide)
  have cl1635 : Valid v [99] := R [99]
    (K cl1631 (K cl608 (ValidList.nil (h := v)))) (by decide)
  have cl1636 : Valid v [472] := R [472]
    (K cl1633 (K cl1634 (K cl1403 (ValidList.nil (h := v))))) (by decide)
  have cl1637 : Valid v [474] := R [474]
    (K cl1635 (K cl1633 (K cl1407 (ValidList.nil (h := v))))) (by decide)
  have cl1638 : Valid v [85] := R [85]
    (K cl1634 (K cl1589 (K cl1585 (K cl1588 (K cl581 (K cl452 (K cl450 (K cl578 (K cl1529 (K cl640 (ValidList.nil (h := v)))))))))))) (by decide)
  have cl1641 : Valid v [75, 59] := R [75, 59]
    (K cl1589 (K cl1588 (K cl1631 (K cl1633 (K cl1599 (K cl1600 (K cl1638 (K cl1634 (K cl1111 (K cl385 (K cl596 (K cl298 (K cl290 (K cl1309 (K cl1489 (K cl1305 (K cl322 (K cl1487 (K cl600 (ValidList.nil (h := v))))))))))))))))))))) (by decide)
  have cl1642 : Valid v [74, 78] := R [74, 78]
    (K cl1633 (K cl1600 (K cl1599 (K cl1631 (K cl1511 (K cl441 (K cl1306 (ValidList.nil (h := v))))))))) (by decide)
  have cl1643 : Valid v [74] := R [74]
    (K cl1634 (K cl449 (K cl1642 (ValidList.nil (h := v))))) (by decide)
  have cl1644 : Valid v [15] := R [15]
    (K cl1643 (K cl576 (ValidList.nil (h := v)))) (by decide)
  have cl1645 : Valid v [45] := R [45]
    (K cl1643 (K cl596 (ValidList.nil (h := v)))) (by decide)
  have cl1646 : Valid v [326] := R [326]
    (K cl1643 (K cl1631 (K cl1090 (ValidList.nil (h := v))))) (by decide)
  have cl1647 : Valid v [59] := R [59]
    (K cl1643 (K cl1641 (ValidList.nil (h := v)))) (by decide)
  have cl1648 : Valid v [120] := R [120]
    (K cl1644 (K cl1645 (K cl644 (ValidList.nil (h := v))))) (by decide)
  have cl1651 : Valid v [104] := R [104]
    (K cl1647 (K cl1632 (K cl1527 (ValidList.nil (h := v))))) (by decide)
  have cl1652 : Valid v [29] := R [29]
    (K cl1647 (K cl1632 (K cl58 (ValidList.nil (h := v))))) (by decide)
  have cl1653 : Valid v [11] := R [11]
    (K cl1647 (K cl1632 (K cl57 (ValidList.nil (h := v))))) (by decide)
  have cl1654 : Valid v [51] := R [51]
    (K cl1647 (K cl1645 (K cl299 (ValidList.nil (h := v))))) (by decide)
  have cl1658 : Valid v [79] := R [79]
    (K cl1651 (K cl621 (ValidList.nil (h := v)))) (by decide)
  have cl1659 : Valid v [484] := R [484]
    (K cl1651 (K cl1585 (K cl1426 (ValidList.nil (h := v))))) (by decide)
  have cl1660 : Valid v [110] := R [110]
    (K cl1651 (K cl1634 (K cl538 (ValidList.nil (h := v))))) (by decide)
  have cl1661 : Valid v [482] := R [482]
    (K cl1651 (K cl1660 (K cl1422 (ValidList.nil (h := v))))) (by decide)
  have cl1662 : Valid v [144] := R [144]
    (K cl1652 (K cl1647 (K cl694 (ValidList.nil (h := v))))) (by decide)
  have cl1664 : Valid v [146] := R [146]
    (K cl1652 (K cl1658 (K cl698 (ValidList.nil (h := v))))) (by decide)
  have cl1665 : Valid v [21] := R [21]
    (K cl1652 (K cl1644 (K cl139 (ValidList.nil (h := v))))) (by decide)
  have cl1668 : Valid v [142] := R [142]
    (K cl1654 (K cl1644 (K cl690 (ValidList.nil (h := v))))) (by decide)
  have cl1677 : Valid v [140] := R [140]
    (K cl1665 (K cl1644 (K cl686 (ValidList.nil (h := v))))) (by decide)
  have cl1678 : Valid v [76] := R [76]
    (K cl1644 (K cl1645 (K cl1647 (K cl1658 (K cl1632 (K cl1665 (K cl1593 (K cl1587 (K cl1595 (K cl1653 (K cl1596 (K cl1598 (K cl290 (K cl129 (K cl289 (K cl1150 (K cl1158 (K cl1154 (K cl49 (K cl779 (K cl1471 (ValidList.nil (h := v))))))))))))))))))))))) (by decide)
  have cl1679 : Valid v [103] := R [103]
    (K cl1678 (K cl620 (ValidList.nil (h := v)))) (by decide)
  have cl1681 : Valid v [328] := R [328]
    (K cl1678 (K cl1631 (K cl1094 (ValidList.nil (h := v))))) (by decide)
  have cl1686 : Valid v [476] := R [476]
    (K cl1679 (K cl1589 (K cl1411 (ValidList.nil (h := v))))) (by decide)
  have cl1687 : Valid v [481] := R [481]
    (K cl1686 (K cl1591 (K cl1637 (K cl1661 (K cl1636 (K cl1659 (K cl1430 (ValidList.nil (h := v))))))))) (by decide)
  have cl1688 : Valid v [108] := R [108]
    (K cl1687 (K cl1589 (K cl1419 (ValidList.nil (h := v))))) (by decide)
  have cl1690 : Valid v [63] := R [63]
    (K cl1688 (K cl613 (ValidList.nil (h := v)))) (by decide)
  have cl1691 : Valid v [83] := R [83]
    (K cl1688 (K cl623 (ValidList.nil (h := v)))) (by decide)
  have cl1703 : Valid v [324] := R [324]
    (K cl1690 (K cl1587 (K cl1589 (K cl1467 (ValidList.nil (h := v)))))) (by decide)
  have cl1707 : Valid v [330] := R [330]
    (K cl1690 (K cl1691 (K cl1099 (ValidList.nil (h := v))))) (by decide)
  have cl1708 : Valid v [332] := R [332]
    (K cl1690 (K cl1633 (K cl1103 (ValidList.nil (h := v))))) (by decide)
  have cl1737 : Valid v [2] := R [2]
    (K cl1653 (K cl1632 (K cl1668 (K cl1648 (K cl1677 (K cl1662 (K cl1664 (K cl682 (K cl632 (K cl701 (ValidList.nil (h := v)))))))))))) (by decide)
  have cl1738 : Valid v [47] := R [47]
    (K cl1737 (K cl562 (ValidList.nil (h := v)))) (by decide)
  have cl1739 : Valid v [49] := R [49]
    (K cl1737 (K cl563 (ValidList.nil (h := v)))) (by decide)
  have cl1746 : Valid v [320] := R [320]
    (K cl1738 (K cl1645 (K cl1079 (ValidList.nil (h := v))))) (by decide)
  have cl1751 : Valid v [322] := R [322]
    (K cl1739 (K cl1645 (K cl1083 (ValidList.nil (h := v))))) (by decide)
  have cl1769 : Valid v [] := R []
    (K cl1746 (K cl1751 (K cl1708 (K cl1707 (K cl1703 (K cl1681 (K cl1646 (K cl1106 (ValidList.nil (h := v)))))))))) (by decide)
  exact cl1769 (by simp [FalseOn])

private theorem sign_of_positive_linear_combination {x y z u v w : ℝ}
    (hu : 0 < u) (hv : 0 < v) (hw : 0 < w) (h : u*z = v*x + w*y)
    (hs : decide (0 < x) = decide (0 < y)) :
    decide (0 < z) = decide (0 < x) := by
  by_cases hx : 0 < x
  · have hy : 0 < y := of_decide_eq_true (by simpa [hx] using hs.symm)
    have hz : 0 < z := pos_of_mul_pos_right
      (h.symm ▸ add_pos (mul_pos hv hx) (mul_pos hw hy)) hu.le
    simp [hx, hz]
  · have hy : ¬ 0 < y := of_decide_eq_false (by simpa [hx] using hs.symm)
    have hprod : u*z ≤ 0 := by
      rw [h]
      exact add_nonpos (mul_nonpos_of_nonneg_of_nonpos hv.le (le_of_not_gt hx))
        (mul_nonpos_of_nonneg_of_nonpos hw.le (le_of_not_gt hy))
    have hz : ¬ 0 < z := fun hz => (not_lt_of_ge hprod) (mul_pos hu hz)
    simp [hx, hz]

private theorem orientation_quad {a b c d : ℝ × ℝ}
    (hab : a.1 < b.1) (hbc : b.1 < c.1) (hcd : c.1 < d.1) :
    Quad (decide (0 < orient a b c)) (decide (0 < orient a b d))
      (decide (0 < orient a c d)) (decide (0 < orient b c d)) := by
  refine ⟨fun h => ⟨?_, ?_⟩, ?_, ?_⟩
  · exact sign_of_positive_linear_combination (by linarith) (by linarith)
      (by linarith) (id_abd a b c d) h
  · exact (sign_of_positive_linear_combination (by linarith) (by linarith)
      (by linarith) (id_acd a b c d) h.symm).trans h.symm
  · intro h
    apply sign_of_positive_linear_combination (u := c.1 - a.1) (v := d.1 - a.1)
      (w := b.1 - a.1) (by linarith) (by linarith) (by linarith) _ h
    unfold orient
    ring
  · intro h
    have hh : (d.1 - b.1) * orient a c d =
        (d.1 - c.1) * orient a b d + (d.1 - a.1) * orient b c d := by
      unfold orient
      ring
    exact sign_of_positive_linear_combination (by linarith) (by linarith) (by linarith) hh h

set_option maxHeartbeats 1500000 in
private theorem pent_stable (s : Fin 5 → Fin 5 → Fin 5 → Bool) (h : Pent s 0 1 2 3 4)
    {i j k l m : Fin 5} (hij : i < j) (hjk : j < k) (hlj : l < j) (hjm : j < m) :
    s i j k = s l j m := by
  simp only [Pent] at h
  rcases h with ⟨⟨h0,h1⟩,⟨h2,h3,h4⟩,h5,h6⟩
  fin_cases j <;> try (simp_all <;> omega)
  all_goals fin_cases i <;> try (simp_all <;> omega)
  all_goals fin_cases k <;> try (simp_all <;> omega)
  all_goals fin_cases l <;> try (simp_all <;> omega)
  all_goals fin_cases m <;> try (simp_all <;> omega)
  all_goals (first | rfl | grind only)

private theorem fixed_five_mixedfree (p : Fin 5 → ℝ × ℝ)
    (hp : StrictMono fun j => (p j).1)
    (h : Pent (fun a b c => decide (0 < orient (p a) (p b) (p c))) 0 1 2 3 4) :
    MixedFree (Finset.univ.image p) := by
  intro b hb hh
  obtain ⟨j,_,rfl⟩ := Finset.mem_image.mp hb
  obtain ⟨a,ha,c,hc,hab,hbc,hn⟩ := hh.1
  obtain ⟨a',ha',c',hc',hab',hbc',hpos⟩ := hh.2
  obtain ⟨i,_,rfl⟩ := Finset.mem_image.mp ha
  obtain ⟨k,_,rfl⟩ := Finset.mem_image.mp hc
  obtain ⟨l,_,rfl⟩ := Finset.mem_image.mp ha'
  obtain ⟨m,_,rfl⟩ := Finset.mem_image.mp hc'
  have heq := pent_stable _ h (hp.lt_iff_lt.mp hab) (hp.lt_iff_lt.mp hbc)
    (hp.lt_iff_lt.mp hab') (hp.lt_iff_lt.mp hbc')
  simp [not_lt_of_ge hn.le, hpos] at heq

private theorem fixed_four_cap (p : Fin 4 → ℝ × ℝ)
    (hp : StrictMono fun j => (p j).1)
    (h0 : orient (p 0) (p 1) (p 2) < 0)
    (h3 : orient (p 1) (p 2) (p 3) < 0) : IsCap (Finset.univ.image p) := by
  have ha := hp (show (0:Fin 4) < 1 by decide)
  have hb := hp (show (1:Fin 4) < 2 by decide)
  have hc := hp (show (2:Fin 4) < 3 by decide)
  have h1 := neg_abd ha hb hc h0 h3
  have h2 := neg_acd ha hb hc h0 h3
  intro a ha b hb c hc hab hbc
  obtain ⟨i,_,rfl⟩ := Finset.mem_image.mp ha
  obtain ⟨j,_,rfl⟩ := Finset.mem_image.mp hb
  obtain ⟨k,_,rfl⟩ := Finset.mem_image.mp hc
  have hij := hp.lt_iff_lt.mp hab
  have hjk := hp.lt_iff_lt.mp hbc
  fin_cases i <;> fin_cases j <;> fin_cases k <;> try (simp_all <;> omega)
  all_goals first | exact h0 | exact h1 | exact h2 | exact h3

private theorem indexed_position {n : ℕ} {Q : Finset (ℝ × ℝ)} (hcard : Q.card = n)
    (hinj : Set.InjOn Prod.fst (Q : Set (ℝ × ℝ))) :
    ∃ p : Fin n → ℝ × ℝ, (∀ i, p i ∈ Q) ∧ StrictMono (fun i => (p i).1) := by
  let X := Q.image Prod.fst
  have hc : X.card = n := (Finset.card_image_of_injOn hinj).trans hcard
  let x := X.orderEmbOfFin hc
  have hx (i : Fin n) : ∃ a ∈ Q, a.1 = x i :=
    Finset.mem_image.mp (Finset.orderEmbOfFin_mem X hc i)
  choose p hp hpx using hx
  exact ⟨p,hp,fun i j hij => by change (p i).1 < (p j).1; rw [hpx,hpx]; exact x.strictMono hij⟩

private theorem strict_vector_four {p : Fin 8 → ℝ × ℝ}
    (hp : StrictMono fun j => (p j).1) {a b c d : Fin 8}
    (h1 : a < b) (h2 : b < c) (h3 : c < d) :
    StrictMono (fun j : Fin 4 => (p (![a,b,c,d] j)).1) := by
  intro i j hij
  apply hp
  fin_cases i <;> fin_cases j <;> simp_all <;> omega

private theorem strict_vector_five {p : Fin 8 → ℝ × ℝ}
    (hp : StrictMono fun j => (p j).1) {a b c d e : Fin 8}
    (h1 : a < b) (h2 : b < c) (h3 : c < d) (h4 : d < e) :
    StrictMono (fun j : Fin 5 => (p (![a,b,c,d,e] j)).1) := by
  intro i j hij
  apply hp
  fin_cases i <;> fin_cases j <;> simp_all <;> omega

private theorem eight_points_pentagon_or_four_cap (Q : Finset (ℝ × ℝ))
    (hcard : Q.card = 8) (hinj : Set.InjOn Prod.fst (Q : Set (ℝ × ℝ)))
    (hgp : GP Q) (hno : ¬ ∃ D ⊆ Q, D.card = 4 ∧ IsCap D) :
    ∃ Y ⊆ Q, Y.card = 5 ∧ MixedFree Y := by
  obtain ⟨p, hp, hx⟩ := indexed_position hcard hinj
  let s (a b c : Fin 8) : Bool := decide (0 < orient (p a) (p b) (p c))
  have hq a b c d hab hbc hcd : Quad (s a b c) (s a b d) (s a c d) (s b c d) :=
    orientation_quad (hx hab) (hx hbc) (hx hcd)
  have hc a b c d (hab : a < b) (hbc : b < c) (hcd : c < d) :
      s a b c = true ∨ s b c d = true := by
    by_contra! hh
    have hneg a b c (ha : a < b) (hb : b < c) (hn : s a b c ≠ true) :
        orient (p a) (p b) (p c) < 0 := by
      have hle : orient (p a) (p b) (p c) ≤ 0 := by simpa [s] using hn
      exact lt_of_le_of_ne hle (hgp _ (hp _) _ (hp _) _ (hp _) (hx ha) (hx hb))
    let g : Fin 4 → ℝ × ℝ := fun i => p (![a,b,c,d] i)
    have hg : StrictMono (fun i => (g i).1) := strict_vector_four hx hab hbc hcd
    have hin : Function.Injective g := fun i j he => hg.injective (congrArg Prod.fst he)
    exact hno ⟨Finset.univ.image g, fun _ hz => by
      obtain ⟨i,_,rfl⟩ := Finset.mem_image.mp hz
      exact hp _, by simp [Finset.card_image_of_injective _ hin],
      fixed_four_cap g hg (hneg _ _ _ hab hbc hh.1) (hneg _ _ _ hbc hcd hh.2)⟩
  obtain ⟨a,b,c,d,e,hab,hbc,hcd,hde,hPent⟩ := abstract_five s hq hc
  let g : Fin 5 → ℝ × ℝ := fun i => p (![a,b,c,d,e] i)
  have hg : StrictMono (fun i => (g i).1) := strict_vector_five hx hab hbc hcd hde
  have hin : Function.Injective g := fun i j he => hg.injective (congrArg Prod.fst he)
  exact ⟨Finset.univ.image g, fun _ hz => by
    obtain ⟨i,_,rfl⟩ := Finset.mem_image.mp hz
    exact hp _, by simp [Finset.card_image_of_injective _ hin], fixed_five_mixedfree g hg hPent⟩

end OMA.Erdos107PentagonCombined

namespace OMA.R_Erdos107_erdos_107_R1_H1_R2_H2_R2

open Finset
open scoped Classical
open OMA.E107CapSizeCombined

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


/-- The finite 16-point case. -/
def H1 : Prop :=
  ∀ Q : Finset (ℝ × ℝ), Q.card = 16 → Set.InjOn Prod.fst (Q : Set (ℝ × ℝ)) →
    GP Q → (¬ ∃ D ⊆ Q, D.card = 5 ∧ IsCap D) →
    (∃ D ⊆ Q, D.card = 3 ∧ IsCap D) →
    ∃ Y ⊆ Q, Y.card = 6 ∧ MixedFree Y

/-- For at least seven vertices, it suffices to treat the configurations with a
cap of size at least 2 + floor(7(n-2)/24), but no cap of size n-1. -/
def H2 : Prop :=
  ∀ n : ℕ, 7 ≤ n → ∀ Q : Finset (ℝ × ℝ), Q.card = 2^(n-2) →
    Set.InjOn Prod.fst (Q : Set (ℝ × ℝ)) → GP Q →
    (¬ ∃ D ⊆ Q, D.card = n-1 ∧ IsCap D) →
    (∃ D ⊆ Q, D.card = 7*(n-2)/24+2 ∧ IsCap D) →
    ∃ Y ⊆ Q, Y.card = n ∧ MixedFree Y

theorem main : H1 → H2 → OMA.R_Erdos107_erdos_107_R1_H1_R2.H2 := by
  intro h1 h2 n hn Q hc hi hg hcap
  by_cases he : n = 5
  · subst n
    exact OMA.Erdos107PentagonCombined.eight_points_pentagon_or_four_cap Q hc hi hg hcap
  · rcases cup_or_required_cap hn hc hi hg with ⟨Y,hY,hy,hcup⟩ | hD
    · exact ⟨Y,hY,hy,IsCup.mixedFree hcup⟩
    · by_cases h6 : n = 6
      · subst n
        exact h1 Q hc hi hg hcap hD
      · exact h2 n (by omega) Q hc hi hg hcap hD

end OMA.R_Erdos107_erdos_107_R1_H1_R2_H2_R2
