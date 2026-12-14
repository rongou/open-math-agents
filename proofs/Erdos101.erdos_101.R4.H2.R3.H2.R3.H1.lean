import OMAReductions.R_Erdos101_erdos_101_R4_H2_R3_H2_R3

open Finset
open scoped Classical

private lemma one_cut {α β : Type} (V : Finset α) (Q : Finset β)
    (x : α → ℝ) (l r : β → α) (e : ℝ) (he : 0 < e)
    (hv : V.Nonempty) (dense : e * (V.card : ℝ)^2 ≤ Q.card)
    (hl : ∀ q ∈ Q, l q ∈ V) (hr : ∀ q ∈ Q, r q ∈ V)
    (ord : ∀ q ∈ Q, x (l q) < x (r q))
    (inj : Set.InjOn (fun q => (l q, r q)) (Q : Set β)) :
    ∃ s : ℝ, ∃ F ⊆ Q, e^2 / 2 * (V.card : ℝ)^2 ≤ F.card ∧
      ∀ q ∈ F, x (l q) < s ∧ s < x (r q) := by
  classical
  let B := fun b => Q.filter (fun q => r q = b)
  let C := fun v => Q.filter (fun q => x (l q) ≤ x v ∧ x v < x (r q))
  have column (b : α) : (B b).card ^ 2 ≤
      2 * ∑ v ∈ V, ((C v).filter (fun q => r q = b)).card := by
    let P := B b ×ˢ B b
    let f := fun p : β × β => x (l p.1) ≤ x (l p.2)
    have sw : (P.filter (fun p => ¬ f p)).card ≤ (P.filter f).card := by
      apply card_le_card_of_injOn Prod.swap _ Prod.swap_injective.injOn
      intro p hp
      obtain ⟨hm, hn⟩ := mem_filter.mp hp
      obtain ⟨h₁,h₂⟩ := mem_product.mp hm
      exact mem_filter.mpr ⟨mem_product.mpr ⟨h₂,h₁⟩, (le_of_not_ge hn)⟩
    have bound : (P.filter f).card ≤
        (V.sigma (fun v => (C v).filter (fun q => r q = b))).card := by
      apply card_le_card_of_injOn (fun p : β × β => Sigma.mk (l p.2) p.1)
      · intro p hp
        obtain ⟨hm, hle⟩ := mem_filter.mp hp
        obtain ⟨h₁,h₂⟩ := mem_product.mp hm
        obtain ⟨hq, hb⟩ := mem_filter.mp h₁
        obtain ⟨ht, hd⟩ := mem_filter.mp h₂
        exact mem_sigma.mpr ⟨hl _ ht, mem_filter.mpr ⟨mem_filter.mpr
          ⟨hq, hle, hb.symm ▸ hd ▸ ord _ ht⟩, hb⟩⟩
      · intro p hp z hz eq
        have h := Sigma.mk.inj_iff.mp eq
        have get {w : β × β} (hw : w ∈ P.filter f) :=
          mem_filter.mp (mem_product.mp (mem_filter.mp hw).1).2
        exact Prod.ext (eq_of_heq h.2) (inj (get hp).1 (get hz).1
          (Prod.ext h.1 ((get hp).2.trans (get hz).2.symm)))
    rw [card_sigma] at bound
    have parts := card_filter_add_card_filter_not (s := P) f
    have size : P.card = (B b).card ^ 2 := by simp [P, sq]
    omega
  have hsum : ∑ b ∈ V, (B b).card = Q.card :=
    (card_eq_sum_card_fiberwise (f := r) hr).symm
  have hcross (v : α) : ∑ b ∈ V, ((C v).filter (fun q => r q = b)).card = (C v).card :=
    (card_eq_sum_card_fiberwise (f := r) (fun q hq => hr q (mem_filter.mp hq).1)).symm
  have hc := Finset.sum_le_sum (s := V) (fun b _ => column b)
  simp_rw [← Finset.mul_sum] at hc
  rw [Finset.sum_comm] at hc
  simp_rw [hcross] at hc
  have cs : (∑ b ∈ V, (B b).card)^2 ≤ V.card * ∑ b ∈ V, (B b).card^2 :=
    sq_sum_le_card_mul_sum_sq
  rw [hsum] at cs
  have total := cs.trans (Nat.mul_le_mul_left V.card hc)
  obtain ⟨v,hv',hmax⟩ := V.exists_max_image (fun v => (C v).card) hv
  have upper := Finset.sum_le_sum (s := V) hmax
  simp only [sum_const, smul_eq_mul] at upper
  have hn : 0 < (V.card : ℝ) := by exact_mod_cast card_pos.mpr hv
  have big : (Q.card : ℝ)^2 ≤ V.card * (2 * (V.card * ((C v).card : ℝ))) := by
    exact_mod_cast total.trans (Nat.mul_le_mul_left _ (Nat.mul_le_mul_left _ upper))
  have large : e^2 / 2 * (V.card : ℝ)^2 ≤ (C v).card := by
    apply le_of_mul_le_mul_right _ (show 0 < 2 * (V.card : ℝ)^2 by positivity)
    nlinarith [sq_le_sq' (by linarith [show 0 ≤ e * (V.card : ℝ)^2 by positivity]) dense]
  let D := ((C v).image (fun q => x (r q)))
  have non : (C v).Nonempty := card_pos.mp (by
    exact_mod_cast (show (0 : ℝ) < (C v).card from lt_of_lt_of_le (by positivity) large))
  have nd : D.Nonempty := non.image _
  have hm : x v < D.min' nd := by
    obtain ⟨q,hq,eq⟩ := mem_image.mp (D.min'_mem nd)
    exact eq ▸ (mem_filter.mp hq).2.2
  refine ⟨(x v + D.min' nd)/2, C v, filter_subset .., large, ?_⟩
  intro q hq
  have lo := (mem_filter.mp hq).2.1
  have hi := D.min'_le _ (mem_image_of_mem (fun q => x (r q)) hq)
  constructor <;> linarith

theorem OMA.solution : OMA.R_Erdos101_erdos_101_R4_H2_R3_H2_R3.H1 := by
  classical
  intro ε he
  let d := ε^2 / 2
  let g := d^2 / 2
  refine ⟨g^2 / 2, by dsimp [g,d]; positivity, 1, ?_⟩
  intro α V x Q hn hd h ab bc cd
  have hv : V.Nonempty := card_pos.mp hn
  obtain ⟨s,A,hA,da,ha⟩ := one_cut V Q x _ _ ε he hv hd
    (fun q hq => (h q hq).1) (fun q hq => (h q hq).2.1)
    (fun q hq => (h q hq).2.2.2.2.1) ab
  obtain ⟨t,B,hB,db,hb⟩ := one_cut V A x _ _ d (by dsimp [d]; positivity) hv da
    (fun q hq => (h q (hA hq)).2.1) (fun q hq => (h q (hA hq)).2.2.1)
    (fun q hq => (h q (hA hq)).2.2.2.2.2.1) (bc.mono hA)
  have sub := hB.trans hA
  obtain ⟨u,F,hF,df,hf⟩ := one_cut V B x _ _ g (by dsimp [g,d]; positivity) hv db
    (fun q hq => (h q (sub hq)).2.2.1) (fun q hq => (h q (sub hq)).2.2.2.1)
    (fun q hq => (h q (sub hq)).2.2.2.2.2.2) (cd.mono sub)
  exact ⟨s,t,u,F,hF.trans sub,df,fun q hq =>
    ⟨(ha q (hB (hF hq))).1, (ha q (hB (hF hq))).2, (hb q (hF hq)).1,
      (hb q (hF hq)).2, hf q hq⟩⟩
