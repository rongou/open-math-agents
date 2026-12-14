import OMAReductions.R_arxiv_2604_14639_R1_H3_R2_H2_R2

namespace OMA.R_arxiv_2604_14639_R1_H3_R2_H2_R2_H2_R1

open OMA.S_arxiv_2604_14639

def H1 : Prop :=
  ∀ l a m r s : ℕ,
    0 < l → 0 < a → r < s →
    x m l a r = x m l a s →
    (∑ i ∈ Finset.range (r + 1), (r.choose i * a ^ i) ^ l) ≡
      (∑ i ∈ Finset.range (s + 1), (s.choose i * a ^ i) ^ l) [MOD a ^ (l * (r + 1))]

def H2 : Prop :=
  ∀ l a m r s : ℕ,
    0 < l → 0 < a → 5 ≤ m →
    (a * m + a + 2) / (2 * a + 1) ≤ r + 1 →
    r ≤ (a * m + a + 2) / (2 * a + 1) + 1 →
    (a * m + a + 2) / (2 * a + 1) ≤ s + 1 →
    s ≤ (a * m + a + 2) / (2 * a + 1) + 1 →
    r < s →
    (∑ i ∈ Finset.range (r + 1), (r.choose i * a ^ i) ^ l) ≡
      (∑ i ∈ Finset.range (s + 1), (s.choose i * a ^ i) ^ l) [MOD a ^ (l * (r + 1))] →
    x m l a r = x m l a s →
    ∃ t : ℕ,
      (a * m + a + 2) / (2 * a + 1) ≤ t + 1 ∧
      t ≤ (a * m + a + 2) / (2 * a + 1) + 1 ∧
      x m l a r < x m l a t

theorem main : H1 → H2 → OMA.R_arxiv_2604_14639_R1_H3_R2_H2_R2.H2 := by
  intro h1 h2 l a m hl ha hm
  have h2' := h2 l a m
  generalize hq : (a * m + a + 2) / (2 * a + 1) = q at h2' ⊢
  let w := Finset.Icc (q - 1) (q + 1)
  have hw : ∀ t : ℕ, t ∈ w ↔ q ≤ t + 1 ∧ t ≤ q + 1 := by
    intro t
    change t ∈ Finset.Icc (q - 1) (q + 1) ↔ q ≤ t + 1 ∧ t ≤ q + 1
    rw [Finset.mem_Icc]
    omega
  have hne : w.Nonempty := by
    refine ⟨q, ?_⟩
    change q ∈ Finset.Icc (q - 1) (q + 1)
    rw [Finset.mem_Icc]
    omega
  obtain ⟨r, hr, hmax⟩ := w.exists_max_image (fun t => x m l a t) hne
  have hrw : q ≤ r + 1 ∧ r ≤ q + 1 := (hw r).mp hr
  refine ⟨r, hrw.1, hrw.2, ?_⟩
  intro s hs₁ hs₂ hsr
  have hsw : q ≤ s + 1 ∧ s ≤ q + 1 := ⟨hs₁, hs₂⟩
  have hs : s ∈ w := (hw s).mpr hsw
  have hle : x m l a s ≤ x m l a r := hmax s hs
  refine lt_of_le_of_ne hle ?_
  intro heq
  rcases lt_or_gt_of_ne hsr with hlt | hgt
  · have hmod := h1 l a m s r hl ha hlt heq
    obtain ⟨t, ht1, ht2, ht⟩ := h2' s r hl ha hm hsw.1 hsw.2 hrw.1 hrw.2 hlt hmod heq
    have htmax : x m l a t ≤ x m l a r := hmax t ((hw t).mpr ⟨ht1, ht2⟩)
    rw [heq] at ht
    exact (not_lt_of_ge htmax) ht
  · have hmod := h1 l a m r s hl ha hgt heq.symm
    obtain ⟨t, ht1, ht2, ht⟩ := h2' r s hl ha hm hrw.1 hrw.2 hsw.1 hsw.2 hgt hmod heq.symm
    have htmax : x m l a t ≤ x m l a r := hmax t ((hw t).mpr ⟨ht1, ht2⟩)
    exact (not_lt_of_ge htmax) ht

end OMA.R_arxiv_2604_14639_R1_H3_R2_H2_R2_H2_R1
