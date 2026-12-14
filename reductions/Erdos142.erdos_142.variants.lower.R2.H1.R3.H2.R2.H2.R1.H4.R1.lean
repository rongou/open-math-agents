import OMAReductions.R_Erdos142_erdos_142_variants_lower_R2_H1_R3_H2_R2_H2_R1

/-! Interval bounds and their transfer to the progression hypotheses in `H4`. -/

namespace OMA.R_Erdos142_erdos_142_variants_lower_R2_H1_R3_H2_R2_H2_R1_H4_R1

open Filter Real Finset Erdos142
open OMA.R_Erdos142_erdos_142_variants_lower_R2_H1_R3_H2_R2_H2_R1 (apFree_iff)

private theorem card_le_interval {k p : ℕ} (hk : 1 < k) (hp : p.Prime)
    (E : Finset (ZMod p))
    (hfree : ¬ ∃ a d : ZMod p, d ≠ 0 ∧
      ∀ i : ℕ, i < k → a + (i : ZMod p) * d ∈ E) :
    E.card ≤ r k p := by
  letI : NeZero p := ⟨hp.ne_zero⟩
  let S : Finset ℕ := E.image (fun x => x.val + 1)
  have hsub : S ⊆ Finset.Icc 1 p := by
    intro n hn
    change n ∈ E.image (fun x : ZMod p => x.val + 1) at hn
    obtain ⟨x, _, rfl⟩ := Finset.mem_image.mp hn
    have hx := ZMod.val_lt x
    exact Finset.mem_Icc.mpr ⟨by omega, by omega⟩
  have hcard : S.card = E.card := by
    apply Finset.card_image_of_injective
    intro x y h
    have hv : x.val = y.val := Nat.add_right_cancel h
    simpa only [ZMod.natCast_zmod_val] using
      congrArg (fun n : ℕ => (n : ZMod p)) hv
  have hSfree : (S : Set ℕ).IsAPOfLengthFree k := by
    refine (apFree_iff hk).mpr ?_
    rintro ⟨a, d, hd, hmem⟩
    have ha : 1 ≤ a := by
      simpa using (Finset.mem_Icc.mp (hsub (hmem 0 (by omega)))).1
    have had : a + d ≤ p := by
      simpa using (Finset.mem_Icc.mp (hsub (hmem 1 (by omega)))).2
    have hdlt : d < p := by omega
    apply hfree
    refine ⟨(a : ZMod p) - 1, (d : ZMod p), ?_, ?_⟩
    · intro hz
      have hv := congrArg ZMod.val hz
      rw [ZMod.val_natCast_of_lt hdlt] at hv
      exact (Nat.ne_of_gt hd) (by simpa using hv)
    · intro i hi
      have hsi : a + i * d ∈ E.image (fun x : ZMod p => x.val + 1) :=
        hmem i hi
      obtain ⟨x, hx, he⟩ := Finset.mem_image.mp hsi
      have hcast : x + 1 = (a : ZMod p) + (i : ZMod p) * (d : ZMod p) := by
        simpa only [Nat.cast_add, Nat.cast_mul, Nat.cast_one, ZMod.natCast_zmod_val]
          using congrArg (fun n : ℕ => (n : ZMod p)) he
      have hterm : (a : ZMod p) - 1 + (i : ZMod p) * (d : ZMod p) = x := by
        calc
          _ = (a : ZMod p) + (i : ZMod p) * (d : ZMod p) - 1 := by ring
          _ = x := by rw [← hcast, add_sub_cancel_right]
      simpa only [hterm] using hx
  let counts : Set ℕ := {m | ∃ T : Finset ℕ, ∃ _ : T ⊆ Finset.Icc 1 p,
    ∃ _ : (T : Set ℕ).IsAPOfLengthFree k, T.card = m}
  have hb : BddAbove counts := by
    refine ⟨p, ?_⟩
    rintro _ ⟨T, hT, _, rfl⟩
    simpa using Finset.card_le_card hT
  rw [← hcard]
  change S.card ≤ sSup counts
  exact le_csSup hb ⟨S, hsub, hSfree, rfl⟩

private theorem cyclic_of_interval {k : ℕ} (hk : 1 < k) {s : ℝ}
    (hbound : ∀ᶠ N : ℕ in atTop,
      (r k N : ℝ) ≤ (N : ℝ) * exp (-(log (log (N : ℝ)) ^ (1 + s)))) :
    ∀ᶠ p : ℕ in atTop, p.Prime → ∀ E : Finset (ZMod p),
      (¬ ∃ a d : ZMod p, d ≠ 0 ∧
        ∀ i : ℕ, i < k → a + (i : ZMod p) * d ∈ E) →
      (E.card : ℝ) ≤ (p : ℝ) * exp (-(log (log (p : ℝ)) ^ (1 + s))) := by
  filter_upwards [hbound] with p hN hp E hfree
  have hcard : (E.card : ℝ) ≤ (r k p : ℝ) := by
    exact_mod_cast card_le_interval hk hp E hfree
  exact hcard.trans hN

def H1 : Prop :=
  ∃ s : ℝ, 0 < s ∧ s ≤ 1 ∧ ∀ᶠ N : ℕ in atTop,
    (r 7 N : ℝ) ≤ (N : ℝ) * exp (-(log (log (N : ℝ)) ^ (1 + s)))

def H2 : Prop :=
  ∀ k : ℕ, 7 ≤ k → ∃ B : ℝ, 1 < B ∧
    ∀ s : ℝ, 0 < s → s ≤ 1 → ∀ᶠ N : ℕ in atTop,
      (r k N : ℝ) ≤ (N : ℝ) * exp (-(log (log (N : ℝ)) ^ (1 + s))) →
      (r (k + 1) N : ℝ) ≤ (N : ℝ) * exp (-(log (log (N : ℝ)) ^ (1 + s / B)))

theorem main : H1 → H2 →
    OMA.R_Erdos142_erdos_142_variants_lower_R2_H1_R3_H2_R2_H2_R1.H4 := by
  intro hbase hstep
  have hshift (n : ℕ) :
      ∃ s : ℝ, 0 < s ∧ s ≤ 1 ∧ ∀ᶠ N : ℕ in atTop,
        (r (7 + n) N : ℝ) ≤ (N : ℝ) * exp (-(log (log (N : ℝ)) ^ (1 + s))) := by
    induction n with
    | zero => exact hbase
    | succ n ih =>
        obtain ⟨s, hs, hs1, hbound⟩ := ih
        obtain ⟨B, hB, hnext⟩ := hstep (7 + n) (by omega)
        have hB0 : 0 < B := lt_trans zero_lt_one hB
        have hsB : s / B ≤ 1 := by
          rw [div_le_iff₀ hB0, one_mul]
          exact hs1.trans hB.le
        refine ⟨s / B, div_pos hs hB0, hsB, ?_⟩
        filter_upwards [hbound, hnext s hs hs1] with N hN hsucc
        simpa only [Nat.add_succ] using hsucc hN
  obtain ⟨s, hs, _, hbase_bound⟩ := hbase
  have h7 := cyclic_of_interval (k := 7) (by decide) hbase_bound
  have hAP : ∀ᶠ q : ℕ in atTop, q.Prime → ∀ E : Finset (ZMod q),
      (q : ℝ) * exp (-(log (log (q : ℝ)) ^ (1 + s))) < (E.card : ℝ) →
      ∃ a d : ZMod q, d ≠ 0 ∧
        ∀ i : ℕ, i < 7 → a + (i : ZMod q) * d ∈ E := by
    filter_upwards [h7] with q hq hp E hE
    by_contra hfree
    exact (not_lt_of_ge (hq hp E hfree)) hE
  unfold OMA.R_Erdos142_erdos_142_variants_lower_R2_H1_R3_H2_R2_H2_R1.H4
  refine ⟨?_, ?_, ?_⟩
  · refine ⟨1 + s, 1, by linarith, one_pos, ?_⟩
    filter_upwards [hAP] with q hq
    intro hp E
    dsimp only
    intro hE _
    obtain ⟨a, d, hd, hmem⟩ := hq hp.out E (by
      simpa only [neg_mul, one_mul] using hE)
    exact ⟨a, d, hd, fun i hi => hmem i (by omega)⟩
  · refine ⟨1 + s, 1, by linarith, one_pos, ?_⟩
    filter_upwards [hAP] with q hq
    intro hp E
    dsimp only
    intro hE _
    obtain ⟨a, d, hd, hmem⟩ := hq hp.out E (by
      simpa only [neg_mul, one_mul] using hE)
    exact ⟨a, d, hd, fun i hi => hmem i (by omega)⟩
  · intro k hk
    rcases hk with rfl | hk
    · refine ⟨1, 1, s, one_pos, one_pos, hs, ?_⟩
      simp only [neg_mul, one_mul]
      filter_upwards [h7] with p hp hprime E hfree
      apply hp hprime E
      rintro ⟨a, d, hd, hmem⟩
      exact hfree ⟨a, d, hd, fun i hi => hmem i (by omega)⟩
    · have he : 7 + (k - 7) = k := by omega
      obtain ⟨t, ht, _, hbound⟩ := hshift (k - 7)
      rw [he] at hbound
      refine ⟨1, 1, t, one_pos, one_pos, ht, ?_⟩
      simpa only [neg_mul, one_mul] using
        (cyclic_of_interval (by omega : 1 < k) hbound)

end OMA.R_Erdos142_erdos_142_variants_lower_R2_H1_R3_H2_R2_H2_R1_H4_R1
