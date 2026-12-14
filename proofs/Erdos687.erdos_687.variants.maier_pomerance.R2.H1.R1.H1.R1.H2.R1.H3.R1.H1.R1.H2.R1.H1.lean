import OMAReductions.R_Erdos687_erdos_687_variants_maier_pomerance_R2_H1_R1_H1_R1_H2_R1_H3_R1_H1_R1_H2_R1

/-! # Prefix admission and residual gap under disjoint extension -/


open Filter Finset Real
open scoped Classical

theorem OMA.solution : OMA.R_Erdos687_erdos_687_variants_maier_pomerance_R2_H1_R1_H1_R1_H2_R1_H3_R1_H1_R1_H2_R1.H1 := by
  classical
  intro P Y w hY hP
  dsimp only
  intro u hu hne he
  ext s
  simp only [mem_filter,mem_powerset]
  apply and_congr_right
  intro hs
  have hus := mem_powerset.1 (mem_filter.1 hu).1
  have hsu : ∀ p∈s, p < u.min' hne := fun p hp => (mem_filter.1 (hs hp)).2
  have hsP : s ⊆ P := fun _ hp => (mem_filter.1 (hs hp)).1
  have hd : Disjoint u s := disjoint_left.2 fun p hpu hps =>
    (not_lt_of_ge (u.min'_le p hpu)) (hsu p hps)
  have upper (p : ℕ) (hpu : p∈u) :
      (u∪s).filter (p ≤ ·) = u.filter (p ≤ ·) := by
    ext q
    simp only [mem_filter,mem_union]
    constructor
    · rintro ⟨hq,hpq⟩
      refine ⟨hq.resolve_right (fun h => (not_lt_of_ge hpq)
        ((hsu q h).trans_le (u.min'_le p hpu))),hpq⟩
    · grind
  have lower (p : ℕ) (hps : p∈s) :
      (u∪s).filter (p ≤ ·) = u ∪ s.filter (p ≤ ·) := by
    ext q
    simp only [mem_filter,mem_union]
    constructor
    · grind
    · rintro (hu' | ⟨hs',hle⟩)
      · exact ⟨Or.inl hu',((hsu p hps).trans_le (u.min'_le q hu')).le⟩
      · exact ⟨Or.inr hs',hle⟩
  have hEven (v : Finset ℕ) (hv : v⊆s) :
      Even (u∪v).card ↔ Even v.card := by
    rw [card_union_of_disjoint (hd.mono_right hv),Nat.even_add]
    simp [he]
  have hn (p : ℕ) (hp : p∈P) : (p:ℝ) ≠ 0 := by exact_mod_cast (hP p hp).ne'
  have gap (v : Finset ℕ) (hv : v⊆s) :
      log (Y/(∏ q∈u∪v,(q:ℝ)))/log w+2-1/100 =
        log (Y/(∏ q∈u,(q:ℝ)))/log w+2-1/100-∑ q∈v,log (q:ℝ)/log w := by
    have hu0 := prod_ne_zero_iff.2 (fun p hp => hn p (hus hp))
    have hv0 := prod_ne_zero_iff.2 (fun p hp => hn p (hsP (hv hp)))
    rw [prod_union (hd.mono_right hv),log_div hY.ne' (mul_ne_zero hu0 hv0),
      log_mul hu0 hv0,log_div hY.ne' hu0,log_prod (fun p hp => hn p (hsP (hv hp))),
      ← sum_div]
    ring
  constructor
  · intro hh p hp hev
    have v := hh.2 p (mem_union_right _ hp)
    rw [lower p hp] at v
    have hs' := filter_subset (p ≤ ·) s
    simpa only [gap _ hs'] using v ((hEven _ hs').2 hev)
  · intro hh
    refine ⟨union_subset hus hsP,?_⟩
    intro p hp
    rcases mem_union.1 hp with hup | hsp
    · grind
    · aesop
