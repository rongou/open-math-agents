import OMAReductions.R_Erdos101_erdos_101_R10_H2_R3_H2_R2

/-! The interval counting argument uses @sn31122 (#76355) and the three-cut assembly in #86018.H1 and #88482. The direct spherical application uses the projection of @bennybuoy (#92199) and north_plane_unique_of_two_sphere_pts from R10. -/
open EuclideanGeometry Finset
open scoped Classical
namespace SphereCuts
private theorem cut :
∀ c : ℝ, 0 < c → ∃ δ : ℝ, 0 < δ ∧ ∃ N : ℕ,
    ∀ (α β : Type) (V : Finset α) (x : α → ℝ) (A : Finset β) (e : β → α × α),
      N ≤ V.card → Set.InjOn x (V : Set α) → c * (V.card : ℝ)^2 ≤ A.card →
      Set.InjOn e (A : Set β) →
      (∀ a ∈ A, (e a).1 ∈ V ∧ (e a).2 ∈ V ∧ x (e a).1 < x (e a).2) →
      ∃ t : ℝ, δ * (V.card : ℝ)^2 ≤
        (A.filter fun a => x (e a).1 < t ∧ t < x (e a).2).card := by
  intro δ hδ
  let m : ℕ := Nat.ceil (8 / δ) + 1
  have hm_pos : 0 < m := Nat.succ_pos _
  have hm_ge : (8 : ℝ) / δ ≤ (m : ℝ) := by
    have h1 : 8 / δ ≤ (Nat.ceil (8 / δ) : ℝ) := Nat.le_ceil _
    have h2 : (Nat.ceil (8 / δ) : ℝ) ≤ (m : ℝ) := by
      dsimp only [m]; push_cast; linarith
    exact h1.trans h2
  have hm_real_pos : (0 : ℝ) < (m : ℝ) := Nat.cast_pos.2 hm_pos
  have h8_le : (8 : ℝ) ≤ δ * (m : ℝ) := by
    have h := (div_le_iff₀ hδ).1 hm_ge
    linarith
  let ε : ℝ := δ / (2 * (2 : ℝ) ^ m)
  have hε_pos : 0 < ε := by dsimp only [ε]; positivity
  refine ⟨ε, hε_pos, 4 * m, ?_⟩
  intro P B V u A e hN hu hdense he hEnds
  set n : ℕ := V.card with hn_def
  have hn_pos : 0 < n := by omega
  have hn_real_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.2 hn_pos
  let rk : P → ℕ := fun p => (V.filter (fun q => u q < u p)).card
  have hrk_lt : ∀ p ∈ V, rk p < n := by
    intro p hp
    dsimp only [rk]
    rw [hn_def]
    refine card_lt_card ?_
    rw [ssubset_iff_subset_ne]
    refine ⟨filter_subset _ V, ?_⟩
    intro heq
    have : p ∈ V.filter (fun q => u q < u p) := by rw [heq]; exact hp
    exact lt_irrefl (u p) (mem_filter.1 this).2
  have hrk_mono : ∀ p ∈ V, ∀ q ∈ V, u p < u q → rk p < rk q := by
    intro p hp q hq hpq
    dsimp only [rk]
    refine card_lt_card ?_
    rw [ssubset_iff_subset_ne]
    refine ⟨fun x hx => ?_, ?_⟩
    · have hxf := mem_filter.1 hx
      exact mem_filter.2 ⟨hxf.1, hxf.2.trans hpq⟩
    · intro heq
      have hpmem : p ∈ V.filter (fun x => u x < u q) := mem_filter.2 ⟨hp, hpq⟩
      rw [← heq] at hpmem
      exact lt_irrefl (u p) (mem_filter.1 hpmem).2
  have hrk_lt_iff : ∀ p ∈ V, ∀ q ∈ V, rk p < rk q ↔ u p < u q := by
    intro p hp q hq
    refine ⟨fun hlt => ?_, hrk_mono p hp q hq⟩
    rcases lt_trichotomy (u p) (u q) with h | h | h
    · exact h
    · exfalso
      have hpq : p = q := hu hp hq h
      subst hpq
      exact lt_irrefl _ hlt
    · exfalso
      exact lt_asymm hlt (hrk_mono q hq p hp h)
  have hrk_inj : Set.InjOn rk (V : Set P) := by
    intro p hp q hq heq
    rcases lt_trichotomy (u p) (u q) with h | h | h
    · exact absurd heq (ne_of_lt (hrk_mono p hp q hq h))
    · exact hu hp hq h
    · exact absurd heq (ne_of_gt (hrk_mono q hq p hp h))
  let blk : P → Fin m := fun p =>
    if hp : p ∈ V then
      ⟨(rk p * m) / n, (Nat.div_lt_iff_lt_mul hn_pos).2
        (by rw [Nat.mul_comm m n]; exact Nat.mul_lt_mul_of_pos_right (hrk_lt p hp) hm_pos)⟩
    else ⟨0, hm_pos⟩
  have hblk_val : ∀ p ∈ V, (blk p).val = (rk p * m) / n := by
    intro p hp
    simp [blk, hp]
  have hblk_lt_u : ∀ p ∈ V, ∀ q ∈ V, blk p < blk q → u p < u q := by
    intro p hp q hq hlt
    rw [← hrk_lt_iff p hp q hq]
    have hv : (rk p * m) / n < (rk q * m) / n := by
      simpa [Fin.lt_def, hblk_val p hp, hblk_val q hq] using hlt
    by_contra hge
    push Not at hge
    have hdiv : (rk q * m) / n ≤ (rk p * m) / n :=
      Nat.div_le_div_right (Nat.mul_le_mul_right m hge)
    omega
  let blkSet : Fin m → Finset P := fun r => V.filter (fun p => blk p = r)
  have hblk_card : ∀ r : Fin m, (blkSet r).card ≤ n / m + 1 := by
    intro r
    by_cases hne : (blkSet r).Nonempty
    · have himg_ne : ((blkSet r).image rk).Nonempty := hne.image rk
      let k0 : ℕ := ((blkSet r).image rk).min' himg_ne
      have hk0_mem : k0 ∈ (blkSet r).image rk := min'_mem _ himg_ne
      obtain ⟨p0, hp0, hrk0⟩ := mem_image.1 hk0_mem
      have hp0V : p0 ∈ V := (mem_filter.1 hp0).1
      have hp0b : (rk p0 * m) / n = r.val := by
        rw [← hblk_val p0 hp0V, (mem_filter.1 hp0).2]
      have hsub : (blkSet r).image rk ⊆ Finset.Icc k0 (k0 + n / m) := by
        intro k hk
        obtain ⟨p, hp, rfl⟩ := mem_image.1 hk
        have hpV : p ∈ V := (mem_filter.1 hp).1
        have hpb : (rk p * m) / n = r.val := by
          rw [← hblk_val p hpV, (mem_filter.1 hp).2]
        have hle : k0 ≤ rk p := min'_le _ _ hk
        have hlo : r.val * n ≤ k0 * m := by
          rw [← hrk0]
          have := Nat.div_mul_le_self (rk p0 * m) n
          rw [hp0b] at this
          exact this
        have hhi : rk p * m < (r.val + 1) * n := by
          have := Nat.lt_mul_div_succ (rk p * m) hn_pos
          rw [hpb] at this
          linarith
        have hdiff : (rk p - k0) * m < n := by
          have h1 : rk p * m - k0 * m < n := by
            have : (r.val + 1) * n = r.val * n + n := by ring
            omega
          rwa [Nat.sub_mul]
        have hquot : rk p - k0 ≤ n / m := by
          have hlt' : rk p - k0 < n / m + 1 := by
            by_contra hge
            push Not at hge
            have hmul : (n / m + 1) * m ≤ (rk p - k0) * m := Nat.mul_le_mul_right m hge
            have hlt2 : n < (n / m + 1) * m := by
              have := Nat.lt_mul_div_succ n hm_pos
              linarith
            omega
          omega
        exact mem_Icc.2 ⟨hle, by omega⟩
      have hinj_r : Set.InjOn rk (blkSet r : Set P) :=
        hrk_inj.mono (coe_subset.2 (filter_subset _ V))
      calc
        (blkSet r).card = ((blkSet r).image rk).card := (card_image_of_injOn hinj_r).symm
        _ ≤ (Finset.Icc k0 (k0 + n / m)).card := card_le_card hsub
        _ = n / m + 1 := by rw [Nat.card_Icc, Nat.add_assoc]; exact Nat.add_sub_cancel_left k0 (n / m + 1)
    · rw [not_nonempty_iff_eq_empty.1 hne, card_empty]
      exact Nat.zero_le _
  let pairs : Finset (P × P) := (V ×ˢ V).filter (fun z => z.1 ≠ z.2 ∧ blk z.1 = blk z.2)
  have hpairs_le : pairs.card ≤ m * (n / m + 1) ^ 2 := by
    have hsub : pairs ⊆ univ.biUnion (fun r : Fin m => blkSet r ×ˢ blkSet r) := by
      intro z hz
      have hzf := mem_filter.1 hz
      have hzp := mem_product.1 hzf.1
      refine mem_biUnion.2 ⟨blk z.1, mem_univ _, mem_product.2 ⟨?_, ?_⟩⟩
      · exact mem_filter.2 ⟨hzp.1, rfl⟩
      · exact mem_filter.2 ⟨hzp.2, hzf.2.2.symm⟩
    calc
      pairs.card ≤ (univ.biUnion (fun r : Fin m => blkSet r ×ˢ blkSet r)).card :=
        card_le_card hsub
      _ ≤ ∑ r : Fin m, (blkSet r ×ˢ blkSet r).card := card_biUnion_le
      _ = ∑ r : Fin m, (blkSet r).card * (blkSet r).card := by
        refine sum_congr rfl fun r _ => card_product _ _
      _ ≤ ∑ _r : Fin m, (n / m + 1) ^ 2 := by
        refine sum_le_sum fun r _ => ?_
        rw [sq]
        exact Nat.mul_le_mul (hblk_card r) (hblk_card r)
      _ = m * (n / m + 1) ^ 2 := by simp
  let φ (a : B) : Finset (Fin m) := {blk (e a).1, blk (e a).2}
  let good := A.filter fun a => blk (e a).1 ≠ blk (e a).2
  let bad := A.filter fun a => ¬ blk (e a).1 ≠ blk (e a).2
  have hbad_le_pairs : bad.card ≤ pairs.card := by
    apply card_le_card_of_injOn e
    · intro a ha
      obtain ⟨ha,hb⟩ := mem_filter.1 ha
      obtain ⟨h1,h2,h3⟩ := hEnds a ha
      exact mem_filter.2 ⟨mem_product.2 ⟨h1,h2⟩,fun h => h3.ne (congrArg u h),not_not.1 hb⟩
    · exact he.mono (coe_subset.2 (filter_subset ..))
  have hbad_real : (bad.card : ℝ) ≤ (δ / 2) * (n : ℝ) ^ 2 := by
    have h1 : (bad.card : ℝ) ≤ (m : ℝ) * ((n / m : ℕ) + 1 : ℝ) ^ 2 := by
      have hnat : bad.card ≤ m * (n / m + 1) ^ 2 := hbad_le_pairs.trans hpairs_le
      exact_mod_cast hnat
    have hdiv_le : ((n / m : ℕ) : ℝ) ≤ (n : ℝ) / (m : ℝ) := by
      rw [le_div_iff₀ hm_real_pos]
      exact_mod_cast Nat.div_mul_le_self n m
    have h1_le : (1 : ℝ) ≤ (n : ℝ) / (4 * (m : ℝ)) := by
      rw [one_le_div (by positivity)]
      exact_mod_cast hN
    have hsum_le : ((n / m : ℕ) + 1 : ℝ) ≤ (5 / 4 : ℝ) * ((n : ℝ) / (m : ℝ)) := by
      have : (n : ℝ) / (4 * (m : ℝ)) = (1 / 4 : ℝ) * ((n : ℝ) / (m : ℝ)) := by ring
      linarith
    have hsq_le : ((n / m : ℕ) + 1 : ℝ) ^ 2 ≤ (25 / 16 : ℝ) * ((n : ℝ) / (m : ℝ)) ^ 2 := by
      have hnn : (0 : ℝ) ≤ ((n / m : ℕ) + 1 : ℝ) := by positivity
      have hsq := pow_le_pow_left₀ hnn hsum_le 2
      have hring : ((5 / 4 : ℝ) * ((n : ℝ) / (m : ℝ))) ^ 2 =
          (25 / 16 : ℝ) * ((n : ℝ) / (m : ℝ)) ^ 2 := by ring
      linarith
    have h2 : (m : ℝ) * ((n / m : ℕ) + 1 : ℝ) ^ 2 ≤ (2 : ℝ) * (n : ℝ) ^ 2 / (m : ℝ) := by
      have hmul := mul_le_mul_of_nonneg_left hsq_le hm_real_pos.le
      have hsimp : (m : ℝ) * ((25 / 16 : ℝ) * ((n : ℝ) / (m : ℝ)) ^ 2) =
          (25 / 16 : ℝ) * ((n : ℝ) ^ 2 / (m : ℝ)) := by
        field_simp [hm_real_pos.ne']
      have hnn2 : (0 : ℝ) ≤ (n : ℝ) ^ 2 / (m : ℝ) := by positivity
      have : (25 / 16 : ℝ) * ((n : ℝ) ^ 2 / (m : ℝ)) ≤ (2 : ℝ) * (n : ℝ) ^ 2 / (m : ℝ) := by
        have : (2 : ℝ) * (n : ℝ) ^ 2 / (m : ℝ) = (2 : ℝ) * ((n : ℝ) ^ 2 / (m : ℝ)) := by ring
        nlinarith
      linarith
    have h3 : (2 : ℝ) * (n : ℝ) ^ 2 / (m : ℝ) ≤ (δ / 2) * (n : ℝ) ^ 2 := by
      rw [div_le_iff₀ hm_real_pos]
      have hnn : (0 : ℝ) ≤ (n : ℝ) ^ 2 := sq_nonneg _
      nlinarith
    exact h1.trans (h2.trans h3)
  have hgood_real : (δ / 2) * (n : ℝ) ^ 2 ≤ (good.card : ℝ) := by
    have hsplit : good.card + bad.card = A.card := card_filter_add_card_filter_not _
    have hsplitR : (good.card : ℝ) + (bad.card : ℝ) = (A.card : ℝ) := by exact_mod_cast hsplit
    linarith
  have hex_S : ∃ S ∈ (univ : Finset (Fin m)).powerset,
      ε * (n : ℝ) ^ 2 ≤ ((good.filter (fun L => φ L = S)).card : ℝ) := by
    by_contra hall
    push Not at hall
    have hsum_eq : ∑ S ∈ (univ : Finset (Fin m)).powerset,
        (good.filter (fun L => φ L = S)).card = good.card :=
      sum_card_fiberwise_eq_card_filter _ _ _ |>.trans (by
        rw [filter_true_of_mem]
        intro L _
        exact mem_powerset.2 (subset_univ _))
    have hsumR : ∑ S ∈ (univ : Finset (Fin m)).powerset,
        ((good.filter (fun L => φ L = S)).card : ℝ) = (good.card : ℝ) := by
      exact_mod_cast hsum_eq
    have hneP : ((univ : Finset (Fin m)).powerset).Nonempty :=
      ⟨∅, mem_powerset.2 (empty_subset _)⟩
    have hlt : ∑ S ∈ (univ : Finset (Fin m)).powerset,
        ((good.filter (fun L => φ L = S)).card : ℝ) <
        ∑ _S ∈ (univ : Finset (Fin m)).powerset, ε * (n : ℝ) ^ 2 :=
      sum_lt_sum_of_nonempty hneP hall
    have hcardP : ((univ : Finset (Fin m)).powerset.card : ℝ) = (2 : ℝ) ^ m := by
      rw [card_powerset, card_univ, Fintype.card_fin]
      push_cast; rfl
    have hrhs : ∑ _S ∈ (univ : Finset (Fin m)).powerset, ε * (n : ℝ) ^ 2 =
        (δ / 2) * (n : ℝ) ^ 2 := by
      rw [sum_const, nsmul_eq_mul, hcardP]
      dsimp only [ε]
      have h2m : (2 : ℝ) ^ m ≠ 0 := by positivity
      field_simp [h2m]
    linarith
  obtain ⟨S, _, hS_card_ge⟩ := hex_S
  have hfib_pos : 0 < (good.filter (fun L => φ L = S)).card := by
    have hposR : (0 : ℝ) < ((good.filter (fun L => φ L = S)).card : ℝ) :=
      lt_of_lt_of_le (by positivity) hS_card_ge
    exact_mod_cast hposR
  obtain ⟨L0, hL0⟩ := card_pos.1 hfib_pos
  have hL0f := mem_filter.1 hL0
  have hS_card : S.card = 2 := by
    rw [← hL0f.2]
    exact card_pair_eq_two_iff.2 (mem_filter.1 hL0f.1).2
  let r : Fin 2 ↪o Fin m := S.orderEmbOfFin hS_card
  have hr (i : Fin 2) := S.orderEmbOfFin_mem hS_card i
  have edge (a : B) (ha : a ∈ good.filter (fun L => φ L = S)) :
      blk (e a).1 = r 0 ∧ blk (e a).2 = r 1 := by
    obtain ⟨hg,hφ⟩ := mem_filter.1 ha
    obtain ⟨hA,hne⟩ := mem_filter.1 hg
    obtain ⟨h1,h2,h3⟩ := hEnds a hA
    have hlt : blk (e a).1 < blk (e a).2 := lt_of_not_ge fun hh =>
      h3.asymm (hblk_lt_u _ h2 _ h1 (lt_of_le_of_ne hh (Ne.symm hne)))
    have rlt := r.strictMono (show (0 : Fin 2) < 1 by decide)
    have hmem (i : Fin 2) : r i = blk (e a).1 ∨ r i = blk (e a).2 := by
      have h : r i ∈ φ a := hφ.symm ▸ hr i
      simpa [φ] using h
    rcases hmem 0 with h | h <;> rcases hmem 1 with k | k
    · exact (rlt.ne (h.trans k.symm)).elim
    · exact ⟨h.symm,k.symm⟩
    · exact ((by simpa [h,k] using rlt : blk (e a).2 < blk (e a).1).asymm hlt).elim
    · exact (rlt.ne (h.trans k.symm)).elim
  let X := (blkSet (r 0)).image u
  let Y := (blkSet (r 1)).image u
  have ends := hEnds L0 (mem_filter.1 hL0f.1).1
  have nzX : X.Nonempty := ⟨_,mem_image_of_mem u (mem_filter.2 ⟨ends.1,(edge L0 hL0).1⟩)⟩
  have nzY : Y.Nonempty := ⟨_,mem_image_of_mem u (mem_filter.2 ⟨ends.2.1,(edge L0 hL0).2⟩)⟩
  have gap : X.max' nzX < Y.min' nzY := by
    obtain ⟨p,hp,hp'⟩ := mem_image.1 (X.max'_mem nzX)
    obtain ⟨q,hq,hq'⟩ := mem_image.1 (Y.min'_mem nzY)
    rw [← hp',← hq']
    apply hblk_lt_u _ (mem_filter.1 hp).1 _ (mem_filter.1 hq).1
    rw [(mem_filter.1 hp).2,(mem_filter.1 hq).2]
    exact r.strictMono (by decide)
  refine ⟨(X.max' nzX + Y.min' nzY)/2,hS_card_ge.trans ?_⟩
  exact_mod_cast card_le_card (show good.filter (fun L => φ L = S) ⊆ A.filter _ from by
    intro a ha
    have hA := (mem_filter.1 (mem_filter.1 ha).1).1
    have h1 := X.le_max' (u (e a).1) (mem_image_of_mem u (mem_filter.2 ⟨(hEnds a hA).1,(edge a ha).1⟩))
    have h2 := Y.min'_le (u (e a).2) (mem_image_of_mem u (mem_filter.2 ⟨(hEnds a hA).2.1,(edge a ha).2⟩))
    exact mem_filter.2 ⟨hA,by linarith,by linarith⟩)

private theorem cutFamily :
  ∀ c : ℝ, 0 < c → ∃ d : ℝ, 0 < d ∧ ∃ M : ℕ,
    ∀ (α β : Type) (V : Finset α) (T : Finset β) (x : α → ℝ) (a b : β → α),
      M ≤ V.card → Set.InjOn x (V : Set α) → c * (V.card : ℝ)^2 ≤ T.card →
      (∀ q ∈ T, a q ∈ V ∧ b q ∈ V ∧ x (a q) < x (b q)) →
      Set.InjOn (fun q => (a q, b q)) (T : Set β) →
      ∃ u : ℝ, ∃ R ⊆ T, d * (V.card : ℝ)^2 ≤ R.card ∧
        ∀ q ∈ R, x (a q) < u ∧ u < x (b q) := by
  intro c hc
  obtain ⟨d, hd, M, sweep⟩ := cut c hc
  refine ⟨d, hd, M, ?_⟩
  intro α β V T x a b hN hx hdense hmem hinj
  obtain ⟨u, hu⟩ := sweep α β V x T (fun q => (a q, b q)) hN hx hdense hinj hmem
  exact ⟨u, _, filter_subset _ _, hu, fun q hq => (mem_filter.1 hq).2⟩

private theorem extract :
∀ η : ℝ, 0 < η → ∃ δ : ℝ, 0 < δ ∧ ∃ M : ℕ,
    ∀ (α β : Type) (U : Finset α) (C : Finset β) (I : β → α → Prop) (h : α → ℝ),
      M ≤ U.card → Set.InjOn h (↑U) →
      (∀ n ∈ C, (U.filter (I n)).card = 4) →
      (∀ n ∈ C, ∀ m ∈ C, ∀ u ∈ U, ∀ v ∈ U, u ≠ v →
        I n u → I n v → I m u → I m v → n = m) →
      η * (U.card : ℝ) ^ 2 ≤ C.card →
      ∃ (D : Finset β) (cut : Fin 3 → ℝ), D ⊆ C ∧ δ * (U.card : ℝ) ^ 2 ≤ D.card ∧
        StrictMono cut ∧ ∀ n ∈ D, ∀ i : Fin 3,
          (U.filter (fun u => I n u ∧ h u < cut i)).card = i.val + 1 := by
  intro η hη
  obtain ⟨a, ha, M, first⟩ := cutFamily η hη
  obtain ⟨b, hb, N, second⟩ := cutFamily a ha
  obtain ⟨δ, hδ, K, third⟩ := cutFamily b hb
  refine ⟨δ, hδ, max 1 (max M (max N K)), ?_⟩
  intro α β U C I h hsize hi hfour hlin hdense
  let S (n : β) := U.filter (I n)
  let X (n : β) := (S n).image h
  have cardX (n : β) (hn : n ∈ C) : (X n).card = 4 := by
    unfold X
    rw [card_image_of_injOn (hi.mono (by exact_mod_cast (filter_subset (I n) U)))]
    exact hfour n hn
  let y (n : β) (i : Fin 4) : ℝ :=
    if hn : n ∈ C then (X n).orderEmbOfFin (cardX n hn) i else 0
  have ym {n : β} (hn : n ∈ C) (i : Fin 4) : y n i ∈ X n := by
    simp [y, hn]
  have monoY {n : β} (hn : n ∈ C) : StrictMono (y n) := by
    simpa only [y, dif_pos hn] using ((X n).orderEmbOfFin (cardX n hn)).strictMono
  have hit {n : β} {u : α} (hu : u ∈ U) (hx : h u ∈ X n) : I n u := by
    obtain ⟨v, hv, eq⟩ := mem_image.1 hx
    obtain ⟨hv, hv'⟩ := mem_filter.1 hv
    exact hi hv hu eq ▸ hv'
  have pairs (D : Finset β) (sub : D ⊆ C) (i j : Fin 4) (hij : i < j) :
      Set.InjOn (fun n => (y n i, y n j)) (D : Set β) := by
    intro n hn m hm eq
    obtain ⟨ei, ej⟩ := Prod.mk.inj eq
    obtain ⟨u, hu, eu⟩ := mem_image.1 (ym (sub hn) i)
    obtain ⟨v, hv, ev⟩ := mem_image.1 (ym (sub hn) j)
    obtain ⟨hu, hnu⟩ := mem_filter.1 hu
    obtain ⟨hv, hnv⟩ := mem_filter.1 hv
    apply hlin n (sub hn) m (sub hm) u hu v hv _ hnu hnv
    · exact hit hu (by rw [eu, ei]; exact ym (sub hm) i)
    · exact hit hv (by rw [ev, ej]; exact ym (sub hm) j)
    · intro huv
      exact ((monoY (sub hn) hij).ne) (eu.symm.trans ((congrArg h huv).trans ev))
  have endpoints (D : Finset β) (sub : D ⊆ C) (i j : Fin 4) (hij : i < j) :
      ∀ n ∈ D, y n i ∈ U.image h ∧ y n j ∈ U.image h ∧ id (y n i) < id (y n j) := by
    intro n hn
    have incl : X n ⊆ U.image h := image_subset_image (filter_subset _ _)
    exact ⟨incl (ym (sub hn) i), incl (ym (sub hn) j), monoY (sub hn) hij⟩
  have hu : (U.image h).card = U.card := card_image_of_injOn hi
  obtain ⟨t,D,sD,dD,x0⟩ := first ℝ β (U.image h) C id (fun n => y n 0) (fun n => y n 1)
    (by rw [hu]; omega) (fun _ _ _ _ e => e) (by rwa [hu])
    (endpoints _ (fun _ e => e) 0 1 (by decide)) (pairs _ (fun _ e => e) 0 1 (by decide))
  obtain ⟨v,F,sF,dF,x1⟩ := second ℝ β (U.image h) D id (fun n => y n 1) (fun n => y n 2)
    (by rw [hu]; omega) (fun _ _ _ _ e => e) dD
    (endpoints _ sD 1 2 (by decide)) (pairs _ sD 1 2 (by decide))
  obtain ⟨w,G,sG,dG,x2⟩ := third ℝ β (U.image h) F id (fun n => y n 2) (fun n => y n 3)
    (by rw [hu]; omega) (fun _ _ _ _ e => e) dF
    (endpoints _ (sF.trans sD) 2 3 (by decide)) (pairs _ (sF.trans sD) 2 3 (by decide))
  rw [hu] at dG
  have subsetG := sG.trans (sF.trans sD)
  have posU : 0 < U.card := by omega
  have posG : 0 < (G.card : ℝ) := lt_of_lt_of_le (by positivity) dG
  obtain ⟨q,hq⟩ := card_pos.1 (show 0 < G.card by exact_mod_cast posG)
  let cut : Fin 3 → ℝ := ![t,v,w]
  have sep {n : β} (hn : n ∈ G) (i : Fin 3) :
      y n i.castSucc < cut i ∧ cut i < y n i.succ := by
    fin_cases i
    · exact x0 n (sF (sG hn))
    · exact x1 n (sG hn)
    · exact x2 n hn
  refine ⟨G, cut, subsetG, dG, ?_, ?_⟩
  · apply Fin.strictMono_iff_lt_succ.2
    intro i
    fin_cases i
    · exact (sep hq 0).2.trans (sep hq 1).1
    · exact (sep hq 1).2.trans (sep hq 2).1
  intro n hn i
  have cn := subsetG hn
  have enumerate : univ.image (y n) = X n := by
    simpa only [y, dif_pos cn] using (X n).image_orderEmbOfFin_univ (cardX n cn)
  have index (j : Fin 4) : y n j < cut i ↔ j ≤ i.castSucc := by
    constructor
    · intro hj
      by_contra! hg
      have hle : i.succ ≤ j := by
        change i.val + 1 ≤ j.val
        change i.val < j.val at hg
        omega
      exact (not_lt_of_ge ((sep hn i).2.le.trans ((monoY cn).monotone hle))) hj
    · intro hj
      exact ((monoY cn).monotone hj).trans_lt (sep hn i).1
  have img : (U.filter (fun u => I n u ∧ h u < cut i)).image h =
      (X n).filter (fun z => z < cut i) := by
    unfold X S
    rw [filter_image]
    simp only [filter_filter]
  calc
    _ = ((U.filter (fun u => I n u ∧ h u < cut i)).image h).card :=
      (card_image_of_injOn (hi.mono (by exact_mod_cast filter_subset _ U))).symm
    _ = ((univ.filter (fun j : Fin 4 => j ≤ i.castSucc)).image (y n)).card := by
      rw [img, ← enumerate, filter_image]
      simp only [index]
    _ = (univ.filter (fun j : Fin 4 => j ≤ i.castSucc)).card :=
      card_image_of_injective _ (monoY cn).injective
    _ = i.val + 1 := by fin_cases i <;> decide

private theorem project :
  ∀ U : Finset (Fin 3 → ℝ),
    (∀ u ∈ U, u 0 ^ 2 + u 1 ^ 2 + u 2 ^ 2 = 1 ∧ u 2 < 1) →
    ∃ t : ℝ, Set.InjOn (fun u : Fin 3 → ℝ => (u 0 + t * u 1) / (1 - u 2)) (↑U) := by
  intro U hU
  let A : (Fin 3 → ℝ) → ℝ := fun u => u 0 / (1 - u 2)
  let B : (Fin 3 → ℝ) → ℝ := fun u => u 1 / (1 - u 2)
  let g : (Fin 3 → ℝ) × (Fin 3 → ℝ) → ℝ := fun p => (A p.2 - A p.1) / (B p.1 - B p.2)
  obtain ⟨t, ht⟩ := Infinite.exists_notMem_finset ((U ×ˢ U).image g)
  refine ⟨t, ?_⟩
  intro u hu v hv huv
  have hu' := hU u hu
  have hv' := hU v hv
  have hs : (0:ℝ) < 1 - u 2 := by linarith [hu'.2]
  have hr : (0:ℝ) < 1 - v 2 := by linarith [hv'.2]
  have key : ∀ w : Fin 3 → ℝ, (w 0 + t * w 1) / (1 - w 2) = A w + t * B w := by
    intro w
    simp only [A, B]
    ring
  simp only at huv
  rw [key u, key v] at huv
  by_cases hb : B u = B v
  · have ha : A u = A v := by rw [hb] at huv; linarith
    simp only [A, B] at ha hb
    rw [div_eq_div_iff hs.ne' hr.ne'] at ha hb
    -- ha : u0 * r = v0 * s, hb : u1 * r = v1 * s
    have e1 : u 0 ^ 2 + u 1 ^ 2 = (1 - u 2) * (2 - (1 - u 2)) := by nlinarith [hu'.1]
    have e2 : v 0 ^ 2 + v 1 ^ 2 = (1 - v 2) * (2 - (1 - v 2)) := by nlinarith [hv'.1]
    have e3 : (u 0 ^ 2 + u 1 ^ 2) * (1 - v 2) ^ 2 = (v 0 ^ 2 + v 1 ^ 2) * (1 - u 2) ^ 2 := by
      have : (u 0 * (1 - v 2)) ^ 2 + (u 1 * (1 - v 2)) ^ 2
          = (v 0 * (1 - u 2)) ^ 2 + (v 1 * (1 - u 2)) ^ 2 := by rw [ha, hb]
      nlinarith [this]
    rw [e1, e2] at e3
    have e4 : (1 - u 2) * (1 - v 2) * ((2 - (1 - u 2)) * (1 - v 2) - (2 - (1 - v 2)) * (1 - u 2)) = 0 := by
      nlinarith [e3]
    have hpos : (1 - u 2) * (1 - v 2) ≠ 0 := (mul_pos hs hr).ne'
    have e5 := (mul_eq_zero.1 e4).resolve_left hpos
    have h2 : u 2 = v 2 := by linarith
    have hsr : 1 - v 2 = 1 - u 2 := by rw [h2]
    rw [hsr] at ha hb
    have h0 : u 0 = v 0 := mul_right_cancel₀ hs.ne' ha
    have h1 : u 1 = v 1 := mul_right_cancel₀ hs.ne' hb
    funext i
    fin_cases i
    · exact h0
    · exact h1
    · exact h2
  · exfalso
    apply ht
    refine mem_image.2 ⟨(u, v), mem_product.2 ⟨hu, hv⟩, ?_⟩
    have hb' : B u - B v ≠ 0 := sub_ne_zero.2 hb
    show (A v - A u) / (B u - B v) = t
    rw [div_eq_iff hb']
    linarith

private theorem unique :
  ∀ U C : Finset (Fin 3 → ℝ),
    (∀ u ∈ U, u 0 ^ 2 + u 1 ^ 2 + u 2 ^ 2 = 1 ∧ u 2 < 1) →
    (∀ n ∈ C, n 0 ^ 2 + n 1 ^ 2 = 1 ∧ (0 < n 0 ∨ (n 0 = 0 ∧ 0 < n 1))) →
    let I := fun (n u : Fin 3 → ℝ) => n 0 * u 0 + n 1 * u 1 + n 2 * (1 - u 2) = 0
    ∀ n ∈ C, ∀ m ∈ C, ∀ u ∈ U, ∀ v ∈ U, u ≠ v →
      I n u → I n v → I m u → I m v → n = m := by
  intro U C hU hC I n hn m hm u hu v hv huv
  exact OMA.R_Erdos101_erdos_101_R10.north_plane_unique_of_two_sphere_pts (hU u hu) (hU v hv) huv (hC n hn) (hC m hm)


private theorem result : OMA.R_Erdos101_erdos_101_R10_H2_R3_H2_R2.H1 := by
  intro η hη
  obtain ⟨δ, hδ, M, hM⟩ := extract η hη
  refine ⟨δ, hδ, M, ?_⟩
  intro U C hsize hsphere hlines hdense
  obtain ⟨t, ht⟩ := project U hsphere
  let I := fun (n u : Fin 3 → ℝ) => n 0 * u 0 + n 1 * u 1 + n 2 * (1 - u 2) = 0
  obtain ⟨D, cut, hsub, hlarge, hmono, hcounts⟩ :=
    hM _ _ U C I _ hsize ht (fun n hn => (hlines n hn).2)
      (unique U C hsphere (fun n hn => (hlines n hn).1)) hdense
  exact ⟨D, t, cut, hsub, hlarge, hmono, hcounts⟩
end SphereCuts

theorem OMA.solution : OMA.R_Erdos101_erdos_101_R10_H2_R3_H2_R2.H1 := SphereCuts.result
