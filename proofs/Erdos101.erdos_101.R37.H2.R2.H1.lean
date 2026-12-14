import OMAReductions.R_Erdos101_erdos_101_R37_H2_R2

open scoped Classical

private lemma pair_bound {V I : Type} {A : Finset I} {E : I → Finset V}
    (linear : ∀ i ∈ A, ∀ j ∈ A, ∀ p ∈ E i, ∀ q ∈ E i,
      p ≠ q → p ∈ E j → q ∈ E j → i = j)
    (D : Finset I) (sub : D ⊆ A) (T : Finset (V × V))
    (w : ∀ i ∈ D, ∃ t ∈ T, t.1 ∈ E i ∧ t.2 ∈ E i ∧ t.1 ≠ t.2) :
    D.card ≤ T.card := by
  classical
  choose f hf using fun i : D => w i i.property
  apply Finset.card_le_card_of_injective (f := fun i : D => (⟨f i, (hf i).1⟩ : T))
  intro i j eq
  have h : f i = f j := congrArg Subtype.val eq
  apply Subtype.ext
  exact linear i (sub i.property) j (sub j.property) _ (hf i).2.1 _
    (hf i).2.2.1 (hf i).2.2.2 (h ▸ (hf j).2.1) (h ▸ (hf j).2.2.1)

private lemma block_size {V : Type} (S : Finset V) (x : V → ℝ)
    (cap : ∀ r : ℝ, (S.filter (fun p => x p = r)).card ≤ 4)
    (k b : ℕ) (hk : 0 < k) :
    (S.filter (fun p => (S.filter (fun q => x q < x p)).card / k = b)).card ≤ k + 4 := by
  classical
  let L := fun p : V => S.filter (fun q => x q < x p)
  let B := S.filter (fun p => (L p).card / k = b)
  change B.card ≤ _
  by_cases h : B.Nonempty
  · obtain ⟨u, hu, low⟩ := B.exists_min_image x h
    obtain ⟨v, hv, high⟩ := B.exists_max_image x h
    have small : b * k ≤ (L u).card := by
      rw [← (Finset.mem_filter.mp hu).2]
      exact Nat.div_mul_le_self _ _
    have big : (L v).card < (b+1)*k := (Nat.div_lt_iff_lt_mul hk).mp
      (by have := (Finset.mem_filter.mp hv).2; omega)
    have dis : Disjoint (L u) B := Finset.disjoint_left.mpr (by
      intro q hq hb
      exact (Finset.mem_filter.mp hq).2.not_ge (low q hb))
    have inc : L u ∪ B ⊆ L v ∪ S.filter (fun p => x p = x v) := by
      intro q hq
      rcases Finset.mem_union.mp hq with hl | hb
      · exact Finset.mem_union_left _ (Finset.mem_filter.mpr
          ⟨(Finset.mem_filter.mp hl).1, (Finset.mem_filter.mp hl).2.trans_le (high u hu)⟩)
      · have hs := (Finset.mem_filter.mp hb).1
        rcases (high q hb).lt_or_eq with lt | eq
        · exact Finset.mem_union_left _ (Finset.mem_filter.mpr ⟨hs, lt⟩)
        · exact Finset.mem_union_right _ (Finset.mem_filter.mpr ⟨hs, eq⟩)
    have bound := (Finset.card_le_card inc).trans (Finset.card_union_le ..)
    rw [Finset.card_union_of_disjoint dis] at bound
    have := cap (x v)
    rw [Nat.add_mul, one_mul] at big
    omega
  · simp [Finset.not_nonempty_iff_eq_empty.mp h]

theorem OMA.solution : OMA.R_Erdos101_erdos_101_R37_H2_R2.H1 := by
  classical
  intro ρ pos
  obtain ⟨N, hN⟩ := exists_nat_gt (30 / ρ)
  refine ⟨N, ?_⟩
  intro V I S A E x size cap edges linear dense
  have scale : 30 < ρ * (S.card : ℝ) := by
    have h := (div_lt_iff₀ pos).mp (hN.trans_le (Nat.cast_le.mpr size))
    linarith
  have npos : 0 < (S.card : ℝ) := by by_contra! h; nlinarith [mul_nonpos_of_nonneg_of_nonpos pos.le h]
  have packing := pair_bound linear A (fun _ h => h) (S ×ˢ S) (by
    intro i hi
    obtain ⟨p,q,hp,hq,ne⟩ := Finset.one_lt_card_iff.mp (by rw [(edges i hi).2]; decide)
    exact ⟨(p,q), Finset.mem_product.mpr ⟨(edges i hi).1 hp, (edges i hi).1 hq⟩, hp,hq,ne⟩)
  rw [Finset.card_product] at packing
  have rho_le : ρ ≤ 1 := by
    have h : ρ * (S.card : ℝ)^2 ≤ (S.card : ℝ)^2 := dense.trans (by exact_mod_cast (by simpa [pow_two] using packing : A.card ≤ S.card^2))
    exact le_of_mul_le_mul_right (by simpa using h : ρ * (S.card : ℝ)^2 ≤ 1 * (S.card : ℝ)^2) (by positivity)
  let k := ⌈ρ * (S.card : ℝ) / 3⌉₊
  have klo : ρ * (S.card : ℝ) / 3 ≤ k := Nat.le_ceil _
  have khi : (k : ℝ) < ρ * (S.card : ℝ) / 3 + 1 := Nat.ceil_lt_add_one (by positivity)
  have hk : 0 < k := by exact_mod_cast (show 0 < (k : ℝ) by linarith)
  let bucket := fun p : V => (S.filter (fun q => x q < x p)).card / k
  let block := fun b => S.filter (fun p => bucket p = b)
  let m := S.card / k + 1
  have within (p : V) : bucket p < m := Nat.lt_succ_of_le (Nat.div_le_div_right (Finset.card_filter_le ..))
  have mBound : (m : ℝ) * ρ ≤ 4 := by
    have mulDiv : ((S.card / k : ℕ) : ℝ) * k ≤ (S.card : ℝ) := by exact_mod_cast Nat.div_mul_le_self S.card k
    have prod := mul_le_mul_of_nonneg_left klo (Nat.cast_nonneg (S.card / k) : (0:ℝ) ≤ _)
    have aux : ((S.card / k : ℕ) : ℝ) * ρ ≤ 3 := by
      apply le_of_mul_le_mul_right (a := (S.card : ℝ)) <;> first | exact npos | nlinarith
    dsimp [m]
    push_cast
    nlinarith
  let pattern := fun i => (E i).image bucket
  let G := A.filter (fun i => (pattern i).card = 4)
  let D := A.filter (fun i => ¬ (pattern i).card = 4)
  let pairs := fun p : V => (block (bucket p)).image (Prod.mk p)
  have bad := pair_bound linear D (Finset.filter_subset ..) (S.biUnion pairs) (by
    intro i hi
    obtain ⟨ha, hn⟩ := Finset.mem_filter.mp hi
    have fail : ¬ Set.InjOn bucket (E i) := fun inj =>
      hn ((Finset.card_image_iff.mpr inj).trans (edges i ha).2)
    simp only [Set.InjOn, Set.mem_setOf_eq, Finset.mem_coe, not_forall] at fail
    push_neg at fail
    obtain ⟨p,hp,q,hq,eq,ne⟩ := fail
    exact ⟨(p,q), Finset.mem_biUnion.mpr ⟨p,(edges i ha).1 hp, Finset.mem_image.mpr
      ⟨q,Finset.mem_filter.mpr ⟨(edges i ha).1 hq,eq.symm⟩,rfl⟩⟩,hp,hq,ne⟩)
  have count : D.card ≤ S.card * (k+4) := calc
    _ ≤ _ := bad.trans Finset.card_biUnion_le
    _ ≤ ∑ _p ∈ S, (k+4) := Finset.sum_le_sum fun p _ =>
      Finset.card_image_le.trans (block_size S x cap k (bucket p) hk)
    _ = _ := by simp
  have total : G.card + D.card = A.card := Finset.card_filter_add_card_filter_not ..
  have good : ρ * (S.card : ℝ)^2 / 2 ≤ G.card := by
    have h : (D.card : ℝ) ≤ (S.card : ℝ) * ((k : ℝ)+4) := by exact_mod_cast count
    have t : (G.card : ℝ) + D.card = A.card := by exact_mod_cast total
    nlinarith [mul_nonneg npos.le (show 0 ≤ ρ * (S.card : ℝ)/2 - (k+4) by linarith)]
  let T := G.image pattern
  have gn : G.Nonempty := Finset.card_pos.mp (by exact_mod_cast (show (0:ℝ) < G.card from lt_of_lt_of_le (by positivity) good))
  have tc : T.card ≤ m^4 := calc
    _ ≤ ((Finset.range m).powersetCard 4).card := Finset.card_le_card (by
      intro t ht
      obtain ⟨i,hi,rfl⟩ := Finset.mem_image.mp ht
      exact Finset.mem_powersetCard.mpr ⟨by
        intro b hb
        obtain ⟨p,_,rfl⟩ := Finset.mem_image.mp hb
        exact Finset.mem_range.mpr (within p), (Finset.mem_filter.mp hi).2⟩)
    _ ≤ _ := by simpa using Nat.choose_le_pow m 4
  let d := ρ^5 / 512 * (S.card : ℝ)^2
  have avg : T.card • d ≤ (G.card : ℝ) := by
    rw [nsmul_eq_mul]
    have mr := pow_le_pow_left₀ (show 0 ≤ (m : ℝ)*ρ by positivity) mBound 4
    rw [mul_pow] at mr
    have tc' : (T.card : ℝ) ≤ (m : ℝ)^4 := by exact_mod_cast tc
    dsimp [d]
    calc
      _ ≤ (m : ℝ)^4 * (ρ^5 / 512 * (S.card : ℝ)^2) := by gcongr
      _ = ((m : ℝ)^4 * ρ^4) * (ρ * (S.card : ℝ)^2 / 512) := by ring
      _ ≤ (4:ℝ)^4 * (ρ * (S.card : ℝ)^2 / 512) := by gcongr
      _ ≤ _ := by linarith
  obtain ⟨t,ht,many⟩ := Finset.exists_le_card_fiber_of_nsmul_le_card_of_maps_to
    (fun i (hi : i ∈ G) => Finset.mem_image_of_mem pattern hi) (gn.image pattern) avg
  obtain ⟨e,he,et⟩ := Finset.mem_image.mp ht
  have four : t.card = 4 := et ▸ (Finset.mem_filter.mp he).2
  let order := t.orderEmbOfFin four
  refine ⟨fun i => block (order i), fun _ => Finset.filter_subset .., ?_, _, many, ?_⟩
  · intro i j ij p hp q hq
    have h := order.strictMono ij
    rw [← (Finset.mem_filter.mp hp).2, ← (Finset.mem_filter.mp hq).2] at h
    by_contra! rev
    exact h.not_ge (Nat.div_le_div_right (Finset.card_le_card (by intro a ha; obtain ⟨hs,lt⟩ := Finset.mem_filter.mp ha; exact Finset.mem_filter.mpr ⟨hs,lt.trans_le rev⟩)))
  · intro i hi
    obtain ⟨hg,eq⟩ := Finset.mem_filter.mp hi
    have ha := (Finset.mem_filter.mp hg).1
    refine ⟨ha, fun j => ?_⟩
    have mem : order j ∈ pattern i := eq ▸ t.orderEmbOfFin_mem four j
    obtain ⟨p,hp,hb⟩ := Finset.mem_image.mp mem
    exact ⟨p,Finset.mem_filter.mpr ⟨(edges i ha).1 hp,hb⟩,hp⟩
