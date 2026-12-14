import OMAStatements.S_mo_297131
import Mathlib

open OMA.S_mo_297131
open Finset

/-- Andy's Hall argument in MathOverflow question 297131 gives the lower bound. -/
private theorem lower_bound {k n : ℕ} (hk : 0 < k)
    {M : Finset (Equiv.Perm (Fin n))} (hM : Covers k n M) :
    n ≤ 2 * M.card := by
  classical
  by_contra! hsmall
  let allowed (i : Fin n) : Finset (Fin n) := (M.image fun g => g i)ᶜ
  have hrow (i : Fin n) : n ≤ (allowed i).card + M.card := by
    have h := Finset.card_image_le (s := M) (f := fun g => g i)
    have h' := Finset.card_add_card_compl (M.image fun g => g i)
    simp only [Fintype.card_fin] at h'
    change n ≤ ((M.image fun g => g i)ᶜ).card + M.card
    omega
  have hHall (s : Finset (Fin n)) : s.card ≤ (s.biUnion allowed).card := by
    obtain rfl | ⟨i, hi⟩ := s.eq_empty_or_nonempty
    · simp
    by_cases hs : s.card ≤ M.card
    · have hsub : allowed i ⊆ s.biUnion allowed :=
        fun j hj => mem_biUnion.mpr ⟨i, hi, hj⟩
      exact (show s.card ≤ (allowed i).card by have := hrow i; omega).trans
        (card_le_card hsub)
    · have hall : s.biUnion allowed = univ := by
        apply eq_univ_of_forall
        intro j
        by_contra hj
        have hsub : s ⊆ M.image (fun g => g.symm j) := by
          intro x hx
          have hforbid : j ∈ M.image (fun g => g x) := by
            simpa [allowed] using (fun h => hj (mem_biUnion.mpr ⟨x, hx, h⟩) :
              j ∉ allowed x)
          obtain ⟨g, hg, hgj⟩ := mem_image.mp hforbid
          exact mem_image.mpr ⟨g, hg, by rw [← hgj, Equiv.symm_apply_apply]⟩
        exact hs ((card_le_card hsub).trans card_image_le)
      rw [hall]
      exact card_le_univ s
  obtain ⟨f, hf, hallowed⟩ :=
    (Finset.all_card_le_biUnion_card_iff_existsInjective' allowed).mp hHall
  let p := Equiv.ofBijective f ⟨hf, Finite.surjective_of_injective hf⟩
  obtain ⟨g, hg, hfixed⟩ := hM p.symm
  obtain ⟨i, hi⟩ := Finset.card_pos.mp (hk.trans_le hfixed)
  have hgi : g i = f i := by
    have heq := (mem_filter.mp hi).2
    exact p.symm.injective (heq.trans (p.symm_apply_apply i).symm)
  exact (Finset.mem_compl.mp (hallowed i)) (mem_image.mpr ⟨g, hg, hgi⟩)

private theorem zero_cover (n : ℕ) :
    ∃ M : Finset (Equiv.Perm (Fin n)), Covers 0 n M ∧ M.card ≤ 1 := by
  classical
  refine ⟨{Equiv.refl _}, ?_, by simp⟩
  intro a
  exact ⟨Equiv.refl _, mem_singleton_self _, Nat.zero_le _⟩

private noncomputable def unhit {α β : Type*} (good : β → Finset α)
    (B : Finset β) (T : Finset α) : Finset β := by
  classical
  exact B.filter fun b => ¬ ∃ x ∈ T, x ∈ good b

/-- Averaging the incidences with the sets in `B` finds a point in at least a
`1 / d` fraction of those sets. -/
private theorem exists_hits_fraction {α β : Type*} [Fintype α] [Nonempty α] [DecidableEq α]
    (good : β → Finset α) (B : Finset β) (d : ℕ)
    (hgood : ∀ b ∈ B, Fintype.card α ≤ d * (good b).card) :
    ∃ x : α, B.card ≤ d * (B.filter fun b => x ∈ good b).card := by
  classical
  by_contra! h
  have hcount :
      (∑ b ∈ B, (good b).card) = ∑ x : α, (B.filter fun b => x ∈ good b).card := by
    simpa [bipartiteAbove, bipartiteBelow] using
      sum_card_bipartiteAbove_eq_sum_card_bipartiteBelow
        (fun b x => x ∈ good b) (s := B) (t := (univ : Finset α))
  have habove : B.card * Fintype.card α ≤ d * ∑ b ∈ B, (good b).card := by
    rw [mul_sum]
    calc
      _ = ∑ _b ∈ B, Fintype.card α := by simp
      _ ≤ _ := sum_le_sum hgood
  have hbelow :
      d * ∑ x : α, (B.filter fun b => x ∈ good b).card < Fintype.card α * B.card := by
    rw [mul_sum]
    calc
      _ < ∑ _x : α, B.card := sum_lt_sum_of_nonempty univ_nonempty (fun x _ => h x)
      _ = _ := by simp
  rw [← hcount, mul_comm (Fintype.card α)] at hbelow
  exact (not_lt_of_ge habove) hbelow

/-- While more than half of `B` is unhit, each greedy choice hits at least a
`1 / (2 * d)` fraction of the original family. -/
private theorem exists_half_hit {α β : Type*} [Fintype α] [Nonempty α]
    (good : β → Finset α) (B : Finset β) (d : ℕ) (hd : 0 < d)
    (hgood : ∀ b ∈ B, Fintype.card α ≤ d * (good b).card) :
    ∃ T : Finset α, T.card ≤ 2 * d ∧ 2 * (unhit good B T).card ≤ B.card := by
  classical
  have aux (j : ℕ) : ∃ T : Finset α, T.card ≤ j ∧
      (2 * (unhit good B T).card ≤ B.card ∨
        j * B.card + (2 * d) * (unhit good B T).card ≤ (2 * d) * B.card) := by
    induction j with
    | zero => exact ⟨∅, by simp, Or.inr (by simp [unhit])⟩
    | succ j ih =>
      obtain ⟨T, hT, hhalf | hbudget⟩ := ih
      · exact ⟨T, hT.trans (Nat.le_succ j), Or.inl hhalf⟩
      by_cases hhalf : 2 * (unhit good B T).card ≤ B.card
      · exact ⟨T, hT.trans (Nat.le_succ j), Or.inl hhalf⟩
      let U := unhit good B T
      obtain ⟨x, hx⟩ := exists_hits_fraction good U d
        (fun b hb => hgood b (mem_filter.mp hb).1)
      have hnext : unhit good B (insert x T) = U.filter (fun b => x ∉ good b) := by
        ext b
        simp only [U, unhit, mem_filter, mem_insert, or_and_right, exists_or, exists_eq_left,
          not_or]
        tauto
      have hcard : (U.filter fun b => x ∈ good b).card +
          (unhit good B (insert x T)).card = U.card := by
        rw [hnext]
        exact card_filter_add_card_filter_not (s := U) _
      have hnew : B.card ≤ (2 * d) * (U.filter fun b => x ∈ good b).card := by
        rw [Nat.mul_assoc]
        exact (Nat.le_of_lt (Nat.lt_of_not_ge hhalf)).trans (Nat.mul_le_mul_left 2 hx)
      have hdrop := Nat.add_le_add_right hnew ((2 * d) * (unhit good B (insert x T)).card)
      rw [← Nat.mul_add, hcard] at hdrop
      refine ⟨insert x T, (card_insert_le x T).trans (Nat.succ_le_succ hT), Or.inr ?_⟩
      calc
        (j + 1) * B.card + (2 * d) * (unhit good B (insert x T)).card =
            j * B.card + (B.card + (2 * d) * (unhit good B (insert x T)).card) := by
          rw [Nat.add_mul, one_mul, Nat.add_assoc]
        _ ≤ j * B.card + (2 * d) * U.card := Nat.add_le_add_left hdrop _
        _ ≤ (2 * d) * B.card := hbudget
  obtain ⟨T, hT, hhalf | hbudget⟩ := aux (2 * d)
  · exact ⟨T, hT, hhalf⟩
  have hzero : (2 * d) * (unhit good B T).card = 0 := by omega
  have hU : (unhit good B T).card = 0 :=
    (Nat.mul_eq_zero.mp hzero).resolve_left (by omega)
  exact ⟨T, hT, by simp [hU]⟩

private theorem exists_hitting_finset {α β : Type*} [Fintype α] [Nonempty α]
    (good : β → Finset α) (d : ℕ) (hd : 0 < d) (l : ℕ) (B : Finset β)
    (hB : B.card < 2 ^ l) (hgood : ∀ b ∈ B, Fintype.card α ≤ d * (good b).card) :
    ∃ T : Finset α, T.card ≤ (2 * d) * l ∧ ∀ b ∈ B, ∃ x ∈ T, x ∈ good b := by
  classical
  induction l generalizing B with
  | zero =>
    have h : B = ∅ := card_eq_zero.mp (by simpa using hB)
    subst B
    exact ⟨∅, by simp, by simp⟩
  | succ l ih =>
    obtain ⟨T, hT, hhalf⟩ := exists_half_hit good B d hd hgood
    rw [pow_succ] at hB
    have hsmall : (unhit good B T).card < 2 ^ l := by omega
    obtain ⟨T', hT', hhit⟩ := ih (unhit good B T) hsmall
      (fun b hb => hgood b (mem_filter.mp hb).1)
    refine ⟨T ∪ T', ?_, ?_⟩
    · calc
        (T ∪ T').card ≤ T.card + T'.card := card_union_le _ _
        _ ≤ 2 * d + (2 * d) * l := Nat.add_le_add hT hT'
        _ = (2 * d) * (l + 1) := by rw [Nat.mul_add, mul_one, Nat.add_comm]
    · intro b hb
      by_cases h : ∃ x ∈ T, x ∈ good b
      · obtain ⟨x, hx, hg⟩ := h
        exact ⟨x, mem_union_left _ hx, hg⟩
      · obtain ⟨x, hx, hg⟩ := hhit b (mem_filter.mpr ⟨hb, h⟩)
        exact ⟨x, mem_union_right _ hx, hg⟩

/-- Dense products can all be hit by linearly many shift vectors. The family
also contains each constant vector. -/
private theorem exists_shift_family (k d : ℕ) (hd : 0 < d) :
    ∃ C : ℕ, ∀ m : ℕ, 0 < m →
      ∃ T : Finset (Fin k → Fin m), T.card ≤ C * m ∧
        (∀ t : Fin m, (fun _ => t) ∈ T) ∧
        (∀ S : Fin k → Finset (Fin m), (∀ i, m ≤ d * (S i).card) →
          ∃ v ∈ T, ∀ i, v i ∈ S i) := by
  classical
  refine ⟨(2 * d ^ k) * (k + 1) + 1, ?_⟩
  intro m hm
  let : NeZero m := ⟨hm.ne'⟩
  let B : Finset (Fin k → Finset (Fin m)) := univ.filter fun S => ∀ i, m ≤ d * (S i).card
  have hB : B.card < 2 ^ (m * k + 1) := by
    calc
      _ ≤ Fintype.card (Fin k → Finset (Fin m)) := card_le_univ B
      _ = 2 ^ (m * k) := by rw [Fintype.card_pi_const, Fintype.card_finset, Fintype.card_fin, pow_mul]
      _ < _ := by
        rw [pow_succ]
        have : 0 < (2 : ℕ) ^ (m * k) := by positivity
        omega
  have hvolume (S : Fin k → Finset (Fin m)) (hS : S ∈ B) :
      Fintype.card (Fin k → Fin m) ≤ d ^ k * (Fintype.piFinset S).card := by
    calc
      _ = ∏ _i : Fin k, m := by simp
      _ ≤ ∏ i : Fin k, d * (S i).card :=
        prod_le_prod' fun i _ => (mem_filter.mp hS).2 i
      _ = _ := by rw [prod_mul_distrib, Fintype.card_piFinset]; simp
  obtain ⟨T, hT, hhit⟩ := exists_hitting_finset Fintype.piFinset (d ^ k)
    (pow_pos hd _) (m * k + 1) B hB hvolume
  let K : Finset (Fin k → Fin m) := (univ : Finset (Fin m)).image fun t _ => t
  have hK : K.card ≤ m := card_image_le.trans_eq (by simp)
  have hsize : m * k + 1 ≤ (k + 1) * m := by
    rw [Nat.add_mul, one_mul, Nat.mul_comm m k]
    exact Nat.add_le_add_left hm _
  refine ⟨T ∪ K, ?_, ?_, ?_⟩
  · calc
      (T ∪ K).card ≤ T.card + K.card := card_union_le _ _
      _ ≤ (2 * d ^ k) * (m * k + 1) + m := Nat.add_le_add hT hK
      _ ≤ (2 * d ^ k) * ((k + 1) * m) + m :=
        Nat.add_le_add_right (Nat.mul_le_mul_left _ hsize) _
      _ = ((2 * d ^ k) * (k + 1) + 1) * m := by ring
  · intro t
    exact mem_union_right _ (mem_image.mpr ⟨t, mem_univ _, rfl⟩)
  · intro S hS
    obtain ⟨v, hv, hvg⟩ := hhit S (mem_filter.mpr ⟨mem_univ _, hS⟩)
    exact ⟨v, mem_union_left _ hv, Fintype.mem_piFinset.mp hvg⟩

private abbrev BlockSpace (k m r : ℕ) := (Fin k × Fin m) ⊕ Fin r

private noncomputable def blockFiber {k m r : ℕ} (σ : Equiv.Perm (BlockSpace k m r))
    (i j : Fin k) : Finset (Fin m) := by
  classical
  exact univ.filter fun x => ∃ y : Fin m, σ (.inl (i, x)) = .inl (j, y)

private theorem mem_blockFiber {k m r : ℕ} {σ : Equiv.Perm (BlockSpace k m r)}
    {i j : Fin k} {x : Fin m} :
    x ∈ blockFiber σ i j ↔ ∃ y : Fin m, σ (.inl (i, x)) = .inl (j, y) := by
  classical
  simp [blockFiber]

/-- Hall's theorem pairs source blocks to target blocks with at least
`m / (2 * k²)` internal matches available in each pair. -/
private theorem exists_heavy_block_perm {k m r : ℕ} (hk : 0 < k) (hm : 2 * r < m)
    (σ : Equiv.Perm (BlockSpace k m r)) :
    ∃ π : Equiv.Perm (Fin k),
      ∀ i, m ≤ (2 * (k * k)) * (blockFiber σ i (π i)).card := by
  classical
  let targets (i : Fin k) : Finset (Fin k) :=
    univ.filter fun j => m ≤ (2 * (k * k)) * (blockFiber σ i j).card
  have hHall (s : Finset (Fin k)) : s.card ≤ (s.biUnion targets).card := by
    let t := s.biUnion targets
    change s.card ≤ t.card
    by_contra! hsmall
    let pairs := s.product tᶜ
    let rows (p : Fin k × Fin k) : Finset (BlockSpace k m r) :=
      (blockFiber σ p.1 p.2).map
        ⟨fun x => Sum.inl (p.1, x), fun _ _ h => congrArg Prod.snd (Sum.inl_injective h)⟩
    let bad := pairs.biUnion rows
    have hbad : (2 * (k * k)) * bad.card ≤ (k * k) * m := by
      calc
        _ ≤ (2 * (k * k)) * ∑ p ∈ pairs, (rows p).card :=
          Nat.mul_le_mul_left _ card_biUnion_le
        _ = ∑ p ∈ pairs, (2 * (k * k)) * (rows p).card := mul_sum _ _ _
        _ ≤ ∑ _p ∈ pairs, m := by
          apply sum_le_sum
          intro p hp
          obtain ⟨hi, hj⟩ := mem_product.mp hp
          rw [mem_compl] at hj
          have hlight : ¬ m ≤ (2 * (k * k)) * (blockFiber σ p.1 p.2).card := by
            intro h
            exact hj (mem_biUnion.mpr ⟨p.1, hi, mem_filter.mpr ⟨mem_univ _, h⟩⟩)
          exact (card_map _).symm ▸ (Nat.le_of_lt (Nat.lt_of_not_ge hlight))
        _ = pairs.card * m := by simp
        _ ≤ _ := Nat.mul_le_mul_right _ (by simpa using card_le_univ pairs)
    have hbad' : 2 * bad.card ≤ m := by
      apply Nat.le_of_mul_le_mul_left _ (Nat.mul_pos hk hk)
      simpa only [← Nat.mul_assoc, Nat.mul_comm (k * k) 2] using hbad
    let points (u : Finset (Fin k)) : Finset (BlockSpace k m r) :=
      (u.product (univ : Finset (Fin m))).map ⟨Sum.inl, Sum.inl_injective⟩
    let rest : Finset (BlockSpace k m r) :=
      (univ : Finset (Fin r)).map ⟨Sum.inr, Sum.inr_injective⟩
    let near := (points t ∪ rest).map σ.symm.toEmbedding
    have hpoints (u : Finset (Fin k)) : (points u).card = u.card * m := by
      simp [points]
    have hnear : near.card ≤ t.card * m + r := by
      simpa only [near, card_map, hpoints, rest, card_univ, Fintype.card_fin] using
        card_union_le (points t) rest
    have hsub : points s ⊆ near ∪ bad := by
      intro z hz
      obtain ⟨⟨i, x⟩, hx, rfl⟩ := mem_map.mp hz
      have hi := (mem_product.mp hx).1
      change Sum.inl (i, x) ∈ near ∪ bad
      have hpre (h : σ (.inl (i, x)) ∈ points t ∪ rest) : Sum.inl (i, x) ∈ near :=
        mem_map.mpr ⟨_, h, σ.symm_apply_apply _⟩
      cases he : σ (.inl (i, x)) with
      | inr y =>
        apply mem_union_left _ (hpre ?_)
        rw [he]
        exact mem_union_right _ (mem_map.mpr ⟨y, mem_univ _, rfl⟩)
      | inl p =>
        obtain ⟨j, y⟩ := p
        by_cases hj : j ∈ t
        · apply mem_union_left _ (hpre ?_)
          rw [he]
          exact mem_union_left _
            (mem_map.mpr ⟨(j, y), mem_product.mpr ⟨hj, mem_univ _⟩, rfl⟩)
        · apply mem_union_right
          exact mem_biUnion.mpr ⟨(i, j), mem_product.mpr ⟨hi, mem_compl.mpr hj⟩,
            mem_map.mpr ⟨x, mem_blockFiber.mpr ⟨y, he⟩, rfl⟩⟩
    have hbound : s.card * m ≤ t.card * m + r + bad.card := by
      rw [← hpoints s]
      exact (card_le_card hsub).trans ((card_union_le _ _).trans (Nat.add_le_add_right hnear _))
    have hdiff := Nat.mul_le_mul_right m (Nat.succ_le_of_lt hsmall)
    rw [Nat.succ_mul] at hdiff
    omega
  obtain ⟨f, hf, htarget⟩ :=
    (Finset.all_card_le_biUnion_card_iff_existsInjective' targets).mp hHall
  exact ⟨Equiv.ofBijective f ⟨hf, Finite.surjective_of_injective hf⟩,
    fun i => (mem_filter.mp (htarget i)).2⟩

private def shiftPerm {k m r : ℕ} [NeZero m] (π : Equiv.Perm (Fin k))
    (v : Fin k → Fin m) : Equiv.Perm (BlockSpace k m r) :=
  ((Equiv.prodCongrRight fun i => Equiv.addRight (v i)).trans
    (Equiv.prodCongr π (Equiv.refl _))).sumCongr (Equiv.refl _)

private theorem shiftPerm_apply {k m r : ℕ} [NeZero m] (π : Equiv.Perm (Fin k))
    (v : Fin k → Fin m) (i : Fin k) (x : Fin m) :
    shiftPerm (r := r) π v (.inl (i, x)) = .inl (π i, x + v i) := rfl

private def blockShift {k m r : ℕ} [NeZero m] (σ : Equiv.Perm (BlockSpace k m r))
    (i : Fin k) (x : Fin m) : Fin m :=
  match σ (.inl (i, x)) with
  | .inl (_, y) => y - x
  | .inr _ => 0

private theorem shift_eq_iff {k m r : ℕ} [NeZero m] {σ : Equiv.Perm (BlockSpace k m r)}
    {i j : Fin k} {x : Fin m} (hx : x ∈ blockFiber σ i j) (v : Fin m) :
    Sum.inl (j, x + v) = σ (.inl (i, x)) ↔ blockShift σ i x = v := by
  obtain ⟨y, hy⟩ := mem_blockFiber.mp hx
  simp only [blockShift, hy, Sum.inl.injEq, Prod.mk.injEq, true_and]
  rw [sub_eq_iff_eq_add, add_comm v x]
  exact eq_comm

private noncomputable def agreements {α : Type*} [Fintype α] (σ g : Equiv.Perm α) :
    Finset α := by
  classical
  exact univ.filter fun x => g x = σ x

private theorem mem_agreements {α : Type*} [Fintype α] {σ g : Equiv.Perm α} {x : α} :
    x ∈ agreements σ g ↔ g x = σ x := by
  classical
  simp [agreements]

/-- If no constant shift gives `k` agreements, each paired block has a dense
set of shifts giving one agreement. A vector hitting these sets gives a
distinct agreement in every block. -/
private theorem exists_block_agreement {k m r : ℕ} [NeZero m] (hk : 0 < k) (hm : 2 * r < m)
    (T : Finset (Fin k → Fin m)) (hconst : ∀ t : Fin m, (fun _ => t) ∈ T)
    (hhit : ∀ S : Fin k → Finset (Fin m), (∀ i, m ≤ (2 * (k * k) * k) * (S i).card) →
      ∃ v ∈ T, ∀ i, v i ∈ S i)
    (σ : Equiv.Perm (BlockSpace k m r)) :
    ∃ π : Equiv.Perm (Fin k), ∃ v ∈ T, k ≤ (agreements σ (shiftPerm π v)).card := by
  classical
  obtain ⟨π, hπ⟩ := exists_heavy_block_perm hk hm σ
  refine ⟨π, ?_⟩
  by_contra! hfail
  let edge (i : Fin k) := blockFiber σ i (π i)
  let label (i : Fin k) := blockShift σ i
  let S (i : Fin k) := (edge i).image (label i)
  have hcount (i : Fin k) (t : Fin m) :
      ((edge i).filter fun x => label i x = t).card ≤ k := by
    have hle : ((edge i).filter fun x => label i x = t).card ≤
        (agreements σ (shiftPerm π (fun _ => t))).card := by
      apply card_le_card_of_injOn (fun x => Sum.inl (i, x))
      · intro x hx
        obtain ⟨hx', ht⟩ := mem_filter.mp hx
        apply mem_agreements.mpr
        rw [shiftPerm_apply]
        exact (shift_eq_iff hx' t).mpr ht
      · intro x _ y _ hxy
        exact congrArg Prod.snd (Sum.inl_injective hxy)
    exact hle.trans (hfail _ (hconst t)).le
  have hedge (i : Fin k) : (edge i).card ≤ k * (S i).card := by
    calc
      _ = ∑ t ∈ S i, ((edge i).filter fun x => label i x = t).card :=
        card_eq_sum_card_image (label i) (edge i)
      _ ≤ ∑ _t ∈ S i, k := sum_le_sum fun t _ => hcount i t
      _ = _ := by simp [Nat.mul_comm]
  have hdense (i : Fin k) : m ≤ (2 * (k * k) * k) * (S i).card :=
    (hπ i).trans (by
      simpa only [Nat.mul_assoc] using Nat.mul_le_mul_left (2 * (k * k)) (hedge i))
  obtain ⟨v, hv, hvS⟩ := hhit S hdense
  have hmatch (i : Fin k) : ∃ x : Fin m, Sum.inl (i, x) ∈ agreements σ (shiftPerm π v) := by
    obtain ⟨x, hx, ht⟩ := mem_image.mp (hvS i)
    exact ⟨x, mem_agreements.mpr ((shiftPerm_apply π v i x).trans
      ((shift_eq_iff hx (v i)).mpr ht))⟩
  choose x hx using hmatch
  have hkagree : k ≤ (agreements σ (shiftPerm π v)).card := by
    simpa only [card_univ, Fintype.card_fin] using
      (card_le_card_of_injOn (s := (univ : Finset (Fin k)))
        (fun i => Sum.inl (i, x i)) (fun i _ => hx i)
        (fun i _ j _ h => congrArg Prod.fst (Sum.inl_injective h)))
  exact (hfail v hv).not_ge hkagree

private theorem upper_bound (k : ℕ) (hk : 0 < k) :
    ∃ C : ℕ, ∀ n : ℕ, k * (2 * k + 1) ≤ n →
      ∃ M : Finset (Equiv.Perm (Fin n)), Covers k n M ∧ M.card ≤ C * n := by
  classical
  obtain ⟨A, hA⟩ := exists_shift_family k (2 * (k * k) * k) (by positivity)
  refine ⟨Fintype.card (Equiv.Perm (Fin k)) * A, ?_⟩
  intro n hn
  let m := n / k
  let r := n % k
  have hm : 2 * k + 1 ≤ m := (Nat.le_div_iff_mul_le hk).mpr (by simpa [mul_comm] using hn)
  have hr : r < k := Nat.mod_lt _ hk
  let : NeZero m := ⟨by omega⟩
  obtain ⟨T, hT, hconst, hhit⟩ := hA m (by omega)
  let e : BlockSpace k m r ≃ Fin n := Fintype.equivOfCardEq (by
    simp only [BlockSpace, Fintype.card_sum, Fintype.card_prod, Fintype.card_fin]
    exact (Nat.add_comm _ _).trans (Nat.mod_add_div n k))
  let P := (univ : Finset (Equiv.Perm (Fin k))).product T
  let g (p : Equiv.Perm (Fin k) × (Fin k → Fin m)) : Equiv.Perm (Fin n) :=
    e.permCongr (shiftPerm p.1 p.2)
  refine ⟨P.image g, ?_, ?_⟩
  · intro a
    let σ := e.symm.permCongr a.symm
    obtain ⟨π, v, hv, hagree⟩ := exists_block_agreement hk (by omega) T hconst hhit σ
    refine ⟨g (π, v), mem_image.mpr ⟨(π, v), mem_product.mpr ⟨mem_univ _, hv⟩, rfl⟩, ?_⟩
    apply hagree.trans
    apply card_le_card_of_injOn (fun x => e x) _ e.injective.injOn
    intro x hx
    apply mem_filter.mpr
    have heq : shiftPerm π v x = σ x := mem_agreements.mp hx
    exact ⟨mem_univ _, by simp [g, heq, σ]⟩
  · calc
      (P.image g).card ≤ P.card := card_image_le
      _ = Fintype.card (Equiv.Perm (Fin k)) * T.card := by simp [P]
      _ ≤ Fintype.card (Equiv.Perm (Fin k)) * (A * m) := Nat.mul_le_mul_left _ hT
      _ = (Fintype.card (Equiv.Perm (Fin k)) * A) * m := (Nat.mul_assoc _ _ _).symm
      _ ≤ _ := Nat.mul_le_mul_left _ (Nat.div_le_self n k)

theorem OMA.solution : type_of% @OMA.S_mo_297131.main := by
  classical
  intro k
  by_cases hk : k = 0
  · subst k
    refine ⟨1, by decide, 0, ?_⟩
    intro n _
    constructor
    · intro M hM
      obtain ⟨g, hg, _⟩ := hM (Equiv.refl _)
      simpa using (card_pos.mpr ⟨g, hg⟩ : 0 < M.card)
    · simpa using zero_cover n
  · have hk' : 0 < k := Nat.pos_of_ne_zero hk
    obtain ⟨C, hC⟩ := upper_bound k hk'
    refine ⟨max 2 C, (show 0 < 2 by decide).trans_le (le_max_left _ _), k * (2 * k + 1), ?_⟩
    intro n hn
    simp only [if_neg hk]
    constructor
    · intro M hM
      exact (lower_bound hk' hM).trans (Nat.mul_le_mul_right _ (le_max_left _ _))
    · obtain ⟨M, hM, hcard⟩ := hC n hn
      exact ⟨M, hM, hcard.trans (Nat.mul_le_mul_right _ (le_max_right _ _))⟩
