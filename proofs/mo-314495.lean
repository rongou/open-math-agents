import OMAStatements.S_mo_314495

-- Crux: ∀ (n : ℕ) (s : Orders 3 n), valid s → 9 * (General.rainbows s).card ≤ n ^ 3.

namespace OMA.S_mo_314495

open General Finset

-- The potential is quadratic on each side of the rank threshold 2B/3.
private noncomputable def rankH (B x : ℝ) : ℝ := x ^ 2 - 3 * (max 0 (x - 2 * B / 3)) ^ 2

private lemma rankH_le_sq (B x : ℝ) : rankH B x ≤ x ^ 2 := by
  unfold rankH
  nlinarith [sq_nonneg (max 0 (x - 2 * B / 3))]

private lemma rankH_low {B x : ℝ} (hx : x ≤ 2 * B / 3) :
    rankH B x = x ^ 2 := by
  unfold rankH
  rw [max_eq_left (by linarith : x - 2 * B / 3 ≤ 0)]
  ring

private lemma rankH_high {B x : ℝ} (hx : 2 * B / 3 ≤ x) :
    rankH B x = 2 * B ^ 2 / 3 - 2 * (x - B) ^ 2 := by
  unfold rankH
  rw [max_eq_right (by linarith : 0 ≤ x - 2 * B / 3)]
  ring

private lemma rankH_pair (B x y : ℝ) :
    rankH B x + rankH B y ≤ 2 * B ^ 2 / 3 + 2 * (x + y - B) ^ 2 := by
  rcases le_total x (2 * B / 3) with hx | hx <;>
    rcases le_total y (2 * B / 3) with hy | hy
  · rw [rankH_low hx, rankH_low hy]
    nlinarith [sq_nonneg (x + y - 4 * B / 3),
      mul_nonneg (sub_nonneg.mpr hx) (sub_nonneg.mpr hy)]
  · rw [rankH_low hx, rankH_high hy]
    nlinarith [sq_nonneg (x + 2 * y - 2 * B)]
  · rw [rankH_high hx, rankH_low hy]
    nlinarith [sq_nonneg (2 * x + y - 2 * B)]
  · rw [rankH_high hx, rankH_high hy]
    nlinarith [sq_nonneg (x - y), sq_nonneg (x + y - 4 * B / 3)]

private lemma rankH_nonneg_triple {B x y z : ℝ} (hx : 0 ≤ x) (hy : 0 ≤ y)
    (hz : 0 ≤ z) (hs : x + y + z = B) :
    rankH B x + rankH B y + rankH B z ≤ 2 * B ^ 2 / 3 := by
  by_cases hx' : x ≤ 2 * B / 3
  · by_cases hy' : y ≤ 2 * B / 3
    · by_cases hz' : z ≤ 2 * B / 3
      · rw [rankH_low hx', rankH_low hy', rankH_low hz']
        nlinarith [mul_nonneg hx (sub_nonneg.mpr hx'), mul_nonneg hy (sub_nonneg.mpr hy'),
          mul_nonneg hz (sub_nonneg.mpr hz')]
      · rw [rankH_high (le_of_not_ge hz')]
        nlinarith [rankH_le_sq B x, rankH_le_sq B y, mul_nonneg hx hy]
    · rw [rankH_high (le_of_not_ge hy')]
      nlinarith [rankH_le_sq B x, rankH_le_sq B z, mul_nonneg hx hz]
  · rw [rankH_high (le_of_not_ge hx')]
    nlinarith [rankH_le_sq B y, rankH_le_sq B z, mul_nonneg hy hz]

private lemma rankH_neg_first {B x y z u v w : ℝ} (hx : x < 0)
    (hs : x + y + z = B) (ht : u + v + w = 0) (hu : 0 ≤ x + u) :
    rankH B x + rankH B y + rankH B z ≤
      2 * B ^ 2 / 3 + 2 * (u ^ 2 + v ^ 2 + w ^ 2) := by
  have hsq : x ^ 2 ≤ u ^ 2 := by
    nlinarith [mul_nonneg hu (show 0 ≤ u - x by linarith)]
  have hsum : (y + z - B) ^ 2 = x ^ 2 := by rw [show y + z - B = -x by linarith]; ring
  have huvw : (v + w) ^ 2 = u ^ 2 := by rw [show v + w = -u by linarith]; ring
  nlinarith [rankH_pair B y z, rankH_le_sq B x, sq_nonneg (v - w)]

private lemma rankH_triple {B x y z u v w : ℝ}
    (hs : x + y + z = B) (ht : u + v + w = 0)
    (hu : 0 ≤ x + u) (hv : 0 ≤ y + v) (hw : 0 ≤ z + w) :
    rankH B x + rankH B y + rankH B z ≤
      2 * B ^ 2 / 3 + 2 * (u ^ 2 + v ^ 2 + w ^ 2) := by
  by_cases hx : 0 ≤ x
  · by_cases hy : 0 ≤ y
    · by_cases hz : 0 ≤ z
      · nlinarith [rankH_nonneg_triple hx hy hz hs, sq_nonneg u, sq_nonneg v, sq_nonneg w]
      · have h := rankH_neg_first (lt_of_not_ge hz) (show z + x + y = B by linarith)
            (show w + u + v = 0 by linarith) hw
        linarith
    · have h := rankH_neg_first (lt_of_not_ge hy) (show y + x + z = B by linarith)
          (show v + u + w = 0 by linarith) hv
      linarith
  · exact rankH_neg_first (lt_of_not_ge hx) hs ht hu

private noncomputable def rankF (N r : ℝ) : ℝ := rankH N r / 2

private lemma rankF_shift (A B x : ℝ) :
    rankF (A + B) (2 * A / 3 + x) =
      2 * A ^ 2 / 9 + 2 * A * x / 3 + rankH B x / 2 := by
  unfold rankF rankH
  rw [show 2 * A / 3 + x - 2 * (A + B) / 3 = x - 2 * B / 3 by ring]
  ring

-- The a, b, c counts are majority wins by the omitted order. The d, e, f counts are
-- minority wins by the winning order.
private lemma rank_potential {N a b c d e f : ℝ}
    (hd : 0 ≤ d) (he : 0 ≤ e) (hf : 0 ≤ f)
    (hN : a + b + c + (d + e + f) = N) :
    rankF N (b + c + d) + rankF N (a + c + e) + rankF N (a + b + f) ≤
      N ^ 2 / 3 + (a ^ 2 + b ^ 2 + c ^ 2) := by
  let A := a + b + c
  let B := d + e + f
  let u := a - A / 3
  let v := b - A / 3
  let w := c - A / 3
  have hsum : u + v + w = 0 := by dsimp [u, v, w, A]; ring
  have h := rankH_triple (B := B) (x := d - u) (y := e - v) (z := f - w)
    (by dsimp [B]; linarith) hsum (by linarith) (by linarith) (by linarith)
  rw [← hN]
  change rankF (A + B) _ + rankF (A + B) _ + rankF (A + B) _ ≤ _
  rw [show b + c + d = 2 * A / 3 + (d - u) by dsimp [A,u]; ring,
    show a + c + e = 2 * A / 3 + (e - v) by dsimp [A,v]; ring,
    show a + b + f = 2 * A / 3 + (f - w) by dsimp [A,w]; ring,
    rankF_shift _ _ _, rankF_shift _ _ _, rankF_shift _ _ _]
  dsimp [A, B, u, v, w] at h ⊢
  linarith only [h]

noncomputable section
open scoped Classical

private def R {ι α : Type*} (s : ι → α → ℤ) :=
  {p : ι → α // Function.Injective p ∧ ∀ i j, s i (p j) ≤ s i (p i)}

private instance {ι α : Type*} [Fintype ι] [Fintype α] (s : ι → α → ℤ) :
    Fintype (R s) := by unfold R; infer_instance

private lemma card_R {k n : ℕ} (s : Orders k n) :
    Fintype.card (R s) = (rainbows s).card := by
  let e : R s ≃ ↥(rainbows s) :=
    Equiv.subtypeEquivRight (fun p => by
      change _ ↔ p ∈ rainbows s
      exact (show p ∈ rainbows s ↔ _ by rw [rainbows, mem_filter]; simp only [mem_univ, true_and]; rfl).symm)
  simpa using Fintype.card_congr e

private lemma pivot_mem_cut {k n : ℕ} {s : Orders k n} {p : Fin k → Fin n}
    (hp : pivot s p) (i : Fin k) : p i ∈ cut s p := by
  exact mem_filter.mpr ⟨mem_univ _, fun j => hp j i⟩

private lemma pivot_cut_inj {k n : ℕ} {s : Orders k n} (hs : valid s)
    {p q : Fin k → Fin n} (hp : pivot s p) (hq : pivot s q)
    (he : cut s p = cut s q) : p = q := by
  funext i
  apply hs i
  apply le_antisymm
  · have h := pivot_mem_cut hp i
    rw [he] at h
    exact (mem_filter.mp h).2 i
  · have h := pivot_mem_cut hq i
    rw [← he] at h
    exact (mem_filter.mp h).2 i

private lemma R_le_count {k n : ℕ} {s : Orders k n} (hs : valid s) :
    Fintype.card (R s) ≤ count s := by
  classical
  rw [card_R]
  apply card_le_card_of_injOn (cut s)
  · intro p hp
    exact mem_image.mpr ⟨p, mem_univ _, rfl⟩
  · intro p hp q hq he
    exact pivot_cut_inj hs (mem_filter.mp hp).2.2 (mem_filter.mp hq).2.2 he

-- A nonempty cut is determined by the coordinate maxima of its own points.
private lemma canonical {k n : ℕ} (s : Orders k n) (a : Fin k → Fin n)
    (hne : (cut s a).Nonempty) : ∃ p, pivot s p ∧ cut s p = cut s a := by
  classical
  have h (i : Fin k) := Finset.exists_max_image (cut s a) (s i) hne
  choose p hp hpmax using h
  refine ⟨p, fun i j => hpmax i (p j) (hp j), ?_⟩
  ext x
  simp only [cut, mem_filter, mem_univ, true_and]
  exact ⟨fun hx i => (hx i).trans ((mem_filter.mp (hp i)).2 i),
    fun hx i => hpmax i x (by simpa [cut] using hx)⟩

private lemma collision_bound {k n : ℕ} (hk : 0 < k) :
    ((univ : Finset (Fin k → Fin n)).filter (fun p => ¬ Function.Injective p)).card
      ≤ k ^ 2 * n ^ (k-1) := by
  classical
  obtain ⟨l, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hk.ne'
  let f (t : Fin (l+1) × Fin l × (Fin l → Fin n)) : Fin (l+1) → Fin n :=
    t.1.insertNth (t.2.2 t.2.1) t.2.2
  have hc : ((univ : Finset (Fin (l+1) → Fin n)).filter
      (fun p => ¬ Function.Injective p)) ⊆ univ.image f := by
    intro p hp
    have hp' := (mem_filter.mp hp).2
    unfold Function.Injective at hp'
    push_neg at hp'
    obtain ⟨i, j, hij, hn⟩ := hp'
    obtain ⟨j', rfl⟩ := Fin.exists_succAbove_eq (show j ≠ i from Ne.symm hn)
    exact mem_image.mpr ⟨(i, j', p ∘ i.succAbove), mem_univ _,
      by
        change i.insertNth (p (i.succAbove j')) (p ∘ i.succAbove) = p
        rw [← hij]
        exact Fin.insertNth_self_removeNth i p⟩
  calc
    _ ≤ (univ.image f).card := card_le_card hc
    _ ≤ (univ : Finset (Fin (l+1) × Fin l × (Fin l → Fin n))).card := card_image_le
    _ ≤ _ := by
      simp only [card_univ, Fintype.card_prod, Fintype.card_fin,
        Fintype.card_fun, Nat.succ_eq_add_one, Nat.add_sub_cancel]
      rw [pow_two, Nat.mul_assoc]
      exact Nat.mul_le_mul_left _ (Nat.mul_le_mul_right _ (by omega))

private lemma count_le_R_collision {k n : ℕ} {s : Orders k n} {bound : ℕ}
    (hbound : ((univ : Finset (Fin k → Fin n)).filter (fun p => ¬ Function.Injective p)).card ≤ bound) :
    count s ≤ Fintype.card (R s) + bound + 1 := by
  classical
  let bad := (univ : Finset (Fin k → Fin n)).filter (fun p => ¬ Function.Injective p)
  have hsub : univ.image (cut s) ⊆
      insert ∅ ((rainbows s).image (cut s) ∪ bad.image (cut s)) := by
    rintro S hS
    obtain ⟨a, _, rfl⟩ := mem_image.mp hS
    by_cases ha : (cut s a).Nonempty
    · obtain ⟨p, hp, he⟩ := canonical s a ha
      rw [← he]
      apply mem_insert_of_mem
      by_cases hi : Function.Injective p
      · exact mem_union_left _ (mem_image.mpr ⟨p, by simp [rainbows, hi, hp], rfl⟩)
      · exact mem_union_right _ (mem_image.mpr ⟨p, by simp [bad, hi], rfl⟩)
    · rw [not_nonempty_iff_eq_empty.mp ha]
      exact mem_insert_self _ _
  have h := card_le_card hsub
  have hi := card_insert_le ∅ ((rainbows s).image (cut s) ∪ bad.image (cut s))
  have hu := card_union_le ((rainbows s).image (cut s)) (bad.image (cut s))
  have hr : ((rainbows s).image (cut s)).card ≤ (rainbows s).card := card_image_le
  have hb : (bad.image (cut s)).card ≤ bad.card := card_image_le
  have hbc : bad.card ≤ bound := hbound
  rw [card_R]
  unfold count
  omega

private lemma count_le_R {k n : ℕ} {s : Orders k n} (hk : 0 < k) :
    count s ≤ Fintype.card (R s) + k ^ 2 * n ^ (k-1) + 1 :=
  count_le_R_collision (collision_bound hk)

private noncomputable def rankEquiv {α : Type*} [Fintype α] (v : α → ℤ)
    (hv : Function.Injective v) : α ≃ Fin (Fintype.card α) := by
  let S := univ.image v
  have hc : S.card = Fintype.card α := by simp [S, card_image_of_injective _ hv]
  let e : α ≃ ↥S := Equiv.ofBijective (fun x => ⟨v x, mem_image.mpr ⟨x, mem_univ _, rfl⟩⟩)
    ⟨fun _ _ h => hv (congrArg (fun z : {z : ℤ // z ∈ S} => z.val) h), by
      rintro ⟨x, hx⟩
      obtain ⟨y, _, rfl⟩ := mem_image.mp hx
      exact ⟨y, rfl⟩⟩
  exact e.trans (S.orderIsoOfFin hc).symm.toEquiv

private lemma rankEquiv_le {α : Type*} [Fintype α] (v : α → ℤ)
    (hv : Function.Injective v) (x y : α) :
    rankEquiv v hv x ≤ rankEquiv v hv y ↔ v x ≤ v y := by
  unfold rankEquiv
  exact OrderIso.le_iff_le _

private lemma R_norm {k n : ℕ} {s : Orders k n} (hs : valid s) :
    Fintype.card (R s) ≤ templateCount k n := by
  let t : Templates k n := fun i => (rankEquiv (s i) (hs i)).trans (finCongr (Fintype.card_fin n))
  have hle (i : Fin k) (x y : Fin n) : scores t i x ≤ scores t i y ↔ s i x ≤ s i y := by
    unfold scores
    rw [Int.ofNat_le]
    change (rankEquiv (s i) (hs i) x).val ≤ (rankEquiv (s i) (hs i) y).val ↔ _
    exact rankEquiv_le (s i) (hs i) x y
  let e : R s ≃ R (scores t) := Equiv.subtypeEquivRight (by
    intro p
    simp only [hle])
  rw [Fintype.card_congr e, card_R]
  exact le_sup (f := fun t : Templates k n => (rainbows (scores t)).card) (mem_univ t)

private lemma scores_valid {k m : ℕ} (t : Templates k m) : valid (scores t) := by
  intro i x y h
  apply (t i).injective
  apply Fin.ext
  unfold scores at h
  exact_mod_cast h

private lemma best_card (k m : ℕ) :
    Fintype.card (R (scores (bestTemplate k m))) = templateCount k m := by
  rw [card_R]
  exact (maximizingTemplate k m).property

private lemma blocks_lt {k m n : ℕ} (t : Templates k m) (hm : 0 < m)
    (i : Fin k) (x y : Fin n)
    (h : scores t i ⟨x.val % m, Nat.mod_lt _ hm⟩ <
      scores t i ⟨y.val % m, Nat.mod_lt _ hm⟩) :
    blocks t hm n i x < blocks t hm n i y := by
  have hx : (x.val : ℤ) < (n : ℤ) := by exact_mod_cast x.isLt
  have hn : (0 : ℤ) ≤ n := by positivity
  have hy : (0 : ℤ) ≤ y.val := by positivity
  have h' : scores t i ⟨x.val % m, Nat.mod_lt _ hm⟩ + 1 ≤
      scores t i ⟨y.val % m, Nat.mod_lt _ hm⟩ := by omega
  have := mul_le_mul_of_nonneg_left h' hn
  unfold blocks
  linarith

private lemma blocks_valid {k m n : ℕ} (t : Templates k m) (hm : 0 < m) :
    valid (blocks t hm n) := by
  intro i x y h
  rcases lt_trichotomy (scores t i ⟨x.val % m, Nat.mod_lt _ hm⟩)
      (scores t i ⟨y.val % m, Nat.mod_lt _ hm⟩) with hl | he | hg
  · exact ((blocks_lt t hm i x y hl).ne h).elim
  · apply Fin.ext
    unfold blocks at h
    rw [he] at h
    exact_mod_cast (add_left_cancel h)
  · exact ((blocks_lt t hm i y x hg).ne h.symm).elim

private lemma blocks_R {k m n : ℕ} (t : Templates k m) (hm : 0 < m) :
    Fintype.card (R (scores t)) * (n / m)^k ≤ Fintype.card (R (blocks t hm n)) := by
  let lift (x : Fin m) (j : Fin (n/m)) : Fin n :=
    ⟨m * j.val + x.val, by
      calc
        _ < m * j.val + m := Nat.add_lt_add_left x.isLt _
        _ = m * (j.val + 1) := by rw [Nat.mul_succ]
        _ ≤ m * (n/m) := Nat.mul_le_mul_left _ j.isLt
        _ ≤ n := Nat.mul_div_le n m⟩
  have hmod (x : Fin m) (j : Fin (n/m)) : (lift x j).val % m = x.val := by
    simp [lift, Nat.mul_comm m j.val, Nat.mod_eq_of_lt x.isLt]
  have hdiv (x : Fin m) (j : Fin (n/m)) : (lift x j).val / m = j.val := by
    rw [show (lift x j).val = x.val + m * j.val by simp [lift, Nat.add_comm],
      Nat.add_mul_div_left _ _ hm, Nat.div_eq_of_lt x.isLt, zero_add]
  let F (q : R (scores t) × (Fin k → Fin (n/m))) : R (blocks t hm n) :=
    ⟨fun i => lift (q.1.val i) (q.2 i), by
      constructor
      · intro i j h
        apply q.1.property.1
        apply Fin.ext
        simpa only [hmod] using congrArg (fun x : Fin n => x.val % m) h
      · intro i j
        by_cases hij : j = i
        · subst j; exact le_rfl
        · apply (blocks_lt t hm i _ _ _).le
          have hp := q.1.property.2 i j
          have hne : scores t i (q.1.val j) ≠ scores t i (q.1.val i) :=
            fun h => hij (q.1.property.1 (scores_valid t i h))
          simpa only [hmod] using lt_of_le_of_ne hp hne⟩
  have hF : Function.Injective F := by
    intro p q h
    have he (i : Fin k) : lift (p.1.val i) (p.2 i) = lift (q.1.val i) (q.2 i) := congrFun (congrArg Subtype.val h) i
    apply Prod.ext
    · apply Subtype.ext
      funext i
      apply Fin.ext
      simpa only [hmod] using congrArg (fun x : Fin n => x.val % m) (he i)
    · funext i
      apply Fin.ext
      simpa only [hdiv] using congrArg (fun x : Fin n => x.val / m) (he i)
  simpa using Fintype.card_le_of_injective F hF

private lemma density_nonneg (k m : ℕ) : 0 ≤ templateDensity k m := by
  unfold templateDensity
  positivity

private lemma density_le_one (k m : ℕ) : templateDensity k m ≤ 1 := by
  by_cases hm : m = 0 ∧ 0 < k
  · simp [templateDensity, hm.1, Nat.ne_of_gt hm.2, zero_pow]
  have hn : (0 : ℝ) < (m : ℝ)^k := by
    by_cases h : m = 0
    · have hk : k = 0 := by omega
      simp [hk]
    · positivity
  apply (div_le_iff₀ hn).2
  have h := Fintype.card_le_of_injective (fun p : R (scores (bestTemplate k m)) => p.val)
    (fun _ _ he => Subtype.ext he)
  rw [best_card] at h
  simp at h
  simp only [one_mul]
  exact_mod_cast (show templateCount k m ≤ m^k from h)

private lemma coefficient_ge (k m : ℕ) : templateDensity k m ≤ coefficient k :=
  le_csSup ⟨1, by rintro _ ⟨j, rfl⟩; exact density_le_one k j⟩ ⟨m, rfl⟩

private lemma coefficient_le (k : ℕ) {b : ℝ} (h : ∀ m, templateDensity k m ≤ b) :
    coefficient k ≤ b :=
  csSup_le (Set.range_nonempty _) (by rintro _ ⟨j, rfl⟩; exact h j)

private lemma coefficient_pos (k : ℕ) (hk : 0 < k) :
    1 / (k : ℝ)^k ≤ coefficient k := by
  let t : Templates k k := fun i => Equiv.swap i ⟨k-1, by omega⟩
  have hp : (id : Fin k → Fin k) ∈ rainbows (scores t) := by
    classical
    apply mem_filter.mpr
    refine ⟨mem_univ _, Function.injective_id, ?_⟩
    intro i j
    simp only [scores, id, t, Equiv.swap_apply_left]
    exact_mod_cast (show (t i j).val ≤ k-1 by have := (t i j).isLt; omega)
  have h : 1 ≤ templateCount k k :=
    (Nat.succ_le_of_lt (card_pos.mpr ⟨_, hp⟩)).trans (le_sup (f := fun t : Templates k k =>
      (rainbows (scores t)).card) (mem_univ t))
  exact (div_le_div_of_nonneg_right (by exact_mod_cast h) (by positivity)).trans (coefficient_ge k k)

private def Anti {α : Type*} (s : Fin 3 → α → ℤ) : Prop :=
  ∀ ⦃x y⦄, (∀ i, s i x ≤ s i y) → x = y

private def Rival {α : Type*} (s : Fin 3 → α → ℤ) (x : α) (c : Fin 3) :=
  {y : α // ∀ i, i ≠ c → s i y < s i x}

private instance {α : Type*} [Fintype α] (s : Fin 3 → α → ℤ) (x : α) (c : Fin 3) :
    Fintype (Rival s x c) := by unfold Rival; infer_instance

private lemma rival_ne {α : Type*} {s : Fin 3 → α → ℤ} {x : α} {c : Fin 3}
    (y : Rival s x c) : y.val ≠ x := by
  intro h
  have ⟨i, hi⟩ : ∃ i : Fin 3, i ≠ c := by
    fin_cases c <;> first | exact ⟨0, by decide⟩ | exact ⟨1, by decide⟩
  exact (lt_irrefl _ (h ▸ y.property i hi))

private lemma rival_color {α : Type*} {s : Fin 3 → α → ℤ} (ha : Anti s)
    {x y : α} {c d : Fin 3}
    (hc : ∀ i, i ≠ c → s i y < s i x) (hd : ∀ i, i ≠ d → s i y < s i x) : c = d := by
  by_contra hne
  have hxy := ha (fun i => by
    by_cases h : i = c
    · subst i; exact (hd c hne).le
    · exact (hc i h).le)
  exact rival_ne (show Rival s x c from ⟨y, hc⟩) hxy

private lemma fin3_others (P : Fin 3 → Prop) (i : Fin 3) :
    (∀ j, j ≠ i → P j) ↔ (0 ≠ i → P 0) ∧ (1 ≠ i → P 1) ∧ (2 ≠ i → P 2) := by
  refine ⟨fun h => ⟨h 0, h 1, h 2⟩, ?_⟩
  rintro ⟨h0,h1,h2⟩ j
  fin_cases j <;> first | exact h0 | exact h1 | exact h2

-- In an antichain, each distinct pair contributes two wins in one direction and one in
-- the other.
private lemma rank_counts {α : Type*} [Fintype α] (s : Fin 3 → α → ℤ)
    (hs : ∀ i, Function.Injective (s i)) (ha : Anti s) (x : α) :
    let a (i : Fin 3) := ((Fintype.card (Rival s x i) : ℕ) : ℝ)
    let b (i : Fin 3) := ∑ y : α, if ∀ j, j ≠ i → s j x < s j y then (1 : ℝ) else 0
    (∑ i, a i) + (∑ i, b i) = (Fintype.card α : ℝ) - 1 ∧
      ∀ i, ((rankEquiv (s i) (hs i) x).val : ℝ) = (∑ j, a j) - a i + b i := by
  classical
  have h01 : (0 : Fin 3) ≠ 1 := by decide
  have h02 : (0 : Fin 3) ≠ 2 := by decide
  have h12 : (1 : Fin 3) ≠ 2 := by decide
  have h10 := Ne.symm h01
  have h20 := Ne.symm h02
  have h21 := Ne.symm h12
  let A (y : α) (i : Fin 3) : ℝ := if ∀ j, j ≠ i → s j y < s j x then 1 else 0
  let B (y : α) (i : Fin 3) : ℝ := if ∀ j, j ≠ i → s j x < s j y then 1 else 0
  have hA (i : Fin 3) : ((Fintype.card (Rival s x i) : ℕ) : ℝ) = ∑ y, A y i := by
    unfold A
    rw [Finset.sum_ite]
    simp only [sum_const, nsmul_eq_mul, mul_one, mul_zero, add_zero]
    congr 1
    apply Fintype.card_ofFinset <;> intro y <;> simp <;> rfl
  have hxy (y : α) :
      ((∑ i, A y i) + (∑ i, B y i) = if y = x then 0 else 1) ∧
      ∀ i, (if s i y < s i x then (1 : ℝ) else 0) = (∑ j, A y j) - A y i + B y i := by
    by_cases h : y = x
    · subst y
      simp only [Fin.sum_univ_three, A, B, fin3_others]
      constructor <;> simp (config := {decide := false}) [Fin.reduceEq]
    have hd (i : Fin 3) : s i y ≠ s i x := fun he => h (hs i he)
    have hlt : ¬ (s 0 y < s 0 x ∧ s 1 y < s 1 x ∧ s 2 y < s 2 x) := by
      rintro ⟨h0, h1, h2⟩
      apply h
      apply ha
      intro i
      fin_cases i <;> first | exact h0.le | exact h1.le | exact h2.le
    have hgt : ¬ (s 0 x < s 0 y ∧ s 1 x < s 1 y ∧ s 2 x < s 2 y) := by
      rintro ⟨h0, h1, h2⟩
      apply h
      symm
      apply ha
      intro i
      fin_cases i <;> first | exact h0.le | exact h1.le | exact h2.le
    rcases (hd 0).lt_or_gt with h0 | h0 <;> rcases (hd 1).lt_or_gt with h1 | h1 <;>
      rcases (hd 2).lt_or_gt with h2 | h2
    all_goals first
      | exact (hlt ⟨h0, h1, h2⟩).elim
      | exact (hgt ⟨h0, h1, h2⟩).elim
      | constructor
        · simp only [Fin.sum_univ_three, A, B, fin3_others]
          norm_num [h, h0, h1, h2, not_lt_of_gt, h01, h02, h12, h10, h20, h21]
        · intro i
          rcases (show i = 0 ∨ i = 1 ∨ i = 2 by fin_cases i <;> decide) with rfl | rfl | rfl <;>
            simp only [Fin.sum_univ_three, A, B, fin3_others] <;>
            norm_num [h0, h1, h2, not_lt_of_gt, h01, h02, h12, h10, h20, h21]
  have hRank (i : Fin 3) :
      ((rankEquiv (s i) (hs i) x).val : ℝ) = ∑ y, if s i y < s i x then (1 : ℝ) else 0 := by
    let e := rankEquiv (s i) (hs i)
    have he (y : α) : e y < e x ↔ s i y < s i x := by
      simpa only [not_le] using not_congr (rankEquiv_le (s i) (hs i) x y)
    have hj : Fintype.card {y : α // s i y < s i x} = (e x).val := by
      let f : {y : α // s i y < s i x} ≃ Fin (e x).val :=
        { toFun := fun y => ⟨(e y.val).val, (he _).mpr y.property⟩
          invFun := fun j => ⟨e.symm ⟨j.val, j.isLt.trans (e x).isLt⟩,
            (he _).1 (by rw [e.apply_symm_apply]; exact j.isLt)⟩
          left_inv := by intro y; simp
          right_inv := by intro j; simp }
      simpa using Fintype.card_congr f
    rw [← hj]
    rw [Finset.sum_ite]
    simp only [sum_const, nsmul_eq_mul, mul_one, mul_zero, add_zero]
    congr 1
    apply Fintype.card_ofFinset <;> intro y <;> simp <;> rfl
  change ((∑ i, _) + ∑ i, ∑ y, B y i) = _ ∧ _
  simp_rw [hA]
  constructor
  · rw [sum_comm, sum_comm (s := (univ : Finset (Fin 3))), ← sum_add_distrib]
    simp_rw [fun y => (hxy y).1]
    simp [Finset.sum_ite, Finset.filter_ne', Finset.card_erase_of_mem, Nat.cast_sub,
      show 1 ≤ Fintype.card α from Fintype.card_pos_iff.mpr ⟨x⟩]
  · intro i
    rw [hRank]
    simp_rw [fun y => (hxy y).2 i]
    rw [sum_add_distrib, sum_sub_distrib, sum_comm]

private lemma rankF_nonneg {N r : ℝ} (hr : 0 ≤ r) (hrN : r ≤ N) :
    0 ≤ rankF N r := by
  unfold rankF
  rcases le_total r (2 * N / 3) with h | h
  · rw [rankH_low h]; positivity
  · rw [rankH_high h]
    nlinarith [mul_nonneg (sub_nonneg.mpr hrN) (show 0 ≤ r - 2*N/3 by linarith),
      sq_nonneg N]

private noncomputable def rankPrimitive (N r : ℝ) :=
  r^3 / 6 - (max 0 (r - 2*N/3))^3 / 2

private lemma rank_step {N r : ℝ} (hr : 0 ≤ r) (hrN : r ≤ N) :
    rankPrimitive N (r+1) - rankPrimitive N r ≤ rankF N r + N + 1 := by
  have ht : 3 * (max 0 (r - 2*N/3))^2 ≤
      (max 0 (r+1 - 2*N/3))^3 - (max 0 (r - 2*N/3))^3 := by
    rcases le_total (r - 2*N/3) 0 with h | h
    · rw [max_eq_left h]
      have := pow_nonneg (le_max_left 0 (r+1-2*N/3)) 3
      nlinarith
    · rw [max_eq_right h, max_eq_right (show 0 ≤ r+1-2*N/3 by linarith)]
      nlinarith [sq_nonneg (r - 2*N/3)]
  unfold rankPrimitive rankF rankH
  nlinarith

private lemma rank_sum (n : ℕ) :
    ∑ i : Fin (n+1), rankF n i.val ≥ 4/27 * (n : ℝ)^3 - (n : ℝ) * (n+1) := by
  have telesc (m : ℕ) (hm : m ≤ n) :
      rankPrimitive n m - rankPrimitive n 0 ≤
        (∑ j ∈ range m, rankF n j) + (m : ℝ) * (n + 1) := by
    induction m with
    | zero => simp
    | succ m ih =>
      rw [sum_range_succ, Nat.cast_succ]
      have hmn : (m : ℝ) ≤ n := by exact_mod_cast (show m ≤ n by omega)
      linarith [ih (by omega), rank_step (by positivity : 0 ≤ (m : ℝ)) hmn]
  have h0 : rankPrimitive n 0 = 0 := by
    unfold rankPrimitive
    rw [max_eq_left (by have := Nat.cast_nonneg (α := ℝ) n; linarith : 0 - 2*(n:ℝ)/3 ≤ 0)]
    ring
  have hn : rankPrimitive n n = 4/27 * (n : ℝ)^3 := by
    unfold rankPrimitive
    rw [max_eq_right (by linarith [Nat.cast_nonneg (α := ℝ) n])]
    ring
  have hh := telesc n le_rfl
  rw [h0, hn] at hh
  rw [Fin.sum_univ_eq_sum_range (fun j : ℕ => rankF n (j : ℝ)), sum_range_succ]
  linarith [rankF_nonneg (Nat.cast_nonneg (α := ℝ) n) (le_refl (n : ℝ))]

private lemma rival_square_lower {α : Type*} [Fintype α] (s : Fin 3 → α → ℤ)
    (hs : ∀ i, Function.Injective (s i)) (ha : Anti s) :
    (Fintype.card α : ℝ)^3 / 9 - 8 * (Fintype.card α : ℝ)^2 ≤
      ∑ x : α, ∑ i : Fin 3, (Fintype.card (Rival s x i) : ℝ)^2 := by
  classical
  let N := Fintype.card α
  by_cases hz : N = 0
  · change (N : ℝ)^3 / 9 - 8 * (N : ℝ)^2 ≤ _
    rw [hz]
    simp only [Nat.cast_zero, zero_pow (by decide : 3 ≠ 0), zero_pow (by decide : 2 ≠ 0),
      zero_div, mul_zero, sub_zero]
    positivity
  obtain ⟨n, hn⟩ : ∃ n, N = n+1 := ⟨N-1, by omega⟩
  let F (x : α) (i : Fin 3) := rankF n (rankEquiv (s i) (hs i) x).val
  have hp (x : α) : (∑ i, F x i) ≤ (n : ℝ)^2 / 3 +
      ∑ i : Fin 3, (Fintype.card (Rival s x i) : ℝ)^2 := by
    have h := rank_counts s hs ha x
    dsimp only at h
    change (∑ i, F x i) ≤ _
    have hf (i : Fin 3) := h.2 i
    simp only [F, Fin.sum_univ_three, hf]
    have ht := h.1
    change _ = (N : ℝ)-1 at ht
    rw [hn, Nat.cast_succ, add_sub_cancel_right] at ht
    simp only [Fin.sum_univ_three] at ht
    have hb (i : Fin 3) : (0 : ℝ) ≤
        ∑ y : α, if ∀ j, j ≠ i → s j x < s j y then 1 else 0 := by
      apply sum_nonneg; intro y hy; split <;> norm_num
    have hpot := rank_potential (hb 0) (hb 1) (hb 2) ht
    convert hpot using 1 <;> ring
  have htotal := sum_le_sum (fun x (_ : x ∈ (univ : Finset α)) => hp x)
  rw [sum_comm, sum_add_distrib] at htotal
  simp only [sum_const, card_univ, nsmul_eq_mul] at htotal
  have hl (i : Fin 3) : 4/27 * (n : ℝ)^3 - (n : ℝ) * (n+1) ≤ ∑ x, F x i := by
    let e := (rankEquiv (s i) (hs i)).trans (finCongr hn)
    calc
      _ ≤ ∑ j : Fin (n+1), rankF n j.val := rank_sum n
      _ = ∑ x : α, F x i := (e.sum_comp (fun j : Fin (n+1) => rankF n j.val)).symm
  have hlow := sum_le_sum (fun i (_ : i ∈ (univ : Finset (Fin 3))) => hl i)
  simp only [sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul, Nat.cast_ofNat] at hlow
  change (N : ℝ)^3 / 9 - 8 * (N : ℝ)^2 ≤ _
  rw [hn, Nat.cast_succ]
  change _ ≤ (N : ℝ) * _ + _ at htotal
  rw [hn, Nat.cast_succ] at htotal
  nlinarith [Nat.cast_nonneg (α := ℝ) n, sq_nonneg (n : ℝ)]

private abbrev BadTriple {α : Type*} (s : Fin 3 → α → ℤ) :=
  Fin 3 × (Σ x : α, Σ c : Fin 3, Rival s x c × Rival s x c)

private def bad_tuple {α : Type*} {s : Fin 3 → α → ℤ} (q : BadTriple s) : Fin 3 → α :=
  q.1.insertNth q.2.1 ![q.2.2.2.1.val, q.2.2.2.2.val]

private lemma bad_beats {α : Type*} {s : Fin 3 → α → ℤ} (q : BadTriple s)
    {i j : Fin 3} (hi : i ≠ q.2.2.1) (hj : j ≠ q.1) :
    s i (bad_tuple q j) < s i (bad_tuple q q.1) := by
  obtain ⟨j', rfl⟩ := Fin.exists_succAbove_eq hj
  unfold bad_tuple
  rw [Fin.insertNth_apply_same, Fin.insertNth_apply_succAbove]
  fin_cases j'
  · exact q.2.2.2.1.property i hi
  · exact q.2.2.2.2.property i hi

private lemma exists_fin3_other (i j : Fin 3) : ∃ t : Fin 3, t ≠ i ∧ t ≠ j := by
  fin_cases i <;> fin_cases j <;> decide

-- A rainbow gives six ordered triples. A point beating both other points in two orders
-- gives a disjoint class of triples.
private lemma good_bad_le {α : Type*} [Fintype α] (s : Fin 3 → α → ℤ)
    (hs : ∀ i, Function.Injective (s i)) (ha : Anti s) :
    6 * Fintype.card (R s) + 3 * ∑ x : α, ∑ i : Fin 3, Fintype.card (Rival s x i)^2 ≤
      (Fintype.card α)^3 := by
  classical
  let good (p : R s × Equiv.Perm (Fin 3)) := p.1.val ∘ p.2
  have hgood : Function.Injective good := by
    rintro ⟨p,e⟩ ⟨q,f⟩ he
    have hq (i : Fin 3) : p.val i = q.val i := by
      apply hs i
      apply le_antisymm
      · obtain ⟨j, hj⟩ := e.surjective i
        have h := congrFun he j
        change p.val (e j) = q.val (f j) at h
        rw [hj] at h
        rw [h]
        exact q.property.2 i _
      · obtain ⟨j, hj⟩ := f.surjective i
        have h := congrFun he j
        change p.val (e j) = q.val (f j) at h
        rw [hj] at h
        exact h ▸ p.property.2 i (e j)
    have h : p = q := Subtype.ext (funext hq)
    subst q
    congr 1
    ext j
    exact congrArg Fin.val (p.property.1 (show p.val (e j) = p.val (f j) from congrFun he j))
  have hbad : Function.Injective (bad_tuple (s := s)) := by
    rintro ⟨l, x, i, y, z⟩ ⟨m, x', j, y', z'⟩ he
    obtain ⟨c,hci,hcj⟩ := exists_fin3_other i j
    have hlm : l = m := by
      by_contra h
      have h1 := bad_beats (s := s) ⟨l,x,i,y,z⟩ hci (Ne.symm h)
      have h2 := bad_beats (s := s) ⟨m,x',j,y',z'⟩ hcj h
      rw [he] at h1
      exact (lt_asymm h1 h2)
    subst m
    have hxx : x = x' := by
      have h := congrFun he l
      simpa only [bad_tuple, Fin.insertNth_apply_same] using h
    subst x'
    have hyy : y.val = y'.val := by
      have h := congrFun he (l.succAbove 0)
      simpa [bad_tuple, Fin.insertNth_apply_succAbove] using h
    have hzz : z.val = z'.val := by
      have h := congrFun he (l.succAbove 1)
      simpa [bad_tuple, Fin.insertNth_apply_succAbove] using h
    have hij : i = j := rival_color ha y.property (by rw [hyy]; exact y'.property)
    subst j
    rw [show y = y' from Subtype.ext hyy, show z = z' from Subtype.ext hzz]
  have hdis (p : R s × Equiv.Perm (Fin 3)) (q : BadTriple s) : good p ≠ bad_tuple q := by
    intro he
    have h (i : Fin 3) (hi : i ≠ q.2.2.1) : p.1.val i = good p q.1 := by
      obtain ⟨j,hj⟩ := p.2.surjective i
      have hj' : good p j = p.1.val i := by simp [good, hj]
      by_cases hq : j = q.1
      · rwa [hq, eq_comm] at hj'
      · have hh := bad_beats q hi hq
        rw [← he, hj'] at hh
        exact (not_lt_of_ge (p.1.property.2 i (p.2 q.1)) hh).elim
    obtain ⟨i, hi⟩ : ∃ i : Fin 3, i ≠ q.2.2.1 := by
      exact (exists_fin3_other q.2.2.1 q.2.2.1).imp (fun _ hh => hh.1)
    obtain ⟨j, hj, hji⟩ := exists_fin3_other q.2.2.1 i
    exact hji (p.1.property.1 ((h j hj).trans (h i hi).symm))
  have hinj : Function.Injective (Sum.elim good (bad_tuple (s := s))) := by
    intro x y h
    cases x <;> cases y
    · exact congrArg Sum.inl (hgood h)
    · exact (hdis _ _ h).elim
    · exact (hdis _ _ h.symm).elim
    · exact congrArg Sum.inr (hbad h)
  simpa [Fintype.card_sum, Fintype.card_prod, Fintype.card_sigma, Fintype.card_fin,
    Fintype.card_perm, Fintype.card_fun, pow_two, Nat.mul_comm, show Nat.factorial 3 = 6 by decide] using
    Fintype.card_le_of_injective _ hinj

private lemma anti_bound {α : Type*} [Fintype α] (s : Fin 3 → α → ℤ)
    (hs : ∀ i, Function.Injective (s i)) (ha : Anti s) :
    9 * Fintype.card (R s) ≤ (Fintype.card α)^3 + 36 * (Fintype.card α)^2 := by
  have h := good_bad_le s hs ha
  have h' := rival_square_lower s hs ha
  have hh : (6 : ℝ) * Fintype.card (R s) +
      3 * ∑ x : α, ∑ i : Fin 3, (Fintype.card (Rival s x i) : ℝ)^2 ≤
        (Fintype.card α : ℝ)^3 := by exact_mod_cast h
  exact_mod_cast (show (9 : ℝ) * Fintype.card (R s) ≤
    (Fintype.card α : ℝ)^3 + 36 * (Fintype.card α : ℝ)^2 by linarith)

private def totalWeight {α : Type*} [Fintype α] (s : Fin 3 → α → ℤ) (w : α → ℕ) : ℕ :=
  ∑ p : R s, ∏ i, w (p.val i)

-- Comparable points cannot occur together in a rainbow. The two endpoint weight transfers
-- therefore average back to the original weighted count.
private lemma transfer_weight {α : Type*} [Fintype α] [DecidableEq α]
    (s : Fin 3 → α → ℤ) (w : α → ℕ) {x y : α} (hne : x ≠ y)
    (hxy : ∀ i, s i x ≤ s i y) (hs : ∀ i, Function.Injective (s i)) :
    let u (a : α) := if a = x then w x + w y else if a = y then 0 else w a
    let v (a : α) := if a = y then w x + w y else if a = x then 0 else w a
    (w x + w y) * totalWeight s w = w x * totalWeight s u + w y * totalWeight s v := by
  dsimp only
  rw [totalWeight, totalWeight, totalWeight, mul_sum, mul_sum, mul_sum, ← sum_add_distrib]
  apply sum_congr rfl
  intro p _
  have hno (i j : Fin 3) (hi : p.val i = x) (hj : p.val j = y) : False := by
    have hp := p.property.2 i j
    rw [hi, hj] at hp
    exact hne (hs i (le_antisymm (hxy i) hp))
  by_cases hx : ∃ i, p.val i = x
  · obtain ⟨i, hi⟩ := hx
    have hy (j : Fin 3) : p.val j ≠ y := fun hj => hno i j hi hj
    have hx' (j : Fin 3) (hj : j ≠ i) : p.val j ≠ x :=
      fun h => hj (p.property.1 (h.trans hi.symm))
    rw [← mul_prod_erase univ (fun j => w (p.val j)) (mem_univ i),
        ← mul_prod_erase univ (fun j => if p.val j = x then w x + w y
            else if p.val j = y then 0 else w (p.val j)) (mem_univ i),
        ← mul_prod_erase univ (fun j => if p.val j = y then w x + w y
            else if p.val j = x then 0 else w (p.val j)) (mem_univ i)]
    have hrest (f : ℕ → ℕ → ℕ) :
        (∏ j ∈ univ.erase i, if p.val j = x then f (w x) (w y)
          else if p.val j = y then 0 else w (p.val j)) = ∏ j ∈ univ.erase i, w (p.val j) := by
      apply prod_congr rfl
      intro j hj
      simp [hx' j (mem_erase.mp hj).1, hy j]
    rw [hrest (· + ·)]
    simp [hi, hne]
    ring
  · by_cases hy : ∃ j, p.val j = y
    · obtain ⟨j, hj⟩ := hy
      have hx' (i : Fin 3) : p.val i ≠ x := fun h => hx ⟨i, h⟩
      have hy' (i : Fin 3) (hi : i ≠ j) : p.val i ≠ y :=
        fun h => hi (p.property.1 (h.trans hj.symm))
      rw [← mul_prod_erase univ (fun i => w (p.val i)) (mem_univ j),
          ← mul_prod_erase univ (fun i => if p.val i = x then w x + w y
              else if p.val i = y then 0 else w (p.val i)) (mem_univ j),
          ← mul_prod_erase univ (fun i => if p.val i = y then w x + w y
              else if p.val i = x then 0 else w (p.val i)) (mem_univ j)]
      have hrest : (∏ i ∈ univ.erase j, if p.val i = y then w x + w y
          else if p.val i = x then 0 else w (p.val i)) = ∏ i ∈ univ.erase j, w (p.val i) := by
        apply prod_congr rfl
        intro i hi
        simp [hx' i, hy' i (mem_erase.mp hi).1]
      rw [hrest]
      simp [hj, hne.symm]
      ring
    · simp [show ∀ i, p.val i ≠ x from fun i h => hx ⟨i,h⟩,
        show ∀ i, p.val i ≠ y from fun i h => hy ⟨i,h⟩]
      ring

set_option maxHeartbeats 1000000 in
private lemma compress_weight {α : Type*} [Fintype α] [DecidableEq α]
    (s : Fin 3 → α → ℤ) (hs : ∀ i, Function.Injective (s i)) (w : α → ℕ) :
    ∃ w' : α → ℕ, ∑ x, w' x = ∑ x, w x ∧ totalWeight s w ≤ totalWeight s w' ∧
      ∀ x y, 0 < w' x → 0 < w' y → (∀ i, s i x ≤ s i y) → x = y := by
  let size (v : α → ℕ) := (univ.filter (fun x => 0 < v x)).card
  suffices h : ∀ m (v : α → ℕ), size v = m →
      ∃ w' : α → ℕ, ∑ x, w' x = ∑ x, v x ∧ totalWeight s v ≤ totalWeight s w' ∧
        ∀ x y, 0 < w' x → 0 < w' y → (∀ i, s i x ≤ s i y) → x = y from h _ w rfl
  intro m
  induction m using Nat.strong_induction_on with
  | h m ih =>
    intro w hm
    by_cases hgood : ∀ x y, 0 < w x → 0 < w y → (∀ i, s i x ≤ s i y) → x = y
    · exact ⟨w, rfl, le_rfl, hgood⟩
    push_neg at hgood
    obtain ⟨x,y,hx,hy,hxy,hne⟩ := hgood
    let u (a : α) := if a = x then w x + w y else if a = y then 0 else w a
    let v (a : α) := if a = y then w x + w y else if a = x then 0 else w a
    have htransfer : (w x + w y) * totalWeight s w =
        w x * totalWeight s u + w y * totalWeight s v := transfer_weight s w hne hxy hs
    have hbetter : totalWeight s w ≤ totalWeight s u ∨ totalWeight s w ≤ totalWeight s v := by
      by_contra! h
      have h1 := Nat.mul_lt_mul_of_pos_left h.1 hx
      have h2 := Nat.mul_lt_mul_of_pos_left h.2 hy
      rw [add_mul] at htransfer
      omega
    let E := ((univ : Finset α).erase x).erase y
    have hE : (univ : Finset α) = insert x (insert y E) := by
      ext z
      simp only [E, mem_univ, mem_insert, mem_erase, and_true, true_iff]
      tauto
    have hxE : x ∉ insert y E := by
      simp [E, hne]
    have hyE : y ∉ E := by
      simp [E]
    have hsplit (f : α → ℕ) : (∑ a, f a) = f x + (f y + ∑ a ∈ E, f a) := by
      conv_lhs => rw [hE, sum_insert hxE, sum_insert hyE]
    have heqU : ∑ a, u a = ∑ a, w a := by
      rw [hsplit _, hsplit _]
      have hrest : ∑ a ∈ E, u a = ∑ a ∈ E, w a := by
        apply sum_congr rfl
        intro a ha
        simp [E] at ha
        simp [u, ha.1, ha.2]
      simp [u, hne, Ne.symm hne, hrest, Nat.add_assoc]
    have heqV : ∑ a, v a = ∑ a, w a := by
      rw [hsplit _, hsplit _]
      have hrest : ∑ a ∈ E, v a = ∑ a ∈ E, w a := by
        apply sum_congr rfl
        intro a ha
        simp [E] at ha
        simp [v, ha.1, ha.2]
      simp [v, hne, Ne.symm hne, hrest, Nat.add_assoc]
    have hsu : size u < size w := by
      apply card_lt_card
      apply Finset.ssubset_iff_subset_ne.mpr
      constructor
      · intro a ha
        simp only [mem_filter, mem_univ, true_and] at *
        by_cases h : a = x
        · simpa [h] using hx
        · by_cases hj : a = y
          · simp [u, Ne.symm hne, hj] at ha
          · simpa [u, h, hj] using ha
      · intro h
        have hy' : y ∈ univ.filter (fun a => 0 < u a) := h.symm ▸ (by simp [hy])
        simp [u, Ne.symm hne] at hy'
    have hsv : size v < size w := by
      apply card_lt_card
      apply Finset.ssubset_iff_subset_ne.mpr
      constructor
      · intro a ha
        simp only [mem_filter, mem_univ, true_and] at *
        by_cases h : a = y
        · simpa [h] using hy
        · by_cases hj : a = x
          · simp [v, hne, hj] at ha
          · simpa [v, h, hj] using ha
      · intro h
        have hx' : x ∈ univ.filter (fun a => 0 < v a) := h.symm ▸ (by simp [hx])
        simp [v, hne] at hx'
    rcases hbetter with h | h
    · obtain ⟨z, hz, hb, hc⟩ := ih (size u) (hm ▸ hsu) u rfl
      exact ⟨z, hz.trans heqU, h.trans hb, hc⟩
    · obtain ⟨z, hz, hb, hc⟩ := ih (size v) (hm ▸ hsv) v rfl
      exact ⟨z, hz.trans heqV, h.trans hb, hc⟩

-- Realize each positive weight as a block. Reversing the internal comparison in order
-- zero keeps each block an antichain.
private lemma weight_bound {α : Type*} [Fintype α] (s : Fin 3 → α → ℤ)
    (hs : ∀ i, Function.Injective (s i)) (w : α → ℕ) :
    9 * totalWeight s w ≤ (∑ x, w x)^3 + 36 * (∑ x, w x)^2 := by
  classical
  obtain ⟨v, hv, hw, ha⟩ := compress_weight s hs w
  let β := Σ x : α, Fin (v x)
  let N : ℕ := ∑ x, v x
  let T (i : Fin 3) (x : β) : ℤ :=
    (N+1 : ℕ) * s i x.1 + (if i = 0 then (x.2.val : ℤ) else - (x.2.val : ℤ))
  have hlt (i : Fin 3) (x y : β) (hh : s i x.1 < s i y.1) : T i x < T i y := by
    have hx : (x.2.val : ℤ) < N := by
      exact_mod_cast x.2.isLt.trans_le (single_le_sum (fun a _ => Nat.zero_le (v a)) (mem_univ x.1))
    have hy : (y.2.val : ℤ) < N := by
      exact_mod_cast y.2.isLt.trans_le (single_le_sum (fun a _ => Nat.zero_le (v a)) (mem_univ y.1))
    have hx0 : (0 : ℤ) ≤ x.2.val := by positivity
    have hy0 : (0 : ℤ) ≤ y.2.val := by positivity
    have h1 : s i x.1 + 1 ≤ s i y.1 := by omega
    have h2 := mul_le_mul_of_nonneg_left h1 (show (0 : ℤ) ≤ (N+1 : ℕ) by positivity)
    simp only [Nat.cast_add, Nat.cast_one, mul_add, mul_one] at h2
    simp only [T, Nat.cast_add, Nat.cast_one]
    split <;> linarith
  have hT (i : Fin 3) : Function.Injective (T i) := by
    rintro ⟨x,a⟩ ⟨y,b⟩ he
    have hxy : x = y := by
      apply hs i
      rcases lt_trichotomy (s i x) (s i y) with h | h | h
      · exact ((hlt i ⟨x,a⟩ ⟨y,b⟩ h).ne he).elim
      · exact h
      · exact ((hlt i ⟨y,b⟩ ⟨x,a⟩ h).ne he.symm).elim
    subst y
    have hab : a = b := by
      apply Fin.ext
      simp only [T] at he
      split at he <;> omega
    subst b
    rfl
  have hAnti : Anti T := by
    rintro ⟨x,a⟩ ⟨y,b⟩ h
    have hxy : x = y := ha x y (Nat.zero_lt_of_lt a.isLt) (Nat.zero_lt_of_lt b.isLt) (fun i =>
      le_of_not_gt fun hi => (not_lt_of_ge (h i)) (hlt i ⟨y,b⟩ ⟨x,a⟩ hi))
    subst y
    have h0 := h 0
    have h1 := h 1
    simp [T] at h0 h1
    have hab : a = b := Fin.ext (by omega)
    subst b
    rfl
  let f (p : Σ q : R s, ∀ i : Fin 3, Fin (v (q.val i))) : R T :=
    ⟨fun i => ⟨p.1.val i, p.2 i⟩, by
      constructor
      · intro i j h; exact p.1.property.1 (congrArg Sigma.fst h)
      · intro i j
        by_cases h : j = i
        · subst j; exact le_rfl
        · apply (hlt i _ _ _).le
          exact lt_of_le_of_ne (p.1.property.2 i j)
            (fun hh => h (p.1.property.1 (hs i hh)))⟩
  have hf : Function.Injective f := by
    rintro ⟨p,a⟩ ⟨q,b⟩ h
    have hpoint (i : Fin 3) : (⟨p.val i, a i⟩ : β) = ⟨q.val i, b i⟩ :=
      congrFun (congrArg Subtype.val h) i
    have hpq : p = q := Subtype.ext (funext (fun i => congrArg Sigma.fst (hpoint i)))
    subst q
    have hab : a = b := by
      funext i
      exact eq_of_heq (Sigma.mk.inj_iff.mp (hpoint i)).2
    subst b
    rfl
  have hl := Fintype.card_le_of_injective f hf
  simp only [Fintype.card_sigma, Fintype.card_pi, Fintype.card_fin] at hl
  have hh := anti_bound T hT hAnti
  simp only [β, Fintype.card_sigma, Fintype.card_fin] at hh
  rw [← hv]
  exact (Nat.mul_le_mul_left _ (hw.trans hl)).trans hh

-- Integer scaling removes the quadratic error in the antichain count.
private lemma sharp_bound {α : Type*} [Fintype α] (s : Fin 3 → α → ℤ)
    (hs : ∀ i, Function.Injective (s i)) :
    9 * Fintype.card (R s) ≤ (Fintype.card α)^3 := by
  let n := Fintype.card α
  let L := 36 * n^2 + 1
  have h := weight_bound s hs (fun _ => L)
  simp only [totalWeight, prod_const, sum_const, card_univ, Fintype.card_fin,
    nsmul_eq_mul] at h
  change 9 * (Fintype.card (R s) * L^3) ≤ (n * L)^3 + 36 * (n * L)^2 at h
  change 9 * Fintype.card (R s) ≤ n^3
  by_contra! hn
  have hge : (n^3 + 1) * L^3 ≤ 9 * Fintype.card (R s) * L^3 :=
    Nat.mul_le_mul_right _ (by omega)
  have hp : 0 < L^2 := by positivity
  have hh : (n^3 * L + L) * L^2 ≤ (n^3 * L + 36*n^2) * L^2 := by
    calc
      _ = (n^3+1)*L^3 := by ring
      _ ≤ 9 * Fintype.card (R s) * L^3 := hge
      _ ≤ (n*L)^3 + 36*(n*L)^2 := by simpa [Nat.mul_assoc] using h
      _ = _ := by ring
  have hcancel := Nat.le_of_mul_le_mul_right hh hp
  dsimp [L] at hcancel
  omega

private def sampled {k n m : ℕ} (s : Orders k n) (f : Fin m → Fin n) : Orders k m :=
  fun i x => (m : ℤ) * s i (f x) + x.val

private lemma sampled_lt {k n m : ℕ} (s : Orders k n) (f : Fin m → Fin n)
    (i : Fin k) {x y : Fin m} (h : s i (f x) < s i (f y)) :
    sampled s f i x < sampled s f i y := by
  have hx : (x.val : ℤ) < (m : ℤ) := by exact_mod_cast x.isLt
  have hy : (0 : ℤ) ≤ y.val := by positivity
  have h' : s i (f x) + 1 ≤ s i (f y) := by omega
  have := mul_le_mul_of_nonneg_left h' (Nat.cast_nonneg (α := ℤ) m)
  unfold sampled
  linarith

private lemma sampled_valid {k n m : ℕ} (s : Orders k n) (f : Fin m → Fin n) :
    valid (sampled s f) := by
  intro i x y h
  rcases lt_trichotomy (s i (f x)) (s i (f y)) with hlt | he | hgt
  · exact ((sampled_lt s f i hlt).ne h).elim
  · apply Fin.ext
    unfold sampled at h
    rw [he] at h
    exact_mod_cast (add_left_cancel h)
  · exact ((sampled_lt s f i hgt).ne h.symm).elim

private abbrev InjFn (k m : ℕ) := {p : Fin k → Fin m // Function.Injective p}

-- Insert a rainbow at injective sample positions and record the overwritten values. The
-- original sample can then be recovered.
private lemma sampling {k n m : ℕ} {s : Orders k n} (hn : 0 < n) (hs : valid s) :
    Fintype.card (R s) * Fintype.card (InjFn k m) ≤ templateCount k m * n^k := by
  classical
  let D := (R s × InjFn k m) × (Fin m → Fin n)
  let T := (Σ f : Fin m → Fin n, R (sampled s f)) × (Fin k → Fin n)
  let repl (a : R s) (p : InjFn k m) (f : Fin m → Fin n) (x : Fin m) : Fin n :=
    if h : ∃ i, p.val i = x then a.val h.choose else f x
  have hrepl (a : R s) (p : InjFn k m) (f : Fin m → Fin n) (i : Fin k) :
      repl a p f (p.val i) = a.val i := by
    have h : ∃ j, p.val j = p.val i := ⟨i,rfl⟩
    rw [show repl a p f (p.val i) = a.val h.choose by simp only [repl, dif_pos h]]
    rw [p.property h.choose_spec]
  let F (v : D) : T :=
    ⟨⟨repl v.1.1 v.1.2 v.2, ⟨v.1.2.val, v.1.2.property, by
      intro i j
      by_cases h : j = i
      · subst j; exact le_rfl
      · apply (sampled_lt s _ i _).le
        rw [hrepl, hrepl]
        apply lt_of_le_of_ne (v.1.1.property.2 i j)
        exact fun he => h (v.1.1.property.1 (hs i he))⟩⟩, v.2 ∘ v.1.2.val⟩
  have hinj : Function.Injective F := by
    rintro ⟨⟨a,p⟩,f⟩ ⟨⟨b,q⟩,g⟩ h
    have hpq : p = q := by
      apply Subtype.ext
      exact congrArg (fun v : T => v.1.2.val) h
    subst q
    have hfg : repl a p f = repl b p g := congrArg (fun v : T => v.1.1) h
    have hab : a = b := by
      apply Subtype.ext; funext i
      simpa only [hrepl] using congrFun hfg (p.val i)
    subst b
    have he (x : Fin m) : f x = g x := by
      by_cases hx : ∃ i, p.val i = x
      · obtain ⟨i,rfl⟩ := hx
        exact congrFun (congrArg Prod.snd h) i
      · simpa [repl, hx] using congrFun hfg x
    rw [funext he]
  have h := Fintype.card_le_of_injective F hinj
  have htotal : (∑ f : Fin m → Fin n, Fintype.card (R (sampled s f))) ≤
      n^m * templateCount k m := by
    simpa using sum_le_sum (fun f (_ : f ∈ (univ : Finset (Fin m → Fin n))) =>
      R_norm (sampled_valid s f))
  change Fintype.card D ≤ Fintype.card T at h
  simp only [D, T, Fintype.card_prod, Fintype.card_sigma, Fintype.card_fun,
    Fintype.card_fin] at h
  have hh := h.trans (Nat.mul_le_mul_right (n^k) htotal)
  rw [Nat.mul_assoc (n^m), Nat.mul_comm (n^m)] at hh
  exact Nat.le_of_mul_le_mul_right hh (pow_pos hn _)

private lemma inj_card_add_bad (k m : ℕ) :
    Fintype.card (InjFn k m) +
      ((univ : Finset (Fin k → Fin m)).filter (fun p => ¬ Function.Injective p)).card = m^k := by
  classical
  have h := card_filter_add_card_filter_not
    (s := (univ : Finset (Fin k → Fin m))) (p := fun p => Function.Injective p)
  rw [← Fintype.card_coe] at h
  let e : InjFn k m ≃ ↥((univ : Finset (Fin k → Fin m)).filter Function.Injective) :=
    Equiv.subtypeEquivRight (by intro p; exact (show p ∈ _ ↔ _ from by rw [mem_filter]; simp).symm)
  rwa [← Fintype.card_congr e, card_univ, Fintype.card_fun, Fintype.card_fin, Fintype.card_fin] at h

private lemma density_approx {k m : ℕ} (hk : 0 < k) (hm : 0 < m) :
    coefficient k ≤ templateDensity k m + (k : ℝ)^2 / m := by
  apply coefficient_le
  intro n
  by_cases hn : n = 0
  · rw [hn]
    have hz : templateDensity k 0 = 0 := by simp [templateDensity, hk.ne', zero_pow]
    rw [hz]
    exact add_nonneg (density_nonneg _ _) (by positivity)
  have hn' : 0 < n := Nat.pos_of_ne_zero hn
  let r := templateCount k n
  let a := Fintype.card (InjFn k m)
  let b := ((univ : Finset (Fin k → Fin m)).filter (fun p => ¬ Function.Injective p)).card
  have ha : a + b = m^k := inj_card_add_bad k m
  have hb : b ≤ k^2 * m^(k-1) := collision_bound hk
  have hr : r ≤ n^k := by
    have h := density_le_one k n
    have h' := (div_le_iff₀ (show 0 < (n : ℝ)^k by positivity)).mp h
    unfold templateDensity at h'
    exact_mod_cast (show (r : ℝ) ≤ (n : ℝ)^k by simpa using h')
  have hs := sampling (m := m) hn' (scores_valid (bestTemplate k n))
  rw [best_card] at hs
  change r * a ≤ _ at hs
  have hc : r * m^k ≤ templateCount k m * n^k + (k^2 * m^(k-1)) * n^k := by
    rw [← ha, mul_add]
    exact Nat.add_le_add hs ((Nat.mul_le_mul_right b hr).trans (by
      rw [Nat.mul_comm (n^k) b]
      exact Nat.mul_le_mul_right _ hb))
  have hpow : (m : ℝ)^k = (m : ℝ)^(k-1) * m := by
    rw [← pow_succ, show k - 1 + 1 = k by omega]
  have hnR : (0 : ℝ) < (n : ℝ)^k := by positivity
  have hmR : (0 : ℝ) < (m : ℝ)^k := by positivity
  have hm' : (0 : ℝ) < m := by positivity
  unfold templateDensity
  apply (div_le_iff₀ hnR).2
  apply le_of_mul_le_mul_right _ hmR
  have hd := (show ((r : ℝ) * (m : ℝ)^k) ≤
      (templateCount k m : ℝ) * (n : ℝ)^k +
        ((k : ℝ)^2 * (m : ℝ)^(k-1)) * (n : ℝ)^k by exact_mod_cast hc)
  refine hd.trans_eq ?_
  change _ = _
  field_simp
  rw [hpow]
  <;> ring

private lemma general_upper {k n : ℕ} {s : Orders k n} (hk : 0 < k)
    (hn : 0 < n) (hs : valid s) :
    (count s : ℝ) ≤ coefficient k * (n : ℝ)^k +
      ((k : ℝ)^2 + 1) * (n : ℝ)^(k-1) := by
  have h := (count_le_R (s := s) hk).trans (Nat.add_le_add_right
    (Nat.add_le_add_right (R_norm hs) _) _)
  have h' : (count s : ℝ) ≤ (templateCount k n : ℝ) + (k : ℝ)^2 * (n : ℝ)^(k-1) + 1 := by
    exact_mod_cast h
  have hcoef := (div_le_iff₀ (show 0 < (n : ℝ)^k by positivity)).1 (coefficient_ge k n)
  have hn1 : (1 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
  have hnp : (1 : ℝ) ≤ (n : ℝ)^(k-1) := one_le_pow₀ hn1
  unfold templateDensity at hcoef
  linarith

private lemma construction_valid (n : ℕ) : valid (construction n) := by
  intro i x y h
  have hx : (0 : ℤ) ≤ x.val := by positivity
  have hy : (0 : ℤ) ≤ y.val := by positivity
  have hnx : (x.val : ℤ) < (n : ℤ) := by exact_mod_cast x.isLt
  have hny : (y.val : ℤ) < (n : ℤ) := by exact_mod_cast y.isLt
  apply Fin.ext
  unfold construction at h
  split at h <;> split at h <;> omega

-- For three distinct depths, the relative scores depend only on the branches and the
-- order of the depths.
private def toyOrder (b : Fin 3 → Fin 3) (i j : Fin 3) : ℤ :=
  if b j = i then 10 + (j.val : ℤ) else -(j.val : ℤ)

private def winningPatterns : Finset ((Fin 3 → Fin 3) × (Fin 3 → Fin 3)) :=
  univ.filter fun q =>
    (∀ i j, q.2 i = q.2 j → i = j) ∧
    (∀ i j, toyOrder q.1 i (q.2 j) ≤ toyOrder q.1 i (q.2 i))

private lemma winningPatterns_card : winningPatterns.card = 18 := by decide

private lemma construction_R (n : ℕ) :
    18 * (n / 3).choose 3 ≤ Fintype.card (R (construction n)) := by
  classical
  let D := (univ : Finset (Fin (n/3))).powersetCard 3
  let depths (d : D) : Fin 3 ≃o ↥d.val :=
    d.val.orderIsoOfFin (mem_powersetCard.mp d.property).2
  let dep (d : D) (i : Fin 3) : Fin (n/3) := (depths d i).val
  have hmono (d : D) : StrictMono (dep d) := fun _ _ hij => (depths d).strictMono hij
  let lift (d : D) (b : Fin 3 → Fin 3) (i : Fin 3) : Fin n :=
    ⟨3 * (dep d i).val + (b i).val, by
      have := (dep d i).isLt
      have := (b i).isLt
      omega⟩
  have hdiv (d : D) (b : Fin 3 → Fin 3) (i : Fin 3) :
      (lift d b i).val / 3 = (dep d i).val := by
    change (3 * (dep d i).val + (b i).val) / 3 = (dep d i).val
    have := (b i).isLt
    omega
  have hmod (d : D) (b : Fin 3 → Fin 3) (i : Fin 3) :
      (lift d b i).val % 3 = (b i).val := by
    change (3 * (dep d i).val + (b i).val) % 3 = (b i).val
    have := (b i).isLt
    omega
  have hLift (d : D) (b : Fin 3 → Fin 3) : StrictMono (lift d b) := by
    intro i j hij
    have hd : (dep d i).val < (dep d j).val := hmono d hij
    have hbi := (b i).isLt
    have hbj := (b j).isLt
    change 3 * (dep d i).val + (b i).val < 3 * (dep d j).val + (b j).val
    omega
  have hle (d : D) (b : Fin 3 → Fin 3) (i j l : Fin 3)
      (h : toyOrder b i j ≤ toyOrder b i l) :
      construction n i (lift d b j) ≤ construction n i (lift d b l) := by
    unfold construction
    rw [hmod, hmod]
    simp only [← Fin.ext_iff]
    have hj : (0 : ℤ) ≤ (lift d b j).val := by positivity
    have hl : (0 : ℤ) ≤ (lift d b l).val := by positivity
    have hnj : (0 : ℤ) < n := by exact_mod_cast (Nat.zero_lt_of_lt (lift d b j).isLt)
    unfold toyOrder at h
    by_cases hj' : b j = i <;> by_cases hl' : b l = i <;> simp only [hj', hl', if_true, if_false] at h ⊢
    · have h' : j ≤ l := by change j.val ≤ l.val; omega
      have hh : (lift d b j).val ≤ (lift d b l).val := (hLift d b).monotone h'
      omega
    · have h1 : (0 : ℤ) ≤ j.val := by positivity
      have h2 : (0 : ℤ) ≤ l.val := by positivity
      omega
    · omega
    · have h' : l ≤ j := by change l.val ≤ j.val; omega
      have hh : (lift d b l).val ≤ (lift d b j).val := (hLift d b).monotone h'
      omega
  let F (v : ↥winningPatterns × ↥D) : R (construction n) :=
    ⟨fun i => lift v.2 v.1.val.1 (v.1.val.2 i), by
      have h := (mem_filter.mp v.1.property).2
      exact ⟨fun _ _ he => h.1 _ _ ((hLift _ _).injective he),
        fun i j => hle _ _ i _ _ (h.2 i j)⟩⟩
  have hf : Function.Injective F := by
    rintro ⟨⟨⟨b,p⟩,hp⟩,d⟩ ⟨⟨⟨c,q⟩,hq⟩,e⟩ h
    have hval (i : Fin 3) : lift d b (p i) = lift e c (q i) :=
      congrFun (congrArg Subtype.val h) i
    have hdep (i : Fin 3) : dep d (p i) = dep e (q i) := by
      apply Fin.ext
      simpa only [hdiv] using congrArg (fun y : Fin n => y.val / 3) (hval i)
    have hbranch (i : Fin 3) : b (p i) = c (q i) := by
      apply Fin.ext
      simpa only [hmod] using congrArg (fun y : Fin n => y.val % 3) (hval i)
    have hps : Function.Surjective p := Finite.surjective_of_injective (mem_filter.mp hp).2.1
    have hqs : Function.Surjective q := Finite.surjective_of_injective (mem_filter.mp hq).2.1
    have hde : d = e := by
      apply Subtype.ext
      ext x
      constructor
      · intro hx
        obtain ⟨j,hj⟩ := (depths d).surjective ⟨x,hx⟩
        obtain ⟨i,rfl⟩ := hps j
        have hh : dep d (p i) = x := congrArg Subtype.val hj
        rw [← hh, hdep]
        exact (depths e (q i)).property
      · intro hx
        obtain ⟨j,hj⟩ := (depths e).surjective ⟨x,hx⟩
        obtain ⟨i,rfl⟩ := hqs j
        have hh : dep e (q i) = x := congrArg Subtype.val hj
        rw [← hh, ← hdep]
        exact (depths d (p i)).property
    subst e
    have hpq : p = q := funext fun i => (hmono d).injective (hdep i)
    subst q
    have hbc : b = c := by
      funext j
      obtain ⟨i,rfl⟩ := hps j
      exact hbranch i
    subst c
    rfl
  simpa only [Fintype.card_prod, Fintype.card_coe, winningPatterns_card, D,
    card_powersetCard, card_univ, Fintype.card_fin] using Fintype.card_le_of_injective F hf
open Filter Topology

private lemma collision_three (n : ℕ) :
    ((univ : Finset (Fin 3 → Fin n)).filter (fun p => ¬ Function.Injective p)).card
      ≤ 3 * n^2 := by
  let f (v : Fin 3 × (Fin n × Fin n)) : Fin 3 → Fin n :=
    if v.1 = 0 then ![v.2.1,v.2.1,v.2.2] else
    if v.1 = 1 then ![v.2.1,v.2.2,v.2.1] else ![v.2.2,v.2.1,v.2.1]
  have h : ((univ : Finset (Fin 3 → Fin n)).filter
      (fun p => ¬ Function.Injective p)) ⊆ univ.image f := by
    intro p hp
    have hbad := (mem_filter.mp hp).2
    have hc : p 0 = p 1 ∨ p 0 = p 2 ∨ p 1 = p 2 := by
      by_contra! hh
      apply hbad
      intro i j hij
      fin_cases i <;> fin_cases j
      all_goals
        first
        | rfl
        | exact (hh.1 hij).elim
        | exact (hh.1 hij.symm).elim
        | exact (hh.2.1 hij).elim
        | exact (hh.2.1 hij.symm).elim
        | exact (hh.2.2 hij).elim
        | exact (hh.2.2 hij.symm).elim
    rcases hc with h | h | h
    · refine mem_image.mpr ⟨(0,p 0,p 2), mem_univ _, ?_⟩
      funext i; fin_cases i <;> first | rfl | exact h
    · refine mem_image.mpr ⟨(1,p 0,p 1), mem_univ _, ?_⟩
      funext i; fin_cases i <;> first | rfl | exact h
    · refine mem_image.mpr ⟨(2,p 1,p 0), mem_univ _, ?_⟩
      funext i; fin_cases i <;> first | rfl | exact h
  exact (card_le_card h).trans (by
    simpa [Fintype.card_prod, pow_two] using
      (card_image_le (s := (univ : Finset (Fin 3 × (Fin n × Fin n)))) (f := f)))

private lemma three_upper (n : ℕ) (s : Orders 3 n) (hs : valid s) :
    (count s : ℝ) ≤ (n : ℝ)^3 / 9 + 5 * (n : ℝ)^2 := by
  by_cases hn : n = 0
  · subst n
    have : IsEmpty (Fin 3 → Fin 0) := ⟨fun f => Fin.elim0 (f 0)⟩
    simp [count]
  have hn1 : (1 : ℝ) ≤ (n : ℝ) := by exact_mod_cast Nat.pos_of_ne_zero hn
  have hcount : (count s : ℝ) ≤ Fintype.card (R s) + 3 * (n : ℝ)^2 + 1 := by
    exact_mod_cast count_le_R_collision (s := s) (collision_three n)
  have h := sharp_bound s hs
  rw [Fintype.card_fin] at h
  have h' : (9 : ℝ) * Fintype.card (R s) ≤ (n : ℝ)^3 := by exact_mod_cast h
  nlinarith [one_le_pow₀ hn1 (n := 2)]

private lemma natCast_inf : Tendsto (fun n : ℕ => (n : ℝ)) atTop atTop :=
  tendsto_natCast_atTop_atTop

private lemma inv_nat : Tendsto (fun n : ℕ => (n : ℝ)⁻¹) atTop (nhds 0) :=
  tendsto_inv_atTop_zero.comp natCast_inf

private lemma three_coefficient : coefficient 3 = 1 / 9 := by
  apply le_antisymm
  · apply coefficient_le
    intro n
    by_cases hn : n = 0
    · norm_num [hn, templateDensity]
    have hb := sharp_bound (scores (bestTemplate 3 n)) (scores_valid _)
    rw [best_card, Fintype.card_fin] at hb
    apply (div_le_iff₀ (show (0 : ℝ) < (n : ℝ)^3 by positivity)).2
    have h : (9 : ℝ) * templateCount 3 n ≤ (n : ℝ)^3 := by exact_mod_cast hb
    linarith
  · have ht : Tendsto (fun m : ℕ => ((m : ℝ) / (m + 2))^3 / 9)
        atTop (nhds (1 / 9)) := by
      have hinf : Tendsto (fun m : ℕ => (m : ℝ) + 2) atTop atTop :=
        by
          apply tendsto_atTop.2
          intro b
          filter_upwards [tendsto_atTop.1 natCast_inf b] with m hm
          linarith
      have hzero : Tendsto (fun m : ℕ => 2 / ((m : ℝ) + 2)) atTop (nhds 0) := by
        simpa [div_eq_mul_inv] using tendsto_const_nhds.mul (tendsto_inv_atTop_zero.comp hinf)
      have hone : Tendsto (fun m : ℕ => (m : ℝ) / (m + 2)) atTop (nhds 1) := by
        have hh : Tendsto (fun m : ℕ => 1 - 2 / ((m : ℝ) + 2)) atTop (nhds 1) := by
          simpa using tendsto_const_nhds.sub hzero
        convert hh using 1
        funext m
        have hm : (m : ℝ) + 2 ≠ 0 := by positivity
        field_simp
        <;> ring
      simpa using (hone.pow 3).div_const (9 : ℝ)
    apply le_of_tendsto ht
    apply Eventually.of_forall
    intro m
    let n := 3 * (m+2)
    have h := construction_R n
    have hn : n / 3 = m+2 := by dsimp [n]; omega
    rw [hn] at h
    have hchoose : 6 * (m+2).choose 3 = (m+2)*(m+1)*m := by
      have h' := Nat.descFactorial_eq_factorial_mul_choose (m+2) 3
      norm_num [Nat.descFactorial_succ, Nat.mul_assoc, Nat.mul_comm, Nat.mul_left_comm] at h' ⊢
      convert h'.symm using 1 <;> ring_nf <;> congr 1 <;> omega
    have hnum : (3 : ℝ) * (m : ℝ)^3 ≤ templateCount 3 n := by
      have h1 : (18 : ℝ) * (m+2).choose 3 ≤ templateCount 3 n := by
        exact_mod_cast h.trans (R_norm (construction_valid n))
      have h2 : (6 : ℝ) * (m+2).choose 3 = ((m : ℝ)+2)*((m : ℝ)+1)*m := by
        exact_mod_cast hchoose
      nlinarith [Nat.cast_nonneg (α := ℝ) m, sq_nonneg (m : ℝ)]
    apply le_trans _ (coefficient_ge 3 n)
    unfold templateDensity
    have hp : (0 : ℝ) < (m : ℝ) + 2 := by positivity
    have hnreal : (n : ℝ) = 3 * ((m : ℝ) + 2) := by simp [n]
    rw [hnreal, mul_pow, div_pow]
    norm_num
    field_simp
    nlinarith

private lemma sqrt_inf : Tendsto Nat.sqrt atTop atTop := by
  apply tendsto_atTop.2
  intro b
  filter_upwards [eventually_ge_atTop (b*b)] with n hn
  exact Nat.le_sqrt.mpr hn

private lemma asymptotic_limit (k : ℕ) (hk : 0 < k) :
    Tendsto (fun n : ℕ => (count (asymptoticOrders k n) : ℝ) / (n : ℝ)^k)
      atTop (nhds (coefficient k)) := by
  let m (n : ℕ) := n.sqrt + 1
  let ratio (n : ℕ) : ℝ := (m n : ℝ) * ((n / m n : ℕ) : ℝ) / n
  have hm (n : ℕ) : 0 < m n := Nat.succ_pos _
  have hminf : Tendsto (fun n => (m n : ℝ)) atTop atTop := by
    apply tendsto_atTop.2
    intro b
    filter_upwards [tendsto_atTop.1 (natCast_inf.comp sqrt_inf) b] with n hn
    change b ≤ (n.sqrt : ℝ) at hn
    simp only [m, Nat.cast_add, Nat.cast_one]
    linarith
  have hsmall : Tendsto (fun n : ℕ => (m n : ℝ) / (n : ℝ)) atTop (nhds 0) := by
    apply tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds
      (by simpa [div_eq_mul_inv] using
        tendsto_const_nhds.mul (tendsto_inv_atTop_zero.comp (natCast_inf.comp sqrt_inf)) :
        Tendsto (fun n : ℕ => 2 / (n.sqrt : ℝ)) atTop (nhds 0))
    · exact Eventually.of_forall fun n => by positivity
    · filter_upwards [eventually_ge_atTop 1] with n hn
      have hs : 1 ≤ n.sqrt := Nat.le_sqrt.mpr (by simpa using hn)
      have hsR : (1 : ℝ) ≤ n.sqrt := by exact_mod_cast hs
      have hsq : (n.sqrt : ℝ) * (n.sqrt : ℝ) ≤ n := by exact_mod_cast Nat.sqrt_le n
      have hnR : (0 : ℝ) < n := by positivity
      have hspos : (0 : ℝ) < n.sqrt := by linarith
      rw [div_le_div_iff₀ hnR hspos]
      simp only [m, Nat.cast_add, Nat.cast_one]
      nlinarith
  have hratio : Tendsto ratio atTop (nhds 1) := by
    have hlow : Tendsto (fun n : ℕ => 1 - (m n : ℝ) / (n : ℝ)) atTop (nhds 1) := by
      simpa using tendsto_const_nhds.sub hsmall
    apply hlow.squeeze' tendsto_const_nhds
    · filter_upwards [eventually_ge_atTop 1] with n hn
      have hnR : (0 : ℝ) < n := by positivity
      have hh : n < m n * (n / m n) + m n := by
        have := Nat.mod_lt n (hm n)
        have := Nat.mod_add_div n (m n)
        omega
      have hhR : (n : ℝ) < (m n : ℝ) * ((n / m n : ℕ) : ℝ) + m n := by exact_mod_cast hh
      unfold ratio
      rw [sub_div' (by positivity : (n : ℝ) ≠ 0), one_mul]
      exact (div_le_div_iff_of_pos_right hnR).2 (by linarith)
    · filter_upwards [eventually_ge_atTop 1] with n hn
      have hnR : (0 : ℝ) < n := by positivity
      exact (div_le_iff₀ hnR).2 (by
        exact_mod_cast (show m n * (n / m n) ≤ 1 * n by simpa using Nat.mul_div_le n (m n)))
  have hdensity : Tendsto (fun n => templateDensity k (m n)) atTop (nhds (coefficient k)) := by
    have hz : Tendsto (fun n => (k : ℝ)^2 / (m n : ℝ)) atTop (nhds 0) := by
      simpa [div_eq_mul_inv] using tendsto_const_nhds.mul (tendsto_inv_atTop_zero.comp hminf)
    have hl : Tendsto (fun n => coefficient k - (k : ℝ)^2 / (m n : ℝ))
        atTop (nhds (coefficient k)) := by simpa using tendsto_const_nhds.sub hz
    apply hl.squeeze tendsto_const_nhds
    · intro n
      linarith [density_approx hk (hm n)]
    · intro n
      exact coefficient_ge k (m n)
  have hlow : Tendsto (fun n => templateDensity k (m n) * (ratio n)^k)
      atTop (nhds (coefficient k)) := by
    simpa using hdensity.mul (hratio.pow k)
  have hhigh : Tendsto (fun n : ℕ => coefficient k + ((k : ℝ)^2 + 1) * (n : ℝ)⁻¹)
      atTop (nhds (coefficient k)) := by
    simpa using tendsto_const_nhds.add (tendsto_const_nhds.mul inv_nat)
  apply hlow.squeeze' hhigh
  · filter_upwards [eventually_ge_atTop 1] with n hn
    have hnR : (0 : ℝ) < n := by positivity
    have hmR : (0 : ℝ) < (m n : ℝ) := by positivity
    have h := (blocks_R (bestTemplate k (m n)) (hm n) (n := n)).trans
      (R_le_count (blocks_valid _ _))
    rw [best_card] at h
    calc
      _ = (templateCount k (m n) : ℝ) * ((n / m n : ℕ) : ℝ)^k / (n : ℝ)^k := by
        unfold templateDensity ratio
        rw [div_pow, mul_pow]
        field_simp
      _ ≤ _ := (div_le_div_iff_of_pos_right (pow_pos hnR _)).2 (by exact_mod_cast h)
  · filter_upwards [eventually_ge_atTop 1] with n hn
    have hnR : (0 : ℝ) < n := by positivity
    have h := general_upper hk (show 0 < n by omega)
      (blocks_valid (bestTemplate k (m n)) (hm n))
    apply (div_le_iff₀ (pow_pos hnR _)).2
    refine h.trans_eq ?_
    rw [show (n : ℝ)^k = (n : ℝ) * (n : ℝ)^(k-1) by
      rw [← pow_succ', show k - 1 + 1 = k by omega]]
    field_simp
    <;> ring

end
end OMA.S_mo_314495

open OMA.S_mo_314495 OMA.S_mo_314495.General in
theorem OMA.solution : type_of% @OMA.S_mo_314495.main := by
  refine ⟨⟨?_,three_upper⟩,three_coefficient,?_⟩
  · intro n
    exact ⟨construction_valid n, (construction_R n).trans (R_le_count (construction_valid n))⟩
  · intro k hk
    refine ⟨coefficient_pos k hk, fun m hm => ⟨coefficient_ge k m, density_approx hk hm⟩,
      fun n s hn hs => general_upper hk hn hs, ?_, ?_, asymptotic_limit k hk⟩
    · intro m n hm
      have hv := blocks_valid (bestTemplate k m) hm (n := n)
      have h := blocks_R (bestTemplate k m) hm (n := n)
      rw [best_card] at h
      exact ⟨hv, h.trans (R_le_count hv)⟩
    · intro n
      exact blocks_valid _ _
