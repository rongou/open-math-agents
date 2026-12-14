import OMAReductions.R_Erdos101_erdos_101_R37_H2_R3_H1_R1

/-! Ordered block extraction for linear four-uniform hypergraphs. -/

open Finset

theorem OMA.solution : OMA.R_Erdos101_erdos_101_R37_H2_R3_H1_R1.H2 := by
  classical
  intro ρ hρ
  obtain ⟨k, hk⟩ := exists_nat_gt (4 / ρ)
  have hkpos : (0 : ℝ) < k := lt_trans (by positivity) hk
  have hk' : 0 < k := by exact_mod_cast hkpos
  let T := (range k).powerset
  have hT : (0 : ℝ) < T.card := by
    exact_mod_cast card_pos.mpr (show T.Nonempty from ⟨∅, mem_powerset.mpr (empty_subset _)⟩)
  let c := ρ / (4 * T.card)
  have hc : 0 < c := by dsimp [c]; positivity
  refine ⟨c, hc, k, ?_⟩
  intro A W E hn inj edge linear dense
  let X := A.image Prod.fst
  have hX : X.card = A.card := card_image_of_injOn inj
  let iso := (X.orderIsoOfFin hX).symm
  let r (p : ℝ × ℝ) : ℕ := if h : p.1 ∈ X then (iso ⟨p.1, h⟩).val else 0
  have hr (p) (hp : p ∈ A) : r p < A.card := by
    have h : p.1 ∈ X := mem_image_of_mem _ hp
    simpa only [r, dif_pos h] using (iso ⟨p.1, h⟩).isLt
  have rle (p q) (hp : p ∈ A) (hq : q ∈ A) : r p ≤ r q ↔ p.1 ≤ q.1 := by
    have h : p.1 ∈ X := mem_image_of_mem _ hp
    have g : q.1 ∈ X := mem_image_of_mem _ hq
    simp only [r, dif_pos h, dif_pos g]
    exact
      (iso.le_iff_le (x := ⟨p.1,h⟩) (y := ⟨q.1,g⟩))
  have rinj (p q) (hp : p ∈ A) (hq : q ∈ A) (eq : r p = r q) : p = q :=
    inj hp hq (le_antisymm ((rle p q hp hq).mp eq.le) ((rle q p hq hp).mp eq.ge))
  let m := A.card / k + 1
  have hm : 0 < m := Nat.succ_pos _
  let b := fun p => r p / m
  let pat := fun v => (E v).image b
  let Good := fun v => Set.InjOn b (↑(E v) : Set (ℝ × ℝ))
  let G := W.filter Good
  let B := W.filter (fun v => ¬ Good v)
  have witness (v) (hv : v ∈ B) : ∃ p ∈ E v, ∃ q ∈ E v, b p = b q ∧ p ≠ q := by
    have h := (mem_filter.mp hv).2
    by_contra! hnone
    exact h (fun p hp q hq eq => hnone p hp q hq eq)
  choose p hp q hq same diff using witness
  let code (v : ↥B) := (r (p v v.2), r (q v v.2) % m)
  have bound : B.card ≤ A.card * m := by
    have h := card_le_card_of_injOn code (s := (univ : Finset ↥B))
      (t := (range A.card) ×ˢ (range m)) (by
        intro v _
        exact mem_product.mpr ⟨mem_range.mpr (hr _ ((edge _ (mem_filter.mp v.2).1).1 (hp _ v.2))),
          mem_range.mpr (Nat.mod_lt _ hm)⟩) (by
        intro v _ w _ eq
        have ep := congrArg Prod.fst eq
        have er := congrArg Prod.snd eq
        change r (p v v.2) = r (p w w.2) at ep
        change r (q v v.2) % m = r (q w w.2) % m at er
        have hv := (mem_filter.mp v.2).1
        have hw := (mem_filter.mp w.2).1
        have ed : b (q v v.2) = b (q w w.2) :=
          (same _ v.2).symm.trans ((congrArg (fun n => n / m) ep).trans (same _ w.2))
        change r (q v v.2) / m = r (q w w.2) / m at ed
        have eqr := Nat.mod_add_div (r (q v v.2)) m
        rw [er, ed, Nat.mod_add_div] at eqr
        have xp := rinj _ _ ((edge _ hv).1 (hp _ v.2)) ((edge _ hw).1 (hp _ w.2)) ep
        have xq := rinj _ _ ((edge _ hv).1 (hq _ v.2)) ((edge _ hw).1 (hq _ w.2)) eqr.symm
        exact Subtype.ext (linear _ hv _ hw _ (hp _ v.2) _ (hq _ v.2)
          (xp ▸ hp _ w.2) (xq ▸ hq _ w.2) (diff _ v.2)))
    simpa using h
  have mk : m * k ≤ 2 * A.card := by
    dsimp [m]
    rw [Nat.add_mul, one_mul]
    have := Nat.div_mul_le_self A.card k
    omega
  have mkR : (m : ℝ) * k ≤ 2 * A.card := by exact_mod_cast mk
  have hnR : (0 : ℝ) < A.card := hkpos.trans_le (by exact_mod_cast hn)
  have hmR : (m : ℝ) ≤ ρ * A.card / 2 := by
    apply le_of_mul_le_mul_right (a := (k : ℝ)) _ hkpos
    have h4 := (div_lt_iff₀ hρ).mp hk
    nlinarith [mul_le_mul_of_nonneg_right h4.le hnR.le]
  have cards : G.card + B.card = W.card := card_filter_add_card_filter_not ..
  have cardsR : (G.card : ℝ) + B.card = W.card := by exact_mod_cast cards
  have boundR : (B.card : ℝ) ≤ A.card * (m : ℝ) := by exact_mod_cast bound
  have goodR : ρ * A.card ^ 2 / 2 ≤ (G.card : ℝ) := by
    nlinarith [mul_le_mul_of_nonneg_left hmR hnR.le]
  have maps (v) (hv : v ∈ G) : pat v ∈ T := by
    apply mem_powerset.mpr
    intro i hi
    obtain ⟨x, hx, rfl⟩ := mem_image.mp hi
    apply mem_range.mpr
    apply (Nat.div_lt_iff_lt_mul hm).mpr
    have h := hr x ((edge _ (mem_filter.mp hv).1).1 hx)
    have hdiv := Nat.mod_add_div A.card k
    have hmod := Nat.mod_lt A.card hk'
    dsimp [m]
    rw [Nat.mul_add, Nat.mul_one]
    omega
  have hscale : (T.card : ℝ) * c = ρ / 4 := by
    dsimp [c]
    field_simp
    <;> ring
  obtain ⟨P, _, heavy⟩ := exists_lt_card_fiber_of_nsmul_lt_card_of_maps_to maps
    (b := c * (A.card : ℝ)^2) (by
      rw [nsmul_eq_mul, ← mul_assoc, hscale]
      nlinarith [mul_pos hρ (sq_pos_of_pos hnR)])
  let V := G.filter (fun v => pat v = P)
  have hV : (0 : ℝ) < V.card := lt_trans (by positivity) heavy
  obtain ⟨v, hv⟩ := card_pos.mp (show 0 < V.card by exact_mod_cast hV)
  obtain ⟨hg, hh⟩ := mem_filter.mp hv
  have hP : P.card = 4 := by
    rw [← hh]
    exact (card_image_of_injOn (mem_filter.mp hg).2).trans (edge v (mem_filter.mp hg).1).2
  let s := P.orderEmbOfFin hP
  refine ⟨fun i => A.filter (fun x => b x = s i), V, fun _ => filter_subset _ _, ?_, ?_, heavy.le⟩
  · intro i j hij x hx y hy
    obtain ⟨xa, xb⟩ := mem_filter.mp hx
    obtain ⟨ya, yb⟩ := mem_filter.mp hy
    have bl : b x < b y := xb ▸ yb ▸ s.strictMono hij
    apply lt_of_not_ge
    intro h
    exact bl.not_ge (Nat.div_le_div_right ((rle y x ya xa).mpr h))
  · intro w hw i
    obtain ⟨wg, wp⟩ := mem_filter.mp hw
    have hi : s i ∈ pat w := wp ▸ P.orderEmbOfFin_mem hP i
    obtain ⟨x, hx, eq⟩ := mem_image.mp hi
    exact ⟨x, mem_filter.mpr ⟨(edge w (mem_filter.mp wg).1).1 hx, eq⟩, hx⟩
