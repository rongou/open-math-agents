import OMAStatements.S_mo_340219
import Mathlib.Tactic.Ring

namespace OMA.P_mo_340219

open OMA.S_mo_340219

/-! ### Helper 1: ZMod p integral domain and Fermat's Little Theorem (constructive, zero extra imports) -/

private theorem zmod_mul_eq_zero {p : ℕ} (hp : Nat.Prime p) {a b : ZMod p}
    (h : a * b = 0) : a = 0 ∨ b = 0 := by
  have : NeZero p := ⟨hp.ne_zero⟩
  have hdvd : p ∣ a.val * b.val := by
    have hval : (a * b).val = 0 := by rw [h, ZMod.val_zero]
    rw [ZMod.val_mul] at hval
    exact Nat.dvd_of_mod_eq_zero hval
  rcases hp.dvd_mul.1 hdvd with ha | hb
  · left
    have h0 : a.val = 0 := by
      have hlt : a.val < p := a.val_lt
      rcases ha with ⟨k, hk⟩
      cases k with
      | zero => simpa using hk
      | succ k' => have : p ≤ p * (k' + 1) := Nat.le_mul_of_pos_right p (Nat.succ_pos k'); omega
    exact (ZMod.val_eq_zero a).1 h0
  · right
    have h0 : b.val = 0 := by
      have hlt : b.val < p := b.val_lt
      rcases hb with ⟨k, hk⟩
      cases k with
      | zero => simpa using hk
      | succ k' => have : p ≤ p * (k' + 1) := Nat.le_mul_of_pos_right p (Nat.succ_pos k'); omega
    exact (ZMod.val_eq_zero b).1 h0

private theorem zmod_mul_left_cancel {p : ℕ} (hp : Nat.Prime p) {c a b : ZMod p}
    (hc : c ≠ 0) (h : c * a = c * b) : a = b := by
  have hsub : c * (a - b) = 0 := by rw [mul_sub, h, sub_self]
  rcases zmod_mul_eq_zero hp hsub with hc0 | hab
  · exact absurd hc0 hc
  · exact sub_eq_zero.1 hab

private theorem zmod_prod_ne_zero {p : ℕ} (hp : Nat.Prime p) (s : Finset (ZMod p))
    (hs : ∀ x ∈ s, x ≠ 0) : ∏ x ∈ s, x ≠ 0 := by
  have : NeZero p := ⟨hp.ne_zero⟩
  have : Fact (1 < p) := ⟨hp.one_lt⟩
  induction s using Finset.cons_induction with
  | empty => simp
  | cons a t ha ih =>
    rw [Finset.prod_cons]
    intro h0
    rcases zmod_mul_eq_zero hp h0 with ha0 | ht0
    · exact hs a (Finset.mem_cons_self a t) ha0
    · exact ih (fun x hx => hs x (Finset.mem_cons_of_mem hx)) ht0

private theorem zmod_fermat {p : ℕ} (hp : Nat.Prime p) {x : ZMod p} (hx : x ≠ 0) :
    x ^ (p - 1) = 1 := by
  have : NeZero p := ⟨hp.ne_zero⟩
  let S : Finset (ZMod p) := Finset.univ.erase 0
  have hScard : S.card = p - 1 := by
    rw [Finset.card_erase_of_mem (Finset.mem_univ _), Finset.card_univ, ZMod.card]
  have hprod_eq : ∏ y ∈ S, (x * y) = ∏ y ∈ S, y := by
    refine Finset.prod_bij (fun y _ => x * y) ?_ ?_ ?_ (fun _ _ => rfl)
    · intro y hy
      rw [Finset.mem_erase] at hy ⊢
      refine ⟨?_, Finset.mem_univ _⟩
      intro h0
      rcases zmod_mul_eq_zero hp h0 with hx0 | hy0
      · exact hx hx0
      · exact hy.1 hy0
    · intro y₁ _ y₂ _ h
      exact zmod_mul_left_cancel hp hx h
    · intro z hz
      have hcard_img : (S.image (fun y => x * y)).card = S.card := by
        refine Finset.card_image_of_injOn ?_
        intro y₁ _ y₂ _ h
        exact zmod_mul_left_cancel hp hx h
      have hsub : S.image (fun y => x * y) ⊆ S := by
        intro w hw
        rcases Finset.mem_image.1 hw with ⟨y, hy, rfl⟩
        rw [Finset.mem_erase] at hy ⊢
        refine ⟨?_, Finset.mem_univ _⟩
        intro h0
        rcases zmod_mul_eq_zero hp h0 with hx0 | hy0
        · exact hx hx0
        · exact hy.1 hy0
      have heq : S.image (fun y => x * y) = S := Finset.eq_of_subset_of_card_le hsub (le_of_eq hcard_img.symm)
      rw [← heq] at hz
      rcases Finset.mem_image.1 hz with ⟨y, hy, hyz⟩
      exact ⟨y, hy, hyz⟩
  rw [Finset.prod_mul_distrib, Finset.prod_const, hScard] at hprod_eq
  have hPne : ∏ y ∈ S, y ≠ 0 :=
    zmod_prod_ne_zero hp S (fun y hy => (Finset.mem_erase.1 hy).1)
  have hmul : (∏ y ∈ S, y) * (x ^ (p - 1)) = (∏ y ∈ S, y) * 1 := by
    rw [mul_comm, hprod_eq, mul_one]
  exact zmod_mul_left_cancel hp hPne hmul

private theorem zmod_sum_sq_eq_zero {p : ℕ} (hp : Nat.Prime p) (hmod : p % 4 = 3)
    {a b : ZMod p} (h : a * a + b * b = 0) : a = 0 ∧ b = 0 := by
  have : NeZero p := ⟨hp.ne_zero⟩
  by_cases hb : b = 0
  · subst hb
    simp only [mul_zero, add_zero] at h
    rcases zmod_mul_eq_zero hp h with ha | ha <;> exact ⟨ha, rfl⟩
  · have ha : a ≠ 0 := by
      intro ha0
      subst ha0
      simp only [mul_zero, zero_add] at h
      rcases zmod_mul_eq_zero hp h with hb0 | hb0 <;> exact hb hb0
    have ha2 : a ^ 2 = -(b ^ 2) := by
      have : a ^ 2 + b ^ 2 = 0 := by simpa [sq] using h
      exact eq_neg_of_add_eq_zero_left this
    let k := p / 4
    have hp_eq : p - 1 = 2 * (2 * k + 1) := by omega
    have hfa : a ^ (p - 1) = 1 := zmod_fermat hp ha
    have hfb : b ^ (p - 1) = 1 := zmod_fermat hp hb
    have hneg : (a ^ 2) ^ (2 * k + 1) = -(b ^ 2) ^ (2 * k + 1) := by
      rw [ha2, neg_pow, Odd.neg_one_pow ⟨k, rfl⟩, neg_one_mul]
    rw [← pow_mul, ← pow_mul, ← hp_eq, hfa, hfb] at hneg
    have h2zero : (2 : ZMod p) = 0 := by
      have : (1 : ZMod p) + 1 = 0 := by
        calc (1 : ZMod p) + 1 = -1 + 1 := by rw [← hneg]
          _ = 0 := neg_add_cancel 1
      simpa [one_add_one_eq_two] using this
    have hval2 : ((2 : ZMod p)).val = 0 := by rw [h2zero, ZMod.val_zero]
    have h2lt : 2 < p := by omega
    have hval2' : ((2 : ZMod p)).val = 2 := by
      change ((2 : ℕ) : ZMod p).val = 2
      rw [ZMod.val_natCast, Nat.mod_eq_of_lt h2lt]
    omega

/-! ### Part 1: Exact 3-Path Counting & Unbalanced Moore Upper Bound -/

private def P3 {n m : ℕ} (G : BipartiteGraph n m) :
    Finset (Σ _ : Fin n × Fin m, Fin m × Fin n) :=
  G.edges.sigma (fun e =>
    (Finset.univ.filter (fun v' : Fin m => G.adj e.1 v' = true ∧ v' ≠ e.2)) ×ˢ
    (Finset.univ.filter (fun u' : Fin n => G.adj u' e.2 = true ∧ u' ≠ e.1)))

private theorem card_P3 {n m : ℕ} (G : BipartiteGraph n m) :
    (P3 G).card = ∑ e ∈ G.edges, (G.leftDeg e.1 - 1) * (G.rightDeg e.2 - 1) := by
  unfold P3
  rw [Finset.card_sigma]
  refine Finset.sum_congr rfl ?_
  intro e he
  rw [Finset.card_product]
  have hadj : G.adj e.1 e.2 = true := (Finset.mem_filter.1 he).2
  have h1 : (Finset.univ.filter (fun v' : Fin m => G.adj e.1 v' = true ∧ v' ≠ e.2)) =
      (Finset.univ.filter (fun v' : Fin m => G.adj e.1 v' = true)).erase e.2 := by
    ext v'
    simp [Finset.mem_erase, Finset.mem_filter, and_comm]
  have h2 : (Finset.univ.filter (fun u' : Fin n => G.adj u' e.2 = true ∧ u' ≠ e.1)) =
      (Finset.univ.filter (fun u' : Fin n => G.adj u' e.2 = true)).erase e.1 := by
    ext u'
    simp [Finset.mem_erase, Finset.mem_filter, and_comm]
  rw [h1, h2]
  have hm1 : e.2 ∈ Finset.univ.filter (fun v' : Fin m => G.adj e.1 v' = true) :=
    Finset.mem_filter.2 ⟨Finset.mem_univ _, hadj⟩
  have hm2 : e.1 ∈ Finset.univ.filter (fun u' : Fin n => G.adj u' e.2 = true) :=
    Finset.mem_filter.2 ⟨Finset.mem_univ _, hadj⟩
  rw [Finset.card_erase_of_mem hm1, Finset.card_erase_of_mem hm2]
  rfl

private theorem three_path_bound {n m : ℕ} (G : BipartiteGraph n m) (hg : GirthGt6 G) :
    (∑ e ∈ G.edges, (G.leftDeg e.1 - 1) * (G.rightDeg e.2 - 1)) + G.edgeCount ≤ n * m := by
  rw [← card_P3 G]
  let endpt : (Σ _ : Fin n × Fin m, Fin m × Fin n) → Fin n × Fin m := fun x => (x.2.2, x.2.1)
  have hmaps : ∀ x ∈ P3 G, endpt x ∈ (Finset.univ : Finset (Fin n × Fin m)) \ G.edges := by
    intro x hx
    rw [Finset.mem_sdiff]
    refine ⟨Finset.mem_univ _, ?_⟩
    intro hmem
    unfold P3 at hx
    rcases Finset.mem_sigma.1 hx with ⟨he, hp⟩
    rcases Finset.mem_product.1 hp with ⟨hv', hu'⟩
    have huv : G.adj x.1.1 x.1.2 = true := (Finset.mem_filter.1 he).2
    have huv' : G.adj x.1.1 x.2.1 = true ∧ x.2.1 ≠ x.1.2 := (Finset.mem_filter.1 hv').2
    have hu'v : G.adj x.2.2 x.1.2 = true ∧ x.2.2 ≠ x.1.1 := (Finset.mem_filter.1 hu').2
    have hu'v' : G.adj x.2.2 x.2.1 = true := (Finset.mem_filter.1 hmem).2
    have hfalse := hg.1 x.1.1 x.2.2 x.1.2 x.2.1 hu'v.2.symm huv'.2.symm huv huv'.1 hu'v.1
    rw [hu'v'] at hfalse
    exact Bool.noConfusion hfalse
  have hinj : Set.InjOn endpt (P3 G : Set _) := by
    intro x hx y hy hxy
    have hx' : x ∈ P3 G := hx
    have hy' : y ∈ P3 G := hy
    unfold P3 at hx' hy'
    rcases Finset.mem_sigma.1 hx' with ⟨hex, hpx⟩
    rcases Finset.mem_product.1 hpx with ⟨hv'x, hu'x⟩
    rcases Finset.mem_sigma.1 hy' with ⟨hey, hpy⟩
    rcases Finset.mem_product.1 hpy with ⟨hv'y, hu'y⟩
    have hx_uv : G.adj x.1.1 x.1.2 = true := (Finset.mem_filter.1 hex).2
    have hx_uv' : G.adj x.1.1 x.2.1 = true ∧ x.2.1 ≠ x.1.2 := (Finset.mem_filter.1 hv'x).2
    have hx_u'v : G.adj x.2.2 x.1.2 = true ∧ x.2.2 ≠ x.1.1 := (Finset.mem_filter.1 hu'x).2
    have hy_uv : G.adj y.1.1 y.1.2 = true := (Finset.mem_filter.1 hey).2
    have hy_uv' : G.adj y.1.1 y.2.1 = true ∧ y.2.1 ≠ y.1.2 := (Finset.mem_filter.1 hv'y).2
    have hy_u'v : G.adj y.2.2 y.1.2 = true ∧ y.2.2 ≠ y.1.1 := (Finset.mem_filter.1 hu'y).2
    have hu'eq : x.2.2 = y.2.2 := (Prod.mk.inj hxy).1
    have hv'eq : x.2.1 = y.2.1 := (Prod.mk.inj hxy).2
    have h1eq : x.1 = y.1 := by
      by_cases hu : x.1.1 = y.1.1
      · by_cases hv : x.1.2 = y.1.2
        · exact Prod.ext hu hv
        · exfalso
          have hfalse := hg.1 x.1.1 x.2.2 x.1.2 y.1.2 hx_u'v.2.symm hv
            hx_uv (hu ▸ hy_uv) hx_u'v.1
          rw [hu'eq, hy_u'v.1] at hfalse
          exact Bool.noConfusion hfalse
      · by_cases hv : x.1.2 = y.1.2
        · exfalso
          have hfalse := hg.1 x.1.1 y.1.1 x.1.2 x.2.1 hu hx_uv'.2.symm
            hx_uv hx_uv'.1 (hv ▸ hy_uv)
          rw [hv'eq, hy_uv'.1] at hfalse
          exact Bool.noConfusion hfalse
        · exfalso
          have hfalse := hg.2 x.1.1 x.2.2 y.1.1 x.1.2 y.1.2 x.2.1
            hx_u'v.2.symm (hu'eq ▸ hy_u'v.2) (Ne.symm hu)
            hv (hv'eq ▸ hy_uv'.2.symm) hx_uv'.2
            hx_uv hx_u'v.1 (hu'eq ▸ hy_u'v.1) hy_uv (hv'eq ▸ hy_uv'.1)
          rw [hx_uv'.1] at hfalse
          exact Bool.noConfusion hfalse
    rcases x with ⟨x1, x21, x22⟩
    rcases y with ⟨y1, y21, y22⟩
    dsimp at h1eq hu'eq hv'eq
    subst h1eq; subst hu'eq; subst hv'eq
    rfl
  have hle : (P3 G).card ≤ ((Finset.univ : Finset (Fin n × Fin m)) \ G.edges).card :=
    Finset.card_le_card_of_injOn endpt hmaps hinj
  have hsum : ((Finset.univ : Finset (Fin n × Fin m)) \ G.edges).card + G.edges.card = n * m := by
    rw [Finset.card_sdiff_add_card_eq_card (Finset.subset_univ _), Finset.card_univ,
      Fintype.card_prod, Fintype.card_fin, Fintype.card_fin]
  unfold BipartiteGraph.edgeCount
  omega

private def induced {n m : ℕ} (G : BipartiteGraph n m)
    (L : Finset (Fin n)) (R : Finset (Fin m)) : BipartiteGraph n m where
  adj u v := decide (u ∈ L ∧ v ∈ R) && G.adj u v

private theorem induced_adj_true {n m : ℕ} (G : BipartiteGraph n m)
    (L : Finset (Fin n)) (R : Finset (Fin m)) (u : Fin n) (v : Fin m) :
    (induced G L R).adj u v = true ↔ u ∈ L ∧ v ∈ R ∧ G.adj u v = true := by
  simp [induced, and_assoc]

private theorem girthGt6_induced {n m : ℕ} (G : BipartiteGraph n m) (hg : GirthGt6 G)
    (L : Finset (Fin n)) (R : Finset (Fin m)) : GirthGt6 (induced G L R) := by
  constructor
  · intro u₁ u₂ v₁ v₂ hu hv h11 h12 h21
    rw [induced_adj_true] at h11 h12 h21
    have hf := hg.1 u₁ u₂ v₁ v₂ hu hv h11.2.2 h12.2.2 h21.2.2
    simp [induced, hf]
  · intro u₁ u₂ u₃ v₁ v₂ v₃ hu12 hu23 hu31 hv12 hv23 hv31 h11 h21 h22 h32 h33
    rw [induced_adj_true] at h11 h21 h22 h32 h33
    have hf := hg.2 u₁ u₂ u₃ v₁ v₂ v₃ hu12 hu23 hu31 hv12 hv23 hv31
      h11.2.2 h21.2.2 h22.2.2 h32.2.2 h33.2.2
    simp [induced, hf]

private theorem induced_erase_left {n m : ℕ} (G : BipartiteGraph n m)
    (L : Finset (Fin n)) (R : Finset (Fin m)) {u : Fin n} (hu : u ∈ L) :
    (induced G L R).edgeCount = (induced G (L.erase u) R).edgeCount + (induced G L R).leftDeg u := by
  unfold BipartiteGraph.edgeCount BipartiteGraph.edges BipartiteGraph.leftDeg
  have hdisj : Disjoint
      (Finset.univ.filter (fun e : Fin n × Fin m => (induced G (L.erase u) R).adj e.1 e.2))
      ((Finset.univ.filter (fun v : Fin m => (induced G L R).adj u v)).image (fun v => (u, v))) := by
    rw [Finset.disjoint_left]
    intro e he1 he2
    rcases Finset.mem_image.1 he2 with ⟨v, _, rfl⟩
    have h1 := (induced_adj_true G (L.erase u) R u v).1 (Finset.mem_filter.1 he1).2
    exact (Finset.mem_erase.1 h1.1).1 rfl
  have hunion :
      (Finset.univ.filter (fun e : Fin n × Fin m => (induced G L R).adj e.1 e.2)) =
      (Finset.univ.filter (fun e : Fin n × Fin m => (induced G (L.erase u) R).adj e.1 e.2)) ∪
      ((Finset.univ.filter (fun v : Fin m => (induced G L R).adj u v)).image (fun v => (u, v))) := by
    ext ⟨a, b⟩
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_union, Finset.mem_image,
      induced_adj_true, Finset.mem_erase, Prod.mk.injEq]
    constructor
    · rintro ⟨haL, hbR, hab⟩
      by_cases hau : a = u
      · right; exact ⟨b, ⟨hau ▸ haL, hbR, hau ▸ hab⟩, hau.symm, rfl⟩
      · left; exact ⟨⟨hau, haL⟩, hbR, hab⟩
    · rintro (⟨⟨_, haL⟩, hbR, hab⟩ | ⟨v, ⟨_, hvR, huv⟩, rfl, rfl⟩)
      · exact ⟨haL, hbR, hab⟩
      · exact ⟨hu, hvR, huv⟩
  rw [hunion, Finset.card_union_of_disjoint hdisj]
  congr 1
  exact Finset.card_image_of_injective _ (fun _ _ h => (Prod.mk.inj h).2)

private theorem induced_erase_right {n m : ℕ} (G : BipartiteGraph n m)
    (L : Finset (Fin n)) (R : Finset (Fin m)) {v : Fin m} (hv : v ∈ R) :
    (induced G L R).edgeCount = (induced G L (R.erase v)).edgeCount + (induced G L R).rightDeg v := by
  unfold BipartiteGraph.edgeCount BipartiteGraph.edges BipartiteGraph.rightDeg
  have hdisj : Disjoint
      (Finset.univ.filter (fun e : Fin n × Fin m => (induced G L (R.erase v)).adj e.1 e.2))
      ((Finset.univ.filter (fun u : Fin n => (induced G L R).adj u v)).image (fun u => (u, v))) := by
    rw [Finset.disjoint_left]
    intro e he1 he2
    rcases Finset.mem_image.1 he2 with ⟨u, _, rfl⟩
    have h1 := (induced_adj_true G L (R.erase v) u v).1 (Finset.mem_filter.1 he1).2
    exact (Finset.mem_erase.1 h1.2.1).1 rfl
  have hunion :
      (Finset.univ.filter (fun e : Fin n × Fin m => (induced G L R).adj e.1 e.2)) =
      (Finset.univ.filter (fun e : Fin n × Fin m => (induced G L (R.erase v)).adj e.1 e.2)) ∪
      ((Finset.univ.filter (fun u : Fin n => (induced G L R).adj u v)).image (fun u => (u, v))) := by
    ext ⟨a, b⟩
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_union, Finset.mem_image,
      induced_adj_true, Finset.mem_erase, Prod.mk.injEq]
    constructor
    · rintro ⟨haL, hbR, hab⟩
      by_cases hbv : b = v
      · right; exact ⟨a, ⟨haL, hbv ▸ hbR, hbv ▸ hab⟩, rfl, hbv.symm⟩
      · left; exact ⟨haL, ⟨hbv, hbR⟩, hab⟩
    · rintro (⟨haL, ⟨_, hbR⟩, hab⟩ | ⟨u, ⟨huL, _, huv⟩, rfl, rfl⟩)
      · exact ⟨haL, hbR, hab⟩
      · exact ⟨huL, hv, huv⟩
  rw [hunion, Finset.card_union_of_disjoint hdisj]
  congr 1
  exact Finset.card_image_of_injective _ (fun _ _ h => (Prod.mk.inj h).1)

private theorem prune_exists {n m : ℕ} (G : BipartiteGraph n m) (e : ℕ) :
    ∀ k : ℕ, ∀ (L : Finset (Fin n)) (R : Finset (Fin m)), L.card + R.card = k →
      ∃ L' ⊆ L, ∃ R' ⊆ R,
        (∀ u ∈ L', e < 4 * n * (induced G L' R').leftDeg u) ∧
        (∀ v ∈ R', e < 4 * m * (induced G L' R').rightDeg v) ∧
        4 * n * (4 * m * (induced G L R).edgeCount) ≤
          4 * n * (4 * m * (induced G L' R').edgeCount) +
          (L.card - L'.card) * (4 * m * e) + (R.card - R'.card) * (4 * n * e) := by
  intro k
  induction k with
  | zero =>
    intro L R hk
    have hL : L = ∅ := Finset.card_eq_zero.1 (by omega)
    have hR : R = ∅ := Finset.card_eq_zero.1 (by omega)
    subst hL; subst hR
    exact ⟨∅, Finset.Subset.refl _, ∅, Finset.Subset.refl _, by simp, by simp, by simp⟩
  | succ k ih =>
    intro L R hk
    by_cases hL : ∃ u ∈ L, 4 * n * (induced G L R).leftDeg u ≤ e
    · rcases hL with ⟨u, huL, hdu⟩
      have hcard : (L.erase u).card + R.card = k := by
        rw [Finset.card_erase_of_mem huL]
        have hpos : 0 < L.card := Finset.card_pos.2 ⟨u, huL⟩
        omega
      rcases ih (L.erase u) R hcard with ⟨L', hL'sub, R', hR'sub, hdegL, hdegR, hineq⟩
      refine ⟨L', hL'sub.trans (Finset.erase_subset u L), R', hR'sub, hdegL, hdegR, ?_⟩
      have hL'le : L'.card ≤ (L.erase u).card := Finset.card_le_card hL'sub
      have hLcard : L.card = (L.erase u).card + 1 := by
        rw [Finset.card_erase_of_mem huL]
        have hpos : 0 < L.card := Finset.card_pos.2 ⟨u, huL⟩
        omega
      have hdiff : L.card - L'.card = ((L.erase u).card - L'.card) + 1 := by omega
      have hedge := induced_erase_left G L R huL
      rw [hedge, mul_add, mul_add, hdiff, add_mul, one_mul]
      have hstep : 4 * n * (4 * m * (induced G L R).leftDeg u) ≤ 4 * m * e := by
        calc 4 * n * (4 * m * (induced G L R).leftDeg u)
            = 4 * m * (4 * n * (induced G L R).leftDeg u) := by ring
          _ ≤ 4 * m * e := Nat.mul_le_mul_left (4 * m) hdu
      omega
    · by_cases hR : ∃ v ∈ R, 4 * m * (induced G L R).rightDeg v ≤ e
      · rcases hR with ⟨v, hvR, hdv⟩
        have hcard : L.card + (R.erase v).card = k := by
          rw [Finset.card_erase_of_mem hvR]
          have hpos : 0 < R.card := Finset.card_pos.2 ⟨v, hvR⟩
          omega
        rcases ih L (R.erase v) hcard with ⟨L', hL'sub, R', hR'sub, hdegL, hdegR, hineq⟩
        refine ⟨L', hL'sub, R', hR'sub.trans (Finset.erase_subset v R), hdegL, hdegR, ?_⟩
        have hR'le : R'.card ≤ (R.erase v).card := Finset.card_le_card hR'sub
        have hRcard : R.card = (R.erase v).card + 1 := by
          rw [Finset.card_erase_of_mem hvR]
          have hpos : 0 < R.card := Finset.card_pos.2 ⟨v, hvR⟩
          omega
        have hdiff : R.card - R'.card = ((R.erase v).card - R'.card) + 1 := by omega
        have hedge := induced_erase_right G L R hvR
        rw [hedge, mul_add, mul_add, hdiff, add_mul, one_mul]
        have hstep : 4 * n * (4 * m * (induced G L R).rightDeg v) ≤ 4 * n * e :=
          Nat.mul_le_mul_left (4 * n) hdv
        omega
      · refine ⟨L, Finset.Subset.refl _, R, Finset.Subset.refl _, ?_, ?_, by simp⟩
        · intro u hu
          by_contra hle
          exact hL ⟨u, hu, Nat.not_lt.1 hle⟩
        · intro v hv
          by_contra hle
          exact hR ⟨v, hv, Nat.not_lt.1 hle⟩

private theorem nat_mul_sum {α : Type*} [DecidableEq α] (s : Finset α) (c : ℕ) (f : α → ℕ) :
    c * ∑ x ∈ s, f x = ∑ x ∈ s, c * f x := by
  induction s using Finset.induction_on with
  | empty => simp
  | insert a t ha ih => rw [Finset.sum_insert ha, Finset.sum_insert ha, mul_add, ih]

private theorem moore_upper_bound {n m : ℕ} (G : BipartiteGraph n m) (hg : GirthGt6 G) :
    G.edgeCount ≤ 8 * n + 8 * m ∨ G.edgeCount ^ 3 ≤ 128 * (n * m) ^ 2 := by
  by_cases hlin : G.edgeCount ≤ 8 * n + 8 * m
  · exact Or.inl hlin
  · right
    set e := G.edgeCount
    have hgt : 8 * n + 8 * m < e := Nat.not_le.1 hlin
    have hnm_pos : 0 < n * m := by
      have he_le : e ≤ n * m := by
        have h := three_path_bound G hg
        omega
      omega
    have hind_eq : (induced G Finset.univ Finset.univ).edgeCount = e := by
      change (induced G Finset.univ Finset.univ).edgeCount = G.edgeCount
      unfold BipartiteGraph.edgeCount BipartiteGraph.edges induced
      congr 1; ext p; simp
    rcases prune_exists G e (n + m) Finset.univ Finset.univ
        (by simp [Finset.card_univ, Fintype.card_fin]) with
      ⟨L', _, R', _, hdegL, hdegR, hineq⟩
    rw [hind_eq, Finset.card_univ, Finset.card_univ, Fintype.card_fin, Fintype.card_fin] at hineq
    let H := induced G L' R'
    have hcardL : n - L'.card ≤ n := Nat.sub_le n _
    have hcardR : m - R'.card ≤ m := Nat.sub_le m _
    have hhalf_mul : 8 * (n * m) * e ≤ 16 * (n * m) * H.edgeCount := by
      have h1 : (n - L'.card) * (4 * m * e) ≤ n * (4 * m * e) :=
        Nat.mul_le_mul_right _ hcardL
      have h2 : (m - R'.card) * (4 * n * e) ≤ m * (4 * n * e) :=
        Nat.mul_le_mul_right _ hcardR
      have h3 : 4 * n * (4 * m * e) = 16 * (n * m) * e := by ring
      have h4 : 4 * n * (4 * m * H.edgeCount) = 16 * (n * m) * H.edgeCount := by ring
      have h5 : n * (4 * m * e) + m * (4 * n * e) = 8 * (n * m) * e := by ring
      have h12 : (n - L'.card) * (4 * m * e) + (m - R'.card) * (4 * n * e) ≤ 8 * (n * m) * e := by
        rw [← h5]; exact Nat.add_le_add h1 h2
      change 4 * n * (4 * m * e) ≤ 4 * n * (4 * m * H.edgeCount) + (n - L'.card) * (4 * m * e) + (m - R'.card) * (4 * n * e) at hineq
      have h16 : 16 * (n * m) * e = 8 * (n * m) * e + 8 * (n * m) * e := by ring
      rw [h3, h4] at hineq
      omega
    have hhalf : e ≤ 2 * H.edgeCount := by
      have hmul : (8 * (n * m)) * e ≤ (8 * (n * m)) * (2 * H.edgeCount) := by
        have : 16 * (n * m) * H.edgeCount = 8 * (n * m) * (2 * H.edgeCount) := by ring
        omega
      exact Nat.le_of_mul_le_mul_left hmul (by omega)
    have h3H : (∑ x ∈ H.edges, (H.leftDeg x.1 - 1) * (H.rightDeg x.2 - 1)) ≤ n * m := by
      have h := three_path_bound H (girthGt6_induced G hg L' R')
      omega
    have hterm : ∀ x ∈ H.edges, e * e ≤ 64 * (n * m) * ((H.leftDeg x.1 - 1) * (H.rightDeg x.2 - 1)) := by
      intro x hx
      have hadj : H.adj x.1 x.2 = true := (Finset.mem_filter.1 hx).2
      have hmem := (induced_adj_true G L' R' x.1 x.2).1 hadj
      have hdL : e < 4 * n * H.leftDeg x.1 := hdegL x.1 hmem.1
      have hdR : e < 4 * m * H.rightDeg x.2 := hdegR x.2 hmem.2.1
      have hposL : 1 ≤ H.leftDeg x.1 := by
        by_contra h0
        have : H.leftDeg x.1 = 0 := by omega
        rw [this, mul_zero] at hdL
        omega
      have hposR : 1 ≤ H.rightDeg x.2 := by
        by_contra h0
        have : H.rightDeg x.2 = 0 := by omega
        rw [this, mul_zero] at hdR
        omega
      have h8L : e ≤ 8 * n * (H.leftDeg x.1 - 1) := by
        have hsub : 8 * n * (H.leftDeg x.1 - 1) + 8 * n = 8 * n * H.leftDeg x.1 := by
          rw [← mul_add_one, Nat.sub_add_cancel hposL]
        have h2L : 8 * n * H.leftDeg x.1 = 2 * (4 * n * H.leftDeg x.1) := by ring
        omega
      have h8R : e ≤ 8 * m * (H.rightDeg x.2 - 1) := by
        have hsub : 8 * m * (H.rightDeg x.2 - 1) + 8 * m = 8 * m * H.rightDeg x.2 := by
          rw [← mul_add_one, Nat.sub_add_cancel hposR]
        have h2R : 8 * m * H.rightDeg x.2 = 2 * (4 * m * H.rightDeg x.2) := by ring
        omega
      calc e * e ≤ (8 * n * (H.leftDeg x.1 - 1)) * (8 * m * (H.rightDeg x.2 - 1)) :=
            Nat.mul_le_mul h8L h8R
        _ = 64 * (n * m) * ((H.leftDeg x.1 - 1) * (H.rightDeg x.2 - 1)) := by ring
    have hsum_le : H.edgeCount * (e * e) ≤ 64 * (n * m) * (n * m) := by
      calc H.edgeCount * (e * e)
          = ∑ _x ∈ H.edges, (e * e) := by rw [Finset.sum_const, smul_eq_mul]; rfl
        _ ≤ ∑ x ∈ H.edges, 64 * (n * m) * ((H.leftDeg x.1 - 1) * (H.rightDeg x.2 - 1)) :=
            Finset.sum_le_sum hterm
        _ = 64 * (n * m) * ∑ x ∈ H.edges, (H.leftDeg x.1 - 1) * (H.rightDeg x.2 - 1) := by
            rw [← nat_mul_sum]
        _ ≤ 64 * (n * m) * (n * m) := Nat.mul_le_mul_left _ h3H
    calc e ^ 3 = e * (e * e) := by ring
      _ ≤ (2 * H.edgeCount) * (e * e) := Nat.mul_le_mul_right _ hhalf
      _ = 2 * (H.edgeCount * (e * e)) := by ring
      _ ≤ 2 * (64 * (n * m) * (n * m)) := Nat.mul_le_mul_left 2 hsum_le
      _ = 128 * (n * m) ^ 2 := by ring

/-! ### Part 2: Trivial Unbalanced Regimes (Double-Star Tree with n + m - 1 edges) -/

private def starTree (n m : ℕ) : BipartiteGraph n m where
  adj u v := decide (u.1 = 0 ∨ v.1 = 0)

private theorem part2_linear_tight (n m : ℕ) (hn : 1 ≤ n) (hm : 1 ≤ m) :
    ∃ G : BipartiteGraph n m, GirthGt6 G ∧ G.edgeCount = n + m - 1 := by
  refine ⟨starTree n m, ⟨?_, ?_⟩, ?_⟩
  · intro u₁ u₂ v₁ v₂ hu hv h11 h12 h21
    simp only [starTree, decide_eq_true_eq, decide_eq_false_iff_not, not_or] at h11 h12 h21 ⊢
    rcases h11 with hu1 | hv1
    · have hu2 : u₂.1 ≠ 0 := fun h => hu (Fin.ext (hu1.trans h.symm))
      rcases h21 with h2 | hv1'
      · exact absurd h2 hu2
      · exact ⟨hu2, fun h => hv (Fin.ext (hv1'.trans h.symm))⟩
    · have hv2 : v₂.1 ≠ 0 := fun h => hv (Fin.ext (hv1.trans h.symm))
      rcases h12 with hu1 | h2
      · exact ⟨fun h => hu (Fin.ext (hu1.trans h.symm)), hv2⟩
      · exact absurd h2 hv2
  · intro u₁ u₂ _ v₁ v₂ v₃ hu12 _ _ hv12 _ hv31 h11 h21 h22 _ _
    simp only [starTree, decide_eq_true_eq, decide_eq_false_iff_not, not_or] at h11 h21 h22 ⊢
    by_cases hu2 : u₂.1 = 0
    · have hu1 : u₁.1 ≠ 0 := fun h => hu12 (Fin.ext (h.trans hu2.symm))
      rcases h11 with h1 | hv1
      · exact absurd h1 hu1
      · exact ⟨hu1, fun h => hv31 (Fin.ext (h.trans hv1.symm))⟩
    · rcases h21 with h2 | hv1
      · exact absurd h2 hu2
      · rcases h22 with h2' | hv2
        · exact absurd h2' hu2
        · exact absurd (Fin.ext (hv1.trans hv2.symm)) hv12
  · unfold BipartiteGraph.edgeCount BipartiteGraph.edges starTree
    let A : Finset (Fin n × Fin m) := Finset.univ.filter (fun e => e.1.1 = 0)
    let B : Finset (Fin n × Fin m) := Finset.univ.filter (fun e => e.2.1 = 0)
    have hunion : Finset.univ.filter (fun e : Fin n × Fin m => decide (e.1.1 = 0 ∨ e.2.1 = 0)) = A ∪ B := by
      ext e; simp [A, B]
    have hinter : A ∩ B = {(⟨0, hn⟩, ⟨0, hm⟩)} := by
      ext ⟨u, v⟩
      simp only [A, B, Finset.mem_inter, Finset.mem_filter, Finset.mem_univ, true_and,
        Finset.mem_singleton, Prod.mk.injEq, Fin.ext_iff]
    have hAcard : A.card = m := by
      have hbij : A = Finset.univ.image (fun v : Fin m => (⟨0, hn⟩, v)) := by
        ext ⟨u, v⟩
        simp only [A, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_image,
          Prod.mk.injEq, Fin.ext_iff]
        constructor
        · intro hu; exact ⟨v, hu.symm, rfl⟩
        · rintro ⟨_, hu, _⟩; exact hu.symm
      rw [hbij, Finset.card_image_of_injective _ (fun _ _ h => (Prod.mk.inj h).2),
        Finset.card_univ, Fintype.card_fin]
    have hBcard : B.card = n := by
      have hbij : B = Finset.univ.image (fun u : Fin n => (u, ⟨0, hm⟩)) := by
        ext ⟨u, v⟩
        simp only [B, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_image,
          Prod.mk.injEq, Fin.ext_iff]
        constructor
        · intro hv; exact ⟨u, rfl, hv.symm⟩
        · rintro ⟨_, _, hv⟩; exact hv.symm
      rw [hbij, Finset.card_image_of_injective _ (fun _ _ h => (Prod.mk.inj h).1),
        Finset.card_univ, Fintype.card_fin]
    have hci := Finset.card_union_add_card_inter A B
    rw [hinter, Finset.card_singleton, hAcard, hBcard] at hci
    change (Finset.univ.filter (fun e : Fin n × Fin m => decide (e.1.1 = 0 ∨ e.2.1 = 0))).card = n + m - 1
    rw [hunion]
    omega

/-! ### Coordinate Encodings for Fin (p^k) ↔ (ZMod p)^k -/

private theorem base_p_lt {p a b c : ℕ} (ha : a < p) (hb : b < c) : a + p * b < p * c := by
  have h1 : b + 1 ≤ c := hb
  have h2 : p * (b + 1) ≤ p * c := Nat.mul_le_mul_left p h1
  rw [mul_add, mul_one] at h2
  omega

private def dec2 (p : ℕ) (x : Fin (p ^ 2)) : ZMod p × ZMod p :=
  (((x.1 % p : ℕ) : ZMod p), ((x.1 / p : ℕ) : ZMod p))

private def enc2 (p : ℕ) (hp : 0 < p) (a : ZMod p × ZMod p) : Fin (p ^ 2) :=
  have : NeZero p := ⟨Nat.ne_of_gt hp⟩
  ⟨a.1.val + p * a.2.val, by
    have h1 : a.1.val < p := a.1.val_lt
    have h2 : a.2.val < p := a.2.val_lt
    have : a.1.val + p * a.2.val < p * p := base_p_lt h1 h2
    simpa [sq] using this⟩

private theorem dec2_enc2 (p : ℕ) (hp : 0 < p) (a : ZMod p × ZMod p) :
    dec2 p (enc2 p hp a) = a := by
  have : NeZero p := ⟨Nat.ne_of_gt hp⟩
  rcases a with ⟨a1, a2⟩
  have h1 : a1.val < p := a1.val_lt
  simp only [dec2, enc2, Prod.mk.injEq]
  constructor
  · rw [Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt h1, ZMod.natCast_zmod_val]
  · rw [Nat.add_mul_div_left _ _ hp, Nat.div_eq_of_lt h1, zero_add, ZMod.natCast_zmod_val]

private theorem enc2_dec2 (p : ℕ) (hp : 0 < p) (x : Fin (p ^ 2)) :
    enc2 p hp (dec2 p x) = x := by
  have : NeZero p := ⟨Nat.ne_of_gt hp⟩
  apply Fin.ext
  simp only [enc2, dec2, ZMod.val_natCast]
  have hdiv : x.1 / p < p := by
    have hx : x.1 < p * p := by simpa [sq] using x.2
    exact Nat.div_lt_of_lt_mul hx
  rw [Nat.mod_mod, Nat.mod_eq_of_lt hdiv, add_comm, Nat.div_add_mod]

private def dec3 (p : ℕ) (x : Fin (p ^ 3)) : ZMod p × ZMod p × ZMod p :=
  (((x.1 % p : ℕ) : ZMod p), (((x.1 / p) % p : ℕ) : ZMod p), ((x.1 / (p ^ 2) : ℕ) : ZMod p))

private def enc3 (p : ℕ) (hp : 0 < p) (a : ZMod p × ZMod p × ZMod p) : Fin (p ^ 3) :=
  have : NeZero p := ⟨Nat.ne_of_gt hp⟩
  ⟨a.1.val + p * (a.2.1.val + p * a.2.2.val), by
    have h1 : a.1.val < p := a.1.val_lt
    have h2 : a.2.1.val < p := a.2.1.val_lt
    have h3 : a.2.2.val < p := a.2.2.val_lt
    have : a.1.val + p * (a.2.1.val + p * a.2.2.val) < p * (p * p) := base_p_lt h1 (base_p_lt h2 h3)
    have hp3 : p ^ 3 = p * (p * p) := by ring
    omega⟩

private theorem dec3_enc3 (p : ℕ) (hp : 0 < p) (a : ZMod p × ZMod p × ZMod p) :
    dec3 p (enc3 p hp a) = a := by
  have : NeZero p := ⟨Nat.ne_of_gt hp⟩
  rcases a with ⟨a1, a2, a3⟩
  have h1 : a1.val < p := a1.val_lt
  have h2 : a2.val < p := a2.val_lt
  simp only [dec3, enc3, Prod.mk.injEq]
  refine ⟨?_, ?_, ?_⟩
  · rw [Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt h1, ZMod.natCast_zmod_val]
  · rw [Nat.add_mul_div_left _ _ hp, Nat.div_eq_of_lt h1, zero_add,
      Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt h2, ZMod.natCast_zmod_val]
  · rw [sq, ← Nat.div_div_eq_div_mul, Nat.add_mul_div_left _ _ hp, Nat.div_eq_of_lt h1, zero_add,
      Nat.add_mul_div_left _ _ hp, Nat.div_eq_of_lt h2, zero_add, ZMod.natCast_zmod_val]

private theorem enc3_dec3 (p : ℕ) (hp : 0 < p) (x : Fin (p ^ 3)) :
    enc3 p hp (dec3 p x) = x := by
  have : NeZero p := ⟨Nat.ne_of_gt hp⟩
  apply Fin.ext
  simp only [enc3, dec3, ZMod.val_natCast]
  have hdiv2 : x.1 / p ^ 2 < p := by
    have hx : x.1 < p ^ 2 * p := by
      have h : p ^ 3 = p ^ 2 * p := by ring
      rw [← h]; exact x.2
    exact Nat.div_lt_of_lt_mul hx
  rw [Nat.mod_mod, Nat.mod_mod, Nat.mod_eq_of_lt hdiv2]
  have hsq : x.1 / p ^ 2 = (x.1 / p) / p := by rw [sq, Nat.div_div_eq_div_mul]
  rw [hsq]
  have hinner : (x.1 / p) % p + p * ((x.1 / p) / p) = x.1 / p := by
    rw [add_comm]; exact Nat.div_add_mod (x.1 / p) p
  rw [hinner, add_comm]
  exact Nat.div_add_mod x.1 p

private def dec4 (p : ℕ) (x : Fin (p ^ 4)) : ZMod p × (ZMod p × ZMod p) × ZMod p :=
  (((x.1 % p : ℕ) : ZMod p),
   ((((x.1 / p) % p : ℕ) : ZMod p), (((x.1 / p ^ 2) % p : ℕ) : ZMod p)),
   ((x.1 / p ^ 3 : ℕ) : ZMod p))

private def enc4 (p : ℕ) (hp : 0 < p) (b : ZMod p × (ZMod p × ZMod p) × ZMod p) : Fin (p ^ 4) :=
  have : NeZero p := ⟨Nat.ne_of_gt hp⟩
  ⟨b.1.val + p * (b.2.1.1.val + p * (b.2.1.2.val + p * b.2.2.val)), by
    have h1 : b.1.val < p := b.1.val_lt
    have h2 : b.2.1.1.val < p := b.2.1.1.val_lt
    have h3 : b.2.1.2.val < p := b.2.1.2.val_lt
    have h4 : b.2.2.val < p := b.2.2.val_lt
    have h34 : b.2.1.2.val + p * b.2.2.val < p * p := base_p_lt h3 h4
    have h234 : b.2.1.1.val + p * (b.2.1.2.val + p * b.2.2.val) < p * (p * p) := base_p_lt h2 h34
    have : b.1.val + p * (b.2.1.1.val + p * (b.2.1.2.val + p * b.2.2.val)) < p * (p * (p * p)) := base_p_lt h1 h234
    have hp4 : p ^ 4 = p * (p * (p * p)) := by ring
    omega⟩

private theorem dec4_enc4 (p : ℕ) (hp : 0 < p) (b : ZMod p × (ZMod p × ZMod p) × ZMod p) :
    dec4 p (enc4 p hp b) = b := by
  have : NeZero p := ⟨Nat.ne_of_gt hp⟩
  rcases b with ⟨u, ⟨v1, v2⟩, w⟩
  have h1 : u.val < p := u.val_lt
  have h2 : v1.val < p := v1.val_lt
  have h3 : v2.val < p := v2.val_lt
  have hd1 : (u.val + p * (v1.val + p * (v2.val + p * w.val))) / p =
      v1.val + p * (v2.val + p * w.val) := by
    rw [Nat.add_mul_div_left _ _ hp, Nat.div_eq_of_lt h1, zero_add]
  have hd2 : (u.val + p * (v1.val + p * (v2.val + p * w.val))) / p ^ 2 =
      v2.val + p * w.val := by
    rw [sq, ← Nat.div_div_eq_div_mul, hd1, Nat.add_mul_div_left _ _ hp, Nat.div_eq_of_lt h2, zero_add]
  have hd3 : (u.val + p * (v1.val + p * (v2.val + p * w.val))) / p ^ 3 = w.val := by
    have h3eq : p ^ 3 = p ^ 2 * p := by ring
    rw [h3eq, ← Nat.div_div_eq_div_mul, hd2, Nat.add_mul_div_left _ _ hp, Nat.div_eq_of_lt h3, zero_add]
  simp only [dec4, enc4, Prod.mk.injEq]
  refine ⟨?_, ⟨?_, ?_⟩, ?_⟩
  · rw [Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt h1, ZMod.natCast_zmod_val]
  · rw [hd1, Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt h2, ZMod.natCast_zmod_val]
  · rw [hd2, Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt h3, ZMod.natCast_zmod_val]
  · rw [hd3, ZMod.natCast_zmod_val]

private theorem enc4_dec4 (p : ℕ) (hp : 0 < p) (x : Fin (p ^ 4)) :
    enc4 p hp (dec4 p x) = x := by
  have : NeZero p := ⟨Nat.ne_of_gt hp⟩
  apply Fin.ext
  simp only [enc4, dec4, ZMod.val_natCast]
  have hdiv3 : x.1 / p ^ 3 < p := by
    have hx : x.1 < p ^ 3 * p := by
      have h : p ^ 4 = p ^ 3 * p := by ring
      rw [← h]; exact x.2
    exact Nat.div_lt_of_lt_mul hx
  rw [Nat.mod_mod, Nat.mod_mod, Nat.mod_mod, Nat.mod_eq_of_lt hdiv3]
  have h3 : x.1 / p ^ 3 = (x.1 / p ^ 2) / p := by
    have : p ^ 3 = p ^ 2 * p := by ring
    rw [this, Nat.div_div_eq_div_mul]
  have h2 : x.1 / p ^ 2 = (x.1 / p) / p := by rw [sq, Nat.div_div_eq_div_mul]
  rw [h3]
  have s1 : (x.1 / p ^ 2) % p + p * ((x.1 / p ^ 2) / p) = x.1 / p ^ 2 := by
    rw [add_comm]; exact Nat.div_add_mod _ p
  rw [s1, h2]
  have s2 : (x.1 / p) % p + p * ((x.1 / p) / p) = x.1 / p := by
    rw [add_comm]; exact Nat.div_add_mod _ p
  rw [s2, add_comm]
  exact Nat.div_add_mod x.1 p

private def dec5 (p : ℕ) (x : Fin (p ^ 5)) : (ZMod p × ZMod p) × (ZMod p × ZMod p) × ZMod p :=
  ((((x.1 % p : ℕ) : ZMod p), (((x.1 / p) % p : ℕ) : ZMod p)),
   ((((x.1 / p ^ 2) % p : ℕ) : ZMod p), (((x.1 / p ^ 3) % p : ℕ) : ZMod p)),
   ((x.1 / p ^ 4 : ℕ) : ZMod p))

private def enc5 (p : ℕ) (hp : 0 < p) (a : (ZMod p × ZMod p) × (ZMod p × ZMod p) × ZMod p) :
    Fin (p ^ 5) :=
  have : NeZero p := ⟨Nat.ne_of_gt hp⟩
  ⟨a.1.1.val + p * (a.1.2.val + p * (a.2.1.1.val + p * (a.2.1.2.val + p * a.2.2.val))), by
    have h1 : a.1.1.val < p := a.1.1.val_lt
    have h2 : a.1.2.val < p := a.1.2.val_lt
    have h3 : a.2.1.1.val < p := a.2.1.1.val_lt
    have h4 : a.2.1.2.val < p := a.2.1.2.val_lt
    have h5 : a.2.2.val < p := a.2.2.val_lt
    have s45 : a.2.1.2.val + p * a.2.2.val < p * p := base_p_lt h4 h5
    have s345 : a.2.1.1.val + p * (a.2.1.2.val + p * a.2.2.val) < p * (p * p) := base_p_lt h3 s45
    have s2345 : a.1.2.val + p * (a.2.1.1.val + p * (a.2.1.2.val + p * a.2.2.val)) < p * (p * (p * p)) := base_p_lt h2 s345
    have s1 : a.1.1.val + p * (a.1.2.val + p * (a.2.1.1.val + p * (a.2.1.2.val + p * a.2.2.val))) <
        p * (p * (p * (p * p))) := base_p_lt h1 s2345
    have hp5 : p ^ 5 = p * (p * (p * (p * p))) := by ring
    omega⟩

private theorem dec5_enc5 (p : ℕ) (hp : 0 < p) (a : (ZMod p × ZMod p) × (ZMod p × ZMod p) × ZMod p) :
    dec5 p (enc5 p hp a) = a := by
  have : NeZero p := ⟨Nat.ne_of_gt hp⟩
  rcases a with ⟨⟨x1, x2⟩, ⟨y1, y2⟩, z⟩
  have h1 : x1.val < p := x1.val_lt
  have h2 : x2.val < p := x2.val_lt
  have h3 : y1.val < p := y1.val_lt
  have h4 : y2.val < p := y2.val_lt
  have hd1 : (x1.val + p * (x2.val + p * (y1.val + p * (y2.val + p * z.val)))) / p =
      x2.val + p * (y1.val + p * (y2.val + p * z.val)) := by
    rw [Nat.add_mul_div_left _ _ hp, Nat.div_eq_of_lt h1, zero_add]
  have hd2 : (x1.val + p * (x2.val + p * (y1.val + p * (y2.val + p * z.val)))) / p ^ 2 =
      y1.val + p * (y2.val + p * z.val) := by
    rw [sq, ← Nat.div_div_eq_div_mul, hd1, Nat.add_mul_div_left _ _ hp, Nat.div_eq_of_lt h2, zero_add]
  have hd3 : (x1.val + p * (x2.val + p * (y1.val + p * (y2.val + p * z.val)))) / p ^ 3 =
      y2.val + p * z.val := by
    have h3eq : p ^ 3 = p ^ 2 * p := by ring
    rw [h3eq, ← Nat.div_div_eq_div_mul, hd2, Nat.add_mul_div_left _ _ hp, Nat.div_eq_of_lt h3, zero_add]
  have hd4 : (x1.val + p * (x2.val + p * (y1.val + p * (y2.val + p * z.val)))) / p ^ 4 = z.val := by
    have h4eq : p ^ 4 = p ^ 3 * p := by ring
    rw [h4eq, ← Nat.div_div_eq_div_mul, hd3, Nat.add_mul_div_left _ _ hp, Nat.div_eq_of_lt h4, zero_add]
  simp only [dec5, enc5, Prod.mk.injEq]
  refine ⟨⟨?_, ?_⟩, ⟨?_, ?_⟩, ?_⟩
  · rw [Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt h1, ZMod.natCast_zmod_val]
  · rw [hd1, Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt h2, ZMod.natCast_zmod_val]
  · rw [hd2, Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt h3, ZMod.natCast_zmod_val]
  · rw [hd3, Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt h4, ZMod.natCast_zmod_val]
  · rw [hd4, ZMod.natCast_zmod_val]

private theorem enc5_dec5 (p : ℕ) (hp : 0 < p) (x : Fin (p ^ 5)) :
    enc5 p hp (dec5 p x) = x := by
  have : NeZero p := ⟨Nat.ne_of_gt hp⟩
  apply Fin.ext
  simp only [enc5, dec5, ZMod.val_natCast]
  have hdiv4 : x.1 / p ^ 4 < p := by
    have hx : x.1 < p ^ 4 * p := by
      have h : p ^ 5 = p ^ 4 * p := by ring
      rw [← h]; exact x.2
    exact Nat.div_lt_of_lt_mul hx
  rw [Nat.mod_mod, Nat.mod_mod, Nat.mod_mod, Nat.mod_mod, Nat.mod_eq_of_lt hdiv4]
  have h4 : x.1 / p ^ 4 = (x.1 / p ^ 3) / p := by
    have : p ^ 4 = p ^ 3 * p := by ring
    rw [this, Nat.div_div_eq_div_mul]
  have h3 : x.1 / p ^ 3 = (x.1 / p ^ 2) / p := by
    have : p ^ 3 = p ^ 2 * p := by ring
    rw [this, Nat.div_div_eq_div_mul]
  have h2 : x.1 / p ^ 2 = (x.1 / p) / p := by rw [sq, Nat.div_div_eq_div_mul]
  rw [h4]
  have s1 : (x.1 / p ^ 3) % p + p * ((x.1 / p ^ 3) / p) = x.1 / p ^ 3 := by
    rw [add_comm]; exact Nat.div_add_mod _ p
  rw [s1, h3]
  have s2 : (x.1 / p ^ 2) % p + p * ((x.1 / p ^ 2) / p) = x.1 / p ^ 2 := by
    rw [add_comm]; exact Nat.div_add_mod _ p
  rw [s2, h2]
  have s3 : (x.1 / p) % p + p * ((x.1 / p) / p) = x.1 / p := by
    rw [add_comm]; exact Nat.div_add_mod _ p
  rw [s3, add_comm]
  exact Nat.div_add_mod x.1 p

/-! ### Part 3a: Balanced Tightness via Wenger Graph W_3(p) -/

private def wenger3 (p : ℕ) : BipartiteGraph (p ^ 3) (p ^ 3) where
  adj u v :=
    let a := dec3 p u
    let b := dec3 p v
    decide (a.2.1 + b.2.1 = a.1 * b.1 ∧ a.2.2 + b.2.2 = a.1 * b.2.1)

private theorem part3a_balanced_tight (p : ℕ) (hp : Nat.Prime p) :
    ∃ G : BipartiteGraph (p ^ 3) (p ^ 3), GirthGt6 G ∧ G.edgeCount = p ^ 4 := by
  have hp_pos : 0 < p := hp.pos
  have : NeZero p := ⟨hp.ne_zero⟩
  refine ⟨wenger3 p, ⟨?_, ?_⟩, ?_⟩
  · -- C4Free
    intro u₁ u₂ v₁ v₂ hu hv h11 h12 h21
    simp only [wenger3, decide_eq_true_eq, decide_eq_false_iff_not] at h11 h12 h21 ⊢
    intro h22
    set a₁ := dec3 p u₁; set a₂ := dec3 p u₂
    set b₁ := dec3 p v₁; set b₂ := dec3 p v₂
    have ha_ne : a₁ ≠ a₂ := fun h => hu (by rw [← enc3_dec3 p hp_pos u₁, ← enc3_dec3 p hp_pos u₂]; exact congrArg (enc3 p hp_pos) h)
    have hb_ne : b₁ ≠ b₂ := fun h => hv (by rw [← enc3_dec3 p hp_pos v₁, ← enc3_dec3 p hp_pos v₂]; exact congrArg (enc3 p hp_pos) h)
    have hx_ne : a₁.1 ≠ a₂.1 := by
      intro hx
      apply ha_ne
      apply Prod.ext hx
      have hy : a₁.2.1 = a₂.2.1 := by
        have : a₁.2.1 + b₁.2.1 = a₂.2.1 + b₁.2.1 := by rw [h11.1, h21.1, hx]
        exact add_right_cancel this
      have hz : a₁.2.2 = a₂.2.2 := by
        have : a₁.2.2 + b₁.2.2 = a₂.2.2 + b₁.2.2 := by rw [h11.2, h21.2, hx]
        exact add_right_cancel this
      exact Prod.ext hy hz
    have hu_ne : b₁.1 ≠ b₂.1 := by
      intro hbu
      apply hb_ne
      apply Prod.ext hbu
      have hv' : b₁.2.1 = b₂.2.1 := by
        have : a₁.2.1 + b₁.2.1 = a₁.2.1 + b₂.2.1 := by rw [h11.1, h12.1, hbu]
        exact add_left_cancel this
      have hw' : b₁.2.2 = b₂.2.2 := by
        have : a₁.2.2 + b₁.2.2 = a₁.2.2 + b₂.2.2 := by rw [h11.2, h12.2, hv']
        exact add_left_cancel this
      exact Prod.ext hv' hw'
    have hprod : (a₁.1 - a₂.1) * (b₁.1 - b₂.1) = 0 := by
      have h1 : b₁.2.1 - b₂.2.1 = a₁.1 * (b₁.1 - b₂.1) := by
        calc b₁.2.1 - b₂.2.1 = (a₁.2.1 + b₁.2.1) - (a₁.2.1 + b₂.2.1) := by ring
          _ = a₁.1 * b₁.1 - a₁.1 * b₂.1 := by rw [h11.1, h12.1]
          _ = a₁.1 * (b₁.1 - b₂.1) := by ring
      have h2 : b₁.2.1 - b₂.2.1 = a₂.1 * (b₁.1 - b₂.1) := by
        calc b₁.2.1 - b₂.2.1 = (a₂.2.1 + b₁.2.1) - (a₂.2.1 + b₂.2.1) := by ring
          _ = a₂.1 * b₁.1 - a₂.1 * b₂.1 := by rw [h21.1, h22.1]
          _ = a₂.1 * (b₁.1 - b₂.1) := by ring
      calc (a₁.1 - a₂.1) * (b₁.1 - b₂.1)
          = a₁.1 * (b₁.1 - b₂.1) - a₂.1 * (b₁.1 - b₂.1) := by ring
        _ = (b₁.2.1 - b₂.2.1) - (b₁.2.1 - b₂.2.1) := by rw [← h1, ← h2]
        _ = 0 := sub_self _
    rcases zmod_mul_eq_zero hp hprod with hx0 | hu0
    · exact hx_ne (sub_eq_zero.1 hx0)
    · exact hu_ne (sub_eq_zero.1 hu0)
  · -- C6Free
    intro u₁ u₂ u₃ v₁ v₂ v₃ hu12 hu23 hu31 hv12 hv23 hv31 h11 h21 h22 h32 h33
    simp only [wenger3, decide_eq_true_eq, decide_eq_false_iff_not] at h11 h21 h22 h32 h33 ⊢
    intro h13
    set a₁ := dec3 p u₁; set a₂ := dec3 p u₂; set a₃ := dec3 p u₃
    set b₁ := dec3 p v₁; set b₂ := dec3 p v₂; set b₃ := dec3 p v₃
    have ha12 : a₁.1 ≠ a₂.1 := by
      intro hx
      apply hu12
      rw [← enc3_dec3 p hp_pos u₁, ← enc3_dec3 p hp_pos u₂]
      congr 1
      apply Prod.ext hx
      have hy : a₁.2.1 = a₂.2.1 := add_right_cancel (by rw [h11.1, h21.1, hx])
      have hz : a₁.2.2 = a₂.2.2 := add_right_cancel (by rw [h11.2, h21.2, hx])
      exact Prod.ext hy hz
    have ha13 : a₁.1 ≠ a₃.1 := by
      intro hx
      apply hu31
      rw [← enc3_dec3 p hp_pos u₃, ← enc3_dec3 p hp_pos u₁]
      congr 1
      apply Prod.ext hx.symm
      have hy : a₃.2.1 = a₁.2.1 := add_right_cancel (by rw [h33.1, h13.1, hx])
      have hz : a₃.2.2 = a₁.2.2 := add_right_cancel (by rw [h33.2, h13.2, hx])
      exact Prod.ext hy hz
    have hb13 : b₁.1 ≠ b₃.1 := by
      intro hbu
      apply hv31
      rw [← enc3_dec3 p hp_pos v₃, ← enc3_dec3 p hp_pos v₁]
      congr 1
      apply Prod.ext hbu.symm
      have hv' : b₃.2.1 = b₁.2.1 := add_left_cancel (by rw [h13.1, h11.1, hbu])
      have hw' : b₃.2.2 = b₁.2.2 := add_left_cancel (by rw [h13.2, h11.2, hv'])
      exact Prod.ext hv' hw'
    have htel1 : (a₁.1 - a₂.1) * (b₁.1 - b₃.1) + (a₂.1 - a₃.1) * (b₂.1 - b₃.1) = 0 := by
      calc (a₁.1 - a₂.1) * (b₁.1 - b₃.1) + (a₂.1 - a₃.1) * (b₂.1 - b₃.1)
          = (a₁.1 * b₁.1 - a₂.1 * b₁.1) + (a₂.1 * b₂.1 - a₃.1 * b₂.1) + (a₃.1 * b₃.1 - a₁.1 * b₃.1) := by ring
        _ = ((a₁.2.1 + b₁.2.1) - (a₂.2.1 + b₁.2.1)) + ((a₂.2.1 + b₂.2.1) - (a₃.2.1 + b₂.2.1)) +
            ((a₃.2.1 + b₃.2.1) - (a₁.2.1 + b₃.2.1)) := by
            rw [← h11.1, ← h21.1, ← h22.1, ← h32.1, ← h33.1, ← h13.1]
        _ = 0 := by ring
    have htel2 : (a₁.1 - a₂.1) * (b₁.2.1 - b₃.2.1) + (a₂.1 - a₃.1) * (b₂.2.1 - b₃.2.1) = 0 := by
      calc (a₁.1 - a₂.1) * (b₁.2.1 - b₃.2.1) + (a₂.1 - a₃.1) * (b₂.2.1 - b₃.2.1)
          = (a₁.1 * b₁.2.1 - a₂.1 * b₁.2.1) + (a₂.1 * b₂.2.1 - a₃.1 * b₂.2.1) +
            (a₃.1 * b₃.2.1 - a₁.1 * b₃.2.1) := by ring
        _ = ((a₁.2.2 + b₁.2.2) - (a₂.2.2 + b₁.2.2)) + ((a₂.2.2 + b₂.2.2) - (a₃.2.2 + b₂.2.2)) +
            ((a₃.2.2 + b₃.2.2) - (a₁.2.2 + b₃.2.2)) := by
            rw [← h11.2, ← h21.2, ← h22.2, ← h32.2, ← h33.2, ← h13.2]
        _ = 0 := by ring
    have hv13 : b₁.2.1 - b₃.2.1 = a₁.1 * (b₁.1 - b₃.1) := by
      calc b₁.2.1 - b₃.2.1 = (a₁.2.1 + b₁.2.1) - (a₁.2.1 + b₃.2.1) := by ring
        _ = a₁.1 * b₁.1 - a₁.1 * b₃.1 := by rw [h11.1, h13.1]
        _ = a₁.1 * (b₁.1 - b₃.1) := by ring
    have hv23 : b₂.2.1 - b₃.2.1 = a₃.1 * (b₂.1 - b₃.1) := by
      calc b₂.2.1 - b₃.2.1 = (a₃.2.1 + b₂.2.1) - (a₃.2.1 + b₃.2.1) := by ring
        _ = a₃.1 * b₂.1 - a₃.1 * b₃.1 := by rw [h32.1, h33.1]
        _ = a₃.1 * (b₂.1 - b₃.1) := by ring
    rw [hv13, hv23] at htel2
    have hprod : (a₁.1 - a₃.1) * ((a₁.1 - a₂.1) * (b₁.1 - b₃.1)) = 0 := by
      calc (a₁.1 - a₃.1) * ((a₁.1 - a₂.1) * (b₁.1 - b₃.1))
          = ((a₁.1 - a₂.1) * (a₁.1 * (b₁.1 - b₃.1)) + (a₂.1 - a₃.1) * (a₃.1 * (b₂.1 - b₃.1))) -
            a₃.1 * ((a₁.1 - a₂.1) * (b₁.1 - b₃.1) + (a₂.1 - a₃.1) * (b₂.1 - b₃.1)) := by ring
        _ = 0 - a₃.1 * 0 := by rw [htel2, htel1]
        _ = 0 := by ring
    rcases zmod_mul_eq_zero hp hprod with h13z | hrest
    · exact ha13 (sub_eq_zero.1 h13z)
    · rcases zmod_mul_eq_zero hp hrest with h12z | hb13z
      · exact ha12 (sub_eq_zero.1 h12z)
      · exact hb13 (sub_eq_zero.1 hb13z)
  · -- Edge count = p^4
    unfold BipartiteGraph.edgeCount BipartiteGraph.edges
    let f : Fin (p ^ 3) × ZMod p → Fin (p ^ 3) × Fin (p ^ 3) := fun ⟨u, b1⟩ =>
      let a := dec3 p u
      let b2 := a.1 * b1 - a.2.1
      let b3 := a.1 * b2 - a.2.2
      (u, enc3 p hp_pos (b1, b2, b3))
    have hbij : Finset.univ.filter (fun e : Fin (p ^ 3) × Fin (p ^ 3) => (wenger3 p).adj e.1 e.2) =
        Finset.univ.image f := by
      ext ⟨u, v⟩
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_image, wenger3,
        decide_eq_true_eq]
      constructor
      · rintro ⟨h1, h2⟩
        refine ⟨(u, (dec3 p v).1), ?_⟩
        dsimp [f]
        refine Prod.ext rfl ?_
        have hb2 : (dec3 p u).1 * (dec3 p v).1 - (dec3 p u).2.1 = (dec3 p v).2.1 := by
          rw [← h1]; ring
        have hb3 : (dec3 p u).1 * ((dec3 p u).1 * (dec3 p v).1 - (dec3 p u).2.1) - (dec3 p u).2.2 =
            (dec3 p v).2.2 := by
          rw [hb2, ← h2]; ring
        have htri : ((dec3 p v).1, (dec3 p u).1 * (dec3 p v).1 - (dec3 p u).2.1,
            (dec3 p u).1 * ((dec3 p u).1 * (dec3 p v).1 - (dec3 p u).2.1) - (dec3 p u).2.2) = dec3 p v :=
          Prod.ext rfl (Prod.ext hb2 hb3)
        rw [htri, enc3_dec3 p hp_pos v]
      · rintro ⟨⟨u', b1⟩, h⟩
        rcases Prod.mk.inj h with ⟨rfl, rfl⟩
        simp only [dec3_enc3]
        constructor <;> ring
    have hinj : Function.Injective f := by
      intro ⟨u₁, b₁⟩ ⟨u₂, b₂⟩ h
      rcases Prod.mk.inj h with ⟨rfl, hv⟩
      have hdec := congrArg (dec3 p) hv
      simp only [dec3_enc3] at hdec
      exact Prod.ext rfl (Prod.mk.inj hdec).1
    rw [hbij, Finset.card_image_of_injective _ hinj, Finset.card_univ, Fintype.card_prod,
      Fintype.card_fin, ZMod.card]
    ring

/-! ### Part 3b: Strictly Unbalanced Intermediate Tightness via Affine H(3, p^2) -/

private def hermGraph (p : ℕ) : BipartiteGraph (p ^ 5) (p ^ 4) where
  adj u v :=
    let a := dec5 p u
    let b := dec4 p v
    decide (a.2.1.1 + b.2.1.1 = b.1 * a.1.1 ∧
            a.2.1.2 + b.2.1.2 = b.1 * a.1.2 ∧
            a.2.2 + b.2.2 = a.1.1 * b.2.1.1 + a.1.2 * b.2.1.2)

private theorem part3b_unbalanced_tight (p : ℕ) (hp : Nat.Prime p) (hmod : p % 4 = 3) :
    ∃ G : BipartiteGraph (p ^ 5) (p ^ 4), GirthGt6 G ∧ G.edgeCount = p ^ 6 := by
  have hp_pos : 0 < p := hp.pos
  have : NeZero p := ⟨hp.ne_zero⟩
  refine ⟨hermGraph p, ⟨?_, ?_⟩, ?_⟩
  · -- C4Free
    intro u₁ u₂ v₁ v₂ hu hv h11 h12 h21
    simp only [hermGraph, decide_eq_true_eq, decide_eq_false_iff_not] at h11 h12 h21 ⊢
    intro h22
    set a₁ := dec5 p u₁; set a₂ := dec5 p u₂
    set b₁ := dec4 p v₁; set b₂ := dec4 p v₂
    have ha_ne : a₁.1 ≠ a₂.1 := by
      intro hx
      apply hu
      rw [← enc5_dec5 p hp_pos u₁, ← enc5_dec5 p hp_pos u₂]
      congr 1
      have hx1 : a₁.1.1 = a₂.1.1 := congrArg Prod.fst hx
      have hx2 : a₁.1.2 = a₂.1.2 := congrArg Prod.snd hx
      have hy1 : a₁.2.1.1 = a₂.2.1.1 := add_right_cancel (by rw [h11.1, h21.1, hx1])
      have hy2 : a₁.2.1.2 = a₂.2.1.2 := add_right_cancel (by rw [h11.2.1, h21.2.1, hx2])
      have hz : a₁.2.2 = a₂.2.2 := add_right_cancel (by rw [h11.2.2, h21.2.2, hx1, hx2])
      exact Prod.ext hx (Prod.ext (Prod.ext hy1 hy2) hz)
    have hb_ne : b₁.1 ≠ b₂.1 := by
      intro hbu
      apply hv
      rw [← enc4_dec4 p hp_pos v₁, ← enc4_dec4 p hp_pos v₂]
      congr 1
      have hv1 : b₁.2.1.1 = b₂.2.1.1 := add_left_cancel (by rw [h11.1, h12.1, hbu])
      have hv2 : b₁.2.1.2 = b₂.2.1.2 := add_left_cancel (by rw [h11.2.1, h12.2.1, hbu])
      have hw : b₁.2.2 = b₂.2.2 := add_left_cancel (by rw [h11.2.2, h12.2.2, hv1, hv2])
      exact Prod.ext hbu (Prod.ext (Prod.ext hv1 hv2) hw)
    have hp1 : (b₁.1 - b₂.1) * (a₁.1.1 - a₂.1.1) = 0 := by
      have s1 : b₁.2.1.1 - b₂.2.1.1 = (b₁.1 - b₂.1) * a₁.1.1 := by
        calc b₁.2.1.1 - b₂.2.1.1 = (a₁.2.1.1 + b₁.2.1.1) - (a₁.2.1.1 + b₂.2.1.1) := by ring
          _ = b₁.1 * a₁.1.1 - b₂.1 * a₁.1.1 := by rw [h11.1, h12.1]
          _ = (b₁.1 - b₂.1) * a₁.1.1 := by ring
      have s2 : b₁.2.1.1 - b₂.2.1.1 = (b₁.1 - b₂.1) * a₂.1.1 := by
        calc b₁.2.1.1 - b₂.2.1.1 = (a₂.2.1.1 + b₁.2.1.1) - (a₂.2.1.1 + b₂.2.1.1) := by ring
          _ = b₁.1 * a₂.1.1 - b₂.1 * a₂.1.1 := by rw [h21.1, h22.1]
          _ = (b₁.1 - b₂.1) * a₂.1.1 := by ring
      calc (b₁.1 - b₂.1) * (a₁.1.1 - a₂.1.1)
          = (b₁.1 - b₂.1) * a₁.1.1 - (b₁.1 - b₂.1) * a₂.1.1 := by ring
        _ = (b₁.2.1.1 - b₂.2.1.1) - (b₁.2.1.1 - b₂.2.1.1) := by rw [← s1, ← s2]
        _ = 0 := sub_self _
    have hp2 : (b₁.1 - b₂.1) * (a₁.1.2 - a₂.1.2) = 0 := by
      have s1 : b₁.2.1.2 - b₂.2.1.2 = (b₁.1 - b₂.1) * a₁.1.2 := by
        calc b₁.2.1.2 - b₂.2.1.2 = (a₁.2.1.2 + b₁.2.1.2) - (a₁.2.1.2 + b₂.2.1.2) := by ring
          _ = b₁.1 * a₁.1.2 - b₂.1 * a₁.1.2 := by rw [h11.2.1, h12.2.1]
          _ = (b₁.1 - b₂.1) * a₁.1.2 := by ring
      have s2 : b₁.2.1.2 - b₂.2.1.2 = (b₁.1 - b₂.1) * a₂.1.2 := by
        calc b₁.2.1.2 - b₂.2.1.2 = (a₂.2.1.2 + b₁.2.1.2) - (a₂.2.1.2 + b₂.2.1.2) := by ring
          _ = b₁.1 * a₂.1.2 - b₂.1 * a₂.1.2 := by rw [h21.2.1, h22.2.1]
          _ = (b₁.1 - b₂.1) * a₂.1.2 := by ring
      calc (b₁.1 - b₂.1) * (a₁.1.2 - a₂.1.2)
          = (b₁.1 - b₂.1) * a₁.1.2 - (b₁.1 - b₂.1) * a₂.1.2 := by ring
        _ = (b₁.2.1.2 - b₂.2.1.2) - (b₁.2.1.2 - b₂.2.1.2) := by rw [← s1, ← s2]
        _ = 0 := sub_self _
    have hbu0 : b₁.1 - b₂.1 ≠ 0 := sub_ne_zero.2 hb_ne
    have hx1 : a₁.1.1 = a₂.1.1 := sub_eq_zero.1 ((zmod_mul_eq_zero hp hp1).resolve_left hbu0)
    have hx2 : a₁.1.2 = a₂.1.2 := sub_eq_zero.1 ((zmod_mul_eq_zero hp hp2).resolve_left hbu0)
    exact ha_ne (Prod.ext hx1 hx2)
  · -- C6Free
    intro u₁ u₂ u₃ v₁ v₂ v₃ hu12 hu23 hu31 hv12 hv23 hv31 h11 h21 h22 h32 h33
    simp only [hermGraph, decide_eq_true_eq, decide_eq_false_iff_not] at h11 h21 h22 h32 h33 ⊢
    intro h13
    set a₁ := dec5 p u₁; set a₂ := dec5 p u₂; set a₃ := dec5 p u₃
    set b₁ := dec4 p v₁; set b₂ := dec4 p v₂; set b₃ := dec4 p v₃
    have ha12 : a₁.1 ≠ a₂.1 := by
      intro hx
      apply hu12
      rw [← enc5_dec5 p hp_pos u₁, ← enc5_dec5 p hp_pos u₂]
      congr 1
      have hx1 : a₁.1.1 = a₂.1.1 := congrArg Prod.fst hx
      have hx2 : a₁.1.2 = a₂.1.2 := congrArg Prod.snd hx
      have hy1 : a₁.2.1.1 = a₂.2.1.1 := add_right_cancel (by rw [h11.1, h21.1, hx1])
      have hy2 : a₁.2.1.2 = a₂.2.1.2 := add_right_cancel (by rw [h11.2.1, h21.2.1, hx2])
      have hz : a₁.2.2 = a₂.2.2 := add_right_cancel (by rw [h11.2.2, h21.2.2, hx1, hx2])
      exact Prod.ext hx (Prod.ext (Prod.ext hy1 hy2) hz)
    have hb12 : b₁.1 ≠ b₂.1 := by
      intro hbu
      apply hv12
      rw [← enc4_dec4 p hp_pos v₁, ← enc4_dec4 p hp_pos v₂]
      congr 1
      have hv1 : b₁.2.1.1 = b₂.2.1.1 := add_left_cancel (by rw [h21.1, h22.1, hbu])
      have hv2 : b₁.2.1.2 = b₂.2.1.2 := add_left_cancel (by rw [h21.2.1, h22.2.1, hbu])
      have hw : b₁.2.2 = b₂.2.2 := add_left_cancel (by rw [h21.2.2, h22.2.2, hv1, hv2])
      exact Prod.ext hbu (Prod.ext (Prod.ext hv1 hv2) hw)
    have hb13 : b₁.1 ≠ b₃.1 := by
      intro hbu
      apply hv31
      rw [← enc4_dec4 p hp_pos v₃, ← enc4_dec4 p hp_pos v₁]
      congr 1
      have hv1 : b₃.2.1.1 = b₁.2.1.1 := add_left_cancel (by rw [h13.1, h11.1, hbu])
      have hv2 : b₃.2.1.2 = b₁.2.1.2 := add_left_cancel (by rw [h13.2.1, h11.2.1, hbu])
      have hw : b₃.2.2 = b₁.2.2 := add_left_cancel (by rw [h13.2.2, h11.2.2, hv1, hv2])
      exact Prod.ext hbu.symm (Prod.ext (Prod.ext hv1 hv2) hw)
    -- Telescoping the two linear equations in V = (ZMod p)^2
    have htel_x1 : (b₁.1 - b₃.1) * (a₁.1.1 - a₂.1.1) + (b₂.1 - b₃.1) * (a₂.1.1 - a₃.1.1) = 0 := by
      calc (b₁.1 - b₃.1) * (a₁.1.1 - a₂.1.1) + (b₂.1 - b₃.1) * (a₂.1.1 - a₃.1.1)
          = (b₁.1 * a₁.1.1 - b₁.1 * a₂.1.1) + (b₂.1 * a₂.1.1 - b₂.1 * a₃.1.1) +
            (b₃.1 * a₃.1.1 - b₃.1 * a₁.1.1) := by ring
        _ = ((a₁.2.1.1 + b₁.2.1.1) - (a₂.2.1.1 + b₁.2.1.1)) +
            ((a₂.2.1.1 + b₂.2.1.1) - (a₃.2.1.1 + b₂.2.1.1)) +
            ((a₃.2.1.1 + b₃.2.1.1) - (a₁.2.1.1 + b₃.2.1.1)) := by
            rw [← h11.1, ← h21.1, ← h22.1, ← h32.1, ← h33.1, ← h13.1]
        _ = 0 := by ring
    have htel_x2 : (b₁.1 - b₃.1) * (a₁.1.2 - a₂.1.2) + (b₂.1 - b₃.1) * (a₂.1.2 - a₃.1.2) = 0 := by
      calc (b₁.1 - b₃.1) * (a₁.1.2 - a₂.1.2) + (b₂.1 - b₃.1) * (a₂.1.2 - a₃.1.2)
          = (b₁.1 * a₁.1.2 - b₁.1 * a₂.1.2) + (b₂.1 * a₂.1.2 - b₂.1 * a₃.1.2) +
            (b₃.1 * a₃.1.2 - b₃.1 * a₁.1.2) := by ring
        _ = ((a₁.2.1.2 + b₁.2.1.2) - (a₂.2.1.2 + b₁.2.1.2)) +
            ((a₂.2.1.2 + b₂.2.1.2) - (a₃.2.1.2 + b₂.2.1.2)) +
            ((a₃.2.1.2 + b₃.2.1.2) - (a₁.2.1.2 + b₃.2.1.2)) := by
            rw [← h11.2.1, ← h21.2.1, ← h22.2.1, ← h32.2.1, ← h33.2.1, ← h13.2.1]
        _ = 0 := by ring
    -- Telescoping the Hermitian inner-product equation
    have htel_z : (a₁.1.1 - a₂.1.1) * (b₁.2.1.1 - b₃.2.1.1) +
        (a₁.1.2 - a₂.1.2) * (b₁.2.1.2 - b₃.2.1.2) +
        (a₂.1.1 - a₃.1.1) * (b₂.2.1.1 - b₃.2.1.1) +
        (a₂.1.2 - a₃.1.2) * (b₂.2.1.2 - b₃.2.1.2) = 0 := by
      calc (a₁.1.1 - a₂.1.1) * (b₁.2.1.1 - b₃.2.1.1) +
            (a₁.1.2 - a₂.1.2) * (b₁.2.1.2 - b₃.2.1.2) +
            (a₂.1.1 - a₃.1.1) * (b₂.2.1.1 - b₃.2.1.1) +
            (a₂.1.2 - a₃.1.2) * (b₂.2.1.2 - b₃.2.1.2)
          = ((a₁.1.1 * b₁.2.1.1 + a₁.1.2 * b₁.2.1.2) - (a₂.1.1 * b₁.2.1.1 + a₂.1.2 * b₁.2.1.2)) +
            ((a₂.1.1 * b₂.2.1.1 + a₂.1.2 * b₂.2.1.2) - (a₃.1.1 * b₂.2.1.1 + a₃.1.2 * b₂.2.1.2)) +
            ((a₃.1.1 * b₃.2.1.1 + a₃.1.2 * b₃.2.1.2) - (a₁.1.1 * b₃.2.1.1 + a₁.1.2 * b₃.2.1.2)) := by ring
        _ = ((a₁.2.2 + b₁.2.2) - (a₂.2.2 + b₁.2.2)) +
            ((a₂.2.2 + b₂.2.2) - (a₃.2.2 + b₂.2.2)) +
            ((a₃.2.2 + b₃.2.2) - (a₁.2.2 + b₃.2.2)) := by
            rw [← h11.2.2, ← h21.2.2, ← h22.2.2, ← h32.2.2, ← h33.2.2, ← h13.2.2]
        _ = 0 := by ring
    -- Express v₁ - v₃ and v₂ - v₃
    have hv13_1 : b₁.2.1.1 - b₃.2.1.1 = (b₁.1 - b₃.1) * a₁.1.1 := by
      calc b₁.2.1.1 - b₃.2.1.1 = (a₁.2.1.1 + b₁.2.1.1) - (a₁.2.1.1 + b₃.2.1.1) := by ring
        _ = b₁.1 * a₁.1.1 - b₃.1 * a₁.1.1 := by rw [h11.1, h13.1]
        _ = (b₁.1 - b₃.1) * a₁.1.1 := by ring
    have hv13_2 : b₁.2.1.2 - b₃.2.1.2 = (b₁.1 - b₃.1) * a₁.1.2 := by
      calc b₁.2.1.2 - b₃.2.1.2 = (a₁.2.1.2 + b₁.2.1.2) - (a₁.2.1.2 + b₃.2.1.2) := by ring
        _ = b₁.1 * a₁.1.2 - b₃.1 * a₁.1.2 := by rw [h11.2.1, h13.2.1]
        _ = (b₁.1 - b₃.1) * a₁.1.2 := by ring
    have hv23_1 : b₂.2.1.1 - b₃.2.1.1 = (b₂.1 - b₃.1) * a₃.1.1 := by
      calc b₂.2.1.1 - b₃.2.1.1 = (a₃.2.1.1 + b₂.2.1.1) - (a₃.2.1.1 + b₃.2.1.1) := by ring
        _ = b₂.1 * a₃.1.1 - b₃.1 * a₃.1.1 := by rw [h32.1, h33.1]
        _ = (b₂.1 - b₃.1) * a₃.1.1 := by ring
    have hv23_2 : b₂.2.1.2 - b₃.2.1.2 = (b₂.1 - b₃.1) * a₃.1.2 := by
      calc b₂.2.1.2 - b₃.2.1.2 = (a₃.2.1.2 + b₂.2.1.2) - (a₃.2.1.2 + b₃.2.1.2) := by ring
        _ = b₂.1 * a₃.1.2 - b₃.1 * a₃.1.2 := by rw [h32.2.1, h33.2.1]
        _ = (b₂.1 - b₃.1) * a₃.1.2 := by ring
    rw [hv13_1, hv13_2, hv23_1, hv23_2] at htel_z
    -- Eliminate a₃ using htel_x1, htel_x2 to get (b₁-b₃)*(b₁-b₂)*||a₁ - a₂||^2 = 0
    have hdot : (b₁.1 - b₃.1) * ((a₁.1.1 - a₂.1.1) * (a₁.1.1 - a₃.1.1) +
        (a₁.1.2 - a₂.1.2) * (a₁.1.2 - a₃.1.2)) = 0 := by
      calc (b₁.1 - b₃.1) * ((a₁.1.1 - a₂.1.1) * (a₁.1.1 - a₃.1.1) +
              (a₁.1.2 - a₂.1.2) * (a₁.1.2 - a₃.1.2))
          = ((a₁.1.1 - a₂.1.1) * ((b₁.1 - b₃.1) * a₁.1.1) +
              (a₁.1.2 - a₂.1.2) * ((b₁.1 - b₃.1) * a₁.1.2) +
              (a₂.1.1 - a₃.1.1) * ((b₂.1 - b₃.1) * a₃.1.1) +
              (a₂.1.2 - a₃.1.2) * ((b₂.1 - b₃.1) * a₃.1.2)) -
            a₃.1.1 * ((b₁.1 - b₃.1) * (a₁.1.1 - a₂.1.1) + (b₂.1 - b₃.1) * (a₂.1.1 - a₃.1.1)) -
            a₃.1.2 * ((b₁.1 - b₃.1) * (a₁.1.2 - a₂.1.2) + (b₂.1 - b₃.1) * (a₂.1.2 - a₃.1.2)) := by ring
        _ = 0 - a₃.1.1 * 0 - a₃.1.2 * 0 := by rw [htel_z, htel_x1, htel_x2]
        _ = 0 := by ring
    have hdot0 : (a₁.1.1 - a₂.1.1) * (a₁.1.1 - a₃.1.1) +
        (a₁.1.2 - a₂.1.2) * (a₁.1.2 - a₃.1.2) = 0 :=
      (zmod_mul_eq_zero hp hdot).resolve_left (sub_ne_zero.2 hb13)
    have hprop1 : (b₂.1 - b₃.1) * (a₁.1.1 - a₃.1.1) = -(b₁.1 - b₂.1) * (a₁.1.1 - a₂.1.1) := by
      have h : (b₁.1 - b₂.1) * (a₁.1.1 - a₂.1.1) + (b₂.1 - b₃.1) * (a₁.1.1 - a₃.1.1) = 0 := by
        calc (b₁.1 - b₂.1) * (a₁.1.1 - a₂.1.1) + (b₂.1 - b₃.1) * (a₁.1.1 - a₃.1.1)
            = (b₁.1 - b₃.1) * (a₁.1.1 - a₂.1.1) + (b₂.1 - b₃.1) * (a₂.1.1 - a₃.1.1) := by ring
          _ = 0 := htel_x1
      calc (b₂.1 - b₃.1) * (a₁.1.1 - a₃.1.1)
          = -((b₁.1 - b₂.1) * (a₁.1.1 - a₂.1.1)) := eq_neg_of_add_eq_zero_right h
        _ = -(b₁.1 - b₂.1) * (a₁.1.1 - a₂.1.1) := by ring
    have hprop2 : (b₂.1 - b₃.1) * (a₁.1.2 - a₃.1.2) = -(b₁.1 - b₂.1) * (a₁.1.2 - a₂.1.2) := by
      have h : (b₁.1 - b₂.1) * (a₁.1.2 - a₂.1.2) + (b₂.1 - b₃.1) * (a₁.1.2 - a₃.1.2) = 0 := by
        calc (b₁.1 - b₂.1) * (a₁.1.2 - a₂.1.2) + (b₂.1 - b₃.1) * (a₁.1.2 - a₃.1.2)
            = (b₁.1 - b₃.1) * (a₁.1.2 - a₂.1.2) + (b₂.1 - b₃.1) * (a₂.1.2 - a₃.1.2) := by ring
          _ = 0 := htel_x2
      calc (b₂.1 - b₃.1) * (a₁.1.2 - a₃.1.2)
          = -((b₁.1 - b₂.1) * (a₁.1.2 - a₂.1.2)) := eq_neg_of_add_eq_zero_right h
        _ = -(b₁.1 - b₂.1) * (a₁.1.2 - a₂.1.2) := by ring
    have hsq_mul : (b₁.1 - b₂.1) * ((a₁.1.1 - a₂.1.1) * (a₁.1.1 - a₂.1.1) +
        (a₁.1.2 - a₂.1.2) * (a₁.1.2 - a₂.1.2)) = 0 := by
      have hm := congrArg (fun t => (b₂.1 - b₃.1) * t) hdot0
      simp only [mul_zero] at hm
      have hrewrite : (b₂.1 - b₃.1) * ((a₁.1.1 - a₂.1.1) * (a₁.1.1 - a₃.1.1) +
            (a₁.1.2 - a₂.1.2) * (a₁.1.2 - a₃.1.2)) =
          -((b₁.1 - b₂.1) * ((a₁.1.1 - a₂.1.1) * (a₁.1.1 - a₂.1.1) +
            (a₁.1.2 - a₂.1.2) * (a₁.1.2 - a₂.1.2))) := by
        calc (b₂.1 - b₃.1) * ((a₁.1.1 - a₂.1.1) * (a₁.1.1 - a₃.1.1) +
                (a₁.1.2 - a₂.1.2) * (a₁.1.2 - a₃.1.2))
            = (a₁.1.1 - a₂.1.1) * ((b₂.1 - b₃.1) * (a₁.1.1 - a₃.1.1)) +
              (a₁.1.2 - a₂.1.2) * ((b₂.1 - b₃.1) * (a₁.1.2 - a₃.1.2)) := by ring
          _ = (a₁.1.1 - a₂.1.1) * (-(b₁.1 - b₂.1) * (a₁.1.1 - a₂.1.1)) +
              (a₁.1.2 - a₂.1.2) * (-(b₁.1 - b₂.1) * (a₁.1.2 - a₂.1.2)) := by rw [hprop1, hprop2]
          _ = -((b₁.1 - b₂.1) * ((a₁.1.1 - a₂.1.1) * (a₁.1.1 - a₂.1.1) +
              (a₁.1.2 - a₂.1.2) * (a₁.1.2 - a₂.1.2))) := by ring
      rw [hrewrite] at hm
      exact neg_eq_zero.1 hm
    have hsq0 : (a₁.1.1 - a₂.1.1) * (a₁.1.1 - a₂.1.1) +
        (a₁.1.2 - a₂.1.2) * (a₁.1.2 - a₂.1.2) = 0 :=
      (zmod_mul_eq_zero hp hsq_mul).resolve_left (sub_ne_zero.2 hb12)
    rcases zmod_sum_sq_eq_zero hp hmod hsq0 with ⟨hx1z, hx2z⟩
    exact ha12 (Prod.ext (sub_eq_zero.1 hx1z) (sub_eq_zero.1 hx2z))
  · -- Edge count = p^6
    unfold BipartiteGraph.edgeCount BipartiteGraph.edges
    let f : Fin (p ^ 5) × ZMod p → Fin (p ^ 5) × Fin (p ^ 4) := fun ⟨u, b1⟩ =>
      let a := dec5 p u
      let v1 := b1 * a.1.1 - a.2.1.1
      let v2 := b1 * a.1.2 - a.2.1.2
      let w := a.1.1 * v1 + a.1.2 * v2 - a.2.2
      (u, enc4 p hp_pos (b1, (v1, v2), w))
    have hbij : Finset.univ.filter (fun e : Fin (p ^ 5) × Fin (p ^ 4) => (hermGraph p).adj e.1 e.2) =
        Finset.univ.image f := by
      ext ⟨u, v⟩
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_image, hermGraph,
        decide_eq_true_eq]
      constructor
      · rintro ⟨h1, h2, h3⟩
        refine ⟨(u, (dec4 p v).1), ?_⟩
        dsimp [f]
        refine Prod.ext rfl ?_
        have hv1 : (dec4 p v).1 * (dec5 p u).1.1 - (dec5 p u).2.1.1 = (dec4 p v).2.1.1 := by
          rw [← h1]; ring
        have hv2 : (dec4 p v).1 * (dec5 p u).1.2 - (dec5 p u).2.1.2 = (dec4 p v).2.1.2 := by
          rw [← h2]; ring
        have hw : (dec5 p u).1.1 * ((dec4 p v).1 * (dec5 p u).1.1 - (dec5 p u).2.1.1) +
            (dec5 p u).1.2 * ((dec4 p v).1 * (dec5 p u).1.2 - (dec5 p u).2.1.2) - (dec5 p u).2.2 =
            (dec4 p v).2.2 := by
          rw [hv1, hv2, ← h3]; ring
        have hquad : ((dec4 p v).1,
            ((dec4 p v).1 * (dec5 p u).1.1 - (dec5 p u).2.1.1,
             (dec4 p v).1 * (dec5 p u).1.2 - (dec5 p u).2.1.2),
            (dec5 p u).1.1 * ((dec4 p v).1 * (dec5 p u).1.1 - (dec5 p u).2.1.1) +
            (dec5 p u).1.2 * ((dec4 p v).1 * (dec5 p u).1.2 - (dec5 p u).2.1.2) - (dec5 p u).2.2) = dec4 p v :=
          Prod.ext rfl (Prod.ext (Prod.ext hv1 hv2) hw)
        rw [hquad, enc4_dec4 p hp_pos v]
      · rintro ⟨⟨u', b1⟩, h⟩
        rcases Prod.mk.inj h with ⟨rfl, rfl⟩
        simp only [dec4_enc4]
        refine ⟨by ring, by ring, by ring⟩
    have hinj : Function.Injective f := by
      intro ⟨u₁, b₁⟩ ⟨u₂, b₂⟩ h
      rcases Prod.mk.inj h with ⟨rfl, hv⟩
      have hdec := congrArg (dec4 p) hv
      simp only [dec4_enc4] at hdec
      exact Prod.ext rfl (Prod.mk.inj hdec).1
    rw [hbij, Finset.card_image_of_injective _ hinj, Finset.card_univ, Fintype.card_prod,
      Fintype.card_fin, ZMod.card]
    ring

/-! ### Part 4: Necessity of C6-Freeness (Affine Incidence Graph W_2(p)) -/

private def wenger2 (p : ℕ) : BipartiteGraph (p ^ 2) (p ^ 2) where
  adj u v :=
    let a := dec2 p u
    let b := dec2 p v
    decide (a.2 + b.2 = a.1 * b.1)

private theorem part4_c4_free_exceeds_moore (p : ℕ) (hp : Nat.Prime p) (h129 : 129 ≤ p) :
    ∃ G : BipartiteGraph (p ^ 2) (p ^ 2),
      C4Free G ∧ G.edgeCount = p ^ 3 ∧
      8 * p ^ 2 + 8 * p ^ 2 < G.edgeCount ∧
      128 * (p ^ 2 * p ^ 2) ^ 2 < G.edgeCount ^ 3 := by
  have hp_pos : 0 < p := hp.pos
  have : NeZero p := ⟨hp.ne_zero⟩
  have hedge : (wenger2 p).edgeCount = p ^ 3 := by
    unfold BipartiteGraph.edgeCount BipartiteGraph.edges
    let f : Fin (p ^ 2) × ZMod p → Fin (p ^ 2) × Fin (p ^ 2) := fun ⟨u, b1⟩ =>
      let a := dec2 p u
      (u, enc2 p hp_pos (b1, a.1 * b1 - a.2))
    have hbij : Finset.univ.filter (fun e : Fin (p ^ 2) × Fin (p ^ 2) => (wenger2 p).adj e.1 e.2) =
        Finset.univ.image f := by
      ext ⟨u, v⟩
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_image, wenger2,
        decide_eq_true_eq]
      constructor
      · intro h1
        refine ⟨(u, (dec2 p v).1), ?_⟩
        dsimp [f]
        refine Prod.ext rfl ?_
        have hb2 : (dec2 p u).1 * (dec2 p v).1 - (dec2 p u).2 = (dec2 p v).2 := by
          rw [← h1]; ring
        have hpair : ((dec2 p v).1, (dec2 p u).1 * (dec2 p v).1 - (dec2 p u).2) = dec2 p v :=
          Prod.ext rfl hb2
        rw [hpair, enc2_dec2 p hp_pos v]
      · rintro ⟨⟨u', b1⟩, h⟩
        rcases Prod.mk.inj h with ⟨rfl, rfl⟩
        simp only [dec2_enc2]
        ring
    have hinj : Function.Injective f := by
      intro ⟨u₁, b₁⟩ ⟨u₂, b₂⟩ h
      rcases Prod.mk.inj h with ⟨rfl, hv⟩
      have hdec := congrArg (dec2 p) hv
      simp only [dec2_enc2] at hdec
      exact Prod.ext rfl (Prod.mk.inj hdec).1
    rw [hbij, Finset.card_image_of_injective _ hinj, Finset.card_univ, Fintype.card_prod,
      Fintype.card_fin, ZMod.card]
    ring
  refine ⟨wenger2 p, ?_, hedge, ?_, ?_⟩
  · -- C4Free
    intro u₁ u₂ v₁ v₂ hu hv h11 h12 h21
    simp only [wenger2, decide_eq_true_eq, decide_eq_false_iff_not] at h11 h12 h21 ⊢
    intro h22
    set a₁ := dec2 p u₁; set a₂ := dec2 p u₂
    set b₁ := dec2 p v₁; set b₂ := dec2 p v₂
    have ha_ne : a₁.1 ≠ a₂.1 := by
      intro hx
      apply hu
      rw [← enc2_dec2 p hp_pos u₁, ← enc2_dec2 p hp_pos u₂]
      congr 1
      exact Prod.ext hx (add_right_cancel (by rw [h11, h21, hx]))
    have hb_ne : b₁.1 ≠ b₂.1 := by
      intro hbu
      apply hv
      rw [← enc2_dec2 p hp_pos v₁, ← enc2_dec2 p hp_pos v₂]
      congr 1
      exact Prod.ext hbu (add_left_cancel (by rw [h11, h12, hbu]))
    have hprod : (a₁.1 - a₂.1) * (b₁.1 - b₂.1) = 0 := by
      have h1 : b₁.2 - b₂.2 = a₁.1 * (b₁.1 - b₂.1) := by
        calc b₁.2 - b₂.2 = (a₁.2 + b₁.2) - (a₁.2 + b₂.2) := by ring
          _ = a₁.1 * b₁.1 - a₁.1 * b₂.1 := by rw [h11, h12]
          _ = a₁.1 * (b₁.1 - b₂.1) := by ring
      have h2 : b₁.2 - b₂.2 = a₂.1 * (b₁.1 - b₂.1) := by
        calc b₁.2 - b₂.2 = (a₂.2 + b₁.2) - (a₂.2 + b₂.2) := by ring
          _ = a₂.1 * b₁.1 - a₂.1 * b₂.1 := by rw [h21, h22]
          _ = a₂.1 * (b₁.1 - b₂.1) := by ring
      calc (a₁.1 - a₂.1) * (b₁.1 - b₂.1)
          = a₁.1 * (b₁.1 - b₂.1) - a₂.1 * (b₁.1 - b₂.1) := by ring
        _ = (b₁.2 - b₂.2) - (b₁.2 - b₂.2) := by rw [← h1, ← h2]
        _ = 0 := sub_self _
    rcases zmod_mul_eq_zero hp hprod with hx0 | hu0
    · exact ha_ne (sub_eq_zero.1 hx0)
    · exact hb_ne (sub_eq_zero.1 hu0)
  · rw [hedge]
    have hp2 : 0 < p ^ 2 := Nat.pow_pos hp_pos
    calc 8 * p ^ 2 + 8 * p ^ 2 = 16 * p ^ 2 := by ring
      _ < p * p ^ 2 := Nat.mul_lt_mul_of_pos_right (by omega) hp2
      _ = p ^ 3 := by ring
  · rw [hedge]
    have hp8 : 0 < p ^ 8 := Nat.pow_pos hp_pos
    calc 128 * (p ^ 2 * p ^ 2) ^ 2 = 128 * p ^ 8 := by ring
      _ < p * p ^ 8 := Nat.mul_lt_mul_of_pos_right (by omega) hp8
      _ = (p ^ 3) ^ 3 := by ring

private theorem main_proved : type_of% @OMA.S_mo_340219.main :=
  ⟨fun _ _ G hg => ⟨three_path_bound G hg, moore_upper_bound G hg⟩,
   part2_linear_tight,
   part3a_balanced_tight,
   part3b_unbalanced_tight,
   part4_c4_free_exceeds_moore⟩

end OMA.P_mo_340219

theorem OMA.solution : type_of% @OMA.S_mo_340219.main := OMA.P_mo_340219.main_proved
