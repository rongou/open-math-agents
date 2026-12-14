import OMAReductions.R_arxiv_2107_05744_R3

open Finset
open OMA.S_arxiv_2107_05744
open scoped BigOperators

namespace OMA.R_arxiv_2107_05744_R3_H1_R1

/-!
# Pigeonhole direction bound, fiber-convolution inequality, and small-prime closure

For every prime `q ≥ 5` and every size-`q` Sidon set `S ⊆ (ZMod q)²`, double counting
ordered pairs across the `q + 1` projective directions shows that some nonzero linear
projection `π(x, y) = a x + b y` has at most `q - 3` ordered collisions (equivalently,
at most `(q - 3) / 2` unordered collisions). This immediately settles `q = 5`.

For any nonzero shift `u ∈ ZMod q`, the Sidon property forces the fiber-count convolution
inequality `∑ x, n(x) * n(x - u) ≤ q`, with equality implying that the vertical differences
at horizontal shift `u` exhaust `ZMod q` and hence satisfy a homogeneous first-moment
equation. For `q = 7`, this eliminates `4` ordered collisions (`2` unordered collisions),
completing the proof for `q = 7` and reducing `R3.H1` to ruling out intermediate collision
counts (`4` or `6 ≤ c ≤ q - 3`) for primes `q ≥ 11`.
-/

/-- Two-collision exclusion for primes `q ≥ 11`: no nonzero scalar projection of a size-`q`
Sidon set in `(ZMod q)²` has exactly `4` ordered collisions (`2` unordered collisions). -/
def H1 : Prop :=
  ∀ (q : ℕ) [Fact q.Prime], 11 ≤ q →
    ∀ S : Finset (GroupPoints q), S.card = q → IsSidon S →
      ∀ a b : ZMod q, (a ≠ 0 ∨ b ≠ 0) →
        (S.offDiag.filter fun p => a * p.1.1 + b * p.1.2 = a * p.2.1 + b * p.2.2).card ≠ 4

/-- Intermediate-collision exclusion for primes `q ≥ 11`: no nonzero scalar projection of a
size-`q` Sidon set in `(ZMod q)²` has between `6` and `q - 3` ordered collisions inclusive. -/
def H2 : Prop :=
  ∀ (q : ℕ) [Fact q.Prime], 11 ≤ q →
    ∀ S : Finset (GroupPoints q), S.card = q → IsSidon S →
      ∀ a b : ZMod q, (a ≠ 0 ∨ b ≠ 0) →
        ¬ (6 ≤ (S.offDiag.filter fun p => a * p.1.1 + b * p.1.2 = a * p.2.1 + b * p.2.2).card ∧
          (S.offDiag.filter fun p => a * p.1.1 + b * p.1.2 = a * p.2.1 + b * p.2.2).card ≤ q - 3)

section GeneralBounds

variable {q : ℕ} [Fact q.Prime]

private def collSet (S : Finset (GroupPoints q)) (π : GroupPoints q → ZMod q) :
    Finset (GroupPoints q × GroupPoints q) :=
  S.offDiag.filter fun p => π p.1 = π p.2

private def fiber (S : Finset (GroupPoints q)) (π : GroupPoints q → ZMod q) (u : ZMod q) :
    Finset (GroupPoints q) :=
  S.filter fun z => π z = u

private theorem sum_fiber_card (S : Finset (GroupPoints q)) (π : GroupPoints q → ZMod q) :
    ∑ u : ZMod q, (fiber S π u).card = S.card := by
  classical
  have hpart : S = Finset.univ.biUnion fun u : ZMod q => fiber S π u := by
    ext z
    simp [fiber]
  have hdisj : Set.PairwiseDisjoint (Finset.univ : Finset (ZMod q)) (fun u => fiber S π u) := by
    intro u _ v _ huv
    simp only [Function.onFun, Finset.disjoint_left]
    intro z hz1 hz2
    exact huv ((Finset.mem_filter.mp hz1).2.symm.trans (Finset.mem_filter.mp hz2).2)
  conv_rhs => rw [hpart, Finset.card_biUnion hdisj]

private theorem card_collSet_eq_sum_fiber (S : Finset (GroupPoints q))
    (π : GroupPoints q → ZMod q) :
    (collSet S π).card = ∑ u : ZMod q, (fiber S π u).card * ((fiber S π u).card - 1) := by
  classical
  have hpart : collSet S π = Finset.univ.biUnion fun u : ZMod q => (fiber S π u).offDiag := by
    ext ⟨x, y⟩
    simp only [collSet, fiber, Finset.mem_filter, Finset.mem_offDiag, Finset.mem_biUnion,
      Finset.mem_univ, true_and]
    constructor
    · rintro ⟨⟨hx, hy, hne⟩, hπ⟩
      exact ⟨π x, ⟨hx, rfl⟩, ⟨hy, hπ.symm⟩, hne⟩
    · rintro ⟨u, ⟨hx, hux⟩, ⟨hy, huy⟩, hne⟩
      exact ⟨⟨hx, hy, hne⟩, hux.trans huy.symm⟩
  have hdisj : Set.PairwiseDisjoint (Finset.univ : Finset (ZMod q))
      (fun u => (fiber S π u).offDiag) := by
    intro u _ v _ huv
    simp only [Function.onFun, Finset.disjoint_left]
    intro p hp1 hp2
    have h1 : π p.1 = u := (Finset.mem_filter.mp (Finset.mem_offDiag.mp hp1).1).2
    have h2 : π p.1 = v := (Finset.mem_filter.mp (Finset.mem_offDiag.mp hp2).1).2
    exact huv (h1.symm.trans h2)
  rw [hpart, Finset.card_biUnion hdisj]
  refine Finset.sum_congr rfl fun u _ => ?_
  rw [Finset.offDiag_card, Nat.mul_sub_left_distrib, mul_one]

private theorem even_card_collSet (S : Finset (GroupPoints q))
    (π : GroupPoints q → ZMod q) : Even (collSet S π).card := by
  rw [card_collSet_eq_sum_fiber]
  refine Finset.even_sum _ fun u _ => ?_
  exact Nat.even_mul_pred_self (fiber S π u).card

omit [Fact q.Prime] in
private theorem atMostOne_of_card_collSet_le_two (S : Finset (GroupPoints q))
    (π : GroupPoints q → ZMod q) (hle : (collSet S π).card ≤ 2) :
    ∀ x ∈ S, ∀ y ∈ S, x ≠ y → π x = π y →
      ∀ z ∈ S, ∀ w ∈ S, z ≠ w → π z = π w →
        (x = z ∧ y = w) ∨ (x = w ∧ y = z) := by
  intro x hx y hy hxy hπxy z hz w hw hzw hπzw
  have hpair_ne : (x, y) ≠ (y, x) := fun h => hxy (congrArg Prod.fst h)
  have hsub : ({(x, y), (y, x)} : Finset (GroupPoints q × GroupPoints q)) ⊆ collSet S π := by
    intro p hp
    simp only [Finset.mem_insert, Finset.mem_singleton] at hp
    rcases hp with rfl | rfl
    · exact Finset.mem_filter.mpr ⟨Finset.mem_offDiag.mpr ⟨hx, hy, hxy⟩, hπxy⟩
    · exact Finset.mem_filter.mpr ⟨Finset.mem_offDiag.mpr ⟨hy, hx, hxy.symm⟩, hπxy.symm⟩
  have heq : ({(x, y), (y, x)} : Finset (GroupPoints q × GroupPoints q)) = collSet S π :=
    Finset.eq_of_subset_of_card_le hsub (by rw [Finset.card_pair hpair_ne]; exact hle)
  have hmem : (z, w) ∈ ({(x, y), (y, x)} : Finset (GroupPoints q × GroupPoints q)) := by
    rw [heq]
    exact Finset.mem_filter.mpr ⟨Finset.mem_offDiag.mpr ⟨hz, hw, hzw⟩, hπzw⟩
  simp only [Finset.mem_insert, Finset.mem_singleton, Prod.mk.injEq] at hmem
  rcases hmem with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
  · exact Or.inl ⟨rfl, rfl⟩
  · exact Or.inr ⟨rfl, rfl⟩

private theorem sum_projective_collSet_card (S : Finset (GroupPoints q)) :
    (collSet S Prod.fst).card +
      ∑ t : ZMod q, (collSet S (fun z => t * z.1 + z.2)).card = S.offDiag.card := by
  classical
  let s0 := collSet S Prod.fst
  let st : ZMod q → Finset (GroupPoints q × GroupPoints q) :=
    fun t => collSet S (fun z => t * z.1 + z.2)
  have hdisj_t : Set.PairwiseDisjoint (Finset.univ : Finset (ZMod q)) st := by
    intro t₁ _ t₂ _ hne
    simp only [Function.onFun, Finset.disjoint_left]
    intro p hp1 hp2
    simp only [st, collSet, Finset.mem_filter, Finset.mem_offDiag] at hp1 hp2
    have hdiff : (t₁ - t₂) * (p.1.1 - p.2.1) = 0 := by
      linear_combination hp1.2 - hp2.2
    have hx : p.1.1 = p.2.1 :=
      sub_eq_zero.mp ((mul_eq_zero.mp hdiff).resolve_left (sub_ne_zero.mpr hne))
    have hy : p.1.2 = p.2.2 := by
      have := hp1.2
      rw [hx] at this
      exact add_left_cancel this
    exact hp1.1.2.2 (Prod.ext hx hy)
  have hdisj0 : Disjoint s0 (Finset.univ.biUnion st) := by
    rw [Finset.disjoint_left]
    intro p hp0 hpt
    simp only [s0, st, collSet, Finset.mem_filter, Finset.mem_offDiag, Finset.mem_biUnion,
      Finset.mem_univ, true_and] at hp0 hpt
    rcases hpt with ⟨t, _, ht⟩
    have hy : p.1.2 = p.2.2 := by
      rw [hp0.2] at ht
      exact add_left_cancel ht
    exact hp0.1.2.2 (Prod.ext hp0.2 hy)
  have hunion : s0 ∪ Finset.univ.biUnion st = S.offDiag := by
    ext p
    simp only [s0, st, collSet, Finset.mem_union, Finset.mem_filter, Finset.mem_offDiag,
      Finset.mem_biUnion, Finset.mem_univ, true_and]
    constructor
    · rintro (⟨hp, _⟩ | ⟨_, hp, _⟩) <;> exact hp
    · intro hp
      by_cases hx : p.1.1 = p.2.1
      · exact Or.inl ⟨hp, hx⟩
      · right
        refine ⟨-(p.1.2 - p.2.2) / (p.1.1 - p.2.1), hp, ?_⟩
        have hne : p.1.1 - p.2.1 ≠ 0 := sub_ne_zero.mpr hx
        have hmul : (-(p.1.2 - p.2.2) / (p.1.1 - p.2.1)) * (p.1.1 - p.2.1) = -(p.1.2 - p.2.2) :=
          div_mul_cancel₀ _ hne
        linear_combination hmul
  rw [← hunion, Finset.card_union_of_disjoint hdisj0, Finset.card_biUnion hdisj_t]

/-- Pigeonhole direction bound: for every prime `q ≥ 5` and size-`q` set `S ⊆ (ZMod q)²`,
there is a nonzero scalar projection with at most `q - 3` ordered collisions. -/
theorem exists_sparse_direction (hq : 5 ≤ q) (S : Finset (GroupPoints q)) (hcard : S.card = q) :
    ∃ a b : ZMod q, (a ≠ 0 ∨ b ≠ 0) ∧
      (collSet S (fun z => a * z.1 + b * z.2)).card ≤ q - 3 := by
  have hsum := sum_projective_collSet_card S
  rw [Finset.offDiag_card, hcard] at hsum
  have hqodd : Odd q := (Fact.out : q.Prime).odd_of_ne_two (by omega)
  have hlt : ∃ a b : ZMod q, (a ≠ 0 ∨ b ≠ 0) ∧
      (collSet S (fun z => a * z.1 + b * z.2)).card < q - 1 := by
    by_contra h
    push Not at h
    have h0 : q - 1 ≤ (collSet S Prod.fst).card := by
      have h10 := h 1 0 (Or.inl one_ne_zero)
      simpa [collSet] using h10
    have ht : ∀ t : ZMod q, q - 1 ≤ (collSet S (fun z => t * z.1 + z.2)).card := by
      intro t
      have ht1 := h t 1 (Or.inr one_ne_zero)
      simpa [collSet] using ht1
    have h2 : q * (q - 1) ≤ ∑ t : ZMod q, (collSet S (fun z => t * z.1 + z.2)).card := by
      calc q * (q - 1) = ∑ _t : ZMod q, (q - 1) := by simp [ZMod.card]
        _ ≤ ∑ t : ZMod q, (collSet S (fun z => t * z.1 + z.2)).card :=
          Finset.sum_le_sum fun t _ => ht t
    have hsum_ge : (q - 1) + q * (q - 1) ≤ q * q - q := by
      rw [← hsum]
      exact Nat.add_le_add h0 h2
    have hmul : q * (q - 1) = q * q - q := by rw [Nat.mul_sub_left_distrib, mul_one]
    rw [hmul] at hsum_ge
    omega
  rcases hlt with ⟨a, b, hab, hlt⟩
  refine ⟨a, b, hab, ?_⟩
  have hev : Even (collSet S (fun z => a * z.1 + b * z.2)).card := even_card_collSet S _
  rcases hev with ⟨k, hk⟩
  rcases hqodd with ⟨m, hm⟩
  omega

/-- Fiber-convolution inequality: for any size-`q` Sidon set `S` and any nonzero shift `u`,
the number of pairs `(a, b) ∈ S × S` with `a.1 - b.1 = u` is at most `q`. -/
theorem fiber_conv_le (S : Finset (GroupPoints q)) (hSid : IsSidon S) {u : ZMod q} (hu : u ≠ 0) :
    ∑ x : ZMod q, (fiber S Prod.fst x).card * (fiber S Prod.fst (x - u)).card ≤ q := by
  classical
  let Pu := (S ×ˢ S).filter fun p => p.1.1 - p.2.1 = u
  have hcardPu : Pu.card =
      ∑ x : ZMod q, (fiber S Prod.fst x).card * (fiber S Prod.fst (x - u)).card := by
    have hpart : Pu = Finset.univ.biUnion fun x : ZMod q =>
        fiber S Prod.fst x ×ˢ fiber S Prod.fst (x - u) := by
      ext ⟨a, b⟩
      simp only [Pu, fiber, Finset.mem_filter, Finset.mem_product, Finset.mem_biUnion,
        Finset.mem_univ, true_and]
      constructor
      · rintro ⟨⟨ha, hb⟩, hab⟩
        exact ⟨a.1, ⟨ha, rfl⟩, ⟨hb, by linear_combination -hab⟩⟩
      · rintro ⟨x, ⟨ha, hax⟩, ⟨hb, hbx⟩⟩
        exact ⟨⟨ha, hb⟩, by linear_combination hax - hbx⟩
    have hdisj : Set.PairwiseDisjoint (Finset.univ : Finset (ZMod q))
        (fun x => fiber S Prod.fst x ×ˢ fiber S Prod.fst (x - u)) := by
      intro x _ y _ hxy
      simp only [Function.onFun, Finset.disjoint_left]
      intro p hp1 hp2
      have h1 : p.1.1 = x := (Finset.mem_filter.mp (Finset.mem_product.mp hp1).1).2
      have h2 : p.1.1 = y := (Finset.mem_filter.mp (Finset.mem_product.mp hp2).1).2
      exact hxy (h1.symm.trans h2)
    rw [hpart, Finset.card_biUnion hdisj]
    refine Finset.sum_congr rfl fun x _ => Finset.card_product _ _
  rw [← hcardPu]
  have hinj : Set.InjOn (fun p : GroupPoints q × GroupPoints q => p.1.2 - p.2.2) ↑Pu := by
    rintro ⟨a, b⟩ hab ⟨c, d⟩ hcd hy
    simp only [Pu, Finset.mem_coe, Finset.mem_filter, Finset.mem_product] at hab hcd
    have hne_ab : a ≠ b := fun h => hu (by rw [← hab.2, h, sub_self])
    have hne_cd : c ≠ d := fun h => hu (by rw [← hcd.2, h, sub_self])
    have hdiff : a - b = c - d := Prod.ext (hab.2.trans hcd.2.symm) hy
    exact OMA.R_arxiv_2107_05744_R3.diff_inj S hSid
      (Finset.mem_offDiag.mpr ⟨hab.1.1, hab.1.2, hne_ab⟩)
      (Finset.mem_offDiag.mpr ⟨hcd.1.1, hcd.1.2, hne_cd⟩) hdiff
  calc Pu.card = (Pu.image fun p => p.1.2 - p.2.2).card := (Finset.card_image_of_injOn hinj).symm
    _ ≤ (Finset.univ : Finset (ZMod q)).card := Finset.card_le_card (Finset.subset_univ _)
    _ = q := by rw [Finset.card_univ, ZMod.card]

/-- First-moment equation on saturated shifts: if `∑ x, n(x) * n(x - u) = q` for `u ≠ 0` and
`q ≥ 5`, then the fiber-sum function `g(x) = ∑ a ∈ fiber x, a.2` satisfies
`∑ x, (g x * n (x - u) - n x * g (x - u)) = 0`. -/
theorem fiber_first_moment_eq_zero (hq : 5 ≤ q) (S : Finset (GroupPoints q)) (hSid : IsSidon S)
    {u : ZMod q} (hu : u ≠ 0)
    (hsat : ∑ x : ZMod q, (fiber S Prod.fst x).card * (fiber S Prod.fst (x - u)).card = q) :
    ∑ x : ZMod q, ((∑ a ∈ fiber S Prod.fst x, a.2) * ((fiber S Prod.fst (x - u)).card : ZMod q) -
      ((fiber S Prod.fst x).card : ZMod q) * (∑ b ∈ fiber S Prod.fst (x - u), b.2)) = 0 := by
  classical
  let Pu := (S ×ˢ S).filter fun p => p.1.1 - p.2.1 = u
  have hpart : Pu = Finset.univ.biUnion fun x : ZMod q =>
      fiber S Prod.fst x ×ˢ fiber S Prod.fst (x - u) := by
    ext ⟨a, b⟩
    simp only [Pu, fiber, Finset.mem_filter, Finset.mem_product, Finset.mem_biUnion,
      Finset.mem_univ, true_and]
    constructor
    · rintro ⟨⟨ha, hb⟩, hab⟩
      exact ⟨a.1, ⟨ha, rfl⟩, ⟨hb, by linear_combination -hab⟩⟩
    · rintro ⟨x, ⟨ha, hax⟩, ⟨hb, hbx⟩⟩
      exact ⟨⟨ha, hb⟩, by linear_combination hax - hbx⟩
  have hdisj : Set.PairwiseDisjoint (Finset.univ : Finset (ZMod q))
      (fun x => fiber S Prod.fst x ×ˢ fiber S Prod.fst (x - u)) := by
    intro x _ y _ hxy
    simp only [Function.onFun, Finset.disjoint_left]
    intro p hp1 hp2
    have h1 : p.1.1 = x := (Finset.mem_filter.mp (Finset.mem_product.mp hp1).1).2
    have h2 : p.1.1 = y := (Finset.mem_filter.mp (Finset.mem_product.mp hp2).1).2
    exact hxy (h1.symm.trans h2)
  have hinj : Set.InjOn (fun p : GroupPoints q × GroupPoints q => p.1.2 - p.2.2) ↑Pu := by
    rintro ⟨a, b⟩ hab ⟨c, d⟩ hcd hy
    simp only [Pu, Finset.mem_coe, Finset.mem_filter, Finset.mem_product] at hab hcd
    have hne_ab : a ≠ b := fun h => hu (by rw [← hab.2, h, sub_self])
    have hne_cd : c ≠ d := fun h => hu (by rw [← hcd.2, h, sub_self])
    exact OMA.R_arxiv_2107_05744_R3.diff_inj S hSid
      (Finset.mem_offDiag.mpr ⟨hab.1.1, hab.1.2, hne_ab⟩)
      (Finset.mem_offDiag.mpr ⟨hcd.1.1, hcd.1.2, hne_cd⟩)
      (Prod.ext (hab.2.trans hcd.2.symm) hy)
  have hcardPu : Pu.card = q := by
    rw [hpart, Finset.card_biUnion hdisj]
    simpa [Finset.card_product] using hsat
  have himg : Pu.image (fun p => p.1.2 - p.2.2) = Finset.univ := by
    apply Finset.eq_of_subset_of_card_le (Finset.subset_univ _)
    rw [Finset.card_image_of_injOn hinj, hcardPu, Finset.card_univ, ZMod.card]
  have hsum_zero : ∑ p ∈ Pu, (p.1.2 - p.2.2) = 0 := by
    have hsi : ∑ y ∈ Pu.image (fun p => p.1.2 - p.2.2), y = ∑ p ∈ Pu, (p.1.2 - p.2.2) :=
      Finset.sum_image (f := id) hinj
    rw [← hsi, himg]
    simpa using FiniteField.sum_pow_lt_card_sub_one (ZMod q) 1 (by rw [ZMod.card]; omega)
  rw [hpart, Finset.sum_biUnion hdisj] at hsum_zero
  rw [← hsum_zero]
  refine Finset.sum_congr rfl fun x _ => ?_
  rw [Finset.sum_product]
  simp only [Finset.sum_sub_distrib, Finset.sum_const, nsmul_eq_mul, ← Finset.mul_sum]
  ring

end GeneralBounds

section AffineInvariance

private theorem isSidon_map_addEquiv {q : ℕ} (S : Finset (GroupPoints q)) (hSid : IsSidon S)
    (e : GroupPoints q ≃+ GroupPoints q) :
    IsSidon (S.map e.toEquiv.toEmbedding) := by
  intro x hx y hy z hz w hw heq
  obtain ⟨a, ha, rfl⟩ := Finset.mem_map.mp hx
  obtain ⟨b, hb, rfl⟩ := Finset.mem_map.mp hy
  obtain ⟨c, hc, rfl⟩ := Finset.mem_map.mp hz
  obtain ⟨d, hd, rfl⟩ := Finset.mem_map.mp hw
  change e a + e b = e c + e d at heq
  have h3 : a + b = c + d := e.injective (by simpa only [map_add] using heq)
  rcases hSid a ha b hb c hc d hd h3 with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
  · exact Or.inl ⟨rfl, rfl⟩
  · exact Or.inr ⟨rfl, rfl⟩

private theorem isSidon_map_addEquiv_add {q : ℕ} (S : Finset (GroupPoints q)) (hSid : IsSidon S)
    (e : GroupPoints q ≃+ GroupPoints q) (t : GroupPoints q) :
    IsSidon (S.map ((e.toEquiv.trans (Equiv.addRight t)).toEmbedding)) := by
  intro x hx y hy z hz w hw heq
  obtain ⟨a, ha, rfl⟩ := Finset.mem_map.mp hx
  obtain ⟨b, hb, rfl⟩ := Finset.mem_map.mp hy
  obtain ⟨c, hc, rfl⟩ := Finset.mem_map.mp hz
  obtain ⟨d, hd, rfl⟩ := Finset.mem_map.mp hw
  change (e a + t) + (e b + t) = (e c + t) + (e d + t) at heq
  have h1 : e a + e b = e c + e d := by
    have h2 : (e a + e b) + (t + t) = (e c + e d) + (t + t) := by
      simpa only [add_assoc, add_left_comm, add_comm] using heq
    exact add_right_cancel h2
  have h3 : a + b = c + d := e.injective (by simpa only [map_add] using h1)
  rcases hSid a ha b hb c hc d hd h3 with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
  · exact Or.inl ⟨rfl, rfl⟩
  · exact Or.inr ⟨rfl, rfl⟩

end AffineInvariance

section PrimeSevenDecide

private theorem mul_pow5_zmod7 : ∀ a : ZMod 7, a ≠ 0 → a * a ^ 5 = 1 := by decide
private theorem pow5_mul_zmod7 : ∀ a : ZMod 7, a ≠ 0 → a ^ 5 * a = 1 := by decide
private theorem pow5_ne_zero_zmod7 : ∀ a : ZMod 7, a ≠ 0 → a ^ 5 ≠ 0 := by decide

private theorem valid_empty_fibers_seven :
    ∀ w₁ w₂ : ZMod 7,
      w₁ ≠ 0 → w₁ ≠ 1 → w₂ ≠ 0 → w₂ ≠ 1 → w₁ ≠ w₂ →
      (∀ u : ZMod 7, u ≠ 0 →
        ∑ x : ZMod 7,
          (if x = 0 ∨ x = 1 then 2 else if x = w₁ ∨ x = w₂ then 0 else 1) *
          (if x - u = 0 ∨ x - u = 1 then 2 else if x - u = w₁ ∨ x - u = w₂ then 0 else 1) ≤ 7) →
      (w₁ = 2 ∧ w₂ = 4) ∨ (w₁ = 4 ∧ w₂ = 2) ∨
      (w₁ = 4 ∧ w₂ = 6) ∨ (w₁ = 6 ∧ w₂ = 4) ∨
      (w₁ = 2 ∧ w₂ = 5) ∨ (w₁ = 5 ∧ w₂ = 2) ∨
      (w₁ = 3 ∧ w₂ = 6) ∨ (w₁ = 6 ∧ w₂ = 3) := by
  decide

private theorem caseA_c1_seven_not_sidon :
    ∀ y₀ y₁ : ZMod 7, y₀ ≠ 2 - y₀ → y₁ ≠ 5 - y₁ →
      let pts : List (ZMod 7 × ZMod 7) :=
        [(0, y₀), (0, 2 - y₀), (1, y₁), (1, 5 - y₁), (3, 0), (5, 0), (6, 1)]
      ∃ a ∈ pts, ∃ b ∈ pts, ∃ x ∈ pts, ∃ y ∈ pts,
        a + b = x + y ∧ ¬ ((a = x ∧ b = y) ∨ (a = y ∧ b = x)) := by
  decide

private theorem satA1 : ∑ x : ZMod 7,
    (if x = 0 ∨ x = 1 then 2 else if x = 2 ∨ x = 4 then 0 else 1) *
    (if x - 1 = 0 ∨ x - 1 = 1 then 2 else if x - 1 = 2 ∨ x - 1 = 4 then 0 else 1) = 7 := by
  decide

private theorem satA2 : ∑ x : ZMod 7,
    (if x = 0 ∨ x = 1 then 2 else if x = 2 ∨ x = 4 then 0 else 1) *
    (if x - 2 = 0 ∨ x - 2 = 1 then 2 else if x - 2 = 2 ∨ x - 2 = 4 then 0 else 1) = 7 := by
  decide

private theorem satB1 : ∑ x : ZMod 7,
    (if x = 0 ∨ x = 1 then 2 else if x = 2 ∨ x = 5 then 0 else 1) *
    (if x - 1 = 0 ∨ x - 1 = 1 then 2 else if x - 1 = 2 ∨ x - 1 = 5 then 0 else 1) = 7 := by
  decide

private theorem satB3 : ∑ x : ZMod 7,
    (if x = 0 ∨ x = 1 then 2 else if x = 2 ∨ x = 5 then 0 else 1) *
    (if x - 3 = 0 ∨ x - 3 = 1 then 2 else if x - 3 = 2 ∨ x - 3 = 5 then 0 else 1) = 7 := by
  decide

private theorem sum_zmod7 (f : ZMod 7 → ZMod 7) :
    ∑ x : ZMod 7, f x = f 0 + f 1 + f 2 + f 3 + f 4 + f 5 + f 6 :=
  Fin.sum_univ_seven f

private theorem sub_table_zmod7 :
    (0 : ZMod 7) - 1 = 6 ∧ (1 : ZMod 7) - 1 = 0 ∧ (2 : ZMod 7) - 1 = 1 ∧
    (3 : ZMod 7) - 1 = 2 ∧ (4 : ZMod 7) - 1 = 3 ∧ (5 : ZMod 7) - 1 = 4 ∧ (6 : ZMod 7) - 1 = 5 ∧
    (0 : ZMod 7) - 2 = 5 ∧ (1 : ZMod 7) - 2 = 6 ∧ (2 : ZMod 7) - 2 = 0 ∧
    (3 : ZMod 7) - 2 = 1 ∧ (4 : ZMod 7) - 2 = 2 ∧ (5 : ZMod 7) - 2 = 3 ∧ (6 : ZMod 7) - 2 = 4 ∧
    (0 : ZMod 7) - 3 = 4 ∧ (1 : ZMod 7) - 3 = 5 ∧ (2 : ZMod 7) - 3 = 6 ∧
    (3 : ZMod 7) - 3 = 0 ∧ (4 : ZMod 7) - 3 = 1 ∧ (5 : ZMod 7) - 3 = 2 ∧ (6 : ZMod 7) - 3 = 3 := by
  decide

private theorem reflA_zmod7 : ∀ x : ZMod 7,
    (if 1 - x = 0 ∨ 1 - x = 1 then 2 else if 1 - x = 4 ∨ 1 - x = 6 then 0 else 1) =
      if x = 0 ∨ x = 1 then 2 else if x = 2 ∨ x = 4 then 0 else 1 := by
  decide

private theorem reflB_zmod7 : ∀ x : ZMod 7,
    (if 1 - x = 0 ∨ 1 - x = 1 then 2 else if 1 - x = 3 ∨ 1 - x = 6 then 0 else 1) =
      if x = 0 ∨ x = 1 then 2 else if x = 2 ∨ x = 5 then 0 else 1 := by
  decide

private theorem swap_if_zmod7 (a b : ZMod 7) (x : ZMod 7) :
    (if x = 0 ∨ x = 1 then 2 else if x = b ∨ x = a then 0 else 1) =
      if x = 0 ∨ x = 1 then 2 else if x = a ∨ x = b then 0 else 1 := by
  simp only [or_comm]

private theorem zmod7_consts :
    (1 : ZMod 7) ≠ 0 ∧ (2 : ZMod 7) ≠ 0 ∧ (3 : ZMod 7) ≠ 0 ∧ (-1 : ZMod 7) ≠ 0 ∧
    (0 : ZMod 7) ≠ 3 ∧ (0 : ZMod 7) ≠ 4 ∧ (1 : ZMod 7) ≠ 3 ∧ (1 : ZMod 7) ≠ 6 ∧
    (2 : ZMod 7) * 4 = 1 ∧ (4 : ZMod 7) * 2 = 1 ∧ (12 : ZMod 7) = 5 ∧
    (0 : ZMod 7) + 0 = 3 + 4 ∧ (1 : ZMod 7) + 1 = 3 + 6 := by
  decide

private theorem valsA_zmod7 :
    (if (0 : ZMod 7) = 0 ∨ (0 : ZMod 7) = 1 then 2 else if (0 : ZMod 7) = 2 ∨ (0 : ZMod 7) = 4 then 0 else 1) = 2 ∧
    (if (1 : ZMod 7) = 0 ∨ (1 : ZMod 7) = 1 then 2 else if (1 : ZMod 7) = 2 ∨ (1 : ZMod 7) = 4 then 0 else 1) = 2 ∧
    (if (2 : ZMod 7) = 0 ∨ (2 : ZMod 7) = 1 then 2 else if (2 : ZMod 7) = 2 ∨ (2 : ZMod 7) = 4 then 0 else 1) = 0 ∧
    (if (3 : ZMod 7) = 0 ∨ (3 : ZMod 7) = 1 then 2 else if (3 : ZMod 7) = 2 ∨ (3 : ZMod 7) = 4 then 0 else 1) = 1 ∧
    (if (4 : ZMod 7) = 0 ∨ (4 : ZMod 7) = 1 then 2 else if (4 : ZMod 7) = 2 ∨ (4 : ZMod 7) = 4 then 0 else 1) = 0 ∧
    (if (5 : ZMod 7) = 0 ∨ (5 : ZMod 7) = 1 then 2 else if (5 : ZMod 7) = 2 ∨ (5 : ZMod 7) = 4 then 0 else 1) = 1 ∧
    (if (6 : ZMod 7) = 0 ∨ (6 : ZMod 7) = 1 then 2 else if (6 : ZMod 7) = 2 ∨ (6 : ZMod 7) = 4 then 0 else 1) = 1 := by
  decide

private theorem valsB_zmod7 :
    (if (0 : ZMod 7) = 0 ∨ (0 : ZMod 7) = 1 then 2 else if (0 : ZMod 7) = 2 ∨ (0 : ZMod 7) = 5 then 0 else 1) = 2 ∧
    (if (1 : ZMod 7) = 0 ∨ (1 : ZMod 7) = 1 then 2 else if (1 : ZMod 7) = 2 ∨ (1 : ZMod 7) = 5 then 0 else 1) = 2 ∧
    (if (2 : ZMod 7) = 0 ∨ (2 : ZMod 7) = 1 then 2 else if (2 : ZMod 7) = 2 ∨ (2 : ZMod 7) = 5 then 0 else 1) = 0 ∧
    (if (3 : ZMod 7) = 0 ∨ (3 : ZMod 7) = 1 then 2 else if (3 : ZMod 7) = 2 ∨ (3 : ZMod 7) = 5 then 0 else 1) = 1 ∧
    (if (4 : ZMod 7) = 0 ∨ (4 : ZMod 7) = 1 then 2 else if (4 : ZMod 7) = 2 ∨ (4 : ZMod 7) = 5 then 0 else 1) = 1 ∧
    (if (5 : ZMod 7) = 0 ∨ (5 : ZMod 7) = 1 then 2 else if (5 : ZMod 7) = 2 ∨ (5 : ZMod 7) = 5 then 0 else 1) = 0 ∧
    (if (6 : ZMod 7) = 0 ∨ (6 : ZMod 7) = 1 then 2 else if (6 : ZMod 7) = 2 ∨ (6 : ZMod 7) = 5 then 0 else 1) = 1 := by
  decide

private def xScaleEquiv7 (α : ZMod 7) (hα : α ≠ 0) : GroupPoints 7 ≃+ GroupPoints 7 where
  toFun z := (α * z.1, z.2)
  invFun z := (α ^ 5 * z.1, z.2)
  left_inv := by
    rintro ⟨x, y⟩
    apply Prod.ext
    · change α ^ 5 * (α * x) = x
      rw [← mul_assoc, pow5_mul_zmod7 α hα, one_mul]
    · rfl
  right_inv := by
    rintro ⟨x, y⟩
    apply Prod.ext
    · change α * (α ^ 5 * x) = x
      rw [← mul_assoc, mul_pow5_zmod7 α hα, one_mul]
    · rfl
  map_add' := by
    rintro ⟨x₁, y₁⟩ ⟨x₂, y₂⟩
    apply Prod.ext
    · change α * (x₁ + x₂) = α * x₁ + α * x₂; ring
    · rfl

private def yScaleEquiv7 (α : ZMod 7) (hα : α ≠ 0) : GroupPoints 7 ≃+ GroupPoints 7 where
  toFun z := (z.1, α * z.2)
  invFun z := (z.1, α ^ 5 * z.2)
  left_inv := by
    rintro ⟨x, y⟩
    apply Prod.ext
    · rfl
    · change α ^ 5 * (α * y) = y
      rw [← mul_assoc, pow5_mul_zmod7 α hα, one_mul]
  right_inv := by
    rintro ⟨x, y⟩
    apply Prod.ext
    · rfl
    · change α * (α ^ 5 * y) = y
      rw [← mul_assoc, mul_pow5_zmod7 α hα, one_mul]
  map_add' := by
    rintro ⟨x₁, y₁⟩ ⟨x₂, y₂⟩
    apply Prod.ext
    · rfl
    · change α * (y₁ + y₂) = α * y₁ + α * y₂; ring

private def yShearEquiv7 (c : ZMod 7) : GroupPoints 7 ≃+ GroupPoints 7 where
  toFun z := (z.1, z.2 - c * z.1)
  invFun z := (z.1, z.2 + c * z.1)
  left_inv := by
    rintro ⟨x, y⟩
    apply Prod.ext
    · rfl
    · change y - c * x + c * x = y; ring
  right_inv := by
    rintro ⟨x, y⟩
    apply Prod.ext
    · rfl
    · change y + c * x - c * x = y; ring
  map_add' := by
    rintro ⟨x₁, y₁⟩ ⟨x₂, y₂⟩
    apply Prod.ext
    · rfl
    · change (y₁ + y₂) - c * (x₁ + x₂) = (y₁ - c * x₁) + (y₂ - c * x₂); ring

private def coordsWithFirst7 (a b : ZMod 7) (ha : a ≠ 0) :
    GroupPoints 7 ≃+ GroupPoints 7 where
  toFun t := (a * t.1 + b * t.2, t.2)
  invFun t := (a ^ 5 * (t.1 - b * t.2), t.2)
  left_inv := by
    rintro ⟨x, y⟩
    apply Prod.ext
    · change a ^ 5 * (a * x + b * y - b * y) = x
      rw [add_sub_cancel_right, ← mul_assoc, pow5_mul_zmod7 a ha, one_mul]
    · rfl
  right_inv := by
    rintro ⟨x, y⟩
    apply Prod.ext
    · change a * (a ^ 5 * (x - b * y)) + b * y = x
      rw [← mul_assoc, mul_pow5_zmod7 a ha, one_mul, sub_add_cancel]
    · rfl
  map_add' := by
    rintro ⟨x, y⟩ ⟨z, w⟩
    apply Prod.ext
    · change a * (x + z) + b * (y + w) = (a * x + b * y) + (a * z + b * w); ring
    · rfl

end PrimeSevenDecide

section PrimeSeven

private theorem card_fiber_map_yShear (S : Finset (GroupPoints 7)) (c d : ZMod 7) (x : ZMod 7) :
    (fiber (S.map ((yShearEquiv7 c).toEquiv.trans (Equiv.addRight (0, d))).toEmbedding)
      Prod.fst x).card = (fiber S Prod.fst x).card := by
  classical
  let e := (yShearEquiv7 c).toEquiv.trans (Equiv.addRight ((0 : ZMod 7), d))
  have hmap : fiber (S.map e.toEmbedding) Prod.fst x = (fiber S Prod.fst x).map e.toEmbedding := by
    ext z
    simp only [fiber, Finset.mem_filter, Finset.mem_map]
    constructor
    · rintro ⟨⟨a, ha, rfl⟩, hfx⟩
      refine ⟨a, ⟨ha, ?_⟩, rfl⟩
      simpa [e, yShearEquiv7] using hfx
    · rintro ⟨a, ⟨ha, hfx⟩, rfl⟩
      exact ⟨⟨a, ha, rfl⟩, by simpa [e, yShearEquiv7] using hfx⟩
  rw [hmap, Finset.card_map]

private theorem card_fiber_map_xScale (S : Finset (GroupPoints 7)) (α β : ZMod 7) (hα : α ≠ 0)
    (x : ZMod 7) :
    (fiber (S.map ((xScaleEquiv7 α hα).toEquiv.trans (Equiv.addRight (β, 0))).toEmbedding)
      Prod.fst x).card = (fiber S Prod.fst (α ^ 5 * (x - β))).card := by
  classical
  let e := (xScaleEquiv7 α hα).toEquiv.trans (Equiv.addRight (β, (0 : ZMod 7)))
  have hmap : fiber (S.map e.toEmbedding) Prod.fst x =
      (fiber S Prod.fst (α ^ 5 * (x - β))).map e.toEmbedding := by
    ext z
    simp only [fiber, Finset.mem_filter, Finset.mem_map]
    constructor
    · rintro ⟨⟨a, ha, rfl⟩, hfx⟩
      refine ⟨a, ⟨ha, ?_⟩, rfl⟩
      change α * a.1 + β = x at hfx
      have h1 : α * a.1 = x - β := by linear_combination hfx
      calc a.1 = (α ^ 5 * α) * a.1 := by rw [pow5_mul_zmod7 α hα, one_mul]
        _ = α ^ 5 * (α * a.1) := by ring
        _ = α ^ 5 * (x - β) := by rw [h1]
    · rintro ⟨a, ⟨ha, hfx⟩, rfl⟩
      refine ⟨⟨a, ha, rfl⟩, ?_⟩
      change α * a.1 + β = x
      rw [hfx, ← mul_assoc, mul_pow5_zmod7 α hα, one_mul, sub_add_cancel]
  rw [hmap, Finset.card_map]

private theorem elim_caseA_seven [Fact (Nat.Prime 7)] (S : Finset (GroupPoints 7))
    (hSid : IsSidon S)
    (hn : ∀ x : ZMod 7, (fiber S Prod.fst x).card =
      if x = 0 ∨ x = 1 then 2 else if x = 2 ∨ x = 4 then 0 else 1) : False := by
  classical
  have h3eq : (fiber S Prod.fst 3).card = 1 := (hn 3).trans valsA_zmod7.2.2.2.1
  have h5eq : (fiber S Prod.fst 5).card = 1 := (hn 5).trans valsA_zmod7.2.2.2.2.2.1
  obtain ⟨p₃, hp₃⟩ := Finset.card_eq_one.mp h3eq
  obtain ⟨p₅, hp₅⟩ := Finset.card_eq_one.mp h5eq
  have hp₃_mem : p₃ ∈ S ∧ p₃.1 = 3 :=
    Finset.mem_filter.mp (hp₃.symm ▸ Finset.mem_singleton_self p₃)
  have hp₅_mem : p₅ ∈ S ∧ p₅.1 = 5 :=
    Finset.mem_filter.mp (hp₅.symm ▸ Finset.mem_singleton_self p₅)
  let c₀ : ZMod 7 := (p₅.2 - p₃.2) * 4
  let d₀ : ZMod 7 := -(p₃.2 - c₀ * 3)
  let e := (yShearEquiv7 c₀).toEquiv.trans (Equiv.addRight ((0 : ZMod 7), d₀))
  let S' := S.map e.toEmbedding
  have hSid' : IsSidon S' := isSidon_map_addEquiv_add S hSid (yShearEquiv7 c₀) (0, d₀)
  have hn' : ∀ x : ZMod 7, (fiber S' Prod.fst x).card =
      if x = 0 ∨ x = 1 then 2 else if x = 2 ∨ x = 4 then 0 else 1 := fun x => by
    rw [card_fiber_map_yShear, hn x]
  have h30 : ((3 : ZMod 7), (0 : ZMod 7)) ∈ S' := by
    refine Finset.mem_map.mpr ⟨p₃, hp₃_mem.1, ?_⟩
    apply Prod.ext
    · change p₃.1 + 0 = 3; simp [hp₃_mem.2]
    · change p₃.2 - c₀ * p₃.1 + d₀ = 0; rw [hp₃_mem.2]; dsimp [d₀]; ring
  have h50 : ((5 : ZMod 7), (0 : ZMod 7)) ∈ S' := by
    refine Finset.mem_map.mpr ⟨p₅, hp₅_mem.1, ?_⟩
    apply Prod.ext
    · change p₅.1 + 0 = 5; simp [hp₅_mem.2]
    · change p₅.2 - c₀ * p₅.1 + d₀ = 0
      rw [hp₅_mem.2]; dsimp [d₀, c₀]
      linear_combination -(p₅.2 - p₃.2) * zmod7_consts.2.2.2.2.2.2.2.2.1
  have hn0' : (fiber S' Prod.fst 0).card = 2 := (hn' 0).trans valsA_zmod7.1
  have hn1' : (fiber S' Prod.fst 1).card = 2 := (hn' 1).trans valsA_zmod7.2.1
  have hn2' : (fiber S' Prod.fst 2).card = 0 := (hn' 2).trans valsA_zmod7.2.2.1
  have hn3' : (fiber S' Prod.fst 3).card = 1 := (hn' 3).trans valsA_zmod7.2.2.2.1
  have hn4' : (fiber S' Prod.fst 4).card = 0 := (hn' 4).trans valsA_zmod7.2.2.2.2.1
  have hn5' : (fiber S' Prod.fst 5).card = 1 := (hn' 5).trans valsA_zmod7.2.2.2.2.2.1
  have hn6' : (fiber S' Prod.fst 6).card = 1 := (hn' 6).trans valsA_zmod7.2.2.2.2.2.2
  let g : ZMod 7 → ZMod 7 := fun x => ∑ a ∈ fiber S' Prod.fst x, a.2
  have hg2 : g 2 = 0 := by simp [g, Finset.card_eq_zero.mp hn2']
  have hg4 : g 4 = 0 := by simp [g, Finset.card_eq_zero.mp hn4']
  have hg3 : g 3 = 0 := by
    have hsub3 : ({((3 : ZMod 7), (0 : ZMod 7))} : Finset (GroupPoints 7)) ⊆ fiber S' Prod.fst 3 :=
      Finset.singleton_subset_iff.mpr (Finset.mem_filter.mpr ⟨h30, rfl⟩)
    have heq : fiber S' Prod.fst 3 = {((3 : ZMod 7), (0 : ZMod 7))} :=
      (Finset.eq_of_subset_of_card_le hsub3 (by rw [hn3', Finset.card_singleton])).symm
    simp [g, heq]
  have hg5 : g 5 = 0 := by
    have hsub5 : ({((5 : ZMod 7), (0 : ZMod 7))} : Finset (GroupPoints 7)) ⊆ fiber S' Prod.fst 5 :=
      Finset.singleton_subset_iff.mpr (Finset.mem_filter.mpr ⟨h50, rfl⟩)
    have heq : fiber S' Prod.fst 5 = {((5 : ZMod 7), (0 : ZMod 7))} :=
      (Finset.eq_of_subset_of_card_le hsub5 (by rw [hn5', Finset.card_singleton])).symm
    simp [g, heq]
  have hsat1 : ∑ x : ZMod 7, (fiber S' Prod.fst x).card * (fiber S' Prod.fst (x - 1)).card = 7 := by
    simp only [hn']; exact satA1
  have hsat2 : ∑ x : ZMod 7, (fiber S' Prod.fst x).card * (fiber S' Prod.fst (x - 2)).card = 7 := by
    simp only [hn']; exact satA2
  have hm1 := fiber_first_moment_eq_zero (by omega) S' hSid' zmod7_consts.1 hsat1
  have hm2 := fiber_first_moment_eq_zero (by omega) S' hSid' zmod7_consts.2.1 hsat2
  change ∑ x : ZMod 7, (g x * ((fiber S' Prod.fst (x - 1)).card : ZMod 7) -
    ((fiber S' Prod.fst x).card : ZMod 7) * g (x - 1)) = 0 at hm1
  change ∑ x : ZMod 7, (g x * ((fiber S' Prod.fst (x - 2)).card : ZMod 7) -
    ((fiber S' Prod.fst x).card : ZMod 7) * g (x - 2)) = 0 at hm2
  rw [sum_zmod7] at hm1 hm2
  simp only [sub_table_zmod7, hn0', hn1', hn2', hn3', hn4', hn5', hn6', hg2, hg3, hg4, hg5,
    Nat.cast_zero, Nat.cast_one, Nat.cast_ofNat] at hm1 hm2
  have hg0 : g 0 = 2 * g 6 := by linear_combination hm2
  have hg1 : g 1 = 5 * g 6 := by
    linear_combination 4 * hm1 + 4 * hm2 - g 1 * zmod7_consts.2.2.2.2.2.2.2.2.2.1 +
      g 6 * zmod7_consts.2.2.2.2.2.2.2.2.2.2.1
  obtain ⟨q₀, q₀', hq₀ne, hq₀eq⟩ := Finset.card_eq_two.mp hn0'
  obtain ⟨q₁, q₁', hq₁ne, hq₁eq⟩ := Finset.card_eq_two.mp hn1'
  obtain ⟨q₆, hq₆eq⟩ := Finset.card_eq_one.mp hn6'
  have hq₀m : q₀ ∈ S' ∧ q₀.1 = 0 :=
    Finset.mem_filter.mp (hq₀eq.symm ▸ Finset.mem_insert_self q₀ {q₀'})
  have hq₀'m : q₀' ∈ S' ∧ q₀'.1 = 0 :=
    Finset.mem_filter.mp (hq₀eq.symm ▸ Finset.mem_insert_of_mem (Finset.mem_singleton_self q₀'))
  have hq₁m : q₁ ∈ S' ∧ q₁.1 = 1 :=
    Finset.mem_filter.mp (hq₁eq.symm ▸ Finset.mem_insert_self q₁ {q₁'})
  have hq₁'m : q₁' ∈ S' ∧ q₁'.1 = 1 :=
    Finset.mem_filter.mp (hq₁eq.symm ▸ Finset.mem_insert_of_mem (Finset.mem_singleton_self q₁'))
  have hq₆m : q₆ ∈ S' ∧ q₆.1 = 6 :=
    Finset.mem_filter.mp (hq₆eq.symm ▸ Finset.mem_singleton_self q₆)
  have hc : g 6 = q₆.2 := by simp [g, hq₆eq]
  have hy₀sum : q₀.2 + q₀'.2 = 2 * q₆.2 := by
    have hsum : g 0 = q₀.2 + q₀'.2 := by simp [g, hq₀eq, Finset.sum_pair hq₀ne]
    rw [← hsum, hg0, hc]
  have hy₁sum : q₁.2 + q₁'.2 = 5 * q₆.2 := by
    have hsum : g 1 = q₁.2 + q₁'.2 := by simp [g, hq₁eq, Finset.sum_pair hq₁ne]
    rw [← hsum, hg1, hc]
  by_cases hc0 : q₆.2 = 0
  · have hadd : q₁ + q₁' = ((3 : ZMod 7), (0 : ZMod 7)) + q₆ := by
      apply Prod.ext
      · change q₁.1 + q₁'.1 = 3 + q₆.1
        rw [hq₁m.2, hq₁'m.2, hq₆m.2]
        exact zmod7_consts.2.2.2.2.2.2.2.2.2.2.2.2
      · change q₁.2 + q₁'.2 = 0 + q₆.2
        rw [hy₁sum, hc0]; ring
    rcases hSid' q₁ hq₁m.1 q₁' hq₁'m.1 (3, 0) h30 q₆ hq₆m.1 hadd with ⟨h, _⟩ | ⟨h, _⟩
    · exact zmod7_consts.2.2.2.2.2.2.1 (hq₁m.2.symm.trans (congrArg Prod.fst h))
    · exact zmod7_consts.2.2.2.2.2.2.2.1 (hq₁m.2.symm.trans ((congrArg Prod.fst h).trans hq₆m.2))
  · let eS := yScaleEquiv7 (q₆.2 ^ 5) (pow5_ne_zero_zmod7 q₆.2 hc0)
    let S₂ := S'.map eS.toEquiv.toEmbedding
    have hSid₂ : IsSidon S₂ := isSidon_map_addEquiv S' hSid' eS
    have hinv_c : q₆.2 ^ 5 * q₆.2 = 1 := pow5_mul_zmod7 q₆.2 hc0
    let y₀ : ZMod 7 := q₆.2 ^ 5 * q₀.2
    let y₁ : ZMod 7 := q₆.2 ^ 5 * q₁.2
    have hy₀' : q₆.2 ^ 5 * q₀'.2 = 2 - y₀ := by
      dsimp [y₀]
      linear_combination q₆.2 ^ 5 * hy₀sum + 2 * hinv_c
    have hy₁' : q₆.2 ^ 5 * q₁'.2 = 5 - y₁ := by
      dsimp [y₁]
      linear_combination q₆.2 ^ 5 * hy₁sum + 5 * hinv_c
    have hne0 : y₀ ≠ 2 - y₀ := by
      intro h
      apply hq₀ne
      apply eS.injective
      apply Prod.ext
      · change q₀.1 = q₀'.1; exact hq₀m.2.trans hq₀'m.2.symm
      · change y₀ = q₆.2 ^ 5 * q₀'.2; rw [hy₀']; exact h
    have hne1 : y₁ ≠ 5 - y₁ := by
      intro h
      apply hq₁ne
      apply eS.injective
      apply Prod.ext
      · change q₁.1 = q₁'.1; exact hq₁m.2.trans hq₁'m.2.symm
      · change y₁ = q₆.2 ^ 5 * q₁'.2; rw [hy₁']; exact h
    obtain ⟨a, ha, b, hb, x, hx, y, hy, hsum, hnot⟩ := caseA_c1_seven_not_sidon y₀ y₁ hne0 hne1
    have hmemS₂ : ∀ z ∈ ([(0, y₀), (0, 2 - y₀), (1, y₁), (1, 5 - y₁),
        (3, 0), (5, 0), (6, 1)] : List (GroupPoints 7)), z ∈ S₂ := by
      intro z hz
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hz
      rcases hz with rfl | rfl | rfl | rfl | rfl | rfl | rfl
      · exact Finset.mem_map.mpr ⟨q₀, hq₀m.1, Prod.ext hq₀m.2 rfl⟩
      · exact Finset.mem_map.mpr ⟨q₀', hq₀'m.1, Prod.ext hq₀'m.2 hy₀'⟩
      · exact Finset.mem_map.mpr ⟨q₁, hq₁m.1, Prod.ext hq₁m.2 rfl⟩
      · exact Finset.mem_map.mpr ⟨q₁', hq₁'m.1, Prod.ext hq₁'m.2 hy₁'⟩
      · refine Finset.mem_map.mpr ⟨(3, 0), h30, ?_⟩
        apply Prod.ext
        · rfl
        · change q₆.2 ^ 5 * 0 = 0; ring
      · refine Finset.mem_map.mpr ⟨(5, 0), h50, ?_⟩
        apply Prod.ext
        · rfl
        · change q₆.2 ^ 5 * 0 = 0; ring
      · exact Finset.mem_map.mpr ⟨q₆, hq₆m.1, Prod.ext hq₆m.2 hinv_c⟩
    exact hnot (hSid₂ a (hmemS₂ a ha) b (hmemS₂ b hb) x (hmemS₂ x hx) y (hmemS₂ y hy) hsum)

private theorem elim_caseB_seven [Fact (Nat.Prime 7)] (S : Finset (GroupPoints 7))
    (hSid : IsSidon S)
    (hn : ∀ x : ZMod 7, (fiber S Prod.fst x).card =
      if x = 0 ∨ x = 1 then 2 else if x = 2 ∨ x = 5 then 0 else 1) : False := by
  classical
  have h3eq : (fiber S Prod.fst 3).card = 1 := (hn 3).trans valsB_zmod7.2.2.2.1
  have h4eq : (fiber S Prod.fst 4).card = 1 := (hn 4).trans valsB_zmod7.2.2.2.2.1
  obtain ⟨p₃, hp₃⟩ := Finset.card_eq_one.mp h3eq
  obtain ⟨p₄, hp₄⟩ := Finset.card_eq_one.mp h4eq
  have hp₃_mem : p₃ ∈ S ∧ p₃.1 = 3 :=
    Finset.mem_filter.mp (hp₃.symm ▸ Finset.mem_singleton_self p₃)
  have hp₄_mem : p₄ ∈ S ∧ p₄.1 = 4 :=
    Finset.mem_filter.mp (hp₄.symm ▸ Finset.mem_singleton_self p₄)
  let c₀ : ZMod 7 := p₄.2 - p₃.2
  let d₀ : ZMod 7 := -(p₃.2 - c₀ * 3)
  let e := (yShearEquiv7 c₀).toEquiv.trans (Equiv.addRight ((0 : ZMod 7), d₀))
  let S' := S.map e.toEmbedding
  have hSid' : IsSidon S' := isSidon_map_addEquiv_add S hSid (yShearEquiv7 c₀) (0, d₀)
  have hn' : ∀ x : ZMod 7, (fiber S' Prod.fst x).card =
      if x = 0 ∨ x = 1 then 2 else if x = 2 ∨ x = 5 then 0 else 1 := fun x => by
    rw [card_fiber_map_yShear, hn x]
  have h30 : ((3 : ZMod 7), (0 : ZMod 7)) ∈ S' := by
    refine Finset.mem_map.mpr ⟨p₃, hp₃_mem.1, ?_⟩
    apply Prod.ext
    · change p₃.1 + 0 = 3; simp [hp₃_mem.2]
    · change p₃.2 - c₀ * p₃.1 + d₀ = 0; rw [hp₃_mem.2]; dsimp [d₀]; ring
  have h40 : ((4 : ZMod 7), (0 : ZMod 7)) ∈ S' := by
    refine Finset.mem_map.mpr ⟨p₄, hp₄_mem.1, ?_⟩
    apply Prod.ext
    · change p₄.1 + 0 = 4; simp [hp₄_mem.2]
    · change p₄.2 - c₀ * p₄.1 + d₀ = 0; rw [hp₄_mem.2]; dsimp [d₀, c₀]; ring
  have hn0' : (fiber S' Prod.fst 0).card = 2 := (hn' 0).trans valsB_zmod7.1
  have hn1' : (fiber S' Prod.fst 1).card = 2 := (hn' 1).trans valsB_zmod7.2.1
  have hn2' : (fiber S' Prod.fst 2).card = 0 := (hn' 2).trans valsB_zmod7.2.2.1
  have hn3' : (fiber S' Prod.fst 3).card = 1 := (hn' 3).trans valsB_zmod7.2.2.2.1
  have hn4' : (fiber S' Prod.fst 4).card = 1 := (hn' 4).trans valsB_zmod7.2.2.2.2.1
  have hn5' : (fiber S' Prod.fst 5).card = 0 := (hn' 5).trans valsB_zmod7.2.2.2.2.2.1
  have hn6' : (fiber S' Prod.fst 6).card = 1 := (hn' 6).trans valsB_zmod7.2.2.2.2.2.2
  let g : ZMod 7 → ZMod 7 := fun x => ∑ a ∈ fiber S' Prod.fst x, a.2
  have hg2 : g 2 = 0 := by simp [g, Finset.card_eq_zero.mp hn2']
  have hg5 : g 5 = 0 := by simp [g, Finset.card_eq_zero.mp hn5']
  have hg3 : g 3 = 0 := by
    have hsub3 : ({((3 : ZMod 7), (0 : ZMod 7))} : Finset (GroupPoints 7)) ⊆ fiber S' Prod.fst 3 :=
      Finset.singleton_subset_iff.mpr (Finset.mem_filter.mpr ⟨h30, rfl⟩)
    have heq : fiber S' Prod.fst 3 = {((3 : ZMod 7), (0 : ZMod 7))} :=
      (Finset.eq_of_subset_of_card_le hsub3 (by rw [hn3', Finset.card_singleton])).symm
    simp [g, heq]
  have hg4 : g 4 = 0 := by
    have hsub4 : ({((4 : ZMod 7), (0 : ZMod 7))} : Finset (GroupPoints 7)) ⊆ fiber S' Prod.fst 4 :=
      Finset.singleton_subset_iff.mpr (Finset.mem_filter.mpr ⟨h40, rfl⟩)
    have heq : fiber S' Prod.fst 4 = {((4 : ZMod 7), (0 : ZMod 7))} :=
      (Finset.eq_of_subset_of_card_le hsub4 (by rw [hn4', Finset.card_singleton])).symm
    simp [g, heq]
  have hsat1 : ∑ x : ZMod 7, (fiber S' Prod.fst x).card * (fiber S' Prod.fst (x - 1)).card = 7 := by
    simp only [hn']; exact satB1
  have hsat3 : ∑ x : ZMod 7, (fiber S' Prod.fst x).card * (fiber S' Prod.fst (x - 3)).card = 7 := by
    simp only [hn']; exact satB3
  have hm1 := fiber_first_moment_eq_zero (by omega) S' hSid' zmod7_consts.1 hsat1
  have hm3 := fiber_first_moment_eq_zero (by omega) S' hSid' zmod7_consts.2.2.1 hsat3
  change ∑ x : ZMod 7, (g x * ((fiber S' Prod.fst (x - 1)).card : ZMod 7) -
    ((fiber S' Prod.fst x).card : ZMod 7) * g (x - 1)) = 0 at hm1
  change ∑ x : ZMod 7, (g x * ((fiber S' Prod.fst (x - 3)).card : ZMod 7) -
    ((fiber S' Prod.fst x).card : ZMod 7) * g (x - 3)) = 0 at hm3
  rw [sum_zmod7] at hm1 hm3
  simp only [sub_table_zmod7, hn0', hn1', hn2', hn3', hn4', hn5', hn6', hg2, hg3, hg4, hg5,
    Nat.cast_zero, Nat.cast_one, Nat.cast_ofNat] at hm1 hm3
  have hg0 : g 0 = 0 := by linear_combination -hm1 - 2 * hm3
  obtain ⟨q₀, q₀', hq₀ne, hq₀eq⟩ := Finset.card_eq_two.mp hn0'
  have hq₀m : q₀ ∈ S' ∧ q₀.1 = 0 :=
    Finset.mem_filter.mp (hq₀eq.symm ▸ Finset.mem_insert_self q₀ {q₀'})
  have hq₀'m : q₀' ∈ S' ∧ q₀'.1 = 0 :=
    Finset.mem_filter.mp (hq₀eq.symm ▸ Finset.mem_insert_of_mem (Finset.mem_singleton_self q₀'))
  have hysum : q₀.2 + q₀'.2 = 0 := by
    have hsum : g 0 = q₀.2 + q₀'.2 := by simp [g, hq₀eq, Finset.sum_pair hq₀ne]
    rw [← hsum, hg0]
  have hadd : q₀ + q₀' = ((3 : ZMod 7), (0 : ZMod 7)) + ((4 : ZMod 7), (0 : ZMod 7)) := by
    apply Prod.ext
    · change q₀.1 + q₀'.1 = 3 + 4; rw [hq₀m.2, hq₀'m.2]
      exact zmod7_consts.2.2.2.2.2.2.2.2.2.2.2.1
    · change q₀.2 + q₀'.2 = 0 + 0; rw [hysum, add_zero]
  rcases hSid' q₀ hq₀m.1 q₀' hq₀'m.1 (3, 0) h30 (4, 0) h40 hadd with ⟨h, _⟩ | ⟨h, _⟩
  · exact zmod7_consts.2.2.2.2.1 (hq₀m.2.symm.trans (congrArg Prod.fst h))
  · exact zmod7_consts.2.2.2.2.2.1 (hq₀m.2.symm.trans (congrArg Prod.fst h))

private theorem no_four_x_collisions_seven [Fact (Nat.Prime 7)]
    (S : Finset (GroupPoints 7)) (hcard : S.card = 7)
    (hSid : IsSidon S) (h4 : (collSet S Prod.fst).card = 4) : False := by
  classical
  let n : ZMod 7 → ℕ := fun x => (fiber S Prod.fst x).card
  have hsum_n : ∑ x : ZMod 7, n x = 7 := by
    simpa [n, hcard] using sum_fiber_card S Prod.fst
  have hcoll_n : ∑ x : ZMod 7, n x * (n x - 1) = 4 := by
    simpa [n, h4] using (card_collSet_eq_sum_fiber S Prod.fst).symm
  have hle2 : ∀ x : ZMod 7, n x ≤ 2 := by
    intro x
    by_contra hgt
    have h3 : 3 ≤ n x := by omega
    have h6 : 6 ≤ n x * (n x - 1) := by
      rcases Nat.exists_eq_add_of_le h3 with ⟨m, hm⟩
      have hsub : 3 + m - 1 = 2 + m := by omega
      rw [hm, hsub]
      nlinarith
    have hle_sum : n x * (n x - 1) ≤ ∑ y : ZMod 7, n y * (n y - 1) :=
      Finset.single_le_sum (f := fun y : ZMod 7 => n y * (n y - 1))
        (fun _ _ => Nat.zero_le _) (Finset.mem_univ x)
    omega
  let V := Finset.univ.filter fun x : ZMod 7 => n x = 2
  let W := Finset.univ.filter fun x : ZMod 7 => n x = 0
  have hVcard : V.card = 2 := by
    have hterm : ∀ x : ZMod 7, n x * (n x - 1) = if n x = 2 then 2 else 0 := by
      intro x; have := hle2 x; interval_cases (n x) <;> decide
    simp_rw [hterm] at hcoll_n
    rw [Finset.sum_ite, Finset.sum_const_zero, add_zero, Finset.sum_const, smul_eq_mul] at hcoll_n
    change V.card * 2 = 4 at hcoll_n
    omega
  have hWcard : W.card = 2 := by
    have hlin : (∑ x : ZMod 7, n x) + W.card = 7 + V.card := by
      have h1 : ∀ x : ZMod 7, n x + (if n x = 0 then 1 else 0) = 1 + (if n x = 2 then 1 else 0) := by
        intro x; have := hle2 x; interval_cases (n x) <;> decide
      have h2 := Finset.sum_congr rfl fun x (_ : x ∈ Finset.univ) => h1 x
      rw [Finset.sum_add_distrib, Finset.sum_add_distrib] at h2
      simp only [Finset.sum_boole, Nat.cast_id, Finset.sum_const, Finset.card_univ, ZMod.card,
        smul_eq_mul, mul_one] at h2
      exact h2
    omega
  obtain ⟨v₁, v₂, hvne, hVeq⟩ := Finset.card_eq_two.mp hVcard
  have hdv : v₂ - v₁ ≠ 0 := sub_ne_zero.mpr hvne.symm
  let α : ZMod 7 := (v₂ - v₁) ^ 5
  have hα : α ≠ 0 := pow5_ne_zero_zmod7 (v₂ - v₁) hdv
  let β : ZMod 7 := -α * v₁
  let e := (xScaleEquiv7 α hα).toEquiv.trans (Equiv.addRight (β, (0 : ZMod 7)))
  let S₁ := S.map e.toEmbedding
  have hSid₁ : IsSidon S₁ := isSidon_map_addEquiv_add S hSid (xScaleEquiv7 α hα) (β, 0)
  have hα5 : α ^ 5 = v₂ - v₁ := by
    have h1 : α * (v₂ - v₁) = 1 := pow5_mul_zmod7 (v₂ - v₁) hdv
    have h2 : α ^ 5 * α = 1 := pow5_mul_zmod7 α hα
    calc α ^ 5 = α ^ 5 * (α * (v₂ - v₁)) := by rw [h1, mul_one]
      _ = (α ^ 5 * α) * (v₂ - v₁) := by ring
      _ = v₂ - v₁ := by rw [h2, one_mul]
  have hinv : ∀ x : ZMod 7, α ^ 5 * (x - β) = x * (v₂ - v₁) + v₁ := by
    intro x
    have h1 : α * (v₂ - v₁) = 1 := pow5_mul_zmod7 (v₂ - v₁) hdv
    rw [hα5]
    dsimp [β]
    linear_combination v₁ * h1
  let W₁ := Finset.univ.filter fun x : ZMod 7 => (fiber S₁ Prod.fst x).card = 0
  have hW₁_eq : W₁ = W.map ⟨fun u => α * u + β, fun u₁ u₂ h =>
      mul_left_cancel₀ hα (add_right_cancel h)⟩ := by
    ext x
    simp only [W₁, W, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_map]
    rw [card_fiber_map_xScale]
    constructor
    · intro hx
      refine ⟨α ^ 5 * (x - β), hx, ?_⟩
      change α * (α ^ 5 * (x - β)) + β = x
      rw [← mul_assoc, mul_pow5_zmod7 α hα, one_mul, sub_add_cancel]
    · rintro ⟨u, hu, hux⟩
      change α * u + β = x at hux
      have hback : α ^ 5 * (x - β) = u := by
        rw [← hux, add_sub_cancel_right, ← mul_assoc, pow5_mul_zmod7 α hα, one_mul]
      rw [hback]
      exact hu
  have hW₁card : W₁.card = 2 := by rw [hW₁_eq, Finset.card_map, hWcard]
  obtain ⟨w₁, w₂, hwne, hW₁eq⟩ := Finset.card_eq_two.mp hW₁card
  have hn₁ : ∀ x : ZMod 7, (fiber S₁ Prod.fst x).card =
      if x = 0 ∨ x = 1 then 2 else if x = w₁ ∨ x = w₂ then 0 else 1 := by
    intro x
    rw [card_fiber_map_xScale, hinv x]
    by_cases hx0 : x = 0
    · subst hx0
      have hv1 : v₁ ∈ V := hVeq.symm ▸ Finset.mem_insert_self v₁ {v₂}
      have hn1 : n v₁ = 2 := (Finset.mem_filter.mp hv1).2
      simpa [n] using hn1
    · by_cases hx1 : x = 1
      · subst hx1
        have hv2 : v₂ ∈ V := hVeq.symm ▸ Finset.mem_insert_of_mem (Finset.mem_singleton_self v₂)
        have hn2 : n v₂ = 2 := (Finset.mem_filter.mp hv2).2
        have h1v : 1 * (v₂ - v₁) + v₁ = v₂ := by ring
        rw [h1v]
        simpa [n] using hn2
      · have hnotV : x * (v₂ - v₁) + v₁ ∉ V := by
          rw [hVeq, Finset.mem_insert, Finset.mem_singleton]
          rintro (h | h)
          · have hmul : x * (v₂ - v₁) = 0 := by linear_combination h
            exact hx0 ((mul_eq_zero.mp hmul).resolve_right hdv)
          · have hmul : (x - 1) * (v₂ - v₁) = 0 := by linear_combination h
            exact hx1 (sub_eq_zero.mp ((mul_eq_zero.mp hmul).resolve_right hdv))
        have hne2 : n (x * (v₂ - v₁) + v₁) ≠ 2 :=
          fun h => hnotV (Finset.mem_filter.mpr ⟨Finset.mem_univ _, h⟩)
        have hle := hle2 (x * (v₂ - v₁) + v₁)
        by_cases hxw : x = w₁ ∨ x = w₂
        · have hxW₁ : x ∈ W₁ := by
            rw [hW₁eq, Finset.mem_insert, Finset.mem_singleton]; exact hxw
          have h0 := (Finset.mem_filter.mp hxW₁).2
          rw [card_fiber_map_xScale, hinv x] at h0
          simp [hx0, hx1, hxw, h0]
        · have hxnotW₁ : x ∉ W₁ := by
            rw [hW₁eq, Finset.mem_insert, Finset.mem_singleton]; exact hxw
          have hne0 : (fiber S₁ Prod.fst x).card ≠ 0 :=
            fun h => hxnotW₁ (Finset.mem_filter.mpr ⟨Finset.mem_univ _, h⟩)
          rw [card_fiber_map_xScale, hinv x] at hne0
          have h1val : n (x * (v₂ - v₁) + v₁) = 1 := by dsimp [n] at *; omega
          simp [hx0, hx1, hxw, n, h1val]
  have hw₁0 : w₁ ≠ 0 := by
    intro h; have h0 := (Finset.mem_filter.mp (hW₁eq.symm ▸ Finset.mem_insert_self w₁ {w₂})).2
    rw [hn₁ w₁, h] at h0; simp at h0
  have hw₁1 : w₁ ≠ 1 := by
    intro h; have h0 := (Finset.mem_filter.mp (hW₁eq.symm ▸ Finset.mem_insert_self w₁ {w₂})).2
    rw [hn₁ w₁, h] at h0; simp at h0
  have hw₂0 : w₂ ≠ 0 := by
    intro h
    have h0 := (Finset.mem_filter.mp (hW₁eq.symm ▸ Finset.mem_insert_of_mem (Finset.mem_singleton_self w₂))).2
    rw [hn₁ w₂, h] at h0; simp at h0
  have hw₂1 : w₂ ≠ 1 := by
    intro h
    have h0 := (Finset.mem_filter.mp (hW₁eq.symm ▸ Finset.mem_insert_of_mem (Finset.mem_singleton_self w₂))).2
    rw [hn₁ w₂, h] at h0; simp at h0
  have hconv : ∀ u : ZMod 7, u ≠ 0 →
      ∑ x : ZMod 7,
        (if x = 0 ∨ x = 1 then 2 else if x = w₁ ∨ x = w₂ then 0 else 1) *
        (if x - u = 0 ∨ x - u = 1 then 2 else if x - u = w₁ ∨ x - u = w₂ then 0 else 1) ≤ 7 := by
    intro u hu
    have hle := fiber_conv_le S₁ hSid₁ hu
    simpa only [hn₁] using hle
  have hcases := valid_empty_fibers_seven w₁ w₂ hw₁0 hw₁1 hw₂0 hw₂1 hwne hconv
  have reflect_elim : ∀ (a b : ZMod 7),
      (∀ x : ZMod 7, (fiber S₁ Prod.fst x).card =
        if x = 0 ∨ x = 1 then 2 else if x = a ∨ x = b then 0 else 1) →
      (a = 4 ∧ b = 6) ∨ (a = 3 ∧ b = 6) → False := by
    intro a b hab hpair
    have hm1 : (-1 : ZMod 7) ≠ 0 := zmod7_consts.2.2.2.1
    let eR := (xScaleEquiv7 (-1) hm1).toEquiv.trans (Equiv.addRight ((1 : ZMod 7), (0 : ZMod 7)))
    let S₂ := S₁.map eR.toEmbedding
    have hSid₂ : IsSidon S₂ := isSidon_map_addEquiv_add S₁ hSid₁ (xScaleEquiv7 (-1) hm1) (1, 0)
    have hback : ∀ x : ZMod 7, (-1 : ZMod 7) ^ 5 * (x - 1) = 1 - x := by
      intro x; ring
    rcases hpair with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · apply elim_caseA_seven S₂ hSid₂
      intro x
      rw [card_fiber_map_xScale, hback, hab]
      exact reflA_zmod7 x
    · apply elim_caseB_seven S₂ hSid₂
      intro x
      rw [card_fiber_map_xScale, hback, hab]
      exact reflB_zmod7 x
  rcases hcases with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ |
      ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
  · exact elim_caseA_seven S₁ hSid₁ hn₁
  · exact elim_caseA_seven S₁ hSid₁ (fun x => (hn₁ x).trans (swap_if_zmod7 2 4 x))
  · exact reflect_elim 4 6 hn₁ (Or.inl ⟨rfl, rfl⟩)
  · exact reflect_elim 4 6 (fun x => (hn₁ x).trans (swap_if_zmod7 4 6 x)) (Or.inl ⟨rfl, rfl⟩)
  · exact elim_caseB_seven S₁ hSid₁ hn₁
  · exact elim_caseB_seven S₁ hSid₁ (fun x => (hn₁ x).trans (swap_if_zmod7 2 5 x))
  · exact reflect_elim 3 6 hn₁ (Or.inr ⟨rfl, rfl⟩)
  · exact reflect_elim 3 6 (fun x => (hn₁ x).trans (swap_if_zmod7 3 6 x)) (Or.inr ⟨rfl, rfl⟩)

private theorem card_collSet_map_addEquiv (S : Finset (GroupPoints 7))
    (e : GroupPoints 7 ≃+ GroupPoints 7) :
    (collSet (S.map e.toEquiv.toEmbedding) Prod.fst).card =
      (collSet S (fun z => (e z).1)).card := by
  classical
  let f : (GroupPoints 7 × GroupPoints 7) ↪ (GroupPoints 7 × GroupPoints 7) :=
    ⟨fun p => (e p.1, e p.2), fun p q h =>
      Prod.ext (e.injective (congrArg Prod.fst h)) (e.injective (congrArg Prod.snd h))⟩
  have hmap : collSet (S.map e.toEquiv.toEmbedding) Prod.fst =
      (collSet S (fun z => (e z).1)).map f := by
    ext ⟨u, v⟩
    simp only [collSet, Finset.mem_filter, Finset.mem_offDiag, Finset.mem_map,
      Function.Embedding.coeFn_mk, f]
    constructor
    · rintro ⟨⟨⟨x, hx, rfl⟩, ⟨y, hy, rfl⟩, hne⟩, h1⟩
      exact ⟨(x, y), ⟨⟨hx, hy, fun h => hne (congrArg e h)⟩, h1⟩, rfl⟩
    · rintro ⟨⟨x, y⟩, ⟨⟨hx, hy, hne⟩, h1⟩, hpair⟩
      rcases Prod.mk.inj hpair with ⟨rfl, rfl⟩
      exact ⟨⟨⟨x, hx, rfl⟩, ⟨y, hy, rfl⟩, fun h => hne (e.injective h)⟩, h1⟩
  rw [hmap, Finset.card_map]

/-- Complete two-collision exclusion for `q = 7`: no nonzero scalar projection of a size-7
Sidon set in `(ZMod 7)²` has exactly `4` ordered collisions. -/
theorem no_four_collisions_seven [Fact (Nat.Prime 7)] (S : Finset (GroupPoints 7))
    (hcard : S.card = 7) (hSid : IsSidon S) (a b : ZMod 7) (hab : a ≠ 0 ∨ b ≠ 0) :
    (collSet S (fun z => a * z.1 + b * z.2)).card ≠ 4 := by
  intro h4
  by_cases ha : a = 0
  · have hb : b ≠ 0 := hab.resolve_left (by simp [ha])
    let e := (AddEquiv.prodComm : GroupPoints 7 ≃+ GroupPoints 7).trans (coordsWithFirst7 b 0 hb)
    have hSid' : IsSidon (S.map e.toEquiv.toEmbedding) := isSidon_map_addEquiv S hSid e
    have h4' : (collSet (S.map e.toEquiv.toEmbedding) Prod.fst).card = 4 := by
      rw [card_collSet_map_addEquiv]
      simpa [e, coordsWithFirst7, ha] using h4
    exact no_four_x_collisions_seven (S.map e.toEquiv.toEmbedding) (by simpa using hcard) hSid' h4'
  · let e := coordsWithFirst7 a b ha
    have hSid' : IsSidon (S.map e.toEquiv.toEmbedding) := isSidon_map_addEquiv S hSid e
    have h4' : (collSet (S.map e.toEquiv.toEmbedding) Prod.fst).card = 4 := by
      rw [card_collSet_map_addEquiv]
      simpa [e, coordsWithFirst7] using h4
    exact no_four_x_collisions_seven (S.map e.toEquiv.toEmbedding) (by simpa using hcard) hSid' h4'

end PrimeSeven

theorem main : H1 → H2 → OMA.R_arxiv_2107_05744_R3.H1 := by
  intro hTwo hMid q inst hq5 S hcard hSid
  obtain ⟨a, b, hab, hle⟩ := exists_sparse_direction hq5 S hcard
  refine ⟨a, b, hab, atMostOne_of_card_collSet_le_two S _ ?_⟩
  have hev := even_card_collSet S (fun z => a * z.1 + b * z.2)
  rcases eq_or_lt_of_le hq5 with rfl | hgt5
  · omega
  · have hq7 : 7 ≤ q := by
      have hne6 : q ≠ 6 := fun h => (by decide : ¬ Nat.Prime 6) (h ▸ inst.out)
      omega
    rcases eq_or_lt_of_le hq7 with rfl | hgt7
    · have hne4 := no_four_collisions_seven S hcard hSid a b hab
      rcases hev with ⟨k, hk⟩
      omega
    · have hq11 : 11 ≤ q := by
        have hne8 : q ≠ 8 := fun h => (by decide : ¬ Nat.Prime 8) (h ▸ inst.out)
        have hne9 : q ≠ 9 := fun h => (by decide : ¬ Nat.Prime 9) (h ▸ inst.out)
        have hne10 : q ≠ 10 := fun h => (by decide : ¬ Nat.Prime 10) (h ▸ inst.out)
        omega
      have hne4 : (collSet S (fun z => a * z.1 + b * z.2)).card ≠ 4 :=
        hTwo q hq11 S hcard hSid a b hab
      have hnotMid : ¬ (6 ≤ (collSet S (fun z => a * z.1 + b * z.2)).card ∧
          (collSet S (fun z => a * z.1 + b * z.2)).card ≤ q - 3) :=
        hMid q hq11 S hcard hSid a b hab
      rcases hev with ⟨k, hk⟩
      omega

end OMA.R_arxiv_2107_05744_R3_H1_R1
