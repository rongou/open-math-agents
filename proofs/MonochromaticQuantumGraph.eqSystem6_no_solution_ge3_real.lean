import FormalConjectures.Paper.MonochromaticQuantumGraph
import Mathlib

/-!
Ultra-compact proof of the Krenn-Gu monochromatic quantum graph conjecture for all even N >= 6
and D >= 3 over C (and R).

Architecture:
1. Perfect-matching Hafnians (`haf`) and shifted Hafnians (`sHaf`) over any commutative ring,
   with exact multilinearity, block factorization, vertex expansion, pderiv rule, and `pmSumN` link.
2. Master O(2) replica invariance for the signed binary pairing of two shifted Hafnians.
3. Step 1: Vanishing of all higher odd binary responses (via odd-size rotation + 45-degree rigidity).
4. Step 2: Color-diagonality of edge weights (via omitted-pair 45-degree rotation + symmetric cofactor inversion).
5. Step 3: Endpoint identity `W_{p,q}^{(b)} * cofactor(b,p,q) = 1` (via O(2)-covariant 2x2 matrix normal form
   and isotropic-vector ODE `i f'(t) = s (d f(t) - 1)`).
6. Step 4: Combinatorial contradiction for three perfect matchings on N >= 6 vertices.
-/

namespace OMA_MQG

open Finset Function MonochromaticQuantumGraph
open scoped BigOperators

/- Section 1: Matchings, Hafnians, Shifted Hafnians, and `pmSumN` -/

section Hafnian

structure Matching (α : Type*) where
  partner : α → α
  invol : ∀ x, partner (partner x) = x
  ne_self : ∀ x, partner x ≠ x

lemma Matching.ext {α : Type*} {M₁ M₂ : Matching α} (h : M₁.partner = M₂.partner) : M₁ = M₂ := by
  cases M₁; cases M₂; cases h; rfl

lemma Matching.partner_injective {α : Type*} : Injective (Matching.partner (α := α)) :=
  fun _ _ h ↦ Matching.ext h

noncomputable instance {α : Type*} [Finite α] : Fintype (Matching α) :=
  have : Finite (Matching α) := Finite.of_injective Matching.partner Matching.partner_injective
  Fintype.ofFinite (Matching α)

def Matching.edges {α : Type*} [Fintype α] [DecidableEq α] (M : Matching α) : Finset (Sym2 α) :=
  univ.image (fun x ↦ s(x, M.partner x))

lemma Matching.mem_edges_self {α : Type*} [Fintype α] [DecidableEq α] (M : Matching α) (x : α) :
    s(x, M.partner x) ∈ M.edges := mem_image.mpr ⟨x, mem_univ x, rfl⟩

lemma Matching.not_mem_of_mem_erase {α : Type*} [Fintype α] [DecidableEq α] (M : Matching α)
    {x : α} {e : Sym2 α} (he : e ∈ M.edges.erase s(x, M.partner x)) : x ∉ e := by
  obtain ⟨hne, hmem⟩ := mem_erase.mp he
  obtain ⟨y, -, rfl⟩ := mem_image.mp hmem
  intro hx
  rcases Sym2.mem_iff.mp hx with rfl | rfl
  · exact hne rfl
  · exact hne (by rw [M.invol, Sym2.eq_swap])

def Matching.congr {α β : Type*} (e : α ≃ β) : Matching α ≃ Matching β where
  toFun M := ⟨fun b ↦ e (M.partner (e.symm b)), fun b ↦ by simp [M.invol],
    fun b h ↦ M.ne_self (e.symm b) (by simpa using congrArg e.symm h)⟩
  invFun M := ⟨fun a ↦ e.symm (M.partner (e a)), fun a ↦ by simp [M.invol],
    fun a h ↦ M.ne_self (e a) (by simpa using congrArg e h)⟩
  left_inv M := Matching.ext (funext fun a ↦ by simp)
  right_inv M := Matching.ext (funext fun b ↦ by simp)

lemma Matching.edges_congr {α β : Type*} [Fintype α] [DecidableEq α] [Fintype β] [DecidableEq β]
    (e : α ≃ β) (M : Matching α) :
    (M.congr e).edges = M.edges.image (Sym2.map e) := by
  ext s; simp only [Matching.edges, mem_image, mem_univ, true_and, Matching.congr]
  constructor
  · rintro ⟨b, rfl⟩; exact ⟨s(e.symm b, M.partner (e.symm b)), ⟨e.symm b, rfl⟩, by simp⟩
  · rintro ⟨_, ⟨a, rfl⟩, rfl⟩; exact ⟨e a, by simp⟩

noncomputable def matchWeight {α R : Type*} [Fintype α] [DecidableEq α] [CommRing R]
    (B : α → α → R) (hB : ∀ x y, B x y = B y x) (M : Matching α) : R :=
  ∏ e ∈ M.edges, Sym2.lift ⟨B, hB⟩ e

noncomputable def haf {α R : Type*} [Fintype α] [DecidableEq α] [CommRing R]
    (B : α → α → R) (hB : ∀ x y, B x y = B y x) : R :=
  ∑ M : Matching α, matchWeight B hB M

lemma map_haf {α R S : Type*} [Fintype α] [DecidableEq α] [CommRing R] [CommRing S]
    (f : R →+* S) (B : α → α → R) (hB : ∀ x y, B x y = B y x) :
    f (haf B hB) = haf (fun x y ↦ f (B x y)) (fun x y ↦ congrArg f (hB x y)) := by
  simp only [haf, matchWeight, map_sum, map_prod]
  refine sum_congr rfl fun M _ ↦ prod_congr rfl fun e _ ↦ ?_
  induction e using Sym2.ind with | _ x y => simp

lemma haf_congr {α β R : Type*} [Fintype α] [DecidableEq α] [Fintype β] [DecidableEq β] [CommRing R]
    (e : α ≃ β) (B : β → β → R) (hB : ∀ x y, B x y = B y x) :
    haf (fun x y ↦ B (e x) (e y)) (fun _ _ ↦ hB _ _) = haf B hB := by
  unfold haf
  refine Fintype.sum_equiv (Matching.congr e) _ _ fun M ↦ ?_
  unfold matchWeight
  rw [Matching.edges_congr, prod_image (fun _ _ _ _ h ↦ Sym2.map.injective e.injective h)]
  refine prod_congr rfl fun s _ ↦ ?_
  induction s using Sym2.ind with | _ x y => simp

lemma haf_empty {α R : Type*} [Fintype α] [DecidableEq α] [IsEmpty α] [CommRing R]
    (B : α → α → R) (hB : ∀ x y, B x y = B y x) : haf B hB = 1 := by
  have : Unique (Matching α) :=
    ⟨⟨⟨isEmptyElim, isEmptyElim, isEmptyElim⟩⟩, fun M ↦ Matching.ext (funext isEmptyElim)⟩
  simp [haf, matchWeight, Matching.edges]

lemma haf_odd_eq_zero {α R : Type*} [Fintype α] [DecidableEq α] [CommRing R]
    (hodd : Odd (Fintype.card α)) (B : α → α → R) (hB : ∀ x y, B x y = B y x) : haf B hB = 0 := by
  have : IsEmpty (Matching α) := ⟨fun M ↦ by
    have hev : Even (Fintype.card α) := by
      have hcard : Fintype.card α = ∑ _e ∈ M.edges, 2 := by
        have hpart : (univ : Finset α) = M.edges.biUnion (fun e ↦ univ.filter (fun x ↦ x ∈ e)) := by
          ext x; simp only [mem_univ, mem_biUnion, mem_filter, true_and, true_iff]
          exact ⟨s(x, M.partner x), M.mem_edges_self x, Sym2.mem_mk_left x _⟩
        have hdisj : Set.PairwiseDisjoint (M.edges : Set (Sym2 α)) (fun e ↦ univ.filter (fun x ↦ x ∈ e)) := by
          intro e₁ he₁ e₂ he₂ hne
          rw [onFun, disjoint_left]; intro x hx₁ hx₂
          have h1 : e₁ = s(x, M.partner x) := by
            by_contra h1ne; exact M.not_mem_of_mem_erase (mem_erase.mpr ⟨h1ne, he₁⟩) (mem_filter.mp hx₁).2
          have h2 : e₂ = s(x, M.partner x) := by
            by_contra h2ne; exact M.not_mem_of_mem_erase (mem_erase.mpr ⟨h2ne, he₂⟩) (mem_filter.mp hx₂).2
          exact hne (h1.trans h2.symm)
        rw [← card_univ, hpart, card_biUnion hdisj]
        refine sum_congr rfl fun e he ↦ ?_
        obtain ⟨y, -, rfl⟩ := mem_image.mp he
        have hset : univ.filter (fun x ↦ x ∈ s(y, M.partner y)) = {y, M.partner y} := by
          ext x; simp [Sym2.mem_iff]
        rw [hset, card_pair (M.ne_self y).symm]
      rw [hcard, sum_const, smul_eq_mul]; exact ⟨M.edges.card, by ring⟩
    exact Nat.not_even_iff_odd.mpr hodd hev⟩
  simp [haf]

lemma haf_update_linear {α E R : Type*} [Fintype α] [DecidableEq α] [CommRing R]
    [AddCommGroup E] [Module R E] (β : E →ₗ[R] E →ₗ[R] R) (hβ : ∀ x y, β x y = β y x)
    (v : α → E) (i₀ : α) (c₁ c₂ : R) (w₁ w₂ : E) :
    haf (fun i j ↦ β (update v i₀ (c₁ • w₁ + c₂ • w₂) i) (update v i₀ (c₁ • w₁ + c₂ • w₂) j)) (fun _ _ ↦ hβ _ _) =
      c₁ * haf (fun i j ↦ β (update v i₀ w₁ i) (update v i₀ w₁ j)) (fun _ _ ↦ hβ _ _) +
      c₂ * haf (fun i j ↦ β (update v i₀ w₂ i) (update v i₀ w₂ j)) (fun _ _ ↦ hβ _ _) := by
  unfold haf; rw [mul_sum, mul_sum, ← sum_add_distrib]
  refine sum_congr rfl fun M _ ↦ ?_
  have hsplit (w : E) : matchWeight (fun i j ↦ β (update v i₀ w i) (update v i₀ w j)) (fun _ _ ↦ hβ _ _) M =
      β w (v (M.partner i₀)) * ∏ e ∈ M.edges.erase s(i₀, M.partner i₀), Sym2.lift ⟨fun i j ↦ β (v i) (v j), fun _ _ ↦ hβ _ _⟩ e := by
    unfold matchWeight
    rw [← mul_prod_erase _ _ (M.mem_edges_self i₀), Sym2.lift_mk]
    dsimp only; rw [update_self, update_of_ne (M.ne_self i₀)]
    congr 1; refine prod_congr rfl fun e he ↦ ?_
    have hnot := M.not_mem_of_mem_erase he
    induction e using Sym2.ind with
    | _ x y =>
      have hx : x ≠ i₀ := fun h ↦ hnot (h ▸ Sym2.mem_mk_left _ _)
      have hy : y ≠ i₀ := fun h ↦ hnot (h ▸ Sym2.mem_mk_right _ _)
      simp [update_of_ne hx, update_of_ne hy]
  rw [hsplit (c₁ • w₁ + c₂ • w₂), hsplit w₁, hsplit w₂, map_add, map_smul, map_smul,
    LinearMap.add_apply, LinearMap.smul_apply, LinearMap.smul_apply, smul_eq_mul, smul_eq_mul]; ring

lemma haf_sum_block {α γ R : Type*} [Fintype α] [DecidableEq α] [Fintype γ] [DecidableEq γ] [CommRing R]
    (B : (α ⊕ γ) → (α ⊕ γ) → R) (hB : ∀ x y, B x y = B y x)
    (hcross : ∀ a c, B (Sum.inl a) (Sum.inr c) = 0) :
    haf B hB = haf (fun a₁ a₂ ↦ B (Sum.inl a₁) (Sum.inl a₂)) (fun _ _ ↦ hB _ _) *
      haf (fun c₁ c₂ ↦ B (Sum.inr c₁) (Sum.inr c₂)) (fun _ _ ↦ hB _ _) := by
  classical
  let emb : Matching α × Matching γ → Matching (α ⊕ γ) := fun ⟨M₁, M₂⟩ ↦
    ⟨Sum.map M₁.partner M₂.partner,
      fun x ↦ by cases x <;> simp [M₁.invol, M₂.invol],
      fun x h ↦ by cases x with
        | inl a => exact M₁.ne_self a (by simpa using h)
        | inr c => exact M₂.ne_self c (by simpa using h)⟩
  have hemb_inj : Injective emb := fun ⟨M₁, M₂⟩ ⟨N₁, N₂⟩ h ↦ by
    have hp := congrArg Matching.partner h
    exact Prod.ext (Matching.ext (funext fun a ↦ by simpa [emb] using congrFun hp (Sum.inl a)))
      (Matching.ext (funext fun c ↦ by simpa [emb] using congrFun hp (Sum.inr c)))
  have hwt (P : Matching α × Matching γ) : matchWeight B hB (emb P) =
      matchWeight (fun a₁ a₂ ↦ B (Sum.inl a₁) (Sum.inl a₂)) (fun _ _ ↦ hB _ _) P.1 *
      matchWeight (fun c₁ c₂ ↦ B (Sum.inr c₁) (Sum.inr c₂)) (fun _ _ ↦ hB _ _) P.2 := by
    rcases P with ⟨M₁, M₂⟩
    have hedges : (emb (M₁, M₂)).edges = M₁.edges.image (Sym2.map Sum.inl) ∪ M₂.edges.image (Sym2.map Sum.inr) := by
      ext s; simp only [Matching.edges, mem_image, mem_union, mem_univ, true_and, emb]
      constructor
      · rintro ⟨x, rfl⟩; cases x with
        | inl a => left; exact ⟨s(a, M₁.partner a), ⟨a, rfl⟩, rfl⟩
        | inr c => right; exact ⟨s(c, M₂.partner c), ⟨c, rfl⟩, rfl⟩
      · rintro (⟨_, ⟨a, rfl⟩, rfl⟩ | ⟨_, ⟨c, rfl⟩, rfl⟩)
        · exact ⟨Sum.inl a, rfl⟩
        · exact ⟨Sum.inr c, rfl⟩
    have hdisj : Disjoint (M₁.edges.image (Sym2.map Sum.inl)) (M₂.edges.image (Sym2.map Sum.inr)) := by
      rw [disjoint_left]; intro s hs₁ hs₂
      obtain ⟨e₁, -, rfl⟩ := mem_image.mp hs₁; obtain ⟨e₂, -, h2⟩ := mem_image.mp hs₂
      induction e₁ using Sym2.ind with | _ a₁ a₂ =>
      induction e₂ using Sym2.ind with | _ c₁ c₂ =>
        simp only [Sym2.map_mk] at h2
        have : Sum.inl a₁ ∈ s(Sum.inr c₁, Sum.inr c₂) := h2.symm ▸ Sym2.mem_mk_left _ _
        simp [Sym2.mem_iff] at this
    unfold matchWeight
    rw [hedges, prod_union hdisj,
      prod_image (fun _ _ _ _ h ↦ Sym2.map.injective Sum.inl_injective h),
      prod_image (fun _ _ _ _ h ↦ Sym2.map.injective Sum.inr_injective h)]
    congr 1
    · refine prod_congr rfl fun e _ ↦ ?_; induction e using Sym2.ind with | _ a₁ a₂ => simp
    · refine prod_congr rfl fun e _ ↦ ?_; induction e using Sym2.ind with | _ c₁ c₂ => simp
  unfold haf; rw [sum_mul_sum, ← Fintype.sum_prod_type']
  symm
  calc ∑ P : Matching α × Matching γ,
        matchWeight (fun a₁ a₂ ↦ B (Sum.inl a₁) (Sum.inl a₂)) (fun _ _ ↦ hB _ _) P.1 *
        matchWeight (fun c₁ c₂ ↦ B (Sum.inr c₁) (Sum.inr c₂)) (fun _ _ ↦ hB _ _) P.2
      = ∑ P : Matching α × Matching γ, matchWeight B hB (emb P) := sum_congr rfl fun P _ ↦ (hwt P).symm
    _ = ∑ M ∈ univ.image emb, matchWeight B hB M := (sum_image (fun _ _ _ _ h ↦ hemb_inj h)).symm
    _ = ∑ M : Matching (α ⊕ γ), matchWeight B hB M := by
        refine sum_subset (subset_univ _) fun M _ hM ↦ ?_
        by_cases hleft : ∀ a, ∃ b, M.partner (Sum.inl a) = Sum.inl b
        · exfalso; apply hM; rw [mem_image]
          have hright (c : γ) : ∃ d, M.partner (Sum.inr c) = Sum.inr d := by
            cases hp : M.partner (Sum.inr c) with
            | inr d => exact ⟨d, rfl⟩
            | inl a =>
              obtain ⟨b, hb⟩ := hleft a
              have hi := M.invol (Sum.inr c); rw [hp, hb] at hi; cases hi
          choose p₁ hp₁ using hleft
          choose p₂ hp₂ using hright
          let M₁ : Matching α := ⟨p₁,
            fun a ↦ Sum.inl.inj (by rw [← hp₁, ← hp₁, M.invol]),
            fun a h ↦ M.ne_self (Sum.inl a) (by rw [hp₁, h])⟩
          let M₂ : Matching γ := ⟨p₂,
            fun c ↦ Sum.inr.inj (by rw [← hp₂, ← hp₂, M.invol]),
            fun c h ↦ M.ne_self (Sum.inr c) (by rw [hp₂, h])⟩
          refine ⟨(M₁, M₂), mem_univ _, Matching.ext (funext fun x ↦ ?_)⟩
          cases x with
          | inl a => exact (hp₁ a).symm
          | inr c => exact (hp₂ c).symm
        · push Not at hleft; obtain ⟨a, ha⟩ := hleft
          cases hp : M.partner (Sum.inl a) with
          | inl b => exact False.elim (ha b hp)
          | inr c =>
            refine prod_eq_zero (hp ▸ M.mem_edges_self (Sum.inl a)) ?_
            simp [hcross a c]

lemma haf_expand_at {α R : Type*} [Fintype α] [DecidableEq α] [CommRing R]
    (B : α → α → R) (hB : ∀ x y, B x y = B y x) (q : α) :
    haf B hB = ∑ r ∈ univ.erase q, B q r *
      haf (fun (x y : {z : α // z ≠ q ∧ z ≠ r}) ↦ B x.1 y.1) (fun _ _ ↦ hB _ _) := by
  classical
  have hfiber : haf B hB = ∑ r ∈ univ.erase q, ∑ M ∈ univ.filter (fun M : Matching α ↦ M.partner q = r),
      matchWeight B hB M := by
    unfold haf
    rw [← sum_fiberwise_of_maps_to (g := fun M : Matching α ↦ M.partner q) (t := univ.erase q)
      (fun M _ ↦ mem_erase.mpr ⟨M.ne_self q, mem_univ _⟩)]
  rw [hfiber]
  refine sum_congr rfl fun r hr ↦ ?_
  have hrq : r ≠ q := (mem_erase.mp hr).1
  let fM (M' : Matching {z : α // z ≠ q ∧ z ≠ r}) (x : α) : α :=
    if hx : x = q then r else if hxr : x = r then q else (M'.partner ⟨x, hx, hxr⟩).1
  let liftM : Matching {z : α // z ≠ q ∧ z ≠ r} → Matching α := fun M' ↦
    ⟨fM M',
      fun x ↦ by
        dsimp only [fM]
        by_cases hx : x = q
        · subst hx; simp [hrq]
        · by_cases hxr : x = r
          · subst hxr; simp [hx]
          · have h2 := (M'.partner ⟨x, hx, hxr⟩).2
            simp [hx, hxr, h2.1, h2.2, M'.invol]
      , fun x h ↦ by
        dsimp only [fM] at h
        by_cases hx : x = q
        · rw [dif_pos hx] at h; exact hrq (h.trans hx)
        · by_cases hxr : x = r
          · rw [dif_neg hx, dif_pos hxr] at h; exact hrq.symm (h.trans hxr)
          · rw [dif_neg hx, dif_neg hxr] at h; exact M'.ne_self ⟨x, hx, hxr⟩ (Subtype.ext h)⟩
  have hlift_inj : Injective liftM := fun M₁ M₂ h ↦ by
    have hp := congrArg Matching.partner h
    refine Matching.ext (funext fun ⟨x, hx, hxr⟩ ↦ Subtype.ext ?_)
    simpa [liftM, fM, hx, hxr] using congrFun hp x
  have hlift_wt (M' : Matching {z : α // z ≠ q ∧ z ≠ r}) :
      matchWeight B hB (liftM M') = B q r *
        matchWeight (fun (x y : {z : α // z ≠ q ∧ z ≠ r}) ↦ B x.1 y.1) (fun _ _ ↦ hB _ _) M' := by
    have hq_eq : (liftM M').partner q = r := by simp [liftM, fM]
    have hr_eq : (liftM M').partner r = q := by simp [liftM, fM, hrq]
    have hedges : (liftM M').edges.erase s(q, r) = M'.edges.image (Sym2.map Subtype.val) := by
      ext s; simp only [mem_erase, Matching.edges, mem_image, mem_univ, true_and]
      constructor
      · rintro ⟨hne, x, rfl⟩
        by_cases hx : x = q
        · subst x; exfalso; exact hne (by rw [hq_eq])
        by_cases hxr : x = r
        · subst x; exfalso; exact hne (by rw [hr_eq, Sym2.eq_swap])
        refine ⟨s(⟨x, hx, hxr⟩, M'.partner ⟨x, hx, hxr⟩), ⟨⟨x, hx, hxr⟩, rfl⟩, ?_⟩
        simp [liftM, fM, hx, hxr]
      · rintro ⟨_, ⟨⟨x, hx, hxr⟩, rfl⟩, rfl⟩
        refine ⟨fun h ↦ ?_, x, by simp [liftM, fM, hx, hxr]⟩
        have hmem : x ∈ s(q, r) := h ▸ Sym2.mem_mk_left _ _
        rcases Sym2.mem_iff.mp hmem with rfl | rfl <;> contradiction
    unfold matchWeight
    rw [← mul_prod_erase _ _ (hq_eq ▸ (liftM M').mem_edges_self q), Sym2.lift_mk, hedges,
      prod_image (fun _ _ _ _ h ↦ Sym2.map.injective Subtype.val_injective h)]
    congr 1; refine prod_congr rfl fun e _ ↦ ?_
    induction e using Sym2.ind with | _ x y => simp
  unfold haf; rw [mul_sum]; symm
  calc ∑ M' : Matching {z : α // z ≠ q ∧ z ≠ r},
        B q r * matchWeight (fun (x y : {z : α // z ≠ q ∧ z ≠ r}) ↦ B x.1 y.1) (fun _ _ ↦ hB _ _) M'
      = ∑ M' : Matching {z : α // z ≠ q ∧ z ≠ r}, matchWeight B hB (liftM M') := sum_congr rfl fun M' _ ↦ (hlift_wt M').symm
    _ = ∑ M ∈ univ.image liftM, matchWeight B hB M := (sum_image (fun _ _ _ _ h ↦ hlift_inj h)).symm
    _ = ∑ M ∈ univ.filter (fun M : Matching α ↦ M.partner q = r), matchWeight B hB M := by
        refine sum_congr ?_ fun _ _ ↦ rfl
        ext M; simp only [mem_image, mem_univ, true_and, mem_filter]
        constructor
        · rintro ⟨M', rfl⟩; simp [liftM, fM]
        · intro hM
          let M' : Matching {z : α // z ≠ q ∧ z ≠ r} :=
            ⟨fun ⟨x, hx, hxr⟩ ↦ ⟨M.partner x, fun h ↦ hxr (by rw [← hM, ← h, M.invol]),
                fun h ↦ hx (by rw [← M.invol q, hM, ← h, M.invol])⟩,
              fun ⟨x, hx, hxr⟩ ↦ Subtype.ext (M.invol x),
              fun ⟨x, hx, hxr⟩ h ↦ M.ne_self x (congrArg Subtype.val h)⟩
          refine ⟨M', Matching.ext (funext fun x ↦ ?_)⟩
          dsimp only [liftM, fM, M']; split_ifs with hx hxr
          · subst hx; exact hM.symm
          · subst hxr; rw [← hM, M.invol]
          · rfl

/- Connection to `pmSumN` -/

def edgeMatrix {N D : ℕ} {R : Type} [CommRing R] (W : WeightsN N D R)
    (z t : V N × Fin D) : R :=
  if z.1 < t.1 then W (mkEdge z.1 t.1 z.2 t.2)
  else if t.1 < z.1 then W (mkEdge t.1 z.1 t.2 z.2)
  else 0

lemma edgeMatrix_symm {N D : ℕ} {R : Type} [CommRing R] (W : WeightsN N D R) (z t : V N × Fin D) :
    edgeMatrix W z t = edgeMatrix W t z := by
  unfold edgeMatrix
  rcases lt_trichotomy z.1 t.1 with h | h | h
  · simp [h, not_lt.mpr h.le]
  · simp [h]
  · simp [h, not_lt.mpr h.le]

lemma edgeMatrix_same {N D : ℕ} {R : Type} [CommRing R] (W : WeightsN N D R) (v : V N) (i j : Fin D) :
    edgeMatrix W (v, i) (v, j) = 0 := by simp [edgeMatrix]

lemma edgeMatrix_lt {N D : ℕ} {R : Type} [CommRing R] (W : WeightsN N D R) {u v : V N} (h : u < v)
    (i j : Fin D) : edgeMatrix W (u, i) (v, j) = W (mkEdge u v i j) := by simp [edgeMatrix, h]

lemma vertices_pairwise_lt : ∀ n : ℕ, (vertices n).Pairwise (· < ·)
  | 0 => List.Pairwise.nil
  | n + 1 => by
    simp only [vertices, List.pairwise_cons, List.mem_map, forall_exists_index, and_imp,
      forall_apply_eq_imp_iff₂]
    refine ⟨fun a _ ↦ Fin.succ_pos a, (vertices_pairwise_lt n).map Fin.succ fun _ _ h ↦ Fin.succ_lt_succ_iff.mpr h⟩

lemma mem_vertices : ∀ {n : ℕ} (v : V n), v ∈ vertices n
  | 0, v => Fin.elim0 v
  | n + 1, v => by
    refine Fin.cases (by simp [vertices]) (fun i ↦ ?_) v
    simp only [vertices, List.mem_cons, List.mem_map]
    exact Or.inr ⟨i, mem_vertices i, rfl⟩

lemma allEqual_iff_const {N D : ℕ} (hN : 0 < N) (ι : V N → Fin D) :
    allEqual ι ↔ ∃ c : Fin D, ∀ v : V N, ι v = c := by
  have hchain : ∀ (L : List (V N)), List.IsChain (fun v w ↦ ι v = ι w) L ↔
      ∀ v ∈ L, ∀ w ∈ L, ι v = ι w := fun L ↦ by
    induction L with
    | nil => simp
    | cons a t ih =>
      rcases t with _ | ⟨b, t'⟩
      · simp
      · rw [List.isChain_cons_cons, ih]
        constructor
        · rintro ⟨hab, ht⟩ v hv w hw
          rcases List.mem_cons.mp hv with rfl | hv' <;> rcases List.mem_cons.mp hw with rfl | hw'
          · rfl
          · exact hab.trans (ht b (List.mem_cons_self ..) w hw')
          · exact (ht v hv' b (List.mem_cons_self ..)).trans hab.symm
          · exact ht v hv' w hw'
        · intro h
          exact ⟨h a (List.mem_cons_self ..) b (List.mem_cons_of_mem _ (List.mem_cons_self ..)),
            fun v hv w hw ↦ h v (List.mem_cons_of_mem _ hv) w (List.mem_cons_of_mem _ hw)⟩
  unfold allEqual allEqualList; rw [hchain]
  constructor
  · intro h; exact ⟨ι ⟨0, hN⟩, fun v ↦ h v (mem_vertices v) ⟨0, hN⟩ (mem_vertices _)⟩
  · rintro ⟨c, hc⟩ v _ w _; rw [hc v, hc w]

lemma pmSumListAux_eq_haf {N D : ℕ} {R : Type} [CommRing R] (W : WeightsN N D R) (ι : V N → Fin D) :
    ∀ (n : ℕ) (L : List (V N)), L.length = n → L.Pairwise (· < ·) →
      pmSumListAux W ι n L =
        haf (fun (x y : {v : V N // v ∈ L}) ↦ edgeMatrix W (x.1, ι x.1) (y.1, ι y.1))
          (fun _ _ ↦ edgeMatrix_symm W _ _) := by
  intro n
  induction n using Nat.strong_induction_on with
  | h n ih =>
    intro L hlen hpw
    rcases L with _ | ⟨v, vs⟩
    · simp only [List.length_nil] at hlen; subst hlen
      have : IsEmpty {v : V N // v ∈ ([] : List (V N))} := ⟨fun ⟨_, h⟩ ↦ by simp at h⟩
      rw [pmSumListAux, haf_empty]
    · rcases vs with _ | ⟨u₀, rest⟩
      · simp only [List.length_singleton] at hlen; subst hlen
        have hodd : Odd (Fintype.card {x : V N // x ∈ [v]}) := by
          have h1 : Fintype.card {x : V N // x ∈ [v]} = 1 := by
            rw [Fintype.card_eq_one_iff]; exact ⟨⟨v, by simp⟩, fun ⟨x, hx⟩ ↦ Subtype.ext (by simpa using hx)⟩
          rw [h1]; exact odd_one
        rw [pmSumListAux, haf_odd_eq_zero hodd]
      · set vs := u₀ :: rest
        have hlen' : n = rest.length + 2 := by simpa [vs] using hlen.symm
        subst hlen'
        rw [pmSumListAux, haf_expand_at _ _ ⟨v, by simp⟩]
        swap; · simp [vs]
        have hv_lt : ∀ w ∈ vs, v < w := (List.pairwise_cons.mp hpw).1
        have hvs_pw : vs.Pairwise (· < ·) := (List.pairwise_cons.mp hpw).2
        have hvs_nodup : vs.Nodup := hvs_pw.imp ne_of_lt
        have hv_not : v ∉ vs := fun h ↦ lt_irrefl v (hv_lt v h)
        have hsum_eq : (vs.map fun u ↦ W (mkEdge v u (ι v) (ι u)) * pmSumListAux W ι rest.length (vs.erase u)).sum =
            ∑ u ∈ vs.toFinset.attach, W (mkEdge v u.1 (ι v) (ι u.1)) * pmSumListAux W ι rest.length (vs.erase u.1) := by
          rw [← List.sum_toFinset _ hvs_nodup, ← sum_attach]
        rw [hsum_eq]
        refine sum_nbij' (fun u ↦ ⟨u.1, List.mem_cons_of_mem v (List.mem_toFinset.mp u.2)⟩)
          (fun r ↦ if hr : r.1 ∈ vs then ⟨r.1, List.mem_toFinset.mpr hr⟩ else ⟨u₀, by simp [vs]⟩)
          (fun u _ ↦ mem_erase.mpr ⟨fun h ↦ by
            have hu : u.1 = v := congrArg Subtype.val h
            exact hv_not (hu ▸ List.mem_toFinset.mp u.2), mem_univ _⟩)
          (fun _ _ ↦ mem_univ _)
          (fun u _ ↦ by simp [List.mem_toFinset.mp u.2])
          (fun r hr ↦ by
            have hrne : r.1 ≠ v := fun h ↦ (mem_erase.mp hr).1 (Subtype.ext h)
            have hrvs : r.1 ∈ vs := (List.mem_cons.mp r.2).resolve_left hrne
            simp [hrvs])
          (fun u _ ↦ ?_)
        have hu_mem : u.1 ∈ vs := List.mem_toFinset.mp u.2
        have herase_len : (vs.erase u.1).length = rest.length := by
          rw [List.length_erase_of_mem hu_mem]; simp [vs]
        have herase_pw : (vs.erase u.1).Pairwise (· < ·) := hvs_pw.sublist List.erase_sublist
        rw [edgeMatrix_lt W (hv_lt u.1 hu_mem), ih rest.length (by omega) (vs.erase u.1) herase_len herase_pw]
        congr 1
        let e : {x : V N // x ∈ vs.erase u.1} ≃
            {z : {w : V N // w ∈ v :: vs} // z ≠ ⟨v, List.mem_cons_self ..⟩ ∧ z ≠ ⟨u.1, List.mem_cons_of_mem v hu_mem⟩} :=
          { toFun := fun ⟨x, hx⟩ ↦ ⟨⟨x, List.mem_cons_of_mem v (List.mem_of_mem_erase hx)⟩,
              fun h ↦ by have hx' : x = v := congrArg Subtype.val h; exact hv_not (hx' ▸ List.mem_of_mem_erase hx),
              fun h ↦ by have hx' : x = u.1 := congrArg Subtype.val h; exact hvs_nodup.not_mem_erase (hx' ▸ hx)⟩
            invFun := fun ⟨⟨x, hx⟩, hxv, hxu⟩ ↦ ⟨x, (List.mem_erase_of_ne (fun h ↦ hxu (Subtype.ext h))).mpr
              ((List.mem_cons.mp hx).resolve_left (fun h ↦ hxv (Subtype.ext h)))⟩
            left_inv := fun ⟨_, _⟩ ↦ rfl
            right_inv := fun ⟨⟨_, _⟩, _, _⟩ ↦ rfl }
        exact haf_congr e (fun x y ↦ edgeMatrix W (x.1.1, ι x.1.1) (y.1.1, ι y.1.1)) (fun _ _ ↦ edgeMatrix_symm W _ _)

lemma pmSumN_eq_haf {N D : ℕ} {R : Type} [CommRing R] (W : WeightsN N D R) (ι : V N → Fin D) :
    pmSumN N D W ι = haf (fun (u v : V N) ↦ edgeMatrix W (u, ι u) (v, ι v)) (fun _ _ ↦ edgeMatrix_symm W _ _) := by
  unfold pmSumN pmSumList
  rw [pmSumListAux_eq_haf W ι _ _ rfl (vertices_pairwise_lt N)]
  let e : {v : V N // v ∈ vertices N} ≃ V N :=
    { toFun := Subtype.val, invFun := fun v ↦ ⟨v, mem_vertices v⟩,
      left_inv := fun ⟨_, _⟩ ↦ rfl, right_inv := fun _ ↦ rfl }
  exact haf_congr e (fun u v ↦ edgeMatrix W (u, ι u) (v, ι v)) (fun _ _ ↦ edgeMatrix_symm W _ _)

/- Shifted Hafnian `sHaf` -/

noncomputable def sHaf {ι E R : Type*} [Fintype ι] [DecidableEq ι] [CommRing R]
    [AddCommGroup E] [Module R E] (β : E →ₗ[R] E →ₗ[R] R) (hβ : ∀ x y, β x y = β y x)
    (u : ι → E × R) : R :=
  ∑ T : Finset ι, (∏ i ∈ T, (u i).2) *
    haf (fun (a b : {i : ι // i ∉ T}) ↦ β (u a.1).1 (u b.1).1) (fun _ _ ↦ hβ _ _)

lemma sHaf_congr {ι ι' E R : Type*} [Fintype ι] [DecidableEq ι] [Fintype ι'] [DecidableEq ι']
    [CommRing R] [AddCommGroup E] [Module R E] (β : E →ₗ[R] E →ₗ[R] R) (hβ : ∀ x y, β x y = β y x)
    (e : ι ≃ ι') (u : ι' → E × R) : sHaf β hβ (u ∘ e) = sHaf β hβ u := by
  unfold sHaf
  refine Fintype.sum_equiv (Equiv.finsetCongr e) _ _ fun T ↦ ?_
  congr 1
  · refine prod_nbij e (fun i hi ↦ by simp [hi]) (fun _ _ _ _ h ↦ e.injective h)
      (fun j hj ↦ ⟨e.symm j, by simpa using hj, by simp⟩) (fun _ _ ↦ rfl)
  · let e' : {i : ι // i ∉ T} ≃ {j : ι' // j ∉ Equiv.finsetCongr e T} :=
      { toFun := fun ⟨i, hi⟩ ↦ ⟨e i, by simpa using hi⟩
        invFun := fun ⟨j, hj⟩ ↦ ⟨e.symm j, by simpa using hj⟩
        left_inv := fun ⟨i, _⟩ ↦ Subtype.ext (e.symm_apply_apply i)
        right_inv := fun ⟨j, _⟩ ↦ Subtype.ext (e.apply_symm_apply j) }
    exact haf_congr e' (fun a b ↦ β (u a.1).1 (u b.1).1) (fun _ _ ↦ hβ _ _)

lemma sHaf_isometry {ι E F R : Type*} [Fintype ι] [DecidableEq ι] [CommRing R]
    [AddCommGroup E] [Module R E] [AddCommGroup F] [Module R F]
    (β : E →ₗ[R] E →ₗ[R] R) (hβ : ∀ x y, β x y = β y x)
    (γ : F →ₗ[R] F →ₗ[R] R) (hγ : ∀ x y, γ x y = γ y x)
    (Φ : E →ₗ[R] F) (hΦ : ∀ x y, γ (Φ x) (Φ y) = β x y) (u : ι → E × R) :
    sHaf γ hγ (fun i ↦ (Φ (u i).1, (u i).2)) = sHaf β hβ u := by
  unfold sHaf; refine sum_congr rfl fun T _ ↦ ?_; congr 1
  simp only [hΦ]

lemma sHaf_update_linear {ι E R : Type*} [Fintype ι] [DecidableEq ι] [CommRing R]
    [AddCommGroup E] [Module R E] (β : E →ₗ[R] E →ₗ[R] R) (hβ : ∀ x y, β x y = β y x)
    (u : ι → E × R) (i₀ : ι) (c₁ c₂ : R) (w₁ w₂ : E × R) :
    sHaf β hβ (update u i₀ (c₁ • w₁ + c₂ • w₂)) =
      c₁ * sHaf β hβ (update u i₀ w₁) + c₂ * sHaf β hβ (update u i₀ w₂) := by
  classical
  have hpart (w : E × R) : sHaf β hβ (update u i₀ w) =
      w.2 * ∑ T ∈ univ.filter (fun T : Finset ι ↦ i₀ ∉ T), (∏ i ∈ T, (u i).2) *
        haf (fun (a b : {i : ι // i ∉ insert i₀ T}) ↦ β (u a.1).1 (u b.1).1) (fun _ _ ↦ hβ _ _) +
      ∑ T ∈ univ.filter (fun T : Finset ι ↦ i₀ ∉ T), (∏ i ∈ T, (u i).2) *
        haf (fun (a b : {i : ι // i ∉ T}) ↦ β (update u i₀ w a.1).1 (update u i₀ w b.1).1) (fun _ _ ↦ hβ _ _) := by
    unfold sHaf
    rw [← sum_filter_add_sum_filter_not univ (fun T : Finset ι ↦ i₀ ∈ T)]
    congr 1
    · rw [mul_sum]
      refine sum_nbij' (fun T ↦ T.erase i₀) (fun T ↦ insert i₀ T)
        (fun T _ ↦ mem_filter.mpr ⟨mem_univ _, notMem_erase i₀ T⟩)
        (fun T _ ↦ mem_filter.mpr ⟨mem_univ _, mem_insert_self i₀ T⟩)
        (fun T hT ↦ insert_erase (mem_filter.mp hT).2)
        (fun T hT ↦ erase_insert (mem_filter.mp hT).2)
        (fun T hT ↦ ?_)
      have hiT : i₀ ∈ T := (mem_filter.mp hT).2
      rw [← mul_prod_erase _ _ hiT, update_self, mul_assoc]; congr 1; congr 1
      · refine prod_congr rfl fun i hi ↦ by rw [update_of_ne (mem_erase.mp hi).1]
      · let e : {i : ι // i ∉ T} ≃ {i : ι // i ∉ insert i₀ (T.erase i₀)} :=
          { toFun := fun ⟨i, hi⟩ ↦ ⟨i, by rwa [insert_erase hiT]⟩
            invFun := fun ⟨i, hi⟩ ↦ ⟨i, by rwa [insert_erase hiT] at hi⟩
            left_inv := fun ⟨_, _⟩ ↦ rfl, right_inv := fun ⟨_, _⟩ ↦ rfl }
        rw [← haf_congr e]
        congr 1; funext a b
        have ha : a.1 ≠ i₀ := fun h ↦ a.2 (h ▸ hiT)
        have hb : b.1 ≠ i₀ := fun h ↦ b.2 (h ▸ hiT)
        simp [e, update_of_ne ha, update_of_ne hb]
    · refine sum_congr rfl fun T hT ↦ ?_
      have hiT : i₀ ∉ T := (mem_filter.mp hT).2
      congr 1; refine prod_congr rfl fun i hi ↦ by rw [update_of_ne (by rintro rfl; exact hiT hi)]
  rw [hpart (c₁ • w₁ + c₂ • w₂), hpart w₁, hpart w₂]
  have h2 : ∑ T ∈ univ.filter (fun T : Finset ι ↦ i₀ ∉ T), (∏ i ∈ T, (u i).2) *
      haf (fun (a b : {i : ι // i ∉ T}) ↦ β (update u i₀ (c₁ • w₁ + c₂ • w₂) a.1).1
        (update u i₀ (c₁ • w₁ + c₂ • w₂) b.1).1) (fun _ _ ↦ hβ _ _) =
      c₁ * ∑ T ∈ univ.filter (fun T : Finset ι ↦ i₀ ∉ T), (∏ i ∈ T, (u i).2) *
        haf (fun (a b : {i : ι // i ∉ T}) ↦ β (update u i₀ w₁ a.1).1 (update u i₀ w₁ b.1).1) (fun _ _ ↦ hβ _ _) +
      c₂ * ∑ T ∈ univ.filter (fun T : Finset ι ↦ i₀ ∉ T), (∏ i ∈ T, (u i).2) *
        haf (fun (a b : {i : ι // i ∉ T}) ↦ β (update u i₀ w₂ a.1).1 (update u i₀ w₂ b.1).1) (fun _ _ ↦ hβ _ _) := by
    rw [mul_sum, mul_sum, ← sum_add_distrib]
    refine sum_congr rfl fun T hT ↦ ?_
    have hiT : i₀ ∉ T := (mem_filter.mp hT).2
    have hupd (w : E × R) : (fun a : {i : ι // i ∉ T} ↦ (update u i₀ w a.1).1) =
        update (fun a : {i : ι // i ∉ T} ↦ (u a.1).1) ⟨i₀, hiT⟩ w.1 := funext fun ⟨a, ha⟩ ↦ by
      by_cases h : a = i₀
      · subst h; simp
      · simp [update_of_ne h, update_of_ne (show (⟨a, ha⟩ : {i : ι // i ∉ T}) ≠ ⟨i₀, hiT⟩ from fun heq ↦ h (congrArg Subtype.val heq))]
    have hlin := haf_update_linear β hβ (fun a : {i : ι // i ∉ T} ↦ (u a.1).1) ⟨i₀, hiT⟩ c₁ c₂ w₁.1 w₂.1
    have hfst : c₁ • w₁.1 + c₂ • w₂.1 = (c₁ • w₁ + c₂ • w₂).1 := rfl
    rw [hfst, ← hupd (c₁ • w₁ + c₂ • w₂), ← hupd w₁, ← hupd w₂] at hlin
    rw [hlin]; ring
  rw [h2]
  have hsnd : (c₁ • w₁ + c₂ • w₂).2 = c₁ * w₁.2 + c₂ * w₂.2 := by simp [smul_eq_mul]
  rw [hsnd]; ring

lemma sHaf_block {ι E R : Type*} [Fintype ι] [DecidableEq ι] [CommRing R]
    [AddCommGroup E] [Module R E] (β : E →ₗ[R] E →ₗ[R] R) (hβ : ∀ x y, β x y = β y x)
    (u₁ u₂ : ι → E × R) :
    let β₂ : (E × E) →ₗ[R] (E × E) →ₗ[R] R :=
      { toFun := fun x ↦
          { toFun := fun y ↦ β x.1 y.1 + β x.2 y.2
            map_add' := fun _ _ ↦ by simp; ring
            map_smul' := fun _ _ ↦ by simp; ring }
        map_add' := fun _ _ ↦ LinearMap.ext fun _ ↦ by simp; ring
        map_smul' := fun _ _ ↦ LinearMap.ext fun _ ↦ by simp; ring }
    have hβ₂ : ∀ x y, β₂ x y = β₂ y x := fun x y ↦ by simp [β₂, hβ]
    sHaf β₂ hβ₂ (Sum.elim (fun i ↦ (((u₁ i).1, 0), (u₁ i).2)) (fun i ↦ ((0, (u₂ i).1), (u₂ i).2))) =
      sHaf β hβ u₁ * sHaf β hβ u₂ := by
  intro β₂ hβ₂
  classical
  let emb : Finset ι × Finset ι ≃ Finset (ι ⊕ ι) :=
    { toFun := fun ⟨T₁, T₂⟩ ↦ T₁.map ⟨Sum.inl, Sum.inl_injective⟩ ∪ T₂.map ⟨Sum.inr, Sum.inr_injective⟩
      invFun := fun T ↦ (univ.filter (fun i ↦ Sum.inl i ∈ T), univ.filter (fun i ↦ Sum.inr i ∈ T))
      left_inv := fun ⟨T₁, T₂⟩ ↦ Prod.ext (by ext i; simp) (by ext i; simp)
      right_inv := fun T ↦ by ext x; cases x <;> simp }
  unfold sHaf; rw [sum_mul_sum, ← Fintype.sum_prod_type']
  refine (Fintype.sum_equiv emb _ _ fun ⟨T₁, T₂⟩ ↦ ?_).symm
  have hdisj : Disjoint (T₁.map ⟨Sum.inl, Sum.inl_injective⟩) (T₂.map ⟨Sum.inr, Sum.inr_injective⟩) := by
    rw [disjoint_left]; intro x hx₁ hx₂; simp at hx₁ hx₂; rcases hx₁ with ⟨a, -, rfl⟩; simp at hx₂
  have hprod : (∏ x ∈ emb (T₁, T₂), (Sum.elim (fun i ↦ (((u₁ i).1, 0), (u₁ i).2)) (fun i ↦ ((0, (u₂ i).1), (u₂ i).2)) x).2) =
      (∏ i ∈ T₁, (u₁ i).2) * (∏ i ∈ T₂, (u₂ i).2) := by
    dsimp [emb]; rw [prod_union hdisj, prod_map, prod_map]; rfl
  have hhaf : haf (fun (a b : {x : ι ⊕ ι // x ∉ emb (T₁, T₂)}) ↦
      β₂ (Sum.elim (fun i ↦ (((u₁ i).1, 0), (u₁ i).2)) (fun i ↦ ((0, (u₂ i).1), (u₂ i).2)) a.1).1
        (Sum.elim (fun i ↦ (((u₁ i).1, 0), (u₁ i).2)) (fun i ↦ ((0, (u₂ i).1), (u₂ i).2)) b.1).1) (fun _ _ ↦ hβ₂ _ _) =
      haf (fun (a b : {i : ι // i ∉ T₁}) ↦ β (u₁ a.1).1 (u₁ b.1).1) (fun _ _ ↦ hβ _ _) *
      haf (fun (a b : {i : ι // i ∉ T₂}) ↦ β (u₂ a.1).1 (u₂ b.1).1) (fun _ _ ↦ hβ _ _) := by
    let eS : ({i : ι // i ∉ T₁} ⊕ {i : ι // i ∉ T₂}) ≃ {x : ι ⊕ ι // x ∉ emb (T₁, T₂)} :=
      { toFun := Sum.elim (fun ⟨i, hi⟩ ↦ ⟨Sum.inl i, by simp [emb, hi]⟩) (fun ⟨i, hi⟩ ↦ ⟨Sum.inr i, by simp [emb, hi]⟩)
        invFun := fun ⟨x, hx⟩ ↦ match x, hx with
          | Sum.inl i, hx => Sum.inl ⟨i, by simpa [emb] using hx⟩
          | Sum.inr i, hx => Sum.inr ⟨i, by simpa [emb] using hx⟩
        left_inv := fun x ↦ by cases x <;> rfl
        right_inv := fun ⟨x, hx⟩ ↦ by cases x <;> rfl }
    rw [← haf_congr eS, haf_sum_block]
    · simp [eS, β₂]
    · intro a c; simp [eS, β₂]
  rw [hprod, hhaf]; ring

end Hafnian

/- Section 2: Binary Pairing and Master O(2) Replica Identity -/

section ReplicaO2

def binSign {ι R : Type*} [Fintype ι] [CommRing R] (w : ι → Bool) : R :=
  ∏ i : ι, if w i then (-1 : R) else 1

def binPair {ι R : Type*} [Fintype ι] [DecidableEq ι] [CommRing R] (P Q : (ι → Bool) → R) : R :=
  ∑ w : ι → Bool, binSign w * P w * Q (fun i ↦ !(w i))

lemma binSign_not {ι R : Type*} [Fintype ι] [CommRing R] (w : ι → Bool) :
    binSign (R := R) (fun i ↦ !(w i)) = (-1 : R) ^ Fintype.card ι * binSign w := by
  have he (i : ι) : (if !(w i) then (-1 : R) else 1) = (-1 : R) * (if w i then -1 else 1) := by
    cases w i <;> simp
  simp only [binSign, he, prod_mul_distrib, prod_const, card_univ]

lemma binPair_swap {ι R : Type*} [Fintype ι] [DecidableEq ι] [CommRing R] (P Q : (ι → Bool) → R) :
    binPair Q P = (-1 : R) ^ Fintype.card ι * binPair P Q := by
  let e : (ι → Bool) ≃ (ι → Bool) :=
    ⟨fun w i ↦ !(w i), fun w i ↦ !(w i), fun w ↦ funext fun i ↦ Bool.not_not _, fun w ↦ funext fun i ↦ Bool.not_not _⟩
  unfold binPair
  rw [← Fintype.sum_equiv e _ _ (fun _ ↦ rfl), mul_sum]
  refine sum_congr rfl fun w _ ↦ ?_
  change binSign (fun i ↦ !(w i)) * Q (fun i ↦ !(w i)) * P (fun i ↦ !!(w i)) = _
  simp only [Bool.not_not, binSign_not]; ring

lemma map_binSign {ι R S F : Type*} [Fintype ι] [CommRing R] [CommRing S] [FunLike F R S]
    [RingHomClass F R S] (f : F) (w : ι → Bool) :
    f (binSign w) = binSign w := by
  unfold binSign; rw [map_prod]; refine prod_congr rfl fun _ _ ↦ by cases w _ <;> simp

lemma alg_id (x : ℂ) : algebraMap ℂ ℂ x = x := rfl

noncomputable def replicaK {ι E R : Type*} [Fintype ι] [DecidableEq ι] [CommRing R]
    [AddCommGroup E] [Module R E] (β : E →ₗ[R] E →ₗ[R] R) (hβ : ∀ x y, β x y = β y x)
    (x₀ x₁ : ι → E) (μ₀ μ₁ ν₀ ν₁ : ι → R) : R :=
  binPair (fun w ↦ sHaf β hβ (fun i ↦ if w i then (x₁ i, μ₁ i) else (x₀ i, μ₀ i)))
    (fun w ↦ sHaf β hβ (fun i ↦ if w i then (x₁ i, ν₁ i) else (x₀ i, ν₀ i)))

theorem replicaK_orthogonal {ι E R : Type*} [Fintype ι] [DecidableEq ι] [CommRing R]
    [AddCommGroup E] [Module R E] (β : E →ₗ[R] E →ₗ[R] R) (hβ : ∀ x y, β x y = β y x)
    (x₀ x₁ : ι → E) (μ₀ μ₁ ν₀ ν₁ : ι → R) (a b c d : R)
    (h₁ : a * a + b * b = 1) (h₂ : c * c + d * d = 1) (h₁₂ : a * c + b * d = 0) :
    replicaK β hβ x₀ x₁ (fun i ↦ a * μ₀ i + b * ν₀ i) (fun i ↦ a * μ₁ i + b * ν₁ i)
      (fun i ↦ c * μ₀ i + d * ν₀ i) (fun i ↦ c * μ₁ i + d * ν₁ i) =
      (a * d - b * c) ^ Fintype.card ι * replicaK β hβ x₀ x₁ μ₀ μ₁ ν₀ ν₁ := by
  classical
  let β₂ : (E × E) →ₗ[R] (E × E) →ₗ[R] R :=
    { toFun := fun x ↦
        { toFun := fun y ↦ β x.1 y.1 + β x.2 y.2
          map_add' := fun _ _ ↦ by simp; ring
          map_smul' := fun _ _ ↦ by simp; ring }
      map_add' := fun _ _ ↦ LinearMap.ext fun _ ↦ by simp; ring
      map_smul' := fun _ _ ↦ LinearMap.ext fun _ ↦ by simp; ring }
  have hβ₂ : ∀ x y, β₂ x y = β₂ y x := fun x y ↦ by simp [β₂, hβ]
  let Φ : (E × E) →ₗ[R] (E × E) :=
    { toFun := fun p ↦ (a • p.1 + c • p.2, b • p.1 + d • p.2)
      map_add' := fun p q ↦ Prod.ext (by simp [smul_add]; abel) (by simp [smul_add]; abel)
      map_smul' := fun r p ↦ Prod.ext (by simp [smul_add, smul_smul, mul_comm]) (by simp [smul_add, smul_smul, mul_comm]) }
  have hΦ : ∀ p q, β₂ (Φ p) (Φ q) = β₂ p q := fun ⟨p₁, p₂⟩ ⟨q₁, q₂⟩ ↦ by
    dsimp [β₂, Φ]; simp only [map_add, map_smul, LinearMap.add_apply, LinearMap.smul_apply, smul_eq_mul]
    linear_combination β p₁ q₁ * h₁ + β p₂ q₂ * h₂ + (β p₁ q₂ + β p₂ q₁) * h₁₂
  let U₀ : ι → (E × E) × R := fun i ↦ ((x₀ i, 0), μ₀ i)
  let U₁ : ι → (E × E) × R := fun i ↦ ((x₁ i, 0), μ₁ i)
  let V₀ : ι → (E × E) × R := fun i ↦ ((0, x₀ i), ν₀ i)
  let V₁ : ι → (E × E) × R := fun i ↦ ((0, x₁ i), ν₁ i)
  let U₀' : ι → (E × E) × R := fun i ↦ a • U₀ i + b • V₀ i
  let U₁' : ι → (E × E) × R := fun i ↦ a • U₁ i + b • V₁ i
  let V₀' : ι → (E × E) × R := fun i ↦ c • U₀ i + d • V₀ i
  let V₁' : ι → (E × E) × R := fun i ↦ c • U₁ i + d • V₁ i
  have hLHS : replicaK β hβ x₀ x₁ (fun i ↦ a * μ₀ i + b * ν₀ i) (fun i ↦ a * μ₁ i + b * ν₁ i)
      (fun i ↦ c * μ₀ i + d * ν₀ i) (fun i ↦ c * μ₁ i + d * ν₁ i) =
      ∑ w : ι → Bool, binSign w * sHaf β₂ hβ₂ (Sum.elim
        (fun i ↦ if w i then U₁' i else U₀' i) (fun i ↦ if w i then V₀' i else V₁' i)) := by
    unfold replicaK binPair; refine sum_congr rfl fun w _ ↦ ?_
    rw [mul_assoc]; congr 1
    rw [← sHaf_block β hβ, ← sHaf_isometry β₂ hβ₂ β₂ hβ₂ Φ hΦ]
    congr 1; funext x; cases x with
    | inl i => cases h : w i <;> simp [h, Φ, U₀', U₁', U₀, U₁, V₀, V₁]
    | inr i => cases h : w i <;> simp [h, Φ, V₀', V₁', U₀, U₁, V₀, V₁]
  have hRHS : replicaK β hβ x₀ x₁ μ₀ μ₁ ν₀ ν₁ =
      ∑ w : ι → Bool, binSign w * sHaf β₂ hβ₂ (Sum.elim
        (fun i ↦ if w i then U₁ i else U₀ i) (fun i ↦ if w i then V₀ i else V₁ i)) := by
    unfold replicaK binPair; refine sum_congr rfl fun w _ ↦ ?_
    rw [mul_assoc]; congr 1
    rw [← sHaf_block β hβ]
    congr 1; funext x; cases x with
    | inl i => cases h : w i <;> simp [h, U₀, U₁]
    | inr i => cases h : w i <;> simp [h, V₀, V₁]
  have hstep : ∀ (S : Finset ι),
      ∑ w : ι → Bool, binSign w * sHaf β₂ hβ₂ (Sum.elim
        (fun i ↦ if i ∈ S then (if w i then U₁' i else U₀' i) else (if w i then U₁ i else U₀ i))
        (fun i ↦ if i ∈ S then (if w i then V₀' i else V₁' i) else (if w i then V₀ i else V₁ i))) =
      (a * d - b * c) ^ S.card * ∑ w : ι → Bool, binSign w * sHaf β₂ hβ₂ (Sum.elim
        (fun i ↦ if w i then U₁ i else U₀ i) (fun i ↦ if w i then V₀ i else V₁ i)) := by
    intro S
    induction S using Finset.induction_on with
    | empty => simp
    | insert i₀ S hi₀ ih =>
      rw [card_insert_of_notMem hi₀, pow_succ', mul_assoc, ← ih]
      let fA : (ι → Bool) → ι ⊕ ι → (E × E) × R := fun w ↦ Sum.elim
        (fun i ↦ if i ∈ insert i₀ S then (if w i then U₁' i else U₀' i) else (if w i then U₁ i else U₀ i))
        (fun i ↦ if i ∈ insert i₀ S then (if w i then V₀' i else V₁' i) else (if w i then V₀ i else V₁ i))
      let fB : (ι → Bool) → ι ⊕ ι → (E × E) × R := fun w ↦ Sum.elim
        (fun i ↦ if i ∈ S then (if w i then U₁' i else U₀' i) else (if w i then U₁ i else U₀ i))
        (fun i ↦ if i ∈ S then (if w i then V₀' i else V₁' i) else (if w i then V₀ i else V₁ i))
      have hpair (F : (ι → Bool) → R) :
          ∑ w : ι → Bool, F w = ∑ w ∈ univ.filter (fun w : ι → Bool ↦ w i₀ = false),
            (F w + F (update w i₀ true)) := by
        rw [← sum_filter_add_sum_filter_not univ (fun w : ι → Bool ↦ w i₀ = false), sum_add_distrib]
        congr 1
        refine sum_nbij' (fun w ↦ update w i₀ false) (fun w ↦ update w i₀ true)
          (fun w _ ↦ mem_filter.mpr ⟨mem_univ _, update_self ..⟩)
          (fun w _ ↦ mem_filter.mpr ⟨mem_univ _, by rw [update_self]; decide⟩)
          (fun w hw ↦ funext fun j ↦ by
            by_cases hj : j = i₀
            · subst hj; have hne : w j ≠ false := (mem_filter.mp hw).2
              rw [update_self]; exact (Bool.eq_true_of_not_eq_false hne).symm
            · rw [update_of_ne hj, update_of_ne hj])
          (fun w hw ↦ funext fun j ↦ by
            by_cases hj : j = i₀
            · subst hj; rw [update_self]; exact (mem_filter.mp hw).2.symm
            · rw [update_of_ne hj, update_of_ne hj])
          (fun w hw ↦ by
            congr 1; funext j; by_cases hj : j = i₀
            · subst hj; have hne : w j ≠ false := (mem_filter.mp hw).2
              rw [update_self]; exact Bool.eq_true_of_not_eq_false hne
            · rw [update_of_ne hj, update_of_ne hj])
      rw [hpair, hpair, mul_sum]
      refine sum_congr rfl fun w hw ↦ ?_
      have hwf : w i₀ = false := (mem_filter.mp hw).2
      have hsign : binSign (R := R) (update w i₀ true) = -binSign w := by
        unfold binSign
        rw [← mul_prod_erase _ _ (mem_univ i₀), ← mul_prod_erase _ _ (mem_univ i₀)]
        simp only [update_self, ite_true, hwf, Bool.false_eq_true, ite_false, one_mul, neg_one_mul]
        congr 1; refine prod_congr rfl fun i hi ↦ by rw [update_of_ne (mem_erase.mp hi).1]
      rw [hsign, neg_mul, neg_mul]
      set base := fB w
      have hsw (x y : (E × E) × R) :
          sHaf β₂ hβ₂ (update (update base (Sum.inl i₀) x) (Sum.inr i₀) y) =
          sHaf β₂ hβ₂ (update (update base (Sum.inl i₀) y) (Sum.inr i₀) x) := by
        have h := sHaf_congr β₂ hβ₂ (Equiv.swap (Sum.inl i₀) (Sum.inr i₀))
          (update (update base (Sum.inl i₀) y) (Sum.inr i₀) x)
        rw [← h]; congr 1; funext z
        by_cases h1 : z = Sum.inl i₀
        · subst h1; simp
        by_cases h2 : z = Sum.inr i₀
        · subst h2; simp
        · simp [Equiv.swap_apply_of_ne_of_ne h1 h2, update_of_ne h1, update_of_ne h2]
      have hdet :
          sHaf β₂ hβ₂ (update (update base (Sum.inl i₀) (U₀' i₀)) (Sum.inr i₀) (V₁' i₀)) -
          sHaf β₂ hβ₂ (update (update base (Sum.inl i₀) (U₁' i₀)) (Sum.inr i₀) (V₀' i₀)) =
          (a * d - b * c) * (
            sHaf β₂ hβ₂ (update (update base (Sum.inl i₀) (U₀ i₀)) (Sum.inr i₀) (V₁ i₀)) -
            sHaf β₂ hβ₂ (update (update base (Sum.inl i₀) (U₁ i₀)) (Sum.inr i₀) (V₀ i₀))) := by
        have hne : (Sum.inl i₀ : ι ⊕ ι) ≠ Sum.inr i₀ := by simp
        have hexp (x₁ x₂ y₁ y₂ : (E × E) × R) :
            sHaf β₂ hβ₂ (update (update base (Sum.inl i₀) (a • x₁ + b • x₂)) (Sum.inr i₀) (c • y₁ + d • y₂)) =
            a * c * sHaf β₂ hβ₂ (update (update base (Sum.inl i₀) x₁) (Sum.inr i₀) y₁) +
            a * d * sHaf β₂ hβ₂ (update (update base (Sum.inl i₀) x₁) (Sum.inr i₀) y₂) +
            b * c * sHaf β₂ hβ₂ (update (update base (Sum.inl i₀) x₂) (Sum.inr i₀) y₁) +
            b * d * sHaf β₂ hβ₂ (update (update base (Sum.inl i₀) x₂) (Sum.inr i₀) y₂) := by
          rw [sHaf_update_linear, update_comm hne, sHaf_update_linear,
            update_comm hne, sHaf_update_linear,
            update_comm hne.symm, update_comm hne.symm,
            update_comm hne.symm, update_comm hne.symm]; ring
        dsimp only [U₀', U₁', V₀', V₁']
        rw [hexp (U₀ i₀) (V₀ i₀) (U₁ i₀) (V₁ i₀), hexp (U₁ i₀) (V₁ i₀) (U₀ i₀) (V₀ i₀),
          hsw (U₁ i₀) (U₀ i₀), hsw (V₁ i₀) (V₀ i₀), hsw (V₀ i₀) (U₁ i₀), hsw (V₁ i₀) (U₀ i₀)]; ring
      have heq1 : fA w = update (update base (Sum.inl i₀) (U₀' i₀)) (Sum.inr i₀) (V₁' i₀) := by
        funext z; cases z with
        | inl i =>
          by_cases h : i = i₀
          · subst h; rw [update_of_ne (by simp), update_self]; dsimp only [fA, Sum.elim_inl]; rw [if_pos (mem_insert_self ..), hwf]; rfl
          · rw [update_of_ne (by simp), update_of_ne (by simp [h])]; dsimp only [fA, base, fB, Sum.elim_inl]; simp only [mem_insert, h, false_or]
        | inr i =>
          by_cases h : i = i₀
          · subst h; rw [update_self]; dsimp only [fA, Sum.elim_inr]; rw [if_pos (mem_insert_self ..), hwf]; rfl
          · rw [update_of_ne (by simp [h]), update_of_ne (by simp)]; dsimp only [fA, base, fB, Sum.elim_inr]; simp only [mem_insert, h, false_or]
      have heq2 : fA (update w i₀ true) =
          update (update base (Sum.inl i₀) (U₁' i₀)) (Sum.inr i₀) (V₀' i₀) := by
        funext z; cases z with
        | inl i =>
          by_cases h : i = i₀
          · subst h; rw [update_of_ne (by simp), update_self]; dsimp only [fA, Sum.elim_inl]; rw [if_pos (mem_insert_self ..), update_self]; rfl
          · rw [update_of_ne (by simp), update_of_ne (by simp [h])]; dsimp only [fA, base, fB, Sum.elim_inl]; simp only [mem_insert, h, false_or, update_of_ne h]
        | inr i =>
          by_cases h : i = i₀
          · subst h; rw [update_self]; dsimp only [fA, Sum.elim_inr]; rw [if_pos (mem_insert_self ..), update_self]; rfl
          · rw [update_of_ne (by simp [h]), update_of_ne (by simp)]; dsimp only [fA, base, fB, Sum.elim_inr]; simp only [mem_insert, h, false_or, update_of_ne h]
      have heq3 : fB w = update (update base (Sum.inl i₀) (U₀ i₀)) (Sum.inr i₀) (V₁ i₀) := by
        funext z; cases z with
        | inl i =>
          by_cases h : i = i₀
          · subst h; rw [update_of_ne (by simp), update_self]; dsimp only [fB, Sum.elim_inl]; rw [if_neg hi₀, hwf]; rfl
          · rw [update_of_ne (by simp), update_of_ne (by simp [h])]
        | inr i =>
          by_cases h : i = i₀
          · subst h; rw [update_self]; dsimp only [fB, Sum.elim_inr]; rw [if_neg hi₀, hwf]; rfl
          · rw [update_of_ne (by simp [h]), update_of_ne (by simp)]
      have heq4 : fB (update w i₀ true) =
          update (update base (Sum.inl i₀) (U₁ i₀)) (Sum.inr i₀) (V₀ i₀) := by
        funext z; cases z with
        | inl i =>
          by_cases h : i = i₀
          · subst h; rw [update_of_ne (by simp), update_self]; dsimp only [fB, Sum.elim_inl]; rw [if_neg hi₀, update_self]; rfl
          · rw [update_of_ne (by simp), update_of_ne (by simp [h])]; dsimp only [base, fB, Sum.elim_inl]; rw [update_of_ne h]
        | inr i =>
          by_cases h : i = i₀
          · subst h; rw [update_self]; dsimp only [fB, Sum.elim_inr]; rw [if_neg hi₀, update_self]; rfl
          · rw [update_of_ne (by simp [h]), update_of_ne (by simp)]; dsimp only [base, fB, Sum.elim_inr]; rw [update_of_ne h]
      change binSign w * sHaf β₂ hβ₂ (fA w) + -(binSign w * sHaf β₂ hβ₂ (fA (update w i₀ true))) =
        (a * d - b * c) * (binSign w * sHaf β₂ hβ₂ (fB w) + -(binSign w * sHaf β₂ hβ₂ (fB (update w i₀ true))))
      rw [heq1, heq2, heq3, heq4]; linear_combination binSign w * hdet
  rw [hLHS, hRHS, ← card_univ]
  simpa using hstep univ

end ReplicaO2

/- Section 3: Site Shifted Hafnian `H`, Vertex Expansion, and Step 1 (Binary Odd Vanishing) -/

section SiteHaf

open Polynomial

noncomputable def siteBilin {N D : ℕ} {R : Type*} [CommRing R] [Algebra ℂ R] (W : WeightsN N D ℂ) :
    ((V N × Fin D) → R) →ₗ[R] ((V N × Fin D) → R) →ₗ[R] R where
  toFun x :=
    { toFun := fun y ↦ ∑ z : V N × Fin D, ∑ t : V N × Fin D,
        x z * y t * algebraMap ℂ R (edgeMatrix W z t)
      map_add' := fun y₁ y₂ ↦ by
        simp only [Pi.add_apply, ← sum_add_distrib]
        exact sum_congr rfl fun _ _ ↦ sum_congr rfl fun _ _ ↦ by ring
      map_smul' := fun c y ↦ by
        simp only [Pi.smul_apply, smul_eq_mul, RingHom.id_apply, mul_sum]
        exact sum_congr rfl fun _ _ ↦ sum_congr rfl fun _ _ ↦ by ring }
  map_add' x₁ x₂ := LinearMap.ext fun y ↦ by
    simp only [LinearMap.coe_mk, AddHom.coe_mk, LinearMap.add_apply, Pi.add_apply, ← sum_add_distrib]
    exact sum_congr rfl fun _ _ ↦ sum_congr rfl fun _ _ ↦ by ring
  map_smul' c x := LinearMap.ext fun y ↦ by
    simp only [LinearMap.coe_mk, AddHom.coe_mk, LinearMap.smul_apply, Pi.smul_apply, smul_eq_mul,
      RingHom.id_apply, mul_sum]
    exact sum_congr rfl fun _ _ ↦ sum_congr rfl fun _ _ ↦ by ring

lemma siteBilin_symm {N D : ℕ} {R : Type*} [CommRing R] [Algebra ℂ R] (W : WeightsN N D ℂ)
    (x y : (V N × Fin D) → R) : siteBilin W x y = siteBilin W y x := by
  dsimp only [siteBilin, LinearMap.coe_mk, AddHom.coe_mk]; rw [sum_comm]
  exact sum_congr rfl fun z _ ↦ sum_congr rfl fun t _ ↦ by rw [edgeMatrix_symm W z t]; ring

lemma siteBilin_single {N D : ℕ} {R : Type*} [CommRing R] [Algebra ℂ R] (W : WeightsN N D ℂ)
    (z t : V N × Fin D) :
    siteBilin (R := R) W (Pi.single z 1) (Pi.single t 1) = algebraMap ℂ R (edgeMatrix W z t) := by
  dsimp only [siteBilin, LinearMap.coe_mk, AddHom.coe_mk]
  rw [sum_eq_single z _ (fun h ↦ absurd (mem_univ z) h), sum_eq_single t _ (fun h ↦ absurd (mem_univ t) h)]
  · simp
  · intro t' _ ht'; simp [Pi.single_eq_of_ne ht']
  · intro z' _ hz'; refine sum_eq_zero fun _ _ ↦ ?_; simp [Pi.single_eq_of_ne hz']

noncomputable def H {N D : ℕ} {R : Type*} [CommRing R] [Algebra ℂ R] (W : WeightsN N D ℂ)
    (S : Finset (V N)) (ι : V N → Fin D) (μ : V N → Fin D → R) : R :=
  sHaf (siteBilin (R := R) W) (siteBilin_symm W) (fun v : S ↦ (Pi.single (v.1, ι v.1) 1, μ v.1 (ι v.1)))

noncomputable def subHaf {N D : ℕ} (W : WeightsN N D ℂ) (U : Finset (V N)) (ι : V N → Fin D) : ℂ :=
  haf (fun (a b : U) ↦ edgeMatrix W (a.1, ι a.1) (b.1, ι b.1)) (fun _ _ ↦ edgeMatrix_symm W _ _)

lemma subHaf_congr_word {N D : ℕ} (W : WeightsN N D ℂ) (U : Finset (V N)) {ι₁ ι₂ : V N → Fin D}
    (h : ∀ v ∈ U, ι₁ v = ι₂ v) : subHaf W U ι₁ = subHaf W U ι₂ := by
  unfold subHaf; congr 1; funext a b; rw [h a.1 a.2, h b.1 b.2]

lemma H_eq_sum {N D : ℕ} {R : Type*} [CommRing R] [Algebra ℂ R] (W : WeightsN N D ℂ)
    (S : Finset (V N)) (ι : V N → Fin D) (μ : V N → Fin D → R) :
    H W S ι μ = ∑ T ∈ S.powerset, (∏ v ∈ T, μ v (ι v)) * algebraMap ℂ R (subHaf W (S \ T) ι) := by
  classical
  unfold H sHaf
  let emb : Finset S → Finset (V N) := fun T ↦ T.map ⟨Subtype.val, Subtype.val_injective⟩
  refine sum_nbij' emb (fun T ↦ S.attach.filter (fun v ↦ v.1 ∈ T))
    (fun T _ ↦ mem_powerset.mpr fun v hv ↦ by obtain ⟨⟨x, hx⟩, -, rfl⟩ := mem_map.mp hv; exact hx)
    (fun _ _ ↦ mem_univ _)
    (fun T _ ↦ by ext ⟨v, hv⟩; simp [emb])
    (fun T hT ↦ by ext v; simp only [emb, mem_map, mem_filter, mem_attach, true_and, Embedding.coeFn_mk]; exact ⟨fun ⟨⟨x, _⟩, hx, hxv⟩ ↦ hxv ▸ hx, fun hv ↦ ⟨⟨v, mem_powerset.mp hT hv⟩, hv, rfl⟩⟩)
    (fun T _ ↦ ?_)
  congr 1
  · dsimp only [emb]; rw [prod_map]; rfl
  · rw [subHaf, map_haf]
    let e : {a : S // a ∉ T} ≃ {v : V N // v ∈ S \ emb T} :=
      { toFun := fun ⟨⟨v, hv⟩, hnv⟩ ↦ ⟨v, mem_sdiff.mpr ⟨hv, fun h ↦ by
          simp only [emb, mem_map, Embedding.coeFn_mk] at h
          rcases h with ⟨⟨w, hw⟩, hmem, hEq⟩; cases hEq; exact hnv hmem⟩⟩
        invFun := fun ⟨v, hv⟩ ↦ ⟨⟨v, (mem_sdiff.mp hv).1⟩, fun h ↦ (mem_sdiff.mp hv).2 (by
          simp only [emb, mem_map, Embedding.coeFn_mk]; exact ⟨⟨v, (mem_sdiff.mp hv).1⟩, h, rfl⟩)⟩
        left_inv := fun ⟨⟨_, _⟩, _⟩ ↦ rfl
        right_inv := fun ⟨_, _⟩ ↦ rfl }
    rw [← haf_congr e (fun (a b : {v : V N // v ∈ S \ emb T}) ↦ algebraMap ℂ R (edgeMatrix W (a.1, ι a.1) (b.1, ι b.1))) (fun _ _ ↦ by rw [edgeMatrix_symm])]
    congr 1; funext a b; exact siteBilin_single W _ _

lemma H_congr_word {N D : ℕ} {R : Type*} [CommRing R] [Algebra ℂ R] (W : WeightsN N D ℂ)
    (S : Finset (V N)) {ι₁ ι₂ : V N → Fin D} (h : ∀ v ∈ S, ι₁ v = ι₂ v) (μ : V N → Fin D → R) :
    H W S ι₁ μ = H W S ι₂ μ := by
  rw [H_eq_sum, H_eq_sum]
  refine sum_congr rfl fun T hT ↦ ?_
  have hTS := mem_powerset.mp hT
  rw [prod_congr rfl fun v hv ↦ by rw [h v (hTS hv)],
    subHaf_congr_word W (S \ T) fun v hv ↦ h v (mem_sdiff.mp hv).1]

lemma map_H {N D : ℕ} {R S' : Type*} [CommRing R] [Algebra ℂ R] [CommRing S'] [Algebra ℂ S']
    (f : R →ₐ[ℂ] S') (W : WeightsN N D ℂ) (S : Finset (V N)) (ι : V N → Fin D) (μ : V N → Fin D → R) :
    f (H W S ι μ) = H W S ι (fun v c ↦ f (μ v c)) := by
  rw [H_eq_sum, H_eq_sum, map_sum]
  refine sum_congr rfl fun T _ ↦ by rw [map_mul, map_prod, f.commutes]

lemma H_zero {N D : ℕ} {R : Type*} [CommRing R] [Algebra ℂ R] (W : WeightsN N D ℂ)
    (S : Finset (V N)) (ι : V N → Fin D) :
    H W S ι (fun _ _ ↦ (0 : R)) = algebraMap ℂ R (subHaf W S ι) := by
  rw [H_eq_sum, sum_eq_single ∅]
  · simp
  · intro T _ hT
    obtain ⟨v, hv⟩ := nonempty_iff_ne_empty.mpr hT
    rw [prod_eq_zero hv rfl, zero_mul]
  · simp

lemma subHaf_odd_eq_zero {N D : ℕ} (W : WeightsN N D ℂ) (U : Finset (V N)) (hodd : Odd U.card)
    (ι : V N → Fin D) : subHaf W U ι = 0 :=
  haf_odd_eq_zero (by simpa using hodd) _ _

lemma subHaf_univ {N D : ℕ} (W : WeightsN N D ℂ) (ι : V N → Fin D) :
    subHaf W univ ι = pmSumN N D W ι := by
  rw [pmSumN_eq_haf, subHaf]
  let e : {v : V N // v ∈ (univ : Finset (V N))} ≃ V N :=
    { toFun := Subtype.val, invFun := fun v ↦ ⟨v, mem_univ v⟩,
      left_inv := fun ⟨_, _⟩ ↦ rfl, right_inv := fun _ ↦ rfl }
  exact haf_congr e (fun u v ↦ edgeMatrix W (u, ι u) (v, ι v)) (fun _ _ ↦ edgeMatrix_symm W _ _)

noncomputable def Hdeg {N D : ℕ} {R : Type*} [CommRing R] [Algebra ℂ R] (W : WeightsN N D ℂ)
    (S : Finset (V N)) (k : ℕ) (ι : V N → Fin D) (μ : V N → Fin D → R) : R :=
  ∑ T ∈ S.powersetCard k, (∏ v ∈ T, μ v (ι v)) * algebraMap ℂ R (subHaf W (S \ T) ι)

lemma H_scale {N D : ℕ} {R : Type*} [CommRing R] [Algebra ℂ R] (W : WeightsN N D ℂ)
    (S : Finset (V N)) (ι : V N → Fin D) (t : R) (μ : V N → Fin D → R) :
    H W S ι (fun v c ↦ t * μ v c) = ∑ k ∈ range (S.card + 1), t ^ k * Hdeg W S k ι μ := by
  rw [H_eq_sum, ← sum_fiberwise_of_maps_to (g := Finset.card) (t := range (S.card + 1))
    (fun T hT ↦ mem_range.mpr (Nat.lt_succ_of_le (card_le_card (mem_powerset.mp hT))))]
  refine sum_congr rfl fun k _ ↦ ?_
  rw [Hdeg, mul_sum, powersetCard_eq_filter]
  refine sum_congr rfl fun T hT ↦ ?_
  rw [prod_mul_distrib, prod_const, (mem_filter.mp hT).2, mul_assoc]

lemma H_eq_sum_Hdeg {N D : ℕ} {R : Type*} [CommRing R] [Algebra ℂ R] (W : WeightsN N D ℂ)
    (S : Finset (V N)) (ι : V N → Fin D) (μ : V N → Fin D → R) :
    H W S ι μ = ∑ k ∈ range (S.card + 1), Hdeg W S k ι μ := by
  simpa using H_scale W S ι (1 : R) μ

lemma H_neg_odd {N D : ℕ} {R : Type*} [CommRing R] [Algebra ℂ R] (W : WeightsN N D ℂ)
    (S : Finset (V N)) (hodd : Odd S.card) (ι : V N → Fin D) (μ : V N → Fin D → R) :
    H W S ι (fun v c ↦ -μ v c) = -H W S ι μ := by
  rw [H_eq_sum, H_eq_sum, ← sum_neg_distrib]
  refine sum_congr rfl fun T hT ↦ ?_
  have hTS := mem_powerset.mp hT
  by_cases hT_odd : Odd T.card
  · rw [show (∏ v ∈ T, -μ v (ι v)) = ∏ v ∈ T, (-1 : R) * μ v (ι v) from prod_congr rfl fun _ _ ↦ by ring,
      prod_mul_distrib, prod_const, hT_odd.neg_one_pow]; ring
  · have hT_ev : Even T.card := Nat.not_odd_iff_even.mp hT_odd
    have hdiff_odd : Odd (S \ T).card := by
      rw [card_sdiff_of_subset hTS]
      rcases hodd with ⟨a, ha⟩; rcases hT_ev with ⟨b, hb⟩
      have := card_le_card hTS; exact ⟨a - b, by omega⟩
    rw [subHaf_odd_eq_zero W (S \ T) hdiff_odd, map_zero, mul_zero, mul_zero, neg_zero]

lemma H_insert {N D : ℕ} {R : Type*} [CommRing R] [Algebra ℂ R] (W : WeightsN N D ℂ)
    {S : Finset (V N)} {q : V N} (hq : q ∉ S) (ι : V N → Fin D) (μ : V N → Fin D → R) :
    H W (insert q S) ι μ = μ q (ι q) * H W S ι μ +
      ∑ r ∈ S, algebraMap ℂ R (edgeMatrix W (q, ι q) (r, ι r)) * H W (S.erase r) ι μ := by
  classical
  rw [H_eq_sum, ← sum_filter_add_sum_filter_not (insert q S).powerset (fun T ↦ q ∈ T)]
  congr 1
  · rw [H_eq_sum, mul_sum]
    refine sum_nbij' (fun T ↦ T.erase q) (fun T ↦ insert q T)
      (fun T hT ↦ mem_powerset.mpr fun v hv ↦
        (mem_insert.mp (mem_powerset.mp (mem_filter.mp hT).1 (mem_of_mem_erase hv))).resolve_left (mem_erase.mp hv).1)
      (fun T hT ↦ mem_filter.mpr ⟨mem_powerset.mpr (insert_subset_insert q (mem_powerset.mp hT)), mem_insert_self q T⟩)
      (fun T hT ↦ insert_erase (mem_filter.mp hT).2)
      (fun T hT ↦ erase_insert fun h ↦ hq (mem_powerset.mp hT h))
      (fun T hT ↦ ?_)
    have hqT : q ∈ T := (mem_filter.mp hT).2
    rw [← mul_prod_erase _ _ hqT, mul_assoc]; congr 2; congr 1
    rw [show insert q S \ T = S \ T.erase q by ext v; simp only [mem_sdiff, mem_insert, mem_erase]; by_cases h : v = q <;> simp [h, hqT, hq]]
  · have hfilt : (insert q S).powerset.filter (fun T ↦ q ∉ T) = S.powerset := by
      ext T; simp only [mem_filter, mem_powerset, subset_iff, mem_insert]
      exact ⟨fun ⟨h1, h2⟩ v hv ↦ (h1 hv).resolve_left fun hvq ↦ h2 (hvq ▸ hv),
        fun h ↦ ⟨fun v hv ↦ Or.inr (h hv), fun hqT ↦ hq (h hqT)⟩⟩
    rw [hfilt]
    have hexp (T : Finset (V N)) (hT : T ∈ S.powerset) :
        subHaf W (insert q S \ T) ι = ∑ r ∈ S \ T, edgeMatrix W (q, ι q) (r, ι r) * subHaf W ((S \ T).erase r) ι := by
      have hqnot : q ∉ T := fun h ↦ hq (mem_powerset.mp hT h)
      have hqmem : q ∈ insert q S \ T := mem_sdiff.mpr ⟨mem_insert_self .., hqnot⟩
      unfold subHaf
      rw [haf_expand_at _ _ ⟨q, hqmem⟩]
      refine sum_nbij' (fun r ↦ r.1) (fun r ↦ if hr : r ∈ insert q S \ T then ⟨r, hr⟩ else ⟨q, hqmem⟩)
        (fun r hr ↦ mem_sdiff.mpr ⟨(mem_insert.mp (mem_sdiff.mp r.2).1).resolve_left
          (fun h ↦ (mem_erase.mp hr).1 (Subtype.ext h)), (mem_sdiff.mp r.2).2⟩)
        (fun r hr ↦ by
          have hr' : r ∈ insert q S \ T := mem_sdiff.mpr ⟨mem_insert_of_mem (mem_sdiff.mp hr).1, (mem_sdiff.mp hr).2⟩
          rw [dif_pos hr']; exact mem_erase.mpr ⟨fun h ↦ by
            have h' : r = q := congrArg Subtype.val h
            exact hq (h' ▸ (mem_sdiff.mp hr).1), mem_univ _⟩)
        (fun r _ ↦ by simp [r.2])
        (fun r hr ↦ by
          have hr' : r ∈ insert q S \ T := mem_sdiff.mpr ⟨mem_insert_of_mem (mem_sdiff.mp hr).1, (mem_sdiff.mp hr).2⟩
          simp [hr'])
        (fun r hr ↦ ?_)
      congr 1
      let e : {z : {v : V N // v ∈ insert q S \ T} // z ≠ ⟨q, hqmem⟩ ∧ z ≠ r} ≃
          {v : V N // v ∈ (S \ T).erase r.1} :=
        { toFun := fun x ↦ ⟨x.1.1, mem_erase.mpr ⟨fun h ↦ x.2.2 (Subtype.ext h),
            mem_sdiff.mpr ⟨(mem_insert.mp (mem_sdiff.mp x.1.2).1).resolve_left (fun h ↦ x.2.1 (Subtype.ext h)), (mem_sdiff.mp x.1.2).2⟩⟩⟩
          invFun := fun y ↦ ⟨⟨y.1, mem_sdiff.mpr ⟨mem_insert_of_mem (mem_sdiff.mp (mem_erase.mp y.2).2).1,
            (mem_sdiff.mp (mem_erase.mp y.2).2).2⟩⟩,
            fun h ↦ by
              have h' : y.1 = q := congrArg Subtype.val h
              exact hq (h' ▸ (mem_sdiff.mp (mem_erase.mp y.2).2).1),
            fun h ↦ (mem_erase.mp y.2).1 (congrArg Subtype.val h)⟩
          left_inv := fun ⟨⟨_, _⟩, _, _⟩ ↦ rfl
          right_inv := fun ⟨_, _⟩ ↦ rfl }
      exact haf_congr e (fun a b ↦ edgeMatrix W (a.1, ι a.1) (b.1, ι b.1)) (fun _ _ ↦ edgeMatrix_symm W _ _)
    calc ∑ T ∈ S.powerset, (∏ v ∈ T, μ v (ι v)) * algebraMap ℂ R (subHaf W (insert q S \ T) ι)
        = ∑ T ∈ S.powerset, ∑ r ∈ S \ T,
            algebraMap ℂ R (edgeMatrix W (q, ι q) (r, ι r)) * ((∏ v ∈ T, μ v (ι v)) * algebraMap ℂ R (subHaf W ((S \ T).erase r) ι)) := by
          refine sum_congr rfl fun T hT ↦ ?_
          rw [hexp T hT, map_sum, mul_sum]
          refine sum_congr rfl fun r _ ↦ by rw [map_mul]; ring
      _ = ∑ T ∈ S.powerset, ∑ r ∈ S, if r ∉ T then
            algebraMap ℂ R (edgeMatrix W (q, ι q) (r, ι r)) * ((∏ v ∈ T, μ v (ι v)) * algebraMap ℂ R (subHaf W ((S.erase r) \ T) ι)) else 0 := by
          refine sum_congr rfl fun T hT ↦ ?_
          rw [← sum_filter]; refine sum_congr (by ext r; simp) fun r hr ↦ ?_
          rw [show (S \ T).erase r = S.erase r \ T by ext v; simp only [mem_erase, mem_sdiff]; tauto]
      _ = ∑ r ∈ S, ∑ T ∈ S.powerset, if r ∉ T then
            algebraMap ℂ R (edgeMatrix W (q, ι q) (r, ι r)) * ((∏ v ∈ T, μ v (ι v)) * algebraMap ℂ R (subHaf W ((S.erase r) \ T) ι)) else 0 := sum_comm
      _ = ∑ r ∈ S, algebraMap ℂ R (edgeMatrix W (q, ι q) (r, ι r)) * H W (S.erase r) ι μ := by
          refine sum_congr rfl fun r _ ↦ ?_
          rw [H_eq_sum, mul_sum, ← sum_filter]
          refine sum_congr ?_ fun _ _ ↦ rfl
          ext T; simp only [mem_filter, mem_powerset, subset_iff, mem_erase]
          exact ⟨fun ⟨h1, h2⟩ v hv ↦ ⟨fun hvr ↦ h2 (hvr ▸ hv), h1 hv⟩,
            fun h ↦ ⟨fun v hv ↦ (h hv).2, fun hrT ↦ (h hrT).1 rfl⟩⟩

lemma H_coeff_linear_shift {N D : ℕ} (W : WeightsN N D ℂ) (S : Finset (V N)) (ι : V N → Fin D)
    (μ₀ δ : V N → Fin D → ℂ) :
    coeff (H W S ι (fun v c ↦ C (μ₀ v c) + C (δ v c) * X)) 1 =
      ∑ r ∈ S, δ r (ι r) * H W (S.erase r) ι μ₀ := by
  classical
  have hprod (T : Finset (V N)) :
      coeff (∏ v ∈ T, (C (μ₀ v (ι v)) + C (δ v (ι v)) * X)) 1 =
        ∑ r ∈ T, δ r (ι r) * ∏ v ∈ T.erase r, μ₀ v (ι v) := by
    induction T using Finset.induction_on with
    | empty => simp [coeff_one]
    | insert a T ha ih =>
      rw [prod_insert ha, sum_insert ha, erase_insert ha]
      have h0 : coeff (∏ v ∈ T, (C (μ₀ v (ι v)) + C (δ v (ι v)) * X)) 0 =
          ∏ v ∈ T, μ₀ v (ι v) := by
        rw [coeff_zero_eq_eval_zero, eval_prod]
        exact prod_congr rfl fun _ _ ↦ by simp
      have hc : coeff ((C (μ₀ a (ι a)) + C (δ a (ι a)) * X) *
          ∏ v ∈ T, (C (μ₀ v (ι v)) + C (δ v (ι v)) * X)) 1 =
          μ₀ a (ι a) * coeff (∏ v ∈ T, (C (μ₀ v (ι v)) + C (δ v (ι v)) * X)) 1 +
          δ a (ι a) * coeff (∏ v ∈ T, (C (μ₀ v (ι v)) + C (δ v (ι v)) * X)) 0 := by
        rw [add_mul, coeff_add, coeff_C_mul, mul_assoc, coeff_C_mul, coeff_X_mul]
      rw [hc, ih, h0, mul_sum, add_comm]
      congr 1; refine sum_congr rfl fun r hr ↦ ?_
      have hra : a ≠ r := fun h ↦ ha (h ▸ hr)
      rw [erase_insert_of_ne hra, prod_insert (fun h ↦ ha (mem_of_mem_erase h))]; ring
  rw [H_eq_sum, finsetSum_coeff]
  calc ∑ T ∈ S.powerset, coeff ((∏ v ∈ T, (C (μ₀ v (ι v)) + C (δ v (ι v)) * X)) *
          C (subHaf W (S \ T) ι)) 1
      = ∑ T ∈ S.powerset, (∑ r ∈ T, δ r (ι r) * ∏ v ∈ T.erase r, μ₀ v (ι v)) * subHaf W (S \ T) ι := by
        refine sum_congr rfl fun T _ ↦ by rw [coeff_mul_C, hprod T]
    _ = ∑ T ∈ S.powerset, ∑ r ∈ S, if r ∈ T then
          δ r (ι r) * ((∏ v ∈ T.erase r, μ₀ v (ι v)) * subHaf W (S \ T) ι) else 0 := by
        refine sum_congr rfl fun T hT ↦ ?_
        rw [sum_mul, ← sum_filter]; refine sum_congr (by ext r; simp only [mem_filter]; exact ⟨fun hr ↦ ⟨mem_powerset.mp hT hr, hr⟩, fun h ↦ h.2⟩) fun _ _ ↦ by ring
    _ = ∑ r ∈ S, ∑ T ∈ S.powerset, if r ∈ T then
          δ r (ι r) * ((∏ v ∈ T.erase r, μ₀ v (ι v)) * subHaf W (S \ T) ι) else 0 := sum_comm
    _ = ∑ r ∈ S, δ r (ι r) * H W (S.erase r) ι μ₀ := by
        refine sum_congr rfl fun r hr ↦ ?_
        rw [H_eq_sum, mul_sum, ← sum_filter]
        refine sum_nbij' (fun T ↦ T.erase r) (fun T ↦ insert r T)
          (fun T hT ↦ mem_powerset.mpr fun v hv ↦ mem_erase.mpr ⟨(mem_erase.mp hv).1, mem_powerset.mp (mem_filter.mp hT).1 (mem_of_mem_erase hv)⟩)
          (fun T hT ↦ mem_filter.mpr ⟨mem_powerset.mpr (insert_subset hr (fun v hv ↦ mem_of_mem_erase (mem_powerset.mp hT hv))), mem_insert_self r T⟩)
          (fun T hT ↦ insert_erase (mem_filter.mp hT).2)
          (fun T hT ↦ erase_insert fun h ↦ notMem_erase r S (mem_powerset.mp hT h))
          (fun T hT ↦ ?_)
        have hrT : r ∈ T := (mem_filter.mp hT).2
        congr 2; change subHaf W (S \ T) ι = subHaf W (S.erase r \ T.erase r) ι
        rw [show S \ T = S.erase r \ T.erase r by ext v; simp only [mem_sdiff, mem_erase]; by_cases h : v = r <;> simp [h, hrT]]

lemma H_replica_orthogonal {N D : ℕ} {R : Type*} [CommRing R] [Algebra ℂ R] (W : WeightsN N D ℂ)
    (S : Finset (V N)) (ι ρ : V N → Fin D) (μ ν : V N → Fin D → R) (a b c d : R)
    (h₁ : a * a + b * b = 1) (h₂ : c * c + d * d = 1) (h₁₂ : a * c + b * d = 0) :
    binPair (fun w : S → Bool ↦ H W S (fun v ↦ if hv : v ∈ S then (if w ⟨v, hv⟩ then ρ v else ι v) else ι v)
        (fun v k ↦ a * μ v k + b * ν v k))
      (fun w : S → Bool ↦ H W S (fun v ↦ if hv : v ∈ S then (if w ⟨v, hv⟩ then ρ v else ι v) else ι v)
        (fun v k ↦ c * μ v k + d * ν v k)) =
      (a * d - b * c) ^ S.card *
      binPair (fun w : S → Bool ↦ H W S (fun v ↦ if hv : v ∈ S then (if w ⟨v, hv⟩ then ρ v else ι v) else ι v) μ)
        (fun w : S → Bool ↦ H W S (fun v ↦ if hv : v ∈ S then (if w ⟨v, hv⟩ then ρ v else ι v) else ι v) ν) := by
  have h := replicaK_orthogonal (siteBilin (R := R) W) (siteBilin_symm W)
    (fun v : S ↦ Pi.single (v.1, ι v.1) (1 : R)) (fun v : S ↦ Pi.single (v.1, ρ v.1) (1 : R))
    (fun v : S ↦ μ v.1 (ι v.1)) (fun v : S ↦ μ v.1 (ρ v.1))
    (fun v : S ↦ ν v.1 (ι v.1)) (fun v : S ↦ ν v.1 (ρ v.1)) a b c d h₁ h₂ h₁₂
  rw [Fintype.card_coe] at h
  have hrew (τ : V N → Fin D → R) (w : S → Bool) :
      H W S (fun v ↦ if hv : v ∈ S then (if w ⟨v, hv⟩ then ρ v else ι v) else ι v) τ =
      sHaf (siteBilin (R := R) W) (siteBilin_symm W)
        (fun v : S ↦ if w v then (Pi.single (v.1, ρ v.1) 1, τ v.1 (ρ v.1)) else (Pi.single (v.1, ι v.1) 1, τ v.1 (ι v.1))) := by
    unfold H; congr 1; funext ⟨v, hv⟩; simp only [dif_pos hv]; cases w ⟨v, hv⟩ <;> rfl
  simpa only [replicaK, hrew] using h

def rowMean {N D : ℕ} {R : Type*} [CommRing R] [Algebra ℂ R] (W : WeightsN N D ℂ)
    (p : V N) (a : Fin D → R) (v : V N) (c : Fin D) : R :=
  ∑ i : Fin D, a i * algebraMap ℂ R (edgeMatrix W (p, i) (v, c))

lemma subHaf_insert {N D : ℕ} (W : WeightsN N D ℂ) {S : Finset (V N)} {q : V N} (hq : q ∉ S)
    (ι : V N → Fin D) :
    subHaf W (insert q S) ι = ∑ r ∈ S, edgeMatrix W (q, ι q) (r, ι r) * subHaf W (S.erase r) ι := by
  have h := H_insert (R := ℂ) W hq ι (fun _ _ ↦ 0)
  simpa only [H_zero, Algebra.algebraMap_self, RingHom.id_apply, zero_mul, zero_add] using h

lemma Hdeg_one_rowMean {N D : ℕ} (hN : 0 < N) (W : WeightsN N D ℂ) (hW : EqSystemN N D W)
    (p : V N) (a : Fin D → ℂ) (ι : V N → Fin D) :
    Hdeg W (univ.erase p) 1 ι (rowMean W p a) =
      ∑ i : Fin D, if (∀ v ∈ univ.erase p, ι v = i) then a i else 0 := by
  classical
  have h1 : Hdeg W (univ.erase p) 1 ι (rowMean W p a) =
      ∑ i : Fin D, a i * pmSumN N D W (update ι p i) := by
    unfold Hdeg rowMean
    have hpc : (univ.erase p).powersetCard 1 = (univ.erase p).image singleton := by
      ext T; simp only [mem_powersetCard, mem_image, card_eq_one]
      constructor
      · rintro ⟨hT, r, rfl⟩; exact ⟨r, hT (mem_singleton_self r), rfl⟩
      · rintro ⟨r, hr, rfl⟩; exact ⟨singleton_subset_iff.mpr hr, r, rfl⟩
    rw [hpc, sum_image (fun _ _ _ _ h ↦ singleton_injective h)]
    simp only [Algebra.algebraMap_self, RingHom.id_apply, prod_singleton, sdiff_singleton_eq_erase]
    calc ∑ r ∈ univ.erase p, (∑ i : Fin D, a i * edgeMatrix W (p, i) (r, ι r)) * subHaf W ((univ.erase p).erase r) ι
        = ∑ r ∈ univ.erase p, ∑ i : Fin D, a i * (edgeMatrix W (p, i) (r, ι r) * subHaf W ((univ.erase p).erase r) ι) :=
          sum_congr rfl fun _ _ ↦ by rw [sum_mul]; exact sum_congr rfl fun _ _ ↦ by ring
      _ = ∑ i : Fin D, ∑ r ∈ univ.erase p, a i * (edgeMatrix W (p, i) (r, ι r) * subHaf W ((univ.erase p).erase r) ι) := sum_comm
      _ = ∑ i : Fin D, a i * pmSumN N D W (update ι p i) := by
          refine sum_congr rfl fun i _ ↦ ?_
          rw [← mul_sum]; congr 1
          have hsub : pmSumN N D W (update ι p i) =
              ∑ r ∈ univ.erase p, edgeMatrix W (p, update ι p i p) (r, update ι p i r) *
                subHaf W ((univ.erase p).erase r) (update ι p i) := by
            rw [← subHaf_univ]
            conv_lhs => rw [← insert_erase (mem_univ p)]
            exact subHaf_insert W (notMem_erase p univ) _
          rw [hsub]; refine sum_congr rfl fun r hr ↦ ?_
          have hrp : r ≠ p := (mem_erase.mp hr).1
          rw [update_self, update_of_ne hrp,
            subHaf_congr_word W ((univ.erase p).erase r) fun v hv ↦ (update_of_ne (mem_erase.mp (mem_of_mem_erase hv)).1 i ι).symm]
  rw [h1]; refine sum_congr rfl fun i _ ↦ ?_
  rw [hW (update ι p i)]
  have hiff : allEqual (update ι p i) ↔ ∀ v ∈ univ.erase p, ι v = i := by
    rw [allEqual_iff_const hN]
    constructor
    · rintro ⟨c, hc⟩ v hv
      have hp : i = c := by simpa using hc p
      rw [hp, ← hc v, update_of_ne (mem_erase.mp hv).1]
    · intro h; refine ⟨i, fun v ↦ ?_⟩
      by_cases hv : v = p
      · subst hv; simp
      · rw [update_of_ne hv]; exact h v (mem_erase.mpr ⟨hv, mem_univ v⟩)
  by_cases h : ∀ v ∈ univ.erase p, ι v = i
  · rw [if_pos (hiff.mpr h), if_pos h, mul_one]
  · rw [if_neg (fun h' ↦ h (hiff.mp h')), if_neg h, mul_zero]

end SiteHaf

/- Section 4: Step 1 — Vanishing of All Higher Binary Odd Responses -/

section Step1Binary

open Polynomial

lemma poly_eq_zero_of_eval_pos_real (P : Polynomial ℂ) (h : ∀ x : ℝ, 0 < x → P.eval (x : ℂ) = 0) :
    P = 0 := by
  by_contra hP
  have hinf : Set.Infinite {z : ℂ | P.IsRoot z} := by
    refine Set.Infinite.mono (s := (fun n : ℕ ↦ ((n + 1 : ℝ) : ℂ)) '' Set.univ) ?_
      (Set.infinite_univ.image fun a _ b _ hab ↦ by
        have h' : (a + 1 : ℝ) = (b + 1 : ℝ) := Complex.ofReal_injective hab
        exact_mod_cast (by linarith : (a : ℝ) = b))
    rintro _ ⟨n, -, rfl⟩; exact h (n + 1 : ℝ) (by positivity)
  exact hinf (finite_setOfPred_isRoot hP)

lemma poly_eq_zero_of_eval_ne_zero (P : Polynomial ℂ) (h : ∀ z : ℂ, z ≠ 0 → P.eval z = 0) :
    P = 0 :=
  poly_eq_zero_of_eval_pos_real P fun x hx ↦ h x (Complex.ofReal_ne_zero.mpr hx.ne')

lemma eval_H_rowMean {N D : ℕ} (W : WeightsN N D ℂ) (S : Finset (V N)) (p : V N)
    (ι : V N → Fin D) (u : Fin D → Polynomial ℂ) (z : ℂ) :
    (H W S ι (rowMean W p u)).eval z = H W S ι (rowMean W p fun i ↦ (u i).eval z) := by
  simpa [aeval_def, eval₂_eq_eval_map] using
    (map_H (aeval z) W S ι (rowMean W p u)).trans (by
      congr 1; funext r k
      simp only [rowMean, map_sum, map_mul, AlgHom.commutes, Algebra.algebraMap_self, RingHom.id_apply, aeval_def, eval₂_eq_eval_map, Polynomial.map_id])

lemma H_scale_rowMean {N D : ℕ} (W : WeightsN N D ℂ) (S : Finset (V N)) (p : V N)
    (ι : V N → Fin D) (v : Fin D → ℂ) (k : ℕ) (hk : k ≤ S.card) :
    (H W S ι (rowMean W p fun i ↦ C (v i) * X)).coeff k = Hdeg W S k ι (rowMean W p v) := by
  have hrm : rowMean W p (fun i ↦ C (v i) * X) = fun r c ↦ X * C (rowMean W p v r c) := by
    funext r c; simp only [rowMean, algebraMap_eq, alg_id, mul_sum, map_sum, map_mul]
    exact sum_congr rfl fun _ _ ↦ by ring
  rw [hrm, H_scale, finsetSum_coeff]
  have h1 : ∀ j ∈ range (S.card + 1),
      (X ^ j * Hdeg W S j ι (fun r c ↦ C (rowMean W p v r c))).coeff k =
        if k = j then Hdeg W S j ι (rowMean W p v) else 0 := fun j _ ↦ by
    have hd : Hdeg W S j ι (fun r c ↦ C (rowMean W p v r c)) = C (Hdeg W S j ι (rowMean W p v)) := by
      unfold Hdeg; simp only [algebraMap_eq, alg_id, map_sum, map_mul, map_prod]
    rw [hd, mul_comm, coeff_C_mul_X_pow]
  rw [sum_congr rfl h1, sum_ite_eq (range (S.card + 1)) k, if_pos (mem_range.mpr (Nat.lt_succ_of_le hk))]

lemma H_rowMean_eq_of_update_ne_zero {N D : ℕ} (W : WeightsN N D ℂ) (S : Finset (V N)) (p : V N)
    (ι : V N → Fin D) (j : Fin D) (v : Fin D → ℂ) (P : Polynomial ℂ)
    (h : ∀ z : ℂ, z ≠ 0 → H W S ι (rowMean W p (update v j z)) = P.eval z) :
    H W S ι (rowMean W p v) = P.eval (v j) := by
  let Q : Polynomial ℂ := H W S ι (rowMean W p (update (fun i ↦ C (v i)) j X))
  have hQ : Q = P := sub_eq_zero.mp (poly_eq_zero_of_eval_ne_zero _ fun z hz ↦ by
    rw [eval_sub, sub_eq_zero, eval_H_rowMean]
    have hu : (fun i ↦ (update (fun i ↦ C (v i)) j X i).eval z) = update v j z := by
      funext i; by_cases hi : i = j <;> simp [hi]
    rw [hu, h z hz])
  have hv : Q.eval (v j) = H W S ι (rowMean W p v) := by
    rw [eval_H_rowMean]; congr 1
    have hu : (fun i ↦ (update (fun i ↦ C (v i)) j X i).eval (v j)) = v := by
      funext i; by_cases hi : i = j <;> simp [hi]
    rw [hu]
  rw [← hv, hQ]

lemma odd_replica_pair_zero {N D : ℕ} (W : WeightsN N D ℂ) (S : Finset (V N)) (hodd : Odd S.card)
    (ι ρ : V N → Fin D) (μ : V N → Fin D → ℂ) (k₁ k₂ : ℕ) (hk₁ : k₁ ≤ S.card) (hk₂ : k₂ ≤ S.card) :
    binPair (fun w : S → Bool ↦ Hdeg W S k₁ (fun v ↦ if hv : v ∈ S then (if w ⟨v, hv⟩ then ρ v else ι v) else ι v) μ)
      (fun w : S → Bool ↦ Hdeg W S k₂ (fun v ↦ if hv : v ∈ S then (if w ⟨v, hv⟩ then ρ v else ι v) else ι v) μ) = 0 := by
  let mix : (S → Bool) → V N → Fin D := fun w v ↦ if hv : v ∈ S then (if w ⟨v, hv⟩ then ρ v else ι v) else ι v
  let B (a b : ℕ) : ℂ := binPair (fun w : S → Bool ↦ Hdeg W S a (mix w) μ) (fun w : S → Bool ↦ Hdeg W S b (mix w) μ)
  have hvan (t u : ℝ) (ht : 0 < t) : ∑ a ∈ range (S.card + 1), ∑ b ∈ range (S.card + 1),
      (t : ℂ) ^ a * (u : ℂ) ^ b * B a b = 0 := by
    have hrpos : 0 < Real.sqrt (t ^ 2 + u ^ 2) := Real.sqrt_pos.mpr (by positivity)
    set r : ℝ := Real.sqrt (t ^ 2 + u ^ 2)
    have hr2 : r ^ 2 = t ^ 2 + u ^ 2 := Real.sq_sqrt (by positivity)
    have hrc : (r : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hrpos.ne'
    let c : ℂ := (t : ℂ) / (r : ℂ); let s : ℂ := (u : ℂ) / (r : ℂ)
    have hcs : c * c + s * s = 1 := by
      have hrc2 : (r : ℂ) ^ 2 = (t : ℂ) ^ 2 + (u : ℂ) ^ 2 := by exact_mod_cast hr2
      dsimp only [c, s]; field_simp [hrc]; linear_combination -hrc2
    have hrot := H_replica_orthogonal W S ι ρ (fun v j ↦ (t : ℂ) * μ v j) (fun v j ↦ (u : ℂ) * μ v j)
      c s (-s) c hcs (by linear_combination hcs) (by ring)
    have h0 : (fun v j ↦ (-s) * ((t : ℂ) * μ v j) + c * ((u : ℂ) * μ v j)) = fun _ _ ↦ (0 : ℂ) := by
      funext v j; dsimp only [c, s]; field_simp [hrc]; ring
    have hdet : c * c - s * (-s) = 1 := by linear_combination hcs
    rw [h0, hdet, one_pow, one_mul] at hrot
    have hLHS0 : binPair (fun w : S → Bool ↦ H W S (mix w) (fun v j ↦ c * ((t : ℂ) * μ v j) + s * ((u : ℂ) * μ v j)))
        (fun w : S → Bool ↦ H W S (mix w) (fun _ _ ↦ 0)) = 0 := by
      unfold binPair; refine sum_eq_zero fun w _ ↦ ?_
      dsimp only; rw [H_zero, subHaf_odd_eq_zero W S hodd, map_zero, mul_zero]
    rw [hLHS0] at hrot
    have hexp : binPair (fun w : S → Bool ↦ H W S (mix w) (fun v j ↦ (t : ℂ) * μ v j))
        (fun w : S → Bool ↦ H W S (mix w) (fun v j ↦ (u : ℂ) * μ v j)) =
        ∑ a ∈ range (S.card + 1), ∑ b ∈ range (S.card + 1), (t : ℂ) ^ a * (u : ℂ) ^ b * B a b := by
      unfold binPair B
      calc ∑ w : S → Bool, binSign w * H W S (mix w) (fun v j ↦ (t : ℂ) * μ v j) * H W S (mix fun i ↦ !w i) (fun v j ↦ (u : ℂ) * μ v j)
          = ∑ w : S → Bool, ∑ a ∈ range (S.card + 1), ∑ b ∈ range (S.card + 1),
              (t : ℂ) ^ a * (u : ℂ) ^ b * (binSign w * Hdeg W S a (mix w) μ * Hdeg W S b (mix fun i ↦ !w i) μ) := by
            refine sum_congr rfl fun w _ ↦ ?_
            rw [H_scale, H_scale]
            calc binSign w * (∑ k ∈ range (S.card + 1), (t : ℂ) ^ k * Hdeg W S k (mix w) μ) *
                  (∑ k ∈ range (S.card + 1), (u : ℂ) ^ k * Hdeg W S k (mix fun i ↦ !w i) μ)
                = (∑ a ∈ range (S.card + 1), binSign w * ((t : ℂ) ^ a * Hdeg W S a (mix w) μ)) *
                  (∑ b ∈ range (S.card + 1), (u : ℂ) ^ b * Hdeg W S b (mix fun i ↦ !w i) μ) := by congr 1; exact mul_sum ..
              _ = ∑ a ∈ range (S.card + 1), ∑ b ∈ range (S.card + 1),
                    (t : ℂ) ^ a * (u : ℂ) ^ b * (binSign w * Hdeg W S a (mix w) μ * Hdeg W S b (mix fun i ↦ !w i) μ) := by
                  rw [sum_mul]; refine sum_congr rfl fun a _ ↦ ?_
                  rw [mul_sum]; refine sum_congr rfl fun b _ ↦ by ring
        _ = ∑ a ∈ range (S.card + 1), ∑ w : S → Bool, ∑ b ∈ range (S.card + 1),
              (t : ℂ) ^ a * (u : ℂ) ^ b * (binSign w * Hdeg W S a (mix w) μ * Hdeg W S b (mix fun i ↦ !w i) μ) := sum_comm
        _ = ∑ a ∈ range (S.card + 1), ∑ b ∈ range (S.card + 1), ∑ w : S → Bool,
              (t : ℂ) ^ a * (u : ℂ) ^ b * (binSign w * Hdeg W S a (mix w) μ * Hdeg W S b (mix fun i ↦ !w i) μ) :=
            sum_congr rfl fun _ _ ↦ sum_comm
        _ = _ := sum_congr rfl fun a _ ↦ sum_congr rfl fun b _ ↦ (mul_sum ..).symm
    exact hexp.symm.trans hrot.symm
  have hpoly1 (t : ℝ) (ht : 0 < t) :
      (∑ b ∈ range (S.card + 1), C (∑ a ∈ range (S.card + 1), (t : ℂ) ^ a * B a b) * X ^ b) = 0 := by
    refine poly_eq_zero_of_eval_pos_real _ fun u _ ↦ ?_
    simp only [eval_finsetSum, eval_mul, eval_C, eval_pow, eval_X]
    rw [← hvan t u ht, sum_comm]; refine sum_congr rfl fun b _ ↦ ?_
    rw [sum_mul]; refine sum_congr rfl fun a _ ↦ by ring
  have hcoef_b (t : ℝ) (ht : 0 < t) : ∑ a ∈ range (S.card + 1), (t : ℂ) ^ a * B a k₂ = 0 := by
    have := congrArg (fun P ↦ coeff P k₂) (hpoly1 t ht)
    simp only [coeff_zero, finsetSum_coeff, coeff_C_mul_X_pow] at this
    rwa [sum_ite_eq (range (S.card + 1)) k₂, if_pos (mem_range.mpr (Nat.lt_succ_of_le hk₂))] at this
  have hpoly2 : (∑ a ∈ range (S.card + 1), C (B a k₂) * X ^ a) = 0 := by
    refine poly_eq_zero_of_eval_pos_real _ fun t ht ↦ ?_
    simp only [eval_finsetSum, eval_mul, eval_C, eval_pow, eval_X]
    rw [← hcoef_b t ht]; refine sum_congr rfl fun a _ ↦ by ring
  have := congrArg (fun P ↦ coeff P k₁) hpoly2
  simp only [coeff_zero, finsetSum_coeff, coeff_C_mul_X_pow] at this
  rwa [sum_ite_eq (range (S.card + 1)) k₁, if_pos (mem_range.mpr (Nat.lt_succ_of_le hk₁))] at this

lemma H_odd_pure_cross {N : ℕ} (hN : 4 ≤ N) (heven : Even N) (W : WeightsN N 3 ℂ)
    (hW : EqSystemN N 3 W) (p : V N) (i j : Fin 3) (a : Fin 3 → ℂ) :
    a j * H W (univ.erase p) (fun _ ↦ i) (rowMean W p a) =
      a i * H W (univ.erase p) (fun _ ↦ j) (rowMean W p a) := by
  by_cases hij : i = j; · subst hij; rfl
  set S := univ.erase p
  have hcard : S.card = N - 1 := by simp [S]
  have hodd : Odd S.card := by rcases heven with ⟨m, hm⟩; exact ⟨m - 1, by omega⟩
  have h1le : 1 ≤ S.card := by omega
  have hpair (k : ℕ) (hk : k ≤ S.card) :
      a j * Hdeg W S k (fun _ ↦ i) (rowMean W p a) = a i * Hdeg W S k (fun _ ↦ j) (rowMean W p a) := by
    have h0 := odd_replica_pair_zero W S hodd (fun _ ↦ i) (fun _ ↦ j) (rowMean W p a) k 1 hk h1le
    unfold binPair at h0
    let mix : (S → Bool) → V N → Fin 3 := fun w v ↦ if hv : v ∈ S then (if w ⟨v, hv⟩ then j else i) else i
    have hterm (w : S → Bool) (hwf : w ≠ fun _ ↦ false) (hwt : w ≠ fun _ ↦ true) :
        Hdeg W S 1 (mix (fun x ↦ !(w x))) (rowMean W p a) = 0 := by
      rw [Hdeg_one_rowMean (by omega) W hW p a]
      refine sum_eq_zero fun c _ ↦ if_neg fun hc ↦ ?_
      have hexF : ∃ x : S, w x = false := by
        by_contra h; push Not at h; exact hwt (funext fun x ↦ Bool.eq_true_of_not_eq_false (h x))
      have hexT : ∃ x : S, w x = true := by
        by_contra h; push Not at h; exact hwf (funext fun x ↦ Bool.eq_false_of_not_eq_true (h x))
      obtain ⟨xF, hxF⟩ := hexF; obtain ⟨xT, hxT⟩ := hexT
      have h1 : j = c := by simpa [mix, xF.2, hxF] using hc xF.1 xF.2
      have h2 : i = c := by simpa [mix, xT.2, hxT] using hc xT.1 xT.2
      exact hij (h2.trans h1.symm)
    have hwf_ne : (fun _ : S ↦ false) ≠ (fun _ : S ↦ true) := fun h ↦ by
      have hne : S.Nonempty := card_pos.mp (by omega)
      obtain ⟨v, hv⟩ := hne
      exact Bool.false_ne_true (congrFun h ⟨v, hv⟩)
    have hsum : ∑ w : S → Bool, binSign w * Hdeg W S k (mix w) (rowMean W p a) * Hdeg W S 1 (mix (fun x ↦ !(w x))) (rowMean W p a) =
        binSign (fun _ : S ↦ false) * Hdeg W S k (mix fun _ ↦ false) (rowMean W p a) * Hdeg W S 1 (mix fun _ ↦ true) (rowMean W p a) +
        binSign (fun _ : S ↦ true) * Hdeg W S k (mix fun _ ↦ true) (rowMean W p a) * Hdeg W S 1 (mix fun _ ↦ false) (rowMean W p a) := by
      rw [← sum_subset (s₁ := {fun _ ↦ false, fun _ ↦ true}) (subset_univ _)]
      · rw [sum_pair hwf_ne]; rfl
      · intro w _ hw; simp only [mem_insert, mem_singleton, not_or] at hw
        rw [hterm w hw.1 hw.2, mul_zero]
    rw [hsum] at h0
    have hfalse_eq : Hdeg W S k (mix fun _ ↦ false) (rowMean W p a) = Hdeg W S k (fun _ ↦ i) (rowMean W p a) := by
      unfold Hdeg; refine sum_congr rfl fun T hT ↦ ?_
      have hTS := (mem_powersetCard.mp hT).1
      congr 1
      · exact prod_congr rfl fun v hv ↦ by simp [mix, hTS hv]
      · congr 1; exact subHaf_congr_word W (S \ T) fun v hv ↦ by simp [mix, (mem_sdiff.mp hv).1]
    have htrue_eq : Hdeg W S k (mix fun _ ↦ true) (rowMean W p a) = Hdeg W S k (fun _ ↦ j) (rowMean W p a) := by
      unfold Hdeg; refine sum_congr rfl fun T hT ↦ ?_
      have hTS := (mem_powersetCard.mp hT).1
      congr 1
      · exact prod_congr rfl fun v hv ↦ by simp [mix, hTS hv]
      · congr 1; exact subHaf_congr_word W (S \ T) fun v hv ↦ by simp [mix, (mem_sdiff.mp hv).1]
    have h1F : Hdeg W S 1 (mix fun _ ↦ false) (rowMean W p a) = a i := by
      rw [Hdeg_one_rowMean (by omega) W hW p a, sum_eq_single i]
      · exact if_pos fun v hv ↦ by simp [mix, show v ∈ S from hv]
      · intro c _ hci; exact if_neg fun hc ↦ by
          obtain ⟨v, hv⟩ := card_pos.mp (by omega : 0 < S.card)
          exact hci (by simpa [mix, hv] using (hc v hv).symm)
      · simp
    have h1T : Hdeg W S 1 (mix fun _ ↦ true) (rowMean W p a) = a j := by
      rw [Hdeg_one_rowMean (by omega) W hW p a, sum_eq_single j]
      · exact if_pos fun v hv ↦ by simp [mix, show v ∈ S from hv]
      · intro c _ hcj; exact if_neg fun hc ↦ by
          obtain ⟨v, hv⟩ := card_pos.mp (by omega : 0 < S.card)
          exact hcj (by simpa [mix, hv] using (hc v hv).symm)
      · simp
    have hsf : binSign (R := ℂ) (fun _ : S ↦ false) = 1 := by simp [binSign]
    have hst : binSign (R := ℂ) (fun _ : S ↦ true) = -1 := by simp [binSign, hodd.neg_one_pow]
    rw [hfalse_eq, htrue_eq, h1F, h1T, hsf, hst] at h0
    linear_combination h0
  rw [H_eq_sum_Hdeg, H_eq_sum_Hdeg, mul_sum, mul_sum]
  exact sum_congr rfl fun k hk ↦ hpair k (Nat.lt_succ_iff.mp (mem_range.mp hk))

lemma H_odd_mixed_zero {N : ℕ} (hN : 4 ≤ N) (heven : Even N) (W : WeightsN N 3 ℂ)
    (hW : EqSystemN N 3 W) (p : V N) (ι : V N → Fin 3) (h : Fin 3)
    (hnon : ¬ ∃ c : Fin 3, ∀ v ∈ univ.erase p, ι v = c)
    (havoid : ∀ v ∈ univ.erase p, ι v ≠ h) (a : Fin 3 → ℂ) :
    H W (univ.erase p) ι (rowMean W p a) = 0 := by
  set S := univ.erase p
  have hcard : S.card = N - 1 := by simp [S]
  have hodd : Odd S.card := by rcases heven with ⟨m, hm⟩; exact ⟨m - 1, by omega⟩
  have h1le : 1 ≤ S.card := by omega
  have hmul (b : Fin 3 → ℂ) : b h * H W S ι (rowMean W p b) = 0 := by
    have hk_eq (k : ℕ) (hk : k ≤ S.card) : b h * Hdeg W S k ι (rowMean W p b) = 0 := by
      have h0 := odd_replica_pair_zero W S hodd ι (fun _ ↦ h) (rowMean W p b) k 1 hk h1le
      unfold binPair at h0
      let mix : (S → Bool) → V N → Fin 3 := fun w v ↦ if hv : v ∈ S then (if w ⟨v, hv⟩ then h else ι v) else ι v
      have hsum : ∑ w : S → Bool, binSign w * Hdeg W S k (mix w) (rowMean W p b) * Hdeg W S 1 (mix (fun x ↦ !(w x))) (rowMean W p b) =
          binSign (fun _ : S ↦ false) * Hdeg W S k (mix fun _ ↦ false) (rowMean W p b) * Hdeg W S 1 (mix fun _ ↦ true) (rowMean W p b) := by
        refine sum_eq_single (fun _ ↦ false) (fun w _ hwf ↦ ?_) (by simp)
        have hterm0 : Hdeg W S 1 (mix (fun x ↦ !(w x))) (rowMean W p b) = 0 := by
          rw [Hdeg_one_rowMean (by omega) W hW p b]
          refine sum_eq_zero fun c _ ↦ if_neg fun hc ↦ ?_
          have hexT : ∃ x : S, w x = true := by
            by_contra hn; push Not at hn; exact hwf (funext fun x ↦ Bool.eq_false_of_not_eq_true (hn x))
          obtain ⟨xT, hxT⟩ := hexT
          have hιx : ι xT.1 = c := by simpa [mix, xT.2, hxT] using hc xT.1 xT.2
          have hch : c ≠ h := hιx ▸ havoid xT.1 xT.2
          have hallT : ∀ x : S, w x = true := fun x ↦ by
            by_contra hx; have hxf := Bool.eq_false_of_not_eq_true hx
            exact hch (by simpa [mix, x.2, hxf] using (hc x.1 x.2).symm)
          exact hnon ⟨c, fun v hv ↦ by simpa [mix, hv, hallT ⟨v, hv⟩] using hc v hv⟩
        rw [hterm0, mul_zero]
      rw [hsum] at h0
      have hfalse_eq : Hdeg W S k (mix fun _ ↦ false) (rowMean W p b) = Hdeg W S k ι (rowMean W p b) := by
        unfold Hdeg; refine sum_congr rfl fun T hT ↦ ?_
        have hTS := (mem_powersetCard.mp hT).1
        congr 1
        · exact prod_congr rfl fun v hv ↦ by simp [mix, hTS hv]
        · congr 1; exact subHaf_congr_word W (S \ T) fun v hv ↦ by simp [mix, (mem_sdiff.mp hv).1]
      have h1T : Hdeg W S 1 (mix fun _ ↦ true) (rowMean W p b) = b h := by
        rw [Hdeg_one_rowMean (by omega) W hW p b, sum_eq_single h]
        · exact if_pos fun v hv ↦ by simp [mix, show v ∈ S from hv]
        · intro c _ hch; exact if_neg fun hc ↦ by
            obtain ⟨v, hv⟩ := card_pos.mp (by omega : 0 < S.card)
            exact hch (by simpa [mix, hv] using (hc v hv).symm)
        · simp
      have hsf : binSign (R := ℂ) (fun _ : S ↦ false) = 1 := by simp [binSign]
      rw [hfalse_eq, h1T, hsf, one_mul, mul_comm] at h0; exact h0
    rw [H_eq_sum_Hdeg, mul_sum]; exact sum_eq_zero fun k hk ↦ hk_eq k (Nat.lt_succ_iff.mp (mem_range.mp hk))
  let P : Polynomial ℂ := H W S ι (rowMean W p (update (fun i ↦ C (a i)) h X))
  have hP0 : P = 0 := by
    refine poly_eq_zero_of_eval_ne_zero P fun z hz ↦ ?_
    have hev : P.eval z = H W S ι (rowMean W p (update a h z)) := by
      have hmap := map_H (aeval z) W S ι (rowMean W p (update (fun i ↦ C (a i)) h X))
      change (aeval z) P = _
      rw [hmap]; congr 1; funext v c
      simp only [rowMean, map_sum, map_mul, AlgHom.commutes, Algebra.algebraMap_self, RingHom.id_apply]
      refine sum_congr rfl fun i _ ↦ ?_
      by_cases hi : i = h
      · subst hi; simp
      · simp [update_of_ne hi]
    rw [hev]
    exact (mul_eq_zero.mp (by simpa using hmul (update a h z))).resolve_left hz
  have hev_a : P.eval (a h) = H W S ι (rowMean W p a) := by
    have hmap := map_H (aeval (a h)) W S ι (rowMean W p (update (fun i ↦ C (a i)) h X))
    change (aeval (a h)) P = _
    rw [hmap]; congr 1; funext v c
    simp only [rowMean, map_sum, map_mul, AlgHom.commutes, Algebra.algebraMap_self, RingHom.id_apply]
    refine sum_congr rfl fun i _ ↦ ?_
    by_cases hi : i = h
    · subst hi; simp
    · simp [update_of_ne hi]
  rw [← hev_a, hP0, eval_zero]

lemma whole_binary_exact {N : ℕ} (hN : 4 ≤ N) (heven : Even N) (W : WeightsN N 3 ℂ)
    (hW : EqSystemN N 3 W) (p : V N) (b h : Fin 3) (ι : V N → Fin 3)
    (hpal : ∀ v ∈ univ.erase p, ι v = b ∨ ι v = h) (a : Fin 3 → ℂ) :
    H W (univ.erase p) ι (rowMean W p a) =
      ∑ i : Fin 3, if (∀ v ∈ univ.erase p, ι v = i) then a i else 0 := by
  set S := univ.erase p
  have hcard : S.card = N - 1 := by simp [S]
  have hodd : Odd S.card := by rcases heven with ⟨m, hm⟩; exact ⟨m - 1, by omega⟩
  have h1le : 1 ≤ S.card := by omega
  -- First prove for pure words (fun _ => 0), then all pure words, then mixed words
  have hpure0 : ∀ v : Fin 3 → ℂ, H W S (fun _ ↦ (0 : Fin 3)) (rowMean W p v) = v 0 := by
    let s : ℂ := (Real.sqrt 2 : ℂ) / 2
    have hs2 : s * s = 1 / 2 := by
      have hsq : (Real.sqrt 2 : ℂ) * (Real.sqrt 2 : ℂ) = 2 := by
        exact_mod_cast Real.mul_self_sqrt (by norm_num : (0 : ℝ) ≤ 2)
      dsimp only [s]; linear_combination hsq / 4
    have hsne : s ≠ 0 := fun h0 ↦ by rw [h0, zero_mul] at hs2; norm_num at hs2
    have hscale_sq (v : Fin 3 → ℂ) (hv0 : v 0 ≠ 0) :
        (1 / 2 : ℂ) * v 0 * H W S (fun _ ↦ 0) (rowMean W p v) =
          (H W S (fun _ ↦ 0) (rowMean W p (fun i ↦ s * v i))) ^ 2 := by
      -- Apply 45-degree rotation to a = v and a' = ε * e₁ over Polynomial ℂ
      let e₁ : Fin 3 → Polynomial ℂ := Pi.single 1 X
      let vP : Fin 3 → Polynomial ℂ := fun i ↦ C (v i)
      let mix01 : (S → Bool) → V N → Fin 3 := fun w r ↦ if hr : r ∈ S then (if w ⟨r, hr⟩ then 1 else 0) else 0
      have hrot := H_replica_orthogonal (R := Polynomial ℂ) W S (fun _ ↦ 0) (fun _ ↦ 1)
        (rowMean W p vP) (rowMean W p e₁) (C s) (C s) (-C s) (C s)
        (by rw [← map_mul, ← map_add, hs2]; norm_num)
        (by rw [neg_mul_neg, ← map_mul, ← map_add, hs2]; norm_num)
        (by ring)
      have hdet : C s * C s - C s * (-C s) = 1 := by
        rw [mul_neg, sub_neg_eq_add, ← map_mul, ← map_add, hs2]; norm_num
      rw [hdet, one_pow, one_mul] at hrot
      have hbin_eval (u₁ u₂ : Fin 3 → ℂ) :
          binPair (fun w : S → Bool ↦ H W S (mix01 w) (rowMean W p u₁))
            (fun w : S → Bool ↦ H W S (mix01 w) (rowMean W p u₂)) =
            H W S (fun _ ↦ 0) (rowMean W p u₁) * H W S (fun _ ↦ 1) (rowMean W p u₂) -
            H W S (fun _ ↦ 1) (rowMean W p u₁) * H W S (fun _ ↦ 0) (rowMean W p u₂) := by
        unfold binPair
        have hwf_ne : (fun _ : S ↦ false) ≠ (fun _ : S ↦ true) := fun h ↦ by
          obtain ⟨r, hr⟩ := card_pos.mp (by omega : 0 < S.card); exact Bool.false_ne_true (congrFun h ⟨r, hr⟩)
        rw [← sum_subset (s₁ := {fun _ ↦ false, fun _ ↦ true}) (subset_univ _)]
        · rw [sum_pair hwf_ne]
          have hsf : binSign (R := ℂ) (fun _ : S ↦ false) = 1 := by simp [binSign]
          have hst : binSign (R := ℂ) (fun _ : S ↦ true) = -1 := by simp [binSign, hodd.neg_one_pow]
          have hF (u : Fin 3 → ℂ) : H W S (mix01 fun _ ↦ false) (rowMean W p u) = H W S (fun _ ↦ 0) (rowMean W p u) :=
            H_congr_word W S (fun r hr ↦ by simp [mix01, hr]) _
          have hT (u : Fin 3 → ℂ) : H W S (mix01 fun _ ↦ true) (rowMean W p u) = H W S (fun _ ↦ 1) (rowMean W p u) :=
            H_congr_word W S (fun r hr ↦ by simp [mix01, hr]) _
          change binSign (fun _ : S ↦ false) * H W S (mix01 fun _ ↦ false) (rowMean W p u₁) *
              H W S (mix01 fun _ ↦ true) (rowMean W p u₂) +
            binSign (fun _ : S ↦ true) * H W S (mix01 fun _ ↦ true) (rowMean W p u₁) *
              H W S (mix01 fun _ ↦ false) (rowMean W p u₂) = _
          rw [hsf, hst, hF, hT, hF, hT]; ring
        · intro w _ hw; simp only [mem_insert, mem_singleton, not_or] at hw
          have hnon : ¬ ∃ c : Fin 3, ∀ r ∈ S, mix01 w r = c := by
            rintro ⟨c, hc⟩
            have hexF : ∃ x : S, w x = false := by
              by_contra hn; push Not at hn; exact hw.2 (funext fun x ↦ Bool.eq_true_of_not_eq_false (hn x))
            have hexT : ∃ x : S, w x = true := by
              by_contra hn; push Not at hn; exact hw.1 (funext fun x ↦ Bool.eq_false_of_not_eq_true (hn x))
            obtain ⟨xF, hxF⟩ := hexF; obtain ⟨xT, hxT⟩ := hexT
            have h1 : (0 : Fin 3) = c := by simpa [mix01, xF.2, hxF] using hc xF.1 xF.2
            have h2 : (1 : Fin 3) = c := by simpa [mix01, xT.2, hxT] using hc xT.1 xT.2
            exact (by decide : (0 : Fin 3) ≠ 1) (h1.trans h2.symm)
          have hav : ∀ r ∈ S, mix01 w r ≠ 2 := fun r hr ↦ by
            dsimp only [mix01]; rw [dif_pos hr]; cases w ⟨r, hr⟩ <;> decide
          dsimp only; rw [H_odd_mixed_zero hN heven W hW p (mix01 w) 2 hnon hav u₁, mul_zero, zero_mul]
      -- Evaluate hrot at every ε : ℂ
      have heps (ε : ℂ) :
          -(1 / 2 : ℂ) * v 0 ^ 2 * H W S (fun _ ↦ 0) (rowMean W p v) * H W S (fun _ ↦ 1) (rowMean W p (Pi.single (1 : Fin 3) ε)) =
            v 0 * ε * H W S (fun _ ↦ 0) (rowMean W p (fun i ↦ s * v i + s * (Pi.single (1 : Fin 3) ε : Fin 3 → ℂ) i)) *
              H W S (fun _ ↦ 0) (rowMean W p (fun i ↦ (-s) * v i + s * (Pi.single (1 : Fin 3) ε : Fin 3 → ℂ) i)) := by
        have hrot_ev := congrArg (Polynomial.eval ε) hrot
        have hmap_bin (μ₁ μ₂ : V N → Fin 3 → Polynomial ℂ) :
            eval ε (binPair (fun w : S → Bool ↦ H W S (mix01 w) μ₁) (fun w : S → Bool ↦ H W S (mix01 w) μ₂)) =
            binPair (fun w : S → Bool ↦ H W S (mix01 w) (fun r c ↦ (μ₁ r c).eval ε))
              (fun w : S → Bool ↦ H W S (mix01 w) (fun r c ↦ (μ₂ r c).eval ε)) := by
          unfold binPair; rw [eval_finsetSum]
          refine sum_congr rfl fun w _ ↦ ?_
          have hH (τ : V N → Fin 3 → Polynomial ℂ) (w' : S → Bool) :
              eval ε (H W S (mix01 w') τ) = H W S (mix01 w') (fun r c ↦ (τ r c).eval ε) := by
            simpa [aeval_def, eval₂_eq_eval_map] using map_H (aeval ε) W S (mix01 w') τ
          dsimp only; rw [eval_mul, eval_mul, show eval ε (binSign w) = binSign w from map_binSign (evalRingHom ε) w, hH μ₁ w, hH μ₂ (fun x ↦ !w x)]
        rw [hmap_bin, hmap_bin] at hrot_ev
        have hrow_ev (u : Fin 3 → Polynomial ℂ) (f : Fin 3 → ℂ) (hf : ∀ i, (u i).eval ε = f i) :
            (fun r c ↦ (rowMean W p u r c).eval ε) = rowMean W p f := by
          funext r c; simp only [rowMean, eval_finsetSum, eval_mul, algebraMap_eq, eval_C, alg_id, hf]
        have hlin_ev (c₁ c₂ : ℂ) :
            (fun r k ↦ (C c₁ * rowMean W p vP r k + C c₂ * rowMean W p e₁ r k).eval ε) =
            rowMean W p (fun i ↦ c₁ * v i + c₂ * (Pi.single (1 : Fin 3) ε : Fin 3 → ℂ) i) := by
          funext r k; simp only [rowMean, eval_add, eval_mul, eval_C, eval_finsetSum, algebraMap_eq, alg_id, mul_sum, ← sum_add_distrib]
          refine sum_congr rfl fun i _ ↦ ?_
          have hei : (e₁ i).eval ε = (Pi.single (1 : Fin 3) ε : Fin 3 → ℂ) i := by by_cases hi : i = 1 <;> simp [e₁, hi]
          rw [hei]; dsimp only [vP]; rw [eval_C]; ring
        have he1_ev : (fun r c ↦ (rowMean W p e₁ r c).eval ε) = rowMean W p (Pi.single 1 ε) :=
          hrow_ev e₁ (Pi.single 1 ε) fun i ↦ by by_cases hi : i = 1 <;> simp [e₁, hi]
        have hv_ev : (fun r c ↦ (rowMean W p vP r c).eval ε) = rowMean W p v :=
          hrow_ev vP v fun i ↦ by simp [vP]
        have hlin1 := hlin_ev s s
        have hlin2 : (fun r k ↦ (-C s * rowMean W p vP r k + C s * rowMean W p e₁ r k).eval ε) =
            rowMean W p (fun i ↦ (-s) * v i + s * (Pi.single (1 : Fin 3) ε : Fin 3 → ℂ) i) := by
          simpa [C_neg] using hlin_ev (-s) s
        rw [hlin1, hlin2, hv_ev, he1_ev, hbin_eval, hbin_eval] at hrot_ev
        set x := fun i : Fin 3 ↦ s * v i + s * (Pi.single (1 : Fin 3) ε : Fin 3 → ℂ) i
        set y := fun i : Fin 3 ↦ (-s) * v i + s * (Pi.single (1 : Fin 3) ε : Fin 3 → ℂ) i
        have hcx := H_odd_pure_cross hN heven W hW p 0 1 x
        have hcy := H_odd_pure_cross hN heven W hW p 0 1 y
        have hce := H_odd_pure_cross hN heven W hW p 0 1 (Pi.single 1 ε)
        have hH0e : H W S (fun _ ↦ 0) (rowMean W p (Pi.single 1 ε)) = 0 := by
          by_cases hε : ε = 0
          · subst hε; rw [show rowMean W p (Pi.single (1 : Fin 3) (0 : ℂ)) = fun _ _ ↦ 0 by funext r c; simp [rowMean],
              H_zero, subHaf_odd_eq_zero W S hodd, map_zero]
          · simp only [Pi.single_eq_same, Pi.single_eq_of_ne (by decide : (0 : Fin 3) ≠ 1), zero_mul] at hce
            exact (mul_eq_zero.mp hce).resolve_left hε
        rw [hH0e, mul_zero, sub_zero] at hrot_ev
        have hxy : x 0 * y 0 * (H W S (fun _ ↦ 0) (rowMean W p x) * H W S (fun _ ↦ 1) (rowMean W p y) -
            H W S (fun _ ↦ 1) (rowMean W p x) * H W S (fun _ ↦ 0) (rowMean W p y)) =
            (x 0 * y 1 - x 1 * y 0) * H W S (fun _ ↦ 0) (rowMean W p x) * H W S (fun _ ↦ 0) (rowMean W p y) := by
          linear_combination x 0 * H W S (fun _ ↦ 0) (rowMean W p x) * (-hcy) + y 0 * H W S (fun _ ↦ 0) (rowMean W p y) * hcx
        have hprod0 : x 0 * y 0 = -(1 / 2 : ℂ) * v 0 ^ 2 := by
          dsimp only [x, y]; simp only [Pi.single_eq_of_ne (by decide : (0 : Fin 3) ≠ 1), mul_zero, add_zero]
          linear_combination -v 0 ^ 2 * hs2
        have hdetxy : x 0 * y 1 - x 1 * y 0 = v 0 * ε := by simp only [x, y]; simp; linear_combination 2 * v 0 * ε * hs2
        rw [hrot_ev, hprod0, hdetxy] at hxy; linear_combination hxy
      -- Compare coeff 1 in ε as polynomials in Polynomial ℂ
      let PL : Polynomial ℂ := C (-(1 / 2 : ℂ) * v 0 ^ 2 * H W S (fun _ ↦ 0) (rowMean W p v)) *
        H W S (fun _ ↦ 1) (rowMean W p e₁)
      let PR : Polynomial ℂ := C (v 0) * X *
        H W S (fun _ ↦ 0) (rowMean W p (fun i ↦ C (s * v i) + C s * e₁ i)) *
        H W S (fun _ ↦ 0) (rowMean W p (fun i ↦ C ((-s) * v i) + C s * e₁ i))
      have hPeq : PL = PR := sub_eq_zero.mp (poly_eq_zero_of_eval_pos_real _ fun ε _ ↦ by
        rw [eval_sub, sub_eq_zero]; dsimp only [PL, PR]
        simp only [eval_mul, eval_C, eval_X, eval_H_rowMean]
        have he1 (c : ℂ) : (fun i ↦ (C (c * v i) + C s * e₁ i).eval (ε : ℂ)) =
            fun i ↦ c * v i + s * (Pi.single (1 : Fin 3) (ε : ℂ) : Fin 3 → ℂ) i := by
          funext i; by_cases hi : i = 1 <;> simp [e₁, hi]
        rw [show (fun i ↦ (e₁ i).eval (ε : ℂ)) = Pi.single 1 (ε : ℂ) by funext i; by_cases hi : i = 1 <;> simp [e₁, hi],
          he1 s, he1 (-s)]
        exact heps ε)
      have hc1 := congrArg (fun P ↦ coeff P 1) hPeq
      have hL1 : coeff PL 1 = -(1 / 2 : ℂ) * v 0 ^ 2 * H W S (fun _ ↦ 0) (rowMean W p v) := by
        dsimp only [PL]; rw [coeff_C_mul]
        have he1' : e₁ = fun i ↦ C ((Pi.single (1 : Fin 3) (1 : ℂ) : Fin 3 → ℂ) i) * X := by
          funext i; by_cases hi : i = 1 <;> simp [e₁, hi]
        rw [he1', H_scale_rowMean W S p (fun _ ↦ 1) (Pi.single 1 1) 1 h1le, Hdeg_one_rowMean (by omega) W hW p, sum_eq_single 1]
        · simp
        · intro c _ hc1'; exact if_neg fun hc ↦ by obtain ⟨r, hr⟩ := card_pos.mp (by omega : 0 < S.card); exact hc1' (hc r hr).symm
        · simp
      have hR1 : coeff PR 1 = -v 0 * (H W S (fun _ ↦ 0) (rowMean W p (fun i ↦ s * v i))) ^ 2 := by
        dsimp only [PR]
        rw [mul_assoc (C (v 0)), mul_assoc (C (v 0)), mul_assoc X, coeff_C_mul, coeff_X_mul, coeff_zero_eq_eval_zero, eval_mul,
          eval_H_rowMean, eval_H_rowMean]
        have he0 (c : ℂ) : (fun i ↦ (C (c * v i) + C s * e₁ i).eval 0) = fun i ↦ c * v i := by
          funext i; by_cases hi : i = 1 <;> simp [e₁, hi]
        rw [he0 s, he0 (-s), show rowMean W p (fun i ↦ (-s) * v i) = fun r k ↦ -(rowMean W p (fun i ↦ s * v i) r k) by
          funext r k; simp only [rowMean, ← sum_neg_distrib]; exact sum_congr rfl fun _ _ ↦ by ring,
          H_neg_odd W S hodd]; ring
      rw [hL1, hR1] at hc1
      exact mul_left_cancel₀ (neg_ne_zero.mpr hv0) (by linear_combination hc1)
    -- Now kill degree > 1 on line t ↦ t • v
    have hv_nz (v : Fin 3 → ℂ) (hv0 : v 0 ≠ 0) : H W S (fun _ ↦ 0) (rowMean W p v) = v 0 := by
      let f : Polynomial ℂ := H W S (fun _ ↦ 0) (rowMean W p (fun i ↦ C (v i) * X))
      have hf_eval (t : ℂ) : f.eval t = H W S (fun _ ↦ 0) (rowMean W p (fun i ↦ t * v i)) := by
        rw [eval_H_rowMean]; congr 1; funext r k; simp only [rowMean, eval_mul, eval_C, eval_X, mul_comm (v _)]
      have hf_eq : C (1 / 2 * v 0) * X * f = (f.comp (C s * X)) ^ 2 := sub_eq_zero.mp (poly_eq_zero_of_eval_ne_zero _ fun t ht ↦ by
        rw [eval_sub, sub_eq_zero, eval_mul, eval_mul, eval_C, eval_X, eval_pow, eval_comp, eval_mul, eval_C, eval_X,
          hf_eval t, hf_eval (s * t)]
        have hsq := hscale_sq (fun i ↦ t * v i) (mul_ne_zero ht hv0)
        have : (fun i ↦ s * (t * v i)) = fun i ↦ s * t * v i := funext fun _ ↦ by ring
        rw [this] at hsq; linear_combination hsq)
      have hf0 : f.coeff 0 = 0 := by
        rw [coeff_zero_eq_eval_zero, hf_eval 0,
          show rowMean W p (fun i ↦ (0 : ℂ) * v i) = fun _ _ ↦ 0 by funext r k; simp [rowMean],
          H_zero, subHaf_odd_eq_zero W S hodd, map_zero]
      have hf1 : f.coeff 1 = v 0 := by
        rw [H_scale_rowMean W S p (fun _ ↦ 0) v 1 h1le, Hdeg_one_rowMean (by omega) W hW p, sum_eq_single 0]
        · simp
        · intro c _ hc0; exact if_neg fun hc ↦ by obtain ⟨r, hr⟩ := card_pos.mp (by omega : 0 < S.card); exact hc0 (hc r hr).symm
        · simp
      have hfne : f ≠ 0 := fun h0 ↦ hv0 (by rw [h0, coeff_zero] at hf1; exact hf1.symm)
      have hdegL : (C (1 / 2 * v 0) * X * f).natDegree = 1 + f.natDegree := by
        have hcne : C (1 / 2 * v 0) * X ≠ 0 := mul_ne_zero (C_ne_zero.mpr (mul_ne_zero (by norm_num) hv0)) X_ne_zero
        rw [natDegree_mul hcne hfne, natDegree_C_mul_X _ (mul_ne_zero (by norm_num) hv0)]
      have hdegR : ((f.comp (C s * X)) ^ 2).natDegree = 2 * f.natDegree := by
        rw [natDegree_pow, natDegree_comp, natDegree_C_mul_X _ hsne, mul_one]
      have hdeg1 : f.natDegree = 1 := by have := congrArg natDegree hf_eq; rw [hdegL, hdegR] at this; omega
      have hf_lin : f = C (v 0) * X := by
        ext k; rcases k with _ | _ | k
        · simp [hf0]
        · simp [hf1]
        · rw [coeff_eq_zero_of_natDegree_lt (by omega), coeff_C_mul_X, if_neg (by omega)]
      have := hf_eval 1; rw [hf_lin] at this; simpa using this.symm
    intro v
    simpa using H_rowMean_eq_of_update_ne_zero W S p (fun _ ↦ 0) 0 v X fun z hz ↦ by
      rw [hv_nz (update v 0 z) (by simp [hz])]; simp
  -- Deduce for all pure words c : Fin 3
  have hpure (c : Fin 3) (v : Fin 3 → ℂ) : H W S (fun _ ↦ c) (rowMean W p v) = v c := by
    have hnz (u : Fin 3 → ℂ) (hu0 : u 0 ≠ 0) : H W S (fun _ ↦ c) (rowMean W p u) = u c := by
      have hcr := H_odd_pure_cross hN heven W hW p 0 c u
      rw [hpure0 u] at hcr; exact mul_left_cancel₀ hu0 (by linear_combination -hcr)
    have h := H_rowMean_eq_of_update_ne_zero W S p (fun _ ↦ c) 0 v (if c = 0 then X else C (v c)) fun z hz ↦ by
      rw [hnz (update v 0 z) (by simp [hz])]; by_cases hc : c = 0 <;> simp [hc]
    rw [h]; split_ifs with hc <;> simp [hc]
  -- Combine pure and mixed cases
  by_cases hconst : ∃ c : Fin 3, ∀ v ∈ S, ι v = c
  · obtain ⟨c, hc⟩ := hconst
    rw [H_congr_word W S hc, hpure c a, sum_eq_single c]
    · exact (if_pos hc).symm
    · intro i _ hic; exact if_neg fun hi ↦ by
        obtain ⟨r, hr⟩ := card_pos.mp (by omega : 0 < S.card); exact hic ((hi r hr).symm.trans (hc r hr))
    · simp
  · have hex3 : ∃ k : Fin 3, k ≠ b ∧ k ≠ h := by fin_cases b <;> fin_cases h <;> decide
    obtain ⟨k, hkb, hkh⟩ := hex3
    have hav : ∀ v ∈ S, ι v ≠ k := fun v hv ↦ by rcases hpal v hv with h1 | h1 <;> rw [h1] <;> exact Ne.symm ‹_›
    rw [H_odd_mixed_zero hN heven W hW p ι k hconst hav a]
    symm; refine sum_eq_zero fun i _ ↦ if_neg fun hi ↦ hconst ⟨i, hi⟩

end Step1Binary

/- Section 5: Step 2 — Color-Diagonality of Edge Weights -/

section Step2Diagonal

open Polynomial

lemma omitted_pure_constant {N : ℕ} (hN : 6 ≤ N) (heven : Even N) (W : WeightsN N 3 ℂ)
    (hW : EqSystemN N 3 W) {p q : V N} (hpq : p ≠ q) (b h : Fin 3) (hbh : b ≠ h) (a : Fin 3 → ℂ) :
    H W ((univ.erase p).erase q) (fun _ ↦ b) (rowMean W p a) =
      subHaf W ((univ.erase p).erase q) (fun _ ↦ b) := by
  set S := (univ.erase p).erase q
  have hqnot : q ∉ S := notMem_erase q _
  have hS_ins : insert q S = univ.erase p := insert_erase (mem_erase.mpr ⟨hpq.symm, mem_univ q⟩)
  have hcard : S.card = N - 2 := by
    rw [card_erase_of_mem (mem_erase.mpr ⟨hpq.symm, mem_univ q⟩), card_erase_of_mem (mem_univ p), card_univ, Fintype.card_fin]; omega
  have hevS : Even S.card := by rcases heven with ⟨m, hm⟩; exact ⟨m - 1, by omega⟩
  let s : ℂ := (Real.sqrt 2 : ℂ) / 2
  have hs2 : s * s = 1 / 2 := by
    have hsq : (Real.sqrt 2 : ℂ) * (Real.sqrt 2 : ℂ) = 2 := by exact_mod_cast Real.mul_self_sqrt (by norm_num : (0 : ℝ) ≤ 2)
    dsimp only [s]; linear_combination hsq / 4
  let mix : (S → Bool) → V N → Fin 3 := fun w v ↦ if hv : v ∈ S then (if w ⟨v, hv⟩ then h else b) else h
  let d (u : Fin 3 → ℂ) : ℂ := rowMean W p u q h
  have hshift_coeff1 (u : Fin 3 → ℂ) (lam : ℂ) (w : S → Bool) :
      coeff (H W S (mix w) (fun v c ↦ C (rowMean W p u v c) + C (lam * edgeMatrix W (q, h) (v, c)) * X)) 1 =
        lam * ((if w = fun _ ↦ true then u h else 0) - d u * H W S (mix w) (rowMean W p u)) := by
    rw [H_coeff_linear_shift]
    have hsum : ∑ r ∈ S, (lam * edgeMatrix W (q, h) (r, mix w r)) * H W (S.erase r) (mix w) (rowMean W p u) =
        lam * ∑ r ∈ S, edgeMatrix W (q, h) (r, mix w r) * H W (S.erase r) (mix w) (rowMean W p u) := by
      rw [mul_sum]; exact sum_congr rfl fun _ _ ↦ by ring
    rw [hsum]; congr 1
    have hins := H_insert (R := ℂ) W hqnot (mix w) (rowMean W p u)
    have hmq : mix w q = h := by simp [mix, hqnot]
    rw [hS_ins, hmq] at hins
    have hwb := whole_binary_exact (by omega) heven W hW p b h (mix w) (fun v _ ↦ by
      by_cases hvS : v ∈ S
      · simp only [mix, dif_pos hvS]; cases w ⟨v, hvS⟩ <;> simp
      · simp [mix, hvS]) u
    have hiff : (∀ v ∈ univ.erase p, mix w v = h) ↔ w = fun _ ↦ true := by
      refine ⟨fun hv ↦ funext fun ⟨r, hr⟩ ↦ ?_, fun h' v _ ↦ by subst h'; by_cases hvS : v ∈ S <;> simp [mix, hvS]⟩
      have h1 := hv r (mem_of_mem_erase hr); simp only [mix, dif_pos hr] at h1
      cases hw : w ⟨r, hr⟩
      · rw [hw] at h1; exact absurd h1 hbh
      · rfl
    have hsum3 : (∑ i : Fin 3, if (∀ v ∈ univ.erase p, mix w v = i) then u i else 0) = if w = fun _ ↦ true then u h else 0 := by
      rw [sum_eq_single h]
      · rw [if_congr hiff rfl rfl]
      · intro i _ hih; exact if_neg fun hi ↦ hih (by simpa [hmq] using (hi q (mem_erase.mpr ⟨hpq.symm, mem_univ q⟩)).symm)
      · simp
    rw [hsum3] at hwb; rw [hwb] at hins; dsimp only [d]; linear_combination -hins
  have hshift_coeff0 (u : Fin 3 → ℂ) (lam : ℂ) (w : S → Bool) :
      coeff (H W S (mix w) (fun v c ↦ C (rowMean W p u v c) + C (lam * edgeMatrix W (q, h) (v, c)) * X)) 0 =
        H W S (mix w) (rowMean W p u) := by
    rw [coeff_zero_eq_eval_zero]
    simpa [aeval_def, eval₂_eq_eval_map] using
      (map_H (aeval (0 : ℂ)) W S (mix w)
        (fun v c ↦ C (rowMean W p u v c) + C (lam * edgeMatrix W (q, h) (v, c)) * X)).trans (by congr 1; funext v c; simp)
  have hmul_ah (u : Fin 3 → ℂ) : u h * H W S (fun _ ↦ b) (rowMean W p u) = u h * subHaf W S (fun _ ↦ b) := by
    let μ₁ : V N → Fin 3 → Polynomial ℂ := fun v c ↦ C (rowMean W p u v c)
    let ν₂ : V N → Fin 3 → Polynomial ℂ := fun v c ↦ C (rowMean W p u v c) + C (edgeMatrix W (q, h) (v, c)) * X
    have hrot := H_replica_orthogonal (R := Polynomial ℂ) W S (fun _ ↦ b) (fun _ ↦ h) μ₁ ν₂
      (C s) (C s) (-C s) (C s)
      (by rw [← map_mul, ← map_add, hs2]; norm_num)
      (by rw [neg_mul_neg, ← map_mul, ← map_add, hs2]; norm_num)
      (by ring)
    have hdet : C s * C s - C s * (-C s) = 1 := by
      rw [mul_neg, sub_neg_eq_add, ← map_mul, ← map_add, hs2]; norm_num
    rw [hdet, one_pow, one_mul] at hrot
    have hmix_bin (τ₁ τ₂ : V N → Fin 3 → Polynomial ℂ) :
        binPair (fun w : S → Bool ↦ H W S (fun v ↦ if hv : v ∈ S then (if w ⟨v, hv⟩ then h else b) else b) τ₁)
          (fun w : S → Bool ↦ H W S (fun v ↦ if hv : v ∈ S then (if w ⟨v, hv⟩ then h else b) else b) τ₂) =
        ∑ w : S → Bool, binSign w * H W S (mix w) τ₁ * H W S (mix fun x ↦ !w x) τ₂ := by
      unfold binPair; refine sum_congr rfl fun w _ ↦ ?_
      have heq (w' : S → Bool) (τ : V N → Fin 3 → Polynomial ℂ) :
          H W S (fun v ↦ if hv : v ∈ S then (if w' ⟨v, hv⟩ then h else b) else b) τ = H W S (mix w') τ :=
        H_congr_word W S (fun v hv ↦ by simp [mix, hv]) τ
      dsimp only; rw [heq w, heq (fun x ↦ !w x)]
    rw [hmix_bin, hmix_bin] at hrot
    let u2 : Fin 3 → ℂ := fun i ↦ (2 * s) * u i
    have hA_eq : (fun v k ↦ C s * μ₁ v k + C s * ν₂ v k) =
        fun v k ↦ C (rowMean W p u2 v k) + C (s * edgeMatrix W (q, h) (v, k)) * X := by
      funext v k; dsimp only [μ₁, ν₂, rowMean, u2]
      simp only [alg_id, map_sum, map_mul, mul_sum, mul_add]
      rw [← add_assoc]; congr 1
      · rw [← sum_add_distrib]; exact sum_congr rfl fun _ _ ↦ by simp only [← map_mul, ← map_add]; congr 1; ring
      · rw [← mul_assoc, ← map_mul]
    have hB_eq : (fun v k ↦ -C s * μ₁ v k + C s * ν₂ v k) =
        fun v k ↦ C (rowMean W p 0 v k) + C (s * edgeMatrix W (q, h) (v, k)) * X := by
      funext v k; dsimp only [μ₁, ν₂, rowMean]
      simp only [Pi.zero_apply, zero_mul, sum_const_zero, map_zero, zero_add, mul_add, ← mul_assoc, ← map_mul]
      rw [map_mul]; ring
    have hR0_eq : μ₁ = fun v k ↦ C (rowMean W p u v k) + C (0 * edgeMatrix W (q, h) (v, k)) * X := by funext v k; simp [μ₁]
    have hR1_eq : ν₂ = fun v k ↦ C (rowMean W p u v k) + C (1 * edgeMatrix W (q, h) (v, k)) * X := by funext v k; simp [ν₂]
    rw [hA_eq, hB_eq] at hrot
    have hc1 := congrArg (fun P ↦ coeff P 1) hrot
    have hc0 := congrArg (fun P ↦ coeff P 0) hrot
    have hbin_c0 (P Q : (S → Bool) → Polynomial ℂ) :
        coeff (∑ w : S → Bool, binSign w * P w * Q (fun x ↦ !(w x))) 0 =
        ∑ w : S → Bool, binSign w * (P w).coeff 0 * (Q (fun x ↦ !(w x))).coeff 0 := by
      rw [finsetSum_coeff]; refine sum_congr rfl fun w _ ↦ ?_
      rw [← map_binSign C w, mul_assoc, coeff_C_mul, mul_coeff_zero]; ring
    have hbin_c1 (P Q : (S → Bool) → Polynomial ℂ) :
        coeff (∑ w : S → Bool, binSign w * P w * Q (fun x ↦ !(w x))) 1 =
        ∑ w : S → Bool, binSign w * ((P w).coeff 1 * (Q (fun x ↦ !(w x))).coeff 0 + (P w).coeff 0 * (Q (fun x ↦ !(w x))).coeff 1) := by
      rw [finsetSum_coeff]; refine sum_congr rfl fun w _ ↦ ?_
      rw [← map_binSign C w, mul_assoc, coeff_C_mul, coeff_mul, Finset.Nat.sum_antidiagonal_succ,
        Finset.Nat.antidiagonal_zero, sum_singleton]; ring
    rw [hbin_c0 (fun w ↦ H W S (mix w) _) (fun w ↦ H W S (mix w) _),
      hbin_c0 (fun w ↦ H W S (mix w) μ₁) (fun w ↦ H W S (mix w) ν₂)] at hc0
    rw [hbin_c1 (fun w ↦ H W S (mix w) _) (fun w ↦ H W S (mix w) _),
      hbin_c1 (fun w ↦ H W S (mix w) μ₁) (fun w ↦ H W S (mix w) ν₂)] at hc1
    rw [hR0_eq, hR1_eq] at hc0 hc1
    simp only [hshift_coeff0, hshift_coeff1] at hc0 hc1
    simp only [zero_mul, zero_add, one_mul, Pi.zero_apply] at hc0 hc1
    have hd0 : d 0 = 0 := by simp [d, rowMean]
    have hd2 : s * d u2 = d u := by
      dsimp only [d, rowMean, u2]; rw [mul_sum]; exact sum_congr rfl fun i _ ↦ by linear_combination u i * edgeMatrix W (p, i) (q, h) * 2 * hs2
    have hF0 : H W S (mix fun _ ↦ false) (rowMean W p 0) = subHaf W S (fun _ ↦ b) := by
      rw [show rowMean W p (0 : Fin 3 → ℂ) = fun _ _ ↦ 0 by funext _ _; simp [rowMean], H_zero, alg_id]
      exact subHaf_congr_word W S fun v hv ↦ by simp [mix, hv]
    have hFu : H W S (mix fun _ ↦ false) (rowMean W p u) = H W S (fun _ ↦ b) (rowMean W p u) :=
      H_congr_word W S (fun v hv ↦ by simp [mix, hv]) _
    have hst : binSign (R := ℂ) (fun _ : S ↦ true) = 1 := by simp [binSign, hevS.neg_one_pow]
    have hsf : binSign (R := ℂ) (fun _ : S ↦ false) = 1 := by simp [binSign]
    set K₁ : ℂ := ∑ w : S → Bool, binSign w * H W S (mix w) (rowMean W p u2) * H W S (mix fun x ↦ !w x) (rowMean W p 0)
    set K₂ : ℂ := ∑ w : S → Bool, binSign w * H W S (mix w) (rowMean W p u) * H W S (mix fun x ↦ !w x) (rowMean W p u)
    change K₁ = K₂ at hc0
    have hLsum : ∑ w : S → Bool, binSign w *
        (s * ((if w = fun _ ↦ true then u2 h else 0) - d u2 * H W S (mix w) (rowMean W p u2)) *
            H W S (mix fun x ↦ !w x) (rowMean W p 0) +
          H W S (mix w) (rowMean W p u2) *
            (s * ((if (fun x ↦ !w x) = fun _ ↦ true then 0 else 0) - d 0 * H W S (mix fun x ↦ !w x) (rowMean W p 0)))) =
        u h * subHaf W S (fun _ ↦ b) - d u * K₁ := by
      simp only [ite_self, hd0, zero_mul, sub_zero, mul_zero, add_zero]
      have hsplit : ∑ w : S → Bool, binSign w * (s * ((if w = fun _ ↦ true then u2 h else 0) - d u2 * H W S (mix w) (rowMean W p u2)) * H W S (mix fun x ↦ !w x) (rowMean W p 0)) =
          (∑ w : S → Bool, binSign w * (s * (if w = fun _ ↦ true then u2 h else 0)) * H W S (mix fun x ↦ !w x) (rowMean W p 0)) - (s * d u2) * K₁ := by
        dsimp only [K₁]; rw [mul_sum, ← sum_sub_distrib]; exact sum_congr rfl fun _ _ ↦ by ring
      rw [hsplit, hd2]; refine congrArg (· - d u * K₁) ?_
      rw [sum_eq_single (fun _ ↦ true) (fun w _ hw ↦ by simp [hw]) (by simp), hst, if_pos rfl, one_mul,
        show (fun _ : S ↦ !true) = fun _ ↦ false from rfl, hF0]
      dsimp only [u2]; linear_combination 2 * u h * subHaf W S (fun _ ↦ b) * hs2
    have hRsum : ∑ w : S → Bool, binSign w *
        (H W S (mix w) (rowMean W p u) * ((if (fun x ↦ !w x) = fun _ ↦ true then u h else 0) - d u * H W S (mix fun x ↦ !w x) (rowMean W p u))) =
        u h * H W S (fun _ ↦ b) (rowMean W p u) - d u * K₂ := by
      have hsplit : ∑ w : S → Bool, binSign w * (H W S (mix w) (rowMean W p u) * ((if (fun x ↦ !w x) = fun _ ↦ true then u h else 0) - d u * H W S (mix fun x ↦ !w x) (rowMean W p u))) =
          (∑ w : S → Bool, binSign w * H W S (mix w) (rowMean W p u) * (if (fun x ↦ !w x) = fun _ ↦ true then u h else 0)) - d u * K₂ := by
        dsimp only [K₂]; rw [mul_sum, ← sum_sub_distrib]; exact sum_congr rfl fun _ _ ↦ by ring
      rw [hsplit]; refine congrArg (· - d u * K₂) ?_
      rw [sum_eq_single (fun _ ↦ false) (fun w _ hw ↦ by
        rw [if_neg fun h1 ↦ hw (funext fun x ↦ by have := congrFun h1 x; cases h2 : w x <;> simp [h2] at this ⊢), mul_zero]) (by simp),
        hsf, one_mul, show (fun _ : S ↦ !false) = fun _ ↦ true from rfl, if_pos rfl, hFu]; ring
    have hc1' : u h * subHaf W S (fun _ ↦ b) - d u * K₁ = u h * H W S (fun _ ↦ b) (rowMean W p u) - d u * K₂ := by
      rw [← hLsum, ← hRsum]; exact hc1
    linear_combination -hc1' - d u * hc0
  simpa using H_rowMean_eq_of_update_ne_zero W S p (fun _ ↦ b) h a (C (subHaf W S (fun _ ↦ b))) fun z hz ↦
    mul_left_cancel₀ hz (by simpa using hmul_ah (update a h z))


noncomputable def pureCofactor {N D : ℕ} (W : WeightsN N D ℂ) (b : Fin D) (p q : V N) : ℂ :=
  if p = q then 0 else subHaf W ((univ.erase p).erase q) (fun _ ↦ b)

lemma pureCofactor_symm {N D : ℕ} (W : WeightsN N D ℂ) (b : Fin D) (p q : V N) :
    pureCofactor W b p q = pureCofactor W b q p := by
  unfold pureCofactor; by_cases h : p = q
  · simp [h]
  · simp [h, Ne.symm h, erase_right_comm]

lemma pureCofactor_diag_sum {N D : ℕ} (hN : 0 < N) (W : WeightsN N D ℂ) (hW : EqSystemN N D W)
    (i b : Fin D) (p : V N) :
    ∑ r : V N, edgeMatrix W (p, i) (r, b) * pureCofactor W b r p = if i = b then 1 else 0 := by
  have h1 : ∑ r : V N, edgeMatrix W (p, i) (r, b) * pureCofactor W b r p =
      pmSumN N D W (update (fun _ ↦ b) p i) := by
    have hsub : pmSumN N D W (update (fun _ ↦ b) p i) =
        ∑ r ∈ univ.erase p, edgeMatrix W (p, update (fun _ ↦ b) p i p) (r, update (fun _ ↦ b) p i r) *
          subHaf W ((univ.erase p).erase r) (update (fun _ ↦ b) p i) := by
      rw [← subHaf_univ]
      conv_lhs => rw [← insert_erase (mem_univ p)]
      exact subHaf_insert W (notMem_erase p univ) _
    rw [hsub, ← add_sum_erase univ _ (mem_univ p), edgeMatrix_same, zero_mul, zero_add]
    refine sum_congr rfl fun r hr ↦ ?_
    have hrp : r ≠ p := (mem_erase.mp hr).1
    rw [update_self, update_of_ne hrp, pureCofactor, if_neg hrp, erase_right_comm]
    congr 1; exact (subHaf_congr_word W ((univ.erase p).erase r) fun v hv ↦ update_of_ne (mem_erase.mp (mem_of_mem_erase hv)).1 i (fun _ ↦ b)).symm
  rw [h1, hW]
  by_cases hib : i = b
  · subst hib; rw [if_pos rfl, if_pos ((allEqual_iff_const hN _).mpr ⟨i, fun v ↦ by by_cases h : v = p <;> simp [h]⟩)]
  · rw [if_neg hib, if_neg]; intro hall
    obtain ⟨c, hc⟩ := (allEqual_iff_const hN _).mp hall
    have hN2 : 2 ≤ N := by
      by_contra hlt
      have hN1 : N = 1 := by omega
      have hodd : Odd (Fintype.card (V N)) := by simp [hN1]
      have h0 : pmSumN N D W (fun _ ↦ b) = 0 := by rw [pmSumN_eq_haf]; exact haf_odd_eq_zero hodd _ _
      have h1' := hW (fun _ ↦ b); rw [if_pos ((allEqual_iff_const hN _).mpr ⟨b, fun _ ↦ rfl⟩)] at h1'
      exact zero_ne_one (h0.symm.trans h1')
    obtain ⟨q, hqp⟩ : ∃ q : V N, q ≠ p := by
      by_cases hp0 : p = ⟨0, hN⟩
      · exact ⟨⟨1, by omega⟩, by intro h; rw [hp0] at h; exact (by decide : (1 : ℕ) ≠ 0) (congrArg Fin.val h)⟩
      · exact ⟨⟨0, hN⟩, Ne.symm hp0⟩
    have h1' : i = c := by simpa using hc p
    have h2' : b = c := by simpa [update_of_ne hqp] using hc q
    exact hib (h1'.trans h2'.symm)

theorem edgeMatrix_diag {N : ℕ} (hN : 6 ≤ N) (heven : Even N) (W : WeightsN N 3 ℂ)
    (hW : EqSystemN N 3 W) (p q : V N) (i b : Fin 3) (hib : i ≠ b) :
    edgeMatrix W (p, i) (q, b) = 0 := by
  have hprod_off (u v : V N) (huv : u ≠ v) (c₁ c₂ : Fin 3) :
      ∑ r : V N, edgeMatrix W (u, c₁) (r, c₂) * pureCofactor W c₂ r v = 0 := by
    set S := (univ.erase u).erase v
    have hcard : 2 ≤ S.card := by
      rw [card_erase_of_mem (mem_erase.mpr ⟨huv.symm, mem_univ v⟩), card_erase_of_mem (mem_univ u), card_univ, Fintype.card_fin]; omega
    obtain ⟨h, hhc2⟩ := exists_ne c₂
    have hdeg2 (a : Fin 3 → ℂ) : Hdeg W S 2 (fun _ ↦ c₂) (rowMean W u a) = 0 := by
      let P : Polynomial ℂ := ∑ k ∈ range (S.card + 1), C (Hdeg W S k (fun _ ↦ c₂) (rowMean W u a)) * X ^ k
      have hPconst : P = C (subHaf W S (fun _ ↦ c₂)) := by
        apply sub_eq_zero.mp; refine poly_eq_zero_of_eval_pos_real _ fun t _ ↦ ?_
        rw [eval_sub, eval_C, sub_eq_zero]
        dsimp only [P]; simp only [eval_finsetSum, eval_mul, eval_C, eval_pow, eval_X]
        have hsc := H_scale W S (fun _ ↦ c₂) (t : ℂ) (rowMean W u a)
        have hrm : (fun r k ↦ (t : ℂ) * rowMean W u a r k) = rowMean W u (fun j ↦ (t : ℂ) * a j) := by
          funext r k; simp only [rowMean, mul_sum]; refine sum_congr rfl fun _ _ ↦ by ring
        rw [hrm] at hsc
        calc ∑ k ∈ range (S.card + 1), Hdeg W S k (fun _ ↦ c₂) (rowMean W u a) * (t : ℂ) ^ k
            = ∑ k ∈ range (S.card + 1), (t : ℂ) ^ k * Hdeg W S k (fun _ ↦ c₂) (rowMean W u a) := sum_congr rfl fun _ _ ↦ mul_comm _ _
          _ = H W S (fun _ ↦ c₂) (rowMean W u (fun j ↦ (t : ℂ) * a j)) := hsc.symm
          _ = subHaf W S (fun _ ↦ c₂) := omitted_pure_constant hN heven W hW huv c₂ h hhc2.symm _
      have hc2 := congrArg (fun Q ↦ coeff Q 2) hPconst
      dsimp only [P] at hc2
      rw [finsetSum_coeff, coeff_C, if_neg (by decide)] at hc2
      simp only [coeff_C_mul_X_pow] at hc2
      rwa [sum_ite_eq (range (S.card + 1)) 2, if_pos (mem_range.mpr (by omega))] at hc2
    -- Relate Hdeg W S 2 to the ordered pair sum
    have h2sum (a : Fin 3 → ℂ) :
        ∑ r ∈ S, rowMean W u a r c₂ * ∑ s ∈ S.erase r, rowMean W u a s c₂ * subHaf W (S.erase r |>.erase s) (fun _ ↦ c₂) = 0 := by
      have hdouble : (∑ r ∈ S, rowMean W u a r c₂ * ∑ s ∈ S.erase r, rowMean W u a s c₂ * subHaf W (S.erase r |>.erase s) (fun _ ↦ c₂)) =
          2 * Hdeg W S 2 (fun _ ↦ c₂) (rowMean W u a) := by
        unfold Hdeg
        rw [mul_sum, show (2 : ℂ) = ((2 : ℕ) : ℂ) by norm_num]
        -- Direct fiber calculation
        calc ∑ r ∈ S, rowMean W u a r c₂ * ∑ s ∈ S.erase r, rowMean W u a s c₂ * subHaf W ((S.erase r).erase s) (fun _ ↦ c₂)
            = ∑ p ∈ S.sigma (fun r ↦ S.erase r), rowMean W u a p.1 c₂ * rowMean W u a p.2 c₂ * subHaf W ((S.erase p.1).erase p.2) (fun _ ↦ c₂) := by
              rw [sum_sigma]; refine sum_congr rfl fun r _ ↦ by rw [mul_sum]; exact sum_congr rfl fun s _ ↦ by ring
          _ = ∑ T ∈ S.powersetCard 2, ∑ p ∈ (S.sigma fun r ↦ S.erase r).filter (fun p ↦ ({p.1, p.2} : Finset (V N)) = T),
                rowMean W u a p.1 c₂ * rowMean W u a p.2 c₂ * subHaf W ((S.erase p.1).erase p.2) (fun _ ↦ c₂) := by
              rw [sum_fiberwise_of_maps_to]
              intro ⟨r, s⟩ hp; obtain ⟨hr, hs⟩ := mem_sigma.mp hp
              exact mem_powersetCard.mpr ⟨insert_subset hr (singleton_subset_iff.mpr (mem_of_mem_erase hs)), card_pair (mem_erase.mp hs).1.symm⟩
          _ = ∑ T ∈ S.powersetCard 2, ((2 : ℕ) : ℂ) * ((∏ x ∈ T, rowMean W u a x c₂) * subHaf W (S \ T) (fun _ ↦ c₂)) := by
              refine sum_congr rfl fun T hT ↦ ?_
              obtain ⟨hTS, hT2⟩ := mem_powersetCard.mp hT
              obtain ⟨x, y, hxy, rfl⟩ := card_eq_two.mp hT2
              have hxS : x ∈ S := hTS (mem_insert_self ..)
              have hyS : y ∈ S := hTS (mem_insert_of_mem (mem_singleton_self ..))
              have hfilt : (S.sigma fun r ↦ S.erase r).filter (fun p ↦ ({p.1, p.2} : Finset (V N)) = {x, y}) =
                  {⟨x, y⟩, ⟨y, x⟩} := by
                ext ⟨r, s⟩; simp only [mem_filter, mem_sigma, mem_erase, mem_insert, mem_singleton, Sigma.mk.inj_iff, heq_eq_eq]
                constructor
                · rintro ⟨⟨_, hsr, _⟩, heq⟩
                  have hr : r ∈ ({x, y} : Finset (V N)) := heq ▸ mem_insert_self ..
                  have hs : s ∈ ({x, y} : Finset (V N)) := heq ▸ mem_insert_of_mem (mem_singleton_self ..)
                  simp only [mem_insert, mem_singleton] at hr hs
                  rcases hr with rfl | rfl <;> rcases hs with rfl | rfl
                  · exact absurd rfl hsr
                  · exact Or.inl ⟨rfl, rfl⟩
                  · exact Or.inr ⟨rfl, rfl⟩
                  · exact absurd rfl hsr
                · rintro (⟨rfl, rfl⟩ | ⟨rfl, rfl⟩)
                  · exact ⟨⟨hxS, hxy.symm, hyS⟩, rfl⟩
                  · exact ⟨⟨hyS, hxy, hxS⟩, pair_comm _ _⟩
              rw [hfilt, sum_pair (fun h ↦ hxy (congrArg Sigma.fst h)), prod_pair hxy]
              have hs1 : (S.erase x).erase y = S \ {x, y} := by ext z; simp only [mem_erase, mem_sdiff, mem_insert, mem_singleton]; tauto
              have hs2 : (S.erase y).erase x = S \ {x, y} := by ext z; simp only [mem_erase, mem_sdiff, mem_insert, mem_singleton]; tauto
              rw [hs1, hs2]; push_cast; ring
      rw [hdouble, hdeg2 a, mul_zero]
    -- Polarize h2sum to get ∑ r ∈ S, A(u, c₁; r, c₂) * ∑ s ∈ S.erase r, A(u, c₂; s, c₂) * subHaf = 0
    have hbil : ∑ r ∈ S, edgeMatrix W (u, c₁) (r, c₂) *
        ∑ s ∈ S.erase r, edgeMatrix W (u, c₂) (s, c₂) * subHaf W ((S.erase r).erase s) (fun _ ↦ c₂) = 0 := by
      let B (x y : Fin 3 → ℂ) : ℂ := ∑ r ∈ S, rowMean W u x r c₂ *
        ∑ s ∈ S.erase r, rowMean W u y s c₂ * subHaf W ((S.erase r).erase s) (fun _ ↦ c₂)
      have hBsymm (x y : Fin 3 → ℂ) : B x y = B y x := by
        dsimp only [B]; simp_rw [mul_sum]
        calc ∑ r ∈ S, ∑ s ∈ S.erase r, rowMean W u x r c₂ * (rowMean W u y s c₂ * subHaf W ((S.erase r).erase s) (fun _ ↦ c₂))
            = ∑ r ∈ S, ∑ s ∈ S, if s ≠ r then rowMean W u x r c₂ * (rowMean W u y s c₂ * subHaf W ((S.erase r).erase s) (fun _ ↦ c₂)) else 0 :=
              sum_congr rfl fun r _ ↦ by rw [← sum_filter]; exact sum_congr (by ext s; simp [and_comm]) fun _ _ ↦ rfl
          _ = ∑ s ∈ S, ∑ r ∈ S, if s ≠ r then rowMean W u x r c₂ * (rowMean W u y s c₂ * subHaf W ((S.erase r).erase s) (fun _ ↦ c₂)) else 0 := sum_comm
          _ = ∑ s ∈ S, ∑ r ∈ S.erase s, rowMean W u y s c₂ * (rowMean W u x r c₂ * subHaf W ((S.erase s).erase r) (fun _ ↦ c₂)) := by
              refine sum_congr rfl fun s _ ↦ ?_
              rw [← sum_filter]; refine sum_congr (by ext r; simp [ne_comm, and_comm]) fun r _ ↦ ?_
              rw [erase_right_comm]; ring
      have hBpol : B (Pi.single c₁ 1 + Pi.single c₂ 1) (Pi.single c₁ 1 + Pi.single c₂ 1) =
          B (Pi.single c₁ 1) (Pi.single c₁ 1) + 2 * B (Pi.single c₁ 1) (Pi.single c₂ 1) + B (Pi.single c₂ 1) (Pi.single c₂ 1) := by
        have hadd (x₁ x₂ : Fin 3 → ℂ) (r : V N) : rowMean W u (x₁ + x₂) r c₂ = rowMean W u x₁ r c₂ + rowMean W u x₂ r c₂ := by
          simp only [rowMean, Pi.add_apply, add_mul, sum_add_distrib]
        have h1 : B (Pi.single c₁ 1 + Pi.single c₂ 1) (Pi.single c₁ 1 + Pi.single c₂ 1) =
            B (Pi.single c₁ 1) (Pi.single c₁ 1) + B (Pi.single c₁ 1) (Pi.single c₂ 1) +
            B (Pi.single c₂ 1) (Pi.single c₁ 1) + B (Pi.single c₂ 1) (Pi.single c₂ 1) := by
          dsimp only [B]; simp_rw [hadd, mul_sum, ← sum_add_distrib]
          refine sum_congr rfl fun r _ ↦ sum_congr rfl fun s _ ↦ by ring
        rw [h1, hBsymm (Pi.single c₂ 1) (Pi.single c₁ 1)]; ring
      have hB0 (x : Fin 3 → ℂ) : B x x = 0 := h2sum x
      rw [hB0, hB0, hB0] at hBpol
      have hB12 : B (Pi.single c₁ 1) (Pi.single c₂ 1) = 0 :=
        (mul_eq_zero.mp (by linear_combination -hBpol : (2 : ℂ) * B (Pi.single c₁ 1) (Pi.single c₂ 1) = 0)).resolve_left two_ne_zero
      have hrm_s (c : Fin 3) (r : V N) : rowMean W u (Pi.single c 1) r c₂ = edgeMatrix W (u, c) (r, c₂) := by
        unfold rowMean; rw [sum_eq_single c _ (by simp)]
        · simp
        · intro j _ hjc; simp [Pi.single_eq_of_ne hjc]
      simpa only [B, hrm_s] using hB12
    -- Identify the inner sum with pureCofactor W c₂ r v
    have hinner (r : V N) (hr : r ∈ S) :
        ∑ s ∈ S.erase r, edgeMatrix W (u, c₂) (s, c₂) * subHaf W ((S.erase r).erase s) (fun _ ↦ c₂) =
        pureCofactor W c₂ r v := by
      have hru : r ≠ u := (mem_erase.mp (mem_of_mem_erase hr)).1
      have hrv : r ≠ v := (mem_erase.mp hr).1
      rw [pureCofactor, if_neg hrv]
      have hins : insert u (S.erase r) = (univ.erase r).erase v := by
        ext z; simp only [S, mem_insert, mem_erase, mem_univ, and_true]
        by_cases hzu : z = u
        · subst hzu; simp [huv, hru.symm]
        · simp [hzu, and_comm]
      rw [← hins, subHaf_insert W (by simp [S])]
    rw [← sum_subset (s₁ := S) (subset_univ _)]
    · rw [← hbil]; refine sum_congr rfl fun r hr ↦ by rw [hinner r hr]
    · intro r _ hr
      by_cases hru : r = u
      · subst hru; rw [edgeMatrix_same, zero_mul]
      · by_cases hrv : r = v
        · subst hrv; simp [pureCofactor]
        · exact absurd (mem_erase.mpr ⟨hrv, mem_erase.mpr ⟨hru, mem_univ r⟩⟩) hr
  -- Matrix multiplication M_{i, b} = M_{i, b} * (C_b * M_{b, b}) = (M_{i, b} * C_b) * M_{b, b} = 0
  have hMC (c₁ : Fin 3) (u v : V N) :
      ∑ r : V N, edgeMatrix W (u, c₁) (r, b) * pureCofactor W b r v =
        if c₁ = b ∧ u = v then 1 else 0 := by
    by_cases huv : u = v
    · subst huv; rw [pureCofactor_diag_sum (by omega) W hW c₁ b u]; simp
    · rw [hprod_off u v huv c₁ b, if_neg (fun h ↦ huv h.2)]
  have hCM (r v : V N) :
      ∑ s : V N, pureCofactor W b r s * edgeMatrix W (s, b) (v, b) = if r = v then 1 else 0 := by
    have h1 := hMC b v r
    have hrew : ∑ s : V N, pureCofactor W b r s * edgeMatrix W (s, b) (v, b) =
        ∑ s : V N, edgeMatrix W (v, b) (s, b) * pureCofactor W b s r :=
      sum_congr rfl fun s _ ↦ by rw [edgeMatrix_symm W (s, b) (v, b), pureCofactor_symm W b r s, mul_comm]
    rw [hrew, h1]; by_cases h : r = v <;> simp [h, eq_comm]
  calc edgeMatrix W (p, i) (q, b)
      = ∑ r : V N, edgeMatrix W (p, i) (r, b) * (if r = q then 1 else 0) := by
        rw [sum_eq_single q (fun r _ hr ↦ by simp [hr]) (by simp)]; simp
    _ = ∑ r : V N, edgeMatrix W (p, i) (r, b) * ∑ s : V N, pureCofactor W b r s * edgeMatrix W (s, b) (q, b) := by
        refine sum_congr rfl fun r _ ↦ by rw [hCM r q]
    _ = ∑ s : V N, (∑ r : V N, edgeMatrix W (p, i) (r, b) * pureCofactor W b r s) * edgeMatrix W (s, b) (q, b) := by
        simp_rw [mul_sum, sum_mul]; rw [sum_comm]
        exact sum_congr rfl fun _ _ ↦ sum_congr rfl fun _ _ ↦ by ring
    _ = 0 := by
        refine sum_eq_zero fun s _ ↦ ?_
        rw [hMC i p s, if_neg (fun h ↦ hib h.1), zero_mul]

end Step2Diagonal

/- Section 6: Step 3 — O(2)-Covariant Replica Kernel and Endpoint Identity -/

section Step3Endpoint

open Finset MvPolynomial Matrix MonochromaticQuantumGraph

lemma pderiv_H {N D : ℕ} {σ : Type*} [DecidableEq σ] (W : WeightsN N D ℂ)
    (S : Finset (V N)) (ι : V N → Fin D) (μ : V N → Fin D → MvPolynomial σ ℂ) (j : σ) :
    pderiv j (H W S ι μ) =
      ∑ r ∈ S, pderiv j (μ r (ι r)) * H W (S.erase r) ι μ := by
  classical
  have hprod (T : Finset (V N)) :
      pderiv j (∏ v ∈ T, μ v (ι v)) =
        ∑ r ∈ T, pderiv j (μ r (ι r)) * ∏ v ∈ T.erase r, μ v (ι v) := by
    induction T using Finset.induction_on with
    | empty => simp
    | insert a T ha ih =>
      rw [prod_insert ha, sum_insert ha, erase_insert ha, pderiv_mul, ih, mul_sum]
      congr 1
      refine sum_congr rfl fun r hr ↦ ?_
      have har : a ≠ r := fun h ↦ ha (h ▸ hr)
      rw [erase_insert_of_ne har, prod_insert fun h ↦ ha (mem_of_mem_erase h)]; ring
  rw [H_eq_sum, map_sum]
  calc ∑ T ∈ S.powerset, pderiv j ((∏ v ∈ T, μ v (ι v)) * C (subHaf W (S \ T) ι))
      = ∑ T ∈ S.powerset, (∑ r ∈ T, pderiv j (μ r (ι r)) * ∏ v ∈ T.erase r, μ v (ι v)) *
          C (subHaf W (S \ T) ι) := by
        refine sum_congr rfl fun T _ ↦ ?_
        rw [pderiv_mul, pderiv_C, mul_zero, add_zero, hprod T]
    _ = ∑ T ∈ S.powerset, ∑ r ∈ S, if r ∈ T then
          pderiv j (μ r (ι r)) * ((∏ v ∈ T.erase r, μ v (ι v)) * C (subHaf W (S \ T) ι)) else 0 := by
        refine sum_congr rfl fun T hT ↦ ?_
        rw [sum_mul, ← sum_filter]
        refine sum_congr (by ext r; simp only [mem_filter]; exact ⟨fun hr ↦ ⟨mem_powerset.mp hT hr, hr⟩, fun h ↦ h.2⟩) fun _ _ ↦ by ring
    _ = ∑ r ∈ S, ∑ T ∈ S.powerset, if r ∈ T then
          pderiv j (μ r (ι r)) * ((∏ v ∈ T.erase r, μ v (ι v)) * C (subHaf W (S \ T) ι)) else 0 := sum_comm
    _ = ∑ r ∈ S, pderiv j (μ r (ι r)) * H W (S.erase r) ι μ := by
        refine sum_congr rfl fun r hr ↦ ?_
        rw [H_eq_sum, mul_sum, ← sum_filter]
        refine sum_nbij' (fun T ↦ T.erase r) (fun T ↦ insert r T)
          (fun T hT ↦ mem_powerset.mpr fun v hv ↦ mem_erase.mpr ⟨(mem_erase.mp hv).1, mem_powerset.mp (mem_filter.mp hT).1 (mem_of_mem_erase hv)⟩)
          (fun T hT ↦ mem_filter.mpr ⟨mem_powerset.mpr (insert_subset hr (fun v hv ↦ mem_of_mem_erase (mem_powerset.mp hT hv))), mem_insert_self r T⟩)
          (fun T hT ↦ insert_erase (mem_filter.mp hT).2)
          (fun T hT ↦ erase_insert fun h ↦ notMem_erase r S (mem_powerset.mp hT h))
          (fun T hT ↦ ?_)
        have hrT : r ∈ T := (mem_filter.mp hT).2
        congr 2; change C (subHaf W (S \ T) ι) = C (subHaf W (S.erase r \ T.erase r) ι)
        rw [show S \ T = S.erase r \ T.erase r by ext v; simp only [mem_sdiff, mem_erase]; by_cases h : v = r <;> simp [h, hrT]]

lemma pderiv_aeval {σ τ : Type*} [DecidableEq σ] [DecidableEq τ] [Fintype σ]
    (P : MvPolynomial σ ℂ) (f : σ → MvPolynomial τ ℂ) (j : τ) :
    pderiv j (aeval f P) =
      ∑ i : σ, aeval f (pderiv i P) * pderiv j (f i) := by
  induction P using induction_on with
  | C a => simp
  | add p q hp hq =>
    simp only [map_add, hp, hq, add_mul, sum_add_distrib]
  | mul_X p k hp =>
    simp only [map_mul, aeval_X, pderiv_mul, hp, sum_mul]
    have hX : ∑ i : σ, aeval f (p * pderiv i (X k)) * pderiv j (f i) =
        aeval f p * pderiv j (f k) := by
      rw [sum_eq_single k]
      · simp
      · intro i _ hik; simp [pderiv_X_of_ne hik.symm]
      · simp
    rw [← hX, ← sum_add_distrib]
    refine sum_congr rfl fun i _ ↦ ?_
    simp only [map_add, map_mul, aeval_X]; ring

lemma derivative_aeval_mvPoly {σ : Type*} [DecidableEq σ] [Fintype σ]
    (P : MvPolynomial σ ℂ) (f : σ → Polynomial ℂ) :
    Polynomial.derivative (aeval f P) =
      ∑ i : σ, aeval f (pderiv i P) * Polynomial.derivative (f i) := by
  induction P using induction_on with
  | C a => simp
  | add p q hp hq =>
    simp only [map_add, hp, hq, add_mul, sum_add_distrib]
  | mul_X p k hp =>
    simp only [map_mul, aeval_X, Polynomial.derivative_mul, pderiv_mul, hp, sum_mul]
    have hX : ∑ i : σ, aeval f (p * pderiv i (X k)) * Polynomial.derivative (f i) =
        aeval f p * Polynomial.derivative (f k) := by
      rw [sum_eq_single k]
      · simp
      · intro i _ hik; simp [pderiv_X_of_ne hik.symm]
      · simp
    rw [← hX, ← sum_add_distrib]
    refine sum_congr rfl fun i _ ↦ ?_
    simp only [map_add, map_mul, aeval_X]; ring

lemma mvPoly_eq_zero_of_eval_pos_real :
    ∀ {n : ℕ} (P : MvPolynomial (Fin n) ℂ),
      (∀ x : Fin n → ℝ, (∀ i, 0 < x i) → aeval (fun i ↦ (x i : ℂ)) P = 0) → P = 0
  | 0, P, h => by
    have h0 := h Fin.elim0 (fun i ↦ Fin.elim0 i)
    ext d
    have hd : d = 0 := Subsingleton.elim d 0
    subst hd
    have hP : aeval (fun i : Fin 0 ↦ ((Fin.elim0 i : ℝ) : ℂ)) P = P.coeff 0 := by
      rw [aeval_def, eval₂_eq']
      rw [sum_eq_single 0]
      · simp
      · intro b _ hb; exact absurd (Subsingleton.elim b 0) hb
      · intro h0'; simp [notMem_support_iff.mp h0']
    rw [← hP, h0, coeff_zero]
  | n + 1, P, h => by
    let e := finSuccEquiv ℂ n
    suffices he : e P = 0 from e.injective (by simpa using he)
    refine Polynomial.ext fun k ↦ ?_
    rw [Polynomial.coeff_zero]
    refine mvPoly_eq_zero_of_eval_pos_real ((e P).coeff k) fun x hx ↦ ?_
    let Q : Polynomial ℂ := (e P).map (eval (fun i ↦ (x i : ℂ)))
    have hQ : Q = 0 := by
      refine poly_eq_zero_of_eval_pos_real Q fun t ht ↦ ?_
      have hev : Q.eval (t : ℂ) = aeval (fun i : Fin (n + 1) ↦ (Fin.cons (α := fun _ ↦ ℝ) t x i : ℂ)) P := by
        dsimp only [Q, e]
        rw [← eval_eq_eval_mv_eval']
        change aeval (Fin.cons (t : ℂ) (fun i ↦ (x i : ℂ))) P = _
        congr 2; funext i; refine Fin.cases ?_ ?_ i <;> simp
      rw [hev]; exact h (Fin.cons t x) (Fin.cases ht hx)
    have hk := congrArg (fun p ↦ Polynomial.coeff p k) hQ
    simpa [Q, aeval_def, eval_eq'] using hk

lemma mvPoly_dvd_X_of_aeval_zero {σ : Type*} [DecidableEq σ] (P : MvPolynomial σ ℂ) (j : σ)
    (h0 : aeval (update X j (0 : MvPolynomial σ ℂ)) P = 0) :
    ∃ Q : MvPolynomial σ ℂ, P = X j * Q := by
  have hcoef : ∀ d : σ →₀ ℕ, d j = 0 → P.coeff d = 0 := by
    intro d hdj
    have hcoeff0 := congrArg (fun R ↦ coeff d R) h0
    rw [coeff_zero] at hcoeff0
    have h1 : coeff d (aeval (update X j (0 : MvPolynomial σ ℂ)) P) = P.coeff d := by
      conv_lhs => rw [P.as_sum]
      rw [map_sum, coeff_sum]
      have hterm (b : σ →₀ ℕ) :
          coeff d (aeval (update X j (0 : MvPolynomial σ ℂ)) (monomial b (P.coeff b))) =
          if b = d then P.coeff b else 0 := by
        rw [aeval_monomial]
        by_cases hbj : b j = 0
        · have hprod : b.prod (fun i k ↦ update X j (0 : MvPolynomial σ ℂ) i ^ k) = monomial b 1 := by
            rw [monomial_eq, map_one, one_mul]
            refine Finsupp.prod_congr fun i hi ↦ ?_
            have hij : i ≠ j := fun h ↦ (Finsupp.mem_support_iff.mp hi) (h ▸ hbj)
            rw [update_of_ne hij]
          rw [hprod, algebraMap_eq, C_mul_monomial, mul_one,
            coeff_monomial]
        · have hprod0 : b.prod (fun i k ↦ update X j (0 : MvPolynomial σ ℂ) i ^ k) = 0 := by
            rw [Finsupp.prod]
            exact prod_eq_zero (Finsupp.mem_support_iff.mpr hbj) (by rw [update_self, zero_pow hbj])
          rw [hprod0, mul_zero, coeff_zero, if_neg (fun (h : b = d) ↦ hbj (h ▸ hdj))]
      simp_rw [hterm]
      by_cases hd : d ∈ P.support
      · rw [sum_ite_eq' P.support d, if_pos hd]
      · rw [sum_ite_eq' P.support d, if_neg hd, notMem_support_iff.mp hd]
    exact h1.symm.trans hcoeff0
  refine ⟨∑ d ∈ P.support, monomial (d - Finsupp.single j 1) (P.coeff d), ?_⟩
  conv_lhs => rw [P.as_sum]
  rw [mul_sum]
  refine sum_congr rfl fun d hd ↦ ?_
  have hdj : d j ≠ 0 := fun h ↦ (mem_support_iff.mp hd) (hcoef d h)
  change monomial d (P.coeff d) =
    monomial (Finsupp.single j 1) 1 * monomial (d - Finsupp.single j 1) (P.coeff d)
  rw [monomial_mul, one_mul]
  refine congrArg (fun e ↦ monomial e (P.coeff d)) ?_
  ext i
  by_cases hi : i = j
  · subst hi; simp only [Finsupp.add_apply, Finsupp.tsub_apply, Finsupp.single_eq_same]; omega
  · rw [Finsupp.add_apply, Finsupp.tsub_apply, Finsupp.single_eq_of_ne hi, zero_add, Nat.sub_zero]

section Step3Core


abbrev M4 := MvPolynomial (Fin 4) ℂ

noncomputable def rotMap (a b' c d' : ℂ) : M4 →ₐ[ℂ] M4 :=
  aeval ![C a * X 0 + C b' * X 1, C c * X 0 + C d' * X 1,
    C a * X 2 + C b' * X 3, C c * X 2 + C d' * X 3]

noncomputable def so2L (x : Fin 4 → ℝ) : Fin 4 → Polynomial ℂ :=
  ![Polynomial.C (x 0 : ℂ) * (1 - Polynomial.X ^ 2) + Polynomial.C (2 * (x 1 : ℂ)) * Polynomial.X,
    Polynomial.C (-(2 * (x 0 : ℂ))) * Polynomial.X + Polynomial.C (x 1 : ℂ) * (1 - Polynomial.X ^ 2),
    Polynomial.C (x 2 : ℂ) * (1 - Polynomial.X ^ 2) + Polynomial.C (2 * (x 3 : ℂ)) * Polynomial.X,
    Polynomial.C (-(2 * (x 2 : ℂ))) * Polynomial.X + Polynomial.C (x 3 : ℂ) * (1 - Polynomial.X ^ 2)]

noncomputable def so2Poly (P : M4) (x : Fin 4 → ℝ) : Polynomial ℂ :=
  ∑ d ∈ P.support, Polynomial.C (P.coeff d) * (1 + Polynomial.X ^ 2) ^ (P.totalDegree - d.sum fun _ k ↦ k) *
    ∏ i : Fin 4, (so2L x i) ^ (d i)

lemma so2Poly_eval (P : M4) (x : Fin 4 → ℝ) (t : ℝ) :
    let r : ℂ := 1 + (t : ℂ) ^ 2
    let a : ℂ := (1 - (t : ℂ) ^ 2) / r
    let b' : ℂ := (2 * (t : ℂ)) / r
    (so2Poly P x).eval (t : ℂ) =
      r ^ P.totalDegree * aeval ![a * x 0 + b' * x 1, -b' * x 0 + a * x 1, a * x 2 + b' * x 3, -b' * x 2 + a * x 3] P := by
  intro r a b'
  have hrt : (1 + (t : ℂ) ^ 2) ≠ 0 := by exact_mod_cast (by positivity : (0 : ℝ) < 1 + t ^ 2).ne'
  let y : Fin 4 → ℂ := ![a * x 0 + b' * x 1, -b' * x 0 + a * x 1, a * x 2 + b' * x 3, -b' * x 2 + a * x 3]
  have hLev (i : Fin 4) : (so2L x i).eval (t : ℂ) = r * y i := by
    fin_cases i <;> dsimp only [so2L, y, a, b', r] <;> simp <;> field_simp [hrt]
  dsimp only [so2Poly]; rw [Polynomial.eval_finsetSum]
  conv_rhs => arg 2; rw [P.as_sum, map_sum]
  rw [mul_sum]
  refine sum_congr rfl fun d hd ↦ ?_
  rw [Polynomial.eval_mul, Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_pow,
    Polynomial.eval_add, Polynomial.eval_one, Polynomial.eval_pow, Polynomial.eval_X,
    Polynomial.eval_prod, aeval_monomial]
  have hprod : (∏ i : Fin 4, ((so2L x i).eval (t : ℂ)) ^ (d i)) = r ^ (d.sum fun _ k ↦ k) * d.prod (fun i k ↦ y i ^ k) := by
    simp_rw [hLev, mul_pow, prod_mul_distrib, prod_pow_eq_pow_sum]
    congr 1
    · congr 1; exact (Finsupp.sum_fintype d (fun _ k ↦ k) (fun _ ↦ rfl)).symm
    · exact (Finsupp.prod_fintype d (fun i k ↦ y i ^ k) (fun _ ↦ pow_zero _)).symm
  have hdeg : (d.sum fun _ k ↦ k) ≤ P.totalDegree := le_totalDegree hd
  simp_rw [Polynomial.eval_pow]
  rw [hprod, Algebra.algebraMap_self, RingHom.id_apply]
  calc P.coeff d * r ^ (P.totalDegree - d.sum fun _ k ↦ k) * (r ^ (d.sum fun _ k ↦ k) * d.prod fun i k ↦ y i ^ k)
      = P.coeff d * (r ^ (P.totalDegree - d.sum fun _ k ↦ k) * r ^ (d.sum fun _ k ↦ k)) * d.prod fun i k ↦ y i ^ k := by ring
    _ = P.coeff d * r ^ P.totalDegree * d.prod fun i k ↦ y i ^ k := by rw [← pow_add, Nat.sub_add_cancel hdeg]
    _ = r ^ P.totalDegree * (P.coeff d * d.prod fun i k ↦ y i ^ k) := by ring

lemma rot_annihilates_of_SO2_inv (α : M4)
    (hinv : ∀ (x : Fin 4 → ℝ), (∀ i, 0 < x i) → ∀ (t : ℝ),
      let r : ℂ := 1 + (t : ℂ) ^ 2
      let a : ℂ := (1 - (t : ℂ) ^ 2) / r
      let b' : ℂ := (2 * (t : ℂ)) / r
      aeval ![a * x 0 + b' * x 1, -b' * x 0 + a * x 1, a * x 2 + b' * x 3, -b' * x 2 + a * x 3] α =
        aeval (fun i ↦ (x i : ℂ)) α) :
    X 1 * pderiv 0 α - X 0 * pderiv 1 α + X 3 * pderiv 2 α - X 2 * pderiv 3 α = 0 := by
  refine mvPoly_eq_zero_of_eval_pos_real _ fun x hx ↦ ?_
  let D : Polynomial ℂ := 1 + Polynomial.X ^ 2
  let G : Polynomial ℂ := Polynomial.C (aeval (fun i ↦ (x i : ℂ)) α) * D ^ α.totalDegree
  have hFG : so2Poly α x = G := by
    apply sub_eq_zero.mp; refine poly_eq_zero_of_eval_pos_real _ fun t _ ↦ ?_
    rw [Polynomial.eval_sub, sub_eq_zero, so2Poly_eval, hinv x hx t]
    simp [G, D, mul_comm]
  have hderiv := congrArg (fun P ↦ (Polynomial.derivative P).eval 0) hFG
  have hG0 : (Polynomial.derivative G).eval 0 = 0 := by
    dsimp only [G, D]
    rw [Polynomial.derivative_C_mul, Polynomial.derivative_pow, Polynomial.derivative_add,
      Polynomial.derivative_one, Polynomial.derivative_X_pow]; simp
  have hL0 (i : Fin 4) : (so2L x i).eval 0 = (x i : ℂ) := by fin_cases i <;> simp [so2L]
  have hL'0 (i : Fin 4) : (Polynomial.derivative (so2L x i)).eval 0 =
      (![2 * (x 1 : ℂ), -(2 * (x 0 : ℂ)), 2 * (x 3 : ℂ), -(2 * (x 2 : ℂ))] : Fin 4 → ℂ) i := by
    fin_cases i <;> simp [so2L, Polynomial.derivative_sub, Polynomial.derivative_add,
      Polynomial.derivative_mul, Polynomial.derivative_C, Polynomial.derivative_one]
  have hD0 : (1 + Polynomial.X ^ 2 : Polynomial ℂ).eval 0 = 1 := by simp
  have hD'0 : (Polynomial.derivative (1 + Polynomial.X ^ 2 : Polynomial ℂ)).eval 0 = 0 := by
    simp [Polynomial.derivative_add]
  have hF0 : (Polynomial.derivative (so2Poly α x)).eval 0 =
      ∑ i : Fin 4, aeval (fun k ↦ (x k : ℂ)) (pderiv i α) * (Polynomial.derivative (so2L x i)).eval 0 := by
    dsimp only [so2Poly]; rw [map_sum, Polynomial.eval_finsetSum]
    have hmon (d : Fin 4 →₀ ℕ) :
        (Polynomial.derivative (Polynomial.C (α.coeff d) * (1 + Polynomial.X ^ 2) ^ (α.totalDegree - d.sum fun _ k ↦ k) * ∏ i : Fin 4, (so2L x i) ^ (d i))).eval 0 =
        ∑ i : Fin 4, aeval (fun k ↦ (x k : ℂ)) (pderiv i (monomial d (α.coeff d))) *
          (Polynomial.derivative (so2L x i)).eval 0 := by
      rw [Polynomial.derivative_mul, Polynomial.derivative_C_mul, Polynomial.derivative_pow]
      simp only [Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_pow, hD0, hD'0,
        one_pow, mul_one, mul_zero, zero_mul, zero_add]
      have hprod_der (s : Finset (Fin 4)) :
          (Polynomial.derivative (∏ i ∈ s, (so2L x i) ^ (d i))).eval 0 =
          ∑ i ∈ s, ((d i : ℂ) * (x i : ℂ) ^ (d i - 1) * (Polynomial.derivative (so2L x i)).eval 0) *
            ∏ k ∈ s.erase i, (x k : ℂ) ^ (d k) := by
        induction s using Finset.induction_on with
        | empty => simp
        | insert a s ha ih =>
          rw [prod_insert ha, sum_insert ha, erase_insert ha, Polynomial.derivative_mul,
            Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_mul, ih, Polynomial.eval_pow, hL0 a,
            Polynomial.eval_prod]
          have hpow_a : (Polynomial.derivative ((so2L x a) ^ (d a))).eval 0 =
              (d a : ℂ) * (x a : ℂ) ^ (d a - 1) * (Polynomial.derivative (so2L x a)).eval 0 := by
            rw [Polynomial.derivative_pow, Polynomial.eval_mul, Polynomial.eval_mul, Polynomial.eval_C,
              Polynomial.eval_pow, hL0 a]
          rw [hpow_a, mul_sum]; congr 1
          · simp_rw [Polynomial.eval_pow, hL0]
          · refine sum_congr rfl fun i hi ↦ ?_
            have hai : a ≠ i := fun h ↦ ha (h ▸ hi)
            rw [erase_insert_of_ne hai, prod_insert fun h ↦ ha (mem_of_mem_erase h)]; ring
      rw [hprod_der univ, mul_sum]; refine sum_congr rfl fun i _ ↦ ?_
      rw [pderiv_monomial]; by_cases hdi : d i = 0
      · simp [hdi]
      · rw [aeval_monomial, Algebra.algebraMap_self, RingHom.id_apply,
          Finsupp.prod_fintype _ _ (fun _ ↦ pow_zero _), ← mul_prod_erase univ _ (mem_univ i)]
        have hsub : (d - Finsupp.single i 1 : Fin 4 →₀ ℕ) i = d i - 1 := by simp
        have hrest : ∏ k ∈ univ.erase i, (x k : ℂ) ^ ((d - Finsupp.single i 1 : Fin 4 →₀ ℕ) k) =
            ∏ k ∈ univ.erase i, (x k : ℂ) ^ (d k) :=
          prod_congr rfl fun k hk ↦ by
            rw [Finsupp.tsub_apply, Finsupp.single_eq_of_ne (mem_erase.mp hk).1, Nat.sub_zero]
        rw [hsub, hrest]; ring
    simp_rw [hmon]; rw [sum_comm]; refine sum_congr rfl fun i _ ↦ ?_
    rw [← sum_mul]; congr 1; conv_rhs => rw [α.as_sum, map_sum, map_sum]
  rw [hF0, hG0] at hderiv; simp_rw [hL'0] at hderiv; rw [Fin.sum_univ_four] at hderiv
  simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val, map_sub, map_add, map_mul, aeval_X] at hderiv ⊢
  linear_combination hderiv / 2

lemma matrix_normal_form_and_ode (T00 T01 T10 T11 : M4) (d : ℂ) (hd : d ≠ 0)
    (hcov : ∀ (a b' c d' : ℂ), a * a + b' * b' = 1 → c * c + d' * d' = 1 → a * c + b' * d' = 0 →
      rotMap a b' c d' T01 = C (a * c) * T00 + C (a * d') * T01 + C (b' * c) * T10 + C (b' * d') * T11 ∧
      rotMap a b' c d' T10 = C (c * a) * T00 + C (c * b') * T01 + C (d' * a) * T10 + C (d' * b') * T11 ∧
      rotMap a b' c d' T11 = C (c * c) * T00 + C (c * d') * T01 + C (d' * c) * T10 + C (d' * d') * T11)
    (hT01_x0 : aeval (update X 0 (0 : M4)) T01 = 0)
    (hT01_x3 : aeval (update X 3 (0 : M4)) T01 = 0)
    (hT10_x1 : aeval (update X 1 (0 : M4)) T10 = 0)
    (hT10_x2 : aeval (update X 2 (0 : M4)) T10 = 0)
    (hODE_T01 : aeval (update X 2 (0 : M4)) (pderiv 2 T01 + C d * X 0 * T01) = 0)
    (hODE_T11 : aeval (update X 2 (0 : M4)) (pderiv 2 T11 + C d * X 0 * T11) = X 0) :
    d * aeval (fun _ : Fin 4 ↦ (0 : ℂ)) T11 = 1 := by
  let eval_q0 : M4 →ₐ[ℂ] M4 := aeval (update X 2 (0 : M4))
  obtain ⟨Q0, hQ0⟩ := mvPoly_dvd_X_of_aeval_zero T01 0 hT01_x0
  have hQ0_x3 : aeval (update X 3 (0 : M4)) Q0 = 0 := by
    have h1 := hT01_x3
    rw [hQ0, map_mul, aeval_X, update_of_ne (by decide : (0 : Fin 4) ≠ 3)] at h1
    exact (mul_eq_zero.mp h1).resolve_left (X_ne_zero 0)
  obtain ⟨β, hβQ⟩ := mvPoly_dvd_X_of_aeval_zero Q0 3 hQ0_x3
  have hT01_eq : T01 = X 0 * X 3 * β := by rw [hQ0, hβQ]; ring
  let α : M4 := T11 - X 1 * X 3 * β
  have hT11_eq : T11 = α + X 1 * X 3 * β := by dsimp only [α]; ring
  have hODE_β : eval_q0 (pderiv 2 β + C d * X 0 * β) = 0 := by
    have h1 : eval_q0 (pderiv 2 T01 + C d * X 0 * T01) = 0 := hODE_T01
    rw [hT01_eq, pderiv_mul, pderiv_mul, pderiv_X_of_ne (by decide : (0 : Fin 4) ≠ 2),
      pderiv_X_of_ne (by decide : (3 : Fin 4) ≠ 2), zero_mul, mul_zero, add_zero, zero_mul, zero_add] at h1
    rw [show X 0 * X 3 * pderiv 2 β + C d * X 0 * (X 0 * X 3 * β) = (X 0 * X 3) * (pderiv 2 β + C d * X 0 * β) by ring,
      map_mul, show eval_q0 (X 0 * X 3) = X 0 * X 3 by simp [eval_q0]] at h1
    exact (mul_eq_zero.mp h1).resolve_left (mul_ne_zero (X_ne_zero 0) (X_ne_zero 3))
  have hODE_α : eval_q0 (pderiv 2 α + C d * X 0 * α) = X 0 := by
    have h1 : pderiv 2 α + C d * X 0 * α =
        (pderiv 2 T11 + C d * X 0 * T11) - (X 1 * X 3) * (pderiv 2 β + C d * X 0 * β) := by
      dsimp only [α]; rw [map_sub, pderiv_mul, pderiv_mul,
        pderiv_X_of_ne (by decide : (1 : Fin 4) ≠ 2), pderiv_X_of_ne (by decide : (3 : Fin 4) ≠ 2),
        zero_mul, mul_zero, add_zero, zero_mul, zero_add]; ring
    rw [h1, map_sub, map_mul, hODE_T11, hODE_β, mul_zero, sub_zero]
  -- Matrix normal form T00 = α + X0 X2 β, T10 = X1 X2 β
  have hT_normal : T00 = α + X 0 * X 2 * β ∧ T10 = X 1 * X 2 * β := by
    let Δ0 : M4 := T00 - (α + X 0 * X 2 * β)
    let Δ1 : M4 := T10 - X 1 * X 2 * β
    have hΔ (x : Fin 4 → ℝ) (hx : ∀ i, 0 < x i) :
        aeval (fun i ↦ (x i : ℂ)) Δ0 = 0 ∧ aeval (fun i ↦ (x i : ℂ)) Δ1 = 0 := by
      let ev : M4 →ₐ[ℂ] ℂ := aeval (fun i : Fin 4 ↦ (x i : ℂ))
      have hevC (z : ℂ) : ev (C z) = z := by simp [ev]
      have hlin (a b' c d' : ℂ) (h₁ : a * a + b' * b' = 1) (h₂ : c * c + d' * d' = 1) (h₁₂ : a * c + b' * d' = 0)
          (hkill : c * (x 0 : ℂ) + d' * (x 1 : ℂ) = 0 ∨ a * (x 2 : ℂ) + b' * (x 3 : ℂ) = 0) :
          a * (c * ev Δ0 + d' * ev Δ1) = 0 := by
        have hrot0 : ev (rotMap a b' c d' T10) = 0 := by
          rcases hkill with hq | hq
          · have hc : ev.comp (rotMap a b' c d') =
                (aeval ![a * x 0 + b' * x 1, 0, a * x 2 + b' * x 3, c * x 2 + d' * x 3]).comp (aeval (update X 1 (0 : M4))) := by
              apply algHom_ext; intro i; fin_cases i <;> simp [ev, rotMap, hq]
            change (ev.comp (rotMap a b' c d')) T10 = 0; rw [hc, AlgHom.comp_apply, hT10_x1, map_zero]
          · have hc : ev.comp (rotMap a b' c d') =
                (aeval ![a * x 0 + b' * x 1, c * x 0 + d' * x 1, 0, c * x 2 + d' * x 3]).comp (aeval (update X 2 (0 : M4))) := by
              apply algHom_ext; intro i; fin_cases i <;> simp [ev, rotMap, hq]
            change (ev.comp (rotMap a b' c d')) T10 = 0; rw [hc, AlgHom.comp_apply, hT10_x2, map_zero]
        have hev := congrArg ev (hcov a b' c d' h₁ h₂ h₁₂).2.1
        rw [hrot0] at hev
        have h0 : ev T00 = ev Δ0 + ev α + (x 0 : ℂ) * (x 2 : ℂ) * ev β := by
          rw [show T00 = Δ0 + α + X 0 * X 2 * β by dsimp only [Δ0]; ring]; simp [ev]
        have h1 : ev T10 = ev Δ1 + (x 1 : ℂ) * (x 2 : ℂ) * ev β := by
          rw [show T10 = Δ1 + X 1 * X 2 * β by dsimp only [Δ1]; ring]; simp [ev]
        have h2 : ev T01 = (x 0 : ℂ) * (x 3 : ℂ) * ev β := by rw [hT01_eq]; simp [ev]
        have h3 : ev T11 = ev α + (x 1 : ℂ) * (x 3 : ℂ) * ev β := by rw [hT11_eq]; simp [ev]
        simp only [map_add, map_mul, hevC, h0, h1, h2, h3] at hev
        have hprod0 : (c * (x 0 : ℂ) + d' * (x 1 : ℂ)) * (a * (x 2 : ℂ) + b' * (x 3 : ℂ)) = 0 := by
          rcases hkill with hq | hq <;> simp [hq]
        linear_combination -hev - ev α * h₁₂ - ev β * hprod0
      have hsys (u v : ℝ) (hu : u ≠ 0)
          (hkill : ∀ r : ℂ, r ≠ 0 → (-v / r) * (x 0 : ℂ) + (u / r) * (x 1 : ℂ) = 0 ∨ (u / r) * (x 2 : ℂ) + (v / r) * (x 3 : ℂ) = 0) :
          -(v : ℂ) * ev Δ0 + (u : ℂ) * ev Δ1 = 0 := by
        set r : ℝ := Real.sqrt (u ^ 2 + v ^ 2)
        have hpos : 0 < u ^ 2 + v ^ 2 := add_pos_of_pos_of_nonneg (sq_pos_of_ne_zero hu) (sq_nonneg v)
        have hr2 : (r : ℂ) ^ 2 = (u : ℂ) ^ 2 + (v : ℂ) ^ 2 := by exact_mod_cast Real.sq_sqrt hpos.le
        have hrc : (r : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (Real.sqrt_pos.mpr hpos).ne'
        have heq := hlin ((u : ℂ) / r) ((v : ℂ) / r) (-(v : ℂ) / r) ((u : ℂ) / r)
          (by field_simp [hrc]; linear_combination -hr2) (by field_simp [hrc]; linear_combination -hr2)
          (by field_simp [hrc]; ring) (hkill r hrc)
        have h1 : ((u : ℂ) / r) * ((-(v : ℂ) * ev Δ0 + (u : ℂ) * ev Δ1) / r) = 0 := by convert heq using 1; ring
        exact (div_eq_zero_iff.mp ((mul_eq_zero.mp h1).resolve_left (div_ne_zero (Complex.ofReal_ne_zero.mpr hu) hrc))).resolve_right hrc
      have hsys1 : -(x 1 : ℂ) * ev Δ0 + (x 0 : ℂ) * ev Δ1 = 0 :=
        hsys (x 0) (x 1) (hx 0).ne' fun r hrc ↦ Or.inl (by field_simp [hrc]; ring)
      have hsys2 : (x 2 : ℂ) * ev Δ0 + (x 3 : ℂ) * ev Δ1 = 0 := by
        have h := hsys (-x 3) (x 2) (neg_ne_zero.mpr (hx 3).ne') fun r hrc ↦ Or.inr (by push_cast; field_simp [hrc]; ring)
        push_cast at h; linear_combination -h
      have hdet : (x 0 : ℂ) * (x 2 : ℂ) + (x 1 : ℂ) * (x 3 : ℂ) ≠ 0 := by
        exact_mod_cast (by have := hx 0; have := hx 1; have := hx 2; have := hx 3; positivity : (0 : ℝ) < x 0 * x 2 + x 1 * x 3).ne'
      exact ⟨(mul_eq_zero.mp (by linear_combination (x 0 : ℂ) * hsys2 - (x 3 : ℂ) * hsys1 :
          ((x 0 : ℂ) * (x 2 : ℂ) + (x 1 : ℂ) * (x 3 : ℂ)) * ev Δ0 = 0)).resolve_left hdet,
        (mul_eq_zero.mp (by linear_combination (x 1 : ℂ) * hsys2 + (x 2 : ℂ) * hsys1 :
          ((x 0 : ℂ) * (x 2 : ℂ) + (x 1 : ℂ) * (x 3 : ℂ)) * ev Δ1 = 0)).resolve_left hdet⟩
    exact ⟨sub_eq_zero.mp (mvPoly_eq_zero_of_eval_pos_real Δ0 fun x hx ↦ (hΔ x hx).1),
      sub_eq_zero.mp (mvPoly_eq_zero_of_eval_pos_real Δ1 fun x hx ↦ (hΔ x hx).2)⟩
  -- SO(2)-invariance of β and α
  have hα_SO2 (x : Fin 4 → ℝ) (hx : ∀ i, 0 < x i) (t : ℝ) :
      let r : ℂ := 1 + (t : ℂ) ^ 2; let a : ℂ := (1 - (t : ℂ) ^ 2) / r; let b' : ℂ := (2 * (t : ℂ)) / r
      aeval ![a * x 0 + b' * x 1, -b' * x 0 + a * x 1, a * x 2 + b' * x 3, -b' * x 2 + a * x 3] α =
        aeval (fun i ↦ (x i : ℂ)) α := by
    have hrot_ev (a b' : ℂ) (P : M4) :
        aeval (fun i : Fin 4 ↦ (x i : ℂ)) (rotMap a b' (-b') a P) =
          aeval ![a * x 0 + b' * x 1, -b' * x 0 + a * x 1, a * x 2 + b' * x 3, -b' * x 2 + a * x 3] P := by
      change ((aeval (fun i : Fin 4 ↦ (x i : ℂ))).comp (rotMap a b' (-b') a)) P = _
      congr 1; apply algHom_ext; intro i; fin_cases i <;> simp [rotMap]
    have hβ_inv (s : ℝ) :
        let r : ℂ := 1 + (s : ℂ) ^ 2; let a : ℂ := (1 - (s : ℂ) ^ 2) / r; let b' : ℂ := (2 * (s : ℂ)) / r
        aeval ![a * x 0 + b' * x 1, -b' * x 0 + a * x 1, a * x 2 + b' * x 3, -b' * x 2 + a * x 3] β =
          aeval (fun i ↦ (x i : ℂ)) β := by
      let Pβ : Polynomial ℂ := so2Poly β x - Polynomial.C (aeval (fun i ↦ (x i : ℂ)) β) * (1 + Polynomial.X ^ 2) ^ β.totalDegree
      have hmul0 : so2L x 0 * so2L x 3 * Pβ = 0 := poly_eq_zero_of_eval_pos_real _ fun u _ ↦ by
        let ru : ℂ := 1 + (u : ℂ) ^ 2
        have hru : (1 + (u : ℂ) ^ 2) ≠ 0 := by exact_mod_cast (by positivity : (0 : ℝ) < 1 + u ^ 2).ne'
        let au : ℂ := (1 - (u : ℂ) ^ 2) / ru; let bu : ℂ := (2 * (u : ℂ)) / ru
        have hab : au * au + bu * bu = 1 := by dsimp only [au, bu, ru]; field_simp [hru]; ring
        have hev := congrArg (aeval (fun i : Fin 4 ↦ (x i : ℂ))) (hcov au bu (-bu) au hab (by linear_combination hab) (by ring)).1
        rw [hrot_ev, hT01_eq, hT_normal.1, hT_normal.2, hT11_eq] at hev
        simp only [map_add, map_mul, aeval_C, aeval_X, alg_id, cons_val_zero, Matrix.cons_val] at hev
        have hL0 : (so2L x 0).eval (u : ℂ) = ru * (au * x 0 + bu * x 1) := by dsimp only [so2L, au, bu, ru]; simp; field_simp [hru]
        have hL3 : (so2L x 3).eval (u : ℂ) = ru * (-bu * x 2 + au * x 3) := by dsimp only [so2L, au, bu, ru]; simp; field_simp [hru]
        dsimp only [Pβ]; simp only [Polynomial.eval_mul, Polynomial.eval_sub, Polynomial.eval_C, Polynomial.eval_pow,
          Polynomial.eval_add, Polynomial.eval_one, Polynomial.eval_X, hL0, hL3, so2Poly_eval]
        linear_combination ru ^ 2 * ru ^ β.totalDegree * hev
      have hL03_ne : so2L x 0 * so2L x 3 ≠ 0 := fun h0 ↦ by
        have h1 := congrArg (Polynomial.eval 0) h0
        simp only [Polynomial.eval_mul, Polynomial.eval_zero, so2L, cons_val_zero, Matrix.cons_val,
          Polynomial.eval_add, Polynomial.eval_sub, Polynomial.eval_one, Polynomial.eval_C,
          Polynomial.eval_pow, Polynomial.eval_X, zero_pow two_ne_zero, sub_zero, mul_one, mul_zero, add_zero, zero_add] at h1
        exact (Complex.ofReal_ne_zero.mpr (mul_pos (hx 0) (hx 3)).ne') (by push_cast; exact h1)
      intro rs as' bs'
      have hrs : (1 + (s : ℂ) ^ 2) ≠ 0 := by exact_mod_cast (by positivity : (0 : ℝ) < 1 + s ^ 2).ne'
      have hev := congrArg (Polynomial.eval (s : ℂ)) ((mul_eq_zero.mp hmul0).resolve_left hL03_ne)
      dsimp only [Pβ] at hev
      simp only [Polynomial.eval_sub, so2Poly_eval, Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_pow,
        Polynomial.eval_add, Polynomial.eval_one, Polynomial.eval_X, Polynomial.eval_zero] at hev
      exact sub_eq_zero.mp ((mul_eq_zero.mp (by linear_combination hev : rs ^ β.totalDegree * _ = 0)).resolve_left (pow_ne_zero _ hrs))
    intro r a b'
    have hrt : (1 + (t : ℂ) ^ 2) ≠ 0 := by exact_mod_cast (by positivity : (0 : ℝ) < 1 + t ^ 2).ne'
    have hab : a * a + b' * b' = 1 := by dsimp only [a, b', r]; field_simp [hrt]; ring
    have hev := congrArg (aeval (fun i : Fin 4 ↦ (x i : ℂ))) (hcov a b' (-b') a hab (by linear_combination hab) (by ring)).2.2
    rw [hrot_ev, hT11_eq, hT_normal.1, hT_normal.2, hT01_eq] at hev
    simp only [map_add, map_mul, aeval_C, aeval_X, alg_id, cons_val_one, Matrix.cons_val] at hev
    rw [hβ_inv t] at hev; linear_combination hev + aeval (fun i ↦ (x i : ℂ)) α * hab
  have hDrot := rot_annihilates_of_SO2_inv α hα_SO2
  -- Isotropic line ODE at (t, I*t, 0, s)
  have hline (s : ℂ) (hs : s ≠ 0) : d * aeval ![0, 0, 0, s] α = 1 := by
    let pC := Polynomial.C (R := ℂ); let pX : Polynomial ℂ := Polynomial.X
    let φ : M4 →ₐ[ℂ] Polynomial ℂ := aeval ![pX, pC Complex.I * pX, 0, pC s]
    let f : Polynomial ℂ := φ α
    have hf' : f.derivative = φ (pderiv 0 α) + pC Complex.I * φ (pderiv 1 α) := by
      dsimp only [f, φ, pC, pX]; rw [derivative_aeval_mvPoly, Fin.sum_univ_four]
      simp only [cons_val_zero, cons_val_one, Matrix.cons_val, Polynomial.derivative_C_mul,
        Polynomial.derivative_X, Polynomial.derivative_C, Polynomial.derivative_zero, mul_one, mul_zero, add_zero]; ring
    have hDrot_φ := congrArg φ hDrot
    simp only [map_sub, map_add, map_mul, map_zero, φ, aeval_X, cons_val_zero, cons_val_one, Matrix.cons_val, zero_mul, sub_zero] at hDrot_φ
    have hODE_φ : φ (pderiv 2 α) = pX - pC d * pX * f := by
      have h1 := congrArg φ hODE_α
      have hc : φ.comp eval_q0 = φ := by apply algHom_ext; intro i; fin_cases i <;> simp [φ, eval_q0]
      change (φ.comp eval_q0) _ = _ at h1; rw [hc] at h1
      simp only [map_add, map_mul, φ, aeval_C, aeval_X, cons_val_zero, Polynomial.algebraMap_eq] at h1
      change φ (pderiv 2 α) + pC d * pX * f = pX at h1; linear_combination h1
    have hX_eq : pX * (pC Complex.I * f.derivative + pC s * (1 - pC d * f)) = 0 := by
      have hI2 : pC Complex.I * pC Complex.I = (-1 : Polynomial ℂ) := by dsimp only [pC]; rw [← map_mul, Complex.I_mul_I, map_neg, map_one]
      linear_combination hDrot_φ + pC Complex.I * pX * hf' - pC s * hODE_φ + pX * φ (pderiv 1 α) * hI2
    have hode : pC (s * d) * f - pC s = pC Complex.I * f.derivative := by
      dsimp only [pC]; rw [map_mul]; linear_combination -(mul_eq_zero.mp hX_eq).resolve_left Polynomial.X_ne_zero
    have hdeg0 : f.natDegree = 0 := by
      by_contra hpos
      have hsd : s * d ≠ 0 := mul_ne_zero hs hd
      have hdegL : (pC (s * d) * f - pC s).natDegree = f.natDegree := by
        dsimp only [pC]; rw [Polynomial.natDegree_sub_eq_left_of_natDegree_lt]
        · exact Polynomial.natDegree_C_mul hsd
        · rw [Polynomial.natDegree_C, Polynomial.natDegree_C_mul hsd]; omega
      have hdegR : (pC Complex.I * f.derivative).natDegree < f.natDegree := by
        dsimp only [pC]; by_cases hd0 : f.derivative = 0
        · rw [hd0, mul_zero, Polynomial.natDegree_zero]; omega
        · rw [Polynomial.natDegree_C_mul Complex.I_ne_zero]
          exact lt_of_le_of_lt (Polynomial.natDegree_derivative_le f) (by omega)
      have := congrArg Polynomial.natDegree hode; omega
    have hder0 : f.derivative = 0 := by rw [Polynomial.eq_C_of_natDegree_eq_zero hdeg0, Polynomial.derivative_C]
    rw [hder0, mul_zero, sub_eq_zero] at hode
    have hev0 := congrArg (Polynomial.eval 0) hode
    simp only [pC, Polynomial.eval_mul, Polynomial.eval_C] at hev0
    have hf0 : f.eval 0 = aeval ![0, 0, 0, s] α := by
      change ((Polynomial.aeval (0 : ℂ)).comp φ) α = _
      congr 1; apply algHom_ext; intro i; fin_cases i <;> simp [φ, pC, pX]
    rw [hf0] at hev0; exact mul_left_cancel₀ hs (by linear_combination hev0)
  -- Take s → 0
  let Qs : Polynomial ℂ := Polynomial.C d * aeval ![0, 0, 0, Polynomial.X] α - 1
  have hev_s (s : ℂ) : (aeval ![0, 0, 0, Polynomial.X] α).eval s = aeval ![0, 0, 0, s] α := by
    change ((Polynomial.aeval s).comp (aeval ![0, 0, 0, Polynomial.X])) α = _
    congr 1; apply algHom_ext; intro i; fin_cases i <;> simp
  have hQs0 : Qs = 0 := poly_eq_zero_of_eval_ne_zero Qs fun s hs ↦ by
    dsimp only [Qs]; simp only [Polynomial.eval_sub, Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_one, hev_s, sub_eq_zero]
    exact hline s hs
  have hev0 := congrArg (Polynomial.eval 0) hQs0
  dsimp only [Qs] at hev0
  simp only [Polynomial.eval_sub, Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_one, Polynomial.eval_zero, hev_s, sub_eq_zero] at hev0
  have hα_0 : aeval ![0, 0, 0, (0 : ℂ)] α = aeval (fun _ : Fin 4 ↦ (0 : ℂ)) T11 := by
    rw [show ![0, 0, 0, (0 : ℂ)] = fun _ : Fin 4 ↦ (0 : ℂ) by ext i; fin_cases i <;> rfl]; dsimp only [α]; simp
  rwa [hα_0] at hev0

lemma pderiv_comm_eq {σ : Type*} [DecidableEq σ] (i j : σ) (P : MvPolynomial σ ℂ) :
    pderiv i (pderiv j P) = pderiv j (pderiv i P) := by
  induction P using induction_on with
  | C a => simp
  | add p q hp hq => simp [hp, hq]
  | mul_X p k hp =>
    simp only [pderiv_mul, map_add, hp]
    by_cases h1 : k = j
    · subst h1; by_cases h2 : k = i
      · subst h2; simp
      · simp [pderiv_X_of_ne h2]
    · by_cases h2 : k = i
      · subst h2; simp [pderiv_X_of_ne h1]
      · simp [pderiv_X_of_ne h1, pderiv_X_of_ne h2]

noncomputable def epSub0 : M4 →ₐ[ℂ] M4 := aeval ![X 0, X 2, 0, 0]
noncomputable def epSub1 : M4 →ₐ[ℂ] M4 := aeval ![X 1, X 3, 0, 0]

set_option maxHeartbeats 400000 in
lemma endpoint_T_cov {N : ℕ} (W : WeightsN N 3 ℂ) (S : Finset (V N)) (hevS : Even S.card)
    (p q : V N) (b h : Fin 3) (e : ℂ) :
    let mix : (S → Bool) → V N → Fin 3 := fun w v ↦ if hv : v ∈ S then (if w ⟨v, hv⟩ then h else b) else b
    let μ4 : V N → Fin 3 → M4 := fun r c ↦
      X 0 * C (edgeMatrix W (p, b) (r, c)) + X 1 * C (edgeMatrix W (q, b) (r, c)) +
      X 2 * C (edgeMatrix W (p, h) (r, c)) + X 3 * C (edgeMatrix W (q, h) (r, c))
    let E (w : S → Bool) : M4 := H W S (mix w) μ4
    let K0 : M4 := ∑ w : S → Bool, binSign w * epSub0 (E w) * epSub1 (E fun x ↦ !w x)
    let T00 : M4 := (∑ w : S → Bool, binSign w * epSub0 (pderiv 2 (pderiv 3 (E w))) * epSub1 (E fun x ↦ !w x)) + C e * K0
    let T01 : M4 := ∑ w : S → Bool, binSign w * epSub0 (pderiv 2 (E w)) * epSub1 (pderiv 3 (E fun x ↦ !w x))
    let T10 : M4 := ∑ w : S → Bool, binSign w * epSub0 (pderiv 3 (E w)) * epSub1 (pderiv 2 (E fun x ↦ !w x))
    let T11 : M4 := (∑ w : S → Bool, binSign w * epSub0 (E w) * epSub1 (pderiv 2 (pderiv 3 (E fun x ↦ !w x)))) + C e * K0
    ∀ (a b' c d' : ℂ), a * a + b' * b' = 1 → c * c + d' * d' = 1 → a * c + b' * d' = 0 →
      rotMap a b' c d' T01 = C (a * c) * T00 + C (a * d') * T01 + C (b' * c) * T10 + C (b' * d') * T11 ∧
      rotMap a b' c d' T10 = C (c * a) * T00 + C (c * b') * T01 + C (d' * a) * T10 + C (d' * b') * T11 ∧
      rotMap a b' c d' T11 = C (c * c) * T00 + C (c * d') * T01 + C (d' * c) * T10 + C (d' * d') * T11 := by
  intro mix μ4 E K0 T00 T01 T10 T11 a b' c d' h₁ h₂ h₁₂
  let J00 : M4 := ∑ w : S → Bool, binSign w * epSub0 (pderiv 2 (pderiv 3 (E w))) * epSub1 (E fun x ↦ !w x)
  let J01 : M4 := T01; let J10 : M4 := T10
  let J11 : M4 := ∑ w : S → Bool, binSign w * epSub0 (E w) * epSub1 (pderiv 2 (pderiv 3 (E fun x ↦ !w x)))
  have hdet2 : (a * d' - b' * c) ^ 2 = 1 := by
    have : (a * d' - b' * c) ^ 2 = (a * a + b' * b') * (c * c + d' * d') - (a * c + b' * d') ^ 2 := by ring
    rw [this, h₁, h₂, h₁₂]; ring
  have hdetS {σ : Type} : (C (a * d' - b' * c) : MvPolynomial σ ℂ) ^ S.card = 1 := by
    rcases hevS with ⟨m, hm⟩; rw [hm, ← two_mul, pow_mul, ← map_pow, hdet2, map_one, one_pow]
  have hK0_inv : rotMap a b' c d' K0 = K0 := by
    have horth := H_replica_orthogonal (R := M4) W S (fun _ ↦ b) (fun _ ↦ h)
      (fun r k ↦ epSub0 (μ4 r k)) (fun r k ↦ epSub1 (μ4 r k)) (C a) (C b') (C c) (C d')
      (by rw [← map_mul, ← map_mul, ← map_add, h₁, map_one])
      (by rw [← map_mul, ← map_mul, ← map_add, h₂, map_one])
      (by rw [← map_mul, ← map_mul, ← map_add, h₁₂, map_zero])
    rw [← map_mul, ← map_mul, ← map_sub, hdetS (σ := Fin 4), one_mul] at horth
    have hl0 : (fun r k ↦ C a * epSub0 (μ4 r k) + C b' * epSub1 (μ4 r k)) = fun r k ↦ rotMap a b' c d' (epSub0 (μ4 r k)) := by
      funext r k; simp only [μ4, epSub0, epSub1, rotMap, map_add, map_mul, aeval_X, aeval_C, algebraMap_eq,
        cons_val_zero, cons_val_one, Matrix.cons_val, zero_mul, add_zero]; ring
    have hl1 : (fun r k ↦ C c * epSub0 (μ4 r k) + C d' * epSub1 (μ4 r k)) = fun r k ↦ rotMap a b' c d' (epSub1 (μ4 r k)) := by
      funext r k; simp only [μ4, epSub0, epSub1, rotMap, map_add, map_mul, aeval_X, aeval_C, algebraMap_eq,
        cons_val_zero, cons_val_one, Matrix.cons_val, zero_mul, add_zero]; ring
    rw [hl0, hl1] at horth; dsimp only [K0]; rw [map_sum]
    calc ∑ w : S → Bool, rotMap a b' c d' (binSign w * epSub0 (E w) * epSub1 (E fun x ↦ !w x))
        = binPair (fun w : S → Bool ↦ H W S (mix w) (fun r k ↦ rotMap a b' c d' (epSub0 (μ4 r k))))
            (fun w : S → Bool ↦ H W S (mix w) (fun r k ↦ rotMap a b' c d' (epSub1 (μ4 r k)))) := by
          unfold binPair; refine sum_congr rfl fun w _ ↦ ?_
          dsimp only [E]; rw [map_mul, map_mul, map_binSign (rotMap a b' c d'), map_H, map_H, map_H, map_H]
      _ = binPair (fun w : S → Bool ↦ H W S (mix w) (fun r k ↦ epSub0 (μ4 r k)))
            (fun w : S → Bool ↦ H W S (mix w) (fun r k ↦ epSub1 (μ4 r k))) := horth
      _ = _ := sum_congr rfl fun w _ ↦ by dsimp only [E]; rw [map_H, map_H]
  have hJ_bil (u₀ u₁ v₀ v₁ : ℂ) :
      let u₀' := a * u₀ + b' * u₁; let u₁' := c * u₀ + d' * u₁
      let v₀' := a * v₀ + b' * v₁; let v₁' := c * v₀ + d' * v₁
      C (u₀' * v₀') * rotMap a b' c d' J00 + C (u₀' * v₁') * rotMap a b' c d' J01 +
        C (u₁' * v₀') * rotMap a b' c d' J10 + C (u₁' * v₁') * rotMap a b' c d' J11 =
      C (u₀ * v₀) * J00 + C (u₀ * v₁) * J01 + C (u₁ * v₀) * J10 + C (u₁ * v₁) * J11 := by
    intro u₀' u₁' v₀' v₁'
    let lift4 : M4 →ₐ[ℂ] MvPolynomial (Fin 6) ℂ := aeval ![X 0, X 1, X 2, X 3]
    let proj4 : MvPolynomial (Fin 6) ℂ →ₐ[ℂ] M4 := aeval ![X 0, X 1, X 2, X 3, 0, 0]
    have hpl (P : M4) : proj4 (lift4 P) = P := by
      change (proj4.comp lift4) P = AlgHom.id ℂ _ P; congr 1; apply algHom_ext; intro i; fin_cases i <;> simp [proj4, lift4]
    let ψ0 (a₀ a₁ : M4) (cu cv : ℂ) : M4 →ₐ[ℂ] MvPolynomial (Fin 6) ℂ := aeval ![lift4 a₀, lift4 a₁, C cu * X 4, C cv * X 5]
    have hψ4 (a₀ a₁ : M4) (cu cv : ℂ) (P : M4) : pderiv 4 (ψ0 a₀ a₁ cu cv P) = C cu * ψ0 a₀ a₁ cu cv (pderiv 2 P) := by
      have hl (Q : M4) : pderiv 4 (lift4 Q) = 0 := by rw [pderiv_aeval, Fin.sum_univ_four]; simp
      rw [pderiv_aeval, Fin.sum_univ_four]; simp [ψ0, hl, mul_comm]
    have hψ5 (a₀ a₁ : M4) (cu cv : ℂ) (P : M4) : pderiv 5 (ψ0 a₀ a₁ cu cv P) = C cv * ψ0 a₀ a₁ cu cv (pderiv 3 P) := by
      have hl (Q : M4) : pderiv 5 (lift4 Q) = 0 := by rw [pderiv_aeval, Fin.sum_univ_four]; simp
      rw [pderiv_aeval, Fin.sum_univ_four]; simp [ψ0, hl, mul_comm]
    have hpψ (a₀ a₁ : M4) (cu cv : ℂ) (P : M4) : proj4 (ψ0 a₀ a₁ cu cv P) = aeval ![a₀, a₁, 0, 0] P := by
      change (proj4.comp (ψ0 a₀ a₁ cu cv)) P = _; congr 1; apply algHom_ext; intro i
      fin_cases i
      · simp only [AlgHom.comp_apply, ψ0, aeval_X]; exact hpl a₀
      · simp only [AlgHom.comp_apply, ψ0, aeval_X]; exact hpl a₁
      · simp [AlgHom.comp_apply, ψ0, proj4]
      · simp [AlgHom.comp_apply, ψ0, proj4]
    have hdiff (a₀ a₁ b₀ b₁ : M4) (cu₀ cu₁ cv₀ cv₁ : ℂ) :
        proj4 (pderiv 4 (pderiv 5 (binPair (fun w : S → Bool ↦ H W S (mix w) (fun r k ↦ ψ0 a₀ a₁ cu₀ cv₀ (μ4 r k)))
            (fun w : S → Bool ↦ H W S (mix w) (fun r k ↦ ψ0 b₀ b₁ cu₁ cv₁ (μ4 r k)))))) =
        C (cu₀ * cv₀) * (∑ w : S → Bool, binSign w * aeval ![a₀, a₁, 0, 0] (pderiv 2 (pderiv 3 (E w))) * aeval ![b₀, b₁, 0, 0] (E fun x ↦ !w x)) +
        C (cu₀ * cv₁) * (∑ w : S → Bool, binSign w * aeval ![a₀, a₁, 0, 0] (pderiv 2 (E w)) * aeval ![b₀, b₁, 0, 0] (pderiv 3 (E fun x ↦ !w x))) +
        C (cu₁ * cv₀) * (∑ w : S → Bool, binSign w * aeval ![a₀, a₁, 0, 0] (pderiv 3 (E w)) * aeval ![b₀, b₁, 0, 0] (pderiv 2 (E fun x ↦ !w x))) +
        C (cu₁ * cv₁) * (∑ w : S → Bool, binSign w * aeval ![a₀, a₁, 0, 0] (E w) * aeval ![b₀, b₁, 0, 0] (pderiv 2 (pderiv 3 (E fun x ↦ !w x)))) := by
      unfold binPair; rw [map_sum, map_sum, map_sum, mul_sum, mul_sum, mul_sum, mul_sum,
        ← sum_add_distrib, ← sum_add_distrib, ← sum_add_distrib]
      refine sum_congr rfl fun w _ ↦ ?_
      have hH0 : H W S (mix w) (fun r k ↦ ψ0 a₀ a₁ cu₀ cv₀ (μ4 r k)) = ψ0 a₀ a₁ cu₀ cv₀ (E w) := (map_H _ ..).symm
      have hH1 : H W S (mix fun x ↦ !w x) (fun r k ↦ ψ0 b₀ b₁ cu₁ cv₁ (μ4 r k)) = ψ0 b₀ b₁ cu₁ cv₁ (E fun x ↦ !w x) := (map_H _ ..).symm
      have hprojC (z : ℂ) : proj4 (C z) = C z := by simp [proj4]
      dsimp only; rw [hH0, hH1, ← map_binSign (C (σ := Fin 6)) w, mul_assoc, pderiv_C_mul, pderiv_C_mul, pderiv_mul, map_add, pderiv_mul, pderiv_mul]
      simp only [hψ4, hψ5, pderiv_C_mul, map_mul, map_add, hprojC, hpψ, ← map_binSign (C (σ := Fin 4)) w]; ring
    have horth := H_replica_orthogonal (R := MvPolynomial (Fin 6) ℂ) W S (fun _ ↦ b) (fun _ ↦ h)
      (fun r k ↦ ψ0 (X 0) (X 2) u₀ v₀ (μ4 r k)) (fun r k ↦ ψ0 (X 1) (X 3) u₁ v₁ (μ4 r k)) (C a) (C b') (C c) (C d')
      (by rw [← map_mul, ← map_mul, ← map_add, h₁, map_one])
      (by rw [← map_mul, ← map_mul, ← map_add, h₂, map_one])
      (by rw [← map_mul, ← map_mul, ← map_add, h₁₂, map_zero])
    rw [← map_mul, ← map_mul, ← map_sub, hdetS (σ := Fin 6), one_mul] at horth
    let rp0 := rotMap a b' c d' (X 0); let rp1 := rotMap a b' c d' (X 1)
    let rq0 := rotMap a b' c d' (X 2); let rq1 := rotMap a b' c d' (X 3)
    have hl0 : (fun r k ↦ C a * ψ0 (X 0) (X 2) u₀ v₀ (μ4 r k) + C b' * ψ0 (X 1) (X 3) u₁ v₁ (μ4 r k)) =
        fun r k ↦ ψ0 rp0 rq0 u₀' v₀' (μ4 r k) := by
      funext r k; simp only [μ4, ψ0, lift4, rp0, rq0, rotMap, u₀', v₀', map_add, map_mul, aeval_X, aeval_C,
        algebraMap_eq, cons_val_zero, cons_val_one, Matrix.cons_val]; ring
    have hl1 : (fun r k ↦ C c * ψ0 (X 0) (X 2) u₀ v₀ (μ4 r k) + C d' * ψ0 (X 1) (X 3) u₁ v₁ (μ4 r k)) =
        fun r k ↦ ψ0 rp1 rq1 u₁' v₁' (μ4 r k) := by
      funext r k; simp only [μ4, ψ0, lift4, rp1, rq1, rotMap, u₁', v₁', map_add, map_mul, aeval_X, aeval_C,
        algebraMap_eq, cons_val_zero, cons_val_one, Matrix.cons_val]; ring
    rw [hl0, hl1] at horth
    have hact := congrArg (fun P ↦ proj4 (pderiv 4 (pderiv 5 P))) horth
    rw [hdiff rp0 rq0 rp1 rq1 u₀' u₁' v₀' v₁', hdiff (X 0) (X 2) (X 1) (X 3) u₀ u₁ v₀ v₁] at hact
    have hs0 (P : M4) : aeval ![rp0, rq0, 0, 0] P = rotMap a b' c d' (epSub0 P) := by
      change _ = ((rotMap a b' c d').comp epSub0) P; congr 1; apply algHom_ext; intro i; fin_cases i <;> simp [rp0, rq0, epSub0]
    have hs1 (P : M4) : aeval ![rp1, rq1, 0, 0] P = rotMap a b' c d' (epSub1 P) := by
      change _ = ((rotMap a b' c d').comp epSub1) P; congr 1; apply algHom_ext; intro i; fin_cases i <;> simp [rp1, rq1, epSub1]
    have hrJ (f g : (S → Bool) → M4) :
        (∑ w : S → Bool, binSign w * rotMap a b' c d' (epSub0 (f w)) * rotMap a b' c d' (epSub1 (g fun x ↦ !w x))) =
        rotMap a b' c d' (∑ w : S → Bool, binSign w * epSub0 (f w) * epSub1 (g fun x ↦ !w x)) := by
      rw [map_sum]; exact sum_congr rfl fun w _ ↦ by rw [map_mul, map_mul, map_binSign (rotMap a b' c d')]
    have he0 : aeval ![X 0, X 2, 0, 0] = epSub0 := rfl
    have he1 : aeval ![X 1, X 3, 0, 0] = epSub1 := rfl
    simp only [hs0, hs1, he0, he1] at hact
    rw [hrJ (fun w ↦ pderiv 2 (pderiv 3 (E w))) E, hrJ (fun w ↦ pderiv 2 (E w)) (fun w ↦ pderiv 3 (E w)),
      hrJ (fun w ↦ pderiv 3 (E w)) (fun w ↦ pderiv 2 (E w)), hrJ E (fun w ↦ pderiv 2 (pderiv 3 (E w)))] at hact
    exact hact
  have h01 := hJ_bil a b' c d'; have h10 := hJ_bil c d' a b'; have h11 := hJ_bil c d' c d'
  have hsr : a * a + b' * b' = 1 ∧ c * a + d' * b' = 0 ∧ a * c + b' * d' = 0 ∧ c * c + d' * d' = 1 :=
    ⟨h₁, by linear_combination h₁₂, h₁₂, h₂⟩
  simp only [hsr.1, hsr.2.1, hsr.2.2.1, hsr.2.2.2, one_mul, mul_one, zero_mul, mul_zero, map_one, map_zero, add_zero, zero_add] at h01 h10 h11
  have hC0 (x y : ℂ) (hxy : x + y = 0) : (C x : M4) * C e + C y * C e = 0 := by rw [← add_mul, ← map_add, hxy, map_zero, zero_mul]
  have hC1 (x y : ℂ) (hxy : x + y = 1) : (C x : M4) * C e + C y * C e = C e := by rw [← add_mul, ← map_add, hxy, map_one, one_mul]
  refine ⟨?_, ?_, ?_⟩
  · change rotMap a b' c d' J01 = C (a * c) * (J00 + C e * K0) + C (a * d') * J01 + C (b' * c) * J10 + C (b' * d') * (J11 + C e * K0)
    rw [h01]; linear_combination -K0 * hC0 _ _ h₁₂
  · change rotMap a b' c d' J10 = C (c * a) * (J00 + C e * K0) + C (c * b') * J01 + C (d' * a) * J10 + C (d' * b') * (J11 + C e * K0)
    rw [h10]; linear_combination -K0 * hC0 _ _ hsr.2.1
  · change rotMap a b' c d' (J11 + C e * K0) = C (c * c) * (J00 + C e * K0) + C (c * d') * J01 + C (d' * c) * J10 + C (d' * d') * (J11 + C e * K0)
    rw [map_add, map_mul, show rotMap a b' c d' (C e) = C e by simp [rotMap], hK0_inv, h11]
    linear_combination -K0 * hC1 _ _ h₂

set_option maxHeartbeats 400000 in
theorem endpoint_eq_one {N : ℕ} (hN : 6 ≤ N) (heven : Even N) (W : WeightsN N 3 ℂ)
    (hW : EqSystemN N 3 W) {p q : V N} (hpq : p ≠ q) (b : Fin 3)
    (hd : edgeMatrix W (p, b) (q, b) ≠ 0) :
    edgeMatrix W (p, b) (q, b) * pureCofactor W b p q = 1 := by
  obtain ⟨h, hhb⟩ := exists_ne b
  have hbh : b ≠ h := hhb.symm
  set S : Finset (V N) := (univ.erase p).erase q
  have hqnot : q ∉ S := notMem_erase q _
  have hpnot : p ∉ S := fun hp' ↦ (notMem_erase p univ) (mem_of_mem_erase hp')
  have hS_insq : insert q S = univ.erase p := insert_erase (mem_erase.mpr ⟨hpq.symm, mem_univ q⟩)
  have hS_insp : insert p S = univ.erase q := by
    rw [show S = (univ.erase q).erase p by simp [S, erase_right_comm]]
    exact insert_erase (mem_erase.mpr ⟨hpq, mem_univ p⟩)
  have hcard : S.card = N - 2 := by
    rw [card_erase_of_mem (mem_erase.mpr ⟨hpq.symm, mem_univ q⟩), card_erase_of_mem (mem_univ p), card_univ, Fintype.card_fin]; omega
  have hevS : Even S.card := by rcases heven with ⟨m, hm⟩; exact ⟨m - 1, by omega⟩
  set d : ℂ := edgeMatrix W (p, b) (q, b)
  set e : ℂ := edgeMatrix W (p, h) (q, h)
  let mix : (S → Bool) → V N → Fin 3 := fun w v ↦ if hv : v ∈ S then (if w ⟨v, hv⟩ then h else b) else b
  let μ4 : V N → Fin 3 → M4 := fun r c ↦
    X 0 * C (edgeMatrix W (p, b) (r, c)) + X 1 * C (edgeMatrix W (q, b) (r, c)) +
    X 2 * C (edgeMatrix W (p, h) (r, c)) + X 3 * C (edgeMatrix W (q, h) (r, c))
  let E (w : S → Bool) : M4 := H W S (mix w) μ4
  have hμ4_p (r : V N) (c : Fin 3) :
      pderiv 1 (μ4 r c) = C (edgeMatrix W (q, b) (r, c)) ∧
      pderiv 2 (μ4 r c) = C (edgeMatrix W (p, h) (r, c)) ∧
      pderiv 3 (μ4 r c) = C (edgeMatrix W (q, h) (r, c)) := ⟨by simp [μ4], by simp [μ4], by simp [μ4]⟩
  have hμ4_qb : μ4 q b = C d * X 0 := by
    simp only [μ4, edgeMatrix_same, map_zero, mul_zero, add_zero, edgeMatrix_diag hN heven W hW p q h b hhb,
      edgeMatrix_diag hN heven W hW q q h b hhb]; ring
  have hμ4_qh : μ4 q h = C e * X 2 := by
    simp only [μ4, edgeMatrix_same, map_zero, mul_zero, add_zero, zero_add, edgeMatrix_diag hN heven W hW p q b h hbh,
      edgeMatrix_diag hN heven W hW q q b h hbh]; ring
  have hμ4_ph : μ4 p h = C e * X 3 := by
    simp only [μ4, edgeMatrix_same, map_zero, mul_zero, add_zero, zero_add, edgeMatrix_diag hN heven W hW q p b h hbh,
      edgeMatrix_symm W (q, h) (p, h)]; ring
  let eval_y0 : M4 →ₐ[ℂ] M4 := aeval ![X 0, 0, X 2, 0]
  let eval_x0 : M4 →ₐ[ℂ] M4 := aeval ![0, X 1, 0, X 3]
  let eval_00 : M4 →ₐ[ℂ] M4 := aeval ![X 0, 0, 0, 0]
  let eval_0y : M4 →ₐ[ℂ] M4 := aeval ![0, X 1, 0, 0]
  have hH_eval_site (u : V N) (i0 i2 : Fin 4) (f : Fin 4 → M4)
      (hμf : ∀ r c, aeval f (μ4 r c) = X i0 * C (edgeMatrix W (u, b) (r, c)) + X i2 * C (edgeMatrix W (u, h) (r, c)))
      (ι : V N → Fin 3) (hpal : ∀ v ∈ univ.erase u, ι v = b ∨ ι v = h) :
      aeval f (H W (univ.erase u) ι μ4) =
        (if ∀ v ∈ univ.erase u, ι v = b then X i0 else 0) + (if ∀ v ∈ univ.erase u, ι v = h then X i2 else 0) := by
    apply sub_eq_zero.mp; refine mvPoly_eq_zero_of_eval_pos_real _ fun z _ ↦ ?_
    rw [map_sub, sub_eq_zero, map_H]
    have hcomp : aeval (fun i ↦ (z i : ℂ)) (H W (univ.erase u) ι fun v c ↦ aeval f (μ4 v c)) =
        H W (univ.erase u) ι (rowMean W u (fun c ↦ if c = b then (z i0 : ℂ) else if c = h then (z i2 : ℂ) else 0)) := by
      rw [map_H]; congr 1; funext r c
      rw [hμf r c]; simp only [rowMean, map_add, map_mul, aeval_X, aeval_C, alg_id]
      rw [← sum_subset (s₁ := {b, h}) (subset_univ _)]
      · rw [sum_pair hbh]; simp [hhb]
      · intro i _ hi; simp only [mem_insert, mem_singleton, not_or] at hi; simp [hi.1, hi.2]
    rw [hcomp, whole_binary_exact (by omega) heven W hW u b h ι hpal, ← sum_subset (s₁ := {b, h}) (subset_univ _)]
    · rw [sum_pair hbh]; simp only [map_add, hbh, hhb, if_true, if_false]; split_ifs <;> simp
    · intro i _ hi; simp only [mem_insert, mem_singleton, not_or] at hi
      exact if_neg fun hall ↦ by
        obtain ⟨r, hr⟩ := card_pos.mp (by rw [card_erase_of_mem (mem_univ u), card_univ, Fintype.card_fin]; omega : 0 < (univ.erase u).card)
        rcases hpal r hr with h1 | h2
        · exact hi.1 ((hall r hr).symm.trans h1)
        · exact hi.2 ((hall r hr).symm.trans h2)
  have hH_eval_p := hH_eval_site p 0 2 ![X 0, 0, X 2, 0] fun r c ↦ by simp [μ4]
  have hH_eval_q := hH_eval_site q 1 3 ![0, X 1, 0, X 3] fun r c ↦ by simp [μ4]
  have hB1 (w : S → Bool) :
      eval_y0 (pderiv 1 (E w) + C d * X 0 * E w) = if w = fun _ ↦ false then X 0 else 0 := by
    have hins := H_insert W hqnot (mix w) μ4
    simp only [hS_insq, show mix w q = b by simp [mix, hqnot], hμ4_qb, algebraMap_eq] at hins
    have hp1 : pderiv 1 (E w) = ∑ r ∈ S, C (edgeMatrix W (q, b) (r, mix w r)) * H W (S.erase r) (mix w) μ4 := by
      dsimp only [E]; rw [pderiv_H]; exact sum_congr rfl fun r _ ↦ by rw [(hμ4_p r (mix w r)).1]
    have hsum : pderiv 1 (E w) + C d * X 0 * E w = H W (univ.erase p) (mix w) μ4 := by rw [hins, hp1]; ring
    rw [hsum, hH_eval_p (mix w) (fun v _ ↦ by
      by_cases hv : v ∈ S
      · simp only [mix, dif_pos hv]; cases w ⟨v, hv⟩ <;> simp
      · simp [mix, hv])]
    have hiff_b : (∀ v ∈ univ.erase p, mix w v = b) ↔ w = fun _ ↦ false := by
      refine ⟨fun hv ↦ funext fun ⟨r, hr⟩ ↦ ?_, fun h' v _ ↦ by subst h'; by_cases hvS : v ∈ S <;> simp [mix, hvS]⟩
      have h1 := hv r (mem_of_mem_erase hr); simp only [mix, dif_pos hr] at h1
      cases hw : w ⟨r, hr⟩
      · rfl
      · rw [hw] at h1; exact absurd h1 hhb
    have hnot_h : ¬ (∀ v ∈ univ.erase p, mix w v = h) := fun hv ↦ hbh (by simpa [mix, hqnot] using hv q (mem_erase.mpr ⟨hpq.symm, mem_univ q⟩))
    rw [if_neg hnot_h, add_zero, if_congr hiff_b rfl rfl]
  have hBh (u v : V N) (hvnot : v ∉ S) (hins_eq : insert v S = univ.erase u)
      (hvu : v ∈ univ.erase u) (jd jx : Fin 4) (e0 : M4) (ev : M4 →ₐ[ℂ] M4)
      (hpd : ∀ r c, pderiv jd (μ4 r c) = C (edgeMatrix W (v, h) (r, c)))
      (hμvh : μ4 v h = C e * X jx)
      (hev_u : ∀ ι, (∀ r ∈ univ.erase u, ι r = b ∨ ι r = h) →
        ev (H W (univ.erase u) ι μ4) = (if ∀ r ∈ univ.erase u, ι r = b then e0 else 0) + (if ∀ r ∈ univ.erase u, ι r = h then X jx else 0))
      (w : S → Bool) :
      ev (pderiv jd (E w) + C e * X jx * E w) = if w = fun _ ↦ true then X jx else 0 := by
    let mvh : V N → Fin 3 := update (mix w) v h
    have hins := H_insert W hvnot mvh μ4
    simp only [hins_eq, show mvh v = h by simp [mvh], hμvh, algebraMap_eq] at hins
    have hcongr_S : H W S mvh μ4 = E w :=
      H_congr_word W S (fun r hr ↦ update_of_ne (fun (h' : r = v) ↦ hvnot (h' ▸ hr)) h (mix w)) μ4
    have hpd' : pderiv jd (E w) = ∑ r ∈ S, C (edgeMatrix W (v, h) (r, mvh r)) * H W (S.erase r) mvh μ4 := by
      dsimp only [E]; rw [pderiv_H]; refine sum_congr rfl fun r hr ↦ ?_
      have hrv : r ≠ v := fun h' ↦ hvnot (h' ▸ hr)
      rw [hpd r (mix w r), show mvh r = mix w r from update_of_ne hrv h (mix w),
        H_congr_word W (S.erase r) (fun s hs ↦ (update_of_ne (fun (h' : s = v) ↦ hvnot (h' ▸ mem_of_mem_erase hs)) h (mix w)).symm) μ4]
    have hsum : pderiv jd (E w) + C e * X jx * E w = H W (univ.erase u) mvh μ4 := by rw [hins, hcongr_S, hpd']; ring
    rw [hsum, hev_u mvh (fun r _ ↦ by
      by_cases hrv : r = v
      · subst hrv; exact Or.inr (by simp [mvh])
      · dsimp only [mvh]; rw [update_of_ne hrv]; by_cases hr : r ∈ S
        · simp only [mix, dif_pos hr]; cases w ⟨r, hr⟩ <;> simp
        · simp [mix, hr])]
    have hnot_b : ¬ (∀ r ∈ univ.erase u, mvh r = b) := fun hr ↦ hhb (by simpa [mvh] using hr v hvu)
    have hiff_h : (∀ r ∈ univ.erase u, mvh r = h) ↔ w = fun _ ↦ true := by
      refine ⟨fun hr ↦ funext fun ⟨r, hrS⟩ ↦ ?_, fun h' r hr ↦ ?_⟩
      · have hrv : r ≠ v := fun h' ↦ hvnot (h' ▸ hrS)
        have h1 := hr r (hins_eq ▸ mem_insert_of_mem hrS); simp only [mvh, update_of_ne hrv, mix, dif_pos hrS] at h1
        cases hw : w ⟨r, hrS⟩
        · rw [hw] at h1; exact absurd h1 hbh
        · rfl
      · subst h'; by_cases hrv : r = v
        · subst hrv; simp [mvh]
        · have hrS : r ∈ S := by have : r ∈ insert v S := hins_eq.symm ▸ hr; exact (mem_insert.mp this).resolve_left hrv
          simp [mvh, update_of_ne hrv, mix, hrS]
    rw [if_neg hnot_b, zero_add, if_congr hiff_h rfl rfl]
  have hB2 (w : S → Bool) : eval_y0 (pderiv 3 (E w) + C e * X 2 * E w) = if w = fun _ ↦ true then X 2 else 0 :=
    hBh p q hqnot hS_insq (mem_erase.mpr ⟨hpq.symm, mem_univ q⟩) 3 2 (X 0) eval_y0 (fun r c ↦ (hμ4_p r c).2.2) hμ4_qh hH_eval_p w
  have hB3 (w : S → Bool) : eval_x0 (pderiv 2 (E w) + C e * X 3 * E w) = if w = fun _ ↦ true then X 3 else 0 :=
    hBh q p hpnot hS_insp (mem_erase.mpr ⟨hpq, mem_univ p⟩) 2 3 (X 1) eval_x0 (fun r c ↦ (hμ4_p r c).2.1) hμ4_ph hH_eval_q w
  have hp2_eval_y0 (P : M4) : pderiv 2 (eval_y0 P) = eval_y0 (pderiv 2 P) := by rw [pderiv_aeval, Fin.sum_univ_four]; simp [eval_y0]
  have hcomp_00_y0 (P : M4) : eval_00 (eval_y0 P) = eval_00 P := by
    change (eval_00.comp eval_y0) P = eval_00 P; congr 1; apply algHom_ext; intro i; fin_cases i <;> simp [eval_00, eval_y0]
  have hcomp_0y_x0 (P : M4) : eval_0y (eval_x0 P) = eval_0y P := by
    change (eval_0y.comp eval_x0) P = eval_0y P; congr 1; apply algHom_ext; intro i; fin_cases i <;> simp [eval_0y, eval_x0]
  have hB1'' (w : S → Bool) : eval_00 (pderiv 1 (E w) + C d * X 0 * E w) = if w = fun _ ↦ false then X 0 else 0 := by
    have h1 := congrArg eval_00 (hB1 w); rw [hcomp_00_y0] at h1; rw [h1]; split_ifs <;> simp [eval_00]
  have hB1' (w : S → Bool) : eval_00 (pderiv 1 (pderiv 2 (E w)) + C d * X 0 * pderiv 2 (E w)) = 0 := by
    have h1 := congrArg (fun P ↦ eval_00 (pderiv 2 P)) (hB1 w); rw [hp2_eval_y0, hcomp_00_y0] at h1
    have hL : pderiv 2 (pderiv 1 (E w) + C d * X 0 * E w) = pderiv 1 (pderiv 2 (E w)) + C d * X 0 * pderiv 2 (E w) := by
      rw [map_add, pderiv_comm_eq 2 1, pderiv_mul, pderiv_C_mul, pderiv_X_of_ne (by decide : (0 : Fin 4) ≠ 2)]; ring
    rw [← hL, h1]; split_ifs <;> simp
  have hB2' (w : S → Bool) : eval_00 (pderiv 3 (E w)) = 0 := by
    have h1 := congrArg eval_00 (hB2 w); rw [hcomp_00_y0] at h1
    have hL : eval_00 (pderiv 3 (E w) + C e * X 2 * E w) = eval_00 (pderiv 3 (E w)) := by simp [eval_00]
    rw [← hL, h1]; split_ifs <;> simp [eval_00]
  have hB2'' (w : S → Bool) : eval_00 (pderiv 2 (pderiv 3 (E w)) + C e * E w) = if w = fun _ ↦ true then 1 else 0 := by
    have h1 := congrArg (fun P ↦ eval_00 (pderiv 2 P)) (hB2 w); rw [hp2_eval_y0, hcomp_00_y0] at h1
    have hL : eval_00 (pderiv 2 (pderiv 3 (E w) + C e * X 2 * E w)) = eval_00 (pderiv 2 (pderiv 3 (E w)) + C e * E w) := by
      rw [map_add, pderiv_mul, pderiv_C_mul, pderiv_X_self, mul_one]; simp [eval_00]
    rw [← hL, h1]; split_ifs <;> simp
  have hB3' (w : S → Bool) : eval_0y (pderiv 2 (E w)) = 0 := by
    have h1 := congrArg eval_0y (hB3 w); rw [hcomp_0y_x0] at h1
    have hL : eval_0y (pderiv 2 (E w) + C e * X 3 * E w) = eval_0y (pderiv 2 (E w)) := by simp [eval_0y]
    rw [← hL, h1]; split_ifs <;> simp [eval_0y]
  have hB4 (a₀ a₁ : M4) : aeval ![a₀, a₁, 0, 0] (pderiv 2 (pderiv 3 (E (fun _ ↦ true))) + C e * E (fun _ ↦ true)) = 1 := by
    let φ : M4 →ₐ[ℂ] M4 := aeval ![0, 0, X 2, X 3]
    have hφ2 (P : M4) : pderiv 2 (φ P) = φ (pderiv 2 P) := by rw [pderiv_aeval, Fin.sum_univ_four]; simp [φ]
    have hφ3 (P : M4) : pderiv 3 (φ P) = φ (pderiv 3 P) := by rw [pderiv_aeval, Fin.sum_univ_four]; simp [φ]
    have hEt : φ (E (fun _ ↦ true)) = E (fun _ ↦ true) := by
      dsimp only [E]; rw [map_H, H_eq_sum, H_eq_sum]; refine sum_congr rfl fun T hT ↦ ?_
      congr 1; refine prod_congr rfl fun r hr ↦ ?_
      simp only [mix, dif_pos (mem_powerset.mp hT hr), if_true, μ4, edgeMatrix_diag hN heven W hW p r b h hbh,
        edgeMatrix_diag hN heven W hW q r b h hbh, map_zero, mul_zero, zero_add, map_add, map_mul, φ, aeval_X, aeval_C,
        algebraMap_eq, Matrix.cons_val]
    have hP : φ (pderiv 2 (pderiv 3 (E (fun _ ↦ true))) + C e * E (fun _ ↦ true)) =
        pderiv 2 (pderiv 3 (E (fun _ ↦ true))) + C e * E (fun _ ↦ true) := by
      rw [map_add, map_mul, aeval_C, algebraMap_eq, ← hφ2, ← hφ3, hEt]
    have hc1 : (aeval ![a₀, a₁, 0, 0]).comp φ = (aeval (fun _ : Fin 4 ↦ (0 : M4))).comp eval_00 := by
      apply algHom_ext; intro i; fin_cases i <;> simp [φ, eval_00]
    have h2 := congrArg (aeval ![a₀, a₁, 0, 0]) hP.symm
    change _ = ((aeval ![a₀, a₁, 0, 0]).comp φ) _ at h2; rw [hc1] at h2
    have h3 := congrArg (aeval (fun _ : Fin 4 ↦ (0 : M4))) (hB2'' (fun _ ↦ true))
    rw [if_pos rfl, map_one] at h3; exact h2.trans h3
  -- Define K0, T00, T01, T10, T11
  let K0 : M4 := ∑ w : S → Bool, binSign w * epSub0 (E w) * epSub1 (E fun x ↦ !w x)
  let T00 : M4 := (∑ w : S → Bool, binSign w * epSub0 (pderiv 2 (pderiv 3 (E w))) * epSub1 (E fun x ↦ !w x)) + C e * K0
  let T01 : M4 := ∑ w : S → Bool, binSign w * epSub0 (pderiv 2 (E w)) * epSub1 (pderiv 3 (E fun x ↦ !w x))
  let T10 : M4 := ∑ w : S → Bool, binSign w * epSub0 (pderiv 3 (E w)) * epSub1 (pderiv 2 (E fun x ↦ !w x))
  let T11 : M4 := (∑ w : S → Bool, binSign w * epSub0 (E w) * epSub1 (pderiv 2 (pderiv 3 (E fun x ↦ !w x)))) + C e * K0
  have hT_cov := endpoint_T_cov W S hevS p q b h e
  let eval_q0 : M4 →ₐ[ℂ] M4 := aeval (update X 2 (0 : M4))
  have hp2_sub0 (P : M4) : pderiv 2 (epSub0 P) = epSub0 (pderiv 1 P) := by dsimp only [epSub0]; rw [pderiv_aeval, Fin.sum_univ_four]; simp
  have hp2_sub1 (P : M4) : pderiv 2 (epSub1 P) = 0 := by dsimp only [epSub1]; rw [pderiv_aeval, Fin.sum_univ_four]; simp
  have hq0_s0 (P : M4) : eval_q0 (epSub0 P) = eval_00 P := by
    change (eval_q0.comp epSub0) P = eval_00 P; congr 1; apply algHom_ext; intro i; fin_cases i <;> simp [eval_q0, epSub0, eval_00]
  have hq0_s1 (P : M4) : eval_q0 (epSub1 P) = epSub1 P := by
    change (eval_q0.comp epSub1) P = epSub1 P; congr 1; apply algHom_ext; intro i; fin_cases i <;> simp [eval_q0, epSub1]
  have hvan (f g : (S → Bool) → M4) (j : Fin 4)
      (h0 : ∀ w, aeval (update X j (0 : M4)) (epSub0 (f w)) = 0 ∨ aeval (update X j (0 : M4)) (epSub1 (g w)) = 0) :
      aeval (update X j (0 : M4)) (∑ w : S → Bool, binSign w * epSub0 (f w) * epSub1 (g w)) = 0 := by
    rw [map_sum]; refine sum_eq_zero fun w _ ↦ ?_
    rw [map_mul, map_mul]; rcases h0 w with h' | h'
    · rw [h', mul_zero, zero_mul]
    · rw [h', mul_zero]
  have hcz (j : Fin 4) (sub ev1 ev2 : M4 →ₐ[ℂ] M4) (hc : (aeval (update X j (0 : M4))).comp sub = ev1.comp ev2) (P : M4) (hP : ev2 P = 0) :
      aeval (update X j (0 : M4)) (sub P) = 0 := by
    change ((aeval (update X j (0 : M4))).comp sub) P = 0; rw [hc, AlgHom.comp_apply, hP, map_zero]
  have hT01_x0 : aeval (update X 0 (0 : M4)) T01 = 0 := by
    dsimp only [T01]; exact hvan _ _ 0 fun w ↦
      Or.inl (hcz 0 epSub0 (aeval ![0, X 2, 0, 0]) eval_0y (by apply algHom_ext; intro i; fin_cases i <;> simp [epSub0, eval_0y]) _ (hB3' w))
  have hT01_x3 : aeval (update X 3 (0 : M4)) T01 = 0 := by
    dsimp only [T01]; exact hvan _ _ 3 fun w ↦
      Or.inr (hcz 3 epSub1 (aeval ![X 1, 0, 0, 0]) eval_00 (by apply algHom_ext; intro i; fin_cases i <;> simp [epSub1, eval_00]) _ (hB2' fun x ↦ !w x))
  have hT10_x1 : aeval (update X 1 (0 : M4)) T10 = 0 := by
    dsimp only [T10]; exact hvan _ _ 1 fun w ↦
      Or.inr (hcz 1 epSub1 (aeval ![0, X 3, 0, 0]) eval_0y (by apply algHom_ext; intro i; fin_cases i <;> simp [epSub1, eval_0y]) _ (hB3' fun x ↦ !w x))
  have hT10_x2 : aeval (update X 2 (0 : M4)) T10 = 0 := by
    dsimp only [T10]; exact hvan _ _ 2 fun w ↦
      Or.inl (hcz 2 epSub0 (aeval ![X 0, 0, 0, 0]) eval_00 (by apply algHom_ext; intro i; fin_cases i <;> simp [epSub0, eval_00]) _ (hB2' w))
  have hD2_sum (f g : (S → Bool) → M4) :
      pderiv 2 (∑ w : S → Bool, binSign w * epSub0 (f w) * epSub1 (g w)) +
        C d * X 0 * (∑ w : S → Bool, binSign w * epSub0 (f w) * epSub1 (g w)) =
      ∑ w : S → Bool, binSign w * epSub0 (pderiv 1 (f w) + C d * X 0 * f w) * epSub1 (g w) := by
    rw [map_sum, mul_sum, ← sum_add_distrib]; refine sum_congr rfl fun w _ ↦ ?_
    rw [← map_binSign (C (σ := Fin 4)) w, mul_assoc, pderiv_C_mul, pderiv_mul, hp2_sub0, hp2_sub1, mul_zero, add_zero]
    simp only [map_add, map_mul, epSub0, aeval_C, algebraMap_eq, aeval_X, cons_val_zero]; ring
  have hODE_T01 : eval_q0 (pderiv 2 T01 + C d * X 0 * T01) = 0 := by
    dsimp only [T01]; rw [hD2_sum, map_sum]
    exact sum_eq_zero fun w _ ↦ by rw [map_mul, map_mul, hq0_s0, hB1' w, mul_zero, zero_mul]
  have hT11_sum : T11 = ∑ w : S → Bool, binSign w * epSub0 (E w) *
      epSub1 (pderiv 2 (pderiv 3 (E fun x ↦ !w x)) + C e * E fun x ↦ !w x) := by
    dsimp only [T11, K0]; rw [mul_sum, ← sum_add_distrib]
    exact sum_congr rfl fun w _ ↦ by simp only [map_add, map_mul, epSub1, aeval_C, algebraMap_eq]; ring
  have hODE_T11 : eval_q0 (pderiv 2 T11 + C d * X 0 * T11) = X 0 := by
    rw [hT11_sum, hD2_sum, map_sum, sum_eq_single (fun _ ↦ false)]
    · rw [map_mul, map_mul, show eval_q0 (binSign (fun _ : S ↦ false)) = 1 by simp [binSign], one_mul, hq0_s0, hq0_s1,
        hB1'' (fun _ ↦ false), if_pos rfl, show (fun _ : S ↦ !false) = fun _ ↦ true from funext fun _ ↦ rfl]
      dsimp only [epSub1]; rw [hB4 (X 1) (X 3), mul_one]
    · intro w _ hwf; rw [map_mul, map_mul, hq0_s0, hB1'' w, if_neg hwf, mul_zero, zero_mul]
    · simp
  have hT11_0 : aeval (fun _ : Fin 4 ↦ (0 : ℂ)) T11 = pureCofactor W b p q := by
    have hs0 (P : M4) : aeval (fun _ : Fin 4 ↦ (0 : ℂ)) (epSub0 P) = aeval (fun _ : Fin 4 ↦ (0 : ℂ)) P := by
      change ((aeval (fun _ : Fin 4 ↦ (0 : ℂ))).comp epSub0) P = _; congr 1; apply algHom_ext; intro i; fin_cases i <;> simp [epSub0]
    have hs1 (P : M4) : aeval (fun _ : Fin 4 ↦ (0 : ℂ)) (epSub1 P) = aeval (fun _ : Fin 4 ↦ (0 : ℂ)) (eval_00 P) := by
      change ((aeval (fun _ : Fin 4 ↦ (0 : ℂ))).comp epSub1) P = ((aeval (fun _ : Fin 4 ↦ (0 : ℂ))).comp eval_00) P
      congr 1; apply algHom_ext; intro i; fin_cases i <;> simp [epSub1, eval_00]
    rw [hT11_sum, map_sum, sum_eq_single (fun _ ↦ false)]
    · rw [map_mul, map_mul, show aeval (fun _ : Fin 4 ↦ (0 : ℂ)) (binSign (R := M4) (fun _ : S ↦ false)) = 1 by simp [binSign],
        one_mul, hs0, hs1, hB2'' (fun x ↦ !false), show (fun _ : S ↦ !false) = fun _ ↦ true from funext fun _ ↦ rfl, if_pos rfl, map_one, mul_one]
      dsimp only [E]; rw [map_H, show (fun r c ↦ aeval (fun _ : Fin 4 ↦ (0 : ℂ)) (μ4 r c)) = fun _ _ ↦ (0 : ℂ) by funext r c; simp [μ4],
        H_zero, alg_id, pureCofactor, if_neg hpq]
      exact subHaf_congr_word W S fun v hv ↦ by simp [mix, hv]
    · intro w _ hwf
      have hne : (fun x : S ↦ !w x) ≠ fun _ ↦ true := fun h1 ↦ hwf (funext fun x ↦ by
        have := congrFun h1 x; cases h2 : w x <;> simp [h2] at this ⊢)
      rw [map_mul, map_mul, hs1, hB2'' (fun x ↦ !w x), if_neg hne, map_zero, mul_zero]
    · simp
  rw [← hT11_0]
  exact matrix_normal_form_and_ode T00 T01 T10 T11 d hd hT_cov hT01_x0 hT01_x3 hT10_x1 hT10_x2 hODE_T01 hODE_T11

end Step3Core

end Step3Endpoint

/- Section 7: Step 4 — Monochromatic Matching Uniqueness, 3-Matching Contradiction, and Main Theorems -/

section Step4Combinatorial

open Finset MonochromaticQuantumGraph

lemma matching_support_unique {N : ℕ} (hN : 6 ≤ N) (heven : Even N) (W : WeightsN N 3 ℂ)
    (hW : EqSystemN N 3 W) (b : Fin 3) (p : V N) :
    ∃! q : V N, edgeMatrix W (p, b) (q, b) ≠ 0 := by
  classical
  let U : Finset (V N) := univ.filter (fun q ↦ edgeMatrix W (p, b) (q, b) ≠ 0)
  have hsum1 : (U.card : ℂ) = 1 := by
    calc (U.card : ℂ) = ∑ _q ∈ U, (1 : ℂ) := by simp
      _ = ∑ q ∈ U, edgeMatrix W (p, b) (q, b) * pureCofactor W b p q := by
          refine sum_congr rfl fun q hq ↦ ?_
          have hnz : edgeMatrix W (p, b) (q, b) ≠ 0 := (mem_filter.mp hq).2
          have hpq : p ≠ q := fun h ↦ hnz (by subst h; exact edgeMatrix_same W p b b)
          exact (endpoint_eq_one hN heven W hW hpq b hnz).symm
      _ = ∑ q : V N, edgeMatrix W (p, b) (q, b) * pureCofactor W b p q := by
          refine sum_subset (subset_univ U) fun q _ hq ↦ ?_
          have h0 : edgeMatrix W (p, b) (q, b) = 0 := by simpa [U] using hq
          rw [h0, zero_mul]
      _ = ∑ q : V N, edgeMatrix W (p, b) (q, b) * pureCofactor W b q p :=
          sum_congr rfl fun q _ ↦ by rw [pureCofactor_symm]
      _ = 1 := by simpa using pureCofactor_diag_sum (by omega) W hW b b p
  have hcard1 : U.card = 1 := Nat.cast_injective (R := ℂ) (by simpa using hsum1)
  obtain ⟨q, hq⟩ := card_eq_one.mp hcard1
  refine ⟨q, ?_, ?_⟩
  · have : q ∈ U := hq ▸ mem_singleton_self q
    exact (mem_filter.mp this).2
  · intro r hr
    have : r ∈ U := mem_filter.mpr ⟨mem_univ r, hr⟩
    rw [hq, mem_singleton] at this; exact this

lemma three_matchings_closed_nonconstant {N : ℕ} (hN : 6 ≤ N) (_heven : Even N)
    (M : Fin 3 → Matching (V N))
    (hclosed : ∀ ι : V N → Fin 3, (∀ v, ι ((M (ι v)).partner v) = ι v) → allEqual ι) : False := by
  classical
  have hconst (ι : V N → Fin 3) (hcl : ∀ v, ι ((M (ι v)).partner v) = ι v) (a b : V N) : ι a = ι b := by
    obtain ⟨c, hc⟩ := (allEqual_iff_const (by omega) ι).mp (hclosed ι hcl)
    rw [hc a, hc b]
  -- Helper: no proper nonempty subset can be closed under M c₁ with complement closed under M c₂
  have hno_split (c₁ c₂ : Fin 3) (hne : c₁ ≠ c₂) (A : Finset (V N)) (hA1 : A.Nonempty) (hA2 : A ≠ univ)
      (h1 : ∀ v ∈ A, (M c₁).partner v ∈ A) (h2 : ∀ v ∉ A, (M c₂).partner v ∉ A) : False := by
    let ι : V N → Fin 3 := fun v ↦ if v ∈ A then c₁ else c₂
    have hcl : ∀ v, ι ((M (ι v)).partner v) = ι v := fun v ↦ by
      by_cases hv : v ∈ A
      · simp only [ι, if_pos hv, if_pos (h1 v hv)]
      · simp only [ι, if_neg hv, if_neg (h2 v hv)]
    obtain ⟨a, ha⟩ := hA1
    have hnotall : ∃ b : V N, b ∉ A := by
      by_contra h; push Not at h; exact hA2 (eq_univ_iff_forall.mpr h)
    obtain ⟨b, hb⟩ := hnotall
    have hab := hconst ι hcl a b
    simp only [ι, if_pos ha, if_neg hb] at hab
    exact hne hab
  -- Step 4a: M i and M j share no edge for i ≠ j
  have hdisj (i j : Fin 3) (hij : i ≠ j) (v : V N) : (M i).partner v ≠ (M j).partner v := by
    intro heq
    let A : Finset (V N) := {v, (M i).partner v}
    have hcard : A.card ≤ 2 := card_le_two
    have hne_u : A ≠ univ := fun hu ↦ by
      have : A.card = N := by rw [hu, card_univ, Fintype.card_fin]
      omega
    have hA_i : ∀ x ∈ A, (M i).partner x ∈ A := fun x hx ↦ by
      simp only [A, mem_insert, mem_singleton] at hx ⊢
      rcases hx with rfl | rfl
      · exact Or.inr rfl
      · exact Or.inl ((M i).invol v)
    have hA_j : ∀ x ∈ A, (M j).partner x ∈ A := fun x hx ↦ by
      simp only [A, mem_insert, mem_singleton] at hx ⊢
      rcases hx with rfl | rfl
      · exact Or.inr heq.symm
      · rw [heq]; exact Or.inl ((M j).invol v)
    exact hno_split i j hij A ⟨v, mem_insert_self v _⟩ hne_u hA_i fun x hx hmem ↦
      hx (by simpa [(M j).invol x] using hA_j ((M j).partner x) hmem)
  -- Step 4b: M 0 ∪ M 1 forms a single Hamiltonian cycle of even length N
  let p0 := (M 0).partner; let p1 := (M 1).partner
  let step : V N ≃ V N :=
    ⟨fun v ↦ p1 (p0 v), fun v ↦ p0 (p1 v), fun v ↦ by simp [p0, p1, (M 1).invol, (M 0).invol],
      fun v ↦ by simp [p0, p1, (M 0).invol, (M 1).invol]⟩
  have hconj (k : ℕ) (v : V N) : step^[k] (p0 v) = p0 (step.symm^[k] v) := by
    induction k generalizing v with
    | zero => rfl
    | succ k ih =>
      rw [iterate_succ_apply, iterate_succ_apply,
        show step (p0 v) = p0 (step.symm v) by simp [step, p0, (M 0).invol], ih]
  have hiter_sub (a b : ℕ) (v : V N) : step.symm^[a] (step^[a + b] v) = step^[b] v := by
    induction a with
    | zero => simp
    | succ a ih =>
      rw [show a + 1 + b = (a + b) + 1 by omega, iterate_succ_apply' step (a + b) v,
        iterate_succ_apply step.symm a, step.symm_apply_apply, ih]
  have hiter_cancel (a : ℕ) (v : V N) : step.symm^[a] (step^[a] v) = v := by simpa using hiter_sub a 0 v
  have hconj_symm (k : ℕ) (v : V N) : p0 (step^[k] v) = step.symm^[k] (p0 v) := by
    have h := congrArg p0 (hconj k (p0 v)); simpa [p0, (M 0).invol] using h
  let v₀ : V N := ⟨0, by omega⟩
  have hiter_diff {a b : ℕ} (hab : step^[a] v₀ = step^[b] v₀) (hlt : a < b) : step^[b - a] v₀ = v₀ := by
    have h1 := congrArg (step.symm^[a]) hab.symm
    rwa [show b = a + (b - a) by omega, hiter_sub, hiter_cancel] at h1
  have hex_per : ∃ k : ℕ, 0 < k ∧ step^[k] v₀ = v₀ := by
    have hnotinj : ¬ Injective (fun k : Fin (N + 1) ↦ step^[k.val] v₀) := fun hinj ↦ by
      have := Fintype.card_le_of_injective _ hinj; simp only [Fintype.card_fin] at this; omega
    obtain ⟨i, j, hij, hne⟩ := not_injective_iff.mp hnotinj
    rcases lt_or_gt_of_ne (Fin.val_ne_of_ne hne) with hlt | hlt
    · exact ⟨j.val - i.val, by omega, hiter_diff hij hlt⟩
    · exact ⟨i.val - j.val, by omega, hiter_diff hij.symm hlt⟩
  let m : ℕ := Nat.find hex_per
  have hm_pos : 0 < m := (Nat.find_spec hex_per).1
  have hm_per : step^[m] v₀ = v₀ := (Nat.find_spec hex_per).2
  have hm_min : ∀ k, 0 < k → k < m → step^[k] v₀ ≠ v₀ := fun k hk1 hk2 h ↦ Nat.find_min hex_per hk2 ⟨hk1, h⟩
  have hstep_mod (k : ℕ) : step^[k] v₀ = step^[k % m] v₀ := by
    have hmul (q : ℕ) : step^[q * m] v₀ = v₀ := by
      induction q with | zero => simp | succ q ih => rw [Nat.succ_mul, iterate_add_apply, hm_per, ih]
    conv_lhs => rw [← Nat.div_add_mod k m, add_comm, iterate_add_apply, mul_comm]
    rw [hmul (k / m)]
  have horbit_inj : Injective (fun k : Fin m ↦ step^[k.val] v₀) := fun a b hab ↦ by
    by_contra hne
    rcases lt_or_gt_of_ne (Fin.val_ne_of_ne hne) with hlt | hlt
    · exact hm_min (b.val - a.val) (by omega) (by omega) (hiter_diff hab hlt)
    · exact hm_min (a.val - b.val) (by omega) (by omega) (hiter_diff hab.symm hlt)
  have horbit_disj (a b : ℕ) : p0 (step^[a] v₀) ≠ step^[b] v₀ := fun h ↦ by
    have h0 : p0 v₀ = step^[a + b] v₀ := by have h1 := congrArg (step^[a]) h; rwa [hconj, hiter_cancel, ← iterate_add_apply] at h1
    rcases Nat.even_or_odd (a + b) with ⟨s, hs⟩ | ⟨s, hs⟩
    · exact (M 0).ne_self (step^[s] v₀) (by change p0 _ = _; rw [hconj_symm, h0, hs, hiter_sub])
    · exact (M 1).ne_self (p0 (step^[s] v₀)) (by
        change step (step^[s] v₀) = _; rw [← iterate_succ_apply' step s v₀, hconj_symm, h0, show a + b = s + (s + 1) by omega, hiter_sub])
  have hp1_step (k : ℕ) : p1 (step^[k] v₀) = p0 (step^[(k + m - 1) % m] v₀) := by
    rw [show p1 (step^[k] v₀) = p0 (step.symm (step^[k] v₀)) by simp [step, p0, (M 0).invol], ← hstep_mod]
    have h3 : step (step^[k + m - 1] v₀) = step^[k] v₀ := by
      rw [← iterate_succ_apply' step (k + m - 1) v₀, show (k + m - 1).succ = k + m by omega, iterate_add_apply, hm_per]
    rw [← h3, step.symm_apply_apply]
  have hp1_p0 (k : ℕ) : p1 (p0 (step^[k] v₀)) = step^[(k + 1) % m] v₀ := by
    rw [← hstep_mod]; exact (iterate_succ_apply' step k v₀).symm
  let O : Finset (V N) := univ.image (fun k : Fin m ↦ step^[k.val] v₀)
  let O' : Finset (V N) := univ.image (fun k : Fin m ↦ p0 (step^[k.val] v₀))
  let C : Finset (V N) := O ∪ O'
  have hC_M0 : ∀ v ∈ C, p0 v ∈ C := fun v hv ↦ by
    rcases mem_union.mp hv with h | h <;> obtain ⟨k, _, rfl⟩ := mem_image.mp h
    · exact mem_union_right O (mem_image.mpr ⟨k, mem_univ k, rfl⟩)
    · rw [show p0 (p0 _) = _ from (M 0).invol _]; exact mem_union_left O' (mem_image.mpr ⟨k, mem_univ k, rfl⟩)
  have hC_M1 : ∀ v ∈ C, p1 v ∈ C := fun v hv ↦ by
    rcases mem_union.mp hv with h | h <;> obtain ⟨k, _, rfl⟩ := mem_image.mp h
    · rw [hp1_step]; exact mem_union_right O (mem_image.mpr ⟨⟨(k.val + m - 1) % m, Nat.mod_lt _ hm_pos⟩, mem_univ _, rfl⟩)
    · rw [hp1_p0]; exact mem_union_left O' (mem_image.mpr ⟨⟨(k.val + 1) % m, Nat.mod_lt _ hm_pos⟩, mem_univ _, rfl⟩)
  have hC_univ : C = univ := by
    by_contra hne
    exact hno_split 0 1 (by decide) C ⟨v₀, mem_union_left O' (mem_image.mpr ⟨⟨0, hm_pos⟩, mem_univ _, rfl⟩)⟩ hne hC_M0
      fun x hx hmem ↦ hx (by simpa [p1, (M 1).invol x] using hC_M1 (p1 x) hmem)
  have hO_disj : Disjoint O O' := disjoint_left.mpr fun x h1 h2 ↦ by
    obtain ⟨a, _, rfl⟩ := mem_image.mp h1; obtain ⟨b, _, hb⟩ := mem_image.mp h2; exact horbit_disj b.val a.val hb
  have hN_eq : N = 2 * m := by
    have hcardC : C.card = N := by rw [hC_univ, card_univ, Fintype.card_fin]
    have hcardO : O.card = m := by rw [card_image_of_injective _ horbit_inj, card_univ, Fintype.card_fin]
    have hcardO' : O'.card = m := by
      rw [card_image_of_injective _ (fun a b hab ↦ horbit_inj (by have := congrArg p0 hab; simpa [p0, (M 0).invol] using this)),
        card_univ, Fintype.card_fin]
    rw [card_union_of_disjoint hO_disj, hcardO, hcardO'] at hcardC; omega
  let cycFun : Fin N → V N := fun i ↦ if i.val % 2 = 0 then step^[i.val / 2] v₀ else p0 (step^[i.val / 2] v₀)
  have hcyc_ev (j : Fin N) (hj : j.val % 2 = 0) : cycFun j = step^[j.val / 2] v₀ := if_pos hj
  have hcyc_od (j : Fin N) (hj : j.val % 2 ≠ 0) : cycFun j = p0 (step^[j.val / 2] v₀) := if_neg hj
  have hcyc_inj : Injective cycFun := fun a b hab ↦ by
    have ha_lt := a.isLt; have hb_lt := b.isLt; dsimp only [cycFun] at hab
    split_ifs at hab with ha hb hb
    · have h1 := @horbit_inj ⟨a.val / 2, by omega⟩ ⟨b.val / 2, by omega⟩ hab
      exact Fin.ext (by have := congrArg Fin.val h1; dsimp at this; omega)
    · exact absurd hab.symm (horbit_disj _ _)
    · exact absurd hab (horbit_disj _ _)
    · have h1 := @horbit_inj ⟨a.val / 2, by omega⟩ ⟨b.val / 2, by omega⟩ (by have := congrArg p0 hab; simpa [p0, (M 0).invol] using this)
      exact Fin.ext (by have := congrArg Fin.val h1; dsimp at this; omega)
  let e : Fin N ≃ V N := Equiv.ofBijective cycFun ((Fintype.bijective_iff_injective_and_card _).mpr ⟨hcyc_inj, by simp⟩)
  let shift (a : Fin N) (k : ℕ) : Fin N := ⟨(a.val + k) % N, Nat.mod_lt _ (by omega)⟩
  let m0 (i : Fin N) : Fin N := if i.val % 2 = 0 then shift i 1 else shift i (N - 1)
  let m1 (i : Fin N) : Fin N := if i.val % 2 = 0 then shift i (N - 1) else shift i 1
  have he_M0 (i : Fin N) : p0 (e i) = e (m0 i) := by
    have hi_lt := i.isLt; change p0 (cycFun i) = cycFun (m0 i)
    by_cases hi : i.val % 2 = 0
    · have hm0v : (m0 i).val = i.val + 1 := by simp only [m0, if_pos hi, shift, Nat.mod_eq_of_lt (by omega : i.val + 1 < N)]
      rw [hcyc_ev i hi, hcyc_od (m0 i) (by omega), hm0v, show (i.val + 1) / 2 = i.val / 2 by omega]
    · have hm0v : (m0 i).val = i.val - 1 := by
        simp only [m0, if_neg hi, shift]
        rw [show i.val + (N - 1) = (i.val - 1) + N by omega, Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)]
      rw [hcyc_od i hi, hcyc_ev (m0 i) (by omega), hm0v, show (i.val - 1) / 2 = i.val / 2 by omega, show p0 (p0 _) = _ from (M 0).invol _]
  have he_M1 (i : Fin N) : p1 (e i) = e (m1 i) := by
    have hi_lt := i.isLt; change p1 (cycFun i) = cycFun (m1 i)
    by_cases hi : i.val % 2 = 0
    · have hm1v : (m1 i).val = if i.val = 0 then N - 1 else i.val - 1 := by
        simp only [m1, if_pos hi, shift]; split_ifs with h0
        · rw [h0, zero_add, Nat.mod_eq_of_lt (by omega)]
        · rw [show i.val + (N - 1) = (i.val - 1) + N by omega, Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)]
      have hdiv : (m1 i).val / 2 = (i.val / 2 + m - 1) % m := by
        rw [hm1v]; split_ifs with h0
        · rw [h0, Nat.zero_div, zero_add, Nat.mod_eq_of_lt (by omega)]; omega
        · rw [show i.val / 2 + m - 1 = (i.val / 2 - 1) + m by omega, Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)]; omega
      rw [hcyc_ev i hi, hcyc_od (m1 i) (by rw [hm1v]; split_ifs <;> omega), hdiv, hp1_step]
    · have hm1v : (m1 i).val = if i.val + 1 = N then 0 else i.val + 1 := by
        simp only [m1, if_neg hi, shift]; split_ifs with hlast
        · rw [hlast, Nat.mod_self]
        · rw [Nat.mod_eq_of_lt (by omega)]
      have hdiv : (m1 i).val / 2 = (i.val / 2 + 1) % m := by
        rw [hm1v]; split_ifs with hlast
        · rw [Nat.zero_div, show i.val / 2 + 1 = m by omega, Nat.mod_self]
        · rw [Nat.mod_eq_of_lt (by omega)]; omega
      rw [hcyc_od i hi, hcyc_ev (m1 i) (by rw [hm1v]; split_ifs <;> omega), hdiv, hp1_p0]
  -- Step 4c: Transport M 2 to π on Fin N and run the arc-coloring contradiction
  let π : Fin N → Fin N := fun i ↦ e.symm ((M 2).partner (e i))
  have hπ_inv (i : Fin N) : π (π i) = i := by simp [π, (M 2).invol]
  have hπ_nf (i : Fin N) : π i ≠ i := fun h ↦ (M 2).ne_self (e i) (by have := congrArg e h; simpa [π] using this)
  have hπ_ne0 (i : Fin N) : π i ≠ m0 i := fun h ↦ hdisj 0 2 (by decide) (e i) (by have := congrArg e h; rw [show (M 0).partner (e i) = e (m0 i) from he_M0 i]; simpa [π] using this.symm)
  have hπ_ne1 (i : Fin N) : π i ≠ m1 i := fun h ↦ hdisj 1 2 (by decide) (e i) (by have := congrArg e h; rw [show (M 1).partner (e i) = e (m1 i) from he_M1 i]; simpa [π] using this.symm)
  let dist (a b : Fin N) : ℕ := (b.val + N - a.val) % N
  have hdist_lt (a b : Fin N) : dist a b < N := Nat.mod_lt _ (by omega)
  have hmod_add (x y : ℕ) : (x % N + y) % N = (x + y) % N := by rw [Nat.add_mod, Nat.mod_mod, ← Nat.add_mod]
  have hmod_sub (x : ℕ) (h1 : N ≤ x) (h2 : x < 2 * N) : x % N = x - N := by
    conv_lhs => rw [show x = (x - N) + N by omega]
    rw [Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)]
  have hdist_par (a b : Fin N) : dist a b % 2 = (a.val + b.val) % 2 := by
    have := a.isLt; have := b.isLt; dsimp only [dist]; rw [Nat.mod_mod_of_dvd _ ⟨m, hN_eq⟩]; omega
  have hdist_shift (a x : Fin N) (k : ℕ) (hk : k < N) : dist (shift a k) x = (dist a x + N - k) % N := by
    have := a.isLt; have := x.isLt; dsimp only [dist, shift]
    rw [show (x.val + N - a.val) % N + N - k = (x.val + N - a.val) % N + (N - k) by omega, hmod_add]
    by_cases h1 : a.val + k < N
    · rw [Nat.mod_eq_of_lt h1, ← Nat.add_mod_right (x.val + N - (a.val + k)) N]; congr 1; omega
    · rw [hmod_sub (a.val + k) (by omega) (by omega)]; congr 1; omega
  have hdist_shift_r (a x : Fin N) (k : ℕ) (hk : k < N) : dist a (shift x k) = (dist a x + k) % N := by
    have := a.isLt; have := x.isLt; dsimp only [dist, shift]; rw [hmod_add]
    by_cases hx : x.val + k < N
    · rw [Nat.mod_eq_of_lt hx]; congr 1; omega
    · rw [hmod_sub (x.val + k) (by omega) (by omega), ← Nat.add_mod_right (x.val + k - N + N - a.val) N]; congr 1; omega
  have hdist_eq (u : Fin N) (k : ℕ) (hk : k < N) (x : Fin N) : dist u x = k ↔ x = shift u k := by
    have := u.isLt; have := x.isLt; refine ⟨fun h ↦ Fin.ext ?_, fun h ↦ ?_⟩
    · dsimp only [dist, shift] at h ⊢
      by_cases hle : u.val ≤ x.val
      · rw [show x.val + N - u.val = (x.val - u.val) + N by omega, Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)] at h
        rw [show u.val + k = x.val by omega, Nat.mod_eq_of_lt x.isLt]
      · rw [Nat.mod_eq_of_lt (by omega)] at h
        rw [show u.val + k = x.val + N by omega, Nat.add_mod_right, Nat.mod_eq_of_lt x.isLt]
    · subst h; dsimp only [dist, shift]
      by_cases hlt : u.val + k < N
      · rw [Nat.mod_eq_of_lt hlt, show u.val + k + N - u.val = k + N by omega, Nat.add_mod_right, Nat.mod_eq_of_lt hk]
      · rw [hmod_sub (u.val + k) (by omega) (by omega), show u.val + k - N + N - u.val = k by omega, Nat.mod_eq_of_lt hk]
  have hdist_u0 (u x : Fin N) : dist u x = 0 ↔ x = u := by
    rw [hdist_eq u 0 (by omega), show shift u 0 = u from Fin.ext (by simp [shift, Nat.mod_eq_of_lt u.isLt])]
  have hdist_π (i : Fin N) : 2 ≤ dist i (π i) ∧ dist i (π i) ≤ N - 2 := by
    have hlt := hdist_lt i (π i)
    have h0 : dist i (π i) ≠ 0 := fun h ↦ hπ_nf i ((hdist_u0 i (π i)).mp h)
    have h1 : dist i (π i) ≠ 1 := fun h ↦ by
      have heq := (hdist_eq i 1 (by omega) (π i)).mp h
      by_cases hp : i.val % 2 = 0
      · exact hπ_ne0 i (by rw [heq]; simp [m0, hp])
      · exact hπ_ne1 i (by rw [heq]; simp [m1, hp])
    have hN1 : dist i (π i) ≠ N - 1 := fun h ↦ by
      have heq := (hdist_eq i (N - 1) (by omega) (π i)).mp h
      by_cases hp : i.val % 2 = 0
      · exact hπ_ne1 i (by rw [heq]; simp [m1, hp])
      · exact hπ_ne0 i (by rw [heq]; simp [m0, hp])
    omega
  let arcCol (a : Fin N) : Fin 3 := if a.val % 2 = 0 then 0 else 1
  let mStep (c : Fin 3) (x : Fin N) : Fin N := if c = 0 then m0 x else if c = 1 then m1 x else π x
  have harc_closed (a : Fin N) (L : ℕ) (hLeven : L % 2 = 0) (hLN : L ≤ N) (x : Fin N) (hx : dist a x < L) :
      dist a (mStep (arcCol a) x) < L := by
    have hpar := hdist_par a x
    have hstep_eq : mStep (arcCol a) x = if dist a x % 2 = 0 then shift x 1 else shift x (N - 1) := by
      dsimp only [mStep, arcCol, m0, m1]
      by_cases ha : a.val % 2 = 0 <;> by_cases hx0 : x.val % 2 = 0 <;> simp [ha, hx0, show dist a x % 2 = (a.val + x.val) % 2 from hpar] <;> omega
    rw [hstep_eq]; split_ifs with h0
    · rw [hdist_shift_r a x 1 (by omega), Nat.mod_eq_of_lt (by omega)]; omega
    · rw [hdist_shift_r a x (N - 1) (by omega), show dist a x + (N - 1) = (dist a x - 1) + N by omega,
        Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)]; omega
  have hcl_arc (u : Fin N) (k len : ℕ) (hk : k < N) (he : len % 2 = 0) (hle : k + len ≤ N)
      (x : Fin N) (hx1 : k ≤ dist u x) (hx2 : dist u x < k + len) :
      k ≤ dist u (mStep (arcCol (shift u k)) x) ∧ dist u (mStep (arcCol (shift u k)) x) < k + len := by
    have hdax : dist (shift u k) x < len := by
      rw [hdist_shift u x k hk, show dist u x + N - k = (dist u x - k) + N by omega, Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)]; omega
    set y := mStep (arcCol (shift u k)) x
    have hdy := harc_closed (shift u k) len he (by omega) x hdax
    rw [hdist_shift u y k hk] at hdy; have hlt_y := hdist_lt u y
    by_cases hge : k ≤ dist u y
    · rw [show dist u y + N - k = (dist u y - k) + N by omega, Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)] at hdy; omega
    · rw [Nat.mod_eq_of_lt (by omega)] at hdy; omega
  have hcontra_fin (f : Fin N → Fin 3) (hf_cl : ∀ i, f (mStep (f i) i) = f i)
      (i₁ i₂ : Fin N) (hne : f i₁ ≠ f i₂) : False := by
    let ι : V N → Fin 3 := fun v ↦ f (e.symm v)
    have hcl : ∀ v, ι ((M (ι v)).partner v) = ι v := fun v ↦ by
      set i := e.symm v; rw [(e.apply_symm_apply v).symm]; dsimp only [ι]; rw [e.symm_apply_apply]
      have hfi := hf_cl i; have hlt3 := (f i).isLt
      rcases (by omega : (f i).val = 0 ∨ (f i).val = 1 ∨ (f i).val = 2) with h | h | h
      · have hc : f i = 0 := Fin.ext h; rw [hc] at hfi ⊢; simp only [mStep, ↓reduceIte] at hfi; rw [show (M 0).partner (e i) = e (m0 i) from he_M0 i, e.symm_apply_apply]; exact hfi
      · have hc : f i = 1 := Fin.ext h; rw [hc] at hfi ⊢; simp only [mStep, Fin.reduceEq, ↓reduceIte] at hfi; rw [show (M 1).partner (e i) = e (m1 i) from he_M1 i, e.symm_apply_apply]; exact hfi
      · have hc : f i = 2 := Fin.ext h; rw [hc] at hfi ⊢; simp only [mStep, Fin.reduceEq, ↓reduceIte] at hfi; exact hfi
    have hall := hconst ι hcl (e i₁) (e i₂); simp only [ι, e.symm_apply_apply] at hall; exact hne hall
  -- Case split on whether π has any parity-changing edge
  by_cases hodd_chord : ∃ u : Fin N, u.val % 2 ≠ (π u).val % 2
  · obtain ⟨u, hu_par⟩ := hodd_chord
    let v := π u; let L := dist u v
    have hL1 : 2 ≤ L := (hdist_π u).1; have hL2 : L ≤ N - 2 := (hdist_π u).2
    have hL_odd : L % 2 = 1 := by have := hdist_par u v; omega
    have hv_eq : v = shift u L := (hdist_eq u L (by omega) v).mp rfl
    let c₁ := arcCol (shift u 1); let c₂ := arcCol (shift u (L + 1))
    let f : Fin N → Fin 3 := fun x ↦ if dist u x = 0 ∨ dist u x = L then 2 else if dist u x < L then c₁ else c₂
    have hcl : ∀ x, f (mStep (f x) x) = f x := fun x ↦ by
      have hxlt := hdist_lt u x
      by_cases h0L : dist u x = 0 ∨ dist u x = L
      · rw [show f x = 2 by simp [f, h0L]]; simp only [mStep, Fin.reduceEq, ↓reduceIte]
        rcases h0L with h0 | hL
        · rw [(hdist_u0 u x).mp h0]; simp [f, L, v]
        · rw [((hdist_eq u L (by omega) x).mp hL).trans hv_eq.symm]; simp [f, v, hπ_inv, (hdist_u0 u u).mpr rfl]
      · by_cases hlt : dist u x < L
        · rw [show f x = c₁ by simp [f, h0L, hlt]]
          have hst := hcl_arc u 1 (L - 1) (by omega) (by omega) (by omega) x (by omega) (by omega)
          dsimp only [f]; set d := dist u (mStep c₁ x); rw [if_neg (by omega), if_pos (by omega)]
        · rw [show f x = c₂ by simp [f, h0L, hlt]]
          have hst := hcl_arc u (L + 1) (N - L - 1) (by omega) (by omega) (by omega) x (by omega) (by omega)
          dsimp only [f]; set d := dist u (mStep c₂ x); rw [if_neg (by omega), if_neg (by omega)]
    have hne : f u ≠ f (shift u 1) := by
      simp only [f, (hdist_u0 u u).mpr rfl, (hdist_eq u 1 (by omega) (shift u 1)).mpr rfl, true_or, ↓reduceIte,
        show ¬ (1 = 0 ∨ 1 = L) by omega, show 1 < L by omega]
      dsimp only [c₁, arcCol]; split_ifs <;> decide
    exact hcontra_fin f hcl u (shift u 1) hne
  · push Not at hodd_chord
    obtain ⟨u, _, hu_min⟩ := exists_min_image univ (fun x : Fin N ↦ dist x (π x)) ⟨⟨0, by omega⟩, mem_univ _⟩
    let v := π u; let L := dist u v; let w := shift u 1; let w' := π w; let K := dist u w'
    have hL1 : 2 ≤ L := (hdist_π u).1; have hL2 : L ≤ N - 2 := (hdist_π u).2
    have hL_even : L % 2 = 0 := by have := hdist_par u v; have := hodd_chord u; omega
    have hK_lt : K < N := hdist_lt u w'
    have hK_odd : K % 2 = 1 := by
      have := u.isLt; have := hdist_par u w'; have := hodd_chord w
      have hw_par : w.val % 2 ≠ u.val % 2 := by
        dsimp only [w, shift]; by_cases h1 : u.val + 1 < N
        · rw [Nat.mod_eq_of_lt h1]; omega
        · rw [show u.val + 1 = N by omega, Nat.mod_self]; omega
      omega
    have hL_lt_K : L < K := by
      by_contra hle; push Not at hle
      have hK_ne1 : K ≠ 1 := fun h ↦ hπ_nf w ((hdist_eq u 1 (by omega) w').mp h)
      have hdw : dist w w' = K - 1 := by
        rw [show w = shift u 1 from rfl, hdist_shift u w' 1 (by omega),
          show K + N - 1 = (K - 1) + N by omega, Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)]
      have hmin : L ≤ dist w w' := hu_min w (mem_univ w); omega
    have hv_eq : v = shift u L := (hdist_eq u L (by omega) v).mp rfl
    have hw'_eq : w' = shift u K := (hdist_eq u K hK_lt w').mp rfl
    let c₁ := arcCol (shift u 2); let c₂ := arcCol (shift u (L + 1)); let c₃ := arcCol (shift u (K + 1))
    let f : Fin N → Fin 3 := fun x ↦
      if dist u x = 0 ∨ dist u x = 1 ∨ dist u x = L ∨ dist u x = K then 2
      else if dist u x < L then c₁ else if dist u x < K then c₂ else c₃
    have hcl : ∀ x, f (mStep (f x) x) = f x := fun x ↦ by
      have hxlt := hdist_lt u x
      by_cases hx4 : dist u x = 0 ∨ dist u x = 1 ∨ dist u x = L ∨ dist u x = K
      · rw [show f x = 2 by simp [f, hx4]]; simp only [mStep, Fin.reduceEq, ↓reduceIte]
        rcases hx4 with h0 | h1 | hL | hK
        · rw [(hdist_u0 u x).mp h0]; simp [f, L, v]
        · rw [(hdist_eq u 1 (by omega) x).mp h1]; simp [f, K, w, w']
        · rw [((hdist_eq u L (by omega) x).mp hL).trans hv_eq.symm]; simp [f, v, hπ_inv, (hdist_u0 u u).mpr rfl]
        · rw [((hdist_eq u K hK_lt x).mp hK).trans hw'_eq.symm]
          simp [f, w', hπ_inv, show dist u w = 1 from (hdist_eq u 1 (by omega) w).mpr rfl]
      · by_cases hltL : dist u x < L
        · rw [show f x = c₁ by simp [f, hx4, hltL]]
          have hst := hcl_arc u 2 (L - 2) (by omega) (by omega) (by omega) x (by omega) (by omega)
          dsimp only [f]; set d := dist u (mStep c₁ x); rw [if_neg (by omega), if_pos (by omega)]
        · by_cases hltK : dist u x < K
          · rw [show f x = c₂ by simp [f, hx4, hltL, hltK]]
            have hst := hcl_arc u (L + 1) (K - L - 1) (by omega) (by omega) (by omega) x (by omega) (by omega)
            dsimp only [f]; set d := dist u (mStep c₂ x); rw [if_neg (by omega), if_neg (by omega), if_pos (by omega)]
          · rw [show f x = c₃ by simp [f, hx4, hltL, hltK]]
            have hst := hcl_arc u (K + 1) (N - K - 1) (by omega) (by omega) (by omega) x (by omega) (by omega)
            dsimp only [f]; set d := dist u (mStep c₃ x); rw [if_neg (by omega), if_neg (by omega), if_neg (by omega)]
    have hcard4 : ({0, 1, L, K} : Finset ℕ).card < (range N).card := by
      have : ({0, 1, L, K} : Finset ℕ).card ≤ 4 := le_trans (card_insert_le ..) (Nat.succ_le_succ (le_trans (card_insert_le ..) (Nat.succ_le_succ card_le_two)))
      rw [card_range]; omega
    obtain ⟨k, hk1, hk2⟩ := exists_mem_notMem_of_card_lt_card hcard4
    have hz : ¬ (dist u (shift u k) = 0 ∨ dist u (shift u k) = 1 ∨ dist u (shift u k) = L ∨ dist u (shift u k) = K) := by
      rw [(hdist_eq u k (mem_range.mp hk1) (shift u k)).mpr rfl]; simpa [not_or] using hk2
    have hne : f u ≠ f (shift u k) := by
      rw [show f u = 2 by simp [f, (hdist_u0 u u).mpr rfl]]
      exact Ne.symm (by simp only [f, if_neg hz]; split_ifs <;> dsimp only [c₁, c₂, c₃, arcCol] <;> split_ifs <;> decide)
    exact hcontra_fin f hcl u (shift u k) hne

theorem not_eqSystemN_three {N : ℕ} (hN : 6 ≤ N) (heven : Even N) (W : WeightsN N 3 ℂ)
    (hW : EqSystemN N 3 W) : False := by
  classical
  have huniq := matching_support_unique hN heven W hW
  let partnerFn (b : Fin 3) (v : V N) : V N := Classical.choose (huniq b v)
  have hnz (b : Fin 3) (v : V N) : edgeMatrix W (v, b) (partnerFn b v, b) ≠ 0 :=
    (Classical.choose_spec (huniq b v)).1
  have hdet (b : Fin 3) {u v : V N} (h : edgeMatrix W (u, b) (v, b) ≠ 0) : v = partnerFn b u :=
    (Classical.choose_spec (huniq b u)).2 v h
  let M : Fin 3 → Matching (V N) := fun b ↦
    { partner := partnerFn b
      invol := fun v ↦ (hdet b (by rw [edgeMatrix_symm]; exact hnz b v)).symm
      ne_self := fun v h ↦ hnz b v (by rw [h]; exact edgeMatrix_same W v b b) }
  refine three_matchings_closed_nonconstant hN heven M fun ι hcl ↦ ?_
  let Mι : Matching (V N) :=
    { partner := fun v ↦ (M (ι v)).partner v
      invol := fun v ↦ by rw [hcl v]; exact (M (ι v)).invol v
      ne_self := fun v ↦ (M (ι v)).ne_self v }
  have hpm : pmSumN N 3 W ι ≠ 0 := by
    rw [pmSumN_eq_haf]; dsimp only [haf]
    rw [sum_eq_single Mι]
    · dsimp only [matchWeight]
      rw [Finset.prod_ne_zero_iff]
      intro e he
      obtain ⟨u, _, rfl⟩ := mem_image.mp he
      rw [Sym2.lift_mk]; dsimp only
      have hιv : ι (Mι.partner u) = ι u := hcl u
      rw [hιv]
      exact hnz (ι u) u
    · intro M' _ hne
      have hdiff : ∃ u : V N, M'.partner u ≠ Mι.partner u := by
        by_contra h; push Not at h; exact hne (Matching.ext (funext h))
      obtain ⟨u, hu⟩ := hdiff
      let v := M'.partner u
      have he : s(u, v) ∈ M'.edges := M'.mem_edges_self u
      dsimp only [matchWeight]
      refine prod_eq_zero he ?_
      rw [Sym2.lift_mk]; dsimp only
      by_cases hι : ι u = ι v
      · rw [← hι]; by_contra h0; exact hu (hdet (ι u) h0)
      · exact edgeMatrix_diag hN heven W hW u v (ι u) (ι v) hι
    · simp
  have hWι := hW ι
  by_contra hnot
  rw [if_neg hnot] at hWι
  exact hpm hWι

end Step4Combinatorial

/- Final Exported Theorems -/

theorem eqSystem_no_solution_ge6_ge3 :
    ∀ N D : ℕ, N ≥ 6 → Even N → D ≥ 3 →
      ¬ ∃ W : WeightsN N D ℂ, EqSystemN N D W := by
  intro N D hN heven hD ⟨W, hW⟩
  let emb : Fin 3 → Fin D := Fin.castLE hD
  let W3 : WeightsN N 3 ℂ := fun e ↦ W ⟨e.u, e.v, emb e.i, emb e.j⟩
  have hW3 : EqSystemN N 3 W3 := fun ι ↦ by
    have hpm : pmSumN N 3 W3 ι =
        pmSumN N D W (emb ∘ ι) := by
      rw [pmSumN_eq_haf, pmSumN_eq_haf]
      congr 1
    have hall : allEqual (emb ∘ ι) ↔ allEqual ι := by
      rw [allEqual_iff_const (by omega), allEqual_iff_const (by omega)]
      refine ⟨fun ⟨c, hc⟩ ↦ ⟨ι ⟨0, by omega⟩, fun v ↦ Fin.castLE_injective hD ((hc v).trans (hc ⟨0, by omega⟩).symm)⟩,
        fun ⟨c, hc⟩ ↦ ⟨emb c, fun v ↦ congrArg emb (hc v)⟩⟩
    rw [hpm, hW (emb ∘ ι), if_congr hall rfl rfl]
  exact not_eqSystemN_three hN heven W3 hW3

theorem eqSystem_no_solution_ge6_ge3_real :
    ∀ N D : ℕ, N ≥ 6 → Even N → D ≥ 3 →
      ¬ ∃ W : WeightsN N D ℝ, EqSystemN N D W := by
  intro N D hN heven hD ⟨W, hW⟩
  let Wℂ : WeightsN N D ℂ := fun e ↦ (W e : ℂ)
  have hWℂ : EqSystemN N D Wℂ := fun ι ↦ by
    have hpm : pmSumN N D Wℂ ι =
        ((pmSumN N D W ι : ℝ) : ℂ) := by
      rw [pmSumN_eq_haf (R := ℂ) Wℂ ι, pmSumN_eq_haf (R := ℝ) W ι,
        ← Complex.ofRealHom_eq_coe, map_haf]
      congr 1; funext u v
      simp only [edgeMatrix, Wℂ, Complex.ofRealHom_eq_coe]
      split_ifs <;> simp
    rw [hpm, hW ι]
    split_ifs <;> simp
  exact eqSystem_no_solution_ge6_ge3 N D hN heven hD ⟨Wℂ, hWℂ⟩

end OMA_MQG

theorem OMA.solution : type_of% @MonochromaticQuantumGraph.eqSystem6_no_solution_ge3_real :=
  fun D hD => OMA_MQG.eqSystem_no_solution_ge6_ge3_real 6 D (by decide) (by decide) hD
