import OMAStatements.S_mo_454394
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Algebra.BigOperators.Group.Finset.Sigma
import Mathlib.Tactic.Group
import Mathlib.Tactic.Ring

/-!
# Proof of MO 454394: Combinatorial Algebraic Topology of Coset Complexes

We prove all four parts of `OMA.S_mo_454394.main` purely combinatorially:
1. `boundary1 (boundary2 τ) = 0` via double-sum exchange and parity in `ZMod 2`.
2. Tits' Lemma / Abels-Holz Theorem: `CombSimplyConnected G K ↔ IsAmalgamUniversal G K`
   using the combinatorial universal cover group `CoverG G K` (reverse direction)
   and edge-cocycle homotopy invariance (forward direction).
3. Purely combinatorial Hurewicz theorem: Eulerian cycle decomposition of any
   `F_2` 1-cycle into simple closed walks, combined with combinatorial null-homotopy.
4. Explicit cone contraction proving `H_1(Δ^n; F_2) = 0` for every standard simplex.
-/

universe u

namespace OMA.S_mo_454394.Proof

open OMA.S_mo_454394

-- ============================================================================
-- Section 0: ZMod 2 arithmetic helpers
-- ============================================================================

private lemma zmod2_add_self (x : ZMod 2) : x + x = 0 := by
  match x with
  | ⟨0, _⟩ => rfl
  | ⟨1, _⟩ => rfl

private lemma zmod2_eq_one_of_ne_zero {x : ZMod 2} (hx : x ≠ 0) : x = 1 := by
  match x with
  | ⟨0, _⟩ => exact absurd rfl hx
  | ⟨1, _⟩ => rfl

private lemma zmod2_add_cancel_left (x y : ZMod 2) : x + (x + y) = y := by
  rw [← add_assoc, zmod2_add_self, zero_add]

private lemma zmod2_add_eq_zero_iff (x y : ZMod 2) : x + y = 0 ↔ x = y := by
  constructor
  · intro h
    have := congrArg (x + ·) h
    simpa [zmod2_add_cancel_left] using this.symm
  · intro h; subst h; exact zmod2_add_self x

-- ============================================================================
-- Section 1: ∂₁ ∘ ∂₂ = 0 on the Coset Complex
-- ============================================================================

private lemma boundary1_add {G : Type u} [Group G] {r : ℕ} {K : Fin r → Subgroup G}
    [Fintype (CosetEdge G K)] [DecidableEq (CosetVertex G K)]
    (f₁ f₂ : CosetEdge G K → ZMod 2) :
    boundary1 (fun e => f₁ e + f₂ e) = fun v => boundary1 f₁ v + boundary1 f₂ v := by
  funext v
  simp only [boundary1, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl (fun e _ => ?_)
  split_ifs <;> simp

private lemma boundary2_add {G : Type u} [Group G] {r : ℕ} {K : Fin r → Subgroup G}
    [Fintype (CosetTriangle G K)] [DecidableEq (CosetVertex G K)]
    (τ₁ τ₂ : CosetTriangle G K → ZMod 2) :
    boundary2 (fun t => τ₁ t + τ₂ t) = fun e => boundary2 τ₁ e + boundary2 τ₂ e := by
  funext e
  simp only [boundary2, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl (fun t _ => ?_)
  split_ifs <;> simp

private lemma boundary2_zero {G : Type u} [Group G] {r : ℕ} {K : Fin r → Subgroup G}
    [Fintype (CosetTriangle G K)] [DecidableEq (CosetVertex G K)] :
    boundary2 (0 : CosetTriangle G K → ZMod 2) = 0 := by
  funext e
  simp [boundary2]

private lemma sum_pair_eq {α : Type*} [Fintype α] [DecidableEq α]
    (a b : α) (hab : a ≠ b) (c : ZMod 2) :
    (∑ x : α, if x = a ∨ x = b then c else 0) = 0 := by
  have h : ∀ x : α, (if x = a ∨ x = b then c else 0) =
      (if x = a then c else 0) + (if x = b then c else 0) := by
    intro x
    by_cases hxa : x = a
    · subst hxa; simp [hab]
    · by_cases hxb : x = b
      · subst hxb; simp [hxa]
      · simp [hxa, hxb]
  simp_rw [h]
  rw [Finset.sum_add_distrib]
  rw [Finset.sum_eq_single a (fun x _ hxa => by simp [hxa]) (fun ha => absurd (Finset.mem_univ a) ha)]
  rw [Finset.sum_eq_single b (fun x _ hxb => by simp [hxb]) (fun hb => absurd (Finset.mem_univ b) hb)]
  simp [zmod2_add_self]

private lemma boundary1_boundary2 {G : Type u} [Group G] {r : ℕ} {K : Fin r → Subgroup G}
    [Fintype (CosetEdge G K)] [Fintype (CosetTriangle G K)]
    [DecidableEq (CosetVertex G K)] (τ : CosetTriangle G K → ZMod 2) :
    boundary1 (boundary2 τ) = 0 := by
  classical
  funext v
  simp only [boundary1, boundary2, Pi.zero_apply]
  have h1 : ∀ e : CosetEdge G K,
      (if e.1.1 = v ∨ e.1.2 = v then
        ∑ t : CosetTriangle G K,
          if (e.1.1 = t.1.1 ∧ e.1.2 = t.1.2.1) ∨
             (e.1.1 = t.1.1 ∧ e.1.2 = t.1.2.2) ∨
             (e.1.1 = t.1.2.1 ∧ e.1.2 = t.1.2.2)
          then τ t else 0
      else 0) =
      ∑ t : CosetTriangle G K,
        if (e.1.1 = v ∨ e.1.2 = v) ∧
           ((e.1.1 = t.1.1 ∧ e.1.2 = t.1.2.1) ∨
            (e.1.1 = t.1.1 ∧ e.1.2 = t.1.2.2) ∨
            (e.1.1 = t.1.2.1 ∧ e.1.2 = t.1.2.2))
        then τ t else 0 := by
    intro e
    by_cases he : e.1.1 = v ∨ e.1.2 = v
    · simp [he]
    · simp [he]
  simp_rw [h1]
  rw [Finset.sum_comm]
  refine Finset.sum_eq_zero (fun t _ => ?_)
  rcases t with ⟨⟨a, b, c⟩, hab, hbc, hne1, hne2, hne3, g, hga, hgb, hgc⟩
  let e12 : CosetEdge G K := ⟨(a, b), hab, hne1, g, hga, hgb⟩
  let e13 : CosetEdge G K := ⟨(a, c), lt_trans hab hbc, hne3, g, hga, hgc⟩
  let e23 : CosetEdge G K := ⟨(b, c), hbc, hne2, g, hgb, hgc⟩
  have hab_ne : a ≠ b := fun h => hne1 (congrArg Sigma.fst h)
  have hbc_ne : b ≠ c := fun h => hne2 (congrArg Sigma.fst h)
  have hac_ne : a ≠ c := fun h => hne3 (congrArg Sigma.fst h)
  have he12_13 : e12 ≠ e13 := fun h => hbc_ne (congrArg (fun e => e.1.2) h)
  have he12_23 : e12 ≠ e23 := fun h => hab_ne (congrArg (fun e => e.1.1) h)
  have he13_23 : e13 ≠ e23 := fun h => hab_ne (congrArg (fun e => e.1.1) h)
  by_cases hva : v = a
  · rw [hva]
    have hcond : ∀ e : CosetEdge G K,
        ((e.1.1 = a ∨ e.1.2 = a) ∧
          ((e.1.1 = a ∧ e.1.2 = b) ∨ (e.1.1 = a ∧ e.1.2 = c) ∨ (e.1.1 = b ∧ e.1.2 = c))) ↔
        (e = e12 ∨ e = e13) := by
      intro e
      constructor
      · rintro ⟨hv, (⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩)⟩
        · left; exact Subtype.ext (Prod.ext h1 h2)
        · right; exact Subtype.ext (Prod.ext h1 h2)
        · rcases hv with h | h
          · exact absurd (h1.symm.trans h) hab_ne.symm
          · exact absurd (h2.symm.trans h) hac_ne.symm
      · rintro (rfl | rfl)
        · exact ⟨Or.inl rfl, Or.inl ⟨rfl, rfl⟩⟩
        · exact ⟨Or.inl rfl, Or.inr (Or.inl ⟨rfl, rfl⟩)⟩
    simp_rw [hcond]
    exact sum_pair_eq e12 e13 he12_13 _
  · by_cases hvb : v = b
    · rw [hvb]
      have hcond : ∀ e : CosetEdge G K,
          ((e.1.1 = b ∨ e.1.2 = b) ∧
            ((e.1.1 = a ∧ e.1.2 = b) ∨ (e.1.1 = a ∧ e.1.2 = c) ∨ (e.1.1 = b ∧ e.1.2 = c))) ↔
          (e = e12 ∨ e = e23) := by
        intro e
        constructor
        · rintro ⟨hv, (⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩)⟩
          · left; exact Subtype.ext (Prod.ext h1 h2)
          · rcases hv with h | h
            · exact absurd (h1.symm.trans h) hab_ne
            · exact absurd (h2.symm.trans h) hbc_ne.symm
          · right; exact Subtype.ext (Prod.ext h1 h2)
        · rintro (rfl | rfl)
          · exact ⟨Or.inr rfl, Or.inl ⟨rfl, rfl⟩⟩
          · exact ⟨Or.inl rfl, Or.inr (Or.inr ⟨rfl, rfl⟩)⟩
      simp_rw [hcond]
      exact sum_pair_eq e12 e23 he12_23 _
    · by_cases hvc : v = c
      · rw [hvc]
        have hcond : ∀ e : CosetEdge G K,
            ((e.1.1 = c ∨ e.1.2 = c) ∧
              ((e.1.1 = a ∧ e.1.2 = b) ∨ (e.1.1 = a ∧ e.1.2 = c) ∨ (e.1.1 = b ∧ e.1.2 = c))) ↔
            (e = e13 ∨ e = e23) := by
          intro e
          constructor
          · rintro ⟨hv, (⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩)⟩
            · rcases hv with h | h
              · exact absurd (h1.symm.trans h) hac_ne
              · exact absurd (h2.symm.trans h) hbc_ne
            · left; exact Subtype.ext (Prod.ext h1 h2)
            · right; exact Subtype.ext (Prod.ext h1 h2)
          · rintro (rfl | rfl)
            · exact ⟨Or.inr rfl, Or.inr (Or.inl ⟨rfl, rfl⟩)⟩
            · exact ⟨Or.inr rfl, Or.inr (Or.inr ⟨rfl, rfl⟩)⟩
        simp_rw [hcond]
        exact sum_pair_eq e13 e23 he13_23 _
      · refine Finset.sum_eq_zero (fun e _ => ?_)
        rw [if_neg]
        rintro ⟨hv, (⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩)⟩ <;>
          rcases hv with h | h <;>
          first
          | exact hva (h.symm.trans h1)
          | exact hvb (h.symm.trans h2)
          | exact hvc (h.symm.trans h2)
          | exact hvb (h.symm.trans h1)

-- ============================================================================
-- Section 2: Walk Algebra, Group Action, and Tits' Lemma / Abels-Holz Theorem
-- ============================================================================

section WalkAlgebra

variable {G : Type u} [Group G] {r : ℕ} {K : Fin r → Subgroup G}

private lemma cosetAdj_symm {u v : CosetVertex G K} (h : CosetAdj u v) : CosetAdj v u :=
  ⟨h.1.symm, let ⟨g, h1, h2⟩ := h.2; ⟨g, h2, h1⟩⟩

private def walkAppend {u v w : CosetVertex G K} :
    CombWalk G K u v → CombWalk G K v w → CombWalk G K u w
  | .nil, q => q
  | .cons h p, q => .cons h (walkAppend p q)

private def walkReverse {u v : CosetVertex G K} :
    CombWalk G K u v → CombWalk G K v u
  | .nil => .nil
  | .cons h p => walkAppend (walkReverse p) (.cons (cosetAdj_symm h) .nil)

private lemma walkAppend_nil {u v : CosetVertex G K} (p : CombWalk G K u v) :
    walkAppend p .nil = p := by
  induction p with
  | nil => rfl
  | cons h p ih => simp only [walkAppend, ih]

private lemma walkAppend_assoc {u v w z : CosetVertex G K}
    (p : CombWalk G K u v) (q : CombWalk G K v w) (s : CombWalk G K w z) :
    walkAppend (walkAppend p q) s = walkAppend p (walkAppend q s) := by
  induction p with
  | nil => rfl
  | cons h p ih => simp only [walkAppend, ih]

private lemma walkReverse_append {u v w : CosetVertex G K}
    (p : CombWalk G K u v) (q : CombWalk G K v w) :
    walkReverse (walkAppend p q) = walkAppend (walkReverse q) (walkReverse p) := by
  induction p with
  | nil => simp [walkAppend, walkReverse, walkAppend_nil]
  | cons h p ih => simp [walkAppend, walkReverse, ih, walkAppend_assoc]

private lemma homotopic_append_left {u v w : CosetVertex G K}
    {p₁ p₂ : CombWalk G K u v} (hp : CombHomotopic p₁ p₂) (q : CombWalk G K v w) :
    CombHomotopic (walkAppend p₁ q) (walkAppend p₂ q) := by
  induction hp with
  | refl _ => exact .refl _
  | symm _ ih => exact .symm (ih q)
  | trans _ _ ih1 ih2 => exact .trans (ih1 q) (ih2 q)
  | cons_congr h _ ih => exact .cons_congr h (ih q)
  | backtrack h1 h2 p => exact .backtrack h1 h2 (walkAppend p q)
  | tri h1 h2 h3 ht p => exact .tri h1 h2 h3 ht (walkAppend p q)

private lemma homotopic_append_right {u v w : CosetVertex G K}
    (p : CombWalk G K u v) {q₁ q₂ : CombWalk G K v w} (hq : CombHomotopic q₁ q₂) :
    CombHomotopic (walkAppend p q₁) (walkAppend p q₂) := by
  induction p with
  | nil => exact hq
  | cons h p ih => exact .cons_congr h (ih hq)

private lemma homotopic_append {u v w : CosetVertex G K}
    {p₁ p₂ : CombWalk G K u v} {q₁ q₂ : CombWalk G K v w}
    (hp : CombHomotopic p₁ p₂) (hq : CombHomotopic q₁ q₂) :
    CombHomotopic (walkAppend p₁ q₁) (walkAppend p₂ q₂) :=
  .trans (homotopic_append_left hp q₁) (homotopic_append_right p₂ hq)

private lemma homotopic_append_reverse {u v : CosetVertex G K} (p : CombWalk G K u v) :
    CombHomotopic (walkAppend p (walkReverse p)) .nil := by
  induction p with
  | nil => exact .refl .nil
  | cons h p ih =>
    simp only [walkReverse, walkAppend]
    rw [← walkAppend_assoc]
    refine .trans (homotopic_append_left (.cons_congr h ih) _) ?_
    exact .backtrack h (cosetAdj_symm h) .nil

private lemma homotopic_reverse_append {u v : CosetVertex G K} (p : CombWalk G K u v) :
    CombHomotopic (walkAppend (walkReverse p) p) .nil := by
  induction p with
  | nil => exact .refl .nil
  | cons h p ih =>
    simp only [walkReverse]
    rw [walkAppend_assoc]
    refine .trans (homotopic_append_right (walkReverse p) (.backtrack (cosetAdj_symm h) h p)) ?_
    exact ih

private lemma homotopic_reverse {u v : CosetVertex G K} {p q : CombWalk G K u v}
    (hpq : CombHomotopic p q) : CombHomotopic (walkReverse p) (walkReverse q) := by
  have h1 : CombHomotopic (walkReverse p)
      (walkAppend (walkReverse p) (walkAppend q (walkReverse q))) := by
    have := homotopic_append_right (walkReverse p) (.symm (homotopic_append_reverse q))
    simpa [walkAppend_nil] using this
  have h2 : CombHomotopic (walkAppend (walkReverse p) (walkAppend q (walkReverse q)))
      (walkAppend (walkAppend (walkReverse p) p) (walkReverse q)) := by
    rw [← walkAppend_assoc]
    exact homotopic_append_left (homotopic_append_right (walkReverse p) (.symm hpq)) (walkReverse q)
  have h3 : CombHomotopic (walkAppend (walkAppend (walkReverse p) p) (walkReverse q))
      (walkReverse q) := by
    simpa [walkAppend] using homotopic_append_left (homotopic_reverse_append p) (walkReverse q)
  exact .trans h1 (.trans h2 h3)

-- Left action of G on CosetVertex, CosetAdj, CosetTri, CombWalk

private def gActQ (g : G) {i : Fin r} (q : G ⧸ K i) : G ⧸ K i :=
  Quotient.map' (g * ·) (fun a b h => by
    rw [QuotientGroup.leftRel_apply] at h ⊢
    simpa [mul_inv_rev, mul_assoc] using h) q

private lemma gActQ_mk (g x : G) (i : Fin r) :
    gActQ (K := K) g (x : G ⧸ K i) = ((g * x : G) : G ⧸ K i) := rfl

private lemma gActQ_mul (g h : G) {i : Fin r} (q : G ⧸ K i) :
    gActQ (K := K) (g * h) q = gActQ g (gActQ h q) := by
  refine Quotient.inductionOn' q (fun x => ?_)
  simp [gActQ_mk, mul_assoc]

private def gActV (g : G) (v : CosetVertex G K) : CosetVertex G K :=
  ⟨v.1, gActQ g v.2⟩

private lemma gActV_mk (g x : G) (i : Fin r) :
    gActV (K := K) g ⟨i, (x : G ⧸ K i)⟩ = ⟨i, ((g * x : G) : G ⧸ K i)⟩ := rfl

private lemma gActV_one (v : CosetVertex G K) : gActV (K := K) 1 v = v := by
  rcases v with ⟨i, q⟩
  refine Quotient.inductionOn' q (fun x => ?_)
  simp [gActV, gActQ_mk]

private lemma gActV_mul (g h : G) (v : CosetVertex G K) :
    gActV (K := K) (g * h) v = gActV g (gActV h v) := by
  rcases v with ⟨i, q⟩
  refine Quotient.inductionOn' q (fun x => ?_)
  simp [gActV, gActQ_mk, mul_assoc]

private lemma gActAdj (g : G) {u v : CosetVertex G K} (h : CosetAdj u v) :
    CosetAdj (gActV g u) (gActV g v) := by
  rcases h with ⟨hne, x, hx1, hx2⟩
  refine ⟨hne, g * x, ?_, ?_⟩
  · change ((g * x : G) : G ⧸ K u.1) = gActQ g u.2; rw [← gActQ_mk, hx1]
  · change ((g * x : G) : G ⧸ K v.1) = gActQ g v.2; rw [← gActQ_mk, hx2]

private lemma gActTri (g : G) {u v w : CosetVertex G K} (h : CosetTri u v w) :
    CosetTri (gActV g u) (gActV g v) (gActV g w) := by
  rcases h with ⟨h1, h2, h3, x, hx1, hx2, hx3⟩
  refine ⟨h1, h2, h3, g * x, ?_, ?_, ?_⟩
  · change ((g * x : G) : G ⧸ K u.1) = gActQ g u.2; rw [← gActQ_mk, hx1]
  · change ((g * x : G) : G ⧸ K v.1) = gActQ g v.2; rw [← gActQ_mk, hx2]
  · change ((g * x : G) : G ⧸ K w.1) = gActQ g w.2; rw [← gActQ_mk, hx3]

private def gActWalk (g : G) {u v : CosetVertex G K} :
    CombWalk G K u v → CombWalk G K (gActV g u) (gActV g v)
  | .nil => .nil
  | .cons h p => .cons (gActAdj g h) (gActWalk g p)

private lemma gActWalk_append (g : G) {u v w : CosetVertex G K}
    (p : CombWalk G K u v) (q : CombWalk G K v w) :
    gActWalk g (walkAppend p q) = walkAppend (gActWalk g p) (gActWalk g q) := by
  induction p with
  | nil => rfl
  | cons h p ih => simp only [walkAppend, gActWalk, ih]

private lemma gActWalk_reverse (g : G) {u v : CosetVertex G K} (p : CombWalk G K u v) :
    gActWalk g (walkReverse p) = walkReverse (gActWalk g p) := by
  induction p with
  | nil => rfl
  | cons h p ih =>
    simp only [walkReverse, gActWalk, gActWalk_append, ih]

private lemma gActWalk_homotopic (g : G) {u v : CosetVertex G K}
    {p q : CombWalk G K u v} (hpq : CombHomotopic p q) :
    CombHomotopic (gActWalk g p) (gActWalk g q) := by
  induction hpq with
  | refl _ => exact .refl _
  | symm _ ih => exact .symm ih
  | trans _ _ ih1 ih2 => exact .trans ih1 ih2
  | cons_congr h _ ih => exact .cons_congr (gActAdj g h) ih
  | backtrack h1 h2 p => exact .backtrack (gActAdj g h1) (gActAdj g h2) (gActWalk g p)
  | tri h1 h2 h3 ht p =>
    exact .tri (gActAdj g h1) (gActAdj g h2) (gActAdj g h3) (gActTri g ht) (gActWalk g p)

private def castWalk {u u' v v' : CosetVertex G K} (hu : u = u') (hv : v = v')
    (p : CombWalk G K u v) : CombWalk G K u' v' :=
  hu ▸ hv ▸ p

private lemma castWalk_refl {u v : CosetVertex G K} (p : CombWalk G K u v) :
    castWalk rfl rfl p = p := rfl

private lemma castWalk_homotopic {u u' v v' : CosetVertex G K} (hu : u = u') (hv : v = v')
    {p q : CombWalk G K u v} (hpq : CombHomotopic p q) :
    CombHomotopic (castWalk hu hv p) (castWalk hu hv q) := by
  subst hu; subst hv; exact hpq

private lemma castWalk_trans {u₁ u₂ u₃ v₁ v₂ v₃ : CosetVertex G K}
    (hu1 : u₁ = u₂) (hu2 : u₂ = u₃) (hv1 : v₁ = v₂) (hv2 : v₂ = v₃)
    (p : CombWalk G K u₁ v₁) :
    castWalk hu2 hv2 (castWalk hu1 hv1 p) = castWalk (hu1.trans hu2) (hv1.trans hv2) p := by
  subst hu1; subst hu2; subst hv1; subst hv2; rfl

private lemma castWalk_append {u u' v v' w w' : CosetVertex G K}
    (hu : u = u') (hv : v = v') (hw : w = w')
    (p : CombWalk G K u v) (q : CombWalk G K v w) :
    walkAppend (castWalk hu hv p) (castWalk hv hw q) = castWalk hu hw (walkAppend p q) := by
  subst hu; subst hv; subst hw; rfl

private lemma castWalk_nil {u u' : CosetVertex G K} (hu : u = u') :
    castWalk hu hu (CombWalk.nil (u := u)) = CombWalk.nil (u := u') := by
  subst hu; rfl

private lemma castWalk_nil_eq {u v : CosetVertex G K} (h : u = v) :
    castWalk h rfl (CombWalk.nil (u := u)) = castWalk rfl h.symm (CombWalk.nil (u := v)) := by
  subst h; rfl

private lemma castWalk_nil_append_left {u u' v : CosetVertex G K}
    (hu : u = u') (p : CombWalk G K u' v) :
    walkAppend (castWalk rfl hu (CombWalk.nil (u := u))) p = castWalk hu.symm rfl p := by
  subst hu; rfl

private lemma castWalk_append_nil_right {u v v' : CosetVertex G K}
    (hv : v = v') (p : CombWalk G K u v) :
    walkAppend p (castWalk rfl hv (CombWalk.nil (u := v))) = castWalk rfl hv p := by
  subst hv; exact walkAppend_nil p

private lemma castWalk_cons {u u' v v' w w' : CosetVertex G K}
    (hu : u = u') (hv : v = v') (hw : w = w')
    (h : CosetAdj u v) (p : CombWalk G K v w) :
    castWalk hu hw (.cons h p) = .cons (hu ▸ hv ▸ h) (castWalk hv hw p) := by
  subst hu; subst hv; subst hw; rfl

private lemma gActWalk_castWalk (g : G) {u u' v v' : CosetVertex G K}
    (hu : u = u') (hv : v = v') (p : CombWalk G K u v) :
    gActWalk g (castWalk hu hv p) =
      castWalk (congrArg (gActV g) hu) (congrArg (gActV g) hv) (gActWalk g p) := by
  subst hu; subst hv; rfl

private lemma castWalk_nil_eq' {u v a b : CosetVertex G K}
    (h1 : u = a) (h2 : u = b) (h3 : v = a) (h4 : v = b) :
    castWalk h1 h2 (CombWalk.nil (u := u)) = castWalk h3 h4 (CombWalk.nil (u := v)) := by
  subst h1; subst h3; rfl

private lemma castWalk_gActWalk_eq {g₁ g₂ : G} (hg : g₁ = g₂) {u v a b : CosetVertex G K}
    (hu1 : gActV (K := K) g₁ u = a) (hv1 : gActV (K := K) g₁ v = b)
    (hu2 : gActV (K := K) g₂ u = a) (hv2 : gActV (K := K) g₂ v = b) (p : CombWalk G K u v) :
    castWalk hu1 hv1 (gActWalk g₁ p) = castWalk hu2 hv2 (gActWalk g₂ p) := by
  subst hg; rfl

private lemma gActWalk_one {u v : CosetVertex G K} (p : CombWalk G K u v) :
    castWalk (gActV_one u) (gActV_one v) (gActWalk 1 p) = p := by
  induction p with
  | @nil u => exact castWalk_nil (gActV_one u)
  | @cons u v w hadj p ih =>
    rw [gActWalk, castWalk_cons (gActV_one u) (gActV_one v) (gActV_one w), ih]

private lemma gActWalk_mul (g h : G) {u v : CosetVertex G K} (p : CombWalk G K u v) :
    castWalk (gActV_mul g h u) (gActV_mul g h v) (gActWalk (g * h) p) =
      gActWalk g (gActWalk h p) := by
  induction p with
  | @nil u => exact castWalk_nil (gActV_mul g h u)
  | @cons u v w hadj p ih =>
    rw [gActWalk, castWalk_cons (gActV_mul g h u) (gActV_mul g h v) (gActV_mul g h w), ih]
    rfl

end WalkAlgebra

-- ============================================================================
-- Section 2a: IsAmalgamUniversal G K → CombSimplyConnected G K
-- ============================================================================

section AmalgamToSC

variable {G : Type u} [Group G] {r : ℕ} [NeZero r] {K : Fin r → Subgroup G}

private def baseV (i : Fin r) : CosetVertex G K := ⟨i, (1 : G)⟩

private abbrev baseV0 : CosetVertex G K := baseV (K := K) 0

omit [NeZero r] in
private lemma gActV_baseV_eq (i : Fin r) {k : G} (hk : k ∈ K i) :
    gActV (K := K) k (baseV i) = baseV i := by
  simp only [gActV, baseV]
  congr 1
  rw [gActQ_mk, mul_one, QuotientGroup.eq]
  simpa using hk

omit [NeZero r] in
private lemma baseAdj {i j : Fin r} (hij : i ≠ j) :
    CosetAdj (baseV (K := K) i) (baseV (K := K) j) :=
  ⟨hij, 1, rfl, rfl⟩

omit [NeZero r] in
private lemma baseTri {i j l : Fin r} (hij : i ≠ j) (hjl : j ≠ l) (hil : i ≠ l) :
    CosetTri (baseV (K := K) i) (baseV (K := K) j) (baseV (K := K) l) :=
  ⟨hij, hjl, hil, 1, rfl, rfl, rfl⟩

private def basePath (i : Fin r) : CombWalk G K (baseV0 (K := K)) (baseV i) :=
  if h : (0 : Fin r) = i then
    h ▸ CombWalk.nil
  else
    CombWalk.cons (baseAdj h) CombWalk.nil

private lemma basePath_zero : basePath (K := K) 0 = CombWalk.nil := by
  dsimp only [basePath]
  rw [dif_pos rfl]

private lemma basePath_ne_zero {i : Fin r} (hi : (0 : Fin r) ≠ i) :
    basePath (K := K) i = CombWalk.cons (baseAdj hi) CombWalk.nil := by
  dsimp only [basePath]
  rw [dif_neg hi]

private lemma basePath_step_homotopic {i j : Fin r} (hij : i ≠ j) :
    CombHomotopic (walkAppend (basePath (K := K) i) (CombWalk.cons (baseAdj hij) CombWalk.nil))
      (basePath (K := K) j) := by
  by_cases hi : (0 : Fin r) = i
  · subst hi
    rw [basePath_zero, basePath_ne_zero hij]
    exact .refl _
  · by_cases hj : (0 : Fin r) = j
    · subst hj
      rw [basePath_ne_zero hi, basePath_zero]
      exact .backtrack (baseAdj hi) (baseAdj hij) .nil
    · rw [basePath_ne_zero hi, basePath_ne_zero hj]
      exact .tri (baseAdj hi) (baseAdj hij) (baseAdj hj) (baseTri hi hij hj) .nil

-- Step 1: Universal amalgam property implies G is generated by ⋃ i, K i
omit [NeZero r] in
private lemma amalgam_closure_eq_top (hU : IsAmalgamUniversal G K) :
    Subgroup.closure (⋃ i : Fin r, (K i : Set G)) = ⊤ := by
  classical
  set S : Subgroup G := Subgroup.closure (⋃ i : Fin r, (K i : Set G))
  -- Build two homomorphisms G →* Equiv.Perm (G × Bool) agreeing on S
  let ψ1 : G →* Equiv.Perm (G × Bool) :=
    { toFun := fun g =>
        { toFun := fun p => (g * p.1, p.2)
          invFun := fun p => (g⁻¹ * p.1, p.2)
          left_inv := fun ⟨x, b⟩ => by simp
          right_inv := fun ⟨x, b⟩ => by simp }
      map_one' := by ext ⟨x, b⟩ <;> simp
      map_mul' := fun g h => by ext ⟨x, b⟩ <;> simp [mul_assoc] }
  let τ : Equiv.Perm (G × Bool) :=
    { toFun := fun p => if p.1 ∈ S then p else (p.1, !p.2)
      invFun := fun p => if p.1 ∈ S then p else (p.1, !p.2)
      left_inv := fun ⟨x, b⟩ => by by_cases hx : x ∈ S <;> simp [hx]
      right_inv := fun ⟨x, b⟩ => by by_cases hx : x ∈ S <;> simp [hx] }
  let ψ2 : G →* Equiv.Perm (G × Bool) :=
    { toFun := fun g => τ * ψ1 g * τ⁻¹
      map_one' := by simp
      map_mul' := fun g h => by simp [mul_assoc] }
  have hagree : ∀ g ∈ S, ψ1 g = ψ2 g := by
    intro g hg
    ext ⟨x, b⟩
    · simp only [ψ2, ψ1, τ, Equiv.Perm.inv_def]
      by_cases hx : x ∈ S
      · have hgx : g * x ∈ S := S.mul_mem hg hx
        simp [hx, hgx]
      · have hgx : g * x ∉ S := fun h => hx (by simpa using S.mul_mem (S.inv_mem hg) h)
        simp [hx, hgx]
    · simp only [ψ2, ψ1, τ, Equiv.Perm.inv_def]
      by_cases hx : x ∈ S
      · have hgx : g * x ∈ S := S.mul_mem hg hx
        simp [hx, hgx]
      · have hgx : g * x ∉ S := fun h => hx (by simpa using S.mul_mem (S.inv_mem hg) h)
        simp [hx, hgx]
  have hΦ := hU (Equiv.Perm (G × Bool)) (fun i => ψ1.comp (K i).subtype)
    (fun _ _ _ _ _ => rfl)
  rcases hΦ with ⟨Φ, _, huniq⟩
  have h1 : ψ1 = Φ := huniq ψ1 (fun _ _ => rfl)
  have h2 : ψ2 = Φ := huniq ψ2 (fun i x => by
    have hxS : x.1 ∈ S := Subgroup.subset_closure (Set.mem_iUnion.mpr ⟨i, x.2⟩)
    exact (hagree x.1 hxS).symm)
  have h12 : ψ1 = ψ2 := h1.trans h2.symm
  rw [eq_top_iff]
  intro g _
  by_contra hg
  have heval := congrArg (fun (f : G →* Equiv.Perm (G × Bool)) => (f g (1, false)).2) h12
  simp only [ψ1, ψ2, τ, Equiv.Perm.mul_apply, Equiv.Perm.inv_def, MonoidHom.coe_mk, OneHom.coe_mk,
    Equiv.coe_fn_mk, Equiv.coe_fn_symm_mk, S.one_mem, ↓reduceIte, mul_one, hg, Bool.not_false] at heval
  exact Bool.false_ne_true heval

-- Step 2: Connectedness of X(G; K) from generation
private def kLoop (i : Fin r) (k : K i) :
    CombWalk G K (baseV0 (K := K)) (gActV k.1 baseV0) :=
  walkAppend (basePath i)
    (castWalk (gActV_baseV_eq i k.2) rfl (gActWalk k.1 (walkReverse (basePath i))))

private lemma connected_of_closure_eq_top
    (hgen : Subgroup.closure (⋃ i : Fin r, (K i : Set G)) = ⊤) :
    ∀ u v : CosetVertex G K, Nonempty (CombWalk G K u v) := by
  have hbase : ∀ g : G, Nonempty (CombWalk G K (baseV0 (K := K)) (gActV g baseV0)) := by
    intro g
    have hg : g ∈ Subgroup.closure (⋃ i : Fin r, (K i : Set G)) := hgen ▸ Subgroup.mem_top g
    refine Subgroup.closure_induction ?_ ?_ ?_ ?_ hg
    · intro x hx
      rcases Set.mem_iUnion.mp hx with ⟨i, hxi⟩
      exact ⟨kLoop i ⟨x, hxi⟩⟩
    · exact ⟨castWalk rfl (gActV_one baseV0).symm .nil⟩
    · rintro x y _ _ ⟨px⟩ ⟨py⟩
      exact ⟨walkAppend px (castWalk rfl (gActV_mul x y baseV0).symm (gActWalk x py))⟩
    · rintro x _ ⟨px⟩
      have h1 : gActV (K := K) x⁻¹ (gActV x baseV0) = baseV0 := by
        rw [← gActV_mul, inv_mul_cancel, gActV_one]
      exact ⟨castWalk h1 rfl (gActWalk x⁻¹ (walkReverse px))⟩
  have hfrom0 : ∀ u : CosetVertex G K, Nonempty (CombWalk G K (baseV0 (K := K)) u) := by
    intro ⟨i, q⟩
    refine Quotient.inductionOn' q (fun g => ?_)
    rcases hbase g with ⟨pg⟩
    have hv : gActV (K := K) g (baseV i) = ⟨i, (g : G ⧸ K i)⟩ := by
      simp [gActV, baseV, gActQ_mk]
    exact ⟨walkAppend pg (castWalk rfl hv (gActWalk g (basePath i)))⟩
  intro u v
  rcases hfrom0 u with ⟨pu⟩
  rcases hfrom0 v with ⟨pv⟩
  exact ⟨walkAppend (walkReverse pu) pv⟩

-- Step 3: Combinatorial universal cover group CoverG G K
private def homSetoid (u v : CosetVertex G K) : Setoid (CombWalk G K u v) where
  r := CombHomotopic
  iseqv := ⟨CombHomotopic.refl, CombHomotopic.symm, CombHomotopic.trans⟩

private abbrev PathClass (u v : CosetVertex G K) : Type u :=
  Quotient (homSetoid (K := K) u v)

private abbrev CoverG (G : Type u) [Group G] {r : ℕ} [NeZero r] (K : Fin r → Subgroup G) : Type u :=
  (g : G) × PathClass (K := K) baseV0 (gActV g baseV0)

private def coverOne : CoverG G K :=
  ⟨1, Quotient.mk _ (castWalk rfl (gActV_one baseV0).symm .nil)⟩

private def coverMul (a b : CoverG G K) : CoverG G K :=
  ⟨a.1 * b.1,
    Quotient.liftOn₂ a.2 b.2
      (fun p q => Quotient.mk _
        (walkAppend p (castWalk rfl (gActV_mul a.1 b.1 baseV0).symm (gActWalk a.1 q))))
      (fun _ _ _ _ hp hq => Quotient.sound
        (homotopic_append hp (castWalk_homotopic rfl _ (gActWalk_homotopic a.1 hq))))⟩

private def coverInv (a : CoverG G K) : CoverG G K :=
  ⟨a.1⁻¹,
    Quotient.liftOn a.2
      (fun p => Quotient.mk _
        (castWalk (by rw [← gActV_mul, inv_mul_cancel, gActV_one]) rfl
          (gActWalk a.1⁻¹ (walkReverse p))))
      (fun _ _ hp => Quotient.sound
        (castWalk_homotopic _ rfl (gActWalk_homotopic a.1⁻¹ (homotopic_reverse hp))))⟩

private lemma coverG_eq {a b : CoverG G K} (h1 : a.1 = b.1)
    (h2 : HEq a.2 b.2) : a = b := by
  cases a; cases b; cases h1; cases h2; rfl

private lemma coverG_mk_eq {g : G} {p q : CombWalk G K (baseV0 (K := K)) (gActV g baseV0)}
    (hpq : CombHomotopic p q) :
    (⟨g, Quotient.mk _ p⟩ : CoverG G K) = ⟨g, Quotient.mk _ q⟩ :=
  congrArg (Sigma.mk g) (Quotient.sound hpq)

private local instance coverGroup : Group (CoverG G K) where
  one := coverOne
  mul := coverMul
  inv := coverInv
  mul_assoc a b c := by
    rcases a with ⟨g1, p1⟩
    rcases b with ⟨g2, p2⟩
    rcases c with ⟨g3, p3⟩
    refine Quotient.inductionOn₃ p1 p2 p3 (fun w1 w2 w3 => ?_)
    have hmul : (g1 * g2) * g3 = g1 * (g2 * g3) := mul_assoc g1 g2 g3
    refine Sigma.ext hmul ?_
    have htype : ∀ {x y : G} (hxy : x = y)
        (u : CombWalk G K (baseV0 (K := K)) (gActV x baseV0))
        (v : CombWalk G K (baseV0 (K := K)) (gActV y baseV0)),
        CombHomotopic (castWalk rfl (congrArg (fun g => gActV g baseV0) hxy) u) v →
        HEq (Quotient.mk (homSetoid (K := K) baseV0 (gActV x baseV0)) u)
            (Quotient.mk (homSetoid (K := K) baseV0 (gActV y baseV0)) v) := by
      intro x y hxy u v huv
      subst hxy
      exact heq_of_eq (Quotient.sound huv)
    apply htype hmul
    change CombHomotopic
      (castWalk rfl (congrArg (fun g => gActV g baseV0) hmul)
        (walkAppend (walkAppend w1
            (castWalk rfl (gActV_mul g1 g2 baseV0).symm (gActWalk g1 w2)))
          (castWalk rfl (gActV_mul (g1 * g2) g3 baseV0).symm (gActWalk (g1 * g2) w3))))
      (walkAppend w1
        (castWalk rfl (gActV_mul g1 (g2 * g3) baseV0).symm
          (gActWalk g1 (walkAppend w2
            (castWalk rfl (gActV_mul g2 g3 baseV0).symm (gActWalk g2 w3))))))
    have hact_mul :
        castWalk (gActV_mul g1 g2 baseV0) (gActV_mul g1 g2 (gActV g3 baseV0))
          (gActWalk (g1 * g2) w3) = gActWalk g1 (gActWalk g2 w3) :=
      gActWalk_mul g1 g2 w3
    have hcast_comm :
        castWalk rfl (congrArg (fun g => gActV g baseV0) hmul)
          (walkAppend (walkAppend w1
              (castWalk rfl (gActV_mul g1 g2 baseV0).symm (gActWalk g1 w2)))
            (castWalk rfl (gActV_mul (g1 * g2) g3 baseV0).symm (gActWalk (g1 * g2) w3))) =
        walkAppend w1
          (castWalk rfl (gActV_mul g1 (g2 * g3) baseV0).symm
            (gActWalk g1 (walkAppend w2
              (castWalk rfl (gActV_mul g2 g3 baseV0).symm (gActWalk g2 w3))))) := by
      rw [walkAppend_assoc, ← castWalk_append rfl rfl (congrArg (fun g => gActV g baseV0) hmul),
        castWalk_refl]
      congr 1
      rw [gActWalk_append, gActWalk_castWalk,
        ← castWalk_append rfl (gActV_mul g1 g2 baseV0).symm (gActV_mul g1 (g2 * g3) baseV0).symm,
        ← castWalk_append rfl rfl (congrArg (fun g => gActV g baseV0) hmul)]
      congr 1
      rw [← hact_mul, castWalk_trans, castWalk_trans, castWalk_trans]
    rw [hcast_comm]
    exact .refl _
  one_mul a := by
    rcases a with ⟨g, p⟩
    refine Quotient.inductionOn p (fun w => ?_)
    have h1g : 1 * g = g := one_mul g
    refine Sigma.ext h1g ?_
    have htype : ∀ {x y : G} (hxy : x = y)
        (u : CombWalk G K (baseV0 (K := K)) (gActV x baseV0))
        (v : CombWalk G K (baseV0 (K := K)) (gActV y baseV0)),
        CombHomotopic (castWalk rfl (congrArg (fun g => gActV g baseV0) hxy) u) v →
        HEq (Quotient.mk (homSetoid (K := K) baseV0 (gActV x baseV0)) u)
            (Quotient.mk (homSetoid (K := K) baseV0 (gActV y baseV0)) v) := by
      intro x y hxy u v huv; subst hxy; exact heq_of_eq (Quotient.sound huv)
    apply htype h1g
    change CombHomotopic
      (castWalk rfl (congrArg (fun g => gActV g baseV0) h1g)
        (walkAppend (castWalk rfl (gActV_one baseV0).symm .nil)
          (castWalk rfl (gActV_mul 1 g baseV0).symm (gActWalk 1 w)))) w
    have hcast :
        castWalk rfl (congrArg (fun g => gActV g baseV0) h1g)
          (walkAppend (castWalk rfl (gActV_one baseV0).symm .nil)
            (castWalk rfl (gActV_mul 1 g baseV0).symm (gActWalk 1 w))) = w := by
      rw [castWalk_nil_append_left, castWalk_trans, castWalk_trans]
      exact gActWalk_one w
    rw [hcast]
    exact .refl _
  mul_one a := by
    rcases a with ⟨g, p⟩
    refine Quotient.inductionOn p (fun w => ?_)
    have hg1 : g * 1 = g := mul_one g
    refine Sigma.ext hg1 ?_
    have htype : ∀ {x y : G} (hxy : x = y)
        (u : CombWalk G K (baseV0 (K := K)) (gActV x baseV0))
        (v : CombWalk G K (baseV0 (K := K)) (gActV y baseV0)),
        CombHomotopic (castWalk rfl (congrArg (fun g => gActV g baseV0) hxy) u) v →
        HEq (Quotient.mk (homSetoid (K := K) baseV0 (gActV x baseV0)) u)
            (Quotient.mk (homSetoid (K := K) baseV0 (gActV y baseV0)) v) := by
      intro x y hxy u v huv; subst hxy; exact heq_of_eq (Quotient.sound huv)
    apply htype hg1
    change CombHomotopic
      (castWalk rfl (congrArg (fun g => gActV g baseV0) hg1)
        (walkAppend w (castWalk rfl (gActV_mul g 1 baseV0).symm
          (gActWalk g (castWalk rfl (gActV_one baseV0).symm .nil))))) w
    have hcast :
        castWalk rfl (congrArg (fun g => gActV g baseV0) hg1)
          (walkAppend w (castWalk rfl (gActV_mul g 1 baseV0).symm
            (gActWalk g (castWalk rfl (gActV_one baseV0).symm .nil)))) = w := by
      rw [gActWalk_castWalk, castWalk_trans, gActWalk, castWalk_append_nil_right, castWalk_trans]
      exact castWalk_refl w
    rw [hcast]
    exact .refl _
  inv_mul_cancel a := by
    rcases a with ⟨g, p⟩
    refine Quotient.inductionOn p (fun w => ?_)
    have hinv : g⁻¹ * g = 1 := inv_mul_cancel g
    refine Sigma.ext hinv ?_
    have htype : ∀ {x y : G} (hxy : x = y)
        (u : CombWalk G K (baseV0 (K := K)) (gActV x baseV0))
        (v : CombWalk G K (baseV0 (K := K)) (gActV y baseV0)),
        CombHomotopic (castWalk rfl (congrArg (fun g => gActV g baseV0) hxy) u) v →
        HEq (Quotient.mk (homSetoid (K := K) baseV0 (gActV x baseV0)) u)
            (Quotient.mk (homSetoid (K := K) baseV0 (gActV y baseV0)) v) := by
      intro x y hxy u v huv; subst hxy; exact heq_of_eq (Quotient.sound huv)
    apply htype hinv
    have hrev : CombHomotopic (walkAppend (walkReverse w) w) .nil :=
      homotopic_reverse_append w
    have hact := gActWalk_homotopic g⁻¹ hrev
    rw [gActWalk_append, gActWalk_reverse] at hact
    have h0 := gActV_one (K := K) baseV0
    have h1 : gActV (K := K) g⁻¹ (gActV g baseV0) = baseV0 := by
      rw [← gActV_mul, inv_mul_cancel, gActV_one]
    change CombHomotopic
      (castWalk rfl (congrArg (fun g => gActV g baseV0) hinv)
        (walkAppend (castWalk h1 rfl (gActWalk g⁻¹ (walkReverse w)))
          (castWalk rfl (gActV_mul g⁻¹ g baseV0).symm (gActWalk g⁻¹ w))))
      (castWalk rfl h0.symm CombWalk.nil)
    have hcast :
        castWalk rfl (congrArg (fun g => gActV g baseV0) hinv)
          (walkAppend (castWalk h1 rfl (gActWalk g⁻¹ (walkReverse w)))
            (castWalk rfl (gActV_mul g⁻¹ g baseV0).symm (gActWalk g⁻¹ w))) =
        castWalk h1 (h1.trans h0.symm)
          (walkAppend (walkReverse (gActWalk g⁻¹ w)) (gActWalk g⁻¹ w)) := by
      rw [← gActWalk_reverse,
        ← castWalk_append rfl rfl (congrArg (fun g => gActV g baseV0) hinv),
        castWalk_trans, castWalk_trans]
      exact castWalk_append h1 rfl (h1.trans h0.symm)
        (gActWalk g⁻¹ (walkReverse w)) (gActWalk g⁻¹ w)
    rw [hcast]
    have hgoal := castWalk_homotopic h1 (h1.trans h0.symm) hact
    have hrhs : castWalk h1 (h1.trans h0.symm) (gActWalk g⁻¹ (CombWalk.nil (u := gActV g baseV0))) =
        castWalk rfl h0.symm CombWalk.nil := by
      rw [gActWalk]
      exact castWalk_nil_eq' h1 (h1.trans h0.symm) rfl h0.symm
    simpa [hrhs] using hgoal

private def coverProj : CoverG G K →* G where
  toFun := Sigma.fst
  map_one' := rfl
  map_mul' _ _ := rfl

private def coverIncl (i : Fin r) : K i →* CoverG G K where
  toFun k := ⟨k.1, Quotient.mk _ (kLoop i k)⟩
  map_one' := by
    apply coverG_mk_eq
    have h1 : castWalk (gActV_baseV_eq i (K i).one_mem) rfl
        (gActWalk (1 : G) (walkReverse (basePath i))) =
        castWalk rfl (gActV_one baseV0).symm (walkReverse (basePath i)) := by
      conv_rhs => rw [← gActWalk_one (walkReverse (basePath (K := K) i))]
      rw [castWalk_trans]
    dsimp only [kLoop]
    change CombHomotopic
      (walkAppend (basePath i)
        (castWalk (gActV_baseV_eq i (K i).one_mem) rfl (gActWalk (1 : G) (walkReverse (basePath i))))) _
    rw [h1]
    have h2 : walkAppend (basePath (K := K) i)
        (castWalk rfl (gActV_one baseV0).symm (walkReverse (basePath i))) =
        castWalk rfl (gActV_one baseV0).symm (walkAppend (basePath i) (walkReverse (basePath i))) := by
      conv_lhs => arg 1; rw [← castWalk_refl (basePath (K := K) i)]
      exact castWalk_append rfl rfl (gActV_one baseV0).symm (basePath i) (walkReverse (basePath i))
    rw [h2]
    exact castWalk_homotopic rfl (gActV_one baseV0).symm (homotopic_append_reverse (basePath i))
  map_mul' k1 k2 := by
    apply coverG_mk_eq
    -- kLoop i (k1 * k2) ~ kLoop i k1 ++ k1 • kLoop i k2
    have hact :
        gActWalk k1.1 (kLoop i k2) =
          walkAppend (gActWalk k1.1 (basePath i))
            (gActWalk k1.1 (castWalk (gActV_baseV_eq i k2.2) rfl
              (gActWalk k2.1 (walkReverse (basePath i))))) :=
      gActWalk_append k1.1 _ _
    -- Rewrite RHS using associativity and backtrack cancellation
    have hmid :
        CombHomotopic
          (walkAppend (kLoop i k1)
            (castWalk rfl (gActV_mul k1.1 k2.1 baseV0).symm (gActWalk k1.1 (kLoop i k2))))
          (kLoop i (k1 * k2)) := by
      rw [hact]
      dsimp only [kLoop]
      rw [← castWalk_append rfl rfl (gActV_mul k1.1 k2.1 baseV0).symm,
        castWalk_refl, walkAppend_assoc]
      refine homotopic_append_right (basePath i) ?_
      rw [← walkAppend_assoc]
      have hcancel :
          CombHomotopic
            (walkAppend
              (castWalk (gActV_baseV_eq i k1.2) rfl
                (gActWalk k1.1 (walkReverse (basePath i))))
              (gActWalk k1.1 (basePath i)))
            (castWalk rfl (gActV_baseV_eq i k1.2).symm .nil) := by
        have hback := homotopic_reverse_append (gActWalk k1.1 (basePath (K := K) i))
        rw [← gActWalk_reverse] at hback
        have := castWalk_homotopic (gActV_baseV_eq i k1.2) rfl hback
        rw [← castWalk_append (gActV_baseV_eq i k1.2) rfl rfl, castWalk_refl] at this
        have hnil : castWalk (gActV_baseV_eq i k1.2) rfl
            (CombWalk.nil (u := gActV k1.1 (baseV i))) =
            castWalk rfl (gActV_baseV_eq i k1.2).symm CombWalk.nil :=
          castWalk_nil_eq (gActV_baseV_eq i k1.2)
        simpa [hnil] using this
      refine .trans (homotopic_append_left hcancel _) ?_
      have heq :
          walkAppend (castWalk rfl (gActV_baseV_eq i k1.2).symm .nil)
            (castWalk rfl (gActV_mul k1.1 k2.1 baseV0).symm
              (gActWalk k1.1 (castWalk (gActV_baseV_eq i k2.2) rfl
                (gActWalk k2.1 (walkReverse (basePath i)))))) =
          castWalk (gActV_baseV_eq i ((K i).mul_mem k1.2 k2.2)) rfl
            (gActWalk (k1.1 * k2.1) (walkReverse (basePath i))) := by
        rw [gActWalk_castWalk, castWalk_trans, castWalk_nil_append_left, castWalk_trans,
          ← gActWalk_mul k1.1 k2.1 (walkReverse (basePath (K := K) i)), castWalk_trans]
      rw [heq]
      exact .refl _
    exact .symm hmid

private lemma coverIncl_agree (i j : Fin r) (x : G) (hi : x ∈ K i) (hj : x ∈ K j) :
    coverIncl i ⟨x, hi⟩ = coverIncl j ⟨x, hj⟩ := by
  by_cases hij : i = j
  · subst hij; rfl
  · apply coverG_mk_eq
    dsimp only [kLoop]
    have htri : CombHomotopic
        (walkAppend (basePath (K := K) i) (CombWalk.cons (baseAdj hij) CombWalk.nil))
        (basePath (K := K) j) :=
      basePath_step_homotopic hij
    have htri_rev : CombHomotopic
        (walkAppend (CombWalk.cons (baseAdj (Ne.symm hij)) CombWalk.nil)
          (walkReverse (basePath (K := K) i)))
        (walkReverse (basePath (K := K) j)) := by
      have hr := homotopic_reverse htri
      rw [walkReverse_append] at hr
      simpa [walkReverse, walkAppend] using hr
    have hx_edge :
        gActWalk x (CombWalk.cons (baseAdj (Ne.symm hij)) CombWalk.nil) =
          castWalk (gActV_baseV_eq j hj).symm (gActV_baseV_eq i hi).symm
            (CombWalk.cons (baseAdj (Ne.symm hij)) CombWalk.nil) := by
      rw [castWalk_cons (gActV_baseV_eq j hj).symm (gActV_baseV_eq i hi).symm
          (gActV_baseV_eq i hi).symm, castWalk_nil]
      rfl
    have hrev_x :
        CombHomotopic
          (walkAppend (CombWalk.cons (baseAdj (Ne.symm hij)) CombWalk.nil)
            (castWalk (gActV_baseV_eq i hi) rfl (gActWalk x (walkReverse (basePath i)))))
          (castWalk (gActV_baseV_eq j hj) rfl (gActWalk x (walkReverse (basePath j)))) := by
      have hact := gActWalk_homotopic x htri_rev
      rw [gActWalk_append, hx_edge] at hact
      have hcast := castWalk_homotopic (gActV_baseV_eq j hj) rfl hact
      rw [← castWalk_append (gActV_baseV_eq j hj) (gActV_baseV_eq i hi) rfl,
        castWalk_trans, castWalk_refl] at hcast
      exact hcast
    -- Combine: basePath i ++ x • (basePath i)⁻¹ ~ basePath i ++ e_{ij} ++ e_{ji} ++ x • (basePath i)⁻¹ ~ basePath j ++ x • (basePath j)⁻¹
    have hback :
        CombHomotopic
          (walkAppend (basePath i)
            (castWalk (gActV_baseV_eq i hi) rfl (gActWalk x (walkReverse (basePath i)))))
          (walkAppend (walkAppend (basePath i) (CombWalk.cons (baseAdj hij) CombWalk.nil))
            (walkAppend (CombWalk.cons (baseAdj (Ne.symm hij)) CombWalk.nil)
              (castWalk (gActV_baseV_eq i hi) rfl (gActWalk x (walkReverse (basePath i)))))) := by
      rw [walkAppend_assoc]
      refine homotopic_append_right (basePath i) ?_
      exact .symm (.backtrack (baseAdj hij) (baseAdj (Ne.symm hij)) _)
    exact .trans hback (homotopic_append htri hrev_x)

-- Surjectivity of Φ : G →* CoverG G K
private lemma cover_surj_aux_gen (Φ : G →* CoverG G K)
    (hΦ : ∀ (i : Fin r) (x : K i), Φ x.1 = coverIncl i x) :
    ∀ {u w : CosetVertex G K} (γ : CombWalk G K u w) (g : G) (hw : w = gActV g baseV0)
      (i : Fin r) (h : G) (hu : u = gActV h (baseV i)),
      (⟨h⁻¹ * g, Quotient.mk _
        (castWalk (by rw [← gActV_mul, inv_mul_cancel, gActV_one])
          (by rw [← gActV_mul])
          (gActWalk h⁻¹ (walkAppend (gActWalk h (basePath i)) (castWalk hu hw γ))))⟩ :
        CoverG G K) = Φ (h⁻¹ * g) := by
  intro u w γ
  induction γ with
  | @nil u =>
    intro g hw i h hu
    subst hw
    have hi : i = 0 := (congrArg Sigma.fst hu).symm
    subst hi
    have hmem : h⁻¹ * g ∈ K 0 := by
      have hq : ((g : G) : G ⧸ K 0) = ((h : G) : G ⧸ K 0) := by
        have := eq_of_heq (Sigma.ext_iff.mp hu).2
        simpa [baseV0, baseV, gActV, gActQ_mk] using this
      rw [QuotientGroup.eq] at hq
      have := (K 0).inv_mem hq
      simpa using this
    rw [hΦ 0 ⟨h⁻¹ * g, hmem⟩]
    apply coverG_mk_eq
    simp only [kLoop, basePath_zero, walkReverse, gActWalk, walkAppend]
    rw [gActWalk_castWalk, castWalk_trans, gActWalk]
    rw [castWalk_nil_eq'
      ((congrArg (gActV h⁻¹) hu).trans (by rw [← gActV_mul, inv_mul_cancel, gActV_one]))
      (by rw [← gActV_mul])
      (gActV_baseV_eq 0 hmem) rfl]
    exact .refl _
  | @cons u v w hadj γ' ih =>
    intro g hw i h hu
    subst hu
    subst hw
    rcases hadj with ⟨hne, c, hc1, hc2⟩
    have hci : gActV (K := K) c (baseV i) = gActV h (baseV i) := by
      simp only [gActV, baseV, gActQ_mk, mul_one] at hc1 ⊢
      exact congrArg (Sigma.mk i) hc1
    have hcj : v = gActV c (baseV v.1) := by
      rcases v with ⟨j, qv⟩
      simp only [gActV, baseV, gActQ_mk, mul_one] at hc2 ⊢
      congr 1; exact hc2.symm
    have hk : h⁻¹ * c ∈ K i := by
      have hq : ((c : G) : G ⧸ K i) = ((h : G) : G ⧸ K i) := by
        simpa [gActV, baseV, gActQ_mk] using hc1
      rw [QuotientGroup.eq] at hq
      have := (K i).inv_mem hq
      simpa using this
    have ih_c := ih g rfl v.1 c hcj
    have hmul_eq : h⁻¹ * g = (h⁻¹ * c) * (c⁻¹ * g) := by group
    have hΦ_eq : Φ (h⁻¹ * g) = coverIncl i ⟨h⁻¹ * c, hk⟩ * Φ (c⁻¹ * g) := by
      rw [hmul_eq, map_mul, hΦ i ⟨h⁻¹ * c, hk⟩]
    rw [hΦ_eq, ← ih_c]
    refine Sigma.ext hmul_eq ?_
    have htype : ∀ {x y : G} (hxy : x = y)
        (p1 : CombWalk G K (baseV0 (K := K)) (gActV x baseV0))
        (p2 : CombWalk G K (baseV0 (K := K)) (gActV y baseV0)),
        CombHomotopic (castWalk rfl (congrArg (fun g => gActV g baseV0) hxy) p1) p2 →
        HEq (Quotient.mk (homSetoid (K := K) baseV0 (gActV x baseV0)) p1)
            (Quotient.mk (homSetoid (K := K) baseV0 (gActV y baseV0)) p2) := by
      intro x y hxy p1 p2 hp; subst hxy; exact heq_of_eq (Quotient.sound hp)
    apply htype hmul_eq
    set k : K i := ⟨h⁻¹ * c, hk⟩
    have hhk : h * k.1 = c := by simp [k]
    have hstep1 :
        CombHomotopic
          (walkAppend (gActWalk h (basePath i))
            (.cons (⟨hne, c, hc1, hc2⟩ : CosetAdj (gActV h (baseV i)) v) γ'))
          (walkAppend (gActWalk h (kLoop i k))
            (castWalk (by rw [← gActV_mul, hhk]) rfl
              (walkAppend (gActWalk c (basePath v.1)) (castWalk hcj rfl γ')))) := by
      have hne' : i ≠ v.1 := hne
      have htri_c :
          CombHomotopic
            (walkAppend (gActWalk c (basePath (K := K) i))
              (.cons (gActAdj c (baseAdj hne')) .nil))
            (gActWalk c (basePath v.1)) := by
        simpa [gActWalk_append, gActWalk] using
          gActWalk_homotopic c (basePath_step_homotopic (K := K) hne')
      have hback_h :
          CombHomotopic
            (gActWalk h (basePath i))
            (walkAppend (gActWalk h (kLoop i k))
              (castWalk (by rw [← gActV_mul, hhk]) hci (gActWalk c (basePath i)))) := by
        dsimp only [kLoop]
        rw [gActWalk_append, walkAppend_assoc]
        conv_lhs => rw [← walkAppend_nil (gActWalk h (basePath i))]
        refine homotopic_append_right (gActWalk h (basePath i)) ?_
        have hback := gActWalk_homotopic c (homotopic_reverse_append (basePath (K := K) i))
        rw [gActWalk_append, gActWalk_reverse] at hback
        have he4' : gActV (K := K) c baseV0 = gActV h (gActV k.1 baseV0) := by
          rw [← gActV_mul, hhk]
        have hcast_eq :
            walkAppend
              (gActWalk h (castWalk (gActV_baseV_eq i k.2) rfl
                (gActWalk k.1 (walkReverse (basePath i)))))
              (castWalk he4' hci (gActWalk c (basePath i))) =
            castWalk hci hci
              (walkAppend (walkReverse (gActWalk c (basePath i))) (gActWalk c (basePath i))) := by
          rw [← gActWalk_reverse, gActWalk_castWalk, ← gActWalk_mul, castWalk_trans]
          rw [castWalk_gActWalk_eq hhk _ _ hci he4']
          exact castWalk_append hci he4' hci _ _
        rw [hcast_eq]
        have h2 := castWalk_homotopic hci hci (.symm hback)
        rw [gActWalk, castWalk_nil hci] at h2
        exact h2
      refine .trans (homotopic_append_left hback_h _) ?_
      rw [walkAppend_assoc]
      refine homotopic_append_right (gActWalk h (kLoop i k)) ?_
      have he4 : gActV (K := K) c baseV0 = gActV h (gActV k.1 baseV0) := by
        rw [← gActV_mul, hhk]
      have hmerge :
          walkAppend
            (castWalk he4 hci (gActWalk c (basePath i)))
            (.cons (⟨hne, c, hc1, hc2⟩ : CosetAdj (gActV h (baseV i)) v) γ') =
          castWalk he4 rfl
            (walkAppend
              (walkAppend (gActWalk c (basePath i)) (.cons (gActAdj c (baseAdj hne')) .nil))
              (castWalk hcj rfl γ')) := by
        rw [walkAppend_assoc]
        have hcons_eq :
            (.cons (⟨hne, c, hc1, hc2⟩ : CosetAdj (gActV h (baseV i)) v) γ') =
            castWalk hci rfl
              (walkAppend (.cons (gActAdj c (baseAdj hne')) .nil) (castWalk hcj rfl γ')) := by
          simp only [walkAppend]
          rw [castWalk_cons hci hcj.symm rfl, castWalk_trans, castWalk_refl]
        rw [hcons_eq, castWalk_append]
      rw [hmerge]
      exact castWalk_homotopic he4 rfl (homotopic_append_left htri_c _)
    have hstep2 := castWalk_homotopic
      (by rw [← gActV_mul, inv_mul_cancel, gActV_one])
      (by rw [← gActV_mul, hmul_eq])
      (gActWalk_homotopic h⁻¹ hstep1)
    have hrhs_eq :
        castWalk (by rw [← gActV_mul, inv_mul_cancel, gActV_one])
          (by rw [← gActV_mul, hmul_eq])
          (gActWalk h⁻¹ (walkAppend (gActWalk h (kLoop i k))
            (castWalk (by rw [← gActV_mul, hhk]) rfl
              (walkAppend (gActWalk c (basePath v.1)) (castWalk hcj rfl γ'))))) =
        walkAppend (kLoop i k)
          (castWalk rfl (gActV_mul k.1 (c⁻¹ * g) baseV0).symm
            (gActWalk k.1 (castWalk (by rw [← gActV_mul, inv_mul_cancel, gActV_one])
              (by rw [← gActV_mul])
              (gActWalk c⁻¹ (walkAppend (gActWalk c (basePath v.1)) (castWalk hcj rfl γ')))))) := by
      rw [gActWalk_append]
      set W := walkAppend (gActWalk c (basePath v.1)) (castWalk hcj rfl γ')
      have h1 : castWalk (by rw [← gActV_mul, inv_mul_cancel, gActV_one])
          (by rw [← gActV_mul, inv_mul_cancel, gActV_one])
          (gActWalk h⁻¹ (gActWalk h (kLoop i k))) = kLoop i k := by
        rw [← gActWalk_mul, castWalk_trans,
          castWalk_gActWalk_eq (inv_mul_cancel h) _ _ (gActV_one _) (gActV_one _),
          gActWalk_one]
      have h2 :
          castWalk (by rw [← gActV_mul, inv_mul_cancel, gActV_one])
            (by rw [← gActV_mul, hmul_eq])
            (gActWalk h⁻¹ (castWalk (by rw [← gActV_mul, hhk]) rfl W)) =
          castWalk rfl (gActV_mul k.1 (c⁻¹ * g) baseV0).symm
            (gActWalk k.1 (castWalk (by rw [← gActV_mul, inv_mul_cancel, gActV_one])
              (by rw [← gActV_mul]) (gActWalk c⁻¹ W))) := by
        have hk_c : h⁻¹ = k.1 * c⁻¹ := by simp [k, mul_assoc]
        rw [gActWalk_castWalk, gActWalk_castWalk, castWalk_trans, castWalk_trans,
          ← gActWalk_mul, castWalk_trans]
        exact castWalk_gActWalk_eq hk_c _ _ _ _ W
      rw [← castWalk_append
        (by rw [← gActV_mul, inv_mul_cancel, gActV_one])
        (by rw [← gActV_mul, inv_mul_cancel, gActV_one])
        (by rw [← gActV_mul, hmul_eq]), h1, h2]
    change CombHomotopic
      (castWalk rfl (congrArg (fun g => gActV g baseV0) hmul_eq)
        (castWalk (by rw [← gActV_mul, inv_mul_cancel, gActV_one]) (by rw [← gActV_mul])
          (gActWalk h⁻¹ (walkAppend (gActWalk h (basePath i))
            (castWalk rfl rfl (.cons (⟨hne, c, hc1, hc2⟩ : CosetAdj (gActV h (baseV i)) v) γ'))))))
      (walkAppend (kLoop i k)
        (castWalk rfl (gActV_mul k.1 (c⁻¹ * g) baseV0).symm
          (gActWalk k.1 (castWalk (by rw [← gActV_mul, inv_mul_cancel, gActV_one])
            (by rw [← gActV_mul])
            (gActWalk c⁻¹ (walkAppend (gActWalk c (basePath v.1)) (castWalk hcj rfl γ')))))))
    rw [← hrhs_eq, castWalk_refl, castWalk_trans]
    exact hstep2

private lemma cover_surj_aux (Φ : G →* CoverG G K)
    (hΦ : ∀ (i : Fin r) (x : K i), Φ x.1 = coverIncl i x)
    {u : CosetVertex G K} {g : G} (γ : CombWalk G K u (gActV g baseV0))
    (i : Fin r) (h : G) (hu : u = gActV h (baseV i)) :
    (⟨h⁻¹ * g, Quotient.mk _
      (castWalk (by rw [← gActV_mul, inv_mul_cancel, gActV_one])
        (by rw [← gActV_mul])
        (gActWalk h⁻¹ (walkAppend (gActWalk h (basePath i)) (castWalk hu rfl γ))))⟩ :
      CoverG G K) = Φ (h⁻¹ * g) :=
  cover_surj_aux_gen Φ hΦ γ g rfl i h hu

private lemma simplyConnected_of_amalgam (hU : IsAmalgamUniversal G K) :
    CombSimplyConnected G K := by
  have hgen := amalgam_closure_eq_top hU
  have hconn := connected_of_closure_eq_top hgen
  refine ⟨hconn, ?_⟩
  rcases hU (CoverG G K) coverIncl coverIncl_agree with ⟨Φ, hΦ, _⟩
  have hloop0 : ∀ p : CombWalk G K (baseV0 (K := K)) baseV0, CombHomotopic p .nil := by
    intro p
    have hsurj := cover_surj_aux Φ hΦ (castWalk rfl (gActV_one baseV0).symm p) 0 1
      (gActV_one baseV0).symm
    have h1eq : (1 : G)⁻¹ * 1 = 1 := by simp
    have hpair :
        (⟨(1 : G)⁻¹ * 1, Quotient.mk _
          (castWalk (by rw [← gActV_mul, inv_mul_cancel, gActV_one])
            (by rw [← gActV_mul])
            (gActWalk (1 : G)⁻¹ (walkAppend (gActWalk 1 (basePath 0))
              (castWalk (gActV_one baseV0).symm rfl (castWalk rfl (gActV_one baseV0).symm p)))))⟩ :
          CoverG G K) =
        (⟨1, Quotient.mk _ (castWalk rfl (gActV_one baseV0).symm .nil)⟩ : CoverG G K) := by
      rw [hsurj, h1eq, map_one]; rfl
    have hheq : HEq
        (Quotient.mk (homSetoid (K := K) baseV0 (gActV ((1 : G)⁻¹ * 1) baseV0))
          (castWalk (by rw [← gActV_mul, inv_mul_cancel, gActV_one])
            (by rw [← gActV_mul])
            (gActWalk (1 : G)⁻¹ (walkAppend (gActWalk 1 (basePath 0))
              (castWalk (gActV_one baseV0).symm rfl (castWalk rfl (gActV_one baseV0).symm p))))))
        (Quotient.mk (homSetoid (K := K) baseV0 (gActV 1 baseV0))
          (castWalk rfl (gActV_one baseV0).symm .nil)) :=
      (Sigma.ext_iff.mp hpair).2
    have hcast_eq :
        ∀ {x y : G} (hxy : x = y)
          (u : CombWalk G K baseV0 (gActV x baseV0))
          (v : CombWalk G K baseV0 (gActV y baseV0)),
          HEq (Quotient.mk (homSetoid (K := K) baseV0 (gActV x baseV0)) u)
              (Quotient.mk (homSetoid (K := K) baseV0 (gActV y baseV0)) v) →
          CombHomotopic (castWalk rfl (congrArg (fun g => gActV g baseV0) hxy) u) v := by
      intro x y hxy u v h
      subst hxy
      exact Quotient.exact (eq_of_heq h)
    have hhom := hcast_eq h1eq _ _ hheq
    have hlhs :
        castWalk rfl (congrArg (fun g => gActV (K := K) g baseV0) h1eq)
          (castWalk (by rw [← gActV_mul, inv_mul_cancel, gActV_one])
            (by rw [← gActV_mul])
            (gActWalk (1 : G)⁻¹ (walkAppend (gActWalk 1 (basePath 0))
              (castWalk (gActV_one baseV0).symm rfl (castWalk rfl (gActV_one baseV0).symm p))))) =
        castWalk rfl (gActV_one baseV0).symm p := by
      rw [basePath_zero, gActWalk, walkAppend, castWalk_trans, castWalk_trans, gActWalk_castWalk,
        castWalk_trans,
        castWalk_gActWalk_eq (inv_one : (1 : G)⁻¹ = 1) _ _ (gActV_one baseV0)
          ((gActV_one baseV0).trans (gActV_one baseV0).symm)]
      conv_rhs => rw [← gActWalk_one p]
      rw [castWalk_trans]
    rw [hlhs] at hhom
    have hhom' := castWalk_homotopic rfl (gActV_one baseV0) hhom
    rw [castWalk_trans, castWalk_refl, castWalk_trans, castWalk_refl] at hhom'
    exact hhom'
  intro u p
  rcases hconn baseV0 u with ⟨q⟩
  have hconj := hloop0 (walkAppend (walkAppend q p) (walkReverse q))
  -- Clean direct conjugation:
  have hstep1 : CombHomotopic p
      (walkAppend (walkAppend (walkReverse q) (walkAppend (walkAppend q p) (walkReverse q))) q) := by
    have hL : CombHomotopic (walkAppend (walkReverse q) q) .nil := homotopic_reverse_append q
    have hR : CombHomotopic (walkAppend (walkReverse q) q) .nil := homotopic_reverse_append q
    have hA : CombHomotopic
        (walkAppend (walkAppend (walkReverse q) (walkAppend (walkAppend q p) (walkReverse q))) q)
        (walkAppend (walkAppend (walkReverse q) q) (walkAppend p (walkAppend (walkReverse q) q))) := by
      simp only [walkAppend_assoc]
      exact .refl _
    have hB : CombHomotopic
        (walkAppend (walkAppend (walkReverse q) q) (walkAppend p (walkAppend (walkReverse q) q)))
        p := by
      refine .trans (homotopic_append hL (homotopic_append_right p hR)) ?_
      simp only [walkAppend, walkAppend_nil]
      exact .refl _
    exact .symm (.trans hA hB)
  have hstep2 : CombHomotopic
      (walkAppend (walkAppend (walkReverse q) (walkAppend (walkAppend q p) (walkReverse q))) q)
      .nil := by
    refine .trans (homotopic_append_left (homotopic_append_right (walkReverse q) hconj) q) ?_
    simp only [walkAppend_nil]
    exact homotopic_reverse_append q
  exact .trans hstep1 hstep2

end AmalgamToSC

-- ============================================================================
-- Section 2b: CombSimplyConnected G K → IsAmalgamUniversal G K
-- ============================================================================

section SCToAmalgam

variable {G : Type u} [Group G] {r : ℕ} [NeZero r] {K : Fin r → Subgroup G}

private noncomputable def vRep (u : CosetVertex G K) : G := by
  classical
  exact if u.2 = ((1 : G) : G ⧸ K u.1) then 1 else Quotient.out u.2

omit [NeZero r] in
private lemma vRep_spec (u : CosetVertex G K) : ((vRep u : G) : G ⧸ K u.1) = u.2 := by
  classical
  dsimp only [vRep]
  split_ifs with h
  · exact h.symm
  · exact Quotient.out_eq u.2

omit [NeZero r] in
private lemma vRep_baseV (i : Fin r) : vRep (baseV (K := K) i) = 1 := by
  classical
  simp [vRep, baseV]

omit [NeZero r] in
private lemma vRep_inv_mul_mem {u : CosetVertex G K} {g : G}
    (hg : (g : G ⧸ K u.1) = u.2) : (vRep u)⁻¹ * g ∈ K u.1 := by
  have h : ((vRep u : G) : G ⧸ K u.1) = (g : G ⧸ K u.1) := (vRep_spec u).trans hg.symm
  exact QuotientGroup.eq.mp h

omit [NeZero r] in
private lemma inv_mul_vRep_mem {u : CosetVertex G K} {g : G}
    (hg : (g : G ⧸ K u.1) = u.2) : g⁻¹ * vRep u ∈ K u.1 := by
  have h : (g : G ⧸ K u.1) = ((vRep u : G) : G ⧸ K u.1) := hg.trans (vRep_spec u).symm
  exact QuotientGroup.eq.mp h

section Cocycle

variable {H : Type u} [Group H] (φ : ∀ i : Fin r, K i →* H)

private noncomputable def edgeWeightAux (u v : CosetVertex G K) (g : G)
    (hu : (g : G ⧸ K u.1) = u.2) (hv : (g : G ⧸ K v.1) = v.2) : H :=
  φ u.1 ⟨(vRep u)⁻¹ * g, vRep_inv_mul_mem hu⟩ * φ v.1 ⟨g⁻¹ * vRep v, inv_mul_vRep_mem hv⟩

omit [NeZero r] in
private lemma edgeWeightAux_indep
    (hcompat : ∀ (i j : Fin r) (x : G) (hi : x ∈ K i) (hj : x ∈ K j), φ i ⟨x, hi⟩ = φ j ⟨x, hj⟩)
    (u v : CosetVertex G K) (g₁ g₂ : G)
    (hu1 : (g₁ : G ⧸ K u.1) = u.2) (hv1 : (g₁ : G ⧸ K v.1) = v.2)
    (hu2 : (g₂ : G ⧸ K u.1) = u.2) (hv2 : (g₂ : G ⧸ K v.1) = v.2) :
    edgeWeightAux φ u v g₁ hu1 hv1 = edgeWeightAux φ u v g₂ hu2 hv2 := by
  have hgu : g₁⁻¹ * g₂ ∈ K u.1 := QuotientGroup.eq.mp (hu1.trans hu2.symm)
  have hgv : g₁⁻¹ * g₂ ∈ K v.1 := QuotientGroup.eq.mp (hv1.trans hv2.symm)
  have h1 : (⟨(vRep u)⁻¹ * g₂, vRep_inv_mul_mem hu2⟩ : K u.1) =
      ⟨(vRep u)⁻¹ * g₁, vRep_inv_mul_mem hu1⟩ * ⟨g₁⁻¹ * g₂, hgu⟩ := by
    ext; simp only [Subgroup.coe_mul]; group
  have h2 : (⟨g₁⁻¹ * vRep v, inv_mul_vRep_mem hv1⟩ : K v.1) =
      ⟨g₁⁻¹ * g₂, hgv⟩ * ⟨g₂⁻¹ * vRep v, inv_mul_vRep_mem hv2⟩ := by
    ext; simp only [Subgroup.coe_mul]; group
  dsimp only [edgeWeightAux]
  rw [h1, h2, map_mul, map_mul, mul_assoc, hcompat u.1 v.1 (g₁⁻¹ * g₂) hgu hgv]

private noncomputable def edgeWeight {u v : CosetVertex G K} (h : CosetAdj u v) : H :=
  edgeWeightAux φ u v h.2.choose h.2.choose_spec.1 h.2.choose_spec.2

omit [NeZero r] in
private lemma edgeWeight_eq
    (hcompat : ∀ (i j : Fin r) (x : G) (hi : x ∈ K i) (hj : x ∈ K j), φ i ⟨x, hi⟩ = φ j ⟨x, hj⟩)
    {u v : CosetVertex G K} (h : CosetAdj u v) (g : G)
    (hu : (g : G ⧸ K u.1) = u.2) (hv : (g : G ⧸ K v.1) = v.2) :
    edgeWeight φ h = edgeWeightAux φ u v g hu hv :=
  edgeWeightAux_indep φ hcompat u v _ g _ _ hu hv

omit [NeZero r] in
private lemma edgeWeight_backtrack
    (hcompat : ∀ (i j : Fin r) (x : G) (hi : x ∈ K i) (hj : x ∈ K j), φ i ⟨x, hi⟩ = φ j ⟨x, hj⟩)
    {u v : CosetVertex G K} (h1 : CosetAdj u v) (h2 : CosetAdj v u) :
    edgeWeight φ h1 * edgeWeight φ h2 = 1 := by
  rcases h1.2 with ⟨g, hu, hv⟩
  rw [edgeWeight_eq φ hcompat h1 g hu hv, edgeWeight_eq φ hcompat h2 g hv hu]
  dsimp only [edgeWeightAux]
  have hm : (⟨g⁻¹ * vRep v, inv_mul_vRep_mem hv⟩ : K v.1) *
      ⟨(vRep v)⁻¹ * g, vRep_inv_mul_mem hv⟩ = 1 := by ext; simp only [Subgroup.coe_mul, Subgroup.coe_one]; group
  have hn : (⟨(vRep u)⁻¹ * g, vRep_inv_mul_mem hu⟩ : K u.1) *
      ⟨g⁻¹ * vRep u, inv_mul_vRep_mem hu⟩ = 1 := by ext; simp only [Subgroup.coe_mul, Subgroup.coe_one]; group
  calc
    φ u.1 ⟨(vRep u)⁻¹ * g, _⟩ * φ v.1 ⟨g⁻¹ * vRep v, _⟩ *
        (φ v.1 ⟨(vRep v)⁻¹ * g, _⟩ * φ u.1 ⟨g⁻¹ * vRep u, _⟩)
      = φ u.1 ⟨(vRep u)⁻¹ * g, _⟩ *
          (φ v.1 ⟨g⁻¹ * vRep v, _⟩ * φ v.1 ⟨(vRep v)⁻¹ * g, _⟩) *
          φ u.1 ⟨g⁻¹ * vRep u, _⟩ := by group
    _ = φ u.1 ⟨(vRep u)⁻¹ * g, _⟩ * φ u.1 ⟨g⁻¹ * vRep u, _⟩ := by
        rw [← map_mul, hm, map_one, mul_one]
    _ = 1 := by rw [← map_mul, hn, map_one]

omit [NeZero r] in
private lemma edgeWeight_tri
    (hcompat : ∀ (i j : Fin r) (x : G) (hi : x ∈ K i) (hj : x ∈ K j), φ i ⟨x, hi⟩ = φ j ⟨x, hj⟩)
    {u v w : CosetVertex G K}
    (h1 : CosetAdj u v) (h2 : CosetAdj v w) (h3 : CosetAdj u w) (ht : CosetTri u v w) :
    edgeWeight φ h1 * edgeWeight φ h2 = edgeWeight φ h3 := by
  rcases ht.2.2.2 with ⟨g, hu, hv, hw⟩
  rw [edgeWeight_eq φ hcompat h1 g hu hv,
      edgeWeight_eq φ hcompat h2 g hv hw,
      edgeWeight_eq φ hcompat h3 g hu hw]
  dsimp only [edgeWeightAux]
  have hm : (⟨g⁻¹ * vRep v, inv_mul_vRep_mem hv⟩ : K v.1) *
      ⟨(vRep v)⁻¹ * g, vRep_inv_mul_mem hv⟩ = 1 := by ext; simp only [Subgroup.coe_mul, Subgroup.coe_one]; group
  calc
    φ u.1 ⟨(vRep u)⁻¹ * g, _⟩ * φ v.1 ⟨g⁻¹ * vRep v, _⟩ *
        (φ v.1 ⟨(vRep v)⁻¹ * g, _⟩ * φ w.1 ⟨g⁻¹ * vRep w, _⟩)
      = φ u.1 ⟨(vRep u)⁻¹ * g, _⟩ *
          (φ v.1 ⟨g⁻¹ * vRep v, _⟩ * φ v.1 ⟨(vRep v)⁻¹ * g, _⟩) *
          φ w.1 ⟨g⁻¹ * vRep w, _⟩ := by group
    _ = φ u.1 ⟨(vRep u)⁻¹ * g, _⟩ * φ w.1 ⟨g⁻¹ * vRep w, _⟩ := by
        rw [← map_mul, hm, map_one, mul_one]

private noncomputable def walkWeight {u v : CosetVertex G K} : CombWalk G K u v → H
  | .nil => 1
  | .cons h p => edgeWeight φ h * walkWeight p

omit [NeZero r] in
private lemma walkWeight_castWalk {u u' v v' : CosetVertex G K}
    (hu : u = u') (hv : v = v') (p : CombWalk G K u v) :
    walkWeight φ (castWalk hu hv p) = walkWeight φ p := by
  subst hu; subst hv; rfl

omit [NeZero r] in
private lemma walkWeight_append {u v w : CosetVertex G K}
    (p : CombWalk G K u v) (q : CombWalk G K v w) :
    walkWeight φ (walkAppend p q) = walkWeight φ p * walkWeight φ q := by
  induction p with
  | nil => simp [walkAppend, walkWeight]
  | cons h p ih => simp [walkAppend, walkWeight, ih, mul_assoc]

omit [NeZero r] in
private lemma walkWeight_homotopic
    (hcompat : ∀ (i j : Fin r) (x : G) (hi : x ∈ K i) (hj : x ∈ K j), φ i ⟨x, hi⟩ = φ j ⟨x, hj⟩)
    {u v : CosetVertex G K}
    {p q : CombWalk G K u v} (hpq : CombHomotopic p q) :
    walkWeight φ p = walkWeight φ q := by
  induction hpq with
  | refl _ => rfl
  | symm _ ih => exact ih.symm
  | trans _ _ ih1 ih2 => exact ih1.trans ih2
  | cons_congr h _ ih => simp [walkWeight, ih]
  | backtrack h1 h2 p =>
    simp only [walkWeight, ← mul_assoc, edgeWeight_backtrack φ hcompat h1 h2, one_mul]
  | tri h1 h2 h3 ht p =>
    simp only [walkWeight, ← mul_assoc, edgeWeight_tri φ hcompat h1 h2 h3 ht]

omit [NeZero r] in
private lemma cocycle_mem (a : G) (u : CosetVertex G K) :
    (vRep (gActV a u))⁻¹ * (a * vRep u) ∈ K u.1 := by
  apply vRep_inv_mul_mem (u := gActV a u)
  change ((a * vRep u : G) : G ⧸ K u.1) = gActQ a u.2
  rw [← gActQ_mk, vRep_spec u]

private noncomputable def cocycle (a : G) (u : CosetVertex G K) : H :=
  φ u.1 ⟨(vRep (gActV a u))⁻¹ * (a * vRep u), cocycle_mem a u⟩

omit [NeZero r] in
private lemma walkWeight_gAct
    (hcompat : ∀ (i j : Fin r) (x : G) (hi : x ∈ K i) (hj : x ∈ K j), φ i ⟨x, hi⟩ = φ j ⟨x, hj⟩)
    (a : G) {u v : CosetVertex G K} (p : CombWalk G K u v) :
    walkWeight φ (gActWalk a p) = cocycle φ a u * walkWeight φ p * (cocycle φ a v)⁻¹ := by
  induction p with
  | nil => simp [gActWalk, walkWeight]
  | @cons u v w h p ih =>
    simp only [gActWalk, walkWeight, ih]
    rcases h.2 with ⟨g, hu, hv⟩
    have hau : ((a * g : G) : G ⧸ K u.1) = (gActV a u).2 := by
      change ((a * g : G) : G ⧸ K u.1) = gActQ a u.2; rw [← gActQ_mk, hu]
    have hav : ((a * g : G) : G ⧸ K v.1) = (gActV a v).2 := by
      change ((a * g : G) : G ⧸ K v.1) = gActQ a v.2; rw [← gActQ_mk, hv]
    rw [edgeWeight_eq φ hcompat h g hu hv, edgeWeight_eq φ hcompat (gActAdj a h) (a * g) hau hav]
    dsimp only [edgeWeightAux, cocycle]
    have h1 : (⟨(vRep (gActV a u))⁻¹ * (a * g), vRep_inv_mul_mem (u := gActV a u) hau⟩ : K u.1) =
        ⟨(vRep (gActV a u))⁻¹ * (a * vRep u), cocycle_mem a u⟩ *
          ⟨(vRep u)⁻¹ * g, vRep_inv_mul_mem hu⟩ := by ext; simp only [Subgroup.coe_mul]; group
    have h2 : (⟨(a * g)⁻¹ * vRep (gActV a v), inv_mul_vRep_mem (u := gActV a v) hav⟩ : K v.1) =
        ⟨g⁻¹ * vRep v, inv_mul_vRep_mem hv⟩ *
          (⟨(vRep (gActV a v))⁻¹ * (a * vRep v), cocycle_mem a v⟩)⁻¹ := by ext; simp only [Subgroup.coe_mul, InvMemClass.coe_inv]; group
    change φ u.1 ⟨(vRep (gActV a u))⁻¹ * (a * g), _⟩ * φ v.1 ⟨(a * g)⁻¹ * vRep (gActV a v), _⟩ * _ = _
    rw [h1, h2, map_mul, map_mul, map_inv]
    group

omit [NeZero r] in
private lemma walkWeight_eq_of_hom
    (hcompat : ∀ (i j : Fin r) (x : G) (hi : x ∈ K i) (hj : x ∈ K j), φ i ⟨x, hi⟩ = φ j ⟨x, hj⟩)
    (Ψ : G →* H) (hΨ : ∀ (i : Fin r) (x : K i), Ψ x.1 = φ i x)
    {u v : CosetVertex G K} (p : CombWalk G K u v) :
    walkWeight φ p = (Ψ (vRep u))⁻¹ * Ψ (vRep v) := by
  induction p with
  | nil => simp [walkWeight]
  | @cons u v w h p ih =>
    simp only [walkWeight, ih]
    rcases h.2 with ⟨g, hu, hv⟩
    rw [edgeWeight_eq φ hcompat h g hu hv]
    dsimp only [edgeWeightAux]
    rw [← hΨ u.1 _, ← hΨ v.1 _]
    simp only [map_mul, map_inv]
    group

end Cocycle

private lemma amalgam_of_simplyConnected (hSC : CombSimplyConnected G K) :
    IsAmalgamUniversal G K := by
  intro H _ φ hcompat
  have hpath : ∀ g : G, CombWalk G K (baseV0 (K := K)) (gActV g baseV0) :=
    fun g => (hSC.1 baseV0 (gActV g baseV0)).some
  have hall_eq : ∀ {u v : CosetVertex G K} (p q : CombWalk G K u v),
      CombHomotopic p q := by
    intro u v p q
    have hloop := hSC.2 u (walkAppend p (walkReverse q))
    have h1 : CombHomotopic p (walkAppend (walkAppend p (walkReverse q)) q) := by
      rw [walkAppend_assoc]
      exact .symm (by simpa [walkAppend_nil] using
        homotopic_append_right p (homotopic_reverse_append q))
    have h2 : CombHomotopic (walkAppend (walkAppend p (walkReverse q)) q) q := by
      simpa [walkAppend] using homotopic_append_left hloop q
    exact .trans h1 h2
  let Φfun : G → H := fun g => walkWeight φ (hpath g) * cocycle φ g baseV0
  have hΦ_indep : ∀ (g : G) (p : CombWalk G K (baseV0 (K := K)) (gActV g baseV0)),
      Φfun g = walkWeight φ p * cocycle φ g baseV0 := by
    intro g p
    dsimp only [Φfun]
    rw [walkWeight_homotopic φ hcompat (hall_eq (hpath g) p)]
  let Φ : G →* H :=
    { toFun := Φfun
      map_one' := by
        rw [hΦ_indep 1 (castWalk rfl (gActV_one baseV0).symm .nil)]
        have h0 := gActV_one (K := K) baseV0
        have hw : walkWeight φ (castWalk rfl h0.symm (.nil : CombWalk G K baseV0 baseV0)) = 1 :=
          walkWeight_castWalk φ rfl h0.symm .nil
        rw [hw, one_mul]
        dsimp only [cocycle]
        have h1 : (⟨(vRep (gActV 1 baseV0))⁻¹ * (1 * vRep baseV0), cocycle_mem 1 baseV0⟩ : K baseV0.1) =
            1 := by
          ext; simp [gActV_one]
        rw [h1, map_one]
      map_mul' := fun g1 g2 => by
        let p12 : CombWalk G K (baseV0 (K := K)) (gActV (g1 * g2) baseV0) :=
          walkAppend (hpath g1) (castWalk rfl (gActV_mul g1 g2 baseV0).symm (gActWalk g1 (hpath g2)))
        rw [hΦ_indep (g1 * g2) p12]
        dsimp only [p12]
        rw [walkWeight_append]
        have hcast :
            walkWeight φ (castWalk rfl (gActV_mul g1 g2 baseV0).symm (gActWalk g1 (hpath g2))) =
              walkWeight φ (gActWalk g1 (hpath g2)) :=
          walkWeight_castWalk φ rfl (gActV_mul g1 g2 baseV0).symm (gActWalk g1 (hpath g2))
        rw [hcast, walkWeight_gAct φ hcompat g1 (hpath g2)]
        have hcoc : (cocycle φ g1 (gActV g2 baseV0))⁻¹ * cocycle φ (g1 * g2) baseV0 =
            cocycle φ g2 baseV0 := by
          dsimp only [cocycle, gActV, baseV0, baseV]
          rw [← map_inv, ← map_mul]
          congr 1; ext
          simp only [Subgroup.coe_mul, InvMemClass.coe_inv, gActQ_mul]
          group
        dsimp only [Φfun]
        calc
          walkWeight φ (hpath g1) *
              (cocycle φ g1 baseV0 * walkWeight φ (hpath g2) *
                (cocycle φ g1 (gActV g2 baseV0))⁻¹) * cocycle φ (g1 * g2) baseV0
            = walkWeight φ (hpath g1) * cocycle φ g1 baseV0 *
                (walkWeight φ (hpath g2) *
                  ((cocycle φ g1 (gActV g2 baseV0))⁻¹ * cocycle φ (g1 * g2) baseV0)) := by group
          _ = walkWeight φ (hpath g1) * cocycle φ g1 baseV0 *
                (walkWeight φ (hpath g2) * cocycle φ g2 baseV0) := by rw [hcoc] }
  refine ⟨Φ, ?_, ?_⟩
  · intro i x
    change Φfun x.1 = φ i x
    rw [hΦ_indep x.1 (kLoop i x)]
    by_cases hi : (0 : Fin r) = i
    · subst hi
      simp only [kLoop, basePath_zero, walkReverse, walkAppend]
      have hw : walkWeight φ
          (castWalk (gActV_baseV_eq 0 x.2) rfl (gActWalk x.1 (CombWalk.nil (u := baseV0)))) = 1 :=
        walkWeight_castWalk φ (gActV_baseV_eq 0 x.2) rfl _
      rw [hw, one_mul]
      dsimp only [cocycle]
      congr 1; ext
      simp [gActV_baseV_eq 0 x.2, vRep_baseV]
    · dsimp only [kLoop]
      rw [walkWeight_append, basePath_ne_zero hi]
      have hw1 : walkWeight φ (.cons (baseAdj hi) .nil) = 1 := by
        simp only [walkWeight, mul_one]
        rw [edgeWeight_eq φ hcompat (baseAdj hi) 1 rfl rfl]
        dsimp only [edgeWeightAux]
        have h1 : (⟨(vRep (baseV (K := K) 0))⁻¹ * 1, vRep_inv_mul_mem (u := baseV 0) rfl⟩ : K (baseV 0).1) = 1 := by
          ext; simp [vRep_baseV]
        have h2 : (⟨1⁻¹ * vRep (baseV i), inv_mul_vRep_mem (u := baseV i) rfl⟩ : K (baseV i).1) = 1 := by
          ext; simp [vRep_baseV]
        rw [h1, h2, map_one, map_one, mul_one]
      rw [hw1, one_mul]
      have hrev : walkReverse (basePath (K := K) i) =
          .cons (cosetAdj_symm (baseAdj hi)) .nil := by
        simp [basePath_ne_zero hi, walkReverse, walkAppend]
      have hx0 : ((x.1 : G) : G ⧸ K 0) = (gActV (K := K) x.1 baseV0).2 := by
        change ((x.1 : G) : G ⧸ K 0) = gActQ x.1 ((1 : G) : G ⧸ K 0)
        rw [gActQ_mk, mul_one]
      have hxi_base : ((x.1 : G) : G ⧸ K i) = (baseV (K := K) i).2 := by
        change ((x.1 : G) : G ⧸ K i) = ((1 : G) : G ⧸ K i)
        rw [QuotientGroup.eq]
        simp [(K i).inv_mem x.2]
      have hw2 :
          walkWeight φ (castWalk (gActV_baseV_eq i x.2) rfl
              (gActWalk x.1 (walkReverse (basePath i)))) =
            edgeWeightAux φ (baseV i) (gActV x.1 baseV0) x.1 hxi_base hx0 := by
        have h1 := gActV_baseV_eq (K := K) i x.2
        have hcast :
            walkWeight φ (castWalk h1 rfl (gActWalk x.1 (walkReverse (basePath i)))) =
              walkWeight φ (gActWalk x.1 (walkReverse (basePath i))) :=
          walkWeight_castWalk φ h1 rfl _
        rw [hcast, hrev]
        simp only [gActWalk, walkWeight, mul_one]
        have hxi : ((x.1 : G) : G ⧸ K i) = (gActV (K := K) x.1 (baseV i)).2 := by
          change ((x.1 : G) : G ⧸ K i) = gActQ x.1 ((1 : G) : G ⧸ K i)
          rw [gActQ_mk, mul_one]
        rw [edgeWeight_eq φ hcompat (gActAdj x.1 (cosetAdj_symm (baseAdj hi))) x.1 hxi hx0]
        dsimp only [edgeWeightAux]
        congr 1
        · congr 1; ext; simp [h1]
      rw [← basePath_ne_zero hi, hw2]
      dsimp only [edgeWeightAux, cocycle]
      change φ i ⟨(vRep (baseV i))⁻¹ * x.1, vRep_inv_mul_mem (u := baseV i) hxi_base⟩ *
          φ 0 ⟨x.1⁻¹ * vRep (gActV x.1 baseV0), inv_mul_vRep_mem (u := gActV x.1 baseV0) hx0⟩ *
          φ 0 ⟨(vRep (gActV x.1 baseV0))⁻¹ * (x.1 * vRep baseV0), cocycle_mem x.1 baseV0⟩ = φ i x
      have h0 : (⟨x.1⁻¹ * vRep (gActV x.1 baseV0), inv_mul_vRep_mem (u := gActV x.1 baseV0) hx0⟩ : K 0) *
          ⟨(vRep (gActV x.1 baseV0))⁻¹ * (x.1 * vRep baseV0), cocycle_mem x.1 baseV0⟩ = 1 := by
        ext; simp only [Subgroup.coe_mul, Subgroup.coe_one, vRep_baseV, mul_one]; group
      have hi' : (⟨(vRep (baseV i))⁻¹ * x.1, vRep_inv_mul_mem (u := baseV i) hxi_base⟩ : K i) = x := by
        ext; simp only [vRep_baseV, inv_one, one_mul]
      rw [mul_assoc, ← map_mul, h0, map_one, mul_one, hi']
  · intro Ψ hΨ
    ext g
    change Ψ g = Φfun g
    dsimp only [Φfun]
    rw [walkWeight_eq_of_hom φ hcompat Ψ hΨ (hpath g)]
    dsimp only [cocycle, baseV0, baseV]
    rw [← hΨ 0 _]
    have h1 : vRep (K := K) ⟨0, ((1 : G) : G ⧸ K 0)⟩ = 1 := vRep_baseV 0
    simp [h1]

end SCToAmalgam

-- ============================================================================
-- Section 3: Purely Combinatorial Hurewicz (H_1(X; F_2) = 0)
-- ============================================================================

section CombHurewicz

variable {G : Type u} [Group G] {r : ℕ} {K : Fin r → Subgroup G}
variable [Fintype (CosetEdge G K)] [Fintype (CosetTriangle G K)] [DecidableEq (CosetVertex G K)]

private def mkEdge {u v : CosetVertex G K} (h : CosetAdj u v) : CosetEdge G K :=
  if hlt : u.1 < v.1 then
    ⟨(u, v), hlt, h⟩
  else
    ⟨(v, u), lt_of_le_of_ne (le_of_not_gt hlt) h.1.symm, cosetAdj_symm h⟩

omit [Fintype (CosetEdge G K)] [Fintype (CosetTriangle G K)] [DecidableEq (CosetVertex G K)] in
private lemma mkEdge_symm {u v : CosetVertex G K} (h1 : CosetAdj u v) (h2 : CosetAdj v u) :
    mkEdge h1 = mkEdge h2 := by
  dsimp only [mkEdge]
  by_cases hlt : u.1 < v.1
  · have hnot : ¬ v.1 < u.1 := not_lt_of_gt hlt
    simp [hlt, hnot]
  · have hlt' : v.1 < u.1 := lt_of_le_of_ne (le_of_not_gt hlt) h1.1.symm
    simp [hlt, hlt']

private def singleEdge (e : CosetEdge G K) : CosetEdge G K → ZMod 2 :=
  fun e' => if e' = e then 1 else 0

private def walkChain {u v : CosetVertex G K} : CombWalk G K u v → (CosetEdge G K → ZMod 2)
  | .nil => 0
  | .cons h p => fun e => singleEdge (mkEdge h) e + walkChain p e

omit [Fintype (CosetTriangle G K)] in
private lemma boundary1_singleEdge (e : CosetEdge G K) (v : CosetVertex G K) :
    boundary1 (singleEdge e) v =
      (if v = e.1.1 then 1 else 0) + (if v = e.1.2 then 1 else 0) := by
  simp only [boundary1, singleEdge]
  have hne : e.1.1 ≠ e.1.2 := fun h => ne_of_lt e.2.1 (congrArg Sigma.fst h)
  have hsum : (∑ e' : CosetEdge G K, if e'.1.1 = v ∨ e'.1.2 = v then
      (if e' = e then (1 : ZMod 2) else 0) else 0) =
      if e.1.1 = v ∨ e.1.2 = v then 1 else 0 := by
    rw [Finset.sum_eq_single e]
    · simp
    · intro b _ hbe; simp [hbe]
    · intro h; exact absurd (Finset.mem_univ e) h
  rw [hsum]
  by_cases h1 : v = e.1.1
  · subst h1; simp [hne]
  · by_cases h2 : v = e.1.2
    · subst h2; simp [h1]
    · simp [Ne.symm h1, Ne.symm h2, h1, h2]

omit [Fintype (CosetTriangle G K)] in
private lemma boundary1_singleEdge_mkEdge {u v : CosetVertex G K} (h : CosetAdj u v)
    (x : CosetVertex G K) :
    boundary1 (singleEdge (mkEdge h)) x = (if x = u then 1 else 0) + (if x = v then 1 else 0) := by
  rw [boundary1_singleEdge]
  dsimp only [mkEdge]
  by_cases hlt : u.1 < v.1
  · simp [hlt]
  · simp [hlt, add_comm]

omit [Fintype (CosetTriangle G K)] in
private lemma boundary1_walkChain {u v : CosetVertex G K} (p : CombWalk G K u v)
    (x : CosetVertex G K) :
    boundary1 (walkChain p) x = (if x = u then 1 else 0) + (if x = v then 1 else 0) := by
  induction p with
  | nil =>
    simp [walkChain, boundary1, zmod2_add_self]
  | @cons u v w h p ih =>
    simp only [walkChain]
    rw [boundary1_add]; dsimp only; rw [boundary1_singleEdge_mkEdge h, ih]
    rw [add_assoc, ← add_assoc (if x = v then (1 : ZMod 2) else 0), zmod2_add_self, zero_add]

omit [Fintype (CosetTriangle G K)] in
private lemma boundary1_walkChain_loop {u : CosetVertex G K} (p : CombWalk G K u u) :
    boundary1 (walkChain p) = 0 := by
  funext x
  rw [boundary1_walkChain, zmod2_add_self]
  rfl

-- Boundary of a single triangle equals sum of its three edges
private def singleTri (t : CosetTriangle G K) : CosetTriangle G K → ZMod 2 :=
  fun t' => if t' = t then 1 else 0

omit [Fintype (CosetEdge G K)] in
private lemma boundary2_singleTri {a b c : CosetVertex G K}
    (hab : a.1 < b.1) (hbc : b.1 < c.1) (ht : CosetTri a b c) :
    let t : CosetTriangle G K := ⟨(a, b, c), hab, hbc, ht⟩
    let e12 : CosetEdge G K := ⟨(a, b), hab, ht.1, let ⟨g, h1, h2, _⟩ := ht.2.2.2; ⟨g, h1, h2⟩⟩
    let e13 : CosetEdge G K := ⟨(a, c), lt_trans hab hbc, ht.2.2.1,
      let ⟨g, h1, _, h3⟩ := ht.2.2.2; ⟨g, h1, h3⟩⟩
    let e23 : CosetEdge G K := ⟨(b, c), hbc, ht.2.1, let ⟨g, _, h2, h3⟩ := ht.2.2.2; ⟨g, h2, h3⟩⟩
    boundary2 (singleTri t) = fun e => singleEdge e12 e + singleEdge e13 e + singleEdge e23 e := by
  intro t e12 e13 e23
  funext e
  simp only [boundary2, singleTri, singleEdge]
  have hsum : (∑ t' : CosetTriangle G K,
      if (e.1.1 = t'.1.1 ∧ e.1.2 = t'.1.2.1) ∨
         (e.1.1 = t'.1.1 ∧ e.1.2 = t'.1.2.2) ∨
         (e.1.1 = t'.1.2.1 ∧ e.1.2 = t'.1.2.2)
      then (if t' = t then (1 : ZMod 2) else 0) else 0) =
      if (e.1.1 = a ∧ e.1.2 = b) ∨ (e.1.1 = a ∧ e.1.2 = c) ∨ (e.1.1 = b ∧ e.1.2 = c)
      then 1 else 0 := by
    rw [Finset.sum_eq_single t]
    · simp [t]
    · intro x _ hxt; simp [hxt]
    · intro h; exact absurd (Finset.mem_univ t) h
  rw [hsum]
  have hab_ne : a ≠ b := fun h => ne_of_lt hab (congrArg Sigma.fst h)
  have hbc_ne : b ≠ c := fun h => ne_of_lt hbc (congrArg Sigma.fst h)
  have hac_ne : a ≠ c := fun h => ne_of_lt (lt_trans hab hbc) (congrArg Sigma.fst h)
  have he12_13 : e12 ≠ e13 := fun h => hbc_ne (congrArg (fun x => x.1.2) h)
  have he12_23 : e12 ≠ e23 := fun h => hab_ne (congrArg (fun x => x.1.1) h)
  have he13_23 : e13 ≠ e23 := fun h => hab_ne (congrArg (fun x => x.1.1) h)
  by_cases h1 : e = e12
  · subst h1; simp [he12_13, he12_23, e12]
  · by_cases h2 : e = e13
    · subst h2; simp [h1, he13_23, e13]
    · by_cases h3 : e = e23
      · subst h3; simp [h1, h2, e23]
      · rw [if_neg, if_neg h1, if_neg h2, if_neg h3]
        · rfl
        · rintro (⟨ha, hb⟩ | ⟨ha, hc⟩ | ⟨hb, hc⟩)
          · exact h1 (Subtype.ext (Prod.ext ha hb))
          · exact h2 (Subtype.ext (Prod.ext ha hc))
          · exact h3 (Subtype.ext (Prod.ext hb hc))

omit [Fintype (CosetEdge G K)] in
private lemma exists_boundary2_of_tri {u v w : CosetVertex G K}
    (h1 : CosetAdj u v) (h2 : CosetAdj v w) (h3 : CosetAdj u w) (ht : CosetTri u v w) :
    ∃ τ : CosetTriangle G K → ZMod 2,
      boundary2 τ = fun e => singleEdge (mkEdge h1) e + singleEdge (mkEdge h2) e +
        singleEdge (mkEdge h3) e := by
  -- Sort the three vertices u, v, w by their Fin r index
  have htri_symm : ∀ {x y z : CosetVertex G K},
      CosetTri x y z → x.1 < y.1 → y.1 < z.1 →
      ∀ (e1 e2 e3 : CosetEdge G K),
        ((e1.1 = (x, y) ∨ e2.1 = (x, y) ∨ e3.1 = (x, y)) ∧
         (e1.1 = (x, z) ∨ e2.1 = (x, z) ∨ e3.1 = (x, z)) ∧
         (e1.1 = (y, z) ∨ e2.1 = (y, z) ∨ e3.1 = (y, z))) →
        ∃ τ : CosetTriangle G K → ZMod 2,
          boundary2 τ = fun e => singleEdge e1 e + singleEdge e2 e + singleEdge e3 e := by
    intro x y z htxyz hxy hyz e1 e2 e3 ⟨hm1, hm2, hm3⟩
    let t : CosetTriangle G K := ⟨(x, y, z), hxy, hyz, htxyz⟩
    refine ⟨singleTri t, ?_⟩
    rw [boundary2_singleTri hxy hyz htxyz]
    set a12 : CosetEdge G K := ⟨(x, y), hxy, htxyz.1, let ⟨g, h1, h2, _⟩ := htxyz.2.2.2; ⟨g, h1, h2⟩⟩
    set a13 : CosetEdge G K := ⟨(x, z), lt_trans hxy hyz, htxyz.2.2.1,
      let ⟨g, h1, _, h3⟩ := htxyz.2.2.2; ⟨g, h1, h3⟩⟩
    set a23 : CosetEdge G K := ⟨(y, z), hyz, htxyz.2.1, let ⟨g, _, h2, h3⟩ := htxyz.2.2.2; ⟨g, h2, h3⟩⟩
    have ha12 : e1 = a12 ∨ e2 = a12 ∨ e3 = a12 := by
      rcases hm1 with h | h | h
      · exact Or.inl (Subtype.ext h)
      · exact Or.inr (Or.inl (Subtype.ext h))
      · exact Or.inr (Or.inr (Subtype.ext h))
    have ha13 : e1 = a13 ∨ e2 = a13 ∨ e3 = a13 := by
      rcases hm2 with h | h | h
      · exact Or.inl (Subtype.ext h)
      · exact Or.inr (Or.inl (Subtype.ext h))
      · exact Or.inr (Or.inr (Subtype.ext h))
    have ha23 : e1 = a23 ∨ e2 = a23 ∨ e3 = a23 := by
      rcases hm3 with h | h | h
      · exact Or.inl (Subtype.ext h)
      · exact Or.inr (Or.inl (Subtype.ext h))
      · exact Or.inr (Or.inr (Subtype.ext h))
    have h12_13 : a12 ≠ a13 := fun h => ne_of_lt hyz (congrArg (fun e => e.1.2.1) h)
    have h12_23 : a12 ≠ a23 := fun h => ne_of_lt hxy (congrArg (fun e => e.1.1.1) h)
    have h13_23 : a13 ≠ a23 := fun h => ne_of_lt hxy (congrArg (fun e => e.1.1.1) h)
    rcases ha12 with rfl | rfl | rfl <;>
      rcases ha13 with h | h | h <;>
      rcases ha23 with h' | h' | h'
    all_goals
      try exact absurd h h12_13
      try exact absurd h.symm h12_13
      try exact absurd h' h12_23
      try exact absurd h'.symm h12_23
      try exact absurd (h.symm.trans h') h13_23
      try exact absurd (h'.symm.trans h) h13_23
    all_goals
      try subst h
      try subst h'
      funext e; ring
  -- Now dispatch the 6 orderings of (u.1, v.1, w.1)
  rcases ht with ⟨huv, hvw, huw, g, hgu, hgv, hgw⟩
  rcases lt_or_gt_of_ne huv with h1lt | h1gt <;>
    rcases lt_or_gt_of_ne hvw with h2lt | h2gt <;>
    rcases lt_or_gt_of_ne huw with h3lt | h3gt
  · -- u < v < w
    refine htri_symm ⟨huv, hvw, huw, g, hgu, hgv, hgw⟩ h1lt h2lt (mkEdge h1) (mkEdge h2) (mkEdge h3) ?_
    simp [mkEdge, h1lt, h2lt, h3lt]
  · exact absurd (lt_trans h1lt h2lt) (not_lt_of_gt h3gt)
  · -- u < w < v
    refine htri_symm ⟨huw, hvw.symm, huv, g, hgu, hgw, hgv⟩ h3lt h2gt (mkEdge h1) (mkEdge h2) (mkEdge h3) ?_
    simp [mkEdge, h1lt, not_lt_of_gt h2gt, h3lt]
  · -- w < u < v
    refine htri_symm ⟨huw.symm, huv, hvw.symm, g, hgw, hgu, hgv⟩ h3gt h1lt (mkEdge h1) (mkEdge h2) (mkEdge h3) ?_
    simp [mkEdge, h1lt, not_lt_of_gt h2gt, not_lt_of_gt h3gt]
  · -- v < u < w
    refine htri_symm ⟨huv.symm, huw, hvw, g, hgv, hgu, hgw⟩ h1gt h3lt (mkEdge h1) (mkEdge h2) (mkEdge h3) ?_
    simp [mkEdge, not_lt_of_gt h1gt, h2lt, h3lt]
  · -- v < w < u
    refine htri_symm ⟨hvw, huw.symm, huv.symm, g, hgv, hgw, hgu⟩ h2lt h3gt (mkEdge h1) (mkEdge h2) (mkEdge h3) ?_
    simp [mkEdge, not_lt_of_gt h1gt, h2lt, not_lt_of_gt h3gt]
  · exact absurd (lt_trans h2gt h1gt) (not_lt_of_gt h3lt)
  · -- w < v < u
    refine htri_symm ⟨hvw.symm, huv.symm, huw.symm, g, hgw, hgv, hgu⟩ h2gt h1gt (mkEdge h1) (mkEdge h2) (mkEdge h3) ?_
    simp [mkEdge, not_lt_of_gt h1gt, not_lt_of_gt h2gt, not_lt_of_gt h3gt]

omit [Fintype (CosetEdge G K)] in
private lemma walkChain_homotopic {u v : CosetVertex G K}
    {p q : CombWalk G K u v} (hpq : CombHomotopic p q) :
    ∃ τ : CosetTriangle G K → ZMod 2,
      walkChain p = fun e => walkChain q e + boundary2 τ e := by
  induction hpq with
  | refl p =>
    refine ⟨0, ?_⟩
    funext e; simp [boundary2_zero]
  | symm _ ih =>
    rcases ih with ⟨τ, hτ⟩
    refine ⟨τ, ?_⟩
    funext e
    have he := congrFun hτ e
    rw [he, add_assoc, zmod2_add_self, add_zero]
  | trans _ _ ih1 ih2 =>
    rcases ih1 with ⟨τ1, hτ1⟩
    rcases ih2 with ⟨τ2, hτ2⟩
    refine ⟨fun t => τ1 t + τ2 t, ?_⟩
    funext e
    rw [congrFun hτ1 e, congrFun hτ2 e, boundary2_add]
    ring
  | cons_congr h _ ih =>
    rcases ih with ⟨τ, hτ⟩
    refine ⟨τ, ?_⟩
    funext e
    simp only [walkChain, congrFun hτ e]
    ring
  | backtrack h1 h2 p =>
    refine ⟨0, ?_⟩
    funext e
    simp only [walkChain, boundary2_zero, Pi.zero_apply, add_zero, mkEdge_symm h1 h2]
    rw [← add_assoc, zmod2_add_self, zero_add]
  | tri h1 h2 h3 ht p =>
    rcases exists_boundary2_of_tri h1 h2 h3 ht with ⟨τ, hτ⟩
    refine ⟨τ, ?_⟩
    funext e
    simp only [walkChain, congrFun hτ e]
    have hself := zmod2_add_self (singleEdge (mkEdge h3) e)
    calc
      singleEdge (mkEdge h1) e + (singleEdge (mkEdge h2) e + walkChain p e)
        = (singleEdge (mkEdge h3) e + singleEdge (mkEdge h3) e) +
            (singleEdge (mkEdge h1) e + singleEdge (mkEdge h2) e + walkChain p e) := by
          rw [hself, zero_add]; ring
      _ = singleEdge (mkEdge h3) e + walkChain p e +
            (singleEdge (mkEdge h1) e + singleEdge (mkEdge h2) e + singleEdge (mkEdge h3) e) := by
          ring

omit [Fintype (CosetEdge G K)] in
private lemma walkChain_boundary_of_null {u : CosetVertex G K}
    {p : CombWalk G K u u} (hp : CombHomotopic p .nil) :
    ∃ τ : CosetTriangle G K → ZMod 2, boundary2 τ = walkChain p := by
  rcases walkChain_homotopic hp with ⟨τ, hτ⟩
  refine ⟨τ, ?_⟩
  funext e
  have := congrFun hτ e
  simpa [walkChain] using this.symm

-- Eulerian cycle decomposition for any F_2 1-cycle
private def edgeSupport (f : CosetEdge G K → ZMod 2) : Finset (CosetEdge G K) :=
  Finset.univ.filter (fun e => f e ≠ 0)

omit [Fintype (CosetTriangle G K)] in
private lemma exists_other_incident_edge {f : CosetEdge G K → ZMod 2}
    (hf : boundary1 f = 0) {v : CosetVertex G K} {e₀ : CosetEdge G K}
    (he₀_supp : e₀ ∈ edgeSupport f) (he₀_inc : e₀.1.1 = v ∨ e₀.1.2 = v) :
    ∃ e₁ ∈ edgeSupport f, e₁ ≠ e₀ ∧ (e₁.1.1 = v ∨ e₁.1.2 = v) := by
  by_contra hnone
  push Not at hnone
  have hv := congrFun hf v
  simp only [boundary1, Pi.zero_apply] at hv
  rw [Finset.sum_eq_single e₀] at hv
  · rw [if_pos he₀_inc] at hv
    exact (Finset.mem_filter.mp he₀_supp).2 hv
  · intro b _ hbe
    split_ifs with hbinc
    · by_contra hfb
      have hb_supp : b ∈ edgeSupport f := Finset.mem_filter.mpr ⟨Finset.mem_univ b, hfb⟩
      rcases hbinc with h | h
      · exact (hnone b hb_supp hbe).1 h
      · exact (hnone b hb_supp hbe).2 h
    · rfl
  · intro h; exact absurd (Finset.mem_univ e₀) h

-- Trail of distinct edges in edgeSupport f, recording visited vertices and edges
omit [Fintype (CosetTriangle G K)] in
private lemma exists_simple_cycle_in_support {f : CosetEdge G K → ZMod 2}
    (hf : boundary1 f = 0) (hne : (edgeSupport f).Nonempty) :
    ∃ (u : CosetVertex G K) (p : CombWalk G K u u),
      walkChain p ≠ 0 ∧ ∀ e : CosetEdge G K, walkChain p e ≠ 0 → e ∈ edgeSupport f := by
  -- Build a maximal simple trail (List of (vertex, edge)) without repeating vertices,
  -- until the next edge hits an already-visited vertex.
  -- Helper: extend a trail of vertices `vs` (head = current vertex) and edges `es` (all in support f,
  -- pairwise distinct, and `es[k]` connects `vs[k]` to `vs[k+1]`).
  have hbuild : ∀ (k : ℕ) (v : CosetVertex G K) (vs : List (CosetVertex G K))
      (es : List (CosetEdge G K)),
      vs.Nodup →
      v ∉ vs →
      es.Nodup →
      es.length = vs.length →
      (∀ e ∈ es, e ∈ edgeSupport f) →
      (∀ (w : CosetVertex G K), (∃ e ∈ es, (e.1.1 = w ∨ e.1.2 = w)) → w = v ∨ w ∈ vs) →
      -- Walk from v back along es to every vertex in v :: vs:
      (∀ (w : CosetVertex G K), w ∈ v :: vs →
        ∃ (p : CombWalk G K v w) (sub : List (CosetEdge G K)),
          sub.Nodup ∧ (∀ e ∈ sub, e ∈ es) ∧
          (∀ e : CosetEdge G K, walkChain p e = if e ∈ sub then 1 else 0) ∧
          (w ≠ v → sub ≠ [])) →
      (k = (edgeSupport f).card - es.length) →
      (∃ e₀ ∈ edgeSupport f, e₀ ∉ es ∧ (e₀.1.1 = v ∨ e₀.1.2 = v)) →
      ∃ (u : CosetVertex G K) (p : CombWalk G K u u),
        walkChain p ≠ 0 ∧ ∀ e : CosetEdge G K, walkChain p e ≠ 0 → e ∈ edgeSupport f := by
    intro k
    induction k using Nat.strong_induction_on with
    | h k ih =>
      intro v vs es hvs_nd hv_not hes_nd hlen hsub hvert hwalk hk ⟨e₀, he₀_supp, he₀_not, he₀_inc⟩
      -- Determine the other endpoint `v'` of `e₀`
      let v' : CosetVertex G K := if e₀.1.1 = v then e₀.1.2 else e₀.1.1
      have hv'_adj : CosetAdj v' v := by
        dsimp only [v']
        split_ifs with h
        · rw [← h]; exact cosetAdj_symm e₀.2.2
        · have h2 : e₀.1.2 = v := he₀_inc.resolve_left h
          rw [← h2]; exact e₀.2.2
      have hmk : mkEdge hv'_adj = e₀ := by
        dsimp only [mkEdge, v']
        rcases e₀ with ⟨⟨a, b⟩, hab, hadj⟩
        simp only at he₀_inc ⊢
        split_ifs with h1 h2 h3
        · subst h1; exact absurd h2 (not_lt_of_gt hab)
        · subst h1; rfl
        · have h2' : b = v := he₀_inc.resolve_left h1
          subst h2'; rfl
        · have h2' : b = v := he₀_inc.resolve_left h1
          subst h2'; exact absurd hab h3
      have hv'_ne_v : v' ≠ v := fun h => hv'_adj.1 (congrArg Sigma.fst h)
      by_cases hv'_mem : v' ∈ vs
      · -- Found a cycle! Combine edge (v' → v) with walk (v → v')
        rcases hwalk v' (List.mem_cons_of_mem v hv'_mem) with ⟨p, sub, _, hsub_es, hchain_p, _⟩
        refine ⟨v', .cons hv'_adj p, ?_, ?_⟩
        · intro hzero
          have he0 := congrFun hzero e₀
          simp only [walkChain, Pi.zero_apply, hmk, singleEdge, ↓reduceIte, hchain_p] at he0
          have hnot_sub : e₀ ∉ sub := fun hm => he₀_not (hsub_es e₀ hm)
          simp [hnot_sub] at he0
          exact absurd he0 (by decide : (1 : ZMod 2) ≠ 0)
        · intro e he
          simp only [walkChain, hmk, singleEdge, hchain_p] at he
          by_cases hee0 : e = e₀
          · subst hee0; exact he₀_supp
          · by_cases hesub : e ∈ sub
            · exact hsub e (hsub_es e hesub)
            · simp [hee0, hesub] at he
      · -- Extend the trail with (v', e₀)
        have hes_len_lt : es.length < (edgeSupport f).card := by
          have hsub_fin : es.toFinset ⊂ edgeSupport f := by
            rw [Finset.ssubset_iff_of_subset]
            · exact ⟨e₀, he₀_supp, by simp [he₀_not]⟩
            · intro e he; exact hsub e (List.mem_toFinset.mp he)
          have := Finset.card_lt_card hsub_fin
          rwa [List.toFinset_card_of_nodup hes_nd] at this
        have hk' : (edgeSupport f).card - (e₀ :: es).length < k := by
          rw [hk, List.length_cons]
          omega
        -- Find an unused edge incident to v'
        have hv'_inc : e₀.1.1 = v' ∨ e₀.1.2 = v' := by
          dsimp only [v']
          split_ifs with h
          · exact Or.inr rfl
          · exact Or.inl rfl
        rcases exists_other_incident_edge hf he₀_supp hv'_inc with ⟨e₁, he₁_supp, he₁_ne, he₁_inc⟩
        have he₁_not_es : e₁ ∉ es := by
          intro hmem
          have := hvert v' ⟨e₁, hmem, he₁_inc⟩
          rcases this with heq | hmv
          · exact hv'_ne_v heq
          · exact hv'_mem hmv
        refine ih ((edgeSupport f).card - (e₀ :: es).length) hk' v' (v :: vs) (e₀ :: es)
          (List.nodup_cons.mpr ⟨hv_not, hvs_nd⟩)
          (by simp [hv'_ne_v, hv'_mem])
          (List.nodup_cons.mpr ⟨he₀_not, hes_nd⟩)
          (by simp [hlen])
          (by intro e he; rcases List.mem_cons.mp he with rfl | hm; exact he₀_supp; exact hsub e hm)
          (by
            intro w ⟨e, he, hw⟩
            rcases List.mem_cons.mp he with heq | hm
            · rw [heq] at hw
              dsimp only [v']
              by_cases h : e₀.1.1 = v
              · rcases hw with hw | hw
                · exact Or.inr (List.mem_cons.mpr (Or.inl (hw.symm.trans h)))
                · exact Or.inl (by rw [if_pos h, hw])
              · have h2 : e₀.1.2 = v := he₀_inc.resolve_left h
                rcases hw with hw | hw
                · exact Or.inl (by rw [if_neg h, hw])
                · exact Or.inr (List.mem_cons.mpr (Or.inl (hw.symm.trans h2)))
            · rcases hvert w ⟨e, hm, hw⟩ with rfl | hmv
              · exact Or.inr (List.mem_cons_self ..)
              · exact Or.inr (List.mem_cons_of_mem _ hmv))
          (by
            intro w hw
            rcases List.mem_cons.mp hw with rfl | hw'
            · refine ⟨.nil, [], List.nodup_nil, (fun _ h => nomatch h), ?_, fun h => absurd rfl h⟩
              intro e; simp [walkChain]
            · rcases hwalk w hw' with ⟨p, sub, hsub_nd, hsub_es, hchain_p, _⟩
              refine ⟨.cons hv'_adj p, e₀ :: sub,
                List.nodup_cons.mpr ⟨fun hm => he₀_not (hsub_es e₀ hm), hsub_nd⟩,
                fun e he => by
                  rcases List.mem_cons.mp he with heq | hm
                  · rw [heq]; exact List.mem_cons_self ..
                  · exact List.mem_cons_of_mem _ (hsub_es e hm),
                fun e => by
                  simp only [walkChain, hmk, singleEdge, hchain_p]
                  by_cases hee0 : e = e₀
                  · have hn : e₀ ∉ sub := fun hm => he₀_not (hsub_es e₀ hm)
                    rw [hee0]; simp [hn]
                  · by_cases hesub : e ∈ sub <;> simp [hee0, hesub],
                fun _ => List.cons_ne_nil e₀ sub⟩)
          rfl
          ⟨e₁, he₁_supp, by simp [he₁_ne, he₁_not_es], he₁_inc⟩
  rcases hne with ⟨e₀, he₀_supp⟩
  refine hbuild (edgeSupport f).card e₀.1.1 [] [] List.nodup_nil (by simp) List.nodup_nil rfl
    (fun _ h => nomatch h) (fun _ ⟨_, h, _⟩ => nomatch h)
    (fun w hw => by
      rcases List.mem_singleton.mp hw with rfl
      refine ⟨.nil, [], List.nodup_nil, (fun _ h => nomatch h), ?_, fun h => absurd rfl h⟩
      intro e; simp [walkChain])
    (by simp) ⟨e₀, he₀_supp, by simp, Or.inl rfl⟩

private lemma h1_vanishing_of_simplyConnected (hSC : CombSimplyConnected G K) :
    ∀ f : CosetEdge G K → ZMod 2, boundary1 f = 0 →
      ∃ τ : CosetTriangle G K → ZMod 2, boundary2 τ = f := by
  intro f hf
  have hstrong : ∀ (n : ℕ) (f : CosetEdge G K → ZMod 2),
      (edgeSupport f).card = n → boundary1 f = 0 →
      ∃ τ : CosetTriangle G K → ZMod 2, boundary2 τ = f := by
    intro n
    induction n using Nat.strong_induction_on with
    | h n ih =>
      intro f hcard hf
      by_cases hemp : edgeSupport f = ∅
      · refine ⟨0, ?_⟩
        funext e
        rw [boundary2_zero]
        by_contra hne
        have : e ∈ edgeSupport f := Finset.mem_filter.mpr ⟨Finset.mem_univ e, Ne.symm hne⟩
        rw [hemp] at this
        exact Finset.notMem_empty e this
      · have hne : (edgeSupport f).Nonempty := Finset.nonempty_iff_ne_empty.mpr hemp
        rcases exists_simple_cycle_in_support hf hne with ⟨u, p, hp_ne, hp_sub⟩
        let f' : CosetEdge G K → ZMod 2 := fun e => f e + walkChain p e
        have hf' : boundary1 f' = 0 := by
          dsimp only [f']
          rw [boundary1_add, hf, boundary1_walkChain_loop p]
          funext v; simp
        have hssub : edgeSupport f' ⊂ edgeSupport f := by
          rw [Finset.ssubset_iff_of_subset]
          · have hex : ∃ e, walkChain p e ≠ 0 := by
              by_contra hall
              push Not at hall
              exact hp_ne (funext hall)
            rcases hex with ⟨e₀, he₀⟩
            have he₀_f : e₀ ∈ edgeSupport f := hp_sub e₀ he₀
            refine ⟨e₀, he₀_f, ?_⟩
            intro hm
            have h1 : f e₀ = 1 := zmod2_eq_one_of_ne_zero (Finset.mem_filter.mp he₀_f).2
            have h2 : walkChain p e₀ = 1 := zmod2_eq_one_of_ne_zero he₀
            have h3 : f' e₀ ≠ 0 := (Finset.mem_filter.mp hm).2
            apply h3
            dsimp only [f']
            rw [h1, h2]
            exact zmod2_add_self 1
          · intro e he
            have hfe' : f e + walkChain p e ≠ 0 := (Finset.mem_filter.mp he).2
            by_cases hpe : walkChain p e = 0
            · rw [hpe, add_zero] at hfe'
              exact Finset.mem_filter.mpr ⟨Finset.mem_univ e, hfe'⟩
            · exact hp_sub e hpe
        have hlt : (edgeSupport f').card < n := by
          rw [← hcard]; exact Finset.card_lt_card hssub
        rcases ih (edgeSupport f').card hlt f' rfl hf' with ⟨τ', hτ'⟩
        rcases walkChain_boundary_of_null (hSC.2 u p) with ⟨τp, hτp⟩
        refine ⟨fun t => τ' t + τp t, ?_⟩
        rw [boundary2_add, hτ', hτp]
        funext e
        dsimp only [f']
        rw [add_assoc, zmod2_add_self, add_zero]
  exact hstrong (edgeSupport f).card f rfl hf

end CombHurewicz

-- ============================================================================
-- Section 4: Combinatorial Acyclicity of a Single Simplex over F_2
-- ============================================================================

section SimplexAcyclicity

private lemma simplex_h1_vanishing (n : ℕ) (f : SimplexEdge n → ZMod 2)
    (hf : simplexBoundary1 f = 0) :
    ∃ τ : SimplexTri n → ZMod 2, simplexBoundary2 τ = f := by
  let τ : SimplexTri n → ZMod 2 := fun t =>
    if t.1.1 = 0 then f ⟨(t.1.2.1, t.1.2.2), t.2.2⟩ else 0
  refine ⟨τ, ?_⟩
  funext ⟨⟨u, v⟩, huv⟩
  simp only [simplexBoundary2, τ]
  -- Only the a = 0 term of the outer sum can be nonzero
  have houter :
      (∑ a : Fin (n + 1), ∑ b : Fin (n + 1), ∑ c : Fin (n + 1),
        if h : a < b ∧ b < c then
          if (u = a ∧ v = b) ∨ (u = a ∧ v = c) ∨ (u = b ∧ v = c) then
            (if a = 0 then f ⟨(b, c), h.2⟩ else 0)
          else 0
        else 0) =
      ∑ b : Fin (n + 1), ∑ c : Fin (n + 1),
        if h : (0 : Fin (n + 1)) < b ∧ b < c then
          if (u = 0 ∧ v = b) ∨ (u = 0 ∧ v = c) ∨ (u = b ∧ v = c) then
            f ⟨(b, c), h.2⟩
          else 0
        else 0 := by
    rw [Finset.sum_eq_single (0 : Fin (n + 1))]
    · simp
    · intro a _ ha
      refine Finset.sum_eq_zero (fun b _ => Finset.sum_eq_zero (fun c _ => ?_))
      split_ifs <;> simp_all
    · intro h; exact absurd (Finset.mem_univ 0) h
  rw [houter]
  by_cases hu0 : u = 0
  · -- Case u = 0: sum over b, c with 0 < b < c and (v = b ∨ v = c)
    subst hu0
    have hsplit : ∀ b c : Fin (n + 1),
        (if h : (0 : Fin (n + 1)) < b ∧ b < c then
          if (True ∧ v = b) ∨ (True ∧ v = c) ∨ ((0 : Fin (n + 1)) = b ∧ v = c) then
            f ⟨(b, c), h.2⟩
          else 0
        else 0) =
        (if h : b < c then
          if b = v ∨ c = v then f ⟨(b, c), h⟩ else 0
        else 0) +
        (if b = 0 ∧ c = v then f ⟨(0, v), huv⟩ else 0) := by
      intro b c
      by_cases hbc : b < c
      · by_cases hb0 : b = 0
        · subst hb0
          by_cases hcv : c = v
          · rw [hcv]
            simp [huv, zmod2_add_self]
          · have h0v : (0 : Fin (n + 1)) ≠ v := ne_of_lt huv
            simp [hbc, hcv, h0v]
        · have hbpos : (0 : Fin (n + 1)) < b := Fin.pos_iff_ne_zero.mpr hb0
          have h0b : (0 : Fin (n + 1)) ≠ b := Ne.symm hb0
          simp only [hbpos, hbc, and_self, ↓reduceDIte, hb0, false_and, ↓reduceIte, add_zero,
            true_and, h0b, or_false]
          by_cases h : b = v ∨ c = v
          · rcases h with rfl | rfl <;> simp
          · push Not at h
            have h1 : v ≠ b := Ne.symm h.1
            have h2 : v ≠ c := Ne.symm h.2
            simp [h.1, h.2, h1, h2]
      · have hnot : ¬ (b = 0 ∧ c = v) := by
          rintro ⟨rfl, rfl⟩; exact hbc huv
        simp [hbc, hnot]
    simp only [true_and]
    have hsum_eq :
        (∑ b : Fin (n + 1), ∑ c : Fin (n + 1),
          if h : (0 : Fin (n + 1)) < b ∧ b < c then
            if v = b ∨ v = c ∨ ((0 : Fin (n + 1)) = b ∧ v = c) then f ⟨(b, c), h.2⟩ else 0
          else 0) =
        (∑ b : Fin (n + 1), ∑ c : Fin (n + 1),
          if h : b < c then (if b = v ∨ c = v then f ⟨(b, c), h⟩ else 0) else 0) +
        (∑ b : Fin (n + 1), ∑ c : Fin (n + 1),
          if b = 0 ∧ c = v then f ⟨(0, v), huv⟩ else 0) := by
      simp_rw [← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl (fun b _ => Finset.sum_congr rfl (fun c _ => ?_))
      simpa using hsplit b c
    rw [hsum_eq]
    have hb1 : (∑ b : Fin (n + 1), ∑ c : Fin (n + 1),
        if h : b < c then (if b = v ∨ c = v then f ⟨(b, c), h⟩ else 0) else 0) = 0 :=
      congrFun hf v
    rw [hb1, zero_add]
    rw [Finset.sum_eq_single (0 : Fin (n + 1))]
    · rw [Finset.sum_eq_single v]
      · simp
      · intro c _ hcv; simp [hcv]
      · intro h; exact absurd (Finset.mem_univ v) h
    · intro b _ hb0
      refine Finset.sum_eq_zero (fun c _ => by simp [hb0])
    · intro h; exact absurd (Finset.mem_univ 0) h
  · -- Case u ≠ 0: only (b, c) = (u, v) contributes
    have hupos : (0 : Fin (n + 1)) < u := Fin.pos_iff_ne_zero.mpr hu0
    rw [Finset.sum_eq_single u]
    · rw [Finset.sum_eq_single v]
      · simp [hupos, huv]
      · intro c _ hcv
        split_ifs with h hcond
        · rcases hcond with ⟨h1, _⟩ | ⟨h1, _⟩ | ⟨_, h2⟩
          · exact absurd h1 hu0
          · exact absurd h1 hu0
          · exact absurd h2.symm hcv
        · rfl
        · rfl
      · intro h; exact absurd (Finset.mem_univ v) h
    · intro b _ hbu
      refine Finset.sum_eq_zero (fun c _ => ?_)
      split_ifs with h hcond
      · rcases hcond with ⟨h1, _⟩ | ⟨h1, _⟩ | ⟨h1, _⟩
        · exact absurd h1 hu0
        · exact absurd h1 hu0
        · exact absurd h1.symm hbu
      · rfl
      · rfl
    · intro h; exact absurd (Finset.mem_univ u) h

end SimplexAcyclicity

end OMA.S_mo_454394.Proof

theorem OMA.solution : type_of% @OMA.S_mo_454394.main := by
  open OMA.S_mo_454394 OMA.S_mo_454394.Proof in
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro G _ r K _ _ _ τ
    exact boundary1_boundary2 τ
  · intro G _ r _ K
    exact ⟨amalgam_of_simplyConnected, simplyConnected_of_amalgam⟩
  · intro G _ r _ K _ _ _ hU f hf
    exact h1_vanishing_of_simplyConnected (simplyConnected_of_amalgam hU) f hf
  · intro n f hf
    exact simplex_h1_vanishing n f hf
