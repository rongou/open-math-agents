import OMAReductions.R_arxiv_2610_22875_R1

-- Reduction arxiv-2610.22875.R1.H2.R1 of step arxiv-2610.22875.R1.H2
-- Credit: @Eloitor
--
-- Ouyang and Qi, arXiv:2610.22875, Conjecture 13, large-hole step.
-- The two remaining packing problems are H1 and H2 near the end of the file.
-- Theorem small_cases proves the step outright for minimum width two or three,
-- total side length at most nine, or limited hole count six.
--
-- To bound an arbitrary display from above, we compress local patterns by
-- explicit identities and count the remaining doubles in two columns.
-- To bound the limited optimum from below, we use Gram rigidity to certify
-- a three-column chain and a family of configurations built from rectangles
-- containing one single. The local bounds also restrict each residual problem.
-- For related chain arguments see Lebedev, arXiv:2610.05442, Section 3.
-- The final count uses r = missing singles + unoccupied cells. A violation
-- forces at least 3r + 2 holes in every limited optimum.

namespace OMA.R_arxiv_2610_22875_R1_H2_R1

open Finset OMA.S_arxiv_2610_22875
variable {m n : ℕ} {G : Configuration m n}

lemma entry_eval (x : Fin m → ℝ) (y : Fin n → ℝ) (i : Fin m) (j : Fin n) (r : ℝ) :
    (∑ p, ∑ q, Matrix.single i j r p q * x p * y q) = r * x i * y j := by
  simp [Matrix.single_apply, ite_and, ite_mul]

lemma add_eval (x : Fin m → ℝ) (y : Fin n → ℝ) (A B : Matrix (Fin m) (Fin n) ℝ) :
    (∑ p, ∑ q, (A + B) p q * x p * y q) =
      (∑ p, ∑ q, A p q * x p * y q) + ∑ p, ∑ q, B p q * x p * y q := by
  simp [Matrix.add_apply, add_mul, sum_add_distrib]

-- Removing displayed summands preserves minimality. Reattach all omitted
-- squares to a shorter representation and reindex the sum by a finite ordinal.
-- uses note #2193213
lemma sub_irred (hG : IsIrreducible G) {E : Finset (Cell m n)}
    {D : Finset (Cell m n × Cell m n)} (hs : E ⊆ G.single) (hd : D ⊆ G.double) :
    IsIrreducible (⟨E, D⟩ : Configuration m n) := by
  classical
  rintro k hk ⟨B,hB⟩
  let S := G.single \ E
  let T := G.double \ D
  let I := Fin k ⊕ (↥S ⊕ ↥T)
  let A : I → Matrix (Fin m) (Fin n) ℝ := Sum.elim B (Sum.elim
    (fun c => Matrix.single c.val.1 c.val.2 1)
    (fun e => Matrix.single e.val.1.1 e.val.1.2 1 + Matrix.single e.val.2.1 e.val.2.2 1))
  have hlt : Fintype.card I < length G := by
    have := card_le_card hs
    have := card_le_card hd
    simp only [I, Fintype.card_sum, Fintype.card_fin, Fintype.card_coe, S, T,
      card_sdiff_of_subset hs, card_sdiff_of_subset hd, length] at hk ⊢
    omega
  let e := Fintype.equivFin I
  apply hG _ hlt
  refine ⟨A ∘ e.symm, ?_⟩
  intro x y
  let term (i : I) := (∑ p, ∑ q, A i p q * x p * y q)^2
  change displayedForm G x y = ∑ a, term (e.symm a)
  rw [Equiv.sum_comp e.symm]
  change _ = ∑ a : Fin k ⊕ (↥S ⊕ ↥T), term a
  rw [Fintype.sum_sum_type, Fintype.sum_sum_type]
  simp only [term, A, Sum.elim_inl, Sum.elim_inr, add_eval, entry_eval, one_mul,
    ← hB x y, displayedForm, univ_eq_attach]
  rw [sum_attach S (fun c => (x c.1 * y c.2)^2),
      sum_attach T (fun p => (x p.1.1 * y p.1.2 + x p.2.1 * y p.2.2)^2)]
  rw [← sum_sdiff hs, ← sum_sdiff hd]
  dsimp [S,T]
  ring

lemma endpoints_of_count (hG : (occupied G).card = G.single.card + 2 * G.double.card) :
    ∀ e ∈ G.double, e.1 ≠ e.2 ∧ e.1 ∉ G.single ∧ e.2 ∉ G.single ∧
      ∀ d ∈ G.double, e ≠ d → e.1 ≠ d.1 ∧ e.1 ≠ d.2 ∧ e.2 ≠ d.1 ∧ e.2 ≠ d.2 := by
  classical
  let P (e : Cell m n × Cell m n) : Finset (Cell m n) := {e.1, e.2}
  intro e he
  let U := G.single ∪ (G.double.erase e).biUnion P
  have hc : U.card ≤ G.single.card + (G.double.card - 1) * 2 := by
    apply (card_union_le _ _).trans
    apply Nat.add_le_add_left
    apply card_biUnion_le.trans
    have ht := sum_le_card_nsmul (G.double.erase e) (fun d => (P d).card) 2
      (by intro d _; exact (card_insert_le _ _).trans (by simp))
    simpa [card_erase_of_mem he] using ht
  have ho : occupied G = P e ∪ U := by
    unfold occupied
    change G.single ∪ G.double.biUnion P = _
    conv => lhs; arg 2; rw [← insert_erase he, biUnion_insert]
    exact union_left_comm _ _ _
  have hp : (P e).card ≤ 2 := (card_insert_le _ _).trans (by simp)
  have heq := hG
  rw [ho] at heq
  have hn := card_pos.mpr ⟨e,he⟩
  have hu := card_union_le (P e) U
  have hdis := disjoint_left.mp (card_union_eq_card_add_card.mp
    (show (P e ∪ U).card = (P e).card + U.card by omega))
  have h1 := hdis (show e.1 ∈ P e by simp [P])
  have h2 := hdis (show e.2 ∈ P e by simp [P])
  refine ⟨?_, fun h => h1 (mem_union_left _ h), fun h => h2 (mem_union_left _ h), ?_⟩
  · intro h
    have : (P e).card = 1 := by simp [P,h]
    omega
  intro d hd hed
  have h3 : d.1 ∈ U := mem_union_right _ (mem_biUnion.mpr
    ⟨d,mem_erase.mpr ⟨Ne.symm hed, hd⟩, by simp [P]⟩)
  have h4 : d.2 ∈ U := mem_union_right _ (mem_biUnion.mpr
    ⟨d,mem_erase.mpr ⟨Ne.symm hed, hd⟩, by simp [P]⟩)
  exact ⟨fun h => h1 (h.symm ▸ h3), fun h => h1 (h.symm ▸ h4),
    fun h => h2 (h.symm ▸ h3), fun h => h2 (h.symm ▸ h4)⟩

lemma endpoints (hG : Admissible G) :
    ∀ e ∈ G.double, e.1 ≠ e.2 ∧ e.1 ∉ G.single ∧ e.2 ∉ G.single ∧
      ∀ d ∈ G.double, e ≠ d → e.1 ≠ d.1 ∧ e.1 ≠ d.2 ∧ e.2 ≠ d.1 ∧ e.2 ≠ d.2 :=
  endpoints_of_count hG.1

-- In a column pair a,b each double under consideration comes with
-- the two complementary singles. The first two identities replace five
-- squares by four. The next three replace six by at most five.
set_option maxHeartbeats 1200000 in
lemma parallel_full (i j k : Fin m) (a b : Fin n) :
    ∃ B : Fin 4 → Matrix (Fin m) (Fin n) ℝ,
      ∀ (x : Fin m → ℝ) (y : Fin n → ℝ),
        ((x i * y b)^2 + (x j * y b)^2 + (x i * y a + x j * y a)^2) +
          ((x k * y a)^2 + (x k * y b)^2) =
          ∑ l, (∑ p, ∑ q, B l p q * x p * y q)^2 := by
  let M := fun (i : Fin m) (j : Fin n) (r : ℝ) => Matrix.single i j r
  refine ⟨![M i a (√2 / 2) + M j a (√2 / 2) + M k b 1,
    M i b (√2 / 2) + M j b (√2 / 2) + M k a (-1),
    M i a (√2 / 2) + M j a (√2 / 2),
    M i b (√2 / 2) + M j b (-√2 / 2)], ?_⟩
  intro x y
  simp only [Fin.sum_univ_succ, Fin.sum_univ_zero, Matrix.cons_val_zero,
    Matrix.cons_val_succ, M, add_eval, entry_eval]
  ring_nf
  simp only [Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 2)]
  ring

set_option maxHeartbeats 1200000 in
lemma cross_full (i j k : Fin m) (a b : Fin n) :
    ∃ B : Fin 4 → Matrix (Fin m) (Fin n) ℝ,
      ∀ (x : Fin m → ℝ) (y : Fin n → ℝ),
        ((x i * y b)^2 + (x j * y a)^2 + (x i * y a + x j * y b)^2) +
          ((x k * y a)^2 + (x k * y b)^2) =
          ∑ l, (∑ p, ∑ q, B l p q * x p * y q)^2 := by
  let M := fun (i : Fin m) (j : Fin n) (r : ℝ) => Matrix.single i j r
  refine ⟨![M i a 1 + M j b (1/2) + M k b (√3 / 2),
    M j a 1 + M i b (1/2),
    M k a 1 + M i b (-√3 / 2),
    M j b (√3 / 2) + M k b (-1/2)], ?_⟩
  intro x y
  simp only [Fin.sum_univ_succ, Fin.sum_univ_zero, Matrix.cons_val_zero,
    Matrix.cons_val_succ, M, add_eval, entry_eval]
  ring_nf
  simp only [Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 3)]
  ring

set_option maxHeartbeats 1200000 in
lemma parallel_aligned (i j k l : Fin m) (a b : Fin n) :
    ∃ B : Fin 4 → Matrix (Fin m) (Fin n) ℝ,
      ∀ (x : Fin m → ℝ) (y : Fin n → ℝ),
        ((x i * y b)^2 + (x j * y b)^2 + (x i * y a + x j * y a)^2) +
          ((x k * y b)^2 + (x l * y b)^2 + (x k * y a + x l * y a)^2) =
          ∑ l, (∑ p, ∑ q, B l p q * x p * y q)^2 := by
  let M := fun (i : Fin m) (j : Fin n) (r : ℝ) => Matrix.single i j r
  refine ⟨![M i a 1 + M j a 1 + M k b (√2 / 2) + M l b (√2 / 2),
    M i b (√2 / 2) + M j b (√2 / 2) + M k a (-1) + M l a (-1),
    M i b (√2 / 2) + M j b (-√2 / 2),
    M k b (√2 / 2) + M l b (-√2 / 2)], ?_⟩
  intro x y
  simp only [Fin.sum_univ_succ, Fin.sum_univ_zero, Matrix.cons_val_zero,
    Matrix.cons_val_succ, M, add_eval, entry_eval]
  ring_nf
  simp only [Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 2)]
  ring

set_option maxHeartbeats 1200000 in
lemma parallel_reverse (i j k l : Fin m) (a b : Fin n) :
    ∃ B : Fin 5 → Matrix (Fin m) (Fin n) ℝ,
      ∀ (x : Fin m → ℝ) (y : Fin n → ℝ),
        ((x i * y b)^2 + (x j * y b)^2 + (x i * y a + x j * y a)^2) +
          ((x k * y a)^2 + (x l * y a)^2 + (x k * y b + x l * y b)^2) =
          ∑ l, (∑ p, ∑ q, B l p q * x p * y q)^2 := by
  let M := fun (i : Fin m) (j : Fin n) (r : ℝ) => Matrix.single i j r
  refine ⟨![M i a 1 + M j a 1 + M k b (1/2) + M l b (1/2),
    M i b (√2 / 2) + M j b (√2 / 2) + M k a (-√2 / 2) + M l a (-√2 / 2),
    M k b (√3 / 2) + M l b (√3 / 2),
    M i b (√2 / 2) + M j b (-√2 / 2),
    M k a (√2 / 2) + M l a (-√2 / 2)], ?_⟩
  intro x y
  simp only [Fin.sum_univ_succ, Fin.sum_univ_zero, Matrix.cons_val_zero,
    Matrix.cons_val_succ, M, add_eval, entry_eval]
  ring_nf
  simp only [Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 2), Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 3)]
  ring

set_option maxHeartbeats 1200000 in
lemma cross_cross (i j k l : Fin m) (a b : Fin n) :
    ∃ B : Fin 4 → Matrix (Fin m) (Fin n) ℝ,
      ∀ (x : Fin m → ℝ) (y : Fin n → ℝ),
        ((x i * y b)^2 + (x j * y a)^2 + (x i * y a + x j * y b)^2) +
          ((x k * y b)^2 + (x l * y a)^2 + (x k * y a + x l * y b)^2) =
          ∑ l, (∑ p, ∑ q, B l p q * x p * y q)^2 := by
  let M := fun (i : Fin m) (j : Fin n) (r : ℝ) => Matrix.single i j r
  refine ⟨![M i a 1 + M j b (1/2) + M k b (√3 / 2),
    M j a 1 + M i b (1/2) + M l b (√3 / 2),
    M k a 1 + M l b (1/2) + M i b (-√3 / 2),
    M l a 1 + M k b (1/2) + M j b (-√3 / 2)], ?_⟩
  intro x y
  simp only [Fin.sum_univ_succ, Fin.sum_univ_zero, Matrix.cons_val_zero,
    Matrix.cons_val_succ, M, add_eval, entry_eval]
  ring_nf
  simp only [Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 3)]
  ring

lemma pair_sum {α : Type} [DecidableEq α] {a b : α} (h : a ≠ b) (f : α → ℝ) :
    ∑ i ∈ ({a,b} : Finset α), f i = f a + f b := by simp [h]

-- A supported double has a single opposite each of its ends in the
-- chosen column pair. No such double can coexist with a full single row.
lemma no_full (hG : Admissible G) (σ : Fin n → Fin n) (hσ : Function.Involutive σ)
    (e : Cell m n × Cell m n) (he : e ∈ G.double)
    (hs : (e.1.1, σ e.1.2) ∈ G.single ∧ (e.2.1, σ e.2.2) ∈ G.single)
    (hc : e.2.2 = e.1.2 ∨ e.2.2 = σ e.1.2) (hn : e.1.2 ≠ σ e.1.2)
    (k : Fin m) (hk : (k,e.1.2) ∈ G.single) (hk' : (k,σ e.1.2) ∈ G.single) : False := by
  let T (c : Cell m n) : Cell m n := (c.1, σ c.2)
  have ht : Function.Injective T := Function.Involutive.injective (f := T)
    (fun c => Prod.ext rfl (hσ c.2))
  have h := endpoints hG e he
  have ha := ht.ne h.1
  have hb : (k,e.1.2) ≠ (k,σ e.1.2) := fun h => hn (congrArg Prod.snd h)
  have hi : e.1.1 ≠ k := fun hi => h.2.1 (by simpa only [← hi, Prod.mk.eta] using hk)
  have hj : e.2.1 ≠ k := by
    intro hj
    apply h.2.2.1
    change (e.2.1, e.2.2) ∈ G.single
    rw [hj]
    rcases hc with h'|h' <;> rw [h'] <;> assumption
  let S : Finset (Cell m n) := {T e.1, T e.2}
  let U : Finset (Cell m n) := {(k,e.1.2), (k,σ e.1.2)}
  have hdis : Disjoint S U := by simp [S,U,T,hi.symm,hj.symm]
  have hsub : S ∪ U ⊆ G.single := union_subset
    (insert_subset hs.1 (singleton_subset_iff.mpr hs.2))
    (insert_subset hk (singleton_subset_iff.mpr hk'))
  have hir := sub_irred hG.2.2 hsub (singleton_subset_iff.mpr he)
  apply hir 4
  · simp only [length, card_union_of_disjoint hdis, S, U, card_pair ha, card_pair hb, card_singleton]
    decide
  · suffices ∃ B : Fin 4 → Matrix (Fin m) (Fin n) ℝ, ∀ (x : Fin m → ℝ) (y : Fin n → ℝ),
        ((x e.1.1 * y (σ e.1.2))^2 + (x e.2.1 * y (σ e.2.2))^2 +
          (x e.1.1 * y e.1.2 + x e.2.1 * y e.2.2)^2) +
          ((x k * y e.1.2)^2 + (x k * y (σ e.1.2))^2) =
          ∑ l, (∑ p, ∑ q, B l p q * x p * y q)^2 by
      obtain ⟨B,hB⟩ := this
      refine ⟨B, fun x y => ?_⟩
      simp only [displayedForm, sum_union hdis, S, U, pair_sum ha, pair_sum hb, sum_singleton,
        T, ← hB]
      ring
    rcases hc with h' | h'
    · rw [h']
      exact parallel_full _ _ _ _ _
    · rw [h', hσ _]
      exact cross_full _ _ _ _ _

-- Within one column pair, supported doubles of the same kind
-- (both parallel to a column, or both crossing) cannot repeat.
set_option maxHeartbeats 800000 in
lemma no_repeat (hG : Admissible G) (σ : Fin n → Fin n) (hσ : Function.Involutive σ)
    (e d : Cell m n × Cell m n) (he : e ∈ G.double) (hd : d ∈ G.double) (hne : e ≠ d)
    (hs : (e.1.1, σ e.1.2) ∈ G.single ∧ (e.2.1, σ e.2.2) ∈ G.single)
    (hu : (d.1.1, σ d.1.2) ∈ G.single ∧ (d.2.1, σ d.2.2) ∈ G.single)
    (hc : e.2.2 = e.1.2 ∨ e.2.2 = σ e.1.2)
    (hp : d.1.2 = e.1.2 ∨ d.1.2 = σ e.1.2)
    (hq : d.2.2 = d.1.2 ∨ d.2.2 = σ d.1.2)
    (htype : e.2.2 = e.1.2 ↔ d.2.2 = d.1.2) : False := by
  let T (c : Cell m n) : Cell m n := (c.1, σ c.2)
  have ht : Function.Injective T := Function.Involutive.injective (f := T)
    (fun c => Prod.ext rfl (hσ c.2))
  have ha := ht.ne (endpoints hG e he).1
  have hb := ht.ne (endpoints hG d hd).1
  let S : Finset (Cell m n) := {T e.1, T e.2}
  let U : Finset (Cell m n) := {T d.1, T d.2}
  obtain ⟨h₁,h₂,h₃,h₄⟩ := (endpoints hG e he).2.2.2 d hd hne
  have hdis : Disjoint S U := by
    simp [S,U,ht.ne h₁.symm, ht.ne h₂.symm, ht.ne h₃.symm, ht.ne h₄.symm]
  have hsub : S ∪ U ⊆ G.single := union_subset
    (insert_subset hs.1 (singleton_subset_iff.mpr hs.2))
    (insert_subset hu.1 (singleton_subset_iff.mpr hu.2))
  have hdsub : ({e,d} : Finset _) ⊆ G.double :=
    insert_subset he (singleton_subset_iff.mpr hd)
  have hir := sub_irred hG.2.2 hsub hdsub
  suffices ∃ (r : ℕ) (B : Fin r → Matrix (Fin m) (Fin n) ℝ), r < 6 ∧
      ∀ (x : Fin m → ℝ) (y : Fin n → ℝ),
      ((x e.1.1 * y (σ e.1.2))^2 + (x e.2.1 * y (σ e.2.2))^2 +
        (x e.1.1 * y e.1.2 + x e.2.1 * y e.2.2)^2) +
      ((x d.1.1 * y (σ d.1.2))^2 + (x d.2.1 * y (σ d.2.2))^2 +
        (x d.1.1 * y d.1.2 + x d.2.1 * y d.2.2)^2) =
          ∑ l, (∑ p, ∑ q, B l p q * x p * y q)^2 by
    obtain ⟨r,B,hr,hB⟩ := this
    apply hir r
    · simpa only [length, card_union_of_disjoint hdis, S,U,card_pair ha, card_pair hb,
        card_pair hne] using hr
    refine ⟨B, fun x y => ?_⟩
    simp only [displayedForm, sum_union hdis, S,U,pair_sum ha,pair_sum hb,pair_sum hne,T,← hB]
    ring
  by_cases h : e.2.2 = e.1.2
  · rw [h, htype.mp h]
    rcases hp with h'|h'
    · rw [h']
      obtain ⟨B,hB⟩ := parallel_aligned e.1.1 e.2.1 d.1.1 d.2.1 e.1.2 (σ e.1.2)
      exact ⟨_,B,by decide,hB⟩
    · rw [h', hσ _]
      obtain ⟨B,hB⟩ := parallel_reverse e.1.1 e.2.1 d.1.1 d.2.1 e.1.2 (σ e.1.2)
      exact ⟨_,B,by decide,hB⟩
  rw [hc.resolve_left h, hq.resolve_left (mt htype.mpr h)]
  rcases hp with h' | h'
  · simp only [h', hσ _]
    obtain ⟨B,hB⟩ := cross_cross e.1.1 e.2.1 d.1.1 d.2.1 e.1.2 (σ e.1.2)
    exact ⟨_,B,by decide,hB⟩
  · simp only [h', hσ _]
    obtain ⟨B,hB⟩ := cross_cross e.1.1 e.2.1 d.2.1 d.1.1 e.1.2 (σ e.1.2)
    refine ⟨_,B,by decide,fun x y => ?_⟩
    rw [← hB]
    ring

-- This constraint is local to any pair of columns, even on wider grids.
lemma column_budget (hG : Admissible G) (a b : Fin n) (hab : a ≠ b) :
    (G.double.filter fun e => (e.1.1, Equiv.swap a b e.1.2) ∈ G.single ∧
      (e.2.1, Equiv.swap a b e.2.2) ∈ G.single).card +
      2 * (univ.filter fun i => (i,a) ∈ G.single ∧ (i,b) ∈ G.single).card ≤ 2 := by
  let σ := Equiv.swap a b
  let D := G.double.filter fun e => (e.1.1, σ e.1.2) ∈ G.single ∧ (e.2.1, σ e.2.2) ∈ G.single
  let F := univ.filter fun i => (i,a) ∈ G.single ∧ (i,b) ∈ G.single
  change D.card + 2 * F.card ≤ 2
  have inv : Function.Involutive σ := Equiv.swap_apply_self a b
  have inside (c : Cell m n) (hc : c ∉ G.single) (ht : (c.1, σ c.2) ∈ G.single) :
      c.2 = a ∨ c.2 = b := by
    by_contra! h
    apply hc
    simpa only [σ, Equiv.swap_apply_of_ne_of_ne h.1 h.2, Prod.mk.eta] using ht
  have cols (e) (he : e ∈ D) :
      (e.1.2 = a ∨ e.1.2 = b) ∧ (e.2.2 = e.1.2 ∨ e.2.2 = σ e.1.2) := by
    obtain ⟨he,h₁,h₂⟩ := mem_filter.mp he
    have hu := endpoints hG e he
    have h := inside e.1 hu.2.1 h₁
    have h' := inside e.2 hu.2.2.1 h₂
    refine ⟨h,?_⟩
    rcases h with ha|hb
    · simpa [ha,σ] using h'
    · simpa [hb,σ] using h'.symm
  by_cases hf : F.Nonempty
  · have hfc : F.card ≤ 1 := by
      apply card_le_one.mpr
      intro i hi j hj
      by_contra hij
      exact hG.2.1 i j a b hij hab ⟨(mem_filter.mp hi).2.1,(mem_filter.mp hi).2.2,
        (mem_filter.mp hj).2⟩
    have hzero : D = ∅ := by
      apply eq_empty_of_forall_notMem
      intro e he
      obtain ⟨k,hk⟩ := hf
      obtain ⟨_,hk₁,hk₂⟩ := mem_filter.mp hk
      obtain ⟨hp,hq⟩ := cols e he
      obtain ⟨he,hs⟩ := mem_filter.mp he
      apply no_full hG σ inv e he hs hq _ k
      all_goals rcases hp with h|h <;> simp [σ,h,hk₁,hk₂,hab,hab.symm]
    rw [hzero, card_empty]
    omega
  rw [not_nonempty_iff_eq_empty.mp hf, card_empty, mul_zero, add_zero]
  let kind (e : Cell m n × Cell m n) := decide (e.2.2 = e.1.2)
  have hinj : Set.InjOn kind ↑D := by
    intro e he d hd h
    by_contra hne
    obtain ⟨hp,hq⟩ := cols e he
    obtain ⟨hp',hq'⟩ := cols d hd
    apply no_repeat hG σ inv e d (mem_filter.mp he).1 (mem_filter.mp hd).1 hne
      (mem_filter.mp he).2 (mem_filter.mp hd).2 hq _ hq'
    · simpa [kind] using h
    · rcases hp with ha|hb
      · simpa [ha,σ] using hp'
      · simpa [hb,σ] using hp'.symm
  have hc := card_le_univ (D.image kind)
  simpa [card_image_of_injOn hinj] using hc

-- Apart from the supported doubles, each double uses a distinct cell
-- outside both the singles and their reflection in the column pair.
lemma two_columns {G : Configuration m 2} (hG : Admissible G) :
    2 * G.single.card + G.double.card ≤ 2*m + 2 := by
  classical
  let T (c : Cell m 2) : Cell m 2 := (c.1,Equiv.swap 0 1 c.2)
  have ht : Function.Involutive T := fun c => Prod.ext rfl (Equiv.swap_apply_self _ _ _)
  let A := G.single.image T
  have ha : A.card = G.single.card := card_image_of_injective _ ht.injective
  have memA (c : Cell m 2) : c ∈ A ↔ T c ∈ G.single := by
    constructor
    · intro h
      obtain ⟨d,hd,rfl⟩ := mem_image.mp h
      rwa [ht]
    · intro h
      exact mem_image.mpr ⟨_,h,ht c⟩
  let F := univ.filter fun i => (i,(0 : Fin 2)) ∈ G.single ∧ (i,1) ∈ G.single
  have hi : (G.single ∩ A).card ≤ F.card * 2 := by
    have hsub : G.single ∩ A ⊆ F ×ˢ (univ : Finset (Fin 2)) := by
      rintro ⟨i,j⟩ h
      obtain ⟨h₁,h₂⟩ := mem_inter.mp h
      have h₃ := (memA _).mp h₂
      refine mem_product.mpr ⟨mem_filter.mpr ⟨mem_univ _,?_⟩,mem_univ _⟩
      fin_cases j <;> simp [T,Fin.zero_eta, Fin.mk_one] at h₁ h₃ <;> exact ⟨by assumption,by assumption⟩
    simpa using card_le_card hsub
  let ok (e : Cell m 2 × Cell m 2) := T e.1 ∈ G.single ∧ T e.2 ∈ G.single
  have hgood : (G.double.filter ok).card + 2 * F.card ≤ 2 :=
    column_budget hG 0 1 (by decide)
  let bad := G.double.filter fun e => ¬ ok e
  let pick (e : Cell m 2 × Cell m 2) := if T e.1 ∈ G.single then e.2 else e.1
  have hbad : bad.card ≤ (G.single ∪ A)ᶜ.card := by
    apply card_le_card_of_injOn pick
    · intro e he
      obtain ⟨he,h⟩ := mem_filter.mp he
      have he' := endpoints hG e he
      apply mem_compl.mpr
      rw [mem_union,memA]
      dsimp only [pick]
      split
      · exact not_or.mpr ⟨he'.2.2.1, fun h₂ => h ⟨by assumption,h₂⟩⟩
      · exact not_or.mpr ⟨he'.2.1, by assumption⟩
    · intro e he d hd h
      by_contra hne
      obtain ⟨h₁,h₂,h₃,h₄⟩ := (endpoints hG e (mem_filter.mp he).1).2.2.2 d
        (mem_filter.mp hd).1 hne
      unfold pick at h
      split at h <;> split at h <;> contradiction
  have hu := card_union_add_card_inter G.single A
  have hc := card_add_card_compl (G.single ∪ A)
  simp only [Cell, Fintype.card_prod, Fintype.card_fin] at hc
  have hpart : (G.double.filter ok).card + bad.card = G.double.card :=
    card_filter_add_card_filter_not ok
  omega

lemma swap_free {E : Finset (Cell m n)} (hE : NoFourCycle E) :
    NoFourCycle (E.image Prod.swap) := by
  intro i k j l hik hjl h
  have mem (a : Fin n) (b : Fin m) (h : (a,b) ∈ E.image Prod.swap) : (b,a) ∈ E := by
    obtain ⟨⟨c,d⟩,hp,hq⟩ := mem_image.mp h
    obtain ⟨rfl,rfl⟩ := Prod.mk.inj hq
    exact hp
  exact hE j l i k hjl hik ⟨mem _ _ h.1,mem _ _ h.2.2.1,mem _ _ h.2.1,mem _ _ h.2.2.2⟩

lemma transpose_result (hG : Admissible G) :
    let K : Configuration n m :=
      ⟨G.single.image Prod.swap,G.double.image fun e => (e.1.swap,e.2.swap)⟩
    Admissible K ∧ K.single.card = G.single.card ∧ length K = length G := by
  let T (e : Cell m n × Cell m n) := (e.1.swap,e.2.swap)
  have hi : Function.Injective (@Prod.swap (Fin m) (Fin n)) :=
    fun _ _ h => by simpa using congrArg Prod.swap h
  have ht : Function.Injective T := by
    intro e d h
    have h' : (e.1.swap,e.2.swap) = (d.1.swap,d.2.swap) := h
    exact Prod.ext (hi (Prod.mk.inj h').1) (hi (Prod.mk.inj h').2)
  let K : Configuration n m := ⟨G.single.image Prod.swap, G.double.image T⟩
  have hs : K.single.card = G.single.card := card_image_of_injective _ hi
  have hd : K.double.card = G.double.card := card_image_of_injective _ ht
  have hl : length K = length G := by simp only [length,hs,hd]
  refine ⟨⟨?_, swap_free hG.2.1, ?_⟩, hs, hl⟩
  · have ho : occupied K = (occupied G).image Prod.swap := by
      simp only [K,occupied,image_union,image_biUnion,image_insert,image_singleton,
        biUnion_image,T]
    rw [ho,card_image_of_injective _ hi,hs,hd]
    exact hG.1
  · rintro k hk ⟨B,hB⟩
    apply hG.2.2 k (hl ▸ hk)
    refine ⟨fun a => (B a).transpose, fun x y => ?_⟩
    have hform : displayedForm G x y = displayedForm K y x := by
      simp only [K, displayedForm, sum_image hi.injOn, sum_image ht.injOn, T,
        Prod.fst_swap, Prod.snd_swap, mul_comm (y _)]
    rw [hform, hB]
    apply sum_congr rfl
    intro a _
    congr 1
    rw [sum_comm]
    apply sum_congr rfl
    intro i _
    apply sum_congr rfl
    intro j _
    simp only [Matrix.transpose_apply]
    ring

lemma swap_admissible (hG : Admissible G) :
    ∃ K : Configuration n m, Admissible K ∧ K.single.card = G.single.card ∧
      length K = length G := ⟨_,transpose_result hG⟩

lemma row_budget (hG : Admissible G) (a b : Fin m) (hab : a ≠ b) :
    (G.double.filter fun e => (Equiv.swap a b e.1.1, e.1.2) ∈ G.single ∧
      (Equiv.swap a b e.2.1, e.2.2) ∈ G.single).card +
      2 * (univ.filter fun j => (a,j) ∈ G.single ∧ (b,j) ∈ G.single).card ≤ 2 := by
  let T (e : Cell m n × Cell m n) := (e.1.swap,e.2.swap)
  have hi : Function.Injective (@Prod.swap (Fin m) (Fin n)) :=
    fun _ _ h => by simpa using congrArg Prod.swap h
  have ht : Function.Injective T := by
    intro e d h
    have h' : (e.1.swap,e.2.swap) = (d.1.swap,d.2.swap) := h
    exact Prod.ext (hi (Prod.mk.inj h').1) (hi (Prod.mk.inj h').2)
  have mem (i : Fin m) (j : Fin n) : (j,i) ∈ G.single.image Prod.swap ↔ (i,j) ∈ G.single :=
    by
      constructor
      · intro h
        obtain ⟨c,hc,h⟩ := mem_image.mp h
        have h' : c = (i,j) := hi h
        exact h' ▸ hc
      · intro h
        exact mem_image.mpr ⟨(i,j),h,rfl⟩
  have hK : Admissible (⟨G.single.image Prod.swap,G.double.image T⟩ : Configuration n m) :=
    (transpose_result hG).1
  have h := column_budget hK a b hab
  simpa only [filter_image,card_image_of_injective _ ht,Function.comp_apply,T,
    Prod.fst_swap,Prod.snd_swap,mem] using h

-- Comparing coefficients by a mixed finite difference. No polynomial
-- infrastructure is needed, and repeated row/column indices are allowed.
set_option maxHeartbeats 800000 in
lemma polarize {I J : Type} [Fintype I] [Fintype J]
    (A : I → Matrix (Fin m) (Fin n) ℝ) (B : J → Matrix (Fin m) (Fin n) ℝ)
    (h : ∀ (x : Fin m → ℝ) (y : Fin n → ℝ),
      (∑ a, (∑ i, ∑ j, A a i j * x i * y j)^2) =
        ∑ b, (∑ i, ∑ j, B b i j * x i * y j)^2)
    (i p : Fin m) (j q : Fin n) :
    (∑ a, A a i j * A a p q) + (∑ a, A a i q * A a p j) =
      (∑ b, B b i j * B b p q) + (∑ b, B b i q * B b p j) := by
  let X (i : Fin m) := fun r => if r = i then (1:ℝ) else 0
  let Y (j : Fin n) := fun s => if s = j then (1:ℝ) else 0
  let L (M : Matrix (Fin m) (Fin n) ℝ) (x : Fin m → ℝ) (y : Fin n → ℝ) :=
    ∑ r, ∑ s, M r s * x r * y s
  have term (M : Matrix (Fin m) (Fin n) ℝ) :
      8 * (M i j * M p q + M i q * M p j) =
      (L M (X i + X p) (Y j + Y q))^2 - (L M (X i + X p) (Y j - Y q))^2 -
      (L M (X i - X p) (Y j + Y q))^2 + (L M (X i - X p) (Y j - Y q))^2 := by
    have hx (x u : Fin m → ℝ) (y : Fin n → ℝ) :
        L M (x + u) y = L M x y + L M u y ∧
        L M (x - u) y = L M x y - L M u y := by
      simp [L,mul_add,add_mul,mul_sub,sub_mul,sum_add_distrib,sum_sub_distrib]
    have hy (x : Fin m → ℝ) (y v : Fin n → ℝ) :
        L M x (y + v) = L M x y + L M x v ∧
        L M x (y - v) = L M x y - L M x v := by
      simp [L,mul_add,mul_sub,sum_add_distrib,sum_sub_distrib]
    have basis (r : Fin m) (s : Fin n) : L M (X r) (Y s) = M r s := by
      simp [L,X,Y,mul_ite]
    simp only [(hx _ _ _).1, (hx _ _ _).2, (hy _ _ _).1, (hy _ _ _).2, basis]
    ring
  apply mul_left_cancel₀ (by norm_num : (8 : ℝ) ≠ 0)
  rw [← sum_add_distrib, ← sum_add_distrib, Finset.mul_sum, Finset.mul_sum]
  simp only [term, sum_add_distrib, sum_sub_distrib]
  unfold L
  rw [h,h,h,h]

-- An elementary Gram rigidity certificate. Every competing representation
-- has a symmetric Gram difference D, alternating across a rectangle.
-- A hole kills its row. Once D vanishes between the ends of a double,
-- the competing coefficient vectors there must actually coincide.
set_option maxHeartbeats 1500000 in
lemma rigid (hsep : ∀ e ∈ G.double, e.1 ≠ e.2 ∧ e.1 ∉ G.single ∧ e.2 ∉ G.single ∧
      ∀ d ∈ G.double, e ≠ d → e.1 ≠ d.1 ∧ e.1 ≠ d.2 ∧ e.2 ≠ d.1 ∧ e.2 ≠ d.2)
    (cert : ∀ D : Cell m n → Cell m n → ℝ,
      (∀ c d, D c d = D d c) →
      (∀ i p j q, D (i,j) (p,q) + D (i,q) (p,j) = 0) →
      (∀ c ∉ occupied G, ∀ d, D c d = 0) →
      (∀ e ∈ G.double, D e.1 e.2 = 0 → ∀ d, D e.1 d = D e.2 d) →
      ∀ c d, D c d = 0) : IsIrreducible G := by
  classical
  rintro k hk ⟨B,hB⟩
  let I := ↥G.single ⊕ ↥G.double
  let M (c : Cell m n) : Matrix (Fin m) (Fin n) ℝ := Matrix.single c.1 c.2 1
  let A : I → Matrix (Fin m) (Fin n) ℝ := Sum.elim (fun c => M c.val)
    (fun e => M e.val.1 + M e.val.2)
  have heval (x : Fin m → ℝ) (y : Fin n → ℝ) :
      (∑ a, (∑ i, ∑ j, A a i j * x i * y j)^2) =
        ∑ b, (∑ i, ∑ j, B b i j * x i * y j)^2 := by
    rw [← hB,Fintype.sum_sum_type]
    simp only [A,Sum.elim_inl,Sum.elim_inr,M,add_eval,entry_eval,one_mul,univ_eq_attach,
      displayedForm]
    rw [sum_attach G.single (fun c => (x c.1 * y c.2)^2),
      sum_attach G.double (fun e => (x e.1.1 * y e.1.2 + x e.2.1 * y e.2.2)^2)]
  let W (c : Cell m n) (i : I) := A i c.1 c.2
  let V (c : Cell m n) (j : Fin k) := B j c.1 c.2
  let P (c : I) : Cell m n := Sum.elim Subtype.val (fun e => e.val.1) c
  have entry (c d : Cell m n) : M c d.1 d.2 = if c = d then 1 else 0 := by
    simp [M,Matrix.single_apply, Prod.ext_iff]
  have hw (i j : I) : W (P i) j = if j = i then 1 else 0 := by
    rcases i with c|e <;> rcases j with d|f
    · have hc : (Sum.inl d : I) = Sum.inl c ↔ d.val = c.val :=
        ⟨fun h => congrArg Subtype.val (Sum.inl.inj h),
          fun h => congrArg Sum.inl (Subtype.ext h)⟩
      simp only [W,P,A,Sum.elim_inl,entry,hc]
    · have h := hsep f.val f.property
      have h₁ := ne_of_mem_of_not_mem c.property h.2.1
      have h₂ := ne_of_mem_of_not_mem c.property h.2.2.1
      simp [W,P,A,Matrix.add_apply,entry,h₁.symm,h₂.symm]
    · have h := ne_of_mem_of_not_mem d.property (hsep e.val e.property).2.1
      simp [W,P,A,entry,h]
    · have h := hsep e.val e.property
      by_cases he : f = e
      · subst f
        simp [W,P,A,Matrix.add_apply,entry,h.1.symm]
      obtain ⟨u,_,v,_⟩ := (hsep f.val f.property).2.2.2 e.val e.property
        (fun h => he (Subtype.ext h))
      have hf : (Sum.inr f : I) ≠ Sum.inr e := fun g => he (Sum.inr.inj g)
      simp [W,P,A,Matrix.add_apply,entry,hf,u,v]
  have hw' (e : ↥G.double) : W e.val.1 = W e.val.2 := by
    funext j
    rcases j with c|f
    · have h := hsep e.val e.property
      have h₁ := ne_of_mem_of_not_mem c.property h.2.1
      have h₂ := ne_of_mem_of_not_mem c.property h.2.2.1
      simp [W,A,entry,h₁,h₂]
    · by_cases he : f = e
      · subst f
        have h := hsep e.val e.property
        simp [W,A,Matrix.add_apply,entry,h.1,h.1.symm]
      obtain ⟨u,v,w,z⟩ := (hsep f.val f.property).2.2.2 e.val e.property
        (fun h => he (Subtype.ext h))
      simp [W,A,Matrix.add_apply,entry,u,v,w,z]
  let D (c d : Cell m n) :=
    (∑ a, W c a * W d a) - ∑ b, V c b * V d b
  have sym (c d) : D c d = D d c := by simp [D,mul_comm]
  have rect (i p j q) : D (i,j) (p,q) + D (i,q) (p,j) = 0 := by
    dsimp only [D,W,V]
    linarith only [polarize A B heval i p j q]
  have diag (c) : D c c = 0 := by
    obtain ⟨i,j⟩ := c
    linarith [rect i i j j]
  have van (v : Fin k → ℝ) (h : ∑ b, v b * v b = 0) : v = 0 := by
    funext b
    have := single_le_sum (f := fun a => v a * v a) (fun a _ => mul_self_nonneg (v a)) (mem_univ b)
    change v b = 0
    nlinarith
  have hd : ∀ c d, D c d = 0 := by
    apply cert D sym rect
    · intro c hc d
      have hz : W c = 0 := by
        funext i
        rcases i with a|e
        · have hn : a.val ≠ c := ne_of_mem_of_not_mem
            (mem_union_left _ a.property : a.val ∈ occupied G) hc
          simp [W,A,entry,hn]
        · have h₁ : e.val.1 ≠ c := ne_of_mem_of_not_mem
            (mem_union_right _ (mem_biUnion.mpr ⟨_,e.property,by simp⟩) : e.val.1 ∈ occupied G) hc
          have h₂ : e.val.2 ≠ c := ne_of_mem_of_not_mem
            (mem_union_right _ (mem_biUnion.mpr ⟨_,e.property,by simp⟩) : e.val.2 ∈ occupied G) hc
          simp [W,A,Matrix.add_apply,entry,h₁,h₂]
      have hv : V c = 0 := van _ (by simpa [D,hz] using diag c)
      simp [D,hz,hv]
    · intro e he hz d
      have hw₁ : W e.1 = W e.2 := hw' ⟨e,he⟩
      have hv : V e.1 - V e.2 = 0 := by
        apply van
        have h₁ := diag e.1
        have h₂ := diag e.2
        have h₃ := sym e.1 e.2
        simp only [D,hw₁] at hz h₁ h₂ h₃
        simp only [Pi.sub_apply,sub_mul,mul_sub,sum_sub_distrib]
        linarith
      simp only [D,hw₁,sub_eq_zero.mp hv]
  let U (i : I) : EuclideanSpace ℝ (Fin k) := WithLp.toLp 2 (V (P i))
  have ho : Orthonormal ℝ U := by
    rw [orthonormal_iff_ite]
    intro i j
    have h := hd (P j) (P i)
    simp only [D] at h
    simp only [U,EuclideanSpace.inner_toLp_toLp,dotProduct,star_trivial,← sub_eq_zero.mp h]
    simp [hw]
    exact Fintype.sum_ite_eq' i (fun x => if x = j then (1:ℝ) else 0)
  have hdim := ho.linearIndependent.fintype_card_le_finrank
  simp [I,length] at hdim hk
  omega

lemma outside_singles {D : Cell m n → Cell m n → ℝ}
    (free : NoFourCycle G.single)
    (sym : ∀ c d, D c d = D d c)
    (rect : ∀ i p j q, D (i,j) (p,q) + D (i,q) (p,j) = 0)
    (out : ∀ c ∉ G.single, ∀ d, D c d = 0) : ∀ c d, D c d = 0 := by
  rintro ⟨i,j⟩ ⟨p,q⟩
  have h := rect i p j q
  by_cases hip : i = p
  · subst p
    linarith [sym (i,j) (i,q)]
  by_cases hjq : j = q
  · subst q
    linarith
  by_cases c₁ : (i,j) ∈ G.single
  · by_cases c₂ : (p,q) ∈ G.single
    · by_cases c₃ : (i,q) ∈ G.single
      · have c₄ : (p,j) ∉ G.single := fun hh => free i p j q hip hjq ⟨c₁,c₃,hh,c₂⟩
        rw [sym (i,q) (p,j),out _ c₄] at h
        simpa using h
      · rw [out _ c₃] at h
        simpa using h
    · rw [sym,out _ c₂]
  · exact out _ c₁ _


-- uses note #2193188
-- uses note #2193191
-- uses note #2193196
lemma independent_singles (E : Finset (Cell m n)) (hE : NoFourCycle E) :
    Admissible (⟨E, ∅⟩ : Configuration m n) := by
  refine ⟨by simp [occupied],hE,rigid (by simp) ?_⟩
  intro D sym rect hole _
  apply outside_singles (G := ⟨E,∅⟩) hE sym rect
  simpa [occupied] using hole

-- uses note #2193197
lemma cap (S : Finset (Cell m n)) : S.card ≤ m*n := by
  simpa [Cell] using card_le_univ S

lemma singles_bound {E : Finset (Cell m n)} (h : NoFourCycle E) :
    E.card ≤ zarankiewicz m n := by
  unfold zarankiewicz
  apply le_csSup
  · refine ⟨m*n,?_⟩
    rintro _ ⟨S,_,rfl⟩
    exact cap S
  · exact ⟨E,h,rfl⟩

lemma max_singles (m n : ℕ) :
    ∃ E : Finset (Cell m n), NoFourCycle E ∧ zarankiewicz m n = E.card := by
  unfold zarankiewicz
  change sSup {r : ℕ | ∃ E : Finset (Cell m n), NoFourCycle E ∧ r = E.card} ∈
    {r : ℕ | ∃ E : Finset (Cell m n), NoFourCycle E ∧ r = E.card}
  apply Nat.sSup_mem
  · exact ⟨0,∅,by simp [NoFourCycle],by simp⟩
  · refine ⟨m*n,?_⟩
    rintro _ ⟨S,_,rfl⟩
    exact cap S

lemma limited_bound (hG : Admissible G) (hz : G.single.card = zarankiewicz m n) :
    length G ≤ secondOrder m n := by
  unfold secondOrder
  apply le_csSup
  · refine ⟨m*n,?_⟩
    rintro _ ⟨K,hK,_,rfl⟩
    have := cap (occupied K)
    have := hK.1
    unfold length
    omega
  · exact ⟨G,hG,hz,rfl⟩

lemma lower (m n : ℕ) : zarankiewicz m n ≤ secondOrder m n := by
  obtain ⟨E,hE,hc⟩ := max_singles m n
  have ht := limited_bound (independent_singles E hE) hc.symm
  simpa [length,hc] using ht

lemma swap_z_le (m n : ℕ) : zarankiewicz m n ≤ zarankiewicz n m := by
  obtain ⟨E,hE,hc⟩ := max_singles m n
  rw [hc]
  have hi : Function.Injective (@Prod.swap (Fin m) (Fin n)) :=
    fun _ _ h => by simpa using congrArg Prod.swap h
  simpa only [card_image_of_injective _ hi] using singles_bound (swap_free hE)

lemma swap_z (m n : ℕ) : zarankiewicz m n = zarankiewicz n m :=
  le_antisymm (swap_z_le _ _) (swap_z_le _ _)

lemma swap_second_le (m n : ℕ) : secondOrder m n ≤ secondOrder n m := by
  obtain ⟨E,hE,hc⟩ := max_singles m n
  unfold secondOrder at *
  apply csSup_le
  · exact ⟨_,⟨E,∅⟩,independent_singles E hE,hc.symm,rfl⟩
  rintro _ ⟨G,hG,hz,rfl⟩
  obtain ⟨K,hK,hks,hkl⟩ := swap_admissible hG
  rw [← hkl]
  exact limited_bound hK (hks.trans (hz.trans (swap_z _ _)))

lemma swap_second (m n : ℕ) : secondOrder m n = secondOrder n m :=
  le_antisymm (swap_second_le _ _) (swap_second_le _ _)

-- uses note #2193208
lemma two_lower (hm : 2 ≤ m) : m+1 ≤ zarankiewicz m 2 := by
  let p : Fin m := ⟨0,by omega⟩
  let E : Finset (Cell m 2) :=
    ((univ : Finset (Fin m)) ×ˢ ({0} : Finset (Fin 2))) ∪ {(p,1)}
  have unique (i : Fin m) (h : (i,1) ∈ E) : i = p := by simpa [E] using h
  have hf : NoFourCycle E := by
    rintro i k j l hik hjl ⟨h₁,h₂,h₃,h₄⟩
    fin_cases j <;> fin_cases l
    · exact hjl rfl
    · exact hik ((unique i h₂).trans (unique k h₄).symm)
    · exact hik ((unique i h₁).trans (unique k h₃).symm)
    · exact hjl rfl
  have hc : E.card = m+1 := by
    unfold E
    rw [card_union_of_disjoint (by simp)]
    simp
  exact hc ▸ singles_bound hf

lemma sharp_two {G : Configuration m 2} (hm : 2 ≤ m) (hG : Admissible G) :
    length G ≤ secondOrder m 2 + limitedHoleCount m 2 / 3 := by
  have := cap (occupied G)
  have := hG.1
  have := two_columns hG
  have := lower m 2
  have := two_lower hm
  unfold length limitedHoleCount
  omega

lemma column_count {E : Finset (Cell m n)} :
    E.card ≤ ∑ j : Fin n, (univ.filter fun i => (i,j) ∈ E).card := by
  let C (j : Fin n) := (univ.filter fun i => (i,j) ∈ E) ×ˢ ({j} : Finset _)
  have hsub : E ⊆ univ.biUnion C := by
    rintro ⟨i,j⟩ hij
    exact mem_biUnion.mpr ⟨j,mem_univ _,mem_product.mpr ⟨mem_filter.mpr ⟨mem_univ _,hij⟩,by simp⟩⟩
  simpa [C] using (card_le_card hsub).trans card_biUnion_le

lemma triple_bound {E : Finset (Cell m n)} (hE : NoFourCycle E)
    (a b c : Fin n) (hab : a ≠ b) (hac : a ≠ c) (hbc : b ≠ c) :
    (univ.filter fun i => (i,a) ∈ E).card + (univ.filter fun i => (i,b) ∈ E).card +
      (univ.filter fun i => (i,c) ∈ E).card ≤ m+3 := by
  let S (j : Fin n) := univ.filter (fun i => (i,j) ∈ E)
  change (S a).card + (S b).card + (S c).card ≤ m+3
  have hc' (j k : Fin n) (hne : j ≠ k) : (S j ∩ S k).card ≤ 1 := by
    refine card_le_one.mpr ?_
    intro i hi p hp
    by_contra hip
    obtain ⟨h₁,h₂⟩ := mem_inter.mp hi
    obtain ⟨h₃,h₄⟩ := mem_inter.mp hp
    exact hE i p j k hip hne ⟨(mem_filter.mp h₁).2, (mem_filter.mp h₂).2,
      (mem_filter.mp h₃).2, (mem_filter.mp h₄).2⟩
  have h₀ := hc' a b hab
  have h₁ := hc' a c hac
  have h₂ := hc' b c hbc
  have h₃ : ((S a ∪ S b) ∩ S c).card ≤ 2 := by
    rw [union_inter_distrib_right]
    exact (card_union_le _ _).trans (by omega)
  have h₄ := card_union_add_card_inter (S a) (S b)
  have h₅ := card_union_add_card_inter (S a ∪ S b) (S c)
  have h₆ : (S a ∪ S b ∪ S c).card ≤ m := by simpa using card_le_univ (S a ∪ S b ∪ S c)
  omega

lemma three_upper (m : ℕ) : zarankiewicz m 3 ≤ m+3 := by
  obtain ⟨E,hE,hc⟩ := max_singles m 3
  rw [hc]
  apply column_count.trans
  rw [Fin.sum_univ_three]
  exact triple_bound hE 0 1 2 (by decide) (by decide) (by decide)

lemma five_four_upper : zarankiewicz 5 4 ≤ 10 := by
  obtain ⟨E,hE,hc⟩ := max_singles 5 4
  rw [hc]
  apply column_count.trans
  rw [Fin.sum_univ_four]
  have h₀ := triple_bound hE 0 1 2 (by decide) (by decide) (by decide)
  have h₁ := triple_bound hE 0 1 3 (by decide) (by decide) (by decide)
  have h₂ := triple_bound hE 0 2 3 (by decide) (by decide) (by decide)
  have h₃ := triple_bound hE 1 2 3 (by decide) (by decide) (by decide)
  omega

-- The two columns of the chain are shifted copies. Vanishing propagates
-- from the end holes, first between these columns and then into column zero.
set_option maxHeartbeats 1000000 in
lemma chain_certificate {G : Configuration m 3} (free : NoFourCycle G.single)
    (edges : ∀ e, e ∈ G.double ↔ e.1.2 = 2 ∧ e.2.2 = 1 ∧
      3 ≤ e.1.1.val ∧ e.2.1.val = e.1.1.val+1)
    (holes : ∀ (i : Fin m) (j : Fin 3),
      (i.val = 0 ∧ j = 0) ∨ (i.val = 1 ∧ j = 2) ∨ (i.val = 2 ∧ j = 1) ∨
      (i.val = 3 ∧ j = 1) ∨ (i.val+1 = m ∧ 3 ≤ i.val ∧ j = 2) →
      (i,j) ∉ occupied G)
    (D : Cell m 3 → Cell m 3 → ℝ) (sym : ∀ c d, D c d = D d c)
    (rect : ∀ i p j q, D (i,j) (p,q) + D (i,q) (p,j) = 0)
    (hole : ∀ c ∉ occupied G, ∀ d, D c d = 0)
    (link : ∀ e ∈ G.double, D e.1 e.2 = 0 → ∀ d, D e.1 d = D e.2 d) :
    ∀ c d, D c d = 0 := by
  have col (i p : Fin m) (j : Fin 3) : D (i,j) (p,j) = 0 := by linarith [rect i p j j]
  have slide : ∀ t : ℕ, ∀ i u : Fin m, i.val = t → 3 ≤ t → u.val = t+1 →
      ∀ d, D (i,2) d = D (u,1) d := by
    intro t
    induction t using Nat.strong_induction_on with
    | h t ih =>
      intro i u hi ht hu
      have he : ((i,2),(u,1)) ∈ G.double := (edges _).mpr ⟨rfl,rfl,by change 3 ≤ i.val; omega,
        by change u.val = i.val+1; omega⟩
      apply link _ he
      change D (i,2) (u,1) = 0
      have h := rect i u 2 1
      by_cases h3 : t = 3
      · rw [hole _ (holes i 1 (by omega))] at h
        simpa using h
      let v : Fin m := ⟨t-1,by omega⟩
      rw [← ih (t-1) (by omega) v i rfl (by omega) (by omega), col] at h
      simpa using h
  have left : ∀ t : ℕ, ∀ i : Fin m, i.val = t → 3 ≤ t → ∀ d, D (i,1) d = 0 := by
    intro t
    induction t using Nat.strong_induction_on with
    | h t ih =>
      intro i hi ht
      by_cases h3 : t = 3
      · exact hole _ (holes i 1 (by omega))
      let u : Fin m := ⟨t-1,by omega⟩
      have hu : u.val = t-1 := rfl
      have hs := slide (t-1) u i rfl (by omega) (by omega)
      rintro ⟨p,j⟩
      fin_cases j
      · change D (i,1) (p,0) = 0
        by_cases hp : p.val = 0
        · rw [sym,hole _ (holes p 0 (by omega))]
        by_cases hp' : p.val = 2
        · have h := rect i p 1 0
          rw [sym (i,0),hole _ (holes p 1 (by omega))] at h
          simpa using h
        rw [← hs]
        have h := rect u p 2 0
        rw [sym (u,0)] at h
        by_cases hb : p.val = 1 ∨ p.val+1 = m
        · rw [hole _ (holes p 2 (by omega))] at h
          simpa using h
        let q : Fin m := ⟨p.val+1,by omega⟩
        rw [slide p.val p q rfl (by omega) rfl, sym (q,1)] at h
        have h' := rect u q 0 1
        rw [ih (t-1) (by omega) u hu (by omega)] at h'
        linarith
      · exact col _ _ _
      · rw [← hs]
        exact col _ _ _
  apply outside_singles (G := G) free sym rect
  intro c hc d
  by_cases ho : c ∈ occupied G
  · obtain ⟨⟨⟨i,j⟩,⟨u,v⟩⟩,he,hc'⟩ := mem_biUnion.mp ((mem_union.mp ho).resolve_left hc)
    have h := (edges _).mp he
    change j = 2 ∧ v = 1 ∧ 3 ≤ i.val ∧ u.val = i.val+1 at h
    obtain ⟨rfl,rfl,hi,hu⟩ := h
    simp only [mem_insert,mem_singleton] at hc'
    rcases hc' with rfl|rfl
    · rw [slide i.val i u rfl hi hu]
      exact left _ u rfl (by omega) d
    · exact left _ u rfl (by omega) d
  · exact hole _ ho _

lemma count_disjoint (hsep : ∀ e ∈ G.double, e.1 ≠ e.2 ∧ e.1 ∉ G.single ∧ e.2 ∉ G.single ∧
      ∀ d ∈ G.double, e ≠ d → e.1 ≠ d.1 ∧ e.1 ≠ d.2 ∧ e.2 ≠ d.1 ∧ e.2 ≠ d.2) :
    (occupied G).card = G.single.card + 2 * G.double.card := by
  let P (e : Cell m n × Cell m n) : Finset (Cell m n) := {e.1,e.2}
  have hs : Disjoint G.single (G.double.biUnion P) := by
    refine disjoint_left.mpr ?_
    intro c hc h
    obtain ⟨e,he,hc'⟩ := mem_biUnion.mp h
    have hu := hsep e he
    simp only [P,mem_insert,mem_singleton] at hc'
    rcases hc' with rfl|rfl
    · exact hu.2.1 hc
    · exact hu.2.2.1 hc
  have hd : (↑G.double : Set _).PairwiseDisjoint P := by
    intro e he d hd hne
    obtain ⟨u,v,w,z⟩ := (hsep e he).2.2.2 d hd hne
    simp [P,u.symm,v.symm,w.symm,z.symm]
  change (G.single ∪ G.double.biUnion P).card = _
  rw [card_union_of_disjoint hs,card_biUnion hd]
  have hw : ∑ e ∈ G.double, (P e).card = ∑ _e ∈ G.double, 2 :=
    sum_congr rfl fun e he => card_pair (hsep e he).1
  rw [hw]
  simp [mul_comm]

-- A three-column packing. The first three rows carry the three distinct
-- two-element subsets. Later rows have a single in column zero and the
-- remaining two columns are joined into one open chain.
set_option maxHeartbeats 1500000 in
lemma three_grid (hm : 3 ≤ m) :
    ∃ G : Configuration m 3, Admissible G ∧ G.single.card = m+3 ∧ G.double.card = m-4 := by
  let u : Fin m := ⟨0,by omega⟩
  let v : Fin m := ⟨1,by omega⟩
  let w : Fin m := ⟨2,by omega⟩
  let A := (univ.erase u) ×ˢ ({0} : Finset (Fin 3))
  let B := ({u,v} : Finset _) ×ˢ ({1} : Finset (Fin 3))
  let C := ({u,w} : Finset _) ×ˢ ({2} : Finset (Fin 3))
  let E := A ∪ B ∪ C
  have hc : E.card = m+3 := by
    have col (i j : Fin 3) (hne : i ≠ j) (S T : Finset (Fin m)) :
        Disjoint (S ×ˢ {i}) (T ×ˢ {j}) := by
      refine disjoint_left.mpr ?_
      rintro ⟨p,q⟩ h₁ h₂
      exact hne ((mem_singleton.mp (mem_product.mp h₁).2).symm.trans
        (mem_singleton.mp (mem_product.mp h₂).2))
    have ha : Disjoint A B := col _ _ (by decide) _ _
    have hb : Disjoint (A ∪ B) C := disjoint_union_left.mpr
      ⟨col _ _ (by decide) _ _,col _ _ (by decide) _ _⟩
    have huv : u ≠ v := by simp [u,v]
    have huw : u ≠ w := by simp [u,w]
    unfold E
    rw [card_union_of_disjoint hb,card_union_of_disjoint ha]
    simp [A,B,C,huv,huw]
    omega
  have memE (i : Fin m) (j : Fin 3) : (i,j) ∈ E ↔
      (i.val ≠ 0 ∧ j = 0) ∨ ((i.val = 0 ∨ i.val = 1) ∧ j = 1) ∨
      ((i.val = 0 ∨ i.val = 2) ∧ j = 2) := by
    have hu : i = u ↔ i.val = 0 := Fin.ext_iff
    have hv : i = v ↔ i.val = 1 := Fin.ext_iff
    have hw : i = w ↔ i.val = 2 := Fin.ext_iff
    simp only [E,A,B,C,mem_union,mem_product,mem_insert,mem_singleton,mem_erase,
      mem_univ, and_true, ne_eq, hu,hv,hw,or_assoc]
  have hf : NoFourCycle E := by
    intro i p j q hip hjq h
    simp only [memE] at h
    omega
  let e (t : Fin (m-4)) : Cell m 3 × Cell m 3 :=
    ((⟨t.val+3,by omega⟩,2),(⟨t.val+4,by omega⟩,1))
  let D := univ.image e
  have he : Function.Injective e := by
    intro i j h
    simp [e,Fin.ext_iff] at h
    exact Fin.ext h
  have hd : D.card = m-4 := by simp [D,card_image_of_injective _ he]
  have memD (d) : d ∈ D ↔ d.1.2 = 2 ∧ d.2.2 = 1 ∧ 3 ≤ d.1.1.val ∧ d.2.1.val = d.1.1.val+1 := by
    constructor
    · intro h
      obtain ⟨t,_,rfl⟩ := mem_image.mp h
      simp [e]
    · rintro ⟨hj,hq,hi,hp⟩
      refine mem_image.mpr ⟨⟨d.1.1.val-3,by omega⟩,mem_univ _,?_⟩
      apply Prod.ext <;> apply Prod.ext <;> simp [e,Fin.ext_iff] <;> omega
  let G : Configuration m 3 := ⟨E,D⟩
  have hsep : ∀ a ∈ D, a.1 ≠ a.2 ∧ a.1 ∉ E ∧ a.2 ∉ E ∧
      ∀ d ∈ D, a ≠ d → a.1 ≠ d.1 ∧ a.1 ≠ d.2 ∧ a.2 ≠ d.1 ∧ a.2 ≠ d.2 := by
    rintro ⟨⟨i,j⟩,⟨p,q⟩⟩ ha
    rw [memD] at ha
    dsimp only at ha
    simp only [memE,ne_eq,Prod.mk.injEq]
    refine ⟨by omega,by omega,by omega,?_⟩
    rintro ⟨⟨i',j'⟩,⟨p',q'⟩⟩ hd' hn
    rw [memD] at hd'
    dsimp only at hd'
    simp only [Prod.mk.injEq] at hn ⊢
    omega
  refine ⟨G, ⟨count_disjoint hsep,hf,rigid hsep ?_⟩,hc,hd⟩
  apply chain_certificate hf memD
  intro i j hij h
  rcases mem_union.mp h with hE|hD
  · have := (memE i j).mp hE
    omega
  obtain ⟨⟨⟨p,q⟩,⟨r,s⟩⟩,hd',hh⟩ := mem_biUnion.mp hD
  have h' := (memD _).mp hd'
  simp only [mem_insert,mem_singleton,Prod.mk.injEq] at hh
  dsimp only at h'
  omega

-- A six-cycle with leaf rows and columns. This rules out the
-- full-row plus full-column star as an extremal singleton set.
set_option maxHeartbeats 600000 in
lemma cycle_lower (hm : 3 ≤ m) (hn : 3 ≤ n) : m+n ≤ zarankiewicz m n := by
  let u : Fin m := ⟨0,by omega⟩
  let v : Fin m := ⟨1,by omega⟩
  let w : Fin m := ⟨2,by omega⟩
  let a : Fin n := ⟨0,by omega⟩
  let b : Fin n := ⟨1,by omega⟩
  let c : Fin n := ⟨2,by omega⟩
  let S := (univ.erase u) ×ˢ ({a} : Finset _)
  let T := ({u} : Finset _) ×ˢ (univ.erase a)
  let U : Finset (Cell m n) := {(v,b),(w,c)}
  let E := S ∪ T ∪ U
  have hc : E.card = m+n := by
    have hst : Disjoint S T := by
      refine disjoint_left.mpr ?_
      rintro ⟨i,j⟩ hs ht
      exact (mem_erase.mp (mem_product.mp hs).1).1 (mem_singleton.mp (mem_product.mp ht).1)
    have hu : Disjoint (S ∪ T) U := by simp [S,T,U,u,v,w,a,b,c]
    have hv : (v,b) ≠ (w,c) := by simp [v,w]
    unfold E
    rw [card_union_of_disjoint hu,card_union_of_disjoint hst]
    simp [S,T,U,hv]
    omega
  have hmem (i : Fin m) (j : Fin n) : (i,j) ∈ E ↔
      (i.val ≠ 0 ∧ j.val = 0) ∨ (i.val = 0 ∧ j.val ≠ 0) ∨
      (i.val = 1 ∧ j.val = 1) ∨ (i.val = 2 ∧ j.val = 2) := by
    simp [E,S,T,U,u,v,w,a,b,c,Fin.ext_iff]
    omega
  have hf : NoFourCycle E := by
    intro i p j q hip hjq h
    simp only [hmem] at h
    omega
  exact hc ▸ singles_bound hf

-- If no rectangle has exactly one marked corner, two rows sharing
-- a missing column have identical supports. This forces a small star.
set_option maxHeartbeats 800000 in
lemma one_corner (hm : 4 ≤ m) (hn : 4 ≤ n) {E : Finset (Cell m n)}
    (hf : NoFourCycle E) (hc : m+n ≤ E.card) :
    ∃ (i p : Fin m) (a b : Fin n), (i,b) ∈ E ∧ (i,a) ∉ E ∧
      (p,a) ∉ E ∧ (p,b) ∉ E := by
  classical
  by_contra! h
  let S (i : Fin m) := univ.filter fun j => (i,j) ∈ E
  have mem (i j) : j ∈ S i ↔ (i,j) ∈ E := by simp [S]
  have inter (i p : Fin m) (hip : i ≠ p) : (S i ∩ S p).card ≤ 1 := by
    refine card_le_one.mpr ?_
    intro a ha b hb
    obtain ⟨u,v⟩ := mem_inter.mp ha
    obtain ⟨w,z⟩ := mem_inter.mp hb
    by_contra hab
    exact hf i p a b hip hab ⟨(mem _ _).mp u,(mem _ _).mp w,(mem _ _).mp v,(mem _ _).mp z⟩
  have cover (i p : Fin m) (hi : 2 ≤ (S i).card) (hip : i ≠ p) :
      S i ∪ S p = univ := by
    apply eq_univ_of_forall
    intro a
    by_contra ha
    rw [mem_union,mem,mem,not_or] at ha
    have hsub : S i ⊆ S i ∩ S p := by
      intro b hb
      exact mem_inter.mpr ⟨hb,(mem _ _).mpr (h i p a b ((mem _ _).mp hb) ha.1 ha.2)⟩
    have := (card_le_card hsub).trans (inter i p hip)
    omega
  have many : ∃ i p : Fin m, i ≠ p ∧ 2 ≤ (S i).card ∧ 2 ≤ (S p).card := by
    have hsum : E.card ≤ ∑ i, (S i).card := by
      let F (i : Fin m) := ({i} : Finset _) ×ˢ S i
      have hsub : E ⊆ univ.biUnion F := by
        rintro ⟨i,j⟩ hij
        exact mem_biUnion.mpr ⟨i,mem_univ _,mem_product.mpr ⟨by simp,(mem _ _).mpr hij⟩⟩
      simpa [F] using (card_le_card hsub).trans card_biUnion_le
    obtain ⟨i,hi⟩ : ∃ i, 2 ≤ (S i).card := by
      by_contra! ht
      have hb := sum_le_card_nsmul univ (fun j => (S j).card) 1 (by intro j _; exact Nat.le_of_lt_succ (ht j))
      simp at hb
      omega
    by_contra! ht
    have hb := sum_le_card_nsmul (univ.erase i) (fun j => (S j).card) 1
      (by intro j hj; exact Nat.le_of_lt_succ (ht i j (mem_erase.mp hj).1.symm hi))
    have hu : (S i).card ≤ n := by simpa using card_le_univ (S i)
    simp at hb
    rw [← add_sum_erase _ _ (mem_univ i)] at hsum
    omega
  obtain ⟨i,p,hip,hi,hp⟩ := many
  have high (j : Fin m) : 2 ≤ (S j).card := by
    by_cases hji : j = i
    · exact hji ▸ hi
    by_cases hjp : j = p
    · exact hjp ▸ hp
    have h₁ := card_union_le (S i) (S j)
    have h₂ := card_union_le (S p) (S j)
    rw [cover i j hi (Ne.symm hji),card_univ,Fintype.card_fin] at h₁
    rw [cover p j hp (Ne.symm hjp),card_univ,Fintype.card_fin] at h₂
    have h₃ := card_union_add_card_inter (S i) (S p)
    rw [cover i p hi hip,card_univ,Fintype.card_fin] at h₃
    have h₄ := inter i p hip
    omega
  let a : Fin n := ⟨0,by omega⟩
  let b : Fin n := ⟨1,by omega⟩
  let T (c : Fin n) := univ.filter fun r => c ∈ S r
  have tall (c : Fin n) : m ≤ (T c).card + 1 := by
    have hc' : (T c)ᶜ.card ≤ 1 := by
      refine card_le_one.mpr ?_
      intro r hr s hs
      by_contra hrs
      have hu : c ∈ S r ∪ S s := by rw [cover r s (high r) hrs]; exact mem_univ _
      rcases mem_union.mp hu with u|u
      · exact mem_compl.mp hr (mem_filter.mpr ⟨mem_univ _,u⟩)
      · exact mem_compl.mp hs (mem_filter.mpr ⟨mem_univ _,u⟩)
    have := card_add_card_compl (T c)
    rw [Fintype.card_fin] at this
    omega
  have hsmall : (T a ∩ T b).card ≤ 1 := by
    apply card_le_one.mpr
    intro r hr s hs
    simp only [T,mem_inter,mem_filter,mem,mem_univ,true_and] at hr hs
    by_contra hrs
    exact hf r s a b hrs (by simp [a,b]) ⟨hr.1,hr.2,hs⟩
  have h₁ := tall a
  have h₂ := tall b
  have h₃ := card_union_add_card_inter (T a) (T b)
  have h₄ : (T a ∪ T b).card ≤ m := by simpa using card_le_univ (T a ∪ T b)
  omega

-- An anchored double uses one marked and one empty cross-corner.
-- The anchor row and column each meet only one end of any double.
-- Two competing nonorthogonal labels would force a rectangle of singles
-- between their anchors, even when both labels are doubles.
set_option maxHeartbeats 800000 in
lemma anchor_packing (hf : NoFourCycle G.single)
    (sep : ∀ e ∈ G.double, e.1 ≠ e.2 ∧ e.1 ∉ G.single ∧ e.2 ∉ G.single ∧
      ∀ d ∈ G.double, e ≠ d → e.1 ≠ d.1 ∧ e.1 ≠ d.2 ∧ e.2 ≠ d.1 ∧ e.2 ≠ d.2)
    (ha : ∀ e ∈ G.double, (e.1.1,e.2.2) ∈ G.single ∧ (e.2.1,e.1.2) ∉ occupied G ∧
      (∀ s, (e.1.1,s) ∈ occupied G → s ≠ e.1.2 → (e.1.1,s) ∈ G.single) ∧
      (∀ r, (r,e.2.2) ∈ occupied G → r ≠ e.2.1 → (r,e.2.2) ∈ G.single)) :
    Admissible G := by
  refine ⟨count_disjoint sep,hf,rigid sep ?_⟩
  intro D sym rect hole link
  have col (u v : Fin m) (j : Fin n) : D (u,j) (v,j) = 0 := by linarith [rect u v j j]
  have row (u : Fin m) (j k : Fin n) : D (u,j) (u,k) = 0 := by
    linarith [rect u u j k,sym (u,j) (u,k)]
  have heq : ∀ e ∈ G.double, ∀ d, D e.1 d = D e.2 d := by
    rintro ⟨⟨i,a⟩,⟨p,b⟩⟩ he
    apply link _ he
    have h := rect i p a b
    rw [sym (i,b),hole _ (ha _ he).2.1] at h
    simpa using h
  have nonzero (c d : Cell m n) (h : D c d ≠ 0) : c ∈ occupied G := by
    by_contra hn
    exact h (hole _ hn d)
  have vanish : ∀ e ∈ G.double, ∀ d, D e.1 d = 0 := by
    rintro ⟨⟨i,a⟩,⟨p,b⟩⟩ he ⟨r,s⟩
    have eq : ∀ d, D (i,a) d = D (p,b) d := heq _ he
    obtain ⟨hib,_,hrow,hcol⟩ := ha _ he
    have cross (u : Fin m) (v : Fin n) (hn : D (i,a) (u,v) ≠ 0) :
        u ≠ i ∧ v ≠ b ∧ (i,v) ∈ G.single ∧ (u,b) ∈ G.single := by
      have hn' : D (p,b) (u,v) ≠ 0 := by rw [← eq]; exact hn
      have hri : u ≠ i := fun h => hn (by rw [h,row])
      have hrp : u ≠ p := fun h => hn' (by rw [h,row])
      have hsa : v ≠ a := fun h => hn (by rw [h,col])
      have hsb : v ≠ b := fun h => hn' (by rw [h,col])
      have h₂ := nonzero (i,v) (u,a) (by intro h; exact hn (by linarith [rect i u a v]))
      have h₃ := nonzero (u,b) (p,v)
        (by rw [sym]; intro h; exact hn' (by linarith [rect p u b v]))
      exact ⟨hri,hsb,hrow v h₂ hsa,hcol u h₃ hrp⟩
    change D (i,a) (r,s) = 0
    by_contra hn
    have h₁ := nonzero (r,s) (i,a) (by rw [sym]; exact hn)
    rcases mem_union.mp h₁ with hs|hd
    · obtain ⟨hri,hsb,h₂,h₃⟩ := cross r s hn
      exact hf r i s b hri hsb ⟨hs,h₃,h₂,hib⟩
    obtain ⟨⟨⟨u,v⟩,⟨w,z⟩⟩,hf',hh⟩ := mem_biUnion.mp hd
    have hrel : D (i,a) (u,v) = D (i,a) (w,z) := by
      rw [sym (i,a) (u,v),sym (i,a) (w,z)]
      exact heq _ hf' _
    have hx : D (i,a) (u,v) ≠ 0 := by
      simp only [mem_insert,mem_singleton,Prod.mk.injEq] at hh
      rcases hh with ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩
      · exact hn
      · rwa [hrel]
    obtain ⟨hui,_,_,hub⟩ := cross u v hx
    obtain ⟨_,hzb,hiz,_⟩ := cross w z (hrel ▸ hx)
    exact hf u i z b hui hzb ⟨(ha _ hf').1,hub,hiz,hib⟩
  apply outside_singles (G := G) hf sym rect
  intro c hc d
  by_cases h : c ∈ occupied G
  · obtain ⟨e,he,hc'⟩ := mem_biUnion.mp ((mem_union.mp h).resolve_left hc)
    simp only [mem_insert,mem_singleton] at hc'
    rcases hc' with rfl|rfl
    · exact vanish _ he d
    · rw [← heq e he]; exact vanish _ he d
  exact hole _ h _

lemma insert_diagonal {E : Finset (Cell m n)} (hf : NoFourCycle E)
    {i p : Fin m} {a b : Fin n} (hib : (i,b) ∈ E)
    (hia : (i,a) ∉ E) (hpa : (p,a) ∉ E) (hpb : (p,b) ∉ E) :
    Admissible (⟨E,{((i,a),(p,b))}⟩ : Configuration m n) := by
  let G : Configuration m n := ⟨E,{((i,a),(p,b))}⟩
  have hip : i ≠ p := fun h => hpb (h ▸ hib)
  have hab : a ≠ b := fun h => hia (h.symm ▸ hib)
  have sep : ∀ e ∈ G.double, e.1 ≠ e.2 ∧ e.1 ∉ G.single ∧ e.2 ∉ G.single ∧
      ∀ d ∈ G.double, e ≠ d → e.1 ≠ d.1 ∧ e.1 ≠ d.2 ∧ e.2 ≠ d.1 ∧ e.2 ≠ d.2 := by
    simp [G,hip,hia,hpb]
  apply anchor_packing (G := G) hf sep
  intro e he
  obtain rfl := mem_singleton.mp he
  refine ⟨hib, by simp [G,occupied,hip.symm,hab,hpa],?_,?_⟩
  · intro j hj hn
    simpa [G,occupied,hip,hn] using hj
  · intro r hr hn
    simpa [G,occupied,hab.symm,hn] using hr

lemma strict_lower (hm : 4 ≤ m) (hn : 4 ≤ n) :
    zarankiewicz m n + 1 ≤ secondOrder m n := by
  obtain ⟨E,hf,hc⟩ := max_singles m n
  have h := cycle_lower (m := m) (n := n) (by omega) (by omega)
  obtain ⟨i,p,a,b,h₁,h₂,h₃,h₄⟩ := one_corner hm hn hf (hc ▸ h)
  have hu := limited_bound (insert_diagonal hf h₁ h₂ h₃ h₄) hc.symm
  simpa [length,hc] using hu

-- The five distinct column pairs other than {0,1} are the rows.
-- The two anchored doubles use disjoint row pairs and column pairs.
set_option maxHeartbeats 1500000 in
set_option maxRecDepth 4000 in
lemma five_four_lower : 12 ≤ secondOrder 5 4 := by
  let G : Configuration 5 4 :=
    ⟨{(0,0),(0,3),(1,1),(1,3),(2,1),(2,2),(3,0),(3,2),(4,2),(4,3)},
      {((0,2),(1,0)), ((2,3),(3,1))}⟩
  have hG : Admissible G := by
    apply anchor_packing
    · unfold NoFourCycle
      dsimp only [G]
      decide +kernel
    · dsimp only [G]
      decide +kernel
    · dsimp only [G,occupied]
      decide +kernel
  have hlen : length G = 12 := by dsimp only [G,length]; decide +kernel
  have hs : G.single.card = 10 := by dsimp only [G]; decide +kernel
  rw [← hlen]
  exact limited_bound hG (le_antisymm (singles_bound hG.2.1) (hs ▸ five_four_upper))

-- The first residual problem asks for a limited witness from a perfect
-- packing just one single short of extremality. Five holes suffice here
-- since the parent step asks only about limited hole counts at least six.
def H1 : Prop :=
  ∀ m n : ℕ, 4 ≤ n → n ≤ m → 10 ≤ m+n → ∀ G : Configuration m n, Admissible G →
    G.single.card + 1 = zarankiewicz m n → (occupied G).card = m*n →
    (∀ a b : Fin n, a ≠ b →
      (G.double.filter fun e => (e.1.1, Equiv.swap a b e.1.2) ∈ G.single ∧
        (e.2.1, Equiv.swap a b e.2.2) ∈ G.single).card +
        2 * (univ.filter fun i => (i,a) ∈ G.single ∧ (i,b) ∈ G.single).card ≤ 2) →
    (∀ a b : Fin m, a ≠ b →
      (G.double.filter fun e => (Equiv.swap a b e.1.1, e.1.2) ∈ G.single ∧
        (Equiv.swap a b e.2.1, e.2.2) ∈ G.single).card +
        2 * (univ.filter fun j => (a,j) ∈ G.single ∧ (b,j) ∈ G.single).card ≤ 2) →
    (∀ K : Configuration m n, K.single.card = zarankiewicz m n → NoFourCycle K.single →
      (occupied K).card = K.single.card + 2*K.double.card →
      (∀ e ∈ K.double, (e.1.1,e.2.2) ∈ K.single ∧ (e.2.1,e.1.2) ∉ occupied K ∧
        (∀ s, (e.1.1,s) ∈ occupied K → s ≠ e.1.2 → (e.1.1,s) ∈ K.single) ∧
        (∀ i, (i,e.2.2) ∈ occupied K → i ≠ e.2.1 → (i,e.2.2) ∈ K.single)) →
      (occupied K).card + 7 ≤ m*n) →
    ∃ L : Configuration m n, Admissible L ∧ L.single.card = zarankiewicz m n ∧
      m*n ≤ (occupied L).card + 5

-- For higher total deficit r, it suffices to construct a limited packing
-- leaving at most 3r holes. The strict density cutoff discards the range
-- covered by augmenting a maximum set with a single double.
def H2 : Prop :=
  ∀ m n : ℕ, 4 ≤ n → n ≤ m → 10 ≤ m+n → ∀ G : Configuration m n, Admissible G →
    G.single.card < zarankiewicz m n →
    (∀ a b : Fin n, a ≠ b →
      (G.double.filter fun e => (e.1.1, Equiv.swap a b e.1.2) ∈ G.single ∧
        (e.2.1, Equiv.swap a b e.2.2) ∈ G.single).card +
        2 * (univ.filter fun i => (i,a) ∈ G.single ∧ (i,b) ∈ G.single).card ≤ 2) →
    (∀ a b : Fin m, a ≠ b →
      (G.double.filter fun e => (Equiv.swap a b e.1.1, e.1.2) ∈ G.single ∧
        (Equiv.swap a b e.2.1, e.2.2) ∈ G.single).card +
        2 * (univ.filter fun j => (a,j) ∈ G.single ∧ (b,j) ∈ G.single).card ≤ 2) →
    ∀ r : ℕ, r = (zarankiewicz m n - G.single.card) + (m*n - (occupied G).card) →
      2 ≤ r → zarankiewicz m n + 3*r + 4 ≤ m*n →
      (∀ K : Configuration m n, K.single.card = zarankiewicz m n → NoFourCycle K.single →
      (occupied K).card = K.single.card + 2*K.double.card →
      (∀ e ∈ K.double, (e.1.1,e.2.2) ∈ K.single ∧ (e.2.1,e.1.2) ∉ occupied K ∧
        (∀ s, (e.1.1,s) ∈ occupied K → s ≠ e.1.2 → (e.1.1,s) ∈ K.single) ∧
        (∀ i, (i,e.2.2) ∈ occupied K → i ≠ e.2.1 → (i,e.2.2) ∈ K.single)) →
        (occupied K).card + 3*r + 2 ≤ m*n) →
      ∃ L : Configuration m n, Admissible L ∧ L.single.card = zarankiewicz m n ∧
        m*n ≤ (occupied L).card + 3*r

lemma witness_cost {L : Configuration m n} (hL : Admissible L)
    (hz : L.single.card = zarankiewicz m n) {b : ℕ} (hc : m*n ≤ (occupied L).card + b) :
    limitedHoleCount m n ≤ b := by
  have := hL.1
  have hu := limited_bound hL hz
  unfold length at hu
  unfold limitedHoleCount
  omega

-- uses note #2193203
lemma obstruction (hn : 2 ≤ n) (hm : n ≤ m) (hh : 6 ≤ limitedHoleCount m n)
    (hG : Admissible G) (hbad : secondOrder m n + limitedHoleCount m n / 3 < length G) :
    4 ≤ n ∧ 10 ≤ m+n ∧ 7 ≤ limitedHoleCount m n ∧ G.single.card < zarankiewicz m n ∧
      3 * ((zarankiewicz m n - G.single.card) + (m*n - (occupied G).card)) + 2 ≤
        limitedHoleCount m n := by
  by_cases hn2 : n = 2
  · subst n
    exact False.elim (not_lt_of_ge (sharp_two hm hG) hbad)
  by_cases hn3 : n = 3
  · subst n
    obtain ⟨K,hK,hs,hd⟩ := three_grid hm
    have hz : K.single.card = zarankiewicz m 3 :=
      le_antisymm (singles_bound hK.2.1) (by rw [hs]; exact three_upper _)
    have hocc := hK.1
    have ht := witness_cost hK hz (b := 5) (by omega)
    omega
  have hn4 : 4 ≤ n := by omega
  have hs := singles_bound hG.2.1
  rcases hs.eq_or_lt with he|hlt
  · exact False.elim (not_lt_of_ge ((limited_bound hG he).trans (Nat.le_add_right _ _)) hbad)
  let r := (zarankiewicz m n - G.single.card) + (m*n - (occupied G).card)
  have hc := cap (occupied G)
  have he := hG.1
  have hid : 2 * length G + r = 2 * secondOrder m n + limitedHoleCount m n := by
    unfold limitedHoleCount at hh ⊢
    unfold length
    omega
  have hr : 3*r + 2 ≤ limitedHoleCount m n := by omega
  have hseven : 7 ≤ limitedHoleCount m n := by omega
  have room : zarankiewicz m n + 9 ≤ m*n := by
    have := strict_lower (le_trans hn4 hm) hn4
    unfold limitedHoleCount at hseven
    omega
  have hm5 : 5 ≤ m := by
    by_contra! hsmall
    have h₄ : m = 4 := by omega
    have h₄' : n = 4 := by omega
    have hbase := cycle_lower (m := m) (n := n) (by omega) (by omega)
    rw [show m*n = 16 by rw [h₄, h₄']] at room
    omega
  have hsize : 10 ≤ m+n := by
    by_contra! hsmall
    have hm' : m = 5 := by omega
    have hn' : n = 4 := by omega
    subst m n
    unfold limitedHoleCount at hseven
    have := five_four_lower
    have := five_four_upper
    omega
  exact ⟨hn4,hsize,hseven,hlt,hr⟩

-- A violation can always be oriented with the smaller side second.
lemma orient
    (hbad : secondOrder m n + limitedHoleCount m n / 3 < augmented m n) :
    ∃ (u v : ℕ) (K : Configuration u v), (u = m ∧ v = n ∨ u = n ∧ v = m) ∧
      v ≤ u ∧ Admissible K ∧ limitedHoleCount u v = limitedHoleCount m n ∧
      secondOrder u v + limitedHoleCount u v / 3 < length K := by
  obtain ⟨G,hG,hg⟩ : ∃ G : Configuration m n, Admissible G ∧
      secondOrder m n + limitedHoleCount m n / 3 < length G := by
    by_contra! h
    apply not_lt_of_ge _ hbad
    unfold augmented
    apply csSup_le
    · exact ⟨0,⟨∅,∅⟩,independent_singles ∅ (by simp [NoFourCycle]), by simp [length]⟩
    rintro _ ⟨G,hG,rfl⟩
    exact h G hG
  rcases le_total n m with h|h
  · exact ⟨m,n,G,.inl ⟨rfl,rfl⟩,h,hG,rfl,hg⟩
  obtain ⟨K,hK,_,hl⟩ := swap_admissible hG
  have heq : limitedHoleCount n m = limitedHoleCount m n := by
    unfold limitedHoleCount
    rw [Nat.mul_comm m n, swap_z m n, swap_second m n]
  refine ⟨n,m,K,.inr ⟨rfl,rfl⟩,h,hK,heq,?_⟩
  rwa [heq,hl,swap_second n m]

-- Unconditional cases of the step, independent of both remaining hypotheses.
theorem small_cases (hm : 2 ≤ m) (hn : 2 ≤ n) (hh : 6 ≤ limitedHoleCount m n)
    (hs : min m n ≤ 3 ∨ m+n ≤ 9 ∨ limitedHoleCount m n = 6) :
    augmented m n ≤ secondOrder m n + limitedHoleCount m n / 3 := by
  by_contra! hbad
  obtain ⟨u,v,K,h,hvu,hK,he,hk⟩ := orient hbad
  obtain ⟨hv,hsum,hseven,_⟩ := obstruction (by omega) hvu (by omega) hK hk
  omega

lemma sorted_bound (h₁ : H1) (h₂ : H2) (hn : 2 ≤ n) (hm : n ≤ m)
    (hh : 6 ≤ limitedHoleCount m n) (hG : Admissible G) :
    length G ≤ secondOrder m n + limitedHoleCount m n / 3 := by
  by_contra! hbad
  obtain ⟨hn4,hsize,hseven,hlt,hr⟩ := obstruction hn hm hh hG hbad
  let r := (zarankiewicz m n - G.single.card) + (m*n - (occupied G).card)
  have cut : zarankiewicz m n + 3*r + 4 ≤ m*n := by
    have := strict_lower (le_trans hn4 hm) hn4
    unfold limitedHoleCount at hr
    omega
  have packs (b : ℕ) (hb : b ≤ limitedHoleCount m n) :
      ∀ K : Configuration m n, K.single.card = zarankiewicz m n → NoFourCycle K.single →
      (occupied K).card = K.single.card + 2*K.double.card →
      (∀ e ∈ K.double, (e.1.1,e.2.2) ∈ K.single ∧ (e.2.1,e.1.2) ∉ occupied K ∧
        (∀ s, (e.1.1,s) ∈ occupied K → s ≠ e.1.2 → (e.1.1,s) ∈ K.single) ∧
        (∀ i, (i,e.2.2) ∈ occupied K → i ≠ e.2.1 → (i,e.2.2) ∈ K.single)) →
      (occupied K).card + b ≤ m*n := by
    intro K hz hf ho ha
    have hl := limited_bound (anchor_packing hf (endpoints_of_count ho) ha) hz
    have hc' := cap (occupied K)
    unfold length at hl
    unfold limitedHoleCount at hb
    omega
  have hc := cap (occupied G)
  have localBound := column_budget hG
  have rowBound := row_budget hG
  by_cases h : r = 1
  · obtain ⟨L,hL,hz,hc'⟩ := h₁ m n hn4 hm hsize G hG (by omega) (by omega)
      localBound rowBound (packs 7 hseven)
    have := witness_cost hL hz hc'
    omega
  obtain ⟨L,hL,hz,hc'⟩ := h₂ m n hn4 hm hsize G hG hlt localBound rowBound
    r rfl (by omega) cut (packs _ hr)
  have := witness_cost hL hz hc'
  omega

theorem main : H1 → H2 → OMA.R_arxiv_2610_22875_R1.H2 := by
  intro h₁ h₂ m n hm hn hh
  by_contra! hbad
  obtain ⟨u,v,K,h,hvu,hK,he,hk⟩ := orient hbad
  exact not_lt_of_ge (sorted_bound h₁ h₂ (by omega) hvu (by omega) hK) hk

end OMA.R_arxiv_2610_22875_R1_H2_R1
