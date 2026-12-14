import FormalConjectures.ErdosProblems.«765»

/-!
# Erdős Problem 765 — Disproof of the `n/4 + O(n^(1/2))` Second Term (Ma–Yang 2023)

Direct formalization of Section 5 (Eq. 14) of Ma–Yang (2023, arXiv:2107.11601), showing that for
`n_m = 400 * m^2 + 26 * m + 1` (`q = 20 * m`, `r = 6 * m`, `m ≥ 10`),
`ex(n_m; C_4) ≤ n_m * (20 * m + 1) / 2`, which lies at least `30 * m^2 - O(m)` below
`n_m^(3/2) / 2 + n_m / 4`, refuting `ex(n; C_4) - n^(3/2)/2 - n/4 = O(n^(1/2))`.
-/

-- Problem: Erdős Problem 765 — second term
-- Upstream: formal-conjectures FormalConjectures/ErdosProblems/765.lean:75 (declaration Erdos765.erdos_765.variants.second_term)
-- Credit: @kDylanHayes

namespace Erdos765MY

open Finset Filter Real SimpleGraph Asymptotics

-- ### Part 1: Basic consequences of C4-freeness

lemma no_c4_of_free {n : ℕ} {G : SimpleGraph (Fin n)}
    (hfree : (SimpleGraph.cycleGraph 4).Free G)
    {a b c d : Fin n} (hab : a ≠ b) (hac : a ≠ c) (had : a ≠ d)
    (hbc : b ≠ c) (hbd : b ≠ d) (hcd : c ≠ d)
    (h1 : G.Adj a b) (h2 : G.Adj b c) (h3 : G.Adj c d) (h4 : G.Adj d a) : False := by
  let f : Fin 4 → Fin n := fun i =>
    match i with
    | ⟨0, _⟩ => a
    | ⟨1, _⟩ => b
    | ⟨2, _⟩ => c
    | ⟨3, _⟩ => d
  have hinj : Function.Injective f := by
    intro i j hij
    fin_cases i <;> fin_cases j <;> simp only [f] at hij <;>
      first | rfl | exact absurd hij hab | exact absurd hij hac | exact absurd hij had | exact absurd hij.symm hab | exact absurd hij hbc | exact absurd hij hbd | exact absurd hij.symm hac | exact absurd hij.symm hbc | exact absurd hij hcd | exact absurd hij.symm had | exact absurd hij.symm hbd | exact absurd hij.symm hcd
  have hcopy : (SimpleGraph.cycleGraph 4) ⊑ G := by
    refine ⟨⟨⟨f, ?_⟩, hinj⟩⟩
    intro i j hij
    fin_cases i <;> fin_cases j <;> simp only [cycleGraph_adj, f] at hij ⊢ <;>
      first | exact absurd hij (by decide) | exact h1 | exact h1.symm | exact h2 | exact h2.symm | exact h3 | exact h3.symm | exact h4 | exact h4.symm
  exact hfree hcopy

lemma card_inter_neighborFinset_le_one {n : ℕ} {G : SimpleGraph (Fin n)}
    [DecidableRel G.Adj] (hfree : (SimpleGraph.cycleGraph 4).Free G)
    {u v : Fin n} (huv : u ≠ v) :
    (G.neighborFinset u ∩ G.neighborFinset v).card ≤ 1 := by
  by_contra hgt
  push Not at hgt
  obtain ⟨x, hx, y, hy, hxy⟩ := one_lt_card.mp hgt
  obtain ⟨hxu, hxv⟩ := mem_inter.mp hx
  obtain ⟨hyu, hyv⟩ := mem_inter.mp hy
  rw [mem_neighborFinset] at hxu hxv hyu hyv
  exact no_c4_of_free hfree hxu.ne huv hyu.ne hxv.ne.symm hxy hyv.ne hxu hxv.symm hyv hyu.symm

lemma disjoint_neighborFinset_erase {n : ℕ} {G : SimpleGraph (Fin n)}
    [DecidableRel G.Adj] (hfree : (SimpleGraph.cycleGraph 4).Free G)
    {v u₁ u₂ : Fin n} (hu₁ : u₁ ∈ G.neighborFinset v) (hu₂ : u₂ ∈ G.neighborFinset v)
    (hne : u₁ ≠ u₂) :
    Disjoint ((G.neighborFinset u₁).erase v) ((G.neighborFinset u₂).erase v) := by
  rw [Finset.disjoint_left]
  intro w hw₁ hw₂
  have hwv : w ≠ v := (mem_erase.mp hw₁).1
  have h1 : G.Adj u₁ w := (mem_neighborFinset G u₁ w).mp (mem_erase.mp hw₁).2
  have h2 : G.Adj u₂ w := (mem_neighborFinset G u₂ w).mp (mem_erase.mp hw₂).2
  have hv1 : G.Adj v u₁ := (mem_neighborFinset G v u₁).mp hu₁
  have hv2 : G.Adj v u₂ := (mem_neighborFinset G v u₂).mp hu₂
  exact no_c4_of_free hfree hv1.ne hwv.symm hv2.ne h1.ne hne h2.ne.symm hv1 h1 h2.symm hv2.symm

-- ### Part 2: Deficiency and Ma-Yang Lemmas 3.2 and 3.3

def defic {n : ℕ} (q : ℕ) (G : SimpleGraph (Fin n)) [DecidableRel G.Adj] (v : Fin n) : ℤ :=
  (q + 1 : ℤ) - (G.degree v : ℤ)

lemma lemma_3_2 {n : ℕ} (q : ℕ) {G : SimpleGraph (Fin n)} [DecidableRel G.Adj]
    (hfree : (SimpleGraph.cycleGraph 4).Free G) (v : Fin n) :
    (q : ℤ) * (G.degree v : ℤ) - (n : ℤ) + 1 ≤ ∑ u ∈ G.neighborFinset v, defic q G u := by
  have hdisj : Set.PairwiseDisjoint (G.neighborFinset v : Set (Fin n))
      (fun u => (G.neighborFinset u).erase v) := by
    intro u₁ hu₁ u₂ hu₂ hne
    exact disjoint_neighborFinset_erase hfree hu₁ hu₂ hne
  have hsub : (G.neighborFinset v).biUnion (fun u => (G.neighborFinset u).erase v) ⊆
      (univ : Finset (Fin n)).erase v := by
    intro w hw
    obtain ⟨u, _, hwu⟩ := mem_biUnion.mp hw
    exact mem_erase.mpr ⟨(mem_erase.mp hwu).1, mem_univ w⟩
  have hcard : ∑ u ∈ G.neighborFinset v, (G.degree u - 1) ≤ n - 1 := by
    have h1 : ∑ u ∈ G.neighborFinset v, ((G.neighborFinset u).erase v).card ≤ n - 1 := by
      calc ∑ u ∈ G.neighborFinset v, ((G.neighborFinset u).erase v).card
          = ((G.neighborFinset v).biUnion (fun u => (G.neighborFinset u).erase v)).card :=
            (card_biUnion hdisj).symm
        _ ≤ ((univ : Finset (Fin n)).erase v).card := card_le_card hsub
        _ = n - 1 := by simp
    have h2 : ∀ u ∈ G.neighborFinset v, ((G.neighborFinset u).erase v).card = G.degree u - 1 := by
      intro u hu
      have hvu : v ∈ G.neighborFinset u := by
        rw [mem_neighborFinset] at hu ⊢; exact hu.symm
      rw [card_erase_of_mem hvu, card_neighborFinset_eq_degree]
    rwa [sum_congr rfl h2] at h1
  have hsum_cast : (∑ u ∈ G.neighborFinset v, ((G.degree u : ℤ) - 1)) ≤ (n : ℤ) - 1 := by
    have hge1 : ∀ u ∈ G.neighborFinset v, 1 ≤ G.degree u := by
      intro u hu
      have hvu : v ∈ G.neighborFinset u := by
        rw [mem_neighborFinset] at hu ⊢; exact hu.symm
      rw [← card_neighborFinset_eq_degree]
      grind
    have hcast : ∑ u ∈ G.neighborFinset v, ((G.degree u : ℤ) - 1) =
        ((∑ u ∈ G.neighborFinset v, (G.degree u - 1) : ℕ) : ℤ) := by
      rw [Nat.cast_sum]
      refine sum_congr rfl fun u hu => ?_
      rw [Nat.cast_sub (hge1 u hu), Nat.cast_one]
    rw [hcast]
    have hn1 : 1 ≤ n := by
      have : 0 < Fintype.card (Fin n) := Fintype.card_pos_iff.mpr ⟨v⟩
      rw [Fintype.card_fin] at this; omega
    omega
  have heq : ∑ u ∈ G.neighborFinset v, defic q G u =
      (q : ℤ) * (G.degree v : ℤ) - ∑ u ∈ G.neighborFinset v, ((G.degree u : ℤ) - 1) := by
    unfold defic
    have h1 : ∀ u ∈ G.neighborFinset v,
        (q + 1 : ℤ) - (G.degree u : ℤ) = (q : ℤ) - ((G.degree u : ℤ) - 1) := fun _ _ => by ring
    rw [sum_congr rfl h1, sum_sub_distrib, sum_const,
      card_neighborFinset_eq_degree, nsmul_eq_mul, mul_comm]
  linarith

lemma sq_sum_le_card_mul_sum_sq {α : Type*} (S : Finset α) (g : α → ℤ) :
    (∑ x ∈ S, g x) ^ 2 ≤ (S.card : ℤ) * ∑ x ∈ S, (g x) ^ 2 := by
  have h0 : 0 ≤ ∑ x ∈ S, ∑ y ∈ S, (g x - g y) ^ 2 :=
    sum_nonneg fun x _ => sum_nonneg fun y _ => sq_nonneg _
  have hexp : ∑ x ∈ S, ∑ y ∈ S, (g x - g y) ^ 2 =
      2 * ((S.card : ℤ) * ∑ x ∈ S, (g x) ^ 2 - (∑ x ∈ S, g x) ^ 2) := by
    have h1 : ∀ x ∈ S, ∑ y ∈ S, (g x - g y) ^ 2 =
        (S.card : ℤ) * (g x) ^ 2 - 2 * g x * (∑ y ∈ S, g y) + ∑ y ∈ S, (g y) ^ 2 := by
      intro x _
      have : ∀ y ∈ S, (g x - g y) ^ 2 = (g x) ^ 2 - 2 * g x * g y + (g y) ^ 2 := fun _ _ => by ring
      rw [sum_congr rfl this, sum_add_distrib, sum_sub_distrib,
        sum_const, nsmul_eq_mul, ← mul_sum]
    rw [sum_congr rfl h1, sum_add_distrib, sum_sub_distrib,
      ← mul_sum, ← sum_mul, sum_const, nsmul_eq_mul]
    have h2 : ∑ x ∈ S, 2 * g x = 2 * ∑ x ∈ S, g x := (mul_sum S g 2).symm
    rw [h2]; ring
  linarith

lemma lemma_3_3 {n : ℕ} {G : SimpleGraph (Fin n)} [DecidableRel G.Adj]
    (hfree : (SimpleGraph.cycleGraph 4).Free G)
    (v : Fin n) (I : Finset (Fin n)) (hI : I ⊆ G.neighborFinset v) (hIne : I.Nonempty)
    (hL_ge : (n : ℤ) - (I.card : ℤ) ≤
      2 * (G.edgeFinset.card : ℤ) - (∑ u ∈ I, (G.degree u : ℤ)) +
        ((I.card : ℤ) - 1) * (G.degree v : ℤ) - (n : ℤ) * (I.card : ℤ) + (I.card : ℤ)) :
    let k : ℤ := (I.card : ℤ)
    let s : ℤ := ∑ u ∈ I, (G.degree u : ℤ)
    let L : ℤ := 2 * (G.edgeFinset.card : ℤ) - s + (k - 1) * (G.degree v : ℤ) - (n : ℤ) * k + k
    L * (L - ((n : ℤ) - k)) ≤
      ((n : ℤ) - s + k - 1) * ((n : ℤ) - s + k - 2) * ((n : ℤ) - k) := by
  classical
  intro k s L
  let X : Finset (Fin n) := I.biUnion (fun u => G.neighborFinset u)
  -- |X| = s - k + 1
  have hXcard : (X.card : ℤ) = s - k + 1 := by
    have hvX : v ∈ X := by
      obtain ⟨u₀, hu₀⟩ := hIne
      refine mem_biUnion.mpr ⟨u₀, hu₀, ?_⟩
      rw [mem_neighborFinset]
      exact ((mem_neighborFinset G v u₀).mp (hI hu₀)).symm
    have hXeq : X = insert v (I.biUnion (fun u => (G.neighborFinset u).erase v)) := by grind
    have hv_not : v ∉ I.biUnion (fun u => (G.neighborFinset u).erase v) := by simp
    have hdisj : Set.PairwiseDisjoint (I : Set (Fin n)) (fun u => (G.neighborFinset u).erase v) := by
      intro u₁ hu₁ u₂ hu₂ hne
      exact disjoint_neighborFinset_erase hfree (hI hu₁) (hI hu₂) hne
    have hcard_nat : X.card = 1 + ∑ u ∈ I, (G.degree u - 1) := by
      rw [hXeq, card_insert_of_notMem hv_not, card_biUnion hdisj, add_comm]
      congr 1
      refine sum_congr rfl fun u hu => ?_
      have hvu : v ∈ G.neighborFinset u := (mem_neighborFinset G u v).mpr
        ((mem_neighborFinset G v u).mp (hI hu)).symm
      rw [card_erase_of_mem hvu, card_neighborFinset_eq_degree]
    have hge1 : ∀ u ∈ I, 1 ≤ G.degree u := by
      intro u hu
      have hvu : v ∈ G.neighborFinset u := (mem_neighborFinset G u v).mpr
        ((mem_neighborFinset G v u).mp (hI hu)).symm
      rw [← card_neighborFinset_eq_degree]
      grind
    rw [hcard_nat, Nat.cast_add, Nat.cast_one, Nat.cast_sum]
    have hsum : ∑ u ∈ I, ((G.degree u - 1 : ℕ) : ℤ) = s - k := by aesop
    omega
  let Y : Finset (Fin n) := univ \ X
  have hYcard : (Y.card : ℤ) = (n : ℤ) - s + k - 1 := by
    have h1 : Y.card + X.card = n := by
      simpa [Y] using card_sdiff_add_card_eq_card (subset_univ X)
    omega
  -- Count ordered 2-paths (a, w, b) with w ∉ I, a ≠ b ∈ Y, w ~ a, w ~ b
  let dY (w : Fin n) : ℕ := (G.neighborFinset w ∩ Y).card
  -- Upper bound: each ordered pair (a, b) ∈ Y.offDiag has at most 1 common neighbor w
  have hub : ∑ w ∈ univ \ I, dY w * (dY w - 1) ≤ Y.card * (Y.card - 1) := by
    let P : Finset ((Fin n × Fin n) × Fin n) :=
      (univ \ I).biUnion (fun w => ((G.neighborFinset w ∩ Y).offDiag).image (fun ab => (ab, w)))
    have hPcard : P.card = ∑ w ∈ univ \ I, dY w * (dY w - 1) := by
      rw [card_biUnion]
      · refine sum_congr rfl fun w _ => ?_
        rw [card_image_of_injective _ (fun _ _ h => (Prod.mk.inj h).1),
          offDiag_card, Nat.mul_sub_left_distrib, mul_one]
      · intro w₁ _ w₂ _ hne
        rw [Function.onFun, Finset.disjoint_left]
        intro x hx₁ hx₂
        obtain ⟨_, _, rfl⟩ := mem_image.mp hx₁
        obtain ⟨_, _, heq⟩ := mem_image.mp hx₂
        exact hne (Prod.mk.inj heq).2.symm
    have hPinj : Set.InjOn Prod.fst (P : Set ((Fin n × Fin n) × Fin n)) := by
      rintro ⟨⟨a, b⟩, w₁⟩ h₁ ⟨⟨a', b'⟩, w₂⟩ h₂ hfst
      simp only at hfst
      rcases Prod.mk.inj hfst with ⟨rfl, rfl⟩
      obtain ⟨u₁, _, h₁'⟩ := mem_biUnion.mp (mem_coe.mp h₁)
      obtain ⟨_, h₁od, h₁eq⟩ := mem_image.mp h₁'
      rcases Prod.mk.inj h₁eq with ⟨h1ab, hu₁eq⟩
      rw [h1ab, hu₁eq] at h₁od
      obtain ⟨u₂, _, h₂'⟩ := mem_biUnion.mp (mem_coe.mp h₂)
      obtain ⟨_, h₂od, h₂eq⟩ := mem_image.mp h₂'
      rcases Prod.mk.inj h₂eq with ⟨h2ab, hu₂eq⟩
      rw [h2ab, hu₂eq] at h₂od
      obtain ⟨ha1, hb1, hab⟩ := mem_offDiag.mp h₁od
      obtain ⟨ha2, hb2, _⟩ := mem_offDiag.mp h₂od
      have hwa1 : G.Adj a w₁ := ((mem_neighborFinset G w₁ a).mp (mem_inter.mp ha1).1).symm
      have hwb1 : G.Adj b w₁ := ((mem_neighborFinset G w₁ b).mp (mem_inter.mp hb1).1).symm
      have hwa2 : G.Adj a w₂ := ((mem_neighborFinset G w₂ a).mp (mem_inter.mp ha2).1).symm
      have hwb2 : G.Adj b w₂ := ((mem_neighborFinset G w₂ b).mp (mem_inter.mp hb2).1).symm
      have hw12 : w₁ = w₂ := by
        by_contra hne
        have h1 : w₁ ∈ G.neighborFinset a ∩ G.neighborFinset b :=
          mem_inter.mpr ⟨(mem_neighborFinset G a w₁).mpr hwa1,
            (mem_neighborFinset G b w₁).mpr hwb1⟩
        have h2 : w₂ ∈ G.neighborFinset a ∩ G.neighborFinset b :=
          mem_inter.mpr ⟨(mem_neighborFinset G a w₂).mpr hwa2,
            (mem_neighborFinset G b w₂).mpr hwb2⟩
        have hle := card_inter_neighborFinset_le_one hfree hab
        dsimp only at hle
        have hlt : 1 < (G.neighborFinset a ∩ G.neighborFinset b).card :=
          one_lt_card.mpr ⟨w₁, h1, w₂, h2, hne⟩
        omega
      grind
    have hPsub : P.image Prod.fst ⊆ Y.offDiag := by grind
    calc ∑ w ∈ univ \ I, dY w * (dY w - 1)
        = P.card := hPcard.symm
      _ = (P.image Prod.fst).card := (card_image_of_injOn hPinj).symm
      _ ≤ Y.offDiag.card := card_le_card hPsub
      _ = Y.card * (Y.card - 1) := by rw [offDiag_card, Nat.mul_sub_left_distrib, mul_one]
  -- Lower bound on ∑_{w ∉ I} dY w ≥ L
  have hdY_nv : ∀ w ∈ G.neighborFinset v \ I, (G.degree w : ℤ) - 1 ≤ (dY w : ℤ) := by
    intro w hw
    have hwN : w ∈ G.neighborFinset v := (Finset.mem_sdiff.mp hw).1
    have hwI : w ∉ I := (Finset.mem_sdiff.mp hw).2
    have hinter : G.neighborFinset w ∩ X ⊆ {v} := by
      intro x hx
      obtain ⟨hxw, hxX⟩ := mem_inter.mp hx
      obtain ⟨u, huI, hxu⟩ := mem_biUnion.mp hxX
      by_contra hxv
      simp only [mem_singleton] at hxv
      have hwu : w ≠ u := fun h => hwI (h ▸ huI)
      have hdisj := disjoint_neighborFinset_erase hfree hwN (hI huI) hwu
      exact Finset.disjoint_left.mp hdisj
        (mem_erase.mpr ⟨hxv, hxw⟩) (mem_erase.mpr ⟨hxv, hxu⟩)
    have hsplit : (G.neighborFinset w ∩ Y).card + (G.neighborFinset w ∩ X).card = G.degree w := by
      have hunion : (G.neighborFinset w ∩ Y) ∪ (G.neighborFinset w ∩ X) = G.neighborFinset w := by grind
      have hdisj : Disjoint (G.neighborFinset w ∩ Y) (G.neighborFinset w ∩ X) := by grind [Finset.disjoint_left]
      rw [← card_union_of_disjoint hdisj, hunion, card_neighborFinset_eq_degree]
    have hle1 : (G.neighborFinset w ∩ X).card ≤ 1 := le_trans (card_le_card hinter) (by simp)
    grind
  have hdY_gen : ∀ w ∈ univ \ I, (G.degree w : ℤ) - k ≤ (dY w : ℤ) := by
    intro w hw
    have hwI : w ∉ I := (Finset.mem_sdiff.mp hw).2
    have hsub : G.neighborFinset w ∩ X ⊆ I.biUnion (fun u => G.neighborFinset w ∩ G.neighborFinset u) := by grind
    have hle_k : (G.neighborFinset w ∩ X).card ≤ I.card := by
      calc (G.neighborFinset w ∩ X).card
          ≤ (I.biUnion (fun u => G.neighborFinset w ∩ G.neighborFinset u)).card := card_le_card hsub
        _ ≤ ∑ u ∈ I, (G.neighborFinset w ∩ G.neighborFinset u).card := card_biUnion_le
        _ ≤ ∑ _u ∈ I, 1 := sum_le_sum fun u hu =>
            card_inter_neighborFinset_le_one hfree (fun h => hwI (h ▸ hu))
        _ = I.card := by simp
    have hsplit : dY w + (G.neighborFinset w ∩ X).card = G.degree w := by
      have hunion : (G.neighborFinset w ∩ Y) ∪ (G.neighborFinset w ∩ X) = G.neighborFinset w := by grind
      have hdisj : Disjoint (G.neighborFinset w ∩ Y) (G.neighborFinset w ∩ X) := by grind [Finset.disjoint_left]
      rw [← card_union_of_disjoint hdisj, hunion, card_neighborFinset_eq_degree]
    omega
  have hL_le : L ≤ ∑ w ∈ univ \ I, (dY w : ℤ) := by
    have hpart : univ \ I = (G.neighborFinset v \ I) ∪ (univ \ G.neighborFinset v) := by grind
    have hdisj_p : Disjoint (G.neighborFinset v \ I) (univ \ G.neighborFinset v) := by grind [Finset.disjoint_left]
    have hsum1 : ∑ w ∈ G.neighborFinset v \ I, ((G.degree w : ℤ) - 1) ≤
        ∑ w ∈ G.neighborFinset v \ I, (dY w : ℤ) := sum_le_sum hdY_nv
    have hsum2 : ∑ w ∈ univ \ G.neighborFinset v, ((G.degree w : ℤ) - k) ≤
        ∑ w ∈ univ \ G.neighborFinset v, (dY w : ℤ) :=
      sum_le_sum fun w hw => hdY_gen w (Finset.mem_sdiff.mpr ⟨mem_univ _, fun h =>
        (Finset.mem_sdiff.mp hw).2 (hI h)⟩)
    have hhandshake : ∑ w : Fin n, (G.degree w : ℤ) = 2 * (G.edgeFinset.card : ℤ) := by
      exact_mod_cast G.sum_degrees_eq_twice_card_edges
    have hsum_deg : ∑ w ∈ univ \ I, (G.degree w : ℤ) = 2 * (G.edgeFinset.card : ℤ) - s := by
      have h1 := sum_sdiff (subset_univ I) (f := fun w : Fin n => (G.degree w : ℤ))
      omega
    have hcard1 : ((G.neighborFinset v \ I).card : ℤ) = (G.degree v : ℤ) - k := by
      have h1 := card_sdiff_add_card_eq_card hI
      rw [card_neighborFinset_eq_degree] at h1
      omega
    have hcard2 : ((univ \ G.neighborFinset v).card : ℤ) = (n : ℤ) - (G.degree v : ℤ) := by
      have h1 := card_sdiff_add_card_eq_card (subset_univ (G.neighborFinset v))
      rw [card_neighborFinset_eq_degree, card_univ, Fintype.card_fin] at h1
      omega
    have hsum_split : ∑ w ∈ univ \ I, (G.degree w : ℤ) =
        ∑ w ∈ G.neighborFinset v \ I, (G.degree w : ℤ) +
        ∑ w ∈ univ \ G.neighborFinset v, (G.degree w : ℤ) := by
      rw [hpart, sum_union hdisj_p]
    have hsum_dY : ∑ w ∈ univ \ I, (dY w : ℤ) =
        ∑ w ∈ G.neighborFinset v \ I, (dY w : ℤ) +
        ∑ w ∈ univ \ G.neighborFinset v, (dY w : ℤ) := by
      rw [hpart, sum_union hdisj_p]
    rw [sum_sub_distrib, sum_const, nsmul_eq_mul, mul_one, hcard1] at hsum1
    rw [sum_sub_distrib, sum_const, nsmul_eq_mul, hcard2] at hsum2
    grind
  -- Apply Cauchy-Schwarz to ∑_{w ∉ I} dY w
  have hcard_c : ((univ \ I).card : ℤ) = (n : ℤ) - k := by
    have h1 := card_sdiff_add_card_eq_card (subset_univ I)
    rw [card_univ, Fintype.card_fin] at h1
    omega
  have hcs := sq_sum_le_card_mul_sum_sq (univ \ I) (fun w => (dY w : ℤ))
  rw [hcard_c] at hcs
  have hub_z : ∑ w ∈ univ \ I, ((dY w : ℤ) ^ 2 - (dY w : ℤ)) ≤
      (Y.card : ℤ) * ((Y.card : ℤ) - 1) := by
    have h1 : ∀ w ∈ univ \ I, ((dY w * (dY w - 1) : ℕ) : ℤ) = (dY w : ℤ) ^ 2 - (dY w : ℤ) := by grind
    have h2 : ((Y.card * (Y.card - 1) : ℕ) : ℤ) = (Y.card : ℤ) * ((Y.card : ℤ) - 1) := by grind
    have h3 : ((∑ w ∈ univ \ I, dY w * (dY w - 1) : ℕ) : ℤ) ≤ ((Y.card * (Y.card - 1) : ℕ) : ℤ) := by omega
    rw [Nat.cast_sum, sum_congr rfl h1, h2] at h3
    exact h3
  rw [sum_sub_distrib] at hub_z
  set S1 : ℤ := ∑ w ∈ univ \ I, (dY w : ℤ)
  set S2 : ℤ := ∑ w ∈ univ \ I, (dY w : ℤ) ^ 2
  have hnk_nn : 0 ≤ (n : ℤ) - k := by omega
  have hstep1 : S1 * (S1 - ((n : ℤ) - k)) ≤ (Y.card : ℤ) * ((Y.card : ℤ) - 1) * ((n : ℤ) - k) := by nlinarith
  have hL_vs_S1 : L * (L - ((n : ℤ) - k)) ≤ S1 * (S1 - ((n : ℤ) - k)) := by nlinarith
  rw [hYcard] at hstep1
  linarith

-- ### Part 3: Ma-Yang Section 5 (Eq. 14) at q = 20*m, r = 6*m, k = 11*m

lemma appendix_B_poly (m s : ℤ) (hm : 10 ≤ m)
    (hs1 : 11 * m * (20 * m + 2) ≤ s)
    (hs2 : s ≤ 400 * m ^ 2 + 37 * m) :
    let q : ℤ := 20 * m
    let k : ℤ := 11 * m
    let n : ℤ := 400 * m ^ 2 + 26 * m + 1
    let L0 : ℤ := n * (q + 1) - s + (k - 1) * (14 * m) - n * k + k
    (n - s + k - 1) * (n - s + k - 2) * (n - k) < L0 * (L0 - (n - k)) := by
  intro q k n L0
  set Gval : ℤ → ℤ := fun x =>
    (n - x + k - 1) * (n - x + k - 2) * (n - k) -
      (n * (q + 1) - x + (k - 1) * (14 * m) - n * k + k) *
      (n * (q + 1) - x + (k - 1) * (14 * m) - n * k + k - (n - k))
  set s1 : ℤ := 11 * m * (20 * m + 2)
  set s2 : ℤ := 400 * m ^ 2 + 37 * m
  have hs12 : 0 < s2 - s1 := by nlinarith only [hm]
  -- Exact quadratic decomposition: (s2 - s1) * Gval s = (s2 - s1) * (n - k - 1) * (s - s1) * (s - s2) + (s2 - s) * Gval s1 + (s - s1) * Gval s2
  have hG1 : Gval s1 < 0 := by
    have h1 : Gval s1 = -3600 * m ^ 5 + 17976 * m ^ 4 - 2365 * m ^ 3 - 298 * m ^ 2 - 10 * m := by ring
    rw [h1]
    have hm3 : 1000 ≤ m ^ 3 := by nlinarith
    have hm4 : 10000 ≤ m ^ 4 := by nlinarith
    nlinarith
  have hG2 : Gval s2 < 0 := by
    have h2 : Gval s2 = -12960000 * m ^ 6 - 1353600 * m ^ 5 + 94656 * m ^ 4 + 4100 * m ^ 3 - 88 * m ^ 2 + 20 * m := by ring
    rw [h2]
    have hm3 : 1000 ≤ m ^ 3 := by nlinarith
    nlinarith
  have hnk1 : 0 < n - k - 1 := by nlinarith only [hm]
  have hprod_le : (s2 - s1) * (n - k - 1) * (s - s1) * (s - s2) ≤ 0 := by
    have h1 : 0 < (s2 - s1) * (n - k - 1) := mul_pos hs12 hnk1
    have h2 : (s - s1) * (s - s2) ≤ 0 := mul_nonpos_of_nonneg_of_nonpos (by linarith) (by linarith)
    nlinarith
  have hGneg : Gval s < 0 := by nlinarith
  simpa only [Gval, L0, sub_lt_zero] using hGneg

lemma ma_yang_eq14 (m n : ℕ) (hm : 10 ≤ m) (hn : n = 400 * m ^ 2 + 26 * m + 1)
    {G : SimpleGraph (Fin n)} [DecidableRel G.Adj]
    (hfree : (SimpleGraph.cycleGraph 4).Free G) :
    2 * G.edgeFinset.card ≤ n * (20 * m + 1) := by
  classical
  set q : ℕ := 20 * m
  set r : ℕ := 6 * m
  by_contra hgt
  push Not at hgt
  let S : Finset (Fin n) := univ.filter (fun v => G.degree v ≤ q)
  let Splus : Finset (Fin n) := univ.filter (fun v => q + 2 ≤ G.degree v)
  -- Claim: every vertex v with d(v) ≥ 14*m has |N(v) ∩ Splus| < 11*m
  have hclaim : ∀ v : Fin n, 14 * m ≤ G.degree v → (G.neighborFinset v ∩ Splus).card < 11 * m := by
    intro v hdv
    by_contra hbig
    push Not at hbig
    obtain ⟨I, hIsub, hIcard⟩ := exists_subset_card_eq hbig
    have hIN : I ⊆ G.neighborFinset v := hIsub.trans inter_subset_left
    have hIne : I.Nonempty := card_pos.mp (by omega)
    set s : ℤ := ∑ u ∈ I, (G.degree u : ℤ)
    -- Lower bound on s: each u ∈ I has degree ≥ q + 2 = 20*m + 2
    have hs1 : 11 * (m : ℤ) * (20 * (m : ℤ) + 2) ≤ s := by
      have h1 : ∀ u ∈ I, (20 * (m : ℤ) + 2) ≤ (G.degree u : ℤ) := fun u hu => by grind
      calc 11 * (m : ℤ) * (20 * (m : ℤ) + 2)
          = (I.card : ℤ) * (20 * (m : ℤ) + 2) := by simp_all
        _ = ∑ _u ∈ I, (20 * (m : ℤ) + 2) := by simp
        _ ≤ ∑ u ∈ I, (G.degree u : ℤ) := sum_le_sum h1
    -- Upper bound on s: s - k = ∑_{u ∈ I} (d(u) - 1) ≤ n - 1, so s ≤ n - 1 + k = 400*m^2 + 37*m
    have hs2 : s ≤ 400 * (m : ℤ) ^ 2 + 37 * (m : ℤ) := by
      have hdisj : Set.PairwiseDisjoint (I : Set (Fin n)) (fun u => (G.neighborFinset u).erase v) := by
        intro u₁ hu₁ u₂ hu₂ hne
        exact disjoint_neighborFinset_erase hfree (hIN hu₁) (hIN hu₂) hne
      have hsub : I.biUnion (fun u => (G.neighborFinset u).erase v) ⊆
          (univ : Finset (Fin n)).erase v := by
        intro w hw
        obtain ⟨u, _, hwu⟩ := mem_biUnion.mp hw
        exact mem_erase.mpr ⟨(mem_erase.mp hwu).1, mem_univ w⟩
      have hge1 : ∀ u ∈ I, 1 ≤ G.degree u := fun u hu => by grind
      have hcard_nat : ∑ u ∈ I, (G.degree u - 1) ≤ n - 1 := by
        have h1 : ∑ u ∈ I, ((G.neighborFinset u).erase v).card ≤ n - 1 := by
          calc ∑ u ∈ I, ((G.neighborFinset u).erase v).card
              = (I.biUnion (fun u => (G.neighborFinset u).erase v)).card := (card_biUnion hdisj).symm
            _ ≤ ((univ : Finset (Fin n)).erase v).card := card_le_card hsub
            _ = n - 1 := by simp
        have h2 : ∀ u ∈ I, ((G.neighborFinset u).erase v).card = G.degree u - 1 := fun u hu => by
          have hvu : v ∈ G.neighborFinset u := (mem_neighborFinset G u v).mpr
            ((mem_neighborFinset G v u).mp (hIN hu)).symm
          rw [card_erase_of_mem hvu, card_neighborFinset_eq_degree]
        rwa [sum_congr rfl h2] at h1
      have hcast : s - (I.card : ℤ) = ((∑ u ∈ I, (G.degree u - 1) : ℕ) : ℤ) := by aesop
      grind
    -- Check L ≥ L0 ≥ n - k
    set kZ : ℤ := 11 * (m : ℤ)
    set nZ : ℤ := 400 * (m : ℤ) ^ 2 + 26 * (m : ℤ) + 1
    set L0 : ℤ := nZ * (20 * (m : ℤ) + 1) - s + (kZ - 1) * (14 * (m : ℤ)) - nZ * kZ + kZ
    set L : ℤ := 2 * (G.edgeFinset.card : ℤ) - s + ((I.card : ℤ) - 1) * (G.degree v : ℤ) - (n : ℤ) * (I.card : ℤ) + (I.card : ℤ)
    have hIcard_z : (I.card : ℤ) = kZ := by omega
    have hn_z : (n : ℤ) = nZ := by grind
    have hL0_le_L : L0 ≤ L := by
      have he : nZ * (20 * (m : ℤ) + 1) ≤ 2 * (G.edgeFinset.card : ℤ) := by grind
      nlinarith
    have hL0_ge_nk : nZ - kZ ≤ L0 := by nlinarith
    have hL_ge_nk : (n : ℤ) - (I.card : ℤ) ≤ L := by omega
    have h33 := lemma_3_3 hfree v I hIN hIne hL_ge_nk
    have hpoly := appendix_B_poly (m : ℤ) s (by exact_mod_cast hm) hs1 hs2
    have hnk_nn : 0 ≤ nZ - kZ := by omega
    have hmono : L0 * (L0 - (nZ - kZ)) ≤ L * (L - (nZ - kZ)) := by
      nlinarith only [hL0_le_L, hL0_ge_nk, hnk_nn]
    grind
  -- Every v ∈ S has |N(v) ∩ Splus| ≤ 14*m - 1
  have hS_deg : ∀ v ∈ S, ((G.neighborFinset v ∩ Splus).card : ℤ) ≤ 14 * (m : ℤ) - 1 := by
    intro v _
    by_cases hdv : 14 * m ≤ G.degree v
    · grind
    · have hle : (G.neighborFinset v ∩ Splus).card ≤ G.degree v := by
        rw [← card_neighborFinset_eq_degree]
        exact card_le_card inter_subset_left
      have : (G.neighborFinset v ∩ Splus).card ≤ 14 * m - 1 := by omega
      have hcast : ((14 * m - 1 : ℕ) : ℤ) = 14 * (m : ℤ) - 1 := by omega
      rw [← hcast]; exact_mod_cast this
  -- Double count W = ∑_{u ∈ Splus} ∑_{v ∈ N(u) ∩ S} defic q G v
  let W : ℤ := ∑ u ∈ Splus, ∑ v ∈ G.neighborFinset u ∩ S, defic q G v
  have hW_lb : 14 * (m : ℤ) * (- ∑ u ∈ Splus, defic q G u) ≤ W := by
    have hterm : ∀ u ∈ Splus, 14 * (m : ℤ) * (- defic q G u) ≤ ∑ v ∈ G.neighborFinset u ∩ S, defic q G v := by
      intro u hu
      have hdu : q + 2 ≤ G.degree u := (mem_filter.mp hu).2
      have hdef_neg : defic q G u ≤ -1 := by unfold defic; omega
      have h32 := lemma_3_2 q hfree u
      -- ∑_{v ∈ N(u)} defic v ≤ ∑_{v ∈ N(u) ∩ S} defic v (since v ∉ S implies defic v ≤ 0)
      have hsub_sum : ∑ v ∈ G.neighborFinset u, defic q G v ≤
          ∑ v ∈ G.neighborFinset u ∩ S, defic q G v := by
        have hsplit := sum_sdiff (inter_subset_left (s₁ := G.neighborFinset u) (s₂ := S))
          (f := defic q G)
        have hnonpos : ∑ v ∈ G.neighborFinset u \ (G.neighborFinset u ∩ S), defic q G v ≤ 0 := by
          apply sum_nonpos
          intro v hv
          have hvnotS : v ∉ S := fun hS =>
            (Finset.mem_sdiff.mp hv).2 (mem_inter.mpr ⟨(Finset.mem_sdiff.mp hv).1, hS⟩)
          simp only [S, mem_filter, mem_univ, true_and, not_le] at hvnotS
          unfold defic; omega
        linarith
      have halg : (q : ℤ) * (G.degree u : ℤ) - (n : ℤ) + 1 =
          -(defic q G u) * (q : ℤ) - (r : ℤ) := by
        have hn_z : (n : ℤ) = 400 * (m : ℤ) ^ 2 + 26 * (m : ℤ) + 1 := by
          have : (n : ℤ) = ((400 * m ^ 2 + 26 * m + 1 : ℕ) : ℤ) := congrArg Nat.cast hn
          grind
        unfold defic; rw [hn_z]; simp only [q, r]; push_cast; ring
      have h14_le : 14 * (m : ℤ) * (- defic q G u) ≤ -(defic q G u) * (q : ℤ) - (r : ℤ) := by
        have hqr : (q : ℤ) - (r : ℤ) = 14 * (m : ℤ) := by omega
        nlinarith
      omega
    calc 14 * (m : ℤ) * (- ∑ u ∈ Splus, defic q G u)
        = ∑ u ∈ Splus, 14 * (m : ℤ) * (- defic q G u) := by
          rw [← sum_neg_distrib, mul_sum]
      _ ≤ W := sum_le_sum hterm
  have hW_ub : W ≤ (14 * (m : ℤ) - 1) * (∑ v ∈ S, defic q G v) := by
    -- Swap sums
    have hswap : W = ∑ v ∈ S, ((G.neighborFinset v ∩ Splus).card : ℤ) * defic q G v := by
      have h1 : W = ∑ u ∈ Splus, ∑ v ∈ S, if G.Adj u v then defic q G v else 0 := by
        refine sum_congr rfl fun u _ => ?_
        rw [← sum_filter]
        congr 1
        ext v; simp [mem_inter, mem_neighborFinset]
        tauto
      rw [h1, sum_comm]
      refine sum_congr rfl fun v _ => ?_
      have h2 : ∑ u ∈ Splus, (if G.Adj u v then defic q G v else 0) =
          ∑ _u ∈ G.neighborFinset v ∩ Splus, defic q G v := by
        rw [← sum_filter]
        congr 1
        ext u; simp [mem_inter, mem_neighborFinset, adj_comm]
        tauto
      rw [h2, sum_const, nsmul_eq_mul]
    rw [hswap, mul_sum]
    refine sum_le_sum fun v hv => ?_
    have hdef_pos : 0 ≤ defic q G v := by
      have := (mem_filter.mp hv).2
      unfold defic; omega
    exact mul_le_mul_of_nonneg_right (hS_deg v hv) hdef_pos
  -- Sum of all deficiencies is negative: f(S) + f(Splus) = n(q+1) - 2e(G) < 0
  have hsum_all : (∑ v ∈ S, defic q G v) + (∑ u ∈ Splus, defic q G u) < 0 := by
    have hhandshake : ∑ v : Fin n, (G.degree v : ℤ) = 2 * (G.edgeFinset.card : ℤ) := by
      exact_mod_cast G.sum_degrees_eq_twice_card_edges
    have htot : ∑ v : Fin n, defic q G v = (n : ℤ) * ((q : ℤ) + 1) - 2 * (G.edgeFinset.card : ℤ) := by
      unfold defic
      rw [sum_sub_distrib, sum_const, card_univ, Fintype.card_fin,
        nsmul_eq_mul, hhandshake]
    have hdisj : Disjoint S Splus := by
      rw [Finset.disjoint_left]
      grind
    have hzero : ∑ v ∈ univ \ (S ∪ Splus), defic q G v = 0 := by
      apply sum_eq_zero
      intro v hv
      have hnot := (Finset.mem_sdiff.mp hv).2
      simp only [mem_union, S, Splus, mem_filter, mem_univ, true_and, not_or, not_le] at hnot
      unfold defic; omega
    have hsplit : ∑ v : Fin n, defic q G v = (∑ v ∈ S, defic q G v) + (∑ u ∈ Splus, defic q G u) := by
      rw [← sum_sdiff (subset_univ (S ∪ Splus)), hzero, zero_add, sum_union hdisj]
    grind
  have hfS_nn : 0 ≤ ∑ v ∈ S, defic q G v := sum_nonneg fun v hv => by
    have := (mem_filter.mp hv).2; unfold defic; omega
  have hm_pos : (0 : ℤ) < 14 * (m : ℤ) := by omega
  nlinarith only [hW_lb, hW_ub, hsum_all, hfS_nn, hm_pos]

lemma extremalNumber_c4_subseq (m : ℕ) (hm : 10 ≤ m) :
    (SimpleGraph.extremalNumber (400 * m ^ 2 + 26 * m + 1) (SimpleGraph.cycleGraph 4) : ℝ) ≤
      ((400 * m ^ 2 + 26 * m + 1 : ℕ) : ℝ) * ((20 * m + 1 : ℕ) : ℝ) / 2 := by
  have hle : SimpleGraph.extremalNumber (400 * m ^ 2 + 26 * m + 1) (SimpleGraph.cycleGraph 4) ≤
      (400 * m ^ 2 + 26 * m + 1) * (20 * m + 1) / 2 := by
    have hcard : Fintype.card (Fin (400 * m ^ 2 + 26 * m + 1)) = 400 * m ^ 2 + 26 * m + 1 :=
      Fintype.card_fin _
    have hiff := extremalNumber_le_iff (V := Fin (400 * m ^ 2 + 26 * m + 1))
      (SimpleGraph.cycleGraph 4) ((400 * m ^ 2 + 26 * m + 1) * (20 * m + 1) / 2)
    rw [hcard] at hiff
    rw [hiff]
    intro G _ hfree
    have h2 := ma_yang_eq14 m (400 * m ^ 2 + 26 * m + 1) hm rfl hfree
    omega
  have hcast : ((SimpleGraph.extremalNumber (400 * m ^ 2 + 26 * m + 1) (SimpleGraph.cycleGraph 4) : ℕ) : ℝ) ≤
      (((400 * m ^ 2 + 26 * m + 1) * (20 * m + 1) / 2 : ℕ) : ℝ) := by exact_mod_cast hle
  have hdiv : (((400 * m ^ 2 + 26 * m + 1) * (20 * m + 1) / 2 : ℕ) : ℝ) ≤
      ((400 * m ^ 2 + 26 * m + 1 : ℕ) : ℝ) * ((20 * m + 1 : ℕ) : ℝ) / 2 := by
    have hmul : ((400 * m ^ 2 + 26 * m + 1) * (20 * m + 1) / 2) * 2 ≤
        (400 * m ^ 2 + 26 * m + 1) * (20 * m + 1) := Nat.div_mul_le_self _ 2
    have hmul_r : (((400 * m ^ 2 + 26 * m + 1) * (20 * m + 1) / 2 : ℕ) : ℝ) * 2 ≤
        ((400 * m ^ 2 + 26 * m + 1 : ℕ) : ℝ) * ((20 * m + 1 : ℕ) : ℝ) := by exact_mod_cast hmul
    linarith
  linarith

end Erdos765MY

theorem OMA.solution : type_of% @Erdos765.erdos_765.variants.second_term := by
  open Filter Real Asymptotics Erdos765MY in
  intro hO
  rw [Asymptotics.isBigO_iff] at hO
  obtain ⟨C, hC⟩ := hO
  rw [Filter.eventually_atTop] at hC
  obtain ⟨N0, hN0⟩ := hC
  -- Pick m large enough that n_m ≥ N0, m ≥ 10, and 29 * m^2 > (|C| + 1) * (21 * m) + 100 * m
  set m : ℕ := max (max N0 10) (2 * Nat.ceil (|C| + 1) + 100)
  have hm10 : 10 ≤ m := le_trans (le_max_right _ _) (le_max_left _ _)
  have hmC : 2 * (|C| + 1) + 100 ≤ (m : ℝ) := by
    have h1 : 2 * Nat.ceil (|C| + 1) + 100 ≤ m := le_max_right _ _
    have h2 : |C| + 1 ≤ (Nat.ceil (|C| + 1) : ℝ) := Nat.le_ceil _
    have h3 : 2 * (Nat.ceil (|C| + 1) : ℝ) + 100 ≤ (m : ℝ) := by exact_mod_cast h1
    grind
  set n : ℕ := 400 * m ^ 2 + 26 * m + 1
  have hn_ge_N0 : N0 ≤ n := by omega
  have hbound := hN0 n hn_ge_N0
  have hmr : (10 : ℝ) ≤ (m : ℝ) := by exact_mod_cast hm10
  have hnr : (n : ℝ) = 400 * (m : ℝ) ^ 2 + 26 * (m : ℝ) + 1 := by push_cast [n]; ring
  -- Lower bound on n^(1/2): 20*m + 13/20 - 1/(20*m) ≤ √n, simpler: 20*m + 3/5 ≤ √n ≤ 21*m
  have hsqrt_lb : 20 * (m : ℝ) + 3 / 5 ≤ sqrt (n : ℝ) := by
    rw [le_sqrt (by linarith) (by positivity)]
    grind
  have hsqrt_ub : sqrt (n : ℝ) ≤ 21 * (m : ℝ) := by
    rw [sqrt_le_iff]
    refine ⟨by linarith, ?_⟩
    nlinarith
  have hrpow_half : (n : ℝ) ^ ((1 : ℝ) / 2) = sqrt (n : ℝ) := (sqrt_eq_rpow (n : ℝ)).symm
  have hrpow_three_halves : (n : ℝ) ^ ((3 : ℝ) / 2) = (n : ℝ) * sqrt (n : ℝ) := by
    rw [show (3 : ℝ) / 2 = 1 + 1 / 2 by norm_num, rpow_add (by positivity),
      rpow_one, ← sqrt_eq_rpow]
  -- Lower bound on n^(3/2)/2 + n/4 - ex(n, C_4)
  have hex := extremalNumber_c4_subseq m hm10
  have hex_eq : ((400 * m ^ 2 + 26 * m + 1 : ℕ) : ℝ) * ((20 * m + 1 : ℕ) : ℝ) / 2 =
      (n : ℝ) * (20 * (m : ℝ) + 1) / 2 := by
    push_cast [n]; ring
  rw [hex_eq] at hex
  have hnorm_ub : (n : ℝ) ^ ((3 : ℝ) / 2) / 2 + (n : ℝ) / 4 -
      (SimpleGraph.extremalNumber n (SimpleGraph.cycleGraph 4) : ℝ) ≤ |C| * (21 * (m : ℝ)) := by
    rw [hrpow_half, norm_of_nonneg (sqrt_nonneg _), norm_eq_abs] at hbound
    have h1 : (n : ℝ) ^ ((3 : ℝ) / 2) / 2 + (n : ℝ) / 4 -
        (SimpleGraph.extremalNumber n (SimpleGraph.cycleGraph 4) : ℝ) ≤
        |(SimpleGraph.extremalNumber n (SimpleGraph.cycleGraph 4) : ℝ) -
          (n : ℝ) ^ ((3 : ℝ) / 2) / 2 - (n : ℝ) / 4| := by
      have : -((SimpleGraph.extremalNumber n (SimpleGraph.cycleGraph 4) : ℝ) -
          (n : ℝ) ^ ((3 : ℝ) / 2) / 2 - (n : ℝ) / 4) =
          (n : ℝ) ^ ((3 : ℝ) / 2) / 2 + (n : ℝ) / 4 -
          (SimpleGraph.extremalNumber n (SimpleGraph.cycleGraph 4) : ℝ) := by ring
      rw [← this]; exact neg_le_abs _
    have h2 : C * sqrt (n : ℝ) ≤ |C| * (21 * (m : ℝ)) := by
      calc C * sqrt (n : ℝ) ≤ |C| * sqrt (n : ℝ) :=
            mul_le_mul_of_nonneg_right (le_abs_self C) (sqrt_nonneg _)
        _ ≤ |C| * (21 * (m : ℝ)) := mul_le_mul_of_nonneg_left hsqrt_ub (abs_nonneg C)
    linarith
  -- Contradiction: 20 * m^2 ≤ |C| * 21 * m, impossible since |C| + 101 ≤ m
  nlinarith

