import OMAReductions.R_Erdos101_erdos_101_R3_H2_R12_H2_R1_H1_R1

import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Data.Finset.Max
import Mathlib.Data.Finset.Powerset
import Mathlib.Data.Fintype.EquivFin
import Mathlib.Order.Interval.Finset.Nat
import Mathlib.Tactic.Choose
import Mathlib.Tactic.Ring

namespace Erdos101EightCenters

open scoped BigOperators Classical

theorem exists_parts :
    ∀ d : ℕ, 0 < d → ∃ k : ℕ, 0 < k ∧ ∃ N : ℕ,
      ∀ (α β : Type) [DecidableEq α] (P : Finset α) (G : Finset β) (v : β → Finset α),
        N ≤ P.card → (∀ e ∈ G, v e ⊆ P ∧ (v e).card = 4) →
        (∀ e ∈ G, ∀ f ∈ G, e ≠ f → (v e ∩ v f).card ≤ 1) →
        P.card ^ 2 ≤ 2 * d * G.card →
        ∃ A : Fin 4 → Finset α, (∀ i, A i ⊆ P) ∧
          Pairwise (fun i j => Disjoint (A i) (A j)) ∧
          ∃ F ⊆ G, P.card ^ 2 ≤ k * F.card ∧ ∀ e ∈ F, ∀ i, ∃ p ∈ A i, p ∈ v e := by
  intro d hd
  let K := 8 * d
  have hK : 0 < K := Nat.mul_pos (by decide) hd
  have hk : 0 < 4 * d * 2 ^ K :=
    Nat.mul_pos (Nat.mul_pos (by decide : 0 < 4) hd)
      (Nat.pow_pos_iff.mpr (Or.inl (by decide : 0 < 2)))
  refine ⟨4 * d * 2 ^ K, hk, K, ?_⟩
  intro α β _ P G v hN hrows hlinear hDense
  classical
  let n := P.card
  let q := n / K + 1
  have hq : 0 < q := Nat.succ_pos _
  have hn : n < K * q := Nat.lt_mul_div_succ _ hK
  have hqK : q * K ≤ 2 * n := by
    calc
      q * K = n / K * K + K := by simp [q, Nat.add_mul]
      _ ≤ n + n := Nat.add_le_add (Nat.div_mul_le_self _ _) hN
      _ = 2 * n := (two_mul n).symm
  let rank (p : α) : ℕ := if h : p ∈ P then (P.equivFin ⟨p, h⟩).val else 0
  let g (p : α) : ℕ := rank p / q
  have rank_lt (p : α) (hp : p ∈ P) : rank p < n := by
    simp [rank, hp, n]
  have rank_inj : (P : Set α).InjOn rank := by
    intro p hp r hr h
    change p ∈ P at hp
    change r ∈ P at hr
    have hfin : P.equivFin ⟨p, hp⟩ = P.equivFin ⟨r, hr⟩ :=
      Fin.ext (by simpa [rank, hp, hr] using h)
    exact congrArg Subtype.val (P.equivFin.injective hfin)
  have g_lt (p : α) (hp : p ∈ P) : g p < K :=
    (Nat.div_lt_iff_lt_mul hq).2 ((rank_lt p hp).trans hn)
  have bucket_card (i : ℕ) : (P.filter (fun p => g p = i)).card ≤ q := by
    calc
      (P.filter (fun p => g p = i)).card ≤ (Finset.Ico (i * q) ((i + 1) * q)).card := by
        apply Finset.card_le_card_of_injOn rank
        · intro p hp
          obtain ⟨_, heq⟩ := Finset.mem_filter.mp hp
          change rank p / q = i at heq
          exact Finset.mem_Ico.mpr ⟨(Nat.le_div_iff_mul_le hq).1 heq.ge,
            (Nat.div_lt_iff_lt_mul hq).1 (heq ▸ Nat.lt_succ_self i)⟩
        · intro p hp r hr h
          exact rank_inj (Finset.mem_filter.mp hp).1 (Finset.mem_filter.mp hr).1 h
      _ = q := by simp [Nat.card_Ico, Nat.add_mul]

  let Good := G.filter (fun e => (v e : Set α).InjOn g)
  let Bad := G.filter (fun e => ¬(v e : Set α).InjOn g)
  let PairSet := (P ×ˢ P).filter (fun p => g p.1 = g p.2)
  have bad_pair (e : Bad) : ∃ a b : α,
      a ∈ v (e : β) ∧ b ∈ v (e : β) ∧ a ≠ b ∧ g a = g b := by
    by_contra h
    apply (Finset.mem_filter.mp e.property).2
    intro a ha b hb heq
    by_contra hne
    exact h ⟨a, b, ha, hb, hne, heq⟩
  choose a b ha hb hab heq using bad_pair
  let badPair (e : Bad) : PairSet :=
    ⟨(a e, b e), Finset.mem_filter.mpr
      ⟨Finset.mem_product.mpr ⟨(hrows _ (Finset.mem_filter.mp e.property).1).1 (ha e),
        (hrows _ (Finset.mem_filter.mp e.property).1).1 (hb e)⟩, heq e⟩⟩
  have badInj : Function.Injective badPair := by
    intro e f hpair
    apply Subtype.ext
    by_contra hne
    have hea : a e = a f := congrArg (fun p : PairSet => p.val.1) hpair
    have heb : b e = b f := congrArg (fun p : PairSet => p.val.2) hpair
    have haInter : a e ∈ v (e : β) ∩ v (f : β) :=
      Finset.mem_inter.mpr ⟨ha e, hea.symm ▸ ha f⟩
    have hbInter : b e ∈ v (e : β) ∩ v (f : β) :=
      Finset.mem_inter.mpr ⟨hb e, heb.symm ▸ hb f⟩
    have htwo : 2 ≤ (v (e : β) ∩ v (f : β)).card := by
      rw [← Finset.card_pair (hab e)]
      exact Finset.card_le_card (Finset.insert_subset haInter (Finset.singleton_subset_iff.mpr hbInter))
    have hone := hlinear _ (Finset.mem_filter.mp e.property).1
      _ (Finset.mem_filter.mp f.property).1 hne
    omega
  have pairFiber (p : α) : (PairSet.filter (fun x => x.1 = p)).card ≤ q := by
    refine (Finset.card_le_card_of_injOn Prod.snd
      (s := PairSet.filter (fun x => x.1 = p))
      (t := P.filter (fun x => g x = g p)) ?_ ?_).trans (bucket_card (g p))
    · intro x hx
      obtain ⟨hxP, hxp⟩ := Finset.mem_filter.mp hx
      obtain ⟨hxProd, hxEq⟩ := Finset.mem_filter.mp hxP
      exact Finset.mem_filter.mpr ⟨(Finset.mem_product.mp hxProd).2,
        hxEq.symm.trans (congrArg g hxp)⟩
    · intro x hx y hy hsnd
      exact Prod.ext ((Finset.mem_filter.mp hx).2.trans (Finset.mem_filter.mp hy).2.symm) hsnd
  have hBad : Bad.card ≤ q * n := by
    calc
      Bad.card ≤ PairSet.card := Finset.card_le_card_of_injective badInj
      _ = ∑ p ∈ P, (PairSet.filter (fun x => x.1 = p)).card :=
        Finset.card_eq_sum_card_fiberwise (fun _ h =>
          (Finset.mem_product.mp (Finset.mem_filter.mp h).1).1)
      _ ≤ ∑ _p ∈ P, q := Finset.sum_le_sum (fun p _ => pairFiber p)
      _ = q * n := by simp [n, Nat.mul_comm]
  have hKBad : K * Bad.card ≤ 2 * n ^ 2 := by
    calc
      K * Bad.card ≤ K * (q * n) := Nat.mul_le_mul_left _ hBad
      _ = (q * K) * n := by ac_rfl
      _ ≤ (2 * n) * n := Nat.mul_le_mul_right _ hqK
      _ = 2 * n ^ 2 := by ring
  have hBadDouble : 2 * Bad.card ≤ G.card := by
    apply Nat.le_of_mul_le_mul_left _ (Nat.mul_pos (by decide : 0 < 2) hd)
    have hrewrite : K * Bad.card = 2 * (2 * d * (2 * Bad.card)) := by dsimp [K]; ring
    rw [hrewrite] at hKBad
    exact (Nat.le_of_mul_le_mul_left hKBad (by decide : 0 < 2)).trans hDense
  have hsplit : Good.card + Bad.card = G.card := Finset.card_filter_add_card_filter_not _
  have hGood : n ^ 2 ≤ 4 * d * Good.card := by
    calc
      n ^ 2 ≤ 2 * d * G.card := hDense
      _ ≤ 2 * d * (2 * Good.card) := Nat.mul_le_mul_left _ (by omega)
      _ = 4 * d * Good.card := by ring

  let pattern (e : β) := (v e).image g
  let Pts := (Finset.range K).powerset
  let subfamily (B : Finset ℕ) := Good.filter (fun e => pattern e = B)
  have hpattern (e : β) (he : e ∈ Good) : pattern e ∈ Pts := by
    apply Finset.mem_powerset.mpr
    intro i hi
    obtain ⟨p, hp, rfl⟩ := Finset.mem_image.mp hi
    exact Finset.mem_range.mpr (g_lt p ((hrows _ (Finset.mem_filter.mp he).1).1 hp))
  have hPts : Pts.Nonempty := ⟨∅, Finset.mem_powerset.mpr (Finset.empty_subset _)⟩
  obtain ⟨B, _, hmax⟩ := Finset.exists_max_image Pts (fun B => (subfamily B).card) hPts
  let F := subfamily B
  have hGoodF : Good.card ≤ 2 ^ K * F.card := by
    calc
      Good.card = ∑ B ∈ Pts, (subfamily B).card := Finset.card_eq_sum_card_fiberwise hpattern
      _ ≤ ∑ _B ∈ Pts, F.card := Finset.sum_le_sum (fun B hB => hmax B hB)
      _ = 2 ^ K * F.card := by simp [Pts, Finset.card_powerset]
  have hDF : n ^ 2 ≤ (4 * d * 2 ^ K) * F.card := by
    exact hGood.trans (by simpa only [Nat.mul_assoc] using Nat.mul_le_mul_left (4 * d) hGoodF)
  have hnPos : 0 < n := hK.trans_le hN
  have hFpos : 0 < F.card := by
    by_contra! h
    have hc : F.card = 0 := Nat.eq_zero_of_le_zero h
    rw [hc, Nat.mul_zero] at hDF
    have hpossq : 0 < n ^ 2 := Nat.pow_pos_iff.mpr (Or.inl hnPos)
    exact (not_lt_of_ge hDF) hpossq
  obtain ⟨e, he⟩ := Finset.card_pos.mp hFpos
  have hBcard : B.card = 4 := by
    obtain ⟨heGood, hBe⟩ := Finset.mem_filter.mp he
    obtain ⟨heG, hinj⟩ := Finset.mem_filter.mp heGood
    rw [← hBe]
    exact (Finset.card_image_of_injOn hinj).trans (hrows _ heG).2
  let label := (B.equivFinOfCardEq hBcard).symm
  let A (i : Fin 4) := P.filter (fun p => g p = (label i).val)
  refine ⟨A, fun _ => Finset.filter_subset _ _, ?_, F, ?_, hDF, ?_⟩
  · intro i j hij
    apply Finset.disjoint_left.mpr
    intro p hp hp'
    apply hij
    apply label.injective
    apply Subtype.ext
    exact (Finset.mem_filter.mp hp).2.symm.trans (Finset.mem_filter.mp hp').2
  · exact (Finset.filter_subset _ _).trans (Finset.filter_subset _ _)
  · intro e he i
    obtain ⟨heGood, heq⟩ := Finset.mem_filter.mp he
    have hi : (label i).val ∈ pattern e := heq.symm ▸ (label i).property
    obtain ⟨p, hp, hpg⟩ := Finset.mem_image.mp hi
    exact ⟨p, Finset.mem_filter.mpr ⟨(hrows _ (Finset.mem_filter.mp heGood).1).1 hp, hpg⟩, hp⟩

end Erdos101EightCenters

theorem OMA.solution : OMA.R_Erdos101_erdos_101_R3_H2_R12_H2_R1_H1_R1.H1 := Erdos101EightCenters.exists_parts

