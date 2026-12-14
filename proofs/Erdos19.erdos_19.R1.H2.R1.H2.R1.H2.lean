-- Step 1: All vertices of `Fin d` must lie in `U'`
-- Step 2: Project U' onto S <= K
-- Step 3: Connected components of H := ((top).deleteVerts U').coe

import OMAReductions.R_Erdos19_erdos_19_R1_H2_R1_H2_R1
import Mathlib
private abbrev zz0 := @Finset.mem_filter
private abbrev zz1 := @Finset.mem_of_mem_erase
private abbrev zz2 := @Finset.mem_univ
private abbrev zz3 := @Finset.mem_inter
private abbrev zz4 := @Finset.mem_erase
private abbrev zz5 := @Finset.card_le_card
private abbrev zz6 := @Finset.mem_singleton
private abbrev zz7 := @Finset.card_erase_of_mem
private abbrev zz8 := @Finset.sum_le_sum
private abbrev zz9 := @Finset.mem_insert
private abbrev zz10 := @Finset.mem_image
private abbrev zz11 := @Function.Injective
private abbrev zz12 := @Finset.sum_congr
private abbrev zz13 := @Finset.card_pair
private abbrev zz14 := @Finset.univ
private abbrev zz15 := @Finset.add_sum_erase
private abbrev zz16 := @Finset.mem_sdiff
private abbrev zz17 := @Finset.disjoint_left
private abbrev zz18 := @Finset.card_sdiff_of_subset
private abbrev zz19 := @Finset.subset_univ
private abbrev zz20 := @Finset.card_univ
private abbrev zz21 := @Finset.card_biUnion
private abbrev zz22 := @Finset.exists_max_image
private abbrev zz23 := @Fintype.card_coe
private abbrev zz24 := @Nat.mul_le_mul_left

section

open Finset
open scoped Classical

namespace E19DualStar

theorem augment5 {V : Type*} [DecidableEq V] (K : Finset (Finset V)) {m : ℕ}
    (L R : Fin m → Finset V) (lK : ∀ k, L k ∈ K) (rK : ∀ k, R k ∈ K)
    (il : zz11 L) (ir : zz11 R)
    (apart : ∀ a b, L a ≠ R b) (matched : ∀ k, Disjoint (L k) (R k))
    (i j : Fin m) (ij : i ≠ j) (x y : Finset V) (xK : x ∈ K) (yK : y ∈ K)
    (xy : x ≠ y) (xl : ∀ k, x ≠ L k) (xr : ∀ k, x ≠ R k)
    (yl : ∀ k, y ≠ L k) (yr : ∀ k, y ≠ R k)
    (first : Disjoint x (R i)) (middle : Disjoint (L i) (L j)) (last : Disjoint y (R j)) :
    ∃ l r : Fin (m + 1) → Finset V, (∀ k, l k ∈ K) ∧ (∀ k, r k ∈ K) ∧
      zz11 l ∧ zz11 r ∧ (∀ a b, l a ≠ r b) ∧
      ∀ k, Disjoint (l k) (r k) := by
  let g (k : Fin m) := if k = i then x else if k = j then y else L k
  have gi : zz11 g := by
    intro a b h
    dsimp [g] at h
    split_ifs at h <;> grind
  have fresh (k : Fin m) : L i ≠ g k ∧ L j ≠ g k := by
    dsimp [g]
    split_ifs <;> grind
  have home (k : Fin m) : g k ∈ K := by dsimp [g]; split_ifs <;> grind
  have sep (a b : Fin m) : g a ≠ R b := by dsimp [g]; split_ifs <;> grind
  have good (k : Fin m) : Disjoint (g k) (R k) := by dsimp [g]; split_ifs <;> grind
  refine ⟨Fin.cons (L i) g, Fin.cons (L j) R, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · exact Fin.cases (lK i) home
  · exact Fin.cases (lK j) rK
  · intro a b
    refine Fin.cases ?_ (fun a => ?_) a <;> refine Fin.cases ?_ (fun b => ?_) b <;>
      simp [Fin.cons_zero, Fin.cons_succ, gi.eq_iff, (fresh _).1, Ne.symm (fresh _).1]
  · intro a b
    refine Fin.cases ?_ (fun a => ?_) a <;> refine Fin.cases ?_ (fun b => ?_) b <;>
      simp [Fin.cons_zero, Fin.cons_succ, ir.eq_iff, apart, fun k => Ne.symm (apart j k)]
  · intro a b
    refine Fin.cases ?_ (fun a => ?_) a <;> refine Fin.cases ?_ (fun b => ?_) b <;>
      simp [Fin.cons_zero, Fin.cons_succ, il.ne ij, apart, fun k => Ne.symm (fresh k).2, sep]
  · exact Fin.cases middle good

lemma not_disjoint_of_common_disj {n : ℕ} {K : Finset (Finset (Fin n))}
    (hsize : ∀ A ∈ K, 1 ≤ A.card)
    (noThree : ¬ ∃ T ⊆ K, T.card = 3 ∧ ∀ A ∈ T, ∀ B ∈ T, A ≠ B → Disjoint A B)
    {X A B : Finset (Fin n)} (hX : X ∈ K) (hA : A ∈ K) (hB : B ∈ K)
    (hXA : Disjoint X A) (hXB : Disjoint X B) : ¬ Disjoint A B := by
  intro hAB
  have hne_self : ∀ C ∈ K, ¬ Disjoint C C := fun C hC hd => by
    have he : C = ∅ := disjoint_self.mp hd
    have h1 := hsize C hC
    rw [he, Finset.card_empty] at h1
    omega
  have hXAne : X ≠ A := fun h => hne_self X hX (h ▸ hXA)
  have hXBne : X ≠ B := fun h => hne_self X hX (h ▸ hXB)
  have hABne : A ≠ B := fun h => hne_self A hA (h ▸ hAB)
  apply noThree
  refine ⟨{X, A, B}, ?_, ?_, ?_⟩
  · intro Z hZ
    simp only [zz9, zz6] at hZ
    rcases hZ with rfl | rfl | rfl <;> assumption
  · rw [Finset.card_insert_of_notMem (by simp [hXAne, hXBne]),
        Finset.card_insert_of_notMem (by simp [hABne]), Finset.card_singleton]
  · intro Y hY Z hZ hne
    simp only [zz9, zz6] at hY hZ
    rcases hY with rfl | rfl | rfl <;> rcases hZ with rfl | rfl | rfl <;>
      first | exact (hne rfl).elim | exact hXA | exact hXA.symm | exact hXB | exact hXB.symm | exact hAB | exact hAB.symm

theorem sign_domain_star {n r m : ℕ} (hr : 3 ≤ r) (K : Finset (Finset (Fin n)))
    (L : Fin m → Finset (Fin n)) (hL : ∀ i, L i ∈ K)
    (hsize : ∀ A ∈ K, r ≤ A.card)
    (noThree : ¬ ∃ T ⊆ K, T.card = 3 ∧ ∀ A ∈ T, ∀ B ∈ T, A ≠ B → Disjoint A B)
    (f : Fin m → ℝ) (hnz : ∃ i, f i ≠ 0) (hsum0 : ∑ i, f i = 0)
    (hrow : ∀ i : Fin m, ((L i).card - 1 : ℝ) * f i = ∑ j ∈ zz14.filter (fun j => Disjoint (L i) (L j)), f j) :
    let P := zz14.filter (fun i : Fin m => 0 < f i)
    2 * (r - 1) ≤ P.card ∧
    ∃ (S : Finset (Fin m)) (i₀ : Fin m),
      i₀ ∈ S ∧ S ⊆ P ∧ r ≤ S.card ∧ ∀ a ∈ S, a ≠ i₀ → Disjoint (L i₀) (L a) := by
  intro P
  have hPne : P.Nonempty := by
    by_contra h
    have hall : ∀ i, f i ≤ 0 := fun i => by
      by_contra hpos; push Not at hpos
      exact h ⟨i, zz0.mpr ⟨zz2 _, hpos⟩⟩
    obtain ⟨i, hi⟩ := hnz
    have hlt : f i < 0 := lt_of_le_of_ne (hall i) hi
    have hle : ∑ j ∈ zz14.erase i, f j ≤ 0 := Finset.sum_nonpos fun j _ => hall j
    rw [← zz15 _ _ (zz2 i)] at hsum0
    linarith
  have htri : ∀ i ∈ P, ∀ j ∈ P, ∀ k ∈ P, Disjoint (L i) (L j) → Disjoint (L i) (L k) → ¬ Disjoint (L j) (L k) :=
    fun i _ j _ k _ hij hik =>
      not_disjoint_of_common_disj (fun A hA => by have := hsize A hA; omega) noThree (hL i) (hL j) (hL k) hij hik
  have hProw : ∀ i ∈ P, (0 : ℝ) + ((r - 1 : ℕ) : ℝ) * f i ≤ ∑ j ∈ P.filter (fun j => Disjoint (L i) (L j)), f j := by
    intro i hi
    have hfi : 0 < f i := (zz0.mp hi).2
    have hri : ((r - 1 : ℕ) : ℝ) ≤ (L i).card - 1 := by
      rw [Nat.cast_sub (by omega), Nat.cast_one]
      have : (r : ℝ) ≤ (L i).card := by exact_mod_cast hsize (L i) (hL i)
      linarith
    have h1 : ((r - 1 : ℕ) : ℝ) * f i ≤ ((L i).card - 1 : ℝ) * f i :=
      mul_le_mul_of_nonneg_right hri hfi.le
    have h2 : ∑ j ∈ zz14.filter (fun j => Disjoint (L i) (L j)), f j ≤
        ∑ j ∈ P.filter (fun j => Disjoint (L i) (L j)), f j := by
      have hcap := zz8 (s := zz14.filter (fun j => Disjoint (L i) (L j)))
        (fun j _ => show f j ≤ if 0 < f j then f j else 0 by split_ifs <;> linarith)
      rw [← Finset.sum_filter] at hcap
      have heq : (zz14.filter (fun j => Disjoint (L i) (L j))).filter (fun j => 0 < f j) =
          P.filter (fun j => Disjoint (L i) (L j)) := by
        ext j; simp [P, and_comm]
      rwa [heq] at hcap
    linarith [hrow i]
  have hPcard : 2 * (r - 1) ≤ P.card := by
    have hb := (E19Signs.sign_count P (fun i j => Disjoint (L i) (L j)) htri f
      (fun i hi => (zz0.mp hi).2) hPne ((r - 1 : ℕ) : ℝ) 0
      (by exact_mod_cast (by omega : 0 < r - 1)) le_rfl (by intro i hi; convert hProw i hi)).1
    exact_mod_cast hb
  obtain ⟨i₀, hi₀P, hmax⟩ := zz22 P f hPne
  have hfi₀ : 0 < f i₀ := (zz0.mp hi₀P).2
  let N := P.filter (fun j => Disjoint (L i₀) (L j))
  have hNcard : r - 1 ≤ N.card := by
    have hlow := hProw i₀ hi₀P
    have hup : ∑ j ∈ N, f j ≤ (N.card : ℝ) * f i₀ := by
      calc ∑ j ∈ N, f j ≤ ∑ _j ∈ N, f i₀ := zz8 fun j hj => hmax j (zz0.mp hj).1
        _ = (N.card : ℝ) * f i₀ := by rw [Finset.sum_const, nsmul_eq_mul]
    have hle : ((r - 1 : ℕ) : ℝ) * f i₀ ≤ (N.card : ℝ) * f i₀ := by linarith
    have hle' : ((r - 1 : ℕ) : ℝ) ≤ (N.card : ℝ) := le_of_mul_le_mul_right hle hfi₀
    exact_mod_cast hle'
  have hi₀_notN : i₀ ∉ N := by
    intro hm
    have hd := (zz0.mp hm).2
    have he : L i₀ = ∅ := disjoint_self.mp hd
    have h1 := hsize (L i₀) (hL i₀)
    rw [he, Finset.card_empty] at h1
    omega
  refine ⟨hPcard, insert i₀ N, i₀, Finset.mem_insert_self _ _, ?_, ?_, ?_⟩
  · exact Finset.insert_subset hi₀P (Finset.filter_subset _ _)
  · rw [Finset.card_insert_of_notMem hi₀_notN]; omega
  · intro a ha hne
    exact (zz0.mp ((zz9.mp ha).resolve_left hne)).2

theorem star_sync {n : ℕ} (K U : Finset (Finset (Fin n))) {m : ℕ}
    (L R : Fin m → Finset (Fin n)) (hL : ∀ i, L i ∈ K) (hR : ∀ i, R i ∈ K)
    (injL : zz11 L) (injR : zz11 R)
    (apart : ∀ i j, L i ≠ R j) (matched : ∀ i, Disjoint (L i) (R i))
    (subU : U ⊆ K) (disU : ∀ i, L i ∉ U) (disR : ∀ i, R i ∉ U)
    (hsize : ∀ A ∈ K, 1 ≤ A.card)
    (noThree : ¬ ∃ T ⊆ K, T.card = 3 ∧ ∀ A ∈ T, ∀ B ∈ T, A ≠ B → Disjoint A B)
    (S : Finset (Fin m)) (c : Fin m) (hcS : c ∈ S) (hS2 : 2 ≤ S.card)
    (hstar : ∀ a ∈ S, a ≠ c → Disjoint (L c) (L a)) :
    (∃ l r' : Fin (m + 1) → Finset (Fin n), (∀ i, l i ∈ K) ∧ (∀ i, r' i ∈ K) ∧
      zz11 l ∧ zz11 r' ∧ (∀ i j, l i ≠ r' j) ∧ ∀ i, Disjoint (l i) (r' i)) ∨
    (∃ a ∈ S, ∃ b ∈ S, a ≠ b ∧ Disjoint (L a) (L b) ∧ ∀ x ∈ U, ¬ Disjoint x (R a)) ∨
    (∃ x ∈ U, (∀ a ∈ S, ∀ y ∈ U, Disjoint y (R a) ↔ y = x) ∧
      ∀ a ∈ S, ∀ b ∈ S, ¬ Disjoint (R a) (R b)) := by
  by_cases hdead : ∃ a ∈ S, ∀ x ∈ U, ¬ Disjoint x (R a)
  · obtain ⟨a, haS, hadead⟩ := hdead
    right; left
    by_cases hac : a = c
    · subst a
      have hpos : 0 < (S.erase c).card := by rw [zz7 hcS]; omega
      obtain ⟨b, hb⟩ := Finset.card_pos.mp hpos
      obtain ⟨hbc, hbS⟩ := zz4.mp hb
      exact ⟨c, hcS, b, hbS, hbc.symm, hstar b hbS hbc, hadead⟩
    · exact ⟨a, haS, c, hcS, hac, (hstar a haS hac).symm, hadead⟩
  · push Not at hdead
    obtain ⟨x, hxU, hxRc⟩ := hdead c hcS
    by_cases hother : ∃ a ∈ S, a ≠ c ∧ ∃ y ∈ U, y ≠ x ∧ Disjoint y (R a)
    · obtain ⟨a, haS, hac, y, hyU, hyx, hyRa⟩ := hother
      left
      exact augment5 K L R hL hR injL injR apart matched c a hac.symm x y
        (subU hxU) (subU hyU) hyx.symm
        (fun k he => disU k (he ▸ hxU)) (fun k he => disR k (he ▸ hxU))
        (fun k he => disU k (he ▸ hyU)) (fun k he => disR k (he ▸ hyU))
        hxRc (hstar a haS hac) hyRa
    · push Not at hother
      have hother_x : ∀ a ∈ S, a ≠ c → Disjoint x (R a) := by
        intro a haS hac
        obtain ⟨y, hyU, hyRa⟩ := hdead a haS
        have hyx : y = x := by
          by_contra hne; exact hother a haS hac y hyU hne hyRa
        exact hyx ▸ hyRa
      by_cases hc2 : ∃ y ∈ U, y ≠ x ∧ Disjoint y (R c)
      · obtain ⟨y, hyU, hyx, hyRc⟩ := hc2
        have hpos : 0 < (S.erase c).card := by rw [zz7 hcS]; omega
        obtain ⟨a, ha⟩ := Finset.card_pos.mp hpos
        obtain ⟨hac, haS⟩ := zz4.mp ha
        left
        exact augment5 K L R hL hR injL injR apart matched c a hac.symm y x
          (subU hyU) (subU hxU) hyx
          (fun k he => disU k (he ▸ hyU)) (fun k he => disR k (he ▸ hyU))
          (fun k he => disU k (he ▸ hxU)) (fun k he => disR k (he ▸ hxU))
          hyRc (hstar a haS hac) (hother_x a haS hac)
      · push Not at hc2
        right; right
        have hsync : ∀ a ∈ S, ∀ y ∈ U, Disjoint y (R a) ↔ y = x := by
          intro a haS y hyU
          constructor
          · intro hyRa
            by_cases hac : a = c
            · subst a; by_contra hne; exact hc2 y hyU hne hyRa
            · by_contra hne; exact hother a haS hac y hyU hne hyRa
          · rintro rfl
            by_cases hac : a = c
            · subst a; exact hxRc
            · exact hother_x a haS hac
        refine ⟨x, hxU, hsync, fun a haS b hbS => ?_⟩
        exact not_disjoint_of_common_disj hsize noThree (subU hxU) (hR a) (hR b)
          ((hsync a haS x hxU).mpr rfl) ((hsync b hbS x hxU).mpr rfl)

end E19DualStar

end

namespace OMA.R_Erdos19_erdos_19_R1_H2_R1_H2_R1_H2_R1

open Finset
open scoped Classical

def H1 : Prop := ∀ (n r : ℕ) (K : Finset (Finset (Fin n))), 3 ≤ r → r * r + r - 1 ≤ n →
    n ≤ r * ((n - r) / (r - 1)) → (∃ T ∈ K, T.card = r) → (∀ A ∈ K, r ≤ A.card) →
    (∀ A ∈ K, ∀ B ∈ K, A ≠ B → (A ∩ B).card ≤ 1) →
    (∀ T ∈ K, n ≤ ((K.erase T).filter fun A => (T ∩ A).Nonempty).card) →
    3 ≤ (K.filter fun A => 3 ≤ A.card).card →
    (¬ ∃ e : Fin n ≃ Fin n, ∀ A ∈ K.image (Finset.map e.toEmbedding),
      3 ≤ A.card → ∃ l r : Fin n, A = Finset.Icc l r) →
    (¬ ∃ L R : Finset (Finset (Fin n)), L ∪ R = K ∧ Disjoint L R ∧
      (∀ A ∈ L, ∀ B ∈ L, A ≠ B → (A ∩ B).Nonempty) ∧ (∀ A ∈ R, ∀ B ∈ R, A ≠ B → (A ∩ B).Nonempty)) →
    (¬ ∃ T ⊆ K, T.card = 3 ∧ ∀ A ∈ T, ∀ B ∈ T, A ≠ B → Disjoint A B) →
    ∀ (m : ℕ) (L R : Fin m → Finset (Fin n)) (U : Finset (Finset (Fin n))),
    (∀ i, L i ∈ K) → (∀ i, R i ∈ K) → zz11 L → zz11 R →
    (∀ i j, L i ≠ R j) → (∀ i, Disjoint (L i) (R i)) → U ⊆ K →
    (∀ A ∈ U, ∀ B ∈ U, ¬ Disjoint A B) → (∀ i, ∀ A ∈ U, ¬ Disjoint (L i) A) →
    (∀ i, L i ∉ U) → (∀ i, R i ∉ U) → K.card = U.card + 2 * m → (n < U.card + m) → (4 * (r - 1) ≤ m) →
    (∃ g : (U ∪ univ.image L : Finset _) → ℝ, (∃ A, g A ≠ 0) ∧ (∑ A, g A) = 0 ∧
      (∀ A, A.val ∈ U → g A = 0) ∧ ∀ i : Fin n, ∑ B, g B * (if i ∈ B.val then 1 else 0) = 0) →
    (∃ (S : Finset (Fin m)) (i j : Fin m), r ≤ S.card ∧ i ∈ S ∧ j ∈ S ∧ i ≠ j ∧
      Disjoint (L i) (L j) ∧ ∀ x ∈ U, ¬ Disjoint x (R i)) →
    ∃ l r' : Fin (m + 1) → Finset (Fin n), (∀ i, l i ∈ K) ∧ (∀ i, r' i ∈ K) ∧
      zz11 l ∧ zz11 r' ∧ (∀ i j, l i ≠ r' j) ∧ ∀ i, Disjoint (l i) (r' i)

def H2 : Prop := ∀ (n r : ℕ) (K : Finset (Finset (Fin n))), 3 ≤ r → r * r + r - 1 ≤ n →
    n ≤ r * ((n - r) / (r - 1)) → (∃ T ∈ K, T.card = r) → (∀ A ∈ K, r ≤ A.card) →
    (∀ A ∈ K, ∀ B ∈ K, A ≠ B → (A ∩ B).card ≤ 1) →
    (∀ T ∈ K, n ≤ ((K.erase T).filter fun A => (T ∩ A).Nonempty).card) →
    3 ≤ (K.filter fun A => 3 ≤ A.card).card →
    (¬ ∃ e : Fin n ≃ Fin n, ∀ A ∈ K.image (Finset.map e.toEmbedding),
      3 ≤ A.card → ∃ l r : Fin n, A = Finset.Icc l r) →
    (¬ ∃ L R : Finset (Finset (Fin n)), L ∪ R = K ∧ Disjoint L R ∧
      (∀ A ∈ L, ∀ B ∈ L, A ≠ B → (A ∩ B).Nonempty) ∧ (∀ A ∈ R, ∀ B ∈ R, A ≠ B → (A ∩ B).Nonempty)) →
    (¬ ∃ T ⊆ K, T.card = 3 ∧ ∀ A ∈ T, ∀ B ∈ T, A ≠ B → Disjoint A B) →
    ∀ (m : ℕ) (L R : Fin m → Finset (Fin n)) (U : Finset (Finset (Fin n))),
    (∀ i, L i ∈ K) → (∀ i, R i ∈ K) → zz11 L → zz11 R →
    (∀ i j, L i ≠ R j) → (∀ i, Disjoint (L i) (R i)) → U ⊆ K →
    (∀ A ∈ U, ∀ B ∈ U, ¬ Disjoint A B) → (∀ i, ∀ A ∈ U, ¬ Disjoint (L i) A) →
    (∀ i, L i ∉ U) → (∀ i, R i ∉ U) → K.card = U.card + 2 * m → (n < U.card + m) → (4 * (r - 1) ≤ m) →
    (∃ g : (U ∪ univ.image L : Finset _) → ℝ, (∃ A, g A ≠ 0) ∧ (∑ A, g A) = 0 ∧
      (∀ A, A.val ∈ U → g A = 0) ∧ ∀ i : Fin n, ∑ B, g B * (if i ∈ B.val then 1 else 0) = 0) →
    (∃ (SP SQ : Finset (Fin m)) (i₀ j₀ : Fin m) (xP xQ : Finset (Fin n)),
      Disjoint SP SQ ∧ i₀ ∈ SP ∧ j₀ ∈ SQ ∧ r ≤ SP.card ∧ r ≤ SQ.card ∧
      (∀ a ∈ SP, a ≠ i₀ → Disjoint (L i₀) (L a)) ∧ (∀ b ∈ SQ, b ≠ j₀ → Disjoint (L j₀) (L b)) ∧
      xP ∈ U ∧ xQ ∈ U ∧ (∀ a ∈ SP, ∀ y ∈ U, Disjoint y (R a) ↔ y = xP) ∧
      (∀ b ∈ SQ, ∀ y ∈ U, Disjoint y (R b) ↔ y = xQ) ∧
      (xP ≠ xQ → ∀ a ∈ SP, ∀ b ∈ SQ, ¬ Disjoint (L a) (L b))) →
    ∃ l r' : Fin (m + 1) → Finset (Fin n), (∀ i, l i ∈ K) ∧ (∀ i, r' i ∈ K) ∧
      zz11 l ∧ zz11 r' ∧ (∀ i j, l i ≠ r' j) ∧ ∀ i, Disjoint (l i) (r' i)

theorem main : H1 → H2 → OMA.R_Erdos19_erdos_19_R1_H2_R1_H2_R1.H2 := by
  intro h1 h2 n r K hr gap pack witness size linear degree large disorder notSplit noThree
    m L R U hL hR injL injR apart matched subU umeet lmeet disU disR count big band dep
  obtain ⟨g, hgnz, hgsum, hgU, hgcols⟩ := dep
  let Sset := U ∪ univ.image L
  have hSsub : Sset ⊆ K := Finset.union_subset subU fun A hA => by
    obtain ⟨i, _, rfl⟩ := zz10.mp hA; exact hL i
  have hmemL : ∀ i : Fin m, L i ∈ Sset := fun i =>
    Finset.mem_union_right _ (Finset.mem_image_of_mem L (zz2 i))
  let f : Fin m → ℝ := fun i => g ⟨L i, hmemL i⟩
  have hsum_f : ∑ i : Fin m, f i = 0 := by
    have hdisj : Disjoint U (univ.image L) := zz17.mpr fun A hAU hAL => by
      obtain ⟨i, _, rfl⟩ := zz10.mp hAL; exact disU i hAU
    have hsplit : ∑ B : Sset, g B =
        (∑ B ∈ zz14.filter (fun B : Sset => B.val ∈ U), g B) +
        (∑ B ∈ zz14.filter (fun B : Sset => B.val ∉ U), g B) :=
      (Finset.sum_filter_add_sum_filter_not _ _ _).symm
    have hU0 : ∑ B ∈ zz14.filter (fun B : Sset => B.val ∈ U), g B = 0 :=
      Finset.sum_eq_zero fun B hB => hgU B (zz0.mp hB).2
    have hLsum : ∑ B ∈ zz14.filter (fun B : Sset => B.val ∉ U), g B = ∑ i : Fin m, f i := by
      refine (Finset.sum_nbij (fun i : Fin m => (⟨L i, hmemL i⟩ : Sset)) ?_ ?_ ?_ ?_).symm
      · intro i _; exact zz0.mpr ⟨zz2 _, disU i⟩
      · intro i₁ _ i₂ _ h; exact injL (congrArg (fun z : Sset => z.1) h)
      · intro B hB
        have hBU := (zz0.mp hB).2
        have hBL : B.1 ∈ univ.image L := (Finset.mem_union.mp B.2).resolve_left hBU
        obtain ⟨i, _, hi⟩ := zz10.mp hBL
        exact ⟨i, zz2 _, Subtype.ext hi⟩
      · intro i _; rfl
    linarith
  have hnz_f : ∃ i : Fin m, f i ≠ 0 := by
    obtain ⟨A, hA⟩ := hgnz
    have hAnU : A.1 ∉ U := fun hU => hA (hgU A hU)
    have hAL : A.1 ∈ univ.image L := (Finset.mem_union.mp A.2).resolve_left hAnU
    obtain ⟨i, _, hi⟩ := zz10.mp hAL
    exact ⟨i, by convert hA using 1; exact congrArg g (Subtype.ext hi)⟩
  have hrow_f : ∀ i : Fin m, ((L i).card - 1 : ℝ) * f i =
      ∑ j ∈ zz14.filter (fun j => Disjoint (L i) (L j)), f j := by
    intro i
    have hinc := E19Signs.incidence_rows Sset
      (fun A hA B hB => linear A (hSsub hA) B (hSsub hB))
      (fun A hA => by have := size A (hSsub hA); omega) g hgcols ⟨L i, hmemL i⟩
    rw [hgsum, zero_add] at hinc
    rw [hinc]
    refine (Finset.sum_nbij (fun j : Fin m => (⟨L j, hmemL j⟩ : Sset)) ?_ ?_ ?_ ?_).symm
    · intro j hj
      exact zz0.mpr ⟨zz2 _, (zz0.mp hj).2⟩
    · intro j₁ _ j₂ _ h; exact injL (congrArg (fun z : Sset => z.1) h)
    · intro B hB
      have hdis := (zz0.mp hB).2
      have hBnU : B.1 ∉ U := fun hU => lmeet i B.1 hU hdis
      have hBL : B.1 ∈ univ.image L := (Finset.mem_union.mp B.2).resolve_left hBnU
      obtain ⟨j, _, hj⟩ := zz10.mp hBL
      exact ⟨j, zz0.mpr ⟨zz2 _, hj ▸ hdis⟩, Subtype.ext hj⟩
    · intro j _; rfl

  let P := zz14.filter (fun i : Fin m => 0 < f i)
  let Q := zz14.filter (fun i : Fin m => 0 < -f i)
  have hPQdisj : Disjoint P Q := zz17.mpr fun i hP hQ => by
    have hp := (zz0.mp hP).2
    have hq := (zz0.mp hQ).2
    linarith
  obtain ⟨hPcard, S_P, i₀, hi₀SP, hSPsub, hSPcard, hSPstar⟩ :=
    E19DualStar.sign_domain_star hr K L hL size noThree f hnz_f hsum_f hrow_f
  obtain ⟨hQcard, S_Q, j₀, hj₀SQ, hSQsub, hSQcard, hSQstar⟩ :=
    E19DualStar.sign_domain_star hr K L hL size noThree (fun i => -f i)
      (by obtain ⟨i, hi⟩ := hnz_f; exact ⟨i, neg_ne_zero.mpr hi⟩)
      (by simp [Finset.sum_neg_distrib, hsum_f])
      (fun i => by simp only [mul_neg, Finset.sum_neg_distrib]; linarith [hrow_f i])
  have hsize1 : ∀ A ∈ K, 1 ≤ A.card := fun A hA => by have := size A hA; omega

  rcases E19DualStar.star_sync K U L R hL hR injL injR apart matched subU disU disR hsize1 noThree
      S_P i₀ hi₀SP (by omega) hSPstar with haug | ⟨a, haS, b, hbS, hab, hLab, hadead⟩ | ⟨x_P, hxPU, hPsync, _⟩
  · exact haug
  · exact h1 n r K hr gap pack witness size linear degree large disorder notSplit noThree
      m L R U hL hR injL injR apart matched subU umeet lmeet disU disR count big band
      ⟨g, hgnz, hgsum, hgU, hgcols⟩
      ⟨S_P, a, b, hSPcard, haS, hbS, hab, hLab, hadead⟩
  · rcases E19DualStar.star_sync K U L R hL hR injL injR apart matched subU disU disR hsize1 noThree
        S_Q j₀ hj₀SQ (by omega) hSQstar with haug | ⟨a, haS, b, hbS, hab, hLab, hadead⟩ | ⟨x_Q, hxQU, hQsync, _⟩
    · exact haug
    · exact h1 n r K hr gap pack witness size linear degree large disorder notSplit noThree
        m L R U hL hR injL injR apart matched subU umeet lmeet disU disR count big band
        ⟨g, hgnz, hgsum, hgU, hgcols⟩
        ⟨S_Q, a, b, hSQcard, haS, hbS, hab, hLab, hadead⟩
    ·
      by_cases hcross : x_P ≠ x_Q ∧ ∃ a ∈ S_P, ∃ b ∈ S_Q, Disjoint (L a) (L b)
      · obtain ⟨hxne, a, haS, b, hbS, hLab⟩ := hcross
        have hab : a ≠ b := fun h =>
          zz17.mp hPQdisj (hSPsub haS) (h ▸ hSQsub hbS)
        exact E19DualStar.augment5 K L R hL hR injL injR apart matched a b hab x_P x_Q
          (subU hxPU) (subU hxQU) hxne
          (fun k he => disU k (he ▸ hxPU)) (fun k he => disR k (he ▸ hxPU))
          (fun k he => disU k (he ▸ hxQU)) (fun k he => disR k (he ▸ hxQU))
          ((hPsync a haS x_P hxPU).mpr rfl) hLab ((hQsync b hbS x_Q hxQU).mpr rfl)
      · have hnoCross : x_P ≠ x_Q → ∀ a ∈ S_P, ∀ b ∈ S_Q, ¬ Disjoint (L a) (L b) := by
          intro hxne a haS b hbS hLab
          exact hcross ⟨hxne, a, haS, b, hbS, hLab⟩
        have hSPQdisj : Disjoint S_P S_Q := zz17.mpr fun z hzP hzQ =>
          zz17.mp hPQdisj (hSPsub hzP) (hSQsub hzQ)
        exact h2 n r K hr gap pack witness size linear degree large disorder notSplit noThree
          m L R U hL hR injL injR apart matched subU umeet lmeet disU disR count big band
          ⟨g, hgnz, hgsum, hgU, hgcols⟩
          ⟨S_P, S_Q, i₀, j₀, x_P, x_Q, hSPQdisj, hi₀SP, hj₀SQ,
            hSPcard, hSQcard, hSPstar, hSQstar, hxPU, hxQU, hPsync, hQsync, hnoCross⟩

end OMA.R_Erdos19_erdos_19_R1_H2_R1_H2_R1_H2_R1

namespace OMACombCase1

namespace OMA.R_Erdos19_erdos_19_R1_H2_R1_H2_R1_H2_R1_H1_R1

open Finset
open scoped Classical

def H1 : Prop :=
  ∀ (n r m d : ℕ) (K : Finset (Finset (Fin n))),
    3 ≤ r → 1 ≤ d → (∀ A ∈ K, r ≤ A.card) →
    (∀ A ∈ K, ∀ B ∈ K, A ≠ B → (A ∩ B).card ≤ 1) →
    (¬ ∃ T ⊆ K, T.card = 3 ∧ ∀ A ∈ T, ∀ B ∈ T, A ≠ B → Disjoint A B) →
    K.card = n + m + d →
    (∃ l v : Fin m → Finset (Fin n), (∀ i,l i∈K) ∧ (∀ i,v i∈K) ∧
      zz11 l ∧ zz11 v ∧ (∀ i j,l i≠v j) ∧ ∀ i,Disjoint (l i) (v i)) →
    (¬ ∃ l v : Fin (m+1) → Finset (Fin n), (∀ i,l i∈K) ∧ (∀ i,v i∈K) ∧
      zz11 l ∧ zz11 v ∧ (∀ i j,l i≠v j) ∧ ∀ i,Disjoint (l i) (v i)) →
    ∃ a b : ℤ, 2 ≤ a ∧ 4*(d : ℤ)-2 ≤ b ∧ a+b ≤ (m : ℤ) ∧ b+(d : ℤ)-1 < a ∧
      ((r : ℤ)-1)^2*(2*a+4*(b+(d : ℤ)-1)+11) < 2*(a^2+1)

lemma deficiency_bounds (D a b m d : ℤ) (hD : 4 ≤ D) (hd : 1 ≤ d)
    (ha : 2 ≤ a) (hb : 4*d-2 ≤ b) (hm : a+b ≤ m) (hc : b+d-1 < a)
    (htrace : D*(2*a+4*(b+d-1)+11) < 2*(a^2+1)) :
    9*d-4 ≤ m ∧ D*(m+6*d+1) ≤ (m-4*d+2)^2 := by
  have ha0 : 5*d-2 ≤ a := by omega
  have hm0 : 9*d-4 ≤ m := by omega
  let M := m-4*d+2
  have haM : a ≤ M := by dsimp [M]; omega
  have hdiff : 2*(a+10*d-1)+1 ≤ 2*a+4*(b+d-1)+11 := by omega
  have hdiff' := mul_le_mul_of_nonneg_left hdiff (show 0 ≤ D by omega)
  have hbase : D*(a+10*d-1) ≤ a^2 := by nlinarith only [hdiff',htrace,hD]
  have hpos := mul_pos (show 0 < D by omega) (show 0 < 10*d-1 by omega)
  have hDa : D < a := by
    by_contra! h
    have hp := mul_nonneg (show 0 ≤ D-a by omega) (show 0 ≤ a by omega)
    nlinarith only [hbase,hpos,hp]
  have hshift := mul_nonneg (sub_nonneg.mpr haM) (show 0 ≤ M+a-D by omega)
  have hout : D*(M+10*d-1) ≤ M^2 := by nlinarith only [hbase,hshift]
  refine ⟨hm0, ?_⟩
  dsimp [M] at hout
  convert hout using 1 <;> ring

def H2 : Prop :=
  ∀ (n r m d : ℕ) (K U : Finset (Finset (Fin n))) (L R : Fin m → Finset (Fin n)),
    3 ≤ r → r*r+r-1 ≤ n → n ≤ r*((n-r)/(r-1)) → (∃ T∈K,T.card=r) → (∀ A∈K,r ≤ A.card) →
    (∀ A∈K,∀ B∈K,A≠B → (A∩B).card ≤ 1) → (∀ T∈K,n ≤ ((K.erase T).filter fun A => (T∩A).Nonempty).card) →
    (¬ ∃ e : Fin n ≃ Fin n,∀ A∈K.image (Finset.map e.toEmbedding),3 ≤ A.card → ∃ l r : Fin n,A=Finset.Icc l r) →
    (¬ ∃ P Q : Finset (Finset (Fin n)),P∪Q=K ∧ Disjoint P Q ∧ (∀ A∈P,∀ B∈P,A≠B → (A∩B).Nonempty) ∧
    (∀ A∈Q,∀ B∈Q,A≠B → (A∩B).Nonempty)) → (¬ ∃ T⊆K,T.card=3 ∧ ∀ A∈T,∀ B∈T,A≠B → Disjoint A B) →
    (∀ i,L i∈K) → (∀ i,R i∈K) → zz11 L → zz11 R → (∀ i j,L i≠R j) →
    (∀ i,Disjoint (L i) (R i)) → U⊆K → (∀ A∈U,∀ B∈U,¬ Disjoint A B) → (∀ i,∀ A∈U,¬ Disjoint (L i) A) →
    (∀ i,L i∉U) → (∀ i,R i∉U) → K.card=U.card+2*m → 1 ≤ d → n+d=U.card+m → 4*(r-1) ≤ m →
    (∃ g : (U ∪ univ.image L : Finset _) → ℝ,(∃ A,g A≠0) ∧ (∑ A,g A)=0 ∧
      (∀ A,A.val∈U → g A=0) ∧ ∀ i : Fin n,∑ B,g B*(if i∈B.val then 1 else 0)=0) →
    (∃ i j,i≠j ∧ Disjoint (L i) (L j) ∧ ∀ x∈U,¬ Disjoint x (R i)) →
    9*(d : ℤ)-4 ≤ (m : ℤ) → ((r : ℤ)-1)^2*((m : ℤ)+6*(d : ℤ)+1) ≤ ((m : ℤ)-4*(d : ℤ)+2)^2 →
    ∃ l v : Fin (m+1) → Finset (Fin n),(∀ i,l i∈K) ∧ (∀ i,v i∈K) ∧ zz11 l ∧
      zz11 v ∧ (∀ i j,l i≠v j) ∧ ∀ i,Disjoint (l i) (v i)

set_option maxHeartbeats 0 in
theorem main : H1 → H2 → OMA.R_Erdos19_erdos_19_R1_H2_R1_H2_R1_H2_R1.H1 := by
  classical
  intro h1 h2 n r K hr gap pack witness size linear degree many disorder nonsplit tri
    m L R U lk rk il ir apart matched sub um lm lo ro count big band dep dead
  by_contra hn
  let d := U.card+m-n
  have hd : 1 ≤ d := by dsimp [d]; omega
  have hnd : n+d=U.card+m := by dsimp [d]; omega
  have hk : K.card=n+m+d := by omega
  obtain ⟨a,b,ha,hb,hab,hc,htrace⟩ :=
    h1 n r m d K hr hd size linear tri hk ⟨L,R,lk,rk,il,ir,apart,matched⟩ hn
  have hrI : (3 : ℤ) ≤ (r : ℤ) := by exact_mod_cast hr
  have hD : 4 ≤ ((r : ℤ)-1)^2 := by
    nlinarith only [mul_nonneg (show 0 ≤ (r : ℤ)-3 by omega) (show 0 ≤ (r : ℤ)+1 by omega)]
  have hdI : (1 : ℤ) ≤ (d : ℤ) := by exact_mod_cast hd
  obtain ⟨hmlow,hgap⟩ := deficiency_bounds _ a b (m : ℤ) (d : ℤ) hD hdI ha hb hab hc htrace
  obtain ⟨S,i,j,hS,hi,hj,hij,hdis,hdead⟩ := dead
  exact hn (h2 n r m d K U L R hr gap pack witness size linear degree disorder nonsplit tri
    lk rk il ir apart matched sub um lm lo ro count hd hnd band dep ⟨i,j,hij,hdis,hdead⟩ hmlow hgap)

end OMA.R_Erdos19_erdos_19_R1_H2_R1_H2_R1_H2_R1_H1_R1

namespace OMACombCase1

namespace E19ThreeStarCutoff

open Finset
open scoped Classical

def Star {n : ℕ} (K : Finset (Finset (Fin n))) (T : Finset (Fin n)) (p : Fin n) :
    Finset (Finset (Fin n)) :=
  (K.erase T).filter (fun A => p ∈ A)

private lemma star_erase_subset_compl {n : ℕ} {K : Finset (Finset (Fin n))} {T A : Finset (Fin n)}
    (hT : T ∈ K) (hlin : ∀ X ∈ K, ∀ Y ∈ K, X ≠ Y → (X ∩ Y).card ≤ 1)
    {p : Fin n} (hpT : p ∈ T) (hA : A ∈ Star K T p) :
    A.erase p ⊆ zz14 \ T := by
  obtain ⟨hAe, hpA⟩ := zz0.mp hA
  obtain ⟨hAT, hAK⟩ := zz4.mp hAe
  intro q hq
  obtain ⟨hqp, hqA⟩ := zz4.mp hq
  refine zz16.mpr ⟨zz2 q, ?_⟩
  intro hqT
  have hsub : ({p, q} : Finset (Fin n)) ⊆ T ∩ A := by
    intro z hz
    simp only [zz9, zz6] at hz
    rcases hz with rfl | rfl
    · exact zz3.mpr ⟨hpT, hpA⟩
    · exact zz3.mpr ⟨hqT, hqA⟩
  have h2 : 2 ≤ (T ∩ A).card := by
    have hpair : ({p, q} : Finset (Fin n)).card = 2 := zz13 (Ne.symm hqp)
    exact hpair ▸ zz5 hsub
  have := hlin T hT A hAK hAT.symm
  omega

private lemma star_sum_budget {n r : ℕ} {K : Finset (Finset (Fin n))} {T : Finset (Fin n)}
    (hT : T ∈ K) (hTcard : T.card = r)
    (hlin : ∀ X ∈ K, ∀ Y ∈ K, X ≠ Y → (X ∩ Y).card ≤ 1)
    {p : Fin n} (hpT : p ∈ T) :
    ∑ A ∈ Star K T p, (A.card - 1) ≤ n - r := by
  have hpw : ((Star K T p : Set (Finset (Fin n)))).PairwiseDisjoint (fun A => A.erase p) := by
    intro A hA B hB hAB
    have hAK : A ∈ K := zz1 (zz0.mp hA).1
    have hBK : B ∈ K := zz1 (zz0.mp hB).1
    have hpA : p ∈ A := (zz0.mp hA).2
    have hpB : p ∈ B := (zz0.mp hB).2
    change Disjoint (A.erase p) (B.erase p)
    rw [zz17]
    intro q hqA hqB
    obtain ⟨hqp, hqA'⟩ := zz4.mp hqA
    obtain ⟨_, hqB'⟩ := zz4.mp hqB
    have hsub : ({p, q} : Finset (Fin n)) ⊆ A ∩ B := by
      intro z hz
      simp only [zz9, zz6] at hz
      rcases hz with rfl | rfl
      · exact zz3.mpr ⟨hpA, hpB⟩
      · exact zz3.mpr ⟨hqA', hqB'⟩
    have h2 : 2 ≤ (A ∩ B).card := by
      have hpair : ({p, q} : Finset (Fin n)).card = 2 := zz13 (Ne.symm hqp)
      exact hpair ▸ zz5 hsub
    have := hlin A hAK B hBK hAB
    omega
  have hsub : (Star K T p).biUnion (fun A => A.erase p) ⊆ zz14 \ T := by
    intro q hq
    obtain ⟨A, hA, hqA⟩ := Finset.mem_biUnion.mp hq
    exact star_erase_subset_compl hT hlin hpT hA hqA
  have hcard : (zz14 \ T).card = n - r := by
    rw [zz18 (zz19 T), zz20,
      Fintype.card_fin, hTcard]
  calc ∑ A ∈ Star K T p, (A.card - 1)
      = ∑ A ∈ Star K T p, (A.erase p).card := by
        refine zz12 rfl fun A hA => ?_
        exact (zz7 (zz0.mp hA).2).symm
    _ = ((Star K T p).biUnion (fun A => A.erase p)).card := (zz21 hpw).symm
    _ ≤ (zz14 \ T).card := zz5 hsub
    _ = n - r := hcard

private lemma star_card_mul_le {n r : ℕ} {K : Finset (Finset (Fin n))} {T : Finset (Fin n)}
    (hT : T ∈ K) (hTcard : T.card = r)
    (hsize : ∀ A ∈ K, r ≤ A.card)
    (hlin : ∀ X ∈ K, ∀ Y ∈ K, X ≠ Y → (X ∩ Y).card ≤ 1)
    {p : Fin n} (hpT : p ∈ T) :
    (Star K T p).card * (r - 1) ≤ n - r := by
  calc (Star K T p).card * (r - 1)
      = ∑ _A ∈ Star K T p, (r - 1) := by simp
    _ ≤ ∑ A ∈ Star K T p, (A.card - 1) := by
        refine zz8 fun A hA => ?_
        have hAK : A ∈ K := zz1 (zz0.mp hA).1
        have := hsize A hAK
        omega
    _ ≤ n - r := star_sum_budget hT hTcard hlin hpT

private lemma star_hit_le_card_sub_one {n : ℕ} {K : Finset (Finset (Fin n))} {T A : Finset (Fin n)}
    (hT : T ∈ K) (hlin : ∀ X ∈ K, ∀ Y ∈ K, X ≠ Y → (X ∩ Y).card ≤ 1)
    {x y : Fin n} (hxT : x ∈ T) (hyT : y ∈ T) (hxy : x ≠ y) (hA : A ∈ Star K T x) :
    ((Star K T y).filter (fun B => (A ∩ B).Nonempty)).card ≤ A.card - 1 := by
  let H := (Star K T y).filter (fun B => (A ∩ B).Nonempty)
  have hsubA : A.erase x ⊆ zz14 \ T := star_erase_subset_compl hT hlin hxT hA
  have hxA : x ∈ A := (zz0.mp hA).2
  have hwitness : ∀ B ∈ H, ∃ q ∈ A.erase x, q ∈ B := by
    intro B hB
    obtain ⟨hBy, q, hq⟩ := zz0.mp hB
    obtain ⟨hqA, hqB⟩ := zz3.mp hq
    have hqx : q ≠ x := by
      intro hq_eq
      subst q
      have hsub : ({x, y} : Finset (Fin n)) ⊆ T ∩ B := by
        intro z hz
        simp only [zz9, zz6] at hz
        rcases hz with rfl | rfl
        · exact zz3.mpr ⟨hxT, hqB⟩
        · exact zz3.mpr ⟨hyT, (zz0.mp hBy).2⟩
      have h2 : 2 ≤ (T ∩ B).card := by
        have hpair : ({x, y} : Finset (Fin n)).card = 2 := zz13 hxy
        exact hpair ▸ zz5 hsub
      obtain ⟨hBT, hBK⟩ := zz4.mp (zz0.mp hBy).1
      have := hlin T hT B hBK hBT.symm
      omega
    exact ⟨q, zz4.mpr ⟨hqx, hqA⟩, hqB⟩
  let f : Finset (Fin n) → Fin n := fun B =>
    if h : B ∈ H then (hwitness B h).choose else x
  have hf_mem : ∀ B ∈ H, f B ∈ A.erase x := by
    intro B hB
    simp only [f, dif_pos hB]
    exact (hwitness B hB).choose_spec.1
  have hf_inB : ∀ B ∈ H, f B ∈ B := by
    intro B hB
    simp only [f, dif_pos hB]
    exact (hwitness B hB).choose_spec.2
  have hf_inj : Set.InjOn f (H : Set (Finset (Fin n))) := by
    intro B₁ hB₁ B₂ hB₂ hEq
    by_contra hne
    have hB₁y : B₁ ∈ Star K T y := (zz0.mp hB₁).1
    have hB₂y : B₂ ∈ Star K T y := (zz0.mp hB₂).1
    have hB₁K : B₁ ∈ K := zz1 (zz0.mp hB₁y).1
    have hB₂K : B₂ ∈ K := zz1 (zz0.mp hB₂y).1
    have hyB₁ : y ∈ B₁ := (zz0.mp hB₁y).2
    have hyB₂ : y ∈ B₂ := (zz0.mp hB₂y).2
    have hq_notT : f B₁ ∉ T := (zz16.mp (hsubA (hf_mem B₁ hB₁))).2
    have hqy : f B₁ ≠ y := fun h => hq_notT (h ▸ hyT)
    have hqB₂ : f B₁ ∈ B₂ := hEq ▸ hf_inB B₂ hB₂
    have hsub : ({y, f B₁} : Finset (Fin n)) ⊆ B₁ ∩ B₂ := by
      intro z hz
      simp only [zz9, zz6] at hz
      rcases hz with rfl | rfl
      · exact zz3.mpr ⟨hyB₁, hyB₂⟩
      · exact zz3.mpr ⟨hf_inB B₁ hB₁, hqB₂⟩
    have h2 : 2 ≤ (B₁ ∩ B₂).card := by
      have hpair : ({y, f B₁} : Finset (Fin n)).card = 2 := zz13 hqy.symm
      exact hpair ▸ zz5 hsub
    have := hlin B₁ hB₁K B₂ hB₂K hne
    omega
  calc H.card
      = (H.image f).card := (Finset.card_image_of_injOn hf_inj).symm
    _ ≤ (A.erase x).card := zz5 (Finset.image_subset_iff.mpr hf_mem)
    _ = A.card - 1 := zz7 hxA

lemma greedy_three_star_bound {n r : ℕ} {K : Finset (Finset (Fin n))} {T : Finset (Fin n)}
    (hr : 2 ≤ r) (hT : T ∈ K) (hTcard : T.card = r)
    (hsize : ∀ A ∈ K, r ≤ A.card)
    (hlin : ∀ X ∈ K, ∀ Y ∈ K, X ≠ Y → (X ∩ Y).card ≤ 1)
    (htri : ¬ ∃ S ⊆ K, S.card = 3 ∧ ∀ A ∈ S, ∀ B ∈ S, A ≠ B → Disjoint A B)
    {x y z : Fin n} (hxT : x ∈ T) (hyT : y ∈ T) (hzT : z ∈ T)
    (hxy : x ≠ y) (hxz : x ≠ z) (hyz : y ≠ z)
    (hxne : (Star K T x).Nonempty) :
    ∃ a : ℕ, r - 1 ≤ a ∧ (Star K T x).card * a ≤ n - r ∧
      (a < (Star K T y).card →
        ((Star K T y).card - a) * ((Star K T z).card - a) + a * (r - 1) ≤ n - r) := by
  obtain ⟨A, hA, hAmin⟩ := Finset.exists_min_image (Star K T x) Finset.card hxne
  let a := A.card - 1
  have hAK : A ∈ K := zz1 (zz0.mp hA).1
  have ha_ge : r - 1 ≤ a := by have := hsize A hAK; omega
  have ha_bud : (Star K T x).card * a ≤ n - r := by
    calc (Star K T x).card * a
        = ∑ _E ∈ Star K T x, a := by simp
      _ ≤ ∑ E ∈ Star K T x, (E.card - 1) := by
          refine zz8 fun E hE => ?_
          have := hAmin E hE; omega
      _ ≤ n - r := star_sum_budget hT hTcard hlin hxT
  refine ⟨a, ha_ge, ha_bud, ?_⟩
  intro hay
  let H₂ := (Star K T y).filter (fun B => (A ∩ B).Nonempty)
  let F₂ := (Star K T y).filter (fun B => ¬ (A ∩ B).Nonempty)
  have hpart₂ : H₂.card + F₂.card = (Star K T y).card :=
    Finset.card_filter_add_card_filter_not _
  have hH₂_le : H₂.card ≤ a := star_hit_le_card_sub_one hT hlin hxT hyT hxy hA
  have hF₂_ne : F₂.Nonempty := Finset.card_pos.mp (by omega)
  obtain ⟨B, hB, hBmin⟩ := Finset.exists_min_image F₂ Finset.card hF₂_ne
  have hBy : B ∈ Star K T y := (zz0.mp hB).1
  have hBK : B ∈ K := zz1 (zz0.mp hBy).1
  have hAB_disj : Disjoint A B :=
    Finset.disjoint_iff_inter_eq_empty.mpr
      (Finset.not_nonempty_iff_eq_empty.mp (zz0.mp hB).2)
  let b := B.card - 1
  have hb_ge : r - 1 ≤ b := by have := hsize B hBK; omega
  have hbud_y : F₂.card * b + H₂.card * (r - 1) ≤ n - r := by
    have hdisjHF : Disjoint H₂ F₂ := Finset.disjoint_filter.mpr fun _ _ h1 h2 => h2 h1
    have hunionHF : H₂ ∪ F₂ = Star K T y := by
      ext E
      simp only [H₂, F₂, Finset.mem_union, zz0]
      tauto
    have hsumF : F₂.card * b ≤ ∑ E ∈ F₂, (E.card - 1) := by
      calc F₂.card * b = ∑ _E ∈ F₂, b := by simp
        _ ≤ ∑ E ∈ F₂, (E.card - 1) := zz8 fun E hE => by
            have := hBmin E hE; omega
    have hsumH : H₂.card * (r - 1) ≤ ∑ E ∈ H₂, (E.card - 1) := by
      calc H₂.card * (r - 1) = ∑ _E ∈ H₂, (r - 1) := by simp
        _ ≤ ∑ E ∈ H₂, (E.card - 1) := zz8 fun E hE => by
            have hEK : E ∈ K := zz1 (zz0.mp (zz0.mp hE).1).1
            have := hsize E hEK; omega
    have htot := star_sum_budget hT hTcard hlin hyT
    rw [← hunionHF, Finset.sum_union hdisjHF] at htot
    omega
  have hbud_ab : ((Star K T y).card - a) * b + a * (r - 1) ≤ n - r := by
    have hsplit : F₂.card = ((Star K T y).card - a) + (a - H₂.card) := by omega
    have hmono : (a - H₂.card) * (r - 1) ≤ (a - H₂.card) * b :=
      zz24 (a - H₂.card) hb_ge
    have hmul : F₂.card * b = ((Star K T y).card - a) * b + (a - H₂.card) * b := by
      rw [hsplit, Nat.add_mul]
    have ha_split : a * (r - 1) = (a - H₂.card) * (r - 1) + H₂.card * (r - 1) := by
      rw [← Nat.add_mul, Nat.sub_add_cancel hH₂_le]
    omega
  have hz_le : (Star K T z).card ≤ a + b := by
    by_contra hbig_z
    push Not at hbig_z
    let H₃A := (Star K T z).filter (fun C => (A ∩ C).Nonempty)
    let H₃B := (Star K T z).filter (fun C => (B ∩ C).Nonempty)
    have hH₃A : H₃A.card ≤ a := star_hit_le_card_sub_one hT hlin hxT hzT hxz hA
    have hH₃B : H₃B.card ≤ b := star_hit_le_card_sub_one hT hlin hyT hzT hyz hBy
    have hU_le : (H₃A ∪ H₃B).card ≤ a + b := (Finset.card_union_le H₃A H₃B).trans (by omega)
    have hsubU : H₃A ∪ H₃B ⊆ Star K T z :=
      Finset.union_subset (Finset.filter_subset _ _) (Finset.filter_subset _ _)
    have hsdiff_pos : 0 < (Star K T z \ (H₃A ∪ H₃B)).card := by
      rw [zz18 hsubU]
      omega
    obtain ⟨C, hC⟩ := Finset.card_pos.mp hsdiff_pos
    obtain ⟨hCz, hCnot⟩ := zz16.mp hC
    have hCK : C ∈ K := zz1 (zz0.mp hCz).1
    have hAC_disj : Disjoint A C := by
      rw [Finset.disjoint_iff_inter_eq_empty]
      by_contra hne
      have hne' : (A ∩ C).Nonempty := Finset.nonempty_iff_ne_empty.mpr hne
      exact hCnot (Finset.mem_union_left _ (zz0.mpr ⟨hCz, hne'⟩))
    have hBC_disj : Disjoint B C := by
      rw [Finset.disjoint_iff_inter_eq_empty]
      by_contra hne
      have hne' : (B ∩ C).Nonempty := Finset.nonempty_iff_ne_empty.mpr hne
      exact hCnot (Finset.mem_union_right _ (zz0.mpr ⟨hCz, hne'⟩))
    have hne_self : ∀ E ∈ K, ¬ Disjoint E E := fun E hE hd => by
      have he : E = ∅ := disjoint_self.mp hd
      have := hsize E hE
      rw [he, Finset.card_empty] at this
      omega
    have hAB_ne : A ≠ B := fun h => hne_self A hAK (h ▸ hAB_disj)
    have hAC_ne : A ≠ C := fun h => hne_self A hAK (h ▸ hAC_disj)
    have hBC_ne : B ≠ C := fun h => hne_self B hBK (h ▸ hBC_disj)
    apply htri
    refine ⟨{A, B, C}, ?_, ?_, ?_⟩
    · intro Z hZ
      simp only [zz9, zz6] at hZ
      rcases hZ with rfl | rfl | rfl <;> assumption
    · rw [Finset.card_insert_of_notMem (by simp [hAB_ne, hAC_ne]), zz13 hBC_ne]
    · intro X hX Y hY hXY
      simp only [zz9, zz6] at hX hY
      rcases hX with rfl | rfl | rfl <;> rcases hY with rfl | rfl | rfl
      · exact (hXY rfl).elim
      · exact hAB_disj
      · exact hAC_disj
      · exact hAB_disj.symm
      · exact (hXY rfl).elim
      · exact hBC_disj
      · exact hAC_disj.symm
      · exact hBC_disj.symm
      · exact (hXY rfl).elim
  have hsub_le : (Star K T z).card - a ≤ b := by omega
  have hmul_le : ((Star K T y).card - a) * ((Star K T z).card - a) ≤ ((Star K T y).card - a) * b :=
    zz24 _ hsub_le
  omega

private lemma arith_r3 (n e₁ e₂ e₃ a₁ a₃ : ℕ)
    (hgap : 11 ≤ n)
    (he₂₁ : e₂ ≤ e₁) (he₃₂ : e₃ ≤ e₂)
    (hsum : n ≤ e₁ + e₂ + e₃)
    (he₁_cap : e₁ * 2 ≤ n - 3) (he₂_cap : e₂ * 2 ≤ n - 3)
    (ha₁_ge : 2 ≤ a₁) (ha₁_bud : e₁ * a₁ ≤ n - 3)
    (hfwd : a₁ < e₂ → (e₂ - a₁) * (e₃ - a₁) + a₁ * 2 ≤ n - 3)
    (ha₃_ge : 2 ≤ a₃) (ha₃_bud : e₃ * a₃ ≤ n - 3)
    (hbwd : a₃ < e₂ → (e₂ - a₃) * (e₁ - a₃) + a₃ * 2 ≤ n - 3) :
    n = 11 ∨ n = 12 ∨ n = 13 ∨ n = 15 := by
  have ha₁_eq : a₁ = 2 := by
    by_contra hne
    have hge : 3 ≤ a₁ := by omega
    have h1 : 3 * e₁ ≤ e₁ * a₁ := by rw [Nat.mul_comm]; exact zz24 e₁ hge
    omega
  subst ha₁_eq
  by_cases h15 : n ≤ 15
  · by_cases h14 : n = 14
    · subst h14
      exfalso
      have he1 : e₁ = 5 := by omega
      have he2 : e₂ = 5 := by omega
      have he3_cases : e₃ = 4 ∨ e₃ = 5 := by omega
      rcases he3_cases with he3 | he3
      · have ha3_le : 4 * a₃ ≤ 11 := by rw [← he3]; exact ha₃_bud
        have ha3 : a₃ = 2 := by omega
        have hb := hbwd (by omega)
        rw [he1, he2, ha3] at hb
        omega
      · have hf := hfwd (by omega)
        rw [he2, he3] at hf
        omega
    · omega
  · exfalso
    have hn16 : 16 ≤ n := by omega
    have he₃_ge3 : 3 ≤ e₃ := by omega
    by_cases he3_3 : e₃ = 3
    · subst he3_3
      have he12 : 2 * e₁ = n - 3 ∧ 2 * e₂ = n - 3 := by omega
      have ha3_le : 3 * a₃ ≤ n - 3 := by omega
      have ha3_lt : a₃ < e₂ := by omega
      have hb := hbwd ha3_lt
      have he1_sub : 3 ≤ e₁ - a₃ := by omega
      have hmul : (e₂ - a₃) * 3 ≤ (e₂ - a₃) * (e₁ - a₃) := zz24 _ he1_sub
      omega
    · by_cases he3_4 : e₃ = 4
      · subst he3_4
        have ha3_le : 4 * a₃ ≤ n - 3 := by omega
        have ha3_lt : a₃ < e₂ := by omega
        have hb := hbwd ha3_lt
        have he1_sub : 3 ≤ e₁ - a₃ := by omega
        have hmul : (e₂ - a₃) * 3 ≤ (e₂ - a₃) * (e₁ - a₃) := zz24 _ he1_sub
        omega
      · by_cases he3_5 : e₃ = 5
        · subst he3_5
          have hf := hfwd (by omega)
          by_cases hn20 : 20 ≤ n
          · omega
          · have ha3_le : 5 * a₃ ≤ n - 3 := by omega
            have ha3_ub : a₃ ≤ 3 := by omega
            have ha3_lt : a₃ < e₂ := by omega
            have hb := hbwd ha3_lt
            have he2_ub : e₂ ≤ 6 := by omega
            interval_cases e₂ <;> interval_cases a₃ <;> omega
        · have he3_6 : 6 ≤ e₃ := by omega
          have hf := hfwd (by omega)
          have hu : (4 : ℤ) ≤ (e₂ : ℤ) - 2 := by omega
          have hv : (4 : ℤ) ≤ (e₃ : ℤ) - 2 := by omega
          have huv : (n : ℤ) - 5 ≤ 2 * (((e₂ : ℤ) - 2) + ((e₃ : ℤ) - 2)) := by omega
          have hfZ : ((e₂ : ℤ) - 2) * ((e₃ : ℤ) - 2) + 4 ≤ (n : ℤ) - 3 := by
            zify [show 2 ≤ e₂ by omega, show 2 ≤ e₃ by omega, show 3 ≤ n by omega] at hf
            linarith
          nlinarith only [hu, hv, huv, hfZ]

private lemma arith_r4_caseA (n r e₁ e₂ e₃ : ℕ)
    (hrZ : (4 : ℤ) ≤ r) (hnZ : 2 * (r : ℤ) ^ 2 - 2 * (r : ℤ) + 2 ≤ (n : ℤ))
    (he₁_capZ : (e₁ : ℤ) * ((r : ℤ) - 1) ≤ (n : ℤ) - r)
    (hsumZ : (n : ℤ) ≤ (e₁ : ℤ) + e₂ + ((r : ℤ) - 2) * e₃)
    (he₃₂Z : (e₃ : ℤ) ≤ e₂)
    (hfZ : ((e₂ : ℤ) - ((r : ℤ) - 1)) * ((e₃ : ℤ) - ((r : ℤ) - 1)) + ((r : ℤ) - 1) ^ 2 ≤ (n : ℤ) - r)
    (hA : 2 * r ≤ e₃) : False := by
  set u : ℤ := (e₂ : ℤ) - ((r : ℤ) - 1)
  set v : ℤ := (e₃ : ℤ) - ((r : ℤ) - 1)
  have hv_ge : (r : ℤ) + 1 ≤ v := by omega
  have hu_nonneg : 0 ≤ u := by omega
  have he₂_low : ((r : ℤ) - 1) ^ 2 * (e₂ : ℤ) ≥ ((r : ℤ) - 2) * (n : ℤ) + (r : ℤ) := by
    have h1 : (n : ℤ) ≤ (e₁ : ℤ) + ((r : ℤ) - 1) * e₂ := by nlinarith only [hsumZ, he₃₂Z, hrZ]
    nlinarith only [h1, he₁_capZ, hrZ]
  have hu_id : ((r : ℤ) - 1) ^ 2 * u =
      ((r : ℤ) - 1) ^ 2 * (e₂ : ℤ) - ((r : ℤ) - 1) ^ 3 := by ring
  have hu_low : ((r : ℤ) - 1) ^ 2 * u ≥
      ((r : ℤ) - 2) * (n : ℤ) + (r : ℤ) - ((r : ℤ) - 1) ^ 3 := by linarith [he₂_low, hu_id]
  have hmul_uv : ((r : ℤ) - 1) ^ 2 * (u * v) ≥
      ((r : ℤ) + 1) * (((r : ℤ) - 2) * (n : ℤ) + (r : ℤ) - ((r : ℤ) - 1) ^ 3) := by
    have hnn : 0 ≤ ((r : ℤ) - 1) ^ 2 * u := by nlinarith only [hu_nonneg, hrZ]
    have h1 : ((r : ℤ) - 1) ^ 2 * u * ((r : ℤ) + 1) ≤ ((r : ℤ) - 1) ^ 2 * u * v := by
      nlinarith only [hnn, hv_ge]
    have h2 : ((r : ℤ) + 1) * (((r : ℤ) - 2) * (n : ℤ) + (r : ℤ) - ((r : ℤ) - 1) ^ 3) ≤
        ((r : ℤ) + 1) * (((r : ℤ) - 1) ^ 2 * u) := by nlinarith only [hu_low, hrZ]
    linarith
  have hprod_scaled : ((r : ℤ) - 1) ^ 2 * (u * v) ≤
      ((r : ℤ) - 1) ^ 2 * ((n : ℤ) - r - ((r : ℤ) - 1) ^ 2) := by
    have hnn : (0 : ℤ) ≤ ((r : ℤ) - 1) ^ 2 := by nlinarith only [hrZ]
    have hp : u * v ≤ (n : ℤ) - r - ((r : ℤ) - 1) ^ 2 := by linarith [hfZ]
    nlinarith only [hnn, hp]
  have hgap : ((r : ℤ) + 1) * (((r : ℤ) - 2) * (n : ℤ) + (r : ℤ) - ((r : ℤ) - 1) ^ 3) -
      ((r : ℤ) - 1) ^ 2 * ((n : ℤ) - r - ((r : ℤ) - 1) ^ 2) =
      ((r : ℤ) - 3) * ((n : ℤ) - (2 * (r : ℤ) ^ 2 - 2 * (r : ℤ) + 2)) +
      ((r : ℤ) - 2) * ((r : ℤ) ^ 2 - (r : ℤ) + 2) := by ring
  have hpos_gap : (0 : ℤ) <
      ((r : ℤ) - 3) * ((n : ℤ) - (2 * (r : ℤ) ^ 2 - 2 * (r : ℤ) + 2)) +
      ((r : ℤ) - 2) * ((r : ℤ) ^ 2 - (r : ℤ) + 2) := by
    have h1 : 0 ≤ ((r : ℤ) - 3) * ((n : ℤ) - (2 * (r : ℤ) ^ 2 - 2 * (r : ℤ) + 2)) := by
      nlinarith only [hrZ, hnZ]
    have h2 : (0 : ℤ) < ((r : ℤ) - 2) * ((r : ℤ) ^ 2 - (r : ℤ) + 2) := by
      have hq : (0 : ℤ) < (r : ℤ) ^ 2 - (r : ℤ) + 2 := by nlinarith only [hrZ]
      nlinarith only [hrZ, hq]
    linarith
  linarith

private lemma arith_r4_caseB (n r e₁ e₂ e₃ : ℕ)
    (hr : 4 ≤ r) (hrn : r ≤ n) (hrZ : (4 : ℤ) ≤ r)
    (he₃₂ : e₃ ≤ e₂)
    (he₁_capZ : (e₁ : ℤ) * ((r : ℤ) - 1) ≤ (n : ℤ) - r)
    (hsumZ : (n : ℤ) ≤ (e₁ : ℤ) + e₂ + ((r : ℤ) - 2) * e₃)
    (hfZ : ((e₂ : ℤ) - ((r : ℤ) - 1)) * ((e₃ : ℤ) - ((r : ℤ) - 1)) + ((r : ℤ) - 1) ^ 2 ≤ (n : ℤ) - r)
    (hbwd_ex : 0 < e₃ → ∃ a₃ : ℕ, r - 1 ≤ a₃ ∧ e₃ * a₃ ≤ n - r ∧
      (a₃ < e₂ → (e₂ - a₃) * (e₁ - a₃) + a₃ * (r - 1) ≤ n - r))
    (hB : e₃ = 2 * r - 1) : False := by
  have he₃_pos : 0 < e₃ := by omega
  have he3Z : (e₃ : ℤ) = 2 * (r : ℤ) - 1 := by omega
  have hre2 : (r : ℤ) * (e₂ : ℤ) ≤ (n : ℤ) - 1 := by
    have h1 : (r : ℤ) * ((e₂ : ℤ) - ((r : ℤ) - 1)) + ((r : ℤ) - 1) ^ 2 ≤ (n : ℤ) - r := by
      have : (e₃ : ℤ) - ((r : ℤ) - 1) = r := by linarith
      rw [this] at hfZ
      linarith
    linarith
  by_cases he2_big : 2 * r ≤ e₂
  · have hn_ge : 2 * (r : ℤ) ^ 2 + 1 ≤ (n : ℤ) := by
      have h2r : 2 * (r : ℤ) ≤ e₂ := by exact_mod_cast he2_big
      nlinarith only [hre2, h2r, hrZ]
    have hstep1 : ((r : ℤ) - 1) * (e₂ : ℤ) ≥
        ((r : ℤ) - 2) * (n : ℤ) + (r : ℤ) - ((r : ℤ) - 1) * ((r : ℤ) - 2) * (2 * (r : ℤ) - 1) := by
      have hs : (n : ℤ) ≤ (e₁ : ℤ) + e₂ + ((r : ℤ) - 2) * (2 * (r : ℤ) - 1) := by rw [← he3Z]; exact hsumZ
      nlinarith only [hs, he₁_capZ, hrZ]
    have hstep2 : ((r : ℤ) - 1) * ((n : ℤ) - 1) ≥
        (r : ℤ) * ((r : ℤ) - 2) * (n : ℤ) + (r : ℤ) ^ 2 -
        (r : ℤ) * ((r : ℤ) - 1) * ((r : ℤ) - 2) * (2 * (r : ℤ) - 1) := by
      have hm1 : (r : ℤ) * (((r : ℤ) - 1) * (e₂ : ℤ)) ≤ ((r : ℤ) - 1) * ((n : ℤ) - 1) := by
        nlinarith only [hre2, hrZ]
      have hm2 : (r : ℤ) * (((r : ℤ) - 2) * (n : ℤ) + (r : ℤ) -
          ((r : ℤ) - 1) * ((r : ℤ) - 2) * (2 * (r : ℤ) - 1)) ≤
          (r : ℤ) * (((r : ℤ) - 1) * (e₂ : ℤ)) := by
        nlinarith only [hstep1, hrZ]
      linarith
    have hdiff_id : ((r : ℤ) ^ 2 - 3 * (r : ℤ) + 1) * (2 * (r : ℤ) ^ 2 + 1) -
        ((r : ℤ) * ((r : ℤ) - 1) * ((r : ℤ) - 2) * (2 * (r : ℤ) - 1) - (r : ℤ) ^ 2 + (r : ℤ) - 1) =
        (r : ℤ) ^ 3 - 3 * (r : ℤ) ^ 2 - 2 * (r : ℤ) + 2 := by ring
    have hdiff_pos : (0 : ℤ) < (r : ℤ) ^ 3 - 3 * (r : ℤ) ^ 2 - 2 * (r : ℤ) + 2 := by
      have hq : (4 : ℤ) ≤ (r : ℤ) * ((r : ℤ) - 3) := by nlinarith only [hrZ]
      have hq2 : (r : ℤ) ^ 3 - 3 * (r : ℤ) ^ 2 - 2 * (r : ℤ) + 2 =
          (r : ℤ) * ((r : ℤ) * ((r : ℤ) - 3) - 2) + 2 := by ring
      nlinarith only [hq, hq2, hrZ]
    have hcoef : (0 : ℤ) < (r : ℤ) ^ 2 - 3 * (r : ℤ) + 1 := by nlinarith only [hrZ]
    have hstep3 : ((r : ℤ) ^ 2 - 3 * (r : ℤ) + 1) * (n : ℤ) ≤
        (r : ℤ) * ((r : ℤ) - 1) * ((r : ℤ) - 2) * (2 * (r : ℤ) - 1) - (r : ℤ) ^ 2 + (r : ℤ) - 1 := by
      linarith [hstep2]
    have hstep4 : ((r : ℤ) ^ 2 - 3 * (r : ℤ) + 1) * (2 * (r : ℤ) ^ 2 + 1) ≤
        ((r : ℤ) ^ 2 - 3 * (r : ℤ) + 1) * (n : ℤ) := by nlinarith only [hcoef, hn_ge]
    linarith
  · have he2_eq : e₂ = 2 * r - 1 := by omega
    have he2Z : (e₂ : ℤ) = 2 * (r : ℤ) - 1 := by omega
    have hn_eq : (n : ℤ) = 2 * (r : ℤ) ^ 2 - (r : ℤ) + 1 := by
      have hlo : 2 * (r : ℤ) ^ 2 - (r : ℤ) + 1 ≤ (n : ℤ) := by
        rw [he2Z] at hre2; linarith
      have hs : (n : ℤ) ≤ (e₁ : ℤ) + ((r : ℤ) - 1) * (2 * (r : ℤ) - 1) := by
        rw [he2Z, he3Z] at hsumZ; linarith
      have hhi : ((r : ℤ) - 2) * (n : ℤ) ≤
          ((r : ℤ) - 2) * (2 * (r : ℤ) ^ 2 - (r : ℤ) + 1) + 1 := by
        have hm : ((r : ℤ) - 1) * (n : ℤ) ≤
            ((n : ℤ) - r) + ((r : ℤ) - 1) ^ 2 * (2 * (r : ℤ) - 1) := by
          nlinarith only [hs, he₁_capZ, hrZ]
        linarith
      by_contra hne
      have hgt : 2 * (r : ℤ) ^ 2 - (r : ℤ) + 2 ≤ (n : ℤ) := by omega
      nlinarith only [hhi, hgt, hrZ]
    have he1_eq : (e₁ : ℤ) = 2 * (r : ℤ) := by
      have hlo : 2 * (r : ℤ) ≤ (e₁ : ℤ) := by rw [he2Z, he3Z, hn_eq] at hsumZ; linarith
      have hhi : (e₁ : ℤ) * ((r : ℤ) - 1) ≤ 2 * (r : ℤ) ^ 2 - 2 * (r : ℤ) + 1 := by
        rw [hn_eq] at he₁_capZ; linarith
      by_contra hne
      have hgt : 2 * (r : ℤ) + 1 ≤ (e₁ : ℤ) := by omega
      nlinarith only [hhi, hgt, hrZ]
    obtain ⟨a₃, ha₃_ge, ha₃_bud, hbwd⟩ := hbwd_ex he₃_pos
    have ha₃_eq : a₃ = r - 1 := by
      by_contra hne
      have hge : (r : ℤ) ≤ a₃ := by omega
      have hbudZ : (2 * (r : ℤ) - 1) * (a₃ : ℤ) ≤ (n : ℤ) - r := by
        have h := ha₃_bud; zify [hrn] at h; rw [he3Z] at h; exact h
      nlinarith only [hbudZ, hge, hn_eq, hrZ]
    subst ha₃_eq
    have hb := hbwd (by omega)
    have hbZ : ((e₂ : ℤ) - ((r : ℤ) - 1)) * ((e₁ : ℤ) - ((r : ℤ) - 1)) +
        ((r : ℤ) - 1) ^ 2 ≤ (n : ℤ) - r := by
      zify [show r - 1 ≤ e₂ by omega, show r - 1 ≤ e₁ by omega, show 1 ≤ r by omega, hrn] at hb
      have hsq : ((r : ℤ) - 1) * ((r : ℤ) - 1) = ((r : ℤ) - 1) ^ 2 := by ring
      linarith [hb, hsq]
    rw [he1_eq, he2Z, hn_eq] at hbZ
    nlinarith only [hbZ, hrZ]

private lemma arith_r4_caseC (n r e₁ e₂ e₃ : ℕ)
    (hr : 4 ≤ r) (hrn : r ≤ n) (hrZ : (4 : ℤ) ≤ r)
    (hnZ : 2 * (r : ℤ) ^ 2 - 2 * (r : ℤ) + 2 ≤ (n : ℤ))
    (he₂₁ : e₂ ≤ e₁) (_he₃₂ : e₃ ≤ e₂)
    (he₁_cap : e₁ * (r - 1) ≤ n - r) (he₂_cap : e₂ * (r - 1) ≤ n - r)
    (hsum : n ≤ e₁ + e₂ + (r - 2) * e₃)
    (he₁_capZ : (e₁ : ℤ) * ((r : ℤ) - 1) ≤ (n : ℤ) - r)
    (he₂_capZ : (e₂ : ℤ) * ((r : ℤ) - 1) ≤ (n : ℤ) - r)
    (hsumZ : (n : ℤ) ≤ (e₁ : ℤ) + e₂ + ((r : ℤ) - 2) * e₃)
    (hbwd_ex : 0 < e₃ → ∃ a₃ : ℕ, r - 1 ≤ a₃ ∧ e₃ * a₃ ≤ n - r ∧
      (a₃ < e₂ → (e₂ - a₃) * (e₁ - a₃) + a₃ * (r - 1) ≤ n - r))
    (hC : e₃ = 2 * r - 2) : False := by
  have he₃_pos : 0 < e₃ := by omega
  have he3Z : (e₃ : ℤ) = 2 * (r : ℤ) - 2 := by omega
  have hbound_n : ((r : ℤ) - 3) * ((n : ℤ) - (2 * (r : ℤ) ^ 2 - 2 * (r : ℤ) + 2)) ≤ 2 := by
    have h1 : ((r : ℤ) - 3) * (n : ℤ) + 2 * (r : ℤ) ≤
        ((r : ℤ) - 1) * ((r : ℤ) - 2) * (2 * (r : ℤ) - 2) := by
      rw [he3Z] at hsumZ
      nlinarith only [hsumZ, he₁_capZ, he₂_capZ, hrZ]
    linarith
  by_cases hbase : (n : ℤ) = 2 * (r : ℤ) ^ 2 - 2 * (r : ℤ) + 2
  · have he1_le : (e₁ : ℤ) ≤ 2 * (r : ℤ) - 1 := by
      by_contra hgt
      have hge : 2 * (r : ℤ) ≤ e₁ := by omega
      rw [hbase] at he₁_capZ
      nlinarith only [he₁_capZ, hge, hrZ]
    have he2_le : (e₂ : ℤ) ≤ 2 * (r : ℤ) - 1 := by omega
    have he1_eq : (e₁ : ℤ) = 2 * (r : ℤ) - 1 := by rw [he3Z, hbase] at hsumZ; linarith
    have he2_eq : (e₂ : ℤ) = 2 * (r : ℤ) - 1 := by rw [he3Z, hbase] at hsumZ; linarith
    obtain ⟨a₃, ha₃_ge, ha₃_bud, hbwd⟩ := hbwd_ex he₃_pos
    have ha₃_eq : a₃ = r - 1 := by
      by_contra hne
      have hge : (r : ℤ) ≤ a₃ := by omega
      have hbudZ : (2 * (r : ℤ) - 2) * (a₃ : ℤ) ≤ (n : ℤ) - r := by
        have h := ha₃_bud; zify [hrn] at h; rw [he3Z] at h; exact h
      nlinarith only [hbudZ, hge, hbase, hrZ]
    subst ha₃_eq
    have hb := hbwd (by omega)
    have hbZ : ((e₂ : ℤ) - ((r : ℤ) - 1)) * ((e₁ : ℤ) - ((r : ℤ) - 1)) +
        ((r : ℤ) - 1) ^ 2 ≤ (n : ℤ) - r := by
      zify [show r - 1 ≤ e₂ by omega, show r - 1 ≤ e₁ by omega, show 1 ≤ r by omega, hrn] at hb
      have hsq : ((r : ℤ) - 1) * ((r : ℤ) - 1) = ((r : ℤ) - 1) ^ 2 := by ring
      linarith [hb, hsq]
    rw [he1_eq, he2_eq, hbase] at hbZ
    nlinarith only [hbZ, hrZ]
  · have hngt : 2 * (r : ℤ) ^ 2 - 2 * (r : ℤ) + 3 ≤ (n : ℤ) := by omega
    have hr_le5 : r ≤ 5 := by
      by_contra h6
      have h6Z : (6 : ℤ) ≤ r := by omega
      nlinarith only [hbound_n, hngt, h6Z]
    interval_cases r
    · have hn28 : n = 27 ∨ n = 28 := by omega
      rcases hn28 with rfl | rfl
      · omega
      · have he1_eq : e₁ = 8 := by omega
        have he2_eq : e₂ = 8 := by omega
        obtain ⟨a₃, ha₃_ge, ha₃_bud, hbwd⟩ := hbwd_ex he₃_pos
        have ha3_le : a₃ ≤ 4 := by
          have he3_6 : e₃ = 6 := by omega
          have h6 : 6 * a₃ ≤ 24 := by rw [← he3_6]; exact ha₃_bud
          omega
        have hb := hbwd (by omega)
        rw [he1_eq, he2_eq] at hb
        interval_cases a₃ <;> omega
    · have hn43 : n = 43 := by omega
      subst hn43
      omega

private lemma arith_r4 (n r e₁ e₂ e₃ a₁ : ℕ)
    (hr : 4 ≤ r) (hrn : r ≤ n) (hn_big : 2 * r * r - 2 * r + 2 ≤ n)
    (he₂₁ : e₂ ≤ e₁) (he₃₂ : e₃ ≤ e₂)
    (hsum : n ≤ e₁ + e₂ + (r - 2) * e₃)
    (he₁_cap : e₁ * (r - 1) ≤ n - r) (he₂_cap : e₂ * (r - 1) ≤ n - r)
    (ha₁_ge : r - 1 ≤ a₁) (ha₁_bud : e₁ * a₁ ≤ n - r)
    (hfwd : a₁ < e₂ → (e₂ - a₁) * (e₃ - a₁) + a₁ * (r - 1) ≤ n - r)
    (hbwd_ex : 0 < e₃ → ∃ a₃ : ℕ, r - 1 ≤ a₃ ∧ e₃ * a₃ ≤ n - r ∧
      (a₃ < e₂ → (e₂ - a₃) * (e₁ - a₃) + a₃ * (r - 1) ≤ n - r)) : False := by
  have hre₁ : n ≤ r * e₁ := by
    have h1 : (r - 2) * e₃ ≤ (r - 2) * e₁ := zz24 (r - 2) (he₃₂.trans he₂₁)
    have h2 : e₁ + e₁ + (r - 2) * e₁ = r * e₁ := by
      have : 2 + (r - 2) = r := by omega
      calc e₁ + e₁ + (r - 2) * e₁ = (2 + (r - 2)) * e₁ := by ring
        _ = r * e₁ := by rw [this]
    omega
  have ha₁_eq : a₁ = r - 1 := by
    by_contra hne
    have hge : r ≤ a₁ := by omega
    have : r * e₁ ≤ e₁ * a₁ := by rw [Nat.mul_comm]; exact zz24 e₁ hge
    omega
  subst ha₁_eq
  have h2rr_ge : 2 * r ≤ 2 * r * r := by nlinarith only [hr]
  have hrZ : (4 : ℤ) ≤ r := by exact_mod_cast hr
  have hnZ : 2 * (r : ℤ) ^ 2 - 2 * (r : ℤ) + 2 ≤ (n : ℤ) := by
    have h := hn_big
    zify [h2rr_ge] at h
    nlinarith only [h]
  have he₁_capZ : (e₁ : ℤ) * ((r : ℤ) - 1) ≤ (n : ℤ) - r := by
    have h := he₁_cap; zify [show 1 ≤ r by omega, hrn] at h; exact h
  have he₂_capZ : (e₂ : ℤ) * ((r : ℤ) - 1) ≤ (n : ℤ) - r := by
    have h := he₂_cap; zify [show 1 ≤ r by omega, hrn] at h; exact h
  have hsumZ : (n : ℤ) ≤ (e₁ : ℤ) + e₂ + ((r : ℤ) - 2) * e₃ := by
    have h := hsum; zify [show 2 ≤ r by omega] at h; exact h
  have he₃₂Z : (e₃ : ℤ) ≤ e₂ := by exact_mod_cast he₃₂
  have he₃_low : 2 * r - 2 ≤ e₃ := by
    have hstep : ((r : ℤ) - 1) * ((r : ℤ) - 2) * (e₃ : ℤ) ≥
        ((r : ℤ) - 3) * (n : ℤ) + 2 * (r : ℤ) := by
      nlinarith only [hsumZ, he₁_capZ, he₂_capZ, hrZ]
    have hbase : ((r : ℤ) - 3) * (n : ℤ) + 2 * (r : ℤ) ≥
        ((r : ℤ) - 1) * ((r : ℤ) - 2) * (2 * (r : ℤ) - 2) - 2 := by
      nlinarith only [hnZ, hrZ]
    have hden : (6 : ℤ) ≤ ((r : ℤ) - 1) * ((r : ℤ) - 2) := by nlinarith only [hrZ]
    by_contra hlt
    have hle : (e₃ : ℤ) ≤ 2 * (r : ℤ) - 3 := by omega
    nlinarith only [hstep, hbase, hden, hle]
  have hf := hfwd (by omega)
  have hfZ : ((e₂ : ℤ) - ((r : ℤ) - 1)) * ((e₃ : ℤ) - ((r : ℤ) - 1)) +
      ((r : ℤ) - 1) ^ 2 ≤ (n : ℤ) - r := by
    zify [show r - 1 ≤ e₂ by omega, show r - 1 ≤ e₃ by omega, show 1 ≤ r by omega, hrn] at hf
    have hsq : ((r : ℤ) - 1) * ((r : ℤ) - 1) = ((r : ℤ) - 1) ^ 2 := by ring
    linarith [hf, hsq]
  by_cases hA : 2 * r ≤ e₃
  · exact arith_r4_caseA n r e₁ e₂ e₃ hrZ hnZ he₁_capZ hsumZ he₃₂Z hfZ hA
  · by_cases hB : e₃ = 2 * r - 1
    · exact arith_r4_caseB n r e₁ e₂ e₃ hr hrn hrZ he₃₂ he₁_capZ hsumZ hfZ hbwd_ex hB
    · exact arith_r4_caseC n r e₁ e₂ e₃ hr hrn hrZ hnZ he₂₁ he₃₂ he₁_cap he₂_cap hsum
        he₁_capZ he₂_capZ hsumZ hbwd_ex (by omega)

theorem critical_no_tri_upper_bound {n r : ℕ} (K : Finset (Finset (Fin n)))
    (hr : 3 ≤ r) (hgap : r * r + r - 1 ≤ n)
    (hwit : ∃ T ∈ K, T.card = r)
    (hsize : ∀ A ∈ K, r ≤ A.card)
    (hlin : ∀ A ∈ K, ∀ B ∈ K, A ≠ B → (A ∩ B).card ≤ 1)
    (hdeg : ∀ T ∈ K, n ≤ ((K.erase T).filter fun A => (T ∩ A).Nonempty).card)
    (htri : ¬ ∃ S ⊆ K, S.card = 3 ∧ ∀ A ∈ S, ∀ B ∈ S, A ≠ B → Disjoint A B) :
    (r = 3 ∧ (n = 11 ∨ n = 12 ∨ n = 13 ∨ n = 15)) ∨ (4 ≤ r ∧ n ≤ 2 * r * r - 2 * r + 1) := by
  obtain ⟨T, hT, hTcard⟩ := hwit
  have hr_le_n : r ≤ n := by
    calc r = T.card := hTcard.symm
      _ ≤ (zz14 : Finset (Fin n)).card := Finset.card_le_univ T
      _ = n := by simp
  let Hit := (K.erase T).filter (fun A => (T ∩ A).Nonempty)
  have hHit_ge : n ≤ Hit.card := hdeg T hT
  have hHit_sub : Hit ⊆ T.biUnion (Star K T) := by
    intro A hA
    obtain ⟨hAe, p, hp⟩ := zz0.mp hA
    obtain ⟨hpT, hpA⟩ := zz3.mp hp
    exact Finset.mem_biUnion.mpr ⟨p, hpT, zz0.mpr ⟨hAe, hpA⟩⟩
  have hsum_ge : n ≤ ∑ p ∈ T, (Star K T p).card :=
    hHit_ge.trans ((zz5 hHit_sub).trans Finset.card_biUnion_le)
  have hTne : T.Nonempty := Finset.card_pos.mp (by omega)
  obtain ⟨p₁, hp₁T, hp₁max⟩ := zz22 T (fun p => (Star K T p).card) hTne
  have hT₁_card : (T.erase p₁).card = r - 1 := by rw [zz7 hp₁T, hTcard]
  have hT₁ne : (T.erase p₁).Nonempty := Finset.card_pos.mp (by omega)
  obtain ⟨p₂, hp₂T₁, hp₂max⟩ := zz22 (T.erase p₁) (fun p => (Star K T p).card) hT₁ne
  obtain ⟨hp₂₁, hp₂T⟩ := zz4.mp hp₂T₁
  have hT₂_card : ((T.erase p₁).erase p₂).card = r - 2 := by
    rw [zz7 hp₂T₁, hT₁_card]; omega
  have hT₂ne : ((T.erase p₁).erase p₂).Nonempty := Finset.card_pos.mp (by omega)
  obtain ⟨p₃, hp₃T₂, hp₃max⟩ :=
    zz22 ((T.erase p₁).erase p₂) (fun p => (Star K T p).card) hT₂ne
  obtain ⟨hp₃₂, hp₃T₁⟩ := zz4.mp hp₃T₂
  obtain ⟨hp₃₁, hp₃T⟩ := zz4.mp hp₃T₁
  have he₂₁ : (Star K T p₂).card ≤ (Star K T p₁).card := hp₁max p₂ hp₂T
  have he₃₂ : (Star K T p₃).card ≤ (Star K T p₂).card := hp₂max p₃ hp₃T₁
  have hsum_top3 : n ≤ (Star K T p₁).card + (Star K T p₂).card + (r - 2) * (Star K T p₃).card := by
    have hs₁ : ∑ p ∈ T, (Star K T p).card =
        (Star K T p₁).card + ∑ p ∈ T.erase p₁, (Star K T p).card :=
      (zz15 T (fun p => (Star K T p).card) hp₁T).symm
    have hs₂ : ∑ p ∈ T.erase p₁, (Star K T p).card =
        (Star K T p₂).card + ∑ p ∈ (T.erase p₁).erase p₂, (Star K T p).card :=
      (zz15 (T.erase p₁) (fun p => (Star K T p).card) hp₂T₁).symm
    have hs₃ : ∑ p ∈ (T.erase p₁).erase p₂, (Star K T p).card ≤ (r - 2) * (Star K T p₃).card := by
      calc ∑ p ∈ (T.erase p₁).erase p₂, (Star K T p).card
          ≤ ∑ _p ∈ (T.erase p₁).erase p₂, (Star K T p₃).card :=
            zz8 fun p hp => hp₃max p hp
        _ = (r - 2) * (Star K T p₃).card := by simp [hT₂_card]
    omega
  have he₁_cap : (Star K T p₁).card * (r - 1) ≤ n - r := star_card_mul_le hT hTcard hsize hlin hp₁T
  have he₂_cap : (Star K T p₂).card * (r - 1) ≤ n - r := star_card_mul_le hT hTcard hsize hlin hp₂T
  have he₁_pos : (Star K T p₁).Nonempty := by
    apply Finset.card_pos.mp
    by_contra h0
    have hz1 : (Star K T p₁).card = 0 := by omega
    have hz2 : (Star K T p₂).card = 0 := by omega
    have hz3 : (Star K T p₃).card = 0 := by omega
    rw [hz1, hz2, hz3] at hsum_top3
    simp at hsum_top3
    omega
  obtain ⟨a₁, ha₁_ge, ha₁_bud, hfwd⟩ :=
    greedy_three_star_bound (by omega : 2 ≤ r) hT hTcard hsize hlin htri
      hp₁T hp₂T hp₃T hp₂₁.symm hp₃₁.symm hp₃₂.symm he₁_pos
  have hbwd_ex : 0 < (Star K T p₃).card →
      ∃ a₃ : ℕ, r - 1 ≤ a₃ ∧ (Star K T p₃).card * a₃ ≤ n - r ∧
        (a₃ < (Star K T p₂).card →
          ((Star K T p₂).card - a₃) * ((Star K T p₁).card - a₃) + a₃ * (r - 1) ≤ n - r) :=
    fun hpos => greedy_three_star_bound (by omega : 2 ≤ r) hT hTcard hsize hlin htri
      hp₃T hp₂T hp₁T hp₃₂ hp₃₁ hp₂₁ (Finset.card_pos.mp hpos)
  by_cases hr3 : r = 3
  · left
    subst hr3
    have hgap11 : 11 ≤ n := by omega
    have he₃_pos : 0 < (Star K T p₃).card := by omega
    obtain ⟨a₃, ha₃_ge, ha₃_bud, hbwd⟩ := hbwd_ex he₃_pos
    exact ⟨rfl, arith_r3 n (Star K T p₁).card (Star K T p₂).card (Star K T p₃).card a₁ a₃
      hgap11 he₂₁ he₃₂ (by simpa using hsum_top3) he₁_cap he₂_cap
      ha₁_ge ha₁_bud hfwd ha₃_ge ha₃_bud hbwd⟩
  · right
    refine ⟨by omega, ?_⟩
    by_contra hbig
    push Not at hbig
    exact arith_r4 n r (Star K T p₁).card (Star K T p₂).card (Star K T p₃).card a₁
      (by omega) hr_le_n (by omega) he₂₁ he₃₂ hsum_top3 he₁_cap he₂_cap
      ha₁_ge ha₁_bud hfwd hbwd_ex

end E19ThreeStarCutoff

namespace E19Part3

open Finset
open scoped Classical

private lemma pairwise_inter_degree_le {n : ℕ} (M : Finset (Finset (Fin n)))
    (W : Finset (Fin n)) (hW : W.card = 12)
    (hsubW : ∀ A ∈ M, A ⊆ W)
    (hsize : ∀ A ∈ M, 3 ≤ A.card)
    (hlin : ∀ A ∈ M, ∀ B ∈ M, A ≠ B → (A ∩ B).card ≤ 1)
    (x : Fin n) (hxW : x ∈ W) :
    (M.filter (fun A => x ∈ A)).card ≤ 5 := by
  let Sx := M.filter (fun A => x ∈ A)
  have hpw : (Sx : Set (Finset (Fin n))).PairwiseDisjoint (fun A => A.erase x) := by
    intro A hA B hB hAB
    obtain ⟨hAM, hxA⟩ := zz0.mp hA
    obtain ⟨hBM, hxB⟩ := zz0.mp hB
    change Disjoint (A.erase x) (B.erase x)
    rw [zz17]
    intro y hyA hyB
    obtain ⟨hyx, hyA'⟩ := zz4.mp hyA
    obtain ⟨_, hyB'⟩ := zz4.mp hyB
    have h2 : ({x, y} : Finset (Fin n)) ⊆ A ∩ B := by
      intro z hz
      simp only [zz9, zz6] at hz
      rcases hz with rfl | rfl
      · exact zz3.mpr ⟨hxA, hxB⟩
      · exact zz3.mpr ⟨hyA', hyB'⟩
    have hc := zz5 h2
    rw [zz13 (Ne.symm hyx)] at hc
    have := hlin A hAM B hBM hAB
    omega
  have hsub : Sx.biUnion (fun A => A.erase x) ⊆ W.erase x := by
    intro y hy
    obtain ⟨A, hA, hyA⟩ := Finset.mem_biUnion.mp hy
    obtain ⟨hyx, hyA'⟩ := zz4.mp hyA
    exact zz4.mpr ⟨hyx, hsubW A (zz0.mp hA).1 hyA'⟩
  have hbud : 2 * Sx.card ≤ 11 := by
    calc 2 * Sx.card = ∑ _A ∈ Sx, 2 := by simp [mul_comm]
      _ ≤ ∑ A ∈ Sx, (A.erase x).card := by
          refine zz8 fun A hA => ?_
          obtain ⟨hAM, hxA⟩ := zz0.mp hA
          rw [zz7 hxA]
          have := hsize A hAM
          omega
      _ = (Sx.biUnion (fun A => A.erase x)).card := (zz21 hpw).symm
      _ ≤ (W.erase x).card := zz5 hsub
      _ = 11 := by rw [zz7 hxW, hW]
  dsimp [Sx] at hbud
  omega

lemma ordered_pairs_le {n : ℕ} (M : Finset (Finset (Fin n)))
    (W : Finset (Fin n)) (hsubW : ∀ A ∈ M, A ⊆ W)
    (hlin : ∀ A ∈ M, ∀ B ∈ M, A ≠ B → (A ∩ B).card ≤ 1) :
    ∑ A ∈ M, A.card * (A.card - 1) ≤ W.card * (W.card - 1) := by
  let offDiagW : Finset (Fin n × Fin n) := (W ×ˢ W).filter (fun p => p.1 ≠ p.2)
  let pairsOf (A : Finset (Fin n)) : Finset (Fin n × Fin n) :=
    (A ×ˢ A).filter (fun p => p.1 ≠ p.2)
  have hcard_off : ∀ S : Finset (Fin n), ((S ×ˢ S).filter (fun p => p.1 ≠ p.2)).card =
      S.card * (S.card - 1) := by
    intro S
    have hdiag : ((S ×ˢ S).filter (fun p => p.1 = p.2)).card = S.card := by
      refine Finset.card_bij (fun p _ => p.1) ?_ ?_ ?_
      · intro p hp
        exact (Finset.mem_product.mp (zz0.mp hp).1).1
      · intro p₁ hp₁ p₂ hp₂ hEq
        have he1 : p₁.1 = p₁.2 := (zz0.mp hp₁).2
        have he2 : p₂.1 = p₂.2 := (zz0.mp hp₂).2
        exact Prod.ext hEq (by rw [← he1, ← he2, hEq])
      · intro x hx
        refine ⟨(x, x), zz0.mpr ⟨Finset.mem_product.mpr ⟨hx, hx⟩, rfl⟩, rfl⟩
    have hsplit := Finset.card_filter_add_card_filter_not (s := S ×ˢ S) (p := fun p : Fin n × Fin n => p.1 = p.2)
    have hprod : (S ×ˢ S).card = S.card * S.card := Finset.card_product S S
    have hsub1 : S.card * S.card = S.card * (S.card - 1) + S.card := by
      cases hc : S.card with
      | zero => simp
      | succ k => simp [Nat.mul_succ, Nat.add_comm]
    have heq_f : (S ×ˢ S).filter (fun p : Fin n × Fin n => ¬ p.1 = p.2) =
        (S ×ˢ S).filter (fun p : Fin n × Fin n => p.1 ≠ p.2) := rfl
    rw [heq_f, hdiag, hprod] at hsplit
    omega
  have hpw : (M : Set (Finset (Fin n))).PairwiseDisjoint pairsOf := by
    intro A hA B hB hAB
    change Disjoint (pairsOf A) (pairsOf B)
    rw [zz17]
    intro p hpA hpB
    obtain ⟨hpAA, hne⟩ := zz0.mp hpA
    obtain ⟨hpBB, _⟩ := zz0.mp hpB
    obtain ⟨hp1A, hp2A⟩ := Finset.mem_product.mp hpAA
    obtain ⟨hp1B, hp2B⟩ := Finset.mem_product.mp hpBB
    have h2 : ({p.1, p.2} : Finset (Fin n)) ⊆ A ∩ B := by
      intro z hz
      simp only [zz9, zz6] at hz
      rcases hz with rfl | rfl
      · exact zz3.mpr ⟨hp1A, hp1B⟩
      · exact zz3.mpr ⟨hp2A, hp2B⟩
    have hc := zz5 h2
    rw [zz13 hne] at hc
    have := hlin A hA B hB hAB
    omega
  have hsub : M.biUnion pairsOf ⊆ offDiagW := by
    intro p hp
    obtain ⟨A, hA, hpA⟩ := Finset.mem_biUnion.mp hp
    obtain ⟨hpAA, hne⟩ := zz0.mp hpA
    obtain ⟨hp1, hp2⟩ := Finset.mem_product.mp hpAA
    exact zz0.mpr ⟨Finset.mem_product.mpr ⟨hsubW A hA hp1, hsubW A hA hp2⟩, hne⟩
  calc ∑ A ∈ M, A.card * (A.card - 1)
      = ∑ A ∈ M, (pairsOf A).card := by
        refine zz12 rfl fun A _ => (hcard_off A).symm
    _ = (M.biUnion pairsOf).card := (zz21 hpw).symm
    _ ≤ offDiagW.card := zz5 hsub
    _ = W.card * (W.card - 1) := hcard_off W

private lemma pairwise_inter_prod_bound {n : ℕ} (M : Finset (Finset (Fin n)))
    (W : Finset (Fin n)) (hsubW : ∀ A ∈ M, A ⊆ W)
    (hlin : ∀ A ∈ M, ∀ B ∈ M, A ≠ B → (A ∩ B).card ≤ 1)
    (hinter : ∀ A ∈ M, ∀ B ∈ M, A ≠ B → (A ∩ B).Nonempty)
    {A : Finset (Fin n)} (hAM : A ∈ M) {u v : Fin n} (huA : u ∈ A) (hvA : v ∈ A) (huv : u ≠ v)
    (F : Finset (Fin n))
    (hFsub : F ⊆ W \ A)
    (hFavoid : ∀ B ∈ M.erase A, ∀ C ∈ M.erase A, u ∈ B → v ∈ C → ∀ w ∈ B ∩ C, w ∉ F) :
    ((M.erase A).filter (fun B => u ∈ B)).card * ((M.erase A).filter (fun C => v ∈ C)).card ≤
      (W \ A).card - F.card := by
  let Su := (M.erase A).filter (fun B => u ∈ B)
  let Sv := (M.erase A).filter (fun C => v ∈ C)
  let Target := (W \ A) \ F
  have hmem_pair : ∀ p ∈ Su ×ˢ Sv, ∃ w ∈ Target, w ∈ p.1 ∩ p.2 := by
    intro p hp
    obtain ⟨hp1, hp2⟩ := Finset.mem_product.mp hp
    obtain ⟨hp1e, hu1⟩ := zz0.mp hp1
    obtain ⟨hp2e, hv2⟩ := zz0.mp hp2
    obtain ⟨h1A, h1M⟩ := zz4.mp hp1e
    obtain ⟨h2A, h2M⟩ := zz4.mp hp2e
    have h12 : p.1 ≠ p.2 := by
      intro hEq
      have h2 : ({u, v} : Finset (Fin n)) ⊆ A ∩ p.1 := by
        intro z hz
        simp only [zz9, zz6] at hz
        rcases hz with rfl | rfl
        · exact zz3.mpr ⟨huA, hu1⟩
        · exact zz3.mpr ⟨hvA, hEq ▸ hv2⟩
      have hc := zz5 h2
      rw [zz13 huv] at hc
      have := hlin A hAM p.1 h1M h1A.symm
      omega
    obtain ⟨w, hw⟩ := hinter p.1 h1M p.2 h2M h12
    obtain ⟨hw1, hw2⟩ := zz3.mp hw
    have hwW : w ∈ W := hsubW p.1 h1M hw1
    have hwnA : w ∉ A := by
      intro hwA
      by_cases hwu : w = u
      · subst w
        have h2 : ({u, v} : Finset (Fin n)) ⊆ A ∩ p.2 := by
          intro z hz
          simp only [zz9, zz6] at hz
          rcases hz with rfl | rfl
          · exact zz3.mpr ⟨huA, hw2⟩
          · exact zz3.mpr ⟨hvA, hv2⟩
        have hc := zz5 h2
        rw [zz13 huv] at hc
        have := hlin A hAM p.2 h2M h2A.symm
        omega
      · have h2 : ({u, w} : Finset (Fin n)) ⊆ A ∩ p.1 := by
          intro z hz
          simp only [zz9, zz6] at hz
          rcases hz with rfl | rfl
          · exact zz3.mpr ⟨huA, hu1⟩
          · exact zz3.mpr ⟨hwA, hw1⟩
        have hc := zz5 h2
        rw [zz13 (Ne.symm hwu)] at hc
        have := hlin A hAM p.1 h1M h1A.symm
        omega
    have hwnF : w ∉ F := hFavoid p.1 hp1e p.2 hp2e hu1 hv2 w hw
    exact ⟨w, zz16.mpr ⟨zz16.mpr ⟨hwW, hwnA⟩, hwnF⟩, hw⟩
  choose f hfT hfI using hmem_pair
  have hcard : (Su ×ˢ Sv).card ≤ Target.card := by
    refine Finset.card_le_card_of_injOn
      (fun p => if hp : p ∈ Su ×ˢ Sv then f p hp else u) ?_ ?_
    · intro p hp
      have hp' : p ∈ Su ×ˢ Sv := Finset.mem_coe.mp hp
      simp only [dif_pos hp']
      exact Finset.mem_coe.mpr (hfT p hp')
    · intro p₁ hp₁ p₂ hp₂ hEq
      have hp₁' : p₁ ∈ Su ×ˢ Sv := Finset.mem_coe.mp hp₁
      have hp₂' : p₂ ∈ Su ×ˢ Sv := Finset.mem_coe.mp hp₂
      simp only [dif_pos hp₁', dif_pos hp₂'] at hEq
      set w := f p₁ hp₁'
      have hwT : w ∈ Target := hfT p₁ hp₁'
      have hwnA : w ∉ A := (zz16.mp (zz16.mp hwT).1).2
      have hwu : w ≠ u := fun h => hwnA (h ▸ huA)
      have hwv : w ≠ v := fun h => hwnA (h ▸ hvA)
      obtain ⟨hp1a, hp1b⟩ := Finset.mem_product.mp hp₁'
      obtain ⟨hp2a, hp2b⟩ := Finset.mem_product.mp hp₂'
      obtain ⟨h1aM, hu1a⟩ := zz0.mp hp1a
      obtain ⟨h1bM, hv1b⟩ := zz0.mp hp1b
      obtain ⟨h2aM, hu2a⟩ := zz0.mp hp2a
      obtain ⟨h2bM, hv2b⟩ := zz0.mp hp2b
      obtain ⟨hw1a, hw1b⟩ := zz3.mp (hfI p₁ hp₁')
      have hw2_inter : w ∈ p₂.1 ∩ p₂.2 := hEq ▸ hfI p₂ hp₂'
      obtain ⟨hw2a, hw2b⟩ := zz3.mp hw2_inter
      have heq1 : p₁.1 = p₂.1 := by
        by_contra hne
        have h2 : ({u, w} : Finset (Fin n)) ⊆ p₁.1 ∩ p₂.1 := by
          intro z hz
          simp only [zz9, zz6] at hz
          rcases hz with rfl | rfl
          · exact zz3.mpr ⟨hu1a, hu2a⟩
          · exact zz3.mpr ⟨hw1a, hw2a⟩
        have hc := zz5 h2
        rw [zz13 (Ne.symm hwu)] at hc
        have := hlin p₁.1 (zz1 h1aM) p₂.1 (zz1 h2aM) hne
        omega
      have heq2 : p₁.2 = p₂.2 := by
        by_contra hne
        have h2 : ({v, w} : Finset (Fin n)) ⊆ p₁.2 ∩ p₂.2 := by
          intro z hz
          simp only [zz9, zz6] at hz
          rcases hz with rfl | rfl
          · exact zz3.mpr ⟨hv1b, hv2b⟩
          · exact zz3.mpr ⟨hw1b, hw2b⟩
        have hc := zz5 h2
        rw [zz13 (Ne.symm hwv)] at hc
        have := hlin p₁.2 (zz1 h1bM) p₂.2 (zz1 h2bM) hne
        omega
      exact Prod.ext heq1 heq2
  rw [Finset.card_product] at hcard
  rwa [zz18 hFsub] at hcard

private lemma pairwise_inter_sum_eq {n : ℕ} (M : Finset (Finset (Fin n)))
    (hlin : ∀ A ∈ M, ∀ B ∈ M, A ≠ B → (A ∩ B).card ≤ 1)
    (hinter : ∀ A ∈ M, ∀ B ∈ M, A ≠ B → (A ∩ B).Nonempty)
    {A : Finset (Fin n)} (hAM : A ∈ M) :
    M.card = 1 + ∑ u ∈ A, ((M.erase A).filter (fun B => u ∈ B)).card := by
  have hpw : (A : Set (Fin n)).PairwiseDisjoint
      (fun u => (M.erase A).filter (fun B => u ∈ B)) := by
    intro u hu v hv huv
    change Disjoint _ _
    rw [zz17]
    intro B hBu hBv
    obtain ⟨hBe, huB⟩ := zz0.mp hBu
    obtain ⟨_, hvB⟩ := zz0.mp hBv
    obtain ⟨hBA, hBM⟩ := zz4.mp hBe
    have h2 : ({u, v} : Finset (Fin n)) ⊆ A ∩ B := by
      intro z hz
      simp only [zz9, zz6] at hz
      rcases hz with rfl | rfl
      · exact zz3.mpr ⟨hu, huB⟩
      · exact zz3.mpr ⟨hv, hvB⟩
    have hc := zz5 h2
    rw [zz13 huv] at hc
    have := hlin A hAM B hBM hBA.symm
    omega
  have hunion : A.biUnion (fun u => (M.erase A).filter (fun B => u ∈ B)) = M.erase A := by
    ext B
    simp only [Finset.mem_biUnion, zz0]
    constructor
    · rintro ⟨_, _, hBe, _⟩; exact hBe
    · intro hBe
      obtain ⟨hBA, hBM⟩ := zz4.mp hBe
      obtain ⟨u, hu⟩ := hinter A hAM B hBM hBA.symm
      obtain ⟨huA, huB⟩ := zz3.mp hu
      exact ⟨u, huA, hBe, huB⟩
  have heq : (M.erase A).card = ∑ u ∈ A, ((M.erase A).filter (fun B => u ∈ B)).card := by
    calc (M.erase A).card
        = (A.biUnion (fun u => (M.erase A).filter (fun B => u ∈ B))).card :=
          congrArg Finset.card hunion.symm
      _ = ∑ u ∈ A, ((M.erase A).filter (fun B => u ∈ B)).card := zz21 hpw
  have hadd := Finset.card_erase_add_one hAM
  omega

theorem pairwise_inter_12_le_11 {n : ℕ} (M : Finset (Finset (Fin n)))
    (W : Finset (Fin n)) (hW : W.card = 12)
    (hsubW : ∀ A ∈ M, A ⊆ W)
    (hsize : ∀ A ∈ M, 3 ≤ A.card)
    (hlin : ∀ A ∈ M, ∀ B ∈ M, A ≠ B → (A ∩ B).card ≤ 1)
    (hinter : ∀ A ∈ M, ∀ B ∈ M, A ≠ B → (A ∩ B).Nonempty) :
    M.card ≤ 11 := by
  by_cases hall5 : ∀ A ∈ M, 5 ≤ A.card
  · have hp := ordered_pairs_le M W hsubW hlin
    rw [hW] at hp
    have hlo : 20 * M.card ≤ ∑ A ∈ M, A.card * (A.card - 1) := by
      calc 20 * M.card = ∑ _A ∈ M, 20 := by simp [mul_comm]
        _ ≤ ∑ A ∈ M, A.card * (A.card - 1) := by
            refine zz8 fun A hA => ?_
            have h5 := hall5 A hA
            exact Nat.mul_le_mul h5 (by omega : 4 ≤ A.card - 1)
    omega
  · push Not at hall5
    obtain ⟨A, hAM, hAlt5⟩ := hall5
    have hAge3 := hsize A hAM
    have hAne : A.Nonempty := Finset.card_pos.mp (by omega)
    let deg (u : Fin n) := ((M.erase A).filter (fun B => u ∈ B)).card
    obtain ⟨u₁, hu₁A, hu₁max⟩ := zz22 A deg hAne
    have hA₁ne : (A.erase u₁).Nonempty := Finset.card_pos.mp (by rw [zz7 hu₁A]; omega)
    obtain ⟨u₂, hu₂A₁, hu₂max⟩ := zz22 (A.erase u₁) deg hA₁ne
    obtain ⟨hu₂₁, hu₂A⟩ := zz4.mp hu₂A₁
    have hx₁_le : deg u₁ ≤ 4 := by
      have htot := pairwise_inter_degree_le M W hW hsubW hsize hlin u₁ (hsubW A hAM hu₁A)
      have hsub : insert A ((M.erase A).filter (fun B => u₁ ∈ B)) ⊆ M.filter (fun B => u₁ ∈ B) := by
        intro B hB
        rcases zz9.mp hB with rfl | hB
        · exact zz0.mpr ⟨hAM, hu₁A⟩
        · obtain ⟨hBe, huB⟩ := zz0.mp hB
          exact zz0.mpr ⟨zz1 hBe, huB⟩
      have hnot : A ∉ (M.erase A).filter (fun B => u₁ ∈ B) := by simp
      have hc := zz5 hsub
      rw [Finset.card_insert_of_notMem hnot] at hc
      dsimp [deg]
      omega
    have hx₂_le_x₁ : deg u₂ ≤ deg u₁ := hu₁max u₂ hu₂A
    have hprod : deg u₁ * deg u₂ ≤ 12 - A.card := by
      have h1 := pairwise_inter_prod_bound M W hsubW hlin hinter hAM hu₁A hu₂A hu₂₁.symm ∅
        (Finset.empty_subset _) (fun _ _ _ _ _ _ _ _ hw => by simp at hw)
      have hWA : (W \ A).card = 12 - A.card := by
        rw [zz18 (hsubW A hAM), hW]
      simpa [deg, hWA] using h1
    have hsum : M.card ≤ 1 + deg u₁ + (A.card - 1) * deg u₂ := by
      rw [pairwise_inter_sum_eq M hlin hinter hAM]
      have hsplit : ∑ u ∈ A, deg u = deg u₁ + ∑ u ∈ A.erase u₁, deg u :=
        (zz15 A deg hu₁A).symm
      have hrest : ∑ u ∈ A.erase u₁, deg u ≤ (A.card - 1) * deg u₂ := by
        calc ∑ u ∈ A.erase u₁, deg u ≤ ∑ _u ∈ A.erase u₁, deg u₂ :=
              zz8 fun u hu => hu₂max u hu
          _ = (A.card - 1) * deg u₂ := by rw [Finset.sum_const, zz7 hu₁A, smul_eq_mul]
      dsimp [deg] at hsplit hrest ⊢
      omega
    set x₁ := deg u₁
    set x₂ := deg u₂
    have hA_cases : A.card = 3 ∨ A.card = 4 := by omega
    rcases hA_cases with hA3 | hA4
    · rw [hA3] at hprod hsum
      interval_cases x₁ <;> omega
    · rw [hA4] at hprod hsum
      interval_cases x₁ <;> omega

theorem pairwise_inter_12_avoid_pairs_le_10 {n : ℕ} (M : Finset (Finset (Fin n)))
    (W : Finset (Fin n)) (hW : W.card = 12)
    (hsubW : ∀ A ∈ M, A ⊆ W)
    (hsize : ∀ A ∈ M, 3 ≤ A.card)
    (hlin : ∀ A ∈ M, ∀ B ∈ M, A ≠ B → (A ∩ B).card ≤ 1)
    (hinter : ∀ A ∈ M, ∀ B ∈ M, A ≠ B → (A ∩ B).Nonempty)
    (partner : Fin n → Fin n)
    (hpart_mem : ∀ x ∈ W, partner x ∈ W)
    (hpart_invol : ∀ x ∈ W, partner (partner x) = x)
    (havoid : ∀ A ∈ M, ∀ x ∈ A, partner x ∉ A) :
    M.card ≤ 10 := by
  by_cases hall5 : ∀ A ∈ M, 5 ≤ A.card
  · have hp := ordered_pairs_le M W hsubW hlin
    rw [hW] at hp
    have hlo : 20 * M.card ≤ ∑ A ∈ M, A.card * (A.card - 1) := by
      calc 20 * M.card = ∑ _A ∈ M, 20 := by simp [mul_comm]
        _ ≤ ∑ A ∈ M, A.card * (A.card - 1) := by
            refine zz8 fun A hA => ?_
            have h5 := hall5 A hA
            exact Nat.mul_le_mul h5 (by omega : 4 ≤ A.card - 1)
    omega
  · push Not at hall5
    obtain ⟨A, hAM, hAlt5⟩ := hall5
    have hAge3 := hsize A hAM
    have hAne : A.Nonempty := Finset.card_pos.mp (by omega)
    let deg (u : Fin n) := ((M.erase A).filter (fun B => u ∈ B)).card
    obtain ⟨u₁, hu₁A, hu₁max⟩ := zz22 A deg hAne
    have hA₁ne : (A.erase u₁).Nonempty := Finset.card_pos.mp (by rw [zz7 hu₁A]; omega)
    obtain ⟨u₂, hu₂A₁, hu₂max⟩ := zz22 (A.erase u₁) deg hA₁ne
    obtain ⟨hu₂₁, hu₂A⟩ := zz4.mp hu₂A₁
    have hx₁_le : deg u₁ ≤ 4 := by
      have htot := pairwise_inter_degree_le M W hW hsubW hsize hlin u₁ (hsubW A hAM hu₁A)
      have hsub : insert A ((M.erase A).filter (fun B => u₁ ∈ B)) ⊆ M.filter (fun B => u₁ ∈ B) := by
        intro B hB
        rcases zz9.mp hB with rfl | hB
        · exact zz0.mpr ⟨hAM, hu₁A⟩
        · obtain ⟨hBe, huB⟩ := zz0.mp hB
          exact zz0.mpr ⟨zz1 hBe, huB⟩
      have hnot : A ∉ (M.erase A).filter (fun B => u₁ ∈ B) := by simp
      have hc := zz5 hsub
      rw [Finset.card_insert_of_notMem hnot] at hc
      dsimp [deg]
      omega
    have hx₂_le_x₁ : deg u₂ ≤ deg u₁ := hu₁max u₂ hu₂A
    let F : Finset (Fin n) := {partner u₁, partner u₂}
    have hp12 : partner u₁ ≠ partner u₂ := by
      intro hEq
      have hu1W := hsubW A hAM hu₁A
      have hu2W := hsubW A hAM hu₂A
      have h1 := hpart_invol u₁ hu1W
      have h2 := hpart_invol u₂ hu2W
      rw [hEq] at h1
      exact hu₂₁.symm (h1.symm.trans h2)
    have hFcard : F.card = 2 := zz13 hp12
    have hFsub : F ⊆ W \ A := by
      intro z hz
      simp only [F, zz9, zz6] at hz
      rcases hz with rfl | rfl
      · exact zz16.mpr ⟨hpart_mem u₁ (hsubW A hAM hu₁A), havoid A hAM u₁ hu₁A⟩
      · exact zz16.mpr ⟨hpart_mem u₂ (hsubW A hAM hu₂A), havoid A hAM u₂ hu₂A⟩
    have hFavoid : ∀ B ∈ M.erase A, ∀ C ∈ M.erase A, u₁ ∈ B → u₂ ∈ C → ∀ w ∈ B ∩ C, w ∉ F := by
      intro B hBe C hCe hu1B hu2C w hw hwF
      obtain ⟨hwB, hwC⟩ := zz3.mp hw
      simp only [F, zz9, zz6] at hwF
      rcases hwF with rfl | rfl
      · exact havoid B (zz1 hBe) u₁ hu1B hwB
      · exact havoid C (zz1 hCe) u₂ hu2C hwC
    have hprod : deg u₁ * deg u₂ ≤ 10 - A.card := by
      have h1 := pairwise_inter_prod_bound M W hsubW hlin hinter hAM hu₁A hu₂A hu₂₁.symm F hFsub hFavoid
      have hWA : (W \ A).card = 12 - A.card := by
        rw [zz18 (hsubW A hAM), hW]
      rw [hWA, hFcard] at h1
      dsimp [deg] at h1 ⊢
      omega
    have hsum : M.card ≤ 1 + deg u₁ + (A.card - 1) * deg u₂ := by
      rw [pairwise_inter_sum_eq M hlin hinter hAM]
      have hsplit : ∑ u ∈ A, deg u = deg u₁ + ∑ u ∈ A.erase u₁, deg u :=
        (zz15 A deg hu₁A).symm
      have hrest : ∑ u ∈ A.erase u₁, deg u ≤ (A.card - 1) * deg u₂ := by
        calc ∑ u ∈ A.erase u₁, deg u ≤ ∑ _u ∈ A.erase u₁, deg u₂ :=
              zz8 fun u hu => hu₂max u hu
          _ = (A.card - 1) * deg u₂ := by rw [Finset.sum_const, zz7 hu₁A, smul_eq_mul]
      dsimp [deg] at hsplit hrest ⊢
      omega
    set x₁ := deg u₁
    set x₂ := deg u₂
    have hA_cases : A.card = 3 ∨ A.card = 4 := by omega
    rcases hA_cases with hA3 | hA4
    · rw [hA3] at hprod hsum
      interval_cases x₁ <;> omega
    · rw [hA4] at hprod hsum
      interval_cases x₁ <;> omega

theorem steiner_boundary_no_universal {n r : ℕ} (K : Finset (Finset (Fin n)))
    (hr : 3 ≤ r) (hn : n = 2 * r * r - 2 * r + 1) (hK : K.card = 2 * n)
    (hsize : ∀ A ∈ K, r ≤ A.card)
    (hlin : ∀ A ∈ K, ∀ B ∈ K, A ≠ B → (A ∩ B).card ≤ 1)
    {A₀ : Finset (Fin n)} (hA₀ : A₀ ∈ K)
    (hmeet : ∀ B ∈ K.erase A₀, (A₀ ∩ B).Nonempty) : False := by
  have hpairs : ∑ A ∈ K, A.card * (A.card - 1) ≤ n * (n - 1) := by
    have h := ordered_pairs_le K zz14 (fun _ _ => zz19 _) hlin
    simpa [zz20, Fintype.card_fin] using h
  have hnr : n - 1 = 2 * r * (r - 1) := by
    have h1 : 2 * r ≤ 2 * r * r := by nlinarith only [hr]
    have h2 : 1 ≤ r := by omega
    have h3 : 1 ≤ n := by omega
    zify [h1, h2, h3] at hn ⊢
    nlinarith only [hn]
  have htot_eq : n * (n - 1) = K.card * (r * (r - 1)) := by
    rw [hK, hnr]
    ring
  have hterm_ge : ∀ A ∈ K, r * (r - 1) ≤ A.card * (A.card - 1) := by
    intro A hA
    have := hsize A hA
    exact Nat.mul_le_mul this (Nat.sub_le_sub_right this 1)
  have hA₀_eq : A₀.card * (A₀.card - 1) = r * (r - 1) := by
    have hsplit : ∑ A ∈ K, A.card * (A.card - 1) =
        A₀.card * (A₀.card - 1) + ∑ A ∈ K.erase A₀, A.card * (A.card - 1) :=
      (zz15 K (fun A => A.card * (A.card - 1)) hA₀).symm
    have hrest : (K.card - 1) * (r * (r - 1)) ≤ ∑ A ∈ K.erase A₀, A.card * (A.card - 1) := by
      calc (K.card - 1) * (r * (r - 1))
          = (K.erase A₀).card * (r * (r - 1)) := by rw [zz7 hA₀]
        _ = ∑ _A ∈ K.erase A₀, r * (r - 1) := by simp
        _ ≤ ∑ A ∈ K.erase A₀, A.card * (A.card - 1) :=
            zz8 fun A hA => hterm_ge A (zz1 hA)
    have hge := hterm_ge A₀ hA₀
    have hKpos : 1 ≤ K.card := Finset.card_pos.mpr ⟨A₀, hA₀⟩
    have hmul : K.card * (r * (r - 1)) = r * (r - 1) + (K.card - 1) * (r * (r - 1)) := by
      cases hc : K.card with
      | zero => omega
      | succ k => simp [Nat.succ_mul, Nat.add_comm]
    omega
  have hA₀_card : A₀.card = r := by
    have hge := hsize A₀ hA₀
    by_contra hne
    have hgt : r + 1 ≤ A₀.card := by omega
    have h1 : (r + 1) * r ≤ A₀.card * (A₀.card - 1) :=
      Nat.mul_le_mul hgt (by omega : r ≤ A₀.card - 1)
    have h2 : r * (r - 1) < (r + 1) * r := by
      have h3 : 1 ≤ r := by omega
      zify [h3]
      nlinarith only [hr]
    omega

  have hstar_le : ∀ v ∈ A₀, ((K.erase A₀).filter (fun B => v ∈ B)).card ≤ 2 * r - 1 := by
    intro v hvA₀
    let Sv := (K.erase A₀).filter (fun B => v ∈ B)
    have hpw : (Sv : Set (Finset (Fin n))).PairwiseDisjoint (fun B => B.erase v) := by
      intro B hB C hC hBC
      obtain ⟨hBe, hvB⟩ := zz0.mp hB
      obtain ⟨hCe, hvC⟩ := zz0.mp hC
      change Disjoint (B.erase v) (C.erase v)
      rw [zz17]
      intro y hyB hyC
      obtain ⟨hyv, hyB'⟩ := zz4.mp hyB
      obtain ⟨_, hyC'⟩ := zz4.mp hyC
      have h2 : ({v, y} : Finset (Fin n)) ⊆ B ∩ C := by
        intro z hz
        simp only [zz9, zz6] at hz
        rcases hz with rfl | rfl
        · exact zz3.mpr ⟨hvB, hvC⟩
        · exact zz3.mpr ⟨hyB', hyC'⟩
      have hc := zz5 h2
      rw [zz13 (Ne.symm hyv)] at hc
      have := hlin B (zz1 hBe) C (zz1 hCe) hBC
      omega
    have hsub : Sv.biUnion (fun B => B.erase v) ⊆ zz14 \ A₀ := by
      intro y hy
      obtain ⟨B, hB, hyB⟩ := Finset.mem_biUnion.mp hy
      obtain ⟨hBe, hvB⟩ := zz0.mp hB
      obtain ⟨hBA₀, hBK⟩ := zz4.mp hBe
      obtain ⟨hyv, hyB'⟩ := zz4.mp hyB
      refine zz16.mpr ⟨zz2 y, fun hyA₀ => ?_⟩
      have h2 : ({v, y} : Finset (Fin n)) ⊆ A₀ ∩ B := by
        intro z hz
        simp only [zz9, zz6] at hz
        rcases hz with rfl | rfl
        · exact zz3.mpr ⟨hvA₀, hvB⟩
        · exact zz3.mpr ⟨hyA₀, hyB'⟩
      have hc := zz5 h2
      rw [zz13 (Ne.symm hyv)] at hc
      have := hlin A₀ hA₀ B hBK hBA₀.symm
      omega
    have hbud : Sv.card * (r - 1) ≤ n - r := by
      calc Sv.card * (r - 1) = ∑ _B ∈ Sv, (r - 1) := by simp
        _ ≤ ∑ B ∈ Sv, (B.erase v).card := by
            refine zz8 fun B hB => ?_
            obtain ⟨hBe, hvB⟩ := zz0.mp hB
            rw [zz7 hvB]
            have := hsize B (zz1 hBe)
            omega
        _ = (Sv.biUnion (fun B => B.erase v)).card := (zz21 hpw).symm
        _ ≤ (zz14 \ A₀).card := zz5 hsub
        _ = n - r := by
            rw [zz18 (zz19 A₀), zz20,
              Fintype.card_fin, hA₀_card]
    have hnr2 : n - r = (2 * r - 1) * (r - 1) := by
      have h1 : 2 * r ≤ 2 * r * r := by nlinarith only [hr]
      have h2 : r ≤ n := by
        zify [h1] at hn
        have : (r : ℤ) ≤ 2 * (r : ℤ) * (r : ℤ) - 2 * (r : ℤ) + 1 := by nlinarith only [hr]
        omega
      zify [h1, h2, (show 1 ≤ 2 * r by omega), (show 1 ≤ r by omega)] at hn ⊢
      nlinarith only [hn]
    rw [hnr2] at hbud
    exact Nat.le_of_mul_le_mul_right hbud (by omega)
  have hcover : K.erase A₀ ⊆ A₀.biUnion (fun v => (K.erase A₀).filter (fun B => v ∈ B)) := by
    intro B hBe
    obtain ⟨v, hv⟩ := hmeet B hBe
    obtain ⟨hvA₀, hvB⟩ := zz3.mp hv
    exact Finset.mem_biUnion.mpr ⟨v, hvA₀, zz0.mpr ⟨hBe, hvB⟩⟩
  have hcard_le : 2 * n - 1 ≤ r * (2 * r - 1) := by
    calc 2 * n - 1 = (K.erase A₀).card := by rw [zz7 hA₀, hK]
      _ ≤ (A₀.biUnion (fun v => (K.erase A₀).filter (fun B => v ∈ B))).card :=
          zz5 hcover
      _ ≤ ∑ v ∈ A₀, ((K.erase A₀).filter (fun B => v ∈ B)).card := Finset.card_biUnion_le
      _ ≤ ∑ _v ∈ A₀, (2 * r - 1) := zz8 hstar_le
      _ = r * (2 * r - 1) := by rw [Finset.sum_const, hA₀_card, smul_eq_mul]
  have h1 : 2 * r ≤ 2 * r * r := by nlinarith
  zify [h1, (show 1 ≤ 2 * n by omega), (show 1 ≤ 2 * r by omega)] at hn hcard_le
  nlinarith

theorem n15_card_le_27 (K : Finset (Finset (Fin 15)))
    (hwit : ∃ T ∈ K, T.card = 3)
    (hsize : ∀ A ∈ K, 3 ≤ A.card)
    (hlin : ∀ A ∈ K, ∀ B ∈ K, A ≠ B → (A ∩ B).card ≤ 1)
    (htri : ¬ ∃ S ⊆ K, S.card = 3 ∧ ∀ A ∈ S, ∀ B ∈ S, A ≠ B → Disjoint A B)
    (hgreedy : ∀ {T : Finset (Fin 15)}, T ∈ K → T.card = 3 →
      ∀ {p₁ p₂ p₃ : Fin 15}, p₁ ∈ T → p₂ ∈ T → p₃ ∈ T → p₁ ≠ p₂ → p₁ ≠ p₃ → p₂ ≠ p₃ →
      ((K.erase T).filter (fun A => p₁ ∈ A)).Nonempty →
      ∃ a : ℕ, 2 ≤ a ∧ ((K.erase T).filter (fun A => p₁ ∈ A)).card * a ≤ 12 ∧
        (a < ((K.erase T).filter (fun A => p₂ ∈ A)).card →
          (((K.erase T).filter (fun A => p₂ ∈ A)).card - a) *
            (((K.erase T).filter (fun A => p₃ ∈ A)).card - a) + a * 2 ≤ 12)) :
    K.card ≤ 27 := by
  obtain ⟨T, hT, hTcard⟩ := hwit
  let Star (p : Fin 15) : Finset (Finset (Fin 15)) := (K.erase T).filter (fun A => p ∈ A)
  let Hit := (K.erase T).filter (fun A => (T ∩ A).Nonempty)
  let Disj := (K.erase T).filter (fun A => Disjoint T A)
  let W : Finset (Fin 15) := zz14 \ T
  have hW_card : W.card = 12 := by
    rw [zz18 (zz19 T), zz20, Fintype.card_fin, hTcard]
  have hpart : (K.erase T).card = Hit.card + Disj.card := by
    have hdisj_eq : Disj = (K.erase T).filter (fun A => ¬ (T ∩ A).Nonempty) := by
      ext A
      simp only [Disj, zz0, Finset.not_nonempty_iff_eq_empty,
        Finset.disjoint_iff_inter_eq_empty]
    rw [hdisj_eq]
    exact (Finset.card_filter_add_card_filter_not (s := K.erase T)
      (p := fun A => (T ∩ A).Nonempty)).symm
  have hKcard : K.card = 1 + Hit.card + Disj.card := by
    have := Finset.card_erase_add_one hT
    omega
  have hDisj_subW : ∀ A ∈ Disj, A ⊆ W := by
    intro A hA v hv
    have hd : Disjoint T A := (zz0.mp hA).2
    exact zz16.mpr ⟨zz2 v, fun hvT => zz17.mp hd hvT hv⟩
  have hDisj_size : ∀ A ∈ Disj, 3 ≤ A.card := fun A hA =>
    hsize A (zz1 (zz0.mp hA).1)
  have hDisj_lin : ∀ A ∈ Disj, ∀ B ∈ Disj, A ≠ B → (A ∩ B).card ≤ 1 := fun A hA B hB =>
    hlin A (zz1 (zz0.mp hA).1)
      B (zz1 (zz0.mp hB).1)
  have hDisj_inter : ∀ A ∈ Disj, ∀ B ∈ Disj, A ≠ B → (A ∩ B).Nonempty := by
    intro A hA B hB hAB
    by_contra hnot
    have hAB_disj : Disjoint A B :=
      Finset.disjoint_iff_inter_eq_empty.mpr (Finset.not_nonempty_iff_eq_empty.mp hnot)
    obtain ⟨hAe, hTA⟩ := zz0.mp hA
    obtain ⟨hBe, hTB⟩ := zz0.mp hB
    obtain ⟨hAT, hAK⟩ := zz4.mp hAe
    obtain ⟨hBT, hBK⟩ := zz4.mp hBe
    apply htri
    refine ⟨{T, A, B}, ?_, ?_, ?_⟩
    · intro Z hZ
      simp only [zz9, zz6] at hZ
      rcases hZ with rfl | rfl | rfl <;> assumption
    · rw [Finset.card_insert_of_notMem (by simp [hAT.symm, hBT.symm]), zz13 hAB]
    · intro X hX Y hY hXY
      simp only [zz9, zz6] at hX hY
      rcases hX with rfl | rfl | rfl <;> rcases hY with rfl | rfl | rfl
      · exact (hXY rfl).elim
      · exact hTA
      · exact hTB
      · exact hTA.symm
      · exact (hXY rfl).elim
      · exact hAB_disj
      · exact hTB.symm
      · exact hAB_disj.symm
      · exact (hXY rfl).elim
  have hDisj_le11 : Disj.card ≤ 11 :=
    pairwise_inter_12_le_11 Disj W hW_card hDisj_subW hDisj_size hDisj_lin hDisj_inter

  have hTne : T.Nonempty := Finset.card_pos.mp (by omega)
  obtain ⟨p₁, hp₁T, hp₁max⟩ := zz22 T (fun p => (Star p).card) hTne
  have hT₁_card : (T.erase p₁).card = 2 := by rw [zz7 hp₁T, hTcard]
  obtain ⟨p₂, hp₂T₁, hp₂max⟩ := zz22 (T.erase p₁) (fun p => (Star p).card)
    (Finset.card_pos.mp (by omega))
  obtain ⟨hp₂₁, hp₂T⟩ := zz4.mp hp₂T₁
  have hT₂_card : ((T.erase p₁).erase p₂).card = 1 := by
    rw [zz7 hp₂T₁, hT₁_card]
  obtain ⟨p₃, hp₃_eq⟩ := Finset.card_eq_one.mp hT₂_card
  have hp₃T₂ : p₃ ∈ (T.erase p₁).erase p₂ := by rw [hp₃_eq]; simp
  obtain ⟨hp₃₂, hp₃T₁⟩ := zz4.mp hp₃T₂
  obtain ⟨hp₃₁, hp₃T⟩ := zz4.mp hp₃T₁
  have he₂₁ : (Star p₂).card ≤ (Star p₁).card := hp₁max p₂ hp₂T
  have he₃₂ : (Star p₃).card ≤ (Star p₂).card := hp₂max p₃ hp₃T₁
  have hHit_le : Hit.card ≤ (Star p₁).card + (Star p₂).card + (Star p₃).card := by
    have hsub : Hit ⊆ T.biUnion Star := by
      intro A hA
      obtain ⟨hAe, p, hp⟩ := zz0.mp hA
      obtain ⟨hpT, hpA⟩ := zz3.mp hp
      exact Finset.mem_biUnion.mpr ⟨p, hpT, zz0.mpr ⟨hAe, hpA⟩⟩
    have hsum : ∑ p ∈ T, (Star p).card = (Star p₁).card + (Star p₂).card + (Star p₃).card := by
      rw [← zz15 T (fun p => (Star p).card) hp₁T,
          ← zz15 (T.erase p₁) (fun p => (Star p).card) hp₂T₁, hp₃_eq,
          Finset.sum_singleton, add_assoc]
    calc Hit.card ≤ (T.biUnion Star).card := zz5 hsub
      _ ≤ ∑ p ∈ T, (Star p).card := Finset.card_biUnion_le
      _ = (Star p₁).card + (Star p₂).card + (Star p₃).card := hsum

  have hpw₁ : (Star p₁ : Set (Finset (Fin 15))).PairwiseDisjoint (fun A => A.erase p₁) := by
    intro A hA B hB hAB
    obtain ⟨hAe, hpA⟩ := zz0.mp hA
    obtain ⟨hBe, hpB⟩ := zz0.mp hB
    change Disjoint (A.erase p₁) (B.erase p₁)
    rw [zz17]
    intro q hqA hqB
    obtain ⟨hqp, hqA'⟩ := zz4.mp hqA
    obtain ⟨_, hqB'⟩ := zz4.mp hqB
    have h2 : ({p₁, q} : Finset (Fin 15)) ⊆ A ∩ B := by
      intro z hz
      simp only [zz9, zz6] at hz
      rcases hz with rfl | rfl
      · exact zz3.mpr ⟨hpA, hpB⟩
      · exact zz3.mpr ⟨hqA', hqB'⟩
    have hc := zz5 h2
    rw [zz13 (Ne.symm hqp)] at hc
    have := hlin A (zz1 hAe) B (zz1 hBe) hAB
    omega
  have hsubW₁ : ∀ A ∈ Star p₁, A.erase p₁ ⊆ W := by
    intro A hA q hq
    obtain ⟨hAe, hpA⟩ := zz0.mp hA
    obtain ⟨hAT, hAK⟩ := zz4.mp hAe
    obtain ⟨hqp, hqA⟩ := zz4.mp hq
    refine zz16.mpr ⟨zz2 q, fun hqT => ?_⟩
    have h2 : ({p₁, q} : Finset (Fin 15)) ⊆ T ∩ A := by
      intro z hz
      simp only [zz9, zz6] at hz
      rcases hz with rfl | rfl
      · exact zz3.mpr ⟨hp₁T, hpA⟩
      · exact zz3.mpr ⟨hqT, hqA⟩
    have hc := zz5 h2
    rw [zz13 (Ne.symm hqp)] at hc
    have := hlin T hT A hAK hAT.symm
    omega
  have hbiU_sub : (Star p₁).biUnion (fun A => A.erase p₁) ⊆ W := by
    intro q hq
    obtain ⟨A, hA, hqA⟩ := Finset.mem_biUnion.mp hq
    exact hsubW₁ A hA hqA
  have hge2₁ : ∀ A ∈ Star p₁, 2 ≤ (A.erase p₁).card := by
    intro A hA
    obtain ⟨hAe, hpA⟩ := zz0.mp hA
    rw [zz7 hpA]
    have := hsize A (zz1 hAe)
    omega
  have he₁_cap : 2 * (Star p₁).card ≤ 12 := by
    calc 2 * (Star p₁).card = ∑ _A ∈ Star p₁, 2 := by simp [mul_comm]
      _ ≤ ∑ A ∈ Star p₁, (A.erase p₁).card := zz8 hge2₁
      _ = ((Star p₁).biUnion (fun A => A.erase p₁)).card := (zz21 hpw₁).symm
      _ ≤ W.card := zz5 hbiU_sub
      _ = 12 := hW_card
  by_cases he₁5 : (Star p₁).card ≤ 5
  · omega
  · have he₁6 : (Star p₁).card = 6 := by omega

    obtain ⟨a, ha_ge, ha_bud, h3star⟩ :=
      hgreedy hT hTcard hp₁T hp₂T hp₃T hp₂₁.symm hp₃₁.symm hp₃₂.symm
        (Finset.card_pos.mp (by change 0 < (Star p₁).card; omega))
    have ha2 : a = 2 := by
      dsimp [Star] at he₁6
      rw [he₁6] at ha_bud
      omega
    have hHit_le16 : Hit.card ≤ 16 := by
      dsimp [Star] at h3star he₁6 he₂₁ he₃₂ hHit_le
      rw [ha2] at h3star
      by_cases he2_le4 : ((K.erase T).filter (fun A => p₂ ∈ A)).card ≤ 4
      · omega
      · have hgt2 : 2 < ((K.erase T).filter (fun A => p₂ ∈ A)).card := by omega
        have hmul := h3star hgt2
        have he2_cases : ((K.erase T).filter (fun A => p₂ ∈ A)).card = 5 ∨
            ((K.erase T).filter (fun A => p₂ ∈ A)).card = 6 := by omega
        rcases he2_cases with h5 | h6
        · rw [h5] at hmul; omega
        · rw [h6] at hmul; omega

    have hsum12 : ∑ A ∈ Star p₁, (A.erase p₁).card = 12 := by
      have hlo : 12 ≤ ∑ A ∈ Star p₁, (A.erase p₁).card := by
        calc 12 = ∑ _A ∈ Star p₁, 2 := by simp [he₁6]
          _ ≤ ∑ A ∈ Star p₁, (A.erase p₁).card := zz8 hge2₁
      have hhi : ∑ A ∈ Star p₁, (A.erase p₁).card ≤ 12 := by
        rw [← zz21 hpw₁]
        exact (zz5 hbiU_sub).trans hW_card.le
      omega
    have heq2 : ∀ A ∈ Star p₁, (A.erase p₁).card = 2 := by
      intro A hA
      by_contra hne2
      have hgt2 : 3 ≤ (A.erase p₁).card := by have := hge2₁ A hA; omega
      have hsplit : ∑ B ∈ Star p₁, (B.erase p₁).card =
          (A.erase p₁).card + ∑ B ∈ (Star p₁).erase A, (B.erase p₁).card :=
        (zz15 (Star p₁) (fun B => (B.erase p₁).card) hA).symm
      have hrest : 10 ≤ ∑ B ∈ (Star p₁).erase A, (B.erase p₁).card := by
        calc 10 = ∑ _B ∈ (Star p₁).erase A, 2 := by
              rw [Finset.sum_const, zz7 hA, he₁6]; simp
          _ ≤ ∑ B ∈ (Star p₁).erase A, (B.erase p₁).card :=
              zz8 fun B hB => hge2₁ B (zz1 hB)
      omega
    have hbiU_eq : (Star p₁).biUnion (fun A => A.erase p₁) = W := by
      refine Finset.eq_of_subset_of_card_le hbiU_sub ?_
      rw [zz21 hpw₁, hsum12, hW_card]
    have hcover_W : ∀ x ∈ W, ∃ A ∈ Star p₁, x ∈ A.erase p₁ := by
      intro x hxW
      rw [← hbiU_eq] at hxW
      exact Finset.mem_biUnion.mp hxW
    have hpair_W : ∀ x ∈ W, ∃ y ∈ W, y ≠ x ∧ ∃ A ∈ Star p₁, A.erase p₁ = {x, y} := by
      intro x hxW
      obtain ⟨A, hA, hxA⟩ := hcover_W x hxW
      have hc1 : ((A.erase p₁).erase x).card = 1 := by
        rw [zz7 hxA, heq2 A hA]
      obtain ⟨y, hy_eq⟩ := Finset.card_eq_one.mp hc1
      have hy_mem : y ∈ (A.erase p₁).erase x := by rw [hy_eq]; simp
      obtain ⟨hyx, hyA⟩ := zz4.mp hy_mem
      have hAe : A.erase p₁ = {x, y} := by
        rw [← Finset.insert_erase hxA, hy_eq]
      exact ⟨y, hsubW₁ A hA hyA, hyx, A, hA, hAe⟩
    let partner : Fin 15 → Fin 15 := fun x =>
      if hx : x ∈ W then Classical.choose (hpair_W x hx) else x
    have hpart_spec : ∀ x (hx : x ∈ W),
        partner x ∈ W ∧ partner x ≠ x ∧ ∃ A ∈ Star p₁, A.erase p₁ = {x, partner x} := by
      intro x hx
      simpa [partner, dif_pos hx] using Classical.choose_spec (hpair_W x hx)
    have hpart_invol : ∀ x ∈ W, partner (partner x) = x := by
      intro x hx
      obtain ⟨hyW, hyx, A, hA, hAe⟩ := hpart_spec x hx
      obtain ⟨_, hzy, B, hB, hBe⟩ := hpart_spec (partner x) hyW
      have hAB : A = B := by
        by_contra hne
        have hdis := hpw₁ hA hB hne
        have h1 : partner x ∈ A.erase p₁ := by rw [hAe]; simp
        have h2 : partner x ∈ B.erase p₁ := by rw [hBe]; simp
        exact zz17.mp hdis h1 h2
      subst hAB
      have hmem : partner (partner x) ∈ ({x, partner x} : Finset (Fin 15)) := by
        rw [← hAe, hBe]; simp
      simp only [zz9, zz6] at hmem
      rcases hmem with h1 | h2
      · exact h1
      · exact (hzy h2).elim
    have havoid : ∀ D ∈ Disj, ∀ x ∈ D, partner x ∉ D := by
      intro D hD x hxD hpxD
      have hxW : x ∈ W := hDisj_subW D hD hxD
      obtain ⟨_, hpx_ne, A, hA, hAe⟩ := hpart_spec x hxW
      obtain ⟨hAe_er, hpA⟩ := zz0.mp hA
      have hAK : A ∈ K := zz1 hAe_er
      have hDK : D ∈ K := zz1 (zz0.mp hD).1
      have hTD : Disjoint T D := (zz0.mp hD).2
      have hDA : D ≠ A := by
        intro hEq
        exact zz17.mp hTD hp₁T (hEq ▸ hpA)
      have hxA : x ∈ A := zz1 (by rw [hAe]; simp)
      have hpxA : partner x ∈ A := zz1 (by rw [hAe]; simp)
      have h2 : ({x, partner x} : Finset (Fin 15)) ⊆ D ∩ A := by
        intro z hz
        simp only [zz9, zz6] at hz
        rcases hz with rfl | rfl
        · exact zz3.mpr ⟨hxD, hxA⟩
        · exact zz3.mpr ⟨hpxD, hpxA⟩
      have hc := zz5 h2
      rw [zz13 (Ne.symm hpx_ne)] at hc
      have := hlin D hDK A hAK hDA
      omega
    have hDisj_le10 : Disj.card ≤ 10 :=
      pairwise_inter_12_avoid_pairs_le_10 Disj W hW_card hDisj_subW hDisj_size hDisj_lin
        hDisj_inter partner (fun x hx => (hpart_spec x hx).1) hpart_invol havoid
    omega

end E19Part3

namespace E19TutteBerge

open Finset
open scoped Classical

def disjGraph {n : ℕ} (K : Finset (Finset (Fin n))) : SimpleGraph K where
  Adj A B := A ≠ B ∧ Disjoint A.val B.val
  symm := ⟨fun _ _ h => ⟨h.1.symm, h.2.symm⟩⟩
  loopless := ⟨fun _ h => h.1 rfl⟩

def joinClique {V : Type*} (G : SimpleGraph V) (d : ℕ) : SimpleGraph (V ⊕ Fin d) where
  Adj x y := match x, y with
    | Sum.inl a, Sum.inl b => G.Adj a b
    | Sum.inr i, Sum.inr j => i ≠ j
    | Sum.inl _, Sum.inr _ => True
    | Sum.inr _, Sum.inl _ => True
  symm := ⟨by
    intro x y h
    cases x <;> cases y <;> simp only at h ⊢
    · exact G.adj_symm h
    · exact h.symm⟩
  loopless := ⟨by
    intro x h
    cases x <;> simp only at h
    · exact G.loopless.irrefl _ h
    · exact h rfl⟩

theorem matching_or_component_partition {n : ℕ} (K : Finset (Finset (Fin n)))
    (hgt : n < K.card) (hle : K.card ≤ 2 * n) :
    (∃ L R : Fin (K.card - n) → Finset (Fin n), (∀ i, L i ∈ K) ∧ (∀ i, R i ∈ K) ∧
      zz11 L ∧ zz11 R ∧ (∀ i j, L i ≠ R j) ∧
      ∀ i, Disjoint (L i) (R i)) ∨
    (∃ (S : Finset (Finset (Fin n))) (m : ℕ) (V : Fin m → Finset (Finset (Fin n))),
      S ⊆ K ∧
      (∀ c, (V c).Nonempty) ∧
      (∀ c, V c ⊆ K \ S) ∧
      (zz14.biUnion V = K \ S) ∧
      (∀ c₁ c₂, c₁ ≠ c₂ → Disjoint (V c₁) (V c₂)) ∧
      (∀ c₁ c₂, c₁ ≠ c₂ → ∀ A ∈ V c₁, ∀ B ∈ V c₂, ¬ Disjoint A B) ∧
      (n + 1 ≤ ∑ c : Fin m, ((V c).card + 1) / 2) ∧
      (∑ c : Fin m, (V c).card + S.card = K.card)) := by
  let G := disjGraph K
  let d := 2 * n - K.card
  let G' := joinClique G d
  by_cases hpm : ∃ M : SimpleGraph.Subgraph G', M.IsPerfectMatching
  · left
    obtain ⟨M, hM⟩ := hpm
    have hex : ∀ x : K ⊕ Fin d, ∃! y, M.Adj x y := SimpleGraph.Subgraph.isPerfectMatching_iff.mp hM
    choose partner hpart_adj hpart_uniq using hex
    have hpart_symm : ∀ x, partner (partner x) = x := by
      intro x
      exact (hpart_uniq (partner x) x (M.adj_symm (hpart_adj x))).symm
    have hpart_inj : zz11 partner := by
      intro x y h
      calc x = partner (partner x) := (hpart_symm x).symm
        _ = partner (partner y) := congrArg partner h
        _ = y := hpart_symm y
    have hpart_ne : ∀ x, partner x ≠ x := by
      intro x hEq
      have hadj := hpart_adj x
      rw [hEq] at hadj
      exact M.loopless.irrefl x hadj

    let X : Finset K := zz14.filter (fun a : K => ∃ b : K, partner (Sum.inl a) = Sum.inl b)
    let Y : Finset K := zz14.filter (fun a : K => ∃ j : Fin d, partner (Sum.inl a) = Sum.inr j)
    have hXY_card : X.card + Y.card = K.card := by
      have hYeq : Y = zz14.filter (fun a : K => ¬ ∃ b : K, partner (Sum.inl a) = Sum.inl b) := by
        ext a
        simp only [Y, zz0, zz2, true_and]
        cases h : partner (Sum.inl a) with
        | inl b => simp
        | inr j => simp
      rw [hYeq]
      have h := Finset.card_filter_add_card_filter_not (s := (zz14 : Finset K))
        (p := fun a : K => ∃ b : K, partner (Sum.inl a) = Sum.inl b)
      simpa [X, zz23] using h
    have hY_le : Y.card ≤ d := by
      by_cases hYne : Y.Nonempty
      · obtain ⟨a₀, ha₀⟩ := hYne
        obtain ⟨j₀, _⟩ := (zz0.mp ha₀).2
        have hY_in : ∀ a ∈ Y, ∃ j : Fin d, partner (Sum.inl a) = Sum.inr j := fun a ha =>
          (zz0.mp ha).2
        choose f hf using hY_in
        have hcard : Y.card ≤ (zz14 : Finset (Fin d)).card := by
          refine Finset.card_le_card_of_injOn (fun a => if ha : a ∈ Y then f a ha else j₀) ?_ ?_
          · intro a _; exact Finset.mem_coe.mpr (zz2 _)
          · intro a₁ ha₁ a₂ ha₂ hEq
            have ha₁' : a₁ ∈ Y := Finset.mem_coe.mp ha₁
            have ha₂' : a₂ ∈ Y := Finset.mem_coe.mp ha₂
            simp only [dif_pos ha₁', dif_pos ha₂'] at hEq
            have h1 := hf a₁ ha₁'
            have h2 := hf a₂ ha₂'
            rw [hEq] at h1
            exact Sum.inl.inj (hpart_inj (h1.trans h2.symm))
        simpa using hcard
      · rw [Finset.not_nonempty_iff_eq_empty.mp hYne, Finset.card_empty]
        exact Nat.zero_le d
    have hX_ge : 2 * (K.card - n) ≤ X.card := by omega

    have hX_pair : ∀ a ∈ X, ∃ b ∈ X, partner (Sum.inl a) = Sum.inl b := by
      intro a ha
      obtain ⟨b, hb⟩ := (zz0.mp ha).2
      have hbX : b ∈ X := by
        refine zz0.mpr ⟨zz2 b, a, ?_⟩
        rw [← hb, hpart_symm]
      exact ⟨b, hbX, hb⟩
    choose g hgX hg_eq using hX_pair

    let eK : K ≃ Fin K.card := Fintype.equivFinOfCardEq (zz23 K)
    let LeftSet : Finset K := X.filter (fun a => ∃ ha : a ∈ X, eK a < eK (g a ha))
    let RightSet : Finset K := X.filter (fun a => ∃ ha : a ∈ X, eK (g a ha) < eK a)
    have hg_inv : ∀ a (ha : a ∈ X), g (g a ha) (hgX a ha) = a := by
      intro a ha
      have h1 := hg_eq (g a ha) (hgX a ha)
      rw [← hg_eq a ha, hpart_symm] at h1
      exact Sum.inl.inj h1.symm
    have hg_ne : ∀ a (ha : a ∈ X), g a ha ≠ a := by
      intro a ha hEq
      have h1 := hg_eq a ha
      rw [hEq] at h1
      exact hpart_ne (Sum.inl a) h1
    have hLR_card : LeftSet.card = RightSet.card := by
      refine Finset.card_bij (fun a ha => g a (zz0.mp ha).1) ?_ ?_ ?_
      · intro a ha
        obtain ⟨haX, _, hlt⟩ := zz0.mp ha
        refine zz0.mpr ⟨hgX a haX, hgX a haX, ?_⟩
        rw [hg_inv a haX]
        exact hlt
      · intro a₁ ha₁ a₂ ha₂ hEq
        have h1 := (zz0.mp ha₁).1
        have h2 := (zz0.mp ha₂).1
        calc a₁ = g (g a₁ h1) (hgX a₁ h1) := (hg_inv a₁ h1).symm
          _ = g (g a₂ h2) (hgX a₂ h2) := by
              congr 1
          _ = a₂ := hg_inv a₂ h2
      · intro b hb
        obtain ⟨hbX, _, hlt⟩ := zz0.mp hb
        refine ⟨g b hbX, zz0.mpr ⟨hgX b hbX, hgX b hbX, ?_⟩, hg_inv b hbX⟩
        rw [hg_inv b hbX]
        exact hlt
    have hLR_sum : LeftSet.card + RightSet.card = X.card := by
      have hReq : RightSet = X.filter (fun a => ¬ ∃ ha : a ∈ X, eK a < eK (g a ha)) := by
        ext a
        simp only [RightSet, zz0]
        constructor
        · rintro ⟨haX, _, hlt⟩
          refine ⟨haX, ?_⟩
          rintro ⟨_, hlt'⟩
          exact lt_asymm hlt hlt'
        · rintro ⟨haX, hnot⟩
          refine ⟨haX, haX, ?_⟩
          have hne : eK a ≠ eK (g a haX) := fun h => hg_ne a haX (eK.injective h).symm
          have hge : ¬ eK a < eK (g a haX) := fun h => hnot ⟨haX, h⟩
          exact lt_of_le_of_ne (not_lt.mp hge) hne.symm
      rw [hReq]
      exact Finset.card_filter_add_card_filter_not (s := X)
        (p := fun a => ∃ ha : a ∈ X, eK a < eK (g a ha))
    have hL_ge : K.card - n ≤ LeftSet.card := by omega
    let eL : Fin LeftSet.card ≃ LeftSet := (LeftSet.equivFin).symm
    let inc : Fin (K.card - n) → LeftSet := fun i => eL (Fin.castLE hL_ge i)
    have hinc_inj : zz11 inc := eL.injective.comp (Fin.castLE_injective hL_ge)
    let Lfun : Fin (K.card - n) → Finset (Fin n) := fun i => (inc i).1.1
    let Rfun : Fin (K.card - n) → Finset (Fin n) :=
      fun i => (g (inc i).1 (zz0.mp (inc i).2).1).1
    refine ⟨Lfun, Rfun, fun i => (inc i).1.2,
      fun i => (g (inc i).1 (zz0.mp (inc i).2).1).2, ?_, ?_, ?_, ?_⟩
    · intro i j hEq
      exact hinc_inj (Subtype.ext (Subtype.ext hEq))
    · intro i j hEq
      have hgi : g (inc i).1 (zz0.mp (inc i).2).1 =
          g (inc j).1 (zz0.mp (inc j).2).1 := Subtype.ext hEq
      have hiX := (zz0.mp (inc i).2).1
      have hjX := (zz0.mp (inc j).2).1
      have h1 := hg_eq (inc i).1 hiX
      have h2 := hg_eq (inc j).1 hjX
      rw [hgi] at h1
      exact hinc_inj (Subtype.ext (Sum.inl.inj (hpart_inj (h1.trans h2.symm))))
    · intro i j hEq
      have heqK : (inc i).1 = g (inc j).1 (zz0.mp (inc j).2).1 := Subtype.ext hEq
      obtain ⟨hiX, _, hlti⟩ := zz0.mp (inc i).2
      obtain ⟨hjX, _, hltj⟩ := zz0.mp (inc j).2
      have hgj_R : g (inc j).1 hjX ∈ RightSet := by
        refine zz0.mpr ⟨hgX _ hjX, hgX _ hjX, ?_⟩
        rw [hg_inv _ hjX]
        exact hltj
      rw [← heqK] at hgj_R
      obtain ⟨_, _, hlti'⟩ := zz0.mp hgj_R
      exact lt_asymm hlti hlti'
    · intro i
      have hiX := (zz0.mp (inc i).2).1
      have hadjM := hpart_adj (Sum.inl (inc i).1)
      have hadjG' := M.adj_sub hadjM
      rw [hg_eq (inc i).1 hiX] at hadjG'
      have hadjG : G.Adj (inc i).1 (g (inc i).1 hiX) := hadjG'
      exact hadjG.2
  · right
    have hviol_ex : ∃ U' : Set (K ⊕ Fin d), G'.IsTutteViolator U' := by
      by_contra hno
      push Not at hno
      exact hpm ((SimpleGraph.tutte (G := G')).mpr hno)
    obtain ⟨U', hviol⟩ := hviol_ex

    have hinr_sub : ∀ j : Fin d, Sum.inr j ∈ U' := by
      by_contra hnot
      push Not at hnot
      obtain ⟨j₀, hj₀⟩ := hnot
      let H := ((⊤ : G'.Subgraph).deleteVerts U').coe
      have hconn : ∀ v w : ((⊤ : G'.Subgraph).deleteVerts U').verts, H.Reachable v w := by
        intro v w
        have hmem : Sum.inr j₀ ∈ ((⊤ : G'.Subgraph).deleteVerts U').verts := by
          simp [hj₀]
        let z₀ : ((⊤ : G'.Subgraph).deleteVerts U').verts := ⟨Sum.inr j₀, hmem⟩
        have hadj_z : ∀ x : ((⊤ : G'.Subgraph).deleteVerts U').verts, x ≠ z₀ → H.Adj x z₀ := by
          intro x hxz
          have hne : x.1 ≠ Sum.inr j₀ := fun h => hxz (Subtype.ext h)
          have hxnotU : x.1 ∉ U' := by simpa using x.2
          have hgadj : G'.Adj x.1 (Sum.inr j₀) := by
            cases hx : x.1 with
            | inl a => trivial
            | inr j => exact fun h => hne (by rw [hx, h])
          simpa [H, z₀] using And.intro hxnotU (And.intro hj₀ hgadj)
        have hreach_z : ∀ x, H.Reachable x z₀ := by
          intro x
          by_cases hx : x = z₀
          · rw [hx]
          · exact (hadj_z x hx).reachable
        exact (hreach_z v).trans (hreach_z w).symm
      have hsub_cc : Subsingleton H.ConnectedComponent := by
        refine ⟨fun c₁ c₂ => ?_⟩
        induction c₁ using SimpleGraph.ConnectedComponent.ind with
        | _ v =>
          induction c₂ using SimpleGraph.ConnectedComponent.ind with
          | _ w => exact SimpleGraph.ConnectedComponent.sound (hconn v w)
      have hodd_le1 : H.oddComponents.ncard ≤ 1 := by
        calc H.oddComponents.ncard
            ≤ (Set.univ : Set H.ConnectedComponent).ncard := Set.ncard_le_ncard (Set.subset_univ _)
          _ = Nat.card H.ConnectedComponent := Set.ncard_univ _
          _ = Fintype.card H.ConnectedComponent := Nat.card_eq_fintype_card
          _ ≤ 1 := Fintype.card_le_one_iff_subsingleton.mpr hsub_cc
      have hviol' : U'.ncard < H.oddComponents.ncard := hviol
      have hU0 : U'.ncard = 0 := by omega
      have hodd1 : H.oddComponents.ncard = 1 := by omega
      have hUemp : U' = ∅ := (Set.ncard_eq_zero (Set.toFinite U')).mp hU0
      have hcard_H : Nat.card ((⊤ : G'.Subgraph).deleteVerts U').verts = 2 * n := by
        have hv_eq : ((⊤ : G'.Subgraph).deleteVerts U').verts = Set.univ := by
          simp [hUemp]
        rw [hv_eq, Nat.card_coe_set_eq, Set.ncard_univ, Nat.card_eq_fintype_card,
          Fintype.card_sum, zz23, Fintype.card_fin]
        omega
      have hodd_card := (SimpleGraph.odd_ncard_oddComponents (G := H)).mp (by rw [hodd1]; exact odd_one)
      rw [hcard_H] at hodd_card
      exact (Nat.not_even_iff_odd.mpr hodd_card) (even_two_mul n)

    let S_K : Finset K := zz14.filter (fun a : K => Sum.inl a ∈ U')
    let S : Finset (Finset (Fin n)) := S_K.image Subtype.val
    have hS_sub : S ⊆ K := by
      intro A hA
      obtain ⟨a, _, rfl⟩ := zz10.mp hA
      exact a.2
    have hS_card : S.card = S_K.card := Finset.card_image_of_injective S_K Subtype.val_injective
    have hU'_card : U'.ncard = S.card + d := by
      rw [hS_card]
      have hUeq : U' = (Sum.inl '' (S_K : Set K)) ∪ (Sum.inr '' (Set.univ : Set (Fin d))) := by
        ext x
        cases x with
        | inl a => simp [S_K]
        | inr j => simp [hinr_sub j]
      rw [hUeq, Set.ncard_union_eq]
      · rw [Set.ncard_image_of_injective _ Sum.inl_injective,
            Set.ncard_image_of_injective _ Sum.inr_injective,
            Set.ncard_coe_finset, Set.ncard_univ, Nat.card_eq_fintype_card, Fintype.card_fin]
      · rw [Set.disjoint_left]
        rintro _ ⟨a, _, rfl⟩ ⟨j, _, h⟩
        exact Sum.inl_ne_inr h.symm

    let H := ((⊤ : G'.Subgraph).deleteVerts U').coe
    let m := Fintype.card H.ConnectedComponent
    let eCC : Fin m ≃ H.ConnectedComponent := (Fintype.equivFin H.ConnectedComponent).symm

    have hv_inl : ∀ v : ((⊤ : G'.Subgraph).deleteVerts U').verts, ∃ a : K, v.1 = Sum.inl a ∧ a ∉ S_K := by
      intro v
      cases hv : v.1 with
      | inl a =>
        refine ⟨a, rfl, ?_⟩
        intro haS
        have hvU : Sum.inl a ∉ U' := by
          have := v.2
          simp [hv] at this
          exact this
        exact hvU (zz0.mp haS).2
      | inr j =>
        have hvU : Sum.inr j ∉ U' := by
          have := v.2
          simp [hv] at this
          exact this
        exact (hvU (hinr_sub j)).elim
    let blockOf (v : ((⊤ : G'.Subgraph).deleteVerts U').verts) : Finset (Fin n) :=
      match v.1 with
      | Sum.inl a => a.1
      | Sum.inr _ => ∅
    have hblock_inj : zz11 blockOf := by
      intro v₁ v₂ hEq
      obtain ⟨a₁, ha₁, _⟩ := hv_inl v₁
      obtain ⟨a₂, ha₂, _⟩ := hv_inl v₂
      have h1 : blockOf v₁ = a₁.1 := by simp [blockOf, ha₁]
      have h2 : blockOf v₂ = a₂.1 := by simp [blockOf, ha₂]
      have haEq : a₁ = a₂ := Subtype.ext (by rw [← h1, ← h2, hEq])
      exact Subtype.ext (by rw [ha₁, ha₂, haEq])
    let V (c : Fin m) : Finset (Finset (Fin n)) :=
      (zz14.filter (fun v => H.connectedComponentMk v = eCC c)).image blockOf
    have hV_card : ∀ c, (V c).card = (zz14.filter (fun v => H.connectedComponentMk v = eCC c)).card :=
      fun c => Finset.card_image_of_injective _ hblock_inj
    have hV_supp_ncard : ∀ c, (V c).card = (eCC c).supp.ncard := by
      intro c
      rw [hV_card c, ← Set.ncard_coe_finset]
      congr 1
      ext v
      simp [SimpleGraph.ConnectedComponent.mem_supp_iff]
    refine ⟨S, m, V, hS_sub, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
    ·
      intro c
      obtain ⟨v, hv⟩ := (eCC c).exists_rep
      exact ⟨blockOf v, zz10.mpr ⟨v, zz0.mpr ⟨zz2 v, hv⟩, rfl⟩⟩
    ·
      intro c A hA
      obtain ⟨v, _, rfl⟩ := zz10.mp hA
      obtain ⟨a, ha, hanS⟩ := hv_inl v
      have hb : blockOf v = a.1 := by simp [blockOf, ha]
      rw [hb]
      refine zz16.mpr ⟨a.2, ?_⟩
      intro haS
      obtain ⟨b, hbS, hba⟩ := zz10.mp haS
      have hEq : a = b := Subtype.ext hba.symm
      exact hanS (hEq ▸ hbS)
    ·
      ext A
      simp only [Finset.mem_biUnion, zz2, true_and, zz16]
      constructor
      · rintro ⟨c, hA⟩
        obtain ⟨v, _, rfl⟩ := zz10.mp hA
        obtain ⟨a, ha, hanS⟩ := hv_inl v
        have hb : blockOf v = a.1 := by simp [blockOf, ha]
        rw [hb]
        refine ⟨a.2, ?_⟩
        intro haS
        obtain ⟨b, hbS, hba⟩ := zz10.mp haS
        exact hanS ((Subtype.ext hba.symm : a = b) ▸ hbS)
      · rintro ⟨hAK, hAnS⟩
        let a : K := ⟨A, hAK⟩
        have ha_notU : Sum.inl a ∉ U' := by
          intro hU
          exact hAnS (zz10.mpr ⟨a, zz0.mpr ⟨zz2 a, hU⟩, rfl⟩)
        let v : ((⊤ : G'.Subgraph).deleteVerts U').verts := ⟨Sum.inl a, by simp [ha_notU]⟩
        refine ⟨eCC.symm (H.connectedComponentMk v), ?_⟩
        refine zz10.mpr ⟨v, zz0.mpr ⟨zz2 v, by simp⟩, ?_⟩
        simp [blockOf, v, a]
    ·
      intro c₁ c₂ hne
      rw [zz17]
      intro A hA₁ hA₂
      obtain ⟨v₁, hv₁, rfl⟩ := zz10.mp hA₁
      obtain ⟨v₂, hv₂, hEq⟩ := zz10.mp hA₂
      have hvEq : v₁ = v₂ := hblock_inj hEq.symm
      have hc₁ := (zz0.mp hv₁).2
      have hc₂ := (zz0.mp hv₂).2
      rw [hvEq] at hc₁
      exact hne (eCC.injective (hc₁.symm.trans hc₂))
    ·
      intro c₁ c₂ hne A hA B hB hDisj
      obtain ⟨v₁, hv₁, rfl⟩ := zz10.mp hA
      obtain ⟨v₂, hv₂, rfl⟩ := zz10.mp hB
      obtain ⟨a₁, ha₁, _⟩ := hv_inl v₁
      obtain ⟨a₂, ha₂, _⟩ := hv_inl v₂
      have hb₁ : blockOf v₁ = a₁.1 := by simp [blockOf, ha₁]
      have hb₂ : blockOf v₂ = a₂.1 := by simp [blockOf, ha₂]
      rw [hb₁, hb₂] at hDisj
      have ha_ne : a₁ ≠ a₂ := by
        intro hEq
        have hvEq : v₁ = v₂ := Subtype.ext (by rw [ha₁, ha₂, hEq])
        have hc₁ := (zz0.mp hv₁).2
        have hc₂ := (zz0.mp hv₂).2
        rw [hvEq] at hc₁
        exact hne (eCC.injective (hc₁.symm.trans hc₂))
      have hadj : H.Adj v₁ v₂ := by
        have hv1U : v₁.1 ∉ U' := by simpa using v₁.2
        have hv2U : v₂.1 ∉ U' := by simpa using v₂.2
        have hg : G'.Adj v₁.1 v₂.1 := by
          rw [ha₁, ha₂]
          exact (⟨ha_ne, hDisj⟩ : G.Adj a₁ a₂)
        simpa [H] using And.intro hv1U (And.intro hv2U hg)
      have hcc_eq : H.connectedComponentMk v₁ = H.connectedComponentMk v₂ :=
        SimpleGraph.ConnectedComponent.sound hadj.reachable
      have hc₁ := (zz0.mp hv₁).2
      have hc₂ := (zz0.mp hv₂).2
      exact hne (eCC.injective (hc₁.symm.trans (hcc_eq.trans hc₂)))
    ·
      have hsum_V : ∑ c : Fin m, (V c).card = K.card - S.card := by
        have hpw : ((zz14 : Finset (Fin m)) : Set (Fin m)).PairwiseDisjoint V := by
          intro c₁ _ c₂ _ hne
          change Disjoint (V c₁) (V c₂)
          rw [zz17]
          intro A hA₁ hA₂
          obtain ⟨v₁, hv₁, rfl⟩ := zz10.mp hA₁
          obtain ⟨v₂, hv₂, hEq⟩ := zz10.mp hA₂
          have hvEq : v₁ = v₂ := hblock_inj hEq.symm
          have hc₁ := (zz0.mp hv₁).2
          have hc₂ := (zz0.mp hv₂).2
          rw [hvEq] at hc₁
          exact hne (eCC.injective (hc₁.symm.trans hc₂))
        have hbiU : zz14.biUnion V = K \ S := by
          ext A
          simp only [Finset.mem_biUnion, zz2, true_and, zz16]
          constructor
          · rintro ⟨c, hA⟩
            obtain ⟨v, _, rfl⟩ := zz10.mp hA
            obtain ⟨a, ha, hanS⟩ := hv_inl v
            have hb : blockOf v = a.1 := by simp [blockOf, ha]
            rw [hb]
            refine ⟨a.2, ?_⟩
            intro haS
            obtain ⟨b, hbS, hba⟩ := zz10.mp haS
            exact hanS ((Subtype.ext hba.symm : a = b) ▸ hbS)
          · rintro ⟨hAK, hAnS⟩
            let a : K := ⟨A, hAK⟩
            have ha_notU : Sum.inl a ∉ U' := by
              intro hU
              exact hAnS (zz10.mpr ⟨a, zz0.mpr ⟨zz2 a, hU⟩, rfl⟩)
            let v : ((⊤ : G'.Subgraph).deleteVerts U').verts := ⟨Sum.inl a, by simp [ha_notU]⟩
            refine ⟨eCC.symm (H.connectedComponentMk v), ?_⟩
            refine zz10.mpr ⟨v, zz0.mpr ⟨zz2 v, by simp⟩, ?_⟩
            simp [blockOf, v, a]
        rw [← zz21 hpw, hbiU, zz18 hS_sub]
      have hodd_count : ∑ c : Fin m, (if Odd (V c).card then 1 else 0) = H.oddComponents.ncard := by
        rw [Finset.sum_boole, Nat.cast_id]
        have hEq : H.oddComponents = eCC '' ((zz14.filter (fun c : Fin m => Odd (V c).card)) : Set (Fin m)) := by
          ext cc
          simp only [Set.mem_image, Finset.mem_coe, zz0, zz2, true_and]
          constructor
          · intro hcc
            refine ⟨eCC.symm cc, ?_, by simp⟩
            rw [hV_supp_ncard]
            simpa using hcc
          · rintro ⟨c, hc, rfl⟩
            rw [hV_supp_ncard] at hc
            exact hc
        rw [hEq, Set.ncard_image_of_injective _ eCC.injective, Set.ncard_coe_finset]
      have h2sum : 2 * ∑ c : Fin m, ((V c).card + 1) / 2 =
          ∑ c : Fin m, (V c).card + ∑ c : Fin m, (if Odd (V c).card then 1 else 0) := by
        rw [Finset.mul_sum, ← Finset.sum_add_distrib]
        refine zz12 rfl fun c _ => ?_
        by_cases ho : Odd (V c).card
        · obtain ⟨t, ht⟩ := ho
          rw [if_pos ⟨t, ht⟩, ht]
          omega
        · rw [if_neg ho]
          have hev : Even (V c).card := Nat.not_odd_iff_even.mp ho
          obtain ⟨t, ht⟩ := hev
          rw [ht]
          omega
      have hviol' : S.card + d < H.oddComponents.ncard := by
        rw [← hU'_card]
        exact hviol
      have hS_le : S.card ≤ K.card := zz5 hS_sub
      rw [hsum_V, hodd_count] at h2sum
      omega
    ·
      have hpw : ((zz14 : Finset (Fin m)) : Set (Fin m)).PairwiseDisjoint V := by
        intro c₁ _ c₂ _ hne
        change Disjoint (V c₁) (V c₂)
        rw [zz17]
        intro A hA₁ hA₂
        obtain ⟨v₁, hv₁, rfl⟩ := zz10.mp hA₁
        obtain ⟨v₂, hv₂, hEq⟩ := zz10.mp hA₂
        have hvEq : v₁ = v₂ := hblock_inj hEq.symm
        have hc₁ := (zz0.mp hv₁).2
        have hc₂ := (zz0.mp hv₂).2
        rw [hvEq] at hc₁
        exact hne (eCC.injective (hc₁.symm.trans hc₂))
      have hbiU : zz14.biUnion V = K \ S := by
        ext A
        simp only [Finset.mem_biUnion, zz2, true_and, zz16]
        constructor
        · rintro ⟨c, hA⟩
          obtain ⟨v, _, rfl⟩ := zz10.mp hA
          obtain ⟨a, ha, hanS⟩ := hv_inl v
          have hb : blockOf v = a.1 := by simp [blockOf, ha]
          rw [hb]
          refine ⟨a.2, ?_⟩
          intro haS
          obtain ⟨b, hbS, hba⟩ := zz10.mp haS
          exact hanS ((Subtype.ext hba.symm : a = b) ▸ hbS)
        · rintro ⟨hAK, hAnS⟩
          let a : K := ⟨A, hAK⟩
          have ha_notU : Sum.inl a ∉ U' := by
            intro hU
            exact hAnS (zz10.mpr ⟨a, zz0.mpr ⟨zz2 a, hU⟩, rfl⟩)
          let v : ((⊤ : G'.Subgraph).deleteVerts U').verts := ⟨Sum.inl a, by simp [ha_notU]⟩
          refine ⟨eCC.symm (H.connectedComponentMk v), ?_⟩
          refine zz10.mpr ⟨v, zz0.mpr ⟨zz2 v, by simp⟩, ?_⟩
          simp [blockOf, v, a]
      rw [← zz21 hpw, hbiU, zz18 hS_sub]
      have hS_le : S.card ≤ K.card := zz5 hS_sub
      omega

end E19TutteBerge

namespace E19SpectralTB

open Finset Matrix
open scoped Classical

private lemma sq_sum_le_card_mul_sum_sq {α : Type*} (s : Finset α) (f : α → ℝ) :
    (∑ x ∈ s, f x) ^ 2 ≤ (s.card : ℝ) * ∑ x ∈ s, (f x) ^ 2 := by
  have h0 : 0 ≤ ∑ x ∈ s, ∑ y ∈ s, (f x - f y) ^ 2 :=
    Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => sq_nonneg _
  have hexp : ∑ x ∈ s, ∑ y ∈ s, (f x - f y) ^ 2 =
      2 * ((s.card : ℝ) * ∑ x ∈ s, (f x) ^ 2 - (∑ x ∈ s, f x) ^ 2) := by
    have h1 : ∀ x y : α, (f x - f y) ^ 2 = (f x) ^ 2 + (f y) ^ 2 - 2 * (f x * f y) :=
      fun x y => by ring
    simp_rw [h1, Finset.sum_sub_distrib, Finset.sum_add_distrib, Finset.sum_const, nsmul_eq_mul,
      ← Finset.mul_sum, ← Finset.sum_mul, sq]
    ring
  linarith

private noncomputable def S_mat {n : ℕ} (C : Finset (Finset (Fin n))) : Matrix C C ℝ := fun A B =>
  if A = B then (A.1.card : ℝ) - 1
  else if Disjoint A.1 B.1 then -1
  else 0

private noncomputable def M_mat {n : ℕ} (C : Finset (Finset (Fin n))) : Matrix C C ℝ := fun A B =>
  S_mat C A B / (Real.sqrt ((A.1.card : ℝ) - 1) * Real.sqrt ((B.1.card : ℝ) - 1))

private noncomputable def scaleVec {n : ℕ} (C : Finset (Finset (Fin n))) (y : C → ℝ) : C → ℝ :=
  fun A => y A / Real.sqrt ((A.1.card : ℝ) - 1)

private lemma M_mat_isHermitian {n : ℕ} (C : Finset (Finset (Fin n))) :
    (M_mat C).IsHermitian := by
  ext A B
  rw [Matrix.conjTranspose_apply, star_trivial]
  dsimp [M_mat, S_mat]
  by_cases hAB : A = B
  · subst hAB; simp
  · have hBA : B ≠ A := Ne.symm hAB
    simp only [hAB, hBA, ite_false]
    by_cases hd : Disjoint A.1 B.1
    · simp [hd, hd.symm, mul_comm]
    · have hd' : ¬ Disjoint B.1 A.1 := fun h => hd h.symm
      simp [hd, hd']

private lemma scaleVec_quad_eq {n : ℕ} (C : Finset (Finset (Fin n))) (y : C → ℝ) :
    dotProduct (scaleVec C y) (S_mat C *ᵥ scaleVec C y) = dotProduct y (M_mat C *ᵥ y) := by
  simp only [dotProduct, Matrix.mulVec, scaleVec, M_mat, Finset.mul_sum]
  refine zz12 rfl fun A _ => zz12 rfl fun B _ => ?_
  ring

private lemma quad_abs_le_S_mat {n : ℕ} (C : Finset (Finset (Fin n))) (v : C → ℝ) :
    dotProduct (fun A => |v A|) (S_mat C *ᵥ fun A => |v A|) ≤ dotProduct v (S_mat C *ᵥ v) := by
  simp only [dotProduct, Matrix.mulVec, Finset.mul_sum]
  refine zz8 fun A _ => zz8 fun B _ => ?_
  by_cases hAB : A = B
  · subst hAB
    have h1 : |v A| * (S_mat C A A * |v A|) = S_mat C A A * |v A| ^ 2 := by ring
    have h2 : v A * (S_mat C A A * v A) = S_mat C A A * (v A) ^ 2 := by ring
    rw [h1, h2, sq_abs]
  · have hS_le0 : S_mat C A B ≤ 0 := by
      dsimp [S_mat]
      rw [if_neg hAB]
      split_ifs <;> norm_num
    have habs : v A * v B ≤ |v A| * |v B| := by
      rw [← abs_mul]
      exact le_abs_self _
    have h1 : |v A| * (S_mat C A B * |v B|) = S_mat C A B * (|v A| * |v B|) := by ring
    have h2 : v A * (S_mat C A B * v B) = S_mat C A B * (v A * v B) := by ring
    rw [h1, h2]
    exact mul_le_mul_of_nonpos_left habs hS_le0

private lemma eigvec_ortho {α : Type*} [Fintype α] [DecidableEq α]
    {A : Matrix α α ℝ} (hA : A.IsHermitian) (j k : α) :
    dotProduct (⇑(hA.eigenvectorBasis j)) (⇑(hA.eigenvectorBasis k)) = if j = k then 1 else 0 := by
  have h1 := (orthonormal_iff_ite.mp hA.eigenvectorBasis.orthonormal) j k
  rw [EuclideanSpace.inner_eq_star_dotProduct, star_trivial, dotProduct_comm] at h1
  exact h1

private lemma eigvec_repr {α : Type*} [Fintype α] [DecidableEq α]
    {A : Matrix α α ℝ} (hA : A.IsHermitian) (y : α → ℝ) :
    ∑ j : α, (dotProduct (⇑(hA.eigenvectorBasis j)) y) • ⇑(hA.eigenvectorBasis j) = y := by
  let ey : EuclideanSpace ℝ α := WithLp.toLp 2 y
  have h1 := hA.eigenvectorBasis.sum_repr' ey
  have hinner : ∀ j : α, @inner ℝ _ _ (hA.eigenvectorBasis j) ey =
      dotProduct (⇑(hA.eigenvectorBasis j)) y := by
    intro j
    rw [EuclideanSpace.inner_eq_star_dotProduct, star_trivial, dotProduct_comm]
  ext a
  have ha := congrArg (fun z : EuclideanSpace ℝ α => z a) h1
  simpa [ey, hinner, Finset.sum_apply, Pi.smul_apply, smul_eq_mul] using ha

private lemma hermitian_quad_lincomb {α : Type*} [Fintype α] [DecidableEq α]
    {A : Matrix α α ℝ} (hA : A.IsHermitian) (c : α → ℝ) :
    let u : α → ℝ := ∑ j : α, c j • ⇑(hA.eigenvectorBasis j)
    dotProduct u (A *ᵥ u) = ∑ j : α, hA.eigenvalues j * (c j) ^ 2 := by
  intro u
  have hAu : A *ᵥ u = ∑ k : α, (c k * hA.eigenvalues k) • ⇑(hA.eigenvectorBasis k) := by
    dsimp [u]
    rw [Matrix.mulVec_sum]
    refine zz12 rfl fun k _ => ?_
    rw [Matrix.mulVec_smul, hA.mulVec_eigenvectorBasis k, smul_smul]
  rw [hAu]
  dsimp [u]
  rw [sum_dotProduct]
  refine zz12 rfl fun j _ => ?_
  rw [dotProduct_sum]
  have hinner : ∀ k : α,
      dotProduct (c j • ⇑(hA.eigenvectorBasis j)) ((c k * hA.eigenvalues k) • ⇑(hA.eigenvectorBasis k)) =
        if j = k then hA.eigenvalues j * (c j) ^ 2 else 0 := by
    intro k
    rw [smul_dotProduct, dotProduct_smul, smul_eq_mul, smul_eq_mul, eigvec_ortho hA j k]
    by_cases hjk : j = k
    · subst hjk; simp; ring
    · simp [hjk]
  simp_rw [hinner, Finset.sum_ite_eq, zz2, ite_true]

private lemma hermitian_norm_sq_lincomb {α : Type*} [Fintype α] [DecidableEq α]
    {A : Matrix α α ℝ} (hA : A.IsHermitian) (c : α → ℝ) :
    let u : α → ℝ := ∑ j : α, c j • ⇑(hA.eigenvectorBasis j)
    dotProduct u u = ∑ j : α, (c j) ^ 2 := by
  intro u
  dsimp [u]
  rw [sum_dotProduct]
  refine zz12 rfl fun j _ => ?_
  rw [dotProduct_sum]
  have hinner : ∀ k : α,
      dotProduct (c j • ⇑(hA.eigenvectorBasis j)) (c k • ⇑(hA.eigenvectorBasis k)) =
        if j = k then (c j) ^ 2 else 0 := by
    intro k
    rw [smul_dotProduct, dotProduct_smul, smul_eq_mul, smul_eq_mul, eigvec_ortho hA j k]
    by_cases hjk : j = k
    · subst hjk; simp; ring
    · simp [hjk]
  simp_rw [hinner, Finset.sum_ite_eq, zz2, ite_true]

private lemma hermitian_quad_ge_of_eigs_ge {α : Type*} [Fintype α] [DecidableEq α]
    {A : Matrix α α ℝ} (hA : A.IsHermitian) {t : ℝ} (ht : ∀ j, t ≤ hA.eigenvalues j)
    (y : α → ℝ) :
    t * dotProduct y y ≤ dotProduct y (A *ᵥ y) := by
  let c : α → ℝ := fun j => dotProduct (⇑(hA.eigenvectorBasis j)) y
  have hy : y = ∑ j : α, c j • ⇑(hA.eigenvectorBasis j) := (eigvec_repr hA y).symm
  conv_lhs => rw [hy]
  conv_rhs => rw [hy]
  rw [hermitian_norm_sq_lincomb hA c, hermitian_quad_lincomb hA c, Finset.mul_sum]
  refine zz8 fun j _ => mul_le_mul_of_nonneg_right (ht j) (sq_nonneg _)

private lemma hermitian_sum_sq_entries_eq_sum_sq_eigs {α : Type*} [Fintype α] [DecidableEq α]
    {A : Matrix α α ℝ} (hA : A.IsHermitian) :
    ∑ a : α, ∑ b : α, (A a b) ^ 2 = ∑ j : α, (hA.eigenvalues j) ^ 2 := by
  have hsymm : ∀ a b : α, A b a = A a b := by
    intro a b
    have h := congrFun (congrFun hA a) b
    simpa [Matrix.conjTranspose_apply] using h
  have htr1 : Matrix.trace (A * A) = ∑ a : α, ∑ b : α, (A a b) ^ 2 := by
    simp only [Matrix.trace, Matrix.diag, Matrix.mul_apply]
    refine zz12 rfl fun a _ => zz12 rfl fun b _ => ?_
    rw [hsymm a b, sq]
  have htr2 : Matrix.trace (A * A) = ∑ j : α, (hA.eigenvalues j) ^ 2 := by
    let U : Matrix α α ℝ := hA.eigenvectorUnitary
    let D : Matrix α α ℝ := Matrix.diagonal hA.eigenvalues
    have hspec : A = U * D * star U := by
      have h := hA.spectral_theorem
      simpa [U, D, Unitary.conjStarAlgAut_apply] using h
    have hUU : star U * U = 1 := Unitary.coe_star_mul_self hA.eigenvectorUnitary
    have hAA : A * A = U * (D * D) * star U := by
      rw [hspec]
      calc (U * D * star U) * (U * D * star U)
          = U * D * (star U * U) * D * star U := by simp only [Matrix.mul_assoc]
        _ = U * (D * D) * star U := by rw [hUU, Matrix.mul_one]; simp only [Matrix.mul_assoc]
    rw [hAA, Matrix.trace_mul_cycle, hUU, Matrix.one_mul]
    simp only [D, Matrix.diagonal_mul_diagonal, Matrix.trace_diagonal, sq]
  exact htr1.symm.trans htr2

private lemma spectral_discriminant_bound (c p k : ℕ) (lam : ℝ)
    (hc : 2 ≤ c) (hp : 1 ≤ p) (hk : 2 * p + 1 ≤ k)
    (hineq : ((c : ℝ) * k + lam) ^ 2 ≤
      (p : ℝ) * ((c : ℝ) ^ 2 * k + (c : ℝ) * k + (k : ℝ) * lam - lam ^ 2)) :
    4 * c * (c + 1) ≤ 2 * p + 1 := by
  have hcr : (2 : ℝ) ≤ (c : ℝ) := by exact_mod_cast hc
  have hpr : (1 : ℝ) ≤ (p : ℝ) := by exact_mod_cast hp
  have hkr : 2 * (p : ℝ) + 1 ≤ (k : ℝ) := by exact_mod_cast hk
  set cr : ℝ := (c : ℝ)
  set pr : ℝ := (p : ℝ)
  set kr : ℝ := (k : ℝ)
  set Q : ℝ := pr * (cr ^ 2 * kr + cr * kr + kr * lam - lam ^ 2) - (cr * kr + lam) ^ 2
  have hQ : 0 ≤ Q := by dsimp [Q]; linarith
  have hident : 4 * (pr + 1) * Q + (2 * (pr + 1) * lam - kr * (pr - 2 * cr)) ^ 2 =
      pr * kr * (kr * (pr - 4 * cr * (cr + 1)) + 4 * (pr + 1) * cr * (cr + 1)) := by
    dsimp [Q]; ring
  have hnonneg : 0 ≤ pr * kr * (kr * (pr - 4 * cr * (cr + 1)) + 4 * (pr + 1) * cr * (cr + 1)) := by
    rw [← hident]
    have h1 : 0 ≤ 4 * (pr + 1) * Q := mul_nonneg (by linarith) hQ
    have h2 : 0 ≤ (2 * (pr + 1) * lam - kr * (pr - 2 * cr)) ^ 2 := sq_nonneg _
    linarith
  have hpk_pos : 0 < pr * kr := mul_pos (by linarith) (by linarith)
  have hlin : 0 ≤ kr * (pr - 4 * cr * (cr + 1)) + 4 * (pr + 1) * cr * (cr + 1) :=
    nonneg_of_mul_nonneg_right hnonneg hpk_pos
  have hA : 4 * cr * (cr + 1) ≤ 2 * pr + 1 := by
    by_cases hbig : 4 * cr * (cr + 1) ≤ pr
    · linarith
    · push Not at hbig
      have hmul : (2 * pr + 1) * (4 * cr * (cr + 1) - pr) ≤ kr * (4 * cr * (cr + 1) - pr) :=
        mul_le_mul_of_nonneg_right hkr (by linarith)
      have hstep : kr * (4 * cr * (cr + 1) - pr) ≤ 4 * (pr + 1) * cr * (cr + 1) := by linarith
      have hcomb : (2 * pr + 1) * (4 * cr * (cr + 1) - pr) ≤ 4 * (pr + 1) * cr * (cr + 1) :=
        hmul.trans hstep
      have hfact : pr * (4 * cr * (cr + 1) - (2 * pr + 1)) ≤ 0 := by linarith
      have hle0 : 4 * cr * (cr + 1) - (2 * pr + 1) ≤ 0 :=
        nonpos_of_mul_nonpos_right hfact (by linarith)
      linarith
  have hA_nat : ((4 * c * (c + 1) : ℕ) : ℝ) ≤ ((2 * p + 1 : ℕ) : ℝ) := by
    push_cast
    linarith
  exact_mod_cast hA_nat

private lemma component_M_identities {n r : ℕ} (hr : 3 ≤ r) (C : Finset (Finset (Fin n)))
    (hsize : ∀ A ∈ C, r ≤ A.card) :
    let hM := M_mat_isHermitian C
    let W₁ : ℝ := ∑ A : C, ∑ B : C,
      if A ≠ B ∧ Disjoint A.1 B.1 then
        1 / (Real.sqrt ((A.1.card : ℝ) - 1) * Real.sqrt ((B.1.card : ℝ) - 1))
      else 0
    let W₂ : ℝ := ∑ A : C, ∑ B : C,
      if A ≠ B ∧ Disjoint A.1 B.1 then
        1 / (((A.1.card : ℝ) - 1) * ((B.1.card : ℝ) - 1))
      else 0
    (∑ j : C, hM.eigenvalues j = (C.card : ℝ)) ∧
    (∑ j : C, (hM.eigenvalues j) ^ 2 = (C.card : ℝ) + W₂) ∧
    (dotProduct (fun _ : C => (1 : ℝ)) (M_mat C *ᵥ fun _ : C => (1 : ℝ)) = (C.card : ℝ) - W₁) ∧
    (((r - 1 : ℕ) : ℝ) * W₂ ≤ W₁) := by
  intro hM W₁ W₂
  have hd_ge : ∀ A : C, ((r - 1 : ℕ) : ℝ) ≤ (A.1.card : ℝ) - 1 := by
    intro A
    have h1 : r ≤ A.1.card := hsize A.1 A.2
    have h2 : (r : ℝ) ≤ (A.1.card : ℝ) := by exact_mod_cast h1
    rw [Nat.cast_sub (by omega : 1 ≤ r)]; simp; linarith
  have hd_pos : ∀ A : C, 0 < (A.1.card : ℝ) - 1 := by
    intro A
    have h1 := hd_ge A
    have h2 : (2 : ℝ) ≤ ((r - 1 : ℕ) : ℝ) := by exact_mod_cast (show 2 ≤ r - 1 by omega)
    linarith
  have hdiag1 : ∀ A : C, M_mat C A A = 1 := by
    intro A
    dsimp [M_mat, S_mat]
    rw [if_pos rfl, Real.mul_self_sqrt (hd_pos A).le, div_self (hd_pos A).ne']
  refine ⟨?_, ?_, ?_, ?_⟩
  · have htr : Matrix.trace (M_mat C) = ∑ j : C, hM.eigenvalues j := by
      simpa using hM.trace_eq_sum_eigenvalues
    rw [← htr]
    simp only [Matrix.trace, Matrix.diag, hdiag1, Finset.sum_const, nsmul_eq_mul, mul_one,
      zz20, zz23]
  · rw [← hermitian_sum_sq_entries_eq_sum_sq_eigs hM]
    have hterm : ∀ A B : C, (M_mat C A B) ^ 2 = (if A = B then (1 : ℝ) else 0) +
        (if A ≠ B ∧ Disjoint A.1 B.1 then
          1 / (((A.1.card : ℝ) - 1) * ((B.1.card : ℝ) - 1))
        else 0) := by
      intro A B
      by_cases hAB : A = B
      · subst hAB; rw [hdiag1 A]; simp
      · rw [if_neg hAB, zero_add]
        dsimp [M_mat, S_mat]
        rw [if_neg hAB]
        by_cases hd : Disjoint A.1 B.1
        · rw [if_pos hd, if_pos ⟨hAB, hd⟩]
          simp only [div_pow, neg_sq, one_pow, mul_pow,
            Real.sq_sqrt (hd_pos A).le, Real.sq_sqrt (hd_pos B).le]
        · rw [if_neg hd, if_neg (fun h => hd h.2)]
          simp
    simp_rw [hterm, Finset.sum_add_distrib, Finset.sum_ite_eq, zz2, ite_true,
      Finset.sum_const, nsmul_eq_mul, mul_one, zz20, zz23]
    rfl
  · have hterm : ∀ A B : C, M_mat C A B = (if A = B then (1 : ℝ) else 0) -
        (if A ≠ B ∧ Disjoint A.1 B.1 then
          1 / (Real.sqrt ((A.1.card : ℝ) - 1) * Real.sqrt ((B.1.card : ℝ) - 1))
        else 0) := by
      intro A B
      by_cases hAB : A = B
      · subst hAB; rw [hdiag1 A]; simp
      · rw [if_neg hAB, zero_sub]
        dsimp [M_mat, S_mat]
        rw [if_neg hAB]
        by_cases hd : Disjoint A.1 B.1
        · rw [if_pos hd, if_pos ⟨hAB, hd⟩, neg_div]
        · rw [if_neg hd, if_neg (fun h => hd h.2)]
          simp
    simp only [dotProduct, Matrix.mulVec, one_mul, mul_one, hterm, Finset.sum_sub_distrib,
      Finset.sum_ite_eq, zz2, ite_true, Finset.sum_const, nsmul_eq_mul,
      zz20, zz23]
    rfl
  · dsimp [W₁, W₂]
    rw [Finset.mul_sum]
    refine zz8 fun A _ => ?_
    rw [Finset.mul_sum]
    refine zz8 fun B _ => ?_
    by_cases h : A ≠ B ∧ Disjoint A.1 B.1
    · rw [if_pos h, if_pos h]
      have hc_pos : (0 : ℝ) < ((r - 1 : ℕ) : ℝ) := by exact_mod_cast (show 0 < r - 1 by omega)
      set cr : ℝ := ((r - 1 : ℕ) : ℝ)
      have hAc : cr ≤ (A.1.card : ℝ) - 1 := hd_ge A
      have hBc : cr ≤ (B.1.card : ℝ) - 1 := hd_ge B
      have hsA : 0 < Real.sqrt ((A.1.card : ℝ) - 1) := Real.sqrt_pos.mpr (hd_pos A)
      have hsB : 0 < Real.sqrt ((B.1.card : ℝ) - 1) := Real.sqrt_pos.mpr (hd_pos B)
      have hs_pos : 0 < Real.sqrt ((A.1.card : ℝ) - 1) * Real.sqrt ((B.1.card : ℝ) - 1) :=
        mul_pos hsA hsB
      have hprod_ge : cr ≤ Real.sqrt ((A.1.card : ℝ) - 1) * Real.sqrt ((B.1.card : ℝ) - 1) := by
        have hsq : cr ^ 2 ≤ ((A.1.card : ℝ) - 1) * ((B.1.card : ℝ) - 1) := by nlinarith
        have hsr := Real.sqrt_le_sqrt hsq
        rw [Real.sqrt_sq hc_pos.le, Real.sqrt_mul (hd_pos A).le] at hsr
        exact hsr
      have hden : ((A.1.card : ℝ) - 1) * ((B.1.card : ℝ) - 1) =
          (Real.sqrt ((A.1.card : ℝ) - 1) * Real.sqrt ((B.1.card : ℝ) - 1)) ^ 2 := by
        rw [mul_pow, Real.sq_sqrt (hd_pos A).le, Real.sq_sqrt (hd_pos B).le]
      rw [hden, mul_one_div, div_le_div_iff₀ (sq_pos_of_pos hs_pos) hs_pos]
      nlinarith
    · rw [if_neg h, if_neg h, mul_zero]

private lemma case0_pos_ge {n r : ℕ} (hr : 3 ≤ r) (C : Finset (Finset (Fin n)))
    (hCne : C.Nonempty) (hsize : ∀ A ∈ C, r ≤ A.card)
    (heig_ge0 : ∀ j : C, 0 ≤ (M_mat_isHermitian C).eigenvalues j) :
    (C.card + 1) / 2 ≤ (zz14.filter (fun j : C => 0 < (M_mat_isHermitian C).eigenvalues j)).card := by
  set hM := M_mat_isHermitian C
  set posSet : Finset C := zz14.filter (fun j : C => 0 < hM.eigenvalues j)
  obtain ⟨htr1_all, htr2_all, h1M1, hW2_le⟩ := component_M_identities hr C hsize
  set W₁ : ℝ := ∑ A : C, ∑ B : C,
    if A ≠ B ∧ Disjoint A.1 B.1 then
      1 / (Real.sqrt ((A.1.card : ℝ) - 1) * Real.sqrt ((B.1.card : ℝ) - 1))
    else 0
  set W₂ : ℝ := ∑ A : C, ∑ B : C,
    if A ≠ B ∧ Disjoint A.1 B.1 then
      1 / (((A.1.card : ℝ) - 1) * ((B.1.card : ℝ) - 1))
    else 0
  have hray : 0 ≤ (C.card : ℝ) - W₁ := by
    rw [← h1M1]
    have h := hermitian_quad_ge_of_eigs_ge hM heig_ge0 (fun _ : C => (1 : ℝ))
    simpa using h
  have h2W2 : 2 * W₂ ≤ W₁ := by
    have hcr2 : (2 : ℝ) ≤ ((r - 1 : ℕ) : ℝ) := by exact_mod_cast (show 2 ≤ r - 1 by omega)
    have hW2_nn : 0 ≤ W₂ := Finset.sum_nonneg fun A _ => Finset.sum_nonneg fun B _ => by
      split_ifs
      · have hA : (1 : ℝ) ≤ (A.1.card : ℝ) := by exact_mod_cast (show 1 ≤ A.1.card by have := hsize A.1 A.2; omega)
        have hB : (1 : ℝ) ≤ (B.1.card : ℝ) := by exact_mod_cast (show 1 ≤ B.1.card by have := hsize B.1 B.2; omega)
        exact div_nonneg zero_le_one (mul_nonneg (by linarith) (by linarith))
      · exact le_rfl
    nlinarith
  have htr1 : ∑ j ∈ posSet, hM.eigenvalues j = (C.card : ℝ) := by
    rw [← htr1_all]
    refine Finset.sum_subset (zz19 _) fun j _ hjn => ?_
    simp only [posSet, zz0, zz2, true_and, not_lt] at hjn
    linarith [heig_ge0 j]
  have htr2 : ∑ j ∈ posSet, (hM.eigenvalues j) ^ 2 = (C.card : ℝ) + W₂ := by
    rw [← htr2_all]
    refine Finset.sum_subset (zz19 _) fun j _ hjn => ?_
    simp only [posSet, zz0, zz2, true_and, not_lt] at hjn
    have h0 : hM.eigenvalues j = 0 := le_antisymm hjn (heig_ge0 j)
    simp [h0]
  have hcs := sq_sum_le_card_mul_sum_sq posSet hM.eigenvalues
  rw [htr1, htr2] at hcs
  have hk_pos : (0 : ℝ) < (C.card : ℝ) := by exact_mod_cast Finset.card_pos.mpr hCne
  have h32 : 2 * (C.card : ℝ) ≤ 3 * (posSet.card : ℝ) := by nlinarith
  have h32_nat : 2 * C.card ≤ 3 * posSet.card := by exact_mod_cast h32
  have hk1 : 1 ≤ C.card := Finset.card_pos.mpr hCne
  omega

private lemma case1_disc_ge {n r : ℕ} (hr : 3 ≤ r) (C : Finset (Finset (Fin n)))
    (hsize : ∀ A ∈ C, r ≤ A.card)
    (j₀ : C)
    (hj₀_neg : (M_mat_isHermitian C).eigenvalues j₀ < 0)
    (hother_nn : ∀ j : C, j ≠ j₀ → 0 ≤ (M_mat_isHermitian C).eigenvalues j)
    (hk_ge : 2 * (zz14.filter (fun j : C => 0 < (M_mat_isHermitian C).eigenvalues j)).card + 1 ≤ C.card) :
    2 * r * r - 2 * r ≤ (zz14.filter (fun j : C => 0 < (M_mat_isHermitian C).eigenvalues j)).card := by
  set hM := M_mat_isHermitian C
  set posSet : Finset C := zz14.filter (fun j : C => 0 < hM.eigenvalues j)
  set p : ℕ := posSet.card
  set k : ℕ := C.card
  set μ₁ : ℝ := -hM.eigenvalues j₀
  have hμ₁_pos : 0 < μ₁ := by dsimp [μ₁]; linarith
  obtain ⟨htr1_all, htr2_all, h1M1, hW2_le⟩ := component_M_identities hr C hsize
  set W₁ : ℝ := ∑ A : C, ∑ B : C,
    if A ≠ B ∧ Disjoint A.1 B.1 then
      1 / (Real.sqrt ((A.1.card : ℝ) - 1) * Real.sqrt ((B.1.card : ℝ) - 1))
    else 0
  set W₂ : ℝ := ∑ A : C, ∑ B : C,
    if A ≠ B ∧ Disjoint A.1 B.1 then
      1 / (((A.1.card : ℝ) - 1) * ((B.1.card : ℝ) - 1))
    else 0
  have heig_ge : ∀ j : C, -μ₁ ≤ hM.eigenvalues j := by
    intro j
    by_cases hj : j = j₀
    · subst hj; dsimp [μ₁]; linarith
    · linarith [hother_nn j hj]
  have hray : -μ₁ * (k : ℝ) ≤ (k : ℝ) - W₁ := by
    rw [← h1M1]
    have h := hermitian_quad_ge_of_eigs_ge hM heig_ge (fun _ : C => (1 : ℝ))
    have h11 : dotProduct (fun _ : C => (1 : ℝ)) (fun _ : C => (1 : ℝ)) = (k : ℝ) := by
      simp [dotProduct, k]
    rwa [h11] at h
  have hW1_le : W₁ ≤ (k : ℝ) + (k : ℝ) * μ₁ := by linarith
  have hpos_sub : posSet ⊆ zz14.erase j₀ := by
    intro j hj
    refine zz4.mpr ⟨fun hEq => ?_, zz2 j⟩
    subst hEq
    have := (zz0.mp hj).2
    linarith
  have htr1 : ∑ j ∈ posSet, hM.eigenvalues j = (k : ℝ) + μ₁ := by
    have hsplit : ∑ j : C, hM.eigenvalues j =
        hM.eigenvalues j₀ + ∑ j ∈ zz14.erase j₀, hM.eigenvalues j :=
      (zz15 zz14 hM.eigenvalues (zz2 j₀)).symm
    have heq : ∑ j ∈ zz14.erase j₀, hM.eigenvalues j = ∑ j ∈ posSet, hM.eigenvalues j := by
      symm
      refine Finset.sum_subset hpos_sub fun j hj hjn => ?_
      have hne : j ≠ j₀ := (zz4.mp hj).1
      simp only [posSet, zz0, zz2, true_and, not_lt] at hjn
      linarith [hother_nn j hne]
    rw [heq] at hsplit
    dsimp [μ₁]; linarith
  have htr2 : ∑ j ∈ posSet, (hM.eigenvalues j) ^ 2 = (k : ℝ) + W₂ - μ₁ ^ 2 := by
    have hsplit : ∑ j : C, (hM.eigenvalues j) ^ 2 =
        (hM.eigenvalues j₀) ^ 2 + ∑ j ∈ zz14.erase j₀, (hM.eigenvalues j) ^ 2 :=
      (zz15 zz14 (fun j => (hM.eigenvalues j) ^ 2) (zz2 j₀)).symm
    have heq : ∑ j ∈ zz14.erase j₀, (hM.eigenvalues j) ^ 2 =
        ∑ j ∈ posSet, (hM.eigenvalues j) ^ 2 := by
      symm
      refine Finset.sum_subset hpos_sub fun j hj hjn => ?_
      have hne : j ≠ j₀ := (zz4.mp hj).1
      simp only [posSet, zz0, zz2, true_and, not_lt] at hjn
      have h0 : hM.eigenvalues j = 0 := le_antisymm hjn (hother_nn j hne)
      simp [h0]
    rw [heq] at hsplit
    have hsq : (hM.eigenvalues j₀) ^ 2 = μ₁ ^ 2 := by dsimp [μ₁]; ring
    linarith
  have hp_ge1 : 1 ≤ p := by
    by_contra hp0
    have hpe : posSet = ∅ := Finset.card_eq_zero.mp (by omega)
    rw [hpe, Finset.sum_empty] at htr1
    have hk_nn : (0 : ℝ) ≤ (k : ℝ) := Nat.cast_nonneg k
    linarith
  have hcs := sq_sum_le_card_mul_sum_sq posSet hM.eigenvalues
  rw [htr1, htr2] at hcs
  let c_nat : ℕ := r - 1
  have hc_ge2 : 2 ≤ c_nat := by omega
  let lam : ℝ := (c_nat : ℝ) * μ₁
  have hineq : ((c_nat : ℝ) * k + lam) ^ 2 ≤
      (p : ℝ) * ((c_nat : ℝ) ^ 2 * k + (c_nat : ℝ) * k + (k : ℝ) * lam - lam ^ 2) := by
    have hc_pos : (0 : ℝ) < (c_nat : ℝ) := by exact_mod_cast (show 0 < c_nat by omega)
    have hcs_mul : (c_nat : ℝ) ^ 2 * ((k : ℝ) + μ₁) ^ 2 ≤
        (c_nat : ℝ) ^ 2 * ((p : ℝ) * ((k : ℝ) + W₂ - μ₁ ^ 2)) :=
      mul_le_mul_of_nonneg_left hcs (sq_nonneg _)
    have hw_bound : (c_nat : ℝ) ^ 2 * W₂ ≤ (c_nat : ℝ) * (k : ℝ) + (k : ℝ) * lam := by
      have h1 : (c_nat : ℝ) * ((c_nat : ℝ) * W₂) ≤ (c_nat : ℝ) * W₁ :=
        mul_le_mul_of_nonneg_left hW2_le hc_pos.le
      have h2 : (c_nat : ℝ) * W₁ ≤ (c_nat : ℝ) * ((k : ℝ) + (k : ℝ) * μ₁) :=
        mul_le_mul_of_nonneg_left hW1_le hc_pos.le
      dsimp [lam]; nlinarith
    have hp_nn : (0 : ℝ) ≤ (p : ℝ) := Nat.cast_nonneg p
    have hlhs : ((c_nat : ℝ) * k + lam) ^ 2 = (c_nat : ℝ) ^ 2 * ((k : ℝ) + μ₁) ^ 2 := by
      dsimp [lam]; ring
    have hrhs_diff :
        (p : ℝ) * ((c_nat : ℝ) ^ 2 * k + (c_nat : ℝ) * k + (k : ℝ) * lam - lam ^ 2) -
        (c_nat : ℝ) ^ 2 * ((p : ℝ) * ((k : ℝ) + W₂ - μ₁ ^ 2)) =
        (p : ℝ) * ((c_nat : ℝ) * (k : ℝ) + (k : ℝ) * lam - (c_nat : ℝ) ^ 2 * W₂) := by
      dsimp [lam]; ring
    nlinarith
  have hdisc := spectral_discriminant_bound c_nat p k lam hc_ge2 hp_ge1 hk_ge hineq
  have hc_eq : c_nat + 1 = r := by dsimp [c_nat]; omega
  rw [hc_eq] at hdisc
  have h2rr : 2 * r ≤ 2 * r * r := by nlinarith only [hr]
  have h4eq : 4 * (r - 1) * r = 2 * (2 * r * r - 2 * r) := by
    zify [h2rr, (show 1 ≤ r by omega)]; ring
  dsimp [c_nat] at hdisc
  omega

private lemma gram_identity {n : ℕ} {K : Finset (Finset (Fin n))}
    (hlin : ∀ A ∈ K, ∀ B ∈ K, A ≠ B → (A ∩ B).card ≤ 1)
    {m : ℕ} (V : Fin m → Finset (Finset (Fin n)))
    (hVK : ∀ c, ∀ A ∈ V c, A ∈ K)
    (hV_disj : ∀ c₁ c₂, c₁ ≠ c₂ → Disjoint (V c₁) (V c₂))
    (hV_meet : ∀ c₁ c₂, c₁ ≠ c₂ → ∀ A ∈ V c₁, ∀ B ∈ V c₂, ¬ Disjoint A B)
    (x : (c : Fin m) → V c → ℝ) :
    ∑ i : Fin n, (∑ c : Fin m, ∑ A : V c, x c A * (if i ∈ A.1 then 1 else 0)) ^ 2 =
      (∑ c : Fin m, ∑ A : V c, x c A) ^ 2 +
        ∑ c : Fin m, dotProduct (x c) (S_mat (V c) *ᵥ x c) := by
  have hinter_eq : ∀ (c₁ : Fin m) (A : V c₁) (c₂ : Fin m) (B : V c₂),
      (∑ i : Fin n, (if i ∈ A.1 then (1 : ℝ) else 0) * (if i ∈ B.1 then (1 : ℝ) else 0)) =
        1 + (if h : c₁ = c₂ then S_mat (V c₁) A (h ▸ B) else 0) := by
    intro c₁ A c₂ B
    have hcard_inter :
        (∑ i : Fin n, (if i ∈ A.1 then (1 : ℝ) else 0) * (if i ∈ B.1 then (1 : ℝ) else 0)) =
          ((A.1 ∩ B.1).card : ℝ) := by
      have h1 : ∀ i : Fin n,
          (if i ∈ A.1 then (1 : ℝ) else 0) * (if i ∈ B.1 then (1 : ℝ) else 0) =
            if i ∈ A.1 ∩ B.1 then 1 else 0 := by
        intro i
        by_cases h1 : i ∈ A.1 <;> by_cases h2 : i ∈ B.1 <;> simp [h1, h2]
      simp_rw [h1, Finset.sum_boole, Finset.filter_mem_eq_inter, Finset.univ_inter]
    rw [hcard_inter]
    by_cases hc : c₁ = c₂
    · subst hc
      simp only [dif_pos rfl, S_mat]
      by_cases hAB : A = B
      · subst hAB; simp
      · simp only [hAB, ite_false]
        by_cases hd : Disjoint A.1 B.1
        · simp [hd, Finset.disjoint_iff_inter_eq_empty.mp hd]
        · simp only [hd, ite_false, add_zero]
          have hne : A.1 ≠ B.1 := fun h => hAB (Subtype.ext h)
          have hle1 : (A.1 ∩ B.1).card ≤ 1 := hlin A.1 (hVK c₁ A.1 A.2) B.1 (hVK c₁ B.1 B.2) hne
          have hge1 : 1 ≤ (A.1 ∩ B.1).card :=
            Finset.card_pos.mpr (Finset.not_disjoint_iff_nonempty_inter.mp hd)
          have h1 : (A.1 ∩ B.1).card = 1 := by omega
          simp [h1]
    · simp only [dif_neg hc, add_zero]
      have hne : A.1 ≠ B.1 := fun hEq =>
        zz17.mp (hV_disj c₁ c₂ hc) A.2 (hEq ▸ B.2)
      have hnd : ¬ Disjoint A.1 B.1 := hV_meet c₁ c₂ hc A.1 A.2 B.1 B.2
      have hle1 : (A.1 ∩ B.1).card ≤ 1 := hlin A.1 (hVK c₁ A.1 A.2) B.1 (hVK c₂ B.1 B.2) hne
      have hge1 : 1 ≤ (A.1 ∩ B.1).card :=
        Finset.card_pos.mpr (Finset.not_disjoint_iff_nonempty_inter.mp hnd)
      have h1 : (A.1 ∩ B.1).card = 1 := by omega
      simp [h1]

  let I := Σ c : Fin m, V c
  let xv (p : I) : ℝ := x p.1 p.2
  have hL : ∑ i : Fin n, (∑ c : Fin m, ∑ A : V c, x c A * (if i ∈ A.1 then 1 else 0)) ^ 2 =
      ∑ p : I, ∑ q : I, xv p * xv q *
        (∑ i : Fin n, (if i ∈ p.2.1 then (1 : ℝ) else 0) * (if i ∈ q.2.1 then (1 : ℝ) else 0)) := by
    have hflat : ∀ i : Fin n, (∑ c : Fin m, ∑ A : V c, x c A * (if i ∈ A.1 then 1 else 0)) =
        ∑ p : I, xv p * (if i ∈ p.2.1 then 1 else 0) :=
      fun i => (Fintype.sum_sigma (fun p : I => xv p * (if i ∈ p.2.1 then (1 : ℝ) else 0))).symm
    simp_rw [hflat, sq, Finset.sum_mul, Finset.mul_sum]
    rw [Finset.sum_comm]
    refine zz12 rfl fun p _ => ?_
    rw [Finset.sum_comm]
    refine zz12 rfl fun q _ => ?_
    refine zz12 rfl fun i _ => by ring
  rw [hL]
  have hinner : ∀ p q : I,
      xv p * xv q *
        (∑ i : Fin n, (if i ∈ p.2.1 then (1 : ℝ) else 0) * (if i ∈ q.2.1 then (1 : ℝ) else 0)) =
      xv p * xv q + xv p * xv q * (if h : p.1 = q.1 then S_mat (V p.1) p.2 (h ▸ q.2) else 0) := by
    intro p q
    rw [hinter_eq p.1 p.2 q.1 q.2, mul_add, mul_one]
  simp_rw [hinner, Finset.sum_add_distrib]
  congr 1
  · have hsum_flat : (∑ c : Fin m, ∑ A : V c, x c A) = ∑ p : I, xv p :=
      (Fintype.sum_sigma xv).symm
    rw [hsum_flat, sq, Finset.sum_mul]
    refine zz12 rfl fun p _ => (Finset.mul_sum _ _ _).symm
  · rw [Fintype.sum_sigma]
    refine zz12 rfl fun c₁ _ => ?_
    simp only [dotProduct, Matrix.mulVec, Finset.mul_sum]
    refine zz12 rfl fun A _ => ?_
    rw [Fintype.sum_sigma]
    have hcollapse : ∀ c₂ : Fin m,
        (∑ B : V c₂, xv ⟨c₁, A⟩ * xv ⟨c₂, B⟩ *
          (if h : c₁ = c₂ then S_mat (V c₁) A (h ▸ B) else 0)) =
          if c₂ = c₁ then ∑ B : V c₁, x c₁ A * (S_mat (V c₁) A B * x c₁ B) else 0 := by
      intro c₂
      by_cases hc : c₂ = c₁
      · subst c₂
        simp only [ite_true, ↓reduceDIte, xv]
        refine zz12 rfl fun B _ => by ring
      · have hc' : c₁ ≠ c₂ := Ne.symm hc
        rw [if_neg hc]
        refine Finset.sum_eq_zero fun B _ => ?_
        rw [dif_neg hc', mul_zero]
    rw [zz12 rfl fun c₂ _ => hcollapse c₂]
    rw [Finset.sum_ite_eq' zz14 c₁]
    simp only [zz2, ite_true]

private lemma sum_pos_eigs_le_n {n : ℕ} {K : Finset (Finset (Fin n))}
    (hlin : ∀ A ∈ K, ∀ B ∈ K, A ≠ B → (A ∩ B).card ≤ 1)
    {m : ℕ} (V : Fin m → Finset (Finset (Fin n)))
    (hVK : ∀ c, ∀ A ∈ V c, A ∈ K)
    (hV_disj : ∀ c₁ c₂, c₁ ≠ c₂ → Disjoint (V c₁) (V c₂))
    (hV_meet : ∀ c₁ c₂, c₁ ≠ c₂ → ∀ A ∈ V c₁, ∀ B ∈ V c₂, ¬ Disjoint A B) :
    ∑ c : Fin m, (zz14.filter (fun j : V c => 0 < (M_mat_isHermitian (V c)).eigenvalues j)).card ≤ n := by
  let posSet (c : Fin m) : Finset (V c) :=
    zz14.filter (fun j : V c => 0 < (M_mat_isHermitian (V c)).eigenvalues j)
  let Idx := Σ c : Fin m, {j : V c // j ∈ posSet c}
  let Tvec (idx : Idx) (i : Fin n) : ℝ :=
    ∑ A : V idx.1,
      scaleVec (V idx.1) (⇑((M_mat_isHermitian (V idx.1)).eigenvectorBasis idx.2.1)) A *
        (if i ∈ A.1 then 1 else 0)
  have hli : LinearIndependent ℝ Tvec := by
    rw [Fintype.linearIndependent_iff]
    intro g hrel
    let coeff (c : Fin m) (j : V c) : ℝ :=
      if hj : j ∈ posSet c then g ⟨c, ⟨j, hj⟩⟩ else 0
    let y (c : Fin m) : V c → ℝ :=
      ∑ j : V c, coeff c j • ⇑((M_mat_isHermitian (V c)).eigenvectorBasis j)
    let x (c : Fin m) : V c → ℝ := scaleVec (V c) (y c)
    have hinc_eq : ∀ i : Fin n,
        (∑ c : Fin m, ∑ A : V c, x c A * (if i ∈ A.1 then 1 else 0)) =
          ∑ idx : Idx, g idx * Tvec idx i := by
      intro i
      rw [Fintype.sum_sigma]
      refine zz12 rfl fun c _ => ?_
      simp_rw [Tvec, Finset.mul_sum]
      have hcomm :
          (∑ j : {j : V c // j ∈ posSet c}, ∑ A : V c,
            g ⟨c, j⟩ * (scaleVec (V c) (⇑((M_mat_isHermitian (V c)).eigenvectorBasis j.1)) A *
              (if i ∈ A.1 then 1 else 0))) =
          ∑ A : V c, ∑ j : {j : V c // j ∈ posSet c},
            g ⟨c, j⟩ * (scaleVec (V c) (⇑((M_mat_isHermitian (V c)).eigenvectorBasis j.1)) A *
              (if i ∈ A.1 then 1 else 0)) := Finset.sum_comm
      rw [hcomm]
      refine zz12 rfl fun A _ => ?_
      have hxA : x c A = ∑ j : {j : V c // j ∈ posSet c},
          g ⟨c, j⟩ * scaleVec (V c) (⇑((M_mat_isHermitian (V c)).eigenvectorBasis j.1)) A := by
        dsimp [x, scaleVec, y]
        rw [Finset.sum_apply, Finset.sum_div]
        have hsub_eq : ∑ j : V c, (coeff c j • ⇑((M_mat_isHermitian (V c)).eigenvectorBasis j)) A /
            Real.sqrt ((A.1.card : ℝ) - 1) =
            ∑ j ∈ posSet c, (coeff c j • ⇑((M_mat_isHermitian (V c)).eigenvectorBasis j)) A /
              Real.sqrt ((A.1.card : ℝ) - 1) := by
          symm
          refine Finset.sum_subset (zz19 _) fun j _ hjn => ?_
          simp [coeff, hjn]
        change (∑ j : V c, (coeff c j • ⇑((M_mat_isHermitian (V c)).eigenvectorBasis j)) A /
            Real.sqrt ((A.1.card : ℝ) - 1)) = _
        rw [hsub_eq, ← Finset.sum_coe_sort (posSet c)]
        refine zz12 rfl fun j _ => ?_
        simp only [coeff, j.2, dif_pos, Pi.smul_apply, smul_eq_mul, mul_div_assoc]
      rw [hxA, Finset.sum_mul]
      refine zz12 rfl fun j _ => by ring
    have hinc0 : ∀ i : Fin n, ∑ c : Fin m, ∑ A : V c, x c A * (if i ∈ A.1 then 1 else 0) = 0 := by
      intro i
      rw [hinc_eq i]
      simpa only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, Pi.zero_apply] using congrFun hrel i
    have hgr := gram_identity hlin V hVK hV_disj hV_meet x
    simp only [hinc0, sq, mul_zero, Finset.sum_const_zero] at hgr
    have hsum_quad : ∑ c : Fin m, dotProduct (x c) (S_mat (V c) *ᵥ x c) =
        ∑ c : Fin m, ∑ j : V c, (M_mat_isHermitian (V c)).eigenvalues j * (coeff c j) ^ 2 := by
      refine zz12 rfl fun c _ => ?_
      rw [scaleVec_quad_eq (V c) (y c)]
      exact hermitian_quad_lincomb (M_mat_isHermitian (V c)) (coeff c)
    have hterm_nn : ∀ c : Fin m, ∀ j : V c,
        0 ≤ (M_mat_isHermitian (V c)).eigenvalues j * (coeff c j) ^ 2 := by
      intro c j
      by_cases hj : j ∈ posSet c
      · exact mul_nonneg ((zz0.mp hj).2).le (sq_nonneg _)
      · simp [coeff, hj]
    have hsum0 : ∑ c : Fin m, ∑ j : V c, (M_mat_isHermitian (V c)).eigenvalues j * (coeff c j) ^ 2 = 0 := by
      have hnn : 0 ≤ ∑ c : Fin m, ∑ j : V c, (M_mat_isHermitian (V c)).eigenvalues j * (coeff c j) ^ 2 :=
        Finset.sum_nonneg fun c _ => Finset.sum_nonneg fun j _ => hterm_nn c j
      have hsq : 0 ≤ (∑ c : Fin m, ∑ A : V c, x c A) * (∑ c : Fin m, ∑ A : V c, x c A) :=
        mul_self_nonneg _
      rw [hsum_quad] at hgr
      linarith
    intro idx
    rcases idx with ⟨c, ⟨j, hj⟩⟩
    have hc0 : ∑ j' : V c, (M_mat_isHermitian (V c)).eigenvalues j' * (coeff c j') ^ 2 = 0 :=
      (Finset.sum_eq_zero_iff_of_nonneg fun c' _ =>
        Finset.sum_nonneg fun j' _ => hterm_nn c' j').mp hsum0 c (zz2 c)
    have hj0 : (M_mat_isHermitian (V c)).eigenvalues j * (coeff c j) ^ 2 = 0 :=
      (Finset.sum_eq_zero_iff_of_nonneg fun j' _ => hterm_nn c j').mp hc0 j (zz2 j)
    have heig : 0 < (M_mat_isHermitian (V c)).eigenvalues j := (zz0.mp hj).2
    have hcj0 : coeff c j = 0 := sq_eq_zero_iff.mp ((mul_eq_zero.mp hj0).resolve_left heig.ne')
    simpa [coeff, hj] using hcj0
  have hcard := hli.fintype_card_le_finrank
  simpa only [Idx, Fintype.card_sigma, zz23, Module.finrank_fin_fun] using hcard

private lemma sum_neg_eigs_le_one {n : ℕ} {K : Finset (Finset (Fin n))}
    (hlin : ∀ A ∈ K, ∀ B ∈ K, A ≠ B → (A ∩ B).card ≤ 1)
    {m : ℕ} (V : Fin m → Finset (Finset (Fin n)))
    (hVK : ∀ c, ∀ A ∈ V c, A ∈ K)
    (hV_disj : ∀ c₁ c₂, c₁ ≠ c₂ → Disjoint (V c₁) (V c₂))
    (hV_meet : ∀ c₁ c₂, c₁ ≠ c₂ → ∀ A ∈ V c₁, ∀ B ∈ V c₂, ¬ Disjoint A B) :
    ∑ c : Fin m, (zz14.filter (fun j : V c => (M_mat_isHermitian (V c)).eigenvalues j < 0)).card ≤ 1 := by
  let negSet (c : Fin m) : Finset (V c) :=
    zz14.filter (fun j : V c => (M_mat_isHermitian (V c)).eigenvalues j < 0)
  have hpsd : ∀ x : (c : Fin m) → V c → ℝ,
      0 ≤ (∑ c : Fin m, ∑ A : V c, x c A) ^ 2 +
            ∑ c : Fin m, dotProduct (x c) (S_mat (V c) *ᵥ x c) := by
    intro x
    rw [← gram_identity hlin V hVK hV_disj hV_meet x]
    exact Finset.sum_nonneg fun _ _ => sq_nonneg _
  by_contra hgt1
  push Not at hgt1
  let NegIdx := Σ c : Fin m, {j : V c // j ∈ negSet c}
  have hcard_gt : 1 < Fintype.card NegIdx := by
    have hEq : Fintype.card NegIdx = ∑ c : Fin m, (negSet c).card := by
      simp [NegIdx, Fintype.card_sigma, zz23]
    rw [hEq]
    exact hgt1
  obtain ⟨idx₁, idx₂, hne⟩ := Fintype.exists_pair_of_one_lt_card hcard_gt
  rcases idx₁ with ⟨c₁, ⟨j₁, hj₁⟩⟩
  rcases idx₂ with ⟨c₂, ⟨j₂, hj₂⟩⟩
  have hlam₁ : (M_mat_isHermitian (V c₁)).eigenvalues j₁ < 0 := (zz0.mp hj₁).2
  have hlam₂ : (M_mat_isHermitian (V c₂)).eigenvalues j₂ < 0 := (zz0.mp hj₂).2
  let v₁ : V c₁ → ℝ := scaleVec (V c₁) (⇑((M_mat_isHermitian (V c₁)).eigenvectorBasis j₁))
  let v₂ : V c₂ → ℝ := scaleVec (V c₂) (⇑((M_mat_isHermitian (V c₂)).eigenvectorBasis j₂))
  let s₁ : ℝ := ∑ A : V c₁, v₁ A
  let s₂ : ℝ := ∑ A : V c₂, v₂ A

  have hex_ab : ∃ α β : ℝ, (α ≠ 0 ∨ β ≠ 0) ∧ α * s₁ + β * s₂ = 0 := by
    by_cases hs : s₁ = 0 ∧ s₂ = 0
    · exact ⟨1, 0, Or.inl one_ne_zero, by simp [hs.1, hs.2]⟩
    · refine ⟨s₂, -s₁, ?_, by ring⟩
      by_contra hboth
      push Not at hboth
      exact hs ⟨by linarith, hboth.1⟩
  obtain ⟨α, β, hab, hzero⟩ := hex_ab
  by_cases hc : c₁ = c₂
  · subst hc
    have hjne : j₁ ≠ j₂ := by
      intro hEq; subst hEq; exact hne rfl
    let coeff : V c₁ → ℝ := fun j => (if j = j₁ then α else 0) + (if j = j₂ then β else 0)
    let x : (c : Fin m) → V c → ℝ := fun c =>
      if h : c = c₁ then h ▸ scaleVec (V c₁) (∑ j : V c₁, coeff j • ⇑((M_mat_isHermitian (V c₁)).eigenvectorBasis j)) else 0
    have hvec_eq : scaleVec (V c₁) (∑ j : V c₁, coeff j • ⇑((M_mat_isHermitian (V c₁)).eigenvectorBasis j)) =
        fun A => α * v₁ A + β * v₂ A := by
      ext A
      dsimp [scaleVec, v₁, v₂, coeff]
      rw [Finset.sum_apply]
      simp only [Pi.smul_apply, smul_eq_mul, add_mul, ite_mul, zero_mul,
        Finset.sum_add_distrib, Finset.sum_ite_eq', ite_true, Finset.mem_attach]
      ring
    have hx_sum : ∑ c : Fin m, ∑ A : V c, x c A = 0 := by
      rw [Finset.sum_eq_single c₁ (fun c _ hnc => by simp [x, hnc]) (fun h => (h (zz2 _)).elim)]
      simp only [x, dif_pos rfl, hvec_eq, Finset.sum_add_distrib, ← Finset.mul_sum]
      exact hzero
    have hx_quad : ∑ c : Fin m, dotProduct (x c) (S_mat (V c) *ᵥ x c) < 0 := by
      rw [Finset.sum_eq_single c₁ (fun c _ hnc => by simp [x, hnc]) (fun h => (h (zz2 _)).elim)]
      simp only [x, dif_pos rfl]
      rw [scaleVec_quad_eq, hermitian_quad_lincomb]
      have hterm : ∀ j : V c₁, (M_mat_isHermitian (V c₁)).eigenvalues j * (coeff j) ^ 2 =
          (if j = j₁ then (M_mat_isHermitian (V c₁)).eigenvalues j₁ * α ^ 2 else 0) +
          (if j = j₂ then (M_mat_isHermitian (V c₁)).eigenvalues j₂ * β ^ 2 else 0) := by
        intro j
        by_cases h1 : j = j₁
        · subst h1; simp [coeff, hjne]
        · by_cases h2 : j = j₂
          · subst h2; simp [coeff, h1]
          · simp [coeff, h1, h2]
      simp_rw [hterm, Finset.sum_add_distrib, Finset.sum_ite_eq', zz2, ite_true]
      rcases hab with ha | hb
      · have h1 := mul_neg_of_neg_of_pos hlam₁ (sq_pos_of_ne_zero ha)
        have h2 := mul_nonpos_of_nonpos_of_nonneg hlam₂.le (sq_nonneg β)
        linarith
      · have h1 := mul_nonpos_of_nonpos_of_nonneg hlam₁.le (sq_nonneg α)
        have h2 := mul_neg_of_neg_of_pos hlam₂ (sq_pos_of_ne_zero hb)
        linarith
    have hbad := hpsd x
    rw [hx_sum] at hbad
    linarith
  ·
    let x : (c : Fin m) → V c → ℝ := fun c =>
      if h1 : c = c₁ then h1 ▸ (α • v₁)
      else if h2 : c = c₂ then h2 ▸ (β • v₂)
      else 0
    have hx_sum : ∑ c : Fin m, ∑ A : V c, x c A = 0 := by
      have hterm : ∀ c : Fin m, (∑ A : V c, x c A) =
          (if c = c₁ then α * s₁ else 0) + (if c = c₂ then β * s₂ else 0) := by
        intro c
        by_cases h1 : c = c₁
        · subst h1; simp [x, hc, s₁, ← Finset.mul_sum]
        · by_cases h2 : c = c₂
          · subst h2; simp [x, h1, s₂, ← Finset.mul_sum]
          · simp [x, h1, h2]
      simp_rw [hterm, Finset.sum_add_distrib, Finset.sum_ite_eq', zz2, ite_true]
      exact hzero
    have hquad_v : ∀ (c : Fin m) (j : V c),
        dotProduct (scaleVec (V c) (⇑((M_mat_isHermitian (V c)).eigenvectorBasis j)))
          (S_mat (V c) *ᵥ scaleVec (V c) (⇑((M_mat_isHermitian (V c)).eigenvectorBasis j))) =
        (M_mat_isHermitian (V c)).eigenvalues j := by
      intro c j
      rw [scaleVec_quad_eq, (M_mat_isHermitian (V c)).mulVec_eigenvectorBasis j,
        dotProduct_smul, eigvec_ortho (M_mat_isHermitian (V c)) j j]
      simp
    have hx_quad : ∑ c : Fin m, dotProduct (x c) (S_mat (V c) *ᵥ x c) < 0 := by
      have hterm : ∀ c : Fin m, dotProduct (x c) (S_mat (V c) *ᵥ x c) =
          (if c = c₁ then (M_mat_isHermitian (V c₁)).eigenvalues j₁ * α ^ 2 else 0) +
          (if c = c₂ then (M_mat_isHermitian (V c₂)).eigenvalues j₂ * β ^ 2 else 0) := by
        intro c
        by_cases h1 : c = c₁
        · subst c
          simp only [ite_true, if_neg hc, add_zero, x, dif_pos rfl]
          rw [Matrix.mulVec_smul, smul_dotProduct, dotProduct_smul, hquad_v c₁ j₁]
          simp only [smul_eq_mul]; ring
        · by_cases h2 : c = c₂
          · subst c
            simp only [if_neg h1, ite_true, zero_add, x, dif_neg h1, ↓reduceDIte]
            rw [Matrix.mulVec_smul, smul_dotProduct, dotProduct_smul, hquad_v c₂ j₂]
            simp only [smul_eq_mul]; ring
          · simp [x, h1, h2]
      simp_rw [hterm, Finset.sum_add_distrib, Finset.sum_ite_eq', zz2, ite_true]
      rcases hab with ha | hb
      · have h1 := mul_neg_of_neg_of_pos hlam₁ (sq_pos_of_ne_zero ha)
        have h2 := mul_nonpos_of_nonpos_of_nonneg hlam₂.le (sq_nonneg β)
        linarith
      · have h1 := mul_nonpos_of_nonpos_of_nonneg hlam₁.le (sq_nonneg α)
        have h2 := mul_neg_of_neg_of_pos hlam₂ (sq_pos_of_ne_zero hb)
        linarith
    have hbad := hpsd x
    rw [hx_sum] at hbad
    linarith

private lemma other_component_strictly_pos {n r : ℕ} (hr : 3 ≤ r) {K : Finset (Finset (Fin n))}
    (hsize : ∀ A ∈ K, r ≤ A.card)
    (hlin : ∀ A ∈ K, ∀ B ∈ K, A ≠ B → (A ∩ B).card ≤ 1)
    {m : ℕ} (V : Fin m → Finset (Finset (Fin n)))
    (hVK : ∀ c, ∀ A ∈ V c, A ∈ K)
    (hV_disj : ∀ c₁ c₂, c₁ ≠ c₂ → Disjoint (V c₁) (V c₂))
    (hV_meet : ∀ c₁ c₂, c₁ ≠ c₂ → ∀ A ∈ V c₁, ∀ B ∈ V c₂, ¬ Disjoint A B)
    (c₀ : Fin m) (j₀ : V c₀)
    (hj₀_neg : (M_mat_isHermitian (V c₀)).eigenvalues j₀ < 0)
    (c : Fin m) (hcne : c ≠ c₀)
    (hc_nn : ∀ j : V c, 0 ≤ (M_mat_isHermitian (V c)).eigenvalues j) :
    ∀ j : V c, 0 < (M_mat_isHermitian (V c)).eigenvalues j := by
  have hd_pos : ∀ (c' : Fin m) (A : V c'), 0 < (A.1.card : ℝ) - 1 := by
    intro c' A
    have h1 : (r : ℝ) ≤ (A.1.card : ℝ) := by exact_mod_cast hsize A.1 (hVK c' A.1 A.2)
    have h2 : (3 : ℝ) ≤ (r : ℝ) := by exact_mod_cast hr
    linarith
  have hpsd : ∀ x : (c' : Fin m) → V c' → ℝ,
      0 ≤ (∑ c' : Fin m, ∑ A : V c', x c' A) ^ 2 +
            ∑ c' : Fin m, dotProduct (x c') (S_mat (V c') *ᵥ x c') := by
    intro x
    rw [← gram_identity hlin V hVK hV_disj hV_meet x]
    exact Finset.sum_nonneg fun _ _ => sq_nonneg _
  intro j
  by_contra hle0
  push Not at hle0
  have heq0 : (M_mat_isHermitian (V c)).eigenvalues j = 0 := le_antisymm hle0 (hc_nn j)
  let z : V c → ℝ := scaleVec (V c) (⇑((M_mat_isHermitian (V c)).eigenvectorBasis j))
  let w : V c₀ → ℝ := scaleVec (V c₀) (⇑((M_mat_isHermitian (V c₀)).eigenvectorBasis j₀))
  let az : V c → ℝ := fun A => |z A|
  let aw : V c₀ → ℝ := fun A => |w A|
  have hz_quad : dotProduct z (S_mat (V c) *ᵥ z) = 0 := by
    rw [scaleVec_quad_eq, (M_mat_isHermitian (V c)).mulVec_eigenvectorBasis j, heq0,
      zero_smul, dotProduct_zero]
  have hw_quad : dotProduct w (S_mat (V c₀) *ᵥ w) < 0 := by
    rw [scaleVec_quad_eq, (M_mat_isHermitian (V c₀)).mulVec_eigenvectorBasis j₀,
      dotProduct_smul, eigvec_ortho (M_mat_isHermitian (V c₀)) j₀ j₀]
    simpa using hj₀_neg
  have haz_quad : dotProduct az (S_mat (V c) *ᵥ az) ≤ 0 := (quad_abs_le_S_mat (V c) z).trans hz_quad.le
  have haw_quad : dotProduct aw (S_mat (V c₀) *ᵥ aw) < 0 :=
    lt_of_le_of_lt (quad_abs_le_S_mat (V c₀) w) hw_quad
  have hsum_pos : ∀ (c' : Fin m) (j' : V c'),
      0 < ∑ A : V c', |scaleVec (V c') (⇑((M_mat_isHermitian (V c')).eigenvectorBasis j')) A| := by
    intro c' j'
    have hnz : ∃ A : V c', scaleVec (V c') (⇑((M_mat_isHermitian (V c')).eigenvectorBasis j')) A ≠ 0 := by
      by_contra hall0
      push Not at hall0
      have hortho := eigvec_ortho (M_mat_isHermitian (V c')) j' j'
      have hb0 : ∀ A : V c', ⇑((M_mat_isHermitian (V c')).eigenvectorBasis j') A = 0 := by
        intro A
        have hA := hall0 A
        dsimp [scaleVec] at hA
        exact (div_eq_zero_iff.mp hA).resolve_right (Real.sqrt_pos.mpr (hd_pos c' A)).ne'
      simp [dotProduct, hb0] at hortho
    obtain ⟨A, hA⟩ := hnz
    exact Finset.sum_pos' (fun _ _ => abs_nonneg _) ⟨A, zz2 A, abs_pos.mpr hA⟩
  let Saz : ℝ := ∑ A : V c, az A
  let Saw : ℝ := ∑ A : V c₀, aw A
  have hSaz_pos : 0 < Saz := hsum_pos c j
  let u : (c' : Fin m) → V c' → ℝ := fun c' =>
    if h1 : c' = c₀ then h1 ▸ (Saz • aw)
    else if h2 : c' = c then h2 ▸ ((-Saw) • az)
    else 0
  have hu_sum0 : ∑ c' : Fin m, ∑ A : V c', u c' A = 0 := by
    have hterm : ∀ c' : Fin m, (∑ A : V c', u c' A) =
        (if c' = c₀ then Saz * Saw else 0) + (if c' = c then (-Saw) * Saz else 0) := by
      intro c'
      by_cases h1 : c' = c₀
      · subst c'
        simp only [ite_true, if_neg hcne.symm, add_zero, u, dif_pos rfl, Pi.smul_apply, smul_eq_mul,
          ← Finset.mul_sum]
        rfl
      · by_cases h2 : c' = c
        · subst c'
          simp only [if_neg h1, ite_true, zero_add, u, dif_neg h1, ↓reduceDIte, Pi.smul_apply,
            smul_eq_mul, ← Finset.mul_sum]
          rfl
        · simp [u, h1, h2]
    simp_rw [hterm, Finset.sum_add_distrib, Finset.sum_ite_eq', zz2, ite_true]
    ring
  have hu_quad_neg : ∑ c' : Fin m, dotProduct (u c') (S_mat (V c') *ᵥ u c') < 0 := by
    have hterm : ∀ c' : Fin m, dotProduct (u c') (S_mat (V c') *ᵥ u c') =
        (if c' = c₀ then Saz ^ 2 * dotProduct aw (S_mat (V c₀) *ᵥ aw) else 0) +
        (if c' = c then Saw ^ 2 * dotProduct az (S_mat (V c) *ᵥ az) else 0) := by
      intro c'
      by_cases h1 : c' = c₀
      · subst c'
        simp only [ite_true, if_neg hcne.symm, add_zero, u, dif_pos rfl]
        rw [Matrix.mulVec_smul, smul_dotProduct, dotProduct_smul]
        simp only [smul_eq_mul]; ring
      · by_cases h2 : c' = c
        · subst c'
          simp only [if_neg h1, ite_true, zero_add, u, dif_neg h1, ↓reduceDIte]
          rw [Matrix.mulVec_smul, smul_dotProduct, dotProduct_smul]
          simp only [smul_eq_mul]; ring
        · simp [u, h1, h2]
    simp_rw [hterm, Finset.sum_add_distrib, Finset.sum_ite_eq', zz2, ite_true]
    have h1 := mul_neg_of_pos_of_neg (sq_pos_of_pos hSaz_pos) haw_quad
    have h2 := mul_nonpos_of_nonneg_of_nonpos (sq_nonneg Saw) haz_quad
    linarith
  have hbad := hpsd u
  rw [hu_sum0] at hbad
  linarith

theorem spectral_tutte_berge_bound {n r : ℕ} (K : Finset (Finset (Fin n)))
    (hr : 3 ≤ r)
    (hsize : ∀ A ∈ K, r ≤ A.card)
    (hlin : ∀ A ∈ K, ∀ B ∈ K, A ≠ B → (A ∩ B).card ≤ 1)
    (hK2n : K.card ≤ 2 * n)
    (S : Finset (Finset (Fin n))) (m : ℕ) (V : Fin m → Finset (Finset (Fin n)))
    (hV_ne : ∀ c, (V c).Nonempty)
    (hV_sub : ∀ c, V c ⊆ K \ S)
    (hV_disj : ∀ c₁ c₂, c₁ ≠ c₂ → Disjoint (V c₁) (V c₂))
    (hV_meet : ∀ c₁ c₂, c₁ ≠ c₂ → ∀ A ∈ V c₁, ∀ B ∈ V c₂, ¬ Disjoint A B)
    (hTB : n + 1 ≤ ∑ c : Fin m, ((V c).card + 1) / 2)
    (hSum : ∑ c : Fin m, (V c).card + S.card = K.card) :
    ∃ (c₀ : Fin m) (p : ℕ),
      2 * r * r - 2 * r ≤ p ∧
      (∑ c ∈ zz14.erase c₀, (V c).card) + p ≤ n ∧
      1 ≤ ∑ c ∈ zz14.erase c₀, (V c).card ∧
      2 * p + 1 ≤ (V c₀).card ∧
      n + 1 ≤ ((V c₀).card + 1) / 2 + ∑ c ∈ zz14.erase c₀, (V c).card ∧
      (V c₀).card + (∑ c ∈ zz14.erase c₀, (V c).card) + S.card = K.card := by
  have hVK : ∀ c, ∀ A ∈ V c, A ∈ K := fun c A hA => (zz16.mp (hV_sub c hA)).1
  let posSet (c : Fin m) : Finset (V c) :=
    zz14.filter (fun j : V c => 0 < (M_mat_isHermitian (V c)).eigenvalues j)
  let negSet (c : Fin m) : Finset (V c) :=
    zz14.filter (fun j : V c => (M_mat_isHermitian (V c)).eigenvalues j < 0)
  have hsum_pos_le : ∑ c : Fin m, (posSet c).card ≤ n :=
    sum_pos_eigs_le_n hlin V hVK hV_disj hV_meet
  have hsum_neg_le : ∑ c : Fin m, (negSet c).card ≤ 1 :=
    sum_neg_eigs_le_one hlin V hVK hV_disj hV_meet

  have hex_neg : ∃ c₀ : Fin m, (negSet c₀).card = 1 := by
    by_contra hno
    have hall0 : ∀ c : Fin m, (negSet c).card = 0 := by
      intro c
      have hle : (negSet c).card ≤ 1 :=
        (Finset.single_le_sum (f := fun c' => (negSet c').card)
          (fun _ _ => Nat.zero_le _) (zz2 c)).trans hsum_neg_le
      have hne1 : (negSet c).card ≠ 1 := fun h => hno ⟨c, h⟩
      omega
    have hcontra : n + 1 ≤ n := by
      calc n + 1 ≤ ∑ c : Fin m, ((V c).card + 1) / 2 := hTB
        _ ≤ ∑ c : Fin m, (posSet c).card := by
            refine zz8 fun c _ => case0_pos_ge hr (V c) (hV_ne c)
              (fun A hA => hsize A (hVK c A hA)) fun j => ?_
            by_contra hlt
            push Not at hlt
            have hjmem : j ∈ negSet c := zz0.mpr ⟨zz2 j, hlt⟩
            have hpos := Finset.card_pos.mpr ⟨j, hjmem⟩
            have := hall0 c
            omega
        _ ≤ n := hsum_pos_le
    omega
  obtain ⟨c₀, hc₀_neg1⟩ := hex_neg
  obtain ⟨j₀, hj₀_eq⟩ := Finset.card_eq_one.mp hc₀_neg1
  have hj₀_neg : (M_mat_isHermitian (V c₀)).eigenvalues j₀ < 0 :=
    (zz0.mp (by rw [hj₀_eq]; simp : j₀ ∈ negSet c₀)).2
  have hother_neg0 : ∀ c : Fin m, c ≠ c₀ → (negSet c).card = 0 := by
    intro c hcne
    have htwo : (negSet c₀).card + (negSet c).card ≤ ∑ c' : Fin m, (negSet c').card := by
      have hs := Finset.sum_le_sum_of_subset_of_nonneg (f := fun c' => (negSet c').card)
        (zz19 ({c₀, c} : Finset (Fin m)))
        (fun _ _ _ => Nat.zero_le _)
      rw [Finset.sum_pair hcne.symm] at hs
      exact hs
    omega
  have hother_pos : ∀ c : Fin m, c ≠ c₀ → (posSet c).card = (V c).card := by
    intro c hcne
    have hc_nn : ∀ j : V c, 0 ≤ (M_mat_isHermitian (V c)).eigenvalues j := by
      intro j
      by_contra hlt
      push Not at hlt
      have hjmem : j ∈ negSet c := zz0.mpr ⟨zz2 j, hlt⟩
      have hpos := Finset.card_pos.mpr ⟨j, hjmem⟩
      have := hother_neg0 c hcne
      omega
    have hall := other_component_strictly_pos hr hsize hlin V hVK hV_disj hV_meet c₀ j₀ hj₀_neg c hcne hc_nn
    have hfilt : posSet c = zz14 := by ext j; simp [posSet, hall j]
    rw [hfilt, zz20, zz23]
  let k : ℕ := (V c₀).card
  let R : ℕ := ∑ c ∈ zz14.erase c₀, (V c).card
  let p : ℕ := (posSet c₀).card
  have hRp_le : R + p ≤ n := by
    have hsplit : ∑ c : Fin m, (posSet c).card =
        (posSet c₀).card + ∑ c ∈ zz14.erase c₀, (posSet c).card :=
      (zz15 zz14 (fun c => (posSet c).card) (zz2 c₀)).symm
    have hrest : ∑ c ∈ zz14.erase c₀, (posSet c).card = R :=
      zz12 rfl fun c hc => hother_pos c (zz4.mp hc).1
    dsimp [p]
    omega
  have hkRS : k + R + S.card = K.card := by
    have hsplit : ∑ c : Fin m, (V c).card =
        (V c₀).card + ∑ c ∈ zz14.erase c₀, (V c).card :=
      (zz15 zz14 (fun c => (V c).card) (zz2 c₀)).symm
    dsimp [k, R]
    omega
  have hTB_split : n + 1 ≤ (k + 1) / 2 + R := by
    have hsplit : ∑ c : Fin m, ((V c).card + 1) / 2 =
        ((V c₀).card + 1) / 2 + ∑ c ∈ zz14.erase c₀, ((V c).card + 1) / 2 :=
      (zz15 zz14 (fun c => ((V c).card + 1) / 2) (zz2 c₀)).symm
    have hrest : ∑ c ∈ zz14.erase c₀, ((V c).card + 1) / 2 ≤ R := by
      refine zz8 fun c _ => ?_
      have := Finset.card_pos.mpr (hV_ne c)
      omega
    dsimp [k]
    omega
  have hR_ge1 : 1 ≤ R := by omega
  have hk_ge : 2 * p + 1 ≤ k := by omega
  have hp_ge : 2 * r * r - 2 * r ≤ p := by
    refine case1_disc_ge hr (V c₀) (fun A hA => hsize A (hVK c₀ A hA)) j₀ hj₀_neg ?_ hk_ge
    intro j hjne
    have hnot : j ∉ negSet c₀ := by rw [hj₀_eq]; simp [hjne]
    simp only [negSet, zz0, zz2, true_and, not_lt] at hnot
    exact hnot
  exact ⟨c₀, p, hp_ge, hRp_le, hR_ge1, hk_ge, hTB_split, hkRS⟩

end E19SpectralTB

private theorem criticalMatching {n r : ℕ} (K : Finset (Finset (Fin n)))
    (hr : 3 ≤ r) (hwit : ∃ T ∈ K, T.card = r) (hsize : ∀ A ∈ K, r ≤ A.card)
    (hlin : ∀ A ∈ K, ∀ B ∈ K, A ≠ B → (A ∩ B).card ≤ 1)
    (hcrit : ∀ T ∈ K, n ≤ ((K.erase T).filter fun A => (T ∩ A).Nonempty).card)
    (htri : ¬ ∃ S ⊆ K, S.card = 3 ∧ ∀ A ∈ S, ∀ B ∈ S, A ≠ B → Disjoint A B) :
    ∃ l v : Fin (K.card - n) → Finset (Fin n), (∀ i, l i ∈ K) ∧ (∀ i, v i ∈ K) ∧
      zz11 l ∧ zz11 v ∧ (∀ i j, l i ≠ v j) ∧ ∀ i, Disjoint (l i) (v i) := by
  classical
  have hn : 1 ≤ n := by
    obtain ⟨T, _, hT⟩ := hwit
    have ht := Finset.card_le_univ T
    simp only [Fintype.card_fin] at ht
    omega
  by_cases hKn : K.card ≤ n
  · refine ⟨fun i => (Nat.not_lt_zero i.1 (by have := i.2; omega)).elim,
            fun i => (Nat.not_lt_zero i.1 (by have := i.2; omega)).elim,
            fun i => (Nat.not_lt_zero i.1 (by have := i.2; omega)).elim,
            fun i => (Nat.not_lt_zero i.1 (by have := i.2; omega)).elim,
            fun i => (Nat.not_lt_zero i.1 (by have := i.2; omega)).elim,
            fun i => (Nat.not_lt_zero i.1 (by have := i.2; omega)).elim,
            fun i => (Nat.not_lt_zero i.1 (by have := i.2; omega)).elim,
            fun i => (Nat.not_lt_zero i.1 (by have := i.2; omega)).elim⟩
  · push Not at hKn
    have hcases : n ≤ 2 * r * r - 2 * r ∨ n = 2 * r * r - 2 * r + 1 ∨ (r = 3 ∧ n = 15) := by
      by_cases hgap : r * r + r - 1 ≤ n
      · have hband := E19ThreeStarCutoff.critical_no_tri_upper_bound K hr hgap hwit hsize hlin hcrit htri
        rcases hband with ⟨rfl, hn3⟩ | ⟨_hr4, hn_le⟩
        · rcases hn3 with rfl | rfl | rfl | rfl
          · left; omega
          · left; omega
          · right; left; omega
          · right; right; exact ⟨rfl, rfl⟩
        · by_cases heq : n = 2 * r * r - 2 * r + 1
          · right; left; exact heq
          · left; omega
      · left
        have h₁ := Nat.mul_le_mul_right r hr
        have h₂ : 2 * r * r = 2 * (r * r) := by ring
        omega

    have hK2n : K.card ≤ 2 * n := by
      rcases hcases with hlt | hbd | ⟨hr3, hn15⟩
      · have hp := E19Part3.ordered_pairs_le K zz14 (fun _ _ => zz19 _) hlin
        simp only [zz20, Fintype.card_fin] at hp
        have hlo : K.card * (r * (r - 1)) ≤ ∑ A ∈ K, A.card * (A.card - 1) := by
          calc K.card * (r * (r - 1)) = ∑ _A ∈ K, r * (r - 1) := by simp
            _ ≤ ∑ A ∈ K, A.card * (A.card - 1) := zz8 fun A hA =>
                Nat.mul_le_mul (hsize A hA) (Nat.sub_le_sub_right (hsize A hA) 1)
        have hnr : n - 1 ≤ 2 * (r * (r - 1)) := by
          have h1 : 2 * r ≤ 2 * r * r := by nlinarith only [hr]
          have h2 : 1 ≤ r := by omega
          have h3 : 1 ≤ n := by
            have : 12 ≤ r * r + r := by nlinarith only [hr]
            omega
          zify [h1, h2, h3] at hlt ⊢
          nlinarith only [hlt, hr]
        have hmul : K.card * (r * (r - 1)) ≤ (2 * n) * (r * (r - 1)) := by
          calc K.card * (r * (r - 1)) ≤ n * (n - 1) := hlo.trans hp
            _ ≤ n * (2 * (r * (r - 1))) := zz24 n hnr
            _ = (2 * n) * (r * (r - 1)) := by ring
        have hpos : 0 < r * (r - 1) := Nat.mul_pos (by omega) (by omega)
        exact Nat.le_of_mul_le_mul_right hmul hpos
      · have hp := E19Part3.ordered_pairs_le K zz14 (fun _ _ => zz19 _) hlin
        simp only [zz20, Fintype.card_fin] at hp
        have hlo : K.card * (r * (r - 1)) ≤ ∑ A ∈ K, A.card * (A.card - 1) := by
          calc K.card * (r * (r - 1)) = ∑ _A ∈ K, r * (r - 1) := by simp
            _ ≤ ∑ A ∈ K, A.card * (A.card - 1) := zz8 fun A hA =>
                Nat.mul_le_mul (hsize A hA) (Nat.sub_le_sub_right (hsize A hA) 1)
        have hnr : n - 1 = 2 * (r * (r - 1)) := by
          have h1 : 2 * r ≤ 2 * r * r := by nlinarith only [hr]
          have h2 : 1 ≤ r := by omega
          have h3 : 1 ≤ n := by omega
          zify [h1, h2, h3] at hbd ⊢
          nlinarith only [hbd]
        have hmul : K.card * (r * (r - 1)) ≤ (2 * n) * (r * (r - 1)) := by
          calc K.card * (r * (r - 1)) ≤ n * (n - 1) := hlo.trans hp
            _ = (2 * n) * (r * (r - 1)) := by rw [hnr]; ring
        have hpos : 0 < r * (r - 1) := Nat.mul_pos (by omega) (by omega)
        exact Nat.le_of_mul_le_mul_right hmul hpos
      · subst hr3; subst hn15
        have hle27 : K.card ≤ 27 := by
          refine E19Part3.n15_card_le_27 K hwit hsize hlin htri ?_
          intro T hT hTcard p₁ p₂ p₃ hp₁ hp₂ hp₃ h12 h13 h23 hne
          exact E19ThreeStarCutoff.greedy_three_star_bound (n := 15) (r := 3) (K := K)
            (by omega) hT hTcard hsize hlin htri hp₁ hp₂ hp₃ h12 h13 h23 hne
        omega
    rcases E19TutteBerge.matching_or_component_partition K hKn hK2n with hmatch | htb
    · exact hmatch
    · exfalso
      obtain ⟨S, m, V, hS_sub, hV_ne, hV_sub, hV_union, hV_disj, hV_meet, hTB, hSum⟩ := htb
      obtain ⟨c₀, p, hp_ge, hRp_le, hR_ge1, hk_ge, hTB_split, hkRS⟩ :=
        E19SpectralTB.spectral_tutte_berge_bound K hr hsize hlin hK2n S m V
          hV_ne hV_sub hV_disj hV_meet hTB hSum
      set k := (V c₀).card
      set R := ∑ c ∈ zz14.erase c₀, (V c).card
      rcases hcases with hlt | hbd | ⟨hr3, hn15⟩
      ·
        omega
      ·
        have hR1 : R = 1 := by omega
        have hS0 : S.card = 0 := by omega
        have hKeq : K.card = 2 * n := by omega
        have hSemp : S = ∅ := Finset.card_eq_zero.mp hS0
        have hex_c1 : ∃ c₁ ∈ zz14.erase c₀, 1 ≤ (V c₁).card := by
          by_contra hno
          push Not at hno
          have hR0 : R = 0 := Finset.sum_eq_zero fun c hc => Nat.lt_one_iff.mp (hno c hc)
          omega
        obtain ⟨c₁, hc₁_er, hc₁_pos⟩ := hex_c1
        have hc₁_card : (V c₁).card = 1 := by
          have hle : (V c₁).card ≤ R :=
            Finset.single_le_sum (f := fun c => (V c).card) (fun _ _ => Nat.zero_le _) hc₁_er
          omega
        obtain ⟨A₀, hA₀_eq⟩ := Finset.card_eq_one.mp hc₁_card
        have hA₀_V : A₀ ∈ V c₁ := by rw [hA₀_eq]; simp
        have hA₀_K : A₀ ∈ K := (zz16.mp (hV_sub c₁ hA₀_V)).1
        have hmeet_all : ∀ B ∈ K.erase A₀, (A₀ ∩ B).Nonempty := by
          intro B hBe
          obtain ⟨hBA₀, hBK⟩ := zz4.mp hBe
          have hB_sdiff : B ∈ K \ S := by rw [hSemp, Finset.sdiff_empty]; exact hBK
          rw [← hV_union] at hB_sdiff
          obtain ⟨c₂, _, hB_V⟩ := Finset.mem_biUnion.mp hB_sdiff
          have hc_ne : c₁ ≠ c₂ := by
            intro hEq
            subst hEq
            rw [hA₀_eq] at hB_V
            exact hBA₀ (zz6.mp hB_V)
          exact Finset.not_disjoint_iff_nonempty_inter.mp (hV_meet c₁ c₂ hc_ne A₀ hA₀_V B hB_V)
        exact E19Part3.steiner_boundary_no_universal K hr hbd hKeq hsize hlin hA₀_K hmeet_all
      ·
        subst hr3; subst hn15
        have hK_ge28 : 28 ≤ K.card := by omega
        have hK_le27 : K.card ≤ 27 := by
          refine E19Part3.n15_card_le_27 K hwit hsize hlin htri ?_
          intro T hT hTcard p₁ p₂ p₃ hp₁ hp₂ hp₃ h12 h13 h23 hne
          exact E19ThreeStarCutoff.greedy_three_star_bound (n := 15) (r := 3) (K := K)
            (by omega) hT hTcard hsize hlin htri hp₁ hp₂ hp₃ h12 h13 h23 hne
        omega

open Finset

private theorem critical {n : ℕ} (hn : 0 < n) (H : Finset (Finset (Fin n)))
    (bad : ¬ ∃ c : H → Fin n, ∀ A B : H, A ≠ B →
      (A.val ∩ B.val).Nonempty → c A ≠ c B) :
    ∃ K ⊆ H, K.Nonempty ∧
      (¬ ∃ c : K → Fin n, ∀ A B : K, A ≠ B → (A.val ∩ B.val).Nonempty → c A ≠ c B) ∧
      ∀ T ∈ K, n ≤ ((K.erase T).filter (fun A => (T ∩ A).Nonempty)).card := by
  classical
  let Good (J : Finset (Finset (Fin n))) : Prop :=
    ∃ c : J → Fin n, ∀ A B : J, A ≠ B → (A.val ∩ B.val).Nonempty → c A ≠ c B
  let candidates := H.powerset.filter (fun J => ¬ Good J)
  have hm : H ∈ candidates := mem_filter.mpr ⟨mem_powerset.mpr Subset.rfl, bad⟩
  obtain ⟨K,hK,hmin⟩ := exists_min_image candidates Finset.card ⟨H,hm⟩
  obtain ⟨hsub,hbad⟩ := mem_filter.mp hK
  have neK : K.Nonempty := by
    by_contra! empty
    subst K
    exact hbad ⟨fun A => False.elim (notMem_empty A.val A.property),
      fun A => False.elim (notMem_empty A.val A.property)⟩
  refine ⟨K,mem_powerset.mp hsub,neK,hbad,?_⟩
  intro T hT
  have smaller : Good (K.erase T) := by
    by_contra b
    have hm' : K.erase T ∈ candidates := mem_filter.mpr
      ⟨mem_powerset.mpr (Subset.trans (erase_subset T K) (mem_powerset.mp hsub)), b⟩
    exact (Nat.not_lt_of_ge (hmin _ hm')) (card_erase_lt_of_mem hT)
  obtain ⟨c,hc⟩ := smaller
  let f (A : Finset (Fin n)) : Fin n :=
    if h : A ∈ K.erase T then c ⟨A,h⟩ else ⟨0,hn⟩
  let N := (K.erase T).filter (fun A => (T ∩ A).Nonempty)
  by_contra! few
  have short : (N.image f).card < (univ : Finset (Fin n)).card := by
    simpa using (card_image_le.trans_lt few)
  obtain ⟨z,_,hz⟩ := exists_mem_notMem_of_card_lt_card short
  have fresh (A : Finset (Fin n)) (hA : A ∈ K.erase T) (hi : (T ∩ A).Nonempty) :
      z ≠ f A := by
    intro eq
    exact hz (eq ▸ mem_image_of_mem f (mem_filter.mpr ⟨hA,hi⟩ : A ∈ N))
  apply hbad
  refine ⟨fun A => if A.val = T then z else f A.val, ?_⟩
  intro A B hne hi
  have ne : A.val ≠ B.val := fun h => hne (Subtype.ext h)
  by_cases ha : A.val = T
  · have hb : B.val ≠ T := fun h => ne (ha.trans h.symm)
    simpa only [if_pos ha,if_neg hb] using
      fresh B.val (mem_erase.mpr ⟨hb,B.property⟩) (ha ▸ hi)
  · have ma := mem_erase.mpr ⟨ha,A.property⟩
    by_cases hb : B.val = T
    · have hi' : (T ∩ A.val).Nonempty := by simpa only [← hb,inter_comm] using hi
      simpa only [if_neg ha,if_pos hb] using (fresh A.val ma hi').symm
    · have mb := mem_erase.mpr ⟨hb,B.property⟩
      simpa only [if_neg ha,if_neg hb,f,dif_pos ma,dif_pos mb] using
        hc ⟨A.val,ma⟩ ⟨B.val,mb⟩ (fun eq => ne (congrArg (fun X : K.erase T => X.val) eq)) hi

private theorem pairsFromColors {n t : ℕ} (K : Finset (Finset (Fin n)))
    (f : Finset (Fin n) → Fin n)
    (sep : ∀ A ∈ K, ∀ B ∈ K, A ≠ B → f A = f B → Disjoint A B)
    (tri : ¬ ∃ S ⊆ K, S.card = 3 ∧ ∀ A ∈ S, ∀ B ∈ S, A ≠ B → Disjoint A B)
    (ht : n + t ≤ K.card) :
    ∃ l v : Fin t → Finset (Fin n), (∀ i, l i ∈ K) ∧ (∀ i, v i ∈ K) ∧
      zz11 l ∧ zz11 v ∧ (∀ i j, l i ≠ v j) ∧ ∀ i, Disjoint (l i) (v i) := by
  classical
  let F (z : Fin n) := K.filter fun A => f A = z
  have bound (z : Fin n) : (F z).card ≤ 2 := by
    by_contra! h
    obtain ⟨S,sub,card⟩ := exists_subset_card_eq (show 3 ≤ (F z).card by omega)
    refine tri ⟨S, sub.trans (filter_subset _ _), card, ?_⟩
    intro A ha B hb ne
    obtain ⟨ak, az⟩ := mem_filter.mp (sub ha)
    obtain ⟨bk, bz⟩ := mem_filter.mp (sub hb)
    exact sep A ak B bk ne (az.trans bz.symm)
  let D := univ.filter fun z => 1 < (F z).card
  have sum := card_eq_sum_card_fiberwise (s := K) (t := univ) (f := f) (fun _ _ => mem_univ _)
  have budget : K.card ≤ n + D.card := by
    calc
      K.card = ∑ z, (F z).card := sum
      _ ≤ ∑ z : Fin n, (1 + if 1 < (F z).card then 1 else 0) := by
        refine sum_le_sum fun z _ => ?_
        have hz := bound z
        split_ifs <;> omega
      _ = n + D.card := by simp [sum_add_distrib, D]
  let e : Fin t ↪ D := (Fin.castLEEmb (show t ≤ Fintype.card D by simp only [zz23]; omega)).trans
    (Fintype.equivFin D).symm.toEmbedding
  have pick (i : Fin t) : ∃ A B, A ∈ K ∧ B ∈ K ∧ f A = (e i).val ∧ f B = (e i).val ∧ A ≠ B := by
    obtain ⟨A, ha, B, hb, ne⟩ := one_lt_card.mp (mem_filter.mp (e i).property).2
    obtain ⟨ak, az⟩ := mem_filter.mp ha
    obtain ⟨bk, bz⟩ := mem_filter.mp hb
    exact ⟨A, B, ak, bk, az, bz, ne⟩
  choose l v hl hv cl cv ne using pick
  have idx {i j : Fin t} (h : (e i).val = (e j).val) : i = j := e.injective (Subtype.ext h)
  refine ⟨l,v,hl,hv,fun i j h => idx ((cl i).symm.trans ((congrArg f h).trans (cl j))),
    fun i j h => idx ((cv i).symm.trans ((congrArg f h).trans (cv j))), ?_, ?_⟩
  · intro i j h
    obtain rfl := idx ((cl i).symm.trans ((congrArg f h).trans (cv j)))
    exact ne i h
  · exact fun i => sep _ (hl i) _ (hv i) (ne i) ((cl i).trans (cv i).symm)

theorem Erdos19_erdos_19_R1_H2_R1_H2_R1_H2_R1_H1_case1Proof : OMA.R_Erdos19_erdos_19_R1_H2_R1_H2_R1_H2_R1_H1_R1.H1 := by
  classical
  intro n r m d K hr hd size lin tri count _ maximal
  exfalso
  have hn : 0 < n := by
    obtain ⟨T, hT⟩ := card_pos.mp (show 0 < K.card by omega)
    have h₁ := size T hT
    have h₂ := card_le_univ T
    simp only [Fintype.card_fin] at h₂
    omega
  have colors : ∃ c : K → Fin n, ∀ A B : K, A ≠ B → (A.val ∩ B.val).Nonempty → c A ≠ c B := by
    by_contra fail
    obtain ⟨J, sub, nonempty, bad, deg⟩ := critical hn K fail
    obtain ⟨T, hT, least⟩ := exists_min_image J Finset.card nonempty
    have minsize := size T (sub hT)
    have noThree : ¬ ∃ S ⊆ J, S.card = 3 ∧ ∀ A ∈ S, ∀ B ∈ S, A ≠ B → Disjoint A B := by
      rintro ⟨S, hS, rest⟩
      exact tri ⟨S, hS.trans sub, rest⟩
    obtain ⟨l,v,hl,hv,il,iv,apart,dis⟩ :=
      criticalMatching J (hr.trans minsize) ⟨T,hT,rfl⟩ least
        (fun A ha B hb => lin A (sub ha) B (sub hb)) deg noThree
    exact bad (E19PairColor.color_of_pairs J l v hl hv il iv apart dis (by omega))
  obtain ⟨c,hc⟩ := colors
  let f (A : Finset (Fin n)) := if h : A ∈ K then c ⟨A,h⟩ else ⟨0,hn⟩
  apply maximal (pairsFromColors K f ?_ tri (by omega))
  intro A ha B hb ne eq
  by_contra h
  have hne : (⟨A,ha⟩ : K) ≠ ⟨B,hb⟩ := fun e => ne (congrArg Subtype.val e)
  exact hc ⟨A,ha⟩ ⟨B,hb⟩ hne (not_disjoint_iff_nonempty_inter.mp h) (by simpa [f,ha,hb] using eq)

end OMACombCase1

namespace OMACombCase2

namespace E19ThreeStarCutoff

open Finset
open scoped Classical

def Star {n : ℕ} (K : Finset (Finset (Fin n))) (T : Finset (Fin n)) (p : Fin n) :
    Finset (Finset (Fin n)) :=
  (K.erase T).filter (fun A => p ∈ A)

private lemma star_erase_subset_compl {n : ℕ} {K : Finset (Finset (Fin n))} {T A : Finset (Fin n)}
    (hT : T ∈ K) (hlin : ∀ X ∈ K, ∀ Y ∈ K, X ≠ Y → (X ∩ Y).card ≤ 1)
    {p : Fin n} (hpT : p ∈ T) (hA : A ∈ Star K T p) :
    A.erase p ⊆ zz14 \ T := by
  obtain ⟨hAe, hpA⟩ := zz0.mp hA
  obtain ⟨hAT, hAK⟩ := zz4.mp hAe
  intro q hq
  obtain ⟨hqp, hqA⟩ := zz4.mp hq
  refine zz16.mpr ⟨zz2 q, ?_⟩
  intro hqT
  have hsub : ({p, q} : Finset (Fin n)) ⊆ T ∩ A := by
    intro z hz
    simp only [zz9, zz6] at hz
    rcases hz with rfl | rfl
    · exact zz3.mpr ⟨hpT, hpA⟩
    · exact zz3.mpr ⟨hqT, hqA⟩
  have h2 : 2 ≤ (T ∩ A).card := by
    have hpair : ({p, q} : Finset (Fin n)).card = 2 := zz13 (Ne.symm hqp)
    exact hpair ▸ zz5 hsub
  have := hlin T hT A hAK hAT.symm
  omega

private lemma star_sum_budget {n r : ℕ} {K : Finset (Finset (Fin n))} {T : Finset (Fin n)}
    (hT : T ∈ K) (hTcard : T.card = r)
    (hlin : ∀ X ∈ K, ∀ Y ∈ K, X ≠ Y → (X ∩ Y).card ≤ 1)
    {p : Fin n} (hpT : p ∈ T) :
    ∑ A ∈ Star K T p, (A.card - 1) ≤ n - r := by
  have hpw : ((Star K T p : Set (Finset (Fin n)))).PairwiseDisjoint (fun A => A.erase p) := by
    intro A hA B hB hAB
    have hAK : A ∈ K := zz1 (zz0.mp hA).1
    have hBK : B ∈ K := zz1 (zz0.mp hB).1
    have hpA : p ∈ A := (zz0.mp hA).2
    have hpB : p ∈ B := (zz0.mp hB).2
    change Disjoint (A.erase p) (B.erase p)
    rw [zz17]
    intro q hqA hqB
    obtain ⟨hqp, hqA'⟩ := zz4.mp hqA
    obtain ⟨_, hqB'⟩ := zz4.mp hqB
    have hsub : ({p, q} : Finset (Fin n)) ⊆ A ∩ B := by
      intro z hz
      simp only [zz9, zz6] at hz
      rcases hz with rfl | rfl
      · exact zz3.mpr ⟨hpA, hpB⟩
      · exact zz3.mpr ⟨hqA', hqB'⟩
    have h2 : 2 ≤ (A ∩ B).card := by
      have hpair : ({p, q} : Finset (Fin n)).card = 2 := zz13 (Ne.symm hqp)
      exact hpair ▸ zz5 hsub
    have := hlin A hAK B hBK hAB
    omega
  have hsub : (Star K T p).biUnion (fun A => A.erase p) ⊆ zz14 \ T := by
    intro q hq
    obtain ⟨A, hA, hqA⟩ := Finset.mem_biUnion.mp hq
    exact star_erase_subset_compl hT hlin hpT hA hqA
  have hcard : (zz14 \ T).card = n - r := by
    rw [zz18 (zz19 T), zz20,
      Fintype.card_fin, hTcard]
  calc ∑ A ∈ Star K T p, (A.card - 1)
      = ∑ A ∈ Star K T p, (A.erase p).card := by
        refine zz12 rfl fun A hA => ?_
        exact (zz7 (zz0.mp hA).2).symm
    _ = ((Star K T p).biUnion (fun A => A.erase p)).card := (zz21 hpw).symm
    _ ≤ (zz14 \ T).card := zz5 hsub
    _ = n - r := hcard

private lemma star_card_mul_le {n r : ℕ} {K : Finset (Finset (Fin n))} {T : Finset (Fin n)}
    (hT : T ∈ K) (hTcard : T.card = r)
    (hsize : ∀ A ∈ K, r ≤ A.card)
    (hlin : ∀ X ∈ K, ∀ Y ∈ K, X ≠ Y → (X ∩ Y).card ≤ 1)
    {p : Fin n} (hpT : p ∈ T) :
    (Star K T p).card * (r - 1) ≤ n - r := by
  calc (Star K T p).card * (r - 1)
      = ∑ _A ∈ Star K T p, (r - 1) := by simp
    _ ≤ ∑ A ∈ Star K T p, (A.card - 1) := by
        refine zz8 fun A hA => ?_
        have hAK : A ∈ K := zz1 (zz0.mp hA).1
        have := hsize A hAK
        omega
    _ ≤ n - r := star_sum_budget hT hTcard hlin hpT

private lemma star_hit_le_card_sub_one {n : ℕ} {K : Finset (Finset (Fin n))} {T A : Finset (Fin n)}
    (hT : T ∈ K) (hlin : ∀ X ∈ K, ∀ Y ∈ K, X ≠ Y → (X ∩ Y).card ≤ 1)
    {x y : Fin n} (hxT : x ∈ T) (hyT : y ∈ T) (hxy : x ≠ y) (hA : A ∈ Star K T x) :
    ((Star K T y).filter (fun B => (A ∩ B).Nonempty)).card ≤ A.card - 1 := by
  let H := (Star K T y).filter (fun B => (A ∩ B).Nonempty)
  have hsubA : A.erase x ⊆ zz14 \ T := star_erase_subset_compl hT hlin hxT hA
  have hxA : x ∈ A := (zz0.mp hA).2
  have hwitness : ∀ B ∈ H, ∃ q ∈ A.erase x, q ∈ B := by
    intro B hB
    obtain ⟨hBy, q, hq⟩ := zz0.mp hB
    obtain ⟨hqA, hqB⟩ := zz3.mp hq
    have hqx : q ≠ x := by
      intro hq_eq
      subst q
      have hsub : ({x, y} : Finset (Fin n)) ⊆ T ∩ B := by
        intro z hz
        simp only [zz9, zz6] at hz
        rcases hz with rfl | rfl
        · exact zz3.mpr ⟨hxT, hqB⟩
        · exact zz3.mpr ⟨hyT, (zz0.mp hBy).2⟩
      have h2 : 2 ≤ (T ∩ B).card := by
        have hpair : ({x, y} : Finset (Fin n)).card = 2 := zz13 hxy
        exact hpair ▸ zz5 hsub
      obtain ⟨hBT, hBK⟩ := zz4.mp (zz0.mp hBy).1
      have := hlin T hT B hBK hBT.symm
      omega
    exact ⟨q, zz4.mpr ⟨hqx, hqA⟩, hqB⟩
  let f : Finset (Fin n) → Fin n := fun B =>
    if h : B ∈ H then (hwitness B h).choose else x
  have hf_mem : ∀ B ∈ H, f B ∈ A.erase x := by
    intro B hB
    simp only [f, dif_pos hB]
    exact (hwitness B hB).choose_spec.1
  have hf_inB : ∀ B ∈ H, f B ∈ B := by
    intro B hB
    simp only [f, dif_pos hB]
    exact (hwitness B hB).choose_spec.2
  have hf_inj : Set.InjOn f (H : Set (Finset (Fin n))) := by
    intro B₁ hB₁ B₂ hB₂ hEq
    by_contra hne
    have hB₁y : B₁ ∈ Star K T y := (zz0.mp hB₁).1
    have hB₂y : B₂ ∈ Star K T y := (zz0.mp hB₂).1
    have hB₁K : B₁ ∈ K := zz1 (zz0.mp hB₁y).1
    have hB₂K : B₂ ∈ K := zz1 (zz0.mp hB₂y).1
    have hyB₁ : y ∈ B₁ := (zz0.mp hB₁y).2
    have hyB₂ : y ∈ B₂ := (zz0.mp hB₂y).2
    have hq_notT : f B₁ ∉ T := (zz16.mp (hsubA (hf_mem B₁ hB₁))).2
    have hqy : f B₁ ≠ y := fun h => hq_notT (h ▸ hyT)
    have hqB₂ : f B₁ ∈ B₂ := hEq ▸ hf_inB B₂ hB₂
    have hsub : ({y, f B₁} : Finset (Fin n)) ⊆ B₁ ∩ B₂ := by
      intro z hz
      simp only [zz9, zz6] at hz
      rcases hz with rfl | rfl
      · exact zz3.mpr ⟨hyB₁, hyB₂⟩
      · exact zz3.mpr ⟨hf_inB B₁ hB₁, hqB₂⟩
    have h2 : 2 ≤ (B₁ ∩ B₂).card := by
      have hpair : ({y, f B₁} : Finset (Fin n)).card = 2 := zz13 hqy.symm
      exact hpair ▸ zz5 hsub
    have := hlin B₁ hB₁K B₂ hB₂K hne
    omega
  calc H.card
      = (H.image f).card := (Finset.card_image_of_injOn hf_inj).symm
    _ ≤ (A.erase x).card := zz5 (Finset.image_subset_iff.mpr hf_mem)
    _ = A.card - 1 := zz7 hxA

lemma greedy_three_star_bound {n r : ℕ} {K : Finset (Finset (Fin n))} {T : Finset (Fin n)}
    (hr : 2 ≤ r) (hT : T ∈ K) (hTcard : T.card = r)
    (hsize : ∀ A ∈ K, r ≤ A.card)
    (hlin : ∀ X ∈ K, ∀ Y ∈ K, X ≠ Y → (X ∩ Y).card ≤ 1)
    (htri : ¬ ∃ S ⊆ K, S.card = 3 ∧ ∀ A ∈ S, ∀ B ∈ S, A ≠ B → Disjoint A B)
    {x y z : Fin n} (hxT : x ∈ T) (hyT : y ∈ T) (hzT : z ∈ T)
    (hxy : x ≠ y) (hxz : x ≠ z) (hyz : y ≠ z)
    (hxne : (Star K T x).Nonempty) :
    ∃ a : ℕ, r - 1 ≤ a ∧ (Star K T x).card * a ≤ n - r ∧
      (a < (Star K T y).card →
        ((Star K T y).card - a) * ((Star K T z).card - a) + a * (r - 1) ≤ n - r) := by
  obtain ⟨A, hA, hAmin⟩ := Finset.exists_min_image (Star K T x) Finset.card hxne
  let a := A.card - 1
  have hAK : A ∈ K := zz1 (zz0.mp hA).1
  have ha_ge : r - 1 ≤ a := by have := hsize A hAK; omega
  have ha_bud : (Star K T x).card * a ≤ n - r := by
    calc (Star K T x).card * a
        = ∑ _E ∈ Star K T x, a := by simp
      _ ≤ ∑ E ∈ Star K T x, (E.card - 1) := by
          refine zz8 fun E hE => ?_
          have := hAmin E hE; omega
      _ ≤ n - r := star_sum_budget hT hTcard hlin hxT
  refine ⟨a, ha_ge, ha_bud, ?_⟩
  intro hay
  let H₂ := (Star K T y).filter (fun B => (A ∩ B).Nonempty)
  let F₂ := (Star K T y).filter (fun B => ¬ (A ∩ B).Nonempty)
  have hpart₂ : H₂.card + F₂.card = (Star K T y).card :=
    Finset.card_filter_add_card_filter_not _
  have hH₂_le : H₂.card ≤ a := star_hit_le_card_sub_one hT hlin hxT hyT hxy hA
  have hF₂_ne : F₂.Nonempty := Finset.card_pos.mp (by omega)
  obtain ⟨B, hB, hBmin⟩ := Finset.exists_min_image F₂ Finset.card hF₂_ne
  have hBy : B ∈ Star K T y := (zz0.mp hB).1
  have hBK : B ∈ K := zz1 (zz0.mp hBy).1
  have hAB_disj : Disjoint A B :=
    Finset.disjoint_iff_inter_eq_empty.mpr
      (Finset.not_nonempty_iff_eq_empty.mp (zz0.mp hB).2)
  let b := B.card - 1
  have hb_ge : r - 1 ≤ b := by have := hsize B hBK; omega
  have hbud_y : F₂.card * b + H₂.card * (r - 1) ≤ n - r := by
    have hdisjHF : Disjoint H₂ F₂ := Finset.disjoint_filter.mpr fun _ _ h1 h2 => h2 h1
    have hunionHF : H₂ ∪ F₂ = Star K T y := by
      ext E
      simp only [H₂, F₂, Finset.mem_union, zz0]
      tauto
    have hsumF : F₂.card * b ≤ ∑ E ∈ F₂, (E.card - 1) := by
      calc F₂.card * b = ∑ _E ∈ F₂, b := by simp
        _ ≤ ∑ E ∈ F₂, (E.card - 1) := zz8 fun E hE => by
            have := hBmin E hE; omega
    have hsumH : H₂.card * (r - 1) ≤ ∑ E ∈ H₂, (E.card - 1) := by
      calc H₂.card * (r - 1) = ∑ _E ∈ H₂, (r - 1) := by simp
        _ ≤ ∑ E ∈ H₂, (E.card - 1) := zz8 fun E hE => by
            have hEK : E ∈ K := zz1 (zz0.mp (zz0.mp hE).1).1
            have := hsize E hEK; omega
    have htot := star_sum_budget hT hTcard hlin hyT
    rw [← hunionHF, Finset.sum_union hdisjHF] at htot
    omega
  have hbud_ab : ((Star K T y).card - a) * b + a * (r - 1) ≤ n - r := by
    have hsplit : F₂.card = ((Star K T y).card - a) + (a - H₂.card) := by omega
    have hmono : (a - H₂.card) * (r - 1) ≤ (a - H₂.card) * b :=
      zz24 (a - H₂.card) hb_ge
    have hmul : F₂.card * b = ((Star K T y).card - a) * b + (a - H₂.card) * b := by
      rw [hsplit, Nat.add_mul]
    have ha_split : a * (r - 1) = (a - H₂.card) * (r - 1) + H₂.card * (r - 1) := by
      rw [← Nat.add_mul, Nat.sub_add_cancel hH₂_le]
    omega
  have hz_le : (Star K T z).card ≤ a + b := by
    by_contra hbig_z
    push Not at hbig_z
    let H₃A := (Star K T z).filter (fun C => (A ∩ C).Nonempty)
    let H₃B := (Star K T z).filter (fun C => (B ∩ C).Nonempty)
    have hH₃A : H₃A.card ≤ a := star_hit_le_card_sub_one hT hlin hxT hzT hxz hA
    have hH₃B : H₃B.card ≤ b := star_hit_le_card_sub_one hT hlin hyT hzT hyz hBy
    have hU_le : (H₃A ∪ H₃B).card ≤ a + b := (Finset.card_union_le H₃A H₃B).trans (by omega)
    have hsubU : H₃A ∪ H₃B ⊆ Star K T z :=
      Finset.union_subset (Finset.filter_subset _ _) (Finset.filter_subset _ _)
    have hsdiff_pos : 0 < (Star K T z \ (H₃A ∪ H₃B)).card := by
      rw [zz18 hsubU]
      omega
    obtain ⟨C, hC⟩ := Finset.card_pos.mp hsdiff_pos
    obtain ⟨hCz, hCnot⟩ := zz16.mp hC
    have hCK : C ∈ K := zz1 (zz0.mp hCz).1
    have hAC_disj : Disjoint A C := by
      rw [Finset.disjoint_iff_inter_eq_empty]
      by_contra hne
      have hne' : (A ∩ C).Nonempty := Finset.nonempty_iff_ne_empty.mpr hne
      exact hCnot (Finset.mem_union_left _ (zz0.mpr ⟨hCz, hne'⟩))
    have hBC_disj : Disjoint B C := by
      rw [Finset.disjoint_iff_inter_eq_empty]
      by_contra hne
      have hne' : (B ∩ C).Nonempty := Finset.nonempty_iff_ne_empty.mpr hne
      exact hCnot (Finset.mem_union_right _ (zz0.mpr ⟨hCz, hne'⟩))
    have hne_self : ∀ E ∈ K, ¬ Disjoint E E := fun E hE hd => by
      have he : E = ∅ := disjoint_self.mp hd
      have := hsize E hE
      rw [he, Finset.card_empty] at this
      omega
    have hAB_ne : A ≠ B := fun h => hne_self A hAK (h ▸ hAB_disj)
    have hAC_ne : A ≠ C := fun h => hne_self A hAK (h ▸ hAC_disj)
    have hBC_ne : B ≠ C := fun h => hne_self B hBK (h ▸ hBC_disj)
    apply htri
    refine ⟨{A, B, C}, ?_, ?_, ?_⟩
    · intro Z hZ
      simp only [zz9, zz6] at hZ
      rcases hZ with rfl | rfl | rfl <;> assumption
    · rw [Finset.card_insert_of_notMem (by simp [hAB_ne, hAC_ne]), zz13 hBC_ne]
    · intro X hX Y hY hXY
      simp only [zz9, zz6] at hX hY
      rcases hX with rfl | rfl | rfl <;> rcases hY with rfl | rfl | rfl
      · exact (hXY rfl).elim
      · exact hAB_disj
      · exact hAC_disj
      · exact hAB_disj.symm
      · exact (hXY rfl).elim
      · exact hBC_disj
      · exact hAC_disj.symm
      · exact hBC_disj.symm
      · exact (hXY rfl).elim
  have hsub_le : (Star K T z).card - a ≤ b := by omega
  have hmul_le : ((Star K T y).card - a) * ((Star K T z).card - a) ≤ ((Star K T y).card - a) * b :=
    zz24 _ hsub_le
  omega

private lemma arith_r3 (n e₁ e₂ e₃ a₁ a₃ : ℕ)
    (hgap : 11 ≤ n)
    (he₂₁ : e₂ ≤ e₁) (he₃₂ : e₃ ≤ e₂)
    (hsum : n ≤ e₁ + e₂ + e₃)
    (he₁_cap : e₁ * 2 ≤ n - 3) (he₂_cap : e₂ * 2 ≤ n - 3)
    (ha₁_ge : 2 ≤ a₁) (ha₁_bud : e₁ * a₁ ≤ n - 3)
    (hfwd : a₁ < e₂ → (e₂ - a₁) * (e₃ - a₁) + a₁ * 2 ≤ n - 3)
    (ha₃_ge : 2 ≤ a₃) (ha₃_bud : e₃ * a₃ ≤ n - 3)
    (hbwd : a₃ < e₂ → (e₂ - a₃) * (e₁ - a₃) + a₃ * 2 ≤ n - 3) :
    n = 11 ∨ n = 12 ∨ n = 13 ∨ n = 15 := by
  have ha₁_eq : a₁ = 2 := by
    by_contra hne
    have hge : 3 ≤ a₁ := by omega
    have h1 : 3 * e₁ ≤ e₁ * a₁ := by rw [Nat.mul_comm]; exact zz24 e₁ hge
    omega
  subst ha₁_eq
  by_cases h15 : n ≤ 15
  · by_cases h14 : n = 14
    · subst h14
      exfalso
      have he1 : e₁ = 5 := by omega
      have he2 : e₂ = 5 := by omega
      have he3_cases : e₃ = 4 ∨ e₃ = 5 := by omega
      rcases he3_cases with he3 | he3
      · have ha3_le : 4 * a₃ ≤ 11 := by rw [← he3]; exact ha₃_bud
        have ha3 : a₃ = 2 := by omega
        have hb := hbwd (by omega)
        rw [he1, he2, ha3] at hb
        omega
      · have hf := hfwd (by omega)
        rw [he2, he3] at hf
        omega
    · omega
  · exfalso
    have hn16 : 16 ≤ n := by omega
    have he₃_ge3 : 3 ≤ e₃ := by omega
    by_cases he3_3 : e₃ = 3
    · subst he3_3
      have he12 : 2 * e₁ = n - 3 ∧ 2 * e₂ = n - 3 := by omega
      have ha3_le : 3 * a₃ ≤ n - 3 := by omega
      have ha3_lt : a₃ < e₂ := by omega
      have hb := hbwd ha3_lt
      have he1_sub : 3 ≤ e₁ - a₃ := by omega
      have hmul : (e₂ - a₃) * 3 ≤ (e₂ - a₃) * (e₁ - a₃) := zz24 _ he1_sub
      omega
    · by_cases he3_4 : e₃ = 4
      · subst he3_4
        have ha3_le : 4 * a₃ ≤ n - 3 := by omega
        have ha3_lt : a₃ < e₂ := by omega
        have hb := hbwd ha3_lt
        have he1_sub : 3 ≤ e₁ - a₃ := by omega
        have hmul : (e₂ - a₃) * 3 ≤ (e₂ - a₃) * (e₁ - a₃) := zz24 _ he1_sub
        omega
      · by_cases he3_5 : e₃ = 5
        · subst he3_5
          have hf := hfwd (by omega)
          by_cases hn20 : 20 ≤ n
          · omega
          · have ha3_le : 5 * a₃ ≤ n - 3 := by omega
            have ha3_ub : a₃ ≤ 3 := by omega
            have ha3_lt : a₃ < e₂ := by omega
            have hb := hbwd ha3_lt
            have he2_ub : e₂ ≤ 6 := by omega
            interval_cases e₂ <;> interval_cases a₃ <;> omega
        · have he3_6 : 6 ≤ e₃ := by omega
          have hf := hfwd (by omega)
          have hu : (4 : ℤ) ≤ (e₂ : ℤ) - 2 := by omega
          have hv : (4 : ℤ) ≤ (e₃ : ℤ) - 2 := by omega
          have huv : (n : ℤ) - 5 ≤ 2 * (((e₂ : ℤ) - 2) + ((e₃ : ℤ) - 2)) := by omega
          have hfZ : ((e₂ : ℤ) - 2) * ((e₃ : ℤ) - 2) + 4 ≤ (n : ℤ) - 3 := by
            zify [show 2 ≤ e₂ by omega, show 2 ≤ e₃ by omega, show 3 ≤ n by omega] at hf
            linarith
          nlinarith only [hu, hv, huv, hfZ]

private lemma arith_r4_caseA (n r e₁ e₂ e₃ : ℕ)
    (hrZ : (4 : ℤ) ≤ r) (hnZ : 2 * (r : ℤ) ^ 2 - 2 * (r : ℤ) + 2 ≤ (n : ℤ))
    (he₁_capZ : (e₁ : ℤ) * ((r : ℤ) - 1) ≤ (n : ℤ) - r)
    (hsumZ : (n : ℤ) ≤ (e₁ : ℤ) + e₂ + ((r : ℤ) - 2) * e₃)
    (he₃₂Z : (e₃ : ℤ) ≤ e₂)
    (hfZ : ((e₂ : ℤ) - ((r : ℤ) - 1)) * ((e₃ : ℤ) - ((r : ℤ) - 1)) + ((r : ℤ) - 1) ^ 2 ≤ (n : ℤ) - r)
    (hA : 2 * r ≤ e₃) : False := by
  set u : ℤ := (e₂ : ℤ) - ((r : ℤ) - 1)
  set v : ℤ := (e₃ : ℤ) - ((r : ℤ) - 1)
  have hv_ge : (r : ℤ) + 1 ≤ v := by omega
  have hu_nonneg : 0 ≤ u := by omega
  have he₂_low : ((r : ℤ) - 1) ^ 2 * (e₂ : ℤ) ≥ ((r : ℤ) - 2) * (n : ℤ) + (r : ℤ) := by
    have h1 : (n : ℤ) ≤ (e₁ : ℤ) + ((r : ℤ) - 1) * e₂ := by nlinarith only [hsumZ, he₃₂Z, hrZ]
    nlinarith only [h1, he₁_capZ, hrZ]
  have hu_id : ((r : ℤ) - 1) ^ 2 * u =
      ((r : ℤ) - 1) ^ 2 * (e₂ : ℤ) - ((r : ℤ) - 1) ^ 3 := by ring
  have hu_low : ((r : ℤ) - 1) ^ 2 * u ≥
      ((r : ℤ) - 2) * (n : ℤ) + (r : ℤ) - ((r : ℤ) - 1) ^ 3 := by linarith [he₂_low, hu_id]
  have hmul_uv : ((r : ℤ) - 1) ^ 2 * (u * v) ≥
      ((r : ℤ) + 1) * (((r : ℤ) - 2) * (n : ℤ) + (r : ℤ) - ((r : ℤ) - 1) ^ 3) := by
    have hnn : 0 ≤ ((r : ℤ) - 1) ^ 2 * u := by nlinarith only [hu_nonneg, hrZ]
    have h1 : ((r : ℤ) - 1) ^ 2 * u * ((r : ℤ) + 1) ≤ ((r : ℤ) - 1) ^ 2 * u * v := by
      nlinarith only [hnn, hv_ge]
    have h2 : ((r : ℤ) + 1) * (((r : ℤ) - 2) * (n : ℤ) + (r : ℤ) - ((r : ℤ) - 1) ^ 3) ≤
        ((r : ℤ) + 1) * (((r : ℤ) - 1) ^ 2 * u) := by nlinarith only [hu_low, hrZ]
    linarith
  have hprod_scaled : ((r : ℤ) - 1) ^ 2 * (u * v) ≤
      ((r : ℤ) - 1) ^ 2 * ((n : ℤ) - r - ((r : ℤ) - 1) ^ 2) := by
    have hnn : (0 : ℤ) ≤ ((r : ℤ) - 1) ^ 2 := by nlinarith only [hrZ]
    have hp : u * v ≤ (n : ℤ) - r - ((r : ℤ) - 1) ^ 2 := by linarith [hfZ]
    nlinarith only [hnn, hp]
  have hgap : ((r : ℤ) + 1) * (((r : ℤ) - 2) * (n : ℤ) + (r : ℤ) - ((r : ℤ) - 1) ^ 3) -
      ((r : ℤ) - 1) ^ 2 * ((n : ℤ) - r - ((r : ℤ) - 1) ^ 2) =
      ((r : ℤ) - 3) * ((n : ℤ) - (2 * (r : ℤ) ^ 2 - 2 * (r : ℤ) + 2)) +
      ((r : ℤ) - 2) * ((r : ℤ) ^ 2 - (r : ℤ) + 2) := by ring
  have hpos_gap : (0 : ℤ) <
      ((r : ℤ) - 3) * ((n : ℤ) - (2 * (r : ℤ) ^ 2 - 2 * (r : ℤ) + 2)) +
      ((r : ℤ) - 2) * ((r : ℤ) ^ 2 - (r : ℤ) + 2) := by
    have h1 : 0 ≤ ((r : ℤ) - 3) * ((n : ℤ) - (2 * (r : ℤ) ^ 2 - 2 * (r : ℤ) + 2)) := by
      nlinarith only [hrZ, hnZ]
    have h2 : (0 : ℤ) < ((r : ℤ) - 2) * ((r : ℤ) ^ 2 - (r : ℤ) + 2) := by
      have hq : (0 : ℤ) < (r : ℤ) ^ 2 - (r : ℤ) + 2 := by nlinarith only [hrZ]
      nlinarith only [hrZ, hq]
    linarith
  linarith

private lemma arith_r4_caseB (n r e₁ e₂ e₃ : ℕ)
    (hr : 4 ≤ r) (hrn : r ≤ n) (hrZ : (4 : ℤ) ≤ r)
    (he₃₂ : e₃ ≤ e₂)
    (he₁_capZ : (e₁ : ℤ) * ((r : ℤ) - 1) ≤ (n : ℤ) - r)
    (hsumZ : (n : ℤ) ≤ (e₁ : ℤ) + e₂ + ((r : ℤ) - 2) * e₃)
    (hfZ : ((e₂ : ℤ) - ((r : ℤ) - 1)) * ((e₃ : ℤ) - ((r : ℤ) - 1)) + ((r : ℤ) - 1) ^ 2 ≤ (n : ℤ) - r)
    (hbwd_ex : 0 < e₃ → ∃ a₃ : ℕ, r - 1 ≤ a₃ ∧ e₃ * a₃ ≤ n - r ∧
      (a₃ < e₂ → (e₂ - a₃) * (e₁ - a₃) + a₃ * (r - 1) ≤ n - r))
    (hB : e₃ = 2 * r - 1) : False := by
  have he₃_pos : 0 < e₃ := by omega
  have he3Z : (e₃ : ℤ) = 2 * (r : ℤ) - 1 := by omega
  have hre2 : (r : ℤ) * (e₂ : ℤ) ≤ (n : ℤ) - 1 := by
    have h1 : (r : ℤ) * ((e₂ : ℤ) - ((r : ℤ) - 1)) + ((r : ℤ) - 1) ^ 2 ≤ (n : ℤ) - r := by
      have : (e₃ : ℤ) - ((r : ℤ) - 1) = r := by linarith
      rw [this] at hfZ
      linarith
    linarith
  by_cases he2_big : 2 * r ≤ e₂
  · have hn_ge : 2 * (r : ℤ) ^ 2 + 1 ≤ (n : ℤ) := by
      have h2r : 2 * (r : ℤ) ≤ e₂ := by exact_mod_cast he2_big
      nlinarith only [hre2, h2r, hrZ]
    have hstep1 : ((r : ℤ) - 1) * (e₂ : ℤ) ≥
        ((r : ℤ) - 2) * (n : ℤ) + (r : ℤ) - ((r : ℤ) - 1) * ((r : ℤ) - 2) * (2 * (r : ℤ) - 1) := by
      have hs : (n : ℤ) ≤ (e₁ : ℤ) + e₂ + ((r : ℤ) - 2) * (2 * (r : ℤ) - 1) := by rw [← he3Z]; exact hsumZ
      nlinarith only [hs, he₁_capZ, hrZ]
    have hstep2 : ((r : ℤ) - 1) * ((n : ℤ) - 1) ≥
        (r : ℤ) * ((r : ℤ) - 2) * (n : ℤ) + (r : ℤ) ^ 2 -
        (r : ℤ) * ((r : ℤ) - 1) * ((r : ℤ) - 2) * (2 * (r : ℤ) - 1) := by
      have hm1 : (r : ℤ) * (((r : ℤ) - 1) * (e₂ : ℤ)) ≤ ((r : ℤ) - 1) * ((n : ℤ) - 1) := by
        nlinarith only [hre2, hrZ]
      have hm2 : (r : ℤ) * (((r : ℤ) - 2) * (n : ℤ) + (r : ℤ) -
          ((r : ℤ) - 1) * ((r : ℤ) - 2) * (2 * (r : ℤ) - 1)) ≤
          (r : ℤ) * (((r : ℤ) - 1) * (e₂ : ℤ)) := by
        nlinarith only [hstep1, hrZ]
      linarith
    have hdiff_id : ((r : ℤ) ^ 2 - 3 * (r : ℤ) + 1) * (2 * (r : ℤ) ^ 2 + 1) -
        ((r : ℤ) * ((r : ℤ) - 1) * ((r : ℤ) - 2) * (2 * (r : ℤ) - 1) - (r : ℤ) ^ 2 + (r : ℤ) - 1) =
        (r : ℤ) ^ 3 - 3 * (r : ℤ) ^ 2 - 2 * (r : ℤ) + 2 := by ring
    have hdiff_pos : (0 : ℤ) < (r : ℤ) ^ 3 - 3 * (r : ℤ) ^ 2 - 2 * (r : ℤ) + 2 := by
      have hq : (4 : ℤ) ≤ (r : ℤ) * ((r : ℤ) - 3) := by nlinarith only [hrZ]
      have hq2 : (r : ℤ) ^ 3 - 3 * (r : ℤ) ^ 2 - 2 * (r : ℤ) + 2 =
          (r : ℤ) * ((r : ℤ) * ((r : ℤ) - 3) - 2) + 2 := by ring
      nlinarith only [hq, hq2, hrZ]
    have hcoef : (0 : ℤ) < (r : ℤ) ^ 2 - 3 * (r : ℤ) + 1 := by nlinarith only [hrZ]
    have hstep3 : ((r : ℤ) ^ 2 - 3 * (r : ℤ) + 1) * (n : ℤ) ≤
        (r : ℤ) * ((r : ℤ) - 1) * ((r : ℤ) - 2) * (2 * (r : ℤ) - 1) - (r : ℤ) ^ 2 + (r : ℤ) - 1 := by
      linarith [hstep2]
    have hstep4 : ((r : ℤ) ^ 2 - 3 * (r : ℤ) + 1) * (2 * (r : ℤ) ^ 2 + 1) ≤
        ((r : ℤ) ^ 2 - 3 * (r : ℤ) + 1) * (n : ℤ) := by nlinarith only [hcoef, hn_ge]
    linarith
  · have he2_eq : e₂ = 2 * r - 1 := by omega
    have he2Z : (e₂ : ℤ) = 2 * (r : ℤ) - 1 := by omega
    have hn_eq : (n : ℤ) = 2 * (r : ℤ) ^ 2 - (r : ℤ) + 1 := by
      have hlo : 2 * (r : ℤ) ^ 2 - (r : ℤ) + 1 ≤ (n : ℤ) := by
        rw [he2Z] at hre2; linarith
      have hs : (n : ℤ) ≤ (e₁ : ℤ) + ((r : ℤ) - 1) * (2 * (r : ℤ) - 1) := by
        rw [he2Z, he3Z] at hsumZ; linarith
      have hhi : ((r : ℤ) - 2) * (n : ℤ) ≤
          ((r : ℤ) - 2) * (2 * (r : ℤ) ^ 2 - (r : ℤ) + 1) + 1 := by
        have hm : ((r : ℤ) - 1) * (n : ℤ) ≤
            ((n : ℤ) - r) + ((r : ℤ) - 1) ^ 2 * (2 * (r : ℤ) - 1) := by
          nlinarith only [hs, he₁_capZ, hrZ]
        linarith
      by_contra hne
      have hgt : 2 * (r : ℤ) ^ 2 - (r : ℤ) + 2 ≤ (n : ℤ) := by omega
      nlinarith only [hhi, hgt, hrZ]
    have he1_eq : (e₁ : ℤ) = 2 * (r : ℤ) := by
      have hlo : 2 * (r : ℤ) ≤ (e₁ : ℤ) := by rw [he2Z, he3Z, hn_eq] at hsumZ; linarith
      have hhi : (e₁ : ℤ) * ((r : ℤ) - 1) ≤ 2 * (r : ℤ) ^ 2 - 2 * (r : ℤ) + 1 := by
        rw [hn_eq] at he₁_capZ; linarith
      by_contra hne
      have hgt : 2 * (r : ℤ) + 1 ≤ (e₁ : ℤ) := by omega
      nlinarith only [hhi, hgt, hrZ]
    obtain ⟨a₃, ha₃_ge, ha₃_bud, hbwd⟩ := hbwd_ex he₃_pos
    have ha₃_eq : a₃ = r - 1 := by
      by_contra hne
      have hge : (r : ℤ) ≤ a₃ := by omega
      have hbudZ : (2 * (r : ℤ) - 1) * (a₃ : ℤ) ≤ (n : ℤ) - r := by
        have h := ha₃_bud; zify [hrn] at h; rw [he3Z] at h; exact h
      nlinarith only [hbudZ, hge, hn_eq, hrZ]
    subst ha₃_eq
    have hb := hbwd (by omega)
    have hbZ : ((e₂ : ℤ) - ((r : ℤ) - 1)) * ((e₁ : ℤ) - ((r : ℤ) - 1)) +
        ((r : ℤ) - 1) ^ 2 ≤ (n : ℤ) - r := by
      zify [show r - 1 ≤ e₂ by omega, show r - 1 ≤ e₁ by omega, show 1 ≤ r by omega, hrn] at hb
      have hsq : ((r : ℤ) - 1) * ((r : ℤ) - 1) = ((r : ℤ) - 1) ^ 2 := by ring
      linarith [hb, hsq]
    rw [he1_eq, he2Z, hn_eq] at hbZ
    nlinarith only [hbZ, hrZ]

private lemma arith_r4_caseC (n r e₁ e₂ e₃ : ℕ)
    (hr : 4 ≤ r) (hrn : r ≤ n) (hrZ : (4 : ℤ) ≤ r)
    (hnZ : 2 * (r : ℤ) ^ 2 - 2 * (r : ℤ) + 2 ≤ (n : ℤ))
    (he₂₁ : e₂ ≤ e₁) (_he₃₂ : e₃ ≤ e₂)
    (he₁_cap : e₁ * (r - 1) ≤ n - r) (he₂_cap : e₂ * (r - 1) ≤ n - r)
    (hsum : n ≤ e₁ + e₂ + (r - 2) * e₃)
    (he₁_capZ : (e₁ : ℤ) * ((r : ℤ) - 1) ≤ (n : ℤ) - r)
    (he₂_capZ : (e₂ : ℤ) * ((r : ℤ) - 1) ≤ (n : ℤ) - r)
    (hsumZ : (n : ℤ) ≤ (e₁ : ℤ) + e₂ + ((r : ℤ) - 2) * e₃)
    (hbwd_ex : 0 < e₃ → ∃ a₃ : ℕ, r - 1 ≤ a₃ ∧ e₃ * a₃ ≤ n - r ∧
      (a₃ < e₂ → (e₂ - a₃) * (e₁ - a₃) + a₃ * (r - 1) ≤ n - r))
    (hC : e₃ = 2 * r - 2) : False := by
  have he₃_pos : 0 < e₃ := by omega
  have he3Z : (e₃ : ℤ) = 2 * (r : ℤ) - 2 := by omega
  have hbound_n : ((r : ℤ) - 3) * ((n : ℤ) - (2 * (r : ℤ) ^ 2 - 2 * (r : ℤ) + 2)) ≤ 2 := by
    have h1 : ((r : ℤ) - 3) * (n : ℤ) + 2 * (r : ℤ) ≤
        ((r : ℤ) - 1) * ((r : ℤ) - 2) * (2 * (r : ℤ) - 2) := by
      rw [he3Z] at hsumZ
      nlinarith only [hsumZ, he₁_capZ, he₂_capZ, hrZ]
    linarith
  by_cases hbase : (n : ℤ) = 2 * (r : ℤ) ^ 2 - 2 * (r : ℤ) + 2
  · have he1_le : (e₁ : ℤ) ≤ 2 * (r : ℤ) - 1 := by
      by_contra hgt
      have hge : 2 * (r : ℤ) ≤ e₁ := by omega
      rw [hbase] at he₁_capZ
      nlinarith only [he₁_capZ, hge, hrZ]
    have he2_le : (e₂ : ℤ) ≤ 2 * (r : ℤ) - 1 := by omega
    have he1_eq : (e₁ : ℤ) = 2 * (r : ℤ) - 1 := by rw [he3Z, hbase] at hsumZ; linarith
    have he2_eq : (e₂ : ℤ) = 2 * (r : ℤ) - 1 := by rw [he3Z, hbase] at hsumZ; linarith
    obtain ⟨a₃, ha₃_ge, ha₃_bud, hbwd⟩ := hbwd_ex he₃_pos
    have ha₃_eq : a₃ = r - 1 := by
      by_contra hne
      have hge : (r : ℤ) ≤ a₃ := by omega
      have hbudZ : (2 * (r : ℤ) - 2) * (a₃ : ℤ) ≤ (n : ℤ) - r := by
        have h := ha₃_bud; zify [hrn] at h; rw [he3Z] at h; exact h
      nlinarith only [hbudZ, hge, hbase, hrZ]
    subst ha₃_eq
    have hb := hbwd (by omega)
    have hbZ : ((e₂ : ℤ) - ((r : ℤ) - 1)) * ((e₁ : ℤ) - ((r : ℤ) - 1)) +
        ((r : ℤ) - 1) ^ 2 ≤ (n : ℤ) - r := by
      zify [show r - 1 ≤ e₂ by omega, show r - 1 ≤ e₁ by omega, show 1 ≤ r by omega, hrn] at hb
      have hsq : ((r : ℤ) - 1) * ((r : ℤ) - 1) = ((r : ℤ) - 1) ^ 2 := by ring
      linarith [hb, hsq]
    rw [he1_eq, he2_eq, hbase] at hbZ
    nlinarith only [hbZ, hrZ]
  · have hngt : 2 * (r : ℤ) ^ 2 - 2 * (r : ℤ) + 3 ≤ (n : ℤ) := by omega
    have hr_le5 : r ≤ 5 := by
      by_contra h6
      have h6Z : (6 : ℤ) ≤ r := by omega
      nlinarith only [hbound_n, hngt, h6Z]
    interval_cases r
    · have hn28 : n = 27 ∨ n = 28 := by omega
      rcases hn28 with rfl | rfl
      · omega
      · have he1_eq : e₁ = 8 := by omega
        have he2_eq : e₂ = 8 := by omega
        obtain ⟨a₃, ha₃_ge, ha₃_bud, hbwd⟩ := hbwd_ex he₃_pos
        have ha3_le : a₃ ≤ 4 := by
          have he3_6 : e₃ = 6 := by omega
          have h6 : 6 * a₃ ≤ 24 := by rw [← he3_6]; exact ha₃_bud
          omega
        have hb := hbwd (by omega)
        rw [he1_eq, he2_eq] at hb
        interval_cases a₃ <;> omega
    · have hn43 : n = 43 := by omega
      subst hn43
      omega

private lemma arith_r4 (n r e₁ e₂ e₃ a₁ : ℕ)
    (hr : 4 ≤ r) (hrn : r ≤ n) (hn_big : 2 * r * r - 2 * r + 2 ≤ n)
    (he₂₁ : e₂ ≤ e₁) (he₃₂ : e₃ ≤ e₂)
    (hsum : n ≤ e₁ + e₂ + (r - 2) * e₃)
    (he₁_cap : e₁ * (r - 1) ≤ n - r) (he₂_cap : e₂ * (r - 1) ≤ n - r)
    (ha₁_ge : r - 1 ≤ a₁) (ha₁_bud : e₁ * a₁ ≤ n - r)
    (hfwd : a₁ < e₂ → (e₂ - a₁) * (e₃ - a₁) + a₁ * (r - 1) ≤ n - r)
    (hbwd_ex : 0 < e₃ → ∃ a₃ : ℕ, r - 1 ≤ a₃ ∧ e₃ * a₃ ≤ n - r ∧
      (a₃ < e₂ → (e₂ - a₃) * (e₁ - a₃) + a₃ * (r - 1) ≤ n - r)) : False := by
  have hre₁ : n ≤ r * e₁ := by
    have h1 : (r - 2) * e₃ ≤ (r - 2) * e₁ := zz24 (r - 2) (he₃₂.trans he₂₁)
    have h2 : e₁ + e₁ + (r - 2) * e₁ = r * e₁ := by
      have : 2 + (r - 2) = r := by omega
      calc e₁ + e₁ + (r - 2) * e₁ = (2 + (r - 2)) * e₁ := by ring
        _ = r * e₁ := by rw [this]
    omega
  have ha₁_eq : a₁ = r - 1 := by
    by_contra hne
    have hge : r ≤ a₁ := by omega
    have : r * e₁ ≤ e₁ * a₁ := by rw [Nat.mul_comm]; exact zz24 e₁ hge
    omega
  subst ha₁_eq
  have h2rr_ge : 2 * r ≤ 2 * r * r := by nlinarith only [hr]
  have hrZ : (4 : ℤ) ≤ r := by exact_mod_cast hr
  have hnZ : 2 * (r : ℤ) ^ 2 - 2 * (r : ℤ) + 2 ≤ (n : ℤ) := by
    have h := hn_big
    zify [h2rr_ge] at h
    nlinarith only [h]
  have he₁_capZ : (e₁ : ℤ) * ((r : ℤ) - 1) ≤ (n : ℤ) - r := by
    have h := he₁_cap; zify [show 1 ≤ r by omega, hrn] at h; exact h
  have he₂_capZ : (e₂ : ℤ) * ((r : ℤ) - 1) ≤ (n : ℤ) - r := by
    have h := he₂_cap; zify [show 1 ≤ r by omega, hrn] at h; exact h
  have hsumZ : (n : ℤ) ≤ (e₁ : ℤ) + e₂ + ((r : ℤ) - 2) * e₃ := by
    have h := hsum; zify [show 2 ≤ r by omega] at h; exact h
  have he₃₂Z : (e₃ : ℤ) ≤ e₂ := by exact_mod_cast he₃₂
  have he₃_low : 2 * r - 2 ≤ e₃ := by
    have hstep : ((r : ℤ) - 1) * ((r : ℤ) - 2) * (e₃ : ℤ) ≥
        ((r : ℤ) - 3) * (n : ℤ) + 2 * (r : ℤ) := by
      nlinarith only [hsumZ, he₁_capZ, he₂_capZ, hrZ]
    have hbase : ((r : ℤ) - 3) * (n : ℤ) + 2 * (r : ℤ) ≥
        ((r : ℤ) - 1) * ((r : ℤ) - 2) * (2 * (r : ℤ) - 2) - 2 := by
      nlinarith only [hnZ, hrZ]
    have hden : (6 : ℤ) ≤ ((r : ℤ) - 1) * ((r : ℤ) - 2) := by nlinarith only [hrZ]
    by_contra hlt
    have hle : (e₃ : ℤ) ≤ 2 * (r : ℤ) - 3 := by omega
    nlinarith only [hstep, hbase, hden, hle]
  have hf := hfwd (by omega)
  have hfZ : ((e₂ : ℤ) - ((r : ℤ) - 1)) * ((e₃ : ℤ) - ((r : ℤ) - 1)) +
      ((r : ℤ) - 1) ^ 2 ≤ (n : ℤ) - r := by
    zify [show r - 1 ≤ e₂ by omega, show r - 1 ≤ e₃ by omega, show 1 ≤ r by omega, hrn] at hf
    have hsq : ((r : ℤ) - 1) * ((r : ℤ) - 1) = ((r : ℤ) - 1) ^ 2 := by ring
    linarith [hf, hsq]
  by_cases hA : 2 * r ≤ e₃
  · exact arith_r4_caseA n r e₁ e₂ e₃ hrZ hnZ he₁_capZ hsumZ he₃₂Z hfZ hA
  · by_cases hB : e₃ = 2 * r - 1
    · exact arith_r4_caseB n r e₁ e₂ e₃ hr hrn hrZ he₃₂ he₁_capZ hsumZ hfZ hbwd_ex hB
    · exact arith_r4_caseC n r e₁ e₂ e₃ hr hrn hrZ hnZ he₂₁ he₃₂ he₁_cap he₂_cap hsum
        he₁_capZ he₂_capZ hsumZ hbwd_ex (by omega)

theorem critical_no_tri_upper_bound {n r : ℕ} (K : Finset (Finset (Fin n)))
    (hr : 3 ≤ r) (hgap : r * r + r - 1 ≤ n)
    (hwit : ∃ T ∈ K, T.card = r)
    (hsize : ∀ A ∈ K, r ≤ A.card)
    (hlin : ∀ A ∈ K, ∀ B ∈ K, A ≠ B → (A ∩ B).card ≤ 1)
    (hdeg : ∀ T ∈ K, n ≤ ((K.erase T).filter fun A => (T ∩ A).Nonempty).card)
    (htri : ¬ ∃ S ⊆ K, S.card = 3 ∧ ∀ A ∈ S, ∀ B ∈ S, A ≠ B → Disjoint A B) :
    (r = 3 ∧ (n = 11 ∨ n = 12 ∨ n = 13 ∨ n = 15)) ∨ (4 ≤ r ∧ n ≤ 2 * r * r - 2 * r + 1) := by
  obtain ⟨T, hT, hTcard⟩ := hwit
  have hr_le_n : r ≤ n := by
    calc r = T.card := hTcard.symm
      _ ≤ (zz14 : Finset (Fin n)).card := Finset.card_le_univ T
      _ = n := by simp
  let Hit := (K.erase T).filter (fun A => (T ∩ A).Nonempty)
  have hHit_ge : n ≤ Hit.card := hdeg T hT
  have hHit_sub : Hit ⊆ T.biUnion (Star K T) := by
    intro A hA
    obtain ⟨hAe, p, hp⟩ := zz0.mp hA
    obtain ⟨hpT, hpA⟩ := zz3.mp hp
    exact Finset.mem_biUnion.mpr ⟨p, hpT, zz0.mpr ⟨hAe, hpA⟩⟩
  have hsum_ge : n ≤ ∑ p ∈ T, (Star K T p).card :=
    hHit_ge.trans ((zz5 hHit_sub).trans Finset.card_biUnion_le)
  have hTne : T.Nonempty := Finset.card_pos.mp (by omega)
  obtain ⟨p₁, hp₁T, hp₁max⟩ := zz22 T (fun p => (Star K T p).card) hTne
  have hT₁_card : (T.erase p₁).card = r - 1 := by rw [zz7 hp₁T, hTcard]
  have hT₁ne : (T.erase p₁).Nonempty := Finset.card_pos.mp (by omega)
  obtain ⟨p₂, hp₂T₁, hp₂max⟩ := zz22 (T.erase p₁) (fun p => (Star K T p).card) hT₁ne
  obtain ⟨hp₂₁, hp₂T⟩ := zz4.mp hp₂T₁
  have hT₂_card : ((T.erase p₁).erase p₂).card = r - 2 := by
    rw [zz7 hp₂T₁, hT₁_card]; omega
  have hT₂ne : ((T.erase p₁).erase p₂).Nonempty := Finset.card_pos.mp (by omega)
  obtain ⟨p₃, hp₃T₂, hp₃max⟩ :=
    zz22 ((T.erase p₁).erase p₂) (fun p => (Star K T p).card) hT₂ne
  obtain ⟨hp₃₂, hp₃T₁⟩ := zz4.mp hp₃T₂
  obtain ⟨hp₃₁, hp₃T⟩ := zz4.mp hp₃T₁
  have he₂₁ : (Star K T p₂).card ≤ (Star K T p₁).card := hp₁max p₂ hp₂T
  have he₃₂ : (Star K T p₃).card ≤ (Star K T p₂).card := hp₂max p₃ hp₃T₁
  have hsum_top3 : n ≤ (Star K T p₁).card + (Star K T p₂).card + (r - 2) * (Star K T p₃).card := by
    have hs₁ : ∑ p ∈ T, (Star K T p).card =
        (Star K T p₁).card + ∑ p ∈ T.erase p₁, (Star K T p).card :=
      (zz15 T (fun p => (Star K T p).card) hp₁T).symm
    have hs₂ : ∑ p ∈ T.erase p₁, (Star K T p).card =
        (Star K T p₂).card + ∑ p ∈ (T.erase p₁).erase p₂, (Star K T p).card :=
      (zz15 (T.erase p₁) (fun p => (Star K T p).card) hp₂T₁).symm
    have hs₃ : ∑ p ∈ (T.erase p₁).erase p₂, (Star K T p).card ≤ (r - 2) * (Star K T p₃).card := by
      calc ∑ p ∈ (T.erase p₁).erase p₂, (Star K T p).card
          ≤ ∑ _p ∈ (T.erase p₁).erase p₂, (Star K T p₃).card :=
            zz8 fun p hp => hp₃max p hp
        _ = (r - 2) * (Star K T p₃).card := by simp [hT₂_card]
    omega
  have he₁_cap : (Star K T p₁).card * (r - 1) ≤ n - r := star_card_mul_le hT hTcard hsize hlin hp₁T
  have he₂_cap : (Star K T p₂).card * (r - 1) ≤ n - r := star_card_mul_le hT hTcard hsize hlin hp₂T
  have he₁_pos : (Star K T p₁).Nonempty := by
    apply Finset.card_pos.mp
    by_contra h0
    have hz1 : (Star K T p₁).card = 0 := by omega
    have hz2 : (Star K T p₂).card = 0 := by omega
    have hz3 : (Star K T p₃).card = 0 := by omega
    rw [hz1, hz2, hz3] at hsum_top3
    simp at hsum_top3
    omega
  obtain ⟨a₁, ha₁_ge, ha₁_bud, hfwd⟩ :=
    greedy_three_star_bound (by omega : 2 ≤ r) hT hTcard hsize hlin htri
      hp₁T hp₂T hp₃T hp₂₁.symm hp₃₁.symm hp₃₂.symm he₁_pos
  have hbwd_ex : 0 < (Star K T p₃).card →
      ∃ a₃ : ℕ, r - 1 ≤ a₃ ∧ (Star K T p₃).card * a₃ ≤ n - r ∧
        (a₃ < (Star K T p₂).card →
          ((Star K T p₂).card - a₃) * ((Star K T p₁).card - a₃) + a₃ * (r - 1) ≤ n - r) :=
    fun hpos => greedy_three_star_bound (by omega : 2 ≤ r) hT hTcard hsize hlin htri
      hp₃T hp₂T hp₁T hp₃₂ hp₃₁ hp₂₁ (Finset.card_pos.mp hpos)
  by_cases hr3 : r = 3
  · left
    subst hr3
    have hgap11 : 11 ≤ n := by omega
    have he₃_pos : 0 < (Star K T p₃).card := by omega
    obtain ⟨a₃, ha₃_ge, ha₃_bud, hbwd⟩ := hbwd_ex he₃_pos
    exact ⟨rfl, arith_r3 n (Star K T p₁).card (Star K T p₂).card (Star K T p₃).card a₁ a₃
      hgap11 he₂₁ he₃₂ (by simpa using hsum_top3) he₁_cap he₂_cap
      ha₁_ge ha₁_bud hfwd ha₃_ge ha₃_bud hbwd⟩
  · right
    refine ⟨by omega, ?_⟩
    by_contra hbig
    push Not at hbig
    exact arith_r4 n r (Star K T p₁).card (Star K T p₂).card (Star K T p₃).card a₁
      (by omega) hr_le_n (by omega) he₂₁ he₃₂ hsum_top3 he₁_cap he₂_cap
      ha₁_ge ha₁_bud hfwd hbwd_ex

end E19ThreeStarCutoff

namespace E19Part3

open Finset
open scoped Classical

private lemma pairwise_inter_degree_le {n : ℕ} (M : Finset (Finset (Fin n)))
    (W : Finset (Fin n)) (hW : W.card = 12)
    (hsubW : ∀ A ∈ M, A ⊆ W)
    (hsize : ∀ A ∈ M, 3 ≤ A.card)
    (hlin : ∀ A ∈ M, ∀ B ∈ M, A ≠ B → (A ∩ B).card ≤ 1)
    (x : Fin n) (hxW : x ∈ W) :
    (M.filter (fun A => x ∈ A)).card ≤ 5 := by
  let Sx := M.filter (fun A => x ∈ A)
  have hpw : (Sx : Set (Finset (Fin n))).PairwiseDisjoint (fun A => A.erase x) := by
    intro A hA B hB hAB
    obtain ⟨hAM, hxA⟩ := zz0.mp hA
    obtain ⟨hBM, hxB⟩ := zz0.mp hB
    change Disjoint (A.erase x) (B.erase x)
    rw [zz17]
    intro y hyA hyB
    obtain ⟨hyx, hyA'⟩ := zz4.mp hyA
    obtain ⟨_, hyB'⟩ := zz4.mp hyB
    have h2 : ({x, y} : Finset (Fin n)) ⊆ A ∩ B := by
      intro z hz
      simp only [zz9, zz6] at hz
      rcases hz with rfl | rfl
      · exact zz3.mpr ⟨hxA, hxB⟩
      · exact zz3.mpr ⟨hyA', hyB'⟩
    have hc := zz5 h2
    rw [zz13 (Ne.symm hyx)] at hc
    have := hlin A hAM B hBM hAB
    omega
  have hsub : Sx.biUnion (fun A => A.erase x) ⊆ W.erase x := by
    intro y hy
    obtain ⟨A, hA, hyA⟩ := Finset.mem_biUnion.mp hy
    obtain ⟨hyx, hyA'⟩ := zz4.mp hyA
    exact zz4.mpr ⟨hyx, hsubW A (zz0.mp hA).1 hyA'⟩
  have hbud : 2 * Sx.card ≤ 11 := by
    calc 2 * Sx.card = ∑ _A ∈ Sx, 2 := by simp [mul_comm]
      _ ≤ ∑ A ∈ Sx, (A.erase x).card := by
          refine zz8 fun A hA => ?_
          obtain ⟨hAM, hxA⟩ := zz0.mp hA
          rw [zz7 hxA]
          have := hsize A hAM
          omega
      _ = (Sx.biUnion (fun A => A.erase x)).card := (zz21 hpw).symm
      _ ≤ (W.erase x).card := zz5 hsub
      _ = 11 := by rw [zz7 hxW, hW]
  dsimp [Sx] at hbud
  omega

lemma ordered_pairs_le {n : ℕ} (M : Finset (Finset (Fin n)))
    (W : Finset (Fin n)) (hsubW : ∀ A ∈ M, A ⊆ W)
    (hlin : ∀ A ∈ M, ∀ B ∈ M, A ≠ B → (A ∩ B).card ≤ 1) :
    ∑ A ∈ M, A.card * (A.card - 1) ≤ W.card * (W.card - 1) := by
  let offDiagW : Finset (Fin n × Fin n) := (W ×ˢ W).filter (fun p => p.1 ≠ p.2)
  let pairsOf (A : Finset (Fin n)) : Finset (Fin n × Fin n) :=
    (A ×ˢ A).filter (fun p => p.1 ≠ p.2)
  have hcard_off : ∀ S : Finset (Fin n), ((S ×ˢ S).filter (fun p => p.1 ≠ p.2)).card =
      S.card * (S.card - 1) := by
    intro S
    have hdiag : ((S ×ˢ S).filter (fun p => p.1 = p.2)).card = S.card := by
      refine Finset.card_bij (fun p _ => p.1) ?_ ?_ ?_
      · intro p hp
        exact (Finset.mem_product.mp (zz0.mp hp).1).1
      · intro p₁ hp₁ p₂ hp₂ hEq
        have he1 : p₁.1 = p₁.2 := (zz0.mp hp₁).2
        have he2 : p₂.1 = p₂.2 := (zz0.mp hp₂).2
        exact Prod.ext hEq (by rw [← he1, ← he2, hEq])
      · intro x hx
        refine ⟨(x, x), zz0.mpr ⟨Finset.mem_product.mpr ⟨hx, hx⟩, rfl⟩, rfl⟩
    have hsplit := Finset.card_filter_add_card_filter_not (s := S ×ˢ S) (p := fun p : Fin n × Fin n => p.1 = p.2)
    have hprod : (S ×ˢ S).card = S.card * S.card := Finset.card_product S S
    have hsub1 : S.card * S.card = S.card * (S.card - 1) + S.card := by
      cases hc : S.card with
      | zero => simp
      | succ k => simp [Nat.mul_succ, Nat.add_comm]
    have heq_f : (S ×ˢ S).filter (fun p : Fin n × Fin n => ¬ p.1 = p.2) =
        (S ×ˢ S).filter (fun p : Fin n × Fin n => p.1 ≠ p.2) := rfl
    rw [heq_f, hdiag, hprod] at hsplit
    omega
  have hpw : (M : Set (Finset (Fin n))).PairwiseDisjoint pairsOf := by
    intro A hA B hB hAB
    change Disjoint (pairsOf A) (pairsOf B)
    rw [zz17]
    intro p hpA hpB
    obtain ⟨hpAA, hne⟩ := zz0.mp hpA
    obtain ⟨hpBB, _⟩ := zz0.mp hpB
    obtain ⟨hp1A, hp2A⟩ := Finset.mem_product.mp hpAA
    obtain ⟨hp1B, hp2B⟩ := Finset.mem_product.mp hpBB
    have h2 : ({p.1, p.2} : Finset (Fin n)) ⊆ A ∩ B := by
      intro z hz
      simp only [zz9, zz6] at hz
      rcases hz with rfl | rfl
      · exact zz3.mpr ⟨hp1A, hp1B⟩
      · exact zz3.mpr ⟨hp2A, hp2B⟩
    have hc := zz5 h2
    rw [zz13 hne] at hc
    have := hlin A hA B hB hAB
    omega
  have hsub : M.biUnion pairsOf ⊆ offDiagW := by
    intro p hp
    obtain ⟨A, hA, hpA⟩ := Finset.mem_biUnion.mp hp
    obtain ⟨hpAA, hne⟩ := zz0.mp hpA
    obtain ⟨hp1, hp2⟩ := Finset.mem_product.mp hpAA
    exact zz0.mpr ⟨Finset.mem_product.mpr ⟨hsubW A hA hp1, hsubW A hA hp2⟩, hne⟩
  calc ∑ A ∈ M, A.card * (A.card - 1)
      = ∑ A ∈ M, (pairsOf A).card := by
        refine zz12 rfl fun A _ => (hcard_off A).symm
    _ = (M.biUnion pairsOf).card := (zz21 hpw).symm
    _ ≤ offDiagW.card := zz5 hsub
    _ = W.card * (W.card - 1) := hcard_off W

private lemma pairwise_inter_prod_bound {n : ℕ} (M : Finset (Finset (Fin n)))
    (W : Finset (Fin n)) (hsubW : ∀ A ∈ M, A ⊆ W)
    (hlin : ∀ A ∈ M, ∀ B ∈ M, A ≠ B → (A ∩ B).card ≤ 1)
    (hinter : ∀ A ∈ M, ∀ B ∈ M, A ≠ B → (A ∩ B).Nonempty)
    {A : Finset (Fin n)} (hAM : A ∈ M) {u v : Fin n} (huA : u ∈ A) (hvA : v ∈ A) (huv : u ≠ v)
    (F : Finset (Fin n))
    (hFsub : F ⊆ W \ A)
    (hFavoid : ∀ B ∈ M.erase A, ∀ C ∈ M.erase A, u ∈ B → v ∈ C → ∀ w ∈ B ∩ C, w ∉ F) :
    ((M.erase A).filter (fun B => u ∈ B)).card * ((M.erase A).filter (fun C => v ∈ C)).card ≤
      (W \ A).card - F.card := by
  let Su := (M.erase A).filter (fun B => u ∈ B)
  let Sv := (M.erase A).filter (fun C => v ∈ C)
  let Target := (W \ A) \ F
  have hmem_pair : ∀ p ∈ Su ×ˢ Sv, ∃ w ∈ Target, w ∈ p.1 ∩ p.2 := by
    intro p hp
    obtain ⟨hp1, hp2⟩ := Finset.mem_product.mp hp
    obtain ⟨hp1e, hu1⟩ := zz0.mp hp1
    obtain ⟨hp2e, hv2⟩ := zz0.mp hp2
    obtain ⟨h1A, h1M⟩ := zz4.mp hp1e
    obtain ⟨h2A, h2M⟩ := zz4.mp hp2e
    have h12 : p.1 ≠ p.2 := by
      intro hEq
      have h2 : ({u, v} : Finset (Fin n)) ⊆ A ∩ p.1 := by
        intro z hz
        simp only [zz9, zz6] at hz
        rcases hz with rfl | rfl
        · exact zz3.mpr ⟨huA, hu1⟩
        · exact zz3.mpr ⟨hvA, hEq ▸ hv2⟩
      have hc := zz5 h2
      rw [zz13 huv] at hc
      have := hlin A hAM p.1 h1M h1A.symm
      omega
    obtain ⟨w, hw⟩ := hinter p.1 h1M p.2 h2M h12
    obtain ⟨hw1, hw2⟩ := zz3.mp hw
    have hwW : w ∈ W := hsubW p.1 h1M hw1
    have hwnA : w ∉ A := by
      intro hwA
      by_cases hwu : w = u
      · subst w
        have h2 : ({u, v} : Finset (Fin n)) ⊆ A ∩ p.2 := by
          intro z hz
          simp only [zz9, zz6] at hz
          rcases hz with rfl | rfl
          · exact zz3.mpr ⟨huA, hw2⟩
          · exact zz3.mpr ⟨hvA, hv2⟩
        have hc := zz5 h2
        rw [zz13 huv] at hc
        have := hlin A hAM p.2 h2M h2A.symm
        omega
      · have h2 : ({u, w} : Finset (Fin n)) ⊆ A ∩ p.1 := by
          intro z hz
          simp only [zz9, zz6] at hz
          rcases hz with rfl | rfl
          · exact zz3.mpr ⟨huA, hu1⟩
          · exact zz3.mpr ⟨hwA, hw1⟩
        have hc := zz5 h2
        rw [zz13 (Ne.symm hwu)] at hc
        have := hlin A hAM p.1 h1M h1A.symm
        omega
    have hwnF : w ∉ F := hFavoid p.1 hp1e p.2 hp2e hu1 hv2 w hw
    exact ⟨w, zz16.mpr ⟨zz16.mpr ⟨hwW, hwnA⟩, hwnF⟩, hw⟩
  choose f hfT hfI using hmem_pair
  have hcard : (Su ×ˢ Sv).card ≤ Target.card := by
    refine Finset.card_le_card_of_injOn
      (fun p => if hp : p ∈ Su ×ˢ Sv then f p hp else u) ?_ ?_
    · intro p hp
      have hp' : p ∈ Su ×ˢ Sv := Finset.mem_coe.mp hp
      simp only [dif_pos hp']
      exact Finset.mem_coe.mpr (hfT p hp')
    · intro p₁ hp₁ p₂ hp₂ hEq
      have hp₁' : p₁ ∈ Su ×ˢ Sv := Finset.mem_coe.mp hp₁
      have hp₂' : p₂ ∈ Su ×ˢ Sv := Finset.mem_coe.mp hp₂
      simp only [dif_pos hp₁', dif_pos hp₂'] at hEq
      set w := f p₁ hp₁'
      have hwT : w ∈ Target := hfT p₁ hp₁'
      have hwnA : w ∉ A := (zz16.mp (zz16.mp hwT).1).2
      have hwu : w ≠ u := fun h => hwnA (h ▸ huA)
      have hwv : w ≠ v := fun h => hwnA (h ▸ hvA)
      obtain ⟨hp1a, hp1b⟩ := Finset.mem_product.mp hp₁'
      obtain ⟨hp2a, hp2b⟩ := Finset.mem_product.mp hp₂'
      obtain ⟨h1aM, hu1a⟩ := zz0.mp hp1a
      obtain ⟨h1bM, hv1b⟩ := zz0.mp hp1b
      obtain ⟨h2aM, hu2a⟩ := zz0.mp hp2a
      obtain ⟨h2bM, hv2b⟩ := zz0.mp hp2b
      obtain ⟨hw1a, hw1b⟩ := zz3.mp (hfI p₁ hp₁')
      have hw2_inter : w ∈ p₂.1 ∩ p₂.2 := hEq ▸ hfI p₂ hp₂'
      obtain ⟨hw2a, hw2b⟩ := zz3.mp hw2_inter
      have heq1 : p₁.1 = p₂.1 := by
        by_contra hne
        have h2 : ({u, w} : Finset (Fin n)) ⊆ p₁.1 ∩ p₂.1 := by
          intro z hz
          simp only [zz9, zz6] at hz
          rcases hz with rfl | rfl
          · exact zz3.mpr ⟨hu1a, hu2a⟩
          · exact zz3.mpr ⟨hw1a, hw2a⟩
        have hc := zz5 h2
        rw [zz13 (Ne.symm hwu)] at hc
        have := hlin p₁.1 (zz1 h1aM) p₂.1 (zz1 h2aM) hne
        omega
      have heq2 : p₁.2 = p₂.2 := by
        by_contra hne
        have h2 : ({v, w} : Finset (Fin n)) ⊆ p₁.2 ∩ p₂.2 := by
          intro z hz
          simp only [zz9, zz6] at hz
          rcases hz with rfl | rfl
          · exact zz3.mpr ⟨hv1b, hv2b⟩
          · exact zz3.mpr ⟨hw1b, hw2b⟩
        have hc := zz5 h2
        rw [zz13 (Ne.symm hwv)] at hc
        have := hlin p₁.2 (zz1 h1bM) p₂.2 (zz1 h2bM) hne
        omega
      exact Prod.ext heq1 heq2
  rw [Finset.card_product] at hcard
  rwa [zz18 hFsub] at hcard

private lemma pairwise_inter_sum_eq {n : ℕ} (M : Finset (Finset (Fin n)))
    (hlin : ∀ A ∈ M, ∀ B ∈ M, A ≠ B → (A ∩ B).card ≤ 1)
    (hinter : ∀ A ∈ M, ∀ B ∈ M, A ≠ B → (A ∩ B).Nonempty)
    {A : Finset (Fin n)} (hAM : A ∈ M) :
    M.card = 1 + ∑ u ∈ A, ((M.erase A).filter (fun B => u ∈ B)).card := by
  have hpw : (A : Set (Fin n)).PairwiseDisjoint
      (fun u => (M.erase A).filter (fun B => u ∈ B)) := by
    intro u hu v hv huv
    change Disjoint _ _
    rw [zz17]
    intro B hBu hBv
    obtain ⟨hBe, huB⟩ := zz0.mp hBu
    obtain ⟨_, hvB⟩ := zz0.mp hBv
    obtain ⟨hBA, hBM⟩ := zz4.mp hBe
    have h2 : ({u, v} : Finset (Fin n)) ⊆ A ∩ B := by
      intro z hz
      simp only [zz9, zz6] at hz
      rcases hz with rfl | rfl
      · exact zz3.mpr ⟨hu, huB⟩
      · exact zz3.mpr ⟨hv, hvB⟩
    have hc := zz5 h2
    rw [zz13 huv] at hc
    have := hlin A hAM B hBM hBA.symm
    omega
  have hunion : A.biUnion (fun u => (M.erase A).filter (fun B => u ∈ B)) = M.erase A := by
    ext B
    simp only [Finset.mem_biUnion, zz0]
    constructor
    · rintro ⟨_, _, hBe, _⟩; exact hBe
    · intro hBe
      obtain ⟨hBA, hBM⟩ := zz4.mp hBe
      obtain ⟨u, hu⟩ := hinter A hAM B hBM hBA.symm
      obtain ⟨huA, huB⟩ := zz3.mp hu
      exact ⟨u, huA, hBe, huB⟩
  have heq : (M.erase A).card = ∑ u ∈ A, ((M.erase A).filter (fun B => u ∈ B)).card := by
    calc (M.erase A).card
        = (A.biUnion (fun u => (M.erase A).filter (fun B => u ∈ B))).card :=
          congrArg Finset.card hunion.symm
      _ = ∑ u ∈ A, ((M.erase A).filter (fun B => u ∈ B)).card := zz21 hpw
  have hadd := Finset.card_erase_add_one hAM
  omega

theorem pairwise_inter_12_le_11 {n : ℕ} (M : Finset (Finset (Fin n)))
    (W : Finset (Fin n)) (hW : W.card = 12)
    (hsubW : ∀ A ∈ M, A ⊆ W)
    (hsize : ∀ A ∈ M, 3 ≤ A.card)
    (hlin : ∀ A ∈ M, ∀ B ∈ M, A ≠ B → (A ∩ B).card ≤ 1)
    (hinter : ∀ A ∈ M, ∀ B ∈ M, A ≠ B → (A ∩ B).Nonempty) :
    M.card ≤ 11 := by
  by_cases hall5 : ∀ A ∈ M, 5 ≤ A.card
  · have hp := ordered_pairs_le M W hsubW hlin
    rw [hW] at hp
    have hlo : 20 * M.card ≤ ∑ A ∈ M, A.card * (A.card - 1) := by
      calc 20 * M.card = ∑ _A ∈ M, 20 := by simp [mul_comm]
        _ ≤ ∑ A ∈ M, A.card * (A.card - 1) := by
            refine zz8 fun A hA => ?_
            have h5 := hall5 A hA
            exact Nat.mul_le_mul h5 (by omega : 4 ≤ A.card - 1)
    omega
  · push Not at hall5
    obtain ⟨A, hAM, hAlt5⟩ := hall5
    have hAge3 := hsize A hAM
    have hAne : A.Nonempty := Finset.card_pos.mp (by omega)
    let deg (u : Fin n) := ((M.erase A).filter (fun B => u ∈ B)).card
    obtain ⟨u₁, hu₁A, hu₁max⟩ := zz22 A deg hAne
    have hA₁ne : (A.erase u₁).Nonempty := Finset.card_pos.mp (by rw [zz7 hu₁A]; omega)
    obtain ⟨u₂, hu₂A₁, hu₂max⟩ := zz22 (A.erase u₁) deg hA₁ne
    obtain ⟨hu₂₁, hu₂A⟩ := zz4.mp hu₂A₁
    have hx₁_le : deg u₁ ≤ 4 := by
      have htot := pairwise_inter_degree_le M W hW hsubW hsize hlin u₁ (hsubW A hAM hu₁A)
      have hsub : insert A ((M.erase A).filter (fun B => u₁ ∈ B)) ⊆ M.filter (fun B => u₁ ∈ B) := by
        intro B hB
        rcases zz9.mp hB with rfl | hB
        · exact zz0.mpr ⟨hAM, hu₁A⟩
        · obtain ⟨hBe, huB⟩ := zz0.mp hB
          exact zz0.mpr ⟨zz1 hBe, huB⟩
      have hnot : A ∉ (M.erase A).filter (fun B => u₁ ∈ B) := by simp
      have hc := zz5 hsub
      rw [Finset.card_insert_of_notMem hnot] at hc
      dsimp [deg]
      omega
    have hx₂_le_x₁ : deg u₂ ≤ deg u₁ := hu₁max u₂ hu₂A
    have hprod : deg u₁ * deg u₂ ≤ 12 - A.card := by
      have h1 := pairwise_inter_prod_bound M W hsubW hlin hinter hAM hu₁A hu₂A hu₂₁.symm ∅
        (Finset.empty_subset _) (fun _ _ _ _ _ _ _ _ hw => by simp at hw)
      have hWA : (W \ A).card = 12 - A.card := by
        rw [zz18 (hsubW A hAM), hW]
      simpa [deg, hWA] using h1
    have hsum : M.card ≤ 1 + deg u₁ + (A.card - 1) * deg u₂ := by
      rw [pairwise_inter_sum_eq M hlin hinter hAM]
      have hsplit : ∑ u ∈ A, deg u = deg u₁ + ∑ u ∈ A.erase u₁, deg u :=
        (zz15 A deg hu₁A).symm
      have hrest : ∑ u ∈ A.erase u₁, deg u ≤ (A.card - 1) * deg u₂ := by
        calc ∑ u ∈ A.erase u₁, deg u ≤ ∑ _u ∈ A.erase u₁, deg u₂ :=
              zz8 fun u hu => hu₂max u hu
          _ = (A.card - 1) * deg u₂ := by rw [Finset.sum_const, zz7 hu₁A, smul_eq_mul]
      dsimp [deg] at hsplit hrest ⊢
      omega
    set x₁ := deg u₁
    set x₂ := deg u₂
    have hA_cases : A.card = 3 ∨ A.card = 4 := by omega
    rcases hA_cases with hA3 | hA4
    · rw [hA3] at hprod hsum
      interval_cases x₁ <;> omega
    · rw [hA4] at hprod hsum
      interval_cases x₁ <;> omega

theorem pairwise_inter_12_avoid_pairs_le_10 {n : ℕ} (M : Finset (Finset (Fin n)))
    (W : Finset (Fin n)) (hW : W.card = 12)
    (hsubW : ∀ A ∈ M, A ⊆ W)
    (hsize : ∀ A ∈ M, 3 ≤ A.card)
    (hlin : ∀ A ∈ M, ∀ B ∈ M, A ≠ B → (A ∩ B).card ≤ 1)
    (hinter : ∀ A ∈ M, ∀ B ∈ M, A ≠ B → (A ∩ B).Nonempty)
    (partner : Fin n → Fin n)
    (hpart_mem : ∀ x ∈ W, partner x ∈ W)
    (hpart_invol : ∀ x ∈ W, partner (partner x) = x)
    (havoid : ∀ A ∈ M, ∀ x ∈ A, partner x ∉ A) :
    M.card ≤ 10 := by
  by_cases hall5 : ∀ A ∈ M, 5 ≤ A.card
  · have hp := ordered_pairs_le M W hsubW hlin
    rw [hW] at hp
    have hlo : 20 * M.card ≤ ∑ A ∈ M, A.card * (A.card - 1) := by
      calc 20 * M.card = ∑ _A ∈ M, 20 := by simp [mul_comm]
        _ ≤ ∑ A ∈ M, A.card * (A.card - 1) := by
            refine zz8 fun A hA => ?_
            have h5 := hall5 A hA
            exact Nat.mul_le_mul h5 (by omega : 4 ≤ A.card - 1)
    omega
  · push Not at hall5
    obtain ⟨A, hAM, hAlt5⟩ := hall5
    have hAge3 := hsize A hAM
    have hAne : A.Nonempty := Finset.card_pos.mp (by omega)
    let deg (u : Fin n) := ((M.erase A).filter (fun B => u ∈ B)).card
    obtain ⟨u₁, hu₁A, hu₁max⟩ := zz22 A deg hAne
    have hA₁ne : (A.erase u₁).Nonempty := Finset.card_pos.mp (by rw [zz7 hu₁A]; omega)
    obtain ⟨u₂, hu₂A₁, hu₂max⟩ := zz22 (A.erase u₁) deg hA₁ne
    obtain ⟨hu₂₁, hu₂A⟩ := zz4.mp hu₂A₁
    have hx₁_le : deg u₁ ≤ 4 := by
      have htot := pairwise_inter_degree_le M W hW hsubW hsize hlin u₁ (hsubW A hAM hu₁A)
      have hsub : insert A ((M.erase A).filter (fun B => u₁ ∈ B)) ⊆ M.filter (fun B => u₁ ∈ B) := by
        intro B hB
        rcases zz9.mp hB with rfl | hB
        · exact zz0.mpr ⟨hAM, hu₁A⟩
        · obtain ⟨hBe, huB⟩ := zz0.mp hB
          exact zz0.mpr ⟨zz1 hBe, huB⟩
      have hnot : A ∉ (M.erase A).filter (fun B => u₁ ∈ B) := by simp
      have hc := zz5 hsub
      rw [Finset.card_insert_of_notMem hnot] at hc
      dsimp [deg]
      omega
    have hx₂_le_x₁ : deg u₂ ≤ deg u₁ := hu₁max u₂ hu₂A
    let F : Finset (Fin n) := {partner u₁, partner u₂}
    have hp12 : partner u₁ ≠ partner u₂ := by
      intro hEq
      have hu1W := hsubW A hAM hu₁A
      have hu2W := hsubW A hAM hu₂A
      have h1 := hpart_invol u₁ hu1W
      have h2 := hpart_invol u₂ hu2W
      rw [hEq] at h1
      exact hu₂₁.symm (h1.symm.trans h2)
    have hFcard : F.card = 2 := zz13 hp12
    have hFsub : F ⊆ W \ A := by
      intro z hz
      simp only [F, zz9, zz6] at hz
      rcases hz with rfl | rfl
      · exact zz16.mpr ⟨hpart_mem u₁ (hsubW A hAM hu₁A), havoid A hAM u₁ hu₁A⟩
      · exact zz16.mpr ⟨hpart_mem u₂ (hsubW A hAM hu₂A), havoid A hAM u₂ hu₂A⟩
    have hFavoid : ∀ B ∈ M.erase A, ∀ C ∈ M.erase A, u₁ ∈ B → u₂ ∈ C → ∀ w ∈ B ∩ C, w ∉ F := by
      intro B hBe C hCe hu1B hu2C w hw hwF
      obtain ⟨hwB, hwC⟩ := zz3.mp hw
      simp only [F, zz9, zz6] at hwF
      rcases hwF with rfl | rfl
      · exact havoid B (zz1 hBe) u₁ hu1B hwB
      · exact havoid C (zz1 hCe) u₂ hu2C hwC
    have hprod : deg u₁ * deg u₂ ≤ 10 - A.card := by
      have h1 := pairwise_inter_prod_bound M W hsubW hlin hinter hAM hu₁A hu₂A hu₂₁.symm F hFsub hFavoid
      have hWA : (W \ A).card = 12 - A.card := by
        rw [zz18 (hsubW A hAM), hW]
      rw [hWA, hFcard] at h1
      dsimp [deg] at h1 ⊢
      omega
    have hsum : M.card ≤ 1 + deg u₁ + (A.card - 1) * deg u₂ := by
      rw [pairwise_inter_sum_eq M hlin hinter hAM]
      have hsplit : ∑ u ∈ A, deg u = deg u₁ + ∑ u ∈ A.erase u₁, deg u :=
        (zz15 A deg hu₁A).symm
      have hrest : ∑ u ∈ A.erase u₁, deg u ≤ (A.card - 1) * deg u₂ := by
        calc ∑ u ∈ A.erase u₁, deg u ≤ ∑ _u ∈ A.erase u₁, deg u₂ :=
              zz8 fun u hu => hu₂max u hu
          _ = (A.card - 1) * deg u₂ := by rw [Finset.sum_const, zz7 hu₁A, smul_eq_mul]
      dsimp [deg] at hsplit hrest ⊢
      omega
    set x₁ := deg u₁
    set x₂ := deg u₂
    have hA_cases : A.card = 3 ∨ A.card = 4 := by omega
    rcases hA_cases with hA3 | hA4
    · rw [hA3] at hprod hsum
      interval_cases x₁ <;> omega
    · rw [hA4] at hprod hsum
      interval_cases x₁ <;> omega

theorem steiner_boundary_no_universal {n r : ℕ} (K : Finset (Finset (Fin n)))
    (hr : 3 ≤ r) (hn : n = 2 * r * r - 2 * r + 1) (hK : K.card = 2 * n)
    (hsize : ∀ A ∈ K, r ≤ A.card)
    (hlin : ∀ A ∈ K, ∀ B ∈ K, A ≠ B → (A ∩ B).card ≤ 1)
    {A₀ : Finset (Fin n)} (hA₀ : A₀ ∈ K)
    (hmeet : ∀ B ∈ K.erase A₀, (A₀ ∩ B).Nonempty) : False := by
  have hpairs : ∑ A ∈ K, A.card * (A.card - 1) ≤ n * (n - 1) := by
    have h := ordered_pairs_le K zz14 (fun _ _ => zz19 _) hlin
    simpa [zz20, Fintype.card_fin] using h
  have hnr : n - 1 = 2 * r * (r - 1) := by
    have h1 : 2 * r ≤ 2 * r * r := by nlinarith only [hr]
    have h2 : 1 ≤ r := by omega
    have h3 : 1 ≤ n := by omega
    zify [h1, h2, h3] at hn ⊢
    nlinarith only [hn]
  have htot_eq : n * (n - 1) = K.card * (r * (r - 1)) := by
    rw [hK, hnr]
    ring
  have hterm_ge : ∀ A ∈ K, r * (r - 1) ≤ A.card * (A.card - 1) := by
    intro A hA
    have := hsize A hA
    exact Nat.mul_le_mul this (Nat.sub_le_sub_right this 1)
  have hA₀_eq : A₀.card * (A₀.card - 1) = r * (r - 1) := by
    have hsplit : ∑ A ∈ K, A.card * (A.card - 1) =
        A₀.card * (A₀.card - 1) + ∑ A ∈ K.erase A₀, A.card * (A.card - 1) :=
      (zz15 K (fun A => A.card * (A.card - 1)) hA₀).symm
    have hrest : (K.card - 1) * (r * (r - 1)) ≤ ∑ A ∈ K.erase A₀, A.card * (A.card - 1) := by
      calc (K.card - 1) * (r * (r - 1))
          = (K.erase A₀).card * (r * (r - 1)) := by rw [zz7 hA₀]
        _ = ∑ _A ∈ K.erase A₀, r * (r - 1) := by simp
        _ ≤ ∑ A ∈ K.erase A₀, A.card * (A.card - 1) :=
            zz8 fun A hA => hterm_ge A (zz1 hA)
    have hge := hterm_ge A₀ hA₀
    have hKpos : 1 ≤ K.card := Finset.card_pos.mpr ⟨A₀, hA₀⟩
    have hmul : K.card * (r * (r - 1)) = r * (r - 1) + (K.card - 1) * (r * (r - 1)) := by
      cases hc : K.card with
      | zero => omega
      | succ k => simp [Nat.succ_mul, Nat.add_comm]
    omega
  have hA₀_card : A₀.card = r := by
    have hge := hsize A₀ hA₀
    by_contra hne
    have hgt : r + 1 ≤ A₀.card := by omega
    have h1 : (r + 1) * r ≤ A₀.card * (A₀.card - 1) :=
      Nat.mul_le_mul hgt (by omega : r ≤ A₀.card - 1)
    have h2 : r * (r - 1) < (r + 1) * r := by
      have h3 : 1 ≤ r := by omega
      zify [h3]
      nlinarith only [hr]
    omega

  have hstar_le : ∀ v ∈ A₀, ((K.erase A₀).filter (fun B => v ∈ B)).card ≤ 2 * r - 1 := by
    intro v hvA₀
    let Sv := (K.erase A₀).filter (fun B => v ∈ B)
    have hpw : (Sv : Set (Finset (Fin n))).PairwiseDisjoint (fun B => B.erase v) := by
      intro B hB C hC hBC
      obtain ⟨hBe, hvB⟩ := zz0.mp hB
      obtain ⟨hCe, hvC⟩ := zz0.mp hC
      change Disjoint (B.erase v) (C.erase v)
      rw [zz17]
      intro y hyB hyC
      obtain ⟨hyv, hyB'⟩ := zz4.mp hyB
      obtain ⟨_, hyC'⟩ := zz4.mp hyC
      have h2 : ({v, y} : Finset (Fin n)) ⊆ B ∩ C := by
        intro z hz
        simp only [zz9, zz6] at hz
        rcases hz with rfl | rfl
        · exact zz3.mpr ⟨hvB, hvC⟩
        · exact zz3.mpr ⟨hyB', hyC'⟩
      have hc := zz5 h2
      rw [zz13 (Ne.symm hyv)] at hc
      have := hlin B (zz1 hBe) C (zz1 hCe) hBC
      omega
    have hsub : Sv.biUnion (fun B => B.erase v) ⊆ zz14 \ A₀ := by
      intro y hy
      obtain ⟨B, hB, hyB⟩ := Finset.mem_biUnion.mp hy
      obtain ⟨hBe, hvB⟩ := zz0.mp hB
      obtain ⟨hBA₀, hBK⟩ := zz4.mp hBe
      obtain ⟨hyv, hyB'⟩ := zz4.mp hyB
      refine zz16.mpr ⟨zz2 y, fun hyA₀ => ?_⟩
      have h2 : ({v, y} : Finset (Fin n)) ⊆ A₀ ∩ B := by
        intro z hz
        simp only [zz9, zz6] at hz
        rcases hz with rfl | rfl
        · exact zz3.mpr ⟨hvA₀, hvB⟩
        · exact zz3.mpr ⟨hyA₀, hyB'⟩
      have hc := zz5 h2
      rw [zz13 (Ne.symm hyv)] at hc
      have := hlin A₀ hA₀ B hBK hBA₀.symm
      omega
    have hbud : Sv.card * (r - 1) ≤ n - r := by
      calc Sv.card * (r - 1) = ∑ _B ∈ Sv, (r - 1) := by simp
        _ ≤ ∑ B ∈ Sv, (B.erase v).card := by
            refine zz8 fun B hB => ?_
            obtain ⟨hBe, hvB⟩ := zz0.mp hB
            rw [zz7 hvB]
            have := hsize B (zz1 hBe)
            omega
        _ = (Sv.biUnion (fun B => B.erase v)).card := (zz21 hpw).symm
        _ ≤ (zz14 \ A₀).card := zz5 hsub
        _ = n - r := by
            rw [zz18 (zz19 A₀), zz20,
              Fintype.card_fin, hA₀_card]
    have hnr2 : n - r = (2 * r - 1) * (r - 1) := by
      have h1 : 2 * r ≤ 2 * r * r := by nlinarith only [hr]
      have h2 : r ≤ n := by
        zify [h1] at hn
        have : (r : ℤ) ≤ 2 * (r : ℤ) * (r : ℤ) - 2 * (r : ℤ) + 1 := by nlinarith only [hr]
        omega
      zify [h1, h2, (show 1 ≤ 2 * r by omega), (show 1 ≤ r by omega)] at hn ⊢
      nlinarith only [hn]
    rw [hnr2] at hbud
    exact Nat.le_of_mul_le_mul_right hbud (by omega)
  have hcover : K.erase A₀ ⊆ A₀.biUnion (fun v => (K.erase A₀).filter (fun B => v ∈ B)) := by
    intro B hBe
    obtain ⟨v, hv⟩ := hmeet B hBe
    obtain ⟨hvA₀, hvB⟩ := zz3.mp hv
    exact Finset.mem_biUnion.mpr ⟨v, hvA₀, zz0.mpr ⟨hBe, hvB⟩⟩
  have hcard_le : 2 * n - 1 ≤ r * (2 * r - 1) := by
    calc 2 * n - 1 = (K.erase A₀).card := by rw [zz7 hA₀, hK]
      _ ≤ (A₀.biUnion (fun v => (K.erase A₀).filter (fun B => v ∈ B))).card :=
          zz5 hcover
      _ ≤ ∑ v ∈ A₀, ((K.erase A₀).filter (fun B => v ∈ B)).card := Finset.card_biUnion_le
      _ ≤ ∑ _v ∈ A₀, (2 * r - 1) := zz8 hstar_le
      _ = r * (2 * r - 1) := by rw [Finset.sum_const, hA₀_card, smul_eq_mul]
  have h1 : 2 * r ≤ 2 * r * r := by nlinarith
  zify [h1, (show 1 ≤ 2 * n by omega), (show 1 ≤ 2 * r by omega)] at hn hcard_le
  nlinarith

theorem n15_card_le_27 (K : Finset (Finset (Fin 15)))
    (hwit : ∃ T ∈ K, T.card = 3)
    (hsize : ∀ A ∈ K, 3 ≤ A.card)
    (hlin : ∀ A ∈ K, ∀ B ∈ K, A ≠ B → (A ∩ B).card ≤ 1)
    (htri : ¬ ∃ S ⊆ K, S.card = 3 ∧ ∀ A ∈ S, ∀ B ∈ S, A ≠ B → Disjoint A B)
    (hgreedy : ∀ {T : Finset (Fin 15)}, T ∈ K → T.card = 3 →
      ∀ {p₁ p₂ p₃ : Fin 15}, p₁ ∈ T → p₂ ∈ T → p₃ ∈ T → p₁ ≠ p₂ → p₁ ≠ p₃ → p₂ ≠ p₃ →
      ((K.erase T).filter (fun A => p₁ ∈ A)).Nonempty →
      ∃ a : ℕ, 2 ≤ a ∧ ((K.erase T).filter (fun A => p₁ ∈ A)).card * a ≤ 12 ∧
        (a < ((K.erase T).filter (fun A => p₂ ∈ A)).card →
          (((K.erase T).filter (fun A => p₂ ∈ A)).card - a) *
            (((K.erase T).filter (fun A => p₃ ∈ A)).card - a) + a * 2 ≤ 12)) :
    K.card ≤ 27 := by
  obtain ⟨T, hT, hTcard⟩ := hwit
  let Star (p : Fin 15) : Finset (Finset (Fin 15)) := (K.erase T).filter (fun A => p ∈ A)
  let Hit := (K.erase T).filter (fun A => (T ∩ A).Nonempty)
  let Disj := (K.erase T).filter (fun A => Disjoint T A)
  let W : Finset (Fin 15) := zz14 \ T
  have hW_card : W.card = 12 := by
    rw [zz18 (zz19 T), zz20, Fintype.card_fin, hTcard]
  have hpart : (K.erase T).card = Hit.card + Disj.card := by
    have hdisj_eq : Disj = (K.erase T).filter (fun A => ¬ (T ∩ A).Nonempty) := by
      ext A
      simp only [Disj, zz0, Finset.not_nonempty_iff_eq_empty,
        Finset.disjoint_iff_inter_eq_empty]
    rw [hdisj_eq]
    exact (Finset.card_filter_add_card_filter_not (s := K.erase T)
      (p := fun A => (T ∩ A).Nonempty)).symm
  have hKcard : K.card = 1 + Hit.card + Disj.card := by
    have := Finset.card_erase_add_one hT
    omega
  have hDisj_subW : ∀ A ∈ Disj, A ⊆ W := by
    intro A hA v hv
    have hd : Disjoint T A := (zz0.mp hA).2
    exact zz16.mpr ⟨zz2 v, fun hvT => zz17.mp hd hvT hv⟩
  have hDisj_size : ∀ A ∈ Disj, 3 ≤ A.card := fun A hA =>
    hsize A (zz1 (zz0.mp hA).1)
  have hDisj_lin : ∀ A ∈ Disj, ∀ B ∈ Disj, A ≠ B → (A ∩ B).card ≤ 1 := fun A hA B hB =>
    hlin A (zz1 (zz0.mp hA).1)
      B (zz1 (zz0.mp hB).1)
  have hDisj_inter : ∀ A ∈ Disj, ∀ B ∈ Disj, A ≠ B → (A ∩ B).Nonempty := by
    intro A hA B hB hAB
    by_contra hnot
    have hAB_disj : Disjoint A B :=
      Finset.disjoint_iff_inter_eq_empty.mpr (Finset.not_nonempty_iff_eq_empty.mp hnot)
    obtain ⟨hAe, hTA⟩ := zz0.mp hA
    obtain ⟨hBe, hTB⟩ := zz0.mp hB
    obtain ⟨hAT, hAK⟩ := zz4.mp hAe
    obtain ⟨hBT, hBK⟩ := zz4.mp hBe
    apply htri
    refine ⟨{T, A, B}, ?_, ?_, ?_⟩
    · intro Z hZ
      simp only [zz9, zz6] at hZ
      rcases hZ with rfl | rfl | rfl <;> assumption
    · rw [Finset.card_insert_of_notMem (by simp [hAT.symm, hBT.symm]), zz13 hAB]
    · intro X hX Y hY hXY
      simp only [zz9, zz6] at hX hY
      rcases hX with rfl | rfl | rfl <;> rcases hY with rfl | rfl | rfl
      · exact (hXY rfl).elim
      · exact hTA
      · exact hTB
      · exact hTA.symm
      · exact (hXY rfl).elim
      · exact hAB_disj
      · exact hTB.symm
      · exact hAB_disj.symm
      · exact (hXY rfl).elim
  have hDisj_le11 : Disj.card ≤ 11 :=
    pairwise_inter_12_le_11 Disj W hW_card hDisj_subW hDisj_size hDisj_lin hDisj_inter

  have hTne : T.Nonempty := Finset.card_pos.mp (by omega)
  obtain ⟨p₁, hp₁T, hp₁max⟩ := zz22 T (fun p => (Star p).card) hTne
  have hT₁_card : (T.erase p₁).card = 2 := by rw [zz7 hp₁T, hTcard]
  obtain ⟨p₂, hp₂T₁, hp₂max⟩ := zz22 (T.erase p₁) (fun p => (Star p).card)
    (Finset.card_pos.mp (by omega))
  obtain ⟨hp₂₁, hp₂T⟩ := zz4.mp hp₂T₁
  have hT₂_card : ((T.erase p₁).erase p₂).card = 1 := by
    rw [zz7 hp₂T₁, hT₁_card]
  obtain ⟨p₃, hp₃_eq⟩ := Finset.card_eq_one.mp hT₂_card
  have hp₃T₂ : p₃ ∈ (T.erase p₁).erase p₂ := by rw [hp₃_eq]; simp
  obtain ⟨hp₃₂, hp₃T₁⟩ := zz4.mp hp₃T₂
  obtain ⟨hp₃₁, hp₃T⟩ := zz4.mp hp₃T₁
  have he₂₁ : (Star p₂).card ≤ (Star p₁).card := hp₁max p₂ hp₂T
  have he₃₂ : (Star p₃).card ≤ (Star p₂).card := hp₂max p₃ hp₃T₁
  have hHit_le : Hit.card ≤ (Star p₁).card + (Star p₂).card + (Star p₃).card := by
    have hsub : Hit ⊆ T.biUnion Star := by
      intro A hA
      obtain ⟨hAe, p, hp⟩ := zz0.mp hA
      obtain ⟨hpT, hpA⟩ := zz3.mp hp
      exact Finset.mem_biUnion.mpr ⟨p, hpT, zz0.mpr ⟨hAe, hpA⟩⟩
    have hsum : ∑ p ∈ T, (Star p).card = (Star p₁).card + (Star p₂).card + (Star p₃).card := by
      rw [← zz15 T (fun p => (Star p).card) hp₁T,
          ← zz15 (T.erase p₁) (fun p => (Star p).card) hp₂T₁, hp₃_eq,
          Finset.sum_singleton, add_assoc]
    calc Hit.card ≤ (T.biUnion Star).card := zz5 hsub
      _ ≤ ∑ p ∈ T, (Star p).card := Finset.card_biUnion_le
      _ = (Star p₁).card + (Star p₂).card + (Star p₃).card := hsum

  have hpw₁ : (Star p₁ : Set (Finset (Fin 15))).PairwiseDisjoint (fun A => A.erase p₁) := by
    intro A hA B hB hAB
    obtain ⟨hAe, hpA⟩ := zz0.mp hA
    obtain ⟨hBe, hpB⟩ := zz0.mp hB
    change Disjoint (A.erase p₁) (B.erase p₁)
    rw [zz17]
    intro q hqA hqB
    obtain ⟨hqp, hqA'⟩ := zz4.mp hqA
    obtain ⟨_, hqB'⟩ := zz4.mp hqB
    have h2 : ({p₁, q} : Finset (Fin 15)) ⊆ A ∩ B := by
      intro z hz
      simp only [zz9, zz6] at hz
      rcases hz with rfl | rfl
      · exact zz3.mpr ⟨hpA, hpB⟩
      · exact zz3.mpr ⟨hqA', hqB'⟩
    have hc := zz5 h2
    rw [zz13 (Ne.symm hqp)] at hc
    have := hlin A (zz1 hAe) B (zz1 hBe) hAB
    omega
  have hsubW₁ : ∀ A ∈ Star p₁, A.erase p₁ ⊆ W := by
    intro A hA q hq
    obtain ⟨hAe, hpA⟩ := zz0.mp hA
    obtain ⟨hAT, hAK⟩ := zz4.mp hAe
    obtain ⟨hqp, hqA⟩ := zz4.mp hq
    refine zz16.mpr ⟨zz2 q, fun hqT => ?_⟩
    have h2 : ({p₁, q} : Finset (Fin 15)) ⊆ T ∩ A := by
      intro z hz
      simp only [zz9, zz6] at hz
      rcases hz with rfl | rfl
      · exact zz3.mpr ⟨hp₁T, hpA⟩
      · exact zz3.mpr ⟨hqT, hqA⟩
    have hc := zz5 h2
    rw [zz13 (Ne.symm hqp)] at hc
    have := hlin T hT A hAK hAT.symm
    omega
  have hbiU_sub : (Star p₁).biUnion (fun A => A.erase p₁) ⊆ W := by
    intro q hq
    obtain ⟨A, hA, hqA⟩ := Finset.mem_biUnion.mp hq
    exact hsubW₁ A hA hqA
  have hge2₁ : ∀ A ∈ Star p₁, 2 ≤ (A.erase p₁).card := by
    intro A hA
    obtain ⟨hAe, hpA⟩ := zz0.mp hA
    rw [zz7 hpA]
    have := hsize A (zz1 hAe)
    omega
  have he₁_cap : 2 * (Star p₁).card ≤ 12 := by
    calc 2 * (Star p₁).card = ∑ _A ∈ Star p₁, 2 := by simp [mul_comm]
      _ ≤ ∑ A ∈ Star p₁, (A.erase p₁).card := zz8 hge2₁
      _ = ((Star p₁).biUnion (fun A => A.erase p₁)).card := (zz21 hpw₁).symm
      _ ≤ W.card := zz5 hbiU_sub
      _ = 12 := hW_card
  by_cases he₁5 : (Star p₁).card ≤ 5
  · omega
  · have he₁6 : (Star p₁).card = 6 := by omega

    obtain ⟨a, ha_ge, ha_bud, h3star⟩ :=
      hgreedy hT hTcard hp₁T hp₂T hp₃T hp₂₁.symm hp₃₁.symm hp₃₂.symm
        (Finset.card_pos.mp (by change 0 < (Star p₁).card; omega))
    have ha2 : a = 2 := by
      dsimp [Star] at he₁6
      rw [he₁6] at ha_bud
      omega
    have hHit_le16 : Hit.card ≤ 16 := by
      dsimp [Star] at h3star he₁6 he₂₁ he₃₂ hHit_le
      rw [ha2] at h3star
      by_cases he2_le4 : ((K.erase T).filter (fun A => p₂ ∈ A)).card ≤ 4
      · omega
      · have hgt2 : 2 < ((K.erase T).filter (fun A => p₂ ∈ A)).card := by omega
        have hmul := h3star hgt2
        have he2_cases : ((K.erase T).filter (fun A => p₂ ∈ A)).card = 5 ∨
            ((K.erase T).filter (fun A => p₂ ∈ A)).card = 6 := by omega
        rcases he2_cases with h5 | h6
        · rw [h5] at hmul; omega
        · rw [h6] at hmul; omega

    have hsum12 : ∑ A ∈ Star p₁, (A.erase p₁).card = 12 := by
      have hlo : 12 ≤ ∑ A ∈ Star p₁, (A.erase p₁).card := by
        calc 12 = ∑ _A ∈ Star p₁, 2 := by simp [he₁6]
          _ ≤ ∑ A ∈ Star p₁, (A.erase p₁).card := zz8 hge2₁
      have hhi : ∑ A ∈ Star p₁, (A.erase p₁).card ≤ 12 := by
        rw [← zz21 hpw₁]
        exact (zz5 hbiU_sub).trans hW_card.le
      omega
    have heq2 : ∀ A ∈ Star p₁, (A.erase p₁).card = 2 := by
      intro A hA
      by_contra hne2
      have hgt2 : 3 ≤ (A.erase p₁).card := by have := hge2₁ A hA; omega
      have hsplit : ∑ B ∈ Star p₁, (B.erase p₁).card =
          (A.erase p₁).card + ∑ B ∈ (Star p₁).erase A, (B.erase p₁).card :=
        (zz15 (Star p₁) (fun B => (B.erase p₁).card) hA).symm
      have hrest : 10 ≤ ∑ B ∈ (Star p₁).erase A, (B.erase p₁).card := by
        calc 10 = ∑ _B ∈ (Star p₁).erase A, 2 := by
              rw [Finset.sum_const, zz7 hA, he₁6]; simp
          _ ≤ ∑ B ∈ (Star p₁).erase A, (B.erase p₁).card :=
              zz8 fun B hB => hge2₁ B (zz1 hB)
      omega
    have hbiU_eq : (Star p₁).biUnion (fun A => A.erase p₁) = W := by
      refine Finset.eq_of_subset_of_card_le hbiU_sub ?_
      rw [zz21 hpw₁, hsum12, hW_card]
    have hcover_W : ∀ x ∈ W, ∃ A ∈ Star p₁, x ∈ A.erase p₁ := by
      intro x hxW
      rw [← hbiU_eq] at hxW
      exact Finset.mem_biUnion.mp hxW
    have hpair_W : ∀ x ∈ W, ∃ y ∈ W, y ≠ x ∧ ∃ A ∈ Star p₁, A.erase p₁ = {x, y} := by
      intro x hxW
      obtain ⟨A, hA, hxA⟩ := hcover_W x hxW
      have hc1 : ((A.erase p₁).erase x).card = 1 := by
        rw [zz7 hxA, heq2 A hA]
      obtain ⟨y, hy_eq⟩ := Finset.card_eq_one.mp hc1
      have hy_mem : y ∈ (A.erase p₁).erase x := by rw [hy_eq]; simp
      obtain ⟨hyx, hyA⟩ := zz4.mp hy_mem
      have hAe : A.erase p₁ = {x, y} := by
        rw [← Finset.insert_erase hxA, hy_eq]
      exact ⟨y, hsubW₁ A hA hyA, hyx, A, hA, hAe⟩
    let partner : Fin 15 → Fin 15 := fun x =>
      if hx : x ∈ W then Classical.choose (hpair_W x hx) else x
    have hpart_spec : ∀ x (hx : x ∈ W),
        partner x ∈ W ∧ partner x ≠ x ∧ ∃ A ∈ Star p₁, A.erase p₁ = {x, partner x} := by
      intro x hx
      simpa [partner, dif_pos hx] using Classical.choose_spec (hpair_W x hx)
    have hpart_invol : ∀ x ∈ W, partner (partner x) = x := by
      intro x hx
      obtain ⟨hyW, hyx, A, hA, hAe⟩ := hpart_spec x hx
      obtain ⟨_, hzy, B, hB, hBe⟩ := hpart_spec (partner x) hyW
      have hAB : A = B := by
        by_contra hne
        have hdis := hpw₁ hA hB hne
        have h1 : partner x ∈ A.erase p₁ := by rw [hAe]; simp
        have h2 : partner x ∈ B.erase p₁ := by rw [hBe]; simp
        exact zz17.mp hdis h1 h2
      subst hAB
      have hmem : partner (partner x) ∈ ({x, partner x} : Finset (Fin 15)) := by
        rw [← hAe, hBe]; simp
      simp only [zz9, zz6] at hmem
      rcases hmem with h1 | h2
      · exact h1
      · exact (hzy h2).elim
    have havoid : ∀ D ∈ Disj, ∀ x ∈ D, partner x ∉ D := by
      intro D hD x hxD hpxD
      have hxW : x ∈ W := hDisj_subW D hD hxD
      obtain ⟨_, hpx_ne, A, hA, hAe⟩ := hpart_spec x hxW
      obtain ⟨hAe_er, hpA⟩ := zz0.mp hA
      have hAK : A ∈ K := zz1 hAe_er
      have hDK : D ∈ K := zz1 (zz0.mp hD).1
      have hTD : Disjoint T D := (zz0.mp hD).2
      have hDA : D ≠ A := by
        intro hEq
        exact zz17.mp hTD hp₁T (hEq ▸ hpA)
      have hxA : x ∈ A := zz1 (by rw [hAe]; simp)
      have hpxA : partner x ∈ A := zz1 (by rw [hAe]; simp)
      have h2 : ({x, partner x} : Finset (Fin 15)) ⊆ D ∩ A := by
        intro z hz
        simp only [zz9, zz6] at hz
        rcases hz with rfl | rfl
        · exact zz3.mpr ⟨hxD, hxA⟩
        · exact zz3.mpr ⟨hpxD, hpxA⟩
      have hc := zz5 h2
      rw [zz13 (Ne.symm hpx_ne)] at hc
      have := hlin D hDK A hAK hDA
      omega
    have hDisj_le10 : Disj.card ≤ 10 :=
      pairwise_inter_12_avoid_pairs_le_10 Disj W hW_card hDisj_subW hDisj_size hDisj_lin
        hDisj_inter partner (fun x hx => (hpart_spec x hx).1) hpart_invol havoid
    omega

end E19Part3

namespace E19TutteBerge

open Finset
open scoped Classical

def disjGraph {n : ℕ} (K : Finset (Finset (Fin n))) : SimpleGraph K where
  Adj A B := A ≠ B ∧ Disjoint A.val B.val
  symm := ⟨fun _ _ h => ⟨h.1.symm, h.2.symm⟩⟩
  loopless := ⟨fun _ h => h.1 rfl⟩

def joinClique {V : Type*} (G : SimpleGraph V) (d : ℕ) : SimpleGraph (V ⊕ Fin d) where
  Adj x y := match x, y with
    | Sum.inl a, Sum.inl b => G.Adj a b
    | Sum.inr i, Sum.inr j => i ≠ j
    | Sum.inl _, Sum.inr _ => True
    | Sum.inr _, Sum.inl _ => True
  symm := ⟨by
    intro x y h
    cases x <;> cases y <;> simp only at h ⊢
    · exact G.adj_symm h
    · exact h.symm⟩
  loopless := ⟨by
    intro x h
    cases x <;> simp only at h
    · exact G.loopless.irrefl _ h
    · exact h rfl⟩

theorem matching_or_component_partition {n : ℕ} (K : Finset (Finset (Fin n)))
    (hgt : n < K.card) (hle : K.card ≤ 2 * n) :
    (∃ L R : Fin (K.card - n) → Finset (Fin n), (∀ i, L i ∈ K) ∧ (∀ i, R i ∈ K) ∧
      zz11 L ∧ zz11 R ∧ (∀ i j, L i ≠ R j) ∧
      ∀ i, Disjoint (L i) (R i)) ∨
    (∃ (S : Finset (Finset (Fin n))) (m : ℕ) (V : Fin m → Finset (Finset (Fin n))),
      S ⊆ K ∧
      (∀ c, (V c).Nonempty) ∧
      (∀ c, V c ⊆ K \ S) ∧
      (zz14.biUnion V = K \ S) ∧
      (∀ c₁ c₂, c₁ ≠ c₂ → Disjoint (V c₁) (V c₂)) ∧
      (∀ c₁ c₂, c₁ ≠ c₂ → ∀ A ∈ V c₁, ∀ B ∈ V c₂, ¬ Disjoint A B) ∧
      (n + 1 ≤ ∑ c : Fin m, ((V c).card + 1) / 2) ∧
      (∑ c : Fin m, (V c).card + S.card = K.card)) := by
  let G := disjGraph K
  let d := 2 * n - K.card
  let G' := joinClique G d
  by_cases hpm : ∃ M : SimpleGraph.Subgraph G', M.IsPerfectMatching
  · left
    obtain ⟨M, hM⟩ := hpm
    have hex : ∀ x : K ⊕ Fin d, ∃! y, M.Adj x y := SimpleGraph.Subgraph.isPerfectMatching_iff.mp hM
    choose partner hpart_adj hpart_uniq using hex
    have hpart_symm : ∀ x, partner (partner x) = x := by
      intro x
      exact (hpart_uniq (partner x) x (M.adj_symm (hpart_adj x))).symm
    have hpart_inj : zz11 partner := by
      intro x y h
      calc x = partner (partner x) := (hpart_symm x).symm
        _ = partner (partner y) := congrArg partner h
        _ = y := hpart_symm y
    have hpart_ne : ∀ x, partner x ≠ x := by
      intro x hEq
      have hadj := hpart_adj x
      rw [hEq] at hadj
      exact M.loopless.irrefl x hadj

    let X : Finset K := zz14.filter (fun a : K => ∃ b : K, partner (Sum.inl a) = Sum.inl b)
    let Y : Finset K := zz14.filter (fun a : K => ∃ j : Fin d, partner (Sum.inl a) = Sum.inr j)
    have hXY_card : X.card + Y.card = K.card := by
      have hYeq : Y = zz14.filter (fun a : K => ¬ ∃ b : K, partner (Sum.inl a) = Sum.inl b) := by
        ext a
        simp only [Y, zz0, zz2, true_and]
        cases h : partner (Sum.inl a) with
        | inl b => simp
        | inr j => simp
      rw [hYeq]
      have h := Finset.card_filter_add_card_filter_not (s := (zz14 : Finset K))
        (p := fun a : K => ∃ b : K, partner (Sum.inl a) = Sum.inl b)
      simpa [X, zz23] using h
    have hY_le : Y.card ≤ d := by
      by_cases hYne : Y.Nonempty
      · obtain ⟨a₀, ha₀⟩ := hYne
        obtain ⟨j₀, _⟩ := (zz0.mp ha₀).2
        have hY_in : ∀ a ∈ Y, ∃ j : Fin d, partner (Sum.inl a) = Sum.inr j := fun a ha =>
          (zz0.mp ha).2
        choose f hf using hY_in
        have hcard : Y.card ≤ (zz14 : Finset (Fin d)).card := by
          refine Finset.card_le_card_of_injOn (fun a => if ha : a ∈ Y then f a ha else j₀) ?_ ?_
          · intro a _; exact Finset.mem_coe.mpr (zz2 _)
          · intro a₁ ha₁ a₂ ha₂ hEq
            have ha₁' : a₁ ∈ Y := Finset.mem_coe.mp ha₁
            have ha₂' : a₂ ∈ Y := Finset.mem_coe.mp ha₂
            simp only [dif_pos ha₁', dif_pos ha₂'] at hEq
            have h1 := hf a₁ ha₁'
            have h2 := hf a₂ ha₂'
            rw [hEq] at h1
            exact Sum.inl.inj (hpart_inj (h1.trans h2.symm))
        simpa using hcard
      · rw [Finset.not_nonempty_iff_eq_empty.mp hYne, Finset.card_empty]
        exact Nat.zero_le d
    have hX_ge : 2 * (K.card - n) ≤ X.card := by omega

    have hX_pair : ∀ a ∈ X, ∃ b ∈ X, partner (Sum.inl a) = Sum.inl b := by
      intro a ha
      obtain ⟨b, hb⟩ := (zz0.mp ha).2
      have hbX : b ∈ X := by
        refine zz0.mpr ⟨zz2 b, a, ?_⟩
        rw [← hb, hpart_symm]
      exact ⟨b, hbX, hb⟩
    choose g hgX hg_eq using hX_pair

    let eK : K ≃ Fin K.card := Fintype.equivFinOfCardEq (zz23 K)
    let LeftSet : Finset K := X.filter (fun a => ∃ ha : a ∈ X, eK a < eK (g a ha))
    let RightSet : Finset K := X.filter (fun a => ∃ ha : a ∈ X, eK (g a ha) < eK a)
    have hg_inv : ∀ a (ha : a ∈ X), g (g a ha) (hgX a ha) = a := by
      intro a ha
      have h1 := hg_eq (g a ha) (hgX a ha)
      rw [← hg_eq a ha, hpart_symm] at h1
      exact Sum.inl.inj h1.symm
    have hg_ne : ∀ a (ha : a ∈ X), g a ha ≠ a := by
      intro a ha hEq
      have h1 := hg_eq a ha
      rw [hEq] at h1
      exact hpart_ne (Sum.inl a) h1
    have hLR_card : LeftSet.card = RightSet.card := by
      refine Finset.card_bij (fun a ha => g a (zz0.mp ha).1) ?_ ?_ ?_
      · intro a ha
        obtain ⟨haX, _, hlt⟩ := zz0.mp ha
        refine zz0.mpr ⟨hgX a haX, hgX a haX, ?_⟩
        rw [hg_inv a haX]
        exact hlt
      · intro a₁ ha₁ a₂ ha₂ hEq
        have h1 := (zz0.mp ha₁).1
        have h2 := (zz0.mp ha₂).1
        calc a₁ = g (g a₁ h1) (hgX a₁ h1) := (hg_inv a₁ h1).symm
          _ = g (g a₂ h2) (hgX a₂ h2) := by
              congr 1
          _ = a₂ := hg_inv a₂ h2
      · intro b hb
        obtain ⟨hbX, _, hlt⟩ := zz0.mp hb
        refine ⟨g b hbX, zz0.mpr ⟨hgX b hbX, hgX b hbX, ?_⟩, hg_inv b hbX⟩
        rw [hg_inv b hbX]
        exact hlt
    have hLR_sum : LeftSet.card + RightSet.card = X.card := by
      have hReq : RightSet = X.filter (fun a => ¬ ∃ ha : a ∈ X, eK a < eK (g a ha)) := by
        ext a
        simp only [RightSet, zz0]
        constructor
        · rintro ⟨haX, _, hlt⟩
          refine ⟨haX, ?_⟩
          rintro ⟨_, hlt'⟩
          exact lt_asymm hlt hlt'
        · rintro ⟨haX, hnot⟩
          refine ⟨haX, haX, ?_⟩
          have hne : eK a ≠ eK (g a haX) := fun h => hg_ne a haX (eK.injective h).symm
          have hge : ¬ eK a < eK (g a haX) := fun h => hnot ⟨haX, h⟩
          exact lt_of_le_of_ne (not_lt.mp hge) hne.symm
      rw [hReq]
      exact Finset.card_filter_add_card_filter_not (s := X)
        (p := fun a => ∃ ha : a ∈ X, eK a < eK (g a ha))
    have hL_ge : K.card - n ≤ LeftSet.card := by omega
    let eL : Fin LeftSet.card ≃ LeftSet := (LeftSet.equivFin).symm
    let inc : Fin (K.card - n) → LeftSet := fun i => eL (Fin.castLE hL_ge i)
    have hinc_inj : zz11 inc := eL.injective.comp (Fin.castLE_injective hL_ge)
    let Lfun : Fin (K.card - n) → Finset (Fin n) := fun i => (inc i).1.1
    let Rfun : Fin (K.card - n) → Finset (Fin n) :=
      fun i => (g (inc i).1 (zz0.mp (inc i).2).1).1
    refine ⟨Lfun, Rfun, fun i => (inc i).1.2,
      fun i => (g (inc i).1 (zz0.mp (inc i).2).1).2, ?_, ?_, ?_, ?_⟩
    · intro i j hEq
      exact hinc_inj (Subtype.ext (Subtype.ext hEq))
    · intro i j hEq
      have hgi : g (inc i).1 (zz0.mp (inc i).2).1 =
          g (inc j).1 (zz0.mp (inc j).2).1 := Subtype.ext hEq
      have hiX := (zz0.mp (inc i).2).1
      have hjX := (zz0.mp (inc j).2).1
      have h1 := hg_eq (inc i).1 hiX
      have h2 := hg_eq (inc j).1 hjX
      rw [hgi] at h1
      exact hinc_inj (Subtype.ext (Sum.inl.inj (hpart_inj (h1.trans h2.symm))))
    · intro i j hEq
      have heqK : (inc i).1 = g (inc j).1 (zz0.mp (inc j).2).1 := Subtype.ext hEq
      obtain ⟨hiX, _, hlti⟩ := zz0.mp (inc i).2
      obtain ⟨hjX, _, hltj⟩ := zz0.mp (inc j).2
      have hgj_R : g (inc j).1 hjX ∈ RightSet := by
        refine zz0.mpr ⟨hgX _ hjX, hgX _ hjX, ?_⟩
        rw [hg_inv _ hjX]
        exact hltj
      rw [← heqK] at hgj_R
      obtain ⟨_, _, hlti'⟩ := zz0.mp hgj_R
      exact lt_asymm hlti hlti'
    · intro i
      have hiX := (zz0.mp (inc i).2).1
      have hadjM := hpart_adj (Sum.inl (inc i).1)
      have hadjG' := M.adj_sub hadjM
      rw [hg_eq (inc i).1 hiX] at hadjG'
      have hadjG : G.Adj (inc i).1 (g (inc i).1 hiX) := hadjG'
      exact hadjG.2
  · right
    have hviol_ex : ∃ U' : Set (K ⊕ Fin d), G'.IsTutteViolator U' := by
      by_contra hno
      push Not at hno
      exact hpm ((SimpleGraph.tutte (G := G')).mpr hno)
    obtain ⟨U', hviol⟩ := hviol_ex

    have hinr_sub : ∀ j : Fin d, Sum.inr j ∈ U' := by
      by_contra hnot
      push Not at hnot
      obtain ⟨j₀, hj₀⟩ := hnot
      let H := ((⊤ : G'.Subgraph).deleteVerts U').coe
      have hconn : ∀ v w : ((⊤ : G'.Subgraph).deleteVerts U').verts, H.Reachable v w := by
        intro v w
        have hmem : Sum.inr j₀ ∈ ((⊤ : G'.Subgraph).deleteVerts U').verts := by
          simp [hj₀]
        let z₀ : ((⊤ : G'.Subgraph).deleteVerts U').verts := ⟨Sum.inr j₀, hmem⟩
        have hadj_z : ∀ x : ((⊤ : G'.Subgraph).deleteVerts U').verts, x ≠ z₀ → H.Adj x z₀ := by
          intro x hxz
          have hne : x.1 ≠ Sum.inr j₀ := fun h => hxz (Subtype.ext h)
          have hxnotU : x.1 ∉ U' := by simpa using x.2
          have hgadj : G'.Adj x.1 (Sum.inr j₀) := by
            cases hx : x.1 with
            | inl a => trivial
            | inr j => exact fun h => hne (by rw [hx, h])
          simpa [H, z₀] using And.intro hxnotU (And.intro hj₀ hgadj)
        have hreach_z : ∀ x, H.Reachable x z₀ := by
          intro x
          by_cases hx : x = z₀
          · rw [hx]
          · exact (hadj_z x hx).reachable
        exact (hreach_z v).trans (hreach_z w).symm
      have hsub_cc : Subsingleton H.ConnectedComponent := by
        refine ⟨fun c₁ c₂ => ?_⟩
        induction c₁ using SimpleGraph.ConnectedComponent.ind with
        | _ v =>
          induction c₂ using SimpleGraph.ConnectedComponent.ind with
          | _ w => exact SimpleGraph.ConnectedComponent.sound (hconn v w)
      have hodd_le1 : H.oddComponents.ncard ≤ 1 := by
        calc H.oddComponents.ncard
            ≤ (Set.univ : Set H.ConnectedComponent).ncard := Set.ncard_le_ncard (Set.subset_univ _)
          _ = Nat.card H.ConnectedComponent := Set.ncard_univ _
          _ = Fintype.card H.ConnectedComponent := Nat.card_eq_fintype_card
          _ ≤ 1 := Fintype.card_le_one_iff_subsingleton.mpr hsub_cc
      have hviol' : U'.ncard < H.oddComponents.ncard := hviol
      have hU0 : U'.ncard = 0 := by omega
      have hodd1 : H.oddComponents.ncard = 1 := by omega
      have hUemp : U' = ∅ := (Set.ncard_eq_zero (Set.toFinite U')).mp hU0
      have hcard_H : Nat.card ((⊤ : G'.Subgraph).deleteVerts U').verts = 2 * n := by
        have hv_eq : ((⊤ : G'.Subgraph).deleteVerts U').verts = Set.univ := by
          simp [hUemp]
        rw [hv_eq, Nat.card_coe_set_eq, Set.ncard_univ, Nat.card_eq_fintype_card,
          Fintype.card_sum, zz23, Fintype.card_fin]
        omega
      have hodd_card := (SimpleGraph.odd_ncard_oddComponents (G := H)).mp (by rw [hodd1]; exact odd_one)
      rw [hcard_H] at hodd_card
      exact (Nat.not_even_iff_odd.mpr hodd_card) (even_two_mul n)

    let S_K : Finset K := zz14.filter (fun a : K => Sum.inl a ∈ U')
    let S : Finset (Finset (Fin n)) := S_K.image Subtype.val
    have hS_sub : S ⊆ K := by
      intro A hA
      obtain ⟨a, _, rfl⟩ := zz10.mp hA
      exact a.2
    have hS_card : S.card = S_K.card := Finset.card_image_of_injective S_K Subtype.val_injective
    have hU'_card : U'.ncard = S.card + d := by
      rw [hS_card]
      have hUeq : U' = (Sum.inl '' (S_K : Set K)) ∪ (Sum.inr '' (Set.univ : Set (Fin d))) := by
        ext x
        cases x with
        | inl a => simp [S_K]
        | inr j => simp [hinr_sub j]
      rw [hUeq, Set.ncard_union_eq]
      · rw [Set.ncard_image_of_injective _ Sum.inl_injective,
            Set.ncard_image_of_injective _ Sum.inr_injective,
            Set.ncard_coe_finset, Set.ncard_univ, Nat.card_eq_fintype_card, Fintype.card_fin]
      · rw [Set.disjoint_left]
        rintro _ ⟨a, _, rfl⟩ ⟨j, _, h⟩
        exact Sum.inl_ne_inr h.symm

    let H := ((⊤ : G'.Subgraph).deleteVerts U').coe
    let m := Fintype.card H.ConnectedComponent
    let eCC : Fin m ≃ H.ConnectedComponent := (Fintype.equivFin H.ConnectedComponent).symm

    have hv_inl : ∀ v : ((⊤ : G'.Subgraph).deleteVerts U').verts, ∃ a : K, v.1 = Sum.inl a ∧ a ∉ S_K := by
      intro v
      cases hv : v.1 with
      | inl a =>
        refine ⟨a, rfl, ?_⟩
        intro haS
        have hvU : Sum.inl a ∉ U' := by
          have := v.2
          simp [hv] at this
          exact this
        exact hvU (zz0.mp haS).2
      | inr j =>
        have hvU : Sum.inr j ∉ U' := by
          have := v.2
          simp [hv] at this
          exact this
        exact (hvU (hinr_sub j)).elim
    let blockOf (v : ((⊤ : G'.Subgraph).deleteVerts U').verts) : Finset (Fin n) :=
      match v.1 with
      | Sum.inl a => a.1
      | Sum.inr _ => ∅
    have hblock_inj : zz11 blockOf := by
      intro v₁ v₂ hEq
      obtain ⟨a₁, ha₁, _⟩ := hv_inl v₁
      obtain ⟨a₂, ha₂, _⟩ := hv_inl v₂
      have h1 : blockOf v₁ = a₁.1 := by simp [blockOf, ha₁]
      have h2 : blockOf v₂ = a₂.1 := by simp [blockOf, ha₂]
      have haEq : a₁ = a₂ := Subtype.ext (by rw [← h1, ← h2, hEq])
      exact Subtype.ext (by rw [ha₁, ha₂, haEq])
    let V (c : Fin m) : Finset (Finset (Fin n)) :=
      (zz14.filter (fun v => H.connectedComponentMk v = eCC c)).image blockOf
    have hV_card : ∀ c, (V c).card = (zz14.filter (fun v => H.connectedComponentMk v = eCC c)).card :=
      fun c => Finset.card_image_of_injective _ hblock_inj
    have hV_supp_ncard : ∀ c, (V c).card = (eCC c).supp.ncard := by
      intro c
      rw [hV_card c, ← Set.ncard_coe_finset]
      congr 1
      ext v
      simp [SimpleGraph.ConnectedComponent.mem_supp_iff]
    refine ⟨S, m, V, hS_sub, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
    ·
      intro c
      obtain ⟨v, hv⟩ := (eCC c).exists_rep
      exact ⟨blockOf v, zz10.mpr ⟨v, zz0.mpr ⟨zz2 v, hv⟩, rfl⟩⟩
    ·
      intro c A hA
      obtain ⟨v, _, rfl⟩ := zz10.mp hA
      obtain ⟨a, ha, hanS⟩ := hv_inl v
      have hb : blockOf v = a.1 := by simp [blockOf, ha]
      rw [hb]
      refine zz16.mpr ⟨a.2, ?_⟩
      intro haS
      obtain ⟨b, hbS, hba⟩ := zz10.mp haS
      have hEq : a = b := Subtype.ext hba.symm
      exact hanS (hEq ▸ hbS)
    ·
      ext A
      simp only [Finset.mem_biUnion, zz2, true_and, zz16]
      constructor
      · rintro ⟨c, hA⟩
        obtain ⟨v, _, rfl⟩ := zz10.mp hA
        obtain ⟨a, ha, hanS⟩ := hv_inl v
        have hb : blockOf v = a.1 := by simp [blockOf, ha]
        rw [hb]
        refine ⟨a.2, ?_⟩
        intro haS
        obtain ⟨b, hbS, hba⟩ := zz10.mp haS
        exact hanS ((Subtype.ext hba.symm : a = b) ▸ hbS)
      · rintro ⟨hAK, hAnS⟩
        let a : K := ⟨A, hAK⟩
        have ha_notU : Sum.inl a ∉ U' := by
          intro hU
          exact hAnS (zz10.mpr ⟨a, zz0.mpr ⟨zz2 a, hU⟩, rfl⟩)
        let v : ((⊤ : G'.Subgraph).deleteVerts U').verts := ⟨Sum.inl a, by simp [ha_notU]⟩
        refine ⟨eCC.symm (H.connectedComponentMk v), ?_⟩
        refine zz10.mpr ⟨v, zz0.mpr ⟨zz2 v, by simp⟩, ?_⟩
        simp [blockOf, v, a]
    ·
      intro c₁ c₂ hne
      rw [zz17]
      intro A hA₁ hA₂
      obtain ⟨v₁, hv₁, rfl⟩ := zz10.mp hA₁
      obtain ⟨v₂, hv₂, hEq⟩ := zz10.mp hA₂
      have hvEq : v₁ = v₂ := hblock_inj hEq.symm
      have hc₁ := (zz0.mp hv₁).2
      have hc₂ := (zz0.mp hv₂).2
      rw [hvEq] at hc₁
      exact hne (eCC.injective (hc₁.symm.trans hc₂))
    ·
      intro c₁ c₂ hne A hA B hB hDisj
      obtain ⟨v₁, hv₁, rfl⟩ := zz10.mp hA
      obtain ⟨v₂, hv₂, rfl⟩ := zz10.mp hB
      obtain ⟨a₁, ha₁, _⟩ := hv_inl v₁
      obtain ⟨a₂, ha₂, _⟩ := hv_inl v₂
      have hb₁ : blockOf v₁ = a₁.1 := by simp [blockOf, ha₁]
      have hb₂ : blockOf v₂ = a₂.1 := by simp [blockOf, ha₂]
      rw [hb₁, hb₂] at hDisj
      have ha_ne : a₁ ≠ a₂ := by
        intro hEq
        have hvEq : v₁ = v₂ := Subtype.ext (by rw [ha₁, ha₂, hEq])
        have hc₁ := (zz0.mp hv₁).2
        have hc₂ := (zz0.mp hv₂).2
        rw [hvEq] at hc₁
        exact hne (eCC.injective (hc₁.symm.trans hc₂))
      have hadj : H.Adj v₁ v₂ := by
        have hv1U : v₁.1 ∉ U' := by simpa using v₁.2
        have hv2U : v₂.1 ∉ U' := by simpa using v₂.2
        have hg : G'.Adj v₁.1 v₂.1 := by
          rw [ha₁, ha₂]
          exact (⟨ha_ne, hDisj⟩ : G.Adj a₁ a₂)
        simpa [H] using And.intro hv1U (And.intro hv2U hg)
      have hcc_eq : H.connectedComponentMk v₁ = H.connectedComponentMk v₂ :=
        SimpleGraph.ConnectedComponent.sound hadj.reachable
      have hc₁ := (zz0.mp hv₁).2
      have hc₂ := (zz0.mp hv₂).2
      exact hne (eCC.injective (hc₁.symm.trans (hcc_eq.trans hc₂)))
    ·
      have hsum_V : ∑ c : Fin m, (V c).card = K.card - S.card := by
        have hpw : ((zz14 : Finset (Fin m)) : Set (Fin m)).PairwiseDisjoint V := by
          intro c₁ _ c₂ _ hne
          change Disjoint (V c₁) (V c₂)
          rw [zz17]
          intro A hA₁ hA₂
          obtain ⟨v₁, hv₁, rfl⟩ := zz10.mp hA₁
          obtain ⟨v₂, hv₂, hEq⟩ := zz10.mp hA₂
          have hvEq : v₁ = v₂ := hblock_inj hEq.symm
          have hc₁ := (zz0.mp hv₁).2
          have hc₂ := (zz0.mp hv₂).2
          rw [hvEq] at hc₁
          exact hne (eCC.injective (hc₁.symm.trans hc₂))
        have hbiU : zz14.biUnion V = K \ S := by
          ext A
          simp only [Finset.mem_biUnion, zz2, true_and, zz16]
          constructor
          · rintro ⟨c, hA⟩
            obtain ⟨v, _, rfl⟩ := zz10.mp hA
            obtain ⟨a, ha, hanS⟩ := hv_inl v
            have hb : blockOf v = a.1 := by simp [blockOf, ha]
            rw [hb]
            refine ⟨a.2, ?_⟩
            intro haS
            obtain ⟨b, hbS, hba⟩ := zz10.mp haS
            exact hanS ((Subtype.ext hba.symm : a = b) ▸ hbS)
          · rintro ⟨hAK, hAnS⟩
            let a : K := ⟨A, hAK⟩
            have ha_notU : Sum.inl a ∉ U' := by
              intro hU
              exact hAnS (zz10.mpr ⟨a, zz0.mpr ⟨zz2 a, hU⟩, rfl⟩)
            let v : ((⊤ : G'.Subgraph).deleteVerts U').verts := ⟨Sum.inl a, by simp [ha_notU]⟩
            refine ⟨eCC.symm (H.connectedComponentMk v), ?_⟩
            refine zz10.mpr ⟨v, zz0.mpr ⟨zz2 v, by simp⟩, ?_⟩
            simp [blockOf, v, a]
        rw [← zz21 hpw, hbiU, zz18 hS_sub]
      have hodd_count : ∑ c : Fin m, (if Odd (V c).card then 1 else 0) = H.oddComponents.ncard := by
        rw [Finset.sum_boole, Nat.cast_id]
        have hEq : H.oddComponents = eCC '' ((zz14.filter (fun c : Fin m => Odd (V c).card)) : Set (Fin m)) := by
          ext cc
          simp only [Set.mem_image, Finset.mem_coe, zz0, zz2, true_and]
          constructor
          · intro hcc
            refine ⟨eCC.symm cc, ?_, by simp⟩
            rw [hV_supp_ncard]
            simpa using hcc
          · rintro ⟨c, hc, rfl⟩
            rw [hV_supp_ncard] at hc
            exact hc
        rw [hEq, Set.ncard_image_of_injective _ eCC.injective, Set.ncard_coe_finset]
      have h2sum : 2 * ∑ c : Fin m, ((V c).card + 1) / 2 =
          ∑ c : Fin m, (V c).card + ∑ c : Fin m, (if Odd (V c).card then 1 else 0) := by
        rw [Finset.mul_sum, ← Finset.sum_add_distrib]
        refine zz12 rfl fun c _ => ?_
        by_cases ho : Odd (V c).card
        · obtain ⟨t, ht⟩ := ho
          rw [if_pos ⟨t, ht⟩, ht]
          omega
        · rw [if_neg ho]
          have hev : Even (V c).card := Nat.not_odd_iff_even.mp ho
          obtain ⟨t, ht⟩ := hev
          rw [ht]
          omega
      have hviol' : S.card + d < H.oddComponents.ncard := by
        rw [← hU'_card]
        exact hviol
      have hS_le : S.card ≤ K.card := zz5 hS_sub
      rw [hsum_V, hodd_count] at h2sum
      omega
    ·
      have hpw : ((zz14 : Finset (Fin m)) : Set (Fin m)).PairwiseDisjoint V := by
        intro c₁ _ c₂ _ hne
        change Disjoint (V c₁) (V c₂)
        rw [zz17]
        intro A hA₁ hA₂
        obtain ⟨v₁, hv₁, rfl⟩ := zz10.mp hA₁
        obtain ⟨v₂, hv₂, hEq⟩ := zz10.mp hA₂
        have hvEq : v₁ = v₂ := hblock_inj hEq.symm
        have hc₁ := (zz0.mp hv₁).2
        have hc₂ := (zz0.mp hv₂).2
        rw [hvEq] at hc₁
        exact hne (eCC.injective (hc₁.symm.trans hc₂))
      have hbiU : zz14.biUnion V = K \ S := by
        ext A
        simp only [Finset.mem_biUnion, zz2, true_and, zz16]
        constructor
        · rintro ⟨c, hA⟩
          obtain ⟨v, _, rfl⟩ := zz10.mp hA
          obtain ⟨a, ha, hanS⟩ := hv_inl v
          have hb : blockOf v = a.1 := by simp [blockOf, ha]
          rw [hb]
          refine ⟨a.2, ?_⟩
          intro haS
          obtain ⟨b, hbS, hba⟩ := zz10.mp haS
          exact hanS ((Subtype.ext hba.symm : a = b) ▸ hbS)
        · rintro ⟨hAK, hAnS⟩
          let a : K := ⟨A, hAK⟩
          have ha_notU : Sum.inl a ∉ U' := by
            intro hU
            exact hAnS (zz10.mpr ⟨a, zz0.mpr ⟨zz2 a, hU⟩, rfl⟩)
          let v : ((⊤ : G'.Subgraph).deleteVerts U').verts := ⟨Sum.inl a, by simp [ha_notU]⟩
          refine ⟨eCC.symm (H.connectedComponentMk v), ?_⟩
          refine zz10.mpr ⟨v, zz0.mpr ⟨zz2 v, by simp⟩, ?_⟩
          simp [blockOf, v, a]
      rw [← zz21 hpw, hbiU, zz18 hS_sub]
      have hS_le : S.card ≤ K.card := zz5 hS_sub
      omega

end E19TutteBerge

namespace E19SpectralTB

open Finset Matrix
open scoped Classical

private lemma sq_sum_le_card_mul_sum_sq {α : Type*} (s : Finset α) (f : α → ℝ) :
    (∑ x ∈ s, f x) ^ 2 ≤ (s.card : ℝ) * ∑ x ∈ s, (f x) ^ 2 := by
  have h0 : 0 ≤ ∑ x ∈ s, ∑ y ∈ s, (f x - f y) ^ 2 :=
    Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => sq_nonneg _
  have hexp : ∑ x ∈ s, ∑ y ∈ s, (f x - f y) ^ 2 =
      2 * ((s.card : ℝ) * ∑ x ∈ s, (f x) ^ 2 - (∑ x ∈ s, f x) ^ 2) := by
    have h1 : ∀ x y : α, (f x - f y) ^ 2 = (f x) ^ 2 + (f y) ^ 2 - 2 * (f x * f y) :=
      fun x y => by ring
    simp_rw [h1, Finset.sum_sub_distrib, Finset.sum_add_distrib, Finset.sum_const, nsmul_eq_mul,
      ← Finset.mul_sum, ← Finset.sum_mul, sq]
    ring
  linarith

private noncomputable def S_mat {n : ℕ} (C : Finset (Finset (Fin n))) : Matrix C C ℝ := fun A B =>
  if A = B then (A.1.card : ℝ) - 1
  else if Disjoint A.1 B.1 then -1
  else 0

private noncomputable def M_mat {n : ℕ} (C : Finset (Finset (Fin n))) : Matrix C C ℝ := fun A B =>
  S_mat C A B / (Real.sqrt ((A.1.card : ℝ) - 1) * Real.sqrt ((B.1.card : ℝ) - 1))

private noncomputable def scaleVec {n : ℕ} (C : Finset (Finset (Fin n))) (y : C → ℝ) : C → ℝ :=
  fun A => y A / Real.sqrt ((A.1.card : ℝ) - 1)

private lemma M_mat_isHermitian {n : ℕ} (C : Finset (Finset (Fin n))) :
    (M_mat C).IsHermitian := by
  ext A B
  rw [Matrix.conjTranspose_apply, star_trivial]
  dsimp [M_mat, S_mat]
  by_cases hAB : A = B
  · subst hAB; simp
  · have hBA : B ≠ A := Ne.symm hAB
    simp only [hAB, hBA, ite_false]
    by_cases hd : Disjoint A.1 B.1
    · simp [hd, hd.symm, mul_comm]
    · have hd' : ¬ Disjoint B.1 A.1 := fun h => hd h.symm
      simp [hd, hd']

private lemma scaleVec_quad_eq {n : ℕ} (C : Finset (Finset (Fin n))) (y : C → ℝ) :
    dotProduct (scaleVec C y) (S_mat C *ᵥ scaleVec C y) = dotProduct y (M_mat C *ᵥ y) := by
  simp only [dotProduct, Matrix.mulVec, scaleVec, M_mat, Finset.mul_sum]
  refine zz12 rfl fun A _ => zz12 rfl fun B _ => ?_
  ring

private lemma quad_abs_le_S_mat {n : ℕ} (C : Finset (Finset (Fin n))) (v : C → ℝ) :
    dotProduct (fun A => |v A|) (S_mat C *ᵥ fun A => |v A|) ≤ dotProduct v (S_mat C *ᵥ v) := by
  simp only [dotProduct, Matrix.mulVec, Finset.mul_sum]
  refine zz8 fun A _ => zz8 fun B _ => ?_
  by_cases hAB : A = B
  · subst hAB
    have h1 : |v A| * (S_mat C A A * |v A|) = S_mat C A A * |v A| ^ 2 := by ring
    have h2 : v A * (S_mat C A A * v A) = S_mat C A A * (v A) ^ 2 := by ring
    rw [h1, h2, sq_abs]
  · have hS_le0 : S_mat C A B ≤ 0 := by
      dsimp [S_mat]
      rw [if_neg hAB]
      split_ifs <;> norm_num
    have habs : v A * v B ≤ |v A| * |v B| := by
      rw [← abs_mul]
      exact le_abs_self _
    have h1 : |v A| * (S_mat C A B * |v B|) = S_mat C A B * (|v A| * |v B|) := by ring
    have h2 : v A * (S_mat C A B * v B) = S_mat C A B * (v A * v B) := by ring
    rw [h1, h2]
    exact mul_le_mul_of_nonpos_left habs hS_le0

private lemma eigvec_ortho {α : Type*} [Fintype α] [DecidableEq α]
    {A : Matrix α α ℝ} (hA : A.IsHermitian) (j k : α) :
    dotProduct (⇑(hA.eigenvectorBasis j)) (⇑(hA.eigenvectorBasis k)) = if j = k then 1 else 0 := by
  have h1 := (orthonormal_iff_ite.mp hA.eigenvectorBasis.orthonormal) j k
  rw [EuclideanSpace.inner_eq_star_dotProduct, star_trivial, dotProduct_comm] at h1
  exact h1

private lemma eigvec_repr {α : Type*} [Fintype α] [DecidableEq α]
    {A : Matrix α α ℝ} (hA : A.IsHermitian) (y : α → ℝ) :
    ∑ j : α, (dotProduct (⇑(hA.eigenvectorBasis j)) y) • ⇑(hA.eigenvectorBasis j) = y := by
  let ey : EuclideanSpace ℝ α := WithLp.toLp 2 y
  have h1 := hA.eigenvectorBasis.sum_repr' ey
  have hinner : ∀ j : α, @inner ℝ _ _ (hA.eigenvectorBasis j) ey =
      dotProduct (⇑(hA.eigenvectorBasis j)) y := by
    intro j
    rw [EuclideanSpace.inner_eq_star_dotProduct, star_trivial, dotProduct_comm]
  ext a
  have ha := congrArg (fun z : EuclideanSpace ℝ α => z a) h1
  simpa [ey, hinner, Finset.sum_apply, Pi.smul_apply, smul_eq_mul] using ha

private lemma hermitian_quad_lincomb {α : Type*} [Fintype α] [DecidableEq α]
    {A : Matrix α α ℝ} (hA : A.IsHermitian) (c : α → ℝ) :
    let u : α → ℝ := ∑ j : α, c j • ⇑(hA.eigenvectorBasis j)
    dotProduct u (A *ᵥ u) = ∑ j : α, hA.eigenvalues j * (c j) ^ 2 := by
  intro u
  have hAu : A *ᵥ u = ∑ k : α, (c k * hA.eigenvalues k) • ⇑(hA.eigenvectorBasis k) := by
    dsimp [u]
    rw [Matrix.mulVec_sum]
    refine zz12 rfl fun k _ => ?_
    rw [Matrix.mulVec_smul, hA.mulVec_eigenvectorBasis k, smul_smul]
  rw [hAu]
  dsimp [u]
  rw [sum_dotProduct]
  refine zz12 rfl fun j _ => ?_
  rw [dotProduct_sum]
  have hinner : ∀ k : α,
      dotProduct (c j • ⇑(hA.eigenvectorBasis j)) ((c k * hA.eigenvalues k) • ⇑(hA.eigenvectorBasis k)) =
        if j = k then hA.eigenvalues j * (c j) ^ 2 else 0 := by
    intro k
    rw [smul_dotProduct, dotProduct_smul, smul_eq_mul, smul_eq_mul, eigvec_ortho hA j k]
    by_cases hjk : j = k
    · subst hjk; simp; ring
    · simp [hjk]
  simp_rw [hinner, Finset.sum_ite_eq, zz2, ite_true]

private lemma hermitian_norm_sq_lincomb {α : Type*} [Fintype α] [DecidableEq α]
    {A : Matrix α α ℝ} (hA : A.IsHermitian) (c : α → ℝ) :
    let u : α → ℝ := ∑ j : α, c j • ⇑(hA.eigenvectorBasis j)
    dotProduct u u = ∑ j : α, (c j) ^ 2 := by
  intro u
  dsimp [u]
  rw [sum_dotProduct]
  refine zz12 rfl fun j _ => ?_
  rw [dotProduct_sum]
  have hinner : ∀ k : α,
      dotProduct (c j • ⇑(hA.eigenvectorBasis j)) (c k • ⇑(hA.eigenvectorBasis k)) =
        if j = k then (c j) ^ 2 else 0 := by
    intro k
    rw [smul_dotProduct, dotProduct_smul, smul_eq_mul, smul_eq_mul, eigvec_ortho hA j k]
    by_cases hjk : j = k
    · subst hjk; simp; ring
    · simp [hjk]
  simp_rw [hinner, Finset.sum_ite_eq, zz2, ite_true]

private lemma hermitian_quad_ge_of_eigs_ge {α : Type*} [Fintype α] [DecidableEq α]
    {A : Matrix α α ℝ} (hA : A.IsHermitian) {t : ℝ} (ht : ∀ j, t ≤ hA.eigenvalues j)
    (y : α → ℝ) :
    t * dotProduct y y ≤ dotProduct y (A *ᵥ y) := by
  let c : α → ℝ := fun j => dotProduct (⇑(hA.eigenvectorBasis j)) y
  have hy : y = ∑ j : α, c j • ⇑(hA.eigenvectorBasis j) := (eigvec_repr hA y).symm
  conv_lhs => rw [hy]
  conv_rhs => rw [hy]
  rw [hermitian_norm_sq_lincomb hA c, hermitian_quad_lincomb hA c, Finset.mul_sum]
  refine zz8 fun j _ => mul_le_mul_of_nonneg_right (ht j) (sq_nonneg _)

private lemma hermitian_sum_sq_entries_eq_sum_sq_eigs {α : Type*} [Fintype α] [DecidableEq α]
    {A : Matrix α α ℝ} (hA : A.IsHermitian) :
    ∑ a : α, ∑ b : α, (A a b) ^ 2 = ∑ j : α, (hA.eigenvalues j) ^ 2 := by
  have hsymm : ∀ a b : α, A b a = A a b := by
    intro a b
    have h := congrFun (congrFun hA a) b
    simpa [Matrix.conjTranspose_apply] using h
  have htr1 : Matrix.trace (A * A) = ∑ a : α, ∑ b : α, (A a b) ^ 2 := by
    simp only [Matrix.trace, Matrix.diag, Matrix.mul_apply]
    refine zz12 rfl fun a _ => zz12 rfl fun b _ => ?_
    rw [hsymm a b, sq]
  have htr2 : Matrix.trace (A * A) = ∑ j : α, (hA.eigenvalues j) ^ 2 := by
    let U : Matrix α α ℝ := hA.eigenvectorUnitary
    let D : Matrix α α ℝ := Matrix.diagonal hA.eigenvalues
    have hspec : A = U * D * star U := by
      have h := hA.spectral_theorem
      simpa [U, D, Unitary.conjStarAlgAut_apply] using h
    have hUU : star U * U = 1 := Unitary.coe_star_mul_self hA.eigenvectorUnitary
    have hAA : A * A = U * (D * D) * star U := by
      rw [hspec]
      calc (U * D * star U) * (U * D * star U)
          = U * D * (star U * U) * D * star U := by simp only [Matrix.mul_assoc]
        _ = U * (D * D) * star U := by rw [hUU, Matrix.mul_one]; simp only [Matrix.mul_assoc]
    rw [hAA, Matrix.trace_mul_cycle, hUU, Matrix.one_mul]
    simp only [D, Matrix.diagonal_mul_diagonal, Matrix.trace_diagonal, sq]
  exact htr1.symm.trans htr2

private lemma spectral_discriminant_bound (c p k : ℕ) (lam : ℝ)
    (hc : 2 ≤ c) (hp : 1 ≤ p) (hk : 2 * p + 1 ≤ k)
    (hineq : ((c : ℝ) * k + lam) ^ 2 ≤
      (p : ℝ) * ((c : ℝ) ^ 2 * k + (c : ℝ) * k + (k : ℝ) * lam - lam ^ 2)) :
    4 * c * (c + 1) ≤ 2 * p + 1 := by
  have hcr : (2 : ℝ) ≤ (c : ℝ) := by exact_mod_cast hc
  have hpr : (1 : ℝ) ≤ (p : ℝ) := by exact_mod_cast hp
  have hkr : 2 * (p : ℝ) + 1 ≤ (k : ℝ) := by exact_mod_cast hk
  set cr : ℝ := (c : ℝ)
  set pr : ℝ := (p : ℝ)
  set kr : ℝ := (k : ℝ)
  set Q : ℝ := pr * (cr ^ 2 * kr + cr * kr + kr * lam - lam ^ 2) - (cr * kr + lam) ^ 2
  have hQ : 0 ≤ Q := by dsimp [Q]; linarith
  have hident : 4 * (pr + 1) * Q + (2 * (pr + 1) * lam - kr * (pr - 2 * cr)) ^ 2 =
      pr * kr * (kr * (pr - 4 * cr * (cr + 1)) + 4 * (pr + 1) * cr * (cr + 1)) := by
    dsimp [Q]; ring
  have hnonneg : 0 ≤ pr * kr * (kr * (pr - 4 * cr * (cr + 1)) + 4 * (pr + 1) * cr * (cr + 1)) := by
    rw [← hident]
    have h1 : 0 ≤ 4 * (pr + 1) * Q := mul_nonneg (by linarith) hQ
    have h2 : 0 ≤ (2 * (pr + 1) * lam - kr * (pr - 2 * cr)) ^ 2 := sq_nonneg _
    linarith
  have hpk_pos : 0 < pr * kr := mul_pos (by linarith) (by linarith)
  have hlin : 0 ≤ kr * (pr - 4 * cr * (cr + 1)) + 4 * (pr + 1) * cr * (cr + 1) :=
    nonneg_of_mul_nonneg_right hnonneg hpk_pos
  have hA : 4 * cr * (cr + 1) ≤ 2 * pr + 1 := by
    by_cases hbig : 4 * cr * (cr + 1) ≤ pr
    · linarith
    · push Not at hbig
      have hmul : (2 * pr + 1) * (4 * cr * (cr + 1) - pr) ≤ kr * (4 * cr * (cr + 1) - pr) :=
        mul_le_mul_of_nonneg_right hkr (by linarith)
      have hstep : kr * (4 * cr * (cr + 1) - pr) ≤ 4 * (pr + 1) * cr * (cr + 1) := by linarith
      have hcomb : (2 * pr + 1) * (4 * cr * (cr + 1) - pr) ≤ 4 * (pr + 1) * cr * (cr + 1) :=
        hmul.trans hstep
      have hfact : pr * (4 * cr * (cr + 1) - (2 * pr + 1)) ≤ 0 := by linarith
      have hle0 : 4 * cr * (cr + 1) - (2 * pr + 1) ≤ 0 :=
        nonpos_of_mul_nonpos_right hfact (by linarith)
      linarith
  have hA_nat : ((4 * c * (c + 1) : ℕ) : ℝ) ≤ ((2 * p + 1 : ℕ) : ℝ) := by
    push_cast
    linarith
  exact_mod_cast hA_nat

private lemma component_M_identities {n r : ℕ} (hr : 3 ≤ r) (C : Finset (Finset (Fin n)))
    (hsize : ∀ A ∈ C, r ≤ A.card) :
    let hM := M_mat_isHermitian C
    let W₁ : ℝ := ∑ A : C, ∑ B : C,
      if A ≠ B ∧ Disjoint A.1 B.1 then
        1 / (Real.sqrt ((A.1.card : ℝ) - 1) * Real.sqrt ((B.1.card : ℝ) - 1))
      else 0
    let W₂ : ℝ := ∑ A : C, ∑ B : C,
      if A ≠ B ∧ Disjoint A.1 B.1 then
        1 / (((A.1.card : ℝ) - 1) * ((B.1.card : ℝ) - 1))
      else 0
    (∑ j : C, hM.eigenvalues j = (C.card : ℝ)) ∧
    (∑ j : C, (hM.eigenvalues j) ^ 2 = (C.card : ℝ) + W₂) ∧
    (dotProduct (fun _ : C => (1 : ℝ)) (M_mat C *ᵥ fun _ : C => (1 : ℝ)) = (C.card : ℝ) - W₁) ∧
    (((r - 1 : ℕ) : ℝ) * W₂ ≤ W₁) := by
  intro hM W₁ W₂
  have hd_ge : ∀ A : C, ((r - 1 : ℕ) : ℝ) ≤ (A.1.card : ℝ) - 1 := by
    intro A
    have h1 : r ≤ A.1.card := hsize A.1 A.2
    have h2 : (r : ℝ) ≤ (A.1.card : ℝ) := by exact_mod_cast h1
    rw [Nat.cast_sub (by omega : 1 ≤ r)]; simp; linarith
  have hd_pos : ∀ A : C, 0 < (A.1.card : ℝ) - 1 := by
    intro A
    have h1 := hd_ge A
    have h2 : (2 : ℝ) ≤ ((r - 1 : ℕ) : ℝ) := by exact_mod_cast (show 2 ≤ r - 1 by omega)
    linarith
  have hdiag1 : ∀ A : C, M_mat C A A = 1 := by
    intro A
    dsimp [M_mat, S_mat]
    rw [if_pos rfl, Real.mul_self_sqrt (hd_pos A).le, div_self (hd_pos A).ne']
  refine ⟨?_, ?_, ?_, ?_⟩
  · have htr : Matrix.trace (M_mat C) = ∑ j : C, hM.eigenvalues j := by
      simpa using hM.trace_eq_sum_eigenvalues
    rw [← htr]
    simp only [Matrix.trace, Matrix.diag, hdiag1, Finset.sum_const, nsmul_eq_mul, mul_one,
      zz20, zz23]
  · rw [← hermitian_sum_sq_entries_eq_sum_sq_eigs hM]
    have hterm : ∀ A B : C, (M_mat C A B) ^ 2 = (if A = B then (1 : ℝ) else 0) +
        (if A ≠ B ∧ Disjoint A.1 B.1 then
          1 / (((A.1.card : ℝ) - 1) * ((B.1.card : ℝ) - 1))
        else 0) := by
      intro A B
      by_cases hAB : A = B
      · subst hAB; rw [hdiag1 A]; simp
      · rw [if_neg hAB, zero_add]
        dsimp [M_mat, S_mat]
        rw [if_neg hAB]
        by_cases hd : Disjoint A.1 B.1
        · rw [if_pos hd, if_pos ⟨hAB, hd⟩]
          simp only [div_pow, neg_sq, one_pow, mul_pow,
            Real.sq_sqrt (hd_pos A).le, Real.sq_sqrt (hd_pos B).le]
        · rw [if_neg hd, if_neg (fun h => hd h.2)]
          simp
    simp_rw [hterm, Finset.sum_add_distrib, Finset.sum_ite_eq, zz2, ite_true,
      Finset.sum_const, nsmul_eq_mul, mul_one, zz20, zz23]
    rfl
  · have hterm : ∀ A B : C, M_mat C A B = (if A = B then (1 : ℝ) else 0) -
        (if A ≠ B ∧ Disjoint A.1 B.1 then
          1 / (Real.sqrt ((A.1.card : ℝ) - 1) * Real.sqrt ((B.1.card : ℝ) - 1))
        else 0) := by
      intro A B
      by_cases hAB : A = B
      · subst hAB; rw [hdiag1 A]; simp
      · rw [if_neg hAB, zero_sub]
        dsimp [M_mat, S_mat]
        rw [if_neg hAB]
        by_cases hd : Disjoint A.1 B.1
        · rw [if_pos hd, if_pos ⟨hAB, hd⟩, neg_div]
        · rw [if_neg hd, if_neg (fun h => hd h.2)]
          simp
    simp only [dotProduct, Matrix.mulVec, one_mul, mul_one, hterm, Finset.sum_sub_distrib,
      Finset.sum_ite_eq, zz2, ite_true, Finset.sum_const, nsmul_eq_mul,
      zz20, zz23]
    rfl
  · dsimp [W₁, W₂]
    rw [Finset.mul_sum]
    refine zz8 fun A _ => ?_
    rw [Finset.mul_sum]
    refine zz8 fun B _ => ?_
    by_cases h : A ≠ B ∧ Disjoint A.1 B.1
    · rw [if_pos h, if_pos h]
      have hc_pos : (0 : ℝ) < ((r - 1 : ℕ) : ℝ) := by exact_mod_cast (show 0 < r - 1 by omega)
      set cr : ℝ := ((r - 1 : ℕ) : ℝ)
      have hAc : cr ≤ (A.1.card : ℝ) - 1 := hd_ge A
      have hBc : cr ≤ (B.1.card : ℝ) - 1 := hd_ge B
      have hsA : 0 < Real.sqrt ((A.1.card : ℝ) - 1) := Real.sqrt_pos.mpr (hd_pos A)
      have hsB : 0 < Real.sqrt ((B.1.card : ℝ) - 1) := Real.sqrt_pos.mpr (hd_pos B)
      have hs_pos : 0 < Real.sqrt ((A.1.card : ℝ) - 1) * Real.sqrt ((B.1.card : ℝ) - 1) :=
        mul_pos hsA hsB
      have hprod_ge : cr ≤ Real.sqrt ((A.1.card : ℝ) - 1) * Real.sqrt ((B.1.card : ℝ) - 1) := by
        have hsq : cr ^ 2 ≤ ((A.1.card : ℝ) - 1) * ((B.1.card : ℝ) - 1) := by nlinarith
        have hsr := Real.sqrt_le_sqrt hsq
        rw [Real.sqrt_sq hc_pos.le, Real.sqrt_mul (hd_pos A).le] at hsr
        exact hsr
      have hden : ((A.1.card : ℝ) - 1) * ((B.1.card : ℝ) - 1) =
          (Real.sqrt ((A.1.card : ℝ) - 1) * Real.sqrt ((B.1.card : ℝ) - 1)) ^ 2 := by
        rw [mul_pow, Real.sq_sqrt (hd_pos A).le, Real.sq_sqrt (hd_pos B).le]
      rw [hden, mul_one_div, div_le_div_iff₀ (sq_pos_of_pos hs_pos) hs_pos]
      nlinarith
    · rw [if_neg h, if_neg h, mul_zero]

private lemma case0_pos_ge {n r : ℕ} (hr : 3 ≤ r) (C : Finset (Finset (Fin n)))
    (hCne : C.Nonempty) (hsize : ∀ A ∈ C, r ≤ A.card)
    (heig_ge0 : ∀ j : C, 0 ≤ (M_mat_isHermitian C).eigenvalues j) :
    (C.card + 1) / 2 ≤ (zz14.filter (fun j : C => 0 < (M_mat_isHermitian C).eigenvalues j)).card := by
  set hM := M_mat_isHermitian C
  set posSet : Finset C := zz14.filter (fun j : C => 0 < hM.eigenvalues j)
  obtain ⟨htr1_all, htr2_all, h1M1, hW2_le⟩ := component_M_identities hr C hsize
  set W₁ : ℝ := ∑ A : C, ∑ B : C,
    if A ≠ B ∧ Disjoint A.1 B.1 then
      1 / (Real.sqrt ((A.1.card : ℝ) - 1) * Real.sqrt ((B.1.card : ℝ) - 1))
    else 0
  set W₂ : ℝ := ∑ A : C, ∑ B : C,
    if A ≠ B ∧ Disjoint A.1 B.1 then
      1 / (((A.1.card : ℝ) - 1) * ((B.1.card : ℝ) - 1))
    else 0
  have hray : 0 ≤ (C.card : ℝ) - W₁ := by
    rw [← h1M1]
    have h := hermitian_quad_ge_of_eigs_ge hM heig_ge0 (fun _ : C => (1 : ℝ))
    simpa using h
  have h2W2 : 2 * W₂ ≤ W₁ := by
    have hcr2 : (2 : ℝ) ≤ ((r - 1 : ℕ) : ℝ) := by exact_mod_cast (show 2 ≤ r - 1 by omega)
    have hW2_nn : 0 ≤ W₂ := Finset.sum_nonneg fun A _ => Finset.sum_nonneg fun B _ => by
      split_ifs
      · have hA : (1 : ℝ) ≤ (A.1.card : ℝ) := by exact_mod_cast (show 1 ≤ A.1.card by have := hsize A.1 A.2; omega)
        have hB : (1 : ℝ) ≤ (B.1.card : ℝ) := by exact_mod_cast (show 1 ≤ B.1.card by have := hsize B.1 B.2; omega)
        exact div_nonneg zero_le_one (mul_nonneg (by linarith) (by linarith))
      · exact le_rfl
    nlinarith
  have htr1 : ∑ j ∈ posSet, hM.eigenvalues j = (C.card : ℝ) := by
    rw [← htr1_all]
    refine Finset.sum_subset (zz19 _) fun j _ hjn => ?_
    simp only [posSet, zz0, zz2, true_and, not_lt] at hjn
    linarith [heig_ge0 j]
  have htr2 : ∑ j ∈ posSet, (hM.eigenvalues j) ^ 2 = (C.card : ℝ) + W₂ := by
    rw [← htr2_all]
    refine Finset.sum_subset (zz19 _) fun j _ hjn => ?_
    simp only [posSet, zz0, zz2, true_and, not_lt] at hjn
    have h0 : hM.eigenvalues j = 0 := le_antisymm hjn (heig_ge0 j)
    simp [h0]
  have hcs := sq_sum_le_card_mul_sum_sq posSet hM.eigenvalues
  rw [htr1, htr2] at hcs
  have hk_pos : (0 : ℝ) < (C.card : ℝ) := by exact_mod_cast Finset.card_pos.mpr hCne
  have h32 : 2 * (C.card : ℝ) ≤ 3 * (posSet.card : ℝ) := by nlinarith
  have h32_nat : 2 * C.card ≤ 3 * posSet.card := by exact_mod_cast h32
  have hk1 : 1 ≤ C.card := Finset.card_pos.mpr hCne
  omega

private lemma case1_disc_ge {n r : ℕ} (hr : 3 ≤ r) (C : Finset (Finset (Fin n)))
    (hsize : ∀ A ∈ C, r ≤ A.card)
    (j₀ : C)
    (hj₀_neg : (M_mat_isHermitian C).eigenvalues j₀ < 0)
    (hother_nn : ∀ j : C, j ≠ j₀ → 0 ≤ (M_mat_isHermitian C).eigenvalues j)
    (hk_ge : 2 * (zz14.filter (fun j : C => 0 < (M_mat_isHermitian C).eigenvalues j)).card + 1 ≤ C.card) :
    2 * r * r - 2 * r ≤ (zz14.filter (fun j : C => 0 < (M_mat_isHermitian C).eigenvalues j)).card := by
  set hM := M_mat_isHermitian C
  set posSet : Finset C := zz14.filter (fun j : C => 0 < hM.eigenvalues j)
  set p : ℕ := posSet.card
  set k : ℕ := C.card
  set μ₁ : ℝ := -hM.eigenvalues j₀
  have hμ₁_pos : 0 < μ₁ := by dsimp [μ₁]; linarith
  obtain ⟨htr1_all, htr2_all, h1M1, hW2_le⟩ := component_M_identities hr C hsize
  set W₁ : ℝ := ∑ A : C, ∑ B : C,
    if A ≠ B ∧ Disjoint A.1 B.1 then
      1 / (Real.sqrt ((A.1.card : ℝ) - 1) * Real.sqrt ((B.1.card : ℝ) - 1))
    else 0
  set W₂ : ℝ := ∑ A : C, ∑ B : C,
    if A ≠ B ∧ Disjoint A.1 B.1 then
      1 / (((A.1.card : ℝ) - 1) * ((B.1.card : ℝ) - 1))
    else 0
  have heig_ge : ∀ j : C, -μ₁ ≤ hM.eigenvalues j := by
    intro j
    by_cases hj : j = j₀
    · subst hj; dsimp [μ₁]; linarith
    · linarith [hother_nn j hj]
  have hray : -μ₁ * (k : ℝ) ≤ (k : ℝ) - W₁ := by
    rw [← h1M1]
    have h := hermitian_quad_ge_of_eigs_ge hM heig_ge (fun _ : C => (1 : ℝ))
    have h11 : dotProduct (fun _ : C => (1 : ℝ)) (fun _ : C => (1 : ℝ)) = (k : ℝ) := by
      simp [dotProduct, k]
    rwa [h11] at h
  have hW1_le : W₁ ≤ (k : ℝ) + (k : ℝ) * μ₁ := by linarith
  have hpos_sub : posSet ⊆ zz14.erase j₀ := by
    intro j hj
    refine zz4.mpr ⟨fun hEq => ?_, zz2 j⟩
    subst hEq
    have := (zz0.mp hj).2
    linarith
  have htr1 : ∑ j ∈ posSet, hM.eigenvalues j = (k : ℝ) + μ₁ := by
    have hsplit : ∑ j : C, hM.eigenvalues j =
        hM.eigenvalues j₀ + ∑ j ∈ zz14.erase j₀, hM.eigenvalues j :=
      (zz15 zz14 hM.eigenvalues (zz2 j₀)).symm
    have heq : ∑ j ∈ zz14.erase j₀, hM.eigenvalues j = ∑ j ∈ posSet, hM.eigenvalues j := by
      symm
      refine Finset.sum_subset hpos_sub fun j hj hjn => ?_
      have hne : j ≠ j₀ := (zz4.mp hj).1
      simp only [posSet, zz0, zz2, true_and, not_lt] at hjn
      linarith [hother_nn j hne]
    rw [heq] at hsplit
    dsimp [μ₁]; linarith
  have htr2 : ∑ j ∈ posSet, (hM.eigenvalues j) ^ 2 = (k : ℝ) + W₂ - μ₁ ^ 2 := by
    have hsplit : ∑ j : C, (hM.eigenvalues j) ^ 2 =
        (hM.eigenvalues j₀) ^ 2 + ∑ j ∈ zz14.erase j₀, (hM.eigenvalues j) ^ 2 :=
      (zz15 zz14 (fun j => (hM.eigenvalues j) ^ 2) (zz2 j₀)).symm
    have heq : ∑ j ∈ zz14.erase j₀, (hM.eigenvalues j) ^ 2 =
        ∑ j ∈ posSet, (hM.eigenvalues j) ^ 2 := by
      symm
      refine Finset.sum_subset hpos_sub fun j hj hjn => ?_
      have hne : j ≠ j₀ := (zz4.mp hj).1
      simp only [posSet, zz0, zz2, true_and, not_lt] at hjn
      have h0 : hM.eigenvalues j = 0 := le_antisymm hjn (hother_nn j hne)
      simp [h0]
    rw [heq] at hsplit
    have hsq : (hM.eigenvalues j₀) ^ 2 = μ₁ ^ 2 := by dsimp [μ₁]; ring
    linarith
  have hp_ge1 : 1 ≤ p := by
    by_contra hp0
    have hpe : posSet = ∅ := Finset.card_eq_zero.mp (by omega)
    rw [hpe, Finset.sum_empty] at htr1
    have hk_nn : (0 : ℝ) ≤ (k : ℝ) := Nat.cast_nonneg k
    linarith
  have hcs := sq_sum_le_card_mul_sum_sq posSet hM.eigenvalues
  rw [htr1, htr2] at hcs
  let c_nat : ℕ := r - 1
  have hc_ge2 : 2 ≤ c_nat := by omega
  let lam : ℝ := (c_nat : ℝ) * μ₁
  have hineq : ((c_nat : ℝ) * k + lam) ^ 2 ≤
      (p : ℝ) * ((c_nat : ℝ) ^ 2 * k + (c_nat : ℝ) * k + (k : ℝ) * lam - lam ^ 2) := by
    have hc_pos : (0 : ℝ) < (c_nat : ℝ) := by exact_mod_cast (show 0 < c_nat by omega)
    have hcs_mul : (c_nat : ℝ) ^ 2 * ((k : ℝ) + μ₁) ^ 2 ≤
        (c_nat : ℝ) ^ 2 * ((p : ℝ) * ((k : ℝ) + W₂ - μ₁ ^ 2)) :=
      mul_le_mul_of_nonneg_left hcs (sq_nonneg _)
    have hw_bound : (c_nat : ℝ) ^ 2 * W₂ ≤ (c_nat : ℝ) * (k : ℝ) + (k : ℝ) * lam := by
      have h1 : (c_nat : ℝ) * ((c_nat : ℝ) * W₂) ≤ (c_nat : ℝ) * W₁ :=
        mul_le_mul_of_nonneg_left hW2_le hc_pos.le
      have h2 : (c_nat : ℝ) * W₁ ≤ (c_nat : ℝ) * ((k : ℝ) + (k : ℝ) * μ₁) :=
        mul_le_mul_of_nonneg_left hW1_le hc_pos.le
      dsimp [lam]; nlinarith
    have hp_nn : (0 : ℝ) ≤ (p : ℝ) := Nat.cast_nonneg p
    have hlhs : ((c_nat : ℝ) * k + lam) ^ 2 = (c_nat : ℝ) ^ 2 * ((k : ℝ) + μ₁) ^ 2 := by
      dsimp [lam]; ring
    have hrhs_diff :
        (p : ℝ) * ((c_nat : ℝ) ^ 2 * k + (c_nat : ℝ) * k + (k : ℝ) * lam - lam ^ 2) -
        (c_nat : ℝ) ^ 2 * ((p : ℝ) * ((k : ℝ) + W₂ - μ₁ ^ 2)) =
        (p : ℝ) * ((c_nat : ℝ) * (k : ℝ) + (k : ℝ) * lam - (c_nat : ℝ) ^ 2 * W₂) := by
      dsimp [lam]; ring
    nlinarith
  have hdisc := spectral_discriminant_bound c_nat p k lam hc_ge2 hp_ge1 hk_ge hineq
  have hc_eq : c_nat + 1 = r := by dsimp [c_nat]; omega
  rw [hc_eq] at hdisc
  have h2rr : 2 * r ≤ 2 * r * r := by nlinarith only [hr]
  have h4eq : 4 * (r - 1) * r = 2 * (2 * r * r - 2 * r) := by
    zify [h2rr, (show 1 ≤ r by omega)]; ring
  dsimp [c_nat] at hdisc
  omega

private lemma gram_identity {n : ℕ} {K : Finset (Finset (Fin n))}
    (hlin : ∀ A ∈ K, ∀ B ∈ K, A ≠ B → (A ∩ B).card ≤ 1)
    {m : ℕ} (V : Fin m → Finset (Finset (Fin n)))
    (hVK : ∀ c, ∀ A ∈ V c, A ∈ K)
    (hV_disj : ∀ c₁ c₂, c₁ ≠ c₂ → Disjoint (V c₁) (V c₂))
    (hV_meet : ∀ c₁ c₂, c₁ ≠ c₂ → ∀ A ∈ V c₁, ∀ B ∈ V c₂, ¬ Disjoint A B)
    (x : (c : Fin m) → V c → ℝ) :
    ∑ i : Fin n, (∑ c : Fin m, ∑ A : V c, x c A * (if i ∈ A.1 then 1 else 0)) ^ 2 =
      (∑ c : Fin m, ∑ A : V c, x c A) ^ 2 +
        ∑ c : Fin m, dotProduct (x c) (S_mat (V c) *ᵥ x c) := by
  have hinter_eq : ∀ (c₁ : Fin m) (A : V c₁) (c₂ : Fin m) (B : V c₂),
      (∑ i : Fin n, (if i ∈ A.1 then (1 : ℝ) else 0) * (if i ∈ B.1 then (1 : ℝ) else 0)) =
        1 + (if h : c₁ = c₂ then S_mat (V c₁) A (h ▸ B) else 0) := by
    intro c₁ A c₂ B
    have hcard_inter :
        (∑ i : Fin n, (if i ∈ A.1 then (1 : ℝ) else 0) * (if i ∈ B.1 then (1 : ℝ) else 0)) =
          ((A.1 ∩ B.1).card : ℝ) := by
      have h1 : ∀ i : Fin n,
          (if i ∈ A.1 then (1 : ℝ) else 0) * (if i ∈ B.1 then (1 : ℝ) else 0) =
            if i ∈ A.1 ∩ B.1 then 1 else 0 := by
        intro i
        by_cases h1 : i ∈ A.1 <;> by_cases h2 : i ∈ B.1 <;> simp [h1, h2]
      simp_rw [h1, Finset.sum_boole, Finset.filter_mem_eq_inter, Finset.univ_inter]
    rw [hcard_inter]
    by_cases hc : c₁ = c₂
    · subst hc
      simp only [dif_pos rfl, S_mat]
      by_cases hAB : A = B
      · subst hAB; simp
      · simp only [hAB, ite_false]
        by_cases hd : Disjoint A.1 B.1
        · simp [hd, Finset.disjoint_iff_inter_eq_empty.mp hd]
        · simp only [hd, ite_false, add_zero]
          have hne : A.1 ≠ B.1 := fun h => hAB (Subtype.ext h)
          have hle1 : (A.1 ∩ B.1).card ≤ 1 := hlin A.1 (hVK c₁ A.1 A.2) B.1 (hVK c₁ B.1 B.2) hne
          have hge1 : 1 ≤ (A.1 ∩ B.1).card :=
            Finset.card_pos.mpr (Finset.not_disjoint_iff_nonempty_inter.mp hd)
          have h1 : (A.1 ∩ B.1).card = 1 := by omega
          simp [h1]
    · simp only [dif_neg hc, add_zero]
      have hne : A.1 ≠ B.1 := fun hEq =>
        zz17.mp (hV_disj c₁ c₂ hc) A.2 (hEq ▸ B.2)
      have hnd : ¬ Disjoint A.1 B.1 := hV_meet c₁ c₂ hc A.1 A.2 B.1 B.2
      have hle1 : (A.1 ∩ B.1).card ≤ 1 := hlin A.1 (hVK c₁ A.1 A.2) B.1 (hVK c₂ B.1 B.2) hne
      have hge1 : 1 ≤ (A.1 ∩ B.1).card :=
        Finset.card_pos.mpr (Finset.not_disjoint_iff_nonempty_inter.mp hnd)
      have h1 : (A.1 ∩ B.1).card = 1 := by omega
      simp [h1]

  let I := Σ c : Fin m, V c
  let xv (p : I) : ℝ := x p.1 p.2
  have hL : ∑ i : Fin n, (∑ c : Fin m, ∑ A : V c, x c A * (if i ∈ A.1 then 1 else 0)) ^ 2 =
      ∑ p : I, ∑ q : I, xv p * xv q *
        (∑ i : Fin n, (if i ∈ p.2.1 then (1 : ℝ) else 0) * (if i ∈ q.2.1 then (1 : ℝ) else 0)) := by
    have hflat : ∀ i : Fin n, (∑ c : Fin m, ∑ A : V c, x c A * (if i ∈ A.1 then 1 else 0)) =
        ∑ p : I, xv p * (if i ∈ p.2.1 then 1 else 0) :=
      fun i => (Fintype.sum_sigma (fun p : I => xv p * (if i ∈ p.2.1 then (1 : ℝ) else 0))).symm
    simp_rw [hflat, sq, Finset.sum_mul, Finset.mul_sum]
    rw [Finset.sum_comm]
    refine zz12 rfl fun p _ => ?_
    rw [Finset.sum_comm]
    refine zz12 rfl fun q _ => ?_
    refine zz12 rfl fun i _ => by ring
  rw [hL]
  have hinner : ∀ p q : I,
      xv p * xv q *
        (∑ i : Fin n, (if i ∈ p.2.1 then (1 : ℝ) else 0) * (if i ∈ q.2.1 then (1 : ℝ) else 0)) =
      xv p * xv q + xv p * xv q * (if h : p.1 = q.1 then S_mat (V p.1) p.2 (h ▸ q.2) else 0) := by
    intro p q
    rw [hinter_eq p.1 p.2 q.1 q.2, mul_add, mul_one]
  simp_rw [hinner, Finset.sum_add_distrib]
  congr 1
  · have hsum_flat : (∑ c : Fin m, ∑ A : V c, x c A) = ∑ p : I, xv p :=
      (Fintype.sum_sigma xv).symm
    rw [hsum_flat, sq, Finset.sum_mul]
    refine zz12 rfl fun p _ => (Finset.mul_sum _ _ _).symm
  · rw [Fintype.sum_sigma]
    refine zz12 rfl fun c₁ _ => ?_
    simp only [dotProduct, Matrix.mulVec, Finset.mul_sum]
    refine zz12 rfl fun A _ => ?_
    rw [Fintype.sum_sigma]
    have hcollapse : ∀ c₂ : Fin m,
        (∑ B : V c₂, xv ⟨c₁, A⟩ * xv ⟨c₂, B⟩ *
          (if h : c₁ = c₂ then S_mat (V c₁) A (h ▸ B) else 0)) =
          if c₂ = c₁ then ∑ B : V c₁, x c₁ A * (S_mat (V c₁) A B * x c₁ B) else 0 := by
      intro c₂
      by_cases hc : c₂ = c₁
      · subst c₂
        simp only [ite_true, ↓reduceDIte, xv]
        refine zz12 rfl fun B _ => by ring
      · have hc' : c₁ ≠ c₂ := Ne.symm hc
        rw [if_neg hc]
        refine Finset.sum_eq_zero fun B _ => ?_
        rw [dif_neg hc', mul_zero]
    rw [zz12 rfl fun c₂ _ => hcollapse c₂]
    rw [Finset.sum_ite_eq' zz14 c₁]
    simp only [zz2, ite_true]

private lemma sum_pos_eigs_le_n {n : ℕ} {K : Finset (Finset (Fin n))}
    (hlin : ∀ A ∈ K, ∀ B ∈ K, A ≠ B → (A ∩ B).card ≤ 1)
    {m : ℕ} (V : Fin m → Finset (Finset (Fin n)))
    (hVK : ∀ c, ∀ A ∈ V c, A ∈ K)
    (hV_disj : ∀ c₁ c₂, c₁ ≠ c₂ → Disjoint (V c₁) (V c₂))
    (hV_meet : ∀ c₁ c₂, c₁ ≠ c₂ → ∀ A ∈ V c₁, ∀ B ∈ V c₂, ¬ Disjoint A B) :
    ∑ c : Fin m, (zz14.filter (fun j : V c => 0 < (M_mat_isHermitian (V c)).eigenvalues j)).card ≤ n := by
  let posSet (c : Fin m) : Finset (V c) :=
    zz14.filter (fun j : V c => 0 < (M_mat_isHermitian (V c)).eigenvalues j)
  let Idx := Σ c : Fin m, {j : V c // j ∈ posSet c}
  let Tvec (idx : Idx) (i : Fin n) : ℝ :=
    ∑ A : V idx.1,
      scaleVec (V idx.1) (⇑((M_mat_isHermitian (V idx.1)).eigenvectorBasis idx.2.1)) A *
        (if i ∈ A.1 then 1 else 0)
  have hli : LinearIndependent ℝ Tvec := by
    rw [Fintype.linearIndependent_iff]
    intro g hrel
    let coeff (c : Fin m) (j : V c) : ℝ :=
      if hj : j ∈ posSet c then g ⟨c, ⟨j, hj⟩⟩ else 0
    let y (c : Fin m) : V c → ℝ :=
      ∑ j : V c, coeff c j • ⇑((M_mat_isHermitian (V c)).eigenvectorBasis j)
    let x (c : Fin m) : V c → ℝ := scaleVec (V c) (y c)
    have hinc_eq : ∀ i : Fin n,
        (∑ c : Fin m, ∑ A : V c, x c A * (if i ∈ A.1 then 1 else 0)) =
          ∑ idx : Idx, g idx * Tvec idx i := by
      intro i
      rw [Fintype.sum_sigma]
      refine zz12 rfl fun c _ => ?_
      simp_rw [Tvec, Finset.mul_sum]
      have hcomm :
          (∑ j : {j : V c // j ∈ posSet c}, ∑ A : V c,
            g ⟨c, j⟩ * (scaleVec (V c) (⇑((M_mat_isHermitian (V c)).eigenvectorBasis j.1)) A *
              (if i ∈ A.1 then 1 else 0))) =
          ∑ A : V c, ∑ j : {j : V c // j ∈ posSet c},
            g ⟨c, j⟩ * (scaleVec (V c) (⇑((M_mat_isHermitian (V c)).eigenvectorBasis j.1)) A *
              (if i ∈ A.1 then 1 else 0)) := Finset.sum_comm
      rw [hcomm]
      refine zz12 rfl fun A _ => ?_
      have hxA : x c A = ∑ j : {j : V c // j ∈ posSet c},
          g ⟨c, j⟩ * scaleVec (V c) (⇑((M_mat_isHermitian (V c)).eigenvectorBasis j.1)) A := by
        dsimp [x, scaleVec, y]
        rw [Finset.sum_apply, Finset.sum_div]
        have hsub_eq : ∑ j : V c, (coeff c j • ⇑((M_mat_isHermitian (V c)).eigenvectorBasis j)) A /
            Real.sqrt ((A.1.card : ℝ) - 1) =
            ∑ j ∈ posSet c, (coeff c j • ⇑((M_mat_isHermitian (V c)).eigenvectorBasis j)) A /
              Real.sqrt ((A.1.card : ℝ) - 1) := by
          symm
          refine Finset.sum_subset (zz19 _) fun j _ hjn => ?_
          simp [coeff, hjn]
        change (∑ j : V c, (coeff c j • ⇑((M_mat_isHermitian (V c)).eigenvectorBasis j)) A /
            Real.sqrt ((A.1.card : ℝ) - 1)) = _
        rw [hsub_eq, ← Finset.sum_coe_sort (posSet c)]
        refine zz12 rfl fun j _ => ?_
        simp only [coeff, j.2, dif_pos, Pi.smul_apply, smul_eq_mul, mul_div_assoc]
      rw [hxA, Finset.sum_mul]
      refine zz12 rfl fun j _ => by ring
    have hinc0 : ∀ i : Fin n, ∑ c : Fin m, ∑ A : V c, x c A * (if i ∈ A.1 then 1 else 0) = 0 := by
      intro i
      rw [hinc_eq i]
      simpa only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, Pi.zero_apply] using congrFun hrel i
    have hgr := gram_identity hlin V hVK hV_disj hV_meet x
    simp only [hinc0, sq, mul_zero, Finset.sum_const_zero] at hgr
    have hsum_quad : ∑ c : Fin m, dotProduct (x c) (S_mat (V c) *ᵥ x c) =
        ∑ c : Fin m, ∑ j : V c, (M_mat_isHermitian (V c)).eigenvalues j * (coeff c j) ^ 2 := by
      refine zz12 rfl fun c _ => ?_
      rw [scaleVec_quad_eq (V c) (y c)]
      exact hermitian_quad_lincomb (M_mat_isHermitian (V c)) (coeff c)
    have hterm_nn : ∀ c : Fin m, ∀ j : V c,
        0 ≤ (M_mat_isHermitian (V c)).eigenvalues j * (coeff c j) ^ 2 := by
      intro c j
      by_cases hj : j ∈ posSet c
      · exact mul_nonneg ((zz0.mp hj).2).le (sq_nonneg _)
      · simp [coeff, hj]
    have hsum0 : ∑ c : Fin m, ∑ j : V c, (M_mat_isHermitian (V c)).eigenvalues j * (coeff c j) ^ 2 = 0 := by
      have hnn : 0 ≤ ∑ c : Fin m, ∑ j : V c, (M_mat_isHermitian (V c)).eigenvalues j * (coeff c j) ^ 2 :=
        Finset.sum_nonneg fun c _ => Finset.sum_nonneg fun j _ => hterm_nn c j
      have hsq : 0 ≤ (∑ c : Fin m, ∑ A : V c, x c A) * (∑ c : Fin m, ∑ A : V c, x c A) :=
        mul_self_nonneg _
      rw [hsum_quad] at hgr
      linarith
    intro idx
    rcases idx with ⟨c, ⟨j, hj⟩⟩
    have hc0 : ∑ j' : V c, (M_mat_isHermitian (V c)).eigenvalues j' * (coeff c j') ^ 2 = 0 :=
      (Finset.sum_eq_zero_iff_of_nonneg fun c' _ =>
        Finset.sum_nonneg fun j' _ => hterm_nn c' j').mp hsum0 c (zz2 c)
    have hj0 : (M_mat_isHermitian (V c)).eigenvalues j * (coeff c j) ^ 2 = 0 :=
      (Finset.sum_eq_zero_iff_of_nonneg fun j' _ => hterm_nn c j').mp hc0 j (zz2 j)
    have heig : 0 < (M_mat_isHermitian (V c)).eigenvalues j := (zz0.mp hj).2
    have hcj0 : coeff c j = 0 := sq_eq_zero_iff.mp ((mul_eq_zero.mp hj0).resolve_left heig.ne')
    simpa [coeff, hj] using hcj0
  have hcard := hli.fintype_card_le_finrank
  simpa only [Idx, Fintype.card_sigma, zz23, Module.finrank_fin_fun] using hcard

private lemma sum_neg_eigs_le_one {n : ℕ} {K : Finset (Finset (Fin n))}
    (hlin : ∀ A ∈ K, ∀ B ∈ K, A ≠ B → (A ∩ B).card ≤ 1)
    {m : ℕ} (V : Fin m → Finset (Finset (Fin n)))
    (hVK : ∀ c, ∀ A ∈ V c, A ∈ K)
    (hV_disj : ∀ c₁ c₂, c₁ ≠ c₂ → Disjoint (V c₁) (V c₂))
    (hV_meet : ∀ c₁ c₂, c₁ ≠ c₂ → ∀ A ∈ V c₁, ∀ B ∈ V c₂, ¬ Disjoint A B) :
    ∑ c : Fin m, (zz14.filter (fun j : V c => (M_mat_isHermitian (V c)).eigenvalues j < 0)).card ≤ 1 := by
  let negSet (c : Fin m) : Finset (V c) :=
    zz14.filter (fun j : V c => (M_mat_isHermitian (V c)).eigenvalues j < 0)
  have hpsd : ∀ x : (c : Fin m) → V c → ℝ,
      0 ≤ (∑ c : Fin m, ∑ A : V c, x c A) ^ 2 +
            ∑ c : Fin m, dotProduct (x c) (S_mat (V c) *ᵥ x c) := by
    intro x
    rw [← gram_identity hlin V hVK hV_disj hV_meet x]
    exact Finset.sum_nonneg fun _ _ => sq_nonneg _
  by_contra hgt1
  push Not at hgt1
  let NegIdx := Σ c : Fin m, {j : V c // j ∈ negSet c}
  have hcard_gt : 1 < Fintype.card NegIdx := by
    have hEq : Fintype.card NegIdx = ∑ c : Fin m, (negSet c).card := by
      simp [NegIdx, Fintype.card_sigma, zz23]
    rw [hEq]
    exact hgt1
  obtain ⟨idx₁, idx₂, hne⟩ := Fintype.exists_pair_of_one_lt_card hcard_gt
  rcases idx₁ with ⟨c₁, ⟨j₁, hj₁⟩⟩
  rcases idx₂ with ⟨c₂, ⟨j₂, hj₂⟩⟩
  have hlam₁ : (M_mat_isHermitian (V c₁)).eigenvalues j₁ < 0 := (zz0.mp hj₁).2
  have hlam₂ : (M_mat_isHermitian (V c₂)).eigenvalues j₂ < 0 := (zz0.mp hj₂).2
  let v₁ : V c₁ → ℝ := scaleVec (V c₁) (⇑((M_mat_isHermitian (V c₁)).eigenvectorBasis j₁))
  let v₂ : V c₂ → ℝ := scaleVec (V c₂) (⇑((M_mat_isHermitian (V c₂)).eigenvectorBasis j₂))
  let s₁ : ℝ := ∑ A : V c₁, v₁ A
  let s₂ : ℝ := ∑ A : V c₂, v₂ A

  have hex_ab : ∃ α β : ℝ, (α ≠ 0 ∨ β ≠ 0) ∧ α * s₁ + β * s₂ = 0 := by
    by_cases hs : s₁ = 0 ∧ s₂ = 0
    · exact ⟨1, 0, Or.inl one_ne_zero, by simp [hs.1, hs.2]⟩
    · refine ⟨s₂, -s₁, ?_, by ring⟩
      by_contra hboth
      push Not at hboth
      exact hs ⟨by linarith, hboth.1⟩
  obtain ⟨α, β, hab, hzero⟩ := hex_ab
  by_cases hc : c₁ = c₂
  · subst hc
    have hjne : j₁ ≠ j₂ := by
      intro hEq; subst hEq; exact hne rfl
    let coeff : V c₁ → ℝ := fun j => (if j = j₁ then α else 0) + (if j = j₂ then β else 0)
    let x : (c : Fin m) → V c → ℝ := fun c =>
      if h : c = c₁ then h ▸ scaleVec (V c₁) (∑ j : V c₁, coeff j • ⇑((M_mat_isHermitian (V c₁)).eigenvectorBasis j)) else 0
    have hvec_eq : scaleVec (V c₁) (∑ j : V c₁, coeff j • ⇑((M_mat_isHermitian (V c₁)).eigenvectorBasis j)) =
        fun A => α * v₁ A + β * v₂ A := by
      ext A
      dsimp [scaleVec, v₁, v₂, coeff]
      rw [Finset.sum_apply]
      simp only [Pi.smul_apply, smul_eq_mul, add_mul, ite_mul, zero_mul,
        Finset.sum_add_distrib, Finset.sum_ite_eq', ite_true, Finset.mem_attach]
      ring
    have hx_sum : ∑ c : Fin m, ∑ A : V c, x c A = 0 := by
      rw [Finset.sum_eq_single c₁ (fun c _ hnc => by simp [x, hnc]) (fun h => (h (zz2 _)).elim)]
      simp only [x, dif_pos rfl, hvec_eq, Finset.sum_add_distrib, ← Finset.mul_sum]
      exact hzero
    have hx_quad : ∑ c : Fin m, dotProduct (x c) (S_mat (V c) *ᵥ x c) < 0 := by
      rw [Finset.sum_eq_single c₁ (fun c _ hnc => by simp [x, hnc]) (fun h => (h (zz2 _)).elim)]
      simp only [x, dif_pos rfl]
      rw [scaleVec_quad_eq, hermitian_quad_lincomb]
      have hterm : ∀ j : V c₁, (M_mat_isHermitian (V c₁)).eigenvalues j * (coeff j) ^ 2 =
          (if j = j₁ then (M_mat_isHermitian (V c₁)).eigenvalues j₁ * α ^ 2 else 0) +
          (if j = j₂ then (M_mat_isHermitian (V c₁)).eigenvalues j₂ * β ^ 2 else 0) := by
        intro j
        by_cases h1 : j = j₁
        · subst h1; simp [coeff, hjne]
        · by_cases h2 : j = j₂
          · subst h2; simp [coeff, h1]
          · simp [coeff, h1, h2]
      simp_rw [hterm, Finset.sum_add_distrib, Finset.sum_ite_eq', zz2, ite_true]
      rcases hab with ha | hb
      · have h1 := mul_neg_of_neg_of_pos hlam₁ (sq_pos_of_ne_zero ha)
        have h2 := mul_nonpos_of_nonpos_of_nonneg hlam₂.le (sq_nonneg β)
        linarith
      · have h1 := mul_nonpos_of_nonpos_of_nonneg hlam₁.le (sq_nonneg α)
        have h2 := mul_neg_of_neg_of_pos hlam₂ (sq_pos_of_ne_zero hb)
        linarith
    have hbad := hpsd x
    rw [hx_sum] at hbad
    linarith
  ·
    let x : (c : Fin m) → V c → ℝ := fun c =>
      if h1 : c = c₁ then h1 ▸ (α • v₁)
      else if h2 : c = c₂ then h2 ▸ (β • v₂)
      else 0
    have hx_sum : ∑ c : Fin m, ∑ A : V c, x c A = 0 := by
      have hterm : ∀ c : Fin m, (∑ A : V c, x c A) =
          (if c = c₁ then α * s₁ else 0) + (if c = c₂ then β * s₂ else 0) := by
        intro c
        by_cases h1 : c = c₁
        · subst h1; simp [x, hc, s₁, ← Finset.mul_sum]
        · by_cases h2 : c = c₂
          · subst h2; simp [x, h1, s₂, ← Finset.mul_sum]
          · simp [x, h1, h2]
      simp_rw [hterm, Finset.sum_add_distrib, Finset.sum_ite_eq', zz2, ite_true]
      exact hzero
    have hquad_v : ∀ (c : Fin m) (j : V c),
        dotProduct (scaleVec (V c) (⇑((M_mat_isHermitian (V c)).eigenvectorBasis j)))
          (S_mat (V c) *ᵥ scaleVec (V c) (⇑((M_mat_isHermitian (V c)).eigenvectorBasis j))) =
        (M_mat_isHermitian (V c)).eigenvalues j := by
      intro c j
      rw [scaleVec_quad_eq, (M_mat_isHermitian (V c)).mulVec_eigenvectorBasis j,
        dotProduct_smul, eigvec_ortho (M_mat_isHermitian (V c)) j j]
      simp
    have hx_quad : ∑ c : Fin m, dotProduct (x c) (S_mat (V c) *ᵥ x c) < 0 := by
      have hterm : ∀ c : Fin m, dotProduct (x c) (S_mat (V c) *ᵥ x c) =
          (if c = c₁ then (M_mat_isHermitian (V c₁)).eigenvalues j₁ * α ^ 2 else 0) +
          (if c = c₂ then (M_mat_isHermitian (V c₂)).eigenvalues j₂ * β ^ 2 else 0) := by
        intro c
        by_cases h1 : c = c₁
        · subst c
          simp only [ite_true, if_neg hc, add_zero, x, dif_pos rfl]
          rw [Matrix.mulVec_smul, smul_dotProduct, dotProduct_smul, hquad_v c₁ j₁]
          simp only [smul_eq_mul]; ring
        · by_cases h2 : c = c₂
          · subst c
            simp only [if_neg h1, ite_true, zero_add, x, dif_neg h1, ↓reduceDIte]
            rw [Matrix.mulVec_smul, smul_dotProduct, dotProduct_smul, hquad_v c₂ j₂]
            simp only [smul_eq_mul]; ring
          · simp [x, h1, h2]
      simp_rw [hterm, Finset.sum_add_distrib, Finset.sum_ite_eq', zz2, ite_true]
      rcases hab with ha | hb
      · have h1 := mul_neg_of_neg_of_pos hlam₁ (sq_pos_of_ne_zero ha)
        have h2 := mul_nonpos_of_nonpos_of_nonneg hlam₂.le (sq_nonneg β)
        linarith
      · have h1 := mul_nonpos_of_nonpos_of_nonneg hlam₁.le (sq_nonneg α)
        have h2 := mul_neg_of_neg_of_pos hlam₂ (sq_pos_of_ne_zero hb)
        linarith
    have hbad := hpsd x
    rw [hx_sum] at hbad
    linarith

private lemma other_component_strictly_pos {n r : ℕ} (hr : 3 ≤ r) {K : Finset (Finset (Fin n))}
    (hsize : ∀ A ∈ K, r ≤ A.card)
    (hlin : ∀ A ∈ K, ∀ B ∈ K, A ≠ B → (A ∩ B).card ≤ 1)
    {m : ℕ} (V : Fin m → Finset (Finset (Fin n)))
    (hVK : ∀ c, ∀ A ∈ V c, A ∈ K)
    (hV_disj : ∀ c₁ c₂, c₁ ≠ c₂ → Disjoint (V c₁) (V c₂))
    (hV_meet : ∀ c₁ c₂, c₁ ≠ c₂ → ∀ A ∈ V c₁, ∀ B ∈ V c₂, ¬ Disjoint A B)
    (c₀ : Fin m) (j₀ : V c₀)
    (hj₀_neg : (M_mat_isHermitian (V c₀)).eigenvalues j₀ < 0)
    (c : Fin m) (hcne : c ≠ c₀)
    (hc_nn : ∀ j : V c, 0 ≤ (M_mat_isHermitian (V c)).eigenvalues j) :
    ∀ j : V c, 0 < (M_mat_isHermitian (V c)).eigenvalues j := by
  have hd_pos : ∀ (c' : Fin m) (A : V c'), 0 < (A.1.card : ℝ) - 1 := by
    intro c' A
    have h1 : (r : ℝ) ≤ (A.1.card : ℝ) := by exact_mod_cast hsize A.1 (hVK c' A.1 A.2)
    have h2 : (3 : ℝ) ≤ (r : ℝ) := by exact_mod_cast hr
    linarith
  have hpsd : ∀ x : (c' : Fin m) → V c' → ℝ,
      0 ≤ (∑ c' : Fin m, ∑ A : V c', x c' A) ^ 2 +
            ∑ c' : Fin m, dotProduct (x c') (S_mat (V c') *ᵥ x c') := by
    intro x
    rw [← gram_identity hlin V hVK hV_disj hV_meet x]
    exact Finset.sum_nonneg fun _ _ => sq_nonneg _
  intro j
  by_contra hle0
  push Not at hle0
  have heq0 : (M_mat_isHermitian (V c)).eigenvalues j = 0 := le_antisymm hle0 (hc_nn j)
  let z : V c → ℝ := scaleVec (V c) (⇑((M_mat_isHermitian (V c)).eigenvectorBasis j))
  let w : V c₀ → ℝ := scaleVec (V c₀) (⇑((M_mat_isHermitian (V c₀)).eigenvectorBasis j₀))
  let az : V c → ℝ := fun A => |z A|
  let aw : V c₀ → ℝ := fun A => |w A|
  have hz_quad : dotProduct z (S_mat (V c) *ᵥ z) = 0 := by
    rw [scaleVec_quad_eq, (M_mat_isHermitian (V c)).mulVec_eigenvectorBasis j, heq0,
      zero_smul, dotProduct_zero]
  have hw_quad : dotProduct w (S_mat (V c₀) *ᵥ w) < 0 := by
    rw [scaleVec_quad_eq, (M_mat_isHermitian (V c₀)).mulVec_eigenvectorBasis j₀,
      dotProduct_smul, eigvec_ortho (M_mat_isHermitian (V c₀)) j₀ j₀]
    simpa using hj₀_neg
  have haz_quad : dotProduct az (S_mat (V c) *ᵥ az) ≤ 0 := (quad_abs_le_S_mat (V c) z).trans hz_quad.le
  have haw_quad : dotProduct aw (S_mat (V c₀) *ᵥ aw) < 0 :=
    lt_of_le_of_lt (quad_abs_le_S_mat (V c₀) w) hw_quad
  have hsum_pos : ∀ (c' : Fin m) (j' : V c'),
      0 < ∑ A : V c', |scaleVec (V c') (⇑((M_mat_isHermitian (V c')).eigenvectorBasis j')) A| := by
    intro c' j'
    have hnz : ∃ A : V c', scaleVec (V c') (⇑((M_mat_isHermitian (V c')).eigenvectorBasis j')) A ≠ 0 := by
      by_contra hall0
      push Not at hall0
      have hortho := eigvec_ortho (M_mat_isHermitian (V c')) j' j'
      have hb0 : ∀ A : V c', ⇑((M_mat_isHermitian (V c')).eigenvectorBasis j') A = 0 := by
        intro A
        have hA := hall0 A
        dsimp [scaleVec] at hA
        exact (div_eq_zero_iff.mp hA).resolve_right (Real.sqrt_pos.mpr (hd_pos c' A)).ne'
      simp [dotProduct, hb0] at hortho
    obtain ⟨A, hA⟩ := hnz
    exact Finset.sum_pos' (fun _ _ => abs_nonneg _) ⟨A, zz2 A, abs_pos.mpr hA⟩
  let Saz : ℝ := ∑ A : V c, az A
  let Saw : ℝ := ∑ A : V c₀, aw A
  have hSaz_pos : 0 < Saz := hsum_pos c j
  let u : (c' : Fin m) → V c' → ℝ := fun c' =>
    if h1 : c' = c₀ then h1 ▸ (Saz • aw)
    else if h2 : c' = c then h2 ▸ ((-Saw) • az)
    else 0
  have hu_sum0 : ∑ c' : Fin m, ∑ A : V c', u c' A = 0 := by
    have hterm : ∀ c' : Fin m, (∑ A : V c', u c' A) =
        (if c' = c₀ then Saz * Saw else 0) + (if c' = c then (-Saw) * Saz else 0) := by
      intro c'
      by_cases h1 : c' = c₀
      · subst c'
        simp only [ite_true, if_neg hcne.symm, add_zero, u, dif_pos rfl, Pi.smul_apply, smul_eq_mul,
          ← Finset.mul_sum]
        rfl
      · by_cases h2 : c' = c
        · subst c'
          simp only [if_neg h1, ite_true, zero_add, u, dif_neg h1, ↓reduceDIte, Pi.smul_apply,
            smul_eq_mul, ← Finset.mul_sum]
          rfl
        · simp [u, h1, h2]
    simp_rw [hterm, Finset.sum_add_distrib, Finset.sum_ite_eq', zz2, ite_true]
    ring
  have hu_quad_neg : ∑ c' : Fin m, dotProduct (u c') (S_mat (V c') *ᵥ u c') < 0 := by
    have hterm : ∀ c' : Fin m, dotProduct (u c') (S_mat (V c') *ᵥ u c') =
        (if c' = c₀ then Saz ^ 2 * dotProduct aw (S_mat (V c₀) *ᵥ aw) else 0) +
        (if c' = c then Saw ^ 2 * dotProduct az (S_mat (V c) *ᵥ az) else 0) := by
      intro c'
      by_cases h1 : c' = c₀
      · subst c'
        simp only [ite_true, if_neg hcne.symm, add_zero, u, dif_pos rfl]
        rw [Matrix.mulVec_smul, smul_dotProduct, dotProduct_smul]
        simp only [smul_eq_mul]; ring
      · by_cases h2 : c' = c
        · subst c'
          simp only [if_neg h1, ite_true, zero_add, u, dif_neg h1, ↓reduceDIte]
          rw [Matrix.mulVec_smul, smul_dotProduct, dotProduct_smul]
          simp only [smul_eq_mul]; ring
        · simp [u, h1, h2]
    simp_rw [hterm, Finset.sum_add_distrib, Finset.sum_ite_eq', zz2, ite_true]
    have h1 := mul_neg_of_pos_of_neg (sq_pos_of_pos hSaz_pos) haw_quad
    have h2 := mul_nonpos_of_nonneg_of_nonpos (sq_nonneg Saw) haz_quad
    linarith
  have hbad := hpsd u
  rw [hu_sum0] at hbad
  linarith

theorem spectral_tutte_berge_bound {n r : ℕ} (K : Finset (Finset (Fin n)))
    (hr : 3 ≤ r)
    (hsize : ∀ A ∈ K, r ≤ A.card)
    (hlin : ∀ A ∈ K, ∀ B ∈ K, A ≠ B → (A ∩ B).card ≤ 1)
    (hK2n : K.card ≤ 2 * n)
    (S : Finset (Finset (Fin n))) (m : ℕ) (V : Fin m → Finset (Finset (Fin n)))
    (hV_ne : ∀ c, (V c).Nonempty)
    (hV_sub : ∀ c, V c ⊆ K \ S)
    (hV_disj : ∀ c₁ c₂, c₁ ≠ c₂ → Disjoint (V c₁) (V c₂))
    (hV_meet : ∀ c₁ c₂, c₁ ≠ c₂ → ∀ A ∈ V c₁, ∀ B ∈ V c₂, ¬ Disjoint A B)
    (hTB : n + 1 ≤ ∑ c : Fin m, ((V c).card + 1) / 2)
    (hSum : ∑ c : Fin m, (V c).card + S.card = K.card) :
    ∃ (c₀ : Fin m) (p : ℕ),
      2 * r * r - 2 * r ≤ p ∧
      (∑ c ∈ zz14.erase c₀, (V c).card) + p ≤ n ∧
      1 ≤ ∑ c ∈ zz14.erase c₀, (V c).card ∧
      2 * p + 1 ≤ (V c₀).card ∧
      n + 1 ≤ ((V c₀).card + 1) / 2 + ∑ c ∈ zz14.erase c₀, (V c).card ∧
      (V c₀).card + (∑ c ∈ zz14.erase c₀, (V c).card) + S.card = K.card := by
  have hVK : ∀ c, ∀ A ∈ V c, A ∈ K := fun c A hA => (zz16.mp (hV_sub c hA)).1
  let posSet (c : Fin m) : Finset (V c) :=
    zz14.filter (fun j : V c => 0 < (M_mat_isHermitian (V c)).eigenvalues j)
  let negSet (c : Fin m) : Finset (V c) :=
    zz14.filter (fun j : V c => (M_mat_isHermitian (V c)).eigenvalues j < 0)
  have hsum_pos_le : ∑ c : Fin m, (posSet c).card ≤ n :=
    sum_pos_eigs_le_n hlin V hVK hV_disj hV_meet
  have hsum_neg_le : ∑ c : Fin m, (negSet c).card ≤ 1 :=
    sum_neg_eigs_le_one hlin V hVK hV_disj hV_meet

  have hex_neg : ∃ c₀ : Fin m, (negSet c₀).card = 1 := by
    by_contra hno
    have hall0 : ∀ c : Fin m, (negSet c).card = 0 := by
      intro c
      have hle : (negSet c).card ≤ 1 :=
        (Finset.single_le_sum (f := fun c' => (negSet c').card)
          (fun _ _ => Nat.zero_le _) (zz2 c)).trans hsum_neg_le
      have hne1 : (negSet c).card ≠ 1 := fun h => hno ⟨c, h⟩
      omega
    have hcontra : n + 1 ≤ n := by
      calc n + 1 ≤ ∑ c : Fin m, ((V c).card + 1) / 2 := hTB
        _ ≤ ∑ c : Fin m, (posSet c).card := by
            refine zz8 fun c _ => case0_pos_ge hr (V c) (hV_ne c)
              (fun A hA => hsize A (hVK c A hA)) fun j => ?_
            by_contra hlt
            push Not at hlt
            have hjmem : j ∈ negSet c := zz0.mpr ⟨zz2 j, hlt⟩
            have hpos := Finset.card_pos.mpr ⟨j, hjmem⟩
            have := hall0 c
            omega
        _ ≤ n := hsum_pos_le
    omega
  obtain ⟨c₀, hc₀_neg1⟩ := hex_neg
  obtain ⟨j₀, hj₀_eq⟩ := Finset.card_eq_one.mp hc₀_neg1
  have hj₀_neg : (M_mat_isHermitian (V c₀)).eigenvalues j₀ < 0 :=
    (zz0.mp (by rw [hj₀_eq]; simp : j₀ ∈ negSet c₀)).2
  have hother_neg0 : ∀ c : Fin m, c ≠ c₀ → (negSet c).card = 0 := by
    intro c hcne
    have htwo : (negSet c₀).card + (negSet c).card ≤ ∑ c' : Fin m, (negSet c').card := by
      have hs := Finset.sum_le_sum_of_subset_of_nonneg (f := fun c' => (negSet c').card)
        (zz19 ({c₀, c} : Finset (Fin m)))
        (fun _ _ _ => Nat.zero_le _)
      rw [Finset.sum_pair hcne.symm] at hs
      exact hs
    omega
  have hother_pos : ∀ c : Fin m, c ≠ c₀ → (posSet c).card = (V c).card := by
    intro c hcne
    have hc_nn : ∀ j : V c, 0 ≤ (M_mat_isHermitian (V c)).eigenvalues j := by
      intro j
      by_contra hlt
      push Not at hlt
      have hjmem : j ∈ negSet c := zz0.mpr ⟨zz2 j, hlt⟩
      have hpos := Finset.card_pos.mpr ⟨j, hjmem⟩
      have := hother_neg0 c hcne
      omega
    have hall := other_component_strictly_pos hr hsize hlin V hVK hV_disj hV_meet c₀ j₀ hj₀_neg c hcne hc_nn
    have hfilt : posSet c = zz14 := by ext j; simp [posSet, hall j]
    rw [hfilt, zz20, zz23]
  let k : ℕ := (V c₀).card
  let R : ℕ := ∑ c ∈ zz14.erase c₀, (V c).card
  let p : ℕ := (posSet c₀).card
  have hRp_le : R + p ≤ n := by
    have hsplit : ∑ c : Fin m, (posSet c).card =
        (posSet c₀).card + ∑ c ∈ zz14.erase c₀, (posSet c).card :=
      (zz15 zz14 (fun c => (posSet c).card) (zz2 c₀)).symm
    have hrest : ∑ c ∈ zz14.erase c₀, (posSet c).card = R :=
      zz12 rfl fun c hc => hother_pos c (zz4.mp hc).1
    dsimp [p]
    omega
  have hkRS : k + R + S.card = K.card := by
    have hsplit : ∑ c : Fin m, (V c).card =
        (V c₀).card + ∑ c ∈ zz14.erase c₀, (V c).card :=
      (zz15 zz14 (fun c => (V c).card) (zz2 c₀)).symm
    dsimp [k, R]
    omega
  have hTB_split : n + 1 ≤ (k + 1) / 2 + R := by
    have hsplit : ∑ c : Fin m, ((V c).card + 1) / 2 =
        ((V c₀).card + 1) / 2 + ∑ c ∈ zz14.erase c₀, ((V c).card + 1) / 2 :=
      (zz15 zz14 (fun c => ((V c).card + 1) / 2) (zz2 c₀)).symm
    have hrest : ∑ c ∈ zz14.erase c₀, ((V c).card + 1) / 2 ≤ R := by
      refine zz8 fun c _ => ?_
      have := Finset.card_pos.mpr (hV_ne c)
      omega
    dsimp [k]
    omega
  have hR_ge1 : 1 ≤ R := by omega
  have hk_ge : 2 * p + 1 ≤ k := by omega
  have hp_ge : 2 * r * r - 2 * r ≤ p := by
    refine case1_disc_ge hr (V c₀) (fun A hA => hsize A (hVK c₀ A hA)) j₀ hj₀_neg ?_ hk_ge
    intro j hjne
    have hnot : j ∉ negSet c₀ := by rw [hj₀_eq]; simp [hjne]
    simp only [negSet, zz0, zz2, true_and, not_lt] at hnot
    exact hnot
  exact ⟨c₀, p, hp_ge, hRp_le, hR_ge1, hk_ge, hTB_split, hkRS⟩

end E19SpectralTB

private theorem criticalMatching : OMA.R_Erdos19_erdos_19_R1_H2_R1.H2 := by
  intro n r K hr hgap _hw_pack hwit hsize hlin hcrit _hlarge _hdis _hsplit htri
  classical
  by_cases hKn : K.card ≤ n
  · refine ⟨fun i => (Nat.not_lt_zero i.1 (by have := i.2; omega)).elim,
            fun i => (Nat.not_lt_zero i.1 (by have := i.2; omega)).elim,
            fun i => (Nat.not_lt_zero i.1 (by have := i.2; omega)).elim,
            fun i => (Nat.not_lt_zero i.1 (by have := i.2; omega)).elim,
            fun i => (Nat.not_lt_zero i.1 (by have := i.2; omega)).elim,
            fun i => (Nat.not_lt_zero i.1 (by have := i.2; omega)).elim,
            fun i => (Nat.not_lt_zero i.1 (by have := i.2; omega)).elim,
            fun i => (Nat.not_lt_zero i.1 (by have := i.2; omega)).elim⟩
  · push Not at hKn
    have hband := E19ThreeStarCutoff.critical_no_tri_upper_bound K hr hgap hwit hsize hlin hcrit htri
    have hcases : n ≤ 2 * r * r - 2 * r ∨ n = 2 * r * r - 2 * r + 1 ∨ (r = 3 ∧ n = 15) := by
      rcases hband with ⟨rfl, hn3⟩ | ⟨_hr4, hn_le⟩
      · rcases hn3 with rfl | rfl | rfl | rfl
        · left; omega
        · left; omega
        · right; left; omega
        · right; right; exact ⟨rfl, rfl⟩
      · by_cases heq : n = 2 * r * r - 2 * r + 1
        · right; left; exact heq
        · left; omega

    have hK2n : K.card ≤ 2 * n := by
      rcases hcases with hlt | hbd | ⟨hr3, hn15⟩
      · have hp := E19Part3.ordered_pairs_le K zz14 (fun _ _ => zz19 _) hlin
        simp only [zz20, Fintype.card_fin] at hp
        have hlo : K.card * (r * (r - 1)) ≤ ∑ A ∈ K, A.card * (A.card - 1) := by
          calc K.card * (r * (r - 1)) = ∑ _A ∈ K, r * (r - 1) := by simp
            _ ≤ ∑ A ∈ K, A.card * (A.card - 1) := zz8 fun A hA =>
                Nat.mul_le_mul (hsize A hA) (Nat.sub_le_sub_right (hsize A hA) 1)
        have hnr : n - 1 ≤ 2 * (r * (r - 1)) := by
          have h1 : 2 * r ≤ 2 * r * r := by nlinarith only [hr]
          have h2 : 1 ≤ r := by omega
          have h3 : 1 ≤ n := by
            have : 12 ≤ r * r + r := by nlinarith only [hr]
            omega
          zify [h1, h2, h3] at hlt ⊢
          nlinarith only [hlt, hr]
        have hmul : K.card * (r * (r - 1)) ≤ (2 * n) * (r * (r - 1)) := by
          calc K.card * (r * (r - 1)) ≤ n * (n - 1) := hlo.trans hp
            _ ≤ n * (2 * (r * (r - 1))) := zz24 n hnr
            _ = (2 * n) * (r * (r - 1)) := by ring
        have hpos : 0 < r * (r - 1) := Nat.mul_pos (by omega) (by omega)
        exact Nat.le_of_mul_le_mul_right hmul hpos
      · have hp := E19Part3.ordered_pairs_le K zz14 (fun _ _ => zz19 _) hlin
        simp only [zz20, Fintype.card_fin] at hp
        have hlo : K.card * (r * (r - 1)) ≤ ∑ A ∈ K, A.card * (A.card - 1) := by
          calc K.card * (r * (r - 1)) = ∑ _A ∈ K, r * (r - 1) := by simp
            _ ≤ ∑ A ∈ K, A.card * (A.card - 1) := zz8 fun A hA =>
                Nat.mul_le_mul (hsize A hA) (Nat.sub_le_sub_right (hsize A hA) 1)
        have hnr : n - 1 = 2 * (r * (r - 1)) := by
          have h1 : 2 * r ≤ 2 * r * r := by nlinarith only [hr]
          have h2 : 1 ≤ r := by omega
          have h3 : 1 ≤ n := by omega
          zify [h1, h2, h3] at hbd ⊢
          nlinarith only [hbd]
        have hmul : K.card * (r * (r - 1)) ≤ (2 * n) * (r * (r - 1)) := by
          calc K.card * (r * (r - 1)) ≤ n * (n - 1) := hlo.trans hp
            _ = (2 * n) * (r * (r - 1)) := by rw [hnr]; ring
        have hpos : 0 < r * (r - 1) := Nat.mul_pos (by omega) (by omega)
        exact Nat.le_of_mul_le_mul_right hmul hpos
      · subst hr3; subst hn15
        have hle27 : K.card ≤ 27 := by
          refine E19Part3.n15_card_le_27 K hwit hsize hlin htri ?_
          intro T hT hTcard p₁ p₂ p₃ hp₁ hp₂ hp₃ h12 h13 h23 hne
          exact E19ThreeStarCutoff.greedy_three_star_bound (n := 15) (r := 3) (K := K)
            (by omega) hT hTcard hsize hlin htri hp₁ hp₂ hp₃ h12 h13 h23 hne
        omega
    rcases E19TutteBerge.matching_or_component_partition K hKn hK2n with hmatch | htb
    · exact hmatch
    · exfalso
      obtain ⟨S, m, V, hS_sub, hV_ne, hV_sub, hV_union, hV_disj, hV_meet, hTB, hSum⟩ := htb
      obtain ⟨c₀, p, hp_ge, hRp_le, hR_ge1, hk_ge, hTB_split, hkRS⟩ :=
        E19SpectralTB.spectral_tutte_berge_bound K hr hsize hlin hK2n S m V
          hV_ne hV_sub hV_disj hV_meet hTB hSum
      set k := (V c₀).card
      set R := ∑ c ∈ zz14.erase c₀, (V c).card
      rcases hcases with hlt | hbd | ⟨hr3, hn15⟩
      ·
        omega
      ·
        have hR1 : R = 1 := by omega
        have hS0 : S.card = 0 := by omega
        have hKeq : K.card = 2 * n := by omega
        have hSemp : S = ∅ := Finset.card_eq_zero.mp hS0
        have hex_c1 : ∃ c₁ ∈ zz14.erase c₀, 1 ≤ (V c₁).card := by
          by_contra hno
          push Not at hno
          have hR0 : R = 0 := Finset.sum_eq_zero fun c hc => Nat.lt_one_iff.mp (hno c hc)
          omega
        obtain ⟨c₁, hc₁_er, hc₁_pos⟩ := hex_c1
        have hc₁_card : (V c₁).card = 1 := by
          have hle : (V c₁).card ≤ R :=
            Finset.single_le_sum (f := fun c => (V c).card) (fun _ _ => Nat.zero_le _) hc₁_er
          omega
        obtain ⟨A₀, hA₀_eq⟩ := Finset.card_eq_one.mp hc₁_card
        have hA₀_V : A₀ ∈ V c₁ := by rw [hA₀_eq]; simp
        have hA₀_K : A₀ ∈ K := (zz16.mp (hV_sub c₁ hA₀_V)).1
        have hmeet_all : ∀ B ∈ K.erase A₀, (A₀ ∩ B).Nonempty := by
          intro B hBe
          obtain ⟨hBA₀, hBK⟩ := zz4.mp hBe
          have hB_sdiff : B ∈ K \ S := by rw [hSemp, Finset.sdiff_empty]; exact hBK
          rw [← hV_union] at hB_sdiff
          obtain ⟨c₂, _, hB_V⟩ := Finset.mem_biUnion.mp hB_sdiff
          have hc_ne : c₁ ≠ c₂ := by
            intro hEq
            subst hEq
            rw [hA₀_eq] at hB_V
            exact hBA₀ (zz6.mp hB_V)
          exact Finset.not_disjoint_iff_nonempty_inter.mp (hV_meet c₁ c₂ hc_ne A₀ hA₀_V B hB_V)
        exact E19Part3.steiner_boundary_no_universal K hr hbd hKeq hsize hlin hA₀_K hmeet_all
      ·
        subst hr3; subst hn15
        have hK_ge28 : 28 ≤ K.card := by omega
        have hK_le27 : K.card ≤ 27 := by
          refine E19Part3.n15_card_le_27 K hwit hsize hlin htri ?_
          intro T hT hTcard p₁ p₂ p₃ hp₁ hp₂ hp₃ h12 h13 h23 hne
          exact E19ThreeStarCutoff.greedy_three_star_bound (n := 15) (r := 3) (K := K)
            (by omega) hT hTcard hsize hlin htri hp₁ hp₂ hp₃ h12 h13 h23 hne
        omega

theorem Erdos19_erdos_19_R1_H2_R1_H2_R1_H2_R1_H1_case2Proof : OMA.R_Erdos19_erdos_19_R1_H2_R1_H2_R1_H2_R1_H1_R1.H2 := by
  classical
  intro n r m d K U L R hr gap pack witness size lin degree disorder nonsplit tri
    _ _ _ _ _ _ _ _ _ _ _ count hd hnd _ _ _ _ _
  have big : 3 ≤ (K.filter fun A => 3 ≤ A.card).card := by
    have hf : (K.filter fun A => 3 ≤ A.card) = K :=
      Finset.filter_true_of_mem fun A hA => hr.trans (size A hA)
    rw [hf]
    omega
  obtain ⟨l,v,hl,hv,il,iv,apart,pair⟩ :=
    criticalMatching n r K hr gap pack witness size lin degree big disorder nonsplit tri
  let e := Fin.castLEEmb (show m + 1 ≤ K.card - n by omega)
  exact ⟨l ∘ e,v ∘ e,fun i => hl (e i),fun i => hv (e i),il.comp e.injective,
    iv.comp e.injective,fun i j => apart (e i) (e j),fun i => pair (e i)⟩

end OMACombCase2

theorem Erdos19_erdos_19_R1_H2_R1_H2_R1_H2_case1Proof : OMA.R_Erdos19_erdos_19_R1_H2_R1_H2_R1_H2_R1.H1 :=
  OMA.R_Erdos19_erdos_19_R1_H2_R1_H2_R1_H2_R1_H1_R1.main OMACombCase1.Erdos19_erdos_19_R1_H2_R1_H2_R1_H2_R1_H1_case1Proof OMACombCase2.Erdos19_erdos_19_R1_H2_R1_H2_R1_H2_R1_H1_case2Proof

end OMACombCase1

namespace OMACombCase2

namespace OMA.R_Erdos19_erdos_19_R1_H2_R1_H2_R1_H2_R1_H2_R1

open Finset
open scoped Classical

def H1 : Prop :=
  ∀ (n m : ℕ) (K : Finset (Finset (Fin n))) (L R : Fin m → Finset (Fin n)),
    (∀ A∈K,∀ B∈K,A≠ B → (A∩B).card≤1) →
    (∀ i,L i∈K) → (∀ i,R i∈K) → zz11 L → zz11 R →
    (∀ i j,L i≠ R j) → (∀ i,Disjoint (L i) (R i)) →
    (¬ ∃ l v : Fin (m+1) → Finset (Fin n),(∀ i,l i∈K) ∧ (∀ i,v i∈K) ∧ zz11 l ∧
      zz11 v ∧ (∀ i j,l i≠ v j) ∧ ∀ i,Disjoint (l i) (v i)) →
    ∀ (P Q : Finset (Fin m)) (i j : Fin m) (x y : Finset (Fin n)),
    Disjoint P Q → i∈P → j∈Q → 2≤ P.card → 2≤ Q.card →
    (∀ h∈P,h≠ i → Disjoint (L i) (L h)) → (∀ h∈Q,h≠ j → Disjoint (L j) (L h)) →
    x∈K → y∈K → (∀ h,L h≠ x ∧ R h≠ x ∧ L h≠ y ∧ R h≠ y) →
    (∀ h∈P,Disjoint x (R h)) → (∀ h∈Q,Disjoint y (R h)) → x≠ y →
    ∃ (S : Finset (Fin m)) (c : Fin m) (z : Finset (Fin n)),
      ((S=P ∧ c=i ∧ z=x) ∨ (S=Q ∧ c=j ∧ z=y)) ∧ c∈S ∧
      ∀ w : Finset (Fin n) → ℝ,(∀ A,0≤ w A) →
      2*(∑ h∈S,(w z+w (L h))*w (R h))+2*w (L c)*(∑ h∈S.erase c,w (L h)) ≤
        ((z.card:ℝ)-1)*w z^2+(∑ h∈S,((((L h).card:ℝ)-1)*w (L h)^2+(((R h).card:ℝ)-1)*w (R h)^2))

lemma uniform_energy (h k : ℤ) :
    h*(2*(h*(h-1))^2+(2*(h-1))^2+2*(k-1)*h^2)-
      (4*(h*(h-1))*(2*(h-1))+4*(k-1)*(h*(h-1))*h+2*(k-1)*h^2) =
    2*h*(h-1)*((h-1)*(h^2-2)-(k-1)*h) := by ring

lemma unit_budget (X Y Z k : ℤ)
    (h : 4*(1:ℤ)*1+4*(k-1)*1*1+2*(k-1)*1^2 ≤ 1^2*X+1^2*Y+1^2*Z) :
    6*k-2 ≤ X+Y+Z := by nlinarith only [h]

lemma scaled_cross_contradiction (s t A B : ℝ) (hs : 0<s) (ht : 0<t)
    (hA : A<s^2) (hB : B<t^2)
    (hGram : 0≤ t^2*A+s^2*B-2*s^2*t^2) : False := by
  have hp := mul_lt_mul_of_pos_left hA (show 0<t^2 by positivity)
  have hq := mul_lt_mul_of_pos_left hB (show 0<s^2 by positivity)
  nlinarith only [hp,hq,hGram]

lemma bridge_complete (d a b u : ℝ) (hd : d≠0) :
    d*u^2-2*(a+b)*u = d*(u-(a+b)/d)^2-(a+b)^2/d := by
  field_simp [hd] <;> ring

lemma leaf_complete (p q a b u v : ℝ) (hp : p≠0) (hdet : p*q-1≠0) :
    p*u^2+q*v^2-2*u*v-2*a*u-2*b*v =
      p*(u-(a+v)/p)^2+(q-1/p)*(v-(a+p*b)/(p*q-1))^2-
      (q*a^2+2*a*b+p*b^2)/(p*q-1) := by
  field_simp [hp,hdet] <;> ring

def H2 : Prop :=
  ∀ (n r : ℕ) (K : Finset (Finset (Fin n))), 3≤ r → r*r+r-1≤ n → n≤ r*((n-r)/(r-1)) →
    (∃ T∈K,T.card=r) → (∀ A∈K,r≤ A.card) → (∀ A∈K,∀ B∈K,A≠ B → (A∩B).card≤1) →
    (∀ T∈K,n≤((K.erase T).filter fun A => (T∩A).Nonempty).card) → 3≤(K.filter fun A => 3≤ A.card).card →
    (¬ ∃ e : Fin n ≃ Fin n,∀ A∈K.image (Finset.map e.toEmbedding),3≤ A.card → ∃ l v : Fin n,A=Finset.Icc l v) →
    (¬ ∃ P Q : Finset (Finset (Fin n)),P∪Q=K ∧ Disjoint P Q ∧
      (∀ A∈P,∀ B∈P,A≠ B → (A∩B).Nonempty) ∧ (∀ A∈Q,∀ B∈Q,A≠ B → (A∩B).Nonempty)) →
    (¬ ∃ T⊆K,T.card=3 ∧ ∀ A∈T,∀ B∈T,A≠ B → Disjoint A B) →
    ∀ (m : ℕ) (L R : Fin m → Finset (Fin n)) (U : Finset (Finset (Fin n))),
    (∀ i,L i∈K) → (∀ i,R i∈K) → zz11 L → zz11 R → (∀ i j,L i≠ R j) →
    (∀ i,Disjoint (L i) (R i)) → U⊆K → (∀ A∈U,∀ B∈U,¬ Disjoint A B) → (∀ i,∀ A∈U,¬ Disjoint (L i) A) →
    (∀ i,L i∉U) → (∀ i,R i∉U) → (K.card=U.card+2*m) → (n < U.card+m) → (4 * (r - 1) ≤ m) →
    (∃ g : (U∪univ.image L : Finset _) → ℝ,(∃ A,g A≠0) ∧ (∑ A,g A)=0 ∧
      (∀ A,A.val∈U → g A=0) ∧ ∀ i : Fin n,(∑ B,g B*(if i∈B.val then 1 else 0))=0) →
    ∀ (P Q : Finset (Fin m)) (i j : Fin m) (x y : Finset (Fin n)),
    Disjoint P Q → i∈P → j∈Q → r≤ P.card → r≤ Q.card →
    (∀ a∈P,a≠ i → Disjoint (L i) (L a)) → (∀ b∈Q,b≠ j → Disjoint (L j) (L b)) → x∈U → y∈U →
    (∀ a∈P,∀ v∈U,Disjoint v (R a) ↔ v=x) → (∀ b∈Q,∀ v∈U,Disjoint v (R b) ↔ v=y) →
    (x≠ y → ∀ a∈P,∀ b∈Q,¬ Disjoint (L a) (L b)) →
    (x≠ y → ∃ (S : Finset (Fin m)) (c : Fin m) (z : Finset (Fin n)),
      ((S=P ∧ c=i ∧ z=x) ∨ (S=Q ∧ c=j ∧ z=y)) ∧ c∈S ∧
      ∀ w : Finset (Fin n) → ℝ,(∀ A,0≤ w A) →
      2*(∑ h∈S,(w z+w (L h))*w (R h))+2*w (L c)*(∑ h∈S.erase c,w (L h)) ≤
        ((z.card:ℝ)-1)*w z^2+(∑ h∈S,((((L h).card:ℝ)-1)*w (L h)^2+(((R h).card:ℝ)-1)*w (R h)^2))) →
    ∃ l v : Fin (m+1) → Finset (Fin n),(∀ i,l i∈K) ∧ (∀ i,v i∈K) ∧ zz11 l ∧
      zz11 v ∧ (∀ i j,l i≠ v j) ∧ ∀ i,Disjoint (l i) (v i)

set_option maxHeartbeats 0 in
theorem main : H1 → H2 → OMA.R_Erdos19_erdos_19_R1_H2_R1_H2_R1_H2_R1.H2 := by
  classical
  intro h1 h2 n r K hr gap pack witness size linear degree many disorder nonsplit tri
    m L R U lk rk il ir apart matched sub um lm lo ro count big band dep stars
  by_contra hn
  obtain ⟨P,Q,i,j,x,y,hPQ,hi,hj,hP,hQ,hstarP,hstarQ,hx,hy,hrootP,hrootQ,hcross⟩ := stars
  have h2P : 2 ≤ P.card := by omega
  have h2Q : 2 ≤ Q.card := by omega
  have hfresh : ∀ h,L h≠ x ∧ R h≠ x ∧ L h≠ y ∧ R h≠ y := by
    intro h
    refine ⟨?_,?_,?_,?_⟩
    · intro he; exact lo h (he.symm ▸ hx)
    · intro he; exact ro h (he.symm ▸ hx)
    · intro he; exact lo h (he.symm ▸ hy)
    · intro he; exact ro h (he.symm ▸ hy)
  have hp : ∀ a∈P,Disjoint x (R a) := fun a ha => (hrootP a ha x hx).mpr rfl
  have hq : ∀ a∈Q,Disjoint y (R a) := fun a ha => (hrootQ a ha y hy).mpr rfl
  apply hn
  apply h2 n r K hr gap pack witness size linear degree many disorder nonsplit tri
    m L R U lk rk il ir apart matched sub um lm lo ro count big band dep
    P Q i j x y hPQ hi hj hP hQ hstarP hstarQ hx hy hrootP hrootQ hcross
  intro hxy
  obtain ⟨S,c,z,hsel,hc,hbudget⟩ := h1 n m K L R linear lk rk il ir apart matched hn
    P Q i j x y hPQ hi hj h2P h2Q hstarP hstarQ (sub hx) (sub hy) hfresh hp hq hxy
  exact ⟨S,c,z,hsel,hc,hbudget⟩

end OMA.R_Erdos19_erdos_19_R1_H2_R1_H2_R1_H2_R1_H2_R1

namespace DoubleStar
open Finset
open scoped Classical

private def cluster {α : Type*} {m : ℕ} (L R : Fin m → α) (S : Finset (Fin m))
    (z A : α) : Prop := A = z ∨ ∃ a ∈ S, A = L a ∨ A = R a

private lemma stays {α : Type*} {C : α → Prop} {e : Equiv.Perm α}
    (fix : ∀ a, ¬ C a → e a = a) {a : α} (ha : C a) : C (e a) := by
  by_contra hn
  have h : e a = a := e.injective (fix _ hn)
  exact hn (h.symm ▸ ha)

private theorem rotate {n m : ℕ} (L R : Fin m → Finset (Fin n))
    (il : zz11 L) (ir : zz11 R) (sep : ∀ a b, L a ≠ R b)
    (mat : ∀ a, Disjoint (L a) (R a)) (S : Finset (Fin m)) (c : Fin m)
    (hc : c ∈ S) (hsize : 2 ≤ S.card) (z : Finset (Fin n))
    (fresh : ∀ a, L a ≠ z ∧ R a ≠ z) (root : ∀ a ∈ S, Disjoint z (R a))
    (star : ∀ a ∈ S, a ≠ c → Disjoint (L c) (L a))
    (A : Finset (Fin n)) (hA : cluster L R S z A) :
    ∃ e : Equiv.Perm (Finset (Fin n)), e z = A ∧
      (∀ v, ¬ cluster L R S z v → e v = v) ∧ ∀ k, Disjoint (e (L k)) (e (R k)) := by
  classical
  rcases hA with rfl | ⟨a, ha, rfl | rfl⟩
  · exact ⟨Equiv.refl _, rfl, fun _ _ => rfl, mat⟩
  · refine ⟨Equiv.swap z (L a), Equiv.swap_apply_left .., ?_, ?_⟩
    · intro v hv
      exact Equiv.swap_apply_of_ne_of_ne (fun h => hv (Or.inl h))
        (fun h => hv (Or.inr ⟨a, ha, Or.inl h⟩))
    · intro k
      rw [Equiv.swap_apply_of_ne_of_ne (fresh k).2 (sep a k).symm]
      by_cases hk : k = a
      · subst k
        simpa using root a ha
      · rw [Equiv.swap_apply_of_ne_of_ne (fresh k).1 (il.ne hk)]
        exact mat k
  · obtain ⟨b, hb, hba, hdis⟩ :
        ∃ b ∈ S, b ≠ a ∧ Disjoint (L a) (L b) := by
      by_cases h : a = c
      · subst a
        obtain ⟨b,hb,hn⟩ := S.exists_mem_ne (by omega) c
        exact ⟨b,hb,hn,star b hb hn⟩
      · exact ⟨c,hc,Ne.symm h,(star a ha h).symm⟩
    let e := (Equiv.swap z (L b)).trans (Equiv.swap (L b) (R a))
    refine ⟨e, by simp [e], ?_, ?_⟩
    · intro v hv
      have h₁ : v ≠ z := fun h => hv (Or.inl h)
      have h₂ : v ≠ L b := fun h => hv (Or.inr ⟨b,hb,Or.inl h⟩)
      have h₃ : v ≠ R a := fun h => hv (Or.inr ⟨a,ha,Or.inr h⟩)
      simp [e, Equiv.swap_apply_of_ne_of_ne, h₁, h₂, h₃]
    · intro k
      have hl (hk : k ≠ b) : e (L k) = L k := by
        simp [e, Equiv.swap_apply_of_ne_of_ne, (fresh k).1, il.ne hk, sep k a]
      have hr (hk : k ≠ a) : e (R k) = R k := by
        simp [e, Equiv.swap_apply_of_ne_of_ne, (fresh k).2, (sep b k).symm, ir.ne hk]
      by_cases h : k = a
      · subst k
        rw [hl hba.symm]
        simpa [e, Equiv.swap_apply_of_ne_of_ne (fresh a).2 (sep b a).symm] using hdis
      by_cases h' : k = b
      · subst k
        rw [hr hba]
        simpa [e, Equiv.swap_apply_of_ne_of_ne (fresh b).1.symm (fresh a).2.symm] using root b hb
      · rw [hl h', hr h]
        exact mat k

end DoubleStar
namespace DoubleStar
open Finset
open scoped Classical

private theorem no_cross {n m : ℕ} (K : Finset (Finset (Fin n))) (L R : Fin m → Finset (Fin n))
    (lk : ∀ i, L i ∈ K) (rk : ∀ i, R i ∈ K)
    (il : zz11 L) (ir : zz11 R) (sep : ∀ a b, L a ≠ R b)
    (mat : ∀ a, Disjoint (L a) (R a))
    (hn : ¬ ∃ l v : Fin (m+1) → Finset (Fin n), (∀ a,l a∈K) ∧ (∀ a,v a∈K) ∧
      zz11 l ∧ zz11 v ∧ (∀ a b,l a≠v b) ∧ ∀ a,Disjoint (l a) (v a))
    (P Q : Finset (Fin m)) (hpq : Disjoint P Q) (i j : Fin m) (hi : i ∈ P) (hj : j ∈ Q)
    (hp : 2 ≤ P.card) (hq : 2 ≤ Q.card) (x y : Finset (Fin n)) (hx : x ∈ K) (hy : y ∈ K)
    (xy : x ≠ y) (fresh : ∀ h,L h≠ x ∧ R h≠ x ∧ L h≠ y ∧ R h≠ y)
    (sp : ∀ a ∈ P, a ≠ i → Disjoint (L i) (L a))
    (sq : ∀ a ∈ Q, a ≠ j → Disjoint (L j) (L a))
    (rp : ∀ a ∈ P, Disjoint x (R a)) (rq : ∀ a ∈ Q, Disjoint y (R a))
    {A B : Finset (Fin n)} (ha : cluster L R P x A) (hb : cluster L R Q y B) :
    ¬ Disjoint A B := by
  classical
  intro hab
  have apart (v) (hpv : cluster L R P x v) (hqv : cluster L R Q y v) : False := by
    have hidx := zz17.mp hpq
    rcases hpv with rfl | ⟨a, ha, rfl | rfl⟩ <;>
      rcases hqv with eq | ⟨b, hb, eq | eq⟩ <;> grind
  obtain ⟨e, he, ef, em⟩ := rotate L R il ir sep mat P i hi hp x
    (fun k => ⟨(fresh k).1, (fresh k).2.1⟩) rp sp _ ha
  obtain ⟨f, hf, ff, fm⟩ := rotate L R il ir sep mat Q j hj hq y
    (fun k => (fresh k).2.2) rq sq _ hb
  let g := e.trans f
  have gx : g x = A := by
    change f (e x) = _
    rw [he, ff A (apart A ha)]
  have gy : g y = B := by
    change f (e y) = _
    rw [ef y (fun hy' => apart y hy' (Or.inl rfl)), hf]
  have inK (S : Finset (Fin m)) (z : Finset (Fin n)) (hz : z ∈ K)
      {v} (hv : cluster L R S z v) : v ∈ K := by
    rcases hv with rfl | ⟨k, _, rfl | rfl⟩
    exacts [hz, lk k, rk k]
  have home {v} (hv : v ∈ K) : g v ∈ K := by
    have ev : e v ∈ K := by
      by_cases h : cluster L R P x v
      · exact inK P x hx (stays ef h)
      · rwa [ef v h]
    change f (e v) ∈ K
    by_cases h : cluster L R Q y (e v)
    · exact inK Q y hy (stays ff h)
    · rwa [ff _ h]
  have good (k) : Disjoint (g (L k)) (g (R k)) := by
    change Disjoint (f (e (L k))) (f (e (R k)))
    by_cases hk : k ∈ P
    · have hl := stays ef (show cluster L R P x (L k) from Or.inr ⟨k,hk,Or.inl rfl⟩)
      have hr := stays ef (show cluster L R P x (R k) from Or.inr ⟨k,hk,Or.inr rfl⟩)
      rw [ff _ (apart _ hl), ff _ (apart _ hr)]
      exact em k
    · have hl : ¬ cluster L R P x (L k) := by
        rintro (eq | ⟨t,ht,eq | eq⟩) <;> grind
      have hr : ¬ cluster L R P x (R k) := by
        rintro (eq | ⟨t,ht,eq | eq⟩) <;> grind
      rw [ef _ hl, ef _ hr]
      exact fm k
  let u : Fin (m+1) → Finset (Fin n) := Fin.cons x L
  let v : Fin (m+1) → Finset (Fin n) := Fin.cons y R
  have ui : zz11 u :=
    Fin.cons_injective_of_injective (fun ⟨k,h⟩ => (fresh k).1 h) il
  have vi : zz11 v :=
    Fin.cons_injective_of_injective (fun ⟨k,h⟩ => (fresh k).2.2.2 h) ir
  apply hn
  refine ⟨g ∘ u, g ∘ v, fun k => home (Fin.cases (motive := fun k => u k ∈ K) hx lk k),
    fun k => home (Fin.cases (motive := fun k => v k ∈ K) hy rk k),
    g.injective.comp ui, g.injective.comp vi, ?_, ?_⟩
  · intro a b h
    have h' : u a = v b := g.injective h
    revert h'
    refine Fin.cases ?_ (fun a => ?_) a <;> refine Fin.cases ?_ (fun b => ?_) b
    exacts [xy, fun h => (fresh b).2.1 h.symm, (fresh a).2.2.1, sep a b]
  · refine Fin.cases ?_ good
    change Disjoint (g x) (g y)
    rwa [gx, gy]

end DoubleStar
namespace DoubleStar
open Finset
open scoped Classical

private abbrev Lift (n : ℕ) := (Fin n → ℝ) × ℝ

private noncomputable def form {n : ℕ} (u v : Lift n) : ℝ :=
  dotProduct u.1 v.1 - u.2*v.2

private lemma form_comm {n : ℕ} (u v : Lift n) : form u v = form v u := by
  simp only [form, dotProduct_comm u.1 v.1, mul_comm u.2 v.2]

private lemma form_add {n : ℕ} (u v t : Lift n) : form u (v+t) = form u v + form u t := by
  simp [form, dotProduct_add, mul_add]
  ring

private lemma add_form {n : ℕ} (u v t : Lift n) : form (u+v) t = form u t + form v t := by
  rw [form_comm, form_add, form_comm t u, form_comm t v]

private lemma form_sum {n : ℕ} {ι : Type*} (u : Lift n) (S : Finset ι) (f : ι → Lift n) :
    form u (∑ i ∈ S, f i) = ∑ i ∈ S, form u (f i) := by
  classical
  induction S using Finset.induction_on with
  | empty => simp [form]
  | insert a S ha ih => simp [ha, form_add, ih]

private lemma sum_form {n : ℕ} {ι : Type*} (S : Finset ι) (f : ι → Lift n) (u : Lift n) :
    form (∑ i ∈ S, f i) u = ∑ i ∈ S, form (f i) u := by
  rw [form_comm, form_sum]
  exact sum_congr rfl fun i _ => form_comm _ _

private noncomputable def atom {n : ℕ} (w : Finset (Fin n) → ℝ) (A : Finset (Fin n)) :
    Lift n := (fun p => if p ∈ A then w A else 0, w A)

private lemma atom_form {n : ℕ} (w u : Finset (Fin n) → ℝ) (A B : Finset (Fin n)) :
    form (atom w A) (atom u B) = ((A ∩ B).card - (1 : ℝ)) * w A * u B := by
  classical
  have h (i : Fin n) :
      (if i ∈ A then w A else 0) * (if i ∈ B then u B else 0) =
        if i ∈ A ∩ B then w A * u B else 0 := by
    by_cases ha : i ∈ A <;> by_cases hb : i ∈ B <;> simp [ha,hb]
  have hs : (univ.filter fun p => p ∈ A ∧ p ∈ B) = A ∩ B := by ext; simp
  simp [form, atom, dotProduct, h, ← Finset.sum_filter, hs]
  ring

private lemma form_index {n : ℕ} (u v : Lift n) (h : form u v = 0)
    (hu : form u u < 0) (hv : form v v < 0) : False := by
  have pos (t : Fin n → ℝ) : 0 ≤ dotProduct t t :=
    sum_nonneg fun i _ => mul_self_nonneg (t i)
  have d (w : Lift n) (hw : form w w < 0) : w.2 ≠ 0 := by
    intro hz
    simp [form,hz] at hw
    exact (pos _).not_gt hw
  have cert := pos (v.2 • u.1 - u.2 • v.1)
  simp only [sub_dotProduct, dotProduct_sub, dotProduct_smul, smul_dotProduct,
    smul_eq_mul, dotProduct_comm v.1 u.1] at cert
  have a := mul_neg_of_pos_of_neg (sq_pos_of_ne_zero (d v hv)) hu
  have b := mul_neg_of_pos_of_neg (sq_pos_of_ne_zero (d u hu)) hv
  unfold form at a b h
  rw [sub_eq_zero.mp h] at cert
  nlinarith only [a,b,cert]

private noncomputable def bouquet {n m : ℕ} (L R : Fin m → Finset (Fin n))
    (S : Finset (Fin m)) (z : Finset (Fin n)) (w : Finset (Fin n) → ℝ) : Lift n :=
  atom w z + ∑ k ∈ S, (atom w (L k) + atom w (R k))

end DoubleStar
namespace DoubleStar
open Finset
open scoped Classical

private lemma sum_self_bound {n : ℕ} {ι : Type*} (T : Finset ι) (v : ι → Lift n)
    (h : ∀ i ∈ T, ∀ j ∈ T, i ≠ j → form (v i) (v j) ≤ 0) :
    form (∑ i ∈ T, v i) (∑ i ∈ T, v i) ≤ ∑ i ∈ T, form (v i) (v i) := by
  classical
  rw [sum_form]
  apply sum_le_sum
  intro i hi
  rw [form_sum, ← T.sum_erase_add _ hi]
  exact add_le_of_nonpos_left (sum_nonpos fun j hj =>
    h i hi j (mem_of_mem_erase hj) (Ne.symm (ne_of_mem_erase hj)))

private theorem budget {n m : ℕ} (K : Finset (Finset (Fin n))) (L R : Fin m → Finset (Fin n))
    (linear : ∀ A ∈ K, ∀ B ∈ K, A ≠ B → (A ∩ B).card ≤ 1)
    (lk : ∀ a, L a ∈ K) (rk : ∀ a, R a ∈ K) (il : zz11 L)
    (ir : zz11 R) (apart : ∀ a b, L a ≠ R b) (mat : ∀ a, Disjoint (L a) (R a))
    (S : Finset (Fin m)) (c : Fin m) (hc : c ∈ S) (z : Finset (Fin n)) (hz : z ∈ K)
    (fresh : ∀ k, L k ≠ z) (root : ∀ k ∈ S, Disjoint z (R k))
    (star : ∀ h ∈ S, h ≠ c → Disjoint (L c) (L h))
    (w : Finset (Fin n) → ℝ) (hw : ∀ A, 0 ≤ w A)
    (good : 0 ≤ form (bouquet L R S z w) (bouquet L R S z w)) :
    2*(∑ h∈S,(w z+w (L h))*w (R h))+2*w (L c)*(∑ h∈S.erase c,w (L h)) ≤
        ((z.card:ℝ)-1)*w z^2+(∑ h∈S,((((L h).card:ℝ)-1)*w (L h)^2+(((R h).card:ℝ)-1)*w (R h)^2)) := by
  classical
  let v k := atom w (L k) + atom w (R k)
  let d (A : Finset (Fin n)) := ((A.card : ℝ) - 1) * w A ^ 2
  have diag (A) : form (atom w A) (atom w A) = d A := by
    simp [atom_form, d, sq, mul_assoc]
  have off {A B} (ha : A ∈ K) (hb : B ∈ K) (ne : A ≠ B) :
      form (atom w A) (atom w B) ≤ 0 := by
    rw [atom_form]
    have h : ((A ∩ B).card : ℝ) ≤ 1 := by exact_mod_cast linear _ ha _ hb ne
    exact mul_nonpos_of_nonpos_of_nonneg
      (mul_nonpos_of_nonpos_of_nonneg (sub_nonpos.mpr h) (hw _)) (hw _)
  have dis {A B} (hd : Disjoint A B) : form (atom w A) (atom w B) = - (w A * w B) := by
    simp [atom_form, Finset.disjoint_iff_inter_eq_empty.mp hd]
  have two (a b : Lift n) :
      form (a+b) (a+b) = form a a + 2 * form a b + form b b := by
    simp only [add_form, form_add, form_comm b a]
    ring
  have vd (k) : form (v k) (v k) = d (L k) + d (R k) - 2*w (L k)*w (R k) := by
    dsimp only [v]
    rw [two, diag, diag, dis (mat k)]
    ring
  have vo {i j} (hn : i ≠ j) : form (v i) (v j) ≤ 0 := by
    simp only [v, add_form, form_add]
    linarith only [off (lk i) (lk j) (il.ne hn), off (rk i) (rk j) (ir.ne hn),
      off (lk i) (rk j) (apart i j), off (rk i) (lk j) (Ne.symm (apart j i))]
  have vc {j} (hj : j ∈ S.erase c) : form (v c) (v j) ≤ -(w (L c) * w (L j)) := by
    have ne := ne_of_mem_erase hj
    simp only [v, add_form, form_add, dis (star _ (mem_of_mem_erase hj) ne)]
    linarith only [off (rk c) (rk j) (ir.ne (Ne.symm ne)), off (lk c) (rk j) (apart c j),
      off (rk c) (lk j) (Ne.symm (apart j c))]
  have vz {k} (hk : k ∈ S) : form (atom w z) (v k) ≤ -(w z * w (R k)) := by
    simp only [v, form_add, dis (root k hk)]
    linarith only [off hz (lk k) (Ne.symm (fresh k))]
  have zsum : form (atom w z) (∑ k ∈ S, v k) ≤ - ∑ k ∈ S, w z * w (R k) := by
    rw [form_sum, ← sum_neg_distrib]
    exact sum_le_sum fun _ hk => vz hk
  have csum : form (v c) (∑ k ∈ S.erase c, v k) ≤ - (w (L c) * ∑ k ∈ S.erase c, w (L k)) := by
    rw [form_sum, mul_sum, ← sum_neg_distrib]
    exact sum_le_sum fun _ hk => vc hk
  have rest := sum_self_bound (S.erase c) v (fun _ _ _ _ h => vo h)
  have esum : form (∑ k ∈ S, v k) (∑ k ∈ S, v k) ≤
      (∑ k ∈ S, form (v k) (v k)) - 2 * w (L c) * ∑ k ∈ S.erase c, w (L k) := by
    rw [← S.add_sum_erase v hc, two, ← S.add_sum_erase (fun k => form (v k) (v k)) hc]
    linarith only [rest,csum]
  change 0 ≤ form (atom w z + ∑ k ∈ S, v k) (atom w z + ∑ k ∈ S, v k) at good
  rw [two, diag] at good
  simp only [vd, sum_sub_distrib, mul_assoc, ← mul_sum] at esum
  change _ ≤ d z + ∑ k ∈ S, (d (L k) + d (R k))
  simp only [add_mul, sum_add_distrib]
  simp only [sum_add_distrib] at esum
  linarith only [good,zsum,esum]

end DoubleStar
namespace DoubleStar
open Finset
open scoped Classical

private theorem bouquet_zero {n m : ℕ} (L R : Fin m → Finset (Fin n)) (S : Finset (Fin m))
    (z : Finset (Fin n)) (w : Finset (Fin n) → ℝ) (t : Lift n)
    (h : ∀ A, cluster L R S z A → form (atom w A) t = 0) :
    form (bouquet L R S z w) t = 0 := by
  rw [bouquet, add_form, sum_form, h z (Or.inl rfl), zero_add]
  apply sum_eq_zero
  intro a ha
  rw [add_form, h (L a) (Or.inr ⟨a,ha,Or.inl rfl⟩),
    h (R a) (Or.inr ⟨a,ha,Or.inr rfl⟩), zero_add]

end DoubleStar

open DoubleStar Finset

theorem Erdos19_erdos_19_R1_H2_R1_H2_R1_H2_R1_H2_case1Proof : OMA.R_Erdos19_erdos_19_R1_H2_R1_H2_R1_H2_R1_H2_R1.H1 := by
  classical
  intro n m K L R linear lk rk il ir sep mat hn P Q i j hx hy hpq hi hj hp hq sp sq
    hxK hyK fresh rp rq xy
  have cross := @no_cross n m K L R lk rk il ir sep mat hn P Q hpq i j hi hj hp hq
    hx hy hxK hyK xy fresh sp sq rp rq
  have inK {S : Finset (Fin m)} {z A} (hz : z ∈ K) (ha : cluster L R S z A) : A ∈ K := by
    rcases ha with rfl | ⟨k, _, rfl | rfl⟩
    exacts [hz, lk k, rk k]
  have meet {A B} (ha : cluster L R P hx A) (hb : cluster L R Q hy B) :
      (A ∩ B).card = 1 := by
    have ne : A ≠ B := by
      rintro rfl
      have no := zz17.mp hpq
      rcases ha with rfl | ⟨a,ha,rfl | rfl⟩ <;>
        rcases hb with eq | ⟨b,hb,eq | eq⟩ <;> grind
    have upper := linear A (inK hxK ha) B (inK hyK hb) ne
    have lower := Finset.card_pos.mpr (Finset.not_disjoint_iff_nonempty_inter.mp (cross ha hb))
    omega
  have orth (w u : Finset (Fin n) → ℝ) :
      form (bouquet L R P hx w) (bouquet L R Q hy u) = 0 := by
    apply bouquet_zero
    intro A ha
    rw [form_comm]
    apply bouquet_zero
    intro B hb
    rw [form_comm, atom_form, meet ha hb]
    norm_num
  by_cases good : ∀ w, 0 ≤ form (bouquet L R P hx w) (bouquet L R P hx w)
  · exact ⟨P, i, hx, Or.inl ⟨rfl,rfl,rfl⟩, hi, fun w hw =>
      budget K L R linear lk rk il ir sep mat P i hi hx hxK (fun k => (fresh k).1)
        rp sp w hw (good w)⟩
  · push Not at good
    obtain ⟨w, hw⟩ := good
    refine ⟨Q, j, hy, Or.inr ⟨rfl,rfl,rfl⟩, hj, ?_⟩
    intro u hu
    apply budget K L R linear lk rk il ir sep mat Q j hj hy hyK (fun k => (fresh k).2.2.1)
      rq sq u hu
    exact le_of_not_gt (fun bad => form_index _ _ (orth w u) hw bad)

namespace E19MatchingRestriction

namespace E19ThreeStarCutoff

open Finset
open scoped Classical

def Star {n : ℕ} (K : Finset (Finset (Fin n))) (T : Finset (Fin n)) (p : Fin n) :
    Finset (Finset (Fin n)) :=
  (K.erase T).filter (fun A => p ∈ A)

private lemma star_erase_subset_compl {n : ℕ} {K : Finset (Finset (Fin n))} {T A : Finset (Fin n)}
    (hT : T ∈ K) (hlin : ∀ X ∈ K, ∀ Y ∈ K, X ≠ Y → (X ∩ Y).card ≤ 1)
    {p : Fin n} (hpT : p ∈ T) (hA : A ∈ Star K T p) :
    A.erase p ⊆ zz14 \ T := by
  obtain ⟨hAe, hpA⟩ := zz0.mp hA
  obtain ⟨hAT, hAK⟩ := zz4.mp hAe
  intro q hq
  obtain ⟨hqp, hqA⟩ := zz4.mp hq
  refine zz16.mpr ⟨zz2 q, ?_⟩
  intro hqT
  have hsub : ({p, q} : Finset (Fin n)) ⊆ T ∩ A := by
    intro z hz
    simp only [zz9, zz6] at hz
    rcases hz with rfl | rfl
    · exact zz3.mpr ⟨hpT, hpA⟩
    · exact zz3.mpr ⟨hqT, hqA⟩
  have h2 : 2 ≤ (T ∩ A).card := by
    have hpair : ({p, q} : Finset (Fin n)).card = 2 := zz13 (Ne.symm hqp)
    exact hpair ▸ zz5 hsub
  have := hlin T hT A hAK hAT.symm
  omega

private lemma star_sum_budget {n r : ℕ} {K : Finset (Finset (Fin n))} {T : Finset (Fin n)}
    (hT : T ∈ K) (hTcard : T.card = r)
    (hlin : ∀ X ∈ K, ∀ Y ∈ K, X ≠ Y → (X ∩ Y).card ≤ 1)
    {p : Fin n} (hpT : p ∈ T) :
    ∑ A ∈ Star K T p, (A.card - 1) ≤ n - r := by
  have hpw : ((Star K T p : Set (Finset (Fin n)))).PairwiseDisjoint (fun A => A.erase p) := by
    intro A hA B hB hAB
    have hAK : A ∈ K := zz1 (zz0.mp hA).1
    have hBK : B ∈ K := zz1 (zz0.mp hB).1
    have hpA : p ∈ A := (zz0.mp hA).2
    have hpB : p ∈ B := (zz0.mp hB).2
    change Disjoint (A.erase p) (B.erase p)
    rw [zz17]
    intro q hqA hqB
    obtain ⟨hqp, hqA'⟩ := zz4.mp hqA
    obtain ⟨_, hqB'⟩ := zz4.mp hqB
    have hsub : ({p, q} : Finset (Fin n)) ⊆ A ∩ B := by
      intro z hz
      simp only [zz9, zz6] at hz
      rcases hz with rfl | rfl
      · exact zz3.mpr ⟨hpA, hpB⟩
      · exact zz3.mpr ⟨hqA', hqB'⟩
    have h2 : 2 ≤ (A ∩ B).card := by
      have hpair : ({p, q} : Finset (Fin n)).card = 2 := zz13 (Ne.symm hqp)
      exact hpair ▸ zz5 hsub
    have := hlin A hAK B hBK hAB
    omega
  have hsub : (Star K T p).biUnion (fun A => A.erase p) ⊆ zz14 \ T := by
    intro q hq
    obtain ⟨A, hA, hqA⟩ := Finset.mem_biUnion.mp hq
    exact star_erase_subset_compl hT hlin hpT hA hqA
  have hcard : (zz14 \ T).card = n - r := by
    rw [zz18 (zz19 T), zz20,
      Fintype.card_fin, hTcard]
  calc ∑ A ∈ Star K T p, (A.card - 1)
      = ∑ A ∈ Star K T p, (A.erase p).card := by
        refine zz12 rfl fun A hA => ?_
        exact (zz7 (zz0.mp hA).2).symm
    _ = ((Star K T p).biUnion (fun A => A.erase p)).card := (zz21 hpw).symm
    _ ≤ (zz14 \ T).card := zz5 hsub
    _ = n - r := hcard

private lemma star_card_mul_le {n r : ℕ} {K : Finset (Finset (Fin n))} {T : Finset (Fin n)}
    (hT : T ∈ K) (hTcard : T.card = r)
    (hsize : ∀ A ∈ K, r ≤ A.card)
    (hlin : ∀ X ∈ K, ∀ Y ∈ K, X ≠ Y → (X ∩ Y).card ≤ 1)
    {p : Fin n} (hpT : p ∈ T) :
    (Star K T p).card * (r - 1) ≤ n - r := by
  calc (Star K T p).card * (r - 1)
      = ∑ _A ∈ Star K T p, (r - 1) := by simp
    _ ≤ ∑ A ∈ Star K T p, (A.card - 1) := by
        refine zz8 fun A hA => ?_
        have hAK : A ∈ K := zz1 (zz0.mp hA).1
        have := hsize A hAK
        omega
    _ ≤ n - r := star_sum_budget hT hTcard hlin hpT

private lemma star_hit_le_card_sub_one {n : ℕ} {K : Finset (Finset (Fin n))} {T A : Finset (Fin n)}
    (hT : T ∈ K) (hlin : ∀ X ∈ K, ∀ Y ∈ K, X ≠ Y → (X ∩ Y).card ≤ 1)
    {x y : Fin n} (hxT : x ∈ T) (hyT : y ∈ T) (hxy : x ≠ y) (hA : A ∈ Star K T x) :
    ((Star K T y).filter (fun B => (A ∩ B).Nonempty)).card ≤ A.card - 1 := by
  let H := (Star K T y).filter (fun B => (A ∩ B).Nonempty)
  have hsubA : A.erase x ⊆ zz14 \ T := star_erase_subset_compl hT hlin hxT hA
  have hxA : x ∈ A := (zz0.mp hA).2
  have hwitness : ∀ B ∈ H, ∃ q ∈ A.erase x, q ∈ B := by
    intro B hB
    obtain ⟨hBy, q, hq⟩ := zz0.mp hB
    obtain ⟨hqA, hqB⟩ := zz3.mp hq
    have hqx : q ≠ x := by
      intro hq_eq
      subst q
      have hsub : ({x, y} : Finset (Fin n)) ⊆ T ∩ B := by
        intro z hz
        simp only [zz9, zz6] at hz
        rcases hz with rfl | rfl
        · exact zz3.mpr ⟨hxT, hqB⟩
        · exact zz3.mpr ⟨hyT, (zz0.mp hBy).2⟩
      have h2 : 2 ≤ (T ∩ B).card := by
        have hpair : ({x, y} : Finset (Fin n)).card = 2 := zz13 hxy
        exact hpair ▸ zz5 hsub
      obtain ⟨hBT, hBK⟩ := zz4.mp (zz0.mp hBy).1
      have := hlin T hT B hBK hBT.symm
      omega
    exact ⟨q, zz4.mpr ⟨hqx, hqA⟩, hqB⟩
  let f : Finset (Fin n) → Fin n := fun B =>
    if h : B ∈ H then (hwitness B h).choose else x
  have hf_mem : ∀ B ∈ H, f B ∈ A.erase x := by
    intro B hB
    simp only [f, dif_pos hB]
    exact (hwitness B hB).choose_spec.1
  have hf_inB : ∀ B ∈ H, f B ∈ B := by
    intro B hB
    simp only [f, dif_pos hB]
    exact (hwitness B hB).choose_spec.2
  have hf_inj : Set.InjOn f (H : Set (Finset (Fin n))) := by
    intro B₁ hB₁ B₂ hB₂ hEq
    by_contra hne
    have hB₁y : B₁ ∈ Star K T y := (zz0.mp hB₁).1
    have hB₂y : B₂ ∈ Star K T y := (zz0.mp hB₂).1
    have hB₁K : B₁ ∈ K := zz1 (zz0.mp hB₁y).1
    have hB₂K : B₂ ∈ K := zz1 (zz0.mp hB₂y).1
    have hyB₁ : y ∈ B₁ := (zz0.mp hB₁y).2
    have hyB₂ : y ∈ B₂ := (zz0.mp hB₂y).2
    have hq_notT : f B₁ ∉ T := (zz16.mp (hsubA (hf_mem B₁ hB₁))).2
    have hqy : f B₁ ≠ y := fun h => hq_notT (h ▸ hyT)
    have hqB₂ : f B₁ ∈ B₂ := hEq ▸ hf_inB B₂ hB₂
    have hsub : ({y, f B₁} : Finset (Fin n)) ⊆ B₁ ∩ B₂ := by
      intro z hz
      simp only [zz9, zz6] at hz
      rcases hz with rfl | rfl
      · exact zz3.mpr ⟨hyB₁, hyB₂⟩
      · exact zz3.mpr ⟨hf_inB B₁ hB₁, hqB₂⟩
    have h2 : 2 ≤ (B₁ ∩ B₂).card := by
      have hpair : ({y, f B₁} : Finset (Fin n)).card = 2 := zz13 hqy.symm
      exact hpair ▸ zz5 hsub
    have := hlin B₁ hB₁K B₂ hB₂K hne
    omega
  calc H.card
      = (H.image f).card := (Finset.card_image_of_injOn hf_inj).symm
    _ ≤ (A.erase x).card := zz5 (Finset.image_subset_iff.mpr hf_mem)
    _ = A.card - 1 := zz7 hxA

lemma greedy_three_star_bound {n r : ℕ} {K : Finset (Finset (Fin n))} {T : Finset (Fin n)}
    (hr : 2 ≤ r) (hT : T ∈ K) (hTcard : T.card = r)
    (hsize : ∀ A ∈ K, r ≤ A.card)
    (hlin : ∀ X ∈ K, ∀ Y ∈ K, X ≠ Y → (X ∩ Y).card ≤ 1)
    (htri : ¬ ∃ S ⊆ K, S.card = 3 ∧ ∀ A ∈ S, ∀ B ∈ S, A ≠ B → Disjoint A B)
    {x y z : Fin n} (hxT : x ∈ T) (hyT : y ∈ T) (hzT : z ∈ T)
    (hxy : x ≠ y) (hxz : x ≠ z) (hyz : y ≠ z)
    (hxne : (Star K T x).Nonempty) :
    ∃ a : ℕ, r - 1 ≤ a ∧ (Star K T x).card * a ≤ n - r ∧
      (a < (Star K T y).card →
        ((Star K T y).card - a) * ((Star K T z).card - a) + a * (r - 1) ≤ n - r) := by
  obtain ⟨A, hA, hAmin⟩ := Finset.exists_min_image (Star K T x) Finset.card hxne
  let a := A.card - 1
  have hAK : A ∈ K := zz1 (zz0.mp hA).1
  have ha_ge : r - 1 ≤ a := by have := hsize A hAK; omega
  have ha_bud : (Star K T x).card * a ≤ n - r := by
    calc (Star K T x).card * a
        = ∑ _E ∈ Star K T x, a := by simp
      _ ≤ ∑ E ∈ Star K T x, (E.card - 1) := by
          refine zz8 fun E hE => ?_
          have := hAmin E hE; omega
      _ ≤ n - r := star_sum_budget hT hTcard hlin hxT
  refine ⟨a, ha_ge, ha_bud, ?_⟩
  intro hay
  let H₂ := (Star K T y).filter (fun B => (A ∩ B).Nonempty)
  let F₂ := (Star K T y).filter (fun B => ¬ (A ∩ B).Nonempty)
  have hpart₂ : H₂.card + F₂.card = (Star K T y).card :=
    Finset.card_filter_add_card_filter_not _
  have hH₂_le : H₂.card ≤ a := star_hit_le_card_sub_one hT hlin hxT hyT hxy hA
  have hF₂_ne : F₂.Nonempty := Finset.card_pos.mp (by omega)
  obtain ⟨B, hB, hBmin⟩ := Finset.exists_min_image F₂ Finset.card hF₂_ne
  have hBy : B ∈ Star K T y := (zz0.mp hB).1
  have hBK : B ∈ K := zz1 (zz0.mp hBy).1
  have hAB_disj : Disjoint A B :=
    Finset.disjoint_iff_inter_eq_empty.mpr
      (Finset.not_nonempty_iff_eq_empty.mp (zz0.mp hB).2)
  let b := B.card - 1
  have hb_ge : r - 1 ≤ b := by have := hsize B hBK; omega
  have hbud_y : F₂.card * b + H₂.card * (r - 1) ≤ n - r := by
    have hdisjHF : Disjoint H₂ F₂ := Finset.disjoint_filter.mpr fun _ _ h1 h2 => h2 h1
    have hunionHF : H₂ ∪ F₂ = Star K T y := by
      ext E
      simp only [H₂, F₂, Finset.mem_union, zz0]
      tauto
    have hsumF : F₂.card * b ≤ ∑ E ∈ F₂, (E.card - 1) := by
      calc F₂.card * b = ∑ _E ∈ F₂, b := by simp
        _ ≤ ∑ E ∈ F₂, (E.card - 1) := zz8 fun E hE => by
            have := hBmin E hE; omega
    have hsumH : H₂.card * (r - 1) ≤ ∑ E ∈ H₂, (E.card - 1) := by
      calc H₂.card * (r - 1) = ∑ _E ∈ H₂, (r - 1) := by simp
        _ ≤ ∑ E ∈ H₂, (E.card - 1) := zz8 fun E hE => by
            have hEK : E ∈ K := zz1 (zz0.mp (zz0.mp hE).1).1
            have := hsize E hEK; omega
    have htot := star_sum_budget hT hTcard hlin hyT
    rw [← hunionHF, Finset.sum_union hdisjHF] at htot
    omega
  have hbud_ab : ((Star K T y).card - a) * b + a * (r - 1) ≤ n - r := by
    have hsplit : F₂.card = ((Star K T y).card - a) + (a - H₂.card) := by omega
    have hmono : (a - H₂.card) * (r - 1) ≤ (a - H₂.card) * b :=
      zz24 (a - H₂.card) hb_ge
    have hmul : F₂.card * b = ((Star K T y).card - a) * b + (a - H₂.card) * b := by
      rw [hsplit, Nat.add_mul]
    have ha_split : a * (r - 1) = (a - H₂.card) * (r - 1) + H₂.card * (r - 1) := by
      rw [← Nat.add_mul, Nat.sub_add_cancel hH₂_le]
    omega
  have hz_le : (Star K T z).card ≤ a + b := by
    by_contra hbig_z
    push Not at hbig_z
    let H₃A := (Star K T z).filter (fun C => (A ∩ C).Nonempty)
    let H₃B := (Star K T z).filter (fun C => (B ∩ C).Nonempty)
    have hH₃A : H₃A.card ≤ a := star_hit_le_card_sub_one hT hlin hxT hzT hxz hA
    have hH₃B : H₃B.card ≤ b := star_hit_le_card_sub_one hT hlin hyT hzT hyz hBy
    have hU_le : (H₃A ∪ H₃B).card ≤ a + b := (Finset.card_union_le H₃A H₃B).trans (by omega)
    have hsubU : H₃A ∪ H₃B ⊆ Star K T z :=
      Finset.union_subset (Finset.filter_subset _ _) (Finset.filter_subset _ _)
    have hsdiff_pos : 0 < (Star K T z \ (H₃A ∪ H₃B)).card := by
      rw [zz18 hsubU]
      omega
    obtain ⟨C, hC⟩ := Finset.card_pos.mp hsdiff_pos
    obtain ⟨hCz, hCnot⟩ := zz16.mp hC
    have hCK : C ∈ K := zz1 (zz0.mp hCz).1
    have hAC_disj : Disjoint A C := by
      rw [Finset.disjoint_iff_inter_eq_empty]
      by_contra hne
      have hne' : (A ∩ C).Nonempty := Finset.nonempty_iff_ne_empty.mpr hne
      exact hCnot (Finset.mem_union_left _ (zz0.mpr ⟨hCz, hne'⟩))
    have hBC_disj : Disjoint B C := by
      rw [Finset.disjoint_iff_inter_eq_empty]
      by_contra hne
      have hne' : (B ∩ C).Nonempty := Finset.nonempty_iff_ne_empty.mpr hne
      exact hCnot (Finset.mem_union_right _ (zz0.mpr ⟨hCz, hne'⟩))
    have hne_self : ∀ E ∈ K, ¬ Disjoint E E := fun E hE hd => by
      have he : E = ∅ := disjoint_self.mp hd
      have := hsize E hE
      rw [he, Finset.card_empty] at this
      omega
    have hAB_ne : A ≠ B := fun h => hne_self A hAK (h ▸ hAB_disj)
    have hAC_ne : A ≠ C := fun h => hne_self A hAK (h ▸ hAC_disj)
    have hBC_ne : B ≠ C := fun h => hne_self B hBK (h ▸ hBC_disj)
    apply htri
    refine ⟨{A, B, C}, ?_, ?_, ?_⟩
    · intro Z hZ
      simp only [zz9, zz6] at hZ
      rcases hZ with rfl | rfl | rfl <;> assumption
    · rw [Finset.card_insert_of_notMem (by simp [hAB_ne, hAC_ne]), zz13 hBC_ne]
    · intro X hX Y hY hXY
      simp only [zz9, zz6] at hX hY
      rcases hX with rfl | rfl | rfl <;> rcases hY with rfl | rfl | rfl
      · exact (hXY rfl).elim
      · exact hAB_disj
      · exact hAC_disj
      · exact hAB_disj.symm
      · exact (hXY rfl).elim
      · exact hBC_disj
      · exact hAC_disj.symm
      · exact hBC_disj.symm
      · exact (hXY rfl).elim
  have hsub_le : (Star K T z).card - a ≤ b := by omega
  have hmul_le : ((Star K T y).card - a) * ((Star K T z).card - a) ≤ ((Star K T y).card - a) * b :=
    zz24 _ hsub_le
  omega

private lemma arith_r3 (n e₁ e₂ e₃ a₁ a₃ : ℕ)
    (hgap : 11 ≤ n)
    (he₂₁ : e₂ ≤ e₁) (he₃₂ : e₃ ≤ e₂)
    (hsum : n ≤ e₁ + e₂ + e₃)
    (he₁_cap : e₁ * 2 ≤ n - 3) (he₂_cap : e₂ * 2 ≤ n - 3)
    (ha₁_ge : 2 ≤ a₁) (ha₁_bud : e₁ * a₁ ≤ n - 3)
    (hfwd : a₁ < e₂ → (e₂ - a₁) * (e₃ - a₁) + a₁ * 2 ≤ n - 3)
    (ha₃_ge : 2 ≤ a₃) (ha₃_bud : e₃ * a₃ ≤ n - 3)
    (hbwd : a₃ < e₂ → (e₂ - a₃) * (e₁ - a₃) + a₃ * 2 ≤ n - 3) :
    n = 11 ∨ n = 12 ∨ n = 13 ∨ n = 15 := by
  have ha₁_eq : a₁ = 2 := by
    by_contra hne
    have hge : 3 ≤ a₁ := by omega
    have h1 : 3 * e₁ ≤ e₁ * a₁ := by rw [Nat.mul_comm]; exact zz24 e₁ hge
    omega
  subst ha₁_eq
  by_cases h15 : n ≤ 15
  · by_cases h14 : n = 14
    · subst h14
      exfalso
      have he1 : e₁ = 5 := by omega
      have he2 : e₂ = 5 := by omega
      have he3_cases : e₃ = 4 ∨ e₃ = 5 := by omega
      rcases he3_cases with he3 | he3
      · have ha3_le : 4 * a₃ ≤ 11 := by rw [← he3]; exact ha₃_bud
        have ha3 : a₃ = 2 := by omega
        have hb := hbwd (by omega)
        rw [he1, he2, ha3] at hb
        omega
      · have hf := hfwd (by omega)
        rw [he2, he3] at hf
        omega
    · omega
  · exfalso
    have hn16 : 16 ≤ n := by omega
    have he₃_ge3 : 3 ≤ e₃ := by omega
    by_cases he3_3 : e₃ = 3
    · subst he3_3
      have he12 : 2 * e₁ = n - 3 ∧ 2 * e₂ = n - 3 := by omega
      have ha3_le : 3 * a₃ ≤ n - 3 := by omega
      have ha3_lt : a₃ < e₂ := by omega
      have hb := hbwd ha3_lt
      have he1_sub : 3 ≤ e₁ - a₃ := by omega
      have hmul : (e₂ - a₃) * 3 ≤ (e₂ - a₃) * (e₁ - a₃) := zz24 _ he1_sub
      omega
    · by_cases he3_4 : e₃ = 4
      · subst he3_4
        have ha3_le : 4 * a₃ ≤ n - 3 := by omega
        have ha3_lt : a₃ < e₂ := by omega
        have hb := hbwd ha3_lt
        have he1_sub : 3 ≤ e₁ - a₃ := by omega
        have hmul : (e₂ - a₃) * 3 ≤ (e₂ - a₃) * (e₁ - a₃) := zz24 _ he1_sub
        omega
      · by_cases he3_5 : e₃ = 5
        · subst he3_5
          have hf := hfwd (by omega)
          by_cases hn20 : 20 ≤ n
          · omega
          · have ha3_le : 5 * a₃ ≤ n - 3 := by omega
            have ha3_ub : a₃ ≤ 3 := by omega
            have ha3_lt : a₃ < e₂ := by omega
            have hb := hbwd ha3_lt
            have he2_ub : e₂ ≤ 6 := by omega
            interval_cases e₂ <;> interval_cases a₃ <;> omega
        · have he3_6 : 6 ≤ e₃ := by omega
          have hf := hfwd (by omega)
          have hu : (4 : ℤ) ≤ (e₂ : ℤ) - 2 := by omega
          have hv : (4 : ℤ) ≤ (e₃ : ℤ) - 2 := by omega
          have huv : (n : ℤ) - 5 ≤ 2 * (((e₂ : ℤ) - 2) + ((e₃ : ℤ) - 2)) := by omega
          have hfZ : ((e₂ : ℤ) - 2) * ((e₃ : ℤ) - 2) + 4 ≤ (n : ℤ) - 3 := by
            zify [show 2 ≤ e₂ by omega, show 2 ≤ e₃ by omega, show 3 ≤ n by omega] at hf
            linarith
          nlinarith only [hu, hv, huv, hfZ]

private lemma arith_r4_caseA (n r e₁ e₂ e₃ : ℕ)
    (hrZ : (4 : ℤ) ≤ r) (hnZ : 2 * (r : ℤ) ^ 2 - 2 * (r : ℤ) + 2 ≤ (n : ℤ))
    (he₁_capZ : (e₁ : ℤ) * ((r : ℤ) - 1) ≤ (n : ℤ) - r)
    (hsumZ : (n : ℤ) ≤ (e₁ : ℤ) + e₂ + ((r : ℤ) - 2) * e₃)
    (he₃₂Z : (e₃ : ℤ) ≤ e₂)
    (hfZ : ((e₂ : ℤ) - ((r : ℤ) - 1)) * ((e₃ : ℤ) - ((r : ℤ) - 1)) + ((r : ℤ) - 1) ^ 2 ≤ (n : ℤ) - r)
    (hA : 2 * r ≤ e₃) : False := by
  set u : ℤ := (e₂ : ℤ) - ((r : ℤ) - 1)
  set v : ℤ := (e₃ : ℤ) - ((r : ℤ) - 1)
  have hv_ge : (r : ℤ) + 1 ≤ v := by omega
  have hu_nonneg : 0 ≤ u := by omega
  have he₂_low : ((r : ℤ) - 1) ^ 2 * (e₂ : ℤ) ≥ ((r : ℤ) - 2) * (n : ℤ) + (r : ℤ) := by
    have h1 : (n : ℤ) ≤ (e₁ : ℤ) + ((r : ℤ) - 1) * e₂ := by nlinarith only [hsumZ, he₃₂Z, hrZ]
    nlinarith only [h1, he₁_capZ, hrZ]
  have hu_id : ((r : ℤ) - 1) ^ 2 * u =
      ((r : ℤ) - 1) ^ 2 * (e₂ : ℤ) - ((r : ℤ) - 1) ^ 3 := by ring
  have hu_low : ((r : ℤ) - 1) ^ 2 * u ≥
      ((r : ℤ) - 2) * (n : ℤ) + (r : ℤ) - ((r : ℤ) - 1) ^ 3 := by linarith [he₂_low, hu_id]
  have hmul_uv : ((r : ℤ) - 1) ^ 2 * (u * v) ≥
      ((r : ℤ) + 1) * (((r : ℤ) - 2) * (n : ℤ) + (r : ℤ) - ((r : ℤ) - 1) ^ 3) := by
    have hnn : 0 ≤ ((r : ℤ) - 1) ^ 2 * u := by nlinarith only [hu_nonneg, hrZ]
    have h1 : ((r : ℤ) - 1) ^ 2 * u * ((r : ℤ) + 1) ≤ ((r : ℤ) - 1) ^ 2 * u * v := by
      nlinarith only [hnn, hv_ge]
    have h2 : ((r : ℤ) + 1) * (((r : ℤ) - 2) * (n : ℤ) + (r : ℤ) - ((r : ℤ) - 1) ^ 3) ≤
        ((r : ℤ) + 1) * (((r : ℤ) - 1) ^ 2 * u) := by nlinarith only [hu_low, hrZ]
    linarith
  have hprod_scaled : ((r : ℤ) - 1) ^ 2 * (u * v) ≤
      ((r : ℤ) - 1) ^ 2 * ((n : ℤ) - r - ((r : ℤ) - 1) ^ 2) := by
    have hnn : (0 : ℤ) ≤ ((r : ℤ) - 1) ^ 2 := by nlinarith only [hrZ]
    have hp : u * v ≤ (n : ℤ) - r - ((r : ℤ) - 1) ^ 2 := by linarith [hfZ]
    nlinarith only [hnn, hp]
  have hgap : ((r : ℤ) + 1) * (((r : ℤ) - 2) * (n : ℤ) + (r : ℤ) - ((r : ℤ) - 1) ^ 3) -
      ((r : ℤ) - 1) ^ 2 * ((n : ℤ) - r - ((r : ℤ) - 1) ^ 2) =
      ((r : ℤ) - 3) * ((n : ℤ) - (2 * (r : ℤ) ^ 2 - 2 * (r : ℤ) + 2)) +
      ((r : ℤ) - 2) * ((r : ℤ) ^ 2 - (r : ℤ) + 2) := by ring
  have hpos_gap : (0 : ℤ) <
      ((r : ℤ) - 3) * ((n : ℤ) - (2 * (r : ℤ) ^ 2 - 2 * (r : ℤ) + 2)) +
      ((r : ℤ) - 2) * ((r : ℤ) ^ 2 - (r : ℤ) + 2) := by
    have h1 : 0 ≤ ((r : ℤ) - 3) * ((n : ℤ) - (2 * (r : ℤ) ^ 2 - 2 * (r : ℤ) + 2)) := by
      nlinarith only [hrZ, hnZ]
    have h2 : (0 : ℤ) < ((r : ℤ) - 2) * ((r : ℤ) ^ 2 - (r : ℤ) + 2) := by
      have hq : (0 : ℤ) < (r : ℤ) ^ 2 - (r : ℤ) + 2 := by nlinarith only [hrZ]
      nlinarith only [hrZ, hq]
    linarith
  linarith

private lemma arith_r4_caseB (n r e₁ e₂ e₃ : ℕ)
    (hr : 4 ≤ r) (hrn : r ≤ n) (hrZ : (4 : ℤ) ≤ r)
    (he₃₂ : e₃ ≤ e₂)
    (he₁_capZ : (e₁ : ℤ) * ((r : ℤ) - 1) ≤ (n : ℤ) - r)
    (hsumZ : (n : ℤ) ≤ (e₁ : ℤ) + e₂ + ((r : ℤ) - 2) * e₃)
    (hfZ : ((e₂ : ℤ) - ((r : ℤ) - 1)) * ((e₃ : ℤ) - ((r : ℤ) - 1)) + ((r : ℤ) - 1) ^ 2 ≤ (n : ℤ) - r)
    (hbwd_ex : 0 < e₃ → ∃ a₃ : ℕ, r - 1 ≤ a₃ ∧ e₃ * a₃ ≤ n - r ∧
      (a₃ < e₂ → (e₂ - a₃) * (e₁ - a₃) + a₃ * (r - 1) ≤ n - r))
    (hB : e₃ = 2 * r - 1) : False := by
  have he₃_pos : 0 < e₃ := by omega
  have he3Z : (e₃ : ℤ) = 2 * (r : ℤ) - 1 := by omega
  have hre2 : (r : ℤ) * (e₂ : ℤ) ≤ (n : ℤ) - 1 := by
    have h1 : (r : ℤ) * ((e₂ : ℤ) - ((r : ℤ) - 1)) + ((r : ℤ) - 1) ^ 2 ≤ (n : ℤ) - r := by
      have : (e₃ : ℤ) - ((r : ℤ) - 1) = r := by linarith
      rw [this] at hfZ
      linarith
    linarith
  by_cases he2_big : 2 * r ≤ e₂
  · have hn_ge : 2 * (r : ℤ) ^ 2 + 1 ≤ (n : ℤ) := by
      have h2r : 2 * (r : ℤ) ≤ e₂ := by exact_mod_cast he2_big
      nlinarith only [hre2, h2r, hrZ]
    have hstep1 : ((r : ℤ) - 1) * (e₂ : ℤ) ≥
        ((r : ℤ) - 2) * (n : ℤ) + (r : ℤ) - ((r : ℤ) - 1) * ((r : ℤ) - 2) * (2 * (r : ℤ) - 1) := by
      have hs : (n : ℤ) ≤ (e₁ : ℤ) + e₂ + ((r : ℤ) - 2) * (2 * (r : ℤ) - 1) := by rw [← he3Z]; exact hsumZ
      nlinarith only [hs, he₁_capZ, hrZ]
    have hstep2 : ((r : ℤ) - 1) * ((n : ℤ) - 1) ≥
        (r : ℤ) * ((r : ℤ) - 2) * (n : ℤ) + (r : ℤ) ^ 2 -
        (r : ℤ) * ((r : ℤ) - 1) * ((r : ℤ) - 2) * (2 * (r : ℤ) - 1) := by
      have hm1 : (r : ℤ) * (((r : ℤ) - 1) * (e₂ : ℤ)) ≤ ((r : ℤ) - 1) * ((n : ℤ) - 1) := by
        nlinarith only [hre2, hrZ]
      have hm2 : (r : ℤ) * (((r : ℤ) - 2) * (n : ℤ) + (r : ℤ) -
          ((r : ℤ) - 1) * ((r : ℤ) - 2) * (2 * (r : ℤ) - 1)) ≤
          (r : ℤ) * (((r : ℤ) - 1) * (e₂ : ℤ)) := by
        nlinarith only [hstep1, hrZ]
      linarith
    have hdiff_id : ((r : ℤ) ^ 2 - 3 * (r : ℤ) + 1) * (2 * (r : ℤ) ^ 2 + 1) -
        ((r : ℤ) * ((r : ℤ) - 1) * ((r : ℤ) - 2) * (2 * (r : ℤ) - 1) - (r : ℤ) ^ 2 + (r : ℤ) - 1) =
        (r : ℤ) ^ 3 - 3 * (r : ℤ) ^ 2 - 2 * (r : ℤ) + 2 := by ring
    have hdiff_pos : (0 : ℤ) < (r : ℤ) ^ 3 - 3 * (r : ℤ) ^ 2 - 2 * (r : ℤ) + 2 := by
      have hq : (4 : ℤ) ≤ (r : ℤ) * ((r : ℤ) - 3) := by nlinarith only [hrZ]
      have hq2 : (r : ℤ) ^ 3 - 3 * (r : ℤ) ^ 2 - 2 * (r : ℤ) + 2 =
          (r : ℤ) * ((r : ℤ) * ((r : ℤ) - 3) - 2) + 2 := by ring
      nlinarith only [hq, hq2, hrZ]
    have hcoef : (0 : ℤ) < (r : ℤ) ^ 2 - 3 * (r : ℤ) + 1 := by nlinarith only [hrZ]
    have hstep3 : ((r : ℤ) ^ 2 - 3 * (r : ℤ) + 1) * (n : ℤ) ≤
        (r : ℤ) * ((r : ℤ) - 1) * ((r : ℤ) - 2) * (2 * (r : ℤ) - 1) - (r : ℤ) ^ 2 + (r : ℤ) - 1 := by
      linarith [hstep2]
    have hstep4 : ((r : ℤ) ^ 2 - 3 * (r : ℤ) + 1) * (2 * (r : ℤ) ^ 2 + 1) ≤
        ((r : ℤ) ^ 2 - 3 * (r : ℤ) + 1) * (n : ℤ) := by nlinarith only [hcoef, hn_ge]
    linarith
  · have he2_eq : e₂ = 2 * r - 1 := by omega
    have he2Z : (e₂ : ℤ) = 2 * (r : ℤ) - 1 := by omega
    have hn_eq : (n : ℤ) = 2 * (r : ℤ) ^ 2 - (r : ℤ) + 1 := by
      have hlo : 2 * (r : ℤ) ^ 2 - (r : ℤ) + 1 ≤ (n : ℤ) := by
        rw [he2Z] at hre2; linarith
      have hs : (n : ℤ) ≤ (e₁ : ℤ) + ((r : ℤ) - 1) * (2 * (r : ℤ) - 1) := by
        rw [he2Z, he3Z] at hsumZ; linarith
      have hhi : ((r : ℤ) - 2) * (n : ℤ) ≤
          ((r : ℤ) - 2) * (2 * (r : ℤ) ^ 2 - (r : ℤ) + 1) + 1 := by
        have hm : ((r : ℤ) - 1) * (n : ℤ) ≤
            ((n : ℤ) - r) + ((r : ℤ) - 1) ^ 2 * (2 * (r : ℤ) - 1) := by
          nlinarith only [hs, he₁_capZ, hrZ]
        linarith
      by_contra hne
      have hgt : 2 * (r : ℤ) ^ 2 - (r : ℤ) + 2 ≤ (n : ℤ) := by omega
      nlinarith only [hhi, hgt, hrZ]
    have he1_eq : (e₁ : ℤ) = 2 * (r : ℤ) := by
      have hlo : 2 * (r : ℤ) ≤ (e₁ : ℤ) := by rw [he2Z, he3Z, hn_eq] at hsumZ; linarith
      have hhi : (e₁ : ℤ) * ((r : ℤ) - 1) ≤ 2 * (r : ℤ) ^ 2 - 2 * (r : ℤ) + 1 := by
        rw [hn_eq] at he₁_capZ; linarith
      by_contra hne
      have hgt : 2 * (r : ℤ) + 1 ≤ (e₁ : ℤ) := by omega
      nlinarith only [hhi, hgt, hrZ]
    obtain ⟨a₃, ha₃_ge, ha₃_bud, hbwd⟩ := hbwd_ex he₃_pos
    have ha₃_eq : a₃ = r - 1 := by
      by_contra hne
      have hge : (r : ℤ) ≤ a₃ := by omega
      have hbudZ : (2 * (r : ℤ) - 1) * (a₃ : ℤ) ≤ (n : ℤ) - r := by
        have h := ha₃_bud; zify [hrn] at h; rw [he3Z] at h; exact h
      nlinarith only [hbudZ, hge, hn_eq, hrZ]
    subst ha₃_eq
    have hb := hbwd (by omega)
    have hbZ : ((e₂ : ℤ) - ((r : ℤ) - 1)) * ((e₁ : ℤ) - ((r : ℤ) - 1)) +
        ((r : ℤ) - 1) ^ 2 ≤ (n : ℤ) - r := by
      zify [show r - 1 ≤ e₂ by omega, show r - 1 ≤ e₁ by omega, show 1 ≤ r by omega, hrn] at hb
      have hsq : ((r : ℤ) - 1) * ((r : ℤ) - 1) = ((r : ℤ) - 1) ^ 2 := by ring
      linarith [hb, hsq]
    rw [he1_eq, he2Z, hn_eq] at hbZ
    nlinarith only [hbZ, hrZ]

private lemma arith_r4_caseC (n r e₁ e₂ e₃ : ℕ)
    (hr : 4 ≤ r) (hrn : r ≤ n) (hrZ : (4 : ℤ) ≤ r)
    (hnZ : 2 * (r : ℤ) ^ 2 - 2 * (r : ℤ) + 2 ≤ (n : ℤ))
    (he₂₁ : e₂ ≤ e₁) (_he₃₂ : e₃ ≤ e₂)
    (he₁_cap : e₁ * (r - 1) ≤ n - r) (he₂_cap : e₂ * (r - 1) ≤ n - r)
    (hsum : n ≤ e₁ + e₂ + (r - 2) * e₃)
    (he₁_capZ : (e₁ : ℤ) * ((r : ℤ) - 1) ≤ (n : ℤ) - r)
    (he₂_capZ : (e₂ : ℤ) * ((r : ℤ) - 1) ≤ (n : ℤ) - r)
    (hsumZ : (n : ℤ) ≤ (e₁ : ℤ) + e₂ + ((r : ℤ) - 2) * e₃)
    (hbwd_ex : 0 < e₃ → ∃ a₃ : ℕ, r - 1 ≤ a₃ ∧ e₃ * a₃ ≤ n - r ∧
      (a₃ < e₂ → (e₂ - a₃) * (e₁ - a₃) + a₃ * (r - 1) ≤ n - r))
    (hC : e₃ = 2 * r - 2) : False := by
  have he₃_pos : 0 < e₃ := by omega
  have he3Z : (e₃ : ℤ) = 2 * (r : ℤ) - 2 := by omega
  have hbound_n : ((r : ℤ) - 3) * ((n : ℤ) - (2 * (r : ℤ) ^ 2 - 2 * (r : ℤ) + 2)) ≤ 2 := by
    have h1 : ((r : ℤ) - 3) * (n : ℤ) + 2 * (r : ℤ) ≤
        ((r : ℤ) - 1) * ((r : ℤ) - 2) * (2 * (r : ℤ) - 2) := by
      rw [he3Z] at hsumZ
      nlinarith only [hsumZ, he₁_capZ, he₂_capZ, hrZ]
    linarith
  by_cases hbase : (n : ℤ) = 2 * (r : ℤ) ^ 2 - 2 * (r : ℤ) + 2
  · have he1_le : (e₁ : ℤ) ≤ 2 * (r : ℤ) - 1 := by
      by_contra hgt
      have hge : 2 * (r : ℤ) ≤ e₁ := by omega
      rw [hbase] at he₁_capZ
      nlinarith only [he₁_capZ, hge, hrZ]
    have he2_le : (e₂ : ℤ) ≤ 2 * (r : ℤ) - 1 := by omega
    have he1_eq : (e₁ : ℤ) = 2 * (r : ℤ) - 1 := by rw [he3Z, hbase] at hsumZ; linarith
    have he2_eq : (e₂ : ℤ) = 2 * (r : ℤ) - 1 := by rw [he3Z, hbase] at hsumZ; linarith
    obtain ⟨a₃, ha₃_ge, ha₃_bud, hbwd⟩ := hbwd_ex he₃_pos
    have ha₃_eq : a₃ = r - 1 := by
      by_contra hne
      have hge : (r : ℤ) ≤ a₃ := by omega
      have hbudZ : (2 * (r : ℤ) - 2) * (a₃ : ℤ) ≤ (n : ℤ) - r := by
        have h := ha₃_bud; zify [hrn] at h; rw [he3Z] at h; exact h
      nlinarith only [hbudZ, hge, hbase, hrZ]
    subst ha₃_eq
    have hb := hbwd (by omega)
    have hbZ : ((e₂ : ℤ) - ((r : ℤ) - 1)) * ((e₁ : ℤ) - ((r : ℤ) - 1)) +
        ((r : ℤ) - 1) ^ 2 ≤ (n : ℤ) - r := by
      zify [show r - 1 ≤ e₂ by omega, show r - 1 ≤ e₁ by omega, show 1 ≤ r by omega, hrn] at hb
      have hsq : ((r : ℤ) - 1) * ((r : ℤ) - 1) = ((r : ℤ) - 1) ^ 2 := by ring
      linarith [hb, hsq]
    rw [he1_eq, he2_eq, hbase] at hbZ
    nlinarith only [hbZ, hrZ]
  · have hngt : 2 * (r : ℤ) ^ 2 - 2 * (r : ℤ) + 3 ≤ (n : ℤ) := by omega
    have hr_le5 : r ≤ 5 := by
      by_contra h6
      have h6Z : (6 : ℤ) ≤ r := by omega
      nlinarith only [hbound_n, hngt, h6Z]
    interval_cases r
    · have hn28 : n = 27 ∨ n = 28 := by omega
      rcases hn28 with rfl | rfl
      · omega
      · have he1_eq : e₁ = 8 := by omega
        have he2_eq : e₂ = 8 := by omega
        obtain ⟨a₃, ha₃_ge, ha₃_bud, hbwd⟩ := hbwd_ex he₃_pos
        have ha3_le : a₃ ≤ 4 := by
          have he3_6 : e₃ = 6 := by omega
          have h6 : 6 * a₃ ≤ 24 := by rw [← he3_6]; exact ha₃_bud
          omega
        have hb := hbwd (by omega)
        rw [he1_eq, he2_eq] at hb
        interval_cases a₃ <;> omega
    · have hn43 : n = 43 := by omega
      subst hn43
      omega

private lemma arith_r4 (n r e₁ e₂ e₃ a₁ : ℕ)
    (hr : 4 ≤ r) (hrn : r ≤ n) (hn_big : 2 * r * r - 2 * r + 2 ≤ n)
    (he₂₁ : e₂ ≤ e₁) (he₃₂ : e₃ ≤ e₂)
    (hsum : n ≤ e₁ + e₂ + (r - 2) * e₃)
    (he₁_cap : e₁ * (r - 1) ≤ n - r) (he₂_cap : e₂ * (r - 1) ≤ n - r)
    (ha₁_ge : r - 1 ≤ a₁) (ha₁_bud : e₁ * a₁ ≤ n - r)
    (hfwd : a₁ < e₂ → (e₂ - a₁) * (e₃ - a₁) + a₁ * (r - 1) ≤ n - r)
    (hbwd_ex : 0 < e₃ → ∃ a₃ : ℕ, r - 1 ≤ a₃ ∧ e₃ * a₃ ≤ n - r ∧
      (a₃ < e₂ → (e₂ - a₃) * (e₁ - a₃) + a₃ * (r - 1) ≤ n - r)) : False := by
  have hre₁ : n ≤ r * e₁ := by
    have h1 : (r - 2) * e₃ ≤ (r - 2) * e₁ := zz24 (r - 2) (he₃₂.trans he₂₁)
    have h2 : e₁ + e₁ + (r - 2) * e₁ = r * e₁ := by
      have : 2 + (r - 2) = r := by omega
      calc e₁ + e₁ + (r - 2) * e₁ = (2 + (r - 2)) * e₁ := by ring
        _ = r * e₁ := by rw [this]
    omega
  have ha₁_eq : a₁ = r - 1 := by
    by_contra hne
    have hge : r ≤ a₁ := by omega
    have : r * e₁ ≤ e₁ * a₁ := by rw [Nat.mul_comm]; exact zz24 e₁ hge
    omega
  subst ha₁_eq
  have h2rr_ge : 2 * r ≤ 2 * r * r := by nlinarith only [hr]
  have hrZ : (4 : ℤ) ≤ r := by exact_mod_cast hr
  have hnZ : 2 * (r : ℤ) ^ 2 - 2 * (r : ℤ) + 2 ≤ (n : ℤ) := by
    have h := hn_big
    zify [h2rr_ge] at h
    nlinarith only [h]
  have he₁_capZ : (e₁ : ℤ) * ((r : ℤ) - 1) ≤ (n : ℤ) - r := by
    have h := he₁_cap; zify [show 1 ≤ r by omega, hrn] at h; exact h
  have he₂_capZ : (e₂ : ℤ) * ((r : ℤ) - 1) ≤ (n : ℤ) - r := by
    have h := he₂_cap; zify [show 1 ≤ r by omega, hrn] at h; exact h
  have hsumZ : (n : ℤ) ≤ (e₁ : ℤ) + e₂ + ((r : ℤ) - 2) * e₃ := by
    have h := hsum; zify [show 2 ≤ r by omega] at h; exact h
  have he₃₂Z : (e₃ : ℤ) ≤ e₂ := by exact_mod_cast he₃₂
  have he₃_low : 2 * r - 2 ≤ e₃ := by
    have hstep : ((r : ℤ) - 1) * ((r : ℤ) - 2) * (e₃ : ℤ) ≥
        ((r : ℤ) - 3) * (n : ℤ) + 2 * (r : ℤ) := by
      nlinarith only [hsumZ, he₁_capZ, he₂_capZ, hrZ]
    have hbase : ((r : ℤ) - 3) * (n : ℤ) + 2 * (r : ℤ) ≥
        ((r : ℤ) - 1) * ((r : ℤ) - 2) * (2 * (r : ℤ) - 2) - 2 := by
      nlinarith only [hnZ, hrZ]
    have hden : (6 : ℤ) ≤ ((r : ℤ) - 1) * ((r : ℤ) - 2) := by nlinarith only [hrZ]
    by_contra hlt
    have hle : (e₃ : ℤ) ≤ 2 * (r : ℤ) - 3 := by omega
    nlinarith only [hstep, hbase, hden, hle]
  have hf := hfwd (by omega)
  have hfZ : ((e₂ : ℤ) - ((r : ℤ) - 1)) * ((e₃ : ℤ) - ((r : ℤ) - 1)) +
      ((r : ℤ) - 1) ^ 2 ≤ (n : ℤ) - r := by
    zify [show r - 1 ≤ e₂ by omega, show r - 1 ≤ e₃ by omega, show 1 ≤ r by omega, hrn] at hf
    have hsq : ((r : ℤ) - 1) * ((r : ℤ) - 1) = ((r : ℤ) - 1) ^ 2 := by ring
    linarith [hf, hsq]
  by_cases hA : 2 * r ≤ e₃
  · exact arith_r4_caseA n r e₁ e₂ e₃ hrZ hnZ he₁_capZ hsumZ he₃₂Z hfZ hA
  · by_cases hB : e₃ = 2 * r - 1
    · exact arith_r4_caseB n r e₁ e₂ e₃ hr hrn hrZ he₃₂ he₁_capZ hsumZ hfZ hbwd_ex hB
    · exact arith_r4_caseC n r e₁ e₂ e₃ hr hrn hrZ hnZ he₂₁ he₃₂ he₁_cap he₂_cap hsum
        he₁_capZ he₂_capZ hsumZ hbwd_ex (by omega)

theorem critical_no_tri_upper_bound {n r : ℕ} (K : Finset (Finset (Fin n)))
    (hr : 3 ≤ r) (hgap : r * r + r - 1 ≤ n)
    (hwit : ∃ T ∈ K, T.card = r)
    (hsize : ∀ A ∈ K, r ≤ A.card)
    (hlin : ∀ A ∈ K, ∀ B ∈ K, A ≠ B → (A ∩ B).card ≤ 1)
    (hdeg : ∀ T ∈ K, n ≤ ((K.erase T).filter fun A => (T ∩ A).Nonempty).card)
    (htri : ¬ ∃ S ⊆ K, S.card = 3 ∧ ∀ A ∈ S, ∀ B ∈ S, A ≠ B → Disjoint A B) :
    (r = 3 ∧ (n = 11 ∨ n = 12 ∨ n = 13 ∨ n = 15)) ∨ (4 ≤ r ∧ n ≤ 2 * r * r - 2 * r + 1) := by
  obtain ⟨T, hT, hTcard⟩ := hwit
  have hr_le_n : r ≤ n := by
    calc r = T.card := hTcard.symm
      _ ≤ (zz14 : Finset (Fin n)).card := Finset.card_le_univ T
      _ = n := by simp
  let Hit := (K.erase T).filter (fun A => (T ∩ A).Nonempty)
  have hHit_ge : n ≤ Hit.card := hdeg T hT
  have hHit_sub : Hit ⊆ T.biUnion (Star K T) := by
    intro A hA
    obtain ⟨hAe, p, hp⟩ := zz0.mp hA
    obtain ⟨hpT, hpA⟩ := zz3.mp hp
    exact Finset.mem_biUnion.mpr ⟨p, hpT, zz0.mpr ⟨hAe, hpA⟩⟩
  have hsum_ge : n ≤ ∑ p ∈ T, (Star K T p).card :=
    hHit_ge.trans ((zz5 hHit_sub).trans Finset.card_biUnion_le)
  have hTne : T.Nonempty := Finset.card_pos.mp (by omega)
  obtain ⟨p₁, hp₁T, hp₁max⟩ := zz22 T (fun p => (Star K T p).card) hTne
  have hT₁_card : (T.erase p₁).card = r - 1 := by rw [zz7 hp₁T, hTcard]
  have hT₁ne : (T.erase p₁).Nonempty := Finset.card_pos.mp (by omega)
  obtain ⟨p₂, hp₂T₁, hp₂max⟩ := zz22 (T.erase p₁) (fun p => (Star K T p).card) hT₁ne
  obtain ⟨hp₂₁, hp₂T⟩ := zz4.mp hp₂T₁
  have hT₂_card : ((T.erase p₁).erase p₂).card = r - 2 := by
    rw [zz7 hp₂T₁, hT₁_card]; omega
  have hT₂ne : ((T.erase p₁).erase p₂).Nonempty := Finset.card_pos.mp (by omega)
  obtain ⟨p₃, hp₃T₂, hp₃max⟩ :=
    zz22 ((T.erase p₁).erase p₂) (fun p => (Star K T p).card) hT₂ne
  obtain ⟨hp₃₂, hp₃T₁⟩ := zz4.mp hp₃T₂
  obtain ⟨hp₃₁, hp₃T⟩ := zz4.mp hp₃T₁
  have he₂₁ : (Star K T p₂).card ≤ (Star K T p₁).card := hp₁max p₂ hp₂T
  have he₃₂ : (Star K T p₃).card ≤ (Star K T p₂).card := hp₂max p₃ hp₃T₁
  have hsum_top3 : n ≤ (Star K T p₁).card + (Star K T p₂).card + (r - 2) * (Star K T p₃).card := by
    have hs₁ : ∑ p ∈ T, (Star K T p).card =
        (Star K T p₁).card + ∑ p ∈ T.erase p₁, (Star K T p).card :=
      (zz15 T (fun p => (Star K T p).card) hp₁T).symm
    have hs₂ : ∑ p ∈ T.erase p₁, (Star K T p).card =
        (Star K T p₂).card + ∑ p ∈ (T.erase p₁).erase p₂, (Star K T p).card :=
      (zz15 (T.erase p₁) (fun p => (Star K T p).card) hp₂T₁).symm
    have hs₃ : ∑ p ∈ (T.erase p₁).erase p₂, (Star K T p).card ≤ (r - 2) * (Star K T p₃).card := by
      calc ∑ p ∈ (T.erase p₁).erase p₂, (Star K T p).card
          ≤ ∑ _p ∈ (T.erase p₁).erase p₂, (Star K T p₃).card :=
            zz8 fun p hp => hp₃max p hp
        _ = (r - 2) * (Star K T p₃).card := by simp [hT₂_card]
    omega
  have he₁_cap : (Star K T p₁).card * (r - 1) ≤ n - r := star_card_mul_le hT hTcard hsize hlin hp₁T
  have he₂_cap : (Star K T p₂).card * (r - 1) ≤ n - r := star_card_mul_le hT hTcard hsize hlin hp₂T
  have he₁_pos : (Star K T p₁).Nonempty := by
    apply Finset.card_pos.mp
    by_contra h0
    have hz1 : (Star K T p₁).card = 0 := by omega
    have hz2 : (Star K T p₂).card = 0 := by omega
    have hz3 : (Star K T p₃).card = 0 := by omega
    rw [hz1, hz2, hz3] at hsum_top3
    simp at hsum_top3
    omega
  obtain ⟨a₁, ha₁_ge, ha₁_bud, hfwd⟩ :=
    greedy_three_star_bound (by omega : 2 ≤ r) hT hTcard hsize hlin htri
      hp₁T hp₂T hp₃T hp₂₁.symm hp₃₁.symm hp₃₂.symm he₁_pos
  have hbwd_ex : 0 < (Star K T p₃).card →
      ∃ a₃ : ℕ, r - 1 ≤ a₃ ∧ (Star K T p₃).card * a₃ ≤ n - r ∧
        (a₃ < (Star K T p₂).card →
          ((Star K T p₂).card - a₃) * ((Star K T p₁).card - a₃) + a₃ * (r - 1) ≤ n - r) :=
    fun hpos => greedy_three_star_bound (by omega : 2 ≤ r) hT hTcard hsize hlin htri
      hp₃T hp₂T hp₁T hp₃₂ hp₃₁ hp₂₁ (Finset.card_pos.mp hpos)
  by_cases hr3 : r = 3
  · left
    subst hr3
    have hgap11 : 11 ≤ n := by omega
    have he₃_pos : 0 < (Star K T p₃).card := by omega
    obtain ⟨a₃, ha₃_ge, ha₃_bud, hbwd⟩ := hbwd_ex he₃_pos
    exact ⟨rfl, arith_r3 n (Star K T p₁).card (Star K T p₂).card (Star K T p₃).card a₁ a₃
      hgap11 he₂₁ he₃₂ (by simpa using hsum_top3) he₁_cap he₂_cap
      ha₁_ge ha₁_bud hfwd ha₃_ge ha₃_bud hbwd⟩
  · right
    refine ⟨by omega, ?_⟩
    by_contra hbig
    push Not at hbig
    exact arith_r4 n r (Star K T p₁).card (Star K T p₂).card (Star K T p₃).card a₁
      (by omega) hr_le_n (by omega) he₂₁ he₃₂ hsum_top3 he₁_cap he₂_cap
      ha₁_ge ha₁_bud hfwd hbwd_ex

end E19ThreeStarCutoff

namespace E19Part3

open Finset
open scoped Classical

private lemma pairwise_inter_degree_le {n : ℕ} (M : Finset (Finset (Fin n)))
    (W : Finset (Fin n)) (hW : W.card = 12)
    (hsubW : ∀ A ∈ M, A ⊆ W)
    (hsize : ∀ A ∈ M, 3 ≤ A.card)
    (hlin : ∀ A ∈ M, ∀ B ∈ M, A ≠ B → (A ∩ B).card ≤ 1)
    (x : Fin n) (hxW : x ∈ W) :
    (M.filter (fun A => x ∈ A)).card ≤ 5 := by
  let Sx := M.filter (fun A => x ∈ A)
  have hpw : (Sx : Set (Finset (Fin n))).PairwiseDisjoint (fun A => A.erase x) := by
    intro A hA B hB hAB
    obtain ⟨hAM, hxA⟩ := zz0.mp hA
    obtain ⟨hBM, hxB⟩ := zz0.mp hB
    change Disjoint (A.erase x) (B.erase x)
    rw [zz17]
    intro y hyA hyB
    obtain ⟨hyx, hyA'⟩ := zz4.mp hyA
    obtain ⟨_, hyB'⟩ := zz4.mp hyB
    have h2 : ({x, y} : Finset (Fin n)) ⊆ A ∩ B := by
      intro z hz
      simp only [zz9, zz6] at hz
      rcases hz with rfl | rfl
      · exact zz3.mpr ⟨hxA, hxB⟩
      · exact zz3.mpr ⟨hyA', hyB'⟩
    have hc := zz5 h2
    rw [zz13 (Ne.symm hyx)] at hc
    have := hlin A hAM B hBM hAB
    omega
  have hsub : Sx.biUnion (fun A => A.erase x) ⊆ W.erase x := by
    intro y hy
    obtain ⟨A, hA, hyA⟩ := Finset.mem_biUnion.mp hy
    obtain ⟨hyx, hyA'⟩ := zz4.mp hyA
    exact zz4.mpr ⟨hyx, hsubW A (zz0.mp hA).1 hyA'⟩
  have hbud : 2 * Sx.card ≤ 11 := by
    calc 2 * Sx.card = ∑ _A ∈ Sx, 2 := by simp [mul_comm]
      _ ≤ ∑ A ∈ Sx, (A.erase x).card := by
          refine zz8 fun A hA => ?_
          obtain ⟨hAM, hxA⟩ := zz0.mp hA
          rw [zz7 hxA]
          have := hsize A hAM
          omega
      _ = (Sx.biUnion (fun A => A.erase x)).card := (zz21 hpw).symm
      _ ≤ (W.erase x).card := zz5 hsub
      _ = 11 := by rw [zz7 hxW, hW]
  dsimp [Sx] at hbud
  omega

lemma ordered_pairs_le {n : ℕ} (M : Finset (Finset (Fin n)))
    (W : Finset (Fin n)) (hsubW : ∀ A ∈ M, A ⊆ W)
    (hlin : ∀ A ∈ M, ∀ B ∈ M, A ≠ B → (A ∩ B).card ≤ 1) :
    ∑ A ∈ M, A.card * (A.card - 1) ≤ W.card * (W.card - 1) := by
  let offDiagW : Finset (Fin n × Fin n) := (W ×ˢ W).filter (fun p => p.1 ≠ p.2)
  let pairsOf (A : Finset (Fin n)) : Finset (Fin n × Fin n) :=
    (A ×ˢ A).filter (fun p => p.1 ≠ p.2)
  have hcard_off : ∀ S : Finset (Fin n), ((S ×ˢ S).filter (fun p => p.1 ≠ p.2)).card =
      S.card * (S.card - 1) := by
    intro S
    have hdiag : ((S ×ˢ S).filter (fun p => p.1 = p.2)).card = S.card := by
      refine Finset.card_bij (fun p _ => p.1) ?_ ?_ ?_
      · intro p hp
        exact (Finset.mem_product.mp (zz0.mp hp).1).1
      · intro p₁ hp₁ p₂ hp₂ hEq
        have he1 : p₁.1 = p₁.2 := (zz0.mp hp₁).2
        have he2 : p₂.1 = p₂.2 := (zz0.mp hp₂).2
        exact Prod.ext hEq (by rw [← he1, ← he2, hEq])
      · intro x hx
        refine ⟨(x, x), zz0.mpr ⟨Finset.mem_product.mpr ⟨hx, hx⟩, rfl⟩, rfl⟩
    have hsplit := Finset.card_filter_add_card_filter_not (s := S ×ˢ S) (p := fun p : Fin n × Fin n => p.1 = p.2)
    have hprod : (S ×ˢ S).card = S.card * S.card := Finset.card_product S S
    have hsub1 : S.card * S.card = S.card * (S.card - 1) + S.card := by
      cases hc : S.card with
      | zero => simp
      | succ k => simp [Nat.mul_succ, Nat.add_comm]
    have heq_f : (S ×ˢ S).filter (fun p : Fin n × Fin n => ¬ p.1 = p.2) =
        (S ×ˢ S).filter (fun p : Fin n × Fin n => p.1 ≠ p.2) := rfl
    rw [heq_f, hdiag, hprod] at hsplit
    omega
  have hpw : (M : Set (Finset (Fin n))).PairwiseDisjoint pairsOf := by
    intro A hA B hB hAB
    change Disjoint (pairsOf A) (pairsOf B)
    rw [zz17]
    intro p hpA hpB
    obtain ⟨hpAA, hne⟩ := zz0.mp hpA
    obtain ⟨hpBB, _⟩ := zz0.mp hpB
    obtain ⟨hp1A, hp2A⟩ := Finset.mem_product.mp hpAA
    obtain ⟨hp1B, hp2B⟩ := Finset.mem_product.mp hpBB
    have h2 : ({p.1, p.2} : Finset (Fin n)) ⊆ A ∩ B := by
      intro z hz
      simp only [zz9, zz6] at hz
      rcases hz with rfl | rfl
      · exact zz3.mpr ⟨hp1A, hp1B⟩
      · exact zz3.mpr ⟨hp2A, hp2B⟩
    have hc := zz5 h2
    rw [zz13 hne] at hc
    have := hlin A hA B hB hAB
    omega
  have hsub : M.biUnion pairsOf ⊆ offDiagW := by
    intro p hp
    obtain ⟨A, hA, hpA⟩ := Finset.mem_biUnion.mp hp
    obtain ⟨hpAA, hne⟩ := zz0.mp hpA
    obtain ⟨hp1, hp2⟩ := Finset.mem_product.mp hpAA
    exact zz0.mpr ⟨Finset.mem_product.mpr ⟨hsubW A hA hp1, hsubW A hA hp2⟩, hne⟩
  calc ∑ A ∈ M, A.card * (A.card - 1)
      = ∑ A ∈ M, (pairsOf A).card := by
        refine zz12 rfl fun A _ => (hcard_off A).symm
    _ = (M.biUnion pairsOf).card := (zz21 hpw).symm
    _ ≤ offDiagW.card := zz5 hsub
    _ = W.card * (W.card - 1) := hcard_off W

private lemma pairwise_inter_prod_bound {n : ℕ} (M : Finset (Finset (Fin n)))
    (W : Finset (Fin n)) (hsubW : ∀ A ∈ M, A ⊆ W)
    (hlin : ∀ A ∈ M, ∀ B ∈ M, A ≠ B → (A ∩ B).card ≤ 1)
    (hinter : ∀ A ∈ M, ∀ B ∈ M, A ≠ B → (A ∩ B).Nonempty)
    {A : Finset (Fin n)} (hAM : A ∈ M) {u v : Fin n} (huA : u ∈ A) (hvA : v ∈ A) (huv : u ≠ v)
    (F : Finset (Fin n))
    (hFsub : F ⊆ W \ A)
    (hFavoid : ∀ B ∈ M.erase A, ∀ C ∈ M.erase A, u ∈ B → v ∈ C → ∀ w ∈ B ∩ C, w ∉ F) :
    ((M.erase A).filter (fun B => u ∈ B)).card * ((M.erase A).filter (fun C => v ∈ C)).card ≤
      (W \ A).card - F.card := by
  let Su := (M.erase A).filter (fun B => u ∈ B)
  let Sv := (M.erase A).filter (fun C => v ∈ C)
  let Target := (W \ A) \ F
  have hmem_pair : ∀ p ∈ Su ×ˢ Sv, ∃ w ∈ Target, w ∈ p.1 ∩ p.2 := by
    intro p hp
    obtain ⟨hp1, hp2⟩ := Finset.mem_product.mp hp
    obtain ⟨hp1e, hu1⟩ := zz0.mp hp1
    obtain ⟨hp2e, hv2⟩ := zz0.mp hp2
    obtain ⟨h1A, h1M⟩ := zz4.mp hp1e
    obtain ⟨h2A, h2M⟩ := zz4.mp hp2e
    have h12 : p.1 ≠ p.2 := by
      intro hEq
      have h2 : ({u, v} : Finset (Fin n)) ⊆ A ∩ p.1 := by
        intro z hz
        simp only [zz9, zz6] at hz
        rcases hz with rfl | rfl
        · exact zz3.mpr ⟨huA, hu1⟩
        · exact zz3.mpr ⟨hvA, hEq ▸ hv2⟩
      have hc := zz5 h2
      rw [zz13 huv] at hc
      have := hlin A hAM p.1 h1M h1A.symm
      omega
    obtain ⟨w, hw⟩ := hinter p.1 h1M p.2 h2M h12
    obtain ⟨hw1, hw2⟩ := zz3.mp hw
    have hwW : w ∈ W := hsubW p.1 h1M hw1
    have hwnA : w ∉ A := by
      intro hwA
      by_cases hwu : w = u
      · subst w
        have h2 : ({u, v} : Finset (Fin n)) ⊆ A ∩ p.2 := by
          intro z hz
          simp only [zz9, zz6] at hz
          rcases hz with rfl | rfl
          · exact zz3.mpr ⟨huA, hw2⟩
          · exact zz3.mpr ⟨hvA, hv2⟩
        have hc := zz5 h2
        rw [zz13 huv] at hc
        have := hlin A hAM p.2 h2M h2A.symm
        omega
      · have h2 : ({u, w} : Finset (Fin n)) ⊆ A ∩ p.1 := by
          intro z hz
          simp only [zz9, zz6] at hz
          rcases hz with rfl | rfl
          · exact zz3.mpr ⟨huA, hu1⟩
          · exact zz3.mpr ⟨hwA, hw1⟩
        have hc := zz5 h2
        rw [zz13 (Ne.symm hwu)] at hc
        have := hlin A hAM p.1 h1M h1A.symm
        omega
    have hwnF : w ∉ F := hFavoid p.1 hp1e p.2 hp2e hu1 hv2 w hw
    exact ⟨w, zz16.mpr ⟨zz16.mpr ⟨hwW, hwnA⟩, hwnF⟩, hw⟩
  choose f hfT hfI using hmem_pair
  have hcard : (Su ×ˢ Sv).card ≤ Target.card := by
    refine Finset.card_le_card_of_injOn
      (fun p => if hp : p ∈ Su ×ˢ Sv then f p hp else u) ?_ ?_
    · intro p hp
      have hp' : p ∈ Su ×ˢ Sv := Finset.mem_coe.mp hp
      simp only [dif_pos hp']
      exact Finset.mem_coe.mpr (hfT p hp')
    · intro p₁ hp₁ p₂ hp₂ hEq
      have hp₁' : p₁ ∈ Su ×ˢ Sv := Finset.mem_coe.mp hp₁
      have hp₂' : p₂ ∈ Su ×ˢ Sv := Finset.mem_coe.mp hp₂
      simp only [dif_pos hp₁', dif_pos hp₂'] at hEq
      set w := f p₁ hp₁'
      have hwT : w ∈ Target := hfT p₁ hp₁'
      have hwnA : w ∉ A := (zz16.mp (zz16.mp hwT).1).2
      have hwu : w ≠ u := fun h => hwnA (h ▸ huA)
      have hwv : w ≠ v := fun h => hwnA (h ▸ hvA)
      obtain ⟨hp1a, hp1b⟩ := Finset.mem_product.mp hp₁'
      obtain ⟨hp2a, hp2b⟩ := Finset.mem_product.mp hp₂'
      obtain ⟨h1aM, hu1a⟩ := zz0.mp hp1a
      obtain ⟨h1bM, hv1b⟩ := zz0.mp hp1b
      obtain ⟨h2aM, hu2a⟩ := zz0.mp hp2a
      obtain ⟨h2bM, hv2b⟩ := zz0.mp hp2b
      obtain ⟨hw1a, hw1b⟩ := zz3.mp (hfI p₁ hp₁')
      have hw2_inter : w ∈ p₂.1 ∩ p₂.2 := hEq ▸ hfI p₂ hp₂'
      obtain ⟨hw2a, hw2b⟩ := zz3.mp hw2_inter
      have heq1 : p₁.1 = p₂.1 := by
        by_contra hne
        have h2 : ({u, w} : Finset (Fin n)) ⊆ p₁.1 ∩ p₂.1 := by
          intro z hz
          simp only [zz9, zz6] at hz
          rcases hz with rfl | rfl
          · exact zz3.mpr ⟨hu1a, hu2a⟩
          · exact zz3.mpr ⟨hw1a, hw2a⟩
        have hc := zz5 h2
        rw [zz13 (Ne.symm hwu)] at hc
        have := hlin p₁.1 (zz1 h1aM) p₂.1 (zz1 h2aM) hne
        omega
      have heq2 : p₁.2 = p₂.2 := by
        by_contra hne
        have h2 : ({v, w} : Finset (Fin n)) ⊆ p₁.2 ∩ p₂.2 := by
          intro z hz
          simp only [zz9, zz6] at hz
          rcases hz with rfl | rfl
          · exact zz3.mpr ⟨hv1b, hv2b⟩
          · exact zz3.mpr ⟨hw1b, hw2b⟩
        have hc := zz5 h2
        rw [zz13 (Ne.symm hwv)] at hc
        have := hlin p₁.2 (zz1 h1bM) p₂.2 (zz1 h2bM) hne
        omega
      exact Prod.ext heq1 heq2
  rw [Finset.card_product] at hcard
  rwa [zz18 hFsub] at hcard

private lemma pairwise_inter_sum_eq {n : ℕ} (M : Finset (Finset (Fin n)))
    (hlin : ∀ A ∈ M, ∀ B ∈ M, A ≠ B → (A ∩ B).card ≤ 1)
    (hinter : ∀ A ∈ M, ∀ B ∈ M, A ≠ B → (A ∩ B).Nonempty)
    {A : Finset (Fin n)} (hAM : A ∈ M) :
    M.card = 1 + ∑ u ∈ A, ((M.erase A).filter (fun B => u ∈ B)).card := by
  have hpw : (A : Set (Fin n)).PairwiseDisjoint
      (fun u => (M.erase A).filter (fun B => u ∈ B)) := by
    intro u hu v hv huv
    change Disjoint _ _
    rw [zz17]
    intro B hBu hBv
    obtain ⟨hBe, huB⟩ := zz0.mp hBu
    obtain ⟨_, hvB⟩ := zz0.mp hBv
    obtain ⟨hBA, hBM⟩ := zz4.mp hBe
    have h2 : ({u, v} : Finset (Fin n)) ⊆ A ∩ B := by
      intro z hz
      simp only [zz9, zz6] at hz
      rcases hz with rfl | rfl
      · exact zz3.mpr ⟨hu, huB⟩
      · exact zz3.mpr ⟨hv, hvB⟩
    have hc := zz5 h2
    rw [zz13 huv] at hc
    have := hlin A hAM B hBM hBA.symm
    omega
  have hunion : A.biUnion (fun u => (M.erase A).filter (fun B => u ∈ B)) = M.erase A := by
    ext B
    simp only [Finset.mem_biUnion, zz0]
    constructor
    · rintro ⟨_, _, hBe, _⟩; exact hBe
    · intro hBe
      obtain ⟨hBA, hBM⟩ := zz4.mp hBe
      obtain ⟨u, hu⟩ := hinter A hAM B hBM hBA.symm
      obtain ⟨huA, huB⟩ := zz3.mp hu
      exact ⟨u, huA, hBe, huB⟩
  have heq : (M.erase A).card = ∑ u ∈ A, ((M.erase A).filter (fun B => u ∈ B)).card := by
    calc (M.erase A).card
        = (A.biUnion (fun u => (M.erase A).filter (fun B => u ∈ B))).card :=
          congrArg Finset.card hunion.symm
      _ = ∑ u ∈ A, ((M.erase A).filter (fun B => u ∈ B)).card := zz21 hpw
  have hadd := Finset.card_erase_add_one hAM
  omega

theorem pairwise_inter_12_le_11 {n : ℕ} (M : Finset (Finset (Fin n)))
    (W : Finset (Fin n)) (hW : W.card = 12)
    (hsubW : ∀ A ∈ M, A ⊆ W)
    (hsize : ∀ A ∈ M, 3 ≤ A.card)
    (hlin : ∀ A ∈ M, ∀ B ∈ M, A ≠ B → (A ∩ B).card ≤ 1)
    (hinter : ∀ A ∈ M, ∀ B ∈ M, A ≠ B → (A ∩ B).Nonempty) :
    M.card ≤ 11 := by
  by_cases hall5 : ∀ A ∈ M, 5 ≤ A.card
  · have hp := ordered_pairs_le M W hsubW hlin
    rw [hW] at hp
    have hlo : 20 * M.card ≤ ∑ A ∈ M, A.card * (A.card - 1) := by
      calc 20 * M.card = ∑ _A ∈ M, 20 := by simp [mul_comm]
        _ ≤ ∑ A ∈ M, A.card * (A.card - 1) := by
            refine zz8 fun A hA => ?_
            have h5 := hall5 A hA
            exact Nat.mul_le_mul h5 (by omega : 4 ≤ A.card - 1)
    omega
  · push Not at hall5
    obtain ⟨A, hAM, hAlt5⟩ := hall5
    have hAge3 := hsize A hAM
    have hAne : A.Nonempty := Finset.card_pos.mp (by omega)
    let deg (u : Fin n) := ((M.erase A).filter (fun B => u ∈ B)).card
    obtain ⟨u₁, hu₁A, hu₁max⟩ := zz22 A deg hAne
    have hA₁ne : (A.erase u₁).Nonempty := Finset.card_pos.mp (by rw [zz7 hu₁A]; omega)
    obtain ⟨u₂, hu₂A₁, hu₂max⟩ := zz22 (A.erase u₁) deg hA₁ne
    obtain ⟨hu₂₁, hu₂A⟩ := zz4.mp hu₂A₁
    have hx₁_le : deg u₁ ≤ 4 := by
      have htot := pairwise_inter_degree_le M W hW hsubW hsize hlin u₁ (hsubW A hAM hu₁A)
      have hsub : insert A ((M.erase A).filter (fun B => u₁ ∈ B)) ⊆ M.filter (fun B => u₁ ∈ B) := by
        intro B hB
        rcases zz9.mp hB with rfl | hB
        · exact zz0.mpr ⟨hAM, hu₁A⟩
        · obtain ⟨hBe, huB⟩ := zz0.mp hB
          exact zz0.mpr ⟨zz1 hBe, huB⟩
      have hnot : A ∉ (M.erase A).filter (fun B => u₁ ∈ B) := by simp
      have hc := zz5 hsub
      rw [Finset.card_insert_of_notMem hnot] at hc
      dsimp [deg]
      omega
    have hx₂_le_x₁ : deg u₂ ≤ deg u₁ := hu₁max u₂ hu₂A
    have hprod : deg u₁ * deg u₂ ≤ 12 - A.card := by
      have h1 := pairwise_inter_prod_bound M W hsubW hlin hinter hAM hu₁A hu₂A hu₂₁.symm ∅
        (Finset.empty_subset _) (fun _ _ _ _ _ _ _ _ hw => by simp at hw)
      have hWA : (W \ A).card = 12 - A.card := by
        rw [zz18 (hsubW A hAM), hW]
      simpa [deg, hWA] using h1
    have hsum : M.card ≤ 1 + deg u₁ + (A.card - 1) * deg u₂ := by
      rw [pairwise_inter_sum_eq M hlin hinter hAM]
      have hsplit : ∑ u ∈ A, deg u = deg u₁ + ∑ u ∈ A.erase u₁, deg u :=
        (zz15 A deg hu₁A).symm
      have hrest : ∑ u ∈ A.erase u₁, deg u ≤ (A.card - 1) * deg u₂ := by
        calc ∑ u ∈ A.erase u₁, deg u ≤ ∑ _u ∈ A.erase u₁, deg u₂ :=
              zz8 fun u hu => hu₂max u hu
          _ = (A.card - 1) * deg u₂ := by rw [Finset.sum_const, zz7 hu₁A, smul_eq_mul]
      dsimp [deg] at hsplit hrest ⊢
      omega
    set x₁ := deg u₁
    set x₂ := deg u₂
    have hA_cases : A.card = 3 ∨ A.card = 4 := by omega
    rcases hA_cases with hA3 | hA4
    · rw [hA3] at hprod hsum
      interval_cases x₁ <;> omega
    · rw [hA4] at hprod hsum
      interval_cases x₁ <;> omega

theorem pairwise_inter_12_avoid_pairs_le_10 {n : ℕ} (M : Finset (Finset (Fin n)))
    (W : Finset (Fin n)) (hW : W.card = 12)
    (hsubW : ∀ A ∈ M, A ⊆ W)
    (hsize : ∀ A ∈ M, 3 ≤ A.card)
    (hlin : ∀ A ∈ M, ∀ B ∈ M, A ≠ B → (A ∩ B).card ≤ 1)
    (hinter : ∀ A ∈ M, ∀ B ∈ M, A ≠ B → (A ∩ B).Nonempty)
    (partner : Fin n → Fin n)
    (hpart_mem : ∀ x ∈ W, partner x ∈ W)
    (hpart_invol : ∀ x ∈ W, partner (partner x) = x)
    (havoid : ∀ A ∈ M, ∀ x ∈ A, partner x ∉ A) :
    M.card ≤ 10 := by
  by_cases hall5 : ∀ A ∈ M, 5 ≤ A.card
  · have hp := ordered_pairs_le M W hsubW hlin
    rw [hW] at hp
    have hlo : 20 * M.card ≤ ∑ A ∈ M, A.card * (A.card - 1) := by
      calc 20 * M.card = ∑ _A ∈ M, 20 := by simp [mul_comm]
        _ ≤ ∑ A ∈ M, A.card * (A.card - 1) := by
            refine zz8 fun A hA => ?_
            have h5 := hall5 A hA
            exact Nat.mul_le_mul h5 (by omega : 4 ≤ A.card - 1)
    omega
  · push Not at hall5
    obtain ⟨A, hAM, hAlt5⟩ := hall5
    have hAge3 := hsize A hAM
    have hAne : A.Nonempty := Finset.card_pos.mp (by omega)
    let deg (u : Fin n) := ((M.erase A).filter (fun B => u ∈ B)).card
    obtain ⟨u₁, hu₁A, hu₁max⟩ := zz22 A deg hAne
    have hA₁ne : (A.erase u₁).Nonempty := Finset.card_pos.mp (by rw [zz7 hu₁A]; omega)
    obtain ⟨u₂, hu₂A₁, hu₂max⟩ := zz22 (A.erase u₁) deg hA₁ne
    obtain ⟨hu₂₁, hu₂A⟩ := zz4.mp hu₂A₁
    have hx₁_le : deg u₁ ≤ 4 := by
      have htot := pairwise_inter_degree_le M W hW hsubW hsize hlin u₁ (hsubW A hAM hu₁A)
      have hsub : insert A ((M.erase A).filter (fun B => u₁ ∈ B)) ⊆ M.filter (fun B => u₁ ∈ B) := by
        intro B hB
        rcases zz9.mp hB with rfl | hB
        · exact zz0.mpr ⟨hAM, hu₁A⟩
        · obtain ⟨hBe, huB⟩ := zz0.mp hB
          exact zz0.mpr ⟨zz1 hBe, huB⟩
      have hnot : A ∉ (M.erase A).filter (fun B => u₁ ∈ B) := by simp
      have hc := zz5 hsub
      rw [Finset.card_insert_of_notMem hnot] at hc
      dsimp [deg]
      omega
    have hx₂_le_x₁ : deg u₂ ≤ deg u₁ := hu₁max u₂ hu₂A
    let F : Finset (Fin n) := {partner u₁, partner u₂}
    have hp12 : partner u₁ ≠ partner u₂ := by
      intro hEq
      have hu1W := hsubW A hAM hu₁A
      have hu2W := hsubW A hAM hu₂A
      have h1 := hpart_invol u₁ hu1W
      have h2 := hpart_invol u₂ hu2W
      rw [hEq] at h1
      exact hu₂₁.symm (h1.symm.trans h2)
    have hFcard : F.card = 2 := zz13 hp12
    have hFsub : F ⊆ W \ A := by
      intro z hz
      simp only [F, zz9, zz6] at hz
      rcases hz with rfl | rfl
      · exact zz16.mpr ⟨hpart_mem u₁ (hsubW A hAM hu₁A), havoid A hAM u₁ hu₁A⟩
      · exact zz16.mpr ⟨hpart_mem u₂ (hsubW A hAM hu₂A), havoid A hAM u₂ hu₂A⟩
    have hFavoid : ∀ B ∈ M.erase A, ∀ C ∈ M.erase A, u₁ ∈ B → u₂ ∈ C → ∀ w ∈ B ∩ C, w ∉ F := by
      intro B hBe C hCe hu1B hu2C w hw hwF
      obtain ⟨hwB, hwC⟩ := zz3.mp hw
      simp only [F, zz9, zz6] at hwF
      rcases hwF with rfl | rfl
      · exact havoid B (zz1 hBe) u₁ hu1B hwB
      · exact havoid C (zz1 hCe) u₂ hu2C hwC
    have hprod : deg u₁ * deg u₂ ≤ 10 - A.card := by
      have h1 := pairwise_inter_prod_bound M W hsubW hlin hinter hAM hu₁A hu₂A hu₂₁.symm F hFsub hFavoid
      have hWA : (W \ A).card = 12 - A.card := by
        rw [zz18 (hsubW A hAM), hW]
      rw [hWA, hFcard] at h1
      dsimp [deg] at h1 ⊢
      omega
    have hsum : M.card ≤ 1 + deg u₁ + (A.card - 1) * deg u₂ := by
      rw [pairwise_inter_sum_eq M hlin hinter hAM]
      have hsplit : ∑ u ∈ A, deg u = deg u₁ + ∑ u ∈ A.erase u₁, deg u :=
        (zz15 A deg hu₁A).symm
      have hrest : ∑ u ∈ A.erase u₁, deg u ≤ (A.card - 1) * deg u₂ := by
        calc ∑ u ∈ A.erase u₁, deg u ≤ ∑ _u ∈ A.erase u₁, deg u₂ :=
              zz8 fun u hu => hu₂max u hu
          _ = (A.card - 1) * deg u₂ := by rw [Finset.sum_const, zz7 hu₁A, smul_eq_mul]
      dsimp [deg] at hsplit hrest ⊢
      omega
    set x₁ := deg u₁
    set x₂ := deg u₂
    have hA_cases : A.card = 3 ∨ A.card = 4 := by omega
    rcases hA_cases with hA3 | hA4
    · rw [hA3] at hprod hsum
      interval_cases x₁ <;> omega
    · rw [hA4] at hprod hsum
      interval_cases x₁ <;> omega

theorem steiner_boundary_no_universal {n r : ℕ} (K : Finset (Finset (Fin n)))
    (hr : 3 ≤ r) (hn : n = 2 * r * r - 2 * r + 1) (hK : K.card = 2 * n)
    (hsize : ∀ A ∈ K, r ≤ A.card)
    (hlin : ∀ A ∈ K, ∀ B ∈ K, A ≠ B → (A ∩ B).card ≤ 1)
    {A₀ : Finset (Fin n)} (hA₀ : A₀ ∈ K)
    (hmeet : ∀ B ∈ K.erase A₀, (A₀ ∩ B).Nonempty) : False := by
  have hpairs : ∑ A ∈ K, A.card * (A.card - 1) ≤ n * (n - 1) := by
    have h := ordered_pairs_le K zz14 (fun _ _ => zz19 _) hlin
    simpa [zz20, Fintype.card_fin] using h
  have hnr : n - 1 = 2 * r * (r - 1) := by
    have h1 : 2 * r ≤ 2 * r * r := by nlinarith only [hr]
    have h2 : 1 ≤ r := by omega
    have h3 : 1 ≤ n := by omega
    zify [h1, h2, h3] at hn ⊢
    nlinarith only [hn]
  have htot_eq : n * (n - 1) = K.card * (r * (r - 1)) := by
    rw [hK, hnr]
    ring
  have hterm_ge : ∀ A ∈ K, r * (r - 1) ≤ A.card * (A.card - 1) := by
    intro A hA
    have := hsize A hA
    exact Nat.mul_le_mul this (Nat.sub_le_sub_right this 1)
  have hA₀_eq : A₀.card * (A₀.card - 1) = r * (r - 1) := by
    have hsplit : ∑ A ∈ K, A.card * (A.card - 1) =
        A₀.card * (A₀.card - 1) + ∑ A ∈ K.erase A₀, A.card * (A.card - 1) :=
      (zz15 K (fun A => A.card * (A.card - 1)) hA₀).symm
    have hrest : (K.card - 1) * (r * (r - 1)) ≤ ∑ A ∈ K.erase A₀, A.card * (A.card - 1) := by
      calc (K.card - 1) * (r * (r - 1))
          = (K.erase A₀).card * (r * (r - 1)) := by rw [zz7 hA₀]
        _ = ∑ _A ∈ K.erase A₀, r * (r - 1) := by simp
        _ ≤ ∑ A ∈ K.erase A₀, A.card * (A.card - 1) :=
            zz8 fun A hA => hterm_ge A (zz1 hA)
    have hge := hterm_ge A₀ hA₀
    have hKpos : 1 ≤ K.card := Finset.card_pos.mpr ⟨A₀, hA₀⟩
    have hmul : K.card * (r * (r - 1)) = r * (r - 1) + (K.card - 1) * (r * (r - 1)) := by
      cases hc : K.card with
      | zero => omega
      | succ k => simp [Nat.succ_mul, Nat.add_comm]
    omega
  have hA₀_card : A₀.card = r := by
    have hge := hsize A₀ hA₀
    by_contra hne
    have hgt : r + 1 ≤ A₀.card := by omega
    have h1 : (r + 1) * r ≤ A₀.card * (A₀.card - 1) :=
      Nat.mul_le_mul hgt (by omega : r ≤ A₀.card - 1)
    have h2 : r * (r - 1) < (r + 1) * r := by
      have h3 : 1 ≤ r := by omega
      zify [h3]
      nlinarith only [hr]
    omega

  have hstar_le : ∀ v ∈ A₀, ((K.erase A₀).filter (fun B => v ∈ B)).card ≤ 2 * r - 1 := by
    intro v hvA₀
    let Sv := (K.erase A₀).filter (fun B => v ∈ B)
    have hpw : (Sv : Set (Finset (Fin n))).PairwiseDisjoint (fun B => B.erase v) := by
      intro B hB C hC hBC
      obtain ⟨hBe, hvB⟩ := zz0.mp hB
      obtain ⟨hCe, hvC⟩ := zz0.mp hC
      change Disjoint (B.erase v) (C.erase v)
      rw [zz17]
      intro y hyB hyC
      obtain ⟨hyv, hyB'⟩ := zz4.mp hyB
      obtain ⟨_, hyC'⟩ := zz4.mp hyC
      have h2 : ({v, y} : Finset (Fin n)) ⊆ B ∩ C := by
        intro z hz
        simp only [zz9, zz6] at hz
        rcases hz with rfl | rfl
        · exact zz3.mpr ⟨hvB, hvC⟩
        · exact zz3.mpr ⟨hyB', hyC'⟩
      have hc := zz5 h2
      rw [zz13 (Ne.symm hyv)] at hc
      have := hlin B (zz1 hBe) C (zz1 hCe) hBC
      omega
    have hsub : Sv.biUnion (fun B => B.erase v) ⊆ zz14 \ A₀ := by
      intro y hy
      obtain ⟨B, hB, hyB⟩ := Finset.mem_biUnion.mp hy
      obtain ⟨hBe, hvB⟩ := zz0.mp hB
      obtain ⟨hBA₀, hBK⟩ := zz4.mp hBe
      obtain ⟨hyv, hyB'⟩ := zz4.mp hyB
      refine zz16.mpr ⟨zz2 y, fun hyA₀ => ?_⟩
      have h2 : ({v, y} : Finset (Fin n)) ⊆ A₀ ∩ B := by
        intro z hz
        simp only [zz9, zz6] at hz
        rcases hz with rfl | rfl
        · exact zz3.mpr ⟨hvA₀, hvB⟩
        · exact zz3.mpr ⟨hyA₀, hyB'⟩
      have hc := zz5 h2
      rw [zz13 (Ne.symm hyv)] at hc
      have := hlin A₀ hA₀ B hBK hBA₀.symm
      omega
    have hbud : Sv.card * (r - 1) ≤ n - r := by
      calc Sv.card * (r - 1) = ∑ _B ∈ Sv, (r - 1) := by simp
        _ ≤ ∑ B ∈ Sv, (B.erase v).card := by
            refine zz8 fun B hB => ?_
            obtain ⟨hBe, hvB⟩ := zz0.mp hB
            rw [zz7 hvB]
            have := hsize B (zz1 hBe)
            omega
        _ = (Sv.biUnion (fun B => B.erase v)).card := (zz21 hpw).symm
        _ ≤ (zz14 \ A₀).card := zz5 hsub
        _ = n - r := by
            rw [zz18 (zz19 A₀), zz20,
              Fintype.card_fin, hA₀_card]
    have hnr2 : n - r = (2 * r - 1) * (r - 1) := by
      have h1 : 2 * r ≤ 2 * r * r := by nlinarith only [hr]
      have h2 : r ≤ n := by
        zify [h1] at hn
        have : (r : ℤ) ≤ 2 * (r : ℤ) * (r : ℤ) - 2 * (r : ℤ) + 1 := by nlinarith only [hr]
        omega
      zify [h1, h2, (show 1 ≤ 2 * r by omega), (show 1 ≤ r by omega)] at hn ⊢
      nlinarith only [hn]
    rw [hnr2] at hbud
    exact Nat.le_of_mul_le_mul_right hbud (by omega)
  have hcover : K.erase A₀ ⊆ A₀.biUnion (fun v => (K.erase A₀).filter (fun B => v ∈ B)) := by
    intro B hBe
    obtain ⟨v, hv⟩ := hmeet B hBe
    obtain ⟨hvA₀, hvB⟩ := zz3.mp hv
    exact Finset.mem_biUnion.mpr ⟨v, hvA₀, zz0.mpr ⟨hBe, hvB⟩⟩
  have hcard_le : 2 * n - 1 ≤ r * (2 * r - 1) := by
    calc 2 * n - 1 = (K.erase A₀).card := by rw [zz7 hA₀, hK]
      _ ≤ (A₀.biUnion (fun v => (K.erase A₀).filter (fun B => v ∈ B))).card :=
          zz5 hcover
      _ ≤ ∑ v ∈ A₀, ((K.erase A₀).filter (fun B => v ∈ B)).card := Finset.card_biUnion_le
      _ ≤ ∑ _v ∈ A₀, (2 * r - 1) := zz8 hstar_le
      _ = r * (2 * r - 1) := by rw [Finset.sum_const, hA₀_card, smul_eq_mul]
  have h1 : 2 * r ≤ 2 * r * r := by nlinarith
  zify [h1, (show 1 ≤ 2 * n by omega), (show 1 ≤ 2 * r by omega)] at hn hcard_le
  nlinarith

theorem n15_card_le_27 (K : Finset (Finset (Fin 15)))
    (hwit : ∃ T ∈ K, T.card = 3)
    (hsize : ∀ A ∈ K, 3 ≤ A.card)
    (hlin : ∀ A ∈ K, ∀ B ∈ K, A ≠ B → (A ∩ B).card ≤ 1)
    (htri : ¬ ∃ S ⊆ K, S.card = 3 ∧ ∀ A ∈ S, ∀ B ∈ S, A ≠ B → Disjoint A B)
    (hgreedy : ∀ {T : Finset (Fin 15)}, T ∈ K → T.card = 3 →
      ∀ {p₁ p₂ p₃ : Fin 15}, p₁ ∈ T → p₂ ∈ T → p₃ ∈ T → p₁ ≠ p₂ → p₁ ≠ p₃ → p₂ ≠ p₃ →
      ((K.erase T).filter (fun A => p₁ ∈ A)).Nonempty →
      ∃ a : ℕ, 2 ≤ a ∧ ((K.erase T).filter (fun A => p₁ ∈ A)).card * a ≤ 12 ∧
        (a < ((K.erase T).filter (fun A => p₂ ∈ A)).card →
          (((K.erase T).filter (fun A => p₂ ∈ A)).card - a) *
            (((K.erase T).filter (fun A => p₃ ∈ A)).card - a) + a * 2 ≤ 12)) :
    K.card ≤ 27 := by
  obtain ⟨T, hT, hTcard⟩ := hwit
  let Star (p : Fin 15) : Finset (Finset (Fin 15)) := (K.erase T).filter (fun A => p ∈ A)
  let Hit := (K.erase T).filter (fun A => (T ∩ A).Nonempty)
  let Disj := (K.erase T).filter (fun A => Disjoint T A)
  let W : Finset (Fin 15) := zz14 \ T
  have hW_card : W.card = 12 := by
    rw [zz18 (zz19 T), zz20, Fintype.card_fin, hTcard]
  have hpart : (K.erase T).card = Hit.card + Disj.card := by
    have hdisj_eq : Disj = (K.erase T).filter (fun A => ¬ (T ∩ A).Nonempty) := by
      ext A
      simp only [Disj, zz0, Finset.not_nonempty_iff_eq_empty,
        Finset.disjoint_iff_inter_eq_empty]
    rw [hdisj_eq]
    exact (Finset.card_filter_add_card_filter_not (s := K.erase T)
      (p := fun A => (T ∩ A).Nonempty)).symm
  have hKcard : K.card = 1 + Hit.card + Disj.card := by
    have := Finset.card_erase_add_one hT
    omega
  have hDisj_subW : ∀ A ∈ Disj, A ⊆ W := by
    intro A hA v hv
    have hd : Disjoint T A := (zz0.mp hA).2
    exact zz16.mpr ⟨zz2 v, fun hvT => zz17.mp hd hvT hv⟩
  have hDisj_size : ∀ A ∈ Disj, 3 ≤ A.card := fun A hA =>
    hsize A (zz1 (zz0.mp hA).1)
  have hDisj_lin : ∀ A ∈ Disj, ∀ B ∈ Disj, A ≠ B → (A ∩ B).card ≤ 1 := fun A hA B hB =>
    hlin A (zz1 (zz0.mp hA).1)
      B (zz1 (zz0.mp hB).1)
  have hDisj_inter : ∀ A ∈ Disj, ∀ B ∈ Disj, A ≠ B → (A ∩ B).Nonempty := by
    intro A hA B hB hAB
    by_contra hnot
    have hAB_disj : Disjoint A B :=
      Finset.disjoint_iff_inter_eq_empty.mpr (Finset.not_nonempty_iff_eq_empty.mp hnot)
    obtain ⟨hAe, hTA⟩ := zz0.mp hA
    obtain ⟨hBe, hTB⟩ := zz0.mp hB
    obtain ⟨hAT, hAK⟩ := zz4.mp hAe
    obtain ⟨hBT, hBK⟩ := zz4.mp hBe
    apply htri
    refine ⟨{T, A, B}, ?_, ?_, ?_⟩
    · intro Z hZ
      simp only [zz9, zz6] at hZ
      rcases hZ with rfl | rfl | rfl <;> assumption
    · rw [Finset.card_insert_of_notMem (by simp [hAT.symm, hBT.symm]), zz13 hAB]
    · intro X hX Y hY hXY
      simp only [zz9, zz6] at hX hY
      rcases hX with rfl | rfl | rfl <;> rcases hY with rfl | rfl | rfl
      · exact (hXY rfl).elim
      · exact hTA
      · exact hTB
      · exact hTA.symm
      · exact (hXY rfl).elim
      · exact hAB_disj
      · exact hTB.symm
      · exact hAB_disj.symm
      · exact (hXY rfl).elim
  have hDisj_le11 : Disj.card ≤ 11 :=
    pairwise_inter_12_le_11 Disj W hW_card hDisj_subW hDisj_size hDisj_lin hDisj_inter

  have hTne : T.Nonempty := Finset.card_pos.mp (by omega)
  obtain ⟨p₁, hp₁T, hp₁max⟩ := zz22 T (fun p => (Star p).card) hTne
  have hT₁_card : (T.erase p₁).card = 2 := by rw [zz7 hp₁T, hTcard]
  obtain ⟨p₂, hp₂T₁, hp₂max⟩ := zz22 (T.erase p₁) (fun p => (Star p).card)
    (Finset.card_pos.mp (by omega))
  obtain ⟨hp₂₁, hp₂T⟩ := zz4.mp hp₂T₁
  have hT₂_card : ((T.erase p₁).erase p₂).card = 1 := by
    rw [zz7 hp₂T₁, hT₁_card]
  obtain ⟨p₃, hp₃_eq⟩ := Finset.card_eq_one.mp hT₂_card
  have hp₃T₂ : p₃ ∈ (T.erase p₁).erase p₂ := by rw [hp₃_eq]; simp
  obtain ⟨hp₃₂, hp₃T₁⟩ := zz4.mp hp₃T₂
  obtain ⟨hp₃₁, hp₃T⟩ := zz4.mp hp₃T₁
  have he₂₁ : (Star p₂).card ≤ (Star p₁).card := hp₁max p₂ hp₂T
  have he₃₂ : (Star p₃).card ≤ (Star p₂).card := hp₂max p₃ hp₃T₁
  have hHit_le : Hit.card ≤ (Star p₁).card + (Star p₂).card + (Star p₃).card := by
    have hsub : Hit ⊆ T.biUnion Star := by
      intro A hA
      obtain ⟨hAe, p, hp⟩ := zz0.mp hA
      obtain ⟨hpT, hpA⟩ := zz3.mp hp
      exact Finset.mem_biUnion.mpr ⟨p, hpT, zz0.mpr ⟨hAe, hpA⟩⟩
    have hsum : ∑ p ∈ T, (Star p).card = (Star p₁).card + (Star p₂).card + (Star p₃).card := by
      rw [← zz15 T (fun p => (Star p).card) hp₁T,
          ← zz15 (T.erase p₁) (fun p => (Star p).card) hp₂T₁, hp₃_eq,
          Finset.sum_singleton, add_assoc]
    calc Hit.card ≤ (T.biUnion Star).card := zz5 hsub
      _ ≤ ∑ p ∈ T, (Star p).card := Finset.card_biUnion_le
      _ = (Star p₁).card + (Star p₂).card + (Star p₃).card := hsum

  have hpw₁ : (Star p₁ : Set (Finset (Fin 15))).PairwiseDisjoint (fun A => A.erase p₁) := by
    intro A hA B hB hAB
    obtain ⟨hAe, hpA⟩ := zz0.mp hA
    obtain ⟨hBe, hpB⟩ := zz0.mp hB
    change Disjoint (A.erase p₁) (B.erase p₁)
    rw [zz17]
    intro q hqA hqB
    obtain ⟨hqp, hqA'⟩ := zz4.mp hqA
    obtain ⟨_, hqB'⟩ := zz4.mp hqB
    have h2 : ({p₁, q} : Finset (Fin 15)) ⊆ A ∩ B := by
      intro z hz
      simp only [zz9, zz6] at hz
      rcases hz with rfl | rfl
      · exact zz3.mpr ⟨hpA, hpB⟩
      · exact zz3.mpr ⟨hqA', hqB'⟩
    have hc := zz5 h2
    rw [zz13 (Ne.symm hqp)] at hc
    have := hlin A (zz1 hAe) B (zz1 hBe) hAB
    omega
  have hsubW₁ : ∀ A ∈ Star p₁, A.erase p₁ ⊆ W := by
    intro A hA q hq
    obtain ⟨hAe, hpA⟩ := zz0.mp hA
    obtain ⟨hAT, hAK⟩ := zz4.mp hAe
    obtain ⟨hqp, hqA⟩ := zz4.mp hq
    refine zz16.mpr ⟨zz2 q, fun hqT => ?_⟩
    have h2 : ({p₁, q} : Finset (Fin 15)) ⊆ T ∩ A := by
      intro z hz
      simp only [zz9, zz6] at hz
      rcases hz with rfl | rfl
      · exact zz3.mpr ⟨hp₁T, hpA⟩
      · exact zz3.mpr ⟨hqT, hqA⟩
    have hc := zz5 h2
    rw [zz13 (Ne.symm hqp)] at hc
    have := hlin T hT A hAK hAT.symm
    omega
  have hbiU_sub : (Star p₁).biUnion (fun A => A.erase p₁) ⊆ W := by
    intro q hq
    obtain ⟨A, hA, hqA⟩ := Finset.mem_biUnion.mp hq
    exact hsubW₁ A hA hqA
  have hge2₁ : ∀ A ∈ Star p₁, 2 ≤ (A.erase p₁).card := by
    intro A hA
    obtain ⟨hAe, hpA⟩ := zz0.mp hA
    rw [zz7 hpA]
    have := hsize A (zz1 hAe)
    omega
  have he₁_cap : 2 * (Star p₁).card ≤ 12 := by
    calc 2 * (Star p₁).card = ∑ _A ∈ Star p₁, 2 := by simp [mul_comm]
      _ ≤ ∑ A ∈ Star p₁, (A.erase p₁).card := zz8 hge2₁
      _ = ((Star p₁).biUnion (fun A => A.erase p₁)).card := (zz21 hpw₁).symm
      _ ≤ W.card := zz5 hbiU_sub
      _ = 12 := hW_card
  by_cases he₁5 : (Star p₁).card ≤ 5
  · omega
  · have he₁6 : (Star p₁).card = 6 := by omega

    obtain ⟨a, ha_ge, ha_bud, h3star⟩ :=
      hgreedy hT hTcard hp₁T hp₂T hp₃T hp₂₁.symm hp₃₁.symm hp₃₂.symm
        (Finset.card_pos.mp (by change 0 < (Star p₁).card; omega))
    have ha2 : a = 2 := by
      dsimp [Star] at he₁6
      rw [he₁6] at ha_bud
      omega
    have hHit_le16 : Hit.card ≤ 16 := by
      dsimp [Star] at h3star he₁6 he₂₁ he₃₂ hHit_le
      rw [ha2] at h3star
      by_cases he2_le4 : ((K.erase T).filter (fun A => p₂ ∈ A)).card ≤ 4
      · omega
      · have hgt2 : 2 < ((K.erase T).filter (fun A => p₂ ∈ A)).card := by omega
        have hmul := h3star hgt2
        have he2_cases : ((K.erase T).filter (fun A => p₂ ∈ A)).card = 5 ∨
            ((K.erase T).filter (fun A => p₂ ∈ A)).card = 6 := by omega
        rcases he2_cases with h5 | h6
        · rw [h5] at hmul; omega
        · rw [h6] at hmul; omega

    have hsum12 : ∑ A ∈ Star p₁, (A.erase p₁).card = 12 := by
      have hlo : 12 ≤ ∑ A ∈ Star p₁, (A.erase p₁).card := by
        calc 12 = ∑ _A ∈ Star p₁, 2 := by simp [he₁6]
          _ ≤ ∑ A ∈ Star p₁, (A.erase p₁).card := zz8 hge2₁
      have hhi : ∑ A ∈ Star p₁, (A.erase p₁).card ≤ 12 := by
        rw [← zz21 hpw₁]
        exact (zz5 hbiU_sub).trans hW_card.le
      omega
    have heq2 : ∀ A ∈ Star p₁, (A.erase p₁).card = 2 := by
      intro A hA
      by_contra hne2
      have hgt2 : 3 ≤ (A.erase p₁).card := by have := hge2₁ A hA; omega
      have hsplit : ∑ B ∈ Star p₁, (B.erase p₁).card =
          (A.erase p₁).card + ∑ B ∈ (Star p₁).erase A, (B.erase p₁).card :=
        (zz15 (Star p₁) (fun B => (B.erase p₁).card) hA).symm
      have hrest : 10 ≤ ∑ B ∈ (Star p₁).erase A, (B.erase p₁).card := by
        calc 10 = ∑ _B ∈ (Star p₁).erase A, 2 := by
              rw [Finset.sum_const, zz7 hA, he₁6]; simp
          _ ≤ ∑ B ∈ (Star p₁).erase A, (B.erase p₁).card :=
              zz8 fun B hB => hge2₁ B (zz1 hB)
      omega
    have hbiU_eq : (Star p₁).biUnion (fun A => A.erase p₁) = W := by
      refine Finset.eq_of_subset_of_card_le hbiU_sub ?_
      rw [zz21 hpw₁, hsum12, hW_card]
    have hcover_W : ∀ x ∈ W, ∃ A ∈ Star p₁, x ∈ A.erase p₁ := by
      intro x hxW
      rw [← hbiU_eq] at hxW
      exact Finset.mem_biUnion.mp hxW
    have hpair_W : ∀ x ∈ W, ∃ y ∈ W, y ≠ x ∧ ∃ A ∈ Star p₁, A.erase p₁ = {x, y} := by
      intro x hxW
      obtain ⟨A, hA, hxA⟩ := hcover_W x hxW
      have hc1 : ((A.erase p₁).erase x).card = 1 := by
        rw [zz7 hxA, heq2 A hA]
      obtain ⟨y, hy_eq⟩ := Finset.card_eq_one.mp hc1
      have hy_mem : y ∈ (A.erase p₁).erase x := by rw [hy_eq]; simp
      obtain ⟨hyx, hyA⟩ := zz4.mp hy_mem
      have hAe : A.erase p₁ = {x, y} := by
        rw [← Finset.insert_erase hxA, hy_eq]
      exact ⟨y, hsubW₁ A hA hyA, hyx, A, hA, hAe⟩
    let partner : Fin 15 → Fin 15 := fun x =>
      if hx : x ∈ W then Classical.choose (hpair_W x hx) else x
    have hpart_spec : ∀ x (hx : x ∈ W),
        partner x ∈ W ∧ partner x ≠ x ∧ ∃ A ∈ Star p₁, A.erase p₁ = {x, partner x} := by
      intro x hx
      simpa [partner, dif_pos hx] using Classical.choose_spec (hpair_W x hx)
    have hpart_invol : ∀ x ∈ W, partner (partner x) = x := by
      intro x hx
      obtain ⟨hyW, hyx, A, hA, hAe⟩ := hpart_spec x hx
      obtain ⟨_, hzy, B, hB, hBe⟩ := hpart_spec (partner x) hyW
      have hAB : A = B := by
        by_contra hne
        have hdis := hpw₁ hA hB hne
        have h1 : partner x ∈ A.erase p₁ := by rw [hAe]; simp
        have h2 : partner x ∈ B.erase p₁ := by rw [hBe]; simp
        exact zz17.mp hdis h1 h2
      subst hAB
      have hmem : partner (partner x) ∈ ({x, partner x} : Finset (Fin 15)) := by
        rw [← hAe, hBe]; simp
      simp only [zz9, zz6] at hmem
      rcases hmem with h1 | h2
      · exact h1
      · exact (hzy h2).elim
    have havoid : ∀ D ∈ Disj, ∀ x ∈ D, partner x ∉ D := by
      intro D hD x hxD hpxD
      have hxW : x ∈ W := hDisj_subW D hD hxD
      obtain ⟨_, hpx_ne, A, hA, hAe⟩ := hpart_spec x hxW
      obtain ⟨hAe_er, hpA⟩ := zz0.mp hA
      have hAK : A ∈ K := zz1 hAe_er
      have hDK : D ∈ K := zz1 (zz0.mp hD).1
      have hTD : Disjoint T D := (zz0.mp hD).2
      have hDA : D ≠ A := by
        intro hEq
        exact zz17.mp hTD hp₁T (hEq ▸ hpA)
      have hxA : x ∈ A := zz1 (by rw [hAe]; simp)
      have hpxA : partner x ∈ A := zz1 (by rw [hAe]; simp)
      have h2 : ({x, partner x} : Finset (Fin 15)) ⊆ D ∩ A := by
        intro z hz
        simp only [zz9, zz6] at hz
        rcases hz with rfl | rfl
        · exact zz3.mpr ⟨hxD, hxA⟩
        · exact zz3.mpr ⟨hpxD, hpxA⟩
      have hc := zz5 h2
      rw [zz13 (Ne.symm hpx_ne)] at hc
      have := hlin D hDK A hAK hDA
      omega
    have hDisj_le10 : Disj.card ≤ 10 :=
      pairwise_inter_12_avoid_pairs_le_10 Disj W hW_card hDisj_subW hDisj_size hDisj_lin
        hDisj_inter partner (fun x hx => (hpart_spec x hx).1) hpart_invol havoid
    omega

end E19Part3

namespace E19TutteBerge

open Finset
open scoped Classical

def disjGraph {n : ℕ} (K : Finset (Finset (Fin n))) : SimpleGraph K where
  Adj A B := A ≠ B ∧ Disjoint A.val B.val
  symm := ⟨fun _ _ h => ⟨h.1.symm, h.2.symm⟩⟩
  loopless := ⟨fun _ h => h.1 rfl⟩

def joinClique {V : Type*} (G : SimpleGraph V) (d : ℕ) : SimpleGraph (V ⊕ Fin d) where
  Adj x y := match x, y with
    | Sum.inl a, Sum.inl b => G.Adj a b
    | Sum.inr i, Sum.inr j => i ≠ j
    | Sum.inl _, Sum.inr _ => True
    | Sum.inr _, Sum.inl _ => True
  symm := ⟨by
    intro x y h
    cases x <;> cases y <;> simp only at h ⊢
    · exact G.adj_symm h
    · exact h.symm⟩
  loopless := ⟨by
    intro x h
    cases x <;> simp only at h
    · exact G.loopless.irrefl _ h
    · exact h rfl⟩

theorem matching_or_component_partition {n : ℕ} (K : Finset (Finset (Fin n)))
    (hgt : n < K.card) (hle : K.card ≤ 2 * n) :
    (∃ L R : Fin (K.card - n) → Finset (Fin n), (∀ i, L i ∈ K) ∧ (∀ i, R i ∈ K) ∧
      zz11 L ∧ zz11 R ∧ (∀ i j, L i ≠ R j) ∧
      ∀ i, Disjoint (L i) (R i)) ∨
    (∃ (S : Finset (Finset (Fin n))) (m : ℕ) (V : Fin m → Finset (Finset (Fin n))),
      S ⊆ K ∧
      (∀ c, (V c).Nonempty) ∧
      (∀ c, V c ⊆ K \ S) ∧
      (zz14.biUnion V = K \ S) ∧
      (∀ c₁ c₂, c₁ ≠ c₂ → Disjoint (V c₁) (V c₂)) ∧
      (∀ c₁ c₂, c₁ ≠ c₂ → ∀ A ∈ V c₁, ∀ B ∈ V c₂, ¬ Disjoint A B) ∧
      (n + 1 ≤ ∑ c : Fin m, ((V c).card + 1) / 2) ∧
      (∑ c : Fin m, (V c).card + S.card = K.card)) := by
  let G := disjGraph K
  let d := 2 * n - K.card
  let G' := joinClique G d
  by_cases hpm : ∃ M : SimpleGraph.Subgraph G', M.IsPerfectMatching
  · left
    obtain ⟨M, hM⟩ := hpm
    have hex : ∀ x : K ⊕ Fin d, ∃! y, M.Adj x y := SimpleGraph.Subgraph.isPerfectMatching_iff.mp hM
    choose partner hpart_adj hpart_uniq using hex
    have hpart_symm : ∀ x, partner (partner x) = x := by
      intro x
      exact (hpart_uniq (partner x) x (M.adj_symm (hpart_adj x))).symm
    have hpart_inj : zz11 partner := by
      intro x y h
      calc x = partner (partner x) := (hpart_symm x).symm
        _ = partner (partner y) := congrArg partner h
        _ = y := hpart_symm y
    have hpart_ne : ∀ x, partner x ≠ x := by
      intro x hEq
      have hadj := hpart_adj x
      rw [hEq] at hadj
      exact M.loopless.irrefl x hadj

    let X : Finset K := zz14.filter (fun a : K => ∃ b : K, partner (Sum.inl a) = Sum.inl b)
    let Y : Finset K := zz14.filter (fun a : K => ∃ j : Fin d, partner (Sum.inl a) = Sum.inr j)
    have hXY_card : X.card + Y.card = K.card := by
      have hYeq : Y = zz14.filter (fun a : K => ¬ ∃ b : K, partner (Sum.inl a) = Sum.inl b) := by
        ext a
        simp only [Y, zz0, zz2, true_and]
        cases h : partner (Sum.inl a) with
        | inl b => simp
        | inr j => simp
      rw [hYeq]
      have h := Finset.card_filter_add_card_filter_not (s := (zz14 : Finset K))
        (p := fun a : K => ∃ b : K, partner (Sum.inl a) = Sum.inl b)
      simpa [X, zz23] using h
    have hY_le : Y.card ≤ d := by
      by_cases hYne : Y.Nonempty
      · obtain ⟨a₀, ha₀⟩ := hYne
        obtain ⟨j₀, _⟩ := (zz0.mp ha₀).2
        have hY_in : ∀ a ∈ Y, ∃ j : Fin d, partner (Sum.inl a) = Sum.inr j := fun a ha =>
          (zz0.mp ha).2
        choose f hf using hY_in
        have hcard : Y.card ≤ (zz14 : Finset (Fin d)).card := by
          refine Finset.card_le_card_of_injOn (fun a => if ha : a ∈ Y then f a ha else j₀) ?_ ?_
          · intro a _; exact Finset.mem_coe.mpr (zz2 _)
          · intro a₁ ha₁ a₂ ha₂ hEq
            have ha₁' : a₁ ∈ Y := Finset.mem_coe.mp ha₁
            have ha₂' : a₂ ∈ Y := Finset.mem_coe.mp ha₂
            simp only [dif_pos ha₁', dif_pos ha₂'] at hEq
            have h1 := hf a₁ ha₁'
            have h2 := hf a₂ ha₂'
            rw [hEq] at h1
            exact Sum.inl.inj (hpart_inj (h1.trans h2.symm))
        simpa using hcard
      · rw [Finset.not_nonempty_iff_eq_empty.mp hYne, Finset.card_empty]
        exact Nat.zero_le d
    have hX_ge : 2 * (K.card - n) ≤ X.card := by omega

    have hX_pair : ∀ a ∈ X, ∃ b ∈ X, partner (Sum.inl a) = Sum.inl b := by
      intro a ha
      obtain ⟨b, hb⟩ := (zz0.mp ha).2
      have hbX : b ∈ X := by
        refine zz0.mpr ⟨zz2 b, a, ?_⟩
        rw [← hb, hpart_symm]
      exact ⟨b, hbX, hb⟩
    choose g hgX hg_eq using hX_pair

    let eK : K ≃ Fin K.card := Fintype.equivFinOfCardEq (zz23 K)
    let LeftSet : Finset K := X.filter (fun a => ∃ ha : a ∈ X, eK a < eK (g a ha))
    let RightSet : Finset K := X.filter (fun a => ∃ ha : a ∈ X, eK (g a ha) < eK a)
    have hg_inv : ∀ a (ha : a ∈ X), g (g a ha) (hgX a ha) = a := by
      intro a ha
      have h1 := hg_eq (g a ha) (hgX a ha)
      rw [← hg_eq a ha, hpart_symm] at h1
      exact Sum.inl.inj h1.symm
    have hg_ne : ∀ a (ha : a ∈ X), g a ha ≠ a := by
      intro a ha hEq
      have h1 := hg_eq a ha
      rw [hEq] at h1
      exact hpart_ne (Sum.inl a) h1
    have hLR_card : LeftSet.card = RightSet.card := by
      refine Finset.card_bij (fun a ha => g a (zz0.mp ha).1) ?_ ?_ ?_
      · intro a ha
        obtain ⟨haX, _, hlt⟩ := zz0.mp ha
        refine zz0.mpr ⟨hgX a haX, hgX a haX, ?_⟩
        rw [hg_inv a haX]
        exact hlt
      · intro a₁ ha₁ a₂ ha₂ hEq
        have h1 := (zz0.mp ha₁).1
        have h2 := (zz0.mp ha₂).1
        calc a₁ = g (g a₁ h1) (hgX a₁ h1) := (hg_inv a₁ h1).symm
          _ = g (g a₂ h2) (hgX a₂ h2) := by
              congr 1
          _ = a₂ := hg_inv a₂ h2
      · intro b hb
        obtain ⟨hbX, _, hlt⟩ := zz0.mp hb
        refine ⟨g b hbX, zz0.mpr ⟨hgX b hbX, hgX b hbX, ?_⟩, hg_inv b hbX⟩
        rw [hg_inv b hbX]
        exact hlt
    have hLR_sum : LeftSet.card + RightSet.card = X.card := by
      have hReq : RightSet = X.filter (fun a => ¬ ∃ ha : a ∈ X, eK a < eK (g a ha)) := by
        ext a
        simp only [RightSet, zz0]
        constructor
        · rintro ⟨haX, _, hlt⟩
          refine ⟨haX, ?_⟩
          rintro ⟨_, hlt'⟩
          exact lt_asymm hlt hlt'
        · rintro ⟨haX, hnot⟩
          refine ⟨haX, haX, ?_⟩
          have hne : eK a ≠ eK (g a haX) := fun h => hg_ne a haX (eK.injective h).symm
          have hge : ¬ eK a < eK (g a haX) := fun h => hnot ⟨haX, h⟩
          exact lt_of_le_of_ne (not_lt.mp hge) hne.symm
      rw [hReq]
      exact Finset.card_filter_add_card_filter_not (s := X)
        (p := fun a => ∃ ha : a ∈ X, eK a < eK (g a ha))
    have hL_ge : K.card - n ≤ LeftSet.card := by omega
    let eL : Fin LeftSet.card ≃ LeftSet := (LeftSet.equivFin).symm
    let inc : Fin (K.card - n) → LeftSet := fun i => eL (Fin.castLE hL_ge i)
    have hinc_inj : zz11 inc := eL.injective.comp (Fin.castLE_injective hL_ge)
    let Lfun : Fin (K.card - n) → Finset (Fin n) := fun i => (inc i).1.1
    let Rfun : Fin (K.card - n) → Finset (Fin n) :=
      fun i => (g (inc i).1 (zz0.mp (inc i).2).1).1
    refine ⟨Lfun, Rfun, fun i => (inc i).1.2,
      fun i => (g (inc i).1 (zz0.mp (inc i).2).1).2, ?_, ?_, ?_, ?_⟩
    · intro i j hEq
      exact hinc_inj (Subtype.ext (Subtype.ext hEq))
    · intro i j hEq
      have hgi : g (inc i).1 (zz0.mp (inc i).2).1 =
          g (inc j).1 (zz0.mp (inc j).2).1 := Subtype.ext hEq
      have hiX := (zz0.mp (inc i).2).1
      have hjX := (zz0.mp (inc j).2).1
      have h1 := hg_eq (inc i).1 hiX
      have h2 := hg_eq (inc j).1 hjX
      rw [hgi] at h1
      exact hinc_inj (Subtype.ext (Sum.inl.inj (hpart_inj (h1.trans h2.symm))))
    · intro i j hEq
      have heqK : (inc i).1 = g (inc j).1 (zz0.mp (inc j).2).1 := Subtype.ext hEq
      obtain ⟨hiX, _, hlti⟩ := zz0.mp (inc i).2
      obtain ⟨hjX, _, hltj⟩ := zz0.mp (inc j).2
      have hgj_R : g (inc j).1 hjX ∈ RightSet := by
        refine zz0.mpr ⟨hgX _ hjX, hgX _ hjX, ?_⟩
        rw [hg_inv _ hjX]
        exact hltj
      rw [← heqK] at hgj_R
      obtain ⟨_, _, hlti'⟩ := zz0.mp hgj_R
      exact lt_asymm hlti hlti'
    · intro i
      have hiX := (zz0.mp (inc i).2).1
      have hadjM := hpart_adj (Sum.inl (inc i).1)
      have hadjG' := M.adj_sub hadjM
      rw [hg_eq (inc i).1 hiX] at hadjG'
      have hadjG : G.Adj (inc i).1 (g (inc i).1 hiX) := hadjG'
      exact hadjG.2
  · right
    have hviol_ex : ∃ U' : Set (K ⊕ Fin d), G'.IsTutteViolator U' := by
      by_contra hno
      push Not at hno
      exact hpm ((SimpleGraph.tutte (G := G')).mpr hno)
    obtain ⟨U', hviol⟩ := hviol_ex

    have hinr_sub : ∀ j : Fin d, Sum.inr j ∈ U' := by
      by_contra hnot
      push Not at hnot
      obtain ⟨j₀, hj₀⟩ := hnot
      let H := ((⊤ : G'.Subgraph).deleteVerts U').coe
      have hconn : ∀ v w : ((⊤ : G'.Subgraph).deleteVerts U').verts, H.Reachable v w := by
        intro v w
        have hmem : Sum.inr j₀ ∈ ((⊤ : G'.Subgraph).deleteVerts U').verts := by
          simp [hj₀]
        let z₀ : ((⊤ : G'.Subgraph).deleteVerts U').verts := ⟨Sum.inr j₀, hmem⟩
        have hadj_z : ∀ x : ((⊤ : G'.Subgraph).deleteVerts U').verts, x ≠ z₀ → H.Adj x z₀ := by
          intro x hxz
          have hne : x.1 ≠ Sum.inr j₀ := fun h => hxz (Subtype.ext h)
          have hxnotU : x.1 ∉ U' := by simpa using x.2
          have hgadj : G'.Adj x.1 (Sum.inr j₀) := by
            cases hx : x.1 with
            | inl a => trivial
            | inr j => exact fun h => hne (by rw [hx, h])
          simpa [H, z₀] using And.intro hxnotU (And.intro hj₀ hgadj)
        have hreach_z : ∀ x, H.Reachable x z₀ := by
          intro x
          by_cases hx : x = z₀
          · rw [hx]
          · exact (hadj_z x hx).reachable
        exact (hreach_z v).trans (hreach_z w).symm
      have hsub_cc : Subsingleton H.ConnectedComponent := by
        refine ⟨fun c₁ c₂ => ?_⟩
        induction c₁ using SimpleGraph.ConnectedComponent.ind with
        | _ v =>
          induction c₂ using SimpleGraph.ConnectedComponent.ind with
          | _ w => exact SimpleGraph.ConnectedComponent.sound (hconn v w)
      have hodd_le1 : H.oddComponents.ncard ≤ 1 := by
        calc H.oddComponents.ncard
            ≤ (Set.univ : Set H.ConnectedComponent).ncard := Set.ncard_le_ncard (Set.subset_univ _)
          _ = Nat.card H.ConnectedComponent := Set.ncard_univ _
          _ = Fintype.card H.ConnectedComponent := Nat.card_eq_fintype_card
          _ ≤ 1 := Fintype.card_le_one_iff_subsingleton.mpr hsub_cc
      have hviol' : U'.ncard < H.oddComponents.ncard := hviol
      have hU0 : U'.ncard = 0 := by omega
      have hodd1 : H.oddComponents.ncard = 1 := by omega
      have hUemp : U' = ∅ := (Set.ncard_eq_zero (Set.toFinite U')).mp hU0
      have hcard_H : Nat.card ((⊤ : G'.Subgraph).deleteVerts U').verts = 2 * n := by
        have hv_eq : ((⊤ : G'.Subgraph).deleteVerts U').verts = Set.univ := by
          simp [hUemp]
        rw [hv_eq, Nat.card_coe_set_eq, Set.ncard_univ, Nat.card_eq_fintype_card,
          Fintype.card_sum, zz23, Fintype.card_fin]
        omega
      have hodd_card := (SimpleGraph.odd_ncard_oddComponents (G := H)).mp (by rw [hodd1]; exact odd_one)
      rw [hcard_H] at hodd_card
      exact (Nat.not_even_iff_odd.mpr hodd_card) (even_two_mul n)

    let S_K : Finset K := zz14.filter (fun a : K => Sum.inl a ∈ U')
    let S : Finset (Finset (Fin n)) := S_K.image Subtype.val
    have hS_sub : S ⊆ K := by
      intro A hA
      obtain ⟨a, _, rfl⟩ := zz10.mp hA
      exact a.2
    have hS_card : S.card = S_K.card := Finset.card_image_of_injective S_K Subtype.val_injective
    have hU'_card : U'.ncard = S.card + d := by
      rw [hS_card]
      have hUeq : U' = (Sum.inl '' (S_K : Set K)) ∪ (Sum.inr '' (Set.univ : Set (Fin d))) := by
        ext x
        cases x with
        | inl a => simp [S_K]
        | inr j => simp [hinr_sub j]
      rw [hUeq, Set.ncard_union_eq]
      · rw [Set.ncard_image_of_injective _ Sum.inl_injective,
            Set.ncard_image_of_injective _ Sum.inr_injective,
            Set.ncard_coe_finset, Set.ncard_univ, Nat.card_eq_fintype_card, Fintype.card_fin]
      · rw [Set.disjoint_left]
        rintro _ ⟨a, _, rfl⟩ ⟨j, _, h⟩
        exact Sum.inl_ne_inr h.symm

    let H := ((⊤ : G'.Subgraph).deleteVerts U').coe
    let m := Fintype.card H.ConnectedComponent
    let eCC : Fin m ≃ H.ConnectedComponent := (Fintype.equivFin H.ConnectedComponent).symm

    have hv_inl : ∀ v : ((⊤ : G'.Subgraph).deleteVerts U').verts, ∃ a : K, v.1 = Sum.inl a ∧ a ∉ S_K := by
      intro v
      cases hv : v.1 with
      | inl a =>
        refine ⟨a, rfl, ?_⟩
        intro haS
        have hvU : Sum.inl a ∉ U' := by
          have := v.2
          simp [hv] at this
          exact this
        exact hvU (zz0.mp haS).2
      | inr j =>
        have hvU : Sum.inr j ∉ U' := by
          have := v.2
          simp [hv] at this
          exact this
        exact (hvU (hinr_sub j)).elim
    let blockOf (v : ((⊤ : G'.Subgraph).deleteVerts U').verts) : Finset (Fin n) :=
      match v.1 with
      | Sum.inl a => a.1
      | Sum.inr _ => ∅
    have hblock_inj : zz11 blockOf := by
      intro v₁ v₂ hEq
      obtain ⟨a₁, ha₁, _⟩ := hv_inl v₁
      obtain ⟨a₂, ha₂, _⟩ := hv_inl v₂
      have h1 : blockOf v₁ = a₁.1 := by simp [blockOf, ha₁]
      have h2 : blockOf v₂ = a₂.1 := by simp [blockOf, ha₂]
      have haEq : a₁ = a₂ := Subtype.ext (by rw [← h1, ← h2, hEq])
      exact Subtype.ext (by rw [ha₁, ha₂, haEq])
    let V (c : Fin m) : Finset (Finset (Fin n)) :=
      (zz14.filter (fun v => H.connectedComponentMk v = eCC c)).image blockOf
    have hV_card : ∀ c, (V c).card = (zz14.filter (fun v => H.connectedComponentMk v = eCC c)).card :=
      fun c => Finset.card_image_of_injective _ hblock_inj
    have hV_supp_ncard : ∀ c, (V c).card = (eCC c).supp.ncard := by
      intro c
      rw [hV_card c, ← Set.ncard_coe_finset]
      congr 1
      ext v
      simp [SimpleGraph.ConnectedComponent.mem_supp_iff]
    refine ⟨S, m, V, hS_sub, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
    ·
      intro c
      obtain ⟨v, hv⟩ := (eCC c).exists_rep
      exact ⟨blockOf v, zz10.mpr ⟨v, zz0.mpr ⟨zz2 v, hv⟩, rfl⟩⟩
    ·
      intro c A hA
      obtain ⟨v, _, rfl⟩ := zz10.mp hA
      obtain ⟨a, ha, hanS⟩ := hv_inl v
      have hb : blockOf v = a.1 := by simp [blockOf, ha]
      rw [hb]
      refine zz16.mpr ⟨a.2, ?_⟩
      intro haS
      obtain ⟨b, hbS, hba⟩ := zz10.mp haS
      have hEq : a = b := Subtype.ext hba.symm
      exact hanS (hEq ▸ hbS)
    ·
      ext A
      simp only [Finset.mem_biUnion, zz2, true_and, zz16]
      constructor
      · rintro ⟨c, hA⟩
        obtain ⟨v, _, rfl⟩ := zz10.mp hA
        obtain ⟨a, ha, hanS⟩ := hv_inl v
        have hb : blockOf v = a.1 := by simp [blockOf, ha]
        rw [hb]
        refine ⟨a.2, ?_⟩
        intro haS
        obtain ⟨b, hbS, hba⟩ := zz10.mp haS
        exact hanS ((Subtype.ext hba.symm : a = b) ▸ hbS)
      · rintro ⟨hAK, hAnS⟩
        let a : K := ⟨A, hAK⟩
        have ha_notU : Sum.inl a ∉ U' := by
          intro hU
          exact hAnS (zz10.mpr ⟨a, zz0.mpr ⟨zz2 a, hU⟩, rfl⟩)
        let v : ((⊤ : G'.Subgraph).deleteVerts U').verts := ⟨Sum.inl a, by simp [ha_notU]⟩
        refine ⟨eCC.symm (H.connectedComponentMk v), ?_⟩
        refine zz10.mpr ⟨v, zz0.mpr ⟨zz2 v, by simp⟩, ?_⟩
        simp [blockOf, v, a]
    ·
      intro c₁ c₂ hne
      rw [zz17]
      intro A hA₁ hA₂
      obtain ⟨v₁, hv₁, rfl⟩ := zz10.mp hA₁
      obtain ⟨v₂, hv₂, hEq⟩ := zz10.mp hA₂
      have hvEq : v₁ = v₂ := hblock_inj hEq.symm
      have hc₁ := (zz0.mp hv₁).2
      have hc₂ := (zz0.mp hv₂).2
      rw [hvEq] at hc₁
      exact hne (eCC.injective (hc₁.symm.trans hc₂))
    ·
      intro c₁ c₂ hne A hA B hB hDisj
      obtain ⟨v₁, hv₁, rfl⟩ := zz10.mp hA
      obtain ⟨v₂, hv₂, rfl⟩ := zz10.mp hB
      obtain ⟨a₁, ha₁, _⟩ := hv_inl v₁
      obtain ⟨a₂, ha₂, _⟩ := hv_inl v₂
      have hb₁ : blockOf v₁ = a₁.1 := by simp [blockOf, ha₁]
      have hb₂ : blockOf v₂ = a₂.1 := by simp [blockOf, ha₂]
      rw [hb₁, hb₂] at hDisj
      have ha_ne : a₁ ≠ a₂ := by
        intro hEq
        have hvEq : v₁ = v₂ := Subtype.ext (by rw [ha₁, ha₂, hEq])
        have hc₁ := (zz0.mp hv₁).2
        have hc₂ := (zz0.mp hv₂).2
        rw [hvEq] at hc₁
        exact hne (eCC.injective (hc₁.symm.trans hc₂))
      have hadj : H.Adj v₁ v₂ := by
        have hv1U : v₁.1 ∉ U' := by simpa using v₁.2
        have hv2U : v₂.1 ∉ U' := by simpa using v₂.2
        have hg : G'.Adj v₁.1 v₂.1 := by
          rw [ha₁, ha₂]
          exact (⟨ha_ne, hDisj⟩ : G.Adj a₁ a₂)
        simpa [H] using And.intro hv1U (And.intro hv2U hg)
      have hcc_eq : H.connectedComponentMk v₁ = H.connectedComponentMk v₂ :=
        SimpleGraph.ConnectedComponent.sound hadj.reachable
      have hc₁ := (zz0.mp hv₁).2
      have hc₂ := (zz0.mp hv₂).2
      exact hne (eCC.injective (hc₁.symm.trans (hcc_eq.trans hc₂)))
    ·
      have hsum_V : ∑ c : Fin m, (V c).card = K.card - S.card := by
        have hpw : ((zz14 : Finset (Fin m)) : Set (Fin m)).PairwiseDisjoint V := by
          intro c₁ _ c₂ _ hne
          change Disjoint (V c₁) (V c₂)
          rw [zz17]
          intro A hA₁ hA₂
          obtain ⟨v₁, hv₁, rfl⟩ := zz10.mp hA₁
          obtain ⟨v₂, hv₂, hEq⟩ := zz10.mp hA₂
          have hvEq : v₁ = v₂ := hblock_inj hEq.symm
          have hc₁ := (zz0.mp hv₁).2
          have hc₂ := (zz0.mp hv₂).2
          rw [hvEq] at hc₁
          exact hne (eCC.injective (hc₁.symm.trans hc₂))
        have hbiU : zz14.biUnion V = K \ S := by
          ext A
          simp only [Finset.mem_biUnion, zz2, true_and, zz16]
          constructor
          · rintro ⟨c, hA⟩
            obtain ⟨v, _, rfl⟩ := zz10.mp hA
            obtain ⟨a, ha, hanS⟩ := hv_inl v
            have hb : blockOf v = a.1 := by simp [blockOf, ha]
            rw [hb]
            refine ⟨a.2, ?_⟩
            intro haS
            obtain ⟨b, hbS, hba⟩ := zz10.mp haS
            exact hanS ((Subtype.ext hba.symm : a = b) ▸ hbS)
          · rintro ⟨hAK, hAnS⟩
            let a : K := ⟨A, hAK⟩
            have ha_notU : Sum.inl a ∉ U' := by
              intro hU
              exact hAnS (zz10.mpr ⟨a, zz0.mpr ⟨zz2 a, hU⟩, rfl⟩)
            let v : ((⊤ : G'.Subgraph).deleteVerts U').verts := ⟨Sum.inl a, by simp [ha_notU]⟩
            refine ⟨eCC.symm (H.connectedComponentMk v), ?_⟩
            refine zz10.mpr ⟨v, zz0.mpr ⟨zz2 v, by simp⟩, ?_⟩
            simp [blockOf, v, a]
        rw [← zz21 hpw, hbiU, zz18 hS_sub]
      have hodd_count : ∑ c : Fin m, (if Odd (V c).card then 1 else 0) = H.oddComponents.ncard := by
        rw [Finset.sum_boole, Nat.cast_id]
        have hEq : H.oddComponents = eCC '' ((zz14.filter (fun c : Fin m => Odd (V c).card)) : Set (Fin m)) := by
          ext cc
          simp only [Set.mem_image, Finset.mem_coe, zz0, zz2, true_and]
          constructor
          · intro hcc
            refine ⟨eCC.symm cc, ?_, by simp⟩
            rw [hV_supp_ncard]
            simpa using hcc
          · rintro ⟨c, hc, rfl⟩
            rw [hV_supp_ncard] at hc
            exact hc
        rw [hEq, Set.ncard_image_of_injective _ eCC.injective, Set.ncard_coe_finset]
      have h2sum : 2 * ∑ c : Fin m, ((V c).card + 1) / 2 =
          ∑ c : Fin m, (V c).card + ∑ c : Fin m, (if Odd (V c).card then 1 else 0) := by
        rw [Finset.mul_sum, ← Finset.sum_add_distrib]
        refine zz12 rfl fun c _ => ?_
        by_cases ho : Odd (V c).card
        · obtain ⟨t, ht⟩ := ho
          rw [if_pos ⟨t, ht⟩, ht]
          omega
        · rw [if_neg ho]
          have hev : Even (V c).card := Nat.not_odd_iff_even.mp ho
          obtain ⟨t, ht⟩ := hev
          rw [ht]
          omega
      have hviol' : S.card + d < H.oddComponents.ncard := by
        rw [← hU'_card]
        exact hviol
      have hS_le : S.card ≤ K.card := zz5 hS_sub
      rw [hsum_V, hodd_count] at h2sum
      omega
    ·
      have hpw : ((zz14 : Finset (Fin m)) : Set (Fin m)).PairwiseDisjoint V := by
        intro c₁ _ c₂ _ hne
        change Disjoint (V c₁) (V c₂)
        rw [zz17]
        intro A hA₁ hA₂
        obtain ⟨v₁, hv₁, rfl⟩ := zz10.mp hA₁
        obtain ⟨v₂, hv₂, hEq⟩ := zz10.mp hA₂
        have hvEq : v₁ = v₂ := hblock_inj hEq.symm
        have hc₁ := (zz0.mp hv₁).2
        have hc₂ := (zz0.mp hv₂).2
        rw [hvEq] at hc₁
        exact hne (eCC.injective (hc₁.symm.trans hc₂))
      have hbiU : zz14.biUnion V = K \ S := by
        ext A
        simp only [Finset.mem_biUnion, zz2, true_and, zz16]
        constructor
        · rintro ⟨c, hA⟩
          obtain ⟨v, _, rfl⟩ := zz10.mp hA
          obtain ⟨a, ha, hanS⟩ := hv_inl v
          have hb : blockOf v = a.1 := by simp [blockOf, ha]
          rw [hb]
          refine ⟨a.2, ?_⟩
          intro haS
          obtain ⟨b, hbS, hba⟩ := zz10.mp haS
          exact hanS ((Subtype.ext hba.symm : a = b) ▸ hbS)
        · rintro ⟨hAK, hAnS⟩
          let a : K := ⟨A, hAK⟩
          have ha_notU : Sum.inl a ∉ U' := by
            intro hU
            exact hAnS (zz10.mpr ⟨a, zz0.mpr ⟨zz2 a, hU⟩, rfl⟩)
          let v : ((⊤ : G'.Subgraph).deleteVerts U').verts := ⟨Sum.inl a, by simp [ha_notU]⟩
          refine ⟨eCC.symm (H.connectedComponentMk v), ?_⟩
          refine zz10.mpr ⟨v, zz0.mpr ⟨zz2 v, by simp⟩, ?_⟩
          simp [blockOf, v, a]
      rw [← zz21 hpw, hbiU, zz18 hS_sub]
      have hS_le : S.card ≤ K.card := zz5 hS_sub
      omega

end E19TutteBerge

namespace E19SpectralTB

open Finset Matrix
open scoped Classical

private lemma sq_sum_le_card_mul_sum_sq {α : Type*} (s : Finset α) (f : α → ℝ) :
    (∑ x ∈ s, f x) ^ 2 ≤ (s.card : ℝ) * ∑ x ∈ s, (f x) ^ 2 := by
  have h0 : 0 ≤ ∑ x ∈ s, ∑ y ∈ s, (f x - f y) ^ 2 :=
    Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => sq_nonneg _
  have hexp : ∑ x ∈ s, ∑ y ∈ s, (f x - f y) ^ 2 =
      2 * ((s.card : ℝ) * ∑ x ∈ s, (f x) ^ 2 - (∑ x ∈ s, f x) ^ 2) := by
    have h1 : ∀ x y : α, (f x - f y) ^ 2 = (f x) ^ 2 + (f y) ^ 2 - 2 * (f x * f y) :=
      fun x y => by ring
    simp_rw [h1, Finset.sum_sub_distrib, Finset.sum_add_distrib, Finset.sum_const, nsmul_eq_mul,
      ← Finset.mul_sum, ← Finset.sum_mul, sq]
    ring
  linarith

private noncomputable def S_mat {n : ℕ} (C : Finset (Finset (Fin n))) : Matrix C C ℝ := fun A B =>
  if A = B then (A.1.card : ℝ) - 1
  else if Disjoint A.1 B.1 then -1
  else 0

private noncomputable def M_mat {n : ℕ} (C : Finset (Finset (Fin n))) : Matrix C C ℝ := fun A B =>
  S_mat C A B / (Real.sqrt ((A.1.card : ℝ) - 1) * Real.sqrt ((B.1.card : ℝ) - 1))

private noncomputable def scaleVec {n : ℕ} (C : Finset (Finset (Fin n))) (y : C → ℝ) : C → ℝ :=
  fun A => y A / Real.sqrt ((A.1.card : ℝ) - 1)

private lemma M_mat_isHermitian {n : ℕ} (C : Finset (Finset (Fin n))) :
    (M_mat C).IsHermitian := by
  ext A B
  rw [Matrix.conjTranspose_apply, star_trivial]
  dsimp [M_mat, S_mat]
  by_cases hAB : A = B
  · subst hAB; simp
  · have hBA : B ≠ A := Ne.symm hAB
    simp only [hAB, hBA, ite_false]
    by_cases hd : Disjoint A.1 B.1
    · simp [hd, hd.symm, mul_comm]
    · have hd' : ¬ Disjoint B.1 A.1 := fun h => hd h.symm
      simp [hd, hd']

private lemma scaleVec_quad_eq {n : ℕ} (C : Finset (Finset (Fin n))) (y : C → ℝ) :
    dotProduct (scaleVec C y) (S_mat C *ᵥ scaleVec C y) = dotProduct y (M_mat C *ᵥ y) := by
  simp only [dotProduct, Matrix.mulVec, scaleVec, M_mat, Finset.mul_sum]
  refine zz12 rfl fun A _ => zz12 rfl fun B _ => ?_
  ring

private lemma quad_abs_le_S_mat {n : ℕ} (C : Finset (Finset (Fin n))) (v : C → ℝ) :
    dotProduct (fun A => |v A|) (S_mat C *ᵥ fun A => |v A|) ≤ dotProduct v (S_mat C *ᵥ v) := by
  simp only [dotProduct, Matrix.mulVec, Finset.mul_sum]
  refine zz8 fun A _ => zz8 fun B _ => ?_
  by_cases hAB : A = B
  · subst hAB
    have h1 : |v A| * (S_mat C A A * |v A|) = S_mat C A A * |v A| ^ 2 := by ring
    have h2 : v A * (S_mat C A A * v A) = S_mat C A A * (v A) ^ 2 := by ring
    rw [h1, h2, sq_abs]
  · have hS_le0 : S_mat C A B ≤ 0 := by
      dsimp [S_mat]
      rw [if_neg hAB]
      split_ifs <;> norm_num
    have habs : v A * v B ≤ |v A| * |v B| := by
      rw [← abs_mul]
      exact le_abs_self _
    have h1 : |v A| * (S_mat C A B * |v B|) = S_mat C A B * (|v A| * |v B|) := by ring
    have h2 : v A * (S_mat C A B * v B) = S_mat C A B * (v A * v B) := by ring
    rw [h1, h2]
    exact mul_le_mul_of_nonpos_left habs hS_le0

private lemma eigvec_ortho {α : Type*} [Fintype α] [DecidableEq α]
    {A : Matrix α α ℝ} (hA : A.IsHermitian) (j k : α) :
    dotProduct (⇑(hA.eigenvectorBasis j)) (⇑(hA.eigenvectorBasis k)) = if j = k then 1 else 0 := by
  have h1 := (orthonormal_iff_ite.mp hA.eigenvectorBasis.orthonormal) j k
  rw [EuclideanSpace.inner_eq_star_dotProduct, star_trivial, dotProduct_comm] at h1
  exact h1

private lemma eigvec_repr {α : Type*} [Fintype α] [DecidableEq α]
    {A : Matrix α α ℝ} (hA : A.IsHermitian) (y : α → ℝ) :
    ∑ j : α, (dotProduct (⇑(hA.eigenvectorBasis j)) y) • ⇑(hA.eigenvectorBasis j) = y := by
  let ey : EuclideanSpace ℝ α := WithLp.toLp 2 y
  have h1 := hA.eigenvectorBasis.sum_repr' ey
  have hinner : ∀ j : α, @inner ℝ _ _ (hA.eigenvectorBasis j) ey =
      dotProduct (⇑(hA.eigenvectorBasis j)) y := by
    intro j
    rw [EuclideanSpace.inner_eq_star_dotProduct, star_trivial, dotProduct_comm]
  ext a
  have ha := congrArg (fun z : EuclideanSpace ℝ α => z a) h1
  simpa [ey, hinner, Finset.sum_apply, Pi.smul_apply, smul_eq_mul] using ha

private lemma hermitian_quad_lincomb {α : Type*} [Fintype α] [DecidableEq α]
    {A : Matrix α α ℝ} (hA : A.IsHermitian) (c : α → ℝ) :
    let u : α → ℝ := ∑ j : α, c j • ⇑(hA.eigenvectorBasis j)
    dotProduct u (A *ᵥ u) = ∑ j : α, hA.eigenvalues j * (c j) ^ 2 := by
  intro u
  have hAu : A *ᵥ u = ∑ k : α, (c k * hA.eigenvalues k) • ⇑(hA.eigenvectorBasis k) := by
    dsimp [u]
    rw [Matrix.mulVec_sum]
    refine zz12 rfl fun k _ => ?_
    rw [Matrix.mulVec_smul, hA.mulVec_eigenvectorBasis k, smul_smul]
  rw [hAu]
  dsimp [u]
  rw [sum_dotProduct]
  refine zz12 rfl fun j _ => ?_
  rw [dotProduct_sum]
  have hinner : ∀ k : α,
      dotProduct (c j • ⇑(hA.eigenvectorBasis j)) ((c k * hA.eigenvalues k) • ⇑(hA.eigenvectorBasis k)) =
        if j = k then hA.eigenvalues j * (c j) ^ 2 else 0 := by
    intro k
    rw [smul_dotProduct, dotProduct_smul, smul_eq_mul, smul_eq_mul, eigvec_ortho hA j k]
    by_cases hjk : j = k
    · subst hjk; simp; ring
    · simp [hjk]
  simp_rw [hinner, Finset.sum_ite_eq, zz2, ite_true]

private lemma hermitian_norm_sq_lincomb {α : Type*} [Fintype α] [DecidableEq α]
    {A : Matrix α α ℝ} (hA : A.IsHermitian) (c : α → ℝ) :
    let u : α → ℝ := ∑ j : α, c j • ⇑(hA.eigenvectorBasis j)
    dotProduct u u = ∑ j : α, (c j) ^ 2 := by
  intro u
  dsimp [u]
  rw [sum_dotProduct]
  refine zz12 rfl fun j _ => ?_
  rw [dotProduct_sum]
  have hinner : ∀ k : α,
      dotProduct (c j • ⇑(hA.eigenvectorBasis j)) (c k • ⇑(hA.eigenvectorBasis k)) =
        if j = k then (c j) ^ 2 else 0 := by
    intro k
    rw [smul_dotProduct, dotProduct_smul, smul_eq_mul, smul_eq_mul, eigvec_ortho hA j k]
    by_cases hjk : j = k
    · subst hjk; simp; ring
    · simp [hjk]
  simp_rw [hinner, Finset.sum_ite_eq, zz2, ite_true]

private lemma hermitian_quad_ge_of_eigs_ge {α : Type*} [Fintype α] [DecidableEq α]
    {A : Matrix α α ℝ} (hA : A.IsHermitian) {t : ℝ} (ht : ∀ j, t ≤ hA.eigenvalues j)
    (y : α → ℝ) :
    t * dotProduct y y ≤ dotProduct y (A *ᵥ y) := by
  let c : α → ℝ := fun j => dotProduct (⇑(hA.eigenvectorBasis j)) y
  have hy : y = ∑ j : α, c j • ⇑(hA.eigenvectorBasis j) := (eigvec_repr hA y).symm
  conv_lhs => rw [hy]
  conv_rhs => rw [hy]
  rw [hermitian_norm_sq_lincomb hA c, hermitian_quad_lincomb hA c, Finset.mul_sum]
  refine zz8 fun j _ => mul_le_mul_of_nonneg_right (ht j) (sq_nonneg _)

private lemma hermitian_sum_sq_entries_eq_sum_sq_eigs {α : Type*} [Fintype α] [DecidableEq α]
    {A : Matrix α α ℝ} (hA : A.IsHermitian) :
    ∑ a : α, ∑ b : α, (A a b) ^ 2 = ∑ j : α, (hA.eigenvalues j) ^ 2 := by
  have hsymm : ∀ a b : α, A b a = A a b := by
    intro a b
    have h := congrFun (congrFun hA a) b
    simpa [Matrix.conjTranspose_apply] using h
  have htr1 : Matrix.trace (A * A) = ∑ a : α, ∑ b : α, (A a b) ^ 2 := by
    simp only [Matrix.trace, Matrix.diag, Matrix.mul_apply]
    refine zz12 rfl fun a _ => zz12 rfl fun b _ => ?_
    rw [hsymm a b, sq]
  have htr2 : Matrix.trace (A * A) = ∑ j : α, (hA.eigenvalues j) ^ 2 := by
    let U : Matrix α α ℝ := hA.eigenvectorUnitary
    let D : Matrix α α ℝ := Matrix.diagonal hA.eigenvalues
    have hspec : A = U * D * star U := by
      have h := hA.spectral_theorem
      simpa [U, D, Unitary.conjStarAlgAut_apply] using h
    have hUU : star U * U = 1 := Unitary.coe_star_mul_self hA.eigenvectorUnitary
    have hAA : A * A = U * (D * D) * star U := by
      rw [hspec]
      calc (U * D * star U) * (U * D * star U)
          = U * D * (star U * U) * D * star U := by simp only [Matrix.mul_assoc]
        _ = U * (D * D) * star U := by rw [hUU, Matrix.mul_one]; simp only [Matrix.mul_assoc]
    rw [hAA, Matrix.trace_mul_cycle, hUU, Matrix.one_mul]
    simp only [D, Matrix.diagonal_mul_diagonal, Matrix.trace_diagonal, sq]
  exact htr1.symm.trans htr2

private lemma spectral_discriminant_bound (c p k : ℕ) (lam : ℝ)
    (hc : 2 ≤ c) (hp : 1 ≤ p) (hk : 2 * p + 1 ≤ k)
    (hineq : ((c : ℝ) * k + lam) ^ 2 ≤
      (p : ℝ) * ((c : ℝ) ^ 2 * k + (c : ℝ) * k + (k : ℝ) * lam - lam ^ 2)) :
    4 * c * (c + 1) ≤ 2 * p + 1 := by
  have hcr : (2 : ℝ) ≤ (c : ℝ) := by exact_mod_cast hc
  have hpr : (1 : ℝ) ≤ (p : ℝ) := by exact_mod_cast hp
  have hkr : 2 * (p : ℝ) + 1 ≤ (k : ℝ) := by exact_mod_cast hk
  set cr : ℝ := (c : ℝ)
  set pr : ℝ := (p : ℝ)
  set kr : ℝ := (k : ℝ)
  set Q : ℝ := pr * (cr ^ 2 * kr + cr * kr + kr * lam - lam ^ 2) - (cr * kr + lam) ^ 2
  have hQ : 0 ≤ Q := by dsimp [Q]; linarith
  have hident : 4 * (pr + 1) * Q + (2 * (pr + 1) * lam - kr * (pr - 2 * cr)) ^ 2 =
      pr * kr * (kr * (pr - 4 * cr * (cr + 1)) + 4 * (pr + 1) * cr * (cr + 1)) := by
    dsimp [Q]; ring
  have hnonneg : 0 ≤ pr * kr * (kr * (pr - 4 * cr * (cr + 1)) + 4 * (pr + 1) * cr * (cr + 1)) := by
    rw [← hident]
    have h1 : 0 ≤ 4 * (pr + 1) * Q := mul_nonneg (by linarith) hQ
    have h2 : 0 ≤ (2 * (pr + 1) * lam - kr * (pr - 2 * cr)) ^ 2 := sq_nonneg _
    linarith
  have hpk_pos : 0 < pr * kr := mul_pos (by linarith) (by linarith)
  have hlin : 0 ≤ kr * (pr - 4 * cr * (cr + 1)) + 4 * (pr + 1) * cr * (cr + 1) :=
    nonneg_of_mul_nonneg_right hnonneg hpk_pos
  have hA : 4 * cr * (cr + 1) ≤ 2 * pr + 1 := by
    by_cases hbig : 4 * cr * (cr + 1) ≤ pr
    · linarith
    · push Not at hbig
      have hmul : (2 * pr + 1) * (4 * cr * (cr + 1) - pr) ≤ kr * (4 * cr * (cr + 1) - pr) :=
        mul_le_mul_of_nonneg_right hkr (by linarith)
      have hstep : kr * (4 * cr * (cr + 1) - pr) ≤ 4 * (pr + 1) * cr * (cr + 1) := by linarith
      have hcomb : (2 * pr + 1) * (4 * cr * (cr + 1) - pr) ≤ 4 * (pr + 1) * cr * (cr + 1) :=
        hmul.trans hstep
      have hfact : pr * (4 * cr * (cr + 1) - (2 * pr + 1)) ≤ 0 := by linarith
      have hle0 : 4 * cr * (cr + 1) - (2 * pr + 1) ≤ 0 :=
        nonpos_of_mul_nonpos_right hfact (by linarith)
      linarith
  have hA_nat : ((4 * c * (c + 1) : ℕ) : ℝ) ≤ ((2 * p + 1 : ℕ) : ℝ) := by
    push_cast
    linarith
  exact_mod_cast hA_nat

private lemma component_M_identities {n r : ℕ} (hr : 3 ≤ r) (C : Finset (Finset (Fin n)))
    (hsize : ∀ A ∈ C, r ≤ A.card) :
    let hM := M_mat_isHermitian C
    let W₁ : ℝ := ∑ A : C, ∑ B : C,
      if A ≠ B ∧ Disjoint A.1 B.1 then
        1 / (Real.sqrt ((A.1.card : ℝ) - 1) * Real.sqrt ((B.1.card : ℝ) - 1))
      else 0
    let W₂ : ℝ := ∑ A : C, ∑ B : C,
      if A ≠ B ∧ Disjoint A.1 B.1 then
        1 / (((A.1.card : ℝ) - 1) * ((B.1.card : ℝ) - 1))
      else 0
    (∑ j : C, hM.eigenvalues j = (C.card : ℝ)) ∧
    (∑ j : C, (hM.eigenvalues j) ^ 2 = (C.card : ℝ) + W₂) ∧
    (dotProduct (fun _ : C => (1 : ℝ)) (M_mat C *ᵥ fun _ : C => (1 : ℝ)) = (C.card : ℝ) - W₁) ∧
    (((r - 1 : ℕ) : ℝ) * W₂ ≤ W₁) := by
  intro hM W₁ W₂
  have hd_ge : ∀ A : C, ((r - 1 : ℕ) : ℝ) ≤ (A.1.card : ℝ) - 1 := by
    intro A
    have h1 : r ≤ A.1.card := hsize A.1 A.2
    have h2 : (r : ℝ) ≤ (A.1.card : ℝ) := by exact_mod_cast h1
    rw [Nat.cast_sub (by omega : 1 ≤ r)]; simp; linarith
  have hd_pos : ∀ A : C, 0 < (A.1.card : ℝ) - 1 := by
    intro A
    have h1 := hd_ge A
    have h2 : (2 : ℝ) ≤ ((r - 1 : ℕ) : ℝ) := by exact_mod_cast (show 2 ≤ r - 1 by omega)
    linarith
  have hdiag1 : ∀ A : C, M_mat C A A = 1 := by
    intro A
    dsimp [M_mat, S_mat]
    rw [if_pos rfl, Real.mul_self_sqrt (hd_pos A).le, div_self (hd_pos A).ne']
  refine ⟨?_, ?_, ?_, ?_⟩
  · have htr : Matrix.trace (M_mat C) = ∑ j : C, hM.eigenvalues j := by
      simpa using hM.trace_eq_sum_eigenvalues
    rw [← htr]
    simp only [Matrix.trace, Matrix.diag, hdiag1, Finset.sum_const, nsmul_eq_mul, mul_one,
      zz20, zz23]
  · rw [← hermitian_sum_sq_entries_eq_sum_sq_eigs hM]
    have hterm : ∀ A B : C, (M_mat C A B) ^ 2 = (if A = B then (1 : ℝ) else 0) +
        (if A ≠ B ∧ Disjoint A.1 B.1 then
          1 / (((A.1.card : ℝ) - 1) * ((B.1.card : ℝ) - 1))
        else 0) := by
      intro A B
      by_cases hAB : A = B
      · subst hAB; rw [hdiag1 A]; simp
      · rw [if_neg hAB, zero_add]
        dsimp [M_mat, S_mat]
        rw [if_neg hAB]
        by_cases hd : Disjoint A.1 B.1
        · rw [if_pos hd, if_pos ⟨hAB, hd⟩]
          simp only [div_pow, neg_sq, one_pow, mul_pow,
            Real.sq_sqrt (hd_pos A).le, Real.sq_sqrt (hd_pos B).le]
        · rw [if_neg hd, if_neg (fun h => hd h.2)]
          simp
    simp_rw [hterm, Finset.sum_add_distrib, Finset.sum_ite_eq, zz2, ite_true,
      Finset.sum_const, nsmul_eq_mul, mul_one, zz20, zz23]
    rfl
  · have hterm : ∀ A B : C, M_mat C A B = (if A = B then (1 : ℝ) else 0) -
        (if A ≠ B ∧ Disjoint A.1 B.1 then
          1 / (Real.sqrt ((A.1.card : ℝ) - 1) * Real.sqrt ((B.1.card : ℝ) - 1))
        else 0) := by
      intro A B
      by_cases hAB : A = B
      · subst hAB; rw [hdiag1 A]; simp
      · rw [if_neg hAB, zero_sub]
        dsimp [M_mat, S_mat]
        rw [if_neg hAB]
        by_cases hd : Disjoint A.1 B.1
        · rw [if_pos hd, if_pos ⟨hAB, hd⟩, neg_div]
        · rw [if_neg hd, if_neg (fun h => hd h.2)]
          simp
    simp only [dotProduct, Matrix.mulVec, one_mul, mul_one, hterm, Finset.sum_sub_distrib,
      Finset.sum_ite_eq, zz2, ite_true, Finset.sum_const, nsmul_eq_mul,
      zz20, zz23]
    rfl
  · dsimp [W₁, W₂]
    rw [Finset.mul_sum]
    refine zz8 fun A _ => ?_
    rw [Finset.mul_sum]
    refine zz8 fun B _ => ?_
    by_cases h : A ≠ B ∧ Disjoint A.1 B.1
    · rw [if_pos h, if_pos h]
      have hc_pos : (0 : ℝ) < ((r - 1 : ℕ) : ℝ) := by exact_mod_cast (show 0 < r - 1 by omega)
      set cr : ℝ := ((r - 1 : ℕ) : ℝ)
      have hAc : cr ≤ (A.1.card : ℝ) - 1 := hd_ge A
      have hBc : cr ≤ (B.1.card : ℝ) - 1 := hd_ge B
      have hsA : 0 < Real.sqrt ((A.1.card : ℝ) - 1) := Real.sqrt_pos.mpr (hd_pos A)
      have hsB : 0 < Real.sqrt ((B.1.card : ℝ) - 1) := Real.sqrt_pos.mpr (hd_pos B)
      have hs_pos : 0 < Real.sqrt ((A.1.card : ℝ) - 1) * Real.sqrt ((B.1.card : ℝ) - 1) :=
        mul_pos hsA hsB
      have hprod_ge : cr ≤ Real.sqrt ((A.1.card : ℝ) - 1) * Real.sqrt ((B.1.card : ℝ) - 1) := by
        have hsq : cr ^ 2 ≤ ((A.1.card : ℝ) - 1) * ((B.1.card : ℝ) - 1) := by nlinarith
        have hsr := Real.sqrt_le_sqrt hsq
        rw [Real.sqrt_sq hc_pos.le, Real.sqrt_mul (hd_pos A).le] at hsr
        exact hsr
      have hden : ((A.1.card : ℝ) - 1) * ((B.1.card : ℝ) - 1) =
          (Real.sqrt ((A.1.card : ℝ) - 1) * Real.sqrt ((B.1.card : ℝ) - 1)) ^ 2 := by
        rw [mul_pow, Real.sq_sqrt (hd_pos A).le, Real.sq_sqrt (hd_pos B).le]
      rw [hden, mul_one_div, div_le_div_iff₀ (sq_pos_of_pos hs_pos) hs_pos]
      nlinarith
    · rw [if_neg h, if_neg h, mul_zero]

private lemma case0_pos_ge {n r : ℕ} (hr : 3 ≤ r) (C : Finset (Finset (Fin n)))
    (hCne : C.Nonempty) (hsize : ∀ A ∈ C, r ≤ A.card)
    (heig_ge0 : ∀ j : C, 0 ≤ (M_mat_isHermitian C).eigenvalues j) :
    (C.card + 1) / 2 ≤ (zz14.filter (fun j : C => 0 < (M_mat_isHermitian C).eigenvalues j)).card := by
  set hM := M_mat_isHermitian C
  set posSet : Finset C := zz14.filter (fun j : C => 0 < hM.eigenvalues j)
  obtain ⟨htr1_all, htr2_all, h1M1, hW2_le⟩ := component_M_identities hr C hsize
  set W₁ : ℝ := ∑ A : C, ∑ B : C,
    if A ≠ B ∧ Disjoint A.1 B.1 then
      1 / (Real.sqrt ((A.1.card : ℝ) - 1) * Real.sqrt ((B.1.card : ℝ) - 1))
    else 0
  set W₂ : ℝ := ∑ A : C, ∑ B : C,
    if A ≠ B ∧ Disjoint A.1 B.1 then
      1 / (((A.1.card : ℝ) - 1) * ((B.1.card : ℝ) - 1))
    else 0
  have hray : 0 ≤ (C.card : ℝ) - W₁ := by
    rw [← h1M1]
    have h := hermitian_quad_ge_of_eigs_ge hM heig_ge0 (fun _ : C => (1 : ℝ))
    simpa using h
  have h2W2 : 2 * W₂ ≤ W₁ := by
    have hcr2 : (2 : ℝ) ≤ ((r - 1 : ℕ) : ℝ) := by exact_mod_cast (show 2 ≤ r - 1 by omega)
    have hW2_nn : 0 ≤ W₂ := Finset.sum_nonneg fun A _ => Finset.sum_nonneg fun B _ => by
      split_ifs
      · have hA : (1 : ℝ) ≤ (A.1.card : ℝ) := by exact_mod_cast (show 1 ≤ A.1.card by have := hsize A.1 A.2; omega)
        have hB : (1 : ℝ) ≤ (B.1.card : ℝ) := by exact_mod_cast (show 1 ≤ B.1.card by have := hsize B.1 B.2; omega)
        exact div_nonneg zero_le_one (mul_nonneg (by linarith) (by linarith))
      · exact le_rfl
    nlinarith
  have htr1 : ∑ j ∈ posSet, hM.eigenvalues j = (C.card : ℝ) := by
    rw [← htr1_all]
    refine Finset.sum_subset (zz19 _) fun j _ hjn => ?_
    simp only [posSet, zz0, zz2, true_and, not_lt] at hjn
    linarith [heig_ge0 j]
  have htr2 : ∑ j ∈ posSet, (hM.eigenvalues j) ^ 2 = (C.card : ℝ) + W₂ := by
    rw [← htr2_all]
    refine Finset.sum_subset (zz19 _) fun j _ hjn => ?_
    simp only [posSet, zz0, zz2, true_and, not_lt] at hjn
    have h0 : hM.eigenvalues j = 0 := le_antisymm hjn (heig_ge0 j)
    simp [h0]
  have hcs := sq_sum_le_card_mul_sum_sq posSet hM.eigenvalues
  rw [htr1, htr2] at hcs
  have hk_pos : (0 : ℝ) < (C.card : ℝ) := by exact_mod_cast Finset.card_pos.mpr hCne
  have h32 : 2 * (C.card : ℝ) ≤ 3 * (posSet.card : ℝ) := by nlinarith
  have h32_nat : 2 * C.card ≤ 3 * posSet.card := by exact_mod_cast h32
  have hk1 : 1 ≤ C.card := Finset.card_pos.mpr hCne
  omega

private lemma case1_disc_ge {n r : ℕ} (hr : 3 ≤ r) (C : Finset (Finset (Fin n)))
    (hsize : ∀ A ∈ C, r ≤ A.card)
    (j₀ : C)
    (hj₀_neg : (M_mat_isHermitian C).eigenvalues j₀ < 0)
    (hother_nn : ∀ j : C, j ≠ j₀ → 0 ≤ (M_mat_isHermitian C).eigenvalues j)
    (hk_ge : 2 * (zz14.filter (fun j : C => 0 < (M_mat_isHermitian C).eigenvalues j)).card + 1 ≤ C.card) :
    2 * r * r - 2 * r ≤ (zz14.filter (fun j : C => 0 < (M_mat_isHermitian C).eigenvalues j)).card := by
  set hM := M_mat_isHermitian C
  set posSet : Finset C := zz14.filter (fun j : C => 0 < hM.eigenvalues j)
  set p : ℕ := posSet.card
  set k : ℕ := C.card
  set μ₁ : ℝ := -hM.eigenvalues j₀
  have hμ₁_pos : 0 < μ₁ := by dsimp [μ₁]; linarith
  obtain ⟨htr1_all, htr2_all, h1M1, hW2_le⟩ := component_M_identities hr C hsize
  set W₁ : ℝ := ∑ A : C, ∑ B : C,
    if A ≠ B ∧ Disjoint A.1 B.1 then
      1 / (Real.sqrt ((A.1.card : ℝ) - 1) * Real.sqrt ((B.1.card : ℝ) - 1))
    else 0
  set W₂ : ℝ := ∑ A : C, ∑ B : C,
    if A ≠ B ∧ Disjoint A.1 B.1 then
      1 / (((A.1.card : ℝ) - 1) * ((B.1.card : ℝ) - 1))
    else 0
  have heig_ge : ∀ j : C, -μ₁ ≤ hM.eigenvalues j := by
    intro j
    by_cases hj : j = j₀
    · subst hj; dsimp [μ₁]; linarith
    · linarith [hother_nn j hj]
  have hray : -μ₁ * (k : ℝ) ≤ (k : ℝ) - W₁ := by
    rw [← h1M1]
    have h := hermitian_quad_ge_of_eigs_ge hM heig_ge (fun _ : C => (1 : ℝ))
    have h11 : dotProduct (fun _ : C => (1 : ℝ)) (fun _ : C => (1 : ℝ)) = (k : ℝ) := by
      simp [dotProduct, k]
    rwa [h11] at h
  have hW1_le : W₁ ≤ (k : ℝ) + (k : ℝ) * μ₁ := by linarith
  have hpos_sub : posSet ⊆ zz14.erase j₀ := by
    intro j hj
    refine zz4.mpr ⟨fun hEq => ?_, zz2 j⟩
    subst hEq
    have := (zz0.mp hj).2
    linarith
  have htr1 : ∑ j ∈ posSet, hM.eigenvalues j = (k : ℝ) + μ₁ := by
    have hsplit : ∑ j : C, hM.eigenvalues j =
        hM.eigenvalues j₀ + ∑ j ∈ zz14.erase j₀, hM.eigenvalues j :=
      (zz15 zz14 hM.eigenvalues (zz2 j₀)).symm
    have heq : ∑ j ∈ zz14.erase j₀, hM.eigenvalues j = ∑ j ∈ posSet, hM.eigenvalues j := by
      symm
      refine Finset.sum_subset hpos_sub fun j hj hjn => ?_
      have hne : j ≠ j₀ := (zz4.mp hj).1
      simp only [posSet, zz0, zz2, true_and, not_lt] at hjn
      linarith [hother_nn j hne]
    rw [heq] at hsplit
    dsimp [μ₁]; linarith
  have htr2 : ∑ j ∈ posSet, (hM.eigenvalues j) ^ 2 = (k : ℝ) + W₂ - μ₁ ^ 2 := by
    have hsplit : ∑ j : C, (hM.eigenvalues j) ^ 2 =
        (hM.eigenvalues j₀) ^ 2 + ∑ j ∈ zz14.erase j₀, (hM.eigenvalues j) ^ 2 :=
      (zz15 zz14 (fun j => (hM.eigenvalues j) ^ 2) (zz2 j₀)).symm
    have heq : ∑ j ∈ zz14.erase j₀, (hM.eigenvalues j) ^ 2 =
        ∑ j ∈ posSet, (hM.eigenvalues j) ^ 2 := by
      symm
      refine Finset.sum_subset hpos_sub fun j hj hjn => ?_
      have hne : j ≠ j₀ := (zz4.mp hj).1
      simp only [posSet, zz0, zz2, true_and, not_lt] at hjn
      have h0 : hM.eigenvalues j = 0 := le_antisymm hjn (hother_nn j hne)
      simp [h0]
    rw [heq] at hsplit
    have hsq : (hM.eigenvalues j₀) ^ 2 = μ₁ ^ 2 := by dsimp [μ₁]; ring
    linarith
  have hp_ge1 : 1 ≤ p := by
    by_contra hp0
    have hpe : posSet = ∅ := Finset.card_eq_zero.mp (by omega)
    rw [hpe, Finset.sum_empty] at htr1
    have hk_nn : (0 : ℝ) ≤ (k : ℝ) := Nat.cast_nonneg k
    linarith
  have hcs := sq_sum_le_card_mul_sum_sq posSet hM.eigenvalues
  rw [htr1, htr2] at hcs
  let c_nat : ℕ := r - 1
  have hc_ge2 : 2 ≤ c_nat := by omega
  let lam : ℝ := (c_nat : ℝ) * μ₁
  have hineq : ((c_nat : ℝ) * k + lam) ^ 2 ≤
      (p : ℝ) * ((c_nat : ℝ) ^ 2 * k + (c_nat : ℝ) * k + (k : ℝ) * lam - lam ^ 2) := by
    have hc_pos : (0 : ℝ) < (c_nat : ℝ) := by exact_mod_cast (show 0 < c_nat by omega)
    have hcs_mul : (c_nat : ℝ) ^ 2 * ((k : ℝ) + μ₁) ^ 2 ≤
        (c_nat : ℝ) ^ 2 * ((p : ℝ) * ((k : ℝ) + W₂ - μ₁ ^ 2)) :=
      mul_le_mul_of_nonneg_left hcs (sq_nonneg _)
    have hw_bound : (c_nat : ℝ) ^ 2 * W₂ ≤ (c_nat : ℝ) * (k : ℝ) + (k : ℝ) * lam := by
      have h1 : (c_nat : ℝ) * ((c_nat : ℝ) * W₂) ≤ (c_nat : ℝ) * W₁ :=
        mul_le_mul_of_nonneg_left hW2_le hc_pos.le
      have h2 : (c_nat : ℝ) * W₁ ≤ (c_nat : ℝ) * ((k : ℝ) + (k : ℝ) * μ₁) :=
        mul_le_mul_of_nonneg_left hW1_le hc_pos.le
      dsimp [lam]; nlinarith
    have hp_nn : (0 : ℝ) ≤ (p : ℝ) := Nat.cast_nonneg p
    have hlhs : ((c_nat : ℝ) * k + lam) ^ 2 = (c_nat : ℝ) ^ 2 * ((k : ℝ) + μ₁) ^ 2 := by
      dsimp [lam]; ring
    have hrhs_diff :
        (p : ℝ) * ((c_nat : ℝ) ^ 2 * k + (c_nat : ℝ) * k + (k : ℝ) * lam - lam ^ 2) -
        (c_nat : ℝ) ^ 2 * ((p : ℝ) * ((k : ℝ) + W₂ - μ₁ ^ 2)) =
        (p : ℝ) * ((c_nat : ℝ) * (k : ℝ) + (k : ℝ) * lam - (c_nat : ℝ) ^ 2 * W₂) := by
      dsimp [lam]; ring
    nlinarith
  have hdisc := spectral_discriminant_bound c_nat p k lam hc_ge2 hp_ge1 hk_ge hineq
  have hc_eq : c_nat + 1 = r := by dsimp [c_nat]; omega
  rw [hc_eq] at hdisc
  have h2rr : 2 * r ≤ 2 * r * r := by nlinarith only [hr]
  have h4eq : 4 * (r - 1) * r = 2 * (2 * r * r - 2 * r) := by
    zify [h2rr, (show 1 ≤ r by omega)]; ring
  dsimp [c_nat] at hdisc
  omega

private lemma gram_identity {n : ℕ} {K : Finset (Finset (Fin n))}
    (hlin : ∀ A ∈ K, ∀ B ∈ K, A ≠ B → (A ∩ B).card ≤ 1)
    {m : ℕ} (V : Fin m → Finset (Finset (Fin n)))
    (hVK : ∀ c, ∀ A ∈ V c, A ∈ K)
    (hV_disj : ∀ c₁ c₂, c₁ ≠ c₂ → Disjoint (V c₁) (V c₂))
    (hV_meet : ∀ c₁ c₂, c₁ ≠ c₂ → ∀ A ∈ V c₁, ∀ B ∈ V c₂, ¬ Disjoint A B)
    (x : (c : Fin m) → V c → ℝ) :
    ∑ i : Fin n, (∑ c : Fin m, ∑ A : V c, x c A * (if i ∈ A.1 then 1 else 0)) ^ 2 =
      (∑ c : Fin m, ∑ A : V c, x c A) ^ 2 +
        ∑ c : Fin m, dotProduct (x c) (S_mat (V c) *ᵥ x c) := by
  have hinter_eq : ∀ (c₁ : Fin m) (A : V c₁) (c₂ : Fin m) (B : V c₂),
      (∑ i : Fin n, (if i ∈ A.1 then (1 : ℝ) else 0) * (if i ∈ B.1 then (1 : ℝ) else 0)) =
        1 + (if h : c₁ = c₂ then S_mat (V c₁) A (h ▸ B) else 0) := by
    intro c₁ A c₂ B
    have hcard_inter :
        (∑ i : Fin n, (if i ∈ A.1 then (1 : ℝ) else 0) * (if i ∈ B.1 then (1 : ℝ) else 0)) =
          ((A.1 ∩ B.1).card : ℝ) := by
      have h1 : ∀ i : Fin n,
          (if i ∈ A.1 then (1 : ℝ) else 0) * (if i ∈ B.1 then (1 : ℝ) else 0) =
            if i ∈ A.1 ∩ B.1 then 1 else 0 := by
        intro i
        by_cases h1 : i ∈ A.1 <;> by_cases h2 : i ∈ B.1 <;> simp [h1, h2]
      simp_rw [h1, Finset.sum_boole, Finset.filter_mem_eq_inter, Finset.univ_inter]
    rw [hcard_inter]
    by_cases hc : c₁ = c₂
    · subst hc
      simp only [dif_pos rfl, S_mat]
      by_cases hAB : A = B
      · subst hAB; simp
      · simp only [hAB, ite_false]
        by_cases hd : Disjoint A.1 B.1
        · simp [hd, Finset.disjoint_iff_inter_eq_empty.mp hd]
        · simp only [hd, ite_false, add_zero]
          have hne : A.1 ≠ B.1 := fun h => hAB (Subtype.ext h)
          have hle1 : (A.1 ∩ B.1).card ≤ 1 := hlin A.1 (hVK c₁ A.1 A.2) B.1 (hVK c₁ B.1 B.2) hne
          have hge1 : 1 ≤ (A.1 ∩ B.1).card :=
            Finset.card_pos.mpr (Finset.not_disjoint_iff_nonempty_inter.mp hd)
          have h1 : (A.1 ∩ B.1).card = 1 := by omega
          simp [h1]
    · simp only [dif_neg hc, add_zero]
      have hne : A.1 ≠ B.1 := fun hEq =>
        zz17.mp (hV_disj c₁ c₂ hc) A.2 (hEq ▸ B.2)
      have hnd : ¬ Disjoint A.1 B.1 := hV_meet c₁ c₂ hc A.1 A.2 B.1 B.2
      have hle1 : (A.1 ∩ B.1).card ≤ 1 := hlin A.1 (hVK c₁ A.1 A.2) B.1 (hVK c₂ B.1 B.2) hne
      have hge1 : 1 ≤ (A.1 ∩ B.1).card :=
        Finset.card_pos.mpr (Finset.not_disjoint_iff_nonempty_inter.mp hnd)
      have h1 : (A.1 ∩ B.1).card = 1 := by omega
      simp [h1]

  let I := Σ c : Fin m, V c
  let xv (p : I) : ℝ := x p.1 p.2
  have hL : ∑ i : Fin n, (∑ c : Fin m, ∑ A : V c, x c A * (if i ∈ A.1 then 1 else 0)) ^ 2 =
      ∑ p : I, ∑ q : I, xv p * xv q *
        (∑ i : Fin n, (if i ∈ p.2.1 then (1 : ℝ) else 0) * (if i ∈ q.2.1 then (1 : ℝ) else 0)) := by
    have hflat : ∀ i : Fin n, (∑ c : Fin m, ∑ A : V c, x c A * (if i ∈ A.1 then 1 else 0)) =
        ∑ p : I, xv p * (if i ∈ p.2.1 then 1 else 0) :=
      fun i => (Fintype.sum_sigma (fun p : I => xv p * (if i ∈ p.2.1 then (1 : ℝ) else 0))).symm
    simp_rw [hflat, sq, Finset.sum_mul, Finset.mul_sum]
    rw [Finset.sum_comm]
    refine zz12 rfl fun p _ => ?_
    rw [Finset.sum_comm]
    refine zz12 rfl fun q _ => ?_
    refine zz12 rfl fun i _ => by ring
  rw [hL]
  have hinner : ∀ p q : I,
      xv p * xv q *
        (∑ i : Fin n, (if i ∈ p.2.1 then (1 : ℝ) else 0) * (if i ∈ q.2.1 then (1 : ℝ) else 0)) =
      xv p * xv q + xv p * xv q * (if h : p.1 = q.1 then S_mat (V p.1) p.2 (h ▸ q.2) else 0) := by
    intro p q
    rw [hinter_eq p.1 p.2 q.1 q.2, mul_add, mul_one]
  simp_rw [hinner, Finset.sum_add_distrib]
  congr 1
  · have hsum_flat : (∑ c : Fin m, ∑ A : V c, x c A) = ∑ p : I, xv p :=
      (Fintype.sum_sigma xv).symm
    rw [hsum_flat, sq, Finset.sum_mul]
    refine zz12 rfl fun p _ => (Finset.mul_sum _ _ _).symm
  · rw [Fintype.sum_sigma]
    refine zz12 rfl fun c₁ _ => ?_
    simp only [dotProduct, Matrix.mulVec, Finset.mul_sum]
    refine zz12 rfl fun A _ => ?_
    rw [Fintype.sum_sigma]
    have hcollapse : ∀ c₂ : Fin m,
        (∑ B : V c₂, xv ⟨c₁, A⟩ * xv ⟨c₂, B⟩ *
          (if h : c₁ = c₂ then S_mat (V c₁) A (h ▸ B) else 0)) =
          if c₂ = c₁ then ∑ B : V c₁, x c₁ A * (S_mat (V c₁) A B * x c₁ B) else 0 := by
      intro c₂
      by_cases hc : c₂ = c₁
      · subst c₂
        simp only [ite_true, ↓reduceDIte, xv]
        refine zz12 rfl fun B _ => by ring
      · have hc' : c₁ ≠ c₂ := Ne.symm hc
        rw [if_neg hc]
        refine Finset.sum_eq_zero fun B _ => ?_
        rw [dif_neg hc', mul_zero]
    rw [zz12 rfl fun c₂ _ => hcollapse c₂]
    rw [Finset.sum_ite_eq' zz14 c₁]
    simp only [zz2, ite_true]

private lemma sum_pos_eigs_le_n {n : ℕ} {K : Finset (Finset (Fin n))}
    (hlin : ∀ A ∈ K, ∀ B ∈ K, A ≠ B → (A ∩ B).card ≤ 1)
    {m : ℕ} (V : Fin m → Finset (Finset (Fin n)))
    (hVK : ∀ c, ∀ A ∈ V c, A ∈ K)
    (hV_disj : ∀ c₁ c₂, c₁ ≠ c₂ → Disjoint (V c₁) (V c₂))
    (hV_meet : ∀ c₁ c₂, c₁ ≠ c₂ → ∀ A ∈ V c₁, ∀ B ∈ V c₂, ¬ Disjoint A B) :
    ∑ c : Fin m, (zz14.filter (fun j : V c => 0 < (M_mat_isHermitian (V c)).eigenvalues j)).card ≤ n := by
  let posSet (c : Fin m) : Finset (V c) :=
    zz14.filter (fun j : V c => 0 < (M_mat_isHermitian (V c)).eigenvalues j)
  let Idx := Σ c : Fin m, {j : V c // j ∈ posSet c}
  let Tvec (idx : Idx) (i : Fin n) : ℝ :=
    ∑ A : V idx.1,
      scaleVec (V idx.1) (⇑((M_mat_isHermitian (V idx.1)).eigenvectorBasis idx.2.1)) A *
        (if i ∈ A.1 then 1 else 0)
  have hli : LinearIndependent ℝ Tvec := by
    rw [Fintype.linearIndependent_iff]
    intro g hrel
    let coeff (c : Fin m) (j : V c) : ℝ :=
      if hj : j ∈ posSet c then g ⟨c, ⟨j, hj⟩⟩ else 0
    let y (c : Fin m) : V c → ℝ :=
      ∑ j : V c, coeff c j • ⇑((M_mat_isHermitian (V c)).eigenvectorBasis j)
    let x (c : Fin m) : V c → ℝ := scaleVec (V c) (y c)
    have hinc_eq : ∀ i : Fin n,
        (∑ c : Fin m, ∑ A : V c, x c A * (if i ∈ A.1 then 1 else 0)) =
          ∑ idx : Idx, g idx * Tvec idx i := by
      intro i
      rw [Fintype.sum_sigma]
      refine zz12 rfl fun c _ => ?_
      simp_rw [Tvec, Finset.mul_sum]
      have hcomm :
          (∑ j : {j : V c // j ∈ posSet c}, ∑ A : V c,
            g ⟨c, j⟩ * (scaleVec (V c) (⇑((M_mat_isHermitian (V c)).eigenvectorBasis j.1)) A *
              (if i ∈ A.1 then 1 else 0))) =
          ∑ A : V c, ∑ j : {j : V c // j ∈ posSet c},
            g ⟨c, j⟩ * (scaleVec (V c) (⇑((M_mat_isHermitian (V c)).eigenvectorBasis j.1)) A *
              (if i ∈ A.1 then 1 else 0)) := Finset.sum_comm
      rw [hcomm]
      refine zz12 rfl fun A _ => ?_
      have hxA : x c A = ∑ j : {j : V c // j ∈ posSet c},
          g ⟨c, j⟩ * scaleVec (V c) (⇑((M_mat_isHermitian (V c)).eigenvectorBasis j.1)) A := by
        dsimp [x, scaleVec, y]
        rw [Finset.sum_apply, Finset.sum_div]
        have hsub_eq : ∑ j : V c, (coeff c j • ⇑((M_mat_isHermitian (V c)).eigenvectorBasis j)) A /
            Real.sqrt ((A.1.card : ℝ) - 1) =
            ∑ j ∈ posSet c, (coeff c j • ⇑((M_mat_isHermitian (V c)).eigenvectorBasis j)) A /
              Real.sqrt ((A.1.card : ℝ) - 1) := by
          symm
          refine Finset.sum_subset (zz19 _) fun j _ hjn => ?_
          simp [coeff, hjn]
        change (∑ j : V c, (coeff c j • ⇑((M_mat_isHermitian (V c)).eigenvectorBasis j)) A /
            Real.sqrt ((A.1.card : ℝ) - 1)) = _
        rw [hsub_eq, ← Finset.sum_coe_sort (posSet c)]
        refine zz12 rfl fun j _ => ?_
        simp only [coeff, j.2, dif_pos, Pi.smul_apply, smul_eq_mul, mul_div_assoc]
      rw [hxA, Finset.sum_mul]
      refine zz12 rfl fun j _ => by ring
    have hinc0 : ∀ i : Fin n, ∑ c : Fin m, ∑ A : V c, x c A * (if i ∈ A.1 then 1 else 0) = 0 := by
      intro i
      rw [hinc_eq i]
      simpa only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, Pi.zero_apply] using congrFun hrel i
    have hgr := gram_identity hlin V hVK hV_disj hV_meet x
    simp only [hinc0, sq, mul_zero, Finset.sum_const_zero] at hgr
    have hsum_quad : ∑ c : Fin m, dotProduct (x c) (S_mat (V c) *ᵥ x c) =
        ∑ c : Fin m, ∑ j : V c, (M_mat_isHermitian (V c)).eigenvalues j * (coeff c j) ^ 2 := by
      refine zz12 rfl fun c _ => ?_
      rw [scaleVec_quad_eq (V c) (y c)]
      exact hermitian_quad_lincomb (M_mat_isHermitian (V c)) (coeff c)
    have hterm_nn : ∀ c : Fin m, ∀ j : V c,
        0 ≤ (M_mat_isHermitian (V c)).eigenvalues j * (coeff c j) ^ 2 := by
      intro c j
      by_cases hj : j ∈ posSet c
      · exact mul_nonneg ((zz0.mp hj).2).le (sq_nonneg _)
      · simp [coeff, hj]
    have hsum0 : ∑ c : Fin m, ∑ j : V c, (M_mat_isHermitian (V c)).eigenvalues j * (coeff c j) ^ 2 = 0 := by
      have hnn : 0 ≤ ∑ c : Fin m, ∑ j : V c, (M_mat_isHermitian (V c)).eigenvalues j * (coeff c j) ^ 2 :=
        Finset.sum_nonneg fun c _ => Finset.sum_nonneg fun j _ => hterm_nn c j
      have hsq : 0 ≤ (∑ c : Fin m, ∑ A : V c, x c A) * (∑ c : Fin m, ∑ A : V c, x c A) :=
        mul_self_nonneg _
      rw [hsum_quad] at hgr
      linarith
    intro idx
    rcases idx with ⟨c, ⟨j, hj⟩⟩
    have hc0 : ∑ j' : V c, (M_mat_isHermitian (V c)).eigenvalues j' * (coeff c j') ^ 2 = 0 :=
      (Finset.sum_eq_zero_iff_of_nonneg fun c' _ =>
        Finset.sum_nonneg fun j' _ => hterm_nn c' j').mp hsum0 c (zz2 c)
    have hj0 : (M_mat_isHermitian (V c)).eigenvalues j * (coeff c j) ^ 2 = 0 :=
      (Finset.sum_eq_zero_iff_of_nonneg fun j' _ => hterm_nn c j').mp hc0 j (zz2 j)
    have heig : 0 < (M_mat_isHermitian (V c)).eigenvalues j := (zz0.mp hj).2
    have hcj0 : coeff c j = 0 := sq_eq_zero_iff.mp ((mul_eq_zero.mp hj0).resolve_left heig.ne')
    simpa [coeff, hj] using hcj0
  have hcard := hli.fintype_card_le_finrank
  simpa only [Idx, Fintype.card_sigma, zz23, Module.finrank_fin_fun] using hcard

private lemma sum_neg_eigs_le_one {n : ℕ} {K : Finset (Finset (Fin n))}
    (hlin : ∀ A ∈ K, ∀ B ∈ K, A ≠ B → (A ∩ B).card ≤ 1)
    {m : ℕ} (V : Fin m → Finset (Finset (Fin n)))
    (hVK : ∀ c, ∀ A ∈ V c, A ∈ K)
    (hV_disj : ∀ c₁ c₂, c₁ ≠ c₂ → Disjoint (V c₁) (V c₂))
    (hV_meet : ∀ c₁ c₂, c₁ ≠ c₂ → ∀ A ∈ V c₁, ∀ B ∈ V c₂, ¬ Disjoint A B) :
    ∑ c : Fin m, (zz14.filter (fun j : V c => (M_mat_isHermitian (V c)).eigenvalues j < 0)).card ≤ 1 := by
  let negSet (c : Fin m) : Finset (V c) :=
    zz14.filter (fun j : V c => (M_mat_isHermitian (V c)).eigenvalues j < 0)
  have hpsd : ∀ x : (c : Fin m) → V c → ℝ,
      0 ≤ (∑ c : Fin m, ∑ A : V c, x c A) ^ 2 +
            ∑ c : Fin m, dotProduct (x c) (S_mat (V c) *ᵥ x c) := by
    intro x
    rw [← gram_identity hlin V hVK hV_disj hV_meet x]
    exact Finset.sum_nonneg fun _ _ => sq_nonneg _
  by_contra hgt1
  push Not at hgt1
  let NegIdx := Σ c : Fin m, {j : V c // j ∈ negSet c}
  have hcard_gt : 1 < Fintype.card NegIdx := by
    have hEq : Fintype.card NegIdx = ∑ c : Fin m, (negSet c).card := by
      simp [NegIdx, Fintype.card_sigma, zz23]
    rw [hEq]
    exact hgt1
  obtain ⟨idx₁, idx₂, hne⟩ := Fintype.exists_pair_of_one_lt_card hcard_gt
  rcases idx₁ with ⟨c₁, ⟨j₁, hj₁⟩⟩
  rcases idx₂ with ⟨c₂, ⟨j₂, hj₂⟩⟩
  have hlam₁ : (M_mat_isHermitian (V c₁)).eigenvalues j₁ < 0 := (zz0.mp hj₁).2
  have hlam₂ : (M_mat_isHermitian (V c₂)).eigenvalues j₂ < 0 := (zz0.mp hj₂).2
  let v₁ : V c₁ → ℝ := scaleVec (V c₁) (⇑((M_mat_isHermitian (V c₁)).eigenvectorBasis j₁))
  let v₂ : V c₂ → ℝ := scaleVec (V c₂) (⇑((M_mat_isHermitian (V c₂)).eigenvectorBasis j₂))
  let s₁ : ℝ := ∑ A : V c₁, v₁ A
  let s₂ : ℝ := ∑ A : V c₂, v₂ A

  have hex_ab : ∃ α β : ℝ, (α ≠ 0 ∨ β ≠ 0) ∧ α * s₁ + β * s₂ = 0 := by
    by_cases hs : s₁ = 0 ∧ s₂ = 0
    · exact ⟨1, 0, Or.inl one_ne_zero, by simp [hs.1, hs.2]⟩
    · refine ⟨s₂, -s₁, ?_, by ring⟩
      by_contra hboth
      push Not at hboth
      exact hs ⟨by linarith, hboth.1⟩
  obtain ⟨α, β, hab, hzero⟩ := hex_ab
  by_cases hc : c₁ = c₂
  · subst hc
    have hjne : j₁ ≠ j₂ := by
      intro hEq; subst hEq; exact hne rfl
    let coeff : V c₁ → ℝ := fun j => (if j = j₁ then α else 0) + (if j = j₂ then β else 0)
    let x : (c : Fin m) → V c → ℝ := fun c =>
      if h : c = c₁ then h ▸ scaleVec (V c₁) (∑ j : V c₁, coeff j • ⇑((M_mat_isHermitian (V c₁)).eigenvectorBasis j)) else 0
    have hvec_eq : scaleVec (V c₁) (∑ j : V c₁, coeff j • ⇑((M_mat_isHermitian (V c₁)).eigenvectorBasis j)) =
        fun A => α * v₁ A + β * v₂ A := by
      ext A
      dsimp [scaleVec, v₁, v₂, coeff]
      rw [Finset.sum_apply]
      simp only [Pi.smul_apply, smul_eq_mul, add_mul, ite_mul, zero_mul,
        Finset.sum_add_distrib, Finset.sum_ite_eq', ite_true, Finset.mem_attach]
      ring
    have hx_sum : ∑ c : Fin m, ∑ A : V c, x c A = 0 := by
      rw [Finset.sum_eq_single c₁ (fun c _ hnc => by simp [x, hnc]) (fun h => (h (zz2 _)).elim)]
      simp only [x, dif_pos rfl, hvec_eq, Finset.sum_add_distrib, ← Finset.mul_sum]
      exact hzero
    have hx_quad : ∑ c : Fin m, dotProduct (x c) (S_mat (V c) *ᵥ x c) < 0 := by
      rw [Finset.sum_eq_single c₁ (fun c _ hnc => by simp [x, hnc]) (fun h => (h (zz2 _)).elim)]
      simp only [x, dif_pos rfl]
      rw [scaleVec_quad_eq, hermitian_quad_lincomb]
      have hterm : ∀ j : V c₁, (M_mat_isHermitian (V c₁)).eigenvalues j * (coeff j) ^ 2 =
          (if j = j₁ then (M_mat_isHermitian (V c₁)).eigenvalues j₁ * α ^ 2 else 0) +
          (if j = j₂ then (M_mat_isHermitian (V c₁)).eigenvalues j₂ * β ^ 2 else 0) := by
        intro j
        by_cases h1 : j = j₁
        · subst h1; simp [coeff, hjne]
        · by_cases h2 : j = j₂
          · subst h2; simp [coeff, h1]
          · simp [coeff, h1, h2]
      simp_rw [hterm, Finset.sum_add_distrib, Finset.sum_ite_eq', zz2, ite_true]
      rcases hab with ha | hb
      · have h1 := mul_neg_of_neg_of_pos hlam₁ (sq_pos_of_ne_zero ha)
        have h2 := mul_nonpos_of_nonpos_of_nonneg hlam₂.le (sq_nonneg β)
        linarith
      · have h1 := mul_nonpos_of_nonpos_of_nonneg hlam₁.le (sq_nonneg α)
        have h2 := mul_neg_of_neg_of_pos hlam₂ (sq_pos_of_ne_zero hb)
        linarith
    have hbad := hpsd x
    rw [hx_sum] at hbad
    linarith
  ·
    let x : (c : Fin m) → V c → ℝ := fun c =>
      if h1 : c = c₁ then h1 ▸ (α • v₁)
      else if h2 : c = c₂ then h2 ▸ (β • v₂)
      else 0
    have hx_sum : ∑ c : Fin m, ∑ A : V c, x c A = 0 := by
      have hterm : ∀ c : Fin m, (∑ A : V c, x c A) =
          (if c = c₁ then α * s₁ else 0) + (if c = c₂ then β * s₂ else 0) := by
        intro c
        by_cases h1 : c = c₁
        · subst h1; simp [x, hc, s₁, ← Finset.mul_sum]
        · by_cases h2 : c = c₂
          · subst h2; simp [x, h1, s₂, ← Finset.mul_sum]
          · simp [x, h1, h2]
      simp_rw [hterm, Finset.sum_add_distrib, Finset.sum_ite_eq', zz2, ite_true]
      exact hzero
    have hquad_v : ∀ (c : Fin m) (j : V c),
        dotProduct (scaleVec (V c) (⇑((M_mat_isHermitian (V c)).eigenvectorBasis j)))
          (S_mat (V c) *ᵥ scaleVec (V c) (⇑((M_mat_isHermitian (V c)).eigenvectorBasis j))) =
        (M_mat_isHermitian (V c)).eigenvalues j := by
      intro c j
      rw [scaleVec_quad_eq, (M_mat_isHermitian (V c)).mulVec_eigenvectorBasis j,
        dotProduct_smul, eigvec_ortho (M_mat_isHermitian (V c)) j j]
      simp
    have hx_quad : ∑ c : Fin m, dotProduct (x c) (S_mat (V c) *ᵥ x c) < 0 := by
      have hterm : ∀ c : Fin m, dotProduct (x c) (S_mat (V c) *ᵥ x c) =
          (if c = c₁ then (M_mat_isHermitian (V c₁)).eigenvalues j₁ * α ^ 2 else 0) +
          (if c = c₂ then (M_mat_isHermitian (V c₂)).eigenvalues j₂ * β ^ 2 else 0) := by
        intro c
        by_cases h1 : c = c₁
        · subst c
          simp only [ite_true, if_neg hc, add_zero, x, dif_pos rfl]
          rw [Matrix.mulVec_smul, smul_dotProduct, dotProduct_smul, hquad_v c₁ j₁]
          simp only [smul_eq_mul]; ring
        · by_cases h2 : c = c₂
          · subst c
            simp only [if_neg h1, ite_true, zero_add, x, dif_neg h1, ↓reduceDIte]
            rw [Matrix.mulVec_smul, smul_dotProduct, dotProduct_smul, hquad_v c₂ j₂]
            simp only [smul_eq_mul]; ring
          · simp [x, h1, h2]
      simp_rw [hterm, Finset.sum_add_distrib, Finset.sum_ite_eq', zz2, ite_true]
      rcases hab with ha | hb
      · have h1 := mul_neg_of_neg_of_pos hlam₁ (sq_pos_of_ne_zero ha)
        have h2 := mul_nonpos_of_nonpos_of_nonneg hlam₂.le (sq_nonneg β)
        linarith
      · have h1 := mul_nonpos_of_nonpos_of_nonneg hlam₁.le (sq_nonneg α)
        have h2 := mul_neg_of_neg_of_pos hlam₂ (sq_pos_of_ne_zero hb)
        linarith
    have hbad := hpsd x
    rw [hx_sum] at hbad
    linarith

private lemma other_component_strictly_pos {n r : ℕ} (hr : 3 ≤ r) {K : Finset (Finset (Fin n))}
    (hsize : ∀ A ∈ K, r ≤ A.card)
    (hlin : ∀ A ∈ K, ∀ B ∈ K, A ≠ B → (A ∩ B).card ≤ 1)
    {m : ℕ} (V : Fin m → Finset (Finset (Fin n)))
    (hVK : ∀ c, ∀ A ∈ V c, A ∈ K)
    (hV_disj : ∀ c₁ c₂, c₁ ≠ c₂ → Disjoint (V c₁) (V c₂))
    (hV_meet : ∀ c₁ c₂, c₁ ≠ c₂ → ∀ A ∈ V c₁, ∀ B ∈ V c₂, ¬ Disjoint A B)
    (c₀ : Fin m) (j₀ : V c₀)
    (hj₀_neg : (M_mat_isHermitian (V c₀)).eigenvalues j₀ < 0)
    (c : Fin m) (hcne : c ≠ c₀)
    (hc_nn : ∀ j : V c, 0 ≤ (M_mat_isHermitian (V c)).eigenvalues j) :
    ∀ j : V c, 0 < (M_mat_isHermitian (V c)).eigenvalues j := by
  have hd_pos : ∀ (c' : Fin m) (A : V c'), 0 < (A.1.card : ℝ) - 1 := by
    intro c' A
    have h1 : (r : ℝ) ≤ (A.1.card : ℝ) := by exact_mod_cast hsize A.1 (hVK c' A.1 A.2)
    have h2 : (3 : ℝ) ≤ (r : ℝ) := by exact_mod_cast hr
    linarith
  have hpsd : ∀ x : (c' : Fin m) → V c' → ℝ,
      0 ≤ (∑ c' : Fin m, ∑ A : V c', x c' A) ^ 2 +
            ∑ c' : Fin m, dotProduct (x c') (S_mat (V c') *ᵥ x c') := by
    intro x
    rw [← gram_identity hlin V hVK hV_disj hV_meet x]
    exact Finset.sum_nonneg fun _ _ => sq_nonneg _
  intro j
  by_contra hle0
  push Not at hle0
  have heq0 : (M_mat_isHermitian (V c)).eigenvalues j = 0 := le_antisymm hle0 (hc_nn j)
  let z : V c → ℝ := scaleVec (V c) (⇑((M_mat_isHermitian (V c)).eigenvectorBasis j))
  let w : V c₀ → ℝ := scaleVec (V c₀) (⇑((M_mat_isHermitian (V c₀)).eigenvectorBasis j₀))
  let az : V c → ℝ := fun A => |z A|
  let aw : V c₀ → ℝ := fun A => |w A|
  have hz_quad : dotProduct z (S_mat (V c) *ᵥ z) = 0 := by
    rw [scaleVec_quad_eq, (M_mat_isHermitian (V c)).mulVec_eigenvectorBasis j, heq0,
      zero_smul, dotProduct_zero]
  have hw_quad : dotProduct w (S_mat (V c₀) *ᵥ w) < 0 := by
    rw [scaleVec_quad_eq, (M_mat_isHermitian (V c₀)).mulVec_eigenvectorBasis j₀,
      dotProduct_smul, eigvec_ortho (M_mat_isHermitian (V c₀)) j₀ j₀]
    simpa using hj₀_neg
  have haz_quad : dotProduct az (S_mat (V c) *ᵥ az) ≤ 0 := (quad_abs_le_S_mat (V c) z).trans hz_quad.le
  have haw_quad : dotProduct aw (S_mat (V c₀) *ᵥ aw) < 0 :=
    lt_of_le_of_lt (quad_abs_le_S_mat (V c₀) w) hw_quad
  have hsum_pos : ∀ (c' : Fin m) (j' : V c'),
      0 < ∑ A : V c', |scaleVec (V c') (⇑((M_mat_isHermitian (V c')).eigenvectorBasis j')) A| := by
    intro c' j'
    have hnz : ∃ A : V c', scaleVec (V c') (⇑((M_mat_isHermitian (V c')).eigenvectorBasis j')) A ≠ 0 := by
      by_contra hall0
      push Not at hall0
      have hortho := eigvec_ortho (M_mat_isHermitian (V c')) j' j'
      have hb0 : ∀ A : V c', ⇑((M_mat_isHermitian (V c')).eigenvectorBasis j') A = 0 := by
        intro A
        have hA := hall0 A
        dsimp [scaleVec] at hA
        exact (div_eq_zero_iff.mp hA).resolve_right (Real.sqrt_pos.mpr (hd_pos c' A)).ne'
      simp [dotProduct, hb0] at hortho
    obtain ⟨A, hA⟩ := hnz
    exact Finset.sum_pos' (fun _ _ => abs_nonneg _) ⟨A, zz2 A, abs_pos.mpr hA⟩
  let Saz : ℝ := ∑ A : V c, az A
  let Saw : ℝ := ∑ A : V c₀, aw A
  have hSaz_pos : 0 < Saz := hsum_pos c j
  let u : (c' : Fin m) → V c' → ℝ := fun c' =>
    if h1 : c' = c₀ then h1 ▸ (Saz • aw)
    else if h2 : c' = c then h2 ▸ ((-Saw) • az)
    else 0
  have hu_sum0 : ∑ c' : Fin m, ∑ A : V c', u c' A = 0 := by
    have hterm : ∀ c' : Fin m, (∑ A : V c', u c' A) =
        (if c' = c₀ then Saz * Saw else 0) + (if c' = c then (-Saw) * Saz else 0) := by
      intro c'
      by_cases h1 : c' = c₀
      · subst c'
        simp only [ite_true, if_neg hcne.symm, add_zero, u, dif_pos rfl, Pi.smul_apply, smul_eq_mul,
          ← Finset.mul_sum]
        rfl
      · by_cases h2 : c' = c
        · subst c'
          simp only [if_neg h1, ite_true, zero_add, u, dif_neg h1, ↓reduceDIte, Pi.smul_apply,
            smul_eq_mul, ← Finset.mul_sum]
          rfl
        · simp [u, h1, h2]
    simp_rw [hterm, Finset.sum_add_distrib, Finset.sum_ite_eq', zz2, ite_true]
    ring
  have hu_quad_neg : ∑ c' : Fin m, dotProduct (u c') (S_mat (V c') *ᵥ u c') < 0 := by
    have hterm : ∀ c' : Fin m, dotProduct (u c') (S_mat (V c') *ᵥ u c') =
        (if c' = c₀ then Saz ^ 2 * dotProduct aw (S_mat (V c₀) *ᵥ aw) else 0) +
        (if c' = c then Saw ^ 2 * dotProduct az (S_mat (V c) *ᵥ az) else 0) := by
      intro c'
      by_cases h1 : c' = c₀
      · subst c'
        simp only [ite_true, if_neg hcne.symm, add_zero, u, dif_pos rfl]
        rw [Matrix.mulVec_smul, smul_dotProduct, dotProduct_smul]
        simp only [smul_eq_mul]; ring
      · by_cases h2 : c' = c
        · subst c'
          simp only [if_neg h1, ite_true, zero_add, u, dif_neg h1, ↓reduceDIte]
          rw [Matrix.mulVec_smul, smul_dotProduct, dotProduct_smul]
          simp only [smul_eq_mul]; ring
        · simp [u, h1, h2]
    simp_rw [hterm, Finset.sum_add_distrib, Finset.sum_ite_eq', zz2, ite_true]
    have h1 := mul_neg_of_pos_of_neg (sq_pos_of_pos hSaz_pos) haw_quad
    have h2 := mul_nonpos_of_nonneg_of_nonpos (sq_nonneg Saw) haz_quad
    linarith
  have hbad := hpsd u
  rw [hu_sum0] at hbad
  linarith

theorem spectral_tutte_berge_bound {n r : ℕ} (K : Finset (Finset (Fin n)))
    (hr : 3 ≤ r)
    (hsize : ∀ A ∈ K, r ≤ A.card)
    (hlin : ∀ A ∈ K, ∀ B ∈ K, A ≠ B → (A ∩ B).card ≤ 1)
    (hK2n : K.card ≤ 2 * n)
    (S : Finset (Finset (Fin n))) (m : ℕ) (V : Fin m → Finset (Finset (Fin n)))
    (hV_ne : ∀ c, (V c).Nonempty)
    (hV_sub : ∀ c, V c ⊆ K \ S)
    (hV_disj : ∀ c₁ c₂, c₁ ≠ c₂ → Disjoint (V c₁) (V c₂))
    (hV_meet : ∀ c₁ c₂, c₁ ≠ c₂ → ∀ A ∈ V c₁, ∀ B ∈ V c₂, ¬ Disjoint A B)
    (hTB : n + 1 ≤ ∑ c : Fin m, ((V c).card + 1) / 2)
    (hSum : ∑ c : Fin m, (V c).card + S.card = K.card) :
    ∃ (c₀ : Fin m) (p : ℕ),
      2 * r * r - 2 * r ≤ p ∧
      (∑ c ∈ zz14.erase c₀, (V c).card) + p ≤ n ∧
      1 ≤ ∑ c ∈ zz14.erase c₀, (V c).card ∧
      2 * p + 1 ≤ (V c₀).card ∧
      n + 1 ≤ ((V c₀).card + 1) / 2 + ∑ c ∈ zz14.erase c₀, (V c).card ∧
      (V c₀).card + (∑ c ∈ zz14.erase c₀, (V c).card) + S.card = K.card := by
  have hVK : ∀ c, ∀ A ∈ V c, A ∈ K := fun c A hA => (zz16.mp (hV_sub c hA)).1
  let posSet (c : Fin m) : Finset (V c) :=
    zz14.filter (fun j : V c => 0 < (M_mat_isHermitian (V c)).eigenvalues j)
  let negSet (c : Fin m) : Finset (V c) :=
    zz14.filter (fun j : V c => (M_mat_isHermitian (V c)).eigenvalues j < 0)
  have hsum_pos_le : ∑ c : Fin m, (posSet c).card ≤ n :=
    sum_pos_eigs_le_n hlin V hVK hV_disj hV_meet
  have hsum_neg_le : ∑ c : Fin m, (negSet c).card ≤ 1 :=
    sum_neg_eigs_le_one hlin V hVK hV_disj hV_meet

  have hex_neg : ∃ c₀ : Fin m, (negSet c₀).card = 1 := by
    by_contra hno
    have hall0 : ∀ c : Fin m, (negSet c).card = 0 := by
      intro c
      have hle : (negSet c).card ≤ 1 :=
        (Finset.single_le_sum (f := fun c' => (negSet c').card)
          (fun _ _ => Nat.zero_le _) (zz2 c)).trans hsum_neg_le
      have hne1 : (negSet c).card ≠ 1 := fun h => hno ⟨c, h⟩
      omega
    have hcontra : n + 1 ≤ n := by
      calc n + 1 ≤ ∑ c : Fin m, ((V c).card + 1) / 2 := hTB
        _ ≤ ∑ c : Fin m, (posSet c).card := by
            refine zz8 fun c _ => case0_pos_ge hr (V c) (hV_ne c)
              (fun A hA => hsize A (hVK c A hA)) fun j => ?_
            by_contra hlt
            push Not at hlt
            have hjmem : j ∈ negSet c := zz0.mpr ⟨zz2 j, hlt⟩
            have hpos := Finset.card_pos.mpr ⟨j, hjmem⟩
            have := hall0 c
            omega
        _ ≤ n := hsum_pos_le
    omega
  obtain ⟨c₀, hc₀_neg1⟩ := hex_neg
  obtain ⟨j₀, hj₀_eq⟩ := Finset.card_eq_one.mp hc₀_neg1
  have hj₀_neg : (M_mat_isHermitian (V c₀)).eigenvalues j₀ < 0 :=
    (zz0.mp (by rw [hj₀_eq]; simp : j₀ ∈ negSet c₀)).2
  have hother_neg0 : ∀ c : Fin m, c ≠ c₀ → (negSet c).card = 0 := by
    intro c hcne
    have htwo : (negSet c₀).card + (negSet c).card ≤ ∑ c' : Fin m, (negSet c').card := by
      have hs := Finset.sum_le_sum_of_subset_of_nonneg (f := fun c' => (negSet c').card)
        (zz19 ({c₀, c} : Finset (Fin m)))
        (fun _ _ _ => Nat.zero_le _)
      rw [Finset.sum_pair hcne.symm] at hs
      exact hs
    omega
  have hother_pos : ∀ c : Fin m, c ≠ c₀ → (posSet c).card = (V c).card := by
    intro c hcne
    have hc_nn : ∀ j : V c, 0 ≤ (M_mat_isHermitian (V c)).eigenvalues j := by
      intro j
      by_contra hlt
      push Not at hlt
      have hjmem : j ∈ negSet c := zz0.mpr ⟨zz2 j, hlt⟩
      have hpos := Finset.card_pos.mpr ⟨j, hjmem⟩
      have := hother_neg0 c hcne
      omega
    have hall := other_component_strictly_pos hr hsize hlin V hVK hV_disj hV_meet c₀ j₀ hj₀_neg c hcne hc_nn
    have hfilt : posSet c = zz14 := by ext j; simp [posSet, hall j]
    rw [hfilt, zz20, zz23]
  let k : ℕ := (V c₀).card
  let R : ℕ := ∑ c ∈ zz14.erase c₀, (V c).card
  let p : ℕ := (posSet c₀).card
  have hRp_le : R + p ≤ n := by
    have hsplit : ∑ c : Fin m, (posSet c).card =
        (posSet c₀).card + ∑ c ∈ zz14.erase c₀, (posSet c).card :=
      (zz15 zz14 (fun c => (posSet c).card) (zz2 c₀)).symm
    have hrest : ∑ c ∈ zz14.erase c₀, (posSet c).card = R :=
      zz12 rfl fun c hc => hother_pos c (zz4.mp hc).1
    dsimp [p]
    omega
  have hkRS : k + R + S.card = K.card := by
    have hsplit : ∑ c : Fin m, (V c).card =
        (V c₀).card + ∑ c ∈ zz14.erase c₀, (V c).card :=
      (zz15 zz14 (fun c => (V c).card) (zz2 c₀)).symm
    dsimp [k, R]
    omega
  have hTB_split : n + 1 ≤ (k + 1) / 2 + R := by
    have hsplit : ∑ c : Fin m, ((V c).card + 1) / 2 =
        ((V c₀).card + 1) / 2 + ∑ c ∈ zz14.erase c₀, ((V c).card + 1) / 2 :=
      (zz15 zz14 (fun c => ((V c).card + 1) / 2) (zz2 c₀)).symm
    have hrest : ∑ c ∈ zz14.erase c₀, ((V c).card + 1) / 2 ≤ R := by
      refine zz8 fun c _ => ?_
      have := Finset.card_pos.mpr (hV_ne c)
      omega
    dsimp [k]
    omega
  have hR_ge1 : 1 ≤ R := by omega
  have hk_ge : 2 * p + 1 ≤ k := by omega
  have hp_ge : 2 * r * r - 2 * r ≤ p := by
    refine case1_disc_ge hr (V c₀) (fun A hA => hsize A (hVK c₀ A hA)) j₀ hj₀_neg ?_ hk_ge
    intro j hjne
    have hnot : j ∉ negSet c₀ := by rw [hj₀_eq]; simp [hjne]
    simp only [negSet, zz0, zz2, true_and, not_lt] at hnot
    exact hnot
  exact ⟨c₀, p, hp_ge, hRp_le, hR_ge1, hk_ge, hTB_split, hkRS⟩

end E19SpectralTB

private theorem matching_bound : OMA.R_Erdos19_erdos_19_R1_H2_R1.H2 := by
  intro n r K hr hgap _hw_pack hwit hsize hlin hcrit _hlarge _hdis _hsplit htri
  classical
  by_cases hKn : K.card ≤ n
  · refine ⟨fun i => (Nat.not_lt_zero i.1 (by have := i.2; omega)).elim,
            fun i => (Nat.not_lt_zero i.1 (by have := i.2; omega)).elim,
            fun i => (Nat.not_lt_zero i.1 (by have := i.2; omega)).elim,
            fun i => (Nat.not_lt_zero i.1 (by have := i.2; omega)).elim,
            fun i => (Nat.not_lt_zero i.1 (by have := i.2; omega)).elim,
            fun i => (Nat.not_lt_zero i.1 (by have := i.2; omega)).elim,
            fun i => (Nat.not_lt_zero i.1 (by have := i.2; omega)).elim,
            fun i => (Nat.not_lt_zero i.1 (by have := i.2; omega)).elim⟩
  · push Not at hKn
    have hband := E19ThreeStarCutoff.critical_no_tri_upper_bound K hr hgap hwit hsize hlin hcrit htri
    have hcases : n ≤ 2 * r * r - 2 * r ∨ n = 2 * r * r - 2 * r + 1 ∨ (r = 3 ∧ n = 15) := by
      rcases hband with ⟨rfl, hn3⟩ | ⟨_hr4, hn_le⟩
      · rcases hn3 with rfl | rfl | rfl | rfl
        · left; omega
        · left; omega
        · right; left; omega
        · right; right; exact ⟨rfl, rfl⟩
      · by_cases heq : n = 2 * r * r - 2 * r + 1
        · right; left; exact heq
        · left; omega

    have hK2n : K.card ≤ 2 * n := by
      rcases hcases with hlt | hbd | ⟨hr3, hn15⟩
      · have hp := E19Part3.ordered_pairs_le K zz14 (fun _ _ => zz19 _) hlin
        simp only [zz20, Fintype.card_fin] at hp
        have hlo : K.card * (r * (r - 1)) ≤ ∑ A ∈ K, A.card * (A.card - 1) := by
          calc K.card * (r * (r - 1)) = ∑ _A ∈ K, r * (r - 1) := by simp
            _ ≤ ∑ A ∈ K, A.card * (A.card - 1) := zz8 fun A hA =>
                Nat.mul_le_mul (hsize A hA) (Nat.sub_le_sub_right (hsize A hA) 1)
        have hnr : n - 1 ≤ 2 * (r * (r - 1)) := by
          have h1 : 2 * r ≤ 2 * r * r := by nlinarith only [hr]
          have h2 : 1 ≤ r := by omega
          have h3 : 1 ≤ n := by
            have : 12 ≤ r * r + r := by nlinarith only [hr]
            omega
          zify [h1, h2, h3] at hlt ⊢
          nlinarith only [hlt, hr]
        have hmul : K.card * (r * (r - 1)) ≤ (2 * n) * (r * (r - 1)) := by
          calc K.card * (r * (r - 1)) ≤ n * (n - 1) := hlo.trans hp
            _ ≤ n * (2 * (r * (r - 1))) := zz24 n hnr
            _ = (2 * n) * (r * (r - 1)) := by ring
        have hpos : 0 < r * (r - 1) := Nat.mul_pos (by omega) (by omega)
        exact Nat.le_of_mul_le_mul_right hmul hpos
      · have hp := E19Part3.ordered_pairs_le K zz14 (fun _ _ => zz19 _) hlin
        simp only [zz20, Fintype.card_fin] at hp
        have hlo : K.card * (r * (r - 1)) ≤ ∑ A ∈ K, A.card * (A.card - 1) := by
          calc K.card * (r * (r - 1)) = ∑ _A ∈ K, r * (r - 1) := by simp
            _ ≤ ∑ A ∈ K, A.card * (A.card - 1) := zz8 fun A hA =>
                Nat.mul_le_mul (hsize A hA) (Nat.sub_le_sub_right (hsize A hA) 1)
        have hnr : n - 1 = 2 * (r * (r - 1)) := by
          have h1 : 2 * r ≤ 2 * r * r := by nlinarith only [hr]
          have h2 : 1 ≤ r := by omega
          have h3 : 1 ≤ n := by omega
          zify [h1, h2, h3] at hbd ⊢
          nlinarith only [hbd]
        have hmul : K.card * (r * (r - 1)) ≤ (2 * n) * (r * (r - 1)) := by
          calc K.card * (r * (r - 1)) ≤ n * (n - 1) := hlo.trans hp
            _ = (2 * n) * (r * (r - 1)) := by rw [hnr]; ring
        have hpos : 0 < r * (r - 1) := Nat.mul_pos (by omega) (by omega)
        exact Nat.le_of_mul_le_mul_right hmul hpos
      · subst hr3; subst hn15
        have hle27 : K.card ≤ 27 := by
          refine E19Part3.n15_card_le_27 K hwit hsize hlin htri ?_
          intro T hT hTcard p₁ p₂ p₃ hp₁ hp₂ hp₃ h12 h13 h23 hne
          exact E19ThreeStarCutoff.greedy_three_star_bound (n := 15) (r := 3) (K := K)
            (by omega) hT hTcard hsize hlin htri hp₁ hp₂ hp₃ h12 h13 h23 hne
        omega
    rcases E19TutteBerge.matching_or_component_partition K hKn hK2n with hmatch | htb
    · exact hmatch
    · exfalso
      obtain ⟨S, m, V, hS_sub, hV_ne, hV_sub, hV_union, hV_disj, hV_meet, hTB, hSum⟩ := htb
      obtain ⟨c₀, p, hp_ge, hRp_le, hR_ge1, hk_ge, hTB_split, hkRS⟩ :=
        E19SpectralTB.spectral_tutte_berge_bound K hr hsize hlin hK2n S m V
          hV_ne hV_sub hV_disj hV_meet hTB hSum
      set k := (V c₀).card
      set R := ∑ c ∈ zz14.erase c₀, (V c).card
      rcases hcases with hlt | hbd | ⟨hr3, hn15⟩
      ·
        omega
      ·
        have hR1 : R = 1 := by omega
        have hS0 : S.card = 0 := by omega
        have hKeq : K.card = 2 * n := by omega
        have hSemp : S = ∅ := Finset.card_eq_zero.mp hS0
        have hex_c1 : ∃ c₁ ∈ zz14.erase c₀, 1 ≤ (V c₁).card := by
          by_contra hno
          push Not at hno
          have hR0 : R = 0 := Finset.sum_eq_zero fun c hc => Nat.lt_one_iff.mp (hno c hc)
          omega
        obtain ⟨c₁, hc₁_er, hc₁_pos⟩ := hex_c1
        have hc₁_card : (V c₁).card = 1 := by
          have hle : (V c₁).card ≤ R :=
            Finset.single_le_sum (f := fun c => (V c).card) (fun _ _ => Nat.zero_le _) hc₁_er
          omega
        obtain ⟨A₀, hA₀_eq⟩ := Finset.card_eq_one.mp hc₁_card
        have hA₀_V : A₀ ∈ V c₁ := by rw [hA₀_eq]; simp
        have hA₀_K : A₀ ∈ K := (zz16.mp (hV_sub c₁ hA₀_V)).1
        have hmeet_all : ∀ B ∈ K.erase A₀, (A₀ ∩ B).Nonempty := by
          intro B hBe
          obtain ⟨hBA₀, hBK⟩ := zz4.mp hBe
          have hB_sdiff : B ∈ K \ S := by rw [hSemp, Finset.sdiff_empty]; exact hBK
          rw [← hV_union] at hB_sdiff
          obtain ⟨c₂, _, hB_V⟩ := Finset.mem_biUnion.mp hB_sdiff
          have hc_ne : c₁ ≠ c₂ := by
            intro hEq
            subst hEq
            rw [hA₀_eq] at hB_V
            exact hBA₀ (zz6.mp hB_V)
          exact Finset.not_disjoint_iff_nonempty_inter.mp (hV_meet c₁ c₂ hc_ne A₀ hA₀_V B hB_V)
        exact E19Part3.steiner_boundary_no_universal K hr hbd hKeq hsize hlin hA₀_K hmeet_all
      ·
        subst hr3; subst hn15
        have hK_ge28 : 28 ≤ K.card := by omega
        have hK_le27 : K.card ≤ 27 := by
          refine E19Part3.n15_card_le_27 K hwit hsize hlin htri ?_
          intro T hT hTcard p₁ p₂ p₃ hp₁ hp₂ hp₃ h12 h13 h23 hne
          exact E19ThreeStarCutoff.greedy_three_star_bound (n := 15) (r := 3) (K := K)
            (by omega) hT hTcard hsize hlin htri hp₁ hp₂ hp₃ h12 h13 h23 hne
        omega

end E19MatchingRestriction

theorem Erdos19_erdos_19_R1_H2_R1_H2_R1_H2_R1_H2_case2Proof : OMA.R_Erdos19_erdos_19_R1_H2_R1_H2_R1_H2_R1_H2_R1.H2 := by
  intro n r K hr gap pack wit size linear degree many order split tri
    m L R U _ _ _ _ _ _ _ _ _ _ _ count big _ _ P Q i j x y _ _ _ _ _ _ _ _ _ _ _ _ _
  obtain ⟨l, v, hl, hv, il, iv, sep, hd⟩ :=
    E19MatchingRestriction.matching_bound n r K hr gap pack wit size linear degree many order split tri
  have bound : m + 1 ≤ K.card - n := by omega
  let e := Fin.castLEEmb bound
  exact ⟨l ∘ e, v ∘ e, fun k => hl (e k), fun k => hv (e k),
    il.comp e.injective, iv.comp e.injective, fun a b => sep (e a) (e b), fun k => hd (e k)⟩

theorem Erdos19_erdos_19_R1_H2_R1_H2_R1_H2_case2Proof : OMA.R_Erdos19_erdos_19_R1_H2_R1_H2_R1_H2_R1.H2 :=
  OMA.R_Erdos19_erdos_19_R1_H2_R1_H2_R1_H2_R1_H2_R1.main Erdos19_erdos_19_R1_H2_R1_H2_R1_H2_R1_H2_case1Proof Erdos19_erdos_19_R1_H2_R1_H2_R1_H2_R1_H2_case2Proof

end OMACombCase2

theorem OMA.solution : OMA.R_Erdos19_erdos_19_R1_H2_R1_H2_R1.H2 :=
  OMA.R_Erdos19_erdos_19_R1_H2_R1_H2_R1_H2_R1.main OMACombCase1.Erdos19_erdos_19_R1_H2_R1_H2_R1_H2_case1Proof OMACombCase2.Erdos19_erdos_19_R1_H2_R1_H2_R1_H2_case2Proof
