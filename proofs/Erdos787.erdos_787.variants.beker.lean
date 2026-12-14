import FormalConjectures.ErdosProblems.«787»
import Mathlib
namespace Erdos787Beker
open Finset
open scoped BigOperators Pointwise NNReal ComplexConjugate Combinatorics.Additive ZMod

private lemma le_g_of_pos_int {n m : ℕ}
    (h : ∀ A : Finset ℤ, (∀ x ∈ A, 0 < x) → (n - 1) / 2 ≤ A.card →
      ∃ B ⊆ A, m ≤ B.card ∧ Disjoint B.restrictedSumset A) : m ≤ Erdos787.g ℝ n := by
  classical
  apply Erdos787.le_g; intro AR hAR
  let D := (((AR ×ˢ AR).image fun p => p.1 - p.2) ∪ ((AR ×ˢ (AR ×ˢ AR)).image fun q => q.1 + q.2.1 - q.2.2)).erase 0
  obtain ⟨f, hf⟩ := Module.exists_dual_forall_apply_ne_zero (K := ℚ) (fun v : D => (v : ℝ)) fun v => (mem_erase.mp v.2).1
  let d : ℕ := ∏ a ∈ AR, (f a).den
  have hd : (d : ℚ) ≠ 0 := by exact_mod_cast (prod_pos fun a _ => Rat.pos (f a)).ne'
  let F (a : ℝ) : ℤ := ((d / (f a).den : ℕ) : ℤ) * (f a).num
  have hF (a : ℝ) (ha : a ∈ AR) : (F a : ℚ) = (d : ℚ) * f a := by
    have hmul : ((d / (f a).den : ℕ) : ℚ) * (f a).den = d := by exact_mod_cast Nat.div_mul_cancel (dvd_prod_of_mem (fun x => (f x).den) ha)
    have ha0 : ((f a).den : ℚ) ≠ 0 := by exact_mod_cast Rat.den_nz (f a)
    have hnum : ((f a).den : ℚ) * f a = (f a).num := by
      calc ((f a).den : ℚ) * f a = ((f a).num : ℚ) / (f a).den * (f a).den := by rw [Rat.num_div_den, mul_comm]
        _ = _ := div_mul_cancel₀ _ ha0
    simp only [F, Int.cast_mul, Int.cast_natCast]; rw [← hnum, ← mul_assoc, hmul]
  have hFinj : Set.InjOn F (AR : Set ℝ) := fun a ha b hb heq => by
    by_contra hab
    have hm : a - b ∈ D := mem_erase.mpr ⟨sub_ne_zero.mpr hab, mem_union_left _ (mem_image.mpr ⟨(a, b), mem_product.mpr ⟨ha, hb⟩, rfl⟩)⟩
    have hq : (d : ℚ) * f a = (d : ℚ) * f b := by rw [← hF a ha, ← hF b hb]; exact congrArg (fun z : ℤ => (z : ℚ)) heq
    exact hf ⟨a - b, hm⟩ (by rw [map_sub, mul_left_cancel₀ hd hq, sub_self])
  have hFadd : ∀ a ∈ AR, ∀ b ∈ AR, ∀ c ∈ AR, F a + F b = F c ↔ a + b = c := fun a ha b hb c hc => by
    have he : ((F a + F b : ℤ) : ℚ) = (d : ℚ) * f (a + b) := by rw [Int.cast_add, hF a ha, hF b hb, map_add, mul_add]
    refine ⟨fun heq => by
      by_contra hne
      have hm : a + b - c ∈ D := mem_erase.mpr ⟨sub_ne_zero.mpr hne, mem_union_right _
        (mem_image.mpr ⟨(a, b, c), mem_product.mpr ⟨ha, mem_product.mpr ⟨hb, hc⟩⟩, rfl⟩)⟩
      have hq : (d : ℚ) * f (a + b) = (d : ℚ) * f c := by rw [← he, ← hF c hc]; exact congrArg (fun z : ℤ => (z : ℚ)) heq
      exact hf ⟨_, hm⟩ (by rw [map_sub, mul_left_cancel₀ hd hq, sub_self]),
      fun heq => Rat.intCast_injective (by rw [he, hF c hc, heq])⟩
  let A := AR.image F
  have hAc : A.card = n := (card_image_of_injOn hFinj).trans hAR
  let P := A.filter (0 < ·); let N := A.filter (· < 0)
  have hpart : A.card ≤ P.card + N.card + 1 := by
    have hu : P ∪ N ∪ A.filter (· = 0) = A := by
      ext x; simp only [P, N, mem_union, mem_filter]
      exact ⟨by rintro ((hx | hx) | hx) <;> exact hx.1, fun hx => by rcases lt_trichotomy x 0 with h | h | h <;> tauto⟩
    have hZ : (A.filter (· = 0)).card ≤ 1 := by simpa using card_le_card (show A.filter (· = 0) ⊆ {0} from fun _ hx => mem_singleton.mpr (mem_filter.mp hx).2)
    have := card_union_le P N; have := card_union_le (P ∪ N) (A.filter (· = 0)); rw [← hu]; omega
  let s : ℤ := if N.card ≤ P.card then 1 else -1
  have hs_nz : s ≠ 0 := by dsimp [s]; split_ifs <;> decide
  let G (a : ℝ) : ℤ := s * F a
  have hGinj : Set.InjOn G (AR : Set ℝ) := fun a ha b hb heq => hFinj ha hb (mul_left_cancel₀ hs_nz heq)
  have hGadd (a) (ha : a ∈ AR) (b) (hb : b ∈ AR) (c) (hc : c ∈ AR) : G a + G b = G c ↔ a + b = c := by
    rw [show G a + G b = s * (F a + F b) by dsimp [G]; ring]
    exact ⟨fun heq => (hFadd a ha b hb c hc).mp (mul_left_cancel₀ hs_nz heq), fun heq => by rw [(hFadd a ha b hb c hc).mpr heq]⟩
  let M := (AR.image G).filter (0 < ·)
  have hMcard : (n - 1) / 2 ≤ M.card := by
    have hMc : M.card = if N.card ≤ P.card then P.card else N.card := by
      dsimp only [s, G, M]; split_ifs with hPN
      · congr 1; ext x; simp [A, P]
      · refine card_bij (fun x _ => -x) (fun x hx => ?_) (fun _ _ _ _ h => neg_injective h) (fun y hy => ?_)
        · obtain ⟨hxI, hx0⟩ := mem_filter.mp hx; obtain ⟨a, ha, rfl⟩ := mem_image.mp hxI
          exact mem_filter.mpr ⟨mem_image.mpr ⟨a, ha, by omega⟩, by omega⟩
        · obtain ⟨hyA, hy0⟩ := mem_filter.mp hy; obtain ⟨a, ha, rfl⟩ := mem_image.mp hyA
          exact ⟨-F a, mem_filter.mpr ⟨mem_image.mpr ⟨a, ha, by omega⟩, by omega⟩, by omega⟩
    split_ifs at hMc <;> omega
  obtain ⟨C, hCM, hmC, hCfree⟩ := h M (fun _ hx => (mem_filter.mp hx).2) hMcard
  have hCG : C ⊆ AR.image G := hCM.trans (filter_subset _ _)
  let B := AR.filter (fun a => G a ∈ C)
  have hBC : B.image G = C := by
    ext c; simp only [B, mem_image, mem_filter]
    constructor
    · rintro ⟨_, ⟨_, hc⟩, rfl⟩; exact hc
    · intro hc; obtain ⟨a, ha, hGa⟩ := mem_image.mp (hCG hc); exact ⟨a, ⟨ha, hGa.symm ▸ hc⟩, hGa⟩
  refine ⟨B, filter_subset _ _, hmC.trans_eq (by rw [← hBC]; exact card_image_of_injOn (hGinj.mono (coe_subset.mpr (filter_subset _ _)))),
    (Erdos787.disjoint_restrictedSumset_iff AR B).mpr fun a ha b hb hne hsum => ?_⟩
  obtain ⟨haA, haC⟩ := mem_filter.mp ha; obtain ⟨hbA, hbC⟩ := mem_filter.mp hb
  have hpos : 0 < G a + G b := add_pos (mem_filter.mp (hCM haC)).2 (mem_filter.mp (hCM hbC)).2
  have hmem : G a + G b ∈ M := mem_filter.mpr ⟨mem_image.mpr ⟨a + b, hsum, ((hGadd a haA b hbA (a + b) hsum).mpr rfl).symm⟩, hpos⟩
  exact (Erdos787.disjoint_restrictedSumset_iff M C).mp hCfree (G a) haC (G b) hbC (fun h => hne (hGinj haA hbA h)) hmem

private lemma exists_top_slice (A : Finset ℤ) : ∀ m ≤ A.card, ∃ Z ⊆ A, Z.card = m ∧ ∀ x ∈ A \ Z, ∀ z ∈ Z, x < z := by
  intro m; induction m generalizing A with
  | zero => intro _; exact ⟨∅, empty_subset _, rfl, by simp⟩
  | succ m ih =>
    intro hm
    have hne : A.Nonempty := card_pos.mp (by omega)
    set z := A.max' hne
    have hzA : z ∈ A := max'_mem A hne
    obtain ⟨Z, hZsub, hZcard, hZtop⟩ := ih (A.erase z) (by rw [card_erase_of_mem hzA]; omega)
    have hzZ : z ∉ Z := fun h => (mem_erase.mp (hZsub h)).1 rfl
    refine ⟨insert z Z, insert_subset hzA (hZsub.trans (erase_subset _ _)), by rw [card_insert_of_notMem hzZ, hZcard], fun x hx y hy => ?_⟩
    obtain ⟨hxA, hxI⟩ := mem_sdiff.mp hx
    have hxz : x ≠ z := fun h => hxI (h ▸ mem_insert_self z Z)
    rcases mem_insert.mp hy with rfl | hyZ
    · exact lt_of_le_of_ne (le_max' A x hxA) hxz
    · exact hZtop x (mem_sdiff.mpr ⟨mem_erase.mpr ⟨hxz, hxA⟩, fun h => hxI (mem_insert_of_mem h)⟩) y hyZ

private lemma sanders_peel_step {k l m D : ℕ} {A : Finset ℤ}
    (_hk : 2 ≤ k) (hl : 1 ≤ l) (hD : 1 ≤ D) (hApos : ∀ x ∈ A, 0 < x)
    (hAsize : 2 * D * (2 * l * (m * k + 1)) ^ m ≤ A.card)
    (hP27 : ∀ U V : Finset ℤ, U.Nonempty → U ⊆ V → (D : ℝ) ≤ U.card → ((V \ U).card : ℝ) ≤ 1 / (l : ℝ) * U.card →
      ∃ S ⊆ U, S.card = k ∧ Disjoint S.restrictedSumset V) :
    ∀ r ≤ m, ∃ S : Fin r → Finset ℤ,
      (∀ i, S i ⊆ A ∧ (S i).card = k) ∧ (∀ i j, i ≠ j → Disjoint (S i) (S j)) ∧
      (∀ i, ∃ Z ⊆ A, Z.card = 2 * D * (2 * l * (m * k + 1)) ^ i.val ∧ (∀ x ∈ A \ Z, ∀ z ∈ Z, x < z) ∧ S i ⊆ Z) ∧
      Disjoint (univ.biUnion S).restrictedSumset A := by
  classical
  let q := 2 * l * (m * k + 1)
  have hq : 1 ≤ q := Nat.mul_pos (by omega) (by omega)
  intro r hr; induction r with
  | zero => exact ⟨fun i => Fin.elim0 i, fun i => Fin.elim0 i, fun i => Fin.elim0 i, fun i => Fin.elim0 i, by simp [Finset.restrictedSumset]⟩
  | succ r ih =>
    obtain ⟨Sp, hSub, hDisj, hSl, hFr⟩ := ih (by omega)
    let sz := 2 * D * q ^ r
    have hsz : sz ≤ A.card := (Nat.mul_le_mul_left _ (Nat.pow_le_pow_right hq (by omega))).trans hAsize
    obtain ⟨Zr, hZrA, hZrc, hZrt⟩ := exists_top_slice A sz hsz
    let Up := univ.biUnion Sp
    have hUpc : Up.card ≤ r * k := card_biUnion_le.trans (by simp [fun i => (hSub i).2])
    have hnext : ∃ Sr ⊆ Zr, Sr.card = k ∧ Disjoint Sr.restrictedSumset Zr ∧ Disjoint Sr Up ∧ ∀ x ∈ Sr, ∀ y ∈ Up, x + y ∉ A := by
      cases r with
      | zero =>
        obtain ⟨Sr, h1, h2, h3⟩ := hP27 Zr Zr (card_pos.mp (by rw [hZrc]; dsimp [sz]; positivity)) Subset.rfl
          (by exact_mod_cast (show D ≤ Zr.card by rw [hZrc]; dsimp [sz]; omega)) (by simp; positivity)
        exact ⟨Sr, h1, h2, h3, by simp [Up], by simp [Up]⟩
      | succ r' =>
        obtain ⟨Zp, hZpA, hZpc, hZpt, _⟩ := hSl ⟨r', by omega⟩
        have hUpZp : Up ⊆ Zp := fun x hx => by
          obtain ⟨j, _, hxj⟩ := mem_biUnion.mp hx; obtain ⟨Zj, hZjA, hZjc, hZjt, hSjZ⟩ := hSl j
          by_contra hxnot
          have hZj_le : Zj.card ≤ Zp.card := by
            rw [hZjc, hZpc]; exact Nat.mul_le_mul_left _ (Nat.pow_le_pow_right hq (by have := j.isLt; dsimp; omega))
          have hsub : insert x Zp ⊆ Zj := fun y hy => by
            rcases mem_insert.mp hy with rfl | hyZ
            · exact hSjZ hxj
            · by_contra hyn; have := hZjt y (mem_sdiff.mpr ⟨hZpA hyZ, hyn⟩) x (hSjZ hxj)
              have := hZpt x (mem_sdiff.mpr ⟨hZjA (hSjZ hxj), hxnot⟩) y hyZ; omega
          have := card_le_card hsub; rw [card_insert_of_notMem hxnot] at this; omega
        let fb := Zp - insert 0 Up; let Ar := Zr \ fb
        have hfb : fb.card ≤ Zp.card * (m * k + 1) :=
          card_sub_le.trans (Nat.mul_le_mul_left _ ((card_insert_le _ _).trans (by nlinarith [hUpc])))
        have hdiff : (Zr \ Ar).card ≤ fb.card := card_le_card fun x hx => by
          obtain ⟨h1, h2⟩ := mem_sdiff.mp hx; by_contra hn; exact h2 (mem_sdiff.mpr ⟨h1, hn⟩)
        have hfb_sm : 2 * l * fb.card ≤ Zr.card := by
          rw [hZrc]; dsimp [sz]; rw [pow_succ, show 2 * D * (q ^ r' * q) = q * (2 * D * q ^ r') by ring, ← hZpc]
          dsimp [q]; calc 2 * l * fb.card ≤ 2 * l * (Zp.card * (m * k + 1)) := Nat.mul_le_mul_left _ hfb
            _ = _ := by ring
        have hAr_ge : Zr.card ≤ 2 * Ar.card := by
          have := card_sdiff_add_card_eq_card (sdiff_subset : Ar ⊆ Zr); nlinarith
        have hAr_D : (D : ℝ) ≤ Ar.card := by
          have : 2 * D ≤ Zr.card := by rw [hZrc]; exact Nat.le_mul_of_pos_right _ (Nat.pow_pos (by omega))
          exact_mod_cast (show D ≤ Ar.card by omega)
        have hAr_rat : ((Zr \ Ar).card : ℝ) ≤ 1 / (l : ℝ) * Ar.card := by
          rw [one_div_mul_eq_div, le_div_iff₀ (by positivity)]
          exact_mod_cast (show (Zr \ Ar).card * l ≤ Ar.card by nlinarith)
        obtain ⟨Sr, hSrAr, hSrk, hSrfr⟩ := hP27 Ar Zr (card_pos.mp (by
          have : 2 ≤ Zr.card := by rw [hZrc]; dsimp [sz]; nlinarith [Nat.one_le_pow (r' + 1) q hq]
          omega)) sdiff_subset hAr_D hAr_rat
        refine ⟨Sr, hSrAr.trans sdiff_subset, hSrk, hSrfr, disjoint_left.mpr fun x hxSr hxU =>
          (mem_sdiff.mp (hSrAr hxSr)).2 (mem_sub.mpr ⟨x, hUpZp hxU, 0, mem_insert_self _ _, sub_zero x⟩),
          fun x hxSr y hyU hxyA => (mem_sdiff.mp (hSrAr hxSr)).2 (mem_sub.mpr ⟨x + y, ?_, y, mem_insert_of_mem hyU, by ring⟩)⟩
        by_contra hnot
        have := hZpt (x + y) (mem_sdiff.mpr ⟨hxyA, hnot⟩) y (hUpZp hyU)
        have := hApos x (hZrA (sdiff_subset (hSrAr hxSr))); omega
    obtain ⟨Sr, hSrZ, hSrk, hSrfr, hSrD, hSrX⟩ := hnext
    refine ⟨Fin.snoc Sp Sr, fun i => Fin.lastCases (by simpa using ⟨hSrZ.trans hZrA, hSrk⟩) (fun j => by simpa using hSub j) i,
      fun i j => Fin.lastCases (Fin.lastCases (fun h => (h rfl).elim) (fun j' _ => by simpa using hSrD.mono_right (subset_biUnion_of_mem Sp (mem_univ j'))) j)
        (fun i' => Fin.lastCases (fun _ => by simpa using (hSrD.mono_right (subset_biUnion_of_mem Sp (mem_univ i'))).symm)
          (fun j' h => by simpa using hDisj i' j' (fun e => h (congrArg Fin.castSucc e))) j) i,
      fun i => Fin.lastCases (by simp only [Fin.snoc_last, Fin.val_last]; exact ⟨Zr, hZrA, hZrc, hZrt, hSrZ⟩)
        (fun j => by simp only [Fin.snoc_castSucc, Fin.val_castSucc]; exact hSl j) i,
      (Erdos787.disjoint_restrictedSumset_iff A _).mpr fun a ha b hb hne habA => ?_⟩
    obtain ⟨ia, _, haS⟩ := mem_biUnion.mp ha; obtain ⟨ib, _, hbS⟩ := mem_biUnion.mp hb
    revert haS; refine Fin.lastCases (fun haS => ?_) (fun ja haS => ?_) ia <;>
      (simp only [Fin.snoc_last, Fin.snoc_castSucc] at haS; revert hbS; refine Fin.lastCases (fun hbS => ?_) (fun jb hbS => ?_) ib <;>
        simp only [Fin.snoc_last, Fin.snoc_castSucc] at hbS)
    · have habZr : a + b ∈ Zr := by
        by_contra hn; have := hZrt (a + b) (mem_sdiff.mpr ⟨habA, hn⟩) a (hSrZ haS); have := hApos b (hZrA (hSrZ hbS)); omega
      exact (Erdos787.disjoint_restrictedSumset_iff Zr Sr).mp hSrfr a haS b hbS hne habZr
    · exact hSrX a haS b (mem_biUnion.mpr ⟨jb, mem_univ _, hbS⟩) habA
    · rw [add_comm] at habA; exact hSrX b hbS a (mem_biUnion.mpr ⟨ja, mem_univ _, haS⟩) habA
    · exact (Erdos787.disjoint_restrictedSumset_iff A Up).mp hFr a (mem_biUnion.mpr ⟨ja, mem_univ _, haS⟩)
        b (mem_biUnion.mpr ⟨jb, mem_univ _, hbS⟩) hne habA

def HasConfiguration {G : Type*} [Add G] (k : ℕ) (A : Finset G) : Prop :=
  ∃ S ⊆ A, S.card = k ∧ ∀ x ∈ S, ∀ y ∈ S, x ≠ y → ∃ z ∈ A, x + y = z + z

def CyclicDensityEstimate : Prop :=
  ∃ C : ℝ, 0 < C ∧ ∀ k : ℕ, 2 ≤ k → ∀ P : ℕ, P.Prime → 2 < P →
    ∀ T : Finset (ZMod P), T.Nonempty → ¬ HasConfiguration k T →
    (P : ℝ) ≤ Real.exp (C * (k : ℝ) ^ 68 * Real.log (2 * P / (T.card : ℝ)) ^ 16)

private lemma ruzsa_modeling_2 {A' : Finset ℤ} (hA' : A'.Nonempty) :
    ∃ (P : ℕ), P.Prime ∧ 4 * (2 • A' - 2 • A').card < P ∧ P ≤ 8 * (2 • A' - 2 • A').card ∧
      ∃ (A'' : Finset ℤ) (φ : ℤ → ZMod P), A'' ⊆ A' ∧ A''.Nonempty ∧ A'.card ≤ 3 * A''.card ∧
        ∀ a1 ∈ A'', ∀ a2 ∈ A'', ∀ b1 ∈ A'', ∀ b2 ∈ A'', a1 + a2 = b1 + b2 ↔ φ a1 + φ a2 = φ b1 + φ b2 := by
  classical
  let D := 2 • A' - 2 • A'
  have hD_ne : D.Nonempty := by
    obtain ⟨a, ha⟩ := hA'; have h2 : a + a ∈ 2 • A' := by rw [two_nsmul]; exact add_mem_add ha ha
    exact ⟨0, mem_sub.mpr ⟨a + a, h2, a + a, h2, sub_self _⟩⟩
  obtain ⟨P, hP_p, hP_gt, hP_le⟩ := Nat.exists_prime_lt_and_le_two_mul (4 * D.card) (Nat.mul_ne_zero (by norm_num) hD_ne.card_pos.ne')
  let Bmax := (D.image Int.natAbs).sup id
  obtain ⟨Q, hQ_ge, hQ_p⟩ := Nat.exists_infinite_primes (max (max Bmax P) 100 + 1)
  have hQ_B : Bmax < Q := by omega
  have : Fact Q.Prime := ⟨hQ_p⟩; have : NeZero Q := ⟨hQ_p.ne_zero⟩; have : NeZero P := ⟨hP_p.ne_zero⟩
  have hd_nz : ∀ d ∈ D, d ≠ 0 → (d : ZMod Q) ≠ 0 := fun d hd hd0 h0 => by
    have := Nat.le_of_dvd (Int.natAbs_pos.mpr hd0) (Int.natCast_dvd.mp ((ZMod.intCast_zmod_eq_zero_iff_dvd d Q).mp h0))
    have hle : d.natAbs ≤ Bmax := le_sup (f := id) (mem_image_of_mem Int.natAbs hd)
    omega
  let mQP := Q / P; let Kset := Icc (1 : ℤ) mQP ∪ Icc (-(mQP : ℤ)) (-1)
  have hKc : Kset.card ≤ 2 * mQP := (card_union_le _ _).trans (by simp only [Int.card_Icc]; omega)
  let badXi : Finset (ZMod Q) := (D.erase 0).biUnion fun d => Kset.image fun k => ((k * (P : ℤ) : ℤ) : ZMod Q) * (d : ZMod Q)⁻¹
  have hbad : badXi.card < Q - 1 := by
    have h1a : badXi.card ≤ (D.erase 0).card * Kset.card :=
      card_biUnion_le.trans ((sum_le_sum fun _ _ => card_image_le).trans_eq (by simp))
    have h1 : badXi.card ≤ D.card * (2 * mQP) := h1a.trans (Nat.mul_le_mul card_erase_le hKc)
    have h2 : badXi.card * P ≤ 2 * D.card * Q := by
      have := Nat.div_mul_le_self Q P; calc badXi.card * P ≤ D.card * (2 * mQP) * P := Nat.mul_le_mul_right P h1
        _ = 2 * D.card * (mQP * P) := by ring
        _ ≤ 2 * D.card * Q := Nat.mul_le_mul_left _ this
    have h3 : 2 * D.card * Q < (Q - 1) * P := by
      have : 2 * Q ≤ 4 * (Q - 1) := by omega
      calc 2 * D.card * Q ≤ D.card * (4 * (Q - 1)) := by nlinarith
        _ = 4 * D.card * (Q - 1) := by ring
        _ < P * (Q - 1) := Nat.mul_lt_mul_of_pos_right hP_gt (by omega)
        _ = (Q - 1) * P := mul_comm _ _
    exact Nat.lt_of_mul_lt_mul_right (h2.trans_lt h3)
  obtain ⟨ξ, hξ1, hξ_good⟩ := not_subset.mp fun h : (univ : Finset (ZMod Q)).erase 0 ⊆ badXi => by
    have := card_le_card h; rw [card_erase_of_mem (mem_univ (0 : ZMod Q)), card_univ, ZMod.card] at this; omega
  have hξ_nz : ξ ≠ 0 := (mem_erase.mp hξ1).1
  let bkt (a : ℤ) : Fin 3 := ⟨3 * (ξ * (a : ZMod Q)).val / Q, by have := ZMod.val_lt (ξ * (a : ZMod Q)); exact Nat.div_lt_of_lt_mul (by omega)⟩
  obtain ⟨j0, hj0⟩ : ∃ j : Fin 3, A'.card ≤ 3 * (A'.filter (bkt · = j)).card := by
    by_contra! hall
    have hpart : ∑ j : Fin 3, (A'.filter (bkt · = j)).card = A'.card := by
      rw [← card_biUnion (fun i _ j _ h => disjoint_left.mpr fun a h1 h2 => h ((mem_filter.mp h1).2.symm.trans (mem_filter.mp h2).2))]
      congr 1; ext a; simp only [mem_biUnion, mem_univ, true_and, mem_filter]
      exact ⟨fun ⟨_, ha, _⟩ => ha, fun ha => ⟨bkt a, ha, rfl⟩⟩
    have hlt := sum_lt_sum_of_nonempty univ_nonempty fun j _ => hall j
    rw [← mul_sum, hpart] at hlt; simp at hlt
  let A'' := A'.filter (bkt · = j0)
  let φ (a : ℤ) : ZMod P := (((ξ * (a : ZMod Q)).val : ℤ) : ZMod P)
  refine ⟨P, hP_p, hP_gt, by dsimp [D] at hP_le; omega, A'', φ, filter_subset _ _, card_pos.mp (by have := hA'.card_pos; dsimp [A'']; omega), hj0, ?_⟩
  intro a1 ha1 a2 ha2 b1 hb1 b2 hb2
  let u (x : ℤ) : ℤ := (ξ * (x : ZMod Q)).val
  have huQ (x : ℤ) : (u x : ZMod Q) = ξ * (x : ZMod Q) := by simp [u]
  have hdiff (x) (hx : x ∈ A'') (y) (hy : y ∈ A'') : |u x - u y| * 3 < (Q : ℤ) := by
    have hbx : 3 * (ξ * (x : ZMod Q)).val / Q = j0.val := congrArg Fin.val (mem_filter.mp hx).2
    have hby : 3 * (ξ * (y : ZMod Q)).val / Q = j0.val := congrArg Fin.val (mem_filter.mp hy).2
    have h1 := Nat.div_add_mod (3 * (ξ * (x : ZMod Q)).val) Q; have h2 := Nat.div_add_mod (3 * (ξ * (y : ZMod Q)).val) Q
    rw [hbx] at h1; rw [hby] at h2
    have := Nat.mod_lt (3 * (ξ * (x : ZMod Q)).val) hQ_p.pos; have := Nat.mod_lt (3 * (ξ * (y : ZMod Q)).val) hQ_p.pos
    dsimp [u]; rw [← abs_of_pos (by norm_num : (0 : ℤ) < 3), ← abs_mul, abs_lt]; omega
  let W : ℤ := u a1 + u a2 - (u b1 + u b2); let d : ℤ := a1 + a2 - (b1 + b2)
  have hW_lt : |W| < (Q : ℤ) := by
    have d1 := hdiff a1 ha1 b1 hb1; have d2 := hdiff a2 ha2 b2 hb2
    have htri : |W| ≤ |u a1 - u b1| + |u a2 - u b2| := by
      rw [show W = (u a1 - u b1) + (u a2 - u b2) by dsimp [W]; ring]; exact abs_add_le _ _
    omega
  have hWQ : (W : ZMod Q) = ξ * d := by dsimp [W, d]; push_cast; simp only [huQ]; ring
  have hWP : (W : ZMod P) = φ a1 + φ a2 - (φ b1 + φ b2) := by dsimp [W, φ, u]; push_cast; ring
  constructor
  · intro heq
    have hd0 : d = 0 := sub_eq_zero.mpr heq
    have hdvd : (Q : ℤ) ∣ W := (ZMod.intCast_zmod_eq_zero_iff_dvd W Q).mp (by rw [hWQ, hd0, Int.cast_zero, mul_zero])
    rcases hdvd with ⟨k, hk⟩
    have hk0 : k = 0 := by
      by_contra hne; have := Int.one_le_abs hne
      have : (Q : ℤ) ≤ |W| := by rw [hk, abs_mul, abs_of_pos (by exact_mod_cast hQ_p.pos : (0 : ℤ) < Q)]; nlinarith
      omega
    exact sub_eq_zero.mp (by rw [← hWP, hk, hk0, mul_zero, Int.cast_zero])
  · intro heqP; by_contra hne
    have hd_nz' : d ≠ 0 := sub_ne_zero.mpr hne
    have h2m (x) (hx : x ∈ A'') (y) (hy : y ∈ A'') : x + y ∈ 2 • A' := by
      rw [two_nsmul]; exact add_mem_add (filter_subset _ _ hx) (filter_subset _ _ hy)
    have hdD : d ∈ D := mem_sub.mpr ⟨_, h2m a1 ha1 a2 ha2, _, h2m b1 hb1 b2 hb2, rfl⟩
    have hdQ : (d : ZMod Q) ≠ 0 := hd_nz d hdD hd_nz'
    have hW_nz : W ≠ 0 := fun h0 => by
      rw [h0, Int.cast_zero] at hWQ; rcases mul_eq_zero.mp hWQ.symm with h | h; exact hξ_nz h; exact hdQ h
    obtain ⟨k, hk⟩ := (ZMod.intCast_zmod_eq_zero_iff_dvd W P).mp (by rw [hWP, heqP, sub_self])
    have hk_nz : k ≠ 0 := fun h0 => hW_nz (by simp [hk, h0])
    have hk_abs : |k| ≤ (mQP : ℤ) := by
      have h1 : |k| * (P : ℤ) < Q := by rw [hk, abs_mul, abs_of_pos (by exact_mod_cast hP_p.pos : (0 : ℤ) < P)] at hW_lt; linarith
      have hn : k.natAbs * P < Q := by exact_mod_cast (by simpa [Int.natCast_natAbs] using h1 : (k.natAbs : ℤ) * P < Q)
      exact_mod_cast (show (k.natAbs : ℤ) ≤ mQP by exact_mod_cast (Nat.le_div_iff_mul_le hP_p.pos).mpr (by omega)) |>.trans_eq (by simp)
    have hkK : k ∈ Kset := by
      rw [mem_union, mem_Icc, mem_Icc]
      rcases lt_or_gt_of_ne hk_nz with hlt | hgt
      · right; rw [abs_of_neg hlt] at hk_abs; omega
      · left; rw [abs_of_pos hgt] at hk_abs; omega
    have hξeq : ξ = ((k * (P : ℤ) : ℤ) : ZMod Q) * (d : ZMod Q)⁻¹ := by
      have h1 : (W : ZMod Q) = ((k * (P : ℤ) : ℤ) : ZMod Q) := by rw [hk]; push_cast; ring
      rw [h1] at hWQ; calc ξ = ξ * (d * (d : ZMod Q)⁻¹) := by rw [mul_inv_cancel₀ hdQ, mul_one]
        _ = (ξ * d) * (d : ZMod Q)⁻¹ := by ring
        _ = _ := by rw [← hWQ]
    exact hξ_good (mem_biUnion.mpr ⟨d, mem_erase.mpr ⟨hd_nz', hdD⟩, mem_image.mpr ⟨k, hkK, hξeq.symm⟩⟩)

private lemma pluennecke_bound {A : Finset ℤ} {K : ℝ} (hA : A.Nonempty) (m n : ℕ) :
    (((A + A).card : ℝ) ≤ K * A.card → ((m • A - n • A).card : ℝ) ≤ K ^ (m + n) * A.card) ∧
    (((A - A).card : ℝ) ≤ K * A.card → ((m • A - n • A).card : ℝ) ≤ K ^ (m + n) * A.card) := by
  have hAp : (0 : ℝ) < A.card := Nat.cast_pos.mpr hA.card_pos
  have step (B : Finset ℤ) (hpr : ((m • A - n • A).card : ℚ≥0) ≤ ((B.card : ℚ≥0) / A.card) ^ (m + n) * A.card)
      (hK : (B.card : ℝ) ≤ K * A.card) : ((m • A - n • A).card : ℝ) ≤ K ^ (m + n) * A.card := by
    have hR : ((m • A - n • A).card : ℝ) ≤ ((B.card : ℝ) / A.card) ^ (m + n) * A.card := by
      simpa [NNRat.cast_mul, NNRat.cast_pow, NNRat.cast_div, NNRat.cast_natCast] using (NNRat.cast_le (K := ℝ)).mpr hpr
    exact hR.trans (mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (by positivity) ((div_le_iff₀ hAp).mpr hK) _) hAp.le)
  exact ⟨step (A + A) (pluennecke_ruzsa_inequality_nsmul_sub_nsmul_add hA A m n),
    step (A - A) (pluennecke_ruzsa_inequality_nsmul_sub_nsmul_sub hA A m n)⟩

private lemma hereditarilyEnergetic_of_summing {k : ℕ} {A X : Finset ℤ} {K : ℝ}
    (hk : 2 ≤ k) (hK : 1 ≤ K) (hX : (X.card : ℝ) ≤ K * A.card)
    (hno : ¬ ∃ S ⊆ A, S.card = k ∧ Disjoint S.restrictedSumset X) :
    ∀ S ⊆ A, (1 / (4 * K * (k : ℝ) ^ 4)) * (S.card : ℝ) ^ 4 ≤ (A.card : ℝ) * E[S] := by
  classical
  have hturan : ∀ r : ℕ, 1 ≤ r → ∀ S : Finset ℤ,
      (¬ ∃ I ⊆ S, I.card = r ∧ Disjoint I.restrictedSumset X) →
      S.card ^ 2 ≤ r * ((S ×ˢ S).filter fun p => p.1 = p.2 ∨ p.1 + p.2 ∈ X).card := by
    intro r; induction r with
    | zero => intro h; omega
    | succ r ih =>
      intro _ S hS
      by_cases hr0 : r = 0
      · subst hr0
        by_cases hSne : S.Nonempty
        · obtain ⟨v, hv⟩ := hSne
          exact (hS ⟨{v}, singleton_subset_iff.mpr hv, card_singleton v, by simp [Finset.restrictedSumset]⟩).elim
        · rw [not_nonempty_iff_eq_empty.mp hSne]; simp
      by_cases hSne : S.Nonempty
      · let N (v : ℤ) := S.filter fun w => w = v ∨ v + w ∈ X
        have hE (T : Finset ℤ) : ((T ×ˢ T).filter fun p => p.1 = p.2 ∨ p.1 + p.2 ∈ X).card =
            ∑ v ∈ T, (T.filter fun w => w = v ∨ v + w ∈ X).card := by
          simp only [card_filter, sum_product]; exact sum_congr rfl fun _ _ => sum_congr rfl fun _ _ => by simp [eq_comm]
        obtain ⟨v, hvS, hvmin⟩ := exists_min_image S (fun u => (N u).card) hSne
        let Nv := N v; let S' := S \ Nv
        have hNvS : Nv ⊆ S := filter_subset _ _
        have hvNv : v ∈ Nv := mem_filter.mpr ⟨hvS, Or.inl rfl⟩
        have hS'no : ¬ ∃ I ⊆ S', I.card = r ∧ Disjoint I.restrictedSumset X := by
          rintro ⟨I, hIS', hIr, hId⟩
          have hvI : v ∉ I := fun h => (mem_sdiff.mp (hIS' h)).2 hvNv
          refine hS ⟨insert v I, insert_subset hvS (hIS'.trans sdiff_subset), by rw [card_insert_of_notMem hvI, hIr],
            (Erdos787.disjoint_restrictedSumset_iff X _).mpr fun a ha b hb hne hab => ?_⟩
          have hnoV (w) (hw : w ∈ I) (hvw : v + w ∈ X) : False :=
            (mem_sdiff.mp (hIS' hw)).2 (mem_filter.mpr ⟨(mem_sdiff.mp (hIS' hw)).1, Or.inr hvw⟩)
          rcases mem_insert.mp ha with rfl | haI <;> rcases mem_insert.mp hb with rfl | hbI
          · exact hne rfl
          · exact hnoV b hbI hab
          · exact hnoV a haI (by rwa [add_comm])
          · exact (Erdos787.disjoint_restrictedSumset_iff X I).mp hId a haI b hbI hne hab
        have hih := ih (by omega) S' hS'no
        let E := ((S ×ˢ S).filter fun p => p.1 = p.2 ∨ p.1 + p.2 ∈ X).card
        let E' := ((S' ×ˢ S').filter fun p => p.1 = p.2 ∨ p.1 + p.2 ∈ X).card
        let d := Nv.card
        have hE_ge : d ^ 2 + E' ≤ E := by
          let P (a b : ℤ) := a = b ∨ a + b ∈ X
          have hP_symm {a b : ℤ} : P a b ↔ P b a := by dsimp [P]; rw [eq_comm, add_comm]
          have hsplit : E = ∑ u ∈ Nv, (N u).card + ∑ u ∈ S', (N u).card := by
            dsimp [E]; rw [hE, add_comm, sum_sdiff hNvS]
          have h1 : d ^ 2 ≤ ∑ u ∈ Nv, (N u).card :=
            (show d ^ 2 = ∑ _u ∈ Nv, d by simp [d, sq]).trans_le (sum_le_sum fun u hu => hvmin u (hNvS hu))
          have hsplit_u (u : ℤ) : (N u).card = (Nv.filter (P u)).card + (S'.filter (P u)).card := by
            have hd : Disjoint (Nv.filter (P u)) (S'.filter (P u)) := disjoint_filter_filter disjoint_sdiff_self_right
            rw [← card_union_of_disjoint hd]; congr 1; ext w
            simp only [N, S', P, mem_union, mem_filter, mem_sdiff]; tauto
          have hcross : ∑ u ∈ S', (Nv.filter (P u)).card = ∑ u ∈ Nv, (S'.filter (P u)).card := by
            simp only [card_filter]; rw [sum_comm]
            exact sum_congr rfl fun _ _ => sum_congr rfl fun _ _ => by simp [hP_symm]
          have h2 : ∑ u ∈ Nv, (Nv.filter (P u)).card ≤ d ^ 2 :=
            (sum_le_sum fun _ _ => card_filter_le Nv _).trans_eq (by simp [d, sq])
          have h3 : ∑ u ∈ S', (S'.filter (P u)).card = E' := by
            dsimp [E']; rw [hE]; exact sum_congr rfl fun _ _ => congrArg card (by ext w; simp [P, eq_comm])
          have hNv_sum : ∑ u ∈ Nv, (N u).card = ∑ u ∈ Nv, (Nv.filter (P u)).card + ∑ u ∈ Nv, (S'.filter (P u)).card := by
            rw [← sum_add_distrib]; exact sum_congr rfl fun u _ => hsplit_u u
          have hS'_sum : ∑ u ∈ S', (N u).card = ∑ u ∈ S', (Nv.filter (P u)).card + E' := by
            rw [← h3, ← sum_add_distrib]; exact sum_congr rfl fun u _ => hsplit_u u
          omega
        have hSc : d + S'.card = S.card := by
          have := card_sdiff_add_card_eq_card hNvS; dsimp [d, S'] at *; omega
        have hmul : r * S.card ^ 2 ≤ r * ((r + 1) * E) := by
          have hsq : (r : ℤ) * (d + S'.card : ℤ) ^ 2 ≤ (r : ℤ) * ((r + 1) * (d ^ 2 + E')) := by
            have hihZ : (S'.card : ℤ) ^ 2 ≤ (r : ℤ) * E' := by exact_mod_cast hih
            nlinarith [sq_nonneg ((r : ℤ) * d - S'.card)]
          have hnat : r * (d + S'.card) ^ 2 ≤ r * ((r + 1) * (d ^ 2 + E')) := by exact_mod_cast hsq
          rw [hSc] at hnat; exact hnat.trans (Nat.mul_le_mul_left _ (Nat.mul_le_mul_left _ hE_ge))
        exact Nat.le_of_mul_le_mul_left hmul (by omega)
      · rw [not_nonempty_iff_eq_empty.mp hSne]; simp
  intro S hSA
  rw [one_div, inv_mul_le_iff₀ (by positivity)]
  by_cases hS : S.card ≤ 2 * k
  · have hE : (S.card : ℝ) ^ 2 ≤ E[S] := by exact_mod_cast le_addEnergy_self (s := S)
    have hSA' : (S.card : ℝ) ≤ A.card := by exact_mod_cast card_le_card hSA
    have hSk : (S.card : ℝ) ≤ 2 * k := by exact_mod_cast hS
    have hk2 : (2 : ℝ) ≤ k := by exact_mod_cast hk
    have h4 : (2 * (k : ℝ)) ≤ 4 * K * (k : ℝ) ^ 4 := by
      have hk3 : (1 : ℝ) ≤ (k : ℝ) ^ 3 := one_le_pow₀ (by linarith)
      calc 2 * (k : ℝ) ≤ 4 * (k : ℝ) * 1 := by linarith
        _ ≤ 4 * (k : ℝ) * (K * (k : ℝ) ^ 3) := by gcongr; nlinarith
        _ = 4 * K * (k : ℝ) ^ 4 := by ring
    calc (S.card : ℝ) ^ 4 = (S.card : ℝ) * S.card * S.card ^ 2 := by ring
      _ ≤ (2 * (k : ℝ)) * A.card * E[S] := by gcongr
      _ ≤ (4 * K * (k : ℝ) ^ 4) * (A.card * E[S]) := by rw [← mul_assoc]; gcongr
  · push Not at hS
    let sp := (S ×ˢ S).filter fun p => p.1 + p.2 ∈ X
    have hE_le : ((S ×ˢ S).filter fun p => p.1 = p.2 ∨ p.1 + p.2 ∈ X).card ≤ S.card + sp.card := by
      have hsub : ((S ×ˢ S).filter fun p => p.1 = p.2 ∨ p.1 + p.2 ∈ X) ⊆ (S.image fun x => (x, x)) ∪ sp := fun p hp => by
        obtain ⟨hpS, h1 | h2⟩ := mem_filter.mp hp
        · exact mem_union_left _ (mem_image.mpr ⟨p.1, (mem_product.mp hpS).1, Prod.ext rfl h1⟩)
        · exact mem_union_right _ (mem_filter.mpr ⟨hpS, h2⟩)
      exact (card_le_card hsub).trans ((card_union_le _ _).trans (Nat.add_le_add_right card_image_le _))
    have ht : (S.card : ℝ) ^ 2 ≤ (k : ℝ) * (S.card + sp.card) := by
      exact_mod_cast (hturan k (by omega) S fun ⟨I, hIS, hIk, hId⟩ => hno ⟨I, hIS.trans hSA, hIk, hId⟩).trans
        (Nat.mul_le_mul_left k hE_le)
    have hsp : (S.card : ℝ) ^ 2 ≤ 2 * (k : ℝ) * sp.card := by
      have : (2 * k : ℝ) < S.card := by exact_mod_cast hS
      nlinarith
    have hcs : (sp.card : ℝ) ^ 2 ≤ (X.card : ℝ) * E[S] := by exact_mod_cast card_sq_le_card_mul_addEnergy S S X
    have h1 : (S.card : ℝ) ^ 4 ≤ 4 * (k : ℝ) ^ 2 * (sp.card : ℝ) ^ 2 := by nlinarith [hsp]
    have h2 : (sp.card : ℝ) ^ 2 ≤ K * A.card * E[S] := hcs.trans (mul_le_mul_of_nonneg_right hX (Nat.cast_nonneg _))
    have hk1 : (1 : ℝ) ≤ (k : ℝ) ^ 2 := one_le_pow₀ (by exact_mod_cast (show 1 ≤ k by omega))
    calc (S.card : ℝ) ^ 4 ≤ 4 * (k : ℝ) ^ 2 * (K * A.card * E[S]) := h1.trans (mul_le_mul_of_nonneg_left h2 (by positivity))
      _ ≤ 4 * (k : ℝ) ^ 4 * (K * A.card * E[S]) := by
          have : (k : ℝ) ^ 2 ≤ (k : ℝ) ^ 4 := by nlinarith
          gcongr
      _ = 4 * K * (k : ℝ) ^ 4 * (A.card * E[S]) := by ring

private lemma heavy_class_exits {U : Finset ℤ} {ν : ℝ} (hν : 0 < ν)
    (hHE : ∀ S ⊆ U, ν * (S.card : ℝ) ^ 4 ≤ U.card * E[S]) (hsize : 100 < U.card) :
    ν * U.card ≤ 16 * ((U.filter fun z => z + z ∉ U).card : ℝ) := by
  classical
  have : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
  have hdv (z : ℤ) (hz : z ≠ 0) : (2 : ℤ) ^ padicValInt 2 z ∣ z ∧ ¬ (2 : ℤ) ^ (padicValInt 2 z + 1) ∣ z :=
    ⟨padicValInt_dvd z, fun h => by rcases (padicValInt_dvd_iff (p := 2) _ z).mp h with rfl | hle; exact hz rfl; omega⟩
  suffices hm : ∃ m : ℕ, ν * U.card < 16 * ((U.filter fun z => z ≠ 0 ∧ padicValInt 2 z = m).card : ℝ) by
    obtain ⟨m, hm⟩ := hm
    let H := U.filter fun z => (2 : ℤ) ^ m ∣ z
    let C := U.filter fun z => z ≠ 0 ∧ padicValInt 2 z = m
    have hCH : C ⊆ H := fun z hz => by obtain ⟨hzU, hnz, rfl⟩ := mem_filter.mp hz; exact mem_filter.mpr ⟨hzU, padicValInt_dvd z⟩
    have hsub : (H.filter fun z => z + z ∈ U).image (fun z => z + z) ⊆ H \ C := fun z hz => by
      obtain ⟨x, hx, rfl⟩ := mem_image.mp hz; obtain ⟨hxH, hxx⟩ := mem_filter.mp hx; have hd := (mem_filter.mp hxH).2
      refine mem_sdiff.mpr ⟨mem_filter.mpr ⟨hxx, dvd_add hd hd⟩, fun hc => ?_⟩
      obtain ⟨_, hnz, hpm⟩ := mem_filter.mp hc; obtain ⟨t, ht⟩ := hd
      exact (hpm ▸ (hdv _ hnz).2) ⟨t, by rw [ht, pow_succ]; ring⟩
    have hg := card_le_card hsub
    rw [card_image_of_injective _ (fun x y h => by change x + x = y + y at h; omega), card_sdiff_of_subset hCH] at hg
    have hsum := card_filter_add_card_filter_not (s := H) (fun z => z + z ∈ U)
    have hb : (H.filter fun z => z + z ∉ U) ⊆ U.filter fun z => z + z ∉ U := fun z hz =>
      mem_filter.mpr ⟨(mem_filter.mp (mem_filter.mp hz).1).1, (mem_filter.mp hz).2⟩
    have : C.card ≤ (U.filter fun z => z + z ∉ U).card := by have := card_le_card hCH; have := card_le_card hb; omega
    have hR : (C.card : ℝ) ≤ (U.filter fun z => z + z ∉ U).card := by exact_mod_cast this
    linarith
  by_contra! hall
  let U' := U.erase 0
  have hU'nz : ∀ z ∈ U', z ≠ 0 := fun z hz => (mem_erase.mp hz).1
  have hfib (z) (hz : z ∈ U') : ((U'.filter fun w => padicValInt 2 w = padicValInt 2 z).card : ℝ) ≤ ν / 16 * U.card := by
    have hsub : (U'.filter fun w => padicValInt 2 w = padicValInt 2 z) ⊆ U.filter fun w => w ≠ 0 ∧ padicValInt 2 w = padicValInt 2 z :=
      fun w hw => by obtain ⟨hw', he⟩ := mem_filter.mp hw; exact mem_filter.mpr ⟨mem_of_mem_erase hw', (mem_erase.mp hw').1, he⟩
    have := (Nat.cast_le (α := ℝ)).mpr (card_le_card hsub); linarith [hall (padicValInt 2 z)]
  let pc := (U' ×ˢ (U' ×ˢ U')).filter fun t => padicValInt 2 t.1 = padicValInt 2 t.2.1
  have hpc : (pc.card : ℝ) ≤ (ν / 16 * U.card) * (U'.card : ℝ) ^ 2 := by
    have hcard : pc.card = ∑ a ∈ U', ∑ _c ∈ U', (U'.filter fun b => padicValInt 2 b = padicValInt 2 a).card := by
      simp only [pc, card_filter, sum_product]; refine sum_congr rfl fun a _ => ?_
      rw [sum_comm]; exact sum_congr rfl fun _ _ => sum_congr rfl fun _ _ => by simp [eq_comm]
    rw [hcard]; push_cast
    exact (sum_le_sum fun a ha => sum_le_sum fun _ _ => hfib a ha).trans_eq (by simp [sq]; ring)
  let Q := ((U' ×ˢ U') ×ˢ (U' ×ˢ U')).filter fun q => q.1.1 + q.2.1 = q.1.2 + q.2.2
  have hQ_sub : Q ⊆ (Q.filter fun q => padicValInt 2 q.1.1 = padicValInt 2 q.2.1) ∪
      (Q.filter fun q => padicValInt 2 q.1.1 = padicValInt 2 q.1.2) ∪
      (Q.filter fun q => padicValInt 2 q.1.1 = padicValInt 2 q.2.2) ∪
      (Q.filter fun q => padicValInt 2 q.2.1 = padicValInt 2 q.1.2) ∪
      (Q.filter fun q => padicValInt 2 q.2.1 = padicValInt 2 q.2.2) ∪
      (Q.filter fun q => padicValInt 2 q.1.2 = padicValInt 2 q.2.2) := fun q hq => by
    obtain ⟨hqP, heq⟩ := mem_filter.mp hq
    obtain ⟨h13, h24⟩ := mem_product.mp hqP
    obtain ⟨ha1, ha3⟩ := mem_product.mp h13; obtain ⟨ha2, ha4⟩ := mem_product.mp h24
    simp only [mem_union, mem_filter]
    by_contra hno
    let s : Finset ℤ := {q.1.1, q.2.1, q.1.2, q.2.2}
    have hs1 : q.1.1 ∈ s := by simp [s]
    have hs2 : q.2.1 ∈ s := by simp [s]
    have hs3 : q.1.2 ∈ s := by simp [s]
    have hs4 : q.2.2 ∈ s := by simp [s]
    let m := (s.image (padicValInt 2)).min' ⟨_, mem_image_of_mem _ hs1⟩
    obtain ⟨u, hu, hum⟩ := mem_image.mp (min'_mem (s.image (padicValInt 2)) _)
    have hdiv (x : ℤ) (hx : x ∈ s) (hne : padicValInt 2 x ≠ m) : (2 : ℤ) ^ (m + 1) ∣ x :=
      (padicValInt_dvd_iff (p := 2) (m + 1) x).mpr (Or.inr (by have := min'_le _ _ (mem_image_of_mem (padicValInt 2) hx); omega))
    have hnot : ¬ (2 : ℤ) ^ (m + 1) ∣ u := by
      have hunz : u ≠ 0 := by rcases (by simpa [s] using hu : u = q.1.1 ∨ u = q.2.1 ∨ u = q.1.2 ∨ u = q.2.2) with rfl | rfl | rfl | rfl <;> exact hU'nz _ (by assumption)
      have hum' : padicValInt 2 u = m := hum
      rw [← hum']; exact (hdv u hunz).2
    have hd_all : ∀ a b c d : ℤ, a + b = c + d → a ∈ s → b ∈ s → c ∈ s → d ∈ s →
        padicValInt 2 a = m → padicValInt 2 b ≠ m → padicValInt 2 c ≠ m → padicValInt 2 d ≠ m →
        (2 : ℤ) ^ (m + 1) ∣ a := fun a b c d hab _ hb hc hd _ hbm hcm hdm =>
      (show a = c + d - b by omega) ▸ dvd_sub (dvd_add (hdiv c hc hcm) (hdiv d hd hdm)) (hdiv b hb hbm)
    rcases (by simpa [s] using hu : u = q.1.1 ∨ u = q.2.1 ∨ u = q.1.2 ∨ u = q.2.2) with rfl | rfl | rfl | rfl
    · exact hnot (hd_all q.1.1 q.2.1 q.1.2 q.2.2 heq hs1 hs2 hs3 hs4 hum
        (fun h => hno (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl ⟨hq, hum.trans h.symm⟩))))))
        (fun h => hno (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr ⟨hq, hum.trans h.symm⟩))))))
        (fun h => hno (Or.inl (Or.inl (Or.inl (Or.inr ⟨hq, hum.trans h.symm⟩))))))
    · exact hnot (hd_all q.2.1 q.1.1 q.1.2 q.2.2 (by omega) hs2 hs1 hs3 hs4 hum
        (fun h => hno (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl ⟨hq, h.trans hum.symm⟩))))))
        (fun h => hno (Or.inl (Or.inl (Or.inr ⟨hq, hum.trans h.symm⟩))))
        (fun h => hno (Or.inl (Or.inr ⟨hq, hum.trans h.symm⟩))))
    · exact hnot (hd_all q.1.2 q.2.2 q.1.1 q.2.1 heq.symm hs3 hs4 hs1 hs2 hum
        (fun h => hno (Or.inr ⟨hq, hum.trans h.symm⟩))
        (fun h => hno (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr ⟨hq, h.trans hum.symm⟩))))))
        (fun h => hno (Or.inl (Or.inl (Or.inr ⟨hq, h.trans hum.symm⟩)))))
    · exact hnot (hd_all q.2.2 q.1.2 q.1.1 q.2.1 (by omega) hs4 hs3 hs1 hs2 hum
        (fun h => hno (Or.inr ⟨hq, h.trans hum.symm⟩))
        (fun h => hno (Or.inl (Or.inl (Or.inl (Or.inr ⟨hq, h.trans hum.symm⟩)))))
        (fun h => hno (Or.inl (Or.inr ⟨hq, h.trans hum.symm⟩))))
  have hle_pc (f : ((ℤ × ℤ) × (ℤ × ℤ)) → ℤ × ℤ × ℤ) (P : ((ℤ × ℤ) × (ℤ × ℤ)) → Prop) [DecidablePred P]
      (hm : ∀ q ∈ Q.filter P, f q ∈ pc) (hi : ∀ q1 ∈ Q.filter P, ∀ q2 ∈ Q.filter P, f q1 = f q2 → q1 = q2) :
      (Q.filter P).card ≤ pc.card := card_le_card_of_injOn f (fun q hq => hm q hq) (fun q1 h1 q2 h2 h => hi q1 h1 q2 h2 h)
  have mk (g1 g2 g3 : ((ℤ × ℤ) × (ℤ × ℤ)) → ℤ) (hg1 : ∀ q ∈ Q, g1 q ∈ U') (hg2 : ∀ q ∈ Q, g2 q ∈ U') (hg3 : ∀ q ∈ Q, g3 q ∈ U')
      (hinj : ∀ q1 q2 : (ℤ × ℤ) × (ℤ × ℤ), q1.1.1 + q1.2.1 = q1.1.2 + q1.2.2 → q2.1.1 + q2.2.1 = q2.1.2 + q2.2.2 →
        g1 q1 = g1 q2 → g2 q1 = g2 q2 → g3 q1 = g3 q2 → q1 = q2) :
      (Q.filter fun q => padicValInt 2 (g1 q) = padicValInt 2 (g2 q)).card ≤ pc.card :=
    hle_pc (fun q => (g1 q, g2 q, g3 q)) _
      (fun q hq => by obtain ⟨hqQ, hv⟩ := mem_filter.mp hq; exact mem_filter.mpr ⟨mem_product.mpr ⟨hg1 q hqQ, mem_product.mpr ⟨hg2 q hqQ, hg3 q hqQ⟩⟩, hv⟩)
      (fun q1 h1 q2 h2 h => hinj q1 q2 (mem_filter.mp (mem_filter.mp h1).1).2 (mem_filter.mp (mem_filter.mp h2).1).2
        (congrArg Prod.fst h) (congrArg (fun t => t.2.1) h) (congrArg (fun t => t.2.2) h))
  have m1 (q) (hq : q ∈ Q) : q.1.1 ∈ U' := (mem_product.mp (mem_product.mp (mem_filter.mp hq).1).1).1
  have m2 (q) (hq : q ∈ Q) : q.2.1 ∈ U' := (mem_product.mp (mem_product.mp (mem_filter.mp hq).1).2).1
  have m3 (q) (hq : q ∈ Q) : q.1.2 ∈ U' := (mem_product.mp (mem_product.mp (mem_filter.mp hq).1).1).2
  have m4 (q) (hq : q ∈ Q) : q.2.2 ∈ U' := (mem_product.mp (mem_product.mp (mem_filter.mp hq).1).2).2
  have h12 := mk (·.1.1) (·.2.1) (·.1.2) m1 m2 m3 (fun _ _ _ _ a b c => Prod.ext (Prod.ext a c) (Prod.ext b (by omega)))
  have h13 := mk (·.1.1) (·.1.2) (·.2.1) m1 m3 m2 (fun _ _ _ _ a c b => Prod.ext (Prod.ext a c) (Prod.ext b (by omega)))
  have h14 := mk (·.1.1) (·.2.2) (·.2.1) m1 m4 m2 (fun _ _ _ _ a d b => Prod.ext (Prod.ext a (by omega)) (Prod.ext b d))
  have h23 := mk (·.2.1) (·.1.2) (·.1.1) m2 m3 m1 (fun _ _ _ _ b c a => Prod.ext (Prod.ext a c) (Prod.ext b (by omega)))
  have h24 := mk (·.2.1) (·.2.2) (·.1.1) m2 m4 m1 (fun _ _ _ _ b d a => Prod.ext (Prod.ext a (by omega)) (Prod.ext b d))
  have h34 := mk (·.1.2) (·.2.2) (·.1.1) m3 m4 m1 (fun _ _ _ _ c d a => Prod.ext (Prod.ext a c) (Prod.ext (by omega) d))
  have hQ_le : Q.card ≤ 6 * pc.card := by
    have := card_le_card hQ_sub
    have u1 := card_union_le (Q.filter fun q => padicValInt 2 q.1.1 = padicValInt 2 q.2.1) (Q.filter fun q => padicValInt 2 q.1.1 = padicValInt 2 q.1.2)
    have u2 := card_union_le ((Q.filter fun q => padicValInt 2 q.1.1 = padicValInt 2 q.2.1) ∪ (Q.filter fun q => padicValInt 2 q.1.1 = padicValInt 2 q.1.2)) (Q.filter fun q => padicValInt 2 q.1.1 = padicValInt 2 q.2.2)
    have u3 := card_union_le (((Q.filter fun q => padicValInt 2 q.1.1 = padicValInt 2 q.2.1) ∪ (Q.filter fun q => padicValInt 2 q.1.1 = padicValInt 2 q.1.2)) ∪ (Q.filter fun q => padicValInt 2 q.1.1 = padicValInt 2 q.2.2)) (Q.filter fun q => padicValInt 2 q.2.1 = padicValInt 2 q.1.2)
    have u4 := card_union_le ((((Q.filter fun q => padicValInt 2 q.1.1 = padicValInt 2 q.2.1) ∪ (Q.filter fun q => padicValInt 2 q.1.1 = padicValInt 2 q.1.2)) ∪ (Q.filter fun q => padicValInt 2 q.1.1 = padicValInt 2 q.2.2)) ∪ (Q.filter fun q => padicValInt 2 q.2.1 = padicValInt 2 q.1.2)) (Q.filter fun q => padicValInt 2 q.2.1 = padicValInt 2 q.2.2)
    have u5 := card_union_le (((((Q.filter fun q => padicValInt 2 q.1.1 = padicValInt 2 q.2.1) ∪ (Q.filter fun q => padicValInt 2 q.1.1 = padicValInt 2 q.1.2)) ∪ (Q.filter fun q => padicValInt 2 q.1.1 = padicValInt 2 q.2.2)) ∪ (Q.filter fun q => padicValInt 2 q.2.1 = padicValInt 2 q.1.2)) ∪ (Q.filter fun q => padicValInt 2 q.2.1 = padicValInt 2 q.2.2)) (Q.filter fun q => padicValInt 2 q.1.2 = padicValInt 2 q.2.2)
    omega
  have hElb : ν * (U'.card : ℝ) ^ 4 ≤ U.card * (Q.card : ℝ) := hHE U' (erase_subset _ _)
  have hQ_R : (Q.card : ℝ) ≤ 6 * (ν / 16 * U.card * (U'.card : ℝ) ^ 2) :=
    ((Nat.cast_le (α := ℝ)).mpr hQ_le).trans (by push_cast; linarith)
  have hU'c : (U.card : ℝ) - 1 ≤ U'.card := by
    have hnat : U.card ≤ U'.card + 1 := by
      dsimp [U']; by_cases h0 : (0 : ℤ) ∈ U
      · rw [card_erase_of_mem h0]; omega
      · rw [erase_eq_of_notMem h0]; omega
    have hR : (U.card : ℝ) ≤ U'.card + 1 := by exact_mod_cast hnat
    linarith
  have h100 : (100 : ℝ) < U.card := by exact_mod_cast hsize
  have hU'pos : (0 : ℝ) < U'.card := by linarith
  have hpos : 0 < ν * (U'.card : ℝ) ^ 2 := by positivity
  have hcomb : ν * (U'.card : ℝ) ^ 4 ≤ 3 / 8 * ν * (U.card : ℝ) ^ 2 * (U'.card : ℝ) ^ 2 := by
    have := mul_le_mul_of_nonneg_left hQ_R (Nat.cast_nonneg (α := ℝ) U.card); linarith
  have hsq : (U'.card : ℝ) ^ 2 ≤ 3 / 8 * (U.card : ℝ) ^ 2 :=
    le_of_mul_le_mul_right (by linarith : (U'.card : ℝ) ^ 2 * (ν * (U'.card : ℝ) ^ 2) ≤ _) hpos
  nlinarith

private lemma balog_szemeredi_gowers {A : Finset ℤ} {c : ℝ}
    (hA : A.Nonempty) (hc0 : 0 < c) (hE : c * (A.card : ℝ) ^ 3 ≤ E[A]) :
    ∃ A' ⊆ A, A'.Nonempty ∧ (c / 8) * A.card ≤ A'.card ∧ ((A' - A').card : ℝ) ≤ (4194304 / c ^ 10) * A'.card := by
  classical
  let n := A.card; have hn : (0 : ℝ) < n := Nat.cast_pos.mpr hA.card_pos
  let rep (s : ℤ) := (A ×ˢ A).filter fun p => p.1 + p.2 = s
  have hrep_le (s : ℤ) : (rep s).card ≤ n := card_le_card_of_injOn Prod.fst
    (fun p hp => (mem_product.mp (mem_filter.mp hp).1).1) (fun p1 h1 p2 h2 h => Prod.ext h (by have := (mem_filter.mp h1).2; have := (mem_filter.mp h2).2; omega))
  have hE_eq : (E[A] : ℝ) = ∑ s ∈ A + A, ((rep s).card : ℝ) ^ 2 := by
    have hnat : E[A] = ∑ s ∈ A + A, (rep s).card ^ 2 := by
      have h1 : E[A] = ((A + A).sigma fun s => rep s ×ˢ rep s).card :=
        card_bij (fun q _ => ⟨q.1.1 + q.2.1, ((q.1.1, q.2.1), (q.1.2, q.2.2))⟩)
          (fun q hq => by
            obtain ⟨hqP, hEq⟩ := mem_filter.mp hq; obtain ⟨h1, h2⟩ := mem_product.mp hqP
            obtain ⟨ha1, ha2⟩ := mem_product.mp h1; obtain ⟨hb1, hb2⟩ := mem_product.mp h2
            exact mem_sigma.mpr ⟨add_mem_add ha1 hb1, mem_product.mpr ⟨mem_filter.mpr ⟨mem_product.mpr ⟨ha1, hb1⟩, rfl⟩,
              mem_filter.mpr ⟨mem_product.mpr ⟨ha2, hb2⟩, hEq.symm⟩⟩⟩)
          (fun _ _ _ _ h => by
            have h2 := eq_of_heq (Sigma.mk.inj_iff.mp h).2
            exact Prod.ext (Prod.ext (congrArg (·.1.1) h2) (congrArg (·.2.1) h2)) (Prod.ext (congrArg (·.1.2) h2) (congrArg (·.2.2) h2)))
          (fun ⟨s, ⟨⟨a1, b1⟩, ⟨a2, b2⟩⟩⟩ hm => by
            obtain ⟨hp1, hp2⟩ := mem_product.mp (mem_sigma.mp hm).2
            obtain ⟨h1A, e1⟩ := mem_filter.mp hp1; obtain ⟨h2A, e2⟩ := mem_filter.mp hp2
            exact ⟨((a1, a2), (b1, b2)), mem_filter.mpr ⟨mem_product.mpr ⟨mem_product.mpr ⟨(mem_product.mp h1A).1, (mem_product.mp h2A).1⟩,
              mem_product.mpr ⟨(mem_product.mp h1A).2, (mem_product.mp h2A).2⟩⟩, e1.trans e2.symm⟩, Sigma.ext e1 (heq_of_eq rfl)⟩)
      rw [h1, card_sigma]; exact sum_congr rfl fun _ _ => by rw [card_product, sq]
    exact_mod_cast hnat
  have hsum_rep : ∑ s ∈ A + A, ((rep s).card : ℝ) = (n : ℝ) ^ 2 := by
    have hnat : ∑ s ∈ A + A, (rep s).card = (A ×ˢ A).card := by
      rw [← card_biUnion (fun _ _ _ _ h => disjoint_left.mpr fun _ h1 h2 => h ((mem_filter.mp h1).2.symm.trans (mem_filter.mp h2).2))]
      congr 1; ext p; simp only [mem_biUnion, rep, mem_filter]
      exact ⟨fun ⟨_, _, hp, _⟩ => hp, fun hp => ⟨p.1 + p.2, add_mem_add (mem_product.mp hp).1 (mem_product.mp hp).2, hp, rfl⟩⟩
    rw [card_product, ← sq] at hnat; exact_mod_cast hnat
  let δ := c / 2; have hδ : 0 < δ := by positivity
  let Spop := (A + A).filter fun s => δ * n ≤ (rep s).card
  have hnonpop : ∑ s ∈ (A + A) \ Spop, ((rep s).card : ℝ) ^ 2 ≤ δ * (n : ℝ) ^ 3 :=
    calc _ ≤ ∑ s ∈ (A + A) \ Spop, (δ * n) * (rep s).card := sum_le_sum fun s hs => by
            obtain ⟨h1, h2⟩ := mem_sdiff.mp hs; rw [sq]
            exact mul_le_mul_of_nonneg_right (le_of_not_ge fun h => h2 (mem_filter.mpr ⟨h1, h⟩)) (Nat.cast_nonneg _)
      _ = δ * n * ∑ s ∈ (A + A) \ Spop, ((rep s).card : ℝ) := (mul_sum _ _ _).symm
      _ ≤ δ * n * ∑ s ∈ A + A, ((rep s).card : ℝ) := mul_le_mul_of_nonneg_left (sum_le_sum_of_subset_of_nonneg sdiff_subset fun _ _ _ => Nat.cast_nonneg _) (by positivity)
      _ = δ * (n : ℝ) ^ 3 := by rw [hsum_rep]; ring
  have hpop_sq : δ * (n : ℝ) ^ 3 ≤ ∑ s ∈ Spop, ((rep s).card : ℝ) ^ 2 := by
    have := sum_sdiff (filter_subset (fun s => δ * n ≤ ((rep s).card : ℝ)) (A + A)) (f := fun s => ((rep s).card : ℝ) ^ 2)
    dsimp [δ] at hnonpop ⊢; linarith
  have hpop_sum : δ * (n : ℝ) ^ 2 ≤ ∑ s ∈ Spop, ((rep s).card : ℝ) := by
    have h1 : ∑ s ∈ Spop, ((rep s).card : ℝ) ^ 2 ≤ n * ∑ s ∈ Spop, ((rep s).card : ℝ) := by
      rw [mul_sum]; exact sum_le_sum fun s _ => by rw [sq]; exact mul_le_mul_of_nonneg_right (by exact_mod_cast hrep_le s) (Nat.cast_nonneg _)
    nlinarith only [hpop_sq, h1, hn]
  have hSpop_card : (Spop.card : ℝ) * δ ≤ n := by
    have h1 : (Spop.card : ℝ) * (δ * n) ≤ ∑ s ∈ Spop, ((rep s).card : ℝ) :=
      (by simp : _ = ∑ _s ∈ Spop, (δ * (n : ℝ))).trans_le (sum_le_sum fun s hs => (mem_filter.mp hs).2)
    have h2 : ∑ s ∈ Spop, ((rep s).card : ℝ) ≤ (n : ℝ) ^ 2 :=
      (sum_le_sum_of_subset_of_nonneg (filter_subset _ _) fun _ _ _ => Nat.cast_nonneg _).trans_eq hsum_rep
    nlinarith only [h1, h2, hn]
  let NL (b : ℤ) := A.filter fun a => a + b ∈ Spop
  let NR (a : ℤ) := A.filter fun b => a + b ∈ Spop
  have hsum_NL : ∑ b ∈ A, ((NL b).card : ℝ) = ∑ s ∈ Spop, ((rep s).card : ℝ) := by
    have h1 : ((A ×ˢ A).filter fun p => p.1 + p.2 ∈ Spop).card = ∑ s ∈ Spop, (rep s).card := by
      rw [← card_biUnion (fun _ _ _ _ h => disjoint_left.mpr fun _ h1 h2 => h ((mem_filter.mp h1).2.symm.trans (mem_filter.mp h2).2))]
      congr 1; ext p; simp only [rep, mem_biUnion, mem_filter]
      exact ⟨fun ⟨hp, hs⟩ => ⟨p.1 + p.2, hs, hp, rfl⟩, fun ⟨_, hs, hp, he⟩ => ⟨hp, he ▸ hs⟩⟩
    have h2 : ((A ×ˢ A).filter fun p => p.1 + p.2 ∈ Spop).card = ∑ b ∈ A, (NL b).card := by
      simp only [NL, card_filter, sum_product_right]
    exact_mod_cast h2.symm.trans h1
  have hsum_NL_sq : δ ^ 2 * (n : ℝ) ^ 3 ≤ ∑ b ∈ A, ((NL b).card : ℝ) ^ 2 := by
    have hcs := sq_sum_le_card_mul_sum_sq (s := A) (f := fun b => ((NL b).card : ℝ))
    have h1 : (δ * (n : ℝ) ^ 2) ^ 2 ≤ (∑ b ∈ A, ((NL b).card : ℝ)) ^ 2 := by rw [hsum_NL]; gcongr
    nlinarith only [hcs, h1, hn]
  let γ := δ ^ 2 / 16; have hγ : 0 < γ := by positivity
  let bad (a a' : ℤ) : Prop := ((NR a ∩ NR a').card : ℝ) < γ * n
  let Y (b : ℤ) := ((NL b ×ˢ NL b).filter fun p => bad p.1 p.2).card
  have hsum_Y : ∑ b ∈ A, (Y b : ℝ) ≤ γ * (n : ℝ) ^ 3 := by
    have hswap : ∑ b ∈ A, Y b = ∑ p ∈ (A ×ˢ A).filter fun p => bad p.1 p.2, (NR p.1 ∩ NR p.2).card := by
      have h1 (b : ℤ) : Y b = ∑ p ∈ A ×ˢ A, if bad p.1 p.2 ∧ p.1 + b ∈ Spop ∧ p.2 + b ∈ Spop then 1 else 0 := by
        dsimp [Y]; rw [show (NL b ×ˢ NL b).filter (fun p => bad p.1 p.2) = (A ×ˢ A).filter (fun p => bad p.1 p.2 ∧ p.1 + b ∈ Spop ∧ p.2 + b ∈ Spop) by
          ext ⟨_, _⟩; simp [NL]; tauto, card_filter]
      simp_rw [h1]; rw [sum_comm, sum_filter]
      refine sum_congr rfl fun p _ => ?_
      by_cases hb : bad p.1 p.2
      · simp only [hb, true_and, ↓reduceIte]
        rw [show NR p.1 ∩ NR p.2 = A.filter (fun b => p.1 + b ∈ Spop ∧ p.2 + b ∈ Spop) by ext b; simp [NR]; tauto, card_filter]
      · simp [hb]
    have hswapR : ∑ b ∈ A, (Y b : ℝ) = ∑ p ∈ (A ×ˢ A).filter fun p => bad p.1 p.2, ((NR p.1 ∩ NR p.2).card : ℝ) := by exact_mod_cast hswap
    rw [hswapR]
    calc _ ≤ ∑ _p ∈ (A ×ˢ A).filter fun p => bad p.1 p.2, (γ * n) := sum_le_sum fun p hp => (mem_filter.mp hp).2.le
      _ ≤ ((A ×ˢ A).card : ℝ) * (γ * n) := by simp only [sum_const, nsmul_eq_mul]; exact mul_le_mul_of_nonneg_right (Nat.cast_le.mpr (card_filter_le _ _)) (by positivity)
      _ = γ * (n : ℝ) ^ 3 := by rw [card_product]; push_cast; ring
  obtain ⟨b0, _, hb0⟩ : ∃ b0 ∈ A, 1 / 16 * δ ^ 2 * (n : ℝ) ^ 2 ≤ 1 / 8 * ((NL b0).card : ℝ) ^ 2 - Y b0 := by
    by_contra! hall
    have hlt := sum_lt_sum_of_nonempty hA hall
    rw [sum_sub_distrib, ← mul_sum, sum_const, nsmul_eq_mul] at hlt; dsimp [γ] at hsum_Y
    linarith only [hlt, hsum_NL_sq, hsum_Y]
  let NL0 := NL b0
  have hNL0_ge : δ / 2 * n ≤ NL0.card := by
    nlinarith only [hb0, hδ, hn, Nat.cast_nonneg (α := ℝ) NL0.card, Nat.cast_nonneg (α := ℝ) (Y b0)]
  have hNL0_pos : (0 : ℝ) < NL0.card := lt_of_lt_of_le (by positivity) hNL0_ge
  have hY0 : ∑ a ∈ NL0, ((NL0.filter fun a' => bad a a').card : ℝ) ≤ 1 / 8 * (NL0.card : ℝ) ^ 2 := by
    have hy : (Y b0 : ℝ) = ∑ a ∈ NL0, ((NL0.filter fun a' => bad a a').card : ℝ) := by
      exact_mod_cast (show Y b0 = ∑ a ∈ NL0, (NL0.filter fun a' => bad a a').card by
        simp only [Y, NL0, card_filter, sum_product])
    nlinarith only [hb0, hy, sq_nonneg δ, sq_nonneg (n : ℝ)]
  let A' := NL0.filter fun a => ((NL0.filter fun a' => bad a a').card : ℝ) ≤ 1 / 4 * NL0.card
  have hA'_card : 1 / 2 * NL0.card ≤ (A'.card : ℝ) := by
    let bv := NL0 \ A'
    have hbv : (bv.card : ℝ) * (1 / 4 * NL0.card) ≤ 1 / 8 * (NL0.card : ℝ) ^ 2 :=
      ((by simp : _ = ∑ _a ∈ bv, (1 / 4 * (NL0.card : ℝ))).trans_le (sum_le_sum fun a ha =>
        le_of_not_ge fun h => (mem_sdiff.mp ha).2 (mem_filter.mpr ⟨(mem_sdiff.mp ha).1, h⟩))).trans
        ((sum_le_sum_of_subset_of_nonneg sdiff_subset fun _ _ _ => Nat.cast_nonneg _).trans hY0)
    have hpart : (A'.card : ℝ) + bv.card = NL0.card := by
      have hcard : bv.card + A'.card = NL0.card := card_sdiff_add_card_eq_card (filter_subset _ NL0)
      exact_mod_cast (by omega : A'.card + bv.card = NL0.card)
    nlinarith only [hbv, hpart, hNL0_pos]
  have hA'_ge : δ / 4 * n ≤ A'.card := by linarith only [hA'_card, hNL0_ge]
  have hA'_ne : A'.Nonempty := card_pos.mp (Nat.cast_pos.mp (lt_of_lt_of_le (by positivity) hA'_ge))
  let Q4 := (Spop ×ˢ Spop) ×ˢ (Spop ×ˢ Spop)
  let fib (d : ℤ) := Q4.filter fun q => q.1.1 - q.1.2 + q.2.1 - q.2.2 = d
  have hfib_lb : ∀ d ∈ A' - A', δ / 4 * γ ^ 2 * (n : ℝ) ^ 3 ≤ (fib d).card := fun d hd => by
    obtain ⟨a1, ha1, a2, ha2, hda⟩ := mem_sub.mp hd
    let g3 := NL0.filter fun a3 => ¬ bad a1 a3 ∧ ¬ bad a3 a2
    have hg3 : 1 / 2 * NL0.card ≤ (g3.card : ℝ) := by
      let B1 := NL0.filter (bad a1); let B2 := NL0.filter (bad a2)
      have hsub : NL0 \ g3 ⊆ B1 ∪ B2 := fun a3 ha3 => by
        obtain ⟨h1, h2⟩ := mem_sdiff.mp ha3; simp only [g3, mem_filter, not_and, not_not] at h2
        by_cases hb : bad a1 a3
        · exact mem_union_left _ (mem_filter.mpr ⟨h1, hb⟩)
        · exact mem_union_right _ (mem_filter.mpr ⟨h1, by simpa [bad, inter_comm] using h2 h1 hb⟩)
      have hdl : ((NL0 \ g3).card : ℝ) ≤ (B1.card : ℝ) + B2.card := by exact_mod_cast (card_le_card hsub).trans (card_union_le _ _)
      have hp : (g3.card : ℝ) + (NL0 \ g3).card = NL0.card := by
        have hc : (NL0 \ g3).card + g3.card = NL0.card := card_sdiff_add_card_eq_card (filter_subset _ NL0)
        exact_mod_cast (by omega : g3.card + (NL0 \ g3).card = NL0.card)
      linarith [(mem_filter.mp ha1).2, (mem_filter.mp ha2).2]
    let paths := g3.sigma fun a3 => (NR a1 ∩ NR a3) ×ˢ (NR a3 ∩ NR a2)
    have hpc : δ / 4 * γ ^ 2 * (n : ℝ) ^ 3 ≤ paths.card := by
      have hpeq : (paths.card : ℝ) = ∑ a3 ∈ g3, ((NR a1 ∩ NR a3).card : ℝ) * (NR a3 ∩ NR a2).card := by
        rw [card_sigma]; push_cast; exact sum_congr rfl fun _ _ => by rw [card_product]; push_cast; rfl
      rw [hpeq]
      have hlo : δ / 4 * γ ^ 2 * (n : ℝ) ^ 3 ≤ (g3.card : ℝ) * ((γ * n) * (γ * n)) := by
        calc δ / 4 * γ ^ 2 * (n : ℝ) ^ 3 = (δ / 4 * n) * ((γ * n) * (γ * n)) := by ring
          _ ≤ (g3.card : ℝ) * ((γ * n) * (γ * n)) := mul_le_mul_of_nonneg_right (by linarith) (by positivity)
      have hsum : (g3.card : ℝ) * ((γ * n) * (γ * n)) ≤ ∑ a3 ∈ g3, ((NR a1 ∩ NR a3).card : ℝ) * (NR a3 ∩ NR a2).card := by
        rw [← nsmul_eq_mul, ← sum_const]
        exact sum_le_sum fun a3 ha3 => by
          obtain ⟨_, h1, h2⟩ := mem_filter.mp ha3; exact mul_le_mul (not_lt.mp h1) (not_lt.mp h2) (mul_nonneg hγ.le hn.le) (Nat.cast_nonneg _)
      exact hlo.trans hsum
    have hinj : paths.card ≤ (fib d).card := card_le_card_of_injOn (fun t => ((a1 + t.2.1, t.1 + t.2.1), (t.1 + t.2.2, a2 + t.2.2)))
      (fun t ht => by
        obtain ⟨_, hp⟩ := mem_sigma.mp ht; obtain ⟨hb1, hb2⟩ := mem_product.mp hp
        refine mem_filter.mpr ⟨mem_product.mpr ⟨mem_product.mpr ⟨(mem_filter.mp (mem_inter.mp hb1).1).2,
          (mem_filter.mp (mem_inter.mp hb1).2).2⟩, mem_product.mpr ⟨(mem_filter.mp (mem_inter.mp hb2).1).2,
          (mem_filter.mp (mem_inter.mp hb2).2).2⟩⟩, by dsimp; omega⟩)
      (fun t1 _ t2 _ h => by
        dsimp only at h
        have e1 : a1 + t1.2.1 = a1 + t2.2.1 := congrArg (·.1.1) h
        have e2 : t1.1 + t1.2.1 = t2.1 + t2.2.1 := congrArg (·.1.2) h
        have e4 : a2 + t1.2.2 = a2 + t2.2.2 := congrArg (·.2.2) h
        exact Sigma.ext (by omega) (heq_of_eq (Prod.ext (by omega) (by omega))))
    exact hpc.trans (by exact_mod_cast hinj)
  have hdiff : ((A' - A').card : ℝ) * (δ / 4 * γ ^ 2 * (n : ℝ) ^ 3) ≤ (Spop.card : ℝ) ^ 4 := by
    have hsum : ∑ d ∈ A' - A', ((fib d).card : ℝ) ≤ (Spop.card : ℝ) ^ 4 := by
      have hnat : ∑ d ∈ A' - A', (fib d).card ≤ Q4.card := by
        rw [← card_biUnion (fun _ _ _ _ h => disjoint_left.mpr fun _ h1 h2 => h ((mem_filter.mp h1).2.symm.trans (mem_filter.mp h2).2))]
        exact card_le_card fun _ hq => (mem_filter.mp (mem_biUnion.mp hq).choose_spec.2).1
      rw [show Q4.card = Spop.card ^ 4 by simp only [Q4, card_product]; ring] at hnat; exact_mod_cast hnat
    exact ((by simp : _ = ∑ _d ∈ A' - A', (δ / 4 * γ ^ 2 * (n : ℝ) ^ 3)).trans_le (sum_le_sum hfib_lb)).trans hsum
  refine ⟨A', (filter_subset _ _).trans (filter_subset _ _), hA'_ne, by dsimp [δ] at hA'_ge; linarith only [hA'_ge], ?_⟩
  have hS4 : (Spop.card : ℝ) ^ 4 * δ ^ 4 ≤ (n : ℝ) ^ 4 := by
    rw [← mul_pow]; exact pow_le_pow_left₀ (by positivity) hSpop_card 4
  have h1 : ((A' - A').card : ℝ) * (δ ^ 9 / 1024) * (n : ℝ) ^ 3 ≤ (n : ℝ) ^ 4 := by
    have hm := mul_le_mul_of_nonneg_right hdiff (pow_nonneg hδ.le 4)
    have hl : ((A' - A').card : ℝ) * (δ / 4 * γ ^ 2 * (n : ℝ) ^ 3) * δ ^ 4 = ((A' - A').card : ℝ) * (δ ^ 9 / 1024) * (n : ℝ) ^ 3 := by dsimp [γ]; ring
    linarith only [hm, hl, hS4]
  have h2 : ((A' - A').card : ℝ) * (δ ^ 9 / 1024) ≤ n := le_of_mul_le_mul_right (by linarith only [h1] : _ * (n : ℝ) ^ 3 ≤ n * (n : ℝ) ^ 3) (pow_pos hn 3)
  have h3 : ((A' - A').card : ℝ) * (c ^ 10 / 4194304) ≤ A'.card := by
    have hm : δ / 4 * (((A' - A').card : ℝ) * (δ ^ 9 / 1024)) ≤ δ / 4 * n := mul_le_mul_of_nonneg_left h2 (by positivity)
    have heq : δ / 4 * (((A' - A').card : ℝ) * (δ ^ 9 / 1024)) = ((A' - A').card : ℝ) * (c ^ 10 / 4194304) := by dsimp [δ]; ring
    linarith only [hm, heq, hA'_ge]
  rw [div_mul_eq_mul_div, le_div_iff₀ (pow_pos hc0 10)]; linarith only [h3]

theorem beker_of_cyclic_density (density : CyclicDensityEstimate) :
    ∀ c : ℝ, 0 < c → c < 1 / 68 → ∀ᶠ n : ℕ in Filter.atTop, Real.log (n : ℝ) ^ (1 + c) ≤ (Erdos787.g ℝ n : ℝ) := by
  classical
  open Filter in
  obtain ⟨C, hC, hdens⟩ := density
  have hextract : ∀ d : ℝ, 68 < d → ∀ᶠ k : ℕ in atTop, ∀ U V : Finset ℤ, U ⊆ V →
      Real.exp ((k : ℝ) ^ d) ≤ U.card → ((V \ U).card : ℝ) ≤ 1 / (k : ℝ) ^ 29 * U.card →
      ∃ S ⊆ U, S.card = k ∧ Disjoint S.restrictedSumset V := by
    intro d hd
    obtain ⟨b, hb, hbd⟩ := exists_between hd
    let L : ℝ := C * (1205 + 1 : ℝ) ^ 16
    have hL : 0 < L := by dsimp [L]; positivity
    have hlog := (isLittleO_log_rpow_rpow_atTop 16 (sub_pos.mpr hb)).bound (one_div_pos.mpr hL)
    have hpoly := (isLittleO_rpow_exp_atTop (300 : ℝ)).bound (by norm_num : (0 : ℝ) < 1 / 22)
    have hrat := ((tendsto_rpow_atTop (sub_pos.mpr hbd)).comp (tendsto_natCast_atTop_atTop (R := ℝ))).eventually_ge_atTop 3
    filter_upwards [tendsto_natCast_atTop_atTop.eventually hlog, tendsto_natCast_atTop_atTop.eventually hpoly,
      hrat, eventually_ge_atTop (4194304 : ℕ)] with k hlogk hpolyk hratk hk
    intro U V hUV hsize hdiff; by_contra hno
    let t : ℝ := k
    have ht : 4194304 ≤ t := by dsimp [t]; exact_mod_cast hk
    have ht1 : 1 ≤ t := by linarith
    have ht0 : 0 < t := by linarith
    have hkd : t ≤ t ^ d := by simpa using Real.rpow_le_rpow_of_exponent_le ht1 (by linarith : (1 : ℝ) ≤ d)
    have hUbig : 100 < U.card := by exact_mod_cast (show (100 : ℝ) < U.card by linarith [Real.add_one_le_exp (t ^ d)])
    have hUp : (0 : ℝ) < U.card := by exact_mod_cast (show 0 < U.card by omega)
    have hVU : ((V \ U).card : ℝ) + U.card = V.card := by exact_mod_cast card_sdiff_add_card_eq_card hUV
    have hV2 : (V.card : ℝ) ≤ 2 * U.card := by
      have : 1 / t ^ 29 ≤ 1 := (div_le_one (by positivity)).mpr (one_le_pow₀ ht1)
      nlinarith [mul_le_mul_of_nonneg_right this hUp.le]
    have hHE := hereditarilyEnergetic_of_summing (by omega : 2 ≤ k) (by norm_num : (1 : ℝ) ≤ 2) hV2 hno
    have hHE' : ∀ S ⊆ U, 1 / (8 * t ^ 4) * (S.card : ℝ) ^ 4 ≤ U.card * E[S] := by
      simpa only [t, show (4 : ℝ) * 2 = 8 by norm_num] using hHE
    have hE := heavy_class_exits (by positivity) hHE' hUbig
    let E := U.filter fun z => z + z ∉ U; let W := U.filter fun z => z + z ∉ V
    have hEcard : E.card ≤ W.card + (V \ U).card := by
      have h1 : E ⊆ W ∪ (E.filter fun z => z + z ∈ V) := fun z hz => by
        by_cases hv : z + z ∈ V
        · exact mem_union_right _ (mem_filter.mpr ⟨hz, hv⟩)
        · exact mem_union_left _ (mem_filter.mpr ⟨(mem_filter.mp hz).1, hv⟩)
      have h2 : (E.filter fun z => z + z ∈ V).card ≤ (V \ U).card := card_le_card_of_injOn (fun z : ℤ => z + z)
        (fun z hz => Finset.mem_sdiff.mpr ⟨(mem_filter.mp hz).2, (mem_filter.mp (mem_filter.mp hz).1).2⟩) (fun x _ y _ h => by change x + x = y + y at h; omega)
      exact (card_le_card h1).trans ((card_union_le _ _).trans (by omega))
    have hER : (E.card : ℝ) ≤ W.card + (V \ U).card := by exact_mod_cast hEcard
    have hEsize : (U.card : ℝ) ≤ 128 * t ^ 4 * E.card := by rw [one_div_mul_eq_div, div_le_iff₀ (by positivity)] at hE; linarith
    have hWsize : (U.card : ℝ) ≤ t ^ 5 * W.card := by
      change ((V \ U).card : ℝ) ≤ 1 / t ^ 29 * U.card at hdiff
      rw [one_div_mul_eq_div, le_div_iff₀ (by positivity)] at hdiff
      have h256 : 256 * t ^ 4 ≤ t ^ 29 := (show 256 * t ^ 4 ≤ t ^ 5 by nlinarith [pow_pos ht0 4]).trans (pow_le_pow_right₀ ht1 (by decide))
      have hcut := (mul_le_mul_of_nonneg_left h256 (Nat.cast_nonneg (V \ U).card)).trans hdiff
      have hsum := mul_le_mul_of_nonneg_left hER (by positivity : 0 ≤ 128 * t ^ 4)
      have hgain : 256 * t ^ 4 * W.card ≤ t ^ 5 * W.card := mul_le_mul_of_nonneg_right (by nlinarith [pow_pos ht0 4]) (Nat.cast_nonneg _)
      linarith
    have hWpos : (0 : ℝ) < W.card := by by_contra! hz; linarith [mul_nonpos_of_nonneg_of_nonpos (pow_nonneg ht0.le 5) hz]
    have hWenergy : 1 / t ^ 10 * (W.card : ℝ) ^ 3 ≤ E[W] := by
      have hWE := hHE' W (filter_subset _ _); rw [one_div_mul_eq_div, div_le_iff₀ (by positivity)] at hWE
      have hhh := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hWsize (Nat.cast_nonneg E[W])) (by positivity : 0 ≤ 8 * t ^ 4)
      have hcancel : (W.card : ℝ) ^ 3 ≤ 8 * t ^ 9 * E[W] := le_of_mul_le_mul_right (by linarith : _ * (W.card : ℝ) ≤ _) hWpos
      rw [one_div_mul_eq_div, div_le_iff₀ (by positivity)]
      exact hcancel.trans ((mul_le_mul_of_nonneg_right (by calc 8 * t ^ 9 ≤ t * t ^ 9 := by gcongr; linarith
        _ = t ^ 10 := by ring) (Nat.cast_nonneg _)).trans_eq (mul_comm _ _))
    obtain ⟨A, hAW, hAne, hlen, hdif⟩ := balog_szemeredi_gowers (card_pos.mp (Nat.cast_pos.mp hWpos)) (by positivity : 0 < 1 / t ^ 10) hWenergy
    have hWA : (W.card : ℝ) ≤ 8 * t ^ 10 * A.card := by
      rw [show 1 / t ^ 10 / 8 * (W.card : ℝ) = W.card / (8 * t ^ 10) by ring, div_le_iff₀ (by positivity)] at hlen; linarith
    have hsizeA : (U.card : ℝ) ≤ t ^ 300 * A.card :=
      hWsize.trans ((mul_le_mul_of_nonneg_left hWA (by positivity)).trans (by
        have h16 : t ^ 5 * (8 * t ^ 10 * A.card) ≤ t ^ 16 * A.card :=
          (le_of_eq (by ring) : _ ≤ (8 * t ^ 15) * A.card).trans (mul_le_mul_of_nonneg_right
            (by calc 8 * t ^ 15 ≤ t * t ^ 15 := by gcongr; linarith
              _ = t ^ 16 := by ring) (Nat.cast_nonneg _))
        exact h16.trans (mul_le_mul_of_nonneg_right (pow_le_pow_right₀ ht1 (by decide)) (Nat.cast_nonneg _))))
    have hdiffA : ((A - A).card : ℝ) ≤ t ^ 101 * A.card := hdif.trans (mul_le_mul_of_nonneg_right (by
      rw [show (4194304 : ℝ) / (1 / t ^ 10) ^ 10 = 4194304 * t ^ 100 by simp [one_div, inv_pow, ← pow_mul]]
      calc 4194304 * t ^ 100 ≤ t * t ^ 100 := by gcongr
        _ = t ^ 101 := by ring) (Nat.cast_nonneg _))
    have haddA : ((A + A).card : ℝ) ≤ t ^ 300 * A.card := by
      have hp := (pluennecke_bound hAne 2 0).2 hdiffA; simp only [two_nsmul, zero_nsmul, sub_zero] at hp
      exact hp.trans (mul_le_mul_of_nonneg_right ((le_of_eq (by ring) : (t ^ 101) ^ (2 + 0) ≤ t ^ 202).trans (pow_le_pow_right₀ ht1 (by decide))) (Nat.cast_nonneg _))
    obtain ⟨P, hPp, hPgt, hPle, B, f, hBA, hBne, hAB, hiso⟩ := ruzsa_modeling_2 hAne
    have : NeZero P := ⟨hPp.ne_zero⟩
    obtain ⟨b0, hb0⟩ := hBne
    have hP2 : 2 < P := by
      have : 1 ≤ (2 • A - 2 • A).card := card_pos.mpr ⟨0, mem_sub.mpr ⟨b0 + b0, by rw [two_nsmul]; exact add_mem_add (hBA hb0) (hBA hb0),
        b0 + b0, by rw [two_nsmul]; exact add_mem_add (hBA hb0) (hBA hb0), sub_self _⟩⟩
      omega
    have hinj : Set.InjOn f (B : Set ℤ) := fun x hx y hy hxy => by
      have := (hiso x hx b0 hb0 y hy b0 hb0).2 (by rw [hxy]); omega
    let T := B.image f
    have hTc : T.card = B.card := card_image_of_injOn hinj
    have hTne : T.Nonempty := ⟨f b0, mem_image_of_mem f hb0⟩
    have hTno : ¬ HasConfiguration k T := fun ⟨S, hST, hSk, hmid⟩ => by
      have hpre (x : S) : ∃ a ∈ B, f a = x := mem_image.mp (hST x.2)
      choose pre hpB hpF using hpre
      have hpinj : Function.Injective pre := fun u v huv => Subtype.ext (by rw [← hpF u, ← hpF v, huv])
      refine hno ⟨univ.image pre, fun x hx => by obtain ⟨u, _, rfl⟩ := mem_image.mp hx; exact (filter_subset _ _) (hAW (hBA (hpB u))),
        by simpa [card_image_of_injective _ hpinj] using hSk, (Erdos787.disjoint_restrictedSumset_iff V _).mpr fun x hx y hy hne => ?_⟩
      obtain ⟨u, _, rfl⟩ := mem_image.mp hx; obtain ⟨v, _, rfl⟩ := mem_image.mp hy
      obtain ⟨z, hz, he⟩ := hmid u u.2 v v.2 (fun e => hne (congrArg pre (Subtype.ext e)))
      obtain ⟨w, hw, rfl⟩ := mem_image.mp hz
      rw [(hiso _ (hpB u) _ (hpB v) w hw w hw).2 (by simpa only [hpF] using he)]
      exact (mem_filter.mp (hAW (hBA hw))).2
    have hPT : (P : ℝ) ≤ t ^ 1205 * T.card := by
      have h1 : (P : ℝ) ≤ 8 * ((2 • A - 2 • A).card : ℝ) := by exact_mod_cast hPle
      have h2 := (pluennecke_bound hAne 2 2).1 haddA
      have h3 : (A.card : ℝ) ≤ 3 * T.card := by rw [hTc]; exact_mod_cast hAB
      have h4 : (P : ℝ) ≤ 24 * (t ^ 300) ^ 4 * T.card := by
        calc (P : ℝ) ≤ 8 * ((t ^ 300) ^ (2 + 2) * A.card) := h1.trans (mul_le_mul_of_nonneg_left h2 (by norm_num))
          _ ≤ 8 * ((t ^ 300) ^ 4 * (3 * T.card)) := by gcongr
          _ = _ := by ring
      have h24 : 24 * (t ^ 300) ^ 4 ≤ t ^ 1205 := by
        rw [← pow_mul]
        calc 24 * t ^ (300 * 4) ≤ t * t ^ 1200 := by gcongr; linarith
          _ = t ^ 1201 := by ring
          _ ≤ t ^ 1205 := pow_le_pow_right₀ ht1 (by decide)
      exact h4.trans (mul_le_mul_of_nonneg_right h24 (Nat.cast_nonneg _))
    have hTpos : (0 : ℝ) < T.card := Nat.cast_pos.mpr hTne.card_pos
    have hTP : (T.card : ℝ) ≤ P := by exact_mod_cast (by simpa only [ZMod.card] using T.card_le_univ : T.card ≤ P)
    have hlogr : Real.log (2 * P / (T.card : ℝ)) ≤ (1205 + 1 : ℝ) * Real.log t := by
      have hr : 2 * (P : ℝ) / T.card ≤ 2 * t ^ 1205 := (div_le_iff₀ hTpos).mpr (by linarith)
      refine (Real.log_le_log (by positivity) hr).trans ?_
      rw [Real.log_mul (by norm_num) (pow_pos ht0 1205).ne', Real.log_pow]
      norm_num; linarith [Real.log_le_log (by norm_num) (by linarith : (2 : ℝ) ≤ t)]
    have hlog_nn : 0 ≤ Real.log (2 * P / (T.card : ℝ)) := Real.log_nonneg ((le_div_iff₀ hTpos).mpr (by linarith))
    change ‖Real.log t ^ (16 : ℝ)‖ ≤ 1 / L * ‖t ^ (b - 68)‖ at hlogk
    rw [show (16 : ℝ) = ((16 : ℕ) : ℝ) by norm_num, Real.rpow_natCast, Real.norm_of_nonneg (by positivity),
      Real.norm_of_nonneg (by positivity), one_div_mul_eq_div, le_div_iff₀ hL] at hlogk
    have hPbd : (P : ℝ) ≤ Real.exp (t ^ b) := (hdens k (by omega) P hPp hP2 T hTne hTno).trans (Real.exp_le_exp.mpr (
      calc C * t ^ 68 * Real.log (2 * P / (T.card : ℝ)) ^ 16 ≤ C * t ^ 68 * ((1205 + 1 : ℝ) * Real.log t) ^ 16 := by gcongr
        _ = t ^ 68 * (L * Real.log t ^ 16) := by dsimp [L]; rw [mul_pow]; ring
        _ ≤ t ^ (68 : ℕ) * t ^ (b - 68) := by gcongr; linarith
        _ = t ^ b := by rw [← Real.rpow_natCast, ← Real.rpow_add ht0]; norm_num))
    change ‖t ^ (300 : ℝ)‖ ≤ 1 / 22 * ‖Real.exp t‖ at hpolyk
    rw [show (300 : ℝ) = ((300 : ℕ) : ℝ) by norm_num, Real.rpow_natCast, Real.norm_of_nonneg (by positivity),
      Real.norm_of_nonneg (by positivity)] at hpolyk
    have hAT : (A.card : ℝ) ≤ 3 * P := by
      have h1 : (A.card : ℝ) ≤ 3 * T.card := by rw [← hTc] at hAB; exact_mod_cast hAB
      linarith
    have hUbd : (U.card : ℝ) ≤ Real.exp (t + t ^ b) :=
      calc (U.card : ℝ) ≤ t ^ 300 * (3 * P) := hsizeA.trans (mul_le_mul_of_nonneg_left hAT (by positivity))
        _ = (3 * t ^ 300) * P := by ring
        _ ≤ Real.exp t * Real.exp (t ^ b) := mul_le_mul (by linarith [pow_pos ht0 300]) hPbd (Nat.cast_nonneg _) (Real.exp_pos _).le
        _ = _ := (Real.exp_add _ _).symm
    have hkb : t ≤ t ^ b := by simpa using Real.rpow_le_rpow_of_exponent_le ht1 (by linarith : (1 : ℝ) ≤ b)
    have h3b : 3 * t ^ b ≤ t ^ d :=
      (mul_le_mul_of_nonneg_right (hratk : 3 ≤ t ^ (d - b)) (by positivity)).trans_eq
        (by change t ^ (d - b) * t ^ b = t ^ d; rw [← Real.rpow_add ht0, sub_add_cancel])
    exact not_lt_of_ge (hsize.trans hUbd) (Real.exp_lt_exp.mpr (by linarith))
  intro c hc hc68
  obtain ⟨a, hca, ha68⟩ := exists_between hc68
  have ha0 : 0 < a := hc.trans hca
  obtain ⟨d, hd68, hda⟩ := exists_between ((lt_div_iff₀ ha0).mpr (by linarith) : (68 : ℝ) < 1 / a)
  have had : a * d < 1 := by linarith [(lt_div_iff₀ ha0).mp hda]
  let e := a - c; have he : 0 < e := sub_pos.mpr hca
  have htend : Tendsto (fun n : ℕ => Real.log (n : ℝ)) atTop atTop := Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop
  obtain ⟨K, hK⟩ := eventually_atTop.mp (hextract d hd68)
  have hsmall : ∀ᶠ x : ℝ in atTop, x ^ (a * d) ≤ x / 10 := by
    filter_upwards [(tendsto_rpow_atTop (sub_pos.mpr had)).eventually_ge_atTop 10, eventually_gt_atTop (1 : ℝ)] with x hx hx1
    have h1 := mul_le_mul_of_nonneg_left hx (Real.rpow_nonneg (by linarith : 0 ≤ x) (a * d))
    rw [← Real.rpow_add (by linarith), show a * d + (1 - a * d) = 1 by ring, Real.rpow_one] at h1; linarith
  have hlog_lo : ∀ᶠ x : ℝ in atTop, (33 : ℝ) * Real.log x ≤ x ^ e / 8 := by
    filter_upwards [(isLittleO_log_rpow_atTop he).bound (by norm_num : (0 : ℝ) < 1 / 264), eventually_gt_atTop (1 : ℝ)] with x hx hx1
    rw [Real.norm_of_nonneg (Real.log_nonneg hx1.le), Real.norm_of_nonneg (Real.rpow_nonneg (by linarith) _)] at hx; linarith
  filter_upwards [((tendsto_rpow_atTop ha0).comp htend).eventually_ge_atTop ((max K 4 : ℕ) : ℝ),
    htend.eventually_ge_atTop 100, htend.eventually hlog_lo, eventually_ge_atTop (1000 : ℕ), htend.eventually hsmall]
    with n hkMax hlog100 hloglog hn1000 hsmall_n
  let t := Real.log (n : ℝ); have ht0 : 0 < t := by linarith
  let k := Nat.floor (t ^ a)
  have hk4 : 4 ≤ k := le_trans (le_max_right K 4) (Nat.le_floor hkMax)
  have hk_le : (k : ℝ) ≤ t ^ a := Nat.floor_le (by positivity)
  have hk_gt : t ^ a / 2 ≤ k := by
    have h4 : (4 : ℝ) ≤ t ^ a := (by exact_mod_cast le_max_right K 4 : (4 : ℝ) ≤ (max K 4 : ℕ)).trans hkMax
    linarith [Nat.sub_one_lt_floor (t ^ a)]
  let l := k ^ 29 + 1; let D0 := Nat.ceil (Real.exp ((k : ℝ) ^ d)) + 1; let m := Nat.ceil (t ^ (1 + c) / k)
  have hmk_ge : t ^ (1 + c) ≤ ((m * k : ℕ) : ℝ) := by
    push_cast; exact (div_le_iff₀ (by positivity : (0 : ℝ) < k)).mp (Nat.le_ceil _)
  have hm_le : (m : ℝ) ≤ 3 * t ^ (1 - e) := by
    have hdiv : t ^ (1 + c) / k ≤ 2 * t ^ (1 - e) := (div_le_iff₀ (by positivity)).mpr (by
      rw [show t ^ (1 + c) = 2 * t ^ (1 - e) * (t ^ a / 2) by rw [show 2 * t ^ (1 - e) * (t ^ a / 2) = t ^ (1 - e) * t ^ a by ring, ← Real.rpow_add ht0]; congr 1; dsimp [e]; ring]
      exact mul_le_mul_of_nonneg_left hk_gt (by positivity))
    have h1 : (1 : ℝ) ≤ t ^ (1 - e) := Real.one_le_rpow (by linarith) (by dsimp [e]; linarith)
    linarith [Nat.ceil_lt_add_one (by positivity : 0 ≤ t ^ (1 + c) / k)]
  have hD0 : (2 * D0 : ℝ) ≤ Real.exp (t / 4) := by
    have hkd : (k : ℝ) ^ d ≤ t / 10 := ((Real.rpow_le_rpow (by positivity) hk_le (by linarith)).trans_eq (Real.rpow_mul ht0.le _ _).symm).trans hsmall_n
    have hceil : (D0 : ℝ) < Real.exp ((k : ℝ) ^ d) + 2 := by dsimp [D0]; push_cast; linarith [Nat.ceil_lt_add_one (Real.exp_pos ((k : ℝ) ^ d)).le]
    have h6 : (6 : ℝ) ≤ Real.exp (t * (3 / 20)) := (by linarith : (6 : ℝ) ≤ t * (3 / 20) + 1).trans (Real.add_one_le_exp _)
    have h2 : (2 * D0 : ℝ) ≤ 6 * Real.exp (t / 10) := by linarith [Real.one_le_exp (by linarith : 0 ≤ t / 10), Real.exp_le_exp.mpr hkd]
    exact h2.trans ((mul_le_mul_of_nonneg_right h6 (Real.exp_pos _).le).trans_eq (by rw [← Real.exp_add]; congr 1; ring))
  have hqm : (((2 * l * (m * k + 1)) ^ m : ℕ) : ℝ) ≤ Real.exp (t / 2) := by
    have hk_t : (k : ℝ) ≤ t := hk_le.trans ((Real.rpow_le_rpow_of_exponent_le (by linarith) (by linarith : a ≤ 1)).trans_eq (Real.rpow_one t))
    have hm_t : (m : ℝ) ≤ 3 * t := hm_le.trans (mul_le_mul_of_nonneg_left ((Real.rpow_le_rpow_of_exponent_le (by linarith) (sub_le_self 1 he.le)).trans_eq (Real.rpow_one t)) (by norm_num))
    have hprod : ((2 * l * (m * k + 1) : ℕ) : ℝ) ≤ t ^ 33 := by
      push_cast; dsimp [l]; push_cast
      have h2l : 2 * ((k : ℝ) ^ 29 + 1) ≤ 4 * t ^ 29 := by linarith [pow_le_pow_left₀ (by positivity) hk_t 29, one_le_pow₀ (by linarith : (1 : ℝ) ≤ t) (n := 29)]
      have hmk : (m : ℝ) * k + 1 ≤ 4 * t ^ 2 := by
        have : (0 : ℝ) ≤ m := Nat.cast_nonneg m; have : (0 : ℝ) ≤ k := Nat.cast_nonneg k
        nlinarith only [hk_t, hm_t, hlog100, this, ‹(0 : ℝ) ≤ m›]
      calc 2 * ((k : ℝ) ^ 29 + 1) * ((m : ℝ) * k + 1) ≤ (4 * t ^ 29) * (4 * t ^ 2) := mul_le_mul h2l hmk (by positivity) (by positivity)
        _ = 16 * t ^ 31 := by ring
        _ ≤ t ^ 2 * t ^ 31 := mul_le_mul_of_nonneg_right (by nlinarith only [hlog100]) (by positivity)
        _ = t ^ 33 := by ring
    have hlogq : Real.log ((2 * l * (m * k + 1) : ℕ) : ℝ) ≤ 33 * Real.log t :=
      (Real.log_le_log (by positivity) hprod).trans (by rw [Real.log_pow]; norm_num)
    rw [Nat.cast_pow, ← Real.exp_log (pow_pos (by positivity : (0 : ℝ) < (2 * l * (m * k + 1) : ℕ)) m), Real.log_pow]
    refine Real.exp_le_exp.mpr ?_
    have hln : 0 ≤ Real.log ((2 * l * (m * k + 1) : ℕ) : ℝ) := Real.log_nonneg (by exact_mod_cast Nat.mul_pos (by omega : 0 < 2 * l) (by omega : 0 < m * k + 1))
    have hte : t ^ (1 - e) * t ^ e = t := by rw [← Real.rpow_add ht0]; simp
    have hm1 := mul_le_mul hm_le (hlogq.trans hloglog) hln (by positivity)
    have hprod_t : 3 * t ^ (1 - e) * (t ^ e / 8) = 3 / 8 * t := by rw [show 3 * t ^ (1 - e) * (t ^ e / 8) = 3 / 8 * (t ^ (1 - e) * t ^ e) by ring, hte]
    linarith only [hm1, hprod_t, ht0]
  have hbudget : 2 * D0 * (2 * l * (m * k + 1)) ^ m ≤ (n - 1) / 2 := by
    have h1 : ((2 * D0 * (2 * l * (m * k + 1)) ^ m : ℕ) : ℝ) ≤ Real.exp (t * (3 / 4)) := by
      rw [Nat.cast_mul, Nat.cast_mul, Nat.cast_ofNat]
      exact (mul_le_mul hD0 hqm (by positivity) (Real.exp_pos _).le).trans_eq (by rw [← Real.exp_add]; congr 1; ring)
    have h4 : (4 : ℝ) ≤ Real.exp (t / 4) := (by linarith : (4 : ℝ) ≤ t / 4 + 1).trans (Real.add_one_le_exp _)
    have h2 : Real.exp (t * (3 / 4)) ≤ (n : ℝ) / 4 := by
      have := mul_le_mul_of_nonneg_right h4 (Real.exp_pos (t * (3 / 4))).le
      rw [← Real.exp_add, show t / 4 + t * (3 / 4) = t by ring, Real.exp_log (by positivity)] at this; linarith
    have h3 : (n : ℝ) / 4 ≤ (((n - 1) / 2 : ℕ) : ℝ) := by
      have : (n : ℝ) ≤ 4 * (((n - 1) / 2 : ℕ) : ℝ) := by exact_mod_cast (show n ≤ 4 * ((n - 1) / 2) by omega)
      linarith
    exact_mod_cast (h1.trans (h2.trans h3))
  have hmk_g : m * k ≤ Erdos787.g ℝ n := le_g_of_pos_int fun A hApos hAcard => by
    obtain ⟨S, hSub, hDisj, _, hFr⟩ := sanders_peel_step (by omega : 2 ≤ k) (by omega : 1 ≤ l) (by omega : 1 ≤ D0)
      hApos (hbudget.trans hAcard) (fun U V _ hUV hUD hVU => hK k (le_trans (le_max_left K 4) (Nat.le_floor hkMax)) U V hUV
        ((by dsimp [D0]; push_cast; linarith [Nat.le_ceil (Real.exp ((k : ℝ) ^ d))] : Real.exp ((k : ℝ) ^ d) ≤ D0).trans hUD)
        (hVU.trans (mul_le_mul_of_nonneg_right (one_div_le_one_div_of_le (by positivity) (by dsimp [l]; push_cast; linarith)) (by positivity)))) m le_rfl
    refine ⟨univ.biUnion S, fun _ hx => by obtain ⟨i, _, hi⟩ := mem_biUnion.mp hx; exact (hSub i).1 hi, ?_, hFr⟩
    rw [card_biUnion fun i _ j _ h => hDisj i j h]; simp [fun i => (hSub i).2]
  exact hmk_ge.trans (by exact_mod_cast hmk_g)

theorem frequency_rank_bound {F : Type*} [DecidableEq F]
    (shift : ℤ → F → F) (hzero : ∀ x, shift 0 x = x) (hadd : ∀ i j x, shift i (shift j x) = shift (i + j) x)
    (Γ Δ : ℕ → Finset F) (hstart : Γ 0 ⊆ Δ 0)
    (hstep : ∀ n, ∀ x ∈ Γ (n + 1), x ∈ Δ (n + 1) ∨ ∃ y ∈ Γ n, ∃ j : ℤ, -1 ≤ j ∧ j ≤ 1 ∧ x = shift j y)
    (t D : ℕ) (hD : ∀ r ≤ t, (Δ r).card ≤ D) : (Γ t).card ≤ (2 * t + 1) * (t + 1) * D := by
  have cover (n : ℕ) : ∀ x ∈ Γ n, ∃ r ≤ n, ∃ y ∈ Δ r, ∃ a : ℤ, -(n : ℤ) ≤ a ∧ a ≤ n ∧ x = shift a y := by
    induction n with
    | zero => exact fun x hx => ⟨0, le_rfl, x, hstart hx, 0, by simp, by simp, (hzero x).symm⟩
    | succ n ih =>
      intro x hx; rcases hstep n x hx with hnew | ⟨u, hu, j, hj1, hj2, rfl⟩
      · exact ⟨n + 1, le_rfl, x, hnew, 0, by omega, by omega, (hzero x).symm⟩
      · obtain ⟨r, hr, y, hy, a, ha1, ha2, rfl⟩ := ih u hu
        exact ⟨r, by omega, y, hy, j + a, by omega, by omega, hadd _ _ _⟩
  let seeds := (range (t + 1)).biUnion Δ; let shifts := Icc (-(t : ℤ)) t
  have hΓ : Γ t ⊆ (shifts ×ˢ seeds).image fun p => shift p.1 p.2 := fun x hx => by
    obtain ⟨r, hr, y, hy, a, h1, h2, rfl⟩ := cover t x hx
    exact mem_image.mpr ⟨(a, y), mem_product.mpr ⟨mem_Icc.mpr ⟨h1, h2⟩, mem_biUnion.mpr ⟨r, mem_range.mpr (by omega), hy⟩⟩, rfl⟩
  have hseeds : seeds.card ≤ (t + 1) * D := card_biUnion_le.trans ((sum_le_sum fun r hr => hD r (by have := mem_range.mp hr; omega)).trans_eq (by simp))
  have hcard := (card_le_card hΓ).trans card_image_le
  rw [card_product, show shifts.card = 2 * t + 1 by dsimp [shifts]; rw [Int.card_Icc]; omega] at hcard
  rw [mul_assoc]
  exact hcard.trans (Nat.mul_le_mul_left _ hseeds)

theorem configuration_count_le {G : Type*} [AddCommGroup G] [Fintype G] [DecidableEq G]
    (k : ℕ) (A : Finset G) (hno : ¬ HasConfiguration k A)
    (T : Finset (Fin k → G)) (hgen : ∀ x ∈ T, ∀ i, x i ∈ A)
    (hmid : ∀ x ∈ T, ∀ i j, i ≠ j → ∃ z ∈ A, x i + x j = z + z) : T.card ≤ k * (k - 1) * Fintype.card G ^ (k - 1) := by
  classical
  have hbad : ∀ x ∈ T, ¬ Function.Injective x := fun x hx hinj => hno ⟨univ.image x,
    fun _ ha => by obtain ⟨i, _, rfl⟩ := mem_image.mp ha; exact hgen x hx i,
    by simp [card_image_of_injective _ hinj], fun _ ha _ hb hne => by
      obtain ⟨i, _, rfl⟩ := mem_image.mp ha; obtain ⟨j, _, rfl⟩ := mem_image.mp hb
      exact hmid x hx i j fun h => hne (congrArg x h)⟩
  let pairs := (univ : Finset (Fin k)).offDiag
  have hcov : T ⊆ pairs.biUnion fun p => T.filter fun x => x p.1 = x p.2 := fun x hx => by
    obtain ⟨i, j, he, hn⟩ := Function.not_injective_iff.mp (hbad x hx)
    exact mem_biUnion.mpr ⟨(i, j), mem_offDiag.mpr ⟨mem_univ _, mem_univ _, hn⟩, mem_filter.mpr ⟨hx, he⟩⟩
  have hbd (p : Fin k × Fin k) (hp : p ∈ pairs) : (T.filter fun x => x p.1 = x p.2).card ≤ Fintype.card G ^ (k - 1) := by
    let drop (x : Fin k → G) (i : {i : Fin k // i ≠ p.2}) := x i
    have hi : Set.InjOn drop ((T.filter fun x => x p.1 = x p.2) : Set (Fin k → G)) := fun x hx y hy he => by
      funext i; by_cases hi : i = p.2
      · subst i; exact (mem_filter.mp hx).2.symm.trans ((congrFun he ⟨p.1, (mem_offDiag.mp hp).2.2⟩).trans (mem_filter.mp hy).2)
      · exact congrFun he ⟨i, hi⟩
    have hh := card_le_univ ((T.filter fun x => x p.1 = x p.2).image drop)
    rw [card_image_of_injOn hi] at hh; simpa [Fintype.card_fun, Fintype.card_subtype_compl] using hh
  exact ((card_le_card hcov).trans (card_biUnion_le.trans (sum_le_sum hbd))).trans_eq
    (by simp [pairs, offDiag_card, Nat.mul_sub_left_distrib])

theorem degree_tail_of_moment {X : Type*} [Fintype X] [Nonempty X]
    (f : X → ℝ) {a δ : ℝ} {p : ℕ} (hp : 0 < p) (ha : 0 < a) (ha₁ : a ≤ 1) (hδ : 0 < δ)
    (hf : ∀ x, 0 ≤ f x ∧ f x ≤ 1) (hmoment : (δ * a) ^ p * Fintype.card X ≤ ∑ x, |f x - a| ^ p) :
    ∃ S : Finset X, ((δ * a) ^ p * Fintype.card X / 4 ≤ S.card ∧ ∀ x ∈ S, (1 + δ / 4) * a ≤ f x) ∨
      (δ ^ p * Fintype.card X / 4 ≤ S.card ∧ ∀ x ∈ S, f x ≤ (1 - δ / 4) * a) := by
  classical
  let H := univ.filter fun x => (1 + δ / 4) * a ≤ f x
  let L := univ.filter fun x => f x ≤ (1 - δ / 4) * a
  by_cases hH : (δ * a) ^ p * Fintype.card X / 4 ≤ H.card
  · exact ⟨H, Or.inl ⟨hH, fun _ hx => (mem_filter.mp hx).2⟩⟩
  by_cases hL : δ ^ p * Fintype.card X / 4 ≤ L.card
  · exact ⟨L, Or.inr ⟨hL, fun _ hx => (mem_filter.mp hx).2⟩⟩
  let t := δ * a / 4
  have hpt (x : X) : |f x - a| ^ p ≤ (if x ∈ H then (1 : ℝ) else 0) + (if x ∈ L then a ^ p else 0) + t ^ p := by
    obtain ⟨h0, h1⟩ := hf x
    by_cases hi : x ∈ H
    · rw [if_pos hi]; have := pow_le_one₀ (abs_nonneg _) (abs_le.mpr ⟨by linarith, by linarith⟩ : |f x - a| ≤ 1) (n := p)
      split_ifs <;> linarith [pow_nonneg ha.le p, pow_nonneg (by positivity : 0 ≤ t) p]
    · rw [if_neg hi, zero_add]
      by_cases lo : x ∈ L
      · rw [if_pos lo]; have := (mem_filter.mp lo).2
        exact (pow_le_pow_left₀ (abs_nonneg _) (abs_le.mpr ⟨by linarith, by nlinarith⟩ : |f x - a| ≤ a) _).trans
          (le_add_of_nonneg_right (pow_nonneg (by positivity : 0 ≤ t) p))
      · rw [if_neg lo, zero_add]
        have h1' : f x < (1 + δ / 4) * a := lt_of_not_ge fun h => hi (mem_filter.mpr ⟨mem_univ _, h⟩)
        have h2' : (1 - δ / 4) * a < f x := lt_of_not_ge fun h => lo (mem_filter.mpr ⟨mem_univ _, h⟩)
        exact pow_le_pow_left₀ (abs_nonneg _) (abs_le.mpr ⟨by dsimp [t]; linarith, by dsimp [t]; linarith⟩) _
  have hs := sum_le_sum (s := univ) fun x _ => hpt x
  simp only [sum_add_distrib, ← sum_filter, filter_mem_eq_inter, univ_inter, sum_const, nsmul_eq_mul, card_univ, mul_one] at hs
  have hmid : t ^ p ≤ (δ * a) ^ p / 4 := by
    dsimp [t]; rw [div_pow]; exact div_le_div_of_nonneg_left (by positivity) (by norm_num)
      (by simpa using pow_le_pow_right₀ (by norm_num : (1 : ℝ) ≤ 4) hp)
  have hLow := mul_lt_mul_of_pos_right (lt_of_not_ge hL) (pow_pos ha p)
  have hHigh := lt_of_not_ge hH
  have hc := mul_le_mul_of_nonneg_left hmid (Nat.cast_nonneg (Fintype.card X) (α := ℝ))
  rw [mul_pow] at hHigh hc hmoment; nlinarith only [hs, hmoment, hLow, hHigh, hc]

abbrev AddCharacter (G : Type*) [AddCommGroup G] := G →+ AddCircle (1 : ℝ)
structure BohrSet (G : Type*) [AddCommGroup G] where
  frequencies : Finset (AddCharacter G)
  width : AddCharacter G → NNReal
noncomputable def uniformMass {G : Type*} [DecidableEq G] (A : Finset G) (x : G) : ℝ :=
  if x ∈ A then (#A : ℝ)⁻¹ else 0
noncomputable def massConv {G : Type*} [AddCommGroup G] [Fintype G] (f g : G → ℝ) (x : G) : ℝ :=
  ∑ y, f (x - y) * g y
theorem exists_translate_of_mass_le_conv {G : Type*} [AddCommGroup G] [Fintype G]
    (μ ν η w : G → ℝ) {C : ℝ} (hw : ∀ x, 0 ≤ w x) (hη : ∀ x, 0 ≤ η x) (hsum : ∑ x, η x = 1)
    (hdom : ∀ x, μ x ≤ C * massConv ν η x) :
    ∃ y, ∑ x, w x * μ x ≤ C * ∑ x, w x * ν (x - y) := by
  classical
  let ev (y : G) := C * ∑ x, w x * ν (x - y)
  obtain ⟨y, _, hy⟩ := exists_max_image univ ev univ_nonempty
  refine ⟨y, (sum_le_sum fun x _ => mul_le_mul_of_nonneg_left (hdom x) (hw x)).trans ?_⟩
  calc ∑ x, w x * (C * massConv ν η x) = ∑ z, η z * ev z := by
        simp only [massConv, ev, mul_sum]; rw [sum_comm]
        exact sum_congr rfl fun _ _ => sum_congr rfl fun _ _ => by ring
    _ ≤ ∑ z, η z * ev y := sum_le_sum fun z hz => mul_le_mul_of_nonneg_left (hy z hz) (hη z)
    _ = ev y := by rw [← sum_mul, hsum, one_mul]
namespace BohrSet
variable {G H : Type*} [AddCommGroup G] [AddCommGroup H]
def rank (B : BohrSet G) : ℕ := B.frequencies.card
def dilate (B : BohrSet G) (t : NNReal) : BohrSet G := ⟨B.frequencies, fun γ => t * B.width γ⟩
@[simp] lemma dilate_frequencies (B : BohrSet G) (t : NNReal) : (B.dilate t).frequencies = B.frequencies := rfl
@[simp] lemma dilate_width (B : BohrSet G) (t : NNReal) (γ : AddCharacter G) : (B.dilate t).width γ = t * B.width γ := rfl
@[simp] lemma dilate_rank (B : BohrSet G) (t : NNReal) : (B.dilate t).rank = B.rank := rfl
@[simp] lemma dilate_one (B : BohrSet G) : B.dilate 1 = B := by cases B; simp [dilate]
@[simp] lemma dilate_dilate (B : BohrSet G) (s t : NNReal) : (B.dilate s).dilate t = B.dilate (t * s) := by cases B; simp [dilate, mul_assoc]
noncomputable def carrier [Fintype G] (B : BohrSet G) : Finset G := by
  classical exact univ.filter fun x => ∀ γ ∈ B.frequencies, ‖γ x‖ ≤ (B.width γ : ℝ)
@[simp] lemma mem_carrier [Fintype G] (B : BohrSet G) (x : G) :
    x ∈ B.carrier ↔ ∀ γ ∈ B.frequencies, ‖γ x‖ ≤ (B.width γ : ℝ) := by classical simp [carrier]
lemma zero_mem [Fintype G] (B : BohrSet G) : 0 ∈ B.carrier := (mem_carrier B 0).mpr fun _ _ => by simp
lemma carrier_nonempty [Fintype G] (B : BohrSet G) : B.carrier.Nonempty := ⟨0, B.zero_mem⟩
lemma neg_mem_iff [Fintype G] {B : BohrSet G} {x : G} : -x ∈ B.carrier ↔ x ∈ B.carrier := by
  simp only [mem_carrier, map_neg, norm_neg]
lemma carrier_mono [Fintype G] {B : BohrSet G} {s t : NNReal} (h : s ≤ t) :
    (B.dilate s).carrier ⊆ (B.dilate t).carrier := fun x hx =>
  (mem_carrier _ _).mpr fun γ hγ => ((mem_carrier _ _).mp hx γ hγ).trans (by dsimp [dilate]; gcongr)
lemma add_mem_dilate [Fintype G] {B : BohrSet G} {s t : NNReal} {x y : G}
    (hx : x ∈ (B.dilate s).carrier) (hy : y ∈ (B.dilate t).carrier) : x + y ∈ (B.dilate (s + t)).carrier :=
  (mem_carrier _ _).mpr fun γ hγ => by
    rw [map_add]
    exact (norm_add_le _ _).trans ((add_le_add ((mem_carrier _ _).mp hx γ hγ) ((mem_carrier _ _).mp hy γ hγ)).trans_eq
      (by simp [dilate]; ring))
lemma sub_mem_dilate [Fintype G] {B : BohrSet G} {s t : NNReal} {x y : G}
    (hx : x ∈ (B.dilate s).carrier) (hy : y ∈ (B.dilate t).carrier) : x - y ∈ (B.dilate (s + t)).carrier := by
  rw [sub_eq_add_neg]; exact add_mem_dilate hx (neg_mem_iff.mpr hy)
noncomputable def map (B : BohrSet G) (e : G ≃+ H) : BohrSet H := by
  classical exact ⟨B.frequencies.image fun γ => γ.comp e.symm.toAddMonoidHom, fun δ => B.width (δ.comp e.toAddMonoidHom)⟩
@[simp] lemma map_width (B : BohrSet G) (e : G ≃+ H) (δ : AddCharacter H) :
    (B.map e).width δ = B.width (δ.comp e.toAddMonoidHom) := by classical simp [map]
@[simp] lemma mem_map_frequencies (B : BohrSet G) (e : G ≃+ H) (δ : AddCharacter H) :
    δ ∈ (B.map e).frequencies ↔ ∃ γ ∈ B.frequencies, γ.comp e.symm.toAddMonoidHom = δ := by classical simp [map]
@[simp] lemma rank_map (B : BohrSet G) (e : G ≃+ H) : (B.map e).rank = B.rank := by
  classical
  exact card_image_iff.mpr (fun γ _ δ _ h => by ext x; simpa using DFunLike.congr_fun h (e x))
@[simp] lemma map_mem_carrier [Fintype G] [Fintype H] (B : BohrSet G) (e : G ≃+ H) (x : G) :
    e x ∈ (B.map e).carrier ↔ x ∈ B.carrier := by
  classical
  have hw (γ : AddCharacter G) : (B.map e).width (γ.comp e.symm.toAddMonoidHom) = B.width γ :=
    (map_width B e _).trans (congrArg B.width (by ext y; simp))
  rw [mem_carrier, mem_carrier]
  constructor
  · intro hx γ hγ
    have h := hx _ ((mem_map_frequencies B e _).mpr ⟨γ, hγ, rfl⟩)
    rw [hw] at h; simpa using h
  · intro hx δ hδ
    obtain ⟨γ, hγ, rfl⟩ := (mem_map_frequencies B e δ).mp hδ
    rw [hw]; simpa using hx γ hγ
@[simp] lemma card_map [Fintype G] [Fintype H] (B : BohrSet G) (e : G ≃+ H) :
    (B.map e).carrier.card = B.carrier.card := by
  classical exact (card_bijective e e.bijective fun x => (map_mem_carrier B e x).symm).symm
noncomputable def doublingEquiv (N : ℕ) (hN : Odd N) : ZMod N ≃+ ZMod N :=
  AddEquiv.ofBijective ({ toFun := fun x => x + x, map_zero' := by simp, map_add' := fun _ _ => by abel } : ZMod N →+ ZMod N) (by
    simpa [two_mul] using IsUnit.isUnit_iff_mulLeft_bijective.mp
      ((ZMod.isUnit_iff_coprime 2 N).2 (Nat.coprime_two_left.mpr hN)))
@[simp] lemma doublingEquiv_apply (N : ℕ) (hN : Odd N) (x : ZMod N) : doublingEquiv N hN x = x + x := by simp [doublingEquiv]
def Regular [Fintype G] (B : BohrSet G) : Prop :=
  let d : ℕ := max B.rank 1
  ∀ τ : ℝ≥0, τ ≤ 1 / (100 * (d : ℝ≥0)) →
    (1 - 100 * (d : ℝ) * τ) * B.carrier.card ≤ (B.dilate (1 - τ)).carrier.card ∧
    ((B.dilate (1 + τ)).carrier.card : ℝ) ≤ (1 + 100 * (d : ℝ) * τ) * B.carrier.card
lemma regular_map [Fintype G] [Fintype H] (B : BohrSet G) (e : G ≃+ H) (hB : B.Regular) : (B.map e).Regular := by
  classical
  unfold Regular at hB ⊢; simp only [rank_map]
  intro τ hτ; have h := hB τ hτ
  have dm (t : NNReal) : (B.map e).dilate t = (B.dilate t).map e := rfl
  simpa only [dm, card_map] using h
lemma regular_translate_variation [Fintype G] [DecidableEq G] {B : BohrSet G} (hB : B.Regular) {τ : ℝ≥0}
    (hτ : τ ≤ 1 / (100 * (max B.rank 1 : ℕ) : ℝ≥0)) {t : G} (ht : t ∈ (B.dilate τ).carrier) :
    ∑ x : G, |uniformMass B.carrier (x - t) - uniformMass B.carrier x| ≤ 200 * ((max B.rank 1 : ℕ) : ℝ) * τ := by
  let d := max B.rank 1
  have hτ1 : τ ≤ 1 := hτ.trans ((div_le_one (by positivity)).mpr (by exact_mod_cast (show 1 ≤ 100 * d by omega)))
  let W := (B.dilate (1 + τ)).carrier \ (B.dilate (1 - τ)).carrier
  have hsub : ∀ x : G, |uniformMass B.carrier (x - t) - uniformMass B.carrier x| ≤
      if x ∈ W then (B.carrier.card : ℝ)⁻¹ else 0 := fun x => by
    by_cases h1 : x - t ∈ B.carrier <;> by_cases h2 : x ∈ B.carrier
    · simp [uniformMass, h1, h2]; split_ifs <;> positivity
    · have hW : x ∈ W := mem_sdiff.mpr ⟨by simpa using add_mem_dilate (by simpa using h1 : x - t ∈ (B.dilate 1).carrier) ht,
        fun hx => h2 (by simpa using carrier_mono (B := B) tsub_le_self hx)⟩
      simp [uniformMass, h1, h2, hW, abs_of_nonneg]
    · have hW : x ∈ W := mem_sdiff.mpr ⟨carrier_mono (B := B) (le_add_of_nonneg_right zero_le) (by simpa using h2),
        fun hx => h1 (by have := add_mem_dilate hx (neg_mem_iff.mpr ht); rw [tsub_add_cancel_of_le hτ1, dilate_one] at this; simpa [sub_eq_add_neg] using this)⟩
      simp [uniformMass, h1, h2, hW, abs_of_nonneg]
    · simp [uniformMass, h1, h2]; split_ifs <;> positivity
  have hsum : ∑ x : G, |uniformMass B.carrier (x - t) - uniformMass B.carrier x| ≤ (W.card : ℝ) / B.carrier.card :=
    (sum_le_sum fun x _ => hsub x).trans_eq (by simp [sum_ite_mem, univ_inter, div_eq_mul_inv])
  have hle : (B.dilate (1 - τ)).carrier ⊆ (B.dilate (1 + τ)).carrier :=
    carrier_mono (tsub_le_self.trans (le_add_of_nonneg_right zero_le))
  have hWcard : (W.card : ℝ) = ((B.dilate (1 + τ)).carrier.card : ℝ) - (B.dilate (1 - τ)).carrier.card := by
    rw [card_sdiff_of_subset hle, Nat.cast_sub (card_le_card hle)]
  have hBc : (0 : ℝ) < B.carrier.card := Nat.cast_pos.mpr B.carrier_nonempty.card_pos
  have jt := hB τ hτ
  refine hsum.trans ((div_le_iff₀ hBc).mpr ?_); rw [hWcard]; nlinarith [jt.1, jt.2]
noncomputable def phase (z : AddCircle (1 : ℝ)) : ℝ :=
  (QuotientAddGroup.equivIcoMod (p := (1 : ℝ)) (by norm_num) (-1 / 2) z).1
@[simp] lemma coe_phase (z : AddCircle (1 : ℝ)) : ((phase z : ℝ) : AddCircle (1 : ℝ)) = z := by
  let e := QuotientAddGroup.equivIcoMod (p := (1 : ℝ)) (by norm_num) (-1 / 2)
  have h := e.symm_apply_apply z
  change ((phase z : ℝ) : AddCircle (1 : ℝ)) = z
  simpa only [e, phase, QuotientAddGroup.equivIcoMod_symm_apply] using h
lemma abs_phase_le_half (z : AddCircle (1 : ℝ)) : |phase z| ≤ 1 / 2 := by
  have hz := (QuotientAddGroup.equivIcoMod (p := (1 : ℝ)) (by norm_num) (-1 / 2) z).2
  change -1 / 2 ≤ phase z ∧ phase z < -1 / 2 + 1 at hz
  rw [abs_le]; constructor <;> linarith
lemma norm_eq_abs_phase (z : AddCircle (1 : ℝ)) : ‖z‖ = |phase z| := by
  conv_lhs => rw [← coe_phase z]
  exact (AddCircle.norm_coe_eq_abs_iff (1 : ℝ) (by norm_num)).2 (by simpa using abs_phase_le_half z)
lemma card_le_narrow [Fintype G] (B : BohrSet G) (scale : NNReal) {m : ℕ} (hm : 0 < m) :
    (B.dilate scale).carrier.card ≤ (2 * m + 1) ^ B.rank * (B.dilate (scale / (m : NNReal))).carrier.card := by
  classical
  let bin (w r : ℝ) : Fin (2 * m + 1) := ⟨min ⌊(r + w) * (m : ℝ) / w⌋₊ (2 * m), Nat.lt_succ_iff.mpr (Nat.min_le_right _ _)⟩
  let q : ↥(B.dilate scale).carrier → (B.frequencies → Fin (2 * m + 1)) :=
    fun x γ => bin ((scale : ℝ) * B.width γ.1) (phase (γ.1 x.1))
  have hsub {x y : ↥(B.dilate scale).carrier} (hxy : q x = q y) : x.1 - y.1 ∈ (B.dilate (scale / (m : NNReal))).carrier := by
    rw [mem_carrier]; intro γ hγ
    have hx := (mem_carrier _ _).mp x.2 γ hγ; have hy := (mem_carrier _ _).mp y.2 γ hγ
    simp only [dilate_width, NNReal.coe_mul] at hx hy ⊢
    rw [norm_eq_abs_phase] at hx hy
    have hdist : ‖γ (x.1 - y.1)‖ ≤ |phase (γ x.1) - phase (γ y.1)| := by
      have h1 : (((phase (γ x.1) - phase (γ y.1) : ℝ) : ℝ) : AddCircle (1 : ℝ)) = γ (x.1 - y.1) := by simp [map_sub]
      rw [← h1]
      simpa only [Real.norm_eq_abs] using (QuotientAddGroup.norm_mk_le_norm (S := AddSubgroup.zmultiples (1 : ℝ)) :
        ‖((phase (γ x.1) - phase (γ y.1) : ℝ) : AddCircle (1 : ℝ))‖ ≤ ‖phase (γ x.1) - phase (γ y.1)‖)
    refine hdist.trans ?_
    set w := (scale : ℝ) * B.width γ; set r := phase (γ x.1); set s := phase (γ y.1)
    have hbin : bin w r = bin w s := congrFun hxy ⟨γ, hγ⟩
    have hbd : |r - s| ≤ w / (m : ℝ) := by
      by_cases hw0 : w = 0
      · rw [hw0] at hx hy ⊢; simp [abs_eq_zero.mp (le_antisymm hx (abs_nonneg _)), abs_eq_zero.mp (le_antisymm hy (abs_nonneg _))]
      have hw : 0 < w := lt_of_le_of_ne (by positivity) (Ne.symm hw0)
      have hmR : (0 : ℝ) < m := by exact_mod_cast hm
      let ur := (r + w) * (m : ℝ) / w; let us := (s + w) * (m : ℝ) / w
      have hr' := abs_le.mp hx; have hs' := abs_le.mp hy
      have hur0 : 0 ≤ ur := div_nonneg (mul_nonneg (by linarith) hmR.le) hw.le
      have hus0 : 0 ≤ us := div_nonneg (mul_nonneg (by linarith) hmR.le) hw.le
      have hur_le : ⌊ur⌋₊ ≤ 2 * m := Nat.lt_succ_iff.mp ((Nat.floor_lt hur0).mpr
        (((div_le_iff₀ hw).mpr (by push_cast; nlinarith : (r + w) * (m : ℝ) ≤ (2 * m : ℕ) * w)).trans_lt
          (by exact_mod_cast Nat.lt_succ_self (2 * m))))
      have hus_le : ⌊us⌋₊ ≤ 2 * m := Nat.lt_succ_iff.mp ((Nat.floor_lt hus0).mpr
        (((div_le_iff₀ hw).mpr (by push_cast; nlinarith : (s + w) * (m : ℝ) ≤ (2 * m : ℕ) * w)).trans_lt
          (by exact_mod_cast Nat.lt_succ_self (2 * m))))
      have hfl : ⌊ur⌋₊ = ⌊us⌋₊ := by
        simpa only [bin, ur, us, Nat.min_eq_left hur_le, Nat.min_eq_left hus_le] using congrArg Fin.val hbin
      have hdiff : ur - us = (r - s) * (m : ℝ) / w := by dsimp [ur, us]; field_simp; ring
      have h1 : ur - us < 1 := by linarith [Nat.lt_floor_add_one ur, Nat.floor_le hus0, show (⌊ur⌋₊ : ℝ) = ⌊us⌋₊ by exact_mod_cast hfl]
      have h2 : -1 < ur - us := by linarith [Nat.lt_floor_add_one us, Nat.floor_le hur0, show (⌊ur⌋₊ : ℝ) = ⌊us⌋₊ by exact_mod_cast hfl]
      rw [hdiff] at h1 h2
      have d1 : (r - s) * (m : ℝ) < w := by simpa using (div_lt_iff₀ hw).mp h1
      have d2 : -w < (r - s) * (m : ℝ) := by simpa using (lt_div_iff₀ hw).mp h2
      exact (abs_lt.mpr ⟨by simpa [neg_div] using (div_lt_iff₀ hmR).mpr d2, (lt_div_iff₀ hmR).mpr d1⟩).le
    exact hbd.trans_eq (by dsimp [w]; push_cast; field_simp)
  have hfib (a : B.frequencies → Fin (2 * m + 1)) : Fintype.card {x // q x = a} ≤ (B.dilate (scale / (m : NNReal))).carrier.card := by
    by_cases hne : Nonempty {x // q x = a}
    · let x₀ := Classical.choice hne
      let f : {x // q x = a} → ↥(B.dilate (scale / (m : NNReal))).carrier := fun x => ⟨x.1.1 - x₀.1.1, hsub (x.2.trans x₀.2.symm)⟩
      exact (Fintype.card_le_of_injective f fun x y h => Subtype.ext (Subtype.ext (sub_left_injective (congrArg Subtype.val h)))).trans_eq (Fintype.card_coe _)
    · simp [not_nonempty_iff.mp hne]
  have hS : Fintype.card (B.frequencies → Fin (2 * m + 1)) = (2 * m + 1) ^ B.rank := by rw [Fintype.card_pi]; simp [rank]
  rw [← Fintype.card_coe (B.dilate scale).carrier, ← hS]
  by_contra h
  obtain ⟨a, ha⟩ := Fintype.exists_lt_card_fiber_of_mul_lt_card (f := q) (n := (B.dilate (scale / (m : NNReal))).carrier.card) (by omega)
  exact not_lt_of_ge ((Fintype.card_subtype _).symm.trans_le (hfib a)) ha
lemma exists_regular_dilate [Fintype G] (B : BohrSet G) :
    ∃ scale : NNReal, 1 / 2 ≤ scale ∧ scale ≤ 1 ∧ (B.dilate scale).Regular := by
  classical
  let d : ℕ := max B.rank 1
  have hd : (0 : ℝ) < d := by positivity
  let f (s : ℝ) : ℝ := Real.log ((B.dilate s.toNNReal).carrier.card : ℝ) / d
  have hf_mono : Monotone f := fun s t hst => div_le_div_of_nonneg_right
    (Real.log_le_log (by exact_mod_cast (B.dilate _).carrier_nonempty.card_pos)
      (by exact_mod_cast card_le_card (carrier_mono (Real.toNNReal_mono hst)))) hd.le
  have hf_grow : f (5 / 4) - f (1 / 4) < 5 := by
    have hpack : (B.dilate (5 / 4)).carrier.card ≤ 11 ^ B.rank * (B.dilate (1 / 4)).carrier.card := by
      simpa [show (5 / 4 : NNReal) / (5 : NNReal) = 1 / 4 by norm_num] using B.card_le_narrow (5 / 4) (m := 5) (by norm_num)
    have c1 : (0 : ℝ) < (B.dilate (1 / 4)).carrier.card := by exact_mod_cast (B.dilate (1 / 4)).carrier_nonempty.card_pos
    have c5 : (0 : ℝ) < (B.dilate (5 / 4)).carrier.card := by exact_mod_cast (B.dilate (5 / 4)).carrier_nonempty.card_pos
    have hlog := Real.log_le_log c5 (show ((B.dilate (5 / 4)).carrier.card : ℝ) ≤ (11 : ℝ) ^ B.rank * (B.dilate (1 / 4)).carrier.card by exact_mod_cast hpack)
    rw [Real.log_mul (by positivity) c1.ne', Real.log_pow] at hlog
    have h11 : Real.log 11 < 5 := by
      have h : Real.log 11 ≤ Real.log ((2 : ℝ) ^ 4) := Real.log_le_log (by norm_num) (by norm_num)
      rw [Real.log_pow] at h; norm_num at h; linarith [Real.log_two_lt_d9]
    have hrank : (B.rank : ℝ) ≤ d := by exact_mod_cast le_max_left B.rank 1
    have hbd : (B.rank : ℝ) * Real.log 11 < 5 * d := by nlinarith [Real.log_nonneg (by norm_num : (1 : ℝ) ≤ 11)]
    dsimp [f]; rw [div_sub_div_same, div_lt_iff₀ hd]
    have e5 : (5 / 4 : ℝ).toNNReal = 5 / 4 := NNReal.eq (by norm_num)
    have e1 : (1 / 4 : ℝ).toNNReal = 1 / 4 := NNReal.eq (by norm_num)
    rw [e5, e1]; linarith
  have hctrl : ∃ x ∈ Set.Icc (1 / 2 : ℝ) 1, ∀ y ∈ Set.Icc (1 / 4 : ℝ) (5 / 4), |f y - f x| ≤ 60 * |y - x| := by
    by_contra! hbad
    let bad : Set (ℝ × ℝ) := {p | 1 / 4 ≤ p.1 ∧ p.1 < p.2 ∧ p.2 ≤ 5 / 4 ∧ 60 * (p.2 - p.1) < f p.2 - f p.1}
    let ctr (p : ℝ × ℝ) := (p.1 + p.2) / 2; let rad (p : ℝ × ℝ) := (p.2 - p.1) / 2
    obtain ⟨u, hu_sub, hu_disj, hu_cov⟩ := Vitali.exists_disjoint_subfamily_covering_enlargement_closedBall
      bad ctr rad (1 / 2) (fun p hp => by dsimp [bad, rad] at hp ⊢; linarith) 5 (by norm_num)
    have hcov : Set.Icc (1 / 2 : ℝ) 1 ⊆ ⋃ b : ↥u, Metric.ball (ctr b.1) (6 * rad b.1) := fun x hx => by
      obtain ⟨y, hy, hxy⟩ := hbad x hx
      let p := (min x y, max x y)
      have hp : p ∈ bad := by
        dsimp [bad, p]
        rcases le_total x y with hle | hle
        · rw [min_eq_left hle, max_eq_right hle]
          rw [abs_of_nonneg (sub_nonneg.mpr (hf_mono hle)), abs_of_nonneg (sub_nonneg.mpr hle)] at hxy
          exact ⟨by linarith [hx.1], lt_of_le_of_ne hle fun h => by subst h; norm_num at hxy, hy.2, hxy⟩
        · rw [min_eq_right hle, max_eq_left hle]
          rw [abs_sub_comm (f y) (f x), abs_of_nonneg (sub_nonneg.mpr (hf_mono hle)),
            abs_sub_comm y x, abs_of_nonneg (sub_nonneg.mpr hle)] at hxy
          exact ⟨hy.1, lt_of_le_of_ne hle fun h => by subst h; norm_num at hxy, by linarith [hx.2], hxy⟩
      obtain ⟨b, hbu, hbx⟩ := hu_cov p hp
      have hxp : x ∈ Metric.closedBall (ctr p) (rad p) := by
        rw [Real.closedBall_eq_Icc]; dsimp [ctr, rad, p]; constructor <;> rcases le_total x y with hle | hle <;> simp [hle] <;> linarith
      have hb : dist x (ctr b) ≤ 5 * rad b := Metric.mem_closedBall.mp (hbx hxp)
      exact Set.mem_iUnion.mpr ⟨⟨b, hbu⟩, Metric.mem_ball.mpr (by have := (hu_sub hbu).2.1; dsimp [rad] at hb ⊢; linarith)⟩
    obtain ⟨v, hv⟩ := isCompact_Icc.elim_finite_subcover (fun b : ↥u => Metric.ball (ctr b.1) (6 * rad b.1)) (fun _ => Metric.isOpen_ball) hcov
    have hv_ne : v.Nonempty := by
      by_contra h0; rw [not_nonempty_iff_eq_empty] at h0
      simpa [h0] using hv (show (1 / 2 : ℝ) ∈ Set.Icc (1 / 2) 1 by norm_num)
    have hlen : (1 / 2 : ℝ) ≤ 6 * ∑ b ∈ v, (b.1.2 - b.1.1) := by
      have hnn : 0 ≤ 6 * ∑ b ∈ v, (b.1.2 - b.1.1) := mul_nonneg (by norm_num) (sum_nonneg fun b _ => by linarith [(hu_sub b.2).2.1])
      rw [← ENNReal.ofReal_le_ofReal_iff hnn, show ENNReal.ofReal (1 / 2 : ℝ) = MeasureTheory.volume (Set.Icc (1 / 2 : ℝ) 1) by rw [Real.volume_Icc]; norm_num]
      refine (MeasureTheory.measure_mono hv).trans ((MeasureTheory.measure_biUnion_finset_le v _).trans_eq ?_)
      simp only [Real.volume_ball]; rw [← ENNReal.ofReal_sum_of_nonneg fun b _ => by dsimp [rad]; linarith [(hu_sub b.2).2.1]]
      congr 1; rw [mul_sum]; exact sum_congr rfl fun b _ => by dsimp [rad]; ring
    let F : Finset (ℝ × ℝ) := v.map ⟨Subtype.val, Subtype.val_injective⟩
    have hF_in : ∀ ⦃z⦄, z ∈ F → (1 / 4 : ℝ) ≤ z.1 ∧ z.1 ≤ z.2 ∧ z.2 ≤ 5 / 4 := fun z hz => by
      obtain ⟨b, _, rfl⟩ := mem_map.mp hz; have hb := hu_sub b.2; exact ⟨hb.1, hb.2.1.le, hb.2.2.1⟩
    have hF_disj : (F : Set (ℝ × ℝ)).PairwiseDisjoint fun z => Set.Icc z.1 z.2 := fun z hz w hw hzw => by
      obtain ⟨bz, _, rfl⟩ := mem_map.mp hz; obtain ⟨bw, _, rfl⟩ := mem_map.mp hw
      have hcb (p : ℝ × ℝ) : Metric.closedBall (ctr p) (rad p) = Set.Icc p.1 p.2 := by rw [Real.closedBall_eq_Icc]; dsimp [ctr, rad]; congr <;> ring
      have hd' := hu_disj bz.2 bw.2 (by simpa using hzw)
      change Disjoint (Metric.closedBall (ctr bz) (rad bz)) (Metric.closedBall (ctr bw) (rad bw)) at hd'
      rwa [hcb, hcb] at hd'
    have htel : ∑ z ∈ F, (f z.2 - f z.1) ≤ f (5 / 4) - f (1 / 4) := by
      rw [← F.sum_intervalGapsWithin_add_sum_eq_sub rfl (a := (1 / 4 : ℝ)) (b := (5 / 4 : ℝ)) f, le_add_iff_nonneg_left]
      exact sum_nonneg fun i _ => sub_nonneg.mpr (hf_mono (F.intervalGapsWithin_fst_le_snd rfl _ (by norm_num) hF_in hF_disj))
    have hgt : 60 * ∑ b ∈ v, (b.1.2 - b.1.1) < ∑ z ∈ F, (f z.2 - f z.1) := by
      rw [sum_map, mul_sum]; exact sum_lt_sum_of_nonempty hv_ne fun b _ => (hu_sub b.2).2.2.2
    linarith
  obtain ⟨r, hr, hJ⟩ := hctrl
  let scale : NNReal := r.toNNReal
  have hsr : (scale : ℝ) = r := Real.coe_toNNReal r (by linarith [hr.1])
  have hlo : (1 / 2 : NNReal) ≤ scale := NNReal.coe_le_coe.mp (by rw [hsr]; norm_num; exact hr.1)
  have hhi : scale ≤ 1 := NNReal.coe_le_coe.mp (by rw [hsr]; norm_num; exact hr.2)
  refine ⟨scale, hlo, hhi, ?_⟩
  simp only [Regular, dilate_rank, dilate_dilate]
  intro τ hτ
  have hτR : (τ : ℝ) ≤ 1 / (100 * (d : ℝ)) := by exact_mod_cast hτ
  have hτ1 : τ ≤ 1 := hτ.trans ((div_le_one (by positivity)).mpr (by exact_mod_cast (show 1 ≤ 100 * d by omega)))
  have hτ100 : (τ : ℝ) ≤ 1 / 100 := hτR.trans (div_le_div_of_nonneg_left (by norm_num) (by norm_num) (by
    have : (1 : ℝ) ≤ d := by exact_mod_cast le_max_right B.rank 1
    linarith))
  let s1 : NNReal := (1 - τ) * scale; let s2 : NNReal := (1 + τ) * scale
  have hs1 : (s1 : ℝ) = (1 - (τ : ℝ)) * r := by dsimp [s1]; rw [NNReal.coe_sub hτ1, hsr]; simp
  have hs2 : (s2 : ℝ) = (1 + (τ : ℝ)) * r := by dsimp [s2]; rw [hsr]
  have bnd {s : NNReal} (hs : (s : ℝ) ∈ Set.Icc (1 / 4 : ℝ) (5 / 4)) (hd' : |(s : ℝ) - r| ≤ τ) :
      |Real.log ((B.dilate s).carrier.card : ℝ) - Real.log ((B.dilate scale).carrier.card : ℝ)| ≤ 60 * d * τ := by
    have h := hJ (s : ℝ) hs
    simp only [f, Real.toNNReal_coe, show r.toNNReal = scale from rfl, div_sub_div_same, abs_div, abs_of_pos hd] at h
    exact ((div_le_iff₀ hd).mp h).trans (by nlinarith)
  have e1 := bnd ⟨by rw [hs1]; nlinarith [hr.1, hr.2], by rw [hs1]; nlinarith [hr.1, hr.2, NNReal.coe_nonneg τ]⟩
    (by rw [hs1, show (1 - (τ : ℝ)) * r - r = -(τ * r) by ring, abs_neg, abs_of_nonneg (by nlinarith [hr.1, NNReal.coe_nonneg τ])]; nlinarith [hr.2, NNReal.coe_nonneg τ])
  have e2 := bnd ⟨by rw [hs2]; nlinarith [hr.1, NNReal.coe_nonneg τ], by rw [hs2]; nlinarith [hr.2, NNReal.coe_nonneg τ]⟩
    (by rw [hs2, show (1 + (τ : ℝ)) * r - r = τ * r by ring, abs_of_nonneg (by nlinarith [hr.1, NNReal.coe_nonneg τ])]; nlinarith [hr.2, NNReal.coe_nonneg τ])
  let u : ℝ := 100 * d * τ
  have hu0 : 0 ≤ u := by positivity
  have hu1 : u ≤ 1 := by dsimp [u]; exact (mul_le_mul_of_nonneg_left hτR (by positivity)).trans_eq (by field_simp)
  have hsc : (0 : ℝ) < (B.dilate scale).carrier.card := by exact_mod_cast (B.dilate scale).carrier_nonempty.card_pos
  constructor
  · change (1 - u) * ((B.dilate scale).carrier.card : ℝ) ≤ (B.dilate s1).carrier.card
    by_cases hu : u = 1
    · rw [hu]; norm_num
    · have h1u : 0 < 1 - u := sub_pos.mpr (lt_of_le_of_ne hu1 hu)
      have hcs1 : (0 : ℝ) < (B.dilate s1).carrier.card := by exact_mod_cast (B.dilate s1).carrier_nonempty.card_pos
      rw [← Real.log_le_log_iff (mul_pos h1u hsc) hcs1, Real.log_mul h1u.ne' hsc.ne']
      linarith [Real.log_le_sub_one_of_pos h1u, (abs_le.mp e1).1, show 60 * (d : ℝ) * τ = 3 / 5 * u by dsimp [u]; ring]
  · change ((B.dilate s2).carrier.card : ℝ) ≤ (1 + u) * (B.dilate scale).carrier.card
    have hcs2 : (0 : ℝ) < (B.dilate s2).carrier.card := by exact_mod_cast (B.dilate s2).carrier_nonempty.card_pos
    rw [← Real.log_le_log_iff hcs2 (mul_pos (by linarith) hsc), Real.log_mul (by linarith) hsc.ne']
    have hpv : 3 / 5 * u ≤ 2 * u / (u + 2) := (le_div_iff₀ (by linarith)).mpr (by nlinarith)
    linarith [Real.le_log_one_add_of_nonneg hu0, (abs_le.mp e2).2, show 60 * (d : ℝ) * τ = 3 / 5 * u by dsimp [u]; ring]
theorem card_widen_le_two [Fintype G] (B : BohrSet G) (hreg : B.Regular) {τ : ℝ≥0}
    (hτ : τ ≤ 1 / (100 * (max B.rank 1 : ℕ) : ℝ≥0)) : ((B.dilate (1 + τ)).carrier.card : ℝ) ≤ 2 * B.carrier.card := by
  have ht : (τ : ℝ) ≤ 1 / (100 * ((max B.rank 1 : ℕ) : ℝ)) := by exact_mod_cast hτ
  exact (hreg τ hτ).2.trans (mul_le_mul_of_nonneg_right
    (by linarith [(le_div_iff₀ (by positivity : 0 < 100 * ((max B.rank 1 : ℕ) : ℝ))).mp ht]) (by positivity))
theorem uniformMass_le_two_conv [Fintype G] [DecidableEq G] (B : BohrSet G) (hreg : B.Regular)
    (δ : ℝ≥0) (k : ℕ) (hscale : (k : ℝ≥0) * δ ≤ 1 / (100 * (max B.rank 1 : ℕ) : ℝ≥0))
    (ν : G → ℝ) (hν : ∀ y, 0 ≤ ν y) (hsum : ∑ y, ν y = 1)
    (hsupp : ∀ y, ν y ≠ 0 → y ∈ k • (B.dilate δ).carrier) (x : G) :
    uniformMass B.carrier x ≤ 2 * massConv (uniformMass (B.dilate (1 + k * δ)).carrier) ν x := by
  classical
  have hnsm (n : ℕ) : n • (B.dilate δ).carrier ⊆ (B.dilate (n * δ)).carrier := by
    induction n with
    | zero => simp [(B.dilate 0).zero_mem]
    | succ n ih => intro z hz; rw [succ_nsmul] at hz; obtain ⟨a, ha, b, hb, rfl⟩ := mem_add.mp hz
                   simpa [add_mul] using add_mem_dilate (ih ha) hb
  let W := (B.dilate (1 + k * δ)).carrier
  by_cases hx : x ∈ B.carrier
  · have he (y : G) : uniformMass W (x - y) * ν y = (W.card : ℝ)⁻¹ * ν y := by
      by_cases hy : ν y = 0
      · simp [hy]
      · simp [uniformMass, W, sub_mem_dilate (by simpa using hx : x ∈ (B.dilate 1).carrier) (hnsm k (hsupp y hy))]
    change uniformMass B.carrier x ≤ 2 * massConv (uniformMass W) ν x
    simp only [uniformMass, if_pos hx, massConv] at he ⊢
    simp_rw [he]; rw [← mul_sum, hsum, mul_one]
    have hp : (0 : ℝ) < B.carrier.card := by exact_mod_cast B.carrier_nonempty.card_pos
    have hw : (0 : ℝ) < W.card := by exact_mod_cast (B.dilate _).carrier_nonempty.card_pos
    rw [← one_div, ← div_eq_mul_inv, div_le_div_iff₀ hp hw, one_mul]
    exact B.card_widen_le_two hreg hscale
  · simp only [uniformMass, if_neg hx, massConv]
    exact mul_nonneg (by norm_num) (sum_nonneg fun y _ => mul_nonneg (by positivity) (hν y))
theorem size_lower_bound [Fintype G] (B : BohrSet G) (ρ : ℝ≥0) (hρ : 0 < ρ) (hρ₁ : ρ ≤ 1)
    (hw : ∀ γ ∈ B.frequencies, ρ ≤ B.width γ) : ((ρ : ℝ) / 6) ^ B.rank * Fintype.card G ≤ B.carrier.card := by
  classical
  let U : BohrSet G := ⟨B.frequencies, fun _ => 1⟩
  have hU : U.carrier = univ := eq_univ_of_forall fun x => (mem_carrier _ _).mpr fun γ _ => by
    change ‖γ x‖ ≤ (1 : ℝ); rw [norm_eq_abs_phase]; linarith [abs_phase_le_half (γ x)]
  let m : ℕ := ⌈1 / (ρ : ℝ)⌉₊
  have hρR : 0 < (ρ : ℝ) := by exact_mod_cast hρ
  have hm : 0 < m := Nat.ceil_pos.mpr (by positivity)
  have hmR : (0 : ℝ) < m := by exact_mod_cast hm
  have hw' : 1 / (m : ℝ) ≤ ρ := (div_le_iff₀ hmR).mpr (by linarith [(div_le_iff₀ hρR).mp (Nat.le_ceil (1 / (ρ : ℝ)))])
  have hincl : (U.dilate (1 / (m : ℝ≥0))).carrier ⊆ B.carrier := fun x hx => (mem_carrier _ _).mpr fun γ hγ => by
    have h : ‖γ x‖ ≤ ((1 / (m : ℝ≥0) : ℝ≥0) : ℝ) * 1 := (mem_carrier _ _).mp hx γ hγ
    push_cast at h; exact (by simpa using h : ‖γ x‖ ≤ 1 / (m : ℝ)).trans (hw'.trans (by exact_mod_cast hw γ hγ))
  have hpack := (U.card_le_narrow 1 hm).trans (Nat.mul_le_mul_right _ (Nat.pow_le_pow_left (by omega : 2 * m + 1 ≤ 3 * m) _))
  rw [dilate_one, hU, card_univ] at hpack
  have hg : (Fintype.card G : ℝ) ≤ (3 * (m : ℝ)) ^ B.rank * B.carrier.card := by
    exact_mod_cast hpack.trans (Nat.mul_le_mul_left _ (card_le_card hincl))
  have hmprod : (ρ : ℝ) * m ≤ 2 := by
    have ht := (lt_div_iff₀ hρR).mp (show (m : ℝ) - 1 < 1 / (ρ : ℝ) by linarith [Nat.ceil_lt_add_one (by positivity : 0 ≤ 1 / (ρ : ℝ))])
    have hh : (ρ : ℝ) ≤ 1 := by exact_mod_cast hρ₁
    nlinarith
  calc ((ρ : ℝ) / 6) ^ B.rank * Fintype.card G ≤ ((ρ : ℝ) / 6) ^ B.rank * ((3 * (m : ℝ)) ^ B.rank * B.carrier.card) := by gcongr
    _ = (((ρ : ℝ) / 6) * (3 * m)) ^ B.rank * B.carrier.card := by rw [mul_pow ((ρ : ℝ) / 6) (3 * (m : ℝ)), mul_assoc]
    _ ≤ 1 * (B.carrier.card : ℝ) := mul_le_mul_of_nonneg_right (pow_le_one₀ (by positivity) (by nlinarith)) (by positivity)
    _ = _ := one_mul _
end BohrSet

private lemma survivor_sum {V Z : Type*} [Fintype Z] [DecidableEq Z] (F : Finset V) (n : V → Finset Z) (p : ℕ) :
    ∑ t : Fin p → Z, (((F.filter fun x => ∀ i, t i ∈ n x).card) : ℝ) = ∑ x ∈ F, ((n x).card : ℝ) ^ p := by
  classical
  have hnat : ∑ t : Fin p → Z, (F.filter fun x => ∀ i, t i ∈ n x).card = ∑ x ∈ F, (n x).card ^ p := by
    simp_rw [card_filter]; rw [sum_comm]
    refine sum_congr rfl fun x _ => ?_
    rw [sum_boole, show univ.filter (fun t : Fin p → Z => ∀ i, t i ∈ n x) = Fintype.piFinset (fun _ => n x) by ext; simp,
      Fintype.card_piFinset_const]; rfl
  exact_mod_cast hnat

theorem asymmetric_sifting {X Y Z : Type*} [Fintype Z] [DecidableEq Z] [DecidableEq X] [DecidableEq Y]
    (B : Finset X) (D : Finset Y) (hB : B.Nonempty) (hD : D.Nonempty) (L : X → Finset Z) (R : Y → Finset Z)
    (p : ℕ) {l r M δ : ℝ} (hl : 0 < l) (hr : 0 < r) (hM : 0 < M) (hδ : 0 < δ)
    (hL : ∀ x ∈ B, ((L x).card : ℝ) ≤ l) (hR : ∀ y ∈ D, ((R y).card : ℝ) ≤ r)
    (hmom : B.card * (D.card : ℝ) * M ≤ ∑ e ∈ B ×ˢ D, ((L e.1 ∩ R e.2).card : ℝ) ^ p) :
    ∃ S ⊆ B, ∃ T ⊆ D, B.card * M / (4 * r ^ p) < S.card ∧ D.card * M / (4 * l ^ p) < T.card ∧
      (((S ×ˢ T).filter (fun e => ((L e.1 ∩ R e.2).card : ℝ) ^ p < δ * M / 2)).card : ℝ) < δ * S.card * T.card := by
  classical
  let N (e : X × Y) := L e.1 ∩ R e.2
  let E := (B ×ˢ D).filter fun e => ((N e).card : ℝ) ^ p < δ * M / 2
  have hu : ∑ e ∈ E, ((N e).card : ℝ) ^ p < B.card * (D.card : ℝ) * (δ * M / 2) := by
    rw [sum_filter]
    exact (sum_lt_sum_of_nonempty (hB.product hD) fun e _ => by split_ifs with h; exact h; positivity).trans_eq
      (by simp [card_product])
  let a := B.card * M / (4 * r ^ p); let b := D.card * M / (4 * l ^ p)
  have ha : 0 ≤ a := by positivity
  have hb : 0 ≤ b := by positivity
  have hgain : δ * (a * (∑ y ∈ D, ((R y).card : ℝ) ^ p) + b * (∑ x ∈ B, ((L x).card : ℝ) ^ p)) +
      (∑ e ∈ E, ((N e).card : ℝ) ^ p) < δ * ∑ e ∈ B ×ˢ D, ((N e).card : ℝ) ^ p := by
    have hR' : ∑ y ∈ D, ((R y).card : ℝ) ^ p ≤ D.card * r ^ p := (sum_le_sum fun y hy => pow_le_pow_left₀ (by positivity) (hR y hy) _).trans_eq (by simp)
    have hL' : ∑ x ∈ B, ((L x).card : ℝ) ^ p ≤ B.card * l ^ p := (sum_le_sum fun x hx => pow_le_pow_left₀ (by positivity) (hL x hx) _).trans_eq (by simp)
    have h1 := add_le_add (mul_le_mul_of_nonneg_left hR' ha) (mul_le_mul_of_nonneg_left hL' hb)
    have h2 : a * (D.card * r ^ p) + b * (B.card * l ^ p) = B.card * (D.card : ℝ) * M / 2 := by dsimp [a, b]; field_simp; ring
    linarith only [mul_le_mul_of_nonneg_left (h1.trans h2.le) hδ.le, hu, mul_le_mul_of_nonneg_left hmom hδ.le]
  have hrect (t : Fin p → Z) : ((B ×ˢ D).filter fun e => ∀ i, t i ∈ N e) = (B.filter fun x => ∀ i, t i ∈ L x) ×ˢ (D.filter fun y => ∀ i, t i ∈ R y) := by
    ext e; simp only [N, mem_filter, mem_product, mem_inter]; grind
  rw [← survivor_sum D R p, ← survivor_sum B L p, ← survivor_sum E N p, ← survivor_sum (B ×ˢ D) N p] at hgain
  simp only [mul_sum, ← sum_add_distrib, hrect, card_product, Nat.cast_mul] at hgain
  obtain ⟨t, _, ht⟩ := exists_lt_of_sum_lt hgain
  let S := B.filter fun x => ∀ i, t i ∈ L x; let T := D.filter fun y => ∀ i, t i ∈ R y
  have hlt : a * T.card + b * S.card < (S.card : ℝ) * T.card := by
    by_contra! h; linarith only [ht, Nat.cast_nonneg (α := ℝ) (E.filter fun e => ∀ i, t i ∈ N e).card, mul_le_mul_of_nonneg_left h hδ.le]
  have hsub : (S ×ˢ T).filter (fun e => ((N e).card : ℝ) ^ p < δ * M / 2) ⊆ E.filter fun e => ∀ i, t i ∈ N e := fun e he => by
    obtain ⟨hp, hlt'⟩ := mem_filter.mp he; obtain ⟨hs, ht'⟩ := mem_product.mp hp
    exact mem_filter.mpr ⟨mem_filter.mpr ⟨mem_product.mpr ⟨(mem_filter.mp hs).1, (mem_filter.mp ht').1⟩, hlt'⟩,
      fun i => mem_inter.mpr ⟨(mem_filter.mp hs).2 i, (mem_filter.mp ht').2 i⟩⟩
  refine ⟨S, filter_subset _ _, T, filter_subset _ _,
    by by_contra! hx; dsimp [a] at hlt; linarith only [hlt, mul_le_mul_of_nonneg_right hx (Nat.cast_nonneg (α := ℝ) T.card), mul_nonneg hb (Nat.cast_nonneg (α := ℝ) S.card)],
    by by_contra! hy; dsimp [b] at hlt; linarith only [hlt, mul_le_mul_of_nonneg_left hy (Nat.cast_nonneg (α := ℝ) S.card), mul_nonneg ha (Nat.cast_nonneg (α := ℝ) T.card)], ?_⟩
  have hh : (((S ×ˢ T).filter (fun e => ((N e).card : ℝ) ^ p < δ * M / 2)).card : ℝ) ≤ (E.filter fun e => ∀ i, t i ∈ N e).card := by
    exact_mod_cast card_le_card hsub
  have hAB : 0 ≤ a * T.card + b * S.card := add_nonneg (mul_nonneg ha (Nat.cast_nonneg _)) (mul_nonneg hb (Nat.cast_nonneg _))
  linarith only [ht, hh, mul_nonneg hδ.le hAB, mul_assoc δ (S.card : ℝ) (T.card : ℝ)]

noncomputable def configurationTuples {G : Type*} [AddCommGroup G] [Fintype G] (k : ℕ) (T : Finset G) : Finset (Fin k → G) := by
  classical exact univ.filter fun x => (∀ i, x i ∈ T) ∧ ∀ i j, i ≠ j → ∃ z ∈ T, x i + x j = z + z

private lemma mem_configurationTuples {G : Type*} [AddCommGroup G] [Fintype G] {k : ℕ} {T : Finset G} {x : Fin k → G}
    (hx : x ∈ configurationTuples k T) : (∀ i, x i ∈ T) ∧ ∀ i j, i ≠ j → ∃ z ∈ T, x i + x j = z + z := by
  classical exact (mem_filter.mp hx).2

theorem configurationTuples_translate_le {G : Type*} [AddCommGroup G] [Fintype G] (k : ℕ) {S T : Finset G} (a : G)
    (ha : ∀ x ∈ S, x + a ∈ T) : (configurationTuples k S).card ≤ (configurationTuples k T).card := by
  classical
  refine card_le_card_of_injOn (fun x i => x i + a) (fun x hx => ?_) (fun _ _ _ _ h => funext fun i => add_right_cancel (congrFun h i))
  obtain ⟨hm, hp⟩ := (mem_filter.mp hx).2
  refine mem_filter.mpr ⟨mem_univ _, fun i => ha _ (hm i), fun i j hij => ?_⟩
  obtain ⟨z, hz, heq⟩ := hp i j hij
  exact ⟨z + a, ha _ hz, by dsimp; rw [add_add_add_comm (x i), heq]; abel⟩

noncomputable def selfCorrelation {G : Type*} [AddCommGroup G] [Fintype G] (f : G → ℝ) (x : G) := ∑ t, f (t + x) * f t

private theorem tensor_identity {V W Z : Type*} [Fintype Z] [Fintype V] [Fintype W] (p : ℕ) (v : V → ℝ) (w : W → ℝ)
    (K : V → Z → ℝ) (J : W → Z → ℝ) :
    (∑ x, ∑ y, v x * w y * (∑ z, K x z * J y z) ^ p) =
      ∑ t : Fin p → Z, (∑ x, v x * ∏ i, K x (t i)) * (∑ y, w y * ∏ i, J y (t i)) := by
  have hexp (u : Z → ℝ) : (∑ z, u z) ^ p = ∑ t : Fin p → Z, ∏ i, u (t i) := by
    simpa using Fintype.prod_sum (f := fun (_ : Fin p) (z : Z) => u z)
  simp_rw [hexp, prod_mul_distrib, mul_sum]
  calc _ = ∑ x, ∑ t : Fin p → Z, ∑ y, v x * w y * ((∏ i, K x (t i)) * ∏ i, J y (t i)) := sum_congr rfl fun _ _ => sum_comm
    _ = _ := by
      rw [sum_comm]; refine sum_congr rfl fun t _ => ?_
      simp only [sum_mul]; conv_rhs => rw [sum_comm]
      exact sum_congr rfl fun _ _ => sum_congr rfl fun _ _ => by ring

theorem correlation_moment_nonneg {G : Type*} [AddCommGroup G] [Fintype G] (f h : G → ℝ) (p : ℕ) :
    0 ≤ ∑ x, selfCorrelation h x * selfCorrelation f x ^ p := by
  have hsh (a b : G) : selfCorrelation f (a - b) = ∑ t, f (t + a) * f (t + b) :=
    (Fintype.sum_equiv (Equiv.addRight b) _ _ fun t => by simp [show t + b + (a - b) = t + a by abel]).symm
  have heq : ∑ x, selfCorrelation h x * selfCorrelation f x ^ p = ∑ a, ∑ b, h a * h b * (∑ t, f (t + a) * f (t + b)) ^ p := by
    simp_rw [← hsh]
    change ∑ x, (∑ t, h (t + x) * h t) * selfCorrelation f x ^ p = _
    simp_rw [sum_mul]
    rw [sum_comm, sum_comm (s := univ) (t := univ) (f := fun a b => h a * h b * selfCorrelation f (a - b) ^ p)]
    exact sum_congr rfl fun b _ => Fintype.sum_equiv (Equiv.addRight b) _ _ fun a => by simp [add_comm]
  rw [heq, tensor_identity]; exact sum_nonneg fun _ _ => mul_self_nonneg _

theorem decouple_moments {X Y Z : Type*} [Fintype X] [Fintype Y] [Fintype Z]
    (a : X → ℝ) (b : Y → ℝ) (F : X → Z → ℝ) (H : Y → Z → ℝ) (p : ℕ) :
    (∑ x, ∑ y, a x * b y * (∑ z, F x z * H y z) ^ p) ≤
      max (∑ x, ∑ y, a x * a y * (∑ z, F x z * F y z) ^ p) (∑ x, ∑ y, b x * b y * (∑ z, H x z * H y z) ^ p) := by
  rw [tensor_identity, tensor_identity, tensor_identity]
  have h := sum_le_sum (s := univ) fun (t : Fin p → Z) _ =>
    show 2 * ((∑ x, a x * ∏ i, F x (t i)) * (∑ y, b y * ∏ i, H y (t i))) ≤
        (∑ x, a x * ∏ i, F x (t i)) * (∑ x, a x * ∏ i, F x (t i)) +
        (∑ y, b y * ∏ i, H y (t i)) * (∑ y, b y * ∏ i, H y (t i)) by
      nlinarith [sq_nonneg ((∑ x, a x * ∏ i, F x (t i)) - (∑ y, b y * ∏ i, H y (t i)))]
  rw [← mul_sum, sum_add_distrib] at h
  exact le_max_iff.mpr (by by_contra! hn; linarith)

theorem unbalance_even_moment {X : Type*} [Fintype X] (w f : X → ℝ) {ε : ℝ} (hε : 0 < ε) (hε₁ : ε ≤ 1)
    {p : ℕ} (hp : 0 < p) (heven : Even p) (hn : ∀ j : ℕ, 0 ≤ ∑ x, w x * f x ^ j) (hmom : ε ^ p ≤ ∑ x, w x * |f x| ^ p) :
    ∃ q : ℕ, 0 < q ∧ Even q ∧ (q : ℝ) ≤ 3 * p / ε ∧ (1 + ε / 8) ^ q ≤ ∑ x, w x * (f x + 1) ^ q := by
  let s : ℕ := ⌈2 / ε⌉₊
  have hs : 0 < s := Nat.ceil_pos.mpr (by positivity)
  have hse' : 2 ≤ (s : ℝ) * ε := (div_le_iff₀ hε).mp (Nat.le_ceil _)
  have hse : (s : ℝ) * ε ≤ 3 := by
    have := (lt_div_iff₀ hε).mp (show (s : ℝ) - 1 < 2 / ε by linarith [Nat.ceil_lt_add_one (a := 2 / ε) (by positivity)])
    linarith
  have hblock : ∀ r m : ℕ, (s : ℝ) ^ r * (∑ x, w x * f x ^ (m + r)) ≤ ∑ x, w x * f x ^ m * (f x + 1) ^ (s * r) := by
    intro r; induction r with
    | zero => intro m; simp
    | succ r ih =>
      intro m
      let A (i : ℕ) := ∑ x, w x * f x ^ (m + i) * (f x + 1) ^ (s * r)
      have hexp : ∑ x, w x * f x ^ m * (f x + 1) ^ (s * (r + 1)) = ∑ i ∈ range (s + 1), (s.choose i : ℝ) * A i := by
        simp only [Nat.mul_succ, pow_add, add_pow (f _) 1 s, one_pow, mul_one, mul_sum, A]
        rw [sum_comm]; exact sum_congr rfl fun _ _ => sum_congr rfl fun _ _ => by ring
      rw [hexp]
      have hone := single_le_sum (f := fun i => (s.choose i : ℝ) * A i)
        (fun i _ => mul_nonneg (by positivity) ((mul_nonneg (by positivity) (hn _)).trans (ih _))) (show 1 ∈ range (s + 1) by simp [hs])
      simp only [Nat.choose_one_right] at hone
      refine le_trans ?_ hone
      simpa only [A, Nat.add_right_comm m r 1, Nat.add_assoc, Nat.add_comm 1 r, pow_succ, mul_assoc,
        mul_left_comm, mul_comm] using mul_le_mul_of_nonneg_left (ih (m + 1)) (Nat.cast_nonneg (α := ℝ) s)
  refine ⟨s * p, Nat.mul_pos hs hp, heven.mul_left s,
    (le_div_iff₀ hε).mpr (by rw [Nat.cast_mul]; linarith [mul_le_mul_of_nonneg_right hse (Nat.cast_nonneg (α := ℝ) p)]), ?_⟩
  have hbase : (1 + ε / 8) ^ s ≤ (2 : ℝ) :=
    calc (1 + ε / 8) ^ s ≤ (Real.exp (ε / 8)) ^ s := pow_le_pow_left₀ (by positivity) (by linarith [Real.add_one_le_exp (ε / 8)]) _
      _ = Real.exp ((s : ℝ) * (ε / 8)) := (Real.exp_nat_mul _ _).symm
      _ ≤ Real.exp (Real.log 2) := Real.exp_le_exp.mpr (by linarith [Real.log_two_gt_d9])
      _ = 2 := Real.exp_log (by norm_num)
  have he := hblock p 0; simp only [zero_add, pow_zero, mul_one] at he
  simp_rw [heven.pow_abs] at hmom
  calc (1 + ε / 8) ^ (s * p) ≤ (2 : ℝ) ^ p := by rw [pow_mul]; exact pow_le_pow_left₀ (by positivity) hbase _
    _ ≤ ((s : ℝ) * ε) ^ p := pow_le_pow_left₀ (by norm_num) hse' _
    _ = (s : ℝ) ^ p * ε ^ p := mul_pow _ _ _
    _ ≤ _ := (mul_le_mul_of_nonneg_left hmom (by positivity)).trans he

private lemma uniformMass_nonneg {G : Type*} [DecidableEq G] (A : Finset G) (y : G) : 0 ≤ uniformMass A y := by
  unfold uniformMass; split_ifs <;> positivity

private lemma sum_uniformMass {G : Type*} [Fintype G] [DecidableEq G] {A : Finset G} (hA : A.Nonempty) :
    ∑ y, uniformMass A y = 1 := by simp [uniformMass, hA.card_ne_zero]

private lemma massConv_comm {G : Type*} [Fintype G] [AddCommGroup G] (f g : G → ℝ) (x : G) :
    massConv f g x = massConv g f x :=
  Fintype.sum_equiv (Equiv.subLeft x) _ _ fun _ => by simp [mul_comm]

theorem BohrSet.uniformMass_conv_error {G : Type*} [Fintype G] [DecidableEq G] [AddCommGroup G]
    (B : BohrSet G) (hB : B.Regular) (A : Finset G) (hA : A.Nonempty) (hAB : A ⊆ B.carrier)
    {τ : ℝ≥0} (hτ : τ ≤ 1 / (100 * (max B.rank 1 : ℕ) : ℝ≥0)) {x : G} (hx : x ∈ (B.dilate τ).carrier) :
    |massConv (uniformMass B.carrier) (uniformMass A) x - (B.carrier.card : ℝ)⁻¹| ≤
      (200 * ((max B.rank 1 : ℕ) : ℝ) * τ) * (A.card : ℝ)⁻¹ := by
  have he (y : G) : uniformMass B.carrier (x - y) = uniformMass B.carrier (y - x) := by
    rw [show x - y = -(y - x) by abel]; simp only [uniformMass, BohrSet.neg_mem_iff]
  have hid : ∑ y, uniformMass B.carrier y * uniformMass A y = (B.carrier.card : ℝ)⁻¹ := by
    convert (congrArg ((B.carrier.card : ℝ)⁻¹ * ·) (sum_uniformMass hA)).trans (mul_one _) using 1
    rw [mul_sum]; refine sum_congr rfl fun y _ => ?_
    by_cases h : y ∈ A
    · simp [uniformMass, h, hAB h]
    · simp [uniformMass, h]
  rw [← hid, massConv, ← sum_sub_distrib]; simp_rw [he, ← sub_mul]
  calc _ ≤ ∑ y, |(uniformMass B.carrier (y - x) - uniformMass B.carrier y) * uniformMass A y| := abs_sum_le_sum_abs _ _
    _ ≤ ∑ y, |uniformMass B.carrier (y - x) - uniformMass B.carrier y| * (A.card : ℝ)⁻¹ :=
      sum_le_sum fun y _ => by
        rw [abs_mul, abs_of_nonneg (uniformMass_nonneg _ _)]
        exact mul_le_mul_of_nonneg_left (by unfold uniformMass; split_ifs <;> first | rfl | positivity) (abs_nonneg _)
    _ ≤ _ := by rw [← sum_mul]; exact mul_le_mul_of_nonneg_right (BohrSet.regular_translate_variation hB hτ hx) (by positivity)

theorem BohrSet.centering_error {G : Type*} [Fintype G] [DecidableEq G] [AddCommGroup G]
    (B : BohrSet G) (hB : B.Regular) {A D : Finset G} (ha : A.Nonempty) (hd : D.Nonempty)
    (hA : A ⊆ B.carrier) (hD : D ⊆ B.carrier)
    {τ : ℝ≥0} (hτ : τ ≤ 1 / (100 * (max B.rank 1 : ℕ) : ℝ≥0)) {x : G} (hx : x ∈ (B.dilate τ).carrier) :
    |massConv (uniformMass A) (uniformMass D) x - (B.carrier.card : ℝ)⁻¹ -
      massConv (uniformMass A - uniformMass B.carrier) (uniformMass D - uniformMass B.carrier) x| ≤
      (200 * ((max B.rank 1 : ℕ) : ℝ) * τ) * ((A.card : ℝ)⁻¹ + (D.card : ℝ)⁻¹ + (B.carrier.card : ℝ)⁻¹) := by
  let μ := uniformMass B.carrier; let c := (B.carrier.card : ℝ)⁻¹
  have h1 := B.uniformMass_conv_error hB A ha hA hτ hx; rw [massConv_comm] at h1
  have h2 := B.uniformMass_conv_error hB D hd hD hτ hx
  have h3 := B.uniformMass_conv_error hB B.carrier B.carrier_nonempty subset_rfl hτ hx
  have heq : massConv (uniformMass A) (uniformMass D) x - c - massConv (uniformMass A - μ) (uniformMass D - μ) x =
      (massConv (uniformMass A) μ x - c) + (massConv μ (uniformMass D) x - c) - (massConv μ μ x - c) := by
    simp only [massConv, Pi.sub_apply, sub_mul, mul_sub, sum_sub_distrib]; ring
  rw [heq]
  have htri : |(massConv (uniformMass A) μ x - c) + (massConv μ (uniformMass D) x - c) - (massConv μ μ x - c)| ≤
      |massConv (uniformMass A) μ x - c| + |massConv μ (uniformMass D) x - c| + |massConv μ μ x - c| :=
    (abs_sub _ _).trans (add_le_add_left (abs_add_le _ _) _)
  linarith only [h1, h2, h3, htri]

noncomputable def gridCount {I J X Y : Type*} [Fintype I] [Fintype J] [Fintype X] [Fintype Y]
    [DecidableEq I] [DecidableEq J] (A : X → Y → Prop) (E : Finset (I × J)) : ℝ := by
  classical exact 𝔼 x : I → X, 𝔼 y : J → Y, if ∀ e ∈ E, A (x e.1) (y e.2) then 1 else 0

noncomputable def rectAverage {X Y : Type*} (A : X → Y → Prop) (S : Finset X) (T : Finset Y) : ℝ := by
  classical exact 𝔼 a ∈ S, 𝔼 b ∈ T, if A a b then 1 else 0

noncomputable def rowGram {X Y : Type*} [Fintype Y] (J : X → Y → ℝ) (x z : X) : ℝ :=
  (∑ y, J x y * J z y) / Fintype.card Y

noncomputable def twoRowGridMoment {X Y : Type*} [Fintype X] [Fintype Y] (J : X → Y → ℝ) (p : ℕ) : ℝ :=
  ∑ u : X × X, ((Fintype.card X : ℝ) ^ 2)⁻¹ * rowGram J u.1 u.2 ^ p

theorem centered_grid_boost {X Y : Type*} [Fintype X] [Fintype Y] [Nonempty Y] (J : X → Y → ℝ) (hJ : ∀ x, ∑ y, J x y = 0)
    {p : ℕ} (hp : 0 < p) (he : Even p) {η : ℝ} (hη : 0 < η) (hη₁ : η ≤ 1) (hlarge : η ^ (2 * p) ≤ twoRowGridMoment J p) :
    ∃ q : ℕ, 0 < q ∧ Even q ∧ (q : ℝ) ≤ 3 * p / η ^ 2 ∧ (1 + η ^ 2 / 20) ^ (2 * q) ≤ twoRowGridMoment (fun x y => J x y + 1) q := by
  classical
  have hgram (u v : X) : rowGram (fun x y => J x y + 1) u v = rowGram J u v + 1 := by
    simp only [rowGram, add_mul, mul_add, one_mul, mul_one, sum_add_distrib, hJ, sum_const, card_univ, nsmul_eq_mul, zero_add, add_zero]
    field_simp [Nat.cast_ne_zero.mpr (Fintype.card_ne_zero (α := Y))]
  have hnn (j : ℕ) : 0 ≤ twoRowGridMoment J j := by
    have h := tensor_identity j (fun _ : X => (1 : ℝ)) (fun _ : X => (1 : ℝ)) J J; simp only [one_mul] at h
    have hs : 0 ≤ ∑ x, ∑ z, (∑ y, J x y * J z y) ^ j := h ▸ sum_nonneg fun _ _ => mul_self_nonneg _
    unfold twoRowGridMoment rowGram; rw [Fintype.sum_prod_type]
    simp_rw [div_pow, div_eq_mul_inv, ← mul_assoc, ← sum_mul, ← mul_sum]; positivity
  have hle : η ^ 2 ≤ 1 := pow_le_one₀ hη.le hη₁
  obtain ⟨q, hq, hev, hq', h⟩ := unbalance_even_moment (fun _ : X × X => ((Fintype.card X : ℝ) ^ 2)⁻¹)
    (fun z : X × X => rowGram J z.1 z.2) (by positivity) hle hp he hnn
    (by simpa only [twoRowGridMoment, he.pow_abs, pow_mul] using hlarge)
  refine ⟨q, hq, hev, hq', ?_⟩
  rw [twoRowGridMoment]; simp_rw [hgram]
  refine le_trans ?_ h
  rw [pow_mul]
  exact pow_le_pow_left₀ (by positivity) (by nlinarith [mul_nonneg (sq_nonneg η) (sub_nonneg.mpr hle)]) _

structure LocalConfigurationSet (G : Type*) [AddCommGroup G] [Fintype G] where
  ambient : BohrSet G
  radius : ℝ≥0
  radius_pos : 0 < radius
  radius_le_one : radius ≤ 1
  flat : ∀ γ ∈ ambient.frequencies, ambient.width γ = radius
  regular : ambient.Regular
  frequency_nonempty : ambient.frequencies.Nonempty
  points : Finset G
  inside : points ⊆ ambient.carrier
  nonempty : points.Nonempty

namespace LocalConfigurationSet
noncomputable def density {G : Type*} [AddCommGroup G] [Fintype G] (s : LocalConfigurationSet G) : ℝ :=
  (s.points.card : ℝ) / s.ambient.carrier.card
theorem density_pos {G : Type*} [AddCommGroup G] [Fintype G] (s : LocalConfigurationSet G) : 0 < s.density :=
  div_pos (Nat.cast_pos.mpr s.nonempty.card_pos) (Nat.cast_pos.mpr s.ambient.carrier_nonempty.card_pos)
theorem density_le_one {G : Type*} [AddCommGroup G] [Fintype G] (s : LocalConfigurationSet G) : s.density ≤ 1 :=
  (div_le_one (Nat.cast_pos.mpr s.ambient.carrier_nonempty.card_pos)).mpr (by exact_mod_cast card_le_card s.inside)
end LocalConfigurationSet

def LocalIncrementEstimate : Prop :=
  ∃ C : ℝ, 1 ≤ C ∧ ∀ k : ℕ, 2 ≤ k → ∀ (P : ℕ) [NeZero P], P.Prime → 2 < P →
    ∃ perm : Equiv.Perm (AddCharacter (ZMod P)), ∀ s : LocalConfigurationSet (ZMod P),
      ∀ L : ℝ, 1 ≤ L → Real.log s.density⁻¹ ≤ L →
      Real.exp (-(C * ((k : ℝ) ^ 2 * Real.log k) * s.ambient.rank * (1 + Real.log s.ambient.rank + L) +
        2 * k * s.ambient.rank * (-Real.log s.radius))) ≤ (configurationTuples k s.points).card / (P : ℝ) ^ k ∨
      ∃ y : LocalConfigurationSet (ZMod P), (∃ a, ∀ z ∈ y.points, z + a ∈ s.points) ∧
        (1 + (C * (k : ℝ) ^ 5)⁻¹) * s.density ≤ y.density ∧
        -Real.log y.radius ≤ -Real.log s.radius + C * (k * (1 + Real.log s.ambient.rank + L) + (k : ℝ) ^ 6 * L ^ 2) ∧
        ∃ D : Finset (AddCharacter (ZMod P)), (D.card : ℝ) ≤ C * (k : ℝ) ^ 46 * L ^ 11 ∧
          ∀ f ∈ y.ambient.frequencies, f ∈ D ∨ ∃ z ∈ s.ambient.frequencies, ∃ j : ℤ, -1 ≤ j ∧ j ≤ 1 ∧ f = (perm ^ j) z

theorem cyclicDensity_of_local_increment (H : LocalIncrementEstimate) : CyclicDensityEstimate := by
  classical
  obtain ⟨C, hC, H⟩ := H
  refine ⟨3000 * (2 * C) ^ 8 * 2 ^ 16 + 65536, by positivity, ?_⟩
  intro k hk P hp hp₂ T hT hfree
  let : NeZero P := ⟨hp.ne_zero⟩
  obtain ⟨perm, H⟩ := H k hk P hp hp₂
  have hP : 0 < (P : ℝ) := Nat.cast_pos.mpr hp.pos
  have hTpos : 0 < (T.card : ℝ) := Nat.cast_pos.mpr hT.card_pos
  have hcard : T.card ≤ P := by simpa only [ZMod.card] using T.card_le_univ
  have hK : (1 : ℝ) ≤ k := by exact_mod_cast (show 1 ≤ k by omega)
  let L0 := Real.log (2 * P / (T.card : ℝ)); let L := 2 * L0
  have hL0 : (1 / 2 : ℝ) ≤ L0 :=
    (by linarith [Real.log_two_gt_d9] : (1 / 2 : ℝ) ≤ Real.log 2).trans
      (Real.log_le_log (by norm_num) ((le_div_iff₀ hTpos).mpr (mul_le_mul_of_nonneg_left (by exact_mod_cast hcard) (by norm_num))))
  have hL : 1 ≤ L := by dsimp [L]; linarith
  let B0 : BohrSet (ZMod P) := ⟨{0}, fun _ => 1⟩
  have hB0d (r : ℝ≥0) : (B0.dilate r).carrier = univ := by ext x; simp [BohrSet.mem_carrier, B0]
  have hB0c : B0.carrier = univ := by simpa using hB0d 1
  let s₀ : LocalConfigurationSet (ZMod P) := ⟨B0, 1, by norm_num, le_rfl, by simp [B0],
    fun r _ => by rw [hB0d, hB0d, hB0c]; constructor <;> nlinarith only [show 0 ≤ 100 * ((max B0.rank 1 : ℕ) : ℝ) * r * ((univ : Finset (ZMod P)).card : ℝ) by positivity],
    singleton_nonempty _, T, by rw [hB0c]; exact subset_univ _, hT⟩
  have hs0d : s₀.density = (T.card : ℝ) / P := by simp [s₀, LocalConfigurationSet.density, hB0c, ZMod.card]
  have hlog0 : Real.log s₀.density⁻¹ ≤ L := by
    rw [hs0d, inv_div]; dsimp [L, L0]
    have h1 : (P : ℝ) / T.card ≤ 2 * P / T.card := by gcongr; linarith
    linarith [Real.log_le_log (div_pos hP hTpos) h1, hL0]
  let State := {s : LocalConfigurationSet (ZMod P) // s₀.density ≤ s.density}
  let g := (C * (k : ℝ) ^ 5)⁻¹
  have hcK : 1 ≤ C * (k : ℝ) ^ 5 := one_le_mul_of_one_le_of_one_le hC (one_le_pow₀ hK)
  have hg : 0 < g := inv_pos.mpr (zero_lt_one.trans_le hcK)
  have hg₁ : g ≤ 1 := inv_le_one_of_one_le₀ hcK
  let good (s : State) := Real.exp (-(C * ((k : ℝ) ^ 2 * Real.log k) * s.1.ambient.rank *
    (1 + Real.log s.1.ambient.rank + L) + 2 * k * s.1.ambient.rank * (-Real.log s.1.radius))) ≤
    (configurationTuples k s.1.points).card / (P : ℝ) ^ k
  have hstep (s : State) (hs : ¬good s) : ∃ y : State,
      ((configurationTuples k y.1.points).card : ℝ) / (P : ℝ) ^ k ≤ (configurationTuples k s.1.points).card / (P : ℝ) ^ k ∧
      (1 + g) * s.1.density ≤ y.1.density ∧
      -Real.log y.1.radius ≤ -Real.log s.1.radius + C * (k * (1 + Real.log s.1.ambient.rank + L) + (k : ℝ) ^ 6 * L ^ 2) ∧
      ∃ D : Finset (AddCharacter (ZMod P)), (D.card : ℝ) ≤ C * (k : ℝ) ^ 46 * L ^ 11 ∧
        ∀ f ∈ y.1.ambient.frequencies, f ∈ D ∨ ∃ z ∈ s.1.ambient.frequencies, ∃ j : ℤ, -1 ≤ j ∧ j ≤ 1 ∧ f = (perm ^ j) z := by
    have hlog' : Real.log s.1.density⁻¹ ≤ L := (Real.log_le_log (inv_pos.mpr s.1.density_pos) (inv_anti₀ s₀.density_pos s.2)).trans hlog0
    obtain ⟨y, ⟨a, ha⟩, hinc, hw, D, hD, hsh⟩ := (H s.1 L hL hlog').resolve_left hs
    exact ⟨⟨y, s.2.trans (le_trans (by nlinarith [mul_nonneg hg.le s.1.density_pos.le]) hinc)⟩,
      div_le_div_of_nonneg_right (by exact_mod_cast configurationTuples_translate_le k a ha) (by positivity), hinc, hw, D, hD, hsh⟩
  let next (x : State) := if h : ¬good x then (hstep x h).choose else x
  let path (n : ℕ) := next^[n] ⟨s₀, le_rfl⟩
  have pstep (n : ℕ) (hn : ¬good (path n)) :
      ((configurationTuples k (path (n + 1)).1.points).card : ℝ) / (P : ℝ) ^ k ≤ (configurationTuples k (path n).1.points).card / (P : ℝ) ^ k ∧
      (1 + g) * (path n).1.density ≤ (path (n + 1)).1.density ∧
      -Real.log (path (n + 1)).1.radius ≤ -Real.log (path n).1.radius + C * (k * (1 + Real.log (path n).1.ambient.rank + L) + (k : ℝ) ^ 6 * L ^ 2) ∧
      ∃ D : Finset (AddCharacter (ZMod P)), (D.card : ℝ) ≤ C * (k : ℝ) ^ 46 * L ^ 11 ∧
        ∀ f ∈ (path (n + 1)).1.ambient.frequencies, f ∈ D ∨ ∃ z ∈ (path n).1.ambient.frequencies, ∃ j : ℤ, -1 ≤ j ∧ j ≤ 1 ∧ f = (perm ^ j) z := by
    have : path (n + 1) = next (path n) := Function.iterate_succ_apply' _ _ _
    rw [this]; simpa [next, hn] using (hstep (path n) hn).choose_spec
  have htime_bound (n : ℕ) (h : ∀ j < n, ¬good (path j)) : (n : ℝ) * g ≤ 2 * Real.log s₀.density⁻¹ := by
    have hgr : (1 + g) ^ n * s₀.density ≤ (path n).1.density := by
      induction n with
      | zero => simp [path]
      | succ n ih =>
        calc _ = (1 + g) * ((1 + g) ^ n * s₀.density) := by rw [pow_succ]; ring
          _ ≤ (1 + g) * (path n).1.density := mul_le_mul_of_nonneg_left (ih fun j hj => h j (by omega)) (by linarith)
          _ ≤ _ := (pstep n (h n (by omega))).2.1
    have v := Real.log_le_log (mul_pos (pow_pos (by linarith : 0 < 1 + g) n) s₀.density_pos) (hgr.trans (path n).1.density_le_one)
    rw [Real.log_mul (pow_pos (by linarith) n).ne' s₀.density_pos.ne', Real.log_pow, Real.log_one] at v
    have hl : g / 2 ≤ Real.log (1 + g) :=
      ((le_div_iff₀ (by linarith : 0 < g + 2)).mpr (by nlinarith [mul_nonneg hg.le (sub_nonneg.mpr hg₁)])).trans
        (Real.le_log_one_add_of_nonneg hg.le)
    rw [Real.log_inv]; linarith [mul_le_mul_of_nonneg_left hl (Nat.cast_nonneg (α := ℝ) n)]
  have hex : ∃ n, good (path n) := by
    by_contra! hall; obtain ⟨n, hn⟩ := exists_nat_gt (2 * Real.log s₀.density⁻¹ / g)
    exact (not_lt_of_ge (htime_bound n fun j _ => hall j)) ((div_lt_iff₀ hg).mp hn)
  let t := Nat.find hex
  have hbef (j : ℕ) (hj : j < t) : ¬good (path j) := Nat.find_min hex hj
  have ht : (t : ℝ) ≤ (2 * C) * (k : ℝ) ^ 5 * L := by
    have h1 := htime_bound t hbef; dsimp [g] at h1; rw [← div_eq_mul_inv] at h1
    have h2 := (div_le_iff₀ (zero_lt_one.trans_le hcK)).mp h1
    nlinarith [mul_le_mul_of_nonneg_right hlog0 (zero_le_one.trans hcK)]
  let d (s : ℕ) : ℝ := ((path s).1.ambient.rank : ℝ)
  let w (s : ℕ) : ℝ := -Real.log ((path s).1.radius : ℝ)
  have hd1 (s : ℕ) : 1 ≤ d s := by dsimp [d, BohrSet.rank]; exact_mod_cast (path s).1.frequency_nonempty.card_pos
  let C2 := 2 * C; have hC2 : 1 ≤ C2 := by dsimp [C2]; linarith only [hC]
  have hnum : 1 ≤ C * (k : ℝ) ^ 46 * L ^ 11 := one_le_mul_of_one_le_of_one_le (one_le_mul_of_one_le_of_one_le hC (one_le_pow₀ hK)) (one_le_pow₀ hL)
  let M := ⌊C * (k : ℝ) ^ 46 * L ^ 11⌋₊
  let Δ : ℕ → Finset (AddCharacter (ZMod P)) | 0 => {0} | n + 1 => if h : n < t then (pstep n (hbef n h)).2.2.2.choose else ∅
  have hd_ub (s : ℕ) (hs : s ≤ t) : d s ≤ 6 * C2 ^ 3 * (k : ℝ) ^ 56 * L ^ 13 := by
    let Γ (n : ℕ) := (path (min n t)).1.ambient.frequencies
    have hfr := frequency_rank_bound (fun j f => (perm ^ j) f) (by simp) (fun a b z => by simp [zpow_add]) Γ Δ
      (by simp [Γ, path, s₀, B0, Δ]) (fun n f hf => by
        by_cases hn : n < t
        · have hsp := (pstep n (hbef n hn)).2.2.2.choose_spec
          simpa [Γ, Δ, hn, min_eq_left hn.le, min_eq_left (show n + 1 ≤ t by omega)] using hsp.2 f (by simpa [Γ, min_eq_left (show n + 1 ≤ t by omega)] using hf)
        · have heq : Γ (n + 1) = Γ n := by simp [Γ, min_eq_right (by omega : t ≤ n + 1), min_eq_right (by omega : t ≤ n)]
          exact Or.inr ⟨f, heq ▸ hf, 0, by decide, by decide, by simp⟩) s M (fun j hj => by
        apply Nat.le_floor; cases j with
        | zero => simpa [Δ] using hnum
        | succ m => exact (by simpa [Δ, show m < t by omega] using (pstep m (hbef m (by omega))).2.2.2.choose_spec.1))
    have hds : d s ≤ (2 * s + 1 : ℝ) * (s + 1) * (C2 * (k : ℝ) ^ 46 * L ^ 11) := by
      have h1 : d s ≤ (2 * s + 1 : ℝ) * (s + 1) * M := by
        have hnat : (path s).1.ambient.rank ≤ (2 * s + 1) * (s + 1) * M := by simpa [Γ, BohrSet.rank, min_eq_left hs] using hfr
        dsimp [d]; exact_mod_cast hnat
      exact h1.trans (by gcongr; exact (Nat.floor_le (by positivity)).trans (by dsimp [C2]; gcongr; linarith only [hC]))
    have hM1 : 1 ≤ C2 * (k : ℝ) ^ 5 * L := one_le_mul_of_one_le_of_one_le (one_le_mul_of_one_le_of_one_le hC2 (one_le_pow₀ hK)) hL
    have hs' : (s : ℝ) ≤ C2 * (k : ℝ) ^ 5 * L := (Nat.cast_le.mpr hs).trans ht
    calc d s ≤ (2 * s + 1 : ℝ) * (s + 1) * (C2 * (k : ℝ) ^ 46 * L ^ 11) := hds
      _ ≤ (3 * (C2 * (k : ℝ) ^ 5 * L)) * (2 * (C2 * (k : ℝ) ^ 5 * L)) * (C2 * (k : ℝ) ^ 46 * L ^ 11) := by gcongr <;> linarith only [hM1, hs']
      _ = _ := by ring
  have hlogd (s : ℕ) (hs : s ≤ t) : 1 + Real.log (d s) + L ≤ 80 * C2 * k * L := by
    have H' := Real.log_le_log (lt_of_lt_of_le zero_lt_one (hd1 s)) (hd_ub s hs)
    rw [Real.log_mul (by positivity) (by positivity), Real.log_mul (by positivity) (by positivity),
      Real.log_mul (by norm_num) (by positivity), Real.log_pow, Real.log_pow, Real.log_pow] at H'
    have hCLc : C2 ≤ C2 * k * L := by calc C2 = C2 * 1 * 1 := by ring
      _ ≤ _ := by gcongr
    have hCLk : (k : ℝ) ≤ C2 * k * L := by calc (k : ℝ) = 1 * k * 1 := by ring
      _ ≤ _ := by gcongr
    have hCLl : L ≤ C2 * k * L := by calc L = 1 * 1 * L := by ring
      _ ≤ _ := by gcongr
    have hCL1 : 1 ≤ C2 * k * L := one_le_mul_of_one_le_of_one_le (one_le_mul_of_one_le_of_one_le hC2 hK) hL
    push_cast at H'
    linarith only [H', hCLc, hCLk, hCLl, hCL1, Real.log_le_sub_one_of_pos (by linarith only [hC2] : 0 < C2),
      Real.log_le_sub_one_of_pos (by linarith only [hK] : 0 < (k : ℝ)),
      Real.log_le_sub_one_of_pos (by linarith only [hL] : 0 < L), Real.log_le_sub_one_of_pos (by norm_num : (0 : ℝ) < 6)]
  have hw_ub : w t ≤ 81 * C2 ^ 3 * (k : ℝ) ^ 11 * L ^ 3 := by
    have htel : ∀ s ≤ t, w s ≤ (s : ℝ) * (81 * C2 ^ 2 * (k : ℝ) ^ 6 * L ^ 2) := by
      intro s; induction s with
      | zero => intro _; simp [w, path, s₀]
      | succ s ih =>
        intro hs
        have hstepw := (pstep s (hbef s hs)).2.2.1
        have hK26 : (k : ℝ) ^ 2 ≤ (k : ℝ) ^ 6 := pow_le_pow_right₀ hK (by decide)
        have hL12 : L ≤ L ^ 2 := by simpa using pow_le_pow_right₀ hL (show 1 ≤ 2 by decide)
        have hloc : w (s + 1) ≤ w s + 81 * C2 ^ 2 * (k : ℝ) ^ 6 * L ^ 2 :=
          hstepw.trans (add_le_add_right (calc
            C * (k * (1 + Real.log (d s) + L) + (k : ℝ) ^ 6 * L ^ 2)
              ≤ C2 * (k * (80 * C2 * k * L) + (k : ℝ) ^ 6 * L ^ 2) := by
                have := Real.log_nonneg (hd1 s); dsimp [C2]; gcongr; linarith only [hC]; exact hlogd s (by omega)
            _ = C2 * (80 * C2 * (k : ℝ) ^ 2 * L + 1 * (k : ℝ) ^ 6 * L ^ 2) := by ring
            _ ≤ C2 * (80 * C2 * (k : ℝ) ^ 6 * L ^ 2 + C2 * (k : ℝ) ^ 6 * L ^ 2) := by gcongr
            _ = _ := by ring) _)
        rw [Nat.cast_succ, add_mul, one_mul]; exact hloc.trans (add_le_add_left (ih (by omega)) _)
    calc w t ≤ (t : ℝ) * (81 * C2 ^ 2 * (k : ℝ) ^ 6 * L ^ 2) := htel t le_rfl
      _ ≤ (C2 * (k : ℝ) ^ 5 * L) * (81 * C2 ^ 2 * (k : ℝ) ^ 6 * L ^ 2) := by gcongr
      _ = _ := by ring
  have hbudget : C * ((k : ℝ) ^ 2 * Real.log k) * d t * (1 + Real.log (d t) + L) + 2 * k * d t * w t ≤
      3000 * C2 ^ 8 * (k : ℝ) ^ 68 * L ^ 16 := by
    have hlognn := Real.log_nonneg (hd1 t); have hklog := Real.log_nonneg hK
    have hcost : C * ((k : ℝ) ^ 2 * Real.log k) * d t * (1 + Real.log (d t) + L) ≤ 480 * C2 ^ 5 * (k : ℝ) ^ 60 * L ^ 14 :=
      calc _ ≤ C2 * ((k : ℝ) ^ 2 * k) * (6 * C2 ^ 3 * (k : ℝ) ^ 56 * L ^ 13) * (80 * C2 * k * L) := by
            gcongr; dsimp [C2]; linarith only [hC]
            exact (Real.log_le_sub_one_of_pos (by linarith only [hK] : 0 < (k : ℝ))).trans (by linarith only [hK])
            exact hd_ub t le_rfl; exact hlogd t le_rfl
        _ = _ := by ring
    have hterm : 2 * k * d t * w t ≤ 972 * C2 ^ 6 * (k : ℝ) ^ 68 * L ^ 16 :=
      calc 2 * k * d t * w t ≤ 2 * k * d t * (81 * C2 ^ 3 * (k : ℝ) ^ 11 * L ^ 3) :=
            mul_le_mul_of_nonneg_left hw_ub (by have := hd1 t; positivity)
        _ ≤ 2 * k * (6 * C2 ^ 3 * (k : ℝ) ^ 56 * L ^ 13) * (81 * C2 ^ 3 * (k : ℝ) ^ 11 * L ^ 3) := by gcongr; exact hd_ub t le_rfl
        _ = _ := by ring
    have h1 : 480 * C2 ^ 5 * (k : ℝ) ^ 60 * L ^ 14 ≤ 480 * C2 ^ 8 * (k : ℝ) ^ 68 * L ^ 16 := by gcongr <;> norm_num
    have h2 : 972 * C2 ^ 6 * (k : ℝ) ^ 68 * L ^ 16 ≤ 972 * C2 ^ 8 * (k : ℝ) ^ 68 * L ^ 16 := by gcongr; norm_num
    linarith only [hcost.trans h1, hterm.trans h2, show 0 ≤ C2 ^ 8 * (k : ℝ) ^ 68 * L ^ 16 by positivity]
  have hmono : ∀ s ≤ t, ((configurationTuples k (path s).1.points).card : ℝ) / (P : ℝ) ^ k ≤
      (configurationTuples k T).card / (P : ℝ) ^ k := by
    intro s; induction s with
    | zero => intro _; simp [path, s₀]
    | succ n ih => intro hn; exact (pstep n (hbef n hn)).1.trans (ih (by omega))
  have hcnt : Real.exp (-(3000 * C2 ^ 8 * 2 ^ 16 * (k : ℝ) ^ 68 * L0 ^ 16)) * (P : ℝ) ^ k ≤ (configurationTuples k T).card := by
    have h := (Real.exp_le_exp.mpr (neg_le_neg hbudget)).trans ((Nat.find_spec hex).trans (hmono t le_rfl))
    have h' := (le_div_iff₀ (pow_pos hP k)).mp h
    rwa [show 3000 * C2 ^ 8 * (k : ℝ) ^ 68 * L ^ 16 = 3000 * C2 ^ 8 * 2 ^ 16 * (k : ℝ) ^ 68 * L0 ^ 16 by dsimp [L]; ring] at h'
  have hcoll := configuration_count_le k T hfree (configurationTuples k T) (fun _ hx => (mem_configurationTuples hx).1) (fun _ hx => (mem_configurationTuples hx).2)
  rw [ZMod.card] at hcoll
  have hcolR : ((configurationTuples k T).card : ℝ) ≤ (k : ℝ) * k * (P : ℝ) ^ (k - 1) := by
    exact_mod_cast hcoll.trans (Nat.mul_le_mul_right _ (Nat.mul_le_mul_left k (Nat.sub_le _ _)))
  have hbound := hcnt.trans hcolR
  rw [show (P : ℝ) ^ k = P * (P : ℝ) ^ (k - 1) by conv_lhs => rw [show k = (k - 1) + 1 by omega, pow_succ, mul_comm], ← mul_assoc] at hbound
  have hred := le_of_mul_le_mul_right hbound (pow_pos hP _)
  let Mexp := 3000 * C2 ^ 8 * 2 ^ 16 * (k : ℝ) ^ 68 * L0 ^ 16
  have hPbound : (P : ℝ) ≤ Real.exp Mexp * ((k : ℝ) * k) := by
    rw [Real.exp_neg, ← div_eq_inv_mul, div_le_iff₀ (Real.exp_pos _)] at hred; linarith only [hred]
  have hl16 : (1 / 65536 : ℝ) ≤ L0 ^ 16 := by have h := pow_le_pow_left₀ (by norm_num : (0 : ℝ) ≤ 1 / 2) hL0 16; norm_num at h; exact h
  have hpoly : (k : ℝ) * k ≤ Real.exp (65536 * (k : ℝ) ^ 68 * L0 ^ 16) := by
    have hk2 : (k : ℝ) * k ≤ (k : ℝ) ^ 68 := by rw [← sq]; exact pow_le_pow_right₀ hK (by decide)
    have hfac : (k : ℝ) ^ 68 ≤ 65536 * (k : ℝ) ^ 68 * L0 ^ 16 := by
      linarith only [mul_le_mul_of_nonneg_left hl16 (pow_nonneg (by positivity : (0 : ℝ) ≤ k) 68)]
    linarith only [hk2, hfac, Real.add_one_le_exp (65536 * (k : ℝ) ^ 68 * L0 ^ 16)]
  calc (P : ℝ) ≤ Real.exp Mexp * ((k : ℝ) * k) := hPbound
    _ ≤ Real.exp Mexp * Real.exp (65536 * (k : ℝ) ^ 68 * L0 ^ 16) := by gcongr
    _ = _ := by rw [← Real.exp_add]; congr 1; dsimp [Mexp, C2, L0]; ring

noncomputable def smoothedPairing {G : Type*} [AddCommGroup G] [Fintype G] (w g f : G → ℝ) (b : G) : ℝ :=
  ∑ z, w z * ∑ y, g y * f (y + z - b)

theorem density_gain_of_smoothed_pairing {G : Type*} [AddCommGroup G] [Fintype G] [DecidableEq G]
    (w g f : G → ℝ) (B S : Finset G) (hB : B.Nonempty) (hw : ∀ z, 0 ≤ w z) (hg : ∀ y, 0 ≤ g y) (hf : ∀ x, 0 ≤ f x)
    (hwm : ∑ z, w z = 1) (hgm : ∑ y, g y = 1) {ε m : ℝ} (hε : 0 < ε) (hε₁ : ε ≤ 1) (hm : 0 ≤ m)
    (hS : 1 - ε / 8 ≤ ∑ z ∈ S, w z) (hspike : ∀ z ∈ S, (1 + 3 * ε / 4) * m ≤ ∑ y, g y * f (y + z))
    (htrans : ∀ b ∈ B, |smoothedPairing w g f b - smoothedPairing w g f 0| ≤ ε * m / 32) :
    ∃ x, (1 + ε / 2) * m ≤ massConv f (uniformMass B) x := by
  classical
  have hinit : (1 + 17 * ε / 32) * m ≤ smoothedPairing w g f 0 :=
    calc _ ≤ (1 - ε / 8) * ((1 + 3 * ε / 4) * m) := by
          rw [← mul_assoc]; exact mul_le_mul_of_nonneg_right (by nlinarith [mul_nonneg hε.le (sub_nonneg.mpr hε₁)]) hm
      _ ≤ (∑ z ∈ S, w z) * ((1 + 3 * ε / 4) * m) := by gcongr
      _ ≤ ∑ z ∈ S, w z * ∑ y, g y * f (y + z) := by rw [sum_mul]; exact sum_le_sum fun z hz => mul_le_mul_of_nonneg_left (hspike z hz) (hw z)
      _ ≤ smoothedPairing w g f 0 := by
        simp only [smoothedPairing, sub_zero]
        exact sum_le_univ_sum_of_nonneg fun z => mul_nonneg (hw z) (sum_nonneg fun y _ => mul_nonneg (hg y) (hf _))
  have hmean : (1 + ε / 2) * m ≤ ∑ b, uniformMass B b * smoothedPairing w g f b := by
    calc _ = (∑ b, uniformMass B b) * ((1 + ε / 2) * m) := by rw [sum_uniformMass hB, one_mul]
      _ ≤ _ := by
        rw [sum_mul]; refine sum_le_sum fun b _ => ?_
        by_cases hb : b ∈ B
        · exact mul_le_mul_of_nonneg_left (by linarith [(abs_le.mp (htrans b hb)).1]) (uniformMass_nonneg _ _)
        · simp [uniformMass, hb]
  obtain ⟨x, _, hx⟩ := exists_max_image univ (massConv f (uniformMass B)) univ_nonempty
  refine ⟨x, hmean.trans ?_⟩
  calc _ = ∑ z, w z * ∑ y, g y * massConv f (uniformMass B) (y + z) := by
        simp only [smoothedPairing, massConv, mul_sum]; rw [sum_comm]
        refine sum_congr rfl fun _ _ => ?_; rw [sum_comm]
        exact sum_congr rfl fun _ _ => sum_congr rfl fun _ _ => by ring
    _ ≤ ∑ z, w z * ∑ y, g y * massConv f (uniformMass B) x :=
      sum_le_sum fun z _ => mul_le_mul_of_nonneg_left (sum_le_sum fun y _ => mul_le_mul_of_nonneg_left (hx _ (mem_univ _)) (hg y)) (hw z)
    _ = _ := by simp only [← sum_mul, hgm, hwm, one_mul]

private lemma grid_refresh {I Z : Type*} [Fintype I] [DecidableEq I] [Fintype Z] [Nonempty Z] (i : I) (f : (I → Z) → ℝ) :
    (𝔼 x, f x) = 𝔼 x, 𝔼 z, f (Function.update x i z) := by
  let swap : (I → Z) × Z → (I → Z) × Z := fun u => (Function.update u.1 i u.2, u.1 i)
  have hinv : Function.Involutive swap := fun ⟨x, z⟩ => by simp [swap]
  have hpair (g : (I → Z) × Z → ℝ) : (𝔼 u, g u) = 𝔼 x, 𝔼 z, g (x, z) := by simpa using expect_product univ univ g
  calc _ = 𝔼 x : I → Z, 𝔼 _z : Z, f x := by simp [expect_const]
    _ = 𝔼 u : (I → Z) × Z, f u.1 := (hpair fun u => f u.1).symm
    _ = 𝔼 u : (I → Z) × Z, f (Function.update u.1 i u.2) := Fintype.expect_equiv hinv.toPerm _ _ fun ⟨x, z⟩ => by simp [swap]
    _ = _ := hpair _

theorem graph_alternatives_of_edge_moments {X Y : Type*} [Fintype X] [Fintype Y] [Nonempty X] [Nonempty Y]
    (A : X → Y → Prop) [∀ x y, Decidable (A x y)] {a δ M : ℝ} (ha : 0 < a) (ha₁ : a ≤ 1) (hδ : 0 < δ) (hδ₁ : δ ≤ 1)
    (row : X → ℝ) (hrow : ∀ x, row x = 𝔼 y, if A x y then 1 else 0)
    (hm : (∃ r p : ℕ, 0 < r ∧ 0 < p ∧ ((r * p : ℕ) : ℝ) ≤ M ∧ ((1 + δ) * a) ^ (r * p) ≤ gridCount A (univ : Finset (Fin r × Fin p))) ∨
      (∃ p : ℕ, 0 < p ∧ (p : ℝ) ≤ M ∧ (δ * a) ^ p * Fintype.card X ≤ ∑ x, |row x - a| ^ p)) :
    (∃ (S : Finset X) (T : Finset Y), Real.exp (-(4 / δ + M * Real.log a⁻¹)) ≤ (S.dens : ℝ) ∧
      Real.exp (-(4 / δ + M * Real.log a⁻¹)) ≤ (T.dens : ℝ) ∧ (1 + δ / 4) * a ≤ rectAverage A S T) ∨
    (∃ S : Finset X, Real.exp (-(Real.log 4 + M * Real.log δ⁻¹)) * Fintype.card X ≤ S.card ∧ ∀ x ∈ S, row x ≤ (1 - δ / 4) * a) ∨
    (∃ S : Finset X, Real.exp (-(Real.log 4 + M * Real.log (δ * a)⁻¹)) * Fintype.card X ≤ S.card ∧ ∀ x ∈ S, (1 + δ / 4) * a ≤ row x) := by
  classical
  have hexp_pow {u : ℝ} (hu : 0 < u) (hu₁ : u ≤ 1) {p : ℕ} (hp : (p : ℝ) ≤ M) : Real.exp (-M * Real.log u⁻¹) ≤ u ^ p := by
    rw [Real.log_inv, neg_mul_neg, ← Real.exp_log (pow_pos hu p), Real.log_pow]
    exact Real.exp_le_exp.mpr (mul_le_mul_of_nonpos_right hp (Real.log_nonpos hu.le hu₁))
  rcases hm with ⟨r, p, hr, hp, hM, hgrid⟩ | ⟨p, hp, hM, hdeg⟩
  · let E : Finset (Fin r × Fin p) := univ
    have hEcard : E.card = r * p := by simp [E]
    let rmass (B : X → Y → Prop) (S : Finset X) (T : Finset Y) : ℝ := 𝔼 u, 𝔼 v, if u ∈ S ∧ v ∈ T ∧ B u v then 1 else 0
    have hrfac (B : X → Y → Prop) (S : Finset X) (T : Finset Y) : rmass B S T = (S.dens : ℝ) * (T.dens : ℝ) * rectAverage B S T := by
      have pt (u : X) (v : Y) : (if u ∈ S ∧ v ∈ T ∧ B u v then (1 : ℝ) else 0) = if u ∈ S then (if v ∈ T then (if B u v then 1 else 0) else 0) else 0 := by split_ifs <;> tauto
      simp only [rmass, pt]
      have row' (u : X) : (𝔼 v, if u ∈ S then (if v ∈ T then (if B u v then (1 : ℝ) else 0) else 0) else 0) =
          if u ∈ S then (T.dens : ℝ) * (𝔼 v ∈ T, if B u v then 1 else 0) else 0 := by by_cases h : u ∈ S <;> simp [h, Algebra.smul_def]
      simp_rw [row']; rw [Fintype.expect_ite_mem, ← mul_expect]; simp [rectAverage, Algebra.smul_def, mul_assoc]
    have hcnt1 : gridCount A E ≤ 1 := by
      unfold gridCount; exact expect_le univ_nonempty fun _ _ => expect_le univ_nonempty fun _ _ => by split_ifs <;> norm_num
    have hroot : (1 + δ) * a ≤ 1 := by
      by_contra! hh; exact (not_lt_of_ge (hgrid.trans hcnt1)) (one_lt_pow₀ hh (Nat.mul_pos hr hp).ne')
    have hgap : ∀ n : ℕ, (1 + δ / 2) ^ n + (n : ℝ) * (δ / 2) ≤ (1 + δ) ^ n := fun n => by
      induction n with
      | zero => simp
      | succ n ih =>
        rw [pow_succ, pow_succ, Nat.cast_succ]
        nlinarith [mul_le_mul_of_nonneg_right ih (show 0 ≤ 1 + δ by linarith),
          mul_nonneg (sub_nonneg.mpr (one_le_pow₀ (show 1 ≤ 1 + δ / 2 by linarith) : (1 : ℝ) ≤ (1 + δ / 2) ^ n)) hδ.le,
          mul_nonneg (Nat.cast_nonneg (α := ℝ) n) (sq_nonneg δ)]
    let c := (1 + δ / 2) * a; let η := δ / 4 * a ^ (r * p)
    have hstrict : c ^ E.card + E.card * η < gridCount A E := by
      refine lt_of_lt_of_le ?_ hgrid
      rw [hEcard]; dsimp [c, η]; rw [mul_pow, mul_pow]
      have hn : (0 : ℝ) < (r * p : ℕ) := Nat.cast_pos.mpr (Nat.mul_pos hr hp)
      have hap : 0 < a ^ (r * p) := pow_pos ha _
      nlinarith [mul_le_mul_of_nonneg_right (hgap (r * p)) hap.le, mul_pos (mul_pos hn hδ) hap]
    obtain ⟨S, T, hST⟩ : ∃ (S : Finset X) (T : Finset Y), c * rmass (fun _ _ => True) S T + η < rmass A S T := by
      by_contra! hall
      have hup : ∀ F : Finset (Fin r × Fin p), gridCount A F ≤ c ^ F.card + F.card * η := fun F => by
        induction F using Finset.induction_on with
        | empty => simp [gridCount, expect_const]
        | insert e F he ih =>
          obtain ⟨i, j⟩ := e
          have hstep' : gridCount A (insert (i, j) F) ≤ c * gridCount A F + η := by
            let ev (G : Finset (Fin r × Fin p)) (x : Fin r → X) (y : Fin p → Y) : ℝ :=
              if ∀ e' ∈ G, A (x e'.1) (y e'.2) then 1 else 0
            have href (G : Finset (Fin r × Fin p)) : gridCount A G =
                𝔼 x : Fin r → X, 𝔼 y : Fin p → Y, 𝔼 u, 𝔼 v, ev G (Function.update x i u) (Function.update y j v) := by
              have hgc : gridCount A G = 𝔼 x, 𝔼 y, ev G x y :=
                expect_congr rfl fun _ _ => expect_congr rfl fun _ _ => by dsimp [ev]; split_ifs <;> tauto
              rw [hgc, grid_refresh i]
              refine expect_congr rfl fun x _ => ?_
              have hs : (𝔼 u : X, 𝔼 y : Fin p → Y, ev G (Function.update x i u) y) =
                  𝔼 u : X, 𝔼 y : Fin p → Y, 𝔼 v : Y, ev G (Function.update x i u) (Function.update y j v) :=
                expect_congr rfl fun u _ => grid_refresh j _
              exact hs.trans (expect_comm univ univ _)
            rw [href (insert (i, j) F), href F]
            calc _ ≤ 𝔼 x : Fin r → X, 𝔼 y : Fin p → Y,
                    (c * (𝔼 u, 𝔼 v, ev F (Function.update x i u) (Function.update y j v)) + η) :=
                  expect_le_expect fun x _ => expect_le_expect fun y _ => by
                    let S' := univ.filter fun u => ∀ e' ∈ F, e'.2 ≠ j → A (Function.update x i u e'.1) (y e'.2)
                    let T' := univ.filter fun v => ∀ e' ∈ F, e'.2 = j → A (x e'.1) v
                    have heqv (u : X) (v : Y) : (∀ e' ∈ F, A (Function.update x i u e'.1) (Function.update y j v e'.2)) ↔ u ∈ S' ∧ v ∈ T' := by
                      simp only [S', T', mem_filter, mem_univ, true_and]
                      have hne (e' : Fin r × Fin p) (he' : e' ∈ F) (hj : e'.2 = j) : e'.1 ≠ i := fun hi => he ((Prod.ext hi hj : e' = (i, j)) ▸ he')
                      exact ⟨fun H => ⟨fun e' he' hj => by simpa [Function.update_of_ne hj] using H e' he',
                          fun e' he' hj => by simpa [Function.update_of_ne (hne e' he' hj), hj] using H e' he'⟩,
                        fun ⟨H, K⟩ e' he' => by by_cases hj : e'.2 = j; simpa [Function.update_of_ne (hne e' he' hj), hj] using K e' he' hj; simpa [Function.update_of_ne hj] using H e' he' hj⟩
                    have h1 : (𝔼 u, 𝔼 v, ev F (Function.update x i u) (Function.update y j v)) = rmass (fun _ _ => True) S' T' :=
                      expect_congr rfl fun u _ => expect_congr rfl fun v _ => by dsimp [ev, rmass]; split_ifs <;> simp_all
                    have h2 : (𝔼 u, 𝔼 v, ev (insert (i, j) F) (Function.update x i u) (Function.update y j v)) = rmass A S' T' :=
                      expect_congr rfl fun u _ => expect_congr rfl fun v _ => by
                        dsimp [ev, rmass]; split_ifs with ha hb <;> simp only [forall_mem_insert, heqv, Function.update_self] at ha <;> tauto
                    rw [h1, h2]; exact hall S' T'
              _ = _ := by simp [expect_add_distrib, mul_expect, expect_const]
          have hc0 : 0 ≤ c := by positivity
          have hc1 : c ≤ 1 := by dsimp [c]; nlinarith
          have hη0 : 0 ≤ η := by positivity
          calc gridCount A (insert (i, j) F) ≤ c * gridCount A F + η := hstep'
            _ ≤ c * (c ^ F.card + F.card * η) + η := by gcongr
            _ ≤ _ := by rw [card_insert_of_notMem he, pow_succ, Nat.cast_add, Nat.cast_one]; nlinarith [mul_nonneg (sub_nonneg.mpr hc1) (mul_nonneg (Nat.cast_nonneg (α := ℝ) F.card) hη0)]
      exact (not_lt_of_ge (hup E)) hstrict
    have hfull : rmass (fun _ _ => True) S T = (S.dens : ℝ) * (T.dens : ℝ) := by
      by_cases hs : S.Nonempty
      · by_cases ht : T.Nonempty
        · simp [hrfac, rectAverage, expect_const hs, expect_const ht]
        · simp [not_nonempty_iff_eq_empty.mp ht, hrfac]
      · simp [not_nonempty_iff_eq_empty.mp hs, hrfac]
    rw [hfull, hrfac] at hST
    have hs0 : 0 ≤ (S.dens : ℝ) := by positivity
    have ht0 : 0 ≤ (T.dens : ℝ) := by positivity
    have hs1 : (S.dens : ℝ) ≤ 1 := by exact_mod_cast S.dens_le_one
    have ht1 : (T.dens : ℝ) ≤ 1 := by exact_mod_cast T.dens_le_one
    have havg1 : rectAverage A S T ≤ 1 := by
      by_cases hs : S.Nonempty
      · by_cases ht : T.Nonempty
        · exact expect_le hs fun _ _ => expect_le ht fun _ _ => by split_ifs <;> norm_num
        · simp [rectAverage, not_nonempty_iff_eq_empty.mp ht]
      · simp [rectAverage, not_nonempty_iff_eq_empty.mp hs]
    have hst : η < (S.dens : ℝ) * (T.dens : ℝ) := by
      linarith [mul_le_mul_of_nonneg_left havg1 (mul_nonneg hs0 ht0), mul_nonneg (show 0 ≤ c by positivity) (mul_nonneg hs0 ht0)]
    have hcost : Real.exp (-(4 / δ + M * Real.log a⁻¹)) ≤ η := by
      rw [neg_add, ← neg_mul, Real.exp_add]
      refine mul_le_mul ?_ (hexp_pow ha ha₁ hM) (Real.exp_pos _).le (by positivity)
      rw [← Real.exp_log (by positivity : 0 < δ / 4)]
      exact Real.exp_le_exp.mpr (by rw [show δ / 4 = (4 / δ)⁻¹ by field_simp, Real.log_inv]; linarith [Real.log_le_sub_one_of_pos (by positivity : 0 < 4 / δ)])
    refine Or.inl ⟨S, T, hcost.trans (hst.trans_le (mul_le_of_le_one_right hs0 ht1)).le,
      hcost.trans (hst.trans_le (mul_le_of_le_one_left ht0 hs1)).le, ?_⟩
    have hgt : c < rectAverage A S T := by
      have hηp : 0 < η := by positivity
      by_contra! hh; linarith only [hST, hηp, mul_le_mul_of_nonneg_left hh (mul_nonneg hs0 ht0)]
    dsimp [c] at hgt; nlinarith [mul_pos hδ ha]
  · have hbounds (x : X) : 0 ≤ row x ∧ row x ≤ 1 := by
      rw [hrow]; exact ⟨expect_nonneg fun _ _ => by split_ifs <;> norm_num, expect_le univ_nonempty fun _ _ => by split_ifs <;> norm_num⟩
    have htc {u : ℝ} (hu : 0 < u) (hu₁ : u ≤ 1) : Real.exp (-(Real.log 4 + M * Real.log u⁻¹)) ≤ u ^ p / 4 := by
      rw [neg_add, ← neg_mul, Real.exp_add, Real.exp_neg, Real.exp_log (by norm_num : (0 : ℝ) < 4), div_eq_inv_mul]
      exact mul_le_mul_of_nonneg_left (hexp_pow hu hu₁ hM) (by norm_num)
    obtain ⟨S, hS | hS⟩ := degree_tail_of_moment row hp ha ha₁ hδ hbounds hdeg
    · exact Or.inr (Or.inr ⟨S, (mul_le_mul_of_nonneg_right (htc (mul_pos hδ ha) (mul_le_one₀ hδ₁ ha.le ha₁)) (Nat.cast_nonneg _)).trans (by linarith [hS.1]), hS.2⟩)
    · exact Or.inr (Or.inl ⟨S, (mul_le_mul_of_nonneg_right (htc hδ hδ₁) (Nat.cast_nonneg _)).trans (by linarith [hS.1]), hS.2⟩)

private theorem grid_expect_sum {V : Type*} [Fintype V] (f : V → ℝ) : (𝔼 x, f x) = (∑ x, f x) / Fintype.card V := by
  simp [expect, Algebra.smul_def, div_eq_mul_inv, mul_comm]

private theorem independent_row_product {I : Type*} [Fintype I] [DecidableEq I] {X : I → Type*} [∀ i, Fintype (X i)]
    (f : ∀ i, X i → ℝ) : (𝔼 x : ∀ i, X i, ∏ i, f i (x i)) = ∏ i, 𝔼 a, f i a := by
  simp_rw [grid_expect_sum]; rw [prod_div_distrib, Fintype.card_pi, Nat.cast_prod, Fintype.prod_sum]

private theorem star_moment_identity {I Y : Type*} [Fintype I] [DecidableEq I] [Fintype Y] {X : I → Type*} [∀ i, Fintype (X i)]
    (J : ∀ i, X i → Y → ℝ) (p : ℕ) :
    (𝔼 x : ∀ i, X i, (𝔼 y, ∏ i, J i (x i) y) ^ p) = 𝔼 t : Fin p → Y, ∏ i, 𝔼 a, ∏ j, J i a (t j) := by
  have hpow (g : Y → ℝ) : (𝔼 y, g y) ^ p = 𝔼 t : Fin p → Y, ∏ j, g (t j) := by
    simpa using (independent_row_product (I := Fin p) (fun _ => g)).symm
  simp_rw [hpow]; rw [expect_comm]
  refine expect_congr rfl fun t _ => ?_
  simp_rw [prod_comm (s := (univ : Finset (Fin p))) (t := (univ : Finset I))]
  exact independent_row_product (I := I) (X := X) (fun i a => ∏ j, J i a (t j))

theorem star_moment_le_of_grid_bounds {I Y : Type*} [Fintype I] [DecidableEq I] [Fintype Y] {X : I → Type*} [∀ i, Fintype (X i)]
    (J : ∀ i, X i → Y → ℝ) (p : ℕ) (q : I → ℕ) (hq : ∀ i, 0 < q i) (he : ∀ i, Even (q i)) (hsum : ∑ i, ((q i : ℝ))⁻¹ = 1)
    (hgrid : ∀ i, (𝔼 t : Fin p → Y, (𝔼 a, ∏ j, J i a (t j)) ^ q i) ≤ 1) :
    (𝔼 x : ∀ i, X i, (𝔼 y, ∏ i, J i (x i) y) ^ p) ≤ 1 := by
  rw [star_moment_identity]
  let f (i : I) (t : Fin p → Y) := 𝔼 a, ∏ j, J i a (t j)
  have hpt (t : Fin p → Y) : ∏ i, f i t ≤ ∑ i, ((q i : ℝ))⁻¹ * |f i t| ^ q i := by
    have h := Real.geom_mean_le_arith_mean_weighted univ (fun i => ((q i : ℝ))⁻¹) (fun i => |f i t| ^ q i)
      (fun i _ => by positivity) hsum (fun i _ => by positivity)
    have eq (i : I) : (|f i t| ^ q i) ^ ((q i : ℝ))⁻¹ = |f i t| := by
      rw [← Real.rpow_natCast, ← Real.rpow_mul (abs_nonneg _), mul_inv_cancel₀ (Nat.cast_ne_zero.mpr (hq i).ne'), Real.rpow_one]
    simp_rw [eq] at h; exact ((le_abs_self _).trans_eq (abs_prod ..)).trans h
  calc _ ≤ 𝔼 t, ∑ i, ((q i : ℝ))⁻¹ * |f i t| ^ q i := expect_le_expect fun t _ => hpt t
    _ = ∑ i, ((q i : ℝ))⁻¹ * (𝔼 t, |f i t| ^ q i) := by rw [expect_sum_comm]; simp_rw [← mul_expect]
    _ ≤ ∑ i, ((q i : ℝ))⁻¹ * 1 := by gcongr with i; simpa only [(he i).pow_abs] using hgrid i
    _ = 1 := by simpa using hsum

theorem twoRowGridMoment_eq {X Y : Type*} [Fintype X] [Fintype Y] (J : X → Y → ℝ) (p : ℕ) :
    twoRowGridMoment J p = 𝔼 y : Fin p → Y, (𝔼 x, ∏ j, J x (y j)) ^ 2 := by
  rw [show (𝔼 y : Fin p → Y, (𝔼 x, ∏ j, J x (y j)) ^ 2) = 𝔼 x : Fin 2 → X, (𝔼 y, ∏ i, J (x i) y) ^ p by
    simpa using (star_moment_identity (I := Fin 2) (fun _ : Fin 2 => J) p).symm]
  have eq := Fintype.expect_equiv (finTwoArrowEquiv X) (fun u : Fin 2 → X => (𝔼 y, ∏ i, J (u i) y) ^ p)
    (fun z : X × X => rowGram J z.1 z.2 ^ p) fun u => by simp [Fin.prod_univ_two, grid_expect_sum, rowGram, finTwoArrowEquiv]
  rw [eq, grid_expect_sum, Fintype.card_prod, Nat.cast_mul, twoRowGridMoment, ← mul_sum, sq, div_eq_mul_inv, mul_comm]

theorem complete_grid_count_eq {X Y : Type*} [Fintype X] [Fintype Y] (A : X → Y → Prop) [∀ x y, Decidable (A x y)] (r p : ℕ) :
    gridCount A (univ : Finset (Fin r × Fin p)) = 𝔼 y : Fin p → Y, (𝔼 x, ∏ j, if A x (y j) then (1 : ℝ) else 0) ^ r := by
  rw [show (𝔼 y : Fin p → Y, (𝔼 x, ∏ j, if A x (y j) then (1 : ℝ) else 0) ^ r) =
      𝔼 x : Fin r → X, (𝔼 y, ∏ i, if A (x i) y then (1 : ℝ) else 0) ^ p by
    simpa using (star_moment_identity (I := Fin r) (fun _ : Fin r => fun x y => if A x y then (1 : ℝ) else 0) p).symm]
  unfold gridCount; refine expect_congr rfl fun x _ => ?_
  rw [show (𝔼 y, ∏ i, if A (x i) y then (1 : ℝ) else 0) ^ p = 𝔼 y : Fin p → Y, ∏ j, ∏ i, if A (x i) (y j) then (1 : ℝ) else 0 by
    simpa using (independent_row_product (I := Fin p) (fun _ y => ∏ i, if A (x i) y then (1 : ℝ) else 0)).symm]
  refine expect_congr rfl fun y _ => ?_; classical
  simp only [Fintype.prod_boole, mem_univ, true_implies, Prod.forall]
  by_cases h : ∀ i j, A (x i) (y j)
  · simp [h]
  · rw [if_neg h]; push Not at h; obtain ⟨i, j, hij⟩ := h
    exact (prod_eq_zero (mem_univ j) (if_neg fun H => hij (H i))).symm

noncomputable def smoothMass {G : Type*} [Fintype G] [AddCommGroup G] (u w : G → ℝ) : ℕ → G → ℝ
  | 0 => w
  | r + 1 => massConv u (smoothMass u w r)

theorem smoothed_pairing_variation {P : ℕ} [NeZero P] (A B X : Finset (ZMod P)) (w : ZMod P → ℝ)
    (hw : ∀ z, 0 ≤ w z) (hw1 : ∑ z, w z = 1) (r : ℕ) (t : ZMod P) {ν : ℝ} (hν : 0 ≤ ν)
    (hphase : ∀ k : ZMod P, 1 / 2 ≤ ‖ZMod.dft (fun x => (uniformMass X x : ℂ)) k‖ → ‖ZMod.stdAddChar (k * t) - 1‖ ≤ ν) :
    let F := smoothedPairing (smoothMass (uniformMass X) w r) (uniformMass B) (uniformMass A)
    |F t - F 0| ≤ (ν + 2 * (1 / 2 : ℝ) ^ r) / Real.sqrt ((A.card : ℝ) * B.card) := by
  classical
  dsimp only
  let χ := ZMod.stdAddChar (N := P)
  have hdft_conv (f g : ZMod P → ℝ) (k : ZMod P) :
      ZMod.dft (fun x => (massConv f g x : ℂ)) k = ZMod.dft (fun x => (f x : ℂ)) k * ZMod.dft (fun x => (g x : ℂ)) k := by
    simp only [ZMod.dft_apply, massConv, smul_eq_mul, Complex.ofReal_sum, Complex.ofReal_mul, mul_sum]; rw [sum_comm]
    refine sum_congr rfl fun y _ => ?_; rw [sum_mul]
    exact Fintype.sum_equiv (Equiv.subRight y) _ _ fun x => by
      change χ (-(x * k)) * ((f (x - y) : ℂ) * (g y : ℂ)) = χ (-((x - y) * k)) * (f (x - y) : ℂ) * (χ (-(y * k)) * (g y : ℂ))
      rw [show -(x * k) = -((x - y) * k) + -(y * k) by ring, AddChar.map_add_eq_mul]; ring
  have hdft_sm (u w' : ZMod P → ℝ) (n : ℕ) (k : ZMod P) :
      ZMod.dft (fun x => (smoothMass u w' n x : ℂ)) k = ZMod.dft (fun x => (u x : ℂ)) k ^ n * ZMod.dft (fun x => (w' x : ℂ)) k := by
    induction n with
    | zero => simp [smoothMass]
    | succ n ih => rw [smoothMass, hdft_conv, ih, pow_succ]; ring
  have hdft_prob (u : ZMod P → ℝ) (hu : ∀ z, 0 ≤ u z) (hu1 : ∑ z, u z = 1) (k : ZMod P) :
      ‖ZMod.dft (fun x => (u x : ℂ)) k‖ ≤ 1 := by
    rw [ZMod.dft_apply]
    exact (norm_sum_le _ _).trans (by simp only [norm_smul, AddChar.norm_apply, one_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (hu _), hu1, le_refl])
  have hparseval (f : ZMod P → ℂ) : ∑ k, ‖ZMod.dft f k‖ ^ 2 = (P : ℝ) * ∑ x, ‖f x‖ ^ 2 := by
    have inv (x : ZMod P) : ∑ k, χ (k * x) * ZMod.dft f k = (P : ℂ) * f x := by
      have hx := congrFun (ZMod.dft.symm_apply_apply f) x
      rw [ZMod.invDFT_apply, smul_eq_mul] at hx; simp only [smul_eq_mul] at hx
      exact (inv_mul_eq_iff_eq_mul₀ (Nat.cast_ne_zero.mpr (NeZero.ne P))).mp hx
    have adj (x : ZMod P) : ∑ k, χ (-(x * k)) * conj (ZMod.dft f k) = (P : ℂ) * conj (f x) := by
      simpa only [map_sum, map_mul, map_natCast, ← AddChar.map_neg_eq_conj, mul_comm _ x] using congrArg (starRingEnd ℂ) (inv x)
    have heq : ∑ k, ZMod.dft f k * conj (ZMod.dft f k) = (P : ℂ) * ∑ x, f x * conj (f x) :=
      calc _ = ∑ k, ∑ x, f x * (χ (-(x * k)) * conj (ZMod.dft f k)) := sum_congr rfl fun k _ => by
            conv_lhs => lhs; rw [show ZMod.dft f k = ∑ x, χ (-(x * k)) * f x by simp [χ, ZMod.dft_apply]]
            rw [sum_mul]; exact sum_congr rfl fun _ _ => by ring
        _ = _ := by rw [sum_comm, mul_sum]; exact sum_congr rfl fun x _ => by rw [← mul_sum, adj]; ring
    simpa only [Complex.mul_conj', ← Complex.ofReal_pow, ← Complex.ofReal_sum, ← Complex.ofReal_natCast, ← Complex.ofReal_mul, Complex.ofReal_inj] using heq
  have hen (S : Finset (ZMod P)) : ∑ k, ‖ZMod.dft (fun x => (uniformMass S x : ℂ)) k‖ ^ 2 = (P : ℝ) / S.card := by
    rw [hparseval, div_eq_mul_inv]; congr 1
    by_cases h : S.Nonempty
    · simp [uniformMass, h.card_ne_zero, sq]
    · simp [not_nonempty_iff_eq_empty.mp h, uniformMass]
  let U := fun k => ZMod.dft (fun x => (uniformMass X x : ℂ)) k
  let F := fun k => ZMod.dft (fun x => (uniformMass (-A) x : ℂ)) k *
    ZMod.dft (fun x => (uniformMass B x : ℂ)) k * ZMod.dft (fun x => (w x : ℂ)) k
  let f := smoothedPairing (smoothMass (uniformMass X) w r) (uniformMass B) (uniformMass A)
  have hpair : f = massConv (massConv (fun x => uniformMass (-A) x) (uniformMass B)) (smoothMass (uniformMass X) w r) := by
    funext x; unfold f smoothedPairing massConv
    refine sum_congr rfl fun z _ => ?_; rw [mul_comm]; congr 1
    refine sum_congr rfl fun y _ => ?_; rw [mul_comm]; congr 1
    simp [uniformMass, show -(x - z - y) = y + z - x by abel]
  have hcoeff : ZMod.dft (fun x => (f x : ℂ)) = fun k => U k ^ r * F k := by
    funext k; rw [hpair, hdft_conv, hdft_conv, hdft_sm]; dsimp only [U, F]; ring
  have hinv := congrArg ZMod.dft.symm hcoeff; rw [ZMod.dft.symm_apply_apply] at hinv
  have hU1 (k : ZMod P) : ‖U k‖ ≤ 1 := by
    by_cases h : X.Nonempty
    · exact hdft_prob _ (uniformMass_nonneg X) (sum_uniformMass h) k
    · simp [U, not_nonempty_iff_eq_empty.mp h, uniformMass, ZMod.dft_apply]
  have hdiff : |f t - f 0| ≤ (P : ℝ)⁻¹ * ((ν + 2 * (1 / 2 : ℝ) ^ r) * ∑ k, ‖F k‖) := by
    have h1 : ‖ZMod.dft.symm (fun k => U k ^ r * F k) (0 + t) - ZMod.dft.symm (fun k => U k ^ r * F k) 0‖ ≤
        (P : ℝ)⁻¹ * ((ν + 2 * (1 / 2 : ℝ) ^ r) * ∑ k, ‖F k‖) := by
      simp only [ZMod.invDFT_apply, smul_eq_mul, ← mul_sub, ← sum_sub_distrib, norm_mul, norm_inv, Complex.norm_natCast]
      refine mul_le_mul_of_nonneg_left ((norm_sum_le _ _).trans ((sum_le_sum fun k _ => ?_).trans_eq (mul_sum ..).symm)) (by positivity)
      rw [mul_add, AddChar.map_add_eq_mul, show χ (k * 0) * χ (k * t) * (U k ^ r * F k) - χ (k * 0) * (U k ^ r * F k) =
        χ (k * 0) * (χ (k * t) - 1) * U k ^ r * F k by ring]
      simp only [norm_mul, norm_pow, AddChar.norm_apply, one_mul]
      refine mul_le_mul_of_nonneg_right ?_ (norm_nonneg _)
      by_cases h : 1 / 2 ≤ ‖U k‖
      · exact (mul_le_of_le_one_right (norm_nonneg _) (pow_le_one₀ (norm_nonneg _) (hU1 k))).trans ((hphase k h).trans (le_add_of_nonneg_right (by positivity)))
      · have hc : ‖χ (k * t) - 1‖ ≤ 2 := by have := norm_sub_le (χ (k * t)) 1; rw [AddChar.norm_apply, norm_one] at this; linarith
        exact (mul_le_mul hc (pow_le_pow_left₀ (norm_nonneg _) (le_of_not_ge h) r) (by positivity) (by norm_num)).trans (by linarith)
    simpa only [← hinv, zero_add, ← Complex.ofReal_sub, Complex.norm_real, Real.norm_eq_abs] using h1
  have hmass : ∑ k, ‖F k‖ ≤ Real.sqrt ((P : ℝ) / A.card) * Real.sqrt ((P : ℝ) / B.card) := by
    refine (sum_le_sum fun k _ => by simp only [F, norm_mul]; exact mul_le_of_le_one_right (by positivity) (hdft_prob w hw hw1 k)).trans ?_
    simpa only [hen, card_neg] using Real.sum_mul_le_sqrt_mul_sqrt univ
      (fun k => ‖ZMod.dft (fun x => (uniformMass (-A) x : ℂ)) k‖)
      (fun k => ‖ZMod.dft (fun x => (uniformMass B x : ℂ)) k‖)
  calc |f t - f 0| ≤ (P : ℝ)⁻¹ * ((ν + 2 * (1 / 2 : ℝ) ^ r) * (Real.sqrt ((P : ℝ) / A.card) * Real.sqrt ((P : ℝ) / B.card))) := hdiff.trans (by gcongr)
    _ = _ := by
      rw [Real.sqrt_div (by positivity), Real.sqrt_div (by positivity), Real.sqrt_mul (by positivity)]
      have hP : (P : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (NeZero.ne P)
      simp only [div_eq_mul_inv, mul_inv_rev]
      calc _ = ((P : ℝ)⁻¹ * Real.sqrt P ^ 2) * ((ν + 2 * (1 * 2⁻¹ : ℝ) ^ r) * ((Real.sqrt B.card)⁻¹ * (Real.sqrt A.card)⁻¹)) := by ring
        _ = _ := by rw [Real.sq_sqrt (by positivity), inv_mul_cancel₀ hP, one_mul]

private lemma cosh_le_exp_half_sq (x : ℝ) : Real.cosh x ≤ Real.exp (x ^ 2 / 2) := by
  have anti {f f' : ℝ → ℝ} (hd : ∀ u, HasDerivAt f (f' u) u) (h : ∀ u ≥ 0, f' u ≤ 0) {t : ℝ} (ht : 0 ≤ t) :
      f t ≤ f 0 :=
    antitoneOn_of_deriv_nonpos (convex_Ici 0) (fun u _ => (hd u).continuousAt.continuousWithinAt)
      (fun u _ => (hd u).differentiableAt.differentiableWithinAt)
      (fun u hu => by rw [(hd u).deriv]; exact h u (interior_subset hu)) Set.self_mem_Ici ht ht
  have h1 (u : ℝ) (hu : 0 ≤ u) : Real.sinh u - u * Real.cosh u ≤ 0 := by
    simpa using anti (fun y => ((Real.hasDerivAt_sinh y).sub ((hasDerivAt_id y).mul (Real.hasDerivAt_cosh y))).congr_deriv (by simp))
      (fun y hy => neg_nonpos.mpr (mul_nonneg hy (Real.sinh_nonneg_iff.mpr hy))) hu
  have h2 : Real.exp (-(|x| ^ 2 / 2)) * Real.cosh |x| ≤ 1 := by
    have hd2 (y : ℝ) : HasDerivAt (fun z => Real.exp (-(z ^ 2 / 2)) * Real.cosh z)
        (Real.exp (-(y ^ 2 / 2)) * (Real.sinh y - y * Real.cosh y)) y := by
      have hp : HasDerivAt (fun z => -(z ^ 2 / 2)) (-y) y :=
        (((hasDerivAt_pow 2 y).div_const 2).neg).congr_deriv (by simp)
      exact (hp.exp.mul (Real.hasDerivAt_cosh y)).congr_deriv (by ring)
    simpa using anti hd2 (fun y hy => mul_nonpos_of_nonneg_of_nonpos (Real.exp_pos _).le (h1 y hy)) (abs_nonneg x)
  rw [sq_abs, Real.cosh_abs, Real.exp_neg] at h2
  exact ((inv_mul_le_iff₀ (Real.exp_pos _)).mp h2).trans_eq (mul_one _)

private lemma norm_one_sub_mul_le {a b : ℂ} (ha : ‖a‖ = 1) : ‖1 - a * b‖ ≤ ‖1 - a‖ + ‖1 - b‖ := by
  have h : 1 - a * b = (1 - a) + a * (1 - b) := by ring
  simpa [h, norm_mul, ha] using norm_add_le (1 - a) (a * (1 - b))

private lemma norm_one_sub_prod_le {ι : Type*} (s : Finset ι) (f : ι → ℂ) (hf : ∀ i ∈ s, ‖f i‖ = 1) :
    ‖1 - ∏ i ∈ s, f i‖ ≤ ∑ i ∈ s, ‖1 - f i‖ := by
  classical
  induction s using Finset.induction with
  | empty => simp
  | insert a s ha ih =>
    rw [prod_insert ha, sum_insert ha]
    exact (norm_one_sub_mul_le (hf a (mem_insert_self a s))).trans
      (add_le_add_right (ih fun i hi => hf i (mem_insert_of_mem hi)) _)

private lemma rademacher_even_moment {k : ℕ} (a : Fin k → ℝ) {m : ℕ} (hm : 1 ≤ m) :
    (∑ σ : Fin k → Bool, (∑ i, (if σ i then (1 : ℝ) else -1) * a i) ^ (2 * m)) / (2 ^ k : ℝ) ≤
      2 * (2 * Real.exp 1 * m) ^ m * (∑ i, a i ^ 2) ^ m := by
  let sgn (b : Bool) : ℝ := if b then 1 else -1
  let V : ℝ := ∑ i, a i ^ 2
  by_cases hV0 : V = 0
  · have ha0 (i : Fin k) : a i = 0 := sq_eq_zero_iff.mp (le_antisymm
      (hV0 ▸ single_le_sum (f := fun j => a j ^ 2) (fun _ _ => sq_nonneg _) (mem_univ i)) (sq_nonneg _))
    simp [ha0, show 2 * m ≠ 0 by omega, show m ≠ 0 by omega]
  have hVpos : 0 < V := lt_of_le_of_ne (sum_nonneg fun _ _ => sq_nonneg _) (Ne.symm hV0)
  let lam : ℝ := Real.sqrt (2 * m / V)
  have hlam_sq : lam ^ 2 = 2 * m / V := Real.sq_sqrt (by positivity)
  have hmgf (t : ℝ) : (∑ σ : Fin k → Bool, Real.exp (t * ∑ i, sgn (σ i) * a i)) / (2 ^ k : ℝ) =
      ∏ i : Fin k, Real.cosh (t * a i) := by
    have hprod : ∑ σ : Fin k → Bool, Real.exp (t * ∑ i, sgn (σ i) * a i) =
        ∏ i : Fin k, (Real.exp (t * a i) + Real.exp (-(t * a i))) := by
      simp_rw [mul_sum, Real.exp_sum]
      rw [← Fintype.prod_sum (fun i b => Real.exp (t * (sgn b * a i)))]
      exact prod_congr rfl fun i _ => by simp [sgn]
    rw [hprod, show (2 ^ k : ℝ) = ∏ _i : Fin k, (2 : ℝ) by simp, ← prod_div_distrib]
    exact prod_congr rfl fun i _ => (Real.cosh_eq _).symm
  have hcosh : ∏ i : Fin k, Real.cosh (lam * a i) ≤ Real.exp m := by
    calc ∏ i : Fin k, Real.cosh (lam * a i)
        ≤ ∏ i : Fin k, Real.exp ((lam * a i) ^ 2 / 2) :=
          prod_le_prod (fun _ _ => (Real.cosh_pos _).le) fun _ _ => cosh_le_exp_half_sq _
      _ = Real.exp (∑ i : Fin k, (lam * a i) ^ 2 / 2) := (Real.exp_sum _ _).symm
      _ = Real.exp m := by
          congr 1
          have : ∑ i : Fin k, (lam * a i) ^ 2 / 2 = lam ^ 2 / 2 * V := by
            simp only [V, mul_pow, mul_sum]; exact sum_congr rfl fun _ _ => by ring
          rw [this, hlam_sq]; field_simp
  have hsum : lam ^ (2 * m) * ((∑ σ : Fin k → Bool, (∑ i, sgn (σ i) * a i) ^ (2 * m)) / (2 ^ k : ℝ)) ≤
      2 * ((2 * m).factorial : ℝ) * Real.exp m := by
    rw [← mul_div_assoc, mul_sum]; simp_rw [← mul_pow]
    calc (∑ σ : Fin k → Bool, (lam * ∑ i, sgn (σ i) * a i) ^ (2 * m)) / (2 ^ k : ℝ)
        ≤ (∑ σ : Fin k → Bool, ((2 * m).factorial : ℝ) *
            (Real.exp (lam * ∑ i, sgn (σ i) * a i) + Real.exp ((-lam) * ∑ i, sgn (σ i) * a i))) / (2 ^ k : ℝ) := by
          gcongr with σ
          set u := lam * ∑ i, sgn (σ i) * a i
          have hp := ((div_le_iff₀ (Nat.cast_pos.mpr (Nat.factorial_pos (2 * m)))).mp
            ((single_le_sum (f := fun i => |u| ^ i / (i.factorial : ℝ)) (fun _ _ => by positivity)
              (mem_range.mpr (Nat.lt_succ_self _))).trans (Real.sum_le_exp_of_nonneg (abs_nonneg u) _))).trans_eq (mul_comm _ _)
          rw [(even_two_mul m).pow_abs] at hp
          refine hp.trans (mul_le_mul_of_nonneg_left ?_ (Nat.cast_nonneg _))
          rw [show (-lam) * ∑ i, sgn (σ i) * a i = -u by simp only [u]; ring]
          rcases le_or_gt 0 u with hu | hu
          · rw [abs_of_nonneg hu]; linarith [Real.exp_pos (-u)]
          · rw [abs_of_neg hu]; linarith [Real.exp_pos u]
      _ = ((2 * m).factorial : ℝ) * (2 * ∏ i : Fin k, Real.cosh (lam * a i)) := by
          rw [← mul_sum, sum_add_distrib, mul_div_assoc, add_div, hmgf lam, hmgf (-lam)]
          simp_rw [neg_mul, Real.cosh_neg]; ring
      _ ≤ 2 * ((2 * m).factorial : ℝ) * Real.exp m := by nlinarith [hcosh, Nat.cast_nonneg (α := ℝ) (2 * m).factorial]
  rw [pow_mul, hlam_sq] at hsum
  have hfac : ((2 * m).factorial : ℝ) ≤ (2 * (m : ℝ)) ^ (2 * m) := by
    simpa [Nat.cast_mul, Nat.cast_ofNat] using (Nat.cast_le (α := ℝ)).mpr (Nat.factorial_le_pow (2 * m))
  refine le_of_mul_le_mul_left (hsum.trans ?_) (by positivity : 0 < (2 * (m : ℝ) / V) ^ m)
  calc 2 * ((2 * m).factorial : ℝ) * Real.exp m
      ≤ 2 * (2 * (m : ℝ)) ^ (2 * m) * Real.exp m := by gcongr
    _ = (2 * (m : ℝ) / V) ^ m * (2 * (2 * Real.exp 1 * m) ^ m * V ^ m) := by
        rw [show Real.exp (m : ℝ) = Real.exp 1 ^ m by rw [← Real.exp_nat_mul, mul_one],
          div_pow, show (2 * (m : ℝ)) ^ (2 * m) = (2 * (m : ℝ)) ^ m * (2 * (m : ℝ)) ^ m by rw [← pow_add, ← two_mul],
          show (2 * Real.exp 1 * (m : ℝ)) ^ m = (2 * (m : ℝ)) ^ m * Real.exp 1 ^ m by rw [← mul_pow]; congr 1; ring]
        field_simp [hVpos.ne']

private lemma avg_pow_even_le {ι : Type*} (s : Finset ι) (hs : s.Nonempty) (f : ι → ℝ) (m : ℕ) :
    ((∑ i ∈ s, f i) / s.card) ^ (2 * m) ≤ (∑ i ∈ s, f i ^ (2 * m)) / s.card := by
  have hj := (convexOn_pow (2 * m)).map_sum_le (t := s) (w := fun _ => (s.card : ℝ)⁻¹)
    (p := fun i => |f i|) (fun _ _ => by positivity) (by simp [hs.card_ne_zero]) (fun _ _ => Set.mem_Ici.mpr (abs_nonneg _))
  simp only [smul_eq_mul, (even_two_mul m).pow_abs] at hj
  rw [← mul_sum, ← mul_sum, ← div_eq_inv_mul, ← div_eq_inv_mul] at hj
  refine (le_trans ?_ hj)
  rw [← (even_two_mul m).pow_abs]
  refine pow_le_pow_left₀ (abs_nonneg _) ?_ _
  rw [abs_div, abs_of_pos (a := (s.card : ℝ)) (Nat.cast_pos.mpr hs.card_pos)]
  exact div_le_div_of_nonneg_right (abs_sum_le_sum_abs _ _) (Nat.cast_nonneg _)

private lemma empirical_indicator_moment {G : Type*} [Fintype G] [DecidableEq G] [AddCommGroup G]
    (A : Finset G) (hA : A.Nonempty) (f : G → ℝ) (hf0 : ∀ a, 0 ≤ f a) (hf1 : ∀ a, f a ≤ 1)
    {k m : ℕ} (hk : 1 ≤ k) (hm : 1 ≤ m) :
    let Ak := Fintype.piFinset (fun _ : Fin k => A)
    let μ := (∑ a ∈ A, f a) / A.card
    (∑ t ∈ Ak, ((∑ i : Fin k, f (t i)) / k - μ) ^ (2 * m)) / (Ak.card : ℝ) ≤
      2 * (4 * Real.exp 1 * m / k) ^ m * μ := by
  intro Ak μ
  have hAc : (0 : ℝ) < A.card := Nat.cast_pos.mpr hA.card_pos
  have hAk_card : (Ak.card : ℝ) = (A.card : ℝ) ^ k := by simp [Ak]
  have hAk_ne : Ak.Nonempty := card_pos.mp (by simp [Ak, pow_pos hA.card_pos])
  have hAk_pos : (0 : ℝ) < Ak.card := Nat.cast_pos.mpr hAk_ne.card_pos
  have hk_pos : (0 : ℝ) < k := Nat.cast_pos.mpr (by omega)
  have havg_coord (i : Fin k) : (∑ t' ∈ Ak, f (t' i)) / Ak.card = μ := by
    have hsum : ∑ t' ∈ Ak, f (t' i) = (A.card : ℝ) ^ (k - 1) * ∑ a ∈ A, f a := by
      have hp := (Fintype.prod_sum fun j : Fin k => fun a : G => if a ∈ A then (if j = i then f a else 1) else 0).symm
      have hrhs : ∏ j : Fin k, ∑ a : G, (if a ∈ A then (if j = i then f a else 1) else 0) =
          (A.card : ℝ) ^ (k - 1) * ∑ a ∈ A, f a := by
        rw [← mul_prod_erase _ _ (mem_univ i), mul_comm]
        congr 1
        · calc ∏ j ∈ univ.erase i, ∑ a : G, (if a ∈ A then (if j = i then f a else 1) else 0)
              = ∏ _j ∈ univ.erase i, (A.card : ℝ) := prod_congr rfl fun j hj => by simp [ne_of_mem_erase hj]
            _ = (A.card : ℝ) ^ (k - 1) := by simp [card_erase_of_mem]
        · simp [sum_ite_mem, univ_inter]
      rw [← hrhs, ← hp]; symm
      refine (sum_subset (subset_univ Ak) fun t _ ht => ?_).symm.trans (sum_congr rfl fun t ht => ?_)
      · have : ∃ j : Fin k, t j ∉ A := by by_contra hall; push Not at hall; exact ht (Fintype.mem_piFinset.mpr hall)
        obtain ⟨j, hj⟩ := this; exact prod_eq_zero (mem_univ j) (if_neg hj)
      · rw [prod_eq_single i (fun j _ hj => by simp [Fintype.mem_piFinset.mp ht j, hj]) (fun h => (h (mem_univ i)).elim)]
        simp [Fintype.mem_piFinset.mp ht i]
    rw [hsum, hAk_card, show (A.card : ℝ) ^ k = (A.card : ℝ) ^ (k - 1) * A.card by rw [← pow_succ, Nat.sub_add_cancel hk]]
    dsimp [μ]; field_simp [hAc.ne']
  have hsymm (t : Fin k → G) : (∑ i : Fin k, (f (t i) - μ)) ^ (2 * m) ≤
      (∑ t' ∈ Ak, (∑ i : Fin k, (f (t i) - f (t' i))) ^ (2 * m)) / Ak.card := by
    have hmean : ∑ i : Fin k, (f (t i) - μ) = (∑ t' ∈ Ak, ∑ i : Fin k, (f (t i) - f (t' i))) / Ak.card := by
      rw [sum_comm, sum_div]
      exact sum_congr rfl fun i _ => by
        rw [sum_sub_distrib, sum_const, nsmul_eq_mul, sub_div, mul_div_cancel_left₀ _ hAk_pos.ne', havg_coord i]
    rw [hmean]; exact avg_pow_even_le Ak hAk_ne _ m
  let sgn (b : Bool) : ℝ := if b then 1 else -1
  have hsign (σ : Fin k → Bool) :
      ∑ p ∈ Ak ×ˢ Ak, (∑ i : Fin k, (f (p.1 i) - f (p.2 i))) ^ (2 * m) =
      ∑ p ∈ Ak ×ˢ Ak, (∑ i : Fin k, sgn (σ i) * (f (p.1 i) - f (p.2 i))) ^ (2 * m) := by
    let sw (p : (Fin k → G) × (Fin k → G)) :=
      (fun i => if σ i then p.1 i else p.2 i, fun i => if σ i then p.2 i else p.1 i)
    have hmem : ∀ p ∈ Ak ×ˢ Ak, sw p ∈ Ak ×ˢ Ak := fun p hp => by
      obtain ⟨h1, h2⟩ := mem_product.mp hp
      refine mem_product.mpr ⟨Fintype.mem_piFinset.mpr fun i => ?_, Fintype.mem_piFinset.mpr fun i => ?_⟩
      · dsimp [sw]; split_ifs; exact Fintype.mem_piFinset.mp h1 i; exact Fintype.mem_piFinset.mp h2 i
      · dsimp [sw]; split_ifs; exact Fintype.mem_piFinset.mp h2 i; exact Fintype.mem_piFinset.mp h1 i
    have hinv (p) : sw (sw p) = p := by ext i <;> (dsimp [sw]; cases σ i <;> rfl)
    refine sum_bij (fun p _ => sw p) hmem (fun _ _ _ _ h => by simpa [hinv] using congrArg sw h)
      (fun p hp => ⟨sw p, hmem p hp, hinv p⟩) fun p _ => by
        congr 1; exact sum_congr rfl fun i _ => by dsimp [sw, sgn]; cases σ i <;> simp [neg_sub]
  have h1 : ∑ t ∈ Ak, (∑ i : Fin k, (f (t i) - μ)) ^ (2 * m) ≤
      (∑ p ∈ Ak ×ˢ Ak, (∑ i : Fin k, (f (p.1 i) - f (p.2 i))) ^ (2 * m)) / Ak.card := by
    rw [sum_product, sum_div]; exact sum_le_sum fun t _ => hsymm t
  have h2 : ∑ p ∈ Ak ×ˢ Ak, (∑ i : Fin k, (f (p.1 i) - f (p.2 i))) ^ (2 * m) ≤
      2 * (2 * Real.exp 1 * m) ^ m * (2 * k : ℝ) ^ (m - 1) *
        ∑ p ∈ Ak ×ˢ Ak, ∑ i : Fin k, (f (p.1 i) + f (p.2 i)) := by
    have havg : ∑ p ∈ Ak ×ˢ Ak, (∑ i : Fin k, (f (p.1 i) - f (p.2 i))) ^ (2 * m) =
        ∑ p ∈ Ak ×ˢ Ak, (∑ σ : Fin k → Bool, (∑ i, sgn (σ i) * (f (p.1 i) - f (p.2 i))) ^ (2 * m)) / (2 ^ k : ℝ) := by
      rw [← sum_div, sum_comm]; simp_rw [← hsign, sum_const, card_univ, Fintype.card_fun, Fintype.card_bool,
        Fintype.card_fin, nsmul_eq_mul, Nat.cast_pow, Nat.cast_ofNat, mul_div_cancel_left₀ _ (by positivity : (2 ^ k : ℝ) ≠ 0)]
    rw [havg, mul_sum]
    refine sum_le_sum fun p _ => (rademacher_even_moment (fun i => f (p.1 i) - f (p.2 i)) hm).trans ?_
    rw [mul_assoc (2 * (2 * Real.exp 1 * m) ^ m)]
    refine mul_le_mul_of_nonneg_left ?_ (by positivity)
    set S := ∑ i : Fin k, (f (p.1 i) + f (p.2 i))
    have hsq : ∑ i : Fin k, (f (p.1 i) - f (p.2 i)) ^ 2 ≤ S :=
      sum_le_sum fun i _ => by nlinarith [hf0 (p.1 i), hf1 (p.1 i), hf0 (p.2 i), hf1 (p.2 i)]
    have hS_le : S ≤ 2 * k := (sum_le_sum (g := fun _ => (2 : ℝ)) fun i _ => by linarith [hf1 (p.1 i), hf1 (p.2 i)]).trans (by simp [mul_comm])
    calc (∑ i : Fin k, (f (p.1 i) - f (p.2 i)) ^ 2) ^ m
        ≤ S ^ m := pow_le_pow_left₀ (sum_nonneg fun _ _ => sq_nonneg _) hsq m
      _ = S ^ (m - 1) * S := by rw [← pow_succ, Nat.sub_add_cancel hm]
      _ ≤ (2 * k : ℝ) ^ (m - 1) * S := mul_le_mul_of_nonneg_right
          (pow_le_pow_left₀ (sum_nonneg fun _ _ => add_nonneg (hf0 _) (hf0 _)) hS_le _)
          (sum_nonneg fun _ _ => add_nonneg (hf0 _) (hf0 _))
  have hsum_Ak : ∑ t ∈ Ak, ∑ i : Fin k, f (t i) = k * μ * Ak.card := by
    rw [sum_comm]; simp_rw [show ∀ i : Fin k, ∑ t ∈ Ak, f (t i) = μ * Ak.card from fun i =>
      (div_eq_iff hAk_pos.ne').mp (havg_coord i)]
    simp; ring
  have h4 : ∑ p ∈ Ak ×ˢ Ak, ∑ i : Fin k, (f (p.1 i) + f (p.2 i)) = 2 * k * μ * (Ak.card : ℝ) ^ 2 := by
    rw [sum_product]; simp_rw [sum_add_distrib, sum_const, nsmul_eq_mul, hsum_Ak]
    rw [← mul_sum, hsum_Ak]; ring
  have hrew (t : Fin k → G) : ((∑ i : Fin k, f (t i)) / k - μ) ^ (2 * m) =
      (∑ i : Fin k, (f (t i) - μ)) ^ (2 * m) / (k : ℝ) ^ (2 * m) := by
    rw [← div_pow]; congr 1
    rw [sum_sub_distrib, sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul, sub_div, mul_div_cancel_left₀ _ hk_pos.ne']
  simp_rw [hrew]; rw [← sum_div, div_right_comm]
  have htot : (∑ t ∈ Ak, (∑ i : Fin k, (f (t i) - μ)) ^ (2 * m)) / Ak.card ≤ 2 * (4 * Real.exp 1 * m * k) ^ m * μ := by
    calc (∑ t ∈ Ak, (∑ i : Fin k, (f (t i) - μ)) ^ (2 * m)) / Ak.card
        ≤ (∑ p ∈ Ak ×ˢ Ak, (∑ i : Fin k, (f (p.1 i) - f (p.2 i))) ^ (2 * m)) / (Ak.card : ℝ) ^ 2 := by
          rw [sq, ← div_div]; exact div_le_div_of_nonneg_right h1 hAk_pos.le
      _ ≤ 2 * (2 * Real.exp 1 * m) ^ m * (2 * k : ℝ) ^ (m - 1) * (2 * k * μ) := by
          rw [div_le_iff₀ (sq_pos_of_pos hAk_pos)]; exact h2.trans_eq (by rw [h4]; ring)
      _ = 2 * (4 * Real.exp 1 * m * k) ^ m * μ := by
          have hp : (2 * k : ℝ) ^ (m - 1) * (2 * k) = (2 * k : ℝ) ^ m := by rw [← pow_succ, Nat.sub_add_cancel hm]
          have hm' : (2 * Real.exp 1 * m) ^ m * (2 * k : ℝ) ^ m = (4 * Real.exp 1 * m * k) ^ m := by rw [← mul_pow]; congr 1; ring
          linear_combination 2 * (2 * Real.exp 1 * m) ^ m * μ * hp + 2 * μ * hm'
  calc _ ≤ (2 * (4 * Real.exp 1 * m * k) ^ m * μ) / (k : ℝ) ^ (2 * m) := by gcongr
    _ = 2 * (4 * Real.exp 1 * m / k) ^ m * μ := by
        rw [div_pow, mul_pow, show (k : ℝ) ^ (2 * m) = (k : ℝ) ^ m * (k : ℝ) ^ m by rw [← pow_add, ← two_mul]]
        field_simp [hk_pos.ne']

noncomputable def almostPeriodSamples {G : Type*} (B C : Finset G) (ε : ℝ) (r : ℕ) : ℕ :=
  ⌈64 * (⌈1 + Real.log (min 1 ((C.card : ℝ) / B.card))⁻¹⌉₊ : ℕ) /
    (((ε / r) / Real.exp 1) / 2) ^ 2⌉₊

private theorem asymmetric_sampling {G : Type*} [Fintype G] [DecidableEq G] [AddCommGroup G]
    (A B C S : Finset G) (hA : A.Nonempty) (hB : B.Nonempty) (hC : C.Nonempty)
    (hS : S.Nonempty) {ε K : ℝ} (hε : 0 < ε) (hK : 0 < K)
    (hsmall : ((A + S).card : ℝ) ≤ K * A.card) {r : ℕ} (hr : r ≠ 0) :
    ∃ (T : Finset G) (z : G), T ⊆ S ∧ z ∈ T ∧
      (S.card : ℝ) / (2 * K ^ (almostPeriodSamples B C ε r)) ≤ T.card ∧
      let F : G → ℝ := massConv (massConv (uniformMass A) (fun x => if x ∈ B then 1 else 0)) (uniformMass C)
      ∀ x, |smoothMass (uniformMass (-z +ᵥ T)) F r x - F x| ≤ ε := by
  classical
  let indB (x : G) : ℝ := if x ∈ B then 1 else 0
  let g (y : G) : ℝ := massConv (uniformMass A) indB y
  let F (x : G) : ℝ := massConv g (uniformMass C) x
  let q : ℝ := min 1 ((C.card : ℝ) / B.card)
  let m : ℕ := ⌈1 + Real.log q⁻¹⌉₊
  let k : ℕ := almostPeriodSamples B C ε r
  have hAc : (0 : ℝ) < A.card := Nat.cast_pos.mpr hA.card_pos
  have hBc : (0 : ℝ) < B.card := Nat.cast_pos.mpr hB.card_pos
  have hCc : (0 : ℝ) < C.card := Nat.cast_pos.mpr hC.card_pos
  have hSc : (0 : ℝ) < S.card := Nat.cast_pos.mpr hS.card_pos
  have hrp : (0 : ℝ) < r := Nat.cast_pos.mpr (Nat.pos_of_ne_zero hr)
  have hq_pos : 0 < q := lt_min one_pos (by positivity)
  have hm_ge1 : 1 ≤ m := Nat.one_le_iff_ne_zero.mpr (Nat.ceil_pos.mpr (by
    linarith [Real.log_nonneg ((one_le_inv₀ hq_pos).mpr (min_le_left _ _))])).ne'
  have hk_ge : 256 * Real.exp 1 ^ 2 * m / (ε / r) ^ 2 ≤ k :=
    (le_of_eq (by field_simp; ring)).trans (Nat.le_ceil (64 * (m : ℝ) / (((ε / r) / Real.exp 1) / 2) ^ 2))
  have hk_pos : (0 : ℝ) < k := lt_of_lt_of_le (by positivity) hk_ge
  have hk_ge1 : 1 ≤ k := Nat.one_le_iff_ne_zero.mpr (by intro h; simp [h] at hk_pos)
  have hBC_le : (B.card : ℝ) / C.card ≤ Real.exp ((m : ℝ) - 1) := by
    have hinv : (B.card : ℝ) / C.card ≤ q⁻¹ := by
      rw [← inv_div]; exact inv_anti₀ hq_pos (min_le_right _ _)
    exact hinv.trans (by rw [← Real.exp_log (inv_pos.mpr hq_pos)]; exact Real.exp_le_exp.mpr (by linarith [Nat.le_ceil (1 + Real.log q⁻¹)]))
  let Ak := Fintype.piFinset (fun _ : Fin k => A)
  have hAk_ne : Ak.Nonempty := card_pos.mp (by simp [Ak, pow_pos hA.card_pos])
  have hAk_pos : (0 : ℝ) < Ak.card := Nat.cast_pos.mpr hAk_ne.card_pos
  have hAk_card : (Ak.card : ℝ) = (A.card : ℝ) ^ k := by simp [Ak]
  let gt (t : Fin k → G) (y : G) : ℝ := (∑ i : Fin k, indB (y - t i)) / k
  let Ft (t : Fin k → G) (x : G) : ℝ := massConv (gt t) (uniformMass C) x
  have hg_eq (y : G) : g y = (∑ a ∈ A, indB (y - a)) / A.card := by
    change ∑ z, uniformMass A (y - z) * indB z = _
    rw [← Fintype.sum_equiv (Equiv.subLeft y) (fun a => uniformMass A a * indB (y - a))
      (fun z => uniformMass A (y - z) * indB z) fun a => by simp [Equiv.subLeft_apply]]
    simp only [uniformMass, ite_mul, zero_mul, sum_ite_mem, univ_inter, ← mul_sum, div_eq_inv_mul]
  have hg_sum : ∑ y : G, g y = B.card := by
    simp_rw [hg_eq, ← sum_div]; rw [sum_comm]
    have hs (a : G) : ∑ y : G, indB (y - a) = B.card := by
      rw [Fintype.sum_equiv (Equiv.subRight a) (fun y => indB (y - a)) indB fun _ => rfl]; simp [indB]
    simp [hs, hAc.ne']
  let M (t : Fin k → G) : ℝ := (∑ y : G, (gt t y - g y) ^ (2 * m)) / C.card
  have hM_avg : (∑ t ∈ Ak, M t) / Ak.card ≤ (ε / (2 * r)) ^ (2 * m) / 2 := by
    have h1 : (∑ t ∈ Ak, ∑ y : G, (gt t y - g y) ^ (2 * m)) / Ak.card ≤ 2 * (4 * Real.exp 1 * m / k) ^ m * B.card := by
      rw [sum_comm, sum_div, ← hg_sum, mul_sum]
      refine sum_le_sum fun y _ => by
        simpa only [gt, hg_eq] using empirical_indicator_moment A hA (fun a => indB (y - a))
          (fun _ => by dsimp [indB]; split_ifs <;> norm_num) (fun _ => by dsimp [indB]; split_ifs <;> norm_num) hk_ge1 hm_ge1
    have h2 : (∑ t ∈ Ak, M t) / Ak.card ≤ 2 * (4 * Real.exp 1 * m / k) ^ m * ((B.card : ℝ) / C.card) := by
      simp only [M, ← sum_div]; rw [div_right_comm]
      exact (div_le_div_of_nonneg_right h1 hCc.le).trans_eq (by ring)
    refine h2.trans ?_
    have he1 : (4 : ℝ) ≤ 2 * Real.exp 1 := by linarith [Real.add_one_le_exp (1 : ℝ)]
    have hcoef : 4 * ((B.card : ℝ) / C.card) ≤ (2 * Real.exp 1) ^ m := by
      calc 4 * ((B.card : ℝ) / C.card) ≤ 2 * Real.exp 1 * Real.exp ((m : ℝ) - 1) :=
            mul_le_mul he1 hBC_le (by positivity) (by positivity)
        _ = 2 * Real.exp 1 ^ m := by rw [mul_assoc, ← Real.exp_add, show 1 + ((m : ℝ) - 1) = m by ring, ← Real.exp_nat_mul, mul_one]
        _ ≤ 2 ^ m * Real.exp 1 ^ m := by gcongr; exact le_self_pow₀ (by norm_num) (by omega)
        _ = (2 * Real.exp 1) ^ m := (mul_pow _ _ _).symm
    have hbase : 8 * Real.exp 1 ^ 2 * m / k ≤ (ε / (2 * r)) ^ 2 := by
      rw [div_le_iff₀ hk_pos]
      nlinarith [(div_le_iff₀ (by positivity : 0 < (ε / r) ^ 2)).mp hk_ge, show (ε / (2 * r)) ^ 2 = (ε / r) ^ 2 / 4 by ring]
    have hf : 2 * (2 * (4 * Real.exp 1 * m / k) ^ m * ((B.card : ℝ) / C.card)) ≤ ((ε / (2 * r)) ^ 2) ^ m :=
      calc _ = (4 * Real.exp 1 * m / k) ^ m * (4 * ((B.card : ℝ) / C.card)) := by ring
        _ ≤ (4 * Real.exp 1 * m / k) ^ m * (2 * Real.exp 1) ^ m := by gcongr
        _ = (8 * Real.exp 1 ^ 2 * m / k) ^ m := by rw [← mul_pow]; congr 1; ring
        _ ≤ _ := pow_le_pow_left₀ (by positivity) hbase m
    rw [pow_mul]; linarith
  let Good := Ak.filter (fun t => M t ≤ (ε / (2 * r)) ^ (2 * m))
  have hGood_card : (Ak.card : ℝ) / 2 ≤ Good.card := by
    let Bad := Ak \ Good
    have hBad : (Bad.card : ℝ) * (ε / (2 * r)) ^ (2 * m) ≤ ∑ t ∈ Ak, M t := by
      calc _ = ∑ _t ∈ Bad, (ε / (2 * r)) ^ (2 * m) := by simp
        _ ≤ ∑ t ∈ Bad, M t := sum_le_sum fun t ht => by
            have ⟨h1, h2⟩ := mem_sdiff.mp ht; by_contra hlt; push Not at hlt; exact h2 (mem_filter.mpr ⟨h1, hlt.le⟩)
        _ ≤ ∑ t ∈ Ak, M t := sum_le_sum_of_subset_of_nonneg sdiff_subset fun _ _ _ =>
            div_nonneg (sum_nonneg fun _ _ => (even_two_mul m).pow_nonneg _) hCc.le
    have hsum_le : ∑ t ∈ Ak, M t ≤ (Ak.card : ℝ) * ((ε / (2 * r)) ^ (2 * m) / 2) :=
      ((div_le_iff₀ hAk_pos).mp hM_avg).trans_eq (mul_comm _ _)
    have hp : 0 < (ε / (2 * r)) ^ (2 * m) := by positivity
    have hpart : (Good.card : ℝ) + Bad.card = Ak.card := by
      have h : Bad.card + Good.card = Ak.card := card_sdiff_add_card_eq_card (filter_subset _ Ak)
      exact_mod_cast (by omega : Good.card + Bad.card = Ak.card)
    nlinarith
  have hGood_pt (t : Fin k → G) (ht : t ∈ Good) (x : G) : |Ft t x - F x| ≤ ε / (2 * r) := by
    have hdiff : Ft t x - F x = (∑ c ∈ C, (gt t (x - c) - g (x - c))) / C.card := by
      simp only [Ft, F, massConv, uniformMass, mul_ite, mul_zero, sum_ite_mem, univ_inter,
        ← sum_sub_distrib, ← sub_mul, ← sum_mul, div_eq_mul_inv]
    have hpow : |Ft t x - F x| ^ (2 * m) ≤ (ε / (2 * r)) ^ (2 * m) := by
      rw [(even_two_mul m).pow_abs, hdiff]
      refine ((avg_pow_even_le C hC _ m).trans ?_).trans (mem_filter.mp ht).2
      refine div_le_div_of_nonneg_right ((sum_le_univ_sum_of_nonneg fun _ =>
        (even_two_mul m).pow_nonneg _).trans_eq (Fintype.sum_equiv (Equiv.subLeft x) _ _ fun _ => rfl)) hCc.le
    by_contra hlt; push Not at hlt
    linarith [pow_lt_pow_left₀ hlt (by positivity) (by omega : 2 * m ≠ 0)]
  let ASk := Fintype.piFinset (fun _ : Fin k => A + S)
  let fib (u : Fin k → G) := S.filter (fun s => (fun i => u i - s) ∈ Good)
  have hfib_sum : ∑ u ∈ ASk, (fib u).card = Good.card * S.card := by
    rw [← card_product, ← card_sigma]
    symm
    refine card_bij (fun p _ => ⟨fun i => p.1 i + p.2, p.2⟩) (fun p hp => by
        obtain ⟨h1, h2⟩ := mem_product.mp hp
        exact mem_sigma.mpr ⟨Fintype.mem_piFinset.mpr fun i => add_mem_add (Fintype.mem_piFinset.mp (filter_subset _ Ak h1) i) h2,
          mem_filter.mpr ⟨h2, by simpa using h1⟩⟩)
      (fun p₁ _ p₂ _ h => by
        have h2 : p₁.2 = p₂.2 := congrArg Sigma.snd h
        have h1 : (fun i => p₁.1 i + p₁.2) = fun i => p₂.1 i + p₂.2 := congrArg Sigma.fst h
        exact Prod.ext (funext fun i => add_right_cancel (b := p₂.2) (by simpa [h2] using congrFun h1 i)) h2)
      (fun q hq => by
        obtain ⟨hsS, hg⟩ := mem_filter.mp (mem_sigma.mp hq).2
        exact ⟨(fun i => q.1 i - q.2, q.2), mem_product.mpr ⟨hg, hsS⟩, by ext <;> simp⟩)
  obtain ⟨u, _, hmax⟩ := exists_max_image ASk (fun u => ((fib u).card : ℝ))
    (card_pos.mp (by simp [ASk, pow_pos (hA.add hS).card_pos]))
  let T := fib u
  have hT_size : (S.card : ℝ) / (2 * K ^ k) ≤ T.card := by
    have h1 : (Good.card : ℝ) * S.card ≤ ASk.card * T.card := by
      have hs : ∑ v ∈ ASk, ((fib v).card : ℝ) = Good.card * S.card := by exact_mod_cast hfib_sum
      exact hs.symm.trans_le ((sum_le_sum fun v hv => hmax v hv).trans_eq (by simp [T]))
    have hASk_le : (ASk.card : ℝ) ≤ K ^ k * Ak.card := by
      rw [hAk_card, show (ASk.card : ℝ) = ((A + S).card : ℝ) ^ k by simp [ASk], ← mul_pow]
      exact pow_le_pow_left₀ (Nat.cast_nonneg _) hsmall k
    rw [div_le_iff₀ (by positivity)]
    have h2 : (Ak.card : ℝ) / 2 * S.card ≤ (K ^ k * Ak.card) * T.card :=
      ((mul_le_mul_of_nonneg_right hGood_card hSc.le).trans h1).trans (mul_le_mul_of_nonneg_right hASk_le (Nat.cast_nonneg _))
    exact le_of_mul_le_mul_left (by linarith : Ak.card * S.card ≤ Ak.card * (T.card * (2 * K ^ k))) hAk_pos
  obtain ⟨z, hz⟩ := card_pos.mp (Nat.cast_pos.mp (lt_of_lt_of_le (by positivity) hT_size))
  refine ⟨T, z, filter_subset _ S, hz, hT_size, ?_⟩
  have hshift (y : G) (hy : y ∈ -z +ᵥ T) (x : G) : |F (x - y) - F x| ≤ ε / r := by
    obtain ⟨s, hs, rfl⟩ := mem_vadd_finset.mp hy
    have hFrel (w : G) : Ft (fun i => u i - s) w = Ft (fun i => u i - z) (w + (s - z)) := by
      refine sum_congr rfl fun c _ => ?_; congr 1; dsimp [gt]; congr 1
      exact sum_congr rfl fun i _ => by congr 1; abel
    have h1 := hGood_pt _ (mem_filter.mp hs).2 (x - (-z +ᵥ s))
    rw [hFrel, show x - (-z +ᵥ s) + (s - z) = x by simp [vadd_eq_add]; abel, abs_sub_comm] at h1
    linarith [abs_sub_le (F (x - (-z +ᵥ s))) (Ft (fun i => u i - z) x) (F x), hGood_pt _ (mem_filter.mp hz).2 x,
      show ε / (2 * r) + ε / (2 * r) = ε / r by ring]
  have hind (j : ℕ) : ∀ x : G, |smoothMass (uniformMass (-z +ᵥ T)) F j x - F x| ≤ j * (ε / r) := by
    induction j with
    | zero => intro x; simp [smoothMass]
    | succ j ih =>
      intro x; let X := -z +ᵥ T
      have hX_ne : X.Nonempty := ⟨0, mem_vadd_finset.mpr ⟨z, hz, by simp⟩⟩
      have hsum1 : ∑ y : G, uniformMass X y = 1 := by simp [uniformMass, hX_ne.card_ne_zero]
      have hsplit : smoothMass (uniformMass X) F (j + 1) x - F x =
          ∑ y : G, uniformMass X y * ((smoothMass (uniformMass X) F j (x - y) - F (x - y)) + (F (x - y) - F x)) := by
        change (∑ y : G, uniformMass X (x - y) * smoothMass (uniformMass X) F j y) - F x = _
        rw [Fintype.sum_equiv (Equiv.subLeft x) _ (fun y => uniformMass X y * smoothMass (uniformMass X) F j (x - y))
          (fun y => by simp [Equiv.subLeft_apply])]
        conv_lhs => rw [show F x = ∑ y : G, uniformMass X y * F x by rw [← sum_mul, hsum1, one_mul]]
        rw [← sum_sub_distrib]; exact sum_congr rfl fun _ _ => by ring
      rw [hsplit]
      calc |∑ y : G, _| ≤ ∑ y : G, |_| := abs_sum_le_sum_abs _ _
        _ ≤ ∑ y : G, uniformMass X y * ((j : ℝ) * (ε / r) + ε / r) := sum_le_sum fun y _ => by
            by_cases hy : y ∈ X
            · have hu : 0 ≤ uniformMass X y := by simp [uniformMass, hy]
              rw [abs_mul, abs_of_nonneg hu]
              exact mul_le_mul_of_nonneg_left ((abs_add_le _ _).trans (add_le_add (ih (x - y)) (hshift y hy x))) hu
            · simp [uniformMass, hy]
        _ = ((j + 1 : ℕ) : ℝ) * (ε / r) := by rw [← sum_mul, hsum1, one_mul]; push_cast; ring
  exact fun x => (hind r x).trans_eq (mul_div_cancel₀ _ hrp.ne')

private noncomputable def toAddCharacter {G : Type*} [Fintype G] [AddCommGroup G]
    (ψ : AddChar G ℂ) : AddCharacter G := by
  let e := AddCircle.homeomorphCircle (by norm_num : (1 : ℝ) ≠ 0)
  have he (u : AddCircle (1 : ℝ)) : e u = AddCircle.toCircle u := AddCircle.homeomorphCircle_apply _ u
  exact
    { toFun := fun x => e.symm ((AddChar.circleEquivComplex.symm ψ) x)
      map_zero' := e.injective (by rw [e.apply_symm_apply, he, AddCircle.toCircle_zero, AddChar.map_zero_eq_one])
      map_add' := fun x y => e.injective (by
        rw [e.apply_symm_apply, he, AddCircle.toCircle_add, ← he, ← he, e.apply_symm_apply, e.apply_symm_apply, AddChar.map_add_eq_mul]) }

private lemma norm_one_sub_char_le {G : Type*} [Fintype G] [AddCommGroup G] (ψ : AddChar G ℂ) (x : G) :
    ‖1 - ψ x‖ ≤ 2 * Real.pi * ‖toAddCharacter ψ x‖ := by
  let a := BohrSet.phase (toAddCharacter ψ x)
  have hψ : ψ x = Complex.exp (((2 * Real.pi * a : ℝ) : ℂ) * Complex.I) := by
    have h1 : (AddCircle.toCircle (toAddCharacter ψ x) : ℂ) = ψ x := by
      have : AddCircle.toCircle (toAddCharacter ψ x) = (AddChar.circleEquivComplex.symm ψ) x := by
        rw [← AddCircle.homeomorphCircle_apply (by norm_num : (1 : ℝ) ≠ 0)]; simp [toAddCharacter]
      rw [this]; exact DFunLike.congr_fun (AddChar.circleEquivComplex.apply_symm_apply ψ) x
    rw [← h1, show toAddCharacter ψ x = (a : AddCircle (1 : ℝ)) from (BohrSet.coe_phase _).symm]
    simp only [AddCircle.toCircle_apply_mk, Circle.coe_exp]; congr 1; push_cast; field_simp
  rw [hψ, BohrSet.norm_eq_abs_phase]
  have hsq : ‖(1 : ℂ) - Complex.exp (((2 * Real.pi * a : ℝ) : ℂ) * Complex.I)‖ ^ 2 ≤ (2 * Real.pi * |a|) ^ 2 := by
    set θ := 2 * Real.pi * a
    rw [Complex.sq_norm, Complex.normSq_apply]
    simp only [Complex.sub_re, Complex.one_re, Complex.exp_ofReal_mul_I_re,
      Complex.sub_im, Complex.one_im, Complex.exp_ofReal_mul_I_im, zero_sub]
    have hcos := Real.cos_two_mul (θ / 2); rw [show 2 * (θ / 2) = θ by ring] at hcos
    have hs : Real.sin (θ / 2) ^ 2 ≤ (θ / 2) ^ 2 := by
      simpa [sq_abs] using pow_le_pow_left₀ (abs_nonneg _) (Real.abs_sin_le_abs (x := θ / 2)) 2
    have hth : (2 * Real.pi * |a|) ^ 2 = θ ^ 2 := by simp only [θ, mul_pow, sq_abs]
    rw [hth]; nlinarith [Real.sin_sq_add_cos_sq θ, Real.sin_sq_add_cos_sq (θ / 2)]
  exact le_of_sq_le_sq hsq (by positivity)

private def LocalDissoc {G : Type*} [AddCommGroup G] (B' : Finset G) (Δ : Finset (AddChar G ℂ)) : Prop :=
  ∀ S ⊆ Δ, S.Nonempty → ∀ U ⊆ S, ‖∑ y ∈ B', ((∑ γ ∈ U, γ) - ∑ γ ∈ S \ U, γ) y‖ ≤ (B'.card : ℝ) / 2

private lemma local_chang_card_bound {G : Type*} [Fintype G] [DecidableEq G] [AddCommGroup G]
    (X B' Bplus : Finset G) (hX : X.Nonempty) (hB' : B'.Nonempty) (Δ : Finset (AddChar G ℂ))
    (hspec : ∀ γ ∈ Δ, (X.card : ℝ) / 2 ≤ ‖∑ x ∈ X, γ x‖) (hdissoc : LocalDissoc B' Δ)
    (hcov : ∀ x ∈ X, ∀ t : Fin (2 * Δ.card) → G, (∀ i, t i ∈ B') → x - ∑ i, t i ∈ Bplus) :
    Real.exp ((Δ.card : ℝ) / 8) ≤ 2 * (Bplus.card : ℝ) / X.card := by
  classical
  let r := 2 * Δ.card
  let B'r := Fintype.piFinset (fun _ : Fin r => B')
  have hB'c : (0 : ℝ) < B'.card := Nat.cast_pos.mpr hB'.card_pos
  have hXc : (0 : ℝ) < X.card := Nat.cast_pos.mpr hX.card_pos
  have hB'r_card : (B'r.card : ℝ) = (B'.card : ℝ) ^ r := by simp [B'r]
  have hB'r_pos : (0 : ℝ) < B'r.card := by rw [hB'r_card]; positivity
  let h (x : G) : ℝ := (∑ t ∈ B'r, if x - ∑ i, t i ∈ Bplus then (1 : ℝ) else 0) / B'r.card
  have hh_nn (x : G) : 0 ≤ h x := div_nonneg (sum_nonneg fun _ _ => by split_ifs <;> norm_num) hB'r_pos.le
  have hh_one (x : G) (hx : x ∈ X) : h x = 1 := by
    simp only [h]
    rw [sum_congr rfl fun t ht => if_pos (hcov x hx t fun i => Fintype.mem_piFinset.mp ht i),
      sum_const, nsmul_eq_mul, mul_one, div_self hB'r_pos.ne']
  have hh_char (χ : AddChar G ℂ) : ∑ x : G, (h x : ℂ) * χ x =
      (∑ z ∈ Bplus, χ z) * ((∑ y ∈ B', χ y) / (B'.card : ℂ)) ^ r := by
    have h1 (x : G) : (h x : ℂ) * χ x = (∑ t ∈ B'r, (if x - ∑ i, t i ∈ Bplus then (1 : ℂ) else 0) * χ x) / (B'r.card : ℂ) := by
      simp only [h, Complex.ofReal_div, Complex.ofReal_sum, div_mul_eq_mul_div, sum_mul]
      congr 1; exact sum_congr rfl fun _ _ => by split_ifs <;> simp
    simp_rw [h1, ← sum_div]; rw [sum_comm]
    have hin (t : Fin r → G) : ∑ x : G, (if x - ∑ i, t i ∈ Bplus then (1 : ℂ) else 0) * χ x =
        (∑ z ∈ Bplus, χ z) * ∏ i : Fin r, χ (t i) := by
      rw [Fintype.sum_equiv (Equiv.subRight (∑ i, t i)) _
        (fun z => (if z ∈ Bplus then (1 : ℂ) else 0) * χ (z + ∑ i, t i))
        fun x => by simp [Equiv.subRight_apply, sub_add_cancel]]
      have hχs (s : Finset (Fin r)) : χ (∑ i ∈ s, t i) = ∏ i ∈ s, χ (t i) := by
        induction s using Finset.induction <;> simp [*, AddChar.map_add_eq_mul]
      simp only [ite_mul, one_mul, zero_mul, sum_ite_mem, univ_inter, AddChar.map_add_eq_mul, hχs, ← sum_mul]
    simp_rw [hin]; rw [← mul_sum]
    have hprod : ∑ t ∈ B'r, ∏ i : Fin r, χ (t i) = (∑ y ∈ B', χ y) ^ r := by
      have hp := (Fintype.prod_sum (fun _ : Fin r => fun y : G => if y ∈ B' then χ y else 0)).symm
      simp only [prod_const, card_univ, Fintype.card_fin, sum_ite_mem, univ_inter] at hp
      rw [← hp]; symm
      refine (sum_subset (subset_univ B'r) fun t _ ht => ?_).symm.trans (sum_congr rfl fun t ht =>
        prod_congr rfl fun i _ => if_pos (Fintype.mem_piFinset.mp ht i))
      have : ∃ i : Fin r, t i ∉ B' := by by_contra hall; push Not at hall; exact ht (Fintype.mem_piFinset.mpr hall)
      obtain ⟨i, hi⟩ := this; exact prod_eq_zero (mem_univ i) (if_neg hi)
    rw [hprod, show (B'r.card : ℂ) = (B'.card : ℂ) ^ r by exact_mod_cast hB'r_card, mul_div_assoc, div_pow]
  let θ (γ : AddChar G ℂ) : ℂ := let s := ∑ x ∈ X, γ x; if s = 0 then 1 else starRingEnd ℂ s / (‖s‖ : ℂ)
  have hθ_norm (γ : AddChar G ℂ) : ‖θ γ‖ = 1 := by
    dsimp [θ]; split_ifs with hs
    · simp
    · rw [norm_div, Complex.norm_conj, Complex.norm_real, Real.norm_eq_abs,
        abs_of_pos (norm_pos_iff.mpr hs), div_self (norm_ne_zero_iff.mpr hs)]
  have hθ_sum (γ : AddChar G ℂ) (hγ : γ ∈ Δ) : (X.card : ℝ) / 2 ≤ ∑ x ∈ X, (θ γ * γ x).re := by
    have hs : ∑ x ∈ X, γ x ≠ 0 := fun h0 => by linarith [hspec γ hγ, h0 ▸ norm_zero (E := ℂ)]
    have heq : ∑ x ∈ X, (θ γ * γ x).re = ‖∑ x ∈ X, γ x‖ := by
      rw [← Complex.re_sum, ← mul_sum]
      simp only [θ, if_neg hs, div_mul_eq_mul_div, Complex.conj_mul', sq]
      rw [mul_div_cancel_right₀ _ (Complex.ofReal_ne_zero.mpr (norm_ne_zero_iff.mpr hs)), Complex.ofReal_re]
    linarith [hspec γ hγ]
  let c := Real.cosh (1 / 2); let s := Real.sinh (1 / 2) / c
  have hc_pos : 0 < c := Real.cosh_pos _
  have hs_pos : 0 < s := div_pos (Real.sinh_pos_iff.mpr (by norm_num)) hc_pos
  have hs_lt1 : s < 1 := (div_lt_one hc_pos).mpr (by
    linarith [Real.exp_pos (-(1 / 2 : ℝ)), show Real.cosh (1 / 2) - Real.sinh (1 / 2) = Real.exp (-(1 / 2)) by rw [Real.cosh_eq, Real.sinh_eq]; ring])
  let R (x : G) : ℝ := ∏ γ ∈ Δ, (1 + s * (θ γ * γ x).re)
  have habs_re (γ : AddChar G ℂ) (x : G) : |(θ γ * γ x).re| ≤ 1 :=
    (Complex.abs_re_le_norm _).trans_eq (by rw [norm_mul, hθ_norm, AddChar.norm_apply, mul_one])
  have hR_nn (x : G) : 0 ≤ R x := prod_nonneg fun γ _ => by nlinarith [(abs_le.mp (habs_re γ x)).1]
  have hlb : (X.card : ℝ) * Real.exp ((Δ.card : ℝ) / 4) ≤ c ^ Δ.card * ∑ x : G, h x * R x := by
    have havg : (Δ.card : ℝ) / 4 ≤ (X.card : ℝ)⁻¹ * ∑ x ∈ X, (1 / 2 : ℝ) * ∑ γ ∈ Δ, (θ γ * γ x).re := by
      rw [le_inv_mul_iff₀ hXc, ← mul_sum, sum_comm]
      have := sum_le_sum hθ_sum; simp only [sum_const, nsmul_eq_mul] at this; linarith
    have hj := convexOn_exp.map_sum_le (t := X) (w := fun _ => (X.card : ℝ)⁻¹)
      (p := fun x => (1 / 2 : ℝ) * ∑ γ ∈ Δ, (θ γ * γ x).re) (fun _ _ => by positivity) (by simp [hX.card_ne_zero]) (fun _ _ => Set.mem_univ _)
    simp only [smul_eq_mul] at hj; rw [← mul_sum (s := X) (a := (X.card : ℝ)⁻¹), ← mul_sum (s := X) (a := (X.card : ℝ)⁻¹)] at hj
    have hjen : (X.card : ℝ) * Real.exp ((Δ.card : ℝ) / 4) ≤ ∑ x ∈ X, Real.exp ((1 / 2 : ℝ) * ∑ γ ∈ Δ, (θ γ * γ x).re) :=
      (le_inv_mul_iff₀ hXc).mp ((Real.exp_le_exp.mpr havg).trans hj)
    refine hjen.trans ((sum_le_sum fun x hx => ?_).trans ((mul_sum _ _ _).symm.trans_le
      (mul_le_mul_of_nonneg_left (sum_le_univ_sum_of_nonneg fun x => mul_nonneg (hh_nn x) (hR_nn x)) (pow_nonneg hc_pos.le _))))
    rw [hh_one x hx, one_mul, mul_sum, Real.exp_sum, ← prod_const, ← prod_mul_distrib]
    refine prod_le_prod (fun _ _ => (Real.exp_pos _).le) fun γ _ => ?_
    set u := (θ γ * γ x).re
    have ⟨h1, h2⟩ := abs_le.mp (habs_re γ x)
    have hc := convexOn_exp.2 (Set.mem_univ (1 / 2 : ℝ)) (Set.mem_univ (-(1 / 2 : ℝ)))
      (show 0 ≤ (1 + u) / 2 by linarith) (show 0 ≤ (1 - u) / 2 by linarith) (by ring)
    simp only [smul_eq_mul] at hc
    calc Real.exp (1 / 2 * u) = Real.exp ((1 + u) / 2 * (1 / 2) + (1 - u) / 2 * -(1 / 2)) := by ring_nf
      _ ≤ (1 + u) / 2 * Real.exp (1 / 2) + (1 - u) / 2 * Real.exp (-(1 / 2)) := hc
      _ = c * (1 + s * u) := by dsimp [c, s]; rw [Real.cosh_eq, Real.sinh_eq]; field_simp [hc_pos.ne']; ring
  let χs (S U : Finset (AddChar G ℂ)) : AddChar G ℂ := (∑ γ ∈ U, γ) - ∑ γ ∈ S \ U, γ
  let wt (S U : Finset (AddChar G ℂ)) : ℂ := ((s / 2 : ℝ) : ℂ) ^ S.card * (∏ γ ∈ U, θ γ) * ∏ γ ∈ S \ U, starRingEnd ℂ (θ γ)
  have hub : ∑ x : G, h x * R x ≤ 2 * (Bplus.card : ℝ) := by
    have hR_exp (x : G) : (R x : ℂ) = ∑ S ∈ Δ.powerset, ∑ U ∈ S.powerset, wt S U * χs S U x := by
      have hterm (γ : AddChar G ℂ) : ((1 + s * (θ γ * γ x).re : ℝ) : ℂ) =
          (((s / 2 : ℝ) : ℂ) * θ γ * γ x + ((s / 2 : ℝ) : ℂ) * starRingEnd ℂ (θ γ) * (-γ) x) + 1 := by
        push_cast; rw [Complex.re_eq_add_conj, map_mul, ← AddChar.map_neg_eq_conj, AddChar.neg_apply]; ring
      simp only [R, Complex.ofReal_prod, hterm]; rw [prod_add]
      refine sum_congr rfl fun S _ => ?_; simp only [prod_const_one, mul_one]; rw [prod_add]
      refine sum_congr rfl fun U hU => ?_
      have hcard : U.card + (S \ U).card = S.card := by rw [add_comm]; exact card_sdiff_add_card_eq_card (mem_powerset.mp hU)
      simp only [prod_mul_distrib, prod_const, wt, χs]
      have hneg : ∏ γ ∈ S \ U, (-γ) x = (∏ γ ∈ S \ U, γ x)⁻¹ := by
        rw [← prod_inv_distrib]; exact prod_congr rfl fun _ _ => by rw [AddChar.neg_apply, AddChar.map_neg_eq_inv]
      rw [sub_eq_add_neg, AddChar.add_apply, AddChar.sum_apply, AddChar.neg_apply, AddChar.map_neg_eq_inv,
        AddChar.sum_apply, ← hneg, ← hcard, pow_add]; ring
    have hsumC : ((∑ x : G, h x * R x : ℝ) : ℂ) = (Bplus.card : ℂ) +
        ∑ S ∈ Δ.powerset.erase ∅, ∑ U ∈ S.powerset, wt S U *
          ((∑ z ∈ Bplus, χs S U z) * ((∑ y ∈ B', χs S U y) / (B'.card : ℂ)) ^ r) := by
      simp only [Complex.ofReal_sum, Complex.ofReal_mul, hR_exp, mul_sum]; rw [sum_comm]
      rw [← add_sum_erase _ _ (empty_mem_powerset Δ)]
      congr 1
      · have h0 := hh_char 0; simp [wt, χs] at h0 ⊢
        rw [div_self (Nat.cast_ne_zero.mpr hB'.card_ne_zero : (B'.card : ℂ) ≠ 0), one_pow, mul_one] at h0; exact h0
      · refine sum_congr rfl fun S _ => ?_; rw [sum_comm]
        refine sum_congr rfl fun U _ => ?_
        rw [← hh_char (χs S U), mul_sum]; exact sum_congr rfl fun _ _ => by ring
    have hnorm : ‖((∑ x : G, h x * R x : ℝ) : ℂ)‖ ≤ 2 * (Bplus.card : ℝ) := by
      rw [hsumC]; refine (norm_add_le _ _).trans ?_; rw [Complex.norm_natCast]
      have h2 : ‖∑ S ∈ Δ.powerset.erase ∅, ∑ U ∈ S.powerset, wt S U *
          ((∑ z ∈ Bplus, χs S U z) * ((∑ y ∈ B', χs S U y) / (B'.card : ℂ)) ^ r)‖ ≤ Bplus.card := by
        refine (norm_sum_le _ _).trans ?_
        calc ∑ S ∈ Δ.powerset.erase ∅, ‖∑ U ∈ S.powerset, _‖
            ≤ ∑ S ∈ Δ.powerset.erase ∅, ∑ U ∈ S.powerset, (s / 2) ^ S.card * (Bplus.card : ℝ) * (1 / 2 : ℝ) ^ r := by
              refine sum_le_sum fun S hS => (norm_sum_le _ _).trans (sum_le_sum fun U hU => ?_)
              simp only [wt, norm_mul, norm_pow, Complex.norm_real, Real.norm_eq_abs, norm_prod, hθ_norm,
                Complex.norm_conj, prod_const_one, mul_one, norm_div, Complex.norm_natCast,
                abs_of_pos hs_pos, abs_of_pos (by norm_num : (0 : ℝ) < 2)]
              have hbp : ‖∑ z ∈ Bplus, χs S U z‖ ≤ Bplus.card := (norm_sum_le _ _).trans (by simp [AddChar.norm_apply])
              have hbd : ‖∑ y ∈ B', χs S U y‖ / B'.card ≤ 1 / 2 := (div_le_iff₀ hB'c).mpr (by
                simpa [div_eq_inv_mul, mul_comm] using hdissoc S (mem_powerset.mp (mem_of_mem_erase hS))
                  (nonempty_iff_ne_empty.mpr (ne_of_mem_erase hS)) U (mem_powerset.mp hU))
              rw [mul_assoc]
              exact mul_le_mul_of_nonneg_left (mul_le_mul hbp (pow_le_pow_left₀ (by positivity) hbd r) (by positivity) (Nat.cast_nonneg _)) (by positivity)
          _ ≤ ∑ S ∈ Δ.powerset, ∑ _U ∈ S.powerset, (s / 2) ^ S.card * (Bplus.card : ℝ) * (1 / 2 : ℝ) ^ r :=
              sum_le_sum_of_subset_of_nonneg (erase_subset _ _) fun _ _ _ => sum_nonneg fun _ _ => by positivity
          _ = (Bplus.card : ℝ) * ((1 + s) ^ Δ.card * (1 / 2 : ℝ) ^ r) := by
              have hin (S : Finset (AddChar G ℂ)) : ∑ _U ∈ S.powerset, (s / 2) ^ S.card * (Bplus.card : ℝ) * (1 / 2 : ℝ) ^ r =
                  s ^ S.card * ((Bplus.card : ℝ) * (1 / 2 : ℝ) ^ r) := by
                rw [sum_const, card_powerset, nsmul_eq_mul, Nat.cast_pow, Nat.cast_ofNat]
                have : (2 : ℝ) ^ S.card * (s / 2) ^ S.card = s ^ S.card := by rw [← mul_pow]; congr 1; ring
                linear_combination ((Bplus.card : ℝ) * (1 / 2 : ℝ) ^ r) * this
              rw [sum_congr rfl fun S _ => hin S, ← sum_mul]
              have hp : ∑ S ∈ Δ.powerset, s ^ S.card = (1 + s) ^ Δ.card := by
                simpa [prod_const, add_comm] using (Finset.prod_add (fun _ : AddChar G ℂ => s) (fun _ => (1 : ℝ)) Δ).symm
              rw [hp]; ring
          _ ≤ Bplus.card := by
              refine (mul_le_mul_of_nonneg_left ?_ (Nat.cast_nonneg _)).trans_eq (mul_one _)
              calc (1 + s) ^ Δ.card * (1 / 2 : ℝ) ^ r
                  ≤ (2 : ℝ) ^ Δ.card * ((1 / 2 : ℝ) ^ Δ.card) ^ 2 := by
                    rw [show (1 / 2 : ℝ) ^ r = ((1 / 2 : ℝ) ^ Δ.card) ^ 2 by dsimp [r]; rw [mul_comm, pow_mul]]
                    gcongr; linarith
                _ = ((2 * (1 / 2 : ℝ)) ^ Δ.card) * (1 / 2 : ℝ) ^ Δ.card := by rw [mul_pow]; ring
                _ ≤ 1 := by norm_num; exact pow_le_one₀ (by norm_num) (by norm_num)
      linarith
    rw [Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (sum_nonneg fun x _ => mul_nonneg (hh_nn x) (hR_nn x))] at hnorm
    exact hnorm
  have hc_le : c ^ Δ.card ≤ Real.exp ((Δ.card : ℝ) / 8) :=
    (pow_le_pow_left₀ hc_pos.le (cosh_le_exp_half_sq _) _).trans_eq (by rw [← Real.exp_nat_mul]; congr 1; ring)
  have hcomb : (X.card : ℝ) * (Real.exp ((Δ.card : ℝ) / 8) * Real.exp ((Δ.card : ℝ) / 8)) ≤
      Real.exp ((Δ.card : ℝ) / 8) * (2 * (Bplus.card : ℝ)) := by
    rw [← Real.exp_add, show (Δ.card : ℝ) / 8 + (Δ.card : ℝ) / 8 = (Δ.card : ℝ) / 4 by ring]
    exact hlb.trans (mul_le_mul hc_le hub (sum_nonneg fun x _ => mul_nonneg (hh_nn x) (hR_nn x)) (Real.exp_pos _).le)
  rw [le_div_iff₀ hXc]
  exact le_of_mul_le_mul_left (by linarith : Real.exp ((Δ.card : ℝ) / 8) * (Real.exp ((Δ.card : ℝ) / 8) * X.card) ≤ _) (Real.exp_pos _)

private noncomputable def spectralDimension {G : Type*} [Fintype G] [AddCommGroup G]
    (B : BohrSet G) (X : Finset G) : ℕ :=
  ⌈8 * (1 + Real.log (2 * B.carrier.card / (X.card : ℝ)))⌉₊ + 1

private theorem regular_spectral_refinement {G : Type*} [Fintype G] [AddCommGroup G]
    (B : BohrSet G) (hB : B.Regular) (X : Finset G) (hX : X.Nonempty) (hXB : X ⊆ B.carrier)
    (ρ ν : ℝ≥0) (hρ : ρ ≤ 1) (hwidth : ∀ γ ∈ B.frequencies, ρ ≤ B.width γ) (hν : ν ≤ 1) :
    ∃ (D : Finset (AddCharacter G)) (R : BohrSet G) (ρ' : ℝ≥0),
      D.card ≤ spectralDimension B X ∧ R.frequencies = B.frequencies ∪ D ∧ R.Regular ∧
      (∀ γ, R.width γ = ρ') ∧
      ρ * ν / (400000 * (max B.rank 1 : ℕ) ^ 2 * (2 * (spectralDimension B X : ℝ≥0) + 1)) ≤ ρ' ∧
      ∀ t ∈ R.carrier, ∀ ψ : AddChar G ℂ, (X.card : ℝ) / 2 ≤ ‖∑ x ∈ X, ψ x‖ → ‖1 - ψ t‖ ≤ ν := by
  classical
  let d : ℝ≥0 := (max B.rank 1 : ℕ); let n := spectralDimension B X
  have hd : 1 ≤ d := by dsimp [d]; exact_mod_cast le_max_right B.rank 1
  have hd₀ : 0 < d := zero_lt_one.trans_le hd
  let a : ℝ≥0 := (100 * d * (2 * (n : ℝ≥0) + 1))⁻¹
  obtain ⟨u, hu_lo, hu_hi, hreg'⟩ := (B.dilate a).exists_regular_dilate
  let B' := (B.dilate a).dilate u; let τ : ℝ≥0 := 1 / (100 * d); let Bplus := B.dilate (1 + τ)
  have hBplus : (Bplus.carrier.card : ℝ) ≤ 2 * B.carrier.card := B.card_widen_le_two hB le_rfl
  have hlt_n (Δ : Finset (AddChar G ℂ)) (hsp : ∀ γ ∈ Δ, (X.card : ℝ) / 2 ≤ ‖∑ x ∈ X, γ x‖)
      (hdiss : LocalDissoc B'.carrier Δ) : Δ.card < n := by
    by_contra hge; push Not at hge
    obtain ⟨Δ₀, hΔ₀_sub, hΔ₀_card⟩ := exists_subset_card_eq hge
    have hcov : ∀ x ∈ X, ∀ t : Fin (2 * Δ₀.card) → G, (∀ i, t i ∈ B'.carrier) → x - ∑ i, t i ∈ Bplus.carrier := by
      intro x hx t ht; rw [BohrSet.mem_carrier]; intro γ hγ
      have htri : ‖γ (x - ∑ i, t i)‖ ≤ ‖γ x‖ + ∑ i, ‖γ (t i)‖ := by
        rw [map_sub, map_sum]; exact (norm_sub_le _ _).trans (add_le_add_right (norm_sum_le _ _) _)
      have hsum_le : ∑ i : Fin (2 * Δ₀.card), ‖γ (t i)‖ ≤ (2 * (n : ℝ)) * ((a * B.width γ : ℝ≥0) : ℝ) := by
        calc _ ≤ ∑ _i : Fin (2 * Δ₀.card), ((u * a * B.width γ : ℝ≥0) : ℝ) := sum_le_sum fun i _ => by
              simpa [B', BohrSet.dilate, mul_assoc] using (B'.mem_carrier (t i)).mp (ht i) γ hγ
          _ = (2 * (n : ℝ)) * ((u * a * B.width γ : ℝ≥0) : ℝ) := by
              rw [sum_const, card_univ, Fintype.card_fin, hΔ₀_card, nsmul_eq_mul]; push_cast; ring
          _ ≤ _ := by
              gcongr; exact_mod_cast (mul_le_of_le_one_left zero_le hu_hi : u * a ≤ a)
      have h2na : (2 * (n : ℝ)) * (a : ℝ) ≤ (τ : ℝ) := by
        have hdR : (0 : ℝ) < d := by exact_mod_cast hd₀
        dsimp [a, τ]; push_cast; rw [one_div, mul_inv_le_iff₀ (by positivity), inv_mul_eq_div, le_div_iff₀ (by positivity)]
        nlinarith
      have hxγ := (B.mem_carrier x).mp (hXB hx) γ hγ
      change ‖γ (x - ∑ i, t i)‖ ≤ (((1 + τ) * B.width γ : ℝ≥0) : ℝ)
      have hm : (2 * (n : ℝ)) * ((a * B.width γ : ℝ≥0) : ℝ) ≤ (τ : ℝ) * (B.width γ : ℝ) := by
        push_cast; rw [← mul_assoc]; exact mul_le_mul_of_nonneg_right h2na (NNReal.coe_nonneg _)
      push_cast; linarith
    have hbd := local_chang_card_bound X B'.carrier Bplus.carrier hX B'.carrier_nonempty Δ₀
      (fun γ hγ => hsp γ (hΔ₀_sub hγ)) (fun S hS hSne U hU => hdiss S (hS.trans hΔ₀_sub) hSne U hU) hcov
    rw [hΔ₀_card] at hbd
    have hXc : (0 : ℝ) < X.card := Nat.cast_pos.mpr hX.card_pos
    have hBc : (0 : ℝ) < B.carrier.card := Nat.cast_pos.mpr B.carrier_nonempty.card_pos
    have hupper : Real.exp ((n : ℝ) / 8) ≤ 4 * (B.carrier.card : ℝ) / X.card :=
      hbd.trans ((div_le_div_iff_of_pos_right hXc).mpr (by linarith))
    have hstrict : 4 * (B.carrier.card : ℝ) / X.card < Real.exp ((n : ℝ) / 8) :=
      calc 4 * (B.carrier.card : ℝ) / X.card = 2 * (2 * (B.carrier.card : ℝ) / X.card) := by ring
        _ < Real.exp 1 * (2 * (B.carrier.card : ℝ) / X.card) := by
            gcongr; linarith [Real.add_one_lt_exp (by norm_num : (1 : ℝ) ≠ 0)]
        _ = Real.exp (1 + Real.log (2 * (B.carrier.card : ℝ) / X.card)) := by rw [Real.exp_add, Real.exp_log (by positivity)]
        _ < Real.exp ((n : ℝ) / 8) := Real.exp_lt_exp.mpr (by
            have := Nat.le_ceil (8 * (1 + Real.log (2 * B.carrier.card / (X.card : ℝ))))
            dsimp [n, spectralDimension]; push_cast; linarith)
    linarith
  let P (k : ℕ) : Prop := ∃ Δ : Finset (AddChar G ℂ), Δ.card = k ∧
    (∀ γ ∈ Δ, (X.card : ℝ) / 2 ≤ ‖∑ x ∈ X, γ x‖) ∧ LocalDissoc B'.carrier Δ
  let S_k := (range n).filter P
  have hSk_ne : S_k.Nonempty := ⟨0, mem_filter.mpr ⟨mem_range.mpr (Nat.succ_pos _), ⟨∅, rfl, by simp, fun S hS hSne => by simp [subset_empty.mp hS] at hSne⟩⟩⟩
  obtain ⟨Δ, hΔ_card, hΔ_spec, hΔ_diss⟩ := (mem_filter.mp (max'_mem S_k hSk_ne)).2
  have hΔ_le : Δ.card ≤ n := (hΔ_card.trans_lt (mem_range.mp (mem_filter.mp (max'_mem S_k hSk_ne)).1)).le
  let D := Δ.image toAddCharacter; let σ : ℝ≥0 := ν / (1000 * d); let w : ℝ≥0 := ρ * a * σ / 2
  let base : BohrSet G := ⟨B.frequencies ∪ D, fun _ => w⟩
  obtain ⟨scale, hscale_lo, hscale_hi, hR⟩ := base.exists_regular_dilate
  refine ⟨D, base.dilate scale, scale * w, card_image_le.trans hΔ_le, rfl, hR, fun _ => rfl, ?_, ?_⟩
  · change ρ * ν / (400000 * d ^ 2 * (2 * (n : ℝ≥0) + 1)) ≤ scale * w
    calc _ = (1 / 2 : ℝ≥0) * w := by rw [show w = ρ * a * (ν / (1000 * d)) / 2 from rfl]; dsimp [a]; field_simp; ring
      _ ≤ scale * w := by gcongr
  have hsw : scale * w ≤ w := mul_le_of_le_one_left zero_le hscale_hi
  have hσ_le : σ ≤ 1 / (100 * d) := by
    rw [← NNReal.coe_le_coe]; dsimp [σ]
    have hdR : (0 : ℝ) < d := by exact_mod_cast hd₀
    rw [div_le_div_iff₀ (by positivity) (by positivity)]
    nlinarith [show (ν : ℝ) ≤ 1 by exact_mod_cast hν]
  have hw_phase : 2 * Real.pi * ((Δ.card : ℝ) * (w : ℝ)) ≤ (ν : ℝ) / 2 := by
    have hnw : (n : ℝ) * (w : ℝ) ≤ (ν : ℝ) / 100 := by
      have hdR : (1 : ℝ) ≤ d := by exact_mod_cast hd
      have hρR : (ρ : ℝ) ≤ 1 := by exact_mod_cast hρ
      have hνR : (0 : ℝ) ≤ ν := NNReal.coe_nonneg ν
      have hσR : (σ : ℝ) ≤ ν := by dsimp [σ]; exact div_le_self hνR (by linarith)
      have haR : (a : ℝ) * (100 * (n : ℝ)) ≤ 1 := by
        dsimp [a]; push_cast; rw [inv_mul_le_iff₀ (by positivity)]
        nlinarith [Nat.cast_nonneg (α := ℝ) n]
      calc (n : ℝ) * (w : ℝ) = (n : ℝ) * ((ρ : ℝ) * (a : ℝ) * (σ : ℝ) / 2) := by push_cast [w]; ring
        _ ≤ (n : ℝ) * (1 * (a : ℝ) * (ν : ℝ) / 2) := by gcongr
        _ ≤ (ν : ℝ) / 100 := by nlinarith
    have h1 : (Δ.card : ℝ) * (w : ℝ) ≤ (ν : ℝ) / 100 :=
      (mul_le_mul_of_nonneg_right (by exact_mod_cast hΔ_le) (NNReal.coe_nonneg w)).trans hnw
    nlinarith [Real.pi_lt_four, NNReal.coe_nonneg ν, mul_nonneg (Nat.cast_nonneg (α := ℝ) Δ.card) (NNReal.coe_nonneg w)]
  intro t ht ψ hψ
  have hchar_bd (γ : AddChar G ℂ) (hγ : γ ∈ Δ) : ‖1 - γ t‖ ≤ 2 * Real.pi * (w : ℝ) := by
    have htγ : ‖toAddCharacter γ t‖ ≤ ((scale * w : ℝ≥0) : ℝ) :=
      ((base.dilate scale).mem_carrier t).mp ht _ (mem_union_right _ (mem_image_of_mem _ hγ))
    exact (norm_one_sub_char_le γ t).trans (mul_le_mul_of_nonneg_left (htγ.trans (by exact_mod_cast hsw)) (by positivity))
  by_cases hψΔ : ψ ∈ Δ
  · have h1 : (1 : ℝ) ≤ Δ.card := by exact_mod_cast card_pos.mpr ⟨ψ, hψΔ⟩
    calc ‖1 - ψ t‖ ≤ 2 * Real.pi * (w : ℝ) := hchar_bd ψ hψΔ
      _ ≤ 2 * Real.pi * ((Δ.card : ℝ) * (w : ℝ)) := mul_le_mul_of_nonneg_left (le_mul_of_one_le_left (NNReal.coe_nonneg w) h1) (by positivity)
      _ ≤ (ν : ℝ) := by linarith [NNReal.coe_nonneg ν]
  · have hnot_diss : ¬ LocalDissoc B'.carrier (insert ψ Δ) := fun hdiss => by
      have hsp' : ∀ γ ∈ insert ψ Δ, (X.card : ℝ) / 2 ≤ ‖∑ x ∈ X, γ x‖ := fun γ hγ => by
        rcases mem_insert.mp hγ with rfl | hγ'; exact hψ; exact hΔ_spec γ hγ'
      have hci : (insert ψ Δ).card = S_k.max' hSk_ne + 1 := by rw [card_insert_of_notMem hψΔ, hΔ_card]
      have hmem : S_k.max' hSk_ne + 1 ∈ S_k := mem_filter.mpr ⟨mem_range.mpr (hci ▸ hlt_n _ hsp' hdiss), ⟨_, hci, hsp', hdiss⟩⟩
      exact absurd (le_max' S_k _ hmem) (by omega)
    unfold LocalDissoc at hnot_diss; push Not at hnot_diss
    obtain ⟨S, hS_sub, hS_ne, U, hU_sub, hbig⟩ := hnot_diss
    have hψS : ψ ∈ S := by
      by_contra hnot
      linarith [hΔ_diss S (fun γ hγ => (mem_insert.mp (hS_sub hγ)).resolve_left fun h => hnot (h ▸ hγ)) hS_ne U hU_sub]
    let S' := S.erase ψ
    have hS'Δ : S' ⊆ Δ := fun γ hγ => (mem_insert.mp (hS_sub (mem_of_mem_erase hγ))).resolve_left (ne_of_mem_erase hγ)
    let U' := if ψ ∈ U then U.erase ψ else S' \ U
    have hU'S' : U' ⊆ S' := by dsimp [U']; split_ifs; exact erase_subset_erase ψ hU_sub; exact sdiff_subset
    let χ : AddChar G ℂ := ψ + ((∑ γ ∈ U', γ) - ∑ γ ∈ S' \ U', γ)
    have hχ_big : (B'.carrier.card : ℝ) / 2 < ‖∑ y ∈ B'.carrier, χ y‖ := by
      by_cases hψU : ψ ∈ U
      · have hU'_eq : U' = U.erase ψ := if_pos hψU
        have hdiff_eq : S' \ U' = S \ U := by
          ext γ; simp only [S', hU'_eq, mem_sdiff, mem_erase]
          exact ⟨fun ⟨⟨hne, hγS⟩, hn⟩ => ⟨hγS, fun h => hn ⟨hne, h⟩⟩, fun ⟨hγS, hn⟩ => ⟨⟨fun h => hn (h ▸ hψU), hγS⟩, fun h => hn h.2⟩⟩
        have hχ_eq : χ = (∑ γ ∈ U, γ) - ∑ γ ∈ S \ U, γ := by
          dsimp [χ]; rw [hdiff_eq, hU'_eq, ← add_sub_assoc, add_sum_erase U (fun γ => γ) hψU]
        rwa [hχ_eq]
      · have hU'_eq : U' = S' \ U := if_neg hψU
        have hdiff_eq : S' \ U' = U := by
          ext γ; simp only [S', hU'_eq, mem_sdiff, mem_erase]
          exact ⟨fun ⟨⟨hne, hγS⟩, hn⟩ => by by_contra h; exact hn ⟨⟨hne, hγS⟩, h⟩,
            fun hγU => ⟨⟨fun e => hψU (e ▸ hγU), hU_sub hγU⟩, fun h => h.2 hγU⟩⟩
        have hSU_eq : (S \ U).erase ψ = S' \ U := by ext γ; simp only [S', mem_erase, mem_sdiff]; tauto
        have hχ_eq : χ = -((∑ γ ∈ U, γ) - ∑ γ ∈ S \ U, γ) := by
          dsimp [χ]; rw [hdiff_eq, hU'_eq, ← hSU_eq, neg_sub, ← add_sub_assoc, add_sum_erase (S \ U) (fun γ => γ) (mem_sdiff.mpr ⟨hψS, hψU⟩)]
        simpa only [hχ_eq, AddChar.neg_apply, AddChar.map_neg_eq_conj, ← map_sum, Complex.norm_conj] using hbig
    have htB' : t ∈ (B'.dilate σ).carrier := by
      rw [BohrSet.mem_carrier]; intro γ hγ
      have htγ : ‖γ t‖ ≤ ((scale * w : ℝ≥0) : ℝ) := ((base.dilate scale).mem_carrier t).mp ht γ (mem_union_left _ hγ)
      refine htγ.trans (NNReal.coe_le_coe.mpr (hsw.trans ?_))
      have hρB := hwidth γ hγ
      change ρ * a * σ / 2 ≤ σ * (u * (a * B.width γ))
      calc ρ * a * σ / 2 = σ * ((1 / 2) * (a * ρ)) := by ring
        _ ≤ σ * (u * (a * B.width γ)) := by gcongr
    have hvar : ∑ y : G, |uniformMass B'.carrier (y - t) - uniformMass B'.carrier y| ≤ 200 * (d : ℝ) * (σ : ℝ) :=
      B'.regular_translate_variation hreg' hσ_le htB'
    have hχ_t : ‖1 - χ t‖ ≤ 400 * (d : ℝ) * (σ : ℝ) := by
      have hB'c : (0 : ℝ) < B'.carrier.card := Nat.cast_pos.mpr B'.carrier_nonempty.card_pos
      have hA : ∑ y : G, (uniformMass B'.carrier y : ℂ) * χ y = (∑ y ∈ B'.carrier, χ y) / (B'.carrier.card : ℂ) := by
        simp only [uniformMass, apply_ite Complex.ofReal, Complex.ofReal_inv, Complex.ofReal_natCast,
          Complex.ofReal_zero, ite_mul, zero_mul, sum_ite_mem, univ_inter, ← mul_sum, div_eq_inv_mul]
      have hB : ∑ y : G, (uniformMass B'.carrier (y - t) : ℂ) * χ y = χ t * ((∑ y ∈ B'.carrier, χ y) / (B'.carrier.card : ℂ)) := by
        rw [← hA, mul_sum]
        refine Fintype.sum_equiv (Equiv.subRight t) _ _ fun y => ?_
        have hy : χ y = χ (y - t) * χ t := by rw [← AddChar.map_add_eq_mul, sub_add_cancel]
        simp only [Equiv.subRight_apply, hy]; ring
      have hmul : ‖1 - χ t‖ * (‖∑ y ∈ B'.carrier, χ y‖ / B'.carrier.card) ≤ 200 * (d : ℝ) * (σ : ℝ) :=
        calc _ = ‖(1 - χ t) * ((∑ y ∈ B'.carrier, χ y) / (B'.carrier.card : ℂ))‖ := by rw [norm_mul, norm_div, Complex.norm_natCast]
          _ = ‖∑ y : G, ((uniformMass B'.carrier y - uniformMass B'.carrier (y - t) : ℝ) : ℂ) * χ y‖ := by
              congr 1; simp only [Complex.ofReal_sub, sub_mul, sum_sub_distrib, hA, hB]; ring
          _ ≤ ∑ y : G, ‖((uniformMass B'.carrier y - uniformMass B'.carrier (y - t) : ℝ) : ℂ) * χ y‖ := norm_sum_le _ _
          _ = ∑ y : G, |uniformMass B'.carrier (y - t) - uniformMass B'.carrier y| :=
              sum_congr rfl fun y _ => by rw [norm_mul, AddChar.norm_apply, mul_one, Complex.norm_real, Real.norm_eq_abs, abs_sub_comm]
          _ ≤ _ := hvar
      have hhalf : (1 / 2 : ℝ) < ‖∑ y ∈ B'.carrier, χ y‖ / B'.carrier.card := (lt_div_iff₀ hB'c).mpr (by linarith)
      nlinarith [norm_nonneg (1 - χ t)]
    have hψ_prod : ψ t = χ t * ((∏ γ ∈ S' \ U', γ t) * ∏ γ ∈ U', (γ t)⁻¹) := by
      have hχt : χ t = ψ t * (∏ γ ∈ U', γ t) * (∏ γ ∈ S' \ U', γ t)⁻¹ := by
        simp only [χ, AddChar.add_apply, sub_eq_add_neg, AddChar.neg_apply, AddChar.map_neg_eq_inv, AddChar.sum_apply, mul_assoc]
      have hne1 : ∏ γ ∈ U', γ t ≠ 0 := prod_ne_zero_iff.mpr fun γ _ => norm_ne_zero_iff.mp (by rw [AddChar.norm_apply]; norm_num)
      have hne2 : ∏ γ ∈ S' \ U', γ t ≠ 0 := prod_ne_zero_iff.mpr fun γ _ => norm_ne_zero_iff.mp (by rw [AddChar.norm_apply]; norm_num)
      rw [hχt, prod_inv_distrib]; field_simp [hne1, hne2]
    have hnorm_p1 : ‖∏ γ ∈ S' \ U', γ t‖ = 1 := by simp [norm_prod, AddChar.norm_apply]
    have h1 := (norm_one_sub_mul_le (b := (∏ γ ∈ S' \ U', γ t) * ∏ γ ∈ U', (γ t)⁻¹) (AddChar.norm_apply χ t)).trans
      (add_le_add_right (norm_one_sub_mul_le (b := ∏ γ ∈ U', (γ t)⁻¹) hnorm_p1) _)
    have hp1 : ‖1 - ∏ γ ∈ S' \ U', γ t‖ ≤ ((S' \ U').card : ℝ) * (2 * Real.pi * (w : ℝ)) :=
      (norm_one_sub_prod_le _ _ fun _ _ => AddChar.norm_apply _ _).trans
        ((sum_le_sum (g := fun _ => 2 * Real.pi * (w : ℝ)) fun γ hγ => hchar_bd γ (hS'Δ (sdiff_subset hγ))).trans_eq (by simp))
    have hp2 : ‖1 - ∏ γ ∈ U', (γ t)⁻¹‖ ≤ (U'.card : ℝ) * (2 * Real.pi * (w : ℝ)) :=
      (norm_one_sub_prod_le _ _ fun _ _ => by rw [norm_inv, AddChar.norm_apply, inv_one]).trans
        ((sum_le_sum (g := fun _ => 2 * Real.pi * (w : ℝ)) fun γ hγ => by
          have hne : γ t ≠ 0 := norm_ne_zero_iff.mp (by rw [AddChar.norm_apply]; norm_num)
          have heq : 1 - (γ t)⁻¹ = -(γ t)⁻¹ * (1 - γ t) := by field_simp [hne]; ring
          rw [heq, norm_mul, norm_neg, norm_inv, AddChar.norm_apply, inv_one, one_mul]
          exact hchar_bd γ (hS'Δ (hU'S' hγ))).trans_eq (by simp))
    have hcard_sum : ((S' \ U').card : ℝ) + U'.card ≤ Δ.card := by
      exact_mod_cast (card_sdiff_add_card_eq_card hU'S').trans_le (card_le_card hS'Δ)
    have h400 : 400 * (d : ℝ) * (σ : ℝ) = 2 * (ν : ℝ) / 5 := by
      dsimp [σ]; have hdR : (d : ℝ) ≠ 0 := by exact_mod_cast hd₀.ne'
      field_simp [hdR]; ring
    rw [hψ_prod]
    calc _ ≤ ‖1 - χ t‖ + (‖1 - ∏ γ ∈ S' \ U', γ t‖ + ‖1 - ∏ γ ∈ U', (γ t)⁻¹‖) := h1
      _ ≤ 2 * (ν : ℝ) / 5 + ((S' \ U').card + U'.card : ℝ) * (2 * Real.pi * (w : ℝ)) := by linarith
      _ ≤ 2 * (ν : ℝ) / 5 + 2 * Real.pi * ((Δ.card : ℝ) * (w : ℝ)) := by
          have := mul_le_mul_of_nonneg_right hcard_sum (by positivity : (0 : ℝ) ≤ 2 * Real.pi * w); linarith
      _ ≤ (ν : ℝ) := by linarith [NNReal.coe_nonneg ν]

private theorem dft_translated_weight {P : ℕ} [NeZero P] (S : Finset (ZMod P)) (z k : ZMod P) :
    ‖ZMod.dft (fun x => (uniformMass (z +ᵥ S) x : ℂ)) k‖ = ‖∑ x ∈ S, ZMod.stdAddChar (k * x)‖ / S.card := by
  let χ := ZMod.stdAddChar (N := P); let T := z +ᵥ S
  have heq : ZMod.dft (fun x => (uniformMass T x : ℂ)) k = ((T.card : ℂ))⁻¹ * ∑ x ∈ T, χ (-(x * k)) := by
    simp only [ZMod.dft_apply, smul_eq_mul, mul_sum, uniformMass]
    refine sum_congr_of_eq_on_inter (fun _ _ hn => by simp [hn]) (fun x _ hn => (hn (mem_univ x)).elim)
      fun _ _ hx => by simp [hx, χ, mul_comm]
  have hsum : ∑ x ∈ T, χ (-(x * k)) = χ (-(z * k)) * conj (∑ x ∈ S, χ (k * x)) := by
    simp only [T, vadd_finset_def, vadd_eq_add]
    rw [sum_image (fun _ _ _ _ => add_left_cancel (a := z))]
    simp only [add_mul, neg_add, AddChar.map_add_eq_mul, map_sum, mul_sum]
    exact sum_congr rfl fun _ _ => by simp only [mul_comm k, AddChar.map_neg_eq_conj]
  rw [heq, hsum, norm_mul, norm_mul, Complex.norm_conj, AddChar.norm_apply, one_mul]
  simp [T, χ, div_eq_mul_inv, mul_comm]

noncomputable def sampleDimensionBound {G : Type*} (B C : Finset G) (ε K : ℝ) (r : ℕ) : ℕ :=
  ⌈8 * (1 + Real.log 4 + almostPeriodSamples B C ε r * Real.log K)⌉₊ + 1

theorem asymmetric_structured_sampling {P : ℕ} [NeZero P] (B₀ : BohrSet (ZMod P)) (hB₀ : B₀.Regular)
    (A B C : Finset (ZMod P)) (hA : A.Nonempty) (hB : B.Nonempty) (hC : C.Nonempty)
    {ε K : ℝ} (hε : 0 < ε) (hK : 0 < K) (hsmall : ((A + B₀.carrier).card : ℝ) ≤ K * A.card)
    (r : ℕ) (hr : r ≠ 0) (ρ ν : ℝ≥0) (hρ : ρ ≤ 1) (hν : ν ≤ 1)
    (hwidth : ∀ γ ∈ B₀.frequencies, ρ ≤ B₀.width γ) :
    ∃ (X : Finset (ZMod P)) (D : Finset (AddCharacter (ZMod P))) (R : BohrSet (ZMod P))
      (ρ' : ℝ≥0), X.Nonempty ∧ R.Regular ∧ R.frequencies = B₀.frequencies ∪ D ∧
      D.card ≤ sampleDimensionBound B C ε K r ∧ (∀ γ, R.width γ = ρ') ∧
      ρ * ν / (400000 * (max B₀.rank 1 : ℕ) ^ 2 * (2 * (sampleDimensionBound B C ε K r : ℝ≥0) + 1)) ≤ ρ' ∧
      (∀ t ∈ R.carrier, ∀ k : ZMod P, 1 / 2 ≤ ‖ZMod.dft (fun x => (uniformMass X x : ℂ)) k‖ →
        ‖ZMod.stdAddChar (k * t) - 1‖ ≤ ν) ∧
      let F : ZMod P → ℝ := massConv (massConv (uniformMass A) (fun x => if x ∈ B then 1 else 0)) (uniformMass C)
      ∀ x, |smoothMass (uniformMass X) F r x - F x| ≤ ε := by
  classical
  obtain ⟨T, z, hT, hz, hsize, hper⟩ := asymmetric_sampling A B C B₀.carrier hA hB hC B₀.carrier_nonempty hε hK hsmall hr
  have hT₀ : T.Nonempty := ⟨z, hz⟩
  obtain ⟨D, R, ρ', hD, hF, hR, hw, hρ', hphase⟩ := regular_spectral_refinement B₀ hB₀ T hT₀ hT ρ ν hρ hwidth hν
  have hbd : spectralDimension B₀ T ≤ sampleDimensionBound B C ε K r := by
    unfold spectralDimension sampleDimensionBound
    apply Nat.add_le_add_right; apply Nat.ceil_mono
    have ht : (0 : ℝ) < T.card := Nat.cast_pos.mpr hT₀.card_pos
    have hb : (0 : ℝ) < B₀.carrier.card := Nat.cast_pos.mpr B₀.carrier_nonempty.card_pos
    have hraw := (div_le_iff₀ (by positivity : (0 : ℝ) < 2 * K ^ almostPeriodSamples B C ε r)).mp hsize
    have hlog := Real.log_le_log (by positivity : 0 < 2 * (B₀.carrier.card : ℝ) / T.card)
      ((div_le_iff₀ ht).mpr (by linarith : 2 * (B₀.carrier.card : ℝ) ≤ 4 * K ^ almostPeriodSamples B C ε r * T.card))
    rw [Real.log_mul (by norm_num) (pow_pos hK _).ne', Real.log_pow] at hlog; linarith
  refine ⟨-z +ᵥ T, D, R, ρ', ⟨0, mem_vadd_finset.mpr ⟨z, hz, by simp⟩⟩, hR, hF,
    hD.trans hbd, hw, le_trans (by gcongr) hρ', fun t ht k hk => ?_, hper⟩
  rw [dft_translated_weight T] at hk
  simpa only [AddChar.mulShift_apply, norm_sub_rev] using hphase t ht (ZMod.stdAddChar.mulShift k) (by
    simp only [AddChar.mulShift_apply]; linarith [(le_div_iff₀ (Nat.cast_pos.mpr hT₀.card_pos : (0 : ℝ) < T.card)).mp hk])

theorem sample_mass_transfer {G : Type*} [Fintype G] [AddCommGroup G] [DecidableEq G]
    (U V S X : Finset G) (r : ℕ) {ε : ℝ}
    (h : let F : G → ℝ := massConv (massConv (uniformMass U) (fun x => if x ∈ -S then 1 else 0)) (uniformMass V)
        |smoothMass (uniformMass X) F r 0 - F 0| ≤ ε) :
    let w := massConv (uniformMass U) (uniformMass V)
    (∑ z ∈ S, w z) - ε ≤ ∑ z ∈ S, smoothMass (uniformMass X) w r z := by
  have massConv_assoc (f g h : G → ℝ) : massConv (massConv f g) h = massConv f (massConv g h) := by
    funext x; simp only [massConv, sum_mul, mul_sum]
    rw [sum_comm (s := univ) (t := univ) (f := fun z y => f (x - z) * (g (z - y) * h y))]
    refine sum_congr rfl fun y _ => Fintype.sum_equiv (Equiv.addRight y) _ _ fun a => ?_
    change f (x - y - a) * g a * h y = f (x - (a + y)) * (g (a + y - y) * h y)
    rw [show x - (a + y) = x - y - a by abel, add_sub_cancel_right, mul_assoc]
  have sm_mc (u w g : G → ℝ) (k : ℕ) : smoothMass u (massConv w g) k = massConv (smoothMass u w k) g := by
    induction k with
    | zero => rfl
    | succ k ih => rw [smoothMass, ih, ← massConv_assoc, smoothMass]
  let w := massConv (uniformMass U) (uniformMass V)
  let test : G → ℝ := fun x => if x ∈ -S then 1 else 0
  have heq : massConv (massConv (uniformMass U) test) (uniformMass V) = massConv w test := by
    rw [massConv_assoc, show massConv test (uniformMass V) = massConv (uniformMass V) test from
      funext fun x => massConv_comm test _ x, ← massConv_assoc]
  have href (f : G → ℝ) : massConv f test 0 = ∑ z ∈ S, f z := by
    simp only [massConv, test, zero_sub, mul_ite, mul_one, mul_zero, sum_ite_mem, univ_inter]
    exact sum_bij (fun y _ => -y) (fun _ hy => by simpa using hy) (fun _ _ _ _ h => neg_injective h)
      (fun z hz => ⟨-z, by simpa using hz, neg_neg z⟩) fun _ _ => rfl
  dsimp only at h ⊢; rw [heq, sm_mc, href, href] at h; linarith [(abs_le.mp h).1]


private theorem massConv_probability {G : Type*} [Fintype G] [AddCommGroup G] (f g : G → ℝ)
    (hf : ∀ x, 0 ≤ f x) (hg : ∀ x, 0 ≤ g x) (hf₁ : ∑ x, f x = 1) (hg₁ : ∑ x, g x = 1) :
    (∀ z, 0 ≤ massConv f g z) ∧ ∑ z, massConv f g z = 1 :=
  ⟨fun _ => sum_nonneg fun y _ => mul_nonneg (hf _) (hg y), by
    simp only [massConv]; rw [sum_comm]; simp_rw [← sum_mul]
    have hsh (y : G) : ∑ z, f (z - y) = ∑ z, f z := Fintype.sum_equiv (Equiv.subRight y) _ _ fun _ => rfl
    simp [hsh, hf₁, hg₁]⟩

noncomputable def smoothingLength (ν : ℝ) : ℕ := ⌈Real.log (2 / ν) / Real.log 2⌉₊

noncomputable def differenceMass {G : Type*} [Fintype G] [AddCommGroup G] [DecidableEq G] (A B : Finset G) (z : G) : ℝ :=
  ∑ t, uniformMass B t * uniformMass A (t + z)

private theorem difference_distribution {G : Type*} [Fintype G] [AddCommGroup G] [DecidableEq G] (U V : Finset G) (f : G → ℝ) :
    (∑ z, f z * massConv (uniformMass (-V)) (uniformMass U) z) = (∑ e ∈ U ×ˢ V, f (e.1 - e.2)) / (U.card * V.card) := by
  simp only [massConv, mul_sum]; rw [sum_comm, sum_product]
  have inner (x : G) : (∑ z, f z * (uniformMass (-V) (z - x) * uniformMass U x)) = ∑ y, f (x - y) * (uniformMass V y * uniformMass U x) :=
    Fintype.sum_equiv (Equiv.subLeft x) _ _ fun z => by simp [uniformMass, neg_sub]
  simp_rw [inner]
  have pt (x y : G) : f (x - y) * (uniformMass V y * uniformMass U x) =
      if x ∈ U then (if y ∈ V then f (x - y) / (U.card * V.card) else 0) else 0 := by
    by_cases hx : x ∈ U <;> by_cases hy : y ∈ V <;> simp [uniformMass, hx, hy, div_eq_mul_inv, mul_comm]
  simp_rw [pt]; simp only [sum_ite_irrel, sum_const_zero, ← sum_filter, filter_mem_eq_inter, univ_inter, ← sum_div]

noncomputable def momentRankBudget (a b ε : ℝ) (p r : ℕ) : ℕ :=
  let q := ⌈1 + Real.log (8 / a ^ p)⌉₊
  let k := ⌈64 * (q : ℝ) / ((((ε / 16) / r) / Real.exp 1) / 2) ^ 2⌉₊
  ⌈8 * (1 + Real.log 4 + k * Real.log (8 / b ^ p))⌉₊ + 1

theorem density_increment_of_shifted_difference_moment {P : ℕ} [NeZero P]
    (B₁ B₂ : BohrSet (ZMod P)) (hreg₁ : B₁.Regular) (hreg₂ : B₂.Regular)
    {τ : ℝ≥0} (hτ : τ ≤ 1 / (100 * (max B₁.rank 1 : ℕ) : ℝ≥0))
    (hnarrow : B₂.carrier ⊆ (B₁.dilate τ).carrier)
    (A B : Finset (ZMod P)) (hA : A.Nonempty) (hB : B.Nonempty)
    {ε m : ℝ} (hε : 0 < ε) (hε₁ : ε ≤ 1) (hm : 0 < m)
    (ha₁ : (A.card : ℝ) * m ≤ 1) (hb₁ : (B.card : ℝ) * m ≤ 1)
    (t : ZMod P) (p : ℕ) (hp : 8 * Real.log (32 / ε) ≤ p * ε)
    (hmom : B₁.carrier.card * (B₂.carrier.card : ℝ) * ((1 + ε) * m) ^ p ≤
      ∑ e ∈ B₁.carrier ×ˢ B₂.carrier, differenceMass A B (e.1 - e.2 + t) ^ p)
    (ρ : ℝ≥0) (hρ : ρ ≤ 1) (hwidth : ∀ γ ∈ B₂.frequencies, ρ ≤ B₂.width γ) :
    let ν := (ε * m * Real.sqrt ((A.card : ℝ) * B.card) / 64).toNNReal
    let d' := momentRankBudget (A.card * m) (B.card * m) ε p (smoothingLength ν)
    ∃ (D : Finset (AddCharacter (ZMod P))) (R : BohrSet (ZMod P)) (ρ' : ℝ≥0),
      D.card ≤ d' ∧ R.Regular ∧ R.frequencies = B₂.frequencies ∪ D ∧ (∀ γ, R.width γ = ρ') ∧
      ρ * ν / (80000000 * (max B₂.rank 1 : ℕ) ^ 3 * (2 * (d' : ℝ≥0) + 1)) ≤ ρ' ∧
      ∃ x, (1 + ε / 2) * m ≤ massConv (uniformMass A) (uniformMass R.carrier) x := by
  classical
  intro ν d'
  let Bt := t +ᵥ B
  have hBt_card : Bt.card = B.card := card_vadd_finset t B
  have hBt_ne : Bt.Nonempty := by simpa [Bt] using hB
  have hshift (z : ZMod P) : differenceMass A Bt z = differenceMass A B (z + t) :=
    (Fintype.sum_equiv (Equiv.addLeft t) _ _ fun x => by
      have hmem : t + x ∈ Bt ↔ x ∈ B := by rw [mem_vadd_finset]; exact ⟨fun ⟨_, hy, h⟩ => add_left_cancel h ▸ hy, fun h => ⟨x, h, rfl⟩⟩
      change uniformMass B x * uniformMass A (x + (z + t)) = uniformMass Bt (t + x) * uniformMass A (t + x + z)
      rw [show x + (z + t) = t + x + z by abel]; simp [uniformMass, hmem, hBt_card]).symm
  have hp_thr : (1 - ε / 8) ^ p ≤ ε / 32 :=
    calc (1 - ε / 8) ^ p ≤ (Real.exp (-ε / 8)) ^ p := pow_le_pow_left₀ (by linarith only [hε₁]) (by linarith [Real.add_one_le_exp (-ε / 8)]) _
      _ = Real.exp ((p : ℝ) * (-ε / 8)) := (Real.exp_nat_mul _ _).symm
      _ ≤ Real.exp (-Real.log (32 / ε)) := Real.exp_le_exp.mpr (by linarith only [hp])
      _ = ε / 32 := by rw [Real.exp_neg, Real.exp_log (by positivity), inv_div]
  have ha : 0 < (A.card : ℝ) := Nat.cast_pos.mpr hA.card_pos
  have hb : 0 < (B.card : ℝ) := Nat.cast_pos.mpr hB.card_pos
  have hcod (x y : ZMod P) : differenceMass A Bt (x - y) * ((A.card : ℝ) * B.card) = (((-x +ᵥ A) ∩ (-y +ᵥ Bt)).card : ℝ) := by
    have h1 : differenceMass A Bt (x - y) = ∑ z, uniformMass Bt (y + z) * uniformMass A (x + z) :=
      (Fintype.sum_equiv (Equiv.addLeft y) _ _ fun z => by
        change uniformMass Bt (y + z) * uniformMass A (x + z) = uniformMass Bt (y + z) * uniformMass A (y + z + (x - y))
        rw [show y + z + (x - y) = x + z by abel]).symm
    have hmem (z : ZMod P) : z ∈ (-x +ᵥ A) ∩ (-y +ᵥ Bt) ↔ x + z ∈ A ∧ y + z ∈ Bt := by
      have eqv (a : ZMod P) (S : Finset (ZMod P)) : z ∈ -a +ᵥ S ↔ a + z ∈ S := by
        rw [mem_vadd_finset]; exact ⟨fun ⟨_, hb, h⟩ => by simpa [← h, vadd_eq_add] using hb, fun hh => ⟨a + z, hh, by simp [vadd_eq_add]⟩⟩
      exact mem_inter.trans (and_congr (eqv _ _) (eqv _ _))
    have h2 : differenceMass A Bt (x - y) = (((-x +ᵥ A) ∩ (-y +ᵥ Bt)).card : ℝ) / ((A.card : ℝ) * B.card) := by
      rw [h1]
      calc _ = ∑ z, if z ∈ (-x +ᵥ A) ∩ (-y +ᵥ Bt) then ((A.card : ℝ) * B.card)⁻¹ else 0 :=
            sum_congr rfl fun z _ => by by_cases h1 : x + z ∈ A <;> by_cases h2 : y + z ∈ Bt <;> simp [hmem, uniformMass, h1, h2, hBt_card]
        _ = _ := by rw [← sum_filter]; simp only [filter_mem_eq_inter, univ_inter, sum_const, nsmul_eq_mul, div_eq_mul_inv]
    rw [h2]; exact div_mul_cancel₀ _ (mul_pos ha hb).ne'
  let W (e : ZMod P × ZMod P) := (((-e.1 +ᵥ A) ∩ (-e.2 +ᵥ Bt)).card : ℝ)
  let M := ((1 + ε) * m * ((A.card : ℝ) * B.card)) ^ p
  have hmomW : B₁.carrier.card * (B₂.carrier.card : ℝ) * M ≤ ∑ e ∈ B₁.carrier ×ˢ B₂.carrier, W e ^ p := by
    calc _ = (B₁.carrier.card * (B₂.carrier.card : ℝ) * ((1 + ε) * m) ^ p) * ((A.card : ℝ) * B.card) ^ p := by dsimp [M]; rw [mul_pow]; ring
      _ ≤ (∑ e ∈ B₁.carrier ×ˢ B₂.carrier, differenceMass A Bt (e.1 - e.2) ^ p) * ((A.card : ℝ) * B.card) ^ p :=
        mul_le_mul_of_nonneg_right (by simpa only [hshift] using hmom) (by positivity)
      _ = _ := by rw [sum_mul]; exact sum_congr rfl fun e _ => by rw [← mul_pow, hcod]
  obtain ⟨U, hU, V, hV, hs₁, hs₂, hbad⟩ := asymmetric_sifting B₁.carrier B₂.carrier B₁.carrier_nonempty B₂.carrier_nonempty
    (fun x => -x +ᵥ A) (fun x => -x +ᵥ Bt) p ha hb (by positivity : 0 < M) (by positivity : 0 < ε / 16)
    (by simp) (by simp [hBt_card]) hmomW
  have hlb (a b : ℝ) (ha' : 0 < a) (hb' : 0 < b) (n : ℕ) : n * (a * m) ^ p / 4 ≤ n * ((1 + ε) * m * (a * b)) ^ p / (4 * b ^ p) :=
    (le_div_iff₀ (by positivity)).mpr (calc _ = n * (m * (a * b)) ^ p := by rw [mul_pow, mul_pow, mul_pow]; ring
      _ ≤ _ := by gcongr; nlinarith only [hε, hm, ha', hb'])
  have hU_lb : B₁.carrier.card * ((A.card : ℝ) * m) ^ p / 4 < U.card := (hlb _ _ ha hb _).trans_lt hs₁
  have hV_lb : B₂.carrier.card * ((B.card : ℝ) * m) ^ p / 4 < V.card := (hlb _ _ hb ha _).trans_lt (by simpa only [M, mul_comm (B.card : ℝ) A.card] using hs₂)
  have hu : 0 < (U.card : ℝ) := lt_of_le_of_lt (by positivity) hU_lb
  have hv : 0 < (V.card : ℝ) := lt_of_le_of_lt (by positivity) hV_lb
  have hUne : U.Nonempty := card_pos.mp (Nat.cast_pos.mp hu)
  have hVne : V.Nonempty := card_pos.mp (Nat.cast_pos.mp hv)
  let S := (U - V).filter fun z => (1 + 3 * ε / 4) * m ≤ differenceMass A Bt z
  have hconc : 1 - ε / 16 ≤ ∑ z ∈ S, massConv (uniformMass (-V)) (uniformMass U) z := by
    let bad := (U ×ˢ V).filter fun e => e.1 - e.2 ∉ S
    have hsub : bad ⊆ (U ×ˢ V).filter fun e => W e ^ p < ε / 16 * M / 2 := fun e he => by
      obtain ⟨hep, heS⟩ := mem_filter.mp he; obtain ⟨hx, hy⟩ := mem_product.mp hep
      have hn : differenceMass A Bt (e.1 - e.2) < (1 + 3 * ε / 4) * m :=
        lt_of_not_ge fun hh => heS (mem_filter.mpr ⟨sub_mem_sub hx hy, hh⟩)
      have hrat : 1 + 3 * ε / 4 ≤ (1 - ε / 8) * (1 + ε) := by nlinarith only [mul_nonneg hε.le (sub_nonneg.mpr hε₁)]
      have hh : W e < (1 - ε / 8) * ((1 + ε) * m * ((A.card : ℝ) * B.card)) := by
        dsimp only [W]; rw [← hcod]
        exact (mul_lt_mul_of_pos_right hn (mul_pos ha hb)).trans_le (by nlinarith only [mul_le_mul_of_nonneg_right hrat (mul_nonneg hm.le (mul_pos ha hb).le)])
      have hp0 : p ≠ 0 := by intro h; subst p; simp at hp_thr; linarith only [hp_thr, hε₁]
      have hpow := pow_lt_pow_left₀ hh (by positivity) hp0; rw [mul_pow] at hpow
      exact mem_filter.mpr ⟨hep, hpow.trans_le ((mul_le_mul_of_nonneg_right hp_thr (by positivity)).trans_eq (by ring))⟩
    have hbnd : (bad.card : ℝ) < ε / 16 * U.card * V.card := (Nat.cast_le.mpr (card_le_card hsub)).trans_lt hbad
    have hpart : (((U ×ˢ V).filter fun e => e.1 - e.2 ∈ S).card : ℝ) + bad.card = U.card * V.card := by
      exact_mod_cast (by simpa only [bad, card_product] using card_filter_add_card_filter_not (s := U ×ˢ V) (p := fun e => e.1 - e.2 ∈ S))
    have H := difference_distribution U V (fun z => if z ∈ S then (1 : ℝ) else 0)
    simp only [ite_mul, one_mul, zero_mul, ← sum_filter, filter_mem_eq_inter, univ_inter, sum_const, nsmul_eq_mul, mul_one] at H
    rw [H, le_div_iff₀ (mul_pos hu hv)]; linarith only [hbnd, hpart]
  have hS_ne : S.Nonempty := by by_contra! h; simp [h] at hconc; linarith only [hconc, hε₁]
  have hS_card : (S.card : ℝ) ≤ 2 * B₁.carrier.card := by
    have hsub : S ⊆ (B₁.dilate (1 + τ)).carrier := fun z hz => by
      obtain ⟨x, hx, y, hy, rfl⟩ := mem_sub.mp (filter_subset _ _ hz)
      exact BohrSet.sub_mem_dilate (by simpa using hU hx) (hnarrow (hV hy))
    exact (Nat.cast_le.mpr (card_le_card hsub)).trans (B₁.card_widen_le_two hreg₁ hτ)
  have hnegV_sub : -V ⊆ B₂.carrier := fun x hx => by obtain ⟨y, hy, rfl⟩ := mem_neg.mp hx; exact BohrSet.neg_mem_iff.mpr (hV hy)
  let d2 : ℝ≥0 := (max B₂.rank 1 : ℕ)
  have hd2_1 : 1 ≤ d2 := by dsimp [d2]; exact_mod_cast le_max_right B₂.rank 1
  let σ : ℝ≥0 := 1 / (100 * d2)
  obtain ⟨u0, hu0, hu0_1, hCreg⟩ := (B₂.dilate σ).exists_regular_dilate
  let C := (B₂.dilate σ).dilate u0
  have hCsmall : ((-V + C.carrier).card : ℝ) ≤ (2 * B₂.carrier.card / ((-V).card : ℝ)) * (-V).card := by
    rw [div_mul_cancel₀ _ (by rw [card_neg]; exact hv.ne')]
    have hsub : -V + C.carrier ⊆ (B₂.dilate (1 + σ)).carrier := fun x hx => by
      obtain ⟨a, ha', b, hb', rfl⟩ := mem_add.mp hx
      exact BohrSet.add_mem_dilate (by simpa using hnegV_sub ha')
        (B₂.carrier_mono (mul_le_of_le_one_left zero_le hu0_1) (by simpa [C] using hb'))
    exact (Nat.cast_le.mpr (card_le_card hsub)).trans (B₂.card_widen_le_two hreg₂ le_rfl)
  let v := Real.sqrt ((A.card : ℝ) * B.card)
  have hvpos : 0 < v := Real.sqrt_pos_of_pos (mul_pos ha hb)
  have hamb : m * v ≤ 1 := by
    rw [← Real.sqrt_sq hm.le, ← Real.sqrt_mul (sq_nonneg _)]
    exact Real.sqrt_le_one.mpr (by nlinarith only [mul_le_one₀ ha₁ (mul_pos hb hm).le hb₁])
  have hν_eq : (ν : ℝ) = ε * m * v / 64 := Real.coe_toNNReal _ (by positivity)
  have hν_pos : 0 < (ν : ℝ) := by rw [hν_eq]; positivity
  have hν_le1 : (ν : ℝ) ≤ 1 := by rw [hν_eq]; linarith only [mul_le_mul_of_nonneg_left hamb hε.le, hε₁]
  let r := smoothingLength ν
  have hr_ne : r ≠ 0 := (Nat.ceil_pos.mpr (div_pos (Real.log_pos ((lt_div_iff₀ hν_pos).mpr (by linarith only [hν_le1]))) (Real.log_pos (by norm_num)))).ne'
  have hr_bd : 2 * (1 / 2 : ℝ) ^ r ≤ ν := by
    have hl : 0 < Real.log 2 := Real.log_pos (by norm_num)
    have H : Real.log (2 / (ν : ℝ)) ≤ (r : ℝ) * Real.log 2 := (div_le_iff₀ hl).mp (Nat.le_ceil (Real.log (2 / (ν : ℝ)) / Real.log 2))
    have hpow := Real.exp_le_exp.mpr H
    rw [Real.exp_log (by positivity), Real.exp_nat_mul, Real.exp_log (by norm_num)] at hpow
    rw [div_pow, one_pow, ← div_eq_mul_one_div, div_le_iff₀ (by positivity)]
    linarith only [(div_le_iff₀ hν_pos).mp hpow]
  have hρC : ρ / (200 * d2) ≤ 1 := (div_le_iff₀ (by positivity)).mpr (by linarith only [hρ, hd2_1])
  have hCflat : ∀ γ ∈ C.frequencies, ρ / (200 * d2) ≤ C.width γ := fun γ hγ =>
    (show ρ / (200 * d2) = 1 / 2 * (σ * ρ) by dsimp [σ]; field_simp; ring).trans_le
      (mul_le_mul hu0 (mul_le_mul_of_nonneg_left (hwidth γ hγ) zero_le) zero_le zero_le)
  have hKpos : 0 < 2 * (B₂.carrier.card : ℝ) / ((-V).card : ℝ) :=
    div_pos (mul_pos (by norm_num) (Nat.cast_pos.mpr B₂.carrier_nonempty.card_pos)) (by rw [card_neg]; exact hv)
  obtain ⟨X, D, R, ρ', hX, hR, hRF, hDcard, hRflat, hRwidth, hphase, happrox⟩ :=
    asymmetric_structured_sampling C hCreg (-V) (-S) U (by simpa using hVne) (by simpa using hS_ne) hUne
      (by positivity : 0 < ε / 16) hKpos hCsmall r hr_ne (ρ / (200 * d2)) ν hρC (by exact_mod_cast hν_le1) hCflat
  have hK1 : 1 ≤ 2 * (B₂.carrier.card : ℝ) / ((-V).card : ℝ) := by
    rw [card_neg, le_div_iff₀ hv]
    linarith only [hv, show (V.card : ℝ) ≤ B₂.carrier.card from Nat.cast_le.mpr (card_le_card hV)]
  have hD_le : sampleDimensionBound (-S) U (ε / 16) (2 * B₂.carrier.card / (-V).card) r ≤ d' := by
    have hSU : ((-S).card : ℝ) / U.card ≤ 8 / ((A.card : ℝ) * m) ^ p := by
      rw [card_neg, div_le_div_iff₀ hu (pow_pos (mul_pos ha hm) _)]
      linarith only [hU_lb, mul_le_mul_of_nonneg_right hS_card (pow_pos (mul_pos ha hm) p).le]
    have hK_le : 2 * (B₂.carrier.card : ℝ) / ((-V).card : ℝ) ≤ 8 / ((B.card : ℝ) * m) ^ p := by
      rw [card_neg, div_le_div_iff₀ hv (pow_pos (mul_pos hb hm) _)]; linarith only [hV_lb]
    have hmin : (min 1 ((U.card : ℝ) / (-S).card))⁻¹ ≤ 8 / ((A.card : ℝ) * m) ^ p := by
      by_cases hh : 1 ≤ (U.card : ℝ) / (-S).card
      · rw [min_eq_left hh, inv_one, le_div_iff₀ (pow_pos (mul_pos ha hm) _)]
        linarith only [pow_le_one₀ (mul_pos ha hm).le ha₁ (n := p)]
      · rw [min_eq_right (le_of_not_ge hh), inv_div]; exact hSU
    have hq := Real.log_le_log (inv_pos.mpr (lt_min zero_lt_one (div_pos hu (by rw [card_neg]; exact Nat.cast_pos.mpr hS_ne.card_pos)))) hmin
    have hklog := Real.log_le_log (zero_lt_one.trans_le hK1) hK_le
    have hlogK := Real.log_nonneg hK1
    unfold d' momentRankBudget sampleDimensionBound almostPeriodSamples; dsimp only
    exact Nat.add_le_add_right (Nat.ceil_mono (by gcongr)) 1
  refine ⟨D, R, ρ', hDcard.trans hD_le, hR, hRF, hRflat, ?_, ?_⟩
  · have hstep : ρ * ν / (80000000 * d2 ^ 3 * (2 * (d' : ℝ≥0) + 1)) ≤
        ρ / (200 * d2) * ν / (400000 * d2 ^ 2 * (2 * (sampleDimensionBound (-S) U (ε / 16) (2 * B₂.carrier.card / (-V).card) r : ℝ≥0) + 1)) := by
      have heq : ρ * ν / (80000000 * d2 ^ 3 * (2 * (d' : ℝ≥0) + 1)) =
          ρ / (200 * d2) * ν / (400000 * d2 ^ 2 * (2 * (d' : ℝ≥0) + 1)) := by field_simp; ring
      rw [heq]; gcongr
    exact hstep.trans (by simpa [C, d2] using hRwidth)
  · let w := massConv (uniformMass (-V)) (uniformMass U)
    have pw := massConv_probability _ _ (uniformMass_nonneg (-V)) (uniformMass_nonneg U)
      (sum_uniformMass (by simpa using hVne : (-V).Nonempty)) (sum_uniformMass hUne)
    have ps : (∀ z, 0 ≤ smoothMass (uniformMass X) w r z) ∧ ∑ z, smoothMass (uniformMass X) w r z = 1 := by
      induction r with
      | zero => exact pw
      | succ n ih => exact massConv_probability _ _ (uniformMass_nonneg X) ih.1 (sum_uniformMass hX) ih.2
    have htr := sample_mass_transfer (-V) U S X r (happrox 0)
    refine density_gain_of_smoothed_pairing (smoothMass (uniformMass X) w r) (uniformMass Bt) (uniformMass A)
      R.carrier S R.carrier_nonempty ps.1 (uniformMass_nonneg Bt) (uniformMass_nonneg A) ps.2 (sum_uniformMass hBt_ne)
      hε hε₁ hm.le (by dsimp only [w]; dsimp only at htr; linarith only [hconc, htr]) (fun z hz => (mem_filter.mp hz).2) fun b hb => ?_
    refine (smoothed_pairing_variation A Bt X w pw.1 pw.2 r b hν_pos.le (hphase b hb)).trans ?_
    rw [hBt_card]; exact (div_le_iff₀ hvpos).mpr (by linarith only [hν_eq, hr_bd, hvpos])

private theorem local_window_translate {G : Type*} [Fintype G] [AddCommGroup G] [DecidableEq G]
    (B : BohrSet G) (hB : B.Regular) (δ : ℝ≥0) (k : ℕ) (hk : (k : ℝ≥0) * δ ≤ 1 / (100 * (max B.rank 1 : ℕ) : ℝ≥0))
    (ν h : G → ℝ) (hν : ∀ x, 0 ≤ ν x) (hν₁ : ∑ x, ν x = 1) (hsupp : ∀ x, ν x ≠ 0 → x ∈ k • (B.dilate δ).carrier) (hh : ∀ x, 0 ≤ h x) :
    ∃ t, ∑ x ∈ B.carrier, h x ≤ 2 * (B.carrier.card : ℝ) * ∑ x, ν x * h (t + x) := by
  let W := (B.dilate (1 + k * δ)).carrier
  have hdom (x : G) : uniformMass B.carrier x ≤ 2 * massConv ν (uniformMass W) x := by
    rw [massConv_comm]; exact B.uniformMass_le_two_conv hB δ k hk ν hν hν₁ hsupp x
  obtain ⟨t, ht⟩ := exists_translate_of_mass_le_conv _ _ _ h hh (uniformMass_nonneg W)
    (sum_uniformMass (B.dilate _).carrier_nonempty) hdom
  have hs : (∑ x, h x * uniformMass B.carrier x) = (∑ x ∈ B.carrier, h x) / B.carrier.card := by
    simp only [uniformMass, mul_ite, mul_zero, ← sum_filter, filter_mem_eq_inter, univ_inter, div_eq_mul_inv, sum_mul]
  have he : (∑ x, h x * ν (x - t)) = ∑ x, ν x * h (t + x) :=
    (Fintype.sum_equiv (Equiv.addLeft t) _ _ fun _ => by simp [mul_comm]).symm
  rw [hs, he] at ht
  exact ⟨t, by linarith only [(div_le_iff₀ (Nat.cast_pos.mpr B.carrier_nonempty.card_pos : 0 < (B.carrier.card : ℝ))).mp ht]⟩

theorem BohrSet.regular_scale_sequence {G : Type*} [Fintype G] [AddCommGroup G] (B : BohrSet G) (lam : ℝ≥0) :
    ∃ r : ℕ → ℝ≥0, r 0 = 1 ∧ (∀ i, (B.dilate (r (i + 1))).Regular) ∧ ∀ i j : ℕ, (lam / 2) ^ j * r i ≤ r (i + j) ∧ r (i + j) ≤ lam ^ j * r i := by
  have step (s : ℝ≥0) : ∃ u, (lam / 2) * s ≤ u ∧ u ≤ lam * s ∧ (B.dilate u).Regular := by
    obtain ⟨a, ha, ha₁, h⟩ := (B.dilate (lam * s)).exists_regular_dilate
    exact ⟨a * (lam * s), (show (lam / 2) * s = 1 / 2 * (lam * s) by ring).trans_le (by gcongr), mul_le_of_le_one_left zero_le ha₁, by simpa using h⟩
  choose f hlo hhi hreg using step
  let r (i : ℕ) : ℝ≥0 := f^[i] 1
  have next (i : ℕ) : r (i + 1) = f (r i) := Function.iterate_succ_apply' f i 1
  refine ⟨r, rfl, fun i => next i ▸ hreg _, fun i j => ?_⟩
  induction j with
  | zero => simp
  | succ j ih =>
    simp only [Nat.add_succ i j, show r (i + j).succ = f (r (i + j)) from next _, pow_succ]
    exact ⟨((show (lam / 2) ^ j * (lam / 2) * r i = (lam / 2) * ((lam / 2) ^ j * r i) by ring).trans_le (by gcongr; exact ih.1)).trans (hlo _),
      (hhi _).trans ((mul_le_mul_of_nonneg_left ih.2 zero_le).trans_eq (by ring))⟩

noncomputable def translatedDensity {G : Type*} [Fintype G] [AddCommGroup G] [DecidableEq G] (A T : Finset G) (x : G) : ℝ :=
  ∑ y, uniformMass T y * if x + y ∈ A then 1 else 0

theorem translatedDensity_eq_card {G : Type*} [Fintype G] [AddCommGroup G] [DecidableEq G] (A T : Finset G) (x : G) :
    translatedDensity A T x = ((T.filter fun y => x + y ∈ A).card : ℝ) / T.card := by
  unfold translatedDensity; simp only [uniformMass, mul_ite, mul_one, mul_zero, ← sum_filter]
  rw [sum_const, nsmul_eq_mul, div_eq_mul_inv]; congr 3; ext y; simp [and_comm]

theorem BohrSet.simultaneous_translate {G I : Type*} [Fintype G] [AddCommGroup G] [DecidableEq G] [Fintype I] [Nonempty I]
    (B : BohrSet G) (hB : B.Regular) (A : Finset G) (ha : A.Nonempty) (hA : A ⊆ B.carrier)
    (T : I → Finset G) (ht : ∀ i, (T i).Nonempty) {τ : ℝ≥0} (hτ : τ ≤ 1 / (100 * (max B.rank 1 : ℕ) : ℝ≥0))
    (hT : ∀ i, T i ⊆ (B.dilate τ).carrier) {η : ℝ} (hη : 200 * ((max B.rank 1 : ℕ) : ℝ) * τ ≤ η) :
    let α := (A.card : ℝ) / B.carrier.card
    (∃ x, ∀ i, |translatedDensity A (T i) x - α| ≤ 2 * Fintype.card I * η) ∨ ∃ x i, α + η ≤ translatedDensity A (T i) x := by
  classical
  intro α
  by_cases h : ∃ x i, α + η ≤ translatedDensity A (T i) x
  · exact Or.inr h
  push Not at h
  have hmean (i : I) : α - 200 * ((max B.rank 1 : ℕ) : ℝ) * τ ≤ ∑ x, uniformMass B.carrier x * translatedDensity A (T i) x := by
    let f (y : G) := ∑ x, uniformMass B.carrier x * if x + y ∈ A then (1 : ℝ) else 0
    have hpt (y : G) (hy : y ∈ T i) : α - 200 * ((max B.rank 1 : ℕ) : ℝ) * τ ≤ f y := by
      have hid : f y = A.card * massConv (uniformMass B.carrier) (uniformMass A) y := by
        simp only [f, massConv, mul_sum]
        refine Fintype.sum_equiv (Equiv.addRight y) _ _ fun x => ?_
        change _ = A.card * (uniformMass B.carrier (y - (x + y)) * uniformMass A (x + y))
        rw [show y - (x + y) = -x by abel, show uniformMass B.carrier (-x) = uniformMass B.carrier x by simp only [uniformMass, BohrSet.neg_mem_iff]]
        by_cases h' : x + y ∈ A
        · simp only [if_pos h', uniformMass, mul_one]; field_simp
        · simp [uniformMass, h']
      have H := mul_le_mul_of_nonneg_left (abs_le.mp (B.uniformMass_conv_error hB A ha hA hτ (hT i hy))).1 (Nat.cast_pos.mpr ha.card_pos).le
      rw [hid, show α = A.card * (B.carrier.card : ℝ)⁻¹ by rfl]
      field_simp at H; simp only [one_div] at H; linarith only [H]
    have hsum := sum_le_sum (s := univ) fun y _ => show uniformMass (T i) y * (α - 200 * ((max B.rank 1 : ℕ) : ℝ) * τ) ≤ uniformMass (T i) y * f y from by
      by_cases hy : y ∈ T i
      · exact mul_le_mul_of_nonneg_left (hpt y hy) (uniformMass_nonneg _ _)
      · simp [uniformMass, hy]
    rw [← sum_mul, sum_uniformMass (ht i), one_mul] at hsum
    refine hsum.trans_eq ?_
    simp only [translatedDensity, f, mul_sum]; rw [sum_comm]
    exact sum_congr rfl fun _ _ => sum_congr rfl fun _ _ => by ring
  let d (x : G) (i : I) := α + η - translatedDensity A (T i) x
  obtain ⟨x, _, hx⟩ := exists_min_image univ (fun x => ∑ i, d x i) univ_nonempty
  have htot : ∑ i, d x i ≤ 2 * Fintype.card I * η :=
    calc _ = ∑ y, uniformMass B.carrier y * ∑ i, d x i := by rw [← sum_mul, sum_uniformMass B.carrier_nonempty, one_mul]
      _ ≤ ∑ y, uniformMass B.carrier y * ∑ i, d y i := sum_le_sum fun y hy => mul_le_mul_of_nonneg_left (hx y hy) (uniformMass_nonneg _ _)
      _ = ∑ i, (α + η - ∑ y, uniformMass B.carrier y * translatedDensity A (T i) y) := by
        simp only [mul_sum]; rw [sum_comm]; exact sum_congr rfl fun _ _ => by simp only [d, mul_sub, sum_sub_distrib, ← sum_mul, sum_uniformMass B.carrier_nonempty, one_mul]
      _ ≤ ∑ _i : I, 2 * η := sum_le_sum fun i _ => by linarith only [hmean i, hη]
      _ = _ := by simp; ring
  have hη0 : 0 ≤ η := (by positivity : 0 ≤ 200 * ((max B.rank 1 : ℕ) : ℝ) * (τ : ℝ)).trans hη
  refine Or.inl ⟨x, fun i => abs_le.mpr ⟨?_, ?_⟩⟩
  · have hl := (single_le_sum (f := d x) (fun j _ => sub_nonneg.mpr (h x j).le) (mem_univ i)).trans htot
    dsimp [d] at hl; linarith only [hl, hη0]
  · have hi : (1 : ℝ) ≤ Fintype.card I := by exact_mod_cast Fintype.card_pos (α := I)
    nlinarith only [mul_le_mul_of_nonneg_right hi hη0, h x i, hη0]

theorem moment_of_weighted_graph_gap {X : Type*} [Fintype X] (W J : X → ℝ) (p : ℕ) (hp : 0 < p)
    (hw : ∀ x, 0 ≤ W x) (hwmean : (𝔼 x, W x) ≤ 2) (hwmax : ∀ x, W x ≤ 2 ^ p) {η : ℝ} (hη : 0 < η)
    (hgap : η ≤ |𝔼 x, W x * J x|) : (η / 8) ^ p ≤ 𝔼 x, |J x| ^ p := by
  let c := η / 4; have hc : 0 < c := by positivity
  let g (x : X) := |J x| / c
  have hmean := expect_le_expect (s := univ) fun x _ =>
    show W x * g x ≤ W x + 2 ^ p * g x ^ p from by
      rcases le_total (g x) 1 with h | h
      · exact (mul_le_of_le_one_right (hw x) h).trans (le_add_of_nonneg_right (mul_nonneg (by positivity) (pow_nonneg (div_nonneg (abs_nonneg _) hc.le) _)))
      · exact (mul_le_mul (hwmax x) (by simpa using pow_le_pow_right₀ h hp) (div_nonneg (abs_nonneg _) hc.le) (by positivity)).trans (le_add_of_nonneg_left (hw _))
  rw [expect_add_distrib, ← mul_expect] at hmean
  have hlow : η ≤ c * (𝔼 x, W x * g x) := hgap.trans ((abs_expect_le univ _).trans_eq
    (by rw [mul_expect]; exact expect_congr rfl fun x _ => by rw [abs_mul, abs_of_nonneg (hw x)]; dsimp [g]; field_simp))
  have hsc : 4 ≤ 𝔼 x, W x * g x := le_of_mul_le_mul_left ((show c * 4 = η by dsimp [c]; ring).trans_le hlow) hc
  have heq : (𝔼 x, g x ^ p) = (𝔼 x, |J x| ^ p) / c ^ p := by simp only [g, div_eq_mul_inv, mul_pow, inv_pow, ← expect_mul]
  rw [heq] at hmean
  have hl : 1 ≤ (2 : ℝ) ^ p * ((𝔼 x, |J x| ^ p) / c ^ p) := by linarith only [hmean, hwmean, hsc]
  rw [← mul_div_assoc, le_div_iff₀ (pow_pos hc _), one_mul] at hl
  rw [show η / 8 = c / 2 by dsimp [c]; ring, div_pow, div_le_iff₀ (by positivity)]; linarith only [hl]

private lemma add_moment_bounds {V : Type*} [Fintype V] (f g : V → ℝ) {q : ℕ} (hq : Even q) {a b : ℝ} (ha : 0 < a) (hb : 0 < b)
    (hf : (𝔼 x, f x ^ q) ≤ a ^ q) (hg : (𝔼 x, g x ^ q) ≤ b ^ q) : (𝔼 x, (f x + g x) ^ q) ≤ (a + b) ^ q := by
  let u := a / (a + b); let v := b / (a + b)
  have hp : 0 < a + b := by positivity
  have hu : 0 ≤ u := div_nonneg ha.le hp.le
  have hv : 0 ≤ v := div_nonneg hb.le hp.le
  have huv : u + v = 1 := by dsimp [u, v]; field_simp
  have H := expect_le_expect (s := univ) fun x _ => by
    have h := (hq.convexOn_pow (𝕜 := ℝ)).2 (Set.mem_univ (f x / a)) (Set.mem_univ (g x / b)) hu hv huv
    simp only [smul_eq_mul] at h
    rw [show u * (f x / a) + v * (g x / b) = (f x + g x) / (a + b) by dsimp [u, v]; field_simp, div_pow] at h
    exact h.trans_eq (by rw [div_pow, div_pow]; ring : u * (f x / a) ^ q + v * (g x / b) ^ q = u / a ^ q * f x ^ q + v / b ^ q * g x ^ q)
  simp only [div_eq_mul_inv, ← expect_mul, expect_add_distrib, ← mul_expect] at H
  have hh := add_le_add (mul_le_mul_of_nonneg_left hf (div_nonneg hu (pow_pos ha q).le))
    (mul_le_mul_of_nonneg_left hg (div_nonneg hv (pow_pos hb q).le))
  simp only [div_mul_cancel₀ _ (pow_pos ha q).ne', div_mul_cancel₀ _ (pow_pos hb q).ne', huv] at hh
  exact (div_le_one (pow_pos hp q)).mp (by simpa only [div_eq_mul_inv] using H.trans (by simpa only [div_eq_mul_inv] using hh))

theorem centered_grid_upper {X Y : Type*} [Fintype X] [Nonempty X] [Fintype Y] [Nonempty Y]
    (F : X → Y → ℝ) (D : X → ℝ) (hD : ∀ x, D x = 𝔼 y, F x y) {q : ℕ} (hq : Even q) {δ : ℝ} (hδ : 0 < δ)
    (hgrid : twoRowGridMoment F q ≤ (1 + δ) ^ (2 * q)) (hdeg : (𝔼 x, (D x - 1) ^ q) ≤ δ ^ q) :
    twoRowGridMoment (fun x y => F x y - D x + 1) q ≤ (1 + 2 * δ) ^ (2 * q) := by
  have htr (J : X → Y → ℝ) : twoRowGridMoment J q = 𝔼 z : X × X, rowGram J z.1 z.2 ^ q := by
    simp [twoRowGridMoment, expect, Algebra.smul_def, ← mul_sum, sq]
  let E (x : X) := 1 - D x
  have hE : (𝔼 x, E x ^ q) ≤ δ ^ q := by simpa only [E, show ∀ x, 1 - D x = -(D x - 1) from fun _ => by ring, hq.neg_pow] using hdeg
  have hrow : (𝔼 x, D x ^ q) ≤ (1 + δ) ^ q := by simpa using add_moment_bounds (fun _ : X => (1 : ℝ)) (fun x => D x - 1) hq (by norm_num) hδ (by simp) hdeg
  have H₁ : (𝔼 z : X × X, E z.1 ^ q) ≤ δ ^ q := by
    rw [show (𝔼 z : X × X, E z.1 ^ q) = 𝔼 x : X, 𝔼 _y : X, E x ^ q from by simpa using expect_product univ univ (fun z : X × X => E z.1 ^ q)]
    simpa only [Fintype.expect_const] using hE
  have H₂ : (𝔼 z : X × X, (D z.1 * E z.2) ^ q) ≤ ((1 + δ) * δ) ^ q := by
    rw [show (𝔼 z : X × X, (D z.1 * E z.2) ^ q) = 𝔼 x : X, 𝔼 y : X, (D x * E y) ^ q from by simpa using expect_product univ univ (fun z : X × X => (D z.1 * E z.2) ^ q)]
    simp only [mul_pow, ← mul_expect, ← expect_mul]
    exact mul_le_mul hrow hE (expect_nonneg fun _ _ => hq.pow_nonneg _) (by positivity)
  rw [htr, pow_mul] at hgrid ⊢
  have H := add_moment_bounds _ _ hq (by positivity : 0 < (1 + δ) ^ 2) (by positivity) hgrid (add_moment_bounds _ _ hq hδ (mul_pos (by positivity : 0 < 1 + δ) hδ) H₁ H₂)
  have hgram (x z : X) : rowGram (fun x y => F x y - D x + 1) x z = rowGram F x z + (E x + D x * E z) := by
    have mean (h : Y → ℝ) : (∑ y, h y) / (Fintype.card Y : ℝ) = 𝔼 y, h y := by simp [expect, Algebra.smul_def, div_eq_mul_inv, mul_comm]
    simp only [rowGram, mean]
    have id (y : Y) : (F x y - D x + 1) * (F z y - D z + 1) = F x y * F z y + E x * F z y + E z * F x y + E x * E z := by dsimp [E]; ring
    simp only [id, expect_add_distrib, ← mul_expect, Fintype.expect_const, ← hD]; dsimp [E]; ring
  simp_rw [hgram]; exact H.trans (pow_le_pow_left₀ (by positivity) (by nlinarith only [sq_nonneg δ]) _)

theorem local_increment_of_discrepancy {P : ℕ} [NeZero P]
    (B D U V : BohrSet (ZMod P)) (hB : B.Regular) (hD : D.Regular) (hu : U.Regular) (hv : V.Regular)
    (A₁ A₂ C : Finset (ZMod P)) (ha₁ : A₁.Nonempty) (ha₂ : A₂.Nonempty) (hc : C.Nonempty)
    (hA₁ : A₁ ⊆ B.carrier) (hA₂ : A₂ ⊆ B.carrier) (hC : C ⊆ D.carrier)
    (τ δ σ : ℝ≥0) (hτ : τ ≤ 1 / (100 * (max B.rank 1 : ℕ) : ℝ≥0))
    (hDB : D.carrier ⊆ (B.dilate τ).carrier) (hδ : 4 * δ ≤ 1 / (100 * (max D.rank 1 : ℕ) : ℝ≥0))
    (hU : U.carrier ⊆ (D.dilate δ).carrier) (hV : V.carrier ⊆ (D.dilate δ).carrier)
    (hσ : σ ≤ 1 / (100 * (max U.rank 1 : ℕ) : ℝ≥0)) (hVU : V.carrier ⊆ (U.dilate σ).carrier)
    {ε α : ℝ} (hε : 0 < ε) (hε₁ : ε ≤ 1) (hα : 0 < α) (hα₁ : α ≤ 1)
    (hdens : ∀ A ∈ [A₁, A₂], α * B.carrier.card ≤ A.card)
    (hsmall : 200 * ((max B.rank 1 : ℕ) : ℝ) * τ ≤ ε * α / 100)
    (ρ : ℝ≥0) (hρ : ρ ≤ 1) (hwidth : ∀ γ ∈ V.frequencies, ρ ≤ V.width γ)
    (hgap : C.card * (ε / (B.carrier.card : ℝ)) ≤ |∑ x ∈ C, (differenceMass A₁ A₂ x - (B.carrier.card : ℝ)⁻¹)|) :
    let m := (B.carrier.card : ℝ)⁻¹
    let e := ε / 16
    ∃ A ∈ [A₁, A₂], ∃ p : ℕ,
      (p : ℝ) ≤ 8 * Real.log (32 / e) / e + 8 * (2 + Real.log (2 * D.carrier.card / (C.card : ℝ)) / Real.log (5 / 4)) / ε ∧
      let ν := (e * m * Real.sqrt ((A.card : ℝ) * A.card) / 64).toNNReal
      let d' := momentRankBudget (A.card * m) (A.card * m) e p (smoothingLength ν)
      ∃ (Δ : Finset (AddCharacter (ZMod P))) (R : BohrSet (ZMod P)) (ρ' : ℝ≥0),
        Δ.card ≤ d' ∧ R.Regular ∧ R.frequencies = V.frequencies ∪ Δ ∧ (∀ γ, R.width γ = ρ') ∧
        ρ * ν / (80000000 * (max V.rank 1 : ℕ) ^ 3 * (2 * (d' : ℝ≥0) + 1)) ≤ ρ' ∧
        ∃ x, (1 + ε / 32) * m ≤ massConv (uniformMass A) (uniformMass R.carrier) x := by
  intro m e
  have he : 0 < e := div_pos hε (by norm_num)
  have he₁ : e ≤ 1 := by dsimp [e]; linarith only [hε₁]
  have hn : 0 < (B.carrier.card : ℝ) := Nat.cast_pos.mpr B.carrier_nonempty.card_pos
  have hm : 0 < m := inv_pos.mpr hn
  -- Choose even p0 with 2 |D| ≤ (5/4)^p0 |C|
  have hCc : 0 < (C.card : ℝ) := Nat.cast_pos.mpr hc.card_pos
  let LC := Real.log (2 * D.carrier.card / (C.card : ℝ)); let d54 := Real.log (5 / 4)
  have hd54 : 0 < d54 := Real.log_pos (by norm_num)
  have hLC : 0 < LC := Real.log_pos ((lt_div_iff₀ hCc).mpr (by linarith only [hCc, show (C.card : ℝ) ≤ D.carrier.card from Nat.cast_le.mpr (card_le_card hC)]))
  let q0 : ℕ := ⌈LC / (2 * d54)⌉₊; let p0 := 2 * q0
  have hp0 : 0 < p0 := by have := Nat.ceil_pos.mpr (div_pos hLC (by positivity : 0 < 2 * d54)); omega
  have hp0_ev : Even p0 := even_two_mul _
  have hp0_ub : (p0 : ℝ) ≤ 2 + LC / d54 := by
    have h := (lt_div_iff₀ (by positivity : 0 < 2 * d54)).mp (show (q0 : ℝ) - 1 < LC / (2 * d54) by linarith only [Nat.ceil_lt_add_one (a := LC / (2 * d54)) (by positivity)])
    have hh := (le_div_iff₀ hd54).mpr (by linarith only [h] : (2 * (q0 : ℝ) - 2) * d54 ≤ LC)
    dsimp [p0]; push_cast; linarith only [hh]
  have hsize : 2 * (D.carrier.card : ℝ) ≤ (5 / 4 : ℝ) ^ p0 * C.card := by
    have hlow := (div_le_iff₀ (by positivity : 0 < 2 * d54)).mp (Nat.le_ceil (LC / (2 * d54)))
    have H := Real.exp_le_exp.mpr (show LC ≤ (p0 : ℝ) * d54 by dsimp [p0]; push_cast; linarith only [hlow])
    dsimp [LC, d54] at H; rw [Real.exp_log (div_pos (mul_pos (by norm_num) (Nat.cast_pos.mpr D.carrier_nonempty.card_pos)) hCc), Real.exp_nat_mul, Real.exp_log (by norm_num)] at H
    exact (div_le_iff₀ hCc).mp H
  -- Centering bound for A₁ and -A₂
  have hnegA2 : -A₂ ⊆ B.carrier := fun y hy => BohrSet.neg_mem_iff.mp (hA₂ (by simpa using hy : -y ∈ A₂))
  have hbd (A : Finset (ZMod P)) (ha : α * B.carrier.card ≤ A.card) :
      B.carrier.card * (200 * ((max B.rank 1 : ℕ) : ℝ) * τ) * ((A.card : ℝ)⁻¹ + (A.card : ℝ)⁻¹ + m) ≤ ε / 32 := by
    have ha' := lt_of_lt_of_le (mul_pos hα hn) ha
    let u : ℝ := 200 * ((max B.rank 1 : ℕ) : ℝ) * τ
    have hpt : (B.carrier.card : ℝ) * u * (A.card : ℝ)⁻¹ ≤ ε / 100 :=
      (div_le_iff₀ ha').mpr ((mul_le_mul_of_nonneg_left hsmall hn.le).trans
        ((show B.carrier.card * (ε * α / 100) = ε / 100 * (α * B.carrier.card) by ring).trans_le (mul_le_mul_of_nonneg_left ha (by positivity))))
    have hu' : u ≤ ε / 100 := hsmall.trans (by nlinarith only [mul_le_mul_of_nonneg_left hα₁ hε.le])
    have hid : B.carrier.card * u * m = u := by dsimp [m]; field_simp
    change B.carrier.card * u * _ ≤ _; linarith only [hid, hpt, hu', hε]
  let lc (A : Finset (ZMod P)) (x : ZMod P) := Real.sqrt B.carrier.card * (uniformMass A x - uniformMass B.carrier x)
  have hlc_conv (S T : Finset (ZMod P)) (x : ZMod P) :
      massConv (lc S) (lc T) x = B.carrier.card * massConv (uniformMass S - uniformMass B.carrier) (uniformMass T - uniformMass B.carrier) x := by
    simp only [massConv, lc, Pi.sub_apply, mul_sum]
    exact sum_congr rfl fun _ _ => by rw [mul_mul_mul_comm, ← sq, Real.sq_sqrt (Nat.cast_nonneg _)]
  have hdiff_conv (S T : Finset (ZMod P)) (x : ZMod P) : differenceMass S T x = massConv (uniformMass S) (uniformMass (-T)) x :=
    Fintype.sum_equiv (Equiv.neg _) _ _ fun _ => by simp [uniformMass, add_comm, mul_comm]
  -- Lift gap to 2|D|(3ε/4)^p0 ≤ ∑_{D} |massConv (lc A₁) (lc (-A₂))|^p0
  let f := massConv (lc A₁) (lc (-A₂))
  have hl_D : 2 * D.carrier.card * (3 * ε / 4) ^ p0 ≤ ∑ x ∈ D.carrier, |f x| ^ p0 := by
    let g (x : ZMod P) := (B.carrier.card : ℝ) * (massConv (uniformMass A₁) (uniformMass (-A₂)) x - m)
    have hdist (x : ZMod P) (hx : x ∈ C) : |g x - f x| ≤ ε / 32 := by
      dsimp [g, f]; rw [hlc_conv, ← mul_sub, abs_mul, abs_of_pos hn]
      have H := mul_le_mul_of_nonneg_left (B.centering_error hB ha₁ (by simpa using ha₂) hA₁ hnegA2 hτ (hDB (hC hx))) hn.le
      have h1 := hbd A₁ (hdens A₁ (by simp)); have h2 := hbd (-A₂) (by simpa using hdens A₂ (by simp))
      dsimp [m] at h1 h2; linarith only [H, h1, h2]
    have hmg : C.card * ε ≤ |∑ x ∈ C, g x| := by
      simp only [g, ← mul_sum, abs_mul, abs_of_pos hn]
      exact ((show C.card * ε = B.carrier.card * (C.card * (ε / B.carrier.card)) by field_simp).trans_le
        (mul_le_mul_of_nonneg_left (by simpa only [hdiff_conv] using hgap) hn.le))
    have herr : |∑ x ∈ C, g x - ∑ x ∈ C, f x| ≤ C.card * (ε / 32) := by
      rw [← sum_sub_distrib]; exact (abs_sum_le_sum_abs _ _).trans ((sum_le_sum hdist).trans_eq (by simp))
    have hmf : C.card * ((5 / 4) * (3 * ε / 4)) ≤ |∑ x ∈ C, f x| := by
      have htri := abs_add_le ((∑ x ∈ C, g x) - ∑ x ∈ C, f x) (∑ x ∈ C, f x); rw [sub_add_cancel] at htri
      linarith only [htri, herr, hmg, mul_nonneg (Nat.cast_nonneg (α := ℝ) C.card) hε.le]
    have H := Real.pow_arith_mean_le_arith_mean_pow_of_even C (fun _ => (C.card : ℝ)⁻¹) f (fun _ _ => by positivity) (by simp [hCc.ne']) hp0_ev
    simp only [← div_eq_inv_mul, ← sum_div] at H
    have hlb : (5 / 4) * (3 * ε / 4) ≤ |(∑ x ∈ C, f x) / C.card| := by rw [abs_div, abs_of_pos hCc, le_div_iff₀ hCc]; linarith only [hmf]
    have hh := (le_div_iff₀ hCc).mp ((pow_le_pow_left₀ (by positivity) hlb p0).trans (by simpa only [hp0_ev.pow_abs] using H))
    rw [mul_pow] at hh
    calc _ ≤ ((5 / 4 : ℝ) ^ p0 * C.card) * (3 * ε / 4) ^ p0 := mul_le_mul_of_nonneg_right hsize (by positivity)
      _ = (5 / 4 : ℝ) ^ p0 * (3 * ε / 4) ^ p0 * C.card := mul_right_comm _ _ _
      _ ≤ ∑ x ∈ C, f x ^ p0 := hh
      _ ≤ _ := by simp_rw [hp0_ev.pow_abs]; exact sum_le_sum_of_subset_of_nonneg hC fun _ _ _ => hp0_ev.pow_nonneg _
  -- Window correlation weight w = (-V) * U
  let w := massConv (uniformMass (-V.carrier)) (uniformMass U.carrier)
  have pw := massConv_probability _ _ (uniformMass_nonneg (-V.carrier)) (uniformMass_nonneg U.carrier)
    (sum_uniformMass (by simpa using V.carrier_nonempty : (-V.carrier).Nonempty)) (sum_uniformMass U.carrier_nonempty)
  have hdpair (u h : ZMod P → ℝ) : ∑ x, selfCorrelation u x * h x = ∑ a, ∑ b, u a * u b * h (a - b) := by
    simp only [selfCorrelation, sum_mul]; rw [sum_comm]; conv_rhs => rw [sum_comm]
    exact sum_congr rfl fun b _ => Fintype.sum_equiv (Equiv.addLeft b) _ _ fun x => by simp
  have hcw_nn (x : ZMod P) : 0 ≤ selfCorrelation w x := sum_nonneg fun _ _ => mul_nonneg (pw.1 _) (pw.1 _)
  have hcw_sum : ∑ x, selfCorrelation w x = 1 := by have hpw2 : ∑ x, w x = 1 := pw.2; simpa [← sum_mul, ← mul_sum, hpw2] using hdpair w (fun _ => 1)
  have hsupp_cw (x : ZMod P) (hx : selfCorrelation w x ≠ 0) : x ∈ (D.dilate (4 * δ)).carrier := by
    have hsw (z : ZMod P) (hz : w z ≠ 0) : z ∈ (D.dilate (δ + δ)).carrier := by
      obtain ⟨t, _, ht⟩ := exists_ne_zero_of_sum_ne_zero (s := univ) (f := fun t => uniformMass (-V.carrier) (z - t) * uniformMass U.carrier t) hz
      have hu' : t ∈ U.carrier := by by_contra h; simp [uniformMass, h] at ht
      have hv' : -(z - t) ∈ V.carrier := by simpa using (by by_contra h; simp [uniformMass, h] at ht : z - t ∈ -V.carrier)
      simpa only [sub_add_cancel] using BohrSet.add_mem_dilate (BohrSet.neg_mem_iff.mp (hV hv')) (hU hu')
    obtain ⟨t, _, ht⟩ := exists_ne_zero_of_sum_ne_zero (s := univ) (f := fun t => w (t + x) * w t) hx
    simpa only [add_sub_cancel_left, show δ + δ + (δ + δ) = 4 * δ by ring] using
      BohrSet.sub_mem_dilate (hsw _ (left_ne_zero_of_mul ht)) (hsw _ (right_ne_zero_of_mul ht))
  -- Translate + decouple + unbalance
  obtain ⟨t0, ht0⟩ := local_window_translate D hD (4 * δ) 1 (by simpa using hδ) (selfCorrelation w) (fun x => |f x| ^ p0)
    hcw_nn hcw_sum (by simpa using hsupp_cw) (fun _ => by positivity)
  have hmix : (3 * ε / 4) ^ p0 ≤ ∑ x, selfCorrelation w x * f (t0 + x) ^ p0 := by
    have h1 := le_of_mul_le_mul_left (hl_D.trans ht0) (mul_pos (by norm_num) (Nat.cast_pos.mpr D.carrier_nonempty.card_pos))
    simpa only [hp0_ev.pow_abs] using h1
  have hdec : ∑ x, selfCorrelation w x * f (t0 + x) ^ p0 ≤
      max (∑ x, selfCorrelation w x * selfCorrelation (lc A₁) x ^ p0) (∑ x, selfCorrelation w x * selfCorrelation (lc (-A₂)) x ^ p0) := by
    let F (a z : ZMod P) := lc A₁ (t0 + a + z); let H (b z : ZMod P) := lc (-A₂) (-(b + z))
    have h1 (a b : ZMod P) : ∑ z, F a z * H b z = f (t0 + (a - b)) :=
      Fintype.sum_equiv ((Equiv.addLeft b).trans (Equiv.neg _)) _ _ fun z => by
        change lc A₁ (t0 + a + z) * lc (-A₂) (-(b + z)) = lc A₁ (t0 + (a - b) - (-(b + z))) * lc (-A₂) (-(b + z))
        rw [show t0 + (a - b) - -(b + z) = t0 + a + z by abel]
    have h2 (a b : ZMod P) : ∑ z, F a z * F b z = selfCorrelation (lc A₁) (a - b) :=
      Fintype.sum_equiv (Equiv.addLeft (t0 + b)) _ _ fun z => by
        change lc A₁ (t0 + a + z) * lc A₁ (t0 + b + z) = lc A₁ (t0 + b + z + (a - b)) * lc A₁ (t0 + b + z)
        rw [show t0 + b + z + (a - b) = t0 + a + z by abel]
    have h3 (a b : ZMod P) : ∑ z, H a z * H b z = selfCorrelation (lc (-A₂)) (a - b) :=
      Fintype.sum_equiv ((Equiv.addLeft a).trans (Equiv.neg _)) _ _ fun z => by
        change lc (-A₂) (-(a + z)) * lc (-A₂) (-(b + z)) = lc (-A₂) (-(a + z) + (a - b)) * lc (-A₂) (-(a + z))
        rw [show -(a + z) + (a - b) = -(b + z) by abel, mul_comm]
    have hd := decouple_moments w w F H p0; simp_rw [h1, h2, h3] at hd
    simpa only [hdpair w (fun x => f (t0 + x) ^ p0), hdpair w (fun x => selfCorrelation (lc A₁) x ^ p0),
      hdpair w (fun x => selfCorrelation (lc (-A₂)) x ^ p0)] using hd
  have hpick : ∃ A ∈ [A₁, -A₂], A.Nonempty ∧ A ⊆ B.carrier ∧ α * B.carrier.card ≤ A.card ∧
      ∃ q : ℕ, 0 < q ∧ Even q ∧ (q : ℝ) ≤ 4 * p0 / ε ∧ (1 + 3 * ε / 32) ^ q ≤ ∑ x, selfCorrelation w x * (selfCorrelation (lc A) x + 1) ^ q := by
    have go (A : Finset (ZMod P)) (hAm : A ∈ [A₁, -A₂]) (hAne : A.Nonempty) (hAB : A ⊆ B.carrier) (hAd : α * B.carrier.card ≤ A.card)
        (hm' : (3 * ε / 4) ^ p0 ≤ ∑ x, selfCorrelation w x * selfCorrelation (lc A) x ^ p0) :
        ∃ A ∈ [A₁, -A₂], A.Nonempty ∧ A ⊆ B.carrier ∧ α * B.carrier.card ≤ A.card ∧
          ∃ q : ℕ, 0 < q ∧ Even q ∧ (q : ℝ) ≤ 4 * p0 / ε ∧ (1 + 3 * ε / 32) ^ q ≤ ∑ x, selfCorrelation w x * (selfCorrelation (lc A) x + 1) ^ q := by
      obtain ⟨q, hq, hev, hq', hu'⟩ := unbalance_even_moment (selfCorrelation w) (selfCorrelation (lc A))
        (by positivity : 0 < 3 * ε / 4) (by linarith only [hε₁]) hp0 hp0_ev (fun j => correlation_moment_nonneg _ w j)
        (by simpa only [hp0_ev.pow_abs] using hm')
      exact ⟨A, hAm, hAne, hAB, hAd, q, hq, hev, by convert hq' using 1; ring, by convert hu' using 1; ring⟩
    rcases le_max_iff.mp (hmix.trans hdec) with h1 | h2
    · exact go A₁ (by simp) ha₁ hA₁ (hdens A₁ (by simp)) h1
    · exact go (-A₂) (by simp) (by simpa using ha₂) hnegA2 (by simpa using hdens A₂ (by simp)) h2
  obtain ⟨A', hA'm, hA'ne, hA'B, hA'd, q, hq, hq_ev, hq_ub, hdiag⟩ := hpick
  -- Uncenter diagonal moment
  have hδ1 : 4 * δ ≤ 1 := hδ.trans (div_le_self (by norm_num) (by exact_mod_cast (show 1 ≤ 100 * max D.rank 1 by omega)))
  have huncent : (1 + e) ^ q ≤ ∑ x, selfCorrelation w x * (B.carrier.card * differenceMass A' A' x) ^ q := by
    have hpt_err (x : ZMod P) (hx : selfCorrelation w x ≠ 0) :
        |selfCorrelation (lc A') x + 1| ≤ B.carrier.card * differenceMass A' A' x + ε / 32 := by
      have hxb : x ∈ (B.dilate τ).carrier := hDB (by simpa using BohrSet.carrier_mono hδ1 (hsupp_cw x hx))
      have hnegA' : -A' ⊆ B.carrier := fun y hy => BohrSet.neg_mem_iff.mp (hA'B (by simpa using hy : -y ∈ A'))
      have hc_err := mul_le_mul_of_nonneg_left (B.centering_error hB hA'ne (by simpa using hA'ne) hA'B hnegA' hτ hxb) hn.le
      rw [card_neg, show (B.carrier.card : ℝ) * |massConv (uniformMass A') (uniformMass (-A')) x - (B.carrier.card : ℝ)⁻¹ -
        massConv (uniformMass A' - uniformMass B.carrier) (uniformMass (-A') - uniformMass B.carrier) x| =
        |B.carrier.card * (massConv (uniformMass A') (uniformMass (-A')) x - (B.carrier.card : ℝ)⁻¹ -
        massConv (uniformMass A' - uniformMass B.carrier) (uniformMass (-A') - uniformMass B.carrier) x)| by rw [abs_mul, abs_of_pos hn]] at hc_err
      have hcorr : selfCorrelation (lc A') x = massConv (lc A') (lc (-A')) x :=
        Fintype.sum_equiv (Equiv.neg _) _ _ fun t => by simp [lc, uniformMass, add_comm]
      have hdiff : |B.carrier.card * differenceMass A' A' x - (selfCorrelation (lc A') x + 1)| ≤ ε / 32 := by
        rw [hdiff_conv, hcorr, hlc_conv]
        have hbd' := hbd A' hA'd; dsimp only [m] at hbd'
        have hEq : B.carrier.card * massConv (uniformMass A') (uniformMass (-A')) x -
            (B.carrier.card * massConv (uniformMass A' - uniformMass B.carrier) (uniformMass (-A') - uniformMass B.carrier) x + 1) =
            B.carrier.card * (massConv (uniformMass A') (uniformMass (-A')) x - (B.carrier.card : ℝ)⁻¹ -
            massConv (uniformMass A' - uniformMass B.carrier) (uniformMass (-A') - uniformMass B.carrier) x) := by
          rw [mul_sub, mul_sub, mul_inv_cancel₀ hn.ne']; ring
        rw [hEq]; exact hc_err.trans (by linarith only [hbd'])
      have hnn : 0 ≤ B.carrier.card * differenceMass A' A' x := mul_nonneg hn.le (sum_nonneg fun _ _ => mul_nonneg (uniformMass_nonneg _ _) (uniformMass_nonneg _ _))
      have htri := abs_sub (B.carrier.card * differenceMass A' A' x) (B.carrier.card * differenceMass A' A' x - (selfCorrelation (lc A') x + 1))
      rw [sub_sub_cancel, abs_of_nonneg hnn] at htri; linarith only [htri, hdiff]
    -- Convexity removal of error ε/32
    let a0 := 1 + e; let e0 := ε / 32; let u := a0 / (a0 + e0); let v := e0 / (a0 + e0)
    have ha0 : 0 < a0 := by positivity
    have hp0' : 0 < a0 + e0 := by positivity
    have huv : u + v = 1 := by dsimp [u, v]; field_simp
    have hsum := sum_le_sum (s := univ) fun x _ => show selfCorrelation w x * ((selfCorrelation (lc A') x + 1) / (a0 + e0)) ^ q ≤
        selfCorrelation w x * (u * ((B.carrier.card * differenceMass A' A' x) / a0) ^ q + v) from by
      by_cases hx : selfCorrelation w x = 0
      · simp [hx]
      refine mul_le_mul_of_nonneg_left ?_ (hcw_nn x)
      have hcv := (hq_ev.convexOn_pow (𝕜 := ℝ)).2 (Set.mem_univ ((B.carrier.card * differenceMass A' A' x) / a0)) (Set.mem_univ 1) (div_nonneg ha0.le hp0'.le) (by positivity) huv
      simp only [smul_eq_mul, one_pow, mul_one] at hcv
      rw [show u * (B.carrier.card * differenceMass A' A' x / a0) + v = (B.carrier.card * differenceMass A' A' x + e0) / (a0 + e0) by dsimp [u, v]; field_simp] at hcv
      refine le_trans ?_ hcv
      rw [← hq_ev.pow_abs, abs_div, abs_of_pos hp0']
      exact pow_le_pow_left₀ (by positivity) (div_le_div_of_nonneg_right (hpt_err x hx) hp0'.le) _
    have hrew (x : ZMod P) : selfCorrelation w x * (u * ((B.carrier.card * differenceMass A' A' x) / a0) ^ q + v) =
        u * ((selfCorrelation w x * (B.carrier.card * differenceMass A' A' x) ^ q) / a0 ^ q) + selfCorrelation w x * v := by rw [div_pow]; ring
    simp_rw [hrew, div_pow, ← mul_div_assoc] at hsum
    rw [← sum_div, sum_add_distrib, ← sum_div, ← mul_sum, ← sum_mul, hcw_sum, one_mul, mul_div_assoc] at hsum
    have hlow : 1 ≤ (∑ x, selfCorrelation w x * (selfCorrelation (lc A') x + 1) ^ q) / (a0 + e0) ^ q :=
      (one_le_div (pow_pos hp0' _)).mpr (by have heq : a0 + e0 = 1 + 3 * ε / 32 := by dsimp [a0, e0, e]; ring
                                            rw [heq]; exact hdiag)
    exact (one_le_div (pow_pos ha0 _)).mp (by by_contra! h; linarith only [hlow, hsum, huv, mul_lt_mul_of_pos_left h (div_pos ha0 hp0')])
  -- Translate from correlation to U × V and map -A₂ back to A₂
  obtain ⟨t, ht⟩ : ∃ t, ∑ x, selfCorrelation w x * (B.carrier.card * differenceMass A' A' x) ^ q ≤
      ∑ x, w x * (B.carrier.card * differenceMass A' A' (x + t)) ^ q := by
    let F (b : ZMod P) := ∑ a, w a * (B.carrier.card * differenceMass A' A' (a - b)) ^ q
    obtain ⟨b, _, hb⟩ := exists_max_image univ F univ_nonempty
    refine ⟨-b, ?_⟩; rw [hdpair, sum_comm]
    calc _ = ∑ y, w y * F y := by simp only [F, mul_sum]; exact sum_congr rfl fun _ _ => sum_congr rfl fun _ _ => by ring
      _ ≤ ∑ y, w y * F b := sum_le_sum fun y hy => mul_le_mul_of_nonneg_left (hb y hy) (pw.1 y)
      _ = _ := by rw [← sum_mul, pw.2, one_mul]; simp only [F, sub_eq_add_neg]
  have hUV_A' : U.carrier.card * (V.carrier.card : ℝ) * ((1 + e) * m) ^ q ≤
      ∑ z ∈ U.carrier ×ˢ V.carrier, differenceMass A' A' (z.1 - z.2 + t) ^ q := by
    have H' := huncent.trans ht
    have E := difference_distribution U.carrier V.carrier (fun z => (B.carrier.card * differenceMass A' A' (z + t)) ^ q)
    simp only [mul_pow] at E H'
    rw [show (∑ x, w x * ((B.carrier.card : ℝ) ^ q * differenceMass A' A' (x + t) ^ q)) =
      ∑ x, (B.carrier.card : ℝ) ^ q * differenceMass A' A' (x + t) ^ q * w x from sum_congr rfl fun _ _ => by ring,
      E, ← mul_sum, le_div_iff₀ (mul_pos (Nat.cast_pos.mpr U.carrier_nonempty.card_pos) (Nat.cast_pos.mpr V.carrier_nonempty.card_pos))] at H'
    rw [mul_pow, ← mul_assoc, show ((U.carrier.card : ℝ) * V.carrier.card * (1 + e) ^ q) * m ^ q =
      ((1 + e) ^ q * (U.carrier.card * V.carrier.card)) / (B.carrier.card : ℝ) ^ q by dsimp [m]; rw [inv_pow]; ring,
      div_le_iff₀ (pow_pos hn _)]
    linarith only [H']
  -- Unreflect A' to A ∈ [A₁, A₂]
  have hrefl (S : Finset (ZMod P)) (x : ZMod P) : differenceMass (-S) (-S) x = differenceMass S S x :=
    Fintype.sum_equiv ((Equiv.neg _).trans (Equiv.subRight x)) _ _ fun t => by
      change uniformMass (-S) t * uniformMass (-S) (t + x) = uniformMass S (-t - x) * uniformMass S (-t - x + x)
      rw [sub_add_cancel, show -t - x = -(t + x) by abel]; simp [uniformMass, mul_comm]
  obtain ⟨A, hAm, hAne, hAB, hUV_A⟩ : ∃ A ∈ [A₁, A₂], A.Nonempty ∧ A ⊆ B.carrier ∧
      U.carrier.card * (V.carrier.card : ℝ) * ((1 + e) * m) ^ q ≤ ∑ z ∈ U.carrier ×ˢ V.carrier, differenceMass A A (z.1 - z.2 + t) ^ q := by
    rcases List.mem_cons.mp hA'm with hA'eq | hh
    · subst hA'eq; exact ⟨A', by simp, ha₁, hA₁, hUV_A'⟩
    · obtain rfl := List.mem_singleton.mp hh
      exact ⟨A₂, by simp, ha₂, hA₂, by simpa only [hrefl] using hUV_A'⟩
  -- Raise moment order to p ≥ 8 log(32/e)/e and apply density_increment_of_shifted_difference_moment
  let L0 := 8 * Real.log (32 / e) / e
  have hL0 : 0 < L0 := div_pos (mul_pos (by norm_num) (Real.log_pos ((lt_div_iff₀ he).mpr (by linarith only [he₁])))) he
  let r0 : ℕ := ⌈L0 / (2 * q)⌉₊; let p := q * (2 * r0)
  have hqpos : (0 : ℝ) < q := Nat.cast_pos.mpr hq
  have hp_ge : L0 ≤ p := by
    have := (div_le_iff₀ (by positivity : 0 < 2 * (q : ℝ))).mp (Nat.le_ceil (L0 / (2 * q)))
    dsimp [p]; push_cast; linarith only [this]
  have hp_le : (p : ℝ) ≤ L0 + 2 * q := by
    have := (lt_div_iff₀ (by positivity : 0 < 2 * (q : ℝ))).mp (show (r0 : ℝ) - 1 < L0 / (2 * q) by linarith only [Nat.ceil_lt_add_one (a := L0 / (2 * q)) (by positivity)])
    dsimp [p]; push_cast; linarith only [this]
  have hW : U.carrier.card * (V.carrier.card : ℝ) * ((1 + e) * m) ^ p ≤
      ∑ z ∈ U.carrier ×ˢ V.carrier, differenceMass A A (z.1 - z.2 + t) ^ p := by
    let UV := U.carrier ×ˢ V.carrier
    have hUVc : 0 < (UV.card : ℝ) := Nat.cast_pos.mpr (U.carrier_nonempty.product V.carrier_nonempty).card_pos
    have H := Real.pow_arith_mean_le_arith_mean_pow_of_even UV (fun _ => (UV.card : ℝ)⁻¹)
      (fun z => differenceMass A A (z.1 - z.2 + t) ^ q) (fun _ _ => by positivity) (by simp [hUVc.ne']) (even_two_mul r0)
    simp only [← div_eq_inv_mul, ← sum_div] at H
    have hmn : ((1 + e) * m) ^ q ≤ (∑ z ∈ UV, differenceMass A A (z.1 - z.2 + t) ^ q) / UV.card :=
      (le_div_iff₀ hUVc).mpr (by simpa only [UV, card_product, Nat.cast_mul, mul_comm] using hUV_A)
    have hh := (le_div_iff₀ hUVc).mp ((pow_le_pow_left₀ (by positivity) hmn _).trans H)
    rw [mul_comm] at hh
    simpa only [p, pow_mul, UV, card_product, Nat.cast_mul] using hh
  have hsizeA : (A.card : ℝ) * m ≤ 1 := (div_le_one hn).mpr (Nat.cast_le.mpr (card_le_card hAB))
  have hp_bound : (p : ℝ) ≤ L0 + 8 * (2 + LC / d54) / ε := by
    have hq2 : 2 * (q : ℝ) ≤ 8 * (2 + LC / d54) / ε :=
      (le_div_iff₀ hε).mpr (by have := (le_div_iff₀ hε).mp (hq_ub.trans (div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left hp0_ub (by norm_num)) hε.le)); linarith only [this])
    linarith only [hp_le, hq2]
  have hh := density_increment_of_shifted_difference_moment U V hu hv hσ hVU A A hAne hAne he he₁ hm hsizeA hsizeA
    t p ((div_le_iff₀ he).mp hp_ge) hW ρ hρ hwidth
  exact ⟨A, hAm, p, hp_bound, by simpa only [show e / 2 = ε / 32 by dsimp [e]; ring] using hh⟩

private lemma expect_injective_coords {I U : Type*} [Fintype I] [DecidableEq I] [Fintype U] [DecidableEq U]
    {X : I → Type*} [∀ i, Fintype (X i)] [∀ i, Nonempty (X i)]
    (v : U → I) (hv : Function.Injective v) (f : (∀ u, X (v u)) → ℝ) :
    (𝔼 x : ∀ i, X i, f fun u => x (v u)) = 𝔼 y, f y := by
  classical
  let s := univ.image v
  let e : U ≃ s := Equiv.ofBijective (fun u => ⟨v u, mem_image_of_mem _ (mem_univ _)⟩)
    ⟨fun _ _ h => hv (congrArg Subtype.val h), fun ⟨_, hi⟩ => by obtain ⟨u, _, rfl⟩ := mem_image.mp hi; exact ⟨u, rfl⟩⟩
  let g (y : ∀ i : s, X i) := f fun u => y (e u)
  have h1 : (𝔼 x : ∀ j, X j, g fun i => x i) = 𝔼 y, g y := by
    calc _ = 𝔼 z : (∀ i : s, X i) × (∀ i : {j // j ∉ s}, X i), g z.1 :=
          Fintype.expect_equiv (Equiv.piEquivPiSubtypeProd (fun i => i ∈ s) X) _ _ fun _ => rfl
      _ = _ := by simpa using expect_product (univ : Finset (∀ i : s, X i)) (univ : Finset (∀ i : {j // j ∉ s}, X i)) (fun z => g z.1)
  exact h1.trans (Fintype.expect_equiv (Equiv.piCongrLeft (fun i : s => X i) e).symm _ _ fun y =>
    congrArg f (funext fun u => (Equiv.piCongrLeft_symm_apply (fun i : s => X i) e y u).symm))

set_option maxHeartbeats 800000 in
theorem quantitative_graph_counting {I : Type*} [Fintype I] [LinearOrder I]
    {X : I → Type*} [∀ i, Fintype (X i)] [∀ i, Nonempty (X i)]
    (E : Finset (I × I)) (hE : E.Nonempty) (hacyc : ∀ e ∈ E, e.1 < e.2)
    (A : (e : I × I) → X e.1 → X e.2 → Prop) [∀ e x y, Decidable (A e x y)]
    (a : I × I → ℝ) {α ε : ℝ} (hα : 0 < α) (hα₁ : α ≤ 1)
    (ha : ∀ e ∈ E, α ≤ a e ∧ a e ≤ 1) (hε : 0 < ε) (hε₁ : ε ≤ 1)
    (hgap : ε * (∏ e ∈ E, a e) ≤ |(𝔼 x : ∀ i, X i, ∏ e ∈ E, if A e (x e.1) (x e.2) then (1 : ℝ) else 0) - ∏ e ∈ E, a e|) :
    let m : ℝ := E.card
    let p : ℕ := 2 * ⌈m * (1 + Real.log α⁻¹)⌉₊
    let θ := ε / (128 * m)
    let δ := θ ^ 2 / 64
    let M : ℝ := max (2 * p * m) (6 * p / θ ^ 2)
    ∃ e ∈ E,
      (∃ (S : Finset (X e.1)) (T : Finset (X e.2)),
        Real.exp (-(4 / δ + M * Real.log (a e)⁻¹)) ≤ (S.dens : ℝ) ∧
        Real.exp (-(4 / δ + M * Real.log (a e)⁻¹)) ≤ (T.dens : ℝ) ∧
        (1 + δ / 4) * a e ≤ rectAverage (A e) S T) ∨
      (∃ S : Finset (X e.1), Real.exp (-(Real.log 4 + M * Real.log δ⁻¹)) * Fintype.card (X e.1) ≤ S.card ∧
        ∀ x ∈ S, (𝔼 y, if A e x y then (1 : ℝ) else 0) ≤ (1 - δ / 4) * a e) ∨
      (∃ S : Finset (X e.1), Real.exp (-(Real.log 4 + M * Real.log (δ * a e)⁻¹)) * Fintype.card (X e.1) ≤ S.card ∧
        ∀ x ∈ S, (1 + δ / 4) * a e ≤ 𝔼 y, if A e x y then (1 : ℝ) else 0) := by
  classical
  intro m p θ δ M
  let η := ε / (4 * m)
  let F (e : I × I) (x : X e.1) (y : X e.2) := (if A e x y then (1 : ℝ) else 0) / a e
  have hm : 0 < m := Nat.cast_pos.mpr hE.card_pos
  have hm₁ : 1 ≤ m := by dsimp [m]; exact_mod_cast hE.card_pos
  have hinv : 1 ≤ α⁻¹ := (one_le_inv₀ hα).mpr hα₁
  have hp : 0 < p := Nat.mul_pos (by decide) (Nat.ceil_pos.mpr (mul_pos hm (by linarith [Real.log_nonneg hinv])))
  have he : Even p := even_two_mul _
  have hθ : 0 < θ := by positivity
  have hθm : θ * m = ε / 128 := by dsimp [θ]; field_simp
  have hθ₁ : θ ≤ 1 := (div_le_one (by positivity)).mpr (by linarith only [hε₁, hm₁])
  have hδ : 0 < δ := by positivity
  have hδ₁ : δ ≤ 1 := by dsimp [δ]; nlinarith only [pow_le_one₀ hθ.le hθ₁ (n := 2)]
  have hη : 0 < η := by positivity
  have hηm : 2 * η * m = ε / 2 := by dsimp [η]; field_simp; ring
  have hθ' : θ * 4 = η / 8 := by dsimp [θ, η]; ring
  have hsep : 2 * δ < θ ^ 2 / 20 := by dsimp [δ]; linarith only [sq_pos_of_pos hθ]
  have hgrowth : θ * (1 + δ) ^ E.card < η / 8 := by
    have h₀ : (1 + δ) ^ E.card ≤ Real.exp (m * δ) := by
      rw [show Real.exp (m * δ) = Real.exp δ ^ E.card from Real.exp_nat_mul _ _]
      exact pow_le_pow_left₀ (by positivity) (by linarith [Real.add_one_le_exp δ]) _
    have hb : m * δ < Real.log 2 := by dsimp [δ]; nlinarith only [hθm, hε₁, mul_le_mul_of_nonneg_left hθ₁ (mul_pos hθ hm).le, Real.log_two_gt_d9]
    have hl' := Real.exp_lt_exp.mpr hb; rw [Real.exp_log (by norm_num : (0 : ℝ) < 2)] at hl'
    rw [← hθ']; exact mul_lt_mul_of_pos_left ((h₀.trans_lt hl').trans (by norm_num)) hθ
  have hdeg : δ ≤ η / 8 := by rw [← hθ']; dsimp [δ]; nlinarith only [hθ, mul_le_mul_of_nonneg_right hθ₁ hθ.le]
  have hfn : ∀ e ∈ E, ∀ x y, 0 ≤ F e x y := fun e he' _ _ => div_nonneg (by split_ifs <;> norm_num) (hα.le.trans (ha e he').1)
  have hmax (T : Finset (I × I)) (hT : T ⊆ E) (x : ∀ j, X j) : (∏ e ∈ T, F e (x e.1) (x e.2)) ≤ 2 ^ p := by
    calc _ ≤ ∏ _e ∈ T, α⁻¹ := prod_le_prod (fun e he' => hfn _ (hT he') _ _) fun e he' => by
          dsimp [F]; split_ifs
          · rw [one_div]; exact inv_anti₀ hα (ha e (hT he')).1
          · simp [hα.le]
      _ ≤ α⁻¹ ^ E.card := by simp only [prod_const]; exact pow_le_pow_right₀ hinv (card_le_card hT)
      _ ≤ _ := by
        have hpc : 2 * (m * (1 + Real.log α⁻¹)) ≤ p := by dsimp [p]; push_cast; gcongr; exact Nat.le_ceil _
        have hpow : m * Real.log α⁻¹ ≤ (p : ℝ) * Real.log 2 := by
          nlinarith only [hpc, hm, mul_nonneg (Nat.cast_nonneg (α := ℝ) p) (show 0 ≤ Real.log 2 - 1 / 2 by linarith [Real.log_two_gt_d9])]
        simpa only [m, Real.exp_nat_mul, Real.exp_log (inv_pos.mpr hα), Real.exp_log (by norm_num : (0 : ℝ) < 2)] using Real.exp_le_exp.mpr hpow
  -- First discrepant subgraph S ⊆ E and sink edge e ∈ S
  let P (T : Finset (I × I)) (x : ∀ j, X j) := ∏ e ∈ T, F e (x e.1) (x e.2)
  let cnt (T : Finset (I × I)) := 𝔼 x, P T x
  have hG : 2 * η * E.card < |cnt E - 1| := by
    have hd : 0 < ∏ e ∈ E, a e := prod_pos fun e he' => hα.trans_le (ha e he').1
    have hcnt : cnt E = (𝔼 x : ∀ i, X i, ∏ e ∈ E, if A e (x e.1) (x e.2) then (1 : ℝ) else 0) * (∏ e ∈ E, a e)⁻¹ := by
      simp only [cnt, P, F, div_eq_mul_inv, prod_mul_distrib, prod_inv_distrib, ← expect_mul]
    have hG' : ε ≤ |cnt E - 1| := by
      rw [hcnt, show (𝔼 x : ∀ i, X i, ∏ e ∈ E, if A e (x e.1) (x e.2) then (1 : ℝ) else 0) * (∏ e ∈ E, a e)⁻¹ - 1 =
        ((𝔼 x : ∀ i, X i, ∏ e ∈ E, if A e (x e.1) (x e.2) then (1 : ℝ) else 0) - ∏ e ∈ E, a e) / ∏ e ∈ E, a e by field_simp,
        abs_div, abs_of_pos hd]
      exact (le_div_iff₀ hd).mpr hgap
    exact (show 2 * η * E.card = ε / 2 from hηm).trans_lt ((half_lt_self hε).trans_le hG')
  obtain ⟨S, hSE, hS, hbad, hmin⟩ : ∃ S ⊆ E, S.Nonempty ∧ 2 * η * S.card < |cnt S - 1| ∧ ∀ T ⊂ S, |cnt T - 1| ≤ 2 * η * T.card := by
    let B := E.powerset.filter fun T => 2 * η * T.card < |cnt T - 1|
    obtain ⟨S, hS, hmin⟩ := exists_min_image B card ⟨E, mem_filter.mpr ⟨mem_powerset.mpr Subset.rfl, hG⟩⟩
    obtain ⟨hsub, hbad⟩ := mem_filter.mp hS; have hSE := mem_powerset.mp hsub
    refine ⟨S, hSE, by by_contra! hh; simp [hh, cnt, P] at hbad, hbad, fun T hT => ?_⟩
    by_contra! hh; exact (not_le_of_gt (card_lt_card hT)) (hmin T (mem_filter.mpr ⟨mem_powerset.mpr (hT.subset.trans hSE), hh⟩))
  obtain ⟨e, heS, hsink⟩ := exists_max_image S Prod.snd hS
  have heE : e ∈ E := hSE heS
  let D (x : X e.1) := 𝔼 y, F e x y
  -- Refresh sink coordinate e.2 and split S \ {e} into A_s (head = e.2) and B_s (head ≠ e.2)
  have hrefresh (f : (∀ j, X j) → ℝ) : (𝔼 x, f x) = 𝔼 x, 𝔼 y, f (Function.update x e.2 y) := by
    let sw : (∀ j, X j) × X e.2 → (∀ j, X j) × X e.2 := fun z => (Function.update z.1 e.2 z.2, z.1 e.2)
    have hs : Function.Involutive sw := fun ⟨x, y⟩ => by simp [sw]
    have hp' (g : (∀ j, X j) × X e.2 → ℝ) : (𝔼 z, g z) = 𝔼 x, 𝔼 y, g (x, y) := by simpa using expect_product univ univ g
    calc _ = 𝔼 z : (∀ j, X j) × X e.2, f z.1 := by rw [hp']; simp
      _ = 𝔼 z : (∀ j, X j) × X e.2, f (Function.update z.1 e.2 z.2) := Fintype.expect_equiv hs.toPerm _ _ fun ⟨x, y⟩ => by simp [sw]
      _ = _ := hp' _
  let T := S.erase e; let As := T.filter fun a => a.2 = e.2; let Bs := T.filter fun a => a.2 ≠ e.2
  have hTS : T ⊂ S := erase_ssubset heS
  have hBS : Bs ⊂ S := (filter_subset _ _).trans_ssubset hTS
  have htail (a' : I × I) (ha' : a' ∈ S) : a'.1 ≠ e.2 := (lt_of_lt_of_le (hacyc a' (hSE ha')) (hsink a' ha')).ne
  let K (x : ∀ j, X j) (y : X e.2) := ∏ a' ∈ As, F a' (x a'.1) (Function.update x e.2 y a'.2)
  have hsplit (x : ∀ j, X j) (y : X e.2) : P T (Function.update x e.2 y) = P Bs x * K x y := by
    let z := Function.update x e.2 y
    have h1 (a' : I × I) (ha' : a' ∈ Bs) : F a' (z a'.1) (z a'.2) = F a' (x a'.1) (x a'.2) := by
      obtain ⟨hm', hh⟩ := mem_filter.mp ha'
      simp only [z, Function.update_of_ne (htail a' (hTS.subset hm')), Function.update_of_ne hh]
    have h2 (a' : I × I) (ha' : a' ∈ As) : F a' (z a'.1) (z a'.2) = F a' (x a'.1) (z a'.2) := by
      rw [show z a'.1 = x a'.1 from Function.update_of_ne (htail a' (hTS.subset (mem_filter.mp ha').1)) _ _]
    change P T z = _; unfold P; rw [← prod_filter_mul_prod_filter_not T (fun a' => a'.2 = e.2)]
    exact (congrArg₂ (· * ·) (prod_congr rfl h2) (prod_congr rfl h1)).trans (mul_comm _ _)
  have hsmall_cnt (R : Finset (I × I)) (hR : R ⊂ S) : cnt R ≤ 2 := by
    have hh := (abs_le.mp (hmin R hR)).2
    have hb := mul_le_mul_of_nonneg_left (Nat.cast_le (α := ℝ).mpr (card_le_card (hR.subset.trans hSE))) (by positivity : 0 ≤ 2 * η)
    linarith only [hh, hb, hηm, hε₁]
  have hScnt : cnt S = 𝔼 x, P Bs x * (𝔼 y, F e (x e.1) y * K x y) := by
    rw [show cnt S = 𝔼 x, 𝔼 y, P S (Function.update x e.2 y) from hrefresh _]
    refine expect_congr rfl fun x _ => ?_; rw [mul_expect]
    refine expect_congr rfl fun y _ => ?_
    change (∏ a' ∈ S, _) = _; rw [← mul_prod_erase S _ heS]
    change F e _ _ * P T (Function.update x e.2 y) = _
    rw [hsplit, Function.update_self, Function.update_of_ne (htail e heS)]; ring
  have hTcnt : cnt T = 𝔼 x, P Bs x * (𝔼 y, K x y) := by
    rw [show cnt T = 𝔼 x, 𝔼 y, P T (Function.update x e.2 y) from hrefresh _]
    simp_rw [hsplit, ← mul_expect]
  have hgapT : 2 * η ≤ |cnt S - cnt T| := by
    have hcard : (T.card : ℝ) + 1 = S.card := by exact_mod_cast card_erase_add_one heS
    have hh := abs_add_le (cnt S - cnt T) (cnt T - 1); rw [sub_add_sub_cancel] at hh
    linarith only [hbad, hmin T hTS, hh, congrArg (fun z : ℝ => 2 * η * z) hcard]
  have hsink_disj : (η / 8) ^ p ≤ (𝔼 x : ∀ j, X j, |𝔼 y, (F e (x e.1) y - D (x e.1)) * K x y| ^ p) ∨ (η / 8) ^ p ≤ 𝔼 x : ∀ j, X j, |D (x e.1) - 1| ^ p := by
    rw [hScnt, hTcnt, ← expect_sub_distrib] at hgapT
    have hid (x : ∀ j, X j) : P Bs x * (𝔼 y, F e (x e.1) y * K x y) - P Bs x * (𝔼 y, K x y) =
        P Bs x * (𝔼 y, (F e (x e.1) y - D (x e.1)) * K x y) + (P Bs x * (𝔼 y, K x y)) * (D (x e.1) - 1) := by
      simp only [sub_mul, expect_sub_distrib, ← mul_expect]; ring
    simp_rw [hid, expect_add_distrib] at hgapT
    have H := hgapT.trans (abs_add_le _ _)
    have hPB_nn (x : ∀ j, X j) : 0 ≤ P Bs x := prod_nonneg fun a' ha' => hfn a' (hSE (hBS.subset ha')) _ _
    have hK_nn (x : ∀ j, X j) (y : X e.2) : 0 ≤ K x y := prod_nonneg fun a' ha' => hfn a' (hSE (hTS.subset (mem_filter.mp ha').1)) _ _
    have hVmax (x : ∀ j, X j) : P Bs x * (𝔼 y, K x y) ≤ 2 ^ p := by
      rw [show P Bs x * (𝔼 y, K x y) = 𝔼 y, P T (Function.update x e.2 y) by simp_rw [hsplit, ← mul_expect]]
      exact (expect_le_expect fun y _ => hmax T (hTS.subset.trans hSE) (Function.update x e.2 y)).trans_eq (Fintype.expect_const _)
    by_cases h : η ≤ |𝔼 x, P Bs x * (𝔼 y, (F e (x e.1) y - D (x e.1)) * K x y)|
    · exact Or.inl (moment_of_weighted_graph_gap (P Bs) _ p hp hPB_nn (hsmall_cnt Bs hBS) (hmax Bs (hBS.subset.trans hSE)) hη h)
    · exact Or.inr (moment_of_weighted_graph_gap (fun x => P Bs x * (𝔼 y, K x y)) _ p hp
        (fun x => mul_nonneg (hPB_nn x) (expect_nonneg fun y _ => hK_nn x y)) (hTcnt ▸ hsmall_cnt T hTS) hVmax hη (by linarith only [H, h]))
  -- Extract edge witness (e', grid moment or degree moment)
  have hwit : ∃ e' ∈ E, (∃ r q : ℕ, 0 < r ∧ 0 < q ∧ ((r * q : ℕ) : ℝ) ≤ M ∧ (1 + δ) ^ (r * q) ≤ 𝔼 y : Fin q → X e'.2, (𝔼 x, ∏ j, F e' x (y j)) ^ r) ∨
      ∃ q : ℕ, 0 < q ∧ (q : ℝ) ≤ M ∧ δ ^ q ≤ 𝔼 x, |(𝔼 y, F e' x y) - 1| ^ q := by
    have hpM : (p : ℝ) ≤ M := (by nlinarith only [hm₁, show (0 : ℝ) ≤ p by positivity] : (p : ℝ) ≤ 2 * p * m).trans (le_max_left _ _)
    rcases hsink_disj with H | H
    case inr =>
      have hsc : (𝔼 x : ∀ i, X i, |D (x e.1) - 1| ^ p) = 𝔼 u, |D u - 1| ^ p :=
        (expect_injective_coords (X := X) (fun _ : Unit => e.1) (fun _ _ _ => Subsingleton.elim ..) (fun u => |D (u ()) - 1| ^ p)).trans
          (Fintype.expect_equiv (Equiv.funUnique Unit (X e.1)) _ _ fun _ => rfl)
      exact ⟨e, heE, Or.inr ⟨p, hp, hpM, (pow_le_pow_left₀ hδ.le hdeg p).trans (H.trans_eq hsc)⟩⟩
    by_cases hn : As.Nonempty
    · let : Nonempty As := hn.to_subtype
      have hmem (a' : As) : (a'.val.1, e.2) = a'.val := Prod.ext rfl (mem_filter.mp a'.prop).2.symm
      let v : Option As → I := fun i => i.elim e.1 fun a' => a'.val.1
      have hv : Function.Injective v := fun i j hij => by
        rcases i with _ | a1 <;> rcases j with _ | a2
        · rfl
        · exact False.elim ((mem_erase.mp (mem_filter.mp a2.prop).1).1 ((hmem a2).symm.trans (Prod.ext hij.symm rfl)))
        · exact False.elim ((mem_erase.mp (mem_filter.mp a1.prop).1).1 ((hmem a1).symm.trans (Prod.ext hij rfl)))
        · exact congrArg some (Subtype.ext (Prod.ext hij ((mem_filter.mp a1.prop).2.trans (mem_filter.mp a2.prop).2.symm)))
      let J (i : Option As) : X (v i) → X e.2 → ℝ := match i with
        | none => fun x y => F e x y - D x
        | some a' => fun x y => F (a'.val.1, e.2) x y
      have hprod (x : ∀ j, X j) (y : X e.2) : (∏ i, J i (x (v i)) y) = (F e (x e.1) y - D (x e.1)) * K x y := by
        rw [Fintype.prod_option]; apply congrArg (_ * ·); dsimp only [K]; rw [← prod_attach As]
        apply prod_congr rfl; rintro ⟨⟨u, z⟩, hz⟩ _; have heq : z = e.2 := (mem_filter.mp hz).2; subst z; simp [J, v]
      have hstar : (η / 8) ^ p ≤ 𝔼 u : ∀ i, X (v i), (𝔼 y, ∏ i, J i (u i) y) ^ p := by
        rw [← expect_injective_coords (X := X) v hv]; simp_rw [hprod, ← he.pow_abs (𝔼 y, _)]; exact H
      have hAE : As ⊆ E := fun a' ha' => hSE (mem_erase.mp (mem_filter.mp ha').1).2
      have hcount : Fintype.card As ≤ E.card := by simpa using card_le_card hAE
      have hpow : θ * (1 + δ) ^ Fintype.card As < η / 8 :=
        (mul_le_mul_of_nonneg_left (pow_le_pow_right₀ (by linarith only [hδ]) hcount) hθ.le).trans_lt hgrowth
      -- Hölder / star-moment split between J none and some a'
      have hsplit_star : θ ^ (2 * p) < twoRowGridMoment (J none) p ∨
          ∃ a' : As, (1 + δ) ^ (p * (2 * Fintype.card As)) < 𝔼 y : Fin p → X e.2, (𝔼 x, ∏ j, J (some a') x (y j)) ^ (2 * Fintype.card As) := by
        by_contra! hall
        let qv : Option As → ℕ := fun i => i.elim 2 fun _ => 2 * Fintype.card As
        let cv : Option As → ℝ := fun i => i.elim θ fun _ => 1 + δ
        have hposA : 0 < Fintype.card As := Fintype.card_pos
        have hqv : ∀ i, 0 < qv i := fun i => by cases i <;> dsimp [qv] <;> omega
        have heqv : ∀ i, Even (qv i) := fun i => by cases i <;> simp [qv]
        have hsumq : ∑ i, ((qv i : ℝ))⁻¹ = 1 := by
          rw [Fintype.sum_option]; simp [qv]; field_simp [Nat.cast_ne_zero.mpr hn.card_ne_zero]; ring
        have hcv : ∀ i, 0 < cv i := fun i => by cases i; exact hθ; dsimp [cv]; linarith only [hδ]
        let Jn (i : Option As) (x : X (v i)) (y : X e.2) := J i x y / cv i
        have hgrid_n (i : Option As) : (𝔼 t : Fin p → X e.2, (𝔼 x, ∏ j, Jn i x (t j)) ^ qv i) ≤ 1 := by
          simp only [Jn, div_eq_mul_inv, prod_mul_distrib, prod_const, card_univ, Fintype.card_fin, ← expect_mul, mul_pow, ← pow_mul, inv_pow]
          rw [← div_eq_mul_inv, div_le_one (pow_pos (hcv i) _)]
          cases i with
          | none => change (𝔼 y : Fin p → X e.2, (𝔼 x, ∏ j, J none x (y j)) ^ 2) ≤ θ ^ (p * 2); rw [← twoRowGridMoment_eq, Nat.mul_comm p 2]; exact hall.1
          | some a' => exact hall.2 a'
        have Hs := star_moment_le_of_grid_bounds Jn p qv hqv heqv hsumq hgrid_n
        simp only [Jn, div_eq_mul_inv, prod_mul_distrib, prod_inv_distrib, ← expect_mul, mul_pow, inv_pow] at Hs
        have Hprod := hstar.trans ((div_le_one (pow_pos (prod_pos fun i _ => hcv i) _)).mp Hs)
        rw [Fintype.prod_option] at Hprod; simp only [cv, Option.elim_none, Option.elim_some, prod_const, card_univ] at Hprod
        exact (not_lt_of_ge Hprod) (pow_lt_pow_left₀ hpow (mul_nonneg hθ.le (pow_nonneg (by linarith only [hδ]) _)) hp.ne')
      rcases hsplit_star with hj | ⟨a', ha'⟩
      · have hzero (x : X e.1) : ∑ y, (F e x y - D x) = 0 := by
          rw [sum_sub_distrib, sum_const, card_univ, nsmul_eq_mul, Fintype.card_mul_expect, sub_self]
        obtain ⟨q, hq, hev, hqM, Hcb⟩ := centered_grid_boost _ hzero hp he hθ hθ₁ hj.le
        have hdisj : (1 + δ) ^ (2 * q) ≤ twoRowGridMoment (F e) q ∨ δ ^ q ≤ 𝔼 x, (D x - 1) ^ q := by
          by_contra! h
          have U := centered_grid_upper (F e) D (fun _ => rfl) hev hδ h.1.le h.2.le
          exact (not_lt_of_ge (Hcb.trans U)) (pow_lt_pow_left₀ (by linarith only [hsep]) (by linarith only [hδ]) (by omega))
        rcases hdisj with hg | hr
        · refine ⟨e, heE, Or.inl ⟨2, q, by decide, hq, ?_, by rwa [← twoRowGridMoment_eq]⟩⟩
          exact (by push_cast; rw [le_div_iff₀ (sq_pos_of_pos hθ)]; linarith only [(le_div_iff₀ (sq_pos_of_pos hθ)).mp hqM] : ((2 * q : ℕ) : ℝ) ≤ 6 * p / θ ^ 2).trans (le_max_right _ _)
        · refine ⟨e, heE, Or.inr ⟨q, hq, ?_, by simp_rw [hev.pow_abs]; exact hr⟩⟩
          exact (hqM.trans (div_le_div_of_nonneg_right (by linarith only [Nat.cast_nonneg (α := ℝ) p] : 3 * (p : ℝ) ≤ 6 * p) (sq_nonneg θ))).trans (le_max_right _ _)
      · refine ⟨(a'.val.1, e.2), by rw [hmem a']; exact hAE a'.prop, Or.inl ⟨2 * Fintype.card As, p, Nat.mul_pos (by decide) Fintype.card_pos, hp, ?_, by rw [Nat.mul_comm (2 * Fintype.card As) p]; exact ha'.le⟩⟩
        have hcR : (Fintype.card As : ℝ) ≤ m := by dsimp [m]; exact_mod_cast hcount
        exact (by push_cast; nlinarith only [mul_le_mul_of_nonneg_left hcR (mul_nonneg (by norm_num : (0 : ℝ) ≤ 2) (Nat.cast_nonneg p))] : ((2 * Fintype.card As * p : ℕ) : ℝ) ≤ 2 * p * m).trans (le_max_left _ _)
    · have hA : As = ∅ := not_nonempty_iff_eq_empty.mp hn
      simp only [K, hA, prod_empty, mul_one, expect_sub_distrib, Fintype.expect_const, D, sub_self, abs_zero, zero_pow hp.ne', expect_const_zero] at H
      exact False.elim ((not_le_of_gt (pow_pos (div_pos hη (by norm_num)) p)) H)
  -- Convert normalized witness on e' into graph_alternatives_of_edge_moments
  obtain ⟨e', he', hw⟩ := hwit
  have hae : 0 < a e' := hα.trans_le (ha e' he').1
  refine ⟨e', he', graph_alternatives_of_edge_moments (A e') hae (ha e' he').2 hδ hδ₁ (fun x => 𝔼 y, if A e' x y then 1 else 0) (fun _ => rfl) ?_⟩
  rcases hw with ⟨r, q, hr, hq, hM, H⟩ | ⟨q, hq, hM, H⟩
  · refine Or.inl ⟨r, q, hr, hq, hM, ?_⟩
    simp only [F, div_eq_mul_inv, prod_mul_distrib, prod_const, card_univ, Fintype.card_fin, ← expect_mul, mul_pow, ← pow_mul, inv_pow, ← complete_grid_count_eq] at H
    rw [Nat.mul_comm q r] at H; simpa only [mul_pow] using (le_div_iff₀ (pow_pos hae _)).mp H
  · refine Or.inr ⟨q, hq, hM, ?_⟩
    have hrow (x : X e'.1) : (𝔼 y, (if A e' x y then (1 : ℝ) else 0) / a e') - 1 = ((𝔼 y, if A e' x y then (1 : ℝ) else 0) - a e') / a e' := by
      simp only [div_eq_mul_inv, ← expect_mul]; field_simp
    simp_rw [F, hrow, abs_div, abs_of_pos hae, div_pow] at H
    simp only [div_eq_mul_inv, ← expect_mul] at H
    have h₁ := mul_le_mul_of_nonneg_left ((le_div_iff₀ (pow_pos hae _)).mp H) (Nat.cast_nonneg (Fintype.card (X e'.1)))
    rw [Fintype.card_mul_expect] at h₁; rw [mul_pow]; linarith only [h₁]

section
variable {G:Type*} [Fintype G] [AddCommGroup G] [DecidableEq G]
theorem rectangle_difference_pairing (A S T:Finset G) (ha:A.Nonempty) (ht:T.Nonempty) :
   (A.card:ℝ)*T.card*(∑ x∈S,differenceMass A T x) =
     (((S ×ˢ T).filter (fun z => z.1+z.2∈A)).card:ℝ):=by
 classical
 have hp:(A.card:ℝ) ≠ 0:=Nat.cast_ne_zero.mpr ha.card_ne_zero
 have hq:(T.card:ℝ) ≠ 0:=Nat.cast_ne_zero.mpr ht.card_ne_zero
 have inner (x:G):(A.card:ℝ)*T.card*differenceMass A T x =
     ∑ y∈T,(if x+y∈A then (1:ℝ) else 0):=by
   rw [differenceMass,mul_sum]
   calc _ = ∑ y,if y∈T then (if x+y∈A then (1:ℝ) else 0) else 0:=by
              apply sum_congr rfl
              intro y _
              by_cases hy:y∈T <;> by_cases hx:x+y∈A <;> simp [uniformMass,hy,hx,add_comm y x]
              field_simp
        _=_:=by rw [← sum_filter]; simp
 rw [mul_sum]
 simp_rw [inner]
 rw [← sum_product (f:=fun z:G × G => if z.1+z.2∈A then (1:ℝ) else 0)]
 simp only [← sum_filter,sum_const,nsmul_eq_mul,mul_one]
end
theorem configurations_of_local_graph {G:Type*} [AddCommGroup G] [Fintype G] {k:ℕ}
   (T:Finset G) (V:Fin k→Finset G) (hV:∀ i,V i⊆T)
   (A:(e:Fin k × Fin k)→V e.1→V e.2→Prop) [∀ e x y,Decidable (A e x y)]
   (hm:∀ i j,i<j → ∀ (x:V i) (y:V j),A (i,j) x y → ∃ z∈T,(x:G)+y=z+z) :
   let E:=(univ:Finset (Fin k × Fin k)).filter (fun e => e.1<e.2)
   (∏ i,((V i).card:ℝ))*(𝔼 x:(∀ i,V i),∏ e∈E,
     if A e (x e.1) (x e.2) then (1:ℝ) else 0)≤(configurationTuples k T).card:=by
 classical
 intro E
 let S:=(univ:Finset (∀ i,V i)).filter fun x => ∀ e∈E,A e (x e.1) (x e.2)
 have hcard:S.card≤(configurationTuples k T).card:=by
   apply card_le_card_of_injOn (fun x i => (x i:G))
   · intro x hx
     apply mem_filter.mpr
     refine ⟨mem_univ _,fun i => hV i (x i).prop,?_⟩
     have hpair (i j) (hij:i<j):=hm i j hij (x i) (x j)
       ((mem_filter.mp hx).2 (i,j) (mem_filter.mpr ⟨mem_univ _,hij⟩))
     intro i j hij
     rcases lt_or_gt_of_ne hij with h|h
     · exact hpair i j h
     · simpa only [add_comm (x j:G) (x i)] using hpair j i h
   · intro x hx y hy h
     exact funext fun i => Subtype.ext (congrFun h i)
 have hn:(Fintype.card (∀ i,V i):ℝ)=∏ i,((V i).card:ℝ):=by simp [Fintype.card_pi]
 rw [← hn,Fintype.card_mul_expect]
 have hprod (x:∀ i,V i):(∏ e∈E,if A e (x e.1) (x e.2) then (1:ℝ) else 0) =
     if x∈S then 1 else 0:=by
   by_cases h:∀ e∈E,A e (x e.1) (x e.2)
   · rw [if_pos (mem_filter.mpr ⟨mem_univ _,h⟩)]
     exact prod_eq_one (fun e he => if_pos (h e he))
   · push Not at h
     obtain ⟨e,he,hf⟩:=h
     have hx:x ∉ S:=fun hx => hf ((mem_filter.mp hx).2 e he)
     rw [if_neg hx]
     exact prod_eq_zero he (if_neg hf)
 simp_rw [hprod]
 simpa only [← sum_filter,filter_mem_eq_inter,univ_inter,sum_const,nsmul_eq_mul,mul_one,Nat.cast_le] using hcard
section
variable {G:Type*} [Fintype G] [AddCommGroup G] [DecidableEq G]
/-- Edge density on the actual group elements in two vertex classes. -/
noncomputable def sumEdgeDensity (Q S T:Finset G):ℝ :=
 𝔼 x∈S,𝔼 y∈T,if x+y∈Q then (1:ℝ) else 0
omit [Fintype G] in
theorem sumEdgeDensity_count (Q S T:Finset G) :
   (S.card:ℝ)*T.card*sumEdgeDensity Q S T =
     (((S ×ˢ T).filter (fun z => z.1+z.2∈Q)).card:ℝ):=by
 rw [sumEdgeDensity,← expect_product',← Nat.cast_mul,← card_product,card_mul_expect]
 simp only [← sum_filter,sum_const,nsmul_eq_mul,mul_one]
theorem sumEdgeDensity_gap (Q S T B:Finset G) (hq:Q.Nonempty) (ht:T.Nonempty)
   {ε:ℝ} (h:ε*((Q.card:ℝ)/B.card) ≤ |sumEdgeDensity Q S T-(Q.card:ℝ)/B.card|) :
   S.card*(ε/(B.card:ℝ)) ≤ |∑ x∈S,(differenceMass Q T x-(B.card:ℝ)⁻¹)|:=by
 have id:=(sumEdgeDensity_count Q S T).trans (rectangle_difference_pairing Q S T hq ht).symm
 have h1:(S.card:ℝ)*sumEdgeDensity Q S T=Q.card*∑ x∈S,differenceMass Q T x:=by
   apply mul_right_cancel₀ (Nat.cast_ne_zero.mpr ht.card_ne_zero:(T.card:ℝ) ≠ 0)
   linarith only [id]
 have h2:(S.card:ℝ)*(sumEdgeDensity Q S T-(Q.card:ℝ)/B.card) =
     Q.card*∑ x∈S,(differenceMass Q T x-(B.card:ℝ)⁻¹):=by
   simp only [sum_sub_distrib,sum_const,nsmul_eq_mul]
   rw [mul_sub,h1]
   ring
 have habs:=congrArg abs h2
 simp only [abs_mul,Nat.abs_cast] at habs
 have H:=mul_le_mul_of_nonneg_left h (Nat.cast_nonneg S.card (α:=ℝ))
 rw [habs] at H
 apply le_of_mul_le_mul_left _ (Nat.cast_pos.mpr hq.card_pos:(0:ℝ)<Q.card)
 convert H using 1
 ring
omit [Fintype G] in
theorem sumEdgeDensity_subtype (Q U V:Finset G) (S:Finset U) (T:Finset V) :
   rectAverage (fun (x:U) (y:V) => (x:G)+y∈Q) S T =
     sumEdgeDensity Q (S.image Subtype.val) (T.image Subtype.val):=by
 classical
 simp only [rectAverage,sumEdgeDensity,expect_image Subtype.val_injective.injOn]
 apply expect_congr rfl
 intro x _
 apply expect_congr rfl
 intro y _
 by_cases h:(x:G)+y∈Q <;> simp [h]
omit [Fintype G] in
theorem sumEdgeDensity_row (Q S T:Finset G) (hs:S.Nonempty)
   {a:ℝ} :
   ((∀ x∈S,(𝔼 y:T,if x+(y:G)∈Q then (1:ℝ) else 0)≤a) →
     sumEdgeDensity Q S T≤a) ∧
   ((∀ x∈S,a≤𝔼 y:T,if x+(y:G)∈Q then (1:ℝ) else 0) →
     a ≤ sumEdgeDensity Q S T):=by
 classical
 have eqn (x:G):(𝔼 y:T,if x+(y:G)∈Q then (1:ℝ) else 0) =
     𝔼 y∈T,if x+y∈Q then (1:ℝ) else 0:=by
   rw [Fintype.expect_eq_sum_div_card,expect_eq_sum_div_card,Fintype.card_coe]
   congr 1
   exact sum_attach T (fun y => if x+y∈Q then (1:ℝ) else 0)
 constructor <;> intro h
 · calc sumEdgeDensity Q S T≤𝔼 _x∈S,a:=expect_le_expect fun x hx => (eqn x).symm.trans_le (h x hx)
        _=a:=expect_const hs _
 · calc a=𝔼 _x∈S,a:=(expect_const hs _).symm
        _ ≤ sumEdgeDensity Q S T:=expect_le_expect fun x hx => (h x hx).trans_eq (eqn x)
end
/-- The three normalized discrepancies and the dense rectangle use the
same gain parameter. Here d is the gain returned by graph counting. -/
theorem sum_edge_thresholds {α q a d:ℝ} (hα:0≤α) (hd:0≤d) (hd₁:d≤1)
   (hq:|q-α| ≤ d*α/16) :
   (d*α/4 ≤ |a-α| → (d/16)*q ≤ |a-q|) ∧
   (|a-α| ≤ d*α/4 →
     (1+d/4)*q≤(1+d)*a∧(1-d)*a≤(1-d/4)*q):=by
 obtain ⟨ql,qu⟩:=abs_le.mp hq
 have dq:=mul_nonneg hd hα
 have dq':=mul_le_mul_of_nonneg_right hd₁ hα
 have q₂:q≤2*α:=by linarith
 have d₂:=mul_le_mul_of_nonneg_left q₂ hd
 constructor
 · intro h
   have ht:=abs_add_le (a-q) (q-α)
   rw [sub_add_sub_cancel] at ht
   linarith
 · intro h
   obtain ⟨al,au⟩:=abs_le.mp h
   have lo:α/2≤a:=by linarith
   have lo':0≤q:=by linarith
   have qa:q≤(17/16)*α:=by linarith
   have da:=mul_le_mul_of_nonneg_left lo hd
   have qb:=mul_le_mul_of_nonneg_left qa hd
   have aa:(3/4)*α≤a:=by linarith
   have da':=mul_le_mul_of_nonneg_left aa hd
   constructor <;> nlinarith only [al,au,ql,qu,da',qb,dq]
section
variable {G:Type*} [AddCommGroup G] [Fintype G] [DecidableEq G]
set_option maxHeartbeats 1000000 in
/-- Apply the graph count to the sum relation on the actual vertex classes.
The two row tails keep their original costs and use subsets of the first class. -/
theorem local_sum_graph {k:ℕ} (hk:2≤k) (T:Finset G) (V Q:Fin k→Finset G)
   (hv:∀ i,(V i).Nonempty) (hV:∀ i,V i⊆T)
   (hQ:∀ i,∀ z∈Q i,∃ w∈T,z=w+w)
   {α:ℝ} (hα:0<α) (hα₁:α≤1)
   (ha:∀ i j,i<j→α ≤ sumEdgeDensity (Q j) (V i) (V j)) :
   let E:=(univ:Finset (Fin k × Fin k)).filter (fun e => e.1<e.2)
   let a:=fun (e:Fin k × Fin k) => sumEdgeDensity (Q e.2) (V e.1) (V e.2)
   let m:ℝ:=E.card
   let p:ℕ:=2*⌈m*(1+Real.log α⁻¹)⌉₊
   let θ:ℝ:=(1/2)/(128*m)
   let δ:=θ^2/64
   let M:ℝ:=max (2*p*m) (6*p/θ^2)
   (∏ i,((V i).card:ℝ))*(1/2*∏ e∈E,a e)≤(configurationTuples k T).card ∨
     ∃ e∈E,
       (∃ S⊆V e.1,∃ U⊆V e.2,
         Real.exp (-(4/δ+M*Real.log (a e)⁻¹))*(V e.1).card≤S.card ∧
         Real.exp (-(4/δ+M*Real.log (a e)⁻¹))*(V e.2).card≤U.card ∧
         (1+δ/4)*a e ≤ sumEdgeDensity (Q e.2) S U) ∨
       (∃ S⊆V e.1,Real.exp (-(Real.log 4+M*Real.log δ⁻¹))*(V e.1).card≤S.card ∧
         sumEdgeDensity (Q e.2) S (V e.2)≤(1-δ/4)*a e) ∨
       (∃ S⊆V e.1,Real.exp (-(Real.log 4+M*Real.log (δ*a e)⁻¹))*(V e.1).card≤S.card ∧
         (1+δ/4)*a e ≤ sumEdgeDensity (Q e.2) S (V e.2)):=by
 classical
 intro E a m p θ δ M
 let A (e:Fin k × Fin k) (x:V e.1) (y:V e.2):=(x:G)+y∈Q e.2
 let (i:Fin k):Nonempty (V i):=(hv i).to_subtype
 have config:=configurations_of_local_graph (G:=G) T V hV A (fun _ j _ x y h => hQ j ((x:G)+y) h)
 let c:=𝔼 x:(∀ i,V i),∏ e∈E,if A e (x e.1) (x e.2) then (1:ℝ) else 0
 change (∏ i,((V i).card:ℝ))*c≤_ at config
 by_cases hc:1/2*(∏ e∈E,a e)≤c
 · exact Or.inl ((mul_le_mul_of_nonneg_left hc (by positivity)).trans config)
 have he:E.Nonempty:=⟨(⟨0,by omega⟩,⟨1,by omega⟩),mem_filter.mpr ⟨mem_univ _,by exact (Nat.zero_lt_one)⟩⟩
 have hgap:1/2*(∏ e∈E,a e) ≤ |c-(∏ e∈E,a e)|:=by
   linarith only [lt_of_not_ge hc,neg_le_abs (c-(∏ e∈E,a e))]
 have upper (S U Q':Finset G) (hs:S.Nonempty) (hu:U.Nonempty):sumEdgeDensity Q' S U≤1:=by
   unfold sumEdgeDensity
   calc _≤𝔼 _x∈S,𝔼 _y∈U,(1:ℝ) :=
             expect_le_expect fun x _ => expect_le_expect fun y _ => by split <;> norm_num
        _=_:=by simp [expect_const hs,expect_const hu]
 obtain ⟨e,he',H⟩:=quantitative_graph_counting (X:=fun i => ↥(V i)) E he (fun _ h => (mem_filter.mp h).2) A a hα hα₁
   (fun e h => ⟨ha _ _ (mem_filter.mp h).2,upper (V e.1) (V e.2) (Q e.2) (hv _) (hv _)⟩)
   (by norm_num:(0:ℝ)<1/2) (by norm_num) hgap
 refine Or.inr ⟨e,he',?_⟩
 have sub {W:Finset G} (S:Finset W):S.image Subtype.val⊆W:=by
   intro x hx
   obtain ⟨y,_,rfl⟩:=mem_image.mp hx
   exact y.prop
 have dc {W:Finset G} (S:Finset W) {r:ℝ} (h:r≤(S.dens:ℝ)) :
     r*W.card≤(S.image Subtype.val).card:=by
   rw [card_image_of_injective _ Subtype.val_injective]
   have hh:=mul_le_mul_of_nonneg_right h (Nat.cast_nonneg (Fintype.card W) (α:=ℝ))
   rw [nnratCast_dens_mul_natCast_card] at hh
   simpa only [Fintype.card_coe] using hh
 rcases H with ⟨S,U,hS,hU,h⟩|⟨S,hS,h⟩|⟨S,hS,h⟩
 · exact Or.inl ⟨_,sub S,_,sub U,dc S hS,dc U hU,h.trans_eq (sumEdgeDensity_subtype (Q e.2) (V e.1) (V e.2) S U)⟩
 · right; left
   have hcard:Real.exp (-(Real.log 4+M*Real.log δ⁻¹))*(V e.1).card≤(S.image Subtype.val).card:=by
     simpa only [Fintype.card_coe,card_image_of_injective _ Subtype.val_injective] using hS
   have hpos:(0:ℝ)<(S.image Subtype.val).card :=
     (mul_pos (Real.exp_pos _) (Nat.cast_pos.mpr (hv _).card_pos)).trans_le hcard
   refine ⟨_,sub S,hcard,(sumEdgeDensity_row _ _ _ (card_pos.mp (Nat.cast_pos.mp hpos))).1 ?_⟩
   intro x hx
   obtain ⟨y,hy,rfl⟩:=mem_image.mp hx
   exact h y hy
 · right; right
   have hcard:Real.exp (-(Real.log 4+M*Real.log (δ*a e)⁻¹))*(V e.1).card≤(S.image Subtype.val).card:=by
     simpa only [Fintype.card_coe,card_image_of_injective _ Subtype.val_injective] using hS
   have hpos:(0:ℝ)<(S.image Subtype.val).card :=
     (mul_pos (Real.exp_pos _) (Nat.cast_pos.mpr (hv _).card_pos)).trans_le hcard
   refine ⟨_,sub S,hcard,(sumEdgeDensity_row _ _ _ (card_pos.mp (Nat.cast_pos.mp hpos))).2 ?_⟩
   intro x hx
   obtain ⟨y,hy,rfl⟩:=mem_image.mp hx
   exact h y hy
end
section
variable {G:Type*} [AddCommGroup G] [Fintype G]
/-- Transport a density-increment state through an additive change of variables. -/
noncomputable def LocalConfigurationSet.map (s:LocalConfigurationSet G) (e:G ≃+ G) :
   LocalConfigurationSet G where
 ambient:=s.ambient.map e
 radius:=s.radius
 radius_pos:=s.radius_pos
 radius_le_one:=s.radius_le_one
 flat:=by
   intro γ hγ
   obtain ⟨χ,hχ,rfl⟩:=(BohrSet.mem_map_frequencies _ _ _).mp hγ
   rw [BohrSet.map_width]
   convert s.flat χ hχ using 2
   ext x
   simp
 regular:=s.ambient.regular_map e s.regular
 frequency_nonempty:=by
   obtain ⟨χ,hχ⟩:=s.frequency_nonempty
   exact ⟨_,(BohrSet.mem_map_frequencies _ _ _).mpr ⟨χ,hχ,rfl⟩⟩
 points:=s.points.map e.toEquiv.toEmbedding
 inside:=by
   intro x hx
   obtain ⟨y,hy,rfl⟩:=mem_map.mp hx
   exact (BohrSet.map_mem_carrier _ _ _).mpr (s.inside hy)
 nonempty:=s.nonempty.map
@[simp] theorem LocalConfigurationSet.density_map (s:LocalConfigurationSet G) (e:G ≃+ G) :
    (s.map e).density=s.density:=by simp [LocalConfigurationSet.density,LocalConfigurationSet.map]
noncomputable def frequencyPerm (e:G ≃+ G):Equiv.Perm (AddCharacter G) where
  toFun χ:=χ.comp e.symm.toAddMonoidHom
  invFun χ:=χ.comp e.toAddMonoidHom
  left_inv χ:=by ext x; simp
  right_inv χ:=by ext x; simp
noncomputable def pairedBohr (s:LocalConfigurationSet G) (e:G ≃+ G):BohrSet G:=by
 classical
 exact ⟨s.ambient.frequencies ∪ s.ambient.frequencies.image (frequencyPerm e),fun _ => s.radius⟩
theorem pairedBohr_rank (s:LocalConfigurationSet G) (e:G ≃+ G) :
   (pairedBohr s e).rank≤2*s.ambient.rank:=by
 classical
 unfold pairedBohr BohrSet.rank
 exact (card_union_le _ _).trans (by rw [card_image_of_injective _ (frequencyPerm e).injective,two_mul])
theorem pairedBohr_windows (s:LocalConfigurationSet G) (e:G ≃+ G) (r:ℝ≥0) :
   let D:=(pairedBohr s e).dilate r
   D.carrier⊆(s.ambient.dilate r).carrier∧(D.map e.symm).carrier⊆(s.ambient.dilate r).carrier:=by
 classical
 intro D
 have mem (x:G) (hx:x∈D.carrier) (χ:AddCharacter G) (hc:χ∈(pairedBohr s e).frequencies) :
     ‖χ x‖ ≤ (r*s.radius:ℝ≥0):=(BohrSet.mem_carrier _ _).mp hx χ hc
 constructor
 · intro x hx
   apply (BohrSet.mem_carrier _ _).mpr
   intro χ hχ
   rw [BohrSet.dilate_width,s.flat χ hχ]
   exact mem x hx χ (mem_union_left _ hχ)
 · intro x hx
   have hh:e x∈D.carrier:=(D.map_mem_carrier e.symm (e x)).mp (by simpa using hx)
   apply (BohrSet.mem_carrier _ _).mpr
   intro χ hχ
   rw [BohrSet.dilate_width,s.flat χ hχ]
   have h:=mem _ hh ((frequencyPerm e) χ) (mem_union_right _ (mem_image_of_mem _ hχ))
   simpa [frequencyPerm] using h
theorem pairedBohr_orbit (s:LocalConfigurationSet G) (e:G ≃+ G)
   (R:BohrSet G) (Δ:Finset (AddCharacter G))
   (hR:R.frequencies=(pairedBohr s e).frequencies∪Δ) :
   let p:=frequencyPerm e
   let covered:=fun (D:Finset (AddCharacter G)) (f:AddCharacter G) =>
     f∈D ∨ ∃ z ∈ s.ambient.frequencies,∃ j:ℤ,-1≤j∧j≤1∧f=(p^j) z
   (∀ f∈R.frequencies,covered Δ f) ∧
   ∃ D:Finset (AddCharacter G),D.card=Δ.card ∧ ∀ f∈(R.map e.symm).frequencies,covered D f:=by
 classical
 intro p covered
 have unpack {f} (h:f∈R.frequencies) :
     f∈Δ∨f ∈ s.ambient.frequencies ∨ ∃ z ∈ s.ambient.frequencies,p z=f:=by
   rw [hR] at h
   rcases mem_union.mp h with h|h
   · rcases mem_union.mp h with h|h
     · exact Or.inr (Or.inl h)
     · exact Or.inr (Or.inr (mem_image.mp h))
   · exact Or.inl h
 constructor
 · intro f hf
   rcases unpack hf with hd|hz|⟨z,hz,rfl⟩
   · exact Or.inl hd
   · exact Or.inr ⟨f,hz,0,by decide,by decide,by simp⟩
   · exact Or.inr ⟨z,hz,1,by decide,by decide,by simp⟩
 · refine ⟨Δ.image p.symm,card_image_of_injective _ p.symm.injective,?_⟩
   intro f hf
   obtain ⟨χ,hχ,rfl⟩:=(BohrSet.mem_map_frequencies _ _ _).mp hf
   change covered _ (p.symm χ)
   rcases unpack hχ with hd|hz|⟨z,hz,rfl⟩
   · exact Or.inl (mem_image_of_mem _ hd)
   · exact Or.inr ⟨χ,hz,-1,by decide,by decide,by simp⟩
   · exact Or.inr ⟨z,hz,0,by decide,by decide,by simp⟩
end
section
variable {G:Type*} [AddCommGroup G] [Fintype G]
theorem graph_scale_family (B:BohrSet G) (k:ℕ) {lam:ℝ≥0} (hlam:lam≤1) :
   ∃ r:Fin k→ℝ≥0,(∀ i,(lam/2)^k≤r i∧r i≤lam∧(B.dilate (r i)).Regular) ∧
     ∀ i j,i<j → r i≤lam*r j:=by
 obtain ⟨u,h₀,hreg,h⟩:=B.regular_scale_sequence lam
 refine ⟨fun i => u (k-i.val),?_,?_⟩
 · intro i
   have hi:0<k-i.val:=Nat.sub_pos_of_lt i.isLt
   obtain ⟨n,hn⟩:=Nat.exists_eq_succ_of_ne_zero hi.ne'
   have hs:=h 0 (k-i.val)
   simp only [h₀,Nat.zero_add,mul_one] at hs
   have hhalf:lam/2≤1:=by rw [div_le_iff₀ (by norm_num)]; simpa using hlam.trans (by norm_num:(1:ℝ≥0)≤2)
   exact ⟨(pow_le_pow_of_le_one zero_le hhalf (Nat.sub_le _ _)).trans hs.1,
     hs.2.trans (by rw [hn,pow_succ]; exact mul_le_of_le_one_left zero_le (pow_le_one₀ zero_le hlam)),
     by change (B.dilate (u (k-i.val))).Regular; rw [hn]; exact hreg n⟩
 · intro i j hij
   have hij':i.val<j.val:=hij
   have hj:=j.isLt
   have eqn:k-i.val=(k-j.val)+(j.val-i.val):=by omega
   obtain ⟨n,hn⟩:=Nat.exists_eq_succ_of_ne_zero (Nat.sub_pos_of_lt hij').ne'
   change u (k-i.val)≤lam*u (k-j.val)
   rw [eqn]
   exact (h _ _).2.trans (mul_le_mul_of_nonneg_right (by
     rw [hn,pow_succ]; exact mul_le_of_le_one_left zero_le (pow_le_one₀ zero_le hlam)) zero_le)
theorem local_graph_count_bound {k:ℕ} (T:Finset G) (V:Fin k→Finset G)
   (E:Finset (Fin k × Fin k)) (a:Fin k × Fin k→ℝ)
   {α v:ℝ} (hα:0≤α) (hv:0≤v) (hV:∀ i,v*Fintype.card G≤(V i).card)
   (ha:∀ e∈E,α≤a e)
   (hc:(∏ i,((V i).card:ℝ))*(1/2*∏ e∈E,a e)≤(configurationTuples k T).card) :
   v^k*(1/2*α^E.card)≤(configurationTuples k T).card/(Fintype.card G:ℝ)^k:=by
 classical
 have hg:0<(Fintype.card G:ℝ):=Nat.cast_pos.mpr Fintype.card_pos
 rw [le_div_iff₀ (pow_pos hg _)]
 have hleft:(v*(Fintype.card G:ℝ))^k ≤ ∏ i,((V i).card:ℝ):=by
   simpa using (prod_le_prod (s:=univ) (fun (_:Fin k) _ => mul_nonneg hv hg.le) (fun i _ => hV i))
 have hright:α^E.card ≤ ∏ e∈E,a e:=by
   simpa using (prod_le_prod (s:=E) (fun _ _ => hα) ha)
 calc _=(v*(Fintype.card G:ℝ))^k*(1/2*α^E.card):=by rw [mul_pow]; ring
      _≤_:=(mul_le_mul hleft (mul_le_mul_of_nonneg_left hright (by norm_num))
                 (by positivity) (by positivity)).trans hc
end
section
variable {G:Type*} [AddCommGroup G] [Fintype G] [DecidableEq G]
/-- The ordinary vertex sets and doubled midpoint sets come from the same translate. -/
theorem local_graph_windows {k:ℕ} (hk:0<k) (s:LocalConfigurationSet G)
   (e:G ≃+ G) (he:∀ y,e y=y+y) (r:Fin k→ℝ≥0) {τ:ℝ≥0}
   (hr:∀ i,r i≤τ) (hτ:τ≤1/(100*(max s.ambient.rank 1:ℕ):ℝ≥0))
   {η:ℝ} (hη:200*((max s.ambient.rank 1:ℕ):ℝ)*τ≤η) :
   let D:=fun i => (pairedBohr s e).dilate (r i)
   (∃ (x:G) (V Q:Fin k→Finset G),∀ i,
     V i⊆(D i).carrier∧Q i⊆(D i).carrier ∧
     (∀ y∈V i,x+y ∈ s.points) ∧
     (∀ z∈Q i,∃ y,x+y ∈ s.points∧z=y+y) ∧
     |((V i).card:ℝ)/(D i).carrier.card-s.density| ≤ 4*k*η ∧
     |((Q i).card:ℝ)/(D i).carrier.card-s.density| ≤ 4*k*η) ∨
   ∃ x i,s.density+η≤translatedDensity s.points (D i).carrier x ∨
     s.density+η≤translatedDensity s.points ((D i).map e.symm).carrier x:=by
 classical
 intro D
 let _:Nonempty (Fin k):=⟨⟨0,hk⟩⟩
 let W (u:Fin k × Bool):=if u.2 then ((D u.1).map e.symm).carrier else (D u.1).carrier
 have hw (u):(W u).Nonempty:=by
   dsimp [W]; split <;> exact BohrSet.carrier_nonempty _
 have sub (u):W u⊆(s.ambient.dilate τ).carrier:=by
   have h:=pairedBohr_windows s e (r u.1)
   dsimp [W]; split
   · exact h.2.trans (BohrSet.carrier_mono (hr _))
   · exact h.1.trans (BohrSet.carrier_mono (hr _))
 obtain H|⟨x,⟨i,b⟩,h⟩:=s.ambient.simultaneous_translate s.regular s.points s.nonempty s.inside W hw hτ sub hη
 · obtain ⟨x,hx⟩:=H
   let cut (S:Finset G):=S.filter fun y => x+y ∈ s.points
   refine Or.inl ⟨x,fun i => cut (D i).carrier,
     fun i => (cut ((D i).map e.symm).carrier).map e.toEquiv.toEmbedding,?_⟩
   intro i
   refine ⟨filter_subset _ _,?_,fun y hy => (mem_filter.mp hy).2,?_,?_,?_⟩
   · intro y hy
     obtain ⟨z,hz,rfl⟩:=mem_map.mp hy
     have hz':=(mem_filter.mp hz).1
     exact ((D i).map_mem_carrier e.symm (e z)).mp (by simpa using hz')
   · intro y hy
     obtain ⟨z,hz,rfl⟩:=mem_map.mp hy
     exact ⟨z,(mem_filter.mp hz).2,he z⟩
   · have hh:=hx (i,false)
     rw [translatedDensity_eq_card] at hh
     simpa [W,cut,Fintype.card_prod,LocalConfigurationSet.density,mul_assoc,mul_left_comm,mul_comm,show (2:ℝ)*2=4 by norm_num] using hh
   · have hh:=hx (i,true)
     rw [translatedDensity_eq_card] at hh
     simpa [W,cut,Fintype.card_prod,LocalConfigurationSet.density,mul_assoc,mul_left_comm,mul_comm,show (2:ℝ)*2=4 by norm_num] using hh
 · refine Or.inr ⟨x,i,?_⟩
   cases b
   · exact Or.inl h
   · exact Or.inr h
end
/-- A dense sum rectangle gives a convolution gain on its midpoint set Q.
The order,dimension and width are the quantities used in the iteration. -/
theorem local_rectangle_increment {P : ℕ} [NeZero P]
    (B D U V : BohrSet (ZMod P)) (hD : D.Regular) (hU : U.Regular) (hV : V.Regular)
    (Q S T : Finset (ZMod P)) (hq : Q.Nonempty) (hs : S.Nonempty) (ht : T.Nonempty)
    (hQ : Q ⊆ B.carrier) (hT : T ⊆ B.carrier) (hS : S ⊆ D.carrier)
    {δ τ : ℝ≥0} (hδ : 2 * δ ≤ 1 / (100 * (max D.rank 1 : ℕ) : ℝ≥0))
    (hu : U.carrier ⊆ (D.dilate δ).carrier) (hv : V.carrier ⊆ (D.dilate δ).carrier)
    (hτ : τ ≤ 1 / (100 * (max U.rank 1 : ℕ) : ℝ≥0)) (hvu : V.carrier ⊆ (U.dilate τ).carrier)
    {ε : ℝ} (hε : 0 < ε) (hε₁ : ε ≤ 1)
    (hrect : (1 + 2 * ε) * ((Q.card : ℝ) / B.carrier.card) ≤ sumEdgeDensity Q S T)
    (ρ : ℝ≥0) (hρ : ρ ≤ 1) (hw : ∀ γ ∈ V.frequencies, ρ ≤ V.width γ) :
    let m := (B.carrier.card : ℝ)⁻¹
    let ν := (ε * m * Real.sqrt ((Q.card : ℝ) * T.card) / 64).toNNReal
    ∃ p : ℕ, 0 < p ∧ (p : ℝ) ≤ 2 + 8 * (Real.log (2 * D.carrier.card / (S.card : ℝ)) + Real.log (32 / ε)) / ε ∧
      let d' := momentRankBudget (Q.card * m) (T.card * m) ε p (smoothingLength ν)
      ∃ (Δ : Finset (AddCharacter (ZMod P))) (R : BohrSet (ZMod P)) (ρ' : ℝ≥0),
        Δ.card ≤ d' ∧ R.Regular ∧ R.frequencies = V.frequencies ∪ Δ ∧ (∀ γ, R.width γ = ρ') ∧
        ρ * ν / (80000000 * (max V.rank 1 : ℕ) ^ 3 * (2 * (d' : ℝ≥0) + 1)) ≤ ρ' ∧
        ∃ x, (1 + ε / 2) * m ≤ massConv (uniformMass Q) (uniformMass R.carrier) x := by
  intro m ν
  have hm : 0 < m := inv_pos.mpr (Nat.cast_pos.mpr B.carrier_nonempty.card_pos)
  have hSc : 0 < (S.card : ℝ) := Nat.cast_pos.mpr hs.card_pos
  have bounded (A : Finset (ZMod P)) (h : A ⊆ B.carrier) : (A.card : ℝ) * m ≤ 1 :=
    (div_le_one (Nat.cast_pos.mpr B.carrier_nonempty.card_pos)).mpr (Nat.cast_le.mpr (card_le_card h))
  let LD := Real.log (2 * D.carrier.card / (S.card : ℝ)); let H0 := Real.log (32 / ε)
  have hLD_pos : 0 < LD := Real.log_pos ((lt_div_iff₀ hSc).mpr (by linarith only [hSc, show (S.card : ℝ) ≤ D.carrier.card from Nat.cast_le.mpr (card_le_card hS)]))
  have hH0_pos : 0 < H0 := Real.log_pos ((lt_div_iff₀ hε).mpr (by linarith only [hε₁]))
  let q0 : ℕ := ⌈4 * (LD + H0) / ε⌉₊; let p := 2 * q0
  have hq0 : 0 < q0 := Nat.ceil_pos.mpr (by positivity)
  have hp : 0 < p := by omega
  have hev : Even p := even_two_mul _
  have hhd : 4 * (LD + H0) ≤ (q0 : ℝ) * ε := (div_le_iff₀ hε).mp (Nat.le_ceil _)
  have hle : (p : ℝ) ≤ 2 + 8 * (LD + H0) / ε := by
    have h1 := (lt_div_iff₀ hε).mp (show (q0 : ℝ) - 1 < 4 * (LD + H0) / ε by linarith only [Nat.ceil_lt_add_one (a := 4 * (LD + H0) / ε) (by positivity)])
    have h2 : 2 * (q0 : ℝ) - 2 ≤ 8 * (LD + H0) / ε := (le_div_iff₀ hε).mpr (by linarith only [h1])
    dsimp [p]; push_cast; linarith only [h2]
  have hord : 8 * H0 ≤ p * ε := by dsimp [p]; push_cast; linarith only [hhd, hLD_pos]
  let a := (1 + 2 * ε) * m; let b := (1 + ε) * m
  have hb : 0 < b := by positivity
  have hpow' : 2 * (D.carrier.card : ℝ) ≤ (a / b) ^ p * S.card := by
    have hrat : 0 < (1 + 2 * ε) / (1 + ε) := by positivity
    have hlo : ε / 4 ≤ Real.log ((1 + 2 * ε) / (1 + ε)) := by
      have hh := Real.log_le_sub_one_of_pos (inv_pos.mpr hrat); rw [Real.log_inv, inv_div] at hh
      have hdiv : (1 + ε) / (1 + 2 * ε) ≤ 1 - ε / 4 := (div_le_iff₀ (by positivity)).mpr (by nlinarith only [mul_nonneg hε.le (sub_nonneg.mpr hε₁)])
      linarith only [hh, hdiv]
    have hh : LD ≤ (p : ℝ) * Real.log ((1 + 2 * ε) / (1 + ε)) := by
      dsimp [p]; push_cast
      nlinarith only [hhd, hH0_pos, mul_nonneg (Nat.cast_nonneg (α := ℝ) q0) hε.le, mul_le_mul_of_nonneg_left hlo (Nat.cast_nonneg (α := ℝ) q0)]
    have H' := Real.exp_le_exp.mpr hh
    rw [show Real.exp LD = 2 * D.carrier.card / S.card from Real.exp_log (div_pos (mul_pos (by norm_num) (Nat.cast_pos.mpr D.carrier_nonempty.card_pos)) hSc),
      Real.exp_nat_mul, Real.exp_log hrat] at H'
    simpa only [a, b, mul_div_mul_right _ _ hm.ne'] using (div_le_iff₀ hSc).mp H'
  have hcount : Q.card * (T.card : ℝ) * (S.card * a) ≤ Q.card * T.card * ∑ x ∈ S, differenceMass Q T x := by
    have H := mul_le_mul_of_nonneg_left hrect (mul_nonneg (Nat.cast_nonneg S.card) (Nat.cast_nonneg T.card))
    rw [sumEdgeDensity_count] at H
    exact ((show Q.card * (T.card : ℝ) * (S.card * a) = S.card * T.card * ((1 + 2 * ε) * (Q.card / B.carrier.card)) by dsimp [a, m]; ring).trans_le H).trans_eq
      (rectangle_difference_pairing Q S T hq ht).symm
  have hmean : a ≤ (∑ x ∈ S, differenceMass Q T x) / S.card :=
    (le_div_iff₀ hSc).mpr (by linarith only [le_of_mul_le_mul_left hcount (mul_pos (Nat.cast_pos.mpr hq.card_pos) (Nat.cast_pos.mpr ht.card_pos))])
  have hJ := Real.pow_arith_mean_le_arith_mean_pow_of_even S (fun _ => (S.card : ℝ)⁻¹) (differenceMass Q T)
    (fun _ _ => by positivity) (by simp [hSc.ne']) hev
  simp only [← div_eq_inv_mul, ← sum_div] at hJ
  have hd_S : a ^ p * S.card ≤ ∑ x ∈ S, differenceMass Q T x ^ p := (le_div_iff₀ hSc).mp ((pow_le_pow_left₀ (by positivity) hmean p).trans hJ)
  have hhD : 2 * D.carrier.card * b ^ p ≤ ∑ x ∈ D.carrier, differenceMass Q T x ^ p := by
    rw [div_pow, div_mul_eq_mul_div, le_div_iff₀ (pow_pos hb p)] at hpow'
    exact (hpow'.trans hd_S).trans (sum_le_sum_of_subset_of_nonneg hS fun _ _ _ => hev.pow_nonneg _)
  let w := massConv (uniformMass (-V.carrier)) (uniformMass U.carrier)
  have pw := massConv_probability _ _ (uniformMass_nonneg (-V.carrier)) (uniformMass_nonneg U.carrier)
    (sum_uniformMass (by simpa using V.carrier_nonempty : (-V.carrier).Nonempty)) (sum_uniformMass U.carrier_nonempty)
  have supp (x : ZMod P) (hx : w x ≠ 0) : x ∈ (D.dilate (2 * δ)).carrier := by
    obtain ⟨y, _, hy⟩ := exists_ne_zero_of_sum_ne_zero (s := univ) (f := fun y => uniformMass (-V.carrier) (x - y) * uniformMass U.carrier y) hx
    have hu' : y ∈ U.carrier := by by_contra h; simp [uniformMass, h] at hy
    have hv' : -(x - y) ∈ V.carrier := by simpa using (by by_contra h; simp [uniformMass, h] at hy : x - y ∈ -V.carrier)
    simpa only [sub_add_cancel, two_mul] using BohrSet.add_mem_dilate (BohrSet.neg_mem_iff.mp (hv hv')) (hu hu')
  obtain ⟨t, ht'⟩ := local_window_translate D hD (2 * δ) 1 (by simpa using hδ) w _ pw.1 pw.2 (by simpa using supp) (fun _ => hev.pow_nonneg _)
  have hhi := le_of_mul_le_mul_left (hhD.trans ht') (mul_pos (by norm_num) (Nat.cast_pos.mpr D.carrier_nonempty.card_pos))
  have E := difference_distribution U.carrier V.carrier (fun z => differenceMass Q T (z + t) ^ p)
  have heq : (∑ x, w x * differenceMass Q T (t + x) ^ p) = (∑ z ∈ U.carrier ×ˢ V.carrier, differenceMass Q T (z.1 - z.2 + t) ^ p) / (U.carrier.card * V.carrier.card) := by
    simpa only [w, add_comm t, mul_comm (massConv _ _ _)] using E
  rw [heq, le_div_iff₀ (mul_pos (Nat.cast_pos.mpr U.carrier_nonempty.card_pos) (Nat.cast_pos.mpr V.carrier_nonempty.card_pos))] at hhi
  exact ⟨p, hp, hle, density_increment_of_shifted_difference_moment U V hU hV hτ hvu Q T hq ht
    hε hε₁ hm (bounded _ hQ) (bounded _ hT) t p hord (by linarith only [hhi]) ρ hρ hw⟩
section
variable {G:Type*} [AddCommGroup G] [Fintype G] [DecidableEq G]
theorem state_of_translate (R:BohrSet G) (hR:R.Regular) (hf:R.frequencies.Nonempty)
   (ρ:ℝ≥0) (hρ:0<ρ) (hρ₁:ρ≤1) (hw:∀ γ∈R.frequencies,R.width γ=ρ)
   (A:Finset G) (x:G) (hp:0<translatedDensity A R.carrier x) :
   ∃ t:LocalConfigurationSet G,t.ambient=R∧t.radius=ρ∧t.density=translatedDensity A R.carrier x ∧
     ∀ z∈t.points,z+x∈A:=by
 classical
 rw [translatedDensity_eq_card] at hp ⊢
 let S:=R.carrier.filter (fun y => x+y∈A)
 have hn:S.Nonempty:=by
   apply card_pos.mp
   have h:=(div_pos_iff_of_pos_right (Nat.cast_pos.mpr R.carrier_nonempty.card_pos)).mp hp
   exact Nat.cast_pos.mp h
 let t:LocalConfigurationSet G:=⟨R,ρ,hρ,hρ₁,hw,hR,hf,S,filter_subset _ _,hn⟩
 exact ⟨t,rfl,rfl,rfl,fun z hz => by simpa only [add_comm z x] using (mem_filter.mp hz).2⟩
theorem lift_graph_gain (s : LocalConfigurationSet G) (e : G ≃+ G) (R : BohrSet G) (hR : R.Regular)
    (ρ : ℝ≥0) (hρ : 0 < ρ) (hw : ∀ γ ∈ R.frequencies, R.width γ = ρ)
    (Δ : Finset (AddCharacter G)) (hF : R.frequencies = (pairedBohr s e).frequencies ∪ Δ)
    (A : Finset G) (ha : A.Nonempty) (x b : G) {v : ℝ} (hv : (Fintype.card G : ℝ)⁻¹ < v)
    (h : v ≤ massConv (uniformMass A) (uniformMass R.carrier) x)
    (hA : (∀ y ∈ A, y + b ∈ s.points) ∨ (∀ y ∈ A, e.symm y + b ∈ s.points)) :
    ∃ t : LocalConfigurationSet G, (∃ a, ∀ z ∈ t.points, z + a ∈ s.points) ∧
      A.card * v ≤ t.density ∧ t.radius = ρ ∧
      ∃ D : Finset (AddCharacter G), D.card = Δ.card ∧
        ∀ f ∈ t.ambient.frequencies, f ∈ D ∨ ∃ z ∈ s.ambient.frequencies,
          ∃ j : ℤ, -1 ≤ j ∧ j ≤ 1 ∧ f = ((frequencyPerm e) ^ j) z := by
  classical
  have fne : R.frequencies.Nonempty := by obtain ⟨χ, hχ⟩ := s.frequency_nonempty; rw [hF]; exact ⟨χ, mem_union_left _ (mem_union_left _ hχ)⟩
  have hρ₁ : ρ ≤ 1 := by
    by_contra! hh
    have hu : R.carrier = univ := eq_univ_of_forall fun z => (BohrSet.mem_carrier _ _).mpr fun χ hχ => by
      rw [hw χ hχ, BohrSet.norm_eq_abs_phase]
      have hr : (1 : ℝ) < ρ := by exact_mod_cast hh
      linarith [BohrSet.abs_phase_le_half (χ z)]
    have hm := massConv_comm (uniformMass A) (uniformMass R.carrier) x
    simp only [hu, massConv, uniformMass, mem_univ, if_true, card_univ, ← mul_sum] at hm
    have hs := sum_uniformMass ha; simp only [uniformMass] at hs; rw [hs, mul_one] at hm
    exact (not_lt_of_ge (h.trans_eq (by simpa only [hu, massConv, uniformMass, mem_univ, if_true, card_univ] using hm))) hv
  have hconv : A.card * massConv (uniformMass A) (uniformMass R.carrier) x = translatedDensity A R.carrier x := by
    simp only [massConv, translatedDensity, mul_sum]
    refine Fintype.sum_equiv (Equiv.neg G) _ _ fun y => ?_
    change A.card * (uniformMass A (x - y) * uniformMass R.carrier y) = uniformMass R.carrier (-y) * if x + -y ∈ A then 1 else 0
    rw [show uniformMass R.carrier (-y) = uniformMass R.carrier y by simp only [uniformMass, BohrSet.neg_mem_iff], ← sub_eq_add_neg]
    by_cases h' : x - y ∈ A
    · simp only [uniformMass, if_pos h', mul_one]; field_simp [Nat.cast_ne_zero.mpr ha.card_ne_zero]
    · simp [uniformMass, h']
  have hg : A.card * v ≤ translatedDensity A R.carrier x := (mul_le_mul_of_nonneg_left h (Nat.cast_nonneg _)).trans_eq hconv
  have hv' : 0 < v := (inv_nonneg.mpr (Nat.cast_nonneg _)).trans_lt hv
  obtain ⟨t, ht, htρ, htd, hz⟩ := state_of_translate R hR fne ρ hρ hρ₁ hw A x ((mul_pos (Nat.cast_pos.mpr ha.card_pos) hv').trans_le hg)
  have hd : A.card * v ≤ t.density := htd ▸ hg
  have horbit := pairedBohr_orbit s e R Δ hF
  rcases hA with hl | hr
  · exact ⟨t, ⟨x + b, fun z h => by simpa only [add_assoc] using hl _ (hz z h)⟩, hd, htρ, Δ, rfl, ht ▸ horbit.1⟩
  · obtain ⟨D, hD, hd'⟩ := horbit.2
    refine ⟨t.map e.symm, ⟨e.symm x + b, fun z h => ?_⟩, by simpa using hd, htρ, D, hD, by change ∀ f ∈ (t.ambient.map e.symm).frequencies, _; rw [ht]; exact hd'⟩
    obtain ⟨y, hy, rfl⟩ := mem_map.mp h
    simpa only [Equiv.toEmbedding_apply, AddEquiv.toEquiv_eq_coe, AddEquiv.coe_toEquiv, map_add, add_assoc] using hr _ (hz y hy)
end
/-- The smallest graph window suffices for the product bound. The
coefficient of minus log radius stays exactly 2 k d. -/
theorem favorable_count_cost {k d m:ℕ} (hk:2≤k) (hd:1≤d) (hm:m≤k^2)
   {α lam ρ L C:ℝ} (ha:0<α) (hlam:0<lam) (hρ:0<ρ)
   (hL:1≤L) (hC:1≤C) (hlog:Real.log α⁻¹≤L)
   (hlamcost:Real.log (2/lam)≤C*Real.log k*(1+Real.log d+L)) :
   Real.exp (-(32*C*((k:ℝ)^2*Real.log k)*d*(1+Real.log d+L) +
         2*k*d*(-Real.log ρ))) ≤
     (α/2*(((lam/2)^k*ρ/6)^(2*d)))^k*(1/2*(α/2)^m):=by
 let D:=1+Real.log d+L
 have hdR:(1:ℝ)≤d:=by exact_mod_cast hd
 have hkR:(2:ℝ)≤k:=by exact_mod_cast hk
 have hkpos:(0:ℝ)<k:=by positivity
 have hmR:(m:ℝ)≤(k:ℝ)^2:=by exact_mod_cast hm
 have hdk:0≤Real.log d:=Real.log_nonneg hdR
 have hlg:1/2≤Real.log k:=by
   linarith [Real.log_le_log (by norm_num:(0:ℝ)<2) hkR,Real.log_two_gt_d9]
 have hD:1≤D:=by dsimp [D]; linarith
 let b:=C*Real.log k*D
 have bpos:0≤b:=by dsimp [b]; positivity
 have hDb:D≤2*b:=by
   dsimp [b]
   nlinarith [mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hC (le_trans (by norm_num) hlg)) (by linarith:0≤D),
     mul_le_mul_of_nonneg_right hlg (by linarith:0≤D)]
 have ba:Real.log 2 - Real.log α≤2*b:=by
   rw [Real.log_inv] at hlog
   have h:=Real.log_two_lt_d9
   dsimp [D] at hDb
   linarith
 have b₆:Real.log 6≤12*b:=by
   linarith [Real.log_le_sub_one_of_pos (by norm_num:(0:ℝ)<6)]
 have b₂:Real.log 2≤2*b:=by linarith [Real.log_two_lt_d9]
 have hLb:Real.log 2-Real.log lam≤b:=by
   simpa only [Real.log_div (by norm_num:(2:ℝ)≠0) hlam.ne'] using hlamcost
 have pos:0<(α/2*(((lam/2)^k*ρ/6)^(2*d)))^k*(1/2*(α/2)^m):=by positivity
 rw [← Real.log_le_log_iff (Real.exp_pos _) pos,Real.log_exp]
 simp (disch:=positivity) only [Real.log_mul,Real.log_pow,Real.log_div,Real.log_one]
 push_cast
 have k1:1≤(k:ℝ):=by linarith
 have k2:(k:ℝ)≤(k:ℝ)^2:=by nlinarith
 have hkb:=mul_le_mul_of_nonneg_left ba hkpos.le
 have hmb:=mul_le_mul_of_nonneg_left ba (Nat.cast_nonneg m (α:=ℝ))
 have hx:=mul_le_mul_of_nonneg_left hLb (show 0≤(k:ℝ)*(2*d)*k by positivity)
 have hy:=mul_le_mul_of_nonneg_left b₆ (show 0≤(k:ℝ)*(2*d) by positivity)
 have db:b≤d*b:=le_mul_of_one_le_left bpos hdR
 have bound:(k:ℝ)^2*b≤(k:ℝ)^2*(d*b):=by gcongr
 have bk:=mul_le_mul_of_nonneg_right k2 bpos
 have bm:=mul_le_mul_of_nonneg_right hmR bpos
 have bd:=mul_le_mul_of_nonneg_right k2 (mul_nonneg (Nat.cast_nonneg d) bpos)
 have b1:=mul_le_mul_of_nonneg_right k1 bpos
 change -(32*C*((k:ℝ)^2*Real.log k)*d*D+_)≤_
 have hid:32*C*((k:ℝ)^2*Real.log k)*d*D=32*(k:ℝ)^2*d*b:=by dsimp [b]; ring
 rw [hid]
 nlinarith only [hkb,hmb,hx,hy,b₂,bk,bm,bd,b1,bound,mul_nonneg (sq_nonneg (k:ℝ)) (mul_nonneg (Nat.cast_nonneg d) bpos)]
section
variable {G:Type*} [AddCommGroup G] [Fintype G] [DecidableEq G]
theorem immediate_window_gain (s:LocalConfigurationSet G) (e:G ≃+ G) (r:ℝ≥0)
   (hr:0<r) (hr₁:r≤1) {η:ℝ} (hη:0≤η) (x:G)
   (hreg:((pairedBohr s e).dilate r).Regular)
   (h : let R:=(pairedBohr s e).dilate r
        s.density+η≤translatedDensity s.points R.carrier x ∨
        s.density+η≤translatedDensity s.points (R.map e.symm).carrier x) :
   ∃ t:LocalConfigurationSet G,(∀ z∈t.points,z+x ∈ s.points) ∧
     s.density+η≤t.density∧t.radius=r*s.radius ∧
     ∀ f∈t.ambient.frequencies,∃ z ∈ s.ambient.frequencies,
       ∃ j:ℤ,-1≤j∧j≤1∧f=((frequencyPerm e)^j) z:=by
 classical
 let R:=(pairedBohr s e).dilate r
 have hF:R.frequencies=(pairedBohr s e).frequencies ∪ ∅:=by simp [R]
 have hf:R.frequencies.Nonempty:=by
   obtain ⟨z,hz⟩:=s.frequency_nonempty
   exact ⟨z,mem_union_left _ hz⟩
 have hp:=mul_pos hr s.radius_pos
 have hu:=mul_le_one₀ hr₁ (zero_le:0 ≤ s.radius) s.radius_le_one
 have hd:=add_pos_of_pos_of_nonneg s.density_pos hη
 have H:=pairedBohr_orbit s e R ∅ hF
 rcases h with hl|hl
 · obtain ⟨t,ht,hw,hd',hz⟩:=state_of_translate R hreg hf _ hp hu (fun _ _ => rfl) s.points x (hd.trans_le hl)
   refine ⟨t,hz,hl.trans_eq hd'.symm,hw,?_⟩
   simpa [ht] using H.1
 · have hfm:(R.map e.symm).frequencies.Nonempty:=by
     obtain ⟨z,hz⟩:=hf
     exact ⟨_,(BohrSet.mem_map_frequencies _ _ _).mpr ⟨z,hz,rfl⟩⟩
   have flat (γ) (_:γ∈(R.map e.symm).frequencies):(R.map e.symm).width γ=r*s.radius:=rfl
   obtain ⟨t,ht,hw,hd',hz⟩:=state_of_translate (R.map e.symm) (R.regular_map _ hreg) hfm _ hp hu flat s.points x (hd.trans_le hl)
   obtain ⟨D,hD,hD'⟩:=H.2
   have hem:D=∅:=card_eq_zero.mp hD
   refine ⟨t,hz,hl.trans_eq hd'.symm,hw,?_⟩
   simpa [ht,hem] using hD'
end
theorem sum_graph_costs {k n:ℕ} (hk:2≤k) (hm:1≤n) (hn:n≤k^2)
   {a α L:ℝ} (hα:0<α) (ha:α/2≤a) (ha₁:a≤1)
   (hL:1≤L) (hlog:Real.log α⁻¹≤L) :
   let m:ℝ:=n
   let p:ℕ:=2*⌈m*(1+Real.log (α/2)⁻¹)⌉₊
   let θ:ℝ:=(1/2)/(128*m)
   let δ:=θ^2/64
   let M:ℝ:=max (2*p*m) (6*p/θ^2)
   1/(2^24*(k:ℝ)^4)≤δ/4∧δ/4≤1 ∧
   4/δ+M*Real.log a⁻¹≤2^26*(k:ℝ)^6*L^2 ∧
   Real.log 4+M*Real.log δ⁻¹≤2^30*(k:ℝ)^7*L^2 ∧
   Real.log 4+M*Real.log (δ*a)⁻¹≤2^30*(k:ℝ)^7*L^2:=by
 intro m p θ δ M
 have hk':(1:ℝ)≤k:=by exact_mod_cast (show 1≤k by omega)
 have hm':1 ≤ m:=by dsimp [m]; exact_mod_cast hm
 have hn':m≤(k:ℝ)^2:=by dsimp [m]; exact_mod_cast hn
 have hmpos:0 < m:=by linarith
 have hkpos:(0:ℝ)<k:=by linarith
 have ha':0<a:=lt_of_lt_of_le (by positivity:(0:ℝ)<α/2) ha
 have hα₁:α/2≤1:=ha.trans ha₁
 have hL₀:=Real.log_nonneg ((one_le_inv₀ (by positivity:(0:ℝ)<α/2)).2 hα₁)
 have hlog':Real.log (α/2)⁻¹≤2*L:=by
   rw [Real.log_inv,Real.log_div hα.ne' (by norm_num)]
   rw [Real.log_inv] at hlog
   linarith [Real.log_two_lt_d9]
 have hla:Real.log a⁻¹≤2*L :=
   (Real.log_le_log (by positivity) (inv_anti₀ (by positivity) ha)).trans hlog'
 have hla₀:=Real.log_nonneg ((one_le_inv₀ ha').2 ha₁)
 have θpos:0<θ:=by dsimp [θ]; positivity
 have δpos:0<δ:=by dsimp [δ]; positivity
 have hδ:δ⁻¹=2^22*m^2:=by dsimp [δ,θ]; field_simp; ring
 have hθ:(θ^2)⁻¹=2^16*m^2:=by dsimp [θ]; field_simp; ring
 have hm2:m^2≤(k:ℝ)^4:=by
   calc _≤((k:ℝ)^2)^2:=by gcongr
        _=_:=by ring
 have hgain:1/(2^24*(k:ℝ)^4)≤δ/4:=by
   rw [le_div_iff₀ (by norm_num),div_mul_eq_mul_div,div_le_iff₀ (by positivity),
     ← div_le_iff₀' δpos,div_eq_mul_inv,hδ]
   nlinarith only [hm2]
 have δ₁:δ≤1:=by
   apply (one_le_inv₀ δpos).mp
   rw [hδ]; nlinarith [one_le_pow₀ (n:=2) hm']
 have b:1≤(k:ℝ)^2*L:=one_le_mul_of_one_le_of_one_le (one_le_pow₀ hk') hL
 have hbase:1+Real.log (α/2)⁻¹≤3*L:=by linarith
 have hp:(p:ℝ)≤8*(k:ℝ)^2*L:=by
   have h:=Nat.ceil_lt_add_one (show 0 ≤ m*(1+Real.log (α/2)⁻¹) by positivity)
   have h':=mul_le_mul hn' hbase (by linarith) (sq_nonneg (k:ℝ))
   dsimp [p]; push_cast; linarith
 have hM:M≤2^22*(k:ℝ)^6*L:=by
   apply max_le
   · calc 2*p*m≤2*(8*(k:ℝ)^2*L)*((k:ℝ)^2):=by gcongr
          _=16*(k:ℝ)^4*L:=by ring
          _≤_:=by gcongr <;> norm_num
   · rw [div_eq_mul_inv,hθ]
     calc 6*p*(2^16*m^2)≤6*(8*(k:ℝ)^2*L)*(2^16*(k:ℝ)^4):=by gcongr
          _=3145728*(k:ℝ)^6*L:=by ring
          _≤_:=by gcongr; norm_num
 have hδlog:Real.log δ⁻¹≤26*k*L:=by
   rw [hδ,Real.log_mul (by norm_num) (pow_pos hmpos _).ne',Real.log_pow,Real.log_pow]
   have h:=Real.log_le_log hmpos hn'
   rw [Real.log_pow] at h
   have h':=Real.log_le_sub_one_of_pos hkpos
   have hh:=le_mul_of_one_le_right hkpos.le hL
   norm_num at h ⊢
   linarith only [hk',h,h',hh,Real.log_two_lt_d9]
 have hδ₀:=Real.log_nonneg ((one_le_inv₀ δpos).2 δ₁)
 have hM₀:0≤M:=le_trans (by positivity) (le_max_left _ _)
 have hprod:Real.log (δ*a)⁻¹≤28*k*L:=by
   rw [mul_inv,Real.log_mul (inv_pos.mpr δpos).ne' (inv_pos.mpr ha').ne']
   linarith [le_mul_of_one_le_left (by linarith:0≤L) hk']
 have h₄:Real.log 4≤4:=by linarith [Real.log_le_sub_one_of_pos (by norm_num:(0:ℝ)<4)]
 have t₆:(k:ℝ)^4≤(k:ℝ)^6*L^2 :=
   (pow_le_pow_right₀ hk' (by decide:4≤6)).trans (le_mul_of_one_le_right (by positivity) (one_le_pow₀ hL))
 have t₇:1≤(k:ℝ)^7*L^2:=one_le_mul_of_one_le_of_one_le (one_le_pow₀ hk') (one_le_pow₀ hL)
 refine ⟨hgain,by linarith,?_,?_,?_⟩
 · rw [div_eq_mul_inv,hδ]
   nlinarith only [hm2,t₆,mul_le_mul hM hla hla₀ (by positivity)]
 · nlinarith only [h₄,t₇,mul_le_mul hM hδlog hδ₀ (by positivity)]
 · have hpos:=mul_le_one₀ δ₁ ha'.le ha₁
   have hnonneg:=Real.log_nonneg ((one_le_inv₀ (mul_pos δpos ha')).2 hpos)
   nlinarith only [h₄,t₇,mul_le_mul hM hprod hnonneg (by positivity)]
namespace BohrSet
variable {G:Type*} [Fintype G] [AddCommGroup G]
/-- Two auxiliary regular windows for either local mixing estimate. -/
theorem mixing_windows (D:BohrSet G) :
   let d:ℝ≥0:=(max D.rank 1:ℕ)
   let δ:=1/(400*d)
   ∃ (U V:BohrSet G),U.Regular∧V.Regular ∧
     U.frequencies=D.frequencies∧V.frequencies=D.frequencies ∧
     4*δ≤1/(100*d)∧U.carrier⊆(D.dilate δ).carrier∧V.carrier⊆(D.dilate δ).carrier ∧
     δ≤1/(100*(max U.rank 1:ℕ):ℝ≥0)∧V.carrier⊆(U.dilate δ).carrier ∧
     ∀ f,(δ/2)^2*D.width f≤V.width f:=by
 intro d δ
 have hd:1≤d:=by dsimp [d]; exact_mod_cast le_max_right D.rank 1
 have hd₀:0<d:=zero_lt_one.trans_le hd
 have hδ:δ≤1:=(div_le_one (by positivity)).mpr (by linarith)
 obtain ⟨a,ha,ha₁,hu⟩:=(D.dilate δ).exists_regular_dilate
 let U:=(D.dilate δ).dilate a
 obtain ⟨b,hb,hb₁,hv⟩:=(U.dilate δ).exists_regular_dilate
 let V:=(U.dilate δ).dilate b
 have huD:U.carrier⊆(D.dilate δ).carrier:=by
   change ((D.dilate δ).dilate a).carrier⊆_
   simpa only [dilate_one] using (carrier_mono (B:=D.dilate δ) ha₁)
 have hvU:V.carrier⊆(U.dilate δ).carrier:=by
   simpa only [V,dilate_one] using (carrier_mono (B:=U.dilate δ) hb₁)
 have hvD:=hvU.trans ((show (U.dilate δ).carrier⊆U.carrier by
   simpa only [dilate_one] using (carrier_mono (B:=U) hδ)).trans huD)
 have heq:4*δ=1/(100*d):=by dsimp [δ]; field_simp; ring
 refine ⟨U,V,hu,hv,rfl,rfl,heq.le,huD,hvD,?_,hvU,?_⟩
 · change δ≤1/(100*d)
   rw [← heq]; exact le_mul_of_one_le_left zero_le (by norm_num)
 · intro f
   change (δ/2)^2*D.width f≤b*(δ*(a*(δ*D.width f)))
   calc _=(1/2)*(δ*((1/2)*(δ*D.width f))):=by ring
        _≤_:=by gcongr
end BohrSet
section
variable {G:Type*} [AddCommGroup G] [Fintype G] [DecidableEq G]
theorem sum_graph_cases {k:ℕ} (hk:2≤k) (T:Finset G) (V Q B:Fin k→Finset G)
   (hV:∀ i,V i⊆T) (hv:∀ i,(V i).Nonempty) (hq:∀ i,(Q i).Nonempty)
   (hQ:∀ i,∀ z∈Q i,∃ y∈T,z=y+y)
   {α L:ℝ} (hα:0<α) (hα₁:α≤1) (hL:1≤L) (hlog:Real.log α⁻¹≤L)
   (hnear:∀ i,|((Q i).card:ℝ)/(B i).card-α| ≤ (1/(2^24*(k:ℝ)^4))*α/16) :
   let g:ℝ:=1/(2^24*(k:ℝ)^4)
   let ε:=g/16
   let E:=(univ:Finset (Fin k × Fin k)).filter (fun e => e.1<e.2)
   ((∏ i,((V i).card:ℝ))*(1/2*(α/2)^E.card)≤(configurationTuples k T).card) ∨
     ∃ (i j:Fin k),i<j ∧
       ((∃ S⊆V i,Real.exp (-(2^30*(k:ℝ)^7*L^2))*(V i).card≤S.card ∧
         S.card*(ε/((B j).card:ℝ)) ≤ |∑ x∈S,
           (differenceMass (Q j) (V j) x-((B j).card:ℝ)⁻¹)|) ∨
        (∃ S⊆V i,∃ U⊆V j,
         Real.exp (-(2^26*(k:ℝ)^6*L^2))*(V i).card≤S.card ∧
         Real.exp (-(2^26*(k:ℝ)^6*L^2))*(V j).card≤U.card ∧
         (1+2*ε)*((Q j).card/(B j).card:ℝ) ≤ sumEdgeDensity (Q j) S U)):=by
 classical
 intro g ε E
 let a (i j:Fin k):=sumEdgeDensity (Q j) (V i) (V j)
 let q (j:Fin k):ℝ:=(Q j).card/(B j).card
 have hk':(1:ℝ)≤k:=by exact_mod_cast (show 1≤k by omega)
 have hg:0<g:=by dsimp [g]; positivity
 have hg₁:g≤1:=(div_le_one (by dsimp [g] at hg; positivity)).mpr
   (one_le_mul_of_one_le_of_one_le (by norm_num) (one_le_pow₀ hk'))
 have hq₀ (j):0≤q j:=by dsimp [q]; positivity
 have hR:0≤2^30*(k:ℝ)^7*L^2:=by positivity
 have thresholds (i j):=sum_edge_thresholds (a:=a i j) hα.le hg.le hg₁ (hnear j)
 by_cases allEdges:∀ i j,i<j → |a i j-α| ≤ g*α/4
 · have ha (i j) (hij:i<j):α/2≤a i j:=by
     have hh:=(abs_le.mp (allEdges i j hij)).1
     nlinarith [mul_le_mul_of_nonneg_right hg₁ hα.le]
   have ha₁ (i j):a i j≤1:=by
     apply expect_le (hv i)
     intro x _
     exact expect_le (hv j) (fun y _ => by split <;> norm_num)
   obtain H|⟨e,he,H⟩:=local_sum_graph hk T V Q hv hV hQ (by positivity:0<α/2)
     (by linarith) ha
   · left
     have hb:(α/2)^E.card ≤ ∏ e∈E,a e.1 e.2:=by
       simpa only [prod_const] using (prod_le_prod (s:=E) (fun _ _ => (by positivity:0≤α/2))
         (fun e he => ha e.1 e.2 (mem_filter.mp he).2))
     exact (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hb (by norm_num:(0:ℝ)≤1/2)) (by positivity)).trans H
   · let m:ℝ:=E.card
     let p:ℕ:=2*⌈m*(1+Real.log (α/2)⁻¹)⌉₊
     let θ:ℝ:=(1/2)/(128*m)
     let δ:=θ^2/64
     let M:ℝ:=max (2*p*m) (6*p/θ^2)
     have ij:=(mem_filter.mp he).2
     have hm:E.card≤k^2:=by
       calc E.card≤(univ:Finset (Fin k × Fin k)).card:=card_filter_le _ _
            _=_:=by simp [pow_two]
     obtain ⟨gd,_,bRect,bLo,bHi⟩:=sum_graph_costs hk (card_pos.mpr ⟨e,he⟩) hm hα (ha _ _ ij) (ha₁ _ _) hL hlog
     have step:=(thresholds e.1 e.2).2 (allEdges _ _ ij)
     have mono (C c:ℝ) (W S:Finset G) (hc:c≤C) (hh:Real.exp (-c)*W.card≤S.card) :
         Real.exp (-C)*W.card≤S.card:=(mul_le_mul_of_nonneg_right (Real.exp_le_exp.mpr (neg_le_neg hc)) (Nat.cast_nonneg _)).trans hh
     have ha₀:0≤a e.1 e.2:=(by positivity:0≤α/2).trans (ha _ _ ij)
     refine Or.inr ⟨e.1,e.2,ij,?_⟩
     rcases H with ⟨S,hS,U,hU,cs,cu,h⟩|⟨S,hS,cs,h⟩|⟨S,hS,cs,h⟩
     · refine Or.inr ⟨S,hS,U,hU,mono _ _ _ _ bRect cs,mono _ _ _ _ bRect cu,?_⟩
       calc (1+2*ε)*q e.2≤(1+g/4)*q e.2:=by dsimp [ε]; gcongr; linarith
            _≤(1+g)*a e.1 e.2:=step.1
            _≤(1+δ/4)*a e.1 e.2:=by gcongr
            _≤_:=h
     · refine Or.inl ⟨S,hS,mono _ _ _ _ bLo cs,sumEdgeDensity_gap _ _ _ _ (hq _) (hv _) ?_⟩
       have hh:sumEdgeDensity (Q e.2) S (V e.2)≤(1-g/4)*q e.2 :=
         h.trans ((mul_le_mul_of_nonneg_right (sub_le_sub_left gd 1) ha₀).trans step.2)
       dsimp [ε]; change g/16*q e.2≤_
       nlinarith only [hh,neg_le_abs (sumEdgeDensity (Q e.2) S (V e.2)-q e.2),mul_nonneg hg.le (hq₀ e.2)]
     · refine Or.inl ⟨S,hS,mono _ _ _ _ bHi cs,sumEdgeDensity_gap _ _ _ _ (hq _) (hv _) ?_⟩
       have hh:(1+g/4)*q e.2 ≤ sumEdgeDensity (Q e.2) S (V e.2) :=
         step.1.trans ((mul_le_mul_of_nonneg_right (add_le_add_right gd 1) ha₀).trans h)
       dsimp [ε]; change g/16*q e.2≤_
       nlinarith only [hh,le_abs_self (sumEdgeDensity (Q e.2) S (V e.2)-q e.2),mul_nonneg hg.le (hq₀ e.2)]
 · push Not at allEdges
   obtain ⟨i,j,hij,h⟩:=allEdges
   refine Or.inr ⟨i,j,hij,Or.inl ⟨V i,Subset.rfl,?_,sumEdgeDensity_gap _ _ _ _ (hq j) (hv j) ((thresholds i j).1 h.le)⟩⟩
   exact mul_le_of_le_one_left (Nat.cast_nonneg _) (Real.exp_le_one_iff.mpr (neg_nonpos.mpr hR))
end
/-- Numerical choices for the common translate and all successive windows. -/
theorem graph_scale_parameters {k d:ℕ} (hk:2≤k) (hd:1≤d)
   {α L:ℝ} (hα:0<α) (hα₁:α≤1) (hL:1≤L) (hl:Real.log α⁻¹≤L) :
   let g:=1/(2^24*(k:ℝ)^4)
   let η:=α/(2^40*(k:ℝ)^5)
   let lam:=(α/(2^50*(k:ℝ)^5*d)).toNNReal
   0<g∧g≤1∧0<η∧4*k*η≤g*α/4096 ∧
   0<lam∧lam≤1∧lam≤1/(100*((2*d:ℕ):ℝ≥0)) ∧
   200*(d:ℝ)*lam≤η∧200*(2*d:ℝ)*lam≤(g/16)*(α/2)/100 ∧
   Real.log (2/(lam:ℝ))≤128*Real.log k*(1+Real.log d+L):=by
 intro g η lam
 have hk':(2:ℝ)≤k:=by exact_mod_cast hk
 have hd':(1:ℝ)≤d:=by exact_mod_cast hd
 have hk₁:(1:ℝ)≤k:=by linarith
 have kd:(0:ℝ)<d:=by linarith
 have kp:(0:ℝ)<k:=by linarith
 have k5:=one_le_pow₀ (n:=5) hk₁
 have k4:=one_le_pow₀ (n:=4) hk₁
 have he:(lam:ℝ)=α/(2^50*(k:ℝ)^5*d):=Real.coe_toNNReal _ (by positivity)
 have hp:0<lam:=Real.toNNReal_pos.mpr (by positivity)
 have small:(lam:ℝ)*(200*d)≤1:=by
   rw [he,div_mul_eq_mul_div,div_le_one (by positivity)]
   nlinarith [mul_le_mul_of_nonneg_right hα₁ kd.le,mul_le_mul_of_nonneg_right k5 kd.le]
 refine ⟨by dsimp [g]; positivity,(div_le_one (by positivity)).mpr (by linarith),by dsimp [η]; positivity,
   ?_,hp,?_,?_,?_,?_,?_⟩
 · dsimp [η,g]; field_simp; nlinarith [mul_nonneg hα.le (pow_nonneg kp.le 5)]
 · change (lam:ℝ)≤1
   exact (le_mul_of_one_le_right (NNReal.coe_nonneg _) (by linarith:(1:ℝ)≤200*d)).trans small
 · change (lam:ℝ)≤((1/(100*((2*d:ℕ):ℝ≥0)):ℝ≥0):ℝ)
   push_cast; rw [le_div_iff₀ (by positivity)]; linarith only [small]
 · rw [he]; dsimp [η]; field_simp; nlinarith [mul_nonneg hα.le kd.le]
 · rw [he]; dsimp [g]; field_simp
   nlinarith [mul_nonneg (by positivity:0≤α*(d:ℝ)*(k:ℝ)^4) (sub_nonneg.mpr hk₁)]
 · rw [he,div_div_eq_mul_div,Real.log_div (by positivity) hα.ne',
     Real.log_mul (by norm_num) (by positivity),Real.log_mul (by positivity) kd.ne',
     Real.log_mul (by norm_num) (pow_pos kp _).ne',Real.log_pow,Real.log_pow]
   rw [Real.log_inv] at hl
   have hlk:1/2≤Real.log k:=by
     linarith [Real.log_le_log (by norm_num:(0:ℝ)<2) hk',Real.log_two_gt_d9]
   have hld:=Real.log_nonneg hd'
   norm_num
   nlinarith only [Real.log_two_lt_d9,hl,hlk,hld,hL,
     mul_le_mul_of_nonneg_right hlk hld,mul_le_mul_of_nonneg_right hlk (by linarith:0≤L)]
section
variable {G:Type*} [AddCommGroup G] [Fintype G] [DecidableEq G]
/-- The graph reduction leaves one pair of nested windows and either a
centered row discrepancy or an asymmetric dense rectangle. -/
theorem local_graph_reduction {k:ℕ} (hk:2≤k) (s:LocalConfigurationSet G)
   (e:G ≃+ G) (he:∀ y,e y=y+y) {L:ℝ} (hL:1≤L) (hl:Real.log s.density⁻¹≤L) :
   let α:=s.density
   let d:=s.ambient.rank
   let g:=1/(2^24*(k:ℝ)^4)
   let η:=α/(2^40*(k:ℝ)^5)
   let lam:=(α/(2^50*(k:ℝ)^5*d)).toNNReal
   let F:=pairedBohr s e
   let ε:=g/16
   Real.exp (-((32*128)*((k:ℝ)^2*Real.log k)*d*(1+Real.log d+L)+2*k*d*(-Real.log s.radius))) ≤
     (configurationTuples k s.points).card/(Fintype.card G:ℝ)^k ∨
   (∃ t:LocalConfigurationSet G,(∃ x,∀ z∈t.points,z+x ∈ s.points)∧α+η≤t.density ∧
     (lam/2)^k*s.radius≤t.radius ∧ ∀ f∈t.ambient.frequencies,∃ z ∈ s.ambient.frequencies,
       ∃ j:ℤ,-1≤j∧j≤1∧f=((frequencyPerm e)^j) z) ∨
   ∃ (i j:ℝ≥0) (x:G) (Q A V:Finset G),
     (lam/2)^k ≤ i ∧ i≤lam*j∧(F.dilate i).Regular∧(F.dilate j).Regular ∧
     Q⊆(F.dilate j).carrier∧A⊆(F.dilate j).carrier∧V⊆(F.dilate i).carrier ∧
     (∀ y∈A,x+y ∈ s.points)∧(∀ z∈Q,x+e.symm z ∈ s.points) ∧
     |(Q.card:ℝ)/(F.dilate j).carrier.card-α| ≤ 4*k*η ∧
     |(A.card:ℝ)/(F.dilate j).carrier.card-α| ≤ 4*k*η ∧
     α/2*(F.dilate i).carrier.card≤V.card ∧
     ((∃ S⊆V,Real.exp (-(2^30*(k:ℝ)^7*L^2))*V.card≤S.card ∧
       S.card*(ε/((F.dilate j).carrier.card:ℝ)) ≤ |∑ z∈S,
         (differenceMass Q A z-((F.dilate j).carrier.card:ℝ)⁻¹)|) ∨
     (∃ S⊆V,∃ T⊆A,Real.exp (-(2^26*(k:ℝ)^6*L^2))*V.card≤S.card ∧
       Real.exp (-(2^26*(k:ℝ)^6*L^2))*A.card≤T.card ∧
       (1+2*ε)*(Q.card/(F.dilate j).carrier.card:ℝ) ≤ sumEdgeDensity Q S T)):=by
 classical
 intro α d g η lam F ε
 have hd:1≤d:=s.frequency_nonempty.card_pos
 have ha:=s.density_pos
 have ha₁:=s.density_le_one
 obtain ⟨hg,hg₁,hη,herr,hlam,hlam₁,hτ,hm,_,hlog⟩:=graph_scale_parameters hk hd ha ha₁ hL hl
 change 0<g at hg
 change g≤1 at hg₁
 change 4*k*η≤g*α/4096 at herr
 change 0<α at ha
 change lam≤1 at hlam₁
 have hτ':lam≤1/(100*(max s.ambient.rank 1:ℕ):ℝ≥0):=by
   rw [max_eq_left hd]; refine hτ.trans ?_; gcongr; exact_mod_cast (show d≤2*d by omega)
 obtain ⟨r,hreg,hpair⟩:=graph_scale_family F k hlam₁
 let D:=fun i => F.dilate (r i)
 obtain H|⟨x,i,H⟩:=local_graph_windows (η:=η) (by omega:0<k) s e he r (fun i => (hreg i).2.1) hτ'
   (by change 200*((max d 1:ℕ):ℝ)*lam≤η; rw [max_eq_left hd]; exact hm)
 · obtain ⟨x,V,Q,H⟩:=H
   let T:Finset G:=(-x) +ᵥ s.points
   have mem (y:G):y∈T↔x+y ∈ s.points:=by
     rw [show y∈T ↔ ∃ z ∈ s.points,-x+z=y from mem_vadd_finset]
     constructor
     · rintro ⟨z,hz,rfl⟩; simpa using hz
     · intro h; exact ⟨_,h,by simp⟩
   have hV (i):V i⊆T:=fun y hy => (mem y).2 ((H i).2.2.1 y hy)
   have hQ (i) (z) (hz:z∈Q i):∃ y∈T,z=y+y:=by
     obtain ⟨y,h,hy⟩:=(H i).2.2.2.1 z hz
     exact ⟨y,(mem y).2 h,hy⟩
   have low (i) (S:Finset G) (h:|(S.card:ℝ)/(D i).carrier.card-α| ≤ 4*k*η) :
       α/2*(D i).carrier.card≤S.card:=by
     have hh:=(abs_le.mp (h.trans herr)).1
     apply (le_div_iff₀ (Nat.cast_pos.mpr (D i).carrier_nonempty.card_pos)).mp
     nlinarith only [hh,mul_le_mul_of_nonneg_right hg₁ ha.le,ha]
   have vl (i):=low i (V i) (H i).2.2.2.2.1
   have ql (i):=low i (Q i) (H i).2.2.2.2.2
   have ne (i) (S:Finset G) (h:α/2*(D i).carrier.card≤S.card):S.Nonempty :=
     card_pos.mp (Nat.cast_pos.mp ((mul_pos (by positivity) (Nat.cast_pos.mpr (D i).carrier_nonempty.card_pos)).trans_le h))
   obtain hc|⟨i,j,hij,alt⟩:=sum_graph_cases hk T V Q (fun i => (D i).carrier) hV
     (fun i => ne i _ (vl i)) (fun i => ne i _ (ql i)) hQ ha ha₁ hL hl (fun i =>
       ((H i).2.2.2.2.2.trans herr).trans (by change g*α/4096≤g*α/16; nlinarith only [mul_nonneg hg.le ha.le]))
   · left
     let w:=(lam/2)^k*s.radius
     have hwp:0<w:=mul_pos (pow_pos (div_pos hlam (by norm_num)) _) s.radius_pos
     have hw₁:w≤1:=mul_le_one₀ (pow_le_one₀ zero_le (by change lam/2≤1; rw [div_le_iff₀ (by norm_num)]; linarith)) zero_le s.radius_le_one
     have cap (i):((w:ℝ)/6)^(2*d)*Fintype.card G≤(D i).carrier.card:=by
       have hi:=(D i).size_lower_bound w hwp hw₁ (fun _ _ => mul_le_mul_of_nonneg_right (hreg i).1 zero_le)
       refine le_trans (mul_le_mul_of_nonneg_right (pow_le_pow_of_le_one (by positivity) ?_ (pairedBohr_rank s e)) (Nat.cast_nonneg _)) hi
       have hh:(w:ℝ)≤1:=by exact_mod_cast hw₁
       linarith
     let E:=(univ:Finset (Fin k × Fin k)).filter (fun e => e.1<e.2)
     have hmE:E.card≤k^2:=(card_filter_le _ _).trans_eq (by simp [pow_two])
     have hc':=local_graph_count_bound T V E (fun _ => α/2) (by positivity:0≤α/2)
       (by positivity:0≤α/2*((w:ℝ)/6)^(2*d)) (fun i => by
         rw [mul_assoc]; exact (mul_le_mul_of_nonneg_left (cap i) (by positivity)).trans (vl i))
       (fun _ _ => le_rfl) (by simpa only [prod_const] using hc)
     have cnt:=configurationTuples_translate_le k (S:=T) (T:=s.points) x
       (fun y hy => by simpa only [add_comm y x] using (mem y).1 hy)
     refine (favorable_count_cost hk hd hmE ha (by exact_mod_cast hlam) (by exact_mod_cast s.radius_pos) hL
       (by norm_num:(1:ℝ)≤128) hl hlog).trans ?_
     exact hc'.trans (div_le_div_of_nonneg_right (Nat.cast_le.mpr cnt) (by positivity))
   · right; right
     refine ⟨r i,r j,x,Q j,V j,V i,(hreg i).1,hpair _ _ hij,(hreg i).2.2,(hreg j).2.2,
       (H j).2.1,(H j).1,(H i).1,(H j).2.2.1,?_,(H j).2.2.2.2.2,(H j).2.2.2.2.1,vl i,alt⟩
     intro z hz
     obtain ⟨y,hy,hz⟩:=(H j).2.2.2.1 z hz
     rw [hz,← he y,e.symm_apply_apply]; exact hy
 · right; left
   have hr:=(hreg i).1
   obtain ⟨t,hz,hd',hw,hf⟩:=immediate_window_gain s e (r i)
     ((pow_pos (div_pos hlam (by norm_num)) k).trans_le hr) ((hreg i).2.1.trans hlam₁)
     hη.le x (hreg i).2.2 H
   exact ⟨t,⟨x,hz⟩,hd',hw ▸ mul_le_mul_of_nonneg_right hr zero_le,hf⟩
end
theorem refinement_width {k d:ℕ} (hk:2≤k) (hd:1≤d) {α ρ ν w L n:ℝ}
   (ha:0<α) (hr:0<ρ) (hv:0<ν) (hL:1≤L) (hl:Real.log α⁻¹≤L)
   (hn:0≤n) (hb:n≤16^150*(k:ℝ)^46*L^11) (hc:-Real.log ν≤2^43*(k:ℝ)^6*L^2)
   (hw:(1/(1600*(d:ℝ)))^2*((α/(2^50*(k:ℝ)^5*d)/2)^k*ρ)*ν/
     (80000000*(2*(d:ℝ))^3*(2*n+1))≤w) :
   -Real.log w ≤ -Real.log ρ+2^60*(k*(1+Real.log d+L)+(k:ℝ)^6*L^2):=by
 have hk':(1:ℝ)≤k:=by exact_mod_cast (show 1≤k by omega)
 have hd':(1:ℝ)≤d:=by exact_mod_cast hd
 have kp:(0:ℝ)<k:=by linarith
 have dp:(0:ℝ)<d:=by linarith
 have hL':0<L:=by linarith
 have B:=Real.log_le_log (by positivity) hw
 have hn':2*n+1≤3*(16^150*(k:ℝ)^46*L^11):=by
   have h:=one_le_mul_of_one_le_of_one_le (one_le_pow₀ (n:=46) hk') (one_le_pow₀ (n:=11) hL)
   have hh:1≤16^150*(k:ℝ)^46*L^11:=by rw [mul_assoc]; exact one_le_mul_of_one_le_of_one_le (one_le_pow₀ (by norm_num)) h
   linarith only [hh,hb]
 have hN:=Real.log_le_log (by positivity) hn'
 simp (disch:=positivity) only [Real.log_div,Real.log_mul,Real.log_pow,Real.log_one] at B hN
 rw [Real.log_inv] at hl
 have K:=Real.log_le_sub_one_of_pos kp
 have K₀:=Real.log_nonneg hk'
 have D:=Real.log_nonneg hd'
 have X:=Real.log_le_sub_one_of_pos hL'
 have k2:(k:ℝ)^2≤(k:ℝ)^6:=pow_le_pow_right₀ hk' (by decide)
 have k1:(k:ℝ)≤(k:ℝ)^2:=by nlinarith
 have l2:L≤L^2:=by nlinarith
 have main:(k:ℝ)^6≤(k:ℝ)^6*L^2:=le_mul_of_one_le_right (by positivity) (one_le_pow₀ hL)
 have main':L^2≤(k:ℝ)^6*L^2:=le_mul_of_one_le_left (by positivity) (one_le_pow₀ hk')
 have c1600:=Real.log_le_sub_one_of_pos (by norm_num:(0:ℝ)<1600)
 have c80:=Real.log_le_sub_one_of_pos (by norm_num:(0:ℝ)<80000000)
 have c3:=Real.log_le_sub_one_of_pos (by norm_num:(0:ℝ)<3)
 push_cast at B hN
 nlinarith only [B,hN,hc,Real.log_le_sub_one_of_pos (by norm_num:(0:ℝ)<16),c1600,c80,c3,Real.log_two_lt_d9,K,X,main,main',k1,k2,l2,hk',hL,D,
   mul_le_mul_of_nonneg_left hl kp.le,mul_le_mul_of_nonneg_left K kp.le,
   mul_le_mul_of_nonneg_left (le_of_lt Real.log_two_lt_d9) kp.le,
   le_mul_of_one_le_left D hk',mul_nonneg kp.le hL'.le]
theorem refinement_rank {k p : ℕ} (hk : 2 ≤ k) {a b ε L : ℝ} (hL : 1 ≤ L)
    (ha : 0 < a) (ha₁ : a ≤ 1) (hb : 0 < b) (hb₁ : b ≤ 1) (he : 0 < ε) (he₁ : ε ≤ 1)
    (hi : ε⁻¹ ≤ 2 ^ 32 * (k : ℝ) ^ 4) (hla : Real.log a⁻¹ ≤ 2 * L)
    (H : (Real.log b⁻¹ ≤ 2 ^ 30 * (k : ℝ) ^ 6 * L ^ 2 ∧ (p : ℝ) ≤ 2 ^ 75 * (k : ℝ) ^ 10 * L ^ 2) ∨
      (Real.log b⁻¹ ≤ 2 * L ∧ (p : ℝ) ≤ 2 ^ 75 * (k : ℝ) ^ 11 * L ^ 2)) :
    let ν := ε * Real.sqrt (a * b) / 64
    0 < ν ∧ -Real.log ν ≤ 2 ^ 43 * (k : ℝ) ^ 6 * L ^ 2 ∧
      (momentRankBudget a b ε p (smoothingLength ν) : ℝ) ≤ 16 ^ 150 * (k : ℝ) ^ 46 * L ^ 11 := by
  intro ν
  have kp : (1 : ℝ) ≤ k := by exact_mod_cast (show 1 ≤ k by omega)
  have lpos : 0 < L := by linarith
  have lk : Real.log ε⁻¹ ≤ 36 * k := by
    have h := Real.log_le_log (inv_pos.mpr he) hi
    rw [Real.log_mul (by norm_num) (by positivity), Real.log_pow, Real.log_pow] at h
    push_cast at h; linarith [Real.log_le_sub_one_of_pos (by positivity : (0 : ℝ) < k), Real.log_two_lt_d9]
  have hsqrt : 0 < Real.sqrt (a * b) := Real.sqrt_pos.2 (mul_pos ha hb)
  have hsqrt₁ : Real.sqrt (a * b) ≤ 1 := Real.sqrt_le_one.mpr (mul_le_one₀ ha₁ hb.le hb₁)
  have hv : 0 < ν := by positivity
  have hv₁ : ν ≤ 1 := by dsimp [ν]; linarith only [mul_le_one₀ he₁ hsqrt.le hsqrt₁]
  have hlogν : -Real.log ν ≤ 6 + Real.log ε⁻¹ + Real.log a⁻¹ + Real.log b⁻¹ := by
    dsimp [ν]
    rw [Real.log_div (mul_pos he hsqrt).ne' (by norm_num), Real.log_mul he.ne' hsqrt.ne',
      Real.log_sqrt (mul_nonneg ha.le hb.le), Real.log_mul ha.ne' hb.ne', show (64 : ℝ) = 2 ^ 6 by norm_num, Real.log_pow]
    simp only [Real.log_inv]
    nlinarith only [Real.log_two_lt_d9, Real.log_nonpos ha.le ha₁, Real.log_nonpos hb.le hb₁]
  let r := smoothingLength ν
  have hr : 0 < r := Nat.ceil_pos.mpr (div_pos (Real.log_pos ((lt_div_iff₀ hv).mpr (by linarith only [hv₁]))) (Real.log_pos (by norm_num)))
  have hr' : (r : ℝ) ≤ 16 + 2 * (Real.log ε⁻¹ + Real.log a⁻¹ + Real.log b⁻¹) := by
    have hp0 : 0 ≤ Real.log (2 / ν) / Real.log 2 := div_nonneg (Real.log_nonneg ((one_le_div hv).mpr (by linarith only [hv₁]))) (by linarith [Real.log_two_gt_d9])
    have hz : Real.log (2 / ν) / Real.log 2 ≤ 2 * (1 - Real.log ν) := by
      rw [div_le_iff₀ (by linarith [Real.log_two_gt_d9] : 0 < Real.log 2), Real.log_div (by norm_num) hv.ne']
      nlinarith only [Real.log_two_gt_d9, Real.log_two_lt_d9, mul_nonneg (show 0 ≤ 2 * Real.log 2 - 1 by linarith [Real.log_two_gt_d9]) (neg_nonneg.mpr (Real.log_nonpos hv.le hv₁))]
    have hceil := Nat.ceil_lt_add_one hp0
    dsimp [r, smoothingLength]; linarith only [hceil, hz, hlogν]
  have k6 : (k : ℝ) ≤ (k : ℝ) ^ 6 := by simpa using pow_le_pow_right₀ kp (show 1 ≤ 6 by decide)
  have l2 : L ≤ L ^ 2 := by nlinarith
  have lB : L ^ 2 ≤ (k : ℝ) ^ 6 * L ^ 2 := le_mul_of_one_le_left (by positivity) (one_le_pow₀ kp)
  have kB : (k : ℝ) ^ 6 ≤ (k : ℝ) ^ 6 * L ^ 2 := le_mul_of_one_le_right (by positivity) (one_le_pow₀ hL)
  have boundB : Real.log b⁻¹ ≤ 2 ^ 30 * (k : ℝ) ^ 6 * L ^ 2 := H.elim And.left fun h => by linarith [h.1]
  have rB : (r : ℝ) ≤ 2 ^ 36 * (k : ℝ) ^ 6 * L ^ 2 := by linarith
  refine ⟨hv, by linarith, ?_⟩
  have prodBound : ((r : ℝ) * ε⁻¹) * max (p : ℝ) 1 ≤ 2 ^ 150 * (k : ℝ) ^ 20 * L ^ 4 := by
    rcases H with ⟨_, h⟩ | ⟨b', h⟩
    · have u : max (p : ℝ) 1 ≤ 2 ^ 75 * (k : ℝ) ^ 10 * L ^ 2 := max_le h
        (one_le_mul_of_one_le_of_one_le (one_le_mul_of_one_le_of_one_le (by norm_num) (one_le_pow₀ kp)) (one_le_pow₀ hL))
      calc _ ≤ (2 ^ 36 * (k : ℝ) ^ 6 * L ^ 2) * (2 ^ 32 * (k : ℝ) ^ 4) * (2 ^ 75 * (k : ℝ) ^ 10 * L ^ 2) := by gcongr
        _ = 2 ^ 143 * (k : ℝ) ^ 20 * L ^ 4 := by ring
        _ ≤ _ := by gcongr <;> norm_num
    · have kl : (k : ℝ) ≤ k * L := le_mul_of_one_le_right (by positivity) hL
      have lk' : L ≤ k * L := le_mul_of_one_le_left lpos.le kp
      have rr : (r : ℝ) ≤ 2 ^ 10 * k * L := by linarith
      have u : max (p : ℝ) 1 ≤ 2 ^ 75 * (k : ℝ) ^ 11 * L ^ 2 := max_le h
        (one_le_mul_of_one_le_of_one_le (one_le_mul_of_one_le_of_one_le (by norm_num) (one_le_pow₀ kp)) (one_le_pow₀ hL))
      calc _ ≤ (2 ^ 10 * (k : ℝ) * L) * (2 ^ 32 * (k : ℝ) ^ 4) * (2 ^ 75 * (k : ℝ) ^ 11 * L ^ 2) := by gcongr
        _ = 2 ^ 117 * (k : ℝ) ^ 16 * L ^ 3 := by ring
        _ ≤ _ := by gcongr <;> norm_num
  let p' := max p 1; let a' := if p = 0 then 1 else a; let b' := if p = 0 then 1 else b
  have eqbudget : momentRankBudget a b ε p r = momentRankBudget a' b' ε p' r := by
    by_cases h : p = 0 <;> simp [a', b', p', h, momentRankBudget, Nat.one_le_iff_ne_zero.mpr]
  rw [eqbudget]
  have aux (x : ℝ) (hx : 0 < x) (hx₁ : x ≤ 1) : 0 < (if p = 0 then 1 else x) ∧ (if p = 0 then 1 else x) ≤ 1 ∧ Real.log (if p = 0 then 1 else x)⁻¹ ≤ Real.log x⁻¹ := by
    split; simp [Real.log_nonpos hx.le hx₁]; exact ⟨hx, hx₁, le_rfl⟩
  have aaux := aux a ha ha₁; have baux := aux b hb hb₁
  -- Inline momentRankBudget_le on a', b', p', r, L1 := 2*L, L2 := 2^30*k^6*L^2
  let L1 := 2 * L; let L2 := 2 ^ 30 * (k : ℝ) ^ 6 * L ^ 2; let u := (r : ℝ) / ε
  have hp'1 : (1 : ℝ) ≤ p' := by exact_mod_cast le_max_right p 1
  have hr1 : (1 : ℝ) ≤ r := by exact_mod_cast hr
  have hu : 1 ≤ u := (one_le_div he).mpr (he₁.trans hr1)
  have hL1 : 1 ≤ L1 := by dsimp [L1]; linarith
  have hL2 : 1 ≤ L2 := by dsimp [L2]; linarith
  have bnd (x Lx : ℝ) (hx : 0 < x) (hx₁ : x ≤ 1) (hLx : 1 ≤ Lx) (hlx : Real.log x⁻¹ ≤ Lx) : 0 ≤ Real.log (8 / x ^ p') ∧ Real.log (8 / x ^ p') ≤ 4 * ((p' : ℝ) * Lx) := by
    refine ⟨Real.log_nonneg ((le_div_iff₀ (pow_pos hx _)).mpr (by linarith [pow_le_one₀ hx.le hx₁ (n := p')])), ?_⟩
    rw [Real.log_div (by norm_num) (pow_pos hx _).ne', Real.log_pow]
    have h8 : Real.log 8 < 3 := by rw [show (8 : ℝ) = 2 ^ 3 by norm_num, Real.log_pow]; push_cast; linarith [Real.log_two_lt_d9]
    have hlg := mul_le_mul_of_nonneg_left hlx (Nat.cast_nonneg (α := ℝ) p'); rw [Real.log_inv] at hlg
    nlinarith [one_le_mul_of_one_le_of_one_le hp'1 hLx]
  obtain ⟨hal, hau⟩ := bnd a' L1 aaux.1 aaux.2.1 hL1 (aaux.2.2.trans hla)
  obtain ⟨hbl, hbu⟩ := bnd b' L2 baux.1 baux.2.1 hL2 (baux.2.2.trans boundB)
  let q1 : ℕ := ⌈1 + Real.log (8 / a' ^ p')⌉₊
  let k1 : ℕ := ⌈64 * (q1 : ℝ) / ((((ε / 16) / r) / Real.exp 1) / 2) ^ 2⌉₊
  have hq1 : (q1 : ℝ) ≤ 6 * ((p' : ℝ) * L1) := by nlinarith [Nat.ceil_lt_add_one (by linarith : 0 ≤ 1 + Real.log (8 / a' ^ p')), one_le_mul_of_one_le_of_one_le hp'1 hL1]
  have hc : 64 * (q1 : ℝ) / ((((ε / 16) / r) / Real.exp 1) / 2) ^ 2 = 65536 * (Real.exp 1) ^ 2 * q1 * u ^ 2 := by dsimp [u]; field_simp; ring
  have hbase := one_le_mul_of_one_le_of_one_le (one_le_mul_of_one_le_of_one_le hp'1 hL1) (one_le_pow₀ (n := 2) hu)
  have hk1 : (k1 : ℝ) ≤ 4000000 * ((p' : ℝ) * L1) * u ^ 2 := by
    have h := Nat.ceil_lt_add_one (by positivity : 0 ≤ 64 * (q1 : ℝ) / ((((ε / 16) / r) / Real.exp 1) / 2) ^ 2)
    change (k1 : ℝ) < _ at h; rw [hc] at h
    have hE : (Real.exp 1) ^ 2 ≤ 3 ^ 2 := pow_le_pow_left₀ (Real.exp_pos _).le (by linarith [Real.exp_one_lt_d9]) _
    calc (k1 : ℝ) ≤ 65536 * (3 : ℝ) ^ 2 * (6 * ((p' : ℝ) * L1)) * u ^ 2 + 1 := h.le.trans (by gcongr)
      _ ≤ _ := by linarith only [hbase]
  have hbudget : (momentRankBudget a' b' ε p' r : ℝ) ≤ 10 ^ 9 * u ^ 2 * (p' : ℝ) ^ 2 * L1 * L2 := by
    have hrank := Nat.ceil_lt_add_one (by positivity : 0 ≤ 8 * (1 + Real.log 4 + (k1 : ℝ) * Real.log (8 / b' ^ p')))
    have h4 := Real.log_le_sub_one_of_pos (by norm_num : (0 : ℝ) < 4)
    have huall := one_le_mul_of_one_le_of_one_le hbase (one_le_mul_of_one_le_of_one_le hp'1 hL2)
    change ((⌈8 * (1 + Real.log 4 + (k1 : ℝ) * Real.log (8 / b' ^ p'))⌉₊ + 1 : ℕ) : ℝ) ≤ _
    push_cast; nlinarith only [hrank, mul_le_mul hk1 hbu hbl (by positivity), h4, huall]
  refine hbudget.trans ?_
  have ch : (p' : ℝ) = max (p : ℝ) 1 := by simp [p']
  rw [ch]; dsimp [u, L1, L2]; rw [div_eq_mul_inv]
  calc _ = 10 ^ 9 * ((r * ε⁻¹) * max (p : ℝ) 1) ^ 2 * (2 * L) * (2 ^ 30 * (k : ℝ) ^ 6 * L ^ 2) := by ring
    _ ≤ 10 ^ 9 * (2 ^ 150 * (k : ℝ) ^ 20 * L ^ 4) ^ 2 * (2 * L) * (2 ^ 30 * (k : ℝ) ^ 6 * L ^ 2) := by gcongr
    _ = (10 ^ 9 * ((2 : ℝ) ^ 150) ^ 2 * 2 ^ 31) * (k : ℝ) ^ 46 * L ^ 11 := by ring
    _ ≤ _ := by gcongr; norm_num
theorem graph_subset_log {B V S α Z L:ℝ} (hb:0<B) (ha:0<α)
   (hV:α/2*B≤V) (hS:Real.exp (-Z)*V≤S) (hl:Real.log α⁻¹≤L) :
   0<S∧Real.log (2*B/S)≤Z+L+2∧Real.log (S/B)⁻¹≤Z+L+2:=by
 have h:=(mul_le_mul_of_nonneg_left hV (Real.exp_pos _).le).trans hS
 have hp:0<S:=lt_of_lt_of_le (by positivity) h
 have HH:=Real.log_le_log (by positivity) h
 simp (disch:=positivity) only [Real.log_mul,Real.log_div,Real.log_exp,Real.log_inv] at HH hl ⊢
 exact ⟨hp,by linarith [Real.log_two_lt_d9],by linarith [Real.log_two_lt_d9]⟩
theorem graph_order_bounds {k:ℕ} (hk:1≤(k:ℝ)) {L e:ℝ} (hL:1≤L) (he:0<e)
   (hi:e⁻¹≤2^32*(k:ℝ)^4) :
   (2+8*((2^26*(k:ℝ)^6*L^2+L+2)+Real.log (32/e))/e≤2^75*(k:ℝ)^10*L^2) ∧
   8*Real.log (32/e)/e+8*(2+(2^30*(k:ℝ)^7*L^2+L+2)/Real.log (5/4))/(16*e) ≤
       2^75*(k:ℝ)^11*L^2:=by
 have hh:=Real.log_le_log (inv_pos.mpr he) hi
 rw [Real.log_mul (by norm_num) (by positivity),Real.log_pow,Real.log_pow,Real.log_inv] at hh
 have H:Real.log (32/e)≤40*k:=by
   rw [Real.log_div (by norm_num) he.ne',show (32:ℝ)=2^5 by norm_num,Real.log_pow]
   push_cast at hh ⊢
   linarith [Real.log_le_sub_one_of_pos (by positivity:(0:ℝ)<k),Real.log_two_lt_d9]
 have hf:(1/5:ℝ)≤Real.log (5/4):=by
   have h:=Real.log_le_sub_one_of_pos (by norm_num:(0:ℝ)<(5/4:ℝ)⁻¹)
   rw [Real.log_inv] at h; norm_num at h; linarith
 have hf':(Real.log (5/4))⁻¹≤5:=(inv_le_comm₀ (by linarith) (by norm_num)).mpr (by simpa using hf)
 have bounds (n:ℕ) (hn:1≤n) :
     (k:ℝ)≤(k:ℝ)^n*L^2∧L≤(k:ℝ)^n*L^2:=by
   have h:(k:ℝ)≤(k:ℝ)^n:=by simpa using pow_le_pow_right₀ hk hn
   exact ⟨h.trans (le_mul_of_one_le_right (by positivity) (one_le_pow₀ hL)),
     (by nlinarith:L≤L^2).trans (le_mul_of_one_le_left (by positivity) (one_le_pow₀ hk))⟩
 have b:=bounds 6 (by decide)
 have b':=bounds 7 (by decide)
 constructor
 · rw [div_eq_mul_inv]
   calc _≤2+(2^31*(k:ℝ)^6*L^2)*(2^32*(k:ℝ)^4):=by
               apply add_le_add_right
               apply mul_le_mul _ hi (inv_nonneg.mpr he.le) (by positivity)
               linarith [b.1,b.2]
        _≤_:=by nlinarith only [one_le_mul_of_one_le_of_one_le (one_le_pow₀ (n:=10) hk) (one_le_pow₀ (n:=2) hL)]
 · have hpos:0≤2^30*(k:ℝ)^7*L^2+L+2:=by positivity
   have hdiv:=mul_le_mul_of_nonneg_left hf' hpos
   rw [← div_eq_mul_inv] at hdiv
   have e16:(16*e)⁻¹≤2^32*(k:ℝ)^4:=(inv_anti₀ he (by linarith:e≤16*e)).trans hi
   calc _≤(320*(k:ℝ))*(2^32*(k:ℝ)^4)+(2^37*(k:ℝ)^7*L^2)*(2^32*(k:ℝ)^4):=by
               apply add_le_add
               · rw [div_eq_mul_inv]; exact mul_le_mul (by linarith only [H]) hi (by positivity) (by positivity)
               · rw [div_eq_mul_inv]; exact mul_le_mul (by linarith [b'.1,b'.2]) e16 (by positivity) (by positivity)
        _≤_:=by nlinarith only [mul_le_mul_of_nonneg_right b'.1 (pow_nonneg (Nat.cast_nonneg k (α:=ℝ)) 4),show 0≤(k:ℝ)^11*L^2 by positivity]
set_option maxHeartbeats 3000000 in
theorem local_increment_estimate:LocalIncrementEstimate:=by
 classical
 let C:ℝ:=16^150
 refine ⟨C,by dsimp [C]; norm_num,?_⟩
 intro k hk P _ hP h₂
 let e:=BohrSet.doublingEquiv P (hP.odd_of_ne_two (by omega))
 refine ⟨frequencyPerm e,?_⟩
 intro s L hL hl
 let α:=s.density
 let d:=s.ambient.rank
 let F:=pairedBohr s e
 let g:=1/(2^24*(k:ℝ)^4)
 let η:=α/(2^40*(k:ℝ)^5)
 let lam:=(α/(2^50*(k:ℝ)^5*d)).toNNReal
 let ε:=g/16
 have ha:0<α:=s.density_pos
 have hd:1≤d:=s.frequency_nonempty.card_pos
 have kd:(1:ℝ)≤d:=by exact_mod_cast hd
 have kp:(1:ℝ)≤k:=by exact_mod_cast (show 1≤k by omega)
 obtain ⟨hg,hg₁,hη,herr,hla,hla₁,hτ,_,hsmall,_⟩:=graph_scale_parameters hk hd ha s.density_le_one hL hl
 change 0<g at hg
 change g≤1 at hg₁
 change 0<η at hη
 change 4*k*η≤g*α/4096 at herr
 change 0<lam at hla
 change lam≤1 at hla₁
 change 200*(2*(d:ℝ))*lam≤ε*(α/2)/100 at hsmall
 have hco:(lam:ℝ)=α/(2^50*(k:ℝ)^5*d):=Real.coe_toNNReal _ (by positivity)
 have hC:(2:ℝ)^60≤C:=by dsimp [C]; norm_num
 have widen (w:ℝ) (h:-Real.log w ≤ -Real.log s.radius+2^60*(k*(1+Real.log d+L)+(k:ℝ)^6*L^2)) :
     -Real.log w ≤ -Real.log s.radius+C*(k*(1+Real.log d+L)+(k:ℝ)^6*L^2):=by
   refine h.trans (add_le_add_right (mul_le_mul_of_nonneg_right hC ?_) _)
   have hdlog:=Real.log_nonneg kd
   positivity
 have den:(1+(C*(k:ℝ)^5)⁻¹)*α≤α+η:=by
   rw [add_mul,one_mul,inv_mul_eq_div]
   dsimp [η]; gcongr; dsimp [C]; norm_num
 have epos:0<ε:=div_pos hg (by norm_num)
 have e₁:ε≤1:=by dsimp [ε]; linarith
 have rmax:max F.rank 1≤2*d:=max_le (pairedBohr_rank s e) (by omega)
 have hdR:0<(d:ℝ):=by linarith
 let w:=(lam/2)^k*s.radius
 have wp:0<w:=mul_pos (pow_pos (div_pos hla (by norm_num)) _) s.radius_pos
 have wr:w≤1:=mul_le_one₀ (pow_le_one₀ zero_le (by change lam/2≤1; rw [div_le_iff₀ (by norm_num)]; linarith)) zero_le s.radius_le_one
 have width {ν:ℝ≥0} {n:ℕ} {z:ℝ≥0} (hp:0<ν)
     (hb:(n:ℝ)≤C*(k:ℝ)^46*L^11) (hc:-Real.log ν≤2^43*(k:ℝ)^6*L^2)
     (hh:(1/(1600*(d:ℝ≥0)))^2*w*ν/(80000000*(2*(d:ℝ≥0))^3*(2*(n:ℝ≥0)+1))≤z) :=
   widen z (refinement_width hk hd ha (by exact_mod_cast s.radius_pos) (by exact_mod_cast hp) hL hl
     (Nat.cast_nonneg n) hb hc (by
       rw [← hco]
       exact_mod_cast hh))
 obtain hc|hi|⟨i,j,x,Q,A,V,hi,hij,hD,hB,hQ,hA,hV,pa,pq,qnear,anear,vlow,alts⟩ :=
   local_graph_reduction hk s e (BohrSet.doublingEquiv_apply _ _) hL hl
 · left
   have hle:(32*128:ℝ)≤C:=by dsimp [C]; norm_num
   have dlog:=Real.log_nonneg kd
   simp only [ZMod.card] at hc
   refine le_trans (Real.exp_le_exp.mpr (neg_le_neg (add_le_add_left ?_ _))) hc
   gcongr
 · right
   obtain ⟨t,ht,htd,htw,htf⟩:=hi
   refine ⟨t,ht,den.trans htd,width (ν:=1) (n:=0) (by norm_num) (by simp; positivity)
     (by simp; positivity) (le_trans ?_ htw),∅,by simp; positivity,fun f hf => Or.inr (htf f hf)⟩
   have dn:(1:ℝ≥0)≤d:=by exact_mod_cast hd
   have u:1/(1600*(d:ℝ≥0))≤1:=(div_le_one (by positivity)).mpr (by linarith)
   simp only [Nat.cast_zero,mul_zero,zero_add,mul_one]
   apply (div_le_iff₀ (by positivity)).mpr
   calc _≤1*w:=by gcongr; exact pow_le_one₀ zero_le u
        _≤_:=by rw [one_mul]; apply le_mul_of_one_le_right zero_le; nlinarith only [one_le_pow₀ (n:=3) (by linarith:(1:ℝ≥0)≤2*d)]
 · right
   let B:=F.dilate j
   let D:=F.dilate i
   let δ:ℝ≥0:=1/(400*((max D.rank 1:ℕ):ℝ≥0))
   obtain ⟨U,W,hu,hw,fu,fw,hδ,uD,wD,us,wu,flat⟩:=D.mixing_windows
   let rad:ℝ≥0:=(1/(1600*(d:ℝ≥0)))^2*w
   have dn:(1:ℝ≥0)≤d:=by exact_mod_cast hd
   have u₁:1/(1600*(d:ℝ≥0))≤1:=(div_le_one (by positivity)).mpr (by linarith)
   have rad₁:rad≤1:=mul_le_one₀ (pow_le_one₀ zero_le u₁) zero_le wr
   have radp:0<rad:=by dsimp [rad]; positivity
   have dpos:(0:ℝ≥0)<(max D.rank 1:ℕ):=by exact_mod_cast (show 0 < max D.rank 1 by omega)
   have us':1/(1600*(d:ℝ≥0))≤δ/2:=by
     dsimp [δ]; rw [div_div]; apply one_div_le_one_div_of_le (by positivity)
     have h:((max D.rank 1:ℕ):ℝ≥0)≤2*d:=by exact_mod_cast rmax
     linarith
   have fr (f) (_:f∈W.frequencies):rad≤W.width f :=
     (mul_le_mul (pow_le_pow_left₀ zero_le us' 2) (mul_le_mul_of_nonneg_right hi zero_le) zero_le (by positivity)).trans (flat f)
   let m:=(B.carrier.card:ℝ)⁻¹
   have mp:0 < m:=inv_pos.mpr (Nat.cast_pos.mpr B.carrier_nonempty.card_pos)
   have dp:0<(D.carrier.card:ℝ):=Nat.cast_pos.mpr D.carrier_nonempty.card_pos
   change |Q.card*m-α| ≤ 4*k*η at qnear
   change |A.card*m-α| ≤ 4*k*η at anear
   have low {b:ℝ} (h:|b-α| ≤ 4*k*η):α/2≤b:=by
     have q:=(abs_le.mp (h.trans herr)).1
     nlinarith only [q,mul_le_mul_of_nonneg_right hg₁ ha.le,ha]
   have low' {S:Finset (ZMod P)} (h:|S.card*m-α| ≤ 4*k*η) :
       α/2*B.carrier.card≤S.card:=(le_div_iff₀ (Nat.cast_pos.mpr B.carrier_nonempty.card_pos)).mp (low h)
   have ne {S:Finset (ZMod P)} (h:|S.card*m-α| ≤ 4*k*η):S.Nonempty :=
     card_pos.mp (Nat.cast_pos.mp ((mul_pos (by positivity) (Nat.cast_pos.mpr B.carrier_nonempty.card_pos)).trans_le (low' h)))
   have nearlog {b:ℝ} (h:|b-α| ≤ 4*k*η):Real.log b⁻¹≤2*L:=by
     have H:=Real.log_le_log (inv_pos.mpr ((by positivity:0<α/2).trans_le (low h))) (inv_anti₀ (by positivity) (low h))
     rw [Real.log_inv (α/2),Real.log_div ha.ne' (by norm_num)] at H
     change Real.log α⁻¹≤L at hl
     rw [Real.log_inv] at hl
     linarith [Real.log_two_lt_d9]
   have inside {S:Finset (ZMod P)} (h:S⊆B.carrier):S.card*m≤1 :=
     (div_le_one (Nat.cast_pos.mpr B.carrier_nonempty.card_pos)).mpr (Nat.cast_le.mpr (card_le_card h))
   let Goal:=∃ y:LocalConfigurationSet (ZMod P),(∃ a,∀ z∈y.points,z+a ∈ s.points) ∧
     (1+(C*(k:ℝ)^5)⁻¹)*α≤y.density ∧
     -Real.log y.radius ≤ -Real.log s.radius+C*(k*(1+Real.log d+L)+(k:ℝ)^6*L^2) ∧
     ∃ D:Finset (AddCharacter (ZMod P)),(D.card:ℝ)≤C*(k:ℝ)^46*L^11 ∧
       ∀ f∈y.ambient.frequencies,f∈D ∨ ∃ z ∈ s.ambient.frequencies,∃ j:ℤ,
         -1≤j∧j≤1∧f=((frequencyPerm e)^j) z
   have gain {Y T:Finset (ZMod P)} {u:ℝ} (hY:|Y.card*m-α| ≤ 4*k*η) (hT:T.Nonempty)
       (yB:Y⊆B.carrier) (tB:T⊆B.carrier)
       (hy:(∀ y∈Y,x+y ∈ s.points)∨(∀ y∈Y,x+e.symm y ∈ s.points))
       (he:0<u) (he₁:u≤1) (hu':ε/16≤u) (hinv:u⁻¹≤2^32*(k:ℝ)^4)
       (p:ℕ) (hcost:(Real.log (T.card*m)⁻¹≤2^30*(k:ℝ)^6*L^2∧(p:ℝ)≤2^75*(k:ℝ)^10*L^2) ∨
         (Real.log (T.card*m)⁻¹≤2*L∧(p:ℝ)≤2^75*(k:ℝ)^11*L^2))
       (Δ:Finset (AddCharacter (ZMod P))) (R:BohrSet (ZMod P)) (z:ℝ≥0)
       (n:ℕ)
       (hn:n=momentRankBudget (Y.card*m) (T.card*m) u p (smoothingLength (u*m*Real.sqrt ((Y.card:ℝ)*T.card)/64).toNNReal))
       (hΔ:Δ.card≤n) (hR:R.Regular) (hF:R.frequencies=W.frequencies∪Δ)
       (flatR:∀ f,R.width f=z)
       (hz:rad*(u*m*Real.sqrt ((Y.card:ℝ)*T.card)/64).toNNReal/(80000000*(max W.rank 1:ℕ)^3*(2*(n:ℝ≥0)+1))≤z)
       (hgR:∃ t,(1+u/2)*m ≤ massConv (uniformMass Y) (uniformMass R.carrier) t):Goal:=by
     obtain ⟨t,ht⟩:=hgR
     let ν:=(u*m*Real.sqrt ((Y.card:ℝ)*T.card)/64).toNNReal
     have sqrtEq:Real.sqrt ((Y.card*m)*(T.card*m))=m*Real.sqrt ((Y.card:ℝ)*T.card):=by
       rw [show (Y.card*m)*(T.card*m) = m^2*((Y.card:ℝ)*T.card) by ring,
         Real.sqrt_mul (sq_nonneg _),Real.sqrt_sq mp.le]
     have νeq:(ν:ℝ)=u*Real.sqrt ((Y.card*m)*(T.card*m))/64:=by
       rw [sqrtEq,← mul_assoc]; exact Real.coe_toNNReal _ (by positivity)
     have rnk:=refinement_rank hk hL (mul_pos (Nat.cast_pos.mpr (ne hY).card_pos) mp) (inside yB)
       (mul_pos (Nat.cast_pos.mpr hT.card_pos) mp) (inside tB) he he₁ hinv (nearlog hY) hcost
     obtain ⟨νp,νw,nB⟩:=rnk
     rw [← νeq] at νp νw nB
     change (momentRankBudget _ _ _ _ (smoothingLength ν):ℝ)≤C*(k:ℝ)^46*L^11 at nB
     rw [← hn] at nB
     have rW:max W.rank 1≤2*d:=by
       have:W.rank=D.rank:=congrArg Finset.card fw
       rwa [this]
     have hz':rad*ν/(80000000*(2*(d:ℝ≥0))^3*(2*(n:ℝ≥0)+1))≤z:=by
       refine le_trans (div_le_div_of_nonneg_left zero_le (by positivity) ?_) hz
       gcongr; exact_mod_cast rW
     have zp:=lt_of_lt_of_le (div_pos (mul_pos radp (by exact_mod_cast νp)) (by positivity)) hz'
     have mG:(Fintype.card (ZMod P):ℝ)⁻¹ ≤ m:=inv_anti₀ (Nat.cast_pos.mpr B.carrier_nonempty.card_pos) (Nat.cast_le.mpr B.carrier.card_le_univ)
     have vp:(Fintype.card (ZMod P):ℝ)⁻¹<(1+u/2)*m:=mG.trans_lt (by nlinarith [mul_pos he mp])
     obtain ⟨y,ht',yd,yr,D',hD',hf⟩:=lift_graph_gain s e R hR z zp (fun f _ => flatR f) Δ
       (hF.trans (congrArg (· ∪ Δ) fw)) Y (ne hY) t x vp ht (by simpa only [add_comm _ x] using hy)
     have hη':η≤g*α/4096:=(le_mul_of_one_le_left hη.le (by linarith:(1:ℝ)≤4*k)).trans herr
     have H:=(abs_le.mp (hY.trans herr)).1
     have H':=mul_le_mul (low hY) hu' (by dsimp [ε]; positivity) (mul_nonneg (Nat.cast_nonneg _) mp.le)
     have hh:α+η≤Y.card*((1+u/2)*m):=by dsimp [ε] at H'; nlinarith only [H,H',hη',mul_nonneg hg.le ha.le]
     exact ⟨y,ht',(den.trans hh).trans yd,yr ▸ width (by exact_mod_cast νp) nB νw hz',
       D',(Nat.cast_le.mpr (hD' ▸ hΔ)).trans nB,hf⟩
   have inv₁:(ε/16)⁻¹≤2^32*(k:ℝ)^4:=by apply le_of_eq; simp only [ε,g,div_eq_mul_inv,mul_inv,inv_inv,one_mul]; ring
   have inv₂:ε⁻¹≤2^32*(k:ℝ)^4:=(inv_anti₀ (by positivity) (by dsimp [ε]; linarith:ε/16≤ε)).trans inv₁
   rcases alts with ⟨S,sv,hs,hgap⟩|⟨S,sv,T,ta,hs,ht,hrect⟩
   · obtain ⟨sp,st,_⟩:=graph_subset_log dp ha vlow hs hl
     obtain ⟨Y,hY,p,ord,Δ,R,z,dd,rr,ff,ww,zz,gg⟩:=local_increment_of_discrepancy B D U W hB hD hu hw
       Q A S (ne qnear) (ne anear) (card_pos.mp (Nat.cast_pos.mp sp)) hQ hA (sv.trans hV)
       lam δ δ (hτ.trans (by gcongr; exact_mod_cast rmax))
       (by rw [BohrSet.dilate_dilate]; exact BohrSet.carrier_mono hij) hδ uD wD us wu epos e₁ (by positivity:0<α/2)
       (by linarith [s.density_le_one]:α/2≤1)
       (fun Y hy => by simp only [List.mem_cons,List.not_mem_nil,or_false] at hy; rcases hy with rfl|rfl <;> first | exact low' qnear | exact low' anear)
       ((mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left (by exact_mod_cast rmax) (by norm_num:(0:ℝ)≤200)) (NNReal.coe_nonneg lam)).trans hsmall)
       rad rad₁ fr hgap
     have hY':(|Y.card*m-α| ≤ 4*k*η)∧Y⊆B.carrier∧((∀ y∈Y,x+y ∈ s.points)∨(∀ y∈Y,x+e.symm y ∈ s.points)):=by
       simp only [List.mem_cons,List.not_mem_nil,or_false] at hY
       rcases hY with rfl|rfl
       · exact ⟨qnear,hQ,Or.inr pq⟩
       · exact ⟨anear,hA,Or.inl pa⟩
     refine gain hY'.1 (ne hY'.1) hY'.2.1 hY'.2.1 hY'.2.2 (by positivity) (by linarith) le_rfl inv₁ p
       (Or.inr ⟨nearlog hY'.1,ord.trans ?_⟩) Δ R z _ rfl dd rr ff ww zz (by simpa only [show ε/16/2=ε/32 by ring] using gg)
     have H:=(graph_order_bounds kp hL (div_pos epos (by norm_num)) inv₁).2
     rw [show 16*(ε/16)=ε by ring] at H
     exact (add_le_add_right (div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left (add_le_add_right
       (div_le_div_of_nonneg_right st (Real.log_nonneg (by norm_num))) 2) (by norm_num)) epos.le) _).trans H
   · obtain ⟨sp,st,_⟩:=graph_subset_log dp ha vlow hs hl
     obtain ⟨tp,_,bt⟩:=graph_subset_log (Nat.cast_pos.mpr B.carrier_nonempty.card_pos) ha (low' anear) ht hl
     obtain ⟨p,_,ord,Δ,R,z,dd,rr,ff,ww,zz,gg⟩:=local_rectangle_increment B D U W hD hu hw Q S T
       (ne qnear) (card_pos.mp (Nat.cast_pos.mp sp)) (card_pos.mp (Nat.cast_pos.mp tp)) hQ (ta.trans hA)
       (sv.trans hV) ((by linarith:2*δ≤4*δ).trans hδ) uD wD us wu epos e₁ hrect rad rad₁ fr
     refine gain qnear (card_pos.mp (Nat.cast_pos.mp tp)) hQ (ta.trans hA) (Or.inr pq) epos e₁
       (by linarith) inv₂ p (Or.inl ⟨bt.trans ?_,ord.trans ?_⟩) Δ R z _ rfl dd rr ff ww zz gg
     · have H:=one_le_pow₀ (n:=6) kp
       nlinarith only [hL,le_mul_of_one_le_left (sq_nonneg L) H,show L≤L^2 by nlinarith]
     · exact (add_le_add_right (div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left
         (add_le_add_left st _) (by norm_num)) epos.le) _).trans (graph_order_bounds kp hL epos inv₂).1
end Erdos787Beker
theorem OMA.solution : type_of% @Erdos787.erdos_787.variants.beker := by
  exact Erdos787Beker.beker_of_cyclic_density (Erdos787Beker.cyclicDensity_of_local_increment Erdos787Beker.local_increment_estimate)
