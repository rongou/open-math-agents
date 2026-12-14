import OMAReductions.R_Erdos142_erdos_142_variants_lower_R1_H2_R1_H1_R3_H1_R4_H1_R1_H3_R1
import Mathlib

/-! The degree-two cyclic Gowers inverse estimate in scalar polynomial charts. -/

noncomputable section

open scoped BigOperators

/- The dense cyclic model of an integer set with a small difference set.
Reuses the argument of Erdos142.erdos_142.variants.lower.R3.H2.R1.H2.R1.H1.R1.H1.R1.H1.R1.H1.R1.H2.R1.H2.R1.H2.R1.H2.R1.H2.R1.H2.R1.H2.R1.H2.R1.H2.R1.H2.R1.H2.R1.H2.R1.H1.R1.H3.R1.H2.R1.H1. -/

namespace RuzsaModelSJU

open scoped Pointwise Finset

def vpoly {r : ℕ} (x : Fin r → ℤ) : Polynomial ℤ :=
  ∑ i : Fin r, Polynomial.C (x i) * Polynomial.X ^ (i : ℕ)

lemma vpoly_coeff {r : ℕ} (x : Fin r → ℤ) (j : Fin r) : (vpoly x).coeff (j : ℕ) = x j := by
  unfold vpoly
  rw [Polynomial.finsetSum_coeff]
  simp only [Polynomial.coeff_C_mul_X_pow]
  rw [Finset.sum_eq_single j]
  · simp
  · intro i _ hij
    rw [if_neg]
    intro h
    exact hij (Fin.ext h.symm)
  · intro h
    exact absurd (Finset.mem_univ j) h

lemma vpoly_ne_zero {r : ℕ} {x : Fin r → ℤ} (hx : x ≠ 0) : vpoly x ≠ 0 := by
  intro h0
  apply hx
  funext j
  have h := vpoly_coeff x j
  rw [h0, Polynomial.coeff_zero] at h
  exact h.symm

def vevalHom (r : ℕ) (t : ℤ) : (Fin r → ℤ) →+ ℤ where
  toFun x := (vpoly x).eval t
  map_zero' := by simp [vpoly]
  map_add' x y := by simp [vpoly, add_mul, Finset.sum_add_distrib]

lemma exists_sep {r : ℕ} (D : Finset (Fin r → ℤ)) :
    ∃ e : (Fin r → ℤ) →+ ℤ, ∀ x ∈ D, x ≠ 0 → e x ≠ 0 := by
  classical
  obtain ⟨t, ht⟩ := (D.biUnion fun x => (vpoly x).roots.toFinset).exists_notMem
  refine ⟨vevalHom r t, fun x hx hx0 h => ht ?_⟩
  rw [Finset.mem_biUnion]
  refine ⟨x, hx, ?_⟩
  rw [Multiset.mem_toFinset, Polynomial.mem_roots (vpoly_ne_zero hx0)]
  exact h

lemma msum_mem_nsmul {G : Type*} [AddCommMonoid G] [DecidableEq G] (A : Finset G)
    (T : Multiset G) (hT : ∀ x ∈ T, x ∈ A) : T.sum ∈ Multiset.card T • A := by
  induction T using Multiset.induction_on with
  | empty => simp
  | cons a T ih =>
    rw [Multiset.card_cons, succ_nsmul, Multiset.sum_cons, add_comm a]
    exact Finset.add_mem_add (ih fun x hx => hT x (Multiset.mem_cons_of_mem hx))
      (hT a (by simp))

lemma card_bad_le {q : ℕ} [Fact q.Prime] [NeZero q] (M : ℕ) (d : ZMod q) (hd : d ≠ 0) :
    #(Finset.univ.filter fun l : ZMod q => M ∣ (l * d).val) ≤ q / M + 1 := by
  calc #(Finset.univ.filter fun l : ZMod q => M ∣ (l * d).val)
      ≤ #(Finset.range (q / M + 1)) := by
        apply Finset.card_le_card_of_injOn (fun l : ZMod q => (l * d).val / M)
        · intro l _
          simp only [Finset.mem_coe, Finset.mem_range]
          exact Nat.lt_succ_of_le (Nat.div_le_div_right (ZMod.val_lt (l * d)).le)
        · intro l hl m hm hlm
          simp only [Finset.coe_filter, Finset.mem_univ, true_and, Set.mem_setOf_eq] at hl hm
          have h1 : (l * d).val = (m * d).val := by
            rw [← Nat.mul_div_cancel' hl, ← Nat.mul_div_cancel' hm]
            simp only at hlm
            rw [hlm]
          exact mul_right_cancel₀ hd (ZMod.val_injective q h1)
    _ = q / M + 1 := Finset.card_range _

lemma exists_good {q M : ℕ} [Fact q.Prime] [NeZero q] (S : Finset ℤ)
    (hS : ∀ d ∈ S, (d : ZMod q) ≠ 0) (hcount : #S * (q / M + 1) < q) :
    ∃ l : ZMod q, ∀ d ∈ S, ¬ M ∣ (l * (d : ZMod q)).val := by
  classical
  let Bad := S.biUnion fun d => Finset.univ.filter fun l : ZMod q => M ∣ (l * (d : ZMod q)).val
  have hBad : #Bad < #(Finset.univ : Finset (ZMod q)) := by
    rw [Finset.card_univ, ZMod.card]
    calc #Bad ≤ ∑ d ∈ S, #(Finset.univ.filter fun l : ZMod q => M ∣ (l * (d : ZMod q)).val) :=
          Finset.card_biUnion_le
      _ ≤ ∑ d ∈ S, (q / M + 1) := Finset.sum_le_sum fun d hd => card_bad_le M _ (hS d hd)
      _ = #S * (q / M + 1) := by rw [Finset.sum_const, smul_eq_mul]
      _ < q := hcount
  obtain ⟨l, -, hl⟩ := Finset.exists_mem_notMem_of_card_lt_card hBad
  refine ⟨l, fun d hd hdvd => hl ?_⟩
  exact Finset.mem_biUnion.mpr ⟨d, hd, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hdvd⟩⟩

lemma sum_bounds {α : Type*} (g : α → ℕ) (lo hi : ℕ) (T : Multiset α)
    (h : ∀ a ∈ T, lo ≤ g a ∧ g a < hi) :
    Multiset.card T * lo ≤ (T.map g).sum ∧
      (T.map g).sum + Multiset.card T ≤ Multiset.card T * hi := by
  induction T using Multiset.induction_on with
  | empty => simp
  | cons a T ih =>
    have ha := h a (by simp)
    have ih2 := ih (fun b hb => h b (Multiset.mem_cons_of_mem hb))
    have ha2 : g a + 1 ≤ hi := ha.2
    simp only [Multiset.card_cons, Multiset.map_cons, Multiset.sum_cons]
    constructor <;> nlinarith [ha.1, ha2, ih2.1, ih2.2]

lemma exists_big_fiber {α : Type*} [DecidableEq α] (A : Finset α) (hA : A.Nonempty)
    (k : ℕ) (hk : 0 < k) (g : α → ℕ) (hg : ∀ a ∈ A, g a < k) :
    ∃ c, #A ≤ k * #(A.filter fun a => g a = c) := by
  have hpos := hA.card_pos
  have h0 : k * ((#A - 1) / k) ≤ #A - 1 := Nat.mul_div_le (#A - 1) k
  obtain ⟨c, -, hc⟩ := Finset.exists_lt_card_fiber_of_mul_lt_card_of_maps_to
    (s := A) (t := Finset.range k) (f := g) (n := (#A - 1) / k)
    (fun a ha => Finset.mem_range.mpr (hg a ha)) (by rw [Finset.card_range]; omega)
  refine ⟨c, ?_⟩
  have h1 : #A - 1 < k * ((#A - 1) / k + 1) := Nat.lt_mul_div_succ (#A - 1) hk
  have h2 : k * ((#A - 1) / k + 1) ≤ k * #(A.filter fun a => g a = c) :=
    Nat.mul_le_mul_left k hc
  omega

lemma map_cast_sum {α R : Type*} [AddCommMonoidWithOne R] (g : α → ℕ) (T : Multiset α) :
    (T.map fun a => ((g a : ℕ) : R)).sum = (((T.map g).sum : ℕ) : R) := by
  induction T using Multiset.induction_on with
  | empty => simp
  | cons a T ih => simp only [Multiset.map_cons, Multiset.sum_cons, Nat.cast_add, ih]

lemma core_le {G : Type*} [AddCommGroup G] [DecidableEq G] {A J : Finset G} {s q n L c : ℕ}
    [NeZero q] (e : G →+ ℤ) (lam : ZMod q) (rep : G → ℕ)
    (hrep : ∀ a, ((rep a : ℕ) : ZMod q) = lam * ((e a : ℤ) : ZMod q))
    (hJA : J ⊆ A) (hJ : ∀ a ∈ J, c * L ≤ rep a ∧ rep a < (c + 1) * L)
    (hsL : s * L < q)
    (hgood : ∀ x ∈ s • A - s • A, x ≠ 0 → ¬ n ∣ (lam * ((e x : ℤ) : ZMod q)).val)
    {T U : Multiset G} (hT : ∀ x ∈ T, x ∈ J) (hU : ∀ x ∈ U, x ∈ J)
    (hTc : Multiset.card T = s) (hUc : Multiset.card U = s)
    (hle : (U.map rep).sum ≤ (T.map rep).sum) :
    (((T.map rep).sum : ℕ) : ZMod n) = (((U.map rep).sum : ℕ) : ZMod n) ↔ T.sum = U.sum := by
  have bT := sum_bounds rep (c * L) ((c + 1) * L) T (fun a ha => hJ a (hT a ha))
  have bU := sum_bounds rep (c * L) ((c + 1) * L) U (fun a ha => hJ a (hU a ha))
  rw [hTc] at bT
  rw [hUc] at bU
  have e1 : s * ((c + 1) * L) = s * (c * L) + s * L := by ring
  have hδ : (T.map rep).sum - (U.map rep).sum < q := by omega
  have hcastq : ∀ V : Multiset G,
      (((V.map rep).sum : ℕ) : ZMod q) = lam * ((e V.sum : ℤ) : ZMod q) := by
    intro V
    induction V using Multiset.induction_on with
    | empty => simp
    | cons a V ih => simp [ih, hrep, mul_add]
  have hTs : T.sum ∈ s • A := by
    have := msum_mem_nsmul A T (fun x hx => hJA (hT x hx))
    rwa [hTc] at this
  have hUs : U.sum ∈ s • A := by
    have := msum_mem_nsmul A U (fun x hx => hJA (hU x hx))
    rwa [hUc] at this
  constructor
  · intro hmod
    by_contra hne
    have hx : T.sum - U.sum ∈ s • A - s • A := Finset.sub_mem_sub hTs hUs
    have hx0 : T.sum - U.sum ≠ 0 := sub_ne_zero.mpr hne
    apply hgood _ hx hx0
    have hcast : ((((T.map rep).sum - (U.map rep).sum : ℕ) : ℕ) : ZMod q) =
        lam * ((e (T.sum - U.sum) : ℤ) : ZMod q) := by
      rw [Nat.cast_sub hle, hcastq, hcastq, map_sub, Int.cast_sub, mul_sub]
    have hval : (lam * ((e (T.sum - U.sum) : ℤ) : ZMod q)).val =
        (T.map rep).sum - (U.map rep).sum := by
      rw [← hcast, ZMod.val_natCast_of_lt hδ]
    rw [hval]
    exact (Nat.modEq_iff_dvd' hle).mp ((ZMod.natCast_eq_natCast_iff _ _ _).mp hmod.symm)
  · intro hsum
    have h1 : (((T.map rep).sum : ℕ) : ZMod q) = (((U.map rep).sum : ℕ) : ZMod q) := by
      rw [hcastq, hcastq, hsum]
    have h2 : q ∣ (T.map rep).sum - (U.map rep).sum :=
      (Nat.modEq_iff_dvd' hle).mp ((ZMod.natCast_eq_natCast_iff _ _ _).mp h1.symm)
    have h3 : (T.map rep).sum - (U.map rep).sum = 0 := Nat.eq_zero_of_dvd_of_lt h2 hδ
    have h4 : (T.map rep).sum = (U.map rep).sum := by omega
    rw [h4]

lemma core {G : Type*} [AddCommGroup G] [DecidableEq G] {A J : Finset G} {s q n L c : ℕ}
    [NeZero q] (e : G →+ ℤ) (lam : ZMod q) (rep : G → ℕ)
    (hrep : ∀ a, ((rep a : ℕ) : ZMod q) = lam * ((e a : ℤ) : ZMod q))
    (hJA : J ⊆ A) (hJ : ∀ a ∈ J, c * L ≤ rep a ∧ rep a < (c + 1) * L)
    (hsL : s * L < q)
    (hgood : ∀ x ∈ s • A - s • A, x ≠ 0 → ¬ n ∣ (lam * ((e x : ℤ) : ZMod q)).val)
    (T U : Multiset G) (hT : ∀ x ∈ T, x ∈ J) (hU : ∀ x ∈ U, x ∈ J)
    (hTc : Multiset.card T = s) (hUc : Multiset.card U = s) :
    (T.map fun a => ((rep a : ℕ) : ZMod n)).sum = (U.map fun a => ((rep a : ℕ) : ZMod n)).sum ↔
      T.sum = U.sum := by
  rw [map_cast_sum, map_cast_sum]
  rcases le_total (U.map rep).sum (T.map rep).sum with h | h
  · exact core_le e lam rep hrep hJA hJ hsL hgood hT hU hTc hUc h
  · rw [eq_comm, eq_comm (a := T.sum)]
    exact core_le e lam rep hrep hJA hJ hsL hgood hU hT hUc hTc h

lemma model_exists {G : Type*} [AddCommGroup G] [DecidableEq G] (A : Finset G)
    (hA : A.Nonempty) (s : ℕ) (hs : 0 < s) (e : G →+ ℤ)
    (he : ∀ x ∈ s • A - s • A, x ≠ 0 → e x ≠ 0)
    (htf : ∀ a b : G, s • a = s • b → a = b) :
    ∃ (J : Finset G) (f : G → ZMod (2 * #(s • A - s • A))), J ⊆ A ∧ #A ≤ 2 * s * #J ∧
      IsAddFreimanIso s (J : Set G) ((J.image f : Finset _) : Set (ZMod (2 * #(s • A - s • A)))) f := by
  have hDne : (s • A - s • A).Nonempty := (hA.nsmul).sub (hA.nsmul)
  have hN : 0 < #(s • A - s • A) := hDne.card_pos
  obtain ⟨q, hq1, hqp⟩ := Nat.exists_infinite_primes
    (2 * #(s • A - s • A) + 2 * s + (s • A - s • A).sup (fun x => (e x).natAbs) + 1)
  haveI : Fact q.Prime := ⟨hqp⟩
  haveI : NeZero q := ⟨hqp.ne_zero⟩
  let S : Finset ℤ := ((s • A - s • A).filter fun x => e x ≠ 0).image e
  have hS : ∀ d ∈ S, (d : ZMod q) ≠ 0 := by
    intro d hd h0
    obtain ⟨x, hx, rfl⟩ := Finset.mem_image.mp hd
    rw [Finset.mem_filter] at hx
    have hdvd := (ZMod.intCast_zmod_eq_zero_iff_dvd (e x) q).mp h0
    have hle : (e x).natAbs ≤ (s • A - s • A).sup (fun x => (e x).natAbs) :=
      Finset.le_sup (f := fun x => (e x).natAbs) hx.1
    have hlt : (e x).natAbs < (q : ℤ).natAbs := by
      rw [Int.natAbs_natCast]
      omega
    exact hx.2 (Int.eq_zero_of_dvd_of_natAbs_lt_natAbs hdvd hlt)
  have hSN : #S ≤ #(s • A - s • A) := Finset.card_image_le.trans (Finset.card_filter_le _ _)
  have hcount : #S * (q / (2 * #(s • A - s • A)) + 1) < q := by
    have h1 : 2 * #(s • A - s • A) * (q / (2 * #(s • A - s • A))) ≤ q :=
      Nat.mul_div_le q (2 * #(s • A - s • A))
    have h2 : #S * (q / (2 * #(s • A - s • A)) + 1) ≤
        #(s • A - s • A) * (q / (2 * #(s • A - s • A)) + 1) := Nat.mul_le_mul_right _ hSN
    nlinarith
  obtain ⟨lam, hlam⟩ := exists_good (M := 2 * #(s • A - s • A)) S hS hcount
  have hgood : ∀ x ∈ s • A - s • A, x ≠ 0 →
      ¬ (2 * #(s • A - s • A)) ∣ (lam * ((e x : ℤ) : ZMod q)).val := fun x hx hx0 =>
    hlam (e x) (Finset.mem_image_of_mem _ (Finset.mem_filter.mpr ⟨hx, he x hx hx0⟩))
  have hq2s : q < 2 * s * (q / (2 * s) + 1) := Nat.lt_mul_div_succ q (by omega)
  have hsL : s * (q / (2 * s) + 1) < q := by
    have h1 : 2 * s * (q / (2 * s)) ≤ q := Nat.mul_div_le q (2 * s)
    nlinarith
  obtain ⟨c, hc⟩ := exists_big_fiber A hA (2 * s) (by omega)
    (fun a => (lam * ((e a : ℤ) : ZMod q)).val / (q / (2 * s) + 1)) (by
      intro a _
      rw [Nat.div_lt_iff_lt_mul (Nat.succ_pos _)]
      exact (ZMod.val_lt _).trans hq2s)
  let J := A.filter fun a => (lam * ((e a : ℤ) : ZMod q)).val / (q / (2 * s) + 1) = c
  have hJA : J ⊆ A := Finset.filter_subset _ _
  have hJ : ∀ a ∈ J, c * (q / (2 * s) + 1) ≤ (lam * ((e a : ℤ) : ZMod q)).val ∧
      (lam * ((e a : ℤ) : ZMod q)).val < (c + 1) * (q / (2 * s) + 1) := by
    intro a ha
    have hac := (Finset.mem_filter.mp ha).2
    constructor
    · rw [← hac]
      exact Nat.div_mul_le_self _ _
    · rw [← hac]
      have := Nat.lt_mul_div_succ ((lam * ((e a : ℤ) : ZMod q)).val)
        (show 0 < q / (2 * s) + 1 from Nat.succ_pos _)
      exact lt_of_lt_of_eq this (Nat.mul_comm _ _)
  have key := core (n := 2 * #(s • A - s • A)) e lam (fun a => (lam * ((e a : ℤ) : ZMod q)).val)
    (fun a => ZMod.natCast_zmod_val _) hJA hJ hsL hgood
  refine ⟨J, fun a => (((lam * ((e a : ℤ) : ZMod q)).val : ℕ) : ZMod (2 * #(s • A - s • A))),
    hJA, hc, ?_⟩
  refine ⟨⟨fun a ha => Finset.mem_coe.mpr (Finset.mem_image_of_mem _ (Finset.mem_coe.mp ha)),
    ?_, fun b hb => ?_⟩, ?_⟩
  · intro a ha b hb hab
    have h := (key (Multiset.replicate s a) (Multiset.replicate s b)
      (fun x hx => by rw [Multiset.eq_of_mem_replicate hx]; exact ha)
      (fun x hx => by rw [Multiset.eq_of_mem_replicate hx]; exact hb)
      (Multiset.card_replicate _ _) (Multiset.card_replicate _ _)).mp (by
        simp only [Multiset.map_replicate, Multiset.sum_replicate]
        exact congrArg (fun z => s • z) hab)
    simp only [Multiset.sum_replicate] at h
    exact htf a b h
  · obtain ⟨a, ha, rfl⟩ := Finset.mem_image.mp (Finset.mem_coe.mp hb)
    exact ⟨a, Finset.mem_coe.mpr ha, rfl⟩
  · intro T U hT hU hTc hUc
    exact key T U (fun x hx => hT hx) (fun x hx => hU hx) hTc hUc

lemma pi_nsmul_inj {r s : ℕ} (hs : 0 < s) (a b : Fin r → ℤ) (h : s • a = s • b) : a = b := by
  funext i
  have hi := congrFun h i
  simp only [Pi.smul_apply, nsmul_eq_mul] at hi
  exact mul_left_cancel₀ (by exact_mod_cast hs.ne') hi

end RuzsaModelSJU

open scoped Pointwise Finset in
theorem cyclic_model :
    ∀ (r s : ℕ) (A : Finset (Fin r → ℤ)), A.Nonempty → 0 < s →
    ∃ (n : ℕ+) (J : Finset (Fin r → ℤ)) (f : (Fin r → ℤ) → ZMod n),
      J ⊆ A ∧ A.card ≤ 2*s*J.card ∧ IsAddFreimanIso s J (J.image f) f ∧
      (n : ℝ) ≤ 2*((A-A).card/(A.card : ℝ))^(2*s)*A.card := by
  intro r s A hA hs
  obtain ⟨e, he⟩ := RuzsaModelSJU.exists_sep (s • A - s • A)
  obtain ⟨J, f, hJA, hJ, hiso⟩ := RuzsaModelSJU.model_exists A hA s hs e he
    (RuzsaModelSJU.pi_nsmul_inj hs)
  have hN : 0 < #(s • A - s • A) := ((hA.nsmul).sub (hA.nsmul)).card_pos
  refine ⟨⟨2 * #(s • A - s • A), by omega⟩, J, f, hJA, hJ, hiso, ?_⟩
  have hP := Finset.pluennecke_ruzsa_inequality_nsmul_sub_nsmul_sub hA A s s
  have h2 : ((#(s • A - s • A) : ℚ≥0) : ℝ) ≤
      ((((#(A - A) : ℚ≥0) / #A) ^ (s + s) * #A : ℚ≥0) : ℝ) := by
    exact_mod_cast hP
  push_cast at h2
  have hk : 2 * s = s + s := two_mul s
  rw [hk]
  show ((2 * #(s • A - s • A) : ℕ) : ℝ) ≤ _
  push_cast
  linarith

/- A bounded basis obtained from linearly independent vectors in a lattice.
Reuses the argument of Erdos142.erdos_142.variants.lower.R3.H2.R1.H2.R1.H1.R1.H1.R1.H1.R1.H1.R1.H2.R1.H2.R1.H2.R1.H2.R1.H2.R1.H2.R1.H2.R1.H2.R1.H2.R1.H1. -/

namespace LatticeExtraction

section
namespace OAI

section

namespace Erdos3.IntegerBasisReduction.SaturatedFlag

open Function Set Submodule
open Module

variable {M : Type*} [AddCommGroup M]

def IsSaturated (P : Submodule ℤ M) : Prop :=
  ∀ (a : ℤ) (x : M), a ≠ 0 → a • x ∈ P → x ∈ P

theorem IsSaturated.comap_subtype {P O : Submodule ℤ M}
    (hP : IsSaturated P) (_hPO : P ≤ O) :
    IsSaturated (P.comap O.subtype) := by
  intro a x ha hx
  change (a • (x : M)) ∈ P at hx
  change (x : M) ∈ P
  exact hP a x ha hx

def realEmbed (d : ℕ) : (Fin d → ℤ) →ₗ[ℤ] (Fin d → ℝ) where
  toFun x i := (x i : ℝ)
  map_add' x y := by
    ext i
    simp
  map_smul' a x := by
    ext i
    simp

theorem realEmbed_zsmul {d : ℕ} (a : ℤ) (x : Fin d → ℤ) :
    realEmbed d (a • x) = (a : ℝ) • realEmbed d x := by
  ext i
  simp [realEmbed]

def realPrefixLattice {d n : ℕ} (x : Fin n → (Fin d → ℤ)) (i : Fin n) :
    Submodule ℤ (Fin d → ℤ) :=
  ((Submodule.span ℝ (realEmbed d '' (x '' Set.Iic i))).restrictScalars ℤ).comap
    (realEmbed d)

@[simp] theorem mem_realPrefixLattice {d n : ℕ}
    {x : Fin n → (Fin d → ℤ)} {i : Fin n} {z : Fin d → ℤ} :
    z ∈ realPrefixLattice x i ↔
      realEmbed d z ∈
        Submodule.span ℝ (realEmbed d '' (x '' Set.Iic i)) :=
  Iff.rfl

theorem isSaturated_realPrefixLattice {d n : ℕ}
    (x : Fin n → (Fin d → ℤ)) (i : Fin n) :
    IsSaturated (realPrefixLattice x i) := by
  intro a z ha hz
  rw [mem_realPrefixLattice] at hz ⊢
  have haz : (a : ℝ) • realEmbed d z ∈
      Submodule.span ℝ (realEmbed d '' (x '' Set.Iic i)) := by
    rw [← realEmbed_zsmul]
    exact hz
  have hinv :=
    (Submodule.span ℝ (realEmbed d '' (x '' Set.Iic i))).smul_mem
      (a : ℝ)⁻¹ haz
  simpa [smul_smul, ha] using hinv

theorem monotone_realPrefixLattice {d n : ℕ}
    (x : Fin n → (Fin d → ℤ)) : Monotone (realPrefixLattice x) := by
  intro i j hij z hz
  rw [mem_realPrefixLattice] at hz ⊢
  apply Submodule.span_mono (Set.image_mono (Set.image_mono ?_)) hz
  intro k hk
  exact hk.trans hij

theorem self_mem_realPrefixLattice {d n : ℕ}
    (x : Fin n → (Fin d → ℤ)) (i : Fin n) :
    x i ∈ realPrefixLattice x i := by
  rw [mem_realPrefixLattice]
  apply Submodule.subset_span
  exact ⟨x i, ⟨i, Set.mem_Iic.mpr le_rfl, rfl⟩, rfl⟩

section Smith

variable {ι : Type*} [Finite ι]

omit [Finite ι] in

theorem smithVector_mem_of_isSaturated (_b : Basis ι ℤ M)
    (P : Submodule ℤ M) (hP : IsSaturated P) {n : ℕ}
    (snf : Basis.SmithNormalForm P ι n) (i : Fin n) :
    snf.bM (snf.f i) ∈ P := by
  classical
  have hai : snf.a i ≠ 0 := by
    intro hai
    apply (snf.bN.ne_zero i)
    apply Subtype.ext
    simp [snf.snf i, hai]
  exact hP (snf.a i) (snf.bM (snf.f i)) hai <| by
    simpa [snf.snf i] using (snf.bN i).property

theorem exists_isCompl_of_isSaturated (b : Basis ι ℤ M)
    (P : Submodule ℤ M) (hP : IsSaturated P) :
    ∃ Q : Submodule ℤ M, IsCompl P Q := by
  classical
  let snf := P.smithNormalForm b
  let selected : Set ι := Set.range snf.2.f
  let Q : Submodule ℤ M :=
    Submodule.span ℤ (snf.2.bM '' selectedᶜ)
  have hselected :
      P = Submodule.span ℤ (snf.2.bM '' selected) := by
    apply le_antisymm
    · intro x hx
      let xp : P := ⟨x, hx⟩
      have hxp : xp ∈ Submodule.span ℤ (Set.range snf.2.bN) := by
        rw [snf.2.bN.span_eq]
        exact Submodule.mem_top
      exact Submodule.span_induction (R := ℤ) (s := Set.range snf.2.bN)
        (p := fun y _ ↦ (y : M) ∈
          Submodule.span ℤ (snf.2.bM '' selected))
        (fun y hy ↦ by
          obtain ⟨i, rfl⟩ := hy
          rw [snf.2.snf i]
          apply Submodule.smul_mem
          apply Submodule.subset_span
          exact ⟨snf.2.f i, ⟨i, rfl⟩, rfl⟩)
        (Submodule.zero_mem _)
        (fun _ _ _ _ hy hz ↦ Submodule.add_mem _ hy hz)
        (fun a _ _ hy ↦ Submodule.smul_mem _ a hy)
        hxp
    · refine Submodule.span_le.mpr ?_
      rintro _ ⟨j, ⟨i, rfl⟩, rfl⟩
      exact smithVector_mem_of_isSaturated b P hP snf.2 i
  refine ⟨Q, ?_⟩
  rw [hselected]
  exact snf.2.bM.linearIndependent.isCompl_span_image
    snf.2.bM.span_eq (isCompl_compl)

theorem span_image_inl_eq_of_span_comap_eq
    {P R : Submodule ℤ M} (hRP : R ≤ P)
    {κ μ : Type*} (bP : Basis κ ℤ P) (bM : Basis (κ ⊕ μ) ℤ M)
    (hext : ∀ i, bM (Sum.inl i) = (bP i : M)) (s : Set κ)
    (hspan : R.comap P.subtype = Submodule.span ℤ (bP '' s)) :
    R = Submodule.span ℤ (bM '' (Sum.inl '' s)) := by
  have himage : P.subtype '' (bP '' s) = bM '' (Sum.inl '' s) := by
    ext x
    constructor
    · rintro ⟨_, ⟨i, hi, rfl⟩, rfl⟩
      exact ⟨Sum.inl i, ⟨i, hi, rfl⟩, hext i⟩
    · rintro ⟨_, ⟨i, hi, rfl⟩, rfl⟩
      exact ⟨bP i, ⟨i, hi, rfl⟩, (hext i).symm⟩
  calc
    R = (R.comap P.subtype).map P.subtype :=
      (Submodule.map_comap_eq_self (by
        simpa [Submodule.range_subtype] using hRP)).symm
    _ = (Submodule.span ℤ (bP '' s)).map P.subtype := by rw [hspan]
    _ = Submodule.span ℤ (P.subtype '' (bP '' s)) := by
      rw [Submodule.map_span]
    _ = Submodule.span ℤ (bM '' (Sum.inl '' s)) := by rw [himage]

theorem span_range_inl_prod_eq {P Q : Submodule ℤ M} (hPQ : IsCompl P Q)
    {κ μ : Type*}
    (bP : Basis κ ℤ P) (bQ : Basis μ ℤ Q) :
    let bM := (bP.prod bQ).map (P.prodEquivOfIsCompl Q hPQ)
    P = Submodule.span ℤ (bM '' Set.range Sum.inl) := by
  classical
  let bM := (bP.prod bQ).map (P.prodEquivOfIsCompl Q hPQ)
  apply le_antisymm
  · intro x hx
    let xp : P := ⟨x, hx⟩
    have hxp : xp ∈ Submodule.span ℤ (Set.range bP) := by
      rw [bP.span_eq]
      exact Submodule.mem_top
    exact Submodule.span_induction (R := ℤ) (s := Set.range bP)
      (p := fun y _ ↦ (y : M) ∈
        Submodule.span ℤ (bM '' Set.range Sum.inl))
      (fun y hy ↦ by
        obtain ⟨i, rfl⟩ := hy
        apply Submodule.subset_span
        refine ⟨Sum.inl i, ⟨i, rfl⟩, ?_⟩
        simp [bM])
      (Submodule.zero_mem _)
      (fun _ _ _ _ hy hz ↦ Submodule.add_mem _ hy hz)
      (fun a _ _ hy ↦ Submodule.smul_mem _ a hy)
      hxp
  · refine Submodule.span_le.mpr ?_
    rintro _ ⟨_, ⟨i, rfl⟩, rfl⟩
    simp

end Smith

universe u

theorem exists_basis_with_nested_supports_of_saturated_flag (n : ℕ) :
    ∀ {N : Type u} [AddCommGroup N] {ι : Type} [Finite ι],
      (b₀ : Basis ι ℤ N) →
      (P : Fin n → Submodule ℤ N) →
      (∀ i, IsSaturated (P i)) → Antitone P →
      ∃ (κ : Type) (_ : Fintype κ) (b : Basis κ ℤ N)
        (s : Fin n → Set κ), Antitone s ∧
          ∀ i, P i = Submodule.span ℤ (b '' s i) := by
  induction n with
  | zero =>
      intro N _ ι _ b₀ P _ _
      classical
      let := Fintype.ofFinite ι
      let b : Basis (Fin (Fintype.card ι)) ℤ N :=
        b₀.reindex (Fintype.equivFin ι)
      let s : Fin 0 → Set (Fin (Fintype.card ι)) := Fin.elim0
      exact ⟨Fin (Fintype.card ι), inferInstance, b, s,
        fun i ↦ Fin.elim0 i, fun i ↦ Fin.elim0 i⟩
  | succ n ih =>
      intro N _ ι _ b₀ P hsat hanti
      classical
      let P₀ : Submodule ℤ N := P 0
      obtain ⟨p, bP₀⟩ := Submodule.basisOfPid b₀ P₀
      let tail : Fin n → Submodule ℤ P₀ :=
        fun i ↦ (P i.succ).comap P₀.subtype
      have htail_sat : ∀ i, IsSaturated (tail i) := by
        intro i
        apply (hsat i.succ).comap_subtype
        exact hanti (Fin.zero_le i.succ)
      have htail_anti : Antitone tail := by
        intro i j hij
        apply Submodule.comap_mono
        exact hanti (by simpa using hij)
      obtain ⟨κ, instκ, bP, sP, hsPanti, hbP⟩ :=
        ih (N := P₀) (ι := Fin p) bP₀ tail htail_sat htail_anti
      let : Fintype κ := instκ
      obtain ⟨Q, hP₀Q⟩ :=
        exists_isCompl_of_isSaturated b₀ P₀ (hsat 0)
      obtain ⟨m, bQ⟩ := Submodule.basisOfPid b₀ Q
      let e : (P₀ × Q) ≃ₗ[ℤ] N := P₀.prodEquivOfIsCompl Q hP₀Q
      let b : Basis (κ ⊕ Fin m) ℤ N := (bP.prod bQ).map e
      let s : Fin (n + 1) → Set (κ ⊕ Fin m) :=
        fun i ↦ Fin.cases (Set.range Sum.inl)
          (fun j ↦ Sum.inl '' sP j) i
      refine ⟨κ ⊕ Fin m, inferInstance, b, s, ?_, ?_⟩
      · intro i j hij
        obtain rfl | ⟨i', rfl⟩ := i.eq_zero_or_eq_succ
        · obtain rfl | ⟨j', rfl⟩ := j.eq_zero_or_eq_succ
          · exact fun _ hx ↦ hx
          · rintro x ⟨k, hk, rfl⟩
            exact Set.mem_range.mpr ⟨k, rfl⟩
        · obtain rfl | ⟨j', rfl⟩ := j.eq_zero_or_eq_succ
          · exact False.elim ((not_le_of_gt (Fin.succ_pos i')) hij)
          · exact Set.image_mono (hsPanti (by simpa using hij))
      · intro i
        refine Fin.cases ?_ (fun j ↦ ?_) i
        · exact span_range_inl_prod_eq hP₀Q bP bQ
        · apply span_image_inl_eq_of_span_comap_eq
            (P := P₀) (R := P j.succ) (hanti (Fin.zero_le j.succ))
            bP b (fun k ↦ by simp [b, e]) (sP j)
          simpa [tail, P₀] using hbP j

theorem exists_basis_with_nested_supports_of_monotone_saturated_flag
    (n : ℕ) {N : Type u} [AddCommGroup N] {ι : Type} [Finite ι]
    (b₀ : Basis ι ℤ N) (P : Fin n → Submodule ℤ N)
    (hsat : ∀ i, IsSaturated (P i)) (hmono : Monotone P) :
    ∃ (κ : Type) (_ : Fintype κ) (b : Basis κ ℤ N)
      (s : Fin n → Set κ), Monotone s ∧
        ∀ i, P i = Submodule.span ℤ (b '' s i) := by
  let Prev : Fin n → Submodule ℤ N := fun i ↦ P i.rev
  have hPrev : Antitone Prev := by
    intro i j hij
    exact hmono (Fin.rev_anti hij)
  obtain ⟨κ, instκ, b, t, htanti, ht⟩ :=
    exists_basis_with_nested_supports_of_saturated_flag n b₀ Prev
      (fun i ↦ hsat i.rev) hPrev
  let s : Fin n → Set κ := fun i ↦ t i.rev
  refine ⟨κ, instκ, b, s, ?_, ?_⟩
  · intro i j hij
    exact htanti (Fin.rev_anti hij)
  · intro i
    simpa [s, Prev] using ht i.rev

theorem repr_eq_zero_of_mem_span_image {N : Type*} [AddCommGroup N]
    {κ : Type*} (b : Basis κ ℤ N) (s : Set κ) {x : N}
    (hx : x ∈ Submodule.span ℤ (b '' s)) {j : κ} (hj : j ∉ s) :
    b.repr x j = 0 := by
  have hsupp := b.repr_support_subset_of_mem_span s hx
  by_contra hne
  exact hj (hsupp (Finsupp.mem_support_iff.mpr hne))

theorem exists_basis_with_nested_supports_realPrefixLattice
    {d n : ℕ} (x : Fin n → (Fin d → ℤ)) :
    ∃ (κ : Type) (_ : Fintype κ) (b : Basis κ ℤ (Fin d → ℤ))
      (s : Fin n → Set κ), Monotone s ∧
        ∀ i, realPrefixLattice x i =
          Submodule.span ℤ (b '' s i) := by
  exact exists_basis_with_nested_supports_of_monotone_saturated_flag n
    (Pi.basisFun ℤ (Fin d)) (realPrefixLattice x)
    (isSaturated_realPrefixLattice x) (monotone_realPrefixLattice x)

theorem exists_fin_basis_with_nested_supports_realPrefixLattice
    {n : ℕ} (x : Fin n → (Fin n → ℤ)) :
    ∃ (b : Basis (Fin n) ℤ (Fin n → ℤ)) (s : Fin n → Set (Fin n)),
      Monotone s ∧
      (∀ i, realPrefixLattice x i =
        Submodule.span ℤ (b '' s i)) ∧
      ∀ i j, j ∉ s i → b.repr (x i) j = 0 := by
  classical
  obtain ⟨κ, instκ, bκ, sκ, hsmono, hs⟩ :=
    exists_basis_with_nested_supports_realPrefixLattice x
  let : Fintype κ := instκ
  let e : κ ≃ Fin n := bκ.indexEquiv (Pi.basisFun ℤ (Fin n))
  let b : Basis (Fin n) ℤ (Fin n → ℤ) := bκ.reindex e
  let s : Fin n → Set (Fin n) := fun i ↦ e '' sκ i
  have himage (i : Fin n) : b '' s i = bκ '' sκ i := by
    ext y
    constructor
    · rintro ⟨_, ⟨k, hk, rfl⟩, rfl⟩
      exact ⟨k, hk, by simp [b, e]⟩
    · rintro ⟨k, hk, rfl⟩
      exact ⟨e k, ⟨k, hk, rfl⟩, by simp [b, e]⟩
  have hspan (i : Fin n) : realPrefixLattice x i =
      Submodule.span ℤ (b '' s i) := by
    rw [himage]
    exact hs i
  refine ⟨b, s, ?_, hspan, ?_⟩
  · intro i j hij
    exact Set.image_mono (hsmono hij)
  · intro i j hj
    apply repr_eq_zero_of_mem_span_image b (s i)
    · rw [← hspan i]
      exact self_mem_realPrefixLattice x i
    · exact hj

theorem exists_prefix_adapted_basis_realPrefixLattice
    {n : ℕ} (x : Fin n → (Fin n → ℤ))
    (hli : LinearIndependent ℝ (fun i ↦ realEmbed n (x i))) :
    ∃ b : Basis (Fin n) ℤ (Fin n → ℤ),
      (∀ i, realPrefixLattice x i =
        Submodule.span ℤ (b '' Set.Iic i)) ∧
      (∀ i j, i < j → b.repr (x i) j = 0) ∧
      ∀ i, b.repr (x i) i ≠ 0 := by
  classical
  obtain ⟨b, s, hsmono, hspan, hzero⟩ :=
    exists_fin_basis_with_nested_supports_realPrefixLattice x
  have hpivot : ∀ i : Fin n, ∃ j : Fin n,
      j ∈ s i ∧ b.repr (x i) j ≠ 0 ∧
        ∀ hi : 0 < i.val,
          j ∉ s (⟨i.val - 1, by omega⟩ : Fin n) := by
    intro i
    by_cases hi : 0 < i.val
    · let ip : Fin n := ⟨i.val - 1, by omega⟩
      have hset : Set.Iic ip = Set.Iio i := by
        ext k
        simp only [Set.mem_Iic, Set.mem_Iio, Fin.le_iff_val_le_val,
          Fin.lt_def, ip]
        omega
      have hnot : x i ∉ realPrefixLattice x ip := by
        intro hmem
        have him := (mem_realPrefixLattice.mp hmem)
        apply hli.notMem_span_image (s := Set.Iio i) (lt_irrefl i)
        simpa [Set.image_image, Function.comp_def, hset] using him
      have hnotspan : x i ∉ Submodule.span ℤ (b '' s ip) := by
        rw [← hspan ip]
        exact hnot
      have hnsub : ¬ ((b.repr (x i)).support : Set (Fin n)) ⊆ s ip := by
        simpa [b.mem_span_image] using hnotspan
      obtain ⟨j, hjmem, hjnot⟩ := Set.not_subset.mp hnsub
      have hjne : b.repr (x i) j ≠ 0 := Finsupp.mem_support_iff.mp hjmem
      have hjcur : j ∈ s i := by
        by_contra hj
        exact hjne (hzero i j hj)
      refine ⟨j, hjcur, hjne, ?_⟩
      intro _hi
      simpa [ip] using hjnot
    · have hxne : x i ≠ 0 := by
        intro hx
        apply hli.ne_zero i
        simp [hx]
      have hrepr : b.repr (x i) ≠ 0 := by
        intro hr
        apply hxne
        apply b.repr.injective
        simpa using hr
      obtain ⟨j, hjmem⟩ := Finsupp.support_nonempty_iff.mpr hrepr
      have hjne : b.repr (x i) j ≠ 0 := Finsupp.mem_support_iff.mp hjmem
      have hjcur : j ∈ s i := by
        by_contra hj
        exact hjne (hzero i j hj)
      exact ⟨j, hjcur, hjne, fun h ↦ (hi h).elim⟩
  choose p hp_mem hp_ne hp_prev using hpivot
  have hp_injective : Function.Injective p := by
    intro i j hpij
    by_contra hij
    rcases lt_or_gt_of_ne hij with hijlt | hjilt
    · have hjpos : 0 < j.val := lt_of_le_of_lt (Nat.zero_le _) hijlt
      let jp : Fin n := ⟨j.val - 1, by omega⟩
      have hijp : i ≤ jp := by
        apply Fin.le_iff_val_le_val.mpr
        change i.val ≤ j.val - 1
        omega
      have hpimem : p i ∈ s jp := hsmono hijp (hp_mem i)
      have hpjnot : p j ∉ s jp := by
        simpa [jp] using hp_prev j hjpos
      exact hpjnot (hpij ▸ hpimem)
    · have hipos : 0 < i.val := lt_of_le_of_lt (Nat.zero_le _) hjilt
      let ip : Fin n := ⟨i.val - 1, by omega⟩
      have hjip : j ≤ ip := by
        apply Fin.le_iff_val_le_val.mpr
        change j.val ≤ i.val - 1
        omega
      have hpjmem : p j ∈ s ip := hsmono hjip (hp_mem j)
      have hpinot : p i ∉ s ip := by
        simpa [ip] using hp_prev i hipos
      exact hpinot (hpij.symm ▸ hpjmem)
  have hp_bijective : Function.Bijective p :=
    (Fintype.bijective_iff_injective_and_card p).mpr
      ⟨hp_injective, rfl⟩
  let ep : Fin n ≃ Fin n := Equiv.ofBijective p hp_bijective
  have hs_eq (i : Fin n) : p '' Set.Iic i = s i := by
    apply Set.Subset.antisymm
    · rintro _ ⟨k, hk, rfl⟩
      exact hsmono (Set.mem_Iic.mp hk) (hp_mem k)
    · intro q hq
      obtain ⟨k, rfl⟩ := hp_bijective.2 q
      refine ⟨k, ?_, rfl⟩
      apply Set.mem_Iic.mpr
      by_contra hki
      have hik : i < k := lt_of_not_ge hki
      have hkpos : 0 < k.val := lt_of_le_of_lt (Nat.zero_le _) hik
      let kp : Fin n := ⟨k.val - 1, by omega⟩
      have hikp : i ≤ kp := by
        apply Fin.le_iff_val_le_val.mpr
        change i.val ≤ k.val - 1
        omega
      exact (hp_prev k hkpos) (hsmono hikp hq)
  let b' : Basis (Fin n) ℤ (Fin n → ℤ) := b.reindex ep.symm
  have hbimage (i : Fin n) : b' '' Set.Iic i = b '' s i := by
    rw [← hs_eq i]
    ext y
    constructor
    · rintro ⟨k, hk, rfl⟩
      exact ⟨p k, ⟨k, hk, rfl⟩, by simp [b', ep]⟩
    · rintro ⟨_, ⟨k, hk, rfl⟩, rfl⟩
      exact ⟨k, hk, by simp [b', ep]⟩
  have hspan' (i : Fin n) : realPrefixLattice x i =
      Submodule.span ℤ (b' '' Set.Iic i) := by
    rw [hbimage]
    exact hspan i
  refine ⟨b', hspan', ?_, ?_⟩
  · intro i j hij
    apply repr_eq_zero_of_mem_span_image b' (Set.Iic i)
    · rw [← hspan' i]
      exact self_mem_realPrefixLattice x i
    · exact fun hj ↦ (not_le_of_gt hij) (Set.mem_Iic.mp hj)
  · intro i
    simpa [b', ep] using hp_ne i

end Erdos3.IntegerBasisReduction.SaturatedFlag
end
end OAI
end
end LatticeExtraction
namespace LatticeExtraction.OAI
namespace Erdos3

open Module Finset
open IntegerBasisReduction.SaturatedFlag

theorem exists_integral_basis_bounded_expansion
    {n : ℕ} (x : Fin n → (Fin n → ℤ))
    (hli : LinearIndependent ℝ (fun i => realEmbed n (x i))) :
    ∃ (b : Basis (Fin n) ℤ (Fin n → ℤ)) (a : Fin n → Fin n → ℝ),
      (∀ i j, |a i j| ≤ 1) ∧ ∀ i, realEmbed n (b i) = ∑ j, a i j • realEmbed n (x j) := by
  classical
  obtain ⟨b, hbspan, htri, hbdiag⟩ := exists_prefix_adapted_basis_realPrefixLattice x hli
  let V := basisOfLinearIndependentOfCardEqFinrank' _ hli
    (Module.finrank_eq_card_basis (Pi.basisFun ℝ (Fin n))).symm
  have hV (i : Fin n) : V i = realEmbed n (x i) := by simp [V]
  let c (i j : Fin n) : ℝ := V.repr (realEmbed n (b i)) j
  have hcAbove (i j : Fin n) (hij : i < j) : c i j = 0 := by
    have hm : b i ∈ realPrefixLattice x i := by
      rw [hbspan]
      exact Submodule.subset_span ⟨i, Set.mem_Iic.mpr le_rfl, rfl⟩
    have hm' : realEmbed n (b i) ∈ Submodule.span ℝ (V '' Set.Iic i) := by
      simpa only [Set.image_image, Function.comp_def, hV] using mem_realPrefixLattice.mp hm
    by_contra hn
    exact (not_le_of_gt hij)
      (V.repr_support_subset_of_mem_span _ hm' (Finsupp.mem_support_iff.mpr hn))
  have hcDiag (i : Fin n) : |c i i| ≤ 1 := by
    have hs : (∑ j, (b.repr (x i) j : ℝ) • realEmbed n (b j)) = realEmbed n (x i) := by
      simpa only [map_sum, realEmbed_zsmul] using congrArg (realEmbed n) (b.sum_repr (x i))
    have hc := congrArg (fun u => V.repr u i) hs
    simp only [map_sum, map_smul, Finsupp.finsetSum_apply, Finsupp.smul_apply, smul_eq_mul,
      ← hV, Basis.repr_self, Finsupp.single_eq_same] at hc
    have hprod : (b.repr (x i) i : ℝ) * c i i = 1 := by
      change ∑ j, (b.repr (x i) j : ℝ) * c j i = 1 at hc
      rw [Finset.sum_eq_single i (fun j _ hji => ?_) (by simp)] at hc
      · exact hc
      · rcases lt_or_gt_of_ne hji with hj | hj
        · rw [hcAbove j i hj, mul_zero]
        · rw [htri i j hj, Int.cast_zero, zero_mul]
    have h1 : (1 : ℝ) ≤ |(b.repr (x i) i : ℝ)| := by
      exact_mod_cast Int.one_le_abs (hbdiag i)
    have hab := congrArg abs hprod
    rw [abs_mul, abs_one] at hab
    calc
      |c i i| ≤ |(b.repr (x i) i : ℝ)| * |c i i| := le_mul_of_one_le_left (abs_nonneg _) h1
      _ = 1 := hab
  let t (i j : Fin n) : ℤ := if j < i then ⌊c i j⌋ else 0
  let u (i : Fin n) : Fin n → ℤ := b i - ∑ j, t i j • x j
  let A : Matrix (Fin n) (Fin n) ℤ := Matrix.of (fun j i => b.repr (u i) j)
  have hA (i j : Fin n) (hij : i ≤ j) :
      A j i = if i = j then 1 else 0 := by
    have hz (k : Fin n) : t i k * b.repr (x k) j = 0 := by
      by_cases hk : k < i
      · rw [htri k j (hk.trans_le hij), mul_zero]
      · simp [t, hk]
    simp only [A, Matrix.of_apply, u, map_sub, map_sum, map_smul, Finsupp.sub_apply,
      Finsupp.finsetSum_apply, Finsupp.smul_apply, smul_eq_mul, Basis.repr_self, Finsupp.single_apply]
    rw [Finset.sum_eq_zero (fun k _ => hz k), sub_zero]
  have hupper : A.IsUpperTriangular := by
    intro i j hji
    change j < i at hji
    rw [hA j i hji.le, if_neg hji.ne]
  have hdet : IsUnit A.det := by
    rw [Matrix.det_of_isUpperTriangular hupper]
    exact IsUnit.prod_univ_iff.mpr fun i => by simp [hA i i le_rfl]
  let b' := b.map (A.toLinearEquiv b hdet)
  have hb' (i : Fin n) : b' i = u i := by
    simpa [b', Matrix.toLinearEquiv_apply, Matrix.toLin_self, A] using b.sum_repr (u i)
  have hrepr (i j : Fin n) : V.repr (realEmbed n (u i)) j = c i j - (t i j : ℝ) := by
    have hs : (∑ k, (t i k : ℝ) • realEmbed n (x k)) = realEmbed n (∑ k, t i k • x k) := by
      simp only [map_sum, realEmbed_zsmul]
    simp only [u, map_sub]
    rw [← hs]
    simp [map_sum, map_smul, ← hV, c, Finsupp.single_apply, Finset.sum_ite_eq']
  refine ⟨b', fun i j => c i j - (t i j : ℝ), ?_, fun i => ?_⟩
  · intro i j
    rcases lt_trichotomy j i with hj | he | hj
    · simp only [t, if_pos hj]
      exact abs_le.mpr ⟨by linarith [Int.floor_le (c i j)],
        by linarith [Int.lt_floor_add_one (c i j)]⟩
    · subst j
      simpa [t] using hcDiag i
    · simp [t, not_lt_of_gt hj, hcAbove i j hj]
  · simpa only [hb', hrepr, hV] using (V.sum_repr (realEmbed n (u i))).symm

end Erdos3

namespace Erdos3
open Module IntegerBasisReduction.SaturatedFlag
theorem exists_lattice_basis_bounded_expansion
    {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    (Λ : Submodule ℤ E) [DiscreteTopology Λ] [IsZLattice ℝ Λ]
    {n : ℕ} (b₀ : Basis (Fin n) ℤ Λ) (v : Fin n → E)
    (hv : ∀ i, v i ∈ Λ) (hli : LinearIndependent ℝ v) :
    ∃ (b : Basis (Fin n) ℤ Λ) (a : Fin n → Fin n → ℝ),
      (∀ i j, |a i j| ≤ 1) ∧ ∀ i, (b i : E) = ∑ j, a i j • v j := by
  classical
  let B := (b₀.ofZLatticeBasis ℝ Λ).equivFun
  let w : Fin n → Λ := fun i => ⟨v i, hv i⟩
  let x : Fin n → (Fin n → ℤ) := fun i => b₀.equivFun (w i)
  have hcoord (i) : realEmbed n (x i) = B (v i) := by
    ext j
    change (b₀.repr (w i) j : ℝ) = (b₀.ofZLatticeBasis ℝ Λ).repr (w i : E) j
    rw [Basis.ofZLatticeBasis_repr_apply]
  have hxi : LinearIndependent ℝ (fun i => realEmbed n (x i)) := by
    simpa only [hcoord, Function.comp_def, LinearEquiv.coe_coe] using
      hli.map_injOn B.toLinearMap B.injective.injOn
  obtain ⟨c, a, ha, hred⟩ := exists_integral_basis_bounded_expansion x hxi
  let b := c.map b₀.equivFun.symm
  have hcast (z : Fin n → ℤ) :
      B.symm (realEmbed n z) = (b₀.equivFun.symm z : E) := by
    apply B.injective
    ext j
    rw [LinearEquiv.apply_symm_apply]
    change (z j : ℝ) = (b₀.ofZLatticeBasis ℝ Λ).repr (b₀.equivFun.symm z : E) j
    rw [Basis.ofZLatticeBasis_repr_apply]
    exact (congrArg (fun q : ℤ => (q : ℝ))
      (congrFun (b₀.equivFun.apply_symm_apply z) j)).symm
  refine ⟨b, a, ha, ?_⟩
  intro i
  have h := congrArg B.symm (hred i)
  rw [map_sum] at h
  simp only [map_smul, hcoord, LinearEquiv.symm_apply_apply] at h
  rw [hcast] at h
  exact h

theorem exists_lattice_basis_coordinate_bound
    {ι : Type} [Fintype ι] (Λ : Submodule ℤ (ι → ℝ))
    [DiscreteTopology Λ] [IsZLattice ℝ Λ]
    {n : ℕ} (b₀ : Basis (Fin n) ℤ Λ) (v : Fin n → ι → ℝ)
    (hv : ∀ i, v i ∈ Λ) (hli : LinearIndependent ℝ v)
    (R : ι → ℝ) (hbound : ∀ i j, |v i j| ≤ R j) :
    ∃ b : Basis (Fin n) ℤ Λ, ∀ i j, |(b i : ι → ℝ) j| ≤ (n : ℝ) * R j := by
  obtain ⟨b, a, ha, he⟩ := exists_lattice_basis_bounded_expansion Λ b₀ v hv hli
  refine ⟨b, ?_⟩
  intro i j
  rw [he]
  simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul]
  calc
    |∑ k, a i k * v k j| ≤ ∑ k, |a i k * v k j| := Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ _k : Fin n, R j := by
      apply Finset.sum_le_sum
      intro k _
      rw [abs_mul]
      have h := mul_le_mul_of_nonneg_right (ha i k) (abs_nonneg (v k j))
      have h' : |a i k| * |v k j| ≤ |v k j| := by simpa only [one_mul] using h
      exact h'.trans (hbound k j)
    _ = (n : ℝ) * R j := by simp

end Erdos3
end LatticeExtraction.OAI

/- Derivative spectra, cyclic modeling, and local integration of a quadratic phase.
Reuses the argument of Erdos142.erdos_142.variants.lower.R3.H2.R1.H2.R1.H1.R1.H1.R1.H1.R1.H1.R1.H2.R1.H2.R1.H2.R1.H2.R1.H2.R1.H2.R1.H2.R1.H2.R1.H2.R1.H2.R1.H2.R1.H2.R1.H1.R1.H3.R1.H2.R1.H2. -/

namespace OMA.AP4Counting

section
variable {G : Type*} [AddCommGroup G] [Fintype G]
def modulatedIndicator (H : Finset G) (φ : G → AddChar G ℂ)
    (u x : G) : ℂ := by
  classical
  exact if x ∈ H then φ x u else 0
def graphQuadEnergy (H : Finset G) (φ : G → AddChar G ℂ) : ℝ := by
  classical
  exact 𝔼 p : G × G × G,
    if p.2.1 ∈ H ∧ p.2.1 + p.1 ∈ H ∧ p.2.2 ∈ H ∧ p.2.2 + p.1 ∈ H ∧
        φ (p.2.1 + p.1) - φ p.2.1 = φ (p.2.2 + p.1) - φ p.2.2 then 1 else 0
end
section
open scoped ComplexConjugate
variable {G : Type*} [AddCommGroup G] [Fintype G]
lemma e142L21 (φ : G → AddChar G ℂ) (a b d : G) :
    (𝔼 u : G, (φ b u * conj (φ (b + a) u) * conj (φ d u) * φ (d + a) u).re) =
      if φ (b + a) - φ b = φ (d + a) - φ d then 1 else 0 := by
  classical
  let χ := φ (b + a) - φ b
  let ψ := φ (d + a) - φ d
  have hp (u : G) : φ b u * conj (φ (b + a) u) * conj (φ d u) * φ (d + a) u =
      conj (χ u) * ψ u := by
    dsimp [χ, ψ]
    simp [AddChar.sub_apply, AddChar.map_neg_eq_conj] <;> ring
  calc
    _ = (𝔼 u : G, conj (χ u) * ψ u).re := by
      rw [Complex.re_expect]
      apply Finset.expect_congr rfl
      intro u _
      exact congrArg Complex.re (hp u)
    _ = (if χ = ψ then (1 : ℂ) else 0).re := by
      have hc : (𝔼 u : G, conj (χ u) * ψ u) = if χ = ψ then 1 else 0 := by
        simpa only [RCLike.wInner_cWeight_eq_expect, RCLike.inner_apply, mul_comm]
          using AddChar.wInner_cWeight_eq_boole (R := ℂ) χ ψ
      exact congrArg Complex.re hc
    _ = if χ = ψ then (1 : ℝ) else 0 := by split_ifs <;> rfl
lemma e142L303 [DecidableEq G]
    (H : Finset G) (φ : G → AddChar G ℂ) (a b d : G) :
    (𝔼 u : G,
      (modulatedIndicator H φ u b * conj (modulatedIndicator H φ u (b + a)) *
        conj (modulatedIndicator H φ u d) * modulatedIndicator H φ u (d + a)).re) =
      if b ∈ H ∧ b + a ∈ H ∧ d ∈ H ∧ d + a ∈ H ∧
        φ (b + a) - φ b = φ (d + a) - φ d then 1 else 0 := by
  classical
  by_cases hb : b ∈ H
  · by_cases hba : b + a ∈ H
    · by_cases hd : d ∈ H
      · by_cases hda : d + a ∈ H
        · simpa only [modulatedIndicator, hb, hba, hd, hda, if_true,
            true_and] using e142L21 φ a b d
        · simp [modulatedIndicator, hda]
      · simp [modulatedIndicator, hd]
    · simp [modulatedIndicator, hba]
  · simp [modulatedIndicator, hb]
end
section
open scoped ComplexConjugate
variable {G I : Type*} [AddCommGroup G] [Fintype G] [Fintype I]
def fourierCoeff (f : G → ℂ) (χ : AddChar G ℂ) : ℂ :=
  𝔼 x : G, conj (χ x) * f x
lemma e142L189 (f : G → ℂ) (χ : AddChar G ℂ) :
    fourierCoeff f χ = ⟪(χ : G → ℂ), f⟫ₙ_[ℂ] := by
  simp only [fourierCoeff, RCLike.wInner_cWeight_eq_expect, RCLike.inner_apply, mul_comm]
lemma e142L184 (χ ψ : AddChar G ℂ) :
    fourierCoeff (fun x => ψ x) χ = if χ = ψ then 1 else 0 := by
  rw [e142L189]
  exact AddChar.wInner_cWeight_eq_boole χ ψ
lemma e142L193 (c : ℂ) (f : G → ℂ) (χ : AddChar G ℂ) :
    fourierCoeff (fun x => c * f x) χ = c * fourierCoeff f χ := by
  unfold fourierCoeff
  rw [Finset.mul_expect]
  apply Finset.expect_congr rfl
  intro x _
  ring
lemma e142L196 (f : I → G → ℂ) (χ : AddChar G ℂ) :
    fourierCoeff (fun x => ∑ i : I, f i x) χ = ∑ i : I, fourierCoeff (f i) χ := by
  simp only [fourierCoeff, Finset.mul_sum, Finset.expect_sum_comm]
lemma e142L190 (f : G → ℂ) (χ : AddChar G ℂ) :
    fourierCoeff f χ = (AddChar.complexBasis G).repr f χ := by
  classical
  let b := AddChar.complexBasis G
  have hsum : (fun x => ∑ ψ : AddChar G ℂ, b.repr f ψ * ψ x) = f := by
    funext x
    simpa only [b, Fintype.sum_apply, Pi.smul_apply, smul_eq_mul,
      AddChar.complexBasis_apply] using congrFun (b.sum_repr f) x
  calc
    fourierCoeff f χ =
        fourierCoeff (fun x => ∑ ψ : AddChar G ℂ, b.repr f ψ * ψ x) χ :=
      congrArg (fun g => fourierCoeff g χ) hsum.symm
    _ = ∑ ψ : AddChar G ℂ, b.repr f ψ * (if χ = ψ then 1 else 0) := by
      rw [e142L196]
      simp only [e142L193, e142L184]
    _ = b.repr f χ := by simp
lemma e142L201 (f : G → ℂ) (x : G) :
    (∑ χ : AddChar G ℂ, fourierCoeff f χ * χ x) = f x := by
  classical
  simpa only [e142L190, Fintype.sum_apply, Pi.smul_apply,
    smul_eq_mul, AddChar.complexBasis_apply] using
    congrFun ((AddChar.complexBasis G).sum_repr f) x
lemma e142L26 (f : G → ℂ) (g : I → G → ℂ) :
    ⟪f, (∑ i : I, g i)⟫ₙ_[ℂ] = ∑ i : I, ⟪f, g i⟫ₙ_[ℂ] := by
  simp only [RCLike.wInner_cWeight_eq_expect, RCLike.inner_apply,
    Fintype.sum_apply, Finset.sum_mul, Finset.expect_sum_comm]
lemma e142L205 (f : G → ℂ) :
    ⟪f, f⟫ₙ_[ℂ] =
      ∑ χ : AddChar G ℂ, conj (fourierCoeff f χ) * fourierCoeff f χ := by
  classical
  have hs := congrArg (fun g : G → ℂ => ⟪f, g⟫ₙ_[ℂ])
    ((AddChar.complexBasis G).sum_repr f)
  rw [e142L26] at hs
  simp only [RCLike.wInner_smul_right, smul_eq_mul,
    AddChar.complexBasis_apply, ← e142L190] at hs
  calc
    ⟪f, f⟫ₙ_[ℂ] = ∑ χ : AddChar G ℂ, fourierCoeff f χ * ⟪f, χ⟫ₙ_[ℂ] := hs.symm
    _ = ∑ χ : AddChar G ℂ, conj (fourierCoeff f χ) * fourierCoeff f χ := by
      apply Finset.sum_congr rfl
      intro χ _
      have hc : ⟪f, (χ : G → ℂ)⟫ₙ_[ℂ] = conj (fourierCoeff f χ) := by
        rw [e142L189, RCLike.conj_wInner_symm]
      rw [hc]
      ring
end
section
open scoped ComplexConjugate
variable {G : Type*} [AddCommGroup G] [Fintype G]
lemma e142L204 (f : G → ℂ) :
    (∑ χ : AddChar G ℂ, Complex.normSq (fourierCoeff f χ)) =
      𝔼 x : G, Complex.normSq (f x) := by
  have h := congrArg Complex.re (e142L205 f)
  simpa only [RCLike.wInner_cWeight_eq_expect, RCLike.inner_apply,
    Complex.mul_conj, ← Complex.normSq_eq_conj_mul_self,
    Complex.re_expect, Complex.re_sum, Complex.ofReal_re] using h.symm
lemma e142L203 (f : G → ℂ) (hf : ∀ x, ‖f x‖ ≤ 1) :
    (∑ χ : AddChar G ℂ, Complex.normSq (fourierCoeff f χ)) ≤ 1 := by
  rw [e142L204]
  have hb (x : G) : Complex.normSq (f x) ≤ 1 := by
    simpa only [Complex.normSq_eq_norm_sq, one_pow] using
      pow_le_pow_left₀ (norm_nonneg (f x)) (hf x) 2
  simpa only [Fintype.expect_const] using
    Finset.expect_le_expect (s := Finset.univ) (fun x _ => hb x)
lemma e142L46 (f : G → ℂ) :
    conj (𝔼 x : G, f x) = 𝔼 x : G, conj (f x) := by
  exact map_expect (starRingEnd ℂ) f Finset.univ
end
section
open scoped ComplexConjugate
variable {G : Type*} [AddCommGroup G] [Fintype G]
lemma e142L19 (χ : AddChar G ℂ) (x : G) :
    χ x * conj (χ x) = 1 := by
  simp only [Complex.mul_conj, Complex.normSq_eq_norm_sq, χ.norm_apply,
    one_pow, Complex.ofReal_one]
lemma e142L195 (f : G → ℂ) (a : G) (χ : AddChar G ℂ) :
    fourierCoeff (fun x => f (x + a)) χ = χ a * fourierCoeff f χ := by
  have hp (x : G) : conj (χ x) * f (x + a) =
      χ a * (conj (χ (x + a)) * f (x + a)) := by
    symm
    calc
      χ a * (conj (χ (x + a)) * f (x + a)) =
          (χ a * conj (χ a)) * (conj (χ x) * f (x + a)) := by
        rw [AddChar.map_add_eq_mul, map_mul]
        ring
      _ = conj (χ x) * f (x + a) := by rw [e142L19, one_mul]
  calc
    fourierCoeff (fun x => f (x + a)) χ =
        𝔼 x : G, χ a * (conj (χ (x + a)) * f (x + a)) :=
      Finset.expect_congr rfl (fun x _ => hp x)
    _ = χ a * (𝔼 x : G, conj (χ (x + a)) * f (x + a)) :=
      (Finset.mul_expect _ _ _).symm
    _ = χ a * fourierCoeff f χ := by
      apply congrArg (fun z : ℂ => χ a * z)
      exact Fintype.expect_equiv (Equiv.addRight a) _ _ (fun x => rfl)
def complexCorrelation (f : G → ℂ) (h : G) : ℂ :=
  𝔼 x : G, conj (f x) * f (x + h)
lemma e142L186 (f : G → ℂ) (χ : AddChar G ℂ) :
    fourierCoeff (complexCorrelation f) χ =
      conj (fourierCoeff f χ) * fourierCoeff f χ := by
  calc
    fourierCoeff (complexCorrelation f) χ =
        𝔼 h : G, 𝔼 x : G, conj (χ h) * conj (f x) * f (x + h) := by
      simp only [fourierCoeff, complexCorrelation, Finset.mul_expect, mul_assoc]
    _ = 𝔼 x : G, 𝔼 h : G, conj (f x) * (conj (χ h) * f (h + x)) := by
      rw [Finset.expect_comm]
      apply Finset.expect_congr rfl
      intro x _
      apply Finset.expect_congr rfl
      intro h _
      rw [add_comm h x]
      ring
    _ = 𝔼 x : G, conj (f x) * fourierCoeff (fun h => f (h + x)) χ := by
      simp only [fourierCoeff, Finset.mul_expect]
    _ = 𝔼 x : G, conj (f x) * (χ x * fourierCoeff f χ) := by
      simp_rw [e142L195]
    _ = (𝔼 x : G, conj (f x) * χ x) * fourierCoeff f χ := by
      rw [Finset.expect_mul]
      apply Finset.expect_congr rfl
      intro x _
      ring
    _ = conj (fourierCoeff f χ) * fourierCoeff f χ := by
      apply congrArg (fun z : ℂ => z * fourierCoeff f χ)
      rw [fourierCoeff, e142L46]
      apply Finset.expect_congr rfl
      intro x _
      simp [mul_comm]
lemma e142L187 (f : G → ℂ) (χ : AddChar G ℂ) :
    fourierCoeff (complexCorrelation f) χ = (Complex.normSq (fourierCoeff f χ) : ℂ) := by
  rw [e142L186, Complex.normSq_eq_conj_mul_self]
lemma e142L56 (f : G → ℂ) :
    (𝔼 h : G, Complex.normSq (complexCorrelation f h)) =
      ∑ χ : AddChar G ℂ, Complex.normSq (fourierCoeff f χ) ^ 2 := by
  rw [← e142L204]
  apply Finset.sum_congr rfl
  intro χ _
  rw [e142L187, Complex.normSq_ofReal, pow_two]
end
section
open scoped ComplexConjugate
variable {I : Type*} [Fintype I]
lemma e142L375 {J : Type*} [Fintype J] (f : I → J → ℝ) :
    (𝔼 p : I × J, f p.1 p.2) = 𝔼 i : I, 𝔼 j : J, f i j := by
  simpa only [Finset.univ_product_univ] using
    Finset.expect_product (Finset.univ : Finset I) (Finset.univ : Finset J)
      (fun p : I × J => f p.1 p.2)
lemma e142L52 (f : I → ℂ) :
    ‖𝔼 i : I, f i‖ ≤ 𝔼 i : I, ‖f i‖ := by
  have hn : ‖(Fintype.card I : ℂ)‖ = (Fintype.card I : ℝ) := by simp
  rw [Fintype.expect_eq_sum_div_card, Fintype.expect_eq_sum_div_card, norm_div, hn]
  exact div_le_div_of_nonneg_right (norm_sum_le _ _) (Nat.cast_nonneg _)
lemma e142L53 [Nonempty I] (w g : I → ℂ) (hw : ∀ i, ‖w i‖ ≤ 1) :
    ‖𝔼 i : I, w i * g i‖ ^ 2 ≤ 𝔼 i : I, ‖g i‖ ^ 2 := by
  have hb : ‖𝔼 i : I, w i * g i‖ ≤ 𝔼 i : I, ‖g i‖ := by
    calc
      _ ≤ 𝔼 i : I, ‖w i * g i‖ := e142L52 _
      _ ≤ 𝔼 i : I, ‖g i‖ := by
        apply Finset.expect_le_expect
        intro i _
        rw [norm_mul]
        simpa only [one_mul] using
          mul_le_mul_of_nonneg_right (hw i) (norm_nonneg (g i))
  have hcs : (𝔼 i : I, ‖g i‖) ^ 2 ≤ 𝔼 i : I, ‖g i‖ ^ 2 := by
    simpa only [one_mul, one_pow, Fintype.expect_const] using
      Finset.expect_mul_sq_le_sq_mul_sq Finset.univ (fun _ : I => (1 : ℝ))
        (fun i => ‖g i‖)
  exact (pow_le_pow_left₀ (norm_nonneg _) hb 2).trans hcs
lemma e142L376 [Nonempty I] (f : I → ℝ) :
    (𝔼 i : I, f i) ^ 2 ≤ 𝔼 i : I, f i ^ 2 := by
  simpa only [one_mul, one_pow, Fintype.expect_const] using
    Finset.expect_mul_sq_le_sq_mul_sq Finset.univ (fun _ : I => (1 : ℝ)) f
lemma e142L51 (f : I → ℂ) :
    Complex.normSq (𝔼 i : I, f i) =
      𝔼 i : I, 𝔼 j : I, (conj (f i) * f j).re := by
  have h : (Complex.normSq (𝔼 i : I, f i) : ℂ) =
      𝔼 i : I, 𝔼 j : I, conj (f i) * f j := by
    have hc : conj (𝔼 i : I, f i) = 𝔼 i : I, conj (f i) :=
      map_expect (starRingEnd ℂ) f Finset.univ
    rw [Complex.normSq_eq_conj_mul_self, hc, Fintype.expect_mul_expect]
  have hr := congrArg Complex.re h
  simpa only [Complex.ofReal_re, Complex.re_expect] using hr
end
section
open scoped ComplexConjugate
variable {G : Type*} [AddCommGroup G] [Fintype G]
lemma e142L48 (g : G → ℂ) :
    (∑ χ : AddChar G ℂ, Complex.normSq (fourierCoeff g χ) ^ 2) =
      𝔼 a : G, 𝔼 b : G, 𝔼 d : G, (g b * conj (g (b + a)) * conj (g d) * g (d + a)).re := by
  rw [← e142L56]
  unfold complexCorrelation
  simp_rw [e142L51]
  apply Finset.expect_congr rfl
  intro a _
  apply Finset.expect_congr rfl
  intro b _
  apply Finset.expect_congr rfl
  intro d _
  simp [map_mul, mul_assoc]
end
section
open scoped ComplexConjugate
variable {G : Type*} [AddCommGroup G] [Fintype G]
theorem e142L250 (H : Finset G) (φ : G → AddChar G ℂ) :
    (𝔼 u : G,
      ∑ χ : AddChar G ℂ, Complex.normSq (fourierCoeff (modulatedIndicator H φ u) χ) ^ 2) =
      graphQuadEnergy H φ := by
  classical
  simp_rw [e142L48]
  rw [Finset.expect_comm]
  have he : ∀ a : G,
      (𝔼 u : G, 𝔼 b : G, 𝔼 d : G,
        (modulatedIndicator H φ u b * conj (modulatedIndicator H φ u (b + a)) *
          conj (modulatedIndicator H φ u d) * modulatedIndicator H φ u (d + a)).re) =
      𝔼 b : G, 𝔼 d : G, 𝔼 u : G,
        (modulatedIndicator H φ u b * conj (modulatedIndicator H φ u (b + a)) *
          conj (modulatedIndicator H φ u d) * modulatedIndicator H φ u (d + a)).re := by
    intro a
    rw [Finset.expect_comm]
    apply Finset.expect_congr rfl
    intro b _
    exact Finset.expect_comm _ _ _
  simp_rw [he, e142L303]
  unfold graphQuadEnergy
  simp only [← Finset.univ_product_univ, Finset.expect_product]
end
section
open scoped ComplexConjugate
variable {G : Type*} [AddCommGroup G] [Fintype G]
def complexCrossCorrelation (f g : G → ℂ) (h : G) : ℂ :=
  𝔼 x : G, conj (f x) * g (x + h)
lemma e142L188 (f g : G → ℂ) (χ : AddChar G ℂ) :
    fourierCoeff (complexCrossCorrelation f g) χ =
      conj (fourierCoeff f χ) * fourierCoeff g χ := by
  calc
    fourierCoeff (complexCrossCorrelation f g) χ =
        𝔼 h : G, 𝔼 x : G, conj (χ h) * conj (f x) * g (x + h) := by
      simp only [fourierCoeff, complexCrossCorrelation, Finset.mul_expect, mul_assoc]
    _ = 𝔼 x : G, 𝔼 h : G, conj (f x) * (conj (χ h) * g (h + x)) := by
      rw [Finset.expect_comm]
      apply Finset.expect_congr rfl
      intro x _
      apply Finset.expect_congr rfl
      intro h _
      rw [add_comm h x]
      ring
    _ = 𝔼 x : G, conj (f x) * fourierCoeff (fun h => g (h + x)) χ := by
      simp only [fourierCoeff, Finset.mul_expect]
    _ = 𝔼 x : G, conj (f x) * (χ x * fourierCoeff g χ) := by
      simp_rw [e142L195]
    _ = (𝔼 x : G, conj (f x) * χ x) * fourierCoeff g χ := by
      rw [Finset.expect_mul]
      apply Finset.expect_congr rfl
      intro x _
      ring
    _ = conj (fourierCoeff f χ) * fourierCoeff g χ := by
      apply congrArg (fun z : ℂ => z * fourierCoeff g χ)
      rw [fourierCoeff, e142L46]
      apply Finset.expect_congr rfl
      intro x _
      simp [mul_comm]
lemma e142L59 (f g : G → ℂ) :
    (𝔼 h : G, Complex.normSq (complexCrossCorrelation f g h)) =
      ∑ χ : AddChar G ℂ,
        Complex.normSq (fourierCoeff f χ) * Complex.normSq (fourierCoeff g χ) := by
  rw [← e142L204]
  apply Finset.sum_congr rfl
  intro χ _
  rw [e142L188, Complex.normSq_mul, Complex.normSq_conj]
lemma e142L202 (f : G → ℂ) (hf : ∀ x, ‖f x‖ ≤ 1) :
    (∑ χ : AddChar G ℂ, Complex.normSq (fourierCoeff f χ) ^ 2) ≤ 1 := by
  have hmass := e142L203 f hf
  have hsingle (χ : AddChar G ℂ) : Complex.normSq (fourierCoeff f χ) ≤ 1 := by
    exact (Finset.single_le_sum (fun ψ _ => Complex.normSq_nonneg (fourierCoeff f ψ))
      (Finset.mem_univ χ)).trans hmass
  calc
    _ ≤ ∑ χ : AddChar G ℂ, Complex.normSq (fourierCoeff f χ) := by
      apply Finset.sum_le_sum
      intro χ _
      rw [pow_two]
      simpa only [one_mul] using
        mul_le_mul_of_nonneg_right (hsingle χ) (Complex.normSq_nonneg _)
    _ ≤ 1 := hmass
theorem e142L60 (f g : G → ℂ) (hf : ∀ x, ‖f x‖ ≤ 1) :
    (𝔼 h : G, Complex.normSq (complexCrossCorrelation f g h)) ^ 2 ≤
      ∑ χ : AddChar G ℂ, Complex.normSq (fourierCoeff g χ) ^ 2 := by
  rw [e142L59]
  have hcs := Finset.sum_mul_sq_le_sq_mul_sq Finset.univ
    (fun χ : AddChar G ℂ => Complex.normSq (fourierCoeff f χ))
    (fun χ : AddChar G ℂ => Complex.normSq (fourierCoeff g χ))
  have hn : 0 ≤ ∑ χ : AddChar G ℂ, Complex.normSq (fourierCoeff g χ) ^ 2 :=
    Finset.sum_nonneg (fun _ _ => sq_nonneg _)
  calc
    _ ≤ (∑ χ : AddChar G ℂ, Complex.normSq (fourierCoeff f χ) ^ 2) *
        (∑ χ : AddChar G ℂ, Complex.normSq (fourierCoeff g χ) ^ 2) := hcs
    _ ≤ 1 * (∑ χ : AddChar G ℂ, Complex.normSq (fourierCoeff g χ) ^ 2) :=
      mul_le_mul_of_nonneg_right (e142L202 f hf) hn
    _ = _ := one_mul _
end
section
open scoped ComplexConjugate
variable {G : Type*} [AddCommGroup G] [Fintype G]
def complexDifference (f : G → ℂ) (u x : G) : ℂ :=
  f x * conj (f (x - u))
lemma e142L40 (f : G → ℂ) (hf : ∀ x, ‖f x‖ ≤ 1) (u x : G) :
    ‖complexDifference f u x‖ ≤ 1 := by
  rw [complexDifference, norm_mul, Complex.norm_conj]
  simpa only [one_mul] using
    mul_le_mul (hf x) (hf (x - u)) (norm_nonneg _) (zero_le_one : (0 : ℝ) ≤ 1)
def complexDerivativeSignal (f : G → ℂ) (H : Finset G)
    (φ : G → AddChar G ℂ) : ℝ := by
  classical
  exact 𝔼 h : G, if h ∈ H then Complex.normSq
    (fourierCoeff (fun x => f x * conj (f (x + h))) (φ h)) else 0
lemma e142L39 (f : G → ℂ) (H : Finset G) (φ : G → AddChar G ℂ) :
    0 ≤ complexDerivativeSignal f H φ := by
  classical
  unfold complexDerivativeSignal
  apply Finset.expect_nonneg
  intro h _
  split_ifs
  · exact Complex.normSq_nonneg _
  · exact le_rfl
lemma e142L47 (f : G → ℂ) (h : G) (χ : AddChar G ℂ) :
    Complex.normSq (fourierCoeff (fun x => f x * conj (f (x + h))) χ) =
      𝔼 x : G, 𝔼 y : G,
        (conj (f x) * f (x + h) * f y * conj (f (y + h)) * χ (x - y)).re := by
  unfold fourierCoeff
  rw [e142L51]
  apply Finset.expect_congr rfl
  intro x _
  apply Finset.expect_congr rfl
  intro y _
  apply congrArg Complex.re
  rw [AddChar.map_sub_eq_div, div_eq_mul_inv, AddChar.inv_apply_eq_conj]
  simp [map_mul] <;> ring
lemma e142L36 (f : G → ℂ) (H : Finset G) (φ : G → AddChar G ℂ) :
    complexDerivativeSignal f H φ =
      (𝔼 u : G, 𝔼 s : G, conj (complexDifference f u s) *
        (𝔼 h : G, complexDifference f u (s + h) * modulatedIndicator H φ u h)).re := by
  classical
  let F : G → G → G → ℂ := fun h x y =>
    if h ∈ H then conj (f x) * f (x + h) * f y * conj (f (y + h)) * φ h (x - y) else 0
  have hfirst : complexDerivativeSignal f H φ = (𝔼 h : G, 𝔼 x : G, 𝔼 y : G, F h x y).re := by
    simp_rw [Complex.re_expect]
    unfold complexDerivativeSignal
    apply Finset.expect_congr rfl
    intro h _
    by_cases hh : h ∈ H
    · simpa only [F, if_pos hh] using e142L47 f h (φ h)
    · simp [F, hh]
  let e : G × G × G ≃ G × G × G :=
    { toFun := fun p => (p.2.1 - p.2.2, p.2.1, p.1)
      invFun := fun p => (p.2.2, p.2.1, p.2.1 - p.1)
      left_inv := by
        rintro ⟨h, x, y⟩
        apply Prod.ext
        · rfl
        · apply Prod.ext
          · rfl
          · dsimp
            abel
      right_inv := by
        rintro ⟨u, s, h⟩
        apply Prod.ext
        · dsimp
          abel
        · rfl }
  have hp : (𝔼 p : G × G × G, F p.1 p.2.1 p.2.2) =
      𝔼 p : G × G × G, conj (complexDifference f p.1 p.2.1) *
        (complexDifference f p.1 (p.2.1 + p.2.2) * modulatedIndicator H φ p.1 p.2.2) := by
    refine Fintype.expect_equiv e _ _ ?_
    rintro ⟨h, x, y⟩
    dsimp [e]
    by_cases hh : h ∈ H
    · simp [F, modulatedIndicator, hh, complexDifference,
        show x - (x - y) = y by abel, show x + h - (x - y) = y + h by abel] <;> ring
    · simp [F, modulatedIndicator, hh]
  have hchange : (𝔼 h : G, 𝔼 x : G, 𝔼 y : G, F h x y) =
      𝔼 u : G, 𝔼 s : G, 𝔼 h : G, conj (complexDifference f u s) *
        (complexDifference f u (s + h) * modulatedIndicator H φ u h) := by
    simpa only [← Finset.univ_product_univ, Finset.expect_product] using hp
  calc
    complexDerivativeSignal f H φ = (𝔼 h : G, 𝔼 x : G, 𝔼 y : G, F h x y).re := hfirst
    _ = (𝔼 u : G, 𝔼 s : G, 𝔼 h : G, conj (complexDifference f u s) *
        (complexDifference f u (s + h) * modulatedIndicator H φ u h)).re :=
      congrArg Complex.re hchange
    _ = _ := by simp only [Finset.mul_expect]
lemma e142L41 (f : G → ℂ) (u s : G) (g : G → ℂ) :
    (𝔼 h : G, complexDifference f u (s + h) * g h) =
      complexCrossCorrelation (fun x => conj (complexDifference f u x)) g (-s) := by
  unfold complexCrossCorrelation
  refine Fintype.expect_equiv (Equiv.addLeft s) _ _ ?_
  intro h
  change complexDifference f u (s + h) * g h =
    conj (conj (complexDifference f u (s + h))) * g (s + h + -s)
  simp [show s + h + -s = h by abel]
end
section
open scoped ComplexConjugate
variable {G : Type*} [AddCommGroup G] [Fintype G]
lemma e142L35 (f : G → ℂ) (hf : ∀ x, ‖f x‖ ≤ 1)
    (H : Finset G) (φ : G → AddChar G ℂ) :
    complexDerivativeSignal f H φ ^ 2 ≤
      𝔼 u : G, 𝔼 s : G,
        Complex.normSq (complexCrossCorrelation (fun x => conj (complexDifference f u x))
          (modulatedIndicator H φ u) s) := by
  let W : G × G → ℂ := fun p => conj (complexDifference f p.1 p.2)
  let Q : G × G → ℂ := fun p =>
    𝔼 h : G, complexDifference f p.1 (p.2 + h) * modulatedIndicator H φ p.1 h
  have he : complexDerivativeSignal f H φ = (𝔼 p : G × G, W p * Q p).re := by
    simpa only [← Finset.univ_product_univ, Finset.expect_product, W, Q]
      using e142L36 f H φ
  have hn : complexDerivativeSignal f H φ ≤ ‖𝔼 p : G × G, W p * Q p‖ := by
    rw [he]
    exact Complex.re_le_norm _
  have hW : ∀ p, ‖W p‖ ≤ 1 := by
    intro p
    simpa only [W, Complex.norm_conj] using e142L40 f hf p.1 p.2
  calc
    complexDerivativeSignal f H φ ^ 2 ≤ ‖𝔼 p : G × G, W p * Q p‖ ^ 2 :=
      pow_le_pow_left₀ (e142L39 f H φ) hn 2
    _ ≤ 𝔼 p : G × G, ‖Q p‖ ^ 2 := e142L53 W Q hW
    _ = 𝔼 u : G, 𝔼 s : G,
        Complex.normSq (complexCrossCorrelation (fun x => conj (complexDifference f u x))
          (modulatedIndicator H φ u) (-s)) := by
      simp only [← Finset.univ_product_univ, Finset.expect_product]
      apply Finset.expect_congr rfl
      intro u _
      apply Finset.expect_congr rfl
      intro s _
      change ‖𝔼 h : G, complexDifference f u (s + h) * modulatedIndicator H φ u h‖ ^ 2 = _
      rw [e142L41, Complex.normSq_eq_norm_sq]
    _ = _ := by
      apply Finset.expect_congr rfl
      intro u _
      exact Fintype.expect_equiv (Equiv.neg G) _ _ (fun s => rfl)
theorem e142L37 (f : G → ℂ) (hf : ∀ x, ‖f x‖ ≤ 1)
    (H : Finset G) (φ : G → AddChar G ℂ) :
    complexDerivativeSignal f H φ ^ 4 ≤ graphQuadEnergy H φ := by
  let Q : G → ℝ := fun u =>
    𝔼 s : G, Complex.normSq (complexCrossCorrelation (fun x => conj (complexDifference f u x))
      (modulatedIndicator H φ u) s)
  have hb : complexDerivativeSignal f H φ ^ 2 ≤ 𝔼 u : G, Q u :=
    e142L35 f hf H φ
  calc
    complexDerivativeSignal f H φ ^ 4 = (complexDerivativeSignal f H φ ^ 2) ^ 2 := by ring
    _ ≤ (𝔼 u : G, Q u) ^ 2 := pow_le_pow_left₀ (sq_nonneg _) hb 2
    _ ≤ 𝔼 u : G, Q u ^ 2 := e142L376 Q
    _ ≤ 𝔼 u : G,
        ∑ χ : AddChar G ℂ, Complex.normSq (fourierCoeff (modulatedIndicator H φ u) χ) ^ 2 := by
      apply Finset.expect_le_expect
      intro u _
      apply e142L60
      intro x
      simpa only [Complex.norm_conj] using e142L40 f hf u x
    _ = graphQuadEnergy H φ := e142L250 H φ
theorem e142L38 (f : G → ℂ) (hf : ∀ x, ‖f x‖ ≤ 1)
    (H : Finset G) (φ : G → AddChar G ℂ) (α : ℝ) (hα : 0 ≤ α)
    (hs : α ≤ complexDerivativeSignal f H φ) :
    α ^ 4 ≤ graphQuadEnergy H φ :=
  (pow_le_pow_left₀ hα hs 4).trans (e142L37 f hf H φ)
end
section
variable {K : Type*} [Field K] [Fintype K]
def indicator (S : Finset K) (x : K) : ℝ := by
  classical
  exact if x ∈ S then 1 else 0
def density (S : Finset K) : ℝ := 𝔼 x : K, indicator S x
end
section
open scoped ComplexConjugate
variable {G : Type*} [AddCommGroup G] [Fintype G]
theorem e142L137 (f : G → ℂ) (hf : ∀ x, ‖f x‖ ≤ 1) (α : ℝ)
    (hE : α ≤ 𝔼 h : G, Complex.normSq (complexCorrelation f h)) :
    ∃ χ : AddChar G ℂ, α ≤ Complex.normSq (fourierCoeff f χ) := by
  classical
  obtain ⟨χ, _, hmax⟩ := Finset.exists_max_image Finset.univ
    (fun ψ : AddChar G ℂ => Complex.normSq (fourierCoeff f ψ)) Finset.univ_nonempty
  have hmass := e142L203 f hf
  have hb : (∑ ψ : AddChar G ℂ, Complex.normSq (fourierCoeff f ψ) ^ 2) ≤
      Complex.normSq (fourierCoeff f χ) := by
    calc
      _ ≤ ∑ ψ : AddChar G ℂ,
          Complex.normSq (fourierCoeff f χ) * Complex.normSq (fourierCoeff f ψ) := by
        apply Finset.sum_le_sum
        intro ψ hψ
        rw [pow_two]
        exact mul_le_mul_of_nonneg_right (hmax ψ hψ) (Complex.normSq_nonneg _)
      _ = Complex.normSq (fourierCoeff f χ) *
          (∑ ψ : AddChar G ℂ, Complex.normSq (fourierCoeff f ψ)) :=
        (Finset.mul_sum _ _ _).symm
      _ ≤ Complex.normSq (fourierCoeff f χ) * 1 :=
        mul_le_mul_of_nonneg_left hmass (Complex.normSq_nonneg _)
      _ = _ := mul_one _
  rw [e142L56] at hE
  exact ⟨χ, hE.trans hb⟩
variable {K : Type*} [Field K] [Fintype K]
end
section
open scoped ComplexConjugate
variable {G : Type*} [AddCommGroup G] [Fintype G]
def complexForwardDerivative (f : G → ℂ) (h x : G) : ℂ :=
  f x * conj (f (x + h))
lemma e142L42 (f : G → ℂ) (hf : ∀ x, ‖f x‖ ≤ 1) (h x : G) :
    ‖complexForwardDerivative f h x‖ ≤ 1 := by
  rw [complexForwardDerivative, norm_mul, Complex.norm_conj]
  simpa only [one_mul] using
    mul_le_mul (hf x) (hf (x + h)) (norm_nonneg _) (zero_le_one : (0 : ℝ) ≤ 1)
def complexCubicEnergy (f : G → ℂ) : ℝ :=
  𝔼 h : G, ∑ χ : AddChar G ℂ, Complex.normSq (fourierCoeff (complexForwardDerivative f h) χ) ^ 2
lemma e142L28 (f : G → ℂ) :
    complexCubicEnergy f =
      𝔼 h : G, 𝔼 a : G, 𝔼 x : G, 𝔼 c : G,
        (f x * conj (f (x + h)) * conj (f (x + a)) * f (x + h + a) *
          conj (f (x + c)) * f (x + h + c) * f (x + a + c) *
          conj (f (x + h + a + c))).re := by
  unfold complexCubicEnergy
  simp_rw [e142L48]
  apply Finset.expect_congr rfl
  intro h _
  apply Finset.expect_congr rfl
  intro a _
  apply Finset.expect_congr rfl
  intro x _
  refine Fintype.expect_equiv (Equiv.subRight x) _ _ ?_
  intro d
  simp [complexForwardDerivative,
    show x + h + a = x + a + h by abel,
    show x + (d - x) = d by abel,
    show x + h + (d - x) = d + h by abel,
    show x + a + (d - x) = d + a by abel,
    show x + a + h + (d - x) = d + a + h by abel] <;> ring
def complexLargeDerivativeSet (f : G → ℂ) (α : ℝ) : Finset G := by
  classical
  exact Finset.univ.filter (fun h => α / 2 ≤
    ∑ χ : AddChar G ℂ, Complex.normSq (fourierCoeff (complexForwardDerivative f h) χ) ^ 2)
lemma e142L293 (f : G → ℂ) (α : ℝ) (h : G) :
    h ∈ complexLargeDerivativeSet f α ↔ α / 2 ≤
      ∑ χ : AddChar G ℂ, Complex.normSq (fourierCoeff (complexForwardDerivative f h) χ) ^ 2 := by
  classical
  simp only [complexLargeDerivativeSet, Finset.mem_filter, Finset.mem_univ, true_and]
theorem e142L50 (f : G → ℂ) (hf : ∀ x, ‖f x‖ ≤ 1)
    (α : ℝ) (hα : 0 ≤ α) (hE : α ≤ complexCubicEnergy f) :
    α / 2 ≤ density (complexLargeDerivativeSet f α) := by
  classical
  have hp (h : G) : (∑ χ : AddChar G ℂ,
      Complex.normSq (fourierCoeff (complexForwardDerivative f h) χ) ^ 2) ≤
      α / 2 + indicator (complexLargeDerivativeSet f α) h := by
    by_cases hh : α / 2 ≤ ∑ χ : AddChar G ℂ,
        Complex.normSq (fourierCoeff (complexForwardDerivative f h) χ) ^ 2
    · have hm := (e142L293 f α h).2 hh
      simp only [indicator, if_pos hm]
      have hb := e142L202 (complexForwardDerivative f h)
        (e142L42 f hf h)
      linarith only [hb, hα]
    · have hm : h ∉ complexLargeDerivativeSet f α := by
        simpa only [e142L293] using hh
      simp only [indicator, if_neg hm, add_zero]
      exact (lt_of_not_ge hh).le
  have hav := Finset.expect_le_expect (s := Finset.univ) (fun h _ => hp h)
  rw [Finset.expect_add_distrib, Fintype.expect_const] at hav
  change complexCubicEnergy f ≤ α / 2 + density (complexLargeDerivativeSet f α) at hav
  linarith only [hav, hE]
theorem e142L49 (f : G → ℂ) (hf : ∀ x, ‖f x‖ ≤ 1)
    (α : ℝ) (hα : 0 ≤ α) (hE : α ≤ complexCubicEnergy f) :
    ∃ H : Finset G, α / 2 ≤ density H ∧ ∀ h ∈ H, ∃ χ : AddChar G ℂ,
      α / 2 ≤ Complex.normSq (fourierCoeff (complexForwardDerivative f h) χ) := by
  refine ⟨complexLargeDerivativeSet f α, e142L50 f hf α hα hE, ?_⟩
  intro h hh
  apply e142L137 (complexForwardDerivative f h)
    (e142L42 f hf h) (α / 2)
  rw [e142L56]
  exact (e142L293 f α h).1 hh
end
section
open Classical
variable {G : Type*} [AddCommGroup G] [Fintype G]
def frequencyGraph (H : Finset G) (φ : G → AddChar G ℂ) :
    Finset (G × AddChar G ℂ) := by
  classical
  exact H.image (fun x => (x, φ x))
lemma e142L218 (H : Finset G) (φ : G → AddChar G ℂ) :
    (frequencyGraph H φ).card = H.card := by
  classical
  exact Finset.card_image_of_injective _ (fun _ _ h => congrArg Prod.fst h)
def graphQuadruples (H : Finset G) (φ : G → AddChar G ℂ) :
    Finset (G × G × G) := by
  classical
  exact Finset.univ.filter (fun p =>
    p.2.1 ∈ H ∧ p.2.1 + p.1 ∈ H ∧ p.2.2 ∈ H ∧ p.2.2 + p.1 ∈ H ∧
      φ (p.2.1 + p.1) - φ p.2.1 = φ (p.2.2 + p.1) - φ p.2.2)
lemma e142L246 (H : Finset G) (φ : G → AddChar G ℂ) :
    graphQuadEnergy H φ =
      ((graphQuadruples H φ).card : ℝ) / (Fintype.card G : ℝ) ^ 3 := by
  classical
  unfold graphQuadEnergy graphQuadruples
  rw [Fintype.expect_eq_sum_div_card, Finset.sum_boole]
  congr 1
  simp only [Fintype.card_prod, Nat.cast_mul]
  ring
lemma e142L247
    (H : Finset G) (φ : G → AddChar G ℂ) :
    (graphQuadruples H φ).card =
      Finset.addEnergy (frequencyGraph H φ) (frequencyGraph H φ) := by
  classical
  unfold Finset.addEnergy
  refine Finset.card_bij
    (fun p _ =>
      (((p.2.1, φ p.2.1), (p.2.2, φ p.2.2)),
        ((p.2.2 + p.1, φ (p.2.2 + p.1)), (p.2.1 + p.1, φ (p.2.1 + p.1))))) ?_ ?_ ?_
  · rintro ⟨a, b, d⟩ hp
    simp only [graphQuadruples, Finset.mem_filter, Finset.mem_univ, true_and] at hp
    obtain ⟨hb, hba, hd, hda, hφ⟩ := hp
    apply Finset.mem_filter.mpr
    constructor
    · apply Finset.mem_product.mpr
      constructor
      · exact Finset.mem_product.mpr
          ⟨Finset.mem_image.mpr ⟨b, hb, rfl⟩, Finset.mem_image.mpr ⟨d, hd, rfl⟩⟩
      · exact Finset.mem_product.mpr
          ⟨Finset.mem_image.mpr ⟨d + a, hda, rfl⟩,
            Finset.mem_image.mpr ⟨b + a, hba, rfl⟩⟩
    · apply Prod.ext
      · change b + (d + a) = d + (b + a)
        abel
      · change φ b + φ (d + a) = φ d + φ (b + a)
        have hdφ : φ (d + a) = (φ (b + a) - φ b) + φ d :=
          sub_eq_iff_eq_add.mp hφ.symm
        rw [hdφ]
        abel
  · rintro ⟨a, b, d⟩ hp ⟨a', b', d'⟩ hp' he
    have hb : b = b' := congrArg (fun q => q.1.1.1) he
    have hd : d = d' := congrArg (fun q => q.1.2.1) he
    have hba : b + a = b' + a' := congrArg (fun q => q.2.2.1) he
    rw [hb] at hba
    exact Prod.ext (add_left_cancel hba) (Prod.ext hb hd)
  · rintro ⟨⟨B, D⟩, E, C⟩ hq
    obtain ⟨hm, heq⟩ := Finset.mem_filter.mp hq
    obtain ⟨hBD, hEC⟩ := Finset.mem_product.mp hm
    obtain ⟨hB, hD⟩ := Finset.mem_product.mp hBD
    obtain ⟨hE, hC⟩ := Finset.mem_product.mp hEC
    obtain ⟨b, hb, rfl⟩ := Finset.mem_image.mp hB
    obtain ⟨d, hd, rfl⟩ := Finset.mem_image.mp hD
    obtain ⟨e, he, rfl⟩ := Finset.mem_image.mp hE
    obtain ⟨c, hc, rfl⟩ := Finset.mem_image.mp hC
    have hv : b + e = d + c := congrArg Prod.fst heq
    have hφ : φ b + φ e = φ d + φ c := congrArg Prod.snd heq
    let a := c - b
    have hba : b + a = c := by dsimp [a]; abel
    have hda : d + a = e := by
      dsimp [a]
      calc
        d + (c - b) = (d + c) - b := by abel
        _ = (b + e) - b := by rw [hv]
        _ = e := by abel
    have hfreq : φ (b + a) - φ b = φ (d + a) - φ d := by
      rw [hba, hda, sub_eq_sub_iff_add_eq_add]
      simpa only [add_comm] using hφ.symm
    refine ⟨(a, b, d), ?_, ?_⟩
    · apply Finset.mem_filter.mpr
      exact ⟨Finset.mem_univ _, hb, by simpa only [hba] using hc,
        hd, by simpa only [hda] using he, hfreq⟩
    · change (((b, φ b), (d, φ d)), ((d + a, φ (d + a)), (b + a, φ (b + a)))) = _
      rw [hba, hda]
theorem e142L245
    (H : Finset G) (φ : G → AddChar G ℂ) :
    graphQuadEnergy H φ =
      (Finset.addEnergy (frequencyGraph H φ) (frequencyGraph H φ) : ℝ) /
        (Fintype.card G : ℝ) ^ 3 := by
  rw [e142L246, e142L247]
end
section
variable {I : Type*} [Fintype I] [Nonempty I]
lemma e142L312 (s b : I → ℝ) (d : ℝ) (hd : 0 ≤ d)
    (hs : ∀ i, 0 ≤ s i) (hb : ∀ i, 0 ≤ b i)
    (hav : d ≤ 𝔼 i : I, s i) (hbad : (𝔼 i : I, b i) ≤ d ^ 2 / 16) :
    ∃ i : I, d / 2 ≤ s i ∧ 8 * b i ≤ s i ^ 2 ∧
      d ^ 2 / 2 ≤ s i ^ 2 - 8 * b i := by
  have hmean : d ^ 2 ≤ 𝔼 i : I, s i ^ 2 :=
    (pow_le_pow_left₀ hd hav 2).trans (e142L376 s)
  have hscore : d ^ 2 / 2 ≤ 𝔼 i : I, (s i ^ 2 - 8 * b i) := by
    rw [Finset.expect_sub_distrib, ← Finset.mul_expect]
    linarith
  obtain ⟨i, _, hi⟩ :=
    Finset.exists_le_of_le_expect (s := Finset.univ) Finset.univ_nonempty hscore
  have hsize : d / 2 ≤ s i := by
    by_contra! h
    have hp : 0 < (d / 2 - s i) * (d / 2 + s i) :=
      mul_pos (sub_pos.mpr h) (by linarith [hs i])
    nlinarith [hb i, sq_nonneg d]
  refine ⟨i, hsize, ?_, hi⟩
  nlinarith [sq_nonneg d]
end
section
variable {I J : Type*} [Fintype I] [Fintype J] [Nonempty I] [Nonempty J]
def rowDensity (R : I → J → Prop) (i : I) : ℝ := by
  classical
  exact 𝔼 j : J, if R i j then 1 else 0
def relationDensity (R : I → J → Prop) : ℝ := 𝔼 i : I, rowDensity R i
def commonDensity (R : I → J → Prop) (j k : J) : ℝ := by
  classical
  exact 𝔼 i : I, if R i j ∧ R i k then 1 else 0
def badPairDensity (R : I → J → Prop) (t : ℝ) (i : I) : ℝ := by
  classical
  exact 𝔼 j : J, 𝔼 k : J,
    if R i j ∧ R i k ∧ commonDensity R j k < t then 1 else 0
lemma e142L394 (R : I → J → Prop) (i : I) : 0 ≤ rowDensity R i := by
  classical
  apply Finset.expect_nonneg
  intro j _
  split_ifs <;> norm_num
lemma e142L381 (R : I → J → Prop) : 0 ≤ relationDensity R := by
  exact Finset.expect_nonneg (fun i _ => e142L394 R i)
lemma e142L7 (R : I → J → Prop) (t : ℝ) (i : I) :
    0 ≤ badPairDensity R t i := by
  classical
  apply Finset.expect_nonneg
  intro j _
  apply Finset.expect_nonneg
  intro k _
  split_ifs <;> norm_num
lemma e142L292 (R : I → J → Prop) (t : ℝ) (ht : 0 ≤ t) :
    (𝔼 i : I, badPairDensity R t i) ≤ t := by
  classical
  unfold badPairDensity
  have hchange :
      (𝔼 i : I, 𝔼 j : J, 𝔼 k : J,
        if R i j ∧ R i k ∧ commonDensity R j k < t then (1 : ℝ) else 0) =
      𝔼 j : J, 𝔼 k : J, 𝔼 i : I,
        if R i j ∧ R i k ∧ commonDensity R j k < t then (1 : ℝ) else 0 := by
    rw [Finset.expect_comm]
    apply Finset.expect_congr rfl
    intro j _
    exact Finset.expect_comm _ _ _
  rw [hchange]
  calc
    _ ≤ 𝔼 _j : J, 𝔼 _k : J, t := by
      apply Finset.expect_le_expect
      intro j _
      apply Finset.expect_le_expect
      intro k _
      by_cases hc : commonDensity R j k < t
      · calc
          _ = commonDensity R j k := by
            simp only [hc, and_true, if_true]
            rfl
          _ ≤ t := hc.le
      · simpa only [hc, and_false, if_false, Fintype.expect_const] using ht
    _ = t := by simp
theorem e142L136 (R : I → J → Prop) :
    ∃ i : I, relationDensity R / 2 ≤ rowDensity R i ∧
      8 * badPairDensity R (relationDensity R ^ 2 / 16) i ≤ rowDensity R i ^ 2 := by
  obtain ⟨i, hlarge, hbad, _hscore⟩ :=
    e142L312 (rowDensity R)
      (badPairDensity R (relationDensity R ^ 2 / 16)) (relationDensity R)
      (e142L381 R) (e142L394 R)
      (e142L7 R _) le_rfl
      (e142L292 R _ (div_nonneg (sq_nonneg _) (by norm_num)))
  exact ⟨i, hlarge, hbad⟩
end
section
variable {I J : Type*} [Fintype I] [Fintype J] [Nonempty I] [Nonempty J]
def neighborSet (R : I → J → Prop) (i : I) : Finset J := by
  classical
  exact Finset.univ.filter (R i)
def commonNeighborSet (R : I → J → Prop) (j k : J) : Finset I := by
  classical
  exact Finset.univ.filter (fun i => R i j ∧ R i k)
def badPairSet (R : I → J → Prop) (t : ℝ) (i : I) : Finset (J × J) := by
  classical
  exact Finset.univ.filter (fun p => R i p.1 ∧ R i p.2 ∧ commonDensity R p.1 p.2 < t)
lemma e142L393 (R : I → J → Prop) (i : I) :
    rowDensity R i = ((neighborSet R i).card : ℝ) / (Fintype.card J : ℝ) := by
  classical
  unfold rowDensity neighborSet
  rw [Fintype.expect_eq_sum_div_card, Finset.sum_boole]
lemma e142L25 (R : I → J → Prop) (j k : J) :
    commonDensity R j k = ((commonNeighborSet R j k).card : ℝ) / (Fintype.card I : ℝ) := by
  classical
  unfold commonDensity commonNeighborSet
  rw [Fintype.expect_eq_sum_div_card, Finset.sum_boole]
lemma e142L6 (R : I → J → Prop) (t : ℝ) (i : I) :
    badPairDensity R t i = ((badPairSet R t i).card : ℝ) / (Fintype.card J : ℝ) ^ 2 := by
  classical
  unfold badPairDensity badPairSet
  have hp := e142L375 (fun j k : J =>
    if R i j ∧ R i k ∧ commonDensity R j k < t then (1 : ℝ) else 0)
  rw [← hp, Fintype.expect_eq_sum_div_card, Finset.sum_boole]
  simp only [Fintype.card_prod, Nat.cast_mul, pow_two]
lemma e142L326 (B : Finset J) (Bad : J → J → Prop) [DecidableRel Bad] :
    ((B ×ˢ B).filter (fun p => Bad p.1 p.2)).card =
      ∑ u ∈ B, (B.filter (Bad u)).card := by
  classical
  simp only [Finset.card_eq_sum_ones, Finset.sum_filter, Finset.sum_product]
end
section
variable {I : Type*} [Fintype I]
def popularFibers (r : I → ℝ) (n ε : ℝ) : Finset I := by
  classical
  exact Finset.univ.filter (fun i => ε * n / 2 ≤ r i)
lemma e142L342 (r : I → ℝ) (n ε : ℝ) (hn : 0 < n) (hε : 0 ≤ ε)
    (hr : ∀ i, 0 ≤ r i) (hupper : ∀ i, r i ≤ n)
    (htotal : (∑ i : I, r i) = n ^ 2)
    (henergy : ε * n ^ 3 ≤ ∑ i : I, r i ^ 2) :
    ε * n ^ 2 / 2 ≤ ∑ i ∈ popularFibers r n ε, r i := by
  classical
  have hbound : (∑ i : I, r i ^ 2) ≤
      n * (∑ i ∈ popularFibers r n ε, r i) + ε * n / 2 * (∑ i : I, r i) := by
    calc
      _ ≤ ∑ i : I, ((if ε * n / 2 ≤ r i then n * r i else 0) +
          ε * n / 2 * r i) := by
        apply Finset.sum_le_sum
        intro i _
        split_ifs with hi
        · have hprod := mul_le_mul_of_nonneg_right (hupper i) (hr i)
          have hpos : 0 ≤ ε * n / 2 * r i :=
            mul_nonneg (div_nonneg (mul_nonneg hε hn.le) (by norm_num)) (hr i)
          nlinarith
        · have hprod := mul_le_mul_of_nonneg_right (le_of_not_ge hi) (hr i)
          nlinarith
      _ = _ := by
        simp only [popularFibers, Finset.sum_filter, Finset.sum_add_distrib,
          Finset.mul_sum, mul_ite, mul_zero]
  rw [htotal] at hbound
  have hcancel : n * (ε * n ^ 2 / 2) ≤
      n * (∑ i ∈ popularFibers r n ε, r i) := by
    nlinarith [henergy]
  exact (mul_le_mul_iff_right₀ hn).mp hcancel
lemma e142L341 (r : I → ℝ) (n ε : ℝ) (hn : 0 < n) (hε : 0 < ε)
    (hr : ∀ i, 0 ≤ r i) (htotal : (∑ i : I, r i) = n ^ 2) :
    (popularFibers r n ε).card ≤ 2 * n / ε := by
  classical
  have hlow : ((popularFibers r n ε).card : ℝ) * (ε * n / 2) ≤
      ∑ i ∈ popularFibers r n ε, r i := by
    calc
      _ = ∑ i ∈ popularFibers r n ε, ε * n / 2 := by simp
      _ ≤ _ := by
        apply Finset.sum_le_sum
        intro i hi
        exact (Finset.mem_filter.mp hi).2
  have hmass : (∑ i ∈ popularFibers r n ε, r i) ≤ n ^ 2 := by
    rw [← htotal]
    exact Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _)
      (fun i _ _ => hr i)
  apply (le_div_iff₀ hε).mpr
  have hcancel : n * (((popularFibers r n ε).card : ℝ) * ε) ≤ n * (2 * n) := by
    nlinarith
  exact (mul_le_mul_iff_right₀ hn).mp hcancel
end
section
variable {G : Type*} [AddCommGroup G] [Fintype G] [DecidableEq G]
def sumRepCount (A : Finset G) (z : G) : ℕ := by
  classical
  exact ((A ×ˢ A).filter (fun p => p.1 + p.2 = z)).card
lemma e142L427 (A : Finset G) :
    (∑ z : G, sumRepCount A z) = A.card ^ 2 := by
  classical
  simpa only [sumRepCount, Finset.mem_univ, Finset.filter_true, Finset.card_product,
    pow_two] using
    Finset.sum_card_fiberwise_eq_card_filter (A ×ˢ A) Finset.univ
      (fun p : G × G => p.1 + p.2)
lemma e142L426 (A : Finset G) (z : G) : sumRepCount A z ≤ A.card := by
  classical
  unfold sumRepCount
  apply Finset.card_le_card_of_injOn Prod.fst
  · intro p hp
    exact (Finset.mem_product.mp (Finset.mem_filter.mp hp).1).1
  · intro p hp q hq he
    apply Prod.ext he
    have hpz := (Finset.mem_filter.mp hp).2
    have hqz := (Finset.mem_filter.mp hq).2
    rw [he] at hpz
    exact add_left_cancel (hpz.trans hqz.symm)
lemma e142L0 (A : Finset G) :
    Finset.addEnergy A A = ∑ z : G, sumRepCount A z ^ 2 := by
  classical
  simpa only [sumRepCount] using Finset.addEnergy_eq_sum_sq A A
theorem e142L145 (A : Finset G) (ε : ℝ) (hε : 0 < ε)
    (henergy : ε * (A.card : ℝ) ^ 3 ≤ (Finset.addEnergy A A : ℝ)) :
    ∃ D : Finset G, (D.card : ℝ) ≤ 2 * (A.card : ℝ) / ε ∧
      ε * (A.card : ℝ) ^ 2 / 2 ≤
        (((A ×ˢ A).filter (fun p => p.1 + p.2 ∈ D)).card : ℝ) := by
  classical
  rcases A.eq_empty_or_nonempty with rfl | hA
  · exact ⟨∅, by simp, by simp⟩
  let n : ℝ := A.card
  let r : G → ℝ := fun z => sumRepCount A z
  let D := popularFibers r n ε
  have hn : 0 < n := by
    dsimp [n]
    exact_mod_cast hA.card_pos
  have hr (z : G) : 0 ≤ r z := Nat.cast_nonneg _
  have hu (z : G) : r z ≤ n := by
    dsimp [r, n]
    exact_mod_cast e142L426 A z
  have ht : (∑ z : G, r z) = n ^ 2 := by
    dsimp [r, n]
    exact_mod_cast e142L427 A
  have he : ε * n ^ 3 ≤ ∑ z : G, r z ^ 2 := by
    calc
      _ ≤ (Finset.addEnergy A A : ℝ) := henergy
      _ = _ := by
        dsimp [r]
        exact_mod_cast e142L0 A
  have hcount :
      (((A ×ˢ A).filter (fun p => p.1 + p.2 ∈ D)).card : ℝ) = ∑ z ∈ D, r z := by
    dsimp [r]
    exact_mod_cast
      (Finset.sum_card_fiberwise_eq_card_filter (A ×ˢ A) D
        (fun p : G × G => p.1 + p.2)).symm
  refine ⟨D, e142L341 r n ε hn hε hr ht, ?_⟩
  rw [hcount]
  exact e142L342 r n ε hn hε.le hr hu ht he
end
section
variable {G : Type*} [AddCommGroup G] [Fintype G] [DecidableEq G]
lemma e142L382 (A D : Finset G) [Nonempty ↥A] :
    relationDensity (fun a b : ↥A => (a : G) + (b : G) ∈ D) =
      (((A ×ˢ A).filter (fun p => p.1 + p.2 ∈ D)).card : ℝ) / (A.card : ℝ) ^ 2 := by
  classical
  have hp := e142L375 (fun a b : ↥A =>
    if (a : G) + (b : G) ∈ D then (1 : ℝ) else 0)
  have hnorm : relationDensity (fun a b : ↥A => (a : G) + (b : G) ∈ D) =
      𝔼 a : ↥A, 𝔼 b : ↥A, if (a : G) + (b : G) ∈ D then (1 : ℝ) else 0 := by
    unfold relationDensity rowDensity
    apply Finset.expect_congr rfl
    intro a _
    apply Finset.expect_congr rfl
    intro b _
    by_cases h : (a : G) + (b : G) ∈ D <;> simp only [h, if_true, if_false]
  rw [hnorm, ← hp, Fintype.expect_eq_sum_div_card, Finset.sum_boole]
  have hcard :
      ((Finset.univ : Finset (↥A × ↥A)).filter (fun p => (p.1 : G) + (p.2 : G) ∈ D)).card =
        ((A ×ˢ A).filter (fun p => p.1 + p.2 ∈ D)).card := by
    apply Finset.card_bij (fun p _ => ((p.1 : G), (p.2 : G)))
    · intro p hp
      exact Finset.mem_filter.mpr
        ⟨Finset.mem_product.mpr ⟨p.1.property, p.2.property⟩, (Finset.mem_filter.mp hp).2⟩
    · rintro ⟨a, b⟩ _ ⟨c, d⟩ _ he
      exact Prod.ext (Subtype.ext (congrArg Prod.fst he)) (Subtype.ext (congrArg Prod.snd he))
    · rintro ⟨a, b⟩ hp
      obtain ⟨hab, hD⟩ := Finset.mem_filter.mp hp
      obtain ⟨ha, hb⟩ := Finset.mem_product.mp hab
      exact ⟨(⟨a, ha⟩, ⟨b, hb⟩), Finset.mem_filter.mpr ⟨Finset.mem_univ _, hD⟩, rfl⟩
  rw [hcard]
  simp [Fintype.card_prod, Nat.cast_mul, pow_two]
end
section
variable {J : Type*}
def badNeighbors (B : Finset J) (Bad : J → J → Prop) (u : J) : Finset J := by
  classical
  exact B.filter (Bad u)
def prunedVertices (B : Finset J) (Bad : J → J → Prop) : Finset J := by
  classical
  exact B.filter (fun u => 4 * (badNeighbors B Bad u).card ≤ B.card)
lemma e142L352 (B : Finset J) (Bad : J → J → Prop) :
    prunedVertices B Bad ⊆ B := by
  classical
  exact Finset.filter_subset _ _
lemma e142L351 (B : Finset J) (Bad : J → J → Prop)
    (hbad : 8 * (∑ u ∈ B, (badNeighbors B Bad u).card) ≤ B.card ^ 2) :
    B.card ≤ 2 * (prunedVertices B Bad).card := by
  classical
  let C := prunedVertices B Bad
  let U := B \ C
  have hsub : C ⊆ B := e142L352 B Bad
  have hcard : U.card + C.card = B.card :=
    Finset.card_sdiff_add_card_eq_card hsub
  have hlow (u : J) (hu : u ∈ U) : B.card ≤ 4 * (badNeighbors B Bad u).card := by
    obtain ⟨huB, huC⟩ := Finset.mem_sdiff.mp hu
    have hn : ¬ 4 * (badNeighbors B Bad u).card ≤ B.card := by
      intro h
      exact huC (Finset.mem_filter.mpr ⟨huB, h⟩)
    exact (lt_of_not_ge hn).le
  have hsum : (∑ u ∈ U, (badNeighbors B Bad u).card) ≤
      ∑ u ∈ B, (badNeighbors B Bad u).card :=
    Finset.sum_le_sum_of_subset_of_nonneg Finset.sdiff_subset
      (fun _ _ _ => Nat.zero_le _)
  have hprod : B.card * U.card ≤ 4 * ∑ u ∈ B, (badNeighbors B Bad u).card := by
    calc
      _ = ∑ _u ∈ U, B.card := by simp [Nat.mul_comm]
      _ ≤ ∑ u ∈ U, 4 * (badNeighbors B Bad u).card := Finset.sum_le_sum hlow
      _ = 4 * ∑ u ∈ U, (badNeighbors B Bad u).card := by rw [Finset.mul_sum]
      _ ≤ _ := Nat.mul_le_mul_left 4 hsum
  by_cases hn : B.card = 0
  · simp [hn]
  · have hnpos : 0 < B.card := Nat.pos_of_ne_zero hn
    have hU : 2 * U.card ≤ B.card := by
      by_contra! h
      have hstrict : B.card * B.card < B.card * (2 * U.card) :=
        Nat.mul_lt_mul_of_pos_left h hnpos
      nlinarith [hbad]
    change B.card ≤ 2 * C.card
    omega
def goodIntermediates (B : Finset J) (Bad : J → J → Prop)
    (u v : J) : Finset J := by
  classical
  exact B.filter (fun w => ¬ Bad u w ∧ ¬ Bad v w)
lemma e142L244 (B : Finset J) (Bad : J → J → Prop) (u v : J)
    (hu : u ∈ prunedVertices B Bad) (hv : v ∈ prunedVertices B Bad) :
    B.card ≤ 2 * (goodIntermediates B Bad u v).card := by
  classical
  have hub : 4 * (badNeighbors B Bad u).card ≤ B.card := (Finset.mem_filter.mp hu).2
  have hvb : 4 * (badNeighbors B Bad v).card ≤ B.card := (Finset.mem_filter.mp hv).2
  have hcover : B ⊆ (goodIntermediates B Bad u v ∪ badNeighbors B Bad u) ∪
      badNeighbors B Bad v := by
    intro w hw
    by_cases huw : Bad u w
    · exact Finset.mem_union_left _ (Finset.mem_union_right _
        (Finset.mem_filter.mpr ⟨hw, huw⟩))
    · by_cases hvw : Bad v w
      · exact Finset.mem_union_right _ (Finset.mem_filter.mpr ⟨hw, hvw⟩)
      · exact Finset.mem_union_left _ (Finset.mem_union_left _
          (Finset.mem_filter.mpr ⟨hw, huw, hvw⟩))
  have hcard : B.card ≤ (goodIntermediates B Bad u v).card +
      (badNeighbors B Bad u).card + (badNeighbors B Bad v).card := by
    calc
      _ ≤ ((goodIntermediates B Bad u v ∪ badNeighbors B Bad u) ∪
          badNeighbors B Bad v).card := Finset.card_le_card hcover
      _ ≤ (goodIntermediates B Bad u v ∪ badNeighbors B Bad u).card +
          (badNeighbors B Bad v).card := Finset.card_union_le _ _
      _ ≤ _ := Nat.add_le_add_right (Finset.card_union_le _ _) _
  omega
end
section
variable {I J : Type*} [Fintype I] [Fintype J] [Nonempty I] [Nonempty J]
theorem e142L134 (R : I → J → Prop) :
    let δ := relationDensity R
    let Bad := fun u v : J => commonDensity R u v < δ ^ 2 / 16
    ∃ B C : Finset J, C ⊆ B ∧ δ * (Fintype.card J : ℝ) ≤ 4 * C.card ∧
      ∀ u ∈ C, ∀ v ∈ C,
        δ * (Fintype.card J : ℝ) ≤ 4 * (goodIntermediates B Bad u v).card ∧
        ∀ w ∈ goodIntermediates B Bad u v,
          δ ^ 2 * (Fintype.card I : ℝ) ≤ 16 * (commonNeighborSet R u w).card ∧
          δ ^ 2 * (Fintype.card I : ℝ) ≤ 16 * (commonNeighborSet R v w).card := by
  classical
  let δ := relationDensity R
  let Bad := fun u v : J => commonDensity R u v < δ ^ 2 / 16
  let m : ℝ := Fintype.card J
  let n : ℝ := Fintype.card I
  have hm : 0 < m := by dsimp [m]; exact_mod_cast Fintype.card_pos (α := J)
  have hn : 0 < n := by dsimp [n]; exact_mod_cast Fintype.card_pos (α := I)
  obtain ⟨i, hs, hq⟩ := e142L136 R
  let B := neighborSet R i
  let C := prunedVertices B Bad
  have hBmass : δ * m ≤ 2 * (B.card : ℝ) := by
    rw [e142L393] at hs
    change δ / 2 ≤ (B.card : ℝ) / m at hs
    have hmul := (le_div_iff₀ hm).mp hs
    nlinarith [hmul]
  have hqclear : 8 * ((badPairSet R (δ ^ 2 / 16) i).card : ℝ) ≤ (B.card : ℝ) ^ 2 := by
    rw [e142L6, e142L393] at hq
    have hdiv : (8 * ((badPairSet R (δ ^ 2 / 16) i).card : ℝ)) / m ^ 2 ≤
        (B.card : ℝ) ^ 2 / m ^ 2 := by
      simpa only [div_pow, mul_div_assoc] using hq
    exact (div_le_div_iff_of_pos_right (sq_pos_of_pos hm)).mp hdiv
  have hqsum : (∑ u ∈ B, (badNeighbors B Bad u).card) =
      (badPairSet R (δ ^ 2 / 16) i).card := by
    have he : (B ×ˢ B).filter (fun p => Bad p.1 p.2) = badPairSet R (δ ^ 2 / 16) i := by
      ext p
      simp [B, Bad, neighborSet, badPairSet, and_assoc]
    rw [← he]
    simpa only [badNeighbors] using (e142L326 B Bad).symm
  have hbad : 8 * (∑ u ∈ B, (badNeighbors B Bad u).card) ≤ B.card ^ 2 := by
    rw [hqsum]
    exact_mod_cast hqclear
  have hCsize : (B.card : ℝ) ≤ 2 * (C.card : ℝ) := by
    exact_mod_cast e142L351 B Bad hbad
  have hcommon (u w : J) (huw : ¬ Bad u w) :
      δ ^ 2 * n ≤ 16 * ((commonNeighborSet R u w).card : ℝ) := by
    have hnormal : δ ^ 2 / 16 ≤ commonDensity R u w := le_of_not_gt huw
    rw [e142L25] at hnormal
    change δ ^ 2 / 16 ≤ ((commonNeighborSet R u w).card : ℝ) / n at hnormal
    have hmul := (le_div_iff₀ hn).mp hnormal
    nlinarith [hmul]
  refine ⟨B, C, e142L352 B Bad, ?_, ?_⟩
  · linarith only [hBmass, hCsize]
  · intro u hu v hv
    refine ⟨?_, ?_⟩
    · have hWsize : (B.card : ℝ) ≤ 2 * ((goodIntermediates B Bad u v).card : ℝ) := by
        exact_mod_cast e142L244 B Bad u v hu hv
      linarith only [hBmass, hWsize]
    · intro w hw
      obtain ⟨huw, hvw⟩ := (Finset.mem_filter.mp hw).2
      exact ⟨hcommon u w huw, hcommon v w hvw⟩
end
section
open scoped Pointwise
variable {I J G : Type*} [AddCommGroup G]
def fourSumPaths (A : Finset I) (W : Finset J) (D : Finset G)
    (φ : I → G) (ψ : J → G) (b c : J) : Finset (J × I × I) := by
  classical
  exact (W ×ˢ A ×ˢ A).filter (fun p =>
    φ p.2.1 + ψ b ∈ D ∧ φ p.2.1 + ψ p.1 ∈ D ∧
      φ p.2.2 + ψ p.1 ∈ D ∧ φ p.2.2 + ψ c ∈ D)
def fourSumLabels (D : Finset G) : Finset ((G × G) × (G × G)) := by
  classical
  exact (D ×ˢ D) ×ˢ (D ×ˢ D)
def sumLabelValue (q : (G × G) × (G × G)) : G :=
  q.1.1 - q.1.2 + q.2.1 - q.2.2
def sumLabelFiber (D : Finset G) (z : G) : Finset ((G × G) × (G × G)) := by
  classical
  exact (fourSumLabels D).filter (fun q => sumLabelValue q = z)
lemma e142L180 (A : Finset I) (W : Finset J) (D : Finset G)
    (φ : I → G) (ψ : J → G) (hφ : Function.Injective φ) (hψ : Function.Injective ψ)
    (b c : J) :
    (fourSumPaths A W D φ ψ b c).card ≤ (sumLabelFiber D (ψ b - ψ c)).card := by
  classical
  unfold fourSumPaths sumLabelFiber fourSumLabels
  apply Finset.card_le_card_of_injOn
    (fun p : J × I × I =>
      ((φ p.2.1 + ψ b, φ p.2.1 + ψ p.1), (φ p.2.2 + ψ p.1, φ p.2.2 + ψ c)))
  · rintro ⟨w, a, a'⟩ hp
    obtain ⟨_hmem, hab, haw, ha'w, ha'c⟩ := Finset.mem_filter.mp hp
    apply Finset.mem_filter.mpr
    constructor
    · exact Finset.mem_product.mpr
        ⟨Finset.mem_product.mpr ⟨hab, haw⟩, Finset.mem_product.mpr ⟨ha'w, ha'c⟩⟩
    · change (φ a + ψ b) - (φ a + ψ w) + (φ a' + ψ w) - (φ a' + ψ c) = ψ b - ψ c
      abel
  · rintro ⟨w, a, a'⟩ _ ⟨v, d, d'⟩ _ he
    have ha : a = d := hφ (add_right_cancel (congrArg (fun q => q.1.1) he))
    have ha' : a' = d' := hφ (add_right_cancel (congrArg (fun q => q.2.2) he))
    have hw : φ a + ψ w = φ d + ψ v := congrArg (fun q => q.1.2) he
    rw [ha] at hw
    exact Prod.ext (hψ (add_left_cancel hw)) (Prod.ext ha ha')
lemma e142L425 (D Z : Finset G) :
    (∑ z ∈ Z, (sumLabelFiber D z).card) ≤ D.card ^ 4 := by
  classical
  calc
    _ = ((fourSumLabels D).filter (fun q => sumLabelValue q ∈ Z)).card := by
      simpa only [sumLabelFiber] using
        Finset.sum_card_fiberwise_eq_card_filter (fourSumLabels D) Z sumLabelValue
    _ ≤ (fourSumLabels D).card := Finset.card_filter_le _ _
    _ = D.card ^ 4 := by
      simp only [fourSumLabels, Finset.card_product]
      ring
theorem e142L120 [DecidableEq G]
    (A : Finset I) (W C : Finset J) (D : Finset G)
    (φ : I → G) (ψ : J → G) (hφ : Function.Injective φ) (hψ : Function.Injective ψ) (L : ℝ)
    (hpaths : ∀ b ∈ C, ∀ c ∈ C, L ≤ ((fourSumPaths A W D φ ψ b c).card : ℝ)) :
    ((C.image ψ - C.image ψ).card : ℝ) * L ≤ (D.card : ℝ) ^ 4 := by
  classical
  calc
    _ = ∑ _z ∈ C.image ψ - C.image ψ, L := by simp [mul_comm]
    _ ≤ ∑ z ∈ C.image ψ - C.image ψ, ((sumLabelFiber D z).card : ℝ) := by
      apply Finset.sum_le_sum
      intro z hz
      obtain ⟨b', hb', c', hc', rfl⟩ := Finset.mem_sub.mp hz
      obtain ⟨b, hb, rfl⟩ := Finset.mem_image.mp hb'
      obtain ⟨c, hc, rfl⟩ := Finset.mem_image.mp hc'
      exact (hpaths b hb c hc).trans
        (by exact_mod_cast e142L180 A W D φ ψ hφ hψ b c)
    _ ≤ (D.card : ℝ) ^ 4 := by
      exact_mod_cast e142L425 D (C.image ψ - C.image ψ)
end
section
variable {I J G : Type*} [AddCommGroup G]
def sumCommonNeighbors (A : Finset I) (D : Finset G)
    (φ : I → G) (ψ : J → G) (b w : J) : Finset I := by
  classical
  exact A.filter (fun a => φ a + ψ b ∈ D ∧ φ a + ψ w ∈ D)
lemma e142L179 (A : Finset I) (W : Finset J) (D : Finset G)
    (φ : I → G) (ψ : J → G) (b c : J) :
    (fourSumPaths A W D φ ψ b c).card =
      ∑ w ∈ W, (sumCommonNeighbors A D φ ψ b w).card *
        (sumCommonNeighbors A D φ ψ c w).card := by
  classical
  simp only [fourSumPaths, sumCommonNeighbors, Finset.card_eq_sum_ones,
    Finset.sum_filter, Finset.sum_product]
  simp_rw [Finset.sum_mul, Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro w _
  apply Finset.sum_congr rfl
  intro a _
  apply Finset.sum_congr rfl
  intro a' _
  by_cases hab : φ a + ψ b ∈ D <;> by_cases haw : φ a + ψ w ∈ D <;>
    by_cases ha'w : φ a' + ψ w ∈ D <;> by_cases ha'c : φ a' + ψ c ∈ D <;>
    simp [hab, haw, ha'w, ha'c]
lemma e142L181 (A : Finset I) (W : Finset J) (D : Finset G)
    (φ : I → G) (ψ : J → G) (b c : J) (t : ℝ) (ht : 0 ≤ t)
    (hb : ∀ w ∈ W, t ≤ ((sumCommonNeighbors A D φ ψ b w).card : ℝ))
    (hc : ∀ w ∈ W, t ≤ ((sumCommonNeighbors A D φ ψ c w).card : ℝ)) :
    (W.card : ℝ) * t ^ 2 ≤ ((fourSumPaths A W D φ ψ b c).card : ℝ) := by
  classical
  rw [e142L179]
  calc
    _ = ∑ _w ∈ W, t * t := by simp [pow_two]
    _ ≤ ∑ w ∈ W, ((sumCommonNeighbors A D φ ψ b w).card : ℝ) *
        ((sumCommonNeighbors A D φ ψ c w).card : ℝ) := by
      exact Finset.sum_le_sum (fun w hw => mul_le_mul (hb w hw) (hc w hw) ht (Nat.cast_nonneg _))
    _ = _ := by simp only [Nat.cast_sum, Nat.cast_mul]
lemma e142L182 (A : Finset I) (W V : Finset J) (D : Finset G)
    (φ : I → G) (ψ : J → G) (b c : J) (hWV : W ⊆ V) :
    fourSumPaths A W D φ ψ b c ⊆ fourSumPaths A V D φ ψ b c := by
  classical
  intro p hp
  obtain ⟨hprod, hedges⟩ := Finset.mem_filter.mp hp
  obtain ⟨hw, haa⟩ := Finset.mem_product.mp hprod
  exact Finset.mem_filter.mpr ⟨Finset.mem_product.mpr ⟨hWV hw, haa⟩, hedges⟩
end
section
variable {I J G : Type*} [Fintype I] [Fintype J] [Nonempty I] [Nonempty J]
  [AddCommGroup G]
theorem e142L119 (D : Finset G) (φ : I → G) (ψ : J → G) :
    let R := fun a b => φ a + ψ b ∈ D
    let δ := relationDensity R
    ∃ B C : Finset J, C ⊆ B ∧ δ * (Fintype.card J : ℝ) ≤ 4 * C.card ∧
      ∀ b ∈ C, ∀ c ∈ C,
        δ ^ 5 * (Fintype.card J : ℝ) * (Fintype.card I : ℝ) ^ 2 / 1024 ≤
          ((fourSumPaths Finset.univ B D φ ψ b c).card : ℝ) := by
  classical
  let R := fun a b => φ a + ψ b ∈ D
  let δ := relationDensity R
  let Bad := fun u v : J => commonDensity R u v < δ ^ 2 / 16
  let m : ℝ := Fintype.card J
  let n : ℝ := Fintype.card I
  have hcommon (u v : J) :
      commonNeighborSet R u v = sumCommonNeighbors Finset.univ D φ ψ u v := by
    ext i
    simp only [commonNeighborSet, sumCommonNeighbors, Finset.mem_filter,
      Finset.mem_univ, true_and, R]
  obtain ⟨B, C, hCB, hC, hpair⟩ := e142L134 R
  refine ⟨B, C, hCB, hC, ?_⟩
  intro b hb c hc
  let W := goodIntermediates B Bad b c
  have hdata := hpair b hb c hc
  have hW : δ * m / 4 ≤ (W.card : ℝ) := by
    have h := hdata.1
    change δ * m ≤ 4 * (W.card : ℝ) at h
    linarith
  have hleft (w : J) (hw : w ∈ W) :
      δ ^ 2 * n / 16 ≤ ((sumCommonNeighbors Finset.univ D φ ψ b w).card : ℝ) := by
    have h := (hdata.2 w hw).1
    rw [hcommon] at h
    change δ ^ 2 * n ≤ 16 * ((sumCommonNeighbors Finset.univ D φ ψ b w).card : ℝ) at h
    linarith
  have hright (w : J) (hw : w ∈ W) :
      δ ^ 2 * n / 16 ≤ ((sumCommonNeighbors Finset.univ D φ ψ c w).card : ℝ) := by
    have h := (hdata.2 w hw).2
    rw [hcommon] at h
    change δ ^ 2 * n ≤ 16 * ((sumCommonNeighbors Finset.univ D φ ψ c w).card : ℝ) at h
    linarith
  have hWB : W ⊆ B := Finset.filter_subset _ _
  calc
    _ = (δ * m / 4) * (δ ^ 2 * n / 16) ^ 2 := by ring
    _ ≤ (W.card : ℝ) * (δ ^ 2 * n / 16) ^ 2 :=
      mul_le_mul_of_nonneg_right hW (sq_nonneg _)
    _ ≤ ((fourSumPaths Finset.univ W D φ ψ b c).card : ℝ) :=
      e142L181 Finset.univ W D φ ψ b c _
        (div_nonneg (mul_nonneg (sq_nonneg _) (Nat.cast_nonneg _)) (by norm_num)) hleft hright
    _ ≤ ((fourSumPaths Finset.univ B D φ ψ b c).card : ℝ) := by
      exact_mod_cast Finset.card_le_card
        (e142L182 Finset.univ W B D φ ψ b c hWB)
end
section
open scoped Pointwise
variable {G : Type*} [AddCommGroup G] [Fintype G] [DecidableEq G]
theorem e142L167 (A : Finset G) (ε : ℝ) (hε : 0 < ε)
    (henergy : ε * (A.card : ℝ) ^ 3 ≤ (Finset.addEnergy A A : ℝ)) :
    ∃ C : Finset G, C ⊆ A ∧ ε * (A.card : ℝ) ≤ 8 * C.card ∧
      ε ^ 9 * ((C - C).card : ℝ) ≤ 524288 * (A.card : ℝ) := by
  classical
  rcases A.eq_empty_or_nonempty with rfl | hA
  · exact ⟨∅, by simp, by simp, by simp⟩
  obtain ⟨a, ha⟩ := hA
  letI : Nonempty ↥A := ⟨⟨a, ha⟩⟩
  let n : ℝ := A.card
  let φ : ↥A → G := Subtype.val
  have hφ : Function.Injective φ := Subtype.val_injective
  have hn : 0 < n := by
    dsimp [n]
    exact_mod_cast (Finset.card_pos.mpr ⟨a, ha⟩)
  obtain ⟨D, hD, hE⟩ := e142L145 A ε hε henergy
  let R := fun x y : ↥A => φ x + φ y ∈ D
  let δ := relationDensity R
  have hd : ε / 2 ≤ δ := by
    change ε / 2 ≤ relationDensity (fun x y : ↥A => (x : G) + (y : G) ∈ D)
    rw [e142L382]
    apply (le_div_iff₀ (sq_pos_of_pos hn)).mpr
    nlinarith only [hE]
  have heps : ε ≤ 2 * δ := by linarith only [hd]
  obtain ⟨B, C₀, _hCB, hC₀, hpaths⟩ := e142L119 D φ φ
  let C := C₀.image φ
  have hCcard : C.card = C₀.card := Finset.card_image_of_injective _ hφ
  have hCsub : C ⊆ A := by
    intro x hx
    obtain ⟨y, _hy, rfl⟩ := Finset.mem_image.mp hx
    exact y.property
  have hCmass : ε * n ≤ 8 * (C.card : ℝ) := by
    have hdense : δ * n ≤ 4 * (C₀.card : ℝ) := by
      simpa only [Fintype.card_coe] using hC₀
    rw [hCcard]
    have hmul := mul_le_mul_of_nonneg_right heps hn.le
    nlinarith only [hdense, hmul]
  have hlabels : ((C - C).card : ℝ) * (δ ^ 5 * n ^ 3 / 1024) ≤ (D.card : ℝ) ^ 4 := by
    have h := e142L120 Finset.univ B C₀ D φ φ hφ hφ
      (δ ^ 5 * n ^ 3 / 1024) (by
        intro b hb c hc
        have hbc := hpaths b hb c hc
        convert hbc using 1 <;> simp [n, Fintype.card_coe] <;> ring)
    exact h
  have hDmul : (D.card : ℝ) * ε ≤ 2 * n := (le_div_iff₀ hε).mp hD
  have hDfourth : (D.card : ℝ) ^ 4 * ε ^ 4 ≤ 16 * n ^ 4 := by
    have h := pow_le_pow_left₀ (mul_nonneg (Nat.cast_nonneg _) hε.le) hDmul 4
    simpa only [mul_pow, show (2 : ℝ) ^ 4 = 16 by norm_num] using h
  have heps5 : ε ^ 5 ≤ 32 * δ ^ 5 := by
    have h := pow_le_pow_left₀ hε.le heps 5
    simpa only [mul_pow, show (2 : ℝ) ^ 5 = 32 by norm_num] using h
  let z : ℝ := (C - C).card
  have hz : 0 ≤ z := Nat.cast_nonneg _
  have hL : z * δ ^ 5 * n ^ 3 ≤ (D.card : ℝ) ^ 4 * 1024 := by
    have hf : (z * δ ^ 5 * n ^ 3) / 1024 ≤ (D.card : ℝ) ^ 4 := by
      convert hlabels using 1 <;> ring
    exact (div_le_iff₀ (by norm_num : (0 : ℝ) < 1024)).mp hf
  have hweighted : (ε ^ 9 * z) * n ^ 3 ≤ (524288 * n) * n ^ 3 := by
    calc
      _ = (ε ^ 4 * z * n ^ 3) * ε ^ 5 := by ring
      _ ≤ (ε ^ 4 * z * n ^ 3) * (32 * δ ^ 5) :=
        mul_le_mul_of_nonneg_left heps5 (by positivity)
      _ = 32 * ε ^ 4 * (z * δ ^ 5 * n ^ 3) := by ring
      _ ≤ 32 * ε ^ 4 * ((D.card : ℝ) ^ 4 * 1024) :=
        mul_le_mul_of_nonneg_left hL (by positivity)
      _ = 32768 * ((D.card : ℝ) ^ 4 * ε ^ 4) := by ring
      _ ≤ 32768 * (16 * n ^ 4) := mul_le_mul_of_nonneg_left hDfourth (by norm_num)
      _ = (524288 * n) * n ^ 3 := by ring
  refine ⟨C, hCsub, hCmass, ?_⟩
  exact (mul_le_mul_iff_left₀ (pow_pos hn 3)).mp hweighted
end
section
open scoped Pointwise
open Classical
variable {G : Type*} [AddCommGroup G] [Fintype G]
theorem e142L219 (H : Finset G) (φ : G → AddChar G ℂ)
    (η : ℝ) (hη : 0 < η)
    (hH : η * (Fintype.card G : ℝ) ≤ H.card)
    (hE : η ^ 8 ≤ graphQuadEnergy H φ) :
    ∃ C : Finset (G × AddChar G ℂ), C ⊆ frequencyGraph H φ ∧
      η ^ 9 * (Fintype.card G : ℝ) ≤ 8 * C.card ∧
      η ^ 72 * ((C - C).card : ℝ) ≤ 524288 * (Fintype.card G : ℝ) := by
  have hq : (0 : ℝ) < Fintype.card G := by
    exact_mod_cast Fintype.card_pos
  have hcard : (H.card : ℝ) ≤ Fintype.card G := by
    exact_mod_cast Finset.card_le_univ H
  have henergy : η ^ 8 * ((frequencyGraph H φ).card : ℝ) ^ 3 ≤
      (Finset.addEnergy (frequencyGraph H φ) (frequencyGraph H φ) : ℝ) := by
    rw [e142L245] at hE
    have he := (le_div_iff₀ (pow_pos hq 3)).mp hE
    rw [e142L218]
    exact (mul_le_mul_of_nonneg_left
      (pow_le_pow_left₀ (Nat.cast_nonneg _) hcard 3) (by positivity)).trans he
  obtain ⟨C, hsub, hsize, hdiff⟩ := e142L167
    (frequencyGraph H φ) (η ^ 8) (pow_pos hη 8) henergy
  refine ⟨C, hsub, ?_, ?_⟩
  · calc
      η ^ 9 * (Fintype.card G : ℝ) = η ^ 8 * (η * Fintype.card G) := by ring
      _ ≤ η ^ 8 * H.card := mul_le_mul_of_nonneg_left hH (by positivity)
      _ ≤ 8 * C.card := by simpa only [e142L218] using hsize
  · have hp : (η ^ 8) ^ 9 = η ^ 72 := by ring
    rw [hp, e142L218] at hdiff
    exact hdiff.trans (mul_le_mul_of_nonneg_left hcard (by norm_num))
variable {K : Type*} [Field K] [Fintype K]
end
section
open scoped Pointwise
open Classical
variable {G : Type*} [AddCommGroup G] [Fintype G]
theorem e142L30 (f : G → ℂ) (hf : ∀ x, ‖f x‖ ≤ 1)
    (α : ℝ) (hα : 0 ≤ α) (hE : α ≤ complexCubicEnergy f) :
    ∃ (H : Finset G) (φ : G → AddChar G ℂ), α / 2 ≤ density H ∧
      (∀ h ∈ H, α / 2 ≤ Complex.normSq
        (fourierCoeff (complexForwardDerivative f h) (φ h))) ∧
      (α / 2) ^ 8 ≤ graphQuadEnergy H φ := by
  classical
  obtain ⟨H, hH, hc⟩ := e142L49 f hf α hα hE
  have hex (h : G) : ∃ χ : AddChar G ℂ,
      h ∈ H → α / 2 ≤ Complex.normSq (fourierCoeff (complexForwardDerivative f h) χ) := by
    by_cases hh : h ∈ H
    · obtain ⟨χ, hχ⟩ := hc h hh
      exact ⟨χ, fun _ => hχ⟩
    · exact ⟨0, fun hmem => False.elim (hh hmem)⟩
  choose φ hφ using hex
  have hs : (α / 2) * density H ≤ complexDerivativeSignal f H φ := by
    unfold density complexDerivativeSignal
    rw [Finset.mul_expect]
    apply Finset.expect_le_expect
    intro h _
    by_cases hh : h ∈ H
    · have hc := hφ h hh
      unfold complexForwardDerivative at hc
      simpa only [indicator, if_pos hh, mul_one] using hc
    · simp [indicator, hh]
  have hsquare : (α / 2) ^ 2 ≤ complexDerivativeSignal f H φ := by
    calc
      (α / 2) ^ 2 = (α / 2) * (α / 2) := pow_two _
      _ ≤ (α / 2) * density H := mul_le_mul_of_nonneg_left hH (by positivity)
      _ ≤ complexDerivativeSignal f H φ := hs
  have hg : (α / 2) ^ 8 ≤ graphQuadEnergy H φ := by
    calc
      (α / 2) ^ 8 = ((α / 2) ^ 2) ^ 4 := by ring
      _ ≤ graphQuadEnergy H φ :=
        e142L38 f hf H φ ((α / 2) ^ 2) (sq_nonneg _) hsquare
  exact ⟨H, φ, hH, hφ, hg⟩
theorem e142L34 (f : G → ℂ) (hf : ∀ x, ‖f x‖ ≤ 1)
    (α : ℝ) (hα : 0 < α) (hE : α ≤ complexCubicEnergy f) :
    ∃ (H : Finset G) (φ : G → AddChar G ℂ) (C : Finset (G × AddChar G ℂ)),
      C ⊆ frequencyGraph H φ ∧
      (∀ h ∈ H, α / 2 ≤ Complex.normSq
        (fourierCoeff (complexForwardDerivative f h) (φ h))) ∧
      (α / 2) ^ 9 * (Fintype.card G : ℝ) ≤ 8 * C.card ∧
      (α / 2) ^ 72 * ((C - C).card : ℝ) ≤ 524288 * (Fintype.card G : ℝ) := by
  classical
  obtain ⟨H, φ, hH, hcoeff, hgraph⟩ := e142L30 f hf α hα.le hE
  have hq : (0 : ℝ) < Fintype.card G := by exact_mod_cast Fintype.card_pos
  have hmass : (α / 2) * (Fintype.card G : ℝ) ≤ H.card := by
    have hd : density H = (H.card : ℝ) / (Fintype.card G : ℝ) := by
      simp [density, indicator, Fintype.expect_eq_sum_div_card]
    rw [hd] at hH
    exact (le_div_iff₀ hq).mp hH
  obtain ⟨C, hC, hsize, hdiff⟩ :=
    e142L219 H φ (α / 2) (by positivity) hmass hgraph
  exact ⟨H, φ, C, hC, hcoeff, hsize, hdiff⟩
end
section
open scoped Pointwise
lemma e142L104 (n : ℕ) (a b : ℤ)
    (ha : -(n : ℤ) < a ∧ a < (n : ℤ)) (hb : -(n : ℤ) < b ∧ b < (n : ℤ))
    (he : (a : ZMod n) = (b : ZMod n)) (hsgn : decide (a < 0) = decide (b < 0)) : a = b := by
  by_cases han : a < 0 <;> by_cases hbn : b < 0
  · have he' : ((a + (n : ℤ) : ℤ) : ZMod n) = ((b + (n : ℤ) : ℤ) : ZMod n) := by
      simp only [Int.cast_add, he]
    have hm := (ZMod.intCast_eq_intCast_iff' (a + n) (b + n) n).mp he'
    rw [Int.emod_eq_of_lt (by omega) (by omega),
      Int.emod_eq_of_lt (by omega) (by omega)] at hm
    omega
  · simp [han, hbn] at hsgn
  · simp [han, hbn] at hsgn
  · have hm := (ZMod.intCast_eq_intCast_iff' a b n).mp he
    rw [Int.emod_eq_of_lt (by omega) ha.2, Int.emod_eq_of_lt (by omega) hb.2] at hm
    exact hm
def cyclicPairLift (n : ℕ) (p : ZMod n × ZMod n) : Fin 2 → ℤ :=
  Fin.cons (p.1.val : ℤ) (Fin.cons (p.2.val : ℤ) Fin.elim0)
def cyclicPairReduce (n : ℕ) : (Fin 2 → ℤ) →+ ZMod n × ZMod n where
  toFun z := ((z 0 : ZMod n), (z 1 : ZMod n))
  map_zero' := by ext <;> simp
  map_add' a b := by ext <;> simp
lemma e142L94 (n : ℕ) [NeZero n] (p : ZMod n × ZMod n) :
    cyclicPairReduce n (cyclicPairLift n p) = p := by
  ext <;> simp [cyclicPairReduce, cyclicPairLift, ZMod.natCast_zmod_val]
lemma e142L89 (n : ℕ) [NeZero n] (p : ZMod n × ZMod n) (i : Fin 2) :
    0 ≤ cyclicPairLift n p i ∧ cyclicPairLift n p i < (n : ℤ) := by
  fin_cases i
  · exact ⟨Int.natCast_nonneg _, Int.ofNat_lt.mpr (ZMod.val_lt p.1)⟩
  · exact ⟨Int.natCast_nonneg _, Int.ofNat_lt.mpr (ZMod.val_lt p.2)⟩
lemma e142L90 (n : ℕ) [NeZero n] (A : Finset (ZMod n × ZMod n))
    {z : Fin 2 → ℤ} (hz : z ∈ A.image (cyclicPairLift n) - A.image (cyclicPairLift n)) (i : Fin 2) :
    -(n : ℤ) < z i ∧ z i < (n : ℤ) := by
  classical
  obtain ⟨a, ha, b, hb, rfl⟩ := Finset.mem_sub.mp hz
  obtain ⟨p, hp, rfl⟩ := Finset.mem_image.mp ha
  obtain ⟨q, hq, rfl⟩ := Finset.mem_image.mp hb
  have hpa := e142L89 n p i
  have hqb := e142L89 n q i
  change -(n : ℤ) < cyclicPairLift n p i - cyclicPairLift n q i ∧
    cyclicPairLift n p i - cyclicPairLift n q i < (n : ℤ)
  omega
lemma e142L92 (n : ℕ) [NeZero n] (A : Finset (ZMod n × ZMod n))
    {z : Fin 2 → ℤ} (hz : z ∈ A.image (cyclicPairLift n) - A.image (cyclicPairLift n)) :
    cyclicPairReduce n z ∈ A - A := by
  classical
  obtain ⟨a, ha, b, hb, rfl⟩ := Finset.mem_sub.mp hz
  obtain ⟨p, hp, rfl⟩ := Finset.mem_image.mp ha
  obtain ⟨q, hq, rfl⟩ := Finset.mem_image.mp hb
  simpa only [map_sub, e142L94] using Finset.sub_mem_sub hp hq
theorem e142L91 (n : ℕ) [NeZero n] (A : Finset (ZMod n × ZMod n)) :
    (A.image (cyclicPairLift n) - A.image (cyclicPairLift n)).card ≤ 4 * (A - A).card := by
  classical
  let S := A.image (cyclicPairLift n) - A.image (cyclicPairLift n)
  let E : (Fin 2 → ℤ) → (ZMod n × ZMod n) × (Bool × Bool) :=
    fun z => (cyclicPairReduce n z, decide (z 0 < 0), decide (z 1 < 0))
  have hcard : S.card ≤ ((A - A) ×ˢ (Finset.univ : Finset (Bool × Bool))).card := by
    apply Finset.card_le_card_of_injOn E
    · intro z hz
      exact Finset.mem_product.mpr ⟨e142L92 n A hz, Finset.mem_univ _⟩
    · intro z hz z' hz' he
      have hr : cyclicPairReduce n z = cyclicPairReduce n z' := congrArg Prod.fst he
      have h0 : decide (z 0 < 0) = decide (z' 0 < 0) := congrArg (fun p => p.2.1) he
      have h1 : decide (z 1 < 0) = decide (z' 1 < 0) := congrArg (fun p => p.2.2) he
      funext i
      fin_cases i
      · exact e142L104 n (z 0) (z' 0)
          (e142L90 n A hz 0) (e142L90 n A hz' 0)
          (congrArg Prod.fst hr) h0
      · exact e142L104 n (z 1) (z' 1)
          (e142L90 n A hz 1) (e142L90 n A hz' 1)
          (congrArg Prod.snd hr) h1
  simpa only [Finset.card_product, Finset.card_univ, Fintype.card_prod, Fintype.card_bool,
    show 2 * 2 = 4 by omega, Nat.mul_comm] using hcard
end
section
open scoped Pointwise
open Classical
variable {G H : Type*} [AddCommGroup G] [AddCommGroup H]
def horizontalFiber (F : Finset (G × H)) (x : G) : Finset H :=
  (F.filter (fun p => p.1 = x)).image Prod.snd
lemma e142L296 (F : Finset (G × H)) (x : G) (y : H) :
    y ∈ horizontalFiber F x ↔ (x, y) ∈ F := by
  constructor
  · intro h
    obtain ⟨⟨a, b⟩, hab, hy⟩ := Finset.mem_image.mp h
    obtain ⟨hF, hx⟩ := Finset.mem_filter.mp hab
    dsimp at hx hy
    simpa only [hx, hy] using hF
  · intro h
    exact Finset.mem_image.mpr ⟨(x, y), Finset.mem_filter.mpr ⟨h, rfl⟩, rfl⟩
lemma e142L249 (B F : Finset (G × H)) (V : Finset H)
    (hB : Set.InjOn Prod.fst (B : Set (G × H)))
    (hV : ∀ y ∈ V, (0, y) ∈ F) :
    B.card * V.card ≤ (B + F).card := by
  rw [← Finset.card_product]
  apply Finset.card_le_card_of_injOn
    (fun p : (G × H) × H => (p.1.1, p.1.2 + p.2))
  · intro p hp
    obtain ⟨hleft, hright⟩ := Finset.mem_product.mp hp
    have h := Finset.add_mem_add hleft (hV p.2 hright)
    have he : p.1 + (0, p.2) = (p.1.1, p.1.2 + p.2) := by ext <;> simp
    rwa [he] at h
  · rintro ⟨b, y⟩ hp ⟨c, z⟩ hq he
    have hb := (Finset.mem_product.mp hp).1
    have hc := (Finset.mem_product.mp hq).1
    change (b.1, b.2 + y) = (c.1, c.2 + z) at he
    have hcomponents := Prod.mk.inj he
    have hbc : b = c := hB hb hc hcomponents.1
    subst c
    have hyz : y = z := add_left_cancel hcomponents.2
    exact Prod.ext rfl hyz
lemma e142L248 (B F : Finset (G × H))
    (hB : Set.InjOn Prod.fst (B : Set (G × H))) :
    B.card * (horizontalFiber F 0).card ≤ (B + F).card :=
  e142L249 B F _ hB (fun y hy => (e142L296 _ _ _).mp hy)
end
section
open scoped Pointwise
open Classical
variable {G H : Type*} [AddCommGroup G] [AddCommGroup H]
def finiteGraph (A : Finset G) (φ : G → H) : Finset (G × H) :=
  A.image (fun x => (x, φ x))
lemma e142L294 (A : Finset G) (φ : G → H) (x : G) (y : H) :
    (x, y) ∈ finiteGraph A φ ↔ x ∈ A ∧ φ x = y := by
  simp only [finiteGraph, Finset.mem_image, Prod.mk.injEq]
  constructor
  · rintro ⟨a, ha, rfl, hy⟩
    exact ⟨ha, hy⟩
  · rintro ⟨hx, hy⟩
    exact ⟨x, hx, rfl, hy⟩
lemma e142L163 (A : Finset G) (φ : G → H) :
    Set.InjOn Prod.fst (finiteGraph A φ : Set (G × H)) := by
  rintro ⟨x, y⟩ hp ⟨z, w⟩ hq he
  obtain ⟨_hx, hy⟩ := (e142L294 A φ x y).mp hp
  obtain ⟨_hz, hw⟩ := (e142L294 A φ z w).mp hq
  change x = z at he
  subst z
  exact Prod.ext rfl (hy.symm.trans hw)
lemma e142L306 [DecidableEq G] (A : Finset G) (s : Multiset G)
    (hs : ∀ x ∈ s, x ∈ A) : s.sum ∈ s.card • A := by
  revert hs
  induction s using Multiset.induction_on with
  | empty => simp
  | cons a s ih =>
    intro hs
    rw [Multiset.sum_cons, Multiset.card_cons, succ_nsmul']
    exact Finset.add_mem_add (hs a (by simp))
      (ih (fun x hx => hs x (by simp only [Multiset.mem_cons, hx, or_true])))
lemma e142L305 (s : Multiset G) (φ : G → H) :
    (s.map (fun x => (x, φ x))).sum = (s.sum, (s.map φ).sum) := by
  induction s using Multiset.induction_on with
  | empty => rfl
  | cons a s ih =>
    simp only [Multiset.map_cons, Multiset.sum_cons, ih]
    rfl
lemma e142L307 (s : Multiset G) (φ : G → H) (a : H) :
    (s.map (fun x => φ x - a)).sum = (s.map φ).sum - s.card • a := by
  induction s using Multiset.induction_on with
  | empty => simp
  | cons b s ih =>
    simp only [Multiset.map_cons, Multiset.sum_cons, Multiset.card_cons, succ_nsmul, ih]
    abel
theorem e142L213 (A A₀ : Finset G) (hA : A ⊆ A₀)
    (φ : G → H) (k : ℕ) (Q : Finset H) (a : H)
    (hrange : ∀ x ∈ A, φ x - a ∈ Q)
    (hsep : ∀ y ∈ horizontalFiber (k • finiteGraph A₀ φ - k • finiteGraph A₀ φ) 0,
      y ∈ k • Q - k • Q → y = 0) :
    IsAddFreimanHom k (A : Set G) Set.univ φ := by
  refine ⟨fun _ _ => Set.mem_univ _, ?_⟩
  intro s t hsA htA hs ht heq
  have hsm : ∀ z ∈ s.map (fun x => (x, φ x)), z ∈ finiteGraph A₀ φ := by
    intro z hz
    obtain ⟨x, hx, rfl⟩ := Multiset.mem_map.mp hz
    exact (e142L294 _ _ _ _).mpr ⟨hA (hsA hx), rfl⟩
  have htm : ∀ z ∈ t.map (fun x => (x, φ x)), z ∈ finiteGraph A₀ φ := by
    intro z hz
    obtain ⟨x, hx, rfl⟩ := Multiset.mem_map.mp hz
    exact (e142L294 _ _ _ _).mpr ⟨hA (htA hx), rfl⟩
  have hsg := e142L306 _ _ hsm
  have htg := e142L306 _ _ htm
  rw [Multiset.card_map, hs, e142L305] at hsg
  rw [Multiset.card_map, ht, e142L305] at htg
  have hv : (s.map φ).sum - (t.map φ).sum ∈
      horizontalFiber (k • finiteGraph A₀ φ - k • finiteGraph A₀ φ) 0 := by
    apply (e142L296 _ _ _).mpr
    have hp : (s.sum, (s.map φ).sum) - (t.sum, (t.map φ).sum) =
        (0, (s.map φ).sum - (t.map φ).sum) := by
      apply Prod.ext
      · change s.sum - t.sum = 0
        rw [heq, sub_self]
      · rfl
    exact Finset.mem_sub.mpr
      ⟨(s.sum, (s.map φ).sum), hsg, (t.sum, (t.map φ).sum), htg, hp⟩
  have hsq : ∀ y ∈ s.map (fun x => φ x - a), y ∈ Q := by
    intro y hy
    obtain ⟨x, hx, rfl⟩ := Multiset.mem_map.mp hy
    exact hrange x (hsA hx)
  have htq : ∀ y ∈ t.map (fun x => φ x - a), y ∈ Q := by
    intro y hy
    obtain ⟨x, hx, rfl⟩ := Multiset.mem_map.mp hy
    exact hrange x (htA hx)
  have hsu := e142L306 _ _ hsq
  have htu := e142L306 _ _ htq
  simp only [Multiset.card_map, e142L307, hs] at hsu
  simp only [Multiset.card_map, e142L307, ht] at htu
  have hq : (s.map φ).sum - (t.map φ).sum ∈ k • Q - k • Q := by
    exact Finset.mem_sub.mpr
      ⟨(s.map φ).sum - k • a, hsu, (t.map φ).sum - k • a, htu, by abel⟩
  exact sub_eq_zero.mp (hsep _ hv hq)
end
section
open Finset
open scoped Pointwise
open Classical
lemma e142L256 {G H : Type*} [AddCommGroup G] [AddCommGroup H]
    [DecidableEq G] [DecidableEq H] (f : G →+ H) (A : Finset G) :
    (A.image f - A.image f).card ≤ (A - A).card := by
  have he : A.image f - A.image f = (A - A).image f := by
    ext z
    constructor
    · intro hz
      obtain ⟨a, ha, b, hb, rfl⟩ := mem_sub.mp hz
      obtain ⟨x, hx, rfl⟩ := mem_image.mp ha
      obtain ⟨y, hy, rfl⟩ := mem_image.mp hb
      exact mem_image.mpr ⟨x - y, sub_mem_sub hx hy, map_sub f x y⟩
    · intro hz
      obtain ⟨w, hw, hwz⟩ := mem_image.mp hz
      obtain ⟨x, hx, y, hy, hxy⟩ := mem_sub.mp hw
      exact mem_sub.mpr ⟨f x, mem_image.mpr ⟨x, hx, rfl⟩,
        f y, mem_image.mpr ⟨y, hy, rfl⟩,
        (map_sub f x y).symm.trans ((congrArg f hxy).trans hwz)⟩
  rw [he]
  exact card_image_le
def cyclicResidueRecode {n : ℕ} (q : ℕ) (x : ZMod n) : ZMod q := (x.val : ZMod q)
def cyclicPairRecode {n : ℕ} (q : ℕ) (p : ZMod n × ZMod n) : ZMod n × ZMod q :=
  (p.1, cyclicResidueRecode q p.2)
def integerPairMixedReduce (n q : ℕ) : (Fin 2 → ℤ) →+ ZMod n × ZMod q where
  toFun z := ((z 0 : ZMod n), (z 1 : ZMod q))
  map_zero' := by ext <;> simp
  map_add' x y := by ext <;> simp
lemma e142L271 (n q : ℕ) [NeZero n] (p : ZMod n × ZMod n) :
    integerPairMixedReduce n q (cyclicPairLift n p) = cyclicPairRecode q p := by
  apply Prod.ext
  · change (((p.1.val : ℕ) : ℤ) : ZMod n) = p.1
    simp only [Int.cast_natCast, ZMod.natCast_zmod_val]
  · simp [integerPairMixedReduce, cyclicPairLift, cyclicPairRecode, cyclicResidueRecode,
      Fin.cons_one, Fin.cons_zero]
theorem e142L93 (n q : ℕ) [NeZero n]
    (A : Finset (ZMod n × ZMod n)) :
    (A.image (cyclicPairRecode q) - A.image (cyclicPairRecode q)).card ≤
      4 * (A - A).card := by
  let L := A.image (cyclicPairLift n)
  have he : L.image (integerPairMixedReduce n q) = A.image (cyclicPairRecode q) := by
    rw [Finset.image_image]
    congr 1
    funext p
    exact e142L271 n q p
  calc
    _ = (L.image (integerPairMixedReduce n q) - L.image (integerPairMixedReduce n q)).card :=
      congrArg Finset.card (congrArg₂ (fun B C : Finset (ZMod n × ZMod q) => B - C) he.symm he.symm)
    _ ≤ (L - L).card := e142L256 (integerPairMixedReduce n q) L
    _ ≤ 4 * (A - A).card := e142L91 n A
lemma e142L165 (n q : ℕ) (A : Finset (ZMod n)) (φ : ZMod n → ZMod n) :
    (finiteGraph A φ).image (cyclicPairRecode q) =
      finiteGraph A (fun x => cyclicResidueRecode q (φ x)) := by
  simp only [finiteGraph, image_image]
  ext p
  simp only [mem_image, Function.comp_apply, cyclicPairRecode, cyclicResidueRecode]
theorem e142L164 (n q : ℕ) [NeZero n]
    (A : Finset (ZMod n)) (φ : ZMod n → ZMod n) :
    (finiteGraph A (fun x => cyclicResidueRecode q (φ x)) -
      finiteGraph A (fun x => cyclicResidueRecode q (φ x))).card ≤
      4 * (finiteGraph A φ - finiteGraph A φ).card := by
  rw [← e142L165]
  exact e142L93 n q (finiteGraph A φ)
end
section
open Classical
variable {G : Type*} [AddCommGroup G] {n q : ℕ} [NeZero n] [NeZero q]
lemma e142L116 (φ : G → ZMod n) (s : Multiset G) (k : ℕ)
    (hs : s.card = k) (hk : 0 < k) (hq : k * n ≤ q) :
    (s.map (fun x => (φ x).val)).sum < q := by
  have hm : (s.map (fun x => (φ x).val)).sum ≤ k * (n - 1) := by
    have h := Multiset.sum_le_card_nsmul (s.map (fun x => (φ x).val)) (n - 1) (by
      intro a ha
      obtain ⟨x, hx, rfl⟩ := Multiset.mem_map.mp ha
      exact Nat.le_pred_of_lt (ZMod.val_lt (φ x)))
    simpa only [Multiset.card_map, hs, nsmul_eq_mul, Nat.cast_id] using h
  have hkn : k * (n - 1) < k * n :=
    Nat.mul_lt_mul_of_pos_left (by have := NeZero.pos n; omega) hk
  exact hm.trans_lt (hkn.trans_le hq)
end
section
open Classical
variable {G : Type*} [AddCommGroup G] {n q : ℕ} [NeZero n] [NeZero q]
theorem e142L208 (D : Finset G) (φ : G → ZMod n)
    (k : ℕ) (hk : 0 < k) (hq : k * n ≤ q)
    (hφ : IsAddFreimanHom k (D : Set G) Set.univ
      (fun x => cyclicResidueRecode q (φ x))) :
    IsAddFreimanHom k (D : Set G) Set.univ (fun x => ((φ x).val : ℤ)) := by
  refine ⟨fun _ _ => Set.mem_univ _, ?_⟩
  intro s t hsD htD hs ht heq
  have hforward := hφ.map_sum_eq_map_sum hsD htD hs ht heq
  have hs' : (((s.map (fun x => (φ x).val)).sum : ℕ) : ZMod q) =
      (s.map (fun x => cyclicResidueRecode q (φ x))).sum := by
    simp only [Nat.cast_multiset_sum, Multiset.map_map, Function.comp_def, cyclicResidueRecode]
  have ht' : (((t.map (fun x => (φ x).val)).sum : ℕ) : ZMod q) =
      (t.map (fun x => cyclicResidueRecode q (φ x))).sum := by
    simp only [Nat.cast_multiset_sum, Multiset.map_map, Function.comp_def, cyclicResidueRecode]
  have hval := congrArg ZMod.val (hs'.trans (hforward.trans ht'.symm))
  rw [ZMod.val_natCast_of_lt (e142L116 φ s k hs hk hq),
    ZMod.val_natCast_of_lt (e142L116 φ t k ht hk hq)] at hval
  have hsInt : (((s.map (fun x => (φ x).val)).sum : ℕ) : ℤ) =
      (s.map (fun x => ((φ x).val : ℤ))).sum := by
    simp only [Nat.cast_multiset_sum, Multiset.map_map, Function.comp_def]
  have htInt : (((t.map (fun x => (φ x).val)).sum : ℕ) : ℤ) =
      (t.map (fun x => ((φ x).val : ℤ))).sum := by
    simp only [Nat.cast_multiset_sum, Multiset.map_map, Function.comp_def]
  exact hsInt.symm.trans ((congrArg (fun z : ℕ => (z : ℤ)) hval).trans htInt)
end
section
open Finset
open scoped Pointwise
open Classical
variable {G H : Type*} [AddCommGroup G] [Fintype G]
lemma e142L410 (D : Finset G) (d : ℕ)
    (h : Function.Bijective (fun x : G => d • x)) :
    (univ.filter (fun w : G => d • w ∈ D)).card = D.card := by
  let e : G ≃ G := Equiv.ofBijective (fun x : G => d • x) h
  calc
    _ = ∑ w : G, if d • w ∈ D then (1 : ℕ) else 0 := card_filter _ _
    _ = ∑ w : G, if w ∈ D then (1 : ℕ) else 0 :=
      Equiv.sum_comp e (fun w => if w ∈ D then (1 : ℕ) else 0)
    _ = _ := by simp
lemma e142L135 (D : Finset G) (M : ℕ)
    (hbij : ∀ d : ℕ, 1 ≤ d → d ≤ M → Function.Bijective (fun x : G => d • x))
    (hbudget : M * D.card < Fintype.card G) :
    ∃ w : G, ∀ d ∈ Icc 1 M, d • w ∉ D := by
  let B := (Icc 1 M).biUnion (fun d => univ.filter (fun w : G => d • w ∈ D))
  have hB : B.card ≤ M * D.card := by
    calc
      _ ≤ ∑ d ∈ Icc 1 M, (univ.filter (fun w : G => d • w ∈ D)).card := card_biUnion_le
      _ = ∑ _d ∈ Icc 1 M, D.card := by
        apply sum_congr rfl
        intro d hd
        exact e142L410 D d (hbij d (mem_Icc.mp hd).1 (mem_Icc.mp hd).2)
      _ = _ := by simp
  by_contra! h
  have hall : (univ : Finset G) ⊆ B := by
    intro w hw
    obtain ⟨d, hd, hbad⟩ := h w
    exact mem_biUnion.mpr ⟨d, hd, mem_filter.mpr ⟨mem_univ _, hbad⟩⟩
  have hc := card_le_card hall
  simp only [card_univ] at hc
  omega
variable [AddCommGroup H] [Fintype H]
lemma e142L429 (B : Finset (G × H)) (Q : Finset H) :
    (∑ a : H, (B.filter (fun p => p.2 - a ∈ Q)).card) = B.card * Q.card := by
  have hcount (y : H) : (∑ a : H, if y - a ∈ Q then (1 : ℕ) else 0) = Q.card := by
    calc
      _ = ∑ a : H, if a ∈ Q then (1 : ℕ) else 0 :=
        Equiv.sum_comp (Equiv.subLeft y) (fun a => if a ∈ Q then (1 : ℕ) else 0)
      _ = _ := by simp
  simp only [card_filter]
  rw [sum_comm]
  simp only [hcount, sum_const, smul_eq_mul]
theorem e142L140 (B : Finset (G × H)) (Q : Finset H) :
    ∃ a : H, B.card * Q.card ≤
      Fintype.card H * (B.filter (fun p => p.2 - a ∈ Q)).card := by
  obtain ⟨a, _ha, hmax⟩ := exists_max_image (univ : Finset H)
    (fun a => (B.filter (fun p => p.2 - a ∈ Q)).card) univ_nonempty
  refine ⟨a, ?_⟩
  calc
    _ = ∑ b : H, (B.filter (fun p => p.2 - b ∈ Q)).card :=
      (e142L429 B Q).symm
    _ ≤ ∑ _b : H, (B.filter (fun p => p.2 - a ∈ Q)).card :=
      sum_le_sum (fun b hb => hmax b hb)
    _ = _ := by simp
end
section
open Finset
open scoped Pointwise
open Classical
variable {G : Type*} [AddCommGroup G]
def shortMultiples (w : G) (L : ℕ) : Finset G :=
  (range L).image (fun j => j • w)
lemma e142L298 (w : G) (L : ℕ) (x : G) :
    x ∈ shortMultiples w L ↔ ∃ j < L, j • w = x := by
  simp only [shortMultiples, mem_image, mem_range]
lemma e142L417 (w : G) (L k : ℕ) (y : G)
    (hy : y ∈ k • shortMultiples w L) :
    ∃ n : ℕ, n ≤ k * (L - 1) ∧ y = n • w := by
  induction k generalizing y with
  | zero =>
    have hy0 : y = 0 := by simpa using hy
    exact ⟨0, by simp, by simpa using hy0⟩
  | succ k ih =>
    rw [succ_nsmul'] at hy
    obtain ⟨u, hu, v, hv, rfl⟩ := mem_add.mp hy
    obtain ⟨j, hj, rfl⟩ := (e142L298 w L u).mp hu
    obtain ⟨n, hn, rfl⟩ := ih v hv
    refine ⟨j + n, ?_, ?_⟩
    · calc
        j + n ≤ (L - 1) + k * (L - 1) :=
          Nat.add_le_add (Nat.le_sub_one_of_lt hj) hn
        _ = (k + 1) * (L - 1) := by ring
    · rw [add_nsmul]
lemma e142L416 (D : Finset G) (w : G) (M k L : ℕ)
    (hneg : ∀ y ∈ D, -y ∈ D)
    (hbound : k * (L - 1) ≤ M)
    (havoid : ∀ d ∈ Icc 1 M, d • w ∉ D)
    (y : G) (hyD : y ∈ D) (hy : y ∈ k • shortMultiples w L - k • shortMultiples w L) :
    y = 0 := by
  obtain ⟨u, hu, v, hv, rfl⟩ := mem_sub.mp hy
  obtain ⟨m, hm, rfl⟩ := e142L417 w L k u hu
  obtain ⟨n, hn, rfl⟩ := e142L417 w L k v hv
  have hmM := hm.trans hbound
  have hnM := hn.trans hbound
  rcases le_total m n with hmn | hnm
  · by_cases he : m = n
    · simp only [he, sub_self]
    · have hd : 1 ≤ n - m := by omega
      have hdM : n - m ≤ M := (Nat.sub_le _ _).trans hnM
      have hn' : n = m + (n - m) := (Nat.add_sub_of_le hmn).symm
      have hz : -(m • w - n • w) = (n - m) • w := by
        conv_lhs => rw [hn', add_nsmul]
        abel
      have hmem := hneg _ hyD
      rw [hz] at hmem
      exact (havoid (n - m) (mem_Icc.mpr ⟨hd, hdM⟩) hmem).elim
  · by_cases he : m = n
    · simp only [he, sub_self]
    · have hd : 1 ≤ m - n := by omega
      have hdM : m - n ≤ M := (Nat.sub_le _ _).trans hmM
      have hm' : m = n + (m - n) := (Nat.add_sub_of_le hnm).symm
      have hz : m • w - n • w = (m - n) • w := by
        conv_lhs => rw [hm', add_nsmul]
        abel
      rw [hz] at hyD
      exact (havoid (m - n) (mem_Icc.mpr ⟨hd, hdM⟩) hyD).elim
variable {p : ℕ} [Fact p.Prime]
local instance remote_AP4_CyclicSlices : DecidableEq (ZMod p) := Classical.decEq _
lemma e142L347 (M : ℕ) (hMp : M < p) (d : ℕ)
    (hd : 1 ≤ d) (hdM : d ≤ M) :
    Function.Bijective (fun x : ZMod p => d • x) := by
  have hnd : ¬ p ∣ d := Nat.not_dvd_of_pos_of_lt hd (hdM.trans_lt hMp)
  have hc : d.Coprime p := ((Nat.Prime.coprime_iff_not_dvd (Fact.out : p.Prime)).2 hnd).symm
  have hu : IsUnit (d : ZMod p) := (ZMod.isUnit_iff_coprime d p).2 hc
  simpa only [Nat.cast_smul_eq_nsmul] using
    (IsUnit.smul_bijective (β := ZMod p) hu)
lemma e142L415 (w : ZMod p) (hw : w ≠ 0) (L : ℕ) (hL : L ≤ p) :
    (shortMultiples w L).card = L := by
  unfold shortMultiples
  have hinj : Set.InjOn (fun j : ℕ => j • w) (range L : Set ℕ) := by
    intro i hi j hj he
    have hi' : i < p := (mem_range.mp hi).trans_le hL
    have hj' : j < p := (mem_range.mp hj).trans_le hL
    have hmul : (i : ZMod p) * w = (j : ZMod p) * w := by
      simpa only [nsmul_eq_mul] using he
    have hc := mul_right_cancel₀ hw hmul
    have hv := congrArg ZMod.val hc
    simpa only [ZMod.val_natCast_of_lt hi', ZMod.val_natCast_of_lt hj'] using hv
  exact (card_image_of_injOn hinj).trans (card_range L)
theorem e142L151 (D : Finset (ZMod p))
    (h0 : 0 ∈ D) (hneg : ∀ y ∈ D, -y ∈ D)
    (M k L : ℕ) (hM : 1 ≤ M) (hbudget : M * D.card < p)
    (hL : L ≤ p) (hbound : k * (L - 1) ≤ M) :
    ∃ w : ZMod p, w ≠ 0 ∧ (shortMultiples w L).card = L ∧
      ∀ y ∈ D, y ∈ k • shortMultiples w L - k • shortMultiples w L → y = 0 := by
  have hD : 1 ≤ D.card := card_pos.mpr ⟨0, h0⟩
  have hMp : M < p :=
    (calc M = M * 1 := by omega
          _ ≤ M * D.card := Nat.mul_le_mul_left M hD).trans_lt hbudget
  obtain ⟨w, hw⟩ := e142L135 D M
    (e142L347 M hMp) (by simpa only [ZMod.card] using hbudget)
  have hne : w ≠ 0 := by
    intro he
    have h := hw 1 (mem_Icc.mpr ⟨le_rfl, hM⟩)
    exact h (by simpa only [one_nsmul, he] using h0)
  exact ⟨w, hne, e142L415 w hne L hL,
    fun y hy hyQ => e142L416 D w M k L hneg hbound hw y hy hyQ⟩
end
section
open scoped Pointwise
open Classical
variable {G H : Type*} [AddCommGroup G] [AddCommGroup H]
theorem e142L253 (B : Finset (G × H))
    (hB : Set.InjOn Prod.fst (B : Set (G × H))) (hne : B.Nonempty)
    (K : ℚ≥0) (hsmall : ((B - B).card : ℚ≥0) ≤ K * B.card) (m : ℕ) :
    ((horizontalFiber (m • B - m • B) 0).card : ℚ≥0) ≤ K ^ (m + m + 1) := by
  have hb : (0 : ℚ≥0) < B.card := by exact_mod_cast hne.card_pos
  have hr : ((B - B).card : ℚ≥0) / B.card ≤ K := (div_le_iff₀ hb).mpr hsmall
  have hpr := Finset.pluennecke_ruzsa_inequality_nsmul_sub_nsmul_sub hne B (m + 1) m
  have he : m + 1 + m = m + m + 1 := by omega
  rw [he] at hpr
  have hs : B + (m • B - m • B) = (m + 1) • B - m • B := by
    rw [succ_nsmul, add_comm (m • B) B, add_sub_assoc]
  have hg : ((B + (m • B - m • B)).card : ℚ≥0) ≤ K ^ (m + m + 1) * B.card := by
    rw [hs]
    exact hpr.trans (mul_le_mul_of_nonneg_right
      (pow_le_pow_left₀ (by positivity) hr _) (by positivity))
  have hv : (B.card : ℚ≥0) * (horizontalFiber (m • B - m • B) 0).card ≤
      ((B + (m • B - m • B)).card : ℚ≥0) := by
    exact_mod_cast e142L248 B (m • B - m • B) hB
  apply (mul_le_mul_iff_right₀ hb).mp
  simpa only [mul_comm (K ^ (m + m + 1)) (B.card : ℚ≥0)] using hv.trans hg
end
section
open Finset
open scoped Pointwise
open Classical
variable {G H : Type*} [AddCommGroup G] [AddCommGroup H]
lemma e142L161 (A : Finset G) (φ : G → H) :
    (finiteGraph A φ).card = A.card :=
  card_image_of_injective _ (fun _ _ h => congrArg Prod.fst h)
lemma e142L449 (F : Finset (G × H)) (y : H)
    (hy : y ∈ horizontalFiber (F - F) 0) :
    -y ∈ horizontalFiber (F - F) 0 := by
  apply (e142L296 _ _ _).mpr
  have hmem := (e142L296 (F - F) 0 y).mp hy
  obtain ⟨a, ha, b, hb, he⟩ := mem_sub.mp hmem
  have h := sub_mem_sub hb ha
  have he' : b - a = (0, -y) := by
    calc
      b - a = -(a - b) := by abel
      _ = -(0, y) := by rw [he]
      _ = (0, -y) := by ext <;> simp
  rwa [he'] at h
variable [Fintype G] {p : ℕ} [Fact p.Prime]
local instance remote_AP4_FreimanSlice : DecidableEq (ZMod p) := Classical.decEq _
theorem e142L138 (A : Finset G) (hA : A.Nonempty)
    (φ : G → ZMod p) (k M L : ℕ)
    (hbudget : M * (horizontalFiber
      (k • finiteGraph A φ - k • finiteGraph A φ) 0).card < p)
    (hL : L ≤ p) (hbound : k * (L - 1) ≤ M) :
    ∃ C ⊆ A, IsAddFreimanHom k (C : Set G) Set.univ φ ∧
      A.card * L ≤ p * C.card := by
  let B := finiteGraph A φ
  let D := horizontalFiber (k • B - k • B) 0
  have hB : B.Nonempty := hA.image _
  have h0 : (0 : ZMod p) ∈ D := by
    apply (e142L296 _ _ _).mpr
    obtain ⟨z, hz⟩ := (show (k • B).Nonempty from hB.nsmul)
    exact mem_sub.mpr ⟨z, hz, z, hz, by ext <;> simp⟩
  have hneg : ∀ y ∈ D, -y ∈ D :=
    fun y hy => e142L449 (k • B) y hy
  have hex : ∃ w : ZMod p, (shortMultiples w L).card = L ∧
      ∀ y ∈ D, y ∈ k • shortMultiples w L - k • shortMultiples w L → y = 0 := by
    by_cases hM : M = 0
    · refine ⟨1, e142L415 1 one_ne_zero L hL, ?_⟩
      intro y hy hyQ
      apply e142L416 D 1 M k L hneg hbound ?_ y hy hyQ
      intro d hd
      have hds := mem_Icc.mp hd
      omega
    · obtain ⟨w, _hw, hcard, hsep⟩ := e142L151 D h0 hneg
        M k L (by omega) hbudget hL hbound
      exact ⟨w, hcard, hsep⟩
  obtain ⟨w, hQcard, hsep⟩ := hex
  let Q := shortMultiples w L
  obtain ⟨a, ha⟩ := e142L140 B Q
  let C := A.filter (fun x => φ x - a ∈ Q)
  have hCA : C ⊆ A := filter_subset _ _
  have hslice : (B.filter (fun v => v.2 - a ∈ Q)) = finiteGraph C φ := by
    dsimp [B]
    ext ⟨x, y⟩
    simp only [mem_filter, e142L294, C]
    constructor
    · rintro ⟨⟨hx, hxy⟩, hyQ⟩
      exact ⟨⟨hx, by simpa only [hxy] using hyQ⟩, hxy⟩
    · rintro ⟨⟨hx, hxQ⟩, hxy⟩
      exact ⟨⟨hx, hxy⟩, by simpa only [← hxy] using hxQ⟩
  have hFreiman : IsAddFreimanHom k (C : Set G) Set.univ φ := by
    apply e142L213 C A hCA φ k Q a
    · intro x hx
      exact (mem_filter.mp hx).2
    · intro y hy hyQ
      exact hsep y hy hyQ
  refine ⟨C, hCA, hFreiman, ?_⟩
  have hcardB : B.card = A.card := e142L161 A φ
  have hcardQ : Q.card = L := hQcard
  have hcardC : (B.filter (fun v => v.2 - a ∈ Q)).card = C.card := by
    rw [hslice, e142L161]
  simpa only [hcardB, hcardQ, hcardC, ZMod.card] using ha
theorem e142L217 (A : Finset G) (hA : A.Nonempty)
    (φ : G → ZMod p) (k : ℕ) (hk : 1 ≤ k) :
    ∃ C ⊆ A, IsAddFreimanHom k (C : Set G) Set.univ φ ∧
      A.card ≤ k * (horizontalFiber
        (k • finiteGraph A φ - k • finiteGraph A φ) 0).card * C.card := by
  let B := finiteGraph A φ
  let D := horizontalFiber (k • B - k • B) 0
  have hB : B.Nonempty := hA.image _
  have h0 : (0 : ZMod p) ∈ D := by
    apply (e142L296 _ _ _).mpr
    obtain ⟨z, hz⟩ := (show (k • B).Nonempty from hB.nsmul)
    exact mem_sub.mpr ⟨z, hz, z, hz, by ext <;> simp⟩
  let d := D.card
  have hd : 0 < d := card_pos.mpr ⟨0, h0⟩
  have hp : 0 < p := (Fact.out : p.Prime).pos
  let M := (p - 1) / d
  let L := M / k + 1
  have hrem : (p - 1) % d < d := Nat.mod_lt _ hd
  have hdiv : (p - 1) % d + d * M = p - 1 := Nat.mod_add_div _ _
  have hbudget : M * d < p := by
    rw [Nat.mul_comm M d]
    omega
  have hMle : M ≤ p - 1 := Nat.div_le_self _ _
  have hL : L ≤ p := by
    have h := Nat.div_le_self M k
    dsimp [L]
    omega
  have hbound : k * (L - 1) ≤ M := by
    dsimp [L]
    have h := Nat.mod_add_div M k
    omega
  have hcover : p ≤ k * d * L := by
    have hpcover : p ≤ d * (M + 1) := by
      rw [Nat.mul_add, Nat.mul_one]
      omega
    have hrk : M % k < k := Nat.mod_lt _ hk
    have hdk : M % k + k * (M / k) = M := Nat.mod_add_div _ _
    have hkcover : M + 1 ≤ k * L := by
      dsimp [L]
      rw [Nat.mul_add, Nat.mul_one]
      omega
    calc
      p ≤ d * (M + 1) := hpcover
      _ ≤ d * (k * L) := Nat.mul_le_mul_left d hkcover
      _ = k * d * L := by ring
  obtain ⟨C, hCA, hFreiman, hmass⟩ :=
    e142L138 A hA φ k M L hbudget hL hbound
  refine ⟨C, hCA, hFreiman, ?_⟩
  have hmass' : A.card * L ≤ (k * d * C.card) * L := by
    calc
      A.card * L ≤ p * C.card := hmass
      _ ≤ (k * d * L) * C.card := Nat.mul_le_mul_right C.card hcover
      _ = (k * d * C.card) * L := by ring
  have hLpos : 0 < L := Nat.succ_pos _
  exact (mul_le_mul_iff_left₀ hLpos).mp hmass'
theorem e142L216 (A : Finset G) (hA : A.Nonempty)
    (φ : G → ZMod p) (k : ℕ) (hk : 1 ≤ k) (K : ℚ≥0)
    (hsmall : ((finiteGraph A φ - finiteGraph A φ).card : ℚ≥0) ≤
      K * (finiteGraph A φ).card) :
    ∃ C ⊆ A, IsAddFreimanHom k (C : Set G) Set.univ φ ∧
      (A.card : ℚ≥0) ≤ (k : ℚ≥0) * K ^ (k + k + 1) * C.card := by
  obtain ⟨C, hCA, hFreiman, hmass⟩ := e142L217 A hA φ k hk
  have hvertical := e142L253 (finiteGraph A φ)
    (e142L163 A φ) (hA.image _) K hsmall k
  have hm : (A.card : ℚ≥0) ≤ (k : ℚ≥0) *
      (horizontalFiber (k • finiteGraph A φ - k • finiteGraph A φ) 0).card * C.card := by
    exact_mod_cast hmass
  refine ⟨C, hCA, hFreiman, hm.trans ?_⟩
  exact mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_left hvertical (by positivity)) (by positivity)
end
section
open Finset
open scoped Pointwise
open Classical
variable {n : ℕ} [NeZero n]
local instance cyclicIntegerRestrictionDecidableEq : DecidableEq (ZMod n) :=
  Classical.decEq _
theorem e142L100
    (A : Finset (ZMod n)) (hA : A.Nonempty) (φ : ZMod n → ZMod n)
    (k : ℕ) (hk : 1 ≤ k) (K : ℚ≥0)
    (hsmall : ((finiteGraph A φ - finiteGraph A φ).card : ℚ≥0) ≤
      K * (finiteGraph A φ).card) :
    ∃ D ⊆ A, IsAddFreimanHom k (D : Set (ZMod n)) Set.univ (fun h => ((φ h).val : ℤ)) ∧
      (A.card : ℚ≥0) ≤ (k : ℚ≥0) * (4 * K) ^ (k + k + 1) * D.card := by
  obtain ⟨q, hq, hprime⟩ := Nat.exists_infinite_primes (k * n)
  letI : Fact q.Prime := ⟨hprime⟩
  letI : DecidableEq (ZMod q) := Classical.decEq _
  let ψ : ZMod n → ZMod q := fun x => cyclicResidueRecode q (φ x)
  have hdiff : (finiteGraph A ψ - finiteGraph A ψ).card ≤
      4 * (finiteGraph A φ - finiteGraph A φ).card := by
    convert e142L164 n q A φ using 1 <;>
      congr! (transparency := .default)
  have hdiffQ : ((finiteGraph A ψ - finiteGraph A ψ).card : ℚ≥0) ≤
      4 * ((finiteGraph A φ - finiteGraph A φ).card : ℚ≥0) := by
    exact_mod_cast hdiff
  have hsmallψ : ((finiteGraph A ψ - finiteGraph A ψ).card : ℚ≥0) ≤
      (4 * K) * (finiteGraph A ψ).card := by
    calc
      _ ≤ 4 * ((finiteGraph A φ - finiteGraph A φ).card : ℚ≥0) := hdiffQ
      _ ≤ 4 * (K * (finiteGraph A φ).card) :=
        mul_le_mul_of_nonneg_left hsmall (by positivity)
      _ = _ := by simp only [e142L161]; ring
  obtain ⟨D, hDA, hF, hmass⟩ :=
    e142L216 A hA ψ k hk (4 * K) hsmallψ
  refine ⟨D, hDA, ?_, hmass⟩
  exact e142L208 D φ k (by omega) hq hF
end
section
open Finset
open scoped Pointwise
open Classical
variable {G H J : Type*} [AddCommGroup G] [AddCommGroup H] [AddCommGroup J]
variable [DecidableEq G] [DecidableEq H] [DecidableEq J]
lemma e142L255 (e : G ≃+ H) (A B : Finset G) :
    (A - B).image e = A.image e - B.image e := by
  ext y
  constructor
  · intro hy
    obtain ⟨x, hx, rfl⟩ := mem_image.mp hy
    obtain ⟨a, ha, b, hb, rfl⟩ := mem_sub.mp hx
    exact mem_sub.mpr ⟨e a, mem_image.mpr ⟨a, ha, rfl⟩,
      e b, mem_image.mpr ⟨b, hb, rfl⟩, (map_sub e a b).symm⟩
  · intro hy
    obtain ⟨u, hu, v, hv, rfl⟩ := mem_sub.mp hy
    obtain ⟨a, ha, rfl⟩ := mem_image.mp hu
    obtain ⟨b, hb, rfl⟩ := mem_image.mp hv
    exact mem_image.mpr ⟨a - b, sub_mem_sub ha hb, map_sub e a b⟩
lemma e142L257 (e : G ≃+ H) (A B : Finset G) :
    (A.image e - B.image e).card = (A - B).card := by
  rw [← e142L255]
  exact card_image_of_injective _ e.injective
lemma e142L251 (A : Finset G) (φ : G → H) (B : Finset (G × H))
    (hB : B ⊆ finiteGraph A φ) : B = finiteGraph (B.image Prod.fst) φ := by
  ext ⟨x, y⟩
  constructor
  · intro hp
    have hφ := ((e142L294 A φ x y).mp (hB hp)).2
    exact (e142L294 _ φ x y).mpr ⟨mem_image.mpr ⟨(x, y), hp, rfl⟩, hφ⟩
  · intro hp
    obtain ⟨hx, hφ⟩ := (e142L294 _ φ x y).mp hp
    obtain ⟨⟨a, b⟩, hab, he⟩ := mem_image.mp hx
    change a = x at he
    subst a
    have hb := ((e142L294 A φ x b).mp (hB hab)).2
    have heq : b = y := hb.symm.trans hφ
    simpa only [heq] using hab
lemma e142L252 (A : Finset G) (φ : G → H) (B : Finset (G × H))
    (hB : B ⊆ finiteGraph A φ) : B.card = (B.image Prod.fst).card := by
  have h := congrArg Finset.card (e142L251 A φ B hB)
  simpa only [e142L161] using h
lemma e142L162 (e : H ≃+ J) (A : Finset G) (φ : G → H) :
    (finiteGraph A φ).image (AddEquiv.prodCongr (AddEquiv.refl G) e) =
      finiteGraph A (fun x => e (φ x)) := by
  ext ⟨x, y⟩
  constructor
  · intro hp
    obtain ⟨⟨u, v⟩, huv, he⟩ := mem_image.mp hp
    change (u, e v) = (x, y) at he
    have hx : u = x := congrArg Prod.fst he
    have hy : e v = y := congrArg Prod.snd he
    subst u
    obtain ⟨hu, hv⟩ := (e142L294 A φ x v).mp huv
    exact (e142L294 A (fun x => e (φ x)) x y).mpr ⟨hu, (congrArg e hv).trans hy⟩
  · intro hp
    obtain ⟨hx, hy⟩ := (e142L294 A (fun x => e (φ x)) x y).mp hp
    refine mem_image.mpr ⟨(x, φ x), (e142L294 A φ x (φ x)).mpr ⟨hx, rfl⟩, ?_⟩
    exact Prod.ext rfl hy
end
section
lemma e142L215 (p a d c K η : ℝ)
    (ha : 0 < a) (hc : 0 ≤ c) (hK : 0 ≤ K) (hη : 0 ≤ η)
    (hsize : η ^ 9 * p ≤ 8 * a)
    (hdiff : η ^ 72 * d ≤ 524288 * p) (hquot : K * a = d)
    (hslice : a ≤ 6 * K ^ 13 * c) :
    η ^ 1062 * p ≤ 3 * (2 : ℝ) ^ 290 * c := by
  have hprod : (η ^ 81 * K) * a ≤ 4194304 * a := by
    calc
      _ = η ^ 9 * (η ^ 72 * d) := by rw [← hquot]; ring
      _ ≤ η ^ 9 * (524288 * p) := mul_le_mul_of_nonneg_left hdiff (pow_nonneg hη _)
      _ = 524288 * (η ^ 9 * p) := by ring
      _ ≤ 524288 * (8 * a) := mul_le_mul_of_nonneg_left hsize (by norm_num)
      _ = _ := by ring
  have hk : η ^ 81 * K ≤ 4194304 := (mul_le_mul_iff_left₀ ha).mp hprod
  have hpower : (η ^ 81 * K) ^ 13 ≤ (4194304 : ℝ) ^ 13 :=
    pow_le_pow_left₀ (mul_nonneg (pow_nonneg hη _) hK) hk 13
  calc
    _ = η ^ 1053 * (η ^ 9 * p) := by ring
    _ ≤ η ^ 1053 * (8 * a) := mul_le_mul_of_nonneg_left hsize (pow_nonneg hη _)
    _ ≤ η ^ 1053 * (8 * (6 * K ^ 13 * c)) :=
      mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hslice (by norm_num))
        (pow_nonneg hη _)
    _ = 48 * (η ^ 81 * K) ^ 13 * c := by ring
    _ ≤ 48 * (4194304 : ℝ) ^ 13 * c :=
      mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hpower (by norm_num)) hc
    _ = _ := by
      rw [show (4194304 : ℝ) = (2 : ℝ) ^ 22 by norm_num, ← pow_mul]
      change 48 * (2 : ℝ) ^ 286 * c = 3 * (2 : ℝ) ^ 290 * c
      rw [show (290 : ℕ) = 286 + 4 by rfl, pow_add, show (2 : ℝ) ^ 4 = 16 by norm_num]
      ring
lemma e142L212 (δ p c : ℝ) (hδ : 0 < δ) (hδ1 : δ ≤ 1)
    (hp : 0 < p) (hc : 0 ≤ c)
    (hmass : (δ ^ 8 / 2) ^ 1062 * p ≤ 3 * (2 : ℝ) ^ 290 * c) :
    (δ / 2) ^ 10000 ≤ c / p := by
  have hid : (δ ^ 8 / 2) ^ 1062 = δ ^ 8496 / (2 : ℝ) ^ 1062 := by
    rw [div_pow, ← pow_mul]
  have hclean : δ ^ 8496 * p ≤ (3 * (2 : ℝ) ^ 290 * c) * (2 : ℝ) ^ 1062 := by
    apply (div_le_iff₀ (pow_pos (by norm_num : (0 : ℝ) < 2) 1062)).mp
    simpa only [hid, div_mul_eq_mul_div] using hmass
  have hcoeffeq : (3 * (2 : ℝ) ^ 290 * c) * (2 : ℝ) ^ 1062 =
      3 * (2 : ℝ) ^ 1352 * c := by
    rw [show (1352 : ℕ) = 290 + 1062 by rfl, pow_add]
    ring
  rw [hcoeffeq] at hclean
  have hsmall : δ ^ 1504 ≤ 1 := by
    simpa only [one_pow] using pow_le_pow_left₀ hδ.le hδ1 1504
  have hexponent : δ ^ 10000 ≤ δ ^ 8496 := by
    calc
      _ = δ ^ 8496 * δ ^ 1504 := by rw [← pow_add]
      _ ≤ δ ^ 8496 * 1 := mul_le_mul_of_nonneg_left hsmall (pow_nonneg hδ.le _)
      _ = _ := mul_one _
  have hcoefficient : (3 : ℝ) * 2 ^ 1352 ≤ (2 : ℝ) ^ 10000 := by
    have h3 : (3 : ℝ) ≤ (2 : ℝ) ^ 8648 := by
      exact (by norm_num : (3 : ℝ) ≤ 2 ^ 2).trans
        (pow_le_pow_right₀ (by norm_num : (1 : ℝ) ≤ 2) (by norm_num : 2 ≤ 8648))
    calc
      _ ≤ (2 : ℝ) ^ 8648 * 2 ^ 1352 :=
        mul_le_mul_of_nonneg_right h3 (by positivity)
      _ = _ := by rw [← pow_add]
  have hmain : δ ^ 10000 * p ≤ (2 : ℝ) ^ 10000 * c :=
    (mul_le_mul_of_nonneg_right hexponent hp.le).trans
      (hclean.trans (mul_le_mul_of_nonneg_right hcoefficient hc))
  apply (le_div_iff₀ hp).mpr
  have hdiv : (δ ^ 10000 * p) / (2 : ℝ) ^ 10000 ≤ c := by
    apply (div_le_iff₀ (pow_pos (by norm_num : (0 : ℝ) < 2) 10000)).mpr
    simpa only [mul_comm] using hmain
  simpa only [div_pow, div_mul_eq_mul_div] using hdiv
end
section
lemma e142L314 (a c : ℕ) (K : ℚ≥0)
    (h : (a : ℚ≥0) ≤ 6 * K ^ 13 * c) :
    (a : ℝ) ≤ 6 * (K : ℝ) ^ 13 * c := by
  have hr : (((a : ℚ≥0) : ℝ)) ≤ ((6 * K ^ 13 * c : ℚ≥0) : ℝ) :=
    NNRat.cast_mono (K := ℝ) h
  simpa only [NNRat.cast_natCast, NNRat.cast_mul, NNRat.cast_ofNat, NNRat.cast_pow] using hr
lemma e142L313 (a d : ℕ) (K : ℚ≥0)
    (h : K * (a : ℚ≥0) = (d : ℚ≥0)) :
    (K : ℝ) * (a : ℝ) = (d : ℝ) := by
  have hr := congrArg (fun x : ℚ≥0 => (x : ℝ)) h
  simpa only [NNRat.cast_mul, NNRat.cast_natCast] using hr
end
section
open Finset
open scoped ComplexConjugate
open Classical
variable {G : Type*} [AddCommGroup G] [Fintype G]
def meanCharacter (A : Finset G) (χ : AddChar G ℂ) : ℂ :=
  𝔼 a : ↥A, χ a.val
def rieszCoeff (A : Finset G) (Λ : Finset (AddChar G ℂ)) (c : ℝ)
    (χ : AddChar G ℂ) : ℂ :=
  if χ ∈ Λ then (c : ℂ) * conj (meanCharacter A χ) else 0
def rieszProduct (A : Finset G) (Λ : Finset (AddChar G ℂ)) (c : ℝ) (x : G) : ℝ :=
  ∏ χ : AddChar G ℂ, (1 + (rieszCoeff A Λ c χ * χ x).re)
lemma e142L291 (A : Finset G) (hA : A.Nonempty) (χ : AddChar G ℂ) :
    ‖meanCharacter A χ‖ ≤ 1 := by
  letI : Nonempty ↥A := ⟨⟨hA.choose, hA.choose_spec⟩⟩
  calc
    _ ≤ 𝔼 a : ↥A, ‖χ a.val‖ := e142L52 _
    _ = 1 := by simp only [χ.norm_apply, Fintype.expect_const]
lemma e142L383 (A : Finset G) (hA : A.Nonempty)
    (Λ : Finset (AddChar G ℂ)) (c : ℝ) (hc : 0 ≤ c) (χ : AddChar G ℂ) :
    ‖rieszCoeff A Λ c χ‖ ≤ c := by
  by_cases hχ : χ ∈ Λ
  · rw [rieszCoeff, if_pos hχ, norm_mul, Complex.norm_real, Real.norm_eq_abs,
      abs_of_nonneg hc, Complex.norm_conj]
    simpa only [mul_one] using mul_le_mul_of_nonneg_left (e142L291 A hA χ) hc
  · simpa only [rieszCoeff, if_neg hχ, norm_zero] using hc
lemma e142L386 (A : Finset G) (hA : A.Nonempty)
    (Λ : Finset (AddChar G ℂ)) (c : ℝ) (hc : 0 ≤ c) (χ : AddChar G ℂ) (x : G) :
    |(rieszCoeff A Λ c χ * χ x).re| ≤ c := by
  calc
    _ ≤ ‖rieszCoeff A Λ c χ * χ x‖ := Complex.abs_re_le_norm _
    _ = ‖rieszCoeff A Λ c χ‖ := by rw [norm_mul, χ.norm_apply, mul_one]
    _ ≤ c := e142L383 A hA Λ c hc χ
lemma e142L385 (A : Finset G) (hA : A.Nonempty)
    (Λ : Finset (AddChar G ℂ)) (c : ℝ) (hc : 0 ≤ c) (hc1 : c < 1) (x : G) :
    0 < rieszProduct A Λ c x := by
  apply prod_pos
  intro χ _
  have h := (abs_le.mp (e142L386 A hA Λ c hc χ x)).1
  linarith only [h, hc1]
lemma e142L384 (A : Finset G) (Λ : Finset (AddChar G ℂ))
    (hΛ : AddDissociated (Λ : Set (AddChar G ℂ))) (c : ℝ) :
    (𝔼 x : G, rieszProduct A Λ c x) = 1 := by
  have hsupport : {χ | rieszCoeff A Λ c χ ≠ 0} ⊆ (Λ : Set (AddChar G ℂ)) := by
    intro χ hχ
    by_contra hn
    change χ ∉ Λ at hn
    change rieszCoeff A Λ c χ ≠ 0 at hχ
    exact hχ (by simp only [rieszCoeff, if_neg hn])
  have hd := AddDissociated.subset hsupport hΛ
  have h := AddDissociated.randomisation (fun _ : AddChar G ℂ => (1 : ℝ))
    (rieszCoeff A Λ c) hd
  simpa only [rieszProduct, prod_const_one] using h
lemma e142L387 (A : Finset G) (Λ : Finset (AddChar G ℂ))
    (c : ℝ) (χ : AddChar G ℂ) (hχ : χ ∈ Λ) :
    (𝔼 a : ↥A, (rieszCoeff A Λ c χ * χ a.val).re) = c * Complex.normSq (meanCharacter A χ) := by
  rw [← Complex.re_expect, ← mul_expect]
  change (rieszCoeff A Λ c χ * meanCharacter A χ).re = _
  rw [rieszCoeff, if_pos hχ, mul_assoc, ← Complex.normSq_eq_conj_mul_self]
  simp
end
section
open Finset
open scoped ComplexConjugate
open Classical
variable {G : Type*} [AddCommGroup G] [Fintype G]
lemma e142L191 {I : Type*} [Fintype I] (f : I → G → ℂ) (χ : AddChar G ℂ) :
    fourierCoeff (fun x => 𝔼 i : I, f i x) χ = 𝔼 i : I, fourierCoeff (f i) χ := by
  simp only [fourierCoeff, mul_expect]
  rw [expect_comm]
def complexTranslateAverage (A : Finset G) (f : G → ℂ) (x : G) : ℂ :=
  𝔼 a : ↥A, f (x - a.val)
lemma e142L185 (A : Finset G) (f : G → ℂ) (χ : AddChar G ℂ) :
    fourierCoeff (complexTranslateAverage A f) χ =
      conj (meanCharacter A χ) * fourierCoeff f χ := by
  change fourierCoeff (fun x => 𝔼 a : ↥A, f (x - a.val)) χ = _
  rw [e142L191]
  have hshift (a : ↥A) : fourierCoeff (fun x => f (x - a.val)) χ =
      conj (χ a.val) * fourierCoeff f χ := by
    simpa only [sub_eq_add_neg, AddChar.map_neg_eq_conj] using e142L195 f (-a.val) χ
  simp_rw [hshift]
  rw [← expect_mul]
  have hc : (𝔼 a : ↥A, conj (χ a.val)) = conj (meanCharacter A χ) :=
    (map_expect (starRingEnd ℂ) (fun a : ↥A => χ a.val) univ).symm
  rw [hc]
lemma e142L183 (A : Finset G) (f : G → ℂ) (χ : AddChar G ℂ) :
    fourierCoeff (fun x => 𝔼 a : ↥A, f (x + a.val)) χ =
      meanCharacter A χ * fourierCoeff f χ := by
  rw [e142L191]
  simp_rw [e142L195]
  rw [← expect_mul]
  rfl
def lopezRossAverage (A : Finset G) (f : G → ℂ) (x : G) : ℂ :=
  𝔼 a : ↥A, complexTranslateAverage A f (x + a.val)
lemma e142L192 (A : Finset G) (f : G → ℂ) (χ : AddChar G ℂ) :
    fourierCoeff (lopezRossAverage A f) χ =
      (Complex.normSq (meanCharacter A χ) : ℂ) * fourierCoeff f χ := by
  change fourierCoeff (fun x => 𝔼 a : ↥A, complexTranslateAverage A f (x + a.val)) χ = _
  rw [e142L183, e142L185, ← mul_assoc, Complex.mul_conj]
lemma e142L194 (f : G → ℂ) (hf : ∀ x, ‖f x‖ ≤ 1) (χ : AddChar G ℂ) :
    ‖fourierCoeff f χ‖ ≤ 1 := by
  unfold fourierCoeff
  calc
    _ ≤ 𝔼 x : G, ‖conj (χ x) * f x‖ := e142L52 _
    _ ≤ 𝔼 _x : G, (1 : ℝ) := by
      apply expect_le_expect
      intro x _
      simpa only [norm_mul, Complex.norm_conj, χ.norm_apply, one_mul] using hf x
    _ = 1 := Fintype.expect_const _
end
section
open Finset
open scoped ComplexConjugate Pointwise
open Classical
variable {G : Type*} [AddCommGroup G] [Fintype G]
lemma e142L230 (A : Finset G) :
    density A = (A.card : ℝ) / (Fintype.card G : ℝ) := by
  simp [density, indicator, Fintype.expect_eq_sum_div_card]
lemma e142L234 (A : Finset G) (χ : AddChar G ℂ) :
    fourierCoeff (fun x => (indicator A x : ℂ)) χ =
      (density A : ℂ) * conj (meanCharacter A χ) := by
  have hsum : (∑ x : G, (indicator A x : ℂ) * conj (χ x)) =
      (A.card : ℂ) * conj (meanCharacter A χ) := by
    calc
      _ = ∑ x ∈ A, (indicator A x : ℂ) * conj (χ x) :=
        (sum_subset (subset_univ A) (fun x _ hx => by simp [indicator, hx])).symm
      _ = ∑ x ∈ A, conj (χ x) := by
        apply sum_congr rfl
        intro x hx
        simp [indicator, hx]
      _ = ∑ a : ↥A, conj (χ a.val) := (sum_coe_sort _ _).symm
      _ = (A.card : ℂ) * (𝔼 a : ↥A, conj (χ a.val)) := by
        simpa only [Fintype.card_coe] using
          (Fintype.card_mul_expect (fun a : ↥A => conj (χ a.val))).symm
      _ = _ := by
        have hc : (𝔼 a : ↥A, conj (χ a.val)) = conj (meanCharacter A χ) :=
          (map_expect (starRingEnd ℂ) (fun a : ↥A => χ a.val) univ).symm
        rw [hc]
  have hsum' : (∑ x : G, conj (χ x) * (indicator A x : ℂ)) =
      (A.card : ℂ) * conj (meanCharacter A χ) := by
    calc
      _ = ∑ x : G, (indicator A x : ℂ) * conj (χ x) :=
        sum_congr rfl (fun x _ => mul_comm _ _)
      _ = _ := hsum
  rw [fourierCoeff, Fintype.expect_eq_sum_div_card, hsum', e142L230]
  push_cast
  ring
lemma e142L237 (A : Finset G) :
    (∑ χ : AddChar G ℂ, Complex.normSq (fourierCoeff (fun x => (indicator A x : ℂ)) χ)) =
      density A := by
  rw [e142L204]
  unfold density
  apply expect_congr rfl
  intro x _
  by_cases hx : x ∈ A <;> simp [indicator, hx]
lemma e142L240 (A : Finset G) (hA : 0 < density A) :
    (∑ χ : AddChar G ℂ, Complex.normSq (meanCharacter A χ)) = 1 / density A := by
  have hm := e142L237 A
  simp_rw [e142L234, Complex.normSq_mul,
    Complex.normSq_conj, Complex.normSq_ofReal] at hm
  rw [← mul_sum] at hm
  have hp : density A *
      (density A * (∑ χ : AddChar G ℂ, Complex.normSq (meanCharacter A χ)) - 1) = 0 := by
    nlinarith only [hm]
  have he : density A * (∑ χ : AddChar G ℂ, Complex.normSq (meanCharacter A χ)) = 1 := by
    exact sub_eq_zero.mp ((mul_eq_zero.mp hp).resolve_left (ne_of_gt hA))
  apply (eq_div_iff (ne_of_gt hA)).mpr
  simpa only [mul_comm] using he
lemma e142L239 (A : Finset G) (hA : 0 < density A)
    (f : G → ℂ) (hf : ∀ x, ‖f x‖ ≤ 1) :
    (∑ χ : AddChar G ℂ, ‖fourierCoeff (lopezRossAverage A f) χ‖) ≤ 1 / density A := by
  calc
    _ = ∑ χ : AddChar G ℂ,
        Complex.normSq (meanCharacter A χ) * ‖fourierCoeff f χ‖ := by
      apply sum_congr rfl
      intro χ _
      rw [e142L192, norm_mul, Complex.norm_real,
        Real.norm_eq_abs, abs_of_nonneg (Complex.normSq_nonneg _)]
    _ ≤ ∑ χ : AddChar G ℂ, Complex.normSq (meanCharacter A χ) := by
      apply sum_le_sum
      intro χ _
      simpa only [mul_one] using mul_le_mul_of_nonneg_left
        (e142L194 f hf χ) (Complex.normSq_nonneg _)
    _ = _ := e142L240 A hA
def genericLopezRossDifference (A : Finset G) : G → ℂ :=
  lopezRossAverage A (fun x => (indicator (A - A) x : ℂ))
lemma e142L221 (A : Finset G) (hA : A.Nonempty) :
    genericLopezRossDifference A 0 = 1 := by
  letI : Nonempty ↥A := ⟨⟨hA.choose, hA.choose_spec⟩⟩
  have he (a b : ↥A) : (indicator (A - A) (a.val - b.val) : ℂ) = 1 := by
    simp only [indicator, if_pos (sub_mem_sub a.property b.property), Complex.ofReal_one]
  simp only [genericLopezRossDifference, lopezRossAverage, complexTranslateAverage, zero_add,
    he, Fintype.expect_const]
lemma e142L223 (A : Finset G) (x : G)
    (hx : x ∉ (A - A) - (A - A)) : genericLopezRossDifference A x = 0 := by
  have hn (a b : ↥A) : x + a.val - b.val ∉ A - A := by
    intro hm
    have hh := sub_mem_sub hm (sub_mem_sub a.property b.property)
    have he : (x + a.val - b.val) - (a.val - b.val) = x := by abel
    rw [he] at hh
    exact hx hh
  simp only [genericLopezRossDifference, lopezRossAverage, complexTranslateAverage,
    indicator, if_neg (hn _ _), Complex.ofReal_zero, expect_const_zero]
lemma e142L236 (A : Finset G) (x : G) :
    ‖(indicator A x : ℂ)‖ ≤ 1 := by
  by_cases hx : x ∈ A <;> simp [indicator, hx]
lemma e142L222 (A : Finset G) (hA : 0 < density A) :
    (∑ χ : AddChar G ℂ, ‖fourierCoeff (genericLopezRossDifference A) χ‖) ≤ 1 / density A :=
  e142L239 A hA _ (e142L236 (A - A))
end
section
open scoped ComplexConjugate
variable {p : ℕ} [NeZero p]
lemma e142L451 (ξ x : ZMod p) :
    (AddChar.zmodAddEquiv ξ) x = ZMod.stdAddChar (ξ * x) := by
  rfl
end
section
open Finset
open scoped Pointwise
open Classical
variable {n : ℕ} [NeZero n]
local instance complexIntegerFreimanGraphDecidableEq : DecidableEq (ZMod n) :=
  Classical.decEq _
theorem e142L31 (f : ZMod n → ℂ)
    (hf : ∀ x, ‖f x‖ ≤ 1) (δ : ℝ) (hδ : 0 < δ) (hδ1 : δ ≤ 1)
    (hE : δ ^ 8 ≤ complexCubicEnergy f) :
    ∃ (ξ : ZMod n → ZMod n) (D : Finset (ZMod n)), D.Nonempty ∧
      (δ / 4) ^ 10000 ≤ density D ∧
      IsAddFreimanHom 6 (D : Set (ZMod n)) Set.univ (fun h => ((ξ h).val : ℤ)) ∧
      (δ^8/2)^72*((finiteGraph D ξ-finiteGraph D ξ).card : ℝ) ≤ 524288*(n : ℝ) ∧
      ∀ h ∈ D, δ ^ 8 / 2 ≤ Complex.normSq
        (fourierCoeff (complexForwardDerivative f h) (AddChar.zmodAddEquiv (ξ h))) := by
  obtain ⟨H, φ, C, hCH, hcoeff, hsize, hdiff⟩ :=
    e142L34 f hf (δ ^ 8) (pow_pos hδ 8) hE
  simp only [ZMod.card] at hsize hdiff
  have hn : 0 < (n : ℝ) := by exact_mod_cast NeZero.pos n
  have hCgraph : C ⊆ finiteGraph H φ := hCH
  let A : Finset (ZMod n) := C.image Prod.fst
  have hcard : C.card = A.card := e142L252 H φ C hCgraph
  have hCr : 0 < (C.card : ℝ) := by
    have hpos : 0 < (δ ^ 8 / 2) ^ 9 * (n : ℝ) := by positivity
    linarith only [hsize, hpos]
  have hC : C.Nonempty := card_pos.mp (by exact_mod_cast hCr)
  have hA : A.Nonempty := hC.image _
  have hAr : 0 < (A.card : ℝ) := by exact_mod_cast hA.card_pos
  have hAn : 0 < (A.card : ℚ≥0) := by exact_mod_cast hA.card_pos
  let e : AddChar (ZMod n) ℂ ≃+ ZMod n := AddChar.zmodAddEquiv.symm
  let E : (ZMod n × AddChar (ZMod n) ℂ) ≃+ (ZMod n × ZMod n) :=
    AddEquiv.prodCongr (AddEquiv.refl (ZMod n)) e
  let ξ : ZMod n → ZMod n := fun h => e (φ h)
  have himage : C.image E = finiteGraph A ξ := by
    rw [e142L251 H φ C hCgraph]
    exact e142L162 e A φ
  have hdc : (finiteGraph A ξ - finiteGraph A ξ).card = (C - C).card := by
    rw [← himage]
    exact e142L257 E C C
  let K : ℚ≥0 := ((finiteGraph A ξ - finiteGraph A ξ).card : ℚ≥0) / (A.card : ℚ≥0)
  have hsmall : ((finiteGraph A ξ - finiteGraph A ξ).card : ℚ≥0) ≤
      K * (finiteGraph A ξ).card := by
    rw [e142L161]
    exact le_of_eq (div_mul_cancel₀ _ (ne_of_gt hAn)).symm
  obtain ⟨D, hDA, hFreiman, hmass⟩ :=
    e142L100 A hA ξ 6 (by decide) K hsmall
  have hmassR : (A.card : ℝ) ≤ 6 * ((4 * K : ℚ≥0) : ℝ) ^ 13 * (D.card : ℝ) :=
    e142L314 A.card D.card (4 * K) hmass
  have hquotN : K * (A.card : ℚ≥0) = ((C - C).card : ℚ≥0) := by
    dsimp [K]
    rw [div_mul_cancel₀ _ (ne_of_gt hAn), hdc]
  have hquot0 : (K : ℝ) * (A.card : ℝ) = ((C - C).card : ℝ) :=
    e142L313 A.card (C - C).card K hquotN
  have hquot : ((4 * K : ℚ≥0) : ℝ) * (A.card : ℝ) = 4 * ((C - C).card : ℝ) := by
    rw [NNRat.cast_mul, NNRat.cast_ofNat, mul_assoc, hquot0]
  let β : ℝ := δ / 2
  let η : ℝ := β ^ 8 / 2
  have hβ : 0 < β := by dsimp [β]; positivity
  have hβ1 : β ≤ 1 := by dsimp [β]; linarith only [hδ1]
  have hη : 0 < η := by dsimp [η]; positivity
  have hη4 : 4 * η ≤ δ ^ 8 / 2 := by
    have he : 4 * η = (δ ^ 8 / 2) / 64 := by dsimp [η, β]; ring
    rw [he]
    exact div_le_self (by positivity) (by norm_num)
  have hηold : η ≤ δ ^ 8 / 2 := by linarith only [hη4, hη]
  have hsize' : η ^ 9 * (n : ℝ) ≤ 8 * (A.card : ℝ) := by
    exact (mul_le_mul_of_nonneg_right
      (pow_le_pow_left₀ hη.le hηold 9) hn.le).trans (by simpa only [hcard] using hsize)
  have hpow : 4 * η ^ 72 ≤ (δ ^ 8 / 2) ^ 72 := by
    have hh := pow_le_pow_left₀ (mul_nonneg (by norm_num : (0 : ℝ) ≤ 4) hη.le) hη4 72
    have hcoef : (4 : ℝ) ≤ (4 : ℝ) ^ 72 := by
      exact (by norm_num : (4 : ℝ) ≤ 4 ^ 1).trans
        (pow_le_pow_right₀ (by norm_num : (1 : ℝ) ≤ 4) (by norm_num : 1 ≤ 72))
    exact (mul_le_mul_of_nonneg_right hcoef (pow_nonneg hη.le _)).trans
      (by simpa only [mul_pow] using hh)
  have hdiff' : η ^ 72 * (4 * ((C - C).card : ℝ)) ≤ 524288 * (n : ℝ) := by
    calc
      _ = (4 * η ^ 72) * ((C - C).card : ℝ) := by ring
      _ ≤ (δ ^ 8 / 2) ^ 72 * ((C - C).card : ℝ) :=
        mul_le_mul_of_nonneg_right hpow (Nat.cast_nonneg _)
      _ ≤ _ := hdiff
  have hraw : η ^ 1062 * (n : ℝ) ≤ 3 * (2 : ℝ) ^ 290 * (D.card : ℝ) :=
    e142L215 (n : ℝ) (A.card : ℝ) (4 * ((C - C).card : ℝ))
      (D.card : ℝ) ((4 * K : ℚ≥0) : ℝ) η hAr (Nat.cast_nonneg _) (by positivity) hη.le
      hsize' hdiff' hquot hmassR
  have hden : (δ / 4) ^ 10000 ≤ (D.card : ℝ) / (n : ℝ) := by
    have h := e142L212 β (n : ℝ) (D.card : ℝ)
      hβ hβ1 hn (Nat.cast_nonneg _) hraw
    simpa only [β, div_div, show (2 : ℝ) * 2 = 4 by norm_num] using h
  have hDr : 0 < (D.card : ℝ) := lt_of_lt_of_le
    (mul_pos (pow_pos (by positivity : (0 : ℝ) < δ / 4) 10000) hn)
      ((le_div_iff₀ hn).mp hden)
  have hD : D.Nonempty := card_pos.mp (by exact_mod_cast hDr)
  have hGraphSub : finiteGraph D ξ ⊆ finiteGraph A ξ := by
    intro p hp
    have hm := (e142L294 D ξ p.1 p.2).mp hp
    exact (e142L294 A ξ p.1 p.2).mpr ⟨hDA hm.1, hm.2⟩
  have hDiffSub : finiteGraph D ξ-finiteGraph D ξ ⊆ finiteGraph A ξ-finiteGraph A ξ := by
    intro z hz
    obtain ⟨a, ha, b, hb, rfl⟩ := mem_sub.mp hz
    exact sub_mem_sub (hGraphSub ha) (hGraphSub hb)
  have hDiffCard : ((finiteGraph D ξ-finiteGraph D ξ).card : ℝ) ≤ ((C-C).card : ℝ) := by
    have h := card_le_card hDiffSub
    rw [hdc] at h
    exact_mod_cast h
  have hDdiff : (δ^8/2)^72*((finiteGraph D ξ-finiteGraph D ξ).card : ℝ) ≤ 524288*(n : ℝ) :=
    (mul_le_mul_of_nonneg_left hDiffCard (by positivity)).trans hdiff
  refine ⟨ξ, D, hD, by simpa only [e142L230, ZMod.card] using hden,
    hFreiman, hDdiff, ?_⟩
  intro h hh
  have hAH : A ⊆ H := by
    intro a ha
    obtain ⟨⟨x, y⟩, hxy, he⟩ := mem_image.mp ha
    have hx := ((e142L294 H φ x y).mp (hCgraph hxy)).1
    change x = a at he
    simpa only [he] using hx
  have he : (AddChar.zmodAddEquiv (ξ h) : AddChar (ZMod n) ℂ) = φ h :=
    (AddChar.zmodAddEquiv : ZMod n ≃+ AddChar (ZMod n) ℂ).apply_symm_apply _
  rw [he]
  exact hcoeff h (hAH (hDA hh))
end
section
open MvPolynomial
def nearestIntegerCoefficient (c : ℝ) : ℤ := ⌊c + 1 / 2⌋
lemma e142L308 (c : ℝ) :
    -(1 / 2 : ℝ) ≤ c - nearestIntegerCoefficient c ∧
      c - nearestIntegerCoefficient c < (1 / 2 : ℝ) := by
  have hle := Int.floor_le (c + (1 / 2 : ℝ))
  have hlt := Int.lt_floor_add_one (c + (1 / 2 : ℝ))
  change -(1 / 2 : ℝ) ≤ c - (⌊c + (1 / 2 : ℝ)⌋ : ℤ) ∧
    c - (⌊c + (1 / 2 : ℝ)⌋ : ℤ) < (1 / 2 : ℝ)
  constructor <;> linarith
end
section
def tentIntegerGrid (R : ℕ) : Finset ℤ := Finset.Icc (-(R : ℤ)) (R : ℤ)
lemma e142L436 (R : ℕ) : (tentIntegerGrid R).card = 2 * R + 1 := by
  rw [tentIntegerGrid, Int.card_Icc]
  have he : (R : ℤ) + 1 - (-(R : ℤ)) = ((2 * R + 1 : ℕ) : ℤ) := by push_cast; ring
  rw [he, Int.toNat_natCast]
def tentCellGrid (d R : ℕ) : Finset (Fin d → ℤ) :=
  Fintype.piFinset (fun _ => tentIntegerGrid R)
lemma e142L435 (d R : ℕ) : (tentCellGrid d R).card = (2 * R + 1) ^ d := by
  simp [tentCellGrid, Fintype.card_piFinset, e142L436]
end
section
open MvPolynomial
lemma e142L309 (A q c : ℝ) (hq : 0 < q) (hc : |c| ≤ A) :
    nearestIntegerCoefficient (q * c) ∈ tentIntegerGrid ⌈q * A + 1⌉₊ := by
  let K : ℕ := ⌈q * A + 1⌉₊
  have he := e142L308 (q * c)
  have hc' := abs_le.mp hc
  have hlo := mul_le_mul_of_nonneg_left hc'.1 hq.le
  have hhi := mul_le_mul_of_nonneg_left hc'.2 hq.le
  have hK : q * A + 1 ≤ (K : ℝ) := Nat.le_ceil _
  have hz : -(K : ℝ) ≤ (nearestIntegerCoefficient (q * c) : ℝ) ∧
      (nearestIntegerCoefficient (q * c) : ℝ) ≤ (K : ℝ) := by
    constructor <;> nlinarith only [he.1, he.2, hlo, hhi, hK]
  change nearestIntegerCoefficient (q * c) ∈ Finset.Icc (-(K : ℤ)) (K : ℤ)
  apply Finset.mem_Icc.mpr
  constructor
  · exact_mod_cast hz.1
  · exact_mod_cast hz.2
end
section
open Finset
open scoped Pointwise
open Classical
lemma e142L286 {I J : Type*} [DecidableEq J]
    (D : Finset I) (Y : Finset J) (hY : Y.Nonempty) (f : I → J)
    (hf : ∀ x ∈ D, f x ∈ Y) :
    ∃ y ∈ Y, D.card ≤ Y.card * (D.filter (fun x => f x = y)).card := by
  obtain ⟨y, hy, hmax⟩ := exists_max_image Y
    (fun y => (D.filter (fun x => f x = y)).card) hY
  refine ⟨y, hy, ?_⟩
  calc
    D.card = ∑ y ∈ Y, (D.filter (fun x => f x = y)).card := card_eq_sum_card_fiberwise hf
    _ ≤ ∑ _y ∈ Y, (D.filter (fun x => f x = y)).card := sum_le_sum (fun z hz => hmax z hz)
    _ = _ := by simp
theorem e142L290 {G : Type*} [AddCommGroup G] [DecidableEq G]
    (A S : Finset G) (hA : A.Nonempty) (hS : S.Nonempty)
    (m : ℕ) (F : Finset (Fin m → ↥A)) :
    ∃ (u : Fin m → G) (T : Finset G), T ⊆ S ∧
      S.card * F.card ≤ (S + A).card ^ m * T.card ∧
      ∀ t ∈ T, ∃ s ∈ F, ∀ i, u i = t + (s i).val := by
  let D := S ×ˢ F
  let Y := Fintype.piFinset (fun _ : Fin m => S + A)
  let shiftTuple : G × (Fin m → ↥A) → (Fin m → G) := fun p i => p.1 + (p.2 i).val
  obtain ⟨a₀, ha₀⟩ := hA
  obtain ⟨t₀, ht₀⟩ := hS
  have hY : Y.Nonempty := ⟨fun _ => t₀ + a₀,
    Fintype.mem_piFinset.mpr (fun _ => add_mem_add ht₀ ha₀)⟩
  have hmap : ∀ p ∈ D, shiftTuple p ∈ Y := by
    intro p hp
    apply Fintype.mem_piFinset.mpr
    intro i
    exact add_mem_add (mem_product.mp hp).1 (p.2 i).property
  obtain ⟨u, _huY, hcount⟩ := e142L286 D Y hY shiftTuple hmap
  let K := D.filter (fun p => shiftTuple p = u)
  let T := K.image Prod.fst
  have hTS : T ⊆ S := by
    intro t ht
    obtain ⟨p, hp, he⟩ := mem_image.mp ht
    have h : p.1 ∈ S := (mem_product.mp (mem_filter.mp hp).1).1
    exact he ▸ h
  have hinj : Set.InjOn Prod.fst (K : Set (G × (Fin m → ↥A))) := by
    rintro ⟨t, s⟩ hp ⟨t', s'⟩ hq he
    change t = t' at he
    subst t'
    apply Prod.ext
    · rfl
    · funext i
      apply Subtype.ext
      have hp' := congrFun (mem_filter.mp hp).2 i
      have hq' := congrFun (mem_filter.mp hq).2 i
      change t + (s i).val = u i at hp'
      change t + (s' i).val = u i at hq'
      exact add_left_cancel (hp'.trans hq'.symm)
  have hKcard : T.card = K.card := card_image_of_injOn hinj
  refine ⟨u, T, hTS, ?_, ?_⟩
  · change D.card ≤ Y.card * K.card at hcount
    have hYcard : Y.card = (S + A).card ^ m := Fintype.card_piFinset_const _ _
    simpa only [D, card_product, hYcard, ← hKcard] using hcount
  · intro t ht
    obtain ⟨p, hp, he⟩ := mem_image.mp ht
    refine ⟨p.2, (mem_product.mp (mem_filter.mp hp).1).2, ?_⟩
    intro i
    have h := congrFun (mem_filter.mp hp).2 i
    change p.1 + (p.2 i).val = u i at h
    rw [he] at h
    exact h.symm
end
section
open Finset
open Classical
lemma e142L392 (x q : ℝ) (hq : 0 < q) :
    |x - (nearestIntegerCoefficient (q * x) : ℝ) / q| ≤ (1 / 2 : ℝ) / q := by
  have he : |q * x - (nearestIntegerCoefficient (q * x) : ℝ)| ≤ (1 / 2 : ℝ) :=
    abs_le.mpr ⟨(e142L308 (q * x)).1,
      (e142L308 (q * x)).2.le⟩
  have hid : q * (x - (nearestIntegerCoefficient (q * x) : ℝ) / q) =
      q * x - (nearestIntegerCoefficient (q * x) : ℝ) := by
    field_simp [hq.ne'] <;> ring
  rw [← hid, abs_mul, abs_of_pos hq] at he
  exact (le_div_iff₀ hq).mpr (by simpa only [mul_comm] using he)
theorem e142L14 {I : Type*} {r : ℕ}
    (D : Finset I) (hD : D.Nonempty) (x : I → Fin r → ℝ)
    (B q : ℝ) (hq : 0 < q) (hx : ∀ v ∈ D, ∀ i, |x v i| ≤ B) :
    ∃ (c : Fin r → ℝ) (S : Finset I), S ⊆ D ∧ S.Nonempty ∧
      D.card ≤ (2 * ⌈q * B + 1⌉₊ + 1) ^ r * S.card ∧
      (∀ i, |c i| ≤ B + (1 / 2 : ℝ) / q) ∧
      ∀ v ∈ S, ∀ i, |x v i - c i| ≤ (1 / 2 : ℝ) / q := by
  let K : ℕ := ⌈q * B + 1⌉₊
  let Y := tentCellGrid r K
  let cell : I → Fin r → ℤ := fun v i => nearestIntegerCoefficient (q * x v i)
  have hmem : ∀ v ∈ D, cell v ∈ Y := by
    intro v hv
    apply Fintype.mem_piFinset.mpr
    intro i
    exact e142L309 B q (x v i) hq (hx v hv i)
  have hY : Y.Nonempty := by
    obtain ⟨v, hv⟩ := hD
    exact ⟨cell v, hmem v hv⟩
  obtain ⟨z, _hz, hmass⟩ := e142L286 D Y hY cell hmem
  let S := D.filter (fun v => cell v = z)
  have hSn : S.Nonempty := by
    by_contra h
    have he : S.card = 0 := card_eq_zero.mpr (not_nonempty_iff_eq_empty.mp h)
    change D.card ≤ Y.card * S.card at hmass
    rw [he, mul_zero] at hmass
    exact (Nat.not_le_of_gt (card_pos.mpr hD)) hmass
  have herr : ∀ v ∈ S, ∀ i, |x v i - (z i : ℝ) / q| ≤ (1 / 2 : ℝ) / q := by
    intro v hv i
    have hzv := congrFun (mem_filter.mp hv).2 i
    change nearestIntegerCoefficient (q * x v i) = z i at hzv
    rw [← hzv]
    exact e142L392 (x v i) q hq
  refine ⟨fun i => (z i : ℝ) / q, S, filter_subset _ _, hSn, ?_, ?_, herr⟩
  · change D.card ≤ (2 * K + 1) ^ r * S.card
    simpa only [Y, e142L435] using hmass
  · obtain ⟨v, hv⟩ := hSn
    intro i
    calc
      |(z i : ℝ) / q| = |x v i - (x v i - (z i : ℝ) / q)| := by congr 1; ring
      _ ≤ |x v i| + |x v i - (z i : ℝ) / q| := abs_sub _ _
      _ ≤ B + (1 / 2 : ℝ) / q := add_le_add (hx v (mem_filter.mp hv).1 i) (herr v hv i)
end
section
open Finset Classical
theorem e142L110 {n : ℕ} [NeZero n]
    (D : Finset (ZMod n)) (hD : D.Nonempty) (k : ℕ) (hk : 0 < k) :
    ∃ (c : ℝ) (S : Finset (ZMod n)), S ⊆ D ∧ S.Nonempty ∧
      D.card ≤ (4*k+3)*S.card ∧
      ∀ h ∈ S, |(h.val : ℝ)-c| ≤ (n : ℝ)/(4*(k : ℝ)) := by
  have hn : (0 : ℝ) < n := by exact_mod_cast NeZero.pos n
  have hkR : (0 : ℝ) < k := by exact_mod_cast hk
  let x : ZMod n → Fin 1 → ℝ := fun h _ => (h.val : ℝ)/n
  have hx : ∀ h ∈ D, ∀ i, |x h i| ≤ (1 : ℝ) := by
    intro h _ i
    dsimp [x]
    rw [abs_of_nonneg (div_nonneg (Nat.cast_nonneg _) hn.le)]
    apply (div_le_one hn).mpr
    exact_mod_cast (ZMod.val_lt h).le
  obtain ⟨c, S, hSD, hSn, hmass, _hc, herr⟩ :=
    e142L14 D hD x 1 (2*(k : ℝ)) (by positivity) hx
  have hceil : ⌈(2*(k : ℝ))*1+1⌉₊ = 2*k+1 := by
    have he : (2*(k : ℝ))*1+1 = ((2*k+1 : ℕ) : ℝ) := by push_cast; ring
    rw [he, Nat.ceil_natCast]
  refine ⟨(n : ℝ)*c 0, S, hSD, hSn, ?_, ?_⟩
  · rw [hceil, pow_one] at hmass
    simpa only [show 2*(2*k+1)+1 = 4*k+3 by omega] using hmass
  · intro h hh
    have he : (h.val : ℝ)-(n : ℝ)*c 0 =
        (n : ℝ)*((h.val : ℝ)/n-c 0) := by field_simp [hn.ne'] <;> ring
    rw [he, abs_mul, abs_of_pos hn]
    calc
      _ ≤ (n : ℝ)*((1/2 : ℝ)/(2*(k : ℝ))) :=
        mul_le_mul_of_nonneg_left (herr h hh 0) hn.le
      _ = _ := by field_simp [hkR.ne'] <;> ring
end
section
open Classical
variable {G : Type*} [AddCommGroup G] {n : ℕ} [NeZero n]
lemma e142L107 (φ : G → ZMod n) (s : Multiset G) :
    (((s.map (fun x => ((φ x).val : ℤ))).sum : ℤ) : ZMod n) = (s.map φ).sum := by
  simp only [Int.cast_multiset_sum, Multiset.map_map, Function.comp_def,
    Int.cast_natCast, ZMod.natCast_zmod_val]
lemma e142L304 (D : Finset G) (φ : G → ZMod n)
    (c ε : ℝ) (harc : ∀ x ∈ D, |((φ x).val : ℝ) - c| ≤ ε)
    (s : Multiset G) (hsD : ∀ x ∈ s, x ∈ D) (k : ℕ) (hs : s.card = k) :
    |(((s.map (fun x => ((φ x).val : ℤ))).sum : ℤ) : ℝ) - (k : ℝ) * c| ≤
      (k : ℝ) * ε := by
  let E := s.map (fun x => ((φ x).val : ℝ) - c)
  have h₁ : |E.sum| ≤ (E.map abs).sum := Multiset.abs_sum_le_sum_abs
  have h₂ : (E.map abs).sum ≤ (k : ℝ) * ε := by
    have hh := Multiset.sum_le_card_nsmul (E.map abs) ε (by
      intro a ha
      obtain ⟨u, hu, rfl⟩ := Multiset.mem_map.mp ha
      obtain ⟨x, hx, rfl⟩ := Multiset.mem_map.mp hu
      exact harc x (hsD x hx))
    simpa only [E, Multiset.card_map, hs, nsmul_eq_mul] using hh
  have hcast : (((s.map (fun x => ((φ x).val : ℤ))).sum : ℤ) : ℝ) =
      (s.map (fun x => ((φ x).val : ℝ))).sum := by
    simp only [Int.cast_multiset_sum, Multiset.map_map, Function.comp_def, Int.cast_natCast]
  have he : E.sum = (((s.map (fun x => ((φ x).val : ℤ))).sum : ℤ) : ℝ) - (k : ℝ) * c := by
    rw [hcast]
    simpa only [E, hs, nsmul_eq_mul] using
      e142L307 s (fun x => ((φ x).val : ℝ)) c
  rw [he] at h₁
  exact h₁.trans h₂
theorem e142L209 (D : Finset G) (φ : G → ZMod n)
    (k : ℕ) (hk : 0 < k) (c : ℝ)
    (harc : ∀ x ∈ D, |((φ x).val : ℝ) - c| ≤ (n : ℝ) / (4 * (k : ℝ)))
    (hφ : IsAddFreimanHom k (D : Set G) Set.univ φ) :
    IsAddFreimanHom k (D : Set G) Set.univ (fun x => ((φ x).val : ℤ)) := by
  refine ⟨fun _ _ => Set.mem_univ _, ?_⟩
  intro s t hsD htD hs ht heq
  have hforward := hφ.map_sum_eq_map_sum hsD htD hs ht heq
  let S : ℤ := (s.map (fun x => ((φ x).val : ℤ))).sum
  let T : ℤ := (t.map (fun x => ((φ x).val : ℤ))).sum
  have hsdev := e142L304 D φ c _ harc s hsD k hs
  have htdev := e142L304 D φ c _ harc t htD k ht
  have hn : (0 : ℝ) < n := by exact_mod_cast NeZero.pos n
  have hkr : (0 : ℝ) < k := by exact_mod_cast hk
  have hreal : |(S : ℝ) - (T : ℝ)| < (n : ℝ) := by
    calc
      _ = |((S : ℝ) - k * c) - ((T : ℝ) - k * c)| := by congr 1; ring
      _ ≤ |(S : ℝ) - k * c| + |(T : ℝ) - k * c| := abs_sub _ _
      _ ≤ 2 * (k : ℝ) * ((n : ℝ) / (4 * (k : ℝ))) := by linarith only [hsdev, htdev]
      _ = (n : ℝ) / 2 := by field_simp [hkr.ne']; ring
      _ < n := by linarith only [hn]
  have hint : |S - T| < (n : ℤ) := by exact_mod_cast hreal
  have hzero : ((S - T : ℤ) : ZMod n) = 0 := by
    rw [Int.cast_sub, e142L107, e142L107,
      hforward, sub_self]
  exact sub_eq_zero.mp (Int.eq_zero_of_abs_lt_dvd
    ((ZMod.intCast_zmod_eq_zero_iff_dvd (S - T) n).mp hzero) hint)
end
section
open Classical
def integerCoordinateMod {r : ℕ} (n : ℕ) (i : Fin r) : (Fin r → ℤ) →+ ZMod n where
  toFun z := (z i : ZMod n)
  map_zero' := by simp
  map_add' a b := by simp
end
section
open Finset Classical
theorem e142L4 {G H : Type*}
    [AddCommGroup G] [AddCommGroup H] (k : ℕ) (A : Set G)
    (I : G → H) (R : H →+ G)
    (hI : IsAddFreimanHom k A Set.univ I)
    (hleft : ∀ a ∈ A, R (I a) = a) :
    IsAddFreimanIso k A (I '' A) I := by
  have hIf : IsAddFreimanHom k A (I '' A) I :=
    ⟨fun a ha => ⟨a, ha, rfl⟩, hI.map_sum_eq_map_sum⟩
  have hR : IsAddFreimanHom k (I '' A) A R :=
    AddHomClass.isAddFreimanHom R (by
      rintro b ⟨a, ha, rfl⟩
      rw [hleft a ha]
      exact ha)
  have hinv : Set.InvOn R I A (I '' A) := by
    refine ⟨fun a ha => hleft a ha, ?_⟩
    rintro b ⟨a, ha, rfl⟩
    exact congrArg I (hleft a ha)
  exact hIf.to_isAddFreimanIso hinv hR
def integerPairVector : (ℤ × ℤ) →+ (Fin 2 → ℤ) where
  toFun p := ![p.1, p.2]
  map_zero' := by ext i; fin_cases i <;> rfl
  map_add' p q := by ext i; fin_cases i <;> rfl
def cyclicIntegerLabelLift {n : ℕ} (ξ : ZMod n → ZMod n)
    (h : ZMod n) : Fin 2 → ℤ := ![(h.val : ℤ), ((ξ h).val : ℤ)]
lemma e142L65 {n : ℕ} [NeZero n]
    (ξ : ZMod n → ZMod n) (h : ZMod n) :
    integerCoordinateMod n (0 : Fin 2) (cyclicIntegerLabelLift ξ h) = h := by
  simp [integerCoordinateMod, cyclicIntegerLabelLift]
theorem e142L66 {n : ℕ} [NeZero n]
    (D : Finset (ZMod n)) (ξ : ZMod n → ZMod n) (k : ℕ) (hk : 0 < k)
    (c : ℝ) (harc : ∀ h ∈ D, |(h.val : ℝ)-c| ≤ (n : ℝ)/(4*(k : ℝ)))
    (hξ : IsAddFreimanHom k (D : Set (ZMod n)) Set.univ
      (fun h => ((ξ h).val : ℤ))) :
    IsAddFreimanIso k (D : Set (ZMod n))
      (D.image (cyclicIntegerLabelLift ξ) : Set (Fin 2 → ℤ)) (cyclicIntegerLabelLift ξ) := by
  have hid : IsAddFreimanHom k (D : Set (ZMod n)) Set.univ
      (fun h : ZMod n => h) := isAddFreimanHom_id (Set.subset_univ _)
  have h0 := e142L209 D (fun h : ZMod n => h) k hk c harc hid
  have hpair := h0.prodMk hξ
  have hvec : IsAddFreimanHom k (D : Set (ZMod n)) Set.univ
      (cyclicIntegerLabelLift ξ) := by
    exact (AddHomClass.isAddFreimanHom integerPairVector
      (fun _ _ => Set.mem_univ _)).comp hpair
  have h := e142L4 k (D : Set (ZMod n))
    (cyclicIntegerLabelLift ξ) (integerCoordinateMod n (0 : Fin 2)) hvec
      (fun h _ => e142L65 ξ h)
  simpa only [Finset.coe_image] using h
theorem e142L68 {n m : ℕ} [NeZero n]
    (D : Finset (ZMod n)) (ξ : ZMod n → ZMod n) (k : ℕ)
    (hI : IsAddFreimanIso k (D : Set (ZMod n))
      (D.image (cyclicIntegerLabelLift ξ) : Set (Fin 2 → ℤ)) (cyclicIntegerLabelLift ξ))
    (J : Finset (Fin 2 → ℤ)) (hJ : J ⊆ D.image (cyclicIntegerLabelLift ξ))
    (F : (Fin 2 → ℤ) → ZMod m)
    (hF : IsAddFreimanIso k (J : Set (Fin 2 → ℤ)) (J.image F : Set (ZMod m)) F) :
    let D' := D.filter (fun h => cyclicIntegerLabelLift ξ h ∈ J)
    IsAddFreimanIso k (J.image F : Set (ZMod m)) (D' : Set (ZMod n))
      (fun x => integerCoordinateMod n (0 : Fin 2)
        (Function.invFunOn F (J : Set (Fin 2 → ℤ)) x)) := by
  let D' := D.filter (fun h => cyclicIntegerLabelLift ξ h ∈ J)
  have hbij : Set.BijOn (cyclicIntegerLabelLift ξ) (D' : Set (ZMod n))
      (J : Set (Fin 2 → ℤ)) := by
    refine ⟨fun h hh => (mem_filter.mp hh).2, ?_, ?_⟩
    · intro a ha b hb he
      exact hI.bijOn.injOn (mem_filter.mp ha).1 (mem_filter.mp hb).1 he
    · intro z hz
      obtain ⟨h, hh, rfl⟩ := mem_image.mp (hJ hz)
      exact ⟨h, mem_filter.mpr ⟨hh, hz⟩, rfl⟩
  have hIr : IsAddFreimanIso k (D' : Set (ZMod n)) (J : Set (Fin 2 → ℤ))
      (cyclicIntegerLabelLift ξ) := hI.subset (filter_subset _ _) hbij
  have hRmaps : Set.MapsTo (integerCoordinateMod n (0 : Fin 2))
      (J : Set (Fin 2 → ℤ)) (D' : Set (ZMod n)) := by
    intro z hz
    obtain ⟨h, hh, rfl⟩ := hbij.surjOn hz
    rw [e142L65]
    exact hh
  have hRright : Set.RightInvOn (integerCoordinateMod n (0 : Fin 2))
      (cyclicIntegerLabelLift ξ) (J : Set (Fin 2 → ℤ)) := by
    intro z hz
    obtain ⟨h, hh, rfl⟩ := hbij.surjOn hz
    rw [e142L65]
  have hR := hIr.symm hRmaps hRright
  exact hR.comp hF.invFunOn
end
section
open Finset Classical
open scoped Pointwise
theorem e142L106 {n : ℕ} [NeZero n]
    (D : Finset (ZMod n)) (hD : D.Nonempty) (ξ : ZMod n → ZMod n)
    (k : ℕ) (hk : 0 < k) (c : ℝ)
    (harc : ∀ h ∈ D, |(h.val : ℝ)-c| ≤ (n : ℝ)/(4*(k : ℝ)))
    (hξ : IsAddFreimanHom k (D : Set (ZMod n)) Set.univ (fun h => ((ξ h).val : ℤ)))
    (hmodel : ∀ U : Finset (Fin 2 → ℤ), U.Nonempty →
      ∃ (m : ℕ+) (J : Finset (Fin 2 → ℤ)) (F : (Fin 2 → ℤ) → ZMod m),
        J ⊆ U ∧ U.card ≤ 2*k*J.card ∧
        IsAddFreimanIso k (J : Set (Fin 2 → ℤ)) (J.image F : Set (ZMod m)) F ∧
        (m : ℝ) ≤ 2*((U-U).card/(U.card : ℝ))^(2*k)*U.card) :
    let U := D.image (cyclicIntegerLabelLift ξ)
    ∃ (m : ℕ+) (S : Finset (ZMod n)) (A : Finset (ZMod m))
      (φ ψ : ZMod m → ZMod n),
      S ⊆ D ∧ S.Nonempty ∧ D.card ≤ 2*k*S.card ∧ A.card = S.card ∧
      (m : ℝ) ≤ 2*((U-U).card/(D.card : ℝ))^(2*k)*D.card ∧
      IsAddFreimanIso k (A : Set (ZMod m)) (S : Set (ZMod n)) φ ∧
      IsAddFreimanHom k (A : Set (ZMod m)) Set.univ ψ ∧
      ∀ x ∈ A, ψ x = ξ (φ x) := by
  let I := cyclicIntegerLabelLift ξ
  let U := D.image I
  have hI := e142L66 D ξ k hk c harc hξ
  have hUcard : D.card = U.card := (card_image_of_injOn hI.bijOn.injOn).symm
  have hU : U.Nonempty := hD.image I
  obtain ⟨m, J, F, hJU, hsize, hF, hmodulus⟩ := hmodel U hU
  have hJ : J.Nonempty := by
    apply card_pos.mp
    by_contra h
    have he : J.card = 0 := Nat.eq_zero_of_not_pos h
    rw [he, Nat.mul_zero] at hsize
    exact (Nat.not_le_of_gt hU.card_pos) hsize
  let S := D.filter (fun h => I h ∈ J)
  let A := J.image F
  let φ : ZMod m → ZMod n := fun x =>
    integerCoordinateMod n (0 : Fin 2) (Function.invFunOn F (J : Set (Fin 2 → ℤ)) x)
  let ψ : ZMod m → ZMod n := fun x =>
    integerCoordinateMod n (1 : Fin 2) (Function.invFunOn F (J : Set (Fin 2 → ℤ)) x)
  have hImage : S.image I = J := by
    ext z
    constructor
    · intro hz
      obtain ⟨h, hh, rfl⟩ := mem_image.mp hz
      exact (mem_filter.mp hh).2
    · intro hz
      obtain ⟨h, hh, rfl⟩ := mem_image.mp (hJU hz)
      exact mem_image.mpr ⟨h, mem_filter.mpr ⟨hh, hz⟩, rfl⟩
  have hSinj : Set.InjOn I (S : Set (ZMod n)) := by
    intro a ha b hb he
    exact hI.bijOn.injOn (mem_filter.mp ha).1 (mem_filter.mp hb).1 he
  have hScard : S.card = J.card :=
    (card_image_of_injOn hSinj).symm.trans (congrArg Finset.card hImage)
  have hS : S.Nonempty := card_pos.mp (by rw [hScard]; exact hJ.card_pos)
  have hAcard : A.card = S.card :=
    (card_image_of_injOn hF.bijOn.injOn).trans hScard.symm
  have hphysical : IsAddFreimanIso k (A : Set (ZMod m)) (S : Set (ZMod n)) φ :=
    e142L68 D ξ k hI J hJU F hF
  have hfrequency : IsAddFreimanHom k (A : Set (ZMod m)) Set.univ ψ :=
    (AddHomClass.isAddFreimanHom (integerCoordinateMod n (1 : Fin 2))
      (fun _ _ => Set.mem_univ _)).comp hF.invFunOn.isAddFreimanHom
  refine ⟨m, S, A, φ, ψ, filter_subset _ _, hS, ?_, hAcard, ?_, hphysical, hfrequency, ?_⟩
  · simpa only [← hUcard, ← hScard] using hsize
  · simpa only [← hUcard] using hmodulus
  · intro x hx
    obtain ⟨z, hz, heq⟩ := mem_image.mp hx
    have hinv := hF.bijOn.injOn.leftInvOn_invFunOn hz
    change integerCoordinateMod n (1 : Fin 2) (Function.invFunOn F (J : Set (Fin 2 → ℤ)) x) =
      ξ (integerCoordinateMod n (0 : Fin 2) (Function.invFunOn F (J : Set (Fin 2 → ℤ)) x))
    rw [← heq, hinv]
    obtain ⟨h, hh, hh_eq⟩ := mem_image.mp (hJU hz)
    rw [← hh_eq]
    simp [I, integerCoordinateMod, cyclicIntegerLabelLift]
end
section
open Finset Classical
open scoped Pointwise
local instance complexModelDataDecidableEq (n : ℕ) : DecidableEq (ZMod n) :=
  Classical.decEq _
lemma e142L67 {n : ℕ} (D : Finset (ZMod n))
    (ξ : ZMod n → ZMod n) :
    D.image (cyclicIntegerLabelLift ξ) = (finiteGraph D ξ).image (cyclicPairLift n) := by
  simp only [finiteGraph, image_image]
  congr 1
lemma e142L64 {n : ℕ} [NeZero n]
    (D : Finset (ZMod n)) (ξ : ZMod n → ZMod n) :
    (D.image (cyclicIntegerLabelLift ξ)-D.image (cyclicIntegerLabelLift ξ)).card ≤
      4*(finiteGraph D ξ-finiteGraph D ξ).card := by
  rw [e142L67]
  convert e142L91 n (finiteGraph D ξ) using 1 <;> congr
  all_goals exact Subsingleton.elim _ _
theorem e142L32 {n : ℕ} [NeZero n]
    (f : ZMod n → ℂ) (hf : ∀ x, ‖f x‖ ≤ 1)
    (δ : ℝ) (hδ : 0 < δ) (hδ1 : δ ≤ 1) (hE : δ^8 ≤ complexCubicEnergy f) :
    ∃ (ξ : ZMod n → ZMod n) (D : Finset (ZMod n)) (c : ℝ), D.Nonempty ∧
      (δ/4)^10000*(n : ℝ) ≤ 27*D.card ∧
      IsAddFreimanHom 6 (D : Set (ZMod n)) Set.univ (fun h => ((ξ h).val : ℤ)) ∧
      (∀ h ∈ D, |(h.val : ℝ)-c| ≤ (n : ℝ)/(4*(6 : ℝ))) ∧
      (δ^8/2)^72*((D.image (cyclicIntegerLabelLift ξ)-
        D.image (cyclicIntegerLabelLift ξ)).card : ℝ) ≤ 2097152*(n : ℝ) ∧
      ∀ h ∈ D, δ^8/2 ≤ Complex.normSq
        (fourierCoeff (complexForwardDerivative f h) (AddChar.zmodAddEquiv (ξ h))) := by
  obtain ⟨ξ, E, hEset, hmass, hF, hdiff, hcoeff⟩ :=
    e142L31 f hf δ hδ hδ1 hE
  obtain ⟨c, D, hDE, hD, hcard, harc⟩ := e142L110 E hEset 6 (by decide)
  have hmass' : (δ/4)^10000*(n : ℝ) ≤ 27*D.card := by
    have hn : (0 : ℝ) < n := by exact_mod_cast NeZero.pos n
    have hEcard : (δ/4)^10000*(n : ℝ) ≤ E.card := by
      apply (le_div_iff₀ hn).mp
      simpa only [e142L230, ZMod.card] using hmass
    exact hEcard.trans (by exact_mod_cast hcard)
  have hF' : IsAddFreimanHom 6 (D : Set (ZMod n)) Set.univ
      (fun h => ((ξ h).val : ℤ)) := hF.subset hDE (fun _ _ => Set.mem_univ _)
  have hgsub : finiteGraph D ξ ⊆ finiteGraph E ξ := by
    intro p hp
    have hm := (e142L294 D ξ p.1 p.2).mp hp
    exact (e142L294 E ξ p.1 p.2).mpr ⟨hDE hm.1, hm.2⟩
  have hdsub : finiteGraph D ξ-finiteGraph D ξ ⊆ finiteGraph E ξ-finiteGraph E ξ := by
    intro z hz
    obtain ⟨a, ha, b, hb, rfl⟩ := mem_sub.mp hz
    exact sub_mem_sub (hgsub ha) (hgsub hb)
  have hdcard : ((D.image (cyclicIntegerLabelLift ξ)-
      D.image (cyclicIntegerLabelLift ξ)).card : ℝ) ≤
      4*((finiteGraph E ξ-finiteGraph E ξ).card : ℝ) := by
    exact_mod_cast (e142L64 D ξ).trans
      (Nat.mul_le_mul_left 4 (card_le_card hdsub))
  refine ⟨ξ, D, c, hD, hmass', hF', harc, ?_, fun h hh => hcoeff h (hDE hh)⟩
  calc
    _ ≤ (δ^8/2)^72*(4*((finiteGraph E ξ-finiteGraph E ξ).card : ℝ)) :=
      mul_le_mul_of_nonneg_left hdcard (by positivity)
    _ = 4*((δ^8/2)^72*((finiteGraph E ξ-finiteGraph E ξ).card : ℝ)) := by ring
    _ ≤ 4*(524288*(n : ℝ)) := mul_le_mul_of_nonneg_left hdiff (by norm_num)
    _ = _ := by ring
theorem e142L27 {n : ℕ} [NeZero n]
    (f : ZMod n → ℂ) (hf : ∀ x, ‖f x‖ ≤ 1)
    (δ : ℝ) (hδ : 0 < δ) (hδ1 : δ ≤ 1) (hE : δ^8 ≤ complexCubicEnergy f)
    (hmodel : ∀ U : Finset (Fin 2 → ℤ), U.Nonempty →
      ∃ (m : ℕ+) (J : Finset (Fin 2 → ℤ)) (F : (Fin 2 → ℤ) → ZMod m),
        J ⊆ U ∧ U.card ≤ 2*6*J.card ∧
        IsAddFreimanIso 6 (J : Set (Fin 2 → ℤ)) (J.image F : Set (ZMod m)) F ∧
        (m : ℝ) ≤ 2*((U-U).card/(U.card : ℝ))^(2*6)*U.card) :
    ∃ (m : ℕ+) (S : Finset (ZMod n)) (A : Finset (ZMod m))
      (φ ψ : ZMod m → ZMod n) (d₀ d₁ : ℕ),
      S.Nonempty ∧ A.card = S.card ∧ 0 < d₀ ∧ d₀ ≤ n ∧
      (δ/4)^10000*(n : ℝ) ≤ 27*d₀ ∧
      (δ^8/2)^72*(d₁ : ℝ) ≤ 2097152*(n : ℝ) ∧
      (m : ℝ) ≤ 2*((d₁ : ℝ)/d₀)^12*d₀ ∧ d₀ ≤ 12*A.card ∧
      IsAddFreimanIso 6 (A : Set (ZMod m)) (S : Set (ZMod n)) φ ∧
      IsAddFreimanHom 6 (A : Set (ZMod m)) Set.univ ψ ∧
      ∀ x ∈ A, δ^8/2 ≤ Complex.normSq
        (fourierCoeff (complexForwardDerivative f (φ x)) (AddChar.zmodAddEquiv (ψ x))) := by
  obtain ⟨ξ, D, c, hD, hmass, hF, harc, hdiff, hcoeff⟩ :=
    e142L32 f hf δ hδ hδ1 hE
  obtain ⟨m, S, A, φ, ψ, hSD, hS, hDS, hAS, hm, hφ, hψ, hlabels⟩ :=
    e142L106 D hD ξ 6 (by decide) c harc hF
      (by simpa only [Finset.coe_image] using hmodel)
  refine ⟨m, S, A, φ, ψ, D.card,
    (D.image (cyclicIntegerLabelLift ξ)-D.image (cyclicIntegerLabelLift ξ)).card,
    hS, hAS, hD.card_pos, ?_, hmass, hdiff, hm, ?_, hφ, hψ, ?_⟩
  · simpa only [ZMod.card] using card_le_univ D
  · simpa only [hAS] using hDS
  · intro x hx
    rw [hlabels x hx]
    exact hcoeff (φ x) (hSD (hφ.bijOn.mapsTo hx))
end
section
open Classical
variable {I : Type*} [Fintype I] [Nonempty I]
def sampleTotal (g : I → ℝ) (m : ℕ) (s : Fin m → I) : ℝ :=
  ∑ i : Fin m, g (s i)
end
section
open Classical
variable {I : Type*} [Fintype I] [Nonempty I]
lemma e142L168 (g : I → ℝ) :
    (𝔼 a : I, (g a - (𝔼 b : I, g b))) = 0 := by
  rw [Finset.expect_sub_distrib, Fintype.expect_const, sub_self]
lemma e142L397 (g : I → ℝ) (m : ℕ) (s : Fin m → I) :
    sampleTotal (fun a => g a - (𝔼 b : I, g b)) m s =
      sampleTotal g m s - (m : ℝ) * (𝔼 b : I, g b) := by
  simp only [sampleTotal, Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ,
    Fintype.card_fin, nsmul_eq_mul]
def sampleMean (g : I → ℝ) (m : ℕ) (s : Fin m → I) : ℝ :=
  𝔼 i : Fin m, g (s i)
lemma e142L395 (g : I → ℝ) (m : ℕ) (hm : 0 < m) (s : Fin m → I) :
    sampleMean g m s - (𝔼 b : I, g b) =
      sampleTotal (fun a => g a - (𝔼 b : I, g b)) m s / (m : ℝ) := by
  have hm0 : (m : ℝ) ≠ 0 := by exact_mod_cast Nat.ne_of_gt hm
  rw [e142L397, sampleMean, Fintype.expect_eq_sum_div_card]
  simp only [Fintype.card_fin]
  change sampleTotal g m s / (m : ℝ) - _ = _
  field_simp
  <;> ring
end
section
open Finset
open Classical
lemma e142L254 {I : Type*} [Fintype I]
    (f : I → ℝ) (M : ℝ) (hM0 : 0 ≤ M) (hf : ∀ i, 0 ≤ f i)
    (hmean : (𝔼 i : I, f i) ≤ M) :
    Fintype.card I ≤ 2 * (univ.filter (fun i => f i ≤ 2 * M)).card := by
  by_cases hM : M = 0
  · have hzero : (𝔼 i : I, f i) = 0 := le_antisymm
      (by simpa only [hM] using hmean) (expect_nonneg (fun i _ => hf i))
    have hpoint : ∀ i : I, f i = 0 := fun i =>
      (expect_eq_zero_iff_of_nonneg (fun j _ => hf j)).mp hzero i (mem_univ i)
    have hall : univ.filter (fun i => f i ≤ 2 * M) = (univ : Finset I) := by
      ext i
      simp [hM, hpoint]
    rw [hall, card_univ]
    omega
  · have hMpos : 0 < M := lt_of_le_of_ne hM0 (fun he => hM he.symm)
    let good := univ.filter (fun i => f i ≤ 2 * M)
    let bad := (univ : Finset I) \ good
    have hBlow : (bad.card : ℝ) * (2 * M) ≤ ∑ i : I, f i := by
      calc
        _ = ∑ _i ∈ bad, 2 * M := by simp
        _ ≤ ∑ i ∈ bad, f i := by
          apply sum_le_sum
          intro i hi
          have hnot : i ∉ good := (mem_sdiff.mp hi).2
          have hlt : 2 * M < f i := by
            simpa only [good, mem_filter, mem_univ, true_and, not_le] using hnot
          exact hlt.le
        _ ≤ ∑ i : I, f i := sum_le_sum_of_subset_of_nonneg (subset_univ _)
          (fun i _ _ => hf i)
    have htotal : (∑ i : I, f i) ≤ M * Fintype.card I := by
      calc
        _ = (Fintype.card I : ℝ) * (𝔼 i : I, f i) := (Fintype.card_mul_expect f).symm
        _ ≤ (Fintype.card I : ℝ) * M :=
          mul_le_mul_of_nonneg_left hmean (Nat.cast_nonneg _)
        _ = _ := by ring
    have hBbound : 2 * (bad.card : ℝ) ≤ Fintype.card I := by
      by_contra! hgap
      have hp : 0 < M * (2 * (bad.card : ℝ) - Fintype.card I) :=
        mul_pos hMpos (sub_pos.mpr hgap)
      nlinarith only [hBlow, htotal, hp]
    have hpartition : bad.card + good.card = Fintype.card I := by
      simpa only [bad, card_univ] using card_sdiff_add_card_eq_card (subset_univ good)
    have hpartitionR : (bad.card : ℝ) + (good.card : ℝ) = Fintype.card I := by
      exact_mod_cast hpartition
    have hgoodR : (Fintype.card I : ℝ) ≤ 2 * (good.card : ℝ) := by
      linarith only [hBbound, hpartitionR]
    change Fintype.card I ≤ 2 * good.card
    exact_mod_cast hgoodR
end
section
open Finset
open Classical
variable {G : Type*} [AddCommGroup G] [Fintype G]
def translateAverage (A : Finset G) (g : G → ℝ) (x : G) : ℝ :=
  𝔼 a : ↥A, g (x - a.val)
def empiricalTranslate (A : Finset G) (g : G → ℝ)
    (m : ℕ) (s : Fin m → ↥A) (x : G) : ℝ :=
  sampleMean (fun a : ↥A => g (x - a.val)) m s
end
section
open Finset
open scoped Pointwise
open Classical
lemma e142L418 (u v : ℝ) (r : ℕ) :
    (u - v) ^ (2 * r) ≤ (2 : ℝ) ^ (2 * r) * (u ^ (2 * r) + v ^ (2 * r)) := by
  have hnonneg (z : ℝ) : 0 ≤ z ^ (2 * r) := by
    rw [pow_mul]
    exact pow_nonneg (sq_nonneg z) r
  have habs (z : ℝ) : |z| ^ (2 * r) = z ^ (2 * r) := by
    simp only [pow_mul, sq_abs]
  have hdist : |u - v| ≤ 2 * max |u| |v| := by
    have htri : |u - v| ≤ |u| + |v| := by
      simpa only [sub_eq_add_neg, abs_neg] using abs_add_le u (-v)
    linarith only [htri, le_max_left |u| |v|, le_max_right |u| |v|]
  have hp := pow_le_pow_left₀ (abs_nonneg (u - v)) hdist (2 * r)
  rw [habs (u - v), mul_pow] at hp
  have hmax : (max |u| |v|) ^ (2 * r) ≤ u ^ (2 * r) + v ^ (2 * r) := by
    rcases le_total |u| |v| with h | h
    · rw [max_eq_right h, habs v]
      linarith only [hnonneg u]
    · rw [max_eq_left h, habs u]
      linarith only [hnonneg v]
  exact hp.trans (mul_le_mul_of_nonneg_left hmax (pow_nonneg (by norm_num) _))
variable {G : Type*} [AddCommGroup G] [Fintype G]
def empiricalTuple (g : G → ℝ) {m : ℕ} (u : Fin m → G) (x : G) : ℝ :=
  𝔼 i : Fin m, g (x - u i)
lemma e142L129 (A : Finset G) (g : G → ℝ) (m : ℕ)
    (s : Fin m → ↥A) (u : Fin m → G) (t : G)
    (hu : ∀ i, u i = t + (s i).val) (x : G) :
    empiricalTuple g u (x + t) = empiricalTranslate A g m s x := by
  unfold empiricalTuple empiricalTranslate sampleMean
  apply expect_congr rfl
  intro i _
  congr 1
  rw [hu i]
  abel
lemma e142L128 (A : Finset G) (g : G → ℝ) (m n : ℕ)
    (s : Fin m → ↥A) (u : Fin m → G) (t : G)
    (hu : ∀ i, u i = t + (s i).val) :
    (𝔼 x : G, (empiricalTuple g u x - translateAverage A g (x - t)) ^ n) =
      𝔼 x : G, (empiricalTranslate A g m s x - translateAverage A g x) ^ n := by
  calc
    _ = 𝔼 x : G, (empiricalTuple g u (x + t) - translateAverage A g ((x + t) - t)) ^ n :=
      (Fintype.expect_equiv (Equiv.addRight t)
        (fun x : G => (empiricalTuple g u (x + t) - translateAverage A g ((x + t) - t)) ^ n)
        (fun x : G => (empiricalTuple g u x - translateAverage A g (x - t)) ^ n)
        (fun _ => rfl)).symm
    _ = _ := by
      apply expect_congr rfl
      intro x _
      rw [e142L129 A g m s u t hu]
      simp
variable [DecidableEq G]
theorem e142L58 (A S : Finset G) (hA : A.Nonempty) (hS : S.Nonempty)
    (g : G → ℝ) (m r : ℕ) (F : Finset (Fin m → ↥A)) (B : ℝ)
    (hF : ∀ s ∈ F,
      (𝔼 x : G, (empiricalTranslate A g m s x - translateAverage A g x) ^ (2 * r)) ≤ B) :
    ∃ T ⊆ S, S.card * F.card ≤ (S + A).card ^ m * T.card ∧
      ∀ d ∈ T - T,
        (𝔼 x : G, (translateAverage A g (x + d) - translateAverage A g x) ^ (2 * r)) ≤
          (2 : ℝ) ^ (2 * r + 1) * B := by
  obtain ⟨u, T, hTS, hcard, hwitness⟩ := e142L290 A S hA hS m F
  have herror (t : G) (ht : t ∈ T) :
      (𝔼 x : G, (empiricalTuple g u x - translateAverage A g (x - t)) ^ (2 * r)) ≤ B := by
    obtain ⟨s, hs, hu⟩ := hwitness t ht
    rw [e142L128 A g m (2 * r) s u t hu]
    exact hF s hs
  have hpair (t t' : G) (ht : t ∈ T) (ht' : t' ∈ T) :
      (𝔼 x : G, (translateAverage A g (x - t') - translateAverage A g (x - t)) ^ (2 * r)) ≤
        (2 : ℝ) ^ (2 * r + 1) * B := by
    calc
      _ ≤ 𝔼 x : G, (2 : ℝ) ^ (2 * r) *
          ((empiricalTuple g u x - translateAverage A g (x - t)) ^ (2 * r) +
            (empiricalTuple g u x - translateAverage A g (x - t')) ^ (2 * r)) := by
        apply expect_le_expect
        intro x _
        have he : translateAverage A g (x - t') - translateAverage A g (x - t) =
            (empiricalTuple g u x - translateAverage A g (x - t)) -
              (empiricalTuple g u x - translateAverage A g (x - t')) := by ring
        rw [he]
        exact e142L418 _ _ r
      _ = (2 : ℝ) ^ (2 * r) *
          ((𝔼 x : G, (empiricalTuple g u x - translateAverage A g (x - t)) ^ (2 * r)) +
            (𝔼 x : G, (empiricalTuple g u x - translateAverage A g (x - t')) ^ (2 * r))) := by
        rw [← mul_expect, expect_add_distrib]
      _ ≤ (2 : ℝ) ^ (2 * r) * (B + B) :=
        mul_le_mul_of_nonneg_left (add_le_add (herror t ht) (herror t' ht'))
          (pow_nonneg (by norm_num) _)
      _ = (2 : ℝ) ^ (2 * r + 1) * B := by rw [pow_succ]; ring
  refine ⟨T, hTS, hcard, ?_⟩
  intro d hd
  obtain ⟨t, ht, t', ht', rfl⟩ := mem_sub.mp hd
  have he :
      (𝔼 x : G, (translateAverage A g (x + (t - t')) - translateAverage A g x) ^ (2 * r)) =
        𝔼 x : G, (translateAverage A g (x - t') - translateAverage A g (x - t)) ^ (2 * r) := by
    apply Fintype.expect_equiv (Equiv.addRight t)
    intro x
    change (translateAverage A g (x + (t - t')) - translateAverage A g x) ^ (2 * r) =
      (translateAverage A g ((x + t) - t') - translateAverage A g ((x + t) - t)) ^ (2 * r)
    have hx : (x + t) - t' = x + (t - t') := by abel
    rw [hx]
    simp
  rw [he]
  exact hpair t t' ht ht'
end
section
open Finset
open Classical
variable {I J : Type*} [DecidableEq J]
def swapSampleCoordinate (j : J) : ((J → I) × I) ≃ ((J → I) × I) where
  toFun p := (Function.update p.1 j p.2, p.1 j)
  invFun p := (Function.update p.1 j p.2, p.1 j)
  left_inv p := by
    obtain ⟨s, a⟩ := p
    apply Prod.ext
    · funext k
      by_cases hk : k = j
      · subst k
        simp
      · simp only [Function.update_of_ne hk]
    · simp
  right_inv p := by
    obtain ⟨s, a⟩ := p
    apply Prod.ext
    · funext k
      by_cases hk : k = j
      · subst k
        simp
      · simp only [Function.update_of_ne hk]
    · simp
variable [Fintype I] [Nonempty I] [Fintype J]
lemma e142L157 (j : J) (F : (J → I) → ℝ) :
    (𝔼 s : J → I, F s) = 𝔼 s : J → I, 𝔼 a : I, F (Function.update s j a) := by
  have he := Fintype.expect_equiv (swapSampleCoordinate (I := I) j)
    (fun p : (J → I) × I => F (Function.update p.1 j p.2))
    (fun p : (J → I) × I => F p.1) (fun _ => rfl)
  calc
    _ = 𝔼 p : (J → I) × I, F p.1 := by
      have hp := e142L375 (fun (s : J → I) (_a : I) => F s)
      simpa only [Fintype.expect_const] using hp.symm
    _ = 𝔼 p : (J → I) × I, F (Function.update p.1 j p.2) := he.symm
    _ = _ := e142L375 (fun s a => F (Function.update s j a))
lemma e142L154 (j : J) (g : I → ℝ)
    (hg : (𝔼 a : I, g a) = 0) (F : (J → I) → ℝ)
    (hF : ∀ s a, F (Function.update s j a) = F s) :
    (𝔼 s : J → I, g (s j) * F s) = 0 := by
  rw [e142L157 j]
  calc
    _ = 𝔼 s : J → I, 𝔼 a : I, g a * F s := by
      apply expect_congr rfl
      intro s _
      apply expect_congr rfl
      intro a _
      rw [Function.update_self, hF]
    _ = 𝔼 s : J → I, (𝔼 a : I, g a) * F s := by
      apply expect_congr rfl
      intro s _
      exact (expect_mul _ _ _).symm
    _ = 0 := by simp [hg]
lemma e142L156 {T : Type*} [Fintype T] [DecidableEq T]
    (η : T → J) (t : T) (hsingle : ∀ u, η u = η t → u = t)
    (g : I → ℝ) (hg : (𝔼 a : I, g a) = 0) :
    (𝔼 s : J → I, ∏ u : T, g (s (η u))) = 0 := by
  let F : (J → I) → ℝ := fun s => ∏ u ∈ (univ : Finset T).erase t, g (s (η u))
  have hfactor (s : J → I) : (∏ u : T, g (s (η u))) = g (s (η t)) * F s :=
    (mul_prod_erase univ (fun u => g (s (η u))) (mem_univ t)).symm
  have hF (s : J → I) (a : I) : F (Function.update s (η t) a) = F s := by
    apply prod_congr rfl
    intro u hu
    have hne : η u ≠ η t := fun he => (mem_erase.mp hu).1 (hsingle u he)
    rw [Function.update_of_ne hne]
  calc
    _ = 𝔼 s : J → I, g (s (η t)) * F s := by
      apply expect_congr rfl
      intro s _
      exact hfactor s
    _ = 0 := e142L154 (η t) g hg F hF
end
section
open Finset
open Classical
def NoSingletonPattern {T J : Type*} (η : T → J) : Prop :=
  ¬ ∃ t, ∀ u, η u = η t → u = t
lemma e142L316 (m r : ℕ) (η : Fin (2 * r) → Fin m)
    (hη : NoSingletonPattern η) : (univ.image η).card ≤ r := by
  let R := (univ : Finset (Fin (2 * r))).image η
  have hother (t : Fin (2 * r)) : ∃ u, η u = η t ∧ u ≠ t := by
    by_contra h
    apply hη
    refine ⟨t, ?_⟩
    intro u hu
    by_contra hun
    exact h ⟨u, hu, hun⟩
  have hfiber (i : Fin m) (hi : i ∈ R) :
      2 ≤ ((univ : Finset (Fin (2 * r))).filter (fun t => η t = i)).card := by
    obtain ⟨t, _ht, rfl⟩ := mem_image.mp hi
    obtain ⟨u, hu, hne⟩ := hother t
    have hne' : t ≠ u := fun he => hne he.symm
    have hsub : ({t, u} : Finset (Fin (2 * r))) ⊆
        univ.filter (fun v => η v = η t) := by
      intro v hv
      simp only [mem_insert, mem_singleton] at hv
      rcases hv with rfl | rfl
      · exact mem_filter.mpr ⟨mem_univ _, rfl⟩
      · exact mem_filter.mpr ⟨mem_univ _, hu⟩
    have hc : ({t, u} : Finset (Fin (2 * r))).card = 2 := by simp [hne']
    exact hc.symm.trans_le (card_le_card hsub)
  have htotal : (∑ i ∈ R, ((univ : Finset (Fin (2 * r))).filter (fun t => η t = i)).card) =
      2 * r := by
    have h := card_eq_sum_card_fiberwise (f := η) (s := univ) (t := R)
      (fun t _ => mem_image.mpr ⟨t, mem_univ _, rfl⟩)
    simpa only [card_univ, Fintype.card_fin] using h.symm
  have hbound : 2 * R.card ≤ 2 * r := by
    calc
      _ = ∑ _i ∈ R, (2 : ℕ) := by simp [mul_comm]
      _ ≤ ∑ i ∈ R, ((univ : Finset (Fin (2 * r))).filter (fun t => η t = i)).card :=
        sum_le_sum (fun i hi => hfiber i hi)
      _ = _ := htotal
  change R.card ≤ r
  omega
lemma e142L160 {T J : Type*} [Fintype T] [Nonempty T]
    [DecidableEq J] (η : T → J) (r : ℕ) (hcard : (univ.image η).card ≤ r) :
    ∃ (ξ : Fin r → J) (κ : T → Fin r), ∀ t, ξ (κ t) = η t := by
  let R := (univ : Finset T).image η
  let t₀ : T := Classical.choice inferInstance
  letI : Nonempty ↥R := ⟨⟨η t₀, mem_image.mpr ⟨t₀, mem_univ _, rfl⟩⟩⟩
  obtain ⟨e⟩ : Nonempty (↥R ↪ Fin r) := Function.Embedding.nonempty_of_card_le
    (by simpa only [R, Fintype.card_coe, Fintype.card_fin] using hcard)
  let ξ : Fin r → J := fun j => (Function.invFun e j).val
  let κ : T → Fin r := fun t => e ⟨η t, mem_image.mpr ⟨t, mem_univ _, rfl⟩⟩
  refine ⟨ξ, κ, ?_⟩
  intro t
  have hi := Function.leftInverse_invFun e.injective
    (⟨η t, mem_image.mpr ⟨t, mem_univ _, rfl⟩⟩ : ↥R)
  exact congrArg Subtype.val hi
theorem e142L315 (m r : ℕ) (hr : 0 < r) :
    (univ.filter (fun η : Fin (2 * r) → Fin m => NoSingletonPattern η)).card ≤
      m ^ r * r ^ (2 * r) := by
  letI : Nonempty (Fin (2 * r)) := ⟨⟨0, by omega⟩⟩
  let P := univ.filter (fun η : Fin (2 * r) → Fin m => NoSingletonPattern η)
  let V := (univ : Finset ((Fin r → Fin m) × (Fin (2 * r) → Fin r)))
  let compose : ((Fin r → Fin m) × (Fin (2 * r) → Fin r)) → (Fin (2 * r) → Fin m) :=
    fun p => p.1 ∘ p.2
  have hsub : P ⊆ V.image compose := by
    intro η hη
    have hs : NoSingletonPattern η := (mem_filter.mp hη).2
    obtain ⟨ξ, κ, hfac⟩ := e142L160 η r
      (e142L316 m r η hs)
    exact mem_image.mpr ⟨(ξ, κ), mem_univ _, funext hfac⟩
  calc
    P.card ≤ (V.image compose).card := card_le_card hsub
    _ ≤ V.card := card_image_le
    _ = m ^ r * r ^ (2 * r) := by simp only [V, card_univ, Fintype.card_prod,
      Fintype.card_fun, Fintype.card_fin]
end
section
open Finset
open Classical
variable {I : Type*} [Fintype I] [Nonempty I]
lemma e142L158 {T J : Type*} [Fintype T] [DecidableEq T]
    [Fintype J] [DecidableEq J] (η : T → J) (g : I → ℝ)
    (hg0 : (𝔼 a : I, g a) = 0) (hg : ∀ a, |g a| ≤ 1) :
    (𝔼 s : J → I, ∏ u : T, g (s (η u))) ≤ if NoSingletonPattern η then 1 else 0 := by
  by_cases hs : NoSingletonPattern η
  · rw [if_pos hs]
    apply expect_le univ_nonempty
    intro s _
    calc
      _ ≤ |∏ u : T, g (s (η u))| := le_abs_self _
      _ = ∏ u : T, |g (s (η u))| := abs_prod _ _
      _ ≤ 1 := prod_le_one (fun _ _ => abs_nonneg _) (fun u _ => hg (s (η u)))
  · have hex : ∃ t, ∀ u, η u = η t → u = t := by
      simpa only [NoSingletonPattern, not_not] using hs
    obtain ⟨t, ht⟩ := hex
    rw [if_neg hs]
    exact le_of_eq (e142L156 η t ht g hg0)
theorem e142L398 (g : I → ℝ)
    (hg0 : (𝔼 a : I, g a) = 0) (hg : ∀ a, |g a| ≤ 1)
    (m r : ℕ) (hr : 0 < r) :
    (𝔼 s : Fin m → I, sampleTotal g m s ^ (2 * r)) ≤
      (m : ℝ) ^ r * (r : ℝ) ^ (2 * r) := by
  simp_rw [sampleTotal, Fintype.sum_pow]
  rw [expect_sum_comm]
  calc
    _ ≤ ∑ η : Fin (2 * r) → Fin m, if NoSingletonPattern η then (1 : ℝ) else 0 := by
      apply sum_le_sum
      intro η _
      exact e142L158 η g hg0 hg
    _ = ((univ.filter (fun η : Fin (2 * r) → Fin m => NoSingletonPattern η)).card : ℝ) :=
      sum_boole _ _
    _ ≤ (m : ℝ) ^ r * (r : ℝ) ^ (2 * r) := by
      exact_mod_cast e142L315 m r hr
lemma e142L17 (g : I → ℝ) (hg : ∀ a, 0 ≤ g a ∧ g a ≤ 1) :
    ∀ a, |g a - (𝔼 b : I, g b)| ≤ 1 := by
  have h0 : 0 ≤ 𝔼 a : I, g a := expect_nonneg (fun a _ => (hg a).1)
  have h1 : (𝔼 a : I, g a) ≤ 1 := expect_le univ_nonempty (fun a _ => (hg a).2)
  intro a
  apply abs_le.mpr
  constructor <;> linarith only [h0, h1, (hg a).1, (hg a).2]
theorem e142L396 (g : I → ℝ) (hg : ∀ a, 0 ≤ g a ∧ g a ≤ 1)
    (m r : ℕ) (hm : 0 < m) (hr : 0 < r) :
    (𝔼 s : Fin m → I, (sampleMean g m s - (𝔼 a : I, g a)) ^ (2 * r)) ≤
      ((r : ℝ) ^ 2 / (m : ℝ)) ^ r := by
  have hm0 : (m : ℝ) ≠ 0 := by exact_mod_cast Nat.ne_of_gt hm
  simp_rw [e142L395 g m hm, div_pow]
  rw [← expect_div]
  calc
    _ ≤ ((m : ℝ) ^ r * (r : ℝ) ^ (2 * r)) / (m : ℝ) ^ (2 * r) :=
      div_le_div_of_nonneg_right
        (e142L398 (fun a => g a - (𝔼 b : I, g b))
          (e142L168 g) (e142L17 g hg) m r hr)
        (pow_nonneg (Nat.cast_nonneg m) _)
    _ = _ := by
      simp only [div_pow, ← pow_mul, two_mul, pow_add]
      field_simp
      <;> ring
end
section
open Finset
open Classical
variable {G : Type*} [AddCommGroup G] [Fintype G]
def samplingEvenError (A : Finset G) (g : G → ℝ)
    (m r : ℕ) (s : Fin m → ↥A) : ℝ :=
  𝔼 x : G, (empiricalTranslate A g m s x - translateAverage A g x) ^ (2 * r)
lemma e142L400 (A : Finset G) (g : G → ℝ)
    (m r : ℕ) (s : Fin m → ↥A) : 0 ≤ samplingEvenError A g m r s := by
  apply expect_nonneg
  intro x _
  rw [pow_mul]
  exact pow_nonneg (sq_nonneg _) r
theorem e142L399 (A : Finset G) (hA : A.Nonempty) (g : G → ℝ)
    (hg : ∀ x, 0 ≤ g x ∧ g x ≤ 1) (m r : ℕ) (hm : 0 < m) (hr : 0 < r) :
    (𝔼 s : Fin m → ↥A, samplingEvenError A g m r s) ≤
      ((r : ℝ) ^ 2 / (m : ℝ)) ^ r := by
  letI : Nonempty ↥A := ⟨⟨hA.choose, hA.choose_spec⟩⟩
  unfold samplingEvenError empiricalTranslate translateAverage
  rw [expect_comm]
  apply expect_le univ_nonempty
  intro x _
  exact e142L396 (fun a : ↥A => g (x - a.val))
    (fun a => hg (x - a.val)) m r hm hr
def goodEvenSamplingTuples (A : Finset G) (g : G → ℝ) (m r : ℕ) :
    Finset (Fin m → ↥A) :=
  univ.filter (fun s => samplingEvenError A g m r s ≤ 2 * ((r : ℝ) ^ 2 / (m : ℝ)) ^ r)
theorem e142L243 (A : Finset G) (hA : A.Nonempty) (g : G → ℝ)
    (hg : ∀ x, 0 ≤ g x ∧ g x ≤ 1) (m r : ℕ) (hm : 0 < m) (hr : 0 < r) :
    A.card ^ m ≤ 2 * (goodEvenSamplingTuples A g m r).card := by
  have hM0 : 0 ≤ ((r : ℝ) ^ 2 / (m : ℝ)) ^ r :=
    pow_nonneg (div_nonneg (sq_nonneg _) (Nat.cast_nonneg m)) r
  have h := e142L254 (samplingEvenError A g m r)
    (((r : ℝ) ^ 2 / (m : ℝ)) ^ r) hM0 (e142L400 A g m r)
    (e142L399 A hA g hg m r hm hr)
  simpa only [goodEvenSamplingTuples, Fintype.card_fun, Fintype.card_coe, Fintype.card_fin] using h
end
section
open Finset
open scoped Pointwise
open Classical
variable {G : Type*} [AddCommGroup G] [Fintype G] [DecidableEq G]
theorem e142L57 (A S : Finset G)
    (hA : A.Nonempty) (hS : S.Nonempty) (g : G → ℝ)
    (hg : ∀ x, 0 ≤ g x ∧ g x ≤ 1) (m r : ℕ) (hm : 0 < m) (hr : 0 < r) :
    ∃ T ⊆ S, T.Nonempty ∧
      S.card * A.card ^ m ≤ 2 * (S + A).card ^ m * T.card ∧
      ∀ d ∈ T - T,
        (𝔼 x : G, (translateAverage A g (x + d) - translateAverage A g x) ^ (2 * r)) ≤
          (2 : ℝ) ^ (2 * r + 2) * ((r : ℝ) ^ 2 / (m : ℝ)) ^ r := by
  let F := goodEvenSamplingTuples A g m r
  let D : ℝ := ((r : ℝ) ^ 2 / (m : ℝ)) ^ r
  have hF : ∀ s ∈ F,
      (𝔼 x : G, (empiricalTranslate A g m s x - translateAverage A g x) ^ (2 * r)) ≤ 2 * D := by
    intro s hs
    exact (mem_filter.mp hs).2
  obtain ⟨T, hTS, hcard, hperiod⟩ := e142L58 A S hA hS g m r F (2 * D) hF
  have hgood : A.card ^ m ≤ 2 * F.card := e142L243 A hA g hg m r hm hr
  have hmass : S.card * A.card ^ m ≤ 2 * (S + A).card ^ m * T.card := by
    calc
      _ ≤ S.card * (2 * F.card) := Nat.mul_le_mul_left S.card hgood
      _ = 2 * (S.card * F.card) := by ring
      _ ≤ 2 * ((S + A).card ^ m * T.card) := Nat.mul_le_mul_left 2 hcard
      _ = _ := by ring
  have hT : T.Nonempty := by
    apply card_pos.mp
    by_contra h
    have hz : T.card = 0 := Nat.eq_zero_of_not_pos h
    have hh := hmass
    rw [hz, mul_zero] at hh
    have hp : 0 < S.card * A.card ^ m :=
      mul_pos (card_pos.mpr hS) (pow_pos (card_pos.mpr hA) m)
    exact (Nat.not_le_of_gt hp) hh
  refine ⟨T, hTS, hT, hmass, ?_⟩
  intro d hd
  have he : (2 : ℝ) ^ (2 * r + 1) * (2 * D) = (2 : ℝ) ^ (2 * r + 2) * D := by
    simp only [pow_succ]
    ring
  simpa only [he] using hperiod d hd
end
section
open Finset
open Classical
lemma e142L131 {I : Type*} [Fintype I] [Nonempty I]
    (f : I → ℝ) (r : ℕ) :
    (𝔼 i : I, f i) ^ (2 * r) ≤ 𝔼 i : I, f i ^ (2 * r) := by
  have hc : (Fintype.card I : ℝ) ≠ 0 := by
    exact_mod_cast Fintype.card_ne_zero
  have h := Real.pow_arith_mean_le_arith_mean_pow_of_even univ
    (fun _ : I => 1 / (Fintype.card I : ℝ)) f
    (fun _ _ => by positivity)
    (by simp [hc]) (show Even (2 * r) from ⟨r, by omega⟩)
  have hs (g : I → ℝ) :
      (∑ i : I, (1 / (Fintype.card I : ℝ)) * g i) = 𝔼 i : I, g i := by
    rw [← mul_sum, Fintype.expect_eq_sum_div_card]
    ring
  simpa only [hs] using h
lemma e142L423 {U : Type*} [Fintype U]
    (A : Finset U) (hA : A.Nonempty) (e : U ≃ U) (f : U → ℝ)
    (hf : ∀ x, 0 ≤ f x) :
    (𝔼 a : ↥A, f (e a.val)) ≤
      ((Fintype.card U : ℝ) / (A.card : ℝ)) * (𝔼 x : U, f x) := by
  have hsum : (∑ a : ↥A, f (e a.val)) ≤ ∑ x : U, f x := by
    calc
      _ = ∑ x ∈ A, f (e x) := sum_coe_sort _ _
      _ ≤ ∑ x : U, f (e x) := sum_le_sum_of_subset_of_nonneg (subset_univ _)
        (fun x _ _ => hf (e x))
      _ = _ := Equiv.sum_comp e f
  have hden : 0 ≤ (A.card : ℝ) := Nat.cast_nonneg _
  calc
    _ = (∑ a : ↥A, f (e a.val)) / (A.card : ℝ) := by
      simp only [Fintype.expect_eq_sum_div_card, Fintype.card_coe]
    _ ≤ (∑ x : U, f x) / (A.card : ℝ) := div_le_div_of_nonneg_right hsum hden
    _ = _ := by
      rw [← Fintype.card_mul_expect f]
      ring
lemma e142L54 {U : Type*} [Fintype U]
    (A : Finset U) (hA : A.Nonempty) (e : U ≃ U) (f : U → ℝ) (r : ℕ) :
    (𝔼 a : ↥A, f (e a.val)) ^ (2 * r) ≤
      ((Fintype.card U : ℝ) / (A.card : ℝ)) * (𝔼 x : U, f x ^ (2 * r)) := by
  letI : Nonempty ↥A := ⟨⟨hA.choose, hA.choose_spec⟩⟩
  exact (e142L131 (fun a : ↥A => f (e a.val)) r).trans
    (e142L423 A hA e (fun x => f x ^ (2 * r))
      (fun x => Even.pow_nonneg ⟨r, by omega⟩ _))
end
section
open Finset
open Classical
variable {G : Type*} [AddCommGroup G] [Fintype G]
def realLopezRossAverage (A : Finset G) (f : G → ℝ) (h : G) : ℝ :=
  𝔼 a : ↥A, f (h + a.val)
lemma e142L371 (A : Finset G) (f : G → ℝ) (h d : G) :
    realLopezRossAverage A f (h + d) - realLopezRossAverage A f h =
      𝔼 a : ↥A, (f ((h + a.val) + d) - f (h + a.val)) := by
  rw [realLopezRossAverage, realLopezRossAverage, ← expect_sub_distrib]
  apply expect_congr rfl
  intro a _
  rw [add_right_comm h d a.val]
lemma e142L372 (A : Finset G) (hA : A.Nonempty)
    (f : G → ℝ) (h d : G) (r : ℕ) :
    (realLopezRossAverage A f (h + d) - realLopezRossAverage A f h) ^ (2 * r) ≤
      ((Fintype.card G : ℝ) / (A.card : ℝ)) *
        (𝔼 x : G, (f (x + d) - f x) ^ (2 * r)) := by
  rw [e142L371]
  exact e142L54 A hA (Equiv.addLeft h)
    (fun x => f (x + d) - f x) r
lemma e142L373 (A : Finset G) (hA : A.Nonempty)
    (f : G → ℝ) (d : G) (r : ℕ) (B : ℝ)
    (hB : (𝔼 x : G, (f (x + d) - f x) ^ (2 * r)) ≤ B) (h : G) :
    (realLopezRossAverage A f (h + d) - realLopezRossAverage A f h) ^ (2 * r) ≤
      ((Fintype.card G : ℝ) / (A.card : ℝ)) * B := by
  exact (e142L372 A hA f h d r).trans
    (mul_le_mul_of_nonneg_left hB (div_nonneg (Nat.cast_nonneg _) (Nat.cast_nonneg _)))
end
section
open Finset
open scoped Pointwise
open Classical
variable {G : Type*} [AddCommGroup G] [Fintype G]
lemma e142L232 (A : Finset G) (hA : A.Nonempty) : 0 < density A := by
  rw [e142L230]
  exact div_pos (by exact_mod_cast card_pos.mpr hA) (by exact_mod_cast Fintype.card_pos)
lemma e142L226 (A T : Finset G) (m : ℕ)
    (hm : Fintype.card G * A.card ^ m ≤ 2 * (Fintype.card G) ^ m * T.card) :
    density A ^ m ≤ 2 * density T := by
  have hq : 0 < (Fintype.card G : ℝ) := by exact_mod_cast Fintype.card_pos
  have hreal : (Fintype.card G : ℝ) * (A.card : ℝ) ^ m ≤
      2 * (Fintype.card G : ℝ) ^ m * (T.card : ℝ) := by exact_mod_cast hm
  have hqn : (Fintype.card G : ℝ) ^ m ≠ 0 := pow_ne_zero m (ne_of_gt hq)
  have hleft : ((Fintype.card G : ℝ) * (Fintype.card G : ℝ) ^ m) * density A ^ m =
      (Fintype.card G : ℝ) * (A.card : ℝ) ^ m := by
    rw [e142L230, div_pow]
    calc
      _ = (Fintype.card G : ℝ) *
          (((A.card : ℝ) ^ m / (Fintype.card G : ℝ) ^ m) * (Fintype.card G : ℝ) ^ m) := by ring
      _ = _ := by rw [div_mul_cancel₀ _ hqn]
  have hright : ((Fintype.card G : ℝ) * (Fintype.card G : ℝ) ^ m) * (2 * density T) =
      2 * (Fintype.card G : ℝ) ^ m * (T.card : ℝ) := by
    rw [e142L230]
    calc
      _ = 2 * (Fintype.card G : ℝ) ^ m *
          (((T.card : ℝ) / (Fintype.card G : ℝ)) * (Fintype.card G : ℝ)) := by ring
      _ = _ := by rw [div_mul_cancel₀ _ (ne_of_gt hq)]
  apply (mul_le_mul_iff_right₀ (mul_pos hq (pow_pos hq m))).mp
  rw [hleft, hright]
  exact hreal
theorem e142L228 (A : Finset G) (hA : A.Nonempty)
    (g : G → ℝ) (hg : ∀ x, 0 ≤ g x ∧ g x ≤ 1)
    (m r : ℕ) (hm : 0 < m) (hr : 0 < r) :
    ∃ T : Finset G, T.Nonempty ∧ density A ^ m ≤ 2 * density T ∧
      ∀ d ∈ T - T,
        (𝔼 x : G, (translateAverage A g (x + d) - translateAverage A g x) ^ (2 * r)) ≤
          (2 : ℝ) ^ (2 * r + 2) * ((r : ℝ) ^ 2 / (m : ℝ)) ^ r := by
  classical
  obtain ⟨T, _hTS, hT, hcard, hperiod⟩ := e142L57
    A univ hA univ_nonempty g hg m r hm hr
  have hsum : (univ : Finset G) + A = univ := by
    ext x
    constructor
    · intro _; exact mem_univ _
    · intro _
      obtain ⟨a, ha⟩ := hA
      exact mem_add.mpr ⟨x - a, mem_univ _, a, ha, sub_add_cancel x a⟩
  simp only [hsum, card_univ] at hcard
  exact ⟨T, hT, e142L226 A T m hcard, hperiod⟩
lemma e142L238 (A : Finset G) (g : G → ℝ) (x : G) :
    lopezRossAverage A (fun y => (g y : ℂ)) x =
      (realLopezRossAverage A (translateAverage A g) x : ℂ) := by
  simp only [lopezRossAverage, complexTranslateAverage, realLopezRossAverage,
    translateAverage, Complex.ofReal_expect]
theorem e142L227 (A : Finset G) (hA : A.Nonempty)
    (m r : ℕ) (hm : 0 < m) (hr : 0 < r) (ε : ℝ) (hε : 0 ≤ ε)
    (hbudget : (1 / density A) * ((2 : ℝ) ^ (2 * r + 2) *
      ((r : ℝ) ^ 2 / (m : ℝ)) ^ r) ≤ ε ^ (2 * r)) :
    ∃ T : Finset G, T.Nonempty ∧ density A ^ m ≤ 2 * density T ∧
      ∀ d ∈ T - T, ∀ x,
        ‖genericLopezRossDifference A (x + d) - genericLopezRossDifference A x‖ ≤ ε := by
  let g : G → ℝ := indicator (A - A)
  obtain ⟨T, hT, hcard, hperiod⟩ := e142L228
    A hA g (fun x => by
      dsimp only [g]
      by_cases hx : x ∈ A-A <;> simp [indicator, hx]) m r hm hr
  refine ⟨T, hT, hcard, ?_⟩
  intro d hd x
  have hratio : (Fintype.card G : ℝ) / (A.card : ℝ) = 1 / density A := by
    simp only [e142L230, one_div, inv_div]
  have he := e142L373 A hA (translateAverage A g) d r
    ((2 : ℝ) ^ (2 * r + 2) * ((r : ℝ) ^ 2 / (m : ℝ)) ^ r) (hperiod d hd) x
  rw [hratio] at he
  change ‖lopezRossAverage A (fun y => (g y : ℂ)) (x + d) -
    lopezRossAverage A (fun y => (g y : ℂ)) x‖ ≤ ε
  rw [e142L238, e142L238, ← Complex.ofReal_sub,
    Complex.norm_real, Real.norm_eq_abs]
  apply le_of_pow_le_pow_left₀ (show 2 * r ≠ 0 by omega) hε
  simpa only [pow_mul, sq_abs] using he.trans hbudget
end
section
open Finset
open Classical
def symmetricIntegerBox {r : ℕ} (R : Fin r → ℕ) : Finset (Fin r → ℤ) :=
  Icc (fun i => -(R i : ℤ)) (fun i => (R i : ℤ))
lemma e142L433 {r : ℕ} (R : Fin r → ℕ) :
    (symmetricIntegerBox R).Nonempty := by
  refine ⟨0, mem_Icc.mpr ⟨?_, ?_⟩⟩
  · intro i
    exact neg_nonpos.mpr (Int.natCast_nonneg _)
  · intro i
    exact Int.natCast_nonneg _
lemma e142L431 {r : ℕ} (R : Fin r → ℕ) :
    (∏ i : Fin r, (R i + 1)) ≤ (symmetricIntegerBox R).card := by
  let B := Fintype.piFinset (fun i : Fin r => Icc (0 : ℤ) (R i : ℤ))
  have hsub : B ⊆ symmetricIntegerBox R := by
    intro z hz
    have hi : ∀ i, z i ∈ Icc (0 : ℤ) (R i : ℤ) := Fintype.mem_piFinset.mp hz
    apply mem_Icc.mpr
    constructor
    · intro i
      exact (neg_nonpos.mpr (Int.natCast_nonneg _)).trans (mem_Icc.mp (hi i)).1
    · intro i
      exact (mem_Icc.mp (hi i)).2
  have hsingle (i : Fin r) : (Icc (0 : ℤ) (R i : ℤ)).card = R i + 1 := by
    rw [Int.card_Icc]
    have he : (R i : ℤ) + 1 - 0 = ((R i + 1 : ℕ) : ℤ) := by omega
    rw [he, Int.toNat_natCast]
  have hc : B.card = ∏ i : Fin r, (R i + 1) := by
    simp only [B, Fintype.card_piFinset, hsingle]
  rw [← hc]
  exact card_le_card hsub
lemma e142L434 {r : ℕ} (R : Fin r → ℕ) :
    (∏ i : Fin r, ((R i : ℝ) + 1)) ≤ ((symmetricIntegerBox R).card : ℝ) := by
  have h : (((∏ i : Fin r, (R i + 1) : ℕ)) : ℝ) ≤ (symmetricIntegerBox R).card :=
    Nat.cast_le.mpr (e142L431 R)
  simpa only [Nat.cast_prod, Nat.cast_add, Nat.cast_one] using h
end
section
lemma e142L377 (r : ℕ) :
    (r.factorial : ℝ) ≤ Real.exp ((r : ℝ) ^ 2) := by
  have hf : (r.factorial : ℝ) ≤ (r : ℝ) ^ r := by exact_mod_cast Nat.factorial_le_pow r
  have he : (r : ℝ) ≤ Real.exp (r : ℝ) := by
    have h := Real.add_one_le_exp (r : ℝ)
    linarith only [h]
  calc
    _ ≤ (r : ℝ) ^ r := hf
    _ ≤ Real.exp (r : ℝ) ^ r := pow_le_pow_left₀ (Nat.cast_nonneg _) he r
    _ = _ := by rw [← Real.exp_nat_mul]; congr 1; ring
lemma e142L374 (r : ℕ) (R C A : ℝ)
    (hr : (r : ℝ) ≤ R) (hC : 1 ≤ C) (hA : 0 ≤ A) (hlog : Real.log C ≤ A) :
    (r.factorial : ℝ) * C ^ r ≤ Real.exp (R ^ 2 + R * A) := by
  have hC0 : 0 < C := lt_of_lt_of_le (by norm_num) hC
  have hCexp : C ≤ Real.exp A := by
    calc
      _ = Real.exp (Real.log C) := (Real.exp_log hC0).symm
      _ ≤ _ := Real.exp_le_exp.mpr hlog
  have hp : C ^ r ≤ Real.exp ((r : ℝ) * A) := by
    simpa only [Real.exp_nat_mul] using pow_le_pow_left₀ hC0.le hCexp r
  have hsquare : (r : ℝ) ^ 2 ≤ R ^ 2 := pow_le_pow_left₀ (Nat.cast_nonneg _) hr 2
  have hprod : (r : ℝ) * A ≤ R * A := mul_le_mul_of_nonneg_right hr hA
  calc
    _ ≤ Real.exp ((r : ℝ) ^ 2) * Real.exp ((r : ℝ) * A) :=
      mul_le_mul (e142L377 r) hp (pow_nonneg hC0.le _) (Real.exp_nonneg _)
    _ = Real.exp ((r : ℝ) ^ 2 + (r : ℝ) * A) := (Real.exp_add _ _).symm
    _ ≤ _ := Real.exp_le_exp.mpr (add_le_add hsquare hprod)
theorem e142L55 (r : ℕ) (R B X : ℝ)
    (hr : (r : ℝ) ≤ R) (hB : 1 ≤ B) (hX : 0 ≤ X) (hBX : B ≤ Real.exp X) :
    (((2 * ⌈32 * B + 1⌉₊ + 1 : ℕ) : ℝ) ^ r) ≤ Real.exp (R * (68 + X)) := by
  have hc : (⌈32 * B + 1⌉₊ : ℝ) < 32 * B + 2 := by
    simpa only [add_assoc, one_add_one_eq_two] using
      Nat.ceil_lt_add_one (by linarith only [hB] : 0 ≤ 32 * B + 1)
  have hbase : ((2 * ⌈32 * B + 1⌉₊ + 1 : ℕ) : ℝ) ≤ 69 * B := by
    push_cast
    linarith only [hc, hB]
  have h69 : (69 : ℝ) ≤ Real.exp 68 := by
    have h := Real.add_one_le_exp 68
    norm_num at h
    exact h
  have hbexp : ((2 * ⌈32 * B + 1⌉₊ + 1 : ℕ) : ℝ) ≤ Real.exp (68 + X) := by
    calc
      _ ≤ 69 * B := hbase
      _ ≤ Real.exp 68 * Real.exp X :=
        mul_le_mul h69 hBX (by linarith only [hB]) (Real.exp_nonneg _)
      _ = _ := (Real.exp_add _ _).symm
  calc
    _ ≤ Real.exp (68 + X) ^ r := pow_le_pow_left₀ (Nat.cast_nonneg _) hbexp r
    _ = Real.exp ((r : ℝ) * (68 + X)) := (Real.exp_nat_mul _ _).symm
    _ ≤ _ := Real.exp_le_exp.mpr
      (mul_le_mul_of_nonneg_right hr (by linarith only [hX]))
end
section
open Finset Classical
lemma e142L349 {n r : ℕ} [NeZero n]
    (R : Fin r → ℕ) (L : (Fin r → ℤ) →+ ZMod n)
    (hL : Set.InjOn L (symmetricIntegerBox R : Set (Fin r → ℤ))) :
    0 < ((symmetricIntegerBox R).card : ℝ)/n ∧
      ((symmetricIntegerBox R).card : ℝ)/n ≤ 1 := by
  have hn : (0 : ℝ) < n := by exact_mod_cast NeZero.pos n
  have hcard : (symmetricIntegerBox R).card ≤ n := by
    calc
      _ = ((symmetricIntegerBox R).image L).card := (card_image_of_injOn hL).symm
      _ ≤ _ := by simpa only [ZMod.card] using card_le_univ ((symmetricIntegerBox R).image L)
  refine ⟨div_pos (by exact_mod_cast (e142L433 R).card_pos) hn, ?_⟩
  apply (div_le_one hn).mpr
  exact_mod_cast hcard
theorem e142L280 (r : ℕ) (hr : 1 ≤ r)
    (θ : ℝ) (hθ : 0 < θ) (hθ1 : θ ≤ 1) :
    let e := r^2+2*r
    let C := (r : ℝ)*(2 : ℝ)^e/θ
    1 ≤ C ∧ Real.log C ≤ (r : ℝ)^2+2*(r : ℝ)+Real.log (1/θ) := by
  let e := r^2+2*r
  have hr1 : (1 : ℝ) ≤ r := by exact_mod_cast hr
  have hpositive : (0 : ℝ) < r := zero_lt_one.trans_le hr1
  have hpow : (1 : ℝ) ≤ (2 : ℝ)^e := one_le_pow₀ (by norm_num)
  have hprod : (1 : ℝ) ≤ (r : ℝ)*(2 : ℝ)^e := by
    simpa only [one_mul] using mul_le_mul hr1 hpow (by norm_num) hpositive.le
  refine ⟨(le_div_iff₀ hθ).mpr (by simpa only [one_mul] using hθ1.trans hprod), ?_⟩
  change Real.log ((r : ℝ)*(2 : ℝ)^e/θ) ≤ _
  rw [Real.log_div (by positivity) hθ.ne', Real.log_mul hpositive.ne' (by positivity),
    Real.log_pow, one_div, Real.log_inv]
  have hlog2 : Real.log 2 ≤ 3/4 := Real.log_two_lt_d9.le.trans (by norm_num)
  by_cases hh : r = 1
  · subst r
    norm_num [e] at *
    linarith
  · have hr2 : (2 : ℝ) ≤ r := by exact_mod_cast (show 2 ≤ r by omega)
    have hlogr : Real.log (r : ℝ) ≤ (r : ℝ) := Real.log_le_self hpositive.le
    have hmul := mul_le_mul_of_nonneg_left hlog2 (show 0 ≤ (e : ℝ) from Nat.cast_nonneg _)
    have he : (e : ℝ) = (r : ℝ)^2+2*(r : ℝ) := by simp [e]
    rw [he] at hmul ⊢
    nlinarith only [hmul, hlogr, mul_nonneg hpositive.le (sub_nonneg.mpr hr2)]
end
section
open Finset Classical
lemma e142L231 {G : Type*} [AddCommGroup G] [Fintype G]
    (A : Finset G) : density A ≤ 1 := by
  classical
  have hN : (0 : ℝ) < Fintype.card G := by exact_mod_cast Fintype.card_pos
  rw [e142L230]
  apply (div_le_one hN).mpr
  exact_mod_cast card_le_univ A
lemma e142L114 {G : Type*} [AddCommGroup G] [Fintype G]
    (A : Finset G) (hA : A.Nonempty) (d : ℕ) :
    let ρ := density A/(8*max 1 (d : ℝ))
    let ε := ρ/64
    0 < ε ∧ ε ≤ 1/64 ∧ 2*Real.pi*ε ≤ ρ := by
  let ρ := density A/(8*max 1 (d : ℝ))
  have hδ : 0 < density A := e142L232 A hA
  have hM : (1 : ℝ) ≤ max 1 (d : ℝ) := le_max_left _ _
  have hρ : 0 < ρ := by dsimp [ρ]; positivity
  have hρ1 : ρ ≤ 1 := by
    apply (div_le_one (by positivity : (0 : ℝ) < 8*max 1 (d : ℝ))).mpr
    exact (e142L231 A).trans (by linarith only [hM])
  refine ⟨by positivity, div_le_div_of_nonneg_right hρ1 (by norm_num), ?_⟩
  have hπ : 2*Real.pi ≤ (64 : ℝ) := by linarith only [Real.pi_lt_four]
  calc
    _ ≤ 64*(ρ/64) := mul_le_mul_of_nonneg_right hπ (by positivity)
    _ = ρ := by ring
lemma e142L299 (M A B H D S γ P Q : ℝ)
    (hM : 0 < M) (hA : 0 ≤ A) (hP : 0 ≤ P)
    (hB : M*γ ≤ B) (hH : B ≤ P*H)
    (hD : H*A ≤ M*D) (hS : D ≤ Q*S) :
    A*γ ≤ P*Q*S := by
  have h : M*(A*γ) ≤ M*(P*Q*S) := by
    calc
      _ = (M*γ)*A := by ring
      _ ≤ B*A := mul_le_mul_of_nonneg_right hB hA
      _ ≤ (P*H)*A := mul_le_mul_of_nonneg_right hH hA
      _ = P*(H*A) := by ring
      _ ≤ P*(M*D) := mul_le_mul_of_nonneg_left hD hP
      _ ≤ P*(M*(Q*S)) := mul_le_mul_of_nonneg_left
        (mul_le_mul_of_nonneg_left hS hM.le) hP
      _ = _ := by ring
  exact (mul_le_mul_iff_right₀ hM).mp h
lemma e142L300 (N M A B γ : ℝ)
    (hN : 0 < N) (hγ : 0 ≤ γ) (hAM : A ≤ M) (hB : M*γ ≤ B) :
    (A/N)*γ ≤ B/N := by
  rw [div_mul_eq_mul_div]
  exact div_le_div_of_nonneg_right
    ((mul_le_mul_of_nonneg_right hAM hγ).trans hB) hN.le
end
section
lemma e142L301 (N c d K γ : ℝ) (hc : 0 < c) (hK : 0 ≤ K)
    (hγ : 0 < γ) (hcsize : γ*N ≤ c) (hdsize : d ≤ K*N) :
    d/c ≤ K/γ := by
  apply (div_le_div_iff₀ hc hγ).mpr
  calc
    d*γ ≤ (K*N)*γ := mul_le_mul_of_nonneg_right hdsize hγ.le
    _ = K*(γ*N) := by ring
    _ ≤ K*c := mul_le_mul_of_nonneg_left hcsize hK
theorem e142L302 (N M a c d K γ : ℝ)
    (hM : 0 < M) (hc : 0 < c) (hd : 0 ≤ d) (hK : 0 < K) (hγ : 0 < γ)
    (hcN : c ≤ N) (hcsize : γ*N ≤ c) (hdsize : d ≤ K*N)
    (hmodel : M ≤ 2*(d/c)^12*c) (hca : c ≤ 12*a) :
    M ≤ 2*(K/γ)^12*N ∧ γ/(24*(K/γ)^12) ≤ a/M := by
  have hratio := e142L301 N c d K γ hc hK.le hγ hcsize hdsize
  have hpower : (d/c)^12 ≤ (K/γ)^12 :=
    pow_le_pow_left₀ (div_nonneg hd hc.le) hratio 12
  have hsize : M ≤ 2*(K/γ)^12*N := by
    calc
      _ ≤ 2*(d/c)^12*c := hmodel
      _ ≤ 2*(K/γ)^12*c := mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_left hpower (by norm_num)) hc.le
      _ ≤ _ := mul_le_mul_of_nonneg_left hcN (by positivity)
  refine ⟨hsize, ?_⟩
  apply (div_le_div_iff₀ (by positivity : (0 : ℝ) < 24*(K/γ)^12) hM).mpr
  calc
    γ*M ≤ γ*(2*(K/γ)^12*N) := mul_le_mul_of_nonneg_left hsize hγ.le
    _ = 2*(K/γ)^12*(γ*N) := by ring
    _ ≤ 2*(K/γ)^12*(12*a) :=
      mul_le_mul_of_nonneg_left (hcsize.trans hca) (by positivity)
    _ = a*(24*(K/γ)^12) := by ring
theorem e142L101 (δ N M a c d : ℝ)
    (hδ : 0 < δ) (hM : 0 < M) (hc : 0 < c) (hd : 0 ≤ d)
    (hcN : c ≤ N) (hcmass : (δ/4)^10000*N ≤ 27*c)
    (hdmass : (δ^8/2)^72*d ≤ 2097152*N)
    (hmodel : M ≤ 2*(d/c)^12*c) (hca : c ≤ 12*a) :
    let γ := (δ/4)^10000/27
    let K := 2097152/(δ^8/2)^72
    M ≤ 2*(K/γ)^12*N ∧ γ/(24*(K/γ)^12) ≤ a/M := by
  let γ : ℝ := (δ/4)^10000/27
  let K : ℝ := 2097152/(δ^8/2)^72
  have hγ : 0 < γ := by dsimp [γ]; positivity
  have hK : 0 < K := by dsimp [K]; positivity
  have hcsize : γ*N ≤ c := by
    have h : ((δ/4)^10000*N)/27 ≤ c :=
      (div_le_iff₀ (by norm_num : (0 : ℝ) < 27)).mpr (by simpa only [mul_comm] using hcmass)
    simpa only [γ, div_mul_eq_mul_div] using h
  have hη : 0 < (δ^8/2)^72 := by positivity
  have hdsize : d ≤ K*N := by
    have h : d ≤ (2097152*N)/(δ^8/2)^72 :=
      (le_div_iff₀ hη).mpr (by simpa only [mul_comm] using hdmass)
    simpa only [K, div_mul_eq_mul_div] using h
  exact e142L302 N M a c d K γ hM hc hd hK hγ
    hcN hcsize hdsize hmodel hca
end
section
theorem e142L102 (p : ℝ) (hp : 0 ≤ p) :
    let δ := Real.exp (-p)
    let γ := (δ/4)^10000/27
    let K := 2097152/(δ^8/2)^72
    Real.log (2*(K/γ)^12) ≤ 1000000*(p+1) ∧
      Real.log ((24*(K/γ)^12)/γ) ≤ 1000000*(p+1) := by
  let δ := Real.exp (-p)
  let γ := (δ/4)^10000/27
  let K := 2097152/(δ^8/2)^72
  have hδ : 0 < δ := Real.exp_pos _
  have hγ : 0 < γ := by dsimp [γ]; positivity
  have hK : 0 < K := by dsimp [K]; positivity
  have hγeq : Real.log γ = 10000*(-p-Real.log 4)-Real.log 27 := by
    dsimp [γ, δ]
    rw [Real.log_div (by positivity) (by norm_num), Real.log_pow,
      Real.log_div (by positivity) (by norm_num), Real.log_exp]
    norm_num
  have hKeq : Real.log K = 93*Real.log 2+576*p := by
    dsimp [K, δ]
    rw [Real.log_div (by norm_num) (by positivity), Real.log_pow,
      Real.log_div (by positivity) (by norm_num), Real.log_pow, Real.log_exp,
      show (2097152 : ℝ) = 2^21 by norm_num, Real.log_pow]
    norm_num
    ring
  have hlog2 : Real.log 2 ≤ 1 := by
    have h := Real.log_le_sub_one_of_pos (by norm_num : (0 : ℝ) < 2)
    norm_num at h
    exact h
  have hlog4 : Real.log 4 ≤ 4 := Real.log_le_self (by norm_num)
  have hlog27 : Real.log 27 ≤ 27 := Real.log_le_self (by norm_num)
  have hlog24 : Real.log 24 ≤ 24 := Real.log_le_self (by norm_num)
  have hγlog : -60000*(p+1) ≤ Real.log γ := by
    rw [hγeq]
    nlinarith only [hp, hlog4, hlog27]
  have hKlog : Real.log K ≤ 1000*(p+1) := by
    rw [hKeq]
    nlinarith only [hp, hlog2]
  have hratio : Real.log (K/γ) = Real.log K-Real.log γ :=
    Real.log_div hK.ne' hγ.ne'
  constructor
  · rw [Real.log_mul (by norm_num) (by positivity), Real.log_pow, hratio]
    norm_num
    nlinarith only [hp, hlog2, hγlog, hKlog]
  · rw [Real.log_div (by positivity) hγ.ne',
      Real.log_mul (by norm_num) (by positivity), Real.log_pow, hratio]
    norm_num
    nlinarith only [hp, hlog24, hγlog, hKlog]
theorem e142L124 (d P : ℝ) (hd : 0 < d)
    (hP : 1 ≤ P) (hlog : Real.log (1/d) ≤ P) :
    ∃ r : ℕ, 1 ≤ r ∧ (r : ℝ) ≤ P+2 ∧ ((r+2 : ℕ) : ℝ) ≤ P+4 ∧
      1 ≤ d*(4 : ℝ)^r := by
  let r : ℕ := ⌈P+1⌉₊
  have hlo : P+1 ≤ (r : ℝ) := Nat.le_ceil _
  have hhi : (r : ℝ) < P+2 := by
    simpa only [add_assoc, one_add_one_eq_two] using
      Nat.ceil_lt_add_one (by linarith only [hP] : 0 ≤ P+1)
  have hr : 1 ≤ r := by
    have h : (1 : ℝ) ≤ r := by linarith only [hP, hlo]
    exact_mod_cast h
  have hlog4 : (1 : ℝ) ≤ Real.log 4 := by
    have h := Real.one_sub_inv_le_log_of_pos (by norm_num : (0 : ℝ) < 2)
    rw [show (4 : ℝ) = 2^2 by norm_num, Real.log_pow]
    norm_num at h ⊢
    linarith only [h]
  have harg : Real.log (1/d) ≤ (r : ℝ)*Real.log 4 := by
    have hmul := mul_le_mul_of_nonneg_left hlog4 (Nat.cast_nonneg r : (0 : ℝ) ≤ r)
    calc
      _ ≤ P := hlog
      _ ≤ (r : ℝ) := by linarith only [hlo]
      _ ≤ _ := by simpa only [mul_one] using hmul
  have hpow : 1/d ≤ (4 : ℝ)^r := by
    have h := Real.exp_le_exp.mpr harg
    rw [Real.exp_log (by positivity), Real.exp_nat_mul,
      Real.exp_log (by norm_num : (0 : ℝ) < 4)] at h
    exact h
  refine ⟨r, hr, hhi.le, ?_, ?_⟩
  · push_cast
    linarith only [hhi]
  · simpa only [mul_comm] using (div_le_iff₀ hd).mp hpow
end
section
open Finset
open scoped Pointwise
lemma e142L113 (p : ℝ) (hp : 0 ≤ p) :
    Real.log (324/(Real.exp (-p)/4)^10000) ≤ 1000000*(p+1) := by
  have h4 : Real.log 4 ≤ (4 : ℝ) := Real.log_le_self (by norm_num)
  have h324 : Real.log 324 ≤ (324 : ℝ) := Real.log_le_self (by norm_num)
  rw [Real.log_div (by norm_num) (by positivity),Real.log_pow,
    Real.log_div (by positivity) (by norm_num),Real.log_exp]
  norm_num
  linarith only [h4,h324,hp]
theorem e142L29 {n : ℕ} [NeZero n]
    (f : ZMod n → ℂ) (hf : ∀ x, ‖f x‖ ≤ 1) (p : ℝ) (hp : 0 ≤ p)
    (hE : Real.exp (-p)^8 ≤ complexCubicEnergy f)
    (hmodel : ∀ U : Finset (Fin 2 → ℤ), U.Nonempty →
      ∃ (m : ℕ+) (J : Finset (Fin 2 → ℤ)) (F : (Fin 2 → ℤ) → ZMod m),
        J ⊆ U ∧ U.card ≤ 2*6*J.card ∧
        IsAddFreimanIso 6 (J : Set (Fin 2 → ℤ)) (J.image F : Set (ZMod m)) F ∧
        (m : ℝ) ≤ 2*((U-U).card/(U.card : ℝ))^(2*6)*U.card) :
    ∃ (m : ℕ+) (S : Finset (ZMod n)) (A : Finset (ZMod m))
      (φ ψ : ZMod m → ZMod n),
      S.Nonempty ∧ A.Nonempty ∧ A.card = S.card ∧
      IsAddFreimanIso 6 (A : Set (ZMod m)) (S : Set (ZMod n)) φ ∧
      IsAddFreimanHom 6 (A : Set (ZMod m)) Set.univ ψ ∧
      Real.log (1/density A) ≤ 1000000*(p+1) ∧
      Real.log (1/(A.card/(n : ℝ))) ≤ 1000000*(p+1) ∧
      A.card/(n : ℝ) ≤ 1 ∧
      ∀ x ∈ A, Real.exp (-p)^8/2 ≤ Complex.normSq
        (fourierCoeff (complexForwardDerivative f (φ x)) (AddChar.zmodAddEquiv (ψ x))) := by
  let δ := Real.exp (-p)
  have hδ : 0 < δ := Real.exp_pos _
  have hδ1 : δ ≤ 1 := Real.exp_le_one_iff.mpr (by linarith only [hp])
  obtain ⟨m,S,A,φ,ψ,d₀,d₁,hS,hAS,hd₀,hd₀n,hmass,hdiff,hsize,hca,hφ,hψ,hcoeff⟩ :=
    e142L27 f hf δ hδ hδ1 hE
      (by simpa only [Finset.coe_image] using hmodel)
  have hA : A.Nonempty := card_pos.mp (by simpa only [hAS] using hS.card_pos)
  have hn : (0 : ℝ) < n := by exact_mod_cast NeZero.pos n
  have hm : (0 : ℝ) < (m : ℕ) := by exact_mod_cast m.pos
  have ha : (0 : ℝ) < A.card := by exact_mod_cast hA.card_pos
  have hc : (0 : ℝ) < d₀ := by exact_mod_cast hd₀
  have hca' : (d₀ : ℝ) ≤ 12*A.card := by exact_mod_cast hca
  have hd₀n' : (d₀ : ℝ) ≤ n := by exact_mod_cast hd₀n
  let γ := (δ/4)^10000/27
  let K := 2097152/(δ^8/2)^72
  have hγ : 0 < γ := by dsimp [γ]; positivity
  have hK : 0 < K := by dsimp [K]; positivity
  obtain ⟨_,hdensity⟩ := e142L101 δ n m A.card d₀ d₁
    hδ hm hc (Nat.cast_nonneg _) hd₀n' hmass hdiff hsize hca'
  have hmodelLog : Real.log (1/density A) ≤ 1000000*(p+1) := by
    rw [e142L230]
    simp only [ZMod.card, Fintype.card_fin] at hdensity ⊢
    have hinv := one_div_le_one_div_of_le (by positivity : (0 : ℝ) < γ/(24*(K/γ)^12)) hdensity
    have hlog := Real.log_le_log (by positivity : (0 : ℝ) < 1/(A.card/(m : ℝ))) hinv
    have hcost := (e142L102 p hp).2
    have he : 1/(γ/(24*(K/γ)^12)) = (24*(K/γ)^12)/γ := by field_simp
    rw [he] at hlog
    exact hlog.trans hcost
  have hsmall : (δ/4)^10000/324 ≤ A.card/(n : ℝ) := by
    apply (div_le_div_iff₀ (by norm_num : (0 : ℝ) < 324) hn).mpr
    nlinarith only [hmass,hca']
  have horiginalLog : Real.log (1/(A.card/(n : ℝ))) ≤ 1000000*(p+1) := by
    have hinv := one_div_le_one_div_of_le
      (by positivity : (0 : ℝ) < (δ/4)^10000/324) hsmall
    have hlog := Real.log_le_log (by positivity : (0 : ℝ) < 1/(A.card/(n : ℝ))) hinv
    have he : 1/((δ/4)^10000/324) = 324/(δ/4)^10000 := by field_simp
    rw [he] at hlog
    exact hlog.trans (e142L113 p hp)
  refine ⟨m,S,A,φ,ψ,hS,hA,hAS,hφ,hψ,hmodelLog,horiginalLog,?_,hcoeff⟩
  apply (div_le_one hn).mpr
  rw [hAS]
  exact_mod_cast (show S.card ≤ n by simpa only [ZMod.card] using card_le_univ S)
end
section
open Finset
open Classical
lemma e142L155 {I : Type*} [Fintype I] [Nonempty I]
    (f : I → ℝ) (hf : ∀ i, 0 < f i) :
    (𝔼 i : I, Real.log (f i)) ≤ Real.log (𝔼 i : I, f i) := by
  have hM : 0 < 𝔼 i : I, f i := expect_pos (fun i _ => hf i) univ_nonempty
  have hpoint (i : I) : Real.log (f i) - Real.log (𝔼 j : I, f j) ≤
      f i / (𝔼 j : I, f j) - 1 := by
    have h := Real.log_le_sub_one_of_pos (div_pos (hf i) hM)
    rwa [Real.log_div (ne_of_gt (hf i)) (ne_of_gt hM)] at h
  have hav := expect_le_expect (s := univ) (fun i _ => hpoint i)
  simp only [expect_sub_distrib, Fintype.expect_const, ← expect_div,
    div_self (ne_of_gt hM), sub_self] at hav
  exact sub_nonpos.mp hav
lemma e142L289 (z : ℝ) (hz : -(1 / 2 : ℝ) ≤ z) :
    z - 2 * z ^ 2 ≤ Real.log (1 + z) := by
  have hpos : 0 < 1 + z := by linarith only [hz]
  have hmul : 0 ≤ z ^ 2 * (1 + 2 * z) :=
    mul_nonneg (sq_nonneg z) (by linarith only [hz])
  have hfrac : z - 2 * z ^ 2 ≤ z / (1 + z) := by
    apply (le_div_iff₀ hpos).mpr
    nlinarith only [hmul]
  calc
    _ ≤ z / (1 + z) := hfrac
    _ = 1 - (1 + z)⁻¹ := by field_simp; ring
    _ ≤ _ := Real.one_sub_inv_le_log_of_pos hpos
lemma e142L422 {U : Type*} [Fintype U]
    (A : Finset U) (hA : A.Nonempty) (f : U → ℝ)
    (hf : ∀ x, 0 ≤ f x) (hmean : (𝔼 x : U, f x) ≤ 1) :
    (𝔼 a : ↥A, f a.val) ≤ (Fintype.card U : ℝ) / (A.card : ℝ) := by
  have hApos : 0 < (A.card : ℝ) := by exact_mod_cast card_pos.mpr hA
  have hsum : (∑ a : ↥A, f a.val) ≤ (Fintype.card U : ℝ) := by
    calc
      _ = ∑ x ∈ A, f x := sum_coe_sort _ _
      _ ≤ ∑ x : U, f x := sum_le_sum_of_subset_of_nonneg (subset_univ _)
        (fun x _ _ => hf x)
      _ = (Fintype.card U : ℝ) * (𝔼 x : U, f x) := (Fintype.card_mul_expect f).symm
      _ ≤ (Fintype.card U : ℝ) * 1 := mul_le_mul_of_nonneg_left hmean (Nat.cast_nonneg _)
      _ = _ := mul_one _
  apply (le_div_iff₀ hApos).mpr
  have he := Fintype.card_mul_expect (fun a : ↥A => f a.val)
  simp only [Fintype.card_coe] at he
  calc
    _ = (A.card : ℝ) * (𝔼 a : ↥A, f a.val) := mul_comm _ _
    _ = ∑ a : ↥A, f a.val := he
    _ ≤ _ := hsum
lemma e142L424 {U : Type*} [Fintype U]
    (A : Finset U) (hA : A.Nonempty) (f : U → ℝ)
    (hf : ∀ x, 0 < f x) (hmean : (𝔼 x : U, f x) ≤ 1) :
    (𝔼 a : ↥A, Real.log (f a.val)) ≤ Real.log ((Fintype.card U : ℝ) / (A.card : ℝ)) := by
  letI : Nonempty ↥A := ⟨⟨hA.choose, hA.choose_spec⟩⟩
  have hpos : 0 < 𝔼 a : ↥A, f a.val := expect_pos (fun a _ => hf a.val) univ_nonempty
  exact (e142L155 (fun a : ↥A => f a.val) (fun a => hf a.val)).trans
    (Real.log_le_log hpos (e142L422 A hA f (fun x => (hf x).le) hmean))
end
section
open Finset
open scoped ComplexConjugate
open Classical
variable {G : Type*} [AddCommGroup G] [Fintype G]
lemma e142L389 (A : Finset G) (hA : A.Nonempty)
    (Λ : Finset (AddChar G ℂ)) (χ : AddChar G ℂ) (hχ : χ ∈ Λ)
    (hlarge : (1 / 4 : ℝ) ≤ Complex.normSq (meanCharacter A χ)) :
    (1 / 128 : ℝ) ≤ 𝔼 a : ↥A,
      Real.log (1 + (rieszCoeff A Λ (1 / 16) χ * χ a.val).re) := by
  letI : Nonempty ↥A := ⟨⟨hA.choose, hA.choose_spec⟩⟩
  let z : ↥A → ℝ := fun a => (rieszCoeff A Λ (1 / 16) χ * χ a.val).re
  have habs (a : ↥A) : |z a| ≤ (1 / 16 : ℝ) :=
    e142L386 A hA Λ (1 / 16) (by norm_num) χ a.val
  have hpoint (a : ↥A) : z a - 2 * (1 / 16 : ℝ) ^ 2 ≤ Real.log (1 + z a) := by
    have hz : -(1 / 2 : ℝ) ≤ z a := by linarith only [(abs_le.mp (habs a)).1]
    have hs : z a ^ 2 ≤ (1 / 16 : ℝ) ^ 2 := by
      have h := pow_le_pow_left₀ (abs_nonneg (z a)) (habs a) 2
      simpa only [sq_abs] using h
    have hl := e142L289 (z a) hz
    nlinarith only [hs, hl]
  have hav : (𝔼 a : ↥A, z a) - 2 * (1 / 16 : ℝ) ^ 2 ≤
      𝔼 a : ↥A, Real.log (1 + z a) := by
    have h := expect_le_expect (s := univ) (fun a _ => hpoint a)
    simpa only [expect_sub_distrib, Fintype.expect_const] using h
  have hm : (𝔼 a : ↥A, z a) = (1 / 16 : ℝ) * Complex.normSq (meanCharacter A χ) :=
    e142L387 A Λ (1 / 16) χ hχ
  rw [hm] at hav
  have hlo : (1 / 128 : ℝ) ≤ (1 / 16 : ℝ) * Complex.normSq (meanCharacter A χ) -
      2 * (1 / 16 : ℝ) ^ 2 := by nlinarith only [hlarge]
  exact hlo.trans hav
lemma e142L388 (A : Finset G) (hA : A.Nonempty)
    (Λ : Finset (AddChar G ℂ))
    (hlarge : ∀ χ ∈ Λ, (1 / 4 : ℝ) ≤ Complex.normSq (meanCharacter A χ)) :
    (Λ.card : ℝ) / 128 ≤ 𝔼 a : ↥A, Real.log (rieszProduct A Λ (1 / 16) a.val) := by
  have hfactor (χ : AddChar G ℂ) (x : G) :
      0 < 1 + (rieszCoeff A Λ (1 / 16) χ * χ x).re := by
    have h := (abs_le.mp (e142L386 A hA Λ (1 / 16) (by norm_num) χ x)).1
    linarith only [h]
  have hlog (x : G) : Real.log (rieszProduct A Λ (1 / 16) x) =
      ∑ χ : AddChar G ℂ, Real.log (1 + (rieszCoeff A Λ (1 / 16) χ * χ x).re) :=
    Real.log_prod (fun χ _ => ne_of_gt (hfactor χ x))
  have hconst : (Λ.card : ℝ) / 128 =
      ∑ χ : AddChar G ℂ, if χ ∈ Λ then (1 / 128 : ℝ) else 0 := by
    simp [div_eq_mul_inv]
  calc
    _ = ∑ χ : AddChar G ℂ, if χ ∈ Λ then (1 / 128 : ℝ) else 0 := hconst
    _ ≤ ∑ χ : AddChar G ℂ, 𝔼 a : ↥A,
        Real.log (1 + (rieszCoeff A Λ (1 / 16) χ * χ a.val).re) := by
      apply sum_le_sum
      intro χ _
      by_cases hχ : χ ∈ Λ
      · rw [if_pos hχ]
        exact e142L389 A hA Λ χ hχ (hlarge χ hχ)
      · rw [if_neg hχ]
        simp only [rieszCoeff, if_neg hχ, zero_mul, Complex.zero_re, add_zero,
          Real.log_one, expect_const_zero]
        exact le_rfl
    _ = _ := by
      simp_rw [hlog]
      rw [expect_sum_comm]
theorem e142L121 (A : Finset G) (hA : A.Nonempty)
    (Λ : Finset (AddChar G ℂ)) (hΛ : AddDissociated (Λ : Set (AddChar G ℂ)))
    (hlarge : ∀ χ ∈ Λ, (1 / 4 : ℝ) ≤ Complex.normSq (meanCharacter A χ)) :
    (Λ.card : ℝ) ≤ 128 * Real.log ((Fintype.card G : ℝ) / (A.card : ℝ)) := by
  have hl := e142L388 A hA Λ hlarge
  have hu := e142L424 A hA (rieszProduct A Λ (1 / 16))
    (fun x => e142L385 A hA Λ (1 / 16) (by norm_num) (by norm_num) x)
    (le_of_eq (e142L384 A Λ hΛ (1 / 16)))
  linarith only [hl, hu]
def largeMeanSpectrum (A : Finset G) : Finset (AddChar G ℂ) :=
  univ.filter (fun χ => (1 / 4 : ℝ) ≤ Complex.normSq (meanCharacter A χ))
theorem e142L285 (A : Finset G) (hA : A.Nonempty) :
    ∃ Λ ⊆ largeMeanSpectrum A,
      Λ.card ≤ ⌈128 * Real.log ((Fintype.card G : ℝ) / (A.card : ℝ))⌉₊ ∧
      largeMeanSpectrum A ⊆ addSpan Λ := by
  apply exists_subset_addSpan_card_le_of_forall_addDissociated
  intro Λ hsub hdis
  have hlarge : ∀ χ ∈ Λ, (1 / 4 : ℝ) ≤ Complex.normSq (meanCharacter A χ) := by
    intro χ hχ
    exact (mem_filter.mp (hsub hχ)).2
  have hreal := e142L121 A hA Λ hdis hlarge
  have hceil : 128 * Real.log ((Fintype.card G : ℝ) / (A.card : ℝ)) ≤
      (⌈128 * Real.log ((Fintype.card G : ℝ) / (A.card : ℝ))⌉₊ : ℝ) := Nat.le_ceil _
  exact_mod_cast hreal.trans hceil
end
section
open Finset
open scoped ComplexConjugate
open Classical
variable {G : Type*} [AddCommGroup G] [Fintype G]
def translateFourierSmooth (A : Finset G) (f : G → ℂ) : ℕ → G → ℂ
  | 0 => f
  | k + 1 => complexTranslateAverage A (translateFourierSmooth A f k)
lemma e142L197 (A : Finset G) (f : G → ℂ)
    (k : ℕ) (χ : AddChar G ℂ) :
    fourierCoeff (translateFourierSmooth A f k) χ =
      conj (meanCharacter A χ) ^ k * fourierCoeff f χ := by
  induction k with
  | zero => simp only [translateFourierSmooth, pow_zero, one_mul]
  | succ k ih =>
    rw [translateFourierSmooth, e142L185, ih, pow_succ]
    ring
lemma e142L198 (A : Finset G) (f : G → ℂ)
    (k : ℕ) (χ : AddChar G ℂ) :
    ‖fourierCoeff (translateFourierSmooth A f k) χ‖ =
      ‖meanCharacter A χ‖ ^ k * ‖fourierCoeff f χ‖ := by
  rw [e142L197, norm_mul, norm_pow, Complex.norm_conj]
lemma e142L199 (A : Finset G) (hA : A.Nonempty)
    (f : G → ℂ) (k : ℕ) (χ : AddChar G ℂ) :
    ‖fourierCoeff (translateFourierSmooth A f k) χ‖ ≤ ‖fourierCoeff f χ‖ := by
  rw [e142L198]
  have hp := pow_le_pow_left₀ (norm_nonneg (meanCharacter A χ))
    (e142L291 A hA χ) k
  simpa only [one_pow, one_mul] using mul_le_mul_of_nonneg_right hp (norm_nonneg _)
lemma e142L200 (A : Finset G) (f : G → ℂ) (k : ℕ)
    (χ : AddChar G ℂ) (hχ : χ ∉ largeMeanSpectrum A) :
    ‖fourierCoeff (translateFourierSmooth A f k) χ‖ ≤
      (1 / 2 : ℝ) ^ k * ‖fourierCoeff f χ‖ := by
  have hw : Complex.normSq (meanCharacter A χ) ≤ 1 / 4 := by
    by_contra! hw
    exact hχ (mem_filter.mpr ⟨mem_univ _, hw.le⟩)
  have hn : ‖meanCharacter A χ‖ ≤ (1 / 2 : ℝ) := by
    rw [Complex.normSq_eq_norm_sq] at hw
    nlinarith only [hw, norm_nonneg (meanCharacter A χ)]
  rw [e142L198]
  exact mul_le_mul_of_nonneg_right
    (pow_le_pow_left₀ (norm_nonneg _) hn k) (norm_nonneg _)
lemma e142L235 (f : G → ℂ) (x d : G) :
    ‖f (x + d) - f x‖ ≤
      ∑ χ : AddChar G ℂ, ‖fourierCoeff f χ‖ * ‖χ d - 1‖ := by
  have he : f (x + d) - f x =
      ∑ χ : AddChar G ℂ, (fourierCoeff f χ * χ x) * (χ d - 1) := by
    rw [← e142L201 f (x + d), ← e142L201 f x, ← sum_sub_distrib]
    apply sum_congr rfl
    intro χ _
    rw [AddChar.map_add_eq_mul]
    ring
  rw [he]
  calc
    _ ≤ ∑ χ : AddChar G ℂ, ‖(fourierCoeff f χ * χ x) * (χ d - 1)‖ := norm_sum_le _ _
    _ = _ := by
      apply sum_congr rfl
      intro χ _
      rw [norm_mul, norm_mul, χ.norm_apply, mul_one]
lemma e142L225 (χ : AddChar G ℂ) (d : G) : ‖χ d - 1‖ ≤ 2 := by
  calc
    _ ≤ ‖χ d‖ + ‖(1 : ℂ)‖ := norm_sub_le _ _
    _ = _ := by rw [χ.norm_apply, norm_one]; norm_num
theorem e142L439 (A : Finset G) (hA : A.Nonempty)
    (f : G → ℂ) (k : ℕ) (x d : G) (ρ : ℝ) (hρ : 0 ≤ ρ)
    (hd : ∀ χ ∈ largeMeanSpectrum A, ‖χ d - 1‖ ≤ ρ) :
    ‖translateFourierSmooth A f k (x + d) - translateFourierSmooth A f k x‖ ≤
      (ρ + 2 * (1 / 2 : ℝ) ^ k) * (∑ χ : AddChar G ℂ, ‖fourierCoeff f χ‖) := by
  have hq : 0 ≤ (1 / 2 : ℝ) ^ k := pow_nonneg (by norm_num) _
  have hterm (χ : AddChar G ℂ) :
      ‖fourierCoeff (translateFourierSmooth A f k) χ‖ * ‖χ d - 1‖ ≤
        (ρ + 2 * (1 / 2 : ℝ) ^ k) * ‖fourierCoeff f χ‖ := by
    by_cases hχ : χ ∈ largeMeanSpectrum A
    · have h := mul_le_mul (e142L199 A hA f k χ)
        (hd χ hχ) (norm_nonneg _) (norm_nonneg _)
      have he := mul_nonneg hq (norm_nonneg (fourierCoeff f χ))
      nlinarith only [h, he]
    · have h := mul_le_mul (e142L200 A f k χ hχ)
        (e142L225 χ d) (norm_nonneg _)
        (mul_nonneg hq (norm_nonneg _))
      have he := mul_nonneg hρ (norm_nonneg (fourierCoeff f χ))
      nlinarith only [h, he]
  calc
    _ ≤ ∑ χ : AddChar G ℂ,
        ‖fourierCoeff (translateFourierSmooth A f k) χ‖ * ‖χ d - 1‖ :=
      e142L235 (translateFourierSmooth A f k) x d
    _ ≤ ∑ χ : AddChar G ℂ,
        (ρ + 2 * (1 / 2 : ℝ) ^ k) * ‖fourierCoeff f χ‖ :=
      sum_le_sum (fun χ _ => hterm χ)
    _ = _ := (mul_sum _ _ _).symm
end
section
open Finset
open scoped Pointwise
open Classical
variable {G : Type*} [AddCommGroup G] [Fintype G]
lemma e142L44 (A : Finset G) (hA : A.Nonempty)
    (f g : G → ℂ) (ε : ℝ) (hε : ∀ x, ‖f x-g x‖ ≤ ε) (x : G) :
    ‖complexTranslateAverage A f x-complexTranslateAverage A g x‖ ≤ ε := by
  letI : Nonempty ↥A := ⟨⟨hA.choose, hA.choose_spec⟩⟩
  unfold complexTranslateAverage
  rw [← expect_sub_distrib]
  calc
    _ ≤ 𝔼 a : ↥A, ‖f (x-a.val)-g (x-a.val)‖ := e142L52 _
    _ ≤ 𝔼 _a : ↥A, ε := expect_le_expect (fun a _ => hε _)
    _ = ε := Fintype.expect_const _
lemma e142L43 (A : Finset G) (hA : A.Nonempty)
    (f : G → ℂ) (ε : ℝ) (hperiod : ∀ a ∈ A, ∀ x, ‖f (x-a)-f x‖ ≤ ε) (x : G) :
    ‖complexTranslateAverage A f x-f x‖ ≤ ε := by
  letI : Nonempty ↥A := ⟨⟨hA.choose, hA.choose_spec⟩⟩
  have he : complexTranslateAverage A f x-f x = (𝔼 a : ↥A, (f (x-a.val)-f x)) := by
    simp only [complexTranslateAverage, expect_sub_distrib, Fintype.expect_const]
  rw [he]
  calc
    _ ≤ 𝔼 a : ↥A, ‖f (x-a.val)-f x‖ := e142L52 _
    _ ≤ 𝔼 _a : ↥A, ε := expect_le_expect (fun a _ => hperiod a.val a.property x)
    _ = ε := Fintype.expect_const _
theorem e142L438 (A : Finset G) (hA : A.Nonempty)
    (f : G → ℂ) (ε : ℝ) (hstep : ∀ x, ‖complexTranslateAverage A f x-f x‖ ≤ ε)
    (q : ℕ) : ∀ x, ‖translateFourierSmooth A f q x-f x‖ ≤ (q : ℝ)*ε := by
  induction q with
  | zero => intro x; simp [translateFourierSmooth]
  | succ q ih =>
    intro x
    rw [translateFourierSmooth]
    calc
      _ = ‖(complexTranslateAverage A (translateFourierSmooth A f q) x-complexTranslateAverage A f x) +
          (complexTranslateAverage A f x-f x)‖ := by congr 1; ring
      _ ≤ ‖complexTranslateAverage A (translateFourierSmooth A f q) x-complexTranslateAverage A f x‖ +
          ‖complexTranslateAverage A f x-f x‖ := norm_add_le _ _
      _ ≤ (q : ℝ)*ε+ε := add_le_add
        (e142L44 A hA _ f _ ih x) (hstep x)
      _ = _ := by push_cast; ring
theorem e142L437 (A : Finset G) (hA : A.Nonempty)
    (hneg : ∀ a ∈ A, -a ∈ A) (f : G → ℂ) (ε : ℝ)
    (hperiod : ∀ a ∈ A, ∀ x, ‖f (x+a)-f x‖ ≤ ε) (q : ℕ) :
    ∀ x, ‖translateFourierSmooth A f q x-f x‖ ≤ (q : ℝ)*ε := by
  apply e142L438 A hA f ε _ q
  intro x
  apply e142L43 A hA f ε _ x
  intro a ha y
  simpa only [sub_eq_add_neg] using hperiod (-a) (hneg a ha) y
end
section
open Finset
open scoped Pointwise
open Classical
variable {K : Type*} [Field K] [Fintype K]
variable {p : ℕ} [Fact p.Prime]
local instance bohrProgressionsDecidableEq : DecidableEq (ZMod p) := Classical.decEq _
end
section
open Finset
open scoped Pointwise ComplexConjugate
open Classical
lemma e142L23 {G I : Type*} [AddCommGroup G] [Fintype G]
    (s : Finset I) (ψ : I → AddChar G ℂ) (x : G) :
    ‖(∑ i ∈ s, ψ i) x - 1‖ ≤ ∑ i ∈ s, ‖ψ i x - 1‖ := by
  induction s using Finset.induction_on with
  | empty => simp
  | @insert a s ha ih =>
    rw [sum_insert ha, AddChar.add_apply, sum_insert ha]
    have he : ψ a x * (∑ i ∈ s, ψ i) x - 1 =
        (ψ a x - 1) + ψ a x * ((∑ i ∈ s, ψ i) x - 1) := by ring
    calc
      _ = ‖(ψ a x - 1) + ψ a x * ((∑ i ∈ s, ψ i) x - 1)‖ := congrArg norm he
      _ ≤ ‖ψ a x - 1‖ + ‖ψ a x * ((∑ i ∈ s, ψ i) x - 1)‖ := norm_add_le _ _
      _ = ‖ψ a x - 1‖ + ‖(∑ i ∈ s, ψ i) x - 1‖ := by
        rw [norm_mul, (ψ a).norm_apply, one_mul]
      _ ≤ _ := add_le_add le_rfl ih
lemma e142L20 {G : Type*} [AddCommGroup G] [Fintype G]
    (χ : AddChar G ℂ) (x : G) : ‖(-χ) x - 1‖ = ‖χ x - 1‖ := by
  rw [AddChar.neg_apply, AddChar.map_neg_eq_conj]
  have he : conj (χ x) - 1 = conj (χ x - 1) := by simp
  rw [he, Complex.norm_conj]
end
section
open Finset
open scoped Pointwise
open Classical
variable {G : Type*} [AddCommGroup G] [Fintype G]
theorem e142L242 (A B : Finset G) (hA : A.Nonempty)
    (hδ : 0 < density A) (hB : B.Nonempty) (q : ℕ) (ε ρ : ℝ) (hρ : 0 ≤ ρ)
    (hclose : ∀ x, ‖translateFourierSmooth B (genericLopezRossDifference A) q x -
      genericLopezRossDifference A x‖ ≤ ε)
    (hbudget : 2 * ε + (ρ + 2 * (1 / 2 : ℝ) ^ q) / density A < 1)
    (d : G) (hd : ∀ χ ∈ largeMeanSpectrum B, ‖χ d - 1‖ ≤ ρ) :
    d ∈ (A - A) - (A - A) := by
  let u := genericLopezRossDifference A
  let v := translateFourierSmooth B u q
  have hcoef : (∑ χ : AddChar G ℂ, ‖fourierCoeff u χ‖) ≤ 1 / density A :=
    e142L222 A hδ
  have hvar : ‖v d - v 0‖ ≤ (ρ + 2 * (1 / 2 : ℝ) ^ q) / density A := by
    have h := e142L439 B hB u q 0 d ρ hρ hd
    simp only [zero_add] at h
    calc
      _ ≤ (ρ + 2 * (1 / 2 : ℝ) ^ q) *
          (∑ χ : AddChar G ℂ, ‖fourierCoeff u χ‖) := h
      _ ≤ (ρ + 2 * (1 / 2 : ℝ) ^ q) * (1 / density A) :=
        mul_le_mul_of_nonneg_left hcoef (by positivity)
      _ = _ := by ring
  have hnorm : ‖u d - u 0‖ ≤
      2 * ε + (ρ + 2 * (1 / 2 : ℝ) ^ q) / density A := by
    calc
      _ = ‖(u d - v d) + (v d - v 0) + (v 0 - u 0)‖ := by
        congr 1
        abel
      _ ≤ ‖u d - v d‖ + ‖v d - v 0‖ + ‖v 0 - u 0‖ :=
        (norm_add_le _ _).trans (add_le_add (norm_add_le _ _) le_rfl)
      _ ≤ ε + (ρ + 2 * (1 / 2 : ℝ) ^ q) / density A + ε := by
        apply add_le_add
        · exact add_le_add (by simpa only [norm_sub_rev] using hclose d) hvar
        · exact hclose 0
      _ = _ := by ring
  by_contra hn
  have hz : u d = 0 := e142L223 A d hn
  have ho : u 0 = 1 := e142L221 A hA
  rw [hz, ho] at hnorm
  norm_num at hnorm
  linarith only [hnorm, hbudget]
end
section
open Finset
open scoped Pointwise
open Classical
variable {G : Type*} [AddCommGroup G] [Fintype G]
def genericComplexBohr (S : Finset (AddChar G ℂ)) (ρ : ℝ) : Finset G :=
  univ.filter (fun h => ∀ χ ∈ S, ‖χ h - 1‖ ≤ ρ)
theorem e142L220 (Λ : Finset (AddChar G ℂ))
    (ρ : ℝ) (hρ : 0 ≤ ρ) :
    genericComplexBohr Λ ρ ⊆ genericComplexBohr (addSpan Λ) ((Λ.card : ℝ) * ρ) := by
  intro x hx
  apply mem_filter.mpr
  refine ⟨mem_univ _, ?_⟩
  intro χ hχ
  obtain ⟨ε, hε, he⟩ := mem_addSpan.mp hχ
  rw [← he]
  calc
    _ ≤ ∑ ψ ∈ Λ, ‖(ε ψ • ψ) x - 1‖ := e142L23 Λ (fun ψ => ε ψ • ψ) x
    _ ≤ ∑ _ψ ∈ Λ, ρ := by
      apply sum_le_sum
      intro ψ hψ
      have hb : ‖ψ x - 1‖ ≤ ρ := (mem_filter.mp hx).2 ψ hψ
      rcases hε ψ with hm | hz | ho
      · rw [hm, neg_one_zsmul, e142L20]
        exact hb
      · simpa only [hz, zero_zsmul, AddChar.zero_apply, sub_self, norm_zero] using hρ
      · simpa only [ho, one_zsmul] using hb
    _ = _ := by simp
lemma e142L224 (Λ S : Finset (AddChar G ℂ))
    (hS : S ⊆ addSpan Λ) (ρ : ℝ) (hρ : 0 ≤ ρ) (d : G)
    (hd : d ∈ genericComplexBohr Λ (ρ / max 1 (Λ.card : ℝ))) :
    ∀ χ ∈ S, ‖χ d - 1‖ ≤ ρ := by
  have hden : 0 < max (1 : ℝ) (Λ.card : ℝ) := lt_of_lt_of_le (by norm_num) (le_max_left _ _)
  have hrad : 0 ≤ ρ / max 1 (Λ.card : ℝ) := div_nonneg hρ hden.le
  have hs := e142L220 Λ _ hrad hd
  have hfac : (Λ.card : ℝ) * (ρ / max 1 (Λ.card : ℝ)) ≤ ρ := by
    calc
      _ = ((Λ.card : ℝ) / max 1 (Λ.card : ℝ)) * ρ := by ring
      _ ≤ 1 * ρ := mul_le_mul_of_nonneg_right
        ((div_le_one hden).mpr (le_max_right _ _)) hρ
      _ = _ := one_mul _
  intro χ hχ
  exact ((mem_filter.mp hs).2 χ (hS hχ)).trans hfac
theorem e142L241 (A B : Finset G) (hA : A.Nonempty)
    (hδ : 0 < density A) (hB : B.Nonempty) (q : ℕ) (ε ρ : ℝ) (hρ : 0 ≤ ρ)
    (hclose : ∀ x, ‖translateFourierSmooth B (genericLopezRossDifference A) q x -
      genericLopezRossDifference A x‖ ≤ ε)
    (hbudget : 2 * ε + (ρ + 2 * (1 / 2 : ℝ) ^ q) / density A < 1) :
    ∃ Λ : Finset (AddChar G ℂ),
      Λ.card ≤ ⌈128 * Real.log ((Fintype.card G : ℝ) / (B.card : ℝ))⌉₊ ∧
      genericComplexBohr Λ (ρ / max 1 (Λ.card : ℝ)) ⊆ (A - A) - (A - A) := by
  obtain ⟨Λ, _hΛ, hc, hs⟩ := e142L285 B hB
  refine ⟨Λ, hc, ?_⟩
  intro d hd
  exact e142L242 A B hA hδ hB q ε ρ hρ hclose hbudget d
    (e142L224 Λ (largeMeanSpectrum B) hs ρ hρ d hd)
end
section
lemma e142L123 (δ : ℝ) (hδ : 0 < δ) (r : ℕ)
    (hr : 1 ≤ δ * (4 : ℝ) ^ r) : 1 / δ ≤ (4 : ℝ) ^ r := by
  apply (div_le_iff₀ hδ).mpr
  simpa only [mul_comm] using hr
lemma e142L127 (δ : ℝ) (hδ : 0 < δ) (r : ℕ)
    (hr : 1 ≤ δ * (4 : ℝ) ^ r) : (1 / 4 : ℝ) ^ (r + 2) / δ ≤ 1 / 16 := by
  have hp : (1 / 4 : ℝ) ^ r * (4 : ℝ) ^ r = 1 := by
    rw [← mul_pow]
    norm_num
  have he : (1 / 4 : ℝ) ^ r ≤ δ := by
    have h := mul_le_mul_of_nonneg_left hr (pow_nonneg (by norm_num : (0 : ℝ) ≤ 1 / 4) r)
    calc
      _ ≤ (1 / 4 : ℝ) ^ r * (δ * (4 : ℝ) ^ r) := by simpa only [mul_one] using h
      _ = δ := by calc
        _ = δ * ((1 / 4 : ℝ) ^ r * (4 : ℝ) ^ r) := by ring
        _ = δ := by rw [hp, mul_one]
  have hd : (1 / 4 : ℝ) ^ r / δ ≤ 1 := (div_le_one hδ).mpr he
  calc
    _ = (1 / 16 : ℝ) * ((1 / 4 : ℝ) ^ r / δ) := by rw [pow_add]; norm_num; ring
    _ ≤ (1 / 16 : ℝ) * 1 := mul_le_mul_of_nonneg_left hd (by norm_num)
    _ = _ := mul_one _
lemma e142L126 (δ : ℝ) (hδ : 0 < δ) (r k : ℕ)
    (hr : 1 ≤ r) (hk : 0 < k) (hd : 1 ≤ δ * (4 : ℝ) ^ r) :
    (1 / δ) * ((2 : ℝ) ^ (2 * r + 2) *
      ((r : ℝ) ^ 2 / (4096 * (r : ℝ) ^ 2 * (k : ℝ) ^ 2)) ^ r) ≤
        (1 / (8 * (k : ℝ))) ^ (2 * r) := by
  have hr0 : (r : ℝ) ≠ 0 := by exact_mod_cast Nat.ne_zero_of_lt hr
  have hk0 : (k : ℝ) ≠ 0 := by exact_mod_cast Nat.ne_of_gt hk
  have h4 : (4 : ℝ) ≤ (4 : ℝ) ^ r := by
    simpa only [pow_one] using pow_le_pow_right₀ (by norm_num : (1 : ℝ) ≤ 4) hr
  have hpow : (2 : ℝ) ^ (2 * r + 2) = 4 * (4 : ℝ) ^ r := by
    rw [pow_add, pow_mul]
    norm_num
    ring
  have he : (4 : ℝ) ^ r * ((2 : ℝ) ^ (2 * r + 2) *
      ((r : ℝ) ^ 2 / (4096 * (r : ℝ) ^ 2 * (k : ℝ) ^ 2)) ^ r) =
      4 * (1 / (256 * (k : ℝ) ^ 2)) ^ r := by
    rw [hpow]
    calc
      _ = 4 * ((4 : ℝ) * 4 *
          ((r : ℝ) ^ 2 / (4096 * (r : ℝ) ^ 2 * (k : ℝ) ^ 2))) ^ r := by
        rw [mul_pow, mul_pow]
        ring
      _ = _ := by
        congr 2
        field_simp
        ring
  calc
    _ ≤ (4 : ℝ) ^ r * ((2 : ℝ) ^ (2 * r + 2) *
        ((r : ℝ) ^ 2 / (4096 * (r : ℝ) ^ 2 * (k : ℝ) ^ 2)) ^ r) :=
      mul_le_mul_of_nonneg_right (e142L123 δ hδ r hd) (by positivity)
    _ = 4 * (1 / (256 * (k : ℝ) ^ 2)) ^ r := he
    _ ≤ (4 : ℝ) ^ r * (1 / (256 * (k : ℝ) ^ 2)) ^ r :=
      mul_le_mul_of_nonneg_right h4 (by positivity)
    _ = (1 / (64 * (k : ℝ) ^ 2)) ^ r := by
      rw [← mul_pow]
      congr 1
      field_simp
      ring
    _ = _ := by
      rw [pow_mul]
      congr 1
      field_simp
      ring
end
section
lemma e142L122 (δ : ℝ) (hδ : 0 < δ) (r : ℕ)
    (hr : 1 ≤ δ * (4 : ℝ) ^ r) :
    2 * ((r + 2 : ℕ) : ℝ) * (1 / (8 * ((r + 2 : ℕ) : ℝ))) +
      (δ / 8 + 2 * (1 / 4 : ℝ) ^ (r + 2)) / δ < 1 := by
  have hk : ((r + 2 : ℕ) : ℝ) ≠ 0 := by positivity
  have he : 2 * ((r + 2 : ℕ) : ℝ) * (1 / (8 * ((r + 2 : ℕ) : ℝ))) = 1 / 4 := by
    field_simp <;> ring
  have hs : (δ / 8 + 2 * (1 / 4 : ℝ) ^ (r + 2)) / δ =
      1 / 8 + 2 * ((1 / 4 : ℝ) ^ (r + 2) / δ) := by
    field_simp <;> ring
  rw [he, hs]
  have htail := e142L127 δ hδ r hr
  linarith only [htail]
lemma e142L288 (δ τ : ℝ) (hδ : 0 < δ) (hτ : 0 < τ)
    (m : ℕ) (hm : δ ^ m ≤ 2 * τ) :
    Real.log (1 / τ) ≤ Real.log 2 + (m : ℝ) * Real.log (1 / δ) := by
  have hp : 0 < δ ^ m := pow_pos hδ m
  have hdiv : 1 / τ ≤ 2 / δ ^ m :=
    (div_le_div_iff₀ hτ hp).mpr (by simpa only [one_mul] using hm)
  have hl := Real.log_le_log (one_div_pos.mpr hτ) hdiv
  have he : Real.log (2 / δ ^ m) = Real.log 2 + (m : ℝ) * Real.log (1 / δ) := by
    rw [Real.log_div (by norm_num) (ne_of_gt hp), Real.log_pow, one_div, Real.log_inv]
    ring
  rwa [he] at hl
end
section
open Finset
open scoped Pointwise
open Classical
variable {G : Type*} [AddCommGroup G] [Fintype G]
lemma e142L233 (T : Finset G) (hT : T.Nonempty) :
    density T ≤ density (T-T) := by
  classical
  obtain ⟨t₀, ht₀⟩ := hT
  have hsub : T.map (Equiv.subRight t₀).toEmbedding ⊆ T-T := by
    intro x hx
    rcases mem_map.mp hx with ⟨t, ht, rfl⟩
    exact sub_mem_sub ht ht₀
  have hcard : T.card ≤ (T-T).card := by
    simpa only [card_map] using card_le_card hsub
  rw [e142L230, e142L230]
  exact div_le_div_of_nonneg_right (Nat.cast_le.mpr hcard) (Nat.cast_nonneg _)
theorem e142L229 (A : Finset G) (hA : A.Nonempty)
    (r : ℕ) (hr : 1 ≤ r) (hdyadic : 1 ≤ density A*(4 : ℝ)^r) :
    let q : ℕ := 2*(r+2)
    let m : ℕ := 4096*r^2*q^2
    ∃ Λ : Finset (AddChar G ℂ),
      Λ.card ≤ ⌈128*(Real.log 2+(m : ℝ)*Real.log (1/density A))⌉₊ ∧
      genericComplexBohr Λ (density A/(8*max 1 (Λ.card : ℝ))) ⊆ (A-A)-(A-A) := by
  classical
  let q : ℕ := 2*(r+2)
  let m : ℕ := 4096*r^2*q^2
  let ε : ℝ := 1/(8*(q : ℝ))
  have hq : 0 < q := by dsimp [q]; omega
  have hm : 0 < m := by dsimp [m]; positivity
  have hδ : 0 < density A := e142L232 A hA
  have hε : 0 ≤ ε := by dsimp [ε]; positivity
  have hsample : (1/density A)*((2 : ℝ)^(2*r+2)*
      ((r : ℝ)^2/(m : ℝ))^r) ≤ ε^(2*r) := by
    have h := e142L126 (density A) hδ r q hr hq hdyadic
    simpa [m, ε, Nat.cast_mul, Nat.cast_pow] using h
  obtain ⟨T, hT, hmass, hperiod⟩ := e142L227 A hA m r hm
    (lt_of_lt_of_le Nat.zero_lt_one hr) ε hε hsample
  let B : Finset G := T-T
  have hB : B.Nonempty := by
    obtain ⟨t, ht⟩ := hT
    exact ⟨t-t, sub_mem_sub ht ht⟩
  have hneg : ∀ b ∈ B, -b ∈ B := by
    intro b hb
    rcases mem_sub.mp hb with ⟨t, ht, u, hu, rfl⟩
    simpa only [neg_sub] using sub_mem_sub hu ht
  have hclose : ∀ x, ‖translateFourierSmooth B (genericLopezRossDifference A) q x-
      genericLopezRossDifference A x‖ ≤ 1/8 := by
    intro x
    have h := e142L437 B hB hneg
      (genericLopezRossDifference A) ε hperiod q x
    have he : (q : ℝ)*ε = 1/8 := by
      have hqR : (q : ℝ) ≠ 0 := by exact_mod_cast Nat.ne_of_gt hq
      dsimp [ε]
      field_simp [hqR] <;> ring
    simpa only [he] using h
  have hbudget : 2*(1/8 : ℝ)+
      (density A/8+2*(1/2 : ℝ)^q)/density A < 1 := by
    have h := e142L122 (density A) hδ r hdyadic
    have he : 2*((r+2 : ℕ) : ℝ)*(1/(8*((r+2 : ℕ) : ℝ))) = 2*(1/8 : ℝ) := by
      have hk : (((r+2 : ℕ) : ℝ)) ≠ 0 := by positivity
      field_simp [hk] <;> ring
    have hp : (1/2 : ℝ)^q = (1/4 : ℝ)^(r+2) := by
      dsimp [q]
      rw [pow_mul]
      norm_num
    rw [he] at h
    simpa only [hp] using h
  obtain ⟨Λ, hΛ, hBohr⟩ := e142L241 A B hA hδ hB q
    (1/8) (density A/8) (by positivity) hclose hbudget
  have hBδ : 0 < density B := e142L232 B hB
  have hmassB : density A^m ≤ 2*density B :=
    hmass.trans (mul_le_mul_of_nonneg_left (e142L233 T hT) (by norm_num))
  have hlog := e142L288 (density A) (density B) hδ hBδ m hmassB
  have hratio : (Fintype.card G : ℝ)/(B.card : ℝ) = 1/density B := by
    simp only [e142L230, one_div, inv_div]
  rw [hratio] at hΛ
  refine ⟨Λ, hΛ.trans (Nat.ceil_mono (mul_le_mul_of_nonneg_left hlog (by norm_num))), ?_⟩
  simpa only [div_div] using hBohr
end
section
open Classical Module Finset
variable {r n : ℕ} [NeZero n] {E : Type*} [AddCommGroup E] [Module ℝ E]
def cyclicLiftFirstVector (e : Basis (Fin (r+1)) ℝ E)
    (t : Fin r → ℝ) : E :=
  ((1 : ℝ)/n) • e 0 + ∑ i, t i • e i.succ
def cyclicLiftFamily (e : Basis (Fin (r+1)) ℝ E)
    (t : Fin r → ℝ) : Fin (r+1) → E :=
  Function.update (e : Fin (r+1) → E) 0 (cyclicLiftFirstVector (n := n) e t)
lemma e142L79 (e : Basis (Fin (r+1)) ℝ E) (t : Fin r → ℝ) :
    cyclicLiftFamily (n := n) e t 0 = cyclicLiftFirstVector (n := n) e t := by
  exact Function.update_self ..
lemma e142L78 (e : Basis (Fin (r+1)) ℝ E) (t : Fin r → ℝ) (i : Fin r) :
    cyclicLiftFamily (n := n) e t i.succ = e i.succ := by
  exact Function.update_of_ne i.succ_ne_zero ..
lemma e142L76 (e : Basis (Fin (r+1)) ℝ E) (t : Fin r → ℝ) :
    e.det (cyclicLiftFamily (n := n) e t) = (1 : ℝ)/n := by
  have hz (i : Fin r) : e.det (Function.update (e : Fin (r+1) → E) 0 (e i.succ)) = 0 :=
    AlternatingMap.map_update_self (f := e.det) (v := (e : Fin (r+1) → E)) i.succ_ne_zero.symm
  unfold cyclicLiftFamily cyclicLiftFirstVector
  rw [AlternatingMap.map_update_add, AlternatingMap.map_update_smul,
    AlternatingMap.map_update_sum]
  simp only [Function.update_eq_self, Basis.det_self, smul_eq_mul, mul_one,
    AlternatingMap.map_update_smul, hz, mul_zero, sum_const_zero, add_zero]
lemma e142L77 (e : Basis (Fin (r+1)) ℝ E) (t : Fin r → ℝ) :
    LinearIndependent ℝ (cyclicLiftFamily (n := n) e t) ∧
      Submodule.span ℝ (Set.range (cyclicLiftFamily (n := n) e t)) = ⊤ := by
  apply e.is_basis_iff_det.mpr
  rw [e142L76]
  apply isUnit_iff_ne_zero.mpr
  apply one_div_ne_zero
  exact_mod_cast NeZero.ne n
def cyclicLiftBasis (e : Basis (Fin (r+1)) ℝ E)
    (t : Fin r → ℝ) : Basis (Fin (r+1)) ℝ E :=
  Basis.mk (e142L77 (n := n) e t).1
    (e142L77 (n := n) e t).2.ge
lemma e142L70 (e : Basis (Fin (r+1)) ℝ E) (t : Fin r → ℝ) :
    (cyclicLiftBasis (n := n) e t : Fin (r+1) → E) = cyclicLiftFamily (n := n) e t := by
  simp only [cyclicLiftBasis, Basis.coe_mk]
lemma e142L69 (e : Basis (Fin (r+1)) ℝ E) (t : Fin r → ℝ)
    (i : Fin (r+1)) :
    cyclicLiftBasis (n := n) e t i = cyclicLiftFamily (n := n) e t i :=
  congrFun (e142L70 e t) i
lemma e142L72 (e : Basis (Fin (r+1)) ℝ E) (t : Fin r → ℝ) :
    e.det (cyclicLiftBasis (n := n) e t) = (1 : ℝ)/n := by
  rw [e142L70, e142L76]
theorem e142L71 (e : Basis (Fin (r+1)) ℝ E)
    (t : Fin r → ℝ) (z : Fin r → ℤ) (ht : ∀ i, (n : ℝ)*t i = z i) :
    ∀ i, e i ∈ Submodule.span ℤ (Set.range (cyclicLiftBasis (n := n) e t)) := by
  let B := cyclicLiftBasis (n := n) e t
  let L := Submodule.span ℤ (Set.range B)
  have hgen (i : Fin (r+1)) : B i ∈ L := Submodule.subset_span ⟨i, rfl⟩
  have hsucc (i : Fin r) : B i.succ = e i.succ := by
    simpa only [B, e142L69] using e142L78 (n := n) e t i
  have hzero : B 0 = ((1 : ℝ)/n) • e 0 + ∑ i, t i • e i.succ := by
    simp only [B, e142L69, e142L79, cyclicLiftFirstVector]
  have hn : (n : ℝ) ≠ 0 := by exact_mod_cast NeZero.ne n
  have hperiod : (n : ℝ) • B 0 - ∑ i, (z i : ℝ) • B i.succ = e 0 := by
    rw [hzero]
    simp_rw [smul_add, smul_sum, smul_smul, hsucc, ht]
    rw [mul_one_div_cancel hn, one_smul, add_sub_cancel_right]
  have he0 : e 0 ∈ L := by
    rw [← hperiod]
    apply L.sub_mem
    · rw [Nat.cast_smul_eq_nsmul ℝ]
      exact L.toAddSubgroup.nsmul_mem (hgen 0) n
    · apply L.sum_mem
      intro i _
      rw [Int.cast_smul_eq_zsmul ℝ]
      exact L.smul_mem (z i) (hgen i.succ)
  intro i
  refine Fin.cases he0 (fun j => ?_) i
  rw [← hsucc j]
  exact hgen j.succ
end
section
open Classical Module Finset
variable {r n : ℕ} [NeZero n] {E : Type*} [AddCommGroup E] [Module ℝ E]
lemma e142L81 (e : Basis (Fin (r+1)) ℝ E) (t : Fin r → ℝ) :
    e.repr (cyclicLiftFirstVector (n := n) e t) 0 = (1 : ℝ)/n := by
  simp [cyclicLiftFirstVector, map_add, map_smul, Finsupp.sum_apply,
    Finsupp.single_apply, Fin.succ_inj]
lemma e142L80 (e : Basis (Fin (r+1)) ℝ E) (t : Fin r → ℝ)
    (i : Fin r) :
    e.repr (cyclicLiftFirstVector (n := n) e t) i.succ = t i := by
  simp [cyclicLiftFirstVector, map_add, map_smul, Finsupp.sum_apply,
    Finsupp.single_apply, Fin.succ_inj]
theorem e142L73 (e : Basis (Fin (r+1)) ℝ E) (t : Fin r → ℝ)
    (x : E) (hx : x ∈ Submodule.span ℤ (Set.range (cyclicLiftBasis (n := n) e t))) :
    ∃ (k : ℤ) (z : Fin r → ℤ), e.repr x 0 = (k : ℝ)/n ∧
      ∀ i, e.repr x i.succ = (k : ℝ)*t i + z i := by
  obtain ⟨c, hc⟩ := (Submodule.mem_span_range_iff_exists_fun ℤ).mp hx
  have hcast : (∑ j, c j • cyclicLiftBasis (n := n) e t j) =
      ∑ j, (c j : ℝ) • cyclicLiftBasis (n := n) e t j := by
    apply sum_congr rfl
    intro j _
    exact (Int.cast_smul_eq_zsmul ℝ _ _).symm
  rw [hcast] at hc
  refine ⟨c 0, (fun i => c i.succ), ?_, ?_⟩
  · rw [← hc, map_sum, Fin.sum_univ_succ]
    simp [e142L69, e142L79, e142L78,
      map_smul, Finsupp.smul_apply, Finsupp.sum_apply, Finsupp.add_apply,
      e142L81,
      Basis.repr_self_apply, Fin.succ_ne_zero, if_false, smul_eq_mul, mul_zero,
      sum_const_zero, add_zero] <;> ring
  · intro i
    rw [← hc, map_sum, Fin.sum_univ_succ]
    simp [e142L69, e142L79, e142L78,
      map_smul, Finsupp.smul_apply, Finsupp.sum_apply, e142L80,
      Finsupp.single_apply, Fin.succ_inj]
lemma e142L74 (e : Basis (Fin (r+1)) ℝ E) (t : Fin r → ℝ)
    (x : E) (hx : x ∈ Submodule.span ℤ (Set.range (cyclicLiftBasis (n := n) e t))) :
    ∃ k : ℤ, (n : ℝ)*e.repr x 0 = k := by
  obtain ⟨k, _, hk, _⟩ := e142L73 e t x hx
  refine ⟨k, ?_⟩
  rw [hk]
  have hn : (n : ℝ) ≠ 0 := by exact_mod_cast NeZero.ne n
  field_simp [hn]
end
section
open Classical Module Finset
variable {r n : ℕ} [NeZero n] {E : Type*} [AddCommGroup E] [Module ℝ E]
def cyclicLiftProjection (e : Basis (Fin (r+1)) ℝ E) (t : Fin r → ℝ) :
    (Submodule.span ℤ (Set.range (cyclicLiftBasis (n := n) e t))) →+ ZMod n where
  toFun x := (⌊(n : ℝ)*e.repr x.val 0⌋ : ℤ)
  map_zero' := by
    change ((⌊(n : ℝ)*e.repr (0 : E) 0⌋ : ℤ) : ZMod n) = 0
    simp
  map_add' x y := by
    obtain ⟨kx, hx⟩ := e142L74 e t x.val x.property
    obtain ⟨ky, hy⟩ := e142L74 e t y.val y.property
    change ((⌊(n : ℝ)*e.repr (x.val+y.val) 0⌋ : ℤ) : ZMod n) =
      (⌊(n : ℝ)*e.repr x.val 0⌋ : ℤ) + (⌊(n : ℝ)*e.repr y.val 0⌋ : ℤ)
    rw [map_add, Finsupp.add_apply, mul_add, hx, hy, ← Int.cast_add]
    simp
lemma e142L85 (e : Basis (Fin (r+1)) ℝ E) (t : Fin r → ℝ)
    (x : Submodule.span ℤ (Set.range (cyclicLiftBasis (n := n) e t)))
    (k : ℤ) (hk : (n : ℝ)*e.repr x.val 0 = k) :
    cyclicLiftProjection e t x = (k : ZMod n) := by
  change ((⌊(n : ℝ)*e.repr x.val 0⌋ : ℤ) : ZMod n) = _
  rw [hk]
  simp
theorem e142L87
    (e : Basis (Fin (r+1)) ℝ E) (t : Fin r → ℝ) (z : Fin r → ℤ)
    (ht : ∀ i, (n : ℝ)*t i = z i)
    (x : Submodule.span ℤ (Set.range (cyclicLiftBasis (n := n) e t)))
    (hx : cyclicLiftProjection e t x = 0) :
    ∀ i, ∃ m : ℤ, e.repr x.val i = m := by
  obtain ⟨k, w, hk, hw⟩ := e142L73 e t x.val x.property
  have hn : (n : ℝ) ≠ 0 := by exact_mod_cast NeZero.ne n
  have hkN : (n : ℝ)*e.repr x.val 0 = k := by rw [hk]; field_simp [hn]
  have hkzero : (k : ZMod n) = 0 := by
    rw [← e142L85 e t x k hkN]
    exact hx
  obtain ⟨m, hm⟩ := (ZMod.intCast_zmod_eq_zero_iff_dvd k n).mp hkzero
  have hzero : e.repr x.val 0 = (m : ℝ) := by
    rw [hk, hm]
    push_cast
    field_simp [hn]
  have hsucc (i : Fin r) : e.repr x.val i.succ = ((m*z i+w i : ℤ) : ℝ) := by
    calc
      _ = (n : ℝ)*(m : ℝ)*t i+(w i : ℝ) := by rw [hw i, hm]; push_cast; ring
      _ = (m : ℝ)*((n : ℝ)*t i)+(w i : ℝ) := by ring
      _ = _ := by rw [ht i]; push_cast; ring
  intro i
  exact Fin.cases ⟨m, hzero⟩ (fun j => ⟨m*z j+w j, hsucc j⟩) i
lemma e142L323 {d : ℕ} {V : Type*}
    [NormedAddCommGroup V] [InnerProductSpace ℝ V]
    (a : OrthonormalBasis (Fin d) ℝ V) (x : V) (i : Fin d) :
    |a.toBasis.repr x i| ≤ ‖x‖ := by
  rw [a.coe_toBasis_repr_apply, a.repr_apply_apply]
  simpa only [Real.norm_eq_abs, a.norm_eq_one, one_mul] using
    norm_inner_le_norm (𝕜 := ℝ) (a i) x
theorem e142L88 {V : Type*}
    [NormedAddCommGroup V] [InnerProductSpace ℝ V]
    (a : OrthonormalBasis (Fin (r+1)) ℝ V) (t : Fin r → ℝ) (z : Fin r → ℤ)
    (ht : ∀ i, (n : ℝ)*t i = z i)
    (x : Submodule.span ℤ (Set.range (cyclicLiftBasis (n := n) a.toBasis t)))
    (hx : cyclicLiftProjection a.toBasis t x = 0) (hnorm : ‖x.val‖ < 1) :
    x.val = 0 := by
  apply a.toBasis.repr.injective
  ext i
  obtain ⟨m, hm⟩ := e142L87 a.toBasis t z ht x hx i
  have hlt : |(m : ℝ)| < 1 := by
    rw [← hm]
    exact (e142L323 a x.val i).trans_lt hnorm
  have hmlo : (-1 : ℤ) < m := by exact_mod_cast (abs_lt.mp hlt).1
  have hmhi : m < (1 : ℤ) := by exact_mod_cast (abs_lt.mp hlt).2
  have hmzero : m = 0 := by omega
  simp only [hm, hmzero, Int.cast_zero, map_zero, Finsupp.zero_apply]
end
section
open Classical Finset
def normScaledIntegerRadii {r : ℕ} (ρ : Fin r → ℝ) (ε : ℝ) : Fin r → ℕ :=
  fun i => ⌊ε / ((r : ℝ)*ρ i)⌋₊
lemma e142L320 {r : ℕ} (hr : 0 < r)
    (ρ : Fin r → ℝ) (hρ : ∀ i, 0 < ρ i) (ε : ℝ) (hε : 0 ≤ ε) (i : Fin r) :
    (normScaledIntegerRadii ρ ε i : ℝ) * ρ i ≤ ε/r := by
  have hrR : (0 : ℝ) < r := by exact_mod_cast hr
  have hden : 0 < (r : ℝ)*ρ i := mul_pos hrR (hρ i)
  have hf : (normScaledIntegerRadii ρ ε i : ℝ) ≤ ε/((r : ℝ)*ρ i) :=
    Nat.floor_le (div_nonneg hε hden.le)
  apply (le_div_iff₀ hrR).mpr
  have h := (le_div_iff₀ hden).mp hf
  nlinarith only [h]
theorem e142L318 {r : ℕ} (hr : 0 < r)
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (b : Fin r → E) (hb : ∀ i, b i ≠ 0) (ε : ℝ) (hε : 0 ≤ ε)
    (z : Fin r → ℤ)
    (hz : z ∈ symmetricIntegerBox (normScaledIntegerRadii (fun i => ‖b i‖) ε)) :
    ‖∑ i, (z i : ℝ) • b i‖ ≤ ε := by
  have hrR : (0 : ℝ) < r := by exact_mod_cast hr
  have hmem := mem_Icc.mp hz
  calc
    _ ≤ ∑ i, ‖(z i : ℝ) • b i‖ := norm_sum_le _ _
    _ ≤ ∑ i : Fin r, ε/r := by
      apply sum_le_sum
      intro i _
      rw [norm_smul, Real.norm_eq_abs]
      have hi : |z i| ≤ (normScaledIntegerRadii (fun j => ‖b j‖) ε i : ℤ) :=
        abs_le.mpr ⟨hmem.1 i, hmem.2 i⟩
      have hiR : |(z i : ℝ)| ≤ (normScaledIntegerRadii (fun j => ‖b j‖) ε i : ℝ) := by
        exact_mod_cast hi
      exact (mul_le_mul_of_nonneg_right hiR (norm_nonneg _)).trans
        (e142L320 hr (fun j => ‖b j‖)
          (fun j => norm_pos_iff.mpr (hb j)) ε hε i)
    _ = ε := by
      simp only [sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul]
      field_simp [hrR.ne']
theorem e142L319 {r : ℕ} (hr : 0 < r)
    (ρ : Fin r → ℝ) (hρ : ∀ i, 0 < ρ i) (ε : ℝ) (hε : 0 ≤ ε) :
    (ε/(r : ℝ))^r ≤
      ((symmetricIntegerBox (normScaledIntegerRadii ρ ε)).card : ℝ) * ∏ i, ρ i := by
  have hrR : (0 : ℝ) < r := by exact_mod_cast hr
  have hfac (i : Fin r) : ε/(r : ℝ) ≤
      ((normScaledIntegerRadii ρ ε i : ℝ)+1)*ρ i := by
    have hden : 0 < (r : ℝ)*ρ i := mul_pos hrR (hρ i)
    have hf : ε/((r : ℝ)*ρ i) < (normScaledIntegerRadii ρ ε i : ℝ)+1 :=
      Nat.lt_floor_add_one _
    have ht := (div_lt_iff₀ hden).mp hf
    apply (div_le_iff₀ hrR).mpr
    nlinarith only [ht]
  have hp : (∏ i : Fin r, ε/(r : ℝ)) ≤
      ∏ i : Fin r, ((normScaledIntegerRadii ρ ε i : ℝ)+1)*ρ i :=
    prod_le_prod (fun _ _ => div_nonneg hε hrR.le) (fun i _ => hfac i)
  simp only [prod_const, card_univ, Fintype.card_fin, prod_mul_distrib] at hp
  exact hp.trans (mul_le_mul_of_nonneg_right
    (e142L434 (normScaledIntegerRadii ρ ε))
    (prod_nonneg (fun i _ => (hρ i).le)))
theorem e142L317 {r : ℕ} (hr : 0 < r)
    (ρ : Fin r → ℝ) (hρ : ∀ i, 0 < ρ i) (ε : ℝ) (hε : 0 ≤ ε)
    (N C : ℝ) (hN : 0 < N) (hC : 0 < C)
    (hprod : (∏ i, ρ i) ≤ C/N) :
    (ε/(r : ℝ))^r * N/C ≤
      ((symmetricIntegerBox (normScaledIntegerRadii ρ ε)).card : ℝ) := by
  have hbound : (ε/(r : ℝ))^r ≤
      (((symmetricIntegerBox (normScaledIntegerRadii ρ ε)).card : ℝ)*C)/N := by
    calc
      _ ≤ ((symmetricIntegerBox (normScaledIntegerRadii ρ ε)).card : ℝ) * ∏ i, ρ i :=
        e142L319 hr ρ hρ ε hε
      _ ≤ ((symmetricIntegerBox (normScaledIntegerRadii ρ ε)).card : ℝ) * (C/N) :=
        mul_le_mul_of_nonneg_left hprod (Nat.cast_nonneg _)
      _ = _ := by ring
  exact (div_le_iff₀ hC).mpr ((le_div_iff₀ hN).mp hbound)
end
section
open Classical Module MeasureTheory Finset
open scoped Pointwise
variable {r : ℕ} {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]
lemma e142L324 (e : OrthonormalBasis (Fin r) ℝ E)
    (ρ : Fin r → ℝ) (hρ : ∀ i, 0 ≤ ρ i) (D : ℝ) (hD : 0 < D) :
    volume (parallelepiped (fun i => (ρ i / D) • e i)) =
      ENNReal.ofReal ((∏ i, ρ i) / D^r) := by
  have he : e.toBasis.det (e : Fin r → E) = 1 := e.toBasis.det_self
  rw [← e.addHaar_eq_volume, Measure.addHaar_parallelepiped,
    AlternatingMap.map_smul_univ, he]
  rw [smul_eq_mul, mul_one,
    abs_of_nonneg (prod_nonneg (fun i _ => div_nonneg (hρ i) hD.le))]
  simp only [prod_div_distrib, prod_const, card_univ, Fintype.card_fin]
lemma e142L450 (v : Fin r → E) :
    (0 : E) ∈ parallelepiped v := by
  apply (mem_parallelepiped_iff v 0).mpr
  refine ⟨0, ⟨le_rfl, ?_⟩, ?_⟩
  · intro i
    exact zero_le_one
  · simp
theorem e142L412 (hr : 0 < r)
    (e : Fin r → E) (ρ : Fin r → ℝ)
    (x : E) (hx : x ∈ parallelepiped (fun i => (ρ i/(2*r)) • e i) -
      parallelepiped (fun i => (ρ i/(2*r)) • e i)) :
    ∃ t : Fin r → ℝ, (∑ i, |t i|) ≤ 1/2 ∧
      x = ∑ i, (ρ i*t i) • e i := by
  rcases Set.mem_sub.mp hx with ⟨p, hp, q, hq, rfl⟩
  obtain ⟨u, hu, hpu⟩ := (mem_parallelepiped_iff _ p).mp hp
  obtain ⟨v, hv, hqv⟩ := (mem_parallelepiped_iff _ q).mp hq
  have hrR : (0 : ℝ) < r := by exact_mod_cast hr
  have hD : (0 : ℝ) < 2*r := mul_pos (by norm_num) hrR
  refine ⟨(fun i => (u i-v i)/(2*r)), ?_, ?_⟩
  · calc
      (∑ i, |(u i-v i)/(2*(r : ℝ))|) ≤ ∑ i : Fin r, (1 : ℝ)/(2*r) := by
        apply sum_le_sum
        intro i _
        rw [abs_div, abs_of_pos hD]
        apply div_le_div_of_nonneg_right _ hD.le
        apply abs_le.mpr
        have hu0 := hu.1 i
        have hu1 := hu.2 i
        have hv0 := hv.1 i
        have hv1 := hv.2 i
        change 0 ≤ u i at hu0
        change u i ≤ 1 at hu1
        change 0 ≤ v i at hv0
        change v i ≤ 1 at hv1
        constructor <;> linarith
      _ = 1/2 := by
        simp only [sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul]
        field_simp [hrR.ne']
  · rw [hpu, hqv, ← sum_sub_distrib]
    apply sum_congr rfl
    intro i _
    rw [← sub_smul, smul_smul]
    congr 1
    ring
end
section
open Module MeasureTheory
lemma e142L322 {r : ℕ} {E : Type*}
    [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
    [MeasurableSpace E] [BorelSpace E]
    (a e : OrthonormalBasis (Fin r) ℝ E) (v : Fin r → E) :
    |a.toBasis.det v| = |e.toBasis.det v| := by
  apply (ENNReal.ofReal_eq_ofReal_iff (abs_nonneg _) (abs_nonneg _)).mp
  rw [← Measure.addHaar_parallelepiped, ← Measure.addHaar_parallelepiped,
    a.addHaar_eq_volume, e.addHaar_eq_volume]
end
section
open Classical Module
variable {r : ℕ} {E : Type*} [AddCommGroup E] [Module ℝ E]
lemma e142L11 (b : Basis (Fin r) ℝ E) (x : E) (i : Fin r)
    (htail : ∀ j, i < j → b.repr x j = 0) :
    x ∈ Submodule.span ℝ (b '' Set.Iic i) := by
  apply b.mem_span_image.mpr
  intro j hj
  change j ≤ i
  by_contra hji
  exact (Finsupp.mem_support_iff.mp hj) (htail j (lt_of_not_ge hji))
lemma e142L12 (b : Basis (Fin r) ℝ E) (x : E) (i : Fin r)
    (hx : x ∈ Submodule.span ℝ (b '' Set.Iio i)) : b.repr x i = 0 := by
  by_contra hxi
  have hi := b.repr_support_subset_of_mem_span (Set.Iio i) hx
    (Finsupp.mem_support_iff.mpr hxi)
  exact (lt_irrefl i) hi
theorem e142L10 (b e : Basis (Fin r) ℝ E) (i : Fin r)
    (hclosed : Submodule.span ℝ (b '' Set.Iic i) = Submodule.span ℝ (e '' Set.Iic i))
    (hopen : Submodule.span ℝ (b '' Set.Iio i) = Submodule.span ℝ (e '' Set.Iio i))
    (x : E) (htail : ∀ j, i < j → e.repr x j = 0) (hxi : e.repr x i ≠ 0) :
    b.repr x i ≠ 0 := by
  have heclosed := e142L11 e x i htail
  have hbclosed : x ∈ Submodule.span ℝ (b '' Set.Iic i) := by
    rw [hclosed]
    exact heclosed
  intro hzero
  have hbopen : x ∈ Submodule.span ℝ (b '' Set.Iio i) := by
    apply b.mem_span_image.mpr
    intro j hj
    have hji : j ≤ i := b.repr_support_subset_of_mem_span (Set.Iic i) hbclosed hj
    have hne : j ≠ i := by
      intro h
      subst j
      exact (Finsupp.mem_support_iff.mp hj) hzero
    exact lt_of_le_of_ne hji hne
  have heopen : x ∈ Submodule.span ℝ (e '' Set.Iio i) := by
    rw [← hopen]
    exact hbopen
  exact hxi (e142L12 e x i heopen)
end
section
open Classical Module Finset
variable {I E : Type*} [Fintype I] [NormedAddCommGroup E] [NormedSpace ℝ E]
theorem e142L170 (S : Finset E) (v₀ : I → E)
    (hv₀ : ∀ i, v₀ i ∈ S) (hlin₀ : LinearIndependent ℝ v₀) :
    ∃ v : I → E, (∀ i, v i ∈ S) ∧ LinearIndependent ℝ v ∧
      ∀ u : I → E, (∀ i, u i ∈ S) → LinearIndependent ℝ u →
        (∏ i, ‖v i‖) ≤ ∏ i, ‖u i‖ := by
  let A := (univ : Finset (I → ↥S)).filter
    (fun v => LinearIndependent ℝ (fun i => (v i).val))
  have hA : A.Nonempty := by
    refine ⟨(fun i => ⟨v₀ i, hv₀ i⟩), ?_⟩
    exact mem_filter.mpr ⟨mem_univ _, hlin₀⟩
  obtain ⟨v, hv, hmin⟩ := exists_min_image A (fun v => ∏ i, ‖(v i).val‖) hA
  refine ⟨(fun i => (v i).val), (fun i => (v i).property), (mem_filter.mp hv).2, ?_⟩
  intro u hu hlin
  exact hmin (fun i => ⟨u i, hu i⟩) (mem_filter.mpr ⟨mem_univ _, hlin⟩)
theorem e142L321 (S : Finset E) (b : Basis I ℝ E)
    (hb : ∀ i, b i ∈ S)
    (hmin : ∀ u : I → E, (∀ i, u i ∈ S) → LinearIndependent ℝ u →
      (∏ i, ‖b i‖) ≤ ∏ i, ‖u i‖)
    (x : E) (hx : x ∈ S) (i : I) (hxi : b.repr x i ≠ 0) : ‖b i‖ ≤ ‖x‖ := by
  have hu : LinearIndependent ℝ (Function.update (b : I → E) i x) := by
    apply b.linearIndependent.update i x
    refine ⟨1, one_mem _, b.repr x, ?_, ?_⟩
    · exact mem_nonZeroDivisors_iff_ne_zero.mpr hxi
    · simpa only [one_smul] using (b.linearCombination_repr x).symm
  have hmem : ∀ j, Function.update (b : I → E) i x j ∈ S := by
    intro j
    by_cases hji : j = i
    · subst j
      simpa only [Function.update_self] using hx
    · simpa only [Function.update_of_ne hji] using hb j
  have hbound := hmin _ hmem hu
  let R : ℝ := ∏ j ∈ univ.erase i, ‖b j‖
  have hR : 0 < R := by
    exact prod_pos (fun j _ => norm_pos_iff.mpr (b.ne_zero j))
  have hold : (∏ j, ‖b j‖) = ‖b i‖ * R := (mul_prod_erase univ _ (mem_univ i)).symm
  have hnew : (∏ j, ‖Function.update (b : I → E) i x j‖) = ‖x‖ * R := by
    rw [← mul_prod_erase univ _ (mem_univ i), Function.update_self]
    congr 1
    apply prod_congr rfl
    intro j hj
    rw [Function.update_of_ne (mem_erase.mp hj).1]
  rw [hold, hnew] at hbound
  exact (mul_le_mul_iff_left₀ hR).mp hbound
end
section
open Classical Module Finset
variable {r : ℕ} {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
theorem e142L171 (S : Finset E) (v₀ : Fin r → E)
    (hv₀ : ∀ i, v₀ i ∈ S) (hlin₀ : LinearIndependent ℝ v₀) :
    ∃ v : Fin r → E, (∀ i, v i ∈ S) ∧ LinearIndependent ℝ v ∧
      Monotone (fun i => ‖v i‖) ∧
      ∀ u : Fin r → E, (∀ i, u i ∈ S) → LinearIndependent ℝ u →
        (∏ i, ‖v i‖) ≤ ∏ i, ‖u i‖ := by
  obtain ⟨v, hv, hlin, hmin⟩ := e142L170 S v₀ hv₀ hlin₀
  let σ := Tuple.sort (fun i => ‖v i‖)
  have hp : (∏ i, ‖v (σ i)‖) = ∏ i, ‖v i‖ := by
    apply Fintype.prod_equiv σ
    intro i
    rfl
  refine ⟨(fun i => v (σ i)), (fun i => hv (σ i)), hlin.comp σ σ.injective,
    Tuple.monotone_sort (fun i => ‖v i‖), ?_⟩
  intro u hu hli
  exact hp.le.trans (hmin u hu hli)
theorem e142L172 [FiniteDimensional ℝ E]
    (S : Finset E) (b₀ : Basis (Fin r) ℝ E) (hb₀ : ∀ i, b₀ i ∈ S) :
    ∃ b : Basis (Fin r) ℝ E, (∀ i, b i ∈ S) ∧ Monotone (fun i => ‖b i‖) ∧
      ∀ u : Fin r → E, (∀ i, u i ∈ S) → LinearIndependent ℝ u →
        (∏ i, ‖b i‖) ≤ ∏ i, ‖u i‖ := by
  obtain ⟨v, hv, hlin, hmono, hmin⟩ :=
    e142L171 S b₀ hb₀ b₀.linearIndependent
  let b := basisOfLinearIndependentOfCardEqFinrank' v hlin
    (Module.finrank_eq_card_basis b₀).symm
  have hcoe : (b : Fin r → E) = v :=
    coe_basisOfLinearIndependentOfCardEqFinrank' v hlin _
  have hb (i : Fin r) : b i = v i := congrFun hcoe i
  refine ⟨b, (fun i => by rw [hb]; exact hv i), ?_, ?_⟩
  · simpa only [hb] using hmono
  · intro u hu hli
    simpa only [hb] using hmin u hu hli
end
section
open Classical Finset
variable {r : ℕ} {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
theorem e142L173 (b : Fin r → E) (ρ : Fin r → ℝ)
    (hb : ∀ i, ‖b i‖ ≤ 1) (hρ : ∀ i, 0 < ρ i) (hmono : Monotone ρ)
    (L : Set E)
    (hsep : ∀ (i : Fin r) (z : Fin r → ℝ), z i ≠ 0 →
      (∀ j, i < j → z j = 0) → (∑ j, z j • b j) ∈ L →
      ρ i ≤ ‖∑ j, z j • b j‖)
    (t : Fin r → ℝ) (ht : (∑ j, |t j|) < 1)
    (hL : (∑ j, (ρ j * t j) • b j) ∈ L) :
    (∑ j, (ρ j * t j) • b j) = 0 := by
  by_contra hx
  let A : Finset (Fin r) := univ.filter (fun j => t j ≠ 0)
  have hA : A.Nonempty := by
    by_contra hempty
    apply hx
    apply sum_eq_zero
    intro j _
    have hj : t j = 0 := by
      by_contra hn
      exact hempty ⟨j, mem_filter.mpr ⟨mem_univ _, hn⟩⟩
    simp only [hj, mul_zero, zero_smul]
  let i := A.max' hA
  have hi : i ∈ A := max'_mem A hA
  have hti : t i ≠ 0 := (mem_filter.mp hi).2
  have hmax : ∀ j, t j ≠ 0 → j ≤ i := by
    intro j hj
    exact le_max' A j (mem_filter.mpr ⟨mem_univ _, hj⟩)
  have htail : ∀ j, i < j → ρ j * t j = 0 := by
    intro j hij
    have hz : t j = 0 := by
      by_contra hj
      exact (not_le_of_gt hij) (hmax j hj)
    rw [hz, mul_zero]
  have hlo := hsep i (fun j => ρ j * t j)
    (mul_ne_zero (hρ i).ne' hti) htail hL
  have hsum : (∑ j, |ρ j * t j|) ≤ ρ i * ∑ j, |t j| := by
    rw [mul_sum]
    apply sum_le_sum
    intro j _
    by_cases hj : t j = 0
    · simp only [hj, mul_zero, abs_zero, le_refl]
    · rw [abs_mul, abs_of_pos (hρ j)]
      exact mul_le_mul_of_nonneg_right (hmono (hmax j hj)) (abs_nonneg _)
  have hnorm : ‖∑ j, (ρ j * t j) • b j‖ ≤ ∑ j, |ρ j * t j| := by
    calc
      _ ≤ ∑ j, ‖(ρ j * t j) • b j‖ := norm_sum_le _ _
      _ ≤ _ := sum_le_sum (fun j _ => by
        rw [norm_smul, Real.norm_eq_abs]
        exact mul_le_of_le_one_right (abs_nonneg _) (hb j))
  have hlt : ‖∑ j, (ρ j * t j) • b j‖ < ρ i :=
    (hnorm.trans hsum).trans_lt (by simpa only [mul_one] using mul_lt_mul_of_pos_left ht (hρ i))
  exact (not_lt_of_ge hlo) hlt
end
section
open Classical Module Finset
variable {r : ℕ} {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E]
theorem e142L325
    (b : Basis (Fin r) ℝ E) (L : Set E)
    (hsep : ∀ x ∈ L, ∀ i, b.repr x i ≠ 0 → ‖b i‖ ≤ ‖x‖) :
    ∃ e : OrthonormalBasis (Fin r) ℝ E,
      ∀ (i : Fin r) (z : Fin r → ℝ), z i ≠ 0 →
        (∀ j, i < j → z j = 0) → (∑ j, z j • e j) ∈ L →
          ‖b i‖ ≤ ‖∑ j, z j • e j‖ := by
  let hdim := Module.finrank_eq_card_basis b
  let e := InnerProductSpace.gramSchmidtOrthonormalBasis (𝕜 := ℝ) hdim (b : Fin r → E)
  have hefun : (e.toBasis : Fin r → E) =
      InnerProductSpace.gramSchmidtNormed ℝ (b : Fin r → E) := by
    funext j
    change InnerProductSpace.gramSchmidtOrthonormalBasis (𝕜 := ℝ) hdim (b : Fin r → E) j = _
    apply InnerProductSpace.gramSchmidtOrthonormalBasis_apply hdim
    apply norm_pos_iff.mp
    rw [InnerProductSpace.gramSchmidtNormed_unit_length j b.linearIndependent]
    exact zero_lt_one
  have hclosed (i : Fin r) :
      Submodule.span ℝ (b '' Set.Iic i) = Submodule.span ℝ (e.toBasis '' Set.Iic i) := by
    symm
    rw [hefun, InnerProductSpace.span_gramSchmidtNormed]
    exact InnerProductSpace.span_gramSchmidt_Iic ℝ (b : Fin r → E) i
  have hopen (i : Fin r) :
      Submodule.span ℝ (b '' Set.Iio i) = Submodule.span ℝ (e.toBasis '' Set.Iio i) := by
    symm
    rw [hefun, InnerProductSpace.span_gramSchmidtNormed]
    exact InnerProductSpace.span_gramSchmidt_Iio ℝ (b : Fin r → E) i
  refine ⟨e, ?_⟩
  intro i z hzi htail hx
  have hrepx (j : Fin r) : e.toBasis.repr (∑ k, z k • e k) j = z j := by
    simp [map_sum, map_smul]
  apply hsep _ hx i
  apply e142L10 b e.toBasis i (hclosed i) (hopen i)
    (∑ j, z j • e j)
  · intro j hij
    rw [hrepx]
    exact htail j hij
  · rwa [hrepx]
end
section
open MeasureTheory Module
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [MeasurableSpace E] [BorelSpace E] [FiniteDimensional ℝ E]
theorem e142L130 (μ : Measure E) [Measure.IsAddHaarMeasure μ]
    {L : AddSubgroup E} [Countable L] {F s : Set E}
    (fund : IsAddFundamentalDomain L F μ) (hsymm : ∀ x ∈ s, -x ∈ s)
    (hconv : Convex ℝ s) (hzero : ∀ x ∈ L, x ∈ s → x = 0) :
    μ s ≤ μ F * 2 ^ finrank ℝ E := by
  by_contra h
  obtain ⟨x, hx, hxs⟩ := exists_ne_zero_mem_lattice_of_measure_mul_two_pow_lt_measure
    fund hsymm hconv (lt_of_not_ge h)
  exact hx (Subtype.ext (hzero x.val x.property hxs))
end
section
open Classical Module MeasureTheory Finset
open scoped Pointwise
variable {r : ℕ} {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]
theorem e142L411 (hr : 0 < r)
    (B : Basis (Fin r) ℝ E) (e : OrthonormalBasis (Fin r) ℝ E)
    (ρ : Fin r → ℝ) (hρ : ∀ i, 0 < ρ i)
    (hempty : ∀ t : Fin r → ℝ, (∑ i, |t i|) < 1 →
      (∑ i, (ρ i*t i) • e i) ∈ Submodule.span ℤ (Set.range B) →
        (∑ i, (ρ i*t i) • e i) = 0) :
    (∏ i, ρ i) ≤ (4*(r : ℝ))^r * |e.toBasis.det B| := by
  let P : Set E := parallelepiped (fun i => (ρ i/(2*r)) • e i)
  let L : AddSubgroup E := (Submodule.span ℤ (Set.range B)).toAddSubgroup
  haveI : Countable L := by
    change Countable (Submodule.span ℤ (Set.range (B : Fin r → E)))
    infer_instance
  have hD : (0 : ℝ) < 2*r := mul_pos (by norm_num) (by exact_mod_cast hr)
  have hsymm : ∀ x ∈ P-P, -x ∈ P-P := by
    intro x hx
    rcases Set.mem_sub.mp hx with ⟨p, hp, q, hq, rfl⟩
    exact Set.mem_sub.mpr ⟨q, hq, p, hp, by abel⟩
  have hconv : Convex ℝ (P-P) :=
    (convex_parallelepiped _).sub (convex_parallelepiped _)
  have hzero : ∀ x ∈ L, x ∈ P-P → x = 0 := by
    intro x hx hP
    obtain ⟨t, ht, he⟩ := e142L412 hr e ρ x hP
    subst x
    exact hempty t (ht.trans_lt (by norm_num)) hx
  have hmink : volume (P-P) ≤ volume (ZSpan.fundamentalDomain B) * 2^r := by
    have h := e142L130 volume
      (ZSpan.isAddFundamentalDomain' B volume) hsymm hconv hzero
    simpa only [Module.finrank_eq_card_basis B, Fintype.card_fin] using h
  have hPsub : P ⊆ P-P := by
    intro x hx
    exact Set.mem_sub.mpr ⟨x, hx, 0, e142L450 _, sub_zero _⟩
  have hvol : volume (ZSpan.fundamentalDomain B) = ENNReal.ofReal |e.toBasis.det B| := by
    calc
      _ = volume (parallelepiped B) :=
        measure_congr (ZSpan.fundamentalDomain_ae_parallelepiped B volume)
      _ = _ := by rw [← e.addHaar_eq_volume, Measure.addHaar_parallelepiped]
  have hlo : ENNReal.ofReal ((∏ i, ρ i)/(2*(r : ℝ))^r) ≤
      ENNReal.ofReal |e.toBasis.det B| * 2^r := by
    calc
      _ = volume P := (e142L324 e ρ
        (fun i => (hρ i).le) (2*r) hD).symm
      _ ≤ volume (P-P) := measure_mono hPsub
      _ ≤ _ := by rwa [hvol] at hmink
  have hright : (0 : ℝ) ≤ |e.toBasis.det B| * 2^r :=
    mul_nonneg (abs_nonneg _) (pow_nonneg (by norm_num) _)
  have hcast : ENNReal.ofReal (|e.toBasis.det B| * (2 : ℝ)^r) =
      ENNReal.ofReal |e.toBasis.det B| * 2^r := by
    rw [ENNReal.ofReal_mul (abs_nonneg _), ENNReal.ofReal_pow (by norm_num)]
    norm_num
  rw [← hcast] at hlo
  have hreal := (ENNReal.ofReal_le_ofReal_iff hright).mp hlo
  have hp : (∏ i, ρ i) ≤ (|e.toBasis.det B| * 2^r) * (2*(r : ℝ))^r :=
    (div_le_iff₀ (pow_pos hD r)).mp hreal
  calc
    _ ≤ (|e.toBasis.det B| * 2^r) * (2*(r : ℝ))^r := hp
    _ = _ := by rw [mul_assoc, ← mul_pow]; ring
end
section
section

open Classical Finset Module MeasureTheory

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] [ProperSpace E]
    {r : ℕ}

theorem lattice_norm_product (hr : 0 < r) (B v : Basis (Fin r) ℝ E)
    (hv : ∀ i, v i ∈ Submodule.span ℤ (Set.range B))
    (M : ℝ) (hM : ∀ i, ‖v i‖ ≤ M) :
    ∃ (b : Basis (Fin r) ℝ E) (e : OrthonormalBasis (Fin r) ℝ E),
      (∀ i, b i ∈ Submodule.span ℤ (Set.range B) ∧ ‖b i‖ ≤ M) ∧
      (∏ i, ‖b i‖) ≤ (4*(r : ℝ))^r * |e.toBasis.det B| := by
  let L := Submodule.span ℤ (Set.range (B : Fin r → E))
  have hs : Set.Finite (Metric.closedBall (0 : E) M ∩ (L : Set E)) :=
    ZSpan.setFinite_inter B Metric.isBounded_closedBall
  let S := hs.toFinset
  have hS (x : E) : x ∈ S ↔ x ∈ L ∧ ‖x‖ ≤ M := by
    simp [S, Set.mem_inter_iff, Metric.mem_closedBall, dist_zero_right, and_comm]
  obtain ⟨b, hb, hmono, hmin⟩ := e142L172 S v (fun i => (hS _).mpr ⟨hv i, hM i⟩)
  have hbound i := (hS _).mp (hb i)
  have hsep (x : E) (hx : x ∈ L) (i : Fin r) (hi : b.repr x i ≠ 0) : ‖b i‖ ≤ ‖x‖ := by
    by_cases h : ‖x‖ ≤ M
    · exact e142L321 S b hb hmin x ((hS _).mpr ⟨hx, h⟩) i hi
    · exact (hbound i).2.trans (le_of_not_ge h)
  obtain ⟨e, he⟩ := e142L325 b (L : Set E) hsep
  refine ⟨b, e, hbound, e142L411 hr B e _ (fun i => norm_pos_iff.mpr (b.ne_zero i)) ?_⟩
  intro t ht hx
  exact e142L173 e (fun i => ‖b i‖) (fun i => (e.norm_eq_one i).le)
    (fun i => norm_pos_iff.mpr (b.ne_zero i)) hmono (L : Set E) he t ht hx

theorem e142L142 (hr : 0 < r)
    (B : Basis (Fin r) ℝ E) (a : OrthonormalBasis (Fin r) ℝ E)
    (ha : ∀ i, a i ∈ Submodule.span ℤ (Set.range B)) :
    ∃ (b : Basis (Fin r) ℝ E) (e : OrthonormalBasis (Fin r) ℝ E),
      (∀ i, b i ∈ Submodule.span ℤ (Set.range B) ∧ ‖b i‖ ≤ 1) ∧
      (∏ i, ‖b i‖) ≤ (4*(r : ℝ))^r * |e.toBasis.det B| :=
  lattice_norm_product hr B a.toBasis ha 1 (fun i => (a.norm_eq_one i).le)

end
end
section
open Classical Module Finset MeasureTheory
def basisIntegerCombination {d : ℕ} {E : Type*}
    [AddCommGroup E] [Module ℝ E] (b : Basis (Fin d) ℝ E) (z : Fin d → ℤ) : E :=
  ∑ i, (z i : ℝ) • b i
lemma e142L8 {d : ℕ} {E : Type*} [AddCommGroup E] [Module ℝ E]
    (b : Basis (Fin d) ℝ E) (L : Submodule ℤ E) (hb : ∀ i, b i ∈ L) (z : Fin d → ℤ) :
    basisIntegerCombination b z ∈ L := by
  apply L.sum_mem
  intro i _
  rw [Int.cast_smul_eq_zsmul ℝ]
  exact L.smul_mem (z i) (hb i)
lemma e142L9 {d : ℕ} {E : Type*} [AddCommGroup E] [Module ℝ E]
    (b : Basis (Fin d) ℝ E) (z : Fin d → ℤ) (i : Fin d) :
    b.repr (basisIntegerCombination b z) i = (z i : ℝ) := by
  simp [basisIntegerCombination, map_sum, map_smul, Finsupp.finsetSum_apply,
    Finsupp.single_apply]
variable {r n : ℕ} [NeZero n] {E : Type*} [AddCommGroup E] [Module ℝ E]
def cyclicLiftBoxMap (a : Basis (Fin (r+1)) ℝ E) (t : Fin r → ℝ)
    (b : Basis (Fin (r+1)) ℝ E)
    (hb : ∀ i, b i ∈ Submodule.span ℤ (Set.range (cyclicLiftBasis (n := n) a t))) :
    (Fin (r+1) → ℤ) →+ ZMod n where
  toFun z := cyclicLiftProjection a t
    ⟨basisIntegerCombination b z, e142L8 b _ hb z⟩
  map_zero' := by
    change cyclicLiftProjection a t
      ⟨basisIntegerCombination b 0, e142L8 b _ hb 0⟩ = 0
    have he : (⟨basisIntegerCombination b 0, e142L8 b _ hb 0⟩ :
        Submodule.span ℤ (Set.range (cyclicLiftBasis (n := n) a t))) = 0 := by
      apply Subtype.ext
      simp [basisIntegerCombination]
    rw [he, map_zero]
  map_add' z w := by
    have he : (⟨basisIntegerCombination b (z+w), e142L8 b _ hb (z+w)⟩ :
        Submodule.span ℤ (Set.range (cyclicLiftBasis (n := n) a t))) =
      ⟨basisIntegerCombination b z, e142L8 b _ hb z⟩ +
        ⟨basisIntegerCombination b w, e142L8 b _ hb w⟩ := by
      apply Subtype.ext
      simp [basisIntegerCombination, Int.cast_add, add_smul, sum_add_distrib]
    change cyclicLiftProjection a t _ = _
    rw [he, map_add]
theorem e142L75 {V : Type*}
    [NormedAddCommGroup V] [InnerProductSpace ℝ V]
    (a : OrthonormalBasis (Fin (r+1)) ℝ V) (t : Fin r → ℝ) (z : Fin r → ℤ)
    (ht : ∀ i, (n : ℝ)*t i = z i)
    (b : Basis (Fin (r+1)) ℝ V)
    (hb : ∀ i, b i ∈ Submodule.span ℤ (Set.range (cyclicLiftBasis (n := n) a.toBasis t)))
    (ε : ℝ) (hε : 0 ≤ ε) (hε1 : ε ≤ 1/64) :
    Set.InjOn (cyclicLiftBoxMap a.toBasis t b hb)
      (symmetricIntegerBox (normScaledIntegerRadii (fun i => ‖b i‖) ε) : Set (Fin (r+1) → ℤ)) := by
  intro u hu v hv huv
  let X : Submodule.span ℤ (Set.range (cyclicLiftBasis (n := n) a.toBasis t)) :=
    ⟨basisIntegerCombination b u, e142L8 b _ hb u⟩
  let Y : Submodule.span ℤ (Set.range (cyclicLiftBasis (n := n) a.toBasis t)) :=
    ⟨basisIntegerCombination b v, e142L8 b _ hb v⟩
  have hX : ‖X.val‖ ≤ ε :=
    e142L318 (Nat.succ_pos r) b (fun i => b.ne_zero i) ε hε u hu
  have hY : ‖Y.val‖ ≤ ε :=
    e142L318 (Nat.succ_pos r) b (fun i => b.ne_zero i) ε hε v hv
  have hker : cyclicLiftProjection a.toBasis t (X-Y) = 0 := by
    rw [map_sub]
    change cyclicLiftBoxMap a.toBasis t b hb u - cyclicLiftBoxMap a.toBasis t b hb v = 0
    rw [huv, sub_self]
  have hsmall : ‖(X-Y).val‖ < 1 := by
    calc
      _ ≤ ‖X.val‖ + ‖Y.val‖ := norm_sub_le _ _
      _ ≤ ε+ε := add_le_add hX hY
      _ < 1 := by linarith
  have he := e142L88 a t z ht (X-Y) hker hsmall
  change basisIntegerCombination b u - basisIntegerCombination b v = 0 at he
  have huvE := sub_eq_zero.mp he
  funext i
  have h := congrArg (fun x : V => b.repr x i) huvE
  rw [e142L9, e142L9] at h
  exact_mod_cast h
theorem e142L133 {V : Type*}
    [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]
    [MeasurableSpace V] [BorelSpace V] [ProperSpace V]
    (a : OrthonormalBasis (Fin (r+1)) ℝ V) (t : Fin r → ℝ) (z : Fin r → ℤ)
    (ht : ∀ i, (n : ℝ)*t i = z i) :
    ∃ b : Basis (Fin (r+1)) ℝ V,
      (∀ i, b i ∈ Submodule.span ℤ (Set.range (cyclicLiftBasis (n := n) a.toBasis t)) ∧
        ‖b i‖ ≤ 1) ∧ (∏ i, ‖b i‖) ≤ (4*((r+1 : ℕ) : ℝ))^(r+1)/(n : ℝ) := by
  let B := cyclicLiftBasis (n := n) a.toBasis t
  have ha := e142L71 (n := n) a.toBasis t z ht
  obtain ⟨b, e, hb, hp⟩ := e142L142 (Nat.succ_pos r) B a ha
  have hn : (0 : ℝ) < n := by exact_mod_cast NeZero.pos n
  have hdet : |e.toBasis.det B| = (1 : ℝ)/n := by
    rw [← e142L322 a e B]
    change |a.toBasis.det (cyclicLiftBasis (n := n) a.toBasis t)| = _
    rw [e142L72, abs_of_pos (one_div_pos.mpr hn)]
  refine ⟨b, hb, ?_⟩
  simpa only [hdet, mul_one_div] using hp
end
section
open Finset
open Classical
variable {G : Type*} [AddCommGroup G] [Fintype G]
lemma e142L143 (f : G → ℂ) (x : G) (hx : f x ≠ 0) :
    ∃ χ : AddChar G ℂ, fourierCoeff f χ ≠ 0 := by
  by_contra h
  have hz (χ : AddChar G ℂ) : fourierCoeff f χ = 0 := by
    by_contra hn
    exact h ⟨χ, hn⟩
  have he := e142L201 f x
  simp only [hz, zero_mul, sum_const_zero] at he
  exact hx he.symm
def subgroupCharacterZeroExtend (H : AddSubgroup G)
    (χ : AddChar H ℂ) (x : G) : ℂ :=
  if hx : x ∈ H then χ ⟨x, hx⟩ else 0
lemma e142L420 (H : AddSubgroup G) (χ : AddChar H ℂ) :
    subgroupCharacterZeroExtend H χ 0 = 1 := by
  simp only [subgroupCharacterZeroExtend, dif_pos H.zero_mem]
  exact χ.map_zero_eq_one
lemma e142L419 (H : AddSubgroup G) (χ : AddChar H ℂ)
    (h : H) (x : G) :
    subgroupCharacterZeroExtend H χ (x + h.val) = χ h * subgroupCharacterZeroExtend H χ x := by
  by_cases hx : x ∈ H
  · have hxh : x + h.val ∈ H := H.add_mem hx h.property
    simp only [subgroupCharacterZeroExtend, dif_pos hx, dif_pos hxh]
    change χ (⟨x, hx⟩ + h) = χ h * χ ⟨x, hx⟩
    rw [χ.map_add_eq_mul, mul_comm]
  · have hn : x + h.val ∉ H := by
      intro hxh
      apply hx
      have hmem := H.sub_mem hxh h.property
      simpa only [add_sub_cancel_right] using hmem
    simp only [subgroupCharacterZeroExtend, dif_neg hx, dif_neg hn, mul_zero]
theorem e142L421 (H : AddSubgroup G) (χ : AddChar H ℂ) :
    ∃ ψ : AddChar G ℂ, ∀ h : H, ψ h.val = χ h := by
  let F := subgroupCharacterZeroExtend H χ
  have hF : F 0 ≠ 0 := by
    change subgroupCharacterZeroExtend H χ 0 ≠ 0
    rw [e142L420]
    exact one_ne_zero
  obtain ⟨ψ, hψ⟩ := e142L143 F 0 hF
  refine ⟨ψ, ?_⟩
  intro h
  have hshift : (fun x => F (x + h.val)) = fun x => χ h * F x := by
    funext x
    exact e142L419 H χ h x
  have he := e142L195 F h.val ψ
  rw [hshift, e142L193] at he
  exact mul_right_cancel₀ hψ he.symm
end
section
open Classical
variable {n : ℕ} [NeZero n]
theorem e142L117 (H : AddSubgroup (ZMod n))
    (c : H →+ UnitAddCircle) :
    ∃ ξ : ZMod n, ∀ h : H, ZMod.toAddCircle (ξ * h.val) = c h := by
  let χ : AddChar H ℂ := Circle.coeHom.compAddChar
    (AddCircle.toCircle_addChar.compAddMonoidHom c)
  obtain ⟨ψ, hψ⟩ := e142L421 H χ
  let ξ : ZMod n := AddChar.zmodAddEquiv.symm ψ
  have hξ : AddChar.zmodAddEquiv ξ = ψ :=
    (AddChar.zmodAddEquiv : ZMod n ≃+ AddChar (ZMod n) ℂ).apply_symm_apply ψ
  refine ⟨ξ, ?_⟩
  intro h
  apply AddCircle.injective_toCircle (by norm_num : (1 : ℝ) ≠ 0)
  apply Subtype.ext
  change ZMod.stdAddChar (ξ * h.val) = χ h
  have he := (congrArg (fun F : AddChar (ZMod n) ℂ => F h.val) hξ).trans (hψ h)
  simpa only [e142L451] using he
lemma e142L453 (ξ x : ZMod n) :
    ZMod.toAddCircle (ξ * x) =
      ((((ξ.val : ℝ) / (n : ℝ)) * (x.val : ℝ) : ℝ) : UnitAddCircle) := by
  have hm : ξ * x = ((ξ.val * x.val : ℕ) : ZMod n) := by
    simp only [Nat.cast_mul, ZMod.natCast_zmod_val]
  rw [hm, ZMod.toAddCircle_natCast]
  apply congrArg (fun t : ℝ => (t : UnitAddCircle))
  push_cast
  ring
theorem e142L118 (H : AddSubgroup (ZMod n))
    (c : H →+ UnitAddCircle) :
    ∃ t : ℝ, t ∈ Set.Ico 0 1 ∧ (∃ z : ℤ, (n : ℝ) * t = z) ∧
      ∀ h : H, c h = ((t * (h.val.val : ℝ) : ℝ) : UnitAddCircle) := by
  obtain ⟨ξ, hξ⟩ := e142L117 H c
  let t : ℝ := (ξ.val : ℝ) / (n : ℝ)
  have hn : (0 : ℝ) < n := by exact_mod_cast NeZero.pos n
  have hval : (ξ.val : ℝ) < n := by exact_mod_cast ZMod.val_lt ξ
  refine ⟨t, ⟨div_nonneg (Nat.cast_nonneg _) hn.le, (div_lt_one hn).mpr hval⟩, ?_, ?_⟩
  · refine ⟨(ξ.val : ℤ), ?_⟩
    dsimp [t]
    push_cast
    field_simp [ne_of_gt hn]
  · intro h
    exact (hξ h).symm.trans (e142L453 ξ h.val)
end
section
open scoped ComplexConjugate NNReal
def scalarComplexPhase (x : ℝ) : ℂ :=
  Complex.exp ((2 * Real.pi * x : ℝ) * Complex.I)
lemma e142L405 (x : ℝ) (z : ℤ) :
    scalarComplexPhase (x - (z : ℝ)) = scalarComplexPhase x := by
  have he : ((2 * Real.pi * (x - (z : ℝ)) : ℝ) : ℂ) * Complex.I =
      ((2 * Real.pi * x : ℝ) : ℂ) * Complex.I +
        ((-z : ℤ) : ℂ) * (2 * Real.pi * Complex.I) := by
    push_cast
    ring
  unfold scalarComplexPhase
  rw [he, Complex.exp_add, Complex.exp_int_mul_two_pi_mul_I, mul_one]
end
section
lemma e142L440 (x : ℝ) :
    (AddCircle.toCircle (x : UnitAddCircle) : ℂ) = scalarComplexPhase x := by
  rw [AddCircle.toCircle_apply_mk, Circle.coe_exp]
  simp only [div_one, scalarComplexPhase]
lemma e142L452 {n : ℕ} [NeZero n] (ξ x : ZMod n) :
    (AddChar.zmodAddEquiv ξ) x =
      scalarComplexPhase (((ξ.val : ℝ) / n) * (x.val : ℝ)) := by
  change (AddCircle.toCircle (ZMod.toAddCircle (ξ*x)) : ℂ) = _
  rw [e142L453, e142L440]
end
section
open Classical Finset
def centeredUnitRepresentative (v : ℝ) : ℝ :=
  ((AddCircle.equivIco 1 (-(1/2 : ℝ))) (v : UnitAddCircle)).val
lemma e142L403 (v w : ℝ)
    (h : (v : UnitAddCircle) = (w : UnitAddCircle)) :
    scalarComplexPhase v = scalarComplexPhase w := by
  rw [← e142L440, ← e142L440, h]
def cyclicBracketCoordinate {n : ℕ} (t c : ℝ) (u h : ZMod n) : ℝ :=
  centeredUnitRepresentative (((h.val : ℝ) - u.val) * t - c)
end
section
open Classical Module
variable {r n : ℕ} [NeZero n] {E : Type*} [AddCommGroup E] [Module ℝ E]
theorem e142L84 (e : Basis (Fin (r+1)) ℝ E)
    (t : Fin r → ℝ) (z : Fin r → ℤ) (ht : ∀ i, (n : ℝ)*t i = z i)
    (x : Submodule.span ℤ (Set.range (cyclicLiftBasis (n := n) e t))) (i : Fin r) :
    (e.repr x.val i.succ : UnitAddCircle) =
      ((((cyclicLiftProjection e t x).val : ℝ)*t i : ℝ) : UnitAddCircle) := by
  obtain ⟨k, w, hk, hw⟩ := e142L73 e t x.val x.property
  have hn : (n : ℝ) ≠ 0 := by exact_mod_cast NeZero.ne n
  have hkN : (n : ℝ)*e.repr x.val 0 = k := by rw [hk]; field_simp [hn]
  let h := cyclicLiftProjection e t x
  have hproj : h = (k : ZMod n) := e142L85 e t x k hkN
  have hval : ((h.val : ℤ) : ZMod n) = (k : ZMod n) := by
    simpa only [Int.cast_natCast, ZMod.natCast_zmod_val] using hproj
  obtain ⟨m, hm⟩ := (ZMod.intCast_eq_intCast_iff_dvd_sub (h.val : ℤ) k n).mp hval
  have hdiff : (k : ℝ) - (h.val : ℝ) = (n : ℝ)*(m : ℝ) := by exact_mod_cast hm
  have he : e.repr x.val i.succ - (h.val : ℝ)*t i = ((m*z i+w i : ℤ) : ℝ) := by
    calc
      _ = ((k : ℝ)-(h.val : ℝ))*t i+(w i : ℝ) := by rw [hw i]; ring
      _ = ((n : ℝ)*(m : ℝ))*t i+(w i : ℝ) := by rw [hdiff]
      _ = (m : ℝ)*((n : ℝ)*t i)+(w i : ℝ) := by ring
      _ = _ := by rw [ht i]; push_cast; ring
  apply sub_eq_zero.mp
  rw [← AddCircle.coe_sub]
  apply (AddCircle.coe_eq_zero_iff (1 : ℝ)).mpr
  exact ⟨m*z i+w i, by simpa only [zsmul_eq_mul, mul_one] using he.symm⟩
theorem e142L82 {V : Type*}
    [NormedAddCommGroup V] [InnerProductSpace ℝ V]
    (a : OrthonormalBasis (Fin (r+1)) ℝ V)
    (t : Fin r → ℝ) (z : Fin r → ℤ) (ht : ∀ i, (n : ℝ)*t i = z i)
    (x : Submodule.span ℤ (Set.range (cyclicLiftBasis (n := n) a.toBasis t)))
    (hnorm : ‖x.val‖ ≤ 1/64) (i : Fin r) :
    centeredUnitRepresentative (((cyclicLiftProjection a.toBasis t x).val : ℝ)*t i) =
      a.toBasis.repr x.val i.succ := by
  have habs := (e142L323 a x.val i.succ).trans hnorm
  have hi : a.toBasis.repr x.val i.succ ∈ Set.Ico (-(1/2 : ℝ)) (-(1/2 : ℝ)+1) := by
    have h := abs_le.mp habs
    constructor <;> linarith
  unfold centeredUnitRepresentative
  rw [← e142L84 a.toBasis t z ht x i]
  exact AddCircle.equivIco_coe_of_mem hi
end
section
open Classical Module
lemma e142L366 {n : ℕ} [NeZero n]
    (t : ℝ) (z : ℤ) (ht : (n : ℝ)*t = z) (k : ℤ) :
    (((k : ℝ)*t : ℝ) : UnitAddCircle) =
      ((((k : ZMod n).val : ℝ)*t : ℝ) : UnitAddCircle) := by
  let h : ZMod n := k
  have hval : ((h.val : ℤ) : ZMod n) = (k : ZMod n) := by simp only [Int.cast_natCast, ZMod.natCast_zmod_val, h]
  obtain ⟨m, hm⟩ := (ZMod.intCast_eq_intCast_iff_dvd_sub (h.val : ℤ) k n).mp hval
  have hdiff : (k : ℝ) - (h.val : ℝ) = (n : ℝ)*(m : ℝ) := by exact_mod_cast hm
  have he : (k : ℝ)*t - (h.val : ℝ)*t = ((m*z : ℤ) : ℝ) := by
    calc
      _ = ((k : ℝ)-(h.val : ℝ))*t := by ring
      _ = ((n : ℝ)*(m : ℝ))*t := by rw [hdiff]
      _ = (m : ℝ)*((n : ℝ)*t) := by ring
      _ = _ := by rw [ht]; push_cast; ring
  apply sub_eq_zero.mp
  rw [← AddCircle.coe_sub]
  apply (AddCircle.coe_eq_zero_iff (1 : ℝ)).mpr
  exact ⟨m*z, by simpa only [zsmul_eq_mul, mul_one] using he.symm⟩
theorem e142L86 {r n : ℕ} [NeZero n]
    {E : Type*} [AddCommGroup E] [Module ℝ E]
    (e : Basis (Fin (r+1)) ℝ E) (t : Fin r → ℝ)
    (x : Submodule.span ℤ (Set.range (cyclicLiftBasis (n := n) e t))) :
    (e.repr x.val 0 : UnitAddCircle) =
      ((((cyclicLiftProjection e t x).val : ℝ)/n : ℝ) : UnitAddCircle) := by
  obtain ⟨k, _, hk, _⟩ := e142L73 e t x.val x.property
  have hn : (n : ℝ) ≠ 0 := by exact_mod_cast NeZero.ne n
  have hkN : (n : ℝ)*e.repr x.val 0 = k := by rw [hk]; field_simp [hn]
  rw [e142L85 e t x k hkN, hk]
  simpa only [mul_one_div] using e142L366 (n := n)
    ((1 : ℝ)/n) 1 (by push_cast; field_simp [hn]) k
theorem e142L83 {r n : ℕ} [NeZero n]
    {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
    (a : OrthonormalBasis (Fin (r+1)) ℝ V) (t : Fin r → ℝ)
    (x : Submodule.span ℤ (Set.range (cyclicLiftBasis (n := n) a.toBasis t)))
    (hnorm : ‖x.val‖ ≤ 1/64) :
    centeredUnitRepresentative (((cyclicLiftProjection a.toBasis t x).val : ℝ)/n) =
      a.toBasis.repr x.val 0 := by
  have habs := (e142L323 a x.val 0).trans hnorm
  have hi : a.toBasis.repr x.val 0 ∈ Set.Ico (-(1/2 : ℝ)) (-(1/2 : ℝ)+1) := by
    have h := abs_le.mp habs
    constructor <;> linarith
  unfold centeredUnitRepresentative
  rw [← e142L86 a.toBasis t x]
  exact AddCircle.equivIco_coe_of_mem hi
end
section
open Classical Module Finset MeasureTheory
theorem e142L150 {r n : ℕ} [NeZero n]
    (t : Fin r → ℝ) (z : Fin r → ℤ) (ht : ∀ i, (n : ℝ)*t i = z i)
    (ε : ℝ) (hε : 0 < ε) (hε1 : ε ≤ 1/64) :
    ∃ (R : Fin (r+1) → ℕ) (F : (Fin (r+1) → ℤ) →+ ZMod n),
      Set.InjOn F (symmetricIntegerBox R : Set (Fin (r+1) → ℤ)) ∧
      (n : ℝ)*(ε/(4*(((r+1 : ℕ) : ℝ)^2)))^(r+1) ≤ (symmetricIntegerBox R).card ∧
      ∀ u ∈ symmetricIntegerBox R,
        |centeredUnitRepresentative (((F u).val : ℝ)/n)| ≤ ε ∧
        ∀ i, |centeredUnitRepresentative (((F u).val : ℝ)*t i)| ≤ ε := by
  let V := EuclideanSpace ℝ (Fin (r+1))
  let a : OrthonormalBasis (Fin (r+1)) ℝ V := EuclideanSpace.basisFun (Fin (r+1)) ℝ
  obtain ⟨b, hb, hprod⟩ := e142L133 a t z ht
  let R := normScaledIntegerRadii (fun i => ‖b i‖) ε
  let F := cyclicLiftBoxMap a.toBasis t b (fun i => (hb i).1)
  have hd : (0 : ℝ) < (r+1 : ℕ) := by positivity
  have hN : (0 : ℝ) < n := by exact_mod_cast NeZero.pos n
  have hC : (0 : ℝ) < (4*((r+1 : ℕ) : ℝ))^(r+1) := by positivity
  refine ⟨R, F, e142L75 a t z ht b (fun i => (hb i).1) ε hε.le hε1, ?_, ?_⟩
  · have hcard := e142L317 (Nat.succ_pos r) (fun i => ‖b i‖)
      (fun i => norm_pos_iff.mpr (b.ne_zero i)) ε hε.le n
      ((4*((r+1 : ℕ) : ℝ))^(r+1)) hN hC hprod
    have hbase : ε/(4*(((r+1 : ℕ) : ℝ)^2)) =
        (ε/((r+1 : ℕ) : ℝ))/(4*((r+1 : ℕ) : ℝ)) := by
      field_simp [hd.ne'] <;> ring
    calc
      (n : ℝ)*(ε/(4*(((r+1 : ℕ) : ℝ)^2)))^(r+1) =
          (ε/((r+1 : ℕ) : ℝ))^(r+1) * n/(4*((r+1 : ℕ) : ℝ))^(r+1) := by
        rw [hbase, div_pow]
        ring
      _ ≤ _ := by simpa only [Nat.succ_eq_add_one] using hcard
  · intro u hu
    let X : Submodule.span ℤ (Set.range (cyclicLiftBasis (n := n) a.toBasis t)) :=
      ⟨basisIntegerCombination b u, e142L8 b _ (fun i => (hb i).1) u⟩
    have hX : ‖X.val‖ ≤ ε :=
      e142L318 (Nat.succ_pos r) b (fun i => b.ne_zero i) ε hε.le u hu
    have hX1 : ‖X.val‖ ≤ 1/64 := hX.trans hε1
    constructor
    · change |centeredUnitRepresentative (((cyclicLiftProjection a.toBasis t X).val : ℝ)/n)| ≤ ε
      rw [e142L83 a t X hX1]
      exact (e142L323 a X.val 0).trans hX
    · intro i
      change |centeredUnitRepresentative (((cyclicLiftProjection a.toBasis t X).val : ℝ)*t i)| ≤ ε
      rw [e142L82 a t z ht X hX1 i]
      exact (e142L323 a X.val i.succ).trans hX
end
section
open Classical Finset
def nearestIntegerResidual (x : ℝ) : ℝ := x - round x
end
section
lemma e142L16 (x : ℝ) :
    centeredUnitRepresentative x = nearestIntegerResidual x := by
  have hx := round_eq_iff.mp (rfl : round x = round x)
  have hi : nearestIntegerResidual x ∈ Set.Ico (-(1/2 : ℝ)) (-(1/2 : ℝ)+1) := by
    dsimp only [nearestIntegerResidual]
    constructor <;> linarith [hx.1, hx.2]
  have hz : (((round x : ℤ) : ℝ) : UnitAddCircle) = 0 := by
    apply (AddCircle.coe_eq_zero_iff (1 : ℝ)).mpr
    exact ⟨round x, by simp only [zsmul_eq_mul, mul_one]⟩
  have he : (nearestIntegerResidual x : UnitAddCircle) = (x : UnitAddCircle) := by
    rw [nearestIntegerResidual, AddCircle.coe_sub, hz, sub_zero]
  unfold centeredUnitRepresentative
  rw [← he]
  exact AddCircle.equivIco_coe_of_mem hi
end
section
open Finset Classical
lemma e142L401 (x : ℝ) :
    ‖scalarComplexPhase x-1‖ ≤ 2*Real.pi*|x| := by
  have he : scalarComplexPhase x = Complex.exp (Complex.I*((2*Real.pi*x : ℝ) : ℂ)) := by
    unfold scalarComplexPhase
    rw [mul_comm]
  rw [he]
  calc
    _ ≤ ‖(2*Real.pi*x : ℝ)‖ := Real.norm_exp_I_mul_ofReal_sub_one_le
    _ = _ := by simp [Real.norm_eq_abs, abs_mul, abs_of_nonneg Real.pi_pos.le]
lemma e142L402 (x : ℝ) :
    ‖scalarComplexPhase x-1‖ ≤ 2*Real.pi*|nearestIntegerResidual x| := by
  have he : scalarComplexPhase (nearestIntegerResidual x) = scalarComplexPhase x :=
    e142L405 x (round x)
  rw [← he]
  exact e142L401 _
lemma e142L95 {n : ℕ} [NeZero n]
    (χ : AddChar (ZMod n) ℂ) (x : ZMod n) :
    ‖χ x-1‖ ≤ 2*Real.pi*
      |centeredUnitRepresentative
        ((((AddChar.zmodAddEquiv.symm χ).val : ℝ)/n)*(x.val : ℝ))| := by
  have he : χ = AddChar.zmodAddEquiv (AddChar.zmodAddEquiv.symm χ) :=
    (AddChar.zmodAddEquiv.apply_symm_apply χ).symm
  conv_lhs => rw [he, e142L452]
  rw [e142L16]
  exact e142L402 _
theorem e142L149 {n : ℕ} [NeZero n]
    (Λ : Finset (AddChar (ZMod n) ℂ)) (ε ρ : ℝ)
    (hε : 0 < ε) (hε1 : ε ≤ 1/64) (hερ : 2*Real.pi*ε ≤ ρ) :
    ∃ (R : Fin (Λ.card+1) → ℕ) (F : (Fin (Λ.card+1) → ℤ) →+ ZMod n),
      Set.InjOn F (symmetricIntegerBox R : Set (Fin (Λ.card+1) → ℤ)) ∧
      (n : ℝ)*(ε/(4*(((Λ.card+1 : ℕ) : ℝ)^2)))^(Λ.card+1) ≤
        (symmetricIntegerBox R).card ∧
      ∀ u ∈ symmetricIntegerBox R, F u ∈ genericComplexBohr Λ ρ := by
  let χ : Fin Λ.card → AddChar (ZMod n) ℂ := fun i => (Λ.equivFin.symm i).val
  let ξ : Fin Λ.card → ZMod n := fun i => AddChar.zmodAddEquiv.symm (χ i)
  let t : Fin Λ.card → ℝ := fun i => (ξ i).val/n
  let z : Fin Λ.card → ℤ := fun i => ((ξ i).val : ℤ)
  have hn : (n : ℝ) ≠ 0 := by exact_mod_cast NeZero.ne n
  have ht (i : Fin Λ.card) : (n : ℝ)*t i = z i := by
    dsimp [t, z]
    push_cast
    field_simp [hn]
  obtain ⟨R, F, hproper, hcard, hsmall⟩ :=
    e142L150 t z ht ε hε hε1
  refine ⟨R, F, hproper, hcard, ?_⟩
  intro u hu
  apply mem_filter.mpr
  refine ⟨mem_univ _, ?_⟩
  intro c hc
  let i : Fin Λ.card := Λ.equivFin ⟨c, hc⟩
  have hχ : χ i = c := by simp [χ, i]
  have hs : |centeredUnitRepresentative (t i*((F u).val : ℝ))| ≤ ε := by
    simpa only [mul_comm] using (hsmall u hu).2 i
  have hd := e142L95 (χ i) (F u)
  have hd' : ‖χ i (F u)-1‖ ≤ 2*Real.pi*ε := by
    exact hd.trans (mul_le_mul_of_nonneg_left hs (by positivity))
  rw [hχ] at hd'
  exact hd'.trans hερ
end
section
open Finset Classical
lemma e142L263 {r : ℕ} (R : Fin r → ℕ) (z : Fin r → ℤ) :
    z ∈ symmetricIntegerBox R ↔ ∀ i, |z i| ≤ (R i : ℤ) := by
  constructor
  · intro hz i
    exact abs_le.mpr ⟨(mem_Icc.mp hz).1 i, (mem_Icc.mp hz).2 i⟩
  · intro hz
    exact mem_Icc.mpr ⟨fun i => (abs_le.mp (hz i)).1,
      fun i => (abs_le.mp (hz i)).2⟩
lemma e142L268 {r : ℕ} (R : Fin r → ℕ) :
    (0 : Fin r → ℤ) ∈ symmetricIntegerBox R := by
  apply (e142L263 R _).mpr
  intro i
  simpa using Int.natCast_nonneg (R i)
lemma e142L264 {r : ℕ} (R : Fin r → ℕ) (z : Fin r → ℤ)
    (hz : z ∈ symmetricIntegerBox R) : -z ∈ symmetricIntegerBox R := by
  apply (e142L263 R _).mpr
  intro i
  simpa only [Pi.neg_apply, abs_neg] using (e142L263 R z).mp hz i
lemma e142L266 {r : ℕ} (R : Fin r → ℕ) (i : Fin r) (k : ℤ)
    (hk : |k| ≤ (R i : ℤ)) : Pi.single i k ∈ symmetricIntegerBox R := by
  apply (e142L263 R _).mpr
  intro j
  by_cases h : i = j
  · subst j
    simpa using hk
  · simpa [Pi.single_apply, h, Ne.symm h] using Int.natCast_nonneg (R j)
lemma e142L265 {r : ℕ} (R : Fin r → ℕ) (z : Fin r → ℤ)
    (hz : z ∈ symmetricIntegerBox R) (s : Finset (Fin r)) :
    (∑ i ∈ s, Pi.single i (z i)) ∈ symmetricIntegerBox R := by
  apply (e142L263 R _).mpr
  intro j
  have hval : (∑ i ∈ s, Pi.single i (z i)) j = if j ∈ s then z j else 0 := by
    simp [Finset.sum_apply, Pi.single_apply]
  rw [hval]
  split_ifs with hj
  · exact (e142L263 R z).mp hz j
  · simpa using Int.natCast_nonneg (R j)
variable {H : Type*} [AddCommGroup H]
lemma e142L262 {r : ℕ} (R : Fin r → ℕ)
    (ψ : (Fin r → ℤ) → H) (hzero : ψ 0 = 0)
    (hadd : ∀ u ∈ symmetricIntegerBox R, ∀ v ∈ symmetricIntegerBox R,
      u+v ∈ symmetricIntegerBox R → ψ (u+v) = ψ u+ψ v)
    (z : Fin r → ℤ) (hz : z ∈ symmetricIntegerBox R) : ψ (-z) = -ψ z := by
  have h := hadd (-z) (e142L264 R z hz) z hz
    (by simpa using e142L268 R)
  rw [neg_add_cancel, hzero] at h
  exact eq_neg_iff_add_eq_zero.mpr h.symm
lemma e142L261 {r : ℕ} (R : Fin r → ℕ)
    (ψ : (Fin r → ℤ) → H) (hzero : ψ 0 = 0)
    (hadd : ∀ u ∈ symmetricIntegerBox R, ∀ v ∈ symmetricIntegerBox R,
      u+v ∈ symmetricIntegerBox R → ψ (u+v) = ψ u+ψ v)
    (i : Fin r) (k : ℕ) (hk : k ≤ R i) :
    ψ (Pi.single i (k : ℤ)) = k • ψ (Pi.single i (1 : ℤ)) := by
  induction k with
  | zero => simpa only [Nat.cast_zero, Pi.single_zero, zero_nsmul] using hzero
  | succ k ih =>
    have hk0 : k ≤ R i := (Nat.le_succ k).trans hk
    have h1 : |(1 : ℤ)| ≤ (R i : ℤ) := by
      have h : 1 ≤ R i := (Nat.succ_le_succ (Nat.zero_le k)).trans hk
      exact_mod_cast h
    have hsum : (Pi.single i ((k+1 : ℕ) : ℤ) : Fin r → ℤ) =
        Pi.single i (k : ℤ)+Pi.single i (1 : ℤ) := by
      simp only [Nat.cast_add, Nat.cast_one, Pi.single_add]
    rw [hsum, hadd _ (e142L266 R i _ (by exact_mod_cast hk0)) _
      (e142L266 R i 1 h1)
      (by rw [← hsum]; exact e142L266 R i _ (by exact_mod_cast hk)),
      ih hk0, succ_nsmul]
lemma e142L260 {r : ℕ} (R : Fin r → ℕ)
    (ψ : (Fin r → ℤ) → H) (hzero : ψ 0 = 0)
    (hadd : ∀ u ∈ symmetricIntegerBox R, ∀ v ∈ symmetricIntegerBox R,
      u+v ∈ symmetricIntegerBox R → ψ (u+v) = ψ u+ψ v)
    (i : Fin r) (k : ℤ) (hk : |k| ≤ (R i : ℤ)) :
    ψ (Pi.single i k) = k • ψ (Pi.single i (1 : ℤ)) := by
  cases k with
  | ofNat k =>
    have hk' : k ≤ R i := by
      have h : (k : ℤ) ≤ (R i : ℤ) := by simpa only [Int.ofNat_eq_natCast, abs_of_nonneg (Int.natCast_nonneg k)] using hk
      exact_mod_cast h
    simpa only [Int.ofNat_eq_natCast, natCast_zsmul] using
      e142L261 R ψ hzero hadd i k hk'
  | negSucc k =>
    have he : Int.negSucc k = -((k+1 : ℕ) : ℤ) := rfl
    rw [he] at hk ⊢
    rw [abs_neg] at hk
    have hk' : k+1 ≤ R i := by exact_mod_cast hk
    rw [Pi.single_neg, e142L262 R ψ hzero hadd _
      (e142L266 R i _ hk),
      e142L261 R ψ hzero hadd i (k+1) hk',
      neg_zsmul, natCast_zsmul]
theorem e142L258 {r : ℕ} (R : Fin r → ℕ)
    (ψ : (Fin r → ℤ) → H) (hzero : ψ 0 = 0)
    (hadd : ∀ u ∈ symmetricIntegerBox R, ∀ v ∈ symmetricIntegerBox R,
      u+v ∈ symmetricIntegerBox R → ψ (u+v) = ψ u+ψ v)
    (z : Fin r → ℤ) (hz : z ∈ symmetricIntegerBox R) :
    ψ z = ∑ i, z i • ψ (Pi.single i (1 : ℤ)) := by
  have hs (s : Finset (Fin r)) :
      ψ (∑ i ∈ s, Pi.single i (z i)) = ∑ i ∈ s, z i • ψ (Pi.single i (1 : ℤ)) := by
    induction s using Finset.induction_on with
    | empty => simpa only [sum_empty] using hzero
    | @insert i s his ih =>
      rw [sum_insert his, sum_insert his]
      rw [hadd _ (e142L266 R i _ ((e142L263 R z).mp hz i)) _
        (e142L265 R z hz s)
        (by simpa only [sum_insert his] using e142L265 R z hz (insert i s))]
      rw [ih, e142L260 R ψ hzero hadd i (z i)
        ((e142L263 R z).mp hz i)]
  have he : (∑ i : Fin r, Pi.single i (z i)) = z := by
    ext j
    simp [Finset.sum_apply, Pi.single_apply]
  simpa only [he] using hs univ
end
section
open Finset
open Classical
variable {G H : Type*} [AddCommGroup G] [AddCommGroup H]
lemma e142L1 {k : ℕ} {A : Set G} {φ : G → H}
    (hφ : IsAddFreimanHom k A Set.univ φ) (x y : Fin k → G)
    (hx : ∀ i, x i ∈ A) (hy : ∀ i, y i ∈ A) (heq : (∑ i, x i) = ∑ i, y i) :
    (∑ i, φ (x i)) = ∑ i, φ (y i) := by
  let s : Multiset G := (univ : Finset (Fin k)).val.map x
  let t : Multiset G := (univ : Finset (Fin k)).val.map y
  have hs : ∀ ⦃a⦄, a ∈ s → a ∈ A := by
    intro a ha
    obtain ⟨i, _hi, rfl⟩ := Multiset.mem_map.mp ha
    exact hx i
  have ht : ∀ ⦃a⦄, a ∈ t → a ∈ A := by
    intro a ha
    obtain ⟨i, _hi, rfl⟩ := Multiset.mem_map.mp ha
    exact hy i
  have hsc : s.card = k := by simp only [s, Multiset.card_map, Finset.card_val, card_univ, Fintype.card_fin]
  have htc : t.card = k := by simp only [t, Multiset.card_map, Finset.card_val, card_univ, Fintype.card_fin]
  have hst : s.sum = t.sum := heq
  have hh := hφ.map_sum_eq_map_sum hs ht hsc htc hst
  simpa only [s, t, Multiset.map_map, Function.comp_def, Finset.sum_eq_multiset_sum] using hh
def fourPointDifference (p : Fin 4 → G) : G := p 0 + p 1 - p 2 - p 3
theorem e142L3 {A : Set G} {φ : G → H}
    (hφ : IsAddFreimanHom 4 A Set.univ φ) (p q : Fin 4 → G)
    (hp : ∀ i, p i ∈ A) (hq : ∀ i, q i ∈ A)
    (heq : fourPointDifference p = fourPointDifference q) :
    fourPointDifference (φ ∘ p) = fourPointDifference (φ ∘ q) := by
  let x : Fin 4 → G := ![p 0, p 1, q 2, q 3]
  let y : Fin 4 → G := ![q 0, q 1, p 2, p 3]
  have hx : ∀ i, x i ∈ A := by
    intro i
    fin_cases i <;> first | exact hp _ | exact hq _
  have hy : ∀ i, y i ∈ A := by
    intro i
    fin_cases i <;> first | exact hp _ | exact hq _
  have hs : (∑ i, x i) = ∑ i, y i := by
    apply sub_eq_zero.mp
    calc
      _ = fourPointDifference p - fourPointDifference q := by
        simp [x, y, Fin.sum_univ_succ, Fin.sum_univ_zero,
          Fin.cons_zero, Fin.cons_succ]
        unfold fourPointDifference
        simp only [sub_eq_add_neg, neg_add_rev, neg_neg, add_zero, zero_add, neg_zero, one_smul]
        ac_rfl
      _ = 0 := sub_eq_zero.mpr heq
  have hh := e142L1 hφ x y hx hy hs
  apply sub_eq_zero.mp
  calc
    _ = (∑ i, φ (x i)) - ∑ i, φ (y i) := by
      simp [x, y, fourPointDifference, Function.comp_apply,
        Fin.sum_univ_succ, Fin.sum_univ_zero, Fin.cons_zero, Fin.cons_succ]
      simp only [sub_eq_add_neg, neg_add_rev, neg_neg, add_zero, zero_add, neg_zero, one_smul]
      ac_rfl
    _ = 0 := sub_eq_zero.mpr hh
theorem e142L2 {A : Set G} {φ : G → H}
    (hφ : IsAddFreimanHom 6 A Set.univ φ) (p q r : Fin 4 → G)
    (hp : ∀ i, p i ∈ A) (hq : ∀ i, q i ∈ A) (hr : ∀ i, r i ∈ A)
    (heq : fourPointDifference p + fourPointDifference q = fourPointDifference r) :
    fourPointDifference (φ ∘ p) + fourPointDifference (φ ∘ q) =
      fourPointDifference (φ ∘ r) := by
  let x : Fin 6 → G := ![p 0, p 1, q 0, q 1, r 2, r 3]
  let y : Fin 6 → G := ![p 2, p 3, q 2, q 3, r 0, r 1]
  have hx : ∀ i, x i ∈ A := by
    intro i
    fin_cases i <;> first | exact hp _ | exact hq _ | exact hr _
  have hy : ∀ i, y i ∈ A := by
    intro i
    fin_cases i <;> first | exact hp _ | exact hq _ | exact hr _
  have hs : (∑ i, x i) = ∑ i, y i := by
    apply sub_eq_zero.mp
    calc
      _ = fourPointDifference p + fourPointDifference q - fourPointDifference r := by
        simp [x, y, Fin.sum_univ_succ, Fin.sum_univ_zero,
          Fin.cons_zero, Fin.cons_succ]
        unfold fourPointDifference
        simp only [sub_eq_add_neg, neg_add_rev, neg_neg, add_zero, zero_add, neg_zero, one_smul]
        ac_rfl
      _ = 0 := sub_eq_zero.mpr heq
  have hh := e142L1 hφ x y hx hy hs
  apply sub_eq_zero.mp
  calc
    _ = (∑ i, φ (x i)) - ∑ i, φ (y i) := by
      simp [x, y, fourPointDifference, Function.comp_apply,
        Fin.sum_univ_succ, Fin.sum_univ_zero, Fin.cons_zero, Fin.cons_succ]
      simp only [sub_eq_add_neg, neg_add_rev, neg_neg, add_zero, zero_add, neg_zero, one_smul]
      ac_rfl
    _ = 0 := sub_eq_zero.mpr hh
end
section
open Finset
open scoped Pointwise
open Classical
variable {G H : Type*} [AddCommGroup G] [AddCommGroup H] [DecidableEq G]
def fourDifferenceDomain (A : Finset G) : Finset G := (A + A) - (A + A)
lemma e142L295 (A : Finset G) (x : G) :
    x ∈ fourDifferenceDomain A ↔
      ∃ p : Fin 4 → G, (∀ i, p i ∈ A) ∧ fourPointDifference p = x := by
  constructor
  · intro hx
    obtain ⟨u, hu, v, hv, huv⟩ := mem_sub.mp hx
    obtain ⟨a, ha, b, hb, hab⟩ := mem_add.mp hu
    obtain ⟨c, hc, d, hd, hcd⟩ := mem_add.mp hv
    let p : Fin 4 → G := ![a, b, c, d]
    refine ⟨p, ?_, ?_⟩
    · intro i
      fin_cases i <;> first | exact ha | exact hb | exact hc | exact hd
    · change a + b - c - d = x
      calc
        _ = (a + b) - (c + d) := by abel
        _ = u - v := by rw [hab, hcd]
        _ = x := huv
  · rintro ⟨p, hp, he⟩
    exact mem_sub.mpr ⟨p 0 + p 1, add_mem_add (hp 0) (hp 1),
      p 2 + p 3, add_mem_add (hp 2) (hp 3), by
        simpa only [fourPointDifference, sub_sub] using he⟩
def fourDifferenceExtension (A : Finset G) (φ : G → H) (x : G) : H :=
  if hx : x ∈ fourDifferenceDomain A then
    fourPointDifference (φ ∘ ((e142L295 A x).mp hx).choose)
  else 0
lemma e142L176 (A : Finset G) (φ : G → H)
    (hφ : IsAddFreimanHom 4 (A : Set G) Set.univ φ)
    (p : Fin 4 → G) (hp : ∀ i, p i ∈ A) :
    fourDifferenceExtension A φ (fourPointDifference p) = fourPointDifference (φ ∘ p) := by
  have hx : fourPointDifference p ∈ fourDifferenceDomain A :=
    (e142L295 A _).mpr ⟨p, hp, rfl⟩
  rw [fourDifferenceExtension, dif_pos hx]
  have hq := ((e142L295 A (fourPointDifference p)).mp hx).choose_spec
  exact e142L3 hφ _ p hq.1 hp hq.2
theorem e142L175 (A : Finset G) (φ : G → H)
    (hφ : IsAddFreimanHom 6 (A : Set G) Set.univ φ)
    (x y : G) (hx : x ∈ fourDifferenceDomain A) (hy : y ∈ fourDifferenceDomain A)
    (hxy : x + y ∈ fourDifferenceDomain A) :
    fourDifferenceExtension A φ (x + y) =
      fourDifferenceExtension A φ x + fourDifferenceExtension A φ y := by
  obtain ⟨p, hp, hpx⟩ := (e142L295 A x).mp hx
  obtain ⟨q, hq, hqy⟩ := (e142L295 A y).mp hy
  obtain ⟨r, hr, hrxy⟩ := (e142L295 A (x + y)).mp hxy
  have hφ4 : IsAddFreimanHom 4 (A : Set G) Set.univ φ := hφ.mono (by norm_num)
  have hxφ : fourDifferenceExtension A φ x = fourPointDifference (φ ∘ p) := by
    simpa only [hpx] using e142L176 A φ hφ4 p hp
  have hyφ : fourDifferenceExtension A φ y = fourPointDifference (φ ∘ q) := by
    simpa only [hqy] using e142L176 A φ hφ4 q hq
  have hxyφ : fourDifferenceExtension A φ (x + y) = fourPointDifference (φ ∘ r) := by
    simpa only [hrxy] using e142L176 A φ hφ4 r hr
  rw [hxφ, hyφ, hxyφ]
  symm
  exact e142L2 hφ p q r hp hq hr (by rw [hpx, hqy, hrxy])
lemma e142L178 (A : Finset G) (hA : A.Nonempty) (φ : G → H)
    (hφ : IsAddFreimanHom 4 (A : Set G) Set.univ φ) :
    fourDifferenceExtension A φ 0 = 0 := by
  obtain ⟨a, ha⟩ := hA
  let p : Fin 4 → G := fun _ => a
  have he : fourPointDifference p = 0 := by unfold fourPointDifference; dsimp [p]; abel
  have hh := e142L176 A φ hφ p (fun _ => ha)
  rw [he] at hh
  calc
    _ = fourPointDifference (φ ∘ p) := hh
    _ = 0 := by unfold fourPointDifference; dsimp [p]; abel
end
section
open Finset Classical
def integerAxisLinearMap {r : ℕ} {H : Type*} [AddCommGroup H]
    (a : Fin r → H) : (Fin r → ℤ) →+ H where
  toFun z := ∑ i, z i • a i
  map_zero' := by simp
  map_add' z w := by simp only [Pi.add_apply, add_zsmul, sum_add_distrib]
theorem e142L259 {r : ℕ} {H : Type*} [AddCommGroup H]
    (R : Fin r → ℕ) (ψ : (Fin r → ℤ) → H) (hzero : ψ 0 = 0)
    (hadd : ∀ u ∈ symmetricIntegerBox R, ∀ v ∈ symmetricIntegerBox R,
      u+v ∈ symmetricIntegerBox R → ψ (u+v) = ψ u+ψ v) :
    ∃ L : (Fin r → ℤ) →+ H, ∀ z ∈ symmetricIntegerBox R, L z = ψ z := by
  refine ⟨integerAxisLinearMap (fun i => ψ (Pi.single i (1 : ℤ))), ?_⟩
  intro z hz
  exact (e142L258 R ψ hzero hadd z hz).symm
theorem e142L210 {G H : Type*}
    [AddCommGroup G] [AddCommGroup H] [DecidableEq G]
    (A : Finset G) (B : Set H) (φ : G → H)
    (hφ : IsAddFreimanIso 4 (A : Set G) B φ) :
    Set.InjOn (fourDifferenceExtension A φ) (fourDifferenceDomain A : Set G) := by
  let η : H → G := Function.invFunOn φ (A : Set G)
  have hφU : IsAddFreimanHom 4 (A : Set G) Set.univ φ :=
    ⟨fun _ _ => Set.mem_univ _, hφ.isAddFreimanHom.map_sum_eq_map_sum⟩
  have hηU : IsAddFreimanHom 4 B Set.univ η :=
    ⟨fun _ _ => Set.mem_univ _, hφ.invFunOn.isAddFreimanHom.map_sum_eq_map_sum⟩
  have hleft : ∀ a ∈ A, η (φ a) = a := hφ.bijOn.injOn.leftInvOn_invFunOn
  intro x hx y hy heq
  obtain ⟨p, hp, hpx⟩ := (e142L295 A x).mp hx
  obtain ⟨q, hq, hqy⟩ := (e142L295 A y).mp hy
  have hpφ : ∀ i, φ (p i) ∈ B := fun i => hφ.bijOn.mapsTo (hp i)
  have hqφ : ∀ i, φ (q i) ∈ B := fun i => hφ.bijOn.mapsTo (hq i)
  have hmap : fourPointDifference (φ ∘ p) = fourPointDifference (φ ∘ q) := by
    rw [← e142L176 A φ hφU p hp,
      ← e142L176 A φ hφU q hq, hpx, hqy]
    exact heq
  have hinv := e142L3 hηU (φ ∘ p) (φ ∘ q)
    hpφ hqφ hmap
  have hpη : η ∘ (φ ∘ p) = p := by
    funext i
    exact hleft (p i) (hp i)
  have hqη : η ∘ (φ ∘ q) = q := by
    funext i
    exact hleft (q i) (hq i)
  rw [hpη, hqη, hpx, hqy] at hinv
  exact hinv
theorem e142L350 {G H : Type*}
    [AddCommGroup G] [AddCommGroup H] [DecidableEq G]
    {r : ℕ} (R : Fin r → ℕ) (F : (Fin r → ℤ) →+ G)
    (hF : Set.InjOn F (symmetricIntegerBox R : Set (Fin r → ℤ)))
    (A : Finset G) (B : Set H) (φ : G → H)
    (hφ : IsAddFreimanIso 4 (A : Set G) B φ)
    (hsub : ∀ z ∈ symmetricIntegerBox R, F z ∈ fourDifferenceDomain A)
    (L : (Fin r → ℤ) →+ H)
    (hL : ∀ z ∈ symmetricIntegerBox R, L z = fourDifferenceExtension A φ (F z)) :
    Set.InjOn L (symmetricIntegerBox R : Set (Fin r → ℤ)) := by
  intro z hz w hw heq
  apply hF hz hw
  apply e142L210 A B φ hφ (hsub z hz) (hsub w hw)
  rw [← hL z hz, ← hL w hw]
  exact heq
theorem e142L211 {G H : Type*}
    [AddCommGroup G] [AddCommGroup H] [DecidableEq G]
    {r : ℕ} (R : Fin r → ℕ) (F : (Fin r → ℤ) →+ G)
    (hF : Set.InjOn F (symmetricIntegerBox R : Set (Fin r → ℤ)))
    (A : Finset G) (hA : A.Nonempty) (B : Set H) (φ : G → H)
    (hφ : IsAddFreimanIso 6 (A : Set G) B φ)
    (hsub : ∀ z ∈ symmetricIntegerBox R, F z ∈ fourDifferenceDomain A) :
    ∃ L : (Fin r → ℤ) →+ H,
      Set.InjOn L (symmetricIntegerBox R : Set (Fin r → ℤ)) ∧
      ∀ z ∈ symmetricIntegerBox R, L z = fourDifferenceExtension A φ (F z) := by
  have hφ6 : IsAddFreimanHom 6 (A : Set G) Set.univ φ :=
    ⟨fun _ _ => Set.mem_univ _, hφ.isAddFreimanHom.map_sum_eq_map_sum⟩
  have hφ4 : IsAddFreimanIso 4 (A : Set G) B φ := hφ.mono (hmn := by decide)
  have hφ4U : IsAddFreimanHom 4 (A : Set G) Set.univ φ :=
    hφ6.mono (by decide)
  let ψ : (Fin r → ℤ) → H := fun z => fourDifferenceExtension A φ (F z)
  have hzero : ψ 0 = 0 := by
    dsimp [ψ]
    rw [map_zero, e142L178 A hA φ hφ4U]
  have hadd : ∀ u ∈ symmetricIntegerBox R, ∀ v ∈ symmetricIntegerBox R,
      u+v ∈ symmetricIntegerBox R → ψ (u+v) = ψ u+ψ v := by
    intro u hu v hv huv
    dsimp [ψ]
    rw [map_add]
    exact e142L175 A φ hφ6 _ _
      (hsub u hu) (hsub v hv) (by rw [← map_add]; exact hsub (u+v) huv)
  obtain ⟨L, hL⟩ := e142L259 R ψ hzero hadd
  exact ⟨L, e142L350 R F hF A B φ hφ4 hsub L hL, hL⟩
end
section
open Finset Classical
lemma e142L430 {r : ℕ} (R : Fin r → ℕ) :
    (symmetricIntegerBox R).card = ∏ i, (2*R i+1) := by
  rw [symmetricIntegerBox, Pi.card_Icc]
  apply prod_congr rfl
  intro i _
  rw [Int.card_Icc]
  have he : (R i : ℤ)+1-(-(R i : ℤ)) = ((2*R i+1 : ℕ) : ℤ) := by omega
  rw [he, Int.toNat_natCast]
lemma e142L432 {r : ℕ} (R : Fin r → ℕ) :
    (symmetricIntegerBox R).card ≤
      3^r*(symmetricIntegerBox (fun i => R i/2)).card := by
  rw [e142L430, e142L430]
  calc
    _ ≤ ∏ i, 3*(2*(R i/2)+1) := by
      apply prod_le_prod'
      intro i _
      omega
    _ = _ := by rw [prod_mul_distrib]; simp
lemma e142L267 {r : ℕ} (R B : Fin r → ℕ)
    (hBR : ∀ i, 2*B i ≤ R i) (z w : Fin r → ℤ)
    (hz : z ∈ symmetricIntegerBox B) (hw : w ∈ symmetricIntegerBox B) :
    z-w ∈ symmetricIntegerBox R := by
  apply (e142L263 R _).mpr
  intro i
  have hz' := (e142L263 B z).mp hz i
  have hw' := (e142L263 B w).mp hw i
  have hBR' : (B i : ℤ)+(B i : ℤ) ≤ (R i : ℤ) := by
    have h : (2 : ℤ)*(B i : ℤ) ≤ (R i : ℤ) := by exact_mod_cast hBR i
    simpa only [two_mul] using h
  exact (abs_sub (z i) (w i)).trans ((add_le_add hz' hw').trans hBR')
lemma e142L428 {G I : Type*}
    [AddCommGroup G] [Fintype G] [DecidableEq G]
    (A : Finset G) (P : Finset I) (F : I → G) :
    (∑ a : G, (P.filter (fun u => a+F u ∈ A)).card) = P.card*A.card := by
  have hc (u : I) : (∑ a : G, if a+F u ∈ A then (1 : ℕ) else 0) = A.card := by
    calc
      _ = ∑ a : G, if a ∈ A then (1 : ℕ) else 0 :=
        Equiv.sum_comp (Equiv.addRight (F u)) (fun a => if a ∈ A then (1 : ℕ) else 0)
      _ = _ := by simp
  simp only [card_filter]
  rw [sum_comm]
  simp only [hc, sum_const, smul_eq_mul]
theorem e142L139 {G I : Type*}
    [AddCommGroup G] [Fintype G] [DecidableEq G]
    (A : Finset G) (P : Finset I) (F : I → G) :
    ∃ a : G, P.card*A.card ≤
      Fintype.card G*(P.filter (fun u => a+F u ∈ A)).card := by
  obtain ⟨a, _ha, hmax⟩ := exists_max_image (univ : Finset G)
    (fun a => (P.filter (fun u => a+F u ∈ A)).card) univ_nonempty
  refine ⟨a, ?_⟩
  calc
    _ = ∑ b : G, (P.filter (fun u => b+F u ∈ A)).card :=
      (e142L428 A P F).symm
    _ ≤ ∑ _b : G, (P.filter (fun u => a+F u ∈ A)).card :=
      sum_le_sum (fun b hb => hmax b hb)
    _ = _ := by simp
theorem e142L5 {G H : Type*}
    [AddCommGroup G] [AddCommGroup H] {r : ℕ}
    (A : Set G) (φ ψ : G → H)
    (hψ : ∀ a ∈ A, ∀ b ∈ A, ψ (a-b) = φ a-φ b)
    (R B : Fin r → ℕ) (hBR : ∀ i, 2*B i ≤ R i)
    (F : (Fin r → ℤ) →+ G) (L : (Fin r → ℤ) →+ H)
    (hL : ∀ z ∈ symmetricIntegerBox R, L z = ψ (F z)) (a : G) :
    ∃ c : H, ∀ z ∈ symmetricIntegerBox B, a+F z ∈ A →
      φ (a+F z) = c+L z := by
  by_cases hex : ∃ w ∈ symmetricIntegerBox B, a+F w ∈ A
  · obtain ⟨w, hw, haw⟩ := hex
    refine ⟨φ (a+F w)-L w, ?_⟩
    intro z hz haz
    have hd := hψ (a+F z) haz (a+F w) haw
    have he : (a+F z)-(a+F w) = F (z-w) := by rw [map_sub]; abel
    rw [he, ← hL (z-w) (e142L267 R B hBR z w hz hw),
      map_sub] at hd
    calc
      _ = (L z-L w)+φ (a+F w) := sub_eq_iff_eq_add.mp hd.symm
      _ = _ := by abel
  · refine ⟨0, ?_⟩
    intro z hz haz
    exact (hex ⟨z, hz, haz⟩).elim
end
section
open Finset Classical
lemma e142L177 {G H : Type*} [AddCommGroup G] [AddCommGroup H]
    [DecidableEq G] (A : Finset G) (hA : A.Nonempty) (φ : G → H)
    (hφ : IsAddFreimanHom 4 (A : Set G) Set.univ φ)
    (a b : G) (ha : a ∈ A) (hb : b ∈ A) :
    fourDifferenceExtension A φ (a-b) = φ a-φ b := by
  obtain ⟨q, hq⟩ := hA
  let p : Fin 4 → G := ![a, q, b, q]
  have hp : ∀ i, p i ∈ A := by intro i; fin_cases i <;> assumption
  have he : fourPointDifference p = a-b := by
    dsimp [fourPointDifference, p]
    abel
  rw [← he, e142L176 A φ hφ p hp]
  dsimp [fourPointDifference, p]
  abel
theorem e142L207 {G H : Type*}
    [AddCommGroup G] [AddCommGroup H] [DecidableEq G]
    {r : ℕ} (R : Fin r → ℕ) (F : (Fin r → ℤ) →+ G)
    (A : Finset G) (hA : A.Nonempty) (φ : G → H)
    (hφ : IsAddFreimanHom 6 (A : Set G) Set.univ φ)
    (hsub : ∀ z ∈ symmetricIntegerBox R, F z ∈ fourDifferenceDomain A) :
    ∃ L : (Fin r → ℤ) →+ H,
      ∀ z ∈ symmetricIntegerBox R, L z = fourDifferenceExtension A φ (F z) := by
  let ψ : (Fin r → ℤ) → H := fun z => fourDifferenceExtension A φ (F z)
  have hzero : ψ 0 = 0 := by
    dsimp [ψ]
    rw [map_zero, e142L178 A hA φ (hφ.mono (by decide))]
  have hadd : ∀ u ∈ symmetricIntegerBox R, ∀ v ∈ symmetricIntegerBox R,
      u+v ∈ symmetricIntegerBox R → ψ (u+v) = ψ u+ψ v := by
    intro u hu v hv huv
    dsimp [ψ]
    rw [map_add]
    exact e142L175 A φ hφ _ _
      (hsub u hu) (hsub v hv) (by rw [← map_add]; exact hsub (u+v) huv)
  exact e142L259 R ψ hzero hadd
theorem e142L206 {G H : Type*}
    [AddCommGroup G] [AddCommGroup H] [DecidableEq G]
    {r : ℕ} (R B : Fin r → ℕ) (hBR : ∀ i, 2*B i ≤ R i)
    (F : (Fin r → ℤ) →+ G) (A : Finset G) (hA : A.Nonempty) (φ : G → H)
    (hφ : IsAddFreimanHom 6 (A : Set G) Set.univ φ)
    (hsub : ∀ z ∈ symmetricIntegerBox R, F z ∈ fourDifferenceDomain A) :
    ∃ L : (Fin r → ℤ) →+ H,
      (∀ z ∈ symmetricIntegerBox R, L z = fourDifferenceExtension A φ (F z)) ∧
      ∀ a : G, ∃ c : H, ∀ z ∈ symmetricIntegerBox B, a+F z ∈ A →
        φ (a+F z) = c+L z := by
  obtain ⟨L, hL⟩ := e142L207 R F A hA φ hφ hsub
  refine ⟨L, hL, ?_⟩
  intro a
  exact e142L5 (A : Set G) φ (fourDifferenceExtension A φ)
    (fun a ha b hb => e142L177 A hA φ (hφ.mono (by decide)) a b ha hb)
    R B hBR F L hL a
theorem e142L214 {G H K : Type*}
    [AddCommGroup G] [Fintype G] [DecidableEq G]
    [AddCommGroup H] [AddCommGroup K] {r : ℕ}
    (R B : Fin r → ℕ) (hBR : ∀ i, 2*B i ≤ R i)
    (F : (Fin r → ℤ) →+ G)
    (hF : Set.InjOn F (symmetricIntegerBox R : Set (Fin r → ℤ)))
    (A : Finset G) (hA : A.Nonempty) (C : Set H) (φ : G → H) (ξ : G → K)
    (hφ : IsAddFreimanIso 6 (A : Set G) C φ)
    (hξ : IsAddFreimanHom 6 (A : Set G) Set.univ ξ)
    (hsub : ∀ z ∈ symmetricIntegerBox R, F z ∈ fourDifferenceDomain A) :
    ∃ (L : (Fin r → ℤ) →+ H) (M : (Fin r → ℤ) →+ K)
      (a : G) (c : H) (b : K) (D : Finset (Fin r → ℤ)),
      Set.InjOn L (symmetricIntegerBox R : Set (Fin r → ℤ)) ∧
      D ⊆ symmetricIntegerBox B ∧ D.Nonempty ∧
      (symmetricIntegerBox B).card*A.card ≤ Fintype.card G*D.card ∧
      ∀ z ∈ D, a+F z ∈ A ∧ φ (a+F z) = c+L z ∧ ξ (a+F z) = b+M z := by
  obtain ⟨L, hproper, hL⟩ :=
    e142L211 R F hF A hA C φ hφ hsub
  obtain ⟨M, _hM, hMaffine⟩ :=
    e142L206 R B hBR F A hA ξ hξ hsub
  obtain ⟨a, hmass⟩ := e142L139 A (symmetricIntegerBox B) F
  obtain ⟨c, hc⟩ := e142L5 (A : Set G) φ (fourDifferenceExtension A φ)
    (fun u hu v hv => e142L177 A hA φ
      ⟨fun _ _ => Set.mem_univ _,
        (hφ.isAddFreimanHom.mono (by decide : 4 ≤ 6)).map_sum_eq_map_sum⟩ u v hu hv)
    R B hBR F L hL a
  obtain ⟨b, hb⟩ := hMaffine a
  let D := (symmetricIntegerBox B).filter (fun z => a+F z ∈ A)
  have hD : D.Nonempty := by
    apply card_pos.mp
    have hpos : 0 < (symmetricIntegerBox B).card*A.card :=
      Nat.mul_pos (e142L433 B).card_pos hA.card_pos
    have hp : 0 < Fintype.card G*D.card := hpos.trans_le hmass
    by_contra h
    have he : D.card = 0 := Nat.eq_zero_of_not_pos h
    rw [he, Nat.mul_zero] at hp
    exact (Nat.lt_irrefl 0) hp
  refine ⟨L, M, a, c, b, D, hproper, filter_subset _ _, hD, hmass, ?_⟩
  intro z hz
  have hzB := (mem_filter.mp hz).1
  have hzA := (mem_filter.mp hz).2
  exact ⟨hzA, hc z hzB hzA, hb z hzB hzA⟩
end
section
open Finset
open scoped Pointwise
open Classical
variable {G H : Type*} [AddCommGroup G] [AddCommGroup H] [DecidableEq G]
def secondDifference (A : Finset G) : Finset G := 2 • A - 2 • A
structure DifferenceWitness (A : Finset G) (x : G) where
  a : G
  b : G
  c : G
  d : G
  ha : a ∈ A
  hb : b ∈ A
  hc : c ∈ A
  hd : d ∈ A
  equation : x = a + b - (c + d)
lemma e142L297 (A : Finset G) (x : G) :
    x ∈ secondDifference A ↔ Nonempty (DifferenceWitness A x) := by
  constructor
  · intro hx
    have hx' : x ∈ (A + A) - (A + A) := by
      simpa only [secondDifference, two_nsmul] using hx
    obtain ⟨u, hu, v, hv, he⟩ := mem_sub.mp hx'
    obtain ⟨a, ha, b, hb, rfl⟩ := mem_add.mp hu
    obtain ⟨c, hc, d, hd, rfl⟩ := mem_add.mp hv
    exact ⟨⟨a, b, c, d, ha, hb, hc, hd, he.symm⟩⟩
  · rintro ⟨w⟩
    have hx : x ∈ (A + A) - (A + A) := mem_sub.mpr
      ⟨w.a + w.b, add_mem_add w.ha w.hb, w.c + w.d,
        add_mem_add w.hc w.hd, w.equation.symm⟩
    simpa only [secondDifference, two_nsmul] using hx
end
section
open Finset
open scoped Pointwise
open Classical
lemma e142L413 {G : Type*} [AddCommGroup G] [DecidableEq G]
    (A : Finset G) : secondDifference A = (A - A) - (A - A) := by
  ext x
  constructor
  · intro hx
    obtain ⟨w⟩ := (e142L297 A x).mp hx
    refine mem_sub.mpr ⟨w.a - w.c, sub_mem_sub w.ha w.hc,
      w.d - w.b, sub_mem_sub w.hd w.hb, ?_⟩
    calc
      w.a - w.c - (w.d - w.b) = w.a + w.b - (w.c + w.d) := by abel
      _ = x := w.equation.symm
  · intro hx
    obtain ⟨u, hu, v, hv, he⟩ := mem_sub.mp hx
    obtain ⟨a, ha, b, hb, rfl⟩ := mem_sub.mp hu
    obtain ⟨c, hc, d, hd, rfl⟩ := mem_sub.mp hv
    apply (e142L297 A x).mpr
    refine ⟨⟨a, d, b, c, ha, hd, hb, hc, ?_⟩⟩
    rw [← he]
    abel
variable {K H : Type*} [Field K] [Fintype K] [AddCommGroup H]
local instance freimanBohrDecidableEq : DecidableEq K := Classical.decEq _
variable {p : ℕ} [Fact p.Prime]
end
section
open Finset Classical
open scoped Pointwise
local instance cyclicModelBoxDecidableEq (m : ℕ) : DecidableEq (ZMod m) :=
  Classical.decEq _
lemma e142L174 {G : Type*}
    [AddCommGroup G] [DecidableEq G] (A : Finset G) :
    fourDifferenceDomain A = secondDifference A := by
  simp only [fourDifferenceDomain, secondDifference, two_nsmul]
theorem e142L112 {m n : ℕ} [NeZero m] [NeZero n]
    (A : Finset (ZMod m)) (hA : A.Nonempty)
    (C : Set (ZMod n)) (φ ξ : ZMod m → ZMod n)
    (hφ : IsAddFreimanIso 6 (A : Set (ZMod m)) C φ)
    (hξ : IsAddFreimanHom 6 (A : Set (ZMod m)) Set.univ ξ)
    (p : ℕ) (hp : 1 ≤ p) (hdyadic : 1 ≤ density A*(4 : ℝ)^p) :
    let q : ℕ := 2*(p+2)
    let sample : ℕ := 4096*p^2*q^2
    ∃ Λ : Finset (AddChar (ZMod m) ℂ),
      Λ.card ≤ ⌈128*(Real.log 2+(sample : ℝ)*Real.log (1/density A))⌉₊ ∧
      ∀ ε : ℝ, 0 < ε → ε ≤ 1/64 →
        2*Real.pi*ε ≤ density A/(8*max 1 (Λ.card : ℝ)) →
      ∃ (R : Fin (Λ.card+1) → ℕ)
        (F : (Fin (Λ.card+1) → ℤ) →+ ZMod m)
        (L M : (Fin (Λ.card+1) → ℤ) →+ ZMod n)
        (a : ZMod m) (c b : ZMod n) (D : Finset (Fin (Λ.card+1) → ℤ)),
        Set.InjOn L (symmetricIntegerBox R : Set (Fin (Λ.card+1) → ℤ)) ∧
        D ⊆ symmetricIntegerBox (fun i => R i/2) ∧ D.Nonempty ∧
        (m : ℝ)*(ε/(4*(((Λ.card+1 : ℕ) : ℝ)^2)))^(Λ.card+1) ≤
          (symmetricIntegerBox R).card ∧
        (symmetricIntegerBox R).card ≤
          3^(Λ.card+1)*(symmetricIntegerBox (fun i => R i/2)).card ∧
        (symmetricIntegerBox (fun i => R i/2)).card*A.card ≤ m*D.card ∧
        ∀ z ∈ D, a+F z ∈ A ∧ φ (a+F z) = c+L z ∧ ξ (a+F z) = b+M z := by
  obtain ⟨Λ, hΛ, hBohr⟩ := e142L229 A hA p hp hdyadic
  refine ⟨Λ, hΛ, ?_⟩
  intro ε hε hε1 hερ
  obtain ⟨R, F, hF, hcard, hFs⟩ := e142L149 Λ ε
    (density A/(8*max 1 (Λ.card : ℝ))) hε hε1 hερ
  have hsub : ∀ z ∈ symmetricIntegerBox R, F z ∈ fourDifferenceDomain A := by
    intro z hz
    rw [e142L174, e142L413]
    exact hBohr (hFs z hz)
  have hhalf (i : Fin (Λ.card+1)) : 2*(R i/2) ≤ R i := by omega
  obtain ⟨L, M, a, c, b, D, hL, hD, hDn, hmass, hlabels⟩ :=
    e142L214 R (fun i => R i/2) hhalf F hF A hA C φ ξ hφ hξ hsub
  refine ⟨R, F, L, M, a, c, b, D, hL, hD, hDn, hcard,
    e142L432 R, ?_, hlabels⟩
  simpa only [ZMod.card] using hmass
end
section
open Classical Module
variable {n r : ℕ} [NeZero n]
lemma e142L103 (f : (Fin r → ℤ) →+ ZMod n)
    (D : Finset (Fin r → ℤ)) (hD : Set.InjOn f (D : Set (Fin r → ℤ))) :
    D.card ≤ Nat.card f.range := by
  letI : Fintype f.range := Fintype.ofFinite _
  let E : ↥D ↪ f.range :=
    { toFun := fun z => ⟨f z.val, ⟨z.val, rfl⟩⟩
      inj' := by
        intro z w he
        apply Subtype.ext
        exact hD z.property w.property (congrArg Subtype.val he) }
  have h := Fintype.card_le_of_injective E E.injective
  simpa only [Fintype.card_coe, Nat.card_eq_fintype_card] using h
theorem e142L109 (f : (Fin r → ℤ) →+ ZMod n)
    (D : Finset (Fin r → ℤ)) (hD : Set.InjOn f (D : Set (Fin r → ℤ)))
    (b : Basis (Fin r) ℤ f.toIntLinearMap.ker) :
    D.card ≤ ((Pi.basisFun ℤ (Fin r)).det (fun i => (b i).val)).natAbs := by
  have he : f.ker.index = ((Pi.basisFun ℤ (Fin r)).det (fun i => (b i).val)).natAbs :=
    AddSubgroup.index_eq_natAbs_det (Pi.basisFun ℤ (Fin r)) f.ker b
  rw [← he, AddSubgroup.index_ker]
  exact e142L103 f D hD
end
section
open Finset
open Classical
variable {r : ℕ}
lemma e142L380 (A : Matrix (Fin r) (Fin r) ℝ)
    (b : Fin r → ℝ) (hb : ∀ i, 0 < b i) (C : ℝ)
    (hA : ∀ i j, |A i j| ≤ C * b i) :
    |A.det| ≤ (r.factorial : ℝ) * C ^ r * ∏ i, b i := by
  let B : Matrix (Fin r) (Fin r) ℝ := fun i j => A i j / b i
  have hB (i j : Fin r) : |B i j| ≤ C := by
    rw [show B i j = A i j / b i by rfl, abs_div, abs_of_pos (hb i)]
    exact (div_le_iff₀ (hb i)).mpr (hA i j)
  have hdet : |B.det| ≤ (r.factorial : ℝ) * C ^ r := by
    have h := Matrix.det_le (abv := AbsoluteValue.abs) hB
    simpa only [AbsoluteValue.abs_apply, Fintype.card_fin, nsmul_eq_mul] using h
  have he : A = Matrix.diagonal b * B := by
    ext i j
    calc
      A i j = b i * B i j := by dsimp only [B]; field_simp [ne_of_gt (hb i)]
      _ = (Matrix.diagonal b * B) i j := by
        convert (Matrix.diagonal_mul b B i j).symm using 1 <;> congr
        all_goals exact Subsingleton.elim _ _
  have hprod : 0 ≤ ∏ i, b i := prod_nonneg (fun i _ => (hb i).le)
  rw [he, Matrix.det_mul, Matrix.det_diagonal, abs_mul, abs_of_nonneg hprod]
  calc
    _ ≤ (∏ i, b i) * ((r.factorial : ℝ) * C ^ r) :=
      mul_le_mul_of_nonneg_left hdet hprod
    _ = _ := by ring
lemma e142L379 (A : Matrix (Fin r) (Fin r) ℝ)
    (b : Fin r → ℝ) (hb : ∀ i, 0 < b i) (C : ℝ) (hC : 1 ≤ C)
    (hA : ∀ i j, |A i j| ≤ C * b i) (z : Fin r → ℝ) (hz : ∀ i, |z i| ≤ b i)
    (i : Fin r) :
    |A.cramer z i| ≤ (r.factorial : ℝ) * C ^ r * ∏ j, b j := by
  rw [Matrix.cramer_apply]
  apply e142L380 _ b hb C
  intro j k
  rw [Matrix.updateCol_apply]
  split_ifs
  · exact (hz j).trans (by simpa only [one_mul] using
      mul_le_mul_of_nonneg_right hC (hb j).le)
  · exact hA j k
theorem e142L378 (A : Matrix (Fin r) (Fin r) ℝ)
    (hdet : A.det ≠ 0) (b : Fin r → ℝ) (hb : ∀ i, 0 < b i)
    (hvolume : (∏ i, b i) ≤ |A.det|) (C : ℝ) (hC : 1 ≤ C)
    (hA : ∀ i j, |A i j| ≤ C * b i) (z : Fin r → ℝ) (hz : ∀ i, |z i| ≤ b i)
    (i : Fin r) :
    |A.cramer z i / A.det| ≤ (r.factorial : ℝ) * C ^ r := by
  have hC0 : 0 ≤ C := (by norm_num : (0 : ℝ) ≤ 1).trans hC
  rw [abs_div]
  apply (div_le_iff₀ (abs_pos.mpr hdet)).mpr
  exact (e142L379 A b hb C hC hA z hz i).trans
    (mul_le_mul_of_nonneg_left hvolume (mul_nonneg (Nat.cast_nonneg _) (pow_nonneg hC0 _)))
end
section
open Finset
open Classical Module
variable {n r : ℕ} [NeZero n]
def kernelRealBasisMatrix (f : (Fin r → ℤ) →+ ZMod n)
    (b : Basis (Fin r) ℤ f.toIntLinearMap.ker) : Matrix (Fin r) (Fin r) ℝ :=
  fun i j => ((b j).val i : ℝ)
lemma e142L277 (f : (Fin r → ℤ) →+ ZMod n)
    (b : Basis (Fin r) ℤ f.toIntLinearMap.ker) :
    (((Pi.basisFun ℤ (Fin r)).det (fun i => (b i).val) : ℤ) : ℝ) =
      (kernelRealBasisMatrix f b).det := by
  rw [Pi.basisFun_det_apply]
  let K : Matrix (Fin r) (Fin r) ℤ := fun i j => (b i).val j
  change ((K.det : ℤ) : ℝ) = (kernelRealBasisMatrix f b).det
  have he : (Int.castRingHom ℝ).mapMatrix K = (kernelRealBasisMatrix f b).transpose := by
    ext i j
    rfl
  calc
    _ = ((Int.castRingHom ℝ).mapMatrix K).det := (Int.castRingHom ℝ).map_det K
    _ = _ := by rw [he, Matrix.det_transpose]
lemma e142L276 (f : (Fin r → ℤ) →+ ZMod n)
    (D : Finset (Fin r → ℤ)) (hD : Set.InjOn f (D : Set (Fin r → ℤ)))
    (b : Basis (Fin r) ℤ f.toIntLinearMap.ker) :
    (D.card : ℝ) ≤ |(kernelRealBasisMatrix f b).det| := by
  have hn := e142L109 f D hD b
  have hc : (D.card : ℝ) ≤
      (((Pi.basisFun ℤ (Fin r)).det (fun i => (b i).val)).natAbs : ℝ) := by
    exact_mod_cast hn
  simpa only [Nat.cast_natAbs, Int.cast_abs, e142L277] using hc
theorem e142L281 (f : (Fin r → ℤ) →+ ZMod n)
    (R : Fin r → ℕ) (hD : Set.InjOn f (symmetricIntegerBox R : Set (Fin r → ℤ)))
    (b : Basis (Fin r) ℤ f.toIntLinearMap.ker) (C : ℝ) (hC : 1 ≤ C)
    (hb : ∀ i j, |((b i).val j : ℝ)| ≤ C * ((R j : ℝ) + 1))
    (z : Fin r → ℤ) (hz : z ∈ symmetricIntegerBox R) (i : Fin r) :
    |(kernelRealBasisMatrix f b).cramer (fun j => (z j : ℝ)) i /
      (kernelRealBasisMatrix f b).det| ≤ (r.factorial : ℝ) * C ^ r := by
  have hcard := e142L276 f (symmetricIntegerBox R) hD b
  have hpos : (0 : ℝ) < (symmetricIntegerBox R).card := by
    exact_mod_cast (card_pos.mpr (e142L433 R))
  have hdet : (kernelRealBasisMatrix f b).det ≠ 0 := abs_pos.mp (hpos.trans_le hcard)
  have hvolume : (∏ j : Fin r, ((R j : ℝ) + 1)) ≤ |(kernelRealBasisMatrix f b).det| :=
    (e142L434 R).trans hcard
  apply e142L378 (kernelRealBasisMatrix f b) hdet
    (fun j => (R j : ℝ) + 1) (fun j => by positivity) hvolume C hC
  · intro j k
    exact hb k j
  · intro j
    have hmem := mem_Icc.mp hz
    have hzInt : |z j| ≤ (R j : ℤ) := abs_le.mpr ⟨hmem.1 j, hmem.2 j⟩
    have hzReal : |(z j : ℝ)| ≤ (R j : ℝ) := by exact_mod_cast hzInt
    exact hzReal.trans (le_add_of_nonneg_right (by norm_num : (0 : ℝ) ≤ 1))
end
section
open Finset
open Classical
variable {r : ℕ}
def realCramerCoordinate (A : Matrix (Fin r) (Fin r) ℝ) (i : Fin r) :
    (Fin r → ℝ) →ₗ[ℝ] ℝ where
  toFun v := A.cramer v i / A.det
  map_add' v w := by
    simp only [map_add, Pi.add_apply, add_div]
  map_smul' c v := by
    simp only [map_smul, Pi.smul_apply, smul_eq_mul, RingHom.id_apply]
    ring
lemma e142L368 (A : Matrix (Fin r) (Fin r) ℝ) (i : Fin r)
    (v : Fin r → ℝ) : realCramerCoordinate A i v = A.cramer v i / A.det := rfl
lemma e142L369 (A : Matrix (Fin r) (Fin r) ℝ)
    (hdet : A.det ≠ 0) (i j : Fin r) :
    realCramerCoordinate A i (fun k => A k j) = if i = j then 1 else 0 := by
  rw [e142L368,
    Matrix.cramer_row_self A (fun k => A k j) j (fun _ => rfl)]
  by_cases h : i = j
  · subst j
    simp [hdet]
  · simp [Pi.single_apply, h, Ne.symm h]
theorem e142L370 (A : Matrix (Fin r) (Fin r) ℝ)
    (hdet : A.det ≠ 0) (v : Fin r → ℝ) :
    (fun j => ∑ i, realCramerCoordinate A i v * A j i) = v := by
  funext j
  have hh := congrFun (Matrix.mulVec_cramer A v) j
  change (∑ i, A j i * A.cramer v i) = A.det * v j at hh
  calc
    (∑ i, realCramerCoordinate A i v * A j i) =
        (∑ i, A j i * A.cramer v i) / A.det := by
      rw [Finset.sum_div]
      apply Finset.sum_congr rfl
      intro i _
      rw [e142L368]
      ring
    _ = v j := by rw [hh]; field_simp [hdet]
end
section
open Finset
open Classical Module
variable {n r : ℕ} [NeZero n]
def integerVectorReal : (Fin r → ℤ) →+ (Fin r → ℝ) where
  toFun z := fun i => (z i : ℝ)
  map_zero' := by ext i; simp
  map_add' z w := by ext i; simp
lemma e142L273 (k : ℤ) (z : Fin r → ℤ) :
    integerVectorReal (k • z) = (k : ℝ) • integerVectorReal z := by
  ext j
  change ((k * z j : ℤ) : ℝ) = (k : ℝ) * (z j : ℝ)
  exact Int.cast_mul _ _
def kernelRealCoordinate (f : (Fin r → ℤ) →+ ZMod n)
    (b : Basis (Fin r) ℤ f.toIntLinearMap.ker) (i : Fin r) :
    (Fin r → ℤ) →+ ℝ :=
  (realCramerCoordinate (kernelRealBasisMatrix f b) i).toAddMonoidHom.comp integerVectorReal
lemma e142L278 (f : (Fin r → ℤ) →+ ZMod n)
    (b : Basis (Fin r) ℤ f.toIntLinearMap.ker)
    (hdet : (kernelRealBasisMatrix f b).det ≠ 0) (i j : Fin r) :
    kernelRealCoordinate f b i (b j).val = if i = j then 1 else 0 :=
  e142L369 (kernelRealBasisMatrix f b) hdet i j
theorem e142L279 (f : (Fin r → ℤ) →+ ZMod n)
    (b : Basis (Fin r) ℤ f.toIntLinearMap.ker)
    (hdet : (kernelRealBasisMatrix f b).det ≠ 0)
    (i : Fin r) (z : f.toIntLinearMap.ker) :
    kernelRealCoordinate f b i z.val = (b.repr z i : ℝ) := by
  have hz : (∑ j, b.repr z j • (b j).val) = z.val := by
    simpa only [map_sum, map_smul, Submodule.subtype_apply] using
      congrArg (f.toIntLinearMap.ker.subtype) (b.sum_repr z)
  have hh := congrArg (kernelRealCoordinate f b i) hz
  rw [map_sum] at hh
  have hterm (j : Fin r) : kernelRealCoordinate f b i (b.repr z j • (b j).val) =
      (b.repr z j : ℝ) * (if i = j then 1 else 0) := by
    change realCramerCoordinate (kernelRealBasisMatrix f b) i
      (integerVectorReal (b.repr z j • (b j).val)) = _
    rw [e142L273, map_smul]
    change (b.repr z j : ℝ) * kernelRealCoordinate f b i (b j).val = _
    rw [e142L278 f b hdet]
  have hs : (∑ j, kernelRealCoordinate f b i (b.repr z j • (b j).val)) = (b.repr z i : ℝ) := by
    simp only [hterm, mul_ite, mul_one, mul_zero, Finset.sum_ite_eq, mem_univ, if_true]
  exact hh.symm.trans hs
def kernelCircleCoordinate (f : (Fin r → ℤ) →+ ZMod n)
    (b : Basis (Fin r) ℤ f.toIntLinearMap.ker) (i : Fin r) :
    (Fin r → ℤ) →+ UnitAddCircle where
  toFun z := (kernelRealCoordinate f b i z : UnitAddCircle)
  map_zero' := by rw [map_zero, AddCircle.coe_zero]
  map_add' z w := by rw [map_add, AddCircle.coe_add]
theorem e142L275 (f : (Fin r → ℤ) →+ ZMod n)
    (b : Basis (Fin r) ℤ f.toIntLinearMap.ker)
    (hdet : (kernelRealBasisMatrix f b).det ≠ 0) (i : Fin r) :
    f.ker ≤ (kernelCircleCoordinate f b i).ker := by
  intro z hz
  change (kernelRealCoordinate f b i z : UnitAddCircle) = 0
  let zk : f.toIntLinearMap.ker := ⟨z, hz⟩
  rw [show kernelRealCoordinate f b i z = (b.repr zk i : ℝ) from
    e142L279 f b hdet i zk]
  apply (AddCircle.coe_eq_zero_iff (1 : ℝ)).mpr
  exact ⟨b.repr zk i, by simp⟩
end
section
open Classical Module
variable {n r : ℕ} [NeZero n]
theorem e142L282 (f : (Fin r → ℤ) →+ ZMod n)
    (b : Basis (Fin r) ℤ f.toIntLinearMap.ker)
    (hdet : (kernelRealBasisMatrix f b).det ≠ 0) (i : Fin r) :
    ∃ c : f.range →+ UnitAddCircle, ∀ z : Fin r → ℤ,
      c (f.rangeRestrict z) = (kernelRealCoordinate f b i z : UnitAddCircle) := by
  let c₀ := kernelCircleCoordinate f b i
  have hk : f.rangeRestrict.ker ≤ c₀.ker := by
    intro z hz
    apply e142L275 f b hdet i
    change f.rangeRestrict z = 0 at hz
    change f z = 0
    exact congrArg Subtype.val hz
  let c : f.range →+ UnitAddCircle :=
    f.rangeRestrict.liftOfSurjective f.rangeRestrict_surjective ⟨c₀, hk⟩
  refine ⟨c, ?_⟩
  intro z
  change c (f.rangeRestrict z) = c₀ z
  simp only [c, AddMonoidHom.liftOfSurjective,
    AddMonoidHom.liftOfRightInverse_comp_apply]
theorem e142L283 (f : (Fin r → ℤ) →+ ZMod n)
    (b : Basis (Fin r) ℤ f.toIntLinearMap.ker)
    (hdet : (kernelRealBasisMatrix f b).det ≠ 0) (i : Fin r) :
    ∃ t : ℝ, t ∈ Set.Ico 0 1 ∧ (∃ k : ℤ, (n : ℝ) * t = k) ∧
      ∀ z : Fin r → ℤ, (kernelRealCoordinate f b i z : UnitAddCircle) =
        ((t * ((f z).val : ℝ) : ℝ) : UnitAddCircle) := by
  obtain ⟨c, hc⟩ := e142L282 f b hdet i
  obtain ⟨t, ht, hnt, hct⟩ := e142L118 f.range c
  exact ⟨t, ht, hnt, fun z => (hc z).symm.trans (hct (f.rangeRestrict z))⟩
end
section
open Finset Module
open Classical
def centeredCircleReal (x : ℝ) : ℝ :=
  ((AddCircle.equivIco (1 : ℝ) (-(1 / 2 : ℝ))) (x : UnitAddCircle)).val
lemma e142L15 (x : ℝ) (hx : |x| ≤ (1 / 64 : ℝ)) :
    centeredCircleReal x = x := by
  have hi : x ∈ Set.Ico (-(1 / 2 : ℝ)) (-(1 / 2 : ℝ) + 1) := by
    have hh := abs_le.mp hx
    constructor <;> linarith only [hh.1, hh.2]
  exact AddCircle.equivIco_coe_of_mem hi
theorem e142L284 {n r : ℕ} [NeZero n]
    (f : (Fin r → ℤ) →+ ZMod n) (R : Fin r → ℕ)
    (hproper : Set.InjOn f (symmetricIntegerBox R : Set (Fin r → ℤ)))
    (b : Basis (Fin r) ℤ f.toIntLinearMap.ker) (C : ℝ) (hC : 1 ≤ C)
    (hb : ∀ i j, |((b i).val j : ℝ)| ≤ C * ((R j : ℝ) + 1))
    (D : Finset (Fin r → ℤ)) (hD : D.Nonempty) (hDbox : D ⊆ symmetricIntegerBox R) :
    let B := (r.factorial : ℝ) * C ^ r
    ∃ (t c : Fin r → ℝ) (S : Finset (Fin r → ℤ)),
      S ⊆ D ∧ S.Nonempty ∧
      D.card ≤ (2 * ⌈32 * B + 1⌉₊ + 1) ^ r * S.card ∧
      (∀ i, t i ∈ Set.Ico 0 1 ∧ ∃ k : ℤ, (n : ℝ) * t i = k) ∧
      (∀ i, |c i| ≤ B + 1 / 64) ∧
      ∀ z ∈ S,
        (∀ i, |centeredCircleReal (t i * ((f z).val : ℝ) - c i)| ≤ 1 / 64) ∧
        ∀ j, (z j : ℝ) = ∑ i,
          (c i + centeredCircleReal (t i * ((f z).val : ℝ) - c i)) * ((b i).val j : ℝ) := by
  let B : ℝ := (r.factorial : ℝ) * C ^ r
  have hboxcard := e142L276 f (symmetricIntegerBox R) hproper b
  have hboxpos : (0 : ℝ) < (symmetricIntegerBox R).card := by
    exact_mod_cast card_pos.mpr (e142L433 R)
  have hdet : (kernelRealBasisMatrix f b).det ≠ 0 := abs_pos.mp (hboxpos.trans_le hboxcard)
  choose t ht hnt he using fun i : Fin r => e142L283 f b hdet i
  have hcoord : ∀ z ∈ D, ∀ i, |kernelRealCoordinate f b i z| ≤ B := by
    intro z hz i
    exact e142L281 f R hproper b C hC hb z (hDbox hz) i
  obtain ⟨c, S, hSD, hSn, hmass, hc, herr⟩ :=
    e142L14 D hD (fun z i => kernelRealCoordinate f b i z) B 32
      (by norm_num) hcoord
  refine ⟨t, c, S, hSD, hSn, hmass, fun i => ⟨ht i, hnt i⟩, ?_, ?_⟩
  · simpa only [show (1 / 2 : ℝ) / 32 = 1 / 64 by norm_num] using hc
  · intro z hz
    have hsmall (i : Fin r) : |kernelRealCoordinate f b i z - c i| ≤ (1 / 64 : ℝ) := by
      simpa only [show (1 / 2 : ℝ) / 32 = 1 / 64 by norm_num] using herr z hz i
    have hres (i : Fin r) : centeredCircleReal (t i * ((f z).val : ℝ) - c i) =
        kernelRealCoordinate f b i z - c i := by
      have hcircle : ((kernelRealCoordinate f b i z - c i : ℝ) : UnitAddCircle) =
          ((t i * ((f z).val : ℝ) - c i : ℝ) : UnitAddCircle) := by
        rw [AddCircle.coe_sub, AddCircle.coe_sub, he i z]
      change ((AddCircle.equivIco (1 : ℝ) (-(1 / 2 : ℝ)))
        ((t i * ((f z).val : ℝ) - c i : ℝ) : UnitAddCircle)).val = _
      rw [← hcircle]
      exact e142L15 _ (hsmall i)
    refine ⟨fun i => by rw [hres]; exact hsmall i, ?_⟩
    intro j
    have hv := congrFun (e142L370 (kernelRealBasisMatrix f b) hdet
      (fun j => (z j : ℝ))) j
    rw [← hv]
    apply Finset.sum_congr rfl
    intro i _
    rw [hres]
    change realCramerCoordinate (kernelRealBasisMatrix f b) i (fun j => (z j : ℝ)) *
      ((b i).val j : ℝ) = _
    congr 1
    change kernelRealCoordinate f b i z = c i + (kernelRealCoordinate f b i z - c i)
    ring
end
section
open Finset
open Classical
variable {n r : ℕ} [NeZero n]
def integerHomRealLift (a : (Fin r → ℤ) →+ ZMod n) :
    (Fin r → ℝ) →ₗ[ℝ] ℝ where
  toFun v := ∑ j, ((a (Pi.single j 1)).val : ℝ) / (n : ℝ) * v j
  map_add' v w := by simp only [Pi.add_apply, mul_add, sum_add_distrib]
  map_smul' c v := by
    simp only [Pi.smul_apply, smul_eq_mul, RingHom.id_apply, Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro j _
    ring
def integerHomCircleRealLift (a : (Fin r → ℤ) →+ ZMod n) :
    (Fin r → ℤ) →+ UnitAddCircle where
  toFun z := (integerHomRealLift a (integerVectorReal z) : UnitAddCircle)
  map_zero' := by rw [map_zero, map_zero, AddCircle.coe_zero]
  map_add' z w := by rw [map_add, map_add, AddCircle.coe_add]
lemma e142L270 (a : (Fin r → ℤ) →+ ZMod n) (j : Fin r) :
    integerHomRealLift a (integerVectorReal (Pi.single j 1)) =
      ((a (Pi.single j 1)).val : ℝ) / n := by
  simp [integerHomRealLift, integerVectorReal, Pi.single_apply]
theorem e142L269 (a : (Fin r → ℤ) →+ ZMod n) (z : Fin r → ℤ) :
    ZMod.toAddCircle (a z) =
      (integerHomRealLift a (integerVectorReal z) : UnitAddCircle) := by
  let c₁ : (Fin r → ℤ) →+ UnitAddCircle := ZMod.toAddCircle.comp a
  let c₂ : (Fin r → ℤ) →+ UnitAddCircle := integerHomCircleRealLift a
  have hb (j : Fin r) : c₁ (Pi.single j 1) = c₂ (Pi.single j 1) := by
    change ZMod.toAddCircle (a (Pi.single j 1)) =
      (integerHomRealLift a (integerVectorReal (Pi.single j 1)) : UnitAddCircle)
    rw [e142L270, ZMod.toAddCircle_apply]
  have hz : (∑ j, z j • (Pi.single j (1 : ℤ) : Fin r → ℤ)) = z := by
    ext j
    simp [Finset.sum_apply, Pi.single_apply]
  change c₁ z = c₂ z
  calc
    c₁ z = c₁ (∑ j, z j • (Pi.single j (1 : ℤ) : Fin r → ℤ)) := congrArg c₁ hz.symm
    _ = ∑ j, z j • c₁ (Pi.single j 1) := by simp only [map_sum, map_zsmul]
    _ = ∑ j, z j • c₂ (Pi.single j 1) := by simp only [hb]
    _ = c₂ (∑ j, z j • (Pi.single j (1 : ℤ) : Fin r → ℤ)) := by
      simp only [map_sum, map_zsmul]
    _ = c₂ z := congrArg c₂ hz
end
section
open Finset
open scoped NNReal
open Classical
lemma e142L311 (x : ℝ) (z : ℤ) :
    nearestIntegerResidual (x+(z : ℝ)) = nearestIntegerResidual x := by
  unfold nearestIntegerResidual
  rw [round_add_intCast]
  push_cast
  ring
end
section
open Finset
open Classical
lemma e142L367 {n : ℕ} [NeZero n]
    (t γ : ℝ) (z : ℤ) (ht : (n : ℝ)*t = z) (x h : ZMod n) :
    nearestIntegerResidual (t*(x+h).val-γ) =
      nearestIntegerResidual ((t*x.val-γ)+t*h.val) := by
  by_cases hs : x.val+h.val < n
  · rw [ZMod.val_add_of_lt hs, Nat.cast_add]
    congr 1
    ring
  · have hsn : n ≤ x.val+h.val := Nat.le_of_not_lt hs
    rw [ZMod.val_add_of_le hsn, Nat.cast_sub hsn, Nat.cast_add]
    have he : t*((x.val : ℝ)+(h.val : ℝ)-(n : ℝ))-γ =
        ((t*x.val-γ)+t*h.val)+((-z : ℤ) : ℝ) := by
      push_cast
      nlinarith only [ht]
    rw [he, e142L311]
lemma e142L62 {n : ℕ} (t c : ℝ) (u h : ZMod n) :
    cyclicBracketCoordinate t c u h =
      nearestIntegerResidual (t*h.val-(t*u.val+c)) := by
  rw [cyclicBracketCoordinate, e142L16]
  congr 1
  ring
end
section
open Finset Classical Module
lemma e142L63 {n : ℕ} [NeZero n]
    (t c : ℝ) (z : ℤ) (ht : (n : ℝ)*t = z) (u h : ZMod n) :
    cyclicBracketCoordinate t c u (u+h) = centeredCircleReal (t*h.val-c) := by
  change cyclicBracketCoordinate t c u (u+h) = centeredUnitRepresentative (t*h.val-c)
  rw [e142L62, e142L16,
    e142L367 t (t*u.val+c) z ht]
  congr 1
  ring
theorem e142L105 {n r : ℕ} [NeZero n]
    (L M : (Fin r → ℤ) →+ ZMod n) (R : Fin r → ℕ)
    (hproper : Set.InjOn L (symmetricIntegerBox R : Set (Fin r → ℤ)))
    (b : Basis (Fin r) ℤ L.toIntLinearMap.ker)
    (C : ℝ) (hC : 1 ≤ C)
    (hb : ∀ i j, |((b i).val j : ℝ)| ≤ C*((R j : ℝ)+1))
    (D : Finset (Fin r → ℤ)) (hD : D.Nonempty) (hDbox : D ⊆ symmetricIntegerBox R)
    (u v : ZMod n) :
    ∃ (t c β : Fin r → ℝ) (a : ℝ) (S : Finset (Fin r → ℤ)),
      S ⊆ D ∧ S.Nonempty ∧
      D.card ≤ (2*⌈32*((r.factorial : ℝ)*C^r)+1⌉₊+1)^r*S.card ∧
      (∀ i, t i ∈ Set.Ico 0 1 ∧ ∃ k : ℤ, (n : ℝ)*t i = k) ∧
      (∀ i, |c i| ≤ (r.factorial : ℝ)*C^r+1/64) ∧
      ∀ z ∈ S,
        (∀ i, |cyclicBracketCoordinate (t i) (c i) u (u+L z)| ≤ 1/64) ∧
        ∀ x : ZMod n, (AddChar.zmodAddEquiv (v+M z)) x =
          scalarComplexPhase ((x.val : ℝ)*
            (a+∑ i, cyclicBracketCoordinate (t i) (c i) u (u+L z)*β i)) := by
  obtain ⟨t, c, S, hSD, hSn, hmass, ht, hc, hchart⟩ :=
    e142L284 L R hproper b C hC hb D hD hDbox
  let β : Fin r → ℝ := fun i =>
    integerHomRealLift M (integerVectorReal (b i).val)
  let a : ℝ := (v.val : ℝ)/n+∑ i, c i*β i
  refine ⟨t, c, β, a, S, hSD, hSn, hmass, ht, hc, ?_⟩
  intro z hz
  have hcoord (i : Fin r) : cyclicBracketCoordinate (t i) (c i) u (u+L z) =
      centeredCircleReal (t i*((L z).val : ℝ)-c i) := by
    obtain ⟨k, hk⟩ := (ht i).2
    exact e142L63 (t i) (c i) k hk u (L z)
  refine ⟨fun i => by rw [hcoord]; exact (hchart z hz).1 i, ?_⟩
  have hvec : integerVectorReal z =
      ∑ i, (c i+centeredCircleReal (t i*((L z).val : ℝ)-c i)) •
        integerVectorReal (b i).val := by
    ext j
    simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul]
    exact (hchart z hz).2 j
  have hreal : integerHomRealLift M (integerVectorReal z) =
      ∑ i, (c i+cyclicBracketCoordinate (t i) (c i) u (u+L z))*β i := by
    rw [hvec, map_sum]
    simp only [map_smul, smul_eq_mul, β, hcoord]
  have ha : (v.val : ℝ)/n+integerHomRealLift M (integerVectorReal z) =
      a+∑ i, cyclicBracketCoordinate (t i) (c i) u (u+L z)*β i := by
    rw [hreal]
    dsimp [a]
    simp only [add_mul, sum_add_distrib, add_assoc]
  have hcircle : ZMod.toAddCircle (v+M z) =
      ((a+∑ i, cyclicBracketCoordinate (t i) (c i) u (u+L z)*β i : ℝ) : UnitAddCircle) := by
    rw [map_add, e142L269 M z, ZMod.toAddCircle_apply, ← AddCircle.coe_add, ha]
  intro x
  have hcircle' : ((((v+M z).val : ℝ)/n : ℝ) : UnitAddCircle) =
      ((a+∑ i, cyclicBracketCoordinate (t i) (c i) u (u+L z)*β i : ℝ) : UnitAddCircle) := by
    simpa only [ZMod.toAddCircle_apply] using hcircle
  have hscaled := congrArg (fun w : UnitAddCircle => (x.val : ℤ) • w) hcircle'
  rw [e142L452]
  apply e142L403
  simpa only [← AddCircle.coe_zsmul, zsmul_eq_mul, Int.cast_natCast, mul_comm] using hscaled
end
section
open Finset Classical Module
open scoped ComplexConjugate
theorem e142L98 {n r : ℕ} [NeZero n]
    (f : ZMod n → ℂ) (hf : ∀ x, ‖f x‖ ≤ 1)
    (L M : (Fin r → ℤ) →+ ZMod n) (R : Fin r → ℕ)
    (hproper : Set.InjOn L (symmetricIntegerBox R : Set (Fin r → ℤ)))
    (b : Basis (Fin r) ℤ L.toIntLinearMap.ker)
    (C : ℝ) (hC : 1 ≤ C)
    (hb : ∀ i j, |((b i).val j : ℝ)| ≤ C*((R j : ℝ)+1))
    (D : Finset (Fin r → ℤ)) (hD : D.Nonempty) (hDbox : D ⊆ symmetricIntegerBox R)
    (u v : ZMod n) (α : ℝ)
    (hcoeff : ∀ z ∈ D, α ≤ Complex.normSq
      (fourierCoeff (complexForwardDerivative f (u+L z)) (AddChar.zmodAddEquiv (v+M z)))) :
    ∃ (t c β : Fin r → ℝ) (a : ℝ) (S : Finset (ZMod n)),
      S.Nonempty ∧
      D.card ≤ (2*⌈32*((r.factorial : ℝ)*C^r)+1⌉₊+1)^r*S.card ∧
      (∀ i, t i ∈ Set.Ico 0 1 ∧ ∃ k : ℤ, (n : ℝ)*t i = k) ∧
      (∀ i, |c i| ≤ (r.factorial : ℝ)*C^r+1/64) ∧
      ∀ h ∈ S,
        (∀ i, |cyclicBracketCoordinate (t i) (c i) u h| ≤ 1/64) ∧
        α ≤ ‖𝔼 x : ZMod n, f x*star (f (x+h))*
          star (scalarComplexPhase ((x.val : ℝ)*
            (a+∑ i, cyclicBracketCoordinate (t i) (c i) u h*β i)))‖ := by
  obtain ⟨t, c, β, a, E, hED, hEn, hmass, ht, hc, hchart⟩ :=
    e142L105 L M R hproper b C hC hb D hD hDbox u v
  let P : (Fin r → ℤ) → ZMod n := fun z => u+L z
  let S := E.image P
  have hPinj : Set.InjOn P (E : Set (Fin r → ℤ)) := by
    intro z hz w hw he
    apply hproper (hDbox (hED hz)) (hDbox (hED hw))
    exact add_left_cancel he
  have hScard : S.card = E.card := card_image_of_injOn hPinj
  refine ⟨t, c, β, a, S, hEn.image P, ?_, ht, hc, ?_⟩
  · rw [hScard]
    exact hmass
  · intro h hh
    obtain ⟨z, hz, rfl⟩ := mem_image.mp hh
    refine ⟨(hchart z hz).1, ?_⟩
    let q := fourierCoeff (complexForwardDerivative f (u+L z))
      (AddChar.zmodAddEquiv (v+M z))
    have hq : ‖q‖ ≤ 1 := e142L194 _
      (e142L42 f hf (u+L z)) _
    have hsq : Complex.normSq q ≤ ‖q‖ := by
      rw [Complex.normSq_eq_norm_sq]
      nlinarith only [hq, norm_nonneg q]
    have hqe : q = 𝔼 x : ZMod n, f x*star (f (x+(u+L z)))*
        star (scalarComplexPhase ((x.val : ℝ)*
          (a+∑ i, cyclicBracketCoordinate (t i) (c i) u (u+L z)*β i))) := by
      unfold q fourierCoeff
      apply expect_congr rfl
      intro x _
      rw [(hchart z hz).2 x]
      unfold complexForwardDerivative
      simp only [starRingEnd_apply]
      ring
    have hα : α ≤ ‖q‖ := (hcoeff z (hED hz)).trans hsq
    simpa only [P, hqe] using hα
end
section
open Finset Classical Module
theorem e142L111 {m n : ℕ} [NeZero m] [NeZero n]
    (f : ZMod n → ℂ) (hf : ∀ x, ‖f x‖ ≤ 1)
    (A : Finset (ZMod m)) (hA : A.Nonempty) (Cphys : Set (ZMod n))
    (φ ξ : ZMod m → ZMod n)
    (hφ : IsAddFreimanIso 6 (A : Set (ZMod m)) Cphys φ)
    (hξ : IsAddFreimanHom 6 (A : Set (ZMod m)) Set.univ ξ)
    (α : ℝ) (hcoeff : ∀ x ∈ A, α ≤ Complex.normSq
      (fourierCoeff (complexForwardDerivative f (φ x)) (AddChar.zmodAddEquiv (ξ x))))
    (hbasis : ∀ (r : ℕ) (L : (Fin r → ℤ) →+ ZMod n) (R : Fin r → ℕ),
      Set.InjOn L (symmetricIntegerBox R : Set (Fin r → ℤ)) →
      ∃ b : Basis (Fin r) ℤ L.toIntLinearMap.ker, ∀ i j,
        |((b i).val j : ℝ)| ≤
          ((r : ℝ)*(2 : ℝ)^(r^2+2*r)/((symmetricIntegerBox R).card/(n : ℝ)))*
            ((R j : ℝ)+1))
    (p : ℕ) (hp : 1 ≤ p) (hdyadic : 1 ≤ density A*(4 : ℝ)^p) :
    let q : ℕ := 2*(p+2)
    let sample : ℕ := 4096*p^2*q^2
    ∃ Λ : Finset (AddChar (ZMod m) ℂ),
      Λ.card ≤ ⌈128*(Real.log 2+(sample : ℝ)*Real.log (1/density A))⌉₊ ∧
      ∀ ε : ℝ, 0 < ε → ε ≤ 1/64 →
        2*Real.pi*ε ≤ density A/(8*max 1 (Λ.card : ℝ)) →
      let d := Λ.card+1
      let γ := (ε/(4*((d : ℝ)^2)))^d
      let τ := (A.card/(n : ℝ))*γ
      let C := (d : ℝ)*(2 : ℝ)^(d^2+2*d)/τ
      let Q := (2*⌈32*((d.factorial : ℝ)*C^d)+1⌉₊+1)^d
      ∃ (t c β : Fin d → ℝ) (a : ℝ) (u : ZMod n) (S : Finset (ZMod n)),
        S.Nonempty ∧ τ ≤ (3 : ℝ)^d*(Q : ℝ)*(S.card/(n : ℝ)) ∧
        (∀ i, t i ∈ Set.Ico 0 1 ∧ ∃ k : ℤ, (n : ℝ)*t i = k) ∧
        (∀ i, |c i| ≤ (d.factorial : ℝ)*C^d+1/64) ∧
        ∀ h ∈ S,
          (∀ i, |cyclicBracketCoordinate (t i) (c i) u h| ≤ 1/64) ∧
          α ≤ ‖𝔼 x : ZMod n, f x*star (f (x+h))*
            star (scalarComplexPhase ((x.val : ℝ)*
              (a+∑ i, cyclicBracketCoordinate (t i) (c i) u h*β i)))‖ := by
  obtain ⟨Λ, hΛ, hboxes⟩ := e142L112 A hA Cphys φ ξ hφ hξ p hp hdyadic
  refine ⟨Λ, hΛ, ?_⟩
  intro ε hε hε1 hερ
  let d := Λ.card+1
  let γ := (ε/(4*((d : ℝ)^2)))^d
  let τ := (A.card/(n : ℝ))*γ
  let C := (d : ℝ)*(2 : ℝ)^(d^2+2*d)/τ
  let Q := (2*⌈32*((d.factorial : ℝ)*C^d)+1⌉₊+1)^d
  obtain ⟨R, F, L, M, a₀, u, v, D, hL, hD, hDn, hfull, hhalf, hmass, hlabels⟩ :=
    hboxes ε hε hε1 hερ
  have hn : (0 : ℝ) < n := by exact_mod_cast NeZero.pos n
  have hm : (0 : ℝ) < m := by exact_mod_cast NeZero.pos m
  have hd : 1 ≤ d := by dsimp [d]; omega
  have hγ : 0 < γ := by dsimp [γ, d]; positivity
  have hτ : 0 < τ := by
    dsimp [τ]
    exact mul_pos (div_pos (by exact_mod_cast hA.card_pos) hn) hγ
  have hAM : (A.card : ℝ) ≤ m := by exact_mod_cast (show A.card ≤ m by
    simpa only [ZMod.card] using card_le_univ A)
  have hθ := e142L349 R L hL
  have hτθ : τ ≤ ((symmetricIntegerBox R).card : ℝ)/n :=
    e142L300 n m A.card (symmetricIntegerBox R).card γ
      hn hγ.le hAM hfull
  have hC : 1 ≤ C := (e142L280 d hd τ hτ (hτθ.trans hθ.2)).1
  obtain ⟨b, hb⟩ := hbasis d L R hL
  have hCmono : (d : ℝ)*(2 : ℝ)^(d^2+2*d)/
      ((symmetricIntegerBox R).card/(n : ℝ)) ≤ C := by
    apply (div_le_div_iff₀ hθ.1 hτ).mpr
    exact mul_le_mul_of_nonneg_left hτθ (by positivity)
  have hb' (i j : Fin d) : |((b i).val j : ℝ)| ≤ C*((R j : ℝ)+1) :=
    (hb i j).trans (mul_le_mul_of_nonneg_right hCmono (by positivity))
  have hDbox : D ⊆ symmetricIntegerBox R := by
    intro z hz
    apply (e142L263 R z).mpr
    intro i
    have hi := (e142L263 (fun i => R i/2) z).mp (hD hz) i
    exact hi.trans (by exact_mod_cast Nat.div_le_self (R i) 2)
  have hcoeffD : ∀ z ∈ D, α ≤ Complex.normSq
      (fourierCoeff (complexForwardDerivative f (u+L z)) (AddChar.zmodAddEquiv (v+M z))) := by
    intro z hz
    have hl := hlabels z hz
    have h := hcoeff (a₀+F z) hl.1
    simpa only [hl.2.1, hl.2.2] using h
  obtain ⟨t, c, β, a, S, hSn, hpart, ht, hc, hder⟩ :=
    e142L98 f hf L M R hL b C hC hb' D hDn hDbox u v α hcoeffD
  refine ⟨t, c, β, a, u, S, hSn, ?_, ht, hc, hder⟩
  have hmass' : (A.card : ℝ)*γ ≤ (3 : ℝ)^d*(Q : ℝ)*S.card := by
    exact e142L299 m A.card (symmetricIntegerBox R).card
      (symmetricIntegerBox (fun i => R i/2)).card D.card S.card γ ((3 : ℝ)^d) Q
      hm (Nat.cast_nonneg _) (by positivity) hfull
      (by exact_mod_cast hhalf) (by exact_mod_cast hmass) (by exact_mod_cast hpart)
  calc
    τ = ((A.card : ℝ)*γ)/n := by dsimp [τ]; ring
    _ ≤ ((3 : ℝ)^d*(Q : ℝ)*S.card)/n := div_le_div_of_nonneg_right hmass' hn.le
    _ = _ := by ring
end
section
lemma e142L125 (t r s u R : ℝ) (ht : 1 / 2 ≤ t)
    (hr0 : 0 ≤ r) (hs0 : 0 ≤ s) (hu0 : 0 ≤ u)
    (hr : r ≤ 16384 * t) (hs : s ≤ 16384 * t) (hu : u ≤ 16384 * t)
    (hR : R ≤ 2 + 128 * (1 + 4096 * r ^ 2 * s ^ 2 * u)) :
    R ≤ (2 : ℝ) ^ 100 * t ^ 5 := by
  have ht0 : 0 ≤ t := by linarith only [ht]
  have hb : 0 ≤ 16384 * t := by positivity
  have hr2 := pow_le_pow_left₀ hr0 hr 2
  have hs2 := pow_le_pow_left₀ hs0 hs 2
  have hpair : r ^ 2 * s ^ 2 ≤ (16384 * t) ^ 2 * (16384 * t) ^ 2 :=
    mul_le_mul hr2 hs2 (sq_nonneg _) (sq_nonneg _)
  have hprod : r ^ 2 * s ^ 2 * u ≤ (16384 * t) ^ 5 := by
    calc
      _ ≤ ((16384 * t) ^ 2 * (16384 * t) ^ 2) * (16384 * t) :=
        mul_le_mul hpair hu hu0 (mul_nonneg (sq_nonneg _) (sq_nonneg _))
      _ = _ := by ring
  have hR' : R ≤ 130 + (2 : ℝ) ^ 89 * t ^ 5 := by
    calc
      _ ≤ 2 + 128 * (1 + 4096 * r ^ 2 * s ^ 2 * u) := hR
      _ ≤ 2 + 128 * (1 + 4096 * (16384 * t) ^ 5) := by
        have h := mul_le_mul_of_nonneg_left hprod (by norm_num : (0 : ℝ) ≤ 4096)
        nlinarith only [h]
      _ = _ := by rw [mul_pow]; norm_num <;> ring
  have ht5 : (1 / 32 : ℝ) ≤ t ^ 5 := by
    have h := pow_le_pow_left₀ (by norm_num : (0 : ℝ) ≤ 1 / 2) ht 5
    norm_num at h
    exact h
  have hc : (130 : ℝ) ≤ 8192 * t ^ 5 := by linarith only [ht5]
  calc
    _ ≤ 130 + (2 : ℝ) ^ 89 * t ^ 5 := hR'
    _ ≤ 8192 * t ^ 5 + (2 : ℝ) ^ 89 * t ^ 5 := add_le_add hc le_rfl
    _ = (8192 + (2 : ℝ) ^ 89) * t ^ 5 := by ring
    _ ≤ _ := mul_le_mul_of_nonneg_right (by norm_num) (pow_nonneg ht0 _)
end
section
lemma e142L99 (P u : ℝ) (r d : ℕ) (hP : 1 ≤ P)
    (hu : 0 ≤ u) (huP : u ≤ P) (hr : (r : ℝ) ≤ P+2)
    (hs : ((r+2 : ℕ) : ℝ) ≤ P+4)
    (hd : d ≤ ⌈128*(Real.log 2+
      ((4096*r^2*(2*(r+2))^2 : ℕ) : ℝ)*u)⌉₊) :
    max 1 (d : ℝ) ≤ (2 : ℝ)^100*P^5 := by
  let Q : ℝ := 128*(Real.log 2+4096*(r : ℝ)^2*(2*((r+2 : ℕ) : ℝ))^2*u)
  have hQ : 0 ≤ Q := by
    have hl : 0 ≤ Real.log 2 := Real.log_nonneg (by norm_num)
    dsimp [Q]
    positivity
  have hd' : d ≤ ⌈Q⌉₊ := by
    simpa only [Q, Nat.cast_mul, Nat.cast_pow, Nat.cast_ofNat] using hd
  have hcast : (d : ℝ) ≤ Q+1 :=
    (show (d : ℝ) ≤ (⌈Q⌉₊ : ℝ) by exact_mod_cast hd').trans
      (Nat.ceil_lt_add_one hQ).le
  have hlog2 : Real.log 2 ≤ 1 := by
    have h := Real.log_le_sub_one_of_pos (by norm_num : (0 : ℝ) < 2)
    norm_num at h
    exact h
  have hprod : 0 ≤ 4096*(r : ℝ)^2*(2*((r+2 : ℕ) : ℝ))^2*u := by positivity
  have hpre : max 1 (d : ℝ) ≤
      2+128*(1+4096*(r : ℝ)^2*(2*((r+2 : ℕ) : ℝ))^2*u) := by
    apply max_le
    · nlinarith only [hprod]
    · dsimp [Q] at hcast
      nlinarith only [hcast, hlog2]
  apply e142L125 P (r : ℝ) (2*((r+2 : ℕ) : ℝ)) u _
    (by linarith only [hP]) (Nat.cast_nonneg _) (by positivity) hu
    (by linarith only [hr, hP]) (by linarith only [hs, hP])
    (by linarith only [huP, hP]) hpre
lemma e142L115 (a R P : ℝ) (d : ℕ)
    (ha : 0 < a) (ha1 : a ≤ 1) (hR : 1 ≤ R)
    (hRd : R ≤ (d : ℝ)) (hlog : Real.log (1/a) ≤ P) :
    let ε := a/(512*R)
    let γ := (ε/(4*(d : ℝ)^2))^d
    0 < γ ∧ γ ≤ 1 ∧
      Real.log (1/γ) ≤ (d : ℝ)*(P+3*(d : ℝ)+11) := by
  have hd : (1 : ℝ) ≤ d := hR.trans hRd
  have hdp : (0 : ℝ) < d := lt_of_lt_of_le (by norm_num) hd
  have hRp : 0 < R := lt_of_lt_of_le (by norm_num) hR
  let ε := a/(512*R)
  let base := ε/(4*(d : ℝ)^2)
  have hb : 0 < base := by dsimp [base, ε]; positivity
  have hε : ε ≤ 1 := by
    apply (div_le_one (by positivity : (0 : ℝ) < 512*R)).mpr
    linarith only [ha1, hR]
  have hb1 : base ≤ 1 := by
    apply (div_le_one (by positivity : (0 : ℝ) < 4*(d : ℝ)^2)).mpr
    have hd2 : (1 : ℝ) ≤ (d : ℝ)^2 := one_le_pow₀ hd
    linarith only [hε, hd2]
  have he : 1/base = 2048*R*(d : ℝ)^2*(1/a) := by
    dsimp [base, ε]
    field_simp
    <;> ring
  have hlog2 : Real.log 2 ≤ 1 := by
    have h := Real.log_le_sub_one_of_pos (by norm_num : (0 : ℝ) < 2)
    norm_num at h
    exact h
  have hc : Real.log 2048 ≤ 11 := by
    rw [show (2048 : ℝ) = 2^11 by norm_num, Real.log_pow]
    norm_num
    linarith only [hlog2]
  have hlR : Real.log R ≤ (d : ℝ) := (Real.log_le_self hRp.le).trans hRd
  have hld : Real.log (d : ℝ) ≤ (d : ℝ) := Real.log_le_self hdp.le
  have hbase : Real.log (1/base) ≤ P+3*(d : ℝ)+11 := by
    rw [he, Real.log_mul (by positivity) (by positivity),
      Real.log_mul (by positivity) (by positivity),
      Real.log_mul (by norm_num) hRp.ne', Real.log_pow]
    norm_num
    simp only [one_div, Real.log_inv] at hlog
    linarith only [hc, hlR, hld, hlog]
  refine ⟨pow_pos hb _, pow_le_one₀ hb.le hb1, ?_⟩
  change Real.log (1/base^d) ≤ _
  have heq : Real.log (1/base^d) = (d : ℝ)*Real.log (1/base) := by
    simp only [one_div, Real.log_inv, Real.log_pow]
    ring
  rw [heq]
  exact mul_le_mul_of_nonneg_left hbase hdp.le
lemma e142L348 (a b P Q : ℝ) (ha : 0 < a) (hb : 0 < b)
    (hP : Real.log (1/a) ≤ P) (hQ : Real.log (1/b) ≤ Q) :
    Real.log (1/(a*b)) ≤ P+Q := by
  rw [one_div, Real.log_inv, Real.log_mul ha.ne' hb.ne']
  simp only [one_div, Real.log_inv] at hP hQ
  linarith only [hP, hQ]
lemma e142L24 (τ s Q T X : ℝ) (d : ℕ)
    (hτ : 0 < τ) (hs : 0 ≤ s) (hT : Real.log (1/τ) ≤ T)
    (hQ : Q ≤ Real.exp X) (hmass : τ ≤ (3 : ℝ)^d*Q*s) :
    Real.exp (-(T+3*(d : ℝ)+X)) ≤ s := by
  have hl : -T ≤ Real.log τ := by
    rw [one_div, Real.log_inv] at hT
    linarith only [hT]
  have hlo : Real.exp (-T) ≤ τ := by
    simpa only [Real.exp_log hτ] using Real.exp_le_exp.mpr hl
  have h3 : (3 : ℝ) ≤ Real.exp 3 := by
    have h := Real.add_one_le_exp (3 : ℝ)
    linarith only [h]
  have hp : (3 : ℝ)^d ≤ Real.exp (3*(d : ℝ)) := by
    simpa only [Real.exp_nat_mul, mul_comm] using
      pow_le_pow_left₀ (by norm_num : (0 : ℝ) ≤ 3) h3 d
  have hupper : τ ≤ Real.exp (3*(d : ℝ)+X)*s := by
    calc
      τ ≤ (3 : ℝ)^d*Q*s := hmass
      _ ≤ (3 : ℝ)^d*Real.exp X*s := mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_left hQ (by positivity)) hs
      _ ≤ Real.exp (3*(d : ℝ))*Real.exp X*s := mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_right hp (Real.exp_nonneg _)) hs
      _ = _ := by rw [Real.exp_add]
  have h : Real.exp (-T)/Real.exp (3*(d : ℝ)+X) ≤ s :=
    (div_le_iff₀ (Real.exp_pos (3*(d : ℝ)+X))).mpr
    (by simpa only [mul_comm] using hlo.trans hupper)
  have he : Real.exp (-T)/Real.exp (3*(d : ℝ)+X) =
      Real.exp (-(T+3*(d : ℝ)+X)) := by
    rw [← Real.exp_sub]
    congr 1
    ring
  exact he ▸ h
end
section
lemma e142L96 (P D R : ℝ) (hP : 1 ≤ P)
    (hR : 1 ≤ R) (hPR : P ≤ R) (hD : 0 ≤ D) (hDR : D ≤ R) :
    let T := P+D*(P+3*D+11)
    let H := D^2+2*D+T
    let X := R^2+R*H
    0 ≤ T ∧ 0 ≤ H ∧ 0 ≤ X ∧ T ≤ 16*R^2 ∧ H ≤ 20*R^2 ∧
      X ≤ 21*R^3 ∧ R*(68+X) ≤ 89*R^4 ∧
      T+3*D+R*(68+X) ≤ 108*R^4 ∧ X+1 ≤ 128*R^4 ∧ D ≤ 128*R^4 := by
  let T := P+D*(P+3*D+11)
  let H := D^2+2*D+T
  let X := R^2+R*H
  have hR0 : 0 ≤ R := by linarith only [hR]
  have hR2 : R ≤ R^2 := by nlinarith only [hR, hR0]
  have hR23 : R^2 ≤ R^3 := by
    have h := mul_le_mul_of_nonneg_left hR (sq_nonneg R)
    nlinarith only [h]
  have hR34 : R^3 ≤ R^4 := by
    have h := mul_le_mul_of_nonneg_left hR (pow_nonneg hR0 3)
    nlinarith only [h]
  have hR24 := hR23.trans hR34
  have hone : (1 : ℝ) ≤ R^3 := hR.trans (hR2.trans hR23)
  have hT0 : 0 ≤ T := by dsimp [T]; positivity
  have hH0 : 0 ≤ H := by dsimp [H]; positivity
  have hX0 : 0 ≤ X := by dsimp [X]; positivity
  have hinner : P+3*D+11 ≤ 15*R := by linarith only [hPR,hDR,hR]
  have hT : T ≤ 16*R^2 := by
    have hmul := mul_le_mul hDR hinner (by positivity : 0 ≤ P+3*D+11) hR0
    dsimp [T]
    nlinarith only [hmul,hPR,hR2]
  have hD2 := pow_le_pow_left₀ hD hDR 2
  have hH : H ≤ 20*R^2 := by
    dsimp [H]
    nlinarith only [hD2,hDR,hR2,hT,sq_nonneg R]
  have hX : X ≤ 21*R^3 := by
    have hmul := mul_le_mul_of_nonneg_left hH hR0
    dsimp [X]
    nlinarith only [hmul,hR23]
  have hpart : R*(68+X) ≤ 89*R^4 := by
    have hinside : 68+X ≤ 89*R^3 := by linarith only [hone,hX]
    have hmul := mul_le_mul_of_nonneg_left hinside hR0
    nlinarith only [hmul]
  refine ⟨hT0,hH0,hX0,hT,hH,hX,hpart,?_,?_,?_⟩
  · linarith only [hT,hDR,hR2,hR24,hpart]
  · have h14 : (1 : ℝ) ≤ R^4 := hone.trans hR34
    linarith only [hX,hR34,h14]
  · linarith only [hDR,hR2,hR24,pow_nonneg hR0 4]
lemma e142L97 (P : ℝ) (hP : 1 ≤ P) :
    let R := (2 : ℝ)^101*P^5
    1 ≤ R ∧ P ≤ R ∧ 128*R^4 ≤ (2 : ℝ)^420*P^20 := by
  have hP0 : 0 ≤ P := by linarith only [hP]
  have h15 : (1 : ℝ) ≤ P^5 := one_le_pow₀ hP
  have hP4 : (1 : ℝ) ≤ P^4 := one_le_pow₀ hP
  have hP5 : P ≤ P^5 := by
    have h := mul_le_mul_of_nonneg_left hP4 hP0
    nlinarith only [h]
  refine ⟨?_,?_,?_⟩
  · have h := mul_le_mul_of_nonneg_left h15 (by norm_num : (0 : ℝ) ≤ 2^101)
    norm_num at h ⊢
    linarith only [h]
  · calc
      P ≤ P^5 := hP5
      _ ≤ (2 : ℝ)^101*P^5 := by
        simpa only [one_mul] using mul_le_mul_of_nonneg_right
          (by norm_num : (1 : ℝ) ≤ 2^101) (pow_nonneg hP0 5)
  · calc
      128*((2 : ℝ)^101*P^5)^4 = (2 : ℝ)^411*P^20 := by
        rw [mul_pow, ← pow_mul, ← pow_mul,
          show (128 : ℝ) = 2^7 by norm_num, ← mul_assoc, ← pow_add]
      _ ≤ _ := mul_le_mul_of_nonneg_right
        (pow_le_pow_right₀ (by norm_num : (1 : ℝ) ≤ 2) (by decide : 411 ≤ 420))
        (pow_nonneg hP0 20)
lemma e142L153 (B X : ℝ) (hX : 0 ≤ X) (hB : B ≤ Real.exp X) :
    B+(1/64 : ℝ) ≤ Real.exp (X+1) := by
  have h1 : (1 : ℝ) ≤ Real.exp X := Real.one_le_exp_iff.mpr hX
  have h2 : (2 : ℝ) ≤ Real.exp 1 := by
    have h := Real.add_one_le_exp (1 : ℝ)
    norm_num at h
    exact h
  rw [Real.exp_add]
  have hmul := mul_le_mul_of_nonneg_left h2 (Real.exp_nonneg X)
  linarith only [hB,h1,hmul]
end
section
open Finset Classical Module
open scoped Pointwise
lemma e142L61 (p y : ℝ) (hy : 8*p+1 ≤ y) :
    Real.exp (-y) ≤ Real.exp (-p)^8/2 := by
  have hlog2 : Real.log 2 ≤ 1 := by
    have h := Real.log_le_sub_one_of_pos (by norm_num : (0 : ℝ) < 2)
    norm_num at h
    exact h
  have h : -y ≤ -8*p-Real.log 2 := by linarith only [hy,hlog2]
  have he : Real.exp (-p)^8 = Real.exp (-8*p) := by
    rw [← Real.exp_nat_mul]
    congr 1
    ring
  rw [he]
  simpa only [Real.exp_sub,Real.exp_log (by norm_num : (0 : ℝ) < 2)] using
    Real.exp_le_exp.mpr h
theorem e142L33 {n : ℕ} [NeZero n]
    (f : ZMod n → ℂ) (hf : ∀ x, ‖f x‖ ≤ 1) (p : ℝ) (hp : 0 ≤ p)
    (hE : Real.exp (-p)^8 ≤ complexCubicEnergy f)
    (hmodel : ∀ U : Finset (Fin 2 → ℤ), U.Nonempty →
      ∃ (m : ℕ+) (J : Finset (Fin 2 → ℤ)) (F : (Fin 2 → ℤ) → ZMod m),
        J ⊆ U ∧ U.card ≤ 2*6*J.card ∧
        IsAddFreimanIso 6 (J : Set (Fin 2 → ℤ)) (J.image F : Set (ZMod m)) F ∧
        (m : ℝ) ≤ 2*((U-U).card/(U.card : ℝ))^(2*6)*U.card)
    (hbasis : ∀ (r : ℕ) (L : (Fin r → ℤ) →+ ZMod n) (R : Fin r → ℕ),
      Set.InjOn L (symmetricIntegerBox R : Set (Fin r → ℤ)) →
      ∃ b : Basis (Fin r) ℤ L.toIntLinearMap.ker, ∀ i j,
        |((b i).val j : ℝ)| ≤
          ((r : ℝ)*(2 : ℝ)^(r^2+2*r)/((symmetricIntegerBox R).card/(n : ℝ)))*
            ((R j : ℝ)+1)) :
    let P := 1000000*(p+1)
    let y := (2 : ℝ)^420*P^20
    ∃ (S : Finset (ZMod n)) (r : ℕ) (t c β : Fin r → ℝ) (a : ℝ) (u : ZMod n),
      S.Nonempty ∧ Real.exp (-y)*(n : ℝ) ≤ S.card ∧ (r : ℝ) ≤ y ∧
      (∀ i, t i ∈ Set.Ico 0 1 ∧ (∃ k : ℤ, (n : ℝ)*t i=k) ∧ |c i| ≤ Real.exp y) ∧
      ∀ h ∈ S, (∀ i, |cyclicBracketCoordinate (t i) (c i) u h| ≤ 1/16) ∧
        Real.exp (-y) ≤ ‖𝔼 x : ZMod n, f x*star (f (x+h))*
          star (scalarComplexPhase ((x.val : ℝ)*
            (a+∑ i, cyclicBracketCoordinate (t i) (c i) u h*β i)))‖ := by
  let P := 1000000*(p+1)
  let y := (2 : ℝ)^420*P^20
  have hP : 1 ≤ P := by dsimp [P]; linarith only [hp]
  obtain ⟨m,S₀,A,φ,ψ,hS₀,hA,hAS,hφ,hψ,hlogA,hlogN,hAN,hcoeff⟩ :=
    e142L29 f hf p hp hE hmodel
  have hdensity : 0 < density A := e142L232 A hA
  have hdensity1 : density A ≤ 1 := e142L231 A
  obtain ⟨v,hv,hvP,hvP2,hdyadic⟩ :=
    e142L124 (density A) P hdensity hP hlogA
  obtain ⟨Λ,hΛ,hchart⟩ := e142L111 f hf A hA
    (S₀ : Set (ZMod n)) φ ψ hφ hψ (Real.exp (-p)^8/2) hcoeff hbasis v hv hdyadic
  have hlogA0 : 0 ≤ Real.log (1/density A) :=
    Real.log_nonneg ((one_le_div hdensity).mpr hdensity1)
  have hΛrank := e142L99 P (Real.log (1/density A)) v Λ.card
    hP hlogA0 hlogA hvP hvP2 hΛ
  let d := Λ.card+1
  let D : ℝ := d
  let R : ℝ := (2 : ℝ)^101*P^5
  have hpoly := e142L97 P hP
  have hR : 1 ≤ R := hpoly.1
  have hPR : P ≤ R := hpoly.2.1
  have hpolyY : 128*R^4 ≤ y := hpoly.2.2
  have hD : 0 ≤ D := Nat.cast_nonneg _
  have hd : 1 ≤ d := by dsimp [d]; omega
  have hD1 : (1 : ℝ) ≤ D := by
    change (1 : ℝ) ≤ (d : ℝ)
    exact_mod_cast hd
  have hDR : D ≤ R := by
    have h15 : (1 : ℝ) ≤ P^5 := one_le_pow₀ hP
    have hLambda : (Λ.card : ℝ) ≤ (2 : ℝ)^100*P^5 := (le_max_right _ _).trans hΛrank
    have hpow : (2 : ℝ)^101 = 2*2^100 := by rw [pow_succ]; ring
    dsimp [D,d,R]
    push_cast
    rw [hpow]
    nlinarith only [hLambda,h15]
  let R₀ : ℝ := max 1 (Λ.card : ℝ)
  have hR₀ : 1 ≤ R₀ := le_max_left _ _
  have hR₀D : R₀ ≤ D := by
    apply max_le hD1
    dsimp [D,d]
    push_cast
    linarith
  let ε := (density A/(8*R₀))/64
  have hεdata := e142L114 A hA Λ.card
  obtain ⟨t,c,β,a,u,S,hS,hmass,ht,hc,hcorr⟩ := hchart ε hεdata.1 hεdata.2.1 hεdata.2.2
  let γ := (ε/(4*D^2))^d
  let τ := (A.card/(n : ℝ))*γ
  let C := D*(2 : ℝ)^(d^2+2*d)/τ
  let B := (d.factorial : ℝ)*C^d
  let Q := (2*⌈32*B+1⌉₊+1)^d
  let T := P+D*(P+3*D+11)
  let H := D^2+2*D+T
  let X := R^2+R*H
  obtain ⟨hT0,hH0,hX0,hT16,hH20,hX21,hpart89,htotal108,hX128,hD128⟩ :=
    e142L96 P D R hP hR hPR hD hDR
  have heps : ε = density A/(512*R₀) := by
    dsimp [ε]
    field_simp
    <;> ring
  have hγdata : 0 < γ ∧ γ ≤ 1 ∧ Real.log (1/γ) ≤ D*(P+3*D+11) := by
    dsimp [γ]
    rw [heps]
    exact e142L115 (density A) R₀ P d hdensity hdensity1 hR₀ hR₀D hlogA
  have hn : (0 : ℝ) < n := by exact_mod_cast NeZero.pos n
  have haN : 0 < A.card/(n : ℝ) := div_pos (by exact_mod_cast hA.card_pos) hn
  have hτ : 0 < τ := mul_pos haN hγdata.1
  have hτ1 : τ ≤ 1 := by
    simpa only [one_mul] using mul_le_mul hAN hγdata.2.1 hγdata.1.le (by norm_num : (0 : ℝ) ≤ 1)
  have hτlog : Real.log (1/τ) ≤ T :=
    e142L348 _ _ _ _ haN hγdata.1 hlogN hγdata.2.2
  have hCdata := e142L280 d hd τ hτ hτ1
  have hC : 1 ≤ C := hCdata.1
  have hClog : Real.log C ≤ H := by
    have hbound : Real.log C ≤ D^2+2*D+Real.log (1/τ) := hCdata.2
    dsimp only [H]
    linarith only [hbound,hτlog]
  have hHX : 0 ≤ H := hH0
  have hX : 0 ≤ X := hX0
  have hBexp : B ≤ Real.exp X := e142L374 d R C H hDR hC hHX hClog
  have hB : 1 ≤ B := by
    have hf : (1 : ℝ) ≤ d.factorial := by
      have hfn : 1 ≤ d.factorial := Nat.factorial_pos d
      exact_mod_cast hfn
    simpa only [one_mul] using mul_le_mul hf (one_le_pow₀ hC) (by norm_num : (0 : ℝ) ≤ 1) (by positivity : (0 : ℝ) ≤ d.factorial)
  have hQexp : (Q : ℝ) ≤ Real.exp (R*(68+X)) := by
    simpa only [Q,Nat.cast_pow] using e142L55 d R B X hDR hB hX hBexp
  have hSexp : Real.exp (-y) ≤ S.card/(n : ℝ) := by
    have hlow := e142L24 τ (S.card/(n : ℝ)) (Q : ℝ) T (R*(68+X)) d
      hτ (by positivity) hτlog hQexp hmass
    have htotal : T+3*D+R*(68+X) ≤ y :=
      htotal108.trans
        ((mul_le_mul_of_nonneg_right (by norm_num : (108 : ℝ) ≤ 128) (by positivity)).trans hpolyY)
    exact (Real.exp_le_exp.mpr (neg_le_neg htotal)).trans hlow
  have hDY : D ≤ y := hD128.trans hpolyY
  have hXY : X+1 ≤ y := hX128.trans hpolyY
  have hR4 : R ≤ R^4 := by
    simpa only [pow_one] using pow_le_pow_right₀ hR (by decide : 1 ≤ 4)
  have hR128 : R^4 ≤ 128*R^4 := by
    simpa only [one_mul] using mul_le_mul_of_nonneg_right
      (by norm_num : (1 : ℝ) ≤ 128) (by positivity : (0 : ℝ) ≤ R^4)
  have hRY : R ≤ y := hR4.trans (hR128.trans hpolyY)
  have hPY : P ≤ y := hPR.trans hRY
  have hα : Real.exp (-y) ≤ Real.exp (-p)^8/2 :=
    e142L61 p y (by dsimp [P] at hPY; linarith only [hPY,hp])
  refine ⟨S,d,t,c,β,a,u,hS,?_,hDY,?_,?_⟩
  · exact (le_div_iff₀ hn).mp hSexp
  · intro i
    exact ⟨(ht i).1,(ht i).2,(hc i).trans
      ((e142L153 B X hX hBexp).trans (Real.exp_le_exp.mpr hXY))⟩
  · intro h hh
    exact ⟨fun i => ((hcorr h hh).1 i).trans (by norm_num),hα.trans (hcorr h hh).2⟩
end
section
open MvPolynomial Finset
open scoped NNReal ComplexConjugate
def positiveCyclicPatch (n : ℕ) (s : ℕ) (y : ℝ) (g : ZMod n → ℂ) : Prop :=
  ∃ (d : ℕ) (w : Fin d → ℕ)
    (P : (i : Fin d) → MvPolynomial (Unit ⊕ Fin i.val) ℝ)
    (b : (Fin d → ℝ) → ℝ) (L : ℝ≥0),
    Monotone w ∧ (∀ i, w i ∈ Set.Icc 1 s) ∧
    (∀ i, P i ∈ restrictSupport ℝ {m | Finsupp.weight
      (Sum.elim (fun _ => 1) (fun j => w (j.castLE i.isLt.le))) m ≤ w i}) ∧
    (∀ z, b z ∈ Set.Icc 0 1) ∧
    (∀ z, b z ≠ 0 → ∀ i, |z i| ≤ 1/4) ∧ LipschitzWith L b ∧
    (d : ℝ)+Real.log (2+(L : ℝ)) ≤ y ∧
    ∀ u, g u = ((∑' z : Fin d → ℤ, b (fun i => (z i : ℝ)-aeval
      (Sum.elim (fun _ => (u.val : ℝ))
        (fun j => (z (j.castLE i.isLt.le) : ℝ))) (P i))) : ℝ)
lemma e142L343 {n s : ℕ} {x y : ℝ} {g : ZMod n → ℂ}
    (h : positiveCyclicPatch n s x g) (hxy : x ≤ y) : positiveCyclicPatch n s y g := by
  obtain ⟨d,w,P,b,L,hw,hr,hP,hb,hs,hL,hbudget,hvalue⟩ := h
  exact ⟨d,w,P,b,L,hw,hr,hP,hb,hs,hL,hbudget.trans hxy,hvalue⟩
end
section
open Real Finset
def cyclicBracketIntegration : Prop :=
  ∃ K : ℕ, 2 ≤ K ∧ ∀ (n : ℕ+) (y : ℝ) (f : ZMod n → ℂ) (S : Finset (ZMod n)) (r : ℕ) (t c b : Fin r → ℝ) (a : ℝ) (u : ZMod n),
 2 ≤ y → exp ((y+K)^K) ≤ (n:ℝ) → (∀ x, ‖f x‖ ≤ 1) → exp (-y)*n ≤ #S → (r:ℝ) ≤ y →
 (∀ i, t i ∈ Set.Ico 0 1 ∧ (∃ z : ℤ, (n:ℝ)*t i=z) ∧ |c i| ≤ exp y) →
 (∀ h ∈ S, let l i := (AddCircle.equivIco 1 (-(1/2)) ((((h.val:ℝ)-u.val)*t i-c i : ℝ) : UnitAddCircle)).val
 (∀ i, |l i| ≤ 1/16) ∧ exp (-y) ≤ ‖𝔼 x, f x*star (f (x+h))*star (AddCircle.toCircle
 ((x.val*(a+∑ i, l i*b i) : ℝ) : UnitAddCircle) : ℂ)‖) →
 ∃ (m : ℕ) (τ γ μ ν : Fin m → ℝ) (κ : Fin m → Fin m → ℝ) (α β : ℝ), (m:ℝ) ≤ (y+K)^K ∧
 exp (-(y+K)^K) ≤ ‖𝔼 x : ZMod n, f x*star (((∏ i, max 0 (1-8*|τ i*x.val-γ i-round (τ i*x.val-γ i)|) : ℝ) : ℂ)*Complex.exp ((2*π*(α*x.val^2+β*x.val+∑ i, (μ i*x.val+ν i)*round (τ i*x.val-γ i)+∑ i, ∑ j, κ i j*round (τ i*x.val-γ i)*round (τ j*x.val-γ j)) : ℝ)*Complex.I))‖
end
section
lemma e142L152 (C : ℝ) (D : ℕ) (hC : 0 ≤ C) :
    ∃ K : ℕ, 2 ≤ K ∧ ∀ p : ℝ, 2 ≤ p →
      C*(p+1)^D ≤ (p+(K : ℝ))^K := by
  let K := max 2 (max (D+1) ⌈C⌉₊)
  have hK : 2 ≤ K := le_max_left _ _
  have hDK : D+1 ≤ K := (le_max_left _ _).trans (le_max_right _ _)
  have hceil : ⌈C⌉₊ ≤ K := (le_max_right _ _).trans (le_max_right _ _)
  have hCK : C ≤ (K : ℝ) := (Nat.le_ceil C).trans (by exact_mod_cast hceil)
  refine ⟨K,hK,?_⟩
  intro p hp
  have hKr : (2 : ℝ) ≤ K := by exact_mod_cast hK
  have hb : 1 ≤ p+(K : ℝ) := by linarith only [hp,hKr]
  have hbase : p+1 ≤ p+(K : ℝ) := by linarith only [hKr]
  have hpow : (p+1)^D ≤ (p+(K : ℝ))^D :=
    pow_le_pow_left₀ (by linarith only [hp]) hbase D
  calc
    C*(p+1)^D ≤ (p+(K : ℝ))*(p+(K : ℝ))^D :=
      mul_le_mul (by linarith only [hCK,hp]) hpow (by positivity) (by linarith only [hb])
    _ = (p+(K : ℝ))^(D+1) := by rw [pow_succ]; ring
    _ ≤ _ := pow_le_pow_right₀ hb hDK
lemma e142L414 (C : ℝ) (D J : ℕ) (hC : 0 ≤ C)
    (p : ℝ) (hp : 0 ≤ p) :
    (C*(p+1)^D+(J : ℝ))^J ≤ (C+(J : ℝ))^J*(p+1)^(D*J) := by
  have hpow : (1 : ℝ) ≤ (p+1)^D := one_le_pow₀ (by linarith only [hp])
  have hbase : C*(p+1)^D+(J : ℝ) ≤ (C+(J : ℝ))*(p+1)^D := by
    have h := mul_le_mul_of_nonneg_left hpow (Nat.cast_nonneg J : (0 : ℝ) ≤ J)
    nlinarith only [h]
  calc
    _ ≤ ((C+(J : ℝ))*(p+1)^D)^J := pow_le_pow_left₀ (by positivity) hbase J
    _ = _ := by rw [mul_pow, ← pow_mul]
theorem e142L132 (C : ℝ) (D J : ℕ) (hC : 0 ≤ C) :
    ∃ K : ℕ, 2 ≤ K ∧ ∀ p : ℝ, 2 ≤ p →
      16*((C*(p+1)^D+(J : ℝ))^J+2) ≤ (p+(K : ℝ))^K := by
  let A : ℝ := 16*((C+(J : ℝ))^J+2)
  have hA : 0 ≤ A := by dsimp [A]; positivity
  obtain ⟨K,hK,hbound⟩ := e142L152 A (D*J) hA
  refine ⟨K,hK,?_⟩
  intro p hp
  have hp0 : 0 ≤ p := by linarith only [hp]
  have hpow : (1 : ℝ) ≤ (p+1)^(D*J) := one_le_pow₀ (by linarith only [hp])
  have hshift := e142L414 C D J hC p hp0
  calc
    _ ≤ 16*((C+(J : ℝ))^J*(p+1)^(D*J)+2*(p+1)^(D*J)) := by
      nlinarith only [hshift,hpow]
    _ = A*(p+1)^(D*J) := by dsimp [A]; ring
    _ ≤ _ := hbound p hp
end

end OMA.AP4Counting

/- The bounded kernel basis of a cyclic homomorphism on a proper integer box.
Reuses the argument of Erdos142.erdos_142.variants.lower.R3.H2.R1.H2.R1.H1.R1.H1.R1.H1.R1.H1.R1.H2.R1.H2.R1.H2.R1.H2.R1.H2.R1.H2.R1.H2.R1.H2.R1.H2.R1.H2.R1.H1. -/

namespace ProperKernelExtraction

namespace Erdos142Integral
open Module
def Input : Prop :=
 ∀ (n : ℕ+) (r : ℕ) (f : (Fin r → ℤ) →+ ZMod n) (R : Fin r → ℕ),
 let w := fun i => (R i:ℤ)
 let D := Finset.Icc (-w) w
 Set.InjOn f D → ∃ b : Basis (Fin r) ℤ f.toIntLinearMap.ker, ∀ i j,
 |((b i).1 j:ℝ)| ≤ r*(2:ℝ)^(r^2+2*r)/(D.card/(n:ℝ))*(R j+1)
end Erdos142Integral

namespace OAI.Erdos3.BohrLattice.MinkowskiDiagonalNormalization
open Module
def divideCoordinates {n : ℕ} (r : Fin n → ℝ) (hr : ∀ i, 0 < r i) :
    (Fin n → ℝ) ≃ₗ[ℝ] (Fin n → ℝ) where
  toFun x i := x i / r i
  invFun x i := x i * r i
  left_inv x := by
    funext i
    exact div_mul_cancel₀ (x i) (hr i).ne'
  right_inv x := by
    funext i
    exact mul_div_cancel_right₀ (x i) (hr i).ne'
  map_add' x y := by
    funext i
    exact add_div (x i) (y i) (r i)
  map_smul' a x := by
    funext i
    simp [Pi.smul_apply, smul_eq_mul, div_eq_mul_inv, mul_assoc]

def normalizedBasis {n : ℕ} (b : Basis (Fin n) ℝ (Fin n → ℝ))
    (r : Fin n → ℝ) (hr : ∀ i, 0 < r i) :
    Basis (Fin n) ℝ (Fin n → ℝ) :=
  b.map (divideCoordinates r hr)

theorem abs_det_normalizedBasis {n : ℕ}
    (b : Basis (Fin n) ℝ (Fin n → ℝ))
    (r : Fin n → ℝ) (hr : ∀ i, 0 < r i) :
    |(Matrix.of (normalizedBasis b r hr)).det| =
      |(Matrix.of b).det| * (∏ i, r i)⁻¹ := by
  let D : Matrix (Fin n) (Fin n) ℝ := Matrix.diagonal (fun i ↦ (r i)⁻¹)
  have hmatrix : Matrix.of (normalizedBasis b r hr) = Matrix.of b * D := by
    ext j i
    change b j i / r i = ∑ k, b j k * D k i
    rw [Finset.sum_eq_single i]
    · simp [D, div_eq_mul_inv]
    · intro k _ hki
      simp [D, hki]
    · simp
  have hdetD : D.det = (∏ i, r i)⁻¹ := by
    simp [D, Finset.prod_inv_distrib]
  have hprod : 0 < ∏ i, r i := Finset.prod_pos fun i _ ↦ hr i
  rw [hmatrix, Matrix.det_mul, hdetD, abs_mul, abs_inv, abs_of_pos hprod]
end OAI.Erdos3.BohrLattice.MinkowskiDiagonalNormalization

section
namespace OAI

section

namespace Erdos3

def finiteLatticeBasis {E : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    (Λ : Submodule ℤ E) [DiscreteTopology Λ] [IsZLattice ℝ Λ] :
    Module.Basis (Fin (Module.finrank ℝ E)) ℤ Λ :=
  (Module.Free.chooseBasis ℤ Λ).reindex (Fintype.equivOfCardEq
    (by rw [← Module.finrank_eq_card_chooseBasisIndex, ZLattice.rank ℝ, Fintype.card_fin]))

end Erdos3

end

end OAI
end

section
namespace OAI

section

namespace Erdos3

open Topology

variable {ι : Type*}

def realIntegerGrid : Set (ι → ℝ) := Set.range (fun z : ι → ℤ => fun i => (z i : ℝ))

theorem isClosedEmbedding_integerVectors :
    IsClosedEmbedding (fun z : ι → ℤ => fun i => (z i : ℝ)) :=
  IsClosedEmbedding.piMap (fun _ => Real.isClosedEmbedding_intCast)

variable [Finite ι]

theorem isDiscrete_realIntegerGrid : IsDiscrete (realIntegerGrid : Set (ι → ℝ)) :=
  isClosedEmbedding_integerVectors.isEmbedding.isInducing.isDiscrete_range

end Erdos3

end

end OAI
end

section
namespace OAI

section

namespace Erdos3

open Module MeasureTheory

variable {ι : Type*} [Fintype ι]

def integerCoordinateLattice : Submodule ℤ (ι → ℝ) :=
  Submodule.span ℤ (Set.range (Pi.basisFun ℝ ι))

instance integerCoordinateLattice_discrete :
    DiscreteTopology (integerCoordinateLattice (ι := ι)) :=
  inferInstanceAs (DiscreteTopology (Submodule.span ℤ (Set.range (Pi.basisFun ℝ ι))))

instance integerCoordinateLattice_full : IsZLattice ℝ (integerCoordinateLattice (ι := ι)) :=
  inferInstanceAs (IsZLattice ℝ (Submodule.span ℤ (Set.range (Pi.basisFun ℝ ι))))

theorem mem_integerCoordinateLattice_iff (x : ι → ℝ) :
    x ∈ integerCoordinateLattice ↔ x ∈ realIntegerGrid := by
  change x ∈ Submodule.span ℤ (Set.range (Pi.basisFun ℝ ι)) ↔ _
  rw [(Pi.basisFun ℝ ι).mem_span_iff_repr_mem ℤ x]
  constructor
  · intro hx
    have h : ∀ i, ∃ n : ℤ, (n : ℝ) = x i := by
      intro i
      simpa using hx i
    choose z hz using h
    exact ⟨z, funext hz⟩
  · rintro ⟨z, hz⟩ i
    exact ⟨z i, by simpa using congrFun hz i⟩

theorem integerCoordinateLattice_covolume :
    ZLattice.covolume (integerCoordinateLattice (ι := ι)) = 1 := by
  change ZLattice.covolume (Submodule.span ℤ (Set.range (Pi.basisFun ℝ ι))) = 1
  rw [ZLattice.covolume_eq_measure_fundamentalDomain _ volume
    (ZSpan.isAddFundamentalDomain (Pi.basisFun ℝ ι) volume), measureReal_def]
  have hv : volume (ZSpan.fundamentalDomain (Pi.basisFun ℝ ι)) = 1 := by
    rw [ZSpan.fundamentalDomain_pi_basisFun, volume_pi, Measure.pi_pi]
    simp only [Real.volume_Ico, sub_zero, ENNReal.ofReal_one, Finset.prod_const_one]
  rw [hv]
  simp

theorem integer_lattice_covolume_eq_index
    (L : Submodule ℤ (ι → ℝ)) [DiscreteTopology L] [IsZLattice ℝ L]
    (hL : L ≤ integerCoordinateLattice) :
    ZLattice.covolume L = L.toAddSubgroup.relIndex integerCoordinateLattice.toAddSubgroup := by
  have h := ZLattice.covolume_div_covolume_eq_relIndex L integerCoordinateLattice hL
  simpa only [integerCoordinateLattice_covolume, div_one] using h

end Erdos3

end

section

namespace Erdos3

open Module

variable {ι : Type*}

def integerVectorRealMap : (ι → ℤ) →ₗ[ℤ] (ι → ℝ) where
  toFun x i := (x i : ℝ)
  map_add' x y := by ext i; simp
  map_smul' a x := by ext i; simp

theorem integerVectorRealMap_injective :
    Function.Injective (integerVectorRealMap (ι := ι)) := by
  intro x y h
  ext i
  exact Int.cast_injective (congrFun h i)

variable [Fintype ι] {N : ℕ}

def integerVectorRealEquiv :
    (ι → ℤ) ≃ₗ[ℤ] (integerCoordinateLattice (ι := ι)) :=
  LinearEquiv.ofBijective
    (integerVectorRealMap.codRestrict integerCoordinateLattice (fun x =>
      (mem_integerCoordinateLattice_iff _).mpr ⟨x, rfl⟩))
    ⟨fun _ _ h => integerVectorRealMap_injective (congrArg Subtype.val h), by
      intro y
      obtain ⟨x, hx⟩ := (mem_integerCoordinateLattice_iff _).mp y.property
      exact ⟨x, Subtype.ext hx⟩⟩

def cyclicIntegerKernel (η : (ι → ℤ) →+ ZMod N) : Submodule ℤ (ι → ℝ) :=
  (LinearMap.ker η.toIntLinearMap).map integerVectorRealMap

omit [Fintype ι] in
theorem integerVectorRealMap_mem_cyclicIntegerKernel
    (η : (ι → ℤ) →+ ZMod N) (x : ι → ℤ) :
    integerVectorRealMap x ∈ cyclicIntegerKernel η ↔ η x = 0 := by
  constructor
  · rintro ⟨y, hy, he⟩
    exact integerVectorRealMap_injective he ▸ hy
  · intro hx
    exact ⟨x, hx, rfl⟩

theorem cyclicIntegerKernel_le_integerCoordinateLattice
    (η : (ι → ℤ) →+ ZMod N) : cyclicIntegerKernel η ≤ integerCoordinateLattice := by
  rintro y ⟨x, _, rfl⟩
  exact (mem_integerCoordinateLattice_iff _).mpr ⟨x, rfl⟩

instance cyclicIntegerKernel_discrete (η : (ι → ℤ) →+ ZMod N) :
    DiscreteTopology (cyclicIntegerKernel η) := by
  apply isDiscrete_iff_discreteTopology.mp
  apply isDiscrete_realIntegerGrid.mono
  intro y hy
  exact (mem_integerCoordinateLattice_iff _).mp
    (cyclicIntegerKernel_le_integerCoordinateLattice η hy)

omit [Fintype ι] in
theorem nsmul_integerVectorRealMap_mem_cyclicIntegerKernel
    (η : (ι → ℤ) →+ ZMod N) (x : ι → ℤ) :
    N • integerVectorRealMap x ∈ cyclicIntegerKernel η := by
  rw [← map_nsmul, integerVectorRealMap_mem_cyclicIntegerKernel, map_nsmul]
  simp [nsmul_eq_mul]

instance cyclicIntegerKernel_full [NeZero N] (η : (ι → ℤ) →+ ZMod N) :
    IsZLattice ℝ (cyclicIntegerKernel η) := by
  classical
  constructor
  apply top_unique
  rw [← (Pi.basisFun ℝ ι).span_eq]
  apply Submodule.span_le.mpr
  rintro y ⟨i, rfl⟩
  have hmem := nsmul_integerVectorRealMap_mem_cyclicIntegerKernel η (Pi.single i 1)
  have hcast : integerVectorRealMap (Pi.single i (1 : ℤ)) = Pi.basisFun ℝ ι i := by
    ext j
    simp [integerVectorRealMap, Pi.basisFun_apply, Pi.single_apply]
  rw [hcast] at hmem
  have hmemR : (N : ℝ) • Pi.basisFun ℝ ι i ∈ cyclicIntegerKernel η := by
    rw [Nat.cast_smul_eq_nsmul]
    exact hmem
  have hspan : (N : ℝ) • Pi.basisFun ℝ ι i ∈
      Submodule.span ℝ (cyclicIntegerKernel η : Set (ι → ℝ)) := Submodule.subset_span hmemR
  have hscale := (Submodule.span ℝ (cyclicIntegerKernel η : Set (ι → ℝ))).smul_mem
    ((N : ℝ)⁻¹) hspan
  have hN : (N : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (NeZero.ne N)
  rw [smul_smul, inv_mul_cancel₀ hN, one_smul] at hscale
  exact hscale

theorem cyclicIntegerKernel_covolume_eq_card_range [NeZero N]
    (η : (ι → ℤ) →+ ZMod N) :
    ZLattice.covolume (cyclicIntegerKernel η) = (Nat.card η.range : ℝ) := by
  classical
  rw [integer_lattice_covolume_eq_index _ (cyclicIntegerKernel_le_integerCoordinateLattice η)]
  have hindex : (cyclicIntegerKernel η).toAddSubgroup.relIndex
      integerCoordinateLattice.toAddSubgroup = Nat.card η.range := by
    let e := (integerVectorRealEquiv (ι := ι)).toAddEquiv.toAddMonoidHom
    let H := (cyclicIntegerKernel η).toAddSubgroup.addSubgroupOf
      (integerCoordinateLattice (ι := ι)).toAddSubgroup
    have he : H.comap e = η.ker := by
      ext x
      exact integerVectorRealMap_mem_cyclicIntegerKernel η x
    change H.index = Nat.card η.range
    rw [← H.index_comap_of_surjective (f := e) (integerVectorRealEquiv (ι := ι)).surjective,
      he, AddSubgroup.index_ker]
  exact_mod_cast hindex

theorem cyclicIntegerKernel_covolume_le [NeZero N]
    (η : (ι → ℤ) →+ ZMod N) :
    ZLattice.covolume (cyclicIntegerKernel η) ≤ (N : ℝ) := by
  rw [cyclicIntegerKernel_covolume_eq_card_range]
  have h := Nat.card_le_card_of_injective (fun x : η.range => (x : ZMod N))
    Subtype.val_injective
  have hcard : Nat.card (ZMod N) = N := by simp
  rw [hcard] at h
  exact_mod_cast h

end Erdos3

end

end OAI
end

section
namespace OAI

section

namespace Erdos3


variable {ι G : Type*} [Fintype ι] [DecidableEq ι] [AddCommGroup G]

def centeredIntegerBox (R : ι → ℕ) : Finset (ι → ℤ) :=
  Fintype.piFinset (fun i => Finset.Icc (-(R i : ℤ)) (R i : ℤ))

@[simp] theorem mem_centeredIntegerBox (R : ι → ℕ) (x : ι → ℤ) :
    x ∈ centeredIntegerBox R ↔ ∀ i, |x i| ≤ (R i : ℤ) := by
  simp only [centeredIntegerBox, Fintype.mem_piFinset, Finset.mem_Icc, abs_le]

@[simp] theorem card_centeredIntegerBox (R : ι → ℕ) :
    (centeredIntegerBox R).card = ∏ i, (2 * R i + 1) := by
  rw [centeredIntegerBox, Fintype.card_piFinset]
  apply Finset.prod_congr rfl
  intro i _
  rw [Int.card_Icc]
  omega

end Erdos3

end

end OAI
end

section
namespace OAI

section

namespace Erdos3.IntegerBasisReduction.Mahler

open Module

end Erdos3.IntegerBasisReduction.Mahler

end

section

namespace Erdos3

open Module

end Erdos3

end

section

namespace Erdos3

open Module

theorem cyclicIntegerKernel_eq_zero_of_lt_radii
    {ι : Type} [Fintype ι] {N : ℕ} (η : (ι → ℤ) →+ ZMod N) (R : ι → ℕ)
    (hinj : Set.InjOn η {x | ∀ i, |x i| ≤ (R i : ℤ)})
    (y : ι → ℝ) (hy : y ∈ cyclicIntegerKernel η)
    (hsmall : ∀ i, |y i| < (R i : ℝ) + 1) : y = 0 := by
  obtain ⟨x, hx, rfl⟩ := hy
  change ∀ i, |(x i : ℝ)| < (R i : ℝ) + 1 at hsmall
  have hbound : ∀ i, |x i| ≤ (R i : ℤ) := by
    intro i
    have h : |x i| < (R i : ℤ) + 1 := by exact_mod_cast hsmall i
    omega
  have he : x = 0 := hinj hbound (by simp) (by simpa using hx)
  rw [he, map_zero]

theorem cyclicIntegerKernel_nonzero_large_coordinate
    {ι : Type} [Fintype ι] {N : ℕ} (η : (ι → ℤ) →+ ZMod N) (R : ι → ℕ)
    (hinj : Set.InjOn η {x | ∀ i, |x i| ≤ (R i : ℤ)})
    (y : ι → ℝ) (hy : y ∈ cyclicIntegerKernel η) (hne : y ≠ 0) :
    ∃ i, (R i : ℝ) + 1 ≤ |y i| := by
  by_contra! h
  exact hne (cyclicIntegerKernel_eq_zero_of_lt_radii η R hinj y hy h)

theorem affine_box_card_le_radius_product
    {ι G : Type} [Fintype ι] [AddCommGroup G]
    (η : (ι → ℤ) →+ G) (R : ι → ℕ) (h₀ : G) (J : Finset G)
    (hrep : ∀ h ∈ J, ∃ x : ι → ℤ, (∀ i, |x i| ≤ (R i : ℤ)) ∧ h = h₀ + η x) :
    (J.card : ℝ) ≤ (2 : ℝ) ^ Fintype.card ι * ∏ i, ((R i : ℝ) + 1) := by
  classical
  have hsub : J ⊆ (centeredIntegerBox R).image (fun x => h₀ + η x) := by
    intro h hh
    obtain ⟨x, hx, rfl⟩ := hrep h hh
    exact Finset.mem_image.mpr ⟨x, (mem_centeredIntegerBox R x).mpr hx, rfl⟩
  have hc := (Finset.card_le_card hsub).trans (Finset.card_image_le)
  have hp : (centeredIntegerBox R).card ≤ 2 ^ Fintype.card ι * ∏ i, (R i + 1) := by
    rw [card_centeredIntegerBox]
    calc
      (∏ i, (2 * R i + 1)) ≤ ∏ i, (2 * (R i + 1)) := by
        gcongr with i
        omega
      _ = _ := by rw [Finset.prod_mul_distrib]; simp
  exact_mod_cast hc.trans hp

theorem cyclicIntegerKernel_normalized_covolume_le
    {ι : Type} [Fintype ι] {N : ℕ} [NeZero N]
    (η : (ι → ℤ) →+ ZMod N) (R : ι → ℕ) (h₀ : ZMod N) (J : Finset (ZMod N))
    (δ : ℝ) (hδ : 0 < δ) (hdense : δ * N ≤ (J.card : ℝ))
    (hrep : ∀ h ∈ J, ∃ x : ι → ℤ, (∀ i, |x i| ≤ (R i : ℤ)) ∧ h = h₀ + η x) :
    ZLattice.covolume (cyclicIntegerKernel η) * (∏ i, ((R i : ℝ) + 1))⁻¹ ≤
      (2 : ℝ) ^ Fintype.card ι / δ := by
  have hprod : 0 < ∏ i, ((R i : ℝ) + 1) := Finset.prod_pos (by intros; positivity)
  rw [← div_eq_mul_inv, div_le_div_iff₀ hprod hδ]
  have hcov := mul_le_mul_of_nonneg_left (cyclicIntegerKernel_covolume_le η) hδ.le
  have hc := affine_box_card_le_radius_product η R h₀ J hrep
  nlinarith

theorem exists_short_independent_cyclic_kernel_vectors
    {r N : ℕ} [NeZero N] (hr : 0 < r)
    (η : (Fin r → ℤ) →+ ZMod N) (R : Fin r → ℕ)
    (hinj : Set.InjOn η {x | ∀ i, |x i| ≤ (R i : ℤ)})
    (h₀ : ZMod N) (J : Finset (ZMod N))
    (δ : ℝ) (hδ : 0 < δ) (hdense : δ * N ≤ (J.card : ℝ))
    (hrep : ∀ h ∈ J, ∃ x : Fin r → ℤ, (∀ i, |x i| ≤ (R i : ℤ)) ∧ h = h₀ + η x) :
    ∃ v : Fin r → Fin r → ℝ, LinearIndependent ℝ v ∧
      (∀ i, v i ∈ cyclicIntegerKernel η) ∧
      ∀ i j, |v i j| ≤ ((2 : ℝ)^(r^2+2*r)/δ) * ((R j : ℝ)+1) := by
  classical
  let Λ := cyclicIntegerKernel η
  let b₀ : Basis (Fin r) ℤ Λ := (finiteLatticeBasis Λ).reindex (finCongr (by simp))
  let B₀ := b₀.ofZLatticeBasis ℝ Λ
  have hB₀ : Submodule.span ℤ (Set.range B₀) = Λ := b₀.ofZLatticeBasis_span ℝ Λ
  have hdet₀ : |(Matrix.of B₀).det| = ZLattice.covolume Λ := by
    have he : (B₀ : Fin r → Fin r → ℝ) = fun i => (b₀ i : Fin r → ℝ) :=
      funext (fun i => Basis.ofZLatticeBasis_apply ℝ Λ b₀ i)
    rw [he]
    exact (ZLattice.covolume_eq_det Λ b₀).symm
  let E := EuclideanSpace ℝ (Fin r)
  let a := EuclideanSpace.basisFun (Fin r) ℝ
  let U : (Fin r → ℝ) ≃ₗ[ℝ] E := (WithLp.linearEquiv 2 ℝ (Fin r → ℝ)).symm
  let S (i : Fin r) : ℝ := (R i : ℝ)+1
  have hS (i : Fin r) : 0 < S i := by dsimp [S]; positivity
  let D := BohrLattice.MinkowskiDiagonalNormalization.divideCoordinates S hS
  let Bn := B₀.map D
  let B := Bn.map U
  let M := ∑ i, ‖B i‖
  obtain ⟨Y, e, hY, hprod⟩ := OMA.AP4Counting.lattice_norm_product hr B B
    (fun i => Submodule.subset_span (Set.mem_range_self i)) M
    (fun i => Finset.single_le_sum (fun j _ => norm_nonneg (B j)) (Finset.mem_univ i))
  have hdet : |e.toBasis.det B| = ZLattice.covolume Λ * (∏ i, S i)⁻¹ := by
    rw [← OMA.AP4Counting.e142L322 a e B]
    change |((Pi.basisFun ℝ (Fin r)).map U).det (Bn.map U)| = _
    rw [Basis.det_map]
    have hcomp : U.symm ∘ (Bn.map U) = (Bn : Fin r → Fin r → ℝ) := by
      funext i
      simp
    rw [hcomp]
    have hmat : (Pi.basisFun ℝ (Fin r)).det Bn = (Matrix.of Bn).det := by
      rw [Basis.det_apply, ← Matrix.det_transpose]
      congr 1
    rw [hmat]
    change |(Matrix.of (BohrLattice.MinkowskiDiagonalNormalization.normalizedBasis B₀ S hS)).det| = _
    rw [BohrLattice.MinkowskiDiagonalNormalization.abs_det_normalizedBasis, hdet₀]
  let T := D.trans U
  let v (i : Fin r) : Fin r → ℝ := T.symm (Y i)
  have hv (i : Fin r) : v i ∈ Λ := by
    let Tz := T.restrictScalars ℤ
    have hRange : Set.range B = Tz '' Set.range B₀ := by
      rw [← Set.range_comp]
      rfl
    rw [← hB₀, ← Submodule.apply_mem_span_image_iff_mem_span Tz.injective]
    change Tz (v i) ∈ Submodule.span ℤ (Tz '' Set.range B₀)
    have hvalue : Tz (v i) = Y i := T.apply_symm_apply _
    rw [hvalue, ← hRange]
    exact (hY i).1
  have hli : LinearIndependent ℝ v := (Y.map T.symm).linearIndependent
  have hcoord (i j : Fin r) : |v i j| ≤ ‖Y i‖ * S j := by
    have heq : Y i j = v i j / S j := by
      exact (congrArg (fun x : E => x j) (T.apply_symm_apply (Y i))).symm
    have h := PiLp.norm_apply_le (Y i) j
    rw [Real.norm_eq_abs, heq, abs_div, abs_of_pos (hS j), div_le_iff₀ (hS j)] at h
    exact h
  have hlow (i : Fin r) : 1 ≤ ‖Y i‖ := by
    obtain ⟨j, hj⟩ := cyclicIntegerKernel_nonzero_large_coordinate η R hinj
      (v i) (hv i) (hli.ne_zero i)
    exact le_of_mul_le_mul_right ((one_mul (S j)).trans_le (hj.trans (hcoord i j))) (hS j)
  have hcov : ZLattice.covolume Λ * (∏ i, S i)⁻¹ ≤ (2 : ℝ)^r/δ := by
    simpa only [Fintype.card_fin] using
      cyclicIntegerKernel_normalized_covolume_le η R h₀ J δ hδ hdense hrep
  obtain ⟨k, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hr.ne'
  have hbase : 4*((k+1 : ℕ) : ℝ) ≤ (2 : ℝ)^(k+2) := by
    have hk : ((k+1 : ℕ) : ℝ) ≤ (2 : ℝ)^k := by
      exact_mod_cast Nat.lt_two_pow_self (n := k)
    rw [pow_add, show (2 : ℝ)^2 = 4 by norm_num, mul_comm 4]
    exact mul_le_mul_of_nonneg_right hk (by norm_num)
  have hpower : (4*((k+1 : ℕ) : ℝ))^(k+1) * (2 : ℝ)^(k+1) ≤
      (2 : ℝ)^((k+1)^2+2*(k+1)) := by
    calc
      _ ≤ ((2 : ℝ)^(k+2))^(k+1) * (2 : ℝ)^(k+1) :=
        mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (by positivity) hbase _) (by positivity)
      _ = _ := by rw [← pow_mul, ← pow_add]; congr 1; ring
  refine ⟨v, hli, hv, fun i j => (hcoord i j).trans ?_⟩
  apply mul_le_mul_of_nonneg_right _ (hS j).le
  calc
    ‖Y i‖ ≤ ∏ j, ‖Y j‖ := by
      rw [← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ i)]
      exact le_mul_of_one_le_right (norm_nonneg _) (Finset.one_le_prod (fun j _ => hlow j))
    _ ≤ (4*((k+1 : ℕ) : ℝ))^(k+1) * ((2 : ℝ)^(k+1)/δ) := by
      rw [hdet] at hprod
      exact hprod.trans (mul_le_mul_of_nonneg_left hcov (by positivity))
    _ ≤ _ := by rw [← mul_div_assoc]; exact div_le_div_of_nonneg_right hpower hδ.le
end Erdos3

end

section

namespace Erdos3

open Module

def properCyclicKernelBasisBound (r : ℕ) (δ : ℝ) : ℝ :=
  (r : ℝ) * (2 : ℝ)^(r^2+2*r) / δ

theorem exists_proper_cyclic_kernel_basis
    {r N : ℕ} [NeZero N] (η : (Fin r → ℤ) →+ ZMod N) (R : Fin r → ℕ)
    (hinj : Set.InjOn η {x | ∀ i, |x i| ≤ (R i : ℤ)})
    (h₀ : ZMod N) (J : Finset (ZMod N))
    (δ : ℝ) (hδ : 0 < δ) (hdense : δ * N ≤ (J.card : ℝ))
    (hrep : ∀ h ∈ J, ∃ x : Fin r → ℤ, (∀ i, |x i| ≤ (R i : ℤ)) ∧ h = h₀ + η x) :
    ∃ b : Basis (Fin r) ℤ (cyclicIntegerKernel η), ∀ i j,
      |(b i : Fin r → ℝ) j| ≤ properCyclicKernelBasisBound r δ * ((R j : ℝ) + 1) := by
  classical
  let b₀ : Basis (Fin r) ℤ (cyclicIntegerKernel η) :=
    (finiteLatticeBasis (cyclicIntegerKernel η)).reindex (finCongr (by simp))
  by_cases hr : 0 < r
  swap
  · have hr' : r = 0 := by omega
    subst r
    exact ⟨b₀, fun i => Fin.elim0 i⟩
  obtain ⟨v, hli, hv, hbound⟩ :=
    exists_short_independent_cyclic_kernel_vectors hr η R hinj h₀ J δ hδ hdense hrep
  obtain ⟨b, hb⟩ := LatticeExtraction.OAI.Erdos3.exists_lattice_basis_coordinate_bound (cyclicIntegerKernel η) b₀ v hv hli
    (fun j => ((2 : ℝ)^(r^2+2*r) / δ) *
      ((R j : ℝ) + 1)) hbound
  refine ⟨b, ?_⟩
  intro i j
  simpa only [properCyclicKernelBasisBound, mul_div_assoc, mul_assoc] using hb i j

end Erdos3

end

end OAI
end

namespace Erdos142Integral
open OAI.Erdos3 Module
open scoped Pointwise
theorem mem_box {r : ℕ} (R : Fin r → ℕ) (x : Fin r → ℤ) :
    x ∈ Finset.Icc (-(fun i => (R i : ℤ))) (fun i => (R i : ℤ)) ↔ ∀ i, |x i| ≤ (R i : ℤ) := by
  rw [Finset.mem_Icc]
  exact ⟨fun h i => abs_le.mpr ⟨h.1 i,h.2 i⟩,fun h =>
    ⟨fun i => (abs_le.mp (h i)).1,fun i => (abs_le.mp (h i)).2⟩⟩

theorem forward : Input := by
  classical
  intro n r f R w D inj
  let e : f.toIntLinearMap.ker ≃ₗ[ℤ] cyclicIntegerKernel f :=
    Submodule.equivMapOfInjective integerVectorRealMap integerVectorRealMap_injective f.toIntLinearMap.ker
  let J := D.image f
  have hJ : J.card = D.card := Finset.card_image_of_injOn inj
  have hD : (0:ℝ) < D.card := by
    exact_mod_cast Finset.card_pos.mpr ⟨0,(mem_box R 0).2 (fun i => by simp)⟩
  have hn : (0:ℝ) < (n:ℕ) := by exact_mod_cast n.property
  let δ : ℝ := D.card/(n:ℝ)
  have hi : Set.InjOn f {x | ∀ i, |x i| ≤ (R i:ℤ)} := by
    intro x hx y hy h
    exact inj ((mem_box R x).2 hx) ((mem_box R y).2 hy) h
  obtain ⟨b,hb⟩ := OAI.Erdos3.exists_proper_cyclic_kernel_basis f R hi 0 J δ
    (div_pos hD hn) (by rw [hJ]; exact (div_mul_cancel₀ _ hn.ne').le) (by
      intro y hy
      obtain ⟨x,hx,rfl⟩ := Finset.mem_image.mp hy
      exact ⟨x,(mem_box R x).1 hx,(zero_add _).symm⟩)
  refine ⟨b.map e.symm,?_⟩
  intro i j
  have hev := congrArg (fun x : cyclicIntegerKernel f => x.1 j) (e.apply_symm_apply (b i))
  rw [Basis.map_apply]
  change |((e.symm (b i)).1 j : ℝ)| ≤ _
  change ((e.symm (b i)).1 j : ℝ) = (b i).1 j at hev
  rw [hev]
  exact hb i j
end Erdos142Integral
end ProperKernelExtraction

/- An extraction of scalar charts by the positive parts of four shifted cosines.
Reuses the argument of Erdos142.erdos_142.variants.lower.R3.H2.R1.H2.R1.H1.R1.H1.R1.H1.R1.H1.R1.H2.R1.H2.R1.H2.R1.H2.R1.H2.R1.H2.R1.H2.R1.H2.R1.H2.R1.H2.R1.H2.R1.H2.R1.H1.R1.H3.R1.H2.R1.H2.R1.H2.R1.H2. -/

namespace OMA.S36
open Real Set MvPolynomial Module
open scoped NNReal Pointwise Finset Classical

def bc (t : ℝ) : ℝ := Real.cos (2 * π * max (-(1/4)) (min (1/4) t))

lemma bc_mem (t : ℝ) : bc t ∈ Icc (0:ℝ) 1 := by
  refine ⟨?_, Real.cos_le_one _⟩
  apply Real.cos_nonneg_of_mem_Icc
  have h1 : -(1/4:ℝ) ≤ max (-(1/4)) (min (1/4) t) := le_max_left _ _
  have h2 : max (-(1/4)) (min (1/4) t) ≤ 1/4 := max_le (by norm_num) (min_le_left _ _)
  constructor <;> nlinarith [Real.pi_pos]

lemma bc_supp (t : ℝ) (h : bc t ≠ 0) : |t| ≤ 1/4 := by
  by_contra hc
  apply h
  rw [not_le, lt_abs] at hc
  unfold bc
  rcases hc with hc | hc
  · rw [min_eq_left hc.le, max_eq_right (by norm_num)]
    rw [show 2 * π * (1/4) = π / 2 by ring]
    exact Real.cos_pi_div_two
  · have hc' : t < -(1/4) := by linarith
    rw [min_eq_right (by linarith), max_eq_left hc'.le]
    rw [show 2 * π * -(1/4) = -(π / 2) by ring, Real.cos_neg]
    exact Real.cos_pi_div_two

lemma bc_in (t : ℝ) (h : |t| ≤ 1/4) : bc t = Real.cos (2 * π * t) := by
  unfold bc
  rw [abs_le] at h
  rw [min_eq_right h.2, max_eq_right h.1]

lemma bc_lip (s t : ℝ) : |bc s - bc t| ≤ 7 * |s - t| := by
  unfold bc
  have h3 := Real.abs_cos_sub_cos_le (2 * π * max (-(1/4)) (min (1/4) s))
    (2 * π * max (-(1/4)) (min (1/4) t))
  rw [← mul_sub, abs_mul, abs_of_pos (by positivity : (0:ℝ) < 2 * π)] at h3
  have h4 : (2:ℝ) * π ≤ 7 := by nlinarith [Real.pi_lt_d2]
  have h5 : |max (-(1/4:ℝ)) (min (1/4) s) - max (-(1/4)) (min (1/4) t)| ≤ |s - t| := by
    have hm := abs_min_sub_min_le_max (1/4:ℝ) s (1/4) t
    rw [sub_self, abs_zero, max_eq_right (abs_nonneg _)] at hm
    rw [max_comm (-(1/4:ℝ)), max_comm (-(1/4:ℝ))]
    exact (abs_max_sub_max_le_abs _ _ _).trans hm
  have h6 : (0:ℝ) ≤ |s - t| := abs_nonneg _
  calc _ ≤ _ := h3
    _ ≤ 2 * π * |s - t| := by gcongr
    _ ≤ 7 * |s - t| := by gcongr

lemma int_eq_round (z : ℤ) (t : ℝ) (h : |(z : ℝ) - t| ≤ 1/4) : z = round t := by
  have h2 := abs_sub_round t
  have h3 : |((z - round t : ℤ) : ℝ)| < 1 := by
    push_cast
    calc |(z : ℝ) - round t| = |((z : ℝ) - t) + (t - round t)| := by ring_nf
      _ ≤ |(z : ℝ) - t| + |t - round t| := abs_add_le _ _
      _ < 1 := by linarith
  have h4 : |z - round t| < 1 := by exact_mod_cast h3
  have h5 := Int.abs_lt_one_iff.mp h4
  omega

lemma bc_round (t : ℝ) : bc ((round t : ℝ) - t) = max (Real.cos (2 * π * t)) 0 := by
  have hs := abs_sub_round t
  have hcos : Real.cos (2 * π * ((round t : ℝ) - t)) = Real.cos (2 * π * t) := by
    rw [show 2 * π * ((round t : ℝ) - t) = (round t : ℝ) * (2 * π) - 2 * π * t by ring,
      Real.cos_int_mul_two_pi_sub]
  by_cases h : |(round t : ℝ) - t| ≤ 1/4
  · rw [bc_in _ h, hcos, max_eq_left]
    rw [← hcos]
    apply Real.cos_nonneg_of_mem_Icc
    rw [abs_le] at h
    constructor <;> nlinarith [Real.pi_pos]
  · have hz : bc ((round t : ℝ) - t) = 0 := by
      by_contra hne
      exact h (bc_supp _ hne)
    rw [hz, max_eq_right]
    rw [← hcos, ← Real.cos_abs, abs_mul, abs_of_pos (by positivity : (0:ℝ) < 2 * π)]
    rw [abs_sub_comm] at hs
    apply Real.cos_nonpos_of_pi_div_two_le_of_le <;> nlinarith [Real.pi_pos]

def tent (v : ℝ) : ℝ := max 0 (1 - 8 * |v|)

lemma tent_mem (v : ℝ) : tent v ∈ Icc (0:ℝ) 1 :=
  ⟨le_max_left _ _, max_le (by norm_num) (by have := abs_nonneg v; linarith)⟩

lemma tent_supp (v : ℝ) (h : tent v ≠ 0) : |v| ≤ 1/4 := by
  by_contra hc
  apply h
  rw [not_le] at hc
  unfold tent
  exact max_eq_left (by linarith)

lemma tent_lip (s t : ℝ) : |tent s - tent t| ≤ 8 * |s - t| := by
  unfold tent
  have h1 := abs_max_sub_max_le_abs (1 - 8 * |s|) (1 - 8 * |t|) 0
  rw [max_comm 0, max_comm 0]
  refine h1.trans ?_
  have h2 := abs_abs_sub_abs_le s t
  rw [show 1 - 8 * |s| - (1 - 8 * |t|) = -(8 * (|s| - |t|)) by ring, abs_neg, abs_mul]
  norm_num
  exact h2

lemma prod_sub_prod_le {ι : Type*} (s : Finset ι) (a b : ι → ℝ)
    (ha : ∀ i, a i ∈ Icc (0:ℝ) 1) (hb : ∀ i, b i ∈ Icc (0:ℝ) 1) :
    |∏ i ∈ s, a i - ∏ i ∈ s, b i| ≤ ∑ i ∈ s, |a i - b i| := by
  induction s using Finset.induction_on with
  | empty => simp
  | insert i s hi ih =>
    rw [Finset.prod_insert hi, Finset.prod_insert hi, Finset.sum_insert hi]
    have hA : ∏ j ∈ s, a j ∈ Icc (0:ℝ) 1 :=
      ⟨Finset.prod_nonneg fun j _ => (ha j).1, Finset.prod_le_one (fun j _ => (ha j).1) fun j _ => (ha j).2⟩
    have e : a i * ∏ j ∈ s, a j - b i * ∏ j ∈ s, b j =
        (a i - b i) * ∏ j ∈ s, a j + b i * (∏ j ∈ s, a j - ∏ j ∈ s, b j) := by ring
    rw [e]
    refine (abs_add_le _ _).trans ?_
    rw [abs_mul, abs_mul]
    have h1 : |a i - b i| * |∏ j ∈ s, a j| ≤ |a i - b i| := by
      rw [abs_of_nonneg hA.1]
      exact mul_le_of_le_one_right (abs_nonneg _) hA.2
    have h2 : |b i| * |∏ j ∈ s, a j - ∏ j ∈ s, b j| ≤ |∏ j ∈ s, a j - ∏ j ∈ s, b j| := by
      rw [abs_of_nonneg (hb i).1]
      exact mul_le_of_le_one_left (abs_nonneg _) (hb i).2
    linarith

lemma phase_patch {ι : Type*} [Fintype ι] (f : ι → ℂ) (W θ : ι → ℝ) :
    ∃ s : ℝ, ‖𝔼 x, f x * star (((W x : ℝ) : ℂ) * Complex.exp ((2 * π * θ x : ℝ) * Complex.I))‖ ≤
      4 * ‖𝔼 x, f x * star (((W x * max (Real.cos (2 * π * (θ x + s))) 0 : ℝ) : ℂ))‖ := by
  let E (s : ℝ) : ℂ :=
    𝔼 x, f x * star (↑(W x * max (Real.cos (2 * π * (θ x + s))) 0) : ℂ)
  let A : ℂ := 𝔼 x, f x * star ((W x : ℂ) * Complex.exp ((2 * π * θ x : ℝ) * Complex.I))
  change ∃ s, ‖A‖ ≤ 4 * ‖E s‖
  by_contra! hcon
  have key : A = E 0 - E (1/2) - Complex.I * (E (-(1/4)) - E (1/4)) := by
    dsimp only [A, E]
    rw [← Finset.expect_sub_distrib, ← Finset.expect_sub_distrib, Finset.mul_expect,
      ← Finset.expect_sub_distrib]
    apply Finset.expect_congr rfl
    intro x _
    rw [Complex.exp_mul_I, ← Complex.ofReal_cos, ← Complex.ofReal_sin]
    simp only [Complex.star_def, map_add, map_mul, Complex.conj_ofReal, Complex.conj_I]
    have e0 : Real.cos (2 * π * (θ x + 0)) = Real.cos (2 * π * θ x) := by rw [add_zero]
    have e1 : Real.cos (2 * π * (θ x + 1/2)) = - Real.cos (2 * π * θ x) := by
      rw [show 2 * π * (θ x + 1/2) = 2 * π * θ x + π by ring]; exact Real.cos_add_pi _
    have e2 : Real.cos (2 * π * (θ x + -(1/4))) = Real.sin (2 * π * θ x) := by
      rw [show 2 * π * (θ x + -(1/4)) = 2 * π * θ x - π / 2 by ring, Real.cos_sub_pi_div_two]
    have e3 : Real.cos (2 * π * (θ x + 1/4)) = - Real.sin (2 * π * θ x) := by
      rw [show 2 * π * (θ x + 1/4) = 2 * π * θ x + π / 2 by ring]; exact Real.cos_add_pi_div_two _
    rw [e0, e1, e2, e3]
    have m1 := max_zero_sub_eq_self (Real.cos (2 * π * θ x))
    have m2 := max_zero_sub_eq_self (Real.sin (2 * π * θ x))
    have m1' : ((Real.cos (2 * π * θ x) : ℝ) : ℂ) = ((max (Real.cos (2 * π * θ x)) 0 : ℝ) : ℂ) -
        ((max (-Real.cos (2 * π * θ x)) 0 : ℝ) : ℂ) := by
      rw [← Complex.ofReal_sub, m1]
    have m2' : ((Real.sin (2 * π * θ x) : ℝ) : ℂ) = ((max (Real.sin (2 * π * θ x)) 0 : ℝ) : ℂ) -
        ((max (-Real.sin (2 * π * θ x)) 0 : ℝ) : ℂ) := by
      rw [← Complex.ofReal_sub, m2]
    rw [m1', m2']
    push_cast
    ring
  have hnorm : ‖A‖ ≤ ‖E 0‖ + ‖E (1/2)‖ + ‖E (-(1/4))‖ + ‖E (1/4)‖ := by
    rw [key]
    have h := norm_sub_le (E 0 - E (1/2)) (Complex.I * (E (-(1/4)) - E (1/4)))
    rw [norm_mul, Complex.norm_I, one_mul] at h
    linarith only [h, norm_sub_le (E 0) (E (1/2)), norm_sub_le (E (-(1/4))) (E (1/4))]
  linarith only [hnorm, hcon 0, hcon (1/2), hcon (-(1/4)), hcon (1/4)]

end OMA.S36

namespace OMA.S36
open Real Set MvPolynomial Module
open scoped NNReal Pointwise Finset Classical

def bump (m : ℕ) (v : Fin (m + 1) → ℝ) : ℝ :=
  (∏ i : Fin m, tent (v i.castSucc)) * bc (v (Fin.last m))

lemma bump_mem (m : ℕ) (v : Fin (m + 1) → ℝ) : bump m v ∈ Icc (0:ℝ) 1 := by
  have hA : ∏ i : Fin m, tent (v i.castSucc) ∈ Icc (0:ℝ) 1 :=
    ⟨Finset.prod_nonneg fun j _ => (tent_mem _).1,
      Finset.prod_le_one (fun j _ => (tent_mem _).1) fun j _ => (tent_mem _).2⟩
  have hB := bc_mem (v (Fin.last m))
  exact ⟨mul_nonneg hA.1 hB.1, mul_le_one₀ hA.2 hB.1 hB.2⟩

lemma bump_supp (m : ℕ) (v : Fin (m + 1) → ℝ) (h : bump m v ≠ 0) : ∀ i, |v i| ≤ 1/4 := by
  unfold bump at h
  have h1 := left_ne_zero_of_mul h
  have h2 := right_ne_zero_of_mul h
  intro i
  refine Fin.lastCases ?_ (fun j => ?_) i
  · exact bc_supp _ h2
  · exact tent_supp _ (Finset.prod_ne_zero_iff.mp h1 j (Finset.mem_univ j))

lemma bump_lip (m : ℕ) : LipschitzWith ((8 * m + 7 : ℕ) : ℝ≥0) (bump m) := by
  apply LipschitzWith.of_dist_le_mul
  intro v v'
  rw [Real.dist_eq]
  unfold bump
  have hA : ∏ i : Fin m, tent (v i.castSucc) ∈ Icc (0:ℝ) 1 :=
    ⟨Finset.prod_nonneg fun j _ => (tent_mem _).1,
      Finset.prod_le_one (fun j _ => (tent_mem _).1) fun j _ => (tent_mem _).2⟩
  have hB := bc_mem (v' (Fin.last m))
  have hd : ∀ i, |v i - v' i| ≤ dist v v' := fun i => by
    rw [← Real.dist_eq]; exact dist_le_pi_dist v v' i
  have h1 := prod_sub_prod_le Finset.univ (fun i : Fin m => tent (v i.castSucc))
    (fun i : Fin m => tent (v' i.castSucc)) (fun _ => tent_mem _) (fun _ => tent_mem _)
  have h2 : ∑ i : Fin m, |tent (v i.castSucc) - tent (v' i.castSucc)| ≤ ∑ _i : Fin m, 8 * dist v v' :=
    Finset.sum_le_sum fun i _ => (tent_lip _ _).trans (by have := hd i.castSucc; linarith)
  rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul] at h2
  have h3 := (bc_lip (v (Fin.last m)) (v' (Fin.last m))).trans
    (by have := hd (Fin.last m); linarith : 7 * |v (Fin.last m) - v' (Fin.last m)| ≤ 7 * dist v v')
  have e : (∏ i : Fin m, tent (v i.castSucc)) * bc (v (Fin.last m)) -
      (∏ i : Fin m, tent (v' i.castSucc)) * bc (v' (Fin.last m)) =
      (∏ i : Fin m, tent (v i.castSucc)) * (bc (v (Fin.last m)) - bc (v' (Fin.last m))) +
      (∏ i : Fin m, tent (v i.castSucc) - ∏ i : Fin m, tent (v' i.castSucc)) * bc (v' (Fin.last m)) := by
    ring
  rw [e]
  refine (abs_add_le _ _).trans ?_
  rw [abs_mul, abs_mul, abs_of_nonneg hA.1, abs_of_nonneg hB.1]
  have h4 : (∏ i : Fin m, tent (v i.castSucc)) * |bc (v (Fin.last m)) - bc (v' (Fin.last m))| ≤
      |bc (v (Fin.last m)) - bc (v' (Fin.last m))| := mul_le_of_le_one_left (abs_nonneg _) hA.2
  have h5 : |∏ i : Fin m, tent (v i.castSucc) - ∏ i : Fin m, tent (v' i.castSucc)| * bc (v' (Fin.last m)) ≤
      |∏ i : Fin m, tent (v i.castSucc) - ∏ i : Fin m, tent (v' i.castSucc)| :=
    mul_le_of_le_one_right (abs_nonneg _) hB.2
  push_cast
  linarith

lemma mem_C {σ : Type*} (ω : σ → ℕ) (c : ℝ) (k : ℕ) :
    (C c : MvPolynomial σ ℝ) ∈ restrictSupport ℝ {mon | Finsupp.weight ω mon ≤ k} := by
  rw [MvPolynomial.mem_restrictSupport_iff]
  intro mon hm
  have hm' : mon ∈ (C c : MvPolynomial σ ℝ).support := hm
  have h0 := MvPolynomial.support_monomial_subset hm'
  rw [Finset.mem_singleton] at h0
  subst h0
  simp

lemma mem_CX {σ : Type*} (ω : σ → ℕ) (c : ℝ) (p : σ) (k : ℕ) (h : ω p ≤ k) :
    (C c * X p : MvPolynomial σ ℝ) ∈ restrictSupport ℝ {mon | Finsupp.weight ω mon ≤ k} := by
  rw [C_mul_X_eq_monomial, MvPolynomial.mem_restrictSupport_iff]
  intro mon hm
  have hm' : mon ∈ (monomial (Finsupp.single p 1) c : MvPolynomial σ ℝ).support := hm
  have h0 := MvPolynomial.support_monomial_subset hm'
  rw [Finset.mem_singleton] at h0
  subst h0
  simpa [Finsupp.weight_single] using h

lemma mem_CXX {σ : Type*} (ω : σ → ℕ) (c : ℝ) (p q : σ) (k : ℕ) (h : ω p + ω q ≤ k) :
    (C c * X p * X q : MvPolynomial σ ℝ) ∈ restrictSupport ℝ {mon | Finsupp.weight ω mon ≤ k} := by
  have e : (C c * X p * X q : MvPolynomial σ ℝ) =
      monomial (Finsupp.single p 1 + Finsupp.single q 1) c := by
    rw [C_mul_X_eq_monomial, X, monomial_mul, mul_one]
  rw [e, MvPolynomial.mem_restrictSupport_iff]
  intro mon hm
  have hm' : mon ∈ (monomial (Finsupp.single p 1 + Finsupp.single q 1) c : MvPolynomial σ ℝ).support := hm
  have h0 := MvPolynomial.support_monomial_subset hm'
  rw [Finset.mem_singleton] at h0
  subst h0
  simpa [Finsupp.weight_single] using h

def Ptop (m : ℕ) (μ ν : Fin m → ℝ) (κ : Fin m → Fin m → ℝ) (α β s : ℝ) :
    MvPolynomial (Unit ⊕ Fin m) ℝ :=
  C α * X (Sum.inl ()) * X (Sum.inl ()) + C β * X (Sum.inl ()) +
    ∑ j, (C (μ j) * X (Sum.inl ()) * X (Sum.inr j) + C (ν j) * X (Sum.inr j)) +
    ∑ j, ∑ k, C (κ j k) * X (Sum.inr j) * X (Sum.inr k) + C s

lemma aeval_Ptop (m : ℕ) (μ ν : Fin m → ℝ) (κ : Fin m → Fin m → ℝ) (α β s x : ℝ) (zz : Fin m → ℝ) :
    aeval (Sum.elim (fun _ : Unit => x) zz) (Ptop m μ ν κ α β s) =
      α * x ^ 2 + β * x + ∑ j, (μ j * x + ν j) * zz j + ∑ j, ∑ k, κ j k * zz j * zz k + s := by
  simp only [Ptop, map_add, map_mul, map_sum, aeval_C, aeval_X, Sum.elim_inl, Sum.elim_inr]
  simp only [Algebra.algebraMap_self, RingHom.id_apply]
  congr 1
  congr 1
  congr 1
  · ring
  · exact Finset.sum_congr rfl fun j _ => by ring

def Pfam (m : ℕ) (τ γ μ ν : Fin m → ℝ) (κ : Fin m → Fin m → ℝ) (α β s : ℝ) :
    (i : Fin (m + 1)) → MvPolynomial (Unit ⊕ Fin i) ℝ :=
  Fin.lastCases (motive := fun i => MvPolynomial (Unit ⊕ Fin i) ℝ) (Ptop m μ ν κ α β s)
    (fun j => C (τ j) * X (Sum.inl ()) - C (γ j))

def wt (m : ℕ) (i : Fin (m + 1)) : ℕ := if i.val < m then 1 else 2

end OMA.S36

namespace OMA.S36
open Real Set MvPolynomial Module
open scoped NNReal Pointwise Finset Classical

lemma wt_cast (m : ℕ) (k : Fin (m + 1)) (h : k.val < m) : wt m k = 1 := by
  unfold wt; rw [if_pos h]

lemma wt_last (m : ℕ) : wt m (Fin.last m) = 2 := by
  unfold wt; rw [if_neg (by simp)]

lemma chart_ok (n : ℕ+) (m : ℕ) (τ γ μ ν : Fin m → ℝ) (κ : Fin m → Fin m → ℝ) (α β s y : ℝ)
    (hm : (m:ℝ) ≤ y) :
    OMA.AP4Counting.positiveCyclicPatch n 2 (9*y+9) (fun u =>
      ((((∏ i, max 0 (1-8*|τ i*u.val-γ i-round (τ i*u.val-γ i)|)) *
      max (Real.cos (2 * π * ((α*u.val^2+β*u.val+∑ i, (μ i*u.val+ν i)*round (τ i*u.val-γ i)+∑ i, ∑ j, κ i j*round (τ i*u.val-γ i)*round (τ j*u.val-γ j)) + s))) 0 : ℝ)) : ℂ)) := by
  refine ⟨m + 1, wt m, Pfam m τ γ μ ν κ α β s, bump m, ((8 * m + 7 : ℕ) : ℝ≥0), ?_, ?_, ?_,
    bump_mem m, bump_supp m, bump_lip m, ?_, ?_⟩
  · intro i j hij
    unfold wt
    split_ifs with h1 h2 <;> first | exact le_rfl | (exfalso; have : i.val ≤ j.val := hij; omega) | norm_num
  · intro i
    unfold wt
    split_ifs <;> simp
  · intro i
    refine Fin.lastCases ?_ (fun j => ?_) i
    · rw [wt_last]
      have hω : ∀ j : Fin m, (Sum.elim (fun _ : Unit => 1)
          (fun j : Fin (Fin.last m).val => wt m (j.castLE (Fin.last m).isLt.le))) (Sum.inr j) = 1 := by
        intro j
        exact wt_cast m _ j.isLt
      have hPf : Pfam m τ γ μ ν κ α β s (Fin.last m) = Ptop m μ ν κ α β s := by
        unfold Pfam; rw [Fin.lastCases_last]
      rw [hPf]
      unfold Ptop
      refine Submodule.add_mem _ (Submodule.add_mem _ (Submodule.add_mem _ (Submodule.add_mem _ ?_ ?_) ?_) ?_) ?_
      · exact mem_CXX _ _ _ _ _ (by simp)
      · exact mem_CX _ _ _ _ (by simp)
      · refine Submodule.sum_mem _ fun j _ => Submodule.add_mem _ ?_ ?_
        · exact mem_CXX _ _ _ _ _ (by rw [hω j]; simp)
        · exact mem_CX _ _ _ _ (by rw [hω j]; norm_num)
      · refine Submodule.sum_mem _ fun j _ => Submodule.sum_mem _ fun k _ => ?_
        exact mem_CXX _ _ _ _ _ (by rw [hω j, hω k])
      · exact mem_C _ _ _
    · rw [wt_cast m _ (by simp)]
      have hPf : Pfam m τ γ μ ν κ α β s j.castSucc = C (τ j) * X (Sum.inl ()) - C (γ j) := by
        unfold Pfam; rw [Fin.lastCases_castSucc]
      rw [hPf]
      exact Submodule.sub_mem _ (mem_CX _ _ _ _ (by simp)) (mem_C _ _ _)
  · have h1 : Real.log (2 + (((8 * m + 7 : ℕ) : ℝ≥0) : ℝ)) ≤ 8 * m + 8 := by
      have := Real.log_le_sub_one_of_pos (show (0:ℝ) < 2 + (((8 * m + 7 : ℕ) : ℝ≥0) : ℝ) by positivity)
      push_cast at this ⊢
      linarith
    push_cast at h1 ⊢
    linarith
  · intro u
    congr 1
    set x : ℝ := (u.val : ℝ) with hx
    set T : ℝ := α * x ^ 2 + β * x + ∑ j, (μ j * x + ν j) * (round (τ j * x - γ j) : ℝ) +
      ∑ j, ∑ k, κ j k * (round (τ j * x - γ j) : ℝ) * (round (τ k * x - γ k) : ℝ) + s with hT
    have hb : ∀ z : Fin (m + 1) → ℤ,
        bump m (fun i => (z i : ℝ) - aeval (Sum.elim (fun _ => x)
          (fun j : Fin i.val => (z (j.castLE i.isLt.le) : ℝ))) (Pfam m τ γ μ ν κ α β s i)) =
        (∏ j : Fin m, tent ((z j.castSucc : ℝ) - (τ j * x - γ j))) *
          bc ((z (Fin.last m) : ℝ) - (α * x ^ 2 + β * x + ∑ j, (μ j * x + ν j) * (z j.castSucc : ℝ) +
            ∑ j, ∑ k, κ j k * (z j.castSucc : ℝ) * (z k.castSucc : ℝ) + s)) := by
      intro z
      unfold bump
      congr 1
      · refine Finset.prod_congr rfl fun j _ => ?_
        congr 1
        have hPf : Pfam m τ γ μ ν κ α β s j.castSucc = C (τ j) * X (Sum.inl ()) - C (γ j) := by
          unfold Pfam; rw [Fin.lastCases_castSucc]
        dsimp only
        rw [hPf]
        simp
      · congr 1
        have hPf : Pfam m τ γ μ ν κ α β s (Fin.last m) = Ptop m μ ν κ α β s := by
          unfold Pfam; rw [Fin.lastCases_last]
        dsimp only
        rw [hPf]
        congr 1
        exact aeval_Ptop m μ ν κ α β s x (fun j : Fin m => (z j.castSucc : ℝ))
    let zs : Fin (m + 1) → ℤ := Fin.lastCases (round T) (fun j => round (τ j * x - γ j))
    have hzs1 : ∀ j : Fin m, zs j.castSucc = round (τ j * x - γ j) := fun j => by
      simp only [zs, Fin.lastCases_castSucc]
    have hzs2 : zs (Fin.last m) = round T := by simp only [zs, Fin.lastCases_last]
    rw [tsum_eq_single zs]
    · rw [hb zs, hzs2]
      simp only [hzs1]
      rw [← hT, bc_round T]
      apply congrArg (fun w : ℝ => ((w * max (Real.cos (2 * π * T)) 0 : ℝ) : ℂ))
      refine Finset.prod_congr rfl fun j _ => ?_
      unfold tent
      rw [abs_sub_comm]
    · intro z hz
      by_contra hne
      rw [hb z] at hne
      have h1 := left_ne_zero_of_mul hne
      have h2 := right_ne_zero_of_mul hne
      have hz1 : ∀ j : Fin m, z j.castSucc = round (τ j * x - γ j) := fun j =>
        int_eq_round _ _ (tent_supp _ (Finset.prod_ne_zero_iff.mp h1 j (Finset.mem_univ j)))
      simp only [hz1] at h2
      rw [← hT] at h2
      have hz2 : z (Fin.last m) = round T := int_eq_round _ _ (bc_supp _ h2)
      apply hz
      funext i
      refine Fin.lastCases ?_ (fun j => ?_) i
      · rw [hz2, hzs2]
      · rw [hz1, hzs1]

end OMA.S36

open Real

theorem bracket_quadratic_patch :
  ∀ (n : ℕ+) (y : ℝ) (f : ZMod n → ℂ) (m : ℕ) (τ γ μ ν : Fin m → ℝ) (κ : Fin m → Fin m → ℝ) (α β : ℝ), (m:ℝ) ≤ y →
 exp (-y) ≤ ‖𝔼 x : ZMod n, f x*star (((∏ i, max 0 (1-8*|τ i*x.val-γ i-round (τ i*x.val-γ i)|) : ℝ) : ℂ)*Complex.exp ((2*π*(α*x.val^2+β*x.val+∑ i, (μ i*x.val+ν i)*round (τ i*x.val-γ i)+∑ i, ∑ j, κ i j*round (τ i*x.val-γ i)*round (τ j*x.val-γ j)) : ℝ)*Complex.I))‖ →
 ∃ g, OMA.AP4Counting.positiveCyclicPatch n 2 (9*y+9) g ∧ exp (-(9*y+9)) ≤ ‖𝔼 x, f x*star (g x)‖ := by
  intro n y f m τ γ μ ν κ α β hm hΨ
  obtain ⟨s, hs⟩ := OMA.S36.phase_patch f
    (fun x : ZMod n => ∏ i, max 0 (1-8*|τ i*x.val-γ i-round (τ i*x.val-γ i)|))
    (fun x : ZMod n => α*x.val^2+β*x.val+∑ i, (μ i*x.val+ν i)*round (τ i*x.val-γ i)+∑ i, ∑ j, κ i j*round (τ i*x.val-γ i)*round (τ j*x.val-γ j))
  have h1 := le_trans hΨ hs
  have hy : (0:ℝ) ≤ y := le_trans (Nat.cast_nonneg m) hm
  have h4 : 4 * Real.exp (-(9*y+9)) ≤ Real.exp (-y) := by
    have e : Real.exp (-y) = Real.exp (8*y+9) * Real.exp (-(9*y+9)) := by
      rw [← Real.exp_add]; congr 1; ring
    rw [e]
    have h5 : (4:ℝ) ≤ Real.exp (8*y+9) := by
      have := Real.add_one_le_exp (8*y+9)
      linarith
    exact mul_le_mul_of_nonneg_right h5 (Real.exp_nonneg _)
  refine ⟨_, OMA.S36.chart_ok n m τ γ μ ν κ α β s y hm, ?_⟩
  linarith

namespace OMA.AP4Counting

section
open Finset Module
open scoped Pointwise
theorem e142L108
    (hintegration : cyclicBracketIntegration)
    (hmodel : ∀ U : Finset (Fin 2 → ℤ), U.Nonempty →
      ∃ (m : ℕ+) (J : Finset (Fin 2 → ℤ)) (F : (Fin 2 → ℤ) → ZMod m),
        J ⊆ U ∧ U.card ≤ 2*6*J.card ∧
        IsAddFreimanIso 6 (J : Set (Fin 2 → ℤ)) (J.image F : Set (ZMod m)) F ∧
        (m : ℝ) ≤ 2*((U-U).card/(U.card : ℝ))^(2*6)*U.card)
    (hbasis : ∀ (n : ℕ+) (r : ℕ) (L : (Fin r → ℤ) →+ ZMod n) (R : Fin r → ℕ),
      Set.InjOn L (symmetricIntegerBox R : Set (Fin r → ℤ)) →
      ∃ b : Basis (Fin r) ℤ L.toIntLinearMap.ker, ∀ i j,
        |((b i).val j : ℝ)| ≤
          ((r : ℝ)*(2 : ℝ)^(r^2+2*r)/((symmetricIntegerBox R).card/(n : ℝ)))*
            ((R j : ℝ)+1)) :
    ∃ K : ℕ, 2 ≤ K ∧ ∀ (n : ℕ+) (p : ℝ), 2 ≤ p →
      ∀ f : ZMod n → ℂ, (∀ x, ‖f x‖ ≤ 1) →
      Real.exp ((p+(K : ℝ))^K) ≤ (n : ℝ) →
      Real.exp (-p)^8 ≤ complexCubicEnergy f →
      ∃ g : ZMod n → ℂ, positiveCyclicPatch n 2 ((p+(K : ℝ))^K) g ∧
        Real.exp (-((p+(K : ℝ))^K)) ≤ ‖𝔼 x : ZMod n, f x*star (g x)‖ := by
  obtain ⟨J,hJ,hintegrate⟩ := hintegration
  let C : ℝ := (2 : ℝ)^420*(1000000 : ℝ)^20
  have hC1 : 1 ≤ C := by
    dsimp [C]
    simpa only [one_mul] using mul_le_mul
      (one_le_pow₀ (by norm_num : (1 : ℝ) ≤ 2))
      (one_le_pow₀ (by norm_num : (1 : ℝ) ≤ 1000000))
      (by norm_num : (0 : ℝ) ≤ 1) (by positivity : (0 : ℝ) ≤ 2^420)
  have hC : 0 ≤ C := le_trans (by norm_num) hC1
  obtain ⟨K,hK,hbudget⟩ := e142L132 C 20 J hC
  refine ⟨K,hK,?_⟩
  intro n p hp f hf hn hE
  let y := C*(p+1)^20
  let Y := (p+(K : ℝ))^K
  let B := (y+(J : ℝ))^J
  have hp0 : 0 ≤ p := by linarith only [hp]
  have hy2 : 2 ≤ y := by
    have hpow : p+1 ≤ (p+1)^20 := by
      simpa only [pow_one] using pow_le_pow_right₀
        (by linarith only [hp] : (1 : ℝ) ≤ p+1) (by decide : 1 ≤ 20)
    have hmul := mul_le_mul_of_nonneg_right hC1 (by positivity : (0 : ℝ) ≤ (p+1)^20)
    calc
      2 ≤ p+1 := by linarith only [hp]
      _ ≤ (p+1)^20 := hpow
      _ ≤ C*(p+1)^20 := by simpa only [one_mul] using hmul
  have hy0 : 0 ≤ y := by linarith only [hy2]
  have hB0 : 0 ≤ B := by dsimp [B]; positivity
  have hbudget' : 16*(B+2) ≤ Y := hbudget p hp
  have hBY : B ≤ Y := by linarith only [hbudget',hB0]
  have hnB : Real.exp ((y+(J : ℝ))^J) ≤ (n : ℝ) :=
    (Real.exp_le_exp.mpr hBY).trans hn
  have hyeq : (2 : ℝ)^420*(1000000*(p+1))^20 = y := by
    dsimp [y,C]
    rw [mul_pow,mul_assoc]
  have hchart := e142L33 f hf p hp0 hE hmodel (hbasis n)
  dsimp only at hchart
  rw [hyeq] at hchart
  obtain ⟨S,r,t,c,b,a,u,hS,hSm,hr,htc,hcorr⟩ := hchart
  obtain ⟨m,τ,γ,μ,ν,κ,α,β,hm,hquad⟩ :=
    hintegrate n y f S r t c b a u hy2 hnB hf hSm hr htc (by
      simpa only [cyclicBracketCoordinate,centeredUnitRepresentative,
        e142L440] using hcorr)
  obtain ⟨g, hpatch, hgain⟩ := bracket_quadratic_patch n B f m τ γ μ ν κ α β hm hquad
  have hBY9 : 9*B+9 ≤ Y := by linarith only [hbudget', hB0]
  exact ⟨g, e142L343 hpatch hBY9, (Real.exp_le_exp.mpr (neg_le_neg hBY9)).trans hgain⟩
end

end OMA.AP4Counting

namespace OMAU3
open Real Finset
def ee (x : ℝ) : ℂ := Complex.exp (((2*π*x : ℝ) : ℂ) * Complex.I)
theorem ee_add (x y : ℝ) : ee (x+y) = ee x * ee y := by
  unfold ee; rw [← Complex.exp_add]; congr 1; push_cast; ring
theorem ee_zero : ee 0 = 1 := by simp [ee]
theorem ee_norm (x : ℝ) : ‖ee x‖ = 1 := by unfold ee; exact Complex.norm_exp_ofReal_mul_I _
theorem ee_star (x : ℝ) : star (ee x) = ee (-x) := by
  unfold ee
  rw [Complex.star_def, ← Complex.exp_conj]; congr 1
  rw [map_mul, Complex.conj_ofReal, Complex.conj_I]; push_cast; ring
variable {G : Type*} [AddCommGroup G] [Fintype G] [DecidableEq G]
theorem exists_good (R : G → ℂ) (Gd : Finset G) (M k : ℝ) (hM : 0 < M) (hk : 0 < k)
    (hR : ∀ s, ‖R s‖ ≤ M) (hbad : (#(univ \ Gd) : ℝ) ≤ k/4 * Fintype.card G)
    (hS : k * M * Fintype.card G ≤ ‖∑ s, R s‖) : ∃ s ∈ Gd, k/2*M ≤ ‖R s‖ := by
  by_contra hc
  push Not at hc
  have hn : (0:ℝ) < Fintype.card G := by exact_mod_cast Fintype.card_pos
  have h1 : ‖∑ s, R s‖ ≤ ∑ s, ‖R s‖ := norm_sum_le _ _
  have h2 : ∑ s, ‖R s‖ = ∑ s ∈ univ \ Gd, ‖R s‖ + ∑ s ∈ Gd, ‖R s‖ :=
    (sum_sdiff (subset_univ Gd)).symm
  have h3 : ∑ s ∈ univ \ Gd, ‖R s‖ ≤ #(univ \ Gd) * M := by
    rw [← nsmul_eq_mul]; exact sum_le_card_nsmul _ _ _ (fun s _ => hR s)
  have h4 : ∑ s ∈ Gd, ‖R s‖ ≤ #Gd * (k/2*M) := by
    rw [← nsmul_eq_mul]; exact sum_le_card_nsmul _ _ _ (fun s hs => (hc s hs).le)
  have h5 : (#Gd : ℝ) ≤ Fintype.card G := by exact_mod_cast card_le_univ Gd
  have h6 : (#Gd : ℝ) * (k/2*M) ≤ Fintype.card G * (k/2*M) := by gcongr
  have h7 : (#(univ \ Gd) : ℝ) * M ≤ k/4 * Fintype.card G * M := by gcongr
  have : 0 < k * M * Fintype.card G := by positivity
  nlinarith
theorem exists_avg (R : G → ℝ) (k : ℝ) (hS : k * Fintype.card G ≤ ∑ s, R s) : ∃ s, k ≤ R s := by
  by_contra hc
  push Not at hc
  have : ∑ s, R s < ∑ _s : G, k := sum_lt_sum_of_nonempty univ_nonempty (fun s _ => hc s)
  rw [sum_const, card_univ, nsmul_eq_mul] at this
  linarith
structure Loc (ν P L : G → ℝ) : Prop where
  nn : ∀ p, 0 ≤ ν p
  sub : ∀ p q, ν (p-q) ≤ ν p + ν q
  add : ∀ p q, ν (p+q) ≤ ν p + ν q
  Padd : ∀ p q, ν p + ν q < 1/2 → P (p+q) = P p + P q
  Psub : ∀ p q, ν p + ν q < 1/2 → P (p-q) = P p - P q
  Ladd : ∀ p q, ν p + ν q < 1/2 → L (p+q) = L p + L q
  Lsub : ∀ p q, ν p + ν q < 1/2 → L (p-q) = L p - L q
def vv (ν : G → ℝ) (N : ℝ) (q : G) : ℝ := max 0 (1 - N * ν q)
theorem vv_nn (ν : G → ℝ) (N : ℝ) (q : G) : 0 ≤ vv ν N q := le_max_left _ _
theorem vv_le {ν : G → ℝ} {N : ℝ} (hN : 0 ≤ N) (hν : ∀ p, 0 ≤ ν p) (q : G) : vv ν N q ≤ 1 := by
  unfold vv; refine max_le (by norm_num) ?_
  have := mul_nonneg hN (hν q); linarith
theorem vv_supp {ν : G → ℝ} {N : ℝ} (hN : 0 < N) {q : G} (h : vv ν N q ≠ 0) : ν q < 1/N := by
  by_contra hc
  push Not at hc
  apply h
  unfold vv
  refine max_eq_left ?_
  rw [div_le_iff₀ hN] at hc; linarith
theorem vv_lip {ν P L : G → ℝ} (h : Loc ν P L) {N : ℝ} (hN : 0 ≤ N) (q p : G) : |vv ν N q - vv ν N (q-p)| ≤ N * ν p := by
  unfold vv
  have h1 := mul_le_mul_of_nonneg_left (h.sub q p) hN
  have h2 := h.add (q-p) p
  rw [sub_add_cancel] at h2
  have h2 := mul_le_mul_of_nonneg_left h2 hN
  have h3 := mul_nonneg hN (h.nn p)
  rw [abs_le]
  rcases max_cases 0 (1 - N * ν q) with ⟨a, _⟩ | ⟨a, _⟩ <;> rcases max_cases 0 (1 - N * ν (q-p)) with ⟨b, _⟩ | ⟨b, _⟩ <;>
    rw [a, b] <;> constructor <;> linarith
theorem sym {ν P L : G → ℝ} (h : Loc ν P L) {N : ℝ} (hN : 32 ≤ N) (A B : G → ℂ) (hA : ∀ x, ‖A x‖ ≤ 1) (hB : ∀ x, ‖B x‖ ≤ 1)
    (V c : ℝ) (hV : V = ∑ q, vv ν N q) (hV0 : 0 < V) (hc : 0 < c)
    (hS : c * V^2 ≤ ‖∑ q, ∑ q', (vv ν N q : ℂ) * vv ν N q' * A q * B q' * ee (P q * L q' - P q' * L q)‖) :
    ∃ D : Finset G, (∀ d ∈ D, ν d ≤ 2/N) ∧ c^2/2 * V ≤ #D ∧
      ∀ d ∈ D, ∀ p, ν p ≤ 1/32 → ‖1 - ee (P p * L d - P d * L p)‖ * (c^2/2*V) ≤ Fintype.card G * (N * ν p) := by
  have hN0 : (0:ℝ) < N := by linarith
  have hN1 : 1/N ≤ 1/32 := one_div_le_one_div_of_le (by norm_num) hN
  set v := vv ν N with hv
  have v0 : ∀ q, 0 ≤ v q := vv_nn ν N
  have v1 : ∀ q, v q ≤ 1 := vv_le hN0.le h.nn
  have vs : ∀ q, v q ≠ 0 → ν q < 1/N := fun q hq => vv_supp hN0 hq
  let I : G → ℂ := fun q => ∑ q', (v q' : ℂ) * B q' * ee (P q * L q' - P q' * L q)
  have nv : ∀ q, ‖(v q : ℂ)‖ = v q := fun q => by rw [Complex.norm_real, Real.norm_of_nonneg (v0 q)]
  have s1 : c * V^2 ≤ ∑ q, v q * ‖I q‖ := by
    refine hS.trans ((norm_sum_le _ _).trans (sum_le_sum fun q _ => ?_))
    have : ∑ q', (v q : ℂ) * v q' * A q * B q' * ee (P q * L q' - P q' * L q) = (v q : ℂ) * A q * I q := by
      simp only [I, mul_sum]; exact sum_congr rfl fun q' _ => by ring
    rw [this, norm_mul, norm_mul, nv]
    exact mul_le_mul_of_nonneg_right (by nlinarith [v0 q, hA q]) (norm_nonneg _)
  have s2 : (∑ q, v q * ‖I q‖)^2 ≤ V * ∑ q, v q * ‖I q‖^2 := by
    have := sum_mul_sq_le_sq_mul_sq univ (fun q => √(v q)) (fun q => √(v q) * ‖I q‖)
    simp only [← mul_assoc, Real.mul_self_sqrt (v0 _), mul_pow, Real.sq_sqrt (v0 _)] at this
    rw [hV]; exact this
  have s3 : c^2 * V^3 ≤ ∑ q, v q * ‖I q‖^2 := by
    have : (c*V^2)^2 ≤ V * ∑ q, v q * ‖I q‖^2 := (pow_le_pow_left₀ (by positivity) s1 2).trans s2
    have : V * (c^2*V^3) ≤ V * ∑ q, v q * ‖I q‖^2 := by nlinarith
    exact le_of_mul_le_mul_left this hV0
  let J : G → ℂ := fun d => ∑ q, (v q : ℂ) * ee (P q * L d - P d * L q)
  have Jle : ∀ d, ‖J d‖ ≤ V := by
    intro d
    rw [hV]
    refine (norm_sum_le _ _).trans (sum_le_sum fun q _ => ?_)
    rw [norm_mul, nv, ee_norm, mul_one]
  have s4 : ((∑ q, v q * ‖I q‖^2 : ℝ) : ℂ) = ∑ q'', ∑ q', (v q' : ℂ) * v q'' * B q' * star (B q'') * J (q' - q'') := by
    have : ∀ q, ((v q * ‖I q‖^2 : ℝ) : ℂ) = ∑ q'', ∑ q', (v q' : ℂ) * v q'' * B q' * star (B q'') * ((v q : ℂ) * ee (P q * L (q'-q'') - P (q'-q'') * L q)) := by
      intro q
      have e : ((v q * ‖I q‖^2 : ℝ) : ℂ) = (v q : ℂ) * (I q * star (I q)) := by
        rw [Complex.star_def, Complex.mul_conj, Complex.normSq_eq_norm_sq]; push_cast; ring
      rw [e]
      simp only [I]
      rw [star_sum, sum_mul_sum, sum_comm, mul_sum]
      refine sum_congr rfl fun q'' _ => ?_
      rw [mul_sum]
      refine sum_congr rfl fun q' _ => ?_
      by_cases h1 : v q' = 0
      · simp [h1]
      by_cases h2 : v q'' = 0
      · simp [h2]
      have hs : ν q' + ν q'' < 1/2 := by have := vs _ h1; have := vs _ h2; linarith
      rw [h.Psub _ _ hs, h.Lsub _ _ hs, star_mul', star_mul', ee_star]
      have : P q * (L q' - L q'') - (P q' - P q'') * L q = (P q * L q' - P q' * L q) + -(P q * L q'' - P q'' * L q) := by ring
      rw [this, ee_add, Complex.star_def, Complex.conj_ofReal]; ring
    rw [Complex.ofReal_sum]
    simp_rw [this]
    rw [sum_comm]
    refine sum_congr rfl fun q'' _ => ?_
    rw [sum_comm]
    refine sum_congr rfl fun q' _ => ?_
    rw [← mul_sum]
  have s5 : c^2 * V^3 ≤ ∑ q'', v q'' * ∑ q', v q' * ‖J (q'-q'')‖ := by
    have : ∑ q, v q * ‖I q‖^2 ≤ ‖((∑ q, v q * ‖I q‖^2 : ℝ) : ℂ)‖ := by
      rw [Complex.norm_real]; exact le_abs_self _
    refine s3.trans (this.trans ?_)
    rw [s4]
    refine (norm_sum_le _ _).trans (sum_le_sum fun q'' _ => ?_)
    rw [mul_sum]
    refine (norm_sum_le _ _).trans (sum_le_sum fun q' _ => ?_)
    rw [norm_mul, norm_mul, norm_mul, norm_mul, nv, nv, norm_star]
    have a1 := hB q'
    have a2 := hB q''
    have : v q' * v q'' * ‖B q'‖ * ‖B q''‖ ≤ v q' * v q'' * 1 * 1 := by
      have := v0 q'
      have := v0 q''
      gcongr
    calc _ ≤ v q' * v q'' * 1 * 1 * ‖J (q'-q'')‖ := by gcongr
      _ = _ := by ring
  obtain ⟨q0, hq0, hq⟩ : ∃ q0, v q0 ≠ 0 ∧ c^2 * V^2 ≤ ∑ q', v q' * ‖J (q'-q0)‖ := by
    by_contra hcon
    push Not at hcon
    have : ∑ q'', v q'' * ∑ q', v q' * ‖J (q'-q'')‖ < ∑ q'', v q'' * (c^2*V^2) := by
      obtain ⟨q1, hq1⟩ : ∃ q, v q ≠ 0 := by
        by_contra hz; push Not at hz
        rw [hV] at hV0; simp [hz] at hV0
      refine sum_lt_sum (fun q _ => ?_) ⟨q1, mem_univ _, ?_⟩
      · by_cases hq : v q = 0
        · simp [hq]
        · exact mul_le_mul_of_nonneg_left (hcon q hq).le (v0 q)
      · exact mul_lt_mul_of_pos_left (hcon q1 hq1) (lt_of_le_of_ne (v0 q1) (Ne.symm hq1))
    rw [← sum_mul, ← hV] at this
    nlinarith
  let D := (univ : Finset G).filter (fun d => v (d+q0) ≠ 0 ∧ c^2/2*V ≤ ‖J d‖)
  have Dν : ∀ d ∈ D, ν d ≤ 2/N := by
    intro d hd
    have hd' := (mem_filter.mp hd).2.1
    have h1 := vs _ hd'
    have h2 := vs _ hq0
    have h3 := h.sub (d+q0) q0
    rw [add_sub_cancel_right] at h3
    have : 2/N = 1/N + 1/N := by ring
    linarith
  refine ⟨D, Dν, ?_, ?_⟩
  · have e1 : ∑ q', v q' * ‖J (q'-q0)‖ = ∑ d, v (d+q0) * ‖J d‖ :=
      (Fintype.sum_equiv (Equiv.addRight q0) _ _ (fun d => by simp)).symm
    rw [e1] at hq
    have e2 : ∀ d, v (d+q0) * ‖J d‖ ≤ (if d ∈ D then V else 0) + v (d+q0) * (c^2/2*V) := by
      intro d
      have i1 := v0 (d+q0)
      have i2 := v1 (d+q0)
      have i3 := Jle d
      have i4 := norm_nonneg (J d)
      split_ifs with hd
      · have : v (d+q0) * ‖J d‖ ≤ 1 * V := by gcongr
        have : 0 ≤ v (d+q0) * (c^2/2*V) := by positivity
        linarith
      · by_cases hz : v (d+q0) = 0
        · simp [hz]
        · have : ‖J d‖ < c^2/2*V := by
            by_contra hcc; push Not at hcc
            exact hd (mem_filter.mpr ⟨mem_univ _, hz, hcc⟩)
          rw [zero_add]; gcongr
    have e3 : ∑ d, v (d+q0) = V := by
      rw [hV]; exact Fintype.sum_equiv (Equiv.addRight q0) _ _ (fun d => by simp)
    have e4 := hq.trans (sum_le_sum fun d _ => e2 d)
    rw [sum_add_distrib, ← sum_mul, e3, sum_ite_mem, univ_inter, sum_const, nsmul_eq_mul] at e4
    have : V * (c^2/2*V) ≤ V * #D := by nlinarith
    exact le_of_mul_le_mul_left this hV0
  · intro d hd p hp
    have hJ := (mem_filter.mp hd).2.2
    have hdν := Dν d hd
    have key : (1 - ee (P p * L d - P d * L p)) * J d = ∑ q, ((v q - v (q-p) : ℝ) : ℂ) * ee (P q * L d - P d * L q) := by
      have e1 : ee (P p * L d - P d * L p) * J d = ∑ q, (v (q-p) : ℂ) * ee (P q * L d - P d * L q) := by
        have : ∑ q, (v (q-p) : ℂ) * ee (P q * L d - P d * L q) = ∑ q, (v q : ℂ) * ee (P (q+p) * L d - P d * L (q+p)) :=
          (Fintype.sum_equiv (Equiv.addRight p) _ _ (fun d => by simp)).symm
        rw [this]
        simp only [J, mul_sum]
        refine sum_congr rfl fun q _ => ?_
        by_cases h1 : v q = 0
        · simp [h1]
        have hs : ν q + ν p < 1/2 := by have := vs _ h1; linarith
        rw [h.Padd _ _ hs, h.Ladd _ _ hs]
        have : (P q + P p) * L d - P d * (L q + L p) = (P p * L d - P d * L p) + (P q * L d - P d * L q) := by ring
        rw [this, ee_add]; ring
      rw [sub_mul, one_mul, e1]
      simp only [J]
      rw [← sum_sub_distrib]
      refine sum_congr rfl fun q _ => ?_
      push_cast; ring
    calc _ ≤ ‖1 - ee (P p * L d - P d * L p)‖ * ‖J d‖ := by gcongr
      _ = ‖∑ q, ((v q - v (q-p) : ℝ) : ℂ) * ee (P q * L d - P d * L q)‖ := by rw [← norm_mul, key]
      _ ≤ ∑ q : G, N * ν p := by
        refine (norm_sum_le _ _).trans (sum_le_sum fun q _ => ?_)
        rw [norm_mul, ee_norm, mul_one, Complex.norm_real]
        exact vv_lip h hN0.le q p
      _ = _ := by rw [sum_const, card_univ, nsmul_eq_mul]
theorem norm_char (ψ : AddChar G ℂ) (x : G) : ‖ψ x‖ = 1 := AddChar.norm_apply ψ x
theorem pars (a : G → ℂ) (ha : ∀ x, ‖a x‖ ≤ 1) :
    ∑ ψ : AddChar G ℂ, ‖∑ q, a q * ψ q‖^2 ≤ (Fintype.card G : ℝ)^2 := by
  have e : (∑ ψ : AddChar G ℂ, ((‖∑ q, a q * ψ q‖^2 : ℝ) : ℂ)) = ∑ q, (Fintype.card G : ℂ) * (a q * star (a q)) := by
    have e1 : ∀ ψ : AddChar G ℂ, ((‖∑ q, a q * ψ q‖^2 : ℝ) : ℂ) = ∑ q, ∑ q', a q * star (a q') * ψ (q - q') := by
      intro ψ
      have : ((‖∑ q, a q * ψ q‖^2 : ℝ) : ℂ) = (∑ q, a q * ψ q) * star (∑ q, a q * ψ q) := by
        rw [Complex.star_def, Complex.mul_conj, Complex.normSq_eq_norm_sq]
      rw [this, star_sum, sum_mul_sum]
      refine sum_congr rfl fun q _ => sum_congr rfl fun q' _ => ?_
      rw [sub_eq_add_neg, AddChar.map_add_eq_mul, AddChar.map_neg_eq_conj, star_mul', Complex.star_def]
      ring
    simp_rw [e1]
    rw [sum_comm]
    refine sum_congr rfl fun q _ => ?_
    rw [sum_comm]
    simp_rw [← mul_sum, AddChar.sum_apply_eq_ite]
    simp [sub_eq_zero]
    ring
  have e2 : ∑ ψ : AddChar G ℂ, ‖∑ q, a q * ψ q‖^2 = ∑ q, (Fintype.card G : ℝ) * ‖a q‖^2 := by
    have h3 : ∀ q, (Fintype.card G : ℂ) * (a q * star (a q)) = (((Fintype.card G : ℝ) * ‖a q‖^2 : ℝ) : ℂ) := by
      intro q
      rw [Complex.star_def, Complex.mul_conj, Complex.normSq_eq_norm_sq]; push_cast; ring
    simp_rw [h3] at e
    exact_mod_cast e
  rw [e2]
  calc ∑ q, (Fintype.card G : ℝ) * ‖a q‖^2 ≤ ∑ q : G, (Fintype.card G : ℝ) * 1 := by
        gcongr with q; exact pow_le_one₀ (norm_nonneg _) (ha q)
    _ = _ := by simp; ring
theorem fourier (F : G → ℂ) (g : G → ℂ) (H : G → ℂ) (hg : ∀ x, ‖g x‖ ≤ 1) (hH : ∀ x, ‖H x‖ ≤ 1) (T : ℝ)
    (hT : T * Fintype.card G ≤ ‖∑ p, ∑ q, F p * g q * H (q-p)‖) :
    ∃ ψ : AddChar G ℂ, T ≤ ‖∑ p, F p * ψ p‖ := by
  by_contra hc
  push Not at hc
  have hn : (0:ℝ) < Fintype.card G := by exact_mod_cast Fintype.card_pos
  have inv : ∀ x, (Fintype.card G : ℂ) * H x = ∑ ψ : AddChar G ℂ, (∑ s, H s * ψ s) * ψ (-x) := by
    intro x
    simp_rw [sum_mul]
    rw [sum_comm]
    have : ∀ s, ∑ ψ : AddChar G ℂ, H s * ψ s * ψ (-x) = H s * ∑ ψ : AddChar G ℂ, ψ (s - x) := by
      intro s; rw [mul_sum]; refine sum_congr rfl fun ψ _ => ?_
      rw [sub_eq_add_neg, AddChar.map_add_eq_mul]; ring
    simp_rw [this, AddChar.sum_apply_eq_ite]
    simp [sub_eq_zero]; ring
  have id1 : (Fintype.card G : ℂ) * ∑ p, ∑ q, F p * g q * H (q-p) =
     ∑ ψ : AddChar G ℂ, (∑ p, F p * ψ p) * ((∑ q, g q * ψ (-q)) * (∑ s, H s * ψ s)) := by
    have : ∀ p q, (Fintype.card G : ℂ) * (F p * g q * H (q-p)) =
       ∑ ψ : AddChar G ℂ, (F p * ψ p) * (g q * ψ (-q)) * (∑ s, H s * ψ s) := by
      intro p q
      have h := inv (q-p)
      calc _ = F p * g q * ((Fintype.card G : ℂ) * H (q-p)) := by ring
        _ = _ := by
          rw [h, mul_sum]
          refine sum_congr rfl fun ψ _ => ?_
          rw [neg_sub, sub_eq_add_neg, AddChar.map_add_eq_mul]; ring
    simp_rw [mul_sum, this]
    simp_rw [← mul_sum]
    rw [sum_congr rfl (fun p _ => sum_comm), sum_comm]
    refine sum_congr rfl fun ψ _ => ?_
    simp_rw [← sum_mul, ← mul_sum]
    rw [← sum_mul]; ring
  have parsg : ∑ ψ : AddChar G ℂ, ‖∑ q, g q * ψ (-q)‖^2 ≤ (Fintype.card G : ℝ)^2 := by
    have := pars (fun x => g (-x)) (fun x => hg _)
    refine le_trans (le_of_eq (sum_congr rfl fun ψ _ => ?_)) this
    congr 2
    exact Fintype.sum_equiv (Equiv.neg G) _ _ (fun x => by simp)
  have parsH := pars H hH
  have cs : (∑ ψ : AddChar G ℂ, ‖∑ q, g q * ψ (-q)‖ * ‖∑ s, H s * ψ s‖) ≤ (Fintype.card G : ℝ)^2 := by
    have h1 : ∀ ψ : AddChar G ℂ, ‖∑ q, g q * ψ (-q)‖ * ‖∑ s, H s * ψ s‖ ≤
      (‖∑ q, g q * ψ (-q)‖^2 + ‖∑ s, H s * ψ s‖^2)/2 := fun ψ => by
        nlinarith [sq_nonneg (‖∑ q, g q * ψ (-q)‖ - ‖∑ s, H s * ψ s‖)]
    calc _ ≤ ∑ ψ : AddChar G ℂ, (‖∑ q, g q * ψ (-q)‖^2 + ‖∑ s, H s * ψ s‖^2)/2 := sum_le_sum fun ψ _ => h1 ψ
      _ = ((∑ ψ : AddChar G ℂ, ‖∑ q, g q * ψ (-q)‖^2) + ∑ ψ : AddChar G ℂ, ‖∑ s, H s * ψ s‖^2)/2 := by
        rw [← sum_div, sum_add_distrib]
      _ ≤ _ := by linarith
  obtain ⟨M, hM0, hM1, hM2⟩ : ∃ M : ℝ, 0 ≤ M ∧ M < T ∧ ∀ ψ : AddChar G ℂ, ‖∑ p, F p * ψ p‖ ≤ M := by
    obtain ⟨ψ0, _, h0⟩ := exists_max_image (univ : Finset (AddChar G ℂ)) (fun ψ => ‖∑ p, F p * ψ p‖) ⟨0, mem_univ _⟩
    exact ⟨_, norm_nonneg _, hc ψ0, fun ψ => h0 ψ (mem_univ _)⟩
  have b : (Fintype.card G : ℝ) * ‖∑ p, ∑ q, F p * g q * H (q-p)‖ ≤ M * (Fintype.card G : ℝ)^2 := by
    have : (Fintype.card G : ℝ) * ‖∑ p, ∑ q, F p * g q * H (q-p)‖ = ‖(Fintype.card G : ℂ) * ∑ p, ∑ q, F p * g q * H (q-p)‖ := by
      rw [norm_mul]; simp
    rw [this, id1]
    refine (norm_sum_le _ _).trans ?_
    calc _ ≤ ∑ ψ : AddChar G ℂ, M * (‖∑ q, g q * ψ (-q)‖ * ‖∑ s, H s * ψ s‖) := by
          refine sum_le_sum fun ψ _ => ?_
          rw [norm_mul, norm_mul]
          exact mul_le_mul_of_nonneg_right (hM2 ψ) (by positivity)
      _ ≤ _ := by rw [← mul_sum]; gcongr
  have : T * (Fintype.card G:ℝ)^2 ≤ M * (Fintype.card G:ℝ)^2 := by nlinarith
  have := le_of_mul_le_mul_right this (by positivity)
  linarith
theorem first {ν P L : G → ℝ} (h : Loc ν P L) {N : ℝ} (hN : 32 ≤ N) (f f2 C : G → ℂ) (hf : ∀ x, ‖f x‖ ≤ 1)
    (hf2 : ∀ x, ‖f2 x‖ ≤ 1) (hC : ∀ x, ‖C x‖ ≤ 1) (ξ val : G → ℝ) (Gd : Finset G) (η k : ℝ) (hk : 0 < k)
    (hξ : ∀ a w, C (a-w) ≠ 0 → ν w ≤ 1/8 → ξ (a-w) = ξ a - L w)
    (hval : ∀ s ∈ Gd, ∀ w, ν w ≤ η → val (s+w) = val s + P w) (hη : 2/N ≤ η)
    (hS : k * (Fintype.card G : ℝ)^2 ≤ ‖∑ x, ∑ z, f x * (f2 z * C (z-x) * ee (-(val x * ξ (z-x))))‖)
    (hbad : (#(univ \ Gd) : ℝ) ≤ k^2/4 * Fintype.card G)
    (V : ℝ) (hV : V = ∑ q, vv ν N q) (hV0 : 0 < V) :
    ∃ A B : G → ℂ, (∀ x, ‖A x‖ ≤ 1) ∧ (∀ x, ‖B x‖ ≤ 1) ∧
      k^2/2 * V^2 ≤ ‖∑ q, ∑ q', (vv ν N q : ℂ) * vv ν N q' * A q * B q' * ee (P q * L q' - P q' * L q)‖ := by
  have hN0 : (0:ℝ) < N := by linarith
  have hN1 : 1/N ≤ 1/32 := one_div_le_one_div_of_le (by norm_num) hN
  have hn : (0:ℝ) < Fintype.card G := by exact_mod_cast Fintype.card_pos
  set v := vv ν N with hv
  have v0 : ∀ q, 0 ≤ v q := vv_nn ν N
  have vs : ∀ q, v q ≠ 0 → ν q < 1/N := fun q hq => vv_supp hN0 hq
  have nv : ∀ q, ‖(v q : ℂ)‖ = v q := fun q => by rw [Complex.norm_real, Real.norm_of_nonneg (v0 q)]
  let φ : G → G → ℂ := fun x z => f2 z * C (z-x) * ee (-(val x * ξ (z-x)))
  have φ1 : ∀ x z, ‖φ x z‖ ≤ 1 := by
    intro x z
    simp only [φ]
    rw [norm_mul, norm_mul, ee_norm, mul_one]
    exact mul_le_one₀ (hf2 _) (norm_nonneg _) (hC _)
  let I : G → G → ℂ := fun x z0 => ∑ q, (v q : ℂ) * φ x (z0+q)
  have t1 : ∀ x, ∑ z0, I x z0 = (V : ℂ) * ∑ z, φ x z := by
    intro x
    simp only [I]
    rw [sum_comm, hV, Complex.ofReal_sum, sum_mul]
    refine sum_congr rfl fun q _ => ?_
    rw [← mul_sum]
    congr 1
    exact Fintype.sum_equiv (Equiv.addRight q) _ _ (fun _ => rfl)
  have t2 : V * k * (Fintype.card G : ℝ)^2 ≤ ∑ z0, ∑ x, ‖I x z0‖ := by
    rw [sum_comm]
    calc V * k * (Fintype.card G : ℝ)^2 = V * (k * (Fintype.card G : ℝ)^2) := by ring
      _ ≤ V * ‖∑ x, ∑ z, f x * φ x z‖ := by gcongr
      _ = ‖∑ x, f x * ∑ z0, I x z0‖ := by
        rw [← Real.norm_of_nonneg hV0.le, ← Complex.norm_real, ← norm_mul, mul_sum]
        congr 1
        refine sum_congr rfl fun x _ => ?_
        rw [t1, ← mul_sum]; ring
      _ ≤ _ := by
        refine (norm_sum_le _ _).trans (sum_le_sum fun x _ => ?_)
        rw [norm_mul]
        calc _ ≤ 1 * ‖∑ z0, I x z0‖ := by gcongr; exact hf x
          _ ≤ _ := by rw [one_mul]; exact norm_sum_le _ _
  obtain ⟨z0, hz0⟩ := exists_avg (fun z0 => ∑ x, ‖I x z0‖) (V * k * Fintype.card G) (by nlinarith)
  have t3 : k^2 * V^2 * Fintype.card G ≤ ∑ x, ‖I x z0‖^2 := by
    have a1 : (∑ x, ‖I x z0‖)^2 ≤ Fintype.card G * ∑ x, ‖I x z0‖^2 := sq_sum_le_card_mul_sum_sq
    have a2 : (V * k * Fintype.card G)^2 ≤ (∑ x, ‖I x z0‖)^2 := pow_le_pow_left₀ (by positivity) hz0 2
    have : (Fintype.card G : ℝ) * (k^2 * V^2 * Fintype.card G) ≤ Fintype.card G * ∑ x, ‖I x z0‖^2 := by nlinarith
    exact le_of_mul_le_mul_left this hn
  let R : G → ℂ := fun s => ∑ q, ∑ q', (v q : ℂ) * v q' * (φ (s+(q+q')) (z0+q) * star (φ (s+(q+q')) (z0+q')))
  have t4 : ((∑ x, ‖I x z0‖^2 : ℝ) : ℂ) = ∑ s, R s := by
    have : ∀ x, ((‖I x z0‖^2 : ℝ) : ℂ) = ∑ q, ∑ q', (v q : ℂ) * v q' * (φ x (z0+q) * star (φ x (z0+q'))) := by
      intro x
      have e : ((‖I x z0‖^2 : ℝ) : ℂ) = I x z0 * star (I x z0) := by
        rw [Complex.star_def, Complex.mul_conj, Complex.normSq_eq_norm_sq]
      rw [e]
      simp only [I]
      rw [star_sum, sum_mul_sum]
      refine sum_congr rfl fun q _ => sum_congr rfl fun q' _ => ?_
      rw [star_mul', Complex.star_def, Complex.conj_ofReal]; ring
    rw [Complex.ofReal_sum]
    simp_rw [this]
    simp only [R]
    rw [sum_comm, sum_comm (s := univ) (t := univ) (f := fun s q => ∑ q', (v q : ℂ) * v q' * (φ (s+(q+q')) (z0+q) * star (φ (s+(q+q')) (z0+q'))))]
    refine sum_congr rfl fun q _ => ?_
    rw [sum_comm, sum_comm (s := univ) (t := univ) (f := fun s q' => (v q : ℂ) * v q' * (φ (s+(q+q')) (z0+q) * star (φ (s+(q+q')) (z0+q'))))]
    refine sum_congr rfl fun q' _ => ?_
    exact (Fintype.sum_equiv (Equiv.addRight (q+q')) _ _ (fun _ => rfl)).symm
  have R1 : ∀ s, ‖R s‖ ≤ V^2 := by
    intro s
    simp only [R]
    rw [sq, hV, sum_mul_sum]
    refine (norm_sum_le _ _).trans (sum_le_sum fun q _ => (norm_sum_le _ _).trans (sum_le_sum fun q' _ => ?_))
    rw [norm_mul, norm_mul, norm_mul, nv, nv, norm_star]
    have a1 := φ1 (s+(q+q')) (z0+q)
    have a2 := φ1 (s+(q+q')) (z0+q')
    have a3 : ‖φ (s+(q+q')) (z0+q)‖ * ‖φ (s+(q+q')) (z0+q')‖ ≤ 1 := mul_le_one₀ a1 (norm_nonneg _) a2
    have := mul_nonneg (v0 q) (v0 q')
    nlinarith
  obtain ⟨s, hs, hsR⟩ := exists_good R Gd (V^2) (k^2) (by positivity) (by positivity) R1 hbad (by
    rw [← t4, Complex.norm_real]
    exact t3.trans (le_abs_self _))
  refine ⟨fun q => f2 (z0+q) * star (C (z0-s-q)) * ee (-(val s * L q) - P q * L q),
    fun q' => star (f2 (z0+q')) * C (z0-s-q') * ee (val s * L q' + P q' * L q'), ?_, ?_, ?_⟩
  · intro x
    rw [norm_mul, norm_mul, ee_norm, mul_one, norm_star]
    exact mul_le_one₀ (hf2 _) (norm_nonneg _) (hC _)
  · intro x
    rw [norm_mul, norm_mul, ee_norm, mul_one, norm_star]
    exact mul_le_one₀ (hf2 _) (norm_nonneg _) (hC _)
  · refine hsR.trans (le_of_eq ?_)
    congr 1
    refine sum_congr rfl fun q _ => sum_congr rfl fun q' _ => ?_
    by_cases h1 : v q = 0
    · simp [h1]
    by_cases h2 : v q' = 0
    · simp [h2]
    have n1 := vs _ h1
    have n2 := vs _ h2
    have e1 : z0 + q - (s+(q+q')) = z0 - s - q' := by abel
    have e2 : z0 + q' - (s+(q+q')) = z0 - s - q := by abel
    simp only [φ]
    rw [e1, e2]
    by_cases c1 : C (z0-s-q') = 0
    · simp [c1]
    by_cases c2 : C (z0-s-q) = 0
    · simp [c2]
    have hηs : ν (q+q') ≤ η := by
      have := h.add q q'
      have : 2/N = 1/N + 1/N := by ring
      linarith
    rw [hξ _ _ c1 (by linarith), hξ _ _ c2 (by linarith), hval s hs _ hηs, h.Padd _ _ (by linarith)]
    rw [star_mul', star_mul', ee_star]
    have key : ee (-((val s + (P q + P q')) * (ξ (z0-s) - L q'))) * ee (- -((val s + (P q + P q')) * (ξ (z0-s) - L q))) =
      ee (-(val s * L q) - P q * L q) * ee (val s * L q' + P q' * L q') * ee (P q * L q' - P q' * L q) := by
      rw [← ee_add, ← ee_add, ← ee_add]; congr 1; ring
    calc _ = (v q : ℂ) * v q' * (f2 (z0+q) * C (z0-s-q')) * (star (f2 (z0+q')) * star (C (z0-s-q))) *
        (ee (-((val s + (P q + P q')) * (ξ (z0-s) - L q'))) * ee (- -((val s + (P q + P q')) * (ξ (z0-s) - L q)))) := by ring
      _ = _ := by rw [key]; ring
theorem second {ν P L : G → ℝ} (h : Loc ν P L) (f f2 C : G → ℂ) (hf : ∀ x, ‖f x‖ ≤ 1)
    (hf2 : ∀ x, ‖f2 x‖ ≤ 1) (hC : ∀ x, ‖C x‖ ≤ 1) (ξ val : G → ℝ) (Gd : Finset G) (η k : ℝ) (hk : 0 < k)
    (hξ : ∀ a w, C (a-w) ≠ 0 → ν w ≤ 1/8 → ξ (a-w) = ξ a - L w)
    (hval : ∀ s ∈ Gd, ∀ w, ν w ≤ η → val (s+w) = val s + P w)
    (hS : k * (Fintype.card G : ℝ)^2 ≤ ‖∑ x, ∑ z, f x * (f2 z * C (z-x) * ee (-(val x * ξ (z-x))))‖)
    (hbad : (#(univ \ Gd) : ℝ) ≤ k/4 * Fintype.card G)
    (D : Finset G) (hD : ∀ d ∈ D, ν d ≤ 1/32) (hinj : ∀ d ∈ D, ∀ d' ∈ D, d + d = d' + d' → d = d') (hD0 : 0 < #D)
    (w : G → ℝ) (w0 : ∀ p, 0 ≤ w p) (hw : ∀ p, w p ≠ 0 → ν p ≤ 1/32 ∧ ν p ≤ η) (W : ℝ) (hW : W = ∑ p, w p) (hW0 : 0 < W)
    (hom : ∀ p, w p ≠ 0 → ∀ d ∈ D, ‖1 - ee (P p * L d - P d * L p)‖ ≤ k/4) :
    ∃ x0 ∈ Gd, ∃ (ξ0 : ℝ) (ψ : AddChar G ℂ), k/4 * W * #D ≤
      Fintype.card G * ‖∑ p, (w p : ℂ) * f (x0+p) * ee (-(P p * ξ0) + val x0 * L p + P p * L p / 2) * ψ p‖ := by
  have hn : (0:ℝ) < Fintype.card G := by exact_mod_cast Fintype.card_pos
  have hD0' : (0:ℝ) < #D := by exact_mod_cast hD0
  have nw : ∀ q, ‖(w q : ℂ)‖ = w q := fun q => by rw [Complex.norm_real, Real.norm_of_nonneg (w0 q)]
  let Φ : G → G → ℂ := fun x z => f x * (f2 z * C (z-x) * ee (-(val x * ξ (z-x))))
  have Φ1 : ∀ x z, ‖Φ x z‖ ≤ 1 := by
    intro x z
    simp only [Φ]
    rw [norm_mul, norm_mul, norm_mul, ee_norm, mul_one]
    exact mul_le_one₀ (hf _) (by positivity) (mul_le_one₀ (hf2 _) (norm_nonneg _) (hC _))
  let T : G → G → ℂ := fun x0 z0 => ∑ p, ∑ d ∈ D, (w p : ℂ) * Φ (x0+p) (z0+(d+d))
  have T1 : ∀ x0 z0, ‖T x0 z0‖ ≤ W * #D := by
    intro x0 z0
    simp only [T]
    rw [hW, sum_mul]
    refine (norm_sum_le _ _).trans (sum_le_sum fun p _ => (norm_sum_le _ _).trans ?_)
    calc _ ≤ ∑ d ∈ D, w p := by
          refine sum_le_sum fun d _ => ?_
          rw [norm_mul, nw]
          exact mul_le_of_le_one_right (w0 p) (Φ1 _ _)
      _ = _ := by rw [sum_const, nsmul_eq_mul, mul_comm]
  have tot : ∑ x0, ∑ z0, T x0 z0 = (W * #D : ℂ) * ∑ x, ∑ z, Φ x z := by
    have e0 : ∀ p d, ∑ x0, ∑ z0, Φ (x0+p) (z0+(d+d)) = ∑ x, ∑ z, Φ x z := by
      intro p d
      rw [Fintype.sum_equiv (Equiv.addRight p) (fun x0 => ∑ z0, Φ (x0+p) (z0+(d+d))) (fun x => ∑ z0, Φ x (z0+(d+d))) (fun _ => rfl)]
      refine sum_congr rfl fun x _ => ?_
      exact Fintype.sum_equiv (Equiv.addRight (d+d)) _ _ (fun _ => rfl)
    simp only [T]
    calc _ = ∑ p, ∑ d ∈ D, ∑ x0, ∑ z0, (w p : ℂ) * Φ (x0+p) (z0+(d+d)) := by
          rw [sum_congr rfl (fun x0 _ => sum_comm), sum_comm]
          refine sum_congr rfl fun p _ => ?_
          rw [sum_congr rfl (fun x0 _ => sum_comm), sum_comm]
      _ = ∑ p, ∑ d ∈ D, (w p : ℂ) * ∑ x, ∑ z, Φ x z := by
          refine sum_congr rfl fun p _ => sum_congr rfl fun d _ => ?_
          rw [← e0 p d, mul_sum]
          refine sum_congr rfl fun x _ => ?_
          rw [mul_sum]
      _ = _ := by
          simp_rw [sum_const, nsmul_eq_mul, ← mul_assoc]
          rw [← sum_mul, ← mul_sum, hW, Complex.ofReal_sum]; ring
  obtain ⟨x0, hx0, hx⟩ := exists_good (fun x0 => ∑ z0, T x0 z0) Gd (Fintype.card G * (W * #D)) k (by positivity) hk (by
      intro s
      refine (norm_sum_le _ _).trans ((sum_le_sum fun z _ => T1 s z).trans ?_)
      rw [sum_const, card_univ, nsmul_eq_mul]) hbad (by
      rw [tot, norm_mul]
      have : ‖(W * #D : ℂ)‖ = W * #D := by
        rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg hW0.le]; simp
      rw [this]
      calc _ = W * #D * (k * (Fintype.card G : ℝ)^2) := by ring
        _ ≤ _ := by gcongr)
  obtain ⟨z0, hz0⟩ := exists_avg (fun z0 => ‖T x0 z0‖) (k/2 * (W * #D)) (by
    refine le_trans (le_of_eq (by ring)) (hx.trans (norm_sum_le _ _)))
  set ξ0 := ξ (z0-x0) with hξ0
  let F : G → ℂ := fun p => (w p : ℂ) * f (x0+p) * ee (-(P p * ξ0) + val x0 * L p + P p * L p / 2)
  let g : G → ℂ := fun d => f2 (z0+(d+d)) * ee (-(val x0 * ξ0) - 2 * val x0 * L d - 2 * P d * L d)
  let H : G → ℂ := fun s => C (z0 - x0 + s) * ee (P s * L s / 2)
  have g1 : ∀ d, ‖g d‖ ≤ 1 := by
    intro d; simp only [g]; rw [norm_mul, ee_norm, mul_one]; exact hf2 _
  have H1 : ∀ d, ‖H d‖ ≤ 1 := by
    intro d; simp only [H]; rw [norm_mul, ee_norm, mul_one]; exact hC _
  have term : ∀ p, ∀ d ∈ D, ‖(w p : ℂ) * Φ (x0+p) (z0+(d+d)) - F p * g d * H (d+d-p)‖ ≤ w p * (k/4) := by
    intro p d hd
    by_cases hp : w p = 0
    · simp [hp, F]
    obtain ⟨n1, n2⟩ := hw p hp
    have n3 := hD d hd
    have n4 := h.add d d
    by_cases c1 : C (z0-x0 - (p-(d+d))) = 0
    · have e1 : z0 + (d+d) - (x0+p) = z0-x0 - (p-(d+d)) := by abel
      have e2 : z0 - x0 + (d+d-p) = z0-x0 - (p-(d+d)) := by abel
      simp only [Φ, H, e1, e2, c1]
      simp
      have := w0 p
      positivity
    have n5 : ν (p-(d+d)) ≤ 1/8 := by have := h.sub p (d+d); linarith
    have e1 : z0 + (d+d) - (x0+p) = z0-x0 - (p-(d+d)) := by abel
    have e2 : z0 - x0 + (d+d-p) = z0-x0 - (p-(d+d)) := by abel
    have Φe : Φ (x0+p) (z0+(d+d)) = f (x0+p) * (f2 (z0+(d+d)) * C (z0-x0 - (p-(d+d))) *
        ee (-((val x0 + P p) * (ξ0 - (L p - (L d + L d)))))) := by
      simp only [Φ]
      rw [e1, hξ _ _ c1 n5, hval x0 hx0 p n2, h.Lsub _ _ (by linarith), h.Ladd d d (by linarith)]
    have Fe : F p * g d * H (d+d-p) = (w p : ℂ) * (f (x0+p) * (f2 (z0+(d+d)) * C (z0-x0 - (p-(d+d))) *
        ee (-((val x0 + P p) * (ξ0 - (L p - (L d + L d)))) + (P p * L d - P d * L p)))) := by
      simp only [F, g, H]
      rw [e2, h.Psub _ _ (by linarith), h.Lsub _ _ (by linarith), h.Ladd d d (by linarith), h.Padd d d (by linarith)]
      have : ee (-((val x0 + P p) * (ξ0 - (L p - (L d + L d)))) + (P p * L d - P d * L p)) =
        ee (-(P p * ξ0) + val x0 * L p + P p * L p / 2) * ee (-(val x0 * ξ0) - 2 * val x0 * L d - 2 * P d * L d) *
        ee ((P d + P d - P p) * (L d + L d - L p) / 2) := by
        rw [← ee_add, ← ee_add]; congr 1; ring
      rw [this]; ring
    rw [Fe, Φe, ee_add]
    have : (w p : ℂ) * (f (x0+p) * (f2 (z0+(d+d)) * C (z0-x0 - (p-(d+d))) * ee (-((val x0 + P p) * (ξ0 - (L p - (L d + L d))))))) -
      (w p : ℂ) * (f (x0+p) * (f2 (z0+(d+d)) * C (z0-x0 - (p-(d+d))) *
        (ee (-((val x0 + P p) * (ξ0 - (L p - (L d + L d))))) * ee (P p * L d - P d * L p)))) =
      (w p : ℂ) * (f (x0+p) * (f2 (z0+(d+d)) * C (z0-x0 - (p-(d+d))) * ee (-((val x0 + P p) * (ξ0 - (L p - (L d + L d))))))) *
        (1 - ee (P p * L d - P d * L p)) := by ring
    rw [this, ← Φe, norm_mul, norm_mul, nw]
    have a1 := Φ1 (x0+p) (z0+(d+d))
    have a2 := hom p hp d hd
    have a3 := w0 p
    calc _ ≤ w p * 1 * (k/4) := by gcongr
      _ = _ := by ring
  have T2 : ‖T x0 z0 - ∑ p, ∑ d ∈ D, F p * g d * H (d+d-p)‖ ≤ k/4 * (W * #D) := by
    simp only [T]
    simp_rw [← sum_sub_distrib]
    refine (norm_sum_le _ _).trans ((sum_le_sum fun p _ => (norm_sum_le _ _).trans (sum_le_sum fun d hd => term p d hd)).trans ?_)
    simp_rw [sum_const, nsmul_eq_mul]
    rw [← mul_sum, ← sum_mul, ← hW]
    exact le_of_eq (by ring)
  have T3 : k/4 * (W * #D) ≤ ‖∑ p, ∑ d ∈ D, F p * g d * H (d+d-p)‖ := by
    have := norm_sub_norm_le (T x0 z0) (∑ p, ∑ d ∈ D, F p * g d * H (d+d-p))
    linarith
  let g' : G → ℂ := fun q => ∑ d ∈ D with d + d = q, g d
  have g'1 : ∀ q, ‖g' q‖ ≤ 1 := by
    intro q
    have hc : #(D.filter (fun d => d + d = q)) ≤ 1 := by
      rw [card_le_one]
      intro a ha b hb
      rw [mem_filter] at ha hb
      exact hinj a ha.1 b hb.1 (ha.2.trans hb.2.symm)
    simp only [g']
    refine (norm_sum_le _ _).trans ((sum_le_sum fun d _ => g1 d).trans ?_)
    rw [sum_const, nsmul_eq_mul, mul_one]; exact_mod_cast hc
  have conv : ∑ p, ∑ d ∈ D, F p * g d * H (d+d-p) = ∑ p, ∑ q, F p * g' q * H (q-p) := by
    refine sum_congr rfl fun p _ => ?_
    rw [← sum_fiberwise D (fun d => d + d) (fun d => F p * g d * H (d+d-p))]
    refine sum_congr rfl fun q _ => ?_
    simp only [g']
    rw [mul_sum, sum_mul]
    refine sum_congr rfl fun d hd => ?_
    rw [(mem_filter.mp hd).2]
  rw [conv] at T3
  obtain ⟨ψ, hψ⟩ := fourier F g' H g'1 H1 (k/4 * (W * #D) / Fintype.card G) (by
    rw [div_mul_cancel₀ _ hn.ne']; exact T3)
  refine ⟨x0, hx0, ξ0, ψ, ?_⟩
  rw [div_le_iff₀ hn] at hψ
  refine le_trans (le_of_eq (by ring)) (hψ.trans (le_of_eq (mul_comm _ _)))
def fr (z : ℝ) : ℝ := z - round z
theorem fr_unique {z w : ℝ} (k : ℤ) (h : z = w + k) (hw : |w| < 1/2) : fr z = w := by
  have : round w = 0 := by
    rw [round_eq_zero_iff]
    rw [abs_lt] at hw
    exact ⟨by linarith, by linarith⟩
  unfold fr; rw [h, round_add_intCast, this]; push_cast; ring
theorem fr_le {z w : ℝ} (k : ℤ) (h : z = w + k) : |fr z| ≤ |w| := by
  unfold fr
  refine (round_le z k).trans (le_of_eq ?_)
  rw [h]; congr 1; ring
theorem fr_add_int (z : ℝ) (k : ℤ) : fr (z + k) = fr z := by
  unfold fr; rw [round_add_intCast]; push_cast; ring
theorem fr_spec (z : ℝ) : z = fr z + (round z : ℤ) := by unfold fr; ring
theorem fr_fr (z : ℝ) : fr (fr z) = fr z := by
  conv_rhs => rw [fr_spec z, fr_add_int]
section zm
variable {n : ℕ} [NeZero n]
theorem val_add' (p q : ZMod n) : ∃ j : ℤ, ((p+q).val : ℝ) = p.val + q.val + n * j := by
  refine ⟨-(((p.val + q.val) / n : ℕ) : ℤ), ?_⟩
  rw [Int.cast_neg, Int.cast_natCast]
  have h := Nat.mod_add_div (p.val + q.val) n
  rw [← ZMod.val_add] at h
  have h' : (((p+q).val + n * ((p.val + q.val) / n) : ℕ) : ℝ) = ((p.val + q.val : ℕ) : ℝ) := by rw [h]
  rw [Nat.cast_add, Nat.cast_mul, Nat.cast_add] at h'
  linarith
theorem val_sub' (p q : ZMod n) : ∃ j : ℤ, ((p-q).val : ℝ) = p.val - q.val + n * j := by
  obtain ⟨j, hj⟩ := val_add' (p-q) q
  rw [sub_add_cancel] at hj
  exact ⟨-j, by push_cast; linarith⟩
def sg (t : ℝ) (p : ZMod n) : ℝ := fr (t * p.val)
def Isn (n : ℕ) (t : ℝ) : Prop := ∃ z : ℤ, (n:ℝ) * t = z
theorem t_add {t : ℝ} (ht : Isn n t) (p q : ZMod n) : ∃ j : ℤ, t * ((p+q).val : ℝ) = t * p.val + t * q.val + j := by
  obtain ⟨z, hz⟩ := ht
  obtain ⟨j, hj⟩ := val_add' p q
  refine ⟨z * j, ?_⟩
  rw [hj]; push_cast; rw [← hz]; ring
theorem t_sub {t : ℝ} (ht : Isn n t) (p q : ZMod n) : ∃ j : ℤ, t * ((p-q).val : ℝ) = t * p.val - t * q.val + j := by
  obtain ⟨z, hz⟩ := ht
  obtain ⟨j, hj⟩ := val_sub' p q
  refine ⟨z * j, ?_⟩
  rw [hj]; push_cast; rw [← hz]; ring
theorem t_add_sg {t : ℝ} (ht : Isn n t) (p q : ZMod n) : ∃ j : ℤ, t * ((p+q).val : ℝ) = (sg t p + sg t q) + j := by
  obtain ⟨j, hj⟩ := t_add ht p q
  refine ⟨j + round (t * p.val) + round (t * q.val), ?_⟩
  rw [hj]; unfold sg fr; push_cast; ring
theorem t_sub_sg {t : ℝ} (ht : Isn n t) (p q : ZMod n) : ∃ j : ℤ, t * ((p-q).val : ℝ) = (sg t p - sg t q) + j := by
  obtain ⟨j, hj⟩ := t_sub ht p q
  refine ⟨j + round (t * p.val) - round (t * q.val), ?_⟩
  rw [hj]; unfold sg fr; push_cast; ring
theorem sg_add {t : ℝ} (ht : Isn n t) {p q : ZMod n} (h : |sg t p| + |sg t q| < 1/2) : sg t (p+q) = sg t p + sg t q := by
  obtain ⟨j, hj⟩ := t_add_sg ht p q
  exact fr_unique j hj (lt_of_le_of_lt (abs_add_le _ _) h)
theorem sg_sub {t : ℝ} (ht : Isn n t) {p q : ZMod n} (h : |sg t p| + |sg t q| < 1/2) : sg t (p-q) = sg t p - sg t q := by
  obtain ⟨j, hj⟩ := t_sub_sg ht p q
  exact fr_unique j hj (lt_of_le_of_lt (abs_sub _ _) h)
theorem sg_add_le {t : ℝ} (ht : Isn n t) (p q : ZMod n) : |sg t (p+q)| ≤ |sg t p| + |sg t q| := by
  obtain ⟨j, hj⟩ := t_add_sg ht p q
  exact (fr_le j hj).trans (abs_add_le _ _)
theorem sg_sub_le {t : ℝ} (ht : Isn n t) (p q : ZMod n) : |sg t (p-q)| ≤ |sg t p| + |sg t q| := by
  obtain ⟨j, hj⟩ := t_sub_sg ht p q
  exact (fr_le j hj).trans (abs_sub _ _)
variable {r : ℕ}
def TT (n : ℕ) (t : Fin r → ℝ) : Option (Fin r) → ℝ := fun o => o.elim (1/(n:ℝ)) t
def nu (t : Fin r → ℝ) (p : ZMod n) : ℝ := ‖fun o : Option (Fin r) => sg (TT n t o) p‖
def PP (p : ZMod n) : ℝ := n * sg (1/(n:ℝ)) p
def LL (t b : Fin r → ℝ) (p : ZMod n) : ℝ := ∑ i, b i * sg (t i) p
omit [NeZero n] in
theorem le_nu (t : Fin r → ℝ) (p : ZMod n) (o : Option (Fin r)) : |sg (TT n t o) p| ≤ nu t p :=
  norm_le_pi_norm (fun o : Option (Fin r) => sg (TT n t o) p) o
omit [NeZero n] in
theorem nu_nn (t : Fin r → ℝ) (p : ZMod n) : 0 ≤ nu t p := norm_nonneg _
omit [NeZero n] in
theorem nu_le {t : Fin r → ℝ} {p : ZMod n} {a : ℝ} (ha : 0 ≤ a) (h : ∀ o, |sg (TT n t o) p| ≤ a) : nu t p ≤ a :=
  (pi_norm_le_iff_of_nonneg ha).mpr h
theorem isn_last : Isn n (1/(n:ℝ)) := ⟨1, by
  have : (n:ℝ) ≠ 0 := by exact_mod_cast NeZero.ne n
  push_cast; field_simp⟩
theorem isn_TT {t : Fin r → ℝ} (ht : ∀ i, Isn n (t i)) (o : Option (Fin r)) : Isn n (TT n t o) := by
  cases o with
  | none => exact isn_last
  | some i => exact ht i
theorem loc {t : Fin r → ℝ} (ht : ∀ i, Isn n (t i)) (b : Fin r → ℝ) : Loc (nu t : ZMod n → ℝ) PP (LL t b) where
  nn := nu_nn t
  sub p q := nu_le (add_nonneg (nu_nn _ _) (nu_nn _ _)) fun o =>
    (sg_sub_le (isn_TT ht o) p q).trans (add_le_add (le_nu _ _ _) (le_nu _ _ _))
  add p q := nu_le (add_nonneg (nu_nn _ _) (nu_nn _ _)) fun o =>
    (sg_add_le (isn_TT ht o) p q).trans (add_le_add (le_nu _ _ _) (le_nu _ _ _))
  Padd p q h := by
    unfold PP
    rw [sg_add isn_last (lt_of_le_of_lt (add_le_add (le_nu t p none) (le_nu t q none)) h)]; ring
  Psub p q h := by
    unfold PP
    rw [sg_sub isn_last (lt_of_le_of_lt (add_le_add (le_nu t p none) (le_nu t q none)) h)]; ring
  Ladd p q h := by
    unfold LL
    rw [← sum_add_distrib]
    refine sum_congr rfl fun i _ => ?_
    rw [sg_add (ht i) (lt_of_le_of_lt (add_le_add (le_nu t p (some i)) (le_nu t q (some i))) h)]; ring
  Lsub p q h := by
    unfold LL
    rw [← sum_sub_distrib]
    refine sum_congr rfl fun i _ => ?_
    rw [sg_sub (ht i) (lt_of_le_of_lt (add_le_add (le_nu t p (some i)) (le_nu t q (some i))) h)]; ring
theorem count {t : Fin r → ℝ} (ht : ∀ i, Isn n (t i)) (M : ℕ) (hM : 0 < M) :
    n ≤ #((univ : Finset (ZMod n)).filter (fun p => nu t p ≤ 1/M)) * M^(r+1) := by
  classical
  have hM' : (0:ℝ) < M := by exact_mod_cast hM
  let box : ZMod n → (Option (Fin r) → Fin M) := fun p o => ⟨⌊(M:ℝ) * Int.fract (TT n t o * p.val)⌋₊, by
    rw [Nat.floor_lt (mul_nonneg hM'.le (Int.fract_nonneg _))]
    have := Int.fract_lt_one (TT n t o * (p.val:ℝ))
    nlinarith⟩
  have h := card_le_mul_card_image_of_maps_to (s := (univ : Finset (ZMod n))) (t := univ) (f := box) (fun _ _ => mem_univ _)
    (#((univ : Finset (ZMod n)).filter (fun p => nu t p ≤ 1/M))) (by
      intro b _
      rcases (univ.filter (fun a => box a = b)).eq_empty_or_nonempty with he | ⟨x0, hx0⟩
      · rw [he]; simp
      refine card_le_card_of_injOn (fun x => x - x0) ?_ (fun x _ y _ hxy => sub_left_injective hxy)
      intro x hx
      have hx : box x = b := by simpa using hx
      have hx0 : box x0 = b := by simpa using hx0
      simp only [coe_filter, mem_univ, true_and, Set.mem_ofPred_eq]
      refine nu_le (by positivity) fun o => ?_
      obtain ⟨j, hj⟩ := t_sub (isn_TT ht o) x x0
      have e : TT n t o * ((x-x0).val : ℝ) = (Int.fract (TT n t o * x.val) - Int.fract (TT n t o * x0.val)) +
          ((j + ⌊TT n t o * x.val⌋ - ⌊TT n t o * x0.val⌋ : ℤ) : ℝ) := by
        rw [hj]; unfold Int.fract; push_cast; ring
      refine (fr_le _ e).trans ?_
      have hb := congrArg (fun g => (g o).val) (hx.trans hx0.symm)
      simp only [box] at hb
      have f1 := Nat.floor_le (mul_nonneg hM'.le (Int.fract_nonneg (TT n t o * (x.val:ℝ))))
      have f2 := Nat.lt_floor_add_one ((M:ℝ) * Int.fract (TT n t o * (x.val:ℝ)))
      have f3 := Nat.floor_le (mul_nonneg hM'.le (Int.fract_nonneg (TT n t o * (x0.val:ℝ))))
      have f4 := Nat.lt_floor_add_one ((M:ℝ) * Int.fract (TT n t o * (x0.val:ℝ)))
      rw [hb] at f1 f2
      rw [le_div_iff₀ hM']
      conv_lhs => rw [← abs_of_pos hM', ← abs_mul]
      rw [abs_le]
      constructor <;> nlinarith)
  simpa [ZMod.card] using h
theorem dbl_inj {t : Fin r → ℝ} {d d' : ZMod n} (h : nu t d ≤ 1/32) (h' : nu t d' ≤ 1/32) (e : d + d = d' + d') : d = d' := by
  have hn : (n:ℝ) ≠ 0 := by exact_mod_cast NeZero.ne n
  have a1 := (le_nu t d none).trans h
  have a2 := (le_nu t d' none).trans h'
  have a1 : |sg (1/(n:ℝ)) d| ≤ 1/32 := a1
  have a2 : |sg (1/(n:ℝ)) d'| ≤ 1/32 := a2
  have e1 := sg_add (isn_last (n := n)) (p := d) (q := d) (by linarith)
  have e2 := sg_add (isn_last (n := n)) (p := d') (q := d') (by linarith)
  rw [e, e2] at e1
  have e3 : sg (1/(n:ℝ)) d = sg (1/(n:ℝ)) d' := by linarith
  unfold sg fr at e3
  have e4 : (d.val : ℝ) = d'.val + n * ((round (1/(n:ℝ) * d.val) - round (1/(n:ℝ) * d'.val) : ℤ) : ℝ) := by
    push_cast
    field_simp at e3 ⊢
    linarith
  have e5 : (d.val : ℤ) = d'.val + n * (round (1/(n:ℝ) * d.val) - round (1/(n:ℝ) * d'.val) : ℤ) := by exact_mod_cast e4
  have e6 := congrArg (fun z : ℤ => (z : ZMod n)) e5
  push_cast at e6
  simpa using e6
def good (n : ℕ) [NeZero n] (η : ℝ) : Finset (ZMod n) :=
  univ.filter (fun s => n * η ≤ (s.val : ℝ) ∧ (s.val : ℝ) + n * η < n)
theorem good_val {t : Fin r → ℝ} {η : ℝ} (s : ZMod n) (hs : s ∈ good n η) (w : ZMod n) (hw : nu t w ≤ η) :
    ((s+w).val : ℝ) = s.val + PP w := by
  have hn : (0:ℝ) < n := by exact_mod_cast Nat.pos_of_ne_zero (NeZero.ne n)
  obtain ⟨h1, h2⟩ := (mem_filter.mp hs).2
  have a1 : |sg (1/(n:ℝ)) w| ≤ η := (le_nu t w none).trans hw
  have a2 : |PP w| ≤ n * η := by
    unfold PP; rw [abs_mul, abs_of_pos hn]; gcongr
  obtain ⟨j, hj⟩ := val_add' s w
  have e : (w.val : ℝ) = PP w + n * round (1/(n:ℝ) * w.val) := by
    unfold PP sg fr; field_simp; ring
  obtain ⟨z, hz⟩ : ∃ z : ℤ, ((s+w).val : ℝ) = s.val + PP w + n * z :=
    ⟨round (1/(n:ℝ) * w.val) + j, by rw [hj]; push_cast; linarith⟩
  rw [abs_le] at a2
  have b1 : (0:ℝ) ≤ ((s+w).val : ℝ) := by positivity
  have b2 : ((s+w).val : ℝ) < n := by exact_mod_cast ZMod.val_lt _
  have c1 : (z:ℝ) < 1 := by
    by_contra hc; push Not at hc
    nlinarith
  have c2 : (-1:ℝ) < z := by
    by_contra hc; push Not at hc
    nlinarith
  have : z = 0 := by
    have c1' : z < 1 := by exact_mod_cast c1
    have c2' : -1 < z := by exact_mod_cast c2
    omega
  rw [hz, this]; simp
theorem good_bad {η : ℝ} (hη : 0 ≤ η) : (#(univ \ good n η) : ℝ) ≤ 2 * (n * η + 1) := by
  have hn : (0:ℝ) < n := by exact_mod_cast Nat.pos_of_ne_zero (NeZero.ne n)
  set A := (univ : Finset (ZMod n)).filter (fun s => (s.val : ℝ) < n * η)
  set B := (univ : Finset (ZMod n)).filter (fun s => (n : ℝ) ≤ s.val + n * η)
  have hsub : univ \ good n η ⊆ A ∪ B := by
    intro s hs
    simp only [good, mem_sdiff, mem_univ, true_and, mem_filter, not_and_or, not_le, not_lt] at hs
    simp only [A, B, mem_union, mem_filter, mem_univ, true_and]
    exact hs
  have hc : ((⌈(n:ℝ) * η⌉₊ : ℕ) : ℝ) ≤ n * η + 1 := (Nat.ceil_lt_add_one (by positivity)).le
  have hA : #A ≤ ⌈(n:ℝ) * η⌉₊ := by
    rw [← card_range ⌈(n:ℝ) * η⌉₊]
    refine card_le_card_of_injOn (fun s => s.val) ?_ (fun x _ y _ h => ZMod.val_injective n h)
    intro s hs
    have hs : (s.val : ℝ) < n * η := by simpa [A] using hs
    simp only [coe_range, Set.mem_Iio]
    exact Nat.lt_ceil.mpr hs
  have hB : #B ≤ ⌈(n:ℝ) * η⌉₊ := by
    rw [← card_range ⌈(n:ℝ) * η⌉₊]
    refine card_le_card_of_injOn (fun s => n - 1 - s.val) ?_ ?_
    · intro s hs
      have hs : (n : ℝ) ≤ s.val + n * η := by simpa [B] using hs
      simp only [coe_range, Set.mem_Iio]
      refine Nat.lt_ceil.mpr ?_
      have hv := ZMod.val_lt s
      have : ((n - 1 - s.val : ℕ) : ℝ) + 1 + s.val = n := by
        have : n - 1 - s.val + 1 + s.val = n := by omega
        exact_mod_cast this
      linarith
    · intro x _ y _ h
      have h1 := ZMod.val_lt x
      have h2 := ZMod.val_lt y
      simp only at h
      exact ZMod.val_injective n (by omega)
  have := (card_le_card hsub).trans ((card_union_le A B).trans (add_le_add hA hB))
  have : (#(univ \ good n η) : ℝ) ≤ ⌈(n:ℝ) * η⌉₊ + ⌈(n:ℝ) * η⌉₊ := by exact_mod_cast this
  linarith
def tent (z : ℝ) : ℝ := max 0 (1 - 8 * |fr z|)
theorem tent_nn (z : ℝ) : 0 ≤ tent z := le_max_left _ _
theorem tent_add_int (z : ℝ) (k : ℤ) : tent (z+k) = tent z := by unfold tent; rw [fr_add_int]
theorem tent_supp {z : ℝ} (h : tent z ≠ 0) : |fr z| < 1/8 := by
  by_contra hc; push Not at hc
  exact h (max_eq_left (by linarith))
theorem tent_ge {z : ℝ} (h : |z| ≤ 1/16) : 1/2 ≤ tent z := by
  have : |fr z| ≤ |z| := fr_le 0 (by simp)
  exact le_max_of_le_right (by linarith)
theorem chain (z : ℝ) (R : ℕ) (h : ∀ k ≤ R, tent (2^k * fr z) ≠ 0) : 2^R * |fr z| < 1/8 := by
  induction R with
  | zero =>
    have := tent_supp (h 0 le_rfl)
    simp only [pow_zero, one_mul, fr_fr] at this ⊢
    exact this
  | succ R ih =>
    have h1 := ih fun k hk => h k (by omega)
    have h2 := tent_supp (h (R+1) le_rfl)
    have e : |2^(R+1) * fr z| = 2 * (2^R * |fr z|) := by
      rw [abs_mul, abs_of_pos (by positivity)]; ring
    rw [fr_unique 0 (w := 2^(R+1) * fr z) (by simp) (by rw [e]; linarith)] at h2
    rw [abs_mul, abs_of_pos (by positivity)] at h2
    exact h2
def win (t : Fin r → ℝ) (R : ℕ) (p : ZMod n) : ℝ :=
  ∏ j : Option (Fin r) × Fin (R+1), tent (2^(j.2:ℕ) * sg (TT n t j.1) p)
omit [NeZero n] in
theorem win_nn (t : Fin r → ℝ) (R : ℕ) (p : ZMod n) : 0 ≤ win t R p := prod_nonneg fun _ _ => tent_nn _
omit [NeZero n] in
theorem win_supp {t : Fin r → ℝ} {R : ℕ} {p : ZMod n} (h : win t R p ≠ 0) : nu t p ≤ 1/(8 * 2^R) := by
  unfold win at h
  rw [prod_ne_zero_iff] at h
  refine nu_le (by positivity) fun o => ?_
  have := chain (TT n t o * p.val) R fun k hk => h (o, ⟨k, by omega⟩) (mem_univ _)
  change 2^R * |sg (TT n t o) p| < 1/8 at this
  rw [le_div_iff₀ (by positivity)]
  linarith
theorem win_sum {t : Fin r → ℝ} (ht : ∀ i, Isn n (t i)) (R : ℕ) :
    (n:ℝ) ≤ 2^((r+1)*(2*R+5)) * ∑ p : ZMod n, win t R p := by
  have h := count ht (16 * 2^R) (by positivity)
  set B := (univ : Finset (ZMod n)).filter (fun p => nu t p ≤ 1/((16 * 2^R : ℕ) : ℝ)) with hB
  have hw : ∀ p ∈ B, (1/2:ℝ)^((r+1)*(R+1)) ≤ win t R p := by
    intro p hp
    have hp := (mem_filter.mp hp).2
    unfold win
    have hc : (r+1)*(R+1) = #(univ : Finset (Option (Fin r) × Fin (R+1))) := by simp
    rw [hc, ← prod_const]
    refine prod_le_prod (fun _ _ => by norm_num) fun j _ => tent_ge ?_
    have h1 := (le_nu t p j.1).trans hp
    rw [abs_mul, abs_of_pos (by positivity)]
    have h2 : (2:ℝ)^(j.2:ℕ) ≤ 2^R := pow_le_pow_right₀ (by norm_num) (by omega)
    calc _ ≤ (2:ℝ)^R * (1/((16 * 2^R : ℕ) : ℝ)) := by gcongr
      _ = _ := by push_cast; field_simp
  have h1 : (#B : ℝ) * (1/2:ℝ)^((r+1)*(R+1)) ≤ ∑ p : ZMod n, win t R p := by
    rw [← nsmul_eq_mul]
    exact (card_nsmul_le_sum _ _ _ hw).trans (sum_le_sum_of_subset_of_nonneg (subset_univ _) fun p _ _ => win_nn t R p)
  have h2 : (n:ℝ) ≤ #B * (16 * 2^R)^(r+1) := by exact_mod_cast h
  calc (n:ℝ) ≤ #B * (16 * 2^R)^(r+1) := h2
    _ = 2^((r+1)*(2*R+5)) * (#B * (1/2:ℝ)^((r+1)*(R+1))) := by
      have : (16 * 2^R : ℝ) = 2^(R+4) := by rw [pow_add]; norm_num; ring
      rw [this, ← pow_mul, one_div, inv_pow]
      have e : (2:ℝ)^((r+1)*(2*R+5)) = 2^((R+4)*(r+1)) * 2^((r+1)*(R+1)) := by rw [← pow_add]; congr 1; ring
      rw [e]; field_simp
    _ ≤ _ := by gcongr
theorem V_ge {t : Fin r → ℝ} (ht : ∀ i, Isn n (t i)) (N : ℕ) (hN : 0 < N) :
    (n:ℝ) ≤ 2 * (2*N)^(r+1) * ∑ p : ZMod n, vv (nu t) (N:ℝ) p := by
  have h := count ht (2 * N) (by positivity)
  have hN' : (0:ℝ) < N := by exact_mod_cast hN
  set B := (univ : Finset (ZMod n)).filter (fun p => nu t p ≤ 1/((2 * N : ℕ) : ℝ)) with hB
  have hw : ∀ p ∈ B, (1/2:ℝ) ≤ vv (nu t) (N:ℝ) p := by
    intro p hp
    have hp := (mem_filter.mp hp).2
    refine le_max_of_le_right ?_
    push_cast at hp
    have : (N:ℝ) * nu t p ≤ N * (1/(2*N)) := by gcongr
    have e : (N:ℝ) * (1/(2*N)) = 1/2 := by field_simp
    linarith
  have h1 : (#B : ℝ) * (1/2:ℝ) ≤ ∑ p : ZMod n, vv (nu t) (N:ℝ) p := by
    rw [← nsmul_eq_mul]
    exact (card_nsmul_le_sum _ _ _ hw).trans (sum_le_sum_of_subset_of_nonneg (subset_univ _) fun p _ _ => vv_nn _ _ p)
  have h2 : (n:ℝ) ≤ #B * (2 * N)^(r+1) := by exact_mod_cast h
  calc (n:ℝ) ≤ #B * (2 * N)^(r+1) := h2
    _ = 2 * (2*N)^(r+1) * (#B * (1/2)) := by ring
    _ ≤ _ := by gcongr
theorem char_ee (ψ : AddChar (ZMod n) ℂ) : ∃ θ : ℝ, ∀ x : ZMod n, ψ x = ee (θ * x.val) := by
  refine ⟨(ψ 1).arg / (2*π), fun x => ?_⟩
  have h1 : ψ 1 = ee ((ψ 1).arg / (2*π)) := by
    have := Complex.norm_mul_exp_arg_mul_I (ψ 1)
    rw [norm_char, Complex.ofReal_one, one_mul] at this
    unfold ee
    rw [← this]
    congr 2
    rw [this]
    congr 1
    have := Real.pi_pos.ne'
    field_simp
  generalize (ψ 1).arg / (2*π) = θ at h1
  have h2 : ψ x = ψ 1 ^ x.val := by
    rw [← AddChar.map_nsmul_eq_pow, nsmul_eq_mul, mul_one, ZMod.natCast_zmod_val]
  rw [h2, h1]
  generalize x.val = m
  induction m with
  | zero => simp [ee_zero]
  | succ m ih =>
    rw [pow_succ, ih, ← ee_add]; congr 1; push_cast; ring
end zm
theorem pack {n : ℕ} [NeZero n] {r : ℕ} {t : Fin r → ℝ} (ht : ∀ i, Isn n (t i)) (b : Fin r → ℝ) (f : ZMod n → ℂ) (R : ℕ) (η : ℝ)
    (hR : 1/(8 * 2^R) ≤ η) (x0 : ZMod n) (hx0 : x0 ∈ good n η) (ξ0 : ℝ) (ψ : AddChar (ZMod n) ℂ) :
    ∃ (m : ℕ) (τ γ μ ν : Fin m → ℝ) (κ : Fin m → Fin m → ℝ) (α β : ℝ), m = (r+1)*(R+1) ∧
      ‖∑ p, (win t R p : ℂ) * f (x0+p) * ee (-(PP p * ξ0) + x0.val * LL t b p + PP p * LL t b p / 2) * ψ p‖ =
      ‖∑ x : ZMod n, f x*star (((∏ i, max 0 (1-8*|τ i*x.val-γ i-round (τ i*x.val-γ i)|) : ℝ) : ℂ)*Complex.exp ((2*π*(α*x.val^2+β*x.val+∑ i, (μ i*x.val+ν i)*round (τ i*x.val-γ i)+∑ i, ∑ j, κ i j*round (τ i*x.val-γ i)*round (τ j*x.val-γ j)) : ℝ)*Complex.I))‖ := by
  obtain ⟨θ, hθ⟩ := char_ee ψ
  let J := Option (Fin r) × Fin (R+1)
  let e : J ≃ Fin (Fintype.card J) := Fintype.equivFin J
  let X : ℝ := x0.val
  let τJ : J → ℝ := fun j => 2^(j.2:ℕ) * TT n t j.1
  let μJ : J → ℝ := fun j => if j.2 = 0 then j.1.elim 0 (fun i => b i / 2) else 0
  let νJ : J → ℝ := fun j => if j.2 = 0 then j.1.elim 0 (fun i => b i * X / 2) else 0
  refine ⟨Fintype.card J, fun i => τJ (e.symm i), fun i => τJ (e.symm i) * X, fun i => μJ (e.symm i), fun i => νJ (e.symm i),
    fun _ _ => 0, -(∑ i, b i * t i)/2, ξ0 - θ, by simp [J], ?_⟩
  have shift : ∀ p : ZMod n, ∀ j : J, ∃ z : ℤ, τJ j * ((x0+p).val : ℝ) - τJ j * X = 2^(j.2:ℕ) * sg (TT n t j.1) p + z := by
    intro p j
    obtain ⟨z, hz⟩ := t_add (isn_TT ht j.1) x0 p
    refine ⟨2^(j.2:ℕ) * (z + round (TT n t j.1 * p.val)), ?_⟩
    have : τJ j * ((x0+p).val : ℝ) = 2^(j.2:ℕ) * (TT n t j.1 * ((x0+p).val : ℝ)) := by simp only [τJ]; ring
    rw [this, hz]
    simp only [τJ, X]; unfold sg fr; push_cast; ring
  have hprod : ∀ p : ZMod n, (∏ i, max 0 (1-8*|τJ (e.symm i)*((x0+p).val:ℝ)-τJ (e.symm i) * X-round (τJ (e.symm i)*((x0+p).val:ℝ)-τJ (e.symm i) * X)|)) = win t R p := by
    intro p
    rw [Equiv.prod_comp e.symm (fun j => max 0 (1-8*|τJ j*((x0+p).val:ℝ)-τJ j * X-round (τJ j*((x0+p).val:ℝ)-τJ j * X)|))]
    unfold win
    refine prod_congr rfl fun j _ => ?_
    obtain ⟨z, hz⟩ := shift p j
    rw [hz]
    exact tent_add_int _ z
  have hlin : ∀ x : ZMod n, (∑ i, (μJ (e.symm i) * (x.val:ℝ) + νJ (e.symm i)) * round (τJ (e.symm i)*(x.val:ℝ)-τJ (e.symm i) * X)) =
      ((x.val:ℝ) + X)/2 * ∑ i, b i * round (t i * (x.val:ℝ) - t i * X) := by
    intro x
    rw [Equiv.sum_comp e.symm (fun j => (μJ j * (x.val:ℝ) + νJ j) * round (τJ j*(x.val:ℝ)-τJ j * X))]
    rw [Fintype.sum_prod_type, Fintype.sum_option]
    simp only [Fin.sum_univ_succ, μJ, νJ, τJ]
    simp [TT, Fin.succ_ne_zero]
    rw [mul_sum]
    refine sum_congr rfl fun i _ => by ring
  let cst : ℝ := X * ξ0 - (∑ i, b i * t i) * X^2/2
  let C0 : ℂ := ψ (-x0) * ee cst
  have hC0 : ‖C0‖ = 1 := by simp only [C0]; rw [norm_mul, norm_char, ee_norm, one_mul]
  have key : ∀ p : ZMod n, (win t R p : ℂ) * f (x0+p) * ee (-(PP p * ξ0) + x0.val * LL t b p + PP p * LL t b p / 2) * ψ p =
      C0 * (f (x0+p) * star ((win t R p : ℂ) * ee (-(∑ i, b i * t i)/2 * ((x0+p).val:ℝ)^2 + (ξ0 - θ) * ((x0+p).val:ℝ) +
        (((x0+p).val:ℝ) + X)/2 * ∑ i, b i * round (t i * ((x0+p).val:ℝ) - t i * X)))) := by
    intro p
    by_cases hw : win t R p = 0
    · simp [hw]
    have hP : ((x0+p).val : ℝ) = X + PP p := good_val x0 hx0 p ((win_supp hw).trans hR)
    have hψ : ψ p = ψ (-x0) * ee (θ * ((x0+p).val:ℝ)) := by
      rw [← hθ, ← AddChar.map_add_eq_mul, neg_add_cancel_left]
    have hL : LL t b p = (∑ i, b i * t i) * PP p - ∑ i, b i * round (t i * ((x0+p).val:ℝ) - t i * X) := by
      unfold LL
      rw [sum_mul, ← sum_sub_distrib]
      refine sum_congr rfl fun i _ => ?_
      obtain ⟨z, hz⟩ := t_add (ht i) x0 p
      have : sg (t i) p = fr (t i * ((x0+p).val:ℝ) - t i * X) := by
        rw [hz]; simp only [X]; unfold sg
        rw [show t i * (x0.val:ℝ) + t i * p.val + z - t i * x0.val = t i * p.val + z by ring, fr_add_int]
      rw [this]; unfold fr
      have : PP p = ((x0+p).val : ℝ) - X := by linarith
      rw [this]; ring
    rw [star_mul', ee_star, Complex.star_def, Complex.conj_ofReal, hψ, hL]
    generalize ∑ i, b i * (round (t i * ((x0+p).val:ℝ) - t i * X) : ℝ) = S2
    have : ee (-(PP p * ξ0) + x0.val * ((∑ i, b i * t i) * PP p - S2) + PP p * ((∑ i, b i * t i) * PP p - S2) / 2) * ee (θ * ((x0+p).val:ℝ)) =
      ee cst * ee (-(-(∑ i, b i * t i)/2 * ((x0+p).val:ℝ)^2 + (ξ0 - θ) * ((x0+p).val:ℝ) + (((x0+p).val:ℝ) + X)/2 * S2)) := by
      rw [← ee_add, ← ee_add, hP]
      congr 1
      simp only [cst]
      change -(PP p * ξ0) + X * ((∑ i, b i * t i) * PP p - S2) + PP p * ((∑ i, b i * t i) * PP p - S2) / 2 + θ * (X + PP p) = _
      ring
    calc _ = (win t R p : ℂ) * f (x0+p) * ψ (-x0) * (ee (-(PP p * ξ0) + x0.val * ((∑ i, b i * t i) * PP p - S2) + PP p * ((∑ i, b i * t i) * PP p - S2) / 2) * ee (θ * ((x0+p).val:ℝ))) := by ring
      _ = _ := by rw [this]; simp only [C0]; ring
  simp_rw [key]
  rw [← mul_sum, norm_mul, hC0, one_mul]
  congr 1
  refine Fintype.sum_equiv (Equiv.addLeft x0) _ _ fun p => ?_
  simp only [Equiv.coe_addLeft]
  rw [hprod p, hlin (x0+p)]
  simp only [zero_mul, sum_const_zero, add_zero]
  rfl
theorem unphase (z : ℂ) : ∃ c : ℂ, ‖c‖ ≤ 1 ∧ c * z = ‖z‖ := by
  by_cases h : z = 0
  · exact ⟨0, by simp, by simp [h]⟩
  · refine ⟨(‖z‖ : ℂ) / z, ?_, by field_simp⟩
    rw [norm_div, Complex.norm_real, norm_norm, div_self (norm_ne_zero_iff.mpr h)]
theorem toCircle_ee (x : ℝ) : (AddCircle.toCircle ((x : ℝ) : UnitAddCircle) : ℂ) = ee x := by
  rw [AddCircle.toCircle_apply_mk, Circle.coe_exp]
  unfold ee; congr 2; push_cast; ring
theorem equivIco_fr (z : ℝ) (h : |(AddCircle.equivIco 1 (-(1/2)) ((z : ℝ) : UnitAddCircle)).val| ≤ 1/16) :
    (AddCircle.equivIco 1 (-(1/2)) ((z : ℝ) : UnitAddCircle)).val = fr z := by
  have h1 : (((AddCircle.equivIco 1 (-(1/2)) ((z : ℝ) : UnitAddCircle)).val : ℝ) : UnitAddCircle) = (z : UnitAddCircle) :=
    AddCircle.coe_equivIco
  set w := (AddCircle.equivIco 1 (-(1/2)) ((z : ℝ) : UnitAddCircle)).val
  have h2 : ((z - w : ℝ) : UnitAddCircle) = 0 := by rw [AddCircle.coe_sub, h1, sub_self]
  rw [AddCircle.coe_eq_zero_iff] at h2
  obtain ⟨k, hk⟩ := h2
  simp at hk
  exact (fr_unique k (by linarith) (by linarith)).symm
set_option maxHeartbeats 4000000 in
theorem params (y : ℝ) (hy : 2 ≤ y) (r : ℕ) (hr : (r:ℝ) ≤ y) (n : ℝ) (hn : exp ((y+10)^10) ≤ n) :
    ∃ N R : ℕ, 64 ≤ (N:ℝ) ∧ 2 * (n * (2/N) + 1) ≤ (exp (-y) * exp (-y))^2/4 * n ∧ 1/(8*2^R) ≤ 2/(N:ℝ) ∧
      (∀ V e : ℝ, 0 < V → n ≤ 2 * (2*N)^(r+1) * V → e * (((exp (-y) * exp (-y))^2/2)^2/2 * V) ≤ n * (N * (1/(8*2^R))) →
        e ≤ (exp (-y) * exp (-y))/4) ∧
      (∀ V W D S0 : ℝ, 0 < V → 0 < W → n ≤ 2 * (2*N)^(r+1) * V → n ≤ 2^((r+1)*(2*R+5)) * W →
        ((exp (-y) * exp (-y))^2/2)^2/2 * V ≤ D → (exp (-y) * exp (-y))/4 * W * D ≤ n * S0 → exp (-(y+10)^10) ≤ S0 / n) ∧
      (((r+1)*(R+1) : ℕ) : ℝ) ≤ (y+10)^10 := by
  have hk : exp (-y) * exp (-y) = exp (-(2*y)) := by rw [← exp_add]; congr 1; ring
  have hk4 : ((exp (-(2*y)))^2/2)^2/2 = exp (-(8*y))/8 := by
    rw [div_pow, ← exp_nat_mul, ← exp_nat_mul]
    have : ((2:ℕ):ℝ) * (((2:ℕ):ℝ) * -(2*y)) = -(8*y) := by push_cast; ring
    rw [this]; ring
  have hk2 : (exp (-(2*y)))^2 = exp (-(4*y)) := by rw [← exp_nat_mul]; congr 1; push_cast; ring
  rw [hk, hk4, hk2]
  have e1 : (2.7:ℝ) ≤ exp 1 := by have := exp_one_gt_d9; linarith
  have e1' : exp 1 ≤ 2.72 := by have := exp_one_lt_d9; linarith
  have e5 : (66:ℝ) ≤ exp 5 := by
    have : exp 5 = (exp 1)^5 := by rw [← exp_nat_mul]; congr 1; norm_num
    rw [this]
    calc (66:ℝ) ≤ 2.7^5 := by norm_num
      _ ≤ _ := by gcongr
  have e4 : (32:ℝ) ≤ exp 4 := by
    have : exp 4 = (exp 1)^4 := by rw [← exp_nat_mul]; congr 1; norm_num
    rw [this]
    calc (32:ℝ) ≤ 2.7^4 := by norm_num
      _ ≤ _ := by gcongr
  have e2 : (2:ℝ) ≤ exp 1 := by linarith
  obtain ⟨s, hs⟩ : ∃ s, s = y + 5 := ⟨_, rfl⟩
  have hs7 : 7 ≤ s := by linarith
  have hbig : s^5 ≤ (y+10)^10 := by
    calc s^5 ≤ s^10 := pow_le_pow_right₀ (by linarith) (by norm_num)
      _ ≤ _ := by apply pow_le_pow_left₀ (by linarith); linarith
  have hs2 : 49 ≤ s^2 := by nlinarith
  have hs3 : 49 * s ≤ s^3 := by nlinarith
  have hs5 : 49 * s^3 ≤ s^5 := by
    have : s^5 = s^2 * s^3 := by ring
    rw [this]; gcongr
  have hs23 : 7 * s^2 ≤ s^3 := by nlinarith [sq_nonneg s]
  have h4y : (9:ℝ) ≤ exp (4*y) := by have := add_one_le_exp (4*y); linarith
  obtain ⟨N, hN⟩ : ∃ N : ℕ, N = ⌈32 * exp (4*y)⌉₊ := ⟨_, rfl⟩
  have hN1 : 32 * exp (4*y) ≤ N := by rw [hN]; exact Nat.le_ceil _
  have hN2 : (N:ℝ) < 32 * exp (4*y) + 1 := by rw [hN]; exact Nat.ceil_lt_add_one (by positivity)
  have hN0 : (0:ℝ) < N := by linarith
  have hN3 : 2 * (N:ℝ) ≤ exp (4*y+5) := by
    rw [exp_add]
    nlinarith
  obtain ⟨R, hR⟩ : ∃ R : ℕ, R = ⌈8 * s^2⌉₊ := ⟨_, rfl⟩
  have hR1 : 8 * s^2 ≤ R := by rw [hR]; exact Nat.le_ceil _
  have hR2 : (R:ℝ) < 8 * s^2 + 1 := by rw [hR]; exact Nat.ceil_lt_add_one (by positivity)
  have hR3 : exp (4 * s^2) ≤ 2^R := by
    have l2 : (1/2:ℝ) ≤ log 2 := by have := log_two_gt_d9; linarith
    rw [← Real.exp_log (show (0:ℝ) < 2^R by positivity), Real.log_pow]
    apply exp_le_exp.mpr
    nlinarith
  have hVb : ∀ V : ℝ, 0 < V → n ≤ 2 * (2*N)^(r+1) * V → n ≤ exp (1 + (y+1)*(4*y+5)) * V := by
    intro V hV h
    refine h.trans ?_
    have : (2*(N:ℝ))^(r+1) ≤ exp ((y+1)*(4*y+5)) := by
      calc (2*(N:ℝ))^(r+1) ≤ (exp (4*y+5))^(r+1) := by gcongr
        _ = exp (((r+1:ℕ):ℝ) * (4*y+5)) := by rw [← exp_nat_mul]
        _ ≤ _ := by
          apply exp_le_exp.mpr
          push_cast
          have : (0:ℝ) ≤ 4*y+5 := by linarith
          gcongr
    rw [exp_add]
    gcongr
  have hn0 : 0 < n := lt_of_lt_of_le (exp_pos _) hn
  have h8N : 8 * (N:ℝ) ≤ 2^R := by
    refine le_trans ?_ hR3
    calc 8 * (N:ℝ) ≤ exp 5 * exp (4*y+5) := by nlinarith [exp_pos (4*y+5)]
      _ = exp (4*y+10) := by rw [← exp_add]; congr 1; ring
      _ ≤ _ := by apply exp_le_exp.mpr; nlinarith
  refine ⟨N, R, by linarith, ?_, ?_, ?_, ?_, ?_⟩
  · have a1 : 2/(N:ℝ) ≤ exp (-(4*y))/16 := by
      rw [div_le_div_iff₀ hN0 (by norm_num)]
      have : exp (-(4*y)) * exp (4*y) = 1 := by rw [← exp_add]; simp
      nlinarith [exp_pos (-(4*y))]
    have a2 : 16 ≤ exp (-(4*y)) * n := by
      have : exp (4*y+4) ≤ n := by
        refine le_trans (exp_le_exp.mpr ?_) hn
        refine le_trans ?_ hbig
        nlinarith
      calc (16:ℝ) ≤ exp 4 := by linarith
        _ = exp (-(4*y)) * exp (4*y+4) := by rw [← exp_add]; congr 1; ring
        _ ≤ _ := by gcongr
    have a3 : n * (2/(N:ℝ)) ≤ n * (exp (-(4*y))/16) := by gcongr
    nlinarith
  · rw [div_le_div_iff₀ (by positivity) hN0]
    nlinarith
  · intro V e hV h1 h2
    have h3 := hVb V hV h1
    have h4 : e * (exp (-(8*y))/8 * V) ≤ exp (1 + (y+1)*(4*y+5)) * V * (N * (1/(8*2^R))) :=
      h2.trans (by gcongr)
    have h5 : e * exp (-(8*y)) ≤ exp (1 + (y+1)*(4*y+5)) * N / 2^R := by
      have : V * (e * exp (-(8*y))) ≤ V * (exp (1 + (y+1)*(4*y+5)) * N / 2^R) := by
        have q1 : V * (e * exp (-(8*y))) = 8 * (e * (exp (-(8*y))/8 * V)) := by ring
        have q2 : V * (exp (1 + (y+1)*(4*y+5)) * N / 2^R) = 8 * (exp (1 + (y+1)*(4*y+5)) * V * (N * (1/(8*2^R)))) := by
          field_simp
        rw [q1, q2]; linarith
      exact le_of_mul_le_mul_left this hV
    have h6 : exp (1 + (y+1)*(4*y+5)) * N / 2^R ≤ exp (-(8*y)) * (exp (-(2*y))/4) := by
      rw [div_le_iff₀ (by positivity)]
      calc exp (1 + (y+1)*(4*y+5)) * N ≤ exp (1 + (y+1)*(4*y+5)) * exp (4*y+5) / 2 := by
            have := exp_pos (1 + (y+1)*(4*y+5)); nlinarith
        _ = exp (1 + (y+1)*(4*y+5) + (4*y+5)) / 2 := by rw [← exp_add]
        _ ≤ exp (4*s^2 - 10*y - 1) / 2 := by
            gcongr
            rw [hs]; nlinarith
        _ ≤ exp (-(8*y)) * (exp (-(2*y))/4) * exp (4 * s^2) := by
            have : exp (4*s^2 - 10*y - 1) * exp 1 = exp (-(8*y)) * exp (-(2*y)) * exp (4*s^2) := by
              rw [← exp_add, ← exp_add, ← exp_add]; congr 1; ring
            have q := exp_pos (4*s^2 - 10*y - 1)
            nlinarith
        _ ≤ _ := by gcongr
    have h7 := h5.trans h6
    rw [mul_comm] at h7
    exact le_of_mul_le_mul_left h7 (exp_pos _)
  · intro V W D S hV hW h1 h2 h3 h4
    have v1 := hVb V hV h1
    have w1 : n ≤ exp ((y+1)*(16*s^2+7)) * W := by
      refine h2.trans ?_
      gcongr
      calc (2:ℝ)^((r+1)*(2*R+5)) ≤ (exp 1)^((r+1)*(2*R+5)) := by gcongr
        _ = exp ((((r+1)*(2*R+5) : ℕ):ℝ) * 1) := by rw [← exp_nat_mul]
        _ ≤ _ := by
          apply exp_le_exp.mpr
          push_cast
          rw [mul_one]
          exact mul_le_mul (by linarith) (by linarith) (by positivity) (by linarith)
    set a := exp (1 + (y+1)*(4*y+5)) with ha
    set d := exp ((y+1)*(16*s^2+7)) with hd
    have ap : 0 < a := exp_pos _
    have dp : 0 < d := exp_pos _
    have S1 : exp (-(2*y))/4 * W * (exp (-(8*y))/8 * V) ≤ n * S := by
      refine le_trans ?_ h4
      gcongr
    have S2 : exp (-(2*y)) * exp (-(8*y)) / 32 * (n * n) ≤ a * d * (n * S) := by
      have : n * n ≤ (a * V) * (d * W) := mul_le_mul v1 w1 hn0.le (by positivity)
      calc _ ≤ exp (-(2*y)) * exp (-(8*y)) / 32 * ((a * V) * (d * W)) := by gcongr
        _ = a * d * (exp (-(2*y))/4 * W * (exp (-(8*y))/8 * V)) := by ring
        _ ≤ _ := by gcongr
    have S3 : exp (-(2*y)) * exp (-(8*y)) / 32 ≤ a * d * (S / n) := by
      have : n * n * (exp (-(2*y)) * exp (-(8*y)) / 32) ≤ n * n * (a * d * (S / n)) := by
        have : n * n * (a * d * (S / n)) = a * d * (n * S) := by field_simp
        rw [this]; linarith
      exact le_of_mul_le_mul_left this (by positivity)
    have S4 : a * d * exp (-(y+10)^10) ≤ exp (-(2*y)) * exp (-(8*y)) / 32 := by
      have q : a * d * exp (-(y+10)^10) * exp 4 ≤ exp (-(2*y)) * exp (-(8*y)) := by
        rw [ha, hd, ← exp_add, ← exp_add, ← exp_add, ← exp_add]
        apply exp_le_exp.mpr
        have q1 : 1 + (y+1)*(4*y+5) + 10 * y + 4 ≤ 4 * s^2 := by rw [hs]; nlinarith
        have q2 : (y+1)*(16*s^2+7) ≤ s * (17 * s^2) := by
          apply mul_le_mul <;> nlinarith
        nlinarith
      have : 0 < a * d * exp (-(y+10)^10) := by positivity
      nlinarith
    have S5 := S4.trans S3
    exact le_of_mul_le_mul_left S5 (by positivity)
  · refine le_trans ?_ hbig
    push_cast
    calc ((r:ℝ)+1) * (R+1) ≤ s * (9 * s^2) := by
          apply mul_le_mul
          · linarith
          · linarith
          · positivity
          · linarith
      _ ≤ _ := by nlinarith
end OMAU3
open OMAU3 Real Finset
theorem OMA.AP4Counting.published_bracket_integration :
    OMA.AP4Counting.cyclicBracketIntegration := by
  refine ⟨10, by norm_num, ?_⟩
  intro n y f S r t c b a u hy hn hf hS hr htc hcorr
  simp only [Nat.cast_ofNat] at hn ⊢
  have hn0 : (0:ℝ) < (n:ℕ) := by exact_mod_cast n.pos
  have : NeZero (n:ℕ) := ⟨n.pos.ne'⟩
  have ht : ∀ i, Isn (n:ℕ) (t i) := fun i => (htc i).2.1
  let gg : Fin r → ZMod n → ℝ := fun i h => fr (((h.val:ℝ)-u.val)*t i-c i)
  let ξ : ZMod n → ℝ := fun h => a + ∑ i, gg i h * b i
  have hcorr' : ∀ h ∈ S, (∀ i, |gg i h| ≤ 1/16) ∧ exp (-y) * (n:ℕ) ≤ ‖∑ x, f x * star (f (x+h)) * ee (-(x.val * ξ h))‖ := by
    intro h hh
    obtain ⟨h1, h2⟩ := hcorr h hh
    have h3 := fun i => equivIco_fr _ (h1 i)
    refine ⟨fun i => ?_, ?_⟩
    · exact (congrArg abs (h3 i)).symm.le.trans (h1 i)
    · rw [Finset.expect_eq_sum_div_card, norm_div] at h2
      simp only [card_univ, ZMod.card, Complex.norm_natCast] at h2
      rw [le_div_iff₀ hn0] at h2
      refine h2.trans (le_of_eq ?_)
      congr 1
      refine sum_congr rfl fun x _ => ?_
      rw [toCircle_ee, ee_star]
      congr 3
      simp only [ξ, gg]
      congr 3
      exact funext fun i => by rw [h3 i]
  choose cc hcc1 hcc2 using fun h : ZMod n => unphase (∑ x, f x * star (f (x+h)) * ee (-(x.val * ξ h)))
  let C : ZMod n → ℂ := fun h => if h ∈ S then cc h else 0
  have hC : ∀ h, ‖C h‖ ≤ 1 := by
    intro h; simp only [C]; split_ifs
    · exact hcc1 h
    · simp
  have hCS : ∀ h, C h ≠ 0 → h ∈ S := by
    intro h hh; by_contra hc; exact hh (by simp [C, hc])
  have hξ : ∀ p w : ZMod n, C (p-w) ≠ 0 → nu t w ≤ 1/8 → ξ (p-w) = ξ p - LL t b w := by
    intro p w hp hw
    have h1 := (hcorr' _ (hCS _ hp)).1
    simp only [ξ]
    unfold LL
    rw [add_sub_assoc, ← sum_sub_distrib]
    congr 1
    refine sum_congr rfl fun i _ => ?_
    have h2 : |sg (t i) w| ≤ 1/8 := (le_nu t w (some i)).trans hw
    have h3 : gg i p = gg i (p-w) + sg (t i) w := by
      obtain ⟨z, hz⟩ := t_add (ht i) (p-w) w
      rw [sub_add_cancel] at hz
      refine fr_unique (z + round (((((p-w).val:ℕ):ℝ)-u.val)*t i-c i) + round (t i * w.val)) ?_ ?_
      · simp only [gg]; unfold sg fr; push_cast; linarith
      · have := abs_add_le (gg i (p-w)) (sg (t i) w); have := h1 i; linarith
    rw [h3]; ring
  have hk : exp (-y) * exp (-y) * ((Fintype.card (ZMod n) : ℕ) : ℝ)^2 ≤
      ‖∑ x, ∑ z, f x * (star (f z) * C (z-x) * ee (-((x.val:ℝ) * ξ (z-x))))‖ := by
    have e1 : ∑ x, ∑ z, f x * (star (f z) * C (z-x) * ee (-((x.val:ℝ) * ξ (z-x)))) =
        ∑ h ∈ S, ((‖∑ x, f x * star (f (x+h)) * ee (-(x.val * ξ h))‖ : ℝ) : ℂ) := by
      have : ∀ x, ∑ z, f x * (star (f z) * C (z-x) * ee (-((x.val:ℝ) * ξ (z-x)))) =
          ∑ h, f x * (star (f (x+h)) * C h * ee (-((x.val:ℝ) * ξ h))) := by
        intro x
        refine (Fintype.sum_equiv (Equiv.addLeft x) _ _ fun h => ?_).symm
        simp
      simp_rw [this]
      rw [sum_comm]
      have e2 : ∀ h, ∑ x, f x * (star (f (x+h)) * C h * ee (-((x.val:ℝ) * ξ h))) =
        if h ∈ S then ((‖∑ x, f x * star (f (x+h)) * ee (-(x.val * ξ h))‖ : ℝ) : ℂ) else 0 := by
        intro h
        by_cases hh : h ∈ S
        · rw [if_pos hh, ← hcc2 h, mul_sum]
          refine sum_congr rfl fun x _ => ?_
          simp only [C, if_pos hh]; ring
        · rw [if_neg hh]
          simp [C, hh]
      simp_rw [e2]
      rw [sum_ite_mem, univ_inter]
    rw [e1, ← Complex.ofReal_sum, Complex.norm_real, ZMod.card]
    refine le_trans ?_ (le_abs_self _)
    calc exp (-y) * exp (-y) * ((n:ℕ):ℝ)^2 = (exp (-y) * (n:ℕ)) * (exp (-y) * (n:ℕ)) := by ring
      _ ≤ #S * (exp (-y) * (n:ℕ)) := by gcongr
      _ ≤ _ := by
        rw [← nsmul_eq_mul]
        exact card_nsmul_le_sum _ _ _ fun h hh => (hcorr' h hh).2
  obtain ⟨N, R, hN, hbad, hηR, pe, pf, pm⟩ := params y hy r hr (n:ℕ) hn
  have hN32 : 32 ≤ (N:ℝ) := by linarith
  have hN0 : 0 < N := by
    have : (0:ℝ) < N := by linarith
    exact_mod_cast this
  have hN0' : (0:ℝ) < N := by linarith
  set k := exp (-y) * exp (-y) with hkdef
  have kpos : 0 < k := by positivity
  have k1 : k ≤ 1 := by
    have : exp (-y) ≤ 1 := exp_le_one_iff.mpr (by linarith)
    have := exp_pos (-y)
    rw [hkdef]; nlinarith
  have hbad1 : (#(univ \ good n (2/N)) : ℝ) ≤ k^2/4 * ((Fintype.card (ZMod n) : ℕ) : ℝ) := by
    rw [ZMod.card]
    exact (good_bad (by positivity)).trans hbad
  have hbad2 : (#(univ \ good n (2/N)) : ℝ) ≤ k/4 * ((Fintype.card (ZMod n) : ℕ) : ℝ) := by
    refine hbad1.trans ?_
    gcongr
    nlinarith
  have hloc := loc ht b
  have hV := V_ge ht N hN0
  set V := ∑ p : ZMod n, vv (nu t) (N:ℝ) p with hVdef
  have hV0 : 0 < V := by
    by_contra hc; push Not at hc
    have : 2 * (2*(N:ℝ))^(r+1) * V ≤ 0 := mul_nonpos_of_nonneg_of_nonpos (by positivity) hc
    linarith
  have hf2 : ∀ x, ‖star (f x)‖ ≤ 1 := fun x => by rw [norm_star]; exact hf x
  have hval : ∀ s ∈ good n (2/(N:ℝ)), ∀ w : ZMod n, nu t w ≤ 2/(N:ℝ) → ((s+w).val : ℝ) = s.val + PP w :=
    fun s hs w hw => good_val s hs w hw
  obtain ⟨A, B, hA, hB, hAB⟩ := first hloc hN32 f (fun x => star (f x)) C hf hf2 hC ξ (fun x => (x.val:ℝ)) (good n (2/N)) (2/N) k kpos hξ hval le_rfl hk hbad1 V hVdef hV0
  obtain ⟨D, hDν, hDc, hDh⟩ := sym hloc hN32 A B hA hB V (k^2/2) hVdef hV0 (by positivity) hAB
  have h2N : 2/(N:ℝ) ≤ 1/32 := by rw [div_le_div_iff₀ hN0' (by norm_num)]; linarith
  have hD : ∀ d ∈ D, nu t d ≤ 1/32 := fun d hd => (hDν d hd).trans h2N
  have hD0 : 0 < #D := by
    have : (0:ℝ) < #D := lt_of_lt_of_le (by positivity) hDc
    exact_mod_cast this
  have hW := win_sum ht R
  set W := ∑ p : ZMod n, win t R p with hWdef
  have hW0 : 0 < W := by
    by_contra hc; push Not at hc
    have : 2^((r+1)*(2*R+5)) * W ≤ 0 := mul_nonpos_of_nonneg_of_nonpos (by positivity) hc
    linarith
  obtain ⟨x0, hx0, ξ0, ψ, hmain⟩ := second hloc f (fun x => star (f x)) C hf hf2 hC ξ (fun x => (x.val:ℝ)) (good n (2/N)) (2/N) k kpos hξ hval hk hbad2
    D hD (fun d hd d' hd' e => dbl_inj (hD d hd) (hD d' hd') e) hD0 (win t R) (win_nn t R)
    (fun p hp => ⟨((win_supp hp).trans hηR).trans h2N, (win_supp hp).trans hηR⟩) W hWdef hW0
    (fun p hp d hd => by
      refine pe V _ hV0 hV ((hDh d hd p (((win_supp hp).trans hηR).trans h2N)).trans ?_)
      rw [ZMod.card]
      gcongr
      exact win_supp hp)
  obtain ⟨m, τ, γ, μ, ν, κ, α, β, hm, hsum⟩ := pack ht b f R (2/N) hηR x0 hx0 ξ0 ψ
  refine ⟨m, τ, γ, μ, ν, κ, α, β, ?_, ?_⟩
  · rw [hm]; exact pm
  · rw [Finset.expect_eq_sum_div_card, norm_div, ← hsum]
    simp only [card_univ, ZMod.card, Complex.norm_natCast]
    rw [ZMod.card] at hmain
    exact pf V W #D _ hV0 hW0 hV hW hDc hmain

namespace Erdos142QuadraticInverse

open Finset MvPolynomial Real Set OMA.AP4Counting
open scoped NNReal Pointwise ComplexConjugate

private def moment {G : Type*} [AddCommGroup G] [Fintype G] :
    ℕ → (G → ℂ) → ℂ :=
  Nat.rec (fun f => 𝔼 x, f x)
    (fun _ m f => 𝔼 h, m fun x => f x * star (f (x+h)))

private lemma moment_three {G : Type*} [AddCommGroup G] [Fintype G] (f : G → ℂ) :
    (moment 3 f).re = complexCubicEnergy f := by
  rw [e142L28]
  let D (h : G) (g : G → ℂ) (x : G) := g x * star (g (x+h))
  change (𝔼 h : G, 𝔼 a : G, 𝔼 c : G, 𝔼 x : G, D c (D a (D h f)) x).re = _
  simp only [Complex.re_expect]
  apply Finset.expect_congr rfl
  intro h _
  apply Finset.expect_congr rfl
  intro a _
  rw [Finset.expect_comm]
  apply Finset.expect_congr rfl
  intro x _
  apply Finset.expect_congr rfl
  intro c _
  congr 1
  simp only [D, Complex.star_def, map_mul, Complex.conj_conj, add_comm, add_left_comm]
  ring

private lemma moment_norm_le {G : Type*} [AddCommGroup G] [Fintype G] [Nonempty G]
    (j : ℕ) (f : G → ℂ) (t : ℝ) (ht : t ≤ 1) (hf : ∀ x, ‖f x‖ ≤ t) :
    ‖moment j f‖ ≤ t := by
  induction j generalizing f with
  | zero =>
      change ‖𝔼 x, f x‖ ≤ t
      exact (RCLike.norm_expect_le (K := ℂ)).trans (by
        simpa only [Fintype.expect_const] using
          Finset.expect_le_expect (s := Finset.univ) (fun x _ => hf x))
  | succ j ih =>
      change ‖𝔼 h, moment j (fun x => f x * star (f (x+h)))‖ ≤ t
      have hstep (h x : G) : ‖f x * star (f (x+h))‖ ≤ t := by
        rw [norm_mul, norm_star]
        exact (mul_le_of_le_one_right (norm_nonneg (f x)) ((hf (x+h)).trans ht)).trans (hf x)
      have hav : (𝔼 h, ‖moment j (fun x => f x * star (f (x+h)))‖) ≤
          𝔼 _h : G, t :=
        Finset.expect_le_expect (fun h _ => ih _ (hstep h))
      exact (RCLike.norm_expect_le (K := ℂ)).trans (hav.trans_eq (Fintype.expect_const t))

private lemma threshold {G : Type*} [AddCommGroup G] [Fintype G] (f : G → ℂ) (p : ℝ)
    (h : exp (-p) ≤ (moment 3 f).re ^ ((2^3 : ℝ)⁻¹)) :
    exp (-p)^8 ≤ complexCubicEnergy f := by
  have hn : 0 ≤ complexCubicEnergy f :=
    Finset.expect_nonneg (fun _ _ => Finset.sum_nonneg (fun _ _ => sq_nonneg _))
  rw [moment_three] at h
  have hs : (2 : ℝ)^3 = (8 : ℕ) := by norm_num
  rw [hs] at h
  have h' := (Real.le_rpow_inv_iff_of_pos (exp_pos _).le hn
    (by norm_num : (0 : ℝ) < (8 : ℕ))).mp h
  rwa [Real.rpow_natCast] at h'

private lemma singleton_chart {N : ℕ} [NeZero N] (a : ZMod N) :
    positiveCyclicPatch N 2 (6 + log N) (fun x => if x = a then 1 else 0) := by
  classical
  have hN : (1 : ℝ) ≤ N := by exact_mod_cast NeZero.pos N
  have hpos : (0 : ℝ) < N := zero_lt_one.trans_le hN
  let w : Fin 1 → ℕ := fun _ => 1
  let P (i : Fin 1) : MvPolynomial (Unit ⊕ Fin i) ℝ :=
    C ((N : ℝ)⁻¹) * X (Sum.inl ()) - C ((N : ℝ)⁻¹ * (a.val : ℝ))
  let b (z : Fin 1 → ℝ) := max 0 (1 - 4 * (N : ℝ) * |z 0|)
  let L : ℝ≥0 := 4 * N
  have hL : (L : ℝ) = 4 * (N : ℝ) := by simp [L]
  refine ⟨1, w, P, b, L, monotone_const, fun _ => by norm_num [w], ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro i
    dsimp only [P]
    apply Submodule.sub_mem
    · simp [C_mul_X_eq_monomial, Finsupp.weight_single, w]
    · rw [C_apply, monomial_mem_restrictSupport]
      exact Or.inl (by simp [w])
  · intro z
    constructor
    · exact le_max_left _ _
    · apply max_le (by norm_num)
      nlinarith [abs_nonneg (z 0)]
  · intro z hz i
    have hi : i = 0 := Subsingleton.elim _ _
    rw [hi]
    have hb : 0 < 1 - 4 * (N : ℝ) * |z 0| := by
      by_contra! h
      exact hz (max_eq_left h)
    nlinarith [mul_nonneg (sub_nonneg.mpr hN) (abs_nonneg (z 0))]
  · have hb : LipschitzWith L (fun t : ℝ => max 0 (1 - 4 * (N : ℝ) * |t|)) := by
      apply LipschitzWith.const_max
      apply LipschitzWith.of_dist_le_mul
      intro x y
      rw [hL, Real.dist_eq, Real.dist_eq, show
        1 - 4 * (N : ℝ) * |x| - (1 - 4 * (N : ℝ) * |y|) =
          -(4 * (N : ℝ)) * (|x| - |y|) by ring, abs_mul, abs_neg, abs_of_nonneg (by positivity)]
      exact mul_le_mul_of_nonneg_left (abs_abs_sub_abs_le_abs_sub _ _) (by positivity)
    exact LipschitzWith.of_dist_le_mul fun x y =>
      (hb.dist_le_mul (x 0) (y 0)).trans
        (mul_le_mul_of_nonneg_left (dist_le_pi_dist x y 0) L.coe_nonneg)
  · rw [hL]
    have hl := Real.log_le_log (show 0 < 2 + 4*(N : ℝ) by positivity)
      (show 2 + 4*(N : ℝ) ≤ 6*(N : ℝ) by linarith)
    rw [Real.log_mul (by norm_num : (6 : ℝ) ≠ 0) hpos.ne'] at hl
    have h6 := Real.log_le_sub_one_of_pos (by norm_num : (0 : ℝ) < 6)
    norm_num at h6 ⊢
    linarith
  · intro u
    let term (z : Fin 1 → ℤ) := b (fun i => (z i : ℝ) - aeval
      (Sum.elim (fun _ => (u.val : ℝ)) (fun j => (z (j.castLE i.isLt.le) : ℝ))) (P i))
    have eval (z : Fin 1 → ℤ) :
        term z = max 0 (1 - 4 * |(z 0 : ℝ) * N - (u.val : ℝ) + (a.val : ℝ)|) := by
      simp only [term, b, P, map_sub, map_mul, aeval_C, aeval_X, Sum.elim_inl,
        Algebra.algebraMap_self_apply]
      have he : (N : ℝ) * ((z 0 : ℝ) -
          ((N : ℝ)⁻¹ * (u.val : ℝ) - (N : ℝ)⁻¹ * (a.val : ℝ))) =
          (z 0 : ℝ) * N - (u.val : ℝ) + (a.val : ℝ) := by
        field_simp [hpos.ne']
        <;> ring
      rw [mul_assoc]
      congr 2
      rw [← he, abs_mul, abs_of_pos hpos]
    have hz (z : Fin 1 → ℤ) (hne : term z ≠ 0) :
        z = 0 ∧ u = a := by
      let k : ℤ := z 0 * (N : ℤ) - (u.val : ℤ) + (a.val : ℤ)
      have hk : (k : ℝ) = (z 0 : ℝ) * N - (u.val : ℝ) + (a.val : ℝ) := by
        push_cast [k]
        rfl
      rw [eval, ← hk] at hne
      have hsmall : |(k : ℝ)| < 1 := by
        by_contra! h
        exact hne (max_eq_left (by linarith))
      have hk0 : k = 0 := by
        have hSmall : |k| < 1 := by exact_mod_cast hsmall
        obtain ⟨hl, hr⟩ := abs_lt.mp hSmall
        omega
      have hu : u = a := by
        have hzmod := congrArg (fun t : ℤ => (t : ZMod N)) hk0
        simp only [k, Int.cast_add, Int.cast_sub, Int.cast_mul, Int.cast_natCast,
          ZMod.natCast_self, mul_zero, zero_sub, ZMod.natCast_zmod_val, Int.cast_zero] at hzmod
        exact neg_add_eq_zero.mp hzmod
      have hzu : z 0 = 0 := by
        rw [show k = z 0 * (N : ℤ) by simp [k, hu]] at hk0
        exact (mul_eq_zero.mp hk0).resolve_right (by exact_mod_cast hpos.ne')
      refine ⟨funext (fun i => ?_), hu⟩
      simpa only [show i = 0 from Subsingleton.elim _ _, Pi.zero_apply] using hzu
    change (if u = a then (1 : ℂ) else 0) = ((∑' z, term z : ℝ) : ℂ)
    rw [tsum_eq_single (0 : Fin 1 → ℤ) (fun z hz' => by
      by_contra h; exact hz' (hz z h).1)]
    by_cases h : u = a
    · simp [eval, h]
    · rw [if_neg h, show term 0 = 0 by by_contra h'; exact h (hz 0 h').2]
      simp

private lemma small_modulus_inverse {N : ℕ} [NeZero N] (p y r : ℝ)
    (f : ZMod N → ℂ) (hf : ∀ x, ‖f x‖ ≤ 1)
    (hE : exp (-p)^8 ≤ complexCubicEnergy f)
    (hy : (N : ℝ) ≤ exp y) (hc : 6 + y ≤ r) (hr : 8*p + y ≤ r) :
    ∃ g, positiveCyclicPatch N 2 r g ∧ exp (-r) ≤ ‖𝔼 x, f x * star (g x)‖ := by
  classical
  obtain ⟨a, ha⟩ := Finite.exists_max (fun x : ZMod N => ‖f x‖)
  have he : exp (-p)^8 ≤ ‖f a‖ :=
    hE.trans ((moment_three f).ge.trans ((Complex.re_le_norm _).trans
      (moment_norm_le 3 f _ (hf a) ha)))
  let g : ZMod N → ℂ := fun x => if x = a then 1 else 0
  have hpos : (0 : ℝ) < N := by exact_mod_cast NeZero.pos N
  have hlog : Real.log N ≤ y := (Real.log_le_iff_le_exp hpos).mpr hy
  refine ⟨g, e142L343 (singleton_chart a) (by linarith), ?_⟩
  have heq : (𝔼 x, f x * star (g x)) = f a / (N : ℂ) := by
    rw [Finset.expect_eq_sum_div_card, Finset.card_univ, ZMod.card]
    congr 1
    simp [g, mul_ite, Finset.sum_ite_eq']
  rw [heq, norm_div, Complex.norm_natCast]
  have hδ : exp (-(8*p)) = exp (-p)^8 := by
    rw [← Real.exp_nat_mul]
    congr 1
    push_cast
    ring
  calc
    exp (-r) ≤ exp (-(8*p+y)) := Real.exp_le_exp.mpr (by linarith)
    _ = exp (-p)^8 / exp y := by rw [← hδ, ← Real.exp_sub]; congr 1; ring
    _ ≤ ‖f a‖ / N := div_le_div₀ (by positivity) he hpos hy

private lemma proper_kernel_basis : ProperKernelExtraction.Erdos142Integral.Input :=
  ProperKernelExtraction.Erdos142Integral.forward

end Erdos142QuadraticInverse

open Erdos142QuadraticInverse OMA.AP4Counting

set_option maxHeartbeats 1000000 in
theorem OMA.solution : OMA.R_Erdos142_erdos_142_variants_lower_R1_H2_R1_H1_R3_H1_R4_H1_R1_H3_R1.H1 := by
  classical
  obtain ⟨K, hK, inverse⟩ := e142L108 published_bracket_integration
    (fun U hU => cyclic_model 2 6 U hU (by decide)) proper_kernel_basis
  let C := K + 2
  refine ⟨C, by dsimp [C]; omega, ?_⟩
  intro N _ p hp f hf M hM r
  have hE := threshold f p hM
  let y : ℝ := (p + K)^K
  have hK' : (2 : ℝ) ≤ K := by exact_mod_cast hK
  have hy : 1 ≤ y := one_le_pow₀ (by linarith)
  have hbudget : y + 8*p + 6 ≤ r := by
    have hpy : (p + (K : ℝ))^K ≤ (p + (C : ℝ))^K := by
      apply pow_le_pow_left₀ (by positivity)
      push_cast [C]
      linarith
    have hsq : 8*p + 7 ≤ (p+(C : ℝ))^2 := by
      push_cast [C]
      nlinarith only [hK', sq_nonneg p, mul_nonneg (show 0 ≤ p by linarith) (sub_nonneg.mpr hK'),
        mul_nonneg (show 0 ≤ (K : ℝ) + 4 by linarith) (sub_nonneg.mpr hK')]
    change _ ≤ (p + (C : ℝ))^(K+2)
    rw [pow_add]
    refine le_trans ?_ (mul_le_mul hpy hsq (by linarith) (by positivity))
    nlinarith only [mul_nonneg (sub_nonneg.mpr hy) (show 0 ≤ 8*p+6 by linarith)]
  suffices hh : ∃ g, positiveCyclicPatch N 2 r g ∧ Real.exp (-r) ≤ ‖𝔼 x, f x * star (g x)‖ by
    obtain ⟨g, ⟨d,w,P,b,L,hw,hi,hP,hb,hsupp,hl,hcost,he⟩, hcorr⟩ := hh
    refine ⟨fun x => (g x).re, ⟨d,w,P,b,L,hw,hi,hP,hb,hsupp,hl,hcost,fun x => ?_⟩, ?_⟩
    · simpa only [Complex.ofReal_re] using congrArg Complex.re (he x)
    · have hreal (x : ZMod N) : star (g x) = (((g x).re : ℝ) : ℂ) := by
        rw [he x, Complex.ofReal_re]
        simp
      simp only [hreal] at hcorr
      exact hcorr
  by_cases hN : Real.exp y ≤ (N : ℝ)
  · let n : ℕ+ := ⟨N, NeZero.pos N⟩
    obtain ⟨g, hg, hcorr⟩ := inverse n p hp f hf hN hE
    have hyr : y ≤ r := by linarith
    exact ⟨g, e142L343 hg hyr, (Real.exp_le_exp.mpr (neg_le_neg hyr)).trans hcorr⟩
  · exact small_modulus_inverse p y r f hf hE (le_of_not_ge hN) (by linarith) (by linarith)

