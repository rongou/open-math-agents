import OMAStatements.S_mo_342756
import Mathlib.Analysis.SpecificLimits.Normed

open OMA.S_mo_342756 Finset
open scoped BigOperators Topology

namespace OMA.P_mo_342756

lemma tuples {n m : ℕ} {t : Fin n → ℕ} :
    t ∈ decTuples n m ↔ (∀ i, t i ≤ m) ∧ Antitone t := by
  induction n generalizing m with
  | zero =>
    have ht : t = Fin.elim0 := funext fun i => Fin.elim0 i
    subst t
    simp [decTuples, Antitone]
  | succ n ih =>
    rw [decTuples, mem_biUnion]
    constructor
    · rintro ⟨a, ha, ht⟩
      obtain ⟨u, hu, rfl⟩ := mem_image.mp ht
      obtain ⟨hb, hd⟩ := ih.mp hu
      have ham : a ≤ m := by simpa using ha
      refine ⟨Fin.cases (by simpa using ham) (fun i => by simpa using (hb i).trans ham), ?_⟩
      intro i j
      refine Fin.cases ?_ (fun a => ?_) i
      · refine Fin.cases ?_ (fun b => ?_) j
        · intro _; exact le_rfl
        · intro _; simpa using hb b
      · refine Fin.cases ?_ (fun b => ?_) j
        · simp
        · intro h; simpa using hd (Fin.succ_le_succ_iff.mp h)
    · rintro ⟨hb, hd⟩
      refine ⟨t 0, mem_range.mpr (Nat.lt_succ_of_le (hb 0)), mem_image.mpr ⟨Fin.tail t, ?_, Fin.cons_self_tail t⟩⟩
      exact ih.mpr ⟨fun i => hd (Fin.zero_le i.succ), fun _ _ h => hd (Fin.succ_le_succ_iff.mpr h)⟩

lemma slice {n m : ℕ} {v : Fin (n + 1) → ℤ} :
    v ∈ hilbertSlice n m ↔ InDualCone n m v ∧ v 0 = 1 := by
  rw [hilbertSlice, mem_image]
  constructor
  · rintro ⟨t, ht, rfl⟩
    obtain ⟨hb, hd⟩ := tuples.mp ht
    exact ⟨⟨by simp, fun i => by simp, fun i => by simpa using (hb i),
      fun i j h => by simpa using hd h⟩, by simp⟩
  · rintro ⟨⟨_, hn, hb, hd⟩, h0⟩
    have hv (i : Fin n) : ((v i.succ).toNat : ℤ) = v i.succ := Int.toNat_of_nonneg (hn i)
    refine ⟨fun i => (v i.succ).toNat, tuples.mpr ⟨?_, ?_⟩, ?_⟩
    · intro i
      have hh : ((v i.succ).toNat : ℤ) ≤ (m : ℤ) := (hv i).trans_le (by simpa [h0] using hb i)
      exact_mod_cast hh
    · intro i j h
      exact Int.toNat_le_toNat (hd i j h)
    · exact funext (Fin.cases (by simpa using h0.symm) (fun i => by simpa using hv i))

lemma pointed {n m : ℕ} {v : Fin (n + 1) → ℤ} (hv : InDualCone n m v) (h0 : v 0 = 0) :
    v = 0 := by
  refine funext (Fin.cases h0 fun i => ?_)
  have := hv.2.2.1 i
  have := hv.2.1 i
  simp [h0] at *
  omega

lemma in_generators {n m : ℕ} {G : Finset (Fin (n + 1) → ℤ)} {v : Fin (n + 1) → ℤ}
    (hG : ∀ g ∈ G, InDualCone n m g) (hv : v 0 = 1) (h : InAdditiveSubmonoid G v) : v ∈ G := by
  classical
  obtain ⟨c, hc⟩ := h
  have hn : ∀ g ∈ G, 0 ≤ (c g : ℤ) * g 0 := fun g hg => mul_nonneg (by positivity) (hG g hg).1
  have hs : 0 < ∑ g ∈ G, (c g : ℤ) * g 0 := by rw [hc, hv]; decide
  obtain ⟨a, ha, hp⟩ := (sum_pos_iff_of_nonneg hn).mp hs
  have he := sum_erase_add G (fun g => (c g : ℤ) * g 0) ha
  rw [hc, hv] at he
  have hz : 0 ≤ ∑ g ∈ G.erase a, (c g : ℤ) * g 0 :=
    sum_nonneg fun g hg => hn g (mem_of_mem_erase hg)
  have hprod : (c a : ℤ) * a 0 = 1 := by omega
  have hcoef : c a = 1 := by
    have := (Int.mul_eq_one_iff_eq_one_or_neg_one.mp hprod)
    omega
  have hrest : ∀ g ∈ G.erase a, (c g : ℤ) * g 0 = 0 :=
    (sum_eq_zero_iff_of_nonneg fun g hg => hn g (mem_of_mem_erase hg)).mp (by omega)
  suffices a = v by rwa [← this]
  funext j
  rw [← hc j, ← sum_erase_add G _ ha, hcoef]
  have : ∑ g ∈ G.erase a, (c g : ℤ) * g j = 0 := by
    apply sum_eq_zero
    intro g hg
    rcases mul_eq_zero.mp (hrest g hg) with hcg | hg0
    · simp [hcg]
    · simp [pointed (hG g (mem_of_mem_erase hg)) hg0]
  simp [this]

def nextVal {n : ℕ} (f : Fin (n + 1) → ℚ) (j : Fin (n + 1)) : ℚ :=
  if h : j.val + 1 < n + 1 then f ⟨j.val + 1, h⟩ else 0

def suffix {n : ℕ} (f : Fin (n + 1) → ℚ) (j : Fin (n + 1)) : ℚ :=
  ∑ i ∈ Ici j, f i

lemma suffix_step {n : ℕ} (f : Fin (n + 1) → ℚ) (j : Fin (n + 1)) :
    suffix f j = f j + nextVal (suffix f) j := by
  unfold suffix nextVal
  rw [← Ioi_insert, sum_insert (by simp)]
  split_ifs with h
  · have hh : Ioi j = Ici (⟨j.val + 1, h⟩ : Fin (n + 1)) := by
      ext i
      simp only [mem_Ioi, mem_Ici, Fin.lt_def, Fin.le_def]
      omega
    rw [hh]
  · rw [show Ioi j = ∅ by
        ext i
        simp only [mem_Ioi, notMem_empty, iff_false, Fin.lt_def]
        have := i.isLt
        omega, sum_empty]

lemma telescope {n : ℕ} (f : Fin (n + 1) → ℚ) (j : Fin (n + 1)) :
    suffix (fun i => f i - nextVal f i) j = f j := by
  induction j using Fin.reverseInduction with
  | last => rw [suffix_step]; simp [nextVal, Fin.val_last]
  | cast i ih =>
    rw [suffix_step]
    have h : i.castSucc.val + 1 < n + 1 := i.succ.isLt
    simp only [nextVal, dif_pos h]
    change f i.castSucc - f i.succ + suffix (fun j => f j - nextVal f j) i.succ = _
    rw [ih, sub_add_cancel]

lemma row {n m : ℕ} (c : Fin (n + 1) → ℚ) (j : Fin (n + 1)) :
    (∑ k, c k * (rayGen n m k j : ℚ)) = suffix c j * (if j = 0 then 1 else (m : ℚ)) := by
  by_cases hj : j = 0
  · subst j
    have h : Ici (0 : Fin (n + 1)) = univ := by ext k; simp
    simp [rayGen, suffix, h]
  · simp only [rayGen, hj, if_false, Int.cast_ite, Int.cast_natCast, Int.cast_zero, suffix,
      sum_mul, mul_ite, mul_zero, ← sum_filter]
    rw [show univ.filter (fun k : Fin (n + 1) => j ≤ k) = Ici j by ext k; simp]

lemma bary {n m : ℕ} (hm : 1 ≤ m) (x : Fin (n + 1) → ℚ) (hx : InPolytope n m x) :
    (∀ j, 0 ≤ baryWeight n m x j) ∧ (∑ j, baryWeight n m x j) = x 0 ∧
    ∀ j, (∑ k, baryWeight n m x k * (rayGen n m k j : ℚ)) = x j := by
  have hp : (0 : ℚ) < m := by exact_mod_cast (show 0 < m by omega)
  let f (j : Fin (n + 1)) := if j = 0 then x 0 else x j / (m : ℚ)
  have he (j : Fin (n + 1)) : baryWeight n m x j = f j - nextVal f j := by
    have hj : j.val = 0 ↔ j = 0 := ⟨fun h => Fin.ext (by simpa using h), fun h => h ▸ rfl⟩
    simp only [baryWeight, hj, nextVal, f]
    have hnext (h : j.val + 1 < n + 1) : (⟨j.val + 1, h⟩ : Fin (n + 1)) ≠ 0 := by
      intro e
      have he := congrArg Fin.val e
      change j.val + 1 = 0 at he
      omega
    simp only [hnext, if_false]
    split_ifs <;> simp only [div_zero, zero_div, sub_zero, sub_div]
  have hn : ∀ j, 0 ≤ f j := by
    intro j
    refine Fin.cases (by simpa [f] using hx.1) (fun i => ?_) j
    simpa [f] using div_nonneg (hx.2.2.1 i) hp.le
  have hd : Antitone f := by
    intro i j
    refine Fin.cases ?_ (fun a => ?_) i
    · refine Fin.cases ?_ (fun b => ?_) j
      · intro _; exact le_rfl
      · intro _; simpa [f] using (div_le_iff₀ hp).mpr (by simpa [mul_comm] using hx.2.2.2.1 b)
    · refine Fin.cases ?_ (fun b => ?_) j
      · simp
      · intro h
        simpa [f] using div_le_div_of_nonneg_right (hx.2.2.2.2 a b (Fin.succ_le_succ_iff.mp h)) hp.le
  have hr (j : Fin (n + 1)) : suffix (baryWeight n m x) j = f j := by
    rw [show baryWeight n m x = (fun i => f i - nextVal f i) from funext he]
    exact telescope f j
  have hrow (j : Fin (n + 1)) : (∑ k, baryWeight n m x k * (rayGen n m k j : ℚ)) = x j := by
    rw [row, hr]
    by_cases h : j = 0 <;> simp [f, h, hp.ne']
  refine ⟨fun j => ?_, by simpa [rayGen] using hrow 0, hrow⟩
  rw [he, nextVal]
  split_ifs with h
  · exact sub_nonneg.mpr (hd (by change j.val ≤ j.val + 1; omega))
  · simpa using hn j

lemma count (n m : ℕ) : (hilbertSlice n m).card = (m + n).choose n := by
  rw [hilbertSlice, card_image_of_injective]
  · induction n generalizing m with
    | zero => simp [decTuples]
    | succ n ih =>
      rw [decTuples, card_biUnion]
      · simp_rw [card_image_of_injective _ (Fin.cons_right_injective _), ih]
        exact Nat.sum_range_add_choose m n
      · intro a _ b _ hab
        refine disjoint_left.mpr fun t ht hu => hab ?_
        obtain ⟨u, _, rfl⟩ := mem_image.mp ht
        obtain ⟨w, _, hw⟩ := mem_image.mp hu
        simpa using (congrFun hw 0).symm
  · intro t u h
    funext i
    simpa using congrFun h i.succ

lemma two_bound (n : ℕ) : 2 ^ n ≤ (n + n).choose n := by
  induction n with
  | zero => simp
  | succ n ih =>
    have h₁ : (n + n).choose n ≤ (n + n + 1).choose n :=
      Nat.choose_mono n (show n + n ≤ n + n + 1 by omega)
    have h₂ : (n + n).choose n ≤ (n + n + 1).choose (n + 1) := by
      rw [Nat.choose_succ_succ]
      omega
    rw [pow_succ, show n + 1 + (n + 1) = (n + n + 1) + 1 by omega, Nat.choose_succ_succ]
    change 2 ^ n * 2 ≤ (n + n + 1).choose n + (n + n + 1).choose (n + 1)
    omega

lemma growth (C k : ℕ) : ∃ n : ℕ, 1 ≤ n ∧ C * (n + 1) ^ k < 2 ^ n := by
  have ht := (tendsto_pow_const_div_const_pow_of_one_lt k (r := 2) (by norm_num)).const_mul
    (C * 2 ^ k : ℝ)
  have he := ht.eventually_lt_const (show (C * 2 ^ k : ℝ) * 0 < 1 by simp)
  obtain ⟨N, hN⟩ := Filter.eventually_atTop.mp he
  let n := N + 1
  refine ⟨n, by dsimp [n]; omega, ?_⟩
  have h := hN n (by dsimp [n]; omega)
  have hreal : (C : ℝ) * (2 * n : ℝ) ^ k < 2 ^ n := by
    have hh : (C * 2 ^ k : ℝ) * ((n : ℝ) ^ k / 2 ^ n) < 1 := h
    rw [← mul_div_assoc, div_lt_iff₀ (by positivity), one_mul, mul_assoc, ← mul_pow] at hh
    exact hh
  have hnat : C * (2 * n) ^ k < 2 ^ n := by exact_mod_cast hreal
  exact lt_of_le_of_lt (Nat.mul_le_mul_left _ (Nat.pow_le_pow_left (by dsimp [n]; omega) _)) hnat

end OMA.P_mo_342756

open OMA.P_mo_342756

theorem OMA.solution : type_of% @OMA.S_mo_342756.main := by
  refine ⟨?_, ?_, count, ⟨?_, ?_⟩⟩
  · intro n m hm
    refine ⟨?_, ?_, ?_, ?_⟩
    · intro k
      simp only [InDualCone, rayGen, if_pos rfl, mul_one, Fin.succ_ne_zero, if_false]
      refine ⟨by norm_num, fun i => ?_, fun i => ?_, fun i j h => ?_⟩
      · split_ifs <;> positivity
      · split_ifs <;> simp
      · split_ifs with hj hi hi
        · rfl
        · exact (hi (le_trans (Fin.succ_le_succ_iff.mpr h) hj)).elim
        · positivity
        · rfl
    · intro c hc k
      have hs j : suffix c j = 0 := by
        have h := hc j
        rw [row] at h
        have hm' : (m : ℚ) ≠ 0 := by exact_mod_cast (show m ≠ 0 by omega)
        exact (mul_eq_zero.mp h).resolve_right (by split_ifs <;> simp [hm'])
      have h := suffix_step c k
      rw [hs, nextVal] at h
      split_ifs at h <;> simpa [hs] using h.symm
    · intro x hx
      obtain ⟨hn, hs, he⟩ := bary hm x hx
      exact ⟨sub_nonneg.mpr hx.2.1, hn, by rw [hs]; ring, he⟩
    · intro v
      rw [slice]
      have hcast : InPolytope n m (fun j => (v j : ℚ)) ↔ InDualCone n m v ∧ v 0 ≤ 1 := by
        simp only [InPolytope, InDualCone]
        constructor
        · rintro ⟨a, b, c, d, e⟩
          exact ⟨⟨by exact_mod_cast a, fun i => by exact_mod_cast c i,
            fun i => by exact_mod_cast d i, fun i j h => by exact_mod_cast e i j h⟩, by exact_mod_cast b⟩
        · rintro ⟨⟨a, c, d, e⟩, b⟩
          exact ⟨by exact_mod_cast a, by exact_mod_cast b,
            fun i => by exact_mod_cast c i, fun i => by exact_mod_cast d i,
            fun i j h => by exact_mod_cast e i j h⟩
      rw [hcast]
      constructor
      · rintro ⟨⟨h, hle⟩, hn⟩
        exact ⟨h, by have := h.1; by_contra hh; exact hn (pointed h (by omega))⟩
      · rintro ⟨h, h1⟩
        refine ⟨⟨h, by omega⟩, fun e => ?_⟩
        simp [e] at h1
  · intro n m _
    refine ⟨fun _ => pointed, fun _ => slice, ?_, ?_⟩
    · intro v hv
      obtain ⟨hc, h1⟩ := slice.mp hv
      refine ⟨hc, fun e => by simp [e] at h1, fun u w hu hw hnu hnw he => ?_⟩
      have h := congrFun he 0
      change u 0 + w 0 = v 0 at h
      have := hu.1
      have := hw.1
      by_cases hu0 : u 0 = 0
      · exact hnu (pointed hu hu0)
      · exact hnw (pointed hw (by omega))
    · intro G hG hgen
      have hsub : hilbertSlice n m ⊆ G := fun v hv =>
        in_generators hG (slice.mp hv).2 (hgen v (slice.mp hv).1)
      exact ⟨hsub, card_le_card hsub⟩
  · intro n
    rw [count]
    exact ⟨two_bound n, by simpa [two_mul] using Nat.four_pow_le_two_mul_add_one_mul_central_binom n⟩
  · intro C k
    obtain ⟨n, hn, h⟩ := growth C k
    exact ⟨n, hn, h.trans_le (by rw [count]; exact two_bound n)⟩
