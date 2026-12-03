import OMAStatements.S_oeis_a192821
import Mathlib

namespace OMA.R_oeis_a192821_R1

open OMA.S_oeis_a192821 Filter Finset

private theorem threshold_bound
    (hr : ∃ X : ℕ, ∀ x ≥ X, (0.499 : ℝ) * Nat.primeCounting x ≤ Nat.primeCounting (x/2) ∧
      (Nat.primeCounting (x/2) : ℝ) ≤ (0.501 : ℝ) * Nat.primeCounting x) :
    type_of% @OMA.S_oeis_a192821.main := by
  classical
  let prefixCount (S : ℕ → Prop) (x : ℕ) : ℕ :=
    ((range (x+1)).filter S).card

  have prefix_mono (S : ℕ → Prop) : Monotone (prefixCount S) := by
    classical
    intro a b hab
    apply card_le_card
    intro p hp
    rcases mem_filter.mp hp with ⟨hz,hS⟩
    exact mem_filter.mpr ⟨mem_range.mpr (by have := mem_range.mp hz; omega),hS⟩

  have prefix_step (S : ℕ → Prop) (x : ℕ) :
      prefixCount S (x+1) ≤ prefixCount S x + 1 := by
    classical
    unfold prefixCount
    rw [Finset.range_add_one, filter_insert]
    split
    · exact card_insert_le _ _
    · omega

  have prefix_prime (x : ℕ) : prefixCount Nat.Prime x = Nat.primeCounting x := by
    classical
    unfold prefixCount Nat.primeCounting Nat.primeCounting'
    rw [Nat.count_eq_card_filter_range]
    congr 1
    ext p
    simp

  have cnt_split (S : ℕ → Prop) (x : ℕ) :
      prefixCount S (x/2) + cnt S x = prefixCount S x := by
    classical
    let R := (range (x+1)).filter S
    let L := (range (x/2+1)).filter S
    have hsub : L ⊆ R := by
      intro p hp
      simp only [L,R,mem_filter,mem_range] at hp ⊢
      exact ⟨by have := hp.1; omega,hp.2⟩
    have he : (Ioc (x/2) x).filter S = R \ L := by
      ext p
      by_cases h : S p <;> simp [R,L,mem_filter,mem_Ioc,Finset.mem_sdiff,mem_range,h] <;> omega
    unfold cnt
    rw [he,card_sdiff_of_subset hsub]
    have hcard := card_le_card hsub
    change L.card + (R.card - L.card) = R.card
    omega

  have cnt_step (S : ℕ → Prop) (x : ℕ) : cnt S (x+1) ≤ cnt S x + 1 := by
    have h₁ := cnt_split S x
    have h₂ := cnt_split S (x+1)
    have h₃ := prefix_step S x
    have h₄ := prefix_mono S (show x/2 ≤ (x+1)/2 by omega)
    omega

  have cnt_le (S : ℕ → Prop) (x : ℕ) : cnt S x ≤ x := by
    classical
    calc
      _ ≤ (Ioc (x/2) x).card := card_filter_le _ _
      _ ≤ _ := by simp

  have thr_spec (S : ℕ → Prop) (he : ∀ n, (Thresholds S n).Nonempty) (n : ℕ) :
      IsLeast (Thresholds S n) (thr S n) :=
    ⟨Nat.sInf_mem (he n), fun _ hm => Nat.sInf_le hm⟩

  have thr_count (S : ℕ → Prop) (he : ∀ n, (Thresholds S n).Nonempty)
      {n : ℕ} (hn : 0 < n) :
      cnt S (thr S n) = n ∧ cnt S (thr S n - 1) < n := by
    let m := thr S n
    have hvalid := (thr_spec S he n).1
    have hlow : n ≤ cnt S m := hvalid m le_rfl
    have hm : 0 < m := hn.trans_le (hlow.trans (cnt_le S m))
    have hfail : m-1 ∉ Thresholds S n :=
      fun hh => by have hbad := (thr_spec S he n).2 hh; change m ≤ m-1 at hbad; omega
    have hprev : cnt S (m-1) < n := by
      by_contra! h
      apply hfail
      intro x hx
      rcases eq_or_lt_of_le hx with rfl | hlt
      · exact h
      · exact hvalid x (by omega)
    have hsucc := cnt_step S (m-1)
    rw [show m-1+1=m by omega] at hsucc
    change cnt S m = n ∧ _
    exact ⟨by omega,hprev⟩

  have derived_count (S : ℕ → Prop) (he : ∀ n, (Thresholds S n).Nonempty) (x : ℕ) :
      ∃ k, (∃ y ≥ x, k = cnt S y) ∧ (∀ y ≥ x, k ≤ cnt S y) ∧
        prefixCount (IsValue (thr S)) x = k := by
    classical
    let T : Set ℕ := {v | ∃ y ≥ x, v = cnt S y}
    have hT : T.Nonempty := ⟨cnt S x,x,le_rfl,rfl⟩
    let k := sInf T
    have hm : k ∈ T := Nat.sInf_mem hT
    have hk (y : ℕ) (hy : x ≤ y) : k ≤ cnt S y := Nat.sInf_le (show cnt S y ∈ T from ⟨y,hy,rfl⟩)
    have hbound (n : ℕ) : thr S n ≤ x ↔ n ≤ k := by
      constructor
      · intro h
        obtain ⟨y,hy,heq⟩ := hm
        rw [heq]
        exact (thr_spec S he n).1 y (h.trans hy)
      · intro h
        exact (thr_spec S he n).2 (fun y hy => h.trans (hk y hy))
    refine ⟨k,hm,hk,?_⟩
    unfold prefixCount
    have ht : (Icc 1 k).card = k := by simp [Nat.card_Icc]
    rw [← ht]
    apply Eq.symm
    apply card_bij (fun n _ => thr S n)
    · intro n hn
      obtain ⟨hpos,hmax⟩ := mem_Icc.mp hn
      exact mem_filter.mpr ⟨mem_range.mpr (Nat.lt_succ_of_le ((hbound n).2 hmax)),n,hpos,rfl⟩
    · intro n hn m hm h
      have h₁ := (thr_count S he (show 0 < n from (mem_Icc.mp hn).1)).1
      have h₂ := (thr_count S he (show 0 < m from (mem_Icc.mp hm).1)).1
      rw [h] at h₁
      omega
    · intro p hp
      rcases mem_filter.mp hp with ⟨hpx,n,hpos,rfl⟩
      exact ⟨n,mem_Icc.mpr ⟨hpos,(hbound n).1 (Nat.le_of_lt_succ (mem_range.mp hpx))⟩,rfl⟩

  have cnt_bounds (S : ℕ → Prop) (l u a b : ℝ) (hl : 0 ≤ l) (hu : 0 ≤ u)
      (ha : a ≤ l - u*(0.501 : ℝ)) (hb : u-l*(0.499 : ℝ) ≤ b)
      (hr : ∃ X : ℕ, ∀ x ≥ X, (0.499 : ℝ) * Nat.primeCounting x ≤ Nat.primeCounting (x/2) ∧
        (Nat.primeCounting (x/2) : ℝ) ≤ (0.501 : ℝ) * Nat.primeCounting x)
      (hS : ∃ X : ℕ, ∀ x ≥ X, l * Nat.primeCounting x ≤ prefixCount S x ∧
        (prefixCount S x : ℝ) ≤ u * Nat.primeCounting x) :
      ∃ X : ℕ, ∀ x ≥ X, a * Nat.primeCounting x ≤ cnt S x ∧
        (cnt S x : ℝ) ≤ b * Nat.primeCounting x := by
    obtain ⟨X₁,h₁⟩ := hr
    obtain ⟨X₂,h₂⟩ := hS
    refine ⟨max X₁ (2*X₂), fun x hx => ?_⟩
    have hx₁ : X₁ ≤ x := (le_max_left _ _).trans hx
    have hx₂ : X₂ ≤ x := by have := (le_max_right X₁ (2*X₂)).trans hx; omega
    have hx₂' : X₂ ≤ x/2 := by have := (le_max_right X₁ (2*X₂)).trans hx; omega
    obtain ⟨hl₁,hu₁⟩ := h₂ x hx₂
    obtain ⟨hl₂,hu₂⟩ := h₂ (x/2) hx₂'
    obtain ⟨hrl,hru⟩ := h₁ x hx₁
    have hc : (prefixCount S (x/2) : ℝ) + cnt S x = prefixCount S x := by
      exact_mod_cast cnt_split S x
    have hp : 0 ≤ (Nat.primeCounting x : ℝ) := by positivity
    constructor
    · nlinarith only [hc, hl₁, hu₂, mul_le_mul_of_nonneg_left hru hu,
        mul_le_mul_of_nonneg_right ha hp]
    · nlinarith only [hc, hu₁, hl₂, mul_le_mul_of_nonneg_left hrl hl,
        mul_le_mul_of_nonneg_right hb hp]

  have lift_bounds (S : ℕ → Prop) (l u : ℝ) (hl : 0 < l)
      (hc : ∃ X : ℕ, ∀ x ≥ X, l * Nat.primeCounting x ≤ cnt S x ∧
        (cnt S x : ℝ) ≤ u * Nat.primeCounting x) :
      (∀ n, (Thresholds S n).Nonempty) ∧
      ∃ X : ℕ, ∀ x ≥ X, l * Nat.primeCounting x ≤ prefixCount (IsValue (thr S)) x ∧
        (prefixCount (IsValue (thr S)) x : ℝ) ≤ u * Nat.primeCounting x := by
    obtain ⟨X,hX⟩ := hc
    have hn (n : ℕ) : (Thresholds S n).Nonempty := by
      obtain ⟨k,hk⟩ := exists_nat_gt ((n:ℝ)/l)
      obtain ⟨B,hB⟩ := eventually_atTop.mp (Nat.tendsto_primeCounting.eventually_ge_atTop k)
      refine ⟨max X B,fun y hy => ?_⟩
      have hy₁ := (le_max_left X B).trans hy
      have hy₂ := (le_max_right X B).trans hy
      have hK : (k:ℝ) ≤ Nat.primeCounting y := by exact_mod_cast hB y hy₂
      have hN : (n:ℝ) ≤ cnt S y := by
        calc
          _ ≤ l*k := by
            have hh := (div_lt_iff₀ hl).1 hk
            linarith
          _ ≤ l * Nat.primeCounting y := mul_le_mul_of_nonneg_left hK hl.le
          _ ≤ _ := (hX y hy₁).1
      exact_mod_cast hN
    refine ⟨hn,X,fun x hx => ?_⟩
    obtain ⟨k,⟨y,hy,hy'⟩,hk,he⟩ := derived_count S hn x
    rw [he]
    have hm : (Nat.primeCounting x : ℝ) ≤ Nat.primeCounting y := by
      exact_mod_cast Nat.monotone_primeCounting hy
    have hK : (k:ℝ) ≤ cnt S x := by exact_mod_cast hk x le_rfl
    exact ⟨(mul_le_mul_of_nonneg_left hm hl.le).trans (by rw [hy']; exact (hX y (hx.trans hy)).1),
      hK.trans (hX x hx).2⟩

  have hP : ∃ X : ℕ, ∀ x ≥ X, (1:ℝ) * Nat.primeCounting x ≤ prefixCount Nat.Prime x ∧
      (prefixCount Nat.Prime x : ℝ) ≤ 1 * Nat.primeCounting x := by
    exact ⟨0,fun x _ => by simp [prefix_prime]⟩
  have hC1 := cnt_bounds Nat.Prime 1 1 0.499 0.501
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) hr hP
  obtain ⟨_, hC1'⟩ := lift_bounds Nat.Prime 0.499 0.501 (by norm_num) hC1
  have hC2 := cnt_bounds (IsValue R1) 0.499 0.501 0.247 0.252
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) hr hC1'
  obtain ⟨_, hC2'⟩ := lift_bounds (IsValue R1) 0.247 0.252 (by norm_num) hC2
  have hC3 := cnt_bounds (IsValue R2) 0.247 0.252 0.12 0.13
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) hr hC2'
  obtain ⟨he,_⟩ := lift_bounds (IsValue R2) 0.12 0.13 (by norm_num) hC3
  obtain ⟨A,hA⟩ := hC3
  refine ⟨A+1,fun n hn => ?_⟩
  let S := IsValue R2
  let m := thr S n
  have hs := thr_spec S he n
  refine ⟨m,hs,?_⟩
  obtain ⟨hhere,hprev⟩ := thr_count S he (show 0 < n by omega)
  change cnt S m = n at hhere
  change cnt S (m-1) < n at hprev
  have hnm : n ≤ m := hhere ▸ cnt_le S m
  have hm₁ : A ≤ m-1 := by omega
  have hmpos : 0 < m := by omega
  have hbig := (hA (m-1) hm₁).1
  have hprevR : (cnt S (m-1):ℝ) < n := by exact_mod_cast hprev
  have hp := prefix_step Nat.Prime (m-1)
  rw [show m-1+1=m by omega, prefix_prime, prefix_prime] at hp
  have hpR : (Nat.primeCounting m : ℝ) ≤ Nat.primeCounting (m-1)+1 := by exact_mod_cast hp
  have hnR : (1:ℝ) ≤ n := by exact_mod_cast (by omega : 1 ≤ n)
  have hgoal : (Nat.primeCounting m : ℝ) < 10*(n:ℝ) := by
    change 0.12 * (Nat.primeCounting (m-1) : ℝ) ≤ (cnt S (m-1) : ℝ) at hbig
    linarith
  exact_mod_cast hgoal


/-- A lower prime-counting bound at half arguments. -/
def H1 : Prop :=
  ∃ X : ℕ, ∀ x ≥ X, (0.499 : ℝ) * Nat.primeCounting x ≤ Nat.primeCounting (x/2)

/-- An upper prime-counting bound at half arguments. -/
def H2 : Prop :=
  ∃ X : ℕ, ∀ x ≥ X, (Nat.primeCounting (x/2) : ℝ) ≤ (0.501 : ℝ) * Nat.primeCounting x

theorem main : H1 → H2 → type_of% @OMA.S_oeis_a192821.main := by
  rintro ⟨X₁,h₁⟩ ⟨X₂,h₂⟩
  exact threshold_bound ⟨max X₁ X₂, fun x hx =>
    ⟨h₁ x ((le_max_left X₁ X₂).trans hx), h₂ x ((le_max_right X₁ X₂).trans hx)⟩⟩

end OMA.R_oeis_a192821_R1
