import OMAReductions.R_Erdos417_erdos_417_parts_i_R2

/-! Approximate the missed totients divisible by four by searching for preimages
in a fixed multiplicative window. Completeness of the reals supplies the limit. -/

-- Credit: @mrcoven94
namespace OMA.R_Erdos417_erdos_417_parts_i_R2_H2_R1

open Nat Set Filter
open scoped Topology

/-- For a fixed search window, count the new multiples of four up to x
that first appear as totients of inputs between x and k*x. -/
def H1 : Prop :=
  let D (x : ℝ) := totient '' {m : ℕ | 1 ≤ m ∧ (m : ℝ) ≤ x}
  ∀ k : ℕ, 1 ≤ k → ∃ c : ℝ, Tendsto (fun x : ℝ ↦
    (((D (k*x) \ D x) ∩ {v : ℕ | (v : ℝ) ≤ x ∧ 4 ∣ v}).ncard : ℝ) /
      (D x).ncard) atTop (𝓝 c)

/-- A sufficiently large fixed window misses an arbitrarily small proportion
of the multiples of four, measured against the number of totients seen by x. -/
def H2 : Prop :=
  let D (x : ℝ) := totient '' {m : ℕ | 1 ≤ m ∧ (m : ℝ) ≤ x}
  ∀ ε : ℝ, 0 < ε → ∃ k : ℕ, 1 ≤ k ∧ ∀ᶠ x : ℝ in atTop,
    (({v : ℕ | v ∈ range totient ∧ (v : ℝ) ≤ x ∧ 4 ∣ v} \ D (k*x)).ncard : ℝ) /
      (D x).ncard < ε

theorem main : H1 → H2 → OMA.R_Erdos417_erdos_417_parts_i_R2.H2 := by
  intro windows tails
  let D (x : ℝ) := totient '' {m : ℕ | 1 ≤ m ∧ (m : ℝ) ≤ x}
  let V (x : ℝ) := {v : ℕ | v ∈ range totient ∧ (v : ℝ) ≤ x}
  let A (x : ℝ) := (V x \ D x) ∩ {v : ℕ | 4 ∣ v}
  let W (k : ℕ) (x : ℝ) := (D (k*x) \ D x) ∩ {v : ℕ | (v : ℝ) ≤ x ∧ 4 ∣ v}
  let T (k : ℕ) (x : ℝ) := {v : ℕ | v ∈ range totient ∧ (v : ℝ) ≤ x ∧ 4 ∣ v} \ D (k*x)
  let ratio (S : Set ℕ) (x : ℝ) := (S.ncard : ℝ) / (D x).ncard
  change ∃ c, Tendsto (fun x ↦ ratio (A x) x) atTop (𝓝 c)
  apply cauchy_map_iff_exists_tendsto.mp
  apply Metric.cauchySeq_iff.mpr
  intro ε hε
  obtain ⟨k,hk,ht⟩ := tails (ε/4) (by positivity)
  obtain ⟨c,hc⟩ := windows k hk
  change Tendsto (fun x ↦ ratio (W k x) x) atTop (𝓝 c) at hc
  change ∀ᶠ x in atTop, ratio (T k x) x < ε/4 at ht
  have splitCount (x : ℝ) (hx : 0 ≤ x) :
      ratio (A x) x = ratio (W k x) x + ratio (T k x) x := by
    have hxk : x ≤ (k : ℝ)*x := le_mul_of_one_le_left hx (by exact_mod_cast hk)
    have hmono : D x ⊆ D (k*x) := by
      rintro v ⟨m,⟨hm,hmx⟩,rfl⟩
      exact ⟨m,⟨hm,hmx.trans hxk⟩,rfl⟩
    have hsub : W k x ⊆ A x := by
      rintro v ⟨⟨⟨m,_,rfl⟩,hout⟩,hle,hfour⟩
      exact ⟨⟨⟨⟨m,rfl⟩,hle⟩,hout⟩,hfour⟩
    have heq : A x \ W k x = T k x := by
      ext v
      change (((v ∈ range totient ∧ (v : ℝ) ≤ x) ∧ v ∉ D x) ∧ 4 ∣ v) ∧
          ¬ ((v ∈ D (k*x) ∧ v ∉ D x) ∧ (v : ℝ) ≤ x ∧ 4 ∣ v) ↔
          (v ∈ range totient ∧ (v : ℝ) ≤ x ∧ 4 ∣ v) ∧ v ∉ D (k*x)
      have := @hmono v
      tauto
    have hfin : (A x).Finite :=
      (finite_Iic ⌊x⌋₊).subset fun _ h ↦ Nat.le_floor h.1.1.2
    have hcard := ncard_sdiff_add_ncard_of_subset hsub hfin
    rw [heq] at hcard
    dsimp only [ratio]
    rw [← add_div]
    congr 1
    exact_mod_cast (show (A x).ncard = (W k x).ncard + (T k x).ncard by omega)
  obtain ⟨N,hN⟩ := eventually_atTop.mp ht
  obtain ⟨M,hM⟩ := Metric.tendsto_atTop.mp hc (ε/4) (by positivity)
  refine ⟨max 0 (max N M), ?_⟩
  intro x hx y hy
  have bounds (z : ℝ) (hz : max 0 (max N M) ≤ z) :
      c - ε/2 < ratio (A z) z ∧ ratio (A z) z < c + ε/2 := by
    have hw := hM z ((le_max_right N M).trans ((le_max_right 0 _).trans hz))
    rw [Real.dist_eq, abs_sub_lt_iff] at hw
    have ht' := hN z ((le_max_left N M).trans ((le_max_right 0 _).trans hz))
    have hpos : 0 ≤ ratio (T k z) z := by dsimp [ratio]; positivity
    rw [splitCount z ((le_max_left 0 _).trans hz)]
    constructor <;> linarith [hw.1,hw.2]
  have h₁ := bounds x hx
  have h₂ := bounds y hy
  rw [Real.dist_eq, abs_sub_lt_iff]
  constructor <;> linarith [h₁.1,h₁.2,h₂.1,h₂.2]

end OMA.R_Erdos417_erdos_417_parts_i_R2_H2_R1
