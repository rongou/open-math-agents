import OMAStatements.S_oeis_a258021

/-!
# A258021: reduce all eventual constants to fixed points

Modulo π, the nonnegative integers are dense. Taking an open interval inside
the preimage of a floor-tangent value therefore proves that every integer is
attained from a natural-number input in one step. In particular every fixed
point is attainable from the domain of the conjecture. This gives an exact
equivalence between the registered conjecture and the exclusion of extra fixed
points, split into the positive and negative cases.
-/

namespace OMA.R_oeis_a258021_R1

open OMA.S_oeis_a258021
open Set

def H1 : Prop := ∀ c : ℤ, 2 ≤ c → f c ≠ c

def H2 : Prop := ∀ c : ℤ, c < 0 → f c ≠ c

theorem floor_tan_surjective : Function.Surjective (fun n : ℕ => f n) := by
  intro c
  let : Fact (0 < Real.pi) := ⟨Real.pi_pos⟩
  let a : AddCircle Real.pi := ((1 : ℝ) : AddCircle Real.pi)
  have hirr : Irrational (1 / Real.pi) := by
    simp [one_div]
  have hdZ : DenseRange (fun z : ℤ => z • a) :=
    AddCircle.denseRange_zsmul_coe_iff.mpr hirr
  have hdN : DenseRange (fun n : ℕ => n • a) :=
    denseRange_zsmul_iff_nsmul.mp hdZ
  let u := Real.arctan (c : ℝ)
  let v := Real.arctan ((c : ℝ) + 1)
  have huv : u < v := Real.arctan_strictMono (by linarith)
  have hopen : IsOpen ((fun x : ℝ => (x : AddCircle Real.pi)) '' Ioo u v) :=
    QuotientAddGroup.isOpenMap_coe _ isOpen_Ioo
  obtain ⟨n, hmem⟩ := hdN.exists_mem_open hopen ((nonempty_Ioo.mpr huv).image _)
  obtain ⟨x, hx, hxn⟩ := hmem
  have heq : (x : AddCircle Real.pi) = ((n : ℝ) : AddCircle Real.pi) := by
    change (x : AddCircle Real.pi) =
      n • QuotientAddGroup.mk' (AddSubgroup.zmultiples Real.pi) (1 : ℝ) at hxn
    rw [← map_nsmul, nsmul_eq_mul, mul_one] at hxn
    exact hxn
  have hper : x - (n : ℝ) ∈ AddSubgroup.zmultiples Real.pi :=
    QuotientAddGroup.eq_iff_sub_mem.mp heq
  obtain ⟨k, hk⟩ := hper
  have hshift : x = (n : ℝ) + (k : ℝ) * Real.pi := by
    change k • Real.pi = x - (n : ℝ) at hk
    rw [zsmul_eq_mul] at hk
    linarith
  have htan : Real.tan x = Real.tan (n : ℝ) := by
    rw [hshift, Real.tan_add_int_mul_pi]
  have hxdom : x ∈ Ioo (-(Real.pi / 2)) (Real.pi / 2) :=
    ⟨(Real.neg_pi_div_two_lt_arctan _).trans hx.1, hx.2.trans (Real.arctan_lt_pi_div_two _)⟩
  have hlo := Real.strictMonoOn_tan (Real.arctan_mem_Ioo (c : ℝ)) hxdom hx.1
  have hhi := Real.strictMonoOn_tan hxdom (Real.arctan_mem_Ioo ((c : ℝ) + 1)) hx.2
  rw [Real.tan_arctan, htan] at hlo
  rw [Real.tan_arctan, htan] at hhi
  refine ⟨n, Int.floor_eq_iff.mpr ⟨hlo.le, hhi⟩⟩

theorem fixed_iff_eventually (c : ℤ) :
    f c = c ↔ ∃ n : ℕ, ∃ N : ℕ, ∀ m : ℕ, N ≤ m → f^[m] n = c := by
  constructor
  · intro hc
    obtain ⟨n, hn⟩ := floor_tan_surjective c
    change f (n : ℤ) = c at hn
    refine ⟨n, 1, fun m hm => ?_⟩
    cases m with
    | zero => omega
    | succ j =>
      rw [Function.iterate_succ_apply, hn]
      exact Function.iterate_fixed hc j
  · rintro ⟨n, N, hn⟩
    have h := hn (N + 1) (by omega)
    rw [Function.iterate_succ_apply', hn N le_rfl] at h
    exact h

theorem main : H1 → H2 → type_of% @OMA.S_oeis_a258021.main := by
  rintro hpos hneg n c ⟨N, hn⟩
  have hc := (fixed_iff_eventually c).mpr ⟨n, N, hn⟩
  by_cases hp : 2 ≤ c
  · exact (hpos c hp hc).elim
  by_cases hn : c < 0
  · exact (hneg c hn hc).elim
  omega

end OMA.R_oeis_a258021_R1
