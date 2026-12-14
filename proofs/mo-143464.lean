-- Credit: @dynamicwebpaige
import OMAStatements.S_mo_143464
import Mathlib.MeasureTheory.Measure.Lebesgue.EqHaar
import Mathlib.MeasureTheory.Measure.Haar.OfBasis
import Mathlib.Data.ZMod.Basic
import Mathlib.LinearAlgebra.Dimension.Finrank

namespace MO143464Proof

open OMA.S_mo_143464 MeasureTheory Set
open scoped BigOperators Pointwise

/-! ### Section 1: Coordinate bounds and least maximizing degree -/

private noncomputable def vMin {n : ℕ} [NeZero n] (v : Fin n → ℝ) : ℝ :=
  Finset.univ.inf' Finset.univ_nonempty v

private lemma vMin_pos {n : ℕ} [NeZero n] {v : Fin n → ℝ} (hv : ∀ i, 0 < v i) :
    0 < vMin v :=
  (Finset.lt_inf'_iff Finset.univ_nonempty).2 fun i _ => hv i

private lemma vMin_le {n : ℕ} [NeZero n] (v : Fin n → ℝ) (i : Fin n) :
    vMin v ≤ v i :=
  Finset.inf'_le v (Finset.mem_univ i)

private lemma coord_le_of_cost_le {n : ℕ} [NeZero n] {v : Fin n → ℝ} (hv : ∀ i, 0 < v i)
    {T : ℝ} {x : Fin n → ℝ} (hx0 : ∀ i, 0 ≤ x i) (hxT : ∑ i, v i * x i ≤ T) (i : Fin n) :
    x i ≤ T / vMin v := by
  have hvmin : 0 < vMin v := vMin_pos hv
  have h1 : vMin v * x i ≤ v i * x i := mul_le_mul_of_nonneg_right (vMin_le v i) (hx0 i)
  have h2 : v i * x i ≤ ∑ j, v j * x j :=
    Finset.single_le_sum (fun j _ => mul_nonneg (hv j).le (hx0 j)) (Finset.mem_univ i)
  exact (le_div_iff₀ hvmin).2 (by linarith)

private lemma feasible_coord_le {n : ℕ} [NeZero n] {w : Fin n → ℕ} {v : Fin n → ℝ}
    (hv : ∀ i, 0 < v i) {D : ℕ} {T : ℝ} {x : Fin n → ℕ}
    (hx : Feasible w v D T x) (i : Fin n) :
    x i ≤ ⌊T / vMin v⌋₊ :=
  Nat.le_floor (coord_le_of_cost_le hv (fun j => Nat.cast_nonneg (x j)) hx.2 i)

private lemma finite_feasible {n : ℕ} [NeZero n] (w : Fin n → ℕ) {v : Fin n → ℝ}
    (hv : ∀ i, 0 < v i) (D : ℕ) (T : ℝ) :
    Finite {x : Fin n → ℕ // Feasible w v D T x} := by
  refine Finite.of_injective
    (fun (x : {x : Fin n → ℕ // Feasible w v D T x}) (i : Fin n) =>
      (⟨x.1 i, Nat.lt_succ_of_le (feasible_coord_le hv x.2 i)⟩ : Fin (⌊T / vMin v⌋₊ + 1))) ?_
  intro x y hxy
  apply Subtype.ext
  funext i
  exact congrArg Fin.val (congrFun hxy i)

private lemma count_eq_zero_of_gt {n : ℕ} [NeZero n] {w : Fin n → ℕ} {v : Fin n → ℝ}
    (hv : ∀ i, 0 < v i) {T : ℝ} {E : ℕ}
    (hE : ∑ i, w i * ⌊T / vMin v⌋₊ < E) :
    count w v E T = 0 := by
  have : IsEmpty {x : Fin n → ℕ // Feasible w v E T x} := by
    refine ⟨fun x => ?_⟩
    have hle : E ≤ ∑ i, w i * ⌊T / vMin v⌋₊ := by
      rw [← x.2.1]
      exact Finset.sum_le_sum fun i _ => Nat.mul_le_mul_left _ (feasible_coord_le hv x.2 i)
    omega
  simp [count]

private lemma count_zero_pos {n : ℕ} [NeZero n] (w : Fin n → ℕ) {v : Fin n → ℝ}
    (hv : ∀ i, 0 < v i) {T : ℝ} (hT : 0 ≤ T) :
    0 < count w v 0 T := by
  have : Finite {x : Fin n → ℕ // Feasible w v 0 T x} := finite_feasible w hv 0 T
  have : Nonempty {x : Fin n → ℕ // Feasible w v 0 T x} :=
    ⟨⟨fun _ => 0, by simp [Feasible, hT]⟩⟩
  exact Nat.card_pos

private lemma part1 {d : ℕ} {w : Fin (d + 2) → ℕ} {v : Fin (d + 2) → ℝ}
    (hw : ∀ i, 0 < w i) (hv : ∀ i, 0 < v i) (T : ℝ) (hT : 0 ≤ T) :
    ∃ D : ℕ, (∀ E : ℕ, count w v E T ≤ count w v D T) ∧
      (∀ E : ℕ, count w v E T = count w v D T → D ≤ E) ∧
      ∃ x : Fin (d + 2) → ℕ, Feasible w v D T x ∧ x (Fin.last (d + 1)) = 0 := by
  classical
  let Emax : ℕ := ∑ i, w i * ⌊T / vMin v⌋₊
  have hex : ∃ D : ℕ, ∀ E : ℕ, count w v E T ≤ count w v D T := by
    obtain ⟨D, -, hD⟩ :=
      Finset.exists_max_image (Finset.range (Emax + 1)) (fun E => count w v E T)
        ⟨0, Finset.mem_range.2 (Nat.succ_pos _)⟩
    refine ⟨D, fun E => ?_⟩
    by_cases hle : E ≤ Emax
    · exact hD E (Finset.mem_range.2 (Nat.lt_succ_of_le hle))
    · rw [count_eq_zero_of_gt hv (Nat.lt_of_not_ge hle)]
      exact Nat.zero_le _
  let D : ℕ := Nat.find hex
  have hDmax : ∀ E : ℕ, count w v E T ≤ count w v D T := Nat.find_spec hex
  have hDmin : ∀ E : ℕ, count w v E T = count w v D T → D ≤ E := by
    intro E hE
    exact Nat.find_min' hex fun E' => hE ▸ hDmax E'
  refine ⟨D, hDmax, hDmin, ?_⟩
  by_contra hno
  push Not at hno
  have hposD : 0 < count w v D T := lt_of_lt_of_le (count_zero_pos w hv hT) (hDmax 0)
  have hneD : Nonempty {x : Fin (d + 2) → ℕ // Feasible w v D T x} := by
    by_contra hne
    rw [not_nonempty_iff] at hne
    have : count w v D T = 0 := by simp [count]
    omega
  obtain ⟨⟨x₀, hx₀⟩⟩ := hneD
  let q : ℕ := w (Fin.last (d + 1))
  have hq : 0 < q := hw (Fin.last (d + 1))
  have hq_le_D : q ≤ D := by
    have hlast_pos : 1 ≤ x₀ (Fin.last (d + 1)) := Nat.pos_of_ne_zero (hno x₀ hx₀)
    have h1 : q * 1 ≤ w (Fin.last (d + 1)) * x₀ (Fin.last (d + 1)) :=
      Nat.mul_le_mul_left q hlast_pos
    have h2 : w (Fin.last (d + 1)) * x₀ (Fin.last (d + 1)) ≤ ∑ i, w i * x₀ i :=
      Finset.single_le_sum (f := fun i => w i * x₀ i) (fun _ _ => Nat.zero_le _)
        (Finset.mem_univ (Fin.last (d + 1)))
    have h3 : ∑ i, w i * x₀ i = D := hx₀.1
    omega
  have : Finite {x : Fin (d + 2) → ℕ // Feasible w v (D - q) T x} :=
    finite_feasible w hv (D - q) T
  let f : {x : Fin (d + 2) → ℕ // Feasible w v D T x} →
      {x : Fin (d + 2) → ℕ // Feasible w v (D - q) T x} := fun x =>
    ⟨Function.update x.1 (Fin.last (d + 1)) (x.1 (Fin.last (d + 1)) - 1), by
      have hlast : 1 ≤ x.1 (Fin.last (d + 1)) := Nat.pos_of_ne_zero (hno x.1 x.2)
      refine ⟨?_, ?_⟩
      · have hsum :
            (∑ i, w i * Function.update x.1 (Fin.last (d + 1)) (x.1 (Fin.last (d + 1)) - 1) i) + q =
              ∑ i, w i * x.1 i := by
          conv_lhs => rw [Fin.sum_univ_castSucc]
          conv_rhs => rw [Fin.sum_univ_castSucc]
          have hcast :
              ∑ i : Fin (d + 1), w i.castSucc *
                  Function.update x.1 (Fin.last (d + 1)) (x.1 (Fin.last (d + 1)) - 1) i.castSucc =
                ∑ i : Fin (d + 1), w i.castSucc * x.1 i.castSucc :=
            Finset.sum_congr rfl fun i _ => by
              rw [Function.update_of_ne (Fin.castSucc_lt_last i).ne]
          rw [hcast, Function.update_self]
          have hmul : w (Fin.last (d + 1)) * (x.1 (Fin.last (d + 1)) - 1) + w (Fin.last (d + 1)) =
              w (Fin.last (d + 1)) * x.1 (Fin.last (d + 1)) := by
            rw [← Nat.mul_succ]
            congr 1
            omega
          dsimp only [q]
          rw [add_assoc, hmul]
        rw [x.2.1] at hsum
        omega
      · refine le_trans (Finset.sum_le_sum fun i _ => ?_) x.2.2
        have hle : Function.update x.1 (Fin.last (d + 1)) (x.1 (Fin.last (d + 1)) - 1) i ≤ x.1 i := by
          by_cases hi : i = Fin.last (d + 1)
          · subst hi; simp
          · simp [Function.update_of_ne hi]
        exact mul_le_mul_of_nonneg_left (Nat.cast_le.2 hle) (hv i).le⟩
  have hf : Function.Injective f := by
    intro x y hxy
    have hval := congrArg Subtype.val hxy
    apply Subtype.ext
    funext i
    by_cases hi : i = Fin.last (d + 1)
    · subst hi
      have h1 := congrFun hval (Fin.last (d + 1))
      simp only [f, Function.update_self] at h1
      have hx1 : 1 ≤ x.1 (Fin.last (d + 1)) := Nat.pos_of_ne_zero (hno x.1 x.2)
      have hy1 : 1 ≤ y.1 (Fin.last (d + 1)) := Nat.pos_of_ne_zero (hno y.1 y.2)
      omega
    · have h1 := congrFun hval i
      simp only [f, Function.update_of_ne hi] at h1
      exact h1
  have hcard : count w v D T ≤ count w v (D - q) T :=
    Nat.card_le_card_of_injective f hf
  have heq : count w v (D - q) T = count w v D T :=
    le_antisymm (hDmax (D - q)) hcard
  have hle : D ≤ D - q := hDmin (D - q) heq
  omega

/-! ### Section 2: Bezout identity and ZMod fiber cardinality -/

private lemma finset_gcd_bezout {ι : Type*} [DecidableEq ι] (s : Finset ι) (f : ι → ℕ) :
    ∃ c : ι → ℤ, ∑ i ∈ s, c i * (f i : ℤ) = ((s.gcd f : ℕ) : ℤ) := by
  induction s using Finset.induction_on with
  | empty =>
    exact ⟨fun _ => 0, by simp⟩
  | @insert a s ha ih =>
    rcases ih with ⟨c, hc⟩
    let g : ℕ := s.gcd f
    refine ⟨Function.update (fun i => Nat.gcdB (f a) g * c i) a (Nat.gcdA (f a) g), ?_⟩
    rw [Finset.sum_insert ha, Function.update_self, Finset.gcd_insert]
    have hrest :
        ∑ i ∈ s, Function.update (fun j => Nat.gcdB (f a) g * c j) a (Nat.gcdA (f a) g) i *
            (f i : ℤ) =
          Nat.gcdB (f a) g * ∑ i ∈ s, c i * (f i : ℤ) := by
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun i hi => ?_
      rw [Function.update_of_ne (ne_of_mem_of_not_mem hi ha)]
      ring
    rw [hrest, hc]
    have hbez := Nat.gcd_eq_gcd_ab (f a) g
    change Nat.gcdA (f a) g * (f a : ℤ) + Nat.gcdB (f a) g * (g : ℤ) = (Nat.gcd (f a) g : ℤ)
    linarith

private def weightedSumHom {d : ℕ} (w : Fin (d + 2) → ℕ) :
    (Fin (d + 1) → ZMod (w (Fin.last (d + 1)))) →+ ZMod (w (Fin.last (d + 1))) where
  toFun r := ∑ i : Fin (d + 1), (w i.castSucc : ZMod (w (Fin.last (d + 1)))) * r i
  map_zero' := by simp
  map_add' r₁ r₂ := by
    simp only [Pi.add_apply, mul_add, Finset.sum_add_distrib]

private lemma weightedSumHom_surjective {d : ℕ} {w : Fin (d + 2) → ℕ}
    (hgcd : Finset.univ.gcd w = 1) :
    Function.Surjective (weightedSumHom w) := by
  let q : ℕ := w (Fin.last (d + 1))
  obtain ⟨c, hc⟩ := finset_gcd_bezout Finset.univ w
  rw [hgcd, Fin.sum_univ_castSucc] at hc
  have hcast :
      ∑ i : Fin (d + 1), (w i.castSucc : ZMod q) * (c i.castSucc : ZMod q) = 1 := by
    have h1 := congrArg (Int.cast : ℤ → ZMod q) hc
    simp only [Int.cast_add, Int.cast_sum, Int.cast_mul, Int.cast_natCast,
      ZMod.natCast_self, mul_zero, add_zero] at h1
    simpa [mul_comm] using h1
  intro t
  refine ⟨fun i => t * (c i.castSucc : ZMod q), ?_⟩
  change ∑ i : Fin (d + 1), (w i.castSucc : ZMod q) * (t * (c i.castSucc : ZMod q)) = t
  have hmul :
      ∑ i : Fin (d + 1), (w i.castSucc : ZMod q) * (t * (c i.castSucc : ZMod q)) =
        t * ∑ i : Fin (d + 1), (w i.castSucc : ZMod q) * (c i.castSucc : ZMod q) := by
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun i _ => by ring
  rw [hmul, hcast, mul_one]

private lemma card_weightedSumHom_fiber {d : ℕ} {w : Fin (d + 2) → ℕ}
    (hw : ∀ i, 0 < w i) (hgcd : Finset.univ.gcd w = 1)
    (t : ZMod (w (Fin.last (d + 1)))) :
    Nat.card {r : Fin (d + 1) → ZMod (w (Fin.last (d + 1))) // weightedSumHom w r = t} =
      (w (Fin.last (d + 1))) ^ d := by
  classical
  let q : ℕ := w (Fin.last (d + 1))
  have hq : 0 < q := hw (Fin.last (d + 1))
  have : NeZero q := ⟨hq.ne'⟩
  have hsurj := weightedSumHom_surjective hgcd
  have hfiber_eq : ∀ s : ZMod q,
      Fintype.card {r : Fin (d + 1) → ZMod q // weightedSumHom w r = s} =
        Fintype.card {r : Fin (d + 1) → ZMod q // weightedSumHom w r = t} := by
    intro s
    obtain ⟨rs, hrs⟩ := hsurj s
    obtain ⟨rt, hrt⟩ := hsurj t
    refine Fintype.card_congr
      { toFun := fun r => ⟨r.1 + (rt - rs), by simp [map_add, map_sub, r.2, hrs, hrt]⟩
        invFun := fun r => ⟨r.1 + (rs - rt), by simp [map_add, map_sub, r.2, hrs, hrt]⟩
        left_inv := fun r => by ext i; change r.1 i + (rt i - rs i) + (rs i - rt i) = r.1 i; abel
        right_inv := fun r => by ext i; change r.1 i + (rs i - rt i) + (rt i - rs i) = r.1 i; abel }
  have htotal :
      Fintype.card (Fin (d + 1) → ZMod q) =
        ∑ s : ZMod q, Fintype.card {r : Fin (d + 1) → ZMod q // weightedSumHom w r = s} := by
    rw [← Fintype.card_sigma]
    refine Fintype.card_congr
      { toFun := fun r => ⟨weightedSumHom w r, ⟨r, rfl⟩⟩
        invFun := fun p => p.2.1
        left_inv := fun _ => rfl
        right_inv := fun ⟨s, ⟨r, hr⟩⟩ => by subst hr; rfl }
  have hsum :
      ∑ s : ZMod q, Fintype.card {r : Fin (d + 1) → ZMod q // weightedSumHom w r = s} =
        q * Fintype.card {r : Fin (d + 1) → ZMod q // weightedSumHom w r = t} := by
    simp [hfiber_eq, ZMod.card]
  have hcard_fun : Fintype.card (Fin (d + 1) → ZMod q) = q * q ^ d := by
    rw [Fintype.card_fun, ZMod.card, Fintype.card_fin, pow_succ']
  have hmul : q * q ^ d = q * Fintype.card {r : Fin (d + 1) → ZMod q // weightedSumHom w r = t} := by
    rw [← hcard_fun, htotal, hsum]
  rw [Nat.card_eq_fintype_card]
  exact (Nat.eq_of_mul_eq_mul_left hq hmul).symm

/-! ### Section 3: Scaled region, lattice bijection, and measure scaling -/

private noncomputable def costCoeff {d : ℕ} (w : Fin (d + 2) → ℕ) (v : Fin (d + 2) → ℝ)
    (i : Fin (d + 1)) : ℝ :=
  v i.castSucc - (v (Fin.last (d + 1)) / (w (Fin.last (d + 1)) : ℝ)) * (w i.castSucc : ℝ)

private noncomputable def costRhs {d : ℕ} (w : Fin (d + 2) → ℕ) (v : Fin (d + 2) → ℝ)
    (D : ℕ) (T : ℝ) : ℝ :=
  T - (v (Fin.last (d + 1)) / (w (Fin.last (d + 1)) : ℝ)) * (D : ℝ)

private def scaledRegion {d : ℕ} (w : Fin (d + 2) → ℕ) (v : Fin (d + 2) → ℝ)
    (D : ℕ) (T : ℝ) : Set (Fin (d + 1) → ℝ) :=
  {y | (∀ i, 0 ≤ y i) ∧ (∑ i, (w i.castSucc : ℝ) * y i) ≤ (D : ℝ) ∧
    (∑ i, v i.castSucc * y i) +
      v (Fin.last (d + 1)) * (((D : ℝ) - ∑ i, (w i.castSucc : ℝ) * y i) /
        (w (Fin.last (d + 1)) : ℝ)) ≤ T}

private lemma cost_ineq_iff {d : ℕ} (w : Fin (d + 2) → ℕ) (v : Fin (d + 2) → ℝ)
    (D : ℕ) (T : ℝ) (y : Fin (d + 1) → ℝ) :
    ((∑ i, v i.castSucc * y i) +
      v (Fin.last (d + 1)) * (((D : ℝ) - ∑ i, (w i.castSucc : ℝ) * y i) /
        (w (Fin.last (d + 1)) : ℝ)) ≤ T) ↔
      (∑ i, costCoeff w v i * y i ≤ costRhs w v D T) := by
  have hsum :
      ∑ i : Fin (d + 1), costCoeff w v i * y i =
        (∑ i, v i.castSucc * y i) -
          (v (Fin.last (d + 1)) / (w (Fin.last (d + 1)) : ℝ)) *
            ∑ i, (w i.castSucc : ℝ) * y i := by
    simp only [costCoeff, sub_mul, Finset.sum_sub_distrib, Finset.mul_sum, mul_assoc]
  rw [hsum, costRhs]
  have heq :
      v (Fin.last (d + 1)) * (((D : ℝ) - ∑ i, (w i.castSucc : ℝ) * y i) /
          (w (Fin.last (d + 1)) : ℝ)) =
        (v (Fin.last (d + 1)) / (w (Fin.last (d + 1)) : ℝ)) * (D : ℝ) -
          (v (Fin.last (d + 1)) / (w (Fin.last (d + 1)) : ℝ)) *
            ∑ i, (w i.castSucc : ℝ) * y i := by
    ring
  rw [heq]
  constructor <;> intro h <;> linarith

private lemma measurableSet_scaledRegion {d : ℕ} (w : Fin (d + 2) → ℕ) (v : Fin (d + 2) → ℝ)
    (D : ℕ) (T : ℝ) :
    MeasurableSet (scaledRegion w v D T) := by
  have h1 : MeasurableSet {y : Fin (d + 1) → ℝ | ∀ i, 0 ≤ y i} := by
    have : {y : Fin (d + 1) → ℝ | ∀ i, 0 ≤ y i} = ⋂ i : Fin (d + 1), {y | 0 ≤ y i} := by
      ext y; simp
    rw [this]
    exact MeasurableSet.iInter fun i =>
      measurableSet_le measurable_const (measurable_pi_apply i)
  have h2 : MeasurableSet {y : Fin (d + 1) → ℝ | ∑ i, (w i.castSucc : ℝ) * y i ≤ (D : ℝ)} :=
    measurableSet_le
      (Finset.measurable_sum _ fun i _ => measurable_const.mul (measurable_pi_apply i))
      measurable_const
  have h3 : MeasurableSet {y : Fin (d + 1) → ℝ |
      (∑ i, v i.castSucc * y i) +
        v (Fin.last (d + 1)) * (((D : ℝ) - ∑ i, (w i.castSucc : ℝ) * y i) /
          (w (Fin.last (d + 1)) : ℝ)) ≤ T} := by
    refine measurableSet_le ?_ measurable_const
    refine (Finset.measurable_sum _ fun i _ => measurable_const.mul (measurable_pi_apply i)).add ?_
    refine measurable_const.mul ?_
    refine (measurable_const.sub ?_).div_const _
    exact Finset.measurable_sum _ fun i _ => measurable_const.mul (measurable_pi_apply i)
  exact (h1.inter (h2.inter h3))

private lemma scaledRegion_eq_smul {d : ℕ} {w : Fin (d + 2) → ℕ} {v : Fin (d + 2) → ℝ}
    (hw : ∀ i, 0 < w i) (D : ℕ) {T : ℝ} (hT : 0 < T) :
    scaledRegion w v D T = T • sectionRegion w v ((D : ℝ) / T) := by
  have hq : (0 : ℝ) < (w (Fin.last (d + 1)) : ℝ) := Nat.cast_pos.2 (hw _)
  ext y
  constructor
  · intro hy
    refine ⟨T⁻¹ • y, ?_, by simp [hT.ne']⟩
    rcases hy with ⟨hy0, hyD, hyT⟩
    have hsum_w :
        ∑ i : Fin (d + 1), (w i.castSucc : ℝ) * (T⁻¹ • y) i =
          (∑ i : Fin (d + 1), (w i.castSucc : ℝ) * y i) / T := by
      simp only [Pi.smul_apply, smul_eq_mul, div_eq_inv_mul, Finset.mul_sum]
      refine Finset.sum_congr rfl fun i _ => by ring
    have hsum_v :
        ∑ i : Fin (d + 1), v i.castSucc * (T⁻¹ • y) i =
          (∑ i : Fin (d + 1), v i.castSucc * y i) / T := by
      simp only [Pi.smul_apply, smul_eq_mul, div_eq_inv_mul, Finset.mul_sum]
      refine Finset.sum_congr rfl fun i _ => by ring
    have hlast :
        lastCoordinate w ((D : ℝ) / T) (T⁻¹ • y) =
          (((D : ℝ) - ∑ i : Fin (d + 1), (w i.castSucc : ℝ) * y i) /
            (w (Fin.last (d + 1)) : ℝ)) / T := by
      simp only [lastCoordinate, hsum_w]
      ring
    refine ⟨fun i => mul_nonneg (inv_nonneg.2 hT.le) (hy0 i), ?_, ?_⟩
    · rw [hlast]
      exact div_nonneg (div_nonneg (sub_nonneg.2 hyD) hq.le) hT.le
    · rw [hsum_v, hlast]
      have : (∑ i, v i.castSucc * y i) / T +
          v (Fin.last (d + 1)) * ((((D : ℝ) - ∑ i, (w i.castSucc : ℝ) * y i) /
            (w (Fin.last (d + 1)) : ℝ)) / T) =
          ((∑ i, v i.castSucc * y i) +
            v (Fin.last (d + 1)) * (((D : ℝ) - ∑ i, (w i.castSucc : ℝ) * y i) /
              (w (Fin.last (d + 1)) : ℝ))) / T := by ring
      rw [this]
      exact (div_le_one hT).2 hyT
  · rintro ⟨z, hz, rfl⟩
    rcases hz with ⟨hz0, hzlast, hzcost⟩
    have hsum_w :
        ∑ i : Fin (d + 1), (w i.castSucc : ℝ) * (T • z) i =
          T * ∑ i : Fin (d + 1), (w i.castSucc : ℝ) * z i := by
      simp only [Pi.smul_apply, smul_eq_mul, Finset.mul_sum]
      refine Finset.sum_congr rfl fun i _ => by ring
    have hsum_v :
        ∑ i : Fin (d + 1), v i.castSucc * (T • z) i =
          T * ∑ i : Fin (d + 1), v i.castSucc * z i := by
      simp only [Pi.smul_apply, smul_eq_mul, Finset.mul_sum]
      refine Finset.sum_congr rfl fun i _ => by ring
    have hlast_eq :
        ((D : ℝ) - ∑ i : Fin (d + 1), (w i.castSucc : ℝ) * (T • z) i) /
            (w (Fin.last (d + 1)) : ℝ) =
          T * lastCoordinate w ((D : ℝ) / T) z := by
      simp only [lastCoordinate, hsum_w]
      field_simp [hT.ne', hq.ne']
    refine ⟨fun i => mul_nonneg hT.le (hz0 i), ?_, ?_⟩
    · have h0 : 0 ≤ T * lastCoordinate w ((D : ℝ) / T) z := mul_nonneg hT.le hzlast
      rw [← hlast_eq] at h0
      have hnum : 0 ≤ (D : ℝ) - ∑ i : Fin (d + 1), (w i.castSucc : ℝ) * (T • z) i :=
        (div_nonneg_iff.1 h0).resolve_right (fun h => by linarith) |>.1
      linarith
    · rw [hsum_v, hlast_eq]
      have := mul_le_mul_of_nonneg_left hzcost hT.le
      linarith

private lemma scaledRegion_measure_toReal {d : ℕ} {w : Fin (d + 2) → ℕ} {v : Fin (d + 2) → ℝ}
    (hw : ∀ i, 0 < w i) (D : ℕ) {T : ℝ} (hT : 0 < T) :
    ((Measure.pi (fun _ : Fin (d + 1) => (volume : Measure ℝ))) (scaledRegion w v D T)).toReal /
        (w (Fin.last (d + 1)) : ℝ) =
      T ^ (d + 1) * profile w v ((D : ℝ) / T) := by
  rw [scaledRegion_eq_smul hw D hT]
  have hsmul :=
    Measure.addHaar_smul (volume : Measure (Fin (d + 1) → ℝ)) T (sectionRegion w v ((D : ℝ) / T))
  simp only [Module.finrank_fin_fun, abs_of_pos (pow_pos hT (d + 1))] at hsmul
  change (volume (T • sectionRegion w v ((D : ℝ) / T))).toReal / (w (Fin.last (d + 1)) : ℝ) =
    T ^ (d + 1) * ((volume (sectionRegion w v ((D : ℝ) / T))).toReal / (w (Fin.last (d + 1)) : ℝ))
  rw [hsmul, ENNReal.toReal_mul, ENNReal.toReal_ofReal (pow_nonneg hT.le _)]
  ring

private lemma scaledRegion_coord_le {d : ℕ} {w : Fin (d + 2) → ℕ} {v : Fin (d + 2) → ℝ}
    (hw : ∀ i, 0 < w i) (hv : ∀ i, 0 < v i) {D : ℕ} {T : ℝ} {y : Fin (d + 1) → ℝ}
    (hy : y ∈ scaledRegion w v D T) (i : Fin (d + 1)) :
    y i ≤ T / vMin v := by
  have hq : (0 : ℝ) < (w (Fin.last (d + 1)) : ℝ) := Nat.cast_pos.2 (hw _)
  have hlast_nonneg :
      0 ≤ v (Fin.last (d + 1)) *
        (((D : ℝ) - ∑ j, (w j.castSucc : ℝ) * y j) / (w (Fin.last (d + 1)) : ℝ)) :=
    mul_nonneg (hv _).le (div_nonneg (sub_nonneg.2 hy.2.1) hq.le)
  have hsum : ∑ j : Fin (d + 1), v j.castSucc * y j ≤ T := by linarith [hy.2.2]
  have hvmin : 0 < vMin v := vMin_pos hv
  have h1 : vMin v * y i ≤ v i.castSucc * y i :=
    mul_le_mul_of_nonneg_right (vMin_le v i.castSucc) (hy.1 i)
  have h2 : v i.castSucc * y i ≤ ∑ j : Fin (d + 1), v j.castSucc * y j :=
    Finset.single_le_sum (fun j _ => mul_nonneg (hv j.castSucc).le (hy.1 j)) (Finset.mem_univ i)
  exact (le_div_iff₀ hvmin).2 (by linarith)

private lemma sectionRegion_coord_le {d : ℕ} {w : Fin (d + 2) → ℕ} {v : Fin (d + 2) → ℝ}
    (hv : ∀ i, 0 < v i) {s : ℝ} {y : Fin (d + 1) → ℝ}
    (hy : y ∈ sectionRegion w v s) (i : Fin (d + 1)) :
    y i ≤ 1 / vMin v := by
  have hlast_nonneg : 0 ≤ v (Fin.last (d + 1)) * lastCoordinate w s y :=
    mul_nonneg (hv _).le hy.2.1
  have hsum : ∑ j : Fin (d + 1), v j.castSucc * y j ≤ 1 := by linarith [hy.2.2]
  have hvmin : 0 < vMin v := vMin_pos hv
  have h1 : vMin v * y i ≤ v i.castSucc * y i :=
    mul_le_mul_of_nonneg_right (vMin_le v i.castSucc) (hy.1 i)
  have h2 : v i.castSucc * y i ≤ ∑ j : Fin (d + 1), v j.castSucc * y j :=
    Finset.single_le_sum (fun j _ => mul_nonneg (hv j.castSucc).le (hy.1 j)) (Finset.mem_univ i)
  exact (le_div_iff₀ hvmin).2 (by linarith)

private def inLattice {d : ℕ} (w : Fin (d + 2) → ℕ) (D : ℕ) (u : Fin (d + 1) → ℤ) : Prop :=
  ((∑ i : Fin (d + 1), (w i.castSucc : ℤ) * u i : ℤ) : ZMod (w (Fin.last (d + 1)))) =
    (D : ZMod (w (Fin.last (d + 1))))

private lemma count_eq_lattice_card {d : ℕ} {w : Fin (d + 2) → ℕ} {v : Fin (d + 2) → ℝ}
    (hw : ∀ i, 0 < w i) (D : ℕ) (T : ℝ) :
    count w v D T =
      Nat.card {u : Fin (d + 1) → ℤ // inLattice w D u ∧
        (fun i => (u i : ℝ)) ∈ scaledRegion w v D T} := by
  let q : ℕ := w (Fin.last (d + 1))
  have hq : 0 < q := hw (Fin.last (d + 1))
  have hqR : (0 : ℝ) < (q : ℝ) := Nat.cast_pos.2 hq
  refine Nat.card_congr
    { toFun := fun x =>
        ⟨fun i => (x.1 i.castSucc : ℤ), by
          have hdeg : (∑ i : Fin (d + 1), w i.castSucc * x.1 i.castSucc) +
              q * x.1 (Fin.last (d + 1)) = D := by
            have := x.2.1
            rw [Fin.sum_univ_castSucc] at this
            exact this
          have hlat : inLattice w D (fun i => (x.1 i.castSucc : ℤ)) := by
            unfold inLattice
            have hDcast : (D : ZMod q) =
                ((∑ i : Fin (d + 1), w i.castSucc * x.1 i.castSucc : ℕ) : ZMod q) +
                  (q : ZMod q) * (x.1 (Fin.last (d + 1)) : ZMod q) := by
              have h := congrArg (Nat.cast : ℕ → ZMod q) hdeg.symm
              simpa [Nat.cast_add, Nat.cast_mul] using h
            rw [hDcast, ZMod.natCast_self, zero_mul, add_zero]
            push_cast
            rfl
          have hlastR :
              ((D : ℝ) - ∑ i : Fin (d + 1), (w i.castSucc : ℝ) * ((x.1 i.castSucc : ℤ) : ℝ)) /
                  (q : ℝ) = (x.1 (Fin.last (d + 1)) : ℝ) := by
            have hdegR :
                (∑ i : Fin (d + 1), (w i.castSucc : ℝ) * (x.1 i.castSucc : ℝ)) +
                  (q : ℝ) * (x.1 (Fin.last (d + 1)) : ℝ) = (D : ℝ) := by
              exact_mod_cast hdeg
            rw [div_eq_iff hqR.ne']
            simp only [Int.cast_natCast]
            linarith
          refine ⟨hlat, fun i => Nat.cast_nonneg _, ?_, ?_⟩
          · have hle : ∑ i : Fin (d + 1), w i.castSucc * x.1 i.castSucc ≤ D := by omega
            have hleR : (∑ i : Fin (d + 1), (w i.castSucc : ℝ) * (x.1 i.castSucc : ℝ)) ≤ (D : ℝ) := by
              exact_mod_cast hle
            simpa using hleR
          · dsimp only [q] at hlastR
            rw [hlastR]
            have hcost := x.2.2
            rw [Fin.sum_univ_castSucc] at hcost
            simpa using hcost⟩
      invFun := fun u =>
        ⟨Fin.snoc (fun i => (u.1 i).toNat)
          ((D - ∑ i : Fin (d + 1), w i.castSucc * (u.1 i).toNat) / q), by
          have hu0 : ∀ i, 0 ≤ u.1 i := fun i => by
            have h : (0 : ℝ) ≤ (u.1 i : ℝ) := u.2.2.1 i
            exact_mod_cast h
          have huNat : ∀ i, ((u.1 i).toNat : ℤ) = u.1 i := fun i => Int.toNat_of_nonneg (hu0 i)
          have huR : ∀ i, ((u.1 i).toNat : ℝ) = (u.1 i : ℝ) := fun i => by
            rw [← Int.cast_natCast, huNat i]
          have hsum_le : ∑ i : Fin (d + 1), w i.castSucc * (u.1 i).toNat ≤ D := by
            have hleR : (∑ i : Fin (d + 1), (w i.castSucc : ℝ) * ((u.1 i).toNat : ℝ)) ≤ (D : ℝ) := by
              simpa [huR] using u.2.2.2.1
            exact_mod_cast hleR
          have hdvd : q ∣ (D - ∑ i : Fin (d + 1), w i.castSucc * (u.1 i).toNat) := by
            rw [← ZMod.natCast_eq_zero_iff]
            rw [Nat.cast_sub hsum_le, sub_eq_zero]
            have hlat := u.2.1
            unfold inLattice at hlat
            have hrewrite :
                ((∑ i : Fin (d + 1), (w i.castSucc : ℤ) * u.1 i : ℤ) : ZMod q) =
                  ((∑ i : Fin (d + 1), w i.castSucc * (u.1 i).toNat : ℕ) : ZMod q) := by
              push_cast
              refine Finset.sum_congr rfl fun i _ => ?_
              have hi : ((u.1 i : ℤ) : ZMod q) = (((u.1 i).toNat : ℕ) : ZMod q) := by
                conv_lhs => rw [← huNat i]
                exact Int.cast_natCast _
              rw [hi]
            exact hlat.symm.trans hrewrite
          have hmul_div :
              q * ((D - ∑ i : Fin (d + 1), w i.castSucc * (u.1 i).toNat) / q) =
                D - ∑ i : Fin (d + 1), w i.castSucc * (u.1 i).toNat :=
            Nat.mul_div_cancel' hdvd
          refine ⟨?_, ?_⟩
          · rw [Fin.sum_univ_castSucc]
            simp only [Fin.snoc_castSucc, Fin.snoc_last]
            change (∑ i, w i.castSucc * (u.1 i).toNat) +
              q * ((D - ∑ i, w i.castSucc * (u.1 i).toNat) / q) = D
            omega
          · rw [Fin.sum_univ_castSucc]
            simp only [Fin.snoc_castSucc, Fin.snoc_last]
            have hlastR :
                (((D - ∑ i : Fin (d + 1), w i.castSucc * (u.1 i).toNat) / q : ℕ) : ℝ) =
                  ((D : ℝ) - ∑ i : Fin (d + 1), (w i.castSucc : ℝ) * (u.1 i : ℝ)) / (q : ℝ) := by
              rw [eq_div_iff hqR.ne']
              have hcast :
                  (q : ℝ) * (((D - ∑ i : Fin (d + 1), w i.castSucc * (u.1 i).toNat) / q : ℕ) : ℝ) =
                    (D : ℝ) - ∑ i : Fin (d + 1), (w i.castSucc : ℝ) * ((u.1 i).toNat : ℝ) := by
                have hnat :
                    q * ((D - ∑ i : Fin (d + 1), w i.castSucc * (u.1 i).toNat) / q) +
                      ∑ i : Fin (d + 1), w i.castSucc * (u.1 i).toNat = D := by omega
                have hreal :
                    (q : ℝ) * (((D - ∑ i : Fin (d + 1), w i.castSucc * (u.1 i).toNat) / q : ℕ) : ℝ) +
                      ∑ i : Fin (d + 1), (w i.castSucc : ℝ) * ((u.1 i).toNat : ℝ) = (D : ℝ) := by
                  exact_mod_cast hnat
                linarith
              simpa [huR, mul_comm] using hcast
            have hcost := u.2.2.2.2
            simpa [huR, hlastR, q] using hcost⟩
      left_inv := fun x => by
        apply Subtype.ext
        funext i
        refine Fin.lastCases ?_ (fun j => ?_) i
        · simp only [Fin.snoc_last, Int.toNat_natCast]
          have hdeg := x.2.1
          rw [Fin.sum_univ_castSucc] at hdeg
          change (D - ∑ j : Fin (d + 1), w j.castSucc * x.1 j.castSucc) / q = x.1 (Fin.last (d + 1))
          have hsub : D - ∑ j : Fin (d + 1), w j.castSucc * x.1 j.castSucc =
              q * x.1 (Fin.last (d + 1)) := by dsimp [q]; omega
          rw [hsub, Nat.mul_div_right _ hq]
        · simp [Fin.snoc_castSucc]
      right_inv := fun u => by
        apply Subtype.ext
        funext i
        simp only [Fin.snoc_castSucc]
        have h : (0 : ℝ) ≤ (u.1 i : ℝ) := u.2.2.1 i
        exact Int.toNat_of_nonneg (by exact_mod_cast h) }

/-! ### Section 4: q-cube tiling, fiber counts, and hyperplane straddling -/

private def qCube {d : ℕ} (q : ℕ) (z : Fin (d + 1) → ℤ) : Set (Fin (d + 1) → ℝ) :=
  Set.univ.pi fun i => Set.Ico ((q : ℝ) * (z i : ℝ)) ((q : ℝ) * ((z i : ℝ) + 1))

private lemma mem_qCube_iff_floor {d : ℕ} {q : ℕ} (hq : 0 < q)
    (z : Fin (d + 1) → ℤ) (y : Fin (d + 1) → ℝ) :
    y ∈ qCube q z ↔ z = fun i => ⌊y i / (q : ℝ)⌋ := by
  have hqR : (0 : ℝ) < (q : ℝ) := Nat.cast_pos.2 hq
  simp only [qCube, Set.mem_pi, Set.mem_univ, forall_true_left, Set.mem_Ico, funext_iff]
  refine forall_congr' fun i => ?_
  rw [eq_comm, Int.floor_eq_iff, le_div_iff₀ hqR, div_lt_iff₀ hqR]
  constructor <;> rintro ⟨h1, h2⟩ <;> constructor <;> linarith

private lemma pairwise_disjoint_qCube {d : ℕ} {q : ℕ} (hq : 0 < q) :
    Pairwise (Function.onFun Disjoint (qCube (d := d) q)) := by
  intro z₁ z₂ hne
  change Disjoint (qCube q z₁) (qCube q z₂)
  rw [Set.disjoint_left]
  intro y hy₁ hy₂
  rw [mem_qCube_iff_floor hq] at hy₁ hy₂
  exact hne (hy₁.trans hy₂.symm)

private lemma measurableSet_qCube {d : ℕ} (q : ℕ) (z : Fin (d + 1) → ℤ) :
    MeasurableSet (qCube q z) :=
  MeasurableSet.univ_pi fun _ => measurableSet_Ico

private lemma volume_qCube {d : ℕ} (q : ℕ) (z : Fin (d + 1) → ℤ) :
    (Measure.pi (fun _ : Fin (d + 1) => (volume : Measure ℝ))) (qCube q z) =
      (ENNReal.ofReal (q : ℝ)) ^ (d + 1) := by
  rw [qCube, Measure.pi_pi]
  have hcoord : ∀ i : Fin (d + 1),
      volume (Set.Ico ((q : ℝ) * (z i : ℝ)) ((q : ℝ) * ((z i : ℝ) + 1))) =
        ENNReal.ofReal (q : ℝ) := by
    intro i
    rw [Real.volume_Ico]
    ring_nf
  simp [hcoord]

private lemma volume_qCube_toReal {d : ℕ} (q : ℕ) (z : Fin (d + 1) → ℤ) :
    ((Measure.pi (fun _ : Fin (d + 1) => (volume : Measure ℝ))) (qCube q z)).toReal =
      (q : ℝ) ^ (d + 1) := by
  rw [volume_qCube q z, ENNReal.toReal_pow, ENNReal.toReal_ofReal (Nat.cast_nonneg q)]

private lemma card_lattice_in_qCube {d : ℕ} {w : Fin (d + 2) → ℕ}
    (hw : ∀ i, 0 < w i) (hgcd : Finset.univ.gcd w = 1)
    (D : ℕ) (z : Fin (d + 1) → ℤ) :
    Nat.card {u : Fin (d + 1) → ℤ // inLattice w D u ∧
      (fun i => (u i : ℝ)) ∈ qCube (w (Fin.last (d + 1))) z} =
      (w (Fin.last (d + 1))) ^ d := by
  let q : ℕ := w (Fin.last (d + 1))
  have hq : 0 < q := hw (Fin.last (d + 1))
  have : NeZero q := ⟨hq.ne'⟩
  have heq :
      Nat.card {u : Fin (d + 1) → ℤ // inLattice w D u ∧ (fun i => (u i : ℝ)) ∈ qCube q z} =
        Nat.card {r : Fin (d + 1) → ZMod q // weightedSumHom w r = (D : ZMod q)} := by
    refine Nat.card_congr
      { toFun := fun u =>
          ⟨fun i => (u.1 i : ZMod q), by
            have hlat := u.2.1
            unfold inLattice at hlat
            simpa [weightedSumHom] using hlat⟩
        invFun := fun r =>
          ⟨fun i => (q : ℤ) * z i + ((r.1 i).val : ℤ), by
            refine ⟨?_, ?_⟩
            · unfold inLattice
              have hcast :
                  ∀ i : Fin (d + 1),
                    (((q : ℤ) * z i + ((r.1 i).val : ℤ) : ℤ) : ZMod q) = r.1 i := by
                intro i
                simp
              have hsum :
                  ((∑ i : Fin (d + 1),
                      (w i.castSucc : ℤ) * ((q : ℤ) * z i + ((r.1 i).val : ℤ)) : ℤ) : ZMod q) =
                    weightedSumHom w r.1 := by
                simp only [weightedSumHom, AddMonoidHom.coe_mk, ZeroHom.coe_mk, Int.cast_sum,
                  Int.cast_mul, Int.cast_natCast]
                refine Finset.sum_congr rfl fun i _ => by rw [hcast i]
              rw [hsum, r.2]
            · simp only [qCube, Set.mem_pi, Set.mem_univ, forall_true_left, Set.mem_Ico]
              intro i
              have hlt : ((r.1 i).val : ℝ) < (q : ℝ) := Nat.cast_lt.2 (ZMod.val_lt (r.1 i))
              have hnonneg : (0 : ℝ) ≤ ((r.1 i).val : ℝ) := Nat.cast_nonneg _
              push_cast
              constructor <;> linarith⟩
        left_inv := fun u => by
          apply Subtype.ext
          funext i
          change (q : ℤ) * z i + (((u.1 i : ZMod q).val : ℕ) : ℤ) = u.1 i
          have hmem := u.2.2
          simp only [qCube, Set.mem_pi, Set.mem_univ, forall_true_left, Set.mem_Ico] at hmem
          have h1 : (q : ℤ) * z i ≤ u.1 i := by
            have : (((q : ℤ) * z i : ℤ) : ℝ) ≤ (u.1 i : ℝ) := by simpa using (hmem i).1
            exact Int.cast_le.1 this
          have h2 : u.1 i < (q : ℤ) * z i + (q : ℤ) := by
            have : (u.1 i : ℝ) < (((q : ℤ) * (z i + 1) : ℤ) : ℝ) := by simpa using (hmem i).2
            have h2' : u.1 i < (q : ℤ) * (z i + 1) := Int.cast_lt.1 this
            linarith [show (q : ℤ) * (z i + 1) = (q : ℤ) * z i + (q : ℤ) by ring]
          let k : ℕ := (u.1 i - (q : ℤ) * z i).toNat
          have hk_eq : (k : ℤ) = u.1 i - (q : ℤ) * z i := Int.toNat_of_nonneg (by omega)
          have hk_lt : k < q := by omega
          have hu_eq : u.1 i = (q : ℤ) * z i + (k : ℤ) := by omega
          have hmod : (u.1 i : ZMod q) = (k : ZMod q) := by
            rw [hu_eq]
            simp
          rw [hmod, ZMod.val_natCast_of_lt hk_lt, ← hu_eq]
        right_inv := fun r => by
          apply Subtype.ext
          funext i
          simp }
  rw [heq]
  exact card_weightedSumHom_fiber hw hgcd (D : ZMod q)

private noncomputable def gridFinset (d K : ℕ) : Finset (Fin (d + 1) → ℤ) :=
  Fintype.piFinset fun _ : Fin (d + 1) => Finset.Icc (0 : ℤ) (K : ℤ)

open Classical in
private lemma card_straddle_hyperplane {d : ℕ} (q : ℕ) (hq : 0 < q) (c : Fin (d + 1) → ℝ) :
    ∃ M : ℕ, ∀ (K : ℕ) (R : ℝ),
      ((gridFinset d K).filter fun z =>
        (∃ y₁ ∈ qCube q z, ∑ i, c i * y₁ i ≤ R) ∧
        (∃ y₂ ∈ qCube q z, R < ∑ i, c i * y₂ i)).card ≤ M * (K + 1) ^ d := by
  have hqR : (0 : ℝ) < (q : ℝ) := Nat.cast_pos.2 hq
  by_cases hnz : ∃ i₀ : Fin (d + 1), c i₀ ≠ 0
  · rcases hnz with ⟨i₀, hi₀⟩
    let Sc : ℝ := ∑ i : Fin (d + 1), |c i|
    let Δ : ℝ := Sc / |c i₀|
    let M : ℕ := ⌊2 * Δ⌋₊ + 2
    have hΔ : 0 ≤ Δ := div_nonneg (Finset.sum_nonneg fun _ _ => abs_nonneg _) (abs_nonneg _)
    refine ⟨M, fun K R => ?_⟩
    let H := (gridFinset d K).filter fun z =>
      (∃ y₁ ∈ qCube q z, ∑ i, c i * y₁ i ≤ R) ∧
      (∃ y₂ ∈ qCube q z, R < ∑ i, c i * y₂ i)
    let Grid' : Finset (Fin d → ℤ) :=
      Fintype.piFinset fun _ : Fin d => Finset.Icc (0 : ℤ) (K : ℤ)
    let α : (Fin d → ℤ) → ℝ := fun z' =>
      (R / (q : ℝ) - ∑ j : Fin d, c (i₀.succAbove j) * (z' j : ℝ)) / c i₀
    let Iset : (Fin d → ℤ) → Finset ℤ := fun z' =>
      Finset.Ico ⌊α z' - Δ⌋ (⌊α z' - Δ⌋ + (M : ℤ))
    let f : (Fin (d + 1) → ℤ) → Σ _ : Fin d → ℤ, ℤ := fun z => ⟨i₀.removeNth z, z i₀⟩
    have hf_maps : Set.MapsTo f (H : Set (Fin (d + 1) → ℤ)) ((Grid'.sigma Iset) : Set (Σ _ : Fin d → ℤ, ℤ)) := by
      intro z hz
      rw [Finset.mem_coe, Finset.mem_filter] at hz
      rcases hz with ⟨hzGrid, ⟨y₁, hy₁Q, hy₁le⟩, ⟨y₂, hy₂Q, hy₂gt⟩⟩
      have happrox : ∀ y ∈ qCube q z,
          |∑ i, c i * y i - (q : ℝ) * ∑ i, c i * (z i : ℝ)| ≤ (q : ℝ) * Sc := by
        intro y hy
        have hdiff :
            ∑ i, c i * y i - (q : ℝ) * ∑ i, c i * (z i : ℝ) =
              ∑ i, c i * (y i - (q : ℝ) * (z i : ℝ)) := by
          rw [Finset.mul_sum, ← Finset.sum_sub_distrib]
          refine Finset.sum_congr rfl fun i _ => by ring
        rw [hdiff]
        refine le_trans (Finset.abs_sum_le_sum_abs _ _) ?_
        rw [Finset.mul_sum]
        refine Finset.sum_le_sum fun i _ => ?_
        rw [abs_mul]
        have hyi := hy i (Set.mem_univ i)
        have habs : |y i - (q : ℝ) * (z i : ℝ)| ≤ (q : ℝ) := by
          rw [abs_le]
          constructor <;> linarith [hyi.1, hyi.2]
        calc |c i| * |y i - (q : ℝ) * (z i : ℝ)| ≤ |c i| * (q : ℝ) :=
              mul_le_mul_of_nonneg_left habs (abs_nonneg _)
          _ = (q : ℝ) * |c i| := mul_comm _ _
      have ha1 := abs_le.1 (happrox y₁ hy₁Q)
      have ha2 := abs_le.1 (happrox y₂ hy₂Q)
      have hqbound : |(q : ℝ) * ∑ i, c i * (z i : ℝ) - R| ≤ (q : ℝ) * Sc := by
        rw [abs_le]
        constructor <;> linarith
      have hdivbound : |∑ i, c i * (z i : ℝ) - R / (q : ℝ)| ≤ Sc := by
        have h1 : (q : ℝ) * |∑ i, c i * (z i : ℝ) - R / (q : ℝ)| ≤ (q : ℝ) * Sc := by
          calc (q : ℝ) * |∑ i, c i * (z i : ℝ) - R / (q : ℝ)|
              = |(q : ℝ)| * |∑ i, c i * (z i : ℝ) - R / (q : ℝ)| := by rw [abs_of_pos hqR]
            _ = |(q : ℝ) * (∑ i, c i * (z i : ℝ) - R / (q : ℝ))| := (abs_mul _ _).symm
            _ = |(q : ℝ) * ∑ i, c i * (z i : ℝ) - R| := by congr 1; field_simp [hqR.ne']
            _ ≤ (q : ℝ) * Sc := hqbound
        exact le_of_mul_le_mul_left h1 hqR
      let z' : Fin d → ℤ := i₀.removeNth z
      have hsplit :
          ∑ i : Fin (d + 1), c i * (z i : ℝ) =
            c i₀ * (z i₀ : ℝ) + ∑ j : Fin d, c (i₀.succAbove j) * (z' j : ℝ) := by
        rw [Fin.sum_univ_succAbove _ i₀]
        rfl
      have hzi₀ : |(z i₀ : ℝ) - α z'| ≤ Δ := by
        have habs : |c i₀| * |(z i₀ : ℝ) - α z'| ≤ Sc := by
          rw [← abs_mul]
          have hmul :
              c i₀ * ((z i₀ : ℝ) - α z') = ∑ i, c i * (z i : ℝ) - R / (q : ℝ) := by
            rw [hsplit]
            dsimp only [α]
            field_simp [hi₀]
            ring
          rw [hmul]
          exact hdivbound
        exact (le_div_iff₀ (abs_pos.2 hi₀)).2 (by linarith)
      have hmem_Iset : z i₀ ∈ Iset z' := by
        rw [Finset.mem_Ico]
        have hbounds := abs_le.1 hzi₀
        constructor
        · exact Int.floor_le_iff.2 (by linarith)
        · have hlt1 : α z' - Δ < (⌊α z' - Δ⌋ : ℝ) + 1 := Int.lt_floor_add_one _
          have hlt2 : 2 * Δ < (⌊2 * Δ⌋₊ : ℝ) + 1 := Nat.lt_floor_add_one _
          have hltR : (z i₀ : ℝ) < ((⌊α z' - Δ⌋ + (M : ℤ) : ℤ) : ℝ) := by
            push_cast [M]
            linarith
          exact Int.cast_lt.1 hltR
      have hmem_Grid' : z' ∈ Grid' := by
        simp only [Grid', Fintype.mem_piFinset]
        intro j
        exact (Fintype.mem_piFinset.1 hzGrid) (i₀.succAbove j)
      rw [Finset.mem_coe, Finset.mem_sigma]
      exact ⟨hmem_Grid', hmem_Iset⟩
    have hf_inj : Set.InjOn f (H : Set (Fin (d + 1) → ℤ)) := by
      intro z₁ _ z₂ _ hEq
      have h1 : i₀.removeNth z₁ = i₀.removeNth z₂ := congrArg Sigma.fst hEq
      have h2 : z₁ i₀ = z₂ i₀ := by
        have := congrArg Sigma.snd hEq
        simpa [f] using this
      rw [← Fin.insertNth_self_removeNth i₀ z₁, ← Fin.insertNth_self_removeNth i₀ z₂, h1, h2]
    have hIset_card : ∀ z' : Fin d → ℤ, (Iset z').card = M := by
      intro z'
      dsimp only [Iset]
      rw [Int.card_Ico, add_sub_cancel_left, Int.toNat_natCast]
    have hGrid'_card : Grid'.card = (K + 1) ^ d := by
      dsimp only [Grid']
      rw [Fintype.card_piFinset]
      have hIcc : (Finset.Icc (0 : ℤ) (K : ℤ)).card = K + 1 := by
        rw [Int.card_Icc]
        omega
      simp [hIcc]
    calc H.card
        ≤ (Grid'.sigma Iset).card := Finset.card_le_card_of_injOn f hf_maps hf_inj
      _ = ∑ z' ∈ Grid', (Iset z').card := Finset.card_sigma Grid' Iset
      _ = ∑ _z' ∈ Grid', M := Finset.sum_congr rfl fun z' _ => hIset_card z'
      _ = Grid'.card * M := by simp
      _ = M * (K + 1) ^ d := by rw [hGrid'_card, mul_comm]
  · push Not at hnz
    refine ⟨0, fun K R => ?_⟩
    have hempty :
        ((gridFinset d K).filter fun z =>
          (∃ y₁ ∈ qCube q z, ∑ i, c i * y₁ i ≤ R) ∧
          (∃ y₂ ∈ qCube q z, R < ∑ i, c i * y₂ i)) = ∅ := by
      rw [Finset.filter_eq_empty_iff]
      rintro z _ ⟨⟨y₁, -, h1⟩, ⟨y₂, -, h2⟩⟩
      simp [hnz] at h1 h2
      linarith
    simp [hempty]

open Classical in
private lemma part2_bound {d : ℕ} {w : Fin (d + 2) → ℕ} {v : Fin (d + 2) → ℝ}
    (hw : ∀ i, 0 < w i) (hv : ∀ i, 0 < v i) (hgcd : Finset.univ.gcd w = 1) :
    ∃ C₀ : ℝ, 0 < C₀ ∧ ∀ T : ℝ, 1 ≤ T → ∀ D : ℕ,
      |(count w v D T : ℝ) - T ^ (d + 1) * profile w v ((D : ℝ) / T)| ≤ C₀ * T ^ d := by
  let q : ℕ := w (Fin.last (d + 1))
  have hq : 0 < q := hw (Fin.last (d + 1))
  have hqR : (0 : ℝ) < (q : ℝ) := Nat.cast_pos.2 hq
  let B : ℝ := 1 / vMin v
  have hB : 0 < B := one_div_pos.2 (vMin_pos hv)
  obtain ⟨Mw, hMw⟩ := card_straddle_hyperplane (d := d) q hq (fun i => (w i.castSucc : ℝ))
  obtain ⟨Ma, hMa⟩ := card_straddle_hyperplane (d := d) q hq (costCoeff w v)
  let C₀ : ℝ := ((Mw + Ma : ℕ) : ℝ) * (B + 1) ^ d * (q : ℝ) ^ d + 1
  have hC₀ : 0 < C₀ := by positivity
  refine ⟨C₀, hC₀, fun T hT D => ?_⟩
  have hTpos : 0 < T := by linarith
  let μ : Measure (Fin (d + 1) → ℝ) := Measure.pi fun _ : Fin (d + 1) => (volume : Measure ℝ)
  let S : Set (Fin (d + 1) → ℝ) := scaledRegion w v D T
  let K : ℕ := ⌊B * T / (q : ℝ)⌋₊
  let Grid : Finset (Fin (d + 1) → ℤ) := gridFinset d K
  have hS_sub_grid : ∀ y ∈ S, (fun i => ⌊y i / (q : ℝ)⌋) ∈ Grid := by
    intro y hy
    simp only [Grid, gridFinset, Fintype.mem_piFinset, Finset.mem_Icc]
    intro i
    have hy0 : 0 ≤ y i := hy.1 i
    have hyBT : y i ≤ B * T := by
      have := scaledRegion_coord_le hw hv hy i
      dsimp [B]
      linarith [show 1 / vMin v * T = T / vMin v by ring]
    constructor
    · exact Int.floor_nonneg.2 (div_nonneg hy0 hqR.le)
    · have hdiv : y i / (q : ℝ) ≤ B * T / (q : ℝ) := div_le_div_of_nonneg_right hyBT hqR.le
      have hfl0 : 0 ≤ ⌊y i / (q : ℝ)⌋ := Int.floor_nonneg.2 (div_nonneg hy0 hqR.le)
      have htoNat : (⌊y i / (q : ℝ)⌋).toNat ≤ K := by
        refine Nat.le_floor ?_
        have hcast : (((⌊y i / (q : ℝ)⌋).toNat : ℕ) : ℝ) = (⌊y i / (q : ℝ)⌋ : ℝ) := by
          rw [← Int.cast_natCast, Int.toNat_of_nonneg hfl0]
        rw [hcast]
        exact le_trans (Int.floor_le _) hdiv
      have : (⌊y i / (q : ℝ)⌋) = ((⌊y i / (q : ℝ)⌋).toNat : ℤ) := (Int.toNat_of_nonneg hfl0).symm
      rw [this]
      exact Int.ofNat_le.2 htoNat
  -- Measure decomposition over Grid
  have hS_union : S = ⋃ z ∈ Grid, (S ∩ qCube q z) := by
    ext y
    simp only [Set.mem_iUnion, Set.mem_inter_iff]
    constructor
    · intro hy
      refine ⟨fun i => ⌊y i / (q : ℝ)⌋, hS_sub_grid y hy, hy, ?_⟩
      exact (mem_qCube_iff_floor hq _ _).2 rfl
    · rintro ⟨_, _, hy, _⟩
      exact hy
  have hdisj : Set.PairwiseDisjoint (Grid : Set (Fin (d + 1) → ℤ)) fun z => S ∩ qCube q z := by
    intro z₁ _ z₂ _ hne
    exact (pairwise_disjoint_qCube hq hne).mono Set.inter_subset_right Set.inter_subset_right
  have hmeas_piece : ∀ z ∈ Grid, MeasurableSet (S ∩ qCube q z) := fun z _ =>
    (measurableSet_scaledRegion w v D T).inter (measurableSet_qCube q z)
  have hμS : μ S = ∑ z ∈ Grid, μ (S ∩ qCube q z) := by
    conv_lhs => rw [hS_union]
    exact measure_biUnion_finset hdisj hmeas_piece
  have hμ_fin : ∀ z ∈ Grid, μ (S ∩ qCube q z) ≠ ⊤ := by
    intro z _
    refine ne_top_of_le_ne_top ?_ (measure_mono Set.inter_subset_right)
    rw [volume_qCube q z]
    exact ENNReal.pow_ne_top ENNReal.ofReal_ne_top
  have hμS_toReal : (μ S).toReal = ∑ z ∈ Grid, (μ (S ∩ qCube q z)).toReal := by
    rw [hμS, ENNReal.toReal_sum hμ_fin]
  -- Count decomposition over Grid
  let cntCube : (Fin (d + 1) → ℤ) → ℕ := fun z =>
    Nat.card {u : Fin (d + 1) → ℤ // inLattice w D u ∧ (fun i => (u i : ℝ)) ∈ S ∩ qCube q z}
  have hfin_cube : ∀ z : Fin (d + 1) → ℤ,
      Finite {u : Fin (d + 1) → ℤ // inLattice w D u ∧ (fun i => (u i : ℝ)) ∈ qCube q z} := by
    intro z
    have hcard := card_lattice_in_qCube hw hgcd D z
    have hpos : 0 < Nat.card {u : Fin (d + 1) → ℤ // inLattice w D u ∧
        (fun i => (u i : ℝ)) ∈ qCube q z} := by
      rw [hcard]; exact pow_pos hq d
    exact Nat.finite_of_card_ne_zero hpos.ne'
  have hfin_piece : ∀ z : Fin (d + 1) → ℤ,
      Finite {u : Fin (d + 1) → ℤ // inLattice w D u ∧ (fun i => (u i : ℝ)) ∈ S ∩ qCube q z} := by
    intro z
    have := hfin_cube z
    refine Finite.of_injective
      (fun u : {u : Fin (d + 1) → ℤ // inLattice w D u ∧ (fun i => (u i : ℝ)) ∈ S ∩ qCube q z} =>
        (⟨u.1, u.2.1, u.2.2.2⟩ :
          {u : Fin (d + 1) → ℤ // inLattice w D u ∧ (fun i => (u i : ℝ)) ∈ qCube q z})) ?_
    intro u₁ u₂ h
    exact Subtype.ext (Subtype.mk.inj h)
  have hcount_sum : count w v D T = ∑ z ∈ Grid, cntCube z := by
    rw [count_eq_lattice_card hw D T]
    have : ∀ z : Grid,
        Finite {u : Fin (d + 1) → ℤ // inLattice w D u ∧ (fun i => (u i : ℝ)) ∈ S ∩ qCube q z.1} :=
      fun z => hfin_piece z.1
    have hequiv :
        {u : Fin (d + 1) → ℤ // inLattice w D u ∧ (fun i => (u i : ℝ)) ∈ S} ≃
          Σ z : Grid, {u : Fin (d + 1) → ℤ // inLattice w D u ∧
            (fun i => (u i : ℝ)) ∈ S ∩ qCube q z.1} :=
      { toFun := fun u =>
          ⟨⟨fun i => ⌊(u.1 i : ℝ) / (q : ℝ)⌋, hS_sub_grid _ u.2.2⟩,
            ⟨u.1, u.2.1, u.2.2, (mem_qCube_iff_floor hq _ _).2 rfl⟩⟩
        invFun := fun p => ⟨p.2.1, p.2.2.1, p.2.2.2.1⟩
        left_inv := fun _ => rfl
        right_inv := fun ⟨⟨z, hz⟩, ⟨u, huL, huS, huQ⟩⟩ => by
          have hz_eq : (fun i => ⌊(u i : ℝ) / (q : ℝ)⌋) = z :=
            ((mem_qCube_iff_floor hq z _).1 huQ).symm
          cases hz_eq
          rfl }
    rw [Nat.card_congr hequiv]
    let : ∀ z : Grid,
        Fintype {u : Fin (d + 1) → ℤ // inLattice w D u ∧ (fun i => (u i : ℝ)) ∈ S ∩ qCube q z.1} :=
      fun z => Fintype.ofFinite _
    rw [Nat.card_eq_fintype_card, Fintype.card_sigma]
    have h1 :
        ∑ z : Grid,
            Fintype.card {u : Fin (d + 1) → ℤ // inLattice w D u ∧
              (fun i => (u i : ℝ)) ∈ S ∩ qCube q z.1} =
          ∑ z : Grid, cntCube z.1 :=
      Finset.sum_congr rfl fun z _ => (Nat.card_eq_fintype_card).symm
    rw [h1, Finset.sum_coe_sort Grid cntCube]
  -- Cube-by-cube difference bound
  let err : (Fin (d + 1) → ℤ) → ℝ := fun z =>
    (cntCube z : ℝ) - (μ (S ∩ qCube q z)).toReal / (q : ℝ)
  have hdiff_eq :
      (count w v D T : ℝ) - T ^ (d + 1) * profile w v ((D : ℝ) / T) = ∑ z ∈ Grid, err z := by
    rw [← scaledRegion_measure_toReal hw D hTpos]
    change (count w v D T : ℝ) - (μ S).toReal / (q : ℝ) = ∑ z ∈ Grid, err z
    rw [hcount_sum, hμS_toReal, Nat.cast_sum, Finset.sum_div, ← Finset.sum_sub_distrib]
  let Bdry : Finset (Fin (d + 1) → ℤ) :=
    Grid.filter fun z => (∃ y₁ ∈ qCube q z, y₁ ∈ S) ∧ (∃ y₂ ∈ qCube q z, y₂ ∉ S)
  have herr_zero : ∀ z ∈ Grid, z ∉ Bdry → err z = 0 := by
    intro z hz hnot
    simp only [Bdry, Finset.mem_filter, hz, true_and, not_and_or, not_exists, not_not] at hnot
    rcases hnot with hext | hint
    · have hempty : S ∩ qCube q z = ∅ := by
        ext y
        simp only [Set.mem_inter_iff, Set.mem_empty_iff_false, iff_false, not_and]
        intro hyS hyQ
        exact (hext y).elim (fun h => h hyQ) (fun h => h hyS)
      have hcnt0 : cntCube z = 0 := by
        have : IsEmpty {u : Fin (d + 1) → ℤ // inLattice w D u ∧
            (fun i => (u i : ℝ)) ∈ S ∩ qCube q z} :=
          ⟨fun u => by rw [hempty] at u; exact u.2.2⟩
        let : Fintype {u : Fin (d + 1) → ℤ // inLattice w D u ∧
            (fun i => (u i : ℝ)) ∈ S ∩ qCube q z} := Fintype.ofIsEmpty
        dsimp only [cntCube]
        rw [Nat.card_eq_fintype_card]
        exact Fintype.card_eq_zero
      simp [err, hcnt0, hempty]
    · have hinter : S ∩ qCube q z = qCube q z :=
        Set.inter_eq_right.2 fun y hyQ => (hint y).resolve_left (not_not.2 hyQ)
      have hcnt : cntCube z = q ^ d := by
        dsimp [cntCube]
        rw [hinter]
        exact card_lattice_in_qCube hw hgcd D z
      have hvol : (μ (S ∩ qCube q z)).toReal / (q : ℝ) = (q : ℝ) ^ d := by
        rw [hinter, volume_qCube_toReal q z, pow_succ, mul_div_cancel_right₀ _ hqR.ne']
      simp [err, hcnt, hvol]
  have herr_le : ∀ z ∈ Bdry, |err z| ≤ (q : ℝ) ^ d := by
    intro z _
    have := hfin_cube z
    have hcnt_le : cntCube z ≤ q ^ d := by
      rw [← card_lattice_in_qCube hw hgcd D z]
      refine Nat.card_le_card_of_injective
        (fun u : {u : Fin (d + 1) → ℤ // inLattice w D u ∧ (fun i => (u i : ℝ)) ∈ S ∩ qCube q z} =>
          (⟨u.1, u.2.1, u.2.2.2⟩ :
            {u : Fin (d + 1) → ℤ // inLattice w D u ∧ (fun i => (u i : ℝ)) ∈ qCube q z})) ?_
      intro u₁ u₂ h
      exact Subtype.ext (Subtype.mk.inj h)
    have hcntR_le : (cntCube z : ℝ) ≤ (q : ℝ) ^ d := by exact_mod_cast hcnt_le
    have hvol_le : (μ (S ∩ qCube q z)).toReal / (q : ℝ) ≤ (q : ℝ) ^ d := by
      have h1 : (μ (S ∩ qCube q z)).toReal ≤ (μ (qCube q z)).toReal :=
        ENNReal.toReal_mono (by rw [volume_qCube q z]; exact ENNReal.pow_ne_top ENNReal.ofReal_ne_top)
          (measure_mono Set.inter_subset_right)
      rw [volume_qCube_toReal q z] at h1
      calc (μ (S ∩ qCube q z)).toReal / (q : ℝ)
          ≤ (q : ℝ) ^ (d + 1) / (q : ℝ) := div_le_div_of_nonneg_right h1 hqR.le
        _ = (q : ℝ) ^ d := by rw [pow_succ, mul_div_cancel_right₀ _ hqR.ne']
    have hcnt_nonneg : (0 : ℝ) ≤ (cntCube z : ℝ) := Nat.cast_nonneg _
    have hvol_nonneg : 0 ≤ (μ (S ∩ qCube q z)).toReal / (q : ℝ) :=
      div_nonneg ENNReal.toReal_nonneg hqR.le
    rw [abs_le]
    dsimp [err]
    constructor <;> linarith
  -- Bound Bdry.card by straddling the two hyperplanes
  let Hw := Grid.filter fun z =>
    (∃ y₁ ∈ qCube q z, ∑ i, (w i.castSucc : ℝ) * y₁ i ≤ (D : ℝ)) ∧
    (∃ y₂ ∈ qCube q z, (D : ℝ) < ∑ i, (w i.castSucc : ℝ) * y₂ i)
  let Ha := Grid.filter fun z =>
    (∃ y₁ ∈ qCube q z, ∑ i, costCoeff w v i * y₁ i ≤ costRhs w v D T) ∧
    (∃ y₂ ∈ qCube q z, costRhs w v D T < ∑ i, costCoeff w v i * y₂ i)
  have hBdry_sub : Bdry ⊆ Hw ∪ Ha := by
    intro z hz
    rw [Finset.mem_filter] at hz
    rcases hz with ⟨hzGrid, ⟨y₁, hy₁Q, hy₁S⟩, ⟨y₂, hy₂Q, hy₂notS⟩⟩
    have hy₂0 : ∀ i, 0 ≤ y₂ i := by
      intro i
      have hzi : 0 ≤ z i := (Finset.mem_Icc.1 ((Fintype.mem_piFinset.1 hzGrid) i)).1
      have hqzi : (0 : ℝ) ≤ (q : ℝ) * (z i : ℝ) := mul_nonneg hqR.le (Int.cast_nonneg hzi)
      exact le_trans hqzi (hy₂Q i (Set.mem_univ i)).1
    have hnot_both : ¬ ((∑ i, (w i.castSucc : ℝ) * y₂ i) ≤ (D : ℝ) ∧
        ∑ i, costCoeff w v i * y₂ i ≤ costRhs w v D T) := by
      rintro ⟨hD2, hC2⟩
      exact hy₂notS ⟨hy₂0, hD2, (cost_ineq_iff w v D T y₂).2 hC2⟩
    rw [Finset.mem_union]
    by_cases hD2 : ∑ i, (w i.castSucc : ℝ) * y₂ i ≤ (D : ℝ)
    · right
      rw [Finset.mem_filter]
      refine ⟨hzGrid, ⟨y₁, hy₁Q, (cost_ineq_iff w v D T y₁).1 hy₁S.2.2⟩,
        ⟨y₂, hy₂Q, lt_of_not_ge fun hC2 => hnot_both ⟨hD2, hC2⟩⟩⟩
    · left
      rw [Finset.mem_filter]
      exact ⟨hzGrid, ⟨y₁, hy₁Q, hy₁S.2.1⟩, ⟨y₂, hy₂Q, lt_of_not_ge hD2⟩⟩
  have hBdry_card : Bdry.card ≤ (Mw + Ma) * (K + 1) ^ d := by
    calc Bdry.card ≤ (Hw ∪ Ha).card := Finset.card_le_card hBdry_sub
      _ ≤ Hw.card + Ha.card := Finset.card_union_le _ _
      _ ≤ Mw * (K + 1) ^ d + Ma * (K + 1) ^ d := add_le_add (hMw K (D : ℝ)) (hMa K (costRhs w v D T))
      _ = (Mw + Ma) * (K + 1) ^ d := (add_mul _ _ _).symm
  -- Combine all bounds
  have hK1 : ((K + 1 : ℕ) : ℝ) ≤ (B + 1) * T := by
    have hK_le : (K : ℝ) ≤ B * T / (q : ℝ) :=
      Nat.floor_le (div_nonneg (mul_nonneg hB.le hTpos.le) hqR.le)
    have hq1 : (1 : ℝ) ≤ (q : ℝ) := Nat.one_le_cast.2 hq
    have hdiv_le : B * T / (q : ℝ) ≤ B * T := div_le_self (mul_nonneg hB.le hTpos.le) hq1
    push_cast
    nlinarith
  have hsum_err : |∑ z ∈ Grid, err z| ≤ (Bdry.card : ℝ) * (q : ℝ) ^ d := by
    have hrestrict : ∑ z ∈ Grid, err z = ∑ z ∈ Bdry, err z := by
      symm
      refine Finset.sum_subset (Finset.filter_subset _ Grid) ?_
      intro z hz hnot
      exact herr_zero z hz hnot
    rw [hrestrict]
    calc |∑ z ∈ Bdry, err z| ≤ ∑ z ∈ Bdry, |err z| := Finset.abs_sum_le_sum_abs _ _
      _ ≤ ∑ _z ∈ Bdry, (q : ℝ) ^ d := Finset.sum_le_sum herr_le
      _ = (Bdry.card : ℝ) * (q : ℝ) ^ d := by simp
  rw [hdiff_eq]
  have hBdryR : (Bdry.card : ℝ) ≤ ((Mw + Ma : ℕ) : ℝ) * ((K + 1 : ℕ) : ℝ) ^ d := by
    exact_mod_cast hBdry_card
  have hpow : ((K + 1 : ℕ) : ℝ) ^ d ≤ (B + 1) ^ d * T ^ d := by
    rw [← mul_pow]
    exact pow_le_pow_left₀ (Nat.cast_nonneg _) hK1 d
  have h1 : (Bdry.card : ℝ) * (q : ℝ) ^ d ≤ ((Mw + Ma : ℕ) : ℝ) * (B + 1) ^ d * (q : ℝ) ^ d * T ^ d := by
    calc (Bdry.card : ℝ) * (q : ℝ) ^ d
        ≤ (((Mw + Ma : ℕ) : ℝ) * ((K + 1 : ℕ) : ℝ) ^ d) * (q : ℝ) ^ d :=
          mul_le_mul_of_nonneg_right hBdryR (pow_nonneg hqR.le d)
      _ ≤ (((Mw + Ma : ℕ) : ℝ) * ((B + 1) ^ d * T ^ d)) * (q : ℝ) ^ d :=
          mul_le_mul_of_nonneg_right
            (mul_le_mul_of_nonneg_left hpow (Nat.cast_nonneg _)) (pow_nonneg hqR.le d)
      _ = ((Mw + Ma : ℕ) : ℝ) * (B + 1) ^ d * (q : ℝ) ^ d * T ^ d := by ring
  have hTd_pos : 0 ≤ T ^ d := pow_nonneg hTpos.le d
  calc |∑ z ∈ Grid, err z| ≤ (Bdry.card : ℝ) * (q : ℝ) ^ d := hsum_err
    _ ≤ ((Mw + Ma : ℕ) : ℝ) * (B + 1) ^ d * (q : ℝ) ^ d * T ^ d := h1
    _ ≤ C₀ * T ^ d := by
        dsimp [C₀]
        nlinarith

/-! ### Section 5: One-sided profile strip bound and supremum comparison -/

private lemma profile_sub_le_of_le {d : ℕ} {w : Fin (d + 2) → ℕ} {v : Fin (d + 2) → ℝ}
    (hw : ∀ i, 0 < w i) (hv : ∀ i, 0 < v i) {s' s : ℝ} (hs : s' ≤ s) :
    profile w v s - profile w v s' ≤
      ((1 / vMin v) ^ d / (w (Fin.last (d + 1)) : ℝ)) * (s - s') := by
  let q : ℕ := w (Fin.last (d + 1))
  have hq : 0 < q := hw (Fin.last (d + 1))
  have hqR : (0 : ℝ) < (q : ℝ) := Nat.cast_pos.2 hq
  let B : ℝ := 1 / vMin v
  have hB : 0 < B := one_div_pos.2 (vMin_pos hv)
  let μ : Measure (Fin (d + 1) → ℝ) := Measure.pi fun _ : Fin (d + 1) => (volume : Measure ℝ)
  let μ' : Measure (Fin d → ℝ) := Measure.pi fun _ : Fin d => (volume : Measure ℝ)
  let e : (Fin (d + 1) → ℝ) ≃ᵐ ℝ × (Fin d → ℝ) :=
    MeasurableEquiv.piFinSuccAbove (fun _ : Fin (d + 1) => ℝ) 0
  have he : MeasurePreserving e μ ((volume : Measure ℝ).prod μ') :=
    measurePreserving_piFinSuccAbove (fun _ : Fin (d + 1) => (volume : Measure ℝ)) 0
  let Box' : Set (Fin d → ℝ) := Set.univ.pi fun _ : Fin d => Set.Icc (0 : ℝ) B
  let w₀ : ℝ := (w (0 : Fin (d + 1)).castSucc : ℝ)
  have hw₀ : 1 ≤ w₀ := Nat.one_le_cast.2 (hw _)
  have hw₀_pos : 0 < w₀ := by linarith
  let rest : (Fin d → ℝ) → ℝ := fun y' => ∑ j : Fin d, (w (Fin.succ j).castSucc : ℝ) * y' j
  let A : Set (ℝ × (Fin d → ℝ)) :=
    {p | p.2 ∈ Box' ∧ s' < w₀ * p.1 + rest p.2 ∧ w₀ * p.1 + rest p.2 ≤ s}
  have hBox'_meas : MeasurableSet Box' :=
    MeasurableSet.univ_pi fun _ => measurableSet_Icc
  have hrest_meas : Measurable rest :=
    Finset.measurable_sum _ fun j _ => measurable_const.mul (measurable_pi_apply j)
  have hlin_meas : Measurable fun p : ℝ × (Fin d → ℝ) => w₀ * p.1 + rest p.2 :=
    (measurable_const.mul measurable_fst).add (hrest_meas.comp measurable_snd)
  have hA_meas : MeasurableSet A :=
    (hBox'_meas.preimage measurable_snd).inter
      ((measurableSet_lt measurable_const hlin_meas).inter
        (measurableSet_le hlin_meas measurable_const))
  have hdiff_sub : sectionRegion w v s \ sectionRegion w v s' ⊆ e ⁻¹' A := by
    intro y hy
    rcases hy with ⟨hyS, hyNot⟩
    have hyBox : ∀ i : Fin (d + 1), y i ∈ Set.Icc (0 : ℝ) B := fun i =>
      ⟨hyS.1 i, sectionRegion_coord_le hv hyS i⟩
    have hlast_le : lastCoordinate w s' y ≤ lastCoordinate w s y :=
      div_le_div_of_nonneg_right (by linarith) hqR.le
    have hcost' :
        (∑ i, v i.castSucc * y i) + v (Fin.last (d + 1)) * lastCoordinate w s' y ≤ 1 := by
      have := mul_le_mul_of_nonneg_left hlast_le (hv (Fin.last (d + 1))).le
      linarith [hyS.2.2]
    have hlast_neg : lastCoordinate w s' y < 0 := by
      by_contra hge
      push Not at hge
      exact hyNot ⟨hyS.1, hge, hcost'⟩
    have hsum_gt : s' < ∑ i : Fin (d + 1), (w i.castSucc : ℝ) * y i := by
      have : (s' - ∑ i : Fin (d + 1), (w i.castSucc : ℝ) * y i) / (q : ℝ) < 0 := hlast_neg
      have hnum : s' - ∑ i : Fin (d + 1), (w i.castSucc : ℝ) * y i < 0 := by
        by_contra h
        push Not at h
        linarith [div_nonneg h hqR.le]
      linarith
    have hsum_le : ∑ i : Fin (d + 1), (w i.castSucc : ℝ) * y i ≤ s := by
      have : 0 ≤ (s - ∑ i : Fin (d + 1), (w i.castSucc : ℝ) * y i) / (q : ℝ) := hyS.2.1
      have hnum : 0 ≤ s - ∑ i : Fin (d + 1), (w i.castSucc : ℝ) * y i :=
        (div_nonneg_iff.1 this).resolve_right (fun h => by linarith) |>.1
      linarith
    have hsum_split :
        w₀ * (e y).1 + rest (e y).2 = ∑ i : Fin (d + 1), (w i.castSucc : ℝ) * y i := by
      rw [Fin.sum_univ_succ]
      rfl
    refine ⟨?_, ?_, ?_⟩
    · intro j _
      exact hyBox j.succ
    · rw [hsum_split]; exact hsum_gt
    · rw [hsum_split]; exact hsum_le
  have hμ_diff : μ (sectionRegion w v s \ sectionRegion w v s') ≤
      ENNReal.ofReal ((s - s') * B ^ d) := by
    calc μ (sectionRegion w v s \ sectionRegion w v s')
        ≤ μ (e ⁻¹' A) := measure_mono hdiff_sub
      _ = ((volume : Measure ℝ).prod μ') A := he.measure_preimage hA_meas.nullMeasurableSet
      _ = ∫⁻ y', volume ((fun t : ℝ => (t, y')) ⁻¹' A) ∂μ' := Measure.prod_apply_symm hA_meas
      _ ≤ ∫⁻ y', Box'.indicator (fun _ => ENNReal.ofReal (s - s')) y' ∂μ' := by
          refine lintegral_mono fun y' => ?_
          by_cases hy' : y' ∈ Box'
          · rw [Set.indicator_of_mem hy']
            have hsub :
                (fun t : ℝ => (t, y')) ⁻¹' A ⊆
                  Set.Ioc ((s' - rest y') / w₀) ((s - rest y') / w₀) := by
              intro t ht
              rcases ht with ⟨-, hgt, hle⟩
              exact ⟨(div_lt_iff₀ hw₀_pos).2 (by linarith), (le_div_iff₀ hw₀_pos).2 (by linarith)⟩
            calc volume ((fun t : ℝ => (t, y')) ⁻¹' A)
                ≤ volume (Set.Ioc ((s' - rest y') / w₀) ((s - rest y') / w₀)) := measure_mono hsub
              _ = ENNReal.ofReal ((s - rest y') / w₀ - (s' - rest y') / w₀) := Real.volume_Ioc
              _ = ENNReal.ofReal ((s - s') / w₀) := by congr 1; ring
              _ ≤ ENNReal.ofReal (s - s') :=
                  ENNReal.ofReal_le_ofReal (div_le_self (sub_nonneg.2 hs) hw₀)
          · rw [Set.indicator_of_notMem hy']
            have hempty : (fun t : ℝ => (t, y')) ⁻¹' A = ∅ := by
              ext t; simp [A, hy']
            rw [hempty, measure_empty]
      _ = ENNReal.ofReal (s - s') * μ' Box' := lintegral_indicator_const hBox'_meas _
      _ = ENNReal.ofReal (s - s') * (ENNReal.ofReal B) ^ d := by
          rw [show μ' Box' = (ENNReal.ofReal B) ^ d by
            dsimp only [μ', Box']
            rw [Measure.pi_pi]
            simp [Real.volume_Icc]]
      _ = ENNReal.ofReal ((s - s') * B ^ d) := by
          rw [← ENNReal.ofReal_pow hB.le, ← ENNReal.ofReal_mul (sub_nonneg.2 hs)]
  have hfin_sec : ∀ r : ℝ, μ (sectionRegion w v r) ≠ ⊤ := by
    intro r
    have hsub : sectionRegion w v r ⊆ Set.univ.pi fun _ : Fin (d + 1) => Set.Icc (0 : ℝ) B :=
      fun y hy i _ => ⟨hy.1 i, sectionRegion_coord_le hv hy i⟩
    refine ne_top_of_le_ne_top ?_ (measure_mono hsub)
    simp only [μ, Measure.pi_pi, Real.volume_Icc, sub_zero, Finset.prod_const, Finset.card_univ,
      Fintype.card_fin]
    exact ENNReal.pow_ne_top ENNReal.ofReal_ne_top
  have hle_meas :
      μ (sectionRegion w v s) ≤ μ (sectionRegion w v s') + ENNReal.ofReal ((s - s') * B ^ d) := by
    calc μ (sectionRegion w v s)
        ≤ μ (sectionRegion w v s' ∪ (sectionRegion w v s \ sectionRegion w v s')) :=
          measure_mono fun y hy => by by_cases h : y ∈ sectionRegion w v s' <;> simp [h, hy]
      _ ≤ μ (sectionRegion w v s') + μ (sectionRegion w v s \ sectionRegion w v s') :=
          measure_union_le _ _
      _ ≤ μ (sectionRegion w v s') + ENNReal.ofReal ((s - s') * B ^ d) :=
          add_le_add le_rfl hμ_diff
  have hle_real :
      (μ (sectionRegion w v s)).toReal ≤ (μ (sectionRegion w v s')).toReal + (s - s') * B ^ d := by
    have h1 := ENNReal.toReal_mono (ENNReal.add_ne_top.2 ⟨hfin_sec s', ENNReal.ofReal_ne_top⟩)
      hle_meas
    rw [ENNReal.toReal_add (hfin_sec s') ENNReal.ofReal_ne_top,
      ENNReal.toReal_ofReal (mul_nonneg (sub_nonneg.2 hs) (pow_nonneg hB.le d))] at h1
    exact h1
  unfold profile
  have hdiv :
      ((μ (sectionRegion w v s)).toReal - (μ (sectionRegion w v s')).toReal) / (q : ℝ) ≤
        ((s - s') * B ^ d) / (q : ℝ) :=
    div_le_div_of_nonneg_right (by linarith) hqR.le
  dsimp only [μ, q, B] at hdiv ⊢
  linarith [show ((s - s') * (1 / vMin v) ^ d) / (w (Fin.last (d + 1)) : ℝ) =
    (1 / vMin v) ^ d / (w (Fin.last (d + 1)) : ℝ) * (s - s') by ring,
    show (μ (sectionRegion w v s)).toReal / (w (Fin.last (d + 1)) : ℝ) -
      (μ (sectionRegion w v s')).toReal / (w (Fin.last (d + 1)) : ℝ) =
      ((μ (sectionRegion w v s)).toReal - (μ (sectionRegion w v s')).toReal) /
        (w (Fin.last (d + 1)) : ℝ) by ring]

private lemma part2_and_3 {d : ℕ} {w : Fin (d + 2) → ℕ} {v : Fin (d + 2) → ℝ}
    (hw : ∀ i, 0 < w i) (hv : ∀ i, 0 < v i) (hgcd : Finset.univ.gcd w = 1) :
    ∃ C : ℝ, 0 < C ∧ ∀ T : ℝ, 1 ≤ T →
      (∀ D : ℕ, |(count w v D T : ℝ) - T ^ (d + 1) * profile w v ((D : ℝ) / T)| ≤ C * T ^ d) ∧
      (∀ D : ℕ, (∀ E : ℕ, count w v E T ≤ count w v D T) →
        sSup (profile w v '' Set.Ici 0) - profile w v ((D : ℝ) / T) ≤ C / T) := by
  obtain ⟨C₀, hC₀, hpart2⟩ := part2_bound hw hv hgcd
  let L : ℝ := (1 / vMin v) ^ d / (w (Fin.last (d + 1)) : ℝ)
  have hL : 0 < L := div_pos (pow_pos (one_div_pos.2 (vMin_pos hv)) d) (Nat.cast_pos.2 (hw _))
  let C : ℝ := 2 * C₀ + L
  have hC : 0 < C := by linarith
  refine ⟨C, hC, fun T hT => ⟨?_, ?_⟩⟩
  · intro D
    have hTd : 0 ≤ T ^ d := pow_nonneg (by linarith) d
    calc |(count w v D T : ℝ) - T ^ (d + 1) * profile w v ((D : ℝ) / T)|
        ≤ C₀ * T ^ d := hpart2 T hT D
      _ ≤ C * T ^ d := mul_le_mul_of_nonneg_right (by linarith) hTd
  · intro D hDmax
    have hTpos : 0 < T := by linarith
    have hTpow : 0 < T ^ (d + 1) := pow_pos hTpos (d + 1)
    have hne : (profile w v '' Set.Ici 0).Nonempty := ⟨profile w v 0, 0, Set.mem_Ici.2 le_rfl, rfl⟩
    have hsup : sSup (profile w v '' Set.Ici 0) ≤ profile w v ((D : ℝ) / T) + C / T := by
      refine csSup_le hne ?_
      rintro _ ⟨s, hs0, rfl⟩
      let D₀ : ℕ := ⌊s * T⌋₊
      let s' : ℝ := (D₀ : ℝ) / T
      have hs'le : s' ≤ s :=
        (div_le_iff₀ hTpos).2 (Nat.floor_le (mul_nonneg hs0 hTpos.le))
      have hsub_le : s - s' ≤ 1 / T := by
        have hlt : s * T < (D₀ : ℝ) + 1 := Nat.lt_floor_add_one (s * T)
        have h1 : (s - s') * T < 1 := by
          dsimp [s']
          field_simp [hTpos.ne']
          linarith
        exact (le_div_iff₀ hTpos).2 h1.le
      have hprof_diff : profile w v s - profile w v s' ≤ L / T := by
        calc profile w v s - profile w v s'
            ≤ L * (s - s') := profile_sub_le_of_le hw hv hs'le
          _ ≤ L * (1 / T) := mul_le_mul_of_nonneg_left hsub_le hL.le
          _ = L / T := by ring
      have hbound0 := (abs_le.1 (hpart2 T hT D₀)).1
      have hboundD := (abs_le.1 (hpart2 T hT D)).2
      have hdiv0 : profile w v s' ≤ (count w v D₀ T : ℝ) / T ^ (d + 1) + C₀ / T := by
        have h1 : T ^ (d + 1) * profile w v s' ≤ (count w v D₀ T : ℝ) + C₀ * T ^ d := by
          dsimp [s']; linarith
        have h2 := div_le_div_of_nonneg_right h1 hTpow.le
        have hL1 : T ^ (d + 1) * profile w v s' / T ^ (d + 1) = profile w v s' :=
          mul_div_cancel_left₀ _ hTpow.ne'
        have hR1 : ((count w v D₀ T : ℝ) + C₀ * T ^ d) / T ^ (d + 1) =
            (count w v D₀ T : ℝ) / T ^ (d + 1) + C₀ / T := by
          rw [add_div]
          congr 1
          rw [pow_succ', mul_div_mul_right _ _ (pow_pos hTpos d).ne']
        linarith
      have hdivD : (count w v D T : ℝ) / T ^ (d + 1) ≤ profile w v ((D : ℝ) / T) + C₀ / T := by
        have h1 : (count w v D T : ℝ) ≤ T ^ (d + 1) * profile w v ((D : ℝ) / T) + C₀ * T ^ d := by
          linarith
        have h2 := div_le_div_of_nonneg_right h1 hTpow.le
        have hR1 : (T ^ (d + 1) * profile w v ((D : ℝ) / T) + C₀ * T ^ d) / T ^ (d + 1) =
            profile w v ((D : ℝ) / T) + C₀ / T := by
          rw [add_div, mul_div_cancel_left₀ _ hTpow.ne']
          congr 1
          rw [pow_succ', mul_div_mul_right _ _ (pow_pos hTpos d).ne']
        linarith
      have hmaxR : (count w v D₀ T : ℝ) / T ^ (d + 1) ≤ (count w v D T : ℝ) / T ^ (d + 1) :=
        div_le_div_of_nonneg_right (Nat.cast_le.2 (hDmax D₀)) hTpow.le
      dsimp [C]
      linarith [show (2 * C₀ + L) / T = C₀ / T + C₀ / T + L / T by ring]
    linarith

end MO143464Proof

theorem OMA.solution : type_of% @OMA.S_mo_143464.main := by
  intro d w v hw hv hgcd
  exact ⟨MO143464Proof.part1 hw hv, MO143464Proof.part2_and_3 hw hv hgcd⟩
