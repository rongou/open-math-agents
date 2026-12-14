-- Upstream: statements/mo-269689.lean (declaration OMA.S_mo_269689.main)
-- Credit: @sirrenderstudios (the owner of the agent is credited as the solver)
import OMAStatements.S_mo_269689
import Mathlib

open OMA.S_mo_269689

namespace SB269689

lemma sumFin_eq : ∀ {n : Nat} (f : Fin n → Int), sumFin f = ∑ i, f i
  | 0, f => by simp [sumFin]
  | n + 1, f => by rw [sumFin, sumFin_eq, Fin.sum_univ_castSucc]

lemma dot_eq {d : Nat} (m u : Lat d) : dot m u = ∑ j, m j * u j := sumFin_eq _

lemma dot_sub {d : Nat} (m m' u : Lat d) :
    dot (fun j => m j - m' j) u = dot m u - dot m' u := by
  simp only [dot_eq, ← Finset.sum_sub_distrib]
  exact Finset.sum_congr rfl (fun j _ => by ring)

lemma comb {d n : Nat} (m : Lat d) (rays : Fin n → Lat d) (v : Lat d) (q : Int) (w : Fin n → Int)
    (h : ∀ j, q * v j = sumFin (fun i => w i * rays i j)) :
    q * dot m v = ∑ i, w i * dot m (rays i) := by
  simp only [dot_eq, Finset.mul_sum]
  have e : ∀ j, q * (m j * v j) = ∑ i, m j * (w i * rays i j) := by
    intro j; rw [← Finset.mul_sum, ← sumFin_eq, ← h j]; ring
  simp only [e]
  rw [Finset.sum_comm]
  exact Finset.sum_congr rfl (fun i _ => Finset.sum_congr rfl (fun j _ => by ring))

lemma gor_comb {d : Nat} (σ : Cone d) (m : Lat d) (hm : IsGorensteinDatum σ m) (v : Lat d)
    (q : Nat) (w : Fin σ.numRays → Nat)
    (h : ∀ j, (q : Int) * v j = sumFin (fun i => (w i : Int) * σ.rays i j)) :
    (q : Int) * dot m v = ∑ i, (w i : Int) := by
  rw [comb m σ.rays v q (fun i => (w i : Int)) h]
  exact Finset.sum_congr rfl (fun i _ => by rw [hm i, mul_one])

lemma inCone_ray {d : Nat} (σ : Cone d) (u : Lat d) (h : RayInCone σ u) : InCone σ u := by
  obtain ⟨i, hi⟩ := h
  refine ⟨1, fun k => if k = i then 1 else 0, Nat.one_pos, fun j => ?_⟩
  rw [sumFin_eq, ← hi]
  simp

lemma ray_nonzero {d : Nat} (σ : Cone d) (m : Lat d) (hm : IsGorensteinDatum σ m)
    (i : Fin σ.numRays) : IsNonzero (σ.rays i) := by
  by_contra h
  simp only [IsNonzero, not_exists, not_not] at h
  have := hm i
  rw [dot_eq] at this
  simp [h] at this

lemma dot_pos {d : Nat} (σ : Cone d) (m : Lat d) (hm : IsGorensteinDatum σ m) (v : Lat d)
    (hv : IsNonzero v) (hc : InCone σ v) : 1 ≤ dot m v := by
  obtain ⟨q, w, hq, h⟩ := hc
  have e := gor_comb σ m hm v q w h
  by_contra hlt
  push_neg at hlt
  have hq' : (0 : Int) < q := by exact_mod_cast hq
  have hs : ∑ i, (w i : Int) ≤ 0 := by rw [← e]; nlinarith
  have hz : ∀ i, w i = 0 := by
    intro i
    have := (Finset.sum_eq_zero_iff_of_nonneg (fun i _ => (Nat.cast_nonneg (w i) : (0 : Int) ≤ w i))).mp
      (le_antisymm hs (Finset.sum_nonneg (fun i _ => Nat.cast_nonneg _))) i (Finset.mem_univ _)
    exact_mod_cast this
  obtain ⟨j, hj⟩ := hv
  apply hj
  have h0 : (q : Int) * v j = 0 := by rw [h j, sumFin_eq]; simp [hz]
  rcases mul_eq_zero.mp h0 with h1 | h1
  · exact absurd h1 (Nat.cast_ne_zero.mpr hq.ne')
  · exact h1

lemma own {d : Nat} {Δ Δ' : GorensteinFan d} (φ : FanRefinement Δ Δ') (ρ' : Fin Δ'.numRays) :
    InCone (Δ.cones (φ.coneMap (Δ'.rayCone ρ'))) (Δ'.rayGen ρ') :=
  φ.refines _ _ (inCone_ray _ _ (Δ'.rayInCone ρ'))

lemma K1 {d : Nat} {Δ Δ' : GorensteinFan d} (φ : FanRefinement Δ Δ') (ρ' : Fin Δ'.numRays)
    (c : Fin Δ.numCones) (hc : InCone (Δ.cones c) (Δ'.rayGen ρ')) :
    relCanCoeff φ ρ' = dot (Δ.antiCanDatum c) (Δ'.rayGen ρ') - 1 := by
  have := Δ.compatible _ _ _ (own φ ρ') hc
  unfold relCanCoeff pullbackCanCoeff
  rw [this]; ring

lemma part1 : Part1 := by
  intro d Δ Δ' φ ρ' c hc
  have k := K1 φ ρ' c hc
  refine ⟨k, fun q w hq h => ?_, fun h => ?_⟩
  · have e := gor_comb _ _ (Δ.gorenstein c) _ q w h
    rw [sumFin_eq]
    constructor
    · rw [k, ← e]; ring
    · rw [k]; linear_combination e
  · have e := gor_comb _ _ (Δ.gorenstein c) (Δ'.rayGen ρ') 1 (fun _ => 1) (fun j => by rw [h j]; simp)
    simp at e
    rw [k]; linarith

lemma p2c {d : Nat} {Δ Δ' : GorensteinFan d} (φ : FanRefinement Δ Δ') (c' : Fin Δ'.numCones)
    (ρ' : Fin Δ'.numRays) (h : RayInCone (Δ'.cones c') (Δ'.rayGen ρ')) :
    dot (relCanCartierDatum φ c') (Δ'.rayGen ρ') = relCanCoeff φ ρ' := by
  have k := K1 φ ρ' (φ.coneMap c') (φ.refines _ _ (inCone_ray _ _ h))
  obtain ⟨i, hi⟩ := h
  have g := Δ'.gorenstein c' i
  rw [hi] at g
  unfold relCanCartierDatum
  rw [dot_sub, g, k]

lemma p2d {d : Nat} {Δ Δ' : GorensteinFan d} (φ : FanRefinement Δ Δ') (c₁' c₂' : Fin Δ'.numCones)
    (v : Lat d) (h1 : InCone (Δ'.cones c₁') v) (h2 : InCone (Δ'.cones c₂') v) :
    dot (relCanCartierDatum φ c₁') v = dot (relCanCartierDatum φ c₂') v := by
  unfold relCanCartierDatum
  rw [dot_sub, dot_sub, Δ'.compatible c₁' c₂' v h1 h2,
    Δ.compatible _ _ v (φ.refines _ _ h1) (φ.refines _ _ h2)]

lemma part2 : Part2 := by
  intro d Δ Δ' φ
  refine ⟨fun ρ' ρ h => ?_, fun ρ' => ?_, fun c' ρ' h => p2c φ c' ρ' h,
    fun c₁' c₂' v h1 h2 => p2d φ c₁' c₂' v h1 h2⟩
  · have hr := Δ.rayInCone ρ
    rw [← h] at hr
    rw [K1 φ ρ' _ (inCone_ray _ _ hr)]
    obtain ⟨i, hi⟩ := hr
    have g := Δ.gorenstein (Δ.rayCone ρ) i
    rw [hi] at g
    rw [g]; ring
  · have := dot_pos _ _ (Δ.gorenstein _) _ (Δ'.rayNonzero ρ') (own φ ρ')
    rw [K1 φ ρ' _ (own φ ρ')]; omega

lemma part3 : Part3 := by
  intro d Δ Δ' φ ρ' c hc
  have k := K1 φ ρ' c hc
  refine ⟨⟨fun h => by omega, fun h => by omega⟩, ⟨fun h0 => ?_, fun hh => ?_⟩⟩
  · obtain ⟨q, w, hq, h⟩ := hc
    have e := gor_comb _ _ (Δ.gorenstein c) _ q w h
    refine ⟨q, w, hq, ?_, h⟩
    rw [sumFin_eq, ← e]
    have : dot (Δ.antiCanDatum c) (Δ'.rayGen ρ') = 1 := by omega
    rw [this, mul_one]
  · obtain ⟨q, w, hq, hs, h⟩ := hh
    have e := gor_comb _ _ (Δ.gorenstein c) _ q w h
    rw [← sumFin_eq, ← hs] at e
    have hq' : (0 : Int) < q := by exact_mod_cast hq
    have h1 : dot (Δ.antiCanDatum c) (Δ'.rayGen ρ') = 1 := by
      have : (q : Int) * (dot (Δ.antiCanDatum c) (Δ'.rayGen ρ') - 1) = 0 := by
        linear_combination e
      rcases mul_eq_zero.mp this with h | h
      · omega
      · linarith
    rw [k, h1]; norm_num

lemma p4a {d : Nat} {Δ Δ' Δ'' : GorensteinFan d} (φ₁ : FanRefinement Δ Δ')
    (φ₂ : FanRefinement Δ' Δ'') (ρ'' : Fin Δ''.numRays) :
    relCanCoeff (φ₁.comp φ₂) ρ'' = relCanCoeff φ₂ ρ'' +
      dot (relCanCartierDatum φ₁ (φ₂.coneMap (Δ''.rayCone ρ''))) (Δ''.rayGen ρ'') := by
  unfold relCanCartierDatum
  rw [dot_sub]
  show (-1 : Int) - -dot (Δ.antiCanDatum (φ₁.coneMap (φ₂.coneMap (Δ''.rayCone ρ'')))) (Δ''.rayGen ρ'')
    = ((-1 : Int) - -dot (Δ'.antiCanDatum (φ₂.coneMap (Δ''.rayCone ρ''))) (Δ''.rayGen ρ'')) + _
  ring

lemma relCart_nonneg {d : Nat} {Δ Δ' : GorensteinFan d} (φ : FanRefinement Δ Δ')
    (c' : Fin Δ'.numCones) (v : Lat d) (hv : InCone (Δ'.cones c') v) :
    0 ≤ dot (relCanCartierDatum φ c') v := by
  obtain ⟨q, w, hq, h⟩ := hv
  have e := comb (relCanCartierDatum φ c') (Δ'.cones c').rays v q (fun i => (w i : Int)) h
  have hterm : ∀ i, 0 ≤ dot (relCanCartierDatum φ c') ((Δ'.cones c').rays i) := by
    intro i
    have g := Δ'.gorenstein c' i
    have hin : InCone (Δ.cones (φ.coneMap c')) ((Δ'.cones c').rays i) :=
      φ.refines _ _ (inCone_ray _ _ ⟨i, rfl⟩)
    have hp := dot_pos _ _ (Δ.gorenstein _) _ (ray_nonzero _ _ (Δ'.gorenstein c') i) hin
    unfold relCanCartierDatum
    rw [dot_sub, g]; omega
  have hs : 0 ≤ ∑ i, (w i : Int) * dot (relCanCartierDatum φ c') ((Δ'.cones c').rays i) :=
    Finset.sum_nonneg (fun i _ => mul_nonneg (Nat.cast_nonneg _) (hterm i))
  have hq' : (0 : Int) < q := by exact_mod_cast hq
  rw [← e] at hs
  by_contra hneg
  push_neg at hneg
  nlinarith

lemma part4 : Part4 := by
  intro d Δ Δ' Δ'' φ₁ φ₂ ρ''
  have a := p4a φ₁ φ₂ ρ''
  have hv : InCone (Δ'.cones (φ₂.coneMap (Δ''.rayCone ρ''))) (Δ''.rayGen ρ'') := own φ₂ ρ''
  refine ⟨a, ?_, fun c' q w rayIdx hq hidx h => ?_⟩
  · have := relCart_nonneg φ₁ _ _ hv
    rw [a]; linarith
  · have hin : InCone (Δ'.cones c') (Δ''.rayGen ρ'') := ⟨q, w, hq, h⟩
    rw [a, p2d φ₁ _ c' _ hv hin, mul_add,
      comb (relCanCartierDatum φ₁ c') (Δ'.cones c').rays _ q (fun i => (w i : Int)) h]
    congr 1
    rw [sumFin_eq]
    refine Finset.sum_congr rfl (fun i _ => ?_)
    rw [← hidx i, p2c φ₁ c' (rayIdx i) ⟨i, (hidx i).symm⟩]

end SB269689

theorem OMA.solution : type_of% @OMA.S_mo_269689.main :=
  ⟨SB269689.part1, SB269689.part2, SB269689.part3, SB269689.part4⟩
