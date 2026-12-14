import OMAStatements.S_mo_327425
import Mathlib.RingTheory.Nullstellensatz
import Mathlib.Data.Fin.Tuple.NatAntidiagonal
import Mathlib.Algebra.MvPolynomial.Nilpotent
import Mathlib.Algebra.MvPolynomial.NoZeroDivisors

namespace MO327425

open MvPolynomial

noncomputable section

def deg (m : Fin 2 →₀ ℕ) : ℕ := m.sum fun _ e => e

theorem deg_eq (m : Fin 2 →₀ ℕ) : deg m = ∑ i, m i := by
  rw [deg, Finsupp.sum_fintype _ _ (fun _ => rfl)]

def mono (D : ℕ) : Finset (Fin 2 →₀ ℕ) :=
  (Finset.range D).biUnion fun n =>
    (Finset.Nat.antidiagonalTuple 2 n).map Finsupp.equivFunOnFinite.symm.toEmbedding

theorem mem_mono {D : ℕ} {m : Fin 2 →₀ ℕ} : m ∈ mono D ↔ deg m < D := by
  simp only [mono, Finset.mem_biUnion, Finset.mem_range, Finset.mem_map,
    Finset.Nat.mem_antidiagonalTuple, Equiv.coe_toEmbedding]
  constructor
  · rintro ⟨n, hn, x, hx, rfl⟩
    rw [deg_eq]
    simpa [Finsupp.coe_equivFunOnFinite_symm, hx] using hn
  · intro h
    refine ⟨deg m, h, ⇑m, (deg_eq m).symm, ?_⟩
    exact Finsupp.equivFunOnFinite.symm_apply_apply m

abbrev Idx (D : ℕ) := Bool × (mono D)

def G (D : ℕ) (b : Bool) : MvPolynomial (Fin 2) (MvPolynomial (Idx D) ℤ) :=
  ∑ s : mono D, monomial (s : Fin 2 →₀ ℕ) (X (b, s))

def Φ (f : MvPolynomial (Fin 2) ℤ) :
    MvPolynomial (Fin 2) (MvPolynomial (Idx f.totalDegree) ℤ) :=
  G f.totalDegree false * G f.totalDegree true - map C f

def I (f : MvPolynomial (Fin 2) ℤ) : Ideal (MvPolynomial (Idx f.totalDegree) ℤ) :=
  Ideal.span (Set.range fun m => coeff m (Φ f))

def ψ {D : ℕ} {K : Type*} [CommRing K] (z : Idx D → K) : MvPolynomial (Idx D) ℤ →+* K :=
  eval₂Hom (Int.castRingHom K) z

theorem map_G {D : ℕ} {K : Type*} [CommRing K] (z : Idx D → K) (b : Bool) :
    map (ψ z) (G D b) = ∑ s : mono D, monomial (s : Fin 2 →₀ ℕ) (z (b, s)) := by
  simp [G, ψ, map_monomial]

theorem map_mapC {D : ℕ} {K : Type*} [CommRing K] (z : Idx D → K) (f : MvPolynomial (Fin 2) ℤ) :
    map (ψ z) (map C f) = map (Int.castRingHom K) f := by
  have h : (ψ z).comp (C : ℤ →+* MvPolynomial (Idx D) ℤ) = Int.castRingHom K :=
    RingHom.ext_int _ _
  rw [MvPolynomial.map_map, h]

theorem zero_iff {K : Type*} [CommRing K] (f : MvPolynomial (Fin 2) ℤ)
    (z : Idx f.totalDegree → K) :
    (∀ m, ψ z (coeff m (Φ f)) = 0) ↔
      map (ψ z) (G f.totalDegree false) * map (ψ z) (G f.totalDegree true) =
        map (Int.castRingHom K) f := by
  have hΦ : map (ψ z) (Φ f) = map (ψ z) (G f.totalDegree false) *
      map (ψ z) (G f.totalDegree true) - map (Int.castRingHom K) f := by
    rw [Φ, map_sub, map_mul, map_mapC]
  constructor
  · intro h
    have h0 : map (ψ z) (Φ f) = 0 := by
      ext m
      rw [coeff_map, h, coeff_zero]
    rwa [hΦ, sub_eq_zero] at h0
  · intro h m
    rw [← coeff_map, hΦ, h, sub_self, coeff_zero]

theorem deg_sum {D : ℕ} (hD : 0 < D) {K : Type*} [CommRing K] (w : mono D → K) :
    totalDegree (∑ s : mono D, monomial (s : Fin 2 →₀ ℕ) (w s)) < D := by
  refine (totalDegree_finsetSum _ _).trans_lt ?_
  rw [Finset.sup_lt_iff (by simpa using hD)]
  intro s _
  exact (totalDegree_monomial_le _ _).trans_lt (mem_mono.mp s.2)

theorem recon {D : ℕ} {K : Type*} [CommRing K] (a : MvPolynomial (Fin 2) K)
    (ha : totalDegree a < D) :
    ∑ s : mono D, monomial (s : Fin 2 →₀ ℕ) (coeff (s : Fin 2 →₀ ℕ) a) = a := by
  conv_rhs => rw [as_sum a]
  rw [Finset.sum_coe_sort (mono D) (fun v => monomial v (coeff v a))]
  refine (Finset.sum_subset ?_ ?_).symm
  · intro v hv
    rw [mem_mono]
    exact (le_totalDegree hv).trans_lt ha
  · intro v _ hv
    rw [mem_support_iff, not_not] at hv
    rw [hv, monomial_zero]

theorem factor_to_zero {K : Type*} [CommRing K] (f : MvPolynomial (Fin 2) ℤ)
    (a b : MvPolynomial (Fin 2) K) (ha : totalDegree a < f.totalDegree)
    (hb : totalDegree b < f.totalDegree) (hab : a * b = map (Int.castRingHom K) f) :
    ∃ z : Idx f.totalDegree → K, ∀ m, ψ z (coeff m (Φ f)) = 0 := by
  refine ⟨fun p => if p.1 then coeff (p.2 : Fin 2 →₀ ℕ) b else coeff (p.2 : Fin 2 →₀ ℕ) a, ?_⟩
  rw [zero_iff, map_G, map_G]
  simp only [Bool.false_eq_true, if_false, if_true]
  rw [recon a ha, recon b hb, hab]

theorem zero_to_factor {K : Type*} [CommRing K] (f : MvPolynomial (Fin 2) ℤ)
    (hD : 0 < f.totalDegree) (z : Idx f.totalDegree → K)
    (hz : ∀ m, ψ z (coeff m (Φ f)) = 0) :
    ∃ a b : MvPolynomial (Fin 2) K, totalDegree a < f.totalDegree ∧
      totalDegree b < f.totalDegree ∧ a * b = map (Int.castRingHom K) f := by
  refine ⟨map (ψ z) (G f.totalDegree false), map (ψ z) (G f.totalDegree true), ?_, ?_,
    (zero_iff f z).mp hz⟩
  · rw [map_G]
    exact deg_sum hD _
  · rw [map_G]
    exact deg_sum hD _

theorem exists_top (f : MvPolynomial (Fin 2) ℤ) (hD : 0 < f.totalDegree) :
    ∃ m0 ∈ f.support, deg m0 = f.totalDegree := by
  have hne : f.support.Nonempty := by
    rw [Finset.nonempty_iff_ne_empty]
    intro h
    rw [totalDegree, h, Finset.sup_empty] at hD
    exact lt_irrefl _ hD
  obtain ⟨m0, hm0, he⟩ := Finset.exists_mem_eq_sup f.support hne (fun s => s.sum fun _ e => e)
  exact ⟨m0, hm0, by rw [deg, totalDegree, he]⟩

theorem totalDegree_mapK {K : Type*} [CommRing K] (f : MvPolynomial (Fin 2) ℤ)
    (m0 : Fin 2 →₀ ℕ) (hm0 : deg m0 = f.totalDegree)
    (hc : ((coeff m0 f : ℤ) : K) ≠ 0) :
    totalDegree (map (Int.castRingHom K) f) = f.totalDegree := by
  apply le_antisymm
  · unfold totalDegree
    exact Finset.sup_mono (support_map_subset _ _)
  · have hmem : m0 ∈ (map (Int.castRingHom K) f).support := by
      rw [mem_support_iff, coeff_map]
      simpa using hc
    have := le_totalDegree hmem
    rw [← hm0]
    exact this

theorem pos_deg_of_not_unit {K : Type*} [Field K] (a : MvPolynomial (Fin 2) K)
    (ha : a ≠ 0) (hu : ¬ IsUnit a) : 0 < totalDegree a := by
  rw [Nat.pos_iff_ne_zero]
  intro h0
  apply hu
  rw [isUnit_iff_totalDegree_of_isReduced]
  refine ⟨?_, h0⟩
  rw [isUnit_iff_ne_zero]
  intro hc
  apply ha
  rw [totalDegree_eq_zero_iff_eq_C.mp h0, hc, C_0]

theorem reducible_factor {K : Type*} [Field K] (f : MvPolynomial (Fin 2) ℤ)
    (hD : 0 < f.totalDegree) (hdeg : totalDegree (map (Int.castRingHom K) f) = f.totalDegree)
    (hred : ¬ Irreducible (map (Int.castRingHom K) f)) :
    ∃ a b : MvPolynomial (Fin 2) K, totalDegree a < f.totalDegree ∧
      totalDegree b < f.totalDegree ∧ a * b = map (Int.castRingHom K) f := by
  set F := map (Int.castRingHom K) f with hF
  have hF0 : F ≠ 0 := by
    intro h
    rw [h, totalDegree_zero] at hdeg
    omega
  have hFu : ¬ IsUnit F := by
    intro hu
    have := (isUnit_iff_totalDegree_of_isReduced.mp hu).2
    omega
  have hex : ∃ a b, F = a * b ∧ ¬ IsUnit a ∧ ¬ IsUnit b := by
    by_contra hcon
    apply hred
    refine irreducible_iff.mpr ⟨hFu, fun a b hab => ?_⟩
    by_contra hab'
    exact hcon ⟨a, b, hab, (not_or.mp hab').1, (not_or.mp hab').2⟩
  obtain ⟨a, b, hab, ha, hb⟩ := hex
  have ha0 : a ≠ 0 := by
    rintro rfl
    rw [zero_mul] at hab
    exact hF0 hab
  have hb0 : b ≠ 0 := by
    rintro rfl
    rw [mul_zero] at hab
    exact hF0 hab
  have h1 := pos_deg_of_not_unit a ha0 ha
  have h2 := pos_deg_of_not_unit b hb0 hb
  have hsum : totalDegree a + totalDegree b = f.totalDegree := by
    rw [← totalDegree_mul_of_isDomain ha0 hb0, ← hab, hdeg]
  exact ⟨a, b, by omega, by omega, hab.symm⟩

theorem no_zero_closure (f : MvPolynomial (Fin 2) ℤ) (hD : 0 < f.totalDegree)
    (hdeg : totalDegree (map (Int.castRingHom (AlgebraicClosure ℚ)) f) = f.totalDegree)
    (hirr : Irreducible (map (Int.castRingHom (AlgebraicClosure ℚ)) f))
    (z : Idx f.totalDegree → AlgebraicClosure ℚ) :
    ¬ ∀ m, ψ z (coeff m (Φ f)) = 0 := by
  intro hz
  obtain ⟨a, b, ha, hb, hab⟩ := zero_to_factor f hD z hz
  have hF0 : map (Int.castRingHom (AlgebraicClosure ℚ)) f ≠ 0 := by
    intro h
    rw [h, totalDegree_zero] at hdeg
    omega
  have ha0 : a ≠ 0 := by
    rintro rfl
    rw [zero_mul] at hab
    exact hF0 hab.symm
  have hb0 : b ≠ 0 := by
    rintro rfl
    rw [mul_zero] at hab
    exact hF0 hab.symm
  have hsum : totalDegree a + totalDegree b = f.totalDegree := by
    rw [← totalDegree_mul_of_isDomain ha0 hb0, hab, hdeg]
  rcases hirr.isUnit_or_isUnit hab.symm with hu | hu
  · have := (isUnit_iff_totalDegree_of_isReduced.mp hu).2
    omega
  · have := (isUnit_iff_totalDegree_of_isReduced.mp hu).2
    omega

theorem exists_int_mul {σ : Type*} (a : MvPolynomial σ ℚ) :
    ∃ M : ℕ, 0 < M ∧ ∃ b : MvPolynomial σ ℤ,
      map (Int.castRingHom ℚ) b = (M : MvPolynomial σ ℚ) * a := by
  induction a using MvPolynomial.induction_on with
  | C q =>
    refine ⟨q.den, q.den_pos, C q.num, ?_⟩
    rw [map_C, ← map_natCast (C : ℚ →+* MvPolynomial σ ℚ) q.den, ← C_mul, Rat.den_mul_eq_num]
    rfl
  | add p q hp hq =>
    obtain ⟨M1, hM1, b1, hb1⟩ := hp
    obtain ⟨M2, hM2, b2, hb2⟩ := hq
    refine ⟨M1 * M2, Nat.mul_pos hM1 hM2,
      (M2 : MvPolynomial σ ℤ) * b1 + (M1 : MvPolynomial σ ℤ) * b2, ?_⟩
    rw [map_add, map_mul, map_mul, map_natCast, map_natCast, hb1, hb2]
    push_cast
    ring
  | mul_X p n hp =>
    obtain ⟨M, hM, b, hb⟩ := hp
    refine ⟨M, hM, b * X n, ?_⟩
    rw [map_mul, map_X, hb, mul_assoc]

theorem clear_denom {σ : Type*} (J : Ideal (MvPolynomial σ ℤ)) (x : MvPolynomial σ ℚ)
    (hx : x ∈ Ideal.map (MvPolynomial.map (Int.castRingHom ℚ)) J) :
    ∃ N : ℕ, 0 < N ∧ ∃ y ∈ J,
      MvPolynomial.map (Int.castRingHom ℚ) y = (N : MvPolynomial σ ℚ) * x := by
  have hx' : x ∈ Submodule.span (MvPolynomial σ ℚ)
      (⇑(MvPolynomial.map (Int.castRingHom ℚ) : MvPolynomial σ ℤ →+* MvPolynomial σ ℚ) '' ↑J) :=
    hx
  clear hx
  induction hx' using Submodule.span_induction with
  | mem w hw =>
    obtain ⟨y, hy, rfl⟩ := hw
    exact ⟨1, one_pos, y, hy, by rw [Nat.cast_one, one_mul]⟩
  | zero =>
    exact ⟨1, one_pos, 0, J.zero_mem, by rw [map_zero, mul_zero]⟩
  | add u v _ _ hu hv =>
    obtain ⟨N1, hN1, y1, hy1, e1⟩ := hu
    obtain ⟨N2, hN2, y2, hy2, e2⟩ := hv
    refine ⟨N1 * N2, Nat.mul_pos hN1 hN2,
      (N2 : MvPolynomial σ ℤ) * y1 + (N1 : MvPolynomial σ ℤ) * y2,
      J.add_mem (J.mul_mem_left _ hy1) (J.mul_mem_left _ hy2), ?_⟩
    rw [map_add, map_mul, map_mul, map_natCast, map_natCast, e1, e2]
    push_cast
    ring
  | smul a u _ hu =>
    obtain ⟨N, hN, y, hy, e⟩ := hu
    obtain ⟨M, hM, b, hb⟩ := exists_int_mul a
    refine ⟨M * N, Nat.mul_pos hM hN, b * y, J.mul_mem_left _ hy, ?_⟩
    rw [map_mul, hb, e, smul_eq_mul]
    push_cast
    ring

theorem exists_N (f : MvPolynomial (Fin 2) ℤ) (hD : 0 < f.totalDegree)
    (hdeg : totalDegree (map (Int.castRingHom (AlgebraicClosure ℚ)) f) = f.totalDegree)
    (hirr : Irreducible (map (Int.castRingHom (AlgebraicClosure ℚ)) f)) :
    ∃ N : ℕ, 0 < N ∧ (N : MvPolynomial (Idx f.totalDegree) ℤ) ∈ I f := by
  set φ : MvPolynomial (Idx f.totalDegree) ℤ →+* MvPolynomial (Idx f.totalDegree) ℚ :=
    MvPolynomial.map (Int.castRingHom ℚ) with hφ
  have hzl : zeroLocus (AlgebraicClosure ℚ) (Ideal.map φ (I f)) = ∅ := by
    ext x
    simp only [Set.mem_empty_iff_false, iff_false]
    intro hx
    rw [mem_zeroLocus_iff] at hx
    apply no_zero_closure f hD hdeg hirr x
    intro m
    have h1 := hx (φ (coeff m (Φ f)))
      (Ideal.mem_map_of_mem φ (Ideal.subset_span ⟨m, rfl⟩))
    rw [hφ, aeval_def, eval₂_map] at h1
    have hcomp : (algebraMap ℚ (AlgebraicClosure ℚ)).comp (Int.castRingHom ℚ) =
        Int.castRingHom (AlgebraicClosure ℚ) := RingHom.ext_int _ _
    rw [hcomp] at h1
    exact h1
  have hrad := vanishingIdeal_zeroLocus_eq_radical (K := AlgebraicClosure ℚ) (Ideal.map φ (I f))
  rw [hzl, vanishingIdeal_empty] at hrad
  have htop : Ideal.map φ (I f) = ⊤ := Ideal.radical_eq_top.mp hrad.symm
  have h1 : (1 : MvPolynomial (Idx f.totalDegree) ℚ) ∈ Ideal.map φ (I f) := by
    rw [htop]
    exact Submodule.mem_top
  obtain ⟨N, hN, y, hy, e⟩ := clear_denom (I f) 1 h1
  refine ⟨N, hN, ?_⟩
  have hinj : Function.Injective φ := MvPolynomial.map_injective _ Int.cast_injective
  have hyN : y = (N : MvPolynomial (Idx f.totalDegree) ℤ) := by
    apply hinj
    rw [e, mul_one, map_natCast]
  rw [← hyN]
  exact hy

theorem main_aux : type_of% @OMA.S_mo_327425.main := by
  intro f hD hirr
  obtain ⟨m0, hm0, hdm0⟩ := exists_top f hD
  have hc : coeff m0 f ≠ 0 := mem_support_iff.mp hm0
  have hdegQ : totalDegree (map (Int.castRingHom (AlgebraicClosure ℚ)) f) = f.totalDegree :=
    totalDegree_mapK f m0 hdm0 (by exact_mod_cast hc)
  obtain ⟨N, hN, hNI⟩ := exists_N f hD hdegQ hirr
  set B : ℕ := N * (coeff m0 f).natAbs with hB
  have hB0 : B ≠ 0 := Nat.mul_ne_zero hN.ne' (Int.natAbs_ne_zero.mpr hc)
  refine (Nat.divisors B).finite_toSet.subset ?_
  rintro p ⟨hp, hnot⟩
  rw [Finset.mem_coe, Nat.mem_divisors]
  refine ⟨?_, hB0⟩
  by_contra hpB
  have hpN : ¬ p ∣ N := fun h => hpB (Dvd.dvd.mul_right h _)
  have hpc : ¬ (p : ℤ) ∣ coeff m0 f := by
    intro h
    exact hpB (Dvd.dvd.mul_left (Int.natCast_dvd.mp h) _)
  unfold OMA.S_mo_327425.IsGeomIrreducibleMod at hnot
  have hcK : ((coeff m0 f : ℤ) : AlgebraicClosure (ZMod p)) ≠ 0 := by
    rw [Ne, CharP.intCast_eq_zero_iff (AlgebraicClosure (ZMod p)) p]
    exact hpc
  have hdegK := totalDegree_mapK (K := AlgebraicClosure (ZMod p)) f m0 hdm0 hcK
  obtain ⟨a, b, ha, hb, hab⟩ := reducible_factor f hD hdegK hnot
  obtain ⟨z, hz⟩ := factor_to_zero f a b ha hb hab
  have hker : I f ≤ RingHom.ker (ψ z) := by
    rw [I, Ideal.span_le]
    rintro e ⟨m, rfl⟩
    exact hz m
  have h0 : ψ z (N : MvPolynomial (Idx f.totalDegree) ℤ) = 0 := hker hNI
  rw [map_natCast, CharP.cast_eq_zero_iff (AlgebraicClosure (ZMod p)) p] at h0
  exact hpN h0

end

end MO327425

theorem OMA.solution : type_of% @OMA.S_mo_327425.main := MO327425.main_aux
