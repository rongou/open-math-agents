import OMAStatements.S_mo_264186

open OMA.S_mo_264186
open Finset Filter Topology

namespace OMA.P_mo_264186

variable {n : ℕ} {A : Cartan n} {d : ∀ i, A i i = 2}

def W := weylGroup A d

def r (i : Fin n) : weylGroup A d :=
  ⟨reflection A d i, Subgroup.subset_closure ⟨i, rfl⟩⟩

lemma refl_eval (i j : Fin n) (x : RootLattice n) :
    (r (A := A) (d := d) i).val x j =
      x j - if i = j then pairing A i x else 0 := by
  change reflectionMap A i x j = _
  simp [reflectionMap, Pi.single_apply, eq_comm]

lemma pair_eval (i : Fin n) (x : RootLattice n) :
    pairing A i x = ∑ j, A i j * x j := by
  simp [pairing, LinearMap.sum_apply]

lemma orbit_positive (off : ∀ i j, i ≠ j → A i j ≤ 0)
    (conn : (diagram A).Connected) {x : RootLattice n} (hx : x ≠ 0)
    (hn : ∀ w : weylGroup A d, ∀ i, 0 ≤ w.val x i) (i : Fin n) :
    ∃ w : weylGroup A d, 0 < w.val x i := by
  by_contra h
  push_neg at h
  have step : ∀ u v, (diagram A).Adj u v →
      (∀ w : weylGroup A d, w.val x u = 0) →
      ∀ w : weylGroup A d, w.val x v = 0 := by
    intro u v e hu w
    have h1 := hu (r u * w)
    change (r (A := A) (d := d) u).val (w.val x) u = 0 at h1
    rw [refl_eval, if_pos rfl, hu w, zero_sub, neg_eq_zero, pair_eval] at h1
    have hh : ∀ j ∈ univ, A u j * w.val x j ≤ 0 := by
      intro j _
      by_cases he : u = j
      · simp [← he, hu w]
      · exact mul_nonpos_of_nonpos_of_nonneg (off u j he) (hn w j)
    have hv := single_le_sum (f := fun j => -(A u j * w.val x j))
      (fun j hj => neg_nonneg.mpr (hh j hj)) (mem_univ v)
    rw [sum_neg_distrib, h1, neg_zero] at hv
    have := hh v (mem_univ v)
    have hz : A u v * w.val x v = 0 := by omega
    exact (mul_eq_zero.mp hz).resolve_left e.2.1
  have hi : ∀ w : weylGroup A d, w.val x i = 0 :=
    fun w => le_antisymm (h w) (hn w i)
  apply hx
  ext j
  have reach := (SimpleGraph.reachable_iff_reflTransGen i j).mp (conn i j)
  have hj : ∀ w : weylGroup A d, w.val x j = 0 := by
    induction reach with
    | refl => exact hi
    | tail _ e ih => exact step _ _ e ih
  exact hj 1

lemma seed (off : ∀ i j, i ≠ j → A i j ≤ 0)
    (conn : (diagram A).Connected) {x : RootLattice n} (hx : x ≠ 0)
    (hn : ∀ w : weylGroup A d, ∀ i, 0 ≤ w.val x i) :
    ∃ s : RootLattice n, ∀ w : weylGroup A d, ∀ i, 0 < w.val s i := by
  classical
  let O := Set.range (fun w : weylGroup A d => w.val x)
  obtain ⟨F, hF, hspan⟩ :=
    (Submodule.fg_span_iff_fg_span_finset_subset (R := ℤ) O).mp
      (IsNoetherian.noetherian (Submodule.span ℤ O))
  refine ⟨∑ z ∈ F, z, fun w i => ?_⟩
  rw [map_sum, Finset.sum_apply]
  have hnn : ∀ z ∈ F, 0 ≤ w.val z i := by
    intro z hz
    obtain ⟨v, rfl⟩ := hF hz
    exact hn (w * v) i
  by_contra! h
  have hzero : ∀ z ∈ F, w.val z i = 0 := by
    apply (Finset.sum_eq_zero_iff_of_nonneg hnn).mp
    exact le_antisymm h (sum_nonneg hnn)
  obtain ⟨v, hv⟩ := orbit_positive off conn hx hn i
  have hm : (w⁻¹ * v).val x ∈ Submodule.span ℤ (↑F : Set (RootLattice n)) := by
    rw [← hspan]
    exact Submodule.subset_span ⟨w⁻¹ * v, rfl⟩
  have hspanzero (q : RootLattice n) (hq : q ∈ Submodule.span ℤ (↑F : Set (RootLattice n))) : w.val q i = 0 := by
    induction hq using Submodule.span_induction with
    | mem z hz => exact hzero z hz
    | zero => simp
    | add a b _ _ ha hb => simp [map_add, Pi.add_apply, ha, hb]
    | smul c a _ ha =>
      rw [map_smul]
      change c * w.val a i = 0
      simp [ha]
  have he : w * (w⁻¹ * v) = v := by group
  have : v.val x i = 0 := by
    rw [← he]
    exact hspanzero _ hm
  omega

lemma full_root (conn : (diagram A).Connected) {z : RootLattice n}
    (hz : ∀ w : weylGroup A d, ∀ i, 0 < w.val z i) :
    z ∈ positiveImaginary A d := by
  classical
  let H (w : weylGroup A d) := (∑ i, w.val z i).toNat
  have hex : ∃ k : ℕ, ∃ w, H w = k := ⟨H 1, 1, rfl⟩
  obtain ⟨w, hw⟩ := Nat.find_spec hex
  have hmin (v : weylGroup A d) : H w ≤ H v := by
    rw [hw]
    exact Nat.find_min' hex ⟨v, rfl⟩
  have hn : ∀ v : weylGroup A d, 0 ≤ ∑ i, v.val z i :=
    fun v => sum_nonneg fun i _ => (hz v i).le
  refine ⟨?_, fun v i => (hz v i).le, w, ?_, fun i => ?_⟩
  · obtain ⟨i⟩ := conn.nonempty
    intro he
    simpa [he] using hz 1 i
  · have he : {i | w.val z i ≠ 0} = Set.univ := by
      ext i
      simp [(hz w i).ne']
    rw [he]
    exact ((diagram A).induceUnivIso.connected_iff).mpr conn
  · have h := hmin (r i * w)
    change (∑ j, w.val z j).toNat ≤ (∑ j, (r (A := A) (d := d) i).val (w.val z) j).toNat at h
    have hnv := hn (r i * w)
    change 0 ≤ ∑ j, (r (A := A) (d := d) i).val (w.val z) j at hnv
    have hh : (∑ j, w.val z j) ≤ ∑ j, (r (A := A) (d := d) i).val (w.val z) j := by
      omega
    simp only [refl_eval, sum_sub_distrib, sum_ite_eq, mem_univ, if_true] at hh
    omega

lemma combos (conn : (diagram A).Connected) {s x y : RootLattice n}
    (hs : ∀ w : weylGroup A d, ∀ i, 0 < w.val s i)
    (hx : ∀ w : weylGroup A d, ∀ i, 0 ≤ w.val x i)
    (hy : ∀ w : weylGroup A d, ∀ i, 0 ≤ w.val y i)
    (a b : ℝ) (ha : 0 ≤ a) (hb : 0 ≤ b) :
    a • realCoordinates x + b • realCoordinates y ∈ closure (rays A d) := by
  let f (t : ℝ) := t⁻¹ • realCoordinates s +
    ((⌊a * t⌋₊ : ℝ) / t) • realCoordinates x + ((⌊b * t⌋₊ : ℝ) / t) • realCoordinates y
  have ht : Tendsto f atTop (𝓝 (a • realCoordinates x + b • realCoordinates y)) := by
    have h := ((tendsto_inv_atTop_zero.smul (tendsto_const_nhds (x := realCoordinates s))).add
      ((tendsto_nat_floor_mul_div_atTop ha).smul
        (tendsto_const_nhds (x := realCoordinates x)))).add
      ((tendsto_nat_floor_mul_div_atTop hb).smul
        (tendsto_const_nhds (x := realCoordinates y)))
    simpa [f, zero_smul, zero_add] using h
  apply isClosed_closure.mem_of_tendsto ht
  filter_upwards [eventually_ge_atTop (1 : ℝ)] with t ht'
  have hp : 0 < t := by linarith
  let z := s + (⌊a * t⌋₊ : ℕ) • x + (⌊b * t⌋₊ : ℕ) • y
  apply subset_closure
  refine ⟨z, full_root conn (fun w i => ?_), t⁻¹, inv_nonneg.mpr hp.le, ?_⟩
  · simp only [z, map_add, map_nsmul, Pi.add_apply, Pi.smul_apply, Int.nsmul_eq_mul]
    exact add_pos_of_pos_of_nonneg (add_pos_of_pos_of_nonneg (hs w i)
      (mul_nonneg (by positivity) (hx w i))) (mul_nonneg (by positivity) (hy w i))
  · ext i
    simp [f, z, realCoordinates, Pi.smul_apply, nsmul_eq_mul, div_eq_mul_inv]
    ring

end OMA.P_mo_264186

open OMA.P_mo_264186

theorem OMA.solution : type_of% @OMA.S_mo_264186.main := by
  intro n A d off sym conn
  constructor
  · rintro ⟨x, hx⟩
    obtain ⟨s, hs⟩ := seed off conn hx.1 hx.2.1
    apply convexHull_min
    · rintro y (rfl | ⟨z, hz, rfl⟩)
      · exact subset_closure ⟨x, hx, 0, le_rfl, by simp⟩
      · exact subset_closure ⟨z, hz, 1, zero_le_one, by simp⟩
    · intro p hp q hq a b ha hb hab
      rw [← closure_closure]
      apply map_mem_closure₂ (f := fun u v => a • u + b • v) (by fun_prop) hp hq
      rintro _ ⟨u, hu, t, ht, rfl⟩ _ ⟨v, hv, k, hk, rfl⟩
      simpa only [smul_smul] using combos conn hs hu.2.1 hv.2.1
        (a*t) (b*k) (mul_nonneg ha ht) (mul_nonneg hb hk)
  · intro h
    have hz := h (subset_convexHull ℝ _ (Set.mem_insert _ _))
    by_contra hn
    have he : rays A d = ∅ := by
      ext y
      simp only [Set.mem_empty_iff_false, iff_false]
      rintro ⟨x, hx, _⟩
      exact hn ⟨x, hx⟩
    simpa [he] using hz
