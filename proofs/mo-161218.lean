import OMAStatements.S_mo_161218

/-!
Sort a uniform point of the cube. The n! coordinate permutations preserve
volume and their chambers overlap only where two coordinates agree, a
null set. Successive spacings give the convex weights of the simplex.
For the binary sampler every prescribed word of k corners cuts out a dyadic
box of volume 2⁻ᵏⁿ. The unused tail is a scaled difference of two points
of the parallelotope, which gives the stated distance guarantee.
For the symmetry claim, average squared coordinate differences over the
finite affine group. This is a positive constant on distinct pairs.
Any affine dependence would force that constant times the sum of squares
of its coefficients to vanish.
-/

open Set MeasureTheory Function Filter
open scoped BigOperators ENNReal Topology
noncomputable section
open OMA.S_mo_161218
namespace VertexSampling

section

theorem prefix_eq_iff (k : ℕ) (x : ℝ) (a : ℤ) :
    digitIndex k x = a ↔ x ∈ Ico ((a : ℝ) / 2^k) (((a : ℝ)+1) / 2^k) := by
  have h : (0 : ℝ) < 2^k := by positivity
  simp only [digitIndex, Int.floor_eq_iff, mem_Ico, div_le_iff₀ h, lt_div_iff₀ h, mul_comm x]

theorem prefix_cell_mass {n : ℕ} (k : ℕ) (a : Fin n → ℤ) :
    volume {x : Vec n | ∀ i, digitIndex k (x i) = a i} =
      ENNReal.ofReal (1 / (2:ℝ)^k) ^ n := by
  have hc : {x : Vec n | ∀ i, digitIndex k (x i) = a i} =
      Set.pi Set.univ (fun i => Ico ((a i : ℝ) / 2^k) (((a i : ℝ)+1) / 2^k)) := by
    ext x
    simp [prefix_eq_iff, Set.mem_pi]
  rw [hc, Real.volume_pi_Ico]
  simp [add_div]

theorem prefix_child (k : ℕ) (x : ℝ) :
    digitIndex (k+1) x = 2 * digitIndex k x ∨ digitIndex (k+1) x = 2 * digitIndex k x + 1 := by
  have h := Int.floor_le ((2 : ℝ)^k*x)
  have h' := Int.lt_floor_add_one ((2 : ℝ)^k*x)
  have ha := Int.floor_le ((2 : ℝ)^(k+1)*x)
  have hb := Int.lt_floor_add_one ((2 : ℝ)^(k+1)*x)
  change (digitIndex k x : ℝ) ≤ _ at h
  change _ < (digitIndex k x : ℝ)+1 at h'
  change (digitIndex (k+1) x : ℝ) ≤ _ at ha
  change _ < (digitIndex (k+1) x : ℝ)+1 at hb
  rw [pow_succ] at ha hb
  have lo : 2 * digitIndex k x - 1 < digitIndex (k+1) x := by
    exact_mod_cast (show 2 * (digitIndex k x : ℝ) - 1 < (digitIndex (k+1) x : ℝ) by linarith)
  have hi : digitIndex (k+1) x < 2 * digitIndex k x + 2 := by
    exact_mod_cast (show (digitIndex (k+1) x : ℝ) < 2 * (digitIndex k x : ℝ) + 2 by linarith)
  omega

end

section

def chamber (n : ℕ) : Set (Vec n) := Icc 0 1 ∩ {x | Monotone x}

theorem measurable_chamber (n : ℕ) : MeasurableSet (chamber n) := by
  have h : {x : Vec n | Monotone x} =
      ⋂ i : Fin n, ⋂ j : Fin n, ⋂ (_ : i ≤ j), {x : Vec n | x i ≤ x j} := by
    ext x
    simp [Monotone]
  exact measurableSet_Icc.inter (h ▸ MeasurableSet.iInter fun i => MeasurableSet.iInter fun j =>
    MeasurableSet.iInter fun _ => measurableSet_le (measurable_pi_apply i) (measurable_pi_apply j))

theorem ae_injective (n : ℕ) : ∀ᵐ x : Vec n ∂volume, Injective x := by
  have each (i j : Fin n) : ∀ᵐ x : Vec n ∂volume, x i = x j → i = j := by
    by_cases hij : i = j
    · exact Filter.Eventually.of_forall fun _ _ => hij
    let l : Vec n →ₗ[ℝ] ℝ := (LinearMap.proj i : Vec n →ₗ[ℝ] ℝ) - (LinearMap.proj j : Vec n →ₗ[ℝ] ℝ)
    have hk : LinearMap.ker l ≠ ⊤ := by
      intro h
      have hm : (Pi.single i 1 : Vec n) ∈ LinearMap.ker l := h ▸ Submodule.mem_top
      simpa [l, LinearMap.mem_ker, Pi.single_apply, hij, Ne.symm hij] using hm
    have hz := Measure.addHaar_submodule volume (LinearMap.ker l) hk
    rw [ae_iff]
    convert hz using 2
    ext x
    simp [l, LinearMap.mem_ker, hij, sub_eq_zero]
  filter_upwards [ae_all_iff.mpr (fun i => ae_all_iff.mpr (each i))] with x hx using fun i j => hx i j

theorem perm_preserving {n : ℕ} (σ : Equiv.Perm (Fin n)) :
    MeasurePreserving (fun x : Vec n => x ∘ σ) volume volume := by
  let e := MeasurableEquiv.piCongrLeft (fun _ : Fin n => ℝ) σ.symm
  have he (x : Vec n) : e x = x ∘ σ := by
    funext i
    simp [e, MeasurableEquiv.coe_piCongrLeft, Equiv.piCongrLeft_apply]
  simpa only [← funext he] using volume_measurePreserving_piCongrLeft (fun _ : Fin n => ℝ) σ.symm

theorem perm_cube {n : ℕ} (x : Vec n) (σ : Equiv.Perm (Fin n)) :
    x ∘ σ ∈ Icc (0 : Vec n) 1 ↔ x ∈ Icc 0 1 := by
  change ((∀ i, 0 ≤ x (σ i)) ∧ (∀ i, x (σ i) ≤ 1)) ↔ (∀ i, 0 ≤ x i) ∧ (∀ i, x i ≤ 1)
  constructor
  · rintro ⟨l,h⟩
    exact ⟨fun i => by simpa using l (σ.symm i),fun i => by simpa using h (σ.symm i)⟩
  · rintro ⟨l,h⟩
    exact ⟨fun i => l (σ i),fun i => h (σ i)⟩

theorem sorted_law {n : ℕ} {B : Set (Vec n)} (hB : MeasurableSet B) :
    volume (Icc (0 : Vec n) 1 ∩ sorted ⁻¹' B) =
      (n.factorial : ℝ≥0∞) * volume (chamber n ∩ B) := by
  classical
  let S := chamber n ∩ B
  let P := fun σ : Equiv.Perm (Fin n) => (fun x : Vec n => x ∘ σ) ⁻¹' S
  have hs : MeasurableSet S := (measurable_chamber n).inter hB
  have hu : Icc (0 : Vec n) 1 ∩ sorted ⁻¹' B = ⋃ σ, P σ := by
    ext x
    simp only [Set.mem_iUnion, P, S, chamber, mem_inter_iff, mem_preimage, mem_setOf_eq]
    constructor
    · rintro ⟨hc,hv⟩
      exact ⟨Tuple.sort x, ⟨(perm_cube _ _).mpr hc, Tuple.monotone_sort x⟩, hv⟩
    · rintro ⟨σ,⟨hc,hm⟩,hv⟩
      refine ⟨(perm_cube _ _).mp hc, ?_⟩
      change x ∘ Tuple.sort x ∈ B
      rwa [← Tuple.comp_sort_eq_comp_iff_monotone.mpr hm]
  have hd : Pairwise (fun σ τ => AEDisjoint volume (P σ) (P τ)) := by
    intro σ τ hστ
    change volume (P σ ∩ P τ) = 0
    rw [measure_eq_zero_iff_ae_notMem]
    filter_upwards [ae_injective n] with x hx
    rintro ⟨h1,h2⟩
    have he := Tuple.unique_monotone h1.1.2 h2.1.2
    exact hστ (Equiv.ext fun i => hx (congrFun he i))
  rw [hu, measure_iUnion₀ hd (fun σ => (hs.preimage (perm_preserving σ).measurable).nullMeasurableSet),
    tsum_fintype]
  have hm (σ : Equiv.Perm (Fin n)) : volume (P σ) = volume S :=
    (perm_preserving σ).measure_preimage hs.nullMeasurableSet
  simp [hm, Fintype.card_perm, S]

end

section

theorem bit_binary (k : ℕ) (x : ℝ) : bit k x = 0 ∨ bit k x = 1 := by
  unfold bit
  rcases prefix_child k x with h | h <;> omega

def code (word : ℕ → Bool) : ℕ → ℤ
  | 0 => 0
  | k+1 => 2 * code word k + (if word k then 1 else 0)

theorem code_bound (word : ℕ → Bool) (k : ℕ) :
    0 ≤ code word k ∧ code word k < 2^k := by
  induction k with
  | zero => simp [code]
  | succ k ih => cases h : word k <;> simp [code,h,pow_succ] <;> omega

theorem word_iff (word : ℕ → Bool) (k : ℕ) (x : ℝ) :
    digitIndex k x = code word k ↔ x ∈ Ico 0 1 ∧
      ∀ j < k, bit j x = if word j then 1 else 0 := by
  induction k with
  | zero => simp [code, prefix_eq_iff]
  | succ k ih =>
    have hbit := bit_binary k x
    have hrec : digitIndex (k+1) x = 2 * digitIndex k x + bit k x := by unfold bit; ring
    have he : digitIndex (k+1) x = code word (k+1) ↔
        digitIndex k x = code word k ∧ bit k x = (if word k then 1 else 0) := by
      rw [hrec]
      cases h : word k <;> simp [code,h] <;> omega
    rw [he,ih]
    constructor
    · rintro ⟨⟨hx,h⟩,h'⟩
      exact ⟨hx, fun j hj => (Nat.lt_succ_iff_lt_or_eq.mp hj).elim (h j) (fun e => e ▸ h')⟩
    · rintro ⟨hx,h⟩
      exact ⟨⟨hx,fun j hj => h j (by omega)⟩,h k (by omega)⟩

theorem corner_words {n : ℕ} (word : ℕ → Fin n → Bool) (k : ℕ) :
    volume {x : Vec n | (∀ i, x i ∈ Ico 0 1) ∧
      ∀ j < k, ∀ i, bit j (x i) = if word j i then 1 else 0} =
      ENNReal.ofReal (1 / (2:ℝ)^k) ^ n := by
  rw [← prefix_cell_mass k (fun i => code (fun j => word j i) k)]
  congr 1
  ext x
  simp only [mem_setOf_eq,word_iff]
  aesop

theorem digits_approx (k : ℕ) {x : ℝ} (hx : x ∈ Ico 0 1) :
    ∑ j ∈ Finset.range k, (bit j x : ℝ) / 2^(j+1) = (digitIndex k x : ℝ) / 2^k := by
  induction k with
  | zero =>
    have h : digitIndex 0 x = 0 := (prefix_eq_iff 0 x 0).mpr (by simpa using hx)
    simp [h]
  | succ k ih =>
    rw [Finset.sum_range_succ, ih,bit]
    push_cast
    rw [pow_succ]
    ring

end

section
open Finset

def missing (m N : ℕ) (i : Fin N) : Finset (Fin m → Fin N) :=
  univ.filter (fun f => ∀ j, f j ≠ i)

theorem missing_card {m N : ℕ} (i : Fin N) :
    (missing m N i).card = (N-1)^m := by
  classical
  let e : ↥(missing m N i) ≃ (Fin m → {j : Fin N // j ≠ i}) :=
    { toFun := fun f j => ⟨f.val j, (mem_filter.mp f.prop).2 j⟩
      invFun := fun f => ⟨fun j => (f j).val, mem_filter.mpr ⟨mem_univ _,fun j => (f j).prop⟩⟩
      left_inv := fun _ => rfl
      right_inv := fun _ => rfl }
  have he := Fintype.card_congr e
  simpa [Fintype.card_fun,Fintype.card_subtype_compl (fun j : Fin N => j = i)] using he

theorem cover_failure_count (m N : ℕ) :
    (univ.filter (fun f : Fin m → Fin N => ¬ Surjective f)).card ≤ N*(N-1)^m := by
  classical
  have he : univ.filter (fun f : Fin m → Fin N => ¬ Surjective f) =
      univ.biUnion (missing m N) := by
    ext f
    simp [missing,Surjective]
  rw [he]
  exact (card_biUnion_le).trans_eq (by simp [missing_card])

theorem quadratic_cover {N : ℕ} (hN : 0 < N) :
    2 * (univ.filter (fun f : Fin (2*N^2) → Fin N => ¬ Surjective f)).card ≤
      N^(2*N^2) := by
  have h := cover_failure_count (2*N^2) N
  by_cases h' : N = 1
  · subst N
    apply le_trans (Nat.mul_le_mul_left 2 h)
    norm_num
  have hn : 1 < N := by omega
  have hx : 0 < (N:ℝ)-1 := sub_pos.mpr (by exact_mod_cast hn)
  let m := 2*N^2
  have hm : (m:ℝ) = 2*(N:ℝ)^2 := by simp [m]
  have hx' : (0:ℝ) ≤ 1/((N:ℝ)-1) := by positivity
  have hp := one_add_mul_le_pow (show (-2:ℝ) ≤ 1/((N:ℝ)-1) by linarith) m
  have hr : 2*(N:ℝ) ≤ 1+(m:ℝ)/((N:ℝ)-1) := by
    rw [← sub_le_iff_le_add', le_div_iff₀ hx, hm]
    nlinarith
  have hh : (2*(N:ℝ))*((N:ℝ)-1)^m ≤ (N:ℝ)^m := by
    have hi : (1+(1:ℝ)/((N:ℝ)-1)) = (N:ℝ)/((N:ℝ)-1) := by field_simp; ring
    rw [hi, div_pow] at hp
    apply (le_div_iff₀ (pow_pos hx _)).mp
    exact hr.trans (by simpa [div_eq_mul_inv] using hp)
  have hk : 2 * (N * (N-1)^m) ≤ N^m := by
    rw [mul_assoc] at hh
    exact_mod_cast (show (2:ℝ) * ((N:ℝ) * (↑(N-1):ℝ)^m) ≤ (N:ℝ)^m by
      simpa [Nat.cast_sub hN, Nat.cast_one] using hh)
  exact (Nat.mul_le_mul_left 2 h).trans hk

end

section
open Finset

def stepVertex {n : ℕ} (j : Fin (n+1)) : Vec n :=
  fun i => if j.val ≤ i.val then 1 else 0

theorem gap_sum {n : ℕ} (x : Vec n) (m : ℕ) :
    ∑ j ∈ range m, gap x j = height x m := by
  induction m with
  | zero => simp [height]
  | succ m ih => rw [sum_range_succ,ih,gap]; ring

theorem gap_nonneg {n : ℕ} {x : Vec n} (hx : x ∈ chamber n) (j : Fin (n+1)) :
    0 ≤ gap x j := by
  obtain ⟨hc,hm⟩ := hx
  have hb : ∀ i, 0 ≤ x i ∧ x i ≤ 1 := fun i => ⟨hc.1 i,hc.2 i⟩
  obtain ⟨k,hk⟩ := j
  cases k with
  | zero => simp only [gap,height,sub_zero]; split <;> grind
  | succ k =>
    have hn : k < n := by omega
    simp only [gap,height,dif_pos hn,sub_nonneg]
    split
    · apply hm; exact Nat.le_succ _
    · exact (hb _).2

theorem chamber_hull (n : ℕ) : chamber n = convexHull ℝ (Set.range (@stepVertex n)) := by
  apply Set.Subset.antisymm
  · intro x hx
    apply mem_convexHull_of_exists_fintype (fun j : Fin (n+1) => gap x j.val) stepVertex
    · exact gap_nonneg hx
    · rw [Fin.sum_univ_eq_sum_range, gap_sum]; simp [height]
    · exact Set.mem_range_self
    · funext i
      simp only [Finset.sum_apply,Pi.smul_apply,smul_eq_mul,stepVertex,mul_ite,mul_one,mul_zero]
      rw [Fin.sum_univ_eq_sum_range (fun j => if j ≤ i.val then gap x j else 0)]
      have hsub : range (i.val+1) ⊆ range (n+1) := range_mono (by omega)
      rw [← Finset.sum_subset hsub (fun j _ hj => if_neg (by simpa [Nat.lt_succ_iff] using hj))]
      rw [sum_congr rfl (g := gap x) (fun j hj => if_pos (Nat.lt_succ_iff.mp (mem_range.mp hj))),gap_sum]
      simp [height,i.isLt]
  · apply convexHull_min
    · rintro _ ⟨j,rfl⟩
      constructor
      · constructor
        · intro i; change (0:ℝ) ≤ if _ then 1 else 0; split <;> norm_num
        · intro i; change (if _ then 1 else 0 : ℝ) ≤ 1; split <;> norm_num
      · intro a b hab
        have hab' : a.val ≤ b.val := hab
        simp only [stepVertex]
        split <;> split <;> norm_num <;> omega
    · apply (convex_Icc _ _).inter
      intro x hx y hy a b ha hb _ i j hij
      exact add_le_add (mul_le_mul_of_nonneg_left (hx hij) ha) (mul_le_mul_of_nonneg_left (hy hij) hb)

end

section
open Finset

def heightMap (n : ℕ) : ℕ → (Vec n →ᵃ[ℝ] ℝ)
  | 0 => 0
  | t+1 => if h : t < n then (LinearMap.proj (R:=ℝ) (φ:=fun _ : Fin n => ℝ) ⟨t,h⟩).toAffineMap
    else AffineMap.const ℝ (Vec n) 1

theorem heightMap_apply {n : ℕ} (x : Vec n) (t : ℕ) : heightMap n t x = height x t := by
  cases t with
  | zero => rfl
  | succ t => simp only [heightMap,height]; split <;> rfl

def toVertices {n : ℕ} (v : Fin (n+1) → Vec n) : Vec n →ᵃ[ℝ] Vec n :=
  ∑ j, ((LinearMap.id (R:=ℝ) (M:=ℝ)).smulRight (v j)).toAffineMap.comp
    (heightMap n (j.val+1) - heightMap n j.val)

theorem toVertices_apply {n : ℕ} (v : Fin (n+1) → Vec n) (x : Vec n) :
    toVertices v x = ∑ j, gap x j.val • v j := by
  unfold toVertices
  induction (Finset.univ : Finset (Fin (n+1))) using Finset.induction_on with
  | empty => simp
  | insert i s hi ih =>
    rw [sum_insert hi,sum_insert hi]
    change _ + (_ : Vec n →ᵃ[ℝ] Vec n) x = _ + _
    rw [ih]
    simp [AffineMap.comp_apply,heightMap_apply,gap]

theorem height_step {n : ℕ} (i : Fin (n+1)) (t : ℕ) :
    height (stepVertex i) t = if i.val < t then 1 else 0 := by
  cases t with
  | zero => simp [height]
  | succ t =>
    simp only [height]
    split
    · simp [stepVertex]
    · rw [if_pos (by omega)]

theorem toVertices_step {n : ℕ} (v : Fin (n+1) → Vec n) (i : Fin (n+1)) :
    toVertices v (stepVertex i) = v i := by
  rw [toVertices_apply]
  have hg (j : Fin (n+1)) :
      gap (stepVertex i) j.val = if i = j then 1 else 0 := by
    simp only [gap,height_step,Fin.ext_iff]
    split <;> split <;> split <;> norm_num <;> omega
  simp [hg,ite_smul]

theorem image_chamber {n : ℕ} (v : Fin (n+1) → Vec n) :
    toVertices v '' chamber n = convexHull ℝ (Set.range v) := by
  rw [chamber_hull,AffineMap.image_convexHull,← Set.range_comp]
  congr 2
  exact funext (toVertices_step v)

theorem affine_volume {n : ℕ} (f : Vec n →ᵃ[ℝ] Vec n) (S : Set (Vec n)) :
    volume (f '' S) = ENNReal.ofReal |LinearMap.det f.linear| * volume S := by
  have he : (f '' S) = (fun z : Vec n => z + f 0) '' (f.linear '' S) := by
    rw [Set.image_image]; congr 1; exact f.decomp
  rw [he, Set.image_add_right, measure_preimage_add_right,Measure.addHaar_image_linearMap]

theorem affine_volume_event {n : ℕ} (f : Vec n →ᵃ[ℝ] Vec n) (S B : Set (Vec n)) :
    volume (f '' S ∩ B) = ENNReal.ofReal |LinearMap.det f.linear| * volume (S ∩ f ⁻¹' B) := by
  rw [← affine_volume]
  congr 1
  ext y
  constructor
  · rintro ⟨⟨x,hx,rfl⟩,hy⟩
    exact ⟨x,⟨hx,hy⟩,rfl⟩
  · rintro ⟨x,⟨hx,hy⟩,rfl⟩
    exact ⟨⟨x,hx,rfl⟩,hy⟩

theorem simplex_sampler_law {n : ℕ} (v : Fin (n+1) → Vec n) {B : Set (Vec n)} (hB : MeasurableSet B) :
    volume (Icc (0 : Vec n) 1 ∩ (fun x => toVertices v (sorted x)) ⁻¹' B) *
      volume (convexHull ℝ (Set.range v)) = volume (convexHull ℝ (Set.range v) ∩ B) := by
  have h := sorted_law (hB.preimage (toVertices v).continuous_of_finiteDimensional.measurable)
  have hunit : (n.factorial : ℝ≥0∞) * volume (chamber n) = 1 := by
    simpa [Real.volume_Icc_pi] using (sorted_law (n:=n) MeasurableSet.univ).symm
  change volume (Icc (0 : Vec n) 1 ∩ sorted ⁻¹' ((toVertices v) ⁻¹' B)) * _ = _
  rw [h,← image_chamber,affine_volume_event,affine_volume]
  calc
    _ = (↑n.factorial * volume (chamber n)) *
        (ENNReal.ofReal |LinearMap.det (toVertices v).linear| * volume (chamber n ∩ (toVertices v) ⁻¹' B)) := by ac_rfl
    _ = _ := by rw [hunit,one_mul]

end

section

theorem unitSample_mass (n : ℕ) : volume (unitSample n) = 1 := by
  simp [unitSample,Real.volume_pi_Ico]

theorem unitSample_ae_cube (n : ℕ) : unitSample n =ᵐ[volume] Icc (0 : Vec n) 1 := by
  have h := Measure.univ_pi_Ico_ae_eq_Icc (μ := fun _ : Fin n => (volume : Measure ℝ))
    (f := (0 : Vec n)) (g := (1 : Vec n))
  rw [volume_pi]
  simpa [unitSample] using h

theorem cube_uniform {n : ℕ} (f : Vec n →ᵃ[ℝ] Vec n) (B : Set (Vec n)) :
    volume (unitSample n ∩ f ⁻¹' B) * volume (f '' Icc (0 : Vec n) 1) =
      volume ((f '' Icc (0 : Vec n) 1) ∩ B) := by
  have he : (unitSample n ∩ f ⁻¹' B : Set (Vec n)) =ᵐ[volume] (Icc (0 : Vec n) 1 ∩ f ⁻¹' B : Set (Vec n)) :=
    (unitSample_ae_cube n).inter Filter.EventuallyEq.rfl
  rw [measure_congr he, affine_volume_event, affine_volume]
  simp [Real.volume_Icc_pi,mul_comm]

theorem weight_sum (k : ℕ) :
    ∑ j ∈ Finset.range k, (1:ℝ) / 2^(j+1) = 1 - 1/2^k := by
  induction k with
  | zero => simp
  | succ k ih => rw [Finset.sum_range_succ,ih,pow_succ]; ring

theorem approx_coordinate {n : ℕ} (a x : Vec n) (hx : x ∈ unitSample n) (k : ℕ) (i : Fin n) :
    approximate a (fun j => corner j x) k i = ((digitIndex k (x i) : ℝ) + a i)/2^k := by
  have hi : x i ∈ Ico 0 1 := hx i (Set.mem_univ _)
  simp only [approximate,Pi.add_apply,Finset.sum_apply,Pi.smul_apply,Pi.sub_apply,smul_eq_mul,corner,mul_sub,Finset.sum_sub_distrib]
  simp_rw [mul_comm (1 / (2:ℝ)^(_+1)) _,← div_eq_mul_one_div]
  rw [digits_approx k hi]
  have hs : ∑ j ∈ Finset.range k, a i / 2^(j+1) = a i * (1-1/2^k) := by
    rw [← weight_sum,Finset.mul_sum]
    simp only [mul_one_div]
  rw [hs]; ring

theorem approx_affine {n : ℕ} (f : Vec n →ᵃ[ℝ] Vec n) (a : Vec n) (v : ℕ → Vec n) (k : ℕ) :
    approximate (f a) (fun j => f (v j)) k = f (approximate a v k) := by
  let z := ∑ j ∈ Finset.range k, (1 / (2:ℝ)^(j+1)) • (v j - a)
  have h : f (z + a) = f.linear z + f a := f.map_vadd a z
  have hl (j : ℕ) : f.linear (v j - a) = f (v j) - f a := f.linearMap_vsub (v j) a
  rw [show approximate a v k = z + a by simp [approximate,z,add_comm], h]
  simp [z,approximate,map_sum,hl,add_comm]

theorem cube_precision {n : ℕ} (f : Vec n →ᵃ[ℝ] Vec n) {a x : Vec n}
    (ha : a ∈ Icc 0 1) (hx : x ∈ unitSample n) (k : ℕ) :
    dist (approximate (f a) (fun j => f (corner j x)) k) (f x) ≤
      (1 / (2:ℝ)^k) * Metric.diam (f '' Icc (0 : Vec n) 1) := by
  let r : Vec n := fun i => Int.fract ((2:ℝ)^k*x i)
  have hr : r ∈ Icc (0 : Vec n) 1 := ⟨fun i => Int.fract_nonneg _, fun i => (Int.fract_lt_one _).le⟩
  have hp : x - approximate a (fun j => corner j x) k = (1 / (2:ℝ)^k) • (r-a) := by
    funext i
    simp only [Pi.sub_apply,Pi.smul_apply,smul_eq_mul,approx_coordinate a x hx,r,Int.fract,digitIndex]
    field_simp
    ring
  let H := f '' Icc (0 : Vec n) 1
  have hd := Metric.dist_le_diam_of_mem (s:=H) (isCompact_Icc.image f.continuous_of_finiteDimensional).isBounded
      (Set.mem_image_of_mem f hr) (Set.mem_image_of_mem f ha)
  have hl : f x - f (approximate a (fun j => corner j x) k) =
      (1 / (2:ℝ)^k) • (f r - f a) := by
    have sub (u v : Vec n) : f.linear (u-v) = f u - f v := f.linearMap_vsub u v
    rw [← sub, hp, map_smul, sub]
  rw [approx_affine,dist_comm,dist_eq_norm,hl,norm_smul,Real.norm_eq_abs,abs_of_nonneg (by positivity)]
  exact mul_le_mul_of_nonneg_left (by simpa [dist_eq_norm] using hd) (by positivity)

end

section

theorem hull_vertices {n : ℕ} (f : Vec n →ᵃ[ℝ] Vec n) :
    convexHull ℝ (f '' vertices n) = f '' Icc (0 : Vec n) 1 := by
  rw [← AffineMap.image_convexHull]
  congr 1
  simp [vertices,convexHull_pi,convexHull_pair,Set.pi_univ_Icc]
  rfl

theorem corner_mem {n : ℕ} (x : Vec n) (k : ℕ) : corner k x ∈ vertices n := by
  intro i _
  rcases bit_binary k (x i) with h | h <;> simp [corner,h]

theorem cube_limit {n : ℕ} (f : Vec n →ᵃ[ℝ] Vec n) {a x : Vec n}
    (ha : a ∈ Icc 0 1) (hx : x ∈ unitSample n) :
    Tendsto (fun k => approximate (f a) (fun j => f (corner j x)) k) atTop (𝓝 (f x)) := by
  rw [tendsto_iff_dist_tendsto_zero]
  apply squeeze_zero (fun _ => dist_nonneg) (cube_precision f ha hx)
  have hp := tendsto_pow_atTop_nhds_zero_of_lt_one (show (0:ℝ) ≤ 1/2 by norm_num) (show (1:ℝ)/2 < 1 by norm_num)
  simpa [div_pow] using hp.mul_const (Metric.diam (f '' Icc (0 : Vec n) 1))

end

section
open Finset

theorem weighted_distance_sum {α : Type*} (s : Finset α) (w t : α → ℝ)
    (hw : ∑ i ∈ s, w i = 0) (ht : ∑ i ∈ s, w i * t i = 0) :
    ∑ i ∈ s, ∑ j ∈ s, w i * w j * (t i - t j)^2 = 0 := by
  have r (i j : α) : w i * w j * (t i - t j)^2 =
      (w i * t i^2) * w j - (2*w i*t i) * (w j*t j) + w i * (w j*t j^2) := by ring
  simp only [r, Finset.sum_add_distrib, Finset.sum_sub_distrib,← Finset.mul_sum,hw,ht,mul_zero,sub_zero,zero_add]
  rw [← Finset.sum_mul,hw,zero_mul]

theorem pair_transitive_simplex {n N : ℕ} (v : Fin N → Vec n)
    (G : Subgroup (Equiv.Perm (Fin N)))
    (aff : ∀ g : G, ∃ f : Vec n →ᵃ[ℝ] Vec n, ∀ i, f (v i) = v (g.val i))
    (trans : ∀ i j a b : Fin N, i ≠ j → a ≠ b → ∃ g : G, g.val i = a ∧ g.val j = b)
    (a b : Fin N) (k : Fin n) (hab : v a k ≠ v b k) : AffineIndependent ℝ v := by
  classical
  let t := fun (g : G) (i : Fin N) => v (g.val i) k
  let E := fun i j : Fin N => ∑ g : G, (t g i - t g j)^2
  have en (i : Fin N) : E i i = 0 := by simp [E]
  have ep : 0 < E a b := by
    have hp : 0 < (t (1:G) a - t (1:G) b)^2 := sq_pos_of_ne_zero (sub_ne_zero.mpr (by simpa [t] using hab))
    exact Finset.sum_pos' (fun _ _ => sq_nonneg _) ⟨1,Finset.mem_univ _,hp⟩
  have off (i j : Fin N) (hij : i ≠ j) : E i j = E a b := by
    obtain ⟨g,ha,hb⟩ := trans a b i j (fun e => hab (e ▸ rfl)) hij
    rw [← ha,← hb]
    exact Equiv.sum_comp (Equiv.mulRight g) (fun h : G => (t h a - t h b)^2)
  apply affineIndependent_iff.mpr
  intro s w hw hV i hi
  have wt (g : G) : ∑ j ∈ s, w j * t g j = 0 := by
    obtain ⟨f,hf⟩ := aff g
    have de (j : Fin N) : f (v j) = f.linear (v j) + f 0 := congrFun f.decomp _
    have eq (j : Fin N) : t g j = (f.linear (v j)) k + f 0 k := by change v (g.val j) k = _; rw [← hf,de]; rfl
    have z : ∑ j ∈ s, w j • f.linear (v j) = 0 := by simpa only [map_sum,map_smul,map_zero] using congrArg f.linear hV
    have zz := congrFun z k
    simp only [Finset.sum_apply,Pi.smul_apply,smul_eq_mul,Pi.zero_apply] at zz
    simp only [eq,mul_add,Finset.sum_add_distrib,← Finset.sum_mul,hw,zero_mul,add_zero,zz]
  have henergy : ∑ i ∈ s, ∑ j ∈ s, w i * w j * E i j = 0 := by
    simp only [E, Finset.mul_sum]
    calc
      _ = ∑ g : G, ∑ i ∈ s, ∑ j ∈ s, w i * w j * (t g i - t g j)^2 := by
        calc
          _ = ∑ u ∈ s, ∑ g : G, ∑ j ∈ s, w u * w j * (t g u - t g j)^2 := by
            apply Finset.sum_congr rfl; intro u _; rw [Finset.sum_comm]
          _ = _ := Finset.sum_comm
      _ = 0 := by simp [weighted_distance_sum s w _ hw (wt _)]
  have ee (i j : Fin N) : E i j = if j = i then 0 else E a b := by
    split
    · rename_i h; rw [h,en]
    · exact off i j (Ne.symm ‹_›)
  have row (i : Fin N) (hi : i ∈ s) :
      ∑ j ∈ s, w i * w j * E i j = -(E a b * (w i)^2) := by
    have he (j : Fin N) : w i * w j * E i j =
        (w i * E a b)*w j - (if j = i then E a b * (w i)^2 else 0) := by
      rw [ee]
      by_cases h : j = i
      · subst j; simp; ring
      · simp [h]; ring
    simp_rw [he, Finset.sum_sub_distrib,← Finset.mul_sum,hw]
    simp [hi]
  rw [Finset.sum_congr rfl row, Finset.sum_neg_distrib,← Finset.mul_sum,neg_eq_zero,mul_eq_zero] at henergy
  have hz := henergy.resolve_left ep.ne'
  have h0 := (Finset.sum_eq_zero_iff_of_nonneg (fun j (_ : j ∈ s) => sq_nonneg (w j))).mp hz i hi
  nlinarith

end

end VertexSampling

open VertexSampling

theorem OMA.solution : type_of% @OMA.S_mo_161218.main := by
  refine ⟨cover_failure_count,fun _ h => quadratic_cover h,?_,?_,unitSample_mass,?_,?_,?_⟩
  · intro n v B hB
    simpa only [toVertices_apply] using simplex_sampler_law v hB
  · rintro n N v G aff ht ⟨a,b,k,h⟩
    have hi := pair_transitive_simplex v G aff ht a b k h
    have hr := (vectorSpan ℝ (Set.range v)).finrank_le
    exact ⟨hi,by simpa [Vec,Module.finrank_pi] using hi.card_le_finrank_succ.trans (Nat.add_le_add_right hr 1)⟩
  · intro n k word
    simpa only [unitSample,Set.mem_univ_pi] using corner_words word k
  · intro n f B
    rw [hull_vertices]
    exact cube_uniform f B
  · intro n f a x ha hx
    rw [hull_vertices]
    exact ⟨fun j => corner_mem x j,cube_precision f ha hx,cube_limit f ha hx⟩
