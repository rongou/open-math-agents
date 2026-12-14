import OMAStatements.S_mo_130823

open OMA.S_mo_130823
open Set
open scoped BigOperators

namespace OMA.P_mo_130823

variable {r : ℕ}

lemma coords (x : Space r) : (∑ i, x i • unitVector i) = x := by
  classical
  ext j
  simp [unitVector, Finset.sum_apply, Pi.smul_apply, Pi.single_apply, smul_eq_mul, mul_ite]

lemma lin_coords (a : Space r →ₗ[ℝ] ℝ) (x : Space r) :
    a x = ∑ i, x i * a (unitVector i) := by
  conv_lhs => rw [← coords x]
  simp [map_sum, smul_eq_mul]

lemma hnonneg (B : Form r) (hB : PositiveSymmetric B) (x : Space r) : 0 ≤ height B x := by
  by_cases h : x = 0
  · simp [h, height]
  · exact (hB.2 x h).le

lemma coerce (B : Form r) (hB : PositiveSymmetric B) :
    ∃ m : ℝ, 0 < m ∧ ∀ (i : Fin r) (x : Space r), m * (x i)^2 ≤ height B x := by
  have hc : Continuous (height B) := by
    have he : height B = fun x => ∑ i, x i * B x (unitVector i) := by
      funext x
      exact lin_coords (B x) x
    rw [he]
    apply continuous_finset_sum
    intro i hi
    apply (continuous_apply i).mul
    simp_rw [hB.1 _ (unitVector i)]
    exact (B (unitVector i)).continuous_of_finiteDimensional
  have hn (x : Space r) (hx : x ≠ 0) : ‖x‖⁻¹ • x ∈ Metric.sphere (0 : Space r) 1 := by
    rw [mem_sphere_zero_iff_norm, norm_smul, Real.norm_eq_abs, abs_of_nonneg (by positivity),
      inv_mul_cancel₀ (norm_ne_zero_iff.mpr hx)]
  by_cases hs : (Metric.sphere (0 : Space r) 1).Nonempty
  · obtain ⟨y, hy, hm⟩ := (isCompact_sphere (0 : Space r) 1).exists_isMinOn hs hc.continuousOn
    have hy0 : y ≠ 0 := by
      intro h
      simp [h] at hy
    refine ⟨height B y, hB.2 y hy0, ?_⟩
    intro i x
    by_cases hx : x = 0
    · simp [hx, height]
    have hx0 : 0 < ‖x‖ := norm_pos_iff.mpr hx
    have hl := hm (hn x hx)
    change height B y ≤ height B (‖x‖⁻¹ • x) at hl
    simp only [height, map_smul, LinearMap.smul_apply, smul_eq_mul] at hl
    have hypos := hB.2 y hy0
    have hb : height B y * ‖x‖ ^ 2 ≤ height B x := by
      apply (le_div_iff₀ (show 0 < ‖x‖ ^ 2 by positivity)).mp
      have he : height B x / ‖x‖ ^ 2 = ‖x‖⁻¹ * (‖x‖⁻¹ * B x x) := by
        unfold height
        field_simp <;> ring
      rw [he]
      exact hl
    have hh : |x i| ≤ ‖x‖ := by simpa only [Real.norm_eq_abs] using norm_le_pi_norm x i
    have heq := sq_abs (x i)
    have habs := abs_nonneg (x i)
    have hsq : (x i)^2 ≤ ‖x‖^2 := by nlinarith
    exact (mul_le_mul_of_nonneg_left hsq hypos.le).trans hb
  · refine ⟨1, zero_lt_one, ?_⟩
    intro i x
    have hx : x = 0 := by
      by_contra h
      exact hs ⟨_, hn x h⟩
    simp [hx, height]

lemma face_hull {E : Type*} [AddCommGroup E] [Module ℝ E]
    (s : Set E) (f : E →ₗ[ℝ] ℝ) (b : ℝ) (hs : ∀ x ∈ s, b ≤ f x) :
    (∀ x ∈ convexHull ℝ s, b ≤ f x) ∧
    {x ∈ convexHull ℝ s | f x = b} = convexHull ℝ {x ∈ s | f x = b} := by
  let t : Set E := {x | b ≤ f x ∧ (f x = b → x ∈ convexHull ℝ {x ∈ s | f x = b})}
  have ht : convexHull ℝ s ⊆ t := by
    apply convexHull_min
    · intro x hx
      exact ⟨hs x hx, fun h => subset_convexHull ℝ _ ⟨hx,h⟩⟩
    · intro x hx y hy a c ha hc hac
      obtain ⟨hx1,hx2⟩ := hx
      obtain ⟨hy1,hy2⟩ := hy
      change b ≤ f (a • x + c • y) ∧ _
      simp only [map_add, map_smul, smul_eq_mul]
      constructor
      · calc
          b = (a+c)*b := by rw [hac,one_mul]
          _ = a*b+c*b := by ring
          _ ≤ a*f x+c*f y := add_le_add (mul_le_mul_of_nonneg_left hx1 ha) (mul_le_mul_of_nonneg_left hy1 hc)
      · intro he
        by_cases hza : a = 0
        · have hzc : c = 1 := by linarith
          simpa [hza,hzc] using hy2 (by simpa [hza,hzc] using he)
        by_cases hzc : c = 0
        · have hza' : a = 1 := by linarith
          simpa [hza',hzc] using hx2 (by simpa [hza',hzc] using he)
        have hxa : a * (f x - b) = 0 := by
          have h1 := mul_nonneg ha (sub_nonneg.mpr hx1)
          have h2 := mul_nonneg hc (sub_nonneg.mpr hy1)
          have h3 : a * (f x - b) + c * (f y - b) = 0 := by nlinarith [congrArg (fun k => k*b) hac]
          linarith
        have hyc : c * (f y - b) = 0 := by nlinarith [congrArg (fun k => k*b) hac]
        have hx' : f x = b := sub_eq_zero.mp ((mul_eq_zero.mp hxa).resolve_left hza)
        have hy' : f y = b := sub_eq_zero.mp ((mul_eq_zero.mp hyc).resolve_left hzc)
        exact convex_convexHull ℝ _ (hx2 hx') (hy2 hy') ha hc hac
  refine ⟨fun x hx => (ht hx).1, Subset.antisymm (fun x hx => (ht hx.1).2 hx.2) ?_⟩
  apply convexHull_min
  · exact fun x hx => ⟨subset_convexHull ℝ _ hx.1,hx.2⟩
  · intro x hx y hy a c ha hc hac
    exact ⟨convex_convexHull ℝ _ hx.1 hy.1 ha hc hac, by
      simp only [map_add,map_smul,smul_eq_mul,hx.2,hy.2]
      rw [← add_mul,hac,one_mul]⟩

def contacts (B : Form r) (a : Space r →ₗ[ℝ] ℝ) (b : ℝ) : Set (Space r) :=
  latticePoint '' {z | a (latticePoint z) + b = height B (latticePoint z)}

lemma cell_iff (B : Form r) (P : Set (Space r)) :
    P ∈ lowerCells B ↔ P.Nonempty ∧ ∃ (a : Space r →ₗ[ℝ] ℝ) (b : ℝ),
      (∀ z : Lattice r, a (latticePoint z) + b ≤ height B (latticePoint z)) ∧
      P = convexHull ℝ (contacts B a b) := by
  let s := Set.range fun z : Lattice r => (latticePoint z, height B (latticePoint z))
  have aux (a : Space r →ₗ[ℝ] ℝ) (b : ℝ)
      (h : ∀ z : Lattice r, a (latticePoint z) + b ≤ height B (latticePoint z)) :
      (∀ p ∈ liftedHull B, a p.1 + b ≤ p.2) ∧
      Prod.fst '' {p ∈ liftedHull B | a p.1 + b = p.2} = convexHull ℝ (contacts B a b) := by
    let f := LinearMap.snd ℝ (Space r) ℝ - a.comp (LinearMap.fst ℝ (Space r) ℝ)
    have hf (p : Space r × ℝ) : f p = p.2 - a p.1 := rfl
    have he := face_hull s f b (by rintro _ ⟨z,rfl⟩; rw [hf]; linarith [h z])
    refine ⟨fun p hp => by have hh := he.1 p hp; rw [hf] at hh; linarith, ?_⟩
    have hs : {p ∈ liftedHull B | a p.1 + b = p.2} = {p ∈ convexHull ℝ s | f p = b} := by
      ext p
      change (_ ∧ _) ↔ (_ ∧ _)
      rw [hf]
      constructor <;> rintro ⟨hp,hp'⟩ <;> exact ⟨hp, by linarith⟩
    rw [hs, he.2]
    change (LinearMap.fst ℝ (Space r) ℝ) '' convexHull ℝ _ = _
    rw [LinearMap.image_convexHull]
    congr 1
    ext x
    change (∃ p, (p ∈ s ∧ f p = b) ∧ p.1 = x) ↔ _
    constructor
    · rintro ⟨p,⟨⟨z,rfl⟩,hz⟩,rfl⟩
      refine ⟨z, ?_, rfl⟩
      rw [hf] at hz
      change height B (latticePoint z) - a (latticePoint z) = b at hz
      change a (latticePoint z) + b = height B (latticePoint z)
      linarith
    · rintro ⟨z,hz,rfl⟩
      refine ⟨_,⟨⟨z,rfl⟩, ?_⟩,rfl⟩
      rw [hf]
      change height B (latticePoint z) - a (latticePoint z) = b
      change a (latticePoint z) + b = height B (latticePoint z) at hz
      linarith
  constructor
  · rintro ⟨hne,a,b,h,hP⟩
    have H (z : Lattice r) := h _ (subset_convexHull ℝ s (mem_range_self z))
    exact ⟨hne,a,b,H,hP.trans (aux a b H).2⟩
  · rintro ⟨hne,a,b,h,hP⟩
    exact ⟨hne,a,b,(aux a b h).1,hP.trans (aux a b h).2.symm⟩

lemma lp_add (z w : Lattice r) : latticePoint (z+w) = latticePoint z + latticePoint w := by
  ext i; simp [latticePoint]
lemma lp_neg (z : Lattice r) : latticePoint (-z) = -latticePoint z := by
  ext i; simp [latticePoint]
lemma lp_zero : latticePoint (0 : Lattice r) = 0 := by ext i; simp [latticePoint]

lemma translate_cell (B : Form r) (hB : PositiveSymmetric B) (P : Set (Space r))
    (z : Lattice r) (hP : P ∈ lowerCells B) :
    (fun x => x + latticePoint z) '' P ∈ lowerCells B := by
  rw [cell_iff] at hP ⊢
  obtain ⟨hne,a,b,h,hP⟩ := hP
  let v := latticePoint z
  let a' := a + (2:ℝ) • B v
  let b' := b - a v - height B v
  have he (x : Space r) :
      height B (x+v) - (a' (x+v)+b') = height B x - (a x+b) := by
    unfold a' b' height
    simp only [map_add, LinearMap.add_apply, LinearMap.smul_apply, smul_eq_mul]
    rw [hB.1 x v]
    ring
  have hl (w : Lattice r) : latticePoint (w + -z) + v = latticePoint w := by
    simp [lp_add,lp_neg,v]
  have hc : contacts B a' b' = (fun x => x+v) '' contacts B a b := by
    ext x
    constructor
    · rintro ⟨w,hw,rfl⟩
      refine ⟨latticePoint (w + -z), ⟨w + -z, ?_,rfl⟩,hl w⟩
      have hh := he (latticePoint (w + -z))
      rw [hl] at hh
      change a' (latticePoint w) + b' = height B (latticePoint w) at hw
      change a (latticePoint (w + -z)) + b = height B (latticePoint (w + -z))
      linarith
    · rintro ⟨_,⟨w,hw,rfl⟩,rfl⟩
      refine ⟨w+z,?_,lp_add w z⟩
      change a (latticePoint w) + b = height B (latticePoint w) at hw
      change a' (latticePoint (w+z)) + b' = height B (latticePoint (w+z))
      rw [lp_add]
      exact by linarith [he (latticePoint w)]
  refine ⟨hne.image _,a',b',fun w => ?_,?_⟩
  · have hh := he (latticePoint (w + -z))
    rw [hl] at hh
    linarith [h (w + -z)]
  · rw [hP,hc]
    exact (AffineEquiv.vaddConst ℝ v).toAffineMap.image_convexHull _

lemma box_iff (R : ℕ) (z : Lattice r) :
    z ∈ latticeBox r R ↔ ∀ i, |(z i : ℝ)| ≤ (R : ℝ) := by
  rw [latticeBox,Fintype.mem_piFinset]
  simp only [Finset.mem_Icc,abs_le]
  exact forall_congr' fun i => by
    constructor <;> intro h
    · exact ⟨by exact_mod_cast h.1,by exact_mod_cast h.2⟩
    · exact ⟨by exact_mod_cast h.1,by exact_mod_cast h.2⟩

lemma unit_mem (R : ℕ) (hR : 1 ≤ R) (i : Fin r) :
    (Pi.single i (1:ℤ) : Lattice r) ∈ latticeBox r R := by
  rw [box_iff]
  intro j
  by_cases h : j = i
  · subst j
    simpa using (show (1:ℝ) ≤ R by exact_mod_cast hR)
  · simp [Pi.single_apply,h,Ne.symm h]

lemma bound (B : Form r) (hB : PositiveSymmetric B) (m : ℝ) (R : ℕ)
    (hm : 0 < m) (hco : ∀ (i : Fin r) (x : Space r), m * (x i)^2 ≤ height B x)
    (hR : 1 ≤ R) (hS : (∑ i, height B (unitVector i)) ≤ m * R)
    (a : Space r →ₗ[ℝ] ℝ) (ha : ∀ z ∈ latticeBox r R, a (latticePoint z) ≤ height B (latticePoint z)) :
    ∀ z : Lattice r, z ∉ latticeBox r R → a (latticePoint z) < height B (latticePoint z) := by
  have hunit (i : Fin r) : |a (unitVector i)| ≤ height B (unitVector i) := by
    have hp : latticePoint (Pi.single i (1:ℤ)) = unitVector i := by
      ext j
      by_cases h : j=i
      · subst j; simp [latticePoint,unitVector]
      · simp [latticePoint,unitVector,Pi.single_apply,h,Ne.symm h]
    have hneg : -Pi.single i (1:ℤ) ∈ latticeBox r R := by
      rw [box_iff]
      simpa using (box_iff R _).mp (unit_mem R hR i)
    have h1 := ha _ (unit_mem R hR i)
    have h2 := ha _ hneg
    rw [hp] at h1
    rw [lp_neg,hp,map_neg] at h2
    have hh : height B (-unitVector i) = height B (unitVector i) := by simp [height]
    rw [hh] at h2
    exact abs_le.mpr ⟨by linarith,h1⟩
  intro z hz
  rw [box_iff] at hz
  push_neg at hz
  obtain ⟨j,hj⟩ := hz
  obtain ⟨k,_,hk⟩ := Finset.exists_max_image Finset.univ (fun i => |(z i:ℝ)|) ⟨j,Finset.mem_univ _⟩
  let M := |(z k:ℝ)|
  have hM : (R:ℝ) < M := hj.trans_le (hk j (Finset.mem_univ _))
  have hM0 : 0 < M := lt_of_le_of_lt (Nat.cast_nonneg R) hM
  have hL : a (latticePoint z) ≤ M * ∑ i, height B (unitVector i) := by
    rw [lin_coords,Finset.mul_sum]
    apply Finset.sum_le_sum
    intro i hi
    calc
      _ ≤ |(z i:ℝ) * a (unitVector i)| := le_abs_self _
      _ = |(z i:ℝ)| * |a (unitVector i)| := abs_mul _ _
      _ ≤ M * height B (unitVector i) :=
        mul_le_mul (hk i hi) (hunit i) (abs_nonneg _) hM0.le
  have hQ := hco k (latticePoint z)
  change m * (z k:ℝ)^2 ≤ height B (latticePoint z) at hQ
  rw [← sq_abs (z k:ℝ)] at hQ
  exact hL.trans_lt ((mul_le_mul_of_nonneg_left hS hM0.le).trans_lt
    ((by nlinarith [mul_pos hm (mul_pos hM0 (sub_pos.mpr hM))] : M * (m * R) < m * M^2).trans_le hQ))

lemma anchors (B : Form r) (hB : PositiveSymmetric B) (m : ℝ) (R : ℕ)
    (hm : 0 < m) (hco : ∀ (i : Fin r) (x : Space r), m * (x i)^2 ≤ height B x)
    (hR : 1 ≤ R) (hS : (∑ i, height B (unitVector i)) ≤ m * R) :
    anchored (lowerCells B) = boxCells B R := by
  have eqbox (a : Space r →ₗ[ℝ] ℝ) (ha : ∀ z ∈ latticeBox r R, a (latticePoint z) ≤ height B (latticePoint z)) :
      contacts B a 0 = latticePoint '' {z | z ∈ latticeBox r R ∧ a (latticePoint z) = height B (latticePoint z)} := by
    unfold contacts
    apply congrArg (Set.image latticePoint)
    ext z
    simp only [mem_setOf_eq,add_zero]
    exact ⟨fun h => ⟨by by_contra hn; exact (ne_of_lt (bound B hB m R hm hco hR hS a ha z hn)) h,h⟩,And.right⟩
  ext P
  constructor
  · rintro ⟨hP,h0⟩
    obtain ⟨hne,a,b,h,hP⟩ := (cell_iff B P).mp hP
    have hb : b ≤ 0 := by simpa [lp_zero,height] using h 0
    have hb' : 0 ≤ b := by
      have hs : contacts B a b ⊆ {x | 0 ≤ a x + b} := by
        rintro _ ⟨z,hz,rfl⟩
        change a (latticePoint z) + b = height B (latticePoint z) at hz
        change 0 ≤ a (latticePoint z) + b
        rw [hz]
        exact hnonneg B hB _
      have hh : Convex ℝ {x | 0 ≤ a x + b} := by
        intro x hx y hy c d hc hd hcd
        change 0 ≤ a x + b at hx
        change 0 ≤ a y + b at hy
        change 0 ≤ a (c • x + d • y) + b
        simp only [map_add,map_smul,smul_eq_mul]
        nlinarith
      rw [hP] at h0
      have hv := convexHull_min hs hh h0
      simpa using hv
    have hb0 := le_antisymm hb hb'
    subst b
    have ha : ∀ z ∈ latticeBox r R, a (latticePoint z) ≤ height B (latticePoint z) := by simpa using fun z _ => h z
    exact ⟨a,ha,hP.trans (congrArg (convexHull ℝ) (eqbox a ha))⟩
  · rintro ⟨a,ha,hP⟩
    have hzero : (0 : Space r) ∈ P := by
      rw [hP]
      apply subset_convexHull ℝ _
      refine ⟨0, ⟨(box_iff R 0).2 (by simp),by simp [lp_zero,height]⟩,lp_zero⟩
    refine ⟨(cell_iff B P).mpr ⟨⟨0,hzero⟩,a,0,fun z => ?_,hP.trans (congrArg (convexHull ℝ) (eqbox a ha).symm)⟩,hzero⟩
    simp only [add_zero]
    by_cases hz : z ∈ latticeBox r R
    · exact ha z hz
    · exact (bound B hB m R hm hco hR hS a ha z hz).le

lemma back_translate (z : Lattice r) (P : Set (Space r)) :
    (fun x => x + latticePoint z) '' ((fun x => x + latticePoint (-z)) '' P) = P := by
  rw [Set.image_image]
  simp [lp_neg]

lemma reconstruct (B : Form r) (hB : PositiveSymmetric B) (paving : Set (Set (Space r)))
    (hV : ∀ P ∈ paving, ∃ V : Finset (Lattice r), P = convexHull ℝ (latticePoint '' (V : Set (Lattice r))))
    (ht : ∀ z : Lattice r, ∀ P : Set (Space r), (fun x => x + latticePoint z) '' P ∈ paving ↔ P ∈ paving)
    (he : anchored paving = anchored (lowerCells B)) : paving \ {∅} = lowerCells B := by
  ext P
  constructor
  · rintro ⟨hp,hn⟩
    obtain ⟨V,hV'⟩ := hV P hp
    have hne : P.Nonempty := Set.nonempty_iff_ne_empty.mpr (by simpa using hn)
    have hv : (latticePoint '' (V : Set (Lattice r))).Nonempty := convexHull_nonempty_iff.mp (hV' ▸ hne)
    obtain ⟨_,z,hz,rfl⟩ := hv
    have hzP : latticePoint z ∈ P := hV' ▸ subset_convexHull ℝ _ ⟨z,hz,rfl⟩
    have hA : (fun x => x + latticePoint (-z)) '' P ∈ anchored paving :=
      ⟨(ht _ _).mpr hp,⟨_,hzP,by simp [lp_neg]⟩⟩
    rw [he] at hA
    simpa only [back_translate] using translate_cell B hB _ z hA.1
  · intro hp
    obtain ⟨hne,a,b,h,hP⟩ := (cell_iff B P).mp hp
    have hv : (contacts B a b).Nonempty := convexHull_nonempty_iff.mp (hP ▸ hne)
    obtain ⟨_,z,hz,rfl⟩ := hv
    have hzP : latticePoint z ∈ P := hP ▸ subset_convexHull ℝ _ ⟨z,hz,rfl⟩
    have hA : (fun x => x + latticePoint (-z)) '' P ∈ anchored (lowerCells B) :=
      ⟨translate_cell B hB _ (-z) hp,⟨_,hzP,by simp [lp_neg]⟩⟩
    rw [← he] at hA
    exact ⟨(ht _ _).mp hA.1,by simpa using hne.ne_empty⟩

end OMA.P_mo_130823

open OMA.P_mo_130823

theorem OMA.solution : type_of% @OMA.S_mo_130823.main := by
  intro r paving hV ht
  constructor
  · rintro ⟨B,hB,he⟩
    obtain ⟨m,hm,hco⟩ := coerce B hB
    obtain ⟨N,hN⟩ := exists_nat_ge ((∑ i, height B (unitVector i))/m)
    have hS : (∑ i, height B (unitVector i)) ≤ m * (N+1 : ℕ) := by
      have h := (div_le_iff₀ hm).mp hN
      push_cast
      nlinarith
    refine ⟨B,m,N+1,hB,hm,hco,by omega,hS,?_⟩
    rw [← anchors B hB m (N+1) hm hco (by omega) hS, ← he]
    ext P
    change (_ ∧ _) ↔ ((_ ∧ _) ∧ _)
    constructor
    · rintro ⟨hp,hz⟩
      refine ⟨⟨hp,?_⟩,hz⟩
      intro h
      have h' : P = ∅ := h
      rw [h'] at hz
      exact hz
    · exact fun h => ⟨h.1.1,h.2⟩
  · rintro ⟨B,m,R,hB,hm,hco,hR,hS,he⟩
    refine ⟨B,hB,reconstruct B hB paving hV ht ?_⟩
    rw [he,anchors B hB m R hm hco hR hS]
