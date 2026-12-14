import OMAStatements.S_mo_193415
import Mathlib
-- Credit: @pankajarm

open OMA.S_mo_193415

namespace OMA.X193415

variable {D : YoungDiagram}

lemma shift_apply' (g : BoxPerm D) (v : Vectors D) (t : TabloidLabel D) :
    shift g v t = v (t ∘ g) := rfl

lemma shift_mul' (g h : BoxPerm D) (v : Vectors D) :
    shift (g * h) v = shift g (shift h v) := rfl

open Classical in
lemma average_apply' (H : Subgroup (BoxPerm D)) (v : Vectors D) :
    average H v = ∑ h : H, shift h.val v := by
  unfold average
  exact LinearMap.sum_apply _ _ _

open Classical in
lemma average_shift_of_mem (H : Subgroup (BoxPerm D)) {g : BoxPerm D} (hg : g ∈ H)
    (v : Vectors D) : average H (shift g v) = average H v := by
  rw [average_apply', average_apply']
  simp_rw [← shift_mul']
  exact Fintype.sum_equiv (Equiv.mulRight (⟨g, hg⟩ : H)) _ _ (fun h => rfl)

lemma inter_trivial {g : BoxPerm D} (h1 : g ∈ rowGroup D) (h2 : g ∈ colGroup D) :
    g = 1 := by
  ext p : 1
  apply Subtype.ext
  apply Prod.ext
  · exact h1 p
  · exact h2 p

open Classical in
lemma polytabloid_apply' (t : TabloidLabel D) : polytabloid D t =
    ∑ c : colGroup D, if t = row ∘ c.val then
      (((Equiv.Perm.sign c.val : ℤˣ) : ℤ) : ℂ) else 0 := rfl

lemma sign_sq (c : BoxPerm D) :
    (((Equiv.Perm.sign c : ℤˣ) : ℤ) : ℂ) * (((Equiv.Perm.sign c : ℤˣ) : ℤ) : ℂ) = 1 := by
  rw [← Int.cast_mul, ← Units.val_mul, Int.units_mul_self]
  simp

open Classical in
lemma shift_col {c : BoxPerm D} (hc : c ∈ colGroup D) :
    shift c (polytabloid D) = (((Equiv.Perm.sign c : ℤˣ) : ℤ) : ℂ) • polytabloid D := by
  funext t
  simp only [shift_apply', polytabloid_apply', Pi.smul_apply, smul_eq_mul, Finset.mul_sum]
  refine Fintype.sum_equiv (Equiv.mulRight (⟨c, hc⟩ : colGroup D)).symm _ _ ?_
  intro c'
  have hcond : (t ∘ ⇑c = row ∘ ⇑c'.val) ↔
      (t = row ∘ ⇑((Equiv.mulRight (⟨c, hc⟩ : colGroup D)).symm c').val) := by
    simp only [Equiv.coe_mulRight, Equiv.mulRight_symm, Subgroup.coe_mul,
      Subgroup.coe_inv]
    constructor
    · intro h
      funext p
      have := congrFun h (c⁻¹ p)
      simpa using this
    · intro h
      funext p
      rw [h]
      simp
  have hsg : (((Equiv.Perm.sign ((Equiv.mulRight (⟨c, hc⟩ : colGroup D)).symm c').val
      : ℤˣ) : ℤ) : ℂ) = (((Equiv.Perm.sign c'.val : ℤˣ) : ℤ) : ℂ) *
        (((Equiv.Perm.sign c : ℤˣ) : ℤ) : ℂ) := by
    simp only [Equiv.mulRight_symm, Equiv.coe_mulRight, Subgroup.coe_mul,
      Subgroup.coe_inv, Equiv.Perm.sign_mul, Equiv.Perm.sign_inv, Units.val_mul,
      Int.cast_mul]
  by_cases h : t ∘ ⇑c = row ∘ ⇑c'.val
  · rw [if_pos h, if_pos (hcond.1 h), hsg, ← mul_assoc, mul_comm _ (((Equiv.Perm.sign c'.val
      : ℤˣ) : ℤ) : ℂ), mul_assoc, sign_sq, mul_one]
  · rw [if_neg h, if_neg (fun h' => h (hcond.2 h')), mul_zero]

open Classical in
lemma avg_poly_ne : average (rowGroup D) (polytabloid D) ≠ 0 := by
  intro h
  have h1 := congrFun h row
  rw [average_apply', Finset.sum_apply] at h1
  have h2 : ∀ r : rowGroup D, shift r.val (polytabloid D) row = 1 := by
    intro r
    rw [shift_apply']
    have hr : (row ∘ ⇑r.val : TabloidLabel D) = row := funext fun p => r.2 p
    rw [hr, polytabloid_apply', Finset.sum_eq_single (1 : colGroup D)]
    · simp
    · intro c _ hc
      rw [if_neg]
      intro hc'
      apply hc
      apply Subtype.ext
      apply inter_trivial _ c.2
      intro p
      exact (congrFun hc' p).symm
    · simp
  simp only [h2, Finset.sum_const, Finset.card_univ, nsmul_eq_mul, mul_one,
    Pi.zero_apply] at h1
  exact absurd h1 (by exact_mod_cast Fintype.card_ne_zero)

open Classical in
noncomputable def kfun (h : BoxPerm D) : ℤ :=
  ∑ c : colGroup D, if h * c.val⁻¹ ∈ rowGroup D then ((Equiv.Perm.sign c.val : ℤˣ) : ℤ) else 0

open Classical in
lemma kfun_eq {h : BoxPerm D} (c0 : colGroup D) (hc0 : h * c0.val⁻¹ ∈ rowGroup D) :
    kfun h = ((Equiv.Perm.sign c0.val : ℤˣ) : ℤ) := by
  unfold kfun
  rw [Finset.sum_eq_single c0]
  · rw [if_pos hc0]
  · intro c _ hc
    rw [if_neg]
    intro hc'
    apply hc
    have hm : c0.val * c.val⁻¹ ∈ rowGroup D := by
      have := (rowGroup D).mul_mem ((rowGroup D).inv_mem hc0) hc'
      simpa [mul_assoc] using this
    have hm2 : c0.val * c.val⁻¹ ∈ colGroup D := (colGroup D).mul_mem c0.2 ((colGroup D).inv_mem c.2)
    have := inter_trivial hm hm2
    apply Subtype.ext
    exact (mul_inv_eq_one.1 this).symm
  · simp

lemma sumA (S : Finset ℕ) : (∑ i ∈ Finset.range S.card, i ≤ ∑ i ∈ S, i) ∧
    (∀ s ∈ S, S.card ≤ s → ∑ i ∈ Finset.range S.card, i < ∑ i ∈ S, i) := by
  induction S using Finset.induction_on_max with
  | empty => simp
  | insert a T hT ih =>
    have haT : a ∉ T := fun h => lt_irrefl a (hT a h)
    have hcard : T.card ≤ a := by
      have : T ⊆ Finset.range a := fun x hx => Finset.mem_range.2 (hT x hx)
      simpa using Finset.card_le_card this
    rw [Finset.card_insert_of_notMem haT, Finset.sum_range_succ, Finset.sum_insert haT]
    refine ⟨by omega, fun s hs hle => ?_⟩
    have : s ≤ a := by
      rcases Finset.mem_insert.1 hs with h | h
      · omega
      · exact (hT s h).le
    omega

lemma comb (f : BoxPerm D) (hinj : ∀ x y, row (f x) = row (f y) → col x = col y → x = y) :
    ∀ x : Box D, (row (f x), col x) ∈ D.cells := by
  classical
  by_contra hcon
  push Not at hcon
  obtain ⟨x0, hx0⟩ := hcon
  let X : ℕ → Finset (Box D) := fun j => Finset.univ.filter (fun x => col x = j)
  have hcol : ∀ j, (∑ x ∈ X j, row x ≤ ∑ x ∈ X j, row (f x)) ∧
      (j = col x0 → ∑ x ∈ X j, row x < ∑ x ∈ X j, row (f x)) := by
    intro j
    have hinjr : Set.InjOn row (X j : Set (Box D)) := by
      intro x hx y hy hxy
      simp only [X, Finset.coe_filter, Finset.mem_univ, true_and, Set.mem_ofPred_eq] at hx hy
      apply Subtype.ext
      exact Prod.ext hxy (by simp only [col] at hx hy; rw [hx, hy])
    have himg : (X j).image row = Finset.range (D.colLen j) := by
      ext i
      simp only [X, Finset.mem_image, Finset.mem_filter, Finset.mem_univ, true_and,
        Finset.mem_range]
      constructor
      · rintro ⟨x, hx, rfl⟩
        have := x.2
        rw [YoungDiagram.mem_cells] at this
        have hxv : x.val = (row x, j) := by rw [← hx]; rfl
        rw [hxv] at this
        exact YoungDiagram.mem_iff_lt_colLen.1 this
      · intro hi
        refine ⟨⟨(i, j), (YoungDiagram.mem_cells _).2 (YoungDiagram.mem_iff_lt_colLen.2 hi)⟩, rfl, rfl⟩
    have hcard : (X j).card = D.colLen j := by
      rw [← Finset.card_image_of_injOn hinjr, himg, Finset.card_range]
    have h1 : ∑ x ∈ X j, row x = ∑ i ∈ Finset.range (X j).card, i := by
      rw [← Finset.sum_image (f := fun i : ℕ => i) hinjr, himg, hcard]
    have hinjf : Set.InjOn (fun x => row (f x)) (X j : Set (Box D)) := by
      intro x hx y hy hxy
      simp only [X, Finset.coe_filter, Finset.mem_univ, true_and, Set.mem_ofPred_eq] at hx hy
      exact hinj x y hxy (by rw [hx, hy])
    have h2 : ∑ x ∈ X j, row (f x) = ∑ i ∈ (X j).image (fun x => row (f x)), i :=
      (Finset.sum_image (f := fun i : ℕ => i) hinjf).symm
    have hc : ((X j).image (fun x => row (f x))).card = (X j).card :=
      Finset.card_image_of_injOn hinjf
    obtain ⟨A1, A2⟩ := sumA ((X j).image (fun x => row (f x)))
    rw [hc] at A1 A2
    refine ⟨by rw [h1, h2]; exact A1, fun hj => ?_⟩
    rw [h1, h2]
    apply A2 (row (f x0))
    · exact Finset.mem_image_of_mem _ (by simp [X, hj])
    · rw [hcard, hj]
      by_contra hlt
      exact hx0 ((YoungDiagram.mem_cells _).2 (YoungDiagram.mem_iff_lt_colLen.2 (by omega)))
  have hmaps : ∀ x ∈ (Finset.univ : Finset (Box D)), col x ∈ Finset.univ.image col :=
    fun x _ => Finset.mem_image_of_mem col (Finset.mem_univ x)
  have e1 := Finset.sum_fiberwise_of_maps_to hmaps row
  have e2 := Finset.sum_fiberwise_of_maps_to hmaps (fun x => row (f x))
  have e3 : ∑ x, row (f x) = ∑ x, row x := Equiv.sum_comp f row
  have hlt : ∑ j ∈ Finset.univ.image col, ∑ x ∈ X j, row x <
      ∑ j ∈ Finset.univ.image col, ∑ x ∈ X j, row (f x) :=
    Finset.sum_lt_sum (fun j _ => (hcol j).1)
      ⟨col x0, Finset.mem_image_of_mem _ (Finset.mem_univ _), (hcol _).2 rfl⟩
  simp only [X] at hlt
  omega

lemma pai (f : BoxPerm D) (x : Box D) : f (f⁻¹ x) = x := Equiv.apply_symm_apply f x
lemma pia (f : BoxPerm D) (x : Box D) : f⁻¹ (f x) = x := Equiv.symm_apply_apply f x

open Classical in
lemma key (h : BoxPerm D) :
    average (rowGroup D) (shift h (polytabloid D)) =
      ((kfun h : ℤ) : ℂ) • average (rowGroup D) (polytabloid D) := by
  by_cases hex : ∃ c0 : colGroup D, h * c0.val⁻¹ ∈ rowGroup D
  · obtain ⟨c0, hc0⟩ := hex
    rw [kfun_eq c0 hc0]
    have : h = (h * c0.val⁻¹) * c0.val := by group
    rw [this, shift_mul', average_shift_of_mem _ hc0, shift_col c0.2, map_smul]
  · have hk : kfun h = 0 := by
      unfold kfun
      apply Finset.sum_eq_zero
      intro c _
      rw [if_neg]
      exact fun hc => hex ⟨c, hc⟩
    rw [hk, Int.cast_zero, zero_smul]
    have hpq : ∃ p q : Box D, p ≠ q ∧ row p = row q ∧ col (h⁻¹ p) = col (h⁻¹ q) := by
      by_contra hno
      push Not at hno
      apply hex
      have hinj : ∀ x y, row (h x) = row (h y) → col x = col y → x = y := by
        intro x y h1 h2
        by_contra hxy
        exact hno (h x) (h y) (fun e => hxy (h.injective e)) h1 (by simpa using h2)
      let φ : Box D → Box D := fun x => ⟨(row (h x), col x), comb h hinj x⟩
      have hφ : Function.Injective φ := by
        intro x y hxy
        have h1 : row (h x) = row (h y) := by
          have := congrArg (fun z : Box D => z.val.1) hxy
          exact this
        have h2 : col x = col y := by
          have := congrArg (fun z : Box D => z.val.2) hxy
          exact this
        exact hinj x y h1 h2
      let c0 : BoxPerm D := Equiv.ofBijective φ (Finite.injective_iff_bijective.1 hφ)
      have hc0 : c0 ∈ colGroup D := fun x => rfl
      refine ⟨⟨c0, hc0⟩, ?_⟩
      intro p
      show row (h (c0⁻¹ p)) = row p
      have : c0 (c0⁻¹ p) = p := pai c0 p
      conv_rhs => rw [← this]
      rfl
    obtain ⟨p, q, hpq, hrow, hcol⟩ := hpq
    have ht : Equiv.swap p q ∈ rowGroup D := by
      intro z
      rcases eq_or_ne z p with rfl | hzp
      · rw [Equiv.swap_apply_left]; exact hrow.symm
      rcases eq_or_ne z q with rfl | hzq
      · rw [Equiv.swap_apply_right]; exact hrow
      rw [Equiv.swap_apply_of_ne_of_ne hzp hzq]
    have hc : Equiv.swap (h⁻¹ p) (h⁻¹ q) ∈ colGroup D := by
      intro z
      rcases eq_or_ne z (h⁻¹ p) with rfl | hzp
      · rw [Equiv.swap_apply_left]; exact hcol.symm
      rcases eq_or_ne z (h⁻¹ q) with rfl | hzq
      · rw [Equiv.swap_apply_right]; exact hcol
      rw [Equiv.swap_apply_of_ne_of_ne hzp hzq]
    have hconj : Equiv.swap p q * h = h * Equiv.swap (h⁻¹ p) (h⁻¹ q) := by
      have := Equiv.swap_apply_apply h (h⁻¹ p) (h⁻¹ q)
      simp only [pai] at this
      rw [this]
      group
    have hsc : (((Equiv.Perm.sign (Equiv.swap (h⁻¹ p) (h⁻¹ q)) : ℤˣ) : ℤ) : ℂ) = -1 := by
      rw [Equiv.Perm.sign_swap (fun e => hpq (h⁻¹.injective e))]
      simp
    have hx : average (rowGroup D) (shift h (polytabloid D)) =
        -average (rowGroup D) (shift h (polytabloid D)) := by
      calc average (rowGroup D) (shift h (polytabloid D))
          = average (rowGroup D) (shift (Equiv.swap p q) (shift h (polytabloid D))) :=
            (average_shift_of_mem _ ht _).symm
        _ = average (rowGroup D) (shift h (shift (Equiv.swap (h⁻¹ p) (h⁻¹ q))
              (polytabloid D))) := by rw [← shift_mul', hconj, shift_mul']
        _ = _ := by rw [shift_col hc, hsc, map_smul, map_smul, neg_one_smul]
    funext t
    have := congrFun hx t
    simp only [Pi.neg_apply, Pi.zero_apply] at this ⊢
    linear_combination this / 2

def tr (hD : D.transpose = D) : BoxPerm D where
  toFun p := ⟨p.val.swap, by
    have := (YoungDiagram.mem_transpose (μ := D) (c := p.val.swap)).2
      (by simpa using ((YoungDiagram.mem_cells _).1 p.2))
    rw [hD] at this
    exact (YoungDiagram.mem_cells _).2 this⟩
  invFun p := ⟨p.val.swap, by
    have := (YoungDiagram.mem_transpose (μ := D) (c := p.val.swap)).2
      (by simpa using ((YoungDiagram.mem_cells _).1 p.2))
    rw [hD] at this
    exact (YoungDiagram.mem_cells _).2 this⟩
  left_inv p := by simp
  right_inv p := by simp

lemma conj_mem (hD : D.transpose = D) (g : BoxPerm D) :
    g ∈ rowGroup D ↔ (MulAut.conj (tr hD)) g ∈ colGroup D := by
  constructor
  · intro hg p
    exact hg _
  · intro hg p
    have := hg (tr hD p)
    simp only [MulAut.conj_apply, Equiv.Perm.mul_apply, pia] at this
    exact this

open Classical in
lemma avgC_eq (hD : D.transpose = D) (v : Vectors D) :
    average (colGroup D) v = shift (tr hD) (average (rowGroup D) (shift (tr hD)⁻¹ v)) := by
  rw [average_apply', average_apply', map_sum]
  simp_rw [← shift_mul']
  symm
  refine Fintype.sum_equiv (Equiv.subtypeEquiv (MulAut.conj (tr hD)).toEquiv (conj_mem hD))
    _ _ (fun r => ?_)
  simp [mul_assoc]

open Classical in
lemma sf_eq (hD : D.transpose = D) :
    signedFillings D = ∑ r : rowGroup D, kfun (tr hD * r.val) := by
  unfold signedFillings kfun
  refine Finset.sum_congr rfl (fun r _ => Finset.sum_congr rfl (fun c _ => ?_))
  apply if_congr _ rfl rfl
  constructor
  · intro h p
    have := congrFun h (c.val⁻¹ p)
    simp only [Function.comp_apply, pai] at this
    exact this
  · intro h
    funext q
    have := h (c.val q)
    simp only [Equiv.Perm.mul_apply, pia] at this
    exact this

open Classical in
lemma kfun_one : kfun (1 : BoxPerm D) = 1 := by
  rw [kfun_eq (1 : colGroup D) (by simp only [OneMemClass.coe_one, inv_one, mul_one]; exact
    (rowGroup D).one_mem)]
  simp

theorem sol (D : YoungDiagram) (hD : D.transpose = D) :
    NonzeroOnSpecht D ↔ signedFillings D ≠ 0 := by
  classical
  have hK : average (rowGroup D) (shift (tr hD) (average (rowGroup D) (polytabloid D))) =
      ((∑ r : rowGroup D, kfun (tr hD * r.val) : ℤ) : ℂ) •
        average (rowGroup D) (polytabloid D) := by
    conv_lhs => rw [average_apply' (rowGroup D) (polytabloid D)]
    rw [map_sum, map_sum]
    simp_rw [← shift_mul', key]
    rw [← Finset.sum_smul]
    push_cast
    rfl
  have hcomp : ∀ g, average (rowGroup D) (average (colGroup D) (shift g (polytabloid D))) =
      ((kfun ((tr hD)⁻¹ * g) * ∑ r : rowGroup D, kfun (tr hD * r.val) : ℤ) : ℂ) •
        average (rowGroup D) (polytabloid D) := by
    intro g
    rw [avgC_eq hD, ← shift_mul', key, map_smul, map_smul, hK, smul_smul]
    push_cast
    rfl
  rw [sf_eq hD]
  constructor
  · rintro ⟨v, hv, hne⟩ hzero
    apply hne
    have : specht D ≤ LinearMap.ker ((average (rowGroup D)).comp (average (colGroup D))) := by
      rw [specht, Submodule.span_le]
      rintro _ ⟨g, rfl⟩
      simp only [SetLike.mem_coe, LinearMap.mem_ker, LinearMap.comp_apply]
      rw [hcomp, hzero, mul_zero, Int.cast_zero, zero_smul]
    have := this hv
    simpa using this
  · intro hne
    refine ⟨shift (tr hD) (polytabloid D), Submodule.subset_span ⟨tr hD, rfl⟩, ?_⟩
    rw [hcomp, inv_mul_cancel, kfun_one, one_mul]
    exact smul_ne_zero (by exact_mod_cast hne) avg_poly_ne

end OMA.X193415

theorem OMA.solution : type_of% @OMA.S_mo_193415.main := OMA.X193415.sol
