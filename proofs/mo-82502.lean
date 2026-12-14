import OMAStatements.S_mo_82502

namespace OMA.S_mo_82502

private theorem rp (t : ℝ) : 0 < rad t := Real.sqrt_pos_of_pos (by positivity)
private theorem rs (t : ℝ) : rad t ^ 2 = 1 + t^2 := Real.sq_sqrt (by positivity)

private theorem dr (t : ℝ) : HasDerivAt rad (t / rad t) t := by
  convert (((hasDerivAt_id' t).pow 2).const_add 1).sqrt (by dsimp; positivity) using 1 <;> try rfl
  simp only [Pi.pow_apply, Nat.cast_ofNat, Nat.reduceSub, pow_one]
  unfold rad
  ring

private theorem da (t : ℝ) : HasDerivAt ash (1 / rad t) t := by
  have h : 0 < t + rad t := by nlinarith [rs t, rp t]
  convert ((hasDerivAt_id' t).add (dr t)).log h.ne' using 1 <;> try rfl
  simp only [Pi.add_apply]
  have ht := (rp t).ne'
  field_simp
  exact add_comm _ _

private theorem df (t : ℝ) : HasDerivAt f (ash t) t := by
  convert ((hasDerivAt_id' t).mul (da t)).sub (dr t) using 1 <;> try rfl
  ring

private theorem dg (t : ℝ) : HasDerivAt g (rad t) t := by
  convert (((hasDerivAt_id' t).mul (dr t)).add (da t)).div_const 2 using 1 <;> try rfl
  have ht := (rp t).ne'
  field_simp
  nlinarith [rs t]

private theorem dv (r s c b t : ℝ) (hc : 0 < c) :
    HasDerivAt (vel r s c b) (acc r s c b t) t := by
  have dl : HasDerivAt (fun u => b+c*u) c t := by
    simpa using! ((hasDerivAt_id' t).const_mul c).const_add b
  convert ((((da _).comp t dl).const_mul r).add
    (((dr _).comp t dl).const_mul s)).div_const c using 1 <;> try rfl
  unfold acc
  have ht := (rp (b+c*t)).ne'
  field_simp

private theorem dp (r s c b t : ℝ) (hc : 0 < c) :
    HasDerivAt (pos r s c b) (vel r s c b t) t := by
  have dl : HasDerivAt (fun u => b+c*u) c t := by
    simpa using! ((hasDerivAt_id' t).const_mul c).const_add b
  convert ((((df _).comp t dl).const_mul r).add
    (((dg _).comp t dl).const_mul s)).div_const (c^2) using 1 <;> try rfl
  unfold vel
  field_simp

private theorem constant {T : ℝ} (hT : 0 ≤ T) (y : ℝ → ℝ)
    (hy : ∀ t ∈ Set.Icc 0 T, HasDerivAt y 0 t) (u : ℝ) (hu : u ∈ Set.Icc 0 T) :
    y u = y 0 := by
  have h := Convex.norm_image_sub_le_of_norm_hasDerivWithin_le
    (f := y) (f' := fun _ => (0 : ℝ)) (C := 0)
    (fun t ht => (hy t ht).hasDerivWithinAt) (fun _ _ => by simp)
    (convex_Icc 0 T) (Set.left_mem_Icc.mpr hT) hu
  simpa [sub_eq_zero] using h

end OMA.S_mo_82502

open OMA.S_mo_82502 Finset

theorem OMA.solution : type_of% @OMA.S_mo_82502.main := by
  intro r s c b T x₀ v₀ x₁ v₁ hc hT
  let V := vel r s c b
  let X := pos r s c b
  let d := v₀ - V 0
  have de (t : ℝ) : HasDerivAt (fun u => X u + d*u) (V t + d) t := by
    simpa [X, V] using! (dp r s c b t hc).add ((hasDerivAt_id' t).const_mul d)
  constructor
  · rintro ⟨x,v,hx,hv,ex,ev,h⟩
    have H (t : ℝ) (ht : t ∈ Set.Icc 0 T) : v t = V t + d := by
      have q := constant hT (fun u => v u - V u) (fun u hu => by
        simpa [V] using! (h u hu).2.sub (dv r s c b u hc)) t ht
      dsimp [d] at *
      linarith
    have e := constant hT (fun u => x u - (X u + d*u)) (fun u hu => by
      simpa [H u hu] using! (h u hu).1.sub (de u)) T (Set.right_mem_Icc.mpr hT)
    have U := H T (Set.right_mem_Icc.mpr hT)
    dsimp [d,V,X] at e U
    constructor <;> linarith
  · rintro ⟨hv,hx⟩
    refine ⟨fun t => X t + d*t + (x₀-X 0), fun t => V t + d, ?_, ?_, ?_, ?_, ?_⟩
    · ring
    · dsimp [d]; ring
    · dsimp [d,V,X]; linarith
    · dsimp [d,V]; linarith
    · intro t _
      exact ⟨(de t).add_const _, (dv r s c b t hc).add_const _⟩
