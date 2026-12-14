import OMAStatements.S_mo_331571

open Set Metric Filter
open scoped Topology
noncomputable section
namespace OMA.S_mo_331571

section
variable {n : ℕ}

theorem direction_affine (i : Fin n) (u : Space n → ℝ) (x : Space n) (a b c : ℝ) :
    direction i (fun y => a + b * (u y - c)) x = b * direction i u x := by
  simp only [direction,deriv_const_add,deriv_const_mul_field,deriv_sub_const]

theorem direction_mul (i : Fin n) (u : Space n → ℝ) (x : Space n) (k : ℝ) :
    direction i (fun y => k * u y) x = k * direction i u x := by
  simp only [direction,deriv_const_mul_field]

theorem spatial_affine (a : Space n → Fin n → Fin n → ℝ) (b : Space n → Fin n → ℝ)
    (u : Space n → ℝ) (x : Space n) (k M : ℝ) :
    spatial a b (fun y => 1 + k * (u y - M)) x = k * spatial a b u x := by
  have h (j : Fin n) : direction j (fun y => 1 + k * (u y - M)) = fun y => k * direction j u y :=
    funext fun y => direction_affine j u y 1 k M
  simp only [spatial,h,direction_mul,mul_add,Finset.mul_sum]
  congr 1 <;> apply Finset.sum_congr rfl <;> intro i _
  · apply Finset.sum_congr rfl; intro j _; ring
  · ring

theorem lift_time (u : Space n → ℝ) (M : ℝ) (x : Space n) (t : ℝ) :
    deriv (fun s => lift u M (x,s)) t = Real.exp t * (u x-M) := by
  exact ((Real.hasDerivAt_exp t).mul_const (u x-M) |>.const_add (1:ℝ)).deriv

theorem cylinder_lift (a : Space n → Fin n → Fin n → ℝ) (b : Space n → Fin n → ℝ)
    (c u : Space n → ℝ) (M : ℝ) (x : Space n) (t : ℝ) :
    cylinderOperator a b c (lift u M) (x,t) = Real.exp t * (operator a b c u x-c x*M) := by
  have ht : deriv (fun s => lift u M (x,s)) = fun s => Real.exp s*(u x-M) := funext (lift_time u M x)
  change spatial a b (fun y => 1 + Real.exp t*(u y - M)) x +
    deriv (deriv (fun s => lift u M (x,s))) t + (c x-1)*deriv (fun s => lift u M (x,s)) t = _
  rw [spatial_affine,ht,((Real.hasDerivAt_exp t).mul_const (u x-M)).deriv]
  unfold operator; ring

theorem lift_regular {D : Set (Space n)} {u : Space n → ℝ} (M : ℝ)
    (hu : ContDiffOn ℝ 2 u D) :
    ContDiffOn ℝ 2 (lift u M) (D ×ˢ (univ : Set ℝ)) := by
  apply contDiffOn_const.add
  apply (Real.contDiff_exp.comp contDiff_snd).contDiffOn.mul
  exact (hu.comp contDiff_fst.contDiffOn (fun _ hz => hz.1)).sub contDiffOn_const

theorem cylinder_elliptic (a : Fin n → Fin n → ℝ) {lo : ℝ} (hlo : 0 < lo)
    (ha : ∀ v : Space n, lo * (∑ i, (v i)^2) ≤ ∑ i, ∑ j, a i j * v i * v j) :
    0 < min lo 1 ∧ ∀ (v : Space n) (s : ℝ),
      min lo 1 * ((∑ i, (v i)^2)+s^2) ≤ (∑ i, ∑ j, a i j * v i * v j)+s^2 := by
  refine ⟨lt_min hlo zero_lt_one,fun v s => ?_⟩
  rw [mul_add]
  exact add_le_add ((mul_le_mul_of_nonneg_right (min_le_left _ _) (Finset.sum_nonneg fun i _ => sq_nonneg (v i))).trans (ha v))
    (by simpa only [one_mul] using (mul_le_mul_of_nonneg_right (min_le_right lo 1) (sq_nonneg s)))
end

section
variable {n : ℕ}

theorem local_constancy {D : Set (Space n)} (hD : IsOpen D)
    {a : Space n → Fin n → Fin n → ℝ} {b : Space n → Fin n → ℝ} {c u : Space n → ℝ}
    (hs : smoller D a b c) (hu : ContDiffOn ℝ 2 u D)
    (hc : ∀ x ∈ D, c x ≤ 0) (hL : ∀ x ∈ D, 0 ≤ operator a b c u x)
    {M : ℝ} (hM : 0 ≤ M) (hm : ∀ x ∈ D, u x ≤ M) :
    IsOpen (D ∩ u ⁻¹' {M}) := by
  apply Metric.isOpen_iff.mpr
  rintro x ⟨hx,hxM⟩
  change u x = M at hxM
  obtain ⟨r,hr,hrD⟩ := Metric.nhds_basis_closedBall.mem_iff.mp (hD.mem_nhds hx)
  refine ⟨r,hr,?_⟩
  have hd : closedCylinder x r ⊆ D ×ˢ (univ : Set ℝ) := fun z hz => ⟨hrD hz.1,mem_univ _⟩
  have hi : cylinder x r ⊆ D ×ˢ (univ : Set ℝ) :=
    fun z hz => ⟨hrD (ball_subset_closedBall hz.1),mem_univ _⟩
  have hz : (x,(0:ℝ)) ∈ cylinder x r := ⟨mem_ball_self hr,by constructor <;> norm_num⟩
  have hxv : lift u M (x,0) = 1 := by simp [lift,hxM]
  have hreg := lift_regular M hu
  have hconst := hs x r hr hrD (lift u M) (hreg.mono hi) (hreg.continuousOn.mono hd)
    (fun z hz' => by
      rw [show cylinderOperator a b c (lift u M) z = _ from cylinder_lift a b c u M z.1 z.2]
      exact mul_nonneg (Real.exp_pos _).le (sub_nonneg.mpr ((mul_nonpos_of_nonpos_of_nonneg (hc _ (hd hz').1) hM).trans (hL _ (hd hz').1))))
    (x,0) hz (hxv.symm ▸ zero_lt_one)
    (fun z hz' => by
      rw [hxv]; unfold lift
      have h := mul_nonpos_of_nonneg_of_nonpos (Real.exp_pos z.2).le (sub_nonpos.mpr (hm _ (hd hz').1))
      linarith)
  intro y hy
  have hyz : (y,(0:ℝ)) ∈ cylinder x r := ⟨hy,hz.2⟩
  refine ⟨(hi hyz).1,?_⟩
  have hh := (hconst (y,0) hyz).trans hxv
  change u y = M
  simp only [lift,Real.exp_zero,one_mul] at hh
  linarith

theorem han_lin {D : Set (Space n)} (hD : IsOpen D) (hconn : IsPreconnected D)
    {a : Space n → Fin n → Fin n → ℝ} {b : Space n → Fin n → ℝ} {c u : Space n → ℝ}
    (hs : smoller D a b c) (hu : ContDiffOn ℝ 2 u D)
    (hc : ∀ x ∈ D, c x ≤ 0) (hL : ∀ x ∈ D, 0 ≤ operator a b c u x)
    {p : Space n} (hp : p ∈ D) (hp0 : 0 ≤ u p) (hm : ∀ x ∈ D, u x ≤ u p) :
    ∀ x ∈ D, u x = u p := by
  let U := D ∩ u ⁻¹' {u p}
  let V := D ∩ u ⁻¹' Iio (u p)
  have ho : IsOpen U := local_constancy hD hs hu hc hL hp0 hm
  have hv : IsOpen V := hu.continuousOn.isOpen_inter_preimage hD isOpen_Iio
  have cover : D ⊆ U ∪ V := by
    intro x hx
    rcases (hm x hx).lt_or_eq with h|h
    · exact Or.inr ⟨hx,h⟩
    · exact Or.inl ⟨hx,h⟩
  intro x hx
  by_contra hne
  obtain ⟨z,_,hz,hz'⟩ := hconn U V ho hv cover ⟨p,hp,hp,rfl⟩ ⟨x,hx,hx,lt_of_le_of_ne (hm x hx) hne⟩
  exact (ne_of_lt hz'.2) hz.2
end

section
variable {n : ℕ}

theorem operator_laplace (u : Space n → ℝ) (x : Space n) :
    operator (fun _ i j => if i = j then 1 else 0) (fun _ _ => 0) (fun _ => -2) u x =
      laplace u x - 2*u x := by
  simp [operator,spatial,laplace,ite_mul,sub_eq_add_neg]

theorem direction_of_constant {D : Set (Space n)} (hD : IsOpen D) {u : Space n → ℝ} {M : ℝ}
    (hu : ∀ y ∈ D, u y = M) (i : Fin n) {x : Space n} (hx : x ∈ D) : direction i u x = 0 := by
  have hcont : Continuous (fun s : ℝ => x + s • (Pi.single i (1:ℝ) : Space n)) := by fun_prop
  have hne : ∀ᶠ s : ℝ in 𝓝 0, x + s • (Pi.single i (1:ℝ) : Space n) ∈ D :=
    hcont.continuousAt.preimage_mem_nhds (hD.mem_nhds (by simpa using hx))
  have he : (fun s : ℝ => u (x + s • Pi.single i 1)) =ᶠ[𝓝 0] fun _ => M := hne.mono fun s hs => hu _ hs
  unfold direction
  rw [he.deriv_eq,deriv_const]

theorem strictly_negative {D : Set (Space n)} (hD : IsOpen D) (hconn : IsPreconnected D)
    (hcompact : IsCompact (closure D)) {u : Space n → ℝ} (hu : ContDiffOn ℝ 2 u D)
    (hcont : ContinuousOn u (closure D)) (hbd : ∀ y ∈ frontier D, u y = 0)
    (hs : smoller D (fun _ i j => if i = j then 1 else 0) (fun _ _ => 0) (fun _ => -2))
    (hpde : ∀ y ∈ D, laplace u y - 2*u y = Real.exp (u y)) :
    ∀ x ∈ D, u x < 0 := by
  classical
  intro x hx
  by_contra! hnx
  obtain ⟨q,hq,hm⟩ := hcompact.exists_isMaxOn ⟨x,subset_closure hx⟩ hcont
  have hqx := hm (subset_closure hx)
  have bad (p : Space n) (hp : p ∈ D) (hpn : 0 ≤ u p) (hpm : ∀ y ∈ D, u y ≤ u p) : False := by
    have he := han_lin hD hconn hs hu (fun _ _ => by norm_num) (fun y hy => by
      rw [operator_laplace,hpde y hy];exact (Real.exp_pos _).le) hp hpn hpm
    have hΔ : laplace u p = 0 := by
      apply Finset.sum_eq_zero
      intro i _
      exact direction_of_constant hD (fun y hy => direction_of_constant hD he i hy) i hp
    have hp' := hpde p hp
    rw [hΔ] at hp'
    linarith [Real.exp_pos (u p)]
  by_cases hqi : q ∈ D
  · exact bad q hqi (hnx.trans hqx) (fun y hy => hm (subset_closure hy))
  · have hqf : q ∈ frontier D := by
      rw [frontier,hD.interior_eq];exact ⟨hq,hqi⟩
    have hq0 := hbd q hqf
    exact bad x hx hnx (fun y hy => (hm (subset_closure hy)).trans (hq0 ▸ hnx))
end

section
variable {n : ℕ}

theorem cylinder_domain (x : Space n) {r : ℝ} (hr : 0 < r) :
    IsOpen (cylinder x r) ∧ IsPreconnected (cylinder x r) ∧
    closure (cylinder x r) = closedCylinder x r := by
  refine ⟨isOpen_ball.prod isOpen_Ioo,isPreconnected_ball.prod isPreconnected_Ioo,?_⟩
  unfold cylinder closedCylinder
  rw [closure_prod_eq,closure_ball x hr.ne',closure_Ioo (by norm_num : (-1:ℝ) ≠ 1)]

theorem full :
    ∀ {n : ℕ} (D : Set (Space n)) (a : Space n → Fin n → Fin n → ℝ)
    (b : Space n → Fin n → ℝ) (c : Space n → ℝ),
    (∀ x : Space n, ∀ r > (0:ℝ), IsOpen (cylinder x r) ∧ IsPreconnected (cylinder x r) ∧
      closure (cylinder x r) = closedCylinder x r) ∧
    (∀ (x : Space n) (lo : ℝ), 0 < lo →
      (∀ v : Space n, lo*(∑ i, (v i)^2) ≤ ∑ i, ∑ j, a x i j * v i * v j) →
      0 < min lo 1 ∧ ∀ (v : Space n) (s : ℝ),
      min lo 1*((∑ i, (v i)^2)+s^2) ≤ (∑ i, ∑ j, a x i j * v i * v j)+s^2) ∧
    (∀ (u : Space n → ℝ) (M : ℝ) (x : Space n) (t : ℝ),
      cylinderOperator a b c (lift u M) (x,t) = Real.exp t * (operator a b c u x - c x*M)) ∧
    (IsOpen D → IsPreconnected D → smoller D a b c → (∀ x ∈ D, c x ≤ 0) →
      ∀ u : Space n → ℝ, ContDiffOn ℝ 2 u D → (∀ x ∈ D, 0 ≤ operator a b c u x) →
      ∀ p ∈ D, 0 ≤ u p → (∀ x ∈ D, u x ≤ u p) → ∀ x ∈ D, u x = u p) ∧
    (IsOpen D → IsPreconnected D → IsCompact (closure D) →
      smoller D (fun _ i j => if i=j then 1 else 0) (fun _ _ => 0) (fun _ => -2) →
      ∀ u : Space n → ℝ, ContDiffOn ℝ 2 u D → ContinuousOn u (closure D) →
      (∀ y ∈ frontier D, u y = 0) → (∀ y ∈ D, laplace u y - 2*u y = Real.exp (u y)) →
      ∀ x ∈ D, u x < 0) := by
  intro n D a b c
  exact ⟨fun x _ hr => cylinder_domain x hr, fun x _ hlo ha => cylinder_elliptic (a x) hlo ha,
    cylinder_lift a b c, fun hD hconn hs hc _ hu hL _ hp hp0 hm => han_lin hD hconn hs hu hc hL hp hp0 hm,
    fun hD hconn hcompact hs _ hu hcont hbd hpde => strictly_negative hD hconn hcompact hu hcont hbd hs hpde⟩
end

end OMA.S_mo_331571

theorem OMA.solution : type_of% @OMA.S_mo_331571.main := by
  exact OMA.S_mo_331571.full
