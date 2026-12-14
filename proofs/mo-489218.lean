import OMAStatements.S_mo_489218

noncomputable section
open Filter
open scoped Topology ENNReal BigOperators InnerProductSpace ComplexConjugate ComplexOrder CStarAlgebra
namespace OMA.S_mo_489218

section
variable {G : Type*} [Group G]
theorem shift_star (g : G) : star (shifts g) = shifts g⁻¹ := by
  apply (unitaryShift g).adjoint_eq_symm
theorem vacuum_norm : ‖(vacuum : Hilb G)‖ = 1 := by
  simp [vacuum,lp.norm_single (by norm_num : (0:ℝ≥0∞) < 2)]
theorem trace_regular (P : AlgebraWord G) : coeffTrace (regular P) = P.coeff 1 := by
  classical
  induction P using MonoidAlgebra.induction_linear with
  | zero => simp [coeffTrace]
  | single g z =>
    simp only [regular,MonoidAlgebra.lift_single,coeffTrace]
    change z * (vacuum : Hilb G) (g⁻¹*1) = _
    by_cases h : g = 1
    · subst g; simp [vacuum,lp.single_apply]
    · simp [vacuum,lp.single_apply,h,Ne.symm h]
  | add a b ha hb =>
    simpa [coeffTrace,map_add] using congr($(ha) + $(hb))
end

section
def poly (L : ℝ) : ℕ → ℝ → ℝ
  | 0, _ => 0
  | n+1, x => poly L n x + (2*L)⁻¹ * (x-poly L n x * poly L n x)

theorem poly_cont (L : ℝ) (n : ℕ) : Continuous (poly L n) := by
  induction n with
  | zero => exact continuous_const
  | succ n ih => exact ih.add (continuous_const.mul (continuous_id.sub (ih.mul ih)))

theorem approx_scalar {L x : ℝ} (hL : 0 < L) (hx : 0 ≤ x) (hlim : x ≤ L^2) (n : ℕ) :
    0 ≤ poly L n x ∧ poly L n x ≤ Real.sqrt x ∧
    Real.sqrt x - poly L n x ≤ 2*L/((n:ℝ)+2) := by
  set t := Real.sqrt x
  have ht : 0 ≤ t := Real.sqrt_nonneg _
  have hsq : t*t = x := by simpa [t,pow_two] using Real.sq_sqrt hx
  have htL : t ≤ L := by nlinarith [sq_nonneg (t-L)]
  induction n with
  | zero => simp [poly,ht,htL]
  | succ n ih =>
    obtain ⟨hp,hpt,herr⟩ := ih
    set p := poly L n x
    set d := (2*L)⁻¹
    set e := t-p
    set u := 2*L/((n:ℝ)+2)
    have hd : 0 ≤ d := by dsimp [d]; positivity
    have hdL : d*(2*L) = 1 := inv_mul_cancel₀ (by positivity)
    have he : 0 ≤ e := sub_nonneg.mpr hpt
    have heu : e ≤ u := herr
    have hu : u ≤ L := by
      dsimp [u]
      apply (div_le_iff₀ (by positivity)).mpr
      nlinarith [mul_nonneg hL.le (Nat.cast_nonneg (α := ℝ) n)]
    have hfactor : 0 ≤ 1-d*(t+p) := by
      have := mul_le_mul_of_nonneg_left (show t+p ≤ 2*L by linarith) hd
      linarith
    have hmono : 0 ≤ 1-d*(u+e) := by
      have := mul_le_mul_of_nonneg_left (show u+e ≤ 2*L by linarith) hd
      linarith
    have hid : t-(p+d*(x-p*p)) = e*(1-d*(t+p)) := by dsimp [e]; rw [← hsq]; ring
    have upper : e*(1-d*(t+p)) ≤ u*(1-d*u) := by
      have h₁ := mul_nonneg (sub_nonneg.mpr heu) hmono
      have h₂ := mul_nonneg (mul_nonneg he hd) (show 0 ≤ t+p-e by dsimp [e]; linarith)
      nlinarith only [h₁,h₂]
    have step : u*(1-d*u) ≤ 2*L/((n:ℝ)+1+2) := by
      dsimp [u,d]
      field_simp
      nlinarith [hL, Nat.cast_nonneg (α := ℝ) n]
    change 0 ≤ p+d*(x-p*p) ∧ p+d*(x-p*p) ≤ t ∧ _
    refine ⟨add_nonneg hp (mul_nonneg hd ?_), sub_nonneg.mp (hid ▸ mul_nonneg he hfactor), ?_⟩
    · nlinarith [mul_nonneg (sub_nonneg.mpr hpt) (add_nonneg ht hp)]
    · rw [Nat.cast_succ]; exact hid.le.trans (upper.trans step)
end

section
variable {G : Type*} [Group G]
instance hilbNontrivial : Nontrivial (Hilb G) :=
  ⟨⟨vacuum, 0, fun h => by have := (vacuum_norm (G := G)); rw [h,norm_zero] at this; norm_num at this⟩⟩

local instance : Algebra ℝ (Op G) := Algebra.complexToReal
local instance : NormedAlgebra ℝ (Op G) := NormedAlgebra.complexToReal
theorem word_rep {ι : Type*} [Fintype ι] (g : ι → G) (z : ι → ℂ) :
    regular (word g z) = ∑ i, z i • shifts (g i) := by
  simp [word,regular,MonoidAlgebra.lift_single]

theorem adj_word {ι : Type*} [Fintype ι] (g : ι → G) (z : ι → ℂ) :
    regular (word (fun i => (g i)⁻¹) (fun i => star (z i))) = star (regular (word g z)) := by
  simp [word_rep,star_sum,star_smul,shift_star]

theorem rad_pos {ι : Type*} [Fintype ι] (z : ι → ℂ) : 0 < rad z := by
  dsimp [rad]; positivity

theorem word_bound {ι : Type*} [Fintype ι] (g : ι → G) (z : ι → ℂ) :
    ‖regular (word g z)‖ ≤ rad z := by
  rw [word_rep]
  apply (norm_sum_le ..).trans
  simp [shifts, norm_smul,rad]

theorem rep_iter {Q : AlgebraWord G} (h : IsSelfAdjoint (regular Q)) (L : ℝ) (k : ℕ) :
    regular (stepWord L Q k) = cfc (poly L k) (regular Q) := by
  induction k with
  | zero =>
    change regular 0 = cfc (0 : ℝ → ℝ) (regular Q)
    rw [map_zero,cfc_zero]
  | succ k ih =>
    have hp := (poly_cont L k).continuousOn (s := spectrum ℝ (regular Q))
    have hm := hp.mul hp
    have hd := continuousOn_id.sub hm
    have hs := continuousOn_const (c := (2*L)⁻¹) |>.mul hd
    change regular (_ + _ • (_ - _ * _)) =
      cfc (fun x => poly L k x + (2*L)⁻¹ * (x - poly L k x * poly L k x)) (regular Q)
    rw [cfc_add (regular Q) (poly L k) (fun x => (2*L)⁻¹ * (x-poly L k x * poly L k x)) hp hs,
      cfc_const_mul _ (fun x => x-poly L k x*poly L k x) _ hd,
      cfc_sub (fun x : ℝ => x) (fun x => poly L k x*poly L k x) _ continuousOn_id hm,
      cfc_id' ℝ _ h,cfc_mul _ _ _ hp hp,map_add,map_smul,map_sub,map_mul,ih]
    rfl

theorem value_bound (A : Op G) : |(coeffTrace A).re| ≤ ‖A‖ := by
  apply (Complex.abs_re_le_norm _).trans
  apply (lp.norm_apply_le_norm (by norm_num) (A vacuum) (1:G)).trans
  simpa [vacuum_norm] using A.le_opNorm (vacuum : Hilb G)

theorem trace_error {ι : Type*} [Fintype ι] (g : ι → G) (z : ι → ℂ) (k : ℕ) :
    let W := word g z
    let Q := word (fun i => (g i)⁻¹) (fun i => star (z i)) * W
    |traceNorm (regular W) - ((stepWord (rad z) Q k).coeff 1).re| ≤ 2*rad z/((k:ℝ)+2) := by
  dsimp only
  let T := regular (word g z)
  let Q := word (fun i => (g i)⁻¹) (fun i => star (z i)) * word g z
  have hQ : regular Q = star T*T := by unfold Q T; rw [map_mul,adj_word g z]
  have hsa : IsSelfAdjoint (regular Q) := by rw [hQ]; exact IsSelfAdjoint.star_mul_self _
  have hn : 0 ≤ regular Q := by rw [hQ]; exact star_mul_self_nonneg _
  have hb : ‖regular Q‖ ≤ (rad z)^2 := by
    rw [hQ,CStarRing.norm_star_mul_self (x := T),pow_two]
    exact mul_self_le_mul_self (norm_nonneg _) (word_bound g z)
  have h := value_bound (cfc Real.sqrt (regular Q) - regular (stepWord (rad z) Q k))
  change |(coeffTrace (cfc Real.sqrt (regular Q))).re - (coeffTrace (regular (stepWord (rad z) Q k))).re| ≤ _ at h
  rw [trace_regular] at h
  change |(coeffTrace (cfc Real.sqrt (star T*T))).re - ((stepWord (rad z) Q k).coeff 1).re| ≤ _
  rw [← hQ]
  apply h.trans
  rw [rep_iter hsa, ← cfc_sub Real.sqrt (poly (rad z) k) _ Real.continuous_sqrt.continuousOn (poly_cont ..).continuousOn]
  apply norm_cfc_le (by have := rad_pos z; positivity)
  intro x hx
  have hx₀ := spectrum_nonneg_of_nonneg hn hx
  have hx₁ := spectrum.norm_le_norm_of_mem hx
  rw [Real.norm_eq_abs,abs_of_nonneg hx₀] at hx₁
  obtain ⟨_,hs,he⟩ := approx_scalar (rad_pos z) hx₀ (hx₁.trans hb) k
  simpa [Real.norm_eq_abs,abs_of_nonneg (sub_nonneg.mpr hs)] using he
end

section
variable {ι G : Type*} [Group G]
def relabel (σ : Equiv.Perm (Option ι)) : FreeGroup ι →* FreeGroup ι :=
  FreeGroup.lift (fun i => (letter (σ none))⁻¹ * letter (σ (some i)))

theorem relabel_letter (σ : Equiv.Perm (Option ι)) (i : Option ι) :
    relabel σ (letter i) = (letter (σ none))⁻¹ * letter (σ i) := by
  cases i <;> simp [letter,relabel]

theorem unlabel (σ : Equiv.Perm (Option ι)) (g : FreeGroup ι) :
    relabel σ.symm (relabel σ g) = g := by
  have eq : (relabel σ.symm).comp (relabel σ) = MonoidHom.id _ := by
    apply FreeGroup.ext_hom
    intro i
    change relabel σ.symm (relabel σ (letter (some i))) = letter (some i)
    rw [relabel_letter,map_mul,map_inv,relabel_letter,relabel_letter]
    simp [letter]
  exact DFunLike.congr_fun eq g

def labelEquiv (σ : Equiv.Perm (Option ι)) : FreeGroup ι ≃* FreeGroup ι where
  toFun := relabel σ
  invFun := relabel σ.symm
  left_inv := unlabel σ
  right_inv := unlabel σ.symm
  map_mul' := map_mul _

theorem label_pairs (σ : Equiv.Perm (Option ι)) (i j : Option ι) :
    labelEquiv σ ((letter i)⁻¹*letter j) = (letter (σ i))⁻¹*letter (σ j) := by
  change relabel σ _ = _
  simp [relabel_letter,mul_assoc]

def phases (u : Option ι → Circle) : FreeGroup ι →* Circle :=
  FreeGroup.lift (fun i => (u none)⁻¹*u (some i))

theorem phases_letter (u : Option ι → Circle) (i : Option ι) :
    phases u (letter i) = (u none)⁻¹*u i := by cases i <;> simp [letter,phases]

theorem phases_pairs (u : Option ι → Circle) (i j : Option ι) :
    phases u ((letter i)⁻¹*letter j) = (u i)⁻¹*u j := by simp [phases_letter,mul_assoc]

def changeBasis (e : G ≃* G) (χ : G →* Circle) : G →* AlgebraWord G where
  toFun g := MonoidAlgebra.single (e g) ((χ g : Circle) : ℂ)
  map_one' := by simp [MonoidAlgebra.one_def]
  map_mul' a b := by simp [MonoidAlgebra.single_mul_single]

def transport (e : G ≃* G) (χ : G →* Circle) : AlgebraWord G →ₐ[ℂ] AlgebraWord G :=
  MonoidAlgebra.lift ℂ _ G (changeBasis e χ)

theorem transport_single (e : G ≃* G) (χ : G →* Circle) (g : G) (z : ℂ) :
    transport e χ (MonoidAlgebra.single g z) = MonoidAlgebra.single (e g) (z * ↑(χ g)) := by
  simp [transport,MonoidAlgebra.lift_single,changeBasis,MonoidAlgebra.smul_single]

theorem transport_identity (e : G ≃* G) (χ : G →* Circle) (P : AlgebraWord G) :
    ((transport e χ P).coeff 1) = P.coeff 1 := by
  classical
  induction P using MonoidAlgebra.induction_linear with
  | zero => simp
  | add a b ha hb => simp [ha,hb]
  | single g z =>
    rw [transport_single]
    by_cases h : g = 1
    · subst g; simp
    · have h' : e g ≠ 1 := by simpa using h
      simp [h,h']
end

section
variable {ι G : Type*} [Fintype ι] [Group G]
theorem gram_eq (g : ι → G) (z : ι → ℂ) :
    gram g z = word (fun i => (g i)⁻¹) (fun i => star (z i))*word g z := by
  simp [gram,word,Finset.sum_mul,Finset.mul_sum,MonoidAlgebra.single_mul_single]
  exact Finset.sum_comm

theorem error (g : ι → G) (z : ι → ℂ) (k : ℕ) :
    |sample g z k - traceNorm (regular (word g z))| ≤ 2*rad z/((k:ℝ)+2) := by
  rw [abs_sub_comm]
  simpa only [sample,gram_eq] using trace_error g z k

theorem converges (g : ι → G) (z : ι → ℂ) :
    Tendsto (sample g z) atTop (𝓝 (traceNorm (regular (word g z)))) := by
  apply tendsto_iff_dist_tendsto_zero.mpr
  apply squeeze_zero (fun _ => dist_nonneg)
  · intro k; exact error g z k
  · simpa only [Nat.cast_add,Nat.cast_ofNat] using
      (tendsto_add_atTop_iff_nat 2).2 (tendsto_const_div_atTop_nhds_zero_nat (2*rad z))

theorem transform_step (e : G ≃* G) (χ : G →* Circle) (Q : AlgebraWord G) (L : ℝ) (k : ℕ) :
    transport e χ (stepWord L Q k) = stepWord L (transport e χ Q) k := by
  induction k with
  | zero => exact map_zero _
  | succ k ih => simp only [stepWord,map_add,map_smul,map_sub,map_mul,ih]

theorem gram_symm (σ : Equiv.Perm (Option ι)) (u : Option ι → Circle) (z : Option ι → ℂ) :
    transport (labelEquiv σ) (phases u) (gram letter z) =
      gram (fun i => letter (σ i)) (fun i => (u i : ℂ)*z i) := by
  simp only [gram,map_sum]
  apply Finset.sum_congr rfl; intro i _
  apply Finset.sum_congr rfl; intro j _
  rw [transport_single,label_pairs,phases_pairs,Circle.coe_mul,Circle.coe_inv_eq_conj,star_mul]
  congr 1
  change (star (z i) * z j) * (star (u i : ℂ) * (u j : ℂ)) =
    (star (z i)*star (u i : ℂ))*((u j : ℂ)*z j)
  ring

theorem sample_symm (σ : Equiv.Perm (Option ι)) (u : Option ι → Circle) (z : Option ι → ℂ) (k : ℕ) :
    sample (fun i => letter (σ i)) (fun i => (u i : ℂ)*z i) k = sample letter z k := by
  have hr : rad (fun i => (u i : ℂ)*z i) = rad z := by simp [rad,Circle.norm_coe]
  simp only [sample,hr,← gram_symm,← transform_step,transport_identity]

theorem norm_symm (σ : Equiv.Perm (Option ι)) (u : Option ι → Circle) (z : Option ι → ℂ) :
    traceNorm (regular (word (fun i => letter (σ i)) (fun i => (u i : ℂ)*z i))) =
      traceNorm (regular (word letter z)) := by
  apply tendsto_nhds_unique (converges _ _)
  simpa only [show sample (fun i => letter (σ i)) (fun i => (u i : ℂ)*z i) = sample letter z
    from funext (sample_symm σ u z)] using converges (G := FreeGroup ι) letter z
end

section
variable {G : Type*} [Group G]
local instance : Algebra ℝ (Op G) := Algebra.complexToReal
local instance : NormedAlgebra ℝ (Op G) := NormedAlgebra.complexToReal

theorem trace_mono {A B : Op G} (h : A ≤ B) : (coeffTrace A).re ≤ (coeffTrace B).re := by
  classical
  have h' := (ContinuousLinearMap.le_def _ _ |>.mp h).re_inner_nonneg_right (vacuum : Hilb G)
  change 0 ≤ (inner ℂ (vacuum : Hilb G) ((B-A) vacuum)).re at h'
  rw [vacuum,lp.inner_single_left] at h'
  simpa [coeffTrace,vacuum,inner] using h'

theorem pair_bounds {T : Op G} (hm : (coeffTrace (star T*T)).re = 2)
    (hs : (coeffTrace ((star T*T)*(star T*T))).re = 6) :
    9/8 ≤ traceNorm T ∧ traceNorm T ≤ 17/12 := by
  let H := star T*T
  have hsa : IsSelfAdjoint H := IsSelfAdjoint.star_mul_self _
  have hpos : 0 ≤ H := star_mul_self_nonneg _
  have hl : cfc (fun x : ℝ => (3/4)*x-(1/16)*(x*x)) H ≤ cfc Real.sqrt H := by
    refine cfc_mono ?_ (by fun_prop) (by fun_prop)
    intro x hx
    have ht := Real.sqrt_nonneg x
    have he := Real.sq_sqrt (spectrum_nonneg_of_nonneg hpos hx)
    have hp := mul_nonneg (mul_nonneg ht (sq_nonneg (Real.sqrt x-2))) (show 0 ≤ Real.sqrt x+4 by linarith)
    nlinarith [show x*x=(Real.sqrt x)^4 by calc
      x*x = (Real.sqrt x)^2 * (Real.sqrt x)^2 := congrArg₂ (·*·) he.symm he.symm
      _ = _ := by ring]
  have hu : cfc Real.sqrt H ≤ cfc (fun x : ℝ => (1/3)*x+3/4) H := by
    refine cfc_mono ?_ (by fun_prop) (by fun_prop)
    intro x hx
    nlinarith [Real.sq_sqrt (spectrum_nonneg_of_nonneg hpos hx),sq_nonneg (Real.sqrt x-3/2)]
  rw [cfc_sub (fun x : ℝ => (3/4)*x) (fun x : ℝ => (1/16)*(x*x)),cfc_const_mul_id _ H hsa,
    cfc_const_mul (1/16:ℝ) (fun x => x*x),cfc_mul (fun x : ℝ => x) (fun x => x),cfc_id' ℝ H hsa] at hl
  rw [cfc_add H (fun x : ℝ => (1/3)*x) (fun _ => 3/4),cfc_const_mul_id _ H hsa,cfc_const (3/4:ℝ) H hsa] at hu
  have a := trace_mono hl
  have b := trace_mono hu
  change (((3/4:ℝ):ℂ)*coeffTrace H-((1/16:ℝ):ℂ)*coeffTrace (H*H)).re ≤ traceNorm T at a
  change traceNorm T ≤ (((1/3:ℝ):ℂ)*coeffTrace H+((3/4:ℝ):ℂ)*(vacuum : Hilb G) 1).re at b
  have hv : (vacuum : Hilb G) 1 = 1 := by classical simp [vacuum,lp.single_apply]
  change (coeffTrace H).re = 2 at hm
  change (coeffTrace (H*H)).re = 6 at hs
  rw [hv] at b
  norm_num [Complex.mul_re,hm,hs] at a b
  exact ⟨a,b⟩
theorem example_pair : 9/8 ≤ pairNorm ∧ pairNorm ≤ 17/12 := by
  classical
  let g : FreeGroup Unit := FreeGroup.of ()
  let D := MonoidAlgebra.single (M := FreeGroup Unit) (R := ℂ)
  let P := word (letter (ι := Unit)) (fun _ => (1:ℂ))
  let Q := gram (letter (ι := Unit)) (fun _ => (1:ℂ))
  have hQ : regular Q = star (regular P)*regular P := by
    unfold Q P; rw [gram_eq,map_mul,adj_word]
  have defQ : Q = (D 1 1 + D g 1)+(D g⁻¹ 1+D 1 1) := by
    simp [Q,gram,letter,D,g]
  have hg : g ≠ 1 := by decide +kernel
  have hgg : g*g ≠ 1 := by decide +kernel
  have hgi : g⁻¹ ≠ 1 := inv_ne_one.mpr hg
  have hgii : g⁻¹*g⁻¹ ≠ 1 := by simpa [← mul_inv_rev] using inv_ne_one.mpr hgg
  apply pair_bounds
  · rw [← hQ,trace_regular,defQ]
    simp [D,hg,hgi]
    <;> norm_num
  · rw [← hQ,← map_mul,trace_regular,defQ]
    simp [add_mul,mul_add,D,MonoidAlgebra.single_mul_single,hg,hgg,hgii,hgi]
    <;> norm_num
end

end OMA.S_mo_489218

open OMA.S_mo_489218 in
theorem OMA.solution : type_of% @OMA.S_mo_489218.main := by
  exact ⟨fun _ z => ⟨error letter z, converges letter z, fun σ u => norm_symm σ u z⟩, example_pair⟩
