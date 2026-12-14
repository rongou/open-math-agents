import OMAReductions.R_LonelyRunnerConjecture_lonely_runner_conjecture_R2_H3_R1_H1_R1
import Mathlib

section
namespace LonelyRunnerCertificate.Tree

/-- Children are indexed consecutively by the value of the next parameter. -/
structure Entry (W : Type) where
  window : W
  cut : Nat
  firstChild : Nat

def minimum (start : Nat) (center : Bool) : Nat :=
  max start (if center then 8 else 1)


def checkTree {W : Type} (get : Nat → Entry W)
    (test : W → List Nat → List Bool → Nat → Bool)
    (known : List Nat) (start idx : Nat) : List Bool → Bool
  | [] => test (get idx).window known [] (get idx).cut
  | center :: tags =>
    let e := get idx
    let lo := minimum start center
    test e.window known (center :: tags) e.cut &&
      (List.range (e.cut - lo)).all fun j =>
        checkTree get test (known ++ [lo+j]) (lo+j) (e.firstChild+j) tags


end LonelyRunnerCertificate.Tree

namespace LonelyRunnerCertificate.Shift

def expand (tags : List Bool) (vs : List Nat) : List Nat :=
  (tags.zip vs).flatMap fun (tag, v) => if tag then List.range' (v - 7) 15 else [v]

def orderTags (i : Fin 4) : List Bool :=
  List.ofFn fun k : Fin 4 => decide (k = i)


structure Window where
  den : Nat
  left : Nat
  right : Nat
  modulus : Nat
  anchor : Nat

/-- The whole closed interval maps into a single safe arc. -/
def fits (w : Window) (v : Nat) : Bool :=
  let k := w.left * v / w.den
  decide ((19*k+1)*w.den ≤ 19*w.left*v ∧ 19*w.right*v ≤ (19*k+18)*w.den)

def radiusNum (w : Window) : Nat :=
  max (w.anchor*w.den - w.modulus*w.left) (w.modulus*w.right - w.anchor*w.den)

def blockBudget (w : Window) (s T : Nat) : Bool :=
  let d := w.den
  let e := w.modulus
  let width := w.right - w.left
  let z := e*d + 133*radiusNum w
  decide (0 < e ∧ 2*z ≤ 19*d ∧
    2*(s*d+z)*width*e*T + 2*(s*d*e+z)*d < 19*d*width*e*T)

def plainBudget (w : Window) (s T : Nat) : Bool :=
  let width := w.right - w.left
  decide (2*s*(width*T+w.den) < 19*width*T)

def windowCheck (w : Window) (fixed : List Nat) (tags : List Bool) (T : Nat) : Bool :=
  decide (0 < w.den ∧ w.left ≤ w.right ∧ 0 < T) && fixed.all (fits w) &&
    (tags.isEmpty || (if true ∈ tags then blockBudget w (tags.count false) T
      else plainBudget w (tags.count false) T))


end LonelyRunnerCertificate.Shift
end

section
namespace LonelyRunnerCertificate.Shift

noncomputable section

def lower (w : Window) : ℝ := w.left / (w.den : ℝ)
def upper (w : Window) : ℝ := w.right / (w.den : ℝ)
def eta (w : Window) : ℝ := (radiusNum w : ℝ) / ((w.modulus : ℝ)*w.den)

theorem fits_sound {w : Window} {v : ℕ} (hd : 0 < w.den) (hf : fits w v = true)
    {t : ℝ} (ht : t ∈ Set.Icc (lower w) (upper w)) :
    1/19 ≤ dist ((t*(v:ℝ) : ℝ) : UnitAddCircle) 0 := by
  let k := w.left*v/w.den
  have hh : (19*k+1)*w.den ≤ 19*w.left*v ∧ 19*w.right*v ≤ (19*k+18)*w.den :=
    of_decide_eq_true hf
  have hh₁ : (19*(k:ℝ)+1)*w.den ≤ 19*w.left*v := by exact_mod_cast hh.1
  have hh₂ : (19*(w.right:ℝ)*v) ≤ (19*(k:ℝ)+18)*w.den := by exact_mod_cast hh.2
  have hd' : 0 < (w.den:ℝ) := Nat.cast_pos.mpr hd
  have h₁ := mul_le_mul_of_nonneg_right ((div_le_iff₀ hd').mp ht.1) (Nat.cast_nonneg v (α:=ℝ))
  have h₂ := mul_le_mul_of_nonneg_right ((le_div_iff₀ hd').mp ht.2) (Nat.cast_nonneg v (α:=ℝ))
  have hlo : (k:ℝ)+1/19 ≤ t*v := by
    apply (mul_le_mul_iff_left₀ hd').mp; nlinarith only [hh₁,h₁]
  have hhi : t*v ≤ (k:ℝ)+18/19 := by
    apply (mul_le_mul_iff_left₀ hd').mp; nlinarith only [hh₂,h₂]
  rw [dist_zero_right, UnitAddCircle.norm_eq]
  by_cases h : round (t*v) ≤ (k:ℤ)
  · have hc : (round (t*v):ℝ) ≤ k := by exact_mod_cast h
    exact (by linarith : 1/19 ≤ t*v-(round (t*v):ℝ)).trans (le_abs_self _)
  · have hc : (k:ℝ)+1 ≤ (round (t*v):ℝ) := by exact_mod_cast (by omega : (k:ℤ)+1 ≤ round (t*v))
    exact (by linarith : 1/19 ≤ -(t*v-(round (t*v):ℝ))).trans (neg_le_abs _)

theorem gate_sound {w : Window} (hd : 0 < w.den) (he : 0 < w.modulus)
    {t : ℝ} (ht : t ∈ Set.Icc (lower w) (upper w)) :
    |t - (w.anchor:ℝ)/w.modulus| ≤ eta w := by
  have hlo : w.anchor*w.den ≤ radiusNum w + w.modulus*w.left := by
    have := le_max_left (w.anchor*w.den - w.modulus*w.left) (w.modulus*w.right - w.anchor*w.den)
    unfold radiusNum; omega
  have hhi : w.modulus*w.right ≤ radiusNum w + w.anchor*w.den := by
    have := le_max_right (w.anchor*w.den - w.modulus*w.left) (w.modulus*w.right - w.anchor*w.den)
    unfold radiusNum; omega
  have hlo' : (w.anchor:ℝ)*w.den ≤ radiusNum w + (w.modulus:ℝ)*w.left := by exact_mod_cast hlo
  have hhi' : (w.modulus:ℝ)*w.right ≤ radiusNum w + (w.anchor:ℝ)*w.den := by exact_mod_cast hhi
  have hd' : 0 < (w.den:ℝ) := Nat.cast_pos.mpr hd
  have he' : 0 < (w.modulus:ℝ) := Nat.cast_pos.mpr he
  apply abs_le.mpr
  constructor
  · calc -eta w ≤ lower w - (w.anchor:ℝ)/w.modulus := by
           unfold eta lower; field_simp; linarith
         _ ≤ _ := sub_le_sub_right ht.1 _
  · calc _ ≤ upper w - (w.anchor:ℝ)/w.modulus := sub_le_sub_right ht.2 _
         _ ≤ _ := by unfold eta upper; field_simp; linarith

theorem plain_sound {w : Window} {s T : ℕ} (hd : 0 < w.den) (hT : 0 < T)
    (hlr : w.left ≤ w.right) (hb : plainBudget w s T = true) :
    (2*(s:ℝ)/19)*((upper w-lower w)+1/(T:ℝ)) < upper w-lower w := by
  have hh : 2*s*((w.right-w.left)*T+w.den) < 19*(w.right-w.left)*T := of_decide_eq_true hb
  have hh' : 2*(s:ℝ)*(((w.right-w.left:ℕ):ℝ)*T+w.den) < 19*((w.right-w.left:ℕ):ℝ)*T := by
    exact_mod_cast hh
  rw [Nat.cast_sub hlr] at hh'
  have hd' := Nat.cast_pos (α:=ℝ).mpr hd
  have hT' := Nat.cast_pos (α:=ℝ).mpr hT
  unfold upper lower; field_simp; nlinarith only [hh']

theorem block_sound {w : Window} {s T : ℕ} (hd : 0 < w.den) (hT : 0 < T)
    (hlr : w.left ≤ w.right) (hb : blockBudget w s T = true) :
    0 < w.modulus ∧ (w.modulus:ℝ)*(1/19+7*eta w) ≤ 1/2 ∧
    (2*(s:ℝ)/19+2*(w.modulus:ℝ)*(1/19+7*eta w))*(upper w-lower w) +
      (2*(s:ℝ)/19+2*(1/19+7*eta w))/(T:ℝ) < upper w-lower w := by
  let z := w.modulus*w.den + 133*radiusNum w
  let l := w.right-w.left
  have h : 0 < w.modulus ∧ 2*z ≤ 19*w.den ∧
       2*(s*w.den+z)*l*w.modulus*T + 2*(s*w.den*w.modulus+z)*w.den <
         19*w.den*l*w.modulus*T := of_decide_eq_true hb
  have hd' := Nat.cast_pos (α:=ℝ).mpr hd
  have hT' := Nat.cast_pos (α:=ℝ).mpr hT
  have he' := Nat.cast_pos (α:=ℝ).mpr h.1
  have hz : (z:ℝ) = (w.modulus:ℝ)*w.den + 133*(radiusNum w:ℝ) := by dsimp [z]; push_cast; rfl
  have hl : (l:ℝ) = (w.right:ℝ)-w.left := Nat.cast_sub hlr
  have hh : 2*(z:ℝ) ≤ 19*(w.den:ℝ) := by exact_mod_cast h.2.1
  have hh' : 2*((s:ℝ)*w.den+z)*l*w.modulus*T + 2*((s:ℝ)*w.den*w.modulus+z)*w.den <
      19*(w.den:ℝ)*l*w.modulus*T := by exact_mod_cast h.2.2
  rw [hz,hl] at hh'
  rw [hz] at hh
  refine ⟨h.1, ?_, ?_⟩
  · unfold eta; field_simp; nlinarith only [hh]
  · unfold eta upper lower; field_simp; nlinarith only [hh']

end

end LonelyRunnerCertificate.Shift
end

section
namespace LonelyRunnerCertificate.Tree

/-- The parameters are in nondecreasing order. A block center is at least 8. -/
def Admissible : List Bool → ℕ → List ℕ → Prop
  | [], _, vs => vs = []
  | _ :: _, _, [] => False
  | center :: tags, start, v :: vs => minimum start center ≤ v ∧ Admissible tags v vs

theorem Admissible.lower_bound {tags : List Bool} {start : ℕ} {vs : List ℕ}
    (h : Admissible tags start vs) : ∀ u ∈ vs, start ≤ u := by
  induction tags generalizing vs start with
  | nil => subst vs; simp
  | cons center tags ih =>
    cases vs with
    | nil => simp
    | cons v vs =>
      obtain ⟨hv,ht⟩ := h
      have hstart : start ≤ v := (le_max_left ..).trans hv
      intro u hu
      rcases List.mem_cons.mp hu with rfl | hu
      · exact hstart
      · exact hstart.trans (ih ht u hu)

/-- A window discharges the large-parameter branch; the checker requires a
certificate for each smaller admissible value. The optional invariant K can
track which entries in the known prefix correspond to the center. -/
theorem checkTree_sound {W : Type} (get : ℕ → Entry W)
    (test : W → List ℕ → List Bool → ℕ → Bool)
    (K : List ℕ → List Bool → Prop) (P : List ℕ → Prop)
    (extend : ∀ known tag tags v, K known (tag::tags) → K (known ++ [v]) tags)
    (sound : ∀ w known tags cut start vs, K known tags →
      test w known tags cut = true → Admissible tags start vs →
      (∀ v ∈ vs, cut ≤ v) → P (known ++ vs))
    (known : List ℕ) (start idx : ℕ) (tags : List Bool)
    (hk : K known tags) (checked : checkTree get test known start idx tags = true)
    (vs : List ℕ) (ha : Admissible tags start vs) : P (known ++ vs) := by
  induction tags generalizing known start idx vs with
  | nil =>
    have he : vs = [] := ha
    exact sound _ _ _ _ _ vs hk checked ha (by simp [he])
  | cons tag tags ih =>
    cases vs with
    | nil => exact False.elim ha
    | cons v vs =>
      obtain ⟨hv,hrest⟩ := ha
      simp only [checkTree, Bool.and_eq_true, List.all_eq_true, List.mem_range] at checked
      by_cases hlarge : (get idx).cut ≤ v
      · apply sound _ known (tag :: tags) _ start (v :: vs) hk checked.1 ⟨hv,hrest⟩
        intro u hu
        rcases List.mem_cons.mp hu with rfl | hu
        · exact hlarge
        · exact hlarge.trans (hrest.lower_bound u hu)
      · let lo := minimum start tag
        let j := v-lo
        have he : lo+j=v := by dsimp [j,lo]; omega
        have hj : j < (get idx).cut - lo := by dsimp [j,lo]; omega
        have hc := checked.2 j hj
        change checkTree get test (known ++ [lo+j]) (lo+j) ((get idx).firstChild+j) tags = true at hc
        rw [he] at hc
        simpa using ih _ _ _ (extend known tag tags v hk) hc vs hrest

end LonelyRunnerCertificate.Tree
end

section
open MeasureTheory Set
open scoped Interval
namespace LonelyRunnerDensity

noncomputable def bad (α x : ℝ) : ℝ := if dist (x : UnitAddCircle) 0 < α then 1 else 0

private lemma bad_nonneg (α x : ℝ) : 0 ≤ bad α x := by unfold bad; split <;> norm_num

private lemma bad_period (α : ℝ) : Function.Periodic (bad α) 1 := by
  intro x
  simp only [bad, AddCircle.coe_add_period]

private lemma bad_integrable (α a b : ℝ) : IntervalIntegrable (bad α) volume a b := by
  let S := {x : ℝ | dist (x : UnitAddCircle) 0 < α}
  have hm : MeasurableSet S := by dsimp [S]; measurability
  have h : bad α = S.indicator (fun _ => (1:ℝ)) := by ext x; rfl
  rw [h, intervalIntegrable_iff]
  apply (integrableOn_indicator_iff hm).mpr
  apply IntegrableOn.mono_set _ inter_subset_right
  exact integrableOn_const (by rw [Set.uIoc, Real.volume_Ioc]; exact ENNReal.ofReal_ne_top)

private lemma bad_period_integral (α t : ℝ) (ha : 0 ≤ α) (ha' : α ≤ 1/2) :
    (∫ x in t..t+1, bad α x) = 2*α := by
  rw [(bad_period α).intervalIntegral_add_eq t (-(1/2))]
  norm_num only [show -(1/2:ℝ)+1 = 1/2 by norm_num]
  have h : ∀ x ∈ Icc (-(1/2):ℝ) (1/2), bad α x = (Ioo (-α) α).indicator (fun _ => (1:ℝ)) x := by
    rintro x ⟨hl,hr⟩
    have hb := (AddCircle.norm_coe_eq_abs_iff 1 (x:=x) (by norm_num)).mpr
      (by simpa using (abs_le.mpr ⟨hl,hr⟩ : |x| ≤ 1/2))
    simp only [bad, dist_zero_right, hb, Set.indicator, mem_Ioo, abs_lt]
  have heq : EqOn (bad α) ((Ioo (-α) α).indicator (fun _ => (1:ℝ))) (uIcc (-(1/2):ℝ) (1/2)) := by
    rw [Set.uIcc_of_le (by norm_num)]; exact h
  rw [intervalIntegral.integral_congr heq]
  rw [intervalIntegral.integral_of_le (by norm_num), integral_indicator measurableSet_Ioo]
  rw [Measure.restrict_restrict measurableSet_Ioo]
  have he : Ioo (-α) α ∩ Ioc (-(1/2):ℝ) (1/2) = Ioo (-α) α := by
    apply Set.inter_eq_left.mpr
    intro x hx; rcases hx with ⟨hl,hr⟩; constructor <;> linarith
  rw [he, setIntegral_const, Measure.real, Real.volume_Ioo, ENNReal.toReal_ofReal (by linarith)]
  simp; ring

theorem bad_integral_bound (α A B v : ℝ) (hα : 0 ≤ α) (hα' : α ≤ 1/2)
    (hAB : A ≤ B) (hv : 0 < v) :
    (∫ t in A..B, bad α (t*v)) ≤ 2*α*((B-A)+1/v) := by
  set a := A*v
  set b := B*v
  let n : ℤ := ⌈b-a⌉
  have hn : b ≤ a + n := by have := Int.le_ceil (b-a); dsimp [n]; linarith
  have hn' : (n:ℝ) ≤ b-a+1 := (Int.ceil_lt_add_one _).le
  have h₁ : (∫ x in a..b, bad α x) ≤ ∫ x in a..a+n, bad α x :=
    intervalIntegral.integral_mono_interval le_rfl (mul_le_mul_of_nonneg_right hAB hv.le) hn
      (Filter.Eventually.of_forall (bad_nonneg α)) (bad_integrable α _ _)
  have h₂ := (bad_period α).intervalIntegral_add_zsmul_eq n a (bad_integrable α)
  rw [bad_period_integral α a hα hα'] at h₂
  simp only [zsmul_eq_mul, mul_one] at h₂
  rw [h₂] at h₁
  have h₃ := h₁.trans (mul_le_mul_of_nonneg_right hn' (by positivity))
  rw [intervalIntegral.integral_comp_mul_right (bad α) hv.ne', smul_eq_mul]
  change v⁻¹ * (∫ x in a..b, bad α x) ≤ _
  rw [← div_eq_inv_mul, div_le_iff₀ hv]
  dsimp [a,b] at h₃
  calc _ ≤ _ := h₃
       _ = _ := by field_simp


theorem simultaneous {ι : Type*} [Fintype ι] (A B : ℝ) (hAB : A ≤ B)
    (v α : ι → ℝ) (hv : ∀ i, 0 < v i) (ha : ∀ i, 0 ≤ α i)
    (ha' : ∀ i, α i ≤ 1/2)
    (hc : (∑ i, 2 * α i * ((B-A) + 1/v i)) < B-A) :
    ∃ t ∈ Icc A B, ∀ i, α i ≤ dist ((t * v i : ℝ) : UnitAddCircle) 0 := by
  classical
  by_contra! hn
  let f (i : ι) (t : ℝ) := bad (α i) (t * v i)
  have hInt (i : ι) : IntervalIntegrable (f i) volume A B := by
    simpa [f, (hv i).ne'] using (bad_integrable (α i) (A*v i) (B*v i)).comp_mul_right (c:=v i)
  have hpos (t : ℝ) (ht : t ∈ Icc A B) : 1 ≤ ∑ i, f i t := by
    obtain ⟨i,hi⟩ := hn t ht
    have hfi : f i t = 1 := if_pos hi
    rw [← hfi]
    exact Finset.single_le_sum (f := fun j => f j t) (fun j _ => bad_nonneg (α j) (t * v j)) (Finset.mem_univ i)
  have hsum : IntervalIntegrable (fun t => ∑ i, f i t) volume A B := by
    have heq : (fun t => ∑ i, f i t) = ∑ i, f i := by
      funext t; simp only [Finset.sum_apply]
    rw [heq]
    exact IntervalIntegrable.sum Finset.univ (fun i _ => hInt i)
  have h := intervalIntegral.integral_mono_on hAB (intervalIntegrable_const) hsum hpos
  rw [intervalIntegral.integral_const, smul_eq_mul, mul_one, intervalIntegral.integral_finsetSum (fun i _ => hInt i)] at h
  exact (not_lt_of_ge (h.trans (Finset.sum_le_sum (fun i _ => bad_integral_bound (α i) A B (v i) (ha i) (ha' i) hAB (hv i))))) hc

/-- On a time window near h/e, one phase constraint controls all fifteen consecutive
velocities centered at M. -/
theorem block_compression (t η : ℝ) (e : ℕ) (h M j : ℤ) (he : 0 < e)
    (hj : |j| ≤ 7) (ht : |t - (h:ℝ) / e| ≤ η)
    (hphase : (e:ℝ) * (1/19 + 7*η) ≤ dist ((t * (e:ℝ) * M : ℝ) : UnitAddCircle) 0) :
    1/19 ≤ dist ((t * ((M:ℝ) + j) : ℝ) : UnitAddCircle) 0 := by
  rw [dist_zero_right, UnitAddCircle.norm_eq] at hphase ⊢
  by_contra! hbad
  let n : ℤ := round (t * ((M:ℝ) + j))
  have he' : (0:ℝ) < e := Nat.cast_pos.mpr he
  have hb := round_le (t * (e:ℝ) * M) ((e:ℤ)*n-j*h)
  have hident : t * (e:ℝ) * M - (((e:ℤ)*n-j*h : ℤ):ℝ) =
      (e:ℝ) * ((t*((M:ℝ)+j) - n) - (j:ℝ) * (t - (h:ℝ) / e)) := by
    push_cast
    field_simp
    ring
  have habs : |(j:ℝ) * (t - (h:ℝ) / e)| ≤ 7*η := by
    rw [abs_mul]
    exact mul_le_mul (by exact_mod_cast hj) ht (abs_nonneg _) (by norm_num)
  rw [hident, abs_mul, abs_of_pos he'] at hb
  have hlim : |(t*((M:ℝ)+j) - n) - (j:ℝ) * (t - (h:ℝ) / e)| < 1/19 + 7*η :=
    (abs_sub _ _).trans_lt (add_lt_add_of_lt_of_le hbad habs)
  linarith [mul_lt_mul_of_pos_left hlim he']

/-- A certified interval for the slow speeds can be completed whenever the
indicated bound holds for all fast parameters. The block starts at m. -/
theorem compressed_window (A B η : ℝ) (e m T n : ℕ) (h : ℤ) (v : Fin n → ℕ)
    (he : 0 < e) (hT : 0 < T) (hM : T ≤ m+7) (hv : ∀ i, T ≤ v i)
    (hAB : A ≤ B) (hη : 0 ≤ η)
    (hgate : ∀ t ∈ Icc A B, |t - (h:ℝ)/e| ≤ η)
    (hsize : (e:ℝ) * (1/19 + 7*η) ≤ 1/2)
    (hbudget :
      2 * (e:ℝ) * (1/19+7*η) * (B-A) + (2 * (1/19+7*η))/(T:ℝ) +
      n * (2/19*((B-A)+1/(T:ℝ))) < B-A) :
    ∃ t ∈ Icc A B,
      (∀ j : Fin 15, 1/19 ≤ dist ((t * ((m+j.val : ℕ):ℝ) : ℝ) : UnitAddCircle) 0) ∧
      ∀ i, 1/19 ≤ dist ((t * (v i:ℝ) : ℝ) : UnitAddCircle) 0 := by
  classical
  let M : ℝ := m+7
  let β : ℝ := 1/19 + 7*η
  let V : Unit ⊕ Fin n → ℝ := Sum.elim (fun _ => (e:ℝ)*M) fun i => (v i:ℝ)
  let α : Unit ⊕ Fin n → ℝ := Sum.elim (fun _ => (e:ℝ)*β) fun _ => 1/19
  have hT' : (0:ℝ)<T := Nat.cast_pos.mpr hT
  have he' : (0:ℝ)<e := Nat.cast_pos.mpr he
  have hM' : (T:ℝ) ≤ M := by dsimp [M]; exact_mod_cast hM
  have hm' : 0<M := hT'.trans_le hM'
  have hβ : 0≤β := by dsimp [β]; positivity
  have hvc : ∀ i, 0 < V i := by
    rintro (i|i)
    · exact mul_pos he' hm'
    · exact Nat.cast_pos.mpr (hT.trans_le (hv i))
  have hα : ∀ i, 0 ≤ α i := by
    rintro (i|i)
    · exact mul_nonneg he'.le hβ
    · norm_num [α]
  have hα' : ∀ i, α i ≤ 1/2 := by
    rintro (i|i)
    · exact hsize
    · norm_num [α]
  have hb : (∑ i, 2 * α i * (B-A+1/V i)) < B-A := by
    rw [Fintype.sum_sum_type]
    simp only [α,V,Sum.elim_inl,Sum.elim_inr,Fintype.sum_unique]
    have hcon : 2*((e:ℝ)*β)*(B-A+1/(e*M)) =
        2*(e:ℝ)*β*(B-A) + (2*β)/M := by field_simp
    have hcost : (2*β)/M ≤ (2*β)/T := div_le_div_of_nonneg_left (by positivity) hT' hM'
    have hrest : (∑ i, 2*(1/19:ℝ)*(B-A+1/(v i:ℝ))) ≤
        n*(2/19*((B-A)+1/(T:ℝ))) := by
      calc _ ≤ ∑ _i : Fin n, 2/19*((B-A)+1/(T:ℝ)) := by
             apply Finset.sum_le_sum
             intro i _
             have := one_div_le_one_div_of_le hT' (Nat.cast_le.mpr (hv i))
             linarith
           _ = _ := by simp
    rw [hcon]
    exact (add_le_add (add_le_add_right hcost _) hrest).trans_lt hbudget
  obtain ⟨t, ht, hall⟩ := simultaneous _ _ hAB _ _ hvc hα hα' hb
  refine ⟨t,ht,?_,fun i => hall (.inr i)⟩
  intro j
  have hphase := hall (.inl ())
  change (e:ℝ)*β ≤ dist ((t*((e:ℝ)*M):ℝ):UnitAddCircle) 0 at hphase
  rw [←mul_assoc] at hphase
  have hc := block_compression t η e h ((m:ℤ)+7) ((j.val:ℤ)-7) he (by
    have := j.isLt; rw [abs_le]; omega) (hgate t ht) (by simpa [M,β] using hphase)
  push_cast at hc ⊢
  convert hc using 3
  ring

theorem large_parameters (m : ℕ) (v : Fin 3 → ℕ) (hm : 50 ≤ m) (hv : ∀ i, 57 ≤ v i) :
    ∃ t : ℝ, 0 ≤ t ∧
      (∀ j : Fin 15, 1/19 ≤ dist ((t * ((m+j.val : ℕ):ℝ) : ℝ) : UnitAddCircle) 0) ∧
      ∀ i, 1/19 ≤ dist ((t * (v i:ℝ) : ℝ) : UnitAddCircle) 0 := by
  obtain ⟨t, _, h₁, h₂⟩ := compressed_window (-(1/64)) (1/64) (1/64) 1 m 57 3 0 v
    (by decide) (by decide) (by omega) hv (by norm_num) (by norm_num)
    (by intro t ht; simpa [abs_le] using ht) (by norm_num) (by norm_num)
  refine ⟨|t|, abs_nonneg _, ?_, ?_⟩
  · intro j
    rcases le_or_gt 0 t with ht | ht
    · simpa [abs_of_nonneg ht] using h₁ j
    · simpa [abs_of_neg ht, neg_mul, QuotientAddGroup.mk_neg, dist_zero_right] using h₁ j
  · intro i
    rcases le_or_gt 0 t with ht | ht
    · simpa [abs_of_nonneg ht] using h₂ i
    · simpa [abs_of_neg ht, neg_mul, QuotientAddGroup.mk_neg, dist_zero_right] using h₂ i

theorem fast_window (A B : ℝ) (T : ℕ) (fast : List ℕ)
    (hT : 0<T) (hv : ∀ v ∈ fast, T ≤ v) (hAB : A ≤ B)
    (hb : (2*(fast.length:ℝ)/19)*((B-A)+1/(T:ℝ)) < B-A) :
    ∃ t ∈ Icc A B, ∀ v ∈ fast, 1/19 ≤ dist ((t*(v:ℝ):ℝ):UnitAddCircle) 0 := by
  let v (i : Fin fast.length) : ℝ := fast.get i
  have hT' : (0:ℝ)<T := Nat.cast_pos.mpr hT
  have hv' (i : Fin fast.length) : (T:ℝ) ≤ v i := by
    exact Nat.cast_le.mpr (hv (fast.get i) (List.get_mem ..))
  have hbudget : (∑ i : Fin fast.length, 2*(1/19:ℝ)*((B-A)+1/v i)) < B-A := by
    apply lt_of_le_of_lt _ hb
    calc _ ≤ ∑ _i : Fin fast.length, 2*(1/19:ℝ)*((B-A)+1/T) := by
           apply Finset.sum_le_sum; intro i _
           linarith [one_div_le_one_div_of_le hT' (hv' i)]
         _ = _ := by simp; ring
  obtain ⟨t,ht,hh⟩ := simultaneous A B hAB v (fun _=>1/19)
    (fun i => hT'.trans_le (hv' i)) (by intro; norm_num) (by intro; norm_num) hbudget
  refine ⟨t,ht, fun w hw => ?_⟩
  obtain ⟨i,rfl⟩ := List.mem_iff_get.mp hw
  exact hh i

theorem fast_block_window (A B η : ℝ) (e m T : ℕ) (h : ℤ) (fast : List ℕ)
    (he : 0<e) (hT : 0<T) (hM : T ≤ m + 7) (hv : ∀ v ∈ fast, T ≤ v)
    (hAB : A ≤ B) (hη : 0 ≤ η)
    (hgate : ∀ t ∈ Icc A B, |t-(h:ℝ)/e| ≤ η)
    (hsize : (e:ℝ)*(1/19+7*η) ≤ 1/2)
    (hb : (2*(fast.length:ℝ)/19+2*(e:ℝ)*(1/19+7*η))*(B-A) +
      (2*(fast.length:ℝ)/19+2*(1/19+7*η))/(T:ℝ) < B-A) :
    ∃ t ∈ Icc A B,
      (∀ j : ℕ, m ≤ j → j ≤ m+14 → 1/19 ≤ dist ((t*(j:ℝ):ℝ):UnitAddCircle) 0) ∧
      ∀ v ∈ fast, 1/19 ≤ dist ((t*(v:ℝ):ℝ):UnitAddCircle) 0 := by
  have hb' : 2*(e:ℝ)*(1/19+7*η)*(B-A) + 2*(1/19+7*η)/(T:ℝ) +
      (fast.length:ℝ)*(2/19*((B-A)+1/(T:ℝ))) < B-A := by
    convert hb using 1
    ring
  obtain ⟨t,ht,hj,hv'⟩ := compressed_window A B η e m T fast.length h fast.get he hT hM
    (fun i => hv _ (List.get_mem ..)) hAB hη hgate hsize hb'
  refine ⟨t,ht,fun j hlow hhigh => ?_, fun w hw => ?_⟩
  · simpa [show m+(j-m)=j by omega] using hj ⟨j-m,by omega⟩
  · obtain ⟨i,rfl⟩ := List.mem_iff_get.mp hw
    exact hv' i

end LonelyRunnerDensity
end

section
namespace FiveRisk

structure Window where
  l : Int
  r : Int
  e : Nat
  h : Nat
  deriving Inhabited

def D : Nat := 65536
def S : Nat := 1024
def B : Nat := 4096

def up (num den : Nat) := min S ((S*num+den-1)/den)
def len (w : Window) := (w.r-w.l).toNat
def radius (w : Window) := max ((w.e : Int)*w.l-(w.h : Int)*D).natAbs
  ((w.e : Int)*w.r-(w.h : Int)*D).natAbs
def prim (u : Int) : Int := 2*(D:Int)*(u/D) + min (19*(u%D)) (D:Int) +
  max 0 (19*(u%D)-18*(D:Int))
def exactRisk (w : Window) (v : Nat) := up
  ((prim (w.r*v)-prim (w.l*v)).toNat) (19*v*len w)
def tailRisk (w : Window) (v : Nat) := up (2*(v*len w+D)) (19*v*len w)
def simpleRisk (w : Window) (v : Nat) :=
  if v < B then min (exactRisk w v) (tailRisk w v) else tailRisk w B
def baseHigh (w : Window) := up (2*(w.e*D+133*radius w)*(w.e*633*len w+D))
  (19*D*w.e*633*len w)
def valid (w : Window) := decide (w.l < w.r ∧ 0 < w.e ∧ 2*(w.e*D+133*radius w) ≤ 19*D)

def highCost (w : Window) := if valid w then baseHigh w else S

end FiveRisk
end

section
open MeasureTheory Set
open scoped Interval
namespace LonelyRunnerRisk
open LonelyRunnerDensity

/-- Exact excluded-time numerator at a grid point. Integer division is Euclidean. -/
def F (D u : ℤ) : ℤ :=
  2*D*(u/D) + min (19*(u%D)) D + max 0 (19*(u%D)-18*D)

private lemma bad_periodic (a : ℝ) : Function.Periodic (bad a) 1 := by
  intro x
  simp only [bad, AddCircle.coe_add_period]

lemma integrable_bad (a l r : ℝ) : IntervalIntegrable (bad a) volume l r := by
  let S := {x : ℝ | dist (x : UnitAddCircle) 0 < a}
  have hm : MeasurableSet S := by dsimp [S]; measurability
  have h : bad a = S.indicator (fun _ => (1:ℝ)) := by ext x; rfl
  rw [h, intervalIntegrable_iff]
  apply (integrableOn_indicator_iff hm).mpr
  apply IntegrableOn.mono_set _ inter_subset_right
  exact integrableOn_const (by rw [Set.uIoc, Real.volume_Ioc]; exact ENNReal.ofReal_ne_top)

private lemma dist_unit (x : ℝ) (hx : 0 ≤ x) (hx' : x ≤ 1) :
    dist (x : UnitAddCircle) 0 = min x (1-x) := by
  rw [dist_zero_right]
  rcases le_or_gt x (1/2) with h|h
  · rw [(AddCircle.norm_coe_eq_abs_iff 1 (by norm_num)).mpr (by simpa [abs_of_nonneg hx] using h)]
    rw [abs_of_nonneg hx,min_eq_left (by linarith)]
  · have he : ((x:ℝ):UnitAddCircle) = ((x-1:ℝ):UnitAddCircle) := by
      simpa using AddCircle.coe_add_period 1 (x-1)
    have hn : x-1 ≤ 0 := by linarith
    rw [he, (AddCircle.norm_coe_eq_abs_iff 1 (by norm_num)).mpr
      (by rw [abs_of_nonpos hn]; norm_num; linarith), abs_of_nonpos hn,
      min_eq_right (by linarith)]
    ring

private lemma integral_const_on {a b k : ℝ} (hab : a ≤ b)
    (h : ∀ x ∈ Ioo a b, bad (1/19) x = k) :
    (∫ x in a..b, bad (1/19) x) = (b-a)*k := by
  rw [intervalIntegral.integral_congr_Ioo_of_le (g := fun _ => k) hab h,
    intervalIntegral.integral_const, smul_eq_mul]

private lemma unit_integral (t : ℝ) (ht : 0 ≤ t) (ht' : t ≤ 1) :
    (∫ x in 0..t, bad (1/19) x) = min t (1/19) + max 0 (t-18/19) := by
  let a := min t (1/19)
  let b := min t (18/19)
  have ha : 0 ≤ a := le_min ht (by norm_num)
  have hab : a ≤ b := min_le_min_left t (by norm_num)
  have hbt : b ≤ t := min_le_left .. 
  have h₁ : (∫ x in 0..a, bad (1/19) x) = a := by
    simpa using integral_const_on (k:=1) ha (by
      rintro x ⟨h0,hx⟩
      have hh := hx.trans_le (min_le_right t (1/19))
      rw [bad, dist_unit x h0.le (by linarith), if_pos ((min_le_left ..).trans_lt hh)])
  have h₂ : (∫ x in a..b, bad (1/19) x) = 0 := by
    simpa using integral_const_on (k:=0) hab (by
      rintro x ⟨hx,hx'⟩
      have hh := hx'.trans_le (min_le_right t (18/19))
      have ht0 := hx'.trans_le hbt
      have ha' : 1/19 < x := (min_lt_iff.mp hx).resolve_left (not_lt.mpr ht0.le)
      rw [bad, dist_unit x (by linarith) (by linarith), if_neg (not_lt.mpr (le_min ha'.le (by linarith)))])
  have h₃ : (∫ x in b..t, bad (1/19) x) = t-b := by
    simpa using integral_const_on (k:=1) hbt (by
      rintro x ⟨hx,hx'⟩
      have hb' : 18/19 < x := (min_lt_iff.mp hx).resolve_left (not_lt.mpr hx'.le)
      rw [bad, dist_unit x (by linarith) (hx'.le.trans ht'),
        if_pos ((min_le_right ..).trans_lt (by linarith))])
  rw [← intervalIntegral.integral_add_adjacent_intervals (integrable_bad _ 0 a) (integrable_bad _ a t),
    ← intervalIntegral.integral_add_adjacent_intervals (integrable_bad _ a b) (integrable_bad _ b t),h₁,h₂,h₃]
  dsimp [a,b]
  rcases le_total t (18/19) with h|h
  · rw [min_eq_left h,max_eq_left (by linarith)]; ring
  · rw [min_eq_right h,max_eq_right (by linarith)]; ring

theorem primitive (D u : ℤ) (hD : 0 < D) :
    (∫ x in 0..((u:ℝ)/D), bad (1/19) x) = (F D u:ℝ)/(19*D) := by
  let t : ℝ := ((u%D:ℤ):ℝ)/D
  have hd : 0 < (D:ℝ) := by exact_mod_cast hD
  have ht : 0 ≤ t := div_nonneg (by exact_mod_cast Int.emod_nonneg u hD.ne') hd.le
  have ht' : t ≤ 1 := (div_le_one hd).2 (by exact_mod_cast (Int.emod_lt_of_pos u hD).le)
  have hu : (u:ℝ)/D = t + ((u/D:ℤ):ℝ) := by
    have he : (u% D:ℤ) + D*(u/D) = u := Int.emod_add_mul_ediv u D
    have he' := congrArg (Int.cast : ℤ → ℝ) he
    push_cast at he'
    dsimp [t]; field_simp; linarith
  have hfull := (bad_periodic (1/19)).intervalIntegral_add_zsmul_eq (u/D) t (integrable_bad _)
  simp only [zsmul_eq_mul, mul_one] at hfull
  rw [(bad_periodic (1/19)).intervalIntegral_add_eq t 0, zero_add, unit_integral 1 (by norm_num) le_rfl] at hfull
  norm_num at hfull
  rw [hu, ←intervalIntegral.integral_add_adjacent_intervals (integrable_bad _ 0 t) (integrable_bad _ t _),
    unit_integral t ht ht',hfull]
  unfold F
  push_cast
  dsimp [t]
  have hm : min (((u%D:ℤ):ℝ)/D) (1/19) = min (19*((u%D:ℤ):ℝ)) D /(19*(D:ℝ)) := by
    rw [← min_div_div_right (by positivity : 0 ≤ (19:ℝ)*D)]
    congr 1 <;> field_simp
  have hx : max 0 ((((u%D:ℤ):ℝ)/D)-18/19) =
      max 0 (19*((u%D:ℤ):ℝ)-18*D)/(19*(D:ℝ)) := by
    rw [← max_div_div_right (by positivity : 0 ≤ (19:ℝ)*D)]
    congr 1 <;> field_simp; ring
  rw [hm,hx]
  field_simp
  ring

theorem simultaneous_of_integrals {ι : Type*} [Fintype ι] (A B : ℝ) (hAB : A ≤ B)
    (v α : ι → ℝ) (hv : ∀ i, 0 < v i)
    (hc : (∑ i, ∫ t in A..B, bad (α i) (t*v i)) < B-A) :
    ∃ t ∈ Icc A B, ∀ i, α i ≤ dist ((t*v i : ℝ):UnitAddCircle) 0 := by
  classical
  by_contra! hn
  let f (i : ι) (t : ℝ) := bad (α i) (t * v i)
  have hInt (i : ι) : IntervalIntegrable (f i) volume A B := by
    simpa [f, (hv i).ne'] using (integrable_bad (α i) (A*v i) (B*v i)).comp_mul_right (c:=v i)
  have hpos (t : ℝ) (ht : t ∈ Icc A B) : 1 ≤ ∑ i, f i t := by
    obtain ⟨i,hi⟩ := hn t ht
    have hfi : f i t = 1 := if_pos hi
    rw [← hfi]
    exact Finset.single_le_sum (f := fun j => f j t) (fun j _ => by dsimp [f,bad]; split <;> norm_num) (Finset.mem_univ i)
  have hsum : IntervalIntegrable (fun t => ∑ i, f i t) volume A B := by
    have heq : (fun t => ∑ i, f i t) = ∑ i, f i := by
      funext t; simp only [Finset.sum_apply]
    rw [heq]
    exact IntervalIntegrable.sum Finset.univ (fun i _ => hInt i)
  have h := intervalIntegral.integral_mono_on hAB (intervalIntegrable_const) hsum hpos
  rw [intervalIntegral.integral_const, smul_eq_mul, mul_one, intervalIntegral.integral_finsetSum (fun i _ => hInt i)] at h
  exact (not_lt_of_ge h) hc

end LonelyRunnerRisk

namespace FiveRisk
open LonelyRunnerDensity LonelyRunnerRisk

noncomputable def left (w : Window) : ℝ := w.l / (D:ℝ)
noncomputable def right (w : Window) : ℝ := w.r / (D:ℝ)

theorem exact_integral (w : Window) (v : ℕ) (hv : 0 < v) :
    (∫ t in left w..right w, bad (1/19) (t*v)) =
      ((prim (w.r*v) - prim (w.l*v) : ℤ):ℝ)/(19*(D:ℝ)*v) := by
  have hv' : 0 < (v:ℝ) := Nat.cast_pos.mpr hv
  have he (a : ℤ) : (a:ℝ)/(D:ℝ)*v = ((a*v:ℤ):ℝ)/D := by push_cast; ring
  rw [intervalIntegral.integral_comp_mul_right _ hv'.ne',smul_eq_mul]
  unfold left right
  rw [he,he]
  have h := intervalIntegral.integral_add_adjacent_intervals
    (integrable_bad (1/19) 0 (((w.l*v:ℤ):ℝ)/D)) (integrable_bad _ _ (((w.r*v:ℤ):ℝ)/D))
  have hp (z : ℤ) : (∫ x in 0..((z:ℝ)/D), bad (1/19) x) =
      (prim z:ℝ)/(19*(D:ℝ)) := by
    simpa only [F, prim, Int.cast_natCast] using (primitive (D:ℤ) z (by decide))
  rw [hp,hp] at h
  change (prim (w.l*v):ℝ)/(19*(D:ℝ)) + _ = (prim (w.r*v):ℝ)/(19*(D:ℝ)) at h
  rw [show (∫ x in ((w.l*v:ℤ):ℝ)/D..((w.r*v:ℤ):ℝ)/D,bad (1/19) x) =
    (prim (w.r*v):ℝ)/(19*(D:ℝ)) - (prim (w.l*v):ℝ)/(19*(D:ℝ)) by linarith only [h] ]
  push_cast
  field_simp [hv'.ne']

theorem up_bound (n d : ℕ) (hd : 0 < d) (h : up n d < S) :
    (n:ℝ)/d ≤ (up n d:ℝ)/S := by
  have he : up n d = (S*n+d-1)/d := by unfold up at *; omega
  have ht := Nat.lt_div_mul_add (a:=S*n+d-1) hd
  have hh : S*n ≤ up n d*d := by rw [he]; omega
  apply (div_le_div_iff₀ (Nat.cast_pos.mpr hd) (by norm_num [S])).mpr
  rw [mul_comm (n:ℝ)]
  exact_mod_cast hh

theorem length_eq (w : Window) (hl : w.l < w.r) : right w-left w = (len w:ℝ)/D := by
  have hh : ((len w:ℕ):ℤ) = w.r-w.l := by unfold len; omega
  have h' := congrArg (Int.cast : ℤ → ℝ) hh
  push_cast at h'
  unfold right left
  rw [h']
  ring

theorem exact_bound (w : Window) (v : ℕ) (hl : w.l < w.r) (hv : 0 < v)
    (h : exactRisk w v < S) :
    (∫ t in left w..right w, bad (1/19) (t*v)) ≤
      (right w-left w) * ((exactRisk w v:ℝ)/S) := by
  have hw : 0 < len w := by unfold len; omega
  have hwr : 0 < (len w:ℝ) := Nat.cast_pos.mpr hw
  have hd : 0 < (D:ℝ) := by norm_num [D]
  have hv' : 0 < (v:ℝ) := Nat.cast_pos.mpr hv
  let n : ℤ := prim (w.r*v)-prim (w.l*v)
  have hn : n ≤ (n.toNat:ℤ) := Int.self_le_toNat n
  have hn' : (n:ℝ) ≤ (n.toNat:ℝ) := by exact_mod_cast hn
  have hc := up_bound n.toNat (19*v*len w) (by positivity) h
  change (n.toNat:ℝ)/(↑(19*v*len w:ℕ)) ≤ (exactRisk w v:ℝ)/S at hc
  push_cast at hc
  rw [exact_integral _ _ hv, length_eq _ hl]
  apply le_trans _ (mul_le_mul_of_nonneg_left hc (div_nonneg hwr.le hd.le))
  change (n:ℝ)/(19*(D:ℝ)*v) ≤ _
  field_simp
  gcongr

theorem tail_bound (w : Window) (v T : ℕ) (hl : w.l < w.r) (hT : 0 < T) (hv : T ≤ v)
    (h : tailRisk w T < S) :
    (∫ t in left w..right w, bad (1/19) (t*v)) ≤
      (right w-left w)*((tailRisk w T:ℝ)/S) := by
  have hc : 0 < len w := by unfold len; omega
  have hd : 0 < (D:ℝ) := by norm_num [D]
  have ht : 0 < (T:ℝ) := Nat.cast_pos.mpr hT
  have ht' : (T:ℝ) ≤ v := Nat.cast_le.mpr hv
  have hwd : 0 < (len w:ℝ) := Nat.cast_pos.mpr hc
  have hL : 0 < right w-left w := by rw [length_eq _ hl]; positivity
  have hint := bad_integral_bound (1/19) (left w) (right w) (v:ℝ)
    (by norm_num) (by norm_num) (by linarith) (ht.trans_le ht')
  have hfrac := up_bound (2*(T*len w+D)) (19*T*len w) (by positivity) h
  change (↑(2*(T*len w+D):ℕ):ℝ)/(↑(19*T*len w:ℕ):ℝ) ≤ (tailRisk w T:ℝ)/S at hfrac
  push_cast at hfrac
  apply hint.trans
  apply le_trans _ (mul_le_mul_of_nonneg_left hfrac hL.le)
  have hi := one_div_le_one_div_of_le ht ht'
  rw [length_eq _ hl]
  calc _ ≤ 2*(1/19)*((len w:ℝ)/D+1/(T:ℝ)) := by linarith
       _ = _ := by field_simp

theorem simple_bound (w : Window) (v : ℕ) (hl : w.l < w.r) (hv : 0 < v)
    (h : simpleRisk w v < S) :
    (∫ t in left w..right w, bad (1/19) (t*v)) ≤
      (right w-left w)*((simpleRisk w v:ℝ)/S) := by
  by_cases hvb : v < B
  · simp only [simpleRisk,if_pos hvb] at h ⊢
    rcases le_total (exactRisk w v) (tailRisk w v) with hh|hh
    · rw [min_eq_left hh] at h ⊢
      exact exact_bound _ _ hl hv h
    · rw [min_eq_right hh] at h ⊢
      exact tail_bound _ _ _ hl hv le_rfl h
  · simp only [simpleRisk,if_neg hvb] at h ⊢
    exact tail_bound _ _ _ hl (by decide) (by omega) h

end FiveRisk
end

section
/- Generated by StationarySevenData.cpp. -/
namespace LonelyRunnerCertificate.StationarySeven

private def intervalCodeL0G0 (j : Nat) : Nat :=
  match (j >>> 0) % 16 with
  | 0 => 0x21883f6a000044947ed400008a90fed8000115220d90000213c3fce000042787f6c0003c80f73180000ea91af50000f027dcc60001e237b98c00007940e2f800022a543f70000892f0d7e00003e5077cc000080a0ef98000102b1df300006102bfc60000c1c17e340001840afe9800050d79f9f0000b4ef6752000039106bd4000000080010009800100020012286a3946000050d47ed40000a1a92c58000132c21b1000027e04362000040506bd400008158e2f8000132c23f100007942e98e00018ed30d8400009538e1f800012a71fb50000f287dd5e00016e7acea400008e690d88000127621b10000254e43620000dd91b0ac0001b8835e6800037646d370000b7bb6752000042787ed400008980fda800011521fb50000f287dcc600008a950d840001840afc68000143521b10000286a47e2000045486fac0003bd6f59780007943eb2f0000a1af389a000040ac6e840001bb235e680000f281af50000205635ea000045486bd400009538d7a800014351af50000
  | 1 => 0x1f2835ea000042786bd400008980d7a8000109e1c5f0000226038be00004548717c000286bcf1e8000632ec36100009f29389a0000449483640003ca1f6ad80007943ebcd0000f11bdab60001e237af340003c46f5978000229a43610000454a882a0001119e1afc00028484e998000102b1e09000050229a020000ef59d31c000286bcf4a800050d79d010000a0453a020001408a71340001e50bacc80006396c3610000c76988ae0000a1ad340400008e68ef9800012761df30000254e3be60000499c8c2c00009539185800011301fdb0000239a3f6a000049d87ed40003c41f757800012a721e90000f11bdd5e0000473487a400007410d7a80005bddb5c7000020563dd600016f76d604000080a0e2f800037646cd500006de6d79a0000dd6daf3400018382ff1800037646c8100006df8d9020000dbf1af340001badb6b7800037646d9100006ec8db0a0000dd6db4dc000095391f8800037646d6f000022a43d120000427877cc00008980ef9800011521df30000
  | 2 => 0xd5d7a4660001ac534abc00008158e998000102b1ea70000d495a46600003ee074cc00008068e9980006a4ad39f0000201a3dd600005830a604000286bd04880006bcad5e700001c7835ea0001af2b53d400035e56b0b80006bcad4cd0000d795a73e00005638a5dc000358a691980006bcad46b0000d795a55e00005830a82c0000ad614bb8000160c29770000d795a466000050d477cc0000a1a906580001358237f0000239a41b200004cb08224000096e11858000132c1fb5000027e03f6a00004f6c8c2c0000a1a918580007943eec70000788ce98e0001e2dbbabc000099610f48000132c230b00002318436200003ee06bd400008068dcc8000102b1bab0000205639ca000040ac765c0002dc6d9d4800010141b9b000026b047e2000141f27134000286bcf908000132c243d000025b847e200004cb090fc0000a1a921f800013f023f1000022a43dd60001e04facbc0001e50ba7d80000f941bab00007942edb60001de53acbc00007ca0dbd80000f1b1af50000
  | 3 => 0x24ce43d2000049d887a4000092f90d8800012a721fd000024ce43620001ad0348cc0002deeda9e80005b1bb3a90000b7bb67c200016e36d28400035b7e9cf80005b9eb4a10000b7bb691e00016f76d284000358a69ae80000fb81c5f00001d9638da00003b2c717c0003531691980000fb81cc10000b7bb6bce00003aa4717c000358a69cf8000373d6bcd00006e7ad88a0001ae3751ac00035a06a35800036896bcd00006e7ad9020000dcf5b4dc0001840aff6800015d6297700002c1854b600005830acf40000ac014c0800015f72a3f00002aee52ee00005638a6040000afb95058000158029770000d629a8d6000045487a6c00035e56a0980000f941d7f00001f283a660000405074cc0000b06151f800010141eeb0000d5d7a73e000042787bac0000b0614dd800010d71fef0000d795ab960000435c7ed400008a90ff3800011522091000021884122000044947f9c00035b7ea35800011251fdb00002c185396000057dca5dc0003c40773180007883ee630000
  | 4 => 0x213c38d2000042787a9c00008338e998000109e1d33000022603a6600004310782400008928f04800010d71eeb000022403dd6000044c07d1400008c610f4800011cd1af5000024ec35ea000044c0747c00008620f75800011251eeb00001e3638be00003e50717c00008e68e2f800012761c5f0000254e38be00004a9c7b7400008620ef9800011251df3000022603c12000044c07bac00008e68f53800012a72067000022403f6a000045b07ed400008c60ff38000118c20910000231842860001435e7f9400008fb90a1800011f722bd000023ee3f6a0000499c7ed400009538fed800012a72167000023ee41b20000499c83640000953906c800037646c45000023ee43d2000047dc8c2c00035b7ea66800011301fe7000023183f6a000047347f6c0000953919680001276230b0000d6dfa5820001adbf48cc0000953915e800011f721b10000f1d1dcc600003b2c6d2400035e56a8580007880eeaf0000239a457a0001af2b4b04000356ce96080006b14d2c10000
  | 5 => 0xef29d79a0000f13dd31c0000a8693f4800077adecd500002a1a4d02000056009a040000afb93968000160c27150000c7698b3e0001deb7b4040000afb940a8000160c281500002b00502a00005638a0540003bd6f6ad800015f7286d00002bee524600005830a48c0000ac71436800015ac281500002b584dde0001e20facbc0003c09f5fd800014f5281500001e503a660001a92b4b040003c41f6f780007813ed5b0000f107dab6000053d4a1b40003bd6f5e68000507c9e3d0000a0f93a66000053d49a040000b0613408000160c26ef00002c1850da000056b0a1b40000a6293408000158e268100002b584d02000058309ccc00009010d7a800012a71e090000254e3dd6000047dc7bac00009338fd3800012a71fb7000023183fb60000499c7f6c00008fb8fed80001267207900001d9636da00003b2c6fac0003575e9ae8000125f21e900001ecc35ea0001ab3f48cc000080a0dd58000100d1c690000202838d20001ab674e7c000078b8d7a80000f661b6f0000
  | 6 => 0x2c184b760000583099bc00009e811f88000500c9c4d0000c76989720000efe1d31c00031da61fe8000160c28b10000d795a6ba0000527c8fc40000a8691f88000158023f100002bee47e200005830916c0000b06129c8000160c26210000d681a5820001ad034d7400035b7e9ae8000136e23f100001f703846000040346eac000286bce35800014f52539000029ea4c420000a1ad35ec0002dc6da9e800013d02467000027b648d200016e36cf840000a7a91f88000158e23f100002c18487e00005830996c0000b0612c58000131123f10000298a4c1600005190962c0000a7a92c58000158e258b00002b584b1600004034717c0000a7a93778000158e26ef0000a025389a000051908fc40000a62921f800014c5258b00002b5847e2000053148fc40000ad6126e8000160c23f1000022a439120000454871a400008620ede800011521de10000f027d67a0001e04fb4040001e233b6d80007794ed010000a1af3a660000427878240003525692480007813ebcd0000
  | 7 => 0x213c37560000419c6eac000084f0e2e800013db239f000028c84616000053d48c2c0000ac711858000160c242b000022603756000044c071a40000a7a921f8000158e243f0000239a381200004734782400008e68f75800063b4c491000023183dd6000047347e040003575e960800011d71c33000024ec3c12000049d87bac000093b0fd58000132c21fd0000265841b200004cb0916c000096e10f480000f941c690000265838c200004fc06bd40000a628d7a800015ac1d0100002c183a320000583079540000b060ef9800015461fb500002bee4dde000049d87f6c000093b106c80001580286d0000239a428600004fc082e40000a628fda800015ac1fb500002c183f6a0000559886c40002d7959d480007943edef000025b8436200004fc08c2c0000a6290d8800015ac21b100002c1843620000570093dc0000b0613288000160c260d00002c184d3e00003e2c6bd40000a6191f88000151b24b900002aee47e2000057588fc40000b0612348000160c250f0000
  | 8 => 0x58306bd40000a320efa800014f51ec900002b1c48b60000499c7824000096e0f7f800013581e09000027b63c120000519078240000a7a8f048000158e1fab00002c18411e000055247f6c0000b06106c8000156921e90000209835ea000042406bd40000a8d918580001577232d00002bac479200009f91340400009e811858000149f23d100002a1a4616000056008c2c0000afb92138000160c23870000
  | _ => 0
private def intervalCode (i : Nat) : Nat := ((intervalCodeL0G0 (i / 64)) >>> ((i % 64) * 47)) % (2^47)

private def interval (i : Nat) : Nat × Nat × Nat :=
  let v := intervalCode i
  (v % 131072, (v >>> 17) % 32768, v >>> 32)

private def nodeCodeL0G0 (j : Nat) : Nat :=
  match (j >>> 0) % 16 with
  | 0 => 0x16c94060000740b00004c2200004c030158740b000048210142740b012a740b0124741600003c20010a740b0000481f01004c020000480800e8740900dc801000d8480800d04c030000440700cc481f0000041e00c2481d0000441c009c8c13000074160000481b0000481a0000480f008474160000401900000418008048130000041700784c03000048130060741600003c1500003c14005c48130054480a003680100000441200000411000004100032480f0000400e002c48060000440d002244000000400c001a4c0300003c0b0012480a0000400900000408000e4407000840010002480600003c050000040400000403000004020000040100000400
  | 1 => 0x4267416041c4c0203fe844303f8844200000442000044410000444003bac01000008c3303b4c03f0000443f0000803e000080100000803d03ae8c330000403c03a68c33037ad02c0000443b0000443a03748011036c801003628010035480100344801003328010031e80100308801002f0801002d6801002ba801002948c39028c9838000040370270843600000435024c8c33000040340000403302444c030224883000004832000004310000043001ded02c0000442f0000442e00004c2a0000442d0000442c01d84c040000482b01d44c2a000004290000042801c848270000402601ae740801a08c1f00006c2500004c040198782400003c2400004023
  | 2 => 0x7ce8c130796b4170000781707888c330000405607847416077e741607767416076c7416075e78170750741607407416072e7416071878170702741606d6940600008c1306b0d405000098550000983806a6ac4c069aac5406968c13068e983806888c1306688c130656ac540000445300003c520000485106348c13062888300616741605ced4050000ac500000c04f05c4d02c0000884e05b0d02c0000444d05a6ac4c00003c4c0590c04a00003c4b00003c4a056ad02c00003c49053ad02c053674160530741605287416051e74160508881504fa741604ea741604d87416047b081400003c4800003c4700003c460000744500003c4404647416043e8c13
  | 3 => 0x6c6a0b1878070b0a84690af078070ae28469000044680ad26c6600000467000004660aac8c1f00006c62000048650a986c620000046400000463000038620a8c4c010a74785f0a6a884100004461000044600000445f0a4c801c0a30b4580a02d4050000b05d09eed02c09e4ac4c09d6b05d09c0b05d00003c5e00003c5d099ac011000080110000805c0992805b098a8c330980805a0000445b0000405a0938d0130000b4170000980400008c390922b417091e8c1309168c39090c8c1309008c1308ee941b0000845908e6983808d68c1308c48c1308b08c39089a8c1308828c1308688c13084c8c13082e8c39080e8c13000078580804845707f07817
  | 4 => 0x4c8000004c7f00004c7e00004c7d00004c020d7e847100006c710d76887c0000487c0000487b0000487a0d6074080d5c78070d527c750d24a0070d16b879000044790d06a01e00006c7800006c77000074090d0278070cfe74090cd2c010000084690cb6b80e000040760cb284690cac84690ca474090c9878070c8c74090c8080100c7274090c6680100c5674090c4474090c30740900006c660c2a6c660c1474090bfa74080bec8c1f0be27c7500004875000048740bd26c710000407300004072000040710bba74090b92b80e000040700000406f0000406e0b8c6c620b6094060000846d0b56a0620000886c00006c6b000078070b508c1f0b308c1f
  | 5 => 0x109c740b1090740b1082740b1072740b1060740b105a7416102ca007101eb8790000748f0000848e101a7807101478070fe0d0690000a88c0000908d0fd8a88c0fce84690fc478070fba740b0fae740b0fa084690f92740b0f82740b0f7c7416000044690f6a740b0f56740b0f36a88c00003c8b00003c8a0e226c660f20740b0eeaac0b000070890eda8c1f0ec88c130eb48c1f0eaa740b0e9e740b0e90740b0e80740b0e6e740b0e5a740b0e44740b0e2c740b0e2674160e226c62000004880df690020deaa0070000848700007c860dc8c41f00008c85000094810000948400008c1f0dbea01e00008c830db2a0820dae8c1f000074080da48c7e0d9a9481
  | 6 => 0x146a78241454740814468c1f142c780c1414a062141074091408782413e4b8190000409713a0c40700009896000094950000940600009494139aa00700008c93138cac0b137eb87900008892136eac0b0000a0620000a01e1360b8911354a0071346a007000098801330ac0b13249490131694061306940612f4940612eaa06212e48c1f12d0940612ba94061296d06912928c13127a94061270a06212569406123a9406121c940611fc940611da940611aaac0b00009021119c8c1f118c8c1f117a8c13116aa88c11568c1f114c740b1140740b1132740b1122740b1110740b10e4a00710d6b8790000883010d2780710cc780710ba8c1310b0846910a67807
  | 7 => 0x17068010000034a817004001000034a716f24c00000044a616d67ca516c2a00716baaca416a0a889168ec0111676a0070000805b1666a01e00007ca31650a062164c78071642805a163e7807163a740916307ca21614b098000074a115eec0110000a88a15e6805b15e28469000040a00000409f15b894080000780c15a2a49d0000749e0000749d1578c41f0000949c0000941b1574a09b0000849a1570941b1564a06215608c1f15588c1f15489804153c8c1f1538740815229475000078240000789915188c130000749815147c75150c7c751504740814fc782414f0780c14e4740814d6740814c4941b14b4740814a2941b14907408148878241472780c
  | 8 => 0x1b208c131ae8b4171ae474161ade74161ad674161ac878171aba74161aaa74161a9874161a8278171a6c74161a4094061a3a94af000064af000078a71a1a8c131a1494a819fc78a719b8ccac000094a818aa80ac18a6741619b2741619aa7416199880ac000034ac198a7416197a741619687416194494a8000034ae192e7416191278a719084c0218f078a718b2c010000080ac18aa8c3318a680ac18a0801118988010188e8010188280101874801018628010184e801018388010182080101806801017ea801017ce78a7000048ad17b080ac17a84c03178a80ac1780481d176478a7000034ab174c741617444c03172c7416000034aa000034a91724480a
  | 9 => 0x1fde84361fce78be1fb678a71f72ccac1f5c8c331f4a80ac1f3680ac1f2080ac1f0880ac1ee494a81ec880ac1e9c94061e7cd0bd0000c8bc00008cbb00008cba00008cb91e7694af1e56d02c000078b8000044b71e3490211e2e94a81e1678a71e1080b01dfc88301db8ccac000094b61da6e42a000090b5000080b400004cb3000080b21d86d02c000080b11d7a94a819b280b01d7080ac1d6480ac1d5680ac1d1ed02c1d0c80ac1cf880ac1ce280ac1cca80ac1ca694a81c8a80ac1c6e78a71c5080ac1c444c011c26801c1bfcccac1bd6c011000080b01bce805b1ba494a71ba078a71b9a78a71b9278a71b8878a71b7a78a71b6680ab1b5478a71b4078a7
  | 10 => 0x2504c01024eac01024cec01024b0c03d000080c4248accac244ef4c30000d02c18a68c3319b28c332424ccac2404d02c23dec01118a680b023b6c010238cc0102360c0102332c01019aa8c33232e80ac232880112320801023168010230a801022dac01022a8c01022a08c33229c80ac22968011228e80102284801022788010226a8010225a80102226c0102216801021e0c01021a8c010216ec0100000b80e000094c2216494a8215894a8214a94a8210ec01020e494a720b2f4c0000084c120ac94af2098b80e20908c3920848c39207e78a7207678a7206c78a720568c39204878a7203480ab202278a71ffe94ad000084c01ff894a8000078bf1ff08436
  | 11 => 0x2822b80e2816949027f6d0d200008cd227c8e43827bea8cf000034d127aab80e000044d0279ca8cf000034cf27988c39278e948127848c7e277e94af000084ce275e8c7a275694ad274c94ad274694a8273c90512734887c270e94a70000844327068c3926fc884126f880b026f478a726ee78a726e678a726dc78a726ca844326bc78a726a880ab269678a7268278a726668443260900100000f4cd25ed282c0000c0cc0000cccb0000c0ca0000ccac0000c0100000c0c925cb04330000e42a0000bcc825c2ccac25b8ccac25acccac259ae42a000080c7258cccac000080c62582c0102576c0102568c0102558c0102546c0102532c010000094c5251cc010
  | 12 => 0x2d5e74162d20ccac2cccf4c32cb9180d000074e22cb4f4d7000044e10000c4e02c9ef0df000034df2c7b08140000c0de2c5ef4d7000034dd2c46c4d1000034dc2c0b08142bd6f4d7000034db000034da2bce94a82bc494a82bb894a82baa94a82b9a94a82b8894a82b7494a82b5e94a82b2ec4aa000034d92adb08142aa6c4a9000034d8000064d72a8894a82a6894a82a4694a82a04ccac29da94a729cc980429c08c1329bc78a729a68c13299280ab297e78a7295e8c13291accac2910741628e4900228e094a7000084d628c0c88728aee4380000b0d5000094af28a694a7288ec03d288894af287e94a7284700bb0000d0d4283cb80e000048d3283694af
  | 13 => 0x327880ab326478a7325a741631f510ac0000f4c30000e4e831ecf4c30000c0e7000094e60000d40531e6d40531e2ccac31d8d40531d0ccac0000c4e531bee42a31b4ccac31a8ccac319accac3186d4053174ccac3162e42a000088e4314ad4053134ccac311cccac30eef4c30000c0e30000ac4c30d2ccac0000c04a30c8c04a30a6d4053092d02c3072ccac3050ccac302cccac301ae42a2ffad02c2fd4ccac2fa8d4052f9ed02c2f88c04a2f58d4052f2accac2efaccac2ec8ccac2e94ccac19aa80ac232e74162e8e74162e54d4052e1cccac000088152e1688152e1680b022a080ac2e0c80ac2e0080ac2df280ac000034b02dde88152da4ccac2d68ccac
  | 14 => 0x367ad0d2366ca8bf3646d405363c988036329481362494063614940635eed40535ea8c1335d8940635c4940635ae9406359694063582b81a000080f435689406354c9406354694af35289406000080ab3508940634e6940634ccc4f3000080f3000080f2348ad0133484d8f1347ad4f0346ee4eb00004cef00004cee00008ced00008cec3438f4c30000ac543426e4eb00004cea0000a8e927bea8e93418ac54340aa8e934068c13340094a833fa8c1333f0905133e68c1333da8c1333ca902133ba8c1333a88c13339290213382a8e9336c8c1333548c133344a8e9000034e9332a8c13330e8c1332ee902132c894a732b2a8bf32a68c1332a278a7328c8c13
  | 15 => 0x3b54b4173b44b4173b32b4173b1eb4173b08b4173af0b4173ad6b4173aa8ccac3a84b418000078183a5eb4173a36b4173a3274163a2c74163a02b41739d6b41739d0781839c8781739be781739b278173984b4173954b4173922b41738eeb417000078fb38e094a838ce94a838c8781838c0781738b6781738aa7817389a78173888781738747817383eb41737f6cc030000c4fa000094a737d6d01337befcf90000acf937b4d40537a6d0bd3792d0bd00008cf8378cacf7000048f7377eb8913766c4f2000080f6376294a7373ad8af3730d405371cd4053706c4f5000064f536e4d40536d0d02c36cc94af36c494a736be94af36b0ac5436a694a7369a9490
  | _ => 0
private def nodeCodeL0G1 (j : Nat) : Nat :=
  match (j >>> 0) % 16 with
  | 0 => 0x3f6294a73f4a94a73f38b4173f2c8c393f2678a73f1e78a73ee6d0133eca94a73ec494af3ebc8c393eb08c133e9a8c133e6eb0ab000081023e6a80ab3e6280ab3e5880ab3e4c80ab3e3e80ab3e2c80ab3e0c94a73dea94a73dd8b4173dcc8c393db68c393d74d0133d68b4170000790100007900000094ad3d52b4173d4c8c133d36a8bf000078ff3d2c8c133d2694a83d1a8c133c7c84363d0894ad3d0294a81ff084573cf28c13000078fe3ce08c133cc894ad3cb28c133c9a8c133c808c133c7c78be3c608c133c3e94ad3c3880f33c2c78171fce78173c0694a73bfe8c393ba8f0170000b8fd0000b4fc3b94d4053b82ccac3b78b8fb3b6eb4173b62b417
  | 1 => 0x4368801c434e801c4332b45842f4f4c30000b10d42e6b05d42d6b05d42c4b05d42bc94a842b294a842a694a84280c0114278805b426c94a84262805a425494a800003d0c4238801c41f2cca741ead00f41ded01341ccd01341c2e10641acd0130000b8fb41a2b1024190bd0a0000950b0000790a4170d0134160d4050000ad09413af4c04134acf74128b4174118b41740f0d8af40e2b41740d0b41740cab5080000410840c294a74098d00f0000b4584090a8bf00004907407eb4584068b45840648c3940589804404a94a7401cd0134012e10600008105400094a73fc900bb000085043fc294af3faeb819000079033fa2941b3f9c94a83f8c941b3f7894a7
  | 2 => 0x48bf10ac48b4d40548acccac489accac4888e42a485af4c3483eccac481cd4054808d02c0000791247e4ccac47d4b05d47a8d405475320050000e0b00000c011474ad4054740d405472ee0b04720d44e4710d40546fed40546f4c01146e8c01146dac01146cac01146b8c01146a4c01146a0c511468ac0114672c0114658c011463cc011460ee0b00000811045e4d40545b8d405458ad4054562c05b4556ccac4544e42a453ac10f0000810f0000810e451cbca344e0f4c344d6805a44bab4fe44ae801c4492b458448a805b447c801c4452ccac444a805b443a801c4428801c440cb45843e2ccac43bcc011229c80b043b4805b43aa805a4396801c4380801c
  | 3 => 0x4c3488414c1e785f4c1488414c1084364bd4bd244bb8f0fc4bb0f4e60000d44e4b8310ac0000ed094b7af4c30000c03f4b70d4054b68ccac4b3910ac4b30f4c3000081234b2ad4054b01010f4af904330000c1220000c10f0000c1214aeed405000081204acb04330000b91f4abcd44e4aacd4054a9cdd1e4a8ad40546f4c10f4a7ec11b4a76ccac00007d1d4a6accac4a58e42a0000791c0000811b0000811a0000801c000081194a3cb9184a32bd1700007d1700007d1600007d1549f8f05849f0f4c30000ad1449e6f4c349d6d40549c4d405499ef4c30000b5134996b4ff498cb4584980b4584972b4584962b4584950b458493cb4584924b458490ab458
  | 4 => 0x4f2ad4054f14c04a4f108c394f068c7e4ee0d4054ed881344ecc94904eacd0d24ea8941b4e7ae4384e66b80e000041354e58a8cf4e50941b4e46948100004d3400004d3300004c014e2e7d2b4e22907c4decf4c34de88c134de28c134dd890514dcc8d324db2bd2600008531000085304da89051000084364da0912e0000052f0000052e4d98887c0000492d0000492c0000492b4d7a852a4d7094a74d46d00f0000a8bf4d32a8bf4d2494a74cfcc441000089290000892800008841000089274ce2bd26000081264cde8c134cd48c134cca85254cbe941b4cb488414caa80604ca2785f4c98785f4c8e88414c82785f4c74785f4c64785f4c52785f4c3e785f
  | 5 => 0x530eb4580000a94252fcb45852f6b5130000411352e2b4580000a8cf52bcd00f52aab4585294b458526cd07f00009941000095405262a8bf5254a8bf524a9880523e9490522e987e0000913f520ed13c0000c93e5204d40500008d3d00008d3c51dcd8af51c8d40551b2c4f55190d405518894a7518294af5174ac54516894905148d0d2513e988051348c7e5124947d00008d3b5106c9270000893a0000893950ccfd260000c9380000c5370000bd260000c53650bae0b050b0c93150a8c13050a0bd265096bd26508abd26507cbd26506cbd26505abd265046bd265030bd265018bd264ff2d0134fe8e1064fbce0b04f94d07f4f7cc4f24f7094904f50d0d2
  | 6 => 0x5626480a0000355655f891550000895455e6ad5300008552000081510000815055c8c11955b6d0130000c14f55b0b14e0000814d00007d4c558acca70000b918557ed07f556cd07f5560bd165556b1025546b9185532b9185528bd17552494a7550cb918550494a754dad02254c8f0580000e10654c0f4c30000954b54b6f4c30000dd4a0000a94954b0e9480000794854acd00f549ee1470000bd4600009490000095455480d00f00009144000091435450f0580000d0d25442d0d25432d0d25420d0d2540cd0d25404b4ff53fab4584128b45853ecb45853dcb45853bad00f5386f058537ef4c35374f4c35364d4055352d4055334e438532ab458531eb458
  | 7 => 0x5948995b593e7807593280ac59267807591e6d5759166956590c69565900695658f2695658ee6c6658e86d5958d8695658ae94a758a678a7589c78a758868c1f587e6d5758766956586c695658606956585269565842695658306956582c6c6258266d5957fa900257f09d5d57e694a757dc8c7e57c0847157aa7408577e9d5d0000695c5766995b0000655b575e74095752780700006d59574a6d570000695a5742695657386956572c6956571e69560c2a6d59570e695656f4740856ec78a756de695656cc695656c66d5900000559569a940600006d5800006956568c6956567c6956566a695656566956564c4c02563a69560000395756364808562e4c03
  | 8 => 0x5cf69d5d5cf0a0625cd8995b5cc4b80e000069625cbc74095c9ca0625c986c625c906d575c8a6d595c8269565c7c6d595c7269565c6c6d595c6069565c5269565c4269565c3c6d59000005615bf8c55d5bdec41f0000a15e5bd0b8795bcca09b000085600000455f5bc894a75bc0a15e00006d5e5bb69d5d5bae94a75ba294905b9494065b8494065b7294065b5e94065b4894065b28d0bd5b2294af5b0a94065af094065ae6a0625ae08c1f5ac4940600006d575aa694065a8694065a6494065a3c9d5d5a2890215a128c1f5a0a6d575a02695659f8695659ec695659c694a759be78a7589c780759b2780759aa6d5759a2695659986956598c695659609d5d
  | 9 => 0x60807807607678076054a1576046b8790000696c0000846800006d6b601ac01060127409600680105ff484685fd29d5d5fc678075fa29d5d5f7c9d5d5f549d5d5f4ea0665f4674095f26a0665f226c665f1a6d575f1269565f0869565efc69565ed29d5d5ea894080000856a5e9e9d5d00007d695e9094a75e88a15e5e70cd6800004967000005665e5e94a75e5a74085e4494a75e34b163000085655e2e94af00007d6400007c755e2a7c755e2478a75e1c74085e1878a75e0684745df698045de88c1f5ddc74085dce74085dc47c755db474085da274085d8684715d7094ad000041635d6c6c715d5e7c725d566d575d4e69565d4469565d3869565d227408
  | 10 => 0x7d7c0000a17b0000a17a00009d7900009d5d00009d786376cd74635cf5760000c9770000b1760000b87900009975000099746350b009633ec0106338a0076328b009631ea158630cc01000006973000069726306a06262fc9d5d62f09d5d62e29d5d62dea01e62d8a01e62d0a15e62c09d5d62ae9d5d629a9d5d6294a062627e9d5d62669d5c6234cd5b6203246e0000b97161faccac000099700000995b61e6c0100000956f0000956e61cec01061c6995b61bc995b61b0995b619cb80e618e995b6188996d0000356d6178995b6166995b6152995b613c995b611ea0076110b8796100a01e60d4c010232e846960b4a00760aaa062609aa01e6084a062
  | 11 => 0x671c90026710a00700007d800000847466eec41f66e4a01e66d0b17f66cc8c1f66c8847466be8c7e66b49481669a9002668ea157668494a7667a8c7e665e900266509d5d6648a15e662a9002662094a76618a15e00006c9b00006d7e65f8900265d6907a0000847165c89d5d65c4847165b8907c65b0847165a28c7a6596847165848c7a657c94ad657294ad65689051655884716546847200007c72653e887c652a84716514847164fc847164e2847164bc940864ae94a7649c94a7648694a764827c75647a740826f4780764688474645c7408644e740864447c7564347408642274086406847163f8844363ea7c7263aac55d63a0d57b638ef57c00009d7d
  | 12 => 0x6a26c8870000c1866a1ab0866a14a0076a04b08669faa15869f2940869d0c55d69c8d07f69beb10269acbd0a6992c41f695f04830000b1840000cd68695aa09b6950b18400000585694c94a76944a15e693a9d5d6936a082692ea15e6924b18400000584691c94a7691094086900987e68e6c58368e294a768daa15e0000898268d094a768c8a15e68b0cd6868a0947d68929d5d68829002687e94a768749d5d6862900268589d5c684e94a768448c7e683090026810c8870000c164680894a767f8b16367ee94a767b700bb0000bd8167a8b80e67a294af679694906786b163677e995b67749481676a8c7e676494af674e9002674494a7673e94af67348c7e
  | 13 => 0x6d368c136d1e94a76d1894af6d108c1f6d048c1f6cfe78a76ce09d8e00007192000071916cd28c1f00006d906cc8718f6cbe6d8c6cb280ab6ca480ab6c9c718e6c906d8c6c88718e6c7a6d8c6c72718e6c626d8c6c508c136c3c8c1f6c2a6d8c6c166d8c6bf8a06200006c1e6bf46c626bec718e6bd2718c6bbc94066bb694af6b9c94060000718e6b92718f6b886d8c6b7c6d8c6b6e6d8c6b5e6d8c6b4c8c136b44718e6b326d8c6b2a718e6b166d8c6afe995b6af478076aec718e6ad66d8c6ace718e0000398e6ab66d8c0000398d0000398c6a7ab008000090020000918b0000918a6a66b96a6a5ec41f00008989000089886a5a94086a3cc55d0000b187
  | 14 => 0x70fe718f70f6718e70ec6d8c70e080ab70d6780770ca6d8c1b88780770bc6d8c70b4718e709e718c70869d5c707e9d9400006d9500006994704ccd5b7048d069703ed4057036ccac701ec96e7002ccac6fe2d0693072cd6d6fda995b6fd0995b6fc4995b6fb6995b6fa6995b6f94995b6f80995b6f6a995b6f4ca0076f3eb8796f34a0626f24a01e6f0ea0626edcccac6ebe9d8e6eba78076eb0718f6e7ecd5a6e6e846800006c646e6280ac6e5a718e6e506d8c6e446d8c6e3c718e6e2e6d8c6e2478076e146d8c6dfc995b27bea88c6df0a88c6dea996d6dcca06600006d936daca88c6bf46c666da4718e6d926d8c6d7a718c6d6694a76d5094a76d429804
  | 15 => 0x749c9406748c9406747a94067470a19b00006d9a746a8c1f745e758f744c940600006d9900006d9800006d977438940674229406741c94af7404940673f8718c73e4940673ce940673b6940673a8718c7398718c738294067370718c73589d5c7326cd5b731cd4f07314995b730e996d730a8c1373048c1372fa905172f08c1372e48c1372d4902172c48c137294c41f00009196729094ad7284a066727c8c1f7270902172648c1f72568c1f724290217232a88c72149d8e72068c1f71fc718f71ea8c1371e06d8c71ca902171be6d8c71a89021719a6d8c7186718c717294a7715c94a7714e995b71428c13713e78a7712694a75e1878076cfe780771089d8e
  | _ => 0
private def nodeCodeL0G2 (j : Nat) : Nat :=
  match (j >>> 0) % 16 with
  | 0 => 0x7828ad92782299a0000075a1000071a00000718c0000719f780aa19e7800a59977fc94a700006d9d77d0c40777b6c41f77a8b879779e9d5c779a94af779294a7778694907778940677689406775694067724cc037704d01376f8e4200000ad9c76eed40576e0d0bd76becd5b76a8c4f576a094a7769694a7768a9490766ad0d27662995b76589880764e948176409406763094067628995b761694067602940675d2c40775b8c41f75b4a09b75b094a775a8a062759ca007759894af759094a7758494907576940675669406755ca0627550a062753e9406752a94067514940674eead8e74e8a00774e29d8e74da9d8e74d09d8e74c49d8e74b69d8e74aa9490
  | 1 => 0xe5bd0000e1bc79b0fdb80000e9bb0000c5ba0000b5b9000099b80000d41e0000cdb70000c4070000adb60000adb500009db4000075b3000071b20000a1b10000a1b0799ec4077986cc03797ed9af0000a9af0000c5ae0000b102795cdc947958d41e0000b1ad0000b88e0000bd0a794ed41e7946e1ac000075ac000091ab000095aa792ec4070000ad920000a1a90000a0077924b1027914b88e7906ada10000a5a878f6c41f0000a1a778e4c41f0000b9a678b6f8790000b8910000d0bd78aae48f0000b9a578a0d4057892d0bd788eb8797888b8797874d0bd786ab879785eb8797842d0130000a9a40000a9a30000a09b7834b89100008091000081a2
  | 2 => 0x7c2879cd7c2084747bf6c41f7bf2941b7be6a19b7be28c1f7bda8c1f7bca98047bbe8c1f7bb284747ba88c137b9e78237b9275cc7b8094a77b7c74087b6694a71b9278247b5e69cb7b5674087b4e80ab7b4678247b3c69cb7b3474087b2869cb7b20740856ec78247b1871cd7b0a69cb7b0078237af28c1f7aea78247ae271cd7ada7c727aca69cb7ab869cb7aae78237a96a0627a8e78247a8671cd7a6ca0627a5869cb7a5074083f1e78247a4871cd00003dcd00003dcc00003dcb79d91d8c0000a5ca0000a1c90000a1c80000c9c70000e5c60000cc030000adc50000a9c400009dc3000075c2000071c100009dc00000a5bf0000a1be0000cca779c0fdb7
  | 3 => 0x7f7ea01e00006c827f6aa0627f52a0077f42a01e7f2ca0627f227ca27f06b0987efe805b7ef671d57eec805a7ee67807000041d5000041d4000041d37eca79d27eb2a19e7ea8b1027e96bd0a7e8ca5997e5904830000c5d17e54a09b7e4094087e369d5c7e2894a77e1694a77de4cca77dd4cd5b7dc6c1d000008dd0000094757db8b4247da6b4247da2b1637d9e94a77d88b42400007dcf7d8094a77d7694a77d6a94757d5c94a77d5694af7d4898047d3894757d30995b7d268c137d1494a77cdd00bb0000b8197cd694af7cc2b8197cb6941b7ca6941b7c9294a77c7a9408000078237c6c94a7000075ce7c5a94a77c4e8c1f7c4a74087c3494a772907c75
  | 4 => 0x49e0000049df000045de000045dd82c479dc82aca19e829ac05b828ab88e8284a007827aa59982729d988248c05a00009ddb00009d5c0000805a000081da823a9d5c00007dd9822a9d5c82189d5c82049d5c81ee9d5c81e4805a81d880a081bcb4998192cd5b0000b0988186b0988178b0988168b0988156b098814e995b8144995b8138995b812a995b80fecd5b80f4d40580e2e0b0000099d880cec01180b6c01180ae995b80a4995b8098995b808a995b27bea88a807a995b8052c05b804accac0000b9d7803e995b8030995b802a996d8020805a8012995b80087ca27ff8995b7fe6995b7fde805b7fd4805a7fc87dd67fb4a0077facaca47f8eb009
  | 5 => 0x8620c583861694a78606947d85f89d5c85f0813485e4949085e0941b85d285e385b4bde70000b5e885a4cd5b00007de7857ad0220000b4998568b4990000b1638556d0d20000a9e68552b163854ab4ff8544ade585409475852ab499852294758508b49984fc949084ec987e84ccd13c84aacd5b849eb098848eb098848a94af848294a7847894a7846c9490845cb098844ea8bf84449880843a948184308c7e8420947d841c947583facd5b83e8e0b083d6bd2683c2bd2683acbd268394bd26838c94758366cd5b834ec4f2000091e4834294908332b16383288c7e832081348314949082f4d0d282ec995b82e6996d82de941b000049e300004de200004de1
  | 6 => 0xaca48886adfc000075fb000075fa000075f9000071f88868b0080000947d000095f7000091f6885ca9f588589408000071f4884891f3883ca598000089f28830a19e8820bdf18810b88e8808c4f5000081f0000085ef8802a00787f8a59987f09d98000081ee87e2a19e87d8b10287c8b88e87bea59987aea19e87a4a5998794bca38790a09b877ea19e8778a007876ea5998760b87987589d988750a8bf000079ed8740987e8736a5998726947d871e9d9887168134870491ec000089eb86ecb9ea000081e986e4940886becca70000bdd986b4b10286a2bdd9868cbdd9868894a7867e9d5c867694a7866c94a78660940886529d5c864a9d94863a987e
  | 7 => 0x89589a1a00007a1900007a188946b0080000a6170000940800008a160000861500008214000072130000461200004611000042100000760f00007e0e0000760d00007a0c88f51df800009a0b00009a0a00007609000076080000760788e6ea0588d6fdb80000d6060000b2050000b09d0000ae0400009e030000760200007201000076000000987e88c0c5ff0000adfc000095fe000091fd88b2b1fb88aaa1fa8890d13c
  | _ => 0
private def nodeCodeL1G0 (j : Nat) : Nat :=
  match (j >>> 4) % 16 with
  | 0 => nodeCodeL0G0 j
  | 1 => nodeCodeL0G1 j
  | 2 => nodeCodeL0G2 j
  | _ => 0
private def nodeCode (i : Nat) : Nat := ((nodeCodeL1G0 (i / 64)) >>> ((i % 64) * 32)) % (2^32)

private def node (i : Nat) : Nat × Nat × Nat :=
  let v := nodeCode i
  (v % 1024, (v >>> 10) % 128, v >>> 17)

private def slotL0G0 (j : Nat) : Nat :=
  match (j >>> 0) % 16 with
  | 0 => 0x1d01c01900601000500500500501b00500500501a00500500500401701301100201201601501401401401401401401401401401401401401200401000400300e00d00b00700000c00c00c00c00a0090080020040030060020010050040039e8
  | 1 => 0x2d00a03000a02d00a00a00a00a00a00a00a01201601501401401400a00902d02d02c00802b00402902801e01800702701d01d02401d01d02601d01d02501d01d01d01d02401d01d02302002202101f01f01f01f01f01f01f01f01f01f01f004
  | 2 => 0x3c03c03c03c03c03b03903803500d03a03a03a03a00c00c00c00c00c00c02d02d01d02d00c00c00c00c00c00c00c02d02d03702d00c00c00c00c00c00c00c00c01000503603403401d03400c00c00c00c00c00c00c00c00c03203102f02e00b
  | 3 => 0x1005001001001001004f01001001001001004e01001001001004c04b00404a04904704603f03302a00f04503204204000e00e00e00e00e00e00e00e00e04403403403404303403401d02601d04103e03e03e03e03e03d03c03c03c03c03c03c
  | 4 => 0x5c05c05c05c05c05c05c05c01201201201205001201201201201201205a05901201201201201205705304d01101005605505405405405405405405405405405405405405401001001005001001001001005205101001001001004e010010010
  | 5 => 0x1401401401401401401401401201601501401401401401401401401401401401201601501401401401401401401401401401401405f02404302404302402602402402402402402402402405d02405b01305e01201201205c05c05c05c05c05c
  | 6 => 0x5001001601201601501201601501401201601501401401201601501401401401401201601501401401401401405a016015014014014014014014059016015014014014014014014014012016015014014014014014014014014012016015014
  | 7 => 0x7905605507b07707707607407307307307307307307307307307307207106f06e06b06a06903006806706606506406306206101701001007507007007001201201201201601606d05001001001601601601601601601601601601601601606c
  | 8 => 0x1a01a01a01000500500500501b00500500501a00502701d01d04301d01d04301d01d02501d01d01d01d04301d01d07f01905000500500500501b00500500501a00500507d07806005801807102407c07a079079079079079079079079079079
  | 9 => 0x501b00504e00500500500501b00500501000500500500501b00500500501001a01a01a08601001a01a01a01001a01a01a01a01001a01a01a08508401a01a01a05101a01a01a01a08301a01a01a08201a01a01a01a01001a01a01a01a01001a
  | 10 => 0x8205108208208208204e08208208208201001001005001001001001005205101001001001004e01001001001005001001001001004f00501000500501000500500501000500500500501001b01b01b01b01001b01b01b01b01b010005005005
  | 11 => 0x2702702709709502702702709202702702702709008f08e08d08c08b08a08908808708101c01008508508508505105105105005105105105109805105109609609609604e09309309309304e093093093094093010082082082085091082082
  | 12 => 0x3a03a03a03a03a03a03a03a03a03a03a03a0a401a01a01a01a0a301a01a01a02701d01d02701d01d0a001d01d02501d01d01d01d09f01d01d01005605505405405405405405405405405405405405409d09c02702702709b09a027027027099
  | 13 => 0xaf0ae0a90a703d03c03c03c03c03c03c03c03c03c03c03c0a60a109e08001e0ad0ac0270270270ac09a0270270270ac0270270270ab0aa0270270270a40960960960960a40930930930940930a801d0a308208208202701d01d0a501d01d0a2
  | 14 => 0x1f02202101f01f02202101f01f01f01b02202101f01f01f01f02202101f01f01f01f01f02202101f01f01f01f01f01f02202101f01f01f01f01f01f01f01a02202101f01f01f01f01f01f01f01f02202101f01f01f01f01f01f01f01f01f0af
  | 15 => 0x5c05c05c05c05c05c05c05c02701d01d02401d01d02601d01d02501d01d01d01d02401d01d0270270770270270270bd0bd0270270270bd0270270270270bc0ba0b90b80b70b60b50b40b30b20b10230220220220bb050012022022021022021
  | _ => 0
private def slotL0G1 (j : Nat) : Nat :=
  match (j >>> 0) % 16 with
  | 0 => 0x1d01d02401d01d02601d01d02501d01d01d02701d01d02401d01d02601d01d02501d01d01d01d0270240430240430240260240240240240240240240240bd01d01d0c201d01d0c101d01d02501d01d01d01d0c001d05c05c05c05c05c05c05c
  | 1 => 0xcd0260cc02604302604302602602202202202202701d01d02401d01d02601d02701d01d02401d01d02601d01d02702502502402502502602502502502701d01d02401d01d02601d01d02501d0bd01d01d02401d01d02601d01d02501d01d027
  | 2 => 0xd60af0af0d40af0af0d50af0af0d40af0d40d40af0d40af0af0d30d20a70d10d00cf0ce0cb0ca0c90c80c70c60c50c40c30bf0be0280270270ac0270270270bd0bd0270270270bd01d02702404302402701d01d04301d02701d01d02401d01d
  | 3 => 0x1606d0500510510160160160160160e10e00e00e00930160e10e00e00e00e008206c0e10e00e00e00e00e00e00e00e007709a0270270270de0270270270de0de0270270270dd0270270270270db06e06b0d90bb0bb0bb0bb0270270270d90d8
  | 4 => 0xea0ea0ea0ea0ea0ea01d01d02401d07a0e80e70df0dc0da0290290290290290290290290290290270270770270270270c20c20270270270c202702709d0e60270270270e609a0270270270e50270270270e40e30270270270e2027027027016
  | 5 => 0x2d0fa02d02d02d0f902d02d05001001001001004f0100100f70f70f80f70f70f70f70f50340340340430340340340430340340340f40430340340340f302c05002b02b0f202b0f102b02b0f002b0ee0e90d70b007e02a0ed0ec0eb0ea0ea0ea
  | 6 => 0x3c03c03c03c03c03c03c03c03c03c03c1000fe0fc0f602e1041030f50f50f50ff0340340ff0340340a203a03a03a03a03a03a03a03a03a03a03a03a03402d02d0fd02d02d0fa02d02d02d03402d0560550540540540540540f502d02d0fb02d
  | 7 => 0x3210d02f0f503403403404303403404311302611311311010e10f10e10e10e10e10e0f500a10c00a10800a00a00a00a00a00a00a05010b01201201201201210a10901201201201201201205001201201201201202b02b10610510210210103d
  | 8 => 0x2d00a11d00a02d00a00a10901601501401401402d00a03000a02d00a00a00a02d00a03000a02d00a00a00a00a11900a03000a11800a00a00a00a00a01401401402d00a03000a02d00a00a00a00a00a00a115032114032112032032032032111
  | 9 => 0xa12712707607407307307307307307307307307307307212612412306b06a06903005012507007007007007007007007007007007007001201205001001602d00a03000a0f502d02d03002d02d0fa00a11f00a0fa00a05a016015014014014
  | 10 => 0x13511912c0a213713303213203211203203203203211103207a07907c07a07907907913012b10212b12b12b12b12e12b10212b12a12912812212112011e11c11b11a11703107612f12f07312f12f12f07712c12c12d12c12c12c12c0f502d02d
  | 11 => 0x13413111610703314d14c10214c14c10214914914714714a14914714714714914814714714614414310114512c12c12d12c0ac0ff0ff0ff12c0ff0ff03410210214003d13d12d12c12c13f13e101139138136135135135135135135135135135
  | 12 => 0x3403404303400c00c00c00c00c03403401d03400c00c00c00c00c00c03403401d03400c00c00c00c00c00c00c0440f515215100c00c00c00c00c00c00c00c05000503603615014214e14214b14214113c13b13b13b13b13b13b13b13b13b13a
  | 13 => 0x15c15b15a1591581571561551541530350f503403403401d03403403402701d01d04301d01d04301d01d0f503403403402503403403402503403403401d03400c03403401d03400c00c0f40f401d0f400c00c00c04301d01d02500c00c00c00c
  | 14 => 0x503602d02d03702d00c00c00c00c00c04411916416100c00c00c00c00c00c01a16303603603603603603603603603603616201001a03602d02d03702d00c00c00c00c00c00c00c1471471470d50af03e03e03e03e03e03e03e03e15e04515d
  | 15 => 0x2702702717012702702702712702702702702716f08f0370961630360360500100100100100f502d02d03702d02d02d03702d00c0fa0fa16b0fa00c00c03603603616201001b03602d02d03702d00c00c00c02d02d16802d00c00c00c00c167
  | _ => 0
private def slotL0G2 (j : Nat) : Nat :=
  match (j >>> 0) % 16 with
  | 0 => 0x2d01d02d00c00c00c00c02d02d17a02d00c00c00c00c00c05405405417817603e03e03e03e03e03e03e03e15e17517417316e16d16c16a16916616516003817712f12f17112f12f12f04402d0f502d02d172027027027127127027027027171
  | 1 => 0x3e03e15e18418318218017f17e17d17c17b15503917712f12f18512f12f12f03402d03402d02d02701d01d02701d01d18101d01d05605505405405403402d02d02502d02d02d01d02d00c0fa0fa01d0fa00c00c02d02d01d02d00c00c00c02d
  | 2 => 0x3a03a03a01a1630360360360360360360ff0340340a203a03a03a03a03a03a03a03a03a03a00c03a03a03a03a00c00c03a03a03a03a00c00c00c03a03a03a03a00c00c00c00c03a03a03a03a00c00c00c00c00c18617603e03e03e03e03e03e
  | 3 => 0x3c03c03e03e03e03e03e03d03c03c03c03c03c03c03c03c03c03c03c1471471471920af03e03e03e03e03e03e03e03e15e19119018f18d18c18b18a18918803b0440340340a203a03a03a0ff0340340a203a03a03a03a18e01d01d0a203a03a
  | 4 => 0x3c03c03c1770250f502502503e03e03e03e03e03d03c03c03c03c03c03c03c03e03e03e03e03e03d03c03c03c03c03c03c03c03c03e03e03e03e03e03d03c03c03c03c03c03c03c03c03c03e03e03e03e03e03d03c03c03c03c03c03c03c03c
  | 5 => 0x10219f03d03c03c03c1041030440440440440340341060af10210210103d03c03c03c03c0af0af19c19b0a703d03c03c03c03c03c0ac02702702712712702702702717102702702717012702702702712701d10619910210210103d03c03c03c
  | 6 => 0x12f1ab0af1aa1a90af03e03e03e17717702710402702717717817603e03e03e03e1a617603e03e03e03e03e1471471471490af03e03e03e03e03e03e03e03e03e03e03e03d03e03e03e03e03e03d03c15e15e15e15e15e03d03c03c1061a0102
  | 7 => 0x220220220220220220220220220220bb0500120221b51b41b31b31b31b31b31b31b31b31b21b11af1ac1a81a71a51a41a31a21a119e19d19a19819719619519419318717915f03f1b017603e1471061061ae0af03e03e17712f12f1ad12f12f
  | 8 => 0x4000e00e00e00e00e00e1100c11100411bd03204204000e00e00e00e00e00e00e04403403403404403403415e1bb1ba1b904000e00e00e00e00e00e00e00e0771030440440440440440440440440440440f500a0271b80ba04105010b1b7022
  | 9 => 0x2504111204511204204000e04503204204000e00e1c503204204000e00e00e0f40260440f40f40f40430f40f41c303204204000e00e00e00e0440260440260430260430260260450321c104000e00e00e00e00e1130261130411391bd1391bf
  | 10 => 0x1d51d41d30451d91030440260ac10304404404404404403404403403403404404404404413f0430430430440340340340430341150321d01d01d01d01d01cf1ce1cc0ce1cb0421cd01d01d04301d01d01d01d01d02601d1150321c9040025026
  | 11 => 0xde0270270270dd0270270270271e512306b0d90bb0bb1e11421e11421e11421e01421dd1d21d11ca1c81c71c61c41c21c01be1bc0460d50d51df1de1de1de1de1de1de1de1de1db0d514714714a1dc1471471471db1da1471471d81d71d619f
  | 12 => 0x1f21021021f01ef1f112c0440440440440440440de1030440440440440440440440440440440d912b10212b1ed1ec0f50d90d90d81ea1e81e60da1e40271710271e91cd1cd1cd1cd1cd1cd1cd1cd1cd1cd1e709a0270270270de0270270270de
  | 13 => 0x1fa1f91e21b614f0ef0481f81f61f41ee1eb1e30470470470470470470470471f71df1de1de1de1de1de1de1de1de17112f12f12f1ab12b1f512b15e15e15e15e15e15e15e15e15e07709a0270270270de0270270271f31f31021f31f3102102
  | 14 => 0x1d1fc1fc1fc1fc01d1fc2061fc1fc01d1fc2051fc1fe02101f01f01f01f01f01f01f01f01f01f1fc2031fc1fc1fe1fe1fe2020052011fe1fe1fe1fe1fe1fe1ff1fc1fc0021fe1fe0150140140140140140140140140140140140141fc002001
  | 15 => 0x140140140140140140140140140140140241fc1fc1fc1fc0241fc2061fc1fc20c1fc20b1fc1fe1fe1fe1fe1fe1fe2020122011fe1fe1fe1fe1fe1fe1fc2091fc1fc1fe1fe1fe1fe1fe1fe2020102011fe1fe1fe1fe1fe1fe0292072042001fd
  | _ => 0
private def slotL0G3 (j : Nat) : Nat :=
  match (j >>> 0) % 16 with
  | 0 => 0x2020150140140140142012010150140140140140140141fe1fe0150140140140140140140141fe1fe0150140140140140140140140141fe1fe0150140140140140140140140140141fe1fe0150140140140140140140140140140141fe1fe015
  | 1 => 0x1fc0791fc2061fc1fc0791fc21b21b21b07407307307307307307307307307307307221b21a21921821721621521406721321221121020f20e1ff1fe1fe1fe1fe1fe1fe1fe1fe0151fe1fe0150141fe1fe0150140141fe1fe015014014014202
  | 2 => 0x2011fe1fe1fe1fe1fe2020052011fe1fe1fe01a2211fe1fe1fe1fe1fe1fe1fe1fe1fe20201a2011fe1fe1fe1fe1fe1fe1fe2020052011fe1fe1fe1fe1fe01d1fc1fc1fc1fc01d1fc2061fc1fc01d1fc2031fc21d21c20d20a20007a1fc1fc1fc
  | 3 => 0x1d1fc02702702721b21b02702702721b02702702722c21b02702702721b02702702702722b22a22922808c2272252242232222202031fe1fe1fe20220220220220120120120120120122601b2011fe1fe1fe2020052011fe1fe1fe1fe202005
  | 4 => 0x2101f01f01f01f01f01f01f01f01f0af23123323123103d03c03c03c03c03c03c03c03c03c03c03c23022e22d21f20402723223222f01d01d0a203a03a03a03a03a03a03a03a03a03a03a03a01a2211fe01d1fc1fc1fc1fc01d1fc2061fc1fc
  | 5 => 0x22b23d23c23b0b723a2392382372362352051fe0211fe02101f20202101f01f20120102101f01f01f01f1fe02101f01f01f01f01f1fe02101f01f01f01f01f01f1fe02101f01f01f01f01f01f01f1fe1fe02101f01f01f01f01f01f01f01f1fe
  | 6 => 0x1fc01d1fc02420601d20620620620601d20620601d1fc1fc1fc1fc01d1fc2061fc0241fc1fc1fc1fc0241fc2061fc1fc0bd01d01d0c201d01d20c01d01d02501d01d01d01d20c01d02702721b0270270270bd0bd0270270270bd027027027027
  | 7 => 0x2702724a24a0270270270de0270270270de0de0270270270dd02702702702721a2192180d90af2312332312310d12310cf2472462452440c824324224124023f22e23e2070261fc01d1fc1fc01d1fc1fc1fc0251fc1fc1fc1fc01d1fc1fc1fc
  | 8 => 0x431fc2061fc1fc20c1fc24f1fc1fe1fe1fe1fe1fe1fe2020502011fe1fe1fe1fe1fe1fe0ee24d24823421e2080e824c24b2490da02902902902902902902902902902902702702721b21b02702702721b02702702722c21b02702702721b027
  | 9 => 0x2020102011fe1fe1fe1fe1fe1fe1fe20204e2011fe1fe1fe1fe1fe1fe1fe1fe2020102011fe1fe1fe0102211fe1fe1fe1fe1fe1fe1fe1fe1fe2020102011fe1fe1fe1fe1fe1fe1fe1fe1fe1fe2020102011fe1fe1fe1fe1fe0431fc1fc1fc1fc
  | 10 => 0x1fe1fe1fe1fe1fe1fe1fe1fe1fe1fe1fe1fe1fe1fe20220220220220220220201001001005001001001001005205101001001001004e01001001001005001001001001004f0100100102012012012012012012260102011fe1fe1fe1fe1fe1fe
  | 11 => 0x5405426421b26321b21b21b21b22c21b25f21b21b22c21b25e21b21b21b21b25c21925b22b25a25925825725625525425325225120926126226126005005005005005001001001025d01001001001005205101001001001004e0100102211fe
  | 12 => 0x1ad1ad26d2322320a401001026c26b0a40a40a40a40a40a40a40a40a40a40a420c26920c20c0a203a03a03a03a03a03a03a03a03a03a03a03a0a42211fe2671fc1fc1fc1fc2661fc2061fc1fc20c1fc055054054010056055054054054054054
  | 13 => 0x1fe1fe1fe1fe1fe1fe1fe2020122011fe1fe1fe1fe1fe1fe1fe1fe1fe1fe2020122011fe1fe1fe1fe1fe27323126e23123103d03c03c03c03c03c03c03c03c03c03c03c26a26826525020a27227127127026f1ad1ad1ad1ad1ad1ad1ad1ad1ad
  | 14 => 0x27a27927827727627520b01201201201205001201201201201201220120120120120120122605a2011fe1fe1fe1fe1fe1fe2020592011fe1fe1fe1fe1fe1fe1fe2020122011fe1fe1fe1fe1fe1fe1fe1fe2020122011fe1fe1fe0122211fe1fe
  | 15 => 0x20c0122211fe05c05c05c05c05c05c05c05c05c05c05c05c05c05c05c05c05c05c05c05c05c0241fc1fc1fc1fc0241fc2061fc1fc20c1fc07721b07721b21b21b21b07721b25f21b21b22c21b07721b21b21b21b21a21925b22b25a25925827b
  | _ => 0
private def slotL0G4 (j : Nat) : Nat :=
  match (j >>> 0) % 16 with
  | 0 => 0x1fc0241fc1fc1fc0241fc1fc1fc1fc05f0240430240430240260240240240240241fc1fc1fc1fc0241fc0242060242062062062060242062060241fc1fc1fc1fc0241fc2061fc28320c28220c20c28120c28020c20c20c20c27f20c27e20c20c
  | 1 => 0x28c24728b28a28928828728628524028427d27c20d27128307728328328328329028307728327128307728327128307728328328328328328328328e23223226c10b01201201201201210a05e01228202404302424a0240430240430240241fc
  | 2 => 0x21621521406721321221121020f0702211fe1fe1fe0122211fe1fe1fe1fe0162211fe1fe1fe1fe1fe21b21b21b07407307307307307307307307307307307221b21a21921821721621521406721321221121020f20e29123128f23123128d231
  | 3 => 0x7307307307221b21a21921821721621521406721321221121b21b21b07407307307307307307307307307307307221b21a21921821721621521406721321221121029829722c074073073073073073073073073073073072296295294218217
  | 4 => 0x1501401401405a22601501401401401405a01601501401401401401421b21b21b07407307307307307307307307307307307221b21a21921821721621521429c21321205901601501401401401401421b21b21b074073073073073073073073
  | 5 => 0x7307307307307307307307307307207106f06e06b06a06903006806721b21b21b07407307307307307307307307307307307221b2a52a42a32a22a12a029f29e213201201201201201201201201015201201015014201201015014014201201
  | 6 => 0x7307307307307307307307307221b29521921821721621521b21b21b07407307307307307307307307307307307221b2ad2ac2ab2aa2a92a8214202202202202015202202015014202202015014014202202015014014014077077076074073
  | 7 => 0x24a0740de0de0de0de0de0de0de0de0de0de0dd24a21a2b221821b21b21b07407307307307307307307307307307307221b21a21921821721b21b21b07407307307307307307307307307307307221b21a21921821721621b21b21b074073073
  | 8 => 0x7707722c07707707729807707707722c07707707722c07707722c0770770772822b72b621a26421b26321b21b21b21b22c21b25f21b21b22c21b2b421b21b21b21b25c21901601606d25d01001001601601601601601601601601601624a24a
  | 9 => 0x21b07407307307307307307307307307321b21b21b07407307307307307307307307307307321b21b21b2bb07207207207207207207207207207207207721b07721b21b21b21b07721b25f21b21b22c21b07721b21b21b21b2b807707722c22c
  | 10 => 0x21b21b07407307325f25f25f07407307307321b21b21b07407307307307321b21b21b0740730730730730732c129722c07407307307307307307321b21b21b07407307307307307307307307707707607407307307307307307307307321b21b
  | 11 => 0x2d52d52d52d52d72d62d62b82d62d52980770770772d00770772982980770772cf07707707729807707721b07721b07721b07721b21b26421b2cb21b21b21b2ca2ca2ca2600500500500500500742c807721b21b21b07407707722c07407321b
  | 12 => 0x28120c07a0790790790790790790790790790792d42d92d42d82d42d32d32d32d32d32d32d32d32d32d22d12ce2cd2cc2c92c72c62c52c42c32c22c02bf2be2bd2bc2ba2b92b52b32b12b02af2ae2a72a629d29b29a29929321c2d52d52d52d5
  | 13 => 0x2e507a05507b07a1fc07a1fc1fc07a1fc1fc1fc07a1fc1fc1fc1fc07102407c07a07907907907907907a1fc1fc1fc1fc0791fc02420607a20620620620607920620607a1fc1fc1fc1fc0791fc2061fc07a1fc1fc1fc1fc0791fc2061fc1fc20c
  | 14 => 0x23214d2ee2ed2eb2ea13613513513513513513513513513513507220c07220c27120c2ec20c20c0702211fe2812822812810a220c20c0a21372e823114d2312312e72312e62e42e32e22e12e02df2de2dd2dc2db21d28202428102402424a024
  | 15 => 0x28328328328328322c22c22c22c22c22c2640ac0ac0ac29722c22c22c22c22c22c22c22c2fa2f82f62822f92f92f92f92f92f710b01201201201201210a05e0122212212212212f501222128202407728128213f13e2f123123103d13d2f0232
  | _ => 0
private def slotL0G5 (j : Nat) : Nat :=
  match (j >>> 0) % 16 with
  | 0 => 0x2310770770772710770772712980770773030770770772710770770772710770770773020770772710770773011250700700702ff23223226c1250700700700700700700700702fd0d42fb2f42f303d07728327128326f2832fc2832fc283283
  | 1 => 0x13b13b13b13b13b13b13b13b2ef2e92da29227421e30d23130930b30930a30930914d14d14d14d14d14d14d14d14d14d2982982982cf0ad0ac0ac0ac0ac3072313062310772832712bb072072072072072072072072072232232304231300231
  | 2 => 0x1fc22f01d01d28101d01d20c01d01d02501d01d01d01d20c01d02702702721b21b02702702721b02702702722c21b02702702721b02702702702722b22a22922831022722522422322222020305000500500500530e30c3083052fe2f213c13b
  | 3 => 0x23323123131823131731624624524431524331424131331222e31121f28102702702713f04304302701d01d04301d01d0431fc02701d01d04301d01d04301d01d02501d04320601d20620620620601d2062060431fc1fc1fc1fc0431fc2061fc
  | 4 => 0x1fe1fe1fe1fe1fe1fe1fe20201a2011fe1fe01a2211fe1fe1fe1fe1fe1fe1fe1fe1fe20201a2011fe1fe1fe02702702721b21b02702702721b02702702722c21b02702702721b02702702702722b22a22922808c2272252242232222200af231
  | 5 => 0x5101a01a01a01a08301a01a01a08201a01a01a01a01001a01a01a01a08331f20120120120120120120120120131e01022120120120120120120120120120101001020101a2211fe1fe1fe1fe1fe1fe1fe1fe1fe20201a2011fe01a2211fe1fe
  | 6 => 0x1fe1fe1fe1fe1fe1fe01a2211fe1fe1fe1fe1fe1fe1fe1fe1fe01a0853222022022022022022022022022f901a01a20220220220220220220220220220201001a01a01a08601001a01a01a01001a01a01a01a01001a01a01a08508401a01a01a
  | 7 => 0x22122122122122132c01a01a31f22122122122122122122122122131e01a2210822211fe1fe01a2211fe1fe1fe01a2211fe1fe1fe1fe01a2211fe1fe1fe1fe1fe01a2211fe1fe1fe1fe1fe1fe0102211fe1fe1fe1fe1fe1fe1fe01a2211fe1fe
  | 8 => 0x1a01a01a01032d31f31f31f31f31f31f31f31f33208508531f08331e3302f92f92f92f92f92f92f92f92f901001a01a01a08601001a01a01a01001a01a01a01a01001a01a01a08508401a01a01a05101a01a01a01a08301a01032d221221221
  | 9 => 0x22c22c22c22c22c22c22c33132f32e22f32b32a32932832732632532432332132031d31c31b22233b01001001001008301001001001033932d01a01a33633633633633633633633633608301a01a01a08608301a01a01a33401a01a01a01a083
  | 10 => 0x2702702702722b22a22922833f22722522404e00500500500502702702721b21b02702702721b02702702722c21b02702702721b02702702702722b22a22922808c22722522422333c33a33822c22c22c22c22c22c22c26433733533329722c
  | 11 => 0x1b22634322622622622601001b01b01b01b01001b01b01b01b02702702721b21b02702702721b02702702722c21b02702702721b02702702702722b22a22922808c22722502702702721b21b02702702721b02702702722c21b02702702721b
  | 12 => 0x2702702709902702702709709502702702709202702702702709008f08e08d08c34a21b34a21b21b21b21b34a21b25f21b21b2c121b34a21b21b21b21b3492a4348347346345344342227201201201201201201201201201201201201201201
  | 13 => 0x2722b22a02702702721b21b02702702721b02702702722c21b02702702721b02702702702722b22a22902702702721b21b02702702721b0270270272c121b02702702721b02702702702734f34e34d22820220220209d09c02702702709b09a
  | 14 => 0x2724a24a02702702724a02702702722c24a02702702724a02702702702726421b26321b21b21b21b22c21b25f21b21b22c21b25e21b21b21b21b25c21925b22b02702702721b21b02702702721b02702702722c21b02702702721b027027027
  | 15 => 0x8204e08202702702721b21b02702702721b02702702722c21b02702702721b02722c22c02702702735609a02702702722c02702702722c35502702702732b02702731f33208508531f04e3302f92f92f92f92f92f92f92f92f924a24a027027
  | _ => 0
private def slotL0G6 (j : Nat) : Nat :=
  match (j >>> 0) % 16 with
  | 0 => 0x270270272c121b02702702702702721b21b02702702721b02702702722c21b02702702726421b35a21b21b21b21b22c21b25f21b21b22c21b35921b21b21b261082082082082050082082082010082082082085091082082082051082082082
  | 1 => 0x29722c22c22c22c22c22c22c22c36121b36121b21b21b21b36021b25f21b21b2c121b04e3302f92f92f909d09c02702702709b09a02702702735e02702702709709502705105105125d05105105105109805102702702721b21b02702702721b
  | 2 => 0x21b21b21b21b22c21b26136926126005005005005005025f25f02702702725f25f02702702725f02702702702721b21b02702702721b02702702702702721b21b02702702721b0270270273642c12c122c22c22c22c22c22c22c2642c13632c1
  | 3 => 0x34134033e33d31a22d37837737722c26426402702702709d09c02702702737121b37021b26108508508508505008508508509a21b09a21b21b02702702721b21b02702702702721b21b02702722c22c02702702735609a02702702726421b36a
  | 4 => 0x20601d2062060271fc1fc1fc1fc37d1fc2061fc1fc0540540540540543762d437b2d42d43762d437a2d42d43792d43762d43762d42d437537437337236f36e36d36c36b36836736636536235f35d35c35b35835724c35435335235135034c34b
  | 5 => 0x3a03a03a03a03a03a03a03a03a0af23123323123138323138238124624524438024337f24137e31222e02702702728128102702702728102702702701d01d02701d01d2671fc02701d01d02701d01d0a001d01d02501d02720601d206206206
  | 6 => 0x1d01d0a203a03a03a03a03a03a03a38901d01d0a203a03a03a03a03a03a03a03a2012012012013880a322120122f01d01d0a203a03a03a03a03a03a03a03a03a22f01d01d0a203a03a03a03a03a03a03a03a03a03a20c22f20c20c0a203a03a
  | 7 => 0x22f01d01d28122f2812810a222f01d01d0a203a22f01d01d0a203a03a20c26920c20c0a203a03a03a22f01d01d0a203a03a03a03a22f01d01d0a203a03a03a03a03a02538c0250250a203a03a03a03a03a03a2022022022022f901a3882020a5
  | 8 => 0x3a03a039f3a13a20830830833a139d39a39d22c22c22c22c22c22c22c26439a39c39a29722c22c22c22c22c22c22c22c39939839722f39b01a01a01a01a39b01a01a01a0a401a01a01a01a0a301a22122122122138801a22139501d0822211fe
  | 9 => 0x23103d03c03c03c03c03c03c03c03c03c03c03c0273a83a80270270271ad0270270273a83a70273a50af0af3a40af0af1920af0af1920af1921920af1b00af0af39e39639439339239139038f38e38d38b38a38738638523022c22c22c3a03a3
  | 10 => 0xaf0ae0a90a703d03c03c03c03c03c03c03c0af2313ae23123103d03c03c03c03c03c03c03c03c34a2322320af3ac2333ac3ac03d03c03c03c03c03c03c03c03c03c0af23123323123103d03c03c03c03c03c03c03c03c03c03c3a9231233231
  | 11 => 0x24a02702702722c24a02702702724a01d27323126e23123103d03c03c03c0af23123323123103d03c03c03c03c0af23123323123103d03c03c03c03c03c3b223123323123103d03c03c03c03c03c03c0270250251ad0250270270253b10250af
  | 12 => 0x2fc2fc02702702702728128102702722c22c0270270270ac09a02702702722c02702702722c2fa02702702728127128139513f02702702713f13e0af23123323123103d03c0af0af3b83b70a703d03c03c24a24a02702702724a24a027027027
  | 13 => 0x2702739d09a0270270273c60270270270ab0aa0270a405105126c26b0a40a40a40a40a40272320af2313c32313c22322320510820820820820a30820af2312332312313bf3be3bd3bc3bb03d09c02702702726f09a0270270272fc027027027
  | 14 => 0x272703a73a71ad3a73a71ad3a73a73ce3a73a70af2313763093093753093cb30930a3093093ca3093683093093c93093c73c52330ad0ac02702702722c22c0270270270ac09a0270270273633c82973c83c822c3c822c3c83c83c809d39d027
  | 15 => 0x3a638437c3192343d80af0af3d60af0af3d50af0af3d40af3d23d00af3cf0af09c3d73d709c3d73d72723d73d709c3d73d727109c02702702709c02702702726f1ad0272723d33d327026f1ad1ad1ad1ad1ad1ad3d13d10270270271ad027027
  | _ => 0
private def slotL0G7 (j : Nat) : Nat :=
  match (j >>> 0) % 16 with
  | 0 => 0x1f01f01f01f01f01f02702721b0270270270bd0bd0270270270bd02702702702722b23d23c23b0b723a2392382372362353db3da1b51b41b31b31b31b31b31b31b31b31b23da3d93cd3cc3c43c13c03ba3b93b63b53b43b33b03af3ad3ab3aa
  | 1 => 0x3e43e33e23e123a3e03df3de2360e02211fe1fe1fe1fe1fe0222211fe1fe1fe1fe1fe1fe1fe1fe1fe0211fe1fe02101f20220202101f01f01a02202101f01f01f1fe1fe02101f01f01f01f01f1fe1fe02101f01f01f01f01f01f1fe1fe02101f
  | 2 => 0x21b0270270270bd0bd0270270270bd02702702702722b23d23c23b0b723a23923802702721b0270270270bd0bd0270270270bd02702702702722b23d23c23b0b723a23923823722c22c22c3e70bd0bd0bd0bd0bd0bd0bd0bd0bd0c23e63273e5
  | 3 => 0x34a21b3e70bd0bd0bd0bd0bd0bd0bd0bd0bd0c22a43483473ef3ee3ed3ec23a20120102120120102101f34322602101f01f01b02202101f01f01f02702721b0270270270bd0bd0270270270bd02702702702722b23d23c23b0b723a239027027
  | 4 => 0x21b0270270270bd0bd0270270270bd02702702702722b23d23c02702721b0270270270bd0bd0270270270bd02702702702734f3f33f223b20202120202101f0270270770270270270bd0bd0270270270bd0270270270270bc0ba0b90b80b721b
  | 5 => 0xbd0bd0bd0bd0bd0bd0bd0bd02702721b0270270270bd0bd0270270270bd02707721b07721b21b21b21b07721b25f21b21b22c21b07721b21b21b21b21a21925b22b02702721b0270270273f63f60270270273f602702702702722b23d027027
  | 6 => 0x2702725f02702702721b02702702702721b02702702722c22c22c3e70bd0bd0bd21b07721b3e70bd0bd0bd0bd0270270770270270270bd0bd02702702721b0270270270bd0bd02702702702721b0270270270bd0bd02702702721b07721b3e7
  | 7 => 0x242d42d43792d44060d60d60d60d60d60d60d60d640536e36d4044034024014003ff3fe3fd3fc3fb3fa3f90e824c3543f83f73f53f43f13f03eb3ea3e93e83dd23e07707702702702707709a02702702707721b07721b21b21b21b07721b027
  | 8 => 0x5c05c0bd01d01d0c201d01d20c01d01d02501d01d01d01d0bd20c0bd20c20c0c220c40c20c20c20c20c40b20c40a20c20c05c05c05c05c05c05c05c05c05c0af2312332312314082310cf2472462452440c824324224124023f22e027024027
  | 9 => 0x1d01d41501d01d20c01d0bd01d01d0c201d01d20c01d01d0250250bd0250250c202502520c0250250250bd01d01d0c201d01d0c101d01d02501d0bd01d01d0c201d01d20c01d01d02501d01d0bd01d01d0c201d01d40f01d01d02501d01d01d
  | 10 => 0x41241141040e40d23f4234244233e70bd0bd22c22c22c3e70bd0bd0bd0bd0bd0bd0bd0bd01d01d41e0c20c20c20c20c20c20c20c20c20c241c01d01d28101d0e02211fe22f01d01d41a01d01d0cd20c41820c20c28120c41720c0222211fe3f6
  | 11 => 0x23142824728b28a2894272872862852400270272830270270270bd0bd0270270240430240430240270240430240430240260240240240240d60af0af0d60af0af4220af0af4220af4224250af4220af0af4210d242041f41d41b419416414413
  | 12 => 0x4310cf43042f42e42d0c842c24204320602620602620602420601d20620602420601d20620620602420602520620620620602420601d20620620620601d2060af2312332312310d12310cf2472462452440c82432422414292312332312310d1
  | 13 => 0xaf0af0d30d20a70d10d00cf0ce0cb0ca0c90c80af2314372312314362314352472462452444342430bd2322320c202404302424a01d01d02401d01d0bd01d01d02401d01d02601d01d02501d0af3ac0af3ac4320af3ac0af3ac2333ac3ac0d1
  | 14 => 0x2310cf2472460af2312332312310d12310cf24724624543d2312332312310d123143c24743b43a2440250252830250270270250bd0250270250250240250250251fc1fc0251fc1fc1fc0d60af0af0d40af0af0d50af0af0d40af0d40d40af0d4
  | 15 => 0xcd0770cd2710cd0770cd0cd0cd0cd4470cd0770cd2710cd0770cd2710cd0770cd0cd0cd0cd0cd0cd0cd44523223244410b1b70220220220220220220220cd0264420260430260bb2211fe0cd02624a0260430260430260af2312332312310d1
  | _ => 0
private def slotL0G8 (j : Nat) : Nat :=
  match (j >>> 0) % 16 with
  | 0 => 0x2702702722c0270270270c20c20270270270c20240c202702702713f0430af23123323123131823144b0af0af0d40af0af0d50af0af0d40af0d40d40af0d40af0af3b83b70a70d10d00cf07724a44a24a24a448231446231231443231441247
  | 1 => 0x40230930945a3094593c52333c822c3c83e73c83c83c80270274580270270270bd0bd02710b1b74570af2314372314540d40d50d40d50d40d50d41dc0d40d40d40d44530d44510d445044f44e0d14524524524520270272830270270270c20c2
  | 2 => 0xaf45f0af45e45d0af45c0af27146002702702727109a0273d32830772832832832832902830772833d32830772832712830772832833d13d10270272830270270273a73a72833e70bd0bd0bd0bd0d63093090d63090d630930a3093093ca309
  | 3 => 0x43342b42a4264094072480d60d40d50d430a0af0af0d40af0af4690af0af1dc0af0af0d50af0af07707722c0770774670af0af0d40af0af0d50af0af0d40af1dc4320d44324320af4634630af4630af4634644630d60af0af0d60af0af4610af
  | 4 => 0x4722942180d90bb2211fe1fe1fe1fe4154702180d90d846f2211fe1fe1fe1fe1fe0e824c24b2490da0290290290290290290290290293db3da46c3da46b3da3da46a3da4683da4664653da4623cd45b4563c145544d44c44944043f43e439438
  | 5 => 0x47841c4774764753e62f92f92f92f92f92f92f901a0160e10e00e00e00e00e02212212212212212210e00e02210e02211fe1fe0e02211fe1fe1fe0e02211fe1fe1fe1fe29829722c0740de0de0de0de0de0de0de0de0de0de0dd32a329328218
  | 6 => 0xe824c24b2490da02902902902902902902947d47c47447347102902902902902902902902922c22c22c41e0c20c20c20c20c20c20c20c20c20c20e647b33822c22c22c22c22c22c22c2640e60e60e629722c22c22c22c22c22c22c22c47a479
  | 7 => 0x21b34a21b25f21b21b2c121b34a21b21b21b21b3492a424a24a24a0740de0de0de0de0de0de0de0de0de0de0dd24a3494842a32a52a42a30d94152a42a30d90d80e824c24b2490da0290290290290290e824c24b2490da029029029029029029
  | 8 => 0x2902902702702721b21b02702702721b0270270272c121b02702702721b0270270272ad2ac2ab0d90e80e70df0dc0da02902902948748648548348202902902902934a34a07741e0c20c20c20c20c20c20c20c20c20c234a21b34a21b21b21b
  | 9 => 0x7722c07707707722c07707722c0770770774422b72b621a49024c24b2490da02702707702702702741541502702702741502702748e24c24b48d0da02902702722c0270270270c20c20270270270c20270274722192180d90e848b24b48a0da
  | 10 => 0x1f31f31f31f31f31f31f31f31f34944934922b52b324926421b49721b21b21b44444444426005005005005005007707722c07449521b21b21b0771f11f11f11f11f11f11f11f11f11f11f12b807707722c22c07707722c077077077298077077
  | 11 => 0x2702702724a02702702722c24a02702702724a02707707702702702707709a02702702707702702702722c0770270270272b702702724a24a02702702724a24a02702702724a02702702722c24a02702702724a0270270272ce2cd4982c9496
  | 12 => 0xde0270270270de0de02724a24a0270270270de0270270270de0de02702724a24a0270270270de0270270270de0de0270270270dd0dd0dd0dd0dd0dd49d07724a24a24a2bb0dd0dd0dd0dd0dd0dd0dd0dd0dd0dd0dd24a24a02702702724a24a
  | 13 => 0x2707709a02702702724a24a24a0740de0de25f25f0270270270de02724a24a0270270270de02702724a24a0270270270de0270270274a329722c0740de0de0de0de0de0de08531f24a24a24a0740de0de0de0de0de0de0de07709a027027027
  | 14 => 0x4b04b04af4ae4ad4ac4ab4aa4a94a84a74a64a54a44a24a14a049f49e49c49b49a24b49d49d02702707707702702702707724a44a24a24a07724a07724a24a24a09a24a09a24a24a24a24a02702702724a24a02707407402702702724a24a027
  | 15 => 0x21b21b21b22c21b25f21b21b22c21b4b421b21b21b08206c0e10e00e00e00e00e022c22c0270270270e609a02702702722c02702702722c47a0270270274770270274b04b04b04b04b04b037b3763763764b137a3764b04b04b04b04b04b04b0
  | _ => 0
private def slotL0G9 (j : Nat) : Nat :=
  match (j >>> 0) % 16 with
  | 0 => 0x22c22c22c22c22c22c2642c13632c129722c22c22c22c22c22c22c22c0e621b0e621b21b21b21b36021b25f21b21b2c121b09d0e60270270270e609a0270270274b70270270270e40e302701601606d4b605105101601601601626421b0e621b
  | 1 => 0x3762d437a2d42d43792d43762d43762d42d43753744be4bd36f36e36d36c4bc3683673664ba4b94b835d35c4b53584b324c09d0e60270270270e621b0e621b26421b4bb21b21b21b21b22c21b4b64b64b62600500500500500500e62c12c122c
  | 2 => 0x22c22c22c41e0c20c20c207707707741e0c20c20c20c20270270770270270270c20c20270270270770270270270c20c202702707707707741e0c20c20c20c20c20c20c20c20270270770270270270c20c20270270270c20273762d437b2d42d4
  | 3 => 0x4504c14c00e83784ce4ce22c2b82b829822c22c22c22c02702702746009a02707707702702702707709a0270272b807707722c22c07707722c0770770774c907707707722c07707707702702722c027027027077027027027027077027027027
  | 4 => 0x4d94dd4dd4dd4dd26421b4db21b21b21b4da4da4da26005005005005005036e36d4044d44d24d14d14d14d14d14d14d14d14d121b21b21b0774d33763764cf4cd3764544544544544544544544544054cc4cb4044ca4c84c74c64c54c44c34c2
  | 5 => 0x2d00770770774e74e70270270274e50770770772b80770774e54e50770774e50770770774e507707707707709a09a09a07709a22c22c0270270274e209a02731f31f31f31f33208508531f07407402702702707709a0270274de2cd4dc2c9496
  | 6 => 0x37737722c46046002702702746021b46021b3762d437b2d42d43762d437a2d42d44f02d43762d43762d42d44ee3744ae2ce36f36e36d2d54ef0740740740740273763764ec37a3764eb4ea4ea4ea4ea4ea4ea4ea4ea4e94e84e64e44e34e14e0
  | 7 => 0x4d74d74d74d74d74d64d54d04bf4b249949148f48c48948848148047f47e46e24d2d42d44f92d44f84054054054054054054054054053783773772973762d44f62d42d43762d437a2d42d44f52d43762d43762d42d43753744f34f236f36e4f4
  | 8 => 0xec0eb0ea0ea0ea0ea0ed0ec0eb0ea0ea0ea0ea0ea0ed0ec0eb0ea0ea0ea0ea0ea0ea4ff0ec0eb0ea0ea0ea0ea0ea0ea0ea02402702402707a4fd0ec0eb0ea0ea0ea0ea0ea0ea0ea0ea01d01d4fc01d07a1fe0554fa4f74f14ed4df4d84d74d7
  | 9 => 0x50c0ed24a02702702750e02702702750e50e0270270270dd01d02701d01d02701d23150a2315090ec0cd02644202628102602624a0262e507a4082310ed0ec0eb0ed0ec0eb0ea5050ec0eb0ea0ea02502502402507a0ed0ec0eb0ea0ea0ea0ed
  | 10 => 0x5004fe0ee4d12314d12312314540d45170d45170d45170d41dc0d40d40d40d44530d44510d445044f5164080270270270c20c20270270270c20270af2312332312313832310d40af0af51351251151151151151151151151151050f50d0a7408
  | 11 => 0x2f02f02f02f02f02f02f02f02f02f041c01d41c01d01d28141c2812810a252650d39452351e13629752552450e50e50e50e50e50e50e50e50e50e52222f5225210a22211fe52051f01d01d0a213751951851551450b508507506504503502501
  | 12 => 0x5355334422f710b5340bb0bb0bb0bb0bb0bb0bb2212212212212f50bb2210cd02644202607728144213f13e52c52751d51c51b51b51b51b51b51b51b51b0af52b52a52952851e2f02f02f02f02f02f02f02f02f02f026439a0e639a2972f02f0
  | 13 => 0x2702724a24a02702702724a0270270272f024a0270270275392f213c53053853753653253103d0770cd2710cd26f0cd2fc0cd2fc0cd0cd0cd0cd0cd0cd0cd0cd02622c22c22c22c22c22c2640ac0ac0ac29722c22c22c22c22c22c22c22c2fa
  | 14 => 0x3a73a75400d453f53d3bb03d07702702702726f28302702702728302702702728328302722c22c0270270270ac09a02702702722c02702702722c53e02702702726b3302f92f92f92f92f92f92f92f92f939502453b3b70a703d13d24a24a027
  | 15 => 0xd40af0d40af0af54450d0dd0dd0dd0dd0dd0dd0dd0dd0dd0dd0dd49d0ac24a24a24a2bb0dd0dd0dd0dd0dd0dd0dd0dd0dd0dd44b0af0af1490af0af1490af0af1490af1491490af5420af0af3b83b70a70773a73a724a3a73a724a3a73a73ce
  | _ => 0
private def slotL0G10 (j : Nat) : Nat :=
  match (j >>> 0) % 16 with
  | 0 => 0x2702724a02702702750e02702702729752552450e50e50e50e50e50e24a24a24a50e50e50e50e50e50e50e09a02702702750e02702702750e50e02724a02702702750e02702702750e50e0270275450af0af0d40af0af1a60af0af0d40af0d4
  | 1 => 0x5555545545545545545545545545534af3cb5524ac55155054f54e54d54c54b54a54954854750f39d24a44a24a24a0ac24a0ac24a02702724a24a02724a24a02702709a02702702724a24a24a50e50e25f02702702750e02724a02702702750e
  | 2 => 0xe10e00e00e00e00e055f3be3bd55e3bb03d0e602702702726f09a0270270272fc0270270272fc2fc02728127128141c13f23323123103d13d55b55a55754654354153c13c0af0d40af0af5595585105105105105105105105105103764b1556
  | 3 => 0x3093753093cb30930a3093095663093683093095653095643c52332f02f00270270270ac09a0270270273633c82973c83c82f03c82f03c83c83c82f02f002702702739d09a0270270272f00270270272f02f00270af23156223156123223206c
  | 4 => 0x1491491491485724c35714505703bb41e0c20c20c20c20270270270c20c20270270c20c20c20c213f4510d445044f3bb03d56d56c3cd5675633c156055d56b0af0af56a0af5695685685685685685685685685685682710e6027027027376309
  | 5 => 0xc202710b53457b0270275790270270270c20c20270274540d41a60d41a60d41a60d41dc0d40d40d40d44530d45770d457644f28307728341e0c20c20c20c20c222c22c22c41e0c20c20c20c20c20c20c2454574573149149149149149149149
  | 6 => 0x22c2b857929822c22c22c22c0270270270ac09a02722c22c0270270270ac09a02702722c22c22c22c22c22c2640ac0ac0ac29722c22c22c22c02702722c02702702702722c02702702757957e57941e0c20c20c20c202702757c0270270270c2
  | 7 => 0x2830270272832fc28341e0c20c20c22832fc28341e0c20c20c20c24540d45170d45170d45170d41dc0d40d40d40d44530d44510d43763765865853764544544544544544544544544055845833ca5824c85815804c557f57d57a4503785794ce
  | 8 => 0x59259259259259245445445445445445445445440559159058f58e58d58c58b58a58945146002702702726f09a02707702702702726f28302702707702702702726f09a02702702707728327128326f2832fc2832fc283027027283027027027
  | 9 => 0x59a1b51b459859859859859859859859859759659358858757857556f5a35a35a25a059d4544544544545a15a15a15a159f59e29822c22c22c22c59c4540d45995174545174545745734540d45170d45950d45940d45940d40d40d40d45940d4
  | 10 => 0xaf4690af0af1490af0af1490af0af0af1490af0af1494d21494324d24d14d14634630af4634d24634d14634610af0af5a94d24d14d14d14d14d10772710770774d34d12313093093ca3094d24d14d14d14d14d14d14d14d12314d12315a459b
  | 11 => 0x46d3dc30f24e5ba5b95b85b85b85b85b85b85b83da46b3da3da5b63da5b44d64d64d64d64d64d64d64d65b50af0af1dc0af0af1a60af0af0af5b35b25b03da5b03da5af3da3da5ae3da5ad3da5ac5ab3da5aa5a85a75a651930a0af0af1490af
  | 12 => 0x5be5be02d02d5c25be5be5be5be5be5be1fc0341fc5be5be5be5be5be5be5be0325c35c15c05bf00a02d5c25be5be5be5be5be5be5be0095be5be5be5be5be0095be0025bc5bb5b75b15a556e55c53a52f52e52e52e52e52e52e52e52d51a4fb
  | 13 => 0x320325cf0325ce5c11131fc1fc1fc10e10f5c25be5be5be5be00a5cd5c25be5be5be5be5be5be01202b5cc1065ca5c95c95c903d03c03c03c03c03c03c03c03c03c03c03c5c85c75c65c55c003a03a5c25be5be5be5be1fc02d1fc5be5be5be
  | 14 => 0x5c30730730735dd5dd5dd5dd5dd5dd5dd5dd5dd02d00a2a800a5da02d02d03002d02d5d800a0fa5c200a02d5c25be00a02d5c25be5be00a02d5c25be5be5be00a5d35c25be5be5be5be00a02d5c25be5be5be5be5be5c90325d0032112032032
  | 15 => 0x5d15cb5c414c10214c5ca5c91475ca5c95c95c95c95c95c903d13d5c95c95c91361351351351351351351351351351355c90322e20321120320320320325cf03212b10212b5ca5c95c95c95c95c95c95c95df5de5dc5db5d95d75d65d55d45d2
  | _ => 0
private def slotL0G11 (j : Nat) : Nat :=
  match (j >>> 0) % 16 with
  | 0 => 0x1fc2060f42065be1fc0431fc5be5be1fc0341fc5be5be5be0340345c25be5be5be5be1fc0341fc5be5be5be5be5be5e85e75c25be5be5be5be5be5be20202b05002b5cc1425e51425e41425e313c13b13b13b13b13b13b13b13b13b5e25e15e0
  | 1 => 0x5f65f55c25be5be5be5be2020f70100f75cc02d02d5c25be5be5be5be5be1475ca5c95c95c95c95c95c95c95df5f25f15f05ef5ee5ed5ec5eb5ea5e95c50431fc1fc1fc0341fc1fc1fc1fc5da0340340340430340340340430340341fc1fc034
  | 2 => 0x5c95c95c95c95c95df5ff5fe5fc5fb5fa5f95f85f75f45c621b12721b5dd5dd5dd5dd5dd5dd5dd5dd5dd0f502d02d5fd02d2022022022022022025da02d02d0fb02d02d5d80fa0fa5c202d02d5c25be02d02d5c25be5be02d02d5c25be5be5be
  | 3 => 0x3a5c25be5be03a03a5c25be5be5be1065ca5c95c95c95c95c95c95c95df6076066056046036026015eb5c75dd1fc1fc1fc03402d02d0fd02d02d1fc1fc0fa1fc20602d2065be1fc02d1fc5be5be1fc02d1fc5be5be5be1761021065ca5c95c9
  | 4 => 0x5c95c903d03c03c03c03c03c03c03c03c03c03c03c1921b01475ca5c95c95c95c95c95c95c95df60e18d60d60c60b60a6095c820c5dd20c20c0a203a03a03a03a03a5da0340340a203a03a03a03a03a03a03a03a03a03a5c203a03a5c25be03a
  | 5 => 0x3d03c03c03c03c03c03c03c1041030f55da5da5da0340341065ca61361361303d03c03c03c03c03c03c03c03c1065ca5c95c95c903d03c03c03c03c03c03c03c03c03c1065ca5c95c95c903d03c03c03c03c03c03c03c03c03c03c1065ca5c9
  | 6 => 0x5c95c95c903d03c03c03c1062315df5df5df03d03c03c03c03c61a23161923123103d03c03c03c03c03c2721271272701271271ad1271271ad1271271271ad1271271272325dd10623110210223103d03c03c03c03c03c03c106616102102615
  | 7 => 0x6086005f35cb62a1061061471061061471061066296281061061ad12f12f1ad12f12f12f6276266245ca1041030f56231761021065ca5c91065ca5c95c91065ca5c95c95c903d1065ca5c95c95c903d03c1475ca5c95c95c903d03c03c1065ca
  | 8 => 0x2b5cc00a6325c25be5be0120f15cc00a5cd5c25be5be5be00a5cd5c25be5be5be5be00a62e5c25be5be5be5be5be01262d5cc1b51b41b31b31b31b31b31b31b31b31b23da62b6256226215e462061f61e61d61c61b61861761461261161060f
  | 9 => 0x63363163062f5ce21b1030f521b63c21b5dd5dd5dd5dd5dd5dd5dd5dd5dd63b10b01201201201201210a1090120f500a5fd00a0771030f55da5da5da5da5da5da5da5da5da0f510c6385cd01202b5d800a6365c205a0f25cc00a6345c25be109
  | 10 => 0x11020c11020c11020c11011011010e5da10f03410f11010f10f11010e10f5c210e10f5c25be10e10f5c25be5be10e10f5c25be5be5be5c90325d00321120320320320325cf03212b63e12b5ca5c95c95c95c95c95c95c95df63d63a639637635
  | 11 => 0x5da13f0430430435da0340340340430340346130325d00321120325c903264c0321120320322061132062062065c90325d00321120320320325c90325d00321120320320320325c95c95c95c95c95df6486466456446436426415cf6471105dd
  | 12 => 0x65f65e65e65e65e65f65e65e1475ca5c95c95c95c95c95c95c95df03265a2316582312316562316552476545d02716476596476476476476476572325dd0431131131fc1fc6520325d00320341fc61511265011264f1121141121120f55da5da
  | 13 => 0x5be5be12b10212b5ca5c95c95c95c95c95c95c95df5de5dc5db5d95d75d65d55d45d26651426641425e414266214265d65c65b65365164e64d64b64a64964063f5d114c66314c5ca5c96615ca5c95c95c95c95c96601030f562365e65e65e65e
  | 14 => 0x5d65d512b66f12b5ca5c95c95c95c95c95c95c95df5de66e66d66b66a6696685d407311911911900a2a800a0731191195da5da5da5da5da5da5da5da5da11903066c5d30140145d800a5d35c200a5d35c25be00a5d35c25be5be00a5d35c25be
  | 15 => 0x5da0fa0fa11f0fa0fa12b10212b5ca5c95c95c95c95c95c95c95df5de5dc6735d95d75da02d02d11d02d02d12b10212b5ca5c95c95c95c95c95c95c95df5de5dc5db5d95d75d612b10212b5ca5c95c95c95c95c95c95c95df5de5dc5db5d95d7
  | _ => 0
private def slotL0G12 (j : Nat) : Nat :=
  match (j >>> 0) % 16 with
  | 0 => 0xf502d02d03002d67c12b67a12b5ca6136136136136136136136796786776755d967b12f12f67b12f12f12f21b5d85d85d85d85d85d85d85d80730730730735d85d85d85d85d85d85d85d85d80fa00a67600a05a2260150140140145da0fa0fa
  | 1 => 0x21b21b21b07407307307307307307307307307307307221b6842ac2ab2aa2a92a813017610210668210210268110210268067f17412867e5db0731030f55da5da07712c12c5da5da5da5da5da0de1030f55da5da5da5da5da5da5da5da5da02d
  | 2 => 0x5dd5dd5dd5dd0de0de0de5dd5dd5dd5dd5dd5dd0730730735dd5dd5dd5dd5dd5dd5dd0730730735dd5dd5dd5dd5dd5dd5dd5dd68712b10212b12b12b12b68612b10212b12a1296855dc21b12f12f07312f12f12f21b12c12c12d12c12c12c12c
  | 3 => 0x21b29821b2c16966950740730730730730730731271270760740730730730730730730730730730730735dd0720720725dd5dd21b69021b5dd5dd5dd63b12507007007007007007007007012712768e5dd5dd5dd5dd10901268d21b12721b5dd
  | 4 => 0x5c912b10212b12b5df5df5df5df5df5df5df5df2d32d269c69a6996986986986986986986986972c06942be69369269168f68c68b68a6895de29829829829869b69b29829829829829869b2d069b29829829829829869b69b298298298298127
  | 5 => 0x5ca5c912b10212b5ca5c95c96a66a56a45ca5c95c95c969512c21b12c12c07712d12d62312b10212b5ca5c95c95c95c91761021065ca5c95c95c95c95c912b6a012b5ca5c95c95c95c95c95c90de1030f51761021065ca5c95c95c95c95c95c9
  | 6 => 0x6b36b36b36b36b36b70770776b62980770776b60770770776b607717612b17612b6b112b62762769507407307307307307368717610210612b10612b13012b10612b6ad12b6aa12b5ca6ac6ab6ab6ab6ab6ab6ab6ab6ab0731030f512b10212b
  | 7 => 0x1100791101105da10f07910f11010f10f6c26bd6bc6bb6bb6bb6bb6bb6ba6b96b26b06af6ae6a96a86a76a36a26a169f69e69d68868367d6746726716706675e06c11aa1ab1ab6be6c06bf0776bf6c06bf0776bf6bf6b56b56b86b56b46b36b3
  | 8 => 0x322e20326151121021121331121321121126130322e20321120325c90326c903211203203220607a2062062065c90322e20321120320320325c90322e20321120320320320325c95c95c95c95c95df6c56466c46446436426415cf20c11020c
  | 9 => 0x1351355c95c95c91361351351351351351351351351356651425e51425e41426d21426d165c6d06ce6cc6cb6ca6c86c76c65e11065ca5c95c95c95c95c92e85ca5c95c95c95c95c95c95c92e823114d2312316562316cf2e42e32e25dd07a6cd
  | 10 => 0x5dd11027120c5dd20c20c1105dd1105dd1101011392ea1361351351351356156d96d81361351351351351355da5da0a21376136136131361351351351351351355c95c95c91361351351351351351351355c95c95c9136135135135135135135
  | 11 => 0x13b13b13b13b6e66646e66e56e46e36e26e16e06df6db6da6d76d66d56d45e24221471475ca5c95c95c95c95c95ca5c95c95c95c95c95c95c95c91365c95c95c95c95c91361355df5df5df13613513514d6de6dd6dc2ea136135135135647110
  | 12 => 0x61303d13d1425e51426ef1425e313c13b13b13b13b13b13b13b1483ac6ee5ca5c95c95c914512d0f40f41425e51426ec1425e313c13b13b13b13b13b13b13b13b6eb5ca5c95c95c90776ea6e96231425e51425e41425e313c13b13b13b13b13b
  | 13 => 0x1471491481471476fa6f96f861514512c12c5da5da5da5da5da0ff0ac0ff0ff5da5da5da5da0346151121021026f503d13d5da5da5da13f13e1426f31426f21426f113c13b13b13b13b13b13b14d14c66314c5ca6131475ca613613613613613
  | 14 => 0x5dd2712815dd13f13e70423123103d13d2f02325dd14214e14270214270013c13b13b13b13b1472317012312310ff23223210210223103d13d6fc6fe6fc6fb6f76f613c13b13b13b13b13b14d6fd1026fd6fd10214914914714714a149147147
  | 15 => 0x64764764764770d23170a23123129827170c27127129827129827127130327129827127127127129827127127127130227170b27127127165e65e65e65e07065e65e6902325dd70865670765670603d127647127647647647647647657657657
  | _ => 0
private def slotL0G13 (j : Nat) : Nat :=
  match (j >>> 0) % 16 with
  | 0 => 0x5ca14d10214d5ca5c914271614271514271413c13b13b14c10214c14c5df1472315df5df5df5df5df5df03d13d30e71271070e70970513c13b13b13b30971130969930930914d14d14d14d14d14d14d14d14d14d70f231658231072647072647
  | 1 => 0x62a1061065681061065681061065685681061067215ca7201030f562371e5ca5c95c95c971d12d12d62365e65e65e65e30165e65e65e65e30165e65e66514266414271b1425e313c1481471475ca5c95c95c97197186215e46205e313c13b30d
  | 2 => 0x7714514514507714514514507714514514507714514514514572f6ea65e72e72e72e72e72c5ca14512d12d62372a3097295ca5c93c83c87280ff0ff6230707270707277271475ca5c95c96651425e514271b14256d72372262262171f6205e3
  | 3 => 0x66314c5ca6651425e51427373da6bc3da3da6bb3da6bb3da7367353da73472d72b7265e41aa57457314914943214943243214846346314846314846314846362a62a14714714a62a147147147733730147147732145145145731077145145298
  | 4 => 0x66662c5e674566574366574366574366574366562a62a5697446651427406bd6bc6bb6bb6bb6bb6bb6ba73f73d73c73b73a5e530973e3096b430930914d14d14d14d14d14d14c14d14c14d14c14d66310214d14c14d14c14d14c66314c14d14c
  | 5 => 0x5dd0f502d02d34d02d02d03702d74e2455f174f74c74b74b74b74b74b74b74b03401d03474e03c03c03c74c74b74b74b74b74b74b74b74b74974974974974974874774674274173973872572471c71a7177137036ff6f46f06ed6e86e76d36c3
  | 6 => 0x74b74b03c03c03c74c74b74b74b75818d75774c74b74b74b74b5dd01d01d0a203a03a03a03a03a03a03a03a74e24560675574c74b74b74b74b74b02d01d02d74e75375275174c74b74b74b74b74b74b21b0270275dd5dd5dd5dd5dd5dd5dd5dd
  | 7 => 0xf50f534d7642021500f515215174e61c76161875f75d75c75b75a75975675475074d0af23176023123103d03c03c03c03c03c0272325dd75e75e75e75e75e03d03c03c03c03c03c03c03c03c03c03c03c74c03c03c03c74c74b03c03c03c74c
  | 8 => 0x74b74b74b03404303474e76a76974f74c74b74b74b74b5dd01d01d5dd01d01d20c01d01d0ff0340340340250340340340250342455f174f74c74b74b74b74b74b75376676374c74b74b74b74b74b74b1771030f50f50f50f57657650f50f50f5
  | 9 => 0x1fc0af77875e75e75e75e75e75e75e77777615d15c15b74f7750340340340430340346792455f174f74c77277177074c74b04320601d2062062060f42060f42062062062060f401d0f474e24524476e74c74b74b01d01d02574e5f25f176c74c
  | 10 => 0x7687677501472315df5df5df5df5df5df5df5df0af23176023123178023177f3162462452810270275dd13f0430435dd01d01d04301d01d14723177d23123177c23177b65277a43a5f10f52322320f50340340340f50340340340250340341fc
  | 11 => 0x5dd5dd01a16303603603603603603668d17711911912d78811911912c1191197651191197877862022022022022f903603620220220220220220220220220211916416174e75375275174c74b74b74b74b74b78278177e77977477376f76d76b
  | 12 => 0x5d87960fa0fa0f50fa0fa7950fa0362263432262262260fa16b0fa74e75375275174c74b75375279174c74b74b02d16802d74e75378f75174c74b74b74b76502d02d34d02d78d78978574c74b74b74b74b78c78b78a5dd5dd5dd5dd5dd5dd5dd
  | 13 => 0x2721b0270270272c121b02702702721b02702702702734f34e34d17677875e75e75e75e75e75e75e77779a17417316e75177502d67979879779474c12721b34a21b5d85d85d85d85d85d85d85d82c121b12721b5d85d85d85d85d85d85d85d8
  | 14 => 0x21b0270275dd5dd5dd5dd5dd5dd5dd5dd7a017610210679f10210279e10210279d12a17479c75217712f12f21b12f12f12f1771030f50f50f517712c12c12d12c12c12c12c0271030f50f50f50f57657650f50f50f502702702721b21b027027
  | 15 => 0x2702702712712702702702717102702702717012702721b0270275dd21b12721b5dd5dd21b0270275dd5dd5dd1270270275dd5dd5dd5dd21b0270275dd5dd5dd5dd5dd24a0270275dd5dd5dd5dd5dd5dd21b12721b5dd5dd5dd5dd5dd5dd5dd
  | _ => 0
private def slotL0G14 (j : Nat) : Nat :=
  match (j >>> 0) % 16 with
  | 0 => 0x7b27b03747af7ae6996986986986986986986987ad7ac7ab7aa7a97a87a77a67a57a47a37a275326402717217202702702712721b17221b2c11722c169669569569569569569569569512721b17221b21b21b21b12721b25f21b21b2c121b172
  | 1 => 0x74c0fa01d0fa74e7bc7bb75574c74b5dd20601d2062062060f42062062062062457b975574c74b74b6076067b774c74b74b74b02d17a02d74e7b57b17a179b79979379279078e7847541761021067b45df5df5df5df5df5df5df5df1030f57b3
  | 2 => 0x5df5df5df5df5df5df5df0af2317602312317c62317c57c42462452810270275dd5dd5dd5dd5dd01d01d5dd01d01d5dd1fc10623110210223110210277b7c27c143a60617677875e75e75e75e75e75e75e7771841831821807556792455f17be
  | 3 => 0x75774c5d801d01d0a203a03a03a03a03a7587cd75774c74b0251190f40f40a203a03a03a03a03a03a7587cb75774c74b74b0250ff0250250a203a03a03a03a03a03a60e18d75774c74b74b74b7c87c77c37c07bf7bd7ba7b876b7561062315df
  | 4 => 0x340a20251190250250a203a0ff0340340a203a03a0ff0340340a203a03a03a0257d30250250a203a03a03a03a03a2022022022022f90363882020af77875e75e75e75e75e75e75e7777d119018f18d7577750340340a203a03a03a6797cf18d
  | 5 => 0x5dd5dd0a25dd01d01d0a203a5dd01d01d0a203a03a20c5dd20c20c0a203a03a03a5dd01d01d0a203a03a03a03a1aa7db14714714a1921471471471921921b01477da7d91431017d87d77d67d51907d418d0250251770ff0ff0ff7880ff0ff034
  | 6 => 0x7e77dc7d27d07ce7cc7ca7590af1b01470af5df5df5df5df5df5df5df5df0af0af7e60af0af1920af0af1920af1921920af1b00af0af7e57e37e27e17e07df7de7dd7583a01723a03a039f78c78b7e45dd38803668d5dd01d5dd01d01d2815dd
  | 7 => 0x7ed75f75d75c1063ac5df5df5df03d03c03c03c03c0af3ac7603ac3ac03d03c03c03c03c03c1063ac1021023ac03d03c03c03c03c03c03c61c76161875f75d75c75b61c7ea61875f75d75c75b75a3a923176023123103d03c03c03c03c03c7e8
  | 8 => 0x3c03c03c1041037fb7757757750340347f87f47f37f175f75d7f77f67f57f57f503d03c03c03c10623167967967903d03c03c03c03c0af2317f223123103d03c03c03c03c03c12723223210623167a23123103d03c03c03c03c03c03c7ef7ee
  | 9 => 0x8018007ff7fe7fd19e19d19a75f1b01767780af77875e0af77875e75e17677875e75e75e17677875e75e75e75e0af77875e75e75e75e75e75e75e75e75e75e03d75e75e75e75e75e03d03c77777777777777703d03c03c1067fc1021027fa03d
  | 10 => 0x10210223103d03c14780c80b14310103d03c03c0270250f50250250271030f50f50f50f510623110210223103d03c03c03c10623110210223103d03c03c03c03c3b223123323123103d03c03c03c03c03c1b31b31b31b31b2806805804803802
  | 11 => 0x1b41b31b31b31b31b31b31b31b31b23da81681481281070280f80e80d80a8098086181ab1061061471061061471061061ae8151061061776268132311770250f50253091761021068111020f523210623110210210679f10210210103d106231
  | 12 => 0x1270270270272fc0270270272fc1270271270270275dd2811272815dd13f0270275dd13f13e0af23176023123103d03c0af0af81a7e37e203d03c03c24a0270275dd61a23161923123103d03c03c03c0af23176023123103d03c03c03c03c1b5
  | 13 => 0x3d782817217227117202702702717202702702726f1ad0277b03093cb3096993093096983096983093098243097ab3c57601723c86963c83c86953c86953c83c83c80af2316192310af2317602312318203be81f81e81d03d172027027027127
  | 14 => 0x5df5df03d03c1470af5df5df5df03d03c03c1062315df5df5df03d03c03c03c3db3da1b51b41b31b31b31b31b31b31b31b31b23da82a3cd82582382282181c81b8198187618290af0af8270af0af8260af0af3d40af3d23d00af3cf0af2723d7
  | 15 => 0x7f77f61b51b41b31b31b31b31b31b31b31b31b23da8343cd83283071582f82e82d82c61c1ab1061061471061061471061068330af10610602712f12f1ad12f12f12f1761021068315df7b32321062315df5df1067b45df5df5df03d1062315df
  | _ => 0
private def slotL0G15 (j : Nat) : Nat :=
  match (j >>> 0) % 16 with
  | 0 => 0x26f1ad1ad1ad1ad1ad02712f12f1ad12f02712f12f1ad12f12f8450af0af8440af0af8430af0af8430af8438420af1771778411ad8418401771471061061ae8157783da83d83c1b31b23da8388378368368368368368368361066296281067f7
  | 1 => 0x1471061061471068531061061471061061471061068516b56b58518506b58518506b56b584f6b56b584d6b56b584c84b84a8498488471ae27284e84e82817717717717717717717717717717717717717717717712f02712f12f272145145270
  | 2 => 0x57486486586486786586486385f1b21b21b21b21b21b21b21b21b28661aa8621aa1aa8448603a03a082886185d3da85c3da3da85b3da85b3da85a8593da1b04321b04324324634631764631764631b046385785685485284683f83d855106106
  | 3 => 0x83b83b83b83b83b83a83983582b8178077f97f07ec7eb7e97c97b678376287f87787e87787887e87787d87787887787787b87a87c87b87a8798798791b51b41b31b31b31b31b31b31b386c8691b51b41b31b31b31b31b31b31b31b36b586b86a
  | 4 => 0xf50f50f57657650f50f50f50f50f589689489289189189189189189189165203289504011204204089388f88e88d88c87688b88187688a88988888788688588488388287688188087687587487387283b83b87187086f86e86d86885e85883e
  | 5 => 0xff03403403420c03403411020c11004189f1bf04089301d10f03410f89689489289189189189189189c89989289189189189189189112b89b1ba89a04021b1030f50f50f50f57657650f50f50f50f502734f3f30418981b90408930271030f5
  | 6 => 0x6790321d01d01d01d01d01cf2311cc2472468af8ad8948928918ac0328ab0400f42060f42060252062062068a98948928918912470328950408a78a58928918918916520328a60401121c10408938a38a08928918918918911398a21398a1040
  | 7 => 0x7fa8b98b88b77767750260ac1037fb7757757757750347750340340347fb77577577513f0430430437750340340340430341011128b51121151120f501d01d04301d1121151121c90408b28b18b08968948927f77f67f57f57f57f57f57f57f5
  | 8 => 0x8c28c18968c58c58c58c58c58c58c514723177d23123177c2318c36520f50340340340430346520321d01d01d01d01d01cf2318c024743b8958be8bd8b61d18b48947771127771121db0d514714714a1dc1471471471db1da1471478bc8bb8ba
  | 9 => 0x4470cd8ce0cd2710cd2710cd2710cd2710cd0cd0cd0cd0cd0cd0cd8cc2325dd63b10b1b70220220220220220220220cd0265dd0260430260cd0265dd0260430260430260af2317602312316562311cc2472468c71428c71428c71428c61428c4
  | 10 => 0x1d01d01d01d01d01cf1cf1cf1cf1cf1cf0af2318d52312318d42311cd2325dd1cd1cd1cd5dd13f0430430af6568d26567e26568d11cc6570270275dd5dd01d01d04301d8cf2318cd2312318cb2318ca2470cd2710cd2710cd2980cd0cd0cd0cd
  | 11 => 0x8e08df3da8de8dc8db8d98d88d78d68d38d08c98b00af0af1dc0af0af0d50af0af0af0af0d50af0af8e10af4630af4630af4631d01d00af0af8dd0af8da1d01d01d01d03d36471d01d03096983096988da1d01d01d01d01d01d01d01d01d01d0
  | 12 => 0x1450cd0cd0cd0cd4470cd0770cd1450cd0770cd1450cd0770cd0cd0cd0cd0cd1036651428e71427151428e61428e565c14c66314c14c5df0af2315df5df5df5df5df1472315df5df5df5df5df5df5df8e03da8e03da8e03da3da8e33da8e23da
  | 13 => 0xd98f51eb1e38f310210279d1ed8f40f50d90d883a8ef8e88e48c88bf8b38ae8aa8a88a489e89d8978ee8ed3da8ec8378368368368368368368361dc4321db4324328434634631aa4638434634644631478eb8e91477f78ce0cd1450cd8ea0cd
  | 14 => 0x7650271030f50f50f50f57657650f50f51f31f31021f31f31021028fb1021028fa1ed1f112c12c12d12c12c12c12c0de1030f50f50f50f57657650f50f50f58f824b8f70da1e402721b0271e91cd1cd1cd1cd1cd1cd1cd1cd1cd1cd6842ac2ab
  | 15 => 0x5dd5dd5dd5dd0de0270275dd5dd5dd5dd5dd5dd5dd5dd5dd0d95dd5dd5dd0d90d89029008fc1ee8f91e39011df8c58c58c58c58c58c58c58c521b12f12f12f1ab12b1ab12b4a512b6a012b12b12b12b8ff12b8fd12b02776576512d7658fe765
  | _ => 0
private def slotL0G16 (j : Nat) : Nat :=
  match (j >>> 0) % 16 with
  | 0 => 0x5dd5dd5dd90f6996986986981f31f31f31f31f31f31f31f31f349490d90c68c68b90512721b90e21b1f11f11f15dd5dd5dd12712790b5dd5dd5dd5dd0bb0bb68d9097a59069059044150270275dd5dd5dd5dd9079069059041e41cd1cd1cd5dd
  | 1 => 0x9061e71e702702702791924a44a24a24a1e724a1e724a1e76966950740de0de0de0de0de0de1e709a0270270270de0270270270de0de0270de0270275dd0dd0dd0dd5dd5dd24a0270275dd5dd5dd9120270275dd5dd5dd5dd24a0270275dd5dd
  | 2 => 0x1e91cd1cd1cd0271710271e91cd1cd1cd1cd02721b0271e91cd1cd1cd1cd1cd1cd1cd1cd5dd1cd1cd1cd5dd5dd1cd1cd1cd5dd5dd5dd1cd1cd1cd5dd5dd5dd5dd4b04af91b91a6996986986986986986986989184a29174a0916915914913911
  | 3 => 0x1f31f35df5df5df5df5df5df5df5df5df5df5df5df92792691c91090a9086986986986986981cf1cf1cf1cf1cf1cf1cf1cf1cf92592592592569969869869869869869869892492392292192091f91e91d9076956956951e91cd1cd12721b25f
  | 4 => 0x1f31f37f71f31f37f77f685b9339329329329324d893193193193193193193193092f92d92c92b92a92992e92e92e92e5df5df5df12b10212b12b5df5df5df5df1761021067b45df5df5df5df5df12b6a012b12b5df5df5df5df5df5df1f3102
  | 5 => 0x1271271270cd1271271271279445dd2f50bb68d1270265dd02683a93a9349289038f68f28f18f18f18f18f18f19399389379369358368368368368368368366b56b46b36b36b31f31f31f31f31aa1761761f31f31f31f31f31f31f31021f31f3
  | 6 => 0xaf0af1490af1491490af94d0af0af81a7e37e294c3a73a724a3a73a724a3a73a73ce3a73a794a6568d265681d03d02764702764764764764764781a7e37e203d13d94770513c53094653794594370603d2981271270cd1271272fc1271270cd
  | 7 => 0x9519508d291924a44a24a24a0ac24a0ac24a65752565750e65750e65765765765724a65750e65750e6576576576576570270270276570270270276576570276570270270276570270270276576570270270af6567076560af0af1490af0af149
  | 8 => 0x2318d523123195c95b92095a95903d0272fc0271e91cd1cd1cd1cd0271e91cd1cd1cd1cd1cd1cd1cd1cd5dd13f1cd1cd5dd13f13e8d523123103d13d55b95695594f94e94b94913c5106567114af711954699698698698698698698698953952
  | 9 => 0x1cf03d56d9643cd96395f95e95d9589250af0af9250af5695685685685685685685685685685689253099253096993093096983096983093099623099619608d52f03c82f03c83c83c80272f00271e91cd1cd1cd1cd1cd2320af2318d52310af
  | 10 => 0x96896796697096f96d96c96b1cf1cf1cf1cf96e0270270271271270270270272fc6470270276590276470276471cf1cf6986986986986981cf1cf1cf1cf1cf1cf1cf1cf1cf1cf1491491491491491cf1cf1cf1cf1cf1cf1cf1cf1cf1cf1cf1cf
  | 11 => 0xaf5df5df5df97a71413c5301069795df5df5df03d7b302697797396595794852f9429763da3da9753da5ad3da9749749749749749749749740af0af1490af0af1490af0af9728e09728e01b45985985985985985985985985978e097196a969
  | 12 => 0x5df92e2315df5df92e2315df5df5df6651427161429821421481471479815df5df5df12c12c7b37b256d97f3cd83283097e82f7141ab1061065681061065681061065685681061060af2315df5df5df6651428e714297c14271413c0af147147
  | 13 => 0x9325ba5b998e98e98e98e98e98e98e93014293014298b3da98b3da9333da3da9323da9323da98a9893da9889879869859841494324d292e92e0af4634630af4634d246392e46314714714a0af1474d292e92e92e92e92e92e23192e92e92e92e
  | 14 => 0x83659417610210699a6281067f72fc12f12f0cd12f12f12f9981db7f77f610378899710356d9958378368368368368361065685681067f755b99383683683683683613c5105107f77f683683613c53099098f98d98c98398097d97b52f932932
  | 15 => 0x9a69a69a67f79a69a67f77f69a49a33da9a28378368361dc4944944944944634631764634944634944634944944944947f77367353da9a083783683683614799f99e1477f71451451450771f11f11f11f11f16ea59859799c99b999836836836
  | _ => 0
private def slotL0G17 (j : Nat) : Nat :=
  match (j >>> 0) % 16 with
  | 0 => 0x9b89b89b79b69b59b483a83a83a83a83a83a55b66555b66555b6656659b39b19af9a59a199d9969949929b09b09b09b09b09b09ae9ad9a99a89a78366b43093099aa9a69a69a69a69ac1769aa9a69a69a69a69a69ab3c80ff3c89a69a61029a6
  | 1 => 0x9bb9ba9ba9ba9ba9ba87e8779d08778788779ce9cf87a56b56b87a8798798799c585f9c49c39c39c39c39c39c39c39c356d56d56d56d56d56d9bd9c09be9bd9bc9bf9bf9bf9bf9bf5695685685685685685685685685685685681df8719b89b8
  | 2 => 0x9d89d79b99b299197894194093f93e93e93e93d93c93b8f089074a5bd1fb9e49e39e29e19e09df9de9dd9dc88f88e88d88c87688b8818769d69d59d49d39d28858848838828768819d19cd9cc9cb9ca9c99ba9c88719c79c79c79c79c69c29c1
  | 3 => 0x9e79e69e59db9da9d9
  | _ => 0
private def slotL1G0 (j : Nat) : Nat :=
  match (j >>> 4) % 16 with
  | 0 => slotL0G0 j
  | 1 => slotL0G1 j
  | 2 => slotL0G2 j
  | 3 => slotL0G3 j
  | 4 => slotL0G4 j
  | 5 => slotL0G5 j
  | 6 => slotL0G6 j
  | 7 => slotL0G7 j
  | 8 => slotL0G8 j
  | 9 => slotL0G9 j
  | 10 => slotL0G10 j
  | 11 => slotL0G11 j
  | 12 => slotL0G12 j
  | 13 => slotL0G13 j
  | 14 => slotL0G14 j
  | 15 => slotL0G15 j
  | _ => 0
private def slotL1G1 (j : Nat) : Nat :=
  match (j >>> 4) % 16 with
  | 0 => slotL0G16 j
  | 1 => slotL0G17 j
  | _ => 0
private def slotL2G0 (j : Nat) : Nat :=
  match (j >>> 8) % 16 with
  | 0 => slotL1G0 j
  | 1 => slotL1G1 j
  | _ => 0
private def slot (i : Nat) : Nat := ((slotL2G0 (i / 64)) >>> ((i % 64) * 12)) % (2^12)

def entry (i : Nat) : Tree.Entry Shift.Window :=
  let (wid,cut,child) := node (slot i)
  let (den,l,r) := interval wid
  ⟨⟨den,l,r,0,0⟩,cut,child⟩

end LonelyRunnerCertificate.StationarySeven
end

section
namespace LonelyRunnerCertificate.StationarySeven

def base : List Nat := List.range' 1 11

def riskWindow (w : Shift.Window) : FiveRisk.Window := ⟨w.left,w.right,0,0⟩

def limit (w : Shift.Window) (n : Nat) : Nat :=
  let d := (19*((FiveRisk.S-1)/n)-2*FiveRisk.S)*(w.right-w.left)
  max 1 ((2*FiveRisk.S*FiveRisk.D+d-1)/d)

def refined (w : Shift.Window) (n cut : Nat) : Bool :=
  let z := riskWindow w
  let T := limit w n
  let cap := (FiveRisk.S-1)/n
  decide (w.den = FiveRisk.D ∧ w.left < w.right ∧ 0 < T ∧
    n*cap < FiveRisk.S ∧ cap < FiveRisk.S ∧ FiveRisk.tailRisk z T ≤ cap) &&
    (List.range' cut (T-cut)).all (fun v => decide (FiveRisk.exactRisk z v ≤ cap))

def check (w : Shift.Window) (fixed : List Nat) (remaining : List Bool) (cut : Nat) : Bool :=
  decide (0 < w.den ∧ w.left ≤ w.right ∧ 0 < cut) && fixed.all (Shift.fits w) &&
    (remaining.isEmpty || (Shift.plainBudget w remaining.length cut || refined w remaining.length cut))

def replay (xs : List Nat) (start idx n : Nat) : Bool :=
  Tree.checkTree entry check (base ++ xs) start idx (List.replicate n false)

def kid (xs : List Nat) (start idx n j : Nat) : Bool :=
  replay (xs ++ [start+j]) (start+j) ((entry idx).firstChild+j) n

def nodeCheck (xs : List Nat) (idx n : Nat) : Bool :=
  check (entry idx).window (base ++ xs) (false :: List.replicate n false) (entry idx).cut

theorem join {xs : List Nat} {start idx n : Nat} (hs : 1 ≤ start)
    (h : nodeCheck xs idx n = true)
    (hk : ∀ j, j < (entry idx).cut-start → kid xs start idx n j = true) :
    replay xs start idx (n+1) = true := by
  have hmin : Tree.minimum start false = start := by simpa [Tree.minimum] using Nat.max_eq_left hs
  unfold replay
  rw [List.replicate_succ,Tree.checkTree,Bool.and_eq_true]
  refine ⟨h,?_⟩
  rw [hmin,List.all_eq_true]
  intro j hj
  simpa only [kid,replay,List.append_assoc] using hk j (List.mem_range.mp hj)

def span (f : Nat → Bool) (a b : Nat) := (List.range' a (b-a)).all f

theorem span_ok {f : Nat → Bool} {a b : Nat} (h : span f a b = true) :
    ∀ j, a ≤ j → j < b → f j = true := by
  intro j h₁ h₂
  apply List.all_eq_true.mp h
  apply List.mem_range'_1.mpr
  omega

theorem single {f : Nat → Bool} {a : Nat} (h : f a = true) :
    ∀ j, a ≤ j → j < a+1 → f j = true := by
  intro j hj hj'
  have h' : j = a := by omega
  simpa only [h'] using h

theorem combine {f : Nat → Bool} {lo hi : Nat} (m : Nat)
    (a : ∀ j, lo ≤ j → j < m → f j = true) (b : ∀ j, m ≤ j → j < hi → f j = true) :
    ∀ j, lo ≤ j → j < hi → f j = true := by
  intro j hj hj'
  by_cases h : j < m
  · exact a j hj h
  · exact b j (by omega) hj'

end LonelyRunnerCertificate.StationarySeven
end

section
namespace LonelyRunnerCertificate.StationarySeven

private def kids0 := kid [12, 13] 13 2938 4

set_option maxRecDepth 12000 in
private theorem g0_0 : span kids0 0 2 = true := by decide +kernel

set_option maxRecDepth 12000 in
private theorem g0_2 : span kids0 2 3 = true := by decide +kernel

set_option maxRecDepth 12000 in
private theorem g0_3 : span kids0 3 6 = true := by decide +kernel

private theorem replay0 : replay [12, 13] 13 2938 5 = true := by
  apply join (by decide) (by decide +kernel)
  have coverage : ∀ j, 0 ≤ j → j < 6 → kids0 j = true := (combine 2 (span_ok g0_0) (combine 3 (span_ok g0_2) (span_ok g0_3)))
  intro j hj
  exact coverage j (Nat.zero_le _) hj

private def kids1 := kid [12, 15] 15 2940 4

set_option maxRecDepth 12000 in
private theorem g1_0 : span kids1 0 8 = true := by decide +kernel

set_option maxRecDepth 12000 in
private theorem g1_8 : span kids1 8 34 = true := by decide +kernel

private theorem replay1 : replay [12, 15] 15 2940 5 = true := by
  apply join (by decide) (by decide +kernel)
  have coverage : ∀ j, 0 ≤ j → j < 34 → kids1 j = true := (combine 8 (span_ok g1_0) (span_ok g1_8))
  intro j hj
  exact coverage j (Nat.zero_le _) hj

private def kids2 := kid [12] 12 17580 5

set_option maxRecDepth 12000 in
private theorem g2_0 : span kids2 0 1 = true := by decide +kernel

private theorem g2_1 : kids2 1 = true := replay0

set_option maxRecDepth 12000 in
private theorem g2_2 : span kids2 2 3 = true := by decide +kernel

private theorem g2_3 : kids2 3 = true := replay1

set_option maxRecDepth 12000 in
private theorem g2_4 : span kids2 4 7 = true := by decide +kernel

private theorem replay2 : replay [12] 12 17580 6 = true := by
  apply join (by decide) (by decide +kernel)
  have coverage : ∀ j, 0 ≤ j → j < 7 → kids2 j = true := (combine 2 (combine 1 (span_ok g2_0) (single g2_1)) (combine 3 (span_ok g2_2) (combine 4 (single g2_3) (span_ok g2_4))))
  intro j hj
  exact coverage j (Nat.zero_le _) hj

private def kids3 := kid [13, 13] 13 11004 4

set_option maxRecDepth 12000 in
private theorem g3_0 : span kids3 0 3 = true := by decide +kernel

set_option maxRecDepth 12000 in
private theorem g3_3 : span kids3 3 6 = true := by decide +kernel

private theorem replay3 : replay [13, 13] 13 11004 5 = true := by
  apply join (by decide) (by decide +kernel)
  have coverage : ∀ j, 0 ≤ j → j < 6 → kids3 j = true := (combine 3 (span_ok g3_0) (span_ok g3_3))
  intro j hj
  exact coverage j (Nat.zero_le _) hj

private def kids4 := kid [13, 14, 17] 17 5237 3

set_option maxRecDepth 12000 in
private theorem g4_0 : span kids4 0 5 = true := by decide +kernel

set_option maxRecDepth 12000 in
private theorem g4_5 : span kids4 5 27 = true := by decide +kernel

set_option maxRecDepth 12000 in
private theorem g4_27 : span kids4 27 47 = true := by decide +kernel

private theorem replay4 : replay [13, 14, 17] 17 5237 4 = true := by
  apply join (by decide) (by decide +kernel)
  have coverage : ∀ j, 0 ≤ j → j < 47 → kids4 j = true := (combine 5 (span_ok g4_0) (combine 27 (span_ok g4_5) (span_ok g4_27)))
  intro j hj
  exact coverage j (Nat.zero_le _) hj

private def kids5 := kid [13, 14] 14 11005 4

set_option maxRecDepth 12000 in
private theorem g5_0 : span kids5 0 2 = true := by decide +kernel

set_option maxRecDepth 12000 in
private theorem g5_2 : span kids5 2 3 = true := by decide +kernel

private theorem g5_3 : kids5 3 = true := replay4

set_option maxRecDepth 12000 in
private theorem g5_4 : span kids5 4 22 = true := by decide +kernel

private theorem replay5 : replay [13, 14] 14 11005 5 = true := by
  apply join (by decide) (by decide +kernel)
  have coverage : ∀ j, 0 ≤ j → j < 22 → kids5 j = true := (combine 3 (combine 2 (span_ok g5_0) (span_ok g5_2)) (combine 4 (single g5_3) (span_ok g5_4)))
  intro j hj
  exact coverage j (Nat.zero_le _) hj

private def kids6 := kid [13, 15, 17] 17 7165 3

set_option maxRecDepth 12000 in
private theorem g6_0 : span kids6 0 3 = true := by decide +kernel

set_option maxRecDepth 12000 in
private theorem g6_3 : span kids6 3 16 = true := by decide +kernel

set_option maxRecDepth 12000 in
private theorem g6_16 : span kids6 16 51 = true := by decide +kernel

private theorem replay6 : replay [13, 15, 17] 17 7165 4 = true := by
  apply join (by decide) (by decide +kernel)
  have coverage : ∀ j, 0 ≤ j → j < 51 → kids6 j = true := (combine 3 (span_ok g6_0) (combine 16 (span_ok g6_3) (span_ok g6_16)))
  intro j hj
  exact coverage j (Nat.zero_le _) hj

private def kids7 := kid [13, 15] 15 11006 4

set_option maxRecDepth 12000 in
private theorem g7_0 : span kids7 0 2 = true := by decide +kernel

private theorem g7_2 : kids7 2 = true := replay6

set_option maxRecDepth 12000 in
private theorem g7_3 : span kids7 3 14 = true := by decide +kernel

set_option maxRecDepth 12000 in
private theorem g7_14 : span kids7 14 36 = true := by decide +kernel

private theorem replay7 : replay [13, 15] 15 11006 5 = true := by
  apply join (by decide) (by decide +kernel)
  have coverage : ∀ j, 0 ≤ j → j < 36 → kids7 j = true := (combine 3 (combine 2 (span_ok g7_0) (single g7_2)) (combine 14 (span_ok g7_3) (span_ok g7_14)))
  intro j hj
  exact coverage j (Nat.zero_le _) hj

private def kids8 := kid [13, 16, 17] 17 8442 3

set_option maxRecDepth 12000 in
private theorem g8_0 : span kids8 0 10 = true := by decide +kernel

set_option maxRecDepth 12000 in
private theorem g8_10 : span kids8 10 43 = true := by decide +kernel

private theorem replay8 : replay [13, 16, 17] 17 8442 4 = true := by
  apply join (by decide) (by decide +kernel)
  have coverage : ∀ j, 0 ≤ j → j < 43 → kids8 j = true := (combine 10 (span_ok g8_0) (span_ok g8_10))
  intro j hj
  exact coverage j (Nat.zero_le _) hj

private def kids9 := kid [13, 16] 16 11007 4

set_option maxRecDepth 12000 in
private theorem g9_0 : span kids9 0 1 = true := by decide +kernel

private theorem g9_1 : kids9 1 = true := replay8

set_option maxRecDepth 12000 in
private theorem g9_2 : span kids9 2 8 = true := by decide +kernel

set_option maxRecDepth 12000 in
private theorem g9_8 : span kids9 8 35 = true := by decide +kernel

private theorem replay9 : replay [13, 16] 16 11007 5 = true := by
  apply join (by decide) (by decide +kernel)
  have coverage : ∀ j, 0 ≤ j → j < 35 → kids9 j = true := (combine 2 (combine 1 (span_ok g9_0) (single g9_1)) (combine 8 (span_ok g9_2) (span_ok g9_8)))
  intro j hj
  exact coverage j (Nat.zero_le _) hj

private def kids10 := kid [13, 17] 17 11008 4

set_option maxRecDepth 12000 in
private theorem g10_0 : span kids10 0 6 = true := by decide +kernel

set_option maxRecDepth 12000 in
private theorem g10_6 : span kids10 6 12 = true := by decide +kernel

set_option maxRecDepth 12000 in
private theorem g10_12 : span kids10 12 14 = true := by decide +kernel

set_option maxRecDepth 12000 in
private theorem g10_14 : span kids10 14 30 = true := by decide +kernel

private theorem replay10 : replay [13, 17] 17 11008 5 = true := by
  apply join (by decide) (by decide +kernel)
  have coverage : ∀ j, 0 ≤ j → j < 30 → kids10 j = true := (combine 12 (combine 6 (span_ok g10_0) (span_ok g10_6)) (combine 14 (span_ok g10_12) (span_ok g10_14)))
  intro j hj
  exact coverage j (Nat.zero_le _) hj

private def kids11 := kid [13] 13 17581 5

private theorem g11_0 : kids11 0 = true := replay3

private theorem g11_1 : kids11 1 = true := replay5

private theorem g11_2 : kids11 2 = true := replay7

private theorem g11_3 : kids11 3 = true := replay9

private theorem g11_4 : kids11 4 = true := replay10

set_option maxRecDepth 12000 in
private theorem g11_5 : span kids11 5 16 = true := by decide +kernel

set_option maxRecDepth 12000 in
private theorem g11_16 : span kids11 16 18 = true := by decide +kernel

set_option maxRecDepth 12000 in
private theorem g11_18 : span kids11 18 23 = true := by decide +kernel

private theorem replay11 : replay [13] 13 17581 6 = true := by
  apply join (by decide) (by decide +kernel)
  have coverage : ∀ j, 0 ≤ j → j < 23 → kids11 j = true := (combine 4 (combine 2 (combine 1 (single g11_0) (single g11_1)) (combine 3 (single g11_2) (single g11_3))) (combine 16 (combine 5 (single g11_4) (span_ok g11_5)) (combine 18 (span_ok g11_16) (span_ok g11_18))))
  intro j hj
  exact coverage j (Nat.zero_le _) hj

private def kids12 := kid [14, 17] 17 13632 4

set_option maxRecDepth 12000 in
private theorem g12_0 : span kids12 0 7 = true := by decide +kernel

set_option maxRecDepth 12000 in
private theorem g12_7 : span kids12 7 32 = true := by decide +kernel

private theorem replay12 : replay [14, 17] 17 13632 5 = true := by
  apply join (by decide) (by decide +kernel)
  have coverage : ∀ j, 0 ≤ j → j < 32 → kids12 j = true := (combine 7 (span_ok g12_0) (span_ok g12_7))
  intro j hj
  exact coverage j (Nat.zero_le _) hj

private def kids13 := kid [14] 14 17582 5

set_option maxRecDepth 12000 in
private theorem g13_0 : span kids13 0 1 = true := by decide +kernel

set_option maxRecDepth 12000 in
private theorem g13_1 : span kids13 1 2 = true := by decide +kernel

set_option maxRecDepth 12000 in
private theorem g13_2 : span kids13 2 3 = true := by decide +kernel

private theorem g13_3 : kids13 3 = true := replay12

set_option maxRecDepth 12000 in
private theorem g13_4 : span kids13 4 12 = true := by decide +kernel

set_option maxRecDepth 12000 in
private theorem g13_12 : span kids13 12 30 = true := by decide +kernel

private theorem replay13 : replay [14] 14 17582 6 = true := by
  apply join (by decide) (by decide +kernel)
  have coverage : ∀ j, 0 ≤ j → j < 30 → kids13 j = true := (combine 3 (combine 1 (span_ok g13_0) (combine 2 (span_ok g13_1) (span_ok g13_2))) (combine 4 (single g13_3) (combine 12 (span_ok g13_4) (span_ok g13_12))))
  intro j hj
  exact coverage j (Nat.zero_le _) hj

private def kids14 := kid [15] 15 17583 5

set_option maxRecDepth 12000 in
private theorem g14_0 : span kids14 0 2 = true := by decide +kernel

set_option maxRecDepth 12000 in
private theorem g14_2 : span kids14 2 3 = true := by decide +kernel

set_option maxRecDepth 12000 in
private theorem g14_3 : span kids14 3 5 = true := by decide +kernel

set_option maxRecDepth 12000 in
private theorem g14_5 : span kids14 5 11 = true := by decide +kernel

set_option maxRecDepth 12000 in
private theorem g14_11 : span kids14 11 51 = true := by decide +kernel

set_option maxRecDepth 12000 in
private theorem g14_51 : span kids14 51 56 = true := by decide +kernel

private theorem replay14 : replay [15] 15 17583 6 = true := by
  apply join (by decide) (by decide +kernel)
  have coverage : ∀ j, 0 ≤ j → j < 56 → kids14 j = true := (combine 5 (combine 2 (span_ok g14_0) (combine 3 (span_ok g14_2) (span_ok g14_3))) (combine 11 (span_ok g14_5) (combine 51 (span_ok g14_11) (span_ok g14_51))))
  intro j hj
  exact coverage j (Nat.zero_le _) hj

private def kids15 := kid [16] 16 17584 5

set_option maxRecDepth 12000 in
private theorem g15_0 : span kids15 0 10 = true := by decide +kernel

set_option maxRecDepth 12000 in
private theorem g15_10 : span kids15 10 14 = true := by decide +kernel

private theorem replay15 : replay [16] 16 17584 6 = true := by
  apply join (by decide) (by decide +kernel)
  have coverage : ∀ j, 0 ≤ j → j < 14 → kids15 j = true := (combine 10 (span_ok g15_0) (span_ok g15_10))
  intro j hj
  exact coverage j (Nat.zero_le _) hj

private def kids16 := kid [17] 17 17585 5

set_option maxRecDepth 12000 in
private theorem g16_0 : span kids16 0 11 = true := by decide +kernel

set_option maxRecDepth 12000 in
private theorem g16_11 : span kids16 11 13 = true := by decide +kernel

private theorem replay16 : replay [17] 17 17585 6 = true := by
  apply join (by decide) (by decide +kernel)
  have coverage : ∀ j, 0 ≤ j → j < 13 → kids16 j = true := (combine 11 (span_ok g16_0) (span_ok g16_11))
  intro j hj
  exact coverage j (Nat.zero_le _) hj

private def kids17 := kid [] 12 0 6

private theorem g17_0 : kids17 0 = true := replay2

private theorem g17_1 : kids17 1 = true := replay11

private theorem g17_2 : kids17 2 = true := replay13

private theorem g17_3 : kids17 3 = true := replay14

private theorem g17_4 : kids17 4 = true := replay15

private theorem g17_5 : kids17 5 = true := replay16

set_option maxRecDepth 12000 in
private theorem g17_6 : span kids17 6 16 = true := by decide +kernel

set_option maxRecDepth 12000 in
private theorem g17_16 : span kids17 16 26 = true := by decide +kernel

theorem root_pass : replay [] 12 0 7 = true := by
  apply join (by decide) (by decide +kernel)
  have coverage : ∀ j, 0 ≤ j → j < 26 → kids17 j = true := (combine 4 (combine 2 (combine 1 (single g17_0) (single g17_1)) (combine 3 (single g17_2) (single g17_3))) (combine 6 (combine 5 (single g17_4) (single g17_5)) (combine 16 (span_ok g17_6) (span_ok g17_16))))
  intro j hj
  exact coverage j (Nat.zero_le _) hj

end LonelyRunnerCertificate.StationarySeven
end

section
namespace LonelyRunnerCertificate.StationarySeven

def Safe (vs : List ℕ) : Prop :=
  ∃ t : ℝ, 0 ≤ t ∧ ∀ v ∈ vs, 1/19 ≤ dist ((t * (v : ℝ) : ℝ) : UnitAddCircle) 0

private theorem length_of_admissible {tags : List Bool} {start : ℕ} {vs : List ℕ}
    (ha : Tree.Admissible tags start vs) : vs.length = tags.length := by
  induction tags generalizing start vs with
  | nil => have e : vs = [] := ha; simp [e]
  | cons tag tags ih =>
    cases vs with
    | nil => exact False.elim ha
    | cons v vs => simpa using ih ha.2

open FiveRisk LonelyRunnerRisk
open scoped Interval

private theorem refined_window (w : Shift.Window) (cut : ℕ) (vs : List ℕ)
    (hc : refined w vs.length cut = true) (hcut : 0 < cut) (hv : ∀ v ∈ vs, cut ≤ v) :
    ∃ t ∈ Set.Icc (Shift.lower w) (Shift.upper w), ∀ v ∈ vs,
      1/19 ≤ dist ((t*(v:ℝ):ℝ):UnitAddCircle) 0 := by
  let z := riskWindow w
  let T := limit w vs.length
  let cap := (S-1)/vs.length
  simp only [refined,Bool.and_eq_true,decide_eq_true_eq,List.all_eq_true] at hc
  obtain ⟨⟨hd,hl,hT,hbudget,hcap,htail⟩,hmid⟩ := hc
  have hz : z.l < z.r := by
    change (w.left : ℤ) < (w.right : ℤ)
    exact_mod_cast hl
  have hL : left z < right z := by
    unfold left right
    exact div_lt_div_of_pos_right (Int.cast_lt.mpr hz) (by norm_num [D])
  have hbound (v : ℕ) (h : v ∈ vs) :
      (∫ t in left z..right z, LonelyRunnerDensity.bad (1/19) (t*v)) ≤
        (right z-left z)*((cap:ℝ)/S) := by
    have hlo := hv v h
    by_cases hh : T ≤ v
    · apply (tail_bound z v T hz hT hh (lt_of_le_of_lt htail hcap)).trans
      gcongr
    · have hin : v ∈ List.range' cut (limit w vs.length-cut) :=
        List.mem_range'_1.mpr ⟨hlo,by dsimp [T] at hh; omega⟩
      have he := hmid v hin
      apply (exact_bound z v hz (by omega) (lt_of_le_of_lt he hcap)).trans
      gcongr
  have hsum : (∑ i : Fin vs.length, ∫ t in left z..right z,
      LonelyRunnerDensity.bad (1/19) (t*(vs.get i:ℝ))) < right z-left z := by
    calc
      _ ≤ ∑ _i : Fin vs.length, (right z-left z)*((cap:ℝ)/S) :=
        Finset.sum_le_sum fun i _ => hbound _ (List.get_mem ..)
      _ < _ := by
        have he : (vs.length:ℝ)*(cap:ℝ) < (S:ℝ) := by exact_mod_cast hbudget
        simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
        have hpos : 0 < right z-left z := sub_pos.mpr hL
        norm_num [S] at he ⊢
        nlinarith [mul_lt_mul_of_pos_right he hpos]
  obtain ⟨t,ht,hv'⟩ := simultaneous_of_integrals (left z) (right z) hL.le
    (fun i : Fin vs.length => (vs.get i:ℝ)) (fun _ => 1/19)
    (fun i => Nat.cast_pos.mpr (hcut.trans_le (hv _ (List.get_mem ..)))) hsum
  refine ⟨t,?_,?_⟩
  · simpa [Shift.lower,Shift.upper,left,right,z,riskWindow,hd] using ht
  · intro v h
    obtain ⟨i,rfl⟩ := List.mem_iff_get.mp h
    exact hv' i

theorem window_sound (w : Shift.Window) (fixed : List ℕ) (tags : List Bool)
    (cut start : ℕ) (vs : List ℕ) (hc : check w fixed tags cut = true)
    (ha : Tree.Admissible tags start vs) (hv : ∀ v ∈ vs, cut ≤ v) :
    Safe (fixed ++ vs) := by
  simp only [check, Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true] at hc
  obtain ⟨⟨⟨hd,hlr,hcut⟩,hf⟩,htail⟩ := hc
  have hzero : 0 ≤ Shift.lower w := by unfold Shift.lower; positivity
  have hAB : Shift.lower w ≤ Shift.upper w :=
    div_le_div_of_nonneg_right (Nat.cast_le.mpr hlr) (Nat.cast_nonneg _)
  by_cases h : tags = []
  · subst tags
    have hv' : vs = [] := ha
    subst vs
    exact ⟨Shift.lower w,hzero,fun v hv => Shift.fits_sound hd (hf v (by simpa using hv)) ⟨le_rfl,hAB⟩⟩
  have hn : tags.isEmpty = false := by simpa using h
  simp only [hn, Bool.false_or] at htail
  have pass : ∃ t ∈ Set.Icc (Shift.lower w) (Shift.upper w), ∀ v ∈ vs, 1/19 ≤ dist ((t*(v:ℝ):ℝ):UnitAddCircle) 0 := by
    simp only [Bool.or_eq_true] at htail
    rcases htail with hp | hr
    · exact LonelyRunnerDensity.fast_window
        (Shift.lower w) (Shift.upper w) cut vs hcut hv hAB
        (by simpa only [length_of_admissible ha] using Shift.plain_sound hd hcut hlr hp)
    · apply refined_window w cut vs _ hcut hv
      simpa only [length_of_admissible ha] using hr
  obtain ⟨t, ht, hall⟩ := pass
  exact ⟨t,hzero.trans ht.1,fun v hm => (List.mem_append.mp hm).elim
    (fun hf' => Shift.fits_sound hd (hf v hf') ht) (hall v)⟩


end LonelyRunnerCertificate.StationarySeven
end

section
namespace LonelyRunnerCertificate.StationarySeven

theorem stationary_seven (a b c d e f g : ℕ) (ha : 12 ≤ a)
    (hab : a < b) (hbc : b < c) (hcd : c < d) (hde : d < e) (hef : e < f) (hfg : f < g) :
    ∃ t : ℝ, 0 ≤ t ∧ ∀ v ∈ List.range' 1 11 ++ [a,b,c,d,e,f,g],
      1/19 ≤ dist ((t * (v : ℝ) : ℝ) : UnitAddCircle) 0 := by
  have hadm : Tree.Admissible (List.replicate 7 false) 12 [a,b,c,d,e,f,g] := by
    simp [List.replicate_succ, Tree.Admissible, Tree.minimum]; omega
  exact Tree.checkTree_sound entry check (fun _ _ => True) Safe
    (fun _ _ _ _ _ => trivial)
    (fun w fixed tags cut start vs _ => window_sound w fixed tags cut start vs)
    base 12 0 (List.replicate 7 false) trivial root_pass [a,b,c,d,e,f,g] hadm

end LonelyRunnerCertificate.StationarySeven
end

theorem OMA.solution : OMA.R_LonelyRunnerConjecture_lonely_runner_conjecture_R2_H3_R1_H1_R1.H3 := by
  intro a b c d e ha hab hbc hcd hde
  exact LonelyRunnerCertificate.StationarySeven.stationary_seven 12 13 a b c d e
    (by decide) (by decide) (by omega) hab hbc hcd hde
