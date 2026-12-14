import OMAReductions.R_Erdos114_erdos_114_R1_H2_R1_H4_R2_H4_R1_H1_R1_H4_R1_H1_R1_H2_R1
import Mathlib

/-! Zhang's checked collinear critical-value moment exclusion, adapted from the
kernel-checked sibling finite-degree argument. -/
namespace Erdos114FiniteMoments
open Complex Polynomial Finset Metric
open scoped ComplexConjugate
def criticalValues (G : ℂ[X]) : Set ℂ :=
  G.eval '' {z : ℂ | G.derivative.IsRoot z}
structure CollinearMomentRow where
  threshold : ℚ
  scale : ℚ
  radius : ℚ
  energy : ℚ
  denominator : ℕ
  coefficients : Array ℕ
  dilatedCoefficients : Array ℕ
  smallMoments : Array ℕ
  largeMoments : Array ℕ

namespace CollinearMomentRow

def entry (w : CollinearMomentRow) (a : Array ℕ) (j : ℕ) : ℚ :=
  (a[j]?.getD 0 : ℚ) / (w.denominator : ℚ)

def cap (w : CollinearMomentRow) (n : ℕ) (large : Bool) (j : ℕ) : ℚ :=
  if j=1 then (if large then (n:ℚ) else w.threshold)
  else w.entry (if large then w.dilatedCoefficients else w.coefficients) j

def moment (w : CollinearMomentRow) (large : Bool) (j : ℕ) : ℚ :=
  w.entry (if large then w.largeMoments else w.smallMoments) j

/-- Reversed coefficients of the monic derivative and amplitudes of
the polynomial after its derivative is subtracted at critical points. -/
def derivativeCap (w : CollinearMomentRow) (n : ℕ) (large : Bool) (j : ℕ) : ℚ :=
  ((n-j:ℕ):ℚ) / (n:ℚ) * w.cap n large (n-j)

def amplitude (w : CollinearMomentRow) (n : ℕ) (large : Bool) (j : ℕ) : ℚ :=
  (1-(j:ℚ)/(n:ℚ)) * w.cap n large j

def newtonMajorizes (w : CollinearMomentRow) (n : ℕ) (large : Bool) (N : ℕ) : Prop :=
  ∀ t : Fin N, let k := (t:ℕ)+1
    let D := w.derivativeCap n large
    let M := w.moment large
    (k:ℚ)*D k + (∑ j∈range (k-1), D (j+1)*M (k-(j+1))) ≤ M k

def valid (w : CollinearMomentRow) (n : ℕ) : Prop :=
  3≤n ∧ 0<w.denominator ∧ 0<w.threshold ∧ 0<w.scale ∧
  (n:ℚ)*w.scale^(n-1)≤w.threshold ∧ 0<w.radius ∧ 0≤w.energy ∧
  (∀ i : Fin (n-2), let j := (i:ℕ)+2
    w.cap n false j / w.scale^(n-j) ≤ w.cap n true j) ∧
  w.newtonMajorizes n false (2*n) ∧ w.newtonMajorizes n true n ∧
  (∑ i∈range (n-1), w.derivativeCap n true (n-1-i)*w.radius^i) < w.radius^(n-1) ∧
  (∑ j∈range (n-1-1), w.derivativeCap n true (n-1-(j+1))^2) ≤ w.energy^2 ∧
  ((∑ j∈Ico 1 n, ∑ k∈Ico 1 n,
    w.amplitude n false j * w.amplitude n false k * w.moment false (j+k)) +
    (∑ j∈Ico 1 n, w.amplitude n false j*w.moment false j)^2 / ((n:ℚ)-1) < 2) ∧
  (∑ j∈Ico 2 n, w.amplitude n true j *
    (w.moment true (j-1)+w.moment true (j+1)+
     w.energy*(1+(w.radius+1)^2*w.radius^(j-1)/4))) <
    ((n:ℚ)-1)*(((n:ℚ)-1)-w.moment true 2)

instance (w : CollinearMomentRow) (n : ℕ) (large : Bool) (N : ℕ) :
    Decidable (w.newtonMajorizes n large N) := by unfold newtonMajorizes; infer_instance

instance (w : CollinearMomentRow) (n : ℕ) : Decidable (w.valid n) := by
  unfold valid
  infer_instance

end CollinearMomentRow

def row13 : CollinearMomentRow :=
  ⟨12/25, 855279259029913/1125899906842624, 279219/200000, 168438938970621/100000000000000, 100000000000000,
    #[0, 0, 32392270574278, 185815512256, 54071152247, 112956844583, 787932642959, 3793060671516, 10249370618748, 19679776582070, 43703082695132, 66689645636801, 0],
    #[0, 0, 666425587447504, 2904025302858, 641936707805, 1018702320114, 5397988978001, 19739713584518, 40518784816484, 59100007414555, 99698265036086, 115569196962120, 0],
    #[0, 0, 112859400308433, 100853267757997, 118184064032551, 126388519300041, 128226506716478, 134456221626559, 139962501174205, 146274106227811, 152881876268903, 213892315134738, 210497313927816, 209805718631454, 233412146131836, 241185501251637, 258870499733000, 272555548314512, 288858125450538, 305582125858019, 323290980990851, 342021051004689, 364403178971818, 386666962202891, 409303342748959, 434623874673139, 460811359179081],
    #[0, 0, 195578641012819, 230072919314045, 354916583096258, 499651091494827, 667311898155034, 921136100718155, 1262253077282450, 1736576978423360, 2389320631215654, 4400534733658564, 5700968918878530, 7480166749113040]⟩
set_option maxHeartbeats 6000000 in
set_option maxRecDepth 60000 in
theorem checked13 : row13.valid 13 := by decide +kernel

def row14 : CollinearMomentRow :=
  ⟨3/10, 837750404499673/1125899906842624, 138961/100000, 75406991401889/50000000000000, 100000000000000,
    #[0, 0, 14164401734420, 81462721271, 13203774697, 18725715498, 126509337010, 905823577779, 3776191057712, 9249937231766, 20094288590689, 38698087267287, 62332770521022, 0],
    #[0, 0, 491835508483641, 2104725295406, 253833813853, 267858019733, 1346491684627, 7173640023106, 22251781227564, 40556873736125, 65556111196952, 93938778922283, 112586600112320, 0],
    #[0, 0, 106856178036038, 91216919987177, 114503467038602, 110957703119179, 117196178224992, 116714980317972, 120951459429726, 123239935766821, 126508783078766, 129503415483437, 156749153821947, 163534307321500, 154002590170034, 168582182337191, 169860162830597, 177854863688840, 182659793898581, 189242036670146, 195206409076292, 201822328337176, 208381031339854, 215280991212201, 222802137375698, 230675356860281, 238243290176491, 246381967999587, 254824106118811],
    #[0, 0, 193005600192549, 221427121745382, 373558983376865, 486500334294250, 690596338668626, 924320446767254, 1287336873425818, 1762859483259651, 2432047473668993, 3345936769073889, 5442856057030310, 7631601008336780, 9658728160261923]⟩
set_option maxHeartbeats 6000000 in
set_option maxRecDepth 60000 in
theorem checked14 : row14.valid 14 := by decide +kernel

def row15 : CollinearMomentRow :=
  ⟨877/2000, 874821936350759/1125899906842624, 1366543/1000000, 46561402564311/25000000000000, 100000000000000,
    #[0, 0, 38676585113738, 28237134917, 3262280271, 4531098235, 19020140464, 163238947166, 1089655915372, 5657316904425, 18987660897182, 27260121133487, 36041658870649, 57724023697137, 0],
    #[0, 0, 1027991833220356, 583152380637, 52348299085, 56494304256, 184261578762, 1228753405261, 6373092346961, 25709357252639, 67045874585648, 74790813317605, 76832528870325, 95612975474312, 0],
    #[0, 0, 100054974408371, 86499981289558, 130018011510861, 135415148109368, 130353652768763, 139258762453248, 145204162676279, 154367807220865, 161002391251304, 168868338184137, 177096805393490, 252781981408481, 235796328303002, 243029299112030, 261507015908778, 278560894849669, 297956493806502, 313632489099305, 333044165705622, 352999760657466, 374575915820855, 397047317287684, 420832616902924, 446059842202656, 476186588386607, 505029662596572, 535716819102893, 568957309830163, 604218729383652],
    #[0, 0, 165729157488808, 184398069288780, 356717153941392, 478154054167096, 592384815069710, 814485509340871, 1092999633017048, 1495470336945512, 2007398119718063, 2709751933870518, 3657397394312334, 6718737233626194, 8066008949931953, 10699424399412955]⟩
set_option maxHeartbeats 6000000 in
set_option maxRecDepth 60000 in
theorem checked15 : row15.valid 15 := by decide +kernel
noncomputable section

private def IsCentered (p : ℂ[X]) : Prop := p.coeff (p.natDegree - 1) = 0

private def IsCriticalPoint (p : ℂ[X]) (ζ : ℂ) : Prop := p.derivative.eval ζ = 0

private def monicIteratedDerivative (F : ℂ[X]) (k : ℕ) : ℂ[X] :=
  C (F.natDegree.descFactorial k : ℂ)⁻¹ * derivative^[k] F

private def affineNormalizedPolynomial (p : ℂ[X]) (a b : ℂ) : ℂ[X] :=
  C (a ^ p.natDegree)⁻¹ * p.comp (C a * X + C b)

private theorem isCentered_iff_sum_roots (p : ℂ[X]) (hp : p.Monic) (hn : 0 < p.natDegree) :
    IsCentered p ↔ p.roots.sum = 0 := by
  rw [IsCentered, ← nextCoeff_of_natDegree_pos hn,
    (IsAlgClosed.splits p).nextCoeff_eq_neg_sum_roots_of_monic hp, neg_eq_zero]

private theorem iterated_derivative_top_coeff (F : ℂ[X]) (hF : F.Monic)
    (k : ℕ) (hk : k ≤ F.natDegree) :
    (derivative^[k] F).coeff (F.natDegree - k) = (F.natDegree.descFactorial k : ℂ) := by
  rw [coeff_iterate_derivative, Nat.sub_add_cancel hk, hF.coeff_natDegree,
    nsmul_eq_mul, mul_one]

private theorem monicIteratedDerivative_natDegree (F : ℂ[X]) (hF : F.Monic)
    (k : ℕ) (hk : k ≤ F.natDegree) :
    (monicIteratedDerivative F k).natDegree = F.natDegree - k := by
  have hc : (F.natDegree.descFactorial k : ℂ) ≠ 0 := by
    exact_mod_cast (Nat.descFactorial_pos.mpr hk).ne'
  rw [monicIteratedDerivative, natDegree_C_mul (inv_ne_zero hc)]
  apply natDegree_eq_of_le_of_coeff_ne_zero (natDegree_iterate_derivative F k)
  rw [iterated_derivative_top_coeff F hF k hk]
  exact hc

private theorem monicIteratedDerivative_monic (F : ℂ[X]) (hF : F.Monic)
    (k : ℕ) (hk : k ≤ F.natDegree) : (monicIteratedDerivative F k).Monic := by
  have hc : (F.natDegree.descFactorial k : ℂ) ≠ 0 := by
    exact_mod_cast (Nat.descFactorial_pos.mpr hk).ne'
  change (monicIteratedDerivative F k).leadingCoeff = 1
  rw [← coeff_natDegree, monicIteratedDerivative_natDegree F hF k hk,
    monicIteratedDerivative, coeff_C_mul, iterated_derivative_top_coeff F hF k hk,
    inv_mul_cancel₀ hc]

private theorem monicIteratedDerivative_centered (F : ℂ[X]) (hF : F.Monic)
    (hcenter : IsCentered F) (k : ℕ) (hk : k < F.natDegree) :
    IsCentered (monicIteratedDerivative F k) := by
  change (monicIteratedDerivative F k).coeff ((monicIteratedDerivative F k).natDegree - 1) = 0
  rw [monicIteratedDerivative_natDegree F hF k hk.le,
    monicIteratedDerivative, coeff_C_mul, coeff_iterate_derivative,
    show F.natDegree - k - 1 + k = F.natDegree - 1 by omega]
  change F.coeff (F.natDegree - 1) = 0 at hcenter
  rw [hcenter, smul_zero, mul_zero]

private theorem exists_root_enumeration (P : ℂ[X]) :
    ∃ ξ : Fin P.natDegree → ℂ, (List.ofFn ξ : Multiset ℂ) = P.roots := by
  let L := P.roots.toList
  have hl : L.length = P.natDegree := by
    simp only [L, Multiset.length_toList, ← (IsAlgClosed.splits P).natDegree_eq_card_roots]
  let ξ : Fin P.natDegree → ℂ := fun i => L.get (Fin.cast hl.symm i)
  refine ⟨ξ, ?_⟩
  have he : List.ofFn ξ = L := by
    apply List.ext_getElem
    · simp [hl]
    · intro i hi hj
      simp [ξ, List.get_eq_getElem]
  rw [he]
  exact Multiset.coe_toList _

private theorem root_enumeration_eval_eq_zero (P : ℂ[X]) {m : ℕ} (ξ : Fin m → ℂ)
    (hξ : (List.ofFn ξ : Multiset ℂ) = P.roots) (j : Fin m) : P.eval (ξ j) = 0 := by
  apply Polynomial.isRoot_of_mem_roots
  rw [← hξ]
  simp only [Multiset.mem_coe, List.mem_ofFn]
  exact ⟨j, rfl⟩

private theorem criticalValues_finite (p : ℂ[X]) (hn : 0 < p.natDegree) :
    (criticalValues p).Finite := by
  have hd : p.derivative ≠ 0 := derivative_ne_zero.mpr hn.ne'
  have hsub : {ζ : ℂ | p.derivative.IsRoot ζ} ⊆ (p.derivative.roots.toFinset : Set ℂ) := by
    intro ζ hζ
    simp only [Finset.mem_coe, Multiset.mem_toFinset, Polynomial.mem_roots hd]
    exact hζ
  exact ((p.derivative.roots.toFinset.finite_toSet).subset hsub).image p.eval

private theorem affineNormalizedPolynomial_natDegree (p : ℂ[X]) (a b : ℂ) (ha : a ≠ 0) :
    (affineNormalizedPolynomial p a b).natDegree = p.natDegree := by
  simp [affineNormalizedPolynomial, natDegree_C_mul (inv_ne_zero (pow_ne_zero _ ha)),
    natDegree_comp, natDegree_C_mul_X a ha]

private theorem affineNormalizedPolynomial_monic (p : ℂ[X]) (hp : p.Monic)
    (a b : ℂ) (ha : a ≠ 0) : (affineNormalizedPolynomial p a b).Monic := by
  have hl : (C a * X + C b : ℂ[X]).leadingCoeff = a := by
    rw [add_comm, leadingCoeff_add_of_degree_lt
      (degree_C_le.trans_lt (by rw [degree_C_mul_X ha]; norm_num)), leadingCoeff_C_mul_X]
  apply monic_C_mul_of_mul_leadingCoeff_eq_one
  rw [leadingCoeff_comp (by simp [natDegree_C_mul_X a ha]), hp.leadingCoeff, hl,
    one_mul, inv_mul_cancel₀ (pow_ne_zero _ ha)]

private theorem affineNormalizedPolynomial_centered_zero (p : ℂ[X]) (hc : IsCentered p)
    (a : ℂ) (ha : a ≠ 0) : IsCentered (affineNormalizedPolynomial p a 0) := by
  change (affineNormalizedPolynomial p a 0).coeff
    ((affineNormalizedPolynomial p a 0).natDegree - 1) = 0
  rw [affineNormalizedPolynomial_natDegree p a 0 ha]
  simp only [affineNormalizedPolynomial, map_zero, add_zero, coeff_C_mul, comp_C_mul_X_coeff]
  change p.coeff (p.natDegree - 1) = 0 at hc
  rw [hc, zero_mul, mul_zero]

private theorem criticalValues_affineNormalizedPolynomial (p : ℂ[X]) (a b : ℂ) (ha : a ≠ 0) :
    criticalValues (affineNormalizedPolynomial p a b) =
      (fun v : ℂ => (a ^ p.natDegree)⁻¹ * v) '' criticalValues p := by
  have hdev (z : ℂ) : (affineNormalizedPolynomial p a b).derivative.eval z =
      (a ^ p.natDegree)⁻¹ * a * p.derivative.eval (a * z + b) := by
    simp [affineNormalizedPolynomial, derivative_comp, eval_comp]
    ring
  have hcrit (z : ℂ) : (affineNormalizedPolynomial p a b).derivative.IsRoot z ↔
      p.derivative.IsRoot (a * z + b) := by
    simp only [IsRoot.def, hdev, mul_eq_zero, inv_eq_zero, pow_ne_zero _ ha, ha, false_or]
  ext y
  constructor
  · rintro ⟨z, hz, rfl⟩
    refine ⟨p.eval (a * z + b), ⟨a * z + b, (hcrit z).mp hz, rfl⟩, ?_⟩
    simp [affineNormalizedPolynomial, eval_comp]
  · rintro ⟨v, ⟨z₀, hz₀, rfl⟩, rfl⟩
    refine ⟨a⁻¹ * (z₀ - b), ?_, ?_⟩
    · change (affineNormalizedPolynomial p a b).derivative.IsRoot _
      rw [hcrit]
      have harg : a * (a⁻¹ * (z₀ - b)) + b = z₀ := by field_simp [ha]; ring
      rwa [harg]
    · simp only [affineNormalizedPolynomial, eval_mul, eval_C, eval_comp, eval_add, eval_X]
      have harg : a * (a⁻¹ * (z₀ - b)) + b = z₀ := by field_simp [ha]; ring
      rw [harg]

/-! ### Reflected root product (Goncalves inequality) -/

private def reflectedRootFactor (ξ : ℂ) : ℂ[X] :=
  if 1 < ‖ξ‖ then 1 - C (conj ξ) * X else X - C ξ

private theorem reflectedRootFactor_degree (ξ : ℂ) : (reflectedRootFactor ξ).natDegree ≤ 1 := by
  unfold reflectedRootFactor
  split
  · exact (natDegree_sub_le _ _).trans
      (max_le (by simp) (by simpa using natDegree_C_mul_le (conj ξ) (X : ℂ[X])))
  · simp

private theorem reflectedRootFactor_endpoints (ξ : ℂ) :
    ‖(reflectedRootFactor ξ).coeff 0‖ = min 1 ‖ξ‖ ∧
    ‖(reflectedRootFactor ξ).coeff 1‖ = max 1 ‖ξ‖ := by
  by_cases h : 1 < ‖ξ‖
  · simp [reflectedRootFactor, h, min_eq_left h.le, max_eq_right h.le, coeff_sub, coeff_one]
  · have h' := le_of_not_gt h
    simp [reflectedRootFactor, h, min_eq_right h', max_eq_left h', coeff_sub]

private theorem reflectedRootFactor_on_circle (ξ z : ℂ) (hz : ‖z‖ = 1) :
    ‖(reflectedRootFactor ξ).eval z‖ = ‖z - ξ‖ := by
  unfold reflectedRootFactor
  split
  · simp only [eval_sub, eval_one, eval_mul, eval_C, eval_X]
    have h := Complex.mul_conj' z
    rw [hz] at h
    have he : 1 - conj ξ * z = z * conj (z - ξ) := by
      rw [map_sub, mul_sub, h]
      push_cast
      ring
    rw [he, norm_mul, hz, one_mul, norm_conj]
  · simp

private theorem square_sum_on_range (P : ℂ[X]) (m : ℕ) (hm : P.natDegree ≤ m) :
    (∑ j ∈ range (m + 1), ‖P.coeff j‖ ^ 2) = Real.circleAverage (fun z => ‖P.eval z‖ ^ 2) 0 1 := by
  have he := P.sum_over_range' (f := fun _ c => ‖c‖ ^ 2) (by simp) (m + 1) (by omega)
  change (∑ j ∈ P.support, ‖P.coeff j‖ ^ 2) = _ at he
  exact he.symm.trans P.sum_sq_norm_coeff_eq_circleAverage

private theorem square_sum_endpoints (m : ℕ) (hm : 0 < m) (f : ℕ → ℝ) :
    (∑ j ∈ range (m + 1), f j) = f 0 + (∑ j ∈ range (m - 1), f (j + 1)) + f m := by
  rw [sum_range_succ]
  congr 1
  conv_lhs => rw [show m = (m - 1) + 1 by omega, sum_range_succ']
  exact add_comm _ _

private theorem goncalves_root_product (P : ℂ[X]) {m : ℕ} (hm : 0 < m)
    (hmonic : P.Monic) (hdeg : P.natDegree = m) (hconst : ‖P.coeff 0‖ = 1)
    (ξ : Fin m → ℂ) (hξ : (List.ofFn ξ : Multiset ℂ) = P.roots) :
    let J := ∏ i, max 1 ‖ξ i‖
    J ^ 2 + (J⁻¹) ^ 2 ≤ 2 + ∑ j ∈ range (m - 1), ‖P.coeff (j + 1)‖ ^ 2 := by
  classical
  let J := ∏ i, max 1 ‖ξ i‖
  let Q := ∏ i, reflectedRootFactor (ξ i)
  change J ^ 2 + (J⁻¹) ^ 2 ≤ _
  have hfac := (IsAlgClosed.splits P).coeff_zero_eq_prod_roots_of_monic hmonic
  rw [← hξ] at hfac
  have hprod : (∏ i, ‖ξ i‖) = 1 := by
    rw [hfac] at hconst
    simpa only [norm_mul, norm_pow, norm_neg, norm_one, one_pow, one_mul,
      Multiset.prod_coe, List.prod_ofFn, norm_prod] using hconst
  have hj : 0 < J := prod_pos fun i _ => lt_of_lt_of_le zero_lt_one (le_max_left _ _)
  have hmin : (∏ i, min 1 ‖ξ i‖) = J⁻¹ := by
    have he : (∏ i, min 1 ‖ξ i‖) * J = 1 := by
      dsimp [J]
      rw [← prod_mul_distrib]
      refine Eq.trans ?_ hprod
      apply prod_congr rfl
      intro i _
      rcases le_total 1 ‖ξ i‖ with h | h
      · rw [min_eq_left h, max_eq_right h, one_mul]
      · rw [min_eq_right h, max_eq_left h, mul_one]
    apply (mul_right_cancel₀ hj.ne')
    simpa [hj.ne'] using he
  have hQ0 : ‖Q.coeff 0‖ = J⁻¹ := by
    change ‖(∏ i, reflectedRootFactor (ξ i)).coeff 0‖ = _
    rw [coeff_zero_prod, norm_prod, ← hmin]
    exact prod_congr rfl fun i _ => (reflectedRootFactor_endpoints (ξ i)).1
  have hQm : ‖Q.coeff m‖ = J := by
    have he := coeff_prod_of_natDegree_le (s := univ) (fun i => reflectedRootFactor (ξ i)) 1
      (fun i _ => reflectedRootFactor_degree (ξ i))
    simp only [card_univ, Fintype.card_fin, mul_one] at he
    change ‖(∏ i, reflectedRootFactor (ξ i)).coeff m‖ = _
    rw [he, norm_prod]
    exact prod_congr rfl fun i _ => (reflectedRootFactor_endpoints (ξ i)).2
  have hQdeg : Q.natDegree ≤ m := by
    apply (natDegree_prod_le (s := univ) (fun i => reflectedRootFactor (ξ i))).trans
    exact (sum_le_sum (fun i _ => reflectedRootFactor_degree (ξ i))).trans_eq (by simp)
  have he : (∑ j ∈ range (m + 1), ‖Q.coeff j‖ ^ 2) = ∑ j ∈ range (m + 1), ‖P.coeff j‖ ^ 2 := by
    rw [square_sum_on_range _ _ hQdeg, square_sum_on_range _ _ hdeg.le]
    apply Real.circleAverage_congr_sphere
    intro z hz
    have hz' : ‖z‖ = 1 := by simpa using (mem_sphere_zero_iff_norm.mp hz)
    have hEval := (IsAlgClosed.splits P).eval_eq_prod_roots_of_monic hmonic z
    rw [← hξ] at hEval
    change ‖(∏ i, reflectedRootFactor (ξ i)).eval z‖ ^ 2 = ‖P.eval z‖ ^ 2
    simp only [eval_prod, hEval, Multiset.map_coe, List.map_ofFn, Multiset.prod_coe, List.prod_ofFn,
      Function.comp_apply, norm_prod, reflectedRootFactor_on_circle _ _ hz']
  have hpTop : ‖P.coeff m‖ = 1 := by
    rw [← hdeg, coeff_natDegree, hmonic.leadingCoeff, norm_one]
  rw [square_sum_endpoints m hm, square_sum_endpoints m hm, hQ0, hQm, hconst, hpTop] at he
  have hnon : 0 ≤ ∑ j ∈ range (m - 1), ‖Q.coeff (j + 1)‖ ^ 2 := sum_nonneg fun _ _ => sq_nonneg _
  linarith only [he, hnon]

/-! ### Mixed moments and Newton power sum bounds -/

private theorem collinear_bilinear_norm_eq {m : ℕ} (ζ w : Fin m → ℂ)
    (hcent : ∑ i, ζ i = 0) (a b : ℂ) (x : Fin m → ℝ)
    (hw : ∀ i, w i = a + b * (x i : ℂ)) :
    ‖∑ i, conj (ζ i) * w i‖ = ‖∑ i, ζ i * w i‖ := by
  have hsum (y : Fin m → ℂ) :
      (∑ i, y i * w i) = a * (∑ i, y i) + b * (∑ i, y i * (x i : ℂ)) := by
    rw [mul_sum, mul_sum, ← sum_add_distrib]
    apply sum_congr rfl
    intro i _
    rw [hw]
    ring
  have hconj : (∑ i, conj (ζ i)) = 0 := by rw [← map_sum, hcent, map_zero]
  have hcx : (∑ i, conj (ζ i) * (x i : ℂ)) = conj (∑ i, ζ i * (x i : ℂ)) := by
    simp only [map_sum, map_mul, conj_ofReal]
  rw [hsum, hsum, hconj, hcent, hcx]
  simp only [mul_zero, zero_add, norm_mul, norm_conj]

private theorem weighted_value_expansion {m : ℕ} (ζ w y : Fin m → ℂ)
    (a : ℂ) (s : Finset ℕ) (b : ℕ → ℂ)
    (hw : ∀ i, w i = a * ζ i + ∑ j ∈ s, b j * ζ i ^ j) :
    (∑ i, y i * w i) = a * (∑ i, y i * ζ i) +
      ∑ j ∈ s, b j * ∑ i, y i * ζ i ^ j := by
  simp only [hw, mul_add, Finset.mul_sum, sum_add_distrib]
  congr 1
  · exact sum_congr rfl fun _ _ => by ring
  · rw [sum_comm]
    exact sum_congr rfl fun _ _ => sum_congr rfl fun _ _ => by ring

private theorem collinear_linear_coefficient_bound {m : ℕ} (ζ w : Fin m → ℂ)
    (hcent : ∑ i, ζ i = 0) (w₀ u : ℂ) (x : Fin m → ℝ)
    (hline : ∀ i, w i = w₀ + u * (x i : ℂ))
    (a : ℂ) (s : Finset ℕ) (b : ℕ → ℂ)
    (hw : ∀ i, w i = a * ζ i + ∑ j ∈ s, b j * ζ i ^ j) :
    ‖a‖ * ((∑ i, ‖ζ i‖ ^ 2) - ‖∑ i, ζ i ^ 2‖) ≤
      ∑ j ∈ s, ‖b j‖ * (‖∑ i, conj (ζ i) * ζ i ^ j‖ + ‖∑ i, ζ i ^ (j + 1)‖) := by
  let y : ℕ → ℂ := fun j => ∑ i, conj (ζ i) * ζ i ^ j
  let z : ℕ → ℂ := fun j => ∑ i, ζ i ^ (j + 1)
  let U : ℂ := ∑ i, conj (ζ i) * w i
  let V : ℂ := ∑ i, ζ i * w i
  have hUV : ‖U‖ = ‖V‖ := collinear_bilinear_norm_eq ζ w hcent w₀ u x hline
  have hy : (∑ i, conj (ζ i) * ζ i) = ((∑ i, ‖ζ i‖ ^ 2 : ℝ) : ℂ) := by
    simp only [Complex.conj_mul', Complex.ofReal_sum, Complex.ofReal_pow]
  have hU : U = a * ((∑ i, ‖ζ i‖ ^ 2 : ℝ) : ℂ) + ∑ j ∈ s, b j * y j := by
    simpa only [U, y, hy] using weighted_value_expansion ζ w (fun i => conj (ζ i)) a s b hw
  have hV : V = a * (∑ i, ζ i ^ 2) + ∑ j ∈ s, b j * z j := by
    simpa only [V, z, pow_succ', pow_zero, mul_one] using weighted_value_expansion ζ w ζ a s b hw
  have hEn : 0 ≤ ∑ i, ‖ζ i‖ ^ 2 := sum_nonneg fun _ _ => sq_nonneg _
  have major (f : ℕ → ℂ) :
      ‖∑ j ∈ s, b j * f j‖ ≤ ∑ j ∈ s, ‖b j‖ * ‖f j‖ := by
    simpa only [norm_mul] using norm_sum_le s (fun j => b j * f j)
  have ha : ‖a‖ * (∑ i, ‖ζ i‖ ^ 2) ≤ ‖U‖ + ∑ j ∈ s, ‖b j‖ * ‖y j‖ := by
    have he : a * ((∑ i, ‖ζ i‖ ^ 2 : ℝ) : ℂ) = U - ∑ j ∈ s, b j * y j := by
      rw [hU, add_sub_cancel_right]
    have hh := (norm_sub_le U (∑ j ∈ s, b j * y j)).trans (add_le_add le_rfl (major y))
    rwa [← he, norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg hEn] at hh
  have hb : ‖V‖ ≤ ‖a‖ * ‖∑ i, ζ i ^ 2‖ + ∑ j ∈ s, ‖b j‖ * ‖z j‖ := by
    rw [hV, ← norm_mul]
    exact (norm_add_le _ _).trans (add_le_add le_rfl (major z))
  change _ ≤ ∑ j ∈ s, ‖b j‖ * (‖y j‖ + ‖z j‖)
  simp only [mul_add, sum_add_distrib, mul_sub]
  linarith only [ha, hUV, hb]

private theorem norm_product_of_monic_roots (P : ℂ[X]) (hp : P.Monic) {m : ℕ}
    (ξ : Fin m → ℂ) (hξ : (List.ofFn ξ : Multiset ℂ) = P.roots) :
    (∏ i, ‖ξ i‖) = ‖P.coeff 0‖ := by
  rw [(IsAlgClosed.splits P).coeff_zero_eq_prod_roots_of_monic hp, ← hξ]
  simp only [norm_mul, norm_pow, norm_neg, norm_one, one_pow, one_mul, Multiset.prod_coe,
    List.prod_ofFn, norm_prod]

private theorem radius_pos_of_prod_one {m : ℕ} (ξ : Fin m → ℂ) (hprod : (∏ i, ‖ξ i‖) = 1)
    (i : Fin m) : 0 < ‖ξ i‖ := by
  apply lt_of_le_of_ne (norm_nonneg _)
  intro he
  have hz : (∏ j, ‖ξ j‖) = 0 := prod_eq_zero (mem_univ i) he.symm
  linarith only [hz, hprod]

private theorem root_square_sum_of_unit_product {m : ℕ} (ξ : Fin m → ℂ) (hprod : (∏ i, ‖ξ i‖) = 1) :
    (m : ℝ) ≤ ∑ i, ‖ξ i‖ ^ 2 := by
  have hsum : ∑ i, Real.log ‖ξ i‖ = 0 := by
    rw [← Real.log_prod (fun i _ => (radius_pos_of_prod_one ξ hprod i).ne'), hprod, Real.log_one]
  have hbound (i : Fin m) : 2 * Real.log ‖ξ i‖ ≤ ‖ξ i‖ ^ 2 - 1 := by
    have h := Real.log_le_sub_one_of_pos (pow_pos (radius_pos_of_prod_one ξ hprod i) 2)
    simpa only [Real.log_pow, Nat.cast_ofNat] using h
  have h := sum_le_sum (s := univ) fun i _ => hbound i
  simpa [← mul_sum, hsum, sum_sub_distrib] using h

private theorem log_ge_symmetric_quotient (s : ℝ) (hs : 1 ≤ s) :
    2 * (s - 1) / (s + 1) ≤ Real.log s := by
  have hd : 0 < s + 1 := by linarith
  let t := (s - 1) / (s + 1)
  have ht : 0 ≤ t := div_nonneg (sub_nonneg.mpr hs) hd.le
  have ht' : t < 1 := (div_lt_one hd).mpr (by linarith)
  have he : (1 + t) / (1 - t) = s := by
    apply (div_eq_iff (by linarith only [ht'] : 1 - t ≠ 0)).mpr
    dsimp [t]
    field_simp
    ring
  have h := Real.sum_range_le_log_div ht ht' 1
  simp only [sum_range_one, mul_zero, zero_add, pow_one, Nat.cast_zero, div_one, he] at h
  calc
    2 * (s - 1) / (s + 1) = 2 * t := by dsimp [t]; ring
    _ ≤ _ := by linarith only [h]

private theorem mixed_term_bound (z : ℂ) (r : ℝ) (k : ℕ) (hs : 0 < ‖z‖) (hr : ‖z‖ ≤ r) :
    ‖conj z * z ^ (k + 1) - z ^ k‖ ≤
      (-2) * Real.log (min 1 ‖z‖) + (r ^ k * (r + 1) ^ 2 / 2) * Real.log (max 1 ‖z‖) := by
  have he : conj z * z ^ (k + 1) - z ^ k = ((‖z‖ ^ 2 - 1 : ℝ) : ℂ) * z ^ k := by
    rw [pow_succ', ← mul_assoc, Complex.conj_mul']
    push_cast
    ring
  rw [he, norm_mul, Complex.norm_real, Real.norm_eq_abs, norm_pow]
  rcases le_total ‖z‖ 1 with h | h
  · have hs2 : ‖z‖ ^ 2 ≤ 1 := by simpa using pow_le_pow_left₀ hs.le h 2
    rw [min_eq_right h, max_eq_left h, Real.log_one, mul_zero, add_zero,
      abs_of_nonpos (sub_nonpos.mpr hs2)]
    have hlog := Real.log_le_sub_one_of_pos (pow_pos hs 2)
    rw [Real.log_pow] at hlog
    have hpow : ‖z‖ ^ k ≤ 1 := by simpa using pow_le_pow_left₀ hs.le h k
    calc
      _ ≤ -(‖z‖ ^ 2 - 1) * 1 := mul_le_mul_of_nonneg_left hpow (by linarith only [hs2])
      _ ≤ _ := by norm_num at hlog ⊢; linarith only [hlog]
  · have hs2 : 1 ≤ ‖z‖ ^ 2 := by simpa using pow_le_pow_left₀ zero_le_one h 2
    rw [min_eq_left h, max_eq_right h, Real.log_one, mul_zero, zero_add,
      abs_of_nonneg (sub_nonneg.mpr hs2)]
    have hsplus : 0 < ‖z‖ + 1 := by positivity
    have he := (div_le_iff₀ hsplus).mp (log_ge_symmetric_quotient ‖z‖ h)
    have hh := mul_le_mul_of_nonneg_right he hsplus.le
    have h1 : ‖z‖ ^ 2 - 1 ≤ (‖z‖ + 1) ^ 2 / 2 * Real.log ‖z‖ := by linarith only [hh]
    have h2 : 0 ≤ Real.log ‖z‖ := Real.log_nonneg h
    have h3 := mul_le_mul_of_nonneg_right
      (pow_le_pow_left₀ hsplus.le (by linarith only [hr] : ‖z‖ + 1 ≤ r + 1) 2) h2
    have h4 : ‖z‖ ^ 2 - 1 ≤ (r + 1) ^ 2 / 2 * Real.log ‖z‖ := by linarith only [h1, h3]
    calc
      _ ≤ ((r + 1) ^ 2 / 2 * Real.log ‖z‖) * r ^ k := mul_le_mul h4 (pow_le_pow_left₀ hs.le hr k)
        (pow_nonneg hs.le k) (by positivity)
      _ = _ := by ring

private theorem mixed_moment_of_root_log {m : ℕ} (ξ : Fin m → ℂ) (hprod : (∏ i, ‖ξ i‖) = 1)
    (r B : ℝ) (hr : ∀ i, ‖ξ i‖ ≤ r) (hr₀ : 0 ≤ r)
    (hlog : 2 * Real.log (∏ i, max 1 ‖ξ i‖) ≤ B) (k : ℕ) :
    ‖∑ i, conj (ξ i) * (ξ i) ^ (k + 1)‖ ≤
      ‖∑ i, (ξ i) ^ k‖ + B * (1 + (r + 1) ^ 2 * r ^ k / 4) := by
  let J := ∏ i, max 1 ‖ξ i‖
  let A := r ^ k * (r + 1) ^ 2 / 2
  have hup : (∑ i, Real.log (max 1 ‖ξ i‖)) = Real.log J :=
    (Real.log_prod (fun i _ => (lt_of_lt_of_le zero_lt_one (le_max_left 1 ‖ξ i‖)).ne')).symm
  have hsum : ∑ i, Real.log ‖ξ i‖ = 0 := by
    rw [← Real.log_prod (fun i _ => (radius_pos_of_prod_one ξ hprod i).ne'), hprod, Real.log_one]
  have hsplit (i : Fin m) : Real.log ‖ξ i‖ =
      Real.log (min 1 ‖ξ i‖) + Real.log (max 1 ‖ξ i‖) := by
    rcases le_total 1 ‖ξ i‖ with h | h
    · simp [min_eq_left h, max_eq_right h]
    · simp [min_eq_right h, max_eq_left h]
  have hlow : (∑ i, Real.log (min 1 ‖ξ i‖)) = -Real.log J := by
    simp_rw [hsplit] at hsum
    rw [sum_add_distrib, hup] at hsum
    linarith only [hsum]
  have hdiff := (norm_sum_le univ (fun i => conj (ξ i) * ξ i ^ (k + 1) - ξ i ^ k)).trans
    (sum_le_sum (fun i _ => mixed_term_bound (ξ i) r k (radius_pos_of_prod_one ξ hprod i) (hr i)))
  change _ ≤ ∑ i, ((-2) * Real.log (min 1 ‖ξ i‖) + A * Real.log (max 1 ‖ξ i‖)) at hdiff
  rw [sum_sub_distrib, sum_add_distrib, ← mul_sum, ← mul_sum, hlow, hup] at hdiff
  have hA : 0 ≤ 1 + (r + 1) ^ 2 * r ^ k / 4 := by positivity
  change 2 * Real.log J ≤ B at hlog
  have hbound := mul_le_mul_of_nonneg_right hlog hA
  have htri := norm_sub_norm_le (∑ i, conj (ξ i) * ξ i ^ (k + 1)) (∑ i, ξ i ^ k)
  dsimp only [A] at hdiff
  linarith only [htri, hdiff, hbound]

private theorem root_log_of_coefficient_energy (P : ℂ[X]) {m : ℕ} (hm : 0 < m)
    (hp : P.Monic) (hd : P.natDegree = m) (hc : ‖P.coeff 0‖ = 1)
    (ξ : Fin m → ℂ) (hξ : (List.ofFn ξ : Multiset ℂ) = P.roots) (B : ℝ) (hB : 0 ≤ B)
    (henergy : (∑ j ∈ range (m - 1), ‖P.coeff (j + 1)‖ ^ 2) ≤ B ^ 2) :
    2 * Real.log (∏ i, max 1 ‖ξ i‖) ≤ B := by
  let J := ∏ i, max 1 ‖ξ i‖
  have hj : 1 ≤ J := Finset.one_le_prod fun i _ => le_max_left _ _
  have hj₀ := zero_lt_one.trans_le hj
  have h := goncalves_root_product P hm hp hd hc ξ hξ
  change J ^ 2 + (J⁻¹) ^ 2 ≤ _ at h
  have hmul := mul_inv_cancel₀ hj₀.ne'
  have hsq : (J - J⁻¹) ^ 2 ≤ B ^ 2 := by nlinarith only [h, henergy, hmul]
  have habs := sq_le_sq.mp hsq
  rw [abs_of_nonneg hB] at habs
  have hx := Real.self_le_sinh_iff.mpr (Real.log_nonneg hj)
  rw [Real.sinh_eq, Real.exp_log hj₀, Real.exp_neg, Real.exp_log hj₀] at hx
  change 2 * Real.log J ≤ B
  linarith only [hx, le_abs_self (J - J⁻¹), habs]

private theorem monic_root_power_majorant (P : ℂ[X]) (hp : P.Monic) {m : ℕ}
    (hd : P.natDegree = m) (ξ : Fin m → ℂ) (hξ : (List.ofFn ξ : Multiset ℂ) = P.roots)
    (D M : ℕ → ℝ) (L : ℕ) (hD₀ : ∀ j, 0 ≤ D j)
    (hD : ∀ j, 0 < j → j ≤ m → ‖P.coeff (m - j)‖ ≤ D j)
    (hrec : ∀ k, 0 < k → k ≤ L →
      (k : ℝ) * D k + (∑ j ∈ range (k - 1), D (j + 1) * M (k - (j + 1))) ≤ M k) :
    ∀ k, 0 < k → k ≤ L → ‖∑ i, ξ i ^ k‖ ≤ M k := by
  classical
  have hE (j : ℕ) (hj : 0 < j) : ‖P.roots.esymm j‖ ≤ D j := by
    by_cases hjm : j ≤ m
    · have hh := hD j hj hjm
      rw [← hd] at hjm hh
      rw [Polynomial.coeff_eq_esymm_roots_of_splits (IsAlgClosed.splits P) (Nat.sub_le _ _),
        Nat.sub_sub_self hjm, hp.leadingCoeff, one_mul, norm_mul, norm_pow, norm_neg, norm_one,
        one_pow, one_mul] at hh
      exact hh
    · have hc := (IsAlgClosed.splits P).natDegree_eq_card_roots
      rw [Multiset.esymm, Multiset.powersetCard_eq_empty j (by omega : P.roots.card < j)]
      simp
      exact hD₀ j
  intro k
  induction k using Nat.strong_induction_on with
  | h k ih =>
    intro hk hL
    have hn := congrArg (fun q => (MvPolynomial.aeval ξ) q)
      (MvPolynomial.psum_eq_mul_esymm_sub_sum (Fin m) ℂ k hk)
    simp only [MvPolynomial.psum, map_mul, map_sum, map_natCast, map_pow, map_neg, map_one, map_sub,
      MvPolynomial.aeval_esymm_eq_multiset_esymm, Fin.univ_val_map, hξ, MvPolynomial.aeval_X] at hn
    apply le_trans _ (hrec k hk hL)
    rw [hn]
    apply (norm_sub_le _ _).trans
    refine add_le_add ?_ ?_
    · simp only [norm_mul, norm_pow, norm_neg, norm_one, one_pow, one_mul, Complex.norm_natCast]
      exact mul_le_mul_of_nonneg_left (hE k hk) (by positivity)
    · apply (norm_sum_le _ _).trans
      simp only [norm_mul, norm_pow, norm_neg, norm_one, one_pow, one_mul, Finset.sum_filter,
        Nat.sum_antidiagonal_eq_sum_range_succ_mk, sum_range_succ, Set.mem_Ioo, lt_irrefl,
        and_false, ite_false, add_zero]
      conv_lhs => rw [show k = (k - 1) + 1 by omega, sum_range_succ']
      simp only [lt_irrefl, false_and, ite_false, add_zero]
      apply sum_le_sum
      intro j hj
      have hjk : j + 1 < k := by have := mem_range.mp hj; omega
      have hjp : 0 < j + 1 := by omega
      have htid : k - 1 + 1 = k := by omega
      simp only [htid, hjp, hjk, and_self, ite_true]
      exact mul_le_mul (hE (j + 1) hjp) (ih _ (by omega) (by omega) (by omega))
        (norm_nonneg _) (hD₀ _)

private theorem collinear_root_gram_bound (P : ℂ[X]) {m : ℕ} (hm : 0 < m)
    (hp : P.Monic) (hd : P.natDegree = m) (hc : ‖P.coeff 0‖ = 1)
    (ξ w : Fin m → ℂ) (hξ : (List.ofFn ξ : Multiset ℂ) = P.roots)
    (hcent : ∑ i, ξ i = 0)
    (w₀ u : ℂ) (x : Fin m → ℝ) (hline : ∀ i, w i = w₀ + u * (x i : ℂ))
    (a : ℂ) (s : Finset ℕ) (b : ℕ → ℂ)
    (hw : ∀ i, w i = a * ξ i + ∑ j ∈ s, b j * ξ i ^ j)
    (r B : ℝ) (hr₀ : 0 ≤ r) (hr : ∀ i, ‖ξ i‖ ≤ r) (hB : 0 ≤ B)
    (henergy : (∑ j ∈ range (m - 1), ‖P.coeff (j + 1)‖ ^ 2) ≤ B ^ 2)
    (D M A : ℕ → ℝ) (L : ℕ) (hL : 2 ≤ L)
    (hs : ∀ j ∈ s, 2 ≤ j ∧ j + 1 ≤ L)
    (hD₀ : ∀ j, 0 ≤ D j) (hD : ∀ j, 0 < j → j ≤ m → ‖P.coeff (m - j)‖ ≤ D j)
    (hrec : ∀ k, 0 < k → k ≤ L →
      (k : ℝ) * D k + (∑ j ∈ range (k - 1), D (j + 1) * M (k - (j + 1))) ≤ M k)
    (hA : ∀ j ∈ s, ‖b j‖ ≤ A j) :
    ‖a‖ * ((m : ℝ) - M 2) ≤ ∑ j ∈ s, A j *
      (M (j - 1) + M (j + 1) + B * (1 + (r + 1) ^ 2 * r ^ (j - 1) / 4)) := by
  have hprod := (norm_product_of_monic_roots P hp ξ hξ).trans hc
  have hrad := root_square_sum_of_unit_product ξ hprod
  have hlog := root_log_of_coefficient_energy P hm hp hd hc ξ hξ B hB henergy
  have hpow := monic_root_power_majorant P hp hd ξ hξ D M L hD₀ hD hrec
  have hraw := collinear_linear_coefficient_bound ξ w hcent w₀ u x hline a s b hw
  apply (mul_le_mul_of_nonneg_left (sub_le_sub hrad (hpow 2 (by decide) hL)) (norm_nonneg a)).trans
  apply hraw.trans
  apply sum_le_sum
  intro j hj
  obtain ⟨hjlo, hjhi⟩ := hs j hj
  have hmix := mixed_moment_of_root_log ξ hprod r B hr hr₀ hlog (j - 1)
  rw [show j - 1 + 1 = j by omega] at hmix
  have hlo := hpow (j - 1) (by omega) (by omega)
  have hhi := hpow (j + 1) (by omega) hjhi
  exact mul_le_mul (hA j hj) (by linarith only [hmix, hlo, hhi])
    (add_nonneg (norm_nonneg _) (norm_nonneg _)) ((norm_nonneg _).trans (hA j hj))

/-! ### Collinear variance and critical value bounds -/

private def centeredValueVariance {m : ℕ} (v : Fin m → ℂ) : ℂ :=
  ∑ i, (v i - (∑ j, v j) / (m : ℂ)) ^ 2

private theorem real_pair_sq_le_twice_sum {m : ℕ} (x : Fin m → ℝ)
    (i j : Fin m) (y : ℝ) : (x i - x j) ^ 2 ≤ 2 * (∑ l, (x l - y) ^ 2) := by
  by_cases hij : i = j
  · subst j
    have h := sum_nonneg (s := univ) fun l _ => sq_nonneg (x l - y)
    simpa using h
  have hsub := sum_le_sum_of_subset_of_nonneg (subset_univ ({i, j} : Finset (Fin m)))
    (fun l _ _ => sq_nonneg (x l - y))
  have hpair : (x i - y) ^ 2 + (x j - y) ^ 2 ≤ ∑ l, (x l - y) ^ 2 := by simpa [hij] using hsub
  nlinarith only [hpair, sq_nonneg (x i + x j - 2 * y)]

private theorem collinear_variance_pair_lower {m : ℕ} (hm : 0 < m) (v : Fin m → ℂ)
    (a b : ℂ) (x : Fin m → ℝ) (hv : ∀ i, v i = a + b * (x i : ℂ)) (i j : Fin m) :
    ‖v i - v j‖ ^ 2 ≤ 2 * ‖centeredValueVariance v‖ := by
  let y := (∑ k, x k) / (m : ℝ)
  have hm₀ : (m : ℂ) ≠ 0 := by exact_mod_cast hm.ne'
  have hmean : (∑ k, v k) / (m : ℂ) = a + b * (y : ℂ) := by
    simp only [hv, sum_add_distrib, sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul, ← mul_sum,
      y, Complex.ofReal_div, Complex.ofReal_sum, Complex.ofReal_natCast]
    field_simp
  have hV : centeredValueVariance v = b ^ 2 * ((∑ k, (x k - y) ^ 2 : ℝ) : ℂ) := by
    unfold centeredValueVariance
    rw [hmean]
    simp only [Complex.ofReal_sum, mul_sum, Complex.ofReal_pow, Complex.ofReal_sub]
    apply sum_congr rfl
    intro k _
    rw [hv]
    ring
  have hdiff : v i - v j = b * ((x i - x j : ℝ) : ℂ) := by rw [hv, hv, Complex.ofReal_sub]; ring
  rw [hdiff, hV, norm_mul, norm_mul, norm_pow, Complex.norm_real, Complex.norm_real,
    Real.norm_eq_abs, Real.norm_eq_abs, mul_pow, sq_abs,
    abs_of_nonneg (sum_nonneg (fun k _ => sq_nonneg (x k - y)))]
  have h := mul_le_mul_of_nonneg_left (real_pair_sq_le_twice_sum x i j y) (sq_nonneg ‖b‖)
  linarith only [h]

private theorem centeredValueVariance_eq {m : ℕ} (v : Fin m → ℂ) (hm : 0 < m) :
    centeredValueVariance v = (∑ i, (v i) ^ 2) - (∑ i, v i) ^ 2 / (m : ℂ) := by
  let y := (∑ i, v i) / (m : ℂ)
  have he (i : Fin m) : (v i - y) ^ 2 = (v i) ^ 2 - (2 * y) * v i + y ^ 2 := by ring
  change (∑ i, (v i - y) ^ 2) = _
  simp only [he, sum_add_distrib, sum_sub_distrib, ← mul_sum, sum_const, card_univ, Fintype.card_fin,
    nsmul_eq_mul]
  have hm₀ : (m : ℂ) ≠ 0 := by exact_mod_cast hm.ne'
  dsimp only [y]
  field_simp
  ring

private theorem polynomial_sample_power_sums {m : ℕ} (ξ v : Fin m → ℂ)
    (s : Finset ℕ) (b : ℕ → ℂ) (hv : ∀ i, v i = ∑ j ∈ s, b j * ξ i ^ j) :
    (∑ i, v i) = (∑ j ∈ s, b j * (∑ i, ξ i ^ j)) ∧
    (∑ i, (v i) ^ 2) = ∑ j ∈ s, ∑ k ∈ s, (b j * b k) * (∑ i, ξ i ^ (j + k)) := by
  constructor
  · simp only [hv, mul_sum]
    rw [sum_comm]
  · have he (i : Fin m) : (v i) ^ 2 = ∑ j ∈ s, ∑ k ∈ s, (b j * b k) * ξ i ^ (j + k) := by
      rw [hv, sq, sum_mul]
      apply sum_congr rfl
      intro j _
      rw [mul_sum]
      exact sum_congr rfl fun k _ => by rw [pow_add]; ring
    simp_rw [he]
    rw [sum_comm]
    apply sum_congr rfl
    intro j _
    rw [sum_comm]
    apply sum_congr rfl
    intro k _
    rw [mul_sum]

private theorem variance_of_polynomial_root_samples {m : ℕ} (hm : 0 < m) (ξ v : Fin m → ℂ)
    (s : Finset ℕ) (b : ℕ → ℂ) (hv : ∀ i, v i = ∑ j ∈ s, b j * ξ i ^ j)
    (A M : ℕ → ℝ) (hA : ∀ j ∈ s, ‖b j‖ ≤ A j)
    (hfirst : ∀ j ∈ s, ‖∑ i, ξ i ^ j‖ ≤ M j)
    (hsecond : ∀ j ∈ s, ∀ k ∈ s, ‖∑ i, ξ i ^ (j + k)‖ ≤ M (j + k)) :
    ‖centeredValueVariance v‖ ≤
      (∑ j ∈ s, ∑ k ∈ s, A j * A k * M (j + k)) + (∑ j ∈ s, A j * M j) ^ 2 / (m : ℝ) := by
  obtain ⟨h₁, h₂⟩ := polynomial_sample_power_sums ξ v s b hv
  have hb₁ : ‖∑ i, v i‖ ≤ ∑ j ∈ s, A j * M j := by
    rw [h₁]
    apply (norm_sum_le _ _).trans
    exact sum_le_sum fun j hj => by
      rw [norm_mul]
      exact mul_le_mul (hA j hj) (hfirst j hj) (norm_nonneg _) ((norm_nonneg _).trans (hA j hj))
  have hb₂ : ‖∑ i, (v i) ^ 2‖ ≤ ∑ j ∈ s, ∑ k ∈ s, A j * A k * M (j + k) := by
    rw [h₂]
    apply (norm_sum_le _ _).trans
    apply sum_le_sum
    intro j hj
    apply (norm_sum_le _ _).trans
    apply sum_le_sum
    intro k hk
    simp only [norm_mul]
    have hj₀ := (norm_nonneg _).trans (hA j hj)
    have hk₀ := (norm_nonneg _).trans (hA k hk)
    exact mul_le_mul (mul_le_mul (hA j hj) (hA k hk) (norm_nonneg _) hj₀)
      (hsecond j hj k hk) (norm_nonneg _) (mul_nonneg hj₀ hk₀)
  rw [centeredValueVariance_eq v hm]
  apply (norm_sub_le _ _).trans (add_le_add hb₂ ?_)
  rw [norm_div, norm_pow, Complex.norm_natCast]
  exact div_le_div_of_nonneg_right (pow_le_pow_left₀ (norm_nonneg _) hb₁ 2) (Nat.cast_nonneg m)

private theorem finite_affine_line_extremes (S : Set ℂ) (hS : S.Finite)
    (hpair : ∃ x ∈ S, ∃ y ∈ S, x ≠ y) (w₀ u : ℂ) (hu : u ≠ 0)
    (hline : S ⊆ Set.range (fun t : ℝ => w₀ + u * (t : ℂ))) :
    ∃ a ∈ S, ∃ b ∈ S, a ≠ b ∧ ∀ z ∈ S,
      ∃ t ∈ Set.Icc (0 : ℝ) 1, z = (1 - (t : ℂ)) * a + (t : ℂ) * b := by
  obtain ⟨x, hx, y, hy, hxy⟩ := hpair
  let c : ℂ → ℝ := fun z => (u⁻¹ * (z - w₀)).re
  have hc : Continuous c := by dsimp [c]; fun_prop
  have hrepr (z : ℂ) (hz : z ∈ S) : w₀ + u * (c z : ℂ) = z := by
    obtain ⟨t, rfl⟩ := hline hz
    dsimp only [c]
    rw [add_sub_cancel_left, inv_mul_cancel_left₀ hu, Complex.ofReal_re]
  obtain ⟨a, ha, hmin⟩ := hS.isCompact.exists_isMinOn ⟨x, hx⟩ hc.continuousOn
  obtain ⟨b, hb, hmax⟩ := hS.isCompact.exists_isMaxOn ⟨x, hx⟩ hc.continuousOn
  have hcb : c a < c b := by
    by_contra h
    have hba : c b ≤ c a := le_of_not_gt h
    have hxa : c x = c a := le_antisymm ((hmax hx).trans hba) (hmin hx)
    have hya : c y = c a := le_antisymm ((hmax hy).trans hba) (hmin hy)
    apply hxy
    rw [← hrepr x hx, ← hrepr y hy, hxa, hya]
  refine ⟨a, ha, b, hb, fun he => (ne_of_lt hcb) (congrArg c he), ?_⟩
  intro z hz
  let t := (c z - c a) / (c b - c a)
  have hd : 0 < c b - c a := sub_pos.mpr hcb
  have ht : t ∈ Set.Icc (0 : ℝ) 1 :=
    ⟨div_nonneg (sub_nonneg.mpr (hmin hz)) hd.le,
      (div_le_one hd).mpr (sub_le_sub_right (hmax hz) _)⟩
  have hreal : (1 - t) * c a + t * c b = c z := by
    dsimp [t]
    field_simp
    ring
  refine ⟨t, ht, ?_⟩
  calc
    z = w₀ + u * (c z : ℂ) := (hrepr z hz).symm
    _ = w₀ + u * (((1 - t) * c a + t * c b : ℝ) : ℂ) := by rw [hreal]
    _ = (1 - (t : ℂ)) * (w₀ + u * (c a : ℂ)) +
        (t : ℂ) * (w₀ + u * (c b : ℂ)) := by push_cast; ring
    _ = _ := by rw [hrepr a ha, hrepr b hb]

private theorem diameter_eq_of_segment_bounds (S : Set ℂ) (hS : S.Finite) (a b : ℂ)
    (ha : a ∈ S) (hb : b ∈ S)
    (hseg : ∀ z ∈ S, ∃ t ∈ Set.Icc (0 : ℝ) 1,
      z = (1 - (t : ℂ)) * a + (t : ℂ) * b) : Metric.diam S = dist a b := by
  apply le_antisymm
  · apply Metric.diam_le_of_forall_dist_le dist_nonneg
    intro z hz w hw
    obtain ⟨t, ht, rfl⟩ := hseg z hz
    obtain ⟨s, hs, rfl⟩ := hseg w hw
    have hdiff : (1 - (t : ℂ)) * a + (t : ℂ) * b -
        ((1 - (s : ℂ)) * a + (s : ℂ) * b) = ((t - s : ℝ) : ℂ) * (b - a) := by
      push_cast
      ring
    rw [dist_eq_norm, hdiff, norm_mul, Complex.norm_real, Real.norm_eq_abs]
    have hts : |t - s| ≤ 1 := abs_le.mpr ⟨by linarith [ht.1, hs.2], by linarith [ht.2, hs.1]⟩
    calc
      |t - s| * ‖b - a‖ ≤ 1 * ‖b - a‖ := mul_le_mul_of_nonneg_right hts (norm_nonneg _)
      _ = dist a b := by rw [one_mul, ← dist_eq_norm, dist_comm]
  · exact Metric.dist_le_diam_of_mem hS.isCompact.isBounded ha hb

private theorem collinear_critical_extremes (p : ℂ[X]) (hn : 0 < p.natDegree)
    (hpair : ∃ x ∈ criticalValues p, ∃ y ∈ criticalValues p, x ≠ y)
    (w₀ u : ℂ) (hu : u ≠ 0)
    (hline : criticalValues p ⊆ Set.range (fun t : ℝ => w₀ + u * (t : ℂ))) :
    ∃ ζ₁ ζ₂ : ℂ, IsCriticalPoint p ζ₁ ∧ IsCriticalPoint p ζ₂ ∧
      p.eval ζ₁ ≠ p.eval ζ₂ ∧ ζ₁ ≠ ζ₂ ∧
      Metric.diam (criticalValues p) = dist (p.eval ζ₁) (p.eval ζ₂) ∧
      ∀ ζ : ℂ, IsCriticalPoint p ζ →
        ∃ t ∈ Set.Icc (0 : ℝ) 1,
          p.eval ζ = (1 - (t : ℂ)) * p.eval ζ₁ + (t : ℂ) * p.eval ζ₂ := by
  have hfin := criticalValues_finite p hn
  obtain ⟨a, ha, b, hb, hneq, hseg⟩ := finite_affine_line_extremes
    (criticalValues p) hfin hpair w₀ u hu hline
  have hdiam := diameter_eq_of_segment_bounds (criticalValues p) hfin a b ha hb hseg
  obtain ⟨ζ₁, h₁, rfl⟩ := ha
  obtain ⟨ζ₂, h₂, rfl⟩ := hb
  refine ⟨ζ₁, ζ₂, h₁, h₂, hneq, fun he => hneq (congrArg p.eval he), hdiam, ?_⟩
  intro ζ hζ
  exact hseg _ ⟨ζ, hζ, rfl⟩

private theorem root_radius_of_coefficient_sum (P : ℂ[X]) (d : ℕ) (hdeg : P.natDegree ≤ d)
    (B : ℕ → ℝ) (hb : ∀ i < d, ‖P.coeff i‖ ≤ B i) (r : ℝ) (hr : 0 < r)
    (hdom : (∑ i ∈ range d, B i * r ^ i) < ‖P.coeff d‖ * r ^ d)
    (z : ℂ) (hz : P.eval z = 0) : ‖z‖ < r := by
  by_contra! hout
  let t := ‖z‖ / r
  have ht : 1 ≤ t := (one_le_div hr).mpr hout
  have hrt : r * t = ‖z‖ := by dsimp [t]; field_simp
  have hsum := Polynomial.eval_eq_sum_range' (p := P) (hdeg.trans_lt (Nat.lt_succ_self d)) z
  rw [hz, sum_range_succ] at hsum
  have htop : P.coeff d * z ^ d = -(∑ i ∈ range d, P.coeff i * z ^ i) := by
    linear_combination -hsum
  have he := congrArg norm htop
  simp only [norm_mul, norm_pow, norm_neg] at he
  have hh (i : ℕ) (hi : i ∈ range d) :
      ‖P.coeff i * z ^ i‖ ≤ B i * r ^ i * t ^ d := by
    have hi' := mem_range.mp hi
    rw [norm_mul, norm_pow, ← hrt, mul_pow, ← mul_assoc]
    exact mul_le_mul (mul_le_mul_of_nonneg_right (hb i hi') (pow_nonneg hr.le i))
      (pow_le_pow_right₀ ht hi'.le) (pow_nonneg (zero_le_one.trans ht) i)
      (mul_nonneg ((norm_nonneg _).trans (hb i hi')) (pow_nonneg hr.le i))
  have hle := (norm_sum_le (range d) (fun i => P.coeff i * z ^ i)).trans (sum_le_sum hh)
  rw [← sum_mul, ← he, ← hrt, mul_pow, ← mul_assoc] at hle
  exact hdom.not_ge ((mul_le_mul_iff_left₀ (pow_pos (zero_lt_one.trans_le ht) d)).mp hle)

private theorem eval_sub_constant_at_critical_point (F : ℂ[X]) (n : ℕ) (hn : 0 < n)
    (hdeg : F.natDegree ≤ n) (z : ℂ) (hz : F.derivative.eval z = 0) :
    F.eval z - F.coeff 0 =
      ∑ j ∈ range (n - 1), (1 - ((j + 1 : ℕ) : ℂ) / (n : ℂ)) * F.coeff (j + 1) * z ^ (j + 1) := by
  let P := F - C (F.coeff 0) - C (n : ℂ)⁻¹ * X * F.derivative
  have hPn : P.natDegree ≤ n := by
    apply (natDegree_sub_le _ _).trans (max_le ?_ ?_)
    · exact (natDegree_sub_le _ _).trans (max_le hdeg (by simp))
    · apply natDegree_mul_le.trans
      have hX := natDegree_C_mul_le (n : ℂ)⁻¹ (X : ℂ[X])
      have hD := (natDegree_derivative_le F).trans (Nat.sub_le_sub_right hdeg 1)
      rw [natDegree_X] at hX
      omega
  have h₀ : P.coeff 0 = 0 := by
    simp only [P, coeff_sub, coeff_C_zero, sub_self, mul_assoc, coeff_C_mul, coeff_X_mul_zero,
      mul_zero]
  have hpos (j : ℕ) : P.coeff (j + 1) = (1 - ((j + 1 : ℕ) : ℂ) / (n : ℂ)) * F.coeff (j + 1) := by
    simp only [P, coeff_sub, coeff_C_succ, sub_zero, mul_assoc, coeff_C_mul, coeff_X_mul,
      coeff_derivative, Nat.cast_succ, div_eq_mul_inv]
    ring
  have hn₀ : (n : ℂ) ≠ 0 := by exact_mod_cast hn.ne'
  have htop : P.coeff n = 0 := by
    obtain ⟨a, ha⟩ := Nat.exists_eq_succ_of_ne_zero hn.ne'
    change n = a + 1 at ha
    rw [ha, hpos, ← ha, div_self hn₀, sub_self, zero_mul]
  have he := Polynomial.eval_eq_sum_range' (p := P) (hPn.trans_lt (Nat.lt_succ_self n)) z
  rw [sum_range_succ, htop, zero_mul, add_zero, show n = n - 1 + 1 by omega, sum_range_succ',
    h₀, zero_mul, add_zero] at he
  simp only [hpos] at he
  simpa only [P, eval_sub, eval_C, eval_mul, hz, mul_zero, sub_zero] using he

private def reducedCriticalCoeff (F : ℂ[X]) (n j : ℕ) : ℂ :=
  (1 - (j : ℂ) / (n : ℂ)) * F.coeff j

private theorem critical_value_as_reduced_sum (F : ℂ[X]) {n : ℕ} (hn : 0 < n) (hd : F.natDegree = n)
    (ζ : ℂ) (hζ : IsCriticalPoint F ζ) :
    F.eval ζ - F.coeff 0 = ∑ j ∈ Ico 1 n, reducedCriticalCoeff F n j * ζ ^ j := by
  rw [sum_Ico_eq_sum_range]
  simpa only [reducedCriticalCoeff, Nat.add_comm 1] using
    eval_sub_constant_at_critical_point F n hn hd.le ζ hζ

private theorem first_derivative_eval_zero_iff (F : ℂ[X]) {n : ℕ} (hn : 0 < n)
    (hd : F.natDegree = n) (ζ : ℂ) :
    (monicIteratedDerivative F 1).eval ζ = 0 ↔ IsCriticalPoint F ζ := by
  have hn₀ : (n : ℂ) ≠ 0 := by exact_mod_cast hn.ne'
  simp [monicIteratedDerivative, hd, hn₀, IsCriticalPoint]

private theorem critical_sample_coordinates (F : ℂ[X]) {n m : ℕ}
    (hn : 0 < n) (hd : F.natDegree = n) (ξ : Fin m → ℂ)
    (hξ : (List.ofFn ξ : Multiset ℂ) = (monicIteratedDerivative F 1).roots)
    (v₀ u : ℂ) (hcol : criticalValues F ⊆ Set.range (fun t : ℝ => v₀ + u * (t : ℂ))) :
    ∃ x : Fin m → ℝ, ∀ i, F.eval (ξ i) - F.coeff 0 = (v₀ - F.coeff 0) + u * (x i : ℂ) := by
  have h (i : Fin m) := (first_derivative_eval_zero_iff F hn hd (ξ i)).mp
    (root_enumeration_eval_eq_zero _ ξ hξ i)
  have h' (i : Fin m) := hcol (show F.eval (ξ i) ∈ criticalValues F from ⟨_, h i, rfl⟩)
  choose x hx using h'
  exact ⟨x, fun i => by rw [← hx i]; ring⟩

private theorem normalized_critical_gram_test (F : ℂ[X]) (n : ℕ) (hn : 3 ≤ n)
    (hF : F.Monic) (hd : F.natDegree = n) (hc : IsCentered F)
    (hlin : ‖F.coeff 1‖ = (n : ℝ)) (v₀ u : ℂ)
    (hcol : criticalValues F ⊆ Set.range (fun t : ℝ => v₀ + u * (t : ℂ)))
    (D M A : ℕ → ℝ) (r B : ℝ) (hr : 0 < r) (hB : 0 ≤ B)
    (hD₀ : ∀ j, 0 ≤ D j)
    (hD : ∀ j, 0 < j → j ≤ n - 1 → ‖(monicIteratedDerivative F 1).coeff (n - 1 - j)‖ ≤ D j)
    (hdom : (∑ i ∈ range (n - 1), D (n - 1 - i) * r ^ i) < r ^ (n - 1))
    (henergy : (∑ j ∈ range (n - 1 - 1), D (n - 1 - (j + 1)) ^ 2) ≤ B ^ 2)
    (hrec : ∀ k, 0 < k → k ≤ n →
      (k : ℝ) * D k + (∑ j ∈ range (k - 1), D (j + 1) * M (k - (j + 1))) ≤ M k)
    (hA : ∀ j ∈ Ico 2 n, ‖reducedCriticalCoeff F n j‖ ≤ A j) :
    ((n : ℝ) - 1) * (((n : ℝ) - 1) - M 2) ≤ ∑ j ∈ Ico 2 n, A j *
      (M (j - 1) + M (j + 1) + B * (1 + (r + 1) ^ 2 * r ^ (j - 1) / 4)) := by
  classical
  let P := monicIteratedDerivative F 1
  have hmon : P.Monic := monicIteratedDerivative_monic F hF 1 (by omega)
  have hdeg : P.natDegree = n - 1 :=
    (monicIteratedDerivative_natDegree F hF 1 (by omega)).trans (by rw [hd])
  have hn₀ : (0 : ℝ) < n := by exact_mod_cast (by omega : 0 < n)
  have hconst : ‖P.coeff 0‖ = 1 := by
    simp only [P, monicIteratedDerivative, Nat.descFactorial_one, hd, Function.iterate_one,
      coeff_C_mul, coeff_derivative, zero_add, Nat.cast_zero, mul_one, norm_mul, norm_inv,
      Complex.norm_natCast, hlin]
    simp [hn₀.ne']
  have hh := exists_root_enumeration P
  rw [hdeg] at hh
  obtain ⟨ξ, hξ⟩ := hh
  have hcrit (i) := (first_derivative_eval_zero_iff F (by omega) hd (ξ i)).mp
    (root_enumeration_eval_eq_zero P ξ hξ i)
  have hcent : ∑ i, ξ i = 0 := by
    have h := (isCentered_iff_sum_roots P hmon (by omega)).mp
      (monicIteratedDerivative_centered F hF hc 1 (by omega))
    rw [← hξ] at h
    simpa only [Multiset.sum_coe, List.sum_ofFn] using h
  obtain ⟨x, hx⟩ := critical_sample_coordinates F (by omega) hd ξ hξ v₀ u hcol
  let a := reducedCriticalCoeff F n 1
  have ha : ‖a‖ = (n : ℝ) - 1 := by
    have hnn : 0 ≤ 1 - (1 : ℝ) / (n : ℝ) :=
      sub_nonneg.mpr ((div_le_one hn₀).mpr (by exact_mod_cast (by omega : 1 ≤ n)))
    have he : (1 - (1 : ℂ) / (n : ℂ)) = (((1 - (1 : ℝ) / (n : ℝ)) : ℝ) : ℂ) := by
      push_cast; rfl
    simp only [a, reducedCriticalCoeff, Nat.cast_one, he, norm_mul, Complex.norm_real,
      Real.norm_eq_abs, abs_of_nonneg hnn, hlin]
    field_simp
  have hw (i) : F.eval (ξ i) - F.coeff 0 =
      a * ξ i + ∑ j ∈ Ico 2 n, reducedCriticalCoeff F n j * ξ i ^ j := by
    rw [critical_value_as_reduced_sum F (by omega) hd _ (hcrit i),
      sum_eq_sum_Ico_succ_bot (by omega : 1 < n)]
    simp only [a, pow_one]
  have hloc (i) : ‖ξ i‖ ≤ r := by
    apply le_of_lt
    apply root_radius_of_coefficient_sum P (n - 1) hdeg.le (fun i => D (n - 1 - i)) ?_ r hr ?_ (ξ i)
      (root_enumeration_eval_eq_zero _ ξ hξ i)
    · intro j hj
      simpa only [Nat.sub_sub_self hj.le] using hD (n - 1 - j) (by omega) (by omega)
    · simpa only [← hdeg, coeff_natDegree, hmon.leadingCoeff, norm_one, one_mul] using hdom
  have hE : (∑ j ∈ range (n - 1 - 1), ‖P.coeff (j + 1)‖ ^ 2) ≤ B ^ 2 := by
    apply le_trans _ henergy
    apply sum_le_sum
    intro j hj
    have hj' := mem_range.mp hj
    apply pow_le_pow_left₀ (norm_nonneg _)
    simpa only [Nat.sub_sub_self (by omega : j + 1 ≤ n - 1)] using
      hD (n - 1 - (j + 1)) (by omega) (by omega)
  have h := collinear_root_gram_bound P (by omega) hmon hdeg hconst ξ _ hξ hcent
    (v₀ - F.coeff 0) u x hx a (Ico 2 n) (reducedCriticalCoeff F n) hw r B hr.le hloc hB hE
    D M A n (by omega) (fun j hj => by obtain ⟨hl, hh⟩ := mem_Ico.mp hj; exact ⟨hl, by omega⟩)
    hD₀ hD hrec hA
  simpa only [ha, Nat.cast_sub (by omega : 1 ≤ n), Nat.cast_one] using h

private theorem critical_sample_variance_lower (F : ℂ[X]) (n : ℕ) (hn : 2 ≤ n)
    (hF : F.Monic) (hd : F.natDegree = n) (hdiam : diam (criticalValues F) = 2)
    (v₀ u : ℂ) (hu : u ≠ 0)
    (hcol : criticalValues F ⊆ Set.range (fun t : ℝ => v₀ + u * (t : ℂ)))
    (ξ : Fin (n - 1) → ℂ) (hξ : (List.ofFn ξ : Multiset ℂ) = (monicIteratedDerivative F 1).roots) :
    2 ≤ ‖centeredValueVariance (fun i => F.eval (ξ i) - F.coeff 0)‖ := by
  classical
  let P := monicIteratedDerivative F 1
  change (List.ofFn ξ : Multiset ℂ) = P.roots at hξ
  have hp : P.Monic := monicIteratedDerivative_monic F hF 1 (by omega)
  have hreached (ζ) (h : IsCriticalPoint F ζ) : ∃ i, ξ i = ζ := by
    have hz : ζ ∈ P.roots := (Polynomial.mem_roots hp.ne_zero).mpr
      ((first_derivative_eval_zero_iff F (by omega) hd ζ).mpr h)
    simpa only [← hξ, Multiset.mem_coe, List.mem_ofFn, Set.mem_range] using hz
  have hpair : ∃ w ∈ criticalValues F, ∃ y ∈ criticalValues F, w ≠ y := by
    by_contra h
    push_neg at h
    have hzero := diam_subsingleton
      (show (criticalValues F).Subsingleton from fun a ha b hb => h a ha b hb)
    linarith only [hzero, hdiam]
  obtain ⟨ζ₁, ζ₂, hζ₁, hζ₂, _, _, he, _⟩ :=
    collinear_critical_extremes F (by omega) hpair v₀ u hu hcol
  obtain ⟨i, rfl⟩ := hreached ζ₁ hζ₁
  obtain ⟨j, rfl⟩ := hreached ζ₂ hζ₂
  let v (k : Fin (n - 1)) := F.eval (ξ k) - F.coeff 0
  obtain ⟨x, hx⟩ := critical_sample_coordinates F (by omega) hd ξ hξ v₀ u hcol
  have hlow := collinear_variance_pair_lower (by omega : 0 < n - 1) v (v₀ - F.coeff 0) u x hx i j
  have hpdist : ‖v i - v j‖ = 2 := by
    dsimp only [v]
    rw [sub_sub_sub_cancel_right, ← dist_eq_norm, ← he, hdiam]
  rw [hpdist] at hlow
  change 2 ≤ ‖centeredValueVariance v‖
  linarith only [hlow]

private theorem collinear_critical_variance_test (F : ℂ[X]) (n : ℕ) (hn : 2 ≤ n)
    (hF : F.Monic) (hd : F.natDegree = n) (hdiam : diam (criticalValues F) = 2)
    (v₀ u : ℂ) (hu : u ≠ 0)
    (hcol : criticalValues F ⊆ Set.range (fun t : ℝ => v₀ + u * (t : ℂ)))
    (D M A : ℕ → ℝ) (hD₀ : ∀ j, 0 ≤ D j)
    (hD : ∀ j, 0 < j → j ≤ n - 1 → ‖(monicIteratedDerivative F 1).coeff (n - 1 - j)‖ ≤ D j)
    (hrec : ∀ k, 0 < k → k ≤ 2 * n →
      (k : ℝ) * D k + (∑ j ∈ range (k - 1), D (j + 1) * M (k - (j + 1))) ≤ M k)
    (hA : ∀ j ∈ Ico 1 n, ‖reducedCriticalCoeff F n j‖ ≤ A j) :
    2 ≤ (∑ j ∈ Ico 1 n, ∑ k ∈ Ico 1 n, A j * A k * M (j + k)) +
      (∑ j ∈ Ico 1 n, A j * M j) ^ 2 / ((n : ℝ) - 1) := by
  classical
  let P := monicIteratedDerivative F 1
  have hp : P.Monic := monicIteratedDerivative_monic F hF 1 (by omega)
  have hm : P.natDegree = n - 1 :=
    (monicIteratedDerivative_natDegree F hF 1 (by omega)).trans (by rw [hd])
  have hh := exists_root_enumeration P
  rw [hm] at hh
  obtain ⟨ξ, hξ⟩ := hh
  have hcrit (i) := (first_derivative_eval_zero_iff F (by omega) hd (ξ i)).mp
    (root_enumeration_eval_eq_zero P ξ hξ i)
  let v (i : Fin (n - 1)) := F.eval (ξ i) - F.coeff 0
  have hlow : 2 ≤ ‖centeredValueVariance v‖ :=
    critical_sample_variance_lower F n hn hF hd hdiam v₀ u hu hcol ξ hξ
  have hpow := monic_root_power_majorant P hp hm ξ hξ D M (2 * n) hD₀ hD hrec
  have hupper := variance_of_polynomial_root_samples (by omega : 0 < n - 1) ξ v (Ico 1 n)
    (reducedCriticalCoeff F n) (fun k => critical_value_as_reduced_sum F (by omega) hd _ (hcrit k))
    A M hA (fun k hk => by obtain ⟨hl, hu'⟩ := mem_Ico.mp hk; exact hpow k (by omega) (by omega))
    (fun k hk l hl => by
      obtain ⟨ha, hb⟩ := mem_Ico.mp hk
      obtain ⟨hc, hd'⟩ := mem_Ico.mp hl
      exact hpow (k + l) (by omega) (by omega))
  rw [Nat.cast_sub (by omega : 1 ≤ n), Nat.cast_one] at hupper
  linarith only [hlow, hupper]

private theorem reducedCriticalCoeff_norm (F : ℂ[X]) (n j : ℕ) (hn : 0 < n) (hj : j ≤ n) :
    ‖reducedCriticalCoeff F n j‖ = (1 - (j : ℝ) / (n : ℝ)) * ‖F.coeff j‖ := by
  have hpos : (0 : ℝ) < n := by exact_mod_cast hn
  have hnon : 0 ≤ 1 - (j : ℝ) / (n : ℝ) :=
    sub_nonneg.mpr ((div_le_one hpos).mpr (by exact_mod_cast hj))
  have he : (1 - (j : ℂ) / (n : ℂ)) = (((1 - (j : ℝ) / (n : ℝ)) : ℝ) : ℂ) := by
    push_cast; rfl
  rw [reducedCriticalCoeff, norm_mul, he, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg hnon]

private theorem first_monic_derivative_coeff_norm (F : ℂ[X]) (n j : ℕ) (hd : F.natDegree = n) :
    ‖(monicIteratedDerivative F 1).coeff j‖ = (((j + 1 : ℕ) : ℝ) / (n : ℝ)) * ‖F.coeff (j + 1)‖ := by
  simp only [monicIteratedDerivative, Nat.descFactorial_one, hd, Function.iterate_one, coeff_C_mul,
    coeff_derivative, norm_mul, norm_inv, Complex.norm_natCast, ← Nat.cast_succ]
  ring

private theorem affine_scale_coeff_div (F : ℂ[X]) (n : ℕ) (hd : F.natDegree = n)
    (a : ℂ) (ha : a ≠ 0) (j : ℕ) (hj : j ≤ n) :
    (affineNormalizedPolynomial F a 0).coeff j = F.coeff j / a ^ (n - j) := by
  simp only [affineNormalizedPolynomial, map_zero, add_zero, coeff_C_mul, comp_C_mul_X_coeff, hd]
  have he : a ^ n = a ^ (n - j) * a ^ j := by rw [← pow_add, Nat.sub_add_cancel hj]
  rw [he]
  field_simp

private theorem normalize_large_linear_coefficient (F : ℂ[X]) (n : ℕ) (hn : 2 ≤ n)
    (hF : F.Monic) (hd : F.natDegree = n) (hc : IsCentered F)
    (v₀ u : ℂ) (hcol : criticalValues F ⊆ Set.range (fun t : ℝ => v₀ + u * (t : ℂ)))
    (s : ℝ) (hs : 0 < s) (hlin : (n : ℝ) * s ^ (n - 1) ≤ ‖F.coeff 1‖) :
    ∃ G : ℂ[X], G.Monic ∧ G.natDegree = n ∧ IsCentered G ∧ G.coeff 1 = (n : ℂ) ∧
      (∃ v₁ u₁ : ℂ, criticalValues G ⊆ Set.range (fun t : ℝ => v₁ + u₁ * (t : ℂ))) ∧
      ∀ j, j ≤ n → ‖G.coeff j‖ ≤ ‖F.coeff j‖ / s ^ (n - j) := by
  have hn₀ : (0 : ℝ) < n := by exact_mod_cast (by omega : 0 < n)
  have hnz : (n : ℂ) ≠ 0 := by exact_mod_cast (by omega : n ≠ 0)
  have hc₁ : F.coeff 1 ≠ 0 := norm_pos_iff.mp ((mul_pos hn₀ (pow_pos hs _)).trans_le hlin)
  obtain ⟨a, ha⟩ := IsAlgClosed.exists_pow_nat_eq (F.coeff 1 / (n : ℂ)) (by omega : 0 < n - 1)
  have ha₀ : a ≠ 0 := by
    intro he
    rw [he, zero_pow (by omega : n - 1 ≠ 0)] at ha
    exact (div_ne_zero hc₁ hnz) ha.symm
  let G := affineNormalizedPolynomial F a 0
  have hs' : s ≤ ‖a‖ := by
    have he := congrArg norm ha
    simp only [norm_pow, norm_div, Complex.norm_natCast] at he
    by_contra! hh
    have hlt := pow_lt_pow_left₀ hh (norm_nonneg _) (by omega : n - 1 ≠ 0)
    rw [he] at hlt
    exact hlin.not_gt (by simpa only [mul_comm] using (div_lt_iff₀ hn₀).mp hlt)
  refine ⟨G, affineNormalizedPolynomial_monic F hF a 0 ha₀,
    (affineNormalizedPolynomial_natDegree F a 0 ha₀).trans hd,
    affineNormalizedPolynomial_centered_zero F hc a ha₀, ?_, ?_, ?_⟩
  · change (affineNormalizedPolynomial F a 0).coeff 1 = _
    rw [affine_scale_coeff_div F n hd a ha₀ _ (by omega), ha]
    field_simp
  · refine ⟨(a ^ n)⁻¹ * v₀, (a ^ n)⁻¹ * u, ?_⟩
    dsimp only [G]
    rw [criticalValues_affineNormalizedPolynomial F a 0 ha₀, hd]
    rintro w ⟨v, hv, rfl⟩
    obtain ⟨t, rfl⟩ := hcol hv
    exact ⟨t, by ring⟩
  · intro j hj
    change ‖(affineNormalizedPolynomial F a 0).coeff j‖ ≤ _
    rw [affine_scale_coeff_div F n hd a ha₀ j hj, norm_div, norm_pow]
    exact div_le_div_of_nonneg_left (norm_nonneg _) (pow_pos hs _)
      (pow_le_pow_left₀ hs.le hs' _)

/-! ### Row exclusion -/

private theorem entry_nonneg (w : CollinearMomentRow) (a : Array ℕ) (j : ℕ) :
    0 ≤ w.entry a j := by unfold CollinearMomentRow.entry; positivity

private theorem cap_nonneg (w : CollinearMomentRow) (ht : 0 ≤ w.threshold)
    (n : ℕ) (large : Bool) (j : ℕ) : 0 ≤ w.cap n large j := by
  unfold CollinearMomentRow.cap
  split_ifs
  · positivity
  · exact ht
  all_goals exact entry_nonneg w _ _

private theorem derivative_nonneg (w : CollinearMomentRow) (ht : 0 ≤ w.threshold)
    (n : ℕ) (large : Bool) (j : ℕ) : 0 ≤ (w.derivativeCap n large j : ℝ) := by
  apply Rat.cast_nonneg.mpr
  exact mul_nonneg (div_nonneg (Nat.cast_nonneg _) (Nat.cast_nonneg _))
    (cap_nonneg w ht n large _)

private theorem real_newton (w : CollinearMomentRow) (n : ℕ) (large : Bool) (N : ℕ)
    (h : w.newtonMajorizes n large N) (k : ℕ) (hk : 0 < k) (hkN : k ≤ N) :
    (k : ℝ) * (w.derivativeCap n large k : ℝ) +
    (∑ j ∈ range (k - 1), (w.derivativeCap n large (j + 1) : ℝ) * (w.moment large (k - (j + 1)) : ℝ))
      ≤ (w.moment large k : ℝ) := by
  have hh := h ⟨k - 1, by omega⟩
  dsimp only at hh
  rw [Nat.sub_add_cancel (by omega : 1 ≤ k)] at hh
  exact_mod_cast hh

private theorem polynomial_bounds (w : CollinearMomentRow) (F : ℂ[X]) (n : ℕ) (hn : 0 < n)
    (hd : F.natDegree = n) (large : Bool)
    (hc : ∀ j, 1 ≤ j → j < n → ‖F.coeff j‖ ≤ (w.cap n large j : ℝ)) :
    (∀ j, 0 < j → j ≤ n - 1 →
      ‖(monicIteratedDerivative F 1).coeff (n - 1 - j)‖ ≤ (w.derivativeCap n large j : ℝ)) ∧
    (∀ j ∈ Ico 1 n, ‖reducedCriticalCoeff F n j‖ ≤ (w.amplitude n large j : ℝ)) := by
  have hnr : (0 : ℝ) < n := by exact_mod_cast hn
  constructor
  · intro j hj hj'
    rw [first_monic_derivative_coeff_norm F n _ hd,
      show n - 1 - j + 1 = n - j by omega]
    unfold CollinearMomentRow.derivativeCap
    push_cast
    exact mul_le_mul_of_nonneg_left (hc _ (by omega) (by omega))
      (div_nonneg (Nat.cast_nonneg _) hnr.le)
  · intro j hj
    obtain ⟨hj0, hj1⟩ := mem_Ico.mp hj
    rw [reducedCriticalCoeff_norm F n j hn hj1.le]
    unfold CollinearMomentRow.amplitude
    push_cast
    exact mul_le_mul_of_nonneg_left (hc j hj0 hj1)
      (sub_nonneg.mpr ((div_le_one hnr).mpr (by exact_mod_cast hj1.le)))

private theorem row_excludes (w : CollinearMomentRow) (n : ℕ) (h : w.valid n)
    (F : ℂ[X]) (hF : F.Monic) (hd : F.natDegree = n) (hc : IsCentered F)
    (hdiam : diam (criticalValues F) = 2) (v₀ u : ℂ) (hu : u ≠ 0)
    (hcol : criticalValues F ⊆ Set.range (fun t : ℝ => v₀ + u * (t : ℂ)))
    (hcoef : ∀ j, 2 ≤ j → j < n → ‖F.coeff j‖ ≤ (w.entry w.coefficients j : ℝ)) : False := by
  obtain ⟨hn, _, ht, hs, hscale, hr, hB, hscaled, hsmall, hlarge, hdom, henergy, hvar, hgram⟩ := h
  by_cases h₁ : ‖F.coeff 1‖ ≤ (w.threshold : ℝ)
  · have hcaps (j) (hj₀ : 1 ≤ j) (hj : j < n) : ‖F.coeff j‖ ≤ (w.cap n false j : ℝ) := by
      by_cases he : j = 1
      · simpa [he, CollinearMomentRow.cap] using h₁
      · simpa [CollinearMomentRow.cap, he] using hcoef j (by omega) hj
    obtain ⟨hD, hA⟩ := polynomial_bounds w F n (by omega) hd false hcaps
    have hv := collinear_critical_variance_test F n (by omega) hF hd hdiam v₀ u hu hcol
      (fun j => (w.derivativeCap n false j : ℝ)) (fun j => (w.moment false j : ℝ))
      (fun j => (w.amplitude n false j : ℝ)) (derivative_nonneg w ht.le n false)
      hD (real_newton w n false (2 * n) hsmall) hA
    have hlt := (Rat.cast_lt (K := ℝ)).mpr hvar
    push_cast at hlt
    exact (not_lt_of_ge hv) hlt
  · have hs' : 0 < (w.scale : ℝ) := Rat.cast_pos.mpr hs
    have hscale' : (n : ℝ) * (w.scale : ℝ) ^ (n - 1) ≤ (w.threshold : ℝ) := by exact_mod_cast hscale
    obtain ⟨G, hG, hGd, hGc, hG₁, ⟨v₁, u₁, hline⟩, hcoeffG⟩ :=
      normalize_large_linear_coefficient F n (by omega) hF hd hc v₀ u hcol w.scale
        hs' (hscale'.trans (le_of_not_ge h₁))
    have hnorm : ‖G.coeff 1‖ = (n : ℝ) := by rw [hG₁, Complex.norm_natCast]
    have hcaps (j) (hj₀ : 1 ≤ j) (hj : j < n) : ‖G.coeff j‖ ≤ (w.cap n true j : ℝ) := by
      by_cases he : j = 1
      · subst j
        simpa [CollinearMomentRow.cap] using hnorm.le
      · have hj₂ : 2 ≤ j := by omega
        have hsc := hscaled ⟨j - 2, by omega⟩
        dsimp only at hsc
        rw [Nat.sub_add_cancel hj₂] at hsc
        have hsc' : (w.cap n false j : ℝ) / (w.scale : ℝ) ^ (n - j) ≤ (w.cap n true j : ℝ) := by
          exact_mod_cast hsc
        apply (hcoeffG j hj.le).trans
        apply le_trans _ hsc'
        exact div_le_div_of_nonneg_right (by simpa [CollinearMomentRow.cap, he] using hcoef j hj₂ hj)
          (pow_nonneg hs'.le _)
    obtain ⟨hD, hA⟩ := polynomial_bounds w G n (by omega) hGd true hcaps
    have hg := normalized_critical_gram_test G n hn hG hGd hGc hnorm v₁ u₁ hline
      (fun j => (w.derivativeCap n true j : ℝ)) (fun j => (w.moment true j : ℝ))
      (fun j => (w.amplitude n true j : ℝ)) w.radius w.energy (Rat.cast_pos.mpr hr)
      (Rat.cast_nonneg.mpr hB) (derivative_nonneg w ht.le n true) hD
      (by exact_mod_cast hdom) (by exact_mod_cast henergy) (real_newton w n true n hlarge)
      (fun j hj => hA j (mem_Ico.mpr ⟨by have := (mem_Ico.mp hj).1; omega, (mem_Ico.mp hj).2⟩))
    have hlt := (Rat.cast_lt (K := ℝ)).mpr hgram
    push_cast at hlt
    exact (not_lt_of_ge hg) hlt

end


end Erdos114FiniteMoments

theorem OMA.solution : OMA.R_Erdos114_erdos_114_R1_H2_R1_H4_R2_H4_R1_H1_R1_H4_R1_H1_R1_H2_R1.H4 := by
  intro n hn hh F hF hd hc hD w u hu hcol hcaps
  have hc' : Erdos114FiniteMoments.IsCentered F := by
    change F.coeff (F.natDegree - 1) = 0
    rwa [hd]
  have hu' : u ≠ 0 := norm_ne_zero_iff.mp (by rw [hu]; norm_num)
  interval_cases n
  · apply Erdos114FiniteMoments.row_excludes Erdos114FiniteMoments.row13 13
      Erdos114FiniteMoments.checked13 F hF hd hc' hD w u hu' hcol
    intro j hj hjn
    have h := hcaps j hj hjn
    norm_num [Erdos114FiniteMoments.CollinearMomentRow.entry, Erdos114FiniteMoments.row13] at h ⊢
    exact h
  · apply Erdos114FiniteMoments.row_excludes Erdos114FiniteMoments.row14 14
      Erdos114FiniteMoments.checked14 F hF hd hc' hD w u hu' hcol
    intro j hj hjn
    have h := hcaps j hj hjn
    norm_num [Erdos114FiniteMoments.CollinearMomentRow.entry, Erdos114FiniteMoments.row14] at h ⊢
    exact h
  · apply Erdos114FiniteMoments.row_excludes Erdos114FiniteMoments.row15 15
      Erdos114FiniteMoments.checked15 F hF hd hc' hD w u hu' hcol
    intro j hj hjn
    have h := hcaps j hj hjn
    norm_num [Erdos114FiniteMoments.CollinearMomentRow.entry, Erdos114FiniteMoments.row15] at h ⊢
    exact h
