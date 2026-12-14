import OMAReductions.R_Erdos114_erdos_114_R1_H2_R1_H4_R2_H3_R1_H4_R1_H3_R1
import Mathlib

/-! Exact signed second critical-value moment and rational majorant. -/
noncomputable section
open Polynomial Finset Metric Set
namespace EHP
def IsCriticalPoint (p : ℂ[X]) (z : ℂ) : Prop := p.derivative.eval z = 0
def criticalValues (p : ℂ[X]) : Set ℂ := p.eval '' {z | IsCriticalPoint p z}
def IsCentered (p : ℂ[X]) : Prop := p.coeff (p.natDegree-1) = 0

def monicIteratedDerivative (F : ℂ[X]) (k : ℕ) : ℂ[X] :=
  C (F.natDegree.descFactorial k : ℂ)⁻¹ * derivative^[k] F

theorem iterated_derivative_top_coeff (F : ℂ[X]) (hF : F.Monic)
    (k : ℕ) (hk : k  ≤  F.natDegree) :
    (derivative^[k] F).coeff (F.natDegree-k) = (F.natDegree.descFactorial k : ℂ) := by
  rw [coeff_iterate_derivative, Nat.sub_add_cancel hk, hF.coeff_natDegree,
    nsmul_eq_mul, mul_one]

theorem monicIteratedDerivative_natDegree (F : ℂ[X]) (hF : F.Monic)
    (k : ℕ) (hk : k  ≤  F.natDegree) :
    (monicIteratedDerivative F k).natDegree = F.natDegree-k := by
  have hc : (F.natDegree.descFactorial k : ℂ)  ≠  0 := by
    exact_mod_cast (Nat.descFactorial_pos.mpr hk).ne'
  rw [monicIteratedDerivative, natDegree_C_mul (inv_ne_zero hc)]
  apply natDegree_eq_of_le_of_coeff_ne_zero (natDegree_iterate_derivative F k)
  rw [iterated_derivative_top_coeff F hF k hk]
  exact hc

theorem monicIteratedDerivative_monic (F : ℂ[X]) (hF : F.Monic)
    (k : ℕ) (hk : k  ≤  F.natDegree) : (monicIteratedDerivative F k).Monic := by
  have hc : (F.natDegree.descFactorial k : ℂ)  ≠  0 := by
    exact_mod_cast (Nat.descFactorial_pos.mpr hk).ne'
  change (monicIteratedDerivative F k).leadingCoeff = 1
  rw [← coeff_natDegree, monicIteratedDerivative_natDegree F hF k hk,
    monicIteratedDerivative, coeff_C_mul, iterated_derivative_top_coeff F hF k hk,
    inv_mul_cancel₀ hc]


theorem exists_root_enumeration (P : ℂ[X]) :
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

theorem root_enumeration_eval_eq_zero (P : ℂ[X]) {m : ℕ} (ξ : Fin m → ℂ)
    (hξ : (List.ofFn ξ : Multiset ℂ) = P.roots) (j : Fin m) : P.eval (ξ j) = 0 := by
  apply Polynomial.isRoot_of_mem_roots
  rw [← hξ]
  simp only [Multiset.mem_coe, List.mem_ofFn]
  exact ⟨j, rfl⟩


/-- Descending coefficients extended by zero beyond the constant term. -/
def descendingCoeff (P : ℂ[X]) (m j : ℕ) : ℂ :=
  if j ≤ m then P.coeff (m-j) else 0

private theorem descendingCoeff_eq_esymm (P : ℂ[X]) (hp : P.Monic)
    (m : ℕ) (hd : P.natDegree=m) (j : ℕ) :
    descendingCoeff P m j = (-1:ℂ)^j * P.roots.esymm j := by
  by_cases hj : j ≤ m
  · subst m
    rw [descendingCoeff,if_pos hj,
      Polynomial.coeff_eq_esymm_roots_of_splits (IsAlgClosed.splits P) (Nat.sub_le _ _),
      Nat.sub_sub_self hj,hp.leadingCoeff,one_mul]
  · have hcard := (IsAlgClosed.splits P).natDegree_eq_card_roots
    simp [descendingCoeff,hj,Multiset.esymm,Multiset.powersetCard_eq_empty _ (by omega : P.roots.card < j)]

/-- Newton's recurrence before taking norms. It includes powers above
the degree and counts every complex root with its multiplicity. -/
theorem signed_root_power_sum (P : ℂ[X]) (hp : P.Monic) (m : ℕ) (hd : P.natDegree=m)
    (ξ : Fin m → ℂ) (hξ : (List.ofFn ξ : Multiset ℂ)=P.roots) (k : ℕ) (hk : 0 < k) :
    (∑ i, ξ i^k) = -(k:ℂ)*descendingCoeff P m k -
      ∑ j∈range (k-1), descendingCoeff P m (j+1)*(∑ i, ξ i^(k-(j+1))) := by
  classical
  have h := congrArg (fun q => (MvPolynomial.aeval ξ) q)
    (MvPolynomial.psum_eq_mul_esymm_sub_sum (Fin m) ℂ k hk)
  simp only [MvPolynomial.psum,map_mul,map_sum,map_natCast,map_pow,map_neg,map_one,map_sub,
    MvPolynomial.aeval_esymm_eq_multiset_esymm,Fin.univ_val_map,hξ,MvPolynomial.aeval_X] at h
  rw [h]
  have hlead : (-1:ℂ)^(k+1)*k*P.roots.esymm k= -(k:ℂ)*descendingCoeff P m k := by
    rw [descendingCoeff_eq_esymm P hp m hd k,pow_succ]
    ring
  rw [hlead]
  congr 1
  simp only [sum_filter,Nat.sum_antidiagonal_eq_sum_range_succ_mk,sum_range_succ,
    Set.mem_Ioo,lt_irrefl,and_false,ite_false,add_zero]
  conv_lhs => rw [show k=(k-1)+1 by omega,sum_range_succ']
  simp only [lt_irrefl,false_and,ite_false,add_zero,Nat.sub_add_cancel (by omega : 1 ≤ k)]
  apply sum_congr rfl
  intro j hj
  have hpos : 0 < j+1 := by omega
  have hlt : j+1 < k := by have := mem_range.mp hj; omega
  simp only [hpos,hlt,and_self,ite_true,descendingCoeff_eq_esymm P hp m hd]

/-- For critical-point power sums the descending coefficients in Newton's
identities are the coefficients of the monic first derivative. -/
def criticalNewtonCoeff (p : ℂ[X]) (n k : ℕ) : ℂ :=
  ((n-k:ℕ):ℂ)/(n:ℂ)*p.coeff (n-k)

theorem descendingCoeff_monic_derivative (p : ℂ[X]) (n : ℕ) (hn : 0 < n)
    (hd : p.natDegree=n) (k : ℕ) :
    descendingCoeff (monicIteratedDerivative p 1) (n-1) k = criticalNewtonCoeff p n k := by
  by_cases hk : k ≤ n-1
  · simp only [descendingCoeff,if_pos hk,criticalNewtonCoeff,monicIteratedDerivative,hd,
      Nat.descFactorial_one,Function.iterate_one,coeff_C_mul,coeff_derivative,
      ←Nat.cast_succ,show (n-1-k).succ=n-k by omega,show n-1-k+1=n-k by omega,div_eq_mul_inv]
    ring
  · simp [descendingCoeff,hk,criticalNewtonCoeff,Nat.sub_eq_zero_of_le (by omega : n ≤ k)]

theorem eval_sub_constant_at_critical_point (F : ℂ[X]) (n : ℕ) (hn : 0 < n)
    (hdeg : F.natDegree ≤ n) (z : ℂ) (hz : F.derivative.eval z=0) :
    F.eval z-F.coeff 0 =
      ∑ j∈range (n-1), (1-((j+1:ℕ):ℂ)/(n:ℂ))*F.coeff (j+1)*z^(j+1) := by
  let P := F-C (F.coeff 0)-C (n:ℂ)⁻¹*X*F.derivative
  have hPn : P.natDegree ≤ n := by
    apply (natDegree_sub_le _ _).trans (max_le ?_ ?_)
    · exact (natDegree_sub_le _ _).trans (max_le hdeg (by simp))
    · apply natDegree_mul_le.trans
      have hX := natDegree_C_mul_le (n:ℂ)⁻¹ (X:ℂ[X])
      have hD := (natDegree_derivative_le F).trans (Nat.sub_le_sub_right hdeg 1)
      rw [natDegree_X] at hX
      omega
  have h₀ : P.coeff 0=0 := by
    simp only [P,coeff_sub,coeff_C_zero,sub_self,mul_assoc,coeff_C_mul,coeff_X_mul_zero,mul_zero]
  have hpos (j : ℕ) : P.coeff (j+1)=(1-((j+1:ℕ):ℂ)/(n:ℂ))*F.coeff (j+1) := by
    simp only [P,coeff_sub,coeff_C_succ,sub_zero,mul_assoc,coeff_C_mul,coeff_X_mul,
      coeff_derivative,Nat.cast_succ,div_eq_mul_inv]
    ring
  have hn₀ : (n:ℂ) ≠ 0 := by exact_mod_cast hn.ne'
  have htop : P.coeff n=0 := by
    obtain ⟨a,ha⟩ := Nat.exists_eq_succ_of_ne_zero hn.ne'
    change n=a+1 at ha
    rw [ha,hpos,←ha,div_self hn₀,sub_self,zero_mul]
  have he := Polynomial.eval_eq_sum_range' (p:=P) (hPn.trans_lt (Nat.lt_succ_self n)) z
  rw [sum_range_succ,htop,zero_mul,add_zero,show n=n-1+1 by omega,sum_range_succ',h₀,zero_mul,add_zero] at he
  simp only [hpos] at he
  simpa only [P,eval_sub,eval_C,eval_mul,hz,mul_zero,sub_zero] using he


/-- Second centered power sum of a list of values, with repetitions. -/
def centeredValueVariance {m : ℕ} (v : Fin m → ℂ) : ℂ :=
  ∑ i, (v i - (∑ j, v j)/(m:ℂ))^2

private theorem real_pair_sq_le_twice_sum {m : ℕ} (x : Fin m → ℝ)
    (i j : Fin m) (y : ℝ) : (x i-x j)^2  ≤  2*(∑ l, (x l-y)^2) := by
  by_cases hij : i=j
  · subst j
    have h := sum_nonneg (s:=univ) fun l _ => sq_nonneg (x l-y)
    simpa using h
  have hsub := sum_le_sum_of_subset_of_nonneg (subset_univ ({i,j} : Finset (Fin m)))
    (fun l _ _ => sq_nonneg (x l-y))
  have hpair : (x i-y)^2+(x j-y)^2  ≤  ∑ l, (x l-y)^2 := by simpa [hij] using hsub
  nlinarith only [hpair,sq_nonneg (x i+x j-2*y)]

/-- Each pair of collinear sample values supplies a lower bound for
the modulus of their centered second power sum. Orientation, coincident
values and repeated points are all allowed. -/
theorem collinear_variance_pair_lower {m : ℕ} (hm : 0 < m) (v : Fin m → ℂ)
    (a b : ℂ) (x : Fin m → ℝ) (hv : ∀ i, v i=a+b*(x i:ℂ)) (i j : Fin m) :
    ‖v i-v j‖^2  ≤  2*‖centeredValueVariance v‖ := by
  let y := (∑ k, x k)/(m:ℝ)
  have hm₀ : (m:ℂ) ≠ 0 := by exact_mod_cast hm.ne'
  have hmean : (∑ k, v k)/(m:ℂ) = a+b*(y:ℂ) := by
    simp only [hv,sum_add_distrib,sum_const,card_univ,Fintype.card_fin,nsmul_eq_mul,←mul_sum,
      y,Complex.ofReal_div,Complex.ofReal_sum,Complex.ofReal_natCast]
    field_simp
  have hV : centeredValueVariance v = b^2 * ((∑ k, (x k-y)^2 : ℝ) : ℂ) := by
    unfold centeredValueVariance
    rw [hmean]
    simp only [Complex.ofReal_sum,mul_sum,Complex.ofReal_pow,Complex.ofReal_sub]
    apply sum_congr rfl
    intro k _
    rw [hv]
    ring
  have hdiff : v i-v j = b*((x i-x j:ℝ):ℂ) := by rw [hv,hv,Complex.ofReal_sub]; ring
  rw [hdiff,hV,norm_mul,norm_mul,norm_pow,Complex.norm_real,Complex.norm_real,
    Real.norm_eq_abs,Real.norm_eq_abs,mul_pow,sq_abs,
    abs_of_nonneg (sum_nonneg (fun k _ => sq_nonneg (x k-y)))]
  have h := mul_le_mul_of_nonneg_left (real_pair_sq_le_twice_sum x i j y) (sq_nonneg ‖b‖)
  linarith only [h]

theorem centeredValueVariance_eq {m : ℕ} (v : Fin m → ℂ) (hm : 0 < m) :
    centeredValueVariance v = (∑ i, (v i)^2) - (∑ i, v i)^2/(m:ℂ) := by
  let y := (∑ i, v i)/(m:ℂ)
  have he (i : Fin m) : (v i-y)^2 = (v i)^2 - (2*y)*v i + y^2 := by ring
  change (∑ i, (v i-y)^2) = _
  simp only [he,sum_add_distrib,sum_sub_distrib,←mul_sum,sum_const,card_univ,Fintype.card_fin,
    nsmul_eq_mul]
  have hm₀ : (m:ℂ) ≠ 0 := by exact_mod_cast hm.ne'
  dsimp only [y]
  field_simp
  ring

/-- The first two power sums of polynomial samples expressed in the power
sums of their arguments. The coefficients and values may be complex. -/
theorem polynomial_sample_power_sums {m : ℕ} (ξ v : Fin m → ℂ)
    (s : Finset ℕ) (b : ℕ → ℂ) (hv : ∀ i, v i=∑ j∈s, b j*ξ i^j) :
    (∑ i, v i) = (∑ j∈s, b j*(∑ i, ξ i^j)) ∧
    (∑ i, (v i)^2) = ∑ j∈s, ∑ k∈s, (b j*b k)*(∑ i, ξ i^(j+k)) := by
  constructor
  ·
    simp only [hv,mul_sum]
    rw [sum_comm]
  · have he (i : Fin m) : (v i)^2 = ∑ j∈s, ∑ k∈s, (b j*b k)*ξ i^(j+k) := by
      rw [hv,sq,sum_mul]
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


/-- The coefficient left at order j after subtracting z F'(z)/n. -/
def reducedCriticalCoeff (F : ℂ[X]) (n j : ℕ) : ℂ :=
  (1-(j:ℂ)/(n:ℂ))*F.coeff j

theorem critical_value_as_reduced_sum (F : ℂ[X]) {n : ℕ} (hn : 0 < n) (hd : F.natDegree=n)
    (ζ : ℂ) (hζ : IsCriticalPoint F ζ) :
    F.eval ζ-F.coeff 0 = ∑ j∈Ico 1 n, reducedCriticalCoeff F n j * ζ^j := by
  rw [sum_Ico_eq_sum_range]
  simpa only [reducedCriticalCoeff,Nat.add_comm 1] using
    eval_sub_constant_at_critical_point F n hn hd.le ζ hζ

private theorem first_derivative_eval_zero_iff (F : ℂ[X]) {n : ℕ} (hn : 0 < n)
    (hd : F.natDegree=n) (ζ : ℂ) :
    (monicIteratedDerivative F 1).eval ζ=0 ↔ IsCriticalPoint F ζ := by
  have hn₀ : (n:ℂ) ≠ 0 := by exact_mod_cast hn.ne'
  simp [monicIteratedDerivative,hd,hn₀,IsCriticalPoint]

private theorem critical_sample_coordinates (F : ℂ[X]) {n m : ℕ}
    (hn : 0 < n) (hd : F.natDegree=n) (ξ : Fin m → ℂ)
    (hξ : (List.ofFn ξ : Multiset ℂ)=(monicIteratedDerivative F 1).roots)
    (v₀ u : ℂ) (hcol : criticalValues F ⊆ Set.range (fun t : ℝ => v₀+u*(t:ℂ))) :
    ∃ x : Fin m → ℝ, ∀ i, F.eval (ξ i)-F.coeff 0=(v₀-F.coeff 0)+u*(x i:ℂ) := by
  have h (i : Fin m) := (first_derivative_eval_zero_iff F hn hd (ξ i)).mp
    (root_enumeration_eval_eq_zero _ ξ hξ i)
  have h' (i : Fin m) := hcol (show F.eval (ξ i)∈criticalValues F from ⟨_,h i,rfl⟩)
  choose x hx using h'
  exact ⟨x,fun i => by rw [←hx i]; ring⟩

theorem compact_diameter_pair (S : Set ℂ) (hS : IsCompact S) (hne : S.Nonempty) :
    ∃ v₁ ∈ S, ∃ v₂ ∈ S, ‖v₁ - v₂‖ = Metric.diam S := by
  obtain ⟨v, hv, hmax⟩ := (hS.prod hS).exists_isMaxOn (hne.prod hne)
    (continuous_fst.dist continuous_snd).continuousOn
  refine ⟨v.1, hv.1, v.2, hv.2, ?_⟩
  apply le_antisymm
  · simpa only [dist_eq_norm] using dist_le_diam_of_mem hS.isBounded hv.1 hv.2
  · apply diam_le_of_forall_dist_le (norm_nonneg _)
    intro x hx y hy
    simpa only [Set.mem_setOf_eq, dist_eq_norm] using! hmax (show (x, y) ∈ S ×ˢ S from ⟨hx, hy⟩)


theorem critical_sample_variance_lower (F : ℂ[X]) (n : ℕ) (hn : 2 ≤ n)
    (hF : F.Monic) (hd : F.natDegree=n) (hdiam : diam (criticalValues F)=2)
    (v₀ u : ℂ) (hu : u ≠ 0)
    (hcol : criticalValues F ⊆ Set.range (fun t : ℝ => v₀+u*(t:ℂ)))
    (ξ : Fin (n-1) → ℂ) (hξ : (List.ofFn ξ : Multiset ℂ)=(monicIteratedDerivative F 1).roots) :
    2  ≤  ‖centeredValueVariance (fun i => F.eval (ξ i)-F.coeff 0)‖ := by
  classical
  let P := monicIteratedDerivative F 1
  change (List.ofFn ξ : Multiset ℂ)=P.roots at hξ
  have hp : P.Monic := monicIteratedDerivative_monic F hF 1 (by omega)
  have hreached (ζ) (h : IsCriticalPoint F ζ) : ∃ i, ξ i=ζ := by
    have hz : ζ∈P.roots := (Polynomial.mem_roots hp.ne_zero).mpr
      ((first_derivative_eval_zero_iff F (by omega) hd ζ).mpr h)
    simpa only [←hξ,Multiset.mem_coe,List.mem_ofFn,Set.mem_range] using hz
  have hfinite : (criticalValues F).Finite := (Polynomial.finite_setOfPred_isRoot
      (derivative_ne_zero.mpr (by omega : F.natDegree  ≠  0))).image _
  have hne : (criticalValues F).Nonempty := by
    by_contra! h
    rw [h,Metric.diam_empty] at hdiam
    norm_num at hdiam
  obtain ⟨_,⟨ζ₁,hζ₁,rfl⟩,_,⟨ζ₂,hζ₂,rfl⟩,he⟩ :=
    compact_diameter_pair _ hfinite.isCompact hne
  obtain ⟨i,rfl⟩ := hreached ζ₁ hζ₁
  obtain ⟨j,rfl⟩ := hreached ζ₂ hζ₂
  let v (k : Fin (n-1)) := F.eval (ξ k)-F.coeff 0
  obtain ⟨x,hx⟩ := critical_sample_coordinates F (by omega) hd ξ hξ v₀ u hcol
  have hlow := collinear_variance_pair_lower (by omega : 0 < n-1) v (v₀-F.coeff 0) u x hx i j
  have hpdist : ‖v i-v j‖=2 := by
    dsimp only [v]
    rw [sub_sub_sub_cancel_right,he,hdiam]
  rw [hpdist] at hlow
  change 2  ≤  ‖centeredValueVariance v‖
  linarith only [hlow]


/-- The exact centered second power sum of the critical values from the
power sums of the critical points. The constant term cancels out. -/
def criticalVarianceFromSums (p : ℂ[X]) (n : ℕ) (S : ℕ → ℂ) : ℂ :=
  (∑ j∈Ico 1 n, ∑ k∈Ico 1 n, (reducedCriticalCoeff p n j * reducedCriticalCoeff p n k)*S (j+k)) -
  (∑ j∈Ico 1 n, reducedCriticalCoeff p n j * S j)^2 / ((n-1:ℕ):ℂ)

/-- The same complex power sums satisfy the signed Newton recurrence and
the geometric lower bound. Both statements use repeated critical points
with their algebraic multiplicities. -/
theorem exists_signed_critical_variance (p : ℂ[X]) (n : ℕ) (hn : 2 ≤ n) (hp : p.Monic)
    (hd : p.natDegree=n) (hdiam : diam (criticalValues p)=2)
    (w u : ℂ) (hu : u ≠ 0) (hcol : criticalValues p ⊆ Set.range (fun t : ℝ => w+u*(t:ℂ))) :
    ∃ S : ℕ → ℂ, (∀ k, 0 < k → S k = -(k:ℂ)*criticalNewtonCoeff p n k -
      ∑ j∈range (k-1), criticalNewtonCoeff p n (j+1)*S (k-(j+1))) ∧
      2  ≤  ‖criticalVarianceFromSums p n S‖ := by
  classical
  let P := monicIteratedDerivative p 1
  have hP : P.Monic := monicIteratedDerivative_monic p hp 1 (by omega)
  have hdeg : P.natDegree=n-1 := (monicIteratedDerivative_natDegree p hp 1 (by omega)).trans (by rw [hd])
  have hh := exists_root_enumeration P
  rw [hdeg] at hh
  obtain ⟨ξ,hξ⟩ := hh
  let S (j : ℕ) : ℂ := ∑ i, ξ i^j
  let v (i : Fin (n-1)) := p.eval (ξ i)-p.coeff 0
  have hcrit (i : Fin (n-1)) : IsCriticalPoint p (ξ i) := by
    have h := root_enumeration_eval_eq_zero P ξ hξ i
    have hpos : (n:ℂ) ≠ 0 := by exact_mod_cast (by omega : n ≠ 0)
    simpa [P,monicIteratedDerivative,hd,hpos,IsCriticalPoint] using h
  refine ⟨S,?_,?_⟩
  · intro k hk
    have h := signed_root_power_sum P hP (n-1) hdeg ξ hξ k hk
    simpa only [P,S,descendingCoeff_monic_derivative p n (by omega) hd] using h
  · obtain ⟨h₁,h₂⟩ := polynomial_sample_power_sums ξ v (Ico 1 n) (reducedCriticalCoeff p n)
      (fun i => critical_value_as_reduced_sum p (by omega) hd _ (hcrit i))
    have h := critical_sample_variance_lower p n hn hp hd hdiam w u hu hcol ξ hξ
    change 2  ≤  ‖centeredValueVariance v‖ at h
    rwa [centeredValueVariance_eq v (by omega),h₁,h₂] at h


end EHP
namespace EHP.Certificates

/-- The labels in a term record its variables with repetitions. -/
def variancePolynomialValue {ι K : Type*} [Field K] [CharZero K]
    (c : ι → K) : List (ℚ × List ι) → K
  | [] => 0
  | (a,js)::terms => (a:K)*(js.map c).prod + variancePolynomialValue c terms

def variancePolynomialMajorant {ι : Type*} (C : ι → ℚ) : List (ℚ × List ι) → ℚ
  | [] => 0
  | (a,js)::terms => |a| * (js.map C).prod + variancePolynomialMajorant C terms

/-- Take absolute values after collecting equal monomials in the complex
variance polynomial. The upper bound is a finite rational calculation. -/
theorem norm_variancePolynomialValue_le {ι : Type*} (c : ι → ℂ) (C : ι → ℚ)
    (h : ∀ j, ‖c j‖  ≤  (C j:ℝ)) (terms : List (ℚ × List ι)) :
    ‖variancePolynomialValue c terms‖  ≤  (variancePolynomialMajorant C terms:ℝ) := by
  have product_bound (js : List ι) : ‖(js.map c).prod‖  ≤  ((js.map C).prod:ℚ) := by
    induction js with
    | nil => simp
    | cons j tail ih =>
      simp only [List.map_cons,List.prod_cons,norm_mul,Rat.cast_mul]
      exact mul_le_mul (h j) ih (norm_nonneg _) ((norm_nonneg _).trans (h j))
  induction terms with
  | nil => simp [variancePolynomialValue,variancePolynomialMajorant]
  | cons t terms ih =>
    obtain ⟨a,js⟩ := t
    refine (norm_add_le _ _).trans ?_
    simp only [variancePolynomialMajorant,Rat.cast_add,Rat.cast_mul,Rat.cast_abs,
      norm_mul,Complex.norm_ratCast]
    exact add_le_add (mul_le_mul_of_nonneg_left (product_bound js) (abs_nonneg _)) ih


namespace SignedVariance


def terms7 : List (ℚ × List (Fin 5)) :=
  [(-72/49, [0,0,4]),
   (-180/49, [0,1,3]),
   (-96/49, [0,2,2]),
   (-100/49, [1,1,2]),
   (760/343, [0,2,4,4]),
   (792/343, [0,3,3,4]),
   (820/1029, [1,1,4,4]),
   (1396/343, [1,2,3,4]),
   (288/343, [1,3,3,3]),
   (288/343, [2,2,2,4]),
   (276/343, [2,2,3,3]),
   (-1000/2401, [0,4,4,4,4]),
   (-9400/7203, [1,3,4,4,4]),
   (-2200/2401, [2,2,4,4,4]),
   (-5360/2401, [2,3,3,4,4]),
   (-1152/2401, [3,3,3,3,4]),
   (5000/16807, [2,4,4,4,4,4]),
   (29500/50421, [3,3,4,4,4,4]),
   (-25000/823543, [4,4,4,4,4,4,4])]

set_option maxRecDepth 6000 in
set_option maxHeartbeats 10000000 in
theorem expansion7 (p : ℂ[X]) (hc : p.coeff 6=0) (S : ℕ → ℂ)
    (hs : ∀ k, 0 < k → S k= -(k:ℂ)*criticalNewtonCoeff p 7 k -
      ∑ j∈range (k-1), criticalNewtonCoeff p 7 (j+1)*S (k-(j+1))) :
    criticalVarianceFromSums p 7 S =
      variancePolynomialValue (fun i : Fin 5 => p.coeff (i.val+1)) terms7 := by
  have s1 := hs 1 (by decide)
  have s2 := hs 2 (by decide)
  have s3 := hs 3 (by decide)
  have s4 := hs 4 (by decide)
  have s5 := hs 5 (by decide)
  have s6 := hs 6 (by decide)
  have s7 := hs 7 (by decide)
  have s8 := hs 8 (by decide)
  have s9 := hs 9 (by decide)
  have s10 := hs 10 (by decide)
  norm_num [criticalNewtonCoeff,Finset.sum_range_succ,hc] at s1 s2 s3 s4 s5 s6 s7 s8 s9 s10
  norm_num [criticalVarianceFromSums,reducedCriticalCoeff,Finset.sum_Ico_eq_sum_range,
    Finset.sum_range_succ,hc,terms7,variancePolynomialValue,List.prod_cons]
  simp only [s10,s9,s8,s7,s6,s5,s4,s3,s2,s1]
  ring


end SignedVariance
end EHP.Certificates
open EHP.Certificates
namespace EHP

/-- If allowing the linear coefficient its proposed bound would place the
entire variance polynomial below two, that coefficient exceeds the bound. -/
private theorem linear_lower_of_variance {k : ℕ} (p : ℂ[X]) (C : Fin (k+1) → ℚ)
    (terms : List (ℚ × List (Fin (k+1))))
    (hlower : 2  ≤  ‖variancePolynomialValue (fun i : Fin (k+1) => p.coeff (i.val+1)) terms‖)
    (hupper : variancePolynomialMajorant C terms < 2)
    (hcap : ∀ i : Fin (k+1), i  ≠  0 → ‖p.coeff (i.val+1)‖  ≤  (C i : ℝ)) :
    (C 0 : ℝ) < ‖p.coeff 1‖ := by
  by_contra! h₁
  have hall (i : Fin (k+1)) : ‖p.coeff (i.val+1)‖  ≤  (C i : ℝ) := by
    by_cases hi : i = 0
    · subst i; simpa using h₁
    · exact hcap i hi
  have h := hlower.trans (norm_variancePolynomialValue_le _ C hall terms)
  exact (not_lt_of_ge h) (by exact_mod_cast hupper)

theorem septic_linear_lower_of_variance_caps (p : ℂ[X]) (hp : p.Monic)
    (hd : p.natDegree = 7) (hc : IsCentered p) (hdiam : diam (criticalValues p) = 2)
    (v a : ℂ) (ha : a  ≠  0) (hcol : criticalValues p ⊆ range (fun t : ℝ => v+a*(t:ℂ)))
    (C : Fin 5 → ℚ) (hupper : variancePolynomialMajorant C SignedVariance.terms7 < 2)
    (hcap : ∀ i : Fin 5, i  ≠  0 → ‖p.coeff (i.val+1)‖  ≤  (C i : ℝ)) :
    (C 0 : ℝ) < ‖p.coeff 1‖ := by
  obtain ⟨S,hS,hV⟩ := exists_signed_critical_variance p 7 (by decide) hp hd hdiam v a ha hcol
  have hc' : p.coeff 6 = 0 := by simpa only [IsCentered,hd] using hc
  rw [SignedVariance.expansion7 p hc' S hS] at hV
  exact linear_lower_of_variance (k:=4) p C _ hV hupper hcap

def caps (i : Fin 5) : ℚ := [23/32,159/500,27/100,33/50,1/2][i.val]!
theorem bound_caps : variancePolynomialMajorant caps SignedVariance.terms7 < 2 := by
  decide +kernel
end EHP

open EHP in
theorem OMA.solution : OMA.R_Erdos114_erdos_114_R1_H2_R1_H4_R2_H3_R1_H4_R1_H3_R1.H2 := by
  intro F hF hd hc hdiam hcol h2 h3 h4 h5
  have hcenter : IsCentered F := by simpa [IsCentered,hd] using hc
  have hcol' : criticalValues F ⊆ Set.range (fun t : ℝ => (0:ℂ)+1*(t:ℂ)) := by
    change F.eval '' {z : ℂ | F.derivative.IsRoot z} ⊆ _
    simpa only [one_mul,zero_add] using hcol
  have cap : ∀ i : Fin 5, i  ≠  0 → ‖F.coeff (i.val+1)‖  ≤  (caps i:ℝ) := by
    intro i hi
    fin_cases i
    · exact (hi rfl).elim
    · norm_num [caps]; exact h2
    · norm_num [caps]; exact h3
    · norm_num [caps]; exact h4
    · norm_num [caps]; exact h5
  have h := septic_linear_lower_of_variance_caps F hF hd hcenter hdiam 0 1 one_ne_zero hcol' caps bound_caps cap
  simpa [caps] using h
