import OMAReductions.R_oeis_a374242_R1

/-! Small odd determinants for A374242, following the supplied H1 hand proof.
The predicted moments, finite-difference basis and triangular blocks reuse the H2 proof. -/

open scoped BigOperators
open Matrix OMA.S_oeis_a374242
open Finset

noncomputable section

namespace A374242H1

private def profile (k : ℤ) : ℤ :=
  1 + (k / 2) ^ 2 + (k % 2) * (k / 2)

private theorem profile_even (k : ℤ) : profile (-k) = profile k := by
  unfold profile
  by_cases h : k % 2 = 0
  · have e : (-k) % 2 = 0 := by omega
    have q : (-k) / 2 = -(k / 2) := by omega
    rw [e, q, h]
    ring
  · have e : (-k) % 2 = 1 := by omega
    have q : (-k) / 2 = -(k / 2) - 1 := by omega
    rw [e, q, show k % 2 = 1 by omega]
    ring

private theorem profile_diff (k : ℤ) :
    profile (k+1) - 2*profile k + profile (k-1) = k % 2 := by
  unfold profile
  by_cases h : k % 2 = 0
  · rw [h, show (k+1)%2=1 by omega, show (k-1)%2=1 by omega,
      show (k+1)/2=k/2 by omega, show (k-1)/2=k/2-1 by omega]
    ring
  · rw [show k%2=1 by omega, show (k+1)%2=0 by omega, show (k-1)%2=0 by omega,
      show (k+1)/2=k/2+1 by omega, show (k-1)/2=k/2 by omega]
    ring

private def predicted (d : ℤ) (B : ℤ → ℤ) (k : ℤ) : ℤ :=
  let j := k % d
  let l := k / d
  if j = 0 then profile l else B j + l * (B j - B (d-j))

private theorem predicted_at (d : ℤ) (B : ℤ → ℤ) (hd : 0 < d) (l j : ℤ)
    (hj : 0 ≤ j) (hj' : j < d) :
    predicted d B (l*d+j) = if j=0 then profile l else B j + l*(B j-B (d-j)) := by
  have hm : (l*d+j)%d = j := by
    rw [add_comm, Int.add_mul_emod_self_right, Int.emod_eq_of_lt hj hj']
  have hq : (l*d+j)/d = l := by
    have := Int.emod_add_mul_ediv (l*d+j) d
    rw [hm] at this
    apply mul_left_cancel₀ (show d ≠ 0 by omega)
    linear_combination this
  simp [predicted, hm, hq]

private theorem predicted_shift (d : ℤ) (B : ℤ → ℤ) (hd : 0 < d) (k m : ℤ) :
    predicted d B (k+m*d) =
      if k%d=0 then profile (k/d+m)
      else B (k%d)+(k/d+m)*(B (k%d)-B (d-k%d)) := by
  have e : k+m*d = (k/d+m)*d+k%d := by
    have := Int.emod_add_mul_ediv k d
    linear_combination -this
  rw [e, predicted_at d B hd _ _ (Int.emod_nonneg _ (ne_of_gt hd)) (Int.emod_lt_of_pos _ hd)]

private theorem predicted_even (d : ℤ) (B : ℤ → ℤ) (hd : 0 < d) (k : ℤ) :
    predicted d B (-k) = predicted d B k := by
  have hk := Int.emod_add_mul_ediv k d
  have hj := Int.emod_nonneg k (ne_of_gt hd)
  have hj' := Int.emod_lt_of_pos k hd
  by_cases h : k%d=0
  · have e : -k = (-(k/d))*d+0 := by rw [h] at hk; linear_combination hk
    rw [e, predicted_at d B hd _ 0 (by omega) hd]
    simp [predicted, h, profile_even]
  · have e : -k = (-(k/d)-1)*d+(d-k%d) := by linear_combination hk
    rw [e, predicted_at d B hd _ _ (by omega) (by omega)]
    simp only [if_neg (show d-k%d ≠ 0 by omega), predicted, if_neg h,
      show d-(d-k%d)=k%d by omega]
    ring

private theorem predicted_second (d : ℤ) (B : ℤ → ℤ) (hd : 0 < d) (k : ℤ) :
    predicted d B (k+d) - 2*predicted d B k + predicted d B (k-d) =
      if k%d=0 then (k/d)%2 else 0 := by
  have h₁ := predicted_shift d B hd k 1
  have h₂ := predicted_shift d B hd k (-1)
  rw [one_mul] at h₁
  rw [neg_one_mul, ← sub_eq_add_neg, ← sub_eq_add_neg] at h₂
  rw [h₁, h₂]
  unfold predicted
  dsimp only
  split_ifs <;> first | exact profile_diff _ | ring

private theorem predicted_fourth (d : ℤ) (B : ℤ → ℤ) (hd : 0 < d) (k : ℤ) :
    predicted d B (k+3*d) - predicted d B (k+2*d) -
      predicted d B (k+d) + predicted d B k = if k%d=0 then 1 else 0 := by
  have hdif₁ := predicted_second d B hd (k+2*d)
  have hdif₂ := predicted_second d B hd (k+d)
  have hmod (m : ℤ) : (k+m*d)%d=k%d := Int.add_mul_emod_self_right ..
  rw [hmod] at hdif₁
  rw [show k+d=k+1*d by ring, hmod] at hdif₂
  rw [show (k+2*d)/d=k/d+2 by exact Int.add_mul_ediv_right _ _ (ne_of_gt hd)] at hdif₁
  rw [show (k+1*d)/d=k/d+1 by exact Int.add_mul_ediv_right _ _ (ne_of_gt hd)] at hdif₂
  rw [show k+2*d+d=k+3*d by ring, show k+2*d-d=k+d by ring] at hdif₁
  rw [show k+1*d+d=k+2*d by ring, show k+1*d-d=k by ring, one_mul] at hdif₂
  by_cases h : k%d=0 <;> simp [h] at hdif₁ hdif₂ ⊢ <;> omega


private abbrev Vec := ℕ →₀ ℤ
private abbrev Kernel := ℕ → ℕ → ℤ

private def e (i : ℕ) : Vec := Finsupp.single i 1
private def D (d i : ℕ) : Vec := e (i+d) - e i
private def W (d i : ℕ) : Vec := D d (i+2*d) - D d i
private def V (d i : ℕ) : Vec := W d (i+d) - W d i

private def pair (K : Kernel) (u v : Vec) : ℤ :=
  u.sum fun i x => x * (v.sum fun j y => K i j * y)

private theorem pair_apply (K : Kernel) (u v : Vec) :
    pair K u v = ∑ i ∈ u.support, ∑ j ∈ v.support, u i * (K i j * v j) := by
  simp only [pair, Finsupp.sum, Finset.mul_sum]

private theorem pair_sub_left (K : Kernel) (u v w : Vec) :
    pair K (u-v) w = pair K u w - pair K v w := by
  simp only [pair]
  exact Finsupp.sum_sub_index fun _ _ _ => sub_mul ..

private theorem pair_sub_right (K : Kernel) (u v w : Vec) :
    pair K u (v-w) = pair K u v - pair K u w := by
  simp only [pair]
  have h (i : ℕ) :
      ((v-w).sum fun j y => K i j*y) =
        (v.sum fun j y => K i j*y) - (w.sum fun j y => K i j*y) :=
    Finsupp.sum_sub_index fun _ _ _ => mul_sub ..
  simp only [h, mul_sub]
  exact Finset.sum_sub_distrib (G := ℤ) (s := u.support) _ _

private theorem pair_symm (K : Kernel) (h : ∀ i j, K i j = K j i) (u v : Vec) :
    pair K u v = pair K v u := by
  rw [pair_apply, pair_apply, Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro j _
  apply Finset.sum_congr rfl
  intro i _
  rw [h i j]
  ring

private theorem pair_e (K : Kernel) (i j : ℕ) : pair K (e i) (e j) = K i j := by
  simp [pair, e, Finsupp.sum_single_index]

private theorem pair_congr (K L : Kernel) (u v : Vec)
    (h : ∀ i ∈ u.support, ∀ j ∈ v.support, K i j = L i j) :
    pair K u v = pair L u v := by
  simp only [pair_apply]
  exact Finset.sum_congr rfl fun i hi =>
    Finset.sum_congr rfl fun j hj => by rw [h i hi j hj]

private theorem pair_add_kernel (K L : Kernel) (u v : Vec) :
    pair (fun i j => K i j + L i j) u v = pair K u v + pair L u v := by
  simp only [pair_apply, add_mul, mul_add, Finset.sum_add_distrib]

private def prediction (d : ℕ) (B : ℤ → ℤ) : Kernel :=
  fun i j => predicted d B ((j : ℤ)-i)

private theorem prediction_symm (d : ℕ) (B : ℤ → ℤ) (hd : 0 < d) (i j : ℕ) :
    prediction d B i j = prediction d B j i := by
  unfold prediction
  rw [show (j : ℤ)-i = -((i : ℤ)-j) by ring]
  exact predicted_even d B (by exact_mod_cast hd) _

private theorem e_W (d : ℕ) (B : ℤ → ℤ) (hd : 0 < d) (i j : ℕ) :
    pair (prediction d B) (e i) (W d j) = if i%d=j%d then 1 else 0 := by
  simp only [W, D, pair_sub_right, pair_e, prediction, Nat.cast_add, Nat.cast_mul, Nat.cast_ofNat]
  have h₁ : (j:ℤ)+2*d+d-i = (j-i)+3*d := by ring
  have h₂ : (j:ℤ)+2*d-i = (j-i)+2*d := by ring
  have h₃ : (j:ℤ)+d-i = (j-i)+d := by ring
  rw [h₁, h₂, h₃]
  have hm : ((j:ℤ)-i)%(d:ℤ)=0 ↔ i%d=j%d := by
    rw [← Int.emod_eq_emod_iff_emod_sub_eq_zero, ← Int.natCast_mod, ← Int.natCast_mod,
      Nat.cast_inj, eq_comm]
  have hh := predicted_fourth d B (by exact_mod_cast hd) ((j:ℤ)-i)
  simp only [hm] at hh
  linear_combination hh

private theorem D_D (d : ℕ) (B : ℤ → ℤ) (hd : 0 < d) (i j : ℕ) :
    pair (prediction d B) (D d i) (D d j) =
      -(if ((j:ℤ)-i)%d=0 then (((j:ℤ)-i)/d)%2 else 0) := by
  simp only [D, pair_sub_left, pair_sub_right, pair_e, prediction, Nat.cast_add]
  rw [show (j:ℤ)+d-(i+d) = j-i by ring,
    show (j:ℤ)-(i+d) = j-i-d by ring, show (j:ℤ)+d-i = j-i+d by ring]
  linear_combination -(predicted_second d B (by exact_mod_cast hd) ((j:ℤ)-i))

private theorem D_W (d : ℕ) (B : ℤ → ℤ) (hd : 0 < d) (i j : ℕ) :
    pair (prediction d B) (D d i) (W d j) = 0 := by
  rw [D, pair_sub_left, e_W d B hd, e_W d B hd]
  simp

private theorem W_W (d : ℕ) (B : ℤ → ℤ) (hd : 0 < d) (i j : ℕ) :
    pair (prediction d B) (W d i) (W d j) = 0 := by
  rw [W, pair_sub_left, D_W d B hd, D_W d B hd, sub_zero]

private theorem pair_V (d : ℕ) (B : ℤ → ℤ) (hd : 0 < d) (u : Vec) (j : ℕ) :
    pair (prediction d B) u (V d j) = 0 := by
  simp only [pair]
  apply Finset.sum_eq_zero
  intro i _
  suffices (V d j).sum (fun k y => prediction d B i k * y) = 0 by simp [this]
  have hh : pair (prediction d B) (e i) (V d j) = 0 := by
    rw [V, pair_sub_right, e_W d B hd, e_W d B hd]
    simp
  simpa [pair, e, Finsupp.sum_single_index] using hh


private def supported (u : Vec) (a b : ℕ) : Prop :=
  ∀ k ∈ u.support, a ≤ k ∧ k ≤ b

private theorem supported.weaken {u : Vec} {a b c f : ℕ} (h : supported u a b)
    (ha : c ≤ a) (hb : b ≤ f) : supported u c f :=
  fun k hk => ⟨ha.trans (h k hk).1, (h k hk).2.trans hb⟩

private theorem supported.sub {u v : Vec} {a b : ℕ}
    (hu : supported u a b) (hv : supported v a b) : supported (u-v) a b := by
  intro k hk
  by_cases hku : k ∈ u.support
  · exact hu k hku
  · apply hv k
    by_contra hkv
    rw [Finsupp.mem_support_iff, Finsupp.sub_apply,
      Finsupp.notMem_support_iff.mp hku, Finsupp.notMem_support_iff.mp hkv, sub_zero] at hk
    exact hk rfl

private theorem e_supported (i : ℕ) : supported (e i) i i := by
  intro k hk
  have : k = i := by simpa [e] using hk
  omega

private theorem D_supported (d i : ℕ) : supported (D d i) i (i+d) :=
  ((e_supported _).weaken (by omega) (by omega)).sub
    ((e_supported _).weaken (by omega) (by omega))

private theorem W_supported (d i : ℕ) : supported (W d i) i (i+3*d) :=
  ((D_supported _ _).weaken (by omega) (by omega)).sub
    ((D_supported _ _).weaken (by omega) (by omega))

private theorem V_supported (d i : ℕ) : supported (V d i) i (i+4*d) :=
  ((W_supported _ _).weaken (by omega) (by omega)).sub
    ((W_supported _ _).weaken (by omega) (by omega))

private theorem e_top (i : ℕ) : e i i = 1 := by simp [e]

private theorem D_top (d i : ℕ) (hd : 0 < d) : D d i (i+d) = 1 := by
  simp (disch := omega) [D, e]

private theorem W_top (d i : ℕ) (hd : 0 < d) : W d i (i+3*d) = 1 := by
  simp (disch := omega) [W, D, e, show i+2*d+d=i+3*d by omega]

private theorem V_top (d i : ℕ) (hd : 0 < d) : V d i (i+4*d) = 1 := by
  simp (disch := omega) [V, W, D, e,
    show i+d+2*d+d=i+4*d by omega]

private theorem V_bottom (d i : ℕ) (hd : 0 < d) : V d i i = -1 := by
  simp (disch := omega) [V, W, D, e]

/-- Index the difference vectors by the last coordinate in their support. -/
private def basisVec (d k : ℕ) : Vec :=
  if k < d then e k
  else if k < 2*d then D d (k-d)
  else if k < 3*d then D d (k-d)
  else if k < 4*d then W d (k-3*d)
  else V d (k-4*d)

private theorem basis_x (d i : ℕ) (hi : i < d) : basisVec d i = e i := by
  simp [basisVec, hi]

private theorem basis_p (d i : ℕ) (hi : i < d) : basisVec d (i+d) = D d i := by
  simp [basisVec, if_pos (show i+d<2*d by omega)]

private theorem basis_q (d i : ℕ) (hi : i < d) : basisVec d (i+2*d) = D d (i+d) := by
  simp [basisVec, if_neg (show ¬i+2*d<d by omega),
    if_pos (show i+2*d<3*d by omega), show i+2*d-d=i+d by omega]

private theorem basis_w (d i : ℕ) (hi : i < d) : basisVec d (i+3*d) = W d i := by
  simp [basisVec, if_neg (show ¬i+3*d<d by omega), if_neg (show ¬i+3*d<2*d by omega),
    if_pos (show i+3*d<4*d by omega)]

private theorem basis_v (d i : ℕ) : basisVec d (i+4*d) = V d i := by
  simp [basisVec, if_neg (show ¬i+4*d<d by omega), if_neg (show ¬i+4*d<2*d by omega),
    if_neg (show ¬i+4*d<3*d by omega)]

private theorem basis_supported (d k : ℕ) : supported (basisVec d k) 0 k := by
  unfold basisVec
  split_ifs
  · exact (e_supported _).weaken (by omega) (by omega)
  · exact (D_supported _ _).weaken (by omega) (by omega)
  · exact (D_supported _ _).weaken (by omega) (by omega)
  · exact (W_supported _ _).weaken (by omega) (by omega)
  · exact (V_supported _ _).weaken (by omega) (by omega)

private theorem basis_top (d k : ℕ) (hd : 0 < d) : basisVec d k k = 1 := by
  unfold basisVec
  split_ifs
  · exact e_top _
  · simpa only [show k-d+d=k by omega] using D_top d (k-d) hd
  · simpa only [show k-d+d=k by omega] using D_top d (k-d) hd
  · simpa only [show k-3*d+3*d=k by omega] using W_top d (k-3*d) hd
  · simpa only [show k-4*d+4*d=k by omega] using V_top d (k-4*d) hd

private def toeplitz (a : ℕ → ℤ) : Kernel :=
  fun i j => a (((j:ℤ)-i).natAbs)

private theorem toeplitz_symm (a : ℕ → ℤ) (i j : ℕ) : toeplitz a i j = toeplitz a j i := by
  unfold toeplitz
  rw [show (j:ℤ)-i = -((i:ℤ)-j) by ring, Int.natAbs_neg]

private theorem abs_dist_bound {i j a b : ℕ} (hia : a ≤ i) (hib : i ≤ b)
    (hja : a ≤ j) (hjb : j ≤ b) : ((j:ℤ)-i).natAbs ≤ b-a := by omega

private theorem agrees_on_ball (d : ℕ) (B : ℤ → ℤ) (hd : 0 < d) (a : ℕ → ℤ) (m : ℕ)
    (ha : ∀ k < m, a k = predicted d B k) {i j : ℕ} (h : ((j:ℤ)-i).natAbs < m) :
    toeplitz a i j = prediction d B i j := by
  rw [toeplitz, prediction, ha _ h, Int.natCast_natAbs]
  by_cases hsgn : 0 ≤ (j:ℤ)-i
  · rw [abs_of_nonneg hsgn]
  · rw [abs_of_neg (by omega), predicted_even d B (by exact_mod_cast hd)]

private theorem pair_agrees (d : ℕ) (B : ℤ → ℤ) (hd : 0 < d) (a : ℕ → ℤ) (m : ℕ)
    (ha : ∀ k < m, a k = predicted d B k) {u v : Vec} {lo hi : ℕ}
    (hu : supported u lo hi) (hv : supported v lo hi) (hspan : hi-lo < m) :
    pair (toeplitz a) u v = pair (prediction d B) u v := by
  apply pair_congr
  intro i hi' j hj'
  exact agrees_on_ball d B hd a m ha
    ((abs_dist_bound (hu i hi').1 (hu i hi').2 (hv j hj').1 (hv j hj').2).trans_lt hspan)

private theorem pair_corner (c : ℤ) (i j : ℕ) (u v : Vec) :
    pair (fun k l => if k=i ∧ l=j then c else 0) u v = u i * (c * v j) := by
  simp only [pair_apply, ite_and, ite_mul, zero_mul, mul_ite, mul_zero, Finset.sum_ite_eq',
    Finset.sum_ite_irrel]
  by_cases hi : i ∈ u.support <;> by_cases hj : j ∈ v.support <;>
    simp_all

private theorem V_pair_border (d h : ℕ) (B : ℤ → ℤ) (hd : 0 < d) (a : ℕ → ℤ)
    (ha : ∀ k < 4*d+h, a k = predicted d B k) {i j : ℕ}
    (hi : i < h) (hj : j < h) (hji : j ≤ i) :
    pair (toeplitz a) (V d i) (V d (h+j)) =
      if i=j then -(a (4*d+h)-predicted d B (4*d+h : ℕ)) else 0 := by
  obtain (hji' | heq) := lt_or_eq_of_le hji
  · rw [if_neg (by omega)]
    rw [pair_agrees d B hd a _ ha (lo := i) (hi := h+j+4*d) ((V_supported d i).weaken (by omega) (by omega :
      i+4*d ≤ h+j+4*d)) ((V_supported d (h+j)).weaken (by omega) le_rfl)
      (by omega), pair_V d B hd]
  · subst j
    rw [if_pos rfl]
    let c := a (4*d+h)-predicted d B (4*d+h : ℕ)
    let L : Kernel := fun k l => if k=i ∧ l=h+i+4*d then c else 0
    have eqpair : pair (toeplitz a) (V d i) (V d (h+i)) =
        pair (fun k l => prediction d B k l + L k l) (V d i) (V d (h+i)) := by
      apply pair_congr
      intro k hk l hl
      have ⟨hklo, hkhi⟩ := V_supported d i k hk
      have ⟨hllo, hlhi⟩ := V_supported d (h+i) l hl
      by_cases he : k=i ∧ l=h+i+4*d
      · obtain ⟨hk', hl'⟩ := he
        rw [hk', hl']
        have he'' : ((↑(h+i+4*d):ℤ)-↑i) = ↑(4*d+h : ℕ) := by push_cast; ring
        simp only [toeplitz, prediction, he'', Int.natAbs_natCast, L, and_self, if_true, c]
        ring
      · rw [show L k l = 0 from if_neg he, add_zero]
        apply agrees_on_ball d B hd a _ ha
        omega
    rw [eqpair, pair_add_kernel, pair_V d B hd, zero_add]
    change pair (fun k l => if k=i ∧ l=h+i+4*d then c else 0) _ _ = -c
    rw [pair_corner, V_bottom d i hd, V_top d (h+i) hd]
    ring

private theorem pair_matrix {n : ℕ} (K : Kernel) (u v : Vec)
    (hu : ∀ k ∈ u.support, k < n) (hv : ∀ k ∈ v.support, k < n) :
    pair K u v = ∑ i : Fin n, ∑ j : Fin n, u i * (K i j * v j) := by
  rw [pair_apply, Fin.sum_univ_eq_sum_range (fun i => ∑ j : Fin n, u i * (K i j * v j))]
  have eqsum (i : ℕ) : (∑ j ∈ v.support, u i * (K i j * v j)) =
      ∑ j : Fin n, u i * (K i j * v j) := by
    rw [Fin.sum_univ_eq_sum_range (fun j => u i * (K i j * v j))]
    apply Finset.sum_subset (fun j hj => Finset.mem_range.mpr (hv j hj))
    intro j _ hj
    simp [Finsupp.notMem_support_iff.mp hj]
  simp_rw [eqsum]
  apply Finset.sum_subset (fun i hi => Finset.mem_range.mpr (hu i hi))
  intro i _ hi
  simp [Finsupp.notMem_support_iff.mp hi]


private theorem D_D_small (d : ℕ) (B : ℤ → ℤ) (hd : 0 < d) (i j : ℕ)
    (hi : i < d) (hj : j < d) :
    pair (prediction d B) (D d i) (D d j) = 0 := by
  rw [D_D d B hd]
  have hm : ((j:ℤ)-i)%d=0 ↔ i=j := by
    rw [← Int.emod_eq_emod_iff_emod_sub_eq_zero,
      Int.emod_eq_of_lt (by omega) (by omega : (j:ℤ)<d),
      Int.emod_eq_of_lt (by omega) (by omega : (i:ℤ)<d)]
    omega
  by_cases he : i=j
  · subst j
    simp
  · rw [if_neg (mt hm.mp he), neg_zero]

private theorem D_D_neighbor (d : ℕ) (B : ℤ → ℤ) (hd : 0 < d) (i j : ℕ)
    (hi : i < d) (hj : j < d) :
    pair (prediction d B) (D d (i+d)) (D d j) = if i=j then -1 else 0 := by
  rw [D_D d B hd]
  push_cast
  rw [show (j:ℤ)-(i+d) = (j-i)+(-1)*d by ring, Int.add_mul_emod_self_right]
  have hm : ((j:ℤ)-i)%d=0 ↔ i=j := by
    rw [← Int.emod_eq_emod_iff_emod_sub_eq_zero,
      Int.emod_eq_of_lt (by omega) (by omega : (j:ℤ)<d),
      Int.emod_eq_of_lt (by omega) (by omega : (i:ℤ)<d)]
    omega
  by_cases he : i=j
  · subst j
    have hh : ((-1:ℤ)*(d:ℤ))/d=-1 := Int.mul_ediv_cancel _ (by omega)
    simp only [sub_self, zero_add, hh, Int.zero_emod, if_true]
    decide
  · rw [if_neg (mt hm.mp he), if_neg he, neg_zero]

private def leftIndex (d h k : ℕ) : ℕ :=
  if k < d then k+2*d else if k < 2*d then k-d else k-2*d+h+4*d

private def rightIndex (d k : ℕ) : ℕ :=
  if k < d then k+d else if k < 2*d then k-d+3*d else k-2*d+4*d

private def gramOrder (d h : ℕ) :
    Fin (2*d+h) ⊕ Fin (2*d+h) ≃ Fin (4*d+2*h) := by
  let f : Fin (2*d+h) ⊕ Fin (2*d+h) → Fin (4*d+2*h) :=
    Sum.elim (fun i => ⟨leftIndex d h i, by unfold leftIndex; split_ifs <;> omega⟩)
      (fun i => ⟨rightIndex d i, by unfold rightIndex; split_ifs <;> omega⟩)
  refine Equiv.ofBijective f ((Fintype.bijective_iff_injective_and_card f).2 ⟨?_, ?_⟩)
  · intro x y he
    have hv := congrArg Fin.val he
    rcases x with i|i <;> rcases y with j|j <;>
      simp only [f, Sum.elim_inl, Sum.elim_inr, leftIndex, rightIndex] at hv
    · exact congrArg Sum.inl (Fin.ext (by split_ifs at hv <;> omega))
    · exfalso; split_ifs at hv <;> omega
    · exfalso; split_ifs at hv <;> omega
    · exact congrArg Sum.inr (Fin.ext (by split_ifs at hv <;> omega))
  · simp
    omega

set_option maxHeartbeats 2000000 in
private theorem even_blocks (d h : ℕ) (B : ℤ → ℤ) (hd : 0 < d) (a : ℕ → ℤ)
    (ha : ∀ k < 4*d+h, a k = predicted d B k) :
    let t := 2*d+h
    let g (i j : ℕ) := pair (toeplitz a) (basisVec d i) (basisVec d j)
    let L : Matrix (Fin t) (Fin t) ℤ := Matrix.of fun i j => g (leftIndex d h i) (rightIndex d j)
    (∀ i j : Fin t, g (rightIndex d i) (rightIndex d j) = 0) ∧
    L.det = (-1)^d * (-(a (4*d+h)-predicted d B (4*d+h : ℕ)))^h := by
  classical
  let t := 2*d+h
  let g (i j : ℕ) := pair (toeplitz a) (basisVec d i) (basisVec d j)
  have hsym (i j : ℕ) : g i j = g j i := pair_symm _ (toeplitz_symm a) _ _
  have hcentral (i j : ℕ) (hi : i < 4*d) (hj : j < 4*d) :
      g i j = pair (prediction d B) (basisVec d i) (basisVec d j) :=
    pair_agrees d B hd a _ ha ((basis_supported _ _).weaken le_rfl (show i ≤ 4*d-1 by omega))
      ((basis_supported _ _).weaken le_rfl (show j ≤ 4*d-1 by omega)) (by omega)
  have hearly (i j : ℕ) (hi : i < 4*d+h) (hj : j < h) : g i (j+4*d) = 0 := by
    unfold g
    rw [basis_v d j]
    rw [pair_agrees d B hd a _ ha (lo := 0) (hi := 4*d+h-1)
      ((basis_supported d i).weaken le_rfl (by omega))
      ((V_supported d j).weaken (by omega) (by omega)) (by omega), pair_V d B hd]
  have Ycentral (i : ℕ) (hi : i < 2*d) : rightIndex d i < 4*d := by
    unfold rightIndex
    split_ifs <;> omega
  have Yearly (i : ℕ) (hi : 2*d ≤ i) : rightIndex d i = i-2*d+4*d := by
    rw [rightIndex, if_neg (by omega), if_neg (by omega)]
  have Xcentral (i : ℕ) (hi : i < 2*d) : leftIndex d h i < 4*d := by
    unfold leftIndex
    split_ifs <;> omega
  have nearly' (i : Fin t) (hi : 2*d ≤ i.val) : i.val-2*d < h := by
    have := i.isLt
    dsimp [t] at this
    omega
  have hY (i j : Fin t) : g (rightIndex d i) (rightIndex d j) = 0 := by
    by_cases hj : j.val < 2*d
    · by_cases hi : i.val < 2*d
      · rw [hcentral _ _ (Ycentral _ hi) (Ycentral _ hj)]
        by_cases hi' : i.val < d <;> by_cases hj' : j.val < d
        · rw [rightIndex, if_pos hi', rightIndex, if_pos hj', basis_p d _ hi', basis_p d _ hj']
          exact D_D_small d B hd _ _ hi' hj'
        · rw [rightIndex, if_pos hi', rightIndex, if_neg hj', if_pos hj, basis_p d _ hi',
            basis_w d _ (by omega), D_W d B hd]
        · rw [rightIndex, if_neg hi', if_pos hi, rightIndex, if_pos hj',
            basis_w d _ (by omega), basis_p d _ hj', pair_symm _ (prediction_symm d B hd),
            D_W d B hd]
        · rw [rightIndex, if_neg hi', if_pos hi, rightIndex, if_neg hj', if_pos hj,
            basis_w d _ (by omega), basis_w d _ (by omega), W_W d B hd]
      · rw [hsym, Yearly i.val (by omega)]
        exact hearly (rightIndex d j) (i.val-2*d) ((Ycentral _ hj).trans_le (by omega))
          (nearly' i (by omega))
    · rw [Yearly j.val (by omega)]
      have hi : rightIndex d i < 4*d+h := by
        by_cases hh : i.val < 2*d
        · exact (Ycentral _ hh).trans_le (by omega)
        · rw [Yearly _ (by omega)]
          have := nearly' i (by omega)
          omega
      exact hearly (rightIndex d i) (j.val-2*d) hi (nearly' j (by omega))
  let L : Matrix (Fin t) (Fin t) ℤ := Matrix.of fun i j => g (leftIndex d h i) (rightIndex d j)
  let diag (k : ℕ) : ℤ :=
    if k < d then -1 else if k < 2*d then 1 else -(a (4*d+h)-predicted d B (4*d+h : ℕ))
  have hL (i j : Fin t) (hij : i.val ≤ j.val) :
      L i j = if i.val=j.val then diag i else 0 := by
    change g (leftIndex d h i) (rightIndex d j) = _
    by_cases hj : j.val < 2*d
    · have hi : i.val < 2*d := by omega
      rw [hcentral _ _ (Xcentral _ hi) (Ycentral _ hj)]
      by_cases hi' : i.val < d <;> by_cases hj' : j.val < d
      · rw [leftIndex, if_pos hi', rightIndex, if_pos hj', basis_q d _ hi',
          basis_p d _ hj', D_D_neighbor d B hd _ _ hi' hj']
        simp only [diag, if_pos hi']
      · rw [leftIndex, if_pos hi', rightIndex, if_neg hj', if_pos hj, basis_q d _ hi',
          basis_w d _ (by omega), D_W d B hd, if_neg (by omega)]
      · omega
      · rw [leftIndex, if_neg hi', if_pos hi, rightIndex, if_neg hj', if_pos hj,
          basis_x d _ (by omega), basis_w d _ (by omega), e_W d B hd,
          Nat.mod_eq_of_lt (by omega : i.val-d<d), Nat.mod_eq_of_lt (by omega : j.val-d<d)]
        simp only [diag, if_neg hi', if_pos hi]
        have he : i.val-d=j.val-d ↔ i.val=j.val := by omega
        simp only [he]
    · rw [Yearly _ (by omega)]
      by_cases hi : i.val < 2*d
      · rw [hearly (leftIndex d h i) (j.val-2*d) ((Xcentral _ hi).trans_le (by omega))
          (nearly' j (by omega)), if_neg (by omega)]
      · rw [leftIndex, if_neg (by omega), if_neg hi, hsym]
        change pair (toeplitz a) _ _ = _
        rw [basis_v d (j.val-2*d),
          show i.val-2*d+h+4*d = (h+(i.val-2*d))+4*d by omega, basis_v,
          V_pair_border d h B hd a ha (nearly' j (by omega)) (nearly' i (by omega)) (by omega)]
        simp only [diag, if_neg (show ¬i.val < d by omega), if_neg hi]
        have he : j.val-2*d=i.val-2*d ↔ i.val=j.val := by omega
        simp only [he]
  have htri : L.IsLowerTriangular := by
    intro i j hij
    change i.val < j.val at hij
    rw [hL i j hij.le, if_neg (by omega)]
  have hdiag : L.det = (-1)^d * (-(a (4*d+h)-predicted d B (4*d+h : ℕ)))^h := by
    rw [Matrix.det_of_isLowerTriangular L htri]
    simp_rw [hL _ _ le_rfl]
    simp only [ite_true]
    rw [Fin.prod_univ_eq_prod_range diag]
    dsimp only [t]
    rw [show 2*d+h=d+(d+h) by omega, Finset.prod_range_add, Finset.prod_range_add]
    have p₁ : ∀ i ∈ Finset.range d, diag i = -1 := by
      intro i hi
      simp [diag, Finset.mem_range.mp hi]
    have p₂ : ∀ i ∈ Finset.range d, diag (d+i) = 1 := by
      intro i hi
      have hi' := Finset.mem_range.mp hi
      unfold diag
      rw [if_neg (by omega), if_pos (by omega)]
    have p₃ : ∀ i ∈ Finset.range h, diag (d+(d+i)) =
        -(a (4*d+h)-predicted d B (4*d+h : ℕ)) := by
      intro i _
      unfold diag
      rw [if_neg (by omega), if_neg (by omega)]
    rw [Finset.prod_congr rfl p₁, Finset.prod_congr rfl p₂, Finset.prod_congr rfl p₃]
    simp
  exact ⟨hY, hdiag⟩

private def period (r : ℕ) : ℕ := 2*r+1

private theorem realize {n : ℕ} (a : ℕ → ℤ) (hzero : a 0 = 1)
    (hb : ∀ k, 0 < k → k < n → 1 ≤ a k ∧ a k < n)
    (hinj : ∀ k u, 0 < k → 0 < u → k < n → u < n → a k = a u → k = u) :
    ∃ σ : Equiv.Perm (Fin (n-1)),
        toep σ = Matrix.of (fun i j : Fin n => toeplitz a i j) := by
  let f : Fin (n-1) → Fin (n-1) := fun k =>
    ⟨(a (k.val+1)-1).toNat, by
      have := k.isLt
      obtain ⟨ha, ha'⟩ := hb (k.val+1) (by omega) (by omega)
      omega⟩
  have hf (k : Fin (n-1)) : ((f k).val : ℤ) + 1 = a (k.val+1) := by
    change (↑(a (k.val+1)-1).toNat : ℤ)+1 = _
    have := k.isLt
    obtain ⟨ha, _⟩ := hb (k.val+1) (by omega) (by omega)
    omega
  have f_inj : Function.Injective f := by
    intro i j he
    have hi := i.isLt
    have hj := j.isLt
    have he' : a (i.val+1) = a (j.val+1) := by rw [← hf, ← hf, he]
    apply Fin.ext
    have := hinj (i.val+1) (j.val+1) (by omega) (by omega) (by omega) (by omega) he'
    omega
  let σ := Equiv.ofBijective f ((Fintype.bijective_iff_injective_and_card f).2 ⟨f_inj, rfl⟩)
  refine ⟨σ, ?_⟩
  ext i j
  have hi := i.isLt
  have hj := j.isLt
  let k := ((i.val:ℤ)-j.val).natAbs
  have hk : k < n := by dsimp [k]; omega
  have hd : ((j.val:ℤ)-i.val).natAbs = k := by
    simp only [k, show (j.val:ℤ)-i.val = -((i.val:ℤ)-j.val) by ring, Int.natAbs_neg]
  change (if k=0 then 1 else if h : k-1<n-1 then ((σ ⟨k-1,h⟩).val : ℤ)+1 else 0) =
    a (((j.val:ℤ)-i.val).natAbs)
  rw [hd]
  by_cases hz : k=0
  · simp [hz, hzero]
  · rw [if_neg hz, dif_pos (by omega)]
    change ((f ⟨k-1,_⟩).val : ℤ)+1 = a k
    rw [hf, show k-1+1=k by omega]


private def joinRow {t : ℕ} (v : Matrix (Fin 1) (Fin t) ℤ) :
    Matrix (Fin 1) (Fin t ⊕ Fin t) ℤ :=
  Matrix.of fun i j => j.elim (v i) (fun _ => 0)

/-- The H2 column swap leaves a scalar and two diagonal blocks. -/
private theorem det_odd_blocks {t : ℕ} (A L : Matrix (Fin t) (Fin t) ℤ)
    (v : Matrix (Fin 1) (Fin t) ℤ) (b : ℤ) :
    (Matrix.fromBlocks (Matrix.of fun (_ _ : Fin 1) => b)
      (joinRow v) (joinRow v).transpose (Matrix.fromBlocks A L L.transpose 0)).det =
        (-1)^t * L.det^2 * b := by
  let J : Matrix (Fin t ⊕ Fin t) (Fin t ⊕ Fin t) ℤ := Matrix.fromBlocks 0 1 1 0
  let P : Matrix (Fin t ⊕ Fin t) (Fin t ⊕ Fin t) ℤ := Matrix.fromBlocks 1 0 1 1
  have hp : P.det = 1 := by simp [P]
  have hjp : J * P = Matrix.fromBlocks (1 : Matrix (Fin t) (Fin t) ℤ) 1 1 0 := by
    simp [J, P, Matrix.fromBlocks_multiply]
  have hj : J.det = (-1)^t := by
    calc
      J.det = (J * P).det := by rw [Matrix.det_mul, hp, mul_one]
      _ = (-1)^t := by
        rw [hjp, Matrix.det_fromBlocks_one₁₁, Matrix.one_mul, zero_sub, Matrix.det_neg]
        simp
  let S : Matrix (Fin 1) (Fin 1) ℤ := Matrix.of fun _ _ => b
  let G := Matrix.fromBlocks S (joinRow v) (joinRow v).transpose
    (Matrix.fromBlocks A L L.transpose 0)
  let J' := Matrix.fromBlocks (1 : Matrix (Fin 1) (Fin 1) ℤ) 0 0 J
  have hJ' : J'.det = (-1)^t := by simp [J', hj]
  let B := Matrix.fromBlocks (Matrix.fromBlocks S 0 v.transpose L)
    (Matrix.of fun i j => i.elim (fun k => v k j) (fun k => A k j))
    0 L.transpose
  have hmul : (G * J').submatrix (Equiv.sumAssoc _ _ _) (Equiv.sumAssoc _ _ _) = B := by
    have hv (i : Fin 1) (j : Fin t) :
        (joinRow v * J) i (.inl j) = 0 ∧ (joinRow v * J) i (.inr j) = v i j := by
      simp [Matrix.mul_apply, Fintype.sum_sum_type, J, joinRow, Matrix.one_apply]
    have hA : Matrix.fromBlocks A L L.transpose 0 * J =
        Matrix.fromBlocks L A 0 L.transpose := by simp [J, Matrix.fromBlocks_multiply]
    ext i j : 1
    rcases i with (i|i)|i <;> rcases j with (j|j)|j <;>
      simp [G, J', Matrix.fromBlocks_multiply, B, hA, hv] <;>
      simp [joinRow]
  have hb : B.det = L.det^2 * b := by
    rw [Matrix.det_fromBlocks_zero₂₁, Matrix.det_fromBlocks_zero₁₂, Matrix.det_transpose]
    have hs : S.det = b := by simp [S, Matrix.det_unique]
    rw [hs]
    ring
  have hg := congrArg Matrix.det hmul
  rw [Matrix.det_submatrix_equiv_self, Matrix.det_mul, hJ', hb] at hg
  have hpow : ((-1 : ℤ)^t)^2 = 1 := by rw [← pow_mul, Nat.mul_comm, pow_mul]; norm_num
  change G.det = _
  calc
    G.det = (G.det * (-1)^t) * (-1)^t := by
      rw [mul_assoc, ← pow_two, hpow, mul_one]
    _ = _ := by rw [hg]; ring

set_option maxHeartbeats 2000000 in
private theorem odd_border (d h : ℕ) (B : ℤ → ℤ) (hd : 0 < d) (a : ℕ → ℤ)
    (ha : ∀ k < 4*d+h, a k = predicted d B k)
    (hδ : let δ := a (4*d+h)-predicted d B (4*d+h : ℕ); δ = 1 ∨ δ = -1)
    (y : Vec) (hy : supported y 0 (4*d+2*h)) (htop : y (4*d+2*h) = 1)
    (horth : ∀ j < 2*d+h, pair (toeplitz a) y (basisVec d (rightIndex d j)) = 0) :
    (Matrix.of (fun i j : Fin (4*d+2*h+1) => toeplitz a i j)).det =
      (-1)^h * pair (toeplitz a) y y := by
  classical
  let n := 4*d+2*h
  let t := 2*d+h
  let v (i : ℕ) := if i < n then basisVec d i else y
  have hv (i : Fin (n+1)) : supported (v i) 0 i := by
    have := i.isLt
    unfold v
    split_ifs with hi
    · exact basis_supported d i
    · exact hy.weaken le_rfl (by omega)
  let T : Matrix (Fin (n+1)) (Fin (n+1)) ℤ := Matrix.of fun i j => toeplitz a i j
  let U : Matrix (Fin (n+1)) (Fin (n+1)) ℤ := Matrix.of fun i j => v i j
  have hU : U.det = 1 := by
    rw [Matrix.det_of_isLowerTriangular U ?_]
    · apply Finset.prod_eq_one
      intro i _
      have := i.isLt
      change v i i = 1
      unfold v
      split_ifs with hi
      · exact basis_top d i hd
      · rwa [show i.val = n by omega]
    · intro i j hij
      change i.val < j.val at hij
      apply Finsupp.notMem_support_iff.mp
      intro hh
      exact (not_le_of_gt hij) (hv i j hh).2
  have hmat (i j : Fin (n+1)) : (U*T*U.transpose) i j = pair (toeplitz a) (v i) (v j) := by
    rw [pair_matrix _ _ _ (n := n+1)
      (fun k hk => ((hv i k hk).2).trans_lt i.isLt)
      (fun k hk => ((hv j k hk).2).trans_lt j.isLt)]
    simp only [Matrix.mul_apply, Matrix.transpose_apply, U, T, Matrix.of_apply, Finset.sum_mul]
    rw [Finset.sum_comm]
    simp only [mul_assoc]
  let E : Fin 1 ⊕ (Fin t ⊕ Fin t) ≃ Fin (n+1) :=
    (Equiv.sumComm _ _).trans ((Equiv.sumCongr (gramOrder d h) (Equiv.refl _)).trans finSumFinEquiv)
  have hleft (i : Fin t) : leftIndex d h i < n := ((gramOrder d h) (.inl i)).isLt
  have hright (i : Fin t) : rightIndex d i < n := ((gramOrder d h) (.inr i)).isLt
  have hE0 (i : Fin 1) : v (E (.inl i)) = y := by
    have : i.val = 0 := by have := i.isLt; omega
    change v (n+i.val) = y
    simp [v]
  have hEX (i : Fin t) : v (E (.inr (.inl i))) = basisVec d (leftIndex d h i) := by
    change v (leftIndex d h i) = _
    simp [v, hleft i]
  have hEY (i : Fin t) : v (E (.inr (.inr i))) = basisVec d (rightIndex d i) := by
    change v (rightIndex d i) = _
    simp [v, hright i]
  let g (i j : ℕ) := pair (toeplitz a) (basisVec d i) (basisVec d j)
  let A : Matrix (Fin t) (Fin t) ℤ := Matrix.of fun i j => g (leftIndex d h i) (leftIndex d h j)
  let L : Matrix (Fin t) (Fin t) ℤ := Matrix.of fun i j => g (leftIndex d h i) (rightIndex d j)
  let u : Matrix (Fin 1) (Fin t) ℤ :=
    Matrix.of fun _ j => pair (toeplitz a) y (basisVec d (leftIndex d h j))
  obtain ⟨hY, hL⟩ := even_blocks d h B hd a ha
  change L.det = _ at hL
  have hblock : (U*T*U.transpose).submatrix E E =
      Matrix.fromBlocks (Matrix.of fun (_ _ : Fin 1) => pair (toeplitz a) y y)
        (joinRow u) (joinRow u).transpose (Matrix.fromBlocks A L L.transpose 0) := by
    ext i j : 1
    rcases i with i|(i|i) <;> rcases j with j|(j|j) <;>
      rw [Matrix.submatrix_apply, hmat]
    all_goals simp only [hE0, hEX, hEY, Matrix.fromBlocks_apply₁₁,
      Matrix.fromBlocks_apply₁₂, Matrix.fromBlocks_apply₂₁, Matrix.fromBlocks_apply₂₂,
      Matrix.transpose_apply, joinRow, Matrix.of_apply, Sum.elim_inl, Sum.elim_inr,
      Matrix.zero_apply, A, L, u, g]
    · exact horth _ j.isLt
    · exact pair_symm _ (toeplitz_symm a) _ _
    · rw [pair_symm _ (toeplitz_symm a)]
      exact horth _ i.isLt
    · exact pair_symm _ (toeplitz_symm a) _ _
    · exact hY i j
  have hdet := congrArg Matrix.det hblock
  rw [Matrix.det_submatrix_equiv_self, Matrix.det_mul, Matrix.det_mul,
    Matrix.det_transpose, hU, one_mul, mul_one, det_odd_blocks, hL] at hdet
  change T.det = _
  rw [hdet]
  have hs (k : ℕ) : ((-1 : ℤ)^k)^2 = 1 := by
    rw [← pow_mul, Nat.mul_comm, pow_mul]; norm_num
  change a (4*d+h)-predicted d B (4*d+h : ℕ) = 1 ∨
    a (4*d+h)-predicted d B (4*d+h : ℕ) = -1 at hδ
  rcases hδ with hδ|hδ <;> rw [hδ] <;>
    simp [t, pow_add, pow_mul (-1 : ℤ) 2 d, mul_pow, hs]

private theorem pair_add_left (K : Kernel) (u v w : Vec) :
    pair K (u+v) w = pair K u w + pair K v w :=
  Finsupp.sum_add_index' (by simp) (fun _ _ _ => add_mul ..)

private theorem pair_add_right (K : Kernel) (u v w : Vec) :
    pair K u (v+w) = pair K u v + pair K u w := by
  unfold pair
  have hh (i : ℕ) :
      (v+w).sum (fun j y => K i j*y) =
        v.sum (fun j y => K i j*y) + w.sum (fun j y => K i j*y) :=
    Finsupp.sum_add_index' (by simp) (fun _ _ _ => mul_add ..)
  simp only [hh, mul_add]
  exact Finset.sum_add_distrib

private theorem pair_single_left (K : Kernel) (i : ℕ) (x : ℤ) (v : Vec) :
    pair K (Finsupp.single i x) v = x * pair K (e i) v := by
  simp [pair, e, Finsupp.sum_single_index]

private theorem pair_single_right (K : Kernel) (u : Vec) (j : ℕ) (y : ℤ) :
    pair K u (Finsupp.single j y) = pair K u (e j) * y := by
  simp only [pair, e, Finsupp.sum_single_index, mul_zero, mul_one]
  simp only [Finsupp.sum, Finset.sum_mul, mul_assoc]

private def ofTerms : List (ℕ × ℤ) → Vec
  | [] => 0
  | (i,x)::l => Finsupp.single i x + ofTerms l

private def termPair (K : Kernel) (u v : List (ℕ × ℤ)) : ℤ :=
  (u.map fun (i,x) => x * (v.map fun (j,y) => K i j * y).sum).sum

private theorem pair_ofTerms (K : Kernel) (u v : List (ℕ × ℤ)) :
    pair K (ofTerms u) (ofTerms v) = termPair K u v := by
  have hv (i : ℕ) : pair K (e i) (ofTerms v) = (v.map fun (j,y) => K i j*y).sum := by
    induction v with
    | nil => simp [ofTerms, pair]
    | cons p l ih =>
      obtain ⟨j,y⟩ := p
      simp [ofTerms, pair_add_right, pair_single_right, pair_e, ih]
  induction u with
  | nil => simp [ofTerms, termPair, pair]
  | cons p l ih =>
    obtain ⟨i,x⟩ := p
    simp [ofTerms, pair_add_left, pair_single_left, hv, ih, termPair]

private def valueTerms (l : List (ℕ × ℤ)) (k : ℕ) : ℤ :=
  (l.map fun (i,x) => if i=k then x else 0).sum

private theorem ofTerms_apply (l : List (ℕ × ℤ)) (k : ℕ) :
    ofTerms l k = valueTerms l k := by
  induction l with
  | nil => rfl
  | cons p l ih =>
    obtain ⟨i,x⟩ := p
    simp [ofTerms, valueTerms, Finsupp.single_apply, ih]

private theorem ofTerms_support {l : List (ℕ × ℤ)} {n : ℕ}
    (hl : ∀ p ∈ l, p.1 ≤ n) : supported (ofTerms l) 0 n := by
  intro k hk
  refine ⟨Nat.zero_le _, ?_⟩
  by_contra h
  have he : valueTerms l k = 0 := by
    unfold valueTerms
    apply List.sum_eq_zero
    intro z hz
    obtain ⟨p, hp, rfl⟩ := List.mem_map.mp hz
    exact if_neg (by have := hl p hp; omega)
  exact (Finsupp.mem_support_iff.mp hk) ((ofTerms_apply l k).trans he)

private def dTerms (d i : ℕ) : List (ℕ × ℤ) := [(i+d,1),(i,-1)]
private def wTerms (d i : ℕ) : List (ℕ × ℤ) := [(i+3*d,1),(i+2*d,-1),(i+d,-1),(i,1)]
private def vTerms (d i : ℕ) : List (ℕ × ℤ) := [(i+4*d,1),(i+3*d,-2),(i+d,2),(i,-1)]

private theorem dTerms_eq (d i : ℕ) : ofTerms (dTerms d i) = D d i := by
  simp [dTerms, ofTerms, D, e, sub_eq_add_neg]

private theorem wTerms_eq (d i : ℕ) : ofTerms (wTerms d i) = W d i := by
  have hh : i+2*d+d = i+3*d := by omega
  simp [wTerms, ofTerms, W, D, e, sub_eq_add_neg, hh]
  abel

private theorem vTerms_eq (d i : ℕ) : ofTerms (vTerms d i) = V d i := by
  have hh : i+d+3*d = i+4*d := by omega
  have hh' : i+d+2*d = i+3*d := by omega
  have hh'' : i+d+d = i+2*d := by omega
  have two (j : ℕ) : Finsupp.single j (2 : ℤ) = e j + e j := by
    rw [show (2:ℤ)=1+1 by decide, Finsupp.single_add]
    rfl
  rw [V, ← wTerms_eq, ← wTerms_eq]
  simp [vTerms, wTerms, ofTerms, hh, hh', hh'', two, e, sub_eq_add_neg]
  abel

private def isotropicTerms (d j : ℕ) : List (ℕ × ℤ) :=
  if j < d then dTerms d j else if j < 2*d then wTerms d (j-d) else vTerms d (j-2*d)

private theorem isotropicTerms_eq (d j : ℕ) :
    ofTerms (isotropicTerms d j) = basisVec d (rightIndex d j) := by
  by_cases h₁ : j < d
  · rw [isotropicTerms, rightIndex, if_pos h₁, if_pos h₁, dTerms_eq, basis_p d _ h₁]
  · by_cases h₂ : j < 2*d
    · rw [isotropicTerms, rightIndex, if_neg h₁, if_neg h₁, if_pos h₂, if_pos h₂,
        wTerms_eq, basis_w d _ (by omega)]
    · rw [isotropicTerms, rightIndex, if_neg h₁, if_neg h₁, if_neg h₂, if_neg h₂,
        vTerms_eq, basis_v]

private def listed (tail : List ℤ) (i : ℕ) : ℤ :=
  if i = 0 then 1 else tail[i-1]?.getD 0

private def smallWitness (n : ℕ) : Prop :=
  ∃ σ : Equiv.Perm (Fin (n-1)),
    (toep (n:=n) σ).det.natAbs = 1 ∨ (toep (n:=n) σ).det.natAbs = 3

private theorem abs_signed (h : ℕ) (b : ℤ) : (((-1:ℤ)^h)*b).natAbs = b.natAbs := by
  rw [Int.natAbs_mul, Int.natAbs_pow]
  simp

/-- A finite border certificate consists of the coefficient permutation and a sparse
last basis row. Its pairings and squared norm are checked by integer arithmetic. -/
private theorem finite_border (d h : ℕ) (B : ℤ → ℤ) (hd : 0 < d)
    (cs : List ℤ) (ys : List (ℕ × ℤ)) (b : ℤ)
    (hlen : cs.length = 4*d+2*h)
    (hperm : cs.Nodup)
    (hb : ∀ k : Fin cs.length, 1 ≤ cs[k.val] ∧ cs[k.val] < (cs.length : ℤ)+1)
    (ha : ∀ k : Fin (4*d+h), listed cs k = predicted d B k)
    (hδ : let δ := listed cs (4*d+h)-predicted d B (4*d+h : ℕ); δ = 1 ∨ δ = -1)
    (hys : ys.all (fun p => p.1 ≤ 4*d+2*h) = true)
    (hyt : valueTerms ys (4*d+2*h) = 1)
    (hy : ∀ j : Fin (2*d+h), termPair (toeplitz (listed cs)) ys (isotropicTerms d j) = 0)
    (hnorm : termPair (toeplitz (listed cs)) ys ys = b)
    (habs : b.natAbs = 1 ∨ b.natAbs = 3) :
    smallWitness (4*d+2*h+1) := by
  let a := listed cs
  have hv (k : ℕ) (hk : 0 < k) (hk' : k < 4*d+2*h+1) :
      a k = cs[k-1]'(by omega) := by simp [a, listed, if_neg (by omega : k ≠ 0),
        List.getElem?_eq_getElem (by omega : k-1 < cs.length)]
  obtain ⟨σ, hσ⟩ := realize (n := 4*d+2*h+1) a (by simp [a, listed])
    (fun k hk hk' => by rw [hv k hk hk']; exact_mod_cast (by
      simpa only [hlen, Nat.cast_add, Nat.cast_one] using hb ⟨k-1, by omega⟩ :
      1 ≤ cs[k-1] ∧ cs[k-1] < ((4*d+2*h+1 : ℕ) : ℤ)))
    (fun k j hk hj hk' hj' he => by
      rw [hv k hk hk', hv j hj hj'] at he
      have := hperm.getElem_inj_iff.mp he
      omega)
  refine ⟨σ, ?_⟩
  have hd' := odd_border d h B hd a (fun k hk => ha ⟨k,hk⟩) hδ (ofTerms ys)
    (ofTerms_support (fun p hp => of_decide_eq_true (List.all_eq_true.mp hys p hp)))
    (by rw [ofTerms_apply, hyt]) (fun j hj => by
      rw [← isotropicTerms_eq, pair_ofTerms]
      exact hy ⟨j,hj⟩)
  rw [hσ, hd', abs_signed, pair_ofTerms, hnorm]
  exact habs

private def tableBase (bs : List ℤ) (j : ℤ) : ℤ :=
  bs[(j-1).toNat]?.getD 0

private def borderError (d h : ℕ) (J : ℤ) (k : ℕ) : ℤ :=
  if k = 4*d+h then -1 else if k = 4*d+2*h then -J else 0

private theorem actual_error (d h : ℕ) (B : ℤ → ℤ) (hd : 0 < d) (J : ℤ) (a : ℕ → ℤ)
    (ha : ∀ k ≤ 4*d+2*h, a k = predicted d B k + borderError d h J k)
    (i j : ℕ) (hk : ((j:ℤ)-i).natAbs ≤ 4*d+2*h) :
    toeplitz a i j = prediction d B i j + borderError d h J ((j:ℤ)-i).natAbs := by
  rw [toeplitz, ha _ hk, prediction, Int.natCast_natAbs]
  by_cases hs : 0 ≤ (j:ℤ)-i
  · rw [abs_of_nonneg hs]
  · rw [abs_of_neg (by omega), predicted_even d B (by exact_mod_cast hd)]

private theorem V_support_points (d i k : ℕ) (hk : k ∈ (V d i).support) :
    k = i ∨ (i+d ≤ k ∧ k ≤ i+3*d) ∨ k = i+4*d := by
  by_contra hh
  have h₁ : i+4*d ≠ k := by omega
  have h₂ : i+3*d ≠ k := by omega
  have h₃ : i+d ≠ k := by omega
  have h₄ : i ≠ k := by omega
  -- Evaluate the four entries away from their support.
  have hz : V d i k = 0 := by
    rw [← vTerms_eq, ofTerms_apply]
    simp [valueTerms, vTerms, h₁, h₂, h₃, h₄]
  exact (Finsupp.mem_support_iff.mp hk) hz

private theorem e_V_error (d h : ℕ) (B : ℤ → ℤ) (hd : 0 < d) (hh : h < d)
    (J : ℤ) (a : ℕ → ℤ)
    (ha : ∀ k ≤ 4*d+2*h, a k = predicted d B k + borderError d h J k)
    (r j : ℕ) (hr : r < 4*d) (hj : j ≤ 2*h) :
    pair (toeplitz a) (e r) (V d j) = borderError d h J (4*d+j-r) := by
  let c := borderError d h J (4*d+j-r)
  have heq : pair (toeplitz a) (e r) (V d j) =
      pair (fun k l => prediction d B k l + (if k=r ∧ l=j+4*d then c else 0))
        (e r) (V d j) := by
    apply pair_congr
    intro k hk l hl
    have he := e_supported r k hk
    have hl' := V_supported d j l hl
    have he' : k = r := by omega
    subst k
    rw [actual_error d h B hd J a ha _ _ (by omega)]
    congr 1
    by_cases ht : l = j+4*d
    · subst l
      simp only [and_self, if_true, c]
      congr 1
      omega
    · have hp := V_support_points d j l hl
      rw [if_neg (by simp [ht])]
      unfold borderError
      rw [if_neg (by omega), if_neg (by omega)]
  rw [heq, pair_add_kernel, pair_V d B hd, zero_add, pair_corner, e_top, V_top d j hd]
  simp [c]

private theorem V_V_error (d h : ℕ) (B : ℤ → ℤ) (hd : 0 < d) (hh₀ : 0 < h) (hh : h < d)
    (J : ℤ) (a : ℕ → ℤ)
    (ha : ∀ k ≤ 4*d+2*h, a k = predicted d B k + borderError d h J k)
    (i j : ℕ) (hij : i ≤ j) (hj : j ≤ 2*h) :
    pair (toeplitz a) (V d i) (V d j) = -borderError d h J (4*d+j-i) := by
  let c := borderError d h J (4*d+j-i)
  have heq : pair (toeplitz a) (V d i) (V d j) =
      pair (fun k l => prediction d B k l + (if k=i ∧ l=j+4*d then c else 0))
        (V d i) (V d j) := by
    apply pair_congr
    intro k hk l hl
    have hk' := V_supported d i k hk
    have hl' := V_supported d j l hl
    rw [actual_error d h B hd J a ha _ _ (by omega)]
    congr 1
    by_cases ht : k = i ∧ l = j+4*d
    · obtain ⟨rfl,rfl⟩ := ht
      rw [if_pos ⟨rfl,rfl⟩]
      unfold c
      congr 1
      omega
    · have hp := V_support_points d i k hk
      have hq := V_support_points d j l hl
      rw [if_neg ht]
      unfold borderError
      rw [if_neg (by omega), if_neg (by omega)]
  rw [heq, pair_add_kernel, pair_V d B hd, zero_add, pair_corner,
    V_bottom d i hd, V_top d j hd]
  ring

private def rowSlope (d : ℕ) (B : ℤ → ℤ) (x j : ℕ) : ℤ :=
  let k := ((j:ℤ)-x) % d
  B k - B ((d:ℤ)-k)

private theorem e_D_central (d : ℕ) (B : ℤ → ℤ) (hd : 0 < d) (x j : ℕ)
    (hx : x < d) (hj : j < d) (m : ℕ) (hm : m = 0 ∨ m = 1) :
    pair (prediction d B) (e x) (D d (j+m*d)) =
      if x=j then (m:ℤ) else rowSlope d B x j := by
  simp only [D, pair_sub_right, pair_e, prediction, Nat.cast_add, Nat.cast_mul]
  let k : ℤ := (j:ℤ)-x
  have hz : k % d = 0 ↔ x=j := by
    dsimp [k]
    rw [← Int.emod_eq_emod_iff_emod_sub_eq_zero,
      Int.emod_eq_of_lt (by omega) (by omega : (j:ℤ)<d),
      Int.emod_eq_of_lt (by omega) (by omega : (x:ℤ)<d)]
    omega
  rw [show (j:ℤ)+m*d+d-x = k+((m:ℤ)+1)*d by dsimp [k]; ring,
    show (j:ℤ)+m*d-x = k+(m:ℤ)*d by dsimp [k]; ring]
  rw [predicted_shift d B (by omega), predicted_shift d B (by omega)]
  by_cases he : x=j
  · subst j
    have hk : k=0 := by dsimp [k]; omega
    have hm' : m = 0 ∨ m = 1 := hm
    rcases hm' with rfl|rfl <;> norm_num [hk, profile]
  · simp only [if_neg (mt hz.mp he), if_neg he, rowSlope, k]
    ring

private theorem pair_sum_left {α : Type*} (K : Kernel) (s : Finset α)
    (u : α → Vec) (v : Vec) : pair K (∑ j ∈ s, u j) v = ∑ j ∈ s, pair K (u j) v := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [pair]
  | insert j s hj ih => simp [hj, pair_add_left, ih]

private theorem pair_sum_right {α : Type*} (K : Kernel) (s : Finset α)
    (u : Vec) (v : α → Vec) : pair K u (∑ j ∈ s, v j) = ∑ j ∈ s, pair K u (v j) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [pair]
  | insert j s hj ih => simp [hj, pair_add_right, ih]

private theorem pair_smul_left (K : Kernel) (c : ℤ) (u v : Vec) :
    pair K (c • u) v = c * pair K u v := by
  unfold pair
  rw [Finsupp.sum_smul_index]
  · simp [Finsupp.sum, Finset.mul_sum, mul_assoc]
  · simp

private theorem pair_smul_right (K : Kernel) (c : ℤ) (u v : Vec) :
    pair K u (c • v) = c * pair K u v := by
  unfold pair
  have hm (i : ℕ) : (c • v).sum (fun j y => K i j*y) =
      c * v.sum (fun j y => K i j*y) := by
    rw [Finsupp.sum_smul_index]
    · simp [Finsupp.sum, Finset.mul_sum, mul_left_comm]
    · simp
  simp only [hm]
  simp [Finsupp.sum, Finset.mul_sum, mul_left_comm]

private theorem supported.add {u v : Vec} {a b : ℕ}
    (hu : supported u a b) (hv : supported v a b) : supported (u+v) a b := by
  intro k hk
  by_cases hm : k ∈ u.support
  · exact hu k hm
  · apply hv k
    rw [Finsupp.mem_support_iff] at hk ⊢
    simpa [Finsupp.notMem_support_iff.mp hm] using hk

private theorem supported.smul {u : Vec} {a b : ℕ}
    (hu : supported u a b) (c : ℤ) : supported (c • u) a b := by
  intro k hk
  apply hu k
  rw [Finsupp.mem_support_iff] at hk ⊢
  intro hz
  simp [hz] at hk

private theorem supported.sum {α : Type*} (s : Finset α) (v : α → Vec) {a b : ℕ}
    (hv : ∀ j ∈ s, supported (v j) a b) : supported (∑ j ∈ s, v j) a b := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [supported]
  | insert j s hj ih =>
    rw [Finset.sum_insert hj]
    exact (hv j (Finset.mem_insert_self _ _)).add
      (ih fun x hx => hv x (Finset.mem_insert_of_mem hx))

set_option maxHeartbeats 3000000 in
/-- Two deviations in the predicted moments give the specialization of the
odd bordering identity used by the tiles. -/
private theorem sparse_border (d h : ℕ) (B : ℤ → ℤ) (hh₀ : 0 < h) (hh : h < d)
    (J : ℤ) (a : ℕ → ℤ)
    (ha : ∀ k ≤ 4*d+2*h, a k = predicted d B k + borderError d h J k)
    (hunit : ∀ k : ℤ, 0 < k → k < d → (B k-B ((d:ℤ)-k))^2 = 1) :
    (Matrix.of (fun i j : Fin (4*d+2*h+1) => toeplitz a i j)).det =
      (-1)^h * (2*(d:ℤ)-1-2*J) := by
  classical
  have hd : 0 < d := by omega
  let K := toeplitz a
  let P := prediction d B
  have sym (u v : Vec) : pair K u v = pair K v u := pair_symm _ (toeplitz_symm a) _ _
  let y₀ := V d (2*h) - J • V d h
  let c (j : ℕ) := if j=h then (1:ℤ) else rowSlope d B h j
  let q := fun j => D d (j+d)
  let Q := ∑ j ∈ range d, c j • q j
  let z := e h + Q
  let y := y₀ + z
  have dy₀ : y₀ = V d (2*h) - J • V d h := rfl
  have dc (j : ℕ) : c j = if j=h then (1:ℤ) else rowSlope d B h j := rfl
  have dq (j : ℕ) : q j = D d (j+d) := rfl
  have dQ : Q = ∑ j ∈ range d, c j • q j := rfl
  have dz : z = e h + Q := rfl
  have dy : y = y₀ + z := rfl
  have hagree (k : ℕ) (hk : k < 4*d+h) : a k = predicted d B k := by
    rw [ha _ (by omega), borderError, if_neg (by omega), if_neg (by omega), add_zero]
  have central {u v : Vec} (hu : supported u 0 (4*d-1)) (hv : supported v 0 (4*d-1)) :
      pair K u v = pair P u v :=
    pair_agrees d B hd a _ hagree hu hv (by omega)
  have es (i : ℕ) (hi : i < 4*d) : supported (e i) 0 (4*d-1) :=
    (e_supported i).weaken (by omega) (by omega)
  have ps (i : ℕ) (hi : i < d) : supported (D d i) 0 (4*d-1) :=
    (D_supported d i).weaken (by omega) (by omega)
  have qs (i : ℕ) (hi : i < d) : supported (q i) 0 (4*d-1) :=
    (D_supported d (i+d)).weaken (by omega) (by omega)
  have ws (i : ℕ) (hi : i < d) : supported (W d i) 0 (4*d-1) :=
    (W_supported d i).weaken (by omega) (by omega)
  have zs : supported z 0 (4*d-1) :=
    (es h (by omega)).add (supported.sum _ _ fun j hj =>
      (qs j (Finset.mem_range.mp hj)).smul _)
  have y₀e (i : ℕ) (hi : i < 4*d) : pair K y₀ (e i) = if i=h then -1 else 0 := by
    rw [sym y₀, dy₀, pair_sub_right, pair_smul_right,
      e_V_error d h B hd hh J a ha i _ hi (by omega),
      e_V_error d h B hd hh J a ha i _ hi (by omega)]
    unfold borderError
    split_ifs <;> omega
  have y₀V (i : ℕ) (hi : i < h) : pair K y₀ (V d i) = 0 := by
    rw [sym y₀, dy₀, pair_sub_right, pair_smul_right,
      V_V_error d h B hd hh₀ hh J a ha i _ (by omega) (by omega),
      V_V_error d h B hd hh₀ hh J a ha i _ (by omega) (by omega)]
    unfold borderError
    split_ifs <;> omega
  have y₀norm : pair K y₀ y₀ = -2*J := by
    have hh₁ := V_V_error d h B hd hh₀ hh J a ha h (2*h) (by omega) (by omega)
    have hh₂ := V_V_error d h B hd hh₀ hh J a ha h h le_rfl (by omega)
    have hh₃ := V_V_error d h B hd hh₀ hh J a ha (2*h) (2*h) le_rfl le_rfl
    rw [borderError, if_pos (by omega)] at hh₁
    rw [borderError, if_neg (by omega), if_neg (by omega)] at hh₂ hh₃
    simp only [y₀, pair_sub_left, pair_sub_right, pair_smul_left, pair_smul_right]
    rw [sym (V d (2*h)) (V d h), hh₁, hh₂, hh₃]
    ring
  have yeD (j : ℕ) (hj : j < d) : pair K y₀ (D d j) = if j=h then 1 else 0 := by
    rw [D, pair_sub_right, y₀e _ (by omega), y₀e _ (by omega), if_neg (by omega)]
    split_ifs <;> decide
  have yeq (j : ℕ) (hj : j < d) : pair K y₀ (q j) = 0 := by
    rw [dq, D, pair_sub_right, y₀e _ (by omega), y₀e _ (by omega),
      if_neg (by omega), if_neg (by omega)]
    decide
  have yeW (j : ℕ) (hj : j < d) : pair K y₀ (W d j) = if j=h then -1 else 0 := by
    rw [W, pair_sub_right, yeD j hj, D, pair_sub_right, y₀e _ (by omega),
      y₀e _ (by omega), if_neg (by omega), if_neg (by omega)]
    split_ifs <;> decide
  have zd (j : ℕ) (hj : j < d) : pair K z (D d j) = if j=h then -1 else 0 := by
    rw [dz, pair_add_left, central (es h (by omega)) (ps j hj)]
    have hx := e_D_central d B hd h j hh hj 0 (Or.inl rfl)
    simp only [Nat.zero_mul, add_zero, Nat.cast_zero] at hx
    change pair P (e h) (D d j) = _ at hx
    rw [hx, dQ, pair_sum_left]
    have hsum : (∑ i ∈ range d, pair K (c i • q i) (D d j)) = -c j := by
      simp only [pair_smul_left]
      calc
        _ = ∑ i ∈ range d, if i=j then -c j else 0 := by
          apply Finset.sum_congr rfl
          intro i hi
          rw [central (qs i (Finset.mem_range.mp hi)) (ps j hj)]
          change c i * pair P (D d (i+d)) (D d j) = _
          rw [D_D_neighbor d B hd i j (Finset.mem_range.mp hi) hj]
          split_ifs with he <;> simp [he]
        _ = _ := by simp [hj]
    rw [hsum]
    by_cases he : j=h
    · subst j
      simp [c]
    · simp [c, he, Ne.symm he]
  have zw (j : ℕ) (hj : j < d) : pair K z (W d j) = if j=h then 1 else 0 := by
    rw [dz, pair_add_left, central (es h (by omega)) (ws j hj)]
    change pair (prediction d B) (e h) (W d j) + _ = _
    rw [e_W d B hd, Nat.mod_eq_of_lt hh, Nat.mod_eq_of_lt hj, dQ, pair_sum_left]
    have hz : (∑ i ∈ range d, pair K (c i • q i) (W d j)) = 0 := by
      apply Finset.sum_eq_zero
      intro i hi
      rw [pair_smul_left, central (qs i (Finset.mem_range.mp hi)) (ws j hj)]
      change c i * pair (prediction d B) (D d (i+d)) (W d j) = _
      rw [D_W d B hd, mul_zero]
    simp [hz, eq_comm]
  have horth (j : ℕ) (hj : j < 2*d+h) : pair K y (basisVec d (rightIndex d j)) = 0 := by
    rw [dy, pair_add_left]
    by_cases h₁ : j < d
    · rw [rightIndex, if_pos h₁, basis_p d _ h₁, yeD j h₁, zd j h₁]
      split_ifs <;> decide
    · by_cases h₂ : j < 2*d
      · rw [rightIndex, if_neg h₁, if_pos h₂, basis_w d _ (by omega),
          yeW _ (by omega), zw _ (by omega)]
        split_ifs <;> decide
      · rw [rightIndex, if_neg h₁, if_neg h₂, basis_v, y₀V _ (by omega), zero_add]
        rw [pair_agrees d B hd a _ hagree
          (zs.weaken le_rfl (by omega : 4*d-1 ≤ 4*d+h-1))
          ((V_supported d (j-2*d)).weaken (by omega) (by omega)) (by omega),
          pair_V d B hd]
  have cq (j : ℕ) (hj : j < d) : pair K (e h) (q j) = c j := by
    rw [central (es h (by omega)) (qs j hj)]
    have hx := e_D_central d B hd h j hh hj 1 (Or.inr rfl)
    simpa [q, c, eq_comm] using hx
  have qq (i j : ℕ) (hi : i < d) (hj : j < d) : pair K (q i) (q j) = 0 := by
    rw [central (qs i hi) (qs j hj)]
    have H := D_D d B hd (i+d) (j+d)
    have H' := D_D d B hd i j
    have he : ((↑(j+d):ℤ)-↑(i+d)) = (j:ℤ)-i := by push_cast; ring
    rw [he, ← H', D_D_small d B hd i j hi hj] at H
    exact H
  have zcross : pair K y₀ z = -1 := by
    rw [dz, pair_add_right, y₀e h (by omega), if_pos rfl, dQ, pair_sum_right]
    rw [Finset.sum_eq_zero (fun i hi => by
      rw [pair_smul_right, yeq i (Finset.mem_range.mp hi), mul_zero]), add_zero]
  have c2 (j : ℕ) (hj : j < d) : c j^2 = 1 := by
    by_cases he : j=h
    · simp [c, he]
    · have hm : ((j:ℤ)-h)%d ≠ 0 := by
        intro hm
        rw [← Int.emod_eq_emod_iff_emod_sub_eq_zero,
          Int.emod_eq_of_lt (by omega) (by omega : (j:ℤ)<d),
          Int.emod_eq_of_lt (by omega) (by omega : (h:ℤ)<d)] at hm
        omega
      rw [dc, if_neg he, rowSlope]
      exact hunit _ (by have := Int.emod_nonneg ((j:ℤ)-h) (by omega : (d:ℤ) ≠ 0); omega)
        (Int.emod_lt_of_pos _ (by omega))
  have eqQ : pair K (e h) Q = d := by
    rw [dQ, pair_sum_right]
    calc
      _ = ∑ _ ∈ range d, (1:ℤ) := by
        apply Finset.sum_congr rfl
        intro j hj
        rw [pair_smul_right, cq j (Finset.mem_range.mp hj), ← pow_two, c2 j (Finset.mem_range.mp hj)]
      _ = _ := by simp
  have qQ (i : ℕ) (hi : i < d) : pair K (q i) Q = 0 := by
    rw [dQ, pair_sum_right]
    apply Finset.sum_eq_zero
    intro j hj
    rw [pair_smul_right, qq i j hi (Finset.mem_range.mp hj), mul_zero]
  have QQ : pair K Q Q = 0 := by
    conv_lhs => arg 2; unfold Q
    rw [pair_sum_left]
    apply Finset.sum_eq_zero
    intro i hi
    rw [pair_smul_left, qQ i (Finset.mem_range.mp hi), mul_zero]
  have ee : pair K (e h) (e h) = 1 := by
    rw [pair_e]
    change a (((h:ℤ)-h).natAbs) = _
    rw [sub_self, Int.natAbs_zero, hagree _ (by omega)]
    change predicted d B 0 = 1
    simp [predicted, profile]
  have z_norm : pair K z z = 1+2*(d:ℤ) := by
    rw [dz, pair_add_left, pair_add_right, pair_add_right, sym Q (e h), ee, eqQ, QQ]
    ring
  have y_norm : pair K y y = 2*(d:ℤ)-1-2*J := by
    rw [dy, pair_add_left K y₀ z, pair_add_right K y₀ y₀ z, pair_add_right K z y₀ z,
      sym z y₀, zcross, y₀norm, z_norm]
    ring
  have hδ : a (4*d+h)-predicted d B (4*d+h : ℕ) = -1 := by
    rw [ha _ (by omega), borderError, if_pos rfl]
    ring
  have hy : supported y 0 (4*d+2*h) :=
    (((V_supported d (2*h)).weaken (by omega) (by omega)).sub
      (((V_supported d h).weaken (by omega) (by omega)).smul J)).add
        (zs.weaken le_rfl (by omega))
  have hzpoint : z (4*d+2*h) = 0 := by
    apply Finsupp.notMem_support_iff.mp
    intro hp
    have := (zs _ hp).2
    omega
  have hvpoint : V d h (4*d+2*h) = 0 := by
    apply Finsupp.notMem_support_iff.mp
    intro hp
    have := ((V_supported d h) _ hp).2
    omega
  have htop : y (4*d+2*h) = 1 := by
    have hV : V d (2*h) (4*d+2*h) = 1 := by
      convert V_top d (2*h) hd using 2
      omega
    simp [y, y₀, hzpoint, hvpoint, hV]
  rw [odd_border d h B hd a hagree (Or.inr hδ) y hy htop horth, y_norm]

/-- A pair's two residues split an eight-value interval, with either orientation. -/
private def orientedBase (r : ℕ) (base : ℤ → ℤ) (turn : ℤ → Bool) (j : ℤ) : ℤ :=
  if j ≤ r then base j + (if turn j then 4 else 3)
  else
    let i := (period r:ℤ)-j
    base i + (if turn i then 3 else 4)

private theorem oriented_low (r : ℕ) (base : ℤ → ℤ) (turn : ℤ → Bool) (l j : ℤ)
    (hj : 1 ≤ j) (hr : j ≤ r) :
    predicted (period r) (orientedBase r base turn) (l*(period r:ℤ)+j) =
      base j + (if turn j then 4+l else 3-l) := by
  rw [predicted_at _ _ (by unfold period; omega) _ _ (by omega) (by unfold period; omega)]
  simp only [if_neg (show j ≠ 0 by omega), orientedBase, if_pos hr,
    if_neg (show ¬(period r:ℤ)-j ≤ r by unfold period; omega), sub_sub_cancel]
  split_ifs <;> ring

private theorem oriented_high (r : ℕ) (base : ℤ → ℤ) (turn : ℤ → Bool) (l j : ℤ)
    (hj : 1 ≤ j) (hr : j ≤ r) :
    predicted (period r) (orientedBase r base turn) (l*(period r:ℤ)+((period r:ℤ)-j)) =
      base j + (if turn j then 3-l else 4+l) := by
  rw [predicted_at _ _ (by unfold period; omega) _ _ (by unfold period; omega) (by omega)]
  simp only [if_neg (show (period r:ℤ)-j ≠ 0 by unfold period; omega),
    orientedBase, if_neg (show ¬(period r:ℤ)-j ≤ r by unfold period; omega), sub_sub_cancel, if_pos hr]
  split_ifs <;> ring

private theorem oriented_slope (r : ℕ) (base : ℤ → ℤ) (turn : ℤ → Bool)
    (k : ℤ) (_hk : 0 < k) (_hk' : k < period r) :
    (orientedBase r base turn k - orientedBase r base turn ((period r:ℤ)-k))^2 = 1 := by
  by_cases hc : k ≤ r
  · have hcc : ¬ (period r:ℤ)-k ≤ r := by unfold period; omega
    simp only [orientedBase, if_pos hc, if_neg hcc, sub_sub_cancel]
    split_ifs <;> ring
  · have hcc : (period r:ℤ)-k ≤ r := by unfold period at *; omega
    simp only [orientedBase, if_pos hcc, if_neg hc, sub_sub_cancel]
    split_ifs <;> ring

private theorem predicted_multiple (d : ℕ) (B : ℤ → ℤ) (hd : 0 < d) (l : ℤ) :
    predicted d B (l*(d:ℤ)) = profile l := by
  simpa only [add_zero, ite_true, eq_self_iff_true] using
    predicted_at d B (by omega) l 0 (by omega) (by omega)

private theorem oriented_central (r : ℕ) (base : ℤ → ℤ) (turn : ℤ → Bool)
    {k : ℕ} (hk : 0 < k) (hk' : k < 4*period r) :
    let a := predicted (period r) (orientedBase r base turn) k
    (1 ≤ a ∧ a ≤ 3 ∧ (k:ℤ)=a*(period r:ℤ)) ∨
      ∃ j o : ℤ, 1 ≤ j ∧ j ≤ r ∧ 0 ≤ o ∧ o ≤ 7 ∧
        a = base j+o ∧
        (k:ℤ) = (if o ≤ 3 then 3-o else o-4)*(period r:ℤ) +
          (if (decide (o ≤ 3) != turn j) then j else (period r:ℤ)-j) := by
  let d : ℤ := period r
  let l : ℤ := (k:ℤ)/d
  let s : ℤ := (k:ℤ)%d
  have hd : 0 < d := by dsimp [d, period]; omega
  have hls : (k:ℤ) = l*d+s := by dsimp [l, s]; rw [Int.ediv_mul_add_emod]
  have hll : 0 ≤ l := Int.ediv_nonneg (by omega) hd.le
  have hlu : l < 4 := (Int.ediv_lt_iff_lt_mul hd).2 (by dsimp [d]; omega)
  have hsl : 0 ≤ s := Int.emod_nonneg _ (ne_of_gt hd)
  have hsu : s < d := Int.emod_lt_of_pos _ hd
  dsimp only
  by_cases he : s=0
  · left
    rw [he, add_zero] at hls
    have hl : l ≠ 0 := by intro hh; rw [hh, zero_mul] at hls; omega
    rw [hls, predicted_multiple _ _ (by unfold period; omega)]
    have hp : profile l = l := by interval_cases l <;> norm_num [profile] at *
    rw [hp]
    exact ⟨by omega, by omega, rfl⟩
  · right
    by_cases hrs : s ≤ r
    · have hv := oriented_low r base turn l s (by omega) hrs
      rw [← hls] at hv
      cases heq : turn s
      · refine ⟨s, 3-l, by omega, hrs, by omega, by omega, ?_, ?_⟩
        · simpa [heq] using hv
        · simp [heq, show 3-l ≤ 3 by omega, show 3-(3-l)=l by omega, hls, ← show d = (period r:ℤ) from rfl]
      · refine ⟨s, 4+l, by omega, hrs, by omega, by omega, ?_, ?_⟩
        · simpa [heq] using hv
        · simp [heq, show ¬4+l ≤ 3 by omega, show 4+l-4=l by omega, hls, ← show d = (period r:ℤ) from rfl]
    · have hrd : d-s ≤ r := by dsimp [d, period] at *; omega
      have hv := oriented_high r base turn l (d-s) (by omega) hrd
      change predicted (period r) (orientedBase r base turn) (l*d+(d-(d-s))) = _ at hv
      rw [sub_sub_cancel, ← hls] at hv
      cases heq : turn (d-s)
      · refine ⟨d-s, 4+l, by omega, hrd, by omega, by omega, ?_, ?_⟩
        · simpa [heq] using hv
        · simp [heq, show ¬4+l ≤ 3 by omega, show 4+l-4=l by omega, hls, ← show d = (period r:ℤ) from rfl]
      · refine ⟨d-s, 3-l, by omega, hrd, by omega, by omega, ?_, ?_⟩
        · simpa [heq] using hv
        · simp [heq, show 3-l ≤ 3 by omega, show 3-(3-l)=l by omega, hls, ← show d = (period r:ℤ) from rfl]

private def isMatched (h j : ℤ) : Prop := j < 2*h ∧ j ≠ h
private instance (h j : ℤ) : Decidable (isMatched h j) := inferInstanceAs (Decidable (_ ∧ _))

/-- Start of a tile, including its reserved first value if the pair is matched. -/
private def tileStart (r : ℕ) (h l p j : ℤ) : ℤ :=
  let f := j-2*h
  let m := if j<h then j else j-1
  if j=h then 6
  else if j=2*h then 15+8*l+9*p
  else if 2*h<j then
    if f≤l then 15+8*(f-1) else 15+9*p+8*f
  else if m≤p then 15+8*l+9*(m-1)
  else 15+8*((r:ℤ)-2*h+1)+9*(m-1)

private def tileBase (r : ℕ) (h l p j : ℤ) : ℤ :=
  tileStart r h l p j + (if isMatched h j then 1 else 0)

private def tileTurn (h : ℤ) (up : Bool) (j : ℤ) : Bool := decide (j=2*h) && up

private def tileWidth (h j : ℤ) : ℤ := if isMatched h j then 9 else 8

private theorem tile_bounds (r : ℕ) (h l p : ℤ) (hh : 1 ≤ h) (hr : 2*h ≤ r)
    (hl : 0 ≤ l) (hl' : l ≤ (r:ℤ)-2*h) (hp : 0 ≤ p) (hp' : p ≤ 2*h-2)
    (j : ℤ) (hj : 1 ≤ j) (hj' : j ≤ r) :
    let S := tileStart r h l p j
    (j = h ∧ S = 6 ∨ j ≠ h ∧ 15 ≤ S) ∧
      S + tileWidth h j ≤ 4*(period r:ℤ)+2*h+1 := by
  simp only [tileStart, tileWidth, isMatched, period, Nat.cast_add, Nat.cast_mul, Nat.cast_ofNat,
    Nat.cast_one]
  split_ifs <;> omega

private theorem tile_disjoint (r : ℕ) (h l p : ℤ) (hh : 1 ≤ h)
    (hl : 0 ≤ l) (hl' : l ≤ (r:ℤ)-2*h) (hp : 0 ≤ p) (hp' : p ≤ 2*h-2)
    (i j : ℤ) (hi : 1 ≤ i) (hi' : i ≤ r) (hj : 1 ≤ j) (hj' : j ≤ r) (hne : i ≠ j) :
    let A := tileStart r h l p i
    let B := tileStart r h l p j
    A+tileWidth h i ≤ B ∨ B+tileWidth h j ≤ A := by
  simp only [tileStart, tileWidth, isMatched]
  split_ifs <;> omega

private def tileTail (r : ℕ) (h l p i : ℤ) : ℤ :=
  if i=0 then 5 else if i=h then 4 else if i=2*h then 14 else tileStart r h l p i

private theorem tile_base_offset (r : ℕ) (h l p j : ℤ) :
    tileBase r h l p j + 8 = tileStart r h l p j + tileWidth h j := by
  unfold tileBase tileWidth
  split_ifs <;> omega

private theorem tile_tail_facts (r : ℕ) (h l p : ℤ) (hh : 1 ≤ h) (hr : 2*h ≤ r)
    (hl : 0 ≤ l) (hl' : l ≤ (r:ℤ)-2*h) (hp : 0 ≤ p) (hp' : p ≤ 2*h-2) :
    (∀ i : ℤ, 0 ≤ i → i ≤ 2*h →
      4 ≤ tileTail r h l p i ∧ tileTail r h l p i < 4*(period r:ℤ)+2*h+1) ∧
    (∀ i j : ℤ, 0 ≤ i → i ≤ 2*h → 0 ≤ j → j ≤ 2*h →
      tileTail r h l p i = tileTail r h l p j → i = j) ∧
    (∀ i j : ℤ, 0 ≤ i → i ≤ 2*h → 1 ≤ j → j ≤ r →
      tileTail r h l p i < tileBase r h l p j ∨
        tileBase r h l p j+7 < tileTail r h l p i) := by
  have t (i : ℤ) (hi : 1 ≤ i) (hir : i ≤ r) :=
    tile_bounds r h l p hh hr hl hl' hp hp' i hi hir
  have width (i : ℤ) : 8 ≤ tileWidth h i := by unfold tileWidth; split_ifs <;> omega
  have dis (i j : ℤ) (hi : 1 ≤ i) (hir : i ≤ r) (hj : 1 ≤ j) (hjr : j ≤ r) (he : i ≠ j) :=
    tile_disjoint r h l p hh hl hl' hp hp' i j hi hir hj hjr he
  refine ⟨?_, ?_, ?_⟩
  · intro i hi hi'
    unfold tileTail
    split_ifs with h₀ h₁ h₂
    all_goals try (unfold period at *; omega)
    have := t i (by omega) (by omega)
    have := width i
    omega
  · intro i j hi hi' hj hj' he
    by_contra hne
    unfold tileTail at he
    split_ifs at he
    all_goals try omega
    all_goals
      first
      | have := t i (by omega) (by omega); omega
      | have := t j (by omega) (by omega); omega
      | have := dis i j (by omega) (by omega) (by omega) (by omega) hne
        have := width i
        have := width j
        omega
  · intro i j hi hi' hj hj'
    have hbj := tile_base_offset r h l p j
    have hbt := t j hj hj'
    have hb₀ : tileStart r h l p j ≤ tileBase r h l p j := by
      unfold tileBase
      split_ifs <;> omega
    unfold tileTail
    split_ifs with h₀ h₁ h₂
    · omega
    · omega
    · rcases hbt.1 with ⟨he, hs⟩ | ⟨_, hs⟩
      · subst j
        have hw : tileWidth h h = 8 := by simp [tileWidth, isMatched]
        rw [hw] at hbj
        omega
      · omega
    · by_cases he : i=j
      · subst j
        left
        unfold tileBase
        rw [if_pos (show isMatched h i from ⟨by omega, h₁⟩)]
        omega
      · have := dis i j (by omega) (by omega) hj hj' he
        have := width i
        omega

set_option maxHeartbeats 3000000 in
private theorem tile_witness (r h l p : ℕ) (hh : 1 ≤ h) (hr : 2*h ≤ r)
    (hl : l ≤ r-2*h) (hp : p ≤ 2*h-2) (up : Bool)
    (hJ : let J : ℤ := 8*(l:ℤ)+9*((p:ℤ)+if up then 1 else 0)
      (2*(period r:ℤ)-1-2*J).natAbs = 1 ∨ (2*(period r:ℤ)-1-2*J).natAbs = 3) :
    smallWitness (4*period r+2*h+1) := by
  classical
  let d := period r
  let base := tileBase r h l p
  let tail := tileTail r h l p
  let turn := tileTurn h up
  let B := orientedBase r base turn
  let J : ℤ := 8*(l:ℤ)+9*((p:ℤ)+if up then 1 else 0)
  let a (k : ℕ) := if k < 4*d then predicted d B k else tail ((k:ℤ)-4*(d:ℤ))
  have hd : 0 < d := by dsimp [d, period]; omega
  have hh' : h < d := by dsimp [d, period]; omega
  obtain ⟨htb, hti, htg⟩ := tile_tail_facts r h l p
    (by omega) (by omega) (by omega) (by omega) (by omega) (by omega)
  have tb (j : ℤ) (hj : 1 ≤ j) (hj' : j ≤ r) :
      6 ≤ base j ∧ base j+8 ≤ 4*(d:ℤ)+2*h+1 := by
    have ht := tile_bounds r h l p (by omega) (by omega) (by omega) (by omega)
      (by omega) (by omega) j hj hj'
    have ho := tile_base_offset r h l p j
    have hlo : tileStart r h l p j ≤ base j := by
      unfold base tileBase; split_ifs <;> omega
    change base j+8 = _ at ho
    dsimp at ht
    exact ⟨by omega, by omega⟩
  have td (i j : ℤ) (hi : 1 ≤ i) (hi' : i ≤ r) (hj : 1 ≤ j) (hj' : j ≤ r) (hne : i ≠ j) :
      base i+7 < base j ∨ base j+7 < base i := by
    have ht := tile_disjoint r h l p (by omega) (by omega) (by omega) (by omega)
      (by omega) i j hi hi' hj hj' hne
    have hi₀ := tile_base_offset r h l p i
    have hj₀ := tile_base_offset r h l p j
    change base i+8 = _ at hi₀
    change base j+8 = _ at hj₀
    have hlo (k : ℤ) : tileStart r h l p k ≤ base k := by
      unfold base tileBase; split_ifs <;> omega
    have := hlo i
    have := hlo j
    dsimp at ht
    omega
  have ha₀ : a 0 = 1 := by
    have hz : (0:ℕ) < 4*d := by omega
    simp only [a, if_pos hz, Nat.cast_zero]
    simp [predicted, profile]
  have hab (k : ℕ) (hk : 0 < k) (hkn : k < 4*d+2*h+1) :
      1 ≤ a k ∧ a k < (4*d+2*h+1 : ℕ) := by
    unfold a
    split_ifs with hc
    · rcases oriented_central r base turn hk hc with ⟨ha, hb, _⟩ | ⟨j,o,hj,hj',ho,ho',he,_⟩
      · change 1 ≤ predicted d B k at ha
        change predicted d B k ≤ 3 at hb
        push_cast
        omega
      · have := tb j hj hj'
        change predicted d B k = base j+o at he
        push_cast
        omega
    · have ht := htb ((k:ℤ)-4*d) (by omega) (by omega)
      change 4 ≤ tail ((k:ℤ)-4*d) ∧ tail ((k:ℤ)-4*d) < 4*(d:ℤ)+2*h+1 at ht
      push_cast
      omega
  have mixed (k j : ℕ) (hk : 0 < k) (hc : k < 4*d) (hj : 4*d ≤ j) (hj' : j < 4*d+2*h+1) :
      predicted d B k ≠ tail ((j:ℤ)-4*d) := by
    intro he
    rcases oriented_central r base turn hk hc with ⟨ha, hb, _⟩ | ⟨s,o,hs,hs',ho,ho',he',_⟩
    · have ht := (htb ((j:ℤ)-4*d) (by omega) (by omega)).1
      change 4 ≤ tail ((j:ℤ)-4*d) at ht
      change predicted d B k ≤ 3 at hb
      omega
    · have ht := htg ((j:ℤ)-4*d) s (by omega) (by omega) hs hs'
      change tail ((j:ℤ)-4*d) < base s ∨ base s+7 < tail ((j:ℤ)-4*d) at ht
      change predicted d B k = base s+o at he'
      omega
  have hai (k j : ℕ) (hk : 0 < k) (hj : 0 < j) (hkn : k < 4*d+2*h+1)
      (hjn : j < 4*d+2*h+1) (he : a k = a j) : k=j := by
    unfold a at he
    by_cases hc : k < 4*d <;> by_cases hc' : j < 4*d <;>
      simp only [hc, hc', if_true, if_false] at he
    · rcases oriented_central r base turn hk hc with ⟨ha₁, ha₂, hk'⟩ | ⟨s,o,hs,hs',ho,ho',hk₁,hk'⟩
      all_goals rcases oriented_central r base turn hj hc' with ⟨hb₁, hb₂, hj'⟩ |
        ⟨t,v,ht,ht',hv,hv',hj₁,hj'⟩
      · change (k:ℤ)=predicted d B k*(d:ℤ) at hk'
        change (j:ℤ)=predicted d B j*(d:ℤ) at hj'
        rw [he, ← hj'] at hk'
        exact_mod_cast hk'
      · have := tb t ht ht'
        change predicted d B k ≤ 3 at ha₂
        change predicted d B j = base t+v at hj₁
        omega
      · have := tb s hs hs'
        change predicted d B j ≤ 3 at hb₂
        change predicted d B k = base s+o at hk₁
        omega
      · change predicted d B k = base s+o at hk₁
        change predicted d B j = base t+v at hj₁
        have he₁ : s=t := by
          by_contra hne
          have := td s t hs hs' ht ht' hne
          omega
        subst t
        have he₂ : o=v := by omega
        subst v
        omega
    · exact (mixed k j hk hc (by omega) hjn he).elim
    · exact (mixed j k hj hc' (by omega) hkn he.symm).elim
    · have he' := hti ((k:ℤ)-4*d) ((j:ℤ)-4*d) (by omega) (by omega)
        (by omega) (by omega) he
      omega
  obtain ⟨σ, hσ⟩ := realize a ha₀ (fun _ => hab _) hai
  have extension (k : ℕ) (hk : k ≤ 4*d+2*h) :
      a k = predicted d B k + borderError d h J k := by
    by_cases hc : k < 4*d
    · simp [a, hc, borderError, show k ≠ 4*d+h by omega, show k ≠ 4*d+2*h by omega]
    · let j : ℤ := (k:ℤ)-4*d
      have hj : 0 ≤ j := by dsimp [j]; omega
      have hj' : j ≤ 2*h := by dsimp [j]; omega
      have hk' : (k:ℤ) = 4*(period r:ℤ)+j := by dsimp [j,d]; ring
      have ee (x : ℕ) : k=4*d+x ↔ j=x := by dsimp [j]; omega
      simp only [a, if_neg hc]
      change tail j = predicted d B k + borderError d h J k
      rw [hk']
      by_cases h₀ : j=0
      · rw [h₀, add_zero, predicted_multiple d B hd]
        simp [tail, tileTail, profile, borderError,
          show k ≠ 4*d+h from mt (ee h).mp (by omega),
          show k ≠ 4*d+2*h by have := ee (2*h); push_cast at this; omega]
      · rw [show predicted d B (4*(period r:ℤ)+j) =
          base j+(if turn j then 8 else -1) by
            simpa using oriented_low r base turn 4 j (by omega) (by omega)]
        have eeh : k=4*d+h ↔ j=(h:ℤ) := ee h
        have ee2h : k=4*d+2*h ↔ j=2*(h:ℤ) := by simpa only [Nat.cast_mul, Nat.cast_ofNat] using ee (2*h)
        unfold tail base turn
        by_cases hh₁ : j=(h:ℤ)
        · simp [tileTail, tileBase, tileStart, tileTurn, isMatched, h₀, hh₁,
            borderError, eeh.mpr hh₁, show h ≠ 0 by omega]
        · by_cases hh₂ : j=2*(h:ℤ)
          · cases up <;> simp [tileTail, tileBase, tileStart, tileTurn, isMatched, hh₂,
              borderError, ee2h.mpr hh₂, J] <;> omega
          · simp [tileTail, tileBase, tileTurn, isMatched, h₀, hh₁, hh₂, borderError,
              mt eeh.mp hh₁, mt ee2h.mp hh₂, show j < 2*(h:ℤ) by omega]
  refine ⟨σ, ?_⟩
  rw [hσ, sparse_border d h B (by omega) hh' J a extension (oriented_slope r base turn), abs_signed]
  exact hJ

/-- The four choices of tile placement from the table for odd dimensions at least 121. -/
private theorem infinite_coverage (n : ℕ) (hn : 121 ≤ n) (ho : Odd n) : smallWitness n := by
  let h := n%8/2+2
  let d := (n-2*h-1)/4
  let r := d/2
  obtain ⟨m, hm⟩ := ho
  have hh : 2 ≤ h ∧ h ≤ 5 := by dsimp [h]; omega
  have hdim : n = 4*d+2*h+1 := by
    dsimp [d,h]
    omega
  have hd : 29 ≤ d := by
    dsimp [h] at hh hdim
    omega
  have hdo : d%2=1 := by dsimp [h] at hdim; omega
  have hper : period r = d := by dsimp [period,r]; omega
  have hr : 2*h ≤ r := by dsimp [r]; omega
  have hlmax : (d+1)/8 ≤ r-2*h := by dsimp [r]; omega
  have finish (l p : ℕ) (up : Bool) (hl : l ≤ (d+1)/8) (hp : p ≤ 2*h-2)
      (hJ : let J : ℤ := 8*(l:ℤ)+9*((p:ℤ)+if up then 1 else 0)
        (2*(d:ℤ)-1-2*J).natAbs = 1 ∨ (2*(d:ℤ)-1-2*J).natAbs = 3) :
      smallWitness n := by
    have w := tile_witness r h l p (by omega) hr (hl.trans hlmax) hp up
      (by simpa only [hper] using hJ)
    rwa [hper, ← hdim] at w
  have hmod : d%8=1 ∨ d%8=3 ∨ d%8=5 ∨ d%8=7 := by omega
  rcases hmod with hm₁|hm₃|hm₅|hm₇
  · apply finish ((d-1)/8) 0 false (by omega) (by omega)
    simp only [Bool.false_eq_true, if_false, Nat.cast_zero, add_zero, mul_zero]
    left
    omega
  · apply finish ((d-11)/8) 0 true (by omega) (by omega)
    simp only [if_true, Nat.cast_zero, zero_add]
    right
    omega
  · apply finish ((d-29)/8) 2 true (by omega) (by omega)
    simp only [if_true, Nat.cast_ofNat]
    right
    omega
  · apply finish ((d+1)/8) 0 false (by omega) (by omega)
    simp only [Bool.false_eq_true, if_false, Nat.cast_zero, add_zero, mul_zero]
    right
    omega


/-! The finite witnesses use the tile construction for Table A and sparse
last-row certificates for Table B and the two exceptional dimensions. -/

set_option maxRecDepth 4096 in
private theorem finite17 : smallWitness 17 := by
  exact finite_border 3 2 (tableBase [12, 11]) (by decide)
    [12, 11, 1, 13, 10, 2, 14, 9, 3, 15, 8, 5, 16, 6, 4, 7]
    [(2, 2), (3, 2), (5, -3), (6, -5), (7, 1), (8, 1), (11, 2), (12, 6), (13, -2), (14, -1), (15, -3),
      (16, 1)] (3)
    (by decide) (by decide) (by decide +kernel) (by decide +kernel)
    (by decide) (by decide) (by decide) (by decide +kernel) (by decide) (by decide)

set_option maxRecDepth 4096 in
private theorem finite21 : smallWitness 21 := by
  exact finite_border 3 4 (tableBase [14, 13]) (by decide)
    [14, 13, 1, 15, 12, 2, 16, 11, 3, 17, 10, 5, 18, 9, 7, 20, 8, 6, 4, 19]
    [(0, 13), (1, 5), (2, 11), (3, -14), (4, -9), (5, -30), (6, -17), (7, 3), (8, 28), (9, 22), (10, 4),
      (11, 12), (13, -8), (14, -40), (15, -8), (16, 4), (17, 18), (18, 4), (20, 1)] (-3)
    (by decide) (by decide) (by decide +kernel) (by decide +kernel)
    (by decide) (by decide) (by decide) (by decide +kernel) (by decide) (by decide)

set_option maxRecDepth 4096 in
private theorem finite23 : smallWitness 23 := by
  exact finite_border 5 1 (tableBase [15, 14, 12, 13]) (by decide)
    [15, 14, 12, 13, 1, 17, 16, 10, 11, 2, 19, 18, 8, 9, 3, 21, 20, 6, 7, 5, 22, 4]
    [(1, 19), (2, -1), (5, 2), (6, -37), (8, -2), (9, 2), (10, -2), (11, 1), (12, 2), (13, 2), (14, -2),
      (16, 36), (17, -2), (21, -18), (22, 1)] (-3)
    (by decide) (by decide) (by decide +kernel) (by decide +kernel)
    (by decide) (by decide) (by decide) (by decide +kernel) (by decide) (by decide)

set_option maxRecDepth 4096 in
private theorem finite25 : smallWitness 25 := by
  exact finite_border 3 6 (tableBase [16, 15]) (by decide)
    [16, 15, 1, 17, 14, 2, 18, 13, 3, 19, 12, 5, 20, 11, 7, 21, 10, 9, 22, 6, 8, 23, 4, 24]
    [(0, -4), (1, -12), (2, -15), (3, 3), (4, 11), (5, 16), (6, 8), (7, -2), (8, 6), (9, -8), (10, 20),
      (11, 2), (12, -3), (13, -6), (15, 8), (16, -28), (17, -18), (18, -1), (19, 20), (20, 9), (21, -3),
      (22, -3), (24, 1)] (-1)
    (by decide) (by decide) (by decide +kernel) (by decide +kernel)
    (by decide) (by decide) (by decide) (by decide +kernel) (by decide) (by decide)

set_option maxRecDepth 4096 in
private theorem finite27 : smallWitness 27 := by
  exact finite_border 5 3 (tableBase [11, 20, 21, 10]) (by decide)
    [11, 20, 21, 10, 1, 12, 19, 22, 9, 2, 13, 18, 23, 8, 3, 14, 17, 24, 7, 5, 15, 16, 26, 4, 6, 25]
    [(3, -4), (4, -5), (5, -3), (7, -1), (8, 7), (9, 11), (10, 5), (11, 1), (12, 1), (13, -1), (14, -1),
      (18, -6), (19, -10), (20, -4), (21, -2), (23, 3), (24, 5), (25, 2), (26, 1)] (3)
    (by decide) (by decide) (by decide +kernel) (by decide +kernel)
    (by decide) (by decide) (by decide) (by decide +kernel) (by decide) (by decide)

set_option maxRecDepth 4096 in
private theorem finite29 : smallWitness 29 := by
  exact finite_border 5 4 (tableBase [22, 11, 10, 23]) (by decide)
    [22, 11, 10, 23, 1, 21, 12, 9, 24, 2, 20, 13, 8, 25, 3, 19, 14, 7, 26, 5, 18, 15, 6, 28, 4, 17, 27, 16]
    [(4, -5), (5, -17), (6, -8), (7, -4), (9, 9), (10, 33), (11, 17), (12, 7), (13, 1), (14, -1), (19,
      -8), (20, -32), (21, -18), (22, -6), (23, -2), (24, 4), (25, 16), (26, 9), (27, 3), (28, 1)] (1)
    (by decide) (by decide) (by decide +kernel) (by decide +kernel)
    (by decide) (by decide) (by decide) (by decide +kernel) (by decide) (by decide)

private theorem finite31 : smallWitness 31 :=
  tile_witness 3 1 1 0 (by decide) (by decide) (by decide) (by decide)
    false (by decide)

set_option maxRecDepth 4096 in
private theorem finite33 : smallWitness 33 := by
  exact finite_border 7 2 (tableBase [28, 9, 19, 20, 10, 29]) (by decide)
    [28, 9, 19, 20, 10, 29, 1, 27, 8, 18, 21, 11, 30, 2, 26, 7, 17, 22, 12, 31, 3, 25, 6, 16, 23, 13,
      32, 5, 24, 4, 14, 15]
    [(2, 9), (3, 1), (4, -1), (7, -1), (8, -1), (9, -17), (10, -1), (11, 3), (12, 1), (13, -1), (14, 1),
      (15, 1), (16, 1), (17, -1), (18, -1), (19, -1), (20, 1), (23, 16), (24, 2), (25, -2), (30, -8),
      (31, -1), (32, 1)] (-3)
    (by decide) (by decide) (by decide +kernel) (by decide +kernel)
    (by decide) (by decide) (by decide) (by decide +kernel) (by decide) (by decide)

set_option maxRecDepth 4096 in
private theorem finite37 : smallWitness 37 := by
  exact finite_border 7 4 (tableBase [21, 32, 12, 11, 31, 22]) (by decide)
    [21, 32, 12, 11, 31, 22, 1, 20, 33, 13, 10, 30, 23, 2, 19, 34, 14, 9, 29, 24, 3, 18, 35, 15, 8, 28,
      25, 5, 17, 36, 16, 6, 26, 27, 7, 4]
    [(4, 8), (5, 3), (6, -2), (9, 1), (10, -1), (11, -15), (12, -5), (13, 3), (14, -1), (15, 1), (16,
      -1), (17, 1), (18, 1), (19, -1), (20, 1), (25, 14), (26, 6), (27, -4), (28, 2), (29, -2), (32,
      -7), (33, -3), (34, 2), (35, -1), (36, 1)] (-1)
    (by decide) (by decide) (by decide +kernel) (by decide +kernel)
    (by decide) (by decide) (by decide) (by decide +kernel) (by decide) (by decide)

private theorem finite39 : smallWitness 39 :=
  tile_witness 4 1 0 0 (by decide) (by decide) (by decide) (by decide)
    true (by decide)

private theorem finite41 : smallWitness 41 :=
  tile_witness 4 2 0 0 (by decide) (by decide) (by decide) (by decide)
    true (by decide)

set_option maxRecDepth 4096 in
private theorem finite43 : smallWitness 43 := by
  exact finite_border 9 3 (tableBase [10, 38, 19, 29, 28, 18, 39, 11]) (by decide)
    [10, 38, 19, 29, 28, 18, 39, 11, 1, 9, 37, 20, 30, 27, 17, 40, 12, 2, 8, 36, 21, 31, 26, 16, 41, 13,
      3, 7, 35, 22, 32, 25, 15, 42, 14, 5, 6, 34, 24, 33, 23, 4]
    [(3, -11), (4, -1), (6, -1), (9, -1), (10, 1), (11, 1), (12, 21), (13, 1), (14, -1), (15, 3), (16,
      1), (17, -1), (18, 1), (19, -1), (20, -1), (21, -1), (22, 1), (23, 1), (24, -1), (25, -1), (26,
      1), (30, -20), (31, -2), (33, -2), (39, 10), (40, 1), (42, 1)] (-3)
    (by decide) (by decide) (by decide +kernel) (by decide +kernel)
    (by decide) (by decide) (by decide) (by decide +kernel) (by decide) (by decide)

set_option maxRecDepth 4096 in
private theorem finite45 : smallWitness 45 := by
  exact finite_border 9 4 (tableBase [20, 29, 39, 9, 10, 40, 30, 21]) (by decide)
    [20, 29, 39, 9, 10, 40, 30, 21, 1, 19, 28, 38, 8, 11, 41, 31, 22, 2, 18, 27, 37, 7, 12, 42, 32, 23,
      3, 17, 26, 36, 6, 13, 43, 33, 24, 5, 16, 25, 35, 4, 14, 44, 34, 15]
    [(4, 11), (8, -1), (9, -1), (10, -1), (11, -1), (12, -1), (13, -21), (14, 1), (15, 1), (16, 1), (17,
      3), (18, 1), (19, 1), (20, 1), (21, 1), (22, 1), (23, -1), (24, -1), (25, -1), (26, -1), (31, 20),
      (35, -2), (40, -10), (44, 1)] (-3)
    (by decide) (by decide) (by decide +kernel) (by decide +kernel)
    (by decide) (by decide) (by decide) (by decide +kernel) (by decide) (by decide)

private theorem finite47 : smallWitness 47 :=
  tile_witness 5 1 0 0 (by decide) (by decide) (by decide) (by decide)
    true (by decide)

private theorem finite49 : smallWitness 49 :=
  tile_witness 5 2 0 0 (by decide) (by decide) (by decide) (by decide)
    true (by decide)

set_option maxRecDepth 4096 in
private theorem finite51 : smallWitness 51 := by
  exact finite_border 11 3 (tableBase [28, 37, 9, 46, 19, 20, 47, 10, 38, 29]) (by decide)
    [28, 37, 9, 46, 19, 20, 47, 10, 38, 29, 1, 27, 36, 8, 45, 18, 21, 48, 11, 39, 30, 2, 26, 35, 7, 44,
      17, 22, 49, 12, 40, 31, 3, 25, 34, 6, 43, 16, 23, 50, 13, 41, 32, 5, 24, 33, 4, 42, 15, 14]
    [(3, 11), (6, -1), (11, -1), (12, -1), (13, -1), (14, -21), (15, 1), (16, 1), (17, 3), (18, 1), (19,
      1), (20, -1), (21, -1), (22, 1), (23, 1), (24, 1), (25, 1), (26, -1), (27, -1), (28, -1), (29,
      -1), (30, -1), (31, 1), (32, 1), (36, 20), (39, -2), (47, -10), (50, 1)] (1)
    (by decide) (by decide) (by decide +kernel) (by decide +kernel)
    (by decide) (by decide) (by decide) (by decide +kernel) (by decide) (by decide)

set_option maxRecDepth 4096 in
private theorem finite53 : smallWitness 53 := by
  exact finite_border 11 4 (tableBase [29, 38, 20, 9, 47, 48, 10, 21, 39, 30]) (by decide)
    [29, 38, 20, 9, 47, 48, 10, 21, 39, 30, 1, 28, 37, 19, 8, 46, 49, 11, 22, 40, 31, 2, 27, 36, 18, 7,
      45, 50, 12, 23, 41, 32, 3, 26, 35, 17, 6, 44, 51, 13, 24, 42, 33, 5, 25, 34, 16, 4, 43, 52, 14,
      15]
    [(4, 11), (8, -1), (11, -1), (12, -1), (13, -1), (14, -1), (15, -21), (16, 1), (17, 1), (18, 1),
      (19, 3), (20, 1), (21, -1), (22, 1), (23, 1), (24, 1), (25, 1), (26, 1), (27, -1), (28, -1), (29,
      -1), (30, -1), (31, -1), (32, 1), (37, 20), (41, -2), (48, -10), (52, 1)] (1)
    (by decide) (by decide) (by decide +kernel) (by decide +kernel)
    (by decide) (by decide) (by decide) (by decide +kernel) (by decide) (by decide)

set_option maxRecDepth 4096 in
private theorem finite55 : smallWitness 55 := by
  exact finite_border 11 5 (tableBase [20, 29, 39, 49, 9, 10, 50, 40, 30, 21]) (by decide)
    [20, 29, 39, 49, 9, 10, 50, 40, 30, 21, 1, 19, 28, 38, 48, 8, 11, 51, 41, 31, 22, 2, 18, 27, 37, 47,
      7, 12, 52, 42, 32, 23, 3, 17, 26, 36, 46, 6, 13, 53, 43, 33, 24, 5, 16, 25, 35, 45, 4, 14, 54, 44,
      34, 15]
    [(5, 11), (10, -1), (11, -1), (12, -1), (13, -1), (14, -1), (15, -1), (16, -21), (17, 1), (18, 1),
      (19, 1), (20, 1), (21, 3), (22, 1), (23, 1), (24, 1), (25, 1), (26, 1), (27, 1), (28, -1), (29,
      -1), (30, -1), (31, -1), (32, -1), (38, 20), (43, -2), (49, -10), (54, 1)] (1)
    (by decide) (by decide) (by decide +kernel) (by decide +kernel)
    (by decide) (by decide) (by decide) (by decide +kernel) (by decide) (by decide)

set_option maxRecDepth 4096 in
private theorem finite57 : smallWitness 57 := by
  exact finite_border 13 2 (tableBase [36, 18, 27, 10, 44, 52, 53, 45, 9, 28, 17, 37]) (by decide)
    [36, 18, 27, 10, 44, 52, 53, 45, 9, 28, 17, 37, 1, 35, 19, 26, 11, 43, 51, 54, 46, 8, 29, 16, 38, 2,
      34, 20, 25, 12, 42, 50, 55, 47, 7, 30, 15, 39, 3, 33, 21, 24, 13, 41, 49, 56, 48, 6, 31, 14, 40,
      5, 32, 23, 22, 4]
    [(2, -12), (3, -1), (4, -1), (13, -1), (14, 1), (15, 23), (16, 1), (17, 3), (18, -1), (19, 1), (20,
      -1), (21, -1), (22, 1), (23, 1), (24, -1), (25, 1), (26, 1), (27, -1), (28, -1), (29, 1), (30,
      -1), (31, 1), (32, -1), (33, 1), (34, 1), (35, -1), (36, -1), (37, 1), (38, -1), (41, -22), (42,
      -2), (43, -2), (54, 11), (55, 1), (56, 1)] (3)
    (by decide) (by decide) (by decide +kernel) (by decide +kernel)
    (by decide) (by decide) (by decide) (by decide +kernel) (by decide) (by decide)

set_option maxRecDepth 4096 in
private theorem finite61 : smallWitness 61 := by
  exact finite_border 13 4 (tableBase [38, 47, 56, 19, 10, 28, 29, 11, 18, 57, 48, 39]) (by decide)
    [38, 47, 56, 19, 10, 28, 29, 11, 18, 57, 48, 39, 1, 37, 46, 55, 20, 9, 27, 30, 12, 17, 58, 49, 40,
      2, 36, 45, 54, 21, 8, 26, 31, 13, 16, 59, 50, 41, 3, 35, 44, 53, 22, 7, 25, 32, 14, 15, 60, 51,
      42, 5, 34, 43, 52, 24, 6, 23, 33, 4]
    [(4, -13), (6, -1), (8, -1), (13, -1), (14, 1), (15, 1), (16, 1), (17, 25), (18, -1), (19, 1), (20,
      -1), (21, 3), (22, -1), (23, -1), (24, 1), (25, 1), (26, 1), (27, -1), (28, -1), (29, -1), (30,
      -1), (31, 1), (32, 1), (33, 1), (34, -1), (35, 1), (36, 1), (37, -1), (38, -1), (43, -24), (45,
      -2), (47, -2), (56, 12), (58, 1), (60, 1)] (1)
    (by decide) (by decide) (by decide +kernel) (by decide +kernel)
    (by decide) (by decide) (by decide) (by decide +kernel) (by decide) (by decide)

private theorem finite63 : smallWitness 63 :=
  tile_witness 7 1 2 0 (by decide) (by decide) (by decide) (by decide)
    false (by decide)

private theorem finite65 : smallWitness 65 :=
  tile_witness 7 2 2 0 (by decide) (by decide) (by decide) (by decide)
    false (by decide)

set_option maxRecDepth 4096 in
private theorem finite67 : smallWitness 67 := by
  exact finite_border 15 3 (tableBase [44, 53, 9, 62, 19, 35, 27, 28, 36, 20, 63, 10, 54, 45]) (by decide)
    [44, 53, 9, 62, 19, 35, 27, 28, 36, 20, 63, 10, 54, 45, 1, 43, 52, 8, 61, 18, 34, 26, 29, 37, 21,
      64, 11, 55, 46, 2, 42, 51, 7, 60, 17, 33, 25, 30, 38, 22, 65, 12, 56, 47, 3, 41, 50, 6, 59, 16,
      32, 24, 31, 39, 23, 66, 13, 57, 48, 5, 40, 49, 4, 58, 14, 15]
    [(3, 17), (4, 1), (6, -1), (15, -1), (16, -1), (17, -1), (18, -33), (19, -1), (20, 1), (21, 3), (22,
      1), (23, 1), (24, 1), (25, 1), (26, -1), (27, -1), (28, -1), (29, -1), (30, 1), (31, 1), (32, 1),
      (33, 1), (34, -1), (35, -1), (36, -1), (37, -1), (38, -1), (39, -1), (40, -1), (41, 1), (42, 1),
      (43, 1), (44, 1), (48, 32), (49, 2), (51, -2), (63, -16), (64, -1), (66, 1)] (-3)
    (by decide) (by decide) (by decide +kernel) (by decide +kernel)
    (by decide) (by decide) (by decide) (by decide +kernel) (by decide) (by decide)

set_option maxRecDepth 4096 in
private theorem finite69 : smallWitness 69 := by
  exact finite_border 15 4 (tableBase [46, 55, 64, 19, 28, 37, 10, 11, 38, 29, 18, 65, 56, 47]) (by decide)
    [46, 55, 64, 19, 28, 37, 10, 11, 38, 29, 18, 65, 56, 47, 1, 45, 54, 63, 20, 27, 36, 9, 12, 39, 30,
      17, 66, 57, 48, 2, 44, 53, 62, 21, 26, 35, 8, 13, 40, 31, 16, 67, 58, 49, 3, 43, 52, 61, 22, 25,
      34, 7, 14, 41, 32, 15, 68, 59, 50, 5, 42, 51, 60, 24, 23, 33, 4, 6]
    [(4, -15), (5, -3), (6, -1), (7, -1), (8, -1), (15, -1), (16, 1), (17, 1), (18, 1), (19, 29), (20,
      5), (21, 1), (22, 1), (23, 3), (24, -1), (25, -1), (26, -1), (27, 1), (28, 1), (29, 1), (30, 1),
      (31, -1), (32, -1), (33, -1), (34, -1), (35, 1), (36, 1), (37, 1), (38, -1), (39, 1), (40, 1),
      (41, 1), (42, -1), (43, -1), (44, -1), (49, -28), (50, -6), (51, -2), (52, -2), (53, -2), (64,
      14), (65, 3), (66, 1), (67, 1), (68, 1)] (1)
    (by decide) (by decide) (by decide +kernel) (by decide +kernel)
    (by decide) (by decide) (by decide) (by decide +kernel) (by decide) (by decide)

private theorem finite71 : smallWitness 71 :=
  tile_witness 8 1 1 0 (by decide) (by decide) (by decide) (by decide)
    true (by decide)

private theorem finite73 : smallWitness 73 :=
  tile_witness 8 2 0 1 (by decide) (by decide) (by decide) (by decide)
    true (by decide)

private theorem finite75 : smallWitness 75 :=
  tile_witness 8 3 0 1 (by decide) (by decide) (by decide) (by decide)
    true (by decide)

private theorem finite77 : smallWitness 77 :=
  tile_witness 8 4 0 1 (by decide) (by decide) (by decide) (by decide)
    true (by decide)

private theorem finite79 : smallWitness 79 :=
  tile_witness 9 1 1 0 (by decide) (by decide) (by decide) (by decide)
    true (by decide)

private theorem finite81 : smallWitness 81 :=
  tile_witness 9 2 0 1 (by decide) (by decide) (by decide) (by decide)
    true (by decide)

private theorem finite85 : smallWitness 85 :=
  tile_witness 9 4 0 1 (by decide) (by decide) (by decide) (by decide)
    true (by decide)

set_option maxRecDepth 4096 in
private theorem finite87 : smallWitness 87 := by
  exact finite_border 19 5 (tableBase [19, 28, 46, 55, 9, 64, 73, 82, 37, 36, 83, 74, 65, 10, 56, 47, 29, 20]) (by decide)
    [19, 28, 46, 55, 9, 64, 73, 82, 37, 36, 83, 74, 65, 10, 56, 47, 29, 20, 1, 18, 27, 45, 54, 8, 63,
      72, 81, 38, 35, 84, 75, 66, 11, 57, 48, 30, 21, 2, 17, 26, 44, 53, 7, 62, 71, 80, 39, 34, 85, 76,
      67, 12, 58, 49, 31, 22, 3, 16, 25, 43, 52, 6, 61, 70, 79, 40, 33, 86, 77, 68, 13, 59, 50, 32, 23,
      5, 15, 24, 42, 51, 4, 60, 69, 78, 41, 14]
    [(5, 19), (10, -1), (19, -1), (20, -1), (21, -1), (22, -1), (23, -1), (24, -37), (25, 1), (26, 1),
      (27, 1), (28, 1), (29, 3), (30, 1), (31, 1), (32, 1), (33, -1), (34, 1), (35, -1), (36, -1), (37,
      -1), (38, 1), (39, 1), (40, 1), (41, 1), (42, 1), (43, 1), (44, -1), (45, -1), (46, -1), (47, -1),
      (48, -1), (49, -1), (50, -1), (51, -1), (52, 1), (53, -1), (54, 1), (55, 1), (56, 1), (62, 36),
      (67, -2), (81, -18), (86, 1)] (1)
    (by decide) (by decide) (by decide +kernel) (by decide +kernel)
    (by decide) (by decide) (by decide) (by decide +kernel) (by decide) (by decide)

set_option maxRecDepth 4096 in
private theorem finite89 : smallWitness 89 := by
  exact finite_border 19 6 (tableBase [19, 28, 46, 55, 64, 9, 37, 73, 83, 84, 74, 36, 10, 65, 56, 47, 29, 20]) (by decide)
    [19, 28, 46, 55, 64, 9, 37, 73, 83, 84, 74, 36, 10, 65, 56, 47, 29, 20, 1, 18, 27, 45, 54, 63, 8,
      38, 72, 82, 85, 75, 35, 11, 66, 57, 48, 30, 21, 2, 17, 26, 44, 53, 62, 7, 39, 71, 81, 86, 76, 34,
      12, 67, 58, 49, 31, 22, 3, 16, 25, 43, 52, 61, 6, 40, 70, 80, 87, 77, 33, 13, 68, 59, 50, 32, 23,
      5, 15, 24, 42, 51, 60, 4, 41, 69, 79, 88, 78, 14]
    [(6, 19), (12, -1), (19, -1), (20, -1), (21, -1), (22, -1), (23, -1), (24, -1), (25, -37), (26, 1),
      (27, 1), (28, 1), (29, 1), (30, 1), (31, 3), (32, -1), (33, 1), (34, 1), (35, -1), (36, -1), (37,
      1), (38, 1), (39, 1), (40, 1), (41, 1), (42, 1), (43, 1), (44, 1), (45, -1), (46, -1), (47, -1),
      (48, -1), (49, -1), (50, -1), (51, 1), (52, -1), (53, -1), (54, 1), (55, 1), (56, -1), (63, 36),
      (69, -2), (82, -18), (88, 1)] (1)
    (by decide) (by decide) (by decide +kernel) (by decide +kernel)
    (by decide) (by decide) (by decide) (by decide +kernel) (by decide) (by decide)

set_option maxRecDepth 4096 in
private theorem finite91 : smallWitness 91 := by
  exact finite_border 19 7 (tableBase [20, 29, 47, 56, 38, 65, 9, 75, 85, 86, 76, 10, 66, 37, 57, 48, 30, 21]) (by decide)
    [20, 29, 47, 56, 38, 65, 9, 75, 85, 86, 76, 10, 66, 37, 57, 48, 30, 21, 1, 19, 28, 46, 55, 39, 64,
      8, 74, 84, 87, 77, 11, 67, 36, 58, 49, 31, 22, 2, 18, 27, 45, 54, 40, 63, 7, 73, 83, 88, 78, 12,
      68, 35, 59, 50, 32, 23, 3, 17, 26, 44, 53, 41, 62, 6, 72, 82, 89, 79, 13, 69, 34, 60, 51, 33, 24,
      5, 16, 25, 43, 52, 42, 61, 4, 71, 81, 90, 80, 14, 70, 15]
    [(7, 19), (14, -1), (19, -1), (20, -1), (21, 1), (22, -1), (23, -1), (24, -1), (25, -1), (26, -37),
      (27, 1), (28, 1), (29, 1), (30, 1), (31, -1), (32, 1), (33, 3), (34, 1), (35, 1), (36, -1), (37,
      -1), (38, 1), (39, 1), (40, -1), (41, 1), (42, 1), (43, 1), (44, 1), (45, 1), (46, -1), (47, -1),
      (48, -1), (49, -1), (50, 1), (51, -1), (52, -1), (53, -1), (54, -1), (55, 1), (56, 1), (64, 36),
      (71, -2), (83, -18), (90, 1)] (1)
    (by decide) (by decide) (by decide +kernel) (by decide +kernel)
    (by decide) (by decide) (by decide) (by decide +kernel) (by decide) (by decide)

set_option maxRecDepth 4096 in
private theorem finite93 : smallWitness 93 := by
  exact finite_border 19 8 (tableBase [20, 29, 38, 47, 57, 67, 77, 9, 87, 88, 10, 78, 68, 58, 48, 37, 30, 21]) (by decide)
    [20, 29, 38, 47, 57, 67, 77, 9, 87, 88, 10, 78, 68, 58, 48, 37, 30, 21, 1, 19, 28, 39, 46, 56, 66,
      76, 8, 86, 89, 11, 79, 69, 59, 49, 36, 31, 22, 2, 18, 27, 40, 45, 55, 65, 75, 7, 85, 90, 12, 80,
      70, 60, 50, 35, 32, 23, 3, 17, 26, 41, 44, 54, 64, 74, 6, 84, 91, 13, 81, 71, 61, 51, 34, 33, 24,
      5, 16, 25, 42, 43, 53, 63, 73, 4, 83, 92, 14, 82, 72, 62, 52, 15]
    [(8, 19), (16, -1), (19, -1), (20, -1), (21, -1), (22, -1), (23, -1), (24, 1), (25, -1), (26, -1),
      (27, -37), (28, 1), (29, 1), (30, -1), (31, 1), (32, 1), (33, 1), (34, 1), (35, 3), (36, 1), (37,
      -1), (38, 1), (39, 1), (40, 1), (41, 1), (42, 1), (43, -1), (44, 1), (45, 1), (46, 1), (47, -1),
      (48, -1), (49, 1), (50, -1), (51, -1), (52, -1), (53, -1), (54, -1), (55, -1), (56, 1), (65, 36),
      (73, -2), (84, -18), (92, 1)] (1)
    (by decide) (by decide) (by decide +kernel) (by decide +kernel)
    (by decide) (by decide) (by decide) (by decide +kernel) (by decide) (by decide)

private theorem finite95 : smallWitness 95 :=
  tile_witness 11 1 3 0 (by decide) (by decide) (by decide) (by decide)
    false (by decide)

private theorem finite97 : smallWitness 97 :=
  tile_witness 11 2 3 0 (by decide) (by decide) (by decide) (by decide)
    false (by decide)

private theorem finite99 : smallWitness 99 :=
  tile_witness 11 3 3 0 (by decide) (by decide) (by decide) (by decide)
    false (by decide)

private theorem finite101 : smallWitness 101 :=
  tile_witness 11 4 3 0 (by decide) (by decide) (by decide) (by decide)
    false (by decide)

private theorem finite103 : smallWitness 103 :=
  tile_witness 12 1 2 0 (by decide) (by decide) (by decide) (by decide)
    true (by decide)

private theorem finite105 : smallWitness 105 :=
  tile_witness 12 2 1 1 (by decide) (by decide) (by decide) (by decide)
    true (by decide)

private theorem finite109 : smallWitness 109 :=
  tile_witness 12 4 1 1 (by decide) (by decide) (by decide) (by decide)
    true (by decide)

private theorem finite111 : smallWitness 111 :=
  tile_witness 13 1 2 0 (by decide) (by decide) (by decide) (by decide)
    true (by decide)

private theorem finite113 : smallWitness 113 :=
  tile_witness 13 2 0 2 (by decide) (by decide) (by decide) (by decide)
    true (by decide)

private theorem finite115 : smallWitness 115 :=
  tile_witness 13 3 0 2 (by decide) (by decide) (by decide) (by decide)
    true (by decide)

private theorem finite117 : smallWitness 117 :=
  tile_witness 13 4 0 2 (by decide) (by decide) (by decide) (by decide)
    true (by decide)

private theorem finite119 : smallWitness 119 :=
  tile_witness 13 5 0 2 (by decide) (by decide) (by decide) (by decide)
    true (by decide)


private theorem finite_coverage (n : ℕ) (hn : 17 ≤ n) (hn' : n < 121)
    (ho : Odd n) (h19 : n ≠ 19) (h24 : n % 24 ≠ 11) : smallWitness n := by
  obtain ⟨m, hm⟩ := ho
  have casesN : n = 17 ∨ n = 21 ∨ n = 23 ∨ n = 25 ∨ n = 27 ∨ n = 29 ∨ n = 31 ∨ n = 33 ∨ n = 37 ∨ n =
    39 ∨ n = 41 ∨ n = 43 ∨ n = 45 ∨ n = 47 ∨ n = 49 ∨ n = 51 ∨ n = 53 ∨ n = 55 ∨ n = 57 ∨ n = 61 ∨ n
    = 63 ∨ n = 65 ∨ n = 67 ∨ n = 69 ∨ n = 71 ∨ n = 73 ∨ n = 75 ∨ n = 77 ∨ n = 79 ∨ n = 81 ∨ n = 85 ∨
    n = 87 ∨ n = 89 ∨ n = 91 ∨ n = 93 ∨ n = 95 ∨ n = 97 ∨ n = 99 ∨ n = 101 ∨ n = 103 ∨ n = 105 ∨ n =
    109 ∨ n = 111 ∨ n = 113 ∨ n = 115 ∨ n = 117 ∨ n = 119 := by omega
  rcases casesN with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
  · exact finite17
  · exact finite21
  · exact finite23
  · exact finite25
  · exact finite27
  · exact finite29
  · exact finite31
  · exact finite33
  · exact finite37
  · exact finite39
  · exact finite41
  · exact finite43
  · exact finite45
  · exact finite47
  · exact finite49
  · exact finite51
  · exact finite53
  · exact finite55
  · exact finite57
  · exact finite61
  · exact finite63
  · exact finite65
  · exact finite67
  · exact finite69
  · exact finite71
  · exact finite73
  · exact finite75
  · exact finite77
  · exact finite79
  · exact finite81
  · exact finite85
  · exact finite87
  · exact finite89
  · exact finite91
  · exact finite93
  · exact finite95
  · exact finite97
  · exact finite99
  · exact finite101
  · exact finite103
  · exact finite105
  · exact finite109
  · exact finite111
  · exact finite113
  · exact finite115
  · exact finite117
  · exact finite119

theorem witness (n : ℕ) (hn : 17 ≤ n) (ho : Odd n) (h₁ : n ≠ 19) (h₂ : n%24 ≠ 11) :
    smallWitness n := by
  by_cases h : 121 ≤ n
  · exact infinite_coverage n h ho
  · exact finite_coverage n hn (by omega) ho h₁ h₂

end A374242H1

theorem OMA.solution : OMA.R_oeis_a374242_R1.H1 := by
  intro n hn ho h₁ h₂ σ hne hfour _
  obtain ⟨τ,hτ⟩ := A374242H1.witness n hn ho h₁ h₂
  have hpos := Int.natAbs_pos.mpr hne
  obtain ⟨k,hk⟩ := hfour
  refine ⟨τ, ?_, ?_⟩
  · rcases hτ with h|h <;> rw [h] <;> decide
  · rcases hτ with h|h <;> omega
