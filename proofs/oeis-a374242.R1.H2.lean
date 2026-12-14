import OMAReductions.R_oeis_a374242_R1

/-! A unit determinant for the remaining even dimensions of A374242. -/

open scoped BigOperators
open Matrix OMA.S_oeis_a374242
open Finset

noncomputable section

namespace A374242H2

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

private theorem det_hyperbolic {t : ℕ} (B L : Matrix (Fin t) (Fin t) ℤ) :
    (Matrix.fromBlocks B L L.transpose 0).det = (-1)^t * L.det^2 := by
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
  have hmul : Matrix.fromBlocks B L L.transpose 0 * J =
      Matrix.fromBlocks L B 0 L.transpose := by
    simp [J, Matrix.fromBlocks_multiply]
  have hdet := congrArg Matrix.det hmul
  rw [Matrix.det_mul, hj, Matrix.det_fromBlocks_zero₂₁, Matrix.det_transpose] at hdet
  have hpow : ((-1 : ℤ)^t)^2 = 1 := by rw [← pow_mul, Nat.mul_comm, pow_mul]; norm_num
  calc
    (Matrix.fromBlocks B L L.transpose 0).det =
        ((Matrix.fromBlocks B L L.transpose 0).det * (-1)^t) * (-1)^t := by
      rw [mul_assoc, ← pow_two, hpow, mul_one]
    _ = (-1)^t * L.det^2 := by rw [hdet]; ring

set_option maxHeartbeats 2000000 in
/-- The first deviation contributes two triangular blocks, while the two
central diagonal blocks contribute only units. -/
private theorem determinant (d h : ℕ) (B : ℤ → ℤ) (hd : 0 < d) (a : ℕ → ℤ)
    (ha : ∀ k < 4*d+h, a k = predicted d B k) :
    (Matrix.of (fun i j : Fin (4*d+2*h) => toeplitz a i j)).det =
      (-1)^h * (a (4*d+h)-predicted d B (4*d+h : ℕ))^(2*h) := by
  classical
  let n := 4*d+2*h
  let t := 2*d+h
  let T : Matrix (Fin n) (Fin n) ℤ := Matrix.of fun i j => toeplitz a i j
  let U : Matrix (Fin n) (Fin n) ℤ := Matrix.of fun i j => basisVec d i j
  have hU : U.det = 1 := by
    rw [Matrix.det_of_isLowerTriangular U ?_]
    · simp [U, basis_top d _ hd]
    · intro i j hij
      change i.val < j.val at hij
      apply Finsupp.notMem_support_iff.mp
      intro hh
      have := (basis_supported d i j hh).2
      omega
  let g (i j : ℕ) := pair (toeplitz a) (basisVec d i) (basisVec d j)
  have hsym (i j : ℕ) : g i j = g j i := pair_symm _ (toeplitz_symm a) _ _
  have hmat (i j : Fin n) : (U*T*U.transpose) i j = g i j := by
    change _ = pair _ _ _
    rw [pair_matrix _ _ _ (n := n)
      (fun k hk => ((basis_supported d i k hk).2).trans_lt i.isLt)
      (fun k hk => ((basis_supported d j k hk).2).trans_lt j.isLt)]
    simp only [Matrix.mul_apply, Matrix.transpose_apply, U, T, Matrix.of_apply,
      Finset.sum_mul]
    rw [Finset.sum_comm]
    simp only [mul_assoc]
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
  let E := gramOrder d h
  let C : Matrix (Fin t) (Fin t) ℤ := Matrix.of fun i j => g (leftIndex d h i) (leftIndex d h j)
  have hblock : (U*T*U.transpose).submatrix E E = Matrix.fromBlocks C L L.transpose 0 := by
    ext (i|i) (j|j) <;> rw [Matrix.submatrix_apply, hmat]
    · rfl
    · rfl
    · exact hsym _ _
    · exact hY _ _
  have hdet : T.det = (Matrix.fromBlocks C L L.transpose 0).det := by
    rw [← hblock, Matrix.det_submatrix_equiv_self, Matrix.det_mul, Matrix.det_mul,
      Matrix.det_transpose, hU, one_mul, mul_one]
  change T.det = _
  rw [hdet, det_hyperbolic, hdiag]
  dsimp only [t]
  let c := a (4*d+h)-predicted d B (4*d+h : ℕ)
  change (-1:ℤ)^(2*d+h) * ((-1)^d * (-c)^h)^2 = (-1)^h*c^(2*h)
  have one (k : ℕ) : ((-1:ℤ)^k)^2 = 1 := by
    rw [← pow_mul, Nat.mul_comm, pow_mul]; norm_num
  have hc : ((-c)^h)^2 = c^(2*h) := by
    rw [← pow_mul, Nat.mul_comm h 2, pow_mul (-c) 2 h, neg_sq, ← pow_mul]
  rw [pow_add, pow_mul (-1 : ℤ) 2 d, mul_pow, one, one_mul, hc]
  norm_num


private def period (r : ℕ) : ℕ := 2*r+1

/-- The values below (4d) occupy three singleton values and disjoint
eight-element intervals. The tail fills the unused values. -/
private structure Layout (r w : ℕ) where
  base : ℤ → ℤ
  tail : ℕ → ℤ
  base_bounds : ∀ j : ℤ, 1 ≤ j → j ≤ r → 4 ≤ base j ∧ base j+7 < 4*(period r:ℤ)+w
  base_order : ∀ i j : ℤ, 1 ≤ i → i < j → j ≤ r → base i+7 < base j
  tail_bounds : ∀ i < w, 4 ≤ tail i ∧ tail i < 4*(period r:ℤ)+w
  tail_inj : ∀ i j, i < w → j < w → tail i = tail j → i = j
  tail_gap : ∀ i < w, ∀ j : ℤ, 1 ≤ j → j ≤ r → tail i < base j ∨ base j+7 < tail i

private def partner (r : ℕ) (base : ℤ → ℤ) (j : ℤ) : ℤ :=
  if j ≤ r then base j+3 else base ((period r:ℤ)-j)+4

private theorem partner_low (r : ℕ) (base : ℤ → ℤ) (l j : ℤ)
    (hj : 1 ≤ j) (hr : j ≤ r) :
    predicted (period r) (partner r base) (l*(period r:ℤ)+j) = base j+(3-l) := by
  rw [predicted_at _ _ (by unfold period; omega) _ _ (by omega) (by unfold period; omega)]
  simp only [if_neg (show j ≠ 0 by omega), partner, if_pos hr,
    if_neg (show ¬(period r:ℤ)-j ≤ r by unfold period; omega), sub_sub_cancel]
  ring

private theorem partner_high (r : ℕ) (base : ℤ → ℤ) (l j : ℤ)
    (hj : 1 ≤ j) (hr : j ≤ r) :
    predicted (period r) (partner r base) (l*(period r:ℤ)+((period r:ℤ)-j)) =
      base j+(4+l) := by
  rw [predicted_at _ _ (by unfold period; omega) _ _ (by unfold period; omega) (by omega)]
  simp only [if_neg (show (period r:ℤ)-j ≠ 0 by unfold period; omega),
    partner, if_neg (show ¬(period r:ℤ)-j ≤ r by unfold period; omega), sub_sub_cancel, if_pos hr]
  ring

private theorem partner_multiple (r : ℕ) (base : ℤ → ℤ) (l : ℤ) :
    predicted (period r) (partner r base) (l*(period r:ℤ)) = profile l := by
  simpa only [add_zero, ite_true, eq_self_iff_true] using
    predicted_at (period r) (partner r base) (by unfold period; omega) l 0
      (by omega) (by unfold period; omega)

private def coefficients {r w : ℕ} (data : Layout r w) (k : ℕ) : ℤ :=
  if k < 4*period r then predicted (period r) (partner r data.base) k
  else data.tail (k-4*period r)

private theorem coefficients_zero {r w : ℕ} (data : Layout r w) : coefficients data 0 = 1 := by
  rw [coefficients, if_pos (by unfold period; omega)]
  simpa [profile] using partner_multiple r data.base 0

private theorem central_values (r : ℕ) (base : ℤ → ℤ) {k : ℕ}
    (hk : 0 < k) (hk' : k < 4*period r) :
    let a := predicted (period r) (partner r base) k
    (1 ≤ a ∧ a ≤ 3 ∧ (k:ℤ)=a*(period r:ℤ)) ∨
      ∃ j o : ℤ, 1 ≤ j ∧ j ≤ r ∧ 0 ≤ o ∧ o ≤ 7 ∧
        a = base j+o ∧
        (k:ℤ) = if o ≤ 3 then (3-o)*(period r:ℤ)+j
          else (o-4)*(period r:ℤ)+((period r:ℤ)-j) := by
  let d : ℤ := period r
  let l : ℤ := (k:ℤ)/d
  let s : ℤ := (k:ℤ)%d
  have hd : 0 < d := by dsimp [d, period]; omega
  have hls : (k:ℤ) = l*d+s := by
    dsimp [l, s]
    rw [Int.ediv_mul_add_emod]
  have hll : 0 ≤ l := Int.ediv_nonneg (by omega) hd.le
  have hlu : l < 4 := (Int.ediv_lt_iff_lt_mul hd).2 (by dsimp [d]; omega)
  have hsl : 0 ≤ s := Int.emod_nonneg _ (ne_of_gt hd)
  have hsu : s < d := Int.emod_lt_of_pos _ hd
  dsimp only
  by_cases he : s=0
  · left
    rw [he, add_zero] at hls
    have hl : l ≠ 0 := by intro hh; rw [hh, zero_mul] at hls; omega
    rw [hls, partner_multiple]
    have hp : profile l = l := by interval_cases l <;> norm_num [profile] at *
    rw [hp]
    exact ⟨by omega, by omega, rfl⟩
  · by_cases hrs : s ≤ r
    · right
      refine ⟨s, 3-l, by omega, hrs, by omega, by omega, ?_, ?_⟩
      · rw [hls, partner_low r base l s (by omega) hrs]
      · rw [if_pos (by omega), show 3-(3-l)=l by omega, hls]
    · right
      have hrd : d-s ≤ r := by dsimp [d, period] at *; omega
      refine ⟨d-s, 4+l, by omega, hrd, by omega, by omega, ?_, ?_⟩
      · rw [show (k:ℤ)=l*d+(d-(d-s)) by rw [hls, sub_sub_cancel],
          partner_high r base _ _ (by omega) hrd]
      · rw [if_neg (by omega), show 4+l-4=l by omega, hls, sub_sub_cancel]

private theorem coefficients_bounds {r w : ℕ} (data : Layout r w)
    {k : ℕ} (hk : 0 < k) (hn : k < 4*period r+w) :
    1 ≤ coefficients data k ∧ coefficients data k < (4*period r+w : ℕ) := by
  unfold coefficients
  split_ifs with hc
  · rcases central_values r data.base hk hc with ⟨ha, hb, _⟩ | ⟨j, o, hj, hj', ho, ho', he, _⟩
    · unfold period at *; omega
    · have := data.base_bounds j hj hj'
      push_cast
      omega
  · have := data.tail_bounds (k-4*period r) (by omega)
    push_cast
    omega

private theorem coefficients_inj {r w : ℕ} (data : Layout r w)
    {k u : ℕ} (hk : 0 < k) (hu : 0 < u) (hkn : k < 4*period r+w) (hun : u < 4*period r+w)
    (he : coefficients data k = coefficients data u) : k=u := by
  have mixed {i j : ℕ} (hi : 0 < i) (hic : i < 4*period r) (hjc : 4*period r ≤ j)
      (hjn : j < 4*period r+w) :
      predicted (period r) (partner r data.base) i ≠ data.tail (j-4*period r) := by
    intro heq
    have htail := data.tail_bounds (j-4*period r) (by omega)
    rcases central_values r data.base hi hic with ⟨ha, hb, _⟩ | ⟨s,o,hs,hs',ho,ho',he',_⟩
    · omega
    · have := data.tail_gap (j-4*period r) (by omega) s hs hs'
      omega
  unfold coefficients at he
  by_cases hc : k < 4*period r <;> by_cases hc' : u < 4*period r <;>
    simp only [hc, hc', if_true, if_false] at he
  · rcases central_values r data.base hk hc with ⟨ha, hb, ha'⟩ | ⟨s,o,hs,hs',ho,ho',he₁,hk'⟩
    all_goals
      rcases central_values r data.base hu hc' with ⟨hc₁, hc₂, hu'⟩ | ⟨v,p,hv,hv',hp,hp',he₂,hu'⟩
    · have huEq : (k:ℤ)=(u:ℤ) := by rw [ha', he, ← hu']
      exact_mod_cast huEq
    · have := data.base_bounds v hv hv'
      omega
    · have := data.base_bounds s hs hs'
      omega
    · have hsv : s=v := by
        by_contra hh
        obtain hlt | hgt := lt_or_gt_of_ne hh
        · have := data.base_order s v hs hlt hv'
          omega
        · have := data.base_order v s hv hgt hs'
          omega
      subst v
      have hop : o=p := by omega
      subst p
      omega
  · exact False.elim (mixed hk hc (by omega) hun he)
  · exact False.elim (mixed hu hc' (by omega) hkn he.symm)
  · have := data.tail_inj (k-4*period r) (u-4*period r) (by omega) (by omega) he
    omega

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


private def baseA (j : ℤ) : ℤ := 8*j-2
private def tailA (i : ℕ) : ℤ := if i=0 then 5 else 4

private def layoutA (r : ℕ) (hr : 1 ≤ r) : Layout r 2 where
  base := baseA
  tail := tailA
  base_bounds := by intros; simp only [baseA, period, Nat.cast_add, Nat.cast_mul, Nat.cast_ofNat]; omega
  base_order := by intros; unfold baseA; omega
  tail_bounds := by intro i hi; unfold tailA period; split_ifs <;> omega
  tail_inj := by intro i j hi hj he; unfold tailA at he; split_ifs at he <;> omega
  tail_gap := by intro i hi j hj hj'; unfold tailA baseA; split_ifs <;> omega

private def baseB (j : ℤ) : ℤ := if j=1 then 7 else if j=2 then 16 else 8*j+2
private def beta (r : ℕ) : ℤ := if r=2 then 24 else 25

private def tailB (r : ℕ) (i : ℕ) : ℤ :=
  match i with
  | 0 => 5
  | 1 => 6
  | 2 => 15
  | 3 => 49-beta r
  | 4 => 4
  | _ => beta r

private def layoutB (r : ℕ) (hr : 2 ≤ r) : Layout r 6 where
  base := baseB
  tail := tailB r
  base_bounds := by
    intro j hj hj'
    unfold baseB period
    split_ifs <;> omega
  base_order := by
    intro i j hi hij hj
    unfold baseB
    split_ifs <;> omega
  tail_bounds := by
    intro i hi
    interval_cases i <;> norm_num [tailB, beta, period] <;> (try split_ifs) <;> omega
  tail_inj := by
    intro i j hi hj he
    interval_cases i <;> interval_cases j <;> simp only [tailB, beta] at he <;>
      (try split_ifs at he) <;> omega
  tail_gap := by
    intro i hi j hj hj'
    interval_cases i <;> simp only [tailB, beta, baseB] <;> split_ifs <;> omega

private def tail18 (i : ℕ) : ℤ :=
  match i with
  | 0 => 5
  | 1 => 7
  | 2 => 16
  | 3 => 6
  | 4 => 4
  | _ => 17

private def layout18 : Layout 1 6 where
  base := fun _ => 8
  tail := tail18
  base_bounds := by intro j hj hj'; norm_num [period]
  base_order := by intros; omega
  tail_bounds := by intro i hi; interval_cases i <;> norm_num [tail18, period]
  tail_inj := by
    intro i j hi hj he
    interval_cases i <;> interval_cases j <;> norm_num [tail18] at *
  tail_gap := by
    intro i hi j hj hj'
    interval_cases i <;> norm_num [tail18]

private theorem witness_of_layout {r h : ℕ} (data : Layout r (2*h))
    (hh : Odd h)
    (hAgree : ∀ i < h, data.tail i =
      predicted (period r) (partner r data.base) ((4*period r+i : ℕ) : ℤ))
    (hDelta : let δ := data.tail h -
      predicted (period r) (partner r data.base) ((4*period r+h : ℕ) : ℤ)
      δ=1 ∨ δ= -1) :
    ∃ σ : Equiv.Perm (Fin (4*period r+2*h-1)),
      (toep (n:=4*period r+2*h) σ).det = -1 := by
  have hd : 0 < period r := by unfold period; omega
  let a := coefficients data
  obtain ⟨σ, hσ⟩ := realize a (coefficients_zero data)
    (fun _ => coefficients_bounds data) (fun _ _ => coefficients_inj data)
  refine ⟨σ, ?_⟩
  rw [hσ, determinant (period r) h (partner r data.base) hd a]
  · have htail : a (4*period r+h) = data.tail h := by
      simp [a, coefficients, show 4*period r+h-4*period r=h by omega]
    rw [htail]
    rcases hDelta with hδ|hδ
    · rw [hδ, one_pow, mul_one]
      exact hh.neg_one_pow
    · rw [hδ, pow_mul]
      norm_num
      exact hh.neg_one_pow
  · intro k hk
    dsimp [a, coefficients]
    split_ifs with hs
    · rfl
    · have hu : k-4*period r < h := by omega
      simpa only [show 4*period r+(k-4*period r)=k by omega] using hAgree _ hu

private theorem witnessA (r : ℕ) (hr : 1 ≤ r) :
    ∃ σ : Equiv.Perm (Fin (4*period r+2-1)),
      (toep (n:=4*period r+2) σ).det = -1 := by
  apply witness_of_layout (h:=1) (layoutA r hr) (by decide)
  · intro i hi
    have : i=0 := by omega
    subst i
    change 5 = predicted (period r) (partner r baseA) (↑(4*period r+0 : ℕ))
    push_cast
    rw [add_zero, partner_multiple]
    decide
  · change let δ := 4 - predicted (period r) (partner r baseA) (↑(4*period r+1 : ℕ))
      δ=1 ∨ δ= -1
    push_cast
    rw [partner_low r baseA 4 1 (by omega) (by omega)]
    norm_num [baseA]

private theorem beta_prediction (r : ℕ) (hr : 2 ≤ r) :
    predicted (period r) (partner r baseB) (4*(period r:ℤ)+3) = beta r := by
  by_cases he : r=2
  · subst r
    rw [show 4*(period 2:ℤ)+3 = 4*(period 2:ℤ)+((period 2:ℤ)-2) by decide,
      partner_high 2 baseB 4 2 (by omega) (by omega)]
    norm_num [baseB, beta]
  · rw [partner_low r baseB 4 3 (by omega) (by omega)]
    simp [baseB, beta, he]

private theorem witnessB (r : ℕ) (hr : 2 ≤ r) :
    ∃ σ : Equiv.Perm (Fin (4*period r+6-1)),
      (toep (n:=4*period r+6) σ).det = -1 := by
  apply witness_of_layout (h:=3) (layoutB r hr) (by decide)
  · intro i hi
    change tailB r i = predicted (period r) (partner r baseB) (↑(4*period r+i : ℕ))
    interval_cases i
    · push_cast
      rw [add_zero, partner_multiple]
      rfl
    · push_cast
      rw [partner_low r baseB 4 1 (by omega) (by omega)]
      norm_num [tailB, baseB]
    · push_cast
      rw [partner_low r baseB 4 2 (by omega) (by omega)]
      norm_num [tailB, baseB]
  · change let δ := (49-beta r) -
      predicted (period r) (partner r baseB) (↑(4*period r+3 : ℕ))
      δ=1 ∨ δ= -1
    push_cast
    rw [beta_prediction r hr]
    unfold beta
    split_ifs <;> decide

private theorem witness18 : ∃ σ : Equiv.Perm (Fin (18-1)), (toep (n:=18) σ).det = -1 := by
  apply witness_of_layout (h:=3) layout18 (by decide)
  · intro i hi
    interval_cases i <;> norm_num [layout18, tail18, period, predicted, partner, profile]
  · norm_num [layout18, tail18, period, predicted, partner, profile]

/-- Every order covered by H2 admits a permissible Toeplitz matrix of determinant −1. -/
theorem determinant_neg_one (n : ℕ) (hn : 14 ≤ n) (hmod : n % 4 = 2) :
    ∃ σ : Equiv.Perm (Fin (n-1)), (toep (n:=n) σ).det = -1 := by
  have hc : n % 8 = 6 ∨ n % 8 = 2 := by omega
  rcases hc with hc|hc
  · have he : n=4*period ((n-6)/8)+2 := by unfold period; omega
    have hr : 1 ≤ (n-6)/8 := by omega
    obtain ⟨r, hr', rfl⟩ : ∃ r, 1 ≤ r ∧ n=4*period r+2 := ⟨_, hr, he⟩
    exact witnessA r hr'
  · by_cases h18 : n=18
    · subst n
      exact witness18
    · have he : n=4*period ((n-10)/8)+6 := by unfold period; omega
      have hr : 2 ≤ (n-10)/8 := by omega
      obtain ⟨r, hr', rfl⟩ : ∃ r, 2 ≤ r ∧ n=4*period r+6 := ⟨_, hr, he⟩
      exact witnessB r hr'

end A374242H2

theorem OMA.solution : OMA.R_oeis_a374242_R1.H2 := by
  intro n hn hmod σ hσ
  obtain ⟨τ, hτ⟩ := A374242H2.determinant_neg_one n hn hmod
  refine ⟨τ, ?_, ?_⟩
  · rw [hτ]
    decide
  · rw [hτ]
    rcases hσ with h|h <;> rw [h] <;> decide
