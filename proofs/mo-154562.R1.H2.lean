import OMAReductions.R_mo_154562_R1

-- Step mo-154562.R1.H2 of reduction mo-154562.R1.
-- The body below is the ACCEPTED root proof proofs/mo-154562.lean vendored verbatim, except: line 1 is the
-- reduction import (the root imported OMAStatements.S_mo_154562, which the reduction imports); and its final theorem is renamed (OMA.solution -> oma_root_main_mo_154562).
-- The step is derived from the root proof in the tail after it. All credit for the proof goes
-- to its authors. Assembled by @poyih (Claude Code, claude-opus-5-5).
/-
SPDX-License-Identifier: Apache-2.0
Formal statement by romechenko (upstream commit 0c83584f26e64d280537ff0acb10a56acb72fc4a).
Proof from @brennanmceachran (PR #248049, commit 217cbedffb0f1a08c0bbee27e74865ad058e9dc1).
Source: https://github.com/lefttosolve2/open-math-agents/blob/217cbedffb0f1a08c0bbee27e74865ad058e9dc1/proofs/mo-154562.lean
Changes: added source attribution, normalized line endings, and addressed Lean warnings.
-/


/-!
The Rényi entropy conjecture for the binary adder, for all finite dimensions and
all orders strictly between zero and one. The question is due to Ajjanagadde
and Polyanskiy (Adder MAC and estimates for Rényi entropy, Allerton 2015).

The additive reverse triangle inequality for the positive power functional L
allows the marginal convolution in one fewer coordinate to control the sum
of the L values of all three output slices. Apply the inductive estimate also
to the two endpoint slices. After normalization, the square roots of the two
endpoint bounds sum to at most one by Cauchy–Schwarz. A scalar three-term
inequality gives the sharp multiplicative constant.
-/


open Finset
namespace RenyiAdder

noncomputable def L {ι : Type*} [Fintype ι] (a : ℝ) (f : ι → ℝ) : ℝ := (∑ i, (f i)^a)^a⁻¹

theorem L_nonneg {ι : Type*} [Fintype ι] (a : ℝ) {f : ι → ℝ} (hf : ∀ i, 0 ≤ f i) :
    0 ≤ L a f := Real.rpow_nonneg (Finset.sum_nonneg fun i _ => Real.rpow_nonneg (hf i) _) _

theorem L_pow {ι : Type*} [Fintype ι] {a : ℝ} (ha : 0 < a) {f : ι → ℝ} (hf : ∀ i, 0 ≤ f i) :
    (L a f)^a = ∑ i, (f i)^a := Real.rpow_inv_rpow (Finset.sum_nonneg fun i _ => Real.rpow_nonneg (hf i) _) ha.ne'

theorem L_mono {ι : Type*} [Fintype ι] {a : ℝ} (ha : 0 < a) {f g : ι → ℝ}
    (hf : ∀ i, 0 ≤ f i) (h : ∀ i, f i ≤ g i) : L a f ≤ L a g :=
  Real.rpow_le_rpow (by exact Finset.sum_nonneg fun i _ => Real.rpow_nonneg (hf i) a)
    (Finset.sum_le_sum fun i _ => Real.rpow_le_rpow (hf i) (h i) ha.le) (by positivity)

/-- Reverse Minkowski on a finite set, including zero vectors. -/
theorem L_super {ι : Type*} [Fintype ι] {a : ℝ} (ha : 0 < a) (ha1 : a ≤ 1)
    {f g : ι → ℝ} (hf : ∀ i, 0 ≤ f i) (hg : ∀ i, 0 ≤ g i) :
    L a f + L a g ≤ L a (fun i => f i + g i) := by
  let F := L a f
  let G := L a g
  have hF : 0 ≤ F := L_nonneg a hf
  have hG : 0 ≤ G := L_nonneg a hg
  rcases hF.eq_or_lt with he | hFp
  · rw [show L a f = 0 from he.symm,zero_add]
    exact L_mono ha hg fun i => by linarith [hf i]
  rcases hG.eq_or_lt with he | hGp
  · rw [show L a g = 0 from he.symm,add_zero]
    exact L_mono ha hf fun i => by linarith [hg i]
  have hFG : 0 < F+G := add_pos hFp hGp
  have normalize (u : ι → ℝ) (hu : ∀ i, 0 ≤ u i) (hpos : 0 < L a u) :
      ∑ i, (u i / L a u)^a = 1 := by
    simp_rw [Real.div_rpow (hu _) hpos.le]
    rw [← Finset.sum_div, ← L_pow ha hu,div_self (Real.rpow_pos_of_pos hpos _).ne']
  have normf : ∑ i, (f i/F)^a = 1 := normalize f hf hFp
  have normg : ∑ i, (g i/G)^a = 1 := normalize g hg hGp
  have hpoint (i : ι) :
      F/(F+G)*(f i/F)^a + G/(F+G)*(g i/G)^a ≤ ((f i+g i)/(F+G))^a := by
    have hc := (Real.concaveOn_rpow ha.le ha1).2
      (show f i/F ∈ Set.Ici 0 from div_nonneg (hf i) hFp.le)
      (show g i/G ∈ Set.Ici 0 from div_nonneg (hg i) hGp.le)
      (show 0 ≤ F/(F+G) by positivity) (show 0 ≤ G/(F+G) by positivity)
      (show F/(F+G)+G/(F+G)=1 by field_simp)
    simp only [smul_eq_mul] at hc
    rw [show F/(F+G)*(f i/F)+G/(F+G)*(g i/G)=(f i+g i)/(F+G) by
      field_simp] at hc
    exact hc
  have hs := Finset.sum_le_sum (s := Finset.univ) fun i _ => hpoint i
  simp_rw [Real.div_rpow (add_nonneg (hf _) (hg _)) hFG.le] at hs
  rw [Finset.sum_add_distrib,← Finset.mul_sum, ← Finset.mul_sum,normf,normg,← Finset.sum_div] at hs
  have hone : 1 ≤ (∑ i, (f i+g i)^a)/(F+G)^a := by
    rw [mul_one,mul_one,← add_div,div_self hFG.ne'] at hs
    exact hs
  have hpow := (le_div_iff₀ (Real.rpow_pos_of_pos hFG a)).mp hone
  rw [one_mul] at hpow
  apply (Real.rpow_le_rpow_iff hFG.le (L_nonneg a fun i => add_nonneg (hf i) (hg i)) ha).mp
  rwa [L_pow ha (fun i => add_nonneg (hf i) (hg i))]
end RenyiAdder


namespace RenyiAdder
noncomputable def C (a : ℝ) := (1/4 : ℝ)^a + (1/2 : ℝ)^a + (1/4 : ℝ)^a

/-- Sharp scalar bound for two endpoint masses and a middle mass. Apply weighted
AM–GM directly when the endpoints sum to at most one half, and apply it to
their square roots before squaring in the complementary case. -/
theorem scalar {a x y z : ℝ} (ha : 0 < a) (ha1 : a < 1)
    (hx : 0 ≤ x) (hy : 0 ≤ y) (hz : 0 ≤ z) (ht : x+y+z ≤ 1)
    (hs : Real.sqrt x + Real.sqrt y ≤ 1) : x^a + y^a + z^a ≤ C a := by
  have tangent {u : ℝ} (hu : 0 ≤ u) : u^a ≤ 1-a+a*u := by
    simpa using Real.geom_mean_le_arith_mean2_weighted (by linarith : 0 ≤ 1-a) ha.le
      (by norm_num : 0 ≤ (1:ℝ)) hu (by ring)
  have sharp {u : ℝ} (hu : 0 ≤ u) : (4*u)^a ≤ (1-a+2*a*Real.sqrt u)^2 := by
    have h := tangent (show 0 ≤ 2*Real.sqrt u by positivity)
    have hpow : 4*u = (2*Real.sqrt u)^2 := by nlinarith [Real.sq_sqrt hu]
    rw [hpow, sq, Real.mul_rpow (by positivity) (by positivity)]
    have hn : 0 ≤ (2*Real.sqrt u)^a := by positivity
    nlinarith [mul_self_le_mul_self hn h]
  let w : ℝ := 2^a
  have hw : 0 < w := by dsimp [w]; positivity
  have hw2 : w ≤ 2 := by
    simpa [w] using (Real.rpow_le_rpow_of_exponent_le (by norm_num : (1:ℝ) ≤ 2) ha1.le)
  have haw : 2*a ≤ w := by
    have hlog : Real.log 2 ≤ 1 := by linarith [Real.log_two_lt_d9]
    have h := Real.add_one_le_exp ((a-1)*Real.log 2)
    rw [mul_comm, ← Real.rpow_def_of_pos (by norm_num : (0:ℝ)<2)] at h
    rw [Real.rpow_sub (by norm_num : (0:ℝ)<2), Real.rpow_one] at h
    change 2*a ≤ (2:ℝ)^a
    nlinarith [mul_nonneg (by linarith : 0 ≤ 1-a) (sub_nonneg.mpr hlog)]
  have hmain : (4*x)^a+(4*y)^a+w*(2*z)^a ≤ 2+w := by
    have hz' := mul_le_mul_of_nonneg_left (tangent (show 0 ≤ 2*z by positivity)) hw.le
    by_cases hl : 2*(x+y) ≤ 1
    · have h1 := tangent (show 0 ≤ 4*x by positivity)
      have h2 := tangent (show 0 ≤ 4*y by positivity)
      nlinarith [mul_nonneg (mul_nonneg ha.le (sub_nonneg.mpr hw2)) (show 0 ≤ 1-2*(x+y) by linarith),
        mul_nonneg (mul_nonneg ha.le hw.le) (show 0 ≤ 1-(x+y+z) by linarith)]
    · have h1 := sharp hx
      have h2 := sharp hy
      have s1 := Real.sq_sqrt hx
      have s2 := Real.sq_sqrt hy
      nlinarith only [h1,h2,hz',
        mul_nonneg (mul_nonneg ha.le (by linarith : 0 ≤ 1-a)) (sub_nonneg.mpr hs),
        mul_nonneg (mul_nonneg ha.le (sub_nonneg.mpr haw)) (show 0 ≤ 2*(x+y)-1 by linarith),
        mul_nonneg (mul_nonneg ha.le hw.le) (show 0 ≤ 1-(x+y+z) by linarith),
        congrArg (fun t : ℝ => a^2*t) s1, congrArg (fun t : ℝ => a^2*t) s2]
  have hscale (u : ℝ) (hu : 0 ≤ u) : (1/4 : ℝ)^a * (4*u)^a = u^a := by
    rw [← Real.mul_rpow (by norm_num) (by positivity),show (1/4:ℝ)*(4*u)=u by ring]
  have hhalf : (1/4 : ℝ)^a * w = (1/2 : ℝ)^a := by
    dsimp [w]; rw [← Real.mul_rpow (by norm_num) (by norm_num)]; norm_num
  have hm : w*(2*z)^a = (4*z)^a := by
    dsimp [w]; rw [← Real.mul_rpow (by norm_num) (by positivity),show (2:ℝ)*(2*z)=4*z by ring]
  rw [hm] at hmain
  have hh := mul_le_mul_of_nonneg_left hmain (by positivity : 0 ≤ (1/4 : ℝ)^a)
  simpa only [mul_add,hscale x hx,hscale y hy,hscale z hz,hhalf,C] using (by
    unfold C; rw [mul_add, mul_add, hscale x hx, hscale y hy, hscale z hz, mul_add, hhalf] at hh
    linarith : x^a+y^a+z^a ≤ C a)
end RenyiAdder

open Finset
namespace RenyiAdder

/-- Homogeneous form of the scalar estimate. The two endpoint masses come
from the equal-bit slices of the independent inputs. -/
theorem combine {a x y z k A B D E : ℝ} (ha : 0 < a) (ha1 : a < 1)
    (hx : 0 ≤ x) (hy : 0 ≤ y) (hz : 0 ≤ z) (hk : 0 ≤ k)
    (hA : 0 ≤ A) (hB : 0 ≤ B) (hD : 0 ≤ D) (hE : 0 ≤ E)
    (h0 : x ≤ k*A*D) (h2 : y ≤ k*B*E)
    (h : x+y+z ≤ k*(A+B)*(D+E)) :
    x^a+y^a+z^a ≤ (k*(A+B)*(D+E))^a * C a := by
  let t := k*(A+B)*(D+E)
  have ht : 0 ≤ t := by dsimp [t]; positivity
  rcases ht.eq_or_lt with hzero | hpos
  · change x+y+z ≤ t at h
    change _ ≤ t^a * C a
    rw [← hzero] at h ⊢
    simp [show x=0 by linarith, show y=0 by linarith, show z=0 by linarith, Real.zero_rpow ha.ne']
  have hc : Real.sqrt A * Real.sqrt D + Real.sqrt B * Real.sqrt E ≤
      Real.sqrt (A+B) * Real.sqrt (D+E) := by
    apply (sq_le_sq₀ (by positivity) (by positivity)).mp
    calc
      _ ≤ ((Real.sqrt A)^2+(Real.sqrt B)^2)*((Real.sqrt D)^2+(Real.sqrt E)^2) := by
        nlinarith only [sq_nonneg (Real.sqrt A * Real.sqrt E - Real.sqrt B * Real.sqrt D)]
      _ = _ := by rw [mul_pow,Real.sq_sqrt hA,Real.sq_sqrt hB,Real.sq_sqrt hD,Real.sq_sqrt hE,
        Real.sq_sqrt (add_nonneg hA hB),Real.sq_sqrt (add_nonneg hD hE)]
  have hs : Real.sqrt x + Real.sqrt y ≤ Real.sqrt t := by
    apply (add_le_add (Real.sqrt_le_sqrt h0) (Real.sqrt_le_sqrt h2)).trans
    dsimp [t]
    simp only [Real.sqrt_mul (mul_nonneg hk hA),Real.sqrt_mul (mul_nonneg hk hB),
      Real.sqrt_mul (mul_nonneg hk (add_nonneg hA hB)), Real.sqrt_mul hk]
    nlinarith only [mul_le_mul_of_nonneg_left hc (Real.sqrt_nonneg k)]
  have hx' := div_nonneg hx hpos.le
  have hy' := div_nonneg hy hpos.le
  have hz' := div_nonneg hz hpos.le
  have hnorm := scalar ha ha1 hx' hy' hz'
    (by rw [← add_div,← add_div,div_le_one hpos]; exact h)
    (by rw [Real.sqrt_div hx,Real.sqrt_div hy,← add_div,div_le_one (Real.sqrt_pos.2 hpos)]; exact hs)
  rw [Real.div_rpow hx ht,Real.div_rpow hy ht,Real.div_rpow hz ht,← add_div,← add_div,
    div_le_iff₀ (Real.rpow_pos_of_pos hpos a)] at hnorm
  exact hnorm.trans_eq (mul_comm _ _)
end RenyiAdder

open Finset
namespace RenyiAdder
abbrev Bits (n : ℕ) := Fin n → Fin 2
abbrev Sums (n : ℕ) := Fin n → Fin 3

noncomputable def conv {n : ℕ} (p q : Bits n → ℝ) (z : Sums n) :=
  ∑ x, ∑ y, if (∀ i, (x i).val+(y i).val=(z i).val) then p x*q y else 0

theorem conv_nn {n : ℕ} {p q : Bits n → ℝ} (hp : ∀ i, 0 ≤ p i) (hq : ∀ i, 0 ≤ q i)
    (z : Sums n) : 0 ≤ conv p q z := by
  apply Finset.sum_nonneg; intro x _
  apply Finset.sum_nonneg; intro y _
  split
  · exact mul_nonneg (hp x) (hq y)
  · exact le_rfl

theorem conv_add {n : ℕ} (p r q s : Bits n → ℝ) (z : Sums n) :
    conv (fun i => p i+r i) (fun i => q i+s i) z =
      conv p q z + conv p s z + conv r q z + conv r s z := by
  classical
  unfold conv
  simp only [← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl; intro x _
  apply Finset.sum_congr rfl; intro y _
  split <;> ring

abbrev slice {n k : ℕ} (p : (Fin (n+1) → Fin k) → ℝ) (b : Fin k) :=
  fun t : Fin n → Fin k => p (Fin.cons b t)

theorem split_sum {n k : ℕ} (p : (Fin (n+1) → Fin k) → ℝ) :
    ∑ t, p t = ∑ b, ∑ v, slice p b v := by
  classical
  rw [← (Fin.consEquiv (fun _ : Fin (n+1) => Fin k)).sum_comp p,Fintype.sum_prod_type]
  rfl

theorem split_conv {n : ℕ} (p q : Bits (n+1) → ℝ) (b : Fin 3) (z : Sums n) :
    conv p q (Fin.cons b z) = ∑ i : Fin 2, ∑ j : Fin 2,
      if i.val+j.val=b.val then conv (slice p i) (slice q j) z else 0 := by
  classical
  unfold conv
  rw [split_sum]
  unfold slice
  simp_rw [split_sum (n := n) (k := 2) (fun y => ite _ _ 0)]
  unfold slice
  apply Finset.sum_congr rfl; intro i _
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl; intro j _
  by_cases h : i.val+j.val=b.val <;>
    simp [Fin.forall_fin_succ, h, Fin.cons_zero, Fin.cons_succ]

theorem split_all {n : ℕ} (p q : Bits (n+1) → ℝ) (z : Sums n) :
    conv p q (Fin.cons 0 z) = conv (slice p 0) (slice q 0) z ∧
    conv p q (Fin.cons 1 z) = conv (slice p 0) (slice q 1) z + conv (slice p 1) (slice q 0) z ∧
    conv p q (Fin.cons 2 z) = conv (slice p 1) (slice q 1) z := by
  simp [split_conv,Fin.sum_univ_two]

end RenyiAdder

open Finset
namespace RenyiAdder

noncomputable def K (a : ℝ) : ℝ := (C a)^a⁻¹

theorem Cpos (a : ℝ) : 0 < C a := by unfold C; positivity
theorem Kpos (a : ℝ) : 0 < K a := Real.rpow_pos_of_pos (Cpos a) _
theorem Kpow {a : ℝ} (ha : 0 < a) : (K a)^a = C a := Real.rpow_inv_rpow (Cpos a).le ha.ne'

/-- Induct on the number of coordinates, allowing arbitrarily scaled input laws. -/
theorem bound {a : ℝ} (ha : 0 < a) (ha1 : a < 1) (n : ℕ) (p q : Bits n → ℝ)
    (hp : ∀ i, 0 ≤ p i) (hq : ∀ i, 0 ≤ q i) :
    L a (conv p q) ≤ (K a)^n * (∑ i, p i) * (∑ i, q i) := by
  classical
  induction n with
  | zero =>
    simp only [L,conv,Fintype.sum_unique,Fin.forall_fin_zero,if_true,pow_zero,one_mul]
    rw [Real.rpow_rpow_inv (mul_nonneg (hp _) (hq _)) ha.ne']
  | succ n ih =>
    let P := slice p
    let Q := slice q
    have ppos (b : Fin 2) (i : Bits n) : 0 ≤ P b i := hp _
    have qpos (b : Fin 2) (i : Bits n) : 0 ≤ Q b i := hq _
    let A := conv (P 0) (Q 0)
    let B := conv (P 1) (Q 1)
    let M := fun z => conv (P 0) (Q 1) z + conv (P 1) (Q 0) z
    have hA := conv_nn (ppos 0) (qpos 0)
    have hB := conv_nn (ppos 1) (qpos 1)
    have hM (z : Sums n) : 0 ≤ M z := add_nonneg (conv_nn (ppos 0) (qpos 1) z) (conv_nn (ppos 1) (qpos 0) z)
    let pm := fun i => P 0 i+P 1 i
    let qm := fun i => Q 0 i+Q 1 i
    have hpm i : 0 ≤ pm i := add_nonneg (ppos 0 i) (ppos 1 i)
    have hqm i : 0 ≤ qm i := add_nonneg (qpos 0 i) (qpos 1 i)
    have hmarg : (fun z => (A z+B z)+M z) = conv pm qm := by
      funext z
      rw [conv_add (P 0) (P 1) (Q 0) (Q 1)]
      dsimp [A,B,M]; ring
    have htotal := calc
      L a A + L a B + L a M ≤ L a (fun z => A z+B z) + L a M :=
        add_le_add_left (L_super ha ha1.le hA hB) _
      _ ≤ L a (fun z => (A z+B z)+M z) := L_super ha ha1.le (fun z => add_nonneg (hA z) (hB z)) hM
      _ ≤ (K a)^n * (∑ i, pm i) * (∑ i, qm i) := by rw [hmarg]; exact ih pm qm hpm hqm
    simp only [pm,qm,Finset.sum_add_distrib] at htotal
    have hcomb := combine ha ha1 (L_nonneg a hA) (L_nonneg a hB) (L_nonneg a hM)
      (pow_nonneg (Kpos a).le n) (sum_nonneg fun i _ => ppos 0 i) (sum_nonneg fun i _ => ppos 1 i)
      (sum_nonneg fun i _ => qpos 0 i) (sum_nonneg fun i _ => qpos 1 i)
      (ih (P 0) (Q 0) (ppos 0) (qpos 0)) (ih (P 1) (Q 1) (ppos 1) (qpos 1)) htotal
    have hsum : ∑ z, (conv p q z)^a = (L a A)^a + (L a B)^a + (L a M)^a := by
      rw [split_sum,Fin.sum_univ_three,L_pow ha hA,L_pow ha hB,L_pow ha hM]
      change (∑ z, (conv p q (Fin.cons 0 z))^a) + (∑ z, (conv p q (Fin.cons 1 z))^a) +
        (∑ z, (conv p q (Fin.cons 2 z))^a) = _
      simp_rw [(split_all p q _).1,(split_all p q _).2.1,(split_all p q _).2.2]
      dsimp [A,B,M,P,Q]; ring
    have sp : ∑ i, p i = (∑ i, P 0 i)+(∑ i,P 1 i) := by rw [split_sum, Fin.sum_univ_two]
    have sq : ∑ i, q i = (∑ i, Q 0 i)+(∑ i,Q 1 i) := by rw [split_sum, Fin.sum_univ_two]
    apply (Real.rpow_le_rpow_iff (L_nonneg a (conv_nn hp hq))
      (mul_nonneg (mul_nonneg (pow_nonneg (Kpos a).le _) (sum_nonneg fun i _ => hp i))
      (sum_nonneg fun i _ => hq i)) ha).mp
    rw [L_pow ha (conv_nn hp hq),hsum]
    apply hcomb.trans_eq
    rw [← sp,← sq,← Kpow ha,← Real.mul_rpow (mul_nonneg (mul_nonneg (pow_nonneg (Kpos a).le n) (sum_nonneg fun i _ => hp i)) (sum_nonneg fun i _ => hq i)) (Kpos a).le,pow_succ]
    ring_nf
end RenyiAdder

theorem oma_root_main_mo_154562 : type_of% @OMA.S_mo_154562.main := by
  classical
  intro n a ha ha1 p q hp hq
  change (∀ x, 0 ≤ p x) ∧ (∑ x, p x) = 1 at hp
  change (∀ x, 0 ≤ q x) ∧ (∑ x, q x) = 1 at hq
  have hb := RenyiAdder.bound ha ha1 n p q hp.1 hq.1
  rw [hp.2,hq.2,mul_one,mul_one] at hb
  have h := Real.rpow_le_rpow (RenyiAdder.L_nonneg a (RenyiAdder.conv_nn hp.1 hq.1)) hb ha.le
  rw [RenyiAdder.L_pow ha (RenyiAdder.conv_nn hp.1 hq.1),
    ← Real.rpow_natCast_mul (RenyiAdder.Kpos a).le n a, mul_comm (n:ℝ) a,
    Real.rpow_mul (RenyiAdder.Kpos a).le, Real.rpow_natCast,RenyiAdder.Kpow ha] at h
  apply le_trans _ h
  apply le_of_eq
  apply Finset.sum_congr rfl
  intro z _
  congr 1
  change (∑ ab ∈ Finset.univ.filter (fun ab : RenyiAdder.Bits n × RenyiAdder.Bits n =>
      ∀ i, (ab.1 i).val + (ab.2 i).val = (z i).val), p ab.1*q ab.2) = RenyiAdder.conv p q z
  rw [Finset.sum_filter,Fintype.sum_prod_type]
  rfl

/-! ### Step mo-154562.R1.H2: the orders at or below the cutoff

`H2` is the root statement restricted to `0 < α ≤ cutoff`, where the cutoff is the witness
of the reduction's near-one theorem. That witness is below `1` by the second conjunct of
its specification, so the accepted root theorem (all orders `0 < α < 1`) applies. The
helper `key` reads the bound off any witness of that shape, so the reduction's private
near-one theorem never has to be named. The mass-function hypotheses and the summand are
the statement's private definitions unfolded (definitional equality). -/

theorem OMA.solution : OMA.R_mo_154562_R1.H2 := by
  intro n α hα hle p q hp hq
  have key : ∀ {P : ℝ → Prop} (h : ∃ α₀ : ℝ, 0 < α₀ ∧ α₀ < 1 ∧ P α₀),
      Classical.choose h < 1 :=
    fun h => (Classical.choose_spec h).2.1
  have hlt : α < 1 := lt_of_le_of_lt hle (key _)
  exact oma_root_main_mo_154562 n α hα hlt p q hp hq
