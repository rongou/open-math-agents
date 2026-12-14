/-
SPDX-License-Identifier: Apache-2.0
Formal statement by Sudharsan Rajendiran (upstream commit 90a9f87bc8c53211c636a22fc24229b4c7372d95).
Proof from @ruben-deev (PR #200675, commit c70ff9a90262b7299b40ee89ef53dc82af425f8a).
Source: https://github.com/lefttosolve2/open-math-agents/blob/c70ff9a90262b7299b40ee89ef53dc82af425f8a/proofs/mo-443137.lean
Changes: added source attribution and normalized line endings, and replaced two unnecessary `<;>` focus operators with `;`.
-/

import OMAStatements.S_mo_443137
import Mathlib

noncomputable section
namespace MO443137
open Finset
open scoped Pointwise

private abbrev Lattice (D : ℕ) := ℤ × (Fin D → ℤ)

private def dil {D : ℕ} (a : ℕ) (x : Lattice D) : Lattice D := (a:ℤ) • x

private theorem dil_inj {D : ℕ} {a : ℕ} (ha : 0 < a) : Function.Injective (dil (D:=D) a) := by
  intro x y he
  have ha' : (a:ℤ) ≠ 0 := by exact_mod_cast ha.ne'
  apply Prod.ext
  · have h := congrArg Prod.fst he
    change (a:ℤ)*x.1 = (a:ℤ)*y.1 at h
    exact mul_left_cancel₀ ha' h
  · funext j
    have h := congrArg (fun w : Lattice D => w.2 j) he
    change (a:ℤ)*x.2 j = (a:ℤ)*y.2 j at h
    exact mul_left_cancel₀ ha' h

private theorem dif_image {D : ℕ} (A B : Finset (Lattice D)) (a : ℕ) :
    A.image (dil a) - B.image (dil a) = (A-B).image (dil a) := by
  classical
  ext x
  constructor
  · intro h
    obtain ⟨z,hz,w,hw,rfl⟩ := mem_sub.mp h
    obtain ⟨u,hu,rfl⟩ := mem_image.mp hz
    obtain ⟨v,hv,rfl⟩ := mem_image.mp hw
    exact mem_image.mpr ⟨u-v,sub_mem_sub hu hv,by simp [dil,smul_sub]⟩
  · intro h
    obtain ⟨_,hy,rfl⟩ := mem_image.mp h
    obtain ⟨u,hu,v,hv,rfl⟩ := mem_sub.mp hy
    simpa [dil,smul_sub] using sub_mem_sub (mem_image_of_mem (dil a) hu) (mem_image_of_mem (dil a) hv)

private theorem growth {D : ℕ} (A : Finset (Lattice D)) (hA : A.Nonempty) (l : ℕ) (hl : 1 ≤ l) :
    ((A - A.image (dil (2^l))).card : ℝ) ≤
      (((A+A).card:ℝ)/A.card)^(3*l) * A.card := by
  classical
  let K : ℝ := ((A+A).card:ℝ)/A.card
  have hpos : (0:ℝ) < A.card := by exact_mod_cast hA.card_pos
  have hK : 0 ≤ K := by dsimp [K]; positivity
  have base : ((A - A.image (dil 2)).card:ℝ) ≤ K^3*A.card := by
    have hsub : A - A.image (dil 2) ⊆ 1 • A - 2 • A := by
      rw [one_nsmul,two_nsmul]
      apply sub_subset_sub_left
      intro x hx
      obtain ⟨a,ha,rfl⟩ := mem_image.mp hx
      simpa [dil,two_mul] using add_mem_add ha ha
    have hp := pluennecke_ruzsa_inequality_nsmul_sub_nsmul_add hA A 1 2
    have hpr : ((1 • A - 2 • A).card:ℝ) ≤ K^3*A.card := by
      dsimp [K]
      simpa using (NNRat.cast_le (K := ℝ)).mpr hp
    exact (by exact_mod_cast card_le_card hsub : ((A - A.image (dil 2)).card:ℝ) ≤ _).trans hpr
  induction l, hl using Nat.le_induction with
  | base => simpa [K] using base
  | succ l hl ih =>
    let B := A.image (dil (2^l))
    let C := A.image (dil (2^(l+1)))
    have hh : 0 < (2:ℕ)^l := by positivity
    have hB : B.card = A.card := card_image_of_injective _ (dil_inj hh)
    have hC : C = (A.image (dil 2)).image (dil (2^l)) := by
      rw [image_image]
      apply image_congr
      intro x _
      simp [dil,pow_succ,mul_assoc]
    have hcb : (C-B).card = (A - A.image (dil 2)).card := by
      rw [hC,dif_image,card_image_of_injective _ (dil_inj hh)]
      rw [← card_neg, neg_sub]
    have h := ruzsa_triangle_inequality_sub_sub_sub A B C
    rw [hB,hcb] at h
    have hr : ((A-C).card:ℝ)*A.card ≤ ((A-B).card:ℝ)*(A - A.image (dil 2)).card := by exact_mod_cast h
    apply le_of_mul_le_mul_right _ hpos
    calc
      ((A-C).card:ℝ)*A.card ≤ _ := hr
      _ ≤ (K^(3*l)*A.card)*(K^3*A.card) := mul_le_mul ih base (by positivity) (by positivity)
      _ = _ := by change _ = (K^(3*(l+1))*A.card)*A.card; rw [Nat.mul_add,pow_add]; ring

open OMA.S_mo_443137
private def hitset {D : ℕ} (θ : Fin D → ℝ) (N : ℕ) : Finset ℕ := by
  classical exact (Icc 1 N).filter (fun n => torusNorm (fun j => (n:ℝ)*θ j) < 1/4)
private def liftPoint {D : ℕ} (θ : Fin D → ℝ) (n : ℕ) : Lattice D :=
  ((n:ℤ),fun j => round ((n:ℝ)*θ j))
private def err {D : ℕ} (θ : Fin D → ℝ) (n : ℕ) (j : Fin D) : ℝ :=
  (n:ℝ)*θ j - (round ((n:ℝ)*θ j):ℝ)
private theorem err_small {D N n : ℕ} {θ : Fin D → ℝ} (h : n ∈ hitset θ N) (j : Fin D) :
    |err θ n j| < 1/4 := by
  classical
  exact (le_ciSup (Finite.bddAbove_range _) j).trans_lt (mem_filter.mp h).2
private theorem delta_le {D N n : ℕ} [NeZero D] {θ : Fin D → ℝ} {r : ℝ}
    (hn : n ∈ Icc 1 N) (z : Fin D → ℤ) (h : ∀ j, |(n:ℝ)*θ j - z j| ≤ r) :
    smallDelta θ N ≤ r := by
  have hi := ciInf_le (Finite.bddBelow_range
    (fun n : {n : ℕ // n ∈ Icc 1 N} => torusNorm (fun j => (n.val:ℝ)*θ j))) ⟨n,hn⟩
  apply hi.trans
  apply ciSup_le
  intro j
  exact (round_le _ _).trans (h j)

private theorem sums_small {D N : ℕ} (θ : Fin D → ℝ) :
    let A := (hitset θ N).image (liftPoint θ)
    (A+A).card ≤ 2*N := by
  classical
  intro A
  have repr (x : Lattice D) (hx : x ∈ A+A) :
      ∃ n ∈ hitset θ N, ∃ m ∈ hitset θ N, x = liftPoint θ n + liftPoint θ m := by
    obtain ⟨u,hu,v,hv,rfl⟩ := mem_add.mp hx
    obtain ⟨n,hn,rfl⟩ := mem_image.mp hu
    obtain ⟨m,hm,rfl⟩ := mem_image.mp hv
    exact ⟨n,hn,m,hm,rfl⟩
  have bounds {n : ℕ} (hn : n ∈ hitset θ N) := mem_Icc.mp (mem_filter.mp hn).1
  have hc : ∀ x ∈ A+A, ∀ j : Fin D, x.2 j = round ((x.1:ℝ)*θ j) := by
    intro x hx j
    obtain ⟨n,hn,m,hm,rfl⟩ := repr x hx
    symm
    apply round_eq_iff.mpr
    have h := abs_lt.mp (err_small hn j)
    have h' := abs_lt.mp (err_small hm j)
    change _ ≤ _ ∧ _ < _
    dsimp [err] at h h'
    simp only [liftPoint,Prod.fst_add,Prod.snd_add,Pi.add_apply,Int.cast_add,Int.cast_natCast,add_mul]
    constructor <;> linarith
  have inj : Set.InjOn (fun x : Lattice D => x.1) ((A+A : Finset (Lattice D)) : Set (Lattice D)) := by
    intro x hx y hy he
    change x.1 = y.1 at he
    exact Prod.ext he (funext fun j => (hc x hx j).trans (by rw [he,← hc y hy j]))
  have hsub : (A+A).image Prod.fst ⊆ Icc (1:ℤ) (2*N) := by
    intro x hx
    obtain ⟨v,hv,rfl⟩ := mem_image.mp hx
    obtain ⟨n,hn,m,hm,rfl⟩ := repr v hv
    have := bounds hn
    have := bounds hm
    change (↑n + ↑m:ℤ) ∈ _
    rw [mem_Icc]
    omega
  rw [← card_image_of_injOn inj]
  have hcard := card_le_card hsub
  simp at hcard
  exact_mod_cast hcard

private theorem separation {D N : ℕ} [NeZero D] (θ : Fin D → ℝ) (a : ℕ)
    (ha : 0 < a) (hsep : 1/(2*(a:ℝ)) < smallDelta θ N) :
    let A := (hitset θ N).image (liftPoint θ)
    A.card*A.card ≤ (A - A.image (dil a)).card := by
  classical
  intro A
  let code (p : Lattice D × Lattice D) := p.1 - dil a p.2
  have pos : (0:ℝ)<a := by exact_mod_cast ha
  have separated {i k j l : ℕ} (hi : i ∈ hitset θ N) (hk : k ∈ hitset θ N)
      (hj : j ∈ hitset θ N) (hl : l ∈ hitset θ N)
      (h : liftPoint θ i - dil a (liftPoint θ j) = liftPoint θ k - dil a (liftPoint θ l)) :
      ¬ l < j := by
    intro hlt
    have hj0 := mem_Icc.mp (mem_filter.mp hj).1
    have hn : j-l ∈ Icc 1 N := by rw [mem_Icc]; omega
    apply hsep.not_ge
    apply delta_le hn (fun t => (liftPoint θ j).2 t - (liftPoint θ l).2 t)
    intro t
    have h1 := congrArg Prod.fst h
    have h2 := congrArg (fun w : Lattice D => w.2 t) h
    change (i:ℤ) - a*(j:ℤ) = k - a*(l:ℤ) at h1
    change round ((i:ℝ)*θ t) - (a:ℤ)*round ((j:ℝ)*θ t) =
      round ((k:ℝ)*θ t) - (a:ℤ)*round ((l:ℝ)*θ t) at h2
    have e1 : (i:ℝ) - a*(j:ℝ) = k - a*(l:ℝ) := by exact_mod_cast h1
    have e2 : (round ((i:ℝ)*θ t):ℝ) - a*(round ((j:ℝ)*θ t):ℝ) =
      (round ((k:ℝ)*θ t):ℝ) - a*(round ((l:ℝ)*θ t):ℝ) := by exact_mod_cast h2
    have hh : (a:ℝ)*(err θ j t - err θ l t) = err θ i t - err θ k t := by
      dsimp [err]
      linear_combination -(θ t)*e1 + e2
    have he : |err θ i t - err θ k t| < 1/2 :=
      (abs_sub _ _).trans_lt (by linarith [err_small hi t,err_small hk t])
    rw [← hh,abs_mul,abs_of_pos pos] at he
    have haa : |err θ j t - err θ l t| ≤ 1/(2*(a:ℝ)) := by
      apply (le_div_iff₀ (by positivity)).mpr; linarith
    rw [Nat.cast_sub hlt.le,Int.cast_sub]
    convert haa using 2; dsimp [liftPoint,err]; ring
  have inj : Set.InjOn code (↑(A ×ˢ A)) := by
    rintro ⟨x,y⟩ hxy ⟨z,w⟩ hzw h
    obtain ⟨hx,hy⟩ := mem_product.mp hxy
    obtain ⟨hz,hw⟩ := mem_product.mp hzw
    obtain ⟨i,hi,rfl⟩ := mem_image.mp hx
    obtain ⟨j,hj,rfl⟩ := mem_image.mp hy
    obtain ⟨k,hk,rfl⟩ := mem_image.mp hz
    obtain ⟨l,hl,rfl⟩ := mem_image.mp hw
    have hjl : j=l := le_antisymm (not_lt.mp (separated hi hk hj hl h)) (not_lt.mp (separated hk hi hl hj h.symm))
    subst l
    exact Prod.ext (sub_left_inj.mp h) rfl
  rw [← card_product,← card_image_of_injOn inj]
  apply card_le_card
  intro v hv
  obtain ⟨⟨x,y⟩,hp,rfl⟩ := mem_image.mp hv
  exact sub_mem_sub (mem_product.mp hp).1 (mem_image_of_mem _ (mem_product.mp hp).2)

private theorem balance {F N : ℕ} (hF : 0 < F) (hFN : F ≤ N) (δ : ℝ) (hδ : δ ≤ 1/2)
    (bound : ∀ l : ℕ, 1 ≤ l → 1/(2*(2:ℝ)^l) < δ →
      (F:ℝ) ≤ (2*N/F : ℝ)^(3*l)) :
    Real.sqrt δ * F ≤ N * Real.exp (-(1/100:ℝ)*Real.sqrt (Real.log N)) := by
  let s := Real.sqrt (Real.log N)
  let E := Real.exp (-(1/100:ℝ)*s)
  change _ ≤ (N:ℝ)*E
  have hn : (0:ℝ) < N := by exact_mod_cast hF.trans_le hFN
  have hf : (0:ℝ) < F := by exact_mod_cast hF
  have hfn : (F:ℝ) ≤ N := by exact_mod_cast hFN
  have hn1 : (1:ℝ) ≤ N := by exact_mod_cast hF.trans_le hFN
  have hs : 0 ≤ s := Real.sqrt_nonneg _
  have hs2 : s^2 = Real.log N := Real.sq_sqrt (Real.log_nonneg hn1)
  have he : 0 < E := Real.exp_pos _
  have hsqrt : Real.sqrt δ ≤ (9/10 : ℝ) := calc
    Real.sqrt δ ≤ Real.sqrt (1/2:ℝ) := Real.sqrt_le_sqrt hδ
    _ ≤ _ := by rw [Real.sqrt_le_iff]; norm_num
  by_cases hmin : Real.sqrt δ ≤ E
  · rw [mul_comm (N:ℝ)]
    exact mul_le_mul hmin hfn hf.le he.le
  have he' : E < Real.sqrt δ := lt_of_not_ge hmin
  have hbig : 10 < s := by
    have hv := Real.add_one_le_exp (-(1/100:ℝ)*s)
    change _ ≤ E at hv
    linarith
  let l := ⌈s⌉₊
  have hlo : s ≤ (l:ℝ) := Nat.le_ceil s
  have hup : (l:ℝ) < s+1 := Nat.ceil_lt_add_one hs
  have hl : 1 ≤ l := by
    by_contra! h
    have hz : l = 0 := by omega
    rw [hz, Nat.cast_zero] at hlo
    linarith
  have hδpos : 0 < δ := Real.sqrt_pos.mp (he.trans he')
  have hscale : 1/(2*(2:ℝ)^l) < δ := by
    have hlog : (1/2:ℝ) ≤ Real.log 2 := by linarith [Real.log_two_gt_d9]
    have hprod : s/2 ≤ (l:ℝ)*Real.log 2 :=
      (by simpa [div_eq_mul_inv] using mul_le_mul hlo hlog (by norm_num) (by positivity))
    have hh : Real.exp (-((l:ℝ)*Real.log 2)) ≤ E^2 := by
      change _ ≤ Real.exp _ ^ 2
      rw [← Real.exp_nat_mul]
      exact Real.exp_le_exp.mpr (by push_cast; linarith)
    rw [Real.exp_neg,Real.exp_nat_mul,Real.exp_log (by norm_num : (0:ℝ)<2)] at hh
    have hgt : E^2 < δ := by nlinarith [Real.sq_sqrt hδpos.le, sq_nonneg (Real.sqrt δ-E)]
    have htwo : 0 < (2:ℝ)^l := by positivity
    calc
      1 / (2*(2:ℝ)^l) ≤ ((2:ℝ)^l)⁻¹ := by rw [← one_div]; gcongr; linarith
      _ ≤ E^2 := hh
      _ < δ := hgt
  have hbound := Real.log_le_log hf (bound l hl hscale)
  rw [Real.log_pow,Real.log_div (by positivity) hf.ne',Real.log_mul (by norm_num) hn.ne'] at hbound
  push_cast at hbound
  let t := Real.log N - Real.log F
  have ht0 : 0 ≤ t := sub_nonneg.mpr (Real.log_le_log hf hfn)
  have hu : s^2 ≤ t+3*(l:ℝ)*(Real.log 2+t) := by dsimp [t]; rw [hs2]; linarith
  have ht : s/100 ≤ t := by
    by_contra! h
    have hprod := mul_le_mul (show (l:ℝ) ≤ (11/10:ℝ)*s by linarith)
      (show Real.log 2+t ≤ 1+s/100 by linarith [Real.log_two_lt_d9])
      (show 0 ≤ Real.log 2+t by linarith [Real.log_two_gt_d9]) (by positivity)
    nlinarith [mul_nonneg hs (show 0 ≤ s-10 by linarith)]
  have hb : (F:ℝ) ≤ N * E := by
    calc
      (F:ℝ) = Real.exp (Real.log F) := (Real.exp_log hf).symm
      _ ≤ Real.exp (Real.log N + -(1/100:ℝ)*s) :=
        Real.exp_le_exp.mpr (by dsimp [t] at ht; linarith)
      _ = _ := by rw [Real.exp_add,Real.exp_log hn]
  exact (mul_le_of_le_one_left hf.le (by linarith : Real.sqrt δ ≤ 1)).trans hb

set_option maxHeartbeats 800000 in
theorem dimension_free (D N : ℕ) [NeZero D] (hN : 1 ≤ N) (θ : Fin D → ℝ) :
    Real.sqrt (smallDelta θ N) * bigF θ N ≤ (N:ℝ)*Real.exp (-(1/100:ℝ)*Real.sqrt (Real.log N)) := by
  classical
  let H := hitset θ N
  let A := H.image (liftPoint θ)
  have hc : A.card = H.card := card_image_of_injective _ (fun i j he => by
    have hi : (i:ℤ) = (j:ℤ) := congrArg Prod.fst he
    exact_mod_cast hi)
  change _ * (H.card:ℝ) ≤ _
  have hcard : H.card ≤ N := by
    change (hitset θ N).card ≤ N
    unfold hitset
    simpa only [Nat.card_Icc, Nat.add_sub_cancel] using card_le_card (filter_subset _ (Icc 1 N))
  by_cases h : H.Nonempty
  · apply balance (F := H.card) (N := N) h.card_pos hcard (smallDelta θ N)
    · exact delta_le (D:=D) (N:=N) (θ:=θ) (n:=1) (r:=1/2) (mem_Icc.mpr ⟨le_rfl,hN⟩)
        (fun j => round (((1:ℕ):ℝ)*θ j)) (fun j => abs_sub_round (((1:ℕ):ℝ)*θ j))
    · intro l hl hgap
      have ha : 0 < (2:ℕ)^l := by positivity
      have hsep := separation (D:=D) (N:=N) θ (2^l) ha (by simpa only [Nat.cast_pow,Nat.cast_ofNat] using hgap)
      have hs : (A.card:ℝ)*A.card ≤ ((A-A.image (dil (2^l))).card:ℝ) := by exact_mod_cast hsep
      have hA : A.Nonempty := h.image _
      have hupper := hs.trans (growth A hA l hl)
      have hp : (0:ℝ) < A.card := by exact_mod_cast hA.card_pos
      have hh := (mul_le_mul_iff_left₀ hp).mp hupper
      rw [← hc]
      refine hh.trans (pow_le_pow_left₀ (by positivity) ?_ _)
      gcongr
      exact_mod_cast sums_small θ (N:=N)
  · rw [not_nonempty_iff_eq_empty.mp h]
    simp only [card_empty,Nat.cast_zero,mul_zero]
    positivity

end MO443137

theorem OMA.solution : type_of% @OMA.S_mo_443137.main := by
  open OMA.S_mo_443137 in
  refine ⟨1/100,by norm_num,?_⟩
  intro N hN
  apply ciSup_le
  intro D
  apply (div_le_iff₀ (by positivity)).mpr
  have h := ciSup_le (MO443137.dimension_free (D+1) N hN)
  apply h.trans
  apply le_mul_of_one_le_right (by positivity)
  exact_mod_cast (Nat.le_add_left 1 D)
