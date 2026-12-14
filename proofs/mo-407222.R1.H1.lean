import OMAReductions.R_mo_407222_R1
import Mathlib
import Mathlib.Algebra.Order.Archimedean.Real.Basic
import Mathlib.Analysis.Convex.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring
import Mathlib.Analysis.Convex.GaugeRescale
import Mathlib.Algebra.BigOperators.Expect
import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.Combinatorics.SimpleGraph.Connectivity.Connected
import Mathlib.Data.Fin.Tuple.Basic
import Mathlib.Data.ZMod.Basic
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity
import Mathlib.Analysis.Convex.Join
import Mathlib.Analysis.Normed.Module.Connected
import Mathlib.RingTheory.RootsOfUnity.Complex

section MO407222_Boxes

namespace MO407222

open Filter Finset Set
open scoped BigOperators Topology

structure Rectangle where
  left : ℝ
  right : ℝ
  bottom : ℝ
  top : ℝ
  width_pos : left < right
  height_pos : bottom < top

namespace Rectangle

noncomputable def width (B : Rectangle) : ℝ := B.right - B.left

noncomputable def height (B : Rectangle) : ℝ := B.top - B.bottom

noncomputable def area (B : Rectangle) : ℝ := B.width * B.height

theorem width_positive (B : Rectangle) : 0 < B.width := sub_pos.mpr B.width_pos

theorem height_positive (B : Rectangle) : 0 < B.height := sub_pos.mpr B.height_pos

theorem area_positive (B : Rectangle) : 0 < B.area := mul_pos B.width_positive B.height_positive

def openRegion (B : Rectangle) : Set (ℝ × ℝ) :=
  Ioo B.left B.right ×ˢ Ioo B.bottom B.top

def closedRegion (B : Rectangle) : Set (ℝ × ℝ) :=
  Icc B.left B.right ×ˢ Icc B.bottom B.top

def Fits (A B : Rectangle) : Prop :=
  B.left ≤ A.left ∧ A.right ≤ B.right ∧ B.bottom ≤ A.bottom ∧ A.top ≤ B.top

theorem Fits.openRegion_subset {A B : Rectangle} (h : A.Fits B) : A.openRegion ⊆ B.openRegion := by
  rintro p ⟨hx,hy⟩
  exact ⟨Ioo_subset_Ioo h.1 h.2.1 hx, Ioo_subset_Ioo h.2.2.1 h.2.2.2 hy⟩

theorem Fits.closedRegion_subset {A B : Rectangle} (h : A.Fits B) : A.closedRegion ⊆ B.closedRegion := by
  rintro p ⟨hx,hy⟩
  exact ⟨Icc_subset_Icc h.1 h.2.1 hx, Icc_subset_Icc h.2.2.1 h.2.2.2 hy⟩

theorem disjoint_openRegion_of_right_le_left {A B : Rectangle} (h : A.right ≤ B.left) :
    Disjoint A.openRegion B.openRegion := by
  rw [Set.disjoint_left]
  rintro p ⟨hp,_⟩ ⟨hq,_⟩
  exact (not_lt_of_ge (h.trans hq.1.le)) hp.2

theorem disjoint_openRegion_of_top_le_bottom {A B : Rectangle} (h : A.top ≤ B.bottom) :
    Disjoint A.openRegion B.openRegion := by
  rw [Set.disjoint_left]
  rintro p ⟨_,hp⟩ ⟨_,hq⟩
  exact (not_lt_of_ge (h.trans hq.1.le)) hp.2

def AtScale (B : Rectangle) (s : ℝ) : Prop :=
  s ≤ B.width ∧ B.width ≤ 2*s ∧ s ≤ B.height ∧ B.height ≤ 2*s

theorem AtScale.area_lower {B : Rectangle} {s : ℝ} (h : B.AtScale s) (hs : 0 ≤ s) :
    s^2 ≤ B.area := by
  simpa [area, pow_two] using mul_le_mul h.1 h.2.2.1 hs B.width_positive.le

theorem AtScale.area_upper {B : Rectangle} {s : ℝ} (h : B.AtScale s) :
    B.area ≤ (2*s)^2 := by
  simpa [area, pow_two] using mul_le_mul h.2.1 h.2.2.2 B.height_positive.le
    (B.width_positive.le.trans h.2.1)

def centered (r : ℝ) (hr : 0 < r) : Rectangle :=
  ⟨-r, r, -r, r, by linarith, by linarith⟩

noncomputable def translate (B : Rectangle) (v : ℝ × ℝ) : Rectangle :=
  ⟨B.left+v.1, B.right+v.1, B.bottom+v.2, B.top+v.2,
    by linarith [B.width_pos], by linarith [B.height_pos]⟩

@[simp] theorem width_translate (B : Rectangle) (v : ℝ × ℝ) : (B.translate v).width = B.width := by
  dsimp [translate, width]; ring

@[simp] theorem height_translate (B : Rectangle) (v : ℝ × ℝ) : (B.translate v).height = B.height := by
  dsimp [translate, height]; ring

theorem add_mem_openRegion_translate {B : Rectangle} {v p : ℝ × ℝ} (hp : p ∈ B.openRegion) :
    v+p ∈ (B.translate v).openRegion := by
  obtain ⟨⟨hl,hr⟩,⟨hb,ht⟩⟩ := hp
  change (B.left+v.1 < v.1+p.1 ∧ v.1+p.1 < B.right+v.1) ∧
    (B.bottom+v.2 < v.2+p.2 ∧ v.2+p.2 < B.top+v.2)
  exact ⟨⟨by linarith,by linarith⟩,⟨by linarith,by linarith⟩⟩

theorem centered_atScale (r : ℝ) (hr : 0 < r) : (centered r hr).AtScale (2*r) := by
  dsimp [centered, AtScale, width, height]
  exact ⟨by linarith, by linarith, by linarith, by linarith⟩

private def grid {m n : ℕ} (x : Fin (m+1) → ℝ) (y : Fin (n+1) → ℝ)
    (hx : StrictMono x) (hy : StrictMono y) (p : Fin m × Fin n) : Rectangle :=
  ⟨x p.1.castSucc, x p.1.succ, y p.2.castSucc, y p.2.succ,
    hx p.1.castSucc_lt_succ, hy p.2.castSucc_lt_succ⟩

private theorem grid_fits {B : Rectangle} {m n : ℕ} {x : Fin (m+1) → ℝ} {y : Fin (n+1) → ℝ}
    (hx : StrictMono x) (hy : StrictMono y) (hl : x 0 = B.left) (hr : x (Fin.last m) = B.right)
    (hb : y 0 = B.bottom) (ht : y (Fin.last n) = B.top) (p : Fin m × Fin n) :
    (grid x y hx hy p).Fits B := by
  exact ⟨hl ▸ hx.monotone (Fin.zero_le _), hr ▸ hx.monotone (Fin.le_last _),
    hb ▸ hy.monotone (Fin.zero_le _), ht ▸ hy.monotone (Fin.le_last _)⟩

private theorem grid_disjoint {m n : ℕ} {x : Fin (m+1) → ℝ} {y : Fin (n+1) → ℝ}
    (hx : StrictMono x) (hy : StrictMono y) :
    Pairwise (fun i j => Disjoint (grid x y hx hy i).openRegion (grid x y hx hy j).openRegion) := by
  intro i j hne
  by_cases h₁ : i.1 = j.1
  · have h₂ : i.2 ≠ j.2 := fun h => hne (Prod.ext h₁ h)
    rcases lt_or_gt_of_ne h₂ with h | h
    · exact disjoint_openRegion_of_top_le_bottom (hy.monotone (Fin.succ_le_castSucc_iff.mpr h))
    · exact (disjoint_openRegion_of_top_le_bottom (hy.monotone (Fin.succ_le_castSucc_iff.mpr h))).symm
  · rcases lt_or_gt_of_ne h₁ with h | h
    · exact disjoint_openRegion_of_right_le_left (hx.monotone (Fin.succ_le_castSucc_iff.mpr h))
    · exact (disjoint_openRegion_of_right_le_left (hx.monotone (Fin.succ_le_castSucc_iff.mpr h))).symm

private theorem sum_differences {n : ℕ} (f : Fin (n+1) → ℝ) :
    (∑ i : Fin n, (f i.succ - f i.castSucc)) = f (Fin.last n) - f 0 := by
  rw [sum_sub_distrib]
  linarith [Fin.sum_univ_succ f, Fin.sum_univ_castSucc f]

private theorem grid_area {B : Rectangle} {m n : ℕ} {x : Fin (m+1) → ℝ} {y : Fin (n+1) → ℝ}
    (hx : StrictMono x) (hy : StrictMono y) (hl : x 0 = B.left) (hr : x (Fin.last m) = B.right)
    (hb : y 0 = B.bottom) (ht : y (Fin.last n) = B.top) :
    (∑ p, (grid x y hx hy p).area) = B.area := by
  rw [Fintype.sum_prod_type]
  change (∑ i : Fin m, ∑ j : Fin n, (x i.succ - x i.castSucc) * (y j.succ - y j.castSucc)) = _
  simp_rw [← mul_sum, ← sum_mul, sum_differences, hl, hr, hb, ht]
  rfl

private noncomputable def equallySpaced (a d : ℝ) (n : ℕ) (i : Fin (n+1)) : ℝ := a + i.val * (d/n)

private theorem equallySpaced_strictMono (a d : ℝ) {n : ℕ} (hd : 0 < d) (hn : 0 < n) :
    StrictMono (equallySpaced a d n) := by
  intro i j hij
  have h' : (i.val : ℝ) < j.val := by exact_mod_cast hij
  have hn' : (0 : ℝ) < n := by exact_mod_cast hn
  exact add_lt_add_of_le_of_lt le_rfl (mul_lt_mul_of_pos_right h' (div_pos hd hn'))

private theorem equallySpaced_last (a d : ℝ) {n : ℕ} (hn : 0 < n) :
    equallySpaced a d n (Fin.last n) = a+d := by
  have h : (n : ℝ) ≠ 0 := by exact_mod_cast hn.ne'
  simp [equallySpaced, mul_div_cancel₀, h]

private theorem equallySpaced_difference (a d : ℝ) {n : ℕ} (i : Fin n) :
    equallySpaced a d n i.succ - equallySpaced a d n i.castSucc = d/n := by
  simp [equallySpaced, Fin.val_succ, Fin.val_castSucc, Nat.cast_add]
  ring

private theorem choose_divisions {s d : ℝ} (hs : 0 < s) (h : s ≤ d) :
    ∃ n : ℕ, 0 < n ∧ s ≤ d/n ∧ d/n ≤ 2*s := by
  let n := ⌊d/s⌋₊
  have h₁ : 1 ≤ d/s := (le_div_iff₀ hs).2 (by simpa)
  have hn : 0 < n := Nat.floor_pos.mpr h₁
  have hn' : (0 : ℝ) < n := by exact_mod_cast hn
  have h₂ : (n : ℝ) ≤ d/s := Nat.floor_le (zero_le_one.trans h₁)
  have h₃ : d/s < (n : ℝ)+1 := Nat.lt_floor_add_one _
  have hn₁ : (1 : ℝ) ≤ n := by exact_mod_cast hn
  refine ⟨n,hn,(le_div_iff₀ hn').2 ?_,(div_le_iff₀ hn').2 ?_⟩
  · have h' := (le_div_iff₀ hs).1 h₂
    simpa [mul_comm] using h'
  · have h' := ((div_lt_iff₀ hs).1 h₃).le
    nlinarith [mul_nonneg (sub_nonneg.mpr hn₁) hs.le]

theorem partition_atScale {B : Rectangle} {s : ℝ} (hs : 0 < s) (hw : s ≤ B.width) (hh : s ≤ B.height) :
    ∃ (m n : ℕ) (R : Fin m × Fin n → Rectangle),
      (∀ i, (R i).Fits B ∧ (R i).AtScale s) ∧
      Pairwise (fun i j => Disjoint (R i).openRegion (R j).openRegion) ∧
      (∑ i, (R i).area) = B.area := by
  obtain ⟨m,hm,hml,hmu⟩ := choose_divisions hs hw
  obtain ⟨n,hn,hnl,hnu⟩ := choose_divisions hs hh
  let x := equallySpaced B.left B.width m
  let y := equallySpaced B.bottom B.height n
  have hx : StrictMono x := equallySpaced_strictMono _ _ B.width_positive hm
  have hy : StrictMono y := equallySpaced_strictMono _ _ B.height_positive hn
  have hl : x 0 = B.left := by simp [x, equallySpaced]
  have hb : y 0 = B.bottom := by simp [y, equallySpaced]
  have hr : x (Fin.last m) = B.right := by
    change equallySpaced B.left B.width m (Fin.last m) = _
    rw [equallySpaced_last _ _ hm, width]; ring
  have ht : y (Fin.last n) = B.top := by
    change equallySpaced B.bottom B.height n (Fin.last n) = _
    rw [equallySpaced_last _ _ hn, height]; ring
  refine ⟨m,n,grid x y hx hy,?_,grid_disjoint hx hy,grid_area hx hy hl hr hb ht⟩
  intro i
  refine ⟨grid_fits hx hy hl hr hb ht i,?_⟩
  change s ≤ x i.1.succ - x i.1.castSucc ∧ x i.1.succ - x i.1.castSucc ≤ 2*s ∧
    s ≤ y i.2.succ - y i.2.castSucc ∧ y i.2.succ - y i.2.castSucc ≤ 2*s
  simp only [x, y, equallySpaced_difference]
  exact ⟨hml,hmu,hnl,hnu⟩

theorem partition_around {B Q : Rectangle} {s : ℝ} (hs : 0 < s)
    (hl : B.left+s ≤ Q.left) (hr : Q.right+s ≤ B.right)
    (hb : B.bottom+s ≤ Q.bottom) (ht : Q.top+s ≤ B.top) (hw : s ≤ Q.width) (hh : s ≤ Q.height) :
    ∃ R : Fin 3 × Fin 3 → Rectangle, R (1,1) = Q ∧
      (∀ i, (R i).Fits B ∧ s ≤ (R i).width ∧ s ≤ (R i).height) ∧
      Pairwise (fun i j => Disjoint (R i).openRegion (R j).openRegion) ∧
      (∑ i, (R i).area) = B.area := by
  let x : Fin 4 → ℝ := ![B.left,Q.left,Q.right,B.right]
  let y : Fin 4 → ℝ := ![B.bottom,Q.bottom,Q.top,B.top]
  have hxGap (i : Fin 3) : s ≤ x i.succ - x i.castSucc := by
    fin_cases i
    · change s ≤ Q.left-B.left; linarith
    · exact hw
    · change s ≤ B.right-Q.right; linarith
  have hyGap (i : Fin 3) : s ≤ y i.succ - y i.castSucc := by
    fin_cases i
    · change s ≤ Q.bottom-B.bottom; linarith
    · exact hh
    · change s ≤ B.top-Q.top; linarith
  have hx : StrictMono x := Fin.strictMono_iff_lt_succ.2 (fun i => sub_pos.mp (hs.trans_le (hxGap i)))
  have hy : StrictMono y := Fin.strictMono_iff_lt_succ.2 (fun i => sub_pos.mp (hs.trans_le (hyGap i)))
  refine ⟨grid x y hx hy,rfl,fun i => ⟨grid_fits hx hy rfl rfl rfl rfl i,hxGap i.1,hyGap i.2⟩,
    grid_disjoint hx hy,grid_area hx hy rfl rfl rfl rfl⟩

end Rectangle

end MO407222
end MO407222_Boxes
section MO407222_Repetitive

namespace MO407222.Rectangle

open Filter Finset Set
open scoped BigOperators Topology

def Superadditive (F : Rectangle → ℝ) : Prop :=
  ∀ {ι : Type} [Fintype ι] (B : Rectangle) (R : ι → Rectangle),
    (∀ i, (R i).Fits B) → Pairwise (fun i j => Disjoint (R i).openRegion (R j).openRegion) →
    (∑ i, (R i).area) = B.area → (∑ i, F (R i)) ≤ F B

def Repeats (F : Rectangle → ℝ) (c : ℝ) : Prop :=
  ∀ (A B : Rectangle) (s : ℝ), 1 ≤ s → A.AtScale s →
    c*s ≤ B.width → c*s ≤ B.height →
    ∃ Q : Rectangle, Q.Fits B ∧ Q.width = A.width ∧ Q.height = A.height ∧ F A ≤ F Q

noncomputable def normalized (F : Rectangle → ℝ) (B : Rectangle) : ℝ := F B / B.area

private theorem lower_on_large_rectangles {F : Rectangle → ℝ} (hF : Superadditive F)
    {s a : ℝ} (hs : 0 < s) (ha : ∀ B, B.AtScale s → a ≤ normalized F B)
    {B : Rectangle} (hw : s ≤ B.width) (hh : s ≤ B.height) : a ≤ normalized F B := by
  obtain ⟨m,n,R,hfit,hdisj,harea⟩ := partition_atScale hs hw hh
  apply (le_div_iff₀ B.area_positive).mpr
  calc
    a * B.area = ∑ i, a * (R i).area := by rw [← mul_sum, harea]
    _ ≤ ∑ i, F (R i) := sum_le_sum (fun i _ => (le_div_iff₀ (R i).area_positive).mp (ha _ (hfit i).2))
    _ ≤ F B := hF B R (fun i => (hfit i).1) hdisj harea

private noncomputable def centralThird (B : Rectangle) : Rectangle :=
  ⟨B.left+B.width/3,B.right-B.width/3,B.bottom+B.height/3,B.top-B.height/3,
    by have h := B.width_pos; dsimp [width]; linarith,
    by have h := B.height_pos; dsimp [height]; linarith⟩

private theorem centralThird_width (B : Rectangle) : (centralThird B).width = B.width/3 := by
  simp [centralThird, width]; ring

private theorem centralThird_height (B : Rectangle) : (centralThird B).height = B.height/3 := by
  simp [centralThird, height]; ring

private theorem add_density_from_copy {F : Rectangle → ℝ} (hF : Superadditive F) {c : ℝ} (hc : 1 ≤ c)
    (hrep : Repeats F c) {s t a : ℝ} (hs : 1 ≤ s) (ht : 0 < t) (hts : t ≤ s)
    (ha : ∀ B, B.AtScale t → a ≤ normalized F B) {A B : Rectangle} (hA : A.AtScale s)
    (hB : B.AtScale (3*c*s)) (hbetter : a ≤ normalized F A) :
    a + (1/(6*c)^2) * (normalized F A-a) ≤ normalized F B := by
  have hc' : (0 : ℝ) < c := zero_lt_one.trans_le hc
  have hs' : (0 : ℝ) < s := zero_lt_one.trans_le hs
  have hw : c*s ≤ B.width/3 := by linarith [hB.1]
  have hh : c*s ≤ B.height/3 := by linarith [hB.2.2.1]
  obtain ⟨Q,hQ,hqw,hqh,hvalue⟩ :=
    hrep A (centralThird B) s hs hA (by rwa [centralThird_width]) (by rwa [centralThird_height])
  have hpad : t ≤ c*s := hts.trans (by nlinarith)
  obtain ⟨R,hcenter,hfit,hdisj,harea⟩ := partition_around (B := B) (Q := Q) ht
    (by have h := hQ.1; change B.left+B.width/3 ≤ Q.left at h; linarith)
    (by have h := hQ.2.1; change Q.right ≤ B.right-B.width/3 at h; linarith)
    (by have h := hQ.2.2.1; change B.bottom+B.height/3 ≤ Q.bottom at h; linarith)
    (by have h := hQ.2.2.2; change Q.top ≤ B.top-B.height/3 at h; linarith)
    (by rw [hqw]; exact hts.trans hA.1) (by rw [hqh]; exact hts.trans hA.2.2.1)
  have hAq : Q.area = A.area := by simp [area, hqw, hqh]
  let gain := normalized F A - a
  have hgain : 0 ≤ gain := sub_nonneg.mpr hbetter
  let p : Fin 3 × Fin 3 := (1,1)
  have hpiece (i : Fin 3 × Fin 3) :
      a * (R i).area + (if i=p then gain * Q.area else 0) ≤ F (R i) := by
    by_cases hi : i=p
    · subst i
      rw [if_pos rfl, show R p = Q from hcenter, ← add_mul, hAq]
      have he : a+gain = normalized F A := by dsimp [gain]; ring
      rw [he, normalized, div_mul_cancel₀ _ A.area_positive.ne']
      exact hvalue
    · rw [if_neg hi, add_zero]
      exact (le_div_iff₀ (R i).area_positive).mp
        (lower_on_large_rectangles hF ht ha (hfit i).2.1 (hfit i).2.2)
  have htotal : a * B.area + gain * Q.area ≤ F B := by
    calc
      _ = ∑ i, (a * (R i).area + (if i=p then gain * Q.area else 0)) := by
        simp [sum_add_distrib, ← mul_sum, harea]
      _ ≤ ∑ i, F (R i) := sum_le_sum (fun i _ => hpiece i)
      _ ≤ F B := hF B R (fun i => (hfit i).1) hdisj harea
  have hqArea : s^2 ≤ Q.area := hAq ▸ hA.area_lower hs'.le
  have hbArea : B.area ≤ (6*c)^2*s^2 := hB.area_upper.trans (by ring_nf; rfl)
  have hcPow : 0 < (6*c)^2 := by positivity
  have hratio : 1/(6*c)^2 ≤ Q.area/B.area := by
    apply (le_div_iff₀ B.area_positive).mpr
    calc
      _ ≤ 1/(6*c)^2 * ((6*c)^2*s^2) := mul_le_mul_of_nonneg_left hbArea (by positivity)
      _ = s^2 := by field_simp
      _ ≤ _ := hqArea
  have hlower : a + Q.area/B.area * gain ≤ normalized F B := by
    refine (le_div_iff₀ B.area_positive).mpr ?_
    calc
      _ = a*B.area + gain*Q.area := by field_simp [B.area_positive.ne']
      _ ≤ F B := htotal
  exact (add_le_add le_rfl (mul_le_mul_of_nonneg_right hratio hgain)).trans hlower

theorem normalized_uniform_limit {F : Rectangle → ℝ} {c M : ℝ} (hc : 1 ≤ c)
    (hF : Superadditive F) (hrep : Repeats F c) (hnonneg : ∀ B, 0 ≤ F B)
    (hbound : ∀ B, 1 ≤ B.width → 1 ≤ B.height → F B ≤ M * B.area) :
    ∃ L : ℝ, ∀ ε > 0, ∃ t ≥ (1 : ℝ), ∀ s ≥ t, ∀ B, B.AtScale s → |normalized F B - L| < ε := by
  let values (s : ℝ) := {q : ℝ | ∃ B : Rectangle, B.AtScale s ∧ normalized F B = q}
  let low (s : ℝ) := sInf (values s)
  let levels := {q : ℝ | ∃ s ≥ (1 : ℝ), low s = q}
  let L := sSup levels
  have hnonempty {s : ℝ} (hs : 1 ≤ s) : (values s).Nonempty := by
    have hs' : 0 < s/2 := by linarith
    refine ⟨normalized F (centered (s/2) hs'),centered (s/2) hs',?_,rfl⟩
    have h := centered_atScale _ hs'
    rwa [show 2*(s/2) = s by ring] at h
  have hlo : ∀ s, BddBelow (values s) := fun _ => ⟨0,by
    rintro _ ⟨B,_,rfl⟩
    exact div_nonneg (hnonneg B) B.area_positive.le⟩
  have hlow (s : ℝ) (B : Rectangle) (h : B.AtScale s) : low s ≤ normalized F B :=
    csInf_le (hlo s) ⟨B,h,rfl⟩
  have hlevels : levels.Nonempty := ⟨low 1,1,le_rfl,rfl⟩
  have hhi : BddAbove levels := ⟨M,by
    rintro _ ⟨s,hs,rfl⟩
    obtain ⟨_,B,hB,rfl⟩ := hnonempty hs
    exact (hlow s B hB).trans ((div_le_iff₀ B.area_positive).2
      (hbound B (hs.trans hB.1) (hs.trans hB.2.2.1)))⟩
  have hL (s : ℝ) (hs : 1 ≤ s) : low s ≤ L := le_csSup hhi ⟨s,hs,rfl⟩
  have hclose {δ : ℝ} (hδ : 0 < δ) : ∃ t ≥ (1 : ℝ), L-δ < low t := by
    obtain ⟨_,⟨t,ht,rfl⟩,ha⟩ := exists_lt_of_lt_csSup hlevels (sub_lt_self L hδ)
    exact ⟨t,ht,ha⟩
  refine ⟨L,fun ε hε => ?_⟩
  let α : ℝ := 1/(6*c)^2
  have hα : 0 < α := by
    have : (0 : ℝ) < c := zero_lt_one.trans_le hc
    positivity
  let δ := min ε (α*ε/2)
  have hδ : 0 < δ := lt_min hε (by positivity)
  obtain ⟨t,ht,ha⟩ := hclose hδ
  refine ⟨t,ht,fun s hst B hB => ?_⟩
  have hbase : low t ≤ normalized F B := lower_on_large_rectangles hF (by linarith)
    (hlow t) (hst.trans hB.1) (hst.trans hB.2.2.1)
  have hlower : L-ε < normalized F B := (sub_le_sub_left (min_le_left _ _) _).trans_lt (ha.trans_le hbase)
  have hupper : normalized F B < L+ε := by
    by_contra! hnot
    let C := 3*c*s
    have hC : 1 ≤ C := by
      have hs : 1 ≤ s := ht.trans hst
      dsimp [C]; nlinarith [mul_nonneg (sub_nonneg.mpr hc) (sub_nonneg.mpr hs)]
    have hgain : low t + α*ε ≤ low C := by
      apply le_csInf (hnonempty hC)
      rintro _ ⟨D,hD,rfl⟩
      have hh : ε ≤ normalized F B - low t := by linarith [hL t ht]
      have h' := add_density_from_copy hF hc hrep (ht.trans hst) (by linarith : 0<t)
        hst (hlow t) hB hD (by linarith)
      exact (add_le_add le_rfl (mul_le_mul_of_nonneg_left hh hα.le)).trans h'
    have hδle : δ ≤ α*ε/2 := min_le_right _ _
    have hpos : 0 < α*ε := mul_pos hα hε
    linarith [hL C hC]
  exact abs_lt.mpr ⟨by linarith,by linarith⟩

theorem centered_tendsto_normalized {F : Rectangle → ℝ} {c M : ℝ} (hc : 1 ≤ c)
    (hF : Superadditive F) (hrep : Repeats F c) (hnonneg : ∀ B, 0 ≤ F B)
    (hbound : ∀ B, 1 ≤ B.width → 1 ≤ B.height → F B ≤ M * B.area) :
    ∃ L : ℝ, Tendsto (fun r : ℕ => normalized F (centered ((r : ℝ)+1) (by positivity))) atTop (𝓝 L) := by
  obtain ⟨L,hL⟩ := normalized_uniform_limit hc hF hrep hnonneg hbound
  refine ⟨L,Metric.tendsto_nhds.2 fun ε hε => ?_⟩
  obtain ⟨t,_,ht⟩ := hL ε hε
  obtain ⟨n,hn⟩ := exists_nat_ge t
  filter_upwards [eventually_ge_atTop n] with r hr
  have hr' : (n : ℝ) ≤ r := by exact_mod_cast hr
  simpa only [Real.dist_eq] using ht (2*((r : ℝ)+1)) (by linarith)
    (centered ((r : ℝ)+1) (by positivity)) (centered_atScale _ (by positivity))

end MO407222.Rectangle
end MO407222_Repetitive
section MO407222_Finite

namespace MO407222

open Finset OMA.S_mo_407222 SimpleGraph
open scoped BigOperators Classical ENNReal Topology

private noncomputable def coloredEdges {V : Type} [Fintype V] {k : ℕ}
    (G : SimpleGraph V) (c : V → Fin k) : Finset (Sym2 V) :=
  (monoGraph G c).edgeSet.toFinite.toFinset

private theorem mem_coloredEdges {V : Type} [Fintype V] {k : ℕ} (G : SimpleGraph V)
    (c : V → Fin k) (e : Sym2 V) : e ∈ coloredEdges G c ↔ e ∈ (monoGraph G c).edgeSet :=
  Set.Finite.mem_toFinset _

private def componentColorEquiv {V : Type} {k : ℕ} (H : SimpleGraph V) :
    {c : V → Fin k // ∀ v w, H.Adj v w → c v = c w} ≃ (H.ConnectedComponent → Fin k) where
  toFun c := Quot.lift c.val (fun _ _ h => by
    obtain ⟨p⟩ := h
    induction p with
    | nil => rfl
    | cons e _ ih => exact (c.property _ _ e).trans ih)
  invFun f := ⟨fun v => f (H.connectedComponentMk v), fun _ _ h =>
    congrArg f (ConnectedComponent.sound h.reachable)⟩
  left_inv c := Subtype.ext rfl
  right_inv f := funext (ConnectedComponent.ind fun _ => rfl)

private theorem containing_count {V : Type} [Fintype V] (G : SimpleGraph V)
    (k : ℕ) (B : Finset (Sym2 V)) (hB : (B : Set (Sym2 V)) ⊆ G.edgeSet) :
    (∑ c : V → Fin k, if B ⊆ coloredEdges G c then (1 : ℤ) else 0) =
      (k : ℤ) ^ Nat.card (fromEdgeSet (B : Set (Sym2 V))).ConnectedComponent := by
  let H := fromEdgeSet (B : Set (Sym2 V))
  have compatible (c : V → Fin k) : B ⊆ coloredEdges G c ↔ ∀ v w, H.Adj v w → c v = c w := by
    constructor
    · intro hc v w hvw
      have hm := ((fromEdgeSet_adj (s := (B : Set (Sym2 V)))).mp hvw).1
      exact ((monoGraph G c).mem_edgeSet.mp ((mem_coloredEdges G c _).mp (hc hm))).2
    · intro hc e he
      induction e using Sym2.ind with
      | h v w =>
        have adj := G.mem_edgeSet.mp (hB he)
        apply (mem_coloredEdges G c _).mpr
        exact (monoGraph G c).mem_edgeSet.mpr
          ⟨adj,hc v w ((fromEdgeSet_adj (s := (B : Set (Sym2 V)))).mpr ⟨he,adj.ne⟩)⟩
  let eqv := (Equiv.subtypeEquivRight compatible).trans (componentColorEquiv H)
  let := Fintype.ofFinite H.ConnectedComponent
  have hcard : Fintype.card {c : V → Fin k // B ⊆ coloredEdges G c} =
      k ^ Nat.card H.ConnectedComponent := by
    rw [Fintype.card_congr eqv, Nat.card_eq_fintype_card, Fintype.card_pi]
    simp
  rw [sum_boole, ← Fintype.card_subtype]
  exact_mod_cast hcard

private theorem interval_alternating_sum {α : Type} [DecidableEq α] (E A M : Finset α) (hM : M ⊆ E) :
    (∑ B ∈ E.powerset, if A ⊆ B ∧ B ⊆ M then (-1 : ℤ) ^ (B.card - A.card) else 0) =
      if A = M then 1 else 0 := by
  by_cases ham : A ⊆ M
  · rw [← sum_filter]
    have bij : (∑ B ∈ E.powerset.filter (fun B => A ⊆ B ∧ B ⊆ M),
        (-1 : ℤ) ^ (B.card - A.card)) = ∑ C ∈ (M \ A).powerset, (-1 : ℤ) ^ C.card := by
      apply sum_bij (fun B _ => B \ A)
      · intro B hB
        have hBM := ((mem_filter.mp hB).2).2
        exact mem_powerset.mpr (sdiff_subset_sdiff hBM (Subset.rfl))
      · intro B hB C hC h
        have haB := ((mem_filter.mp hB).2).1
        have haC := ((mem_filter.mp hC).2).1
        simpa only [sdiff_union_of_subset haB, sdiff_union_of_subset haC] using congrArg (· ∪ A) h
      · intro C hC
        have hc := mem_powerset.mp hC
        have hCM : C ⊆ M := hc.trans sdiff_subset
        refine ⟨A ∪ C, mem_filter.mpr ⟨mem_powerset.mpr ((union_subset ham hCM).trans hM),
          subset_union_left, union_subset ham hCM⟩, ?_⟩
        exact union_sdiff_cancel_left (disjoint_sdiff.mono_right hc)
      · intro B hB
        rw [card_sdiff_of_subset ((mem_filter.mp hB).2).1]
    rw [bij, sum_powerset_neg_one_pow_card]
    congr 1
    exact propext (sdiff_eq_empty_iff_subset.trans ⟨fun h => le_antisymm ham h, fun h => h ▸ Subset.rfl⟩)
  · have hne : A ≠ M := fun h => ham (h ▸ Subset.rfl)
    rw [if_neg hne]
    exact sum_eq_zero fun B _ => if_neg (fun h => ham (h.1.trans h.2))

private theorem exact_count {V : Type} [Fintype V] (G : SimpleGraph V) (k : ℕ)
    (A : Finset (Sym2 V)) :
    exactEdgeCount G.edgeSet.toFinite.toFinset A k =
      ∑ c : V → Fin k, if A = coloredEdges G c then (1 : ℤ) else 0 := by
  let E := G.edgeSet.toFinite.toFinset
  have memE (e : Sym2 V) : e ∈ E ↔ e ∈ G.edgeSet := Set.Finite.mem_toFinset _
  have colored_subset (c : V → Fin k) : coloredEdges G c ⊆ E := by
    have hmono : monoGraph G c ≤ G := fun _ _ h => h.1
    intro e h
    exact (memE e).mpr (edgeSet_mono hmono ((mem_coloredEdges G c e).mp h))
  unfold exactEdgeCount
  change (∑ B ∈ E.powerset, if A ⊆ B then (-1 : ℤ) ^ (B.card - A.card) *
    (k : ℤ) ^ Nat.card (fromEdgeSet (B : Set (Sym2 V))).ConnectedComponent else 0) = _
  calc
    _ = ∑ B ∈ E.powerset, ∑ c : V → Fin k,
        if A ⊆ B ∧ B ⊆ coloredEdges G c then (-1 : ℤ) ^ (B.card - A.card) else 0 := by
      apply sum_congr rfl
      intro B hB
      by_cases h : A ⊆ B
      · rw [if_pos h, ← containing_count G k B (fun _ he =>
          (memE _).mp ((mem_powerset.mp hB) he)), mul_sum]
        exact sum_congr rfl fun c _ => by simp [h, mul_ite]
      · simp [h]
    _ = _ := by
      rw [sum_comm]
      apply sum_congr rfl
      intro c _
      exact interval_alternating_sum E A (coloredEdges G c) (colored_subset c)

theorem finite_edge_average {V : Type} [Fintype V] (G : SimpleGraph V) (k : ℕ)
    (statistic : SimpleGraph V → ℚ) :
    (∑ c : V → Fin k, statistic (monoGraph G c)) / (k : ℚ)^Fintype.card V =
      edgeAverage G k statistic := by
  unfold edgeAverage
  congr 1
  let E := G.edgeSet.toFinite.toFinset
  change _ = ∑ A ∈ E.powerset, _
  have hmem (c : V → Fin k) : coloredEdges G c ∈ E.powerset := by
    have hmono : monoGraph G c ≤ G := fun _ _ h => h.1
    apply mem_powerset.mpr
    intro e h
    exact (Set.Finite.mem_toFinset _).mpr (edgeSet_mono hmono ((mem_coloredEdges G c e).mp h))
  have hgraph (c : V → Fin k) : fromEdgeSet (coloredEdges G c : Set (Sym2 V)) = monoGraph G c := by
    rw [show (coloredEdges G c : Set (Sym2 V)) = (monoGraph G c).edgeSet from
      Set.ext (mem_coloredEdges G c), fromEdgeSet_edgeSet]
  symm
  calc
    _ = ∑ A ∈ E.powerset, ∑ c : V → Fin k,
        if A = coloredEdges G c then statistic (fromEdgeSet (A : Set (Sym2 V))) else 0 := by
      apply sum_congr rfl
      intro A _
      rw [exact_count, Int.cast_sum, sum_mul]
      exact sum_congr rfl fun c _ => by split <;> simp_all
    _ = _ := by
      rw [sum_comm]
      apply sum_congr rfl
      intro c _
      rw [sum_ite_eq', if_pos (hmem c), hgraph]

theorem meanOverColors_eq_edgeAverage {V : Type} [Fintype V] (G : SimpleGraph V)
    (k : ℕ) (s : Sampling) : meanOverColors s G k = edgeAverage G k (meanInGraph s) :=
  finite_edge_average G k (meanInGraph s)

theorem hasMean_spatialAnswer_of_hasMean (T : PlaneTiling) (s : Sampling) (k : ℕ)
    {m : ℝ≥0∞} (h : HasMean T s k m) : HasMean T s k (spatialAnswer T s k) := by
  have eq : spatialAnswer T s k = m := by
    unfold spatialAnswer
    have h' := h
    unfold HasMean at h'
    simp only [meanOverColors_eq_edgeAverage] at h'
    exact h'.liminf_eq
  rw [eq]
  exact h

end MO407222
end MO407222_Finite
section MO407222_Geometry

namespace MO407222.Geometry

abbrev Point := ℝ × ℝ
abbrev Site := ℤ × ℤ

def hex (x y : ℝ) : Prop :=
  |2*x + y| ≤ 3 ∧ |x + 2*y| ≤ 3 ∧ |x - y| ≤ 3

def cutHex (x y : ℝ) : Prop :=
  hex x y ∧ |x| ≤ 7/4 ∧ |y| ≤ 7/4 ∧ |x+y| ≤ 7/4

def lowerTriangle (x y : ℝ) : Prop :=
  x ≤ 5/4 ∧ y ≤ 5/4 ∧ 7/4 ≤ x + y

def upperTriangle (x y : ℝ) : Prop := lowerTriangle (3-x) (3-y)

def hexAt (i : Site) (p : Point) : Prop :=
  hex (p.1 - 3*(i.1 : ℝ)) (p.2 - 3*(i.2 : ℝ))

def cutAt (i : Site) (p : Point) : Prop :=
  cutHex (p.1 - 3*(i.1 : ℝ)) (p.2 - 3*(i.2 : ℝ))

def triangleAt (i : Site) (upper : Bool) (p : Point) : Prop :=
  if upper then upperTriangle (p.1 - 3*(i.1 : ℝ)) (p.2 - 3*(i.2 : ℝ))
  else lowerTriangle (p.1 - 3*(i.1 : ℝ)) (p.2 - 3*(i.2 : ℝ))

private theorem hex_neg (x y : ℝ) : hex (-x) (-y) ↔ hex x y := by
  simp only [hex, abs_le]
  constructor <;> intro h <;> and_intros <;> linarith

private theorem cut_neg (x y : ℝ) : cutHex (-x) (-y) ↔ cutHex x y := by
  simp only [cutHex, hex, abs_le]
  constructor <;> intro h <;> and_intros <;> linarith

private theorem box_lower_cover (x y : ℝ) (hx : 0 ≤ x) (hy : 0 ≤ y) (hxy : x+y ≤ 3) :
    cutHex x y ∨ cutHex (x-3) y ∨ cutHex x (y-3) ∨ lowerTriangle x y := by
  by_cases ha : 2*x+y ≤ 3
  · by_cases hb : x+2*y ≤ 3
    · by_cases hc : x+y ≤ 7/4
      · left
        simp only [cutHex, hex, abs_le]
        and_intros <;> linarith
      · right; right; right
        unfold lowerTriangle
        and_intros <;> linarith
    · by_cases hc : 5/4 ≤ y
      · right; right; left
        simp only [cutHex, hex, abs_le]
        and_intros <;> linarith
      · right; right; right
        unfold lowerTriangle
        and_intros <;> linarith
  · by_cases hb : y ≤ x
    · by_cases hc : 5/4 ≤ x
      · right; left
        simp only [cutHex, hex, abs_le]
        and_intros <;> linarith
      · right; right; right
        unfold lowerTriangle
        and_intros <;> linarith
    · by_cases hc : 5/4 ≤ y
      · right; right; left
        simp only [cutHex, hex, abs_le]
        and_intros <;> linarith
      · right; right; right
        unfold lowerTriangle
        and_intros <;> linarith

private theorem box_cover (x y : ℝ) (hx : 0 ≤ x) (hx' : x ≤ 3) (hy : 0 ≤ y) (hy' : y ≤ 3) :
    cutHex x y ∨ cutHex (x-3) y ∨ cutHex x (y-3) ∨ cutHex (x-3) (y-3) ∨
    lowerTriangle x y ∨ upperTriangle x y := by
  by_cases h : x+y ≤ 3
  · rcases box_lower_cover x y hx hy h with h₀ | h₁ | h₂ | h₃
    · exact .inl h₀
    · exact .inr (.inl h₁)
    · exact .inr (.inr (.inl h₂))
    · exact .inr (.inr (.inr (.inr (.inl h₃))))
  · rcases box_lower_cover (3-x) (3-y) (by linarith) (by linarith) (by linarith) with
        h₀ | h₁ | h₂ | h₃
    · right; right; right; left
      apply (cut_neg _ _).mp
      simpa only [neg_sub] using h₀
    · right; right; left
      apply (cut_neg _ _).mp
      simpa only [neg_sub, sub_sub_cancel_left] using h₁
    · right; left
      apply (cut_neg _ _).mp
      simpa only [neg_sub, sub_sub_cancel_left] using h₂
    · exact .inr (.inr (.inr (.inr (.inr h₃))))

private theorem residual_bounds (x : ℝ) :
    0 ≤ x - 3*(⌊x/3⌋ : ℤ) ∧ x - 3*(⌊x/3⌋ : ℤ) ≤ 3 := by
  have h₁ := Int.floor_le (x/3)
  have h₂ := Int.lt_floor_add_one (x/3)
  constructor <;> linarith

theorem truncated_plane_coverage (p : Point) :
    (∃ i, cutAt i p) ∨ ∃ i upper, triangleAt i upper p := by
  let i := ⌊p.1/3⌋
  let j := ⌊p.2/3⌋
  let x := p.1 - 3*(i : ℝ)
  let y := p.2 - 3*(j : ℝ)
  have hx : 0 ≤ x ∧ x ≤ 3 := residual_bounds p.1
  have hy : 0 ≤ y ∧ y ≤ 3 := residual_bounds p.2
  rcases box_cover x y hx.1 hx.2 hy.1 hy.2 with h₀ | h₁ | h₂ | h₃ | h₄ | h₅
  · exact .inl ⟨(i,j), h₀⟩
  · left; refine ⟨(i+1,j), ?_⟩
    have he : p.1 - 3*((i+1 : ℤ) : ℝ) = x-3 := by simp [x]; linarith
    simpa only [cutAt, he] using h₁
  · left; refine ⟨(i,j+1), ?_⟩
    have he : p.2 - 3*((j+1 : ℤ) : ℝ) = y-3 := by simp [y]; linarith
    simpa only [cutAt, he] using h₂
  · left; refine ⟨(i+1,j+1), ?_⟩
    have he₁ : p.1 - 3*((i+1 : ℤ) : ℝ) = x-3 := by simp [x]; linarith
    have he₂ : p.2 - 3*((j+1 : ℤ) : ℝ) = y-3 := by simp [y]; linarith
    simpa only [cutAt, he₁, he₂] using h₃
  · exact .inr ⟨(i,j), false, h₄⟩
  · exact .inr ⟨(i,j), true, h₅⟩

theorem lower_triangle_in_hexagons (x y : ℝ) (h : lowerTriangle x y) :
    hex x y ∨ hex (x-3) y ∨ hex x (y-3) := by
  rcases h with ⟨hx,hy,hs⟩
  by_cases ha : 2*x+y ≤ 3
  · by_cases hb : x+2*y ≤ 3
    · left
      simp only [hex, abs_le]
      and_intros <;> linarith
    · right; right
      simp only [hex, abs_le]
      and_intros <;> linarith
  · by_cases hb : y ≤ x
    · right; left
      simp only [hex, abs_le]
      and_intros <;> linarith
    · right; right
      simp only [hex, abs_le]
      and_intros <;> linarith

theorem hex_plane_coverage (p : Point) : ∃ i, hexAt i p := by
  rcases truncated_plane_coverage p with ⟨i, hi⟩ | ⟨⟨i,j⟩, u, hu⟩
  · exact ⟨i, hi.1⟩
  · let x := p.1 - 3*(i : ℝ)
    let y := p.2 - 3*(j : ℝ)
    have hx : p.1 - 3*((i+1 : ℤ) : ℝ) = x-3 := by simp [x]; linarith
    have hy : p.2 - 3*((j+1 : ℤ) : ℝ) = y-3 := by simp [y]; linarith
    cases u
    · rcases lower_triangle_in_hexagons x y hu with h | h | h
      · exact ⟨(i,j), h⟩
      · exact ⟨(i+1,j), by simpa only [hexAt, hx] using h⟩
      · exact ⟨(i,j+1), by simpa only [hexAt, hy] using h⟩
    · rcases lower_triangle_in_hexagons (3-x) (3-y) hu with h | h | h
      · refine ⟨(i+1,j+1), ?_⟩
        have he := (hex_neg (x-3) (y-3)).mp (by simpa only [neg_sub] using h)
        simpa only [hexAt, hx, hy] using he
      · refine ⟨(i,j+1), ?_⟩
        have he := (hex_neg x (y-3)).mp (by simpa only [neg_sub, sub_sub_cancel_left] using h)
        simpa only [hexAt, hy] using he
      · refine ⟨(i+1,j), ?_⟩
        have he := (hex_neg (x-3) y).mp (by simpa only [neg_sub, sub_sub_cancel_left] using h)
        simpa only [hexAt, hx] using he

private theorem convex_band (m n a b : ℝ) :
    Convex ℝ {p : Point | a ≤ m*p.1+n*p.2 ∧ m*p.1+n*p.2 ≤ b} := by
  intro p hp q hq s t hs ht hst
  change _ ≤ _ ∧ _ ≤ _ at hp hq ⊢
  have he : m*(s • p + t • q).1+n*(s • p + t • q).2 =
      s*(m*p.1+n*p.2) + t*(m*q.1+n*q.2) := by
    simp only [Prod.fst_add, Prod.snd_add, Prod.smul_fst, Prod.smul_snd, smul_eq_mul]
    ring
  rw [he]
  constructor
  · calc a = s*a+t*a := by rw [← add_mul, hst, one_mul]
         _ ≤ _ := add_le_add (mul_le_mul_of_nonneg_left hp.1 hs) (mul_le_mul_of_nonneg_left hq.1 ht)
  · calc _ ≤ s*b+t*b := add_le_add (mul_le_mul_of_nonneg_left hp.2 hs) (mul_le_mul_of_nonneg_left hq.2 ht)
         _ = b := by rw [← add_mul, hst, one_mul]

end MO407222.Geometry
end MO407222_Geometry
section MO407222_TileHex
open Set OMA.S_mo_407222
open scoped Topology Pointwise

namespace MO407222.HexTile

abbrev Pt := ℝ × ℝ

def hexV : Fin 6 → Pt := ![⟨1,1⟩, ⟨2,-1⟩, ⟨1,-2⟩, ⟨-1,-1⟩, ⟨-2,1⟩, ⟨-1,2⟩]

def hexPoly : Polygon Pt 6 := ⟨hexV⟩

lemma hexV_injective : Function.Injective hexV := by
  intro i j h
  fin_cases i <;> fin_cases j <;> simp_all [hexV] <;> norm_num at h

private lemma collinear_det_zero {a b c : Pt} (h : Collinear ℝ ({a,b,c} : Set Pt)) :
    (b.1-a.1)*(c.2-a.2) - (b.2-a.2)*(c.1-a.1) = 0 := by
  rw [collinear_iff_exists_forall_eq_smul_vadd] at h
  obtain ⟨p₀, v, hv⟩ := h
  obtain ⟨ra, ha⟩ := hv a (by simp)
  obtain ⟨rb, hb⟩ := hv b (by simp)
  obtain ⟨rc, hc⟩ := hv c (by simp)
  have ha1 : a.1 = ra * v.1 + p₀.1 := by
    simpa [Prod.smul_fst, smul_eq_mul] using congrArg Prod.fst ha
  have ha2 : a.2 = ra * v.2 + p₀.2 := by
    simpa [Prod.smul_snd, smul_eq_mul] using congrArg Prod.snd ha
  have hb1 : b.1 = rb * v.1 + p₀.1 := by
    simpa [Prod.smul_fst, smul_eq_mul] using congrArg Prod.fst hb
  have hb2 : b.2 = rb * v.2 + p₀.2 := by
    simpa [Prod.smul_snd, smul_eq_mul] using congrArg Prod.snd hb
  have hc1 : c.1 = rc * v.1 + p₀.1 := by
    simpa [Prod.smul_fst, smul_eq_mul] using congrArg Prod.fst hc
  have hc2 : c.2 = rc * v.2 + p₀.2 := by
    simpa [Prod.smul_snd, smul_eq_mul] using congrArg Prod.snd hc
  rw [show b.1 - a.1 = (rb-ra) * v.1 from by rw [hb1, ha1]; ring,
      show b.2 - a.2 = (rb-ra) * v.2 from by rw [hb2, ha2]; ring,
      show c.1 - a.1 = (rc-ra) * v.1 from by rw [hc1, ha1]; ring,
      show c.2 - a.2 = (rc-ra) * v.2 from by rw [hc2, ha2]; ring]
  ring

lemma hexV_genuine : ∀ i : Fin 6, ¬ Collinear ℝ
    ({hexV i, hexV (finRotate 6 i), hexV (finRotate 6 (finRotate 6 i))} : Set Pt) := by
  intro i
  fin_cases i <;>
    (intro h; have := collinear_det_zero h; simp [hexV] at this; norm_num at this)

def hexReg : Set Pt := {p | |2*p.1 + p.2| ≤ 3 ∧ |p.1 + 2*p.2| ≤ 3 ∧ |p.1 - p.2| ≤ 3}

def hexRegOpen : Set Pt := {p | |2*p.1 + p.2| < 3 ∧ |p.1 + 2*p.2| < 3 ∧ |p.1 - p.2| < 3}

theorem convex_band (m n a b : ℝ) : Convex ℝ {p : Pt | a ≤ m*p.1+n*p.2 ∧ m*p.1+n*p.2 ≤ b} := by
  intro p hp q hq s t hs ht hst
  change _ ≤ _ ∧ _ ≤ _ at hp hq ⊢
  have he : m*(s • p + t • q).1+n*(s • p + t • q).2 =
      s*(m*p.1+n*p.2) + t*(m*q.1+n*q.2) := by
    simp only [Prod.fst_add, Prod.snd_add, Prod.smul_fst, Prod.smul_snd, smul_eq_mul]
    ring
  rw [he]
  constructor
  · calc a = s*a+t*a := by rw [← add_mul, hst, one_mul]
         _ ≤ _ := add_le_add (mul_le_mul_of_nonneg_left hp.1 hs) (mul_le_mul_of_nonneg_left hq.1 ht)
  · calc _ ≤ s*b+t*b := add_le_add (mul_le_mul_of_nonneg_left hp.2 hs) (mul_le_mul_of_nonneg_left hq.2 ht)
         _ = b := by rw [← add_mul, hst, one_mul]

theorem hexReg_convex : Convex ℝ hexReg := by
  have h1 := convex_band 2 1 (-3) 3
  have h2 := convex_band 1 2 (-3) 3
  have h3 := convex_band 1 (-1) (-3) 3
  have h : hexReg = ({p : Pt | -3 ≤ 2*p.1+1*p.2 ∧ 2*p.1+1*p.2 ≤ 3} ∩
      {p : Pt | -3 ≤ 1*p.1+2*p.2 ∧ 1*p.1+2*p.2 ≤ 3}) ∩
      {p : Pt | -3 ≤ 1*p.1+(-1)*p.2 ∧ 1*p.1+(-1)*p.2 ≤ 3} := by
    ext p
    simp only [hexReg, mem_inter_iff, mem_ofPred_eq, abs_le, one_mul, neg_one_mul,
      sub_eq_add_neg]
    tauto
  rw [h]
  exact (h1.inter h2).inter h3

theorem hexReg_closed : IsClosed hexReg := by
  have h : hexReg = ({p : Pt | |2*p.1+p.2| ≤ 3} ∩ {p : Pt | |p.1+2*p.2| ≤ 3}) ∩
      {p : Pt | |p.1-p.2| ≤ 3} := by
    ext p; simp only [hexReg, mem_inter_iff, mem_ofPred_eq]; tauto
  rw [h]
  refine IsClosed.inter (IsClosed.inter ?_ ?_) ?_
  · exact isClosed_le (by fun_prop) continuous_const
  · exact isClosed_le (by fun_prop) continuous_const
  · exact isClosed_le (by fun_prop) continuous_const

private lemma abs_sub_le_add (a b : ℝ) : |a - b| ≤ |a| + |b| := by
  simpa [sub_eq_add_neg] using abs_add_le a (-b)

theorem hexReg_bounded : Bornology.IsBounded hexReg := by
  refine (Metric.isBounded_closedBall (x := (0 : Pt)) (r := 3)).subset ?_
  intro p hp
  simp only [hexReg, mem_ofPred_eq] at hp
  obtain ⟨h1, h2, h3⟩ := hp
  have hx : |p.1| ≤ 2 := by
    have e : 3*p.1 = (2*p.1+p.2) + (p.1-p.2) := by ring
    have h3x : |3*p.1| ≤ 6 := by
      rw [e]
      calc |(2*p.1+p.2) + (p.1-p.2)| ≤ |2*p.1+p.2| + |p.1-p.2| := abs_add_le _ _
        _ ≤ 6 := by linarith
    have h3 : |3*p.1| = 3*|p.1| := by rw [abs_mul]; norm_num
    rw [h3] at h3x; linarith
  have hy : |p.2| ≤ 2 := by
    have e : 3*p.2 = (p.1+2*p.2) - (p.1-p.2) := by ring
    have h3y : |3*p.2| ≤ 6 := by
      rw [e]
      calc |(p.1+2*p.2) - (p.1-p.2)| ≤ |p.1+2*p.2| + |p.1-p.2| := abs_sub_le_add _ _
        _ ≤ 6 := by linarith
    have h3 : |3*p.2| = 3*|p.2| := by rw [abs_mul]; norm_num
    rw [h3] at h3y; linarith
  rw [Metric.mem_closedBall, Prod.dist_eq, Real.dist_eq, Real.dist_eq]
  simp only [Prod.fst_zero, Prod.snd_zero, sub_zero, max_le_iff]
  exact ⟨by linarith, by linarith⟩

private lemma push_out {c : ℝ} (hc : 0 < c) {m n : ℝ} {S : Set Pt}
    (hS : S ⊆ {q : Pt | |m*q.1 + n*q.2| ≤ c}) {p : Pt} (hint : p ∈ interior S)
    {v : Pt} (hv : m*v.1 + n*v.2 = 1) (heq : |m*p.1 + n*p.2| = c) : False := by
  obtain ⟨ε, hε, hball⟩ := Metric.isOpen_iff.1 isOpen_interior p hint
  have hεpos : 0 < ε := hε
  set K : ℝ := |v.1| + |v.2| + 1 with hK
  have hKpos : 0 < K := by have a := abs_nonneg v.1; have b := abs_nonneg v.2; simp only [hK]; linarith
  have hvK1 : |v.1| ≤ K := by simp only [hK]; linarith [abs_nonneg v.2]
  have hvK2 : |v.2| ≤ K := by simp only [hK]; linarith [abs_nonneg v.1]
  set δ : ℝ := ε / (2*K) with hδ
  have hδpos : 0 < δ := by simp only [hδ]; positivity
  have hδK : δ * K = ε/2 := by simp only [hδ]; field_simp
  have key : ∀ s : ℝ, (s = 1 ∨ s = -1) → m*p.1 + n*p.2 = s*c → False := by
    intro s hs hLc
    have hsabs : |s| = 1 := by rcases hs with h | h <;> rw [h] <;> norm_num
    set q : Pt := (p.1 + s*δ*v.1, p.2 + s*δ*v.2) with hq
    have hmem : q ∈ Metric.ball p ε := by
      rw [Metric.mem_ball, Prod.dist_eq, Real.dist_eq, Real.dist_eq]
      have e1 : q.1 - p.1 = s*δ*v.1 := by simp only [hq]; ring
      have e2 : q.2 - p.2 = s*δ*v.2 := by simp only [hq]; ring
      rw [e1, e2]
      refine max_lt ?_ ?_
      · have hh : |s * δ * v.1| = δ * |v.1| := by
          rw [abs_mul, abs_mul, hsabs, abs_of_pos hδpos]; ring
        rw [hh]; nlinarith
      · have hh : |s * δ * v.2| = δ * |v.2| := by
          rw [abs_mul, abs_mul, hsabs, abs_of_pos hδpos]; ring
        rw [hh]; nlinarith
    have hb : |m*q.1 + n*q.2| ≤ c := hS (interior_subset (hball hmem))
    have eL : m*q.1 + n*q.2 = (m*p.1 + n*p.2) + s*δ*(m*v.1 + n*v.2) := by
      simp only [hq]; ring
    rw [eL, hv, mul_one] at hb
    rw [hLc, show s*c + s*δ = s*(c+δ) by ring, abs_mul,
      abs_of_pos (by linarith : (0:ℝ) < c + δ), hsabs, one_mul] at hb
    linarith
  rcases abs_eq (le_of_lt hc) |>.1 heq with h | h
  · exact key 1 (Or.inl rfl) (by simpa using h)
  · exact key (-1) (Or.inr rfl) (by rw [h]; ring)

theorem hexReg_interior : interior hexReg = hexRegOpen := by
  apply Subset.antisymm
  · intro p hp
    have hpR : p ∈ hexReg := interior_subset hp
    simp only [hexReg, mem_ofPred_eq] at hpR
    obtain ⟨h1, h2, h3⟩ := hpR
    refine ⟨?_, ?_, ?_⟩
    · by_contra hlt
      refine push_out (c := 3) (m := 2) (n := 1) (by norm_num) (S := hexReg) ?_ hp
        (v := (1/2, 0)) (by norm_num) ?_
      · intro q hq; simpa using hq.1
      · simpa using (le_antisymm h1 (not_lt.1 hlt))
    · by_contra hlt
      refine push_out (c := 3) (m := 1) (n := 2) (by norm_num) (S := hexReg) ?_ hp
        (v := (0, 1/2)) (by norm_num) ?_
      · intro q hq; simpa using hq.2.1
      · simpa using (le_antisymm h2 (not_lt.1 hlt))
    · by_contra hlt
      refine push_out (c := 3) (m := 1) (n := -1) (by norm_num) (S := hexReg) ?_ hp
        (v := (1, 0)) (by norm_num) ?_
      · intro q hq
        have h' : |(1:ℝ)*q.1 + (-1)*q.2| ≤ 3 := by
          rw [show (1:ℝ)*q.1 + (-1)*q.2 = q.1 - q.2 by ring]; exact hq.2.2
        exact h'
      · have h' : |(1:ℝ)*p.1 + (-1)*p.2| = 3 := by
          rw [show (1:ℝ)*p.1 + (-1)*p.2 = p.1 - p.2 by ring]
          exact le_antisymm h3 (not_lt.1 hlt)
        exact h'
  · intro p hp
    simp only [hexRegOpen, mem_ofPred_eq] at hp
    obtain ⟨h1, h2, h3⟩ := hp
    set δ : ℝ := min (3 - |2*p.1+p.2|) (min (3 - |p.1+2*p.2|) (3 - |p.1-p.2|)) with hδdef
    have hδ1 : 0 < 3 - |2*p.1+p.2| := by linarith
    have hδ2 : 0 < 3 - |p.1+2*p.2| := by linarith
    have hδ3 : 0 < 3 - |p.1-p.2| := by linarith
    have hδ : 0 < δ := by simp only [hδdef]; exact lt_min hδ1 (lt_min hδ2 hδ3)
    have hδA : δ ≤ 3 - |2*p.1+p.2| := by simp only [hδdef]; exact min_le_left _ _
    have hδB : δ ≤ 3 - |p.1+2*p.2| := by
      simp only [hδdef]; exact le_trans (min_le_right _ _) (min_le_left _ _)
    have hδC : δ ≤ 3 - |p.1-p.2| := by
      simp only [hδdef]; exact le_trans (min_le_right _ _) (min_le_right _ _)
    have hsub : Metric.ball p (δ/3) ⊆ hexReg := by
      intro q hq
      simp only [hexReg, mem_ofPred_eq]
      have hd : max |q.1 - p.1| |q.2 - p.2| < δ/3 := by
        simpa [Metric.mem_ball, Prod.dist_eq, Real.dist_eq] using hq
      have hd1 : |q.1 - p.1| < δ/3 := lt_of_le_of_lt (le_max_left _ _) hd
      have hd2 : |q.2 - p.2| < δ/3 := lt_of_le_of_lt (le_max_right _ _) hd
      refine ⟨?_, ?_, ?_⟩
      · have e : 2*q.1 + q.2 = (2*p.1+p.2) + (2*(q.1-p.1) + (q.2-p.2)) := by ring
        rw [e]
        calc |(2*p.1+p.2) + (2*(q.1-p.1) + (q.2-p.2))|
            ≤ |2*p.1+p.2| + |2*(q.1-p.1) + (q.2-p.2)| := abs_add_le _ _
          _ ≤ |2*p.1+p.2| + (2*|q.1-p.1| + |q.2-p.2|) := by
              have h2' : |2*(q.1-p.1) + (q.2-p.2)| ≤ 2*|q.1-p.1| + |q.2-p.2| := by
                refine (abs_add_le _ _).trans (le_of_eq ?_)
                rw [abs_mul]; norm_num
              linarith
          _ ≤ |2*p.1+p.2| + δ := by linarith
          _ ≤ 3 := by linarith
      · have e : q.1 + 2*q.2 = (p.1+2*p.2) + ((q.1-p.1) + 2*(q.2-p.2)) := by ring
        rw [e]
        calc |(p.1+2*p.2) + ((q.1-p.1) + 2*(q.2-p.2))|
            ≤ |p.1+2*p.2| + |(q.1-p.1) + 2*(q.2-p.2)| := abs_add_le _ _
          _ ≤ |p.1+2*p.2| + (|q.1-p.1| + 2*|q.2-p.2|) := by
              have h2' : |(q.1-p.1) + 2*(q.2-p.2)| ≤ |q.1-p.1| + 2*|q.2-p.2| := by
                refine (abs_add_le _ _).trans (le_of_eq ?_)
                rw [abs_mul]; norm_num
              linarith
          _ ≤ |p.1+2*p.2| + δ := by linarith
          _ ≤ 3 := by linarith
      · have e : q.1 - q.2 = (p.1-p.2) + ((q.1-p.1) - (q.2-p.2)) := by ring
        rw [e]
        calc |(p.1-p.2) + ((q.1-p.1) - (q.2-p.2))|
            ≤ |p.1-p.2| + |(q.1-p.1) - (q.2-p.2)| := abs_add_le _ _
          _ ≤ |p.1-p.2| + (|q.1-p.1| + |q.2-p.2|) := by
              have := abs_sub_le_add (q.1-p.1) (q.2-p.2); linarith
          _ ≤ |p.1-p.2| + δ := by linarith
          _ ≤ 3 := by linarith
    exact mem_interior_iff_mem_nhds.mpr
      (Filter.mem_of_superset (Metric.ball_mem_nhds p (by linarith)) hsub)

theorem hexReg_frontier : frontier hexReg = hexReg \ hexRegOpen := by
  rw [frontier, hexReg_closed.closure_eq, hexReg_interior]

theorem hexReg_zero_mem_interior : (0 : Pt) ∈ interior hexReg := by
  rw [hexReg_interior]
  simp only [hexRegOpen, mem_ofPred_eq]
  norm_num

theorem hexReg_closure_interior : closure (interior hexReg) = hexReg := by
  rw [hexReg_convex.closure_interior_eq_closure_of_nonempty_interior ⟨0, hexReg_zero_mem_interior⟩,
    hexReg_closed.closure_eq]

theorem windowBox_convex : Convex ℝ (windowBox 1 : Set Pt) := convex_Icc _ _

theorem windowBox_interior_nonempty : (interior (windowBox 1 : Set Pt)).Nonempty := by
  refine ⟨0, mem_interior_iff_mem_nhds.mpr (Filter.mem_of_superset
    (Metric.ball_mem_nhds (0 : Pt) one_pos) ?_)⟩
  intro p hp
  rw [Metric.mem_ball, Prod.dist_eq, Real.dist_eq, Real.dist_eq] at hp
  simp only [Prod.fst_zero, Prod.snd_zero, sub_zero, max_lt_iff] at hp
  have h1 := abs_lt.1 hp.1
  have h2 := abs_lt.1 hp.2
  simp only [windowBox, mem_Icc, Prod.le_def]
  norm_num
  exact ⟨⟨by linarith, by linarith⟩, ⟨by linarith, by linarith⟩⟩

theorem windowBox_bounded : Bornology.IsBounded (windowBox 1 : Set Pt) := by
  refine (Metric.isBounded_closedBall (x := (0 : Pt)) (r := 2)).subset ?_
  intro p hp
  simp only [windowBox, mem_Icc, Prod.le_def] at hp
  norm_num at hp
  rw [Metric.mem_closedBall, Prod.dist_eq, Real.dist_eq, Real.dist_eq]
  simp only [Prod.fst_zero, Prod.snd_zero, sub_zero, max_le_iff]
  refine ⟨?_, ?_⟩ <;> rw [abs_le] <;> constructor <;> linarith [hp.1.1, hp.1.2, hp.2.1, hp.2.2]

theorem hexReg_closedDisk : Nonempty (hexReg ≃ₜ ↥(windowBox 1)) := by
  obtain ⟨e, -, h2, -⟩ := exists_homeomorph_image_eq (s := hexReg) (t := (windowBox 1 : Set Pt))
    hexReg_convex ⟨0, hexReg_zero_mem_interior⟩
    ((NormedSpace.isVonNBounded_iff ℝ).mpr hexReg_bounded)
    windowBox_convex windowBox_interior_nonempty
    ((NormedSpace.isVonNBounded_iff ℝ).mpr windowBox_bounded)
  have himg : e '' hexReg = (windowBox 1 : Set Pt) := by
    have h := h2
    simp only [windowBox] at h ⊢
    rwa [hexReg_closed.closure_eq, isClosed_Icc.closure_eq] at h
  have hf : ∀ x : ↥hexReg, e (x : Pt) ∈ (windowBox 1 : Set Pt) := by
    intro x
    rw [← himg]
    exact mem_image_of_mem e x.2
  have hg : ∀ y : ↥(windowBox 1), e.symm (y : Pt) ∈ hexReg := by
    intro y
    have hy : (y : Pt) ∈ e '' hexReg := by rw [himg]; exact y.2
    obtain ⟨x, hx, hxe⟩ := hy
    rw [← hxe]
    simpa using hx
  refine ⟨{ toFun := fun x => ⟨e x, hf x⟩
            invFun := fun y => ⟨e.symm y, hg y⟩
            left_inv := fun x => Subtype.ext (by simp)
            right_inv := fun y => Subtype.ext (by simp)
            continuous_toFun := Continuous.subtype_mk
              (e.continuous.comp continuous_subtype_val) hf
            continuous_invFun := Continuous.subtype_mk
              (e.symm.continuous.comp continuous_subtype_val) hg }⟩

lemma finRotate_six : ∀ i : Fin 6, finRotate 6 i = i + 1 := by decide

lemma hexV_rot (i : Fin 6) : hexV (finRotate 6 i) = hexV (i + 1) := by rw [finRotate_six]

lemma mem_segment_iff (a b p : Pt) :
    p ∈ segment ℝ a b ↔ ∃ t ∈ Icc (0:ℝ) 1, (1-t) • a + t • b = p := by
  rw [segment_eq_image_lineMap]
  constructor
  · rintro ⟨t, ht, rfl⟩
    exact ⟨t, ht, by rw [AffineMap.lineMap_apply_module]⟩
  · rintro ⟨t, ht, h⟩
    exact ⟨t, ht, by rw [AffineMap.lineMap_apply_module, h]⟩

lemma hexV_mem (i : Fin 6) : hexV i ∈ hexReg := by
  fin_cases i <;> simp only [hexV, hexReg, mem_ofPred_eq] <;> norm_num

lemma edge_subset_frontier (i : Fin 6) :
    segment ℝ (hexV i) (hexV (i + 1)) ⊆ hexReg \ hexRegOpen := by
  intro p hp
  refine ⟨hexReg_convex.segment_subset (hexV_mem i) (hexV_mem (i+1)) hp, ?_⟩
  rw [mem_segment_iff] at hp
  obtain ⟨t, ht, hpt⟩ := hp
  fin_cases i
  · have hx : p.1 = 1 + t := by
      rw [← hpt]; simp [hexV]; ring
    have hy : p.2 = 1 - 2*t := by
      rw [← hpt]; simp [hexV]; ring
    intro hopen
    simp only [hexRegOpen, mem_ofPred_eq] at hopen
    rw [show 2*p.1 + p.2 = 3 by rw [hx, hy]; ring] at hopen
    norm_num at hopen
  · have hx : p.1 = 2 - t := by
      rw [← hpt]; simp [hexV]; ring
    have hy : p.2 = -1 - t := by
      rw [← hpt]; simp [hexV]; ring
    intro hopen
    simp only [hexRegOpen, mem_ofPred_eq] at hopen
    rw [show p.1 - p.2 = 3 by rw [hx, hy]; ring] at hopen
    norm_num at hopen
  · have hx : p.1 = 1 - 2*t := by
      rw [← hpt]; simp [hexV]; ring
    have hy : p.2 = -2 + t := by
      rw [← hpt]; simp [hexV]; ring
    intro hopen
    simp only [hexRegOpen, mem_ofPred_eq] at hopen
    rw [show p.1 + 2*p.2 = -3 by rw [hx, hy]; ring] at hopen
    norm_num at hopen
  · have hx : p.1 = -1 - t := by
      rw [← hpt]; simp [hexV]; ring
    have hy : p.2 = -1 + 2*t := by
      rw [← hpt]; simp [hexV]; ring
    intro hopen
    simp only [hexRegOpen, mem_ofPred_eq] at hopen
    rw [show 2*p.1 + p.2 = -3 by rw [hx, hy]; ring] at hopen
    norm_num at hopen
  · have hx : p.1 = -2 + t := by
      rw [← hpt]; simp [hexV]; ring
    have hy : p.2 = 1 + t := by
      rw [← hpt]; simp [hexV]; ring
    intro hopen
    simp only [hexRegOpen, mem_ofPred_eq] at hopen
    rw [show p.1 - p.2 = -3 by rw [hx, hy]; ring] at hopen
    norm_num at hopen
  · have hx : p.1 = -1 + 2*t := by
      rw [← hpt]; simp [hexV]; ring
    have hy : p.2 = 2 - t := by
      rw [← hpt]; simp [hexV]; ring
    intro hopen
    simp only [hexRegOpen, mem_ofPred_eq] at hopen
    rw [show p.1 + 2*p.2 = 3 by rw [hx, hy]; ring] at hopen
    norm_num at hopen

lemma frontier_subset_edges :
    hexReg \ hexRegOpen ⊆ ⋃ i : Fin 6, segment ℝ (hexV i) (hexV (i + 1)) := by
  rintro p ⟨hp, hnopen⟩
  simp only [hexReg, mem_ofPred_eq] at hp
  obtain ⟨h1, h2, h3⟩ := hp
  simp only [hexRegOpen, mem_ofPred_eq] at hnopen
  obtain ⟨h1a, h1b⟩ := abs_le.1 h1
  obtain ⟨h2a, h2b⟩ := abs_le.1 h2
  obtain ⟨h3a, h3b⟩ := abs_le.1 h3
  have hcases : |2*p.1 + p.2| = 3 ∨ |p.1 + 2*p.2| = 3 ∨ |p.1 - p.2| = 3 := by
    by_contra h
    simp only [not_or] at h
    exact hnopen ⟨lt_of_le_of_ne h1 h.1, lt_of_le_of_ne h2 h.2.1,
      lt_of_le_of_ne h3 h.2.2⟩
  rcases hcases with hL1 | hL2 | hL3
  · rcases (abs_eq (by norm_num : (0:ℝ) ≤ 3)).1 hL1 with h | h
    · refine mem_iUnion.2 ⟨⟨0, by norm_num⟩, ?_⟩
      rw [mem_segment_iff]
      refine ⟨p.1 - 1, ⟨by linarith, by linarith⟩, ?_⟩
      ext <;> simp [hexV, smul_eq_mul] <;> linarith
    · refine mem_iUnion.2 ⟨⟨3, by norm_num⟩, ?_⟩
      rw [mem_segment_iff]
      refine ⟨-1 - p.1, ⟨by linarith, by linarith⟩, ?_⟩
      ext <;> simp [hexV, smul_eq_mul] <;> linarith
  · rcases (abs_eq (by norm_num : (0:ℝ) ≤ 3)).1 hL2 with h | h
    · refine mem_iUnion.2 ⟨⟨5, by norm_num⟩, ?_⟩
      rw [mem_segment_iff]
      refine ⟨(p.1 + 1)/2, ⟨by linarith, by linarith⟩, ?_⟩
      ext <;> simp [hexV, smul_eq_mul] <;> linarith
    · refine mem_iUnion.2 ⟨⟨2, by norm_num⟩, ?_⟩
      rw [mem_segment_iff]
      refine ⟨(1 - p.1)/2, ⟨by linarith, by linarith⟩, ?_⟩
      ext <;> simp [hexV, smul_eq_mul] <;> linarith
  · rcases (abs_eq (by norm_num : (0:ℝ) ≤ 3)).1 hL3 with h | h
    · refine mem_iUnion.2 ⟨⟨1, by norm_num⟩, ?_⟩
      rw [mem_segment_iff]
      refine ⟨2 - p.1, ⟨by linarith, by linarith⟩, ?_⟩
      ext <;> simp [hexV, smul_eq_mul] <;> linarith
    · refine mem_iUnion.2 ⟨⟨4, by norm_num⟩, ?_⟩
      rw [mem_segment_iff]
      refine ⟨p.1 + 2, ⟨by linarith, by linarith⟩, ?_⟩
      ext <;> simp [hexV, smul_eq_mul] <;> linarith

theorem hexReg_boundary : frontier hexReg = hexPoly.boundary ℝ := by
  rw [hexReg_frontier]
  apply Subset.antisymm
  · intro p hp
    have h := frontier_subset_edges hp
    simpa only [mem_iUnion, Polygon.boundary, Polygon.edgeSet, hexPoly,
      affineSegment_eq_segment, hexV_rot] using h
  · intro p hp
    simp only [mem_iUnion, Polygon.boundary, Polygon.edgeSet, hexPoly,
      affineSegment_eq_segment, hexV_rot] at hp
    obtain ⟨i, hi⟩ := hp
    exact edge_subset_frontier i hi

def hexTile : Tile where
  sideCount := 6
  atLeastThree := by norm_num
  polygon := hexPoly
  distinctCorners := hexV_injective
  genuineCorners := hexV_genuine
  region := hexReg
  closedDisk := hexReg_closedDisk
  regularRegion := hexReg_closure_interior
  boundaryEq := hexReg_boundary

def dodecVq : Fin 12 → ℚ × ℚ :=
  ![(-5/4,-1/2), (-1/2,-5/4), (1/2,-7/4), (5/4,-7/4), (7/4,-5/4), (7/4,-1/2),
    (5/4,1/2), (1/2,5/4), (-1/2,7/4), (-5/4,7/4), (-7/4,5/4), (-7/4,1/2)]

def dodecV (i : Fin 12) : Pt := ((dodecVq i).1, (dodecVq i).2)

def dodecPoly : Polygon Pt 12 := ⟨dodecV⟩

lemma dodecVq_injective : Function.Injective dodecVq := by
  intro i j h
  fin_cases i <;> fin_cases j <;> simp_all [dodecVq] <;> norm_num at h

lemma dodecV_injective : Function.Injective dodecV := by
  intro i j h
  have h1 : (dodecVq i).1 = (dodecVq j).1 := by
    have hh := congrArg Prod.fst h
    simp only [dodecV] at hh
    exact_mod_cast hh
  have h2 : (dodecVq i).2 = (dodecVq j).2 := by
    have hh := congrArg Prod.snd h
    simp only [dodecV] at hh
    exact_mod_cast hh
  exact dodecVq_injective (Prod.ext h1 h2)

lemma finRotate_twelve : ∀ i : Fin 12, finRotate 12 i = i + 1 := by decide

lemma dodecV_rot (i : Fin 12) : dodecV (finRotate 12 i) = dodecV (i + 1) := by
  rw [finRotate_twelve]

lemma dodecV_genuine : ∀ i : Fin 12, ¬ Collinear ℝ
    ({dodecV i, dodecV (finRotate 12 i), dodecV (finRotate 12 (finRotate 12 i))} : Set Pt) := by
  intro i
  fin_cases i <;>
    (intro h; have := collinear_det_zero h; simp [dodecV, dodecVq] at this; norm_num at this)

def dodecReg : Set Pt := {p | |2*p.1 + p.2| ≤ 3 ∧ |p.1 + 2*p.2| ≤ 3 ∧ |p.1 - p.2| ≤ 3 ∧
  |p.1| ≤ 7/4 ∧ |p.2| ≤ 7/4 ∧ |p.1 + p.2| ≤ 7/4}

def dodecOpen : Set Pt := {p | |2*p.1 + p.2| < 3 ∧ |p.1 + 2*p.2| < 3 ∧ |p.1 - p.2| < 3 ∧
  |p.1| < 7/4 ∧ |p.2| < 7/4 ∧ |p.1 + p.2| < 7/4}

theorem dodecReg_convex : Convex ℝ dodecReg := by
  intro p hp q hq s t hs ht hst
  simp only [dodecReg, mem_ofPred_eq] at hp hq ⊢
  obtain ⟨hp1, hp2, hp3, hp4, hp5, hp6⟩ := hp
  obtain ⟨hq1, hq2, hq3, hq4, hq5, hq6⟩ := hq
  have hsp : ∀ x : ℝ, s * |x| = |s * x| := by
    intro x; rw [abs_mul, abs_of_nonneg hs]
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
  · have e : 2*(s • p + t • q).1 + (s • p + t • q).2 = s*(2*p.1+p.2) + t*(2*q.1+q.2) := by
      simp only [Prod.fst_add, Prod.snd_add, Prod.smul_fst, Prod.smul_snd, smul_eq_mul]; ring
    rw [e]
    calc |s*(2*p.1+p.2) + t*(2*q.1+q.2)|
        ≤ |s*(2*p.1+p.2)| + |t*(2*q.1+q.2)| := abs_add_le _ _
      _ = s * |2*p.1+p.2| + t * |2*q.1+q.2| := by
          rw [abs_mul, abs_mul, abs_of_nonneg hs, abs_of_nonneg ht]
      _ ≤ s * 3 + t * 3 := by
          apply add_le_add
          · exact mul_le_mul_of_nonneg_left hp1 hs
          · exact mul_le_mul_of_nonneg_left hq1 ht
      _ = 3 := by rw [← add_mul, hst, one_mul]
  · have e : (s • p + t • q).1 + 2*(s • p + t • q).2 = s*(p.1+2*p.2) + t*(q.1+2*q.2) := by
      simp only [Prod.fst_add, Prod.snd_add, Prod.smul_fst, Prod.smul_snd, smul_eq_mul]; ring
    rw [e]
    calc |s*(p.1+2*p.2) + t*(q.1+2*q.2)|
        ≤ |s*(p.1+2*p.2)| + |t*(q.1+2*q.2)| := abs_add_le _ _
      _ = s * |p.1+2*p.2| + t * |q.1+2*q.2| := by
          rw [abs_mul, abs_mul, abs_of_nonneg hs, abs_of_nonneg ht]
      _ ≤ s * 3 + t * 3 := by
          apply add_le_add
          · exact mul_le_mul_of_nonneg_left hp2 hs
          · exact mul_le_mul_of_nonneg_left hq2 ht
      _ = 3 := by rw [← add_mul, hst, one_mul]
  · have e : (s • p + t • q).1 - (s • p + t • q).2 = s*(p.1-p.2) + t*(q.1-q.2) := by
      simp only [Prod.fst_add, Prod.snd_add, Prod.smul_fst, Prod.smul_snd, smul_eq_mul]; ring
    rw [e]
    calc |s*(p.1-p.2) + t*(q.1-q.2)|
        ≤ |s*(p.1-p.2)| + |t*(q.1-q.2)| := abs_add_le _ _
      _ = s * |p.1-p.2| + t * |q.1-q.2| := by
          rw [abs_mul, abs_mul, abs_of_nonneg hs, abs_of_nonneg ht]
      _ ≤ s * 3 + t * 3 := by
          apply add_le_add
          · exact mul_le_mul_of_nonneg_left hp3 hs
          · exact mul_le_mul_of_nonneg_left hq3 ht
      _ = 3 := by rw [← add_mul, hst, one_mul]
  · have e : (s • p + t • q).1 = s*(p.1) + t*(q.1) := by
      simp only [Prod.fst_add, Prod.smul_fst, smul_eq_mul]
    rw [e]
    calc |s*(p.1) + t*(q.1)|
        ≤ |s*(p.1)| + |t*(q.1)| := abs_add_le _ _
      _ = s * |p.1| + t * |q.1| := by
          rw [abs_mul, abs_mul, abs_of_nonneg hs, abs_of_nonneg ht]
      _ ≤ s * (7/4) + t * (7/4) := by
          apply add_le_add
          · exact mul_le_mul_of_nonneg_left hp4 hs
          · exact mul_le_mul_of_nonneg_left hq4 ht
      _ = 7/4 := by rw [← add_mul, hst, one_mul]
  · have e : (s • p + t • q).2 = s*(p.2) + t*(q.2) := by
      simp only [Prod.snd_add, Prod.smul_snd, smul_eq_mul]
    rw [e]
    calc |s*(p.2) + t*(q.2)|
        ≤ |s*(p.2)| + |t*(q.2)| := abs_add_le _ _
      _ = s * |p.2| + t * |q.2| := by
          rw [abs_mul, abs_mul, abs_of_nonneg hs, abs_of_nonneg ht]
      _ ≤ s * (7/4) + t * (7/4) := by
          apply add_le_add
          · exact mul_le_mul_of_nonneg_left hp5 hs
          · exact mul_le_mul_of_nonneg_left hq5 ht
      _ = 7/4 := by rw [← add_mul, hst, one_mul]
  · have e : (s • p + t • q).1 + (s • p + t • q).2 = s*(p.1+p.2) + t*(q.1+q.2) := by
      simp only [Prod.fst_add, Prod.snd_add, Prod.smul_fst, Prod.smul_snd, smul_eq_mul]; ring
    rw [e]
    calc |s*(p.1+p.2) + t*(q.1+q.2)|
        ≤ |s*(p.1+p.2)| + |t*(q.1+q.2)| := abs_add_le _ _
      _ = s * |p.1+p.2| + t * |q.1+q.2| := by
          rw [abs_mul, abs_mul, abs_of_nonneg hs, abs_of_nonneg ht]
      _ ≤ s * (7/4) + t * (7/4) := by
          apply add_le_add
          · exact mul_le_mul_of_nonneg_left hp6 hs
          · exact mul_le_mul_of_nonneg_left hq6 ht
      _ = 7/4 := by rw [← add_mul, hst, one_mul]

theorem dodecReg_closed : IsClosed dodecReg := by
  have hcont : Continuous fun p : Pt =>
      (|2*p.1+p.2|, |p.1+2*p.2|, |p.1-p.2|, |p.1|, |p.2|, |p.1+p.2|) := by fun_prop
  have h : dodecReg = (fun p : Pt =>
      (|2*p.1+p.2|, |p.1+2*p.2|, |p.1-p.2|, |p.1|, |p.2|, |p.1+p.2|)) ⁻¹'
      Set.Iic (3, 3, 3, 7/4, 7/4, 7/4) := by
    ext p
    simp only [dodecReg, mem_ofPred_eq, mem_preimage, mem_Iic, Prod.le_def]
  rw [h]
  exact isClosed_Iic.preimage hcont

theorem dodecReg_bounded : Bornology.IsBounded dodecReg := by
  refine (Metric.isBounded_closedBall (x := (0 : Pt)) (r := 7/4)).subset ?_
  intro p hp
  simp only [dodecReg, mem_ofPred_eq] at hp
  obtain ⟨h1, h2, h3, h4, h5, h6⟩ := hp
  obtain ⟨h4a, h4b⟩ := abs_le.1 h4
  obtain ⟨h5a, h5b⟩ := abs_le.1 h5
  rw [Metric.mem_closedBall, Prod.dist_eq, Real.dist_eq, Real.dist_eq]
  simp only [Prod.fst_zero, Prod.snd_zero, sub_zero, max_le_iff]
  exact ⟨by linarith, by linarith⟩

private lemma shift_bound {m n δ : ℝ} (hmn : |m| + |n| ≤ 3) {a b : ℝ}
    (ha : |a| < δ/3) (hb : |b| < δ/3) (hδ : 0 ≤ δ) : |m*a + n*b| ≤ δ := by
  have h1 : |m*a| ≤ |m| * (δ/3) := by
    rw [abs_mul]; exact mul_le_mul_of_nonneg_left (le_of_lt ha) (abs_nonneg m)
  have h2 : |n*b| ≤ |n| * (δ/3) := by
    rw [abs_mul]; exact mul_le_mul_of_nonneg_left (le_of_lt hb) (abs_nonneg n)
  calc |m*a + n*b| ≤ |m*a| + |n*b| := abs_add_le _ _
    _ ≤ |m| * (δ/3) + |n| * (δ/3) := add_le_add h1 h2
    _ = (|m|+|n|) * (δ/3) := by ring
    _ ≤ 3 * (δ/3) := by
        apply mul_le_mul_of_nonneg_right hmn; linarith
    _ = δ := by ring

theorem dodecReg_interior : interior dodecReg = dodecOpen := by
  apply Subset.antisymm
  · intro p hp
    have hpR : p ∈ dodecReg := interior_subset hp
    simp only [dodecReg, mem_ofPred_eq] at hpR
    obtain ⟨h1, h2, h3, h4, h5, h6⟩ := hpR
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
    · by_contra hlt
      refine push_out (c := 3) (m := 2) (n := 1) (by norm_num) (S := dodecReg) ?_ hp
        (v := (1/2, 0)) (by norm_num) ?_
      · intro q hq; simpa using hq.1
      · simpa using (le_antisymm h1 (not_lt.1 hlt))
    · by_contra hlt
      refine push_out (c := 3) (m := 1) (n := 2) (by norm_num) (S := dodecReg) ?_ hp
        (v := (0, 1/2)) (by norm_num) ?_
      · intro q hq; simpa using hq.2.1
      · simpa using (le_antisymm h2 (not_lt.1 hlt))
    · by_contra hlt
      refine push_out (c := 3) (m := 1) (n := -1) (by norm_num) (S := dodecReg) ?_ hp
        (v := (1, 0)) (by norm_num) ?_
      · intro q hq
        have h' : |(1:ℝ)*q.1 + (-1)*q.2| ≤ 3 := by
          rw [show (1:ℝ)*q.1 + (-1)*q.2 = q.1 - q.2 by ring]; exact hq.2.2.1
        exact h'
      · have h' : |(1:ℝ)*p.1 + (-1)*p.2| = 3 := by
          rw [show (1:ℝ)*p.1 + (-1)*p.2 = p.1 - p.2 by ring]
          exact le_antisymm h3 (not_lt.1 hlt)
        exact h'
    · by_contra hlt
      refine push_out (c := 7/4) (m := 1) (n := 0) (by norm_num) (S := dodecReg) ?_ hp
        (v := (1, 0)) (by norm_num) ?_
      · intro q hq; simpa using hq.2.2.2.1
      · simpa using (le_antisymm h4 (not_lt.1 hlt))
    · by_contra hlt
      refine push_out (c := 7/4) (m := 0) (n := 1) (by norm_num) (S := dodecReg) ?_ hp
        (v := (0, 1)) (by norm_num) ?_
      · intro q hq; simpa using hq.2.2.2.2.1
      · simpa using (le_antisymm h5 (not_lt.1 hlt))
    · by_contra hlt
      refine push_out (c := 7/4) (m := 1) (n := 1) (by norm_num) (S := dodecReg) ?_ hp
        (v := (1, 0)) (by norm_num) ?_
      · intro q hq; simpa using hq.2.2.2.2.2
      · simpa using (le_antisymm h6 (not_lt.1 hlt))
  · intro p hp
    simp only [dodecOpen, mem_ofPred_eq] at hp
    obtain ⟨h1, h2, h3, h4, h5, h6⟩ := hp
    set δ : ℝ := min (3 - |2*p.1+p.2|) (min (3 - |p.1+2*p.2|)
      (min (3 - |p.1-p.2|) (min (7/4 - |p.1|) (min (7/4 - |p.2|) (7/4 - |p.1+p.2|)))))
      with hδdef
    have hδ1 : 0 < 3 - |2*p.1+p.2| := by linarith
    have hδ2 : 0 < 3 - |p.1+2*p.2| := by linarith
    have hδ3 : 0 < 3 - |p.1-p.2| := by linarith
    have hδ4 : 0 < 7/4 - |p.1| := by linarith
    have hδ5 : 0 < 7/4 - |p.2| := by linarith
    have hδ6 : 0 < 7/4 - |p.1+p.2| := by linarith
    have hδ : 0 < δ := by
      simp only [hδdef]
      exact lt_min hδ1 (lt_min hδ2 (lt_min hδ3 (lt_min hδ4 (lt_min hδ5 hδ6))))
    have hδA : δ ≤ 3 - |2*p.1+p.2| := by simp only [hδdef]; exact min_le_left _ _
    have hδB : δ ≤ 3 - |p.1+2*p.2| := by
      simp only [hδdef]; exact le_trans (min_le_right _ _) (min_le_left _ _)
    have hδC : δ ≤ 3 - |p.1-p.2| := by
      simp only [hδdef]
      exact le_trans (min_le_right _ _) (le_trans (min_le_right _ _) (min_le_left _ _))
    have hδD : δ ≤ 7/4 - |p.1| := by
      simp only [hδdef]
      exact le_trans (min_le_right _ _) (le_trans (min_le_right _ _)
        (le_trans (min_le_right _ _) (min_le_left _ _)))
    have hδE : δ ≤ 7/4 - |p.2| := by
      simp only [hδdef]
      exact le_trans (min_le_right _ _) (le_trans (min_le_right _ _)
        (le_trans (min_le_right _ _) (le_trans (min_le_right _ _) (min_le_left _ _))))
    have hδF : δ ≤ 7/4 - |p.1+p.2| := by
      simp only [hδdef]
      exact le_trans (min_le_right _ _) (le_trans (min_le_right _ _)
        (le_trans (min_le_right _ _) (le_trans (min_le_right _ _) (min_le_right _ _))))
    have hsub : Metric.ball p (δ/3) ⊆ dodecReg := by
      intro q hq
      simp only [dodecReg, mem_ofPred_eq]
      have hd : max |q.1 - p.1| |q.2 - p.2| < δ/3 := by
        simpa [Metric.mem_ball, Prod.dist_eq, Real.dist_eq] using hq
      have hd1 : |q.1 - p.1| < δ/3 := lt_of_le_of_lt (le_max_left _ _) hd
      have hd2 : |q.2 - p.2| < δ/3 := lt_of_le_of_lt (le_max_right _ _) hd
      have s21 : |2*(q.1-p.1) + 1*(q.2-p.2)| ≤ δ := shift_bound (by norm_num) hd1 hd2 hδ.le
      have s12 : |1*(q.1-p.1) + 2*(q.2-p.2)| ≤ δ := shift_bound (by norm_num) hd1 hd2 hδ.le
      have s1m1 : |1*(q.1-p.1) + (-1)*(q.2-p.2)| ≤ δ := shift_bound (by norm_num) hd1 hd2 hδ.le
      have s10 : |1*(q.1-p.1) + 0*(q.2-p.2)| ≤ δ := shift_bound (by norm_num) hd1 hd2 hδ.le
      have s01 : |0*(q.1-p.1) + 1*(q.2-p.2)| ≤ δ := shift_bound (by norm_num) hd1 hd2 hδ.le
      have s11 : |1*(q.1-p.1) + 1*(q.2-p.2)| ≤ δ := shift_bound (by norm_num) hd1 hd2 hδ.le
      refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
      · have e : 2*q.1 + q.2 = (2*p.1+p.2) + (2*(q.1-p.1) + 1*(q.2-p.2)) := by ring
        rw [e]
        calc |(2*p.1+p.2) + (2*(q.1-p.1) + 1*(q.2-p.2))|
            ≤ |2*p.1+p.2| + |2*(q.1-p.1) + 1*(q.2-p.2)| := abs_add_le _ _
          _ ≤ |2*p.1+p.2| + δ := by linarith
          _ ≤ 3 := by linarith
      · have e : q.1 + 2*q.2 = (p.1+2*p.2) + (1*(q.1-p.1) + 2*(q.2-p.2)) := by ring
        rw [e]
        calc |(p.1+2*p.2) + (1*(q.1-p.1) + 2*(q.2-p.2))|
            ≤ |p.1+2*p.2| + |1*(q.1-p.1) + 2*(q.2-p.2)| := abs_add_le _ _
          _ ≤ |p.1+2*p.2| + δ := by linarith
          _ ≤ 3 := by linarith
      · have e : q.1 - q.2 = (p.1-p.2) + (1*(q.1-p.1) + (-1)*(q.2-p.2)) := by ring
        rw [e]
        calc |(p.1-p.2) + (1*(q.1-p.1) + (-1)*(q.2-p.2))|
            ≤ |p.1-p.2| + |1*(q.1-p.1) + (-1)*(q.2-p.2)| := abs_add_le _ _
          _ ≤ |p.1-p.2| + δ := by linarith
          _ ≤ 3 := by linarith
      · have e : q.1 = p.1 + (1*(q.1-p.1) + 0*(q.2-p.2)) := by ring
        rw [e]
        calc |p.1 + (1*(q.1-p.1) + 0*(q.2-p.2))|
            ≤ |p.1| + |1*(q.1-p.1) + 0*(q.2-p.2)| := abs_add_le _ _
          _ ≤ |p.1| + δ := by linarith
          _ ≤ 7/4 := by linarith
      · have e : q.2 = p.2 + (0*(q.1-p.1) + 1*(q.2-p.2)) := by ring
        rw [e]
        calc |p.2 + (0*(q.1-p.1) + 1*(q.2-p.2))|
            ≤ |p.2| + |0*(q.1-p.1) + 1*(q.2-p.2)| := abs_add_le _ _
          _ ≤ |p.2| + δ := by linarith
          _ ≤ 7/4 := by linarith
      · have e : q.1 + q.2 = (p.1+p.2) + (1*(q.1-p.1) + 1*(q.2-p.2)) := by ring
        rw [e]
        calc |(p.1+p.2) + (1*(q.1-p.1) + 1*(q.2-p.2))|
            ≤ |p.1+p.2| + |1*(q.1-p.1) + 1*(q.2-p.2)| := abs_add_le _ _
          _ ≤ |p.1+p.2| + δ := by linarith
          _ ≤ 7/4 := by linarith
    exact mem_interior_iff_mem_nhds.mpr
      (Filter.mem_of_superset (Metric.ball_mem_nhds p (by linarith)) hsub)

theorem dodecReg_frontier : frontier dodecReg = dodecReg \ dodecOpen := by
  rw [frontier, dodecReg_closed.closure_eq, dodecReg_interior]

theorem dodecReg_zero_mem_interior : (0 : Pt) ∈ interior dodecReg := by
  rw [dodecReg_interior]
  simp only [dodecOpen, mem_ofPred_eq]
  norm_num

theorem dodecReg_closure_interior : closure (interior dodecReg) = dodecReg := by
  rw [dodecReg_convex.closure_interior_eq_closure_of_nonempty_interior
    ⟨0, dodecReg_zero_mem_interior⟩, dodecReg_closed.closure_eq]

theorem dodecReg_closedDisk : Nonempty (dodecReg ≃ₜ ↥(windowBox 1)) := by
  obtain ⟨e, -, h2, -⟩ := exists_homeomorph_image_eq (s := dodecReg) (t := (windowBox 1 : Set Pt))
    dodecReg_convex ⟨0, dodecReg_zero_mem_interior⟩
    ((NormedSpace.isVonNBounded_iff ℝ).mpr dodecReg_bounded)
    windowBox_convex windowBox_interior_nonempty
    ((NormedSpace.isVonNBounded_iff ℝ).mpr windowBox_bounded)
  have himg : e '' dodecReg = (windowBox 1 : Set Pt) := by
    have h := h2
    simp only [windowBox] at h ⊢
    rwa [dodecReg_closed.closure_eq, isClosed_Icc.closure_eq] at h
  have hf : ∀ x : ↥dodecReg, e (x : Pt) ∈ (windowBox 1 : Set Pt) := by
    intro x
    rw [← himg]
    exact mem_image_of_mem e x.2
  have hg : ∀ y : ↥(windowBox 1), e.symm (y : Pt) ∈ dodecReg := by
    intro y
    have hy : (y : Pt) ∈ e '' dodecReg := by rw [himg]; exact y.2
    obtain ⟨x, hx, hxe⟩ := hy
    rw [← hxe]
    simpa using hx
  exact ⟨{ toFun := fun x => ⟨e x, hf x⟩
           invFun := fun y => ⟨e.symm y, hg y⟩
           left_inv := fun x => Subtype.ext (by simp)
           right_inv := fun y => Subtype.ext (by simp)
           continuous_toFun := Continuous.subtype_mk
             (e.continuous.comp continuous_subtype_val) hf
           continuous_invFun := Continuous.subtype_mk
             (e.symm.continuous.comp continuous_subtype_val) hg }⟩

private lemma affine_const_on_seg {m n c : ℝ} {a b : Pt}
    (ha : m*a.1 + n*a.2 = c) (hb : m*b.1 + n*b.2 = c) :
    ∀ p ∈ segment ℝ a b, m*p.1 + n*p.2 = c := by
  intro p hp
  rw [mem_segment_iff] at hp
  obtain ⟨t, ht, hpt⟩ := hp
  rw [← hpt]
  simp only [Prod.fst_add, Prod.snd_add, Prod.smul_fst, Prod.smul_snd, smul_eq_mul]
  have e : m*((1-t)*a.1 + t*b.1) + n*((1-t)*a.2 + t*b.2)
      = (1-t)*(m*a.1 + n*a.2) + t*(m*b.1 + n*b.2) := by ring
  rw [e, ha, hb]; ring

lemma dodecV_mem (i : Fin 12) : dodecV i ∈ dodecReg := by
  fin_cases i <;> simp [dodecV, dodecVq, dodecReg] <;> norm_num

lemma dodec_edge_subset_frontier (i : Fin 12) :
    segment ℝ (dodecV i) (dodecV (i + 1)) ⊆ dodecReg \ dodecOpen := by
  fin_cases i
  · intro p hp
    refine ⟨dodecReg_convex.segment_subset (dodecV_mem 0) (dodecV_mem (0+1)) hp, ?_⟩
    have hL := affine_const_on_seg (m := 1) (n := 1) (c := -7/4)
      (a := dodecV 0) (b := dodecV (0+1))
      (by simp [dodecV, dodecVq]; try norm_num) (by simp [dodecV, dodecVq]; try norm_num)
    intro hopen
    simp only [dodecOpen, mem_ofPred_eq] at hopen
    have hlt := hopen.2.2.2.2.2
    have hE : p.1 + p.2 = -7/4 := by simpa using hL p hp
    rw [hE] at hlt
    norm_num at hlt
  · intro p hp
    refine ⟨dodecReg_convex.segment_subset (dodecV_mem 1) (dodecV_mem (1+1)) hp, ?_⟩
    have hL := affine_const_on_seg (m := 1) (n := 2) (c := -3)
      (a := dodecV 1) (b := dodecV (1+1))
      (by simp [dodecV, dodecVq]; try norm_num) (by simp [dodecV, dodecVq]; try norm_num)
    intro hopen
    simp only [dodecOpen, mem_ofPred_eq] at hopen
    have hlt := hopen.2.1
    have hE : p.1 + 2*p.2 = -3 := by simpa using hL p hp
    rw [hE] at hlt
    norm_num at hlt
  · intro p hp
    refine ⟨dodecReg_convex.segment_subset (dodecV_mem 2) (dodecV_mem (2+1)) hp, ?_⟩
    have hL := affine_const_on_seg (m := 0) (n := 1) (c := -7/4)
      (a := dodecV 2) (b := dodecV (2+1))
      (by simp [dodecV, dodecVq]; try norm_num) (by simp [dodecV, dodecVq]; try norm_num)
    intro hopen
    simp only [dodecOpen, mem_ofPred_eq] at hopen
    have hlt := hopen.2.2.2.2.1
    have hE : p.2 = -7/4 := by simpa using hL p hp
    rw [hE] at hlt
    norm_num at hlt
  · intro p hp
    refine ⟨dodecReg_convex.segment_subset (dodecV_mem 3) (dodecV_mem (3+1)) hp, ?_⟩
    have hL := affine_const_on_seg (m := 1) (n := -1) (c := 3)
      (a := dodecV 3) (b := dodecV (3+1))
      (by simp [dodecV, dodecVq]; try norm_num) (by simp [dodecV, dodecVq]; try norm_num)
    intro hopen
    simp only [dodecOpen, mem_ofPred_eq] at hopen
    have hlt := hopen.2.2.1
    have hE : p.1 - p.2 = 3 := by
      have h := hL p hp
      rw [show (1:ℝ)*p.1 + (-1)*p.2 = p.1 - p.2 by ring] at h
      exact h
    rw [hE] at hlt
    norm_num at hlt
  · intro p hp
    refine ⟨dodecReg_convex.segment_subset (dodecV_mem 4) (dodecV_mem (4+1)) hp, ?_⟩
    have hL := affine_const_on_seg (m := 1) (n := 0) (c := 7/4)
      (a := dodecV 4) (b := dodecV (4+1))
      (by simp [dodecV, dodecVq]; try norm_num) (by simp [dodecV, dodecVq]; try norm_num)
    intro hopen
    simp only [dodecOpen, mem_ofPred_eq] at hopen
    have hlt := hopen.2.2.2.1
    have hE : p.1 = 7/4 := by simpa using hL p hp
    rw [hE] at hlt
    norm_num at hlt
  · intro p hp
    refine ⟨dodecReg_convex.segment_subset (dodecV_mem 5) (dodecV_mem (5+1)) hp, ?_⟩
    have hL := affine_const_on_seg (m := 2) (n := 1) (c := 3)
      (a := dodecV 5) (b := dodecV (5+1))
      (by simp [dodecV, dodecVq]; try norm_num) (by simp [dodecV, dodecVq]; try norm_num)
    intro hopen
    simp only [dodecOpen, mem_ofPred_eq] at hopen
    have hlt := hopen.1
    have hE : 2*p.1 + p.2 = 3 := by simpa using hL p hp
    rw [hE] at hlt
    norm_num at hlt
  · intro p hp
    refine ⟨dodecReg_convex.segment_subset (dodecV_mem 6) (dodecV_mem (6+1)) hp, ?_⟩
    have hL := affine_const_on_seg (m := 1) (n := 1) (c := 7/4)
      (a := dodecV 6) (b := dodecV (6+1))
      (by simp [dodecV, dodecVq]; try norm_num) (by simp [dodecV, dodecVq]; try norm_num)
    intro hopen
    simp only [dodecOpen, mem_ofPred_eq] at hopen
    have hlt := hopen.2.2.2.2.2
    have hE : p.1 + p.2 = 7/4 := by simpa using hL p hp
    rw [hE] at hlt
    norm_num at hlt
  · intro p hp
    refine ⟨dodecReg_convex.segment_subset (dodecV_mem 7) (dodecV_mem (7+1)) hp, ?_⟩
    have hL := affine_const_on_seg (m := 1) (n := 2) (c := 3)
      (a := dodecV 7) (b := dodecV (7+1))
      (by simp [dodecV, dodecVq]; try norm_num) (by simp [dodecV, dodecVq]; try norm_num)
    intro hopen
    simp only [dodecOpen, mem_ofPred_eq] at hopen
    have hlt := hopen.2.1
    have hE : p.1 + 2*p.2 = 3 := by simpa using hL p hp
    rw [hE] at hlt
    norm_num at hlt
  · intro p hp
    refine ⟨dodecReg_convex.segment_subset (dodecV_mem 8) (dodecV_mem (8+1)) hp, ?_⟩
    have hL := affine_const_on_seg (m := 0) (n := 1) (c := 7/4)
      (a := dodecV 8) (b := dodecV (8+1))
      (by simp [dodecV, dodecVq]; try norm_num) (by simp [dodecV, dodecVq]; try norm_num)
    intro hopen
    simp only [dodecOpen, mem_ofPred_eq] at hopen
    have hlt := hopen.2.2.2.2.1
    have hE : p.2 = 7/4 := by simpa using hL p hp
    rw [hE] at hlt
    norm_num at hlt
  · intro p hp
    refine ⟨dodecReg_convex.segment_subset (dodecV_mem 9) (dodecV_mem (9+1)) hp, ?_⟩
    have hL := affine_const_on_seg (m := 1) (n := -1) (c := -3)
      (a := dodecV 9) (b := dodecV (9+1))
      (by simp [dodecV, dodecVq]; try norm_num) (by simp [dodecV, dodecVq]; try norm_num)
    intro hopen
    simp only [dodecOpen, mem_ofPred_eq] at hopen
    have hlt := hopen.2.2.1
    have hE : p.1 - p.2 = -3 := by
      have h := hL p hp
      rw [show (1:ℝ)*p.1 + (-1)*p.2 = p.1 - p.2 by ring] at h
      exact h
    rw [hE] at hlt
    norm_num at hlt
  · intro p hp
    refine ⟨dodecReg_convex.segment_subset (dodecV_mem 10) (dodecV_mem (10+1)) hp, ?_⟩
    have hL := affine_const_on_seg (m := 1) (n := 0) (c := -7/4)
      (a := dodecV 10) (b := dodecV (10+1))
      (by simp [dodecV, dodecVq]; try norm_num) (by simp [dodecV, dodecVq]; try norm_num)
    intro hopen
    simp only [dodecOpen, mem_ofPred_eq] at hopen
    have hlt := hopen.2.2.2.1
    have hE : p.1 = -7/4 := by simpa using hL p hp
    rw [hE] at hlt
    norm_num at hlt
  · intro p hp
    refine ⟨dodecReg_convex.segment_subset (dodecV_mem 11) (dodecV_mem (11+1)) hp, ?_⟩
    have hL := affine_const_on_seg (m := 2) (n := 1) (c := -3)
      (a := dodecV 11) (b := dodecV (11+1))
      (by simp [dodecV, dodecVq]; try norm_num) (by simp [dodecV, dodecVq]; try norm_num)
    intro hopen
    simp only [dodecOpen, mem_ofPred_eq] at hopen
    have hlt := hopen.1
    have hE : 2*p.1 + p.2 = -3 := by simpa using hL p hp
    rw [hE] at hlt
    norm_num at hlt

lemma dodec_frontier_subset_edges :
    dodecReg \ dodecOpen ⊆ ⋃ i : Fin 12, segment ℝ (dodecV i) (dodecV (i + 1)) := by
  rintro p ⟨hp, hnopen⟩
  simp only [dodecReg, mem_ofPred_eq] at hp
  obtain ⟨h1, h2, h3, h4, h5, h6⟩ := hp
  simp only [dodecOpen, mem_ofPred_eq] at hnopen
  obtain ⟨h1a, h1b⟩ := abs_le.1 h1
  obtain ⟨h2a, h2b⟩ := abs_le.1 h2
  obtain ⟨h3a, h3b⟩ := abs_le.1 h3
  obtain ⟨h4a, h4b⟩ := abs_le.1 h4
  obtain ⟨h5a, h5b⟩ := abs_le.1 h5
  obtain ⟨h6a, h6b⟩ := abs_le.1 h6
  have hcases : |2*p.1 + p.2| = 3 ∨ |p.1 + 2*p.2| = 3 ∨ |p.1 - p.2| = 3 ∨
      |p.1| = 7/4 ∨ |p.2| = 7/4 ∨ |p.1 + p.2| = 7/4 := by
    by_contra hh
    simp only [not_or] at hh
    exact hnopen ⟨lt_of_le_of_ne h1 hh.1, lt_of_le_of_ne h2 hh.2.1,
      lt_of_le_of_ne h3 hh.2.2.1, lt_of_le_of_ne h4 hh.2.2.2.1,
      lt_of_le_of_ne h5 hh.2.2.2.2.1, lt_of_le_of_ne h6 hh.2.2.2.2.2⟩
  rcases hcases with hL1 | hL2 | hL3 | hL4 | hL5 | hL6
  · rcases (abs_eq (by norm_num : (0:ℝ) ≤ 3)).1 hL1 with h | h
    · refine mem_iUnion.2 ⟨⟨5, by norm_num⟩, ?_⟩
      rw [mem_segment_iff]
      refine ⟨-2*p.1 + 7/2, ?_, ?_⟩
      · constructor <;> linarith
      · ext <;> simp [dodecV, dodecVq] <;> linarith
    · refine mem_iUnion.2 ⟨⟨11, by norm_num⟩, ?_⟩
      rw [mem_segment_iff]
      refine ⟨2*p.1 + 7/2, ?_, ?_⟩
      · constructor <;> linarith
      · ext <;> simp [dodecV, dodecVq] <;> linarith
  · rcases (abs_eq (by norm_num : (0:ℝ) ≤ 3)).1 hL2 with h | h
    · refine mem_iUnion.2 ⟨⟨7, by norm_num⟩, ?_⟩
      rw [mem_segment_iff]
      refine ⟨-p.1 + 1/2, ?_, ?_⟩
      · constructor <;> linarith
      · ext <;> simp [dodecV, dodecVq] <;> linarith
    · refine mem_iUnion.2 ⟨⟨1, by norm_num⟩, ?_⟩
      rw [mem_segment_iff]
      refine ⟨p.1 + 1/2, ?_, ?_⟩
      · constructor <;> linarith
      · ext <;> simp [dodecV, dodecVq] <;> linarith
  · rcases (abs_eq (by norm_num : (0:ℝ) ≤ 3)).1 hL3 with h | h
    · refine mem_iUnion.2 ⟨⟨3, by norm_num⟩, ?_⟩
      rw [mem_segment_iff]
      refine ⟨2*p.1 - 5/2, ?_, ?_⟩
      · constructor <;> linarith
      · ext <;> simp [dodecV, dodecVq] <;> linarith
    · refine mem_iUnion.2 ⟨⟨9, by norm_num⟩, ?_⟩
      rw [mem_segment_iff]
      refine ⟨-2*p.1 - 5/2, ?_, ?_⟩
      · constructor <;> linarith
      · ext <;> simp [dodecV, dodecVq] <;> linarith
  · rcases (abs_eq (by norm_num : (0:ℝ) ≤ 7/4)).1 hL4 with h | h
    · refine mem_iUnion.2 ⟨⟨4, by norm_num⟩, ?_⟩
      rw [mem_segment_iff]
      refine ⟨(4/3)*p.2 + 5/3, ?_, ?_⟩
      · constructor <;> linarith
      · ext <;> simp [dodecV, dodecVq] <;> linarith
    · refine mem_iUnion.2 ⟨⟨10, by norm_num⟩, ?_⟩
      rw [mem_segment_iff]
      refine ⟨(-4/3)*p.2 + 5/3, ?_, ?_⟩
      · constructor <;> linarith
      · ext <;> simp [dodecV, dodecVq] <;> linarith
  · rcases (abs_eq (by norm_num : (0:ℝ) ≤ 7/4)).1 hL5 with h | h
    · refine mem_iUnion.2 ⟨⟨8, by norm_num⟩, ?_⟩
      rw [mem_segment_iff]
      refine ⟨(-4/3)*p.1 - 2/3, ?_, ?_⟩
      · constructor <;> linarith
      · ext <;> simp [dodecV, dodecVq] <;> linarith
    · refine mem_iUnion.2 ⟨⟨2, by norm_num⟩, ?_⟩
      rw [mem_segment_iff]
      refine ⟨(4/3)*p.1 - 2/3, ?_, ?_⟩
      · constructor <;> linarith
      · ext <;> simp [dodecV, dodecVq] <;> linarith
  · rcases (abs_eq (by norm_num : (0:ℝ) ≤ 7/4)).1 hL6 with h | h
    · refine mem_iUnion.2 ⟨⟨6, by norm_num⟩, ?_⟩
      rw [mem_segment_iff]
      refine ⟨(-4/3)*p.1 + 5/3, ?_, ?_⟩
      · constructor <;> linarith
      · ext <;> simp [dodecV, dodecVq] <;> linarith
    · refine mem_iUnion.2 ⟨⟨0, by norm_num⟩, ?_⟩
      rw [mem_segment_iff]
      refine ⟨(4/3)*p.1 + 5/3, ?_, ?_⟩
      · constructor <;> linarith
      · ext <;> simp [dodecV, dodecVq] <;> linarith

theorem dodecReg_boundary : frontier dodecReg = dodecPoly.boundary ℝ := by
  rw [dodecReg_frontier]
  apply Subset.antisymm
  · intro p hp
    have h := dodec_frontier_subset_edges hp
    simpa only [mem_iUnion, Polygon.boundary, Polygon.edgeSet, dodecPoly,
      affineSegment_eq_segment, dodecV_rot] using h
  · intro p hp
    simp only [mem_iUnion, Polygon.boundary, Polygon.edgeSet, dodecPoly,
      affineSegment_eq_segment, dodecV_rot] at hp
    obtain ⟨i, hi⟩ := hp
    exact dodec_edge_subset_frontier i hi

def dodecTile : Tile where
  sideCount := 12
  atLeastThree := by norm_num
  polygon := dodecPoly
  distinctCorners := dodecV_injective
  genuineCorners := dodecV_genuine
  region := dodecReg
  closedDisk := dodecReg_closedDisk
  regularRegion := dodecReg_closure_interior
  boundaryEq := dodecReg_boundary

private lemma push_out_le {c m n : ℝ} {S : Set Pt}
    (hS : S ⊆ {q : Pt | m*q.1 + n*q.2 ≤ c}) {p : Pt} (hint : p ∈ interior S)
    {v : Pt} (hv : 0 < m*v.1 + n*v.2) (heq : m*p.1 + n*p.2 = c) : False := by
  obtain ⟨ε, hε, hball⟩ := Metric.isOpen_iff.1 isOpen_interior p hint
  set K : ℝ := |v.1| + |v.2| + 1 with hK
  have hKpos : 0 < K := by have a := abs_nonneg v.1; have b := abs_nonneg v.2; simp only [hK]; linarith
  have hvK1 : |v.1| ≤ K := by simp only [hK]; linarith [abs_nonneg v.2]
  have hvK2 : |v.2| ≤ K := by simp only [hK]; linarith [abs_nonneg v.1]
  set δ : ℝ := ε / (2*K) with hδ
  have hδpos : 0 < δ := by simp only [hδ]; positivity
  have hδK : δ * K = ε/2 := by simp only [hδ]; field_simp
  set q : Pt := (p.1 + δ*v.1, p.2 + δ*v.2) with hq
  have hmem : q ∈ Metric.ball p ε := by
    rw [Metric.mem_ball, Prod.dist_eq, Real.dist_eq, Real.dist_eq]
    have e1 : q.1 - p.1 = δ*v.1 := by simp only [hq]; ring
    have e2 : q.2 - p.2 = δ*v.2 := by simp only [hq]; ring
    rw [e1, e2]
    refine max_lt ?_ ?_
    · have hh : |δ * v.1| = δ * |v.1| := by rw [abs_mul, abs_of_pos hδpos]
      rw [hh]; nlinarith
    · have hh : |δ * v.2| = δ * |v.2| := by rw [abs_mul, abs_of_pos hδpos]
      rw [hh]; nlinarith
  have hb : m*q.1 + n*q.2 ≤ c := hS (interior_subset (hball hmem))
  have eL : m*q.1 + n*q.2 = (m*p.1 + n*p.2) + δ*(m*v.1 + n*v.2) := by
    simp only [hq]; ring
  rw [eL, heq] at hb
  have : 0 < δ*(m*v.1 + n*v.2) := by nlinarith
  linarith

noncomputable def triV : Fin 3 → Pt := ![⟨5/4,1/2⟩, ⟨5/4,5/4⟩, ⟨1/2,5/4⟩]

noncomputable def triPoly : Polygon Pt 3 := ⟨triV⟩

lemma triV_injective : Function.Injective triV := by
  intro i j h
  fin_cases i <;> fin_cases j <;> simp_all [triV] <;> norm_num at h

lemma triV_genuine : ∀ i : Fin 3, ¬ Collinear ℝ
    ({triV i, triV (finRotate 3 i), triV (finRotate 3 (finRotate 3 i))} : Set Pt) := by
  intro i
  fin_cases i <;>
    (intro h; have := collinear_det_zero h; simp [triV] at this; norm_num at this)

def triReg : Set Pt := {p | p.1 ≤ 5/4 ∧ p.2 ≤ 5/4 ∧ 7/4 ≤ p.1 + p.2}

def triOpen : Set Pt := {p | p.1 < 5/4 ∧ p.2 < 5/4 ∧ 7/4 < p.1 + p.2}

theorem triReg_convex : Convex ℝ triReg := by
  intro p hp q hq s t hs ht hst
  simp only [triReg, mem_ofPred_eq] at hp hq ⊢
  obtain ⟨hp1, hp2, hp3⟩ := hp
  obtain ⟨hq1, hq2, hq3⟩ := hq
  have e1 : (s • p + t • q).1 = s*p.1 + t*q.1 := by
    simp only [Prod.fst_add, Prod.smul_fst, smul_eq_mul]
  have e2 : (s • p + t • q).2 = s*p.2 + t*q.2 := by
    simp only [Prod.snd_add, Prod.smul_snd, smul_eq_mul]
  refine ⟨?_, ?_, ?_⟩
  · rw [e1]; nlinarith
  · rw [e2]; nlinarith
  · rw [show (s • p + t • q).1 + (s • p + t • q).2 = s*(p.1+p.2) + t*(q.1+q.2) by
      rw [e1, e2]; ring]
    nlinarith

theorem triReg_closed : IsClosed triReg := by
  have hcont : Continuous fun p : Pt => (p.1, p.2, -(p.1 + p.2)) := by fun_prop
  have h : triReg = (fun p : Pt => (p.1, p.2, -(p.1 + p.2))) ⁻¹' Set.Iic (5/4, 5/4, -7/4) := by
    ext p
    simp only [triReg, mem_ofPred_eq, mem_preimage, mem_Iic, Prod.le_def]
    constructor <;> intro hp <;> refine ⟨hp.1, hp.2.1, ?_⟩ <;> linarith [hp.2.2]
  rw [h]
  exact isClosed_Iic.preimage hcont

theorem triReg_bounded : Bornology.IsBounded triReg := by
  refine (Metric.isBounded_closedBall (x := (0 : Pt)) (r := 2)).subset ?_
  intro p hp
  simp only [triReg, mem_ofPred_eq] at hp
  obtain ⟨h1, h2, h3⟩ := hp
  have hx : 1/2 ≤ p.1 := by linarith
  rw [Metric.mem_closedBall, Prod.dist_eq, Real.dist_eq, Real.dist_eq]
  simp only [Prod.fst_zero, Prod.snd_zero, sub_zero, max_le_iff]
  constructor <;> rw [abs_le] <;> constructor <;> linarith

theorem triReg_interior : interior triReg = triOpen := by
  apply Subset.antisymm
  · intro p hp
    have hpR : p ∈ triReg := interior_subset hp
    simp only [triReg, mem_ofPred_eq] at hpR
    obtain ⟨h1, h2, h3⟩ := hpR
    refine ⟨?_, ?_, ?_⟩
    · by_contra hlt
      refine push_out_le (c := 5/4) (m := 1) (n := 0) (S := triReg) ?_ hp
        (v := (1, 0)) (by norm_num) ?_
      · intro q hq; simpa using hq.1
      · simpa using (le_antisymm h1 (not_lt.1 hlt))
    · by_contra hlt
      refine push_out_le (c := 5/4) (m := 0) (n := 1) (S := triReg) ?_ hp
        (v := (0, 1)) (by norm_num) ?_
      · intro q hq; simpa using hq.2.1
      · simpa using (le_antisymm h2 (not_lt.1 hlt))
    · by_contra hlt
      refine push_out_le (c := -7/4) (m := -1) (n := -1) (S := triReg) ?_ hp
        (v := (-1, 0)) (by norm_num) ?_
      · intro q hq
        have h := hq.2.2
        simpa using (show -1*q.1 + -1*q.2 ≤ (-7/4 : ℝ) by linarith)
      · have h4 : 7/4 = p.1 + p.2 := le_antisymm h3 (not_lt.1 hlt)
        simpa using (show -1*p.1 + -1*p.2 = (-7/4 : ℝ) by linarith)
  · intro p hp
    simp only [triOpen, mem_ofPred_eq] at hp
    obtain ⟨h1, h2, h3⟩ := hp
    set δ : ℝ := min (5/4 - p.1) (min (5/4 - p.2) (p.1 + p.2 - 7/4)) with hδdef
    have hδ1 : 0 < 5/4 - p.1 := by linarith
    have hδ2 : 0 < 5/4 - p.2 := by linarith
    have hδ3 : 0 < p.1 + p.2 - 7/4 := by linarith
    have hδ : 0 < δ := by simp only [hδdef]; exact lt_min hδ1 (lt_min hδ2 hδ3)
    have hδA : δ ≤ 5/4 - p.1 := by simp only [hδdef]; exact min_le_left _ _
    have hδB : δ ≤ 5/4 - p.2 := by
      simp only [hδdef]; exact le_trans (min_le_right _ _) (min_le_left _ _)
    have hδC : δ ≤ p.1 + p.2 - 7/4 := by
      simp only [hδdef]; exact le_trans (min_le_right _ _) (min_le_right _ _)
    have hsub : Metric.ball p (δ/3) ⊆ triReg := by
      intro q hq
      simp only [triReg, mem_ofPred_eq]
      have hd : max |q.1 - p.1| |q.2 - p.2| < δ/3 := by
        simpa [Metric.mem_ball, Prod.dist_eq, Real.dist_eq] using hq
      have hd1 : |q.1 - p.1| < δ/3 := lt_of_le_of_lt (le_max_left _ _) hd
      have hd2 : |q.2 - p.2| < δ/3 := lt_of_le_of_lt (le_max_right _ _) hd
      obtain ⟨hd1a, hd1b⟩ := abs_lt.1 hd1
      obtain ⟨hd2a, hd2b⟩ := abs_lt.1 hd2
      have e1 : q.1 = p.1 + (q.1 - p.1) := by ring
      have e2 : q.2 = p.2 + (q.2 - p.2) := by ring
      refine ⟨?_, ?_, ?_⟩
      · rw [e1]; linarith
      · rw [e2]; linarith
      · rw [show q.1 + q.2 = (p.1 + p.2) + ((q.1 - p.1) + (q.2 - p.2)) by ring]
        linarith
    have hball_nhds : Metric.ball p (δ/3) ∈ nhds p := Metric.ball_mem_nhds p (by linarith)
    exact mem_interior_iff_mem_nhds.mpr (Filter.mem_of_superset hball_nhds hsub)

theorem triReg_frontier : frontier triReg = triReg \ triOpen := by
  rw [frontier, triReg_closed.closure_eq, triReg_interior]

theorem triReg_zero_mem_interior : (⟨1,1⟩ : Pt) ∈ interior triReg := by
  rw [triReg_interior]
  simp only [triOpen, mem_ofPred_eq]
  norm_num

theorem triReg_closure_interior : closure (interior triReg) = triReg := by
  rw [triReg_convex.closure_interior_eq_closure_of_nonempty_interior
    ⟨⟨1,1⟩, triReg_zero_mem_interior⟩, triReg_closed.closure_eq]

theorem triReg_closedDisk : Nonempty (triReg ≃ₜ ↥(windowBox 1)) := by
  obtain ⟨e, -, h2, -⟩ := exists_homeomorph_image_eq (s := triReg) (t := (windowBox 1 : Set Pt))
    triReg_convex ⟨⟨1,1⟩, triReg_zero_mem_interior⟩
    ((NormedSpace.isVonNBounded_iff ℝ).mpr triReg_bounded)
    windowBox_convex windowBox_interior_nonempty
    ((NormedSpace.isVonNBounded_iff ℝ).mpr windowBox_bounded)
  have himg : e '' triReg = (windowBox 1 : Set Pt) := by
    have h := h2
    simp only [windowBox] at h ⊢
    rwa [triReg_closed.closure_eq, isClosed_Icc.closure_eq] at h
  have hf : ∀ x : ↥triReg, e (x : Pt) ∈ (windowBox 1 : Set Pt) := by
    intro x
    rw [← himg]
    exact mem_image_of_mem e x.2
  have hg : ∀ y : ↥(windowBox 1), e.symm (y : Pt) ∈ triReg := by
    intro y
    have hy : (y : Pt) ∈ e '' triReg := by rw [himg]; exact y.2
    obtain ⟨x, hx, hxe⟩ := hy
    rw [← hxe]
    simpa using hx
  exact ⟨{ toFun := fun x => ⟨e x, hf x⟩
           invFun := fun y => ⟨e.symm y, hg y⟩
           left_inv := fun x => Subtype.ext (by simp)
           right_inv := fun y => Subtype.ext (by simp)
           continuous_toFun := Continuous.subtype_mk
             (e.continuous.comp continuous_subtype_val) hf
           continuous_invFun := Continuous.subtype_mk
             (e.symm.continuous.comp continuous_subtype_val) hg }⟩

lemma finRotate_three : ∀ i : Fin 3, finRotate 3 i = i + 1 := by decide

lemma triV_rot (i : Fin 3) : triV (finRotate 3 i) = triV (i + 1) := by rw [finRotate_three]

lemma triV_mem (i : Fin 3) : triV i ∈ triReg := by
  fin_cases i <;> simp [triV, triReg] <;> norm_num

lemma tri_edge_subset_frontier (i : Fin 3) :
    segment ℝ (triV i) (triV (i + 1)) ⊆ triReg \ triOpen := by
  fin_cases i
  · intro p hp
    refine ⟨triReg_convex.segment_subset (triV_mem 0) (triV_mem (0+1)) hp, ?_⟩
    have hL := affine_const_on_seg (m := 1) (n := 0) (c := 5/4)
      (a := triV 0) (b := triV (0+1))
      (by simp [triV]; try norm_num) (by simp [triV]; try norm_num)
    intro hopen
    simp only [triOpen, mem_ofPred_eq] at hopen
    have hlt := hopen.1
    have hE : p.1 = 5/4 := by simpa using hL p hp
    rw [hE] at hlt
    norm_num at hlt
  · intro p hp
    refine ⟨triReg_convex.segment_subset (triV_mem 1) (triV_mem (1+1)) hp, ?_⟩
    have hL := affine_const_on_seg (m := 0) (n := 1) (c := 5/4)
      (a := triV 1) (b := triV (1+1))
      (by simp [triV]; try norm_num) (by simp [triV]; try norm_num)
    intro hopen
    simp only [triOpen, mem_ofPred_eq] at hopen
    have hlt := hopen.2.1
    have hE : p.2 = 5/4 := by simpa using hL p hp
    rw [hE] at hlt
    norm_num at hlt
  · intro p hp
    refine ⟨triReg_convex.segment_subset (triV_mem 2) (triV_mem (2+1)) hp, ?_⟩
    have hL := affine_const_on_seg (m := 1) (n := 1) (c := 7/4)
      (a := triV 2) (b := triV (2+1))
      (by simp [triV]; try norm_num) (by simp [triV]; try norm_num)
    intro hopen
    simp only [triOpen, mem_ofPred_eq] at hopen
    have hlt := hopen.2.2
    have hE : p.1 + p.2 = 7/4 := by simpa using hL p hp
    rw [hE] at hlt
    norm_num at hlt

lemma tri_frontier_subset_edges :
    triReg \ triOpen ⊆ ⋃ i : Fin 3, segment ℝ (triV i) (triV (i + 1)) := by
  rintro p ⟨hp, hnopen⟩
  simp only [triReg, mem_ofPred_eq] at hp
  obtain ⟨h1, h2, h3⟩ := hp
  simp only [triOpen, mem_ofPred_eq] at hnopen
  have hcases : p.1 = 5/4 ∨ p.2 = 5/4 ∨ p.1 + p.2 = 7/4 := by
    by_contra hh
    simp only [not_or] at hh
    exact hnopen ⟨lt_of_le_of_ne h1 hh.1, lt_of_le_of_ne h2 hh.2.1,
      lt_of_le_of_ne h3 (Ne.symm hh.2.2)⟩
  rcases hcases with hc | hc | hc
  · refine mem_iUnion.2 ⟨⟨0, by norm_num⟩, ?_⟩
    rw [mem_segment_iff]
    refine ⟨(4/3)*p.2 - 2/3, ?_, ?_⟩
    · constructor <;> linarith
    · ext <;> simp [triV] <;> linarith
  · refine mem_iUnion.2 ⟨⟨1, by norm_num⟩, ?_⟩
    rw [mem_segment_iff]
    refine ⟨(5 - 4*p.1)/3, ?_, ?_⟩
    · constructor <;> linarith
    · ext <;> simp [triV] <;> linarith
  · refine mem_iUnion.2 ⟨⟨2, by norm_num⟩, ?_⟩
    rw [mem_segment_iff]
    refine ⟨(4/3)*p.1 - 2/3, ?_, ?_⟩
    · constructor <;> linarith
    · ext <;> simp [triV] <;> linarith

theorem triReg_boundary : frontier triReg = triPoly.boundary ℝ := by
  rw [triReg_frontier]
  apply Subset.antisymm
  · intro p hp
    have h := tri_frontier_subset_edges hp
    simpa only [mem_iUnion, Polygon.boundary, Polygon.edgeSet, triPoly,
      affineSegment_eq_segment, triV_rot] using h
  · intro p hp
    simp only [mem_iUnion, Polygon.boundary, Polygon.edgeSet, triPoly,
      affineSegment_eq_segment, triV_rot] at hp
    obtain ⟨i, hi⟩ := hp
    exact tri_edge_subset_frontier i hi

noncomputable def triTile : Tile where
  sideCount := 3
  atLeastThree := by norm_num
  polygon := triPoly
  distinctCorners := triV_injective
  genuineCorners := triV_genuine
  region := triReg
  closedDisk := triReg_closedDisk
  regularRegion := triReg_closure_interior
  boundaryEq := triReg_boundary

noncomputable def utriV : Fin 3 → Pt := ![⟨7/4,7/4⟩, ⟨7/4,5/2⟩, ⟨5/2,7/4⟩]

noncomputable def utriPoly : Polygon Pt 3 := ⟨utriV⟩

lemma utriV_injective : Function.Injective utriV := by
  intro i j h
  fin_cases i <;> fin_cases j <;> simp_all [utriV] <;> norm_num at h

lemma utriV_genuine : ∀ i : Fin 3, ¬ Collinear ℝ
    ({utriV i, utriV (finRotate 3 i), utriV (finRotate 3 (finRotate 3 i))} : Set Pt) := by
  intro i
  fin_cases i <;>
    (intro h; have := collinear_det_zero h; simp [utriV] at this; norm_num at this)

def utriReg : Set Pt := {p | 7/4 ≤ p.1 ∧ 7/4 ≤ p.2 ∧ p.1 + p.2 ≤ 17/4}

def utriOpen : Set Pt := {p | 7/4 < p.1 ∧ 7/4 < p.2 ∧ p.1 + p.2 < 17/4}

theorem utriReg_convex : Convex ℝ utriReg := by
  intro p hp q hq s t hs ht hst
  simp only [utriReg, mem_ofPred_eq] at hp hq ⊢
  obtain ⟨hp1, hp2, hp3⟩ := hp
  obtain ⟨hq1, hq2, hq3⟩ := hq
  have e1 : (s • p + t • q).1 = s*p.1 + t*q.1 := by
    simp only [Prod.fst_add, Prod.smul_fst, smul_eq_mul]
  have e2 : (s • p + t • q).2 = s*p.2 + t*q.2 := by
    simp only [Prod.snd_add, Prod.smul_snd, smul_eq_mul]
  refine ⟨?_, ?_, ?_⟩
  · rw [e1]; nlinarith
  · rw [e2]; nlinarith
  · rw [show (s • p + t • q).1 + (s • p + t • q).2 = s*(p.1+p.2) + t*(q.1+q.2) by
      rw [e1, e2]; ring]
    nlinarith

theorem utriReg_closed : IsClosed utriReg := by
  have hcont : Continuous fun p : Pt => (-p.1, -p.2, p.1 + p.2) := by fun_prop
  have h : utriReg = (fun p : Pt => (-p.1, -p.2, p.1 + p.2)) ⁻¹' Set.Iic (-7/4, -7/4, 17/4) := by
    ext p
    simp only [utriReg, mem_ofPred_eq, mem_preimage, mem_Iic, Prod.le_def]
    constructor
    · intro hp
      exact ⟨by linarith [hp.1], by linarith [hp.2.1], hp.2.2⟩
    · intro hp
      exact ⟨by linarith [hp.1], by linarith [hp.2.1], hp.2.2⟩
  rw [h]
  exact isClosed_Iic.preimage hcont

theorem utriReg_bounded : Bornology.IsBounded utriReg := by
  refine (Metric.isBounded_closedBall (x := (0 : Pt)) (r := 5/2)).subset ?_
  intro p hp
  simp only [utriReg, mem_ofPred_eq] at hp
  obtain ⟨h1, h2, h3⟩ := hp
  have hx : p.1 ≤ 5/2 := by linarith
  have hy : p.2 ≤ 5/2 := by linarith
  rw [Metric.mem_closedBall, Prod.dist_eq, Real.dist_eq, Real.dist_eq]
  simp only [Prod.fst_zero, Prod.snd_zero, sub_zero, max_le_iff]
  constructor <;> rw [abs_le] <;> constructor <;> linarith

theorem utriReg_interior : interior utriReg = utriOpen := by
  apply Subset.antisymm
  · intro p hp
    have hpR : p ∈ utriReg := interior_subset hp
    simp only [utriReg, mem_ofPred_eq] at hpR
    obtain ⟨h1, h2, h3⟩ := hpR
    refine ⟨?_, ?_, ?_⟩
    · by_contra hlt
      refine push_out_le (c := -7/4) (m := -1) (n := 0) (S := utriReg) ?_ hp
        (v := (-1, 0)) (by norm_num) ?_
      · intro q hq
        have h := hq.1
        simpa using (show -1*q.1 + 0*q.2 ≤ (-7/4 : ℝ) by linarith)
      · have h4 : 7/4 = p.1 := le_antisymm h1 (not_lt.1 hlt)
        simpa using (show -1*p.1 + 0*p.2 = (-7/4 : ℝ) by linarith)
    · by_contra hlt
      refine push_out_le (c := -7/4) (m := 0) (n := -1) (S := utriReg) ?_ hp
        (v := (0, -1)) (by norm_num) ?_
      · intro q hq
        have h := hq.2.1
        simpa using (show 0*q.1 + -1*q.2 ≤ (-7/4 : ℝ) by linarith)
      · have h4 : 7/4 = p.2 := le_antisymm h2 (not_lt.1 hlt)
        simpa using (show 0*p.1 + -1*p.2 = (-7/4 : ℝ) by linarith)
    · by_contra hlt
      refine push_out_le (c := 17/4) (m := 1) (n := 1) (S := utriReg) ?_ hp
        (v := (1, 0)) (by norm_num) ?_
      · intro q hq; simpa using hq.2.2
      · simpa using (le_antisymm h3 (not_lt.1 hlt))
  · intro p hp
    simp only [utriOpen, mem_ofPred_eq] at hp
    obtain ⟨h1, h2, h3⟩ := hp
    set δ : ℝ := min (p.1 - 7/4) (min (p.2 - 7/4) (17/4 - (p.1 + p.2))) with hδdef
    have hδ1 : 0 < p.1 - 7/4 := by linarith
    have hδ2 : 0 < p.2 - 7/4 := by linarith
    have hδ3 : 0 < 17/4 - (p.1 + p.2) := by linarith
    have hδ : 0 < δ := by simp only [hδdef]; exact lt_min hδ1 (lt_min hδ2 hδ3)
    have hδA : δ ≤ p.1 - 7/4 := by simp only [hδdef]; exact min_le_left _ _
    have hδB : δ ≤ p.2 - 7/4 := by
      simp only [hδdef]; exact le_trans (min_le_right _ _) (min_le_left _ _)
    have hδC : δ ≤ 17/4 - (p.1 + p.2) := by
      simp only [hδdef]; exact le_trans (min_le_right _ _) (min_le_right _ _)
    have hsub : Metric.ball p (δ/3) ⊆ utriReg := by
      intro q hq
      simp only [utriReg, mem_ofPred_eq]
      have hd : max |q.1 - p.1| |q.2 - p.2| < δ/3 := by
        simpa [Metric.mem_ball, Prod.dist_eq, Real.dist_eq] using hq
      have hd1 : |q.1 - p.1| < δ/3 := lt_of_le_of_lt (le_max_left _ _) hd
      have hd2 : |q.2 - p.2| < δ/3 := lt_of_le_of_lt (le_max_right _ _) hd
      obtain ⟨hd1a, hd1b⟩ := abs_lt.1 hd1
      obtain ⟨hd2a, hd2b⟩ := abs_lt.1 hd2
      have e1 : q.1 = p.1 + (q.1 - p.1) := by ring
      have e2 : q.2 = p.2 + (q.2 - p.2) := by ring
      refine ⟨?_, ?_, ?_⟩
      · rw [e1]; linarith
      · rw [e2]; linarith
      · rw [show q.1 + q.2 = (p.1 + p.2) + ((q.1 - p.1) + (q.2 - p.2)) by ring]
        linarith
    have hball_nhds : Metric.ball p (δ/3) ∈ nhds p := Metric.ball_mem_nhds p (by linarith)
    exact mem_interior_iff_mem_nhds.mpr (Filter.mem_of_superset hball_nhds hsub)

theorem utriReg_frontier : frontier utriReg = utriReg \ utriOpen := by
  rw [frontier, utriReg_closed.closure_eq, utriReg_interior]

theorem utriReg_point_mem_interior : (⟨2,2⟩ : Pt) ∈ interior utriReg := by
  rw [utriReg_interior]
  simp only [utriOpen, mem_ofPred_eq]
  norm_num

theorem utriReg_closure_interior : closure (interior utriReg) = utriReg := by
  rw [utriReg_convex.closure_interior_eq_closure_of_nonempty_interior
    ⟨⟨2,2⟩, utriReg_point_mem_interior⟩, utriReg_closed.closure_eq]

theorem utriReg_closedDisk : Nonempty (utriReg ≃ₜ ↥(windowBox 1)) := by
  obtain ⟨e, -, h2, -⟩ := exists_homeomorph_image_eq (s := utriReg) (t := (windowBox 1 : Set Pt))
    utriReg_convex ⟨⟨2,2⟩, utriReg_point_mem_interior⟩
    ((NormedSpace.isVonNBounded_iff ℝ).mpr utriReg_bounded)
    windowBox_convex windowBox_interior_nonempty
    ((NormedSpace.isVonNBounded_iff ℝ).mpr windowBox_bounded)
  have himg : e '' utriReg = (windowBox 1 : Set Pt) := by
    have h := h2
    simp only [windowBox] at h ⊢
    rwa [utriReg_closed.closure_eq, isClosed_Icc.closure_eq] at h
  have hf : ∀ x : ↥utriReg, e (x : Pt) ∈ (windowBox 1 : Set Pt) := by
    intro x
    rw [← himg]
    exact mem_image_of_mem e x.2
  have hg : ∀ y : ↥(windowBox 1), e.symm (y : Pt) ∈ utriReg := by
    intro y
    have hy : (y : Pt) ∈ e '' utriReg := by rw [himg]; exact y.2
    obtain ⟨x, hx, hxe⟩ := hy
    rw [← hxe]
    simpa using hx
  exact ⟨{ toFun := fun x => ⟨e x, hf x⟩
           invFun := fun y => ⟨e.symm y, hg y⟩
           left_inv := fun x => Subtype.ext (by simp)
           right_inv := fun y => Subtype.ext (by simp)
           continuous_toFun := Continuous.subtype_mk
             (e.continuous.comp continuous_subtype_val) hf
           continuous_invFun := Continuous.subtype_mk
             (e.symm.continuous.comp continuous_subtype_val) hg }⟩

lemma utriV_rot (i : Fin 3) : utriV (finRotate 3 i) = utriV (i + 1) := by rw [finRotate_three]

lemma utriV_mem (i : Fin 3) : utriV i ∈ utriReg := by
  fin_cases i <;> simp [utriV, utriReg] <;> norm_num

lemma utri_edge_subset_frontier (i : Fin 3) :
    segment ℝ (utriV i) (utriV (i + 1)) ⊆ utriReg \ utriOpen := by
  fin_cases i
  · intro p hp
    refine ⟨utriReg_convex.segment_subset (utriV_mem 0) (utriV_mem (0+1)) hp, ?_⟩
    have hL := affine_const_on_seg (m := 1) (n := 0) (c := 7/4)
      (a := utriV 0) (b := utriV (0+1))
      (by simp [utriV]; try norm_num) (by simp [utriV]; try norm_num)
    intro hopen
    simp only [utriOpen, mem_ofPred_eq] at hopen
    have hlt := hopen.1
    have hE : p.1 = 7/4 := by simpa using hL p hp
    rw [hE] at hlt
    norm_num at hlt
  · intro p hp
    refine ⟨utriReg_convex.segment_subset (utriV_mem 1) (utriV_mem (1+1)) hp, ?_⟩
    have hL := affine_const_on_seg (m := 1) (n := 1) (c := 17/4)
      (a := utriV 1) (b := utriV (1+1))
      (by simp [utriV]; try norm_num) (by simp [utriV]; try norm_num)
    intro hopen
    simp only [utriOpen, mem_ofPred_eq] at hopen
    have hlt := hopen.2.2
    have hE : p.1 + p.2 = 17/4 := by simpa using hL p hp
    rw [hE] at hlt
    norm_num at hlt
  · intro p hp
    refine ⟨utriReg_convex.segment_subset (utriV_mem 2) (utriV_mem (2+1)) hp, ?_⟩
    have hL := affine_const_on_seg (m := 0) (n := 1) (c := 7/4)
      (a := utriV 2) (b := utriV (2+1))
      (by simp [utriV]; try norm_num) (by simp [utriV]; try norm_num)
    intro hopen
    simp only [utriOpen, mem_ofPred_eq] at hopen
    have hlt := hopen.2.1
    have hE : p.2 = 7/4 := by simpa using hL p hp
    rw [hE] at hlt
    norm_num at hlt

lemma utri_frontier_subset_edges :
    utriReg \ utriOpen ⊆ ⋃ i : Fin 3, segment ℝ (utriV i) (utriV (i + 1)) := by
  rintro p ⟨hp, hnopen⟩
  simp only [utriReg, mem_ofPred_eq] at hp
  obtain ⟨h1, h2, h3⟩ := hp
  simp only [utriOpen, mem_ofPred_eq] at hnopen
  have hcases : p.1 = 7/4 ∨ p.2 = 7/4 ∨ p.1 + p.2 = 17/4 := by
    by_contra hh
    simp only [not_or] at hh
    exact hnopen ⟨lt_of_le_of_ne h1 (Ne.symm hh.1), lt_of_le_of_ne h2 (Ne.symm hh.2.1),
      lt_of_le_of_ne h3 hh.2.2⟩
  rcases hcases with hc | hc | hc
  · refine mem_iUnion.2 ⟨⟨0, by norm_num⟩, ?_⟩
    rw [mem_segment_iff]
    refine ⟨(4/3)*p.2 - 7/3, ?_, ?_⟩
    · constructor <;> linarith
    · ext <;> simp [utriV] <;> linarith
  · refine mem_iUnion.2 ⟨⟨2, by norm_num⟩, ?_⟩
    rw [mem_segment_iff]
    refine ⟨(10 - 4*p.1)/3, ?_, ?_⟩
    · constructor <;> linarith
    · ext <;> simp [utriV] <;> linarith
  · refine mem_iUnion.2 ⟨⟨1, by norm_num⟩, ?_⟩
    rw [mem_segment_iff]
    refine ⟨(4/3)*p.1 - 7/3, ?_, ?_⟩
    · constructor <;> linarith
    · ext <;> simp [utriV] <;> linarith

theorem utriReg_boundary : frontier utriReg = utriPoly.boundary ℝ := by
  rw [utriReg_frontier]
  apply Subset.antisymm
  · intro p hp
    have h := utri_frontier_subset_edges hp
    simpa only [mem_iUnion, Polygon.boundary, Polygon.edgeSet, utriPoly,
      affineSegment_eq_segment, utriV_rot] using h
  · intro p hp
    simp only [mem_iUnion, Polygon.boundary, Polygon.edgeSet, utriPoly,
      affineSegment_eq_segment, utriV_rot] at hp
    obtain ⟨i, hi⟩ := hp
    exact utri_edge_subset_frontier i hi

noncomputable def utriTile : Tile where
  sideCount := 3
  atLeastThree := by norm_num
  polygon := utriPoly
  distinctCorners := utriV_injective
  genuineCorners := utriV_genuine
  region := utriReg
  closedDisk := utriReg_closedDisk
  regularRegion := utriReg_closure_interior
  boundaryEq := utriReg_boundary

end MO407222.HexTile
end MO407222_TileHex
section MO407222_TileShift
open Set OMA.S_mo_407222
open scoped Topology Pointwise

namespace OMA.S_mo_407222

abbrev Pt := Plane

noncomputable def shiftHomeo (v : Pt) : Pt ≃ₜ Pt where
  toFun := fun x => v + x
  invFun := fun x => x - v
  left_inv := by intro x; simp
  right_inv := by intro x; simp
  continuous_toFun := by fun_prop
  continuous_invFun := by fun_prop

lemma shiftHomeo_apply (v x : Pt) : shiftHomeo v x = v + x := rfl

lemma image_frontier_shift (v : Pt) (s : Set Pt) :
    shiftHomeo v '' frontier s = frontier (shiftHomeo v '' s) := by
  unfold frontier
  rw [Set.image_sdiff (shiftHomeo v).injective, (shiftHomeo v).image_closure,
    (shiftHomeo v).image_interior]

lemma collinear_shift_iff (v : Pt) (s : Set Pt) :
    Collinear ℝ (shiftHomeo v '' s) ↔ Collinear ℝ s := by
  rw [collinear_iff_exists_forall_eq_smul_vadd, collinear_iff_exists_forall_eq_smul_vadd]
  constructor
  · rintro ⟨q₀, w, hw⟩
    refine ⟨q₀ - v, w, ?_⟩
    intro p hp
    have hmem : shiftHomeo v p ∈ shiftHomeo v '' s := ⟨p, hp, rfl⟩
    obtain ⟨r, hr⟩ := hw (shiftHomeo v p) hmem
    refine ⟨r, ?_⟩
    have h1 : p = shiftHomeo v p - v := by simp [shiftHomeo_apply]
    rw [h1, hr]
    simp only [vadd_eq_add]
    abel
  · rintro ⟨p₀, w, hw⟩
    refine ⟨v + p₀, w, ?_⟩
    intro q hq
    obtain ⟨p, hp, rfl⟩ := hq
    obtain ⟨r, hr⟩ := hw p hp
    refine ⟨r, ?_⟩
    rw [hr]
    simp only [vadd_eq_add, shiftHomeo_apply]
    abel

noncomputable def shiftSubtype (v : Pt) (s : Set Pt) :
    ↥(shiftHomeo v '' s) ≃ₜ ↥s := by
  have hsub : ∀ x : ↥(shiftHomeo v '' s), (x : Pt) - v ∈ s := by
    intro x
    obtain ⟨y, hy, hyx⟩ := x.2
    have hx : (x : Pt) = v + y := hyx.symm
    rw [hx]; simp [hy]
  have hpre : ∀ y : ↥s, v + (y : Pt) ∈ shiftHomeo v '' s := by
    intro y
    exact ⟨(y : Pt), y.2, rfl⟩
  exact { toFun := fun x => ⟨(x : Pt) - v, hsub x⟩
          invFun := fun y => ⟨v + (y : Pt), hpre y⟩
          left_inv := by intro x; apply Subtype.ext; simp
          right_inv := by intro y; apply Subtype.ext; simp
          continuous_toFun := Continuous.subtype_mk (by fun_prop) hsub
          continuous_invFun := Continuous.subtype_mk (by fun_prop) hpre }

noncomputable def Tile.translate (t : Tile) (v : Pt) : Tile where
  sideCount := t.sideCount
  atLeastThree := t.atLeastThree
  polygon := ⟨fun i => v + t.polygon i⟩
  distinctCorners := by
    intro i j h
    exact t.distinctCorners (add_left_cancel h)
  genuineCorners := by
    intro i h
    apply t.genuineCorners i
    have himg : ({v + t.polygon i, v + t.polygon (finRotate t.sideCount i),
        v + t.polygon (finRotate t.sideCount (finRotate t.sideCount i))} : Set Pt) =
        shiftHomeo v '' ({t.polygon i, t.polygon (finRotate t.sideCount i),
          t.polygon (finRotate t.sideCount (finRotate t.sideCount i))} : Set Pt) := by
      ext x
      simp only [mem_insert_iff, mem_singleton_iff, mem_image, shiftHomeo_apply]
      constructor
      · rintro (rfl | rfl | rfl)
        · exact ⟨_, Or.inl rfl, rfl⟩
        · exact ⟨_, Or.inr (Or.inl rfl), rfl⟩
        · exact ⟨_, Or.inr (Or.inr rfl), rfl⟩
      · rintro ⟨y, hy, rfl⟩
        rcases hy with rfl | rfl | rfl
        · exact Or.inl rfl
        · exact Or.inr (Or.inl rfl)
        · exact Or.inr (Or.inr rfl)
    rw [himg] at h
    exact (collinear_shift_iff v _).mp h
  region := shiftHomeo v '' t.region
  closedDisk := by
    obtain ⟨e⟩ := t.closedDisk
    exact ⟨(shiftSubtype v t.region).trans e⟩
  regularRegion := by
    rw [← (shiftHomeo v).image_interior, ← (shiftHomeo v).image_closure, t.regularRegion]
  boundaryEq := by
    rw [← image_frontier_shift, t.boundaryEq]
    simp only [Polygon.boundary, Polygon.edgeSet, Set.image_iUnion, affineSegment_eq_segment]
    apply Set.iUnion_congr
    intro i
    show (fun x : Pt => v + x) '' segment ℝ (t.polygon i) (t.polygon (finRotate t.sideCount i))
      = segment ℝ (v + t.polygon i) (v + t.polygon (finRotate t.sideCount i))
    rw [show (fun x : Pt => v + x) '' segment ℝ (t.polygon i) (t.polygon (finRotate t.sideCount i))
        = v +ᵥ segment ℝ (t.polygon i) (t.polygon (finRotate t.sideCount i)) from rfl]
    simp

end OMA.S_mo_407222
end MO407222_TileShift
section MO407222_Tiling
open Set OMA.S_mo_407222
open scoped Topology Pointwise

namespace MO407222.Tiling

abbrev Pt := ℝ × ℝ

def hexShift (i : ℤ × ℤ) : Pt := (3*(i.1 : ℝ), 3*(i.2 : ℝ))

lemma mem_translated_hexReg (v p : Pt) :
    p ∈ (shiftHomeo v '' MO407222.HexTile.hexReg) ↔
      |2*(p.1 - v.1) + (p.2 - v.2)| ≤ 3 ∧ |(p.1 - v.1) + 2*(p.2 - v.2)| ≤ 3 ∧
      |(p.1 - v.1) - (p.2 - v.2)| ≤ 3 := by
  constructor
  · rintro ⟨q, hq, rfl⟩
    simpa [shiftHomeo_apply, MO407222.HexTile.hexReg] using hq
  · intro h
    exact ⟨p - v, by simpa [MO407222.HexTile.hexReg] using h, by simp [shiftHomeo_apply]⟩

noncomputable def hexRegion (i : ℤ × ℤ) : Set Pt :=
  shiftHomeo (hexShift i) '' MO407222.HexTile.hexReg

lemma hexTiling_covers : (⋃ i : ℤ × ℤ, hexRegion i) = univ := by
  ext p
  simp only [mem_iUnion, mem_univ, iff_true]
  obtain ⟨i, hi⟩ := MO407222.Geometry.hex_plane_coverage p
  refine ⟨i, ?_⟩
  rw [hexRegion, mem_translated_hexReg]
  simpa [MO407222.Geometry.hexAt, MO407222.Geometry.hex, hexShift] using hi

end MO407222.Tiling
end MO407222_Tiling
section MO407222_Honeycomb

namespace MO407222

open scoped BigOperators
open SimpleGraph

noncomputable section

def monochromatic {V K : Type*} (G : SimpleGraph V) (color : V → K) : SimpleGraph V where
  Adj a b := G.Adj a b ∧ color a = color b
  symm := ⟨fun _ _ h => ⟨h.1.symm, h.2.symm⟩⟩
  loopless := ⟨fun _ h => G.loopless.irrefl _ h.1⟩

section Expectation

open Finset Fintype

end Expectation


section BoxExpectations

open Finset Fintype

end BoxExpectations

section Truncation

open Finset Fintype

theorem expect_restrict_sum {V W K : Type*} [DecidableEq V] [DecidableEq W]
    [Fintype V] [Fintype W] [Fintype K] [Nonempty K] (f : (V → K) → ℚ) :
    (𝔼 c : V ⊕ W → K, f (c ∘ Sum.inl)) = 𝔼 c : V → K, f c := by
  calc
    _ = 𝔼 c : (V → K) × (W → K), f c.1 := by
      exact Fintype.expect_equiv (Equiv.sumArrowEquivProdArrow V W K) _ _ (fun _ => rfl)
    _ = _ := by rw [← univ_product_univ, Finset.expect_product]; simp

end Truncation

section BoxPartition

open Finset Fintype

theorem expect_restrict_embedding {V W K : Type} [DecidableEq V] [DecidableEq W]
    [Fintype V] [Fintype W]
    [Fintype K] [Nonempty K] (e : V ↪ W) (f : (V → K) → ℚ) :
    (𝔼 c : W → K, f (c ∘ e)) = 𝔼 c : V → K, f c := by
  classical
  let U := {w : W // w ∉ Set.range e}
  let := Fintype.ofFinite U
  let equiv : V ⊕ U ≃ W :=
    (Equiv.sumCongr (Equiv.ofInjective e e.injective) (Equiv.refl U)).trans
      (Equiv.sumCompl (fun w => w ∈ Set.range e))
  calc
    _ = 𝔼 c : V ⊕ U → K, f (c ∘ Sum.inl) :=
      Fintype.expect_equiv (Equiv.arrowCongr equiv.symm (Equiv.refl K)) _ _ (fun _ => rfl)
    _ = _ := expect_restrict_sum f

theorem componentCount_cover {V I : Type} {W : I → Type} [Finite V] [∀ i, Finite (W i)] [Fintype I]
    (G : SimpleGraph V) (subgraphs : ∀ i, SimpleGraph (W i)) (hom : ∀ i, subgraphs i →g G)
    (uncovered : V → Prop) (cover : ∀ v, ¬ uncovered v → ∃ i w, hom i w = v) :
    Nat.card G.ConnectedComponent ≤
      (∑ i, Nat.card (subgraphs i).ConnectedComponent) + Nat.card {v // uncovered v} := by
  classical
  let := fun i : I => Fintype.ofFinite (subgraphs i).ConnectedComponent
  let := Fintype.ofFinite {v // uncovered v}
  let f : (Σ i, (subgraphs i).ConnectedComponent) ⊕ {v // uncovered v} → G.ConnectedComponent :=
    Sum.elim (fun c => c.2.map (hom c.1)) (fun v => G.connectedComponentMk v.1)
  have h : Function.Surjective f := by
    intro c
    refine c.ind fun v => ?_
    by_cases hu : uncovered v
    · exact ⟨.inr ⟨v, hu⟩, rfl⟩
    · obtain ⟨i, w, hw⟩ := cover v hu
      exact ⟨.inl ⟨i, (subgraphs i).connectedComponentMk w⟩, congrArg G.connectedComponentMk hw⟩
  simpa only [Nat.card_sum, Nat.card_sigma] using Nat.card_le_card_of_surjective f h

end BoxPartition

section Limits

open Filter
open scoped Topology

end Limits

section TileSampling

open Finset

end TileSampling

section Concentration

open Finset Fintype

private theorem real_expect_mono {Ω : Type*} [Fintype Ω] {f g : Ω → ℝ}
    (h : ∀ x, f x ≤ g x) : (𝔼 x, f x) ≤ 𝔼 x, g x := by
  simp only [Fintype.expect_eq_sum_div_card]
  exact div_le_div_of_nonneg_right (sum_le_sum (fun x _ => h x)) (by positivity)

private theorem expect_abs_diff_le {Ω : Type*} [Fintype Ω] [Nonempty Ω]
    {f g : Ω → ℝ} {d : ℝ} (h : ∀ x, |f x - g x| ≤ d) :
    |(𝔼 x, f x) - (𝔼 x, g x)| ≤ d := by
  rw [abs_le, ← expect_sub_distrib]
  constructor
  · simpa only [Fintype.expect_const] using
      (real_expect_mono (f := fun _ => -d) (fun x => (abs_le.mp (h x)).1))
  · simpa only [Fintype.expect_const] using
      (real_expect_mono (g := fun _ => d) (fun x => (abs_le.mp (h x)).2))

private theorem expect_cons {K : Type*} [Fintype K] {n : ℕ} (f : (Fin (n + 1) → K) → ℝ) :
    (𝔼 w, f w) = 𝔼 c : Fin n → K, 𝔼 a : K, f (Fin.cons a c) := by
  let e : ((Fin n → K) × K) ≃ (Fin (n + 1) → K) :=
    (Equiv.prodComm (Fin n → K) K).trans (Fin.consEquiv fun _ => K)
  calc
    _ = 𝔼 p : (Fin n → K) × K, f (Fin.cons p.2 p.1) :=
      (Fintype.expect_equiv e _ _ (fun _ => rfl)).symm
    _ = _ := by rw [← univ_product_univ, Finset.expect_product]

def CoordinateBound {I K : Type*} (f : (I → K) → ℝ) (d : ℝ) : Prop :=
  ∀ (i : I) (a b : I → K), (∀ j ≠ i, a j = b j) → |f a - f b| ≤ d

private theorem conditional_second_moment {K : Type*} [Fintype K] [Nonempty K]
    (u d : ℝ) (v : K → ℝ) (hmean : (𝔼 a, v a) = 0) (hbound : ∀ a, |v a| ≤ d) :
    (𝔼 a, (u + v a)^2) ≤ u^2 + d^2 := by
  have hsq (a : K) : (v a)^2 ≤ d^2 := sq_le_sq' (abs_le.mp (hbound a)).1 (abs_le.mp (hbound a)).2
  have heq (a : K) : (u + v a)^2 = u^2 + (2*u)*v a + (v a)^2 := by ring
  simp_rw [heq, expect_add_distrib, ← mul_expect, Fintype.expect_const, hmean, mul_zero, add_zero]
  exact add_le_add (le_refl _) (by simpa only [Fintype.expect_const] using
    (real_expect_mono (g := fun _ => d^2) hsq))

private theorem conditional_fourth_moment {K : Type*} [Fintype K] [Nonempty K]
    (u d : ℝ) (v : K → ℝ) (hmean : (𝔼 a, v a) = 0) (hbound : ∀ a, |v a| ≤ d) :
    (𝔼 a, (u + v a)^4) ≤ u^4 + 8*d^2*u^2 + 3*d^4 := by
  have hb (a : K) : (u + v a)^4 ≤ u^4 + (4*u^3)*v a + 8*d^2*u^2 + 3*d^4 := by
    have h₂ : v a ^ 2 ≤ d^2 := sq_le_sq' (abs_le.mp (hbound a)).1 (abs_le.mp (hbound a)).2
    have h₄ : (v a ^ 2)^2 ≤ (d^2)^2 := pow_le_pow_left₀ (sq_nonneg _) h₂ _
    have hmul := mul_le_mul_of_nonneg_left h₂ (show 0 ≤ 8*u^2 by positivity)
    nlinarith only [h₄, hmul, sq_nonneg (v a * (u - v a))]
  have he := real_expect_mono hb
  simp_rw [expect_add_distrib, ← mul_expect, hmean, mul_zero, add_zero, Fintype.expect_const] at he
  exact he

theorem bounded_moments_fin {K : Type*} [Fintype K] [Nonempty K] (d : ℝ) (hd : 0 ≤ d)
    (n : ℕ) (f : (Fin n → K) → ℝ) (h : CoordinateBound f d) :
    let μ := 𝔼 c, f c
    (𝔼 c, (f c - μ)^2) ≤ (n : ℝ)*d^2 ∧
      (𝔼 c, (f c - μ)^4) ≤ 4*(n : ℝ)^2*d^4 := by
  induction n with
  | zero =>
    have he (c : Fin 0 → K) : f c = f Fin.elim0 := congrArg f (Subsingleton.elim c Fin.elim0)
    simp [he]
  | succ n ih =>
    let g (c : Fin n → K) := 𝔼 a : K, f (Fin.cons a c)
    let μ := 𝔼 c, g c
    let u (c : Fin n → K) := g c - μ
    let v (c : Fin n → K) (a : K) := f (Fin.cons a c) - g c
    have hμ : (𝔼 c, f c) = μ := expect_cons f
    have hgv : CoordinateBound g d := by
      intro i a b hsame
      apply expect_abs_diff_le (f := fun k : K => f (Fin.cons k a))
        (g := fun k : K => f (Fin.cons k b))
      intro k
      apply h i.succ
      intro j hj
      refine Fin.cases (by simp) (fun j' => ?_) j hj
      intro hne
      simpa only [Fin.cons_succ] using hsame j' (fun he => hne (congrArg Fin.succ he))
    have hm (c : Fin n → K) : (𝔼 a, v c a) = 0 := by
      simp [v, g, expect_sub_distrib]
    have hb (c : Fin n → K) (a : K) : |v c a| ≤ d := by
      have he := expect_abs_diff_le (f := fun _ : K => f (Fin.cons a c))
        (g := fun b : K => f (Fin.cons b c)) (d := d) (by
          intro b
          apply h 0
          intro j hj
          refine Fin.cases (fun h₀ => (h₀ rfl).elim) (fun _ _ => by simp) j hj)
      simpa only [Fintype.expect_const, v, g] using he
    have hsum (c : Fin n → K) (a : K) : f (Fin.cons a c) - μ = u c + v c a := by
      dsimp [u, v]
      ring
    obtain ⟨h₂, h₄⟩ := ih g hgv
    change (𝔼 c, (g c - μ)^2) ≤ (n : ℝ)*d^2 at h₂
    change (𝔼 c, (g c - μ)^4) ≤ 4*(n : ℝ)^2*d^4 at h₄
    dsimp only
    rw [hμ, expect_cons (fun c => (f c - μ)^2), expect_cons (fun c => (f c - μ)^4)]
    simp_rw [hsum]
    constructor
    · have hstep := real_expect_mono (fun c => conditional_second_moment (u c) d (v c) (hm c) (hb c))
      rw [expect_add_distrib, Fintype.expect_const] at hstep
      exact le_trans hstep (by
        change (𝔼 c, (g c - μ)^2) + d^2 ≤ _
        push_cast
        linarith only [h₂])
    · have hstep := real_expect_mono (fun c => conditional_fourth_moment (u c) d (v c) (hm c) (hb c))
      simp only [expect_add_distrib, ← mul_expect, Fintype.expect_const] at hstep
      refine le_trans hstep ?_
      change (𝔼 c, (g c - μ)^4) + 8*d^2*(𝔼 c, (g c - μ)^2) + 3*d^4 ≤ _
      have h₂' := mul_le_mul_of_nonneg_left h₂ (show 0 ≤ 8*d^2 by positivity)
      push_cast
      nlinarith only [h₂', h₄, pow_nonneg hd 4]

theorem bounded_fourth_moment {I K : Type*} [Fintype I] [DecidableEq I]
    [Fintype K] [Nonempty K] {f : (I → K) → ℝ} {d : ℝ} (hd : 0 ≤ d)
    (h : CoordinateBound f d) :
    (𝔼 c, (f c - (𝔼 w, f w))^4) ≤ 4*(Fintype.card I : ℝ)^2*d^4 := by
  let e := Fintype.equivFin I
  let f' (w : Fin (Fintype.card I) → K) := f (w ∘ e)
  let enc := Equiv.arrowCongr e (Equiv.refl K)
  have henc (c : I → K) : f' (enc c) = f c := by
    apply congrArg f
    funext i
    simp [enc, Equiv.arrowCongr_apply]
  have hb : CoordinateBound f' d := by
    intro i a b hsame
    refine h (e.symm i) (a ∘ e) (b ∘ e) ?_
    intro j hj
    exact hsame (e j) (fun he => hj (e.apply_eq_iff_eq.mp (he.trans (e.apply_symm_apply i).symm)))
  have hμ : (𝔼 c, f c) = 𝔼 w, f' w :=
    Fintype.expect_equiv enc _ _ (fun c => (henc c).symm)
  rw [hμ]
  have he :
      (𝔼 c, (f c - (𝔼 w, f' w))^4) = 𝔼 w, (f' w - (𝔼 z, f' z))^4 :=
    Fintype.expect_equiv enc _ _ (fun c => by rw [henc])
  exact he.trans_le (bounded_moments_fin d hd _ f' hb).2

end Concentration

section Recoloring

open Finset

theorem componentCount_le_of_incident_edges {V : Type*} [Finite V]
    {G H : SimpleGraph V} (hle : G ≤ H) (v : V) (s : Finset V)
    (hadj : ∀ a b, H.Adj a b → G.Adj a b ∨ (a = v ∧ b ∈ s) ∨ (b = v ∧ a ∈ s)) :
    Nat.card G.ConnectedComponent ≤ Nat.card H.ConnectedComponent + s.card := by
  classical
  let := Fintype.ofFinite H.ConnectedComponent
  let := Fintype.ofFinite (↑s : Type _)
  let included : G →g H := Hom.ofLE hle
  let special (c : G.ConnectedComponent) := ∃ w ∈ s, G.connectedComponentMk w = c
  let label (c : G.ConnectedComponent) := if special c then G.connectedComponentMk v else c
  have label_v : label (G.connectedComponentMk v) = G.connectedComponentMk v := by
    simp [label]
  have label_mem (w : V) (hw : w ∈ s) : label (G.connectedComponentMk w) = G.connectedComponentMk v := by
    have h : special (G.connectedComponentMk w) := ⟨w, hw, rfl⟩
    exact if_pos h
  have label_eq {a b} (h : H.Adj a b) : label (G.connectedComponentMk a) = label (G.connectedComponentMk b) := by
    rcases hadj a b h with hg | ⟨rfl, hb⟩ | ⟨rfl, ha⟩
    · exact congrArg label (ConnectedComponent.sound hg.reachable)
    · rw [label_v, label_mem _ hb]
    · rw [label_v, label_mem _ ha]
  have label_walk {a b} (p : H.Walk a b) : label (G.connectedComponentMk a) = label (G.connectedComponentMk b) := by
    induction p with
    | nil => rfl
    | cons adj _ ih => exact (label_eq adj).trans ih
  let collapse (c : H.ConnectedComponent) := c.lift
    (fun x => label (G.connectedComponentMk x)) (fun _ _ p _ => label_walk p)
  have hcollapse (c : G.ConnectedComponent) : collapse (c.map included) = label c :=
    c.ind (fun _ => rfl)
  let f (c : G.ConnectedComponent) : H.ConnectedComponent ⊕ (↑s : Type _) :=
    if hc : special c then .inr ⟨hc.choose, hc.choose_spec.1⟩ else .inl (c.map included)
  have hf : Function.Injective f := by
    intro a b hab
    by_cases ha : special a <;> by_cases hb : special b
    · have hw : ha.choose = hb.choose := by
        simpa only [f, dif_pos ha, dif_pos hb, Sum.inr.injEq, Subtype.mk.injEq] using hab
      exact ha.choose_spec.2.symm.trans ((congrArg G.connectedComponentMk hw).trans hb.choose_spec.2)
    · simp only [f, dif_pos ha, dif_neg hb, reduceCtorEq] at hab
    · simp only [f, dif_neg ha, dif_pos hb, reduceCtorEq] at hab
    · have hc : a.map included = b.map included := by
        simpa only [f, dif_neg ha, dif_neg hb, Sum.inl.injEq] using hab
      simpa only [hcollapse, label, if_neg ha, if_neg hb] using congrArg collapse hc
  simpa only [Nat.card_sum, Nat.card_eq_finsetCard] using Nat.card_le_card_of_injective f hf

theorem monochromatic_count_coordinateBound {V K : Type*} [Finite V] (G : SimpleGraph V)
    (s : V → Finset V) (hs : ∀ v w, G.Adj v w → w ∈ s v)
    {d : ℕ} (hd : ∀ v, (s v).card ≤ d) :
    CoordinateBound (fun c : V → K => (Nat.card (monochromatic G c).ConnectedComponent : ℝ)) d := by
  intro v a b hsame
  let A := monochromatic G a
  let B := monochromatic G b
  let U := A ⊔ B
  let E : V → V → Prop := fun x y => (x = v ∧ y ∈ s v) ∨ (y = v ∧ x ∈ s v)
  have extra (M : SimpleGraph V) (hM : ∀ x y, x ≠ v → y ≠ v → U.Adj x y → M.Adj x y)
      (x y) (hxy : U.Adj x y) : M.Adj x y ∨ E x y := by
    have hg : G.Adj x y := (SimpleGraph.sup_adj A B x y).mp hxy |>.elim And.left And.left
    by_cases hx : x = v
    · exact Or.inr (Or.inl ⟨hx, hs v y (hx ▸ hg)⟩)
    · by_cases hy : y = v
      · exact Or.inr (Or.inr ⟨hy, hs v x (hy ▸ hg.symm)⟩)
      · exact Or.inl (hM x y hx hy hxy)
  have sameOff (x y) (hx : x ≠ v) (hy : y ≠ v) : A.Adj x y ↔ B.Adj x y := by
    change (G.Adj x y ∧ a x = a y) ↔ (G.Adj x y ∧ b x = b y)
    rw [hsame x hx, hsame y hy]
  have hA : Nat.card A.ConnectedComponent ≤ Nat.card U.ConnectedComponent + (s v).card :=
    componentCount_le_of_incident_edges le_sup_left v (s v) (extra A (fun x y hx hy he =>
      ((SimpleGraph.sup_adj A B x y).mp he).elim id (sameOff x y hx hy).mpr))
  have hB : Nat.card B.ConnectedComponent ≤ Nat.card U.ConnectedComponent + (s v).card :=
    componentCount_le_of_incident_edges le_sup_right v (s v) (extra B (fun x y hx hy he =>
      ((SimpleGraph.sup_adj A B x y).mp he).elim (sameOff x y hx hy).mp id))
  have hleA : Nat.card U.ConnectedComponent ≤ Nat.card A.ConnectedComponent :=
    Nat.card_le_card_of_surjective _ (ConnectedComponent.surjective_map_ofLE (le_sup_left : A ≤ U))
  have hleB : Nat.card U.ConnectedComponent ≤ Nat.card B.ConnectedComponent :=
    Nat.card_le_card_of_surjective _ (ConnectedComponent.surjective_map_ofLE (le_sup_right : B ≤ U))
  change |(Nat.card A.ConnectedComponent : ℝ) - (Nat.card B.ConnectedComponent : ℝ)| ≤ (d : ℝ)
  apply abs_le.mpr
  constructor
  · have hnat : Nat.card B.ConnectedComponent ≤ Nat.card A.ConnectedComponent + d := by
      have hh := hd v
      omega
    have hc : (Nat.card B.ConnectedComponent : ℝ) ≤ Nat.card A.ConnectedComponent + (d : ℝ) := by exact_mod_cast hnat
    linarith only [hc]
  · have hnat : Nat.card A.ConnectedComponent ≤ Nat.card B.ConnectedComponent + d := by
      have hh := hd v
      omega
    have hc : (Nat.card A.ConnectedComponent : ℝ) ≤ Nat.card B.ConnectedComponent + (d : ℝ) := by exact_mod_cast hnat
    linarith only [hc]

end Recoloring

section AverageSize

open Finset Fintype Filter
open scoped Topology

private theorem abs_expect_sub_le {Ω : Type*} [Fintype Ω] [Nonempty Ω]
    (f : Ω → ℝ) (a : ℝ) : |(𝔼 x, f x) - a| ≤ 𝔼 x, |f x - a| := by
  apply abs_le.mpr
  constructor
  · have he := real_expect_mono (fun x => neg_abs_le (f x - a))
    simpa only [expect_neg_distrib, expect_sub_distrib, Fintype.expect_const] using he
  · have he := real_expect_mono (fun x => le_abs_self (f x - a))
    simpa only [expect_sub_distrib, Fintype.expect_const] using he

private theorem reciprocal_error_bound {N ρ μ x ε δ : ℝ}
    (hN : 0 < N) (hρ : 0 < ρ) (hμ : ρ/2 ≤ μ) (hx : N⁻¹ ≤ x)
    (hε : 0 < ε) (hδ : 0 < δ) (hδρ : δ ≤ ρ/4) (hδε : δ ≤ ε * ρ^2 / 16) :
    |x⁻¹ - μ⁻¹| ≤ ε/2 + ((N + 2/ρ)/δ^4) * (x - μ)^4 := by
  have hx₀ : 0 < x := (inv_pos.mpr hN).trans_le hx
  have hμ₀ : 0 < μ := (by positivity : (0 : ℝ) < ρ/2).trans_le hμ
  have hfactor : 0 ≤ (N + 2/ρ)/δ^4 := by positivity
  by_cases hclose : |x - μ| ≤ δ
  · have hxρ : ρ/4 ≤ x := by linarith only [(abs_le.mp hclose).1, hδρ, hμ]
    have hprod : ρ^2/8 ≤ x*μ := by
      calc
        _ = (ρ/4)*(ρ/2) := by ring
        _ ≤ _ := mul_le_mul hxρ hμ (by positivity) hx₀.le
    have heq : x⁻¹ - μ⁻¹ = (μ - x)/(x*μ) := by field_simp [hx₀.ne', hμ₀.ne']
    have hl : |x⁻¹ - μ⁻¹| ≤ ε/2 := by
      rw [heq, abs_div, abs_of_pos (mul_pos hx₀ hμ₀), abs_sub_comm, div_le_iff₀ (mul_pos hx₀ hμ₀)]
      calc
        _ ≤ δ := hclose
        _ ≤ ε * ρ^2 / 16 := hδε
        _ = (ε/2)*(ρ^2/8) := by ring
        _ ≤ _ := mul_le_mul_of_nonneg_left hprod (by positivity)
    exact hl.trans (le_add_of_nonneg_right (mul_nonneg hfactor (by positivity)))
  · have hp : δ^4 ≤ (x - μ)^4 := by
      have h : δ^4 ≤ |x - μ|^4 := pow_le_pow_left₀ hδ.le (le_of_not_ge hclose) _
      simpa only [← abs_pow, abs_of_nonneg (show 0 ≤ (x - μ)^4 by positivity)] using h
    have hxi : x⁻¹ ≤ N := by simpa using (inv_le_inv₀ hx₀ (inv_pos.mpr hN)).2 hx
    have hμi : μ⁻¹ ≤ 2/ρ := by
      simpa [div_eq_mul_inv, mul_comm] using (inv_le_inv₀ hμ₀ (show 0 < ρ/2 by positivity)).2 hμ
    calc
      |x⁻¹ - μ⁻¹| ≤ N + 2/ρ := by
        apply abs_le.mpr
        constructor <;> linarith only [hxi, hμi, inv_nonneg.mpr hx₀.le, inv_nonneg.mpr hμ₀.le, hN.le,
          show 0 ≤ 2/ρ by positivity]
      _ = ((N + 2/ρ)/δ^4) * δ^4 := by field_simp [hδ.ne']
      _ ≤ ((N + 2/ρ)/δ^4) * (x - μ)^4 := mul_le_mul_of_nonneg_left hp hfactor
      _ ≤ _ := le_add_of_nonneg_left (by positivity)

theorem expect_reciprocal_tendsto {Ω : ℕ → Type*} [∀ n, Fintype (Ω n)] [∀ n, Nonempty (Ω n)]
    (x : (n : ℕ) → Ω n → ℝ) (N : ℕ → ℝ) (hN : ∀ n, 0 < N n)
    (hNlarge : Tendsto N atTop atTop) (hx : ∀ n c, (N n)⁻¹ ≤ x n c)
    {ρ D : ℝ} (hρ : 0 < ρ)
    (hm : Tendsto (fun n => 𝔼 c, x n c) atTop (𝓝 ρ))
    (hmoment : ∀ n, (𝔼 c, (x n c - (𝔼 w, x n w))^4) ≤ D/(N n)^2) :
    Tendsto (fun n => 𝔼 c, (x n c)⁻¹) atTop (𝓝 ρ⁻¹) := by
  let μ (n : ℕ) := 𝔼 c, x n c
  let A (n : ℕ) := 𝔼 c, (x n c)⁻¹
  have hdiff : Tendsto (fun n => A n - (μ n)⁻¹) atTop (𝓝 0) := by
    refine Metric.tendsto_nhds.2 ?_
    intro ε hε
    let δ := min (ρ/4) (ε*ρ^2/16)
    have hδ : 0 < δ := lt_min (by positivity) (by positivity)
    have hρ₂ : ρ/2 < ρ := by linarith only [hρ]
    have hμhi : ∀ᶠ n in atTop, ρ/2 < μ n := hm.eventually (Ioi_mem_nhds hρ₂)
    have hInv : Tendsto (fun n => (N n)⁻¹) atTop (𝓝 (0 : ℝ)) :=
      tendsto_inv_atTop_zero.comp hNlarge
    let err (n : ℕ) := ((N n + 2/ρ)/δ^4) * (D/(N n)^2)
    have herr : Tendsto err atTop (𝓝 0) := by
      have hp : Tendsto (fun n => (D/δ^4) * ((N n)⁻¹ + (2/ρ)*((N n)⁻¹)^2)) atTop (𝓝 (0 : ℝ)) := by
        simpa using (hInv.add ((hInv.pow 2).const_mul (2/ρ))).const_mul (D/δ^4)
      apply hp.congr
      intro n
      dsimp only [err]
      field_simp [(hN n).ne', hδ.ne', hρ.ne']
    have herrsmall : ∀ᶠ n in atTop, err n < ε/2 :=
      herr.eventually (Iio_mem_nhds (show 0 < ε/2 by positivity))
    filter_upwards [hμhi, herrsmall] with n hμ hsmall
    rw [Real.dist_eq, sub_zero]
    have he := real_expect_mono (fun c => reciprocal_error_bound (hN n) hρ hμ.le (hx n c)
      hε hδ (min_le_left _ _) (min_le_right _ _))
    rw [expect_add_distrib, Fintype.expect_const, ← mul_expect] at he
    have hpoint := (abs_expect_sub_le (fun c => (x n c)⁻¹) (μ n)⁻¹).trans he
    have hf : 0 ≤ (N n + 2/ρ)/δ^4 :=
      div_nonneg (add_nonneg (hN n).le (by positivity)) (by positivity)
    have hs : ((N n + 2/ρ)/δ^4) * (𝔼 c, (x n c - μ n)^4) ≤ err n :=
      mul_le_mul_of_nonneg_left (hmoment n) hf
    linarith only [hpoint, hs, hsmall]
  have hinv : Tendsto (fun n => (μ n)⁻¹) atTop (𝓝 ρ⁻¹) := hm.inv₀ hρ.ne'
  simpa only [sub_add_cancel, zero_add, A] using hdiff.add hinv

end AverageSize

section PeriodicDegrees

open Finset

end PeriodicDegrees

section ClusterAverage

open Finset Fintype Filter
open scoped Topology

def densityAtColor {V K : Type*} [Fintype V] (G : SimpleGraph V) (c : V → K) : ℝ :=
  (Nat.card (monochromatic G c).ConnectedComponent : ℝ) / Fintype.card V

def expectedUniformComponentSize {V K : Type*} [Fintype V] [DecidableEq V] [Fintype K]
    (G : SimpleGraph V) : ℝ :=
  𝔼 c : V → K, (Fintype.card V : ℝ) / Nat.card (monochromatic G c).ConnectedComponent

private theorem densityAtColor_fourth_moment {V K : Type*} [Fintype V] [DecidableEq V] [Nonempty V]
    [Fintype K] [Nonempty K] (G : SimpleGraph V) {d : ℝ} (hd : 0 ≤ d)
    (hc : CoordinateBound (fun c : V → K => (Nat.card (monochromatic G c).ConnectedComponent : ℝ)) d) :
    (𝔼 c : V → K, (densityAtColor G c - (𝔼 w : V → K, densityAtColor G w))^4) ≤
      (4*d^4)/(Fintype.card V : ℝ)^2 := by
  let N : ℝ := Fintype.card V
  let count (c : V → K) : ℝ := Nat.card (monochromatic G c).ConnectedComponent
  have hN : 0 < N := by
    dsimp [N]
    exact_mod_cast (Fintype.card_pos (α := V))
  have hm : (𝔼 c : V → K, densityAtColor G c) = (𝔼 c, count c)/N := by
    unfold densityAtColor
    exact (Finset.expect_div _ count N).symm
  have h := bounded_fourth_moment hd hc
  calc
    _ = (𝔼 c, (count c - (𝔼 w, count w))^4)/N^4 := by
      rw [hm]
      change (𝔼 c, (count c/N - (𝔼 w, count w)/N)^4) = _
      simp only [← sub_div, div_pow, ← expect_div]
    _ ≤ (4*N^2*d^4)/N^4 := div_le_div_of_nonneg_right h (by positivity)
    _ = _ := by
      change _ = (4*d^4)/N^2
      field_simp [hN.ne']

theorem graph_component_mean_tendsto {V : ℕ → Type*} {K : Type*} [Fintype K] [Nonempty K]
    [∀ n, Fintype (V n)] [∀ n, DecidableEq (V n)] [∀ n, Nonempty (V n)]
    (G : ∀ n, SimpleGraph (V n)) {d : ℝ} (hd : 0 ≤ d)
    (hbound : ∀ n, CoordinateBound
      (fun c : V n → K => (Nat.card (monochromatic (G n) c).ConnectedComponent : ℝ)) d)
    (hsize : Tendsto (fun n => (Fintype.card (V n) : ℝ)) atTop atTop)
    {ρ : ℝ} (hρ : 0 < ρ) (hlim : Tendsto (fun n => 𝔼 c : V n → K, densityAtColor (G n) c) atTop (𝓝 ρ)) :
    Tendsto (fun n => expectedUniformComponentSize (K := K) (G n)) atTop (𝓝 ρ⁻¹) := by
  let N (n : ℕ) : ℝ := Fintype.card (V n)
  have hN (n : ℕ) : 0 < N n := by
    dsimp [N]
    exact_mod_cast (Fintype.card_pos (α := V n))
  have hx (n : ℕ) (c : V n → K) : (N n)⁻¹ ≤ densityAtColor (G n) c := by
    have hcard : 1 ≤ Nat.card (monochromatic (G n) c).ConnectedComponent := Nat.card_pos
    change (N n)⁻¹ ≤ (Nat.card (monochromatic (G n) c).ConnectedComponent : ℝ) / N n
    simpa only [one_div] using div_le_div_of_nonneg_right
      (show (1 : ℝ) ≤ Nat.card (monochromatic (G n) c).ConnectedComponent by exact_mod_cast hcard) (hN n).le
  have hconv := expect_reciprocal_tendsto (fun n (c : V n → K) => densityAtColor (G n) c)
    N hN hsize hx hρ hlim (fun n => densityAtColor_fourth_moment (G n) hd (hbound n))
  simpa only [expectedUniformComponentSize, densityAtColor, inv_div] using hconv

end ClusterAverage

section InducedPatch

open Finset Fintype

end InducedPatch

end

end MO407222
end MO407222_Honeycomb
section MO407222_Dual
open Finset OMA.S_mo_407222
open scoped BigOperators

namespace MO407222.Tiling

open MO407222.Geometry

theorem mem_window_iff (T : PlaneTiling) (r : ℕ) (i : T.Cell) :
    i ∈ T.window r ↔ ∃ p, p ∈ (T.tile i).region ∧ p ∈ windowBox r := by
  unfold PlaneTiling.window
  exact (T.finiteWindows r).mem_toFinset

end MO407222.Tiling
end MO407222_Dual
section MO407222_Periodic

namespace MO407222

open Filter Finset OMA.S_mo_407222 SimpleGraph
open scoped BigOperators Classical ENNReal Topology

private theorem rooted_stat_le {V W : Type} [Fintype V] [Fintype W]
    {G : SimpleGraph V} {H : SimpleGraph W} (e : G →g H) (he : Function.Injective e) (v : V) :
    cellsInCluster G v ≤ cellsInCluster H (e v) := by
  unfold cellsInCluster
  exact_mod_cast calc
    ((G.connectedComponentMk v).supp).ncard = (e '' (G.connectedComponentMk v).supp).ncard :=
      (Set.ncard_image_of_injective _ he).symm
    _ ≤ ((H.connectedComponentMk (e v)).supp).ncard := by
      apply Set.ncard_le_ncard _ (Set.toFinite _)
      rintro _ ⟨w,hw,rfl⟩
      simp only [ConnectedComponent.mem_supp_iff, ConnectedComponent.eq] at hw ⊢
      exact hw.map e

theorem finite_rootAverage_le_of_hom {V W : Type} [Fintype V] [Fintype W]
    {G : SimpleGraph V} {H : SimpleGraph W} (e : G →g H) (he : Function.Injective e)
    (k : ℕ) [NeZero k] (v : V) :
    edgeAverage G k (fun H' => cellsInCluster H' v) ≤
      edgeAverage H k (fun H' => cellsInCluster H' (e v)) := by
  let i : V ↪ W := ⟨e,he⟩
  rw [← finite_edge_average, ← finite_edge_average]
  have nPow (α : Type) [Fintype α] : Fintype.card (α → Fin k) = k ^ Fintype.card α := by
    rw [Fintype.card_pi]
    simp
  simp only [← Nat.cast_pow, ← nPow, ← Fintype.expect_eq_sum_div_card]
  rw [← expect_restrict_embedding i]
  simp only [Fintype.expect_eq_sum_div_card]
  apply div_le_div_of_nonneg_right (sum_le_sum ?_) (by positivity)
  intro c _
  let e' : monoGraph G (c ∘ i) →g monoGraph H c := ⟨i,fun h => ⟨e.map_adj h.1,h.2⟩⟩
  exact rooted_stat_le e' he v

noncomputable def latticeSquare (r : ℕ) : Finset (ℤ × ℤ) :=
  Icc (-(r : ℤ)) (r : ℤ) ×ˢ Icc (-(r : ℤ)) (r : ℤ)

@[simp] theorem mem_latticeSquare (r : ℕ) (v : ℤ × ℤ) : v ∈ latticeSquare r ↔
    |v.1| ≤ (r : ℤ) ∧ |v.2| ≤ (r : ℤ) := by
  simp only [latticeSquare, mem_product, mem_Icc, abs_le]


end MO407222
end MO407222_Periodic
section MO407222_Spatial

namespace MO407222

open Filter Finset OMA.S_mo_407222 SimpleGraph
open scoped BigOperators Classical ENNReal Topology

noncomputable def expectedClusterMass {V : Type} [Fintype V] (G : SimpleGraph V) (k : ℕ) : ℚ :=
  ∑ v : V, edgeAverage G k (fun H => cellsInCluster H v)

theorem meanOverColors_cell_eq_mass_div_card {V : Type} [Fintype V] (G : SimpleGraph V) (k : ℕ) :
    meanOverColors .cell G k = expectedClusterMass G k / Fintype.card V := by
  let := Classical.decEq V
  unfold meanOverColors meanInGraph expectedClusterMass
  simp_rw [← finite_edge_average]
  simp only [div_eq_mul_inv, ← sum_mul]
  rw [sum_comm (s := (univ : Finset (V → Fin k))) (t := (univ : Finset V))]
  ring

theorem rootAverage_nonneg {V : Type} [Fintype V] (G : SimpleGraph V) (k : ℕ) (v : V) :
    0 ≤ edgeAverage G k (fun H => cellsInCluster H v) := by
  rw [← finite_edge_average]
  exact div_nonneg (sum_nonneg fun _ _ => Nat.cast_nonneg _) (pow_nonneg (Nat.cast_nonneg _) _)

theorem sum_clusterMass_le {W I : Type} [Fintype W] [Fintype I]
    {V : I → Type} [∀ i, Fintype (V i)] (H : SimpleGraph W) (G : ∀ i, SimpleGraph (V i))
    (e : ∀ i, G i →g H) (he : Function.Injective (fun a : Σ i, V i => e a.1 a.2))
    (k : ℕ) [NeZero k] : (∑ i, expectedClusterMass (G i) k) ≤ expectedClusterMass H k := by
  let f (w : W) := edgeAverage H k (fun H' => cellsInCluster H' w)
  let emb : (Σ i, V i) ↪ W := ⟨fun a => e a.1 a.2,he⟩
  have hInj (i : I) : Function.Injective (e i) := fun v w h => by
    have ha : (⟨i,v⟩ : Σ j, V j) = ⟨i,w⟩ := he h
    simpa using ha
  calc
    _ ≤ ∑ i, ∑ v : V i, f (e i v) := sum_le_sum (fun i _ => sum_le_sum (fun v _ =>
      finite_rootAverage_le_of_hom (e i) (hInj i) k v))
    _ = ∑ a ∈ (univ : Finset (Σ i, V i)).map emb, f a := by
      rw [sum_map, Fintype.sum_sigma]
      rfl
    _ ≤ _ := sum_le_sum_of_subset_of_nonneg (subset_univ _) (fun w _ _ => rootAverage_nonneg H k w)

noncomputable def expectedComponentDeficit {V : Type} [Fintype V] (G : SimpleGraph V) (k : ℕ) : ℚ :=
  𝔼 c : V → Fin k, ((Fintype.card V : ℚ) - Nat.card (monoGraph G c).ConnectedComponent)

theorem sum_componentDeficit_le {W I : Type} [Fintype W] [Fintype I]
    {V : I → Type} [∀ i, Fintype (V i)] (H : SimpleGraph W) (G : ∀ i, SimpleGraph (V i))
    (e : ∀ i, G i →g H) (he : Function.Injective (fun a : Σ i, V i => e a.1 a.2))
    (k : ℕ) [NeZero k] : (∑ i, expectedComponentDeficit (G i) k) ≤ expectedComponentDeficit H k := by
  let emb : (Σ i, V i) ↪ W := ⟨fun a => e a.1 a.2,he⟩
  let U := {w : W // w ∉ Set.range emb}
  let := Fintype.ofFinite U
  let equiv : (Σ i, V i) ⊕ U ≃ W :=
    (Equiv.sumCongr (Equiv.ofInjective emb emb.injective) (Equiv.refl U)).trans
      (Equiv.sumCompl (fun w => w ∈ Set.range emb))
  have hcard : Fintype.card W = (∑ i, Fintype.card (V i)) + Nat.card U := by
    rw [← Fintype.card_congr equiv, Fintype.card_sum, Fintype.card_sigma, Nat.card_eq_fintype_card]
  let Q (i : I) (c : V i → Fin k) : ℚ := (Fintype.card (V i) : ℚ) - Nat.card (monoGraph (G i) c).ConnectedComponent
  let em (i : I) : V i ↪ W := ⟨e i,fun x y h => by
    have eq : (⟨i,x⟩ : Σ j, V j) = ⟨i,y⟩ := he h
    simpa using eq⟩
  have point (c : W → Fin k) : (∑ i, Q i (c ∘ em i)) ≤
      (Fintype.card W : ℚ) - Nat.card (monoGraph H c).ConnectedComponent := by
    let hom (i : I) : monoGraph (G i) (c ∘ em i) →g monoGraph H c :=
      ⟨em i,fun h => ⟨(e i).map_adj h.1,h.2⟩⟩
    have covered (w : W) (hw : ¬ w ∉ Set.range emb) : ∃ i v, hom i v = w := by
      obtain ⟨⟨i,v⟩,hv⟩ := not_not.mp hw
      exact ⟨i,v,hv⟩
    have hc := componentCount_cover (monoGraph H c) (fun i => monoGraph (G i) (c ∘ em i))
      hom (fun w => w ∉ Set.range emb) covered
    have hcard' := (show (Fintype.card W : ℚ) = (∑ i, (Fintype.card (V i) : ℚ)) + Nat.card U by exact_mod_cast hcard)
    have hc' : (Nat.card (monoGraph H c).ConnectedComponent : ℚ) ≤
        (∑ i, (Nat.card (monoGraph (G i) (c ∘ em i)).ConnectedComponent : ℚ)) + Nat.card U := by
      exact_mod_cast hc
    simp only [Q, sum_sub_distrib]
    linarith
  change (∑ i, 𝔼 c : V i → Fin k, Q i c) ≤ _
  simp_rw [← expect_restrict_embedding (em _) (Q _) ]
  rw [← expect_sum_comm]
  simp only [expectedComponentDeficit, Fintype.expect_eq_sum_div_card]
  exact div_le_div_of_nonneg_right (sum_le_sum (fun c _ => point c)) (by positivity)

theorem sum_min_le_min_sums {I : Type} (s : Finset I) (f g : I → ℝ) :
    (∑ i ∈ s, min (f i) (g i)) ≤ min (∑ i ∈ s, f i) (∑ i ∈ s, g i) :=
  le_min (sum_le_sum fun _ _ => min_le_left _ _) (sum_le_sum fun _ _ => min_le_right _ _)

theorem tendsto_of_capped_limits {X : Type} {l : Filter X} (f : X → ℝ≥0∞)
    (h : ∀ n : ℕ, ∃ m : ℝ≥0∞, Tendsto (fun x => min (f x) (n : ℝ≥0∞)) l (𝓝 m)) :
    ∃ m : ℝ≥0∞, Tendsto f l (𝓝 m) := by
  choose m hm using h
  by_cases hb : ∃ n, m n < (n : ℝ≥0∞)
  · obtain ⟨n,hn⟩ := hb
    refine ⟨m n,(hm n).congr' ?_⟩
    filter_upwards [(tendsto_order.mp (hm n)).2 n hn] with x hx
    by_cases he : f x ≤ (n : ℝ≥0∞)
    · exact min_eq_left he
    · rw [min_eq_right (le_of_not_ge he)] at hx
      exact (lt_irrefl _ hx).elim
  · refine ⟨∞,tendsto_order.2 ⟨?_,fun _ h' => (not_lt_of_ge le_top h').elim⟩⟩
    intro a ha
    obtain ⟨n,hn⟩ := ENNReal.exists_nat_gt ha.ne
    have hlt : a < m n := hn.trans_le (le_of_not_gt fun h' => hb ⟨n,h'⟩)
    filter_upwards [(tendsto_order.mp (hm n)).1 a hlt] with x hx
    exact hx.trans_le (min_le_left _ _)

private theorem inv_expect_le_expect_inv {Ω : Type} [Fintype Ω] [Nonempty Ω]
    (x : Ω → ℝ) (hx : ∀ a, 0 < x a) : (𝔼 a, x a)⁻¹ ≤ 𝔼 a, (x a)⁻¹ := by
  let m := 𝔼 a, x a
  have hm : 0 < m := by
    unfold m
    rw [Fintype.expect_eq_sum_div_card]
    exact div_pos (sum_pos (fun a _ => hx a) univ_nonempty) (by exact_mod_cast Fintype.card_pos (α := Ω))
  have ht (a : Ω) : 2*m⁻¹ - x a * (m^2)⁻¹ ≤ (x a)⁻¹ := by
    rw [← one_div (x a), le_div_iff₀ (hx a)]
    field_simp
    nlinarith [sq_nonneg (m-x a)]
  have he : (𝔼 a, (2*m⁻¹ - x a * (m^2)⁻¹)) ≤ (𝔼 a, (x a)⁻¹) := by
    simp only [Fintype.expect_eq_sum_div_card]
    exact div_le_div_of_nonneg_right (sum_le_sum fun a _ => ht a) (by positivity)
  have distrib : (𝔼 a, (x a * (m^2)⁻¹)) = m * (m^2)⁻¹ := by
    conv => left; simp only [Fintype.expect_eq_sum_div_card, ← sum_mul]
    change (∑ a, x a) * (m^2)⁻¹ / (Fintype.card Ω : ℝ) = m * (m^2)⁻¹
    rw [show m = (∑ a, x a) / (Fintype.card Ω : ℝ) from Fintype.expect_eq_sum_div_card _]
    ring
  rw [expect_sub_distrib, expect_const univ_nonempty, distrib] at he
  change (2*m⁻¹ - m * (m^2)⁻¹) ≤ _ at he
  have eq : 2*m⁻¹ - m * (m^2)⁻¹ = m⁻¹ := by field_simp; norm_num
  exact eq ▸ he

private theorem densityAtColor_pos {V K : Type} [Fintype V] [Nonempty V] (G : SimpleGraph V)
    (c : V → K) : 0 < densityAtColor G c := by
  unfold densityAtColor
  exact div_pos (by exact_mod_cast Nat.card_pos (α := (monochromatic G c).ConnectedComponent))
    (by exact_mod_cast Fintype.card_pos (α := V))

theorem graph_component_mean_converges {V : ℕ → Type} {K : Type} [Fintype K] [Nonempty K]
    [∀ n, Fintype (V n)] [∀ n, DecidableEq (V n)] [∀ n, Nonempty (V n)]
    (G : ∀ n, SimpleGraph (V n)) {d : ℝ} (hd : 0 ≤ d)
    (hbound : ∀ n, CoordinateBound
      (fun c : V n → K => (Nat.card (monochromatic (G n) c).ConnectedComponent : ℝ)) d)
    (hsize : Tendsto (fun n => (Fintype.card (V n) : ℝ)) atTop atTop)
    {ρ : ℝ} (hlim : Tendsto (fun n => 𝔼 c : V n → K, densityAtColor (G n) c) atTop (𝓝 ρ)) :
    ∃ m : ℝ≥0∞, Tendsto (fun n => ENNReal.ofReal (expectedUniformComponentSize (K := K) (G n)))
      atTop (𝓝 m) := by
  let D (n : ℕ) := 𝔼 c : V n → K, densityAtColor (G n) c
  have hD (n : ℕ) : 0 < D n := by
    unfold D
    rw [Fintype.expect_eq_sum_div_card]
    exact div_pos (sum_pos (fun c _ => densityAtColor_pos (G n) c) univ_nonempty) (by positivity)
  by_cases hp : 0 < ρ
  · exact ⟨ENNReal.ofReal ρ⁻¹,(ENNReal.continuous_ofReal.tendsto _).comp
      (graph_component_mean_tendsto G hd hbound hsize hp hlim)⟩
  · have hz : ρ = 0 := le_antisymm (le_of_not_gt hp)
      (ge_of_tendsto hlim (Eventually.of_forall fun n => (hD n).le))
    have hDinv : Tendsto (fun n => (D n)⁻¹) atTop atTop := by
      apply tendsto_inv_nhdsGT_zero.comp
      rw [nhdsWithin, tendsto_inf, tendsto_principal]
      rw [hz] at hlim
      exact ⟨hlim,Eventually.of_forall hD⟩
    have hInvLe (n : ℕ) : (D n)⁻¹ ≤ expectedUniformComponentSize (K := K) (G n) := by
      have h := inv_expect_le_expect_inv (densityAtColor (K := K) (G n)) (densityAtColor_pos (G n))
      simpa only [expectedUniformComponentSize, densityAtColor, inv_div, D] using h
    exact ⟨∞,ENNReal.tendsto_ofReal_atTop.comp (tendsto_atTop_mono hInvLe hDinv)⟩

theorem meanOverColors_cluster_eq_expectedComponentSize {V : Type} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) (k : ℕ) :
    (meanOverColors .cluster G k : ℝ) = expectedUniformComponentSize (K := Fin k) G := by
  unfold meanOverColors meanInGraph expectedUniformComponentSize
  simp only [Fintype.expect_eq_sum_div_card, Fintype.card_pi, Fintype.card_fin, prod_const, card_univ]
  push_cast
  apply congrArg (fun a : ℝ => a / (k : ℝ) ^ Fintype.card V)
  exact sum_congr (by ext c; simp) (fun _ _ => rfl)

end MO407222
end MO407222_Spatial
section MO407222_TileBounds

namespace MO407222

open Filter Finset Set MeasureTheory OMA.S_mo_407222
open scoped BigOperators Classical ENNReal Topology

theorem tile_region_nonempty (t : Tile) : t.region.Nonempty := by
  obtain ⟨e⟩ := t.closedDisk
  have h : (0 : Plane) ∈ windowBox 1 := by simp [windowBox, Prod.le_def]
  exact ⟨(e.symm ⟨0,h⟩).val,(e.symm ⟨0,h⟩).property⟩

theorem region_injective (T : PlaneTiling) : Function.Injective (fun i => (T.tile i).region) := by
  intro i j he
  by_contra hij
  have ht : (_root_.interior (T.tile i).region).Nonempty := by
    apply closure_nonempty_iff.mp
    rw [(T.tile i).regularRegion]
    exact tile_region_nonempty (T.tile i)
  have h := T.disjointInteriors hij
  change (T.tile i).region = (T.tile j).region at he
  change Disjoint (_root_.interior (T.tile i).region) (_root_.interior (T.tile j).region) at h
  rw [← he] at h
  obtain ⟨p,hp⟩ := ht
  exact (Set.disjoint_left.mp h) hp hp

theorem mem_windowBox_dist (p : Plane) (r : ℕ) : p ∈ windowBox r ↔ dist p 0 ≤ r := by
  simp only [windowBox, Set.mem_Icc, Prod.le_def, Prod.dist_eq, max_le_iff, Prod.fst_zero,
    Prod.snd_zero, Real.dist_eq, sub_zero, abs_le]
  tauto

private theorem rectangle_in_window (B : Rectangle) : ∃ r : ℕ, B.openRegion ⊆ windowBox r := by
  obtain ⟨r,hr⟩ := exists_nat_ge (|B.left|+|B.right|+|B.bottom|+|B.top|)
  refine ⟨r,?_⟩
  rintro p ⟨⟨hl,hr'⟩,⟨hb,ht⟩⟩
  change (-(r : ℝ) ≤ p.1 ∧ -(r : ℝ) ≤ p.2) ∧ (p.1 ≤ r ∧ p.2 ≤ r)
  have hL := abs_nonneg B.left
  have hR := abs_nonneg B.right
  have hB := abs_nonneg B.bottom
  have hT := abs_nonneg B.top
  have hl' : -(r : ℝ) ≤ B.left := by linarith [neg_abs_le B.left]
  have hr'' : B.right ≤ (r : ℝ) := by linarith [le_abs_self B.right]
  have hb' : -(r : ℝ) ≤ B.bottom := by linarith [neg_abs_le B.bottom]
  have ht' : B.top ≤ (r : ℝ) := by linarith [le_abs_self B.top]
  exact ⟨⟨hl'.trans hl.le,hb'.trans hb.le⟩,⟨hr'.le.trans hr'',ht.le.trans ht'⟩⟩

private theorem finite_contained (T : PlaneTiling) (B : Rectangle) :
    {i : T.Cell | (T.tile i).region ⊆ B.openRegion}.Finite := by
  obtain ⟨r,hr⟩ := rectangle_in_window B
  apply (T.finiteWindows r).subset
  intro i hi
  obtain ⟨p,hp⟩ := tile_region_nonempty (T.tile i)
  exact ⟨p,hp,hr (hi hp)⟩

noncomputable def containedTiles (T : PlaneTiling) (B : Rectangle) : Finset T.Cell :=
  (finite_contained T B).toFinset

@[simp] theorem mem_containedTiles (T : PlaneTiling) (B : Rectangle) (i : T.Cell) :
    i ∈ containedTiles T B ↔ (T.tile i).region ⊆ B.openRegion := Set.Finite.mem_toFinset _

theorem containedTiles_disjoint (T : PlaneTiling) {A B : Rectangle}
    (h : Disjoint A.openRegion B.openRegion) : Disjoint (containedTiles T A) (containedTiles T B) := by
  rw [Finset.disjoint_left]
  intro i hi hj
  obtain ⟨p,hp⟩ := tile_region_nonempty (T.tile i)
  exact (Set.disjoint_left.mp h) ((mem_containedTiles T A i).1 hi hp) ((mem_containedTiles T B i).1 hj hp)

theorem containedTiles_mono (T : PlaneTiling) {A B : Rectangle} (h : A.Fits B) :
    containedTiles T A ⊆ containedTiles T B := by
  intro i hi
  exact (mem_containedTiles T B i).2 (((mem_containedTiles T A i).1 hi).trans h.openRegion_subset)

theorem window_nonempty (T : PlaneTiling) (r : ℕ) : (T.window r).Nonempty := by
  obtain ⟨i,hi⟩ := Set.mem_iUnion.1 (show (0 : Plane) ∈ ⋃ j, (T.tile j).region from
    T.covers.symm ▸ Set.mem_univ 0)
  refine ⟨i,(Tiling.mem_window_iff T r i).2 ⟨0,hi,?_⟩⟩
  rw [mem_windowBox_dist, dist_self]
  positivity

private theorem volume_openRegion (B : Rectangle) :
    volume B.openRegion = ENNReal.ofReal B.area := by
  change (volume.prod volume) (Ioo B.left B.right ×ˢ Ioo B.bottom B.top) = _
  simp only [Measure.prod_prod, Real.volume_Ioo]
  change ENNReal.ofReal B.width * ENNReal.ofReal B.height = ENNReal.ofReal B.area
  exact (ENNReal.ofReal_mul B.width_positive.le).symm

private theorem openRegion_square (p : Plane) (r : ℝ) (hr : 0 < r) :
    ((Rectangle.centered r hr).translate p).openRegion = Metric.ball p r := by
  ext q
  change ((-r+p.1 < q.1 ∧ q.1 < r+p.1) ∧ (-r+p.2 < q.2 ∧ q.2 < r+p.2)) ↔ dist q p < r
  simp only [Prod.dist_eq, Real.dist_eq, max_lt_iff, abs_lt]
  constructor <;> rintro ⟨⟨h₁,h₂⟩,⟨h₃,h₄⟩⟩ <;> exact ⟨⟨by linarith,by linarith⟩,⟨by linarith,by linarith⟩⟩

private theorem closedRegion_square (p : Plane) (r : ℝ) (hr : 0 < r) :
    ((Rectangle.centered r hr).translate p).closedRegion = Metric.closedBall p r := by
  ext q
  change ((-r+p.1 ≤ q.1 ∧ q.1 ≤ r+p.1) ∧ (-r+p.2 ≤ q.2 ∧ q.2 ≤ r+p.2)) ↔ dist q p ≤ r
  simp only [Prod.dist_eq, Real.dist_eq, max_le_iff, abs_le]
  constructor <;> rintro ⟨⟨h₁,h₂⟩,⟨h₃,h₄⟩⟩ <;> exact ⟨⟨by linarith,by linarith⟩,⟨by linarith,by linarith⟩⟩

private theorem volume_ball_plane (p : Plane) (r : ℝ) (hr : 0 < r) :
    volume (Metric.ball p r) = ENNReal.ofReal ((2*r)^2) := by
  rw [← openRegion_square p r hr, volume_openRegion, Rectangle.area,
    Rectangle.width_translate, Rectangle.height_translate]
  congr 1
  dsimp [Rectangle.centered, Rectangle.width, Rectangle.height]; ring

private theorem volume_closedBall_plane_zero (r : ℕ) :
    volume (windowBox r) = ENNReal.ofReal ((2*(r : ℝ))^2) := by
  have eq : windowBox r = Icc (-(r : ℝ)) r ×ˢ Icc (-(r : ℝ)) r := by
    ext p; simp only [windowBox, Set.mem_Icc, Prod.le_def, mem_prod]; tauto
  rw [eq]
  change (volume.prod volume) _ = _
  simp only [Measure.prod_prod, Real.volume_Icc]
  rw [← ENNReal.ofReal_mul (by linarith [Nat.cast_nonneg (α := ℝ) r])]
  congr 1
  ring

structure UniformTileBounds (T : PlaneTiling) where
  innerRadius : ℝ
  outerRadius : ℝ
  inner_pos : 0 < innerRadius
  outer_pos : 0 < outerRadius
  center : T.Cell → Plane
  inner_subset : ∀ i, Metric.ball (center i) innerRadius ⊆ _root_.interior (T.tile i).region
  subset_outer : ∀ i, (T.tile i).region ⊆ Metric.closedBall (center i) outerRadius

namespace UniformTileBounds

variable {T : PlaneTiling} (U : UniformTileBounds T)

private theorem inner_balls_disjoint : Pairwise (fun i j : T.Cell =>
    Disjoint (Metric.ball (U.center i) U.innerRadius) (Metric.ball (U.center j) U.innerRadius)) :=
  fun i j h => (T.disjointInteriors h).mono (U.inner_subset i) (U.inner_subset j)

private theorem pack_bound (s : Finset T.Cell) {A : Set Plane} {v : ℝ} (hv : 0 ≤ v)
    (hvol : volume A = ENNReal.ofReal v)
    (h : ∀ i ∈ s, Metric.ball (U.center i) U.innerRadius ⊆ A) :
    (s.card : ℝ) * (2*U.innerRadius)^2 ≤ v := by
  have hm : volume (⋃ i ∈ s, Metric.ball (U.center i) U.innerRadius) ≤ volume A :=
    measure_mono (iUnion₂_subset h)
  have hd : (s : Set T.Cell).PairwiseDisjoint (fun i => Metric.ball (U.center i) U.innerRadius) :=
    fun _ _ _ _ hne => U.inner_balls_disjoint hne
  rw [measure_biUnion_finset hd (fun _ _ => measurableSet_ball),hvol] at hm
  simp_rw [volume_ball_plane _ _ U.inner_pos] at hm
  rw [sum_const, nsmul_eq_mul, ← ENNReal.ofReal_natCast, ← ENNReal.ofReal_mul (by positivity)] at hm
  exact (ENNReal.ofReal_le_ofReal_iff hv).mp hm

theorem card_contained_le (B : Rectangle) :
    ((containedTiles T B).card : ℝ) ≤ ((2*U.innerRadius)^2)⁻¹ * B.area := by
  have h := U.pack_bound (containedTiles T B) B.area_positive.le (volume_openRegion B) (by
    intro i hi
    exact ((U.inner_subset i).trans interior_subset).trans ((mem_containedTiles T B i).1 hi))
  rw [inv_mul_eq_div]
  exact (le_div_iff₀ (by have := U.inner_pos; positivity)).2 h

include U in
theorem exists_degree_bound : ∃ d : ℕ, ∀ (r : ℕ) (v : ↥(T.window r)),
    ((univ : Finset ↥(T.window r)).filter fun w => (T.patch r).Adj v w).card ≤ d := by
  obtain ⟨d,hd⟩ := exists_nat_ge ((2*(2*U.outerRadius+U.innerRadius))^2 / (2*U.innerRadius)^2)
  refine ⟨d,fun r v => ?_⟩
  let e : ↥(T.window r) ↪ T.Cell := ⟨Subtype.val,Subtype.val_injective⟩
  let N := univ.filter fun w => (T.patch r).Adj v w
  let R := 2*U.outerRadius+U.innerRadius
  have hR : 0 < R := by have := U.outer_pos; have := U.inner_pos; dsimp [R]; positivity
  have hpack := U.pack_bound (N.map e) (sq_nonneg (2*R)) (volume_ball_plane (U.center v.val) R hR) (by
    intro i hi
    obtain ⟨w,hw,rfl⟩ := Finset.mem_map.1 hi
    have hadj : T.dual.Adj v.val w.val := (mem_filter.1 hw).2
    obtain ⟨_,p,q,_,hseg⟩ := hadj
    have hp := hseg (left_mem_segment ℝ p q)
    have hpv := U.subset_outer v.val hp.1
    have hpw := U.subset_outer w.val hp.2
    have hvc : dist (U.center w.val) (U.center v.val) ≤ 2*U.outerRadius := by
      rw [two_mul]
      exact (dist_triangle _ p _).trans (add_le_add (by simpa [dist_comm] using hpw) hpv)
    intro z hz
    change dist z (U.center w.val) < U.innerRadius at hz
    change dist z (U.center v.val) < R
    have ht := dist_triangle z (U.center w.val) (U.center v.val)
    dsimp [R]; linarith)
  rw [card_map] at hpack
  have hN := (le_div_iff₀ (show 0 < (2*U.innerRadius)^2 by have := U.inner_pos; positivity)).2 hpack
  exact_mod_cast hN.trans hd

theorem card_window_lower (r : ℕ) : ((2*(r : ℝ))^2) ≤
    ((T.window r).card : ℝ) * (2*U.outerRadius)^2 := by
  have hcover' : windowBox r ⊆ ⋃ i ∈ T.window r, Metric.closedBall (U.center i) U.outerRadius := by
    intro p hp
    obtain ⟨i,hi⟩ := Set.mem_iUnion.1 (show p ∈ ⋃ j, (T.tile j).region from T.covers.symm ▸ mem_univ p)
    exact Set.mem_iUnion₂.2 ⟨i,(Tiling.mem_window_iff T r i).2 ⟨p,hi,hp⟩,U.subset_outer i hi⟩
  have hvol (p : Plane) : volume (Metric.closedBall p U.outerRadius) = ENNReal.ofReal ((2*U.outerRadius)^2) := by
    rw [← closedRegion_square p _ U.outer_pos]
    change (volume.prod volume) (Icc (-U.outerRadius+p.1) (U.outerRadius+p.1) ×ˢ
      Icc (-U.outerRadius+p.2) (U.outerRadius+p.2)) = _
    simp only [Measure.prod_prod, Real.volume_Icc]
    rw [
      show U.outerRadius+p.1-(-U.outerRadius+p.1) = 2*U.outerRadius by ring,
      show U.outerRadius+p.2-(-U.outerRadius+p.2) = 2*U.outerRadius by ring,
      pow_two, ← ENNReal.ofReal_mul (by have := U.outer_pos; positivity)]
  have hm := (measure_mono (μ := volume) hcover').trans (measure_biUnion_finset_le _ _)
  rw [volume_closedBall_plane_zero] at hm
  simp_rw [hvol] at hm
  rw [sum_const, nsmul_eq_mul, ← ENNReal.ofReal_natCast, ← ENNReal.ofReal_mul (by positivity)] at hm
  exact (ENNReal.ofReal_le_ofReal_iff (by positivity)).mp hm

include U in
theorem card_window_tendsto : Tendsto (fun r => ((T.window r).card : ℝ)) atTop atTop := by
  have hR : 0 < (2*U.outerRadius)^2 := by have := U.outer_pos; positivity
  refine tendsto_atTop.2 fun z => ?_
  obtain ⟨n,hn⟩ := exists_nat_ge (max 1 (z*(2*U.outerRadius)^2))
  filter_upwards [eventually_ge_atTop n] with r hr
  have hr' : (n : ℝ) ≤ r := by exact_mod_cast hr
  have h₁ := (le_max_left 1 (z*(2*U.outerRadius)^2)).trans (hn.trans hr')
  have h₂ := (le_max_right 1 (z*(2*U.outerRadius)^2)).trans (hn.trans hr')
  apply (le_of_mul_le_mul_right ?_ hR)
  exact h₂.trans ((show (r : ℝ) ≤ (2*(r : ℝ))^2 by nlinarith [sq_nonneg ((r : ℝ)-1)]).trans
    (U.card_window_lower r))

theorem contained_centered_le_window {r : ℕ} (hr : 0 < (r : ℝ)) :
    containedTiles T (Rectangle.centered r hr) ⊆ T.window r := by
  intro i hi
  obtain ⟨p,hp⟩ := tile_region_nonempty (T.tile i)
  have h := (mem_containedTiles T _ i).1 hi hp
  exact (Tiling.mem_window_iff T r i).2 ⟨p,hp,by
    obtain ⟨⟨h₁,h₂⟩,⟨h₃,h₄⟩⟩ := h
    exact ⟨⟨h₁.le,h₃.le⟩,⟨h₂.le,h₄.le⟩⟩⟩

theorem window_le_contained_centered {r d : ℕ} (hd : 2*U.outerRadius < d) :
    T.window r ⊆ containedTiles T (Rectangle.centered ((r : ℝ)+d) (by
      have : (0 : ℝ) < d := by linarith [U.outer_pos]
      positivity)) := by
  intro i hi
  obtain ⟨p,hp,hw⟩ := (Tiling.mem_window_iff T r i).1 hi
  refine (mem_containedTiles T _ i).2 fun q hq => ?_
  have hpc : dist p (U.center i) ≤ U.outerRadius := U.subset_outer i hp
  have hqc : dist q (U.center i) ≤ U.outerRadius := U.subset_outer i hq
  have hw' := (mem_windowBox_dist p r).1 hw
  have hq' : dist q 0 < (r : ℝ)+d := by
    have hqt := dist_triangle q (U.center i) p
    have hqt' := dist_triangle q p (0 : Plane)
    have hcp : dist (U.center i) p ≤ U.outerRadius := by rwa [dist_comm]
    linarith
  have h := hq'
  simp only [Prod.dist_eq, Prod.fst_zero, Prod.snd_zero, Real.dist_eq, sub_zero, max_lt_iff, abs_lt] at h
  exact h

end UniformTileBounds

end MO407222
end MO407222_TileBounds
section MO407222_WindowLimits

namespace MO407222

open Filter Finset Set OMA.S_mo_407222
open scoped BigOperators Classical ENNReal Topology

def LinearlyRepetitive (T : PlaneTiling) : Prop :=
  ∃ c : ℝ, 1 ≤ c ∧ ∀ (A B : Rectangle) (s : ℝ), 1 ≤ s → A.AtScale s →
    c*s ≤ B.width → c*s ≤ B.height → ∃ u : Plane, (A.translate u).Fits B ∧
      ∀ i ∈ containedTiles T A, ∃ j : T.Cell, (T.tile j).region = (fun p => u+p) '' (T.tile i).region

private theorem containedTiles_translate_hom (T : PlaneTiling) (A : Rectangle) (u : Plane)
    (h : ∀ i ∈ containedTiles T A, ∃ j : T.Cell, (T.tile j).region = (fun p => u+p) '' (T.tile i).region) :
    ∃ e : T.onCells (containedTiles T A) →g T.onCells (containedTiles T (A.translate u)),
      Function.Injective e := by
  choose f hf using fun i : ↥(containedTiles T A) => h i.val i.property
  have hmem (i : ↥(containedTiles T A)) : f i ∈ containedTiles T (A.translate u) := by
    apply (mem_containedTiles T _ _).2
    rw [hf i]
    rintro _ ⟨p,hp,rfl⟩
    exact Rectangle.add_mem_openRegion_translate ((mem_containedTiles T _ _).1 i.property hp)
  have h_injective : Function.Injective f := by
    intro i j he
    apply Subtype.ext
    apply region_injective T
    have e : (fun p => u+p) '' (T.tile i.val).region = (fun p => u+p) '' (T.tile j.val).region := by
      rw [← hf i, ← hf j, he]
    apply Set.image_injective.mpr (add_right_injective u)
    exact e
  let e : T.onCells (containedTiles T A) →g T.onCells (containedTiles T (A.translate u)) :=
    ⟨fun i => ⟨f i,hmem i⟩,?_⟩
  · exact ⟨e,fun i j he => h_injective (congrArg Subtype.val he)⟩
  · intro i j hij
    change T.dual.Adj i.val j.val at hij
    change T.dual.Adj (f i) (f j)
    obtain ⟨hne,p,q,hpq,hseg⟩ := hij
    refine ⟨fun h' => hne (congrArg Subtype.val (h_injective h')),u+p,u+q,fun h' => hpq (add_left_cancel h'),?_⟩
    rw [← segment_translate_image ℝ u p q, hf i, hf j]
    rintro _ ⟨z,hz,rfl⟩
    exact ⟨⟨z,(hseg hz).1,rfl⟩,⟨z,(hseg hz).2,rfl⟩⟩

private def PatchSuperadditive (T : PlaneTiling) (F : Finset T.Cell → ℝ) : Prop :=
  ∀ {I : Type} [Fintype I] (s : I → Finset T.Cell) (t : Finset T.Cell)
    (e : ∀ i, T.onCells (s i) →g T.onCells t),
    Function.Injective (fun a : Σ i, ↥(s i) => e a.1 a.2) → (∑ i, F (s i)) ≤ F t

private theorem PatchSuperadditive.le_of_hom {T : PlaneTiling} {F : Finset T.Cell → ℝ}
    (hF : PatchSuperadditive T F) {s t : Finset T.Cell} (e : T.onCells s →g T.onCells t)
    (he : Function.Injective e) : F s ≤ F t := by
  have h : Function.Injective (fun a : Σ _ : Unit, ↥s => e a.2) := by
    rintro ⟨⟨⟩,i⟩ ⟨⟨⟩,j⟩ hj
    exact congrArg (Sigma.mk ()) (he hj)
  simpa using hF (fun _ : Unit => s) t (fun _ => e) h

private theorem PatchSuperadditive.mono {T : PlaneTiling} {F : Finset T.Cell → ℝ}
    (hF : PatchSuperadditive T F) {s t : Finset T.Cell} (h : s ⊆ t) : F s ≤ F t := by
  let e : T.onCells s →g T.onCells t := ⟨fun i => ⟨i.val,h i.property⟩,fun h' => h'⟩
  exact hF.le_of_hom e (fun _ _ he => Subtype.ext (congrArg (fun v : ↥t => v.val) he))

private theorem PatchSuperadditive.on_containedTiles {T : PlaneTiling} {F : Finset T.Cell → ℝ}
    (hF : PatchSuperadditive T F) : Rectangle.Superadditive (fun B => F (containedTiles T B)) := by
  intro I _ B R hfit hdisj _
  let e (i : I) : T.onCells (containedTiles T (R i)) →g T.onCells (containedTiles T B) :=
    ⟨fun v => ⟨v.val,containedTiles_mono T (hfit i) v.property⟩,fun h => h⟩
  apply hF (fun i => containedTiles T (R i)) _ e
  rintro ⟨i,v⟩ ⟨j,w⟩ h
  have he : v.val = w.val := congrArg Subtype.val h
  by_cases hij : i = j
  · subst j
    exact congrArg (Sigma.mk i) (Subtype.ext he)
  · exact ((Finset.disjoint_left.mp (containedTiles_disjoint T (hdisj hij))) v.property
      (he.symm ▸ w.property)).elim

private theorem PatchSuperadditive.repeats {T : PlaneTiling} {F : Finset T.Cell → ℝ}
    (hF : PatchSuperadditive T F) (hrep : LinearlyRepetitive T) :
    ∃ c : ℝ, 1 ≤ c ∧ Rectangle.Repeats (fun B => F (containedTiles T B)) c := by
  obtain ⟨c,hc,h⟩ := hrep
  refine ⟨c,hc,fun A B s hs hA hbw hbh => ?_⟩
  obtain ⟨u,hfit,hu⟩ := h A B s hs hA hbw hbh
  obtain ⟨e,he⟩ := containedTiles_translate_hom T A u hu
  exact ⟨A.translate u,hfit,A.width_translate u,A.height_translate u,hF.le_of_hom e he⟩

private noncomputable def cap (F : Rectangle → ℝ) (m : ℝ) (B : Rectangle) : ℝ :=
  min (F B) (m * B.area)

private theorem cap_superadditive {F : Rectangle → ℝ} (hF : Rectangle.Superadditive F) (m : ℝ) :
    Rectangle.Superadditive (cap F m) := by
  intro I _ B R hfit hdisj harea
  refine (sum_min_le_min_sums univ (fun i => F (R i)) (fun i => m*(R i).area)).trans (min_le_min ?_ ?_)
  · exact hF B R hfit hdisj harea
  · rw [← mul_sum, harea]

private theorem cap_repeats {F : Rectangle → ℝ} {c : ℝ} (h : Rectangle.Repeats F c) (m : ℝ) :
    Rectangle.Repeats (cap F m) c := by
  intro A B s hs hA hw hh
  obtain ⟨Q,hfit,hqw,hqh,hf⟩ := h A B s hs hA hw hh
  refine ⟨Q,hfit,hqw,hqh,min_le_min hf (le_of_eq ?_)⟩
  simp [Rectangle.area, hqw, hqh]

private theorem normalized_cap (F : Rectangle → ℝ) (m : ℝ) (B : Rectangle) :
    Rectangle.normalized (cap F m) B = min (Rectangle.normalized F B) m := by
  unfold Rectangle.normalized cap
  rw [div_eq_mul_inv, min_mul_of_nonneg _ _ (inv_nonneg.mpr B.area_positive.le),
    show m * B.area * B.area⁻¹ = m by rw [mul_assoc, mul_inv_cancel₀ B.area_positive.ne', mul_one],
    div_eq_mul_inv]

private noncomputable def squareArea (r : ℕ) : ℝ := (2*(r : ℝ))^2

private theorem centered_area {r : ℕ} (hr : 0 < (r : ℝ)) :
    (Rectangle.centered r hr).area = squareArea r := by
  dsimp [Rectangle.centered, Rectangle.area, Rectangle.width, Rectangle.height, squareArea]
  ring

private theorem squareArea_pos {r : ℕ} (hr : 0 < r) : 0 < squareArea r := by
  have hr' : (0 : ℝ) < r := by exact_mod_cast hr
  unfold squareArea
  positivity

private theorem squareArea_mono : Monotone squareArea := by
  intro r s hrs
  have h : (r : ℝ) ≤ s := by exact_mod_cast hrs
  exact pow_le_pow_left₀ (by positivity) (by linarith) _

private theorem shift_nat_atTop (d : ℕ) : Tendsto (fun r : ℕ => r+d) atTop atTop :=
  tendsto_atTop_mono (fun r => Nat.le_add_right r d) tendsto_id

private theorem squareArea_ratio (d : ℕ) :
    Tendsto (fun r : ℕ => squareArea (r+1+d)/squareArea (r+1)) atTop (𝓝 1) := by
  have h := (tendsto_const_div_atTop_nhds_zero_nat (d : ℝ)).comp (shift_nat_atTop 1)
  have h' := ((tendsto_const_nhds (x := (1 : ℝ))).add h).pow 2
  have ht : Tendsto (fun r : ℕ => (1 + (d : ℝ)/((r : ℝ)+1))^2) atTop (𝓝 1) := by
    simpa only [Function.comp_def, Nat.cast_add, Nat.cast_one, add_zero, one_pow] using h'
  refine ht.congr fun r => ?_
  have hn : (0 : ℝ) < (r : ℝ)+1 := by positivity
  simp only [squareArea, Nat.cast_add, Nat.cast_one]
  field_simp

private noncomputable def windowDensity {T : PlaneTiling} (F : Finset T.Cell → ℝ) (r : ℕ) : ℝ :=
  F (T.window r)/squareArea r

private theorem capped_windowDensity_tendsto {T : PlaneTiling} (U : UniformTileBounds T)
    (hrep : LinearlyRepetitive T) {F : Finset T.Cell → ℝ} (hF : PatchSuperadditive T F)
    (hp : ∀ a, 0 ≤ F a) (m : ℕ) : ∃ L : ℝ,
    Tendsto (fun r => min (windowDensity F r) (m : ℝ)) atTop (𝓝 L) := by
  obtain ⟨c,hc,hr⟩ := hF.repeats hrep
  obtain ⟨L,hL⟩ := Rectangle.centered_tendsto_normalized hc (cap_superadditive hF.on_containedTiles m)
    (cap_repeats hr m) (fun B => le_min (hp _) (by positivity [B.area_positive])) (fun B _ _ => min_le_right _ _)
  obtain ⟨d,hd⟩ := exists_nat_gt (2*U.outerRadius)
  have hr (r : ℕ) : (0 : ℝ) < ((r+1 : ℕ) : ℝ) := by positivity
  let v (r : ℕ) := min (F (containedTiles T (Rectangle.centered (r+1 : ℕ) (hr r)))/squareArea (r+1)) (m : ℝ)
  have hv : Tendsto v atTop (𝓝 L) := by
    refine hL.congr fun r => ?_
    rw [normalized_cap]
    have he : Rectangle.centered ((r : ℝ)+1) (by positivity) = Rectangle.centered (r+1 : ℕ) (hr r) := by
      simp [Nat.cast_add, Nat.cast_one]
    rw [he]
    simp only [Rectangle.normalized, centered_area, v]
  have hlarge := ((squareArea_ratio d).mul (hv.comp (shift_nat_atTop d)))
  have halg (r : ℕ) : (r+d)+1 = (r+1)+d := by omega
  have hlow (r : ℕ) : v r ≤ min (windowDensity F (r+1)) m := by
    apply min_le_min_right
    exact div_le_div_of_nonneg_right (hF.mono (UniformTileBounds.contained_centered_le_window (hr r)))
      (squareArea_pos (by omega)).le
  have hhigh (r : ℕ) : min (windowDensity F (r+1)) m ≤ squareArea (r+1+d)/squareArea (r+1) * v (r+d) := by
    let lo := squareArea (r+1)
    let hi := squareArea (r+d+1)
    have hlo : 0 < lo := squareArea_pos (by omega)
    have hhi : 0 < hi := squareArea_pos (by omega)
    have hrat : 1 ≤ hi/lo := (le_div_iff₀ hlo).2 (by simpa using squareArea_mono (show r+1 ≤ r+d+1 by omega))
    have hf' : F (T.window (r+1)) ≤ F (containedTiles T (Rectangle.centered (r+d+1 : ℕ) (hr (r+d)))) := by
      have h := hF.mono (U.window_le_contained_centered (r := r+1) hd)
      simpa only [halg, Nat.cast_add, Nat.cast_one] using h
    rw [show squareArea (r+1+d) = hi from congrArg squareArea (halg r).symm]
    let q := F (containedTiles T (Rectangle.centered (r+d+1 : ℕ) (hr (r+d))))
    change min (F (T.window (r+1))/lo) m ≤ (hi/lo) * min (q/hi) m
    rw [mul_min_of_nonneg _ _ (by positivity)]
    apply min_le_min
    · calc
        _ ≤ q/lo := div_le_div_of_nonneg_right hf' hlo.le
        _ = _ := by field_simp
    · exact (by simpa using mul_le_mul_of_nonneg_right hrat (Nat.cast_nonneg (α := ℝ) m))
  refine ⟨L,(tendsto_add_atTop_iff_nat 1).1 ?_⟩
  have hlarge' : Tendsto (fun r => squareArea (r+1+d)/squareArea (r+1) * v (r+d)) atTop (𝓝 L) := by
    simpa only [one_mul, Function.comp_def] using hlarge
  exact tendsto_of_tendsto_of_tendsto_of_le_of_le hv hlarge' hlow hhigh

private theorem windowDensity_tendsto {T : PlaneTiling} (U : UniformTileBounds T)
    (hrep : LinearlyRepetitive T) {F : Finset T.Cell → ℝ} (hF : PatchSuperadditive T F)
    (hp : ∀ a, 0 ≤ F a) : ∃ m : ℝ≥0∞, Tendsto (fun r => ENNReal.ofReal (windowDensity F r)) atTop (𝓝 m) := by
  apply tendsto_of_capped_limits
  intro n
  obtain ⟨L,hL⟩ := capped_windowDensity_tendsto U hrep hF hp n
  refine ⟨ENNReal.ofReal L,?_⟩
  simpa only [Function.comp_def, ENNReal.ofReal_min, ENNReal.ofReal_natCast] using
    (ENNReal.continuous_ofReal.tendsto L).comp hL

private theorem eventually_windowDensity_le {T : PlaneTiling} (U : UniformTileBounds T)
    {F : Finset T.Cell → ℝ} (hF : PatchSuperadditive T F) (hcard : ∀ s, F s ≤ s.card) :
    ∃ M : ℝ, ∀ᶠ r : ℕ in atTop, windowDensity F r ≤ M := by
  obtain ⟨d,hd⟩ := exists_nat_gt (2*U.outerRadius)
  let a := ((2*U.innerRadius)^2)⁻¹
  have ha : 0 ≤ a := by dsimp [a]; positivity
  have hratio := (tendsto_order.1 (squareArea_ratio d)).2 2 (by norm_num)
  obtain ⟨n,hn⟩ := Filter.eventually_atTop.1 hratio
  refine ⟨a*2,?_⟩
  filter_upwards [eventually_ge_atTop (n+1)] with r hr
  have rp : 0 < r := by omega
  have hA : 0 < squareArea r := squareArea_pos rp
  have hR := hn (r-1) (by omega)
  have one_add : r-1+1 = r := by omega
  rw [one_add] at hR
  have hr' : (0 : ℝ) < r := by exact_mod_cast rp
  let B := Rectangle.centered ((r : ℝ)+d) (by positivity)
  have haB : B.area = squareArea (r+d) := by
    have hrd : (0 : ℝ) < ((r+d : ℕ) : ℝ) := by positivity
    simpa only [B, Nat.cast_add] using centered_area hrd
  have h' : F (T.window r) ≤ a * squareArea (r+d) := by
    calc
      _ ≤ F (containedTiles T B) := hF.mono (U.window_le_contained_centered hd)
      _ ≤ ((containedTiles T B).card : ℝ) := hcard _
      _ ≤ a * squareArea (r+d) := by rw [← haB]; exact U.card_contained_le B
  calc
    windowDensity F r ≤ (a*squareArea (r+d))/squareArea r := div_le_div_of_nonneg_right h' hA.le
    _ = a*(squareArea (r+d)/squareArea r) := by ring
    _ ≤ a*2 := mul_le_mul_of_nonneg_left hR.le ha

private theorem bounded_windowDensity_tendsto {T : PlaneTiling} (U : UniformTileBounds T)
    (hrep : LinearlyRepetitive T) {F : Finset T.Cell → ℝ} (hF : PatchSuperadditive T F)
    (hp : ∀ a, 0 ≤ F a) (hcard : ∀ s, F s ≤ s.card) : ∃ L : ℝ,
    Tendsto (windowDensity F) atTop (𝓝 L) := by
  obtain ⟨M,hM⟩ := eventually_windowDensity_le U hF hcard
  obtain ⟨m,hm⟩ := exists_nat_ge M
  obtain ⟨L,hL⟩ := capped_windowDensity_tendsto U hrep hF hp m
  refine ⟨L,hL.congr' ?_⟩
  filter_upwards [hM] with r hr
  exact min_eq_left (hr.trans hm)

private theorem card_superadditive (T : PlaneTiling) : PatchSuperadditive T (fun s => s.card) := by
  intro I _ s t e he
  have h := Fintype.card_le_of_injective (fun a : Σ i, ↥(s i) => e a.1 a.2) he
  rw [Fintype.card_sigma] at h
  simp only [Fintype.card_coe] at h
  change (∑ i, ((s i).card : ℝ)) ≤ t.card
  exact_mod_cast h

private noncomputable def patchMass (T : PlaneTiling) (k : ℕ) (s : Finset T.Cell) : ℝ :=
  expectedClusterMass (T.onCells s) k

private noncomputable def patchDeficit (T : PlaneTiling) (k : ℕ) (s : Finset T.Cell) : ℝ :=
  expectedComponentDeficit (T.onCells s) k

private theorem patchMass_superadditive (T : PlaneTiling) (k : ℕ) [NeZero k] :
    PatchSuperadditive T (patchMass T k) := by
  intro I _ s t e he
  change (∑ i, (expectedClusterMass (T.onCells (s i)) k : ℝ)) ≤ (expectedClusterMass (T.onCells t) k : ℝ)
  exact_mod_cast sum_clusterMass_le (T.onCells t) (fun i => T.onCells (s i)) e he k

private theorem patchDeficit_superadditive (T : PlaneTiling) (k : ℕ) [NeZero k] :
    PatchSuperadditive T (patchDeficit T k) := by
  intro I _ s t e he
  change (∑ i, (expectedComponentDeficit (T.onCells (s i)) k : ℝ)) ≤ (expectedComponentDeficit (T.onCells t) k : ℝ)
  exact_mod_cast sum_componentDeficit_le (T.onCells t) (fun i => T.onCells (s i)) e he k

private theorem patchMass_nonneg (T : PlaneTiling) (k : ℕ) (s : Finset T.Cell) : 0 ≤ patchMass T k s := by
  unfold patchMass expectedClusterMass
  exact_mod_cast sum_nonneg fun v _ => rootAverage_nonneg (T.onCells s) k v

private theorem componentCount_le_card {V : Type} [Fintype V] (G : SimpleGraph V) :
    Nat.card G.ConnectedComponent ≤ Fintype.card V := by
  rw [← Nat.card_eq_fintype_card]
  exact Nat.card_le_card_of_surjective G.connectedComponentMk (fun c => c.ind (fun v => ⟨v,rfl⟩))

private theorem patchDeficit_nonneg (T : PlaneTiling) (k : ℕ) (s : Finset T.Cell) : 0 ≤ patchDeficit T k s := by
  let := Classical.decEq ↥s
  unfold patchDeficit expectedComponentDeficit
  suffices h : (0 : ℚ) ≤ 𝔼 c : ↥s → Fin k,
    ((Fintype.card ↥s : ℚ) - Nat.card (monoGraph (T.onCells s) c).ConnectedComponent) by exact_mod_cast h
  simp only [Fintype.expect_eq_sum_div_card]
  apply div_nonneg _ (by positivity)
  apply sum_nonneg
  intro c _
  apply sub_nonneg.mpr
  exact_mod_cast (componentCount_le_card (monoGraph (T.onCells s) c))

private theorem patchDeficit_le_card (T : PlaneTiling) (k : ℕ) [NeZero k] (s : Finset T.Cell) :
    patchDeficit T k s ≤ s.card := by
  let := Classical.decEq ↥s
  unfold patchDeficit expectedComponentDeficit
  have h : (𝔼 c : ↥s → Fin k, ((Fintype.card ↥s : ℚ) - Nat.card (monoGraph (T.onCells s) c).ConnectedComponent)) ≤
      𝔼 _c : ↥s → Fin k, (Fintype.card ↥s : ℚ) := by
    simp only [Fintype.expect_eq_sum_div_card]
    exact div_le_div_of_nonneg_right (sum_le_sum fun _ _ => sub_le_self _ (by positivity)) (by positivity)
  rw [expect_const univ_nonempty] at h
  rw [← Fintype.card_coe s]
  exact_mod_cast h

private theorem density_eq_one_sub_deficit {V : Type} [Fintype V] [Nonempty V]
    (G : SimpleGraph V) (k : ℕ) [NeZero k] :
    (𝔼 c : V → Fin k, densityAtColor G c) = 1 - (expectedComponentDeficit G k : ℝ)/Fintype.card V := by
  let D (c : V → Fin k) := Nat.card (monochromatic G c).ConnectedComponent
  have hD : (expectedComponentDeficit G k : ℝ) = Fintype.card V - 𝔼 c : V → Fin k, (D c : ℝ) := by
    rw [expectedComponentDeficit, expect_sub_distrib, expect_const univ_nonempty]
    simp only [Fintype.expect_eq_sum_div_card]
    push_cast
    rfl
  have hN : (Fintype.card V : ℝ) ≠ 0 := by exact_mod_cast Fintype.card_ne_zero
  unfold densityAtColor
  rw [← expect_div, hD]
  change (𝔼 c, (D c : ℝ))/Fintype.card V = _
  field_simp
  ring

private theorem positive_card_density_limit {T : PlaneTiling} (U : UniformTileBounds T) {N : ℝ}
    (hN : Tendsto (windowDensity (T := T) (fun s => s.card)) atTop (𝓝 N)) : 0 < N := by
  have hR : 0 < (2*U.outerRadius)^2 := by have := U.outer_pos; positivity
  apply lt_of_lt_of_le (show 0 < ((2*U.outerRadius)^2)⁻¹ from inv_pos.mpr hR)
  apply ge_of_tendsto hN
  filter_upwards [eventually_ge_atTop (1 : ℕ)] with r hr
  apply (le_div_iff₀ (squareArea_pos hr)).2
  rw [inv_mul_eq_div]
  exact (div_le_iff₀ hR).2 (U.card_window_lower r)

theorem spatialAnswer_of_linearlyRepetitive (T : PlaneTiling) (U : UniformTileBounds T)
    (hrep : LinearlyRepetitive T) (k : ℕ) (hk : 0 < k) (s : Sampling) : HasMean T s k (spatialAnswer T s k) := by
  let : NeZero k := ⟨hk.ne'⟩
  obtain ⟨N,hN⟩ := bounded_windowDensity_tendsto U hrep (card_superadditive T)
    (fun _ => by positivity) (fun _ => le_rfl)
  have hNp : 0 < N := positive_card_density_limit U hN
  cases s with
  | cell =>
    obtain ⟨L,hL⟩ := windowDensity_tendsto U hrep (patchMass_superadditive T k) (patchMass_nonneg T k)
    have hE := (ENNReal.continuous_ofReal.tendsto N).comp hN
    have h := ENNReal.Tendsto.div hL (Or.inr (ENNReal.ofReal_ne_zero_iff.mpr hNp)) hE (Or.inl ENNReal.ofReal_ne_top)
    apply hasMean_spatialAnswer_of_hasMean _ _ _ (m := L/ENNReal.ofReal N)
    change Tendsto _ _ _
    apply h.congr'
    filter_upwards [eventually_ge_atTop (1 : ℕ)] with r hr
    have hA := squareArea_pos hr
    have hcard : (0 : ℝ) < (T.window r).card := by exact_mod_cast (window_nonempty T r).card_pos
    have hden : 0 < windowDensity (T := T) (fun s => s.card) r := div_pos hcard hA
    rw [Function.comp_apply, ← ENNReal.ofReal_div_of_pos hden, meanOverColors_cell_eq_mass_div_card]
    congr 1
    change (patchMass T k (T.window r) / squareArea r) / ((T.window r).card / squareArea r) =
      ((expectedClusterMass (T.patch r) k / (Fintype.card ↥(T.window r) : ℚ) : ℚ) : ℝ)
    push_cast
    rw [Fintype.card_coe]
    unfold patchMass
    field_simp
    rfl
  | cluster =>
    obtain ⟨D,hD⟩ := bounded_windowDensity_tendsto U hrep (patchDeficit_superadditive T k)
      (patchDeficit_nonneg T k) (patchDeficit_le_card T k)
    let := fun r : ℕ => Classical.decEq ↥(T.window r)
    have nonempty (r : ℕ) : Nonempty ↥(T.window r) := ⟨⟨_,(window_nonempty T r).choose_spec⟩⟩
    have hd := (tendsto_const_nhds (x := (1 : ℝ))).sub (hD.div hN hNp.ne')
    have hd' : Tendsto (fun r => 𝔼 c : ↥(T.window r) → Fin k, densityAtColor (T.patch r) c)
        atTop (𝓝 (1-D/N)) := by
      apply hd.congr'
      filter_upwards [eventually_ge_atTop (1 : ℕ)] with r hr
      have hA := squareArea_pos hr
      rw [density_eq_one_sub_deficit]
      congr 1
      change (patchDeficit T k (T.window r) / squareArea r) / ((T.window r).card / squareArea r) =
        (expectedComponentDeficit (T.patch r) k : ℝ) / Fintype.card ↥(T.window r)
      rw [Fintype.card_coe]
      unfold patchDeficit
      field_simp
      rfl
    obtain ⟨d,hd⟩ := U.exists_degree_bound
    have hbound (r : ℕ) : CoordinateBound
        (fun c : ↥(T.window r) → Fin k => (Nat.card (monochromatic (T.patch r) c).ConnectedComponent : ℝ)) d :=
      monochromatic_count_coordinateBound (T.patch r) (fun v => univ.filter ((T.patch r).Adj v))
        (fun _ _ h => mem_filter.2 ⟨mem_univ _,h⟩) (hd r)
    have hsize : Tendsto (fun r => (Fintype.card ↥(T.window r) : ℝ)) atTop atTop := by
      simpa only [Fintype.card_coe] using U.card_window_tendsto
    obtain ⟨m,hm⟩ := graph_component_mean_converges T.patch (Nat.cast_nonneg _) hbound hsize hd'
    exact hasMean_spatialAnswer_of_hasMean _ _ _ (m := m) (by
      simpa only [HasMean, meanOverColors_cluster_eq_expectedComponentSize] using hm)

end MO407222
end MO407222_WindowLimits
section MO407222_Square

open Set OMA.S_mo_407222
open scoped Topology Pointwise

namespace MO407222.Square

noncomputable def sqV : Fin 4 → Plane := ![(1,0),(0,1),(-1,0),(0,-1)]

noncomputable def sqPoly : Polygon Plane 4 := ⟨sqV⟩

lemma sqV_injective : Function.Injective sqV := by
  intro i j h
  fin_cases i <;> fin_cases j <;> simp_all [sqV] <;> try norm_num at h

lemma finRotate_four : ∀ i : Fin 4, finRotate 4 i = i + 1 := by decide

private lemma square_collinear_det_zero {a b c : Plane} (h : Collinear ℝ ({a,b,c} : Set Plane)) :
    (b.1-a.1)*(c.2-a.2) - (b.2-a.2)*(c.1-a.1) = 0 := by
  rw [collinear_iff_exists_forall_eq_smul_vadd] at h
  obtain ⟨p₀, v, hv⟩ := h
  obtain ⟨ra, ha⟩ := hv a (by simp)
  obtain ⟨rb, hb⟩ := hv b (by simp)
  obtain ⟨rc, hc⟩ := hv c (by simp)
  have ha1 : a.1 = ra * v.1 + p₀.1 := by
    simpa [Prod.smul_fst, smul_eq_mul] using congrArg Prod.fst ha
  have ha2 : a.2 = ra * v.2 + p₀.2 := by
    simpa [Prod.smul_snd, smul_eq_mul] using congrArg Prod.snd ha
  have hb1 : b.1 = rb * v.1 + p₀.1 := by
    simpa [Prod.smul_fst, smul_eq_mul] using congrArg Prod.fst hb
  have hb2 : b.2 = rb * v.2 + p₀.2 := by
    simpa [Prod.smul_snd, smul_eq_mul] using congrArg Prod.snd hb
  have hc1 : c.1 = rc * v.1 + p₀.1 := by
    simpa [Prod.smul_fst, smul_eq_mul] using congrArg Prod.fst hc
  have hc2 : c.2 = rc * v.2 + p₀.2 := by
    simpa [Prod.smul_snd, smul_eq_mul] using congrArg Prod.snd hc
  rw [show b.1 - a.1 = (rb-ra) * v.1 from by rw [hb1, ha1]; ring,
      show b.2 - a.2 = (rb-ra) * v.2 from by rw [hb2, ha2]; ring,
      show c.1 - a.1 = (rc-ra) * v.1 from by rw [hc1, ha1]; ring,
      show c.2 - a.2 = (rc-ra) * v.2 from by rw [hc2, ha2]; ring]
  ring

lemma sqV_genuine : ∀ i : Fin 4, ¬ Collinear ℝ
    ({sqV i, sqV (finRotate 4 i), sqV (finRotate 4 (finRotate 4 i))} : Set Plane) := by
  intro i
  fin_cases i <;>
    (intro h; have := square_collinear_det_zero h; simp [sqV] at this; try norm_num at this)

def sqReg : Set Plane := {p | |p.1 + p.2| ≤ 1 ∧ |p.1 - p.2| ≤ 1}

def sqOpen : Set Plane := {p | |p.1 + p.2| < 1 ∧ |p.1 - p.2| < 1}

theorem sqReg_convex : Convex ℝ sqReg := by
  have h1 := MO407222.HexTile.convex_band 1 1 (-1) 1
  have h2 := MO407222.HexTile.convex_band 1 (-1) (-1) 1
  have h : sqReg = ({p : Plane | -1 ≤ 1*p.1 + 1*p.2 ∧ 1*p.1 + 1*p.2 ≤ 1} ∩
      {p : Plane | -1 ≤ 1*p.1 + (-1)*p.2 ∧ 1*p.1 + (-1)*p.2 ≤ 1}) := by
    ext p
    simp only [sqReg, mem_inter_iff, Set.mem_ofPred_eq, abs_le, one_mul, neg_one_mul]
    constructor
    · rintro ⟨⟨h1, h2⟩, ⟨h3, h4⟩⟩
      exact ⟨⟨by linarith, by linarith⟩, ⟨by linarith, by linarith⟩⟩
    · rintro ⟨⟨h1, h2⟩, ⟨h3, h4⟩⟩
      exact ⟨⟨by linarith, by linarith⟩, ⟨by linarith, by linarith⟩⟩
  rw [h]
  exact h1.inter h2

theorem sqReg_closed : IsClosed sqReg := by
  have hcont : Continuous fun p : Plane => (|p.1+p.2|, |p.1-p.2|) := by fun_prop
  have h : sqReg = (fun p : Plane => (|p.1+p.2|, |p.1-p.2|)) ⁻¹' Set.Iic ((1:ℝ),(1:ℝ)) := by
    ext p
    simp only [sqReg, Set.mem_ofPred_eq, mem_preimage, mem_Iic, Prod.le_def]
  rw [h]
  exact isClosed_Iic.preimage hcont

theorem sqReg_bounded : Bornology.IsBounded sqReg := by
  refine (Metric.isBounded_closedBall (x := (0 : Plane)) (r := 1)).subset ?_
  intro p hp
  simp only [sqReg, Set.mem_ofPred_eq] at hp
  obtain ⟨h1, h2⟩ := hp
  have hx : |p.1| ≤ 1 := by
    have e : 2*p.1 = (p.1+p.2) + (p.1-p.2) := by ring
    have h : |2*p.1| ≤ 2 := by
      rw [e]
      calc |(p.1+p.2) + (p.1-p.2)| ≤ |p.1+p.2| + |p.1-p.2| := abs_add_le _ _
        _ ≤ 2 := by linarith
    have h2' : |2*p.1| = 2*|p.1| := by rw [abs_mul]; norm_num
    rw [h2'] at h; linarith
  have hy : |p.2| ≤ 1 := by
    have e : 2*p.2 = (p.1+p.2) - (p.1-p.2) := by ring
    have h : |2*p.2| ≤ 2 := by
      rw [e]
      calc |(p.1+p.2) - (p.1-p.2)| = |(p.1+p.2) + -(p.1-p.2)| := by rw [sub_eq_add_neg]
        _ ≤ |p.1+p.2| + |-(p.1-p.2)| := abs_add_le _ _
        _ = |p.1+p.2| + |p.1-p.2| := by rw [abs_neg]
        _ ≤ 2 := by linarith
    have h2' : |2*p.2| = 2*|p.2| := by rw [abs_mul]; norm_num
    rw [h2'] at h; linarith
  rw [Metric.mem_closedBall, Prod.dist_eq, Real.dist_eq, Real.dist_eq]
  simp only [Prod.fst_zero, Prod.snd_zero, sub_zero, max_le_iff]
  exact ⟨by linarith, by linarith⟩

private lemma square_push_out {c : ℝ} (hc : 0 < c) {m n : ℝ} {S : Set Plane}
    (hS : S ⊆ {q : Plane | |m*q.1 + n*q.2| ≤ c}) {p : Plane} (hint : p ∈ _root_.interior S)
    {v : Plane} (hv : m*v.1 + n*v.2 = 1) (heq : |m*p.1 + n*p.2| = c) : False := by
  obtain ⟨ε, hε, hball⟩ := Metric.isOpen_iff.1 isOpen_interior p hint
  have hεpos : 0 < ε := hε
  set K : ℝ := |v.1| + |v.2| + 1 with hK
  have hKpos : 0 < K := by have a := abs_nonneg v.1; have b := abs_nonneg v.2; simp only [hK]; linarith
  have hvK1 : |v.1| ≤ K := by simp only [hK]; linarith [abs_nonneg v.2]
  have hvK2 : |v.2| ≤ K := by simp only [hK]; linarith [abs_nonneg v.1]
  set δ : ℝ := ε / (2*K) with hδ
  have hδpos : 0 < δ := by simp only [hδ]; positivity
  have hδK : δ * K = ε/2 := by simp only [hδ]; field_simp
  have key : ∀ s : ℝ, (s = 1 ∨ s = -1) → m*p.1 + n*p.2 = s*c → False := by
    intro s hs hLc
    have hsabs : |s| = 1 := by rcases hs with h | h <;> rw [h] <;> norm_num
    set q : Plane := (p.1 + s*δ*v.1, p.2 + s*δ*v.2) with hq
    have hmem : q ∈ Metric.ball p ε := by
      rw [Metric.mem_ball, Prod.dist_eq, Real.dist_eq, Real.dist_eq]
      have e1 : q.1 - p.1 = s*δ*v.1 := by simp only [hq]; ring
      have e2 : q.2 - p.2 = s*δ*v.2 := by simp only [hq]; ring
      rw [e1, e2]
      refine max_lt ?_ ?_
      · have hh : |s * δ * v.1| = δ * |v.1| := by
          rw [abs_mul, abs_mul, hsabs, abs_of_pos hδpos]; ring
        rw [hh]; nlinarith
      · have hh : |s * δ * v.2| = δ * |v.2| := by
          rw [abs_mul, abs_mul, hsabs, abs_of_pos hδpos]; ring
        rw [hh]; nlinarith
    have hb : |m*q.1 + n*q.2| ≤ c := hS (interior_subset (hball hmem))
    have eL : m*q.1 + n*q.2 = (m*p.1 + n*p.2) + s*δ*(m*v.1 + n*v.2) := by
      simp only [hq]; ring
    rw [eL, hv, mul_one] at hb
    rw [hLc, show s*c + s*δ = s*(c+δ) by ring, abs_mul,
      abs_of_pos (by linarith : (0:ℝ) < c + δ), hsabs, one_mul] at hb
    linarith
  rcases abs_eq (le_of_lt hc) |>.1 heq with h | h
  · exact key 1 (Or.inl rfl) (by simpa using h)
  · exact key (-1) (Or.inr rfl) (by rw [h]; ring)

theorem sqReg_interior : _root_.interior sqReg = sqOpen := by
  apply Subset.antisymm
  · intro p hp
    have hpR : p ∈ sqReg := interior_subset hp
    simp only [sqReg, Set.mem_ofPred_eq] at hpR
    obtain ⟨h1, h2⟩ := hpR
    refine ⟨?_, ?_⟩
    · by_contra hlt
      refine square_push_out (c := 1) (m := 1) (n := 1) (by norm_num) (S := sqReg) ?_ hp
        (v := (1/2, 1/2)) (by norm_num) ?_
      · intro q hq; simpa using hq.1
      · simpa using (le_antisymm h1 (not_lt.1 hlt))
    · by_contra hlt
      refine square_push_out (c := 1) (m := 1) (n := -1) (by norm_num) (S := sqReg) ?_ hp
        (v := (1/2, -1/2)) (by norm_num) ?_
      · intro q hq
        have h' : |(1:ℝ)*q.1 + (-1)*q.2| ≤ 1 := by
          rw [show (1:ℝ)*q.1 + (-1)*q.2 = q.1 - q.2 by ring]; exact hq.2
        exact h'
      · have h' : |(1:ℝ)*p.1 + (-1)*p.2| = 1 := by
          rw [show (1:ℝ)*p.1 + (-1)*p.2 = p.1 - p.2 by ring]
          exact le_antisymm h2 (not_lt.1 hlt)
        exact h'
  · intro p hp
    simp only [sqOpen, Set.mem_ofPred_eq] at hp
    obtain ⟨h1, h2⟩ := hp
    set δ : ℝ := min (1 - |p.1+p.2|) (1 - |p.1-p.2|) with hδdef
    have hδ1 : 0 < 1 - |p.1+p.2| := by linarith
    have hδ2 : 0 < 1 - |p.1-p.2| := by linarith
    have hδ : 0 < δ := by
      simp only [hδdef]; exact lt_min hδ1 hδ2
    have hδA : δ ≤ 1 - |p.1+p.2| := by simp only [hδdef]; exact min_le_left _ _
    have hδB : δ ≤ 1 - |p.1-p.2| := by simp only [hδdef]; exact min_le_right _ _
    have hsub : Metric.ball p (δ/3) ⊆ sqReg := by
      intro q hq
      simp only [sqReg, Set.mem_ofPred_eq]
      have hd : max |q.1 - p.1| |q.2 - p.2| < δ/3 := by
        simpa [Metric.mem_ball, Prod.dist_eq, Real.dist_eq] using hq
      have hd1 : |q.1 - p.1| < δ/3 := lt_of_le_of_lt (le_max_left _ _) hd
      have hd2 : |q.2 - p.2| < δ/3 := lt_of_le_of_lt (le_max_right _ _) hd
      constructor
      · have e : q.1 + q.2 = (p.1+p.2) + ((q.1-p.1) + (q.2-p.2)) := by ring
        rw [e]
        calc |(p.1+p.2) + ((q.1-p.1) + (q.2-p.2))|
            ≤ |p.1+p.2| + |(q.1-p.1) + (q.2-p.2)| := abs_add_le _ _
          _ ≤ |p.1+p.2| + (|q.1-p.1| + |q.2-p.2|) := by
              have := abs_add_le (q.1-p.1) (q.2-p.2); linarith
          _ ≤ |p.1+p.2| + δ := by linarith
          _ ≤ 1 := by linarith
      · have e : q.1 - q.2 = (p.1-p.2) + ((q.1-p.1) - (q.2-p.2)) := by ring
        rw [e]
        calc |(p.1-p.2) + ((q.1-p.1) - (q.2-p.2))|
            ≤ |p.1-p.2| + |(q.1-p.1) - (q.2-p.2)| := abs_add_le _ _
          _ ≤ |p.1-p.2| + (|q.1-p.1| + |q.2-p.2|) := by
              have h : |(q.1-p.1) - (q.2-p.2)| ≤ |q.1-p.1| + |q.2-p.2| := by
                calc |(q.1-p.1) - (q.2-p.2)| = |(q.1-p.1) + -(q.2-p.2)| := by rw [sub_eq_add_neg]
                  _ ≤ |q.1-p.1| + |-(q.2-p.2)| := abs_add_le _ _
                  _ = |q.1-p.1| + |q.2-p.2| := by rw [abs_neg]
              linarith
          _ ≤ |p.1-p.2| + δ := by linarith
          _ ≤ 1 := by linarith
    have hball_nhds : Metric.ball p (δ/3) ∈ nhds p := Metric.ball_mem_nhds p (by linarith)
    exact mem_interior_iff_mem_nhds.mpr (Filter.mem_of_superset hball_nhds hsub)

theorem sqReg_frontier : frontier sqReg = sqReg \ sqOpen := by
  rw [frontier, sqReg_closed.closure_eq, sqReg_interior]

theorem sqReg_zero_mem_interior : (0 : Plane) ∈ _root_.interior sqReg := by
  rw [sqReg_interior]
  simp only [sqOpen, Set.mem_ofPred_eq, Prod.fst_zero, Prod.snd_zero]
  norm_num

theorem sqReg_closure_interior : closure (_root_.interior sqReg) = sqReg := by
  rw [sqReg_convex.closure_interior_eq_closure_of_nonempty_interior
    ⟨0, sqReg_zero_mem_interior⟩, sqReg_closed.closure_eq]

theorem sqReg_closedDisk : Nonempty (sqReg ≃ₜ ↥(windowBox 1)) := by
  obtain ⟨e, -, h2, -⟩ := exists_homeomorph_image_eq (s := sqReg) (t := (windowBox 1 : Set Plane))
    sqReg_convex ⟨0, sqReg_zero_mem_interior⟩
    ((NormedSpace.isVonNBounded_iff ℝ).mpr sqReg_bounded)
    MO407222.HexTile.windowBox_convex MO407222.HexTile.windowBox_interior_nonempty
    ((NormedSpace.isVonNBounded_iff ℝ).mpr MO407222.HexTile.windowBox_bounded)
  have himg : e '' sqReg = (windowBox 1 : Set Plane) := by
    have h := h2
    simp only [windowBox] at h ⊢
    rwa [sqReg_closed.closure_eq, isClosed_Icc.closure_eq] at h
  have hf : ∀ x : ↥sqReg, e (x : Plane) ∈ (windowBox 1 : Set Plane) := by
    intro x
    rw [← himg]
    exact mem_image_of_mem e x.2
  have hg : ∀ y : ↥(windowBox 1), e.symm (y : Plane) ∈ sqReg := by
    intro y
    have hy : (y : Plane) ∈ e '' sqReg := by rw [himg]; exact y.2
    obtain ⟨x, hx, hxe⟩ := hy
    rw [← hxe]
    simpa using hx
  exact ⟨{ toFun := fun x => ⟨e x, hf x⟩
           invFun := fun y => ⟨e.symm y, hg y⟩
           left_inv := fun x => Subtype.ext (by simp)
           right_inv := fun y => Subtype.ext (by simp)
           continuous_toFun := Continuous.subtype_mk
             (e.continuous.comp continuous_subtype_val) hf
           continuous_invFun := Continuous.subtype_mk
             (e.symm.continuous.comp continuous_subtype_val) hg }⟩

lemma mem_segment_iff (a b p : Plane) :
    p ∈ segment ℝ a b ↔ ∃ t ∈ Icc (0:ℝ) 1, (1-t) • a + t • b = p := by
  rw [segment_eq_image_lineMap]
  constructor
  · rintro ⟨t, ht, rfl⟩
    exact ⟨t, ht, by rw [AffineMap.lineMap_apply_module]⟩
  · rintro ⟨t, ht, h⟩
    exact ⟨t, ht, by rw [AffineMap.lineMap_apply_module, h]⟩

lemma sqV_mem (i : Fin 4) : sqV i ∈ sqReg := by
  fin_cases i <;> norm_num [sqV, sqReg]

lemma edge_subset_frontier (i : Fin 4) :
    segment ℝ (sqV i) (sqV (i + 1)) ⊆ sqReg \ sqOpen := by
  intro p hp
  refine ⟨sqReg_convex.segment_subset (sqV_mem i) (sqV_mem (i+1)) hp, ?_⟩
  rw [mem_segment_iff] at hp
  obtain ⟨t, ht, hpt⟩ := hp
  intro hopen
  simp only [sqOpen, Set.mem_ofPred_eq] at hopen
  fin_cases i
  · have hx : p.1 = 1 - t := by rw [← hpt]; simp [sqV]
    have hy : p.2 = t := by rw [← hpt]; simp [sqV]
    have h := hopen.1
    rw [show p.1 + p.2 = 1 by rw [hx, hy]; ring] at h
    norm_num at h
  · have hx : p.1 = -t := by rw [← hpt]; simp [sqV]
    have hy : p.2 = 1 - t := by rw [← hpt]; simp [sqV]
    have h := hopen.2
    rw [show p.1 - p.2 = -1 by rw [hx, hy]; ring] at h
    norm_num at h
  · have hx : p.1 = -1 + t := by rw [← hpt]; simp [sqV]; ring
    have hy : p.2 = -t := by rw [← hpt]; simp [sqV]
    have h := hopen.1
    rw [show p.1 + p.2 = -1 by rw [hx, hy]; ring] at h
    norm_num at h
  · have hx : p.1 = t := by rw [← hpt]; simp [sqV]
    have hy : p.2 = -1 + t := by rw [← hpt]; simp [sqV]; ring
    have h := hopen.2
    rw [show p.1 - p.2 = 1 by rw [hx, hy]; ring] at h
    norm_num at h

lemma frontier_subset_edges :
    sqReg \ sqOpen ⊆ ⋃ i : Fin 4, segment ℝ (sqV i) (sqV (i + 1)) := by
  rintro p ⟨hp, hnopen⟩
  simp only [sqReg, Set.mem_ofPred_eq] at hp
  obtain ⟨h1, h2⟩ := hp
  simp only [sqOpen, Set.mem_ofPred_eq] at hnopen
  obtain ⟨h1a, h1b⟩ := abs_le.1 h1
  obtain ⟨h2a, h2b⟩ := abs_le.1 h2
  have hcases : |p.1 + p.2| = 1 ∨ |p.1 - p.2| = 1 := by
    by_contra hh
    simp only [not_or] at hh
    exact hnopen ⟨lt_of_le_of_ne h1 hh.1, lt_of_le_of_ne h2 hh.2⟩
  rcases hcases with hc | hc
  · rcases (abs_eq (by norm_num : (0:ℝ) ≤ 1)).1 hc with h | h
    · refine mem_iUnion.2 ⟨⟨0, by norm_num⟩, ?_⟩
      rw [mem_segment_iff]
      refine ⟨p.2, ⟨by linarith, by linarith⟩, ?_⟩
      ext <;> simp [sqV]
      all_goals linarith
    · refine mem_iUnion.2 ⟨⟨2, by norm_num⟩, ?_⟩
      rw [mem_segment_iff]
      refine ⟨-p.2, ⟨by linarith, by linarith⟩, ?_⟩
      ext <;> simp [sqV]
      all_goals linarith
  · rcases (abs_eq (by norm_num : (0:ℝ) ≤ 1)).1 hc with h | h
    · refine mem_iUnion.2 ⟨⟨3, by norm_num⟩, ?_⟩
      rw [mem_segment_iff]
      refine ⟨p.1, ⟨by linarith, by linarith⟩, ?_⟩
      ext <;> simp [sqV]
      all_goals linarith
    · refine mem_iUnion.2 ⟨⟨1, by norm_num⟩, ?_⟩
      rw [mem_segment_iff]
      refine ⟨-p.1, ⟨by linarith, by linarith⟩, ?_⟩
      ext <;> simp [sqV]
      all_goals linarith

theorem sqReg_boundary : frontier sqReg = sqPoly.boundary ℝ := by
  rw [sqReg_frontier]
  apply Subset.antisymm
  · intro p hp
    have h := frontier_subset_edges hp
    simpa only [mem_iUnion, Polygon.boundary, Polygon.edgeSet, sqPoly, finRotate_four,
      affineSegment_eq_segment] using h
  · intro p hp
    simp only [mem_iUnion, Polygon.boundary, Polygon.edgeSet, sqPoly, finRotate_four,
      affineSegment_eq_segment] at hp
    obtain ⟨i, hi⟩ := hp
    exact edge_subset_frontier i hi

noncomputable def sqTile : Tile where
  sideCount := 4
  atLeastThree := by norm_num
  polygon := sqPoly
  distinctCorners := sqV_injective
  genuineCorners := sqV_genuine
  region := sqReg
  closedDisk := sqReg_closedDisk
  regularRegion := sqReg_closure_interior
  boundaryEq := sqReg_boundary

noncomputable def sqCenter (i : ℤ × ℤ) : Plane := ((i.1 + i.2 : ℤ), (i.1 - i.2 : ℤ))

noncomputable def sqRegAt (i : ℤ × ℤ) : Set Plane :=
  shiftHomeo (sqCenter i) '' sqReg

noncomputable def sqTileAt (i : ℤ × ℤ) : Tile := sqTile.translate (sqCenter i)

lemma sqRegAt_eq_region (i : ℤ × ℤ) : (sqTileAt i).region = sqRegAt i := rfl

lemma sqRegAt_interior (i : ℤ × ℤ) :
    _root_.interior (sqRegAt i) = shiftHomeo (sqCenter i) '' sqOpen := by
  rw [sqRegAt, ← (shiftHomeo (sqCenter i)).image_interior, sqReg_interior]

lemma abs_add_abs_eq_max (a b : ℝ) : |a| + |b| = max |a+b| |a-b| := by
  have h1 : |a+b| ≤ |a| + |b| := abs_add_le _ _
  have h2 : |a-b| ≤ |a| + |b| := by
    calc |a-b| = |a + -b| := by rw [sub_eq_add_neg]
      _ ≤ |a| + |-b| := abs_add_le _ _
      _ = |a| + |b| := by rw [abs_neg]
  refine le_antisymm ?_ (max_le h1 h2)
  rcases lt_or_ge a 0 with ha | ha <;> rcases lt_or_ge b 0 with hb | hb
  · have hab : a + b < 0 := by linarith
    have he : |a+b| = |a| + |b| := by
      rw [abs_of_neg hab, abs_of_neg ha, abs_of_neg hb]; ring
    calc |a| + |b| = |a+b| := he.symm
      _ ≤ max |a+b| |a-b| := le_max_left _ _
  · have hsub : a - b < 0 := by linarith
    have he : |a-b| = |a| + |b| := by
      rw [abs_of_neg hsub, abs_of_neg ha, abs_of_nonneg hb]; ring
    calc |a| + |b| = |a-b| := he.symm
      _ ≤ max |a+b| |a-b| := le_max_right _ _
  · have hsub : (0:ℝ) < a - b := by linarith
    have he : |a-b| = |a| + |b| := by
      rw [abs_of_pos hsub, abs_of_nonneg ha, abs_of_neg hb]; ring
    calc |a| + |b| = |a-b| := he.symm
      _ ≤ max |a+b| |a-b| := le_max_right _ _
  · have hab : (0:ℝ) ≤ a + b := by linarith
    have he : |a+b| = |a| + |b| := by
      rw [abs_of_nonneg hab, abs_of_nonneg ha, abs_of_nonneg hb]
    calc |a| + |b| = |a+b| := he.symm
      _ ≤ max |a+b| |a-b| := le_max_left _ _

lemma exists_even_near (u : ℝ) : ∃ m : ℤ, |u - 2*(m:ℝ)| ≤ 1 := by
  refine ⟨⌊(u+1)/2⌋, ?_⟩
  have h1 : ((⌊(u+1)/2⌋ : ℤ) : ℝ) ≤ (u+1)/2 := Int.floor_le _
  have h2 : (u+1)/2 < ((⌊(u+1)/2⌋ : ℤ) : ℝ) + 1 := Int.lt_floor_add_one _
  rw [abs_le]; constructor <;> linarith

lemma sqTiling_covers : (⋃ i : ℤ × ℤ, sqRegAt i) = univ := by
  ext p
  simp only [mem_iUnion, mem_univ, iff_true]
  obtain ⟨m, hm⟩ := exists_even_near (p.1 + p.2)
  obtain ⟨n, hn⟩ := exists_even_near (p.1 - p.2)
  refine ⟨(m,n), ?_⟩
  have hmem : p - sqCenter (m,n) ∈ sqReg := by
    simp only [sqReg, Set.mem_ofPred_eq]
    have e1 : (p - sqCenter (m,n)).1 + (p - sqCenter (m,n)).2 = (p.1+p.2) - 2*(m:ℝ) := by
      simp only [sqCenter, Prod.fst_sub, Prod.snd_sub]
      push_cast; ring
    have e2 : (p - sqCenter (m,n)).1 - (p - sqCenter (m,n)).2 = (p.1-p.2) - 2*(n:ℝ) := by
      simp only [sqCenter, Prod.fst_sub, Prod.snd_sub]
      push_cast; ring
    rw [e1, e2]; exact ⟨hm, hn⟩
  exact ⟨p - sqCenter (m,n), hmem, by simp [shiftHomeo_apply]⟩

lemma sqTiling_disjoint (i j : ℤ × ℤ) (hne : i ≠ j) :
    Disjoint (_root_.interior (sqRegAt i)) (_root_.interior (sqRegAt j)) := by
  rw [Set.disjoint_left]
  intro p hp hq
  rw [sqRegAt_interior] at hp hq
  obtain ⟨a, ha, hpa⟩ := hp
  obtain ⟨b, hb, hpb⟩ := hq
  simp only [shiftHomeo_apply] at hpa hpb
  simp only [sqOpen, Set.mem_ofPred_eq] at ha hb
  have hab : sqCenter i + a = sqCenter j + b := by rw [hpa, hpb]
  have hc1 : a.1 - b.1 = ((j.1:ℝ) + (j.2:ℝ)) - ((i.1:ℝ) + (i.2:ℝ)) := by
    have h := congrArg Prod.fst hab
    simp only [Prod.fst_add, sqCenter] at h
    push_cast at h; linarith
  have hc2 : a.2 - b.2 = ((j.1:ℝ) - (j.2:ℝ)) - ((i.1:ℝ) - (i.2:ℝ)) := by
    have h := congrArg Prod.snd hab
    simp only [Prod.snd_add, sqCenter] at h
    push_cast at h; linarith
  have key : ∀ k : ℤ, |2*(k:ℝ)| < 2 → k = 0 := by
    intro k hk
    have h2 : |2*(k:ℝ)| = 2*|(k:ℝ)| := by rw [abs_mul]; norm_num
    rw [h2] at hk
    have h1 : |(k:ℝ)| < 1 := by linarith
    have h1' : (k:ℝ) < 1 := (abs_lt.1 h1).2
    have h2' : (-1:ℝ) < (k:ℝ) := (abs_lt.1 h1).1
    have h3 : k < 1 := by exact_mod_cast h1'
    have h4 : (-1:ℤ) < k := by exact_mod_cast h2'
    omega
  have e1 : 2*((j.1 - i.1 : ℤ) : ℝ) = (a.1 + a.2) - (b.1 + b.2) := by push_cast; linarith
  have e2 : 2*((j.2 - i.2 : ℤ) : ℝ) = (a.1 - a.2) - (b.1 - b.2) := by push_cast; linarith
  have h1 : j.1 - i.1 = 0 := by
    apply key
    rw [e1]
    calc |(a.1+a.2) - (b.1+b.2)| ≤ |a.1+a.2| + |b.1+b.2| := by
          calc |(a.1+a.2) - (b.1+b.2)| = |(a.1+a.2) + -(b.1+b.2)| := by rw [sub_eq_add_neg]
            _ ≤ |a.1+a.2| + |-(b.1+b.2)| := abs_add_le _ _
            _ = |a.1+a.2| + |b.1+b.2| := by rw [abs_neg]
      _ < 2 := by linarith [ha.1, hb.1]
  have h2 : j.2 - i.2 = 0 := by
    apply key
    rw [e2]
    calc |(a.1-a.2) - (b.1-b.2)| ≤ |a.1-a.2| + |b.1-b.2| := by
          calc |(a.1-a.2) - (b.1-b.2)| = |(a.1-a.2) + -(b.1-b.2)| := by rw [sub_eq_add_neg]
            _ ≤ |a.1-a.2| + |-(b.1-b.2)| := abs_add_le _ _
            _ = |a.1-a.2| + |b.1-b.2| := by rw [abs_neg]
      _ < 2 := by linarith [ha.2, hb.2]
  exact hne (Prod.ext (by omega) (by omega))

lemma sqTiling_finiteWindows (r : ℕ) :
    {i : ℤ × ℤ | ((sqRegAt i ∩ windowBox r).Nonempty)}.Finite := by
  have hfin : (((Finset.Icc (-((r:ℤ)+1)) ((r:ℤ)+1) ×ˢ
      Finset.Icc (-((r:ℤ)+1)) ((r:ℤ)+1)) : Finset (ℤ × ℤ)) : Set (ℤ × ℤ)).Finite :=
    Finset.finite_toSet _
  refine hfin.subset ?_
  rintro ⟨i1,i2⟩ ⟨p, hp1, hp2⟩
  simp only [Finset.mem_coe, Finset.mem_product, Finset.mem_Icc]
  simp only [sqRegAt, mem_image, shiftHomeo_apply] at hp1
  obtain ⟨q, hq, hqp⟩ := hp1
  simp only [sqReg, Set.mem_ofPred_eq] at hq
  simp only [windowBox, Set.mem_Icc, Prod.le_def] at hp2
  have hqx : |q.1| ≤ 1 := by
    have e : 2*q.1 = (q.1+q.2) + (q.1-q.2) := by ring
    have := abs_add_le (q.1+q.2) (q.1-q.2)
    have h : |2*q.1| ≤ 2 := by
      rw [e]
      calc |(q.1+q.2) + (q.1-q.2)| ≤ |q.1+q.2| + |q.1-q.2| := abs_add_le _ _
        _ ≤ 2 := by linarith [hq.1, hq.2]
    have h2 : |2*q.1| = 2*|q.1| := by rw [abs_mul]; norm_num
    rw [h2] at h; linarith
  have hqy : |q.2| ≤ 1 := by
    have e : 2*q.2 = (q.1+q.2) - (q.1-q.2) := by ring
    have h : |2*q.2| ≤ 2 := by
      rw [e]
      calc |(q.1+q.2) - (q.1-q.2)| = |(q.1+q.2) + -(q.1-q.2)| := by rw [sub_eq_add_neg]
        _ ≤ |q.1+q.2| + |-(q.1-q.2)| := abs_add_le _ _
        _ = |q.1+q.2| + |q.1-q.2| := by rw [abs_neg]
        _ ≤ 2 := by linarith [hq.1, hq.2]
    have h2 : |2*q.2| = 2*|q.2| := by rw [abs_mul]; norm_num
    rw [h2] at h; linarith
  have hp1r : |p.1| ≤ (r:ℝ) := by
    rw [abs_le]; exact ⟨by linarith [hp2.1.1], by linarith [hp2.1.2]⟩
  have hp2r : |p.2| ≤ (r:ℝ) := by
    rw [abs_le]; exact ⟨by linarith [hp2.2.1], by linarith [hp2.2.2]⟩
  have hq1 : q.1 = p.1 - ((i1:ℝ) + (i2:ℝ)) := by
    have h := congrArg Prod.fst hqp
    simp only [Prod.fst_add, sqCenter] at h
    push_cast at h; linarith
  have hq2 : q.2 = p.2 - ((i1:ℝ) - (i2:ℝ)) := by
    have h := congrArg Prod.snd hqp
    simp only [Prod.snd_add, sqCenter] at h
    push_cast at h; linarith
  have hb1 : |((i1:ℝ) + (i2:ℝ))| ≤ (r:ℝ) + 1 := by
    have e : (i1:ℝ) + (i2:ℝ) = p.1 - q.1 := by rw [hq1]; ring
    rw [e]
    calc |p.1 - q.1| ≤ |p.1| + |q.1| := by
          calc |p.1 - q.1| = |p.1 + -q.1| := by rw [sub_eq_add_neg]
            _ ≤ |p.1| + |-q.1| := abs_add_le _ _
            _ = |p.1| + |q.1| := by rw [abs_neg]
      _ ≤ (r:ℝ) + 1 := by linarith
  have hb2 : |((i1:ℝ) - (i2:ℝ))| ≤ (r:ℝ) + 1 := by
    have e : (i1:ℝ) - (i2:ℝ) = p.2 - q.2 := by rw [hq2]; ring
    rw [e]
    calc |p.2 - q.2| ≤ |p.2| + |q.2| := by
          calc |p.2 - q.2| = |p.2 + -q.2| := by rw [sub_eq_add_neg]
            _ ≤ |p.2| + |-q.2| := abs_add_le _ _
            _ = |p.2| + |q.2| := by rw [abs_neg]
      _ ≤ (r:ℝ) + 1 := by linarith
  have hi1 : |i1| ≤ (r:ℤ) + 1 := by
    have : 2*(i1:ℝ) = ((i1:ℝ)+(i2:ℝ)) + ((i1:ℝ)-(i2:ℝ)) := by ring
    have h : |2*(i1:ℝ)| ≤ 2*((r:ℝ)+1) := by
      rw [this]
      calc |((i1:ℝ)+(i2:ℝ)) + ((i1:ℝ)-(i2:ℝ))|
          ≤ |((i1:ℝ)+(i2:ℝ))| + |((i1:ℝ)-(i2:ℝ))| := abs_add_le _ _
        _ ≤ 2*((r:ℝ)+1) := by linarith
    have h2 : |2*(i1:ℝ)| = 2*|(i1:ℝ)| := by rw [abs_mul]; norm_num
    rw [h2] at h
    have h3 : |(i1:ℝ)| ≤ ((r:ℤ)+1 : ℝ) := by
      have hcast : ((r:ℤ)+1 : ℝ) = (r:ℝ)+1 := by push_cast; ring
      rw [hcast]; linarith
    exact_mod_cast h3
  have hi2 : |i2| ≤ (r:ℤ) + 1 := by
    have : 2*(i2:ℝ) = ((i1:ℝ)+(i2:ℝ)) - ((i1:ℝ)-(i2:ℝ)) := by ring
    have h : |2*(i2:ℝ)| ≤ 2*((r:ℝ)+1) := by
      rw [this]
      calc |((i1:ℝ)+(i2:ℝ)) - ((i1:ℝ)-(i2:ℝ))|
          = |((i1:ℝ)+(i2:ℝ)) + -((i1:ℝ)-(i2:ℝ))| := by rw [sub_eq_add_neg]
        _ ≤ |((i1:ℝ)+(i2:ℝ))| + |-((i1:ℝ)-(i2:ℝ))| := abs_add_le _ _
        _ = |((i1:ℝ)+(i2:ℝ))| + |((i1:ℝ)-(i2:ℝ))| := by rw [abs_neg]
        _ ≤ 2*((r:ℝ)+1) := by linarith
    have h2 : |2*(i2:ℝ)| = 2*|(i2:ℝ)| := by rw [abs_mul]; norm_num
    rw [h2] at h
    have h3 : |(i2:ℝ)| ≤ ((r:ℤ)+1 : ℝ) := by
      have hcast : ((r:ℤ)+1 : ℝ) = (r:ℝ)+1 := by push_cast; ring
      rw [hcast]; linarith
    exact_mod_cast h3
  rw [abs_le] at hi1 hi2
  exact ⟨⟨hi1.1, hi1.2⟩, ⟨hi2.1, hi2.2⟩⟩

noncomputable def sqTiling : PlaneTiling where
  Cell := ℤ × ℤ
  tile := sqTileAt
  disjointInteriors := by
    intro i j hne
    have h : (sqTileAt i).region = sqRegAt i := rfl
    have h' : (sqTileAt j).region = sqRegAt j := rfl
    rw [h, h']
    exact sqTiling_disjoint i j hne
  covers := by
    have h : ∀ i, (sqTileAt i).region = sqRegAt i := fun i => rfl
    simp only [h]
    exact sqTiling_covers
  finiteWindows := by
    have h : ∀ i, (sqTileAt i).region = sqRegAt i := fun i => rfl
    simp only [h]
    exact sqTiling_finiteWindows

noncomputable def sqBounds : UniformTileBounds sqTiling where
  innerRadius := 1/2
  outerRadius := 1
  inner_pos := by norm_num
  outer_pos := by norm_num
  center := sqCenter
  inner_subset := by
    intro i p hp
    rw [Metric.mem_ball] at hp
    have hd : max |p.1 - (sqCenter i).1| |p.2 - (sqCenter i).2| < 1/2 := by
      simpa [Prod.dist_eq, Real.dist_eq] using hp
    have hd1 : |p.1 - (sqCenter i).1| < 1/2 := lt_of_le_of_lt (le_max_left _ _) hd
    have hd2 : |p.2 - (sqCenter i).2| < 1/2 := lt_of_le_of_lt (le_max_right _ _) hd
    change p ∈ _root_.interior (sqRegAt i)
    rw [show _root_.interior (sqRegAt i) = shiftHomeo (sqCenter i) '' sqOpen from sqRegAt_interior i]
    refine ⟨p - sqCenter i, ?_, by simp [shiftHomeo_apply]⟩
    simp only [sqOpen, Set.mem_ofPred_eq]
    have e1 : (p - sqCenter i).1 + (p - sqCenter i).2 = (p.1 - (sqCenter i).1) + (p.2 - (sqCenter i).2) := by
      simp only [Prod.fst_sub, Prod.snd_sub]
    have e2 : (p - sqCenter i).1 - (p - sqCenter i).2 = (p.1 - (sqCenter i).1) - (p.2 - (sqCenter i).2) := by
      simp only [Prod.fst_sub, Prod.snd_sub]
    constructor
    · rw [e1]; calc |(p.1 - (sqCenter i).1) + (p.2 - (sqCenter i).2)|
          ≤ |p.1 - (sqCenter i).1| + |p.2 - (sqCenter i).2| := abs_add_le _ _
        _ < 1 := by linarith
    · rw [e2]; calc |(p.1 - (sqCenter i).1) - (p.2 - (sqCenter i).2)|
          = |(p.1 - (sqCenter i).1) + -(p.2 - (sqCenter i).2)| := by rw [sub_eq_add_neg]
        _ ≤ |p.1 - (sqCenter i).1| + |-(p.2 - (sqCenter i).2)| := abs_add_le _ _
        _ = |p.1 - (sqCenter i).1| + |p.2 - (sqCenter i).2| := by rw [abs_neg]
        _ < 1 := by linarith
  subset_outer := by
    intro i p hp
    change p ∈ sqRegAt i at hp
    simp only [sqRegAt, mem_image, shiftHomeo_apply] at hp
    obtain ⟨q, hq, rfl⟩ := hp
    simp only [sqReg, Set.mem_ofPred_eq] at hq
    have hqx : |q.1| ≤ 1 := by
      have e : 2*q.1 = (q.1+q.2) + (q.1-q.2) := by ring
      have h : |2*q.1| ≤ 2 := by
        rw [e]
        calc |(q.1+q.2) + (q.1-q.2)| ≤ |q.1+q.2| + |q.1-q.2| := abs_add_le _ _
          _ ≤ 2 := by linarith [hq.1, hq.2]
      have h2 : |2*q.1| = 2*|q.1| := by rw [abs_mul]; norm_num
      rw [h2] at h; linarith
    have hqy : |q.2| ≤ 1 := by
      have e : 2*q.2 = (q.1+q.2) - (q.1-q.2) := by ring
      have h : |2*q.2| ≤ 2 := by
        rw [e]
        calc |(q.1+q.2) - (q.1-q.2)| = |(q.1+q.2) + -(q.1-q.2)| := by rw [sub_eq_add_neg]
          _ ≤ |q.1+q.2| + |-(q.1-q.2)| := abs_add_le _ _
          _ = |q.1+q.2| + |q.1-q.2| := by rw [abs_neg]
          _ ≤ 2 := by linarith [hq.1, hq.2]
      have h2 : |2*q.2| = 2*|q.2| := by rw [abs_mul]; norm_num
      rw [h2] at h; linarith
    rw [Metric.mem_closedBall, Prod.dist_eq, Real.dist_eq, Real.dist_eq]
    simp only [Prod.fst_add, Prod.snd_add]
    rw [show (sqCenter i).1 + q.1 - (sqCenter i).1 = q.1 by ring,
        show (sqCenter i).2 + q.2 - (sqCenter i).2 = q.2 by ring]
    rw [max_le_iff]
    exact ⟨by linarith, by linarith⟩

end MO407222.Square
end MO407222_Square
section MO407222_Classify

open Set Filter OMA.S_mo_407222
open scoped Topology Pointwise

namespace MO407222

def IsPeriod (T : PlaneTiling) (v : Plane) : Prop :=
  ∀ i : T.Cell, ∃ j : T.Cell, (T.tile j).region = (fun p => v + p) '' (T.tile i).region

theorem linearlyRepetitive_of_lattice (T : PlaneTiling) (L : AddSubgroup Plane)
    (hper : ∀ v ∈ L, IsPeriod T v)
    (hcov : ∃ R : ℝ, ∀ p : Plane, ∃ v ∈ L, dist p v ≤ R) :
    LinearlyRepetitive T := by
  obtain ⟨R, hR⟩ := hcov
  obtain ⟨v0, _, hv0⟩ := hR 0
  have hRnonneg : 0 ≤ R := le_trans dist_nonneg hv0
  refine ⟨2*R + 4, by linarith, ?_⟩
  intro A B s hs hA hw hh
  set ca : Plane := ((A.left + A.right)/2, (A.bottom + A.top)/2) with hca
  set cb : Plane := ((B.left + B.right)/2, (B.bottom + B.top)/2) with hcb
  obtain ⟨u, huL, hudist⟩ := hR (cb - ca)
  have hdu : dist (cb - ca) u = max |(cb - ca).1 - u.1| |(cb - ca).2 - u.2| := by
    rw [Prod.dist_eq, Real.dist_eq, Real.dist_eq]
  rw [hdu] at hudist
  have hu1 : |u.1 - (cb.1 - ca.1)| ≤ R := by
    have h : |(cb - ca).1 - u.1| ≤ R := le_trans (le_max_left _ _) hudist
    simpa [abs_sub_comm] using h
  have hu2 : |u.2 - (cb.2 - ca.2)| ≤ R := by
    have h : |(cb - ca).2 - u.2| ≤ R := le_trans (le_max_right _ _) hudist
    simpa [abs_sub_comm] using h
  have hu1' : -(R) ≤ u.1 - (cb.1 - ca.1) := (abs_le.1 hu1).1
  have hu1'' : u.1 - (cb.1 - ca.1) ≤ R := (abs_le.1 hu1).2
  have hu2' : -(R) ≤ u.2 - (cb.2 - ca.2) := (abs_le.1 hu2).1
  have hu2'' : u.2 - (cb.2 - ca.2) ≤ R := (abs_le.1 hu2).2
  have hAw : A.right - A.left ≤ 2*s := by
    have := hA.2.1
    simpa [Rectangle.width] using this
  have hAh : A.top - A.bottom ≤ 2*s := by
    have := hA.2.2.2
    simpa [Rectangle.height] using this
  have hBw : (2*R + 4)*s ≤ B.right - B.left := by
    simpa [Rectangle.width] using hw
  have hBh : (2*R + 4)*s ≤ B.top - B.bottom := by
    simpa [Rectangle.height] using hh
  refine ⟨u, ?_, fun i _ => hper u huL i⟩
  have hca1 : ca.1 = (A.left + A.right)/2 := by simp [hca]
  have hca2 : ca.2 = (A.bottom + A.top)/2 := by simp [hca]
  have hcb1 : cb.1 = (B.left + B.right)/2 := by simp [hcb]
  have hcb2 : cb.2 = (B.bottom + B.top)/2 := by simp [hcb]
  have aw : A.width = A.right - A.left := rfl
  have ah : A.height = A.top - A.bottom := rfl
  have bw : B.width = B.right - B.left := rfl
  have bh : B.height = B.top - B.bottom := rfl
  simp only [Rectangle.Fits, Rectangle.translate]
  refine ⟨?_, ?_, ?_, ?_⟩
  · nlinarith [hu1', hAw, hBw, hs, hRnonneg, hca1, hcb1, aw, bw]
  · nlinarith [hu1'', hAw, hBw, hs, hRnonneg, hca1, hcb1, aw, bw]
  · nlinarith [hu2', hAh, hBh, hs, hRnonneg, hca2, hcb2, ah, bh]
  · nlinarith [hu2'', hAh, hBh, hs, hRnonneg, hca2, hcb2, ah, bh]

theorem hasMean_spatialAnswer_of_lattice (T : PlaneTiling) (L : AddSubgroup Plane)
    (hper : ∀ v ∈ L, IsPeriod T v)
    (hcov : ∃ R : ℝ, ∀ p : Plane, ∃ v ∈ L, dist p v ≤ R)
    (U : UniformTileBounds T) (k : ℕ) (hk : 0 < k) (s : Sampling) :
    HasMean T s k (spatialAnswer T s k) :=
  spatialAnswer_of_linearlyRepetitive T U (linearlyRepetitive_of_lattice T L hper hcov) k hk s

end MO407222
end MO407222_Classify
section MO407222_Jordan

open Set OMA.S_mo_407222
open scoped Topology

namespace MO407222

theorem region_isCompact (T : PlaneTiling) (i : T.Cell) : IsCompact (T.tile i).region := by
  obtain ⟨e⟩ := (T.tile i).closedDisk
  have hbase : IsCompact (windowBox 1 : Set Plane) := by
    simpa [windowBox] using isCompact_Icc
  have hcomp : IsCompact (Set.univ : Set ↥(windowBox 1)) := isCompact_iff_isCompact_univ.mp hbase
  have himg : IsCompact (Set.univ : Set ↥(T.tile i).region) := by
    have h := hcomp.image e.symm.continuous
    rwa [Set.image_univ, Set.range_eq_univ.mpr e.symm.surjective] at h
  rwa [isCompact_iff_isCompact_univ]

theorem region_isClosed (T : PlaneTiling) (i : T.Cell) : IsClosed (T.tile i).region :=
  (region_isCompact T i).isClosed

variable {X : Type*} [TopologicalSpace X]

theorem eq_empty_or_subset_of_isClopen {s U : Set X} (hU : IsPreconnected U)
    (h : IsClopen ((↑) ⁻¹' s : Set U)) : s ∩ U = ∅ ∨ U ⊆ s := by
  obtain ⟨O, hO, hOU⟩ := isOpen_induced_iff.mp h.2
  obtain ⟨O', hO', hO'U⟩ := isOpen_induced_iff.mp h.1.isOpen_compl
  have hOs : O ∩ U = s ∩ U := by
    ext x
    constructor
    · rintro ⟨hxO, hxU⟩
      have hx : (⟨x, hxU⟩ : U) ∈ ((↑) ⁻¹' O : Set U) := hxO
      rw [hOU] at hx
      exact ⟨hx, hxU⟩
    · rintro ⟨hxs, hxU⟩
      have hx : (⟨x, hxU⟩ : U) ∈ ((↑) ⁻¹' O : Set U) := by rw [hOU]; exact hxs
      exact ⟨hx, hxU⟩
  have hO's : O' ∩ U = U \ s := by
    ext x
    constructor
    · rintro ⟨hxO', hxU⟩
      have hx : (⟨x, hxU⟩ : U) ∈ ((↑) ⁻¹' O' : Set U) := hxO'
      rw [hO'U] at hx
      exact ⟨hxU, hx⟩
    · rintro ⟨hxU, hxs⟩
      have hx : (⟨x, hxU⟩ : U) ∈ ((↑) ⁻¹' O' : Set U) := by rw [hO'U]; exact hxs
      exact ⟨hx, hxU⟩
  by_cases hne : (s ∩ U).Nonempty
  · right
    intro x hxU
    by_contra hxs
    have hne2 : (U \ s).Nonempty := ⟨x, hxU, hxs⟩
    have hsub : U ⊆ O ∪ O' := by
      intro y hy
      by_cases hys : y ∈ s
      · left
        have : (⟨y, hy⟩ : U) ∈ ((↑) ⁻¹' O : Set U) := by rw [hOU]; exact hys
        exact this
      · right
        have : (⟨y, hy⟩ : U) ∈ ((↑) ⁻¹' O' : Set U) := by rw [hO'U]; exact hys
        exact this
    have h1 : (U ∩ O).Nonempty := by
      obtain ⟨y, hys, hyU⟩ := hne
      have hy : y ∈ O ∩ U := by rw [hOs]; exact ⟨hys, hyU⟩
      exact ⟨y, hyU, hy.1⟩
    have h2 : (U ∩ O').Nonempty := by
      obtain ⟨y, hyU, hys⟩ := hne2
      have hy : y ∈ O' ∩ U := by rw [hO's]; exact ⟨hyU, hys⟩
      exact ⟨y, hyU, hy.1⟩
    obtain ⟨y, hyU, hyO, hyO'⟩ := hU O O' hO hO' hsub h1 h2
    have hys : y ∈ s := by
      have : y ∈ O ∩ U := ⟨hyO, hyU⟩
      rw [hOs] at this
      exact this.1
    have hyns : y ∉ s := by
      have : y ∈ O' ∩ U := ⟨hyO', hyU⟩
      rw [hO's] at this
      exact this.2
    exact hyns hys
  · left
    ext x
    constructor
    · rintro ⟨hxs, hxU⟩
      exact hne ⟨x, hxs, hxU⟩
    · intro h
      exact absurd h (by simp)

theorem frontier_disjoint_interior (P : Set X) : Disjoint (frontier P) (_root_.interior P) := by
  rw [Set.disjoint_left]
  intro x hx hx'
  have hx2 : x ∉ _root_.interior P := by
    simpa only [frontier, Set.mem_sdiff] using hx.2
  exact hx2 hx'

theorem region_interior_eq_empty_or_subset {T : PlaneTiling} (i : T.Cell) {P : Set Plane}
    (hP : Convex ℝ P) (hfront : frontier (T.tile i).region = frontier P) :
    (T.tile i).region ∩ _root_.interior P = ∅ ∨
      _root_.interior P ⊆ (T.tile i).region := by
  have hdisj : Disjoint (frontier (T.tile i).region) (_root_.interior P) := by
    rw [hfront]
    exact frontier_disjoint_interior P
  have hclopen : IsClopen ((↑) ⁻¹' (T.tile i).region : Set ↥(_root_.interior P)) := by
    constructor
    · exact (region_isClosed T i).preimage continuous_subtype_val
    · rw [isOpen_induced_iff]
      refine ⟨_root_.interior (T.tile i).region, isOpen_interior, ?_⟩
      ext x
      simp only [Set.mem_preimage]
      constructor
      · intro hx
        exact interior_subset hx
      · intro hxK
        by_contra hxint
        have hxcl : (x : Plane) ∈ closure (T.tile i).region := subset_closure hxK
        have hxf : (x : Plane) ∈ frontier (T.tile i).region := ⟨hxcl, hxint⟩
        exact (Set.disjoint_left.1 hdisj) hxf x.2
  exact eq_empty_or_subset_of_isClopen (hP.interior.isPreconnected) hclopen

theorem mem_interior_of_mem_of_not_frontier {K : Set X} {x : X}
    (hxK : x ∈ K) (hxf : x ∉ frontier K) : x ∈ _root_.interior K := by
  by_contra h
  exact hxf ⟨subset_closure hxK, h⟩

theorem region_connected (T : PlaneTiling) (i : T.Cell) : IsConnected (T.tile i).region := by
  obtain ⟨e⟩ := (T.tile i).closedDisk
  have hne : (windowBox 1 : Set Plane).Nonempty := by
    refine ⟨(0,0), ?_⟩
    simp [windowBox]
  have hbase : IsConnected (windowBox 1 : Set Plane) :=
    MO407222.HexTile.windowBox_convex.isConnected hne
  have hbase' : IsConnected (Set.univ : Set ↥(windowBox 1)) := by
    rw [← connectedSpace_iff_univ]
    rwa [isConnected_iff_connectedSpace] at hbase
  have himg : e.symm '' (Set.univ : Set ↥(windowBox 1)) = (Set.univ : Set ↥(T.tile i).region) := by
    rw [Set.image_univ, Set.range_eq_univ.mpr e.symm.surjective]
  have hconn : IsConnected (Set.univ : Set ↥(T.tile i).region) := by
    rw [← himg]
    exact hbase'.image e.symm e.symm.continuous.continuousOn
  rw [isConnected_iff_connectedSpace, connectedSpace_iff_univ]
  exact hconn

theorem subset_of_interior_subset {K P : Set X} (hK : closure (_root_.interior K) = K)
    (hP : IsClosed P) (h : _root_.interior K ⊆ P) : K ⊆ P := by
  rw [← hK]
  calc closure (_root_.interior K) ⊆ closure P := closure_mono h
    _ = P := hP.closure_eq

theorem eq_of_interior_subset_of_subset {K P : Set X} (hK : closure (_root_.interior K) = K)
    (hP : closure (_root_.interior P) = P) (h1 : _root_.interior K ⊆ P)
    (h2 : _root_.interior P ⊆ K) : K = P := by
  have hPcl : IsClosed P := by rw [← hP]; exact isClosed_closure
  have hKcl : IsClosed K := by rw [← hK]; exact isClosed_closure
  exact le_antisymm (subset_of_interior_subset hK hPcl h1)
    (subset_of_interior_subset hP hKcl h2)

theorem closedBall_subset_of_sphere_subset {P : Set Plane} (hP : Convex ℝ P)
    {c : Plane} {r : ℝ} (hr : 0 < r) (h : Metric.sphere c r ⊆ P) :
    Metric.closedBall c r ⊆ P := by
  have hc : c ∈ P := by
    have ha : c + (r, 0) ∈ Metric.sphere c r := by
      rw [Metric.mem_sphere, Prod.dist_eq, Real.dist_eq, Real.dist_eq]
      have e1 : (c + (r, 0)).1 - c.1 = r := by simp
      have e2 : (c + (r, 0)).2 - c.2 = 0 := by simp
      rw [e1, e2]
      simp only [abs_zero, abs_of_pos hr]
      exact max_eq_left (le_of_lt hr)
    have hb : c - (r, 0) ∈ Metric.sphere c r := by
      rw [Metric.mem_sphere, Prod.dist_eq, Real.dist_eq, Real.dist_eq]
      have e1 : (c - (r, 0)).1 - c.1 = -r := by simp
      have e2 : (c - (r, 0)).2 - c.2 = 0 := by simp
      rw [e1, e2]
      simp only [abs_zero, abs_neg, abs_of_pos hr]
      exact max_eq_left (le_of_lt hr)
    have hmid := hP (h ha) (h hb) (by norm_num) (by norm_num)
      (by norm_num : (1:ℝ)/2 + 1/2 = 1)
    convert hmid using 1
    ext <;> simp [Prod.smul_fst, Prod.smul_snd, smul_eq_mul] <;> ring
  intro y hy
  rw [Metric.mem_closedBall] at hy
  by_cases hyd : y = c
  · rwa [hyd]
  · have hd : dist y c = max |y.1 - c.1| |y.2 - c.2| := by
      rw [Prod.dist_eq, Real.dist_eq, Real.dist_eq]
    set d : ℝ := max |y.1 - c.1| |y.2 - c.2| with hdd
    have hdpos : 0 < d := by
      rw [← hd]
      exact dist_pos.mpr hyd
    have hdler : d ≤ r := by rw [← hd]; exact hy
    set z : Plane := (c.1 + (r/d)*(y.1 - c.1), c.2 + (r/d)*(y.2 - c.2)) with hzz
    have hzdist : dist z c = r := by
      rw [Prod.dist_eq, Real.dist_eq, Real.dist_eq]
      have h1 : z.1 - c.1 = (r/d)*(y.1 - c.1) := by simp [hzz]
      have h2 : z.2 - c.2 = (r/d)*(y.2 - c.2) := by simp [hzz]
      rw [h1, h2, abs_mul, abs_mul, abs_of_pos (div_pos hr hdpos)]
      rw [← mul_max_of_nonneg _ _ (le_of_lt (div_pos hr hdpos))]
      rw [← hdd]
      field_simp
    have hzP : z ∈ P := h hzdist
    have hyz : y = (1 - d/r) • c + (d/r) • z := by
      ext
      · simp only [Prod.smul_fst, Prod.fst_add, smul_eq_mul]
        simp [hzz]
        field_simp [hr.ne', hdpos.ne']
        try ring
      · simp only [Prod.smul_snd, Prod.snd_add, smul_eq_mul]
        simp [hzz]
        field_simp [hr.ne', hdpos.ne']
        try ring
    rw [hyz]
    exact hP hc hzP (by
      have : d/r ≤ 1 := (div_le_one hr).mpr hdler
      linarith) (by positivity) (by field_simp; ring)

theorem frontier_nonempty_of_bounded {P : Set Plane} (hP : IsClosed P)
    (hbdd : ∃ R : ℝ, P ⊆ Metric.closedBall (0 : Plane) R)
    (hne : (_root_.interior P).Nonempty) : (frontier P).Nonempty := by
  by_contra h
  rw [Set.not_nonempty_iff_eq_empty] at h
  have hsub : P ⊆ _root_.interior P := by
    intro x hx
    by_contra hxint
    have hxf : x ∈ frontier P := ⟨subset_closure hx, hxint⟩
    rw [h] at hxf
    exact hxf
  have hPeq : P = _root_.interior P := Subset.antisymm hsub interior_subset
  have hopen : IsOpen P := by
    rw [hPeq]
    exact isOpen_interior
  have hneP : P.Nonempty := hne.mono interior_subset
  have hneC : Pᶜ.Nonempty := by
    obtain ⟨R, hR⟩ := hbdd
    have hR0 : 0 ≤ R := by
      obtain ⟨x0, hx0⟩ := hneP
      exact le_trans dist_nonneg (hR hx0)
    refine ⟨(R + 1, 0), ?_⟩
    simp only [mem_compl_iff]
    intro hmem
    have hdist := hR hmem
    have hdist' : max |R + 1| 0 ≤ R := by simpa using hdist
    have h2 : |R + 1| ≤ R := le_trans (le_max_left _ _) hdist'
    have h3 : |R + 1| = R + 1 := abs_of_pos (by linarith)
    rw [h3] at h2
    linarith
  have hCopen : IsOpen Pᶜ := by
    rw [isOpen_compl_iff]
    exact hP
  have hcover : (Set.univ : Set Plane) ⊆ P ∪ Pᶜ := by
    intro x _
    simp
  have hcontra := isPreconnected_univ P Pᶜ hopen hCopen hcover
    ⟨hneP.choose, trivial, hneP.choose_spec⟩
    ⟨hneC.choose, trivial, hneC.choose_spec⟩
  obtain ⟨x, -, hxP, hxC⟩ := hcontra
  exact hxC hxP

theorem ray_not_mem_of_convex {P : Set Plane} (hP : Convex ℝ P) {c u : Plane}
    (hc : c ∈ P) (hu : u ∉ P) {t : ℝ} (ht : 1 ≤ t) : c + t • (u - c) ∉ P := by
  intro hmem
  apply hu
  have htpos : 0 < t := by linarith
  have hone : (1 : ℝ) - 1/t = (t - 1)/t := by field_simp
  have hcoe : u = (1 - 1/t) • c + (1/t) • (c + t • (u - c)) := by
    ext <;> simp [Prod.smul_fst, Prod.smul_snd, Prod.fst_add, Prod.snd_add, smul_eq_mul]
    · field_simp
      try ring
    · field_simp
      try ring
  rw [hcoe]
  refine hP hc hmem ?_ ?_ ?_
  · rw [hone]; apply div_nonneg (by linarith) (by linarith)
  · positivity
  · rw [hone]; field_simp; ring

theorem not_mem_of_dist_gt {P : Set Plane} {c : Plane} {r : ℝ}
    (hsub : P ⊆ Metric.closedBall c r) {y : Plane} (hy : r < dist y c) : y ∉ P := by
  intro hyP
  have hle : dist y c ≤ r := by
    simpa using hsub hyP
  linarith

theorem dist_center_add_smul (c x : Plane) (a : ℝ) :
    dist (c + a • (x - c)) c = |a| * dist x c := by
  rw [dist_eq_norm]
  have h1 : c + a • (x - c) - c = a • (x - c) := by abel
  rw [h1, norm_smul, Real.norm_eq_abs, ← dist_eq_norm]

theorem proj_mem_sphere (c x : Plane) {R : ℝ} (hR0 : 0 < R) (hd : 0 < dist x c) :
    c + (R / dist x c) • (x - c) ∈ Metric.sphere c R := by
  rw [Metric.mem_sphere, dist_center_add_smul]
  rw [abs_of_nonneg (div_nonneg hR0.le hd.le)]
  exact div_mul_cancel₀ R hd.ne'

theorem radial_joined {P : Set Plane} (hP : Convex ℝ P) {c : Plane} (hc : c ∈ P)
    {r R : ℝ} (hsub : P ⊆ Metric.closedBall c r) (hrR : r < R) {x : Plane}
    (hx : x ∉ P) : JoinedIn Pᶜ x (c + (R / dist x c) • (x - c)) := by
  have hxne : x ≠ c := by rintro rfl; exact hx hc
  have hdpos : 0 < dist x c := dist_pos.mpr hxne
  have hdne : dist x c ≠ 0 := hdpos.ne'
  have hr0 : 0 ≤ r := by
    have h := hsub hc
    rw [Metric.mem_closedBall] at h
    simpa using h
  have hR0 : 0 < R := lt_of_le_of_lt hr0 hrR
  let f : ℝ → Plane := fun t => c + (((1 - t) * dist x c + t * R) / dist x c) • (x - c)
  have hcont : ContinuousOn f (Set.Icc (0:ℝ) 1) := by
    apply Continuous.continuousOn
    change Continuous fun t : ℝ =>
      c + (((1 - t) * dist x c + t * R) / dist x c) • (x - c)
    fun_prop
  have hf0 : f 0 = x := by
    show c + (((1 - (0:ℝ)) * dist x c + 0 * R) / dist x c) • (x - c) = x
    have h1 : (1 - (0:ℝ)) * dist x c + 0 * R = dist x c := by ring
    rw [h1, div_self hdne, one_smul, add_sub_cancel]
  have hf1 : f 1 = c + (R / dist x c) • (x - c) := by
    show c + (((1 - (1:ℝ)) * dist x c + 1 * R) / dist x c) • (x - c)
      = c + (R / dist x c) • (x - c)
    have h1 : (1 - (1:ℝ)) * dist x c + 1 * R = R := by ring
    rw [h1]
  have hmem : f '' Set.Icc (0:ℝ) 1 ⊆ Pᶜ := by
    rintro y ⟨t, ht, rfl⟩
    rw [mem_compl_iff]
    have ht0 : 0 ≤ t := ht.1
    have ht1 : t ≤ 1 := ht.2
    have hnum : 0 ≤ (1 - t) * dist x c + t * R := by
      have h1t : 0 ≤ 1 - t := by linarith
      nlinarith [hdpos.le, hR0.le]
    rcases le_total (dist x c) R with hdR | hRd
    · have hlam : 1 ≤ ((1 - t) * dist x c + t * R) / dist x c := by
        rw [le_div_iff₀ hdpos]
        nlinarith
      show f t ∉ P
      exact ray_not_mem_of_convex hP hc hx hlam
    · have hge : R ≤ dist (f t) c := by
        show R ≤ dist (c + (((1 - t) * dist x c + t * R) / dist x c) • (x - c)) c
        rw [dist_center_add_smul]
        rw [abs_of_nonneg (div_nonneg hnum hdpos.le)]
        rw [div_mul_cancel₀ _ hdne]
        nlinarith
      show f t ∉ P
      exact not_mem_of_dist_gt hsub (lt_of_lt_of_le hrR hge)
  exact JoinedIn.ofLine hcont hf0 hf1 hmem

theorem isPathConnected_compl_of_convex {P : Set Plane} (hP : Convex ℝ P)
    (hne : (_root_.interior P).Nonempty) (hbdd : Bornology.IsBounded P) :
    IsPathConnected Pᶜ := by
  obtain ⟨c, hcint⟩ := hne
  have hcP : c ∈ P := interior_subset hcint
  obtain ⟨r, hsub⟩ := hbdd.subset_closedBall c
  have hr0 : 0 ≤ r := by
    have h := hsub hcP
    rw [Metric.mem_closedBall] at h
    simpa using h
  have hrR : r < r + 1 := by linarith
  have hR0 : 0 < r + 1 := by linarith
  have hrank : 1 < Module.rank ℝ Plane := by
    rw [rank_prod', Module.rank_self, one_add_one_eq_two]
    exact Cardinal.one_lt_two
  have hsphere : IsPathConnected (Metric.sphere c (r + 1)) :=
    isPathConnected_sphere hrank c hR0.le
  have hsphere_sub : Metric.sphere c (r + 1) ⊆ Pᶜ := by
    intro y hy
    rw [mem_compl_iff, Metric.mem_sphere] at *
    exact not_mem_of_dist_gt hsub (by linarith)
  have hp0sphere : c + (r + 1, 0) ∈ Metric.sphere c (r + 1) := by
    rw [Metric.mem_sphere, Prod.dist_eq, Real.dist_eq, Real.dist_eq]
    have e1 : (c + (r + 1, 0)).1 - c.1 = r + 1 := by simp
    have e2 : (c + (r + 1, 0)).2 - c.2 = 0 := by simp
    rw [e1, e2, abs_zero, abs_of_pos hR0]
    exact max_eq_left hR0.le
  refine ⟨c + (r + 1, 0), hsphere_sub hp0sphere, ?_⟩
  intro y hy
  have hdpos : 0 < dist y c := dist_pos.mpr (by rintro rfl; exact hy hcP)
  have h1 : JoinedIn Pᶜ (c + (r + 1, 0)) (c + ((r + 1) / dist y c) • (y - c)) :=
    (hsphere.joinedIn (c + (r + 1, 0)) hp0sphere (c + ((r + 1) / dist y c) • (y - c))
      (proj_mem_sphere c y hR0 hdpos)).mono hsphere_sub
  have h2 : JoinedIn Pᶜ y (c + ((r + 1) / dist y c) • (y - c)) :=
    radial_joined hP hcP hsub hrR hy
  exact h1.trans h2.symm

theorem isPreconnected_compl_of_convex {P : Set Plane} (hP : Convex ℝ P)
    (hne : (_root_.interior P).Nonempty) (hbdd : Bornology.IsBounded P) :
    IsPreconnected Pᶜ :=
  (isPathConnected_compl_of_convex hP hne hbdd).isConnected.isPreconnected

theorem isPreconnected_compl_closure_of_convex {P : Set Plane} (hP : Convex ℝ P)
    (hne : (_root_.interior P).Nonempty) (hbdd : Bornology.IsBounded P) :
    IsPreconnected (closure P)ᶜ :=
  isPreconnected_compl_of_convex hP.closure (hne.mono (interior_mono subset_closure))
    hbdd.closure

theorem eq_of_frontier_eq_of_convex {K P : Set Plane}
    (hKcl : IsClosed K) (hKreg : closure (_root_.interior K) = K)
    (hKbdd : Bornology.IsBounded K) (hKne : K.Nonempty)
    (hPcl : IsClosed P) (hPconv : Convex ℝ P) (hPne : (_root_.interior P).Nonempty)
    (hPbdd : Bornology.IsBounded P) (hPreg : closure (_root_.interior P) = P)
    (hfront : frontier K = frontier P) : K = P := by
  have hKint : (_root_.interior K).Nonempty := by
    by_contra h
    rw [not_nonempty_iff_eq_empty] at h
    have hKempty : K = ∅ := by rw [← hKreg, h, closure_empty]
    exact hKne.ne_empty hKempty
  obtain ⟨rP, hPsub⟩ := hPbdd.subset_closedBall (0 : Plane)
  obtain ⟨rK, hKsub⟩ := hKbdd.subset_closedBall (0 : Plane)
  have hrP : 0 ≤ rP := by
    obtain ⟨x0, hx0⟩ := hPne
    have h := hPsub (interior_subset hx0)
    rw [Metric.mem_closedBall] at h
    linarith [dist_nonneg (x := x0) (y := (0 : Plane))]
  obtain ⟨x0, hx0⟩ := hKne
  have hrK : 0 ≤ rK := by
    have h := hKsub hx0
    rw [Metric.mem_closedBall] at h
    linarith [dist_nonneg (x := x0) (y := (0 : Plane))]
  have hyP : ((max rP rK + 1 : ℝ), (0 : ℝ)) ∉ P := by
    intro hmem
    have hd := hPsub hmem
    rw [Metric.mem_closedBall, Prod.dist_eq, Real.dist_eq, Real.dist_eq] at hd
    simp only [Prod.fst_zero, Prod.snd_zero, sub_zero, abs_zero] at hd
    have h1 : |max rP rK + 1| = max rP rK + 1 := abs_of_pos (by linarith [le_max_left rP rK])
    rw [h1] at hd
    have h2 : max rP rK + 1 ≤ max (max rP rK + 1) 0 := le_max_left _ _
    linarith [le_max_left rP rK]
  have hyK : ((max rP rK + 1 : ℝ), (0 : ℝ)) ∉ K := by
    intro hmem
    have hd := hKsub hmem
    rw [Metric.mem_closedBall, Prod.dist_eq, Real.dist_eq, Real.dist_eq] at hd
    simp only [Prod.fst_zero, Prod.snd_zero, sub_zero, abs_zero] at hd
    have h1 : |max rP rK + 1| = max rP rK + 1 := abs_of_pos (by linarith [le_max_right rP rK])
    rw [h1] at hd
    have h2 : max rP rK + 1 ≤ max (max rP rK + 1) 0 := le_max_left _ _
    linarith [le_max_right rP rK]
  have hclopen : IsClopen ((↑) ⁻¹' K : Set ↥(Pᶜ)) := by
    constructor
    · exact hKcl.preimage continuous_subtype_val
    · rw [isOpen_induced_iff]
      refine ⟨_root_.interior K, isOpen_interior, ?_⟩
      ext x
      simp only [mem_preimage]
      constructor
      · intro hx
        exact interior_subset hx
      · intro hxK
        have hxP : (x : Plane) ∉ P := fun h => x.property h
        have hxfP : (x : Plane) ∉ frontier P := by
          intro h
          exact hxP (by simpa [hPcl.closure_eq] using frontier_subset_closure h)
        have hxfK : (x : Plane) ∉ frontier K := by rw [hfront]; exact hxfP
        exact mem_interior_of_mem_of_not_frontier hxK hxfK
  have hPc : IsPreconnected Pᶜ := isPreconnected_compl_of_convex hPconv hPne hPbdd
  have hKP : K ⊆ P := by
    rcases eq_empty_or_subset_of_isClopen (s := K) (U := Pᶜ) hPc hclopen with hdisj | hsub
    · intro x hxK
      by_contra hxP
      have hxmem : x ∈ K ∩ Pᶜ := ⟨hxK, by simpa using hxP⟩
      rw [hdisj] at hxmem
      exact hxmem
    · exact absurd (hsub (by simpa using hyP)) hyK
  have hintPK : _root_.interior P ⊆ K := by
    have hclopen2 : IsClopen ((↑) ⁻¹' K : Set ↥(_root_.interior P)) := by
      constructor
      · exact hKcl.preimage continuous_subtype_val
      · rw [isOpen_induced_iff]
        refine ⟨_root_.interior K, isOpen_interior, ?_⟩
        ext x
        simp only [mem_preimage]
        constructor
        · intro hx
          exact interior_subset hx
        · intro hxK
          have hxfP : (x : Plane) ∉ frontier P := by
            intro h
            exact (Set.disjoint_left.1 (frontier_disjoint_interior P)) h x.2
          have hxfK : (x : Plane) ∉ frontier K := by rw [hfront]; exact hxfP
          exact mem_interior_of_mem_of_not_frontier hxK hxfK
    have hintKsub : _root_.interior K ⊆ _root_.interior P :=
      interior_maximal (Subset.trans interior_subset hKP) isOpen_interior
    have hne : (K ∩ _root_.interior P).Nonempty :=
      hKint.mono fun x hx => ⟨interior_subset hx, hintKsub hx⟩
    rcases eq_empty_or_subset_of_isClopen (s := K) (U := _root_.interior P)
      hPconv.interior.isPreconnected hclopen2 with hdisj | hsub
    · have h0 : K ∩ _root_.interior P = ∅ := hdisj
      exact absurd hne (by rw [h0]; exact not_nonempty_empty)
    · exact hsub
  have hPK : P ⊆ K := by
    rw [← hPreg]
    calc closure (_root_.interior P) ⊆ closure K := closure_mono hintPK
      _ = K := hKcl.closure_eq
  exact Subset.antisymm hKP hPK

theorem region_eq_convexHull_of_frontier_eq (T : PlaneTiling) (i : T.Cell)
    (hfront : frontier (convexHull ℝ (Set.range (T.tile i).polygon)) =
      (T.tile i).polygon.boundary ℝ) :
    (T.tile i).region = convexHull ℝ (Set.range (T.tile i).polygon) := by
  let i0 : Fin (T.tile i).sideCount :=
    ⟨0, by have h := (T.tile i).atLeastThree; omega⟩
  set P : Set Plane := convexHull ℝ (Set.range (T.tile i).polygon) with hP
  have hPconv : Convex ℝ P := convex_convexHull ℝ _
  have hPcl : IsClosed P := by
    rw [hP]
    exact ((Set.finite_range (T.tile i).polygon).isCompact_convexHull ℝ).isClosed
  have hPbdd : Bornology.IsBounded P := by
    rw [hP]
    exact ((Set.finite_range (T.tile i).polygon).isCompact_convexHull ℝ).isBounded
  have hfinrank : Module.finrank ℝ Plane = 2 := by
    simp [Module.finrank_prod]
  let p1 : Plane := (T.tile i).polygon i0
  let p2 : Plane := (T.tile i).polygon (finRotate (T.tile i).sideCount i0)
  let p3 : Plane := (T.tile i).polygon
    (finRotate (T.tile i).sideCount (finRotate (T.tile i).sideCount i0))
  have hindep : AffineIndependent ℝ ![p1, p2, p3] := by
    rw [affineIndependent_iff_not_collinear_set]
    simpa [p1, p2, p3] using (T.tile i).genuineCorners i0
  let S : Affine.Simplex ℝ Plane 2 := ⟨![p1, p2, p3], hindep⟩
  have hspan3 : affineSpan ℝ (Set.range ![p1, p2, p3]) = ⊤ := by
    have h := S.span_eq_top hfinrank
    have hS : Set.range S.points = Set.range ![p1, p2, p3] := rfl
    rwa [hS] at h
  have hsub : Set.range ![p1, p2, p3] ⊆ Set.range (T.tile i).polygon := by
    rintro x ⟨j, rfl⟩
    fin_cases j
    · exact ⟨i0, rfl⟩
    · exact ⟨finRotate (T.tile i).sideCount i0, rfl⟩
    · exact ⟨finRotate (T.tile i).sideCount (finRotate (T.tile i).sideCount i0), rfl⟩
  have hPne : (_root_.interior P).Nonempty := by
    rw [hP]
    refine (interior_convexHull_nonempty_iff_affineSpan_eq_top
      (s := Set.range (T.tile i).polygon)).mpr ?_
    have hle : (⊤ : AffineSubspace ℝ Plane) ≤ affineSpan ℝ (Set.range (T.tile i).polygon) := by
      rw [← hspan3]
      exact affineSpan_mono ℝ hsub
    exact top_le_iff.mp hle
  have hPreg : closure (_root_.interior P) = P := by
    rw [hPconv.closure_interior_eq_closure_of_nonempty_interior hPne, hPcl.closure_eq]
  have hfront' : frontier (T.tile i).region = frontier P := by
    rw [(T.tile i).boundaryEq, ← hfront]
  exact eq_of_frontier_eq_of_convex (region_isClosed T i) (T.tile i).regularRegion
    (region_isCompact T i).isBounded (region_connected T i).nonempty
    hPcl hPconv hPne hPbdd hPreg hfront'

end MO407222
end MO407222_Jordan
section MO407222_Regular

open Set OMA.S_mo_407222
open scoped Topology

namespace MO407222

theorem triangle_frontier_convexHull (p : Polygon Plane 3)
    (hi : AffineIndependent ℝ p.vertices) :
    frontier (convexHull ℝ (range p)) = p.boundary ℝ := by
  let b : AffineBasis (Fin 3) ℝ Plane :=
    ⟨p.vertices, hi, hi.affineSpan_eq_top_iff_card_eq_finrank_add_one.mpr
      (by simp [Module.finrank_prod])⟩
  have hclosed : IsClosed (convexHull ℝ (range b)) :=
    ((finite_range b).isCompact_convexHull ℝ).isClosed
  change frontier (convexHull ℝ (range b)) = p.boundary ℝ
  rw [frontier, hclosed.closure_eq, b.interior_convexHull,
    b.convexHull_eq_nonneg_coord]
  have hedge (i : Fin 3) : p.edgeSet ℝ i = segment ℝ (b i) (b (finRotate 3 i)) :=
    affineSegment_eq_segment _ _ _
  have hrot0 : finRotate 3 (0 : Fin 3) = 1 := by decide
  have hrot1 : finRotate 3 (1 : Fin 3) = 2 := by decide
  have hrot2 : finRotate 3 (2 : Fin 3) = 0 := by decide
  ext x
  simp only [mem_sdiff, mem_ofPred_eq, Polygon.boundary, mem_iUnion]
  constructor
  · rintro ⟨h₀, hpos⟩
    push Not at hpos
    obtain ⟨j, hj⟩ := hpos
    have hz : b.coord j x = 0 := le_antisymm hj (h₀ j)
    have hsum := b.sum_coord_apply_eq_one x
    have hx := b.linear_combination_coord_eq_self x
    rw [Fin.sum_univ_three] at hsum hx
    have hj' : j = 0 ∨ j = 1 ∨ j = 2 := by omega
    rcases hj' with rfl | rfl | rfl
    · refine ⟨1, ?_⟩
      rw [hedge, hrot1]
      refine ⟨_, _, h₀ 1, h₀ 2, ?_, ?_⟩
      · simpa only [hz, zero_add] using hsum
      · simpa only [hz, zero_smul, zero_add] using hx
    · refine ⟨2, ?_⟩
      rw [hedge, hrot2]
      refine ⟨_, _, h₀ 2, h₀ 0, ?_, ?_⟩
      · rw [add_comm]
        simpa only [hz, add_zero] using hsum
      · rw [add_comm]
        simpa only [hz, zero_smul, add_zero] using hx
    · refine ⟨0, ?_⟩
      rw [hedge, hrot0]
      refine ⟨_, _, h₀ 0, h₀ 1, ?_, ?_⟩
      · simpa only [hz, add_zero] using hsum
      · simpa only [hz, zero_smul, add_zero] using hx
  · rintro ⟨i, hi⟩
    rw [hedge, segment_eq_image_lineMap] at hi
    obtain ⟨t, ht, rfl⟩ := hi
    have hc (j : Fin 3) :
        b.coord j (AffineMap.lineMap (b i) (b (finRotate 3 i)) t) =
          (1 - t) * (if j = i then 1 else 0) +
            t * (if j = finRotate 3 i then 1 else 0) := by
      rw [AffineMap.apply_lineMap, AffineMap.lineMap_apply_module,
        b.coord_apply, b.coord_apply, smul_eq_mul, smul_eq_mul]
    refine ⟨fun j => ?_, ?_⟩
    · rw [hc]
      have ht' : 0 ≤ 1 - t := sub_nonneg.mpr ht.2
      split_ifs <;> simp [ht.1, ht']
    · have hz : b.coord (finRotate 3 (finRotate 3 i))
          (AffineMap.lineMap (b i) (b (finRotate 3 i)) t) = 0 := by
        rw [hc]
        have hi' : i = 0 ∨ i = 1 ∨ i = 2 := by omega
        rcases hi' with rfl | rfl | rfl <;> simp [hrot0, hrot1, hrot2]
      exact fun hp => (ne_of_gt (hp _)) hz

theorem triangle_region_eq_convexHull (T : PlaneTiling) (i : T.Cell)
    (h : (T.tile i).sideCount = 3) :
    (T.tile i).region = convexHull ℝ (range (T.tile i).polygon) := by
  apply region_eq_convexHull_of_frontier_eq
  generalize ht : T.tile i = t at h ⊢
  obtain ⟨n, hn, p, hd, hg, region, disk, reg, front⟩ := t
  change n = 3 at h
  subst n
  apply triangle_frontier_convexHull
  have hpoints : p.vertices = ![p 0, p 1, p 2] := by
    funext j
    fin_cases j <;> rfl
  change AffineIndependent ℝ p.vertices
  rw [hpoints]
  rw [affineIndependent_iff_not_collinear_set]
  have hrot0 : finRotate 3 (0 : Fin 3) = 1 := by decide
  have hrot1 : finRotate 3 (1 : Fin 3) = 2 := by decide
  simpa only [hrot0, hrot1, Matrix.cons_val_zero, Matrix.cons_val_one,
    Matrix.cons_val_two] using hg 0

theorem regularGrid_sideCount {T : PlaneTiling} {n : ℕ} (hn : 0 < n)
    (h : T.regularGrid n) (i : T.Cell) : (T.tile i).sideCount = n := by
  classical
  obtain ⟨_, radius, hr, htile⟩ := h
  obtain ⟨c, s, hs, hvertices⟩ := htile i
  have hs0 : s ≠ 0 := by
    intro hzero
    simp [hzero] at hs
    linarith
  have h₁ : Function.Injective (fun j => Complex.mk ((T.tile i).polygon j).1
      ((T.tile i).polygon j).2) :=
    Complex.equivRealProd.symm.injective.comp (T.tile i).distinctCorners
  have h₂ : Function.Injective (fun z : ℂ => c + s * z) := fun _ _ h =>
    mul_left_cancel₀ hs0 (add_left_cancel h)
  have hroots : {z : ℂ | z ^ n = 1} = ↑(Polynomial.nthRootsFinset n (1 : ℂ)) := by
    ext z
    exact (Polynomial.mem_nthRootsFinset hn (1 : ℂ)).symm
  have hcard := congrArg Set.ncard hvertices
  rw [ncard_range_of_injective h₁, Nat.card_fin, ncard_image_of_injective _ h₂,
    hroots, ncard_coe_finset, (Complex.isPrimitiveRoot_exp n hn.ne').card_nthRootsFinset] at hcard
  exact hcard

theorem regularGrid_three_region_eq_convexHull {T : PlaneTiling} (h : T.regularGrid 3)
    (i : T.Cell) : (T.tile i).region = convexHull ℝ (range (T.tile i).polygon) :=
  triangle_region_eq_convexHull T i (regularGrid_sideCount (by decide) h i)

noncomputable def complexSimilarity (c s : ℂ) (hs : s ≠ 0) : ℂ ≃ᵃ[ℝ] Plane :=
  ((Units.mulLeftLinearEquiv ℝ ℂ (Units.mk0 s hs)).toAffineEquiv.trans
    (AffineEquiv.constVAdd ℝ ℂ c)).trans Complex.equivRealProdLm.toAffineEquiv

theorem complexSimilarity_apply (c s : ℂ) (hs : s ≠ 0) (z : ℂ) :
    complexSimilarity c s hs z = Complex.equivRealProd (c + s * z) := rfl

theorem complexSimilarity_dist (c s : ℂ) (hs : s ≠ 0) (z w : ℂ) :
    dist (complexSimilarity c s hs z) (complexSimilarity c s hs w) ≤ ‖s‖ * dist z w ∧
    ‖s‖ * dist z w ≤ 2 * dist (complexSimilarity c s hs z) (complexSimilarity c s hs w) := by
  have hsub : (c + s * z) - (c + s * w) = s * (z - w) := by ring
  have hd : dist (complexSimilarity c s hs z) (complexSimilarity c s hs w) =
      max |(s * (z - w)).re| |(s * (z - w)).im| := by
    rw [Prod.dist_eq, Real.dist_eq, Real.dist_eq]
    change max |(c + s * z).re - (c + s * w).re| |(c + s * z).im - (c + s * w).im| = _
    rw [← Complex.sub_re, ← Complex.sub_im, hsub]
  rw [hd, dist_eq_norm, ← norm_mul]
  refine ⟨max_le (Complex.abs_re_le_norm _) (Complex.abs_im_le_norm _), ?_⟩
  refine (Complex.norm_le_abs_re_add_abs_im _).trans ?_
  exact (add_le_add (le_max_left _ _) (le_max_right _ _)).trans_eq (two_mul _).symm

noncomputable def cartesianSimilarity (c s : ℂ) (hs : s ≠ 0) : Plane ≃ᵃ[ℝ] Plane :=
  Complex.equivRealProdLm.symm.toAffineEquiv.trans (complexSimilarity c s hs)

theorem cartesianSimilarity_apply (c s : ℂ) (hs : s ≠ 0) (p : Plane) :
    cartesianSimilarity c s hs p = Complex.equivRealProd (c + s * Complex.equivRealProd.symm p) := rfl

theorem cartesianSimilarity_dist (c s : ℂ) (hs : s ≠ 0) (x y : Plane) :
    dist (cartesianSimilarity c s hs x) (cartesianSimilarity c s hs y) ≤ 2 * ‖s‖ * dist x y ∧
    ‖s‖ * dist x y ≤ 2 * dist (cartesianSimilarity c s hs x) (cartesianSimilarity c s hs y) := by
  let u := Complex.equivRealProd.symm x
  let v := Complex.equivRealProd.symm y
  have hid : dist x y ≤ dist u v ∧ dist u v ≤ 2 * dist x y := by
    simpa only [u, v, complexSimilarity_apply, norm_one, one_mul, zero_add, Equiv.apply_symm_apply]
      using complexSimilarity_dist 0 1 one_ne_zero u v
  have h := complexSimilarity_dist c s hs u v
  refine ⟨?_, (mul_le_mul_of_nonneg_left hid.1 (norm_nonneg s)).trans h.2⟩
  calc
    _ ≤ ‖s‖ * dist u v := h.1
    _ ≤ ‖s‖ * (2 * dist x y) := mul_le_mul_of_nonneg_left hid.2 (norm_nonneg s)
    _ = 2 * ‖s‖ * dist x y := by ring

theorem normSq_cartesian_sub (x y : Plane) :
    Complex.normSq (Complex.equivRealProd.symm x - Complex.equivRealProd.symm y) =
      planeDistSq x y := by
  change (x.1 - y.1) * (x.1 - y.1) + (x.2 - y.2) * (x.2 - y.2) = _
  unfold planeDistSq
  ring

theorem regularGrid_uniformTileBounds_of_convexHull {T : PlaneTiling} {n : ℕ} (hn : 0 < n)
    (h : T.regularGrid n)
    (hregion : ∀ i, (T.tile i).region = convexHull ℝ (range (T.tile i).polygon)) :
    Nonempty (UniformTileBounds T) := by
  classical
  obtain ⟨_, radius, hr, htiles⟩ := h
  choose center scale hscale hvertices using htiles
  have hscale₀ (i : T.Cell) : scale i ≠ 0 := by
    intro hzero
    have h := hscale i
    rw [hzero, norm_zero] at h
    exact hr.ne' h.symm
  let A (i : T.Cell) := complexSimilarity (center i) (scale i) (hscale₀ i)
  let e (i : T.Cell) : ℂ ≃ₜ Plane := (A i).toContinuousAffineEquiv.toHomeomorph
  let roots : Set ℂ := {z | z ^ n = 1}
  let P := convexHull ℝ roots
  have himage (i : T.Cell) : (T.tile i).region = e i '' P := by
    rw [hregion]
    change convexHull ℝ (range (T.tile i).polygon) = (A i).toAffineMap '' convexHull ℝ roots
    rw [(A i).toAffineMap.image_convexHull]
    congr 1
    have hh := congrArg (fun s : Set ℂ => Complex.equivRealProd '' s) (hvertices i)
    rw [← Set.range_comp, Set.image_image] at hh
    exact hh
  have hint (i : T.Cell) : _root_.interior (T.tile i).region = e i '' _root_.interior P := by
    rw [himage, (e i).image_interior]
  obtain ⟨i₀, _⟩ := Set.mem_iUnion.1 (show (0 : Plane) ∈ ⋃ i, (T.tile i).region from
    T.covers.symm ▸ mem_univ _)
  have hnonempty : (_root_.interior (T.tile i₀).region).Nonempty := by
    rw [← closure_nonempty_iff, (T.tile i₀).regularRegion]
    exact tile_region_nonempty (T.tile i₀)
  rw [hint, image_nonempty] at hnonempty
  obtain ⟨p, hp⟩ := hnonempty
  obtain ⟨δ, hδ, hball⟩ := Metric.mem_nhds_iff.mp (mem_interior_iff_mem_nhds.mp
    (show p ∈ _root_.interior (_root_.interior P) from by rwa [interior_interior]))
  have hPbounded : Bornology.IsBounded P := by
    refine Metric.isBounded_closedBall.subset (convexHull_min ?_ (convex_closedBall (0 : ℂ) 1))
    intro z hz
    rw [Metric.mem_closedBall, dist_zero_right, Complex.norm_eq_one_of_pow_eq_one hz hn.ne']
  obtain ⟨R, hR, hP⟩ := hPbounded.subset_closedBall_lt 0 p
  have hmetric (i : T.Cell) (z w : ℂ) :
      dist (e i z) (e i w) ≤ radius * dist z w ∧
      radius * dist z w ≤ 2 * dist (e i z) (e i w) := by
    change dist (A i z) (A i w) ≤ radius * dist z w ∧
      radius * dist z w ≤ 2 * dist (A i z) (A i w)
    simpa only [hscale i] using complexSimilarity_dist (center i) (scale i) (hscale₀ i) z w
  refine ⟨{
    innerRadius := radius * δ / 2
    outerRadius := radius * R
    inner_pos := by positivity
    outer_pos := mul_pos hr hR
    center := fun i => e i p
    inner_subset := ?_
    subset_outer := ?_ }⟩
  · intro i x hx
    obtain ⟨z, rfl⟩ := (e i).surjective x
    rw [hint]
    refine ⟨z, hball ?_, rfl⟩
    rw [Metric.mem_ball] at hx ⊢
    have hd := (hmetric i z p).2
    exact (mul_lt_mul_iff_right₀ hr).mp (by nlinarith)
  · intro i x hx
    rw [himage] at hx
    obtain ⟨z, hz, rfl⟩ := hx
    exact (hmetric i z p).1.trans (mul_le_mul_of_nonneg_left (hP hz) hr.le)

theorem regularGrid_three_uniformTileBounds {T : PlaneTiling} (h : T.regularGrid 3) :
    Nonempty (UniformTileBounds T) :=
  regularGrid_uniformTileBounds_of_convexHull (by decide) h (regularGrid_three_region_eq_convexHull h)

theorem extremePoints_segment_pair {a b : Plane} (hab : a ≠ b) :
    (segment ℝ a b).extremePoints ℝ = ({a, b} : Set Plane) := by
  have hleft (x y : Plane) (hne : x ≠ y) : x ∈ (segment ℝ x y).extremePoints ℝ := by
    refine mem_extremePoints_iff_forall_segment.mpr ⟨left_mem_segment ℝ x y, ?_⟩
    simp only [segment_eq_image_lineMap]
    rintro _ ⟨u, hu, rfl⟩ _ ⟨v, hv, rfl⟩ ⟨t, ht, hx⟩
    have hzero : AffineMap.lineMap u v t = 0 := by
      apply AffineMap.lineMap_injective ℝ hne
      rw [AffineMap.apply_lineMap, AffineMap.lineMap_apply_zero]
      exact hx
    by_cases hu₀ : u = 0
    · exact Or.inl (by simp [hu₀])
    by_cases hv₀ : v = 0
    · exact Or.inr (by simp [hv₀])
    have hu' := lt_of_le_of_ne hu.1 (Ne.symm hu₀)
    have hv' := lt_of_le_of_ne hv.1 (Ne.symm hv₀)
    exfalso
    rw [AffineMap.lineMap_apply_module, smul_eq_mul, smul_eq_mul] at hzero
    rcases eq_or_lt_of_le ht.2 with ht₁ | ht₁
    · simp [ht₁, hv₀] at hzero
    · nlinarith [mul_pos (sub_pos.mpr ht₁) hu', mul_nonneg ht.1 hv'.le]
  apply Subset.antisymm
  · rw [← convexHull_pair]
    exact extremePoints_convexHull_subset
  · rw [insert_subset_iff, singleton_subset_iff]
    refine ⟨hleft a b hab, ?_⟩
    rw [segment_symm]
    exact hleft b a hab.symm

theorem tile_eq_of_mem_interior_mem {T : PlaneTiling} {i j : T.Cell} {p : Plane}
    (hi : p ∈ _root_.interior (T.tile i).region) (hj : p ∈ (T.tile j).region) : i = j := by
  by_contra hne
  rw [← (T.tile j).regularRegion] at hj
  obtain ⟨q, hq⟩ := mem_closure_iff_nhds.mp hj _
    (isOpen_interior.mem_nhds hi)
  exact (Set.disjoint_left.mp (T.disjointInteriors hne)) hq.1 hq.2

theorem segment_endpoints {a b x y : Plane} (hab : a ≠ b) (hxy : x ≠ y)
    (h : segment ℝ a b = segment ℝ x y) : (x = a ∧ y = b) ∨ (x = b ∧ y = a) := by
  have he : ({x, y} : Set Plane) = {a, b} := by
    rw [← extremePoints_segment_pair hxy, ← extremePoints_segment_pair hab, h]
  have hx : x = a ∨ x = b := by
    have : x ∈ ({a, b} : Set Plane) := he ▸ (by simp : x ∈ ({x, y} : Set Plane))
    simpa only [mem_insert_iff, mem_singleton_iff] using this
  have hy : y = a ∨ y = b := by
    have : y ∈ ({a, b} : Set Plane) := he ▸ (by simp : y ∈ ({x, y} : Set Plane))
    simpa only [mem_insert_iff, mem_singleton_iff] using this
  rcases hx with hx | hx <;> rcases hy with hy | hy <;> grind

end MO407222
end MO407222_Regular
section MO407222_TriangleGrid

open Set OMA.S_mo_407222

namespace MO407222

private theorem normSq_planeDiff (x y : Plane) :
    Complex.normSq (Complex.equivRealProdLm.symm x - Complex.equivRealProdLm.symm y) =
      planeDistSq x y := normSq_cartesian_sub x y

private theorem normSq_sub_cubeRoots {u v : ℂ} (hu : u ^ 3 = 1) (hv : v ^ 3 = 1)
    (hne : u ≠ v) : Complex.normSq (u - v) = 3 := by
  have hv₀ : v ≠ 0 := by
    intro h
    simp [h] at hv
  let w := u / v
  have hw : w ^ 3 = 1 := by simp [w, div_pow, hu, hv]
  have hw₀ : w ≠ 0 := by
    intro h
    simp [h] at hw
  have hw₁ : w ≠ 1 := fun h => hne ((div_eq_iff hv₀).mp h |>.trans (one_mul _))
  have hsum : w ^ 2 + w + 1 = 0 := by
    have hm : (w - 1) * (w ^ 2 + w + 1) = 0 := by linear_combination hw
    exact (mul_eq_zero.mp hm).resolve_left (sub_ne_zero.mpr hw₁)
  have hconj : starRingEnd ℂ w = w ^ 2 := by
    rw [← Complex.inv_eq_conj (Complex.norm_eq_one_of_pow_eq_one hw (by decide))]
    apply mul_left_cancel₀ hw₀
    rw [mul_inv_cancel₀ hw₀, ← pow_succ', hw]
  have hre : (w + starRingEnd ℂ w + 1).re = 0 := by
    rw [hconj, add_comm w, hsum, Complex.zero_re]
  simp only [Complex.add_re, Complex.conj_re, Complex.one_re] at hre
  have hnorm : Complex.normSq (w - 1) = 3 := by
    rw [Complex.normSq_sub, Complex.normSq_eq_norm_sq w,
      Complex.norm_eq_one_of_pow_eq_one hw (by decide)]
    simp only [map_one, mul_one]
    linarith
  rw [show u - v = (w - 1) * v by
    rw [sub_mul, one_mul, div_mul_cancel₀ u hv₀]]
  rw [Complex.normSq_mul, hnorm, Complex.normSq_eq_norm_sq,
    Complex.norm_eq_one_of_pow_eq_one hv (by decide)]
  norm_num

theorem regularGrid_three_equidistant {T : PlaneTiling} (h : T.regularGrid 3) :
    ∃ d : ℝ, 0 < d ∧ ∀ (i : T.Cell) (a b : Fin (T.tile i).sideCount), a ≠ b →
      planeDistSq ((T.tile i).polygon a) ((T.tile i).polygon b) = d := by
  obtain ⟨_, r, hr, htiles⟩ := h
  refine ⟨3 * r ^ 2, by positivity, ?_⟩
  intro i a b hab
  obtain ⟨c, s, hs, hvs⟩ := htiles i
  obtain ⟨u, hu, hua⟩ := hvs ▸ mem_range_self a
  obtain ⟨v, hv, hvb⟩ := hvs ▸ mem_range_self b
  have huv : u ≠ v := by
    intro e
    have hvv := hua.symm.trans ((congrArg (fun z : ℂ => c + s * z) e).trans hvb)
    exact hab ((T.tile i).distinctCorners (Complex.equivRealProd.symm.injective hvv))
  change u ^ 3 = 1 at hu
  change v ^ 3 = 1 at hv
  change c + s * u = Complex.equivRealProdLm.symm ((T.tile i).polygon a) at hua
  change c + s * v = Complex.equivRealProdLm.symm ((T.tile i).polygon b) at hvb
  calc
    planeDistSq ((T.tile i).polygon a) ((T.tile i).polygon b) =
        Complex.normSq
          (Complex.equivRealProdLm.symm ((T.tile i).polygon a) -
            Complex.equivRealProdLm.symm ((T.tile i).polygon b)) := (normSq_planeDiff _ _).symm
    _ = Complex.normSq (s * (u - v)) := by
      rw [← hua, ← hvb]
      congr 1
      ring
    _ = 3 * r ^ 2 := by
      rw [Complex.normSq_mul, normSq_sub_cubeRoots hu hv huv, Complex.normSq_eq_norm_sq, hs, mul_comm]

private theorem tip_eq_or_eq_halfTurn {a b p q : Plane} (hab : a ≠ b)
    (hp₁ : planeDistSq p a = planeDistSq b a)
    (hp₂ : planeDistSq p b = planeDistSq b a)
    (hq₁ : planeDistSq q a = planeDistSq b a)
    (hq₂ : planeDistSq q b = planeDistSq b a) : q = p ∨ q = a + b - p := by
  let f := Complex.equivRealProdLm.symm
  have hd (x y : Plane) : Complex.normSq (f x - f y) = planeDistSq x y :=
    normSq_planeDiff x y
  let d := f b - f a
  have hd₀ : d ≠ 0 := sub_ne_zero.mpr (f.injective.ne hab.symm)
  have hds : Complex.normSq d ≠ 0 := fun h => hd₀ (Complex.normSq_eq_zero.mp h)
  let x := (f p - f a) / d
  let y := (f q - f a) / d
  have hscale (z : Plane) : ((f z - f a) / d - 1) * d = f z - f b := by
    rw [sub_mul, div_mul_cancel₀ _ hd₀, one_mul]
    dsimp [d]
    abel
  have hn₁ (z : Plane) (hz : planeDistSq z a = planeDistSq b a) :
      Complex.normSq ((f z - f a) / d) = 1 := by
    rw [Complex.normSq_div, hd, show Complex.normSq d = planeDistSq b a from hd b a, ← hz]
    exact div_self (hz.symm ▸ (show planeDistSq b a ≠ 0 from (hd b a) ▸ hds))
  have hn₂ (z : Plane) (hz : planeDistSq z b = planeDistSq b a) :
      Complex.normSq ((f z - f a) / d - 1) = 1 := by
    apply mul_right_cancel₀ hds
    rw [← Complex.normSq_mul, hscale, hd, one_mul, hz, ← hd b a]
  have hre (z : ℂ) (h₁ : Complex.normSq z = 1) (h₂ : Complex.normSq (z - 1) = 1) :
      z.re = 1 / 2 := by
    rw [Complex.normSq_sub, h₁] at h₂
    simp only [map_one, mul_one] at h₂
    linarith
  have hx := hre x (hn₁ p hp₁) (hn₂ p hp₂)
  have hy := hre y (hn₁ q hq₁) (hn₂ q hq₂)
  have him : y.im ^ 2 = x.im ^ 2 := by
    have hxn := hn₁ p hp₁
    have hyn := hn₁ q hq₁
    change Complex.normSq x = 1 at hxn
    change Complex.normSq y = 1 at hyn
    rw [Complex.normSq_apply, hx] at hxn
    rw [Complex.normSq_apply, hy] at hyn
    nlinarith
  rcases eq_or_eq_neg_of_sq_eq_sq _ _ him with hsame | hneg
  · left
    apply f.injective
    have he : y = x := Complex.ext (hy.trans hx.symm) hsame
    change (f q - f a) / d = (f p - f a) / d at he
    have hm := congrArg (fun z : ℂ => z * d) he
    change (f q - f a) / d * d = (f p - f a) / d * d at hm
    rw [div_mul_cancel₀ _ hd₀, div_mul_cancel₀ _ hd₀] at hm
    exact sub_left_inj.mp hm
  · right
    apply f.injective
    have he : y = 1 - x := Complex.ext (by simp only [Complex.sub_re, Complex.one_re, hx, hy]; norm_num)
      (by simp only [Complex.sub_im, Complex.one_im, zero_sub, hneg])
    have hm := congrArg (fun z : ℂ => z * d) he
    change (f q - f a) / d * d = (1 - (f p - f a) / d) * d at hm
    rw [div_mul_cancel₀ _ hd₀, sub_mul, one_mul, div_mul_cancel₀ _ hd₀] at hm
    rw [map_sub, map_add]
    dsimp [d] at hm
    linear_combination hm

private theorem triangle_edge_data (t : Tile) (ht : t.sideCount = 3)
    (a : Fin t.sideCount) :
    let b := finRotate t.sideCount a
    let c := finRotate t.sideCount b
    a ≠ b ∧ c ≠ a ∧ c ≠ b ∧
      range t.polygon = insert (t.polygon c) {t.polygon a, t.polygon b} := by
  obtain ⟨n, hn, p, hd, hg, region, disk, reg, front⟩ := t
  change n = 3 at ht
  subst n
  let b := finRotate 3 a
  let c := finRotate 3 b
  have hne : ∀ i : Fin 3, i ≠ finRotate 3 i ∧
      finRotate 3 (finRotate 3 i) ≠ i ∧ finRotate 3 (finRotate 3 i) ≠ finRotate 3 i := by decide
  refine ⟨(hne a).1, (hne a).2.1, (hne a).2.2, ?_⟩
  have hidx : ∀ i j : Fin 3, j = i ∨ j = finRotate 3 i ∨ j = finRotate 3 (finRotate 3 i) := by
    decide
  change range p = insert (p c) {p a, p b}
  ext x
  simp only [mem_range, mem_insert_iff, mem_singleton_iff]
  constructor
  · rintro ⟨j, rfl⟩
    rcases hidx a j with h | h | h
    · exact Or.inr (Or.inl (congrArg p h))
    · exact Or.inr (Or.inr (congrArg p h))
    · exact Or.inl (congrArg p h)
  · rintro (rfl | rfl | rfl)
    exacts [⟨c, rfl⟩, ⟨a, rfl⟩, ⟨b, rfl⟩]

noncomputable def halfTurn (a b : Plane) : Plane ≃ᵃ[ℝ] Plane :=
  AffineEquiv.pointReflection ℝ ((1 / 2 : ℝ) • (a + b))

theorem halfTurn_apply (a b x : Plane) : halfTurn a b x = a + b - x := by
  rw [halfTurn, AffineEquiv.pointReflection_apply]
  change (1 / 2 : ℝ) • (a + b) - x + (1 / 2 : ℝ) • (a + b) = _
  rw [sub_add_eq_add_sub, ← add_smul]
  norm_num

theorem regularGrid_three_across_edge {T : PlaneTiling} (h : T.regularGrid 3)
    (i : T.Cell) (a : Fin (T.tile i).sideCount) :
    let A := (T.tile i).polygon a
    let B := (T.tile i).polygon (finRotate _ a)
    ∃ j : T.Cell, j ≠ i ∧
      range (T.tile j).polygon = halfTurn A B '' range (T.tile i).polygon ∧
      (T.tile j).region = halfTurn A B '' (T.tile i).region := by
  obtain ⟨j, x, hji, hedge⟩ := h.1 i a
  have hi := regularGrid_sideCount (by decide) h i
  have hj := regularGrid_sideCount (by decide) h j
  let b := finRotate (T.tile i).sideCount a
  let c := finRotate (T.tile i).sideCount b
  let y := finRotate (T.tile j).sideCount x
  let z := finRotate (T.tile j).sideCount y
  let A := (T.tile i).polygon a
  let B := (T.tile i).polygon b
  let P := (T.tile i).polygon c
  let X := (T.tile j).polygon x
  let Y := (T.tile j).polygon y
  let Q := (T.tile j).polygon z
  obtain ⟨hab, hca, hcb, hv₁⟩ := triangle_edge_data (T.tile i) hi a
  obtain ⟨hxy, hzx, hzy, hv₂⟩ := triangle_edge_data (T.tile j) hj x
  change range (T.tile i).polygon = insert P {A, B} at hv₁
  change range (T.tile j).polygon = insert Q {X, Y} at hv₂
  have hAB : A ≠ B := (T.tile i).distinctCorners.ne hab
  have hXY : X ≠ Y := (T.tile j).distinctCorners.ne hxy
  have hsegment : segment ℝ A B = segment ℝ X Y := by
    simpa only [Polygon.edgeSet, affineSegment_eq_segment] using hedge
  have hpair : ({X, Y} : Set Plane) = {A, B} := by
    rw [← extremePoints_segment_pair hXY, ← extremePoints_segment_pair hAB, hsegment]
  obtain ⟨d, _, hdist⟩ := regularGrid_three_equidistant h
  have hbase : planeDistSq B A = d := hdist i b a hab.symm
  have hdistQ (U : Plane) (hU : U ∈ ({A, B} : Set Plane)) : planeDistSq Q U = d := by
    rw [← hpair, mem_insert_iff, mem_singleton_iff] at hU
    rcases hU with rfl | rfl
    · exact hdist j z x hzx
    · exact hdist j z y hzy
  have htip := tip_eq_or_eq_halfTurn hAB
    ((hdist i c a hca).trans hbase.symm) ((hdist i c b hcb).trans hbase.symm)
    ((hdistQ A (by simp)).trans hbase.symm) ((hdistQ B (by simp)).trans hbase.symm)
  have htip' : Q = A + B - P := by
    rcases htip with hsame | hturn
    · exfalso
      apply hji
      apply region_injective T
      change (T.tile j).region = (T.tile i).region
      change Q = P at hsame
      rw [regularGrid_three_region_eq_convexHull h j, regularGrid_three_region_eq_convexHull h i,
        hv₂, hv₁, hpair, hsame]
    · exact hturn
  have hreflect : range (T.tile j).polygon = halfTurn A B '' range (T.tile i).polygon := by
    rw [hv₂, hv₁, hpair, image_insert_eq, image_pair]
    have hA : halfTurn A B A = B := by rw [halfTurn_apply]; abel
    have hB : halfTurn A B B = A := by rw [halfTurn_apply]; abel
    rw [hA, hB, halfTurn_apply, htip', pair_comm]
  refine ⟨j, hji, hreflect, ?_⟩
  rw [regularGrid_three_region_eq_convexHull h j, regularGrid_three_region_eq_convexHull h i]
  change convexHull ℝ (range (T.tile j).polygon) =
    (halfTurn A B).toAffineMap '' convexHull ℝ (range (T.tile i).polygon)
  exact (congrArg (convexHull ℝ) hreflect).trans
    ((halfTurn A B).toAffineMap.image_convexHull _).symm

private theorem triangle_edge_indices (t : Tile) (hn : t.sideCount = 3)
    {a b : Fin t.sideCount} (hab : a ≠ b) :
    finRotate t.sideCount a = b ∨ finRotate t.sideCount b = a := by
  obtain ⟨n, hn', p, hd, hg, region, disk, reg, front⟩ := t
  change n = 3 at hn
  subst n
  exact (by decide : ∀ a b : Fin 3, a ≠ b → finRotate 3 a = b ∨ finRotate 3 b = a) a b hab

private def HasVertexSet (T : PlaneTiling) (S : Set Plane) : Prop :=
  ∃ i, range (T.tile i).polygon = S

private theorem hasVertexSet_halfTurn {T : PlaneTiling} (h : T.regularGrid 3) {S : Set Plane}
    (hS : HasVertexSet T S) {a b : Plane} (ha : a ∈ S) (hb : b ∈ S) (hab : a ≠ b) :
    HasVertexSet T (halfTurn a b '' S) := by
  obtain ⟨i, hi⟩ := hS
  rw [← hi] at ha hb ⊢
  obtain ⟨a', rfl⟩ := ha
  obtain ⟨b', rfl⟩ := hb
  have hne : a' ≠ b' := fun e => hab (congrArg (T.tile i).polygon e)
  rcases triangle_edge_indices (T.tile i) (regularGrid_sideCount (by decide) h i) hne with
    he | he
  · obtain ⟨j, _, hj, _⟩ := regularGrid_three_across_edge h i a'
    simp only [he] at hj
    exact ⟨j, hj⟩
  · obtain ⟨j, _, hj, _⟩ := regularGrid_three_across_edge h i b'
    simp only [he] at hj
    have hsym (x y : Plane) : (halfTurn x y : Plane → Plane) = halfTurn y x := by
      funext p
      simp only [halfTurn_apply, add_comm x y]
    exact ⟨j, (congrArg (fun f : Plane → Plane => f '' range (T.tile i).polygon)
      (hsym _ _)) ▸ hj⟩

private def translateVertices (v : Plane) (S : Set Plane) : Set Plane :=
  (fun p => v + p) '' S

@[simp] private theorem translateVertices_zero (S : Set Plane) :
    translateVertices 0 S = S := by
  simp [translateVertices]

private theorem translateVertices_add (v w : Plane) (S : Set Plane) :
    translateVertices (v + w) S = translateVertices v (translateVertices w S) := by
  simp only [translateVertices, image_image, add_assoc]

private theorem hasVertexSet_sub_of_three {T : PlaneTiling} (h : T.regularGrid 3) {S : Set Plane}
    (hS : HasVertexSet T S) {a b c : Plane} (ha : a ∈ S) (hb : b ∈ S) (hc : c ∈ S)
    (hab : a ≠ b) (hac : a ≠ c) : HasVertexSet T (translateVertices (b - c) S) := by
  let f := halfTurn a b
  have hfirst := hasVertexSet_halfTurn h hS ha hb hab
  have hsecond := hasVertexSet_halfTurn h hfirst (mem_image_of_mem f ha) (mem_image_of_mem f hc)
    (f.injective.ne hac)
  have himage : halfTurn (f a) (f c) '' (f '' S) = translateVertices (b - c) S := by
    rw [image_image, translateVertices]
    have heq (p : Plane) : halfTurn (f a) (f c) (f p) = b - c + p := by
      simp only [f, halfTurn_apply]
      abel
    simp only [heq]
  exact himage ▸ hsecond

private def vertexSetTranslationGroup (T : PlaneTiling) (S : Set Plane) : AddSubgroup Plane where
  carrier := { w | ∀ q, HasVertexSet T (translateVertices (w + q) S) ↔
    HasVertexSet T (translateVertices q S) }
  zero_mem' := by simp
  add_mem' {v w} hv hw q := by
    rw [add_assoc]
    exact (hv (w + q)).trans (hw q)
  neg_mem' {v} hv q := by
    have hh := (hv (-v + q)).symm
    simpa only [← add_assoc, add_neg_cancel, zero_add] using hh

private theorem sub_mem_vertexSetTranslationGroup {T : PlaneTiling} (h : T.regularGrid 3)
    {S : Set Plane} {a b c : Plane} (ha : a ∈ S) (hb : b ∈ S) (hc : c ∈ S)
    (hab : a ≠ b) (hac : a ≠ c) : b - c ∈ vertexSetTranslationGroup T S := by
  have hstep (q : Plane) (hq : HasVertexSet T (translateVertices q S)) :
      HasVertexSet T (translateVertices ((b - c) + q) S) := by
    have hh := hasVertexSet_sub_of_three h hq
      (mem_image_of_mem (q + ·) ha) (mem_image_of_mem (q + ·) hb) (mem_image_of_mem (q + ·) hc)
      (fun e => hab (add_left_cancel e)) (fun e => hac (add_left_cancel e))
    rw [show q + b - (q + c) = b - c by abel] at hh
    rwa [translateVertices_add]
  have hback (q : Plane) (hq : HasVertexSet T (translateVertices q S)) :
      HasVertexSet T (translateVertices ((c - b) + q) S) := by
    have hh := hasVertexSet_sub_of_three h hq
      (mem_image_of_mem (q + ·) ha) (mem_image_of_mem (q + ·) hc) (mem_image_of_mem (q + ·) hb)
      (fun e => hac (add_left_cancel e)) (fun e => hab (add_left_cancel e))
    rw [show q + c - (q + b) = c - b by abel] at hh
    rwa [translateVertices_add]
  intro q
  refine ⟨fun hq => ?_, hstep q⟩
  have hh := hback ((b - c) + q) hq
  rwa [show (c - b) + ((b - c) + q) = q by abel] at hh

private theorem triangle_coordinates {a b c : Plane} (hind : AffineIndependent ℝ ![a, b, c])
    (x : Plane) : ∃ s t : ℝ, x = a + s • (b - a) + t • (c - a) := by
  let B : AffineBasis (Fin 3) ℝ Plane :=
    ⟨![a, b, c], hind, hind.affineSpan_eq_top_iff_card_eq_finrank_add_one.mpr
      (by simp [Module.finrank_prod])⟩
  let s := B.coord 1 x
  let t := B.coord 2 x
  have hsum := B.sum_coord_apply_eq_one x
  have hrep := B.linear_combination_coord_eq_self x
  rw [Fin.sum_univ_three] at hsum hrep
  change B.coord 0 x + s + t = 1 at hsum
  change B.coord 0 x • a + s • b + t • c = x at hrep
  have ha : a = B.coord 0 x • a + (s • a + t • a) := by
    rw [← add_smul, ← add_smul, ← add_assoc, hsum, one_smul]
  have ha' : a - (s • a + t • a) = B.coord 0 x • a := sub_eq_of_eq_add ha
  refine ⟨s, t, ?_⟩
  calc
    x = B.coord 0 x • a + s • b + t • c := hrep.symm
    _ = (a - (s • a + t • a)) + s • b + t • c := by rw [ha']
    _ = a + s • (b - a) + t • (c - a) := by rw [smul_sub, smul_sub]; abel

private theorem combination_mem_triangle (a b c : Plane) (r s t : ℝ)
    (hr : 0 ≤ r) (hs : 0 ≤ s) (ht : 0 ≤ t) (h : r + s + t = 1) :
    r • a + s • b + t • c ∈ convexHull ℝ ({a, b, c} : Set Plane) := by
  refine mem_convexHull_of_exists_fintype ![r, s, t] ![a, b, c] ?_ ?_ ?_ ?_
  · intro i
    fin_cases i <;> assumption
  · rw [Fin.sum_univ_three]
    exact h
  · intro i
    fin_cases i <;> simp
  · simp [Fin.sum_univ_three]

private theorem mem_triangle_mesh {a b c : Plane} (hind : AffineIndependent ℝ ![a, b, c])
    (x : Plane) :
    ∃ m n : ℤ, let v := m • (b - a) + n • (c - a)
      x ∈ convexHull ℝ (translateVertices v {a, b, c}) ∨
      x ∈ convexHull ℝ (translateVertices v {b + c - a, b, c}) := by
  obtain ⟨s, t, hx⟩ := triangle_coordinates hind x
  let v := ⌊s⌋ • (b - a) + ⌊t⌋ • (c - a)
  let α := Int.fract s
  let β := Int.fract t
  have hα : 0 ≤ α := Int.fract_nonneg s
  have hβ : 0 ≤ β := Int.fract_nonneg t
  have hα' : α ≤ 1 := (Int.fract_lt_one s).le
  have hβ' : β ≤ 1 := (Int.fract_lt_one t).le
  have hx' : x = (v + a) + α • (b - a) + β • (c - a) := by
    conv_lhs => rw [hx]
    change a + s • (b - a) + t • (c - a) =
      (⌊s⌋ • (b - a) + ⌊t⌋ • (c - a) + a) +
        (s - (⌊s⌋ : ℝ)) • (b - a) + (t - (⌊t⌋ : ℝ)) • (c - a)
    rw [← Int.cast_smul_eq_zsmul ℝ ⌊s⌋ (b - a), ← Int.cast_smul_eq_zsmul ℝ ⌊t⌋ (c - a)]
    module
  refine ⟨⌊s⌋, ⌊t⌋, ?_⟩
  change x ∈ convexHull ℝ (translateVertices v {a, b, c}) ∨
    x ∈ convexHull ℝ (translateVertices v {b + c - a, b, c})
  simp only [translateVertices, image_insert_eq, image_singleton]
  by_cases h : α + β ≤ 1
  · left
    have hcomb : x = (1 - α - β) • (v + a) + α • (v + b) + β • (v + c) := by
      conv_lhs => rw [hx']
      module
    rw [hcomb]
    exact combination_mem_triangle (v + a) (v + b) (v + c) (1 - α - β) α β
      (by linarith) hα hβ (by ring)
  · right
    have hcomb : x = (α + β - 1) • (v + (b + c - a)) +
        (1 - β) • (v + b) + (1 - α) • (v + c) := by
      conv_lhs => rw [hx']
      module
    rw [hcomb]
    exact combination_mem_triangle (v + (b + c - a)) (v + b) (v + c) (α + β - 1) (1 - β) (1 - α)
      (by linarith) (by linarith) (by linarith) (by ring)

theorem regularGrid_three_period_lattice {T : PlaneTiling} (h : T.regularGrid 3) :
    ∃ L : AddSubgroup Plane, (∀ v ∈ L, IsPeriod T v) ∧
      ∃ R : ℝ, ∀ p : Plane, ∃ v ∈ L, dist p v ≤ R := by
  obtain ⟨i, _⟩ := mem_iUnion.mp (show (0 : Plane) ∈ ⋃ i, (T.tile i).region from
    T.covers.symm ▸ mem_univ _)
  let ia : Fin (T.tile i).sideCount := ⟨0, by have := (T.tile i).atLeastThree; omega⟩
  let ib := finRotate _ ia
  let ic := finRotate _ ib
  let a := (T.tile i).polygon ia
  let b := (T.tile i).polygon ib
  let c := (T.tile i).polygon ic
  let d := b + c - a
  let S₀ : Set Plane := {a, b, c}
  let S₁ : Set Plane := {d, b, c}
  let L := AddSubgroup.zmultiples (b - a) ⊔ AddSubgroup.zmultiples (c - a)
  have hind : AffineIndependent ℝ ![a, b, c] := by
    rw [affineIndependent_iff_not_collinear_set]
    exact (T.tile i).genuineCorners ia
  obtain ⟨hab', hca', hcb', hvers⟩ :=
    triangle_edge_data (T.tile i) (regularGrid_sideCount (by decide) h i) ia
  have hab : a ≠ b := (T.tile i).distinctCorners.ne hab'
  have hca : c ≠ a := (T.tile i).distinctCorners.ne hca'
  have hcb : c ≠ b := (T.tile i).distinctCorners.ne hcb'
  have hS₀ : HasVertexSet T S₀ := by
    refine ⟨i, ?_⟩
    change range (T.tile i).polygon = insert c {a, b} at hvers
    rw [hvers]
    ext p
    simp only [S₀, mem_insert_iff, mem_singleton_iff]
    tauto
  have hS₁ : HasVertexSet T S₁ := by
    have ht := hasVertexSet_halfTurn h hS₀
      (show b ∈ S₀ by simp [S₀]) (show c ∈ S₀ by simp [S₀]) hcb.symm
    have hturn : halfTurn b c '' S₀ = S₁ := by
      simp only [S₀, S₁, image_insert_eq, image_singleton, halfTurn_apply, d]
      rw [show b + c - b = c by abel, show b + c - c = b by abel, pair_comm]
    exact hturn ▸ ht
  have hdc : d - c = b - a := by dsimp [d]; abel
  have hdb : d - b = c - a := by dsimp [d]; abel
  have hbd : b ≠ d := fun e => hca (sub_eq_zero.mp (hdb.symm.trans (sub_eq_zero.mpr e.symm)))
  have hcd : c ≠ d := fun e => hab (sub_eq_zero.mp (hdc.symm.trans (sub_eq_zero.mpr e.symm))).symm
  have hL₀ : L ≤ vertexSetTranslationGroup T S₀ := by
    refine sup_le (AddSubgroup.zmultiples_le.mpr ?_) (AddSubgroup.zmultiples_le.mpr ?_)
    · exact sub_mem_vertexSetTranslationGroup h
        (show c ∈ S₀ by simp [S₀]) (show b ∈ S₀ by simp [S₀]) (show a ∈ S₀ by simp [S₀]) hcb hca
    · exact sub_mem_vertexSetTranslationGroup h
        (show b ∈ S₀ by simp [S₀]) (show c ∈ S₀ by simp [S₀]) (show a ∈ S₀ by simp [S₀]) hcb.symm hab.symm
  have hL₁ : L ≤ vertexSetTranslationGroup T S₁ := by
    refine sup_le (AddSubgroup.zmultiples_le.mpr ?_) (AddSubgroup.zmultiples_le.mpr ?_)
    · rw [← hdc]
      exact sub_mem_vertexSetTranslationGroup h
        (show b ∈ S₁ by simp [S₁]) (show d ∈ S₁ by simp [S₁]) (show c ∈ S₁ by simp [S₁]) hbd hcb.symm
    · rw [← hdb]
      exact sub_mem_vertexSetTranslationGroup h
        (show c ∈ S₁ by simp [S₁]) (show d ∈ S₁ by simp [S₁]) (show b ∈ S₁ by simp [S₁]) hcd hcb
  have hreal {S : Set Plane} (hS : HasVertexSet T S) (hL : L ≤ vertexSetTranslationGroup T S)
      {w : Plane} (hw : w ∈ L) : HasVertexSet T (translateVertices w S) := by
    have hp := hL hw
    change ∀ q, HasVertexSet T (translateVertices (w + q) S) ↔
      HasVertexSet T (translateVertices q S) at hp
    simpa only [add_zero, translateVertices_zero] using hp 0 |>.mpr (by simpa only [translateVertices_zero])
  have hmem (m n : ℤ) : m • (b - a) + n • (c - a) ∈ L :=
    AddSubgroup.add_mem_sup (AddSubgroup.mem_zmultiples_iff.mpr ⟨m, rfl⟩)
      (AddSubgroup.mem_zmultiples_iff.mpr ⟨n, rfl⟩)
  refine ⟨L, ?_, ‖b - a‖ + ‖c - a‖, ?_⟩
  · intro v hv j
    have hne : (_root_.interior (T.tile j).region).Nonempty := by
      rw [← closure_nonempty_iff, (T.tile j).regularRegion]
      exact tile_region_nonempty _
    obtain ⟨p, hp⟩ := hne
    obtain ⟨m, n, htri⟩ := mem_triangle_mesh hind p
    let w := m • (b - a) + n • (c - a)
    change p ∈ convexHull ℝ (translateVertices w S₀) ∨
      p ∈ convexHull ℝ (translateVertices w S₁) at htri
    have hcase : ∃ S : Set Plane, HasVertexSet T S ∧ L ≤ vertexSetTranslationGroup T S ∧
        p ∈ convexHull ℝ (translateVertices w S) := by
      rcases htri with h₀ | h₁
      · exact ⟨S₀, hS₀, hL₀, h₀⟩
      · exact ⟨S₁, hS₁, hL₁, h₁⟩
    obtain ⟨S, hS, hL, hpS⟩ := hcase
    obtain ⟨j', hj'⟩ := hreal hS hL (hmem m n)
    have hp' : p ∈ (T.tile j').region := by
      rwa [regularGrid_three_region_eq_convexHull h j', hj']
    have hjj' := tile_eq_of_mem_interior_mem hp hp'
    obtain ⟨k, hk⟩ := hreal hS hL (L.add_mem hv (hmem m n))
    refine ⟨k, ?_⟩
    rw [hjj', regularGrid_three_region_eq_convexHull h k, regularGrid_three_region_eq_convexHull h j',
      hk, hj', translateVertices_add]
    exact ((AffineEquiv.constVAdd ℝ Plane v).toAffineMap.image_convexHull _).symm
  · intro p
    obtain ⟨s, t, hp⟩ := triangle_coordinates hind (a + p)
    have hp' : p = s • (b - a) + t • (c - a) := by
      rw [add_assoc a] at hp
      exact add_left_cancel hp
    refine ⟨⌊s⌋ • (b - a) + ⌊t⌋ • (c - a), hmem _ _, ?_⟩
    have hfrac (x : ℝ) (u : Plane) : ‖Int.fract x • u‖ ≤ ‖u‖ := by
      rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg (Int.fract_nonneg x)]
      exact mul_le_of_le_one_left (norm_nonneg u) (Int.fract_lt_one x).le
    rw [dist_eq_norm, hp', ← Int.cast_smul_eq_zsmul ℝ ⌊s⌋ (b - a),
      ← Int.cast_smul_eq_zsmul ℝ ⌊t⌋ (c - a)]
    have heq : s • (b - a) + t • (c - a) -
          ((⌊s⌋ : ℝ) • (b - a) + (⌊t⌋ : ℝ) • (c - a)) =
        Int.fract s • (b - a) + Int.fract t • (c - a) := by
      unfold Int.fract
      module
    rw [heq]
    exact (norm_add_le _ _).trans (add_le_add (hfrac s _) (hfrac t _))

theorem regularGrid_three_hasMean {T : PlaneTiling} (h : T.regularGrid 3)
    (k : ℕ) (hk : 0 < k) (s : Sampling) : HasMean T s k (spatialAnswer T s k) := by
  obtain ⟨L, hper, hcov⟩ := regularGrid_three_period_lattice h
  obtain ⟨U⟩ := regularGrid_three_uniformTileBounds h
  exact hasMean_spatialAnswer_of_lattice T L hper hcov U k hk s

end MO407222
end MO407222_TriangleGrid
section MO407222_TileTopology

open Set OMA.S_mo_407222
open scoped Topology Affine

namespace MO407222

private theorem dense_compl_line {a b : Plane} (hab : a ≠ b) :
    Dense ((line[ℝ, a, b] : Set Plane)ᶜ) := by
  let L := line[ℝ, a, b]
  have hd : Module.finrank ℝ L.direction = 1 := by
    change Module.finrank ℝ (affineSpan ℝ ({a, b} : Set Plane)).direction = 1
    rw [direction_affineSpan, vectorSpan_pair, finrank_span_singleton (vsub_ne_zero.mpr hab)]
  have hi : _root_.interior (L : Set Plane) = ∅ := by
    rw [← not_nonempty_iff_eq_empty]
    intro h
    have htop : L = ⊤ := by
      have hle : affineSpan ℝ (_root_.interior (L : Set Plane)) ≤ L :=
        affineSpan_le.mpr interior_subset
      rw [isOpen_interior.affineSpan_eq_top h, top_le_iff] at hle
      exact hle
    rw [htop, AffineSubspace.direction_top, finrank_top, Module.finrank_prod] at hd
    norm_num at hd
  intro x
  change x ∈ closure (L : Set Plane)ᶜ
  rw [closure_compl, hi, compl_empty]
  exact mem_univ _

private theorem segment_avoids_puncture {p x z : Plane} (hx : x ≠ p)
    (hz : z ∉ line[ℝ, p, x]) : p ∉ segment ℝ x z := by
  intro hp
  rw [segment_eq_image_lineMap] at hp
  obtain ⟨t, _, rfl⟩ := hp
  have hline : line[ℝ, AffineMap.lineMap x z t, x] = line[ℝ, x, z] :=
    affineSpan_pair_eq_of_mem_of_mem_of_ne (AffineMap.lineMap_mem_affineSpan_pair _ _ _)
      (left_mem_affineSpan_pair ℝ _ _) hx.symm
  rw [hline] at hz
  exact hz (right_mem_affineSpan_pair ℝ _ _)

theorem isPathConnected_punctured_convex {K : Set Plane} (hK : Convex ℝ K)
    (hint : (_root_.interior K).Nonempty) (p : Plane) :
    IsPathConnected (K \ {p}) := by
  obtain ⟨x, hxne, hxint⟩ := (dense_compl_singleton p).exists_mem_open isOpen_interior hint
  refine ⟨x, ⟨interior_subset hxint, hxne⟩, ?_⟩
  intro y hy
  have hx : x ≠ p := hxne
  have hy' : y ≠ p := hy.2
  have hopen : IsOpen ((line[ℝ, p, y] : Set Plane)ᶜ) :=
    (line[ℝ, p, y]).closed_of_finiteDimensional.isOpen_compl
  have hdense : Dense ((line[ℝ, p, x] : Set Plane)ᶜ ∩ (line[ℝ, p, y] : Set Plane)ᶜ) :=
    (dense_compl_line hx.symm).inter_of_isOpen_right (dense_compl_line hy'.symm) hopen
  obtain ⟨z, ⟨hzx, hzy⟩, hz⟩ := hdense.exists_mem_open isOpen_interior hint
  have hseg (a : Plane) (ha : a ∈ K) (hne : a ≠ p) (h : z ∉ line[ℝ, p, a]) :
      JoinedIn (K \ {p}) a z := by
    apply JoinedIn.of_segment_subset
    intro w hw
    refine ⟨hK.segment_subset ha (interior_subset hz) hw, ?_⟩
    rintro (rfl : w = p)
    exact segment_avoids_puncture hne h hw
  exact (hseg x (interior_subset hxint) hx hzx).trans (hseg y hy.1 hy' hzy).symm

theorem exists_disk_nhds_pathConnected_puncture {K : Set Plane}
    (disk : Nonempty (K ≃ₜ ↥(windowBox 1))) (p : K)
    {V : Set K} (hV : V ∈ 𝓝 p) :
    ∃ U ∈ 𝓝 p, U ⊆ V ∧ IsPathConnected (U \ {p}) := by
  obtain ⟨e⟩ := disk
  have hW : e.symm ⁻¹' V ∈ 𝓝 (e p) :=
    e.symm.continuous.continuousAt.preimage_mem_nhds (by simpa using hV)
  obtain ⟨W, hW', hsub⟩ := (mem_nhds_subtype _ _ _).mp hW
  obtain ⟨r, hr, hrW⟩ := Metric.mem_nhds_iff.mp hW'
  let B := Metric.ball (↑(e p) : Plane) r
  let D : Set Plane := windowBox 1
  let U₀ : Set D := Subtype.val ⁻¹' B
  have hU₀ : U₀ ∈ 𝓝 (e p) :=
    (mem_nhds_subtype _ _ _).mpr ⟨B, Metric.ball_mem_nhds _ hr, Subset.rfl⟩
  have hUV : U₀ ⊆ e.symm ⁻¹' V := (preimage_mono hrW).trans hsub
  have hreg : closure (_root_.interior D) = D := by
    rw [HexTile.windowBox_convex.closure_interior_eq_closure_of_nonempty_interior
      HexTile.windowBox_interior_nonempty]
    exact isClosed_Icc.closure_eq
  have hpD : (↑(e p) : Plane) ∈ closure (_root_.interior D) := by
    rw [hreg]
    exact (e p).property
  have hI : (_root_.interior (B ∩ D)).Nonempty := by
    rw [interior_inter, Metric.isOpen_ball.interior_eq]
    exact (mem_closure_iff_nhds.mp hpD) B (Metric.ball_mem_nhds _ hr)
  have hB := isPathConnected_punctured_convex
    ((convex_ball _ _).inter HexTile.windowBox_convex) hI (↑(e p) : Plane)
  have hconn : IsPathConnected (U₀ \ {e p}) := by
    rw [Topology.IsInducing.subtypeVal.isPathConnected_iff]
    have himage : (Subtype.val : D → Plane) '' (U₀ \ {e p}) = (B ∩ D) \ {↑(e p)} := by
      ext x
      constructor
      · rintro ⟨y, hy, rfl⟩
        exact ⟨⟨hy.1, y.property⟩, fun he => hy.2 (Subtype.ext he)⟩
      · rintro ⟨⟨hxB, hxD⟩, hne⟩
        exact ⟨⟨x, hxD⟩, ⟨hxB, fun he => hne (congrArg Subtype.val he)⟩, rfl⟩
    rwa [himage]
  let U := e ⁻¹' U₀
  refine ⟨U, e.continuous.continuousAt.preimage_mem_nhds hU₀, ?_, ?_⟩
  · intro x hx
    simpa only [mem_preimage, Homeomorph.symm_apply_apply] using hUV hx
  · have hpuncture : U \ {p} = e ⁻¹' (U₀ \ {e p}) := by
      rw [preimage_sdiff, show e ⁻¹' ({e p} : Set D) = {p} by ext x; simp]
    exact hpuncture.symm ▸ e.isPathConnected_preimage.mpr hconn

theorem disk_punctured_nhds_cannot_split {K : Set Plane}
    (disk : Nonempty (K ≃ₜ ↥(windowBox 1))) (p : K) {V A B : Set Plane}
    (hV : V ∈ 𝓝 (p : Plane)) (hA : IsOpen A) (hB : IsOpen B) (hAB : Disjoint A B)
    (hpA : (p : Plane) ∈ closure (K ∩ A))
    (hpB : (p : Plane) ∈ closure (K ∩ B))
    (hcover : (K ∩ V) \ {(p : Plane)} ⊆ A ∪ B) : False := by
  obtain ⟨U, hU, hUV, hconn⟩ := exists_disk_nhds_pathConnected_puncture disk p
    (continuous_subtype_val.continuousAt.preimage_mem_nhds hV)
  obtain ⟨W, hW, hWU⟩ := (mem_nhds_subtype _ _ _).mp hU
  have hnotA : (p : Plane) ∉ A := by
    intro hp
    obtain ⟨x, hx⟩ := mem_closure_iff_nhds.mp hpB A (hA.mem_nhds hp)
    exact disjoint_left.mp hAB hx.1 hx.2.2
  have hnotB : (p : Plane) ∉ B := by
    intro hp
    obtain ⟨x, hx⟩ := mem_closure_iff_nhds.mp hpA B (hB.mem_nhds hp)
    exact disjoint_left.mp hAB hx.2.2 hx.1
  have hmeet (C : Set Plane) (hpC : (p : Plane) ∈ closure (K ∩ C))
      (hnotC : (p : Plane) ∉ C) :
      ((U \ {p}) ∩ (Subtype.val ⁻¹' C : Set K)).Nonempty := by
    obtain ⟨x, hxW, hxR, hxC⟩ := mem_closure_iff_nhds.mp hpC W hW
    refine ⟨⟨x, hxR⟩, ⟨hWU hxW, ?_⟩, hxC⟩
    intro he
    have hx := congrArg Subtype.val (mem_singleton_iff.mp he)
    exact hnotC (hx ▸ hxC)
  have hsub : U \ {p} ⊆ (Subtype.val ⁻¹' A : Set K) ∪ Subtype.val ⁻¹' B := by
    rintro x ⟨hx, hxp⟩
    exact hcover ⟨⟨x.property, hUV hx⟩, fun he => hxp (Subtype.ext he)⟩
  obtain ⟨x, _, hxA, hxB⟩ := hconn.isConnected.isPreconnected _ _
    (hA.preimage continuous_subtype_val) (hB.preimage continuous_subtype_val)
    hsub (hmeet A hpA hnotA) (hmeet B hpB hnotB)
  exact disjoint_left.mp hAB hxA hxB

theorem exists_tile_nhds_pathConnected_puncture (t : Tile) (p : t.region)
    {V : Set t.region} (hV : V ∈ 𝓝 p) :
    ∃ U ∈ 𝓝 p, U ⊆ V ∧ IsPathConnected (U \ {p}) :=
  exists_disk_nhds_pathConnected_puncture t.closedDisk p hV

theorem tile_punctured_nhds_cannot_split (t : Tile) (p : t.region) {V A B : Set Plane}
    (hV : V ∈ 𝓝 (p : Plane)) (hA : IsOpen A) (hB : IsOpen B) (hAB : Disjoint A B)
    (hpA : (p : Plane) ∈ closure (t.region ∩ A))
    (hpB : (p : Plane) ∈ closure (t.region ∩ B))
    (hcover : (t.region ∩ V) \ {(p : Plane)} ⊆ A ∪ B) : False :=
  disk_punctured_nhds_cannot_split t.closedDisk p hV hA hB hAB hpA hpB hcover

theorem chamber_inside_or_outside {K C : Set Plane} (hK : IsClosed K)
    (hC : IsPreconnected C) (havoid : Disjoint C (frontier K)) :
    C ⊆ K ∨ Disjoint C K := by
  by_cases hin : (C ∩ K).Nonempty
  · left
    intro x hx
    by_contra hxK
    have hinterior (y : Plane) (hy : y ∈ C) (hyK : y ∈ K) : y ∈ _root_.interior K :=
      mem_interior_of_mem_of_not_frontier hyK (fun hyf => disjoint_left.mp havoid hy hyf)
    have hcover : C ⊆ _root_.interior K ∪ Kᶜ := by
      intro y hy
      by_cases hyK : y ∈ K
      · exact Or.inl (hinterior y hy hyK)
      · exact Or.inr hyK
    obtain ⟨y, hyC, hyK⟩ := hin
    obtain ⟨z, _, hzI, hzC⟩ := hC _ _ isOpen_interior hK.isOpen_compl hcover
      ⟨y, hyC, hinterior y hyC hyK⟩ ⟨x, hx, hxK⟩
    exact hzC (interior_subset hzI)
  · exact Or.inr (disjoint_iff_inter_eq_empty.mpr (not_nonempty_iff_eq_empty.mp hin))

theorem adjacent_chambers_opposite {K A B V : Set Plane} (hK : IsClosed K)
    (hreg : closure (_root_.interior K) = K)
    (hA : IsPreconnected A) (hB : IsPreconnected B)
    (hAf : Disjoint A (frontier K)) (hBf : Disjoint B (frontier K))
    (hV : IsOpen V) (hVf : (V ∩ frontier K).Nonempty)
    (hcover : V \ frontier K ⊆ A ∪ B) :
    (A ⊆ K ∧ Disjoint B K) ∨ (Disjoint A K ∧ B ⊆ K) := by
  obtain ⟨x, hxV, hxf⟩ := hVf
  rw [frontier_eq_closure_inter_closure] at hxf
  have hxI : x ∈ closure (_root_.interior K) := by
    rw [hreg, ← hK.closure_eq]
    exact hxf.1
  obtain ⟨a, haV, haK⟩ := mem_closure_iff_nhds.mp hxI V (hV.mem_nhds hxV)
  obtain ⟨b, hbV, hbK⟩ := mem_closure_iff_nhds.mp hxf.2 V (hV.mem_nhds hxV)
  have ha : a ∈ A ∪ B := hcover ⟨haV, fun haf =>
    disjoint_left.mp (frontier_disjoint_interior K) haf haK⟩
  have hfK : frontier K ⊆ K := by
    simpa only [hK.closure_eq] using (frontier_subset_closure : frontier K ⊆ closure K)
  have hb : b ∈ A ∪ B := hcover ⟨hbV, fun hbf => hbK (hfK hbf)⟩
  rcases chamber_inside_or_outside hK hA hAf with hAi | hAo
  · rcases chamber_inside_or_outside hK hB hBf with hBi | hBo
    · exact (hbK (hb.elim (fun h => hAi h) (fun h => hBi h))).elim
    · exact Or.inl ⟨hAi, hBo⟩
  · rcases chamber_inside_or_outside hK hB hBf with hBi | hBo
    · exact Or.inr ⟨hAo, hBi⟩
    · have hai := interior_subset haK
      exact (ha.elim (fun h => disjoint_left.mp hAo h hai)
        (fun h => disjoint_left.mp hBo h hai)).elim

end MO407222
end MO407222_TileTopology
section MO407222_Crossing

open Set OMA.S_mo_407222
open scoped Topology

namespace MO407222

private def quadrant (r a b : ℝ) : Set Plane :=
  Metric.ball 0 r ∩ {p | 0 < a * p.1} ∩ {p | 0 < b * p.2}

private theorem mem_ball_zero {p : Plane} {r : ℝ} :
    p ∈ Metric.ball 0 r ↔ |p.1| < r ∧ |p.2| < r := by
  rw [Metric.mem_ball, dist_zero_right, Prod.norm_def, max_lt_iff, Real.norm_eq_abs, Real.norm_eq_abs]

private theorem quadrant_convex (r a b : ℝ) : Convex ℝ (quadrant r a b) :=
  ((convex_ball _ _).inter
    ((convex_Ioi (0 : ℝ)).linear_preimage (a • LinearMap.fst ℝ ℝ ℝ))).inter
    ((convex_Ioi (0 : ℝ)).linear_preimage (b • LinearMap.snd ℝ ℝ ℝ))

private theorem nonempty_quadrant {r a b : ℝ} (hr : 0 < r) (ha : |a| = 1) (hb : |b| = 1) :
    (quadrant r a b).Nonempty := by
  have ha' : a * a = 1 := by nlinarith [sq_abs a]
  have hb' : b * b = 1 := by nlinarith [sq_abs b]
  refine ⟨(a * (r / 2), b * (r / 2)), ⟨?_, ?_⟩, ?_⟩
  · rw [mem_ball_zero]
    change |a * (r / 2)| < r ∧ |b * (r / 2)| < r
    simp only [abs_mul, ha, hb, one_mul, abs_of_pos (show 0 < r / 2 by positivity)]
    exact ⟨by linarith, by linarith⟩
  · change 0 < a * (a * (r / 2))
    rw [← mul_assoc, ha', one_mul]
    positivity
  · change 0 < b * (b * (r / 2))
    rw [← mul_assoc, hb', one_mul]
    positivity

private theorem quadrant_avoids_axes {K : Set Plane} {r a b : ℝ}
    (haxes : ∀ p ∈ Metric.ball (0 : Plane) r, p ∈ frontier K ↔ p.1 = 0 ∨ p.2 = 0) :
    Disjoint (quadrant r a b) (frontier K) := by
  rw [disjoint_left]
  rintro p ⟨⟨hp, hpx⟩, hpy⟩ hpf
  change 0 < a * p.1 at hpx
  change 0 < b * p.2 at hpy
  rcases (haxes p hp).mp hpf with hx | hy
  · simp [hx] at hpx
  · simp [hy] at hpy

private theorem horizontal_ray_chambers {K : Set Plane} {r a : ℝ} (hr : 0 < r)
    (ha : |a| = 1) (hK : IsClosed K) (hreg : closure (_root_.interior K) = K)
    (haxes : ∀ p ∈ Metric.ball (0 : Plane) r, p ∈ frontier K ↔ p.1 = 0 ∨ p.2 = 0) :
    (quadrant r a 1 ⊆ K ∧ Disjoint (quadrant r a (-1)) K) ∨
      (Disjoint (quadrant r a 1) K ∧ quadrant r a (-1) ⊆ K) := by
  let V : Set Plane := Metric.ball 0 r ∩ {p | 0 < a * p.1}
  have hV : IsOpen V := Metric.isOpen_ball.inter
    (isOpen_lt continuous_const (continuous_const.mul continuous_fst))
  have hav : a * a = 1 := by nlinarith [sq_abs a]
  have hpoint : ((a * (r / 2), 0) : Plane) ∈ Metric.ball 0 r := by
    rw [mem_ball_zero]
    change |a * (r / 2)| < r ∧ |(0 : ℝ)| < r
    rw [abs_mul, ha, one_mul, abs_zero, abs_of_pos (by positivity)]
    exact ⟨by linarith, hr⟩
  have hVf : (V ∩ frontier K).Nonempty := by
    refine ⟨(a * (r / 2), 0), ⟨hpoint, ?_⟩, (haxes _ hpoint).mpr (Or.inr rfl)⟩
    change 0 < a * (a * (r / 2))
    rw [← mul_assoc, hav, one_mul]
    positivity
  apply adjacent_chambers_opposite hK hreg (quadrant_convex _ _ _).isPreconnected
    (quadrant_convex _ _ _).isPreconnected (quadrant_avoids_axes haxes)
    (quadrant_avoids_axes haxes) hV hVf
  rintro p ⟨hp, hpf⟩
  have hne : p.2 ≠ 0 := fun h => hpf ((haxes p hp.1).mpr (Or.inr h))
  rcases lt_or_gt_of_ne hne with hn | hn
  · exact Or.inr ⟨hp, by change 0 < (-1 : ℝ) * p.2; linarith⟩
  · exact Or.inl ⟨hp, by change 0 < (1 : ℝ) * p.2; linarith⟩

private theorem vertical_ray_chambers {K : Set Plane} {r b : ℝ} (hr : 0 < r)
    (hb : |b| = 1) (hK : IsClosed K) (hreg : closure (_root_.interior K) = K)
    (haxes : ∀ p ∈ Metric.ball (0 : Plane) r, p ∈ frontier K ↔ p.1 = 0 ∨ p.2 = 0) :
    (quadrant r 1 b ⊆ K ∧ Disjoint (quadrant r (-1) b) K) ∨
      (Disjoint (quadrant r 1 b) K ∧ quadrant r (-1) b ⊆ K) := by
  let V : Set Plane := Metric.ball 0 r ∩ {p | 0 < b * p.2}
  have hV : IsOpen V := Metric.isOpen_ball.inter
    (isOpen_lt continuous_const (continuous_const.mul continuous_snd))
  have hbv : b * b = 1 := by nlinarith [sq_abs b]
  have hpoint : ((0, b * (r / 2)) : Plane) ∈ Metric.ball 0 r := by
    rw [mem_ball_zero]
    change |(0 : ℝ)| < r ∧ |b * (r / 2)| < r
    rw [abs_mul, hb, one_mul, abs_zero, abs_of_pos (by positivity)]
    exact ⟨hr, by linarith⟩
  have hVf : (V ∩ frontier K).Nonempty := by
    refine ⟨(0, b * (r / 2)), ⟨hpoint, ?_⟩, (haxes _ hpoint).mpr (Or.inl rfl)⟩
    change 0 < b * (b * (r / 2))
    rw [← mul_assoc, hbv, one_mul]
    positivity
  apply adjacent_chambers_opposite hK hreg (quadrant_convex _ _ _).isPreconnected
    (quadrant_convex _ _ _).isPreconnected (quadrant_avoids_axes haxes)
    (quadrant_avoids_axes haxes) hV hVf
  rintro p ⟨hp, hpf⟩
  have hne : p.1 ≠ 0 := fun h => hpf ((haxes p hp.1).mpr (Or.inl h))
  rcases lt_or_gt_of_ne hne with hn | hn
  · exact Or.inr ⟨⟨hp.1, by change 0 < (-1 : ℝ) * p.1; linarith⟩, hp.2⟩
  · exact Or.inl ⟨⟨hp.1, by change 0 < (1 : ℝ) * p.1; linarith⟩, hp.2⟩

private theorem quadrant_accumulates {r a b : ℝ} (hr : 0 < r) (ha : |a| = 1) (hb : |b| = 1) :
    (0 : Plane) ∈ closure (quadrant r a b) := by
  rw [Metric.mem_closure_iff]
  intro ε hε
  obtain ⟨p, ⟨⟨hp, hx⟩, hy⟩⟩ := nonempty_quadrant (lt_min hr hε) ha hb
  rw [Metric.mem_ball, lt_min_iff] at hp
  exact ⟨p, ⟨⟨hp.1, hx⟩, hy⟩, by simpa only [dist_comm] using hp.2⟩

private theorem split_of_opposite_quadrants {K : Set Plane} {r b : ℝ} (hr : 0 < r)
    (disk : Nonempty (K ≃ₜ ↥(windowBox 1))) (hb : |b| = 1) (h0 : (0 : Plane) ∈ K)
    (hin : quadrant r 1 b ⊆ K) (hin' : quadrant r (-1) (-b) ⊆ K)
    (hout : Disjoint (quadrant r 1 (-b)) K) (hout' : Disjoint (quadrant r (-1) b) K) : False := by
  let A : Set Plane := {p | 0 < p.1 + b * p.2}
  let B : Set Plane := {p | p.1 + b * p.2 < 0}
  have hA : IsOpen A := isOpen_lt continuous_const (continuous_fst.add (continuous_const.mul continuous_snd))
  have hB : IsOpen B := isOpen_lt (continuous_fst.add (continuous_const.mul continuous_snd)) continuous_const
  have hAB : Disjoint A B := by
    rw [disjoint_left]
    intro p hp hq
    exact lt_asymm (show 0 < p.1 + b * p.2 from hp) hq
  have hQA : quadrant r 1 b ⊆ K ∩ A := by
    rintro p hp
    refine ⟨hin hp, ?_⟩
    obtain ⟨⟨_, hx⟩, hy⟩ := hp
    change 0 < (1 : ℝ) * p.1 at hx
    change 0 < b * p.2 at hy
    change 0 < p.1 + b * p.2
    linarith
  have hQB : quadrant r (-1) (-b) ⊆ K ∩ B := by
    rintro p hp
    refine ⟨hin' hp, ?_⟩
    obtain ⟨⟨_, hx⟩, hy⟩ := hp
    change 0 < (-1 : ℝ) * p.1 at hx
    change 0 < -b * p.2 at hy
    change p.1 + b * p.2 < 0
    rw [neg_mul] at hy
    linarith
  have hnegb : |-b| = 1 := by rwa [abs_neg]
  have haccA := closure_mono hQA (quadrant_accumulates hr (by norm_num) hb)
  have haccB := closure_mono hQB (quadrant_accumulates hr (by norm_num) hnegb)
  apply disk_punctured_nhds_cannot_split disk ⟨0, h0⟩ (Metric.ball_mem_nhds _ hr)
    hA hB hAB haccA haccB
  rintro p ⟨⟨hpK, hpV⟩, hp₀⟩
  by_contra h
  have hline : p.1 + b * p.2 = 0 := by
    change ¬ (0 < p.1 + b * p.2 ∨ p.1 + b * p.2 < 0) at h
    exact le_antisymm (le_of_not_gt (fun h' => h (Or.inl h'))) (le_of_not_gt (fun h' => h (Or.inr h')))
  have hpx : p.1 ≠ 0 := by
    intro hx
    have hb₀ : b ≠ 0 := by intro h'; simp [h'] at hb
    have hpy : p.2 = 0 := (mul_eq_zero.mp (by linarith : b * p.2 = 0)).resolve_left hb₀
    exact hp₀ (Prod.ext hx hpy)
  rcases lt_or_gt_of_ne hpx with hx | hx
  · apply disjoint_left.mp hout' _ hpK
    refine ⟨⟨hpV, ?_⟩, ?_⟩
    · change 0 < (-1 : ℝ) * p.1
      linarith
    · change 0 < b * p.2
      linarith
  · apply disjoint_left.mp hout _ hpK
    refine ⟨⟨hpV, ?_⟩, ?_⟩
    · change 0 < (1 : ℝ) * p.1
      linarith
    · change 0 < -b * p.2
      rw [neg_mul]
      linarith

theorem disk_frontier_not_axes {K : Set Plane} (disk : Nonempty (K ≃ₜ ↥(windowBox 1)))
    (hreg : closure (_root_.interior K) = K) {r : ℝ} (hr : 0 < r)
    (haxes : ∀ p ∈ Metric.ball (0 : Plane) r, p ∈ frontier K ↔ p.1 = 0 ∨ p.2 = 0) :
    False := by
  have hK : IsClosed K := hreg ▸ isClosed_closure
  have h0 : (0 : Plane) ∈ K := by
    rw [← hK.closure_eq]
    exact frontier_subset_closure ((haxes 0 (Metric.mem_ball_self hr)).mpr (Or.inl rfl))
  have right := horizontal_ray_chambers hr (by norm_num : |(1 : ℝ)| = 1) hK hreg haxes
  have left := horizontal_ray_chambers hr (by norm_num : |(-1 : ℝ)| = 1) hK hreg haxes
  have top := vertical_ray_chambers hr (by norm_num : |(1 : ℝ)| = 1) hK hreg haxes
  have incompatible {a b : ℝ} (ha : |a| = 1) (hb : |b| = 1) :
      ¬ (quadrant r a b ⊆ K ∧ Disjoint (quadrant r a b) K) := by
    rintro ⟨hsub, hdis⟩
    obtain ⟨p, hp⟩ := nonempty_quadrant hr ha hb
    exact disjoint_left.mp hdis hp (hsub hp)
  have hNE := incompatible (by norm_num : |(1 : ℝ)| = 1) (by norm_num : |(1 : ℝ)| = 1)
  have hNW := incompatible (by norm_num : |(-1 : ℝ)| = 1) (by norm_num : |(1 : ℝ)| = 1)
  have hcases :
      (quadrant r 1 1 ⊆ K ∧ quadrant r (-1) (-1) ⊆ K ∧
        Disjoint (quadrant r 1 (-1)) K ∧ Disjoint (quadrant r (-1) 1) K) ∨
      (quadrant r 1 (-1) ⊆ K ∧ quadrant r (-1) 1 ⊆ K ∧
        Disjoint (quadrant r 1 1) K ∧ Disjoint (quadrant r (-1) (-1)) K) := by tauto
  rcases hcases with ⟨h₁, h₂, h₃, h₄⟩ | ⟨h₁, h₂, h₃, h₄⟩
  · exact split_of_opposite_quadrants hr disk (by norm_num) h0 h₁ h₂ h₃ h₄
  · apply split_of_opposite_quadrants (b := -1) hr disk (by norm_num) h0 h₁ _ _ h₄
    · simpa only [neg_neg] using h₂
    · simpa only [neg_neg] using h₃

theorem disk_frontier_not_axes_in_chart {K : Set Plane} (disk : Nonempty (K ≃ₜ ↥(windowBox 1)))
    (hreg : closure (_root_.interior K) = K) (F : Plane ≃ᵃ[ℝ] Plane) {r : ℝ} (hr : 0 < r)
    (haxes : ∀ p ∈ Metric.ball (0 : Plane) r, F p ∈ frontier K ↔ p.1 = 0 ∨ p.2 = 0) : False := by
  let e := F.toContinuousAffineEquiv.toHomeomorph
  let P := e.symm '' K
  obtain ⟨D⟩ := disk
  have hd : Nonempty (P ≃ₜ ↥(windowBox 1)) := ⟨(e.symm.image K).symm.trans D⟩
  have hgreg : closure (_root_.interior P) = P := by
    rw [← e.symm.image_interior, ← e.symm.image_closure, hreg]
  apply disk_frontier_not_axes hd hgreg hr
  intro p hp
  rw [← e.symm.image_frontier, e.symm.image_eq_preimage_symm]
  exact haxes p hp

def planeDet (u v : Plane) : ℝ := u.1 * v.2 - u.2 * v.1

noncomputable def directionsEquiv (u v : Plane) (h : planeDet u v ≠ 0) :
    Plane ≃ₗ[ℝ] Plane where
  toFun z := z.1 • u + z.2 • v
  invFun w := (planeDet w v / planeDet u v, planeDet u w / planeDet u v)
  left_inv z := by
    apply Prod.ext
    · change planeDet (z.1 • u + z.2 • v) v / planeDet u v = z.1
      apply (div_eq_iff h).2
      simp only [planeDet, Prod.fst_add, Prod.snd_add, Prod.smul_fst, Prod.smul_snd, smul_eq_mul]
      ring
    · change planeDet u (z.1 • u + z.2 • v) / planeDet u v = z.2
      apply (div_eq_iff h).2
      simp only [planeDet, Prod.fst_add, Prod.snd_add, Prod.smul_fst, Prod.smul_snd, smul_eq_mul]
      ring
  right_inv z := by
    have hcoord (a b c : ℝ) (he : planeDet z v * a + planeDet u z * b = c * planeDet u v) :
        (planeDet z v / planeDet u v) * a + (planeDet u z / planeDet u v) * b = c := by
      calc
        _ = (planeDet z v * a + planeDet u z * b) / planeDet u v := by ring
        _ = c := (div_eq_iff h).2 he
    exact Prod.ext (hcoord u.1 v.1 z.1 (by unfold planeDet; ring))
      (hcoord u.2 v.2 z.2 (by unfold planeDet; ring))
  map_add' x y := by
    apply Prod.ext <;>
      simp only [Prod.fst_add, Prod.snd_add, Prod.smul_fst, Prod.smul_snd, smul_eq_mul] <;> ring
  map_smul' a x := by
    apply Prod.ext <;>
      simp only [Prod.fst_add, Prod.snd_add, Prod.smul_fst, Prod.smul_snd, smul_eq_mul,
        RingHom.id_apply] <;> ring

theorem disk_frontier_not_transverse_lines {K : Set Plane}
    (disk : Nonempty (K ≃ₜ ↥(windowBox 1))) (hreg : closure (_root_.interior K) = K)
    (p u v : Plane) (hdet : planeDet u v ≠ 0) {δ : ℝ} (hδ : 0 < δ)
    (hfront : ∀ q ∈ Metric.ball p δ, q ∈ frontier K ↔
      q ∈ range (fun t : ℝ => p + t • u) ∪ range (fun t : ℝ => p + t • v)) : False := by
  let F := (directionsEquiv u v hdet).toAffineEquiv.trans (AffineEquiv.constVAdd ℝ Plane p)
  have hF (q : Plane) : F q = p + (q.1 • u + q.2 • v) := rfl
  have hF₀ : F 0 = p := by rw [hF]; simp
  have hN : F ⁻¹' Metric.ball p δ ∈ 𝓝 (0 : Plane) := by
    apply F.continuous_of_finiteDimensional.continuousAt.preimage_mem_nhds
    rw [hF₀]
    exact Metric.ball_mem_nhds _ hδ
  obtain ⟨r, hr, hrF⟩ := Metric.mem_nhds_iff.mp hN
  apply disk_frontier_not_axes_in_chart disk hreg F hr
  intro q hq
  have hloc : F q ∈ Metric.ball p δ := hrF hq
  rw [hfront _ hloc]
  constructor
  · rintro (⟨t, ht⟩ | ⟨t, ht⟩)
    · have he : F ((t, 0) : Plane) = F q := by rw [hF]; simpa only [zero_smul, add_zero] using ht
      exact Or.inr (congrArg Prod.snd (F.injective he)).symm
    · have he : F ((0, t) : Plane) = F q := by rw [hF]; simpa only [zero_smul, zero_add] using ht
      exact Or.inl (congrArg Prod.fst (F.injective he)).symm
  · rintro (hx | hy)
    · exact Or.inr ⟨q.2, by rw [hF, hx, zero_smul, zero_add]⟩
    · exact Or.inl ⟨q.1, by rw [hF, hy, zero_smul, add_zero]⟩

theorem segment_agrees_with_line_near_interior {a b p : Plane} (hab : a ≠ b)
    (hp : p ∈ openSegment ℝ a b) :
    ∃ δ > 0, ∀ q ∈ Metric.ball p δ,
      q ∈ segment ℝ a b ↔ q ∈ range (fun s : ℝ => p + s • (b - a)) := by
  rw [openSegment_eq_image_lineMap] at hp
  obtain ⟨t, ht, rfl⟩ := hp
  have hnorm : 0 < ‖b - a‖ := norm_pos_iff.mpr (sub_ne_zero.mpr hab.symm)
  have hline (s : ℝ) : AffineMap.lineMap a b (t + s) =
      AffineMap.lineMap a b t + s • (b - a) := by
    simp only [AffineMap.lineMap_apply_module', add_smul]
    abel
  refine ⟨min t (1 - t) * ‖b - a‖, mul_pos (lt_min ht.1 (sub_pos.mpr ht.2)) hnorm, ?_⟩
  intro q hq
  rw [segment_eq_image_lineMap]
  constructor
  · rintro ⟨s, _, rfl⟩
    refine ⟨s - t, ?_⟩
    change AffineMap.lineMap a b t + (s - t) • (b - a) = AffineMap.lineMap a b s
    rw [← hline, show t + (s - t) = s by ring]
  · rintro ⟨s, rfl⟩
    rw [Metric.mem_ball, dist_eq_norm, add_sub_cancel_left, norm_smul, Real.norm_eq_abs] at hq
    have hs := (abs_lt.mp ((mul_lt_mul_iff_left₀ hnorm).mp hq))
    refine ⟨t + s, ⟨?_, ?_⟩, hline s⟩
    · exact le_of_lt (by linarith [min_le_left t (1 - t), hs.1])
    · exact le_of_lt (by linarith [min_le_right t (1 - t), hs.2])

theorem planar_segment_isClosed (a b : Plane) : IsClosed (segment ℝ a b) := by
  rw [segment_eq_image_lineMap]
  have hc := (AffineMap.lineMap a b : ℝ →ᵃ[ℝ] Plane).continuous_of_finiteDimensional
  exact (isCompact_Icc.image hc).isClosed

theorem disk_frontier_not_isolated_crossing {K : Set Plane} {ι : Type*} [Finite ι]
    (disk : Nonempty (K ≃ₜ ↥(windowBox 1))) (hreg : closure (_root_.interior K) = K)
    (a b : ι → Plane) (hfront : frontier K = ⋃ k, segment ℝ (a k) (b k))
    (i j : ι) (p : Plane)
    (hi : p ∈ openSegment ℝ (a i) (b i)) (hj : p ∈ openSegment ℝ (a j) (b j))
    (hdet : planeDet (b i - a i) (b j - a j) ≠ 0)
    (honly : ∀ k, p ∈ segment ℝ (a k) (b k) → k = i ∨ k = j) : False := by
  have hi' : a i ≠ b i := by
    intro h
    apply hdet
    simp [h, planeDet]
  have hj' : a j ≠ b j := by
    intro h
    apply hdet
    simp [h, planeDet]
  obtain ⟨r, hr, hlinei⟩ := segment_agrees_with_line_near_interior hi' hi
  obtain ⟨s, hs, hlinej⟩ := segment_agrees_with_line_near_interior hj' hj
  let E := ⋃ k : {k // k ≠ i ∧ k ≠ j}, segment ℝ (a k) (b k)
  have hclosed : IsClosed E := by
    apply isClosed_iUnion_of_finite
    intro k
    exact planar_segment_isClosed _ _
  have hpE : p ∉ E := by
    intro hp
    obtain ⟨k, hk⟩ := mem_iUnion.mp hp
    exact (honly k hk).elim k.property.1 k.property.2
  have hN : (Metric.ball p r ∩ Metric.ball p s) ∩ Eᶜ ∈ 𝓝 p :=
    Filter.inter_mem (Filter.inter_mem (Metric.ball_mem_nhds _ hr) (Metric.ball_mem_nhds _ hs))
      (hclosed.isOpen_compl.mem_nhds hpE)
  obtain ⟨δ, hδ, hδN⟩ := Metric.mem_nhds_iff.mp hN
  apply disk_frontier_not_transverse_lines disk hreg p _ _ hdet hδ
  intro q hq
  obtain ⟨⟨hqr, hqs⟩, hqE⟩ := hδN hq
  rw [hfront, mem_union, ← hlinei q hqr, ← hlinej q hqs]
  constructor
  · intro h
    obtain ⟨k, hk⟩ := mem_iUnion.mp h
    by_cases hki : k = i
    · exact Or.inl (hki ▸ hk)
    by_cases hkj : k = j
    · exact Or.inr (hkj ▸ hk)
    exact (hqE (mem_iUnion.mpr ⟨⟨k, hki, hkj⟩, hk⟩)).elim
  · rintro (hi | hj)
    · exact mem_iUnion.mpr ⟨i, hi⟩
    · exact mem_iUnion.mpr ⟨j, hj⟩

end MO407222
end MO407222_Crossing
section MO407222_TripleCrossing

open Set OMA.S_mo_407222
open scoped Topology

namespace MO407222

private def xCoord : Plane →ₗ[ℝ] ℝ := LinearMap.fst ℝ ℝ ℝ
private def yCoord : Plane →ₗ[ℝ] ℝ := LinearMap.snd ℝ ℝ ℝ

private def positiveSector (r : ℝ) (l m : Plane →ₗ[ℝ] ℝ) : Set Plane :=
  Metric.ball 0 r ∩ l ⁻¹' Ioi 0 ∩ m ⁻¹' Ioi 0

private theorem sector_convex (r : ℝ) (l m : Plane →ₗ[ℝ] ℝ) :
    Convex ℝ (positiveSector r l m) :=
  ((convex_ball _ _).inter ((convex_Ioi _).linear_preimage l)).inter
    ((convex_Ioi _).linear_preimage m)

private theorem sector_open (r : ℝ) (l m : Plane →ₗ[ℝ] ℝ) : IsOpen (positiveSector r l m) :=
  (Metric.isOpen_ball.inter (isOpen_Ioi.preimage l.continuous_of_finiteDimensional)).inter
    (isOpen_Ioi.preimage m.continuous_of_finiteDimensional)

private theorem sector_accumulates {r : ℝ} (hr : 0 < r) {l m : Plane →ₗ[ℝ] ℝ}
    {v : Plane} (hl : 0 < l v) (hm : 0 < m v) : (0 : Plane) ∈ closure (positiveSector r l m) := by
  rw [Metric.mem_closure_iff]
  intro ε hε
  let t := min r ε / (‖v‖ + 1)
  have ht : 0 < t := div_pos (lt_min hr hε) (by positivity)
  have hd : dist (t • v) 0 < min r ε := by
    rw [dist_zero_right, norm_smul, Real.norm_eq_abs, abs_of_pos ht]
    change min r ε / (‖v‖ + 1) * ‖v‖ < min r ε
    rw [div_mul_eq_mul_div]
    apply (div_lt_iff₀ (by positivity)).2
    nlinarith [lt_min hr hε]
  refine ⟨t • v, ⟨⟨(lt_min_iff.mp hd).1, ?_⟩, ?_⟩,
    by rw [dist_comm]; exact (lt_min_iff.mp hd).2⟩
  · change 0 < l (t • v)
    rw [map_smul, smul_eq_mul]
    exact mul_pos ht hl
  · change 0 < m (t • v)
    rw [map_smul, smul_eq_mul]
    exact mul_pos ht hm

private def lowerPositive (r : ℝ) : Set Plane := positiveSector r yCoord (xCoord - yCoord)
private def upperPositive (r : ℝ) : Set Plane := positiveSector r xCoord (yCoord - xCoord)
private def northwest (r : ℝ) : Set Plane := positiveSector r (-xCoord) yCoord
private def southeast (r : ℝ) : Set Plane := positiveSector r xCoord (-yCoord)

private theorem midpoints_ball {r : ℝ} (hr : 0 < r) :
    ((r / 2, r / 2) : Plane) ∈ Metric.ball 0 r ∧
    ((r / 2, 0) : Plane) ∈ Metric.ball 0 r ∧ ((0, r / 2) : Plane) ∈ Metric.ball 0 r := by
  simp only [Metric.mem_ball, dist_zero_right, Prod.norm_def, max_lt_iff, Real.norm_eq_abs]
  norm_num [abs_of_pos (show 0 < r / 2 by positivity), hr]

private theorem triple_avoid {K : Set Plane} {r : ℝ}
    (haxes : ∀ q ∈ Metric.ball (0 : Plane) r, q ∈ frontier K ↔ q.1 = 0 ∨ q.2 = 0 ∨ q.1 = q.2) :
    Disjoint (lowerPositive r) (frontier K) ∧ Disjoint (upperPositive r) (frontier K) ∧
      Disjoint (northwest r) (frontier K) ∧ Disjoint (southeast r) (frontier K) := by
  refine ⟨?_, ?_, ?_, ?_⟩ <;> rw [disjoint_left] <;>
    rintro p ⟨⟨hp, h₁⟩, h₂⟩ hpf
  all_goals
    simp only [mem_preimage, mem_Ioi, xCoord, yCoord, LinearMap.sub_apply, LinearMap.neg_apply,
      LinearMap.fst_apply, LinearMap.snd_apply] at h₁ h₂
    rcases (haxes p hp).mp hpf with h | h | h <;> linarith

private theorem triple_adjacent {K : Set Plane} {r : ℝ} (hr : 0 < r)
    (hreg : closure (_root_.interior K) = K)
    (haxes : ∀ q ∈ Metric.ball (0 : Plane) r, q ∈ frontier K ↔ q.1 = 0 ∨ q.2 = 0 ∨ q.1 = q.2) :
    ((lowerPositive r ⊆ K ∧ Disjoint (upperPositive r) K) ∨
      (Disjoint (lowerPositive r) K ∧ upperPositive r ⊆ K)) ∧
    ((lowerPositive r ⊆ K ∧ Disjoint (southeast r) K) ∨
      (Disjoint (lowerPositive r) K ∧ southeast r ⊆ K)) ∧
    ((upperPositive r ⊆ K ∧ Disjoint (northwest r) K) ∨
      (Disjoint (upperPositive r) K ∧ northwest r ⊆ K)) := by
  have hK : IsClosed K := hreg ▸ isClosed_closure
  obtain ⟨ha, hb, hc, hd⟩ := triple_avoid haxes
  obtain ⟨hdiag, hright, htop⟩ := midpoints_ball hr
  have hhalf : 0 < r / 2 := by positivity
  refine ⟨?_, ?_, ?_⟩
  · apply adjacent_chambers_opposite (V := positiveSector r xCoord yCoord) hK hreg
      (sector_convex _ _ _).isPreconnected (sector_convex _ _ _).isPreconnected ha hb (sector_open _ _ _)
    · exact ⟨(r / 2, r / 2), ⟨⟨hdiag, hhalf⟩, hhalf⟩, (haxes _ hdiag).mpr (Or.inr (Or.inr rfl))⟩
    · rintro q ⟨⟨⟨hq, hx⟩, hy⟩, hqf⟩
      have hne : q.2 ≠ q.1 := fun h => hqf ((haxes q hq).mpr (Or.inr (Or.inr h.symm)))
      rcases lt_or_gt_of_ne hne with h | h
      · exact Or.inl ⟨⟨hq, hy⟩, sub_pos.mpr h⟩
      · exact Or.inr ⟨⟨hq, hx⟩, sub_pos.mpr h⟩
  · apply adjacent_chambers_opposite (V := positiveSector r xCoord (xCoord - yCoord)) hK hreg
      (sector_convex _ _ _).isPreconnected (sector_convex _ _ _).isPreconnected ha hd (sector_open _ _ _)
    · refine ⟨(r / 2, 0), ⟨⟨hright, hhalf⟩, ?_⟩, (haxes _ hright).mpr (Or.inr (Or.inl rfl))⟩
      change 0 < r / 2 - 0
      rwa [sub_zero]
    · rintro q ⟨⟨⟨hq, hx⟩, hyx⟩, hqf⟩
      have hy : q.2 ≠ 0 := fun h => hqf ((haxes q hq).mpr (Or.inr (Or.inl h)))
      rcases lt_or_gt_of_ne hy with h | h
      · exact Or.inr ⟨⟨hq, hx⟩, neg_pos.mpr h⟩
      · exact Or.inl ⟨⟨hq, h⟩, hyx⟩
  · apply adjacent_chambers_opposite (V := positiveSector r yCoord (yCoord - xCoord)) hK hreg
      (sector_convex _ _ _).isPreconnected (sector_convex _ _ _).isPreconnected hb hc (sector_open _ _ _)
    · refine ⟨(0, r / 2), ⟨⟨htop, hhalf⟩, ?_⟩, (haxes _ htop).mpr (Or.inl rfl)⟩
      change 0 < r / 2 - 0
      rwa [sub_zero]
    · rintro q ⟨⟨⟨hq, hy⟩, hxy⟩, hqf⟩
      have hx : q.1 ≠ 0 := fun h => hqf ((haxes q hq).mpr (Or.inl h))
      rcases lt_or_gt_of_ne hx with h | h
      · exact Or.inr ⟨⟨hq, neg_pos.mpr h⟩, hy⟩
      · exact Or.inl ⟨⟨hq, h⟩, hxy⟩

private theorem triple_lower_inside_impossible {K : Set Plane} {r : ℝ} (hr : 0 < r)
    (disk : Nonempty (K ≃ₜ ↥(windowBox 1))) (hreg : closure (_root_.interior K) = K)
    (haxes : ∀ q ∈ Metric.ball (0 : Plane) r, q ∈ frontier K ↔ q.1 = 0 ∨ q.2 = 0 ∨ q.1 = q.2)
    (hin : lowerPositive r ⊆ K) (hout : Disjoint (upperPositive r) K) : False := by
  obtain ⟨_, hR, hT⟩ := triple_adjacent hr hreg haxes
  have acc₀ : (0 : Plane) ∈ closure (lowerPositive r) := by
    apply sector_accumulates hr (v := (2, 1))
    · norm_num [yCoord]
    · norm_num [xCoord, yCoord]
  have acc₁ : (0 : Plane) ∈ closure (upperPositive r) := by
    apply sector_accumulates hr (v := (1, 2))
    · norm_num [xCoord]
    · norm_num [xCoord, yCoord]
  have acc₂ : (0 : Plane) ∈ closure (northwest r) := by
    apply sector_accumulates hr (v := (-1, 1))
    · norm_num [xCoord]
    · norm_num [yCoord]
  have hout₅ : Disjoint (southeast r) K := by
    rcases hR with ⟨_, hh⟩ | ⟨hdis, _⟩
    · exact hh
    · obtain ⟨p, hp⟩ := closure_nonempty_iff.mp ⟨(0 : Plane), acc₀⟩
      exact (disjoint_left.mp hdis hp (hin hp)).elim
  have hin₂ : northwest r ⊆ K := by
    rcases hT with ⟨hsub, _⟩ | ⟨_, hh⟩
    · obtain ⟨p, hp⟩ := closure_nonempty_iff.mp ⟨(0 : Plane), acc₁⟩
      exact (disjoint_left.mp hout hp (hsub hp)).elim
    · exact hh
  let A : Set Plane := {p | 0 < p.1 + 2 * p.2} ∩ {p | 0 < 2 * p.1 - p.2}
  let B : Set Plane := {p | p.1 + 2 * p.2 < 0} ∪ {p | 2 * p.1 - p.2 < 0}
  have hL : Continuous (fun p : Plane => p.1 + 2 * p.2) :=
    continuous_fst.add (continuous_const.mul continuous_snd)
  have hM : Continuous (fun p : Plane => 2 * p.1 - p.2) :=
    (continuous_const.mul continuous_fst).sub continuous_snd
  have hA : IsOpen A := (isOpen_lt continuous_const hL).inter (isOpen_lt continuous_const hM)
  have hB : IsOpen B := (isOpen_lt hL continuous_const).union (isOpen_lt hM continuous_const)
  have hAB : Disjoint A B := by
    rw [disjoint_left]
    rintro p ⟨hl, hm⟩ (h | h)
    · exact lt_asymm (show 0 < p.1 + 2 * p.2 from hl) h
    · exact lt_asymm (show 0 < 2 * p.1 - p.2 from hm) h
  have hQA : lowerPositive r ⊆ K ∩ A := by
    intro p hp
    refine ⟨hin hp, ?_⟩
    obtain ⟨⟨_, hy⟩, hyx⟩ := hp
    have hy' : 0 < p.2 := hy
    have hyx' : 0 < p.1 - p.2 := hyx
    exact ⟨show 0 < p.1 + 2 * p.2 by linarith, show 0 < 2 * p.1 - p.2 by linarith⟩
  have hQB : northwest r ⊆ K ∩ B := by
    intro p hp
    refine ⟨hin₂ hp, Or.inr ?_⟩
    obtain ⟨⟨_, hx⟩, hy⟩ := hp
    have hx' : 0 < -p.1 := hx
    have hy' : 0 < p.2 := hy
    show 2 * p.1 - p.2 < 0
    linarith
  have hzF := (haxes 0 (Metric.mem_ball_self hr)).2 (Or.inl rfl)
  have hzK : (0 : Plane) ∈ K := by
    have hK : IsClosed K := hreg ▸ isClosed_closure
    simpa only [hK.closure_eq] using (frontier_subset_closure hzF : (0 : Plane) ∈ closure K)
  apply disk_punctured_nhds_cannot_split disk ⟨0, hzK⟩ (Metric.ball_mem_nhds _ hr)
    hA hB hAB (closure_mono hQA acc₀) (closure_mono hQB acc₂)
  rintro p ⟨⟨hpK, hpV⟩, h0⟩
  by_contra hp
  change ¬ ((0 < p.1 + 2 * p.2 ∧ 0 < 2 * p.1 - p.2) ∨
    (p.1 + 2 * p.2 < 0 ∨ 2 * p.1 - p.2 < 0)) at hp
  have hl : 0 ≤ p.1 + 2 * p.2 := le_of_not_gt (fun h => hp (Or.inr (Or.inl h)))
  have hm : 0 ≤ 2 * p.1 - p.2 := le_of_not_gt (fun h => hp (Or.inr (Or.inr h)))
  rcases hl.eq_or_lt with he | hl'
  · have hx : 0 < p.1 := by
      by_contra! hh
      exact h0 (Prod.ext (by linarith : p.1 = 0) (by linarith : p.2 = 0))
    apply disjoint_left.mp hout₅ _ hpK
    exact ⟨⟨hpV, hx⟩, show 0 < -p.2 by linarith⟩
  · have he : 0 = 2 * p.1 - p.2 := le_antisymm hm (le_of_not_gt (fun h => hp (Or.inl ⟨hl', h⟩)))
    apply disjoint_left.mp hout _ hpK
    exact ⟨⟨hpV, show 0 < p.1 by linarith⟩, show 0 < p.2 - p.1 by linarith⟩

theorem disk_frontier_not_three_axes {K : Set Plane} (disk : Nonempty (K ≃ₜ ↥(windowBox 1)))
    (hreg : closure (_root_.interior K) = K) {r : ℝ} (hr : 0 < r)
    (haxes : ∀ q ∈ Metric.ball (0 : Plane) r, q ∈ frontier K ↔ q.1 = 0 ∨ q.2 = 0 ∨ q.1 = q.2) : False := by
  rcases (triple_adjacent hr hreg haxes).1 with ⟨hin, hout⟩ | ⟨hout, hin⟩
  · exact triple_lower_inside_impossible hr disk hreg haxes hin hout
  · let swap := Homeomorph.prodComm ℝ ℝ
    let K' := swap.symm '' K
    obtain ⟨e⟩ := disk
    have hd : Nonempty (K' ≃ₜ ↥(windowBox 1)) := ⟨(swap.symm.image K).symm.trans e⟩
    have hreg' : closure (_root_.interior K') = K' := by
      rw [← swap.symm.image_interior, ← swap.symm.image_closure, hreg]
    have haxes' (p : Plane) (hp : p ∈ Metric.ball (0 : Plane) r) :
        p ∈ frontier K' ↔ p.1 = 0 ∨ p.2 = 0 ∨ p.1 = p.2 := by
      have hs : swap p ∈ Metric.ball (0 : Plane) r := by
        rw [Metric.mem_ball, dist_zero_right, Prod.norm_def] at hp ⊢
        simpa only [show (swap p).1 = p.2 from rfl, show (swap p).2 = p.1 from rfl, max_comm] using hp
      rw [← swap.symm.image_frontier, swap.symm.image_eq_preimage_symm]
      change swap p ∈ frontier K ↔ _
      rw [haxes (swap p) hs]
      change (p.2 = 0 ∨ p.1 = 0 ∨ p.2 = p.1) ↔ _
      tauto
    apply triple_lower_inside_impossible hr hd hreg' haxes'
    · intro p hp
      refine ⟨swap p, hin ⟨⟨?_, hp.1.2⟩, hp.2⟩, swap.symm_apply_apply p⟩
      have hball := hp.1.1
      rw [Metric.mem_ball, dist_zero_right, Prod.norm_def] at hball ⊢
      simpa only [show (swap p).1 = p.2 from rfl, show (swap p).2 = p.1 from rfl, max_comm] using hball
    · rw [disjoint_left]
      rintro p hp ⟨q, hq, rfl⟩
      have hball := hp.1.1
      have hball' : q ∈ Metric.ball (0 : Plane) r := by
        rw [Metric.mem_ball, dist_zero_right, Prod.norm_def] at hball ⊢
        simpa only [show (swap.symm q).1 = q.2 from rfl, show (swap.symm q).2 = q.1 from rfl, max_comm] using hball
      exact disjoint_left.mp hout ⟨⟨hball', hp.1.2⟩, hp.2⟩ hq

theorem disk_frontier_not_three_lines {K : Set Plane}
    (disk : Nonempty (K ≃ₜ ↥(windowBox 1))) (hreg : closure (_root_.interior K) = K)
    (u v : Plane) (hdet : planeDet u v ≠ 0) {δ : ℝ} (hδ : 0 < δ)
    (hfront : ∀ q ∈ Metric.ball (0 : Plane) δ, q ∈ frontier K ↔
      q ∈ range (fun t : ℝ => t • u) ∨ q ∈ range (fun t : ℝ => t • v) ∨
        q ∈ range (fun t : ℝ => t • (u + v))) : False := by
  let e := (directionsEquiv u v hdet).toContinuousLinearEquiv.toHomeomorph
  let P := e.symm '' K
  obtain ⟨D⟩ := disk
  have hD : Nonempty (P ≃ₜ ↥(windowBox 1)) := ⟨(e.symm.image K).symm.trans D⟩
  have hP : closure (_root_.interior P) = P := by
    rw [← e.symm.image_interior, ← e.symm.image_closure, hreg]
  have heval (q : Plane) : e q = q.1 • u + q.2 • v := rfl
  have he0 : e 0 = 0 := by rw [heval]; simp
  have hN : e ⁻¹' Metric.ball (0 : Plane) δ ∈ 𝓝 (0 : Plane) := by
    apply e.continuous.continuousAt.preimage_mem_nhds
    rw [he0]
    exact Metric.ball_mem_nhds _ hδ
  obtain ⟨r, hr, hball⟩ := Metric.mem_nhds_iff.mp hN
  apply disk_frontier_not_three_axes hD hP hr
  intro q hq
  rw [← e.symm.image_frontier, e.symm.image_eq_preimage_symm]
  change e q ∈ frontier K ↔ _
  rw [hfront (e q) (hball hq)]
  constructor
  · rintro (⟨t, ht⟩ | ⟨t, ht⟩ | ⟨t, ht⟩)
    · have hh : e ((t, 0) : Plane) = e q := by rw [heval]; simpa only [zero_smul, add_zero] using ht
      exact Or.inr (Or.inl (congrArg Prod.snd (e.injective hh)).symm)
    · have hh : e ((0, t) : Plane) = e q := by rw [heval]; simpa only [zero_smul, zero_add] using ht
      exact Or.inl (congrArg Prod.fst (e.injective hh)).symm
    · have hh : e ((t, t) : Plane) = e q := by rw [heval]; simpa only [smul_add] using ht
      exact Or.inr (Or.inr ((congrArg Prod.fst (e.injective hh)).symm.trans (congrArg Prod.snd (e.injective hh))))
  · rintro (h | h | h)
    · exact Or.inr (Or.inl ⟨q.2, by rw [heval, h, zero_smul, zero_add]⟩)
    · exact Or.inl ⟨q.1, by rw [heval, h, zero_smul, add_zero]⟩
    · exact Or.inr (Or.inr ⟨q.1, by
        change q.1 • (u + v) = e q
        rw [heval, smul_add, ← h]⟩)

end MO407222
end MO407222_TripleCrossing
section MO407222_SquareGrid

open Set OMA.S_mo_407222
open scoped Topology

namespace MO407222

open Square

private def HasStoredEdge (f : Fin 4 → Fin 4) (a b : Fin 4) : Prop :=
  ∃ i : Fin 4, (f i = a ∧ f (i + 1) = b) ∨ (f i = b ∧ f (i + 1) = a)

private instance (f : Fin 4 → Fin 4) (a b : Fin 4) : Decidable (HasStoredEdge f a b) :=
  inferInstanceAs (Decidable (∃ i : Fin 4, (f i = a ∧ f (i + 1) = b) ∨ (f i = b ∧ f (i + 1) = a)))

set_option maxRecDepth 8192 in
set_option maxHeartbeats 4000000 in
private theorem square_order_cases : ∀ f : Fin 4 → Fin 4, Function.Injective f →
    (∀ a b : Fin 4, HasStoredEdge f a b ↔ a + 1 = b ∨ b + 1 = a) ∨
      (HasStoredEdge f 0 2 ∧ HasStoredEdge f 1 3) := by
  decide

set_option maxRecDepth 4096 in
private theorem square_vertex_pair_cases : ∀ a b : Fin 4, a ≠ b →
    (a + 1 = b ∨ b + 1 = a) ∨
      (a = 0 ∧ b = 2 ∨ a = 2 ∧ b = 0) ∨ (a = 1 ∧ b = 3 ∨ a = 3 ∧ b = 1) := by
  decide

private noncomputable def storedEdges (f : Fin 4 → Fin 4) : Set Plane :=
  ⋃ i : Fin 4, segment ℝ (sqV (f i)) (sqV (f (i + 1)))

private theorem segment_subset_storedEdges {f : Fin 4 → Fin 4} {a b : Fin 4}
    (h : HasStoredEdge f a b) : segment ℝ (sqV a) (sqV b) ⊆ storedEdges f := by
  obtain ⟨i, hi⟩ := h
  intro p hp
  refine mem_iUnion.mpr ⟨i, ?_⟩
  rcases hi with ⟨h₁, h₂⟩ | ⟨h₁, h₂⟩
  · simpa only [h₁, h₂] using hp
  · simpa only [h₁, h₂, segment_symm ℝ (sqV b) (sqV a)] using hp

private theorem storedEdges_cyclic {f : Fin 4 → Fin 4}
    (h : ∀ a b : Fin 4, HasStoredEdge f a b ↔ a + 1 = b ∨ b + 1 = a) :
    storedEdges f = frontier sqReg := by
  rw [sqReg_frontier]
  apply Subset.antisymm
  · intro p hp
    obtain ⟨i, hi⟩ := mem_iUnion.mp hp
    have he := (h (f i) (f (i + 1))).mp ⟨i, Or.inl ⟨rfl, rfl⟩⟩
    rcases he with he | he
    · rw [← he] at hi
      exact edge_subset_frontier _ hi
    · rw [segment_symm, ← he] at hi
      exact edge_subset_frontier _ hi
  · intro p hp
    obtain ⟨i, hi⟩ := mem_iUnion.mp (frontier_subset_edges hp)
    exact segment_subset_storedEdges ((h i (i + 1)).mpr (Or.inl rfl)) hi

private theorem near_zero_coord {p : Plane} (hp : p ∈ Metric.ball (0 : Plane) (1 / 3)) :
    |p.1| < 1 / 3 ∧ |p.2| < 1 / 3 := by
  rw [Metric.mem_ball, dist_zero_right, Prod.norm_def, max_lt_iff, Real.norm_eq_abs, Real.norm_eq_abs] at hp
  exact hp

private theorem segment_horizontal {p : Plane} :
    p ∈ segment ℝ (sqV 0) (sqV 2) → p.2 = 0 := by
  rw [Square.mem_segment_iff]
  rintro ⟨t, _, rfl⟩
  simp [sqV]

private theorem segment_vertical {p : Plane} :
    p ∈ segment ℝ (sqV 1) (sqV 3) → p.1 = 0 := by
  rw [Square.mem_segment_iff]
  rintro ⟨t, _, rfl⟩
  simp [sqV]

private theorem storedEdges_at_crossing {f : Fin 4 → Fin 4} (hf : Function.Injective f)
    (hh : HasStoredEdge f 0 2) (hv : HasStoredEdge f 1 3) {p : Plane}
    (hp : p ∈ Metric.ball (0 : Plane) (1 / 3)) :
    p ∈ storedEdges f ↔ p.1 = 0 ∨ p.2 = 0 := by
  obtain ⟨hx, hy⟩ := near_zero_coord hp
  constructor
  · intro h
    obtain ⟨i, hi⟩ := mem_iUnion.mp h
    have hne : f i ≠ f (i + 1) := hf.ne ((by decide : ∀ j : Fin 4, j ≠ j + 1) i)
    have hn : p ∈ sqOpen := by
      refine ⟨(abs_add_le _ _).trans_lt (by linarith), ?_⟩
      rw [sub_eq_add_neg]
      exact (abs_add_le _ _).trans_lt (by rw [abs_neg]; linarith)
    rcases square_vertex_pair_cases _ _ hne with (he | he) | ((⟨ha,hb⟩ | ⟨ha,hb⟩) | (⟨ha,hb⟩ | ⟨ha,hb⟩))
    · rw [← he] at hi
      exact ((edge_subset_frontier _ hi).2 hn).elim
    · rw [segment_symm, ← he] at hi
      exact ((edge_subset_frontier _ hi).2 hn).elim
    · exact Or.inr (segment_horizontal (by simpa only [ha, hb] using hi))
    · exact Or.inr (segment_horizontal (by simpa only [ha, hb, segment_symm ℝ (sqV 2) (sqV 0)] using hi))
    · exact Or.inl (segment_vertical (by simpa only [ha, hb] using hi))
    · exact Or.inl (segment_vertical (by simpa only [ha, hb, segment_symm ℝ (sqV 3) (sqV 1)] using hi))
  · rintro (hx₀ | hy₀)
    · apply segment_subset_storedEdges hv
      rw [Square.mem_segment_iff]
      have hy' := abs_lt.mp hy
      refine ⟨(1 - p.2) / 2, ⟨by linarith, by linarith⟩, Prod.ext ?_ ?_⟩
      · simpa [sqV] using hx₀.symm
      · simp [sqV]
        ring
    · apply segment_subset_storedEdges hh
      rw [Square.mem_segment_iff]
      have hx' := abs_lt.mp hx
      refine ⟨(1 - p.1) / 2, ⟨by linarith, by linarith⟩, Prod.ext ?_ ?_⟩
      · simp [sqV]
        ring
      · simpa [sqV] using hy₀.symm

private theorem square_cyclic_of_disk {K : Set Plane} (disk : Nonempty (K ≃ₜ ↥(windowBox 1)))
    (hreg : closure (_root_.interior K) = K) {f : Fin 4 → Fin 4} (hf : Function.Injective f)
    (hfront : frontier K = storedEdges f) :
    ∀ a b : Fin 4, HasStoredEdge f a b ↔ a + 1 = b ∨ b + 1 = a := by
  rcases square_order_cases f hf with h | ⟨hh, hv⟩
  · exact h
  · exfalso
    apply disk_frontier_not_axes disk hreg (r := 1 / 3) (by norm_num)
    intro p hp
    rw [hfront]
    exact storedEdges_at_crossing hf hh hv hp

private theorem square_region_identified {K : Set Plane} (disk : Nonempty (K ≃ₜ ↥(windowBox 1)))
    (hreg : closure (_root_.interior K) = K) (hcompact : IsCompact K)
    (hfront : frontier K = frontier sqReg) : K = sqReg := by
  have hne : K.Nonempty := by
    obtain ⟨e⟩ := disk
    have hz : (0 : Plane) ∈ windowBox 1 := by norm_num [windowBox, Prod.le_def]
    exact ⟨(e.symm ⟨0, hz⟩ : K), (e.symm ⟨0, hz⟩).property⟩
  exact eq_of_frontier_eq_of_convex hcompact.isClosed hreg hcompact.isBounded hne
    sqReg_closed sqReg_convex ⟨0, sqReg_zero_mem_interior⟩ sqReg_bounded sqReg_closure_interior
    hfront

private theorem sqV_complex (i : Fin 4) :
    Complex.equivRealProd.symm (sqV i) = Complex.I ^ i.val := by
  fin_cases i <;> apply Complex.ext <;>
    norm_num [sqV, Complex.I_sq, Complex.I_pow_three]

private theorem fourthRoots_eq : {z : ℂ | z ^ 4 = 1} =
    range (fun i : Fin 4 => Complex.equivRealProd.symm (sqV i)) := by
  ext z
  constructor
  · intro hz
    obtain ⟨j, hj, hje⟩ := Complex.isPrimitiveRoot_I.eq_pow_of_pow_eq_one hz
    exact ⟨⟨j, hj⟩, (sqV_complex ⟨j, hj⟩).trans hje⟩
  · rintro ⟨i, rfl⟩
    change (Complex.equivRealProd.symm (sqV i)) ^ 4 = 1
    rw [sqV_complex, ← pow_mul, mul_comm i.val, pow_mul, Complex.I_pow_four, one_pow]

noncomputable def squareSimilarity (c s : ℂ) (hs : s ≠ 0) : Plane ≃ᵃ[ℝ] Plane :=
  cartesianSimilarity c s hs

theorem squareSimilarity_apply (c s : ℂ) (hs : s ≠ 0) (p : Plane) :
    squareSimilarity c s hs p = Complex.equivRealProd (c + s * Complex.equivRealProd.symm p) := rfl

private theorem square_vertices_image {t : Tile} {c s : ℂ} (hs : s ≠ 0)
    (hv : range (fun j => Complex.equivRealProd.symm (t.polygon j)) =
      (fun z : ℂ => c + s * z) '' {z : ℂ | z ^ 4 = 1}) :
    range t.polygon = squareSimilarity c s hs '' range sqV := by
  rw [fourthRoots_eq] at hv
  have hh := congrArg (fun C : Set ℂ => Complex.equivRealProd '' C) hv
  rw [← range_comp', image_image, ← range_comp'] at hh
  rw [← range_comp']
  simpa only [Equiv.apply_symm_apply, squareSimilarity_apply] using hh

private theorem normalized_square (t : Tile) (hn : t.sideCount = 4)
    (hcompact : IsCompact t.region) (F : Plane ≃ᵃ[ℝ] Plane)
    (hV : range t.polygon = F '' range sqV) :
    t.region = F '' sqReg ∧
      range (t.polygon.edgeSet ℝ) = range (fun j => F '' sqPoly.edgeSet ℝ j) := by
  obtain ⟨n, hn', p, hp, hg, region, disk, hreg, hboundary⟩ := t
  change n = 4 at hn
  subst n
  change range p = F '' range sqV at hV
  change region = F '' sqReg ∧
    range (p.edgeSet ℝ) = range (fun j => F '' sqPoly.edgeSet ℝ j)
  let e := F.toContinuousAffineEquiv.toHomeomorph
  let K := e.symm '' region
  have hf (i : Fin 4) : ∃ j, F (sqV j) = p i := by
    have hi : p i ∈ F '' range sqV := hV ▸ mem_range_self i
    obtain ⟨p', ⟨j, rfl⟩, h⟩ := hi
    exact ⟨j, h⟩
  choose f hf using hf
  have hf_inj : Function.Injective f := by
    intro i j hij
    exact hp ((hf i).symm.trans ((congrArg (fun k => F (sqV k)) hij).trans (hf j)))
  have hnormalized (i : Fin 4) : F.symm (p i) = sqV (f i) := by
    rw [← hf i, F.symm_apply_apply]
  have hmap (i : Fin 4) :
      e.symm '' p.edgeSet ℝ i = segment ℝ (sqV (f i)) (sqV (f (i + 1))) := by
    rw [Polygon.edgeSet, affineSegment_eq_segment, finRotate_four]
    change F.symm.toAffineMap '' segment ℝ (p i) (p (i + 1)) = _
    rw [image_segment]
    exact congrArg₂ (segment ℝ) (hnormalized i) (hnormalized (i + 1))
  have hfront : frontier K = storedEdges f := by
    rw [← e.symm.image_frontier, hboundary, Polygon.boundary, image_iUnion]
    exact congrArg (fun g : Fin 4 → Set Plane => ⋃ i, g i) (funext hmap)
  have hKdisk : Nonempty (K ≃ₜ ↥(windowBox 1)) := by
    obtain ⟨E⟩ := disk
    exact ⟨(e.symm.image region).symm.trans E⟩
  have hKreg : closure (_root_.interior K) = K := by
    rw [← e.symm.image_interior, ← e.symm.image_closure, hreg]
  have hc := square_cyclic_of_disk hKdisk hKreg hf_inj hfront
  have hK := square_region_identified hKdisk hKreg (hcompact.image e.symm.continuous)
    (hfront.trans (storedEdges_cyclic hc))
  have hcancel (U : Set Plane) : e '' (e.symm '' U) = U := by
    rw [image_image]
    simp
  have hstandard (i : Fin 4) :
      sqPoly.edgeSet ℝ i = segment ℝ (sqV i) (sqV (i + 1)) := by
    rw [Polygon.edgeSet, finRotate_four, affineSegment_eq_segment]
    rfl
  refine ⟨(hcancel region).symm.trans (congrArg (fun X : Set Plane => e '' X) hK), ?_⟩
  ext U
  constructor
  · rintro ⟨i, rfl⟩
    have he := (hc (f i) (f (i + 1))).mp ⟨i, Or.inl ⟨rfl, rfl⟩⟩
    have hm := hmap i
    obtain ⟨j, hj⟩ : ∃ j, e.symm '' p.edgeSet ℝ i = sqPoly.edgeSet ℝ j := by
      rcases he with he | he
      · refine ⟨f i, ?_⟩
        rwa [hstandard, he]
      · refine ⟨f (i + 1), ?_⟩
        rw [hstandard, he, segment_symm]
        exact hm
    exact ⟨j, (congrArg (fun X : Set Plane => e '' X) hj.symm).trans (hcancel _)⟩
  · rintro ⟨j, rfl⟩
    obtain ⟨i, hi⟩ := (hc j (j+1)).mpr (Or.inl rfl)
    have hm : e.symm '' p.edgeSet ℝ i = sqPoly.edgeSet ℝ j := by
      rw [hmap, hstandard]
      rcases hi with h₁ | h₂
      · simp only [h₁.1, h₁.2]
      · simp only [h₂.1, h₂.2, segment_symm ℝ (sqV (j + 1)) (sqV j)]
    exact ⟨i, (hcancel _).symm.trans (congrArg (fun X : Set Plane => e '' X) hm)⟩

theorem regularGrid_four_tile_chart {T : PlaneTiling} (h : T.regularGrid 4)
    (i : T.Cell) {c s : ℂ} (hs : s ≠ 0)
    (hv : range (fun j => Complex.equivRealProd.symm ((T.tile i).polygon j)) =
      (fun z : ℂ => c + s * z) '' {z : ℂ | z ^ 4 = 1}) :
    (T.tile i).region = squareSimilarity c s hs '' sqReg ∧
      range ((T.tile i).polygon.edgeSet ℝ) =
        range (fun j => squareSimilarity c s hs '' sqPoly.edgeSet ℝ j) :=
  normalized_square (T.tile i) (regularGrid_sideCount (by decide) h i) (region_isCompact T i) _
    (square_vertices_image hs hv)

private theorem sqReg_eq_convexHull : sqReg = convexHull ℝ (range sqV) := by
  refine Subset.antisymm ?_ (convexHull_min ?_ sqReg_convex)
  · intro p hp
    let C := convexHull ℝ (range sqV)
    have h0 : (0 : Plane) ∈ C := by
      apply (convex_convexHull ℝ _).segment_subset
        (subset_convexHull ℝ _ (mem_range_self (0 : Fin 4)))
        (subset_convexHull ℝ _ (mem_range_self (2 : Fin 4)))
      rw [Square.mem_segment_iff, show sqV 0 = (1, 0) from rfl, show sqV 2 = (-1, 0) from rfl]
      refine ⟨1 / 2, by norm_num, Prod.ext ?_ ?_⟩ <;> norm_num
    let a : Fin 4 := if 0 ≤ p.1 then 0 else 2
    let b : Fin 4 := if 0 ≤ p.2 then 1 else 3
    have ha : |p.1| • sqV a = (p.1, 0) := by
      by_cases h : 0 ≤ p.1
      · simp [a, h, sqV, abs_of_nonneg h]
      · simp [a, h, sqV, abs_of_neg (lt_of_not_ge h)]
    have hb : |p.2| • sqV b = (0, p.2) := by
      by_cases h : 0 ≤ p.2
      · simp [b, h, sqV, abs_of_nonneg h]
      · simp [b, h, sqV, abs_of_neg (lt_of_not_ge h)]
    have hw : 0 ≤ 1 - |p.1| - |p.2| := by
      change |p.1 + p.2| ≤ 1 ∧ |p.1 - p.2| ≤ 1 at hp
      have h := max_le hp.1 hp.2
      rw [← abs_add_abs_eq_max] at h
      linarith
    have hm : p ∈ convexHull ℝ C := by
      refine mem_convexHull_of_exists_fintype ![|p.1|, |p.2|, 1 - |p.1| - |p.2|]
        ![sqV a, sqV b, (0 : Plane)] ?_ ?_ ?_ ?_
      · intro i
        fin_cases i
        · exact abs_nonneg _
        · exact abs_nonneg _
        · exact hw
      · rw [Fin.sum_univ_three]
        change |p.1| + |p.2| + (1 - |p.1| - |p.2|) = 1
        ring
      · intro i
        fin_cases i
        · exact subset_convexHull ℝ _ (mem_range_self a)
        · exact subset_convexHull ℝ _ (mem_range_self b)
        · exact h0
      · rw [Fin.sum_univ_three]
        change |p.1| • sqV a + |p.2| • sqV b + (1 - |p.1| - |p.2|) • (0 : Plane) = p
        rw [ha, hb, smul_zero, add_zero]
        simp
    rwa [(convex_convexHull ℝ (range sqV)).convexHull_eq] at hm
  · rintro _ ⟨i, rfl⟩
    exact sqV_mem i

theorem regularGrid_four_region_eq_convexHull {T : PlaneTiling} (h : T.regularGrid 4)
    (i : T.Cell) : (T.tile i).region = convexHull ℝ (range (T.tile i).polygon) := by
  obtain ⟨r, hr, htiles⟩ := h.2
  obtain ⟨c, s, hs, hv⟩ := htiles i
  have hs₀ : s ≠ 0 := by
    intro hz
    rw [hz, norm_zero] at hs
    exact hr.ne' hs.symm
  let F := squareSimilarity c s hs₀
  have hreg : (T.tile i).region = F '' sqReg := (regularGrid_four_tile_chart h i hs₀ hv).1
  rw [hreg, sqReg_eq_convexHull, square_vertices_image hs₀ hv]
  exact F.toAffineMap.image_convexHull _

theorem regularGrid_four_uniformTileBounds {T : PlaneTiling} (h : T.regularGrid 4) :
    Nonempty (UniformTileBounds T) :=
  regularGrid_uniformTileBounds_of_convexHull (by decide) h (regularGrid_four_region_eq_convexHull h)

private def complexVertices (t : Tile) : Set ℂ :=
  range (fun j => Complex.equivRealProd.symm (t.polygon j))

private theorem image_complexVertices (t : Tile) :
    Complex.equivRealProd '' complexVertices t = range t.polygon := by
  rw [complexVertices, ← range_comp']
  simp only [Equiv.apply_symm_apply]

private def squareVertices (c s : ℂ) : Set ℂ :=
  (fun z => c + s * z) '' {z : ℂ | z ^ 4 = 1}

private theorem squareVertices_rotate (c s w : ℂ) (hw : w ^ 4 = 1) :
    squareVertices c (s * w) = squareVertices c s := by
  have hw₀ : w ≠ 0 := by intro h; simp [h] at hw
  ext z
  constructor
  · rintro ⟨p, hp, rfl⟩
    change p ^ 4 = 1 at hp
    refine ⟨w * p, ?_, by ring⟩
    change (w * p) ^ 4 = 1
    rw [mul_pow, hp, hw, one_mul]
  · rintro ⟨p, hp, rfl⟩
    change p ^ 4 = 1 at hp
    refine ⟨p / w, ?_, ?_⟩
    · change (p / w) ^ 4 = 1
      rw [div_pow, hp, hw, div_one]
    · change c + (s * w) * (p / w) = c + s * p
      have he : w * (p / w) = p := (mul_comm _ _).trans (div_mul_cancel₀ _ hw₀)
      rw [mul_assoc, he]

private theorem square_side_pow (k : Fin 4) : Complex.I ^ (k + 1 : Fin 4).val = Complex.I ^ k.val * Complex.I := by
  fin_cases k
  · exact pow_succ _ _
  · exact pow_succ _ _
  · exact pow_succ _ _
  · change Complex.I ^ 0 = Complex.I ^ 3 * Complex.I
    rw [← pow_succ, Complex.I_pow_four, pow_zero]

private theorem chart_edge_segment (c s : ℂ) (hs : s ≠ 0) (k : Fin 4) :
    squareSimilarity c s hs '' sqPoly.edgeSet ℝ k =
      segment ℝ (Complex.equivRealProd (c + s * Complex.I ^ k.val))
        (Complex.equivRealProd (c + (s * Complex.I ^ k.val) * Complex.I)) := by
  rw [Polygon.edgeSet, affineSegment_eq_segment, finRotate_four]
  change (squareSimilarity c s hs).toAffineMap '' segment ℝ (sqV k) (sqV (k + 1)) = _
  rw [image_segment]
  change segment ℝ (squareSimilarity c s hs (sqV k)) (squareSimilarity c s hs (sqV (k + 1))) = _
  simp only [squareSimilarity_apply, sqV_complex, square_side_pow, mul_assoc]

private theorem I_ne_one : Complex.I ≠ 1 := by
  intro h
  have hh := congrArg Complex.re h
  norm_num at hh

private theorem square_across_chart {T : PlaneTiling} (h : T.regularGrid 4)
    (i : T.Cell) {c s : ℂ} (hs : s ≠ 0) (hi : complexVertices (T.tile i) = squareVertices c s)
    (k : Fin 4) :
    ∃ j : T.Cell, j ≠ i ∧
      complexVertices (T.tile j) =
        squareVertices (c + s * Complex.I ^ k.val + (s * Complex.I ^ k.val) * Complex.I) s := by
  let F := squareSimilarity c s hs
  have hf := (regularGrid_four_tile_chart h i hs hi).2
  obtain ⟨a, ha⟩ : ∃ a, (T.tile i).polygon.edgeSet ℝ a = F '' sqPoly.edgeSet ℝ k := by
    have he : (F '' sqPoly.edgeSet ℝ k) ∈ range ((T.tile i).polygon.edgeSet ℝ) :=
      hf.symm ▸ mem_range_self k
    exact he
  obtain ⟨j, b, hji, hab⟩ := h.1 i a
  obtain ⟨r, hr, htiles⟩ := h.2
  obtain ⟨d, t, ht, hvj⟩ := htiles j
  have ht₀ : t ≠ 0 := by
    intro hz
    rw [hz, norm_zero] at ht
    exact hr.ne' ht.symm
  let G := squareSimilarity d t ht₀
  have hg := (regularGrid_four_tile_chart h j ht₀ hvj).2
  obtain ⟨l, hl⟩ : ∃ l, G '' sqPoly.edgeSet ℝ l = (T.tile j).polygon.edgeSet ℝ b := by
    have he : (T.tile j).polygon.edgeSet ℝ b ∈ range (fun l => G '' sqPoly.edgeSet ℝ l) :=
      hg ▸ mem_range_self b
    exact he
  have hseg : F '' sqPoly.edgeSet ℝ k = G '' sqPoly.edgeSet ℝ l :=
    ha.symm.trans (hab.trans hl.symm)
  change squareSimilarity c s hs '' sqPoly.edgeSet ℝ k =
    squareSimilarity d t ht₀ '' sqPoly.edgeSet ℝ l at hseg
  rw [chart_edge_segment, chart_edge_segment] at hseg
  let u := s * Complex.I ^ k.val
  let v := t * Complex.I ^ l.val
  have hu : u ≠ 0 := mul_ne_zero hs (pow_ne_zero _ Complex.I_ne_zero)
  have hv : v ≠ 0 := mul_ne_zero ht₀ (pow_ne_zero _ Complex.I_ne_zero)
  have hn (x y : ℂ) (hy : y ≠ 0) :
      Complex.equivRealProd (x + y) ≠ Complex.equivRealProd (x + y * Complex.I) := by
    intro he
    have h₁ := Complex.equivRealProd.injective he
    have hm : y * (Complex.I - 1) = 0 := by linear_combination -h₁
    exact (mul_ne_zero hy (sub_ne_zero.mpr I_ne_one)) hm
  have hends := segment_endpoints (hn c u hu) (hn d v hv) hseg
  have hpow (m : ℕ) : (Complex.I ^ m) ^ 4 = 1 := by
    rw [← pow_mul, mul_comm m, pow_mul, Complex.I_pow_four, one_pow]
  have hrotU : squareVertices c u = squareVertices c s := squareVertices_rotate c s _ (hpow _)
  have hrotV : squareVertices d v = squareVertices d t := squareVertices_rotate d t _ (hpow _)
  change complexVertices (T.tile j) = squareVertices d t at hvj
  refine ⟨j, hji, ?_⟩
  change complexVertices (T.tile j) = squareVertices (c + u + u * Complex.I) s
  rcases hends with hSame | hFlip
  · have h₁ := Complex.equivRealProd.injective hSame.1
    have h₂ := Complex.equivRealProd.injective hSame.2
    have hmul : (v - u) * (Complex.I - 1) = 0 := by linear_combination h₂ - h₁
    have huv : v = u := sub_eq_zero.mp ((mul_eq_zero.mp hmul).resolve_right (sub_ne_zero.mpr I_ne_one))
    have hdc : d = c := by linear_combination h₁ - huv
    have heq : complexVertices (T.tile j) = complexVertices (T.tile i) := by
      rw [hvj, ← hrotV, hdc, huv, hrotU, hi]
    exfalso
    apply hji
    apply region_injective T
    change (T.tile j).region = (T.tile i).region
    rw [regularGrid_four_region_eq_convexHull h j, regularGrid_four_region_eq_convexHull h i,
      ← image_complexVertices, ← image_complexVertices, heq]
  · have h₁ := Complex.equivRealProd.injective hFlip.1
    have h₂ := Complex.equivRealProd.injective hFlip.2
    have hmul : (v + u) * (Complex.I - 1) = 0 := by linear_combination h₂ - h₁
    have huv : v = -u := eq_neg_of_add_eq_zero_left
      ((mul_eq_zero.mp hmul).resolve_right (sub_ne_zero.mpr I_ne_one))
    have hdc : d = c + u + u * Complex.I := by linear_combination h₁ - huv
    rw [hvj, ← hrotV, huv, show -u = u * (-1) by ring,
      squareVertices_rotate _ _ _ (by norm_num), hdc]
    exact squareVertices_rotate _ _ _ (hpow _)

private def HasSquareAt (T : PlaneTiling) (s c : ℂ) : Prop :=
  ∃ i, complexVertices (T.tile i) = squareVertices c s

private noncomputable def squareSideOffset (s : ℂ) (k : Fin 4) : ℂ :=
  s * Complex.I ^ k.val + (s * Complex.I ^ k.val) * Complex.I

private theorem square_center_step {T : PlaneTiling} (h : T.regularGrid 4)
    {s c : ℂ} (hs : s ≠ 0) (hc : HasSquareAt T s c) (k : Fin 4) :
    HasSquareAt T s (c + squareSideOffset s k) := by
  obtain ⟨i, hi⟩ := hc
  obtain ⟨j, _, hj⟩ := square_across_chart h i hs hi k
  exact ⟨j, by simpa only [squareSideOffset, add_assoc] using hj⟩

private theorem square_offsets (s : ℂ) :
    squareSideOffset s 0 = s * (1 + Complex.I) ∧
    squareSideOffset s 2 = -(s * (1 + Complex.I)) ∧
    squareSideOffset s 3 = s * (1 - Complex.I) ∧
    squareSideOffset s 1 = -(s * (1 - Complex.I)) := by
  have hI : Complex.I * Complex.I = -1 := by simpa only [pow_two] using Complex.I_sq
  refine ⟨?_, ?_, ?_, ?_⟩
  · change s * Complex.I ^ 0 + (s * Complex.I ^ 0) * Complex.I = _
    rw [pow_zero, mul_one]
    ring
  · change s * Complex.I ^ 2 + (s * Complex.I ^ 2) * Complex.I = _
    rw [Complex.I_sq]
    ring
  · change s * Complex.I ^ 3 + (s * Complex.I ^ 3) * Complex.I = _
    rw [Complex.I_pow_three, mul_assoc s (-Complex.I), neg_mul, hI]
    ring
  · change s * Complex.I ^ 1 + (s * Complex.I ^ 1) * Complex.I = _
    rw [pow_one, mul_assoc s Complex.I, hI]
    ring

private def squareCenterTranslationGroup (T : PlaneTiling) (s : ℂ) : AddSubgroup ℂ where
  carrier := { w | ∀ c, HasSquareAt T s (c + w) ↔ HasSquareAt T s c }
  zero_mem' := by simp
  add_mem' {v w} hv hw c := by
    rw [← add_assoc]
    exact (hw (c + v)).trans (hv c)
  neg_mem' {v} hv c := by
    have h := (hv (c + -v)).symm
    simpa only [add_assoc, neg_add_cancel, add_zero] using h

private theorem square_period_generators {T : PlaneTiling} (h : T.regularGrid 4) {s : ℂ} (hs : s ≠ 0) :
    s * (1 + Complex.I) ∈ squareCenterTranslationGroup T s ∧
      s * (1 - Complex.I) ∈ squareCenterTranslationGroup T s := by
  obtain ⟨h₀, h₂, h₃, h₁⟩ := square_offsets s
  have hgen (w : ℂ) (i j : Fin 4) (hi : squareSideOffset s i = w)
      (hj : squareSideOffset s j = -w) : w ∈ squareCenterTranslationGroup T s := by
    intro c
    refine ⟨fun hc => ?_, fun hc => ?_⟩
    · have hstep := square_center_step h hs hc j
      rwa [hj, add_assoc, add_neg_cancel, add_zero] at hstep
    · simpa only [hi] using square_center_step h hs hc i
  exact ⟨hgen _ 0 2 h₀ h₂, hgen _ 3 1 h₃ h₁⟩

private theorem square_center_as_combination (s : ℂ) (i : ℤ × ℤ) :
    s * Complex.equivRealProd.symm (sqCenter i) =
      i.1 • (s * (1 + Complex.I)) + i.2 • (s * (1 - Complex.I)) := by
  have hcenter : Complex.equivRealProd.symm (sqCenter i) =
      (i.1 : ℂ) * (1 + Complex.I) + (i.2 : ℂ) * (1 - Complex.I) := by
    rw [Complex.equivRealProd_symm_apply]
    simp only [sqCenter]
    push_cast
    ring
  rw [hcenter, ← Int.cast_smul_eq_zsmul ℂ i.1, ← Int.cast_smul_eq_zsmul ℂ i.2]
  simp only [smul_eq_mul]
  ring

private theorem square_chart_translate (c s : ℂ) (hs : s ≠ 0) (w : ℂ) (X : Set Plane) :
    squareSimilarity (c + w) s hs '' X =
      (fun p => Complex.equivRealProd w + p) '' (squareSimilarity c s hs '' X) := by
  rw [image_image]
  have he (p : Plane) :
      squareSimilarity (c + w) s hs p = Complex.equivRealProd w + squareSimilarity c s hs p := by
    simp only [squareSimilarity_apply]
    change Complex.equivRealProd (c + w + s * Complex.equivRealProd.symm p) =
      Complex.equivRealProd (w + (c + s * Complex.equivRealProd.symm p))
    congr 1
    abel
  simp only [he]

private theorem square_chart_covers (c s : ℂ) (hs : s ≠ 0) (p : Plane) :
    ∃ i : ℤ × ℤ, p ∈ squareSimilarity (c + s * Complex.equivRealProd.symm (sqCenter i)) s hs '' sqReg := by
  obtain ⟨q, rfl⟩ := (squareSimilarity c s hs).surjective p
  obtain ⟨i, a, ha, hq⟩ := mem_iUnion.mp
    (show q ∈ ⋃ i, sqRegAt i from sqTiling_covers.symm ▸ mem_univ q)
  refine ⟨i, a, ha, ?_⟩
  rw [← hq, shiftHomeo_apply, squareSimilarity_apply, squareSimilarity_apply]
  change Complex.equivRealProd (c + s * Complex.equivRealProd.symm (sqCenter i) +
      s * Complex.equivRealProd.symm a) =
    Complex.equivRealProd (c + s * (Complex.equivRealProd.symm (sqCenter i) + Complex.equivRealProd.symm a))
  congr 1
  ring

theorem regularGrid_four_period_lattice {T : PlaneTiling} (h : T.regularGrid 4) :
    ∃ L : AddSubgroup Plane, (∀ v ∈ L, IsPeriod T v) ∧
      ∃ R : ℝ, ∀ p : Plane, ∃ v ∈ L, dist p v ≤ R := by
  obtain ⟨i, _⟩ := mem_iUnion.mp (show (0 : Plane) ∈ ⋃ i, (T.tile i).region from
    T.covers.symm ▸ mem_univ _)
  obtain ⟨r, hr, htiles⟩ := h.2
  obtain ⟨c, s, hs, hvertices⟩ := htiles i
  have hs₀ : s ≠ 0 := by
    intro hzero
    rw [hzero, norm_zero] at hs
    exact hr.ne' hs.symm
  let Lc := AddSubgroup.zmultiples (s * (1 + Complex.I)) ⊔
    AddSubgroup.zmultiples (s * (1 - Complex.I))
  let toPlane := Complex.equivRealProdAddHom.toAddMonoidHom
  let L := Lc.map toPlane
  have hL : Lc ≤ squareCenterTranslationGroup T s := by
    obtain ⟨ha, hb⟩ := square_period_generators h hs₀
    exact sup_le (AddSubgroup.zmultiples_le.mpr ha) (AddSubgroup.zmultiples_le.mpr hb)
  have hcenter (u : ℤ × ℤ) : s * Complex.equivRealProd.symm (sqCenter u) ∈ Lc := by
    rw [square_center_as_combination]
    exact AddSubgroup.add_mem_sup (AddSubgroup.mem_zmultiples_iff.mpr ⟨u.1, rfl⟩)
      (AddSubgroup.mem_zmultiples_iff.mpr ⟨u.2, rfl⟩)
  have hreal (w : ℂ) (hw : w ∈ Lc) : HasSquareAt T s (c + w) := by
    have hh := hL hw
    change ∀ d, HasSquareAt T s (d + w) ↔ HasSquareAt T s d at hh
    exact (hh c).mpr ⟨i, hvertices⟩
  refine ⟨L, ?_, ?_⟩
  · intro v hv j
    obtain ⟨w, hw, rfl⟩ := AddSubgroup.mem_map.mp hv
    have hint : (_root_.interior (T.tile j).region).Nonempty := by
      rw [← closure_nonempty_iff, (T.tile j).regularRegion]
      exact tile_region_nonempty _
    obtain ⟨p, hp⟩ := hint
    obtain ⟨u, hu⟩ := square_chart_covers c s hs₀ p
    let z := s * Complex.equivRealProd.symm (sqCenter u)
    obtain ⟨j', hj'⟩ := hreal z (hcenter u)
    have hreg := (regularGrid_four_tile_chart h j' hs₀ hj').1
    have hp' : p ∈ (T.tile j').region := hreg.symm ▸ hu
    have hjj' := tile_eq_of_mem_interior_mem hp hp'
    obtain ⟨k, hk⟩ := hreal (z + w) (Lc.add_mem (hcenter u) hw)
    have hreg' := (regularGrid_four_tile_chart h k hs₀ hk).1
    refine ⟨k, ?_⟩
    rw [hjj', hreg', hreg, ← add_assoc, square_chart_translate]
    rfl
  · have hsquare : IsCompact sqReg := Metric.isCompact_of_isClosed_isBounded sqReg_closed sqReg_bounded
    have hbdd : Bornology.IsBounded (squareSimilarity 0 s hs₀ '' sqReg) :=
      (hsquare.image (squareSimilarity 0 s hs₀).continuous_of_finiteDimensional).isBounded
    obtain ⟨R, hR⟩ := hbdd.subset_closedBall (0 : Plane)
    refine ⟨R, fun p => ?_⟩
    obtain ⟨u, hu⟩ := square_chart_covers 0 s hs₀ p
    let z := s * Complex.equivRealProd.symm (sqCenter u)
    refine ⟨toPlane z, AddSubgroup.mem_map.mpr ⟨z, hcenter u, rfl⟩, ?_⟩
    change p ∈ squareSimilarity (0 + z) s hs₀ '' sqReg at hu
    rw [square_chart_translate] at hu
    obtain ⟨q, hq, rfl⟩ := hu
    have hdist : dist q (0 : Plane) ≤ R := hR hq
    change dist (Complex.equivRealProd z + q) (Complex.equivRealProd z) ≤ R
    simpa only [dist_eq_norm, add_sub_cancel_left, sub_zero] using hdist

theorem regularGrid_four_hasMean {T : PlaneTiling} (h : T.regularGrid 4)
    (k : ℕ) (hk : 0 < k) (s : Sampling) : HasMean T s k (spatialAnswer T s k) := by
  obtain ⟨L, hper, hcov⟩ := regularGrid_four_period_lattice h
  obtain ⟨U⟩ := regularGrid_four_uniformTileBounds h
  exact hasMean_spatialAnswer_of_lattice T L hper hcov U k hk s

end MO407222
end MO407222_SquareGrid
section MO407222_HexReference

open Set OMA.S_mo_407222

namespace MO407222

open HexTile

noncomputable def hexToComplex : Plane ≃ₗ[ℝ] ℂ where
  toFun p := ⟨(p.1 + p.2) / 2, (p.1 - p.2) * Real.sqrt 3 / 6⟩
  invFun z := (z.re + Real.sqrt 3 * z.im, z.re - Real.sqrt 3 * z.im)
  left_inv p := by
    have h : Real.sqrt 3 ^ 2 = 3 := Real.sq_sqrt (by norm_num)
    apply Prod.ext
    · change (p.1 + p.2) / 2 + Real.sqrt 3 * ((p.1 - p.2) * Real.sqrt 3 / 6) = p.1
      linear_combination (p.1 - p.2) / 6 * h
    · change (p.1 + p.2) / 2 - Real.sqrt 3 * ((p.1 - p.2) * Real.sqrt 3 / 6) = p.2
      linear_combination -(p.1 - p.2) / 6 * h
  right_inv z := by
    have h : Real.sqrt 3 ^ 2 = 3 := Real.sq_sqrt (by norm_num)
    apply Complex.ext
    · change (z.re + Real.sqrt 3 * z.im + (z.re - Real.sqrt 3 * z.im)) / 2 = z.re
      ring
    · change ((z.re + Real.sqrt 3 * z.im) - (z.re - Real.sqrt 3 * z.im)) * Real.sqrt 3 / 6 = z.im
      linear_combination z.im / 3 * h
  map_add' p q := by
    apply Complex.ext <;>
      simp only [Complex.add_re, Complex.add_im, Prod.fst_add, Prod.snd_add] <;> ring
  map_smul' r p := by
    apply Complex.ext <;>
      simp only [Complex.real_smul, Complex.mul_re, Complex.mul_im, Complex.ofReal_re,
        Complex.ofReal_im, Prod.smul_fst, Prod.smul_snd, smul_eq_mul, RingHom.id_apply] <;> ring

noncomputable def hexRoot : ℂ := ⟨1 / 2, Real.sqrt 3 / 2⟩

theorem hexRoot_sq : hexRoot ^ 2 = hexRoot - 1 := by
  have h : Real.sqrt 3 ^ 2 = 3 := Real.sq_sqrt (by norm_num)
  apply Complex.ext
  · simp only [pow_two, Complex.mul_re, Complex.sub_re, Complex.one_re, hexRoot]
    linear_combination -h / 4
  · simp only [pow_two, Complex.mul_im, Complex.sub_im, Complex.one_im, hexRoot]
    ring

theorem hexRoot_cube : hexRoot ^ 3 = -1 := by
  rw [pow_succ, hexRoot_sq, sub_mul, one_mul, ← pow_two, hexRoot_sq]
  ring

private theorem hexRoot_pow_four : hexRoot ^ 4 = -hexRoot := by
  rw [pow_succ, hexRoot_cube, neg_one_mul]

private theorem hexRoot_pow_five : hexRoot ^ 5 = 1 - hexRoot := by
  rw [pow_succ, hexRoot_pow_four, neg_mul, ← pow_two, hexRoot_sq]
  ring

theorem hexRoot_primitive : IsPrimitiveRoot hexRoot 6 := by
  refine IsPrimitiveRoot.mk_of_lt _ (by decide) ?_ ?_
  · rw [show 6 = 3 * 2 by decide, pow_mul, hexRoot_cube, neg_one_sq]
  · intro k hk hk'
    interval_cases k <;> intro h <;>
      simp only [pow_one, hexRoot_sq, hexRoot_cube, hexRoot_pow_four, hexRoot_pow_five] at h <;>
      have he := congrArg Complex.re h <;>
      norm_num [Complex.sub_re, hexRoot] at he

theorem hexV_toComplex (i : Fin 6) : hexToComplex (hexV i) = hexRoot ^ i.val := by
  have htab (j : Fin 6) :
      hexRoot ^ j.val = ![1, hexRoot, hexRoot - 1, -1, -hexRoot, 1 - hexRoot] j := by
    fin_cases j
    · exact pow_zero _
    · exact pow_one _
    · exact hexRoot_sq
    · exact hexRoot_cube
    · exact hexRoot_pow_four
    · exact hexRoot_pow_five
  rw [htab]
  fin_cases i <;> apply Complex.ext <;>
    norm_num [hexToComplex, hexV, hexRoot, Complex.sub_re, Complex.sub_im] <;> ring

theorem sixthRoots_eq_hexVertices : {z : ℂ | z ^ 6 = 1} = range (fun i => hexToComplex (hexV i)) := by
  ext z
  constructor
  · intro h
    obtain ⟨i, hi, he⟩ := hexRoot_primitive.eq_pow_of_pow_eq_one h
    exact ⟨⟨i, hi⟩, (hexV_toComplex ⟨i, hi⟩).trans he⟩
  · rintro ⟨i, rfl⟩
    change (hexToComplex (hexV i)) ^ 6 = 1
    rw [hexV_toComplex, ← pow_mul, mul_comm i.val, pow_mul, hexRoot_primitive.pow_eq_one, one_pow]

noncomputable def hexSimilarity (c s : ℂ) (hs : s ≠ 0) : Plane ≃ᵃ[ℝ] Plane :=
  hexToComplex.toAffineEquiv.trans (complexSimilarity c s hs)

theorem hexSimilarity_apply (c s : ℂ) (hs : s ≠ 0) (p : Plane) :
    hexSimilarity c s hs p = Complex.equivRealProd (c + s * hexToComplex p) := rfl

theorem hex_vertices_image {t : Tile} {c s : ℂ} (hs : s ≠ 0)
    (hv : range (fun j => Complex.equivRealProd.symm (t.polygon j)) =
      (fun z : ℂ => c + s * z) '' {z : ℂ | z ^ 6 = 1}) :
    range t.polygon = hexSimilarity c s hs '' range hexV := by
  rw [sixthRoots_eq_hexVertices] at hv
  have hh := congrArg (fun C : Set ℂ => Complex.equivRealProd '' C) hv
  rw [← range_comp', image_image, ← range_comp'] at hh
  rw [← range_comp']
  simpa only [Equiv.apply_symm_apply, hexSimilarity_apply] using hh

theorem hex_shift_toComplex (i : ℤ × ℤ) :
    hexToComplex (Tiling.hexShift i) = i.1 • (1 + hexRoot) + i.2 • (2 - hexRoot) := by
  rw [← Int.cast_smul_eq_zsmul ℂ i.1, ← Int.cast_smul_eq_zsmul ℂ i.2]
  apply Complex.ext
  · simp [hexToComplex, Tiling.hexShift, smul_eq_mul, Complex.mul_re, Complex.sub_re, hexRoot]
    ring
  · simp [hexToComplex, Tiling.hexShift, smul_eq_mul, Complex.mul_im, Complex.sub_im, hexRoot]
    ring

theorem hex_chart_covers (c s : ℂ) (hs : s ≠ 0) (p : Plane) :
    ∃ i : ℤ × ℤ, p ∈ hexSimilarity (c + s * hexToComplex (Tiling.hexShift i)) s hs '' hexReg := by
  obtain ⟨q, rfl⟩ := (hexSimilarity c s hs).surjective p
  obtain ⟨i, a, ha, hq⟩ := mem_iUnion.mp
    (show q ∈ ⋃ i, Tiling.hexRegion i from Tiling.hexTiling_covers.symm ▸ mem_univ q)
  refine ⟨i, a, ha, ?_⟩
  rw [← hq, shiftHomeo_apply, hexSimilarity_apply, hexSimilarity_apply, map_add hexToComplex]
  congr 1
  ring

end MO407222
end MO407222_HexReference
section MO407222_HexFinite

namespace MO407222

def HexStoredEdge (f : Fin 6 → Fin 6) (a b : Fin 6) : Prop :=
  ∃ i : Fin 6, (f i = a ∧ f (i + 1) = b) ∨ (f i = b ∧ f (i + 1) = a)

instance (f : Fin 6 → Fin 6) (a b : Fin 6) : Decidable (HexStoredEdge f a b) :=
  inferInstanceAs (Decidable (∃ i : Fin 6, (f i = a ∧ f (i + 1) = b) ∨ (f i = b ∧ f (i + 1) = a)))

def HexChordsAlternate (a b c d : Fin 6) : Prop :=
  (a < c ∧ c < b ∧ b < d) ∨ (c < a ∧ a < d ∧ d < b)

instance (a b c d : Fin 6) : Decidable (HexChordsAlternate a b c d) :=
  inferInstanceAs (Decidable ((a < c ∧ c < b ∧ b < d) ∨ (c < a ∧ a < d ∧ d < b)))

set_option maxRecDepth 16384 in
set_option maxHeartbeats 12000000 in

theorem hex_order_cyclic_or_alternating : ∀ f : Equiv.Perm (Fin 6),
    (∀ a b : Fin 6, HexStoredEdge f a b ↔ a + 1 = b ∨ b + 1 = a) ∨
      ∃ a b c d : Fin 6, HexChordsAlternate a b c d ∧ HexStoredEdge f a b ∧ HexStoredEdge f c d := by
  decide

namespace HexFinite

def hexVInt : Fin 6 → ℤ × ℤ := ![(1, 1), (2, -1), (1, -2), (-1, -1), (-2, 1), (-1, 2)]

def chordX (a b : Fin 6) : ℤ := (hexVInt a).2 - (hexVInt b).2
def chordY (a b : Fin 6) : ℤ := (hexVInt b).1 - (hexVInt a).1
def chordC (a b : Fin 6) : ℤ :=
  (hexVInt a).1 * (hexVInt b).2 - (hexVInt b).1 * (hexVInt a).2

def chordDet (a b c d e f : Fin 6) : ℤ :=
  (chordX c d * chordY e f - chordY c d * chordX e f) * chordC a b +
  (chordX e f * chordY a b - chordY e f * chordX a b) * chordC c d +
  (chordX a b * chordY c d - chordY a b * chordX c d) * chordC e f

set_option maxRecDepth 16384 in
set_option maxHeartbeats 12000000 in
theorem chordDet_zero_only_diameters : ∀ a b c d e f : Fin 6,
    HexChordsAlternate a b c d → e < f → (e, f) ≠ (a, b) → (e, f) ≠ (c, d) →
    chordDet a b c d e f = 0 → b = a + 3 ∧ d = c + 3 ∧ f = e + 3 := by
  decide

def chordVector (a b : Fin 6) : ℤ × ℤ := hexVInt b - hexVInt a

def intDet (u v : ℤ × ℤ) : ℤ := u.1 * v.2 - u.2 * v.1

def crossingDen (a b c d : Fin 6) : ℤ := intDet (chordVector a b) (chordVector c d)

def crossingT (a b c d : Fin 6) : ℚ :=
  intDet (chordVector a c) (chordVector c d) / (crossingDen a b c d : ℚ)

def crossingU (a b c d : Fin 6) : ℚ :=
  intDet (chordVector a c) (chordVector a b) / (crossingDen a b c d : ℚ)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 4000000 in
private theorem crossing_numerators : ∀ a b c d : Fin 6, HexChordsAlternate a b c d →
    let D := crossingDen a b c d
    let N := intDet (chordVector a c) (chordVector c d)
    let M := intDet (chordVector a c) (chordVector a b)
    (0 < N ∧ N < D ∧ 0 < M ∧ M < D ∧ 0 < D) ∨
      (D < N ∧ N < 0 ∧ D < M ∧ M < 0 ∧ D < 0) := by
  decide

theorem crossing_parameters (a b c d : Fin 6) (h : HexChordsAlternate a b c d) :
    crossingDen a b c d ≠ 0 ∧
      (0 < crossingT a b c d ∧ crossingT a b c d < 1) ∧
      (0 < crossingU a b c d ∧ crossingU a b c d < 1) := by
  rcases crossing_numerators a b c d h with ⟨ht, ht', hu, hu', hd⟩ | ⟨ht', ht, hu', hu, hd⟩
  · have hd' : (0 : ℚ) < (crossingDen a b c d : ℚ) := by exact_mod_cast hd
    refine ⟨hd.ne', ⟨div_pos (by exact_mod_cast ht) hd', ?_⟩,
      ⟨div_pos (by exact_mod_cast hu) hd', ?_⟩⟩
    · unfold crossingT
      apply (div_lt_iff₀ hd').2
      rw [one_mul]
      exact_mod_cast ht'
    · unfold crossingU
      apply (div_lt_iff₀ hd').2
      rw [one_mul]
      exact_mod_cast hu'
  · have hd' : (crossingDen a b c d : ℚ) < 0 := by exact_mod_cast hd
    refine ⟨hd.ne, ⟨div_pos_of_neg_of_neg (by exact_mod_cast ht) hd', ?_⟩,
      ⟨div_pos_of_neg_of_neg (by exact_mod_cast hu) hd', ?_⟩⟩
    · unfold crossingT
      apply (div_lt_iff_of_neg hd').2
      rw [one_mul]
      exact_mod_cast ht'
    · unfold crossingU
      apply (div_lt_iff_of_neg hd').2
      rw [one_mul]
      exact_mod_cast hu'

end HexFinite

end MO407222
end MO407222_HexFinite
section MO407222_HexOrder

open Set OMA.S_mo_407222
open scoped Topology

namespace MO407222

open HexTile HexFinite

private theorem hexVInt_cast (i : Fin 6) :
    hexV i = (((hexVInt i).1 : ℝ), ((hexVInt i).2 : ℝ)) := by
  fin_cases i <;> norm_num [hexV, hexVInt]

private theorem point_on_chord_line {a b : Fin 6} {p : Plane}
    (hp : p ∈ segment ℝ (hexV a) (hexV b)) :
    (chordX a b : ℝ) * p.1 + (chordY a b : ℝ) * p.2 + (chordC a b : ℝ) = 0 := by
  rw [segment_eq_image_lineMap] at hp
  obtain ⟨t, _, rfl⟩ := hp
  rw [AffineMap.lineMap_apply_module, hexVInt_cast, hexVInt_cast]
  simp only [Prod.fst_add, Prod.snd_add, Prod.smul_fst, Prod.smul_snd, smul_eq_mul, chordX, chordY, chordC]
  push_cast
  ring

theorem hex_concurrent_chords_are_diameters {a b c d e f : Fin 6} {p : Plane}
    (halt : HexChordsAlternate a b c d) (hef : e < f) (h₁ : (e, f) ≠ (a, b))
    (h₂ : (e, f) ≠ (c, d)) (hp₁ : p ∈ segment ℝ (hexV a) (hexV b))
    (hp₂ : p ∈ segment ℝ (hexV c) (hexV d)) (hp₃ : p ∈ segment ℝ (hexV e) (hexV f)) :
    b = a + 3 ∧ d = c + 3 ∧ f = e + 3 := by
  have h1 := point_on_chord_line hp₁
  have h2 := point_on_chord_line hp₂
  have h3 := point_on_chord_line hp₃
  apply chordDet_zero_only_diameters a b c d e f halt hef h₁ h₂
  have hreal : (chordDet a b c d e f : ℝ) = 0 := by
    unfold chordDet
    push_cast
    linear_combination
      ((chordX c d : ℝ) * (chordY e f : ℝ) - (chordY c d : ℝ) * (chordX e f : ℝ)) * h1 +
      ((chordX e f : ℝ) * (chordY a b : ℝ) - (chordY e f : ℝ) * (chordX a b : ℝ)) * h2 +
      ((chordX a b : ℝ) * (chordY c d : ℝ) - (chordY a b : ℝ) * (chordX c d : ℝ)) * h3
  exact_mod_cast hreal

theorem hex_alternating_chords_cross {a b c d : Fin 6} (halt : HexChordsAlternate a b c d) :
    ∃ p : Plane, p ∈ openSegment ℝ (hexV a) (hexV b) ∧ p ∈ openSegment ℝ (hexV c) (hexV d) ∧
      planeDet (hexV b - hexV a) (hexV d - hexV c) ≠ 0 := by
  obtain ⟨hden, ⟨ht₀, ht₁⟩, ⟨hu₀, hu₁⟩⟩ := crossing_parameters a b c d halt
  let t : ℝ := crossingT a b c d
  let u : ℝ := crossingU a b c d
  have ht : t ∈ Ioo (0 : ℝ) 1 :=
    ⟨by change 0 < (crossingT a b c d : ℝ); exact_mod_cast ht₀,
      by change (crossingT a b c d : ℝ) < 1; exact_mod_cast ht₁⟩
  have hu : u ∈ Ioo (0 : ℝ) 1 :=
    ⟨by change 0 < (crossingU a b c d : ℝ); exact_mod_cast hu₀,
      by change (crossingU a b c d : ℝ) < 1; exact_mod_cast hu₁⟩
  have hd : (crossingDen a b c d : ℝ) ≠ 0 := by exact_mod_cast hden
  have he : AffineMap.lineMap (hexV a) (hexV b) t = AffineMap.lineMap (hexV c) (hexV d) u := by
    rw [AffineMap.lineMap_apply_module', AffineMap.lineMap_apply_module']
    simp only [hexVInt_cast, t, u, crossingT, crossingU, Rat.cast_div, Rat.cast_intCast]
    apply Prod.ext <;>
      simp only [Prod.fst_add, Prod.snd_add, Prod.fst_sub, Prod.snd_sub, Prod.smul_fst, Prod.smul_snd,
        smul_eq_mul] <;>
      field_simp [hd] <;> simp only [crossingDen, chordVector, intDet, Prod.fst_sub, Prod.snd_sub] <;>
      push_cast <;> ring
  refine ⟨AffineMap.lineMap (hexV a) (hexV b) t, lineMap_mem_openSegment ℝ _ _ ht, ?_, ?_⟩
  · rw [he]
    exact lineMap_mem_openSegment ℝ _ _ hu
  · have hde : (crossingDen a b c d : ℝ) = planeDet (hexV b - hexV a) (hexV d - hexV c) := by
      simp only [crossingDen, chordVector, intDet, planeDet, hexVInt_cast, Prod.fst_sub, Prod.snd_sub]
      push_cast
      rfl
    rwa [← hde]

private def lowerEndpoint (f : Fin 6 → Fin 6) (i : Fin 6) : Fin 6 := min (f i) (f (i + 1))
private def upperEndpoint (f : Fin 6 → Fin 6) (i : Fin 6) : Fin 6 := max (f i) (f (i + 1))

private theorem sorted_endpoints_pair (f : Fin 6 → Fin 6) (i : Fin 6) :
    ({lowerEndpoint f i, upperEndpoint f i} : Set (Fin 6)) = {f i, f (i + 1)} := by
  unfold lowerEndpoint upperEndpoint
  rcases le_total (f i) (f (i + 1)) with h | h
  · rw [min_eq_left h, max_eq_right h]
  · rw [min_eq_right h, max_eq_left h, pair_comm]

private theorem sorted_endpoints_injective {f : Fin 6 → Fin 6} (hf : Function.Injective f) :
    Function.Injective (fun i => (lowerEndpoint f i, upperEndpoint f i)) := by
  intro i j h
  have he : ({f i, f (i + 1)} : Set (Fin 6)) = {f j, f (j + 1)} := by
    rw [← sorted_endpoints_pair f i, ← sorted_endpoints_pair f j]
    exact congrArg (fun ab : Fin 6 × Fin 6 => ({ab.1, ab.2} : Set (Fin 6))) h
  have hfirst : f i ∈ ({f j, f (j + 1)} : Set (Fin 6)) := he ▸ (by simp)
  have hsecond : f (i + 1) ∈ ({f j, f (j + 1)} : Set (Fin 6)) := he ▸ (by simp)
  simp only [mem_insert_iff, mem_singleton_iff] at hfirst hsecond
  rcases hfirst with hfirst | hfirst
  · exact hf hfirst
  · rcases hsecond with hsecond | hsecond
    · exact ((by decide : ∀ x y : Fin 6, x = y + 1 → x + 1 ≠ y) i j (hf hfirst) (hf hsecond)).elim
    · exact add_right_cancel (hf hsecond)

private theorem hexStoredEdge_iff_sorted {f : Fin 6 → Fin 6} {a b : Fin 6} (hab : a ≤ b) :
    HexStoredEdge f a b ↔ ∃ i, (lowerEndpoint f i, upperEndpoint f i) = (a, b) := by
  constructor
  · rintro ⟨i, (⟨h₁, h₂⟩ | ⟨h₁, h₂⟩)⟩
    · exact ⟨i, by simp only [lowerEndpoint, upperEndpoint, h₁, h₂, min_eq_left hab, max_eq_right hab]⟩
    · exact ⟨i, by simp only [lowerEndpoint, upperEndpoint, h₁, h₂, min_eq_right hab, max_eq_left hab]⟩
  · rintro ⟨i, hi⟩
    have h₁ := congrArg Prod.fst hi
    have h₂ := congrArg Prod.snd hi
    change min (f i) (f (i + 1)) = a at h₁
    change max (f i) (f (i + 1)) = b at h₂
    refine ⟨i, ?_⟩
    rcases le_total (f i) (f (i + 1)) with h | h
    · rw [min_eq_left h] at h₁
      rw [max_eq_right h] at h₂
      exact Or.inl ⟨h₁, h₂⟩
    · rw [min_eq_right h] at h₁
      rw [max_eq_left h] at h₂
      exact Or.inr ⟨h₂, h₁⟩

private theorem sorted_segment_eq (f : Fin 6 → Fin 6) (i : Fin 6) :
    segment ℝ (hexV (lowerEndpoint f i)) (hexV (upperEndpoint f i)) =
      segment ℝ (hexV (f i)) (hexV (f (i + 1))) := by
  unfold lowerEndpoint upperEndpoint
  rcases le_total (f i) (f (i + 1)) with h | h
  · rw [min_eq_left h, max_eq_right h]
  · rw [min_eq_right h, max_eq_left h, segment_symm]

private theorem HexChordsAlternate.ordered {a b c d : Fin 6} (h : HexChordsAlternate a b c d) :
    a < b ∧ c < d := by
  rcases h with ⟨h₁, h₂, h₃⟩ | ⟨h₁, h₂, h₃⟩
  · exact ⟨h₁.trans h₂, h₂.trans h₃⟩
  · exact ⟨h₂.trans h₃, h₁.trans h₂⟩

theorem hex_disk_alternating_requires_three_diameters {f : Fin 6 → Fin 6} (hf : Function.Injective f)
    {K : Set Plane} (disk : Nonempty (K ≃ₜ ↥(windowBox 1))) (hreg : closure (_root_.interior K) = K)
    (hfront : frontier K = ⋃ i : Fin 6, segment ℝ (hexV (f i)) (hexV (f (i + 1))))
    {a b c d : Fin 6} (halt : HexChordsAlternate a b c d)
    (hab : HexStoredEdge f a b) (hcd : HexStoredEdge f c d) :
    ∃ e g : Fin 6, e < g ∧ HexStoredEdge f e g ∧ (e, g) ≠ (a, b) ∧ (e, g) ≠ (c, d) ∧
      b = a + 3 ∧ d = c + 3 ∧ g = e + 3 := by
  let low := lowerEndpoint f
  let high := upperEndpoint f
  obtain ⟨i, hi⟩ := (hexStoredEdge_iff_sorted (le_of_lt halt.ordered.1)).1 hab
  obtain ⟨j, hj⟩ := (hexStoredEdge_iff_sorted (le_of_lt halt.ordered.2)).1 hcd
  obtain ⟨p, hp₁, hp₂, hdet⟩ := hex_alternating_chords_cross halt
  change (low i, high i) = (a, b) at hi
  change (low j, high j) = (c, d) at hj
  have hfront' : frontier K = ⋃ k : Fin 6, segment ℝ (hexV (low k)) (hexV (high k)) := by
    simpa only [low, high, sorted_segment_eq] using hfront
  have hia : low i = a := congrArg Prod.fst hi
  have hib : high i = b := congrArg Prod.snd hi
  have hjc : low j = c := congrArg Prod.fst hj
  have hjd : high j = d := congrArg Prod.snd hj
  have hp₁' : p ∈ openSegment ℝ (hexV (low i)) (hexV (high i)) := by
    rwa [hia, hib]
  have hp₂' : p ∈ openSegment ℝ (hexV (low j)) (hexV (high j)) := by
    rwa [hjc, hjd]
  have hdet' : planeDet (hexV (high i) - hexV (low i)) (hexV (high j) - hexV (low j)) ≠ 0 := by
    rwa [hia, hib, hjc, hjd]
  have hthird : ∃ k, k ≠ i ∧ k ≠ j ∧ p ∈ segment ℝ (hexV (low k)) (hexV (high k)) := by
    by_contra hnone
    apply disk_frontier_not_isolated_crossing disk hreg _ _ hfront' i j p hp₁' hp₂' hdet'
    intro k hk
    by_contra! he
    exact hnone ⟨k, he.1, he.2, hk⟩
  obtain ⟨k, hki, hkj, hp₃⟩ := hthird
  have he : low k < high k := by
    change min (f k) (f (k + 1)) < max (f k) (f (k + 1))
    have hn : f k ≠ f (k + 1) := hf.ne ((by decide : ∀ i : Fin 6, i ≠ i + 1) k)
    rcases lt_or_gt_of_ne hn with hl | hl
    · rwa [min_eq_left hl.le, max_eq_right hl.le]
    · rwa [min_eq_right hl.le, max_eq_left hl.le]
  have hpair₁ : (low k, high k) ≠ (a, b) :=
    fun e => hki (sorted_endpoints_injective hf (e.trans hi.symm))
  have hpair₂ : (low k, high k) ≠ (c, d) :=
    fun e => hkj (sorted_endpoints_injective hf (e.trans hj.symm))
  exact ⟨low k, high k, he, (hexStoredEdge_iff_sorted he.le).2 ⟨k, rfl⟩,
    hpair₁, hpair₂, hex_concurrent_chords_are_diameters halt he hpair₁ hpair₂
      (openSegment_subset_segment _ _ _ hp₁) (openSegment_subset_segment _ _ _ hp₂) hp₃⟩

private theorem sorted_diameter_cases : ∀ a b : Fin 6, a < b → b = a + 3 →
    (a = 0 ∧ b = 3) ∨ (a = 1 ∧ b = 4) ∨ (a = 2 ∧ b = 5) := by decide

theorem hex_disk_cyclic_or_three_diameters (f : Equiv.Perm (Fin 6)) {K : Set Plane}
    (disk : Nonempty (K ≃ₜ ↥(windowBox 1))) (hreg : closure (_root_.interior K) = K)
    (hfront : frontier K = ⋃ i : Fin 6, segment ℝ (hexV (f i)) (hexV (f (i + 1)))) :
    (∀ a b : Fin 6, HexStoredEdge f a b ↔ a + 1 = b ∨ b + 1 = a) ∨
      (HexStoredEdge f 0 3 ∧ HexStoredEdge f 1 4 ∧ HexStoredEdge f 2 5) := by
  rcases hex_order_cyclic_or_alternating f with h | ⟨a, b, c, d, halt, hab, hcd⟩
  · exact Or.inl h
  · right
    obtain ⟨e, g, heg, hedge, he₁, he₂, hdiam₁, hdiam₂, hdiam₃⟩ :=
      hex_disk_alternating_requires_three_diameters f.injective disk hreg hfront halt hab hcd
    have hne : (a, b) ≠ (c, d) := by
      intro eq
      have heq : a = c := congrArg Prod.fst eq
      rcases halt with ⟨h, _, _⟩ | ⟨h, _, _⟩ <;> simp [heq] at h
    have h₁ := sorted_diameter_cases a b halt.ordered.1 hdiam₁
    have h₂ := sorted_diameter_cases c d halt.ordered.2 hdiam₂
    have h₃ := sorted_diameter_cases e g heg hdiam₃
    clear halt hdiam₁ hdiam₂ hdiam₃
    rcases h₁ with (⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩) <;>
      rcases h₂ with (⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩) <;>
      rcases h₃ with (⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩) <;>
      first | exact ⟨by assumption, by assumption, by assumption⟩ | contradiction

private theorem hex_non_diameter_constant : ∀ a b : Fin 6, a ≠ b → b ≠ a + 3 →
    chordC a b ≠ 0 := by decide

private theorem hexV_opposite (i : Fin 6) : hexV (i + 3) = -hexV i := by
  have hInt : ∀ i : Fin 6, hexVInt (i + 3) = -hexVInt i := by decide
  rw [hexVInt_cast, hexVInt_cast, hInt]
  simp

private theorem origin_in_open_diameter (i : Fin 6) :
    (0 : Plane) ∈ openSegment ℝ (hexV i) (hexV (i + 3)) := by
  have h := lineMap_mem_openSegment ℝ (hexV i) (hexV (i + 3))
    (show (1 / 2 : ℝ) ∈ Ioo 0 1 from by norm_num)
  have hz : AffineMap.lineMap (hexV i) (hexV (i + 3)) (1 / 2 : ℝ) = 0 := by
    rw [AffineMap.lineMap_apply_module, hexV_opposite]
    module
  exact hz ▸ h

private theorem diameter_segment_cases (a : Fin 6) :
    segment ℝ (hexV a) (hexV (a + 3)) = segment ℝ (hexV 0) (hexV 3) ∨
    segment ℝ (hexV a) (hexV (a + 3)) = segment ℝ (hexV 1) (hexV 4) ∨
    segment ℝ (hexV a) (hexV (a + 3)) = segment ℝ (hexV 2) (hexV 5) := by
  fin_cases a
  · exact Or.inl rfl
  · exact Or.inr (Or.inl rfl)
  · exact Or.inr (Or.inr rfl)
  · exact Or.inl (segment_symm ℝ _ _)
  · exact Or.inr (Or.inl (segment_symm ℝ _ _))
  · exact Or.inr (Or.inr (segment_symm ℝ _ _))

theorem hex_three_diameters_local {K : Set Plane} {f : Fin 6 → Fin 6} (hf : Function.Injective f)
    (hfront : frontier K = ⋃ i : Fin 6, segment ℝ (hexV (f i)) (hexV (f (i + 1))))
    (h₀ : HexStoredEdge f 0 3) (h₁ : HexStoredEdge f 1 4) (h₂ : HexStoredEdge f 2 5) :
    ∃ δ > 0, ∀ q ∈ Metric.ball (0 : Plane) δ, q ∈ frontier K ↔
      q ∈ range (fun t : ℝ => t • (hexV 3 - hexV 0)) ∨
      q ∈ range (fun t : ℝ => t • (hexV 4 - hexV 1)) ∨
      q ∈ range (fun t : ℝ => t • (hexV 5 - hexV 2)) := by
  let E := ⋃ i : {i : Fin 6 // f (i + 1) ≠ f i + 3}, segment ℝ (hexV (f i)) (hexV (f (i + 1)))
  have hE : IsClosed E := isClosed_iUnion_of_finite fun _ => planar_segment_isClosed _ _
  have hzE : (0 : Plane) ∉ E := by
    intro hz
    obtain ⟨k, hk⟩ := mem_iUnion.mp hz
    have hne := hf.ne ((by decide : ∀ i : Fin 6, i ≠ i + 1) k)
    have hconst := point_on_chord_line hk
    simp only [Prod.fst_zero, Prod.snd_zero, mul_zero, zero_add] at hconst
    exact hex_non_diameter_constant _ _ hne k.property (Int.cast_eq_zero.mp hconst)
  have hnear (i : Fin 6) : ∃ δ > 0, ∀ q ∈ Metric.ball (0 : Plane) δ,
      q ∈ segment ℝ (hexV i) (hexV (i + 3)) ↔ q ∈ range (fun t : ℝ => t • (hexV (i + 3) - hexV i)) := by
    have hn : i ≠ i + 3 := (by decide : ∀ i : Fin 6, i ≠ i + 3) i
    simpa only [zero_add] using segment_agrees_with_line_near_interior (hexV_injective.ne hn)
      (origin_in_open_diameter i)
  obtain ⟨r₀, hr₀, hline₀⟩ := hnear 0
  obtain ⟨r₁, hr₁, hline₁⟩ := hnear 1
  obtain ⟨r₂, hr₂, hline₂⟩ := hnear 2
  have hN : Metric.ball (0 : Plane) r₀ ∩ Metric.ball 0 r₁ ∩ Metric.ball 0 r₂ ∩ Eᶜ ∈ 𝓝 (0 : Plane) :=
    Filter.inter_mem
      (Filter.inter_mem (Filter.inter_mem (Metric.ball_mem_nhds _ hr₀) (Metric.ball_mem_nhds _ hr₁))
        (Metric.ball_mem_nhds _ hr₂)) (hE.isOpen_compl.mem_nhds hzE)
  obtain ⟨δ, hδ, hball⟩ := Metric.mem_nhds_iff.mp hN
  refine ⟨δ, hδ, ?_⟩
  intro q hq
  obtain ⟨⟨⟨hq₀, hq₁⟩, hq₂⟩, hqE⟩ := hball hq
  have e₀ := hline₀ q hq₀
  have e₁ := hline₁ q hq₁
  have e₂ := hline₂ q hq₂
  change q ∈ segment ℝ (hexV 0) (hexV 3) ↔ q ∈ range (fun t : ℝ => t • (hexV 3 - hexV 0)) at e₀
  change q ∈ segment ℝ (hexV 1) (hexV 4) ↔ q ∈ range (fun t : ℝ => t • (hexV 4 - hexV 1)) at e₁
  change q ∈ segment ℝ (hexV 2) (hexV 5) ↔ q ∈ range (fun t : ℝ => t • (hexV 5 - hexV 2)) at e₂
  rw [hfront, ← e₀, ← e₁, ← e₂]
  constructor
  · intro h
    obtain ⟨i, hi⟩ := mem_iUnion.mp h
    have hd : f (i + 1) = f i + 3 := by
      by_contra hn
      exact hqE (mem_iUnion.mpr ⟨⟨i, hn⟩, hi⟩)
    rw [hd] at hi
    rcases diameter_segment_cases (f i) with ho | ho | ho
    · exact Or.inl (ho ▸ hi)
    · exact Or.inr (Or.inl (ho ▸ hi))
    · exact Or.inr (Or.inr (ho ▸ hi))
  · have hmem {a b : Fin 6} (he : HexStoredEdge f a b) (hp : q ∈ segment ℝ (hexV a) (hexV b)) :
        q ∈ ⋃ i : Fin 6, segment ℝ (hexV (f i)) (hexV (f (i + 1))) := by
      rcases he with ⟨i, ⟨ha, hb⟩ | ⟨ha, hb⟩⟩
      · exact mem_iUnion.mpr ⟨i, show q ∈ segment ℝ (hexV (f i)) (hexV (f (i + 1))) by rwa [ha, hb]⟩
      · exact mem_iUnion.mpr ⟨i, show q ∈ segment ℝ (hexV (f i)) (hexV (f (i + 1))) by
          rwa [ha, hb, segment_symm]⟩
    rintro (ho | ho | ho)
    · exact hmem h₀ ho
    · exact hmem h₁ ho
    · exact hmem h₂ ho

private theorem range_smul_neg (u : Plane) :
    range (fun t : ℝ => t • (-u)) = range (fun t : ℝ => t • u) := by
  ext p
  constructor
  · rintro ⟨t, rfl⟩
    exact ⟨-t, by change (-t) • u = t • (-u); rw [neg_smul, smul_neg]⟩
  · rintro ⟨t, rfl⟩
    exact ⟨-t, by change (-t) • (-u) = t • u; rw [neg_smul, smul_neg, neg_neg]⟩

theorem hex_disk_cyclic (f : Equiv.Perm (Fin 6)) {K : Set Plane}
    (disk : Nonempty (K ≃ₜ ↥(windowBox 1))) (hreg : closure (_root_.interior K) = K)
    (hfront : frontier K = ⋃ i : Fin 6, segment ℝ (hexV (f i)) (hexV (f (i + 1)))) :
    ∀ a b : Fin 6, HexStoredEdge f a b ↔ a + 1 = b ∨ b + 1 = a := by
  rcases hex_disk_cyclic_or_three_diameters f disk hreg hfront with h | ⟨h₀, h₁, h₂⟩
  · exact h
  · exfalso
    obtain ⟨r, hr, hloc⟩ := hex_three_diameters_local f.injective hfront h₀ h₁ h₂
    let u : Plane := (2, 2)
    let v : Plane := (-4, 2)
    have hd : planeDet u v ≠ 0 := by norm_num [planeDet, u, v]
    have h30 : hexV 3 - hexV 0 = -u := by
      rw [show hexV 3 = (-1, -1) from rfl, show hexV 0 = (1, 1) from rfl]
      apply Prod.ext <;> norm_num [u]
    have h41 : hexV 4 - hexV 1 = v := by
      rw [show hexV 4 = (-2, 1) from rfl, show hexV 1 = (2, -1) from rfl]
      apply Prod.ext <;> norm_num [v]
    have h52 : hexV 5 - hexV 2 = u + v := by
      rw [show hexV 5 = (-1, 2) from rfl, show hexV 2 = (1, -2) from rfl]
      apply Prod.ext <;> norm_num [u, v]
    apply disk_frontier_not_three_lines disk hreg u v hd hr
    intro q hq
    rw [← range_smul_neg u, ← h30, ← h52, ← h41]
    exact hloc q hq

private theorem hex_frontier_cyclic_eq {f : Fin 6 → Fin 6}
    (hf : ∀ a b : Fin 6, HexStoredEdge f a b ↔ a + 1 = b ∨ b + 1 = a) :
    (⋃ i : Fin 6, segment ℝ (hexV (f i)) (hexV (f (i + 1)))) = frontier hexReg := by
  rw [hexReg_boundary, Polygon.boundary]
  simp only [Polygon.edgeSet, hexPoly, affineSegment_eq_segment, hexV_rot]
  apply Subset.antisymm
  · intro p hp
    obtain ⟨i, hi⟩ := mem_iUnion.mp hp
    have h := (hf _ _).mp ⟨i, Or.inl ⟨rfl, rfl⟩⟩
    rcases h with h | h
    · exact mem_iUnion.mpr ⟨f i, by rwa [h]⟩
    · exact mem_iUnion.mpr ⟨f (i + 1), by rwa [h, segment_symm]⟩
  · intro p hp
    obtain ⟨i, hi⟩ := mem_iUnion.mp hp
    obtain ⟨j, h | h⟩ := (hf i (i + 1)).mpr (Or.inl rfl)
    · exact mem_iUnion.mpr ⟨j, by rwa [h.1, h.2]⟩
    · exact mem_iUnion.mpr ⟨j, by rwa [h.1, h.2, segment_symm]⟩

theorem hex_reference_region_of_frontier (f : Equiv.Perm (Fin 6)) {K : Set Plane}
    (disk : Nonempty (K ≃ₜ ↥(windowBox 1))) (hreg : closure (_root_.interior K) = K)
    (hcompact : IsCompact K)
    (hfront : frontier K = ⋃ i : Fin 6, segment ℝ (hexV (f i)) (hexV (f (i + 1)))) :
    K = hexReg := by
  have hne : K.Nonempty := by
    obtain ⟨e⟩ := disk
    have hz : (0 : Plane) ∈ windowBox 1 := by norm_num [windowBox, Prod.le_def]
    exact ⟨(e.symm ⟨0, hz⟩ : K), (e.symm ⟨0, hz⟩).property⟩
  exact eq_of_frontier_eq_of_convex hcompact.isClosed hreg hcompact.isBounded hne
    hexReg_closed hexReg_convex ⟨0, hexReg_zero_mem_interior⟩ hexReg_bounded hexReg_closure_interior
    (hfront.trans (hex_frontier_cyclic_eq (hex_disk_cyclic f disk hreg hfront)))

theorem hexReg_eq_convexHull : hexReg = convexHull ℝ (range hexV) := by
  let C := convexHull ℝ (range hexV)
  have hC : Convex ℝ C := convex_convexHull ℝ _
  have hvertices : range hexV ⊆ hexReg := by
    rintro _ ⟨i, rfl⟩
    exact hexV_mem i
  have hface : frontier hexReg ⊆ C := by
    intro p hp
    rw [hexReg_boundary, Polygon.boundary] at hp
    obtain ⟨i, hp⟩ := mem_iUnion.mp hp
    apply hC.segment_subset (subset_convexHull ℝ _ (mem_range_self i))
      (subset_convexHull ℝ _ (mem_range_self (finRotate 6 i)))
    simpa only [Polygon.edgeSet, hexPoly, affineSegment_eq_segment] using hp
  have hextreme : hexReg.extremePoints ℝ ⊆ frontier hexReg := by
    intro p hp
    exact ⟨subset_closure (extremePoints_subset hp), fun hi =>
      disjoint_left.mp (disjoint_interior_extremePoints _) hi hp⟩
  have hK : IsCompact hexReg := Metric.isCompact_of_isClosed_isBounded hexReg_closed hexReg_bounded
  have hclosedC : IsClosed C := ((finite_range hexV).isCompact_convexHull ℝ).isClosed
  refine Subset.antisymm ?_ (convexHull_min hvertices hexReg_convex)
  rw [← closure_convexHull_extremePoints hK hexReg_convex]
  exact closure_minimal (convexHull_min (hextreme.trans hface) hC) hclosedC

private theorem normalized_hexagon (t : Tile) (hn : t.sideCount = 6)
    (hcompact : IsCompact t.region) (F : Plane ≃ᵃ[ℝ] Plane)
    (hV : range t.polygon = F '' range hexV) :
    t.region = F '' hexReg ∧
      range (t.polygon.edgeSet ℝ) = range (fun j => F '' hexPoly.edgeSet ℝ j) := by
  obtain ⟨n, hn', p, hp, hg, region, disk, hreg, hboundary⟩ := t
  change n = 6 at hn
  subst n
  change range p = F '' range hexV at hV
  change region = F '' hexReg ∧ range (p.edgeSet ℝ) = range (fun j => F '' hexPoly.edgeSet ℝ j)
  let e := F.toContinuousAffineEquiv.toHomeomorph
  let K := e.symm '' region
  have hf (i : Fin 6) : ∃ j, F (hexV j) = p i := by
    have hi : p i ∈ F '' range hexV := hV ▸ mem_range_self i
    obtain ⟨p', ⟨j, rfl⟩, h⟩ := hi
    exact ⟨j, h⟩
  choose f hf using hf
  have hfinj : Function.Injective f := by
    intro i j hij
    exact hp ((hf i).symm.trans ((congrArg (fun k => F (hexV k)) hij).trans (hf j)))
  let perm := Equiv.ofBijective f ⟨hfinj, Finite.injective_iff_surjective.mp hfinj⟩
  have hnorm (i : Fin 6) : F.symm (p i) = hexV (f i) := by
    rw [← hf i, F.symm_apply_apply]
  have hmap (i : Fin 6) :
      e.symm '' p.edgeSet ℝ i = segment ℝ (hexV (f i)) (hexV (f (i + 1))) := by
    rw [Polygon.edgeSet, affineSegment_eq_segment, finRotate_six]
    change F.symm.toAffineMap '' segment ℝ (p i) (p (i + 1)) = _
    rw [image_segment]
    exact congrArg₂ (segment ℝ) (hnorm i) (hnorm (i + 1))
  have hfront : frontier K = ⋃ i : Fin 6, segment ℝ (hexV (perm i)) (hexV (perm (i + 1))) := by
    rw [← e.symm.image_frontier, hboundary, Polygon.boundary, image_iUnion]
    exact congrArg (fun g : Fin 6 → Set Plane => ⋃ i, g i) (funext hmap)
  have hKdisk : Nonempty (K ≃ₜ ↥(windowBox 1)) := by
    obtain ⟨E⟩ := disk
    exact ⟨(e.symm.image region).symm.trans E⟩
  have hKreg : closure (_root_.interior K) = K := by
    rw [← e.symm.image_interior, ← e.symm.image_closure, hreg]
  have hK := hex_reference_region_of_frontier perm hKdisk hKreg (hcompact.image e.symm.continuous) hfront
  have hcycle : ∀ a b : Fin 6, HexStoredEdge f a b ↔ a + 1 = b ∨ b + 1 = a :=
    hex_disk_cyclic perm hKdisk hKreg hfront
  have hcancel (U : Set Plane) : e '' (e.symm '' U) = U := by
    rw [image_image]
    simp
  have hstandard (i : Fin 6) : hexPoly.edgeSet ℝ i = segment ℝ (hexV i) (hexV (i + 1)) := by
    rw [Polygon.edgeSet, finRotate_six, affineSegment_eq_segment]
    rfl
  refine ⟨(hcancel region).symm.trans (congrArg (fun X : Set Plane => e '' X) hK), ?_⟩
  ext U
  constructor
  · rintro ⟨i, rfl⟩
    have ho := (hcycle (f i) (f (i + 1))).mp ⟨i, Or.inl ⟨rfl, rfl⟩⟩
    obtain ⟨j, hj⟩ : ∃ j, e.symm '' p.edgeSet ℝ i = hexPoly.edgeSet ℝ j := by
      rcases ho with ho | ho
      · exact ⟨f i, by rw [hmap, hstandard, ho]⟩
      · exact ⟨f (i + 1), by rw [hmap, hstandard, ho, segment_symm]⟩
    exact ⟨j, (congrArg (fun X : Set Plane => e '' X) hj.symm).trans (hcancel _)⟩
  · rintro ⟨j, rfl⟩
    obtain ⟨i, hi⟩ := (hcycle j (j + 1)).mpr (Or.inl rfl)
    have hm : e.symm '' p.edgeSet ℝ i = hexPoly.edgeSet ℝ j := by
      rw [hmap, hstandard]
      rcases hi with hi | hi
      · rw [hi.1, hi.2]
      · rw [hi.1, hi.2, segment_symm]
    exact ⟨i, (hcancel _).symm.trans (congrArg (fun X : Set Plane => e '' X) hm)⟩

theorem regularGrid_six_tile_chart {T : PlaneTiling} (h : T.regularGrid 6)
    (i : T.Cell) {c s : ℂ} (hs : s ≠ 0)
    (hv : range (fun j => Complex.equivRealProd.symm ((T.tile i).polygon j)) =
      (fun z : ℂ => c + s * z) '' {z : ℂ | z ^ 6 = 1}) :
    (T.tile i).region = hexSimilarity c s hs '' hexReg ∧
      range ((T.tile i).polygon.edgeSet ℝ) =
        range (fun j => hexSimilarity c s hs '' hexPoly.edgeSet ℝ j) :=
  normalized_hexagon (T.tile i) (regularGrid_sideCount (by decide) h i) (region_isCompact T i) _
    (hex_vertices_image hs hv)

theorem regularGrid_six_region_eq_convexHull {T : PlaneTiling} (h : T.regularGrid 6)
    (i : T.Cell) : (T.tile i).region = convexHull ℝ (range (T.tile i).polygon) := by
  obtain ⟨r, hr, htiles⟩ := h.2
  obtain ⟨c, s, hs, hv⟩ := htiles i
  have hs₀ : s ≠ 0 := by
    intro hz
    rw [hz, norm_zero] at hs
    exact hr.ne' hs.symm
  have hregion := (regularGrid_six_tile_chart h i hs₀ hv).1
  rw [hregion, hexReg_eq_convexHull, hex_vertices_image hs₀ hv]
  exact (hexSimilarity c s hs₀).toAffineMap.image_convexHull _

theorem regularGrid_six_uniformTileBounds {T : PlaneTiling} (h : T.regularGrid 6) :
    Nonempty (UniformTileBounds T) :=
  regularGrid_uniformTileBounds_of_convexHull (by decide) h (regularGrid_six_region_eq_convexHull h)

end MO407222
end MO407222_HexOrder
section MO407222_RegularPeriods

open Set OMA.S_mo_407222

namespace MO407222

def tileComplexVertices (t : Tile) : Set ℂ :=
  range (fun j => Complex.equivRealProd.symm (t.polygon j))

theorem image_tileComplexVertices (t : Tile) :
    Complex.equivRealProd '' tileComplexVertices t = range t.polygon := by
  rw [tileComplexVertices, ← range_comp']
  simp only [Equiv.apply_symm_apply]

def rootChartVertices (n : ℕ) (c s : ℂ) : Set ℂ :=
  (fun z => c + s * z) '' {z : ℂ | z ^ n = 1}

theorem rootChartVertices_rotate (n : ℕ) (hn : n ≠ 0) (c s w : ℂ) (hw : w ^ n = 1) :
    rootChartVertices n c (s * w) = rootChartVertices n c s := by
  have hw₀ : w ≠ 0 := by
    intro h
    rw [h, zero_pow hn] at hw
    exact zero_ne_one hw
  ext z
  constructor
  · rintro ⟨p, hp, rfl⟩
    change p ^ n = 1 at hp
    refine ⟨w * p, ?_, by ring⟩
    change (w * p) ^ n = 1
    rw [mul_pow, hp, hw, one_mul]
  · rintro ⟨p, hp, rfl⟩
    change p ^ n = 1 at hp
    refine ⟨p / w, ?_, ?_⟩
    · change (p / w) ^ n = 1
      rw [div_pow, hp, hw, div_one]
    · change c + (s * w) * (p / w) = c + s * p
      have he : w * (p / w) = p := (mul_comm _ _).trans (div_mul_cancel₀ _ hw₀)
      rw [mul_assoc, he]

theorem complex_chart_edge_center {c d u v ζ : ℂ} (hu : u ≠ 0) (hv : v ≠ 0) (hζ : ζ ≠ 1)
    (hseg : segment ℝ (Complex.equivRealProd (c + u)) (Complex.equivRealProd (c + u * ζ)) =
      segment ℝ (Complex.equivRealProd (d + v)) (Complex.equivRealProd (d + v * ζ))) :
    (d = c ∧ v = u) ∨ (d = c + u + u * ζ ∧ v = -u) := by
  have hn (x y : ℂ) (hy : y ≠ 0) :
      Complex.equivRealProd (x + y) ≠ Complex.equivRealProd (x + y * ζ) := by
    intro he
    have h₁ := Complex.equivRealProd.injective he
    have hm : y * (ζ - 1) = 0 := by linear_combination -h₁
    exact (mul_ne_zero hy (sub_ne_zero.mpr hζ)) hm
  rcases segment_endpoints (hn c u hu) (hn d v hv) hseg with ⟨h₁, h₂⟩ | ⟨h₁, h₂⟩
  · have he₁ := Complex.equivRealProd.injective h₁
    have he₂ := Complex.equivRealProd.injective h₂
    have hm : (v - u) * (ζ - 1) = 0 := by linear_combination he₂ - he₁
    have huv : v = u := sub_eq_zero.mp ((mul_eq_zero.mp hm).resolve_right (sub_ne_zero.mpr hζ))
    exact Or.inl ⟨by linear_combination he₁ - huv, huv⟩
  · have he₁ := Complex.equivRealProd.injective h₁
    have he₂ := Complex.equivRealProd.injective h₂
    have hm : (v + u) * (ζ - 1) = 0 := by linear_combination he₂ - he₁
    have huv : v = -u :=
      eq_neg_of_add_eq_zero_left ((mul_eq_zero.mp hm).resolve_right (sub_ne_zero.mpr hζ))
    exact Or.inr ⟨by linear_combination he₁ - huv, huv⟩

def centerTranslationGroup (P : ℂ → Prop) : AddSubgroup ℂ where
  carrier := { w | ∀ c, P (c + w) ↔ P c }
  zero_mem' := by simp
  add_mem' {v w} hv hw c := by
    rw [← add_assoc]
    exact (hw (c + v)).trans (hv c)
  neg_mem' {v} hv c := by
    have h := (hv (c + -v)).symm
    simpa only [add_assoc, neg_add_cancel, add_zero] using h

theorem centerTranslationGroup_mem {P : ℂ → Prop} (w : ℂ)
    (hplus : ∀ c, P c → P (c + w)) (hminus : ∀ c, P c → P (c + -w)) :
    w ∈ centerTranslationGroup P := by
  intro c
  refine ⟨fun h => ?_, hplus c⟩
  simpa only [add_assoc, add_neg_cancel, add_zero] using hminus (c + w) h

theorem period_lattice_of_complex_chart (T : PlaneTiling) (Lc : AddSubgroup ℂ)
    (R : ℂ → Set Plane) (c : ℂ)
    (hshift : ∀ d w : ℂ, R (d + w) = (fun p => Complex.equivRealProd w + p) '' R d)
    (hreal : ∀ w ∈ Lc, ∃ i, (T.tile i).region = R (c + w))
    (hcover : ∀ d : ℂ, ∀ p : Plane, ∃ w ∈ Lc, p ∈ R (d + w))
    (hbdd : Bornology.IsBounded (R 0)) :
    ∃ L : AddSubgroup Plane, (∀ v ∈ L, IsPeriod T v) ∧
      ∃ R : ℝ, ∀ p : Plane, ∃ v ∈ L, dist p v ≤ R := by
  let toPlane := Complex.equivRealProdAddHom.toAddMonoidHom
  let L := Lc.map toPlane
  refine ⟨L, ?_, ?_⟩
  · intro v hv j
    obtain ⟨w, hw, rfl⟩ := AddSubgroup.mem_map.mp hv
    have hint : (_root_.interior (T.tile j).region).Nonempty := by
      rw [← closure_nonempty_iff, (T.tile j).regularRegion]
      exact tile_region_nonempty _
    obtain ⟨p, hp⟩ := hint
    obtain ⟨z, hz, hpz⟩ := hcover c p
    obtain ⟨j', hj'⟩ := hreal z hz
    have hp' : p ∈ (T.tile j').region := hj'.symm ▸ hpz
    have hjj' := tile_eq_of_mem_interior_mem hp hp'
    obtain ⟨k, hk⟩ := hreal (z + w) (Lc.add_mem hz hw)
    refine ⟨k, ?_⟩
    rw [hjj', hk, hj', ← add_assoc, hshift]
    rfl
  · obtain ⟨r, hr⟩ := hbdd.subset_closedBall (0 : Plane)
    refine ⟨r, fun p => ?_⟩
    obtain ⟨w, hw, hp⟩ := hcover 0 p
    refine ⟨toPlane w, AddSubgroup.mem_map.mpr ⟨w, hw, rfl⟩, ?_⟩
    rw [hshift] at hp
    obtain ⟨q, hq, rfl⟩ := hp
    have hdist : dist q (0 : Plane) ≤ r := hr hq
    change dist (Complex.equivRealProd w + q) (Complex.equivRealProd w) ≤ r
    simpa only [dist_eq_norm, add_sub_cancel_left, sub_zero] using hdist

end MO407222
end MO407222_RegularPeriods
section MO407222_HexPeriods

open Set OMA.S_mo_407222

namespace MO407222

open HexTile

private theorem hex_side_pow (k : Fin 6) :
    hexRoot ^ (k + 1 : Fin 6).val = hexRoot ^ k.val * hexRoot := by
  fin_cases k
  · exact pow_succ _ _
  · exact pow_succ _ _
  · exact pow_succ _ _
  · exact pow_succ _ _
  · exact pow_succ _ _
  · change hexRoot ^ 0 = hexRoot ^ 5 * hexRoot
    rw [← pow_succ, hexRoot_primitive.pow_eq_one, pow_zero]

private theorem hexChart_edge_segment (c s : ℂ) (hs : s ≠ 0) (k : Fin 6) :
    hexSimilarity c s hs '' hexPoly.edgeSet ℝ k =
      segment ℝ (Complex.equivRealProd (c + s * hexRoot ^ k.val))
        (Complex.equivRealProd (c + (s * hexRoot ^ k.val) * hexRoot)) := by
  rw [Polygon.edgeSet, affineSegment_eq_segment, finRotate_six]
  change (hexSimilarity c s hs).toAffineMap '' segment ℝ (hexV k) (hexV (k + 1)) = _
  rw [image_segment]
  change segment ℝ (hexSimilarity c s hs (hexV k)) (hexSimilarity c s hs (hexV (k + 1))) = _
  simp only [hexSimilarity_apply, hexV_toComplex, hex_side_pow, mul_assoc]

private theorem hex_across_chart {T : PlaneTiling} (h : T.regularGrid 6)
    (i : T.Cell) {c s : ℂ} (hs : s ≠ 0) (hi : tileComplexVertices (T.tile i) = rootChartVertices 6 c s)
    (k : Fin 6) :
    ∃ j : T.Cell, j ≠ i ∧ tileComplexVertices (T.tile j) =
        rootChartVertices 6 (c + s * hexRoot ^ k.val + (s * hexRoot ^ k.val) * hexRoot) s := by
  let F := hexSimilarity c s hs
  have hf := (regularGrid_six_tile_chart h i hs hi).2
  obtain ⟨a, ha⟩ : ∃ a, (T.tile i).polygon.edgeSet ℝ a = F '' hexPoly.edgeSet ℝ k := by
    have he : (F '' hexPoly.edgeSet ℝ k) ∈ range ((T.tile i).polygon.edgeSet ℝ) :=
      hf.symm ▸ mem_range_self k
    exact he
  obtain ⟨j, b, hji, hab⟩ := h.1 i a
  obtain ⟨r, hr, htiles⟩ := h.2
  obtain ⟨d, t, ht, hvj⟩ := htiles j
  have ht₀ : t ≠ 0 := by
    intro hz
    rw [hz, norm_zero] at ht
    exact hr.ne' ht.symm
  let G := hexSimilarity d t ht₀
  have hg := (regularGrid_six_tile_chart h j ht₀ hvj).2
  obtain ⟨l, hl⟩ : ∃ l, G '' hexPoly.edgeSet ℝ l = (T.tile j).polygon.edgeSet ℝ b := by
    have he : (T.tile j).polygon.edgeSet ℝ b ∈ range (fun l => G '' hexPoly.edgeSet ℝ l) :=
      hg ▸ mem_range_self b
    exact he
  have hseg : hexSimilarity c s hs '' hexPoly.edgeSet ℝ k =
      hexSimilarity d t ht₀ '' hexPoly.edgeSet ℝ l := ha.symm.trans (hab.trans hl.symm)
  rw [hexChart_edge_segment, hexChart_edge_segment] at hseg
  let u := s * hexRoot ^ k.val
  let v := t * hexRoot ^ l.val
  have hroot₀ : hexRoot ≠ 0 := by
    intro hzero
    have hreal := congrArg Complex.re hzero
    norm_num [hexRoot] at hreal
  have hroot₁ : hexRoot ≠ 1 := by
    intro hone
    have hreal := congrArg Complex.re hone
    norm_num [hexRoot] at hreal
  have hpow (m : ℕ) : (hexRoot ^ m) ^ 6 = 1 := by
    rw [← pow_mul, mul_comm m, pow_mul, hexRoot_primitive.pow_eq_one, one_pow]
  have hrotU : rootChartVertices 6 c u = rootChartVertices 6 c s :=
    rootChartVertices_rotate 6 (by decide) c s _ (hpow _)
  have hrotV : rootChartVertices 6 d v = rootChartVertices 6 d t :=
    rootChartVertices_rotate 6 (by decide) d t _ (hpow _)
  have hcenters := complex_chart_edge_center
    (mul_ne_zero hs (pow_ne_zero k.val hroot₀)) (mul_ne_zero ht₀ (pow_ne_zero l.val hroot₀)) hroot₁ hseg
  change (d = c ∧ v = u) ∨ (d = c + u + u * hexRoot ∧ v = -u) at hcenters
  change tileComplexVertices (T.tile j) = rootChartVertices 6 d t at hvj
  refine ⟨j, hji, ?_⟩
  change tileComplexVertices (T.tile j) = rootChartVertices 6 (c + u + u * hexRoot) s
  rcases hcenters with ⟨hdc, hvu⟩ | ⟨hdc, hvu⟩
  · have heq : tileComplexVertices (T.tile j) = tileComplexVertices (T.tile i) := by
      rw [hvj, ← hrotV, hdc, hvu, hrotU, hi]
    exfalso
    apply hji
    apply region_injective T
    change (T.tile j).region = (T.tile i).region
    rw [regularGrid_six_region_eq_convexHull h j, regularGrid_six_region_eq_convexHull h i,
      ← image_tileComplexVertices, ← image_tileComplexVertices, heq]
  · rw [hvj, ← hrotV, hvu, show -u = u * (-1) by ring,
      rootChartVertices_rotate 6 (by decide) _ _ _ (by norm_num), hdc]
    exact rootChartVertices_rotate 6 (by decide) _ _ _ (hpow _)

private def HasHexAt (T : PlaneTiling) (s c : ℂ) : Prop :=
  ∃ i, tileComplexVertices (T.tile i) = rootChartVertices 6 c s

private noncomputable def hexSideOffset (s : ℂ) (k : Fin 6) : ℂ :=
  s * hexRoot ^ k.val + (s * hexRoot ^ k.val) * hexRoot

private theorem hex_center_step {T : PlaneTiling} (h : T.regularGrid 6)
    {s c : ℂ} (hs : s ≠ 0) (hc : HasHexAt T s c) (k : Fin 6) :
    HasHexAt T s (c + hexSideOffset s k) := by
  obtain ⟨i, hi⟩ := hc
  obtain ⟨j, _, hj⟩ := hex_across_chart h i hs hi k
  exact ⟨j, by simpa only [hexSideOffset, add_assoc] using hj⟩

private theorem hex_offsets (s : ℂ) :
    hexSideOffset s 0 = s * (1 + hexRoot) ∧ hexSideOffset s 3 = -(s * (1 + hexRoot)) ∧
      hexSideOffset s 5 = s * (2 - hexRoot) ∧ hexSideOffset s 2 = -(s * (2 - hexRoot)) := by
  have h₄ : hexRoot ^ 4 = -hexRoot := by rw [pow_succ, hexRoot_cube, neg_one_mul]
  have h₅ : hexRoot ^ 5 = 1 - hexRoot := by
    rw [pow_succ, h₄, neg_mul, ← pow_two, hexRoot_sq]
    ring
  refine ⟨?_, ?_, ?_, ?_⟩
  · change s * hexRoot ^ 0 + (s * hexRoot ^ 0) * hexRoot = _
    rw [pow_zero]
    ring
  · change s * hexRoot ^ 3 + (s * hexRoot ^ 3) * hexRoot = _
    rw [hexRoot_cube]
    ring
  · change s * hexRoot ^ 5 + (s * hexRoot ^ 5) * hexRoot = _
    rw [mul_assoc s, ← pow_succ, hexRoot_primitive.pow_eq_one, h₅]
    ring
  · change s * hexRoot ^ 2 + (s * hexRoot ^ 2) * hexRoot = _
    rw [mul_assoc s, ← pow_succ, hexRoot_cube, hexRoot_sq]
    ring

private theorem hex_period_generators {T : PlaneTiling} (h : T.regularGrid 6) {s : ℂ} (hs : s ≠ 0) :
    s * (1 + hexRoot) ∈ centerTranslationGroup (HasHexAt T s) ∧
      s * (2 - hexRoot) ∈ centerTranslationGroup (HasHexAt T s) := by
  obtain ⟨h₀, h₃, h₅, h₂⟩ := hex_offsets s
  have hgen (w : ℂ) (i j : Fin 6) (hi : hexSideOffset s i = w)
      (hj : hexSideOffset s j = -w) : w ∈ centerTranslationGroup (HasHexAt T s) :=
    centerTranslationGroup_mem w
      (fun _ hc => by simpa only [hi] using hex_center_step h hs hc i)
      (fun _ hc => by simpa only [hj] using hex_center_step h hs hc j)
  exact ⟨hgen _ 0 3 h₀ h₃, hgen _ 5 2 h₅ h₂⟩

private theorem hexChart_translate (c s : ℂ) (hs : s ≠ 0) (w : ℂ) :
    hexSimilarity (c + w) s hs '' hexReg =
      (fun p => Complex.equivRealProd w + p) '' (hexSimilarity c s hs '' hexReg) := by
  rw [image_image]
  have he (p : Plane) :
      hexSimilarity (c + w) s hs p = Complex.equivRealProd w + hexSimilarity c s hs p := by
    simp only [hexSimilarity_apply]
    change Complex.equivRealProd (c + w + s * hexToComplex p) =
      Complex.equivRealProd (w + (c + s * hexToComplex p))
    congr 1
    abel
  simp only [he]

theorem regularGrid_six_period_lattice {T : PlaneTiling} (h : T.regularGrid 6) :
    ∃ L : AddSubgroup Plane, (∀ v ∈ L, IsPeriod T v) ∧
      ∃ R : ℝ, ∀ p : Plane, ∃ v ∈ L, dist p v ≤ R := by
  obtain ⟨i, _⟩ := mem_iUnion.mp (show (0 : Plane) ∈ ⋃ i, (T.tile i).region from
    T.covers.symm ▸ mem_univ _)
  obtain ⟨r, hr, htiles⟩ := h.2
  obtain ⟨c, s, hs, hverts⟩ := htiles i
  have hs₀ : s ≠ 0 := by
    intro hz
    rw [hz, norm_zero] at hs
    exact hr.ne' hs.symm
  let L := AddSubgroup.zmultiples (s * (1 + hexRoot)) ⊔
    AddSubgroup.zmultiples (s * (2 - hexRoot))
  have hL : L ≤ centerTranslationGroup (HasHexAt T s) := by
    obtain ⟨ha, hb⟩ := hex_period_generators h hs₀
    exact sup_le (AddSubgroup.zmultiples_le.mpr ha) (AddSubgroup.zmultiples_le.mpr hb)
  let R (d : ℂ) := hexSimilarity d s hs₀ '' hexReg
  apply period_lattice_of_complex_chart T L R c (fun d w => hexChart_translate d s hs₀ w)
  · intro w hw
    have hh := hL hw
    change ∀ d, HasHexAt T s (d + w) ↔ HasHexAt T s d at hh
    obtain ⟨j, hj⟩ := (hh c).mpr ⟨i, hverts⟩
    exact ⟨j, (regularGrid_six_tile_chart h j hs₀ hj).1⟩
  · intro d p
    obtain ⟨u, hu⟩ := hex_chart_covers d s hs₀ p
    refine ⟨s * hexToComplex (Tiling.hexShift u), ?_, hu⟩
    have he : s * hexToComplex (Tiling.hexShift u) =
        u.1 • (s * (1 + hexRoot)) + u.2 • (s * (2 - hexRoot)) := by
      rw [hex_shift_toComplex, ← Int.cast_smul_eq_zsmul ℂ u.1, ← Int.cast_smul_eq_zsmul ℂ u.2,
        ← Int.cast_smul_eq_zsmul ℂ u.1, ← Int.cast_smul_eq_zsmul ℂ u.2]
      simp only [smul_eq_mul]
      ring
    rw [he]
    exact AddSubgroup.add_mem_sup (AddSubgroup.mem_zmultiples_iff.mpr ⟨u.1, rfl⟩)
      (AddSubgroup.mem_zmultiples_iff.mpr ⟨u.2, rfl⟩)
  · have hcompact : IsCompact hexReg := Metric.isCompact_of_isClosed_isBounded hexReg_closed hexReg_bounded
    exact (hcompact.image (hexSimilarity 0 s hs₀).continuous_of_finiteDimensional).isBounded

theorem regularGrid_six_hasMean {T : PlaneTiling} (h : T.regularGrid 6)
    (k : ℕ) (hk : 0 < k) (s : Sampling) : HasMean T s k (spatialAnswer T s k) := by
  obtain ⟨L, hper, hcov⟩ := regularGrid_six_period_lattice h
  obtain ⟨U⟩ := regularGrid_six_uniformTileBounds h
  exact hasMean_spatialAnswer_of_lattice T L hper hcov U k hk s

end MO407222
end MO407222_HexPeriods

open OMA.S_mo_407222

theorem OMA.solution : OMA.R_mo_407222_R1.H1 := by
  intro T hT k hk s
  rcases hT with hT | hT | hT
  · exact MO407222.regularGrid_four_hasMean hT k hk s
  · exact MO407222.regularGrid_three_hasMean hT k hk s
  · exact MO407222.regularGrid_six_hasMean hT k hk s
