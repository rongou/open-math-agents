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

section Grid

open Finset

end Grid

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

open Set OMA.S_mo_407222 MO407222

theorem OMA.solution : OMA.R_mo_407222_R1.H3 := by
  intro T hBounds hRep k hk s
  obtain ⟨a, b, center, ha, hb, hcenter⟩ := hBounds
  obtain ⟨c, hc, hcopy⟩ := hRep
  let U : UniformTileBounds T := ⟨a, b, ha, hb, center, fun i => (hcenter i).1,
    fun i => (hcenter i).2⟩
  apply spatialAnswer_of_linearlyRepetitive T U _ k hk s
  refine ⟨c, hc, ?_⟩
  intro A B σ hσ hA hw hh
  obtain ⟨u, hL, hR, hB, hT, htiles⟩ := hcopy A.left A.right A.bottom A.top
    B.left B.right B.bottom B.top σ hσ hA.1 hA.2.1 hA.2.2.1 hA.2.2.2 hw hh
  exact ⟨u, ⟨hL, hR, hB, hT⟩,
    fun i hi => htiles i ((mem_containedTiles T A i).mp hi)⟩
