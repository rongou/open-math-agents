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

def openRegion (B : Rectangle) : Set (ℝ × ℝ) :=
  Ioo B.left B.right ×ˢ Ioo B.bottom B.top

def Fits (A B : Rectangle) : Prop :=
  B.left ≤ A.left ∧ A.right ≤ B.right ∧ B.bottom ≤ A.bottom ∧ A.top ≤ B.top

def AtScale (B : Rectangle) (s : ℝ) : Prop :=
  s ≤ B.width ∧ B.width ≤ 2*s ∧ s ≤ B.height ∧ B.height ≤ 2*s

noncomputable def translate (B : Rectangle) (v : ℝ × ℝ) : Rectangle :=
  ⟨B.left+v.1, B.right+v.1, B.bottom+v.2, B.top+v.2,
    by linarith [B.width_pos], by linarith [B.height_pos]⟩

end Rectangle

end MO407222
end MO407222_Boxes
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

end MO407222.Square
end MO407222_Square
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

theorem mem_interior_of_mem_of_not_frontier {K : Set X} {x : X}
    (hxK : x ∈ K) (hxf : x ∉ frontier K) : x ∈ _root_.interior K := by
  by_contra h
  exact hxf ⟨subset_closure hxK, h⟩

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

end MO407222
end MO407222_Jordan
section MO407222_Regular

open Set OMA.S_mo_407222
open scoped Topology

namespace MO407222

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
section MO407222_TileTopology

open Set OMA.S_mo_407222
open scoped Topology Affine

namespace MO407222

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

end MO407222
end MO407222_TileTopology
section MO407222_FiniteFrontiers

open Set OMA.S_mo_407222

namespace MO407222

def segmentLine (a b : Plane) : Plane →ᵃ[ℝ] ℝ :=
  (((b.1 - a.1) • LinearMap.snd ℝ ℝ ℝ -
    (b.2 - a.2) • LinearMap.fst ℝ ℝ ℝ).toAffineMap).comp
      (AffineEquiv.constVAdd ℝ Plane (-a)).toAffineMap

theorem segmentLine_apply (a b p : Plane) :
    segmentLine a b p = (b.1 - a.1) * (p.2 - a.2) - (b.2 - a.2) * (p.1 - a.1) := by
  change (b.1 - a.1) * ((-a).2 + p.2) - (b.2 - a.2) * ((-a).1 + p.1) = _
  simp only [Prod.fst_neg, Prod.snd_neg]
  ring

theorem segmentLine_eq_zero_of_mem {a b p : Plane} (hp : p ∈ segment ℝ a b) :
    segmentLine a b p = 0 := by
  rw [segment_eq_image_lineMap] at hp
  obtain ⟨t, _, rfl⟩ := hp
  have ha : segmentLine a b a = 0 := by rw [segmentLine_apply]; ring
  have hb : segmentLine a b b = 0 := by rw [segmentLine_apply]; ring
  rw [AffineMap.apply_lineMap, ha, hb, AffineMap.lineMap_apply_module, smul_zero, smul_zero, add_zero]

theorem dense_off_segmentLine {a b : Plane} (hab : a ≠ b) :
    Dense {p : Plane | segmentLine a b p ≠ 0} := by
  have hsurj : Function.Surjective (segmentLine a b) := by
    intro y
    by_cases hx : b.1 = a.1
    · have hy : b.2 - a.2 ≠ 0 := sub_ne_zero.mpr fun h => hab (Prod.ext hx h).symm
      refine ⟨(a.1 - y / (b.2 - a.2), a.2), ?_⟩
      rw [segmentLine_apply]
      change (b.1 - a.1) * (a.2 - a.2) -
          (b.2 - a.2) * (a.1 - y / (b.2 - a.2) - a.1) = _
      rw [show a.1 - y / (b.2 - a.2) - a.1 = -(y / (b.2 - a.2)) by ring,
        sub_self, mul_zero, zero_sub, mul_neg, neg_neg, mul_comm (b.2 - a.2), div_mul_cancel₀ _ hy]
    · have hx' := sub_ne_zero.mpr hx
      refine ⟨(a.1, a.2 + y / (b.1 - a.1)), ?_⟩
      rw [segmentLine_apply]
      change (b.1 - a.1) * (a.2 + y / (b.1 - a.1) - a.2) -
          (b.2 - a.2) * (a.1 - a.1) = _
      rw [add_sub_cancel_left, sub_self, mul_zero, sub_zero, mul_comm (b.1 - a.1),
        div_mul_cancel₀ _ hx']
  have hopen := (segmentLine a b).isOpenMap (segmentLine a b).continuous_of_finiteDimensional hsurj
  apply dense_iff_inter_open.mpr
  intro U hU hne
  obtain ⟨_, hy, x, hx, rfl⟩ := (dense_compl_singleton (0 : ℝ)).exists_mem_open
    (hopen U hU) (hne.image _)
  exact ⟨x, hx, hy⟩

theorem uniform_innerRadius_of_finite_frontiers {ι : Type*} [Fintype ι]
    (f : ι → Plane →ᵃ[ℝ] ℝ)
    (hdense : ∀ i, Dense {p : Plane | f i p ≠ 0}) :
    ∃ r : ℝ, 0 < r ∧ ∀ K : Set Plane, IsClosed K → (_root_.interior K).Nonempty →
      frontier K ⊆ ⋃ i, {p : Plane | f i p = 0} →
      ∃ c : Plane, Metric.ball c r ⊆ _root_.interior K := by
  classical
  let C (σ : ι → Bool) : Set Plane :=
    ⋂ i, f i ⁻¹' (if σ i then Ioi 0 else Iio 0)
  have hCopen (σ : ι → Bool) : IsOpen (C σ) := by
    apply isOpen_iInter_of_finite
    intro i
    apply IsOpen.preimage (f i).continuous_of_finiteDimensional
    split_ifs <;> first | exact isOpen_Ioi | exact isOpen_Iio
  have hCconv (σ : ι → Bool) : Convex ℝ (C σ) := by
    apply convex_iInter
    intro i
    apply Convex.affine_preimage
    split_ifs <;> first | exact convex_Ioi _ | exact convex_Iio _
  have hCball (σ : ι → Bool) : ∃ c r, 0 < r ∧
      ((C σ).Nonempty → Metric.ball c r ⊆ C σ) := by
    by_cases h : (C σ).Nonempty
    · obtain ⟨c, hc⟩ := h
      obtain ⟨r, hr, hsub⟩ := Metric.mem_nhds_iff.mp ((hCopen σ).mem_nhds hc)
      exact ⟨c, r, hr, fun _ => hsub⟩
    · exact ⟨0, 1, zero_lt_one, fun h' => (h h').elim⟩
  choose center radius hpos hball using hCball
  have hn : (Finset.univ : Finset (ι → Bool)).Nonempty := ⟨fun _ => false, Finset.mem_univ _⟩
  let r := Finset.univ.inf' hn radius
  have hr : 0 < r := by
    dsimp [r]
    rw [Finset.lt_inf'_iff]
    exact fun σ _ => hpos σ
  refine ⟨r, hr, ?_⟩
  intro K hK hInt hfront
  have hd : Dense (⋂ i, {p : Plane | f i p ≠ 0}) :=
    dense_iInter_of_isOpen (fun i =>
      (isClosed_eq (f i).continuous_of_finiteDimensional continuous_const).isOpen_compl) hdense
  obtain ⟨x, hnz, hx⟩ := hd.exists_mem_open isOpen_interior hInt
  let σ (i : ι) : Bool := decide (0 < f i x)
  have hxC : x ∈ C σ := by
    apply mem_iInter.mpr
    intro i
    have hne : f i x ≠ 0 := mem_iInter.mp hnz i
    change f i x ∈ (if σ i then Ioi 0 else Iio 0)
    rcases lt_or_gt_of_ne hne with hi | hi
    · simpa [σ, not_lt_of_ge hi.le] using hi
    · simp [σ, hi]
  have hdis : Disjoint (C σ) (frontier K) := by
    rw [disjoint_left]
    intro p hp hpf
    obtain ⟨i, hzero⟩ := mem_iUnion.mp (hfront hpf)
    have hm := mem_iInter.mp hp i
    change f i p = 0 at hzero
    change f i p ∈ (if σ i then Ioi 0 else Iio 0) at hm
    cases hi : σ i <;> simp [hi, hzero] at hm
  have hsub : C σ ⊆ K := by
    rcases chamber_inside_or_outside hK (hCconv σ).isPreconnected hdis with h | h
    · exact h
    · exact (disjoint_left.mp h hxC (interior_subset hx)).elim
  have hrσ : r ≤ radius σ := Finset.inf'_le radius (Finset.mem_univ σ)
  exact ⟨center σ, (Metric.ball_subset_ball hrσ).trans
    ((hball σ ⟨x, hxC⟩).trans (interior_maximal hsub (hCopen σ)))⟩

theorem subset_closedBall_of_frontier_subset {K : Set Plane} (hK : IsCompact K)
    (c : Plane) {r : ℝ} (hr : 0 < r) (hfront : frontier K ⊆ Metric.closedBall c r) :
    K ⊆ Metric.closedBall c r := by
  let P := Metric.closedBall c r
  have hPint : (_root_.interior P).Nonempty :=
    ⟨c, interior_maximal Metric.ball_subset_closedBall Metric.isOpen_ball (Metric.mem_ball_self hr)⟩
  have hC : IsPreconnected Pᶜ :=
    isPreconnected_compl_of_convex (convex_closedBall c r) hPint Metric.isBounded_closedBall
  have hdis : Disjoint Pᶜ (frontier K) := by
    rw [disjoint_left]
    exact fun _ hx hxf => hx (hfront hxf)
  obtain ⟨R, hR⟩ := hK.isBounded.subset_closedBall c
  let t := max r R + 1
  let p : Plane := c + (t, 0)
  have ht : 0 < t := by dsimp [t]; linarith [le_max_left r R]
  have hdist : dist p c = t := by
    rw [dist_eq_norm]
    change ‖c + (t, 0) - c‖ = t
    rw [add_sub_cancel_left, Prod.norm_def]
    simp only [Real.norm_eq_abs, abs_of_pos ht, abs_zero, max_eq_left ht.le]
  have hpP : p ∈ Pᶜ := by
    change ¬ dist p c ≤ r
    rw [hdist]
    dsimp [t]
    linarith [le_max_left r R]
  have hpK : p ∉ K := by
    intro hp
    have hle : dist p c ≤ R := hR hp
    rw [hdist] at hle
    dsimp [t] at hle
    linarith [le_max_right r R]
  rcases chamber_inside_or_outside hK.isClosed hC hdis with h | h
  · exact (hpK (h hpP)).elim
  · intro x hx
    by_contra hxp
    exact disjoint_left.mp h hxp hx

end MO407222
end MO407222_FiniteFrontiers
section MO407222_PenroseGeometry

open Set OMA.S_mo_407222

namespace MO407222

noncomputable def penroseAxis (kite : Bool) : ℝ :=
  if kite then Real.goldenRatio else 1

noncomputable def penroseWingX : ℝ := Real.goldenRatio ^ 2 / 2

noncomputable def penroseWingY : ℝ :=
  Real.sqrt (Real.goldenRatio ^ 2 - penroseWingX ^ 2)

theorem penroseAxis_pos (kite : Bool) : 0 < penroseAxis kite := by
  cases kite
  · exact zero_lt_one
  · exact Real.goldenRatio_pos

theorem penroseWingY_pos : 0 < penroseWingY := by
  have hφ := Real.goldenRatio_pos
  have h₁ : 0 < Real.goldenRatio - penroseWingX := by
    unfold penroseWingX
    nlinarith [mul_pos hφ (sub_pos.mpr Real.goldenRatio_lt_two)]
  have h₂ : 0 < Real.goldenRatio + penroseWingX := by unfold penroseWingX; positivity
  exact Real.sqrt_pos.2 (by nlinarith [mul_pos h₁ h₂])

theorem penroseWingY_sq :
    penroseWingY ^ 2 = Real.goldenRatio ^ 2 - penroseWingX ^ 2 := by
  have h : 0 < Real.goldenRatio ^ 2 - penroseWingX ^ 2 := by
    by_contra! hn
    have hz : penroseWingY = 0 := Real.sqrt_eq_zero_of_nonpos hn
    exact (ne_of_gt penroseWingY_pos) hz
  exact Real.sq_sqrt h.le

noncomputable def penroseVertex (kite reflected : Bool) : Fin 4 → Plane :=
  ![0, (penroseWingX, if reflected then -penroseWingY else penroseWingY),
    (penroseAxis kite, 0), (penroseWingX, if reflected then penroseWingY else -penroseWingY)]

@[simp] theorem penroseVertex_zero (kite reflected : Bool) : penroseVertex kite reflected 0 = 0 := rfl

@[simp] theorem penroseVertex_one (kite reflected : Bool) : penroseVertex kite reflected 1 =
    (penroseWingX, if reflected then -penroseWingY else penroseWingY) := rfl

@[simp] theorem penroseVertex_two (kite reflected : Bool) : penroseVertex kite reflected 2 =
    (penroseAxis kite, 0) := rfl

@[simp] theorem penroseVertex_three (kite reflected : Bool) : penroseVertex kite reflected 3 =
    (penroseWingX, if reflected then penroseWingY else -penroseWingY) := rfl

private theorem axis_width_eq (kite : Bool) :
    penroseAxis kite * Real.goldenRatio ^ 2 =
      Real.goldenRatio ^ 2 + penroseAxis kite ^ 2 - 1 := by
  cases kite
  · simp [penroseAxis]
  · simp only [penroseAxis, if_true]
    linear_combination (Real.goldenRatio - 1) * Real.goldenRatio_sq

private theorem penrose_wing_coordinates (kite : Bool) {z : ℂ}
    (h₁ : Complex.normSq z = Real.goldenRatio ^ 2)
    (h₂ : Complex.normSq (z - (penroseAxis kite : ℂ)) = 1) :
    z.re = penroseWingX ∧ z.im ^ 2 = penroseWingY ^ 2 := by
  have h₁' := h₁
  rw [Complex.normSq_apply] at h₁'
  rw [Complex.normSq_apply, Complex.sub_re, Complex.sub_im, Complex.ofReal_re, Complex.ofReal_im,
    sub_zero] at h₂
  have hre : z.re = penroseWingX := by
    apply mul_left_cancel₀ (penroseAxis_pos kite).ne'
    unfold penroseWingX
    nlinarith only [h₁', h₂, axis_width_eq kite]
  refine ⟨hre, ?_⟩
  rw [penroseWingY_sq]
  rw [hre] at h₁'
  nlinarith only [h₁']

private theorem penrose_four_point_chart (kite : Bool) {short : ℝ} (hshort : 0 < short)
    {A B C D : Plane} (hne : B ≠ D)
    (hab : planeDistSq A B = (Real.goldenRatio * short) ^ 2)
    (hbc : planeDistSq B C = short ^ 2) (hcd : planeDistSq C D = short ^ 2)
    (hda : planeDistSq D A = (Real.goldenRatio * short) ^ 2)
    (hac : planeDistSq A C = (penroseAxis kite * short) ^ 2) :
    ∃ (reflected : Bool) (center scale : ℂ) (hs₀ : scale ≠ 0), ‖scale‖ = short ∧
      cartesianSimilarity center scale hs₀ (penroseVertex kite reflected 0) = A ∧
      cartesianSimilarity center scale hs₀ (penroseVertex kite reflected 1) = B ∧
      cartesianSimilarity center scale hs₀ (penroseVertex kite reflected 2) = C ∧
      cartesianSimilarity center scale hs₀ (penroseVertex kite reflected 3) = D := by
  let z := Complex.equivRealProd.symm
  let a := z A
  let s := (z C - a) / (penroseAxis kite : ℂ)
  have haxis : (penroseAxis kite : ℂ) ≠ 0 := by exact_mod_cast (penroseAxis_pos kite).ne'
  have hcomm (p q : Plane) : planeDistSq p q = planeDistSq q p := by
    unfold planeDistSq
    ring
  have hCA : Complex.normSq (z C - a) = (penroseAxis kite * short) ^ 2 := by
    change Complex.normSq (Complex.equivRealProd.symm C - Complex.equivRealProd.symm A) = _
    rw [normSq_cartesian_sub, hcomm C A, hac]
  have hss : Complex.normSq s = short ^ 2 := by
    rw [show s = (z C - a) / (penroseAxis kite : ℂ) from rfl, Complex.normSq_div,
      hCA, Complex.normSq_ofReal, mul_pow, pow_two (penroseAxis kite), mul_comm]
    exact mul_div_cancel_right₀ _ (mul_ne_zero (penroseAxis_pos kite).ne' (penroseAxis_pos kite).ne')
  have hs : ‖s‖ = short :=
    (sq_eq_sq₀ (norm_nonneg _) hshort.le).mp ((Complex.normSq_eq_norm_sq s).symm.trans hss)
  have hs₀ : s ≠ 0 := by intro h; rw [h, norm_zero] at hs; exact hshort.ne' hs.symm
  let Z (p : Plane) := (z p - a) / s
  have hA : Z A = 0 := by simp [Z, a]
  have hC : Z C = (penroseAxis kite : ℂ) := by
    change (z C - a) / s = _
    rw [div_eq_iff hs₀, mul_comm, show s = (z C - a) / (penroseAxis kite : ℂ) from rfl,
      div_mul_cancel₀ _ haxis]
  have hnorm (p q : Plane) : Complex.normSq (Z p - Z q) = planeDistSq p q / short ^ 2 := by
    change Complex.normSq ((z p - a) / s - (z q - a) / s) = _
    rw [← sub_div, sub_sub_sub_cancel_right, Complex.normSq_div, normSq_cartesian_sub, hss]
  have hlong (p : Plane) (hp : planeDistSq p A = (Real.goldenRatio * short) ^ 2) :
      Complex.normSq (Z p) = Real.goldenRatio ^ 2 := by
    have h := hnorm p A
    rw [hA, sub_zero, hp, mul_pow, mul_div_cancel_right₀ _ (pow_ne_zero _ hshort.ne')] at h
    exact h
  have hclose (p : Plane) (hp : planeDistSq p C = short ^ 2) :
      Complex.normSq (Z p - (penroseAxis kite : ℂ)) = 1 := by
    rw [← hC, hnorm, hp, div_self (pow_ne_zero _ hshort.ne')]
  obtain ⟨hBr, hBi⟩ := penrose_wing_coordinates kite
    (hlong B ((hcomm B A).trans hab)) (hclose B hbc)
  obtain ⟨hDr, hDi⟩ := penrose_wing_coordinates kite
    (hlong D hda) (hclose D ((hcomm D C).trans hcd))
  have hreconstruct (p : Plane) :
      cartesianSimilarity a s hs₀ (Complex.equivRealProd (Z p)) = p := by
    rw [cartesianSimilarity_apply, Equiv.symm_apply_apply]
    change Complex.equivRealProd (a + s * ((z p - a) / s)) = p
    rw [mul_comm s, div_mul_cancel₀ _ hs₀, add_sub_cancel]
    exact Equiv.apply_symm_apply _ _
  have hBD : Z B ≠ Z D := fun h => hne ((hreconstruct B).symm.trans
    ((congrArg (fun w : ℂ => cartesianSimilarity a s hs₀ (Complex.equivRealProd w)) h).trans
      (hreconstruct D)))
  have hDBim : (Z D).im = -(Z B).im := by
    rcases sq_eq_sq_iff_eq_or_eq_neg.mp (hDi.trans hBi.symm) with h | h
    · exact (hBD (Complex.ext (hBr.trans hDr.symm) h.symm)).elim
    · exact h
  have hAx (reflected : Bool) :
      cartesianSimilarity a s hs₀ (penroseVertex kite reflected 0) = A ∧
        cartesianSimilarity a s hs₀ (penroseVertex kite reflected 2) = C := by
    constructor
    · change cartesianSimilarity a s hs₀ ((0, 0) : Plane) = A
      simpa only [hA, Complex.equivRealProd_apply, Complex.zero_re, Complex.zero_im]
        using hreconstruct A
    · simpa only [penroseVertex_two, hC, Complex.equivRealProd_apply, Complex.ofReal_re, Complex.ofReal_im]
        using hreconstruct C
  rcases sq_eq_sq_iff_eq_or_eq_neg.mp hBi with h | h
  · refine ⟨false, a, s, hs₀, hs, (hAx false).1, ?_, (hAx false).2, ?_⟩
    · simpa only [penroseVertex_one, Bool.false_eq_true, if_false, Complex.equivRealProd_apply, hBr, h]
        using hreconstruct B
    · simpa only [penroseVertex_three, Bool.false_eq_true, if_false, Complex.equivRealProd_apply, hDr, hDBim, h]
        using hreconstruct D
  · refine ⟨true, a, s, hs₀, hs, (hAx true).1, ?_, (hAx true).2, ?_⟩
    · simpa only [penroseVertex_one, if_true, Complex.equivRealProd_apply, hBr, h] using hreconstruct B
    · simpa only [penroseVertex_three, if_true, Complex.equivRealProd_apply, hDr, hDBim, h, neg_neg]
        using hreconstruct D

def penroseVertexMark (kite : Bool) : Fin 4 → Bool := ![kite, !kite, kite, !kite]

theorem markedPenroseTile_chart (t : Tile) {short : ℝ} (hshort : 0 < short)
    {mark : Plane → Bool} (h : IsMarkedPenroseTile t short mark) :
    ∃ (kite reflected : Bool) (center scale : ℂ) (hs₀ : scale ≠ 0), ‖scale‖ = short ∧
      ∃ e : Fin 4 ≃ Fin t.sideCount,
        (∀ i, finRotate t.sideCount (e i) = e (i + 1)) ∧
        (∀ i, t.polygon (e i) = cartesianSimilarity center scale hs₀ (penroseVertex kite reflected i)) ∧
        (∀ i, mark (t.polygon (e i)) = penroseVertexMark kite i) := by
  obtain ⟨n, hn, p, hp, hg, region, hdisk, hreg, hbd⟩ := t
  obtain ⟨hsize, h⟩ := h
  change n = 4 at hsize
  subst n
  obtain ⟨start, kite, hab, hbc, hcd, hda, hac, ha, hb, hc, hd⟩ := h
  let next := finRotate 4
  have hneIdx : ∀ i : Fin 4, finRotate 4 i ≠ finRotate 4 (finRotate 4 (finRotate 4 i)) := by
    decide
  have hne : p (next start) ≠ p (next (next (next start))) := hp.ne (hneIdx start)
  have hdiag : planeDistSq (p start) (p (next (next start))) = (penroseAxis kite * short) ^ 2 := by
    cases kite
    · simpa only [penroseAxis, Bool.false_eq_true, if_false, one_mul] using hac
    · exact hac
  obtain ⟨reflected, center, scale, hs₀, hs, hA, hB, hC, hD⟩ :=
    penrose_four_point_chart kite hshort hne hab hbc hcd hda hdiag
  let e : Fin 4 ≃ Fin 4 :=
    ⟨(start + ·), (· - start), fun i => by
      change (start + i) - start = i
      rw [add_comm start, add_sub_cancel_right],
      fun i => by
        change start + (i - start) = i
        rw [add_comm start, sub_add_cancel]⟩
  have hcycle (i : Fin 4) : next (e i) = e (i + 1) := by
    change finRotate 4 (start + i) = start + (i + 1)
    rw [finRotate_apply, add_assoc]
  have h0 : e 0 = start := add_zero _
  have h1 : e 1 = next start := (hcycle 0).symm.trans (congrArg next h0)
  have h2 : e 2 = next (next start) := (hcycle 1).symm.trans (congrArg next h1)
  have h3 : e 3 = next (next (next start)) := (hcycle 2).symm.trans (congrArg next h2)
  refine ⟨kite, reflected, center, scale, hs₀, hs, e, hcycle, ?_, ?_⟩
  · have align (i : Fin 4) : p (e i) =
        cartesianSimilarity center scale hs₀ (penroseVertex kite reflected i) := by
      fin_cases i
      · change p (e 0) = _
        rw [h0]
        exact hA.symm
      · change p (e 1) = _
        rw [h1]
        exact hB.symm
      · change p (e 2) = _
        rw [h2]
        exact hC.symm
      · change p (e 3) = _
        rw [h3]
        exact hD.symm
    exact align
  · have marks (i : Fin 4) : mark (p (e i)) = penroseVertexMark kite i := by
      fin_cases i
      · change mark (p (e 0)) = kite
        rwa [h0]
      · change mark (p (e 1)) = !kite
        rwa [h1]
      · change mark (p (e 2)) = kite
        rwa [h2]
      · change mark (p (e 3)) = !kite
        rwa [h3]
    exact marks

noncomputable def penrosePolygon (kite reflected : Bool) : Polygon Plane 4 :=
  ⟨penroseVertex kite reflected⟩

theorem markedPenroseTile_chart_frontier (t : Tile) (kite reflected : Bool)
    (F : Plane ≃ᵃ[ℝ] Plane) (e : Fin 4 ≃ Fin t.sideCount)
    (hcycle : ∀ i, finRotate t.sideCount (e i) = e (i + 1))
    (hvertex : ∀ i, t.polygon (e i) = F (penroseVertex kite reflected i)) :
    frontier (F.toContinuousAffineEquiv.toHomeomorph.symm '' t.region) =
      (penrosePolygon kite reflected).boundary ℝ := by
  let E := F.toContinuousAffineEquiv.toHomeomorph
  change frontier (E.symm '' t.region) = _
  rw [← E.symm.image_frontier, t.boundaryEq, Polygon.boundary, Polygon.boundary, image_iUnion,
    ← e.surjective.iUnion_comp (fun i => E.symm '' t.polygon.edgeSet ℝ i)]
  apply iUnion_congr
  intro i
  rw [Polygon.edgeSet, Polygon.edgeSet, affineSegment_eq_segment, affineSegment_eq_segment, hcycle]
  change F.symm.toAffineMap '' segment ℝ (t.polygon (e i)) (t.polygon (e (i + 1))) = _
  rw [image_segment]
  change segment ℝ (F.symm (t.polygon (e i))) (F.symm (t.polygon (e (i + 1)))) =
    segment ℝ (penroseVertex kite reflected i) (penroseVertex kite reflected (finRotate 4 i))
  rw [hvertex i, hvertex (i + 1), F.symm_apply_apply, F.symm_apply_apply, finRotate_apply]

theorem penroseVertex_adjacent_ne (kite reflected : Bool) (i : Fin 4) :
    penroseVertex kite reflected i ≠ penroseVertex kite reflected (i + 1) := by
  have h := penroseWingY_pos
  fin_cases i
  · change penroseVertex kite reflected 0 ≠ penroseVertex kite reflected 1
    intro h'
    have hy := congrArg Prod.snd h'
    cases reflected <;> simp at hy <;> linarith
  · change penroseVertex kite reflected 1 ≠ penroseVertex kite reflected 2
    intro h'
    have hy := congrArg Prod.snd h'
    cases reflected <;> simp at hy <;> linarith
  · change penroseVertex kite reflected 2 ≠ penroseVertex kite reflected 3
    intro h'
    have hy := congrArg Prod.snd h'
    cases reflected <;> simp at hy <;> linarith
  · change penroseVertex kite reflected 3 ≠ penroseVertex kite reflected 0
    intro h'
    have hy := congrArg Prod.snd h'
    cases reflected <;> simp at hy <;> linarith

private theorem penrose_reference_bounds :
    ∃ δ > 0, ∃ R > 0, ∀ kite reflected, ∀ K : Set Plane, IsCompact K →
      (_root_.interior K).Nonempty → frontier K = (penrosePolygon kite reflected).boundary ℝ →
      (∃ p : Plane, Metric.ball p δ ⊆ _root_.interior K) ∧ K ⊆ Metric.closedBall 0 R := by
  let vertices : Bool × Bool × Fin 4 → Plane := fun i => penroseVertex i.1 i.2.1 i.2.2
  let lines : Bool × Bool × Fin 4 → Plane →ᵃ[ℝ] ℝ := fun i =>
    segmentLine (vertices i) (vertices (i.1, i.2.1, i.2.2 + 1))
  obtain ⟨δ, hδ, hinscribed⟩ := uniform_innerRadius_of_finite_frontiers lines
    (fun i => dense_off_segmentLine (penroseVertex_adjacent_ne i.1 i.2.1 i.2.2))
  obtain ⟨R, hR, hvertices⟩ :=
    ((finite_range vertices).isCompact.isBounded).subset_closedBall_lt 0 (0 : Plane)
  refine ⟨δ, hδ, R, hR, ?_⟩
  intro kite reflected K hK hInt hbd
  have heach {p : Plane} (hp : p ∈ frontier K) :
      ∃ i : Fin 4, p ∈ segment ℝ (penroseVertex kite reflected i) (penroseVertex kite reflected (i + 1)) := by
    rw [hbd, Polygon.boundary, mem_iUnion] at hp
    obtain ⟨i, hi⟩ := hp
    refine ⟨i, ?_⟩
    simpa only [Polygon.edgeSet, affineSegment_eq_segment, finRotate_apply, penrosePolygon] using hi
  constructor
  · apply hinscribed K hK.isClosed hInt
    intro p hp
    obtain ⟨i, hi⟩ := heach hp
    exact mem_iUnion.mpr ⟨(kite, reflected, i), segmentLine_eq_zero_of_mem hi⟩
  · apply subset_closedBall_of_frontier_subset hK 0 hR
    intro p hp
    obtain ⟨i, hi⟩ := heach hp
    exact (convex_closedBall (0 : Plane) R).segment_subset
      (hvertices (mem_range_self (kite, reflected, i)))
      (hvertices (mem_range_self (kite, reflected, i + 1))) hi

theorem penrose_uniformTileBounds {T : PlaneTiling} (h : IsPenroseP2 T) :
    Nonempty (UniformTileBounds T) := by
  classical
  obtain ⟨_, short, mark, hshort, htiles⟩ := h
  choose kite reflected c s hs₀ hnorm reindex hcycle hvertex _ using
    (fun i => markedPenroseTile_chart (T.tile i) hshort (htiles i))
  let F (i : T.Cell) := cartesianSimilarity (c i) (s i) (hs₀ i)
  let E (i : T.Cell) := (F i).toContinuousAffineEquiv.toHomeomorph
  let K (i : T.Cell) := (E i).symm '' (T.tile i).region
  have hcompact (i : T.Cell) : IsCompact (K i) :=
    (region_isCompact T i).image (E i).symm.continuous
  have hint (i : T.Cell) : (_root_.interior (K i)).Nonempty := by
    rw [← (E i).symm.image_interior, image_nonempty, ← closure_nonempty_iff, (T.tile i).regularRegion]
    exact tile_region_nonempty _
  have hbd (i : T.Cell) : frontier (K i) = (penrosePolygon (kite i) (reflected i)).boundary ℝ :=
    markedPenroseTile_chart_frontier (T.tile i) (kite i) (reflected i) (F i)
      (reindex i) (hcycle i) (hvertex i)
  obtain ⟨δ, hδ, R, hR, hb⟩ := penrose_reference_bounds
  have hex (i : T.Cell) : ∃ p : Plane, Metric.ball p δ ⊆ _root_.interior (K i) :=
    (hb (kite i) (reflected i) (K i) (hcompact i) (hint i) (hbd i)).1
  have houter (i : T.Cell) : K i ⊆ Metric.closedBall 0 R :=
    (hb (kite i) (reflected i) (K i) (hcompact i) (hint i) (hbd i)).2
  choose p hball using hex
  have hcenter (i : T.Cell) : p i ∈ K i :=
    interior_subset (hball i (Metric.mem_ball_self hδ))
  have himage (i : T.Cell) : (T.tile i).region = E i '' K i := by
    symm
    change E i '' ((E i).symm '' (T.tile i).region) = _
    rw [image_image]
    simp
  have hmetric (i : T.Cell) (x y : Plane) :
      dist (E i x) (E i y) ≤ 2 * short * dist x y ∧
      short * dist x y ≤ 2 * dist (E i x) (E i y) := by
    change dist (F i x) (F i y) ≤ 2 * short * dist x y ∧
      short * dist x y ≤ 2 * dist (F i x) (F i y)
    simpa only [hnorm i] using cartesianSimilarity_dist (c i) (s i) (hs₀ i) x y
  refine ⟨{
    innerRadius := short * δ / 2
    outerRadius := 4 * short * R
    inner_pos := by positivity
    outer_pos := by positivity
    center := fun i => E i (p i)
    inner_subset := ?_
    subset_outer := ?_ }⟩
  · intro i x hx
    obtain ⟨q, rfl⟩ := (E i).surjective x
    rw [himage, ← (E i).image_interior]
    refine ⟨q, hball i ?_, rfl⟩
    rw [Metric.mem_ball] at hx ⊢
    have hh := (hmetric i q (p i)).2
    exact (mul_lt_mul_iff_right₀ hshort).mp (by linarith)
  · intro i x hx
    rw [himage] at hx
    obtain ⟨q, hq, rfl⟩ := hx
    have hdist : dist q (p i) ≤ 2 * R := by
      have hq' := houter i hq
      have hp' := houter i (hcenter i)
      rw [Metric.mem_closedBall] at hq' hp'
      linarith [dist_triangle q 0 (p i), dist_comm (0 : Plane) (p i)]
    apply (hmetric i q (p i)).1.trans
    calc
      2 * short * dist q (p i) ≤ (2 * short) * (2 * R) :=
        mul_le_mul_of_nonneg_left hdist (by positivity)
      _ = 4 * short * R := by ring

end MO407222
end MO407222_PenroseGeometry
section MO407222_PenroseRegions

open Set OMA.S_mo_407222

namespace MO407222

open Square

private noncomputable def horizontalShear (m : ℝ) : Plane ≃ₜ Plane where
  toFun p := (p.1 + m * |p.2|, p.2)
  invFun p := (p.1 - m * |p.2|, p.2)
  left_inv p := Prod.ext (add_sub_cancel_right _ _) rfl
  right_inv p := Prod.ext (sub_add_cancel _ _) rfl
  continuous_toFun := by fun_prop
  continuous_invFun := by fun_prop

private def linearShear (m : ℝ) : Plane →ₗ[ℝ] Plane :=
  (LinearMap.fst ℝ ℝ ℝ + m • LinearMap.snd ℝ ℝ ℝ).prod (LinearMap.snd ℝ ℝ ℝ)

private theorem shear_image_hull (m : ℝ) {S : Set Plane}
    (h : (∀ p ∈ S, 0 ≤ p.2) ∨ (∀ p ∈ S, p.2 ≤ 0)) :
    horizontalShear m '' convexHull ℝ S = convexHull ℝ (horizontalShear m '' S) := by
  have step (m' : ℝ) (he : EqOn (horizontalShear m) (linearShear m') (convexHull ℝ S)) :
      horizontalShear m '' convexHull ℝ S = convexHull ℝ (horizontalShear m '' S) := by
    rw [he.image_eq, (linearShear m').image_convexHull, (he.mono (subset_convexHull ℝ S)).image_eq]
  rcases h with h | h
  · apply step m
    have hs : convexHull ℝ S ⊆ LinearMap.snd ℝ ℝ ℝ ⁻¹' Ici (0 : ℝ) :=
      convexHull_min h ((convex_Ici _).linear_preimage _)
    intro p hp
    change (p.1 + m * |p.2|, p.2) = (p.1 + m * p.2, p.2)
    rw [abs_of_nonneg (hs hp)]
  · apply step (-m)
    have hs : convexHull ℝ S ⊆ LinearMap.snd ℝ ℝ ℝ ⁻¹' Iic (0 : ℝ) :=
      convexHull_min h ((convex_Iic _).linear_preimage _)
    intro p hp
    change (p.1 + m * |p.2|, p.2) = (p.1 + -m * p.2, p.2)
    rw [abs_of_nonpos (hs hp), mul_neg, neg_mul]

private noncomputable def wingShearAmount (kite : Bool) : ℝ :=
  (penroseAxis kite / 2 - penroseWingX) / penroseWingY

private noncomputable def diamondHeight (reflected : Bool) : ℝ :=
  if reflected then -penroseWingY else penroseWingY

private theorem diamondHeight_ne_zero (reflected : Bool) : diamondHeight reflected ≠ 0 := by
  cases reflected
  · exact penroseWingY_pos.ne'
  · exact neg_ne_zero.mpr penroseWingY_pos.ne'

private noncomputable def diamondChart (kite reflected : Bool) : Plane ≃ᵃ[ℝ] Plane :=
  ((LinearEquiv.prodCongr
      (Units.mulLeftLinearEquiv ℝ ℝ (Units.mk0 (-(penroseAxis kite / 2)) (by
        exact neg_ne_zero.mpr (div_pos (penroseAxis_pos kite) (by norm_num)).ne')))
      (Units.mulLeftLinearEquiv ℝ ℝ (Units.mk0 (diamondHeight reflected) (diamondHeight_ne_zero reflected)))).toAffineEquiv).trans
    (AffineEquiv.constVAdd ℝ Plane (penroseAxis kite / 2, 0))

private theorem diamondChart_apply (kite reflected : Bool) (p : Plane) :
    diamondChart kite reflected p =
      (penroseAxis kite / 2 + (-(penroseAxis kite / 2)) * p.1, diamondHeight reflected * p.2) := by
  change (penroseAxis kite / 2 + (-(penroseAxis kite / 2)) * p.1,
    0 + diamondHeight reflected * p.2) = _
  rw [zero_add]

private theorem shear_penroseVertex (kite reflected : Bool) (i : Fin 4) :
    horizontalShear (wingShearAmount kite) (penroseVertex kite reflected i) =
      diamondChart kite reflected (sqV i) := by
  have hy := penroseWingY_pos
  have hterm : wingShearAmount kite * penroseWingY = penroseAxis kite / 2 - penroseWingX := by
    unfold wingShearAmount
    exact div_mul_cancel₀ _ hy.ne'
  rw [diamondChart_apply]
  fin_cases i
  · change ((0 : ℝ) + wingShearAmount kite * |(0 : ℝ)|, (0 : ℝ)) =
      (penroseAxis kite / 2 + (-(penroseAxis kite / 2)) * 1, diamondHeight reflected * 0)
    apply Prod.ext <;> simp
  · change (penroseWingX + wingShearAmount kite * |diamondHeight reflected|, diamondHeight reflected) =
      (penroseAxis kite / 2 + (-(penroseAxis kite / 2)) * 0, diamondHeight reflected * 1)
    have hAbs : |diamondHeight reflected| = penroseWingY := by
      cases reflected <;> simp [diamondHeight, abs_of_pos hy]
    rw [hAbs, hterm]
    apply Prod.ext <;> simp
  · change (penroseAxis kite + wingShearAmount kite * |(0 : ℝ)|, (0 : ℝ)) =
      (penroseAxis kite / 2 + (-(penroseAxis kite / 2)) * (-1), diamondHeight reflected * 0)
    apply Prod.ext <;> simp
  · have h : (if reflected then penroseWingY else -penroseWingY) = -diamondHeight reflected := by
      cases reflected <;> simp [diamondHeight]
    change (penroseWingX + wingShearAmount kite * |if reflected then penroseWingY else -penroseWingY|,
      if reflected then penroseWingY else -penroseWingY) =
        (penroseAxis kite / 2 + (-(penroseAxis kite / 2)) * 0, diamondHeight reflected * (-1))
    have hAbs : |diamondHeight reflected| = penroseWingY := by
      cases reflected <;> simp [diamondHeight, abs_of_pos hy]
    rw [h, abs_neg, hAbs, hterm]
    apply Prod.ext <;> simp

private theorem shear_penrose_edge (kite reflected : Bool) (i : Fin 4) :
    horizontalShear (wingShearAmount kite) '' (penrosePolygon kite reflected).edgeSet ℝ i =
      diamondChart kite reflected '' sqPoly.edgeSet ℝ i := by
  rw [Polygon.edgeSet, Polygon.edgeSet, affineSegment_eq_segment, affineSegment_eq_segment]
  change horizontalShear (wingShearAmount kite) '' segment ℝ (penroseVertex kite reflected i)
      (penroseVertex kite reflected (finRotate 4 i)) =
    (diamondChart kite reflected).toAffineMap '' segment ℝ (sqV i) (sqV (finRotate 4 i))
  rw [image_segment]
  change horizontalShear (wingShearAmount kite) '' segment ℝ (penroseVertex kite reflected i)
      (penroseVertex kite reflected (finRotate 4 i)) =
    segment ℝ (diamondChart kite reflected (sqV i)) (diamondChart kite reflected (sqV (finRotate 4 i)))
  rw [← shear_penroseVertex, ← shear_penroseVertex, ← convexHull_pair, ← convexHull_pair]
  have h :
      (0 ≤ (penroseVertex kite reflected i).2 ∧ 0 ≤ (penroseVertex kite reflected (finRotate 4 i)).2) ∨
      ((penroseVertex kite reflected i).2 ≤ 0 ∧ (penroseVertex kite reflected (finRotate 4 i)).2 ≤ 0) := by
    have hy := penroseWingY_pos.le
    have rot₀ : finRotate 4 (0 : Fin 4) = 1 := by decide
    have rot₁ : finRotate 4 (1 : Fin 4) = 2 := by decide
    have rot₂ : finRotate 4 (2 : Fin 4) = 3 := by decide
    have rot₃ : finRotate 4 (3 : Fin 4) = 0 := by decide
    fin_cases i <;> cases reflected <;> simp [rot₀, rot₁, rot₂, rot₃, hy]
  rw [shear_image_hull]
  · rw [image_pair]
  · rcases h with ⟨h₁, h₂⟩ | ⟨h₁, h₂⟩
    · exact Or.inl (by rintro p (rfl | rfl); exacts [h₁, h₂])
    · exact Or.inr (by rintro p (rfl | rfl); exacts [h₁, h₂])

private theorem shear_region_eq_diamond {K : Set Plane} (kite reflected : Bool)
    (hK : IsCompact K) (hne : K.Nonempty) (hreg : closure (_root_.interior K) = K)
    (hfront : frontier K = (penrosePolygon kite reflected).boundary ℝ) :
    horizontalShear (wingShearAmount kite) '' K = diamondChart kite reflected '' sqReg := by
  let H := horizontalShear (wingShearAmount kite)
  let F := diamondChart kite reflected
  let E := F.toContinuousAffineEquiv.toHomeomorph
  let P := E '' sqReg
  change H '' K = P
  have hQreg : closure (_root_.interior (H '' K)) = H '' K := by
    rw [← H.image_interior, ← H.image_closure, hreg]
  have hPreg : closure (_root_.interior P) = P := by
    rw [← E.image_interior, ← E.image_closure, sqReg_closure_interior]
  have hPint : (_root_.interior P).Nonempty := by
    rw [← E.image_interior, image_nonempty]
    exact ⟨0, sqReg_zero_mem_interior⟩
  have hPc : IsCompact P :=
    (Metric.isCompact_of_isClosed_isBounded sqReg_closed sqReg_bounded).image E.continuous
  have hPconv : Convex ℝ P := sqReg_convex.affine_image F.toAffineMap
  have hboundaries : frontier (H '' K) = frontier P := by
    rw [← H.image_frontier, ← E.image_frontier, hfront, sqReg_boundary, Polygon.boundary,
      Polygon.boundary, image_iUnion, image_iUnion]
    exact congrArg (fun g : Fin 4 → Set Plane => ⋃ i, g i) (funext (shear_penrose_edge kite reflected))
  exact eq_of_frontier_eq_of_convex (hK.image H.continuous).isClosed hQreg
    (hK.image H.continuous).isBounded (hne.image H) hPc.isClosed hPconv hPint hPc.isBounded
    hPreg hboundaries

private theorem diamond_half_mem {p : Plane} {s : ℝ} (hs : s ^ 2 = 1)
    (hp : p ∈ sqReg) (hside : 0 ≤ s * p.2) :
    p ∈ convexHull ℝ ({(1, 0), (0, s), (-1, 0)} : Set Plane) := by
  let y := s * p.2
  have hsAbs : |s| = 1 := (sq_eq_sq₀ (abs_nonneg _) zero_le_one).mp
    (by rw [sq_abs, hs, one_pow])
  have hy : y = |p.2| := by
    change s * p.2 = |p.2|
    rw [← abs_of_nonneg hside, abs_mul, hsAbs, one_mul]
  have hxy : |p.1| + y ≤ 1 := by
    rw [hy, abs_add_abs_eq_max]
    exact max_le hp.1 hp.2
  let a := (1 - y + p.1) / 2
  let b := (1 - y - p.1) / 2
  have ha : 0 ≤ a := by dsimp [a]; linarith [neg_abs_le p.1]
  have hb : 0 ≤ b := by dsimp [b]; linarith [le_abs_self p.1]
  refine mem_convexHull_of_exists_fintype ![a, y, b] ![(1, 0), (0, s), (-1, 0)] ?_ ?_ ?_ ?_
  · intro i
    fin_cases i
    · exact ha
    · exact hside
    · exact hb
  · rw [Fin.sum_univ_three]
    change a + y + b = 1
    dsimp [a, b]
    ring
  · intro i
    fin_cases i <;> simp
  · rw [Fin.sum_univ_three]
    change a • ((1, 0) : Plane) + y • (0, s) + b • (-1, 0) = p
    apply Prod.ext
    · change a * 1 + y * 0 + b * (-1) = p.1
      dsimp [a, b]
      ring
    · change a * 0 + y * s + b * 0 = p.2
      dsimp [y]
      linear_combination p.2 * hs

private theorem sqReg_eq_two_triangles :
    sqReg = convexHull ℝ ({sqV 0, sqV 1, sqV 2} : Set Plane) ∪
      convexHull ℝ ({sqV 0, sqV 3, sqV 2} : Set Plane) := by
  apply Subset.antisymm
  · intro p hp
    rcases le_total 0 p.2 with h | h
    · exact Or.inl (diamond_half_mem (s := 1) (by norm_num) hp (by simpa only [one_mul] using h))
    · exact Or.inr (diamond_half_mem (s := -1) (by norm_num) hp (by linarith))
  · apply union_subset <;> apply convexHull_min _ sqReg_convex <;>
      rintro _ (rfl | rfl | rfl) <;> apply sqV_mem

noncomputable def penroseRegion (kite reflected : Bool) : Set Plane :=
  convexHull ℝ ({penroseVertex kite reflected 0, penroseVertex kite reflected 1,
    penroseVertex kite reflected 2} : Set Plane) ∪
  convexHull ℝ ({penroseVertex kite reflected 0, penroseVertex kite reflected 3,
    penroseVertex kite reflected 2} : Set Plane)

private theorem shear_reference_region (kite reflected : Bool) :
    horizontalShear (wingShearAmount kite) '' penroseRegion kite reflected =
      diamondChart kite reflected '' sqReg := by
  let V := penroseVertex kite reflected
  let H := horizontalShear (wingShearAmount kite)
  let F := diamondChart kite reflected
  have hhalf (j : Fin 4) :
      H '' convexHull ℝ ({V 0, V j, V 2} : Set Plane) =
        F '' convexHull ℝ ({sqV 0, sqV j, sqV 2} : Set Plane) := by
    have hsign : (∀ p ∈ ({V 0, V j, V 2} : Set Plane), 0 ≤ p.2) ∨
        (∀ p ∈ ({V 0, V j, V 2} : Set Plane), p.2 ≤ 0) := by
      rcases le_total 0 (V j).2 with hj | hj
      · left
        rintro _ (rfl | rfl | rfl)
        · exact le_refl _
        · exact hj
        · exact le_refl _
      · right
        rintro _ (rfl | rfl | rfl)
        · exact le_refl _
        · exact hj
        · exact le_refl _
    change horizontalShear (wingShearAmount kite) '' convexHull ℝ ({V 0, V j, V 2} : Set Plane) =
      F.toAffineMap '' convexHull ℝ ({sqV 0, sqV j, sqV 2} : Set Plane)
    rw [shear_image_hull _ hsign, F.toAffineMap.image_convexHull,
      image_insert_eq, image_pair, image_insert_eq, image_pair]
    exact congrArg (convexHull ℝ) (by
      change ({H (V 0), H (V j), H (V 2)} : Set Plane) = {F (sqV 0), F (sqV j), F (sqV 2)}
      simp only [H, V, F, shear_penroseVertex])
  change H '' (convexHull ℝ ({V 0, V 1, V 2} : Set Plane) ∪
    convexHull ℝ ({V 0, V 3, V 2} : Set Plane)) = F '' sqReg
  rw [sqReg_eq_two_triangles, image_union, image_union, hhalf 1, hhalf 3]

theorem penroseRegion_closedDisk (kite reflected : Bool) :
    Nonempty (penroseRegion kite reflected ≃ₜ ↥(windowBox 1)) := by
  let H := horizontalShear (wingShearAmount kite)
  let E := (diamondChart kite reflected).toContinuousAffineEquiv.toHomeomorph
  have he : H '' penroseRegion kite reflected = E '' sqReg := shear_reference_region kite reflected
  obtain ⟨D⟩ := sqReg_closedDisk
  exact ⟨(H.image _).trans ((Homeomorph.setCongr he).trans ((E.image _).symm.trans D))⟩

theorem penroseRegion_regularClosed (kite reflected : Bool) :
    closure (_root_.interior (penroseRegion kite reflected)) = penroseRegion kite reflected := by
  let H := horizontalShear (wingShearAmount kite)
  let E := (diamondChart kite reflected).toContinuousAffineEquiv.toHomeomorph
  have he : H '' penroseRegion kite reflected = E '' sqReg := shear_reference_region kite reflected
  apply H.injective.image_injective
  rw [H.image_closure, H.image_interior, he, ← E.image_interior, ← E.image_closure, sqReg_closure_interior]

theorem penroseRegion_boundary (kite reflected : Bool) :
    frontier (penroseRegion kite reflected) = (penrosePolygon kite reflected).boundary ℝ := by
  let H := horizontalShear (wingShearAmount kite)
  let E := (diamondChart kite reflected).toContinuousAffineEquiv.toHomeomorph
  have he : H '' penroseRegion kite reflected = E '' sqReg := shear_reference_region kite reflected
  apply H.injective.image_injective
  rw [H.image_frontier, he, ← E.image_frontier, sqReg_boundary, Polygon.boundary, Polygon.boundary,
    image_iUnion, image_iUnion]
  exact iUnion_congr fun i => (shear_penrose_edge kite reflected i).symm

theorem penroseDart_midAxis_interior (r : Bool) :
    AffineMap.lineMap (penroseVertex false r 0) (penroseVertex false r 2) (1 / 2 : ℝ) ∈
      _root_.interior (penroseRegion false r) := by
  let H := horizontalShear (wingShearAmount false)
  let E := (diamondChart false r).toContinuousAffineEquiv.toHomeomorph
  have he : H '' penroseRegion false r = E '' sqReg := shear_reference_region false r
  have hp : E 0 ∈ _root_.interior (E '' sqReg) := by
    rw [← E.image_interior]
    exact mem_image_of_mem E sqReg_zero_mem_interior
  have hm : H (AffineMap.lineMap (penroseVertex false r 0) (penroseVertex false r 2) (1 / 2 : ℝ)) = E 0 := by
    rw [AffineMap.lineMap_apply_module, penroseVertex_zero, penroseVertex_two, smul_zero, zero_add]
    change H ((1 / 2 : ℝ) • ((1, 0) : Plane)) = diamondChart false r 0
    rw [diamondChart_apply]
    apply Prod.ext <;> simp [H, horizontalShear, penroseAxis]
  rw [← hm, ← he, ← H.image_interior] at hp
  obtain ⟨p, hp, heq⟩ := hp
  rwa [H.injective heq] at hp

theorem penroseVertex_injective (kite reflected : Bool) :
    Function.Injective (penroseVertex kite reflected) := by
  intro i j h
  have he := congrArg (horizontalShear (wingShearAmount kite)) h
  rw [shear_penroseVertex, shear_penroseVertex] at he
  exact sqV_injective ((diamondChart kite reflected).injective he)

private theorem collinear_triple_det_zero {a b c : Plane} (h : Collinear ℝ ({a, b, c} : Set Plane)) :
    (b.1-a.1)*(c.2-a.2) - (b.2-a.2)*(c.1-a.1) = 0 := by
  obtain ⟨v, hv⟩ := (collinear_iff_of_mem (k := ℝ) (show a ∈ ({a,b,c} : Set Plane) by simp)).mp h
  obtain ⟨s, hs⟩ := hv b (by simp)
  obtain ⟨t, ht⟩ := hv c (by simp)
  rw [hs, ht]
  change (s*v.1+a.1-a.1)*(t*v.2+a.2-a.2) - (s*v.2+a.2-a.2)*(t*v.1+a.1-a.1) = 0
  ring

theorem penroseVertex_genuineCorners (kite reflected : Bool) (i : Fin 4) :
    ¬ Collinear ℝ ({penroseVertex kite reflected i, penroseVertex kite reflected (finRotate 4 i),
      penroseVertex kite reflected (finRotate 4 (finRotate 4 i))} : Set Plane) := by
  intro hc
  have h := collinear_triple_det_zero hc
  have hx : 0 < penroseWingX := by unfold penroseWingX; positivity
  have hy : 0 < penroseWingY := penroseWingY_pos
  have ha : 0 < penroseAxis kite := penroseAxis_pos kite
  have hdiff : penroseAxis kite - penroseWingX ≠ 0 := by
    cases kite
    · have hh : 1 < penroseWingX := by unfold penroseWingX; linarith [Real.goldenRatio_sq, Real.one_lt_goldenRatio]
      exact (sub_neg.mpr hh).ne
    · have hh : penroseWingX < Real.goldenRatio := by
        unfold penroseWingX
        nlinarith [mul_pos Real.goldenRatio_pos (sub_pos.mpr Real.goldenRatio_lt_two)]
      exact (sub_pos.mpr hh).ne'
  have hrot₀ : finRotate 4 (0 : Fin 4) = 1 := by decide
  have hrot₁ : finRotate 4 (1 : Fin 4) = 2 := by decide
  have hrot₂ : finRotate 4 (2 : Fin 4) = 3 := by decide
  have hrot₃ : finRotate 4 (3 : Fin 4) = 0 := by decide
  fin_cases i <;> cases reflected <;>
    simp [hrot₀, hrot₁, hrot₂, hrot₃] at h <;>
    rcases h with h | h <;> first | exact hdiff h | linarith only [h, hx, hy, ha]

theorem penroseRegion_eq_of_frontier {K : Set Plane} (kite reflected : Bool)
    (hK : IsCompact K) (hne : K.Nonempty) (hreg : closure (_root_.interior K) = K)
    (hfront : frontier K = (penrosePolygon kite reflected).boundary ℝ) :
    K = penroseRegion kite reflected :=
  (horizontalShear (wingShearAmount kite)).injective.image_injective
    ((shear_region_eq_diamond kite reflected hK hne hreg hfront).trans
      (shear_reference_region kite reflected).symm)

theorem markedPenroseTile_chart_region (T : PlaneTiling) (i : T.Cell) (kite reflected : Bool)
    (F : Plane ≃ᵃ[ℝ] Plane) (e : Fin 4 ≃ Fin (T.tile i).sideCount)
    (hcycle : ∀ j, finRotate (T.tile i).sideCount (e j) = e (j + 1))
    (hvertex : ∀ j, (T.tile i).polygon (e j) = F (penroseVertex kite reflected j)) :
    (T.tile i).region = F '' penroseRegion kite reflected := by
  let E := F.toContinuousAffineEquiv.toHomeomorph
  let K := E.symm '' (T.tile i).region
  have hK : IsCompact K := (region_isCompact T i).image E.symm.continuous
  have hne : K.Nonempty := (tile_region_nonempty (T.tile i)).image E.symm
  have hreg : closure (_root_.interior K) = K := by
    rw [← E.symm.image_interior, ← E.symm.image_closure, (T.tile i).regularRegion]
  have hfront : frontier K = (penrosePolygon kite reflected).boundary ℝ :=
    markedPenroseTile_chart_frontier (T.tile i) kite reflected F e hcycle hvertex
  have hident := penroseRegion_eq_of_frontier kite reflected hK hne hreg hfront
  change (T.tile i).region = E '' penroseRegion kite reflected
  rw [← hident]
  change (T.tile i).region = E '' (E.symm '' (T.tile i).region)
  rw [image_image]
  simp

end MO407222
end MO407222_PenroseRegions
section MO407222_PenroseEdges

open Set OMA.S_mo_407222

namespace MO407222

noncomputable def penroseRotation : ℂ :=
  ⟨Real.goldenRatio / 2, penroseWingY / Real.goldenRatio⟩

theorem penroseRotation_normSq : Complex.normSq penroseRotation = 1 := by
  have hφ : Real.goldenRatio ≠ 0 := Real.goldenRatio_pos.ne'
  rw [Complex.normSq_apply]
  change (Real.goldenRatio / 2) * (Real.goldenRatio / 2) +
    penroseWingY / Real.goldenRatio * (penroseWingY / Real.goldenRatio) = 1
  have hw : penroseWingY ^ 2 =
      Real.goldenRatio ^ 2 - (Real.goldenRatio ^ 2 / 2) ^ 2 := by
    simpa [penroseWingX] using penroseWingY_sq
  generalize Real.goldenRatio = φ at *
  field_simp
  nlinarith [hw]

theorem penroseRotation_sq : penroseRotation ^ 2 =
    (Real.goldenRatio : ℂ) * penroseRotation - 1 := by
  have h := penroseRotation_normSq
  rw [Complex.normSq_apply] at h
  have hre : penroseRotation.re = Real.goldenRatio / 2 := rfl
  apply Complex.ext <;> simp only [pow_two, Complex.mul_re, Complex.mul_im, Complex.sub_re,
    Complex.sub_im, Complex.one_re, Complex.one_im, Complex.ofReal_re, Complex.ofReal_im,
    zero_mul, add_zero, sub_zero] <;>
    rw [hre] <;> rw [hre] at h <;> nlinarith only [h]

private theorem penroseRotation_cube : penroseRotation ^ 3 =
    (Real.goldenRatio : ℂ) * penroseRotation - Real.goldenRatio := by
  have hφ : (Real.goldenRatio : ℂ) ^ 2 = Real.goldenRatio + 1 := by
    exact_mod_cast Real.goldenRatio_sq
  calc
    penroseRotation ^ 3 = (Real.goldenRatio : ℂ) * penroseRotation ^ 2 - penroseRotation := by
      linear_combination penroseRotation * penroseRotation_sq
    _ = _ := by
      rw [penroseRotation_sq]
      linear_combination penroseRotation * hφ

private theorem penroseRotation_fourth : penroseRotation ^ 4 =
    penroseRotation - Real.goldenRatio := by
  have hφ : (Real.goldenRatio : ℂ) ^ 2 = Real.goldenRatio + 1 := by
    exact_mod_cast Real.goldenRatio_sq
  calc
    penroseRotation ^ 4 = (Real.goldenRatio : ℂ) * penroseRotation ^ 2 -
        (Real.goldenRatio : ℂ) * penroseRotation := by
      linear_combination penroseRotation * penroseRotation_cube
    _ = _ := by
      rw [penroseRotation_sq]
      linear_combination penroseRotation * hφ

theorem penroseRotation_fifth : penroseRotation ^ 5 = -1 := by
  rw [pow_succ, penroseRotation_fourth]
  linear_combination penroseRotation_sq

theorem penroseRotation_tenth : penroseRotation ^ 10 = 1 := by
  rw [show (10 : ℕ) = 5 * 2 by decide, pow_mul, penroseRotation_fifth]
  norm_num

noncomputable def penroseEdgeLength (i : Fin 4) : ℝ :=
  if i = 0 ∨ i = 3 then Real.goldenRatio else 1

def penroseEdgeTurn (kite reflected : Bool) : Fin 4 → Fin 10 :=
  if reflected then ![9, if kite then 2 else 3, if kite then 3 else 2, 6]
  else ![1, if kite then 8 else 7, if kite then 7 else 8, 4]

theorem penroseRotation_scaled :
    (Real.goldenRatio : ℂ) * penroseRotation = ⟨penroseWingX, penroseWingY⟩ := by
  have hφ : Real.goldenRatio ≠ 0 := Real.goldenRatio_pos.ne'
  apply Complex.ext
  · change Real.goldenRatio * (Real.goldenRatio / 2) - 0 * _ = penroseWingX
    unfold penroseWingX
    ring
  · change Real.goldenRatio * (penroseWingY / Real.goldenRatio) + 0 * _ = penroseWingY
    rw [zero_mul, add_zero, mul_div_cancel₀ _ hφ]

private theorem penroseRotation_pow_seven : penroseRotation ^ 7 = -penroseRotation ^ 2 := by
  rw [show (7 : ℕ) = 5 + 2 by decide, pow_add, penroseRotation_fifth, neg_one_mul]

private theorem penroseRotation_pow_eight : penroseRotation ^ 8 = -penroseRotation ^ 3 := by
  rw [show (8 : ℕ) = 5 + 3 by decide, pow_add, penroseRotation_fifth, neg_one_mul]

private theorem penroseRotation_pow_nine : penroseRotation ^ 9 = -penroseRotation ^ 4 := by
  rw [show (9 : ℕ) = 5 + 4 by decide, pow_add, penroseRotation_fifth, neg_one_mul]

theorem penroseEdge_vector (kite reflected : Bool) (i : Fin 4) :
    Complex.equivRealProd.symm (penroseVertex kite reflected (i + 1)) -
      Complex.equivRealProd.symm (penroseVertex kite reflected i) =
    (penroseEdgeLength i : ℂ) * penroseRotation ^ (penroseEdgeTurn kite reflected i).val := by
  have h₄ : (Real.goldenRatio : ℂ) * penroseRotation ^ 4 = ⟨-penroseWingX, penroseWingY⟩ := by
    rw [penroseRotation_fourth, mul_sub, penroseRotation_scaled]
    apply Complex.ext
    · change penroseWingX - (Real.goldenRatio * Real.goldenRatio - 0 * 0) = -penroseWingX
      unfold penroseWingX
      ring
    · simp only [Complex.sub_im, Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im,
        mul_zero, zero_mul, add_zero, sub_zero]
  have h₆ : penroseRotation ^ 6 = -penroseRotation := by
    rw [pow_succ, penroseRotation_fifth, neg_one_mul]
  have hφ : Real.goldenRatio ≠ 0 := Real.goldenRatio_pos.ne'
  have hre : penroseRotation.re = Real.goldenRatio / 2 := rfl
  have him : penroseRotation.im = penroseWingY / Real.goldenRatio := rfl
  fin_cases i <;> cases reflected <;> cases kite <;>
    simp only [penroseEdgeLength, penroseEdgeTurn, penroseVertex_zero,
      penroseVertex_one, penroseVertex_two, penroseVertex_three, Bool.false_eq_true,
      if_false, if_true, Matrix.cons_val_zero, Matrix.cons_val_succ,
      Fin.isValue, Fin.reduceAdd, Fin.reduceEq, false_or, or_true, true_or, or_false,
      Fin.val_ofNat, Nat.reduceMod, penroseRotation_pow_seven,
      penroseRotation_pow_eight, penroseRotation_pow_nine, h₆, mul_neg, h₄, penroseRotation_sq,
      penroseRotation_cube, pow_one, penroseRotation_scaled, Complex.ofReal_one, one_mul,
      Complex.equivRealProd_symm_apply] <;>
    apply Complex.ext <;>
    simp [Complex.sub_re, Complex.sub_im, Complex.neg_re, Complex.neg_im,
      Complex.ofReal_re, Complex.ofReal_im, hre, him, penroseWingX,
      penroseRotation_pow_seven, penroseRotation_pow_eight, penroseRotation_pow_nine,
      penroseRotation_fourth, penroseRotation_sq, penroseRotation_cube,
      penroseRotation_scaled, h₆, h₄, penroseAxis, Bool.false_eq_true, if_true,
      if_false, Real.goldenRatio_sq] <;>
    field_simp [hφ] <;> ring_nf <;> norm_num [Real.sq_sqrt] <;> ring

end MO407222
end MO407222_PenroseEdges
section MO407222_PenroseAdjacency

open Set OMA.S_mo_407222

namespace MO407222

theorem penroseWingX_gt_one : 1 < penroseWingX := by
  unfold penroseWingX
  nlinarith [Real.goldenRatio_sq, Real.goldenRatio_pos]

theorem penroseWingX_lt_three_halves : penroseWingX < 3 / 2 := by
  unfold penroseWingX
  nlinarith [Real.goldenRatio_sq, Real.goldenRatio_pos, Real.goldenRatio_lt_two]

theorem two_penroseWingX_sub_one : 2 * penroseWingX - 1 = Real.goldenRatio := by
  unfold penroseWingX
  nlinarith [Real.goldenRatio_sq]

theorem dart_reflex_point_mem_region {t : ℝ} (ht0 : 0 < t) (ht : t < 1 / 2) :
    ((1 : ℝ) - t * (penroseWingX - 1), -t * penroseWingY) ∈ penroseRegion false false := by
  have hw1 : 1 < penroseWingX := penroseWingX_gt_one
  have hφ : 2 * penroseWingX - 1 = Real.goldenRatio := two_penroseWingX_sub_one
  have hφ2 : Real.goldenRatio < 2 := Real.goldenRatio_lt_two
  set α : ℝ := 2 * t * (penroseWingX - 1) with hαdef
  set β : ℝ := 1 - t * (2 * penroseWingX - 1) with hβdef
  have hα : 0 ≤ α := by rw [hαdef]; positivity
  have hβ : 0 ≤ β := by rw [hβdef]; nlinarith
  have hsum : α + β + t = 1 := by rw [hαdef, hβdef]; ring
  have hmem : α • (0 : Plane) + β • (1, 0) + t • (penroseWingX, -penroseWingY) ∈
      convexHull ℝ ({(0 : Plane), (1, 0), (penroseWingX, -penroseWingY)} : Set Plane) := by
    have h := (convex_convexHull ℝ
      ({(0 : Plane), (1, 0), (penroseWingX, -penroseWingY)} : Set Plane)).sum_mem
      (t := Finset.univ) (w := ![α, β, t]) (z := ![0, (1, 0), (penroseWingX, -penroseWingY)])
      (by
        intro i _
        fin_cases i <;> simp [hα, hβ, ht0.le])
      (by simp [Fin.sum_univ_three, hsum])
      (by
        intro i _
        fin_cases i <;> exact subset_convexHull ℝ _ (by simp))
    convert h using 1
    simp [Fin.sum_univ_three]
  have hEq : α • (0 : Plane) + β • (1, 0) + t • (penroseWingX, -penroseWingY) =
      ((1 : ℝ) - t * (penroseWingX - 1), -t * penroseWingY) := by
    rw [hαdef, hβdef]
    apply Prod.ext
    · simp
      ring
    · simp
  have hset : ({(0 : Plane), (1, 0), (penroseWingX, -penroseWingY)} : Set Plane) =
      ({penroseVertex false false 0, penroseVertex false false 3,
        penroseVertex false false 2} : Set Plane) := by
    ext x
    simp [penroseVertex, penroseAxis]
    tauto
  rw [penroseRegion, ← hset]
  exact Or.inr (hEq ▸ hmem)

end MO407222
end MO407222_PenroseAdjacency
section MO407222_PenroseDartInterior

open Set OMA.S_mo_407222

namespace MO407222

theorem mem_interior_axis_triangle {d x y u v : ℝ} (hd : d ≠ 0) (hy : y ≠ 0)
    (hu : 0 < u) (hv : 0 < v) (hw : u + v < 1) :
    u • ((d, 0) : Plane) + v • (x, y) ∈
      _root_.interior (convexHull ℝ ({(0 : Plane), (d, 0), (x, y)} : Set Plane)) := by
  let b (p : Plane) : ℝ := p.2 / y
  let a (p : Plane) : ℝ := (p.1 - x * b p) / d
  let c (p : Plane) : ℝ := 1 - a p - b p
  have hb : Continuous b := continuous_snd.div_const y
  have ha : Continuous a := (continuous_fst.sub (continuous_const.mul hb)).div_const d
  have hc : Continuous c := (continuous_const.sub ha).sub hb
  let U : Set Plane := {p | 0 < c p} ∩ {p | 0 < a p} ∩ {p | 0 < b p}
  have hU : IsOpen U :=
    ((isOpen_lt continuous_const hc).inter (isOpen_lt continuous_const ha)).inter
      (isOpen_lt continuous_const hb)
  apply mem_interior.mpr
  refine ⟨U, ?_, hU, ?_⟩
  · intro p hp
    obtain ⟨⟨hpc, hpa⟩, hpb⟩ := hp
    change 0 < c p at hpc
    change 0 < a p at hpa
    change 0 < b p at hpb
    have hsum : c p + a p + b p = 1 := by dsimp [c]; ring
    have hmem := (convex_convexHull ℝ
      ({(0 : Plane), (d, 0), (x, y)} : Set Plane)).sum_mem
      (t := Finset.univ) (w := ![c p, a p, b p]) (z := ![0, (d, 0), (x, y)])
      (by
        intro i _
        fin_cases i <;> simp [hpc.le, hpa.le, hpb.le])
      (by simp [Fin.sum_univ_three, hsum])
      (by
        intro i _
        fin_cases i <;> exact subset_convexHull ℝ _ (by simp))
    have heq : c p • (0 : Plane) + a p • (d, 0) + b p • (x, y) = p := by
      apply Prod.ext
      · change c p * 0 + a p * d + b p * x = p.1
        simp only [a, div_mul_cancel₀ _ hd]
        ring
      · change c p * 0 + a p * 0 + b p * y = p.2
        simp [b, hy]
    have hmem' : c p • (0 : Plane) + a p • (d, 0) + b p • (x, y) ∈
        convexHull ℝ ({(0 : Plane), (d, 0), (x, y)} : Set Plane) := by
      simpa [Fin.sum_univ_three] using hmem
    rwa [heq] at hmem'
  · let p : Plane := u • ((d, 0) : Plane) + v • (x, y)
    change (0 < c p ∧ 0 < a p) ∧ 0 < b p
    have hpb : b p = v := by
      change (u * 0 + v * y) / y = v
      simp [hy]
    have hpa : a p = u := by
      change (u * d + v * x - x * b p) / d = u
      rw [hpb]
      rw [show u * d + v * x - x * v = u * d by ring, mul_div_cancel_right₀ _ hd]
    have hpc : 0 < c p := by
      dsimp [c]
      rw [hpa, hpb]
      linarith
    exact ⟨⟨hpc, hpa ▸ hu⟩, hpb ▸ hv⟩

private theorem dart_reflex_extension_mem_triangle {y t : ℝ} (hy : y ≠ 0)
    (ht0 : 0 < t) (ht : t < 1 / 2) :
    (1, 0) + t • ((1, 0) - (penroseWingX, -y) : Plane) ∈
      _root_.interior (convexHull ℝ ({(0 : Plane), (1, 0), (penroseWingX, y)} : Set Plane)) := by
  have hu : 0 < 1 - t * (2 * penroseWingX - 1) := by
    rw [two_penroseWingX_sub_one]
    nlinarith [mul_lt_mul_of_pos_left Real.goldenRatio_lt_two ht0]
  have hw : (1 - t * (2 * penroseWingX - 1)) + t < 1 := by
    nlinarith [mul_pos (sub_pos.mpr penroseWingX_gt_one) ht0]
  convert mem_interior_axis_triangle one_ne_zero hy hu ht0 hw using 1
  apply Prod.ext
  · simp
    ring
  · simp

theorem dart_reflex_extension_mem_interior (reflected : Bool) (wing : Fin 4)
    (hwing : wing = 1 ∨ wing = 3) {t : ℝ} (ht0 : 0 < t) (ht : t < 1 / 2) :
    penroseVertex false reflected 2 + t •
      (penroseVertex false reflected 2 - penroseVertex false reflected wing) ∈
        _root_.interior (penroseRegion false reflected) := by
  have hy := penroseWingY_pos.ne'
  have hpos := dart_reflex_extension_mem_triangle hy ht0 ht
  have hneg := dart_reflex_extension_mem_triangle (neg_ne_zero.mpr hy) ht0 ht
  have hswap (w : Plane) : ({0, w, (1, 0)} : Set Plane) = {0, (1, 0), w} := by
    ext p
    simp only [mem_insert_iff, mem_singleton_iff]
    tauto
  rcases hwing with rfl | rfl
  · cases reflected <;>
      simp only [penroseRegion, penroseVertex_zero, penroseVertex_one, penroseVertex_two,
        penroseVertex_three, penroseAxis, Bool.false_eq_true, if_false, if_true] <;>
      apply interior_mono subset_union_right <;>
      rw [hswap] <;>
      first | simpa only [neg_neg] using hneg | exact hpos
  · cases reflected <;>
      simp only [penroseRegion, penroseVertex_zero, penroseVertex_one, penroseVertex_two,
        penroseVertex_three, penroseAxis, Bool.false_eq_true, if_false, if_true] <;>
      apply interior_mono subset_union_left <;>
      rw [hswap] <;>
      first | simpa only [neg_neg] using hneg | exact hpos

end MO407222
end MO407222_PenroseDartInterior
section MO407222_PenroseEdgeAlignment

open Set OMA.S_mo_407222

namespace MO407222

theorem penroseChart_edgeSet (t : Tile) (kite reflected : Bool)
    (F : Plane ≃ᵃ[ℝ] Plane) (e : Fin 4 ≃ Fin t.sideCount)
    (hcycle : ∀ a, finRotate t.sideCount (e a) = e (a + 1))
    (hvertex : ∀ a, t.polygon (e a) = F (penroseVertex kite reflected a)) (a : Fin 4) :
    t.polygon.edgeSet ℝ (e a) = segment ℝ (F (penroseVertex kite reflected a))
      (F (penroseVertex kite reflected (a + 1))) := by
  rw [Polygon.edgeSet, affineSegment_eq_segment, hcycle, hvertex, hvertex]

private theorem penroseEdgeLength_pos (i : Fin 4) : 0 < penroseEdgeLength i := by
  unfold penroseEdgeLength
  split
  · exact Real.goldenRatio_pos
  · exact zero_lt_one

theorem penroseEdgeLength_eq_one_iff (i : Fin 4) :
    penroseEdgeLength i = 1 ↔ i = 1 ∨ i = 2 := by
  fin_cases i <;> simp [penroseEdgeLength, ne_of_gt Real.one_lt_goldenRatio]

private theorem penroseChart_edge_norm (kite reflected : Bool) (a : Fin 4)
    (c s : ℂ) (hs : s ≠ 0) :
    ‖Complex.equivRealProd.symm (cartesianSimilarity c s hs (penroseVertex kite reflected (a + 1))) -
      Complex.equivRealProd.symm (cartesianSimilarity c s hs (penroseVertex kite reflected a))‖ =
      ‖s‖ * penroseEdgeLength a := by
  have hrot : ‖penroseRotation‖ = 1 := by
    apply (sq_eq_sq₀ (norm_nonneg _) zero_le_one).mp
    rw [← Complex.normSq_eq_norm_sq, penroseRotation_normSq, one_pow]
  simp only [cartesianSimilarity_apply, Equiv.symm_apply_apply]
  rw [show c + s * Complex.equivRealProd.symm (penroseVertex kite reflected (a + 1)) -
      (c + s * Complex.equivRealProd.symm (penroseVertex kite reflected a)) =
      s * (Complex.equivRealProd.symm (penroseVertex kite reflected (a + 1)) -
        Complex.equivRealProd.symm (penroseVertex kite reflected a)) by ring,
    penroseEdge_vector, norm_mul, norm_mul, norm_pow, hrot, one_pow, mul_one,
    Complex.norm_real, Real.norm_eq_abs, abs_of_pos (penroseEdgeLength_pos a)]

theorem penroseChart_edge_length_eq (kite reflected kite' reflected' : Bool)
    (a b : Fin 4) (c s c' s' : ℂ) (hs : s ≠ 0) (hs' : s' ≠ 0) (hscale : ‖s‖ = ‖s'‖)
    (hedge : segment ℝ (cartesianSimilarity c s hs (penroseVertex kite reflected a))
      (cartesianSimilarity c s hs (penroseVertex kite reflected (a + 1))) =
      segment ℝ (cartesianSimilarity c' s' hs' (penroseVertex kite' reflected' b))
        (cartesianSimilarity c' s' hs' (penroseVertex kite' reflected' (b + 1)))) :
    penroseEdgeLength a = penroseEdgeLength b := by
  let F := cartesianSimilarity c s hs
  let G := cartesianSimilarity c' s' hs'
  obtain ⟨h₁, h₂⟩ | ⟨h₁, h₂⟩ := segment_endpoints
    (F.injective.ne (penroseVertex_adjacent_ne kite reflected a))
    (G.injective.ne (penroseVertex_adjacent_ne kite' reflected' b)) hedge
  · apply mul_left_cancel₀ (norm_ne_zero_iff.mpr hs)
    rw [← penroseChart_edge_norm kite reflected a c s hs, hscale,
      ← penroseChart_edge_norm kite' reflected' b c' s' hs', h₁, h₂]
  · apply mul_left_cancel₀ (norm_ne_zero_iff.mpr hs)
    rw [← penroseChart_edge_norm kite reflected a c s hs, hscale,
      ← penroseChart_edge_norm kite' reflected' b c' s' hs', h₁, h₂, norm_sub_rev]

def penroseShortEdgeWing (a : Fin 4) : Fin 4 := if a = 1 then 1 else 3

theorem penroseShortEdgeWing_cases (a : Fin 4) :
    penroseShortEdgeWing a = 1 ∨ penroseShortEdgeWing a = 3 := by
  unfold penroseShortEdgeWing
  split <;> simp

private theorem penrose_short_edge_as_segment (kite reflected : Bool)
    (F : Plane ≃ᵃ[ℝ] Plane) (a : Fin 4) (ha : a = 1 ∨ a = 2) :
    segment ℝ (F (penroseVertex kite reflected a)) (F (penroseVertex kite reflected (a + 1))) =
      segment ℝ (F (penroseVertex kite reflected 2))
        (F (penroseVertex kite reflected (penroseShortEdgeWing a))) := by
  rcases ha with rfl | rfl
  · exact segment_symm ℝ _ _
  · rfl

private theorem penrose_tip_ne_wing (kite reflected : Bool) (w : Fin 4) (hw : w = 1 ∨ w = 3) :
    penroseVertex kite reflected 2 ≠ penroseVertex kite reflected w := by
  rcases hw with rfl | rfl
  · exact (penroseVertex_adjacent_ne kite reflected 1).symm
  · exact penroseVertex_adjacent_ne kite reflected 2

theorem penrose_same_type_short_edge_align (kite reflected reflected' : Bool)
    (F G : Plane ≃ᵃ[ℝ] Plane) (a b : Fin 4) (ha : a = 1 ∨ a = 2) (hb : b = 1 ∨ b = 2)
    (mark : Plane → Bool)
    (hF : ∀ i, mark (F (penroseVertex kite reflected i)) = penroseVertexMark kite i)
    (hG : ∀ i, mark (G (penroseVertex kite reflected' i)) = penroseVertexMark kite i)
    (hedge : segment ℝ (F (penroseVertex kite reflected a)) (F (penroseVertex kite reflected (a + 1))) =
      segment ℝ (G (penroseVertex kite reflected' b)) (G (penroseVertex kite reflected' (b + 1)))) :
    F (penroseVertex kite reflected 2) = G (penroseVertex kite reflected' 2) ∧
      F (penroseVertex kite reflected (penroseShortEdgeWing a)) =
        G (penroseVertex kite reflected' (penroseShortEdgeWing b)) := by
  rw [penrose_short_edge_as_segment kite reflected F a ha,
    penrose_short_edge_as_segment kite reflected' G b hb] at hedge
  let w := penroseShortEdgeWing a
  let z := penroseShortEdgeWing b
  have hw : w = 1 ∨ w = 3 := penroseShortEdgeWing_cases a
  have hz : z = 1 ∨ z = 3 := penroseShortEdgeWing_cases b
  rcases segment_endpoints (F.injective.ne (penrose_tip_ne_wing kite reflected w hw))
    (G.injective.ne (penrose_tip_ne_wing kite reflected' z hz)) hedge with ⟨h₁, h₂⟩ | ⟨h₁, _⟩
  · exact ⟨h₁.symm, h₂.symm⟩
  · have h := (hG 2).symm.trans ((congrArg mark h₁).trans (hF w))
    rcases hw with hh | hh <;> rw [hh] at h <;> cases kite <;> contradiction

theorem penrose_mixed_type_short_edge_align (reflected reflected' : Bool)
    (F G : Plane ≃ᵃ[ℝ] Plane) (a b : Fin 4) (ha : a = 1 ∨ a = 2) (hb : b = 1 ∨ b = 2)
    (mark : Plane → Bool)
    (hF : ∀ i, mark (F (penroseVertex true reflected i)) = penroseVertexMark true i)
    (hG : ∀ i, mark (G (penroseVertex false reflected' i)) = penroseVertexMark false i)
    (hedge : segment ℝ (F (penroseVertex true reflected a)) (F (penroseVertex true reflected (a + 1))) =
      segment ℝ (G (penroseVertex false reflected' b)) (G (penroseVertex false reflected' (b + 1)))) :
    G (penroseVertex false reflected' 2) = F (penroseVertex true reflected (penroseShortEdgeWing a)) ∧
      G (penroseVertex false reflected' (penroseShortEdgeWing b)) = F (penroseVertex true reflected 2) := by
  rw [penrose_short_edge_as_segment true reflected F a ha,
    penrose_short_edge_as_segment false reflected' G b hb] at hedge
  rcases segment_endpoints
    (F.injective.ne (penrose_tip_ne_wing true reflected _ (penroseShortEdgeWing_cases a)))
    (G.injective.ne (penrose_tip_ne_wing false reflected' _ (penroseShortEdgeWing_cases b))) hedge with
      ⟨h, _⟩ | ⟨h₁, h₂⟩
  · have h' := (hG 2).symm.trans ((congrArg mark h).trans (hF 2))
    contradiction
  · exact ⟨h₁, h₂⟩

end MO407222
end MO407222_PenroseEdgeAlignment
section MO407222_PenroseShortEdges

open Set OMA.S_mo_407222

namespace MO407222

private theorem penrose_chart_extension (F : Plane ≃ᵃ[ℝ] Plane) (a b : Plane) (t : ℝ) :
    F (a + t • (a - b)) = F a + t • (F a - F b) := by
  rw [add_comm a (t • (a - b)), add_comm (F a) (t • (F a - F b))]
  change F.toAffineMap (t • (a -ᵥ b) +ᵥ a) =
    t • (F.toAffineMap a -ᵥ F.toAffineMap b) +ᵥ F.toAffineMap a
  rw [← F.toAffineMap.linearMap_vsub, ← F.toAffineMap.linear.map_smul, ← F.toAffineMap.map_vadd]

private theorem dart_chart_extension_mem_interior (T : PlaneTiling) (i : T.Cell)
    (reflected : Bool) (F : Plane ≃ᵃ[ℝ] Plane) (e : Fin 4 ≃ Fin (T.tile i).sideCount)
    (hcycle : ∀ j, finRotate (T.tile i).sideCount (e j) = e (j + 1))
    (hvertex : ∀ j, (T.tile i).polygon (e j) = F (penroseVertex false reflected j))
    (w : Fin 4) {t : ℝ}
    (ht : penroseVertex false reflected 2 + t •
        (penroseVertex false reflected 2 - penroseVertex false reflected w) ∈
      _root_.interior (penroseRegion false reflected)) :
    F (penroseVertex false reflected 2) + t •
        (F (penroseVertex false reflected 2) - F (penroseVertex false reflected w)) ∈
      _root_.interior (T.tile i).region := by
  let E := F.toContinuousAffineEquiv.toHomeomorph
  rw [markedPenroseTile_chart_region T i false reflected F e hcycle hvertex,
    ← penrose_chart_extension]
  change E _ ∈ _root_.interior (E '' penroseRegion false reflected)
  rw [← E.image_interior]
  exact mem_image_of_mem E ht

theorem darts_eq_of_short_edge_aligned {T : PlaneTiling} (i j : T.Cell) (r r' : Bool)
    (F G : Plane ≃ᵃ[ℝ] Plane) (e : Fin 4 ≃ Fin (T.tile i).sideCount)
    (f : Fin 4 ≃ Fin (T.tile j).sideCount)
    (hcycle : ∀ a, finRotate (T.tile i).sideCount (e a) = e (a + 1))
    (hcycle' : ∀ a, finRotate (T.tile j).sideCount (f a) = f (a + 1))
    (hv : ∀ a, (T.tile i).polygon (e a) = F (penroseVertex false r a))
    (hv' : ∀ a, (T.tile j).polygon (f a) = G (penroseVertex false r' a))
    {w z : Fin 4} (hw : w = 1 ∨ w = 3) (hz : z = 1 ∨ z = 3)
    (hreflex : F (penroseVertex false r 2) = G (penroseVertex false r' 2))
    (hwing : F (penroseVertex false r w) = G (penroseVertex false r' z)) : i = j := by
  have ht₀ : (0 : ℝ) < 1 / 4 := by norm_num
  have ht₁ : (1 / 4 : ℝ) < 1 / 2 := by norm_num
  have hinside := dart_chart_extension_mem_interior T i r F e hcycle hv w
    (dart_reflex_extension_mem_interior r w hw ht₀ ht₁)
  have hinside' := dart_chart_extension_mem_interior T j r' G f hcycle' hv' z
    (dart_reflex_extension_mem_interior r' z hz ht₀ ht₁)
  rw [hreflex, hwing] at hinside
  exact tile_eq_of_mem_interior_mem hinside (interior_subset hinside')

theorem dart_short_edges_kite {T : PlaneTiling} (hedgeToEdge : T.edgeToEdge)
    {short : ℝ} (hshort : 0 < short) {mark : Plane → Bool}
    (hmark : ∀ i : T.Cell, IsMarkedPenroseTile (T.tile i) short mark)
    (i : T.Cell) (r : Bool) (c s : ℂ) (hs : s ≠ 0) (hscale : ‖s‖ = short)
    (e : Fin 4 ≃ Fin (T.tile i).sideCount)
    (hcycle : ∀ a, finRotate (T.tile i).sideCount (e a) = e (a + 1))
    (hv : ∀ a, (T.tile i).polygon (e a) = cartesianSimilarity c s hs (penroseVertex false r a))
    (hm : ∀ a, mark ((T.tile i).polygon (e a)) = penroseVertexMark false a)
    (a : Fin 4) (ha : a = 1 ∨ a = 2) :
    ∃ (j : T.Cell) (r' : Bool) (c' s' : ℂ) (hs' : s' ≠ 0)
      (f : Fin 4 ≃ Fin (T.tile j).sideCount) (b : Fin 4),
      j ≠ i ∧ (b = 1 ∨ b = 2) ∧
      (T.tile i).polygon.edgeSet ℝ (e a) = (T.tile j).polygon.edgeSet ℝ (f b) ∧
      ‖s'‖ = short ∧
      (∀ k, finRotate (T.tile j).sideCount (f k) = f (k + 1)) ∧
      (∀ k, (T.tile j).polygon (f k) = cartesianSimilarity c' s' hs' (penroseVertex true r' k)) ∧
      (∀ k, mark ((T.tile j).polygon (f k)) = penroseVertexMark true k) := by
  obtain ⟨j, b', hji, hshared⟩ := hedgeToEdge i (e a)
  obtain ⟨kite, r', c', s', hs', hscale', f, hcycle', hv', hm'⟩ :=
    markedPenroseTile_chart (T.tile j) hshort (hmark j)
  let b := f.symm b'
  have hshared' : (T.tile i).polygon.edgeSet ℝ (e a) = (T.tile j).polygon.edgeSet ℝ (f b) := by
    simpa [b] using hshared
  let F := cartesianSimilarity c s hs
  let G := cartesianSimilarity c' s' hs'
  have hseg := hshared'
  rw [penroseChart_edgeSet (T.tile i) false r F e hcycle hv a,
    penroseChart_edgeSet (T.tile j) kite r' G f hcycle' hv' b] at hseg
  have hlen := penroseChart_edge_length_eq false r kite r' a b c s c' s' hs hs'
    (hscale.trans hscale'.symm) hseg
  have hb : b = 1 ∨ b = 2 := (penroseEdgeLength_eq_one_iff b).mp
    (hlen.symm.trans ((penroseEdgeLength_eq_one_iff a).mpr ha))
  cases kite with
  | false =>
    have hF (k : Fin 4) : mark (F (penroseVertex false r k)) = penroseVertexMark false k := by
      rw [← hv k]
      exact hm k
    have hG (k : Fin 4) : mark (G (penroseVertex false r' k)) = penroseVertexMark false k := by
      rw [← hv' k]
      exact hm' k
    obtain ⟨hreflex, hwing⟩ :=
      penrose_same_type_short_edge_align false r r' F G a b ha hb mark hF hG hseg
    let w := penroseShortEdgeWing a
    let z := penroseShortEdgeWing b
    have hw : w = 1 ∨ w = 3 := penroseShortEdgeWing_cases a
    have hz : z = 1 ∨ z = 3 := penroseShortEdgeWing_cases b
    exact (hji.symm (darts_eq_of_short_edge_aligned i j r r' F G e f
      hcycle hcycle' hv hv' hw hz hreflex hwing)).elim
  | true => exact ⟨j, r', c', s', hs', f, b, hji, hb, hshared', hscale', hcycle', hv', hm'⟩

end MO407222
end MO407222_PenroseShortEdges
section MO407222_PenroseKiteNeighbors

open Set OMA.S_mo_407222

namespace MO407222

private noncomputable def kiteWingHeight (below : Bool) : ℝ :=
  if below then -penroseWingY else penroseWingY

noncomputable def kiteWingOffset (below : Bool) : ℂ :=
  ⟨penroseWingX - Real.goldenRatio, kiteWingHeight below⟩

private theorem kiteWingOffset_mul (b : Bool) : kiteWingOffset b * kiteWingOffset (!b) = 1 := by
  have hre : (penroseWingX - Real.goldenRatio) ^ 2 + penroseWingY ^ 2 = 1 := by
    rw [penroseWingY_sq]
    unfold penroseWingX
    linear_combination (1 - Real.goldenRatio) * Real.goldenRatio_sq
  cases b <;> apply Complex.ext <;>
    simp only [kiteWingOffset, kiteWingHeight, Bool.not_true, Bool.not_false, Bool.false_eq_true,
      if_false, if_true, Complex.mul_re, Complex.mul_im, Complex.one_re, Complex.one_im] <;>
    nlinarith only [hre]

private theorem kiteWingOffset_add (b : Bool) :
    kiteWingOffset b + kiteWingOffset (!b) = 1 - (Real.goldenRatio : ℂ) := by
  cases b <;> apply Complex.ext <;>
    simp only [kiteWingOffset, kiteWingHeight, Bool.not_true, Bool.not_false, Bool.false_eq_true,
      if_false, if_true, Complex.add_re, Complex.add_im, Complex.sub_re, Complex.sub_im,
      Complex.one_re, Complex.one_im, Complex.ofReal_re, Complex.ofReal_im] <;>
    linarith [two_penroseWingX_sub_one]

private theorem kiteWingOffset_ne_zero (b : Bool) : kiteWingOffset b ≠ 0 := by
  intro h
  simpa [h] using kiteWingOffset_mul b

private theorem kiteWingOffset_sq (b : Bool) :
    kiteWingOffset b ^ 2 = (kiteWingOffset (!b) - 1) / (Real.goldenRatio : ℂ) := by
  have hφ : (Real.goldenRatio : ℂ) ≠ 0 := by exact_mod_cast Real.goldenRatio_ne_zero
  have hs : (Real.goldenRatio : ℂ) ^ 2 = Real.goldenRatio + 1 := by
    exact_mod_cast Real.goldenRatio_sq
  apply (eq_div_iff hφ).mpr
  linear_combination ((Real.goldenRatio : ℂ) * kiteWingOffset b - 1) * kiteWingOffset_add b -
    (Real.goldenRatio : ℂ) * kiteWingOffset_mul b - kiteWingOffset b * hs

private theorem kiteWingOffset_sq_ne (b : Bool) :
    kiteWingOffset b ^ 2 ≠ kiteWingOffset (!b) ^ 2 := by
  intro h
  rw [kiteWingOffset_sq b, kiteWingOffset_sq (!b), Bool.not_not] at h
  have hd : (Real.goldenRatio : ℂ) ≠ 0 := by exact_mod_cast Real.goldenRatio_ne_zero
  have hi := congrArg Complex.im ((div_left_inj' hd).mp h)
  cases b <;> simp [kiteWingOffset, kiteWingHeight] at hi <;> linarith [penroseWingY_pos]

private theorem kiteRegion_has_half (r b : Bool) :
    convexHull ℝ ({(0 : Plane), (Real.goldenRatio, 0), (penroseWingX, kiteWingHeight b)} : Set Plane)
      ⊆ penroseRegion true r := by
  have hswap (p q : Plane) : ({0, p, q} : Set Plane) = {0, q, p} := by
    ext z
    simp only [mem_insert_iff, mem_singleton_iff]
    tauto
  rw [hswap]
  cases r <;> cases b <;>
    simp only [kiteWingHeight, penroseRegion, penroseAxis, penroseVertex_zero,
      penroseVertex_one, penroseVertex_two, penroseVertex_three, Bool.false_eq_true, if_false,
      if_true] <;>
    first | exact subset_union_left | exact subset_union_right

private theorem kiteRegion_reflection (r s : Bool) : penroseRegion true r = penroseRegion true s := by
  cases r <;> cases s <;> try rfl
  all_goals
    simp only [penroseRegion, penroseVertex_one, penroseVertex_three, Bool.false_eq_true, if_false,
      if_true, union_comm]
    rfl

private theorem kite_overlap_reference_interior (r b : Bool) :
    Complex.equivRealProd ((Real.goldenRatio : ℂ) + ((1 / 4 : ℝ) : ℂ) * kiteWingOffset b ^ 2) ∈
      _root_.interior (penroseRegion true r) := by
  let φ := Real.goldenRatio
  let t : ℝ := 1 / 4
  have ht : 0 < t := by norm_num [t]
  have ht' : t < 1 := by norm_num [t]
  have hφ : 0 < φ := Real.goldenRatio_pos
  have hy : kiteWingHeight (!b) ≠ 0 := by
    cases b <;> simp [kiteWingHeight, penroseWingY_pos.ne']
  have hu : 0 < 1 - t := sub_pos.mpr ht'
  have hv : 0 < t / φ := div_pos ht hφ
  have hlt : (1 - t) + t / φ < 1 := by
    have htφ : t / φ < t := (div_lt_iff₀ hφ).2
      (lt_mul_of_one_lt_right ht Real.one_lt_goldenRatio)
    linarith
  apply interior_mono (kiteRegion_has_half r (!b))
  have h := mem_interior_axis_triangle (x := penroseWingX) hφ.ne' hy hu hv hlt
  have hφc : (φ : ℂ) ≠ 0 := by exact_mod_cast hφ.ne'
  have hφsq : (φ : ℂ) ^ 2 = (φ : ℂ) + 1 := by exact_mod_cast Real.goldenRatio_sq
  have hpoint : (φ : ℂ) + (t : ℂ) * kiteWingOffset b ^ 2 =
      (↑(1 - t) : ℂ) * (φ : ℂ) + (↑(t / φ) : ℂ) * (kiteWingOffset (!b) + (φ : ℂ)) := by
    rw [kiteWingOffset_sq]
    change (φ : ℂ) + (t : ℂ) * ((kiteWingOffset (!b) - 1) / (φ : ℂ)) = _
    push_cast
    apply (mul_left_cancel₀ hφc)
    simp only [mul_add]
    field_simp [hφc]
    linear_combination (t : ℂ) * hφsq
  change Complex.equivRealProd ((φ : ℂ) + (t : ℂ) * kiteWingOffset b ^ 2) ∈
    _root_.interior (convexHull ℝ ({(0 : Plane), (φ, 0), (penroseWingX, kiteWingHeight (!b))} : Set Plane))
  rw [hpoint]
  convert h using 1
  apply Prod.ext <;>
    simp only [Complex.equivRealProd_apply, Complex.mul_re, Complex.mul_im, Complex.add_re,
      Complex.add_im, Complex.ofReal_re, Complex.ofReal_im, kiteWingOffset, Prod.fst_add,
      Prod.snd_add, Prod.smul_fst, Prod.smul_snd, smul_eq_mul, mul_zero, zero_mul, sub_zero,
      add_zero, zero_add, φ, sub_add_cancel]

structure PenroseTileChart (t : Tile) (short : ℝ) (mark : Plane → Bool) where
  kite : Bool
  reflected : Bool
  center : ℂ
  scale : ℂ
  scale_ne : scale ≠ 0
  norm_scale : ‖scale‖ = short
  index : Fin 4 ≃ Fin t.sideCount
  cycle : ∀ a, finRotate t.sideCount (index a) = index (a + 1)
  vertex : ∀ a, t.polygon (index a) =
    cartesianSimilarity center scale scale_ne (penroseVertex kite reflected a)
  marks : ∀ a, mark (t.polygon (index a)) = penroseVertexMark kite a

namespace PenroseTileChart

theorem nonempty_of_marked {t : Tile} {short : ℝ} {mark : Plane → Bool}
    (hs : 0 < short) (h : IsMarkedPenroseTile t short mark) :
    Nonempty (PenroseTileChart t short mark) := by
  obtain ⟨k, r, c, s, hn, hnorm, e, hc, hv, hm⟩ := markedPenroseTile_chart t hs h
  exact ⟨⟨k, r, c, s, hn, hnorm, e, hc, hv, hm⟩⟩

noncomputable def affine {t : Tile} {short : ℝ} {mark : Plane → Bool}
    (K : PenroseTileChart t short mark) : Plane ≃ᵃ[ℝ] Plane :=
  cartesianSimilarity K.center K.scale K.scale_ne

theorem region_eq {T : PlaneTiling} {i : T.Cell} {short : ℝ} {mark : Plane → Bool}
    (K : PenroseTileChart (T.tile i) short mark) :
    (T.tile i).region = K.affine '' penroseRegion K.kite K.reflected :=
  markedPenroseTile_chart_region T i K.kite K.reflected K.affine K.index K.cycle K.vertex

private theorem kite_region_eq {T : PlaneTiling} {i : T.Cell} {short : ℝ} {mark : Plane → Bool}
    (K : PenroseTileChart (T.tile i) short mark) (hk : K.kite = true) :
    (T.tile i).region = K.affine '' penroseRegion true K.reflected := by
  rw [K.region_eq, hk]

theorem edge_eq {t : Tile} {short : ℝ} {mark : Plane → Bool}
    (K : PenroseTileChart t short mark) (a : Fin 4) :
    t.polygon.edgeSet ℝ (K.index a) = segment ℝ (K.affine (penroseVertex K.kite K.reflected a))
      (K.affine (penroseVertex K.kite K.reflected (a + 1))) :=
  penroseChart_edgeSet t K.kite K.reflected K.affine K.index K.cycle K.vertex a

theorem vertex_mark {t : Tile} {short : ℝ} {mark : Plane → Bool}
    (K : PenroseTileChart t short mark) (a : Fin 4) :
    mark (K.affine (penroseVertex K.kite K.reflected a)) = penroseVertexMark K.kite a := by
  exact (congrArg mark (K.vertex a)).symm.trans (K.marks a)

end PenroseTileChart

def kiteWingBelow (r : Bool) (w : Fin 4) : Bool := if w = 1 then r else !r

theorem kite_wing_offset (r : Bool) (w : Fin 4) (hw : w = 1 ∨ w = 3) :
    Complex.equivRealProd.symm (penroseVertex true r w) =
      (Real.goldenRatio : ℂ) + kiteWingOffset (kiteWingBelow r w) := by
  rcases hw with rfl | rfl <;> cases r <;> apply Complex.ext <;>
    simp [kiteWingBelow, kiteWingOffset, kiteWingHeight, Complex.add_re, Complex.add_im,
      Complex.equivRealProd_symm_apply]

theorem kite_across_aligned_short_edge {T : PlaneTiling} {i j : T.Cell} {short : ℝ}
    {mark : Plane → Bool} (hij : i ≠ j)
    (K : PenroseTileChart (T.tile i) short mark) (L : PenroseTileChart (T.tile j) short mark)
    (hk : K.kite = true) (hl : L.kite = true) {w z : Fin 4}
    (hw : w = 1 ∨ w = 3) (hz : z = 1 ∨ z = 3)
    (hC : K.affine (penroseVertex true K.reflected 2) = L.affine (penroseVertex true L.reflected 2))
    (hW : K.affine (penroseVertex true K.reflected w) = L.affine (penroseVertex true L.reflected z)) :
    L.scale = K.scale * kiteWingOffset (kiteWingBelow K.reflected w) ^ 2 ∧
    kiteWingBelow L.reflected z = !kiteWingBelow K.reflected w ∧
    K.affine (Complex.equivRealProd ((Real.goldenRatio : ℂ) + ((1 / 4 : ℝ) : ℂ))) ∈
      _root_.interior (T.tile j).region := by
  let φ : ℂ := Real.goldenRatio
  let b := kiteWingBelow K.reflected w
  let b' := kiteWingBelow L.reflected z
  let u := kiteWingOffset b
  let v := kiteWingOffset b'
  have hφp : Complex.equivRealProd.symm (Real.goldenRatio, 0) = φ := rfl
  have hC' : K.center + K.scale * φ = L.center + L.scale * φ := by
    apply Complex.equivRealProd.injective
    simpa only [PenroseTileChart.affine, cartesianSimilarity_apply, penroseVertex_two,
      penroseAxis, if_true, hφp] using hC
  have hW' : K.center + K.scale * (φ + u) = L.center + L.scale * (φ + v) := by
    apply Complex.equivRealProd.injective
    simpa only [PenroseTileChart.affine, cartesianSimilarity_apply, kite_wing_offset _ _ hw,
      kite_wing_offset _ _ hz] using hW
  have hvec : K.scale * u = L.scale * v := by linear_combination hW' - hC'
  have hdiff : b' ≠ b := by
    intro he
    have hv : v = u := congrArg kiteWingOffset he
    have hscale : K.scale = L.scale := by
      rw [hv] at hvec
      exact mul_right_cancel₀ (kiteWingOffset_ne_zero b) hvec
    have hc : K.center = L.center := by rw [hscale, add_left_inj] at hC'; exact hC'
    apply hij
    apply region_injective T
    change (T.tile i).region = (T.tile j).region
    rw [K.kite_region_eq hk, L.kite_region_eq hl, kiteRegion_reflection K.reflected L.reflected]
    have hchart : K.affine = L.affine := by
      apply AffineEquiv.ext
      intro p
      simp [PenroseTileChart.affine, cartesianSimilarity_apply, hc, hscale]
    rw [hchart]
  have hbool : ∀ x y : Bool, x ≠ y → x = !y := by decide
  have hflip : b' = !b := hbool b' b hdiff
  have huv : u * v = 1 := by
    change kiteWingOffset b * kiteWingOffset b' = 1
    rw [hflip, kiteWingOffset_mul]
  have hscale : L.scale = K.scale * u ^ 2 := by
    calc
      L.scale = (L.scale * v) * u := by rw [mul_assoc, mul_comm v u, huv, mul_one]
      _ = _ := by rw [← hvec]; ring
  have hinv : L.scale * v ^ 2 = K.scale := by
    calc
      L.scale * v ^ 2 = (L.scale * v) * v := by ring
      _ = K.scale := by rw [← hvec, mul_assoc, huv, mul_one]
  let t : ℂ := ((1 / 4 : ℝ) : ℂ)
  have hp : L.affine (Complex.equivRealProd (φ + t * v ^ 2)) =
      K.affine (Complex.equivRealProd (φ + t)) := by
    simp only [PenroseTileChart.affine, cartesianSimilarity_apply, Equiv.symm_apply_apply]
    congr 1
    linear_combination -hC' + t * hinv
  refine ⟨hscale, hflip, ?_⟩
  rw [← hp, L.kite_region_eq hl]
  let E := L.affine.toContinuousAffineEquiv.toHomeomorph
  change E (Complex.equivRealProd (φ + t * v ^ 2)) ∈
    _root_.interior (E '' penroseRegion true L.reflected)
  rw [← E.image_interior]
  exact mem_image_of_mem E (kite_overlap_reference_interior L.reflected b')

theorem kite_has_dart_on_short_edge_in_chart {T : PlaneTiling} (hT : T.edgeToEdge) {short : ℝ}
    {mark : Plane → Bool} (chart : ∀ j : T.Cell, PenroseTileChart (T.tile j) short mark)
    (i : T.Cell) (K : PenroseTileChart (T.tile i) short mark) (hk : K.kite = true) :
    ∃ (a : Fin 4) (j : T.Cell) (b : Fin 4),
      (a = 1 ∨ a = 2) ∧ j ≠ i ∧ (chart j).kite = false ∧ (b = 1 ∨ b = 2) ∧
        (T.tile i).polygon.edgeSet ℝ (K.index a) = (T.tile j).polygon.edgeSet ℝ ((chart j).index b) := by
  have across (a : Fin 4) (ha : a = 1 ∨ a = 2) :
      ∃ j : T.Cell, ∃ b : Fin 4, j ≠ i ∧ (b = 1 ∨ b = 2) ∧
        (T.tile i).polygon.edgeSet ℝ (K.index a) = (T.tile j).polygon.edgeSet ℝ ((chart j).index b) := by
    obtain ⟨j, b', hj, he'⟩ := hT i (K.index a)
    let L := chart j
    let b := L.index.symm b'
    have he : (T.tile i).polygon.edgeSet ℝ (K.index a) = (T.tile j).polygon.edgeSet ℝ (L.index b) := by
      simpa [b] using he'
    have hseg := he
    rw [K.edge_eq, L.edge_eq] at hseg
    have hlen := penroseChart_edge_length_eq K.kite K.reflected L.kite L.reflected a b
      K.center K.scale L.center L.scale K.scale_ne L.scale_ne
      (K.norm_scale.trans L.norm_scale.symm) hseg
    have hb := (penroseEdgeLength_eq_one_iff b).mp
      (hlen.symm.trans ((penroseEdgeLength_eq_one_iff a).mpr ha))
    exact ⟨j, b, hj, hb, he⟩
  have ha₁ : (1 : Fin 4) = 1 ∨ (1 : Fin 4) = 2 := Or.inl rfl
  have ha₂ : (2 : Fin 4) = 1 ∨ (2 : Fin 4) = 2 := Or.inr rfl
  obtain ⟨j₁, b₁, hj₁, hb₁, he₁⟩ := across 1 ha₁
  obtain ⟨j₂, b₂, hj₂, hb₂, he₂⟩ := across 2 ha₂
  by_cases hfalse₁ : (chart j₁).kite = false
  · exact ⟨1, j₁, b₁, ha₁, hj₁, hfalse₁, hb₁, he₁⟩
  by_cases hfalse₂ : (chart j₂).kite = false
  · exact ⟨2, j₂, b₂, ha₂, hj₂, hfalse₂, hb₂, he₂⟩
  have htrue₁ : (chart j₁).kite = true := by simpa using hfalse₁
  have htrue₂ : (chart j₂).kite = true := by simpa using hfalse₂
  have overlaps {a b : Fin 4} (ha : a = 1 ∨ a = 2) (hb : b = 1 ∨ b = 2)
      {j : T.Cell} (hj : j ≠ i) (hl : (chart j).kite = true)
      (he : (T.tile i).polygon.edgeSet ℝ (K.index a) = (T.tile j).polygon.edgeSet ℝ ((chart j).index b)) :
      (chart j).scale = K.scale * kiteWingOffset (kiteWingBelow K.reflected (penroseShortEdgeWing a)) ^ 2 ∧
      K.affine (Complex.equivRealProd ((Real.goldenRatio : ℂ) + ((1 / 4 : ℝ) : ℂ))) ∈
        _root_.interior (T.tile j).region := by
    let L := chart j
    rw [K.edge_eq, L.edge_eq, hk, hl] at he
    have hmk (w : Fin 4) := K.vertex_mark w
    have hml (w : Fin 4) := L.vertex_mark w
    simp only [hk] at hmk
    simp only [show L.kite = true from hl] at hml
    obtain ⟨hC, hW⟩ := penrose_same_type_short_edge_align true K.reflected L.reflected
      K.affine L.affine a b ha hb mark hmk hml he
    obtain ⟨hs, _, hp⟩ := kite_across_aligned_short_edge hj.symm K L hk hl
      (penroseShortEdgeWing_cases a) (penroseShortEdgeWing_cases b) hC hW
    exact ⟨hs, hp⟩
  obtain ⟨hs₁, hp₁⟩ := overlaps ha₁ hb₁ hj₁ htrue₁ he₁
  obtain ⟨hs₂, hp₂⟩ := overlaps ha₂ hb₂ hj₂ htrue₂ he₂
  have hj : j₁ = j₂ := tile_eq_of_mem_interior_mem hp₁ (interior_subset hp₂)
  have hs := congrArg (fun j => (chart j).scale) hj
  rw [hs₁, hs₂] at hs
  have hd := mul_left_cancel₀ K.scale_ne hs
  change kiteWingOffset K.reflected ^ 2 = kiteWingOffset (!K.reflected) ^ 2 at hd
  exact (kiteWingOffset_sq_ne K.reflected hd).elim

theorem kite_has_dart_on_short_edge {T : PlaneTiling} (hT : T.edgeToEdge) {short : ℝ}
    (hshort : 0 < short) {mark : Plane → Bool}
    (hmark : ∀ j : T.Cell, IsMarkedPenroseTile (T.tile j) short mark)
    (i : T.Cell) (K : PenroseTileChart (T.tile i) short mark) (hk : K.kite = true) :
    ∃ (a : Fin 4) (j : T.Cell) (L : PenroseTileChart (T.tile j) short mark) (b : Fin 4),
      (a = 1 ∨ a = 2) ∧ j ≠ i ∧ L.kite = false ∧ (b = 1 ∨ b = 2) ∧
        (T.tile i).polygon.edgeSet ℝ (K.index a) = (T.tile j).polygon.edgeSet ℝ (L.index b) := by
  let chart (j : T.Cell) : PenroseTileChart (T.tile j) short mark :=
    Classical.choice (PenroseTileChart.nonempty_of_marked hshort (hmark j))
  obtain ⟨a, j, b, ha, hj, hl, hb, he⟩ := kite_has_dart_on_short_edge_in_chart hT chart i K hk
  exact ⟨a, j, chart j, b, ha, hj, hl, hb, he⟩

end MO407222
end MO407222_PenroseKiteNeighbors
section MO407222_PenroseEdgeUniqueness

open Set OMA.S_mo_407222

namespace MO407222

private theorem axis_triangle_small_height (p : Plane) (hy : p.2 ≠ 0) :
    ∃ δ : ℝ, 0 < δ ∧ ∀ s : ℝ, |s| < δ → 0 < s / p.2 →
      ((1 / 2 : ℝ), s) ∈
        _root_.interior (convexHull ℝ ({(0 : Plane), (1, 0), p} : Set Plane)) := by
  let b (s : ℝ) := s / p.2
  let a (s : ℝ) := 1 / 2 - b s * p.1
  have hb : Continuous b := continuous_id.div_const _
  have ha : Continuous a := continuous_const.sub (hb.mul continuous_const)
  let U : Set ℝ := {s | 0 < a s} ∩ {s | a s + b s < 1}
  have hU : IsOpen U := (isOpen_lt continuous_const ha).inter
    (isOpen_lt (ha.add hb) continuous_const)
  have h0 : (0 : ℝ) ∈ U := by norm_num [U, a, b]
  obtain ⟨δ, hδ, hball⟩ := Metric.isOpen_iff.mp hU 0 h0
  refine ⟨δ, hδ, fun s hs hsign => ?_⟩
  have hm : s ∈ U := hball (by simpa [Real.dist_eq] using hs)
  change 0 < a s ∧ a s + b s < 1 at hm
  have hp := mem_interior_axis_triangle (x := p.1) one_ne_zero hy hm.1 hsign hm.2
  have he : a s • ((1, 0) : Plane) + b s • p = ((1 / 2 : ℝ), s) := by
    apply Prod.ext
    · change a s * 1 + b s * p.1 = 1 / 2
      dsimp [a]
      ring
    · change a s * 0 + (s / p.2) * p.2 = s
      simp [hy]
  have hxy : ((p.1, p.2) : Plane) = p := Prod.eta _
  rwa [hxy, he] at hp

private theorem axis_triangles_overlap {p q : Plane} (h : 0 < p.2 * q.2) :
    ((_root_.interior (convexHull ℝ ({(0 : Plane), (1, 0), p} : Set Plane))) ∩
      _root_.interior (convexHull ℝ ({(0 : Plane), (1, 0), q} : Set Plane))).Nonempty := by
  have hp : p.2 ≠ 0 := left_ne_zero_of_mul h.ne'
  have hq : q.2 ≠ 0 := right_ne_zero_of_mul h.ne'
  obtain ⟨e, he, hep⟩ := axis_triangle_small_height p hp
  obtain ⟨f, hf, hfq⟩ := axis_triangle_small_height q hq
  let δ := min e f / 2
  have hδ : 0 < δ := half_pos (lt_min he hf)
  have hm : δ < min e f := half_lt_self (lt_min he hf)
  have hpe : δ < e := hm.trans_le (min_le_left _ _)
  have hqf : δ < f := hm.trans_le (min_le_right _ _)
  rcases mul_pos_iff.mp h with ⟨hp, hq⟩ | ⟨hp, hq⟩
  · exact ⟨(1 / 2, δ), hep δ (by simpa [abs_of_pos hδ] using hpe) (div_pos hδ hp),
      hfq δ (by simpa [abs_of_pos hδ] using hqf) (div_pos hδ hq)⟩
  · exact ⟨(1 / 2, -δ), hep (-δ) (by simpa [abs_of_pos hδ] using hpe)
        (div_pos_of_neg_of_neg (neg_neg_of_pos hδ) hp),
      hfq (-δ) (by simpa [abs_of_pos hδ] using hqf) (div_pos_of_neg_of_neg (neg_neg_of_pos hδ) hq)⟩

private theorem penrose_short_edge_triangle {T : PlaneTiling} {i : T.Cell} {short : ℝ}
    {mark : Plane → Bool} (K : PenroseTileChart (T.tile i) short mark) (a : Fin 4)
    (ha : a = 1 ∨ a = 2) :
    ∃ p q x : Plane, p ≠ q ∧ (T.tile i).polygon.edgeSet ℝ (K.index a) = segment ℝ p q ∧
      ¬ Collinear ℝ ({p, q, x} : Set Plane) ∧
      convexHull ℝ ({p, q, x} : Set Plane) ⊆ (T.tile i).region := by
  let V := penroseVertex K.kite K.reflected
  let P (j : Fin 4) := K.affine (V j)
  have hcorner (j : Fin 4) : ¬ Collinear ℝ ({P j, P (j + 1), P ((j + 1) + 1)} : Set Plane) := by
    have hc := (T.tile i).genuineCorners (K.index j)
    rwa [K.cycle, K.cycle, K.vertex, K.vertex, K.vertex] at hc
  have himage (a b c : Fin 4) :
      convexHull ℝ ({P a, P b, P c} : Set Plane) =
        K.affine.toAffineMap '' convexHull ℝ ({V a, V b, V c} : Set Plane) := by
    rw [K.affine.toAffineMap.image_convexHull, image_insert_eq, image_pair]
    rfl
  refine ⟨P a, P (a + 1), P 0, K.affine.injective.ne (penroseVertex_adjacent_ne _ _ _),
    K.edge_eq a, ?_, ?_⟩
  · rcases ha with rfl | rfl
    · convert hcorner 0 using 2
      ext p
      simp only [mem_insert_iff, mem_singleton_iff]
      simp only [Fin.reduceAdd]
      tauto
    · exact hcorner 2
  · rw [himage, K.region_eq]
    apply image_mono
    rcases ha with rfl | rfl
    · apply subset_trans _ (subset_union_left (t := convexHull ℝ ({V 0, V 3, V 2} : Set Plane)))
      apply convexHull_mono
      simp only [insert_subset_iff, singleton_subset_iff, mem_insert_iff, mem_singleton_iff]
      exact ⟨Or.inr (Or.inl rfl), Or.inr (Or.inr rfl), Or.inl rfl⟩
    · apply subset_trans _ (subset_union_right (s := convexHull ℝ ({V 0, V 1, V 2} : Set Plane)))
      apply convexHull_mono
      simp only [insert_subset_iff, singleton_subset_iff, mem_insert_iff, mem_singleton_iff]
      exact ⟨Or.inr (Or.inr rfl), Or.inr (Or.inl rfl), Or.inl rfl⟩

private theorem normalize_triangle_height (F : Plane ≃ᵃ[ℝ] Plane) {p q x : Plane}
    (h0 : F 0 = p) (h1 : F (1, 0) = q) (hx : ¬ Collinear ℝ ({p, q, x} : Set Plane)) :
    (F.symm x).2 ≠ 0 := by
  intro h
  apply hx
  rw [collinear_iff_exists_forall_eq_smul_vadd]
  refine ⟨p, q - p, ?_⟩
  intro y hy
  rcases hy with rfl | rfl | hy
  · exact ⟨0, by simp⟩
  · exact ⟨1, by simp⟩
  · change y = x at hy
    subst y
    refine ⟨(F.symm x).1, ?_⟩
    let t := (F.symm x).1
    have hxy : t • ((1, 0) : Plane) = F.symm x := by apply Prod.ext <;> simp [t, h]
    have hmap : F (t • ((1, 0) : Plane)) = t • (q - p) + p := by
      have he : t • (((1, 0) : Plane) -ᵥ (0 : Plane)) +ᵥ (0 : Plane) = t • ((1, 0) : Plane) := by simp
      rw [← he]
      change F.toAffineMap _ = _
      rw [F.toAffineMap.map_vadd, F.toAffineMap.linear.map_smul, F.toAffineMap.linearMap_vsub]
      change t • (F (1, 0) - F 0) + F 0 = _
      rw [h0, h1]
    rw [hxy, F.apply_symm_apply] at hmap
    exact hmap

private theorem normalized_triangle_maps_into {K : Set Plane} (F : Plane ≃ᵃ[ℝ] Plane)
    {p q x : Plane} (h0 : F 0 = p) (h1 : F (1, 0) = q)
    (hx : convexHull ℝ ({p, q, x} : Set Plane) ⊆ K) {y : Plane}
    (hy : y ∈ _root_.interior (convexHull ℝ ({(0 : Plane), (1, 0), F.symm x} : Set Plane))) :
    F y ∈ _root_.interior K := by
  have htri : F '' convexHull ℝ ({(0 : Plane), (1, 0), F.symm x} : Set Plane) =
      convexHull ℝ ({p, q, x} : Set Plane) := by
    change F.toAffineMap '' convexHull ℝ ({(0 : Plane), (1, 0), F.symm x} : Set Plane) = _
    rw [F.toAffineMap.image_convexHull, image_insert_eq, image_pair]
    change convexHull ℝ ({F 0, F (1, 0), F (F.symm x)} : Set Plane) = _
    rw [h0, h1, F.apply_symm_apply]
  let E := F.toContinuousAffineEquiv.toHomeomorph
  have him : E y ∈ _root_.interior (E '' convexHull ℝ ({(0 : Plane), (1, 0), F.symm x} : Set Plane)) := by
    rw [← E.image_interior]
    exact mem_image_of_mem E hy
  exact interior_mono (htri ▸ hx) him

private theorem axis_triangle_half_neighborhood (p : Plane) (hy : p.2 ≠ 0) {t : ℝ}
    (ht : t ∈ Ioo (0 : ℝ) 1) :
    ∃ U : Set Plane, IsOpen U ∧ (t, 0) ∈ U ∧ ∀ z ∈ U, 0 ≤ z.2 / p.2 →
      z ∈ convexHull ℝ ({(0 : Plane), (1, 0), p} : Set Plane) := by
  let b (z : Plane) := z.2 / p.2
  let a (z : Plane) := z.1 - b z * p.1
  have hb : Continuous b := continuous_snd.div_const _
  have ha : Continuous a := continuous_fst.sub (hb.mul continuous_const)
  let U : Set Plane := {z | 0 < a z} ∩ {z | a z + b z < 1}
  have hU : IsOpen U := (isOpen_lt continuous_const ha).inter
    (isOpen_lt (ha.add hb) continuous_const)
  have h₀ : (t, 0) ∈ U := by simpa [U, a, b] using ht
  refine ⟨U, hU, h₀, ?_⟩
  intro z hz hbz
  change 0 < a z ∧ a z + b z < 1 at hz
  let c := 1 - a z - b z
  have hc : 0 ≤ c := by dsimp only [c]; linarith [hz.2]
  refine mem_convexHull_of_exists_fintype ![c, a z, b z] ![0, (1, 0), p] ?_ ?_ ?_ ?_
  · intro i
    fin_cases i
    · exact hc
    · exact hz.1.le
    · exact hbz
  · rw [Fin.sum_univ_three]
    change c + a z + b z = 1
    dsimp only [c]
    ring
  · intro i
    fin_cases i <;> simp
  · rw [Fin.sum_univ_three]
    apply Prod.ext
    · change c * 0 + a z * 1 + b z * p.1 = z.1
      dsimp only [a]
      ring
    · change c * 0 + a z * 0 + (z.2 / p.2) * p.2 = z.2
      simp [hy]

theorem two_regions_interior_union_along_edge {A B : Set Plane} {p q x y : Plane} (hpq : p ≠ q)
    (hx : ¬ Collinear ℝ ({p, q, x} : Set Plane)) (hy : ¬ Collinear ℝ ({p, q, y} : Set Plane))
    (hA : convexHull ℝ ({p, q, x} : Set Plane) ⊆ A)
    (hB : convexHull ℝ ({p, q, y} : Set Plane) ⊆ B)
    (hdisj : Disjoint (_root_.interior A) (_root_.interior B)) {t : ℝ}
    (ht : t ∈ Ioo (0 : ℝ) 1) : AffineMap.lineMap p q t ∈ _root_.interior (A ∪ B) := by
  let w := Complex.equivRealProd.symm q - Complex.equivRealProd.symm p
  have hw : w ≠ 0 := sub_ne_zero.mpr (Complex.equivRealProd.symm.injective.ne hpq.symm)
  let F := cartesianSimilarity (Complex.equivRealProd.symm p) w hw
  let E := F.toContinuousAffineEquiv.toHomeomorph
  have h0 : F 0 = p := by simp [F, cartesianSimilarity_apply]
  have h1 : F (1, 0) = q := by
    change cartesianSimilarity (Complex.equivRealProd.symm p) w hw (Complex.equivRealProd 1) = q
    simp [cartesianSimilarity_apply, w]
  let x' := F.symm x
  let y' := F.symm y
  have hx' : x'.2 ≠ 0 := normalize_triangle_height F h0 h1 hx
  have hy' : y'.2 ≠ 0 := normalize_triangle_height F h0 h1 hy
  have hnot : ¬ 0 < x'.2 * y'.2 := by
    intro hs
    obtain ⟨u, hu, hv⟩ := axis_triangles_overlap hs
    exact disjoint_left.mp hdisj (normalized_triangle_maps_into F h0 h1 hA hu)
      (normalized_triangle_maps_into F h0 h1 hB hv)
  have hside (z : Plane) : 0 ≤ z.2 / x'.2 ∨ 0 ≤ z.2 / y'.2 := by
    rcases le_total 0 z.2 with hz | hz
    · rcases lt_or_gt_of_ne hx' with hneg | hpos
      · have hypos : 0 < y'.2 := by
          rcases lt_or_gt_of_ne hy' with hn | hp
          · exact (hnot (mul_pos_of_neg_of_neg hneg hn)).elim
          · exact hp
        exact Or.inr (div_nonneg hz hypos.le)
      · exact Or.inl (div_nonneg hz hpos.le)
    · rcases lt_or_gt_of_ne hx' with hneg | hpos
      · exact Or.inl (div_nonneg_of_nonpos hz hneg.le)
      · have hyneg : y'.2 < 0 := by
          rcases lt_or_gt_of_ne hy' with hn | hp
          · exact hn
          · exact (hnot (mul_pos hpos hp)).elim
        exact Or.inr (div_nonneg_of_nonpos hz hyneg.le)
  obtain ⟨U, hU, htU, hUx⟩ := axis_triangle_half_neighborhood x' hx' ht
  obtain ⟨V, hV, htV, hVy⟩ := axis_triangle_half_neighborhood y' hy' ht
  have himage (z : Plane) : F.toAffineMap '' convexHull ℝ ({(0 : Plane), (1, 0), F.symm z} : Set Plane) =
      convexHull ℝ ({p, q, z} : Set Plane) := by
    rw [F.toAffineMap.image_convexHull, image_insert_eq, image_pair]
    change convexHull ℝ ({F 0, F (1, 0), F (F.symm z)} : Set Plane) = _
    rw [h0, h1, F.apply_symm_apply]
  refine mem_interior.mpr ⟨E '' (U ∩ V), ?_, E.isOpenMap _ (hU.inter hV), ?_⟩
  · rintro _ ⟨z, hz, rfl⟩
    rcases hside z with hs | hs
    · left
      apply hA
      rw [← himage x]
      exact mem_image_of_mem F.toAffineMap (hUx z hz.1 hs)
    · right
      apply hB
      rw [← himage y]
      exact mem_image_of_mem F.toAffineMap (hVy z hz.2 hs)
  · refine ⟨(t, 0), ⟨htU, htV⟩, ?_⟩
    have he : (t, 0) = AffineMap.lineMap (0 : Plane) (1, 0) t := by
      rw [AffineMap.lineMap_apply_module, smul_zero, zero_add]
      apply Prod.ext <;> simp
    change F.toAffineMap (t, 0) = AffineMap.lineMap p q t
    rw [he, F.toAffineMap.apply_lineMap]
    change AffineMap.lineMap (F 0) (F (1, 0)) t = _
    rw [h0, h1]

theorem penrose_short_edge_neighbor_unique {T : PlaneTiling} {i j k : T.Cell}
    {short : ℝ} {mark : Plane → Bool} (I : PenroseTileChart (T.tile i) short mark)
    (J : PenroseTileChart (T.tile j) short mark) (K : PenroseTileChart (T.tile k) short mark)
    {a b c : Fin 4} (ha : a = 1 ∨ a = 2) (hb : b = 1 ∨ b = 2) (hc : c = 1 ∨ c = 2)
    (hj : j ≠ i) (hk : k ≠ i)
    (hej : (T.tile i).polygon.edgeSet ℝ (I.index a) = (T.tile j).polygon.edgeSet ℝ (J.index b))
    (hek : (T.tile i).polygon.edgeSet ℝ (I.index a) = (T.tile k).polygon.edgeSet ℝ (K.index c)) :
    j = k := by
  obtain ⟨p, q, x, hpq, hpqe, hx, hxi⟩ := penrose_short_edge_triangle I a ha
  have rebase {p' q' u : Plane} {A : Set Plane} (h' : p' ≠ q')
      (he : segment ℝ p q = segment ℝ p' q')
      (hn : ¬ Collinear ℝ ({p', q', u} : Set Plane))
      (ht : convexHull ℝ ({p', q', u} : Set Plane) ⊆ A) :
      ¬ Collinear ℝ ({p, q, u} : Set Plane) ∧ convexHull ℝ ({p, q, u} : Set Plane) ⊆ A := by
    obtain ⟨hf, hg⟩ | ⟨hf, hg⟩ := segment_endpoints hpq h' he
    · rw [hf, hg] at hn ht
      exact ⟨hn, ht⟩
    · rw [hf, hg, insert_comm q p] at hn ht
      exact ⟨hn, ht⟩
  obtain ⟨p', q', y, hpq', hpqe', hy, hyj⟩ := penrose_short_edge_triangle J b hb
  obtain ⟨p'', q'', z, hpq'', hpqe'', hz, hzk⟩ := penrose_short_edge_triangle K c hc
  obtain ⟨hy, hyj⟩ := rebase hpq' (hpqe.symm.trans (hej.trans hpqe')) hy hyj
  obtain ⟨hz, hzk⟩ := rebase hpq'' (hpqe.symm.trans (hek.trans hpqe'')) hz hzk
  let w := Complex.equivRealProd.symm q - Complex.equivRealProd.symm p
  have hw : w ≠ 0 := sub_ne_zero.mpr (Complex.equivRealProd.symm.injective.ne hpq.symm)
  let F := cartesianSimilarity (Complex.equivRealProd.symm p) w hw
  have h0 : F 0 = p := by simp [F, cartesianSimilarity_apply]
  have h1 : F (1, 0) = q := by
    change cartesianSimilarity (Complex.equivRealProd.symm p) w hw (Complex.equivRealProd 1) = q
    simp [cartesianSimilarity_apply, w]
  have compare {j₁ j₂ : T.Cell} {x₁ x₂ : Plane}
      (h₁ : convexHull ℝ ({p, q, x₁} : Set Plane) ⊆ (T.tile j₁).region)
      (h₂ : convexHull ℝ ({p, q, x₂} : Set Plane) ⊆ (T.tile j₂).region)
      (hsame : 0 < (F.symm x₁).2 * (F.symm x₂).2) : j₁ = j₂ := by
    obtain ⟨u, hu, hv⟩ := axis_triangles_overlap hsame
    exact tile_eq_of_mem_interior_mem (normalized_triangle_maps_into F h0 h1 h₁ hu)
      (interior_subset (normalized_triangle_maps_into F h0 h1 h₂ hv))
  have hx' := normalize_triangle_height F h0 h1 hx
  have hy' := normalize_triangle_height F h0 h1 hy
  have hz' := normalize_triangle_height F h0 h1 hz
  rcases lt_or_gt_of_ne hx' with hxp | hxp
  · rcases lt_or_gt_of_ne hy' with hyp | hyp
    · exact (hj (compare hxi hyj (mul_pos_of_neg_of_neg hxp hyp)).symm).elim
    · rcases lt_or_gt_of_ne hz' with hzp | hzp
      · exact (hk (compare hxi hzk (mul_pos_of_neg_of_neg hxp hzp)).symm).elim
      · exact compare hyj hzk (mul_pos hyp hzp)
  · rcases lt_or_gt_of_ne hy' with hyp | hyp
    · rcases lt_or_gt_of_ne hz' with hzp | hzp
      · exact compare hyj hzk (mul_pos_of_neg_of_neg hyp hzp)
      · exact (hk (compare hxi hzk (mul_pos hxp hzp)).symm).elim
    · exact (hj (compare hxi hyj (mul_pos hxp hyp)).symm).elim

abbrev PenroseShortSide (T : PlaneTiling) := T.Cell × {a : Fin 4 // a = 1 ∨ a = 2}

def AcrossPenroseShortSide {T : PlaneTiling} {short : ℝ} {mark : Plane → Bool}
    (chart : ∀ i : T.Cell, PenroseTileChart (T.tile i) short mark)
    (s u : PenroseShortSide T) : Prop :=
  u.1 ≠ s.1 ∧ (T.tile s.1).polygon.edgeSet ℝ ((chart s.1).index s.2.val) =
    (T.tile u.1).polygon.edgeSet ℝ ((chart u.1).index u.2.val)

private theorem penrose_shortEdge_ne {t : Tile} {short : ℝ} {mark : Plane → Bool}
    (K : PenroseTileChart t short mark) :
    t.polygon.edgeSet ℝ (K.index 1) ≠ t.polygon.edgeSet ℝ (K.index 2) := by
  intro he
  let V := penroseVertex K.kite K.reflected
  have hV (a b : Fin 4) (h : a ≠ b) : K.affine (V a) ≠ K.affine (V b) := by
    intro heq
    exact t.distinctCorners.ne (K.index.injective.ne h)
      ((K.vertex a).trans (heq.trans (K.vertex b).symm))
  rw [K.edge_eq, K.edge_eq] at he
  obtain ⟨h, _⟩ | ⟨_, h⟩ := segment_endpoints (hV 1 2 (by decide)) (hV 2 3 (by decide)) he
  · exact hV 2 1 (by decide) h
  · exact hV 3 1 (by decide) h

theorem existsUnique_acrossPenroseShortSide {T : PlaneTiling} (hT : T.edgeToEdge)
    {short : ℝ} {mark : Plane → Bool} (chart : ∀ i : T.Cell, PenroseTileChart (T.tile i) short mark)
    (s : PenroseShortSide T) : ∃! u, AcrossPenroseShortSide chart s u := by
  obtain ⟨i, a, ha⟩ := s
  let I := chart i
  obtain ⟨j, b', hj, he'⟩ := hT i (I.index a)
  let J := chart j
  let b := J.index.symm b'
  have he : (T.tile i).polygon.edgeSet ℝ (I.index a) = (T.tile j).polygon.edgeSet ℝ (J.index b) := by
    simpa [b] using he'
  have hseg := he
  rw [I.edge_eq, J.edge_eq] at hseg
  have hlen := penroseChart_edge_length_eq I.kite I.reflected J.kite J.reflected a b
    I.center I.scale J.center J.scale I.scale_ne J.scale_ne
    (I.norm_scale.trans J.norm_scale.symm) hseg
  have hb := (penroseEdgeLength_eq_one_iff b).mp
    (hlen.symm.trans ((penroseEdgeLength_eq_one_iff a).mpr ha))
  refine ⟨(j, ⟨b, hb⟩), ⟨hj, he⟩, ?_⟩
  rintro ⟨k, c, hc⟩ ⟨hk, hec⟩
  have hkj : k = j := penrose_short_edge_neighbor_unique I (chart k) J ha hc hb hk hj hec he
  subst k
  change (T.tile i).polygon.edgeSet ℝ (I.index a) = (T.tile j).polygon.edgeSet ℝ (J.index c) at hec
  have hbc := he.symm.trans hec
  have hc' : c = b := by
    rcases hb with hb | hb <;> rcases hc with hc | hc
    · exact hc.trans hb.symm
    · rw [hb, hc] at hbc
      exact (penrose_shortEdge_ne J hbc).elim
    · rw [hb, hc] at hbc
      exact (penrose_shortEdge_ne J hbc.symm).elim
    · exact hc.trans hb.symm
  exact Prod.ext rfl (Subtype.ext hc')

private noncomputable def penroseShortSideAcross {T : PlaneTiling} (hT : T.edgeToEdge)
    {short : ℝ} {mark : Plane → Bool} (chart : ∀ i : T.Cell, PenroseTileChart (T.tile i) short mark)
    (s : PenroseShortSide T) : PenroseShortSide T :=
  Classical.choose (existsUnique_acrossPenroseShortSide hT chart s)

private theorem penroseShortSideAcross_spec {T : PlaneTiling} (hT : T.edgeToEdge)
    {short : ℝ} {mark : Plane → Bool} (chart : ∀ i : T.Cell, PenroseTileChart (T.tile i) short mark)
    (s : PenroseShortSide T) : AcrossPenroseShortSide chart s (penroseShortSideAcross hT chart s) :=
  (Classical.choose_spec (existsUnique_acrossPenroseShortSide hT chart s)).1

noncomputable def penroseShortSidePartner {T : PlaneTiling} (hT : T.edgeToEdge)
    {short : ℝ} {mark : Plane → Bool} (chart : ∀ i : T.Cell, PenroseTileChart (T.tile i) short mark) :
    PenroseShortSide T ≃ PenroseShortSide T := by
  have inv : Function.Involutive (penroseShortSideAcross hT chart) := by
    intro s
    have h := penroseShortSideAcross_spec hT chart s
    have hm := Classical.choose_spec
      (existsUnique_acrossPenroseShortSide hT chart (penroseShortSideAcross hT chart s))
    exact (hm.2 s ⟨h.1.symm, h.2.symm⟩).symm
  exact ⟨penroseShortSideAcross hT chart, penroseShortSideAcross hT chart, inv, inv⟩

theorem penroseShortSidePartner_spec {T : PlaneTiling} (hT : T.edgeToEdge)
    {short : ℝ} {mark : Plane → Bool} (chart : ∀ i : T.Cell, PenroseTileChart (T.tile i) short mark)
    (s : PenroseShortSide T) : AcrossPenroseShortSide chart s (penroseShortSidePartner hT chart s) :=
  penroseShortSideAcross_spec hT chart s

theorem penroseShortSidePartner_partner {T : PlaneTiling} (hT : T.edgeToEdge)
    {short : ℝ} {mark : Plane → Bool} (chart : ∀ i : T.Cell, PenroseTileChart (T.tile i) short mark)
    (s : PenroseShortSide T) : penroseShortSidePartner hT chart (penroseShortSidePartner hT chart s) = s :=
  (penroseShortSidePartner hT chart).left_inv s

theorem penroseShortSidePartner_kite_of_dart {T : PlaneTiling} (hT : T.edgeToEdge)
    {short : ℝ} {mark : Plane → Bool} (chart : ∀ i : T.Cell, PenroseTileChart (T.tile i) short mark)
    (s : PenroseShortSide T) (hs : (chart s.1).kite = false) :
    (chart (penroseShortSidePartner hT chart s).1).kite = true := by
  let u := penroseShortSidePartner hT chart s
  let I := chart s.1
  let J := chart u.1
  have hi : I.kite = false := hs
  change J.kite = true
  by_contra hj
  have hd : J.kite = false := by simpa using hj
  obtain ⟨hne, hseg⟩ := penroseShortSidePartner_spec hT chart s
  change (T.tile s.1).polygon.edgeSet ℝ (I.index s.2.val) =
    (T.tile u.1).polygon.edgeSet ℝ (J.index u.2.val) at hseg
  rw [I.edge_eq, J.edge_eq, hi, hd] at hseg
  have hmk (a : Fin 4) := I.vertex_mark a
  have hml (a : Fin 4) := J.vertex_mark a
  simp only [hi] at hmk
  simp only [hd] at hml
  obtain ⟨hC, hW⟩ := penrose_same_type_short_edge_align false I.reflected J.reflected
    I.affine J.affine _ _ s.2.property u.2.property mark hmk hml hseg
  have hvi (a : Fin 4) := I.vertex a
  have hvj (a : Fin 4) := J.vertex a
  simp only [hi] at hvi
  simp only [hd] at hvj
  exact hne.symm (darts_eq_of_short_edge_aligned s.1 u.1 I.reflected J.reflected I.affine J.affine
    I.index J.index I.cycle J.cycle hvi hvj (penroseShortEdgeWing_cases _) (penroseShortEdgeWing_cases _) hC hW)

theorem kite_has_shortSidePartner_dart {T : PlaneTiling} (hT : T.edgeToEdge)
    {short : ℝ} {mark : Plane → Bool} (chart : ∀ i : T.Cell, PenroseTileChart (T.tile i) short mark)
    (i : T.Cell) (hi : (chart i).kite = true) :
    ∃ a : {a : Fin 4 // a = 1 ∨ a = 2}, (chart (penroseShortSidePartner hT chart (i, a)).1).kite = false := by
  obtain ⟨a, j, b, ha, hj, hd, hb, he⟩ := kite_has_dart_on_short_edge_in_chart hT chart i (chart i) hi
  let s : PenroseShortSide T := (i, ⟨a, ha⟩)
  let u : PenroseShortSide T := (j, ⟨b, hb⟩)
  have hp : u = penroseShortSidePartner hT chart s :=
    (Classical.choose_spec (existsUnique_acrossPenroseShortSide hT chart s)).2 u ⟨hj, he⟩
  refine ⟨s.2, ?_⟩
  change (chart (penroseShortSidePartner hT chart s).1).kite = false
  rw [← hp]
  exact hd

end MO407222
end MO407222_PenroseEdgeUniqueness
section MO407222_PenroseGroups

open OMA.S_mo_407222

namespace MO407222

variable {T : PlaneTiling} {short : ℝ} {mark : Plane → Bool}

abbrev PenroseKiteIndex (chart : ∀ i : T.Cell, PenroseTileChart (T.tile i) short mark) :=
  {i : T.Cell // (chart i).kite = true}

abbrev PenroseFinePiece (chart : ∀ i : T.Cell, PenroseTileChart (T.tile i) short mark) :=
  PenroseKiteIndex chart ⊕ {s : PenroseShortSide T // (chart s.1).kite = false}

variable (hT : T.edgeToEdge) (chart : ∀ i : T.Cell, PenroseTileChart (T.tile i) short mark)

def penroseKitesPaired (i j : PenroseKiteIndex chart) : Prop :=
  ∃ a : {a : Fin 4 // a = 1 ∨ a = 2}, (penroseShortSidePartner hT chart (i.val, a)).1 = j.val

theorem penroseKitesPaired_symm {i j : PenroseKiteIndex chart}
    (h : penroseKitesPaired hT chart i j) : penroseKitesPaired hT chart j i := by
  obtain ⟨a, ha⟩ := h
  let s : PenroseShortSide T := (i.val, a)
  let u := penroseShortSidePartner hT chart s
  have hu : ((j.val, u.2) : PenroseShortSide T) = u := Prod.ext ha.symm rfl
  refine ⟨u.2, ?_⟩
  rw [hu]
  exact congrArg Prod.fst (penroseShortSidePartner_partner hT chart s)

theorem penroseKitesPaired_right_unique {i j k : PenroseKiteIndex chart}
    (hij : penroseKitesPaired hT chart i j) (hik : penroseKitesPaired hT chart i k) : j = k := by
  obtain ⟨a, ha⟩ := hij
  obtain ⟨b, hb⟩ := hik
  obtain ⟨d, hd⟩ := kite_has_shortSidePartner_dart hT chart i.val i.property
  have hne {l : PenroseKiteIndex chart} {e : {a : Fin 4 // a = 1 ∨ a = 2}}
      (hl : (penroseShortSidePartner hT chart (i.val, e)).1 = l.val) : e ≠ d := by
    intro he
    rw [he] at hl
    rw [hl, l.property] at hd
    contradiction
  have htwo : ∀ a b d : {c : Fin 4 // c = 1 ∨ c = 2}, a ≠ d → b ≠ d → a = b := by decide
  have he := htwo a b d (hne ha) (hne hb)
  rw [he] at ha
  exact Subtype.ext (ha.symm.trans hb)

def penroseKiteGroups : Setoid (PenroseKiteIndex chart) where
  r i j := i = j ∨ penroseKitesPaired hT chart i j
  iseqv := by
    constructor
    · intro i
      exact Or.inl rfl
    · rintro i j (h | h)
      · exact Or.inl h.symm
      · exact Or.inr (penroseKitesPaired_symm hT chart h)
    · rintro i j k (rfl | hij) (rfl | hjk)
      · exact Or.inl rfl
      · exact Or.inr hjk
      · exact Or.inr hij
      · exact Or.inl (penroseKitesPaired_right_unique hT chart (penroseKitesPaired_symm hT chart hij) hjk)

noncomputable def penroseFinePieceKite : PenroseFinePiece chart → PenroseKiteIndex chart
  | .inl i => i
  | .inr d => ⟨(penroseShortSidePartner hT chart d.val).1,
      penroseShortSidePartner_kite_of_dart hT chart d.val d.property⟩

noncomputable def penroseFinePieceGroup (p : PenroseFinePiece chart) :
    Quotient (penroseKiteGroups hT chart) :=
  Quotient.mk (penroseKiteGroups hT chart) (penroseFinePieceKite hT chart p)

theorem penrose_kites_in_same_group_iff (i j : PenroseKiteIndex chart) :
    penroseFinePieceGroup hT chart (.inl i) = penroseFinePieceGroup hT chart (.inl j) ↔
      i = j ∨ penroseKitesPaired hT chart i j :=
  ⟨Quotient.exact, @Quotient.sound _ (penroseKiteGroups hT chart) i j⟩

theorem penroseFinePieceGroup_surjective : Function.Surjective (penroseFinePieceGroup hT chart) := by
  intro g
  obtain ⟨i, rfl⟩ := Quotient.exists_rep g
  exact ⟨.inl i, rfl⟩

noncomputable def penroseHalfDartEquivKiteSide :
    {s : PenroseShortSide T // (chart s.1).kite = false} ≃
      {s : PenroseShortSide T // (chart s.1).kite = true ∧
        (chart (penroseShortSidePartner hT chart s).1).kite = false} where
  toFun d := ⟨penroseShortSidePartner hT chart d.val, penroseShortSidePartner_kite_of_dart hT chart d.val d.property,
    by rw [penroseShortSidePartner_partner]; exact d.property⟩
  invFun s := ⟨penroseShortSidePartner hT chart s.val, s.property.2⟩
  left_inv d := Subtype.ext (penroseShortSidePartner_partner hT chart d.val)
  right_inv s := Subtype.ext (penroseShortSidePartner_partner hT chart s.val)

end MO407222
end MO407222_PenroseGroups
section MO407222_PenroseAssembly

open Set OMA.S_mo_407222

namespace MO407222

private theorem segment_split_at (a c : Plane) {t : ℝ} (h₀ : 0 < t) (h₁ : t < 1) :
    let b := (1 - t) • a + t • c
    segment ℝ a c = segment ℝ a b ∪ segment ℝ b c := by
  let b := (1 - t) • a + t • c
  change segment ℝ a c = segment ℝ a b ∪ segment ℝ b c
  have hb : b ∈ segment ℝ a c := ⟨1 - t, t, (sub_pos.mpr h₁).le, h₀.le, by ring, rfl⟩
  apply Subset.antisymm _ (union_subset
    ((convex_segment _ _).segment_subset (left_mem_segment ℝ a c) hb)
    ((convex_segment _ _).segment_subset hb (right_mem_segment ℝ a c)))
  intro x hx
  rw [segment_eq_image] at hx
  obtain ⟨s, hs, rfl⟩ := hx
  by_cases hst : s ≤ t
  · left
    rw [segment_eq_image]
    refine ⟨s / t, ⟨div_nonneg hs.1 h₀.le, (div_le_iff₀ h₀).2 (by simpa using hst)⟩, ?_⟩
    have hst' : s / t * t = s := div_mul_cancel₀ s h₀.ne'
    have hcoef : 1 - s / t + s / t * (1 - t) = 1 - s := by nlinarith only [hst']
    dsimp only [b]
    rw [smul_add, smul_smul, smul_smul, ← add_assoc, ← add_smul, hcoef, hst']
  · right
    rw [segment_eq_image]
    have ht' := sub_pos.mpr h₁
    have hs' : 0 ≤ s - t := sub_nonneg.mpr (le_of_not_ge hst)
    refine ⟨(s - t) / (1 - t), ⟨div_nonneg hs' ht'.le, (div_le_iff₀ ht').2 (by linarith [hs.2])⟩, ?_⟩
    have hmul : ((s - t) / (1 - t)) * (1 - t) = s - t := div_mul_cancel₀ _ ht'.ne'
    have hcoef₁ : (1 - (s - t) / (1 - t)) * (1 - t) = 1 - s := by nlinarith only [hmul]
    have hcoef₂ : (1 - (s - t) / (1 - t)) * t + (s - t) / (1 - t) = s := by
      nlinarith only [hmul]
    dsimp only [b]
    rw [smul_add, smul_smul, smul_smul, add_assoc, ← add_smul, hcoef₁, hcoef₂]

theorem convexHull_triangle_split (a c p : Plane) {t : ℝ} (h₀ : 0 < t) (h₁ : t < 1) :
    let b := (1 - t) • a + t • c
    convexHull ℝ ({p, a, c} : Set Plane) =
      convexHull ℝ ({p, a, b} : Set Plane) ∪ convexHull ℝ ({p, b, c} : Set Plane) := by
  dsimp only
  rw [convexHull_insert (insert_nonempty a {c}), convexHull_insert (insert_nonempty a _),
    convexHull_insert (insert_nonempty _ {c})]
  rw [convexHull_pair, convexHull_pair, convexHull_pair, ← convexJoin_union_right,
    ← segment_split_at a c h₀ h₁]

noncomputable def penroseHalf (kite reflected : Bool) (wing : Fin 4) : Set Plane :=
  convexHull ℝ ({penroseVertex kite reflected 0, penroseVertex kite reflected wing,
    penroseVertex kite reflected 2} : Set Plane)

theorem penroseRegion_eq_halves (kite reflected : Bool) :
    penroseRegion kite reflected = penroseHalf kite reflected 1 ∪ penroseHalf kite reflected 3 := rfl

theorem penroseHalf_subset_region (kite reflected : Bool) {wing : Fin 4} (hw : wing = 1 ∨ wing = 3) :
    penroseHalf kite reflected wing ⊆ penroseRegion kite reflected := by
  rw [penroseRegion_eq_halves]
  rcases hw with rfl | rfl
  · exact subset_union_left
  · exact subset_union_right

theorem penroseHalf_image (F : Plane ≃ᵃ[ℝ] Plane) (kite reflected : Bool) (w : Fin 4) :
    F '' penroseHalf kite reflected w = convexHull ℝ ({F (penroseVertex kite reflected 0),
      F (penroseVertex kite reflected w), F (penroseVertex kite reflected 2)} : Set Plane) := by
  change F.toAffineMap '' penroseHalf kite reflected w = _
  rw [penroseHalf, F.toAffineMap.image_convexHull, image_insert_eq, image_pair]
  rfl

private noncomputable def wingUnit (below : Bool) : ℂ :=
  if below then (Real.goldenRatio : ℂ) - penroseRotation else penroseRotation

private def wingBelow (r : Bool) (w : Fin 4) : Bool := if w = 1 then r else !r

private theorem wingUnit_flip (b : Bool) : wingUnit (!b) = (Real.goldenRatio : ℂ) - wingUnit b := by
  cases b <;> simp [wingUnit]

private theorem wingUnit_sq (b : Bool) : wingUnit b ^ 2 = (Real.goldenRatio : ℂ) * wingUnit b - 1 := by
  cases b
  · exact penroseRotation_sq
  · simp only [wingUnit, if_true]
    linear_combination penroseRotation_sq

private theorem wingUnit_cube (b : Bool) :
    wingUnit b ^ 3 = (Real.goldenRatio : ℂ) * wingUnit b - (Real.goldenRatio : ℂ) := by
  have hφ : (Real.goldenRatio : ℂ) ^ 2 = (Real.goldenRatio : ℂ) + 1 := by
    exact_mod_cast Real.goldenRatio_sq
  linear_combination (wingUnit b + (Real.goldenRatio : ℂ)) * wingUnit_sq b + wingUnit b * hφ

private theorem wingUnit_sq_flip (b : Bool) : wingUnit (!b) ^ 2 = -wingUnit b ^ 3 := by
  rw [wingUnit_sq, wingUnit_flip, wingUnit_cube]
  have hφ : (Real.goldenRatio : ℂ) ^ 2 = (Real.goldenRatio : ℂ) + 1 := by
    exact_mod_cast Real.goldenRatio_sq
  linear_combination hφ

private theorem wingUnit_ne (b : Bool) : wingUnit b ≠ 0 := by
  intro h
  simpa [h] using wingUnit_sq b

private theorem penroseWing_complex (k r : Bool) (w : Fin 4) (hw : w = 1 ∨ w = 3) :
    Complex.equivRealProd.symm (penroseVertex k r w) = (Real.goldenRatio : ℂ) * wingUnit (wingBelow r w) := by
  have hneg : (Real.goldenRatio : ℂ) * ((Real.goldenRatio : ℂ) - penroseRotation) =
      ⟨penroseWingX, -penroseWingY⟩ := by
    rw [mul_sub, penroseRotation_scaled]
    apply Complex.ext
    · change Real.goldenRatio * Real.goldenRatio - 0 * 0 - penroseWingX = penroseWingX
      unfold penroseWingX
      ring
    · simp only [Complex.mul_im, Complex.sub_im, Complex.ofReal_re, Complex.ofReal_im,
        mul_zero, zero_mul, add_zero, zero_sub]
  rcases hw with rfl | rfl <;> cases r <;>
    first | exact penroseRotation_scaled.symm | exact hneg.symm

private theorem penroseHalf_pos_weights (k r : Bool) (w : Fin 4) (hw : w = 1 ∨ w = 3)
    {a b : ℝ} (ha : 0 < a) (hb : 0 < b) (hab : a + b < 1) :
    Complex.equivRealProd ((a : ℂ) * (penroseAxis k : ℂ) +
      (b : ℂ) * (Real.goldenRatio : ℂ) * wingUnit (wingBelow r w)) ∈
        _root_.interior (penroseHalf k r w) := by
  let W := penroseVertex k r w
  have hy : W.2 ≠ 0 := by
    rcases hw with rfl | rfl <;> cases r <;> simp [W, penroseWingY_pos.ne']
  have h := mem_interior_axis_triangle (x := W.1) (penroseAxis_pos k).ne' hy ha hb hab
  have hswap : ({(0 : Plane), (penroseAxis k, 0), (W.1, W.2)} : Set Plane) =
      {penroseVertex k r 0, penroseVertex k r w, penroseVertex k r 2} := by
    ext p
    simp only [penroseVertex_zero, penroseVertex_two, Prod.eta, W, mem_insert_iff, mem_singleton_iff]
    tauto
  rw [hswap] at h
  rw [mul_assoc, ← penroseWing_complex k r w hw, ← Complex.real_smul, ← Complex.real_smul]
  change Complex.equivRealProdLm
    (a • (penroseAxis k : ℂ) + b • Complex.equivRealProdLm.symm W) ∈ _root_.interior (penroseHalf k r w)
  rw [map_add, map_smul, map_smul, Complex.equivRealProdLm.apply_symm_apply]
  exact h

private theorem chart_half_pos_weights {T : PlaneTiling} {i : T.Cell} {short : ℝ} {mark : Plane → Bool}
    (K : PenroseTileChart (T.tile i) short mark) (w : Fin 4) (hw : w = 1 ∨ w = 3)
    {a b : ℝ} (ha : 0 < a) (hb : 0 < b) (hab : a + b < 1) :
    Complex.equivRealProd (K.center + K.scale * ((a : ℂ) * (penroseAxis K.kite : ℂ) +
      (b : ℂ) * (Real.goldenRatio : ℂ) * wingUnit (wingBelow K.reflected w))) ∈
        _root_.interior (T.tile i).region := by
  let z : ℂ := (a : ℂ) * (penroseAxis K.kite : ℂ) +
      (b : ℂ) * (Real.goldenRatio : ℂ) * wingUnit (wingBelow K.reflected w)
  let E := K.affine.toContinuousAffineEquiv.toHomeomorph
  have h := interior_mono (penroseHalf_subset_region K.kite K.reflected hw)
    (penroseHalf_pos_weights K.kite K.reflected w hw ha hb hab)
  rw [K.region_eq]
  change E (Complex.equivRealProd z) ∈ _root_.interior (E '' penroseRegion K.kite K.reflected)
  rw [← E.image_interior]
  exact mem_image_of_mem E h

theorem penrose_half_dart_across_kite {T : PlaneTiling} {i j : T.Cell} {short : ℝ}
    {mark : Plane → Bool} (K : PenroseTileChart (T.tile i) short mark)
    (D : PenroseTileChart (T.tile j) short mark) (hk : K.kite = true) (hd : D.kite = false)
    (hij : i ≠ j) {a b : Fin 4} (ha : a = 1 ∨ a = 2) (hb : b = 1 ∨ b = 2)
    (he : (T.tile i).polygon.edgeSet ℝ (K.index a) = (T.tile j).polygon.edgeSet ℝ (D.index b)) :
    let W := penroseVertex true K.reflected (penroseShortEdgeWing a)
    (D.affine '' penroseHalf false D.reflected (penroseShortEdgeWing b) =
      convexHull ℝ ({K.affine (Real.goldenRatio • W), K.affine (penroseVertex true K.reflected 2),
        K.affine W} : Set Plane)) ∧
      D.affine (penroseVertex false D.reflected 0) = K.affine (Real.goldenRatio • W) ∧
      D.affine (penroseVertex false D.reflected 2) = K.affine W ∧
      D.affine (penroseVertex false D.reflected (penroseShortEdgeWing b)) =
        K.affine (penroseVertex true K.reflected 2) := by
  let w := penroseShortEdgeWing a
  let v := penroseShortEdgeWing b
  let x := wingBelow K.reflected w
  let y := wingBelow D.reflected v
  let z := wingUnit x
  let z' := wingUnit y
  let φ := Real.goldenRatio
  have hw : w = 1 ∨ w = 3 := penroseShortEdgeWing_cases a
  have hv : v = 1 ∨ v = 3 := penroseShortEdgeWing_cases b
  have hmK (t : Fin 4) := K.vertex_mark t
  have hmD (t : Fin 4) := D.vertex_mark t
  simp only [hk] at hmK
  simp only [hd] at hmD
  rw [K.edge_eq, D.edge_eq, hk, hd] at he
  obtain ⟨hA, hB⟩ := penrose_mixed_type_short_edge_align K.reflected D.reflected
    K.affine D.affine a b ha hb mark hmK hmD he
  change D.affine (penroseVertex false D.reflected 2) = K.affine (penroseVertex true K.reflected w) at hA
  change D.affine (penroseVertex false D.reflected v) = K.affine (penroseVertex true K.reflected 2) at hB
  have hA' : D.center + D.scale = K.center + K.scale * ((φ : ℂ) * z) := by
    apply Complex.equivRealProd.injective
    have htip : Complex.equivRealProd.symm (penroseVertex false D.reflected 2) = 1 := rfl
    simpa only [PenroseTileChart.affine, cartesianSimilarity_apply, htip, mul_one,
      penroseWing_complex true K.reflected w hw] using hA
  have hB' : D.center + D.scale * ((φ : ℂ) * z') = K.center + K.scale * (φ : ℂ) := by
    apply Complex.equivRealProd.injective
    have htip : Complex.equivRealProd.symm (penroseVertex true K.reflected 2) = (φ : ℂ) := rfl
    simpa only [PenroseTileChart.affine, cartesianSimilarity_apply, htip,
      penroseWing_complex false D.reflected v hv] using hB
  have hφ : (φ : ℂ) ^ 2 = (φ : ℂ) + 1 := by exact_mod_cast Real.goldenRatio_sq
  have hvec : D.scale * z' ^ 2 = -(K.scale * z ^ 3) := by
    linear_combination hB' - hA' + D.scale * wingUnit_sq y + K.scale * wingUnit_cube x
  have hxy : y = x := by
    by_contra hne
    have hbool : ∀ x y : Bool, x ≠ y → x = !y := by decide
    have heq : y = !x := hbool y x hne
    have hz' : z' ^ 2 = -z ^ 3 := by change wingUnit y ^ 2 = _; rw [heq, wingUnit_sq_flip]
    have hscale : D.scale = K.scale := by
      rw [hz', ← mul_neg] at hvec
      exact mul_right_cancel₀ (neg_ne_zero.mpr (pow_ne_zero _ (wingUnit_ne x))) hvec
    have hwing : z + z' = (φ : ℂ) := by
      change wingUnit x + wingUnit y = _
      rw [heq, wingUnit_flip]
      ring
    have hwing' : (φ : ℂ) * z + (φ : ℂ) * z' = (φ : ℂ) + 1 := by
      linear_combination (φ : ℂ) * hwing + hφ
    let u : ℝ := (φ - 1) / (3 * φ)
    have hφp : 0 < φ := Real.goldenRatio_pos
    have hu : 0 < u := div_pos (sub_pos.mpr Real.one_lt_goldenRatio) (by positivity)
    have hu' : u + 2 / 3 < 1 := by
      have : u < 1 / 3 := (div_lt_iff₀ (by positivity : 0 < 3 * φ)).2 (by linarith)
      linarith
    have hpK := chart_half_pos_weights K w hw hu (by norm_num : (0 : ℝ) < 2 / 3) hu'
    have hpD := chart_half_pos_weights D v hv (by norm_num : (0 : ℝ) < 1 / 3)
      (by norm_num : (0 : ℝ) < 1 / 3) (by norm_num : (1 / 3 : ℝ) + 1 / 3 < 1)
    have huC : (u : ℂ) * (φ : ℂ) = ((φ : ℂ) - 1) / 3 := by
      have hn : (φ : ℂ) ≠ 0 := by exact_mod_cast hφp.ne'
      dsimp only [u]
      push_cast
      field_simp
    simp only [hk, hd, penroseAxis, if_true, Bool.false_eq_true, if_false, Complex.ofReal_one] at hpK hpD
    change Complex.equivRealProd
      (D.center + D.scale * (((1 / 3 : ℝ) : ℂ) * 1 + ((1 / 3 : ℝ) : ℂ) * (φ : ℂ) * z')) ∈ _ at hpD
    change Complex.equivRealProd
      (K.center + K.scale * ((u : ℂ) * (φ : ℂ) + ((2 / 3 : ℝ) : ℂ) * (φ : ℂ) * z)) ∈ _ at hpK
    have hp : D.center + D.scale * (((1 / 3 : ℝ) : ℂ) * 1 + ((1 / 3 : ℝ) : ℂ) * (φ : ℂ) * z') =
        K.center + K.scale * ((u : ℂ) * (φ : ℂ) + ((2 / 3 : ℝ) : ℂ) * (φ : ℂ) * z) := by
      rw [hscale] at hA' ⊢
      rw [huC]
      push_cast
      linear_combination hA' + (K.scale / 3) * hwing'
    rw [hp] at hpD
    exact hij (tile_eq_of_mem_interior_mem hpK (interior_subset hpD))
  have hz : z' = z := congrArg wingUnit hxy
  have hscale : D.scale = -(K.scale * z) := by
    rw [hz] at hvec
    apply mul_right_cancel₀ (pow_ne_zero 2 (wingUnit_ne x))
    linear_combination hvec
  have hcenter : D.center = K.center + K.scale * ((φ : ℂ) * ((φ : ℂ) * z)) := by
    linear_combination hA' - hscale - K.scale * z * hφ
  have ht : D.affine (penroseVertex false D.reflected 0) =
      K.affine (φ • penroseVertex true K.reflected w) := by
    have hzero : Complex.equivRealProd.symm (0 : Plane) = 0 := rfl
    simp only [PenroseTileChart.affine, cartesianSimilarity_apply, penroseVertex_zero,
      hzero, mul_zero, add_zero]
    have hsmul : Complex.equivRealProd.symm (φ • penroseVertex true K.reflected w) =
        (φ : ℂ) * ((φ : ℂ) * z) := by
      change Complex.equivRealProdLm.symm (φ • penroseVertex true K.reflected w) = _
      rw [map_smul]
      change φ • Complex.equivRealProd.symm (penroseVertex true K.reflected w) = _
      rw [penroseWing_complex true K.reflected w hw, Complex.real_smul]
    rw [hsmul, hcenter]
  refine ⟨?_, ht, hA, hB⟩
  change D.affine.toAffineMap '' penroseHalf false D.reflected v = _
  rw [penroseHalf, D.affine.toAffineMap.image_convexHull, image_insert_eq, image_pair]
  change convexHull ℝ ({D.affine (penroseVertex false D.reflected 0),
    D.affine (penroseVertex false D.reflected v), D.affine (penroseVertex false D.reflected 2)} : Set Plane) = _
  rw [ht, hB, hA]

private theorem goldenRatio_coe_ne : (Real.goldenRatio : ℂ) ≠ 0 := by
  exact_mod_cast Real.goldenRatio_ne_zero

noncomputable def penroseDilatedChart {t : Tile} {short : ℝ} {mark : Plane → Bool}
    (K : PenroseTileChart t short mark) : Plane ≃ᵃ[ℝ] Plane :=
  cartesianSimilarity K.center (K.scale * (Real.goldenRatio : ℂ))
    (mul_ne_zero K.scale_ne goldenRatio_coe_ne)

theorem penroseDilatedChart_apply {t : Tile} {short : ℝ} {mark : Plane → Bool}
    (K : PenroseTileChart t short mark) (p : Plane) :
    penroseDilatedChart K p = K.affine (Real.goldenRatio • p) := by
  have h : Complex.equivRealProd.symm (Real.goldenRatio • p) =
      (Real.goldenRatio : ℂ) * Complex.equivRealProd.symm p := by
    change Complex.equivRealProdLm.symm (Real.goldenRatio • p) = _
    rw [map_smul]
    rfl
  simp only [penroseDilatedChart, PenroseTileChart.affine, cartesianSimilarity_apply, h, mul_assoc]

private theorem triangle_insert_cycle (p q r : Plane) :
    ({p, q, r} : Set Plane) = {r, p, q} := by
  ext x
  simp only [mem_insert_iff, mem_singleton_iff]
  tauto

theorem penrose_kiteHalf_union_dartHalf {T : PlaneTiling} {i j : T.Cell} {short : ℝ}
    {mark : Plane → Bool} (K : PenroseTileChart (T.tile i) short mark)
    (D : PenroseTileChart (T.tile j) short mark) (hk : K.kite = true) (hd : D.kite = false)
    (hij : i ≠ j) {a b : Fin 4} (ha : a = 1 ∨ a = 2) (hb : b = 1 ∨ b = 2)
    (he : (T.tile i).polygon.edgeSet ℝ (K.index a) = (T.tile j).polygon.edgeSet ℝ (D.index b)) :
    K.affine '' penroseHalf true K.reflected (penroseShortEdgeWing a) ∪
      D.affine '' penroseHalf false D.reflected (penroseShortEdgeWing b) =
        penroseDilatedChart K '' penroseHalf false K.reflected (penroseShortEdgeWing a) := by
  let w := penroseShortEdgeWing a
  let W := penroseVertex true K.reflected w
  let φ := Real.goldenRatio
  let C := K.affine (penroseVertex true K.reflected 2)
  let A := K.affine 0
  let B := K.affine W
  let P := K.affine (φ • W)
  have hφ : 0 < φ := Real.goldenRatio_pos
  have ht₀ : 0 < 1 / φ := one_div_pos.mpr hφ
  have ht₁ : 1 / φ < 1 := by
    exact (div_lt_iff₀ hφ).2 (by simpa using Real.one_lt_goldenRatio)
  have hline : B = (1 - 1 / φ) • A + (1 / φ) • P := by
    change K.affine.toAffineMap W = _
    have heq : AffineMap.lineMap (0 : Plane) (φ • W) (1 / φ) = W := by
      rw [AffineMap.lineMap_apply_module, smul_zero, zero_add, smul_smul, one_div_mul_cancel hφ.ne', one_smul]
    rw [← heq, K.affine.toAffineMap.apply_lineMap, AffineMap.lineMap_apply_module]
    rfl
  have hw : penroseVertex false K.reflected w = W := by
    rcases penroseShortEdgeWing_cases a with h | h <;> dsimp [W, w] <;> rw [h] <;> rfl
  have hc : φ • penroseVertex false K.reflected 2 = penroseVertex true K.reflected 2 := by
    apply Prod.ext <;> simp [penroseAxis, φ]
  rw [(penrose_half_dart_across_kite K D hk hd hij ha hb he).1, penroseHalf_image, penroseHalf_image]
  simp only [penroseDilatedChart_apply, penroseVertex_zero, smul_zero]
  change convexHull ℝ ({A, B, C} : Set Plane) ∪ convexHull ℝ ({P, C, B} : Set Plane) =
    convexHull ℝ ({A, K.affine (φ • penroseVertex false K.reflected w),
      K.affine (φ • penroseVertex false K.reflected 2)} : Set Plane)
  rw [hw, hc]
  change _ = convexHull ℝ ({A, P, C} : Set Plane)
  rw [triangle_insert_cycle A B C, ← triangle_insert_cycle C B P, triangle_insert_cycle A P C]
  simpa only [← hline] using (convexHull_triangle_split A P C ht₀ ht₁).symm

variable {T : PlaneTiling} {short : ℝ} {mark : Plane → Bool}
variable (hT : T.edgeToEdge) (chart : ∀ i : T.Cell, PenroseTileChart (T.tile i) short mark)

noncomputable def penroseDartHalfRegion (s : PenroseShortSide T) : Set Plane :=
  (chart s.1).affine '' penroseHalf false (chart s.1).reflected (penroseShortEdgeWing s.2.val)

noncomputable def penroseKiteContribution (i : PenroseKiteIndex chart) : Set Plane :=
  (T.tile i.val).region ∪
    ⋃ a : {a : {a : Fin 4 // a = 1 ∨ a = 2} //
        (chart (penroseShortSidePartner hT chart (i.val, a)).1).kite = false},
      penroseDartHalfRegion chart (penroseShortSidePartner hT chart (i.val, a.val))

noncomputable def penroseFinePieceRegion (s : PenroseFinePiece chart) : Set Plane :=
  match s with
  | .inl i => (T.tile i.val).region
  | .inr d => penroseDartHalfRegion chart d.val

noncomputable def penroseGroupRegion (g : Quotient (penroseKiteGroups hT chart)) : Set Plane :=
  ⋃ p : {p : PenroseFinePiece chart // penroseFinePieceGroup hT chart p = g},
    penroseFinePieceRegion chart p.val

theorem penroseGroupRegion_eq_iUnion_contributions (g : Quotient (penroseKiteGroups hT chart)) :
    penroseGroupRegion hT chart g =
      ⋃ (i : PenroseKiteIndex chart) (_ : penroseFinePieceGroup hT chart (.inl i) = g),
        penroseKiteContribution hT chart i := by
  ext p
  simp only [penroseGroupRegion, mem_iUnion]
  constructor
  · rintro ⟨⟨f, hf⟩, hp⟩
    cases f with
    | inl i => exact ⟨i, hf, Or.inl hp⟩
    | inr d =>
      let i := penroseFinePieceKite hT chart (.inr d)
      let s := penroseShortSidePartner hT chart d.val
      have hpair : ((i.val, s.2) : PenroseShortSide T) = s := rfl
      have hd : (chart (penroseShortSidePartner hT chart (i.val, s.2)).1).kite = false := by
        rw [hpair, penroseShortSidePartner_partner]
        exact d.property
      refine ⟨i, hf, Or.inr (mem_iUnion.mpr ⟨⟨s.2, hd⟩, ?_⟩)⟩
      change p ∈ penroseDartHalfRegion chart (penroseShortSidePartner hT chart (i.val, s.2))
      rw [hpair, penroseShortSidePartner_partner]
      exact hp
  · rintro ⟨i, hi, hp⟩
    rcases hp with hp | hp
    · exact ⟨⟨.inl i, hi⟩, hp⟩
    · obtain ⟨a, ha⟩ := mem_iUnion.mp hp
      let s : PenroseShortSide T := (i.val, a.val)
      let d : PenroseFinePiece chart := .inr ⟨penroseShortSidePartner hT chart s, a.property⟩
      have hd : penroseFinePieceKite hT chart d = i :=
        Subtype.ext (congrArg Prod.fst (penroseShortSidePartner_partner hT chart s))
      have hgroup : penroseFinePieceGroup hT chart d = g := by
        change Quotient.mk (penroseKiteGroups hT chart) (penroseFinePieceKite hT chart d) = g
        rw [hd]
        exact hi
      exact ⟨⟨d, hgroup⟩, ha⟩

private def shortSideOne : {a : Fin 4 // a = 1 ∨ a = 2} := ⟨1, Or.inl rfl⟩
private def shortSideTwo : {a : Fin 4 // a = 1 ∨ a = 2} := ⟨2, Or.inr rfl⟩

private theorem shortSide_one_or_two (a : {a : Fin 4 // a = 1 ∨ a = 2}) :
    a = shortSideOne ∨ a = shortSideTwo :=
  a.property.imp Subtype.ext Subtype.ext

abbrev PenroseHalfIndex := {s : PenroseShortSide T // (chart s.1).kite = false}

def penroseLongEndpoints (kite : Bool) (V : Fin 4 → Plane) (other : Bool) : Plane × Plane :=
  let w : Fin 4 := if other then 3 else 1
  if kite then (V 0, V w) else (V w, V 0)

def PenroseHalfOnLongEdge (d : PenroseHalfIndex chart) (ends : Plane × Plane) : Prop :=
  let D := chart d.val.1
  D.affine (penroseVertex false D.reflected 0) = ends.1 ∧
    D.affine (penroseVertex false D.reflected 2) =
      AffineMap.lineMap ends.1 ends.2 (1 / Real.goldenRatio ^ 2)

noncomputable def penroseBend (kite : Bool) (V : Fin 4 → Plane) (side : Bool) : Plane :=
  let e := penroseLongEndpoints kite V side
  AffineMap.lineMap e.1 e.2 (1 / Real.goldenRatio ^ 2)

noncomputable def penroseChildTip (kite : Bool) (V : Fin 4 → Plane) : Plane :=
  if kite then AffineMap.lineMap (V 2) (V 0) (1 / Real.goldenRatio ^ 2) else V 2

noncomputable def penroseChildHalf (kite : Bool) (V : Fin 4 → Plane) (side : Bool) : Set Plane :=
  convexHull ℝ ({(penroseLongEndpoints kite V side).1, penroseChildTip kite V, penroseBend kite V side} : Set Plane)

noncomputable def penroseHalfWing (d : PenroseHalfIndex chart) : Plane :=
  let D := chart d.val.1
  D.affine (penroseVertex false D.reflected (penroseShortEdgeWing d.val.2.val))

noncomputable def penroseChildKite (kite : Bool) (V : Fin 4 → Plane) (side : Bool) : Set Plane :=
  let root := if kite then V (if side then 3 else 1) else V 0
  let w₁ := if kite then V 2 else penroseBend false V false
  let w₂ := if kite then penroseBend true V side else penroseBend false V true
  let tip := penroseChildTip kite V
  convexHull ℝ ({root, w₁, tip} : Set Plane) ∪ convexHull ℝ ({root, w₂, tip} : Set Plane)

def PenroseKiteSubdivision (G : Quotient (penroseKiteGroups hT chart)) (kite : Bool) (V : Fin 4 → Plane) : Prop :=
  {R : Set Plane | ∃ i : PenroseKiteIndex chart, penroseFinePieceGroup hT chart (.inl i) = G ∧
    (T.tile i.val).region = R} = range (penroseChildKite kite V)

def PenroseLongIncidences (G : Quotient (penroseKiteGroups hT chart))
    (kite : Bool) (V : Fin 4 → Plane) : Prop :=
  (∀ side : Bool, ∃ d : PenroseHalfIndex chart, penroseFinePieceGroup hT chart (.inr d) = G ∧
    PenroseHalfOnLongEdge chart d (penroseLongEndpoints kite V side) ∧
    penroseDartHalfRegion chart d.val = penroseChildHalf kite V side ∧
    penroseHalfWing chart d = penroseChildTip kite V) ∧
  ∀ d : PenroseHalfIndex chart, penroseFinePieceGroup hT chart (.inr d) = G →
    ∃ side : Bool, PenroseHalfOnLongEdge chart d (penroseLongEndpoints kite V side) ∧
      penroseDartHalfRegion chart d.val = penroseChildHalf kite V side ∧
      penroseHalfWing chart d = penroseChildTip kite V

def penroseLongIndex (side : Bool) : Fin 4 := if side then 3 else 0

def penroseSideWing (side : Bool) : Fin 4 := if side then 3 else 1

def penroseFinePieceParent : PenroseFinePiece chart → T.Cell
  | .inl k => k.val
  | .inr d => d.val.1

def PenroseFinePieceLongSide (p : PenroseFinePiece chart) (side : Bool) : Prop :=
  match p with
  | .inl _ => True
  | .inr d => penroseShortEdgeWing d.val.2.val = penroseSideWing side

def PenroseShortIncidences (G : Quotient (penroseKiteGroups hT chart)) (V : Fin 4 → Plane) : Prop :=
  ∀ side : Bool, ∃ (p : PenroseFinePiece chart) (fineSide : Bool),
    penroseFinePieceGroup hT chart p = G ∧ PenroseFinePieceLongSide chart p fineSide ∧
    (T.tile (penroseFinePieceParent chart p)).polygon.edgeSet ℝ
      ((chart (penroseFinePieceParent chart p)).index (penroseLongIndex fineSide)) =
      segment ℝ (V (penroseSideWing side)) (V 2)

theorem penroseChart_long_side_eq {t : Tile} {short : ℝ} {mark : Plane → Bool}
    (K : PenroseTileChart t short mark) (side : Bool) :
    t.polygon.edgeSet ℝ (K.index (penroseLongIndex side)) =
      segment ℝ (K.affine (penroseVertex K.kite K.reflected 0))
        (K.affine (penroseVertex K.kite K.reflected (penroseSideWing side))) := by
  rw [K.edge_eq]
  cases side
  · rfl
  · exact segment_symm ℝ _ _

private theorem shortWing_matches_long (a : {a : Fin 4 // a = 1 ∨ a = 2}) :
    ∃ side : Bool, penroseShortEdgeWing a.val = penroseSideWing side := by
  rcases shortSide_one_or_two a with rfl | rfl
  · exact ⟨false, rfl⟩
  · exact ⟨true, rfl⟩

private noncomputable def attachedHalf (i : PenroseKiteIndex chart)
    (a : {a : Fin 4 // a = 1 ∨ a = 2})
    (hd : (chart (penroseShortSidePartner hT chart (i.val, a)).1).kite = false) : PenroseHalfIndex chart :=
  ⟨penroseShortSidePartner hT chart (i.val, a), hd⟩

private theorem attachedHalf_group (i : PenroseKiteIndex chart)
    (a : {a : Fin 4 // a = 1 ∨ a = 2})
    (hd : (chart (penroseShortSidePartner hT chart (i.val, a)).1).kite = false) :
    penroseFinePieceGroup hT chart (.inr (attachedHalf hT chart i a hd)) =
      penroseFinePieceGroup hT chart (.inl i) := by
  apply congrArg (Quotient.mk (penroseKiteGroups hT chart))
  apply Subtype.ext
  exact congrArg Prod.fst (penroseShortSidePartner_partner hT chart (i.val, a))

private theorem half_eq_attachedHalf (d : PenroseHalfIndex chart) (i : PenroseKiteIndex chart)
    (h : penroseFinePieceKite hT chart (.inr d) = i) :
    ∃ (a : {a : Fin 4 // a = 1 ∨ a = 2})
      (hd : (chart (penroseShortSidePartner hT chart (i.val, a)).1).kite = false),
      d = attachedHalf hT chart i a hd := by
  let s := penroseShortSidePartner hT chart d.val
  have hp : ((i.val, s.2) : PenroseShortSide T) = s := Prod.ext (congrArg Subtype.val h).symm rfl
  have he : penroseShortSidePartner hT chart (i.val, s.2) = d.val := by
    rw [hp, penroseShortSidePartner_partner]
  have hd : (chart (penroseShortSidePartner hT chart (i.val, s.2)).1).kite = false := by
    rw [he]
    exact d.property
  exact ⟨s.2, hd, Subtype.ext he.symm⟩

private theorem attachedHalf_geometry (i : PenroseKiteIndex chart)
    (a : {a : Fin 4 // a = 1 ∨ a = 2})
    (hd : (chart (penroseShortSidePartner hT chart (i.val, a)).1).kite = false) :
    let K := chart i.val
    let W := penroseVertex true K.reflected (penroseShortEdgeWing a.val)
    PenroseHalfOnLongEdge chart (attachedHalf hT chart i a hd)
      (K.affine (Real.goldenRatio • W), K.affine 0) ∧
    penroseDartHalfRegion chart (attachedHalf hT chart i a hd).val = convexHull ℝ
      ({K.affine (Real.goldenRatio • W), K.affine (penroseVertex true K.reflected 2), K.affine W} : Set Plane) ∧
    (K.affine W = AffineMap.lineMap (K.affine (Real.goldenRatio • W)) (K.affine 0) (1 / Real.goldenRatio ^ 2)) ∧
    penroseHalfWing chart (attachedHalf hT chart i a hd) = K.affine (penroseVertex true K.reflected 2) := by
  let K := chart i.val
  let W := penroseVertex true K.reflected (penroseShortEdgeWing a.val)
  let s := penroseShortSidePartner hT chart (i.val, a)
  let D := chart s.1
  obtain ⟨hne, he⟩ := penroseShortSidePartner_spec hT chart (i.val, a)
  obtain ⟨hregion, hP, hW, hC⟩ := penrose_half_dart_across_kite K D i.property hd hne.symm
    a.property s.2.property he
  have hline : K.affine W =
      AffineMap.lineMap (K.affine (Real.goldenRatio • W)) (K.affine 0) (1 / Real.goldenRatio ^ 2) := by
    change K.affine.toAffineMap W = AffineMap.lineMap (K.affine.toAffineMap (Real.goldenRatio • W))
      (K.affine.toAffineMap 0) (1 / Real.goldenRatio ^ 2)
    rw [← K.affine.toAffineMap.apply_lineMap, AffineMap.lineMap_apply_module, smul_zero, add_zero, smul_smul]
    have hφ := Real.goldenRatio_ne_zero
    have hc : (1 - 1 / Real.goldenRatio ^ 2) * Real.goldenRatio = 1 := by
      have he := Real.goldenRatio_sq
      generalize Real.goldenRatio = φ at hφ he ⊢
      field_simp
      linear_combination he
    rw [hc, one_smul]
  exact ⟨⟨hP, hW.trans hline⟩, hregion, hline, hC⟩

private theorem penroseKite_extendedWing_mark (i : PenroseKiteIndex chart)
    (a : {a : Fin 4 // a = 1 ∨ a = 2})
    (hd : (chart (penroseShortSidePartner hT chart (i.val, a)).1).kite = false) :
    mark ((chart i.val).affine (Real.goldenRatio •
      penroseVertex true (chart i.val).reflected (penroseShortEdgeWing a.val))) = false := by
  let s := penroseShortSidePartner hT chart (i.val, a)
  let K := chart i.val
  let D := chart s.1
  obtain ⟨hne, he⟩ := penroseShortSidePartner_spec hT chart (i.val, a)
  have h := (penrose_half_dart_across_kite K D i.property hd hne.symm
    a.property s.2.property he).2.1
  rw [← h]
  have hm := D.vertex_mark 0
  change D.kite = false at hd
  rw [hd] at hm
  exact hm

theorem penroseKiteContribution_eq_dilatedDart (i : PenroseKiteIndex chart)
    (hd : ∀ a : {a : Fin 4 // a = 1 ∨ a = 2},
      (chart (penroseShortSidePartner hT chart (i.val, a)).1).kite = false) :
    penroseKiteContribution hT chart i =
      penroseDilatedChart (chart i.val) '' penroseRegion false (chart i.val).reflected := by
  let K := chart i.val
  let s₁ := penroseShortSidePartner hT chart (i.val, shortSideOne)
  let s₂ := penroseShortSidePartner hT chart (i.val, shortSideTwo)
  have he : penroseKiteContribution hT chart i = (T.tile i.val).region ∪
      (penroseDartHalfRegion chart s₁ ∪ penroseDartHalfRegion chart s₂) := by
    ext p
    simp only [penroseKiteContribution, mem_union, mem_iUnion]
    constructor
    · rintro (hp | ⟨a, ha⟩)
      · exact Or.inl hp
      · obtain h | h := shortSide_one_or_two a.val
        · change p ∈ penroseDartHalfRegion chart (penroseShortSidePartner hT chart (i.val, a.val)) at ha
          rw [h] at ha
          exact Or.inr (Or.inl ha)
        · change p ∈ penroseDartHalfRegion chart (penroseShortSidePartner hT chart (i.val, a.val)) at ha
          rw [h] at ha
          exact Or.inr (Or.inr ha)
    · rintro (hp | hp | hp)
      · exact Or.inl hp
      · exact Or.inr ⟨⟨shortSideOne, hd shortSideOne⟩, hp⟩
      · exact Or.inr ⟨⟨shortSideTwo, hd shortSideTwo⟩, hp⟩
  have hmerge (a : {a : Fin 4 // a = 1 ∨ a = 2}) :
      K.affine '' penroseHalf true K.reflected (penroseShortEdgeWing a.val) ∪
        penroseDartHalfRegion chart (penroseShortSidePartner hT chart (i.val, a)) =
      penroseDilatedChart K '' penroseHalf false K.reflected (penroseShortEdgeWing a.val) := by
    let s := penroseShortSidePartner hT chart (i.val, a)
    obtain ⟨hne, hEdge⟩ := penroseShortSidePartner_spec hT chart (i.val, a)
    exact penrose_kiteHalf_union_dartHalf K (chart s.1) i.property (hd a)
      hne.symm a.property s.2.property hEdge
  rw [he, K.region_eq]
  change (K.affine '' penroseRegion K.kite K.reflected) ∪ _ = _
  have hk : K.kite = true := i.property
  rw [hk, penroseRegion_eq_halves true, image_union, penroseRegion_eq_halves false, image_union]
  have h₁ := hmerge shortSideOne
  have h₂ := hmerge shortSideTwo
  change K.affine '' penroseHalf true K.reflected 1 ∪ penroseDartHalfRegion chart s₁ =
    penroseDilatedChart K '' penroseHalf false K.reflected 1 at h₁
  change K.affine '' penroseHalf true K.reflected 3 ∪ penroseDartHalfRegion chart s₂ =
    penroseDilatedChart K '' penroseHalf false K.reflected 3 at h₂
  rw [← h₁, ← h₂]
  ac_rfl

private theorem sole_kite_shortSide_dart (i : PenroseKiteIndex chart)
    (hsolo : ∀ j, ¬ penroseKitesPaired hT chart i j) (a : {a : Fin 4 // a = 1 ∨ a = 2}) :
    (chart (penroseShortSidePartner hT chart (i.val, a)).1).kite = false := by
  let s := penroseShortSidePartner hT chart (i.val, a)
  change (chart s.1).kite = false
  cases h : (chart s.1).kite
  · rfl
  · exact (hsolo ⟨s.1, h⟩ ⟨a, rfl⟩).elim

private def shortSideForWing (side : Bool) : {a : Fin 4 // a = 1 ∨ a = 2} :=
  if side then shortSideTwo else shortSideOne

private theorem dilated_dart_tip {t : Tile} {short : ℝ} {mark : Plane → Bool}
    (K : PenroseTileChart t short mark) :
    penroseDilatedChart K (penroseVertex false K.reflected 2) =
      K.affine (penroseVertex true K.reflected 2) := by
  rw [penroseDilatedChart_apply]
  congr 1
  apply Prod.ext <;> simp [penroseAxis]

private theorem single_kite_bend_eq (i : PenroseKiteIndex chart)
    (hsolo : ∀ j, ¬ penroseKitesPaired hT chart i j) (side : Bool) :
    let K := chart i.val
    penroseBend false (penroseDilatedChart K ∘ penroseVertex false K.reflected) side =
      K.affine (penroseVertex true K.reflected (penroseSideWing side)) := by
  let K := chart i.val
  let a := shortSideForWing side
  have h := (attachedHalf_geometry hT chart i a (sole_kite_shortSide_dart hT chart i hsolo a)).2.2.1
  change K.affine (penroseVertex true K.reflected (penroseShortEdgeWing a.val)) =
    AffineMap.lineMap (K.affine (Real.goldenRatio • penroseVertex true K.reflected (penroseShortEdgeWing a.val)))
      (K.affine 0) (1 / Real.goldenRatio ^ 2) at h
  cases side <;>
    simp only [penroseBend, penroseLongEndpoints, penroseSideWing, Bool.false_eq_true, if_false, if_true,
      Function.comp_apply, penroseDilatedChart_apply, penroseVertex_zero, smul_zero] <;>
    exact h.symm

theorem penrose_single_kite_group_region (i : PenroseKiteIndex chart)
    (hsolo : ∀ j, ¬ penroseKitesPaired hT chart i j) :
    penroseGroupRegion hT chart (penroseFinePieceGroup hT chart (.inl i)) =
      penroseDilatedChart (chart i.val) '' penroseRegion false (chart i.val).reflected := by
  rw [← penroseKiteContribution_eq_dilatedDart hT chart i (sole_kite_shortSide_dart hT chart i hsolo),
    penroseGroupRegion_eq_iUnion_contributions]
  ext p
  simp only [mem_iUnion]
  constructor
  · rintro ⟨j, hj, hp⟩
    rcases (penrose_kites_in_same_group_iff hT chart i j).mp hj.symm with h | h
    · rwa [← h] at hp
    · exact (hsolo j h).elim
  · intro hp
    exact ⟨i, rfl, hp⟩

theorem penrose_single_kite_group_marks (i : PenroseKiteIndex chart)
    (hsolo : ∀ j, ¬ penroseKitesPaired hT chart i j) (w : Fin 4) :
    (!(mark (penroseDilatedChart (chart i.val) (penroseVertex false (chart i.val).reflected w)))) =
      penroseVertexMark false w := by
  let K := chart i.val
  have hk : K.kite = true := i.property
  have hmark (w : Fin 4) := K.vertex_mark w
  simp only [hk] at hmark
  have hwing (a : {a : Fin 4 // a = 1 ∨ a = 2}) :=
    penroseKite_extendedWing_mark hT chart i a (sole_kite_shortSide_dart hT chart i hsolo a)
  rw [penroseDilatedChart_apply]
  fin_cases w
  · change (!(mark (K.affine (Real.goldenRatio • penroseVertex false K.reflected 0)))) = false
    rw [penroseVertex_zero, smul_zero, ← penroseVertex_zero true K.reflected, hmark 0]
    rfl
  · change (!(mark (K.affine (Real.goldenRatio • penroseVertex true K.reflected 1)))) = true
    rw [show mark (K.affine (Real.goldenRatio • penroseVertex true K.reflected 1)) = false from hwing shortSideOne]
    rfl
  · change (!(mark (K.affine (Real.goldenRatio • penroseVertex false K.reflected 2)))) = false
    have he : Real.goldenRatio • penroseVertex false K.reflected 2 = penroseVertex true K.reflected 2 := by
      apply Prod.ext <;> simp [penroseAxis]
    rw [he, hmark 2]
    rfl
  · change (!(mark (K.affine (Real.goldenRatio • penroseVertex true K.reflected 3)))) = true
    rw [show mark (K.affine (Real.goldenRatio • penroseVertex true K.reflected 3)) = false from hwing shortSideTwo]
    rfl

theorem penrose_single_kite_group_long (i : PenroseKiteIndex chart)
    (hsolo : ∀ j, ¬ penroseKitesPaired hT chart i j) :
    PenroseLongIncidences hT chart (penroseFinePieceGroup hT chart (.inl i)) false
      (penroseDilatedChart (chart i.val) ∘ penroseVertex false (chart i.val).reflected) := by
  let K := chart i.val
  let V := penroseDilatedChart K ∘ penroseVertex false K.reflected
  let a := shortSideForWing
  let hd (side : Bool) := sole_kite_shortSide_dart hT chart i hsolo (a side)
  have halign (side : Bool) :
      PenroseHalfOnLongEdge chart (attachedHalf hT chart i (a side) (hd side))
        (penroseLongEndpoints false V side) ∧
      penroseDartHalfRegion chart (attachedHalf hT chart i (a side) (hd side)).val =
        penroseChildHalf false V side ∧
      penroseHalfWing chart (attachedHalf hT chart i (a side) (hd side)) = penroseChildTip false V := by
    have h := attachedHalf_geometry hT chart i (a side) (hd side)
    have h0 : V 0 = K.affine 0 := by
      simp only [V, Function.comp_apply, penroseDilatedChart_apply, penroseVertex_zero, smul_zero]
    have hw : V (if side then 3 else 1) = K.affine (Real.goldenRatio •
        penroseVertex true K.reflected (penroseShortEdgeWing (a side).val)) := by
      simp only [V, Function.comp_apply, penroseDilatedChart_apply]
      cases side <;> rfl
    refine ⟨?_, ?_, ?_⟩
    · unfold penroseLongEndpoints
      simp only [Bool.false_eq_true, if_false]
      rw [hw, h0]
      exact h.1
    · simp only [penroseChildHalf, penroseLongEndpoints, Bool.false_eq_true, if_false, penroseChildTip]
      rw [single_kite_bend_eq hT chart i hsolo side, hw]
      change _ = convexHull ℝ ({K.affine (Real.goldenRatio • penroseVertex true K.reflected
        (penroseShortEdgeWing (a side).val)), penroseDilatedChart K (penroseVertex false K.reflected 2),
        K.affine (penroseVertex true K.reflected (penroseSideWing side))} : Set Plane)
      rw [dilated_dart_tip]
      cases side <;> exact h.2.1
    · change penroseHalfWing chart (attachedHalf hT chart i (a side) (hd side)) =
        penroseDilatedChart K (penroseVertex false K.reflected 2)
      rw [dilated_dart_tip]
      exact h.2.2.2
  refine ⟨fun side => ⟨attachedHalf hT chart i (a side) (hd side), attachedHalf_group hT chart i _ _,
    (halign side).1, (halign side).2⟩, ?_⟩
  intro d hgroup
  have hrs : i = penroseFinePieceKite hT chart (.inr d) ∨
      penroseKitesPaired hT chart i (penroseFinePieceKite hT chart (.inr d)) := Quotient.exact hgroup.symm
  have hr : penroseFinePieceKite hT chart (.inr d) = i :=
    hrs.elim Eq.symm (fun h => (hsolo _ h).elim)
  obtain ⟨w, _, rfl⟩ := half_eq_attachedHalf hT chart d i hr
  rcases shortSide_one_or_two w with rfl | rfl
  · exact ⟨false, halign false⟩
  · exact ⟨true, halign true⟩

theorem penrose_single_kite_group_subdivision (i : PenroseKiteIndex chart)
    (hsolo : ∀ j, ¬ penroseKitesPaired hT chart i j) :
    PenroseKiteSubdivision hT chart (penroseFinePieceGroup hT chart (.inl i)) false
      (penroseDilatedChart (chart i.val) ∘ penroseVertex false (chart i.val).reflected) := by
  let K := chart i.val
  let V := penroseDilatedChart K ∘ penroseVertex false K.reflected
  have hchild (side : Bool) : penroseChildKite false V side = (T.tile i.val).region := by
    have h0 : V 0 = K.affine 0 := by
      simp only [V, Function.comp_apply, penroseDilatedChart_apply, penroseVertex_zero, smul_zero]
    have h2 : V 2 = K.affine (penroseVertex true K.reflected 2) := dilated_dart_tip K
    simp only [penroseChildKite, penroseChildTip, Bool.false_eq_true, if_false, h0, h2]
    rw [show penroseBend false V false = K.affine (penroseVertex true K.reflected 1) from
      single_kite_bend_eq hT chart i hsolo false,
      show penroseBend false V true = K.affine (penroseVertex true K.reflected 3) from
      single_kite_bend_eq hT chart i hsolo true]
    rw [K.region_eq, show K.kite = true from i.property, penroseRegion_eq_halves, image_union,
      penroseHalf_image, penroseHalf_image, penroseVertex_zero]
  ext R
  constructor
  · rintro ⟨j, hj, hr⟩
    have h : i = j := ((penrose_kites_in_same_group_iff hT chart i j).mp hj.symm).elim id
      (fun h => (hsolo _ h).elim)
    subst j
    exact ⟨false, (hchild false).trans hr⟩
  · rintro ⟨side, rfl⟩
    exact ⟨i, rfl, (hchild side).symm⟩

theorem penrose_single_kite_group_short (i : PenroseKiteIndex chart)
    (hsolo : ∀ j, ¬ penroseKitesPaired hT chart i j) :
    PenroseShortIncidences hT chart (penroseFinePieceGroup hT chart (.inl i))
      (penroseDilatedChart (chart i.val) ∘ penroseVertex false (chart i.val).reflected) := by
  intro side
  let a := if side then shortSideTwo else shortSideOne
  let K := chart i.val
  let u := penroseShortSidePartner hT chart (i.val, a)
  let D := chart u.1
  have hd : D.kite = false := sole_kite_shortSide_dart hT chart i hsolo a
  obtain ⟨hne, he⟩ := penroseShortSidePartner_spec hT chart (i.val, a)
  obtain ⟨_, hP, _, hC⟩ := penrose_half_dart_across_kite K D i.property hd hne.symm
    a.property u.2.property he
  obtain ⟨fineSide, hv⟩ := shortWing_matches_long u.2
  refine ⟨.inr (attachedHalf hT chart i a hd), fineSide, attachedHalf_group hT chart i a hd, hv, ?_⟩
  change (T.tile u.1).polygon.edgeSet ℝ (D.index (penroseLongIndex fineSide)) = _
  rw [penroseChart_long_side_eq, hd, ← hv, hP, hC]
  simp only [Function.comp_apply, penroseDilatedChart_apply]
  have ht : Real.goldenRatio • penroseVertex false K.reflected 2 = penroseVertex true K.reflected 2 := by
    apply Prod.ext <;> simp [penroseAxis]
  rw [ht]
  cases side <;> rfl

private theorem kiteWingOffset_eq_cube (b : Bool) : kiteWingOffset b = wingUnit b ^ 3 := by
  have ho := kite_wing_offset b 1 (Or.inl rfl)
  have hw := penroseWing_complex true b 1 (Or.inl rfl)
  change Complex.equivRealProd.symm (penroseVertex true b 1) =
    (Real.goldenRatio : ℂ) + kiteWingOffset b at ho
  change Complex.equivRealProd.symm (penroseVertex true b 1) =
    (Real.goldenRatio : ℂ) * wingUnit b at hw
  linear_combination hw - ho - wingUnit_cube b

private theorem wingUnit_fourth (b : Bool) : wingUnit b ^ 4 = wingUnit b - (Real.goldenRatio : ℂ) := by
  have hφ : (Real.goldenRatio : ℂ) ^ 2 = (Real.goldenRatio : ℂ) + 1 := by
    exact_mod_cast Real.goldenRatio_sq
  linear_combination wingUnit b * wingUnit_cube b +
    (Real.goldenRatio : ℂ) * wingUnit_sq b + wingUnit b * hφ

private theorem wingUnit_cube_sq (b : Bool) : (wingUnit b ^ 3) ^ 2 = -wingUnit b := by
  have hf : wingUnit b ^ 5 = -1 := by
    linear_combination wingUnit b * wingUnit_fourth b + wingUnit_sq b
  linear_combination wingUnit b * hf

private theorem wingUnit_mul_flip (b : Bool) : wingUnit b * wingUnit (!b) = 1 := by
  rw [wingUnit_flip]
  linear_combination -wingUnit_sq b

def otherShortSide (a : {a : Fin 4 // a = 1 ∨ a = 2}) : {a : Fin 4 // a = 1 ∨ a = 2} :=
  if a.val = 1 then shortSideTwo else shortSideOne

private theorem otherShortSide_ne (a : {a : Fin 4 // a = 1 ∨ a = 2}) : otherShortSide a ≠ a := by
  rcases shortSide_one_or_two a with rfl | rfl <;> decide

private theorem shortWing_flip (r : Bool) (a : {a : Fin 4 // a = 1 ∨ a = 2}) :
    kiteWingBelow r (penroseShortEdgeWing (otherShortSide a).val) =
      !kiteWingBelow r (penroseShortEdgeWing a.val) := by
  rcases shortSide_one_or_two a with rfl | rfl <;> cases r <;> decide

private theorem kite_half_complement (r : Bool) (a : {a : Fin 4 // a = 1 ∨ a = 2}) :
    penroseRegion true r = penroseHalf true r (penroseShortEdgeWing a.val) ∪
      penroseHalf true r (penroseShortEdgeWing (otherShortSide a).val) := by
  rcases shortSide_one_or_two a with rfl | rfl
  · exact penroseRegion_eq_halves _ _
  · exact (penroseRegion_eq_halves _ _).trans (union_comm _ _)

theorem penroseRegion_eq_shortSide_halves (kite r : Bool) (a : {a : Fin 4 // a = 1 ∨ a = 2}) :
    penroseRegion kite r = penroseHalf kite r (penroseShortEdgeWing a.val) ∪
      penroseHalf kite r (penroseShortEdgeWing (otherShortSide a).val) := by
  rcases shortSide_one_or_two a with rfl | rfl
  · exact penroseRegion_eq_halves _ _
  · exact (penroseRegion_eq_halves _ _).trans (union_comm _ _)

private theorem penrose_affine_scaled_wing {t : Tile} {short : ℝ} {mark : Plane → Bool}
    (K : PenroseTileChart t short mark) (w : Fin 4) (hw : w = 1 ∨ w = 3) :
    K.affine (Real.goldenRatio • penroseVertex true K.reflected w) =
      Complex.equivRealProd (K.center + K.scale * (Real.goldenRatio : ℂ)^2 *
        wingUnit (kiteWingBelow K.reflected w)) := by
  rw [← penroseDilatedChart_apply, penroseDilatedChart, cartesianSimilarity_apply,
    penroseWing_complex true K.reflected w hw]
  congr 1
  unfold wingBelow kiteWingBelow
  ring

private theorem kite_pair_other_side {i j : PenroseKiteIndex chart} {a : {a : Fin 4 // a = 1 ∨ a = 2}}
    (h : (penroseShortSidePartner hT chart (i.val, a)).1 = j.val) :
    (chart (penroseShortSidePartner hT chart (i.val, otherShortSide a)).1).kite = false := by
  obtain ⟨d, hd⟩ := kite_has_shortSidePartner_dart hT chart i.val i.property
  have hne : d ≠ a := by
    intro he
    rw [he, h, j.property] at hd
    contradiction
  have hc : ∀ a d : {a : Fin 4 // a = 1 ∨ a = 2}, d ≠ a → d = otherShortSide a := by decide
  rwa [hc a d hne] at hd

private theorem paired_half_eq_other {i j : PenroseKiteIndex chart} {a : {a : Fin 4 // a = 1 ∨ a = 2}}
    (h : (penroseShortSidePartner hT chart (i.val, a)).1 = j.val) (d : PenroseHalfIndex chart)
    (hd : penroseFinePieceKite hT chart (.inr d) = i) :
    d = attachedHalf hT chart i (otherShortSide a) (kite_pair_other_side hT chart h) := by
  obtain ⟨b, hb, hdb⟩ := half_eq_attachedHalf hT chart d i hd
  have hne : b ≠ a := by
    intro he
    rw [he, h, j.property] at hb
    contradiction
  have hc : ∀ a b : {a : Fin 4 // a = 1 ∨ a = 2}, b ≠ a → b = otherShortSide a := by decide
  obtain rfl : b = otherShortSide a := hc a b hne
  exact hdb

private theorem kite_pair_contribution {i j : PenroseKiteIndex chart} {a : {a : Fin 4 // a = 1 ∨ a = 2}}
    (h : (penroseShortSidePartner hT chart (i.val, a)).1 = j.val) :
    let K := chart i.val
    let B := K.affine (penroseVertex true K.reflected (penroseShortEdgeWing a.val))
    let C := K.affine (penroseVertex true K.reflected 2)
    let A := K.affine 0
    let P := K.affine (Real.goldenRatio •
      penroseVertex true K.reflected (penroseShortEdgeWing (otherShortSide a).val))
    penroseKiteContribution hT chart i = convexHull ℝ ({A, B, C} : Set Plane) ∪
      convexHull ℝ ({A, P, C} : Set Plane) := by
  let K := chart i.val
  let o := otherShortSide a
  let s := penroseShortSidePartner hT chart (i.val, o)
  have hd : (chart s.1).kite = false := kite_pair_other_side hT chart h
  have hc : penroseKiteContribution hT chart i = (T.tile i.val).region ∪ penroseDartHalfRegion chart s := by
    ext p
    simp only [penroseKiteContribution, mem_union, mem_iUnion]
    constructor
    · rintro (hp | ⟨t, ht⟩)
      · exact Or.inl hp
      · have hne : t.val ≠ a := by
          intro he
          have ht' := t.property
          rw [he, h, j.property] at ht'
          contradiction
        have hf : ∀ a d : {a : Fin 4 // a = 1 ∨ a = 2}, d ≠ a → d = otherShortSide a := by decide
        change p ∈ penroseDartHalfRegion chart (penroseShortSidePartner hT chart (i.val, t.val)) at ht
        rw [hf a t.val hne] at ht
        exact Or.inr ht
    · rintro (hp | hp)
      · exact Or.inl hp
      · exact Or.inr ⟨⟨o, hd⟩, hp⟩
  obtain ⟨hne, he⟩ := penroseShortSidePartner_spec hT chart (i.val, o)
  have hm := penrose_kiteHalf_union_dartHalf K (chart s.1) i.property hd hne.symm o.property s.2.property he
  have hk : K.kite = true := i.property
  dsimp only
  rw [hc, K.region_eq, hk, kite_half_complement K.reflected a, image_union, union_assoc]
  change K.affine '' penroseHalf true K.reflected (penroseShortEdgeWing a.val) ∪
    (K.affine '' penroseHalf true K.reflected (penroseShortEdgeWing o.val) ∪
      (chart s.1).affine '' penroseHalf false (chart s.1).reflected (penroseShortEdgeWing s.2.val)) = _
  rw [hm, penroseHalf_image, penroseHalf_image]
  have hw : penroseVertex false K.reflected (penroseShortEdgeWing o.val) =
      penroseVertex true K.reflected (penroseShortEdgeWing o.val) := by
    rcases penroseShortEdgeWing_cases o.val with he | he <;> rw [he] <;> rfl
  have htip : Real.goldenRatio • penroseVertex false K.reflected 2 = penroseVertex true K.reflected 2 := by
    apply Prod.ext <;> simp [penroseAxis]
  rw [hw]
  simp only [penroseDilatedChart_apply, penroseVertex_zero, smul_zero, htip]
  rfl

private theorem wingUnit_norm (b : Bool) : ‖wingUnit b‖ = 1 := by
  have hn : ‖penroseRotation‖ = 1 := by
    apply (sq_eq_sq₀ (norm_nonneg _) zero_le_one).mp
    rw [← Complex.normSq_eq_norm_sq, penroseRotation_normSq, one_pow]
  cases b
  · exact hn
  · have h : wingUnit true = starRingEnd ℂ penroseRotation := by
      apply Complex.ext
      · change Real.goldenRatio - Real.goldenRatio / 2 = _
        rw [Complex.conj_re]
        change Real.goldenRatio - Real.goldenRatio / 2 = Real.goldenRatio / 2
        ring
      · change (Real.goldenRatio : ℂ).im - penroseRotation.im = _
        rw [Complex.ofReal_im, zero_sub, Complex.conj_im]
    rw [h, Complex.norm_conj, hn]

private theorem pair_group_region_eq_union (i j : PenroseKiteIndex chart)
    (hpair : penroseKitesPaired hT chart i j) :
    penroseGroupRegion hT chart (penroseFinePieceGroup hT chart (.inl i)) =
      penroseKiteContribution hT chart i ∪ penroseKiteContribution hT chart j := by
  rw [penroseGroupRegion_eq_iUnion_contributions]
  ext p
  simp only [mem_iUnion, mem_union]
  constructor
  · rintro ⟨k, hk, hp⟩
    rcases (penrose_kites_in_same_group_iff hT chart i k).mp hk.symm with h | h
    · exact Or.inl (h.symm ▸ hp)
    · exact Or.inr (penroseKitesPaired_right_unique hT chart h hpair ▸ hp)
  · rintro (hp | hp)
    · exact ⟨i, rfl, hp⟩
    · exact ⟨j, ((penrose_kites_in_same_group_iff hT chart i j).mpr (Or.inr hpair)).symm, hp⟩

set_option maxHeartbeats 800000 in

theorem penrose_paired_kite_group_region (i j : PenroseKiteIndex chart)
    (hpair : penroseKitesPaired hT chart i j) :
    ∃ (c s : ℂ) (hs : s ≠ 0) (r : Bool), ‖s‖ = Real.goldenRatio * short ∧
      (penroseGroupRegion hT chart (penroseFinePieceGroup hT chart (.inl i)) =
        cartesianSimilarity c s hs '' penroseRegion true r) ∧
      (∀ w : Fin 4, (!(mark (cartesianSimilarity c s hs (penroseVertex true r w)))) = penroseVertexMark true w) ∧
      PenroseLongIncidences hT chart (penroseFinePieceGroup hT chart (.inl i)) true
        (cartesianSimilarity c s hs ∘ penroseVertex true r) ∧
      PenroseShortIncidences hT chart (penroseFinePieceGroup hT chart (.inl i))
        (cartesianSimilarity c s hs ∘ penroseVertex true r) ∧
      PenroseKiteSubdivision hT chart (penroseFinePieceGroup hT chart (.inl i)) true
        (cartesianSimilarity c s hs ∘ penroseVertex true r) := by
  obtain ⟨a, ha⟩ := hpair
  let u := penroseShortSidePartner hT chart (i.val, a)
  let b := u.2
  let K := chart i.val
  let L := chart j.val
  let w := penroseShortEdgeWing a.val
  let v := penroseShortEdgeWing b.val
  let x := kiteWingBelow K.reflected w
  let z := wingUnit x
  let d := wingUnit (!x)
  let g : ℂ := Real.goldenRatio
  have hu : u = ((j.val, b) : PenroseShortSide T) := Prod.ext ha rfl
  have hji : j.val ≠ i.val := by
    have h := (penroseShortSidePartner_spec hT chart (i.val, a)).1
    change u.1 ≠ i.val at h
    rwa [hu] at h
  have hrev : (penroseShortSidePartner hT chart (j.val, b)).1 = i.val := by
    rw [← hu]
    exact congrArg Prod.fst (penroseShortSidePartner_partner hT chart (i.val, a))
  have he := (penroseShortSidePartner_spec hT chart (i.val, a)).2
  change (T.tile i.val).polygon.edgeSet ℝ (K.index a.val) =
    (T.tile u.1).polygon.edgeSet ℝ ((chart u.1).index u.2.val) at he
  rw [hu] at he
  change (T.tile i.val).polygon.edgeSet ℝ (K.index a.val) =
    (T.tile j.val).polygon.edgeSet ℝ (L.index b.val) at he
  have hk : K.kite = true := i.property
  have hl : L.kite = true := j.property
  rw [K.edge_eq, L.edge_eq, hk, hl] at he
  have hmk (t : Fin 4) := K.vertex_mark t
  have hml (t : Fin 4) := L.vertex_mark t
  simp only [hk] at hmk
  simp only [hl] at hml
  obtain ⟨hC, hB⟩ := penrose_same_type_short_edge_align true K.reflected L.reflected K.affine L.affine
    a.val b.val a.property b.property mark hmk hml he
  obtain ⟨hs, hflip, _⟩ := kite_across_aligned_short_edge hji.symm K L hk hl
    (penroseShortEdgeWing_cases a.val) (penroseShortEdgeWing_cases b.val) hC hB
  change L.scale = K.scale * kiteWingOffset x ^ 2 at hs
  rw [kiteWingOffset_eq_cube, wingUnit_cube_sq, mul_neg] at hs
  change L.scale = -(K.scale * z) at hs
  have hCcomplex : K.center + K.scale * g = L.center + L.scale * g := by
    apply Complex.equivRealProd.injective
    exact hC
  have hCenter : L.center = K.center + K.scale * (g + g * z) := by
    rw [hs] at hCcomplex
    linear_combination -hCcomplex
  have hg : g ^ 2 = g + 1 := by dsimp only [g]; exact_mod_cast Real.goldenRatio_sq
  have hgd : d = g - z := wingUnit_flip x
  have hzs : z ^ 2 = g * z - 1 := wingUnit_sq x
  let A := K.affine 0
  let A' := L.affine 0
  let B := K.affine (penroseVertex true K.reflected w)
  let C := K.affine (penroseVertex true K.reflected 2)
  let p := K.center + K.scale * g ^ 2 * d
  let P := Complex.equivRealProd p
  let q := K.scale * g * z ^ 3
  have hzero : Complex.equivRealProd.symm (0 : Plane) = 0 := rfl
  have hApoint : A = Complex.equivRealProd K.center := by
    simp only [A, PenroseTileChart.affine, cartesianSimilarity_apply, hzero, mul_zero, add_zero]
  have hA'point : A' = Complex.equivRealProd L.center := by
    simp only [A', PenroseTileChart.affine, cartesianSimilarity_apply, hzero, mul_zero, add_zero]
  have hP₁ : K.affine (Real.goldenRatio • penroseVertex true K.reflected
      (penroseShortEdgeWing (otherShortSide a).val)) = P := by
    rw [penrose_affine_scaled_wing _ _ (penroseShortEdgeWing_cases _), shortWing_flip]
  have hP₂ : L.affine (Real.goldenRatio • penroseVertex true L.reflected
      (penroseShortEdgeWing (otherShortSide b).val)) = P := by
    rw [penrose_affine_scaled_wing _ _ (penroseShortEdgeWing_cases _), shortWing_flip, hflip, Bool.not_not]
    change Complex.equivRealProd (L.center + L.scale * g ^ 2 * z) = Complex.equivRealProd p
    congr 1
    dsimp only [p]
    rw [hCenter, hs, hgd]
    linear_combination -K.scale * g ^ 2 * hzs - K.scale * g * (1 + z) * hg
  have hq : q ≠ 0 := mul_ne_zero (mul_ne_zero K.scale_ne goldenRatio_coe_ne) (pow_ne_zero _ (wingUnit_ne x))
  let F := cartesianSimilarity p q hq
  have hAmap : F (penroseVertex true x 1) = A := by
    have hw : Complex.equivRealProd.symm (penroseVertex true x 1) = g * z :=
      penroseWing_complex true x 1 (Or.inl rfl)
    change cartesianSimilarity p q hq (penroseVertex true x 1) = _
    rw [cartesianSimilarity_apply, hw, hApoint]
    change Complex.equivRealProd (p + q * (g * z)) = Complex.equivRealProd K.center
    congr 1
    dsimp only [p, q]
    rw [hgd]
    linear_combination K.scale * g ^ 2 * wingUnit_fourth x
  have hA'map : F (penroseVertex true x 3) = A' := by
    have hw : Complex.equivRealProd.symm (penroseVertex true x 3) = g * d :=
      penroseWing_complex true x 3 (Or.inr rfl)
    change cartesianSimilarity p q hq (penroseVertex true x 3) = _
    rw [cartesianSimilarity_apply, hw, hA'point]
    change Complex.equivRealProd (p + q * (g * d)) = Complex.equivRealProd L.center
    congr 1
    dsimp only [p, q]
    rw [hCenter, hgd]
    have hzd : z * (g - z) = 1 := (hgd ▸ wingUnit_mul_flip x)
    linear_combination K.scale * g ^ 2 * z ^ 2 * hzd + K.scale * g ^ 2 * hzs +
      K.scale * g * (1 + z) * hg
  have hBpoint : B = Complex.equivRealProd (K.center + K.scale * (g * z)) := by
    change cartesianSimilarity K.center K.scale K.scale_ne (penroseVertex true K.reflected w) = _
    rw [cartesianSimilarity_apply, penroseWing_complex true K.reflected w (penroseShortEdgeWing_cases _)]
    rfl
  have hBmap : F (penroseVertex true x 2) = B := by
    rw [hBpoint]
    change Complex.equivRealProd (p + q * g) = _
    congr 1
    dsimp only [p, q]
    rw [hgd]
    linear_combination K.scale * g ^ 2 * wingUnit_cube x + K.scale * g * z * hg
  have hPmap : F (penroseVertex true x 0) = P := by
    change cartesianSimilarity p q hq 0 = _
    rw [cartesianSimilarity_apply, hzero, mul_zero, add_zero]
  let t : ℝ := 1 / Real.goldenRatio ^ 2
  have ht₀ : 0 < t := one_div_pos.mpr (sq_pos_of_pos Real.goldenRatio_pos)
  have ht₁ : t < 1 := by
    have hp : 1 < Real.goldenRatio ^ 2 := by linarith [Real.goldenRatio_sq, Real.one_lt_goldenRatio]
    exact (div_lt_iff₀ (zero_lt_one.trans hp)).2 (by simpa using hp)
  have hline : C = (1 - t) • B + t • P := by
    rw [hBpoint]
    change Complex.equivRealProdLm (K.center + K.scale * g) =
      (1 - t) • Complex.equivRealProdLm (K.center + K.scale * (g * z)) + t • Complex.equivRealProdLm p
    rw [← map_smul, ← map_smul, ← map_add]
    congr 1
    rw [Complex.real_smul, Complex.real_smul, Complex.ofReal_sub, Complex.ofReal_one]
    have ht : (t : ℂ) * g ^ 2 = 1 := by
      have htR : t * Real.goldenRatio ^ 2 = 1 :=
        one_div_mul_cancel (pow_ne_zero 2 Real.goldenRatio_ne_zero)
      dsimp only [g]
      exact_mod_cast htR
    dsimp only [p]
    rw [hgd]
    linear_combination -(t : ℂ) * K.scale * g * z * hg - K.scale * (g - g * z) * ht
  have hscale : ‖q‖ = Real.goldenRatio * short := by
    dsimp only [q, z, g]
    rw [norm_mul, norm_mul, norm_pow, wingUnit_norm, one_pow, mul_one, K.norm_scale,
      Complex.norm_real, Real.norm_eq_abs, abs_of_pos Real.goldenRatio_pos, mul_comm]
  let V := F ∘ penroseVertex true x
  let W₁ := penroseVertex true K.reflected (penroseShortEdgeWing (otherShortSide a).val)
  let W₂ := penroseVertex true L.reflected (penroseShortEdgeWing (otherShortSide b).val)
  let d₁ := attachedHalf hT chart i (otherShortSide a) (kite_pair_other_side hT chart ha)
  let d₂ := attachedHalf hT chart j (otherShortSide b) (kite_pair_other_side hT chart hrev)
  have hgeom₁ := attachedHalf_geometry hT chart i (otherShortSide a) (kite_pair_other_side hT chart ha)
  have hgeom₂ := attachedHalf_geometry hT chart j (otherShortSide b) (kite_pair_other_side hT chart hrev)
  have hTip : penroseChildTip true V = C := by
    change AffineMap.lineMap (F (penroseVertex true x 2)) (F (penroseVertex true x 0)) t = C
    rw [hBmap, hPmap, AffineMap.lineMap_apply_module, ← hline]
  have hlongEnds₁ : penroseLongEndpoints true V false = (K.affine (Real.goldenRatio • W₁), A) := by
    change (F (penroseVertex true x 0), F (penroseVertex true x 1)) = _
    rw [hPmap, hAmap, ← hP₁]
  have hlongEnds₂ : penroseLongEndpoints true V true = (L.affine (Real.goldenRatio • W₂), A') := by
    change (F (penroseVertex true x 0), F (penroseVertex true x 3)) = _
    rw [hPmap, hA'map, ← hP₂]
  have hbend₁ : penroseBend true V false = K.affine W₁ := by
    unfold penroseBend
    rw [hlongEnds₁]
    exact hgeom₁.2.2.1.symm
  have hbend₂ : penroseBend true V true = L.affine W₂ := by
    unfold penroseBend
    rw [hlongEnds₂]
    exact hgeom₂.2.2.1.symm
  have halign₁ : PenroseHalfOnLongEdge chart d₁ (penroseLongEndpoints true V false) ∧
      penroseDartHalfRegion chart d₁.val = penroseChildHalf true V false ∧
      penroseHalfWing chart d₁ = penroseChildTip true V := by
    refine ⟨?_, ?_, ?_⟩
    · rw [hlongEnds₁]
      exact hgeom₁.1
    · rw [penroseChildHalf, hlongEnds₁, hTip, hbend₁]
      exact hgeom₁.2.1
    · rw [hTip]
      exact hgeom₁.2.2.2
  have halign₂ : PenroseHalfOnLongEdge chart d₂ (penroseLongEndpoints true V true) ∧
      penroseDartHalfRegion chart d₂.val = penroseChildHalf true V true ∧
      penroseHalfWing chart d₂ = penroseChildTip true V := by
    refine ⟨?_, ?_, ?_⟩
    · rw [hlongEnds₂]
      exact hgeom₂.1
    · rw [penroseChildHalf, hlongEnds₂, hTip, hbend₂]
      change _ = convexHull ℝ ({L.affine (Real.goldenRatio • W₂),
        K.affine (penroseVertex true K.reflected 2), L.affine W₂} : Set Plane)
      rw [hC]
      exact hgeom₂.2.1
    · rw [hTip]
      exact hgeom₂.2.2.2.trans hC.symm
  have hlong : PenroseLongIncidences hT chart (penroseFinePieceGroup hT chart (.inl i)) true
      (F ∘ penroseVertex true x) := by
    constructor
    · intro side
      cases side
      · exact ⟨_, attachedHalf_group hT chart i _ _, halign₁.1, halign₁.2⟩
      · exact ⟨_, (attachedHalf_group hT chart j _ _).trans
          ((penrose_kites_in_same_group_iff hT chart i j).mpr (Or.inr ⟨a, ha⟩)).symm, halign₂.1, halign₂.2⟩
    · intro d hgroup
      have hrs : i = penroseFinePieceKite hT chart (.inr d) ∨
          penroseKitesPaired hT chart i (penroseFinePieceKite hT chart (.inr d)) := Quotient.exact hgroup.symm
      rcases hrs with h | h
      · rw [paired_half_eq_other hT chart ha d h.symm]
        exact ⟨false, halign₁⟩
      · have hj' := penroseKitesPaired_right_unique hT chart h ⟨a, ha⟩
        rw [paired_half_eq_other hT chart hrev d hj']
        exact ⟨true, halign₂⟩
  have hshort : PenroseShortIncidences hT chart (penroseFinePieceGroup hT chart (.inl i))
      (F ∘ penroseVertex true x) := by
    intro side
    cases side
    · obtain ⟨fineSide, hw⟩ := shortWing_matches_long a
      refine ⟨.inl i, fineSide, rfl, trivial, ?_⟩
      change (T.tile i.val).polygon.edgeSet ℝ (K.index (penroseLongIndex fineSide)) =
        segment ℝ (F (penroseVertex true x 1)) (F (penroseVertex true x 2))
      rw [penroseChart_long_side_eq, hk, ← hw, hAmap, hBmap]
      rfl
    · obtain ⟨fineSide, hv⟩ := shortWing_matches_long b
      refine ⟨.inl j, fineSide, ((penrose_kites_in_same_group_iff hT chart i j).mpr (Or.inr ⟨a, ha⟩)).symm,
        trivial, ?_⟩
      change (T.tile j.val).polygon.edgeSet ℝ (L.index (penroseLongIndex fineSide)) =
        segment ℝ (F (penroseVertex true x 3)) (F (penroseVertex true x 2))
      rw [penroseChart_long_side_eq, hl, ← hv, hA'map, hBmap, ← hB]
      rfl
  have hsubdiv : PenroseKiteSubdivision hT chart (penroseFinePieceGroup hT chart (.inl i)) true V := by
    have hchild₁ : penroseChildKite true V false = (T.tile i.val).region := by
      unfold penroseChildKite
      simp only [if_true, Bool.false_eq_true, if_false, hTip, hbend₁]
      change convexHull ℝ ({F (penroseVertex true x 1), F (penroseVertex true x 2), C} : Set Plane) ∪
        convexHull ℝ ({F (penroseVertex true x 1), K.affine W₁, C} : Set Plane) = _
      rw [hAmap, hBmap, K.region_eq, hk, penroseRegion_eq_shortSide_halves true K.reflected a,
        image_union, penroseHalf_image, penroseHalf_image, penroseVertex_zero]
    have hchild₂ : penroseChildKite true V true = (T.tile j.val).region := by
      have hB' : B = L.affine (penroseVertex true L.reflected v) := hB
      have hC' : C = L.affine (penroseVertex true L.reflected 2) := hC
      unfold penroseChildKite
      simp only [if_true, hTip, hbend₂]
      change convexHull ℝ ({F (penroseVertex true x 3), F (penroseVertex true x 2), C} : Set Plane) ∪
        convexHull ℝ ({F (penroseVertex true x 3), L.affine W₂, C} : Set Plane) = _
      rw [hA'map, hBmap, hB', hC', L.region_eq, hl, penroseRegion_eq_shortSide_halves true L.reflected b,
        image_union, penroseHalf_image, penroseHalf_image, penroseVertex_zero]
    ext R
    constructor
    · rintro ⟨k, hk, hr⟩
      rcases (penrose_kites_in_same_group_iff hT chart i k).mp hk.symm with h | h
      · subst k
        exact ⟨false, hchild₁.trans hr⟩
      · have hkj := penroseKitesPaired_right_unique hT chart h ⟨a, ha⟩
        subst k
        exact ⟨true, hchild₂.trans hr⟩
    · rintro ⟨side, rfl⟩
      cases side
      · exact ⟨i, rfl, hchild₁.symm⟩
      · exact ⟨j, ((penrose_kites_in_same_group_iff hT chart i j).mpr (Or.inr ⟨a, ha⟩)).symm,
          hchild₂.symm⟩
  refine ⟨p, q, hq, x, hscale, ?_, ?_, hlong, hshort, hsubdiv⟩
  swap
  · have hPmark := penroseKite_extendedWing_mark hT chart i (otherShortSide a)
        (kite_pair_other_side hT chart ha)
    change mark (K.affine (Real.goldenRatio • penroseVertex true K.reflected
      (penroseShortEdgeWing (otherShortSide a).val))) = false at hPmark
    rw [hP₁] at hPmark
    intro k
    fin_cases k
    · change (!(mark (F (penroseVertex true x 0)))) = true
      rw [hPmap, hPmark]; rfl
    · change (!(mark (F (penroseVertex true x 1)))) = false
      rw [hAmap, show A = K.affine (penroseVertex true K.reflected 0) from rfl, hmk 0]; rfl
    · change (!(mark (F (penroseVertex true x 2)))) = true
      rw [hBmap]
      have hbmark : mark B = false := by
        change mark (K.affine (penroseVertex true K.reflected w)) = false
        rw [hmk w]
        rcases penroseShortEdgeWing_cases a.val with h | h
        · change w = 1 at h; rw [h]; rfl
        · change w = 3 at h; rw [h]; rfl
      rw [hbmark]; rfl
    · change (!(mark (F (penroseVertex true x 3)))) = false
      rw [hA'map, show A' = L.affine (penroseVertex true L.reflected 0) from rfl, hml 0]; rfl
  rw [pair_group_region_eq_union hT chart i j ⟨a, ha⟩,
    kite_pair_contribution hT chart ha, kite_pair_contribution hT chart hrev]
  change (convexHull ℝ ({A, B, C} : Set Plane) ∪ convexHull ℝ
    ({A, K.affine (Real.goldenRatio • penroseVertex true K.reflected
      (penroseShortEdgeWing (otherShortSide a).val)), C} : Set Plane)) ∪ _ = _
  rw [hP₁, hP₂, ← hB, ← hC]
  change (convexHull ℝ ({A, B, C} : Set Plane) ∪ convexHull ℝ ({A, P, C} : Set Plane)) ∪
    (convexHull ℝ ({A', B, C} : Set Plane) ∪ convexHull ℝ ({A', P, C} : Set Plane)) =
      F '' penroseRegion true x
  rw [penroseRegion_eq_halves, image_union, penroseHalf_image, penroseHalf_image,
    hAmap, hA'map, hBmap, hPmap]
  have assemble (Q : Plane) : convexHull ℝ ({Q, B, C} : Set Plane) ∪
      convexHull ℝ ({Q, P, C} : Set Plane) = convexHull ℝ ({P, Q, B} : Set Plane) := by
    have hswap : ({Q, P, C} : Set Plane) = {Q, C, P} := by
      ext r
      simp only [mem_insert_iff, mem_singleton_iff]
      tauto
    rw [hswap, ← triangle_insert_cycle Q B P]
    simpa only [← hline] using (convexHull_triangle_split B P Q ht₀ ht₁).symm
  rw [assemble, assemble]

theorem penrose_group_region_chart (G : Quotient (penroseKiteGroups hT chart)) :
    ∃ (kite reflected : Bool) (c s : ℂ) (hs : s ≠ 0),
      ‖s‖ = Real.goldenRatio * short ∧
      penroseGroupRegion hT chart G = cartesianSimilarity c s hs '' penroseRegion kite reflected ∧
      (∀ w : Fin 4, (!(mark (cartesianSimilarity c s hs (penroseVertex kite reflected w)))) =
        penroseVertexMark kite w) ∧
      PenroseLongIncidences hT chart G kite (cartesianSimilarity c s hs ∘ penroseVertex kite reflected) ∧
      PenroseShortIncidences hT chart G (cartesianSimilarity c s hs ∘ penroseVertex kite reflected) ∧
      PenroseKiteSubdivision hT chart G kite (cartesianSimilarity c s hs ∘ penroseVertex kite reflected) := by
  obtain ⟨i, hi⟩ := Quotient.exists_rep G
  have hG : penroseFinePieceGroup hT chart (.inl i) = G := hi
  rw [← hG]
  by_cases hpair : ∃ j, penroseKitesPaired hT chart i j
  · obtain ⟨j, hj⟩ := hpair
    obtain ⟨c, s, hs, r, hscale, hreg, hm, hlong, hshort, hsubdiv⟩ := penrose_paired_kite_group_region hT chart i j hj
    exact ⟨true, r, c, s, hs, hscale, hreg, hm, hlong, hshort, hsubdiv⟩
  · push Not at hpair
    let K := chart i.val
    refine ⟨false, K.reflected, K.center, K.scale * (Real.goldenRatio : ℂ),
      mul_ne_zero K.scale_ne goldenRatio_coe_ne, ?_, penrose_single_kite_group_region hT chart i hpair,
      penrose_single_kite_group_marks hT chart i hpair, penrose_single_kite_group_long hT chart i hpair,
      penrose_single_kite_group_short hT chart i hpair, penrose_single_kite_group_subdivision hT chart i hpair⟩
    rw [norm_mul, K.norm_scale, Complex.norm_real, Real.norm_eq_abs,
      abs_of_pos Real.goldenRatio_pos, mul_comm]

end MO407222
end MO407222_PenroseAssembly
section MO407222_PenroseCoarseRegions

open Set OMA.S_mo_407222

namespace MO407222

variable {T : PlaneTiling} {short : ℝ} {mark : Plane → Bool}
variable (chart : ∀ i : T.Cell, PenroseTileChart (T.tile i) short mark)

private def penroseFinePieceCode : PenroseFinePiece chart → T.Cell × Option (Fin 4)
  | .inl i => (i.val, none)
  | .inr d => (d.val.1, some d.val.2.val)

private theorem penroseFinePieceCode_injective : Function.Injective (penroseFinePieceCode chart) := by
  rintro (i | s) (j | t) h
  · exact congrArg Sum.inl (Subtype.ext (congrArg Prod.fst h))
  · have hn : (none : Option (Fin 4)) = some t.val.2.val := congrArg Prod.snd h
    contradiction
  · have hn : some s.val.2.val = (none : Option (Fin 4)) := congrArg Prod.snd h
    contradiction
  · have hc : s.val.1 = t.val.1 := congrArg (fun x : T.Cell × Option (Fin 4) => x.1) h
    have hs : some s.val.2.val = some t.val.2.val := congrArg (fun x : T.Cell × Option (Fin 4) => x.2) h
    exact congrArg Sum.inr (Subtype.ext (Prod.ext hc (Subtype.ext (Option.some.inj hs))))

theorem penroseFinePieceRegion_subset_tile (p : PenroseFinePiece chart) :
    penroseFinePieceRegion chart p ⊆ (T.tile (penroseFinePieceCode chart p).1).region := by
  cases p with
  | inl i => exact Subset.rfl
  | inr s =>
    let K := chart s.val.1
    change K.affine '' penroseHalf false K.reflected (penroseShortEdgeWing s.val.2.val) ⊆
      (T.tile s.val.1).region
    rw [K.region_eq, show K.kite = false from s.property]
    exact image_mono (penroseHalf_subset_region false K.reflected (penroseShortEdgeWing_cases _))

theorem penroseFinePieceRegion_cover : (⋃ p : PenroseFinePiece chart, penroseFinePieceRegion chart p) = univ := by
  refine eq_univ_of_forall fun x => ?_
  have hx : x ∈ ⋃ i : T.Cell, (T.tile i).region := by rw [T.covers]; trivial
  obtain ⟨i, hx⟩ := mem_iUnion.mp hx
  let K := chart i
  cases hk : K.kite
  · rw [K.region_eq, hk, penroseRegion_eq_halves, image_union] at hx
    rcases hx with hx | hx
    · exact mem_iUnion.mpr ⟨.inr ⟨(i, ⟨1, Or.inl rfl⟩), hk⟩, hx⟩
    · exact mem_iUnion.mpr ⟨.inr ⟨(i, ⟨2, Or.inr rfl⟩), hk⟩, hx⟩
  · exact mem_iUnion.mpr ⟨.inl ⟨i, hk⟩, hx⟩

theorem penroseFinePieceRegion_isClosed (p : PenroseFinePiece chart) :
    IsClosed (penroseFinePieceRegion chart p) := by
  cases p with
  | inl i => exact (region_isCompact T i.val).isClosed
  | inr s =>
    let K := chart s.val.1
    let E := K.affine.toContinuousAffineEquiv.toHomeomorph
    change IsClosed (E '' penroseHalf false K.reflected (penroseShortEdgeWing s.val.2.val))
    apply E.isClosedMap
    unfold penroseHalf
    apply Set.Finite.isClosed_convexHull
    simp

private theorem penroseHalf_opposite_disjoint (r : Bool) :
    Disjoint (_root_.interior (penroseHalf false r 1)) (_root_.interior (penroseHalf false r 3)) := by
  have hY := penroseWingY_pos.le
  have lup : IsLinearMap ℝ (fun p : Plane => p.2) := (LinearMap.snd ℝ ℝ ℝ).isLinear
  have hsplit : (penroseHalf false r 1 ⊆ {p : Plane | 0 ≤ p.2} ∧
      penroseHalf false r 3 ⊆ {p : Plane | p.2 ≤ 0}) ∨
      (penroseHalf false r 1 ⊆ {p : Plane | p.2 ≤ 0} ∧
      penroseHalf false r 3 ⊆ {p : Plane | 0 ≤ p.2}) := by
    cases r
    · left
      constructor
      · apply convexHull_min _ (convex_halfSpace_ge lup 0)
        simp [insert_subset_iff, singleton_subset_iff, hY]
      · apply convexHull_min _ (convex_halfSpace_le lup 0)
        simp [insert_subset_iff, singleton_subset_iff, hY]
    · right
      constructor
      · apply convexHull_min _ (convex_halfSpace_le lup 0)
        simp [insert_subset_iff, singleton_subset_iff, hY]
      · apply convexHull_min _ (convex_halfSpace_ge lup 0)
        simp [insert_subset_iff, singleton_subset_iff, hY]
  rw [disjoint_iff_inter_eq_empty, ← not_nonempty_iff_eq_empty]
  intro hne
  have hd : Dense {p : Plane | p.2 ≠ 0} := by
    have h0 : (0 : Plane) ≠ (1, 0) := by intro h; have h' := congrArg Prod.fst h; norm_num at h'
    simpa [segmentLine_apply] using dense_off_segmentLine h0
  obtain ⟨p, hpy, hp⟩ := hd.exists_mem_open (isOpen_interior.inter isOpen_interior) hne
  apply hpy
  rcases hsplit with ⟨h₁, h₂⟩ | ⟨h₁, h₂⟩
  · exact le_antisymm (h₂ (interior_subset hp.2)) (h₁ (interior_subset hp.1))
  · exact le_antisymm (h₁ (interior_subset hp.1)) (h₂ (interior_subset hp.2))

private theorem penroseDartHalves_disjoint {i : T.Cell} {a b : {a : Fin 4 // a = 1 ∨ a = 2}}
    (hne : a ≠ b) : Disjoint (_root_.interior (penroseDartHalfRegion chart (i, a)))
      (_root_.interior (penroseDartHalfRegion chart (i, b))) := by
  let F := (chart i).affine.toContinuousAffineEquiv.toHomeomorph
  change Disjoint (_root_.interior (F '' penroseHalf false _ (penroseShortEdgeWing a.val)))
    (_root_.interior (F '' penroseHalf false _ (penroseShortEdgeWing b.val)))
  rw [← F.image_interior, ← F.image_interior, disjoint_image_iff F.injective]
  have hcases : (a.val = 1 ∧ b.val = 2) ∨ (a.val = 2 ∧ b.val = 1) := by
    rcases a.property with ha | ha <;> rcases b.property with hb | hb
    · exact (hne (Subtype.ext (ha.trans hb.symm))).elim
    · exact Or.inl ⟨ha, hb⟩
    · exact Or.inr ⟨ha, hb⟩
    · exact (hne (Subtype.ext (ha.trans hb.symm))).elim
  rcases hcases with ⟨ha, hb⟩ | ⟨ha, hb⟩ <;> rw [ha, hb]
  · exact penroseHalf_opposite_disjoint _
  · exact (penroseHalf_opposite_disjoint _).symm

theorem penroseFinePiece_eq_of_mem_interiors {p q : PenroseFinePiece chart} {x : Plane}
    (hp : x ∈ _root_.interior (penroseFinePieceRegion chart p))
    (hq : x ∈ _root_.interior (penroseFinePieceRegion chart q)) : p = q := by
  have hc := tile_eq_of_mem_interior_mem (interior_mono (penroseFinePieceRegion_subset_tile chart p) hp)
    (penroseFinePieceRegion_subset_tile chart q (interior_subset hq))
  cases p with
  | inl i =>
    cases q with
    | inl j => exact congrArg Sum.inl (Subtype.ext hc)
    | inr d =>
      change i.val = d.val.1 at hc
      have h := i.property
      rw [hc, d.property] at h
      contradiction
  | inr d =>
    cases q with
    | inl i =>
      change d.val.1 = i.val at hc
      have h := d.property
      rw [hc, i.property] at h
      contradiction
    | inr e =>
      obtain ⟨⟨i, a⟩, hi⟩ := d
      obtain ⟨⟨j, b⟩, hj⟩ := e
      change i = j at hc
      subst j
      by_cases h : a = b
      · subst b
        rfl
      · exact (disjoint_left.mp (penroseDartHalves_disjoint chart h) hp hq).elim

theorem penrose_cell_countable (T : PlaneTiling) : Countable T.Cell := by
  rw [← Set.countable_univ_iff]
  apply (Set.countable_iUnion (fun r : ℕ => (T.finiteWindows r).countable)).mono
  intro i _
  obtain ⟨x, hx⟩ := tile_region_nonempty (T.tile i)
  obtain ⟨r, hr⟩ := exists_nat_ge (dist x 0)
  exact mem_iUnion.mpr ⟨r, ⟨x, hx, (mem_windowBox_dist x r).2 hr⟩⟩

variable (hT : T.edgeToEdge)

theorem penroseGroupRegion_cover :
    (⋃ g : Quotient (penroseKiteGroups hT chart), penroseGroupRegion hT chart g) = univ := by
  refine eq_univ_of_forall fun x => ?_
  have hx : x ∈ ⋃ p : PenroseFinePiece chart, penroseFinePieceRegion chart p := by
    rw [penroseFinePieceRegion_cover]; trivial
  obtain ⟨p, hp⟩ := mem_iUnion.mp hx
  exact mem_iUnion.mpr ⟨_, mem_iUnion.mpr ⟨⟨p, rfl⟩, hp⟩⟩

theorem penroseGroupRegion_disjointInteriors : Pairwise fun g k : Quotient (penroseKiteGroups hT chart) =>
    Disjoint (_root_.interior (penroseGroupRegion hT chart g))
      (_root_.interior (penroseGroupRegion hT chart k)) := by
  let _ : Countable T.Cell := penrose_cell_countable T
  let _ : Countable (PenroseFinePiece chart) := (penroseFinePieceCode_injective chart).countable
  have hd : Dense (⋂ p : PenroseFinePiece chart, (frontier (penroseFinePieceRegion chart p))ᶜ) := by
    apply dense_iInter_of_isOpen (fun _ => isClosed_frontier.isOpen_compl)
    intro p
    rw [dense_iff_closure_eq, closure_compl, interior_frontier (penroseFinePieceRegion_isClosed chart p), compl_empty]
  intro g k hgk
  rw [disjoint_iff_inter_eq_empty, ← not_nonempty_iff_eq_empty]
  intro hne
  obtain ⟨x, hxf, hx⟩ := hd.exists_mem_open (isOpen_interior.inter isOpen_interior) hne
  have hxm := interior_subset hx.1
  have hxn := interior_subset hx.2
  obtain ⟨⟨p, hp⟩, hxp⟩ := mem_iUnion.mp hxm
  obtain ⟨⟨q, hq⟩, hxq⟩ := mem_iUnion.mp hxn
  have he := penroseFinePiece_eq_of_mem_interiors chart
    (mem_interior_of_mem_of_not_frontier hxp ((mem_iInter.mp hxf) p))
    (mem_interior_of_mem_of_not_frontier hxq ((mem_iInter.mp hxf) q))
  change p = q at he
  rw [he] at hp
  exact hgk (hp.symm.trans hq)

theorem penroseGroupRegion_finiteWindows (r : ℕ) :
    {g : Quotient (penroseKiteGroups hT chart) | (penroseGroupRegion hT chart g ∩ windowBox r).Nonempty}.Finite := by
  have h : {p : PenroseFinePiece chart | (penroseFinePieceRegion chart p ∩ windowBox r).Nonempty}.Finite := by
    apply ((T.finiteWindows r).prod (Set.finite_univ (α := Option (Fin 4)))).preimage
      (penroseFinePieceCode_injective chart).injOn |>.subset
    rintro p ⟨x, hx, hxw⟩
    exact ⟨⟨x, penroseFinePieceRegion_subset_tile chart p hx, hxw⟩, mem_univ _⟩
  apply (h.image (penroseFinePieceGroup hT chart)).subset
  rintro g ⟨x, hx, hxw⟩
  obtain ⟨⟨p, hp⟩, hxp⟩ := mem_iUnion.mp hx
  exact ⟨p, ⟨x, hxp, hxw⟩, hp⟩

end MO407222
end MO407222_PenroseCoarseRegions
section MO407222_PenroseCoarseTiling

open Set OMA.S_mo_407222

namespace MO407222

private theorem affine_triple_not_collinear (F : Plane ≃ᵃ[ℝ] Plane) {p q r : Plane}
    (h : ¬ Collinear ℝ ({p, q, r} : Set Plane)) : ¬ Collinear ℝ ({F p, F q, F r} : Set Plane) := by
  rw [← affineIndependent_iff_not_collinear_set]
  have hp : ![F p, F q, F r] = F ∘ ![p, q, r] := by
    funext j
    fin_cases j <;> rfl
  rw [hp]
  exact F.affineIndependent_iff.mpr (affineIndependent_iff_not_collinear_set.mpr h)

noncomputable def penroseTileIn (kite reflected : Bool) (F : Plane ≃ᵃ[ℝ] Plane) : Tile where
  sideCount := 4
  atLeastThree := by decide
  polygon := ⟨F ∘ penroseVertex kite reflected⟩
  distinctCorners := F.injective.comp (penroseVertex_injective kite reflected)
  genuineCorners := by
    intro i
    exact affine_triple_not_collinear F (penroseVertex_genuineCorners kite reflected i)
  region := F '' penroseRegion kite reflected
  closedDisk := by
    let H := F.toContinuousAffineEquiv.toHomeomorph
    obtain ⟨D⟩ := penroseRegion_closedDisk kite reflected
    exact ⟨(H.image _).symm.trans D⟩
  regularRegion := by
    let H := F.toContinuousAffineEquiv.toHomeomorph
    change closure (_root_.interior (H '' penroseRegion kite reflected)) = _
    rw [← H.image_interior, ← H.image_closure, penroseRegion_regularClosed]
    rfl
  boundaryEq := by
    let H := F.toContinuousAffineEquiv.toHomeomorph
    change frontier (H '' penroseRegion kite reflected) = _
    rw [← H.image_frontier, penroseRegion_boundary, Polygon.boundary, Polygon.boundary, image_iUnion]
    apply iUnion_congr
    intro i
    rw [Polygon.edgeSet, Polygon.edgeSet, affineSegment_eq_segment, affineSegment_eq_segment]
    change F.toAffineMap '' segment ℝ (penroseVertex kite reflected i)
      (penroseVertex kite reflected (finRotate 4 i)) = _
    rw [image_segment]
    rfl

theorem planeDistSq_similarity (c s : ℂ) (hs : s ≠ 0) (a b : Plane) :
    planeDistSq (cartesianSimilarity c s hs a) (cartesianSimilarity c s hs b) = ‖s‖ ^ 2 * planeDistSq a b := by
  rw [← normSq_cartesian_sub, ← normSq_cartesian_sub]
  simp only [cartesianSimilarity_apply, Equiv.symm_apply_apply]
  rw [show c + s * Complex.equivRealProd.symm a - (c + s * Complex.equivRealProd.symm b) =
      s * (Complex.equivRealProd.symm a - Complex.equivRealProd.symm b) by ring,
    map_mul, Complex.normSq_eq_norm_sq s]

private theorem penrose_edge_distSq (k r : Bool) (i : Fin 4) :
    planeDistSq (penroseVertex k r i) (penroseVertex k r (i + 1)) = penroseEdgeLength i ^ 2 := by
  rw [show ∀ a b : Plane, planeDistSq a b = planeDistSq b a from fun a b => by unfold planeDistSq; ring,
    ← normSq_cartesian_sub, penroseEdge_vector, map_mul, map_pow, penroseRotation_normSq, one_pow, mul_one,
    Complex.normSq_ofReal]
  rw [pow_two]

theorem penroseTileIn_marked (kite reflected : Bool) (c s : ℂ) (hs : s ≠ 0) (mark : Plane → Bool)
    (hm : ∀ i : Fin 4, mark (cartesianSimilarity c s hs (penroseVertex kite reflected i)) =
      penroseVertexMark kite i) :
    IsMarkedPenroseTile (penroseTileIn kite reflected (cartesianSimilarity c s hs)) ‖s‖ mark := by
  let F := cartesianSimilarity c s hs
  let V := penroseVertex kite reflected
  have hedge (i : Fin 4) : planeDistSq (F (V i)) (F (V (i + 1))) = (penroseEdgeLength i * ‖s‖) ^ 2 := by
    rw [planeDistSq_similarity, penrose_edge_distSq, mul_pow, mul_comm]
  have hdiag : planeDistSq (F (V 0)) (F (V 2)) =
      (if kite then Real.goldenRatio * ‖s‖ else ‖s‖) ^ 2 := by
    rw [planeDistSq_similarity]
    have haxis : planeDistSq (V 0) (V 2) = penroseAxis kite ^ 2 := by
      simp [V, planeDistSq]
    rw [haxis]
    cases kite <;> simp [penroseAxis, mul_pow, mul_comm]
  refine ⟨rfl, (0 : Fin 4), kite, ?_⟩
  change planeDistSq (F (V 0)) (F (V 1)) = (Real.goldenRatio * ‖s‖)^2 ∧
    planeDistSq (F (V 1)) (F (V 2)) = ‖s‖^2 ∧ planeDistSq (F (V 2)) (F (V 3)) = ‖s‖^2 ∧
    planeDistSq (F (V 3)) (F (V 0)) = (Real.goldenRatio * ‖s‖)^2 ∧
    planeDistSq (F (V 0)) (F (V 2)) = (if kite then Real.goldenRatio * ‖s‖ else ‖s‖)^2 ∧
    mark (F (V 0)) = kite ∧ mark (F (V 1)) = !kite ∧ mark (F (V 2)) = kite ∧ mark (F (V 3)) = !kite
  exact ⟨by simpa [penroseEdgeLength] using hedge 0, by simpa [penroseEdgeLength] using hedge 1,
    by simpa [penroseEdgeLength] using hedge 2, by simpa [penroseEdgeLength] using hedge 3,
    hdiag, hm 0, hm 1, hm 2, hm 3⟩

variable {T : PlaneTiling} {short : ℝ} {mark : Plane → Bool}
variable (hT : T.edgeToEdge) (chart : ∀ i : T.Cell, PenroseTileChart (T.tile i) short mark)

structure PenroseGroupChart (G : Quotient (penroseKiteGroups hT chart)) where
  kite : Bool
  reflected : Bool
  center : ℂ
  scale : ℂ
  scale_ne : scale ≠ 0
  norm_scale : ‖scale‖ = Real.goldenRatio * short
  region_eq : penroseGroupRegion hT chart G =
    cartesianSimilarity center scale scale_ne '' penroseRegion kite reflected
  marks : ∀ w : Fin 4, (!(mark (cartesianSimilarity center scale scale_ne (penroseVertex kite reflected w)))) =
    penroseVertexMark kite w
  longIncidences : PenroseLongIncidences hT chart G kite
    (cartesianSimilarity center scale scale_ne ∘ penroseVertex kite reflected)
  shortIncidences : PenroseShortIncidences hT chart G
    (cartesianSimilarity center scale scale_ne ∘ penroseVertex kite reflected)
  kiteSubdivision : PenroseKiteSubdivision hT chart G kite
    (cartesianSimilarity center scale scale_ne ∘ penroseVertex kite reflected)

theorem PenroseGroupChart.nonempty (G : Quotient (penroseKiteGroups hT chart)) :
    Nonempty (PenroseGroupChart hT chart G) := by
  obtain ⟨k, r, c, s, hs, hn, he, hm, hlong, hshort, hsubdiv⟩ := penrose_group_region_chart hT chart G
  exact ⟨⟨k, r, c, s, hs, hn, he, hm, hlong, hshort, hsubdiv⟩⟩

noncomputable def penroseCoarseTiling
    (C : ∀ G : Quotient (penroseKiteGroups hT chart), PenroseGroupChart hT chart G) : PlaneTiling where
  Cell := Quotient (penroseKiteGroups hT chart)
  tile G := penroseTileIn (C G).kite (C G).reflected (cartesianSimilarity (C G).center (C G).scale (C G).scale_ne)
  disjointInteriors := by
    intro G H hne
    change Disjoint (_root_.interior (cartesianSimilarity (C G).center (C G).scale (C G).scale_ne ''
      penroseRegion (C G).kite (C G).reflected)) (_root_.interior
      (cartesianSimilarity (C H).center (C H).scale (C H).scale_ne '' penroseRegion (C H).kite (C H).reflected))
    rw [← (C G).region_eq, ← (C H).region_eq]
    exact penroseGroupRegion_disjointInteriors chart hT hne
  covers := by
    simpa only [penroseTileIn, ← (C _).region_eq] using penroseGroupRegion_cover chart hT
  finiteWindows r := by
    simpa only [penroseTileIn, ← (C _).region_eq] using penroseGroupRegion_finiteWindows chart hT r

theorem penroseCoarseTiling_marked
    (C : ∀ G : Quotient (penroseKiteGroups hT chart), PenroseGroupChart hT chart G)
    (G : (penroseCoarseTiling hT chart C).Cell) :
    IsMarkedPenroseTile ((penroseCoarseTiling hT chart C).tile G) (Real.goldenRatio * short) (fun p => !mark p) := by
  rw [← (C G).norm_scale]
  exact penroseTileIn_marked (C G).kite (C G).reflected (C G).center (C G).scale (C G).scale_ne
     (fun p => !mark p) (C G).marks

theorem penroseTileIn_long_segment (kite reflected : Bool) (F : Plane ≃ᵃ[ℝ] Plane) (side : Bool) :
    let ends := penroseLongEndpoints kite (F ∘ penroseVertex kite reflected) side
    (penroseTileIn kite reflected F).polygon.edgeSet ℝ (show Fin 4 from if side then 3 else 0) =
      segment ℝ ends.1 ends.2 := by
  dsimp only
  unfold Polygon.edgeSet
  rw [affineSegment_eq_segment]
  cases kite <;> cases side <;> first | rfl | exact segment_symm ℝ _ _

private def otherHalf (d : PenroseHalfIndex chart) : PenroseHalfIndex chart :=
  ⟨(d.val.1, otherShortSide d.val.2), d.property⟩

theorem penroseCoarseTiling_region
    (C : ∀ G : Quotient (penroseKiteGroups hT chart), PenroseGroupChart hT chart G)
    (G : (penroseCoarseTiling hT chart C).Cell) :
    ((penroseCoarseTiling hT chart C).tile G).region = penroseGroupRegion hT chart G := (C G).region_eq.symm

private theorem penrose_group_contains_both_halves (d : PenroseHalfIndex chart)
    {G : Quotient (penroseKiteGroups hT chart)}
    (hd : penroseFinePieceGroup hT chart (.inr d) = G)
    (he : penroseFinePieceGroup hT chart (.inr (otherHalf chart d)) = G) :
    (T.tile d.val.1).region ⊆ penroseGroupRegion hT chart G := by
  let D := chart d.val.1
  have hk : D.kite = false := d.property
  rw [D.region_eq, hk, penroseRegion_eq_shortSide_halves false D.reflected d.val.2, image_union]
  exact union_subset (subset_iUnion (fun p : {p : PenroseFinePiece chart // penroseFinePieceGroup hT chart p = G} =>
    penroseFinePieceRegion chart p.val) ⟨.inr d, hd⟩)
    (subset_iUnion (fun p : {p : PenroseFinePiece chart // penroseFinePieceGroup hT chart p = G} =>
      penroseFinePieceRegion chart p.val) ⟨.inr (otherHalf chart d), he⟩)

private theorem penrose_same_axis_same_long (d : PenroseHalfIndex chart) (e f : Plane × Plane)
    (hd : PenroseHalfOnLongEdge chart d e) (hf : PenroseHalfOnLongEdge chart (otherHalf chart d) f) : e = f := by
  have hp : e.1 = f.1 := hd.1.symm.trans hf.1
  have hq : AffineMap.lineMap e.1 e.2 (1 / Real.goldenRatio ^ 2 : ℝ) =
      AffineMap.lineMap f.1 f.2 (1 / Real.goldenRatio ^ 2 : ℝ) := hd.2.symm.trans hf.2
  rw [hp, AffineMap.lineMap_apply_module, AffineMap.lineMap_apply_module, add_right_inj] at hq
  have ht : (1 / Real.goldenRatio ^ 2 : ℝ) ≠ 0 := one_div_ne_zero (pow_ne_zero 2 Real.goldenRatio_ne_zero)
  exact Prod.ext hp (smul_right_injective Plane ht hq)

theorem penroseCoarseTiling_long_matched
    (C : ∀ G : Quotient (penroseKiteGroups hT chart), PenroseGroupChart hT chart G)
    (G : (penroseCoarseTiling hT chart C).Cell) (side : Bool) :
    ∃ (H : (penroseCoarseTiling hT chart C).Cell) (side' : Bool), H ≠ G ∧
      ((penroseCoarseTiling hT chart C).tile G).polygon.edgeSet ℝ (show Fin 4 from if side then 3 else 0) =
      ((penroseCoarseTiling hT chart C).tile H).polygon.edgeSet ℝ (show Fin 4 from if side' then 3 else 0) := by
  let KG := C G
  let FG := cartesianSimilarity KG.center KG.scale KG.scale_ne
  let e := penroseLongEndpoints KG.kite (FG ∘ penroseVertex KG.kite KG.reflected) side
  obtain ⟨d, hd, hde, _⟩ := KG.longIncidences.1 side
  let other := otherHalf chart d
  let H := penroseFinePieceGroup hT chart (.inr other)
  let KH := C H
  let FH := cartesianSimilarity KH.center KH.scale KH.scale_ne
  obtain ⟨side', hdf, _⟩ := KH.longIncidences.2 other rfl
  let f := penroseLongEndpoints KH.kite (FH ∘ penroseVertex KH.kite KH.reflected) side'
  have hef : e = f := penrose_same_axis_same_long chart d e f hde hdf
  have hGedge : ((penroseCoarseTiling hT chart C).tile G).polygon.edgeSet ℝ
      (show Fin 4 from if side then 3 else 0) = segment ℝ e.1 e.2 :=
    penroseTileIn_long_segment KG.kite KG.reflected FG side
  have hHedge : ((penroseCoarseTiling hT chart C).tile H).polygon.edgeSet ℝ
      (show Fin 4 from if side' then 3 else 0) = segment ℝ f.1 f.2 :=
    penroseTileIn_long_segment KH.kite KH.reflected FH side'
  refine ⟨H, side', ?_, hGedge.trans ((congrArg (fun u : Plane × Plane => segment ℝ u.1 u.2) hef).trans hHedge.symm)⟩
  intro hHG
  have hone : (1 / Real.goldenRatio ^ 2 : ℝ) ∈ Icc 0 1 := by
    have h₂ : 1 < Real.goldenRatio ^ 2 := by linarith [Real.goldenRatio_sq, Real.one_lt_goldenRatio]
    have ht : 0 < Real.goldenRatio ^ 2 := zero_lt_one.trans h₂
    exact ⟨(one_div_pos.mpr ht).le, (div_le_iff₀ ht).mpr (by simpa using h₂.le)⟩
  let D := chart d.val.1
  let x := AffineMap.lineMap (D.affine (penroseVertex false D.reflected 0))
    (D.affine (penroseVertex false D.reflected 2)) (1 / 2 : ℝ)
  have hx : x ∈ segment ℝ e.1 e.2 := by
    have h₀ : D.affine (penroseVertex false D.reflected 0) ∈ segment ℝ e.1 e.2 :=
      hde.1.symm ▸ left_mem_segment ℝ _ _
    have h₂ : D.affine (penroseVertex false D.reflected 2) ∈ segment ℝ e.1 e.2 :=
      hde.2.symm ▸ lineMap_mem_segment ℝ _ _ hone
    exact (convex_segment e.1 e.2).segment_subset h₀ h₂
      (lineMap_mem_segment ℝ _ _ (by norm_num : (1 / 2 : ℝ) ∈ Icc 0 1))
  have hxi : x ∈ _root_.interior (T.tile d.val.1).region := by
    let E := D.affine.toContinuousAffineEquiv.toHomeomorph
    rw [D.region_eq, show D.kite = false from d.property]
    change x ∈ _root_.interior (E '' penroseRegion false D.reflected)
    rw [← E.image_interior]
    refine ⟨_, penroseDart_midAxis_interior D.reflected, ?_⟩
    exact D.affine.toAffineMap.apply_lineMap _ _ _
  have hsub := penrose_group_contains_both_halves hT chart d hd hHG
  have hGx : x ∈ _root_.interior ((penroseCoarseTiling hT chart C).tile G).region := by
    rw [penroseCoarseTiling_region]
    exact interior_mono hsub hxi
  have hfront : x ∈ frontier ((penroseCoarseTiling hT chart C).tile G).region := by
    rw [((penroseCoarseTiling hT chart C).tile G).boundaryEq, Polygon.boundary]
    apply mem_iUnion.mpr
    exact ⟨(show Fin 4 from if side then 3 else 0), hGedge.symm ▸ hx⟩
  exact disjoint_left.mp (frontier_disjoint_interior _) hfront hGx

private theorem penrose_half_not_collinear (kite reflected : Bool) (side : Bool) :
    ¬ Collinear ℝ ({penroseVertex kite reflected 0, penroseVertex kite reflected (penroseSideWing side),
      penroseVertex kite reflected 2} : Set Plane) := by
  cases side
  · exact penroseVertex_genuineCorners kite reflected 0
  · have h := penroseVertex_genuineCorners kite reflected 2
    convert h using 2
    ext z
    simp only [mem_insert_iff, mem_singleton_iff]
    change (z = penroseVertex kite reflected 0 ∨ z = penroseVertex kite reflected 3 ∨ z = penroseVertex kite reflected 2) ↔
      (z = penroseVertex kite reflected 2 ∨ z = penroseVertex kite reflected 3 ∨ z = penroseVertex kite reflected 0)
    tauto

private theorem penroseFinePiece_long_triangle (p : PenroseFinePiece chart) (side : Bool)
    (h : PenroseFinePieceLongSide chart p side) :
    let K := chart (penroseFinePieceParent chart p)
    let a := K.affine (penroseVertex K.kite K.reflected 0)
    let b := K.affine (penroseVertex K.kite K.reflected (penroseSideWing side))
    let z := K.affine (penroseVertex K.kite K.reflected 2)
    ¬ Collinear ℝ ({a, b, z} : Set Plane) ∧
      convexHull ℝ ({a, b, z} : Set Plane) ⊆ penroseFinePieceRegion chart p := by
  let K := chart (penroseFinePieceParent chart p)
  refine ⟨affine_triple_not_collinear K.affine (penrose_half_not_collinear K.kite K.reflected side), ?_⟩
  change convexHull ℝ ({K.affine (penroseVertex K.kite K.reflected 0),
    K.affine (penroseVertex K.kite K.reflected (penroseSideWing side)),
    K.affine (penroseVertex K.kite K.reflected 2)} : Set Plane) ⊆ _
  rw [← penroseHalf_image]
  cases p with
  | inl i =>
    change K.affine '' penroseHalf K.kite K.reflected (penroseSideWing side) ⊆ (T.tile i.val).region
    rw [show (T.tile i.val).region = K.affine '' penroseRegion K.kite K.reflected from K.region_eq]
    exact image_mono (penroseHalf_subset_region _ _ (by cases side <;> first | exact Or.inl rfl | exact Or.inr rfl))
  | inr d =>
    change K.affine '' penroseHalf K.kite K.reflected (penroseSideWing side) ⊆
      K.affine '' penroseHalf false K.reflected (penroseShortEdgeWing d.val.2.val)
    have hd : K.kite = false := d.property
    change penroseShortEdgeWing d.val.2.val = penroseSideWing side at h
    rw [hd, h]

private theorem longSide_has_finePiece (i : T.Cell) (side : Bool) :
    ∃ p : PenroseFinePiece chart, penroseFinePieceParent chart p = i ∧ PenroseFinePieceLongSide chart p side := by
  cases hk : (chart i).kite
  · let a : {a : Fin 4 // a = 1 ∨ a = 2} := if side then ⟨2, Or.inr rfl⟩ else ⟨1, Or.inl rfl⟩
    refine ⟨.inr ⟨(i, a), hk⟩, rfl, ?_⟩
    cases side <;> rfl
  · exact ⟨.inl ⟨i, hk⟩, rfl, trivial⟩

private theorem penroseFinePieceRegion_subset_group (p : PenroseFinePiece chart) :
    penroseFinePieceRegion chart p ⊆ penroseGroupRegion hT chart (penroseFinePieceGroup hT chart p) :=
  subset_iUnion (fun x : {x : PenroseFinePiece chart //
    penroseFinePieceGroup hT chart x = penroseFinePieceGroup hT chart p} => penroseFinePieceRegion chart x.val) ⟨p, rfl⟩

def penroseShortIndex (side : Bool) : Fin 4 := if side then 2 else 1

theorem penroseTileIn_short_segment (kite reflected : Bool) (F : Plane ≃ᵃ[ℝ] Plane) (side : Bool) :
    (penroseTileIn kite reflected F).polygon.edgeSet ℝ (penroseShortIndex side) =
      segment ℝ (F (penroseVertex kite reflected (penroseSideWing side))) (F (penroseVertex kite reflected 2)) := by
  unfold Polygon.edgeSet
  rw [affineSegment_eq_segment]
  cases side
  · rfl
  · exact segment_symm ℝ _ _

private theorem coarse_short_incidence {C : ∀ G : Quotient (penroseKiteGroups hT chart), PenroseGroupChart hT chart G}
    (G : (penroseCoarseTiling hT chart C).Cell) (side : Bool) :
    ∃ p : PenroseFinePiece chart, ∃ fineSide : Bool, penroseFinePieceGroup hT chart p = G ∧
      PenroseFinePieceLongSide chart p fineSide ∧
      (T.tile (penroseFinePieceParent chart p)).polygon.edgeSet ℝ
      ((chart (penroseFinePieceParent chart p)).index (penroseLongIndex fineSide)) =
        ((penroseCoarseTiling hT chart C).tile G).polygon.edgeSet ℝ (penroseShortIndex side) := by
  obtain ⟨p, n, hp, hs, he⟩ := (C G).shortIncidences side
  rw [show ((penroseCoarseTiling hT chart C).tile G).polygon.edgeSet ℝ (penroseShortIndex side) = _ from
    penroseTileIn_short_segment _ _ _ _]
  exact ⟨p, n, hp, hs, he⟩

theorem penroseCoarseTiling_short_neighbor_frontier
    (C : ∀ G : Quotient (penroseKiteGroups hT chart), PenroseGroupChart hT chart G)
    (G : (penroseCoarseTiling hT chart C).Cell) (side : Bool) :
    ∃ H : (penroseCoarseTiling hT chart C).Cell, H ≠ G ∧
      ((penroseCoarseTiling hT chart C).tile G).polygon.edgeSet ℝ (penroseShortIndex side) ⊆
        frontier ((penroseCoarseTiling hT chart C).tile H).region := by
  obtain ⟨p, n, hp, hps, he⟩ := coarse_short_incidence hT chart (C := C) G side
  let i := penroseFinePieceParent chart p
  let K := chart i
  let a := penroseLongIndex n
  obtain ⟨j, b', hj, he'⟩ := hT i (K.index a)
  let L := chart j
  let b := L.index.symm b'
  have heb : (T.tile i).polygon.edgeSet ℝ (K.index a) = (T.tile j).polygon.edgeSet ℝ (L.index b) := by
    simpa [b] using he'
  have hseg := heb
  rw [K.edge_eq, L.edge_eq] at hseg
  have hlen := penroseChart_edge_length_eq K.kite K.reflected L.kite L.reflected a b
    K.center K.scale L.center L.scale K.scale_ne L.scale_ne (K.norm_scale.trans L.norm_scale.symm) hseg
  have hlong : ∃ n' : Bool, b = penroseLongIndex n' := by
    have hl : penroseEdgeLength a = Real.goldenRatio := by cases n <;> rfl
    rw [hl] at hlen
    by_contra hh
    have hcase : ∀ z : Fin 4, (¬ ∃ s : Bool, z = penroseLongIndex s) → z = 1 ∨ z = 2 := by decide
    have h := (penroseEdgeLength_eq_one_iff b).mpr (hcase b hh)
    exact Real.one_lt_goldenRatio.ne' (hlen.trans h)
  obtain ⟨n', hb⟩ := hlong
  obtain ⟨q, hqj, hqs⟩ := longSide_has_finePiece chart j n'
  let H : (penroseCoarseTiling hT chart C).Cell := penroseFinePieceGroup hT chart q
  have hqparent : penroseFinePieceParent chart q ≠ penroseFinePieceParent chart p := by rwa [hqj]
  let a₀ := K.affine (penroseVertex K.kite K.reflected 0)
  let a₁ := K.affine (penroseVertex K.kite K.reflected (penroseSideWing n))
  let a₂ := K.affine (penroseVertex K.kite K.reflected 2)
  let b₀ := L.affine (penroseVertex L.kite L.reflected 0)
  let b₁ := L.affine (penroseVertex L.kite L.reflected (penroseSideWing n'))
  let b₂ := L.affine (penroseVertex L.kite L.reflected 2)
  have hE : ((penroseCoarseTiling hT chart C).tile G).polygon.edgeSet ℝ (penroseShortIndex side) =
      segment ℝ a₀ a₁ := he.symm.trans (penroseChart_long_side_eq K n)
  have hsame : segment ℝ a₀ a₁ = segment ℝ b₀ b₁ := by
    rw [hb, penroseChart_long_side_eq, penroseChart_long_side_eq] at heb
    exact heb
  have hane : a₀ ≠ a₁ := K.affine.injective.ne ((penroseVertex_injective K.kite K.reflected).ne (by cases n <;> decide))
  have hbne : b₀ ≠ b₁ := L.affine.injective.ne ((penroseVertex_injective L.kite L.reflected).ne (by cases n' <;> decide))
  obtain ⟨hna, hA⟩ := penroseFinePiece_long_triangle chart p n hps
  have hBdata : ¬ Collinear ℝ ({b₀, b₁, b₂} : Set Plane) ∧
      convexHull ℝ ({b₀, b₁, b₂} : Set Plane) ⊆ penroseFinePieceRegion chart q := by
    have h := penroseFinePiece_long_triangle chart q n' hqs
    dsimp only at h
    rwa [hqj] at h
  have hBdata' : ¬ Collinear ℝ ({a₀, a₁, b₂} : Set Plane) ∧
      convexHull ℝ ({a₀, a₁, b₂} : Set Plane) ⊆ penroseFinePieceRegion chart q := by
    rcases segment_endpoints hane hbne hsame with ⟨ha, hb⟩ | ⟨ha, hb⟩
    · rwa [ha, hb] at hBdata
    · rwa [ha, hb, insert_comm a₁ a₀] at hBdata
  obtain ⟨hnb, hB⟩ := hBdata'
  have hdisj : Disjoint (_root_.interior (penroseFinePieceRegion chart p))
      (_root_.interior (penroseFinePieceRegion chart q)) := by
    apply disjoint_left.mpr
    intro x hx hy
    exact hqparent (congrArg (penroseFinePieceParent chart) (penroseFinePiece_eq_of_mem_interiors chart hx hy)).symm
  have hsubsetp : penroseFinePieceRegion chart p ⊆ penroseGroupRegion hT chart G := by
    rw [← hp]
    exact penroseFinePieceRegion_subset_group hT chart p
  have hsubsetq : penroseFinePieceRegion chart q ⊆ penroseGroupRegion hT chart H :=
    penroseFinePieceRegion_subset_group hT chart q
  let m := AffineMap.lineMap a₀ a₁ (1 / 2 : ℝ)
  have hne : H ≠ G := by
    intro hHG
    have hm := two_regions_interior_union_along_edge hane hna hnb hA hB hdisj
      (by norm_num : (1 / 2 : ℝ) ∈ Ioo 0 1)
    rw [hHG] at hsubsetq
    have hin := interior_mono (union_subset hsubsetp hsubsetq) hm
    have hedge : m ∈ frontier ((penroseCoarseTiling hT chart C).tile G).region := by
      rw [((penroseCoarseTiling hT chart C).tile G).boundaryEq, Polygon.boundary]
      exact mem_iUnion.mpr ⟨penroseShortIndex side, hE.symm ▸ lineMap_mem_segment ℝ _ _ (by norm_num)⟩
    exact disjoint_left.mp (frontier_disjoint_interior _) hedge (penroseCoarseTiling_region hT chart C G ▸ hin)
  refine ⟨H, hne, ?_⟩
  intro x hx
  have hxG : x ∈ ((penroseCoarseTiling hT chart C).tile G).region := by
    apply frontier_subset_closure.trans_eq ((region_isCompact _ G).isClosed.closure_eq)
    rw [((penroseCoarseTiling hT chart C).tile G).boundaryEq, Polygon.boundary]
    exact mem_iUnion.mpr ⟨penroseShortIndex side, hx⟩
  have hxH : x ∈ ((penroseCoarseTiling hT chart C).tile H).region := by
    rw [penroseCoarseTiling_region]
    apply hsubsetq
    apply hB
    have hxseg : x ∈ segment ℝ a₀ a₁ := hE ▸ hx
    exact segment_subset_convexHull (by simp) (by simp) hxseg
  rw [← closure_sdiff_interior, (region_isCompact (penroseCoarseTiling hT chart C) H).isClosed.closure_eq]
  exact ⟨hxH, fun hi => hne (tile_eq_of_mem_interior_mem hi hxG)⟩

private theorem collinear_supporting_line (a b : Plane) :
    Collinear ℝ (affineSpan ℝ ({a, b} : Set Plane) : Set Plane) := by
  rw [collinear_iff_exists_forall_eq_smul_vadd]
  refine ⟨a, b - a, fun p hp => ?_⟩
  obtain ⟨r, hr⟩ := mem_affineSpan_pair_iff_exists_lineMap_eq.mp hp
  exact ⟨r, hr.symm.trans (AffineMap.lineMap_apply a b r)⟩

private theorem segment_in_line (a b : Plane) : segment ℝ a b ⊆ affineSpan ℝ ({a, b} : Set Plane) :=
  (affineSpan ℝ ({a, b} : Set Plane)).convex.segment_subset (left_mem_affineSpan_pair ℝ _ _)
    (right_mem_affineSpan_pair ℝ _ _)

private theorem supporting_lines_eq {a b c d x y : Plane} (hne : x ≠ y)
    (hx₁ : x ∈ segment ℝ a b) (hy₁ : y ∈ segment ℝ a b)
    (hx₂ : x ∈ segment ℝ c d) (hy₂ : y ∈ segment ℝ c d) :
    affineSpan ℝ ({a, b} : Set Plane) = affineSpan ℝ ({c, d} : Set Plane) := by
  have h₁ := (collinear_supporting_line a b).affineSpan_eq_of_ne
    (segment_in_line a b hx₁) (segment_in_line a b hy₁) hne
  have h₂ := (collinear_supporting_line c d).affineSpan_eq_of_ne
    (segment_in_line c d hx₂) (segment_in_line c d hy₂) hne
  rw [AffineSubspace.affineSpan_coe] at h₁ h₂
  exact h₁.symm.trans h₂

private theorem edge_line_injective (kite reflected : Bool) (F : Plane ≃ᵃ[ℝ] Plane) :
    Function.Injective (fun i : Fin 4 => affineSpan ℝ ({F (penroseVertex kite reflected i),
      F (penroseVertex kite reflected (finRotate 4 i))} : Set Plane)) := by
  intro i j he
  by_contra hne
  have hc : ∀ i j : Fin 4, i ≠ j → ∃ k : Fin 4, ∀ m : Fin 4,
      (m = k ∨ m = finRotate 4 k ∨ m = finRotate 4 (finRotate 4 k)) →
        m = i ∨ m = finRotate 4 i ∨ m = j ∨ m = finRotate 4 j := by decide
  obtain ⟨k, hk⟩ := hc i j hne
  let V := F ∘ penroseVertex kite reflected
  have hcol := collinear_supporting_line (V i) (V (finRotate 4 i))
  have hm (a : Fin 4) (ha : a = i ∨ a = finRotate 4 i ∨ a = j ∨ a = finRotate 4 j) :
      V a ∈ affineSpan ℝ ({V i, V (finRotate 4 i)} : Set Plane) := by
    rcases ha with ha | ha | ha | ha
    · rw [ha]; exact left_mem_affineSpan_pair ℝ _ _
    · rw [ha]; exact right_mem_affineSpan_pair ℝ _ _
    · rw [ha, show affineSpan ℝ ({V i, V (finRotate 4 i)} : Set Plane) =
          affineSpan ℝ ({V j, V (finRotate 4 j)} : Set Plane) from he]
      exact left_mem_affineSpan_pair ℝ _ _
    · rw [ha, show affineSpan ℝ ({V i, V (finRotate 4 i)} : Set Plane) =
          affineSpan ℝ ({V j, V (finRotate 4 j)} : Set Plane) from he]
      exact right_mem_affineSpan_pair ℝ _ _
  have hn := affine_triple_not_collinear F (penroseVertex_genuineCorners kite reflected k)
  apply hn (hcol.subset ?_)
  rintro p (rfl | rfl | rfl)
  · exact hm k (hk k (Or.inl rfl))
  · exact hm _ (hk _ (Or.inr (Or.inl rfl)))
  · exact hm _ (hk _ (Or.inr (Or.inr rfl)))

theorem penroseTileIn_edge_segment (kite reflected : Bool) (F : Plane ≃ᵃ[ℝ] Plane) (i : Fin 4) :
    (penroseTileIn kite reflected F).polygon.edgeSet ℝ i =
      segment ℝ (F (penroseVertex kite reflected i)) (F (penroseVertex kite reflected (finRotate 4 i))) := by
  unfold Polygon.edgeSet
  rw [affineSegment_eq_segment]
  rfl

theorem distinct_coarse_edges_inter_subsingleton
    (kite reflected : Bool) (F : Plane ≃ᵃ[ℝ] Plane) {i j : Fin 4} (hne : i ≠ j) :
    ((penroseTileIn kite reflected F).polygon.edgeSet ℝ i ∩
      (penroseTileIn kite reflected F).polygon.edgeSet ℝ j).Subsingleton := by
  rw [penroseTileIn_edge_segment, penroseTileIn_edge_segment]
  intro x hx y hy
  by_contra hxy
  exact hne (edge_line_injective kite reflected F (supporting_lines_eq hxy hx.1 hy.1 hx.2 hy.2))

private theorem dense_real_compl_finite {s : Set ℝ} (hf : s.Finite) : Dense sᶜ := by
  let _ : Fintype s := hf.fintype
  have hd : Dense (⋂ x : s, ({x.val} : Set ℝ)ᶜ) :=
    dense_iInter_of_isOpen (fun _ => isClosed_singleton.isOpen_compl) fun x => dense_compl_singleton x.val
  convert hd using 1
  ext x
  simp only [mem_compl_iff, mem_iInter, mem_singleton_iff, Subtype.forall]
  exact ⟨fun h y hy he => h (he ▸ hy), fun h hx => h x hx rfl⟩

theorem penrose_segment_in_one_side (kite reflected : Bool) (F : Plane ≃ᵃ[ℝ] Plane)
    {a b : Plane} (hne : a ≠ b)
    (hc : segment ℝ a b ⊆ frontier (penroseTileIn kite reflected F).region) :
    ∃ i : Fin 4, segment ℝ a b ⊆ (penroseTileIn kite reflected F).polygon.edgeSet ℝ i := by
  let V := F ∘ penroseVertex kite reflected
  let edge (i : Fin 4) := segment ℝ (V i) (V (finRotate 4 i))
  let f : ℝ →ᵃ[ℝ] Plane := AffineMap.lineMap a b
  let S (i : Fin 4) := Icc (0 : ℝ) 1 ∩ f ⁻¹' edge i
  have hcover : Icc (0 : ℝ) 1 ⊆ ⋃ i, S i := by
    intro t ht
    have h := hc (lineMap_mem_segment ℝ a b ht)
    rw [(penroseTileIn kite reflected F).boundaryEq, Polygon.boundary] at h
    obtain ⟨i, hi⟩ := mem_iUnion.mp h
    change Fin 4 at i
    rw [penroseTileIn_edge_segment] at hi
    exact mem_iUnion.mpr ⟨i, ht, hi⟩
  have hsome : ∃ i, ¬ (S i).Subsingleton := by
    by_contra h
    push Not at h
    have hd := dense_real_compl_finite (finite_iUnion fun i => (h i).finite)
    obtain ⟨r, hr, hr'⟩ := hd.exists_mem_open isOpen_Ioo (nonempty_Ioo.mpr (zero_lt_one : (0 : ℝ) < 1))
    exact hr (hcover (Ioo_subset_Icc_self hr'))
  obtain ⟨i, hi⟩ := hsome
  have hline (k : Fin 4) (hk : ¬ (S k).Subsingleton) :
      affineSpan ℝ ({a, b} : Set Plane) = affineSpan ℝ ({V k, V (finRotate 4 k)} : Set Plane) := by
    obtain ⟨q, hq, r, hr, hqr⟩ := not_subsingleton_iff.mp hk
    have hneq := (AffineMap.lineMap_injective ℝ hne).ne hqr
    exact supporting_lines_eq hneq (lineMap_mem_segment ℝ _ _ hq.1)
      (lineMap_mem_segment ℝ _ _ hr.1) hq.2 hr.2
  let bad := ⋃ j : {j : Fin 4 // j ≠ i}, S j.val
  have hbad : bad.Finite := by
    apply finite_iUnion
    intro j
    apply Set.Subsingleton.finite
    by_contra h
    exact j.property (edge_line_injective kite reflected F ((hline j.val h).symm.trans (hline i hi)))
  have hclosed : IsClosed (edge i) := by
    dsimp [edge]
    rw [segment_eq_image_lineMap]
    exact (isCompact_Icc.image AffineMap.lineMap_continuous).isClosed
  have hcl : IsClosed (f ⁻¹' edge i) := hclosed.preimage AffineMap.lineMap_continuous
  have hoo : Ioo (0 : ℝ) 1 ⊆ f ⁻¹' edge i := by
    intro t ht
    by_contra ht'
    have hu : IsOpen (Ioo (0 : ℝ) 1 ∩ (f ⁻¹' edge i)ᶜ) := isOpen_Ioo.inter hcl.isOpen_compl
    obtain ⟨u, hnu, hu'⟩ := (dense_real_compl_finite hbad).exists_mem_open hu ⟨t, ht, ht'⟩
    obtain ⟨j, hj⟩ := mem_iUnion.mp (hcover (Ioo_subset_Icc_self hu'.1))
    by_cases hji : j = i
    · exact hu'.2 (hji ▸ hj.2)
    · exact hnu (mem_iUnion.mpr ⟨⟨j, hji⟩, hj⟩)
  have hall : Icc (0 : ℝ) 1 ⊆ f ⁻¹' edge i := by
    rw [← closure_Ioo zero_ne_one]
    exact hcl.closure_subset_iff.mpr hoo
  refine ⟨i, ?_⟩
  rw [penroseTileIn_edge_segment, segment_eq_image_lineMap]
  exact image_subset_iff.mpr hall

private theorem planeDistSq_lineMap (a b : Plane) (s t : ℝ) :
    planeDistSq (AffineMap.lineMap a b s) (AffineMap.lineMap a b t) = (s-t)^2 * planeDistSq a b := by
  simp only [planeDistSq, AffineMap.lineMap_apply_module, Prod.fst_add, Prod.snd_add,
    Prod.smul_fst, Prod.smul_snd, smul_eq_mul]
  ring

private theorem segment_eq_of_subset_of_planeDistSq_eq {a b c d : Plane} (hcd : c ≠ d)
    (hsub : segment ℝ a b ⊆ segment ℝ c d) (hdist : planeDistSq a b = planeDistSq c d) :
    segment ℝ a b = segment ℝ c d := by
  have ha := hsub (left_mem_segment ℝ a b)
  have hb := hsub (right_mem_segment ℝ a b)
  rw [segment_eq_image_lineMap] at ha hb
  obtain ⟨s, hs, rfl⟩ := ha
  obtain ⟨t, ht, rfl⟩ := hb
  have hpos : planeDistSq c d ≠ 0 := by
    intro he
    apply hcd
    unfold planeDistSq at he
    apply Prod.ext
    · have hz : (c.1 - d.1)^2 = 0 := by nlinarith only [he, sq_nonneg (c.1 - d.1), sq_nonneg (c.2-d.2)]
      by_contra h
      exact (pow_ne_zero _ (sub_ne_zero.mpr h)) hz
    · have hz : (c.2 - d.2)^2 = 0 := by nlinarith only [he, sq_nonneg (c.1-d.1), sq_nonneg (c.2-d.2)]
      by_contra h
      exact (pow_ne_zero _ (sub_ne_zero.mpr h)) hz
  rw [planeDistSq_lineMap] at hdist
  have hst : (s - t)^2 = (1 : ℝ)^2 := by
    simpa only [one_pow] using mul_right_cancel₀ hpos (hdist.trans (one_mul _).symm)
  rcases sq_eq_sq_iff_eq_or_eq_neg.mp hst with h | h
  · have hs' : s = 1 := by linarith [hs.2, ht.1]
    have ht' : t = 0 := by linarith [hs.2, ht.1]
    rw [hs', ht', AffineMap.lineMap_apply_one, AffineMap.lineMap_apply_zero, segment_symm]
  · have hs' : s = 0 := by linarith [hs.1, ht.2]
    have ht' : t = 1 := by linarith [hs.1, ht.2]
    rw [hs', ht', AffineMap.lineMap_apply_zero, AffineMap.lineMap_apply_one]

private theorem short_planeDistSq (kite reflected : Bool) (c s : ℂ) (hs : s ≠ 0) (side : Bool) :
    planeDistSq (cartesianSimilarity c s hs (penroseVertex kite reflected (penroseSideWing side)))
      (cartesianSimilarity c s hs (penroseVertex kite reflected 2)) = ‖s‖ ^ 2 := by
  rw [planeDistSq_similarity]
  cases side
  · rw [show planeDistSq (penroseVertex kite reflected (penroseSideWing false)) (penroseVertex kite reflected 2) =
           planeDistSq (penroseVertex kite reflected 1) (penroseVertex kite reflected (1 + 1)) from rfl,
      penrose_edge_distSq]
    simp [penroseEdgeLength]
  · have h := penrose_edge_distSq kite reflected 2
    have hcomm (a b : Plane) : planeDistSq a b = planeDistSq b a := by unfold planeDistSq; ring
    rw [hcomm, show planeDistSq (penroseVertex kite reflected 2) (penroseVertex kite reflected (penroseSideWing true)) =
           planeDistSq (penroseVertex kite reflected 2) (penroseVertex kite reflected (2 + 1)) from rfl,
      h]
    simp [penroseEdgeLength]

private theorem penroseTileIn_long_triangle (kite reflected : Bool) (F : Plane ≃ᵃ[ℝ] Plane) (side : Bool) :
    ∃ a b x : Plane, a ≠ b ∧ (penroseTileIn kite reflected F).polygon.edgeSet ℝ (penroseLongIndex side) =
      segment ℝ a b ∧ ¬ Collinear ℝ ({a, b, x} : Set Plane) ∧
      convexHull ℝ ({a, b, x} : Set Plane) ⊆ (penroseTileIn kite reflected F).region := by
  let V := penroseVertex kite reflected
  let w := penroseSideWing side
  refine ⟨F (V 0), F (V w), F (V 2), F.injective.ne ((penroseVertex_injective kite reflected).ne ?_),
    ?_, affine_triple_not_collinear F (penrose_half_not_collinear kite reflected side), ?_⟩
  · cases side <;> decide
  · rw [penroseTileIn_edge_segment]
    cases side
    · rfl
    · exact segment_symm ℝ _ _
  · rw [← penroseHalf_image]
    apply image_mono (penroseHalf_subset_region _ _ ?_)
    cases side <;> first | exact Or.inl rfl | exact Or.inr rfl

private theorem subsegment_midpoint_in_open {a b c d : Plane} (hne : a ≠ b)
    (hab : segment ℝ a b ⊆ segment ℝ c d) :
    ∃ t ∈ Ioo (0 : ℝ) 1, AffineMap.lineMap c d t = AffineMap.lineMap a b (1 / 2 : ℝ) := by
  have ha := hab (left_mem_segment ℝ _ _)
  have hb := hab (right_mem_segment ℝ _ _)
  rw [segment_eq_image_lineMap] at ha hb
  obtain ⟨u, hu, h₁⟩ := ha
  obtain ⟨v, hv, h₂⟩ := hb
  have huv : u ≠ v := by intro h; exact hne (h₁.symm.trans (h ▸ h₂))
  refine ⟨(u+v)/2, ⟨?_, ?_⟩, ?_⟩
  · have h := hu.1
    have h' := hv.1
    by_contra! he
    exact huv (by linarith)
  · have h := hu.2
    have h' := hv.2
    by_contra! he
    exact huv (by linarith)
  · rw [← h₁, ← h₂, ← (AffineMap.lineMap c d).apply_lineMap]
    congr 1
    rw [AffineMap.lineMap_apply_ring]
    ring

private theorem short_edge_not_inside_long
    (C : ∀ G : Quotient (penroseKiteGroups hT chart), PenroseGroupChart hT chart G)
    {G H : (penroseCoarseTiling hT chart C).Cell} (hHG : H ≠ G) (side side' : Bool) :
    ¬ ((penroseCoarseTiling hT chart C).tile G).polygon.edgeSet ℝ (penroseShortIndex side) ⊆
      ((penroseCoarseTiling hT chart C).tile H).polygon.edgeSet ℝ (penroseLongIndex side') := by
  intro hsub
  let U := penroseCoarseTiling hT chart C
  let FG := cartesianSimilarity (C G).center (C G).scale (C G).scale_ne
  let FH := cartesianSimilarity (C H).center (C H).scale (C H).scale_ne
  let a := FG (penroseVertex (C G).kite (C G).reflected (penroseSideWing side))
  let b := FG (penroseVertex (C G).kite (C G).reflected 2)
  have hab : a ≠ b := FG.injective.ne ((penroseVertex_injective _ _).ne (by cases side <;> decide))
  have hGedge : (U.tile G).polygon.edgeSet ℝ (penroseShortIndex side) = segment ℝ a b :=
    penroseTileIn_short_segment _ _ FG side
  obtain ⟨J, n, hJ, he⟩ := penroseCoarseTiling_long_matched hT chart C H side'
  let FJ := cartesianSimilarity (C J).center (C J).scale (C J).scale_ne
  have he' : (U.tile H).polygon.edgeSet ℝ (penroseLongIndex side') =
      (U.tile J).polygon.edgeSet ℝ (penroseLongIndex n) := he
  obtain ⟨c,d,x,hcd,hHedge,hx,hH⟩ := penroseTileIn_long_triangle (C H).kite (C H).reflected FH side'
  obtain ⟨c',d',y,hcd',hJedge,hy,hY⟩ := penroseTileIn_long_triangle (C J).kite (C J).reflected FJ n
  change (U.tile H).polygon.edgeSet ℝ (penroseLongIndex side') = _ at hHedge
  change (U.tile J).polygon.edgeSet ℝ (penroseLongIndex n) = _ at hJedge
  have hsame := hHedge.symm.trans (he'.trans hJedge)
  have HJdata : ¬ Collinear ℝ ({c, d, y} : Set Plane) ∧
      convexHull ℝ ({c, d, y} : Set Plane) ⊆ (U.tile J).region := by
    rcases segment_endpoints hcd hcd' hsame with ⟨hc, hd⟩ | ⟨hc, hd⟩
    · rw [hc, hd] at hy hY
      exact ⟨hy, hY⟩
    · rw [hc, hd, insert_comm d c] at hy hY
      exact ⟨hy, hY⟩
  have hsub' : segment ℝ a b ⊆ segment ℝ c d := hGedge ▸ hHedge ▸ hsub
  obtain ⟨t, ht, ht'⟩ := subsegment_midpoint_in_open hab hsub'
  have hi := two_regions_interior_union_along_edge hcd hx HJdata.1 hH HJdata.2
    (U.disjointInteriors hJ.symm) ht
  rw [ht'] at hi
  have hm : AffineMap.lineMap a b (1 / 2 : ℝ) ∈ (U.tile G).region := by
    apply frontier_subset_closure.trans_eq (region_isCompact U G).isClosed.closure_eq
    rw [(U.tile G).boundaryEq, Polygon.boundary]
    exact mem_iUnion.mpr ⟨penroseShortIndex side, hGedge.symm ▸ lineMap_mem_segment ℝ _ _ (by norm_num)⟩
  have hm' : AffineMap.lineMap a b (1 / 2 : ℝ) ∈ closure (_root_.interior (U.tile G).region) := by
    rw [(U.tile G).regularRegion]
    exact hm
  obtain ⟨z, hzU, hzG⟩ := mem_closure_iff_nhds.mp hm' _ (isOpen_interior.mem_nhds hi)
  have heq : G = J := by
    rcases interior_subset hzU with hzH | hzJ
    · exact (hHG (tile_eq_of_mem_interior_mem hzG hzH).symm).elim
    · exact tile_eq_of_mem_interior_mem hzG hzJ
  have hgeom : segment ℝ a b ⊆ (U.tile G).polygon.edgeSet ℝ (penroseLongIndex n) := by
    rw [heq, hJedge]
    exact hsame ▸ hsub'
  have hn : penroseShortIndex side ≠ penroseLongIndex n := by cases side <;> cases n <;> decide
  have hsmall := distinct_coarse_edges_inter_subsingleton (C G).kite (C G).reflected FG hn
  exact hab (hsmall ⟨hGedge.symm ▸ left_mem_segment ℝ _ _, hgeom (left_mem_segment ℝ _ _)⟩
    ⟨hGedge.symm ▸ right_mem_segment ℝ _ _, hgeom (right_mem_segment ℝ _ _)⟩)

theorem penroseCoarseTiling_edgeToEdge
    (C : ∀ G : Quotient (penroseKiteGroups hT chart), PenroseGroupChart hT chart G) :
    (penroseCoarseTiling hT chart C).edgeToEdge := by
  let U := penroseCoarseTiling hT chart C
  intro G a
  change Fin 4 at a
  have hall : ∀ i : Fin 4, (∃ s : Bool, i = penroseLongIndex s) ∨ (∃ s : Bool, i = penroseShortIndex s) := by decide
  rcases hall a with ⟨s, rfl⟩ | ⟨s, rfl⟩
  · obtain ⟨H, t, hh, he⟩ := penroseCoarseTiling_long_matched hT chart C G s
    exact ⟨H, penroseLongIndex t, hh, he⟩
  · let K := C G
    let F := cartesianSimilarity K.center K.scale K.scale_ne
    let a := F (penroseVertex K.kite K.reflected (penroseSideWing s))
    let b := F (penroseVertex K.kite K.reflected 2)
    have hab : a ≠ b := F.injective.ne ((penroseVertex_injective _ _).ne (by cases s <;> decide))
    have he : (U.tile G).polygon.edgeSet ℝ (penroseShortIndex s) = segment ℝ a b :=
      penroseTileIn_short_segment _ _ _ _
    obtain ⟨H, hne, hH⟩ := penroseCoarseTiling_short_neighbor_frontier hT chart C G s
    have hH' : segment ℝ a b ⊆ frontier (U.tile H).region := he ▸ hH
    let L := C H
    let F' := cartesianSimilarity L.center L.scale L.scale_ne
    obtain ⟨e, hsub⟩ := penrose_segment_in_one_side L.kite L.reflected F' hab hH'
    have hsub' : segment ℝ a b ⊆ (U.tile H).polygon.edgeSet ℝ e := hsub
    rcases hall e with ⟨t, rfl⟩ | ⟨t, rfl⟩
    · exact (short_edge_not_inside_long hT chart C hne s t (he.symm ▸ hsub')).elim
    · let c := F' (penroseVertex L.kite L.reflected (penroseSideWing t))
      let d := F' (penroseVertex L.kite L.reflected 2)
      have hcd : c ≠ d := F'.injective.ne ((penroseVertex_injective _ _).ne (by cases t <;> decide))
      have hf : (U.tile H).polygon.edgeSet ℝ (penroseShortIndex t) = segment ℝ c d :=
        penroseTileIn_short_segment _ _ _ _
      have hlen : planeDistSq a b = planeDistSq c d := by
        change planeDistSq (F (penroseVertex K.kite K.reflected (penroseSideWing s)))
          (F (penroseVertex K.kite K.reflected 2)) =
          planeDistSq (F' (penroseVertex L.kite L.reflected (penroseSideWing t))) (F' (penroseVertex L.kite L.reflected 2))
        rw [short_planeDistSq, short_planeDistSq, K.norm_scale, L.norm_scale]
      exact ⟨H, penroseShortIndex t, hne, he.trans ((segment_eq_of_subset_of_planeDistSq_eq hcd (hf ▸ hsub') hlen).trans hf.symm)⟩

theorem penroseCoarseTiling_isPenroseP2 (hshort : 0 < short)
    (C : ∀ G : Quotient (penroseKiteGroups hT chart), PenroseGroupChart hT chart G) :
    IsPenroseP2 (penroseCoarseTiling hT chart C) :=
  ⟨penroseCoarseTiling_edgeToEdge hT chart C, Real.goldenRatio * short, fun p => !mark p,
    mul_pos Real.goldenRatio_pos hshort, penroseCoarseTiling_marked hT chart C⟩

structure PenroseStage where
  tiling : PlaneTiling
  short : ℝ
  short_pos : 0 < short
  mark : Plane → Bool
  edgeToEdge : tiling.edgeToEdge
  marked : ∀ i : tiling.Cell, IsMarkedPenroseTile (tiling.tile i) short mark

namespace PenroseStage

theorem isPenroseP2 (S : PenroseStage) : IsPenroseP2 S.tiling :=
  ⟨S.edgeToEdge, S.short, S.mark, S.short_pos, S.marked⟩

theorem exists_initial (T : PlaneTiling) (h : IsPenroseP2 T) : ∃ S : PenroseStage, S.tiling = T := by
  obtain ⟨he, short, mark, hp, hm⟩ := h
  exact ⟨⟨T, short, hp, mark, he, hm⟩, rfl⟩

noncomputable def tileChart (S : PenroseStage) (i : S.tiling.Cell) :
    PenroseTileChart (S.tiling.tile i) S.short S.mark :=
  Classical.choice (PenroseTileChart.nonempty_of_marked S.short_pos (S.marked i))

noncomputable def coarseChart (S : PenroseStage) (G : Quotient (penroseKiteGroups S.edgeToEdge S.tileChart)) :
    PenroseGroupChart S.edgeToEdge S.tileChart G :=
  Classical.choice (PenroseGroupChart.nonempty S.edgeToEdge S.tileChart G)

noncomputable def next (S : PenroseStage) : PenroseStage where
  tiling := penroseCoarseTiling S.edgeToEdge S.tileChart S.coarseChart
  short := Real.goldenRatio * S.short
  short_pos := mul_pos Real.goldenRatio_pos S.short_pos
  mark p := !S.mark p
  edgeToEdge := penroseCoarseTiling_edgeToEdge S.edgeToEdge S.tileChart S.coarseChart
  marked := penroseCoarseTiling_marked S.edgeToEdge S.tileChart S.coarseChart

theorem next_region (S : PenroseStage) (G : S.next.tiling.Cell) :
    (S.next.tiling.tile G).region = penroseGroupRegion S.edgeToEdge S.tileChart G :=
  penroseCoarseTiling_region S.edgeToEdge S.tileChart S.coarseChart G

noncomputable def level (S : PenroseStage) : ℕ → PenroseStage
  | 0 => S
  | n + 1 => (S.level n).next

theorem level_short (S : PenroseStage) (n : ℕ) : (S.level n).short = Real.goldenRatio ^ n * S.short := by
  induction n with
  | zero => simp [level]
  | succ n ih =>
    change Real.goldenRatio * (S.level n).short = _
    rw [ih, pow_succ']
    ring

theorem level_isPenroseP2 (S : PenroseStage) (n : ℕ) : IsPenroseP2 (S.level n).tiling :=
  (S.level n).isPenroseP2

end PenroseStage

end MO407222
end MO407222_PenroseCoarseTiling
section MO407222_PenroseSubdivision

open Set OMA.S_mo_407222

namespace MO407222

private theorem affine_image_triangle (F : Plane ≃ᵃ[ℝ] Plane) (a b c : Plane) :
    F '' convexHull ℝ ({a, b, c} : Set Plane) = convexHull ℝ ({F a, F b, F c} : Set Plane) := by
  change F.toAffineMap '' convexHull ℝ ({a,b,c} : Set Plane) = _
  rw [F.toAffineMap.image_convexHull, image_insert_eq, image_pair]
  rfl

private theorem penroseLongEndpoints_affine (F : Plane ≃ᵃ[ℝ] Plane) (kite : Bool)
    (V : Fin 4 → Plane) (side : Bool) :
    penroseLongEndpoints kite (F ∘ V) side = Prod.map F F (penroseLongEndpoints kite V side) := by
  cases kite <;> cases side <;> rfl

theorem penroseBend_affine (F : Plane ≃ᵃ[ℝ] Plane) (kite : Bool)
    (V : Fin 4 → Plane) (side : Bool) : F (penroseBend kite V side) = penroseBend kite (F ∘ V) side := by
  unfold penroseBend
  rw [penroseLongEndpoints_affine]
  exact F.toAffineMap.apply_lineMap _ _ _

theorem penroseChildTip_affine (F : Plane ≃ᵃ[ℝ] Plane) (kite : Bool)
    (V : Fin 4 → Plane) : F (penroseChildTip kite V) = penroseChildTip kite (F ∘ V) := by
  cases kite
  · rfl
  · exact F.toAffineMap.apply_lineMap _ _ _

theorem penroseChildKite_affine (F : Plane ≃ᵃ[ℝ] Plane) (kite : Bool) (V : Fin 4 → Plane) (side : Bool) :
    F '' penroseChildKite kite V side = penroseChildKite kite (F ∘ V) side := by
  cases kite <;> simp only [penroseChildKite, Bool.false_eq_true, if_false, if_true, image_union,
    affine_image_triangle, penroseChildTip_affine, penroseBend_affine, Function.comp_apply]

noncomputable def penroseOppositeDartWing (tip reflex wing : Plane) : Plane :=
  tip - wing + AffineMap.lineMap tip reflex (2 * penroseWingX)

theorem penroseOppositeDartWing_affine (F : Plane ≃ᵃ[ℝ] Plane) (a b w : Plane) :
    F (penroseOppositeDartWing a b w) = penroseOppositeDartWing (F a) (F b) (F w) := by
  change F.toAffineMap ((a -ᵥ w) +ᵥ AffineMap.lineMap a b (2 * penroseWingX)) = _
  rw [F.toAffineMap.map_vadd, F.toAffineMap.linearMap_vsub, F.toAffineMap.apply_lineMap]
  rfl

private theorem reference_dart_opposite (r : Bool) (a : {a : Fin 4 // a = 1 ∨ a = 2}) :
    penroseOppositeDartWing (penroseVertex false r 0) (penroseVertex false r 2)
      (penroseVertex false r (penroseShortEdgeWing a.val)) =
        penroseVertex false r (penroseShortEdgeWing (otherShortSide a).val) := by
  have ha : a = (⟨1, Or.inl rfl⟩ : {a : Fin 4 // a = 1 ∨ a = 2}) ∨
      a = (⟨2, Or.inr rfl⟩ : {a : Fin 4 // a = 1 ∨ a = 2}) := a.property.imp Subtype.ext Subtype.ext
  rcases ha with rfl | rfl
  · change penroseOppositeDartWing (penroseVertex false r 0) (penroseVertex false r 2)
      (penroseVertex false r 1) = penroseVertex false r 3
    cases r <;> apply Prod.ext <;>
      simp [penroseOppositeDartWing, AffineMap.lineMap_apply_module, penroseAxis] <;> ring
  · change penroseOppositeDartWing (penroseVertex false r 0) (penroseVertex false r 2)
      (penroseVertex false r 3) = penroseVertex false r 1
    cases r <;> apply Prod.ext <;>
      simp [penroseOppositeDartWing, AffineMap.lineMap_apply_module, penroseAxis] <;> ring

noncomputable def penroseDartFromVertices (a c w : Plane) : Set Plane :=
  convexHull ℝ ({a, w, c} : Set Plane) ∪
    convexHull ℝ ({a, penroseOppositeDartWing a c w, c} : Set Plane)

theorem penroseDartFromVertices_affine (F : Plane ≃ᵃ[ℝ] Plane) (a c w : Plane) :
    F '' penroseDartFromVertices a c w = penroseDartFromVertices (F a) (F c) (F w) := by
  simp only [penroseDartFromVertices, image_union, affine_image_triangle, penroseOppositeDartWing_affine]

noncomputable def penroseChildDart (kite : Bool) (V : Fin 4 → Plane) (side : Bool) : Set Plane :=
  penroseDartFromVertices (penroseLongEndpoints kite V side).1 (penroseBend kite V side) (penroseChildTip kite V)

theorem penroseChildDart_affine (F : Plane ≃ᵃ[ℝ] Plane) (kite : Bool) (V : Fin 4 → Plane) (side : Bool) :
    F '' penroseChildDart kite V side = penroseChildDart kite (F ∘ V) side := by
  simp only [penroseChildDart, penroseDartFromVertices_affine, penroseLongEndpoints_affine,
    penroseBend_affine, penroseChildTip_affine, Prod.map_fst]

variable {T : PlaneTiling} {short : ℝ} {mark : Plane → Bool}
variable (hT : T.edgeToEdge) (chart : ∀ i : T.Cell, PenroseTileChart (T.tile i) short mark)

private theorem region_eq_dart_from_half (d : PenroseHalfIndex chart) :
    let D := chart d.val.1
    (T.tile d.val.1).region = penroseDartFromVertices (D.affine (penroseVertex false D.reflected 0))
      (D.affine (penroseVertex false D.reflected 2)) (penroseHalfWing chart d) := by
  let D := chart d.val.1
  have hk : D.kite = false := d.property
  dsimp only
  rw [D.region_eq, hk, penroseRegion_eq_shortSide_halves false D.reflected d.val.2, image_union,
    penroseHalf_image, penroseHalf_image]
  unfold penroseDartFromVertices penroseHalfWing
  rw [← penroseOppositeDartWing_affine, reference_dart_opposite]

theorem penrose_dart_region_of_incidence (kite : Bool) (V : Fin 4 → Plane) (side : Bool)
    (d : PenroseHalfIndex chart) (inc : PenroseHalfOnLongEdge chart d (penroseLongEndpoints kite V side))
    (hwing : penroseHalfWing chart d = penroseChildTip kite V) :
    (T.tile d.val.1).region = penroseChildDart kite V side := by
  rw [region_eq_dart_from_half chart d, inc.1, inc.2, hwing]
  rfl

def penroseFineRegions (G : Quotient (penroseKiteGroups hT chart)) : Set (Set Plane) :=
  {R | ∃ p : PenroseFinePiece chart, penroseFinePieceGroup hT chart p = G ∧
    (T.tile (penroseFinePieceParent chart p)).region = R}

noncomputable def penroseChildren (kite : Bool) (V : Fin 4 → Plane) : Set (Set Plane) :=
  range (penroseChildKite kite V) ∪ range (penroseChildDart kite V)

theorem penroseFineRegions_eq_children (G : Quotient (penroseKiteGroups hT chart))
    (C : PenroseGroupChart hT chart G) :
    penroseFineRegions hT chart G = penroseChildren C.kite
      (cartesianSimilarity C.center C.scale C.scale_ne ∘ penroseVertex C.kite C.reflected) := by
  let V := cartesianSimilarity C.center C.scale C.scale_ne ∘ penroseVertex C.kite C.reflected
  change penroseFineRegions hT chart G = range (penroseChildKite C.kite V) ∪ range (penroseChildDart C.kite V)
  ext R
  constructor
  · rintro ⟨p, hp, hr⟩
    cases p with
    | inl i =>
      left
      rw [← C.kiteSubdivision]
      exact ⟨i, hp, hr⟩
    | inr d =>
      right
      obtain ⟨side, inc, _, hw⟩ := C.longIncidences.2 d hp
      exact ⟨side, (penrose_dart_region_of_incidence chart C.kite V side d inc hw).symm.trans hr⟩
  · rintro (hk | hd)
    · rw [← C.kiteSubdivision] at hk
      obtain ⟨i, hi, hr⟩ := hk
      exact ⟨.inl i, hi, hr⟩
    · obtain ⟨side, rfl⟩ := hd
      obtain ⟨d, hd, inc, _, hw⟩ := C.longIncidences.1 side
      exact ⟨.inr d, hd, penrose_dart_region_of_incidence chart C.kite V side d inc hw⟩

theorem penroseChildren_affine (F : Plane ≃ᵃ[ℝ] Plane) (kite : Bool) (V : Fin 4 → Plane) :
    (fun R => F '' R) '' penroseChildren kite V = penroseChildren kite (F ∘ V) := by
  have apply_range (f g : Bool → Set Plane) (h : ∀ i, F '' f i = g i) :
      (fun R => F '' R) '' range f = range g := by
    ext R
    constructor
    · rintro ⟨_, ⟨i, rfl⟩, rfl⟩
      exact ⟨i, (h i).symm⟩
    · rintro ⟨i, rfl⟩
      exact ⟨f i, ⟨i, rfl⟩, h i⟩
  unfold penroseChildren
  rw [image_union, apply_range _ _ (penroseChildKite_affine F kite V),
    apply_range _ _ (penroseChildDart_affine F kite V)]

namespace PenroseStage

noncomputable def coarseVertices (S : PenroseStage) (G : S.next.tiling.Cell) : Fin 4 → Plane :=
  let C := S.coarseChart G
  cartesianSimilarity C.center C.scale C.scale_ne ∘ penroseVertex C.kite C.reflected

theorem fineRegions_affine (S U : PenroseStage) (G : S.next.tiling.Cell) (H : U.next.tiling.Cell)
    (F : Plane ≃ᵃ[ℝ] Plane) (hk : (S.coarseChart G).kite = (U.coarseChart H).kite)
    (hv : F ∘ S.coarseVertices G = U.coarseVertices H) :
    (fun R => F '' R) '' penroseFineRegions S.edgeToEdge S.tileChart G =
      penroseFineRegions U.edgeToEdge U.tileChart H := by
  rw [penroseFineRegions_eq_children _ _ _ (S.coarseChart G),
    penroseFineRegions_eq_children _ _ _ (U.coarseChart H), penroseChildren_affine]
  change penroseChildren (S.coarseChart G).kite (F ∘ S.coarseVertices G) =
    penroseChildren (U.coarseChart H).kite (U.coarseVertices H)
  rw [hk, hv]

end PenroseStage

private theorem penroseTileIn_edge_contained (k r l s : Bool) (F G : Plane ≃ᵃ[ℝ] Plane)
    (h : (penroseTileIn k r F).region = (penroseTileIn l s G).region) (i : Fin 4) :
    ∃ j : Fin 4, (penroseTileIn k r F).polygon.edgeSet ℝ i ⊆ (penroseTileIn l s G).polygon.edgeSet ℝ j := by
  have ht : (penroseTileIn k r F).polygon.edgeSet ℝ i ⊆ frontier (penroseTileIn l s G).region := by
    rw [← h, (penroseTileIn k r F).boundaryEq, Polygon.boundary]
    exact subset_iUnion _ i
  rw [penroseTileIn_edge_segment] at ht ⊢
  exact penrose_segment_in_one_side l s G (F.injective.ne (by
    rw [finRotate_apply]
    exact penroseVertex_adjacent_ne k r i)) ht

private theorem penroseTileIn_edges_match (k r l s : Bool) (F G : Plane ≃ᵃ[ℝ] Plane)
    (h : (penroseTileIn k r F).region = (penroseTileIn l s G).region) (i : Fin 4) :
    ∃ j : Fin 4, (penroseTileIn k r F).polygon.edgeSet ℝ i = (penroseTileIn l s G).polygon.edgeSet ℝ j := by
  obtain ⟨j, hj⟩ := penroseTileIn_edge_contained k r l s F G h i
  obtain ⟨i', hi'⟩ := penroseTileIn_edge_contained l s k r G F h.symm j
  have hi : i = i' := by
    by_contra hn
    have hsmall := distinct_coarse_edges_inter_subsingleton k r F hn
    let p := F (penroseVertex k r i)
    let q := F (penroseVertex k r (finRotate 4 i))
    have hp : p ∈ (penroseTileIn k r F).polygon.edgeSet ℝ i := by
      rw [penroseTileIn_edge_segment]; exact left_mem_segment ℝ _ _
    have hq : q ∈ (penroseTileIn k r F).polygon.edgeSet ℝ i := by
      rw [penroseTileIn_edge_segment]; exact right_mem_segment ℝ _ _
    have hneq : p ≠ q := F.injective.ne (by rw [finRotate_apply]; exact penroseVertex_adjacent_ne k r i)
    exact hneq (hsmall ⟨hp, hi' (hj hp)⟩ ⟨hq, hi' (hj hq)⟩)
  subst i'
  exact ⟨j, Subset.antisymm hj hi'⟩

private theorem long_edges_from_tip (kite reflected : Bool) (F : Plane ≃ᵃ[ℝ] Plane) (b : Bool) :
    (penroseTileIn kite reflected F).polygon.edgeSet ℝ (penroseLongIndex b) =
      segment ℝ (F (penroseVertex kite reflected 0)) (F (penroseVertex kite reflected (penroseSideWing b))) := by
  rw [penroseTileIn_edge_segment]
  cases b
  · rfl
  · exact segment_symm ℝ _ _

private theorem penroseTileIn_distinct_edge (kite reflected : Bool) (F : Plane ≃ᵃ[ℝ] Plane) {i j : Fin 4}
    (h : (penroseTileIn kite reflected F).polygon.edgeSet ℝ i = (penroseTileIn kite reflected F).polygon.edgeSet ℝ j) :
    i = j := by
  by_contra hn
  have hs := distinct_coarse_edges_inter_subsingleton kite reflected F hn
  rw [← h, inter_self, penroseTileIn_edge_segment] at hs
  have hneq := F.injective.ne (show penroseVertex kite reflected i ≠ penroseVertex kite reflected (finRotate 4 i) by
    rw [finRotate_apply]; exact penroseVertex_adjacent_ne kite reflected i)
  exact hneq (hs (left_mem_segment ℝ _ _) (right_mem_segment ℝ _ _))

theorem penrose_charts_recognize_region (k r l s : Bool) (c z d w : ℂ) (hz : z ≠ 0) (hw : w ≠ 0)
    (hn : ‖z‖ = ‖w‖)
    (hr : cartesianSimilarity c z hz '' penroseRegion k r = cartesianSimilarity d w hw '' penroseRegion l s) :
    k = l ∧
      ((cartesianSimilarity c z hz ∘ penroseVertex k r) = (cartesianSimilarity d w hw ∘ penroseVertex l s) ∨
      (cartesianSimilarity c z hz ∘ penroseVertex k r) =
        (cartesianSimilarity d w hw ∘ penroseVertex l s) ∘ Equiv.swap (1 : Fin 4) 3) := by
  let F := cartesianSimilarity c z hz
  let G := cartesianSimilarity d w hw
  let V := F ∘ penroseVertex k r
  let W := G ∘ penroseVertex l s
  let E (i : Fin 4) := (penroseTileIn k r F).polygon.edgeSet ℝ i
  let E' (i : Fin 4) := (penroseTileIn l s G).polygon.edgeSet ℝ i
  have hVe (b : Bool) : E (penroseLongIndex b) = segment ℝ (V 0) (V (penroseSideWing b)) :=
    long_edges_from_tip k r F b
  have hWe (b : Bool) : E' (penroseLongIndex b) = segment ℝ (W 0) (W (penroseSideWing b)) :=
    long_edges_from_tip l s G b
  have hVs (b : Bool) : E (penroseShortIndex b) = segment ℝ (V (penroseSideWing b)) (V 2) :=
    penroseTileIn_short_segment k r F b
  have hWs (b : Bool) : E' (penroseShortIndex b) = segment ℝ (W (penroseSideWing b)) (W 2) :=
    penroseTileIn_short_segment l s G b
  have hmatch (i : Fin 4) : ∃ j : Fin 4, E i = E' j ∧ penroseEdgeLength i = penroseEdgeLength j := by
    obtain ⟨j, he⟩ := penroseTileIn_edges_match k r l s F G hr i
    have hseg := he
    rw [penroseTileIn_edge_segment, penroseTileIn_edge_segment, finRotate_apply, finRotate_apply] at hseg
    exact ⟨j, he, penroseChart_edge_length_eq k r l s i j c z d w hz hw hn hseg⟩
  have hlong (b : Bool) : ∃ b' : Bool, E (penroseLongIndex b) = E' (penroseLongIndex b') := by
    obtain ⟨j, he, hl⟩ := hmatch (penroseLongIndex b)
    have hl' : penroseEdgeLength (penroseLongIndex b) = Real.goldenRatio := by cases b <;> rfl
    have hj : j = 0 ∨ j = 3 := by
      by_contra hc
      have ht : ∀ j : Fin 4, ¬ (j = 0 ∨ j = 3) → j = 1 ∨ j = 2 := by decide
      exact Real.one_lt_goldenRatio.ne' (hl'.symm.trans (hl.trans ((penroseEdgeLength_eq_one_iff j).mpr (ht j hc))))
    rcases hj with rfl | rfl
    · exact ⟨false, he⟩
    · exact ⟨true, he⟩
  have hshort (b : Bool) : ∃ b' : Bool, E (penroseShortIndex b) = E' (penroseShortIndex b') := by
    obtain ⟨j, he, hl⟩ := hmatch (penroseShortIndex b)
    have hl' : penroseEdgeLength (penroseShortIndex b) = 1 := by cases b <;> rfl
    rcases (penroseEdgeLength_eq_one_iff j).mp (hl.symm.trans hl') with rfl | rfl
    · exact ⟨false, he⟩
    · exact ⟨true, he⟩
  obtain ⟨b₁, h₁⟩ := hlong false
  obtain ⟨b₃, h₃⟩ := hlong true
  obtain ⟨b₂, h₂⟩ := hshort false
  obtain ⟨b₄, h₄⟩ := hshort true
  have hne₁ : b₁ ≠ b₃ := by
    intro h
    rw [h] at h₁
    have hn := penroseTileIn_distinct_edge k r F (h₁.trans h₃.symm)
    exact (by decide : penroseLongIndex false ≠ penroseLongIndex true) hn
  have hne₂ : penroseShortIndex b₂ ≠ penroseShortIndex b₄ := by
    intro h
    rw [h] at h₂
    have hn := penroseTileIn_distinct_edge k r F (h₂.trans h₄.symm)
    exact (by decide : penroseShortIndex false ≠ penroseShortIndex true) hn
  have h0 : V 0 = W 0 := by
    have hsmall : (E' (penroseLongIndex b₁) ∩ E' (penroseLongIndex b₃)).Subsingleton :=
      distinct_coarse_edges_inter_subsingleton l s G
      (show penroseLongIndex b₁ ≠ penroseLongIndex b₃ by
        cases b₁ <;> cases b₃ <;> first | decide | exact (hne₁ rfl).elim)
    have hV₁ : V 0 ∈ E (penroseLongIndex false) := by
      rw [hVe]; exact left_mem_segment ℝ _ _
    have hV₃ : V 0 ∈ E (penroseLongIndex true) := by
      rw [hVe]; exact left_mem_segment ℝ _ _
    have hW (b : Bool) : W 0 ∈ E' (penroseLongIndex b) := by
      rw [hWe]; exact left_mem_segment ℝ _ _
    exact hsmall ⟨h₁ ▸ hV₁, h₃ ▸ hV₃⟩ ⟨hW _, hW _⟩
  have h2 : V 2 = W 2 := by
    have hsmall : (E' (penroseShortIndex b₂) ∩ E' (penroseShortIndex b₄)).Subsingleton :=
      distinct_coarse_edges_inter_subsingleton l s G hne₂
    have hV (b : Bool) : V 2 ∈ E (penroseShortIndex b) := by
      rw [hVs]; exact right_mem_segment ℝ _ _
    have hW (b : Bool) : W 2 ∈ E' (penroseShortIndex b) := by
      rw [hWs]; exact right_mem_segment ℝ _ _
    exact hsmall ⟨h₂ ▸ hV _, h₄ ▸ hV _⟩ ⟨hW _, hW _⟩
  have haxis (kite reflected : Bool) : planeDistSq (penroseVertex kite reflected 0) (penroseVertex kite reflected 2) =
      penroseAxis kite ^ 2 := by simp [planeDistSq]
  have hdiag := congrArg₂ planeDistSq h0 h2
  change planeDistSq (F (penroseVertex k r 0)) (F (penroseVertex k r 2)) =
    planeDistSq (G (penroseVertex l s 0)) (G (penroseVertex l s 2)) at hdiag
  rw [planeDistSq_similarity, planeDistSq_similarity, haxis, haxis, hn] at hdiag
  have heq := (sq_eq_sq₀ (penroseAxis_pos k).le (penroseAxis_pos l).le).mp
    (mul_left_cancel₀ (pow_ne_zero _ (norm_ne_zero_iff.mpr hw)) hdiag)
  have hk : k = l := by cases k <;> cases l <;> first | rfl | exact (Real.one_lt_goldenRatio.ne heq).elim |
      exact (Real.one_lt_goldenRatio.ne heq.symm).elim
  have hwing (b b' : Bool) (hE : E (penroseLongIndex b) = E' (penroseLongIndex b')) :
      V (penroseSideWing b) = W (penroseSideWing b') := by
    rw [hVe, hWe] at hE
    have hV : V 0 ≠ V (penroseSideWing b) := F.injective.ne ((penroseVertex_injective _ _).ne (by cases b <;> decide))
    have hW : W 0 ≠ W (penroseSideWing b') := G.injective.ne ((penroseVertex_injective _ _).ne (by cases b' <;> decide))
    rcases segment_endpoints hV hW hE with ⟨_, h⟩ | ⟨h, _⟩
    · exact h.symm
    · exact (hV (h0.trans h)).elim
  have hv₁ := hwing false b₁ h₁
  have hv₃ := hwing true b₃ h₃
  refine ⟨hk, ?_⟩
  cases b₁ <;> cases b₃
  · exact (hne₁ rfl).elim
  · left
    funext j
    fin_cases j
    · exact h0
    · exact hv₁
    · exact h2
    · exact hv₃
  · right
    funext j
    have hswap (j : Fin 4) : Equiv.swap (1 : Fin 4) 3 j = ![0,3,2,1] j := by
      fin_cases j <;> decide
    change V j = W (Equiv.swap (1 : Fin 4) 3 j)
    rw [hswap]
    fin_cases j
    · exact h0
    · exact hv₁
    · exact h2
    · exact hv₃
  · exact (hne₁ rfl).elim

theorem penroseChildren_swapWings (kite : Bool) (V : Fin 4 → Plane) :
    penroseChildren kite (V ∘ Equiv.swap (1 : Fin 4) 3) = penroseChildren kite V := by
  let P := Equiv.swap (1 : Fin 4) 3
  have h0 : P 0 = 0 := by decide
  have h1 : P 1 = 3 := by decide
  have h2 : P 2 = 2 := by decide
  have h3 : P 3 = 1 := by decide
  have hEnds (side : Bool) : penroseLongEndpoints kite (V ∘ P) side = penroseLongEndpoints kite V (!side) := by
    cases kite <;> cases side <;>
      simp only [penroseLongEndpoints, Bool.false_eq_true, if_false, if_true, Bool.not_false, Bool.not_true,
        Function.comp_apply, h0, h1, h3]
  have hBend (side : Bool) : penroseBend kite (V ∘ P) side = penroseBend kite V (!side) := by
    unfold penroseBend
    rw [hEnds]
  have hTip : penroseChildTip kite (V ∘ P) = penroseChildTip kite V := by
    cases kite <;> simp only [penroseChildTip, Bool.false_eq_true, if_false, if_true, Function.comp_apply, h0, h2]
  have hD (side : Bool) : penroseChildDart kite (V ∘ P) side = penroseChildDart kite V (!side) := by
    simp only [penroseChildDart, hEnds, hBend, hTip]
  have hK (side : Bool) : penroseChildKite kite (V ∘ P) side = penroseChildKite kite V (!side) := by
    cases kite
    · simp only [penroseChildKite, Bool.false_eq_true, if_false, Function.comp_apply, h0, hBend, hTip,
        Bool.not_false, Bool.not_true, union_comm]
    · cases side <;> simp only [penroseChildKite, Bool.false_eq_true, if_false, if_true, Function.comp_apply,
        h1, h2, h3, Bool.not_false, Bool.not_true, hBend, hTip]
  have hrange (f g : Bool → Set Plane) (h : ∀ side, f side = g (!side)) : range f = range g := by
    ext R
    constructor
    · rintro ⟨s, rfl⟩
      exact ⟨!s, (h s).symm⟩
    · rintro ⟨s, rfl⟩
      exact ⟨!s, by simpa only [Bool.not_not] using h (!s)⟩
  unfold penroseChildren
  rw [hrange _ _ hK, hrange _ _ hD]

private theorem cartesianSimilarity_add_left (u : Plane) (c s : ℂ) (hn : s ≠ 0) (p : Plane) :
    u + cartesianSimilarity c s hn p = cartesianSimilarity (Complex.equivRealProd.symm u + c) s hn p := by
  rw [cartesianSimilarity_apply, cartesianSimilarity_apply]
  change u + Complex.equivRealProdLm (c + s * Complex.equivRealProd.symm p) = _
  rw [add_assoc, map_add]
  rfl

namespace PenroseStage

theorem fineRegions_translate (S U : PenroseStage) (hshort : S.short = U.short)
    (G : S.next.tiling.Cell) (H : U.next.tiling.Cell) (u : Plane)
    (hreg : (fun p : Plane => u + p) '' (S.next.tiling.tile G).region = (U.next.tiling.tile H).region) :
    (fun R : Set Plane => (fun p : Plane => u + p) '' R) '' penroseFineRegions S.edgeToEdge S.tileChart G =
      penroseFineRegions U.edgeToEdge U.tileChart H := by
  let A := S.coarseChart G
  let B := U.coarseChart H
  let f : Plane ≃ᵃ[ℝ] Plane := AffineEquiv.constVAdd ℝ Plane u
  let F := cartesianSimilarity (Complex.equivRealProd.symm u + A.center) A.scale A.scale_ne
  let K := cartesianSimilarity B.center B.scale B.scale_ne
  have hv (x : Plane) : f (cartesianSimilarity A.center A.scale A.scale_ne x) = F x :=
    cartesianSimilarity_add_left u A.center A.scale A.scale_ne x
  have hnorm : ‖A.scale‖ = ‖B.scale‖ := by rw [A.norm_scale, B.norm_scale, hshort]
  change f '' (cartesianSimilarity A.center A.scale A.scale_ne '' penroseRegion A.kite A.reflected) =
    K '' penroseRegion B.kite B.reflected at hreg
  rw [image_image] at hreg
  simp only [hv] at hreg
  obtain ⟨hk, he⟩ := penrose_charts_recognize_region A.kite A.reflected B.kite B.reflected
    _ _ _ _ A.scale_ne B.scale_ne hnorm hreg
  change (fun R : Set Plane => f '' R) '' penroseFineRegions S.edgeToEdge S.tileChart G =
    penroseFineRegions U.edgeToEdge U.tileChart H
  rw [penroseFineRegions_eq_children _ _ _ A, penroseFineRegions_eq_children _ _ _ B, penroseChildren_affine]
  have hv' : f ∘ (cartesianSimilarity A.center A.scale A.scale_ne ∘ penroseVertex A.kite A.reflected) =
      F ∘ penroseVertex A.kite A.reflected := funext fun i => hv (penroseVertex A.kite A.reflected i)
  rw [hv']
  change penroseChildren A.kite (F ∘ penroseVertex A.kite A.reflected) =
    penroseChildren B.kite (K ∘ penroseVertex B.kite B.reflected)
  rcases he with he | he
  · rw [he, hk]
  · rw [he, penroseChildren_swapWings, hk]

end PenroseStage

namespace PenroseStage

noncomputable def contributes (S : PenroseStage) : (n : ℕ) → S.tiling.Cell → (S.level n).tiling.Cell → Prop
  | 0, i, G => i = G
  | n + 1, i, G => ∃ H : (S.level n).tiling.Cell, S.contributes n i H ∧
      ((S.level n).tiling.tile H).region ∈
        penroseFineRegions (S.level n).edgeToEdge (S.level n).tileChart G

theorem contributes_translate (S : PenroseStage) (n : ℕ)
    (G H : (S.level n).tiling.Cell) (u : Plane)
    (hreg : (fun p : Plane => u + p) '' ((S.level n).tiling.tile G).region = ((S.level n).tiling.tile H).region)
    (i : S.tiling.Cell) (hi : S.contributes n i G) :
    ∃ j : S.tiling.Cell, S.contributes n j H ∧
      (fun p : Plane => u + p) '' (S.tiling.tile i).region = (S.tiling.tile j).region := by
  induction n with
  | zero =>
    change i = G at hi
    subst G
    exact ⟨H, rfl, hreg⟩
  | succ n ih =>
    let L := S.level n
    obtain ⟨G', hG', hmem⟩ := hi
    have hc := L.fineRegions_translate L rfl G H u hreg
    let R := (L.tiling.tile G').region
    have ht : (fun p : Plane => u + p) '' R ∈ penroseFineRegions L.edgeToEdge L.tileChart H := by
      rw [← hc]
      exact mem_image_of_mem _ hmem
    obtain ⟨p, hp, hr⟩ := ht
    obtain ⟨j, hj, hcopy⟩ := ih G' (penroseFinePieceParent L.tileChart p) hr.symm hG'
    exact ⟨j, ⟨penroseFinePieceParent L.tileChart p, hj, ⟨p, hp, rfl⟩⟩, hcopy⟩

theorem fineRegion_mem_of_intersects_interior (S : PenroseStage) (i : S.tiling.Cell) (G : S.next.tiling.Cell)
    {p : Plane} (hi : p ∈ _root_.interior (S.tiling.tile i).region) (hg : p ∈ (S.next.tiling.tile G).region) :
    (S.tiling.tile i).region ∈ penroseFineRegions S.edgeToEdge S.tileChart G := by
  rw [S.next_region] at hg
  obtain ⟨⟨q, hq⟩, hp⟩ := mem_iUnion.mp hg
  have ht : penroseFinePieceRegion S.tileChart q ⊆
      (S.tiling.tile (penroseFinePieceParent S.tileChart q)).region := by
    cases q
    · exact penroseFinePieceRegion_subset_tile S.tileChart _
    · exact penroseFinePieceRegion_subset_tile S.tileChart _
  have he := tile_eq_of_mem_interior_mem hi (ht hp)
  exact ⟨q, hq, congrArg (fun j => (S.tiling.tile j).region) he.symm⟩

private theorem away_from_boundaries_dense (S : PenroseStage) :
    Dense (⋂ a : (Σ n : ℕ, (S.level n).tiling.Cell), (frontier (((S.level a.1).tiling.tile a.2).region))ᶜ) := by
  let _ (n : ℕ) : Countable (S.level n).tiling.Cell := penrose_cell_countable (S.level n).tiling
  apply dense_iInter_of_isOpen (fun _ => isClosed_frontier.isOpen_compl)
  intro a
  rw [dense_iff_closure_eq, closure_compl, interior_frontier (region_isCompact (S.level a.1).tiling a.2).isClosed,
    compl_empty]

theorem exists_contributing_coarse_tile (S : PenroseStage) (n : ℕ) (i : S.tiling.Cell) :
    ∃ G : (S.level n).tiling.Cell, S.contributes n i G ∧
      (_root_.interior (S.tiling.tile i).region ∩ _root_.interior ((S.level n).tiling.tile G).region).Nonempty := by
  have hne : (_root_.interior (S.tiling.tile i).region).Nonempty := by
    apply closure_nonempty_iff.mp
    rw [(S.tiling.tile i).regularRegion]
    exact tile_region_nonempty (S.tiling.tile i)
  obtain ⟨x, havoid, hx⟩ := (away_from_boundaries_dense S).exists_mem_open isOpen_interior hne
  have hchain (m : ℕ) : ∃ G : (S.level m).tiling.Cell,
      S.contributes m i G ∧ x ∈ _root_.interior ((S.level m).tiling.tile G).region := by
    induction m with
    | zero => exact ⟨i, rfl, hx⟩
    | succ m hm =>
      obtain ⟨F, hF, hxF⟩ := hm
      have hall : x ∈ ⋃ (j : (S.level (m + 1)).tiling.Cell), ((S.level (m + 1)).tiling.tile j).region := by
        rw [(S.level (m + 1)).tiling.covers]; trivial
      obtain ⟨G, hG⟩ := mem_iUnion.mp hall
      exact ⟨G, ⟨F, hF, fineRegion_mem_of_intersects_interior (S.level m) F G hxF hG⟩,
        mem_interior_of_mem_of_not_frontier hG (mem_iInter.mp havoid ⟨m+1,G⟩)⟩
  obtain ⟨G, hi, hG⟩ := hchain n
  exact ⟨G, hi, x, hx, hG⟩

theorem tile_copies_of_coarse_patch (S : PenroseStage) (n : ℕ) (A : Set Plane) (u : Plane)
    (hc : ∀ G : (S.level n).tiling.Cell, (((S.level n).tiling.tile G).region ∩ A).Nonempty →
      ∃ H : (S.level n).tiling.Cell,
        (fun x : Plane => u + x) '' ((S.level n).tiling.tile G).region = ((S.level n).tiling.tile H).region)
    (i : S.tiling.Cell) (hi : (S.tiling.tile i).region ⊆ A) :
    ∃ j : S.tiling.Cell, (fun x : Plane => u + x) '' (S.tiling.tile i).region = (S.tiling.tile j).region := by
  obtain ⟨G, hg, x, hx, hX⟩ := S.exists_contributing_coarse_tile n i
  obtain ⟨H, hcopy⟩ := hc G ⟨x, interior_subset hX, hi (interior_subset hx)⟩
  obtain ⟨j, _, hj⟩ := S.contributes_translate n G H u hcopy i hg
  exact ⟨j, hj⟩

end PenroseStage

end MO407222
end MO407222_PenroseSubdivision
section MO407222_PenroseRecurrence

open Set OMA.S_mo_407222

namespace MO407222

namespace PenroseStage

private theorem exists_level_for_radius (S : PenroseStage) {η s : ℝ}
    (hη : 0 < η) (hs : 1 ≤ s) :
    ∃ n : ℕ, s ≤ η * (S.level n).short ∧
      (S.level n).short ≤ max S.short (Real.goldenRatio / η) * s := by
  have hex : ∃ n : ℕ, s ≤ η * (S.level n).short := by
    have hpos := mul_pos hη S.short_pos
    obtain ⟨n, hn⟩ := pow_unbounded_of_one_lt (s / (η * S.short)) Real.one_lt_goldenRatio
    refine ⟨n, ?_⟩
    rw [S.level_short, mul_left_comm]
    exact (div_le_iff₀ hpos).mp hn.le
  refine ⟨Nat.find hex, Nat.find_spec hex, ?_⟩
  cases hn : Nat.find hex with
  | zero =>
    change S.short ≤ _
    exact (le_max_left _ _).trans
      (le_mul_of_one_le_right (S.short_pos.le.trans (le_max_left _ _)) hs)
  | succ m =>
    have hsmall : η * (S.level m).short < s :=
      lt_of_not_ge (Nat.find_min hex (by omega))
    change Real.goldenRatio * (S.level m).short ≤ _
    calc
      _ = (Real.goldenRatio / η) * (η * (S.level m).short) := by field_simp
      _ ≤ (Real.goldenRatio / η) * s :=
        mul_le_mul_of_nonneg_left hsmall.le (div_nonneg Real.goldenRatio_pos.le hη.le)
      _ ≤ _ := mul_le_mul_of_nonneg_right (le_max_right _ _) (zero_le_one.trans hs)

theorem linearlyRepetitive_of_coarse_ball_copies (S : PenroseStage) {η C : ℝ}
    (hη : 0 < η) (hC : 0 ≤ C)
    (copies : ∀ (n : ℕ) (x y : Plane), ∃ u : Plane,
      dist (u + x) y ≤ C * (S.level n).short ∧
      ∀ G : (S.level n).tiling.Cell,
        (((S.level n).tiling.tile G).region ∩ Metric.closedBall x (η * (S.level n).short)).Nonempty →
        ∃ H : (S.level n).tiling.Cell,
          (fun p : Plane => u + p) '' ((S.level n).tiling.tile G).region =
            ((S.level n).tiling.tile H).region) :
    LinearlyRepetitive S.tiling := by
  let L := max S.short (Real.goldenRatio / η)
  have hL : 0 ≤ L := S.short_pos.le.trans (le_max_left _ _)
  refine ⟨2 * (C * L + 1), by nlinarith [mul_nonneg hC hL], ?_⟩
  intro A B s hs hA hBw hBh
  obtain ⟨n, hr, hn⟩ := S.exists_level_for_radius hη hs
  let x : Plane := ((A.left + A.right) / 2, (A.bottom + A.top) / 2)
  let y : Plane := ((B.left + B.right) / 2, (B.bottom + B.top) / 2)
  obtain ⟨u, hu, huCopies⟩ := copies n x y
  have huDist : dist (u + x) y ≤ C * L * s := by
    rw [mul_assoc]
    exact hu.trans (mul_le_mul_of_nonneg_left hn hC)
  rw [Prod.dist_eq, max_le_iff, Real.dist_eq, Real.dist_eq] at huDist
  obtain ⟨hu₁, hu₂⟩ := huDist
  have hw := hA.2.1
  have hh := hA.2.2.2
  unfold Rectangle.width at hw hBw
  unfold Rectangle.height at hh hBh
  refine ⟨u, ?_, ?_⟩
  · change B.left ≤ A.left + u.1 ∧ A.right + u.1 ≤ B.right ∧
      B.bottom ≤ A.bottom + u.2 ∧ A.top + u.2 ≤ B.top
    rw [abs_le] at hu₁ hu₂
    obtain ⟨hu₁l, hu₁r⟩ := hu₁
    obtain ⟨hu₂l, hu₂r⟩ := hu₂
    change -(C * L * s) ≤ u.1 + (A.left + A.right) / 2 - (B.left + B.right) / 2 at hu₁l
    change u.1 + (A.left + A.right) / 2 - (B.left + B.right) / 2 ≤ C * L * s at hu₁r
    change -(C * L * s) ≤ u.2 + (A.bottom + A.top) / 2 - (B.bottom + B.top) / 2 at hu₂l
    change u.2 + (A.bottom + A.top) / 2 - (B.bottom + B.top) / 2 ≤ C * L * s at hu₂r
    exact ⟨by linarith, by linarith, by linarith, by linarith⟩
  · have hA_ball : A.openRegion ⊆ Metric.closedBall x (η * (S.level n).short) := by
      intro p hp
      obtain ⟨⟨hl, hr'⟩, ⟨hb, ht⟩⟩ := hp
      change A.left < p.1 at hl
      change p.1 < A.right at hr'
      change A.bottom < p.2 at hb
      change p.2 < A.top at ht
      rw [Metric.mem_closedBall, Prod.dist_eq, max_le_iff, Real.dist_eq, Real.dist_eq]
      change |p.1 - (A.left + A.right) / 2| ≤ _ ∧ |p.2 - (A.bottom + A.top) / 2| ≤ _
      exact ⟨(abs_le.mpr ⟨by linarith, by linarith⟩).trans hr,
        (abs_le.mpr ⟨by linarith, by linarith⟩).trans hr⟩
    intro i hi
    obtain ⟨j, hj⟩ := S.tile_copies_of_coarse_patch n _ u huCopies i
      (((mem_containedTiles S.tiling A i).mp hi).trans hA_ball)
    exact ⟨j, hj.symm⟩

end PenroseStage

end MO407222
end MO407222_PenroseRecurrence
section MO407222_PenroseOrientation

open Set OMA.S_mo_407222

namespace MO407222

namespace PenroseTileChart

variable {t u : Tile} {short : ℝ} {mark : Plane → Bool}

theorem edge_vector (K : PenroseTileChart t short mark) (a : Fin 4) :
    Complex.equivRealProd.symm (K.affine (penroseVertex K.kite K.reflected (a + 1))) -
      Complex.equivRealProd.symm (K.affine (penroseVertex K.kite K.reflected a)) =
        K.scale * ((penroseEdgeLength a : ℂ) *
          penroseRotation ^ (penroseEdgeTurn K.kite K.reflected a).val) := by
  simp only [affine, cartesianSimilarity_apply, Equiv.symm_apply_apply]
  rw [← penroseEdge_vector]
  ring

theorem scale_eq_mul_pow_of_shared_edge
    (K : PenroseTileChart t short mark) (L : PenroseTileChart u short mark) (a b : Fin 4)
    (he : t.polygon.edgeSet ℝ (K.index a) = u.polygon.edgeSet ℝ (L.index b)) :
    ∃ n : ℕ, L.scale = K.scale * penroseRotation ^ n := by
  let e := (penroseEdgeTurn K.kite K.reflected a).val
  let f := (penroseEdgeTurn L.kite L.reflected b).val
  let l : ℂ := penroseEdgeLength a
  have hl : l ≠ 0 := by
    change ((penroseEdgeLength a : ℝ) : ℂ) ≠ 0
    rw [Complex.ofReal_ne_zero]
    unfold penroseEdgeLength
    split
    · exact Real.goldenRatio_ne_zero
    · exact one_ne_zero
  rw [K.edge_eq, L.edge_eq] at he
  have hlen := penroseChart_edge_length_eq K.kite K.reflected L.kite L.reflected a b
    K.center K.scale L.center L.scale K.scale_ne L.scale_ne
    (K.norm_scale.trans L.norm_scale.symm) he
  have hk := K.edge_vector a
  have hL := L.edge_vector b
  rw [← hlen] at hL
  have hcancel {z : ℂ} (h : K.scale * (l * penroseRotation ^ e) =
      z * (l * penroseRotation ^ f)) : z = K.scale * penroseRotation ^ (e + (10 - f)) := by
    have hf : f ≤ 10 := (penroseEdgeTurn L.kite L.reflected b).isLt.le
    have hunit : penroseRotation ^ f * penroseRotation ^ (10 - f) = 1 := by
      rw [← pow_add, Nat.add_sub_of_le hf, penroseRotation_tenth]
    have hh := congrArg (fun x : ℂ => x * penroseRotation ^ (10 - f)) h
    apply mul_left_cancel₀ hl
    calc
      l * z = z * (l * penroseRotation ^ f) * penroseRotation ^ (10 - f) := by
        calc
          _ = l * z * (penroseRotation ^ f * penroseRotation ^ (10 - f)) := by rw [hunit, mul_one]
          _ = _ := by ring
      _ = _ := by rw [← hh, pow_add]; ring
  obtain ⟨h₁, h₂⟩ | ⟨h₁, h₂⟩ := segment_endpoints
    (K.affine.injective.ne (penroseVertex_adjacent_ne _ _ a))
    (L.affine.injective.ne (penroseVertex_adjacent_ne _ _ b)) he
  · refine ⟨e + (10 - f), hcancel ?_⟩
    rw [← hk, ← hL, h₁, h₂]
  · have hneg : K.scale * (l * penroseRotation ^ e) =
        (-L.scale) * (l * penroseRotation ^ f) := by
      rw [neg_mul, ← hL, ← hk, h₁, h₂, neg_sub]
    refine ⟨e + (10 - f) + 5, ?_⟩
    rw [pow_add, penroseRotation_fifth, ← mul_assoc, mul_neg_one, ← hcancel hneg, neg_neg]

end PenroseTileChart

private theorem edge_triangle {T : PlaneTiling} {i : T.Cell} {short : ℝ} {mark : Plane → Bool}
    (K : PenroseTileChart (T.tile i) short mark) (a : Fin 4) :
    ∃ x : Plane, let p := (T.tile i).polygon (K.index a)
      let q := (T.tile i).polygon (K.index (a + 1))
      ¬ Collinear ℝ ({p, q, x} : Set Plane) ∧
        convexHull ℝ ({p, q, x} : Set Plane) ⊆ (T.tile i).region := by
  let P (j : Fin 4) := (T.tile i).polygon (K.index j)
  have hcorner (j : Fin 4) : ¬ Collinear ℝ ({P j, P (j + 1), P ((j + 1) + 1)} : Set Plane) := by
    have hc := (T.tile i).genuineCorners (K.index j)
    rwa [K.cycle, K.cycle] at hc
  have hhalf (w : Fin 4) (hw : w = 1 ∨ w = 3) :
      convexHull ℝ ({P 0, P w, P 2} : Set Plane) ⊆ (T.tile i).region := by
    simp only [P, K.vertex, ← penroseHalf_image, K.region_eq]
    exact image_mono (penroseHalf_subset_region _ _ hw)
  change ∃ x : Plane, ¬ Collinear ℝ ({P a, P (a + 1), x} : Set Plane) ∧
    convexHull ℝ ({P a, P (a + 1), x} : Set Plane) ⊆ (T.tile i).region
  fin_cases a
  · exact ⟨P 2, hcorner 0, hhalf 1 (Or.inl rfl)⟩
  · have h : ({P 1, P 2, P 0} : Set Plane) = {P 0, P 1, P 2} := by
      ext p
      simp only [mem_insert_iff, mem_singleton_iff]
      tauto
    refine ⟨P 0, ?_⟩
    change ¬ Collinear ℝ ({P 1, P 2, P 0} : Set Plane) ∧
      convexHull ℝ ({P 1, P 2, P 0} : Set Plane) ⊆ (T.tile i).region
    rw [h]
    exact ⟨hcorner 0, hhalf 1 (Or.inl rfl)⟩
  · have h : ({P 2, P 3, P 0} : Set Plane) = {P 0, P 3, P 2} := by
      ext p
      simp only [mem_insert_iff, mem_singleton_iff]
      tauto
    refine ⟨P 0, hcorner 2, ?_⟩
    change convexHull ℝ ({P 2, P 3, P 0} : Set Plane) ⊆ _
    rw [h]
    exact hhalf 3 (Or.inr rfl)
  · have hc : ({P 3, P 0, P 2} : Set Plane) = {P 2, P 3, P 0} := by
      ext p
      simp only [mem_insert_iff, mem_singleton_iff]
      tauto
    refine ⟨P 2, ?_, ?_⟩
    · change ¬ Collinear ℝ ({P 3, P 0, P 2} : Set Plane)
      rw [hc]
      exact hcorner 2
    · change convexHull ℝ ({P 3, P 0, P 2} : Set Plane) ⊆ _
      rw [insert_comm]
      exact hhalf 3 (Or.inr rfl)

theorem penrose_side_mem_interior_union {T : PlaneTiling} {i j : T.Cell} {short : ℝ}
    {mark : Plane → Bool} (K : PenroseTileChart (T.tile i) short mark)
    (L : PenroseTileChart (T.tile j) short mark) (a b : Fin 4)
    (hne : i ≠ j) (he : (T.tile i).polygon.edgeSet ℝ (K.index a) =
      (T.tile j).polygon.edgeSet ℝ (L.index b))
    {z : Plane} (hz : z ∈ (T.tile i).polygon.edgeSet ℝ (K.index a))
    (hz₀ : z ≠ (T.tile i).polygon (K.index a))
    (hz₁ : z ≠ (T.tile i).polygon (K.index (a + 1))) :
    z ∈ _root_.interior ((T.tile i).region ∪ (T.tile j).region) := by
  let p := (T.tile i).polygon (K.index a)
  let q := (T.tile i).polygon (K.index (a + 1))
  let p' := (T.tile j).polygon (L.index b)
  let q' := (T.tile j).polygon (L.index (b + 1))
  have hseg : (T.tile i).polygon.edgeSet ℝ (K.index a) = segment ℝ p q := by
    rw [Polygon.edgeSet, affineSegment_eq_segment, K.cycle]
  have hseg' : (T.tile j).polygon.edgeSet ℝ (L.index b) = segment ℝ p' q' := by
    rw [Polygon.edgeSet, affineSegment_eq_segment, L.cycle]
  have hpq : p ≠ q := (T.tile i).distinctCorners.ne (K.index.injective.ne (by omega))
  have hpq' : p' ≠ q' := (T.tile j).distinctCorners.ne (L.index.injective.ne (by omega))
  obtain ⟨x, hx, hxi⟩ := edge_triangle K a
  obtain ⟨y, hy', hyj'⟩ := edge_triangle L b
  have hy : ¬ Collinear ℝ ({p, q, y} : Set Plane) ∧
      convexHull ℝ ({p, q, y} : Set Plane) ⊆ (T.tile j).region := by
    change ¬ Collinear ℝ ({p', q', y} : Set Plane) at hy'
    change convexHull ℝ ({p', q', y} : Set Plane) ⊆ (T.tile j).region at hyj'
    obtain ⟨h₁, h₂⟩ | ⟨h₁, h₂⟩ := segment_endpoints hpq hpq' (hseg.symm.trans (he.trans hseg'))
    · simpa only [h₁, h₂] using And.intro hy' hyj'
    · simpa only [h₁, h₂, insert_comm q p] using And.intro hy' hyj'
  rw [hseg, ← affineSegment_eq_segment] at hz
  obtain ⟨s, hs, rfl⟩ := hz
  have hs₀ : s ≠ 0 := by
    rintro rfl
    exact hz₀ (AffineMap.lineMap_apply_zero p q)
  have hs₁ : s ≠ 1 := by
    rintro rfl
    exact hz₁ (AffineMap.lineMap_apply_one p q)
  exact two_regions_interior_union_along_edge hpq hx hy.1 hxi hy.2
    (T.disjointInteriors hne) ⟨lt_of_le_of_ne hs.1 hs₀.symm, lt_of_le_of_ne hs.2 hs₁⟩

theorem tile_regions_locallyFinite (T : PlaneTiling) :
    LocallyFinite (fun i => (T.tile i).region) := by
  intro x
  obtain ⟨r, hr⟩ := exists_nat_gt (dist x 0 + 1)
  refine ⟨Metric.ball x 1, Metric.ball_mem_nhds x zero_lt_one, (T.finiteWindows r).subset ?_⟩
  rintro i ⟨p, hp, hpx⟩
  have hpx' := Metric.mem_ball.mp hpx
  exact ⟨p, hp, (mem_windowBox_dist p r).mpr (by linarith [dist_triangle p x 0])⟩

namespace PenroseStage

theorem all_of_closed_under_shared_edges (S : PenroseStage) (P : S.tiling.Cell → Prop)
    (hstep : ∀ (i j : S.tiling.Cell) (a : Fin (S.tiling.tile i).sideCount)
      (b : Fin (S.tiling.tile j).sideCount), P i → i ≠ j →
      (S.tiling.tile i).polygon.edgeSet ℝ a = (S.tiling.tile j).polygon.edgeSet ℝ b → P j)
    {i : S.tiling.Cell} (hi : P i) (j : S.tiling.Cell) : P j := by
  let T := S.tiling
  let _ : Countable T.Cell := penrose_cell_countable T
  let V : Set Plane := ⋃ k : T.Cell, range (T.tile k).polygon.vertices
  have hV : V.Countable := countable_iUnion fun _ => countable_range _
  let U : Set Plane := ⋃ k : {k : T.Cell // P k}, (T.tile k).region
  have hU : IsClosed U :=
    ((tile_regions_locallyFinite T).comp_injective Subtype.val_injective).isClosed_iUnion
      fun k => (region_isCompact T k).isClosed
  have hUI : U ∩ Vᶜ ⊆ _root_.interior U := by
    rintro z ⟨hzU, hzV⟩
    obtain ⟨k, hk⟩ := mem_iUnion.mp hzU
    by_cases hin : z ∈ _root_.interior (T.tile k).region
    · exact interior_mono (subset_iUnion (fun n : {k : T.Cell // P k} => (T.tile n).region) k) hin
    have hf : z ∈ frontier (T.tile k).region := by
      rw [frontier, (region_isCompact T k).isClosed.closure_eq]
      exact ⟨hk, hin⟩
    rw [(T.tile k).boundaryEq, Polygon.boundary] at hf
    obtain ⟨a, ha⟩ := mem_iUnion.mp hf
    obtain ⟨m, b, hm, he⟩ := S.edgeToEdge k a
    let K := S.tileChart k
    let M := S.tileChart m
    let a' := K.index.symm a
    let b' := M.index.symm b
    have hmP := hstep k m a b k.property hm.symm he
    have havoid (n : T.Cell) (c : Fin (T.tile n).sideCount) : z ≠ (T.tile n).polygon c := by
      intro hc
      exact hzV (mem_iUnion.mpr ⟨n, ⟨c, hc.symm⟩⟩)
    have hzint := penrose_side_mem_interior_union K M a' b' hm.symm
      (by simpa [a', b'] using he) (by simpa [a'] using ha)
      (havoid k _) (havoid k _)
    apply interior_mono _ hzint
    exact union_subset (subset_iUnion (fun n : {k : T.Cell // P k} => (T.tile n).region) k)
      (subset_iUnion (fun n : {k : T.Cell // P k} => (T.tile n).region) ⟨m, hmP⟩)
  have hpoint (k : T.Cell) : (Vᶜ ∩ _root_.interior (T.tile k).region).Nonempty := by
    apply (hV.dense_compl ℝ).exists_mem_open isOpen_interior
    apply closure_nonempty_iff.mp
    rw [(T.tile k).regularRegion]
    exact tile_region_nonempty (T.tile k)
  have hdim : 1 < Module.rank ℝ Plane := by
    rw [rank_prod', Module.rank_self, one_add_one_eq_two]
    exact Cardinal.one_lt_two
  have hconn : IsPathConnected Vᶜ := hV.isPathConnected_compl_of_one_lt_rank hdim
  have hcontained : Vᶜ ⊆ _root_.interior U := by
    apply hconn.isConnected.isPreconnected.subset_of_closure_inter_subset isOpen_interior
    · obtain ⟨z, hzV, hzi⟩ := hpoint i
      exact ⟨z, hzV, hUI ⟨mem_iUnion.mpr ⟨⟨i, hi⟩, interior_subset hzi⟩, hzV⟩⟩
    · rintro z ⟨hzU, hzV⟩
      have hzU' : z ∈ U := (closure_minimal interior_subset hU) hzU
      exact hUI ⟨hzU', hzV⟩
  obtain ⟨z, hzV, hzj⟩ := hpoint j
  obtain ⟨k, hzk⟩ := mem_iUnion.mp (interior_subset (hcontained hzV))
  exact (tile_eq_of_mem_interior_mem hzj hzk).symm ▸ k.property

theorem scale_eq_mul_pow (S : PenroseStage) (i j : S.tiling.Cell) :
    ∃ n : Fin 10, (S.tileChart j).scale = (S.tileChart i).scale * penroseRotation ^ n.val := by
  have h : ∃ n : ℕ, (S.tileChart j).scale = (S.tileChart i).scale * penroseRotation ^ n := by
    apply S.all_of_closed_under_shared_edges
      (fun k => ∃ n : ℕ, (S.tileChart k).scale = (S.tileChart i).scale * penroseRotation ^ n)
      ?_ (i := i) ⟨0, by simp⟩
    rintro k l a b ⟨n, hn⟩ - he
    let K := S.tileChart k
    let L := S.tileChart l
    obtain ⟨m, hm⟩ := K.scale_eq_mul_pow_of_shared_edge L (K.index.symm a) (L.index.symm b)
      (by simpa using he)
    exact ⟨n + m, by rw [hm, hn, pow_add, mul_assoc]⟩
  obtain ⟨n, hn⟩ := h
  have hmod : penroseRotation ^ n = penroseRotation ^ (n % 10) := by
    conv_lhs => rw [← Nat.mod_add_div n 10]
    rw [pow_add, pow_mul, penroseRotation_tenth, one_pow, mul_one]
  exact ⟨⟨n % 10, Nat.mod_lt _ (by decide)⟩, hn.trans (congrArg _ hmod)⟩

end PenroseStage

end MO407222
end MO407222_PenroseOrientation
section MO407222_PenroseExact

open Set OMA.S_mo_407222

namespace MO407222

structure PenroseCoord where
  c0 : ℤ
  c1 : ℤ
  c2 : ℤ
  c3 : ℤ
  deriving DecidableEq

namespace PenroseCoord

private theorem rotation_ne_neg_one : penroseRotation ≠ -1 := by
  intro h
  have hr := congrArg Complex.re h
  change Real.goldenRatio / 2 = -1 at hr
  linarith [Real.goldenRatio_pos]

theorem rotation_quartic : penroseRotation ^ 4 =
    penroseRotation ^ 3 - penroseRotation ^ 2 + penroseRotation - 1 := by
  have hn : penroseRotation + 1 ≠ 0 := by
    intro h
    apply rotation_ne_neg_one
    linear_combination h
  apply mul_left_cancel₀ hn
  linear_combination penroseRotation_fifth

theorem goldenRatio_eq_rotation : (Real.goldenRatio : ℂ) =
    1 + penroseRotation ^ 2 - penroseRotation ^ 3 := by
  have hφ : (Real.goldenRatio : ℂ) ^ 2 = Real.goldenRatio + 1 := by
    exact_mod_cast Real.goldenRatio_sq
  linear_combination (penroseRotation + (Real.goldenRatio : ℂ) - 1) * penroseRotation_sq +
    penroseRotation * hφ

instance : Zero PenroseCoord := ⟨⟨0, 0, 0, 0⟩⟩
instance : One PenroseCoord := ⟨⟨1, 0, 0, 0⟩⟩
instance : Add PenroseCoord :=
  ⟨fun x y => ⟨x.c0 + y.c0, x.c1 + y.c1, x.c2 + y.c2, x.c3 + y.c3⟩⟩
instance : Sub PenroseCoord :=
  ⟨fun x y => ⟨x.c0 - y.c0, x.c1 - y.c1, x.c2 - y.c2, x.c3 - y.c3⟩⟩

def rotate (x : PenroseCoord) : PenroseCoord :=
  ⟨-x.c3, x.c0 + x.c3, x.c1 - x.c3, x.c2 + x.c3⟩

private def scaleByInt (i : ℤ) (x : PenroseCoord) : PenroseCoord :=
  ⟨i * x.c0, i * x.c1, i * x.c2, i * x.c3⟩

instance : Mul PenroseCoord :=
  ⟨fun x y => scaleByInt y.c0 x + scaleByInt y.c1 x.rotate +
    scaleByInt y.c2 x.rotate.rotate + scaleByInt y.c3 x.rotate.rotate.rotate⟩

noncomputable def eval (x : PenroseCoord) : ℂ :=
  x.c0 + x.c1 * penroseRotation + x.c2 * penroseRotation ^ 2 + x.c3 * penroseRotation ^ 3

@[simp] theorem eval_zero : eval 0 = 0 := by
  change eval ⟨0, 0, 0, 0⟩ = 0
  simp [eval]

@[simp] theorem eval_one : eval 1 = 1 := by
  change eval ⟨1, 0, 0, 0⟩ = 1
  simp [eval]

@[simp] theorem eval_add (x y : PenroseCoord) : eval (x + y) = eval x + eval y := by
  change eval ⟨x.c0 + y.c0, x.c1 + y.c1, x.c2 + y.c2, x.c3 + y.c3⟩ = _
  simp only [eval, Int.cast_add]
  ring

@[simp] theorem eval_sub (x y : PenroseCoord) : eval (x - y) = eval x - eval y := by
  change eval ⟨x.c0 - y.c0, x.c1 - y.c1, x.c2 - y.c2, x.c3 - y.c3⟩ = _
  simp only [eval, Int.cast_sub]
  ring

@[simp] theorem eval_rotate (x : PenroseCoord) : x.rotate.eval = x.eval * penroseRotation := by
  simp only [eval, rotate, Int.cast_neg, Int.cast_sub, Int.cast_add]
  linear_combination -(x.c3 : ℂ) * rotation_quartic

private theorem eval_scaleByInt (n : ℤ) (x : PenroseCoord) : (scaleByInt n x).eval = n * x.eval := by
  simp only [eval, scaleByInt, Int.cast_mul]
  ring

@[simp] theorem eval_mul (x y : PenroseCoord) : eval (x * y) = eval x * eval y := by
  change eval (scaleByInt y.c0 x + scaleByInt y.c1 x.rotate +
    scaleByInt y.c2 x.rotate.rotate + scaleByInt y.c3 x.rotate.rotate.rotate) = _
  simp only [eval_add, eval_scaleByInt, eval_rotate]
  unfold eval
  ring

def phi : PenroseCoord := ⟨1, 0, 1, -1⟩

def rotation : PenroseCoord := ⟨0, 1, 0, 0⟩

@[simp] theorem eval_phi : phi.eval = (Real.goldenRatio : ℂ) := by
  rw [goldenRatio_eq_rotation]
  simp [phi, eval, sub_eq_add_neg]

@[simp] theorem eval_rotation : rotation.eval = penroseRotation := by simp [rotation, eval]

def vertex (kite : Bool) : Fin 4 → PenroseCoord :=
  ![0, ⟨1, 0, 1, 0⟩, if kite then phi else 1, ⟨1, 0, 0, -1⟩]

theorem eval_vertex (kite : Bool) (i : Fin 4) :
    (vertex kite i).eval = Complex.equivRealProd.symm (penroseVertex kite false i) := by
  fin_cases i
  · exact eval_zero
  · change (⟨1, 0, 1, 0⟩ : PenroseCoord).eval = ⟨penroseWingX, penroseWingY⟩
    simpa [eval, penroseRotation_sq] using penroseRotation_scaled
  · change eval (if kite then phi else 1) = (penroseAxis kite : ℂ)
    cases kite <;> simp [penroseAxis]
  · change (⟨1, 0, 0, -1⟩ : PenroseCoord).eval = ⟨penroseWingX, -penroseWingY⟩
    have hwing : (Real.goldenRatio : ℂ) * ((Real.goldenRatio : ℂ) - penroseRotation) =
        ⟨penroseWingX, -penroseWingY⟩ := by
      rw [mul_sub, penroseRotation_scaled]
      apply Complex.ext
      · change Real.goldenRatio * Real.goldenRatio - 0 * 0 - penroseWingX = penroseWingX
        unfold penroseWingX
        ring
      · simp
    rw [← hwing]
    simp only [eval, Int.cast_one, Int.cast_zero, Int.cast_neg, zero_mul, add_zero, neg_one_mul]
    have hφ : (Real.goldenRatio : ℂ) ^ 2 = Real.goldenRatio + 1 := by
      exact_mod_cast Real.goldenRatio_sq
    linear_combination -hφ - goldenRatio_eq_rotation - penroseRotation_sq

def turn : ℕ → PenroseCoord
  | 0 => 1
  | n + 1 => (turn n).rotate

@[simp] theorem eval_turn (n : ℕ) : (turn n).eval = penroseRotation ^ n := by
  induction n with
  | zero => simp [turn]
  | succ n ih => rw [turn, eval_rotate, ih, pow_succ]

private def phiInv : PenroseCoord := phi - 1
def shrink : ℕ → PenroseCoord
  | 0 => 1
  | n + 1 => shrink n * phiInv

private def along (s p q : PenroseCoord) : PenroseCoord := p + s * (q - p)
private def bendRatio : PenroseCoord := phiInv * phiInv

@[simp] theorem eval_phiInv : phiInv.eval = ((Real.goldenRatio : ℂ)⁻¹) := by
  simp only [phiInv, eval_sub, eval_one, eval_phi]
  have hφ : (Real.goldenRatio : ℂ) ^ 2 = Real.goldenRatio + 1 := by
    exact_mod_cast Real.goldenRatio_sq
  have hf : (Real.goldenRatio : ℂ) ≠ 0 := by exact_mod_cast Real.goldenRatio_ne_zero
  field_simp [hf]
  linear_combination hφ

@[simp] theorem eval_shrink (n : ℕ) : (shrink n).eval = ((Real.goldenRatio : ℂ)⁻¹) ^ n := by
  induction n with
  | zero => simp [shrink]
  | succ n ih => rw [shrink, eval_mul, ih, eval_phiInv, pow_succ]

@[simp] theorem eval_bendRatio : bendRatio.eval = ((1 / Real.goldenRatio ^ 2 : ℝ) : ℂ) := by
  simp [bendRatio, div_eq_mul_inv, pow_two]

noncomputable def point (p : PenroseCoord) : Plane := Complex.equivRealProd p.eval

@[simp] theorem point_vertex (kite : Bool) (i : Fin 4) :
    (vertex kite i).point = penroseVertex kite false i := by
  rw [point, eval_vertex, Equiv.apply_symm_apply]

private theorem point_along (s p q : PenroseCoord) {r : ℝ} (hs : s.eval = (r : ℂ)) :
    (along s p q).point = AffineMap.lineMap p.point q.point r := by
  simp only [along, point, eval_add, eval_mul, eval_sub, hs, AffineMap.lineMap_apply_module]
  apply Prod.ext <;>
    simp [Complex.mul_re, Complex.mul_im, Complex.equivRealProd_apply] <;> ring

private theorem point_opposite (p q w : PenroseCoord) :
    (p - w + along (phi * phi) p q).point = penroseOppositeDartWing p.point q.point w.point := by
  rw [penroseOppositeDartWing, ← point_along (phi * phi) p q (r := 2 * penroseWingX)]
  · simp only [point, eval_add, eval_sub]
    rfl
  · have he : 2 * penroseWingX = Real.goldenRatio * Real.goldenRatio := by
      unfold penroseWingX
      ring
    rw [he, Complex.ofReal_mul, eval_mul, eval_phi]

private def longEnds (kite : Bool) (V : Fin 4 → PenroseCoord) (side : Bool) :
    PenroseCoord × PenroseCoord :=
  let w : Fin 4 := if side then 3 else 1
  if kite then (V 0, V w) else (V w, V 0)

private def bend (kite : Bool) (V : Fin 4 → PenroseCoord) (side : Bool) : PenroseCoord :=
  let e := longEnds kite V side
  along bendRatio e.1 e.2

private def childTip (kite : Bool) (V : Fin 4 → PenroseCoord) : PenroseCoord :=
  if kite then along bendRatio (V 2) (V 0) else V 2

private def childQuad (kite : Bool) (V : Fin 4 → PenroseCoord) (kind side : Bool) :
    Fin 4 → PenroseCoord :=
  let tip := childTip kite V
  if kind then
    let root := if kite then V (if side then 3 else 1) else V 0
    let w₁ := if kite then V 2 else bend false V false
    let w₂ := if kite then bend true V side else bend false V true
    ![root, w₁, tip, w₂]
  else
    let root := (longEnds kite V side).1
    let reflex := bend kite V side
    ![root, tip, reflex, root - tip + along (phi * phi) root reflex]

private theorem point_bend (kite : Bool) (V : Fin 4 → PenroseCoord) (side : Bool) :
    (bend kite V side).point = penroseBend kite (point ∘ V) side := by
  rw [bend, point_along _ _ _ eval_bendRatio]
  cases kite <;> rfl

private theorem point_childTip (kite : Bool) (V : Fin 4 → PenroseCoord) :
    (childTip kite V).point = penroseChildTip kite (point ∘ V) := by
  cases kite
  · rfl
  · exact point_along _ _ _ eval_bendRatio

private noncomputable def quadRegion (V : Fin 4 → Plane) : Set Plane :=
  convexHull ℝ ({V 0, V 1, V 2} : Set Plane) ∪ convexHull ℝ ({V 0, V 3, V 2} : Set Plane)

private theorem quadRegion_child (kite : Bool) (V : Fin 4 → PenroseCoord) (kind side : Bool) :
    quadRegion (point ∘ childQuad kite V kind side) =
      if kind then penroseChildKite kite (point ∘ V) side
      else penroseChildDart kite (point ∘ V) side := by
  cases kind
  · cases kite <;> cases side <;>
      simp [quadRegion, childQuad, penroseChildDart, penroseDartFromVertices, longEnds,
        penroseLongEndpoints, point_opposite, point_bend, point_childTip]
  · cases kite <;> cases side <;>
      simp [quadRegion, childQuad, penroseChildKite, point_bend, point_childTip]

structure TileCode where
  kite : Bool
  center : PenroseCoord
  scale : PenroseCoord
  deriving DecidableEq

namespace TileCode

def corners (T : TileCode) (i : Fin 4) : PenroseCoord :=
  T.center + T.scale * vertex T.kite i

noncomputable def region (T : TileCode) : Set Plane := quadRegion (point ∘ T.corners)

def unitChild (kite kind side : Bool) : TileCode :=
  let V := childQuad kite (vertex kite) kind side
  ⟨kind, V 0, (if kind then phiInv else 1) * (V 2 - V 0)⟩

private theorem unitChild_corners : ∀ (kite kind side : Bool),
    let V := childQuad kite (vertex kite) kind side
    let Q := (unitChild kite kind side).corners
    Q 0 = V 0 ∧ Q 2 = V 2 ∧
      ((Q 1 = V 1 ∧ Q 3 = V 3) ∨ (Q 1 = V 3 ∧ Q 3 = V 1)) := by decide

theorem unitChild_scale : ∀ (kite kind side : Bool), ∃ i : Fin 10,
    (unitChild kite kind side).scale = phiInv * turn i.val := by decide

theorem unitChild_region (kite kind side : Bool) :
    (unitChild kite kind side).region =
      if kind then penroseChildKite kite (penroseVertex kite false) side
      else penroseChildDart kite (penroseVertex kite false) side := by
  have hc : point ∘ vertex kite = penroseVertex kite false := funext (point_vertex kite)
  obtain ⟨h0, h2, hw | hw⟩ := unitChild_corners kite kind side
  · rw [← hc, ← quadRegion_child]
    simp only [region, quadRegion, Function.comp_apply, h0, h2, hw.1, hw.2]
  · rw [← hc, ← quadRegion_child]
    simp only [region, quadRegion, Function.comp_apply, h0, h2, hw.1, hw.2, union_comm]

def unit (kite : Bool) : TileCode := ⟨kite, 0, 1⟩

def child (T : TileCode) (kind side : Bool) : TileCode :=
  let Q := unitChild T.kite kind side
  ⟨Q.kite, T.center + T.scale * Q.center, T.scale * Q.scale⟩

def follow (T : TileCode) (path : List (Bool × Bool)) : TileCode :=
  path.foldl (fun Q b => Q.child b.1 b.2) T

private theorem quadRegion_affine (F : Plane ≃ᵃ[ℝ] Plane) (V : Fin 4 → Plane) :
    F '' quadRegion V = quadRegion (F ∘ V) := by
  have himage (i : Fin 4) :
      F '' convexHull ℝ ({V 0, V i, V 2} : Set Plane) =
        convexHull ℝ ({F (V 0), F (V i), F (V 2)} : Set Plane) := by
    change F.toAffineMap '' convexHull ℝ _ = _
    rw [F.toAffineMap.image_convexHull, image_insert_eq, image_pair]
    rfl
  unfold quadRegion
  rw [image_union, himage, himage]
  rfl

theorem corners_point (T : TileCode) (hs : T.scale.eval ≠ 0) (i : Fin 4) :
    (T.corners i).point =
      cartesianSimilarity T.center.eval T.scale.eval hs (penroseVertex T.kite false i) := by
  simp [corners, point, cartesianSimilarity_apply, eval_vertex]

theorem unit_region (kite : Bool) : (unit kite).region = penroseRegion kite false := by
  have h (i : Fin 4) : ((unit kite).corners i).point = penroseVertex kite false i := by
    simp [corners, unit, point, eval_vertex]
  simp only [region, quadRegion, Function.comp_apply, h]
  rfl

theorem region_eq_image (T : TileCode) (hs : T.scale.eval ≠ 0) :
    T.region = cartesianSimilarity T.center.eval T.scale.eval hs '' penroseRegion T.kite false := by
  change quadRegion (point ∘ T.corners) = _ '' quadRegion (penroseVertex T.kite false)
  rw [quadRegion_affine]
  congr 1
  exact funext (T.corners_point hs)

theorem child_region (T : TileCode) (hs : T.scale.eval ≠ 0) (kind side : Bool) :
    (T.child kind side).region =
      cartesianSimilarity T.center.eval T.scale.eval hs '' (unitChild T.kite kind side).region := by
  rw [region, region, quadRegion_affine]
  congr 1
  funext i
  simp only [Function.comp_apply, child, corners, point, cartesianSimilarity_apply, Equiv.symm_apply_apply,
    eval_add, eval_mul]
  congr 1
  ring

theorem norm_rotation : ‖penroseRotation‖ = 1 := by
  apply (sq_eq_sq₀ (norm_nonneg _) zero_le_one).mp
  rw [← Complex.normSq_eq_norm_sq, penroseRotation_normSq, one_pow]

theorem norm_unitChild_scale (kite kind side : Bool) :
    ‖(unitChild kite kind side).scale.eval‖ = Real.goldenRatio⁻¹ := by
  obtain ⟨i, hi⟩ := unitChild_scale kite kind side
  rw [hi, eval_mul, eval_phiInv, eval_turn, norm_mul, norm_pow, norm_rotation, one_pow,
    mul_one, norm_inv, Complex.norm_real, Real.norm_eq_abs, abs_of_pos Real.goldenRatio_pos]

theorem norm_child_scale (T : TileCode) (kind side : Bool) :
    ‖(T.child kind side).scale.eval‖ = ‖T.scale.eval‖ / Real.goldenRatio := by
  simp [child, norm_unitChild_scale, div_eq_mul_inv]

theorem norm_follow_scale (T : TileCode) (path : List (Bool × Bool)) :
    ‖(T.follow path).scale.eval‖ = ‖T.scale.eval‖ / Real.goldenRatio ^ path.length := by
  induction path generalizing T with
  | nil => simp [follow]
  | cons b path ih =>
    change ‖((T.child b.1 b.2).follow path).scale.eval‖ = _
    rw [ih, norm_child_scale, div_div, List.length_cons, pow_succ']

end TileCode

end PenroseCoord

namespace PenroseStage

open PenroseCoord

theorem exists_tile_of_coded_child (S : PenroseStage) (G : S.next.tiling.Cell)
    (Q : TileCode) (c s : ℂ) (hs : s ≠ 0)
    (hn : ‖s‖ * ‖Q.scale.eval‖ = S.next.short)
    (hQ : cartesianSimilarity c s hs '' Q.region = (S.next.tiling.tile G).region)
    (kind side : Bool) :
    ∃ i : S.tiling.Cell, cartesianSimilarity c s hs '' (Q.child kind side).region =
      (S.tiling.tile i).region := by
  let A := S.coarseChart G
  let F := cartesianSimilarity c s hs
  have hq : Q.scale.eval ≠ 0 := by
    intro h
    rw [h, norm_zero, mul_zero] at hn
    exact S.next.short_pos.ne' hn.symm
  let W := cartesianSimilarity Q.center.eval Q.scale.eval hq
  let E := cartesianSimilarity (c + s * Q.center.eval) (s * Q.scale.eval) (mul_ne_zero hs hq)
  have hEW (p : Plane) : F (W p) = E p := by
    simp only [F, W, E, cartesianSimilarity_apply, Equiv.symm_apply_apply]
    congr 1
    ring
  have hnorm : ‖A.scale‖ = ‖s * Q.scale.eval‖ := by
    rw [norm_mul, hn]
    exact A.norm_scale
  have hr : cartesianSimilarity A.center A.scale A.scale_ne '' penroseRegion A.kite A.reflected =
      E '' penroseRegion Q.kite false := by
    change F '' Q.region = cartesianSimilarity A.center A.scale A.scale_ne ''
      penroseRegion A.kite A.reflected at hQ
    rw [← hQ, Q.region_eq_image hq, image_image]
    exact congrArg (fun f => f '' penroseRegion Q.kite false) (funext hEW)
  obtain ⟨hk, hvertices⟩ := penrose_charts_recognize_region A.kite A.reflected Q.kite false
    A.center A.scale _ _ A.scale_ne (mul_ne_zero hs hq) hnorm hr
  have hchildren : penroseFineRegions S.edgeToEdge S.tileChart G =
      penroseChildren Q.kite (E ∘ penroseVertex Q.kite false) := by
    rw [penroseFineRegions_eq_children _ _ _ A]
    rcases hvertices with he | he
    · rw [he, hk]
    · rw [he, penroseChildren_swapWings, hk]
  have hV : F ∘ (W ∘ penroseVertex Q.kite false) = E ∘ penroseVertex Q.kite false :=
    funext fun i => hEW (penroseVertex Q.kite false i)
  have hunit : (TileCode.unitChild Q.kite kind side).region ∈
      penroseChildren Q.kite (penroseVertex Q.kite false) := by
    rw [TileCode.unitChild_region]
    cases kind
    · exact Or.inr ⟨side, rfl⟩
    · exact Or.inl ⟨side, rfl⟩
  have hmem : F '' (Q.child kind side).region ∈ penroseFineRegions S.edgeToEdge S.tileChart G := by
    rw [hchildren, ← hV, ← penroseChildren_affine, ← penroseChildren_affine, Q.child_region hq]
    exact mem_image_of_mem _ (mem_image_of_mem _ hunit)
  obtain ⟨p, _, hp⟩ := hmem
  exact ⟨penroseFinePieceParent S.tileChart p, hp.symm⟩

theorem exists_tile_of_coded_path (S : PenroseStage) (Q : TileCode) (path : List (Bool × Bool))
    (G : (S.level path.length).tiling.Cell) (c s : ℂ) (hs : s ≠ 0)
    (hn : ‖s‖ * ‖Q.scale.eval‖ = (S.level path.length).short)
    (hQ : cartesianSimilarity c s hs '' Q.region = ((S.level path.length).tiling.tile G).region) :
    ∃ i : S.tiling.Cell, cartesianSimilarity c s hs '' (Q.follow path).region =
      (S.tiling.tile i).region := by
  induction path generalizing Q with
  | nil => exact ⟨G, hQ⟩
  | cons b path ih =>
    let U := S.level path.length
    obtain ⟨H, hH⟩ := U.exists_tile_of_coded_child G Q c s hs hn hQ b.1 b.2
    have hs' : ‖s‖ * ‖(Q.child b.1 b.2).scale.eval‖ = U.short := by
      rw [Q.norm_child_scale, ← mul_div_assoc, hn]
      change Real.goldenRatio * U.short / Real.goldenRatio = U.short
      field_simp [Real.goldenRatio_ne_zero]
    exact ih (Q.child b.1 b.2) H hs' hH

end PenroseStage

end MO407222
end MO407222_PenroseExact
section MO407222_PenroseStarWitness

open Set OMA.S_mo_407222

namespace MO407222
namespace PenroseCoord

structure StarCorner where
  kite : Bool
  vertex : Fin 4
  turn : Fin 10
  deriving DecidableEq

def starShapes : Fin 7 → List StarCorner := ![
  [⟨false, 0, 0⟩, ⟨false, 0, 2⟩, ⟨false, 0, 4⟩, ⟨false, 0, 6⟩, ⟨false, 0, 8⟩],
  [⟨false, 0, 0⟩, ⟨false, 0, 2⟩, ⟨false, 0, 4⟩, ⟨true, 1, 9⟩, ⟨true, 3, 5⟩],
  [⟨false, 0, 0⟩, ⟨true, 1, 5⟩, ⟨true, 1, 9⟩, ⟨true, 3, 1⟩, ⟨true, 3, 5⟩],
  [⟨false, 1, 0⟩, ⟨false, 3, 2⟩, ⟨true, 2, 4⟩, ⟨true, 2, 8⟩],
  [⟨false, 1, 0⟩, ⟨false, 3, 8⟩, ⟨true, 0, 3⟩, ⟨true, 0, 5⟩, ⟨true, 2, 4⟩],
  [⟨false, 2, 0⟩, ⟨true, 1, 4⟩, ⟨true, 3, 6⟩],
  [⟨true, 0, 0⟩, ⟨true, 0, 2⟩, ⟨true, 0, 4⟩, ⟨true, 0, 6⟩, ⟨true, 0, 8⟩]
]

def rotatedStar (shape : Fin 7) (r : Fin 10) : List StarCorner :=
  (starShapes shape).map (fun k => {k with turn := k.turn + r})

private structure Certificate where
  center : PenroseCoord
  words : List ℕ

private def decodeWord (w : ℕ) : List (Bool × Bool) :=
  (List.range 6).map fun i =>
    let d := w / 4 ^ (5 - i) % 4
    (d < 2, d % 2 = 1)

private theorem decodeWord_length (w : ℕ) : (decodeWord w).length = 6 := by
  simp [decodeWord]

private def fromKite : Fin 7 → Fin 10 → Certificate := ![
  ![
    ⟨⟨0, 2, -1, 0⟩, [23, 86, 227, 87, 226]⟩,
    ⟨⟨1, 0, 0, 0⟩, [3635, 1378, 1394, 3619, 3618]⟩,
    ⟨⟨0, 2, -1, 0⟩, [23, 86, 227, 87, 226]⟩,
    ⟨⟨1, 0, 0, 0⟩, [3635, 1378, 1394, 3619, 3618]⟩,
    ⟨⟨0, 2, -1, 0⟩, [23, 86, 227, 87, 226]⟩,
    ⟨⟨1, 0, 0, 0⟩, [3635, 1378, 1394, 3619, 3618]⟩,
    ⟨⟨0, 2, -1, 0⟩, [23, 86, 227, 87, 226]⟩,
    ⟨⟨1, 0, 0, 0⟩, [3635, 1378, 1394, 3619, 3618]⟩,
    ⟨⟨0, 2, -1, 0⟩, [23, 86, 227, 87, 226]⟩,
    ⟨⟨1, 0, 0, 0⟩, [3635, 1378, 1394, 3619, 3618]⟩
  ],
  ![
    ⟨⟨1, -3, 5, -3⟩, [339, 1387, 368, 369, 338]⟩,
    ⟨⟨3, -3, 1, 1⟩, [2131, 3615, 2160, 2161, 2130]⟩,
    ⟨⟨-1, 5, -5, 2⟩, [327, 3603, 3632, 3633, 3602]⟩,
    ⟨⟨0, -1, 3, -2⟩, [391, 3778, 3779, 3808, 3809]⟩,
    ⟨⟨3, -4, 4, -1⟩, [954, 902, 944, 945, 903]⟩,
    ⟨⟨1, 2, -2, 1⟩, [198, 255, 240, 241, 250]⟩,
    ⟨⟨-2, 3, 0, -2⟩, [1362, 1363, 3627, 1392, 1393]⟩,
    ⟨⟨2, -3, 4, -2⟩, [1479, 194, 195, 224, 225]⟩,
    ⟨⟨3, 0, -3, 3⟩, [1386, 1350, 1376, 1377, 1351]⟩,
    ⟨⟨-1, 3, -1, -1⟩, [1354, 1414, 1456, 1457, 1415]⟩
  ],
  ![
    ⟨⟨-1, 0, 4, -4⟩, [1472, 1473, 1476, 1477, 202]⟩,
    ⟨⟨4, -6, 5, -1⟩, [350, 336, 337, 340, 341]⟩,
    ⟨⟨1, 3, -4, 2⟩, [1419, 1408, 1409, 1412, 1413]⟩,
    ⟨⟨-2, 2, 2, -3⟩, [0, 1, 4, 5, 346]⟩,
    ⟨⟨3, -6, 6, -2⟩, [2138, 3776, 3777, 3780, 3781]⟩,
    ⟨⟨3, -1, -1, 2⟩, [911, 80, 81, 84, 85]⟩,
    ⟨⟨-2, 6, -4, 1⟩, [783, 528, 529, 532, 533]⟩,
    ⟨⟨1, -4, 7, -4⟩, [907, 896, 897, 900, 901]⟩,
    ⟨⟨4, -3, 1, 1⟩, [206, 192, 193, 196, 197]⟩,
    ⟨⟨0, 5, -6, 3⟩, [16, 17, 20, 21, 238]⟩
  ],
  ![
    ⟨⟨6, -11, 10, -3⟩, [4, 5, 339, 1387]⟩,
    ⟨⟨1, 5, -8, 5⟩, [368, 369, 3635, 1378]⟩,
    ⟨⟨-5, 7, -1, -3⟩, [86, 87, 84, 85]⟩,
    ⟨⟨4, -8, 8, -3⟩, [3635, 3632, 3633, 3619]⟩,
    ⟨⟨3, 2, -6, 5⟩, [0, 1, 23, 86]⟩,
    ⟨⟨-5, 9, -4, -1⟩, [946, 944, 945, 534]⟩,
    ⟨⟨0, -3, 7, -5⟩, [23, 20, 21, 227]⟩,
    ⟨⟨7, -8, 4, 1⟩, [1479, 1476, 1477, 195]⟩,
    ⟨⟨0, 8, -11, 6⟩, [1350, 1351, 1348, 1349]⟩,
    ⟨⟨-2, 0, 5, -5⟩, [1378, 1376, 1377, 1394]⟩
  ],
  ![
    ⟨⟨3, -5, 5, -2⟩, [1377, 1400, 1362, 1351, 1392]⟩,
    ⟨⟨4, -1, -3, 4⟩, [350, 257, 348, 906, 340]⟩,
    ⟨⟨-2, 5, -3, 0⟩, [1387, 1386, 369, 1384, 1376]⟩,
    ⟨⟨1, -6, 10, -6⟩, [4, 346, 344, 350, 337]⟩,
    ⟨⟨4, -3, 0, 2⟩, [368, 3644, 338, 327, 3633]⟩,
    ⟨⟨-2, 7, -6, 2⟩, [1, 92, 911, 346, 84]⟩,
    ⟨⟨-2, 1, 4, -4⟩, [945, 540, 783, 903, 532]⟩,
    ⟨⟨6, -9, 7, -1⟩, [911, 81, 908, 907, 900]⟩,
    ⟨⟨0, 4, -4, 2⟩, [955, 954, 97, 952, 944]⟩,
    ⟨⟨-3, 5, -1, -2⟩, [20, 238, 236, 1479, 225]⟩
  ],
  ![
    ⟨⟨6, -3, -3, 5⟩, [5, 1387, 1384]⟩,
    ⟨⟨-4, 7, -3, -1⟩, [344, 350, 348]⟩,
    ⟨⟨1, -11, 18, -11⟩, [4, 339, 337]⟩,
    ⟨⟨6, -6, 2, 2⟩, [92, 346, 344]⟩,
    ⟨⟨-5, 15, -14, 5⟩, [1, 86, 84]⟩,
    ⟨⟨-2, -1, 7, -6⟩, [92, 911, 908]⟩,
    ⟨⟨8, -11, 7, 0⟩, [0, 23, 21]⟩,
    ⟨⟨2, 5, -9, 6⟩, [236, 1479, 1477]⟩,
    ⟨⟨-8, 10, -1, -5⟩, [20, 227, 225]⟩,
    ⟨⟨5, -8, 7, -2⟩, [1356, 238, 236]⟩
  ],
  ![
    ⟨⟨3, -3, 2, 0⟩, [0, 5, 16, 21, 1384]⟩,
    ⟨⟨1, -1, 2, -1⟩, [92, 344, 908, 348, 904]⟩,
    ⟨⟨3, -3, 2, 0⟩, [0, 5, 16, 21, 1384]⟩,
    ⟨⟨1, -1, 2, -1⟩, [92, 344, 908, 348, 904]⟩,
    ⟨⟨3, -3, 2, 0⟩, [0, 5, 16, 21, 1384]⟩,
    ⟨⟨1, -1, 2, -1⟩, [92, 344, 908, 348, 904]⟩,
    ⟨⟨3, -3, 2, 0⟩, [0, 5, 16, 21, 1384]⟩,
    ⟨⟨1, -1, 2, -1⟩, [92, 344, 908, 348, 904]⟩,
    ⟨⟨3, -3, 2, 0⟩, [0, 5, 16, 21, 1384]⟩,
    ⟨⟨1, -1, 2, -1⟩, [92, 344, 908, 348, 904]⟩
  ]
]

private def fromDart : Fin 7 → Fin 10 → Certificate := ![
  ![
    ⟨⟨1, 0, 0, 0⟩, [3891, 2594, 2610, 3875, 3874]⟩,
    ⟨⟨0, 2, -2, 1⟩, [23, 86, 227, 87, 226]⟩,
    ⟨⟨1, 0, 0, 0⟩, [3891, 2594, 2610, 3875, 3874]⟩,
    ⟨⟨0, 2, -2, 1⟩, [23, 86, 227, 87, 226]⟩,
    ⟨⟨1, 0, 0, 0⟩, [3891, 2594, 2610, 3875, 3874]⟩,
    ⟨⟨0, 2, -2, 1⟩, [23, 86, 227, 87, 226]⟩,
    ⟨⟨1, 0, 0, 0⟩, [3891, 2594, 2610, 3875, 3874]⟩,
    ⟨⟨0, 2, -2, 1⟩, [23, 86, 227, 87, 226]⟩,
    ⟨⟨1, 0, 0, 0⟩, [3891, 2594, 2610, 3875, 3874]⟩,
    ⟨⟨0, 2, -2, 1⟩, [23, 86, 227, 87, 226]⟩
  ],
  ![
    ⟨⟨0, -1, 3, -2⟩, [2695, 194, 195, 224, 225]⟩,
    ⟨⟨4, -3, 0, 2⟩, [2602, 2566, 2592, 2593, 2567]⟩,
    ⟨⟨-1, 4, -3, 1⟩, [2570, 2054, 2080, 2081, 2055]⟩,
    ⟨⟨-1, 0, 3, -3⟩, [339, 2603, 368, 369, 338]⟩,
    ⟨⟨3, -4, 3, -1⟩, [3155, 3871, 3184, 3185, 3154]⟩,
    ⟨⟨1, 3, -5, 3⟩, [327, 3859, 3888, 3889, 3858]⟩,
    ⟨⟨-1, 1, 1, -2⟩, [391, 4034, 4035, 4064, 4065]⟩,
    ⟨⟨1, -3, 4, -2⟩, [954, 902, 944, 945, 903]⟩,
    ⟨⟨1, 1, -2, 2⟩, [3011, 3055, 3040, 3041, 3010]⟩,
    ⟨⟨-2, 5, -3, 0⟩, [2578, 2579, 2608, 2609, 3883]⟩
  ],
  ![
    ⟨⟨-2, 0, 4, -4⟩, [907, 896, 897, 900, 901]⟩,
    ⟨⟨3, -4, 3, 0⟩, [3018, 192, 193, 196, 197]⟩,
    ⟨⟨2, 2, -5, 4⟩, [16, 17, 20, 21, 238]⟩,
    ⟨⟨-3, 4, 0, -2⟩, [2688, 2689, 2692, 2693, 202]⟩,
    ⟨⟨2, -5, 6, -3⟩, [350, 336, 337, 340, 341]⟩,
    ⟨⟨2, 1, -3, 3⟩, [2143, 2048, 2049, 2052, 2053]⟩,
    ⟨⟨-3, 5, -2, -1⟩, [0, 1, 4, 5, 346]⟩,
    ⟨⟨1, -4, 6, -4⟩, [3162, 4032, 4033, 4036, 4037]⟩,
    ⟨⟨3, -3, 1, 1⟩, [911, 80, 81, 84, 85]⟩,
    ⟨⟨-1, 5, -6, 3⟩, [783, 528, 529, 532, 533]⟩
  ],
  ![
    ⟨⟨5, -9, 8, -2⟩, [2695, 2692, 2693, 195]⟩,
    ⟨⟨4, 2, -8, 7⟩, [2566, 2567, 2564, 2565]⟩,
    ⟨⟨-4, 5, 0, -3⟩, [2594, 2592, 2593, 2610]⟩,
    ⟨⟨2, -8, 11, -6⟩, [4, 5, 339, 2603]⟩,
    ⟨⟨4, 0, -5, 5⟩, [368, 369, 3891, 2594]⟩,
    ⟨⟨-5, 10, -7, 1⟩, [86, 87, 84, 85]⟩,
    ⟨⟨1, -5, 8, -5⟩, [3891, 3888, 3889, 3875]⟩,
    ⟨⟨5, -3, -2, 4⟩, [0, 1, 23, 86]⟩,
    ⟨⟨-4, 10, -9, 3⟩, [946, 944, 945, 534]⟩,
    ⟨⟨-3, 2, 3, -4⟩, [23, 20, 21, 227]⟩
  ],
  ![
    ⟨⟨3, -8, 9, -4⟩, [911, 81, 908, 907, 900]⟩,
    ⟨⟨1, 2, -4, 3⟩, [955, 954, 97, 952, 944]⟩,
    ⟨⟨-3, 7, -5, 1⟩, [20, 238, 236, 2695, 225]⟩,
    ⟨⟨1, -3, 5, -3⟩, [2593, 2616, 2578, 2567, 2608]⟩,
    ⟨⟨5, -5, 1, 2⟩, [350, 257, 348, 906, 340]⟩,
    ⟨⟨-1, 5, -5, 2⟩, [2603, 2602, 369, 2600, 2592]⟩,
    ⟨⟨-3, 0, 6, -6⟩, [4, 346, 344, 350, 337]⟩,
    ⟨⟨4, -5, 3, 0⟩, [368, 3900, 338, 327, 3889]⟩,
    ⟨⟨0, 5, -7, 4⟩, [1, 92, 911, 346, 84]⟩,
    ⟨⟨-4, 5, -1, -2⟩, [945, 540, 783, 903, 532]⟩
  ],
  ![
    ⟨⟨5, -1, -5, 6⟩, [236, 2695, 2693]⟩,
    ⟨⟨-8, 15, -10, 1⟩, [20, 227, 225]⟩,
    ⟨⟨2, -6, 8, -4⟩, [2572, 238, 236]⟩,
    ⟨⟨7, -8, 3, 2⟩, [5, 2603, 2600]⟩,
    ⟨⟨-3, 8, -7, 2⟩, [344, 350, 348]⟩,
    ⟨⟨-6, 0, 11, -11⟩, [4, 339, 337]⟩,
    ⟨⟨5, -8, 6, -1⟩, [92, 346, 344]⟩,
    ⟨⟨0, 10, -15, 9⟩, [1, 86, 84]⟩,
    ⟨⟨-5, 5, 1, -4⟩, [92, 911, 908]⟩,
    ⟨⟨5, -11, 11, -4⟩, [0, 23, 21]⟩
  ],
  ![
    ⟨⟨0, 0, 1, -1⟩, [92, 344, 908, 348, 904]⟩,
    ⟨⟨2, -3, 3, -1⟩, [0, 5, 16, 21, 2600]⟩,
    ⟨⟨0, 0, 1, -1⟩, [92, 344, 908, 348, 904]⟩,
    ⟨⟨2, -3, 3, -1⟩, [0, 5, 16, 21, 2600]⟩,
    ⟨⟨0, 0, 1, -1⟩, [92, 344, 908, 348, 904]⟩,
    ⟨⟨2, -3, 3, -1⟩, [0, 5, 16, 21, 2600]⟩,
    ⟨⟨0, 0, 1, -1⟩, [92, 344, 908, 348, 904]⟩,
    ⟨⟨2, -3, 3, -1⟩, [0, 5, 16, 21, 2600]⟩,
    ⟨⟨0, 0, 1, -1⟩, [92, 344, 908, 348, 904]⟩,
    ⟨⟨2, -3, 3, -1⟩, [0, 5, 16, 21, 2600]⟩
  ]
]

private def certificate (kite : Bool) : Fin 7 → Fin 10 → Certificate :=
  if kite then fromKite else fromDart

private def coefficientSize (p : PenroseCoord) : ℕ :=
  p.c0.natAbs + p.c1.natAbs + p.c2.natAbs + p.c3.natAbs

private theorem norm_eval_le_coefficientSize (p : PenroseCoord) :
    ‖p.eval‖ ≤ (coefficientSize p : ℝ) := by
  calc
    ‖p.eval‖ ≤ ‖(p.c0 : ℂ)‖ + ‖(p.c1 : ℂ) * penroseRotation‖ +
        ‖(p.c2 : ℂ) * penroseRotation ^ 2‖ + ‖(p.c3 : ℂ) * penroseRotation ^ 3‖ := by
      unfold eval
      exact (norm_add_le _ _).trans (add_le_add
        ((norm_add_le _ _).trans (add_le_add (norm_add_le _ _) le_rfl)) le_rfl)
    _ = (coefficientSize p : ℝ) := by
      simp [coefficientSize, Complex.norm_intCast, TileCode.norm_rotation, Nat.cast_natAbs]

private theorem certificate_size_le (kite : Bool) (shape : Fin 7) (r : Fin 10) :
    coefficientSize (certificate kite shape r).center ≤ 41 := by
  cases kite <;> fin_cases shape <;> fin_cases r <;> decide

private def checks (kite : Bool) (shape : Fin 7) (r : Fin 10) : Bool :=
  let cert := certificate kite shape r
  (rotatedStar shape r).all fun k =>
    cert.words.any fun w =>
      let Q := (TileCode.unit kite).follow (decodeWord w)
      decide (Q.kite = k.kite ∧ Q.corners k.vertex = cert.center ∧
        Q.scale = shrink 6 * turn k.turn.val)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 5000000 in
private theorem certificates_valid (kite : Bool) (shape : Fin 7) (r : Fin 10) :
    checks kite shape r = true := by
  cases kite <;> fin_cases shape <;> fin_cases r <;> decide

theorem star_has_coded_paths (kite : Bool) (shape : Fin 7) (r : Fin 10) :
    ∃ p : PenroseCoord, ‖p.eval‖ ≤ 41 ∧ ∀ k ∈ rotatedStar shape r,
      ∃ path : List (Bool × Bool), path.length = 6 ∧
        let Q := (TileCode.unit kite).follow path
        Q.kite = k.kite ∧ Q.corners k.vertex = p ∧ Q.scale = shrink 6 * turn k.turn.val := by
  refine ⟨(certificate kite shape r).center,
    (norm_eval_le_coefficientSize _).trans (by exact_mod_cast certificate_size_le kite shape r), ?_⟩
  intro k hk
  have h := certificates_valid kite shape r
  unfold checks at h
  obtain ⟨w, _, hw⟩ := List.any_eq_true.mp (List.all_eq_true.mp h k hk)
  exact ⟨decodeWord w, decodeWord_length w, of_decide_eq_true hw⟩

noncomputable def StarCorner.regionAt (k : StarCorner) (p s : ℂ) : Set Plane :=
  (fun x => Complex.equivRealProd (p + (s * penroseRotation ^ k.turn.val) *
    (Complex.equivRealProd.symm x -
      Complex.equivRealProd.symm (penroseVertex k.kite false k.vertex)))) ''
    penroseRegion k.kite false

end PenroseCoord

namespace PenroseStage

open PenroseCoord

theorem realizes_coded_star (S : PenroseStage) (G : (S.level 6).tiling.Cell)
    (shape : Fin 7) (r : Fin 10) :
    ∃ p : ℂ, ‖p - ((S.level 6).tileChart G).center‖ ≤ 41 * (S.level 6).short ∧
      ∀ k ∈ rotatedStar shape r, ∃ i : S.tiling.Cell,
      (S.tiling.tile i).region = k.regionAt p
        (((S.level 6).tileChart G).scale * ((Real.goldenRatio : ℂ)⁻¹) ^ 6) := by
  let K := (S.level 6).tileChart G
  let F := K.affine
  obtain ⟨p, hpNorm, hp⟩ := star_has_coded_paths K.kite shape r
  refine ⟨K.center + K.scale * p.eval, ?_, ?_⟩
  · change ‖K.center + K.scale * p.eval - K.center‖ ≤ _
    rw [add_sub_cancel_left, norm_mul, K.norm_scale, mul_comm (41 : ℝ)]
    exact mul_le_mul_of_nonneg_left hpNorm (S.level 6).short_pos.le
  intro k hk
  obtain ⟨path, hl, hkind, hcorner, hscale⟩ := hp k hk
  let Q := (TileCode.unit K.kite).follow path
  have hnorm : ‖K.scale‖ * ‖(TileCode.unit K.kite).scale.eval‖ = (S.level 6).short := by
    simp only [TileCode.unit, eval_one, norm_one, mul_one, K.norm_scale]
  have hroot : F '' (TileCode.unit K.kite).region = ((S.level 6).tiling.tile G).region := by
    rw [TileCode.unit_region, K.region_eq]
    congr 1
    cases K.reflected <;>
      simp [penroseRegion, union_comm]
  have hpath (n : ℕ) (hlen : path.length = n) (H : (S.level n).tiling.Cell)
      (hn : ‖K.scale‖ * ‖(TileCode.unit K.kite).scale.eval‖ = (S.level n).short)
      (hr : F '' (TileCode.unit K.kite).region = ((S.level n).tiling.tile H).region) :
      ∃ i : S.tiling.Cell, F '' Q.region = (S.tiling.tile i).region := by
    subst n
    exact S.exists_tile_of_coded_path (TileCode.unit K.kite) path H K.center K.scale K.scale_ne hn hr
  obtain ⟨i, hi⟩ := hpath 6 hl G hnorm hroot
  let f : ℂ := ((Real.goldenRatio : ℂ)⁻¹) ^ 6
  have hscale' : Q.scale.eval = f * penroseRotation ^ k.turn.val := by
    change Q.scale = _ at hscale
    rw [hscale, eval_mul, eval_shrink, eval_turn]
  have hf : f ≠ 0 := by
    apply pow_ne_zero _ (inv_ne_zero _)
    exact_mod_cast Real.goldenRatio_ne_zero
  have hrot : penroseRotation ≠ 0 := norm_ne_zero_iff.mp (by rw [TileCode.norm_rotation]; exact one_ne_zero)
  have hQne : Q.scale.eval ≠ 0 := by
    rw [hscale']
    exact mul_ne_zero hf (pow_ne_zero _ hrot)
  have hkQ : Q.kite = k.kite := hkind
  have hp' : Q.center.eval + Q.scale.eval *
      Complex.equivRealProd.symm (penroseVertex k.kite false k.vertex) = p.eval := by
    have he := congrArg eval hcorner
    change eval (Q.corners k.vertex) = eval p at he
    simpa only [TileCode.corners, eval_add, eval_mul, eval_vertex, hkQ] using he
  refine ⟨i, ?_⟩
  rw [← hi, Q.region_eq_image hQne, image_image, hkQ]
  unfold StarCorner.regionAt
  congr 1
  funext x
  simp only [F, PenroseTileChart.affine, cartesianSimilarity_apply, Equiv.symm_apply_apply]
  congr 1
  rw [← hp', hscale']
  ring

end PenroseStage
end MO407222
end MO407222_PenroseStarWitness
section MO407222_PenroseLocalRecurrence

open Set OMA.S_mo_407222

namespace MO407222

open PenroseCoord

private theorem rotation_pow_add (a b : Fin 10) :
    penroseRotation ^ (a + b).val = penroseRotation ^ a.val * penroseRotation ^ b.val := by
  rw [← pow_add, Fin.val_add]
  conv_rhs => rw [← Nat.mod_add_div (a.val + b.val) 10]
  rw [pow_add, pow_mul, penroseRotation_tenth, one_pow, mul_one]

private theorem axis_eq_of_regionAt (S : PenroseStage) (i : S.tiling.Cell)
    (k : StarCorner) (p s : ℂ) (hs : ‖s‖ = S.short)
    (h : (S.tiling.tile i).region = k.regionAt p s) :
    (S.tileChart i).scale = s * penroseRotation ^ k.turn.val := by
  let K := S.tileChart i
  let z := s * penroseRotation ^ k.turn.val
  let c := p - z * Complex.equivRealProd.symm (penroseVertex k.kite false k.vertex)
  have hnorm : ‖z‖ = S.short := by
    simp [z, hs, TileCode.norm_rotation]
  have hzne : z ≠ 0 := by
    rw [← norm_ne_zero_iff, hnorm]
    exact S.short_pos.ne'
  let F := cartesianSimilarity c z hzne
  have he : k.regionAt p s = F '' penroseRegion k.kite false := by
    unfold StarCorner.regionAt
    congr 1
    funext x
    simp only [F, cartesianSimilarity_apply, c, z]
    congr 1
    ring
  have hr := K.region_eq.symm.trans (h.trans he)
  obtain ⟨hk, hv⟩ := penrose_charts_recognize_region K.kite K.reflected k.kite false
    K.center K.scale c z K.scale_ne hzne (K.norm_scale.trans hnorm.symm) hr
  have hax (a : Fin 4) (ha : a = 0 ∨ a = 2) :
      K.affine (penroseVertex K.kite K.reflected a) = F (penroseVertex k.kite false a) := by
    rcases hv with hv | hv
    · exact congrFun hv a
    · have hswap : Equiv.swap (1 : Fin 4) 3 a = a := by rcases ha with rfl | rfl <;> decide
      simpa only [Function.comp_apply, hswap, PenroseTileChart.affine, F] using congrFun hv a
  have h0 := congrArg Complex.equivRealProd.symm (hax 0 (Or.inl rfl))
  have h2 := congrArg Complex.equivRealProd.symm (hax 2 (Or.inr rfl))
  have hzero : Complex.equivRealProd.symm 0 = 0 := rfl
  simp only [PenroseTileChart.affine, F, penroseVertex_zero, cartesianSimilarity_apply,
    Equiv.symm_apply_apply, hzero, mul_zero, add_zero] at h0
  simp only [PenroseTileChart.affine, F, penroseVertex_two, cartesianSimilarity_apply,
    Equiv.symm_apply_apply, hk] at h2
  rw [h0] at h2
  have hpos : (penroseAxis k.kite : ℂ) ≠ 0 := by exact_mod_cast (penroseAxis_pos k.kite).ne'
  exact mul_right_cancel₀ hpos (add_left_cancel h2)

private theorem reference_region_norm_le (kite reflected : Bool) {x : Plane}
    (hx : x ∈ penroseRegion kite reflected) :
    ‖Complex.equivRealProd.symm x‖ ≤ Real.goldenRatio := by
  let E := Complex.equivRealProdLm.symm.toLinearMap
  let U := E ⁻¹' Metric.closedBall (0 : ℂ) Real.goldenRatio
  have hU : Convex ℝ U := (convex_closedBall _ _).linear_preimage E
  have hwing : ‖(⟨penroseWingX, penroseWingY⟩ : ℂ)‖ = Real.goldenRatio := by
    rw [← penroseRotation_scaled, norm_mul, Complex.norm_real, Real.norm_eq_abs,
      abs_of_pos Real.goldenRatio_pos, TileCode.norm_rotation, mul_one]
  have hwing' : ‖(⟨penroseWingX, -penroseWingY⟩ : ℂ)‖ = Real.goldenRatio := by
    rw [← hwing]
    apply (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp
    simp only [← Complex.normSq_eq_norm_sq, Complex.normSq_apply]
    ring
  have hcorner (i : Fin 4) : penroseVertex kite reflected i ∈ U := by
    change E (penroseVertex kite reflected i) ∈ Metric.closedBall (0 : ℂ) Real.goldenRatio
    rw [Metric.mem_closedBall, dist_zero_right]
    change ‖Complex.equivRealProd.symm (penroseVertex kite reflected i)‖ ≤ Real.goldenRatio
    fin_cases i
    · change ‖(0 : ℂ)‖ ≤ _
      simpa only [norm_zero] using Real.goldenRatio_pos.le
    · cases reflected
      · exact hwing.le
      · exact hwing'.le
    · change ‖(penroseAxis kite : ℂ)‖ ≤ _
      rw [Complex.norm_real, Real.norm_eq_abs, abs_of_pos (penroseAxis_pos kite)]
      cases kite
      · exact Real.one_lt_goldenRatio.le
      · exact le_rfl
    · cases reflected
      · exact hwing'.le
      · exact hwing.le
  have hhalf (w : Fin 4) : penroseHalf kite reflected w ⊆ U := by
    apply convexHull_min _ hU
    intro p hp
    simp only [mem_insert_iff, mem_singleton_iff] at hp
    rcases hp with rfl | rfl | rfl
    · exact hcorner 0
    · exact hcorner w
    · exact hcorner 2
  rw [penroseRegion_eq_halves] at hx
  have hUmem : E x ∈ Metric.closedBall (0 : ℂ) Real.goldenRatio :=
    union_subset (hhalf 1) (hhalf 3) hx
  rw [Metric.mem_closedBall, dist_zero_right] at hUmem
  exact hUmem

private theorem dist_from_chart_center_le (S : PenroseStage) (i : S.tiling.Cell) (y : ℂ)
    (hy : Complex.equivRealProd y ∈ (S.tiling.tile i).region) :
    ‖y - (S.tileChart i).center‖ ≤ Real.goldenRatio * S.short := by
  let K := S.tileChart i
  rw [K.region_eq] at hy
  obtain ⟨x, hx, he⟩ := hy
  have hcomplex := congrArg Complex.equivRealProd.symm he
  simp only [PenroseTileChart.affine, cartesianSimilarity_apply, Equiv.symm_apply_apply] at hcomplex
  change ‖y - K.center‖ ≤ _
  rw [← hcomplex, add_sub_cancel_left, norm_mul, K.norm_scale, mul_comm Real.goldenRatio S.short]
  exact mul_le_mul_of_nonneg_left (reference_region_norm_le _ _ hx) S.short_pos.le

private theorem star_point_mem (k : StarCorner) (p s : ℂ) :
    Complex.equivRealProd p ∈ k.regionAt p s := by
  have hk : penroseVertex k.kite false k.vertex ∈ penroseRegion k.kite false := by
    let v := penroseVertex k.kite false
    have h₁ : convexHull ℝ ({v 0, v 1, v 2} : Set Plane) ⊆ penroseRegion k.kite false :=
      penroseHalf_subset_region k.kite false (Or.inl rfl)
    have h₃ : convexHull ℝ ({v 0, v 3, v 2} : Set Plane) ⊆ penroseRegion k.kite false :=
      penroseHalf_subset_region k.kite false (Or.inr rfl)
    change v k.vertex ∈ _
    generalize k.vertex = i
    fin_cases i
    · exact h₁ (subset_convexHull ℝ _ (by simp))
    · exact h₁ (subset_convexHull ℝ _ (by simp))
    · exact h₁ (subset_convexHull ℝ _ (by simp))
    · exact h₃ (subset_convexHull ℝ _ (by simp))
  refine ⟨_, hk, ?_⟩
  simp only [sub_self, mul_zero, add_zero]

private theorem star_region_translate (k : StarCorner) (p q s : ℂ) :
    (fun x : Plane => Complex.equivRealProd (q - p) + x) '' k.regionAt p s = k.regionAt q s := by
  unfold StarCorner.regionAt
  rw [image_image]
  congr 1
  funext x
  let z := s * penroseRotation ^ k.turn.val *
    (Complex.equivRealProd.symm x -
      Complex.equivRealProd.symm (penroseVertex k.kite false k.vertex))
  change Complex.equivRealProdLm (q - p) + Complex.equivRealProdLm (p + z) =
    Complex.equivRealProdLm (q + z)
  rw [← map_add]
  congr 1
  ring

namespace PenroseStage

theorem realizes_coded_star_with_axis (S : PenroseStage) (G : (S.level 6).tiling.Cell)
    (base : S.tiling.Cell) (shape : Fin 7) (r : Fin 10) :
    ∃ p : ℂ, ‖p - ((S.level 6).tileChart G).center‖ ≤ 41 * (S.level 6).short ∧
      ∀ k ∈ rotatedStar shape r, ∃ i : S.tiling.Cell,
        (S.tiling.tile i).region = k.regionAt p (S.tileChart base).scale := by
  let K := (S.level 6).tileChart G
  let s : ℂ := K.scale * ((Real.goldenRatio : ℂ)⁻¹) ^ 6
  have hs : ‖s‖ = S.short := by
    simp only [s, norm_mul, norm_pow, norm_inv, Complex.norm_real, Real.norm_eq_abs,
      abs_of_pos Real.goldenRatio_pos, K.norm_scale, S.level_short, inv_pow]
    field_simp [Real.goldenRatio_ne_zero]
  let k₀ : StarCorner := ⟨false, 0, 0⟩
  obtain ⟨p₀, _, hp₀⟩ := S.realizes_coded_star G 0 0
  obtain ⟨j, hj⟩ := hp₀ k₀ (by decide)
  have hjaxis : (S.tileChart j).scale = s := by
    simpa [k₀] using axis_eq_of_regionAt S j k₀ p₀ s hs hj
  obtain ⟨n, hn⟩ := S.scale_eq_mul_pow j base
  rw [hjaxis] at hn
  obtain ⟨p, hp, hp'⟩ := S.realizes_coded_star G shape (r + n)
  refine ⟨p, hp, ?_⟩
  intro k hk
  let l : StarCorner := {k with turn := k.turn + n}
  have hl : l ∈ rotatedStar shape (r + n) := by
    obtain ⟨a, ha, rfl⟩ := List.mem_map.mp hk
    exact List.mem_map.mpr ⟨a, ha, by simp only [l, add_assoc]⟩
  obtain ⟨i, hi⟩ := hp' l hl
  refine ⟨i, hi.trans ?_⟩
  unfold StarCorner.regionAt
  change _ '' penroseRegion k.kite false = _ '' penroseRegion k.kite false
  rw [hn]
  congr 1
  funext x
  simp only [l, rotation_pow_add]
  congr 1
  ring

theorem realizes_coded_star_near (S : PenroseStage) (base : S.tiling.Cell)
    (shape : Fin 7) (r : Fin 10) (y : ℂ) :
    ∃ p : ℂ, ‖p - y‖ ≤ (41 + Real.goldenRatio) * Real.goldenRatio ^ 6 * S.short ∧
      ∀ k ∈ rotatedStar shape r, ∃ i : S.tiling.Cell,
        (S.tiling.tile i).region = k.regionAt p (S.tileChart base).scale := by
  let T := S.level 6
  have hcover : Complex.equivRealProd y ∈ ⋃ i : T.tiling.Cell, (T.tiling.tile i).region := by
    rw [T.tiling.covers]
    exact mem_univ _
  obtain ⟨G, hG⟩ := mem_iUnion.mp hcover
  obtain ⟨p, hp, hstar⟩ := S.realizes_coded_star_with_axis G base shape r
  refine ⟨p, ?_, hstar⟩
  let c := (T.tileChart G).center
  calc
    ‖p - y‖ ≤ ‖p - c‖ + ‖y - c‖ := by
      rw [norm_sub_rev y c]
      simpa only [sub_add_sub_cancel] using (norm_add_le (p - c) (c - y))
    _ ≤ 41 * T.short + Real.goldenRatio * T.short :=
      add_le_add hp (dist_from_chart_center_le T G y hG)
    _ = _ := by
      change 41 * (S.level 6).short + Real.goldenRatio * (S.level 6).short = _
      rw [S.level_short]
      ring

theorem linearlyRepetitive_of_ball_star_cover (S : PenroseStage) {η : ℝ} (hη : 0 < η)
    (hcover : ∀ (n : ℕ) (x : Plane), ∃ (base : (S.level n).tiling.Cell) (p : ℂ)
      (shape : Fin 7) (r : Fin 10), ∀ G : (S.level n).tiling.Cell,
      (((S.level n).tiling.tile G).region ∩ Metric.closedBall x (η * (S.level n).short)).Nonempty →
      ∃ k ∈ rotatedStar shape r, ((S.level n).tiling.tile G).region =
        k.regionAt p ((S.level n).tileChart base).scale) :
    LinearlyRepetitive S.tiling := by
  let A := (41 + Real.goldenRatio) * Real.goldenRatio ^ 6
  have hφ := Real.goldenRatio_pos
  refine S.linearlyRepetitive_of_coarse_ball_copies hη (C := A + 2 * Real.goldenRatio) (by positivity) ?_
  intro n x y
  let T := S.level n
  let X := Complex.equivRealProd.symm x
  let Y := Complex.equivRealProd.symm y
  obtain ⟨base, p, shape, r, hstar⟩ := hcover n x
  obtain ⟨q, hq, hcopies⟩ := T.realizes_coded_star_near base shape r Y
  let u := Complex.equivRealProd (q - p)
  have hX : x ∈ ⋃ G : T.tiling.Cell, (T.tiling.tile G).region := by
    rw [T.tiling.covers]
    exact mem_univ _
  obtain ⟨G, hxG⟩ := mem_iUnion.mp hX
  have hxBall : x ∈ Metric.closedBall x (η * T.short) := Metric.mem_closedBall_self
    (mul_nonneg hη.le T.short_pos.le)
  obtain ⟨k, _, hk⟩ := hstar G ⟨x, hxG, hxBall⟩
  have hpG : Complex.equivRealProd p ∈ (T.tiling.tile G).region := by
    rw [hk]
    exact star_point_mem k p _
  have hxG' : Complex.equivRealProd X ∈ (T.tiling.tile G).region := by
    rw [show Complex.equivRealProd X = x from Equiv.apply_symm_apply _ _]
    exact hxG
  let c := (T.tileChart G).center
  have hXp : ‖X - p‖ ≤ 2 * Real.goldenRatio * T.short := by
    calc
      ‖X - p‖ ≤ ‖X - c‖ + ‖p - c‖ := by
        rw [norm_sub_rev p c]
        simpa only [sub_add_sub_cancel] using norm_add_le (X - c) (c - p)
      _ ≤ _ := by
        linarith [dist_from_chart_center_le T G X hxG', dist_from_chart_center_le T G p hpG]
  refine ⟨u, ?_, ?_⟩
  · rw [dist_eq_norm]
    change ‖Complex.equivRealProdLm (q - p) + Complex.equivRealProdLm X - Complex.equivRealProdLm Y‖ ≤ _
    rw [← map_add, ← map_sub]
    calc
      _ ≤ ‖q - p + X - Y‖ := Complex.equivRealProd_apply_le _
      _ ≤ ‖q - Y‖ + ‖X - p‖ := by
        rw [show q - p + X - Y = (q - Y) + (X - p) by ring]
        exact norm_add_le _ _
      _ ≤ _ := by
        rw [add_mul]
        exact add_le_add hq hXp
  · intro H hH
    obtain ⟨a, ha, haH⟩ := hstar H hH
    obtain ⟨J, hJ⟩ := hcopies a ha
    exact ⟨J, by rw [haH, star_region_translate, ← hJ]⟩

end PenroseStage
end MO407222
end MO407222_PenroseLocalRecurrence
section MO407222_PenroseStarEnumeration

open Set OMA.S_mo_407222

namespace MO407222

theorem penroseRotation_eq_exp :
    penroseRotation = Complex.exp ((↑(Real.pi / 5) : ℂ) * Complex.I) := by
  let z := Complex.exp ((↑(Real.pi / 5) : ℂ) * Complex.I)
  have hRe : penroseRotation.re = z.re := by
    change Real.goldenRatio / 2 = z.re
    rw [show z.re = Real.cos (Real.pi / 5) from Complex.exp_ofReal_mul_I_re _, Real.cos_pi_div_five]
    unfold Real.goldenRatio
    ring
  have hsim : 0 ≤ z.im := by
    rw [show z.im = Real.sin (Real.pi / 5) from Complex.exp_ofReal_mul_I_im _]
    exact Real.sin_nonneg_of_nonneg_of_le_pi (by positivity) (by linarith [Real.pi_pos])
  have hrim : 0 ≤ penroseRotation.im := div_nonneg penroseWingY_pos.le Real.goldenRatio_pos.le
  have hz : Complex.normSq z = 1 := by
    rw [Complex.normSq_eq_norm_sq, Complex.norm_exp_ofReal_mul_I, one_pow]
  have hrot := penroseRotation_normSq
  simp only [Complex.normSq_apply] at hz hrot
  rw [hRe] at hrot
  have hIm : penroseRotation.im = z.im := by
    apply (sq_eq_sq₀ hrim hsim).mp
    nlinarith only [hz, hrot]
  exact Complex.ext hRe hIm

theorem penroseRotation_isPrimitiveRoot : IsPrimitiveRoot penroseRotation 10 := by
  rw [penroseRotation_eq_exp]
  convert Complex.isPrimitiveRoot_exp 10 (by decide) using 2
  push_cast
  ring

theorem penroseRotation_pow_injective :
    Function.Injective (fun k : Fin 10 => penroseRotation ^ k.val) := by
  intro i j h
  exact Fin.ext (penroseRotation_isPrimitiveRoot.pow_inj i.isLt j.isLt h)

namespace PenroseCoord

namespace StarCorner

def firstRay (k : StarCorner) : Fin 10 :=
  penroseEdgeTurn k.kite false (k.vertex - 1) + 5 + k.turn

def lastRay (k : StarCorner) : Fin 10 :=
  penroseEdgeTurn k.kite false k.vertex + k.turn

def width (k : StarCorner) : ℕ :=
  if k.kite then ![2, 2, 4, 2] k.vertex else ![2, 1, 6, 1] k.vertex

def firstShort (k : StarCorner) : Bool := decide (k.vertex = 2 ∨ k.vertex = 3)
def lastShort (k : StarCorner) : Bool := decide (k.vertex = 1 ∨ k.vertex = 2)

def mark (k : StarCorner) : Bool := penroseVertexMark k.kite k.vertex

theorem width_pos (k : StarCorner) : 0 < k.width := by
  obtain ⟨kite, vertex, _⟩ := k
  cases kite <;> fin_cases vertex <;> norm_num [width]

theorem lastRay_eq (k : StarCorner) : k.lastRay = k.firstRay + ⟨k.width % 10, by omega⟩ := by
  obtain ⟨kite, vertex, turn⟩ := k
  cases kite <;> fin_cases vertex <;> fin_cases turn <;> decide

def compatible (a b : StarCorner) : Bool :=
  (a.lastShort == b.firstShort) && (a.mark == b.mark) && (!a.lastShort || a.kite || b.kite)

end StarCorner

private def starts (ray : Fin 10) : List StarCorner :=
  [false, true].flatMap fun kite =>
    (List.finRange 4).map fun vertex =>
      let k : StarCorner := ⟨kite, vertex, 0⟩
      {k with turn := ray - k.firstRay}

private theorem mem_starts (k : StarCorner) : k ∈ starts k.firstRay := by
  obtain ⟨kite, vertex, turn⟩ := k
  apply List.mem_flatMap.mpr
  refine ⟨kite, by cases kite <;> simp, List.mem_map.mpr ?_⟩
  refine ⟨vertex, List.mem_finRange _, ?_⟩
  change (⟨kite, vertex,
    (penroseEdgeTurn kite false (vertex - 1) + 5 + turn) -
      (penroseEdgeTurn kite false (vertex - 1) + 5 + 0)⟩ : StarCorner) = _
  rw [add_zero, add_sub_cancel_left]

private def matchesNext (k : StarCorner) (xs : List StarCorner) : Bool :=
  match xs with
  | [] => true
  | a :: _ => k.compatible a

def MatchedArc (ray : Fin 10) (span : ℕ) : List StarCorner → Prop
  | [] => span = 0
  | k :: rest => k.firstRay = ray ∧ k.width ≤ span ∧ matchesNext k rest = true ∧
      MatchedArc k.lastRay (span - k.width) rest

def matchesCyclicSeam (xs : List StarCorner) : Bool :=
  match xs.getLast?, xs.head? with
  | some a, some b => a.compatible b
  | _, _ => false

private def accepts (previous : Option StarCorner) (xs : List StarCorner) : Bool :=
  match previous with
  | none => true
  | some k => matchesNext k xs

private def arcs : (fuel span : ℕ) → Fin 10 → Option StarCorner → List (List StarCorner)
  | 0, span, _, _ => if span = 0 then [[]] else []
  | fuel + 1, span, ray, previous =>
    if span = 0 then [[]]
    else (starts ray).flatMap fun k =>
      if k.width ≤ span ∧ accepts previous [k] = true then
        (arcs fuel (span - k.width) k.lastRay (some k)).map (k :: ·)
      else []

private theorem mem_arcs {ray : Fin 10} {span fuel : ℕ} {previous : Option StarCorner}
    {xs : List StarCorner} (h : MatchedArc ray span xs) (hf : span ≤ fuel)
    (hp : accepts previous xs = true) : xs ∈ arcs fuel span ray previous := by
  induction xs generalizing ray span fuel previous with
  | nil =>
    change span = 0 at h
    subst span
    cases fuel <;> simp [arcs]
  | cons k rest ih =>
    obtain ⟨hk, hw, hm, hrest⟩ := h
    have ha : accepts previous [k] = true := by cases previous <;> exact hp
    have hpos := k.width_pos
    have hsp : span ≠ 0 := by omega
    subst ray
    cases fuel with
    | zero => omega
    | succ fuel =>
      rw [arcs, if_neg hsp]
      refine List.mem_flatMap.mpr ⟨k, mem_starts k, ?_⟩
      rw [if_pos ⟨hw, ha⟩]
      exact List.mem_map.mpr ⟨rest, ih hrest (by omega) hm, rfl⟩

private def knownShape (xs : List StarCorner) : Bool :=
  (List.finRange 7).any fun g =>
    (List.finRange 10).any fun r => decide (xs.Perm (rotatedStar g r))

set_option maxRecDepth 30000 in
set_option maxHeartbeats 10000000 in
private theorem arcs_known (ray : Fin 10) :
    ((arcs 10 10 ray none).filter matchesCyclicSeam).all knownShape = true := by
  fin_cases ray <;> decide

theorem matchedArc_classification {ray : Fin 10} {xs : List StarCorner}
    (h : MatchedArc ray 10 xs) (hc : matchesCyclicSeam xs = true) :
    ∃ shape : Fin 7, ∃ r : Fin 10, xs.Perm (rotatedStar shape r) := by
  have hx : xs ∈ (arcs 10 10 ray none).filter matchesCyclicSeam :=
    List.mem_filter.mpr ⟨mem_arcs h le_rfl rfl, hc⟩
  have hshape := List.all_eq_true.mp (arcs_known ray) xs hx
  unfold knownShape at hshape
  obtain ⟨shape, _, hshape⟩ := List.any_eq_true.mp hshape
  obtain ⟨r, _, hr⟩ := List.any_eq_true.mp hshape
  exact ⟨shape, r, of_decide_eq_true hr⟩

end PenroseCoord
end MO407222
end MO407222_PenroseStarEnumeration
section MO407222_PenroseStarGeometry

open Set OMA.S_mo_407222

namespace MO407222

namespace PenroseStage

private theorem eq_one_of_mem_interior_union {T : PlaneTiling} {i j k : T.Cell} {p : Plane}
    (hp : p ∈ _root_.interior ((T.tile i).region ∪ (T.tile j).region))
    (hk : p ∈ (T.tile k).region) : k = i ∨ k = j := by
  rw [← (T.tile k).regularRegion] at hk
  obtain ⟨q, hq, hqk⟩ := mem_closure_iff.mp hk _ isOpen_interior hp
  rcases interior_subset hq with hqi | hqj
  · exact Or.inl (tile_eq_of_mem_interior_mem hqk hqi)
  · exact Or.inr (tile_eq_of_mem_interior_mem hqk hqj)

theorem exists_common_corner_of_shared_point (S : PenroseStage) (p : Plane) :
    ∃ v : Plane, ∀ i : S.tiling.Cell, p ∈ (S.tiling.tile i).region →
      v ∈ range (S.tiling.tile i).polygon.vertices := by
  classical
  let T := S.tiling
  by_cases hp : ∀ i : T.Cell, p ∈ (T.tile i).region → p ∈ range (T.tile i).polygon.vertices
  · exact ⟨p, hp⟩
  push Not at hp
  obtain ⟨i, hi, hn⟩ := hp
  let K := S.tileChart i
  by_cases hpi : p ∈ _root_.interior (T.tile i).region
  · refine ⟨(T.tile i).polygon (K.index 0), ?_⟩
    intro k hk
    rw [← tile_eq_of_mem_interior_mem hpi hk]
    exact mem_range_self _
  have hf : p ∈ frontier (T.tile i).region := by
    rw [frontier, (region_isCompact T i).isClosed.closure_eq]
    exact ⟨hi, hpi⟩
  rw [(T.tile i).boundaryEq, Polygon.boundary] at hf
  obtain ⟨a, ha⟩ := mem_iUnion.mp hf
  obtain ⟨j, b, hj, he⟩ := S.edgeToEdge i a
  let L := S.tileChart j
  let a' := K.index.symm a
  let b' := L.index.symm b
  have ha' : p ∈ (T.tile i).polygon.edgeSet ℝ (K.index a') := by simpa [a'] using ha
  have he' : (T.tile i).polygon.edgeSet ℝ (K.index a') =
      (T.tile j).polygon.edgeSet ℝ (L.index b') := by simpa [a', b'] using he
  have hav (a : Fin (T.tile i).sideCount) : p ≠ (T.tile i).polygon a :=
    fun hh => hn ⟨a, hh.symm⟩
  have hpU := penrose_side_mem_interior_union K L a' b' hj.symm he' ha' (hav _) (hav _)
  let v := K.affine (penroseVertex K.kite K.reflected a')
  have hvi : v ∈ range (T.tile i).polygon.vertices := ⟨K.index a', K.vertex a'⟩
  have hvj : v ∈ range (T.tile j).polygon.vertices := by
    rw [K.edge_eq, L.edge_eq] at he'
    obtain ⟨h, _⟩ | ⟨_, h⟩ := segment_endpoints
      (K.affine.injective.ne (penroseVertex_adjacent_ne _ _ a'))
      (L.affine.injective.ne (penroseVertex_adjacent_ne _ _ b')) he'
    · exact ⟨L.index b', (L.vertex b').trans h⟩
    · exact ⟨L.index (b' + 1), (L.vertex (b' + 1)).trans h⟩
  refine ⟨v, fun k hk => ?_⟩
  rcases eq_one_of_mem_interior_union hpU hk with rfl | rfl
  · exact hvi
  · exact hvj

end PenroseStage
end MO407222
end MO407222_PenroseStarGeometry
section MO407222_PenroseCornerSectors

open Set OMA.S_mo_407222

namespace MO407222

namespace PenroseCoord

private theorem rotation_pow_mod (n : ℕ) :
    penroseRotation ^ (n % 10) = penroseRotation ^ n := by
  conv_rhs => rw [← Nat.mod_add_div n 10]
  rw [pow_add, pow_mul, penroseRotation_tenth, one_pow, mul_one]

theorem rotation_fin_add (a b : Fin 10) :
    penroseRotation ^ (a + b).val = penroseRotation ^ a.val * penroseRotation ^ b.val := by
  rw [Fin.val_add, rotation_pow_mod, pow_add]

def asRay (n : ℕ) : Fin 10 := ⟨n % 10, Nat.mod_lt _ (by decide)⟩

theorem rotation_asRay (n : ℕ) : penroseRotation ^ (asRay n).val = penroseRotation ^ n :=
  rotation_pow_mod n

private theorem rotation_ne_zero : penroseRotation ≠ 0 := by
  apply norm_ne_zero_iff.mp
  rw [TileCode.norm_rotation]
  exact one_ne_zero

private theorem rotation_pow_im (n : ℕ) :
    (penroseRotation ^ n).im = Real.sin ((n : ℝ) * (Real.pi / 5)) := by
  rw [penroseRotation_eq_exp, ← Complex.exp_nat_mul]
  convert Complex.exp_ofReal_mul_I_im ((n : ℝ) * (Real.pi / 5)) using 2
  push_cast
  ring

private theorem rotation_pow_im_pos {n : ℕ} (hn : 0 < n) (hn' : n < 5) :
    0 < (penroseRotation ^ n).im := by
  have hp := Real.pi_pos
  have hn₀ : (0 : ℝ) < n := by exact_mod_cast hn
  have hn₅ : (n : ℝ) < 5 := by exact_mod_cast hn'
  rw [rotation_pow_im]
  apply Real.sin_pos_of_pos_of_lt_pi (mul_pos hn₀ (by positivity))
  nlinarith [mul_pos (sub_pos.mpr hn₅) hp]

private theorem rotation_pow_im_nonneg {n : ℕ} (hn : n < 5) :
    0 ≤ (penroseRotation ^ n).im := by
  by_cases h : n = 0
  · simp [h]
  · exact (rotation_pow_im_pos (Nat.pos_of_ne_zero h) hn).le

private theorem conj_rotation_pow_mul {j m : ℕ} (h : j ≤ m) :
    star (penroseRotation ^ j) * penroseRotation ^ m = penroseRotation ^ (m - j) := by
  have hunit : star penroseRotation * penroseRotation = 1 := by
    rw [mul_comm]
    change penroseRotation * (starRingEnd ℂ) penroseRotation = 1
    rw [Complex.mul_conj, penroseRotation_normSq, Complex.ofReal_one]
  calc
    _ = (star penroseRotation * penroseRotation) ^ j * penroseRotation ^ (m - j) := by
      change (starRingEnd ℂ) (penroseRotation ^ j) * penroseRotation ^ m =
        ((starRingEnd ℂ) penroseRotation * penroseRotation) ^ j * penroseRotation ^ (m - j)
      rw [mul_pow, map_pow, mul_assoc, ← pow_add, Nat.add_sub_of_le h]
    _ = _ := by rw [hunit, one_pow, one_mul]

noncomputable def sectorProbe (r : Fin 10) : ℂ :=
  penroseRotation ^ r.val + penroseRotation ^ (r + 1).val

private theorem sectorProbe_shift (f : Fin 10) (j : ℕ) :
    sectorProbe (f + asRay j) =
      penroseRotation ^ f.val * (penroseRotation ^ j + penroseRotation ^ (j + 1)) := by
  rw [sectorProbe, rotation_fin_add, rotation_asRay, rotation_fin_add, rotation_fin_add,
    rotation_asRay, mul_add, pow_succ]
  simp [mul_assoc]

private theorem probe_positive_combination {j m : ℕ} (hjm : j < m) (hm : m < 5) :
    ∃ A B : ℝ, 0 < A ∧ 0 < B ∧
      penroseRotation ^ j + penroseRotation ^ (j + 1) = (A : ℂ) + B * penroseRotation ^ m := by
  let q := penroseRotation ^ m
  let w := penroseRotation ^ j + penroseRotation ^ (j + 1)
  have hq : 0 < q.im := rotation_pow_im_pos (by omega) hm
  have hw : 0 < w.im := add_pos_of_nonneg_of_pos
    (rotation_pow_im_nonneg (by omega)) (rotation_pow_im_pos (by omega) (by omega))
  have hwq : 0 < (star w * q).im := by
    rw [show star w * q = penroseRotation ^ (m - j) + penroseRotation ^ (m - (j + 1)) by
      dsimp only [w, q]
      rw [star_add, add_mul, conj_rotation_pow_mul hjm.le, conj_rotation_pow_mul hjm]]
    exact add_pos_of_pos_of_nonneg (rotation_pow_im_pos (by omega) (by omega))
      (rotation_pow_im_nonneg (by omega))
  let B := w.im / q.im
  let A := w.re - B * q.re
  have hA : A = (star w * q).im / q.im := by
    change w.re - w.im / q.im * q.re = ((starRingEnd ℂ) w * q).im / q.im
    rw [Complex.mul_im, Complex.conj_re, Complex.conj_im]
    field_simp [hq.ne']
    ring
  refine ⟨A, B, lt_of_lt_of_eq (div_pos hwq hq) hA.symm, div_pos hw hq, ?_⟩
  change w = (A : ℂ) + B * q
  apply Complex.ext
  · simp only [Complex.add_re, Complex.ofReal_re, Complex.mul_re, Complex.ofReal_im,
      zero_mul, sub_zero]
    dsimp only [A]
    ring
  · simp only [Complex.add_im, Complex.ofReal_im, Complex.mul_im, Complex.ofReal_re,
      zero_mul, add_zero, zero_add]
    exact (div_mul_cancel₀ _ hq.ne').symm

private theorem triangle_interior_complex {p u v : ℂ} (hu : u ≠ 0) (hv : (v / u).im ≠ 0)
    {a b : ℝ} (ha : 0 < a) (hb : 0 < b) (hab : a + b < 1) :
    Complex.equivRealProd (p + (a : ℂ) * u + (b : ℂ) * v) ∈ _root_.interior
      (convexHull ℝ ({Complex.equivRealProd p, Complex.equivRealProd (p + u),
        Complex.equivRealProd (p + v)} : Set Plane)) := by
  let F := cartesianSimilarity p u hu
  let E := F.toContinuousAffineEquiv.toHomeomorph
  let Y := Complex.equivRealProd (v / u)
  have hFy : F Y = Complex.equivRealProd (p + v) := by
    simp only [F, Y, cartesianSimilarity_apply, Equiv.symm_apply_apply]
    rw [mul_div_cancel₀ _ hu]
  have hF1 : F (1, 0) = Complex.equivRealProd (p + u) := by
    change F (Complex.equivRealProd 1) = _
    simp [F, cartesianSimilarity_apply]
  have hF0 : F 0 = Complex.equivRealProd p := by
    change F (Complex.equivRealProd 0) = _
    simp [F, cartesianSimilarity_apply]
  have htri : E '' convexHull ℝ ({(0 : Plane), (1, 0), Y} : Set Plane) =
      convexHull ℝ ({Complex.equivRealProd p, Complex.equivRealProd (p + u),
        Complex.equivRealProd (p + v)} : Set Plane) := by
    change F.toAffineMap '' convexHull ℝ _ = _
    rw [F.toAffineMap.image_convexHull, image_insert_eq, image_pair]
    change convexHull ℝ ({F 0, F (1, 0), F Y} : Set Plane) = _
    rw [hF0, hF1, hFy]
  have hmem : a • ((1, 0) : Plane) + b • Y ∈ _root_.interior
      (convexHull ℝ ({(0 : Plane), (1, 0), Y} : Set Plane)) := by
    simpa only [Y, Complex.equivRealProd_apply] using
      mem_interior_axis_triangle (d := 1) one_ne_zero hv ha hb hab
  have he : E (a • ((1, 0) : Plane) + b • Y) =
      Complex.equivRealProd (p + (a : ℂ) * u + (b : ℂ) * v) := by
    change F (a • ((1, 0) : Plane) + b • Y) = _
    have h1 : Complex.equivRealProdLm 1 = (1, 0) := rfl
    have hY : Complex.equivRealProdLm (v / u) = Y := rfl
    rw [← h1, ← hY, ← map_smul, ← map_smul, ← map_add]
    change F (Complex.equivRealProd (a • (1 : ℂ) + b • (v / u))) = _
    dsimp only [F]
    rw [cartesianSimilarity_apply, Equiv.symm_apply_apply]
    congr 1
    rw [Complex.real_smul, Complex.real_smul, mul_one, mul_add]
    rw [show u * ((b : ℂ) * (v / u)) = (b : ℂ) * v by
      rw [mul_left_comm, mul_div_cancel₀ _ hu]]
    ring
  rw [← he, ← htri, ← E.image_interior]
  exact mem_image_of_mem _ hmem

theorem triangle_sector_probe (p s : ℂ) (hs : s ≠ 0) (f : Fin 10)
    {m j : ℕ} (hjm : j < m) (hm : m < 5) {l r : ℝ} (hl : 0 < l) (hr : 0 < r) :
    let u := s * (l : ℂ) * penroseRotation ^ f.val
    let v := s * (r : ℂ) * penroseRotation ^ f.val * penroseRotation ^ m
    ∃ δ > 0, ∀ t : ℝ, 0 < t → t < δ →
      Complex.equivRealProd (p + s * (t : ℂ) * sectorProbe (f + asRay j)) ∈ _root_.interior
        (convexHull ℝ ({Complex.equivRealProd p, Complex.equivRealProd (p + u),
          Complex.equivRealProd (p + v)} : Set Plane)) := by
  intro u v
  obtain ⟨A, B, hA, hB, hprobe⟩ := probe_positive_combination hjm hm
  let a := A / l
  let b := B / r
  have ha : 0 < a := div_pos hA hl
  have hb : 0 < b := div_pos hB hr
  have hpos : 0 < a + b := add_pos ha hb
  have hlC : (l : ℂ) ≠ 0 := by exact_mod_cast hl.ne'
  have hrC : (r : ℂ) ≠ 0 := by exact_mod_cast hr.ne'
  have hpow : penroseRotation ^ f.val ≠ 0 := pow_ne_zero _ rotation_ne_zero
  have hu : u ≠ 0 := mul_ne_zero (mul_ne_zero hs hlC) hpow
  have hv : (v / u).im ≠ 0 := by
    have he : v / u = ((r / l : ℝ) : ℂ) * penroseRotation ^ m := by
      dsimp [u, v]
      push_cast
      field_simp [hlC, hs, hpow]
    rw [he, Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im, zero_mul, add_zero]
    exact (mul_pos (div_pos hr hl) (rotation_pow_im_pos (by omega) hm)).ne'
  refine ⟨1 / (a + b), div_pos zero_lt_one hpos, fun t ht ht' => ?_⟩
  have hsum : t * a + t * b < 1 := by
    rw [← mul_add]
    exact (lt_div_iff₀ hpos).mp ht'
  have hvec : s * (t : ℂ) * sectorProbe (f + asRay j) =
      ((t * a : ℝ) : ℂ) * u + ((t * b : ℝ) : ℂ) * v := by
    rw [sectorProbe_shift, hprobe]
    dsimp only [a, b, u, v]
    push_cast
    field_simp [hlC, hrC]
  rw [hvec, ← add_assoc]
  exact triangle_interior_complex hu hv (mul_pos ht ha) (mul_pos ht hb) hsum

private def referenceTurn (kite : Bool) (a b : Fin 4) : Fin 10 :=
  if b = a + 1 then penroseEdgeTurn kite false a
  else if a = b + 1 then penroseEdgeTurn kite false b + 5
  else if a = 0 then 0 else 5

private noncomputable def referenceLength (kite : Bool) (a b : Fin 4) : ℝ :=
  if b = a + 1 then penroseEdgeLength a
  else if a = b + 1 then penroseEdgeLength b
  else penroseAxis kite

private def triangleSide (a b : Fin 4) : Prop :=
  b = a + 1 ∨ a = b + 1 ∨ (a = 0 ∧ b = 2) ∨ (a = 2 ∧ b = 0)

private instance (a b : Fin 4) : Decidable (triangleSide a b) := by
  unfold triangleSide
  infer_instance

private theorem referenceLength_pos (kite : Bool) (a b : Fin 4) :
    0 < referenceLength kite a b := by
  have h (i : Fin 4) : 0 < penroseEdgeLength i := by
    unfold penroseEdgeLength
    split
    · exact Real.goldenRatio_pos
    · exact zero_lt_one
  unfold referenceLength
  split
  · exact h _
  · split
    · exact h _
    · exact penroseAxis_pos kite

private theorem reference_difference (kite : Bool) {a b : Fin 4} (hab : triangleSide a b) :
    Complex.equivRealProd.symm (penroseVertex kite false b) -
      Complex.equivRealProd.symm (penroseVertex kite false a) =
      (referenceLength kite a b : ℂ) * penroseRotation ^ (referenceTurn kite a b).val := by
  by_cases h₁ : b = a + 1
  · subst b
    simpa [referenceLength, referenceTurn] using penroseEdge_vector kite false a
  by_cases h₂ : a = b + 1
  · subst a
    rw [referenceLength, if_neg h₁, if_pos rfl, referenceTurn, if_neg h₁, if_pos rfl, rotation_fin_add]
    have hζ : penroseRotation ^ (5 : Fin 10).val = -1 := penroseRotation_fifth
    rw [hζ, ← mul_assoc, mul_neg_one, ← penroseEdge_vector, neg_sub]
  rcases hab with h | h | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
  · exact (h₁ h).elim
  · exact (h₂ h).elim
  · change (penroseAxis kite : ℂ) - 0 = _ * penroseRotation ^ (0 : ℕ)
    simp [referenceLength]
  · change 0 - (penroseAxis kite : ℂ) = _ * penroseRotation ^ (5 : ℕ)
    simp [referenceLength, penroseRotation_fifth]

private structure HalfSector where
  first : Fin 4
  last : Fin 4
  ray : Fin 10
  width : ℕ
  deriving DecidableEq

private def halfSectors (kite : Bool) (i : Fin 4) : List HalfSector :=
  ![[⟨3, 2, 9, 1⟩, ⟨2, 1, 0, 1⟩],
    [⟨0, 2, 6, if kite then 2 else 1⟩],
    [⟨1, 0, if kite then 3 else 2, if kite then 2 else 3⟩, ⟨0, 3, 5, if kite then 2 else 3⟩],
    [⟨2, 0, if kite then 2 else 3, if kite then 2 else 1⟩]] i

private theorem halfSector_valid : ∀ (kite : Bool) (i : Fin 4), ∀ h ∈ halfSectors kite i,
    triangleSide i h.first ∧ triangleSide i h.last ∧
      referenceTurn kite i h.first = h.ray ∧
      referenceTurn kite i h.last = h.ray + asRay h.width ∧ h.width < 5 ∧
      (({i, h.first, h.last} : Finset (Fin 4)) = {0, 1, 2} ∨
        ({i, h.first, h.last} : Finset (Fin 4)) = {0, 3, 2}) := by decide

private theorem halfSector_covers : ∀ (kite : Bool) (i : Fin 4) (j : Fin 10),
    j.val < (StarCorner.mk kite i 0).width →
      ∃ h ∈ halfSectors kite i, ∃ d : Fin 10, d.val < h.width ∧
        (StarCorner.mk kite i 0).firstRay + j = h.ray + d := by decide

private theorem halfSector_region (kite : Bool) (i : Fin 4) {h : HalfSector}
    (hh : h ∈ halfSectors kite i) :
    convexHull ℝ ({penroseVertex kite false i, penroseVertex kite false h.first,
      penroseVertex kite false h.last} : Set Plane) ⊆ penroseRegion kite false := by
  have hsub (w : Fin 4) (hw : w = 1 ∨ w = 3)
      (he : ({i, h.first, h.last} : Finset (Fin 4)) = {0, w, 2}) :
      convexHull ℝ ({penroseVertex kite false i, penroseVertex kite false h.first,
        penroseVertex kite false h.last} : Set Plane) ⊆ penroseRegion kite false := by
    have he' := congrArg (fun x : Finset (Fin 4) => penroseVertex kite false '' (x : Set (Fin 4))) he
    simp only [Finset.coe_insert, Finset.coe_singleton, image_insert_eq, image_singleton] at he'
    rw [he']
    exact penroseHalf_subset_region kite false hw
  rcases (halfSector_valid kite i h hh).2.2.2.2.2 with h₁ | h₃
  · exact hsub 1 (Or.inl rfl) h₁
  · exact hsub 3 (Or.inr rfl) h₃

namespace StarCorner

def occupies (k : StarCorner) (d : Fin 10) : Prop :=
  ∃ j : Fin 10, j.val < k.width ∧ d = k.firstRay + j

theorem regionAt_image (k : StarCorner) (p s : ℂ) (hs : s ≠ 0) :
    k.regionAt p s =
      cartesianSimilarity (p - (s * penroseRotation ^ k.turn.val) *
        Complex.equivRealProd.symm (penroseVertex k.kite false k.vertex))
        (s * penroseRotation ^ k.turn.val) (mul_ne_zero hs (pow_ne_zero _ rotation_ne_zero)) ''
        penroseRegion k.kite false := by
  unfold regionAt
  congr 1
  funext z
  rw [cartesianSimilarity_apply]
  congr 1
  ring

theorem sector_mem_interior (k : StarCorner) (p s : ℂ) (hs : s ≠ 0) {d : Fin 10}
    (hd : k.occupies d) :
    ∃ δ > 0, ∀ t : ℝ, 0 < t → t < δ →
      Complex.equivRealProd (p + s * (t : ℂ) * sectorProbe d) ∈ _root_.interior (k.regionAt p s) := by
  obtain ⟨j, hj, rfl⟩ := hd
  let V := penroseVertex k.kite false
  obtain ⟨h, hh, j', hj', hstep⟩ := halfSector_covers k.kite k.vertex j hj
  obtain ⟨hfirst, hlast, hfturn, hlturn, hwidth, _⟩ := halfSector_valid k.kite k.vertex h hh
  let f := k.turn + h.ray
  have hj'Eq : asRay j'.val = j' := by
    apply Fin.ext
    exact Nat.mod_eq_of_lt j'.isLt
  have hdEq : k.firstRay + j = f + asRay j'.val := by
    rw [hj'Eq, show k.firstRay + j = k.turn + ((StarCorner.mk k.kite k.vertex 0).firstRay + j) by
      simp [firstRay, add_comm, add_left_comm], hstep, ← add_assoc]
  let l := referenceLength k.kite k.vertex h.first
  let r := referenceLength k.kite k.vertex h.last
  obtain ⟨δ, hδ, hprobe⟩ := triangle_sector_probe p s hs f hj' hwidth
    (referenceLength_pos k.kite k.vertex h.first) (referenceLength_pos k.kite k.vertex h.last)
  rw [hdEq]
  refine ⟨δ, hδ, fun t ht ht' => interior_mono ?_ (hprobe t ht ht')⟩
  rw [k.regionAt_image p s hs]
  let z := s * penroseRotation ^ k.turn.val
  let c := p - z * Complex.equivRealProd.symm (V k.vertex)
  let F := cartesianSimilarity c z (mul_ne_zero hs (pow_ne_zero _ rotation_ne_zero))
  let a := s * (l : ℂ) * penroseRotation ^ f.val
  let b := s * (r : ℂ) * penroseRotation ^ f.val * penroseRotation ^ h.width
  change convexHull ℝ ({Complex.equivRealProd p, Complex.equivRealProd (p + a),
    Complex.equivRealProd (p + b)} : Set Plane) ⊆ F '' _
  have hF (u : Fin 4) : F (V u) = Complex.equivRealProd
      (p + z * (Complex.equivRealProd.symm (V u) - Complex.equivRealProd.symm (V k.vertex))) := by
    dsimp only [F]
    rw [cartesianSimilarity_apply]
    congr 1
    dsimp only [c]
    ring
  have hFa : F (V k.vertex) = Complex.equivRealProd p := by rw [hF, sub_self, mul_zero, add_zero]
  have hFb : F (V h.first) = Complex.equivRealProd (p + a) := by
    rw [hF, reference_difference k.kite hfirst, hfturn]
    congr 1
    dsimp only [a, f, z, l]
    rw [rotation_fin_add]
    ring
  have hFc : F (V h.last) = Complex.equivRealProd (p + b) := by
    rw [hF, reference_difference k.kite hlast, hlturn]
    congr 1
    dsimp only [b, f, z, r]
    rw [rotation_fin_add, rotation_fin_add, rotation_asRay]
    ring
  rw [← hFa, ← hFb, ← hFc]
  have he : F '' convexHull ℝ ({V k.vertex, V h.first, V h.last} : Set Plane) =
      convexHull ℝ ({F (V k.vertex), F (V h.first), F (V h.last)} : Set Plane) := by
    change F.toAffineMap '' convexHull ℝ _ = _
    rw [F.toAffineMap.image_convexHull, image_insert_eq, image_pair]
    rfl
  rw [← he]
  exact image_mono (halfSector_region k.kite k.vertex hh)

end StarCorner

end PenroseCoord
end MO407222
end MO407222_PenroseCornerSectors
section MO407222_PenroseVertexCycles

namespace MO407222
namespace PenroseCoord

private theorem asRay_add (a b : ℕ) : asRay (a + b) = asRay a + asRay b := by
  apply Fin.ext
  exact Nat.add_mod a b 10

private theorem asRay_val (a : Fin 10) : asRay a.val = a := by
  apply Fin.ext
  exact Nat.mod_eq_of_lt a.isLt

private theorem asRay_ten : asRay 10 = 0 := by decide

private theorem StarCorner.width_lt_ten (k : StarCorner) : k.width < 10 := by
  obtain ⟨kite, vertex, _⟩ := k
  cases kite <;> fin_cases vertex <;> norm_num [width]

private theorem StarCorner.occupies_offset (k : StarCorner) {n : ℕ} (hn : n < k.width) :
    k.occupies (k.firstRay + asRay n) := by
  refine ⟨asRay n, ?_, rfl⟩
  change n % 10 < k.width
  rwa [Nat.mod_eq_of_lt (hn.trans k.width_lt_ten)]

private theorem StarCorner.occupies_first (k : StarCorner) : k.occupies k.firstRay :=
  ⟨0, k.width_pos, (add_zero _).symm⟩

theorem corner_cycle_classification (A : Set StarCorner) {root : StarCorner} (hr : root ∈ A)
    (hdisj : ∀ ⦃a b : StarCorner⦄, a ∈ A → b ∈ A →
      ∀ d : Fin 10, a.occupies d → b.occupies d → a = b)
    (hnext : ∀ ⦃a : StarCorner⦄, a ∈ A →
      ∃ b ∈ A, a.lastRay = b.firstRay ∧ a.compatible b = true) :
    ∃ shape : Fin 7, ∃ r : Fin 10, ∀ k ∈ A, k ∈ rotatedStar shape r := by
  let f := root.firstRay
  have hbuild (fuel : ℕ) (n : ℕ) (k : StarCorner)
      (hfuel : 10 - n ≤ fuel) (hn : n < 10) (hk : k ∈ A) (hfirst : k.firstRay = f + asRay n) :
      ∃ xs : List StarCorner, MatchedArc k.firstRay (10 - n) (k :: xs) ∧
        (∃ last, (k :: xs).getLast? = some last ∧ last.compatible root = true) ∧
        ∀ t : ℕ, n ≤ t → t < 10 → ∃ c ∈ k :: xs, c ∈ A ∧ c.occupies (f + asRay t) := by
    induction fuel generalizing n k with
    | zero => omega
    | succ fuel ih =>
      have hw : k.width ≤ 10 - n := by
        by_contra hwide
        have hn₀ : n ≠ 0 := by
          intro hn₀
          subst n
          exact hwide (by simpa using k.width_lt_ten.le)
        have hocc := k.occupies_offset (n := 10 - n) (by omega)
        rw [hfirst, add_assoc, ← asRay_add, Nat.add_sub_of_le hn.le, asRay_ten, add_zero] at hocc
        have he := hdisj hk hr f hocc root.occupies_first
        have hzero : asRay n = 0 := by
          apply add_left_cancel (a := f)
          rw [add_zero, ← hfirst, he]
        exact hn₀ (by simpa [asRay, Nat.mod_eq_of_lt hn] using congrArg Fin.val hzero)
      have hlast : k.lastRay = f + asRay (n + k.width) := by
        have he : k.lastRay = k.firstRay + asRay k.width := k.lastRay_eq
        rw [he, hfirst, asRay_add, add_assoc]
      have hslot (t : ℕ) (ht₀ : n ≤ t) (ht₁ : t < n + k.width) : k.occupies (f + asRay t) := by
        have hocc := k.occupies_offset (n := t - n) (by omega)
        rwa [hfirst, add_assoc, ← asRay_add, Nat.add_sub_of_le ht₀] at hocc
      obtain ⟨l, hl, hlfirst, hkl⟩ := hnext hk
      have hwpos := k.width_pos
      have hlFirst : l.firstRay = f + asRay (n + k.width) := hlfirst.symm.trans hlast
      by_cases hfull : n + k.width = 10
      · have he : l = root := by
          have hlOcc := l.occupies_first
          rw [hlFirst, hfull, asRay_ten, add_zero] at hlOcc
          exact hdisj hl hr f hlOcc root.occupies_first
        refine ⟨[], ⟨rfl, hw, rfl, ?_⟩, ⟨k, rfl, he ▸ hkl⟩, ?_⟩
        · show 10 - n - k.width = 0
          omega
        · exact fun t ht ht' => ⟨k, by simp, hk, hslot t ht (by omega)⟩
      · obtain ⟨xs, ha, ⟨last, hlast', hkroot⟩, hc⟩ :=
          ih (n + k.width) l (by omega) (by omega) hl hlFirst
        refine ⟨l :: xs, ⟨rfl, hw, hkl, ?_⟩, ⟨last, ?_, hkroot⟩, ?_⟩
        · rw [hlfirst, show 10 - n - k.width = 10 - (n + k.width) by omega]
          exact ha
        · simpa using hlast'
        · intro t ht ht'
          by_cases ht'' : t < n + k.width
          · exact ⟨k, by simp, hk, hslot t ht ht''⟩
          · obtain ⟨a, ha', haA, hot⟩ := hc t (by omega) ht'
            exact ⟨a, List.mem_cons_of_mem _ ha', haA, hot⟩
  obtain ⟨xs, ha, ⟨last, hlast, hl⟩, hc⟩ := hbuild 10 0 root (by decide) (by decide) hr
    (by simp [f, asRay])
  have hseam : matchesCyclicSeam (root :: xs) = true := by
    simpa [matchesCyclicSeam, hlast] using hl
  obtain ⟨shape, r, hperm⟩ := matchedArc_classification ha hseam
  refine ⟨shape, r, fun k hk => hperm.mem_iff.mp ?_⟩
  let n := (k.firstRay - f).val
  have hdir : f + asRay n = k.firstRay := by
    dsimp only [n]
    rw [asRay_val, add_comm, sub_add_cancel]
  obtain ⟨a, ha', haA, hot⟩ := hc n (Nat.zero_le _) (Fin.isLt _)
  rw [hdir] at hot
  have he : a = k := hdisj haA hk k.firstRay hot k.occupies_first
  exact he ▸ ha'

end PenroseCoord
end MO407222
end MO407222_PenroseVertexCycles
section MO407222_PenroseVertexStars

open Set OMA.S_mo_407222

namespace MO407222

private def normalizedPermutation (reflected : Bool) : Fin 4 ≃ Fin 4 :=
  if reflected then Equiv.swap 1 3 else Equiv.refl _

private theorem normalized_reference (kite reflected : Bool) (i : Fin 4) :
    penroseVertex kite reflected (normalizedPermutation reflected i) = penroseVertex kite false i := by
  cases reflected <;> fin_cases i <;> rfl

private theorem normalized_mark : ∀ (kite reflected : Bool) (i : Fin 4),
    penroseVertexMark kite (normalizedPermutation reflected i) = penroseVertexMark kite i := by decide

private theorem normalizedPermutation_next : ∀ i : Fin 4,
    normalizedPermutation true (i + 1) + 1 = normalizedPermutation true i := by decide

namespace PenroseTileChart

variable {t : Tile} {short : ℝ} {mark : Plane → Bool}

def normalIndex (K : PenroseTileChart t short mark) : Fin 4 ≃ Fin t.sideCount :=
  (normalizedPermutation K.reflected).trans K.index

noncomputable def normalPoint (K : PenroseTileChart t short mark) (a : Fin 4) : Plane :=
  K.affine (penroseVertex K.kite false a)

theorem normal_vertex (K : PenroseTileChart t short mark) (a : Fin 4) :
    t.polygon (K.normalIndex a) = K.normalPoint a := by
  change t.polygon (K.index (normalizedPermutation K.reflected a)) = _
  rw [K.vertex, normalized_reference]
  rfl

private theorem normal_mark (K : PenroseTileChart t short mark) (a : Fin 4) :
    mark (K.normalPoint a) = penroseVertexMark K.kite a := by
  rw [← K.normal_vertex]
  change mark (t.polygon (K.index (normalizedPermutation K.reflected a))) = _
  rw [K.marks, normalized_mark]

private theorem normalPoint_ne (K : PenroseTileChart t short mark) (a : Fin 4) :
    K.normalPoint a ≠ K.normalPoint (a + 1) :=
  K.affine.injective.ne (penroseVertex_adjacent_ne _ _ a)

theorem region_eq_normal {T : PlaneTiling} {i : T.Cell}
    (K : PenroseTileChart (T.tile i) short mark) :
    (T.tile i).region = K.affine '' penroseRegion K.kite false := by
  rw [K.region_eq]
  congr 1
  cases K.reflected <;> simp [penroseRegion, union_comm]

private def normalSide (K : PenroseTileChart t short mark) (a : Fin 4) : Fin t.sideCount :=
  if K.reflected then K.normalIndex (a + 1) else K.normalIndex a

private theorem normalSide_surj (K : PenroseTileChart t short mark) : Function.Surjective K.normalSide := by
  intro b
  cases h : K.reflected
  · exact ⟨K.normalIndex.symm b, by simp [normalSide, h]⟩
  · exact ⟨K.normalIndex.symm b - 1, by simp [normalSide, h]⟩

private theorem normal_edge (K : PenroseTileChart t short mark) (a : Fin 4) :
    t.polygon.edgeSet ℝ (K.normalSide a) = segment ℝ (K.normalPoint a) (K.normalPoint (a + 1)) := by
  cases h : K.reflected
  · simp [normalSide, h]
    change t.polygon.edgeSet ℝ (K.index (normalizedPermutation K.reflected a)) = _
    rw [K.edge_eq, normalized_reference]
    simp only [h, normalizedPermutation, Bool.false_eq_true, if_false, Equiv.refl_apply, normalPoint]
  · simp [normalSide, h]
    change t.polygon.edgeSet ℝ (K.index (normalizedPermutation K.reflected (a + 1))) = _
    rw [K.edge_eq, normalized_reference]
    have hcycle : normalizedPermutation K.reflected (a + 1) + 1 =
        normalizedPermutation K.reflected a := by simpa only [h] using normalizedPermutation_next a
    rw [hcycle, normalized_reference, segment_symm]
    rfl

private theorem normal_vector (K : PenroseTileChart t short mark) (a : Fin 4) :
    Complex.equivRealProd.symm (K.normalPoint (a + 1)) -
      Complex.equivRealProd.symm (K.normalPoint a) =
      K.scale * ((penroseEdgeLength a : ℂ) * penroseRotation ^ (penroseEdgeTurn K.kite false a).val) := by
  simp only [normalPoint, affine, cartesianSimilarity_apply, Equiv.symm_apply_apply]
  rw [← penroseEdge_vector]
  ring

private theorem normalSide_raw_short (K : PenroseTileChart t short mark) {a : Fin 4}
    (ha : a = 1 ∨ a = 2) : K.index.symm (K.normalSide a) = 1 ∨ K.index.symm (K.normalSide a) = 2 := by
  cases h : K.reflected <;> rcases ha with rfl | rfl <;>
    simp [normalSide, normalIndex, h, normalizedPermutation]
  all_goals decide

end PenroseTileChart

namespace PenroseCoord

private theorem StarCorner.firstShort_iff (k : StarCorner) :
    k.firstShort = true ↔ penroseEdgeLength (k.vertex - 1) = 1 := by
  rw [penroseEdgeLength_eq_one_iff]
  simp only [StarCorner.firstShort, decide_eq_true_eq]
  exact (show ∀ a : Fin 4, a = 2 ∨ a = 3 ↔ (a - 1) = 1 ∨ (a - 1) = 2 by decide) k.vertex

private theorem StarCorner.lastShort_iff (k : StarCorner) :
    k.lastShort = true ↔ penroseEdgeLength k.vertex = 1 := by
  rw [penroseEdgeLength_eq_one_iff]
  simp [StarCorner.lastShort]

private theorem StarCorner.occupies_last_unit (k : StarCorner) : k.occupies (k.lastRay - 1) := by
  have hm : k.width ≤ 6 := by
    obtain ⟨kite, vertex, _⟩ := k
    cases kite <;> fin_cases vertex <;> norm_num [StarCorner.width]
  have hp := k.width_pos
  refine ⟨⟨k.width - 1, by omega⟩, ?_, ?_⟩
  · change k.width - 1 < k.width
    omega
  rw [k.lastRay_eq, add_sub_assoc]
  congr 1
  apply Fin.ext
  rw [Fin.val_sub]
  change (10 - 1 + k.width % 10) % 10 = k.width - 1
  omega

variable (S : PenroseStage) (base : S.tiling.Cell)

private def HasCorner (p : ℂ) (i : S.tiling.Cell) (k : StarCorner) : Prop :=
  k.kite = (S.tileChart i).kite ∧
  (S.tileChart i).scale = (S.tileChart base).scale * penroseRotation ^ k.turn.val ∧
  (S.tileChart i).normalPoint k.vertex = Complex.equivRealProd p

private theorem hasCorner_at (p : ℂ) (i : S.tiling.Cell) (a : Fin 4)
    (hp : (S.tileChart i).normalPoint a = Complex.equivRealProd p) :
    ∃ k : StarCorner, k.vertex = a ∧ HasCorner S base p i k := by
  obtain ⟨r, hr⟩ := S.scale_eq_mul_pow base i
  exact ⟨⟨(S.tileChart i).kite, a, r⟩, rfl, rfl, hr, hp⟩

private theorem hasCorner_of_vertex (p : ℂ) (i : S.tiling.Cell)
    (hp : Complex.equivRealProd p ∈ range (S.tiling.tile i).polygon.vertices) :
    ∃ k, HasCorner S base p i k := by
  obtain ⟨a, ha⟩ := hp
  let K := S.tileChart i
  obtain ⟨b, rfl⟩ := K.normalIndex.surjective a
  rw [K.normal_vertex] at ha
  obtain ⟨k, _, hk⟩ := hasCorner_at S base p i b ha
  exact ⟨k, hk⟩

private theorem HasCorner.region_eq {p : ℂ} {i : S.tiling.Cell} {k : StarCorner}
    (h : HasCorner S base p i k) :
    (S.tiling.tile i).region = k.regionAt p (S.tileChart base).scale := by
  obtain ⟨hk, hs, hp⟩ := h
  let K := S.tileChart i
  let z := (S.tileChart base).scale * penroseRotation ^ k.turn.val
  rw [K.region_eq_normal, ← hk, k.regionAt_image p (S.tileChart base).scale (S.tileChart base).scale_ne]
  have hc : K.center = p - z * Complex.equivRealProd.symm (penroseVertex k.kite false k.vertex) := by
    have he := congrArg Complex.equivRealProd.symm hp
    simp only [PenroseTileChart.normalPoint, PenroseTileChart.affine, cartesianSimilarity_apply,
      Equiv.symm_apply_apply, ← hk, hs] at he
    change K.center + z * Complex.equivRealProd.symm (penroseVertex k.kite false k.vertex) = p at he
    rw [← he, add_sub_cancel_right]
  congr 1
  funext x
  change K.scale = z at hs
  simp only [PenroseTileChart.affine, cartesianSimilarity_apply, hc, hs]
  rfl

private theorem HasCorner.mark_eq {p : ℂ} {i : S.tiling.Cell} {k : StarCorner}
    (h : HasCorner S base p i k) : S.mark (Complex.equivRealProd p) = k.mark := by
  rw [← h.2.2, (S.tileChart i).normal_mark, ← h.1]
  rfl

private theorem eq_of_nonoverlapping_tiles {p : ℂ} {i j : S.tiling.Cell} {k l : StarCorner}
    (hk : HasCorner S base p i k) (hl : HasCorner S base p j l)
    {d : Fin 10} (hdk : k.occupies d) (hdl : l.occupies d) : i = j := by
  let s := (S.tileChart base).scale
  have hs : s ≠ 0 := (S.tileChart base).scale_ne
  obtain ⟨u, hu, hku⟩ := k.sector_mem_interior p s hs hdk
  obtain ⟨v, hv, hlv⟩ := l.sector_mem_interior p s hs hdl
  let t := min u v / 2
  have ht := half_pos (lt_min hu hv)
  have htm := half_lt_self (lt_min hu hv)
  have h1 := hku t ht (htm.trans_le (min_le_left _ _))
  have h2 := hlv t ht (htm.trans_le (min_le_right _ _))
  rw [← hk.region_eq S base] at h1
  rw [← hl.region_eq S base] at h2
  exact tile_eq_of_mem_interior_mem h1 (interior_subset h2)

private theorem hasCorner_unique {p : ℂ} {i : S.tiling.Cell} {k l : StarCorner}
    (hk : HasCorner S base p i k) (hl : HasCorner S base p i l) : k = l := by
  have hkind := hk.1.trans hl.1.symm
  have hturn : k.turn = l.turn := penroseRotation_pow_injective
    (mul_left_cancel₀ (S.tileChart base).scale_ne (hk.2.1.symm.trans hl.2.1))
  have hvert : k.vertex = l.vertex := (penroseVertex_injective _ _)
    ((S.tileChart i).affine.injective (hk.2.2.trans hl.2.2.symm))
  cases k
  cases l
  congr

private theorem HasCorner.last_vector {p : ℂ} {i : S.tiling.Cell} {k : StarCorner}
    (hk : HasCorner S base p i k) :
    Complex.equivRealProd.symm ((S.tileChart i).normalPoint (k.vertex + 1)) -
      Complex.equivRealProd.symm ((S.tileChart i).normalPoint k.vertex) =
      (S.tileChart base).scale * (penroseEdgeLength k.vertex : ℂ) * penroseRotation ^ k.lastRay.val := by
  rw [(S.tileChart i).normal_vector, ← hk.1, hk.2.1, StarCorner.lastRay, rotation_fin_add]
  ring

private theorem HasCorner.first_vector {p : ℂ} {i : S.tiling.Cell} {k : StarCorner}
    (hk : HasCorner S base p i k) :
    Complex.equivRealProd.symm ((S.tileChart i).normalPoint (k.vertex - 1)) -
      Complex.equivRealProd.symm ((S.tileChart i).normalPoint k.vertex) =
      (S.tileChart base).scale * (penroseEdgeLength (k.vertex - 1) : ℂ) *
        penroseRotation ^ k.firstRay.val := by
  have he := (S.tileChart i).normal_vector (k.vertex - 1)
  rw [sub_add_cancel, ← hk.1, hk.2.1] at he
  rw [StarCorner.firstRay, rotation_fin_add, rotation_fin_add]
  have h₅ : penroseRotation ^ (5 : Fin 10).val = -1 := penroseRotation_fifth
  rw [h₅]
  linear_combination -he

private theorem ray_eq_of_length_mul (s : ℂ) (hs : s ≠ 0) (a : Fin 4) {u v : Fin 10}
    (h : s * (penroseEdgeLength a : ℂ) * penroseRotation ^ u.val =
      s * (penroseEdgeLength a : ℂ) * penroseRotation ^ v.val) : u = v := by
  have hlen : penroseEdgeLength a ≠ 0 := by
    unfold penroseEdgeLength
    split
    · exact Real.goldenRatio_ne_zero
    · exact one_ne_zero
  have hlenC : (penroseEdgeLength a : ℂ) ≠ 0 := by exact_mod_cast hlen
  exact penroseRotation_pow_injective (mul_left_cancel₀ (mul_ne_zero hs hlenC) h)

private theorem darts_eq_of_normal_short {i j : S.tiling.Cell} {a b : Fin 4}
    (hk : (S.tileChart i).kite = false) (hl : (S.tileChart j).kite = false)
    (ha : a = 1 ∨ a = 2) (hb : b = 1 ∨ b = 2)
    (he : (S.tiling.tile i).polygon.edgeSet ℝ ((S.tileChart i).normalSide a) =
      (S.tiling.tile j).polygon.edgeSet ℝ ((S.tileChart j).normalSide b)) : i = j := by
  let K := S.tileChart i
  let L := S.tileChart j
  let u := K.index.symm (K.normalSide a)
  let v := L.index.symm (L.normalSide b)
  have hu := K.normalSide_raw_short ha
  have hv := L.normalSide_raw_short hb
  have hraw : (S.tiling.tile i).polygon.edgeSet ℝ (K.index u) =
      (S.tiling.tile j).polygon.edgeSet ℝ (L.index v) := by simpa [u, v] using he
  rw [K.edge_eq, L.edge_eq, show K.kite = false from hk, show L.kite = false from hl] at hraw
  have hmK (a : Fin 4) : S.mark (K.affine (penroseVertex false K.reflected a)) =
      penroseVertexMark false a := by
    simpa only [show K.kite = false from hk] using K.vertex_mark a
  have hmL (a : Fin 4) : S.mark (L.affine (penroseVertex false L.reflected a)) =
      penroseVertexMark false a := by
    simpa only [show L.kite = false from hl] using L.vertex_mark a
  obtain ⟨hax, hw⟩ := penrose_same_type_short_edge_align false K.reflected L.reflected
    K.affine L.affine u v hu hv S.mark hmK hmL hraw
  apply darts_eq_of_short_edge_aligned i j K.reflected L.reflected K.affine L.affine K.index L.index
    K.cycle L.cycle (w := penroseShortEdgeWing u) (z := penroseShortEdgeWing v)
  · intro a
    simpa only [PenroseTileChart.affine, show K.kite = false from hk] using K.vertex a
  · intro a
    simpa only [PenroseTileChart.affine, show L.kite = false from hl] using L.vertex a
  · exact penroseShortEdgeWing_cases u
  · exact penroseShortEdgeWing_cases v
  · exact hax
  · exact hw

private theorem hasCorner_successor {p : ℂ} {i : S.tiling.Cell} {k : StarCorner}
    (hk : HasCorner S base p i k) :
    ∃ j : S.tiling.Cell, ∃ l, HasCorner S base p j l ∧ k.lastRay = l.firstRay ∧
      k.compatible l = true := by
  let K := S.tileChart i
  let a := k.vertex
  obtain ⟨j, bj, hj, he⟩ := S.edgeToEdge i (K.normalSide a)
  let L := S.tileChart j
  obtain ⟨b, rfl⟩ := L.normalSide_surj bj
  have hseg : segment ℝ (K.normalPoint a) (K.normalPoint (a + 1)) =
      segment ℝ (L.normalPoint b) (L.normalPoint (b + 1)) :=
    (K.normal_edge a).symm.trans (he.trans (L.normal_edge b))
  let s := (S.tileChart base).scale
  have hs : s ≠ 0 := (S.tileChart base).scale_ne
  have hlen := penroseChart_edge_length_eq K.kite false L.kite false a b K.center K.scale
    L.center L.scale K.scale_ne L.scale_ne (K.norm_scale.trans L.norm_scale.symm) hseg
  obtain ⟨h₁, h₂⟩ | ⟨h₁, h₂⟩ := segment_endpoints (K.normalPoint_ne a) (L.normalPoint_ne b) hseg
  · obtain ⟨l, hlv, hl⟩ := hasCorner_at S base p j b (h₁.trans hk.2.2)
    have hL := hl.last_vector S base
    rw [hlv, h₁, h₂, ← hlen] at hL
    have hrays : k.lastRay = l.lastRay := ray_eq_of_length_mul s hs a
      ((hk.last_vector S base).symm.trans hL)
    have hocc := l.occupies_last_unit
    rw [← hrays] at hocc
    exact (hj (eq_of_nonoverlapping_tiles S base hk hl k.occupies_last_unit hocc).symm).elim
  · obtain ⟨l, hlv, hl⟩ := hasCorner_at S base p j (b + 1) (h₂.trans hk.2.2)
    have hL := hl.first_vector S base
    rw [hlv, add_sub_cancel_right, h₁, h₂, ← hlen] at hL
    have hrays : k.lastRay = l.firstRay := ray_eq_of_length_mul s hs a
      ((hk.last_vector S base).symm.trans hL)
    have hmark : k.mark = l.mark := (hk.mark_eq S base).symm.trans (hl.mark_eq S base)
    have hfirst : l.firstShort = true ↔ penroseEdgeLength b = 1 := by
      rw [l.firstShort_iff, hlv, add_sub_cancel_right]
    have hshort : k.lastShort = l.firstShort := by
      apply Bool.eq_iff_iff.mpr
      rw [k.lastShort_iff, hfirst, hlen]
    refine ⟨j, l, hl, hrays, ?_⟩
    have hkdart : k.lastShort = true → k.kite = true ∨ l.kite = true := by
      intro hkShort
      by_contra hnot
      push Not at hnot
      have hk' : k.kite = false := Bool.eq_false_iff.mpr hnot.1
      have hl' : l.kite = false := Bool.eq_false_iff.mpr hnot.2
      have ha : a = 1 ∨ a = 2 := (penroseEdgeLength_eq_one_iff a).mp (k.lastShort_iff.mp hkShort)
      have hb : b = 1 ∨ b = 2 := (penroseEdgeLength_eq_one_iff b).mp
        (hlen.symm.trans (k.lastShort_iff.mp hkShort))
      exact hj (darts_eq_of_normal_short S (hk.1.symm.trans hk') (hl.1.symm.trans hl') ha hb he).symm
    cases he' : k.lastShort
    · simp [StarCorner.compatible, ← hshort, hmark, he']
    · rcases hkdart he' with hh | hh <;> simp [StarCorner.compatible, ← hshort, hmark, he', hh]

theorem regionAt_of_vertex (p : ℂ) (i : S.tiling.Cell)
    (hp : Complex.equivRealProd p ∈ range (S.tiling.tile i).polygon.vertices) :
    ∃ k : StarCorner, (S.tiling.tile i).region = k.regionAt p (S.tileChart base).scale := by
  obtain ⟨k, hk⟩ := hasCorner_of_vertex S base p i hp
  exact ⟨k, hk.region_eq S base⟩

theorem tiling_vertex_star (p : ℂ)
    (hp : ∃ i : S.tiling.Cell, Complex.equivRealProd p ∈ range (S.tiling.tile i).polygon.vertices) :
    ∃ shape : Fin 7, ∃ r : Fin 10, ∀ i : S.tiling.Cell,
      Complex.equivRealProd p ∈ range (S.tiling.tile i).polygon.vertices →
      ∃ k ∈ rotatedStar shape r, (S.tiling.tile i).region = k.regionAt p (S.tileChart base).scale := by
  let A : Set StarCorner := {k | ∃ i : S.tiling.Cell, HasCorner S base p i k}
  obtain ⟨i, hi⟩ := hp
  obtain ⟨root, hroot⟩ := hasCorner_of_vertex S base p i hi
  have hdisj ⦃a b : StarCorner⦄ (ha : a ∈ A) (hb : b ∈ A) (d : Fin 10)
      (hda : a.occupies d) (hdb : b.occupies d) : a = b := by
    obtain ⟨i, hi⟩ := ha
    obtain ⟨j, hj⟩ := hb
    have h := eq_of_nonoverlapping_tiles S base hi hj hda hdb
    subst j
    exact hasCorner_unique S base hi hj
  have hnext ⦃a : StarCorner⦄ (ha : a ∈ A) :
      ∃ b ∈ A, a.lastRay = b.firstRay ∧ a.compatible b = true := by
    obtain ⟨i, hi⟩ := ha
    obtain ⟨j, b, hb, hray, hcompat⟩ := hasCorner_successor S base hi
    exact ⟨b, ⟨j, hb⟩, hray, hcompat⟩
  obtain ⟨shape, r, hr⟩ := corner_cycle_classification A (root := root) ⟨i, hroot⟩ hdisj hnext
  refine ⟨shape, r, fun j hj => ?_⟩
  obtain ⟨k, hk⟩ := hasCorner_of_vertex S base p j hj
  exact ⟨k, hr k ⟨j, hk⟩, hk.region_eq S base⟩

end PenroseCoord
end MO407222
end MO407222_PenroseVertexStars
section MO407222_PenroseUniformPatches

open Set OMA.S_mo_407222

namespace MO407222

open PenroseCoord

namespace PenroseStage

private def vertexPatch (S : PenroseStage) (p : Plane) : Set Plane :=
  ⋃ i : {i : S.tiling.Cell // p ∈ range (S.tiling.tile i).polygon.vertices}, (S.tiling.tile i).region

private theorem mem_interior_vertexPatch (S : PenroseStage) (x : Plane) :
    ∃ p, (∀ i : S.tiling.Cell, x ∈ (S.tiling.tile i).region →
      p ∈ range (S.tiling.tile i).polygon.vertices) ∧ x ∈ _root_.interior (S.vertexPatch p) := by
  obtain ⟨p, hp⟩ := S.exists_common_corner_of_shared_point x
  let T := S.tiling
  let U : Set Plane :=
    ⋃ i : {i : T.Cell // p ∉ range (T.tile i).polygon.vertices}, (T.tile i).region
  have hU : IsClosed U :=
    ((tile_regions_locallyFinite T).comp_injective Subtype.val_injective).isClosed_iUnion
      fun i => (region_isCompact T i).isClosed
  refine ⟨p, hp, mem_interior.mpr ⟨Uᶜ, ?_, hU.isOpen_compl, ?_⟩⟩
  · intro y hy
    have hY : y ∈ ⋃ i : T.Cell, (T.tile i).region := by rw [T.covers]; trivial
    obtain ⟨i, hi⟩ := mem_iUnion.mp hY
    have hcorner : p ∈ range (T.tile i).polygon.vertices := by
      by_contra h
      exact hy (mem_iUnion.mpr ⟨⟨i, h⟩, hi⟩)
    exact mem_iUnion.mpr ⟨⟨i, hcorner⟩, hi⟩
  · intro hx
    obtain ⟨i, hi⟩ := mem_iUnion.mp hx
    exact i.property (hp i hi)

private theorem vertex_of_mem_interior_vertexPatch {S : PenroseStage} {x p : Plane} {i : S.tiling.Cell}
    (hx : x ∈ _root_.interior (S.vertexPatch p)) (hi : x ∈ (S.tiling.tile i).region) :
    p ∈ range (S.tiling.tile i).polygon.vertices := by
  rw [← (S.tiling.tile i).regularRegion] at hi
  obtain ⟨y, hy, hyi⟩ := mem_closure_iff.mp hi _ isOpen_interior hx
  obtain ⟨j, hj⟩ := mem_iUnion.mp (interior_subset hy)
  have he := tile_eq_of_mem_interior_mem hyi hj
  rw [he]
  exact j.property

end PenroseStage

private abbrev PatchCode := Bool × (Fin 4 → Set StarCorner)

private instance : Finite StarCorner :=
  Finite.of_injective (fun k : StarCorner => (k.kite, k.vertex, k.turn)) (by
    rintro ⟨a, i, r⟩ ⟨b, j, s⟩ h
    cases h
    rfl)

private noncomputable def codedPatch (d : PatchCode) (a : Fin 4) : Set Plane :=
  ⋃ k : d.2 a, k.val.regionAt (Complex.equivRealProd.symm (penroseVertex d.1 false a)) 1

private theorem reference_isCompact (kite : Bool) : IsCompact (penroseRegion kite false) := by
  unfold penroseRegion
  exact ((finite_singleton _).insert _ |>.insert _ |>.isCompact_convexHull ℝ).union
    ((finite_singleton _).insert _ |>.insert _ |>.isCompact_convexHull ℝ)

private theorem uniform_code_radius :
    ∃ δ > 0, ∀ d : PatchCode, penroseRegion d.1 false ⊆ ⋃ a, _root_.interior (codedPatch d a) →
      ∀ x ∈ penroseRegion d.1 false, ∃ a, Metric.ball x δ ⊆ _root_.interior (codedPatch d a) := by
  classical
  let _ : Fintype PatchCode := Fintype.ofFinite _
  have h (d : PatchCode) :
      ∃ δ > 0, (penroseRegion d.1 false ⊆ ⋃ a, _root_.interior (codedPatch d a)) →
        ∀ x ∈ penroseRegion d.1 false, ∃ a, Metric.ball x δ ⊆ _root_.interior (codedPatch d a) := by
    by_cases hd : penroseRegion d.1 false ⊆ ⋃ a, _root_.interior (codedPatch d a)
    · obtain ⟨ε, hε, he⟩ := lebesgue_number_lemma_of_metric (reference_isCompact d.1)
        (fun a => isOpen_interior (s := codedPatch d a)) hd
      exact ⟨ε, hε, fun _ => he⟩
    · exact ⟨1, zero_lt_one, fun h' => (hd h').elim⟩
  choose radius hpos hcover using h
  have hne : (Finset.univ : Finset PatchCode).Nonempty :=
    ⟨(false, fun _ => ∅), Finset.mem_univ _⟩
  obtain ⟨d₀, _, hmin⟩ := Finset.exists_min_image Finset.univ radius hne
  refine ⟨radius d₀, hpos d₀, fun d hd x hx => ?_⟩
  obtain ⟨a, ha⟩ := hcover d hd x hx
  exact ⟨a, (Metric.ball_subset_ball (hmin d (Finset.mem_univ _))).trans ha⟩

private theorem image_unit_regionAt (k : StarCorner) (p c s : ℂ) (hs : s ≠ 0) :
    cartesianSimilarity c s hs '' k.regionAt p 1 = k.regionAt (c + s * p) s := by
  unfold StarCorner.regionAt
  rw [image_image]
  congr 1
  funext x
  simp only [cartesianSimilarity_apply, Equiv.symm_apply_apply, one_mul]
  congr 1
  ring

namespace PenroseStage

private theorem exists_patch_code (S : PenroseStage) (i : S.tiling.Cell) :
    ∃ d : PatchCode, d.1 = (S.tileChart i).kite ∧ ∀ a : Fin 4,
      (S.tileChart i).affine '' codedPatch d a = S.vertexPatch ((S.tileChart i).normalPoint a) := by
  let K := S.tileChart i
  let p (a : Fin 4) := K.center + K.scale * Complex.equivRealProd.symm (penroseVertex K.kite false a)
  have hp (a : Fin 4) : K.normalPoint a = Complex.equivRealProd (p a) := rfl
  let C (a : Fin 4) : Set StarCorner := {k | ∃ j : S.tiling.Cell,
    K.normalPoint a ∈ range (S.tiling.tile j).polygon.vertices ∧
    (S.tiling.tile j).region = k.regionAt (p a) K.scale}
  refine ⟨(K.kite, C), rfl, fun a => ?_⟩
  change K.affine '' (⋃ k : C a,
    k.val.regionAt (Complex.equivRealProd.symm (penroseVertex K.kite false a)) 1) = _
  rw [image_iUnion]
  simp only [PenroseTileChart.affine, image_unit_regionAt]
  ext x
  constructor
  · intro hx
    obtain ⟨k, hk⟩ := mem_iUnion.mp hx
    obtain ⟨j, hj, he⟩ := k.property
    exact mem_iUnion.mpr ⟨⟨j, hj⟩, he.symm ▸ hk⟩
  · intro hx
    obtain ⟨j, hj⟩ := mem_iUnion.mp hx
    have hj' : Complex.equivRealProd (p a) ∈ range (S.tiling.tile j).polygon.vertices :=
      (hp a) ▸ j.property
    obtain ⟨k, he⟩ := regionAt_of_vertex S i (p a) j hj'
    exact mem_iUnion.mpr ⟨⟨k, j, j.property, he⟩, he ▸ hj⟩

theorem exists_uniform_common_vertex :
    ∃ η > 0, ∀ (S : PenroseStage) (x : Plane),
      ∃ i : S.tiling.Cell, ∃ p ∈ range (S.tiling.tile i).polygon.vertices,
        ∀ j : S.tiling.Cell, (((S.tiling.tile j).region ∩ Metric.closedBall x (η * S.short))).Nonempty →
          p ∈ range (S.tiling.tile j).polygon.vertices := by
  obtain ⟨δ, hδ, hcover⟩ := uniform_code_radius
  refine ⟨δ / 4, by positivity, fun S x => ?_⟩
  have hX : x ∈ ⋃ i : S.tiling.Cell, (S.tiling.tile i).region := by rw [S.tiling.covers]; trivial
  obtain ⟨i, hi⟩ := mem_iUnion.mp hX
  let K := S.tileChart i
  let F := K.affine
  let E := F.toContinuousAffineEquiv.toHomeomorph
  obtain ⟨d, hd, hdPatch⟩ := S.exists_patch_code i
  have htile : (S.tiling.tile i).region = F '' penroseRegion d.1 false := by
    rw [hd]
    exact K.region_eq_normal
  have hpatch (a : Fin 4) : E '' _root_.interior (codedPatch d a) =
      _root_.interior (S.vertexPatch (K.normalPoint a)) := by
    rw [E.image_interior]
    exact congrArg _root_.interior (hdPatch a)
  have hsub : penroseRegion d.1 false ⊆ ⋃ a, _root_.interior (codedPatch d a) := by
    intro v hv
    have hvI : F v ∈ (S.tiling.tile i).region := htile.symm ▸ mem_image_of_mem F hv
    obtain ⟨p, hp, hpint⟩ := S.mem_interior_vertexPatch (F v)
    obtain ⟨b, rfl⟩ := hp i hvI
    obtain ⟨a, rfl⟩ := K.normalIndex.surjective b
    rw [K.normal_vertex, ← hpatch] at hpint
    obtain ⟨u, hu, hu'⟩ := hpint
    exact mem_iUnion.mpr ⟨a, (F.injective hu') ▸ hu⟩
  obtain ⟨y, hy, rfl⟩ := htile ▸ hi
  obtain ⟨a, ha⟩ := hcover d hsub y hy
  refine ⟨i, K.normalPoint a, ⟨K.normalIndex a, K.normal_vertex a⟩, ?_⟩
  rintro j ⟨q, hqj, hqy⟩
  have hdist := (cartesianSimilarity_dist K.center K.scale K.scale_ne (F.symm q) y).2
  change ‖K.scale‖ * dist (F.symm q) y ≤ 2 * dist (F (F.symm q)) (F y) at hdist
  rw [F.apply_symm_apply, K.norm_scale] at hdist
  have hq' : dist q (F y) ≤ δ / 4 * S.short := Metric.mem_closedBall.mp hqy
  have hball : F.symm q ∈ Metric.ball y δ := by
    apply Metric.mem_ball.mpr
    apply (mul_lt_mul_iff_right₀ S.short_pos).mp
    calc
      S.short * dist (F.symm q) y ≤ 2 * dist q (F y) := hdist
      _ ≤ 2 * (δ / 4 * S.short) := mul_le_mul_of_nonneg_left hq' (by norm_num)
      _ < S.short * δ := by nlinarith [mul_pos hδ S.short_pos]
  have hqi : q ∈ _root_.interior (S.vertexPatch (K.normalPoint a)) := by
    rw [← hpatch]
    exact ⟨F.symm q, ha hball, F.apply_symm_apply _⟩
  exact vertex_of_mem_interior_vertexPatch hqi hqj

theorem linearlyRepetitive (S : PenroseStage) : LinearlyRepetitive S.tiling := by
  obtain ⟨η, hη, hlocal⟩ := exists_uniform_common_vertex
  refine S.linearlyRepetitive_of_ball_star_cover hη (fun n x => ?_)
  let T := S.level n
  obtain ⟨i, p, hp, hvertices⟩ := hlocal T x
  let z := Complex.equivRealProd.symm p
  have he : Complex.equivRealProd z = p := Complex.equivRealProd.apply_symm_apply p
  obtain ⟨shape, r, hregions⟩ := tiling_vertex_star T i z ⟨i, he.symm ▸ hp⟩
  exact ⟨i, z, shape, r, fun G hG => hregions G (he.symm ▸ hvertices G hG)⟩

end PenroseStage

theorem penrose_linearlyRepetitive (T : PlaneTiling) (hT : IsPenroseP2 T) : LinearlyRepetitive T := by
  obtain ⟨S, rfl⟩ := PenroseStage.exists_initial T hT
  exact S.linearlyRepetitive

end MO407222
end MO407222_PenroseUniformPatches

open Set OMA.S_mo_407222 MO407222

theorem OMA.solution : OMA.R_mo_407222_R1.H2 := by
  intro T hT
  obtain ⟨bounds⟩ := penrose_uniformTileBounds hT
  obtain ⟨c, hc, hrep⟩ := penrose_linearlyRepetitive T hT
  refine ⟨⟨bounds.innerRadius, bounds.outerRadius, bounds.center, bounds.inner_pos,
    bounds.outer_pos, fun i => ⟨bounds.inner_subset i, bounds.subset_outer i⟩⟩, c, hc, ?_⟩
  intro l r b t L R B U s hs hwidth hwidth' hheight hheight' hw hh
  have hcs : 0 < c * s := mul_pos (zero_lt_one.trans_le hc) (zero_lt_one.trans_le hs)
  let A : Rectangle := ⟨l, r, b, t, by linarith, by linarith⟩
  let D : Rectangle := ⟨L, R, B, U, by linarith, by linarith⟩
  obtain ⟨u, hu, hcopy⟩ := hrep A D s hs ⟨hwidth, hwidth', hheight, hheight'⟩ hw hh
  exact ⟨u, hu.1, hu.2.1, hu.2.2.1, hu.2.2.2,
    fun i hi => hcopy i ((mem_containedTiles T A i).mpr hi)⟩
