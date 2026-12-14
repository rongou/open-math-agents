import OMAReductions.R_erdos_132_R1_H1_R3
import Mathlib

-- Credit: @longvvy
/-!
# The exact half case of Erdős 132

The pair count forces a single diameter. At the next distance the
two-contact inequality is tight, so all vertices except the two poles
form a convex set. Every vertex of this set realizes its longest distance.
For six vertices this follows from the strict quadrilateral inequalities,
a rhombus argument and a five-vertex run. For larger sets it follows from
Fishburn rigidity. Thus each one-pole deletion is a convex set of odd
cardinality with the fewest possible distances. Both are cyclic and share
at least three points. On a circle every multiplicity is at most n.

The following inputs are reproduced from open-math-agents at 324678026149
with imports and final declarations adapted. The six-point case comes
from proofs/erdos-132.R1.H1.R2.H1.lean (@yhay81). Basic plane lemmas
come from reductions/erdos-132.R2.lean (@sanchan) and notation from
reductions/erdos-132.R1.H1.R1.lean (@JamesSlash). Altman and polygon
rigidity are from proofs/erdos-132.R1.H1.R1.H1.lean and
proofs/erdos-132.R1.H1.R1.H3.lean (Erdős 132 workstream, E-155,
parts 1–9 and circle lemmas from part 10). The contact counts,
hexagon argument and two-deletion proof are in Round132.
-/

-- Plane lemmas
namespace OMA.R_erdos_132_R2

open Filter
open scoped Classical Topology
open OMA.S_erdos_132 (pairMultiplicity rareDistances)

lemma dist_sq_coords (x y : EuclideanSpace ℝ (Fin 2)) :
    dist x y ^ 2 = (x.ofLp 0 - y.ofLp 0) ^ 2 + (x.ofLp 1 - y.ofLp 1) ^ 2 := by
  rw [EuclideanSpace.dist_sq_eq, Fin.sum_univ_two]
  simp [Real.dist_eq, sq_abs]

lemma pt_eq_of_coords {x y : EuclideanSpace ℝ (Fin 2)}
    (h0 : x.ofLp 0 = y.ofLp 0) (h1 : x.ofLp 1 = y.ofLp 1) : x = y := by
  ext i
  fin_cases i
  · exact h0
  · exact h1

lemma multiplicity_pos {A : Finset (EuclideanSpace ℝ (Fin 2))} {d : ℝ}
    (hd : d ∈ A.offDiag.image (fun p => dist p.1 p.2)) :
    1 ≤ pairMultiplicity A d := by
  obtain ⟨⟨x, y⟩, hxy, hdist⟩ := Finset.mem_image.mp hd
  have hm := Finset.mem_offDiag.mp hxy
  have hyx : (y, x) ∈ A.offDiag :=
    Finset.mem_offDiag.mpr ⟨hm.2.1, hm.1, hm.2.2.symm⟩
  have hdistinct : (x, y) ≠ (y, x) := fun h => hm.2.2 (congrArg Prod.fst h)
  let F := A.offDiag.filter (fun p => dist p.1 p.2 = d)
  have hfirst : (x, y) ∈ F := Finset.mem_filter.mpr ⟨hxy, hdist⟩
  have hsecond : (y, x) ∈ F :=
    Finset.mem_filter.mpr ⟨hyx, (dist_comm y x).trans hdist⟩
  have hcard : 1 < F.card := Finset.one_lt_card.mpr ⟨_, hfirst, _, hsecond, hdistinct⟩
  change 1 ≤ F.card / 2
  omega

lemma dist_pos_of_mem_image {A : Finset (EuclideanSpace ℝ (Fin 2))} {d : ℝ}
    (hd : d ∈ A.offDiag.image (fun p => dist p.1 p.2)) : 0 < d := by
  obtain ⟨⟨x, y⟩, hxy, rfl⟩ := Finset.mem_image.mp hd
  exact dist_pos.mpr (Finset.mem_offDiag.mp hxy).2.2

lemma card_circle_inter_le_two (S : Finset (EuclideanSpace ℝ (Fin 2)))
    (p q : EuclideanSpace ℝ (Fin 2)) (hpq : p ≠ q) (r₁ r₂ : ℝ) :
    (S.filter (fun x => dist x p = r₁ ∧ dist x q = r₂)).card ≤ 2 := by
  by_contra hgt
  have h2lt : 2 < (S.filter (fun x => dist x p = r₁ ∧ dist x q = r₂)).card := by omega
  obtain ⟨x, hx, y, hy, z, hz, hxy, hxz, hyz⟩ := Finset.two_lt_card.mp h2lt
  have hxp := (Finset.mem_filter.mp hx).2.1
  have hxq := (Finset.mem_filter.mp hx).2.2
  have hyp := (Finset.mem_filter.mp hy).2.1
  have hyq := (Finset.mem_filter.mp hy).2.2
  have hzp := (Finset.mem_filter.mp hz).2.1
  have hzq := (Finset.mem_filter.mp hz).2.2
  have hxp2 : (x.ofLp 0 - p.ofLp 0) ^ 2 + (x.ofLp 1 - p.ofLp 1) ^ 2 = r₁ ^ 2 := by
    rw [← dist_sq_coords, hxp]
  have hxq2 : (x.ofLp 0 - q.ofLp 0) ^ 2 + (x.ofLp 1 - q.ofLp 1) ^ 2 = r₂ ^ 2 := by
    rw [← dist_sq_coords, hxq]
  have hyp2 : (y.ofLp 0 - p.ofLp 0) ^ 2 + (y.ofLp 1 - p.ofLp 1) ^ 2 = r₁ ^ 2 := by
    rw [← dist_sq_coords, hyp]
  have hyq2 : (y.ofLp 0 - q.ofLp 0) ^ 2 + (y.ofLp 1 - q.ofLp 1) ^ 2 = r₂ ^ 2 := by
    rw [← dist_sq_coords, hyq]
  have hzp2 : (z.ofLp 0 - p.ofLp 0) ^ 2 + (z.ofLp 1 - p.ofLp 1) ^ 2 = r₁ ^ 2 := by
    rw [← dist_sq_coords, hzp]
  have hzq2 : (z.ofLp 0 - q.ofLp 0) ^ 2 + (z.ofLp 1 - q.ofLp 1) ^ 2 = r₂ ^ 2 := by
    rw [← dist_sq_coords, hzq]
  set dx := q.ofLp 0 - p.ofLp 0
  set dy := q.ofLp 1 - p.ofLp 1
  set a := y.ofLp 0 - x.ofLp 0
  set b := y.ofLp 1 - x.ofLp 1
  set c := z.ofLp 0 - x.ofLp 0
  set d := z.ofLp 1 - x.ofLp 1
  have hdpq : 0 < dx ^ 2 + dy ^ 2 := by
    have hne : dx ≠ 0 ∨ dy ≠ 0 := by
      by_contra h0
      push Not at h0
      exact hpq (pt_eq_of_coords (by linarith only [h0.1]) (by linarith only [h0.2]))
    rcases hne with h0 | h1 <;> positivity
  have hab : 0 < a ^ 2 + b ^ 2 := by
    have hne : a ≠ 0 ∨ b ≠ 0 := by
      by_contra h0
      push Not at h0
      exact hxy (pt_eq_of_coords (by linarith only [h0.1]) (by linarith only [h0.2]))
    rcases hne with h0 | h1 <;> positivity
  have hcd : 0 < c ^ 2 + d ^ 2 := by
    have hne : c ≠ 0 ∨ d ≠ 0 := by
      by_contra h0
      push Not at h0
      exact hxz (pt_eq_of_coords (by linarith only [h0.1]) (by linarith only [h0.2]))
    rcases hne with h0 | h1 <;> positivity
  have horth1 : dx * a + dy * b = 0 := by
    linear_combination (hyp2 - hxp2 - hyq2 + hxq2) / 2
  have horth2 : dx * c + dy * d = 0 := by
    linear_combination (hzp2 - hxp2 - hzq2 + hxq2) / 2
  have hdet : a * d - b * c = 0 := by
    have h1 : dx * (a * d - b * c) = 0 := by linear_combination d * horth1 - b * horth2
    have h2 : dy * (a * d - b * c) = 0 := by linear_combination -c * horth1 + a * horth2
    have h3 : (dx ^ 2 + dy ^ 2) * (a * d - b * c) = 0 := by linear_combination dx * h1 + dy * h2
    exact (mul_eq_zero.mp h3).resolve_left (ne_of_gt hdpq)
  have hcirc1 : a ^ 2 + b ^ 2 + 2 * (x.ofLp 0 - p.ofLp 0) * a + 2 * (x.ofLp 1 - p.ofLp 1) * b = 0 := by
    linear_combination hyp2 - hxp2
  have hcirc2 : c ^ 2 + d ^ 2 + 2 * (x.ofLp 0 - p.ofLp 0) * c + 2 * (x.ofLp 1 - p.ofLp 1) * d = 0 := by
    linear_combination hzp2 - hxp2
  have heqA : (a - c) * (a * c + b * d) = 0 := by
    linear_combination c * hcirc1 - a * hcirc2 +
      (2 * (x.ofLp 1 - p.ofLp 1) + b + d) * hdet
  have heqB : (b - d) * (a * c + b * d) = 0 := by
    linear_combination d * hcirc1 - b * hcirc2 -
      (2 * (x.ofLp 0 - p.ofLp 0) + a + c) * hdet
  have hdot_sq : (a * c + b * d) ^ 2 = (a ^ 2 + b ^ 2) * (c ^ 2 + d ^ 2) := by
    linear_combination -(a * d - b * c) * hdet
  have hdot_ne : a * c + b * d ≠ 0 := by
    intro h0
    have hpos : 0 < (a ^ 2 + b ^ 2) * (c ^ 2 + d ^ 2) := mul_pos hab hcd
    rw [h0, zero_pow (by decide : 2 ≠ 0)] at hdot_sq
    linarith only [hdot_sq, hpos]
  have hac : a = c := sub_eq_zero.mp ((mul_eq_zero.mp heqA).resolve_right hdot_ne)
  have hbd : b = d := sub_eq_zero.mp ((mul_eq_zero.mp heqB).resolve_right hdot_ne)
  exact hyz (pt_eq_of_coords (by linarith only [hac]) (by linarith only [hbd]))

lemma det_pos_of_circle_order {c2 s2 c3 s3 R : ℝ}
    (hcs2 : c2 ^ 2 + s2 ^ 2 = R) (hcs3 : c3 ^ 2 + s3 ^ 2 = R)
    (hc3_lt : c3 < c2) (h2pos : 0 < s2) (h3pos : 0 < s3) :
    0 < c2 * s3 - s2 * c3 := by
  by_cases hc2 : 0 ≤ c2
  · by_cases hc3 : 0 ≤ c3
    · have hs_lt : s2 < s3 := by nlinarith
      nlinarith
    · nlinarith
  · have hs_lt : s3 < s2 := by nlinarith
    nlinarith

lemma exists_sandwich_of_three_on_circle {v : EuclideanSpace ℝ (Fin 2)} {r : ℝ}
    (hr : 0 < r) (T : Finset (EuclideanSpace ℝ (Fin 2))) (hT : 3 ≤ T.card)
    (hdist : ∀ a ∈ T, dist a v = r) :
    ∃ a₁ ∈ T, ∃ a₂ ∈ T, ∃ a₃ ∈ T,
      (a₂.ofLp 0 - v.ofLp 0) * (a₁.ofLp 1 - v.ofLp 1) -
        (a₂.ofLp 1 - v.ofLp 1) * (a₁.ofLp 0 - v.ofLp 0) < 0 ∧
      0 < (a₂.ofLp 0 - v.ofLp 0) * (a₃.ofLp 1 - v.ofLp 1) -
        (a₂.ofLp 1 - v.ofLp 1) * (a₃.ofLp 0 - v.ofLp 0) := by
  have hTne : T.Nonempty := Finset.card_pos.mp (by omega)
  obtain ⟨a₀, ha₀⟩ := hTne
  set e0 := a₀.ofLp 0 - v.ofLp 0
  set e1 := a₀.ofLp 1 - v.ofLp 1
  have he2 : e0 ^ 2 + e1 ^ 2 = r ^ 2 := by rw [← dist_sq_coords, hdist a₀ ha₀]
  have hr2 : 0 < r ^ 2 := sq_pos_of_pos hr
  have hcol : ∀ x ∈ T,
      e0 * (x.ofLp 1 - v.ofLp 1) - e1 * (x.ofLp 0 - v.ofLp 0) = 0 →
      x = a₀ ∨ (x.ofLp 0 - v.ofLp 0 = -e0 ∧ x.ofLp 1 - v.ofLp 1 = -e1) := by
    intro x hx hdet
    have hx2 : (x.ofLp 0 - v.ofLp 0) ^ 2 + (x.ofLp 1 - v.ofLp 1) ^ 2 = r ^ 2 := by
      rw [← dist_sq_coords, hdist x hx]
    set x0 := x.ofLp 0 - v.ofLp 0
    set x1 := x.ofLp 1 - v.ofLp 1
    have hdot2 : (e0 * x0 + e1 * x1) ^ 2 = (r ^ 2) ^ 2 := by
      calc (e0 * x0 + e1 * x1) ^ 2
          = (e0 * x0 + e1 * x1) ^ 2 + (e0 * x1 - e1 * x0) ^ 2 := by rw [hdet]; ring
        _ = (e0 ^ 2 + e1 ^ 2) * (x0 ^ 2 + x1 ^ 2) := by ring
        _ = (r ^ 2) ^ 2 := by rw [he2, hx2]; ring
    rcases sq_eq_sq_iff_eq_or_eq_neg.mp hdot2 with hpos | hneg
    · left
      have hsq : (x0 - e0) ^ 2 + (x1 - e1) ^ 2 = 0 := by
        linear_combination hx2 + he2 - 2 * hpos
      have h0 : x0 - e0 = 0 := by nlinarith only [hsq]
      have h1 : x1 - e1 = 0 := by nlinarith only [hsq]
      exact pt_eq_of_coords (by linarith only [h0]) (by linarith only [h1])
    · right
      have hsq : (x0 + e0) ^ 2 + (x1 + e1) ^ 2 = 0 := by
        linear_combination hx2 + he2 + 2 * hneg
      have h0 : x0 + e0 = 0 := by nlinarith only [hsq]
      have h1 : x1 + e1 = 0 := by nlinarith only [hsq]
      exact ⟨by linarith only [h0], by linarith only [h1]⟩
  by_cases hant : ∃ b ∈ T, b.ofLp 0 - v.ofLp 0 = -e0 ∧ b.ofLp 1 - v.ofLp 1 = -e1
  · obtain ⟨b, hb, hb0, hb1⟩ := hant
    have hba0 : b ≠ a₀ := by
      intro heq
      have h0 : e0 = -e0 := by rw [← hb0, heq]
      have h1 : e1 = -e1 := by rw [← hb1, heq]
      have he0z : e0 = 0 := by linarith only [h0]
      have he1z : e1 = 0 := by linarith only [h1]
      rw [he0z, he1z] at he2
      nlinarith only [he2, hr2]
    have hrem : ((T.erase a₀).erase b).Nonempty := by
      rw [← Finset.card_pos]
      have hb' : b ∈ T.erase a₀ := Finset.mem_erase.mpr ⟨hba0, hb⟩
      rw [Finset.card_erase_of_mem hb', Finset.card_erase_of_mem ha₀]
      omega
    obtain ⟨a₂, ha₂'⟩ := hrem
    have ha₂b : a₂ ≠ b := (Finset.mem_erase.mp ha₂').1
    have ha₂0 : a₂ ≠ a₀ := (Finset.mem_erase.mp (Finset.mem_erase.mp ha₂').2).1
    have ha₂ : a₂ ∈ T := (Finset.mem_erase.mp (Finset.mem_erase.mp ha₂').2).2
    have hne : (a₂.ofLp 0 - v.ofLp 0) * e1 - (a₂.ofLp 1 - v.ofLp 1) * e0 ≠ 0 := by
      intro hz
      rcases hcol a₂ ha₂ (by linarith only [hz]) with rfl | ⟨h0, h1⟩
      · exact ha₂0 rfl
      · exact ha₂b (pt_eq_of_coords (by linarith only [h0, hb0]) (by linarith only [h1, hb1]))
    rcases lt_or_gt_of_ne hne with hlt | hgt
    · refine ⟨a₀, ha₀, a₂, ha₂, b, hb, hlt, ?_⟩
      rw [hb0, hb1]; linarith only [hlt]
    · refine ⟨b, hb, a₂, ha₂, a₀, ha₀, ?_, hgt⟩
      rw [hb0, hb1]; linarith only [hgt]
  · push Not at hant
    let T' := T.erase a₀
    have hT'card : 2 ≤ T'.card := by
      rw [Finset.card_erase_of_mem ha₀]; omega
    have hdet_ne : ∀ x ∈ T', e0 * (x.ofLp 1 - v.ofLp 1) - e1 * (x.ofLp 0 - v.ofLp 0) ≠ 0 := by
      intro x hx hz
      have hxm := Finset.mem_erase.mp hx
      rcases hcol x hxm.2 hz with rfl | ⟨h0, h1⟩
      · exact hxm.1 rfl
      · exact hant x hxm.2 h0 h1
    by_cases hboth :
        (∃ a₁ ∈ T', e0 * (a₁.ofLp 1 - v.ofLp 1) - e1 * (a₁.ofLp 0 - v.ofLp 0) < 0) ∧
        (∃ a₃ ∈ T', 0 < e0 * (a₃.ofLp 1 - v.ofLp 1) - e1 * (a₃.ofLp 0 - v.ofLp 0))
    · obtain ⟨⟨a₁, ha₁, h1⟩, ⟨a₃, ha₃, h3⟩⟩ := hboth
      exact ⟨a₁, (Finset.mem_erase.mp ha₁).2, a₀, ha₀, a₃, (Finset.mem_erase.mp ha₃).2, h1, h3⟩
    · have hT'ne : T'.Nonempty := Finset.card_pos.mp (by omega)
      obtain ⟨a₂, ha₂', hmax⟩ := Finset.exists_max_image T'
        (fun x => e0 * (x.ofLp 0 - v.ofLp 0) + e1 * (x.ofLp 1 - v.ofLp 1)) hT'ne
      have hrem : (T'.erase a₂).Nonempty := by
        rw [← Finset.card_pos, Finset.card_erase_of_mem ha₂']; omega
      obtain ⟨a₃, ha₃'⟩ := hrem
      have ha₃2 : a₃ ≠ a₂ := (Finset.mem_erase.mp ha₃').1
      have ha₃T' : a₃ ∈ T' := (Finset.mem_erase.mp ha₃').2
      have ha₂T : a₂ ∈ T := (Finset.mem_erase.mp ha₂').2
      have ha₃T : a₃ ∈ T := (Finset.mem_erase.mp ha₃T').2
      set c2 := e0 * (a₂.ofLp 0 - v.ofLp 0) + e1 * (a₂.ofLp 1 - v.ofLp 1)
      set s2 := e0 * (a₂.ofLp 1 - v.ofLp 1) - e1 * (a₂.ofLp 0 - v.ofLp 0)
      set c3 := e0 * (a₃.ofLp 0 - v.ofLp 0) + e1 * (a₃.ofLp 1 - v.ofLp 1)
      set s3 := e0 * (a₃.ofLp 1 - v.ofLp 1) - e1 * (a₃.ofLp 0 - v.ofLp 0)
      have hc3_le : c3 ≤ c2 := hmax a₃ ha₃T'
      have hcs2 : c2 ^ 2 + s2 ^ 2 = (r ^ 2) ^ 2 := by
        have h2 : (a₂.ofLp 0 - v.ofLp 0) ^ 2 + (a₂.ofLp 1 - v.ofLp 1) ^ 2 = r ^ 2 := by
          rw [← dist_sq_coords, hdist a₂ ha₂T]
        calc c2 ^ 2 + s2 ^ 2
            = (e0 ^ 2 + e1 ^ 2) *
              ((a₂.ofLp 0 - v.ofLp 0) ^ 2 + (a₂.ofLp 1 - v.ofLp 1) ^ 2) := by ring
          _ = (r ^ 2) ^ 2 := by rw [he2, h2]; ring
      have hcs3 : c3 ^ 2 + s3 ^ 2 = (r ^ 2) ^ 2 := by
        have h3 : (a₃.ofLp 0 - v.ofLp 0) ^ 2 + (a₃.ofLp 1 - v.ofLp 1) ^ 2 = r ^ 2 := by
          rw [← dist_sq_coords, hdist a₃ ha₃T]
        calc c3 ^ 2 + s3 ^ 2
            = (e0 ^ 2 + e1 ^ 2) *
              ((a₃.ofLp 0 - v.ofLp 0) ^ 2 + (a₃.ofLp 1 - v.ofLp 1) ^ 2) := by ring
          _ = (r ^ 2) ^ 2 := by rw [he2, h3]; ring
      have hdet23 : r ^ 2 * ((a₂.ofLp 0 - v.ofLp 0) * (a₃.ofLp 1 - v.ofLp 1) -
          (a₂.ofLp 1 - v.ofLp 1) * (a₃.ofLp 0 - v.ofLp 0)) = c2 * s3 - s2 * c3 := by
        rw [← he2]; ring
      have hsame_pos_or_neg : (0 < s2 ∧ 0 < s3) ∨ (s2 < 0 ∧ s3 < 0) := by
        have hs2ne := hdet_ne a₂ ha₂'
        have hs3ne := hdet_ne a₃ ha₃T'
        rcases lt_or_gt_of_ne hs2ne with h2neg | h2pos
        · rcases lt_or_gt_of_ne hs3ne with h3neg | h3pos
          · exact Or.inr ⟨h2neg, h3neg⟩
          · exact False.elim (hboth ⟨⟨a₂, ha₂', h2neg⟩, ⟨a₃, ha₃T', h3pos⟩⟩)
        · rcases lt_or_gt_of_ne hs3ne with h3neg | h3pos
          · exact False.elim (hboth ⟨⟨a₃, ha₃T', h3neg⟩, ⟨a₂, ha₂', h2pos⟩⟩)
          · exact Or.inl ⟨h2pos, h3pos⟩
      have hc3_lt : c3 < c2 := by
        refine lt_of_le_of_ne hc3_le fun heqc => ?_
        have hs_eq : s3 = s2 := by
          have hsq : s3 ^ 2 = s2 ^ 2 := by linear_combination hcs3 - hcs2 - (c3 + c2) * heqc
          rcases hsame_pos_or_neg with ⟨h2, h3⟩ | ⟨h2, h3⟩ <;> nlinarith only [hsq, h2, h3]
        have hd0 : e0 * (a₃.ofLp 0 - a₂.ofLp 0) + e1 * (a₃.ofLp 1 - a₂.ofLp 1) = 0 := by
          linear_combination heqc
        have hd1 : e0 * (a₃.ofLp 1 - a₂.ofLp 1) - e1 * (a₃.ofLp 0 - a₂.ofLp 0) = 0 := by
          linear_combination hs_eq
        have hsq0 : r ^ 2 * ((a₃.ofLp 0 - a₂.ofLp 0) ^ 2 + (a₃.ofLp 1 - a₂.ofLp 1) ^ 2) = 0 := by
          calc r ^ 2 * ((a₃.ofLp 0 - a₂.ofLp 0) ^ 2 + (a₃.ofLp 1 - a₂.ofLp 1) ^ 2)
              = (e0 ^ 2 + e1 ^ 2) *
                ((a₃.ofLp 0 - a₂.ofLp 0) ^ 2 + (a₃.ofLp 1 - a₂.ofLp 1) ^ 2) := by rw [he2]
            _ = (e0 * (a₃.ofLp 0 - a₂.ofLp 0) + e1 * (a₃.ofLp 1 - a₂.ofLp 1)) ^ 2 +
                (e0 * (a₃.ofLp 1 - a₂.ofLp 1) - e1 * (a₃.ofLp 0 - a₂.ofLp 0)) ^ 2 := by ring
            _ = 0 := by rw [hd0, hd1]; ring
        have hzero : (a₃.ofLp 0 - a₂.ofLp 0) ^ 2 + (a₃.ofLp 1 - a₂.ofLp 1) ^ 2 = 0 :=
          (mul_eq_zero.mp hsq0).resolve_left (ne_of_gt hr2)
        have h0 : a₃.ofLp 0 - a₂.ofLp 0 = 0 := by nlinarith only [hzero]
        have h1 : a₃.ofLp 1 - a₂.ofLp 1 = 0 := by nlinarith only [hzero]
        exact ha₃2 (pt_eq_of_coords (by linarith only [h0]) (by linarith only [h1]))
      rcases hsame_pos_or_neg with ⟨h2pos, h3pos⟩ | ⟨h2neg, h3neg⟩
      · have hcs_pos : 0 < c2 * s3 - s2 * c3 :=
          det_pos_of_circle_order hcs2 hcs3 hc3_lt h2pos h3pos
        refine ⟨a₀, ha₀, a₂, ha₂T, a₃, ha₃T, ?_, ?_⟩
        · change (a₂.ofLp 0 - v.ofLp 0) * e1 - (a₂.ofLp 1 - v.ofLp 1) * e0 < 0
          linarith only [h2pos]
        · exact pos_of_mul_pos_right (hdet23.symm ▸ hcs_pos) (le_of_lt hr2)
      · have hcs_pos' : 0 < c2 * (-s3) - (-s2) * c3 :=
          det_pos_of_circle_order (R := (r ^ 2) ^ 2)
            (by rw [neg_sq]; exact hcs2) (by rw [neg_sq]; exact hcs3)
            hc3_lt (neg_pos.mpr h2neg) (neg_pos.mpr h3neg)
        have hcs_neg : c2 * s3 - s2 * c3 < 0 := by linarith only [hcs_pos']
        refine ⟨a₃, ha₃T, a₂, ha₂T, a₀, ha₀, ?_, ?_⟩
        · have hneg' : 0 < r ^ 2 * (-((a₂.ofLp 0 - v.ofLp 0) * (a₃.ofLp 1 - v.ofLp 1) -
              (a₂.ofLp 1 - v.ofLp 1) * (a₃.ofLp 0 - v.ofLp 0))) := by
            linarith only [hdet23, hcs_neg]
          have hpos' := pos_of_mul_pos_right hneg' (le_of_lt hr2)
          linarith only [hpos']
        · change 0 < (a₂.ofLp 0 - v.ofLp 0) * e1 - (a₂.ofLp 1 - v.ofLp 1) * e0
          linarith only [h2neg]

lemma exists_dist_gt_of_mem_convexHull_erase
    {S : Finset (EuclideanSpace ℝ (Fin 2))} {x y : EuclideanSpace ℝ (Fin 2)}
    (hx : x ∈ convexHull ℝ ((S.erase x : Finset _) : Set _)) :
    ∃ u ∈ S.erase x, dist x y < dist u y := by
  let t := S.erase x
  rw [Finset.convexHull_eq] at hx
  obtain ⟨w, hw0, hwsum, hcm⟩ := hx
  rw [Finset.centerMass_eq_of_sum_1 t id hwsum] at hcm
  have hcoord : ∀ i : Fin 2, ∑ u ∈ t, w u * u.ofLp i = x.ofLp i := by
    intro i
    have hi := congrArg (fun p : EuclideanSpace ℝ (Fin 2) => p.ofLp i) hcm
    simpa [smul_eq_mul] using hi
  have hdiff0 : ∑ u ∈ t, w u * (u.ofLp 0 - x.ofLp 0) = 0 := by
    have : ∑ u ∈ t, w u * (u.ofLp 0 - x.ofLp 0) =
        (∑ u ∈ t, w u * u.ofLp 0) - (∑ u ∈ t, w u) * x.ofLp 0 := by
      rw [Finset.sum_mul, ← Finset.sum_sub_distrib]
      refine Finset.sum_congr rfl fun u _ => by ring
    rw [this, hcoord 0, hwsum, one_mul, sub_self]
  have hdiff1 : ∑ u ∈ t, w u * (u.ofLp 1 - x.ofLp 1) = 0 := by
    have : ∑ u ∈ t, w u * (u.ofLp 1 - x.ofLp 1) =
        (∑ u ∈ t, w u * u.ofLp 1) - (∑ u ∈ t, w u) * x.ofLp 1 := by
      rw [Finset.sum_mul, ← Finset.sum_sub_distrib]
      refine Finset.sum_congr rfl fun u _ => by ring
    rw [this, hcoord 1, hwsum, one_mul, sub_self]
  have hvar : ∑ u ∈ t, w u * dist u y ^ 2 =
      dist x y ^ 2 + ∑ u ∈ t, w u * dist u x ^ 2 := by
    have hpt : ∀ u ∈ t, w u * dist u y ^ 2 =
        w u * dist x y ^ 2 + w u * dist u x ^ 2 +
        2 * (x.ofLp 0 - y.ofLp 0) * (w u * (u.ofLp 0 - x.ofLp 0)) +
        2 * (x.ofLp 1 - y.ofLp 1) * (w u * (u.ofLp 1 - x.ofLp 1)) := by
      intro u _
      rw [dist_sq_coords u y, dist_sq_coords x y, dist_sq_coords u x]
      ring
    calc ∑ u ∈ t, w u * dist u y ^ 2
        = ∑ u ∈ t, (w u * dist x y ^ 2 + w u * dist u x ^ 2 +
            2 * (x.ofLp 0 - y.ofLp 0) * (w u * (u.ofLp 0 - x.ofLp 0)) +
            2 * (x.ofLp 1 - y.ofLp 1) * (w u * (u.ofLp 1 - x.ofLp 1))) :=
          Finset.sum_congr rfl hpt
      _ = (∑ u ∈ t, w u) * dist x y ^ 2 + (∑ u ∈ t, w u * dist u x ^ 2) +
          2 * (x.ofLp 0 - y.ofLp 0) * (∑ u ∈ t, w u * (u.ofLp 0 - x.ofLp 0)) +
          2 * (x.ofLp 1 - y.ofLp 1) * (∑ u ∈ t, w u * (u.ofLp 1 - x.ofLp 1)) := by
          simp only [Finset.sum_add_distrib, Finset.sum_mul, Finset.mul_sum]
      _ = dist x y ^ 2 + ∑ u ∈ t, w u * dist u x ^ 2 := by
          rw [hwsum, one_mul, hdiff0, hdiff1]; ring
  have hexpos : ∃ u₀ ∈ t, 0 < w u₀ := by
    by_contra hall
    push Not at hall
    have hz : ∑ u ∈ t, w u = 0 :=
      Finset.sum_eq_zero fun u hu => le_antisymm (hall u hu) (hw0 u hu)
    linarith only [hwsum, hz]
  obtain ⟨u₀, hu₀, hwu₀⟩ := hexpos
  have hu₀_ne : u₀ ≠ x := (Finset.mem_erase.mp hu₀).1
  have hvar_pos : 0 < ∑ u ∈ t, w u * dist u x ^ 2 := by
    have hterm_pos : 0 < w u₀ * dist u₀ x ^ 2 :=
      mul_pos hwu₀ (sq_pos_of_pos (dist_pos.mpr hu₀_ne))
    have hle : w u₀ * dist u₀ x ^ 2 ≤ ∑ u ∈ t, w u * dist u x ^ 2 :=
      Finset.single_le_sum (f := fun u => w u * dist u x ^ 2)
        (fun u hu => mul_nonneg (hw0 u hu) (sq_nonneg _)) hu₀
    linarith only [hterm_pos, hle]
  have hstrict : dist x y ^ 2 < ∑ u ∈ t, w u * dist u y ^ 2 := by
    linarith only [hvar, hvar_pos]
  by_contra hnone
  push Not at hnone
  have hle : ∑ u ∈ t, w u * dist u y ^ 2 ≤ dist x y ^ 2 := by
    calc ∑ u ∈ t, w u * dist u y ^ 2
        ≤ ∑ u ∈ t, w u * dist x y ^ 2 := by
          refine Finset.sum_le_sum fun u hu => ?_
          exact mul_le_mul_of_nonneg_left
            (pow_le_pow_left₀ dist_nonneg (hnone u hu) 2) (hw0 u hu)
      _ = (∑ u ∈ t, w u) * dist x y ^ 2 := (Finset.sum_mul _ _ _).symm
      _ = dist x y ^ 2 := by rw [hwsum, one_mul]
  linarith only [hstrict, hle]

end OMA.R_erdos_132_R2

namespace OMA.R_erdos_132_R1_H1_R1

open scoped Classical
open OMA.S_erdos_132 (pairMultiplicity rareDistances)
def H1 : Prop :=
  ∀ C : Finset (EuclideanSpace ℝ (Fin 2)),
    (∀ c ∈ C, c ∉ convexHull ℝ (↑(C.erase c) : Set (EuclideanSpace ℝ (Fin 2)))) →
    C.card / 2 ≤ (C.offDiag.image (fun p => dist p.1 p.2)).card
lemma mem_dists {α : Type*} [MetricSpace α] [DecidableEq α] {S : Finset α} {x y : α}
    (hx : x ∈ S) (hy : y ∈ S) (hxy : x ≠ y) :
    dist x y ∈ S.offDiag.image (fun p => dist p.1 p.2) :=
  Finset.mem_image.mpr ⟨(x, y), Finset.mem_offDiag.mpr ⟨hx, hy, hxy⟩, rfl⟩

lemma dists_mono {α : Type*} [MetricSpace α] [DecidableEq α] {S T : Finset α} (h : S ⊆ T) :
    S.offDiag.image (fun p => dist p.1 p.2) ⊆ T.offDiag.image (fun p => dist p.1 p.2) := by
  intro d hd
  obtain ⟨⟨x, y⟩, hxy, rfl⟩ := Finset.mem_image.mp hd
  obtain ⟨hx, hy, hne⟩ := Finset.mem_offDiag.mp hxy
  exact mem_dists (h hx) (h hy) hne

end OMA.R_erdos_132_R1_H1_R1


-- Contact counts and the pair budget
namespace Round132
open scoped Classical
open Finset OMA.S_erdos_132 OMA.R_erdos_132_R2 OMA.R_erdos_132_R1_H1_R1
abbrev P := EuclideanSpace ℝ (Fin 2)
noncomputable abbrev D (S : Finset P) := S.offDiag.image (fun p => dist p.1 p.2)
noncomputable abbrev E (S : Finset P) (r : ℝ) := S.offDiag.filter (fun p => dist p.1 p.2 = r)

/-- The R2 three-neighbor argument with unequal radii. -/
lemma outer_neighbor_gt {v a₁ a₂ a₃ w : EuclideanSpace ℝ (Fin 2)} {r d : ℝ}
    (hr : 0 < r) (ha₁ : dist a₁ v = r) (ha₂ : dist a₂ v = r) (ha₃ : dist a₃ v = r)
    (hw : dist w a₂ = d) (hdr : d ≤ r) (hwv : w ≠ v)
    (hdet₁ : (a₂.ofLp 0 - v.ofLp 0) * (a₁.ofLp 1 - v.ofLp 1) -
      (a₂.ofLp 1 - v.ofLp 1) * (a₁.ofLp 0 - v.ofLp 0) < 0)
    (hdet₃ : 0 < (a₂.ofLp 0 - v.ofLp 0) * (a₃.ofLp 1 - v.ofLp 1) -
      (a₂.ofLp 1 - v.ofLp 1) * (a₃.ofLp 0 - v.ofLp 0)) :
    d < dist w a₁ ∨ d < dist w a₃ := by
  set e0 := a₂.ofLp 0 - v.ofLp 0
  set e1 := a₂.ofLp 1 - v.ofLp 1
  set z10 := a₁.ofLp 0 - v.ofLp 0
  set z11 := a₁.ofLp 1 - v.ofLp 1
  set z30 := a₃.ofLp 0 - v.ofLp 0
  set z31 := a₃.ofLp 1 - v.ofLp 1
  set u0 := w.ofLp 0 - a₂.ofLp 0
  set u1 := w.ofLp 1 - a₂.ofLp 1
  have he2 : e0 ^ 2 + e1 ^ 2 = r ^ 2 := by rw [← dist_sq_coords, ha₂]
  have hz12 : z10 ^ 2 + z11 ^ 2 = r ^ 2 := by rw [← dist_sq_coords, ha₁]
  have hz32 : z30 ^ 2 + z31 ^ 2 = r ^ 2 := by rw [← dist_sq_coords, ha₃]
  have hu2 : u0 ^ 2 + u1 ^ 2 = d ^ 2 := by rw [← dist_sq_coords, hw]
  have hwv_pos : 0 < (e0 + u0) ^ 2 + (e1 + u1) ^ 2 := by
    have h : (e0 + u0) ^ 2 + (e1 + u1) ^ 2 = dist w v ^ 2 := by
      rw [dist_sq_coords]; ring
    rw [h]
    exact sq_pos_of_pos (dist_pos.mpr hwv)
  have hru_pos : 0 < r ^ 2 + (e0 * u0 + e1 * u1) := by
    have hexp : (e0 + u0) ^ 2 + (e1 + u1) ^ 2 = 2 * (r ^ 2 + (e0 * u0 + e1 * u1)) + d^2 - r^2 := by
      linear_combination he2 + hu2
    have hd : 0 ≤ d := hw ▸ dist_nonneg
    nlinarith only [hwv_pos, hexp, hdr, hd]
  have hz1_pos : 0 < r ^ 2 - (e0 * z10 + e1 * z11) := by
    have hexp : (e0 - z10) ^ 2 + (e1 - z11) ^ 2 = 2 * (r ^ 2 - (e0 * z10 + e1 * z11)) := by
      linear_combination he2 + hz12
    have hne : 0 < (e0 - z10) ^ 2 + (e1 - z11) ^ 2 := by
      have h0 : ¬ (e0 = z10 ∧ e1 = z11) := by
        rintro ⟨hx, hy⟩
        have hzero : e0 * z11 - e1 * z10 = 0 := by rw [hx, hy]; ring
        linarith only [hdet₁, hzero]
      by_cases hx : e0 = z10
      · have hy : e1 ≠ z11 := fun h => h0 ⟨hx, h⟩
        have hpos : 0 < (e1 - z11) ^ 2 := sq_pos_of_ne_zero (sub_ne_zero.mpr hy)
        have hnn : 0 ≤ (e0 - z10) ^ 2 := sq_nonneg _
        linarith only [hpos, hnn]
      · have hpos : 0 < (e0 - z10) ^ 2 := sq_pos_of_ne_zero (sub_ne_zero.mpr hx)
        have hnn : 0 ≤ (e1 - z11) ^ 2 := sq_nonneg _
        linarith only [hpos, hnn]
    linarith only [hne, hexp]
  have hz3_pos : 0 < r ^ 2 - (e0 * z30 + e1 * z31) := by
    have hexp : (e0 - z30) ^ 2 + (e1 - z31) ^ 2 = 2 * (r ^ 2 - (e0 * z30 + e1 * z31)) := by
      linear_combination he2 + hz32
    have hne : 0 < (e0 - z30) ^ 2 + (e1 - z31) ^ 2 := by
      have h0 : ¬ (e0 = z30 ∧ e1 = z31) := by
        rintro ⟨hx, hy⟩
        have hzero : e0 * z31 - e1 * z30 = 0 := by rw [hx, hy]; ring
        linarith only [hdet₃, hzero]
      by_cases hx : e0 = z30
      · have hy : e1 ≠ z31 := fun h => h0 ⟨hx, h⟩
        have hpos : 0 < (e1 - z31) ^ 2 := sq_pos_of_ne_zero (sub_ne_zero.mpr hy)
        have hnn : 0 ≤ (e0 - z30) ^ 2 := sq_nonneg _
        linarith only [hpos, hnn]
      · have hpos : 0 < (e0 - z30) ^ 2 := sq_pos_of_ne_zero (sub_ne_zero.mpr hx)
        have hnn : 0 ≤ (e1 - z31) ^ 2 := sq_nonneg _
        linarith only [hpos, hnn]
    linarith only [hne, hexp]
  have hid1 : r ^ 2 * (dist w a₁ ^ 2 - d ^ 2) =
      2 * (r ^ 2 + (e0 * u0 + e1 * u1)) * (r ^ 2 - (e0 * z10 + e1 * z11)) -
      2 * (e0 * z11 - e1 * z10) * (e0 * u1 - e1 * u0) := by
    have hdw1 : dist w a₁ ^ 2 = (e0 - z10 + u0) ^ 2 + (e1 - z11 + u1) ^ 2 := by
      rw [dist_sq_coords]; ring
    rw [hdw1]
    linear_combination
      (r ^ 2 + 2 * (z10 * u0 + z11 * u1)) * he2 + r ^ 2 * hz12 + r ^ 2 * hu2
  have hid3 : r ^ 2 * (dist w a₃ ^ 2 - d ^ 2) =
      2 * (r ^ 2 + (e0 * u0 + e1 * u1)) * (r ^ 2 - (e0 * z30 + e1 * z31)) -
      2 * (e0 * z31 - e1 * z30) * (e0 * u1 - e1 * u0) := by
    have hdw3 : dist w a₃ ^ 2 = (e0 - z30 + u0) ^ 2 + (e1 - z31 + u1) ^ 2 := by
      rw [dist_sq_coords]; ring
    rw [hdw3]
    linear_combination
      (r ^ 2 + 2 * (z30 * u0 + z31 * u1)) * he2 + r ^ 2 * hz32 + r ^ 2 * hu2
  have hr2 : 0 < r ^ 2 := sq_pos_of_pos hr
  by_cases hsign : 0 ≤ e0 * u1 - e1 * u0
  · left
    have hgt : 0 < r ^ 2 * (dist w a₁ ^ 2 - d ^ 2) := by
      rw [hid1]
      have hterm1 : 0 < 2 * (r ^ 2 + (e0 * u0 + e1 * u1)) * (r ^ 2 - (e0 * z10 + e1 * z11)) := by
        positivity
      have hterm2 : 0 ≤ -(2 * (e0 * z11 - e1 * z10) * (e0 * u1 - e1 * u0)) := by
        nlinarith only [hdet₁, hsign]
      linarith only [hterm1, hterm2]
    have hsq : d ^ 2 < dist w a₁ ^ 2 := by nlinarith only [hr2, hgt]
    nlinarith only [hr, hsq, dist_nonneg (x := w) (y := a₁)]
  · right
    have hgt : 0 < r ^ 2 * (dist w a₃ ^ 2 - d ^ 2) := by
      rw [hid3]
      have hterm1 : 0 < 2 * (r ^ 2 + (e0 * u0 + e1 * u1)) * (r ^ 2 - (e0 * z30 + e1 * z31)) := by
        positivity
      have hterm2 : 0 ≤ -(2 * (e0 * z31 - e1 * z30) * (e0 * u1 - e1 * u0)) := by
        nlinarith only [hdet₃, hsign]
      linarith only [hterm1, hterm2]
    have hsq : d ^ 2 < dist w a₃ ^ 2 := by nlinarith only [hr2, hgt]
    nlinarith only [hr, hsq, dist_nonneg (x := w) (y := a₃)]


/- Cross distances and the graph of longer distances. -/
noncomputable def crossPairs (S T : Finset P) (r : ℝ) :=
  (S ×ˢ T).filter (fun p => dist p.1 p.2 = r)

lemma cross_rows (S T : Finset P) (r : ℝ) :
    (crossPairs S T r).card = ∑ x ∈ S, (T.filter fun y => dist x y = r).card := by
  simp only [crossPairs, card_filter, sum_product]

lemma cross_cols (S T : Finset P) (r : ℝ) :
    (crossPairs S T r).card = ∑ y ∈ T, (S.filter fun x => dist x y = r).card := by
  simp only [crossPairs, card_filter, sum_product]
  rw [sum_comm]

lemma cross_flip (S T : Finset P) (r : ℝ) :
    (crossPairs S T r).card = (crossPairs T S r).card := by
  rw [cross_rows, cross_cols]
  exact sum_congr rfl fun x _ => congrArg Finset.card (filter_congr (fun y _ => by rw [dist_comm]))

noncomputable def many (S T : Finset P) (r : ℝ) :=
  T.filter fun y => 2 ≤ (S.filter fun x => dist x y = r).card

lemma cross_trim (S T : Finset P) (r : ℝ) :
    (crossPairs S T r).card + (many S T r).card ≤ (crossPairs S (many S T r) r).card + T.card := by
  let deg (y : P) := (S.filter fun x => dist x y = r).card
  have ht : ∀ y ∈ T, deg y + (if 2 ≤ deg y then 1 else 0) ≤
      (if 2 ≤ deg y then deg y else 0) + 1 := by
    intro y _
    split <;> omega
  have hs := sum_le_sum ht
  rw [sum_add_distrib,sum_add_distrib,← sum_filter,← sum_filter,sum_const,sum_const,
      smul_eq_mul,smul_eq_mul,mul_one,mul_one] at hs
  rw [cross_cols, cross_cols]
  exact hs

lemma cross_high {S T : Finset P} {r : ℝ} (hr : 0 < r)
    (h : ∀ x ∈ S, ∀ y ∈ T, dist x y ≤ r) (X : Finset P) (hX : X ⊆ S) :
    (crossPairs X (many S T r) r).card ≤ 2 * X.card := by
  let M := many S T r
  have two : ∀ x ∈ S, (M.filter fun y => dist x y = r).card ≤ 2 := by
    intro x hx
    by_contra! ht
    obtain ⟨u,hu,v,hv,w,hw,hl,hh⟩ := exists_sandwich_of_three_on_circle
      (v := x) hr _ ht (fun y hy => (dist_comm y x).trans (mem_filter.mp hy).2)
    have hd : 1 < (S.filter fun z => dist z v = r).card :=
      (mem_filter.mp (mem_filter.mp hv).1).2
    obtain ⟨i,hi,j,hj,hij⟩ := one_lt_card.mp hd
    have hz : ∃ z ∈ S, dist z v = r ∧ z ≠ x := by
      by_cases he : i = x
      · exact ⟨j,(mem_filter.mp hj).1,(mem_filter.mp hj).2,he ▸ hij.symm⟩
      · exact ⟨i,(mem_filter.mp hi).1,(mem_filter.mp hi).2,he⟩
    obtain ⟨z,hz,hdz,hne⟩ := hz
    rcases outer_neighbor_gt hr ((dist_comm u x).trans (mem_filter.mp hu).2)
      ((dist_comm v x).trans (mem_filter.mp hv).2)
      ((dist_comm w x).trans (mem_filter.mp hw).2) hdz le_rfl hne hl hh with gt|gt
    · exact gt.not_ge (h z hz u (mem_filter.mp (mem_filter.mp hu).1).1)
    · exact gt.not_ge (h z hz w (mem_filter.mp (mem_filter.mp hw).1).1)
  rw [cross_rows]
  have htwo : ∀ x ∈ X, (M.filter fun y => dist x y = r).card ≤ 2 :=
    fun x hx => two x (hX hx)
  exact (sum_le_sum htwo).trans (by simp [mul_comm])

/-- The number of maximum cross distances is at most the sum of the set sizes.
This does not require any restriction on distances within either set. -/
theorem cross_bound {S T : Finset P} {r : ℝ} (hr : 0 < r)
    (h : ∀ x ∈ S, ∀ y ∈ T, dist x y ≤ r) :
    (crossPairs S T r).card ≤ S.card + T.card := by
  have hs : many T S r ⊆ S := filter_subset _ _
  have ht : many S T r ⊆ T := filter_subset _ _
  have h1 := cross_trim S T r
  have h2 : (crossPairs (many S T r) S r).card + (many T S r).card ≤
      (crossPairs (many S T r) (many T S r) r).card + S.card := by
    let deg (x : P) := ((many S T r).filter fun y => dist y x = r).card
    let d (x : P) := (T.filter fun y => dist y x = r).card
    have hp : ∀ x ∈ S, deg x + (if 2 ≤ d x then 1 else 0) ≤
        (if 2 ≤ d x then deg x else 0) + 1 := by
      intro x _
      have le : deg x ≤ d x := card_le_card (filter_subset_filter _ ht)
      split <;> omega
    have ha := sum_le_sum hp
    rw [sum_add_distrib,sum_add_distrib,← sum_filter,← sum_filter,sum_const,sum_const,
      smul_eq_mul,smul_eq_mul,mul_one,mul_one] at ha
    rw [cross_cols,cross_cols]
    exact ha
  have h3 := cross_high hr h _ hs
  have h4 := cross_high (S := T) (T := S) hr
    (fun y hy x hx => (dist_comm y x).le.trans (h x hx y hy)) _ ht
  rw [cross_flip S (many S T r)] at h1
  rw [cross_flip] at h3
  omega

noncomputable def live (B : Finset P) (r : ℝ) :=
  B.filter fun x => ∃ w ∈ B, dist w x = r

/-- No more than two such points lie at any given radius at least r about an
external pole. This bound also applies when the pole sees a larger diameter. -/
theorem two_contacts {B : Finset P} {a : P} {r R : ℝ}
    (ha : a ∉ B) (hr : 0 < r) (hR : r ≤ R)
    (hB : ∀ u ∈ B, ∀ v ∈ B, dist u v ≤ r) :
    ((live B r).filter fun x => dist x a = R).card ≤ 2 := by
  by_contra! ge
  obtain ⟨x,hx,y,hy,z,hz,hl,ht⟩ := exists_sandwich_of_three_on_circle
    (hr.trans_le hR) _ ge (fun _ h => (mem_filter.mp h).2)
  obtain ⟨w,hw,hwy⟩ := (mem_filter.mp (mem_filter.mp hy).1).2
  have hwa : w ≠ a := fun e => ha (e ▸ hw)
  rcases outer_neighbor_gt (hr.trans_le hR) (mem_filter.mp hx).2
    (mem_filter.mp hy).2 (mem_filter.mp hz).2 hwy hR hwa hl ht with h|h
  · exact h.not_ge (hB w hw x (mem_filter.mp (mem_filter.mp hx).1).1)
  · exact h.not_ge (hB w hw z (mem_filter.mp (mem_filter.mp hz).1).1)

theorem hp {B : Finset P} {r : ℝ} (hr : 0 < r)
    (hB : ∀ u ∈ B, ∀ v ∈ B, dist u v ≤ r) : (E B r).card ≤ 2 * B.card := by
  have hs : E B r ⊆ crossPairs B B r := by
    intro p hp
    obtain ⟨h,hd⟩ := mem_filter.mp hp
    obtain ⟨hu,hv,_⟩ := mem_offDiag.mp h
    exact mem_filter.mpr ⟨mem_product.mpr ⟨hu,hv⟩,hd⟩
  exact (card_le_card hs).trans ((cross_bound hr hB).trans (by omega))

/-- If removing a single point a destroys all longer edges, then at most
n+1 edges have length r. If more than n do, every remaining point lacking
an r-neighbor in the remainder must be at distance r from a. -/
theorem star_count {A : Finset P} {a : P} {r : ℝ}
    (ha : a ∈ A) (hr : 0 < r)
    (hB : ∀ u ∈ A.erase a, ∀ v ∈ A.erase a, dist u v ≤ r) :
    pairMultiplicity A r ≤ A.card + 1 ∧
    (A.card < pairMultiplicity A r →
      ∀ x ∈ A.erase a, x ∉ live (A.erase a) r → dist x a = r) := by
  let B := A.erase a
  let L := live B r
  let N := B.filter fun x => dist x a = r
  have hLB : L ⊆ B := filter_subset _ _
  have hNB : N ⊆ B := filter_subset _ _
  have hE : E A r ⊆ E L r ∪ (({a} ×ˢ N) ∪ (N ×ˢ {a})) := by
    rintro ⟨x,y⟩ h
    obtain ⟨hp,hd⟩ := mem_filter.mp h
    obtain ⟨hx,hy,hxy⟩ := mem_offDiag.mp hp
    change dist x y = r at hd
    change x ≠ y at hxy
    by_cases ex : x = a
    · subst x
      exact mem_union_right _ (mem_union_left _ (mem_product.mpr ⟨mem_singleton_self _,
        mem_filter.mpr ⟨mem_erase.mpr ⟨hxy.symm,hy⟩,(dist_comm y a).trans hd⟩⟩))
    by_cases ey : y = a
    · subst y
      exact mem_union_right _ (mem_union_right _ (mem_product.mpr
        ⟨mem_filter.mpr ⟨mem_erase.mpr ⟨ex,hx⟩,hd⟩,mem_singleton_self _⟩))
    have hxb : x ∈ B := mem_erase.mpr ⟨ex,hx⟩
    have hyb : y ∈ B := mem_erase.mpr ⟨ey,hy⟩
    have hxl : x ∈ L := mem_filter.mpr ⟨hxb,y,hyb,(dist_comm y x).trans hd⟩
    have hyl : y ∈ L := mem_filter.mpr ⟨hyb,x,hxb,hd⟩
    exact mem_union_left _ (mem_filter.mpr ⟨mem_offDiag.mpr ⟨hxl,hyl,hxy⟩,hd⟩)
  have hL := hp (B := L) hr (fun u hu v hv => hB u (hLB hu) v (hLB hv))
  have hc := (card_le_card hE).trans (card_union_le _ _)
  have hd := card_union_le (({a} : Finset P) ×ˢ N) (N ×ˢ ({a} : Finset P))
  simp only [card_product, card_singleton, one_mul, mul_one] at hd
  have hi : (L ∩ N).card ≤ 2 := by
    have hs : L ∩ N ⊆ L.filter (fun x => dist x a = r) := by
      intro x hx
      obtain ⟨hl,hn⟩ := mem_inter.mp hx
      exact mem_filter.mpr ⟨hl,(mem_filter.mp hn).2⟩
    exact (card_le_card hs).trans (two_contacts (notMem_erase _ _) hr le_rfl hB)
  have hu := card_union_add_card_inter L N
  have hs := union_subset hLB hNB
  have hsmall := card_le_card hs
  have hsize : B.card + 1 = A.card := card_erase_add_one ha
  change (E A r).card / 2 ≤ _ ∧ (A.card < (E A r).card / 2 → _)
  refine ⟨by omega, ?_⟩
  intro h x hx hn
  have he : L ∪ N = B := eq_of_subset_of_card_le hs (by omega)
  have hx' : x ∈ L ∪ N := he.symm ▸ (show x ∈ B from hx)
  exact (mem_filter.mp ((mem_union.mp hx').resolve_left hn)).2

abbrev InPosition (C : Finset P) :=
  ∀ c ∈ C, c ∉ convexHull ℝ (↑(C.erase c) : Set P)

def OddCircle : Prop :=
  ∀ C : Finset P, InPosition C → Odd C.card → 3 ≤ C.card →
    (D C).card ≤ C.card / 2 → ∃ z : P, ∃ R : ℝ, ∀ c ∈ C, dist c z = R

/-- An off-centre observer sees at least half the circle, rounded up. -/
theorem off_centre {C : Finset P} {z x : P} {R : ℝ} {U : Finset ℝ}
    (hc : ∀ c ∈ C, dist c z = R) (hx : x ≠ z)
    (hs : ∀ c ∈ C, dist x c ∈ U) : C.card ≤ 2 * U.card := by
  have h : C.card = ∑ d ∈ U, (C.filter fun c => dist x c = d).card :=
    card_eq_sum_card_fiberwise (f := fun c => dist x c) (fun c h => hs c h)
  calc
    C.card = _ := h
    _ ≤ ∑ _d ∈ U, 2 := by
      refine sum_le_sum fun d _ => ?_
      refine le_trans (card_le_card ?_) (card_circle_inter_le_two C x z hx d R)
      intro c h
      obtain ⟨hm,hd⟩ := mem_filter.mp h
      exact mem_filter.mpr ⟨hm,(dist_comm c x).trans hd,hc c hm⟩
    _ = 2 * U.card := by simp [mul_comm]

theorem upper {A : Finset P} {Δ : ℝ} (hΔ : Δ ∈ D A) (hm : ∀ e ∈ D A, e ≤ Δ) :
    ∀ x ∈ A, ∀ y ∈ A, dist x y ≤ Δ := by
  intro x hx y hy
  by_cases h : x = y
  · rw [h,dist_self]; exact (dist_pos_of_mem_image hΔ).le
  exact hm _ (mem_dists hx hy h)

/-- The exact pair budget for a counterexample. The equality branch forces
a unique diameter. -/
theorem budget {A : Finset P} {Δ : ℝ} (hΔ : Δ ∈ D A) (hm : ∀ e ∈ D A, e ≤ Δ)
    (fail : ¬ 2 ≤ (rareDistances A).card) :
    (∀ d ∈ (D A).erase Δ, A.card < pairMultiplicity A d) ∧
    2 * (D A).card ≤ A.card ∧
    (2 * (D A).card = A.card → (E A Δ).card ≤ 2) := by
  have hpos := multiplicity_pos hΔ
  have hlea := hp (dist_pos_of_mem_image hΔ) (upper hΔ hm)
  have hrare : Δ ∈ rareDistances A := by
    refine mem_filter.mpr ⟨hΔ,hpos,?_⟩
    change (E A Δ).card / 2 ≤ _
    omega
  have hh : ∀ d ∈ (D A).erase Δ, A.card < pairMultiplicity A d := by
    intro d hd
    obtain ⟨hne,hin⟩ := mem_erase.mp hd
    by_contra! hle
    have hd' : d ∈ rareDistances A := mem_filter.mpr ⟨hin,multiplicity_pos hin,hle⟩
    exact fail (one_lt_card.mpr ⟨d,hd',Δ,hrare,hne⟩)
  refine ⟨hh,?_⟩
  have hlow : ∀ d ∈ (D A).erase Δ, 2 * (A.card + 1) ≤ (E A d).card := by
    intro d hd
    have h := hh d hd
    change A.card < (E A d).card / 2 at h
    omega
  have hsum : A.offDiag.card = ∑ d ∈ D A, (E A d).card :=
    card_eq_sum_card_fiberwise (f := fun p : P × P => dist p.1 p.2)
      (fun p h => mem_image_of_mem _ h)
  rw [← add_sum_erase _ (fun d => (E A d).card) hΔ, offDiag_card] at hsum
  have hle := card_nsmul_le_sum _ _ _ hlow
  rw [smul_eq_mul] at hle
  have hc := card_erase_add_one hΔ
  have hn : 1 ≤ A.card := by change 1 ≤ (E A Δ).card / 2 at hpos; omega
  have hsq : A.card ≤ A.card * A.card := by nlinarith
  have hbound : (E A Δ).card + ((D A).erase Δ).card * (2 * (A.card + 1)) + A.card ≤
      A.card * A.card := by omega
  constructor
  · by_contra! h
    have h' : A.card ≤ 2 * ((D A).erase Δ).card + 1 := by omega
    have : 2 ≤ (E A Δ).card := by change 1 ≤ (E A Δ).card / 2 at hpos; omega
    nlinarith only [this,hbound,Nat.mul_le_mul_right (A.card+1) h']
  · intro heq
    have h' : 2 * ((D A).erase Δ).card + 2 = A.card := by omega
    nlinarith only [hbound,congrArg (fun m : ℕ => m * (A.card+1)) h']

/-- The convex set consists of non-diameter endpoints which support a second
distance. The witness for the edge need not itself lie in the convex set. -/
theorem position {C A : Finset P} {r : ℝ}
    (hshort : ∀ c ∈ C, ∀ y ∈ A, dist c y ≤ r)
    (hsat : ∀ c ∈ C, ∃ y ∈ A, dist c y = r) : InPosition C := by
  intro c hc hin
  obtain ⟨y,hy,hd⟩ := hsat c hc
  obtain ⟨u,hu,hgt⟩ := exists_dist_gt_of_mem_convexHull_erase (y := y) hin
  exact hgt.not_ge (hd.symm ▸ hshort u (mem_of_mem_erase hu) y hy)

/-- A diameter witnessed by a and b is unique when its ordered fiber has size ≤ 2. -/
theorem unique_pair {A : Finset P} {a b : P} {Δ : ℝ} (ha : a ∈ A) (hb : b ∈ A)
    (hne : a ≠ b) (hd : dist a b = Δ) (hc : (E A Δ).card ≤ 2)
    {x y : P} (hx : x ∈ A) (hy : y ∈ A) (hxy : x ≠ y) (he : dist x y = Δ) :
    (x = a ∧ y = b) ∨ (x = b ∧ y = a) := by
  by_contra h
  have hh : 2 < (E A Δ).card := by
    refine two_lt_card_iff.mpr ⟨(a,b),(b,a),(x,y),?_,?_,?_,?_,?_,?_⟩
    · exact mem_filter.mpr ⟨mem_offDiag.mpr ⟨ha,hb,hne⟩,hd⟩
    · exact mem_filter.mpr ⟨mem_offDiag.mpr ⟨hb,ha,hne.symm⟩,(dist_comm b a).trans hd⟩
    · exact mem_filter.mpr ⟨mem_offDiag.mpr ⟨hx,hy,hxy⟩,he⟩
    · exact fun e => hne (congrArg Prod.fst e)
    · exact fun e => h (.inl ⟨congrArg Prod.fst e.symm,congrArg Prod.snd e.symm⟩)
    · exact fun e => h (.inr ⟨congrArg Prod.fst e.symm,congrArg Prod.snd e.symm⟩)
  omega

end Round132

-- Altman
namespace OMA.AltmanProof

open scoped Classical

private abbrev Pt := EuclideanSpace ℝ (Fin 2)

private def mkPt (x y : ℝ) : Pt :=
  WithLp.toLp 2 (fun i : Fin 2 => if i = 0 then x else y)

@[simp]
private lemma mkPt_zero (x y : ℝ) : mkPt x y 0 = x := rfl

@[simp]
private lemma mkPt_one (x y : ℝ) : mkPt x y 1 = y := rfl

private lemma pt_ext {p q : Pt} (h0 : p 0 = q 0) (h1 : p 1 = q 1) : p = q := by
  ext i
  fin_cases i
  · exact h0
  · exact h1

private def cross2 (u v : Pt) : ℝ :=
  u 0 * v 1 - u 1 * v 0

private lemma dist_sq_eq (p q : Pt) :
    dist p q ^ 2 = (p 0 - q 0) ^ 2 + (p 1 - q 1) ^ 2 := by
  rw [EuclideanSpace.dist_eq, Real.sq_sqrt (by positivity), Fin.sum_univ_two]
  simp only [Real.dist_eq, sq_abs]

private lemma dist_eq_sqrt (p q : Pt) :
    dist p q = Real.sqrt ((p 0 - q 0) ^ 2 + (p 1 - q 1) ^ 2) := by
  rw [← dist_sq_eq, Real.sqrt_sq dist_nonneg]

private lemma cross2_cyclic (a b c : Pt) :
    cross2 (b - a) (c - a) = cross2 (c - b) (a - b) := by
  simp only [cross2, PiLp.sub_apply]
  ring

private lemma cross2_swap_neg (a b c : Pt) :
    cross2 (b - c) (a - c) = -cross2 (b - a) (c - a) := by
  simp only [cross2, PiLp.sub_apply]
  ring

private lemma cross2_sub_origin (o a b c : Pt) :
    cross2 (b - a) (c - a) =
      cross2 (a - o) (b - o) + cross2 (b - o) (c - o) + cross2 (c - o) (a - o) := by
  simp only [cross2, PiLp.sub_apply]
  ring

private lemma cramer2 (u v w : Pt) (h : cross2 u w ≠ 0) :
    v = (cross2 v w / cross2 u w) • u + (cross2 u v / cross2 u w) • w := by
  have hd : u 0 * w 1 - u 1 * w 0 ≠ 0 := h
  apply pt_ext
  · simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul, cross2]
    rw [div_mul_eq_mul_div, div_mul_eq_mul_div, ← add_div, eq_div_iff hd]
    ring
  · simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul, cross2]
    rw [div_mul_eq_mul_div, div_mul_eq_mul_div, ← add_div, eq_div_iff hd]
    ring

private lemma strict_triangle_of_cross2_ne_zero (a b c : Pt)
    (h : cross2 (b - a) (c - a) ≠ 0) :
    dist a c < dist a b + dist b c := by
  have hsq : dist a c ^ 2 < (dist a b + dist b c) ^ 2 := by
    have hac := dist_sq_eq a c
    have hab := dist_sq_eq a b
    have hbc := dist_sq_eq b c
    have hdot_lt : (b 0 - a 0) * (c 0 - b 0) + (b 1 - a 1) * (c 1 - b 1) <
        dist a b * dist b c := by
      have hcr : (b 0 - a 0) * (c 1 - b 1) - (b 1 - a 1) * (c 0 - b 0) ≠ 0 := by
        intro heq
        apply h
        simp only [cross2, PiLp.sub_apply]
        linarith
      have hlag :
          ((b 0 - a 0) * (c 0 - b 0) + (b 1 - a 1) * (c 1 - b 1)) ^ 2 <
            (dist a b * dist b c) ^ 2 := by
        have hpos : 0 < ((b 0 - a 0) * (c 1 - b 1) - (b 1 - a 1) * (c 0 - b 0)) ^ 2 :=
          sq_pos_of_ne_zero hcr
        have hprod : (dist a b * dist b c) ^ 2 = dist a b ^ 2 * dist b c ^ 2 := mul_pow _ _ 2
        rw [hprod, hab, hbc]
        nlinarith
      have hnn : 0 ≤ dist a b * dist b c := mul_nonneg dist_nonneg dist_nonneg
      nlinarith
    have hident :
        (a 0 - c 0) ^ 2 + (a 1 - c 1) ^ 2 =
          ((a 0 - b 0) ^ 2 + (a 1 - b 1) ^ 2) + ((b 0 - c 0) ^ 2 + (b 1 - c 1) ^ 2) +
            2 * ((b 0 - a 0) * (c 0 - b 0) + (b 1 - a 1) * (c 1 - b 1)) := by ring
    nlinarith
  have hnn : 0 ≤ dist a b + dist b c := add_nonneg dist_nonneg dist_nonneg
  nlinarith [dist_nonneg (x := a) (y := c)]

private lemma dist_add_of_segment (a b : Pt) {t : ℝ} (ht0 : 0 ≤ t) (ht1 : t ≤ 1) :
    dist a ((1 - t) • a + t • b) + dist ((1 - t) • a + t • b) b = dist a b := by
  have h1 : dist a ((1 - t) • a + t • b) = t * dist a b := by
    rw [dist_eq_norm, dist_eq_norm]
    have heq : a - ((1 - t) • a + t • b) = t • (a - b) := by
      apply pt_ext <;> simp <;> ring
    rw [heq, norm_smul, Real.norm_eq_abs, abs_of_nonneg ht0]
  have h2 : dist ((1 - t) • a + t • b) b = (1 - t) * dist a b := by
    rw [dist_eq_norm, dist_eq_norm]
    have heq : ((1 - t) • a + t • b) - b = (1 - t) • (a - b) := by
      apply pt_ext <;> simp <;> ring
    rw [heq, norm_smul, Real.norm_eq_abs, abs_of_nonneg (by linarith)]
  rw [h1, h2]
  ring

private lemma dist_homothety (o p q : Pt) {lam : ℝ} (hlam : 0 ≤ lam) :
    dist (o + lam • (p - o)) (o + lam • (q - o)) = lam * dist p q := by
  rw [dist_eq_norm, dist_eq_norm]
  have heq : (o + lam • (p - o)) - (o + lam • (q - o)) = lam • (p - q) := by
    apply pt_ext <;> simp <;> ring
  rw [heq, norm_smul, Real.norm_eq_abs, abs_of_nonneg hlam]

private lemma dist_homothety_center (o p : Pt) {lam : ℝ} (hlam : 0 ≤ lam) :
    dist (o + lam • (p - o)) o = lam * dist p o := by
  simpa using dist_homothety o p o hlam

private noncomputable def centroid (C : Finset Pt) : Pt :=
  ((C.card : ℝ)⁻¹) • ∑ x ∈ C, x

private lemma centroid_combo_ne {C : Finset Pt}
    (hconv : ∀ c ∈ C, c ∉ convexHull ℝ (↑(C.erase c) : Set Pt))
    (hcard : 2 ≤ C.card) {b a c : Pt} (hb : b ∈ C)
    (ha : a ∈ C.erase b) (hc : c ∈ C.erase b)
    {s t : ℝ} (hs : 0 ≤ s) (ht : 0 ≤ t) (hst : s + t ≤ 1) :
    b ≠ (1 - s - t) • centroid C + s • a + t • c := by
  intro hbeq
  set n : ℝ := (C.card : ℝ)
  have hn2 : (2 : ℝ) ≤ n := by dsimp [n]; exact_mod_cast hcard
  have hn0 : 0 < n := by linarith
  set r : ℝ := 1 - s - t
  have hr0 : 0 ≤ r := by linarith
  have hr1 : r ≤ 1 := by linarith
  set denom : ℝ := 1 - r / n
  have hdenom_pos : 0 < denom := by
    have : r / n ≤ 1 / 2 := by
      rw [div_le_div_iff₀ hn0 (by norm_num : (0 : ℝ) < 2)]
      linarith
    linarith
  let w : Pt → ℝ := fun x =>
    (r / n + (if x = a then s else 0) + (if x = c then t else 0)) / denom
  have hw0 : ∀ x ∈ C.erase b, 0 ≤ w x := by
    intro x _
    dsimp [w]
    have h1 : 0 ≤ r / n := div_nonneg hr0 hn0.le
    have h2 : 0 ≤ if x = a then s else 0 := by split_ifs <;> linarith
    have h3 : 0 ≤ if x = c then t else 0 := by split_ifs <;> linarith
    exact div_nonneg (by linarith) hdenom_pos.le
  have hsum_w : ∑ x ∈ C.erase b, w x = 1 := by
    dsimp [w]
    rw [← Finset.sum_div]
    rw [Finset.sum_add_distrib, Finset.sum_add_distrib]
    simp only [Finset.sum_const, nsmul_eq_mul, Finset.sum_ite_eq', ha, hc, ↓reduceIte]
    have hcard_erase : ((C.erase b).card : ℝ) = n - 1 := by
      rw [Finset.card_erase_of_mem hb, Nat.cast_sub (by omega : 1 ≤ C.card)]
      simp [n]
    rw [hcard_erase]
    have hnum : (n - 1) * (r / n) + s + t = denom := by
      dsimp [denom, r]
      field_simp [hn0.ne']
      ring
    rw [hnum, div_self hdenom_pos.ne']
  have hsum_pt : ∑ x ∈ C.erase b, w x • x = b := by
    have hsplit_sum : ∑ x ∈ C, x = b + ∑ x ∈ C.erase b, x :=
      (Finset.add_sum_erase C (fun x => x) hb).symm
    have hcent : r • centroid C = (r / n) • b + (r / n) • ∑ x ∈ C.erase b, x := by
      unfold centroid
      rw [hsplit_sum, smul_add, smul_add, smul_smul, smul_smul]
      have hmul : r * (C.card : ℝ)⁻¹ = r / n := (div_eq_mul_inv r n).symm
      rw [hmul]
    have hnum_sum : ∑ x ∈ C.erase b,
        (r / n + (if x = a then s else 0) + (if x = c then t else 0)) • x = denom • b := by
      have hexp : ∑ x ∈ C.erase b,
          (r / n + (if x = a then s else 0) + (if x = c then t else 0)) • x =
          (∑ x ∈ C.erase b, (r / n) • x) +
          (∑ x ∈ C.erase b, (if x = a then s else 0) • x) +
          (∑ x ∈ C.erase b, (if x = c then t else 0) • x) := by
        simp only [add_smul, Finset.sum_add_distrib]
      rw [hexp, ← Finset.smul_sum]
      have hia : ∑ x ∈ C.erase b, (if x = a then s else 0) • x = s • a := by
        have : ∀ x ∈ C.erase b, (if x = a then s else 0) • x = if x = a then s • x else 0 := by
          intro x _
          split_ifs <;> simp
        rw [Finset.sum_congr rfl this]
        simp [ha]
      have hic : ∑ x ∈ C.erase b, (if x = c then t else 0) • x = t • c := by
        have : ∀ x ∈ C.erase b, (if x = c then t else 0) • x = if x = c then t • x else 0 := by
          intro x _
          split_ifs <;> simp
        rw [Finset.sum_congr rfl this]
        simp [hc]
      rw [hia, hic]
      apply pt_ext
      · have h0 := congrArg (fun p : Pt => p 0) hbeq
        have hc0 := congrArg (fun p : Pt => p 0) hcent
        simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul] at h0 hc0 ⊢
        dsimp [denom, r] at h0 hc0 ⊢
        linarith
      · have h1 := congrArg (fun p : Pt => p 1) hbeq
        have hc1 := congrArg (fun p : Pt => p 1) hcent
        simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul] at h1 hc1 ⊢
        dsimp [denom, r] at h1 hc1 ⊢
        linarith
    have hdiv_sum : ∑ x ∈ C.erase b, w x • x =
        denom⁻¹ • ∑ x ∈ C.erase b,
          (r / n + (if x = a then s else 0) + (if x = c then t else 0)) • x := by
      rw [Finset.smul_sum]
      refine Finset.sum_congr rfl fun x _ => ?_
      dsimp [w]
      rw [div_eq_inv_mul, mul_smul]
    rw [hdiv_sum, hnum_sum, inv_smul_smul₀ hdenom_pos.ne']
  have hmem : b ∈ convexHull ℝ (↑(C.erase b) : Set Pt) := by
    have hcm := Finset.centerMass_mem_convexHull (t := C.erase b) (s := (↑(C.erase b) : Set Pt))
      hw0 (by linarith) (fun x hx => Finset.mem_coe.mpr hx)
    rw [Finset.centerMass_eq_of_sum_1 _ _ hsum_w, hsum_pt] at hcm
    exact hcm
  exact hconv b hb hmem

private lemma centroid_not_mem {C : Finset Pt}
    (hconv : ∀ c ∈ C, c ∉ convexHull ℝ (↑(C.erase c) : Set Pt))
    (hcard : 2 ≤ C.card) :
    centroid C ∉ C := by
  intro hmem
  have hne : (C.erase (centroid C)).Nonempty := by
    rw [← Finset.card_pos, Finset.card_erase_of_mem hmem]
    omega
  obtain ⟨a, ha⟩ := hne
  have := centroid_combo_ne hconv hcard hmem ha ha (s := 0) (t := 0) le_rfl le_rfl (by norm_num)
  simp at this

private def toComplex (u : Pt) : ℂ := ⟨u 0, u 1⟩

private noncomputable def polarAngle (o p : Pt) : ℝ := (toComplex (p - o)).arg

private lemma toComplex_ne_zero {u : Pt} (hu : u ≠ 0) : toComplex u ≠ 0 := by
  intro h
  apply hu
  apply pt_ext
  · simpa [toComplex] using congrArg Complex.re h
  · simpa [toComplex] using congrArg Complex.im h

private lemma pt_coord_polar {u : Pt} (hu : u ≠ 0) :
    u 0 = ‖toComplex u‖ * Real.cos (toComplex u).arg ∧
    u 1 = ‖toComplex u‖ * Real.sin (toComplex u).arg := by
  have hz : toComplex u ≠ 0 := toComplex_ne_zero hu
  have hnorm : ‖toComplex u‖ ≠ 0 := norm_ne_zero_iff.mpr hz
  constructor
  · have hcos := Complex.cos_arg hz
    change Real.cos (toComplex u).arg = u 0 / ‖toComplex u‖ at hcos
    rw [hcos, mul_div_cancel₀ _ hnorm]
  · have hsin := Complex.sin_arg (toComplex u)
    change Real.sin (toComplex u).arg = u 1 / ‖toComplex u‖ at hsin
    rw [hsin, mul_div_cancel₀ _ hnorm]

private lemma cross2_polar {u v : Pt} (hu : u ≠ 0) (hv : v ≠ 0) :
    cross2 u v = ‖toComplex u‖ * ‖toComplex v‖ *
      Real.sin ((toComplex v).arg - (toComplex u).arg) := by
  obtain ⟨hu0, hu1⟩ := pt_coord_polar hu
  obtain ⟨hv0, hv1⟩ := pt_coord_polar hv
  rw [cross2, hu0, hu1, hv0, hv1, Real.sin_sub]
  ring

private lemma polarAngle_injOn {C : Finset Pt}
    (hconv : ∀ c ∈ C, c ∉ convexHull ℝ (↑(C.erase c) : Set Pt))
    (hcard : 2 ≤ C.card) :
    Set.InjOn (polarAngle (centroid C)) (↑C : Set Pt) := by
  intro a ha b hb harg
  by_contra hab
  have haC : a ∈ C := Finset.mem_coe.mp ha
  have hbC : b ∈ C := Finset.mem_coe.mp hb
  have ho : centroid C ∉ C := centroid_not_mem hconv hcard
  have hua : a - centroid C ≠ 0 := sub_ne_zero.mpr (fun h => ho (h ▸ haC))
  have hub : b - centroid C ≠ 0 := sub_ne_zero.mpr (fun h => ho (h ▸ hbC))
  obtain ⟨ha0, ha1⟩ := pt_coord_polar hua
  obtain ⟨hb0, hb1⟩ := pt_coord_polar hub
  set ra := ‖toComplex (a - centroid C)‖
  set rb := ‖toComplex (b - centroid C)‖
  have hra : 0 < ra := norm_pos_iff.mpr (toComplex_ne_zero hua)
  have hrb : 0 < rb := norm_pos_iff.mpr (toComplex_ne_zero hub)
  unfold polarAngle at harg
  rw [← harg] at hb0 hb1
  have hrel0 : rb * (a 0 - centroid C 0) = ra * (b 0 - centroid C 0) := by
    have ha0' : a 0 - centroid C 0 = ra * Real.cos (toComplex (a - centroid C)).arg := ha0
    have hb0' : b 0 - centroid C 0 = rb * Real.cos (toComplex (a - centroid C)).arg := hb0
    rw [ha0', hb0']; ring
  have hrel1 : rb * (a 1 - centroid C 1) = ra * (b 1 - centroid C 1) := by
    have ha1' : a 1 - centroid C 1 = ra * Real.sin (toComplex (a - centroid C)).arg := ha1
    have hb1' : b 1 - centroid C 1 = rb * Real.sin (toComplex (a - centroid C)).arg := hb1
    rw [ha1', hb1']; ring
  rcases le_total rb ra with hle | hle
  · have ha_erase : a ∈ C.erase b := Finset.mem_erase.mpr ⟨hab, haC⟩
    have hne := centroid_combo_ne hconv hcard hbC ha_erase ha_erase
      (s := rb / ra) (t := 0) (div_nonneg hrb.le hra.le) le_rfl
      (by rw [add_zero]; exact (div_le_one hra).mpr hle)
    apply hne
    apply pt_ext
    · simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul, zero_mul, add_zero]
      field_simp [hra.ne']
      linarith
    · simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul, zero_mul, add_zero]
      field_simp [hra.ne']
      linarith
  · have hb_erase : b ∈ C.erase a := Finset.mem_erase.mpr ⟨Ne.symm hab, hbC⟩
    have hne := centroid_combo_ne hconv hcard haC hb_erase hb_erase
      (s := ra / rb) (t := 0) (div_nonneg hra.le hrb.le) le_rfl
      (by rw [add_zero]; exact (div_le_one hrb).mpr hle)
    apply hne
    apply pt_ext
    · simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul, zero_mul, add_zero]
      field_simp [hrb.ne']
      linarith
    · simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul, zero_mul, add_zero]
      field_simp [hrb.ne']
      linarith

private lemma ccw_of_pos_sector {C : Finset Pt}
    (hconv : ∀ c ∈ C, c ∉ convexHull ℝ (↑(C.erase c) : Set Pt))
    (hcard : 2 ≤ C.card) {x y z : Pt}
    (hx : x ∈ C) (hy : y ∈ C) (hz : z ∈ C)
    (hxy : x ≠ y) (hzy : z ≠ y)
    (h1 : 0 < cross2 (x - centroid C) (y - centroid C))
    (h2 : 0 < cross2 (y - centroid C) (z - centroid C))
    (h3 : 0 < cross2 (x - centroid C) (z - centroid C)) :
    0 < cross2 (y - x) (z - x) := by
  by_contra hle
  push Not at hle
  set o := centroid C
  have hcr := cramer2 (x - o) (y - o) (z - o) h3.ne'
  set s := cross2 (y - o) (z - o) / cross2 (x - o) (z - o)
  set t := cross2 (x - o) (y - o) / cross2 (x - o) (z - o)
  have hs : 0 ≤ s := div_nonneg h2.le h3.le
  have ht : 0 ≤ t := div_nonneg h1.le h3.le
  have hst : s + t ≤ 1 := by
    have hsub := cross2_sub_origin o x y z
    have hneg : cross2 (z - o) (x - o) = -cross2 (x - o) (z - o) := by
      simp only [cross2]; ring
    dsimp [s, t]
    rw [← add_div, div_le_one h3]
    linarith
  have hyeq : y = (1 - s - t) • o + s • x + t • z := by
    apply pt_ext
    · have h0 := congrArg (fun p : Pt => p 0) hcr
      simp only [PiLp.sub_apply, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul] at h0 ⊢
      linarith
    · have h1' := congrArg (fun p : Pt => p 1) hcr
      simp only [PiLp.sub_apply, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul] at h1' ⊢
      linarith
  exact centroid_combo_ne hconv hcard hy
    (Finset.mem_erase.mpr ⟨hxy, hx⟩) (Finset.mem_erase.mpr ⟨hzy, hz⟩) hs ht hst hyeq

private lemma ccw_of_polarAngle_lt {C : Finset Pt}
    (hconv : ∀ c ∈ C, c ∉ convexHull ℝ (↑(C.erase c) : Set Pt))
    (hcard : 2 ≤ C.card) {a b c : Pt}
    (ha : a ∈ C) (hb : b ∈ C) (hc : c ∈ C)
    (hab_ang : polarAngle (centroid C) a < polarAngle (centroid C) b)
    (hbc_ang : polarAngle (centroid C) b < polarAngle (centroid C) c) :
    0 < cross2 (b - a) (c - a) := by
  set o := centroid C
  have ho : o ∉ C := centroid_not_mem hconv hcard
  have hab : a ≠ b := fun h => by rw [h] at hab_ang; exact lt_irrefl _ hab_ang
  have hbc : b ≠ c := fun h => by rw [h] at hbc_ang; exact lt_irrefl _ hbc_ang
  have hac : a ≠ c := fun h => by rw [h] at hab_ang; linarith
  have hua : a - o ≠ 0 := sub_ne_zero.mpr (fun h => ho (h ▸ ha))
  have hub : b - o ≠ 0 := sub_ne_zero.mpr (fun h => ho (h ▸ hb))
  have huc : c - o ≠ 0 := sub_ne_zero.mpr (fun h => ho (h ▸ hc))
  set ra := ‖toComplex (a - o)‖
  set rb := ‖toComplex (b - o)‖
  set rc := ‖toComplex (c - o)‖
  have hra : 0 < ra := norm_pos_iff.mpr (toComplex_ne_zero hua)
  have hrb : 0 < rb := norm_pos_iff.mpr (toComplex_ne_zero hub)
  have hrc : 0 < rc := norm_pos_iff.mpr (toComplex_ne_zero huc)
  set θa := (toComplex (a - o)).arg
  set θb := (toComplex (b - o)).arg
  set θc := (toComplex (c - o)).arg
  have hθa_gt : -Real.pi < θa := Complex.neg_pi_lt_arg _
  have hθc_le : θc ≤ Real.pi := Complex.arg_le_pi _
  set α := θb - θa
  set β := θc - θb
  set γ := 2 * Real.pi - (θc - θa)
  have hα0 : 0 < α := sub_pos.mpr hab_ang
  have hβ0 : 0 < β := sub_pos.mpr hbc_ang
  have hγ0 : 0 < γ := by dsimp [γ]; linarith
  have hsum : α + β + γ = 2 * Real.pi := by dsimp [α, β, γ]; ring
  have hcab : cross2 (a - o) (b - o) = ra * rb * Real.sin α := cross2_polar hua hub
  have hcbc : cross2 (b - o) (c - o) = rb * rc * Real.sin β := cross2_polar hub huc
  have hcca : cross2 (c - o) (a - o) = rc * ra * Real.sin γ := by
    rw [cross2_polar huc hua]
    have : θa - θc = γ - 2 * Real.pi := by dsimp [γ]; ring
    rw [this, Real.sin_sub_two_pi]
  have hcac : cross2 (a - o) (c - o) = ra * rc * Real.sin (α + β) := by
    rw [cross2_polar hua huc]
    have : θc - θa = α + β := by dsimp [α, β]; ring
    rw [this]
  have hcba : cross2 (b - o) (a - o) = rb * ra * Real.sin (β + γ) := by
    rw [cross2_polar hub hua]
    have : θa - θb = (β + γ) - 2 * Real.pi := by dsimp [α, β, γ]; ring
    rw [this, Real.sin_sub_two_pi]
  have hccb : cross2 (c - o) (b - o) = rc * rb * Real.sin (γ + α) := by
    rw [cross2_polar huc hub]
    have : θb - θc = (γ + α) - 2 * Real.pi := by dsimp [α, β, γ]; ring
    rw [this, Real.sin_sub_two_pi]
  by_cases hγ : Real.pi < γ
  · have hαβ : α + β < Real.pi := by linarith
    exact ccw_of_pos_sector hconv hcard ha hb hc hab (Ne.symm hbc)
      (by rw [hcab]; exact mul_pos (mul_pos hra hrb) (Real.sin_pos_of_pos_of_lt_pi hα0 (by linarith)))
      (by rw [hcbc]; exact mul_pos (mul_pos hrb hrc) (Real.sin_pos_of_pos_of_lt_pi hβ0 (by linarith)))
      (by rw [hcac]; exact mul_pos (mul_pos hra hrc) (Real.sin_pos_of_pos_of_lt_pi (by linarith) hαβ))
  · by_cases hα : Real.pi < α
    · have hβγ : β + γ < Real.pi := by linarith
      rw [cross2_cyclic]
      exact ccw_of_pos_sector hconv hcard hb hc ha hbc hac
        (by rw [hcbc]; exact mul_pos (mul_pos hrb hrc) (Real.sin_pos_of_pos_of_lt_pi hβ0 (by linarith)))
        (by rw [hcca]; exact mul_pos (mul_pos hrc hra) (Real.sin_pos_of_pos_of_lt_pi hγ0 (by linarith)))
        (by rw [hcba]; exact mul_pos (mul_pos hrb hra) (Real.sin_pos_of_pos_of_lt_pi (by linarith) hβγ))
    · by_cases hβ : Real.pi < β
      · have hγα : γ + α < Real.pi := by linarith
        rw [cross2_cyclic, cross2_cyclic]
        exact ccw_of_pos_sector hconv hcard hc ha hb (Ne.symm hac) (Ne.symm hab)
          (by rw [hcca]; exact mul_pos (mul_pos hrc hra) (Real.sin_pos_of_pos_of_lt_pi hγ0 (by linarith)))
          (by rw [hcab]; exact mul_pos (mul_pos hra hrb) (Real.sin_pos_of_pos_of_lt_pi hα0 (by linarith)))
          (by rw [hccb]; exact mul_pos (mul_pos hrc hrb) (Real.sin_pos_of_pos_of_lt_pi (by linarith) hγα))
      · push Not at hγ hα hβ
        rw [cross2_sub_origin o, hcab, hcbc, hcca]
        have hsα : 0 ≤ Real.sin α := Real.sin_nonneg_of_nonneg_of_le_pi hα0.le hα
        have hsβ : 0 ≤ Real.sin β := Real.sin_nonneg_of_nonneg_of_le_pi hβ0.le hβ
        have hsγ : 0 ≤ Real.sin γ := Real.sin_nonneg_of_nonneg_of_le_pi hγ0.le hγ
        have hlt_one : α < Real.pi ∨ β < Real.pi ∨ γ < Real.pi := by
          by_contra hall
          push Not at hall
          have hpi : 0 < Real.pi := Real.pi_pos
          linarith
        rcases hlt_one with hlt | hlt | hlt
        · have hp := Real.sin_pos_of_pos_of_lt_pi hα0 hlt
          nlinarith [mul_pos hra hrb, mul_nonneg (mul_pos hrb hrc).le hsβ,
            mul_nonneg (mul_pos hrc hra).le hsγ]
        · have hp := Real.sin_pos_of_pos_of_lt_pi hβ0 hlt
          nlinarith [mul_pos hrb hrc, mul_nonneg (mul_pos hra hrb).le hsα,
            mul_nonneg (mul_pos hrc hra).le hsγ]
        · have hp := Real.sin_pos_of_pos_of_lt_pi hγ0 hlt
          nlinarith [mul_pos hrc hra, mul_nonneg (mul_pos hra hrb).le hsα,
            mul_nonneg (mul_pos hrb hrc).le hsβ]

private lemma exists_ccw_enum {C : Finset Pt}
    (hconv : ∀ c ∈ C, c ∉ convexHull ℝ (↑(C.erase c) : Set Pt))
    (hcard : 2 ≤ C.card) :
    ∃ v : Fin C.card → Pt,
      (∀ i, v i ∈ C) ∧
      Function.Injective v ∧
      (∀ i j k : Fin C.card, i < j → j < k → 0 < cross2 (v j - v i) (v k - v i)) := by
  let S := C.image (polarAngle (centroid C))
  have hScard : S.card = C.card := Finset.card_image_of_injOn (polarAngle_injOn hconv hcard)
  let emb : Fin C.card ↪o ℝ := S.orderEmbOfFin hScard
  have hmem : ∀ i : Fin C.card, ∃ p ∈ C, polarAngle (centroid C) p = emb i := by
    intro i
    have hi : emb i ∈ S := Finset.orderEmbOfFin_mem S hScard i
    exact Finset.mem_image.mp hi
  let v : Fin C.card → Pt := fun i => Classical.choose (hmem i)
  have hv_mem : ∀ i, v i ∈ C := fun i => (Classical.choose_spec (hmem i)).1
  have hv_ang : ∀ i, polarAngle (centroid C) (v i) = emb i :=
    fun i => (Classical.choose_spec (hmem i)).2
  refine ⟨v, hv_mem, ?_, ?_⟩
  · intro i j hij
    apply emb.injective
    rw [← hv_ang i, ← hv_ang j, hij]
  · intro i j k hij hjk
    apply ccw_of_polarAngle_lt hconv hcard (hv_mem i) (hv_mem j) (hv_mem k)
    · rw [hv_ang i, hv_ang j]
      exact emb.strictMono hij
    · rw [hv_ang j, hv_ang k]
      exact emb.strictMono hjk

private lemma cyclic_shift_ccw {n : ℕ} (v : Fin n → Pt)
    (hccw : ∀ i j k : Fin n, i < j → j < k → 0 < cross2 (v j - v i) (v k - v i))
    (shift : Fin n) :
    ∀ i j k : Fin n, i < j → j < k →
      let w : Fin n → Pt := fun r =>
        v ⟨(r.val + shift.val) % n, Nat.mod_lt _ (lt_of_le_of_lt (Nat.zero_le _) shift.isLt)⟩
      0 < cross2 (w j - w i) (w k - w i) := by
  intro i j k hij hjk
  dsimp only
  have hn : 0 < n := lt_of_le_of_lt (Nat.zero_le _) shift.isLt
  let pi : Fin n := ⟨(i.val + shift.val) % n, Nat.mod_lt _ hn⟩
  let pj : Fin n := ⟨(j.val + shift.val) % n, Nat.mod_lt _ hn⟩
  let pk : Fin n := ⟨(k.val + shift.val) % n, Nat.mod_lt _ hn⟩
  show 0 < cross2 (v pj - v pi) (v pk - v pi)
  have hi_lt : i.val < j.val := hij
  have hj_lt : j.val < k.val := hjk
  have hk_lt : k.val < n := k.isLt
  have hs_lt : shift.val < n := shift.isLt
  by_cases h1 : k.val + shift.val < n
  · have hpi : pi.val = i.val + shift.val := Nat.mod_eq_of_lt (by omega)
    have hpj : pj.val = j.val + shift.val := Nat.mod_eq_of_lt (by omega)
    have hpk : pk.val = k.val + shift.val := Nat.mod_eq_of_lt h1
    exact hccw pi pj pk (by change pi.val < pj.val; omega) (by change pj.val < pk.val; omega)
  · by_cases h2 : j.val + shift.val < n
    · have hpi : pi.val = i.val + shift.val := Nat.mod_eq_of_lt (by omega)
      have hpj : pj.val = j.val + shift.val := Nat.mod_eq_of_lt h2
      have hpk : pk.val = k.val + shift.val - n := by
        show (k.val + shift.val) % n = _
        rw [Nat.mod_eq_sub_mod (by omega)]
        exact Nat.mod_eq_of_lt (by omega)
      rw [cross2_cyclic, cross2_cyclic]
      exact hccw pk pi pj (by change pk.val < pi.val; omega) (by change pi.val < pj.val; omega)
    · by_cases h3 : i.val + shift.val < n
      · have hpi : pi.val = i.val + shift.val := Nat.mod_eq_of_lt h3
        have hpj : pj.val = j.val + shift.val - n := by
          show (j.val + shift.val) % n = _
          rw [Nat.mod_eq_sub_mod (by omega)]
          exact Nat.mod_eq_of_lt (by omega)
        have hpk : pk.val = k.val + shift.val - n := by
          show (k.val + shift.val) % n = _
          rw [Nat.mod_eq_sub_mod (by omega)]
          exact Nat.mod_eq_of_lt (by omega)
        rw [cross2_cyclic]
        exact hccw pj pk pi (by change pj.val < pk.val; omega) (by change pk.val < pi.val; omega)
      · have hpi : pi.val = i.val + shift.val - n := by
          show (i.val + shift.val) % n = _
          rw [Nat.mod_eq_sub_mod (by omega)]
          exact Nat.mod_eq_of_lt (by omega)
        have hpj : pj.val = j.val + shift.val - n := by
          show (j.val + shift.val) % n = _
          rw [Nat.mod_eq_sub_mod (by omega)]
          exact Nat.mod_eq_of_lt (by omega)
        have hpk : pk.val = k.val + shift.val - n := by
          show (k.val + shift.val) % n = _
          rw [Nat.mod_eq_sub_mod (by omega)]
          exact Nat.mod_eq_of_lt (by omega)
        exact hccw pi pj pk (by change pi.val < pj.val; omega) (by change pj.val < pk.val; omega)

private lemma referee_five_point_coord {L0 : ℝ} (hL0 : 0 < L0)
    {A1 At An : Pt}
    (hyt : 0 < At 1) (hy1 : A1 1 < 0) (hy1n : A1 1 ≤ An 1) (hyn0 : An 1 ≤ 0)
    (hv1t : 0 < cross2 (A1 - mkPt 0 0) (At - mkPt 0 0))
    (h1st : 0 < cross2 (mkPt L0 0 - A1) (At - A1))
    (htvn : 0 ≤ cross2 (mkPt 0 0 - At) (An - At))
    (hn1t : 0 ≤ cross2 (A1 - An) (At - An))
    (hdiam : dist A1 At ≤ dist A1 An) :
    dist (mkPt L0 0) At < dist (mkPt L0 0) (mkPt 0 0) := by
  set Av := mkPt 0 0
  set As := mkPt L0 0
  have hden : 0 < At 1 - A1 1 := by linarith
  set α := (-A1 1) / (At 1 - A1 1)
  have hα0 : 0 < α := div_pos (by linarith) hden
  have hα1 : α < 1 := (div_lt_one hden).mpr (by linarith)
  set Q := (1 - α) • A1 + α • At
  have hQ1 : Q 1 = 0 := by
    simp only [Q, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul, α]
    field_simp [hden.ne']
    ring
  have hQ0_pos : 0 < Q 0 := by
    simp only [cross2, PiLp.sub_apply, Av, mkPt_zero, mkPt_one, sub_zero] at hv1t
    simp only [Q, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul, α]
    have : (1 - -A1 1 / (At 1 - A1 1)) * A1 0 + -A1 1 / (At 1 - A1 1) * At 0 =
        (A1 0 * At 1 - A1 1 * At 0) / (At 1 - A1 1) := by
      field_simp [hden.ne']; ring
    rw [this]
    exact div_pos hv1t hden
  have hQ0_lt : Q 0 < L0 := by
    simp only [cross2, PiLp.sub_apply, As, mkPt_zero, mkPt_one, zero_sub] at h1st
    simp only [Q, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul, α]
    have : L0 - ((1 - -A1 1 / (At 1 - A1 1)) * A1 0 + -A1 1 / (At 1 - A1 1) * At 0) =
        ((L0 - A1 0) * (At 1 - A1 1) - -A1 1 * (At 0 - A1 0)) / (At 1 - A1 1) := by
      field_simp [hden.ne']; ring
    have hpos : 0 < L0 - ((1 - -A1 1 / (At 1 - A1 1)) * A1 0 + -A1 1 / (At 1 - A1 1) * At 0) := by
      rw [this]; exact div_pos h1st hden
    linarith
  set β := (An 1 - A1 1) / (At 1 - A1 1)
  have hβ0 : 0 ≤ β := div_nonneg (by linarith) hden.le
  have hβ1 : β ≤ 1 := (div_le_one hden).mpr (by linarith)
  set P := (1 - β) • A1 + β • At
  have hP1 : P 1 = An 1 := by
    simp only [P, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul, β]
    field_simp [hden.ne']
    ring
  have hA1At : dist A1 P + dist P At = dist A1 At := dist_add_of_segment A1 At hβ0 hβ1
  set lam := (At 1 - An 1) / At 1
  have hlam1 : 1 ≤ lam := (one_le_div hyt).mpr (by linarith)
  have hlam0 : 0 < lam := by linarith
  have hP_hom : P = At + lam • (Q - At) := by
    apply pt_ext
    · simp only [P, Q, PiLp.add_apply, PiLp.sub_apply, PiLp.smul_apply, smul_eq_mul, α, β, lam]
      field_simp [hden.ne', hyt.ne']
      ring
    · simp only [P, Q, PiLp.add_apply, PiLp.sub_apply, PiLp.smul_apply, smul_eq_mul, α, β, lam]
      field_simp [hden.ne', hyt.ne']
      ring
  set W := At + lam • (Av - At)
  have hW1 : W 1 = An 1 := by
    simp only [W, Av, PiLp.add_apply, PiLp.sub_apply, PiLp.smul_apply, smul_eq_mul,
      mkPt_one, lam]
    field_simp [hyt.ne']
    ring
  have hW0_le_An0 : W 0 ≤ An 0 := by
    simp only [cross2, PiLp.sub_apply, Av, mkPt_zero, mkPt_one, zero_sub] at htvn
    have : An 0 - W 0 = ((-At 0) * (An 1 - At 1) - (-At 1) * (An 0 - At 0)) / At 1 := by
      simp only [W, Av, PiLp.add_apply, PiLp.sub_apply, PiLp.smul_apply, smul_eq_mul,
        mkPt_zero, lam]
      field_simp [hyt.ne']
      ring
    have hnn : 0 ≤ An 0 - W 0 := by rw [this]; exact div_nonneg htvn hyt.le
    linarith
  have hAn0_le_P0 : An 0 ≤ P 0 := by
    simp only [cross2, PiLp.sub_apply] at hn1t
    have : P 0 - An 0 =
        ((A1 0 - An 0) * (At 1 - An 1) - (A1 1 - An 1) * (At 0 - An 0)) / (At 1 - A1 1) := by
      simp only [P, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul, β]
      field_simp [hden.ne']
      ring
    have hnn : 0 ≤ P 0 - An 0 := by rw [this]; exact div_nonneg hn1t hden.le
    linarith
  have hdist_PAn : dist P An = P 0 - An 0 := by
    rw [dist_eq_sqrt, hP1, sub_self, zero_pow two_ne_zero, add_zero, Real.sqrt_sq (by linarith)]
  have hdist_PW : dist P W = P 0 - W 0 := by
    rw [dist_eq_sqrt, hP1, hW1, sub_self, zero_pow two_ne_zero, add_zero, Real.sqrt_sq (by linarith)]
  have hPAn_le_PW : dist P An ≤ dist P W := by linarith
  have hPW_eq : dist P W = lam * dist Q Av := by
    rw [hP_hom]
    exact dist_homothety At Q Av hlam0.le
  have hPAt_eq : dist P At = lam * dist Q At := by
    rw [hP_hom]
    exact dist_homothety_center At Q hlam0.le
  have hQAt_le_QAv : dist Q At ≤ dist Q Av := by
    have htri : dist A1 An ≤ dist A1 P + dist P An := dist_triangle A1 P An
    have hchain : lam * dist Q At ≤ lam * dist Q Av := by linarith
    exact le_of_mul_le_mul_left hchain hlam0
  have hdist_AsQ : dist As Q = L0 - Q 0 := by
    rw [dist_eq_sqrt, hQ1]
    simp only [As, mkPt_zero, mkPt_one, sub_zero, sq, mul_zero, add_zero]
    rw [← sq, Real.sqrt_sq (by linarith)]
  have hdist_QAv : dist Q Av = Q 0 := by
    rw [dist_eq_sqrt, hQ1]
    simp only [Av, mkPt_zero, mkPt_one, sub_zero, sq, mul_zero, add_zero]
    rw [← sq, Real.sqrt_sq hQ0_pos.le]
  have hdist_AsAv : dist As Av = L0 := by
    rw [dist_eq_sqrt]
    simp only [As, Av, mkPt_zero, mkPt_one, sub_zero, sq, mul_zero, add_zero]
    rw [← sq, Real.sqrt_sq hL0.le]
  have hcr_ne : cross2 (Q - As) (At - As) ≠ 0 := by
    simp only [cross2, PiLp.sub_apply, hQ1, As, mkPt_zero, mkPt_one, sub_zero]
    nlinarith
  have hstrict : dist As At < dist As Q + dist Q At :=
    strict_triangle_of_cross2_ne_zero As Q At hcr_ne
  linarith

private lemma referee_five_point {A1 As At Av An : Pt}
    (hsv : As ≠ Av)
    (hyt : 0 < cross2 (As - Av) (At - Av))
    (hy1 : cross2 (As - Av) (A1 - Av) < 0)
    (hy1n : cross2 (As - Av) (A1 - Av) ≤ cross2 (As - Av) (An - Av))
    (hyn0 : cross2 (As - Av) (An - Av) ≤ 0)
    (hv1t : 0 < cross2 (A1 - Av) (At - Av))
    (h1st : 0 < cross2 (As - A1) (At - A1))
    (htvn : 0 ≤ cross2 (Av - At) (An - At))
    (hn1t : 0 ≤ cross2 (A1 - An) (At - An))
    (hdiam : dist A1 At ≤ dist A1 An) :
    dist As At < dist As Av := by
  set L0 := dist As Av
  have hL0 : 0 < L0 := dist_pos.mpr hsv
  set c := (As 0 - Av 0) / L0
  set s := (As 1 - Av 1) / L0
  have hcs : c ^ 2 + s ^ 2 = 1 := by
    dsimp [c, s]
    rw [div_pow, div_pow, ← add_div, ← dist_sq_eq]
    exact div_self (pow_ne_zero 2 hL0.ne')
  let T : Pt → Pt := fun p =>
    mkPt (c * (p 0 - Av 0) + s * (p 1 - Av 1)) (-s * (p 0 - Av 0) + c * (p 1 - Av 1))
  have hTAv : T Av = mkPt 0 0 := by
    apply pt_ext <;> simp [T]
  have hTAs : T As = mkPt L0 0 := by
    apply pt_ext
    · simp only [T, mkPt_zero]
      dsimp [c, s]
      rw [div_mul_eq_mul_div, div_mul_eq_mul_div, ← add_div, ← sq, ← sq, ← dist_sq_eq, sq]
      exact mul_div_cancel_right₀ L0 hL0.ne'
    · simp only [T, mkPt_one]
      dsimp [c, s]
      field_simp [hL0.ne']
      ring
  have hTdist : ∀ p q, dist (T p) (T q) = dist p q := by
    intro p q
    rw [dist_eq_sqrt, dist_eq_sqrt]
    congr 1
    simp only [T, mkPt_zero, mkPt_one]
    have hident :
        ((c * (p 0 - Av 0) + s * (p 1 - Av 1)) - (c * (q 0 - Av 0) + s * (q 1 - Av 1))) ^ 2 +
        ((-s * (p 0 - Av 0) + c * (p 1 - Av 1)) - (-s * (q 0 - Av 0) + c * (q 1 - Av 1))) ^ 2 =
        (c ^ 2 + s ^ 2) * ((p 0 - q 0) ^ 2 + (p 1 - q 1) ^ 2) := by ring
    rw [hident, hcs, one_mul]
  have hTcross : ∀ p q r, cross2 (T p - T r) (T q - T r) = cross2 (p - r) (q - r) := by
    intro p q r
    simp only [cross2, PiLp.sub_apply, T, mkPt_zero, mkPt_one]
    have hident :
        ((c * (p 0 - Av 0) + s * (p 1 - Av 1)) - (c * (r 0 - Av 0) + s * (r 1 - Av 1))) *
        ((-s * (q 0 - Av 0) + c * (q 1 - Av 1)) - (-s * (r 0 - Av 0) + c * (r 1 - Av 1))) -
        ((-s * (p 0 - Av 0) + c * (p 1 - Av 1)) - (-s * (r 0 - Av 0) + c * (r 1 - Av 1))) *
        ((c * (q 0 - Av 0) + s * (q 1 - Av 1)) - (c * (r 0 - Av 0) + s * (r 1 - Av 1))) =
        (c ^ 2 + s ^ 2) * ((p 0 - r 0) * (q 1 - r 1) - (p 1 - r 1) * (q 0 - r 0)) := by ring
    rw [hident, hcs, one_mul]
  have hTy : ∀ p, T p 1 = cross2 (As - Av) (p - Av) / L0 := by
    intro p
    simp only [T, mkPt_one, cross2, PiLp.sub_apply]
    dsimp [c, s]
    field_simp [hL0.ne']
    ring
  change dist As At < dist As Av
  rw [← hTdist As At, ← hTdist As Av, hTAs, hTAv]
  refine referee_five_point_coord hL0 (A1 := T A1) (An := T An) ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_
  · rw [hTy]; exact div_pos hyt hL0
  · rw [hTy]; exact div_neg_of_neg_of_pos hy1 hL0
  · rw [hTy, hTy]; exact div_le_div_of_nonneg_right hy1n hL0.le
  · rw [hTy]; exact div_nonpos_of_nonpos_of_nonneg hyn0 hL0.le
  · rw [← hTAv, hTcross]; exact hv1t
  · rw [← hTAs, hTcross]; exact h1st
  · rw [← hTAv, hTcross]; exact htvn
  · rw [hTcross]; exact hn1t
  · rw [hTdist, hTdist]; exact hdiam

private lemma altman_lemma1_left {L : ℕ} (A : Fin (L + 1) → Pt)
    (hccw : ∀ i j k : Fin (L + 1), i < j → j < k → 0 < cross2 (A j - A i) (A k - A i))
    {s t v : Fin (L + 1)}
    (hst : s < t) (htv : t < v) (h0s : (0 : Fin (L + 1)) < s)
    (hy : cross2 (A s - A v) (A 0 - A v) ≤ cross2 (A s - A v) (A (Fin.last L) - A v))
    (hdiam : dist (A 0) (A t) ≤ dist (A 0) (A (Fin.last L))) :
    dist (A s) (A t) < dist (A s) (A v) := by
  have hsv : A s ≠ A v := by
    intro h
    have := hccw s t v hst htv
    rw [h] at this
    simp [cross2] at this
  have hyt : 0 < cross2 (A s - A v) (A t - A v) := by
    have := hccw s t v hst htv
    have heq : cross2 (A s - A v) (A t - A v) = cross2 (A t - A s) (A v - A s) := by
      simp only [cross2, PiLp.sub_apply]; ring
    linarith
  have hy1 : cross2 (A s - A v) (A 0 - A v) < 0 := by
    have := hccw 0 s v h0s (lt_trans hst htv)
    have heq : cross2 (A s - A v) (A 0 - A v) = -cross2 (A s - A 0) (A v - A 0) :=
      cross2_swap_neg (A 0) (A s) (A v)
    linarith
  have hyn0 : cross2 (A s - A v) (A (Fin.last L) - A v) ≤ 0 := by
    rcases eq_or_lt_of_le (Fin.le_last v) with hvL | hvL
    · rw [hvL]; simp [cross2]
    · have := hccw s v (Fin.last L) (lt_trans hst htv) hvL
      have heq : cross2 (A s - A v) (A (Fin.last L) - A v) =
          -cross2 (A v - A s) (A (Fin.last L) - A s) := by
        simp only [cross2, PiLp.sub_apply]; ring
      linarith
  have hv1t : 0 < cross2 (A 0 - A v) (A t - A v) := by
    have := hccw 0 t v (lt_trans h0s hst) htv
    rw [cross2_cyclic, cross2_cyclic] at this
    exact this
  have h1st : 0 < cross2 (A s - A 0) (A t - A 0) := hccw 0 s t h0s hst
  have htvn : 0 ≤ cross2 (A v - A t) (A (Fin.last L) - A t) := by
    rcases eq_or_lt_of_le (Fin.le_last v) with hvL | hvL
    · rw [hvL]; simp only [cross2]; rw [mul_comm, sub_self]
    · exact (hccw t v (Fin.last L) htv hvL).le
  have hn1t : 0 ≤ cross2 (A 0 - A (Fin.last L)) (A t - A (Fin.last L)) := by
    have h0t : (0 : Fin (L + 1)) < t := lt_trans h0s hst
    have htL : t < Fin.last L := lt_of_lt_of_le htv (Fin.le_last v)
    have := hccw 0 t (Fin.last L) h0t htL
    rw [cross2_cyclic, cross2_cyclic] at this
    exact this.le
  exact referee_five_point hsv hyt hy1 hy hyn0 hv1t h1st htvn hn1t hdiam

private lemma altman_lemma1 {L : ℕ} (A : Fin (L + 1) → Pt)
    (hccw : ∀ i j k : Fin (L + 1), i < j → j < k → 0 < cross2 (A j - A i) (A k - A i))
    {s t u v : Fin (L + 1)}
    (hst : s < t) (htv : t < v) (hsu : s < u) (huv : u < v)
    (hne : ¬(s = 0 ∧ v = Fin.last L))
    (hdiam_t : dist (A 0) (A t) ≤ dist (A 0) (A (Fin.last L)))
    (hdiam_u : dist (A u) (A (Fin.last L)) ≤ dist (A 0) (A (Fin.last L))) :
    min (dist (A s) (A t)) (dist (A u) (A v)) < dist (A s) (A v) := by
  rcases le_total (cross2 (A s - A v) (A 0 - A v))
      (cross2 (A s - A v) (A (Fin.last L) - A v)) with hle | hle
  · have h0s : (0 : Fin (L + 1)) < s := by
      rcases eq_or_lt_of_le (Fin.zero_le s) with hs0 | hs0
      · exfalso
        have hvL : v < Fin.last L := by
          rcases eq_or_lt_of_le (Fin.le_last v) with hvL | hvL
          · exact False.elim (hne ⟨hs0.symm, hvL⟩)
          · exact hvL
        have hpos := hccw 0 v (Fin.last L) (lt_of_le_of_lt (Fin.zero_le s) (lt_trans hst htv)) hvL
        rw [← hs0] at hle
        have hzero : cross2 (A 0 - A v) (A 0 - A v) = 0 := by simp only [cross2]; ring
        have hneg : cross2 (A 0 - A v) (A (Fin.last L) - A v) =
            -cross2 (A v - A 0) (A (Fin.last L) - A 0) := by
          simp only [cross2, PiLp.sub_apply]; ring
        linarith
      · exact hs0
    exact lt_of_le_of_lt (min_le_left _ _)
      (altman_lemma1_left A hccw hst htv h0s hle hdiam_t)
  · let R : Pt → Pt := fun p => mkPt (-p 0) (p 1)
    let B : Fin (L + 1) → Pt := fun i => R (A ⟨L - i.val, by omega⟩)
    have hRdist : ∀ p q, dist (R p) (R q) = dist p q := by
      intro p q
      rw [dist_eq_sqrt, dist_eq_sqrt]
      congr 1
      simp only [R, mkPt_zero, mkPt_one]
      ring
    have hRcross : ∀ p q r, cross2 (R p - R r) (R q - R r) = -cross2 (p - r) (q - r) := by
      intro p q r
      simp only [cross2, PiLp.sub_apply, R, mkPt_zero, mkPt_one]
      ring
    have hBccw : ∀ i j k : Fin (L + 1), i < j → j < k → 0 < cross2 (B j - B i) (B k - B i) := by
      intro i j k hij hjk
      let ai : Fin (L + 1) := ⟨L - k.val, by omega⟩
      let aj : Fin (L + 1) := ⟨L - j.val, by omega⟩
      let ak : Fin (L + 1) := ⟨L - i.val, by omega⟩
      have h1 : ai < aj := by change L - k.val < L - j.val; omega
      have h2 : aj < ak := by change L - j.val < L - i.val; omega
      change 0 < cross2 (R (A aj) - R (A ak)) (R (A ai) - R (A ak))
      rw [hRcross, cross2_swap_neg, neg_neg]
      exact hccw ai aj ak h1 h2
    let s' : Fin (L + 1) := ⟨L - v.val, by omega⟩
    let t' : Fin (L + 1) := ⟨L - u.val, by omega⟩
    let v' : Fin (L + 1) := ⟨L - s.val, by omega⟩
    have hs't' : s' < t' := by change L - v.val < L - u.val; omega
    have ht'v' : t' < v' := by change L - u.val < L - s.val; omega
    have hBs' : B s' = R (A v) := by
      dsimp [B, s']
      congr 2; apply Fin.ext; dsimp; omega
    have hBt' : B t' = R (A u) := by
      dsimp [B, t']
      congr 2; apply Fin.ext; dsimp; omega
    have hBv' : B v' = R (A s) := by
      dsimp [B, v']
      congr 2; apply Fin.ext; dsimp; omega
    have hB0 : B 0 = R (A (Fin.last L)) := by
      dsimp [B]
      rfl
    have hBL : B (Fin.last L) = R (A 0) := by
      dsimp [B]
      congr 2; apply Fin.ext; dsimp [Fin.last]; omega
    have hy' : cross2 (B s' - B v') (B 0 - B v') ≤
        cross2 (B s' - B v') (B (Fin.last L) - B v') := by
      rw [hBs', hBv', hB0, hBL, hRcross, hRcross]
      have he1 : -cross2 (A v - A s) (A (Fin.last L) - A s) =
          cross2 (A s - A v) (A (Fin.last L) - A v) := by
        simp only [cross2, PiLp.sub_apply]; ring
      have he2 : -cross2 (A v - A s) (A 0 - A s) =
          cross2 (A s - A v) (A 0 - A v) := by
        simp only [cross2, PiLp.sub_apply]; ring
      linarith
    have h0s' : (0 : Fin (L + 1)) < s' := by
      rcases eq_or_lt_of_le (Fin.zero_le s') with hs0' | hs0'
      · exfalso
        have hvL : v = Fin.last L := by
          apply Fin.ext
          have : s'.val = 0 := by rw [← hs0']; rfl
          dsimp [s', Fin.last] at this ⊢
          omega
        have hs0 : (0 : Fin (L + 1)) < s := by
          rcases eq_or_lt_of_le (Fin.zero_le s) with hs0 | hs0
          · exact False.elim (hne ⟨hs0.symm, hvL⟩)
          · exact hs0
        have hpos := hccw 0 s (Fin.last L) hs0 (lt_of_lt_of_le (lt_trans hst htv) (Fin.le_last v))
        rw [hvL] at hle
        have hzero : cross2 (A s - A (Fin.last L)) (A (Fin.last L) - A (Fin.last L)) = 0 := by
          simp [cross2]
        have hneg : cross2 (A s - A (Fin.last L)) (A 0 - A (Fin.last L)) =
            -cross2 (A s - A 0) (A (Fin.last L) - A 0) :=
          cross2_swap_neg (A 0) (A s) (A (Fin.last L))
        linarith
      · exact hs0'
    have hdiam' : dist (B 0) (B t') ≤ dist (B 0) (B (Fin.last L)) := by
      rw [hB0, hBt', hBL, hRdist, hRdist, dist_comm (A (Fin.last L)), dist_comm (A (Fin.last L))]
      exact hdiam_u
    have hres := altman_lemma1_left B hBccw hs't' ht'v' h0s' hy' hdiam'
    rw [hBs', hBt', hBv', hRdist, hRdist, dist_comm (A v) (A u), dist_comm (A v) (A s)] at hres
    exact lt_of_le_of_lt (min_le_right _ _) hres

private lemma altman_main (C : Finset Pt)
    (hconv : ∀ c ∈ C, c ∉ convexHull ℝ (↑(C.erase c) : Set Pt)) :
    C.card / 2 ≤ (C.offDiag.image (fun p => dist p.1 p.2)).card := by
  set D := C.offDiag.image (fun p => dist p.1 p.2)
  by_cases hsmall : C.card < 4
  · by_cases h2 : C.card < 2
    · omega
    · have hcard2 : 1 < C.card := by omega
      obtain ⟨a, ha, b, hb, hab⟩ := Finset.one_lt_card.mp hcard2
      have hmem : dist a b ∈ D :=
        Finset.mem_image.mpr ⟨(a, b), Finset.mem_offDiag.mpr ⟨ha, hb, hab⟩, rfl⟩
      have hpos : 1 ≤ D.card := Finset.card_pos.mpr ⟨_, hmem⟩
      omega
  · push Not at hsmall
    set n := C.card
    have hn4 : 4 ≤ n := hsmall
    have hn0 : 0 < n := by omega
    obtain ⟨v, hv_mem, hv_inj, hv_ccw⟩ := exists_ccw_enum hconv (by omega)
    have hDne : D.Nonempty := by
      have h01 : (⟨0, by omega⟩ : Fin n) ≠ ⟨1, by omega⟩ := by intro h; simp at h
      refine ⟨dist (v ⟨0, by omega⟩) (v ⟨1, by omega⟩), Finset.mem_image.mpr ?_⟩
      exact ⟨(v ⟨0, by omega⟩, v ⟨1, by omega⟩),
        Finset.mem_offDiag.mpr ⟨hv_mem _, hv_mem _, fun h => h01 (hv_inj h)⟩, rfl⟩
    set Δ := D.max' hDne
    have hΔmem : Δ ∈ D := Finset.max'_mem D hDne
    have hΔmax : ∀ d ∈ D, d ≤ Δ := fun d hd => Finset.le_max' D d hd
    have hdist_le_Δ : ∀ i j : Fin n, dist (v i) (v j) ≤ Δ := by
      intro i j
      by_cases hij : i = j
      · subst hij
        rw [dist_self]
        obtain ⟨⟨x, y⟩, hxy, hxyΔ⟩ := Finset.mem_image.mp hΔmem
        rw [← hxyΔ]
        exact dist_nonneg
      · exact hΔmax _ (Finset.mem_image.mpr ⟨(v i, v j),
          Finset.mem_offDiag.mpr ⟨hv_mem i, hv_mem j, fun h => hij (hv_inj h)⟩, rfl⟩)
    let arcLen : Fin n × Fin n → ℕ := fun p => (p.2.val + n - p.1.val) % n
    let diamPairs : Finset (Fin n × Fin n) :=
      Finset.univ.filter (fun p => p.1 ≠ p.2 ∧ dist (v p.1) (v p.2) = Δ)
    have hdiam_ne : diamPairs.Nonempty := by
      obtain ⟨⟨x, y⟩, hxy, hdist⟩ := Finset.mem_image.mp hΔmem
      obtain ⟨hx, hy, hne⟩ := Finset.mem_offDiag.mp hxy
      have hsurj : ∀ c ∈ C, ∃ i : Fin n, v i = c := by
        have himg : Finset.univ.image v = C := by
          refine Finset.eq_of_subset_of_card_le ?_ ?_
          · intro c hc
            obtain ⟨i, _, rfl⟩ := Finset.mem_image.mp hc
            exact hv_mem i
          · rw [Finset.card_image_of_injective _ hv_inj, Finset.card_fin]
        intro c hc
        rw [← himg] at hc
        obtain ⟨i, _, rfl⟩ := Finset.mem_image.mp hc
        exact ⟨i, rfl⟩
      obtain ⟨i, rfl⟩ := hsurj x hx
      obtain ⟨j, rfl⟩ := hsurj y hy
      exact ⟨(i, j), Finset.mem_filter.mpr ⟨Finset.mem_univ _, fun h => hne (congrArg v h), hdist⟩⟩
    obtain ⟨⟨i0, j0⟩, hp0_mem, hp0_max⟩ := Finset.exists_max_image diamPairs arcLen hdiam_ne
    obtain ⟨_, hi0j0, hdist0⟩ := Finset.mem_filter.mp hp0_mem
    dsimp only at hi0j0 hdist0
    have hi0lt : i0.val < n := i0.isLt
    have hj0lt : j0.val < n := j0.isLt
    set L := arcLen (i0, j0)
    have hL_pos : 0 < L := by
      dsimp [L, arcLen]
      by_contra h0
      have hmod0 : (j0.val + n - i0.val) % n = 0 := by omega
      have hdiv : n ∣ j0.val + n - i0.val := Nat.dvd_of_mod_eq_zero hmod0
      obtain ⟨q, hq⟩ := hdiv
      have hlt : j0.val + n - i0.val < 2 * n := by omega
      have hgt : 0 < j0.val + n - i0.val := by omega
      have hq1 : q = 1 := by nlinarith
      rw [hq1, mul_one] at hq
      apply hi0j0
      apply Fin.ext
      omega
    have hL_lt : L < n := Nat.mod_lt _ hn0
    have hrev_mem : (j0, i0) ∈ diamPairs :=
      Finset.mem_filter.mpr ⟨Finset.mem_univ _, hi0j0.symm, (dist_comm _ _).trans hdist0⟩
    have hrev_le : arcLen (j0, i0) ≤ L := hp0_max (j0, i0) hrev_mem
    have harc_add : L + arcLen (j0, i0) = n := by
      dsimp [L, arcLen]
      rcases lt_or_gt_of_ne (Fin.val_ne_of_ne hi0j0) with hlt | hgt
      · have h1 : (j0.val + n - i0.val) % n = j0.val - i0.val := by
          have : j0.val + n - i0.val = (j0.val - i0.val) + n := by omega
          rw [this, Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)]
        have h2 : (i0.val + n - j0.val) % n = i0.val + n - j0.val :=
          Nat.mod_eq_of_lt (by omega)
        omega
      · have h1 : (j0.val + n - i0.val) % n = j0.val + n - i0.val :=
          Nat.mod_eq_of_lt (by omega)
        have h2 : (i0.val + n - j0.val) % n = i0.val - j0.val := by
          have : i0.val + n - j0.val = (i0.val - j0.val) + n := by omega
          rw [this, Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)]
        omega
    have h2L : n ≤ 2 * L := by omega
    have hL2 : 2 ≤ L := by omega
    let w : Fin n → Pt := fun r => v ⟨(r.val + i0.val) % n, Nat.mod_lt _ hn0⟩
    have hw_ccw : ∀ i j k : Fin n, i < j → j < k → 0 < cross2 (w j - w i) (w k - w i) :=
      cyclic_shift_ccw v hv_ccw i0
    let A : Fin (L + 1) → Pt := fun r => w ⟨r.val, by omega⟩
    have hA_ccw : ∀ i j k : Fin (L + 1), i < j → j < k → 0 < cross2 (A j - A i) (A k - A i) := by
      intro i j k hij hjk
      exact hw_ccw ⟨i.val, by omega⟩ ⟨j.val, by omega⟩ ⟨k.val, by omega⟩ hij hjk
    have hA0 : A 0 = v i0 := by
      dsimp [A, w]
      congr 1; apply Fin.ext; dsimp
      rw [zero_add, Nat.mod_eq_of_lt i0.isLt]
    have hAL : A (Fin.last L) = v j0 := by
      dsimp [A, w]
      congr 1; apply Fin.ext; dsimp [Fin.last, L, arcLen]
      have : ((j0.val + n - i0.val) % n + i0.val) % n = j0.val := by
        rw [Nat.mod_add_mod]
        have hadd : j0.val + n - i0.val + i0.val = j0.val + n := by omega
        rw [hadd, Nat.add_mod_right, Nat.mod_eq_of_lt j0.isLt]
      exact this
    have hA_diam : ∀ r : Fin (L + 1), dist (A 0) (A r) ≤ dist (A 0) (A (Fin.last L)) ∧
        dist (A r) (A (Fin.last L)) ≤ dist (A 0) (A (Fin.last L)) := by
      intro r
      rw [hA0, hAL, hdist0]
      exact ⟨hdist_le_Δ _ _, hdist_le_Δ _ _⟩
    have hA_mem_D : ∀ r s : Fin (L + 1), r ≠ s → dist (A r) (A s) ∈ D := by
      intro r s hrs
      have hne_idx : (⟨(r.val + i0.val) % n, Nat.mod_lt _ hn0⟩ : Fin n) ≠
          ⟨(s.val + i0.val) % n, Nat.mod_lt _ hn0⟩ := by
        intro heq
        have hval : (r.val + i0.val) % n = (s.val + i0.val) % n := congrArg Fin.val heq
        apply hrs
        apply Fin.ext
        by_cases hr1 : r.val + i0.val < n <;> by_cases hs1 : s.val + i0.val < n
        · rw [Nat.mod_eq_of_lt hr1, Nat.mod_eq_of_lt hs1] at hval; omega
        · rw [Nat.mod_eq_of_lt hr1, Nat.mod_eq_sub_mod (by omega),
              Nat.mod_eq_of_lt (by omega)] at hval; omega
        · rw [Nat.mod_eq_of_lt hs1, Nat.mod_eq_sub_mod (by omega),
              Nat.mod_eq_of_lt (by omega)] at hval; omega
        · rw [Nat.mod_eq_sub_mod (by omega), Nat.mod_eq_of_lt (by omega),
              Nat.mod_eq_sub_mod (by omega), Nat.mod_eq_of_lt (by omega)] at hval; omega
      exact Finset.mem_image.mpr ⟨(A r, A s),
        Finset.mem_offDiag.mpr ⟨hv_mem _, hv_mem _, fun h => hne_idx (hv_inj h)⟩, rfl⟩
    let spanSet : (k : ℕ) → Finset ℝ := fun k =>
      (Finset.Icc 0 (L - k)).image (fun r =>
        if h : r + k ≤ L then dist (A ⟨r, by omega⟩) (A ⟨r + k, by omega⟩) else 0)
    have hspan_ne : ∀ k, k ≤ L → (spanSet k).Nonempty := by
      intro k hk
      exact Finset.image_nonempty.mpr ⟨0, Finset.mem_Icc.mpr ⟨le_rfl, Nat.zero_le _⟩⟩
    let μ : ℕ → ℝ := fun k =>
      if hk : k ≤ L then (spanSet k).min' (hspan_ne k hk) else 0
    have hμ_mem_D : ∀ k, 1 ≤ k → k ≤ L → μ k ∈ D := by
      intro k hk1 hkL
      have hmin : μ k ∈ spanSet k := by
        dsimp [μ]; rw [dif_pos hkL]; exact Finset.min'_mem _ _
      obtain ⟨r, hr, hreq⟩ := Finset.mem_image.mp hmin
      have hrle : r ≤ L - k := (Finset.mem_Icc.mp hr).2
      have hrk : r + k ≤ L := by omega
      rw [dif_pos hrk] at hreq
      rw [← hreq]
      apply hA_mem_D
      intro h
      have : r = r + k := congrArg Fin.val h
      omega
    have hμ_le : ∀ (k r : ℕ), k ≤ L → (hrk : r + k ≤ L) →
        μ k ≤ dist (A ⟨r, by omega⟩) (A ⟨r + k, by omega⟩) := by
      intro k r hkL hrk
      dsimp [μ]
      rw [dif_pos hkL]
      apply Finset.min'_le
      refine Finset.mem_image.mpr ⟨r, Finset.mem_Icc.mpr ⟨Nat.zero_le r, by omega⟩, ?_⟩
      rw [dif_pos hrk]
    have hμ_step : ∀ k, 2 ≤ k → k ≤ L - 1 → μ (k - 1) < μ k := by
      intro k hk2 hkL1
      have hkL : k ≤ L := by omega
      dsimp [μ]
      rw [dif_pos (by omega : k - 1 ≤ L), dif_pos hkL]
      rw [Finset.lt_min'_iff]
      intro d hd
      obtain ⟨r, hr, rfl⟩ := Finset.mem_image.mp hd
      have hrle : r ≤ L - k := (Finset.mem_Icc.mp hr).2
      have hrk : r + k ≤ L := by omega
      rw [dif_pos hrk]
      let s : Fin (L + 1) := ⟨r, by omega⟩
      let t : Fin (L + 1) := ⟨r + k - 1, by omega⟩
      let u : Fin (L + 1) := ⟨r + 1, by omega⟩
      let vv : Fin (L + 1) := ⟨r + k, by omega⟩
      have hlem := altman_lemma1 A hA_ccw
        (s := s) (t := t) (u := u) (v := vv)
        (by change r < r + k - 1; omega)
        (by change r + k - 1 < r + k; omega)
        (by change r < r + 1; omega)
        (by change r + 1 < r + k; omega)
        (by
          rintro ⟨hs0, hvL⟩
          have h1 : r = 0 := congrArg Fin.val hs0
          have h2 : r + k = L := congrArg Fin.val hvL
          omega)
        (hA_diam t).1
        (hA_diam u).2
      have hleft : (spanSet (k - 1)).min' (hspan_ne (k - 1) (by omega)) ≤ dist (A s) (A t) := by
        have := hμ_le (k - 1) r (by omega) (by omega)
        dsimp [μ] at this
        rw [dif_pos (by omega : k - 1 ≤ L)] at this
        have ht_eq : (⟨r + (k - 1), by omega⟩ : Fin (L + 1)) = t := by
          apply Fin.ext; dsimp [t]; omega
        rw [ht_eq] at this
        exact this
      have hright : (spanSet (k - 1)).min' (hspan_ne (k - 1) (by omega)) ≤ dist (A u) (A vv) := by
        have := hμ_le (k - 1) (r + 1) (by omega) (by omega)
        dsimp [μ] at this
        rw [dif_pos (by omega : k - 1 ≤ L)] at this
        have hv_eq : (⟨r + 1 + (k - 1), by omega⟩ : Fin (L + 1)) = vv := by
          apply Fin.ext; dsimp [vv]; omega
        rw [hv_eq] at this
        exact this
      exact lt_of_le_of_lt (le_min hleft hright) hlem
    have hμ_strict : ∀ a b, 1 ≤ a → a < b → b ≤ L - 1 → μ a < μ b := by
      intro a b ha hab hb
      induction b with
      | zero => omega
      | succ b ih =>
        rcases eq_or_lt_of_le (Nat.lt_succ_iff.mp hab) with rfl | hlt
        · exact hμ_step (a + 1) (by omega) hb
        · exact lt_trans (ih hlt (by omega)) (hμ_step (b + 1) (by omega) hb)
    let Mset := (Finset.Icc 1 (L - 1)).image μ
    have hMsub : Mset ⊆ D := by
      intro d hd
      obtain ⟨k, hk, rfl⟩ := Finset.mem_image.mp hd
      obtain ⟨hk1, hk2⟩ := Finset.mem_Icc.mp hk
      exact hμ_mem_D k hk1 (by omega)
    have hMcard : Mset.card = L - 1 := by
      rw [Finset.card_image_of_injOn]
      · rw [Nat.card_Icc]; omega
      · intro a ha b hb heq
        obtain ⟨ha1, ha2⟩ := Finset.mem_Icc.mp (Finset.mem_coe.mp ha)
        obtain ⟨hb1, hb2⟩ := Finset.mem_Icc.mp (Finset.mem_coe.mp hb)
        rcases lt_trichotomy a b with hlt | rfl | hgt
        · exact absurd heq (ne_of_lt (hμ_strict a b ha1 hlt hb2))
        · rfl
        · exact absurd heq.symm (ne_of_lt (hμ_strict b a hb1 hgt ha2))
    by_cases hbig : n / 2 + 1 ≤ L
    · have hle : Mset.card ≤ D.card := Finset.card_le_card hMsub
      have h1 : n / 2 ≤ L - 1 := Nat.le_sub_of_add_le hbig
      rw [← hMcard] at h1
      exact h1.trans hle
    · have hLeq : L = n / 2 := by omega
      have hn2L : n = 2 * L := by omega
      have hμ_lt_Δ : μ (L - 1) < Δ := by
        have hle1 : μ (L - 1) ≤ dist (A 0) (A ⟨L - 1, by omega⟩) := by
          have h0 := hμ_le (L - 1) 0 (by omega) (by omega)
          have hA0' : (⟨0, by omega⟩ : Fin (L + 1)) = 0 := rfl
          have hAL1' : (⟨0 + (L - 1), by omega⟩ : Fin (L + 1)) = ⟨L - 1, by omega⟩ := by
            apply Fin.ext; simp
          rwa [hA0', hAL1'] at h0
        have hle2 : dist (A 0) (A ⟨L - 1, by omega⟩) ≤ Δ := by
          rw [hA0]; exact hdist_le_Δ _ _
        have hne_Δ : dist (A 0) (A ⟨L - 1, by omega⟩) ≠ Δ := by
          intro heq
          let p1 : Fin n := ⟨(L - 1 + i0.val) % n, Nat.mod_lt _ hn0⟩
          have hp1_ne : p1 ≠ i0 := by
            intro h
            have hval : (L - 1 + i0.val) % n = i0.val := congrArg Fin.val h
            by_cases hc : L - 1 + i0.val < n
            · rw [Nat.mod_eq_of_lt hc] at hval; omega
            · rw [Nat.mod_eq_sub_mod (by omega), Nat.mod_eq_of_lt (by omega)] at hval; omega
          have hp1_mem : (p1, i0) ∈ diamPairs := by
            refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, hp1_ne, ?_⟩
            have hAL1 : A ⟨L - 1, by omega⟩ = v p1 := rfl
            rw [hA0, hAL1] at heq
            rw [dist_comm]
            exact heq
          have harc_gt : L < arcLen (p1, i0) := by
            dsimp [arcLen, p1]
            have hval : (i0.val + n - (L - 1 + i0.val) % n) % n = L + 1 := by
              by_cases hc : L - 1 + i0.val < n
              · rw [Nat.mod_eq_of_lt hc]
                have : i0.val + n - (L - 1 + i0.val) = L + 1 := by omega
                rw [this, Nat.mod_eq_of_lt (by omega)]
              · have hinner : (L - 1 + i0.val) % n = L - 1 + i0.val - n := by
                  rw [Nat.mod_eq_sub_mod (by omega), Nat.mod_eq_of_lt (by omega)]
                rw [hinner]
                have : i0.val + n - (L - 1 + i0.val - n) = (L + 1) + n := by omega
                rw [this, Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)]
            omega
          exact not_le_of_gt harc_gt (hp0_max (p1, i0) hp1_mem)
        exact lt_of_le_of_lt hle1 (lt_of_le_of_ne hle2 hne_Δ)
      have hΔ_not_mem : Δ ∉ Mset := by
        intro hmem
        obtain ⟨k, hk, hkeq⟩ := Finset.mem_image.mp hmem
        obtain ⟨hk1, hk2⟩ := Finset.mem_Icc.mp hk
        rcases eq_or_lt_of_le hk2 with rfl | hlt
        · linarith
        · have := hμ_strict k (L - 1) hk1 hlt le_rfl
          linarith
      have hins_sub : insert Δ Mset ⊆ D := Finset.insert_subset hΔmem hMsub
      have hcard_ins : (insert Δ Mset).card = L := by
        rw [Finset.card_insert_of_notMem hΔ_not_mem, hMcard]
        exact Nat.sub_add_cancel (by omega : 1 ≤ L)
      have hle : (insert Δ Mset).card ≤ D.card := Finset.card_le_card hins_sub
      rw [hcard_ins, hLeq] at hle
      exact hle

end OMA.AltmanProof

theorem Round132.altman : OMA.R_erdos_132_R1_H1_R1.H1 :=
  OMA.AltmanProof.altman_main


-- Convex polygon rigidity
namespace E51

open scoped Classical

abbrev Pt := EuclideanSpace ℝ (Fin 2)

def cross2 (u v : Pt) : ℝ := u 0 * v 1 - u 1 * v 0

theorem pt_ext {p q : Pt} (h0 : p 0 = q 0) (h1 : p 1 = q 1) : p = q := by
  ext i
  fin_cases i
  · exact h0
  · exact h1

theorem cross2_cyc (a b c : Pt) : cross2 (c - b) (a - b) = cross2 (b - a) (c - a) := by
  simp only [cross2, PiLp.sub_apply]
  ring

theorem cross2_rev (a b c : Pt) : cross2 (b - c) (a - c) = -cross2 (b - a) (c - a) := by
  simp only [cross2, PiLp.sub_apply]
  ring

theorem cross2_self (u : Pt) : cross2 u u = 0 := by
  simp only [cross2]
  ring

theorem cross2_zero_left (u : Pt) : cross2 0 u = 0 := by
  simp [cross2]

theorem strict_triangle {a b c : Pt} (h : cross2 (b - a) (c - a) ≠ 0) :
    dist a c < dist a b + dist b c := by
  refine lt_of_le_of_ne (dist_triangle a b c) ?_
  intro heq
  apply h
  have hw : Wbtw ℝ a b c := dist_add_dist_eq_iff.mp heq.symm
  obtain ⟨t, -, rfl⟩ := hw
  simp only [cross2, AffineMap.lineMap_apply_module, PiLp.sub_apply, PiLp.add_apply,
    PiLp.smul_apply, smul_eq_mul]
  ring

theorem dist_add_smul (a u : Pt) {t : ℝ} (ht : 0 ≤ t) : dist a (a + t • u) = t * ‖u‖ := by
  rw [dist_eq_norm, sub_add_cancel_left, norm_neg, norm_smul, Real.norm_eq_abs, abs_of_nonneg ht]

theorem dist_seg_left (a c : Pt) {t : ℝ} (ht : 0 ≤ t) :
    dist a (a + t • (c - a)) = t * dist a c := by
  rw [dist_add_smul a _ ht, dist_comm a c, dist_eq_norm]

theorem dist_seg_right (a c : Pt) {t : ℝ} (ht : t ≤ 1) :
    dist (a + t • (c - a)) c = (1 - t) * dist a c := by
  have h : a + t • (c - a) - c = (1 - t) • (a - c) := by module
  rw [dist_eq_norm, h, norm_smul, Real.norm_eq_abs, abs_of_nonneg (by linarith), dist_eq_norm]

theorem factQ {a b c d : Pt}
    (habc : 0 < cross2 (b - a) (c - a)) (hacd : 0 < cross2 (c - a) (d - a))
    (habd : 0 < cross2 (b - a) (d - a)) (hbcd : 0 < cross2 (c - b) (d - b)) :
    dist a b + dist c d < dist a c + dist b d := by
  obtain ⟨X, hX⟩ : ∃ X, X = cross2 (b - a) (d - a) := ⟨_, rfl⟩
  obtain ⟨Y, hY⟩ : ∃ Y, Y = cross2 (b - a) (c - a) := ⟨_, rfl⟩
  obtain ⟨Z, hZ⟩ : ∃ Z, Z = cross2 (c - a) (d - a) := ⟨_, rfl⟩
  have hW : cross2 (c - b) (d - b) = Y + Z - X := by
    rw [hX, hY, hZ]
    simp only [cross2, PiLp.sub_apply]
    ring
  rw [← hX] at habd
  rw [← hY] at habc
  rw [← hZ] at hacd
  rw [hW] at hbcd
  have hD : 0 < Y + Z := by linarith
  have hD' : Y + Z ≠ 0 := ne_of_gt hD
  have hl0 : 0 < X / (Y + Z) := div_pos habd hD
  have hl1 : X / (Y + Z) < 1 := by
    rw [div_lt_one hD]
    linarith
  have hk0 : 0 < Y / (Y + Z) := div_pos habc hD
  have hk1 : Y / (Y + Z) < 1 := by
    rw [div_lt_one hD]
    linarith

  obtain ⟨p, hp⟩ : ∃ p : Pt, p = a + (X / (Y + Z)) • (c - a) := ⟨_, rfl⟩
  have hp2 : p = b + (Y / (Y + Z)) • (d - b) := by
    have k0 : (Y + Z) * (a 0 - b 0) + X * (c 0 - a 0) - Y * (d 0 - b 0) = 0 := by
      rw [hX, hY, hZ]
      simp only [cross2, PiLp.sub_apply]
      ring
    have k1 : (Y + Z) * (a 1 - b 1) + X * (c 1 - a 1) - Y * (d 1 - b 1) = 0 := by
      rw [hX, hY, hZ]
      simp only [cross2, PiLp.sub_apply]
      ring
    rw [hp]
    apply pt_ext
    · simp only [PiLp.add_apply, PiLp.smul_apply, PiLp.sub_apply, smul_eq_mul]
      field_simp
      linear_combination k0
    · simp only [PiLp.add_apply, PiLp.smul_apply, PiLp.sub_apply, smul_eq_mul]
      field_simp
      linear_combination k1
  have h1 : dist a b < dist a p + dist p b := by
    apply strict_triangle
    rw [hp]
    have h : cross2 (a + (X / (Y + Z)) • (c - a) - a) (b - a) = -(X / (Y + Z) * Y) := by
      rw [hY]
      simp only [cross2, PiLp.add_apply, PiLp.smul_apply, PiLp.sub_apply, smul_eq_mul]
      ring
    rw [h]
    have h' : 0 < X / (Y + Z) * Y := mul_pos hl0 habc
    exact ne_of_lt (by linarith)
  have h2 : dist c d ≤ dist c p + dist p d := dist_triangle c p d
  have e1 : dist a p = X / (Y + Z) * dist a c := by
    rw [hp]
    exact dist_seg_left a c hl0.le
  have e2 : dist p c = (1 - X / (Y + Z)) * dist a c := by
    rw [hp]
    exact dist_seg_right a c hl1.le
  have e3 : dist b p = Y / (Y + Z) * dist b d := by
    rw [hp2]
    exact dist_seg_left b d hk0.le
  have e4 : dist p d = (1 - Y / (Y + Z)) * dist b d := by
    rw [hp2]
    exact dist_seg_right b d hk1.le
  rw [dist_comm p b, e3, e1] at h1
  rw [dist_comm c p, e2, e4] at h2
  linarith

theorem factQ' {a b c d : Pt}
    (habc : 0 < cross2 (b - a) (c - a)) (hacd : 0 < cross2 (c - a) (d - a))
    (habd : 0 < cross2 (b - a) (d - a)) (hbcd : 0 < cross2 (c - b) (d - b)) :
    dist b c + dist a d < dist a c + dist b d := by
  have h := factQ (a := b) (b := c) (c := d) (d := a) hbcd
    (by rw [cross2_cyc]; exact habd) (by rw [cross2_cyc]; exact habc)
    (by rw [cross2_cyc]; exact hacd)
  rw [dist_comm d a, dist_comm c a] at h
  linarith

theorem five_point_aux {a s t w e : Pt} {μ ν α β : ℝ}
    (hμ : 0 < μ) (hμν : μ ≤ ν) (hα : 0 ≤ α) (hαβ : α ≤ β) (hβ : β ≤ 1)
    (hQ : t + μ • (a - t) = s + α • (w - s))
    (hR : t + ν • (e - t) = s + β • (w - s))
    (hnc : cross2 (s + α • (w - s) - s) (t - s) ≠ 0)
    (hdist : dist a t ≤ dist a e) :
    dist s t < dist s w := by
  by_contra hcon
  push Not at hcon
  have hν : 0 < ν := lt_of_lt_of_le hμ hμν
  have h1 : dist s t < dist s (s + α • (w - s)) + dist (s + α • (w - s)) t :=
    strict_triangle hnc
  have h2 : dist s (s + α • (w - s)) = α * dist s w := dist_seg_left s w hα
  have h3 : dist (s + α • (w - s)) t = μ * dist a t := by
    rw [← hQ, dist_comm (t + μ • (a - t)) t, dist_add_smul t _ hμ.le, dist_eq_norm]
  have h4 : ‖ν • (e - t) - μ • (a - t)‖ = (β - α) * dist s w := by
    have h : ν • (e - t) - μ • (a - t) = (β - α) • (w - s) := by
      have l : (t + ν • (e - t)) - (t + μ • (a - t)) = ν • (e - t) - μ • (a - t) := by abel
      have r : (s + β • (w - s)) - (s + α • (w - s)) = (β - α) • (w - s) := by module
      rw [← l, hQ, hR, r]
    rw [h, norm_smul, Real.norm_eq_abs, abs_of_nonneg (by linarith), dist_comm s w, dist_eq_norm]
  have h5 : ν * dist a e ≤ (β - α) * dist s w + (ν - μ) * dist a t := by
    have e1 : ν • (e - a) = (ν • (e - t) - μ • (a - t)) + (μ - ν) • (a - t) := by module
    have e2 : ν * dist a e = ‖ν • (e - a)‖ := by
      rw [norm_smul, Real.norm_eq_abs, abs_of_pos hν, dist_comm a e, dist_eq_norm]
    have e3 : ‖(μ - ν) • (a - t)‖ = (ν - μ) * dist a t := by
      rw [norm_smul, Real.norm_eq_abs, abs_of_nonpos (by linarith), dist_eq_norm]
      ring
    rw [e2, e1, ← h4, ← e3]
    exact norm_add_le _ _
  have k1 : 0 ≤ (1 - β) * dist s w := mul_nonneg (by linarith) dist_nonneg
  have k2 : 0 ≤ ν * (dist a e - dist a t) := mul_nonneg hν.le (by linarith)
  rw [h2, h3] at h1
  nlinarith [k1, k2, h1, h5, hcon]

theorem five_point {a s t w e : Pt} {σ : ℝ}
    (hstw : 0 < σ * cross2 (t - s) (w - s))
    (hasw : 0 < σ * cross2 (s - a) (w - a))
    (hswe : 0 ≤ σ * cross2 (w - s) (e - s))
    (hae : σ * cross2 (a - s) (w - s) ≤ σ * cross2 (e - s) (w - s))
    (hate : 0 ≤ σ * cross2 (t - a) (e - a))
    (htwe : 0 ≤ σ * cross2 (w - t) (e - t))
    (hast : 0 < σ * cross2 (s - a) (t - a))
    (hdist : dist a t ≤ dist a e) :
    dist s t < dist s w := by
  obtain ⟨T, hT⟩ : ∃ T, T = σ * cross2 (t - s) (w - s) := ⟨_, rfl⟩
  obtain ⟨A, hA⟩ : ∃ A, A = σ * cross2 (a - s) (w - s) := ⟨_, rfl⟩
  obtain ⟨E, hE⟩ : ∃ E, E = σ * cross2 (e - s) (w - s) := ⟨_, rfl⟩
  obtain ⟨U, hU⟩ : ∃ U, U = σ * cross2 (s - a) (t - a) := ⟨_, rfl⟩
  obtain ⟨V, hV⟩ : ∃ V, V = σ * cross2 (t - s) (e - s) := ⟨_, rfl⟩
  have hTpos : 0 < T := by
    rw [hT]
    exact hstw
  have hAneg : A < 0 := by
    have h : A = -(σ * cross2 (s - a) (w - a)) := by
      rw [hA]
      simp only [cross2, PiLp.sub_apply]
      ring
    linarith
  have hEle : E ≤ 0 := by
    have h : E = -(σ * cross2 (w - s) (e - s)) := by
      rw [hE]
      simp only [cross2, PiLp.sub_apply]
      ring
    linarith
  have hAE : A ≤ E := by
    rw [hA, hE]
    exact hae
  have hUpos : 0 < U := by
    rw [hU]
    exact hast
  have hTA : 0 < T - A := by linarith
  have hTE : 0 < T - E := by linarith
  have id1 : V * (T - A) - U * (T - E) = T * (σ * cross2 (t - a) (e - a)) := by
    rw [hV, hT, hA, hU, hE]
    simp only [cross2, PiLp.sub_apply]
    ring
  have id2 : T - E - V = σ * cross2 (w - t) (e - t) := by
    rw [hV, hT, hE]
    simp only [cross2, PiLp.sub_apply]
    ring
  have q0 : (T - A) * (t 0 - s 0) + T * (a 0 - t 0) = U * (w 0 - s 0) := by
    rw [hT, hA, hU]
    simp only [cross2, PiLp.sub_apply]
    ring
  have q1 : (T - A) * (t 1 - s 1) + T * (a 1 - t 1) = U * (w 1 - s 1) := by
    rw [hT, hA, hU]
    simp only [cross2, PiLp.sub_apply]
    ring
  have r0 : (T - E) * (t 0 - s 0) + T * (e 0 - t 0) = V * (w 0 - s 0) := by
    rw [hT, hE, hV]
    simp only [cross2, PiLp.sub_apply]
    ring
  have r1 : (T - E) * (t 1 - s 1) + T * (e 1 - t 1) = V * (w 1 - s 1) := by
    rw [hT, hE, hV]
    simp only [cross2, PiLp.sub_apply]
    ring
  have hTA' : T - A ≠ 0 := ne_of_gt hTA
  have hTE' : T - E ≠ 0 := ne_of_gt hTE
  refine five_point_aux (μ := T / (T - A)) (ν := T / (T - E)) (α := U / (T - A))
    (β := V / (T - E)) (div_pos hTpos hTA) ?_ (div_pos hUpos hTA).le ?_ ?_ ?_ ?_ ?_ hdist
  · rw [div_le_div_iff₀ hTA hTE]
    nlinarith
  · rw [div_le_div_iff₀ hTA hTE]
    have h : 0 ≤ T * (σ * cross2 (t - a) (e - a)) := mul_nonneg hTpos.le hate
    linarith
  · rw [div_le_one hTE]
    linarith
  · apply pt_ext
    · simp only [PiLp.add_apply, PiLp.smul_apply, PiLp.sub_apply, smul_eq_mul]
      field_simp
      linear_combination q0
    · simp only [PiLp.add_apply, PiLp.smul_apply, PiLp.sub_apply, smul_eq_mul]
      field_simp
      linear_combination q1
  · apply pt_ext
    · simp only [PiLp.add_apply, PiLp.smul_apply, PiLp.sub_apply, smul_eq_mul]
      field_simp
      linear_combination r0
    · simp only [PiLp.add_apply, PiLp.smul_apply, PiLp.sub_apply, smul_eq_mul]
      field_simp
      linear_combination r1
  · have h : cross2 (s + (U / (T - A)) • (w - s) - s) (t - s) =
        -(U / (T - A) * cross2 (t - s) (w - s)) := by
      simp only [cross2, PiLp.add_apply, PiLp.smul_apply, PiLp.sub_apply, smul_eq_mul]
      ring
    rw [h]
    have hc : cross2 (t - s) (w - s) ≠ 0 := by
      intro h0
      rw [h0, mul_zero] at hstw
      exact lt_irrefl _ hstw
    exact neg_ne_zero.mpr (mul_ne_zero (ne_of_gt (div_pos hUpos hTA)) hc)

structure CcwPolygon (n : ℕ) (v : ℕ → Pt) : Prop where
  per : ∀ i, v (i + n) = v i
  ccw : ∀ i j k, i < j → j < k → k < i + n → 0 < cross2 (v j - v i) (v k - v i)

def Equichordal (v : ℕ → Pt) : Prop :=
  ∀ i k, dist (v i) (v (i + k)) = dist (v 0) (v k)

theorem CcwPolygon.per_mul {n : ℕ} {v : ℕ → Pt} (hv : CcwPolygon n v) (i m : ℕ) :
    v (i + m * n) = v i := by
  induction m with
  | zero => simp
  | succ m ih =>
    have h : i + (m + 1) * n = i + m * n + n := by ring
    rw [h, hv.per, ih]

theorem CcwPolygon.add_mod {n : ℕ} {v : ℕ → Pt} (hv : CcwPolygon n v) (x k : ℕ) :
    v (x + k) = v (x + k % n) := by
  have h := hv.per_mul (x + k % n) (k / n)
  have e : x + k % n + k / n * n = x + k := by
    have h' := Nat.mod_add_div k n
    rw [Nat.mul_comm n (k / n)] at h'
    omega
  rw [e] at h
  exact h

theorem CcwPolygon.ne {n : ℕ} {v : ℕ → Pt} (hv : CcwPolygon n v) (hn : 3 ≤ n)
    {i j : ℕ} (hij : i < j) (hj : j < i + n) : v i ≠ v j := by
  intro h
  rcases Nat.lt_or_ge (j + 1) (i + n) with h1 | h1
  · have h2 := hv.ccw i j (j + 1) hij (by omega) h1
    rw [h, sub_self, cross2_zero_left] at h2
    exact lt_irrefl _ h2
  · have h2 := hv.ccw i (i + 1) j (by omega) (by omega) hj
    rw [← h, sub_self] at h2
    simp [cross2] at h2

theorem CcwPolygon.factQ {n : ℕ} {v : ℕ → Pt} (hv : CcwPolygon n v)
    {i j k l : ℕ} (hij : i < j) (hjk : j < k) (hkl : k < l) (hl : l < i + n) :
    dist (v i) (v j) + dist (v k) (v l) < dist (v i) (v k) + dist (v j) (v l) :=
  E51.factQ (hv.ccw i j k hij hjk (by omega)) (hv.ccw i k l (by omega) hkl hl)
    (hv.ccw i j l hij (by omega) hl) (hv.ccw j k l hjk hkl (by omega))

theorem CcwPolygon.factQ' {n : ℕ} {v : ℕ → Pt} (hv : CcwPolygon n v)
    {i j k l : ℕ} (hij : i < j) (hjk : j < k) (hkl : k < l) (hl : l < i + n) :
    dist (v j) (v k) + dist (v i) (v l) < dist (v i) (v k) + dist (v j) (v l) :=
  E51.factQ' (hv.ccw i j k hij hjk (by omega)) (hv.ccw i k l (by omega) hkl hl)
    (hv.ccw i j l hij (by omega) hl) (hv.ccw j k l hjk hkl (by omega))

theorem CcwPolygon.lemma1 {n : ℕ} {v : ℕ → Pt} (hv : CcwPolygon n v)
    {a b s t u w : ℕ} (has : a ≤ s) (hst : s < t) (htw : t < w) (hsu : s < u) (huw : u < w)
    (hwb : w ≤ b) (hb : b < a + n) (hne : ¬(s = a ∧ w = b))
    (hat : dist (v a) (v t) ≤ dist (v a) (v b))
    (hub : dist (v u) (v b) ≤ dist (v a) (v b)) :
    min (dist (v s) (v t)) (dist (v u) (v w)) < dist (v s) (v w) := by
  have hw1 : ∀ i j k, i < j → j ≤ k → k < i + n → 0 ≤ cross2 (v j - v i) (v k - v i) := by
    intro i j k hij hjk hk
    rcases Nat.eq_or_lt_of_le hjk with rfl | hjk'
    · rw [cross2_self]
    · exact (hv.ccw i j k hij hjk' hk).le
  have hw2 : ∀ i j k, i ≤ j → j < k → k < i + n → 0 ≤ cross2 (v j - v i) (v k - v i) := by
    intro i j k hij hjk hk
    rcases Nat.eq_or_lt_of_le hij with rfl | hij'
    · rw [sub_self, cross2_zero_left]
    · exact (hv.ccw i j k hij' hjk hk).le
  rcases le_or_gt (cross2 (v a - v s) (v w - v s)) (cross2 (v b - v s) (v w - v s)) with hH | hH
  ·
    have has' : a < s := by
      rcases Nat.eq_or_lt_of_le has with rfl | h
      · exfalso
        have hwb' : w < b := by omega
        have h1 := hv.ccw a w b (by omega) hwb' hb
        have h2 : cross2 (v b - v a) (v w - v a) = -cross2 (v w - v a) (v b - v a) := by
          simp only [cross2, PiLp.sub_apply]
          ring
        rw [sub_self, cross2_zero_left, h2] at hH
        linarith
      · exact h
    refine min_lt_of_left_lt ?_
    refine five_point (σ := 1) (a := v a) (s := v s) (t := v t) (w := v w) (e := v b)
      ?_ ?_ ?_ ?_ ?_ ?_ ?_ hat
    · rw [one_mul]
      exact hv.ccw s t w hst htw (by omega)
    · rw [one_mul]
      exact hv.ccw a s w has' (by omega) (by omega)
    · rw [one_mul]
      exact hw1 s w b (by omega) hwb (by omega)
    · rw [one_mul, one_mul]
      exact hH
    · rw [one_mul]
      exact (hv.ccw a t b (by omega) (by omega) hb).le
    · rw [one_mul]
      exact hw1 t w b htw hwb (by omega)
    · rw [one_mul]
      exact hv.ccw a s t has' hst (by omega)
  ·
    have hwb' : w < b := by
      rcases Nat.eq_or_lt_of_le hwb with rfl | h
      · exfalso
        have has' : a < s := by omega
        have h1 := hv.ccw a s w has' (by omega) hb
        have h2 : cross2 (v a - v s) (v w - v s) = -cross2 (v s - v a) (v w - v a) := by
          simp only [cross2, PiLp.sub_apply]
          ring
        rw [cross2_self, h2] at hH
        linarith
      · exact h
    refine min_lt_of_right_lt ?_
    rw [dist_comm (v u) (v w), dist_comm (v s) (v w)]
    refine five_point (σ := -1) (a := v b) (s := v w) (t := v u) (w := v s) (e := v a)
      ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_
    · rw [cross2_rev (v s) (v u) (v w)]
      have h := hv.ccw s u w hsu huw (by omega)
      linarith
    · rw [cross2_rev (v s) (v w) (v b)]
      have h := hv.ccw s w b (by omega) hwb' (by omega)
      linarith
    · rw [cross2_rev (v a) (v s) (v w)]
      have h := hw2 a s w has (by omega) (by omega)
      linarith
    · rw [cross2_rev (v s) (v b) (v w), cross2_rev (v s) (v a) (v w)]
      linarith
    · rw [cross2_rev (v a) (v u) (v b)]
      have h := hv.ccw a u b (by omega) (by omega) hb
      linarith
    · rw [cross2_rev (v a) (v s) (v u)]
      have h := hw2 a s u has hsu (by omega)
      linarith
    · rw [cross2_rev (v u) (v w) (v b)]
      have h := hv.ccw u w b huw hwb' (by omega)
      linarith
    · rw [dist_comm (v b) (v u), dist_comm (v b) (v a)]
      exact hub

noncomputable def rk (S : Finset ℝ) (x : ℝ) : ℕ := (S.filter (fun s => s < x)).card

theorem rk_lt_of_lt {S : Finset ℝ} {x y : ℝ} (hx : x ∈ S) (hxy : x < y) :
    rk S x < rk S y := by
  unfold rk
  apply Finset.card_lt_card
  rw [Finset.ssubset_iff_of_subset]
  · refine ⟨x, ?_, ?_⟩
    · rw [Finset.mem_filter]
      exact ⟨hx, hxy⟩
    · rw [Finset.mem_filter]
      exact fun h => lt_irrefl _ h.2
  · intro s hs
    rw [Finset.mem_filter] at hs ⊢
    exact ⟨hs.1, lt_trans hs.2 hxy⟩

theorem rk_lt_card {S : Finset ℝ} {x : ℝ} (hx : x ∈ S) : rk S x < S.card := by
  unfold rk
  apply Finset.card_lt_card
  rw [Finset.ssubset_iff_of_subset (Finset.filter_subset _ _)]
  refine ⟨x, hx, ?_⟩
  rw [Finset.mem_filter]
  exact fun h => lt_irrefl _ h.2

theorem eq_of_rk_eq {S : Finset ℝ} {x y : ℝ} (hx : x ∈ S) (hy : y ∈ S)
    (h : rk S x = rk S y) : x = y := by
  rcases lt_trichotomy x y with h1 | h1 | h1
  · exact absurd h (ne_of_lt (rk_lt_of_lt hx h1))
  · exact h1
  · exact absurd h.symm (ne_of_lt (rk_lt_of_lt hy h1))

theorem le_of_rk_le {S : Finset ℝ} {x y : ℝ} (hy : y ∈ S) (h : rk S x ≤ rk S y) : x ≤ y := by
  by_contra hlt
  push Not at hlt
  exact absurd (rk_lt_of_lt hy hlt) (not_lt.mpr h)

theorem CcwPolygon.cap_inner {n : ℕ} {v : ℕ → Pt} (hv : CcwPolygon n v) {S : Finset ℝ}
    (hS : ∀ i j, i < j → j < i + n → dist (v i) (v j) ∈ S)
    {a b : ℕ} (hb : b < a + n)
    (hmax : ∀ i j, a ≤ i → i < j → j ≤ b → dist (v i) (v j) ≤ dist (v a) (v b)) :
    ∀ k x y, a < x → y = x + k + 1 → y < b → k ≤ rk S (dist (v x) (v y)) := by
  intro k
  induction k with
  | zero =>
    intro x y _ _ _
    exact Nat.zero_le _
  | succ k ih =>
    intro x y hax hy hyb
    have h1 := hv.lemma1 (a := a) (b := b) (s := x) (t := x + k + 1) (u := x + 1) (w := y)
      (le_of_lt hax) (by omega) (by omega) (by omega) (by omega) (by omega) hb (by omega)
      (hmax a (x + k + 1) le_rfl (by omega) (by omega))
      (hmax (x + 1) b (by omega) (by omega) le_rfl)
    have hA := ih x (x + k + 1) hax rfl (by omega)
    have hB := ih (x + 1) y (by omega) (by omega) hyb
    have hSA : dist (v x) (v (x + k + 1)) ∈ S := hS _ _ (by omega) (by omega)
    have hSB : dist (v (x + 1)) (v y) ∈ S := hS _ _ (by omega) (by omega)
    rcases min_lt_iff.mp h1 with h | h
    · have h2 := rk_lt_of_lt hSA h
      omega
    · have h2 := rk_lt_of_lt hSB h
      omega

theorem CcwPolygon.cap_side {n : ℕ} {v : ℕ → Pt} (hv : CcwPolygon n v) {S : Finset ℝ}
    (hS : ∀ i j, i < j → j < i + n → dist (v i) (v j) ∈ S)
    {a b : ℕ} (hab : a < b) (hb : b < a + n)
    (hmax : ∀ i j, a ≤ i → i < j → j ≤ b → dist (v i) (v j) ≤ dist (v a) (v b)) :
    b ≤ a + rk S (dist (v a) (v b)) + 2 := by
  by_contra hcon
  push Not at hcon
  have hin := hv.cap_inner hS hb hmax (b - a - 3) (a + 1) (b - 1) (by omega) (by omega)
    (by omega)
  have hQ := hv.factQ' (i := a) (j := a + 1) (k := b - 1) (l := b) (by omega) (by omega)
    (by omega) hb
  have h1 := hmax a (b - 1) le_rfl (by omega) (by omega)
  have h2 := hmax (a + 1) b (by omega) (by omega) le_rfl
  have hlt : dist (v (a + 1)) (v (b - 1)) < dist (v a) (v b) := by linarith
  have hmem : dist (v (a + 1)) (v (b - 1)) ∈ S := hS _ _ (by omega) (by omega)
  have h3 := rk_lt_of_lt hmem hlt
  omega

theorem CcwPolygon.cap_rigid {n : ℕ} {v : ℕ → Pt} (hv : CcwPolygon n v) {S : Finset ℝ}
    (hS : ∀ i j, i < j → j < i + n → dist (v i) (v j) ∈ S)
    {a b : ℕ} (hab : a + 1 < b) (hb : b < a + n) (hcard : a + S.card + 1 ≤ b)
    (hmax : ∀ i j, a ≤ i → i < j → j ≤ b → dist (v i) (v j) ≤ dist (v a) (v b)) :
    dist (v a) (v (b - 1)) = dist (v a) (v b) ∧
      dist (v (a + 1)) (v b) = dist (v a) (v b) := by
  have hσ : dist (v a) (v b) ∈ S := hS _ _ (by omega) hb
  have hσr := rk_lt_card hσ
  have hα := hmax a (b - 1) le_rfl (by omega) (by omega)
  have hβ := hmax (a + 1) b (by omega) (by omega) le_rfl
  have hαS : dist (v a) (v (b - 1)) ∈ S := hS _ _ (by omega) (by omega)
  have hβS : dist (v (a + 1)) (v b) ∈ S := hS _ _ (by omega) (by omega)
  have key : ∀ x ∈ S, x < dist (v a) (v b) →
      (a + 2 < b → dist (v (a + 1)) (v (b - 1)) < x) → False := by
    intro x hx hlt hι
    have h1 := rk_lt_of_lt hx hlt
    rcases Nat.lt_or_ge (a + 2) b with h3 | h3
    · have hin := hv.cap_inner hS hb hmax (b - a - 3) (a + 1) (b - 1) (by omega) (by omega)
        (by omega)
      have hιS : dist (v (a + 1)) (v (b - 1)) ∈ S := hS _ _ (by omega) (by omega)
      have h2 := rk_lt_of_lt hιS (hι h3)
      omega
    · omega
  have hQ : a + 2 < b → dist (v (a + 1)) (v (b - 1)) + dist (v a) (v b) <
      dist (v a) (v (b - 1)) + dist (v (a + 1)) (v b) := fun h3 =>
    hv.factQ' (i := a) (j := a + 1) (k := b - 1) (l := b) (by omega) (by omega) (by omega) hb
  constructor
  · by_contra hne
    have hlt : dist (v a) (v (b - 1)) < dist (v a) (v b) := lt_of_le_of_ne hα hne
    exact key _ hαS hlt (fun h3 => by
      have h4 := hQ h3
      linarith)
  · by_contra hne
    have hlt : dist (v (a + 1)) (v b) < dist (v a) (v b) := lt_of_le_of_ne hβ hne
    exact key _ hβS hlt (fun h3 => by
      have h4 := hQ h3
      linarith)

theorem CcwPolygon.odd_equichordal {N : ℕ} {v : ℕ → Pt} (hv : CcwPolygon (2 * N + 1) v)
    (hN : 1 ≤ N) (S : Finset ℝ)
    (hS : ∀ i j, i < j → j < i + (2 * N + 1) → dist (v i) (v j) ∈ S)
    (hcard : S.card ≤ N) :
    Equichordal v := by

  obtain ⟨d1, ⟨i0, j0, hij0, hj0, hd0⟩, hmax⟩ : ∃ d1 : ℝ,
      (∃ i j, i < j ∧ j < i + (2 * N + 1) ∧ dist (v i) (v j) = d1) ∧
      ∀ i j, i < j → j < i + (2 * N + 1) → dist (v i) (v j) ≤ d1 := by
    obtain ⟨T, hT⟩ : ∃ T : Finset ℝ, T = S.filter
        (fun x => ∃ i j, i < j ∧ j < i + (2 * N + 1) ∧ dist (v i) (v j) = x) := ⟨_, rfl⟩
    have hne : T.Nonempty := by
      refine ⟨dist (v 0) (v 1), ?_⟩
      rw [hT, Finset.mem_filter]
      exact ⟨hS 0 1 (by omega) (by omega), 0, 1, by omega, by omega, rfl⟩
    obtain ⟨m, hm, hmle⟩ := T.exists_max_image id hne
    rw [hT, Finset.mem_filter] at hm
    refine ⟨m, hm.2, ?_⟩
    intro i j hij hj
    have h : dist (v i) (v j) ∈ T := by
      rw [hT, Finset.mem_filter]
      exact ⟨hS i j hij hj, i, j, hij, hj, rfl⟩
    exact hmle _ h
  have hd1S : d1 ∈ S := by
    rw [← hd0]
    exact hS i0 j0 hij0 hj0
  have hrk1 : rk S d1 + 1 ≤ N := by
    have h := rk_lt_card hd1S
    omega
  have hcapmax : ∀ a b, b < a + (2 * N + 1) → dist (v a) (v b) = d1 →
      ∀ i j, a ≤ i → i < j → j ≤ b → dist (v i) (v j) ≤ dist (v a) (v b) := by
    intro a b hb hd i j hai hij hjb
    rw [hd]
    exact hmax i j hij (by omega)

  have hspan : ∀ a b, a < b → b < a + (2 * N + 1) → dist (v a) (v b) = d1 →
      b ≤ a + N + 1 := by
    intro a b hab hb hd
    have h := hv.cap_side hS hab hb (hcapmax a b hb hd)
    rw [hd] at h
    omega
  have hgood0 : ∃ j, dist (v j) (v (j + N + 1)) = d1 := by
    have h1 := hspan i0 j0 hij0 hj0 hd0
    have hd0' : dist (v j0) (v (i0 + (2 * N + 1))) = d1 := by
      rw [hv.per, dist_comm]
      exact hd0
    have h2 := hspan j0 (i0 + (2 * N + 1)) (by omega) (by omega) hd0'
    rcases Nat.lt_or_ge j0 (i0 + N + 1) with h | h
    · refine ⟨j0, ?_⟩
      have e : j0 + N + 1 = i0 + (2 * N + 1) := by omega
      rw [e]
      exact hd0'
    · refine ⟨i0, ?_⟩
      have e : i0 + N + 1 = j0 := by omega
      rw [e]
      exact hd0

  have hW : ∀ j, dist (v j) (v (j + N + 1)) = d1 →
      dist (v j) (v (j + N)) = d1 ∧ dist (v (j + 1)) (v (j + N + 1)) = d1 := by
    intro j hj
    have h := hv.cap_rigid hS (a := j) (b := j + N + 1) (by omega) (by omega) (by omega)
      (hcapmax j (j + N + 1) (by omega) hj)
    rw [hj] at h
    have e : j + N + 1 - 1 = j + N := by omega
    rw [e] at h
    exact h

  have hstep : ∀ j, dist (v j) (v (j + N + 1)) = d1 →
      dist (v (j + N)) (v (j + N + N + 1)) = d1 := by
    intro j hj
    have h := (hW j hj).1
    have e : j + N + N + 1 = j + (2 * N + 1) := by omega
    rw [e, hv.per, dist_comm]
    exact h
  have hdown : ∀ j, dist (v (j + 1)) (v (j + 1 + N + 1)) = d1 →
      dist (v j) (v (j + N + 1)) = d1 := by
    intro j hj
    have h := hstep _ (hstep _ hj)
    have e1 : j + 1 + N + N = j + (2 * N + 1) := by omega
    have e2 : j + 1 + N + N + N + 1 = j + N + 1 + (2 * N + 1) := by omega
    rw [e2, e1, hv.per, hv.per] at h
    exact h
  have hall : ∀ j, dist (v j) (v (j + N + 1)) = d1 := by
    obtain ⟨j1, hj1⟩ := hgood0
    have hup : ∀ m, dist (v (j1 + m * (2 * N + 1))) (v (j1 + m * (2 * N + 1) + N + 1)) = d1 := by
      intro m
      have e : j1 + m * (2 * N + 1) + N + 1 = j1 + N + 1 + m * (2 * N + 1) := by ring
      rw [e, hv.per_mul, hv.per_mul]
      exact hj1
    have hdn : ∀ d j, dist (v (j + d)) (v (j + d + N + 1)) = d1 →
        dist (v j) (v (j + N + 1)) = d1 := by
      intro d
      induction d with
      | zero =>
        intro j h
        simpa using h
      | succ d ih =>
        intro j h
        apply ih
        apply hdown
        have e : j + d + 1 = j + (d + 1) := by ring
        rw [e]
        exact h
    intro j
    apply hdn (j1 + j * (2 * N)) j
    have e : j + (j1 + j * (2 * N)) = j1 + j * (2 * N + 1) := by ring
    rw [e]
    exact hup j
  have htop : ∀ i, dist (v i) (v (i + N)) = d1 := fun i => (hW i (hall i)).1

  have hlow : ∀ k, 1 ≤ k → k ≤ N → ∀ i, k ≤ rk S (dist (v i) (v (i + k))) + 1 := by
    intro k hk hkN i
    rcases Nat.lt_or_ge k N with hlt | hge
    · have h := hv.cap_inner hS (a := i + 2 * N) (b := i + 2 * N + N + 1) (by omega)
        (hcapmax (i + 2 * N) (i + 2 * N + N + 1) (by omega) (hall _))
        (k - 1) (i + (2 * N + 1)) (i + k + (2 * N + 1)) (by omega) (by omega) (by omega)
      rw [hv.per, hv.per] at h
      omega
    · have hk' : k = N := by omega
      subst hk'
      have h := hv.cap_side hS (a := i) (b := i + k + 1) (by omega) (by omega)
        (hcapmax i (i + k + 1) (by omega) (hall i))
      rw [hall i] at h
      rw [htop i]
      omega

  have hmain : ∀ m k, k + m = N → 1 ≤ k → ∀ i, rk S (dist (v i) (v (i + k))) + 1 = k := by
    intro m
    induction m using Nat.strong_induction_on with
    | _ m ih =>
      intro k hkm hk i
      have hlo := hlow k hk (by omega) i
      rcases Nat.eq_zero_or_pos m with hm | hm
      · have hkN : k = N := by omega
        subst hkN
        rw [htop i] at hlo ⊢
        omega
      · have h1 : ∀ x, rk S (dist (v x) (v (x + (k + 1)))) + 1 = k + 1 :=
          ih (m - 1) (by omega) (k + 1) (by omega) (by omega)
        obtain ⟨p, hp⟩ : ∃ p, p = i + 2 * N := ⟨_, rfl⟩
        have hA := h1 p
        have hB := h1 (p + 1)
        have hAS : dist (v p) (v (p + (k + 1))) ∈ S := hS _ _ (by omega) (by omega)
        have hBS : dist (v (p + 1)) (v (p + 1 + (k + 1))) ∈ S := hS _ _ (by omega) (by omega)
        have hAB : dist (v p) (v (p + (k + 1))) = dist (v (p + 1)) (v (p + 1 + (k + 1))) :=
          eq_of_rk_eq hAS hBS (by omega)
        have hC : dist (v p) (v (p + (k + 1))) ≤ dist (v p) (v (p + (k + 2))) := by
          rcases Nat.lt_or_ge (k + 1) N with h | h
          · have h3 := ih (m - 2) (by omega) (k + 2) (by omega) (by omega) p
            exact le_of_rk_le (hS _ _ (by omega) (by omega)) (by omega)
          · have e : p + (k + 2) = p + N + 1 := by omega
            rw [e, hall p]
            exact hmax _ _ (by omega) (by omega)
        have hQ := hv.factQ' (i := p) (j := p + 1) (k := p + 1 + k) (l := p + (k + 2))
          (by omega) (by omega) (by omega) (by omega)
        have eA : dist (v p) (v (p + 1 + k)) = dist (v p) (v (p + (k + 1))) := by
          rw [show p + 1 + k = p + (k + 1) by omega]
        have eB : dist (v (p + 1)) (v (p + (k + 2))) =
            dist (v (p + 1)) (v (p + 1 + (k + 1))) := by
          rw [show p + (k + 2) = p + 1 + (k + 1) by omega]
        rw [eA, eB] at hQ
        have hX : dist (v (p + 1)) (v (p + 1 + k)) < dist (v p) (v (p + (k + 1))) := by
          linarith
        have hXS : dist (v (p + 1)) (v (p + 1 + k)) ∈ S := hS _ _ (by omega) (by omega)
        have h5 := rk_lt_of_lt hXS hX
        have eX : dist (v (p + 1)) (v (p + 1 + k)) = dist (v i) (v (i + k)) := by
          rw [show p + 1 + k = i + k + (2 * N + 1) by omega,
            show p + 1 = i + (2 * N + 1) by omega, hv.per, hv.per]
        rw [eX] at h5
        omega
  have hspanEq : ∀ k, 1 ≤ k → k ≤ N → ∀ i j,
      dist (v i) (v (i + k)) = dist (v j) (v (j + k)) := by
    intro k hk hkN i j
    apply eq_of_rk_eq (hS _ _ (by omega) (by omega)) (hS _ _ (by omega) (by omega))
    have h1 := hmain (N - k) k (by omega) hk i
    have h2 := hmain (N - k) k (by omega) hk j
    omega
  have hsmall : ∀ r, r < 2 * N + 1 → ∀ i j,
      dist (v i) (v (i + r)) = dist (v j) (v (j + r)) := by
    intro r hr i j
    rcases Nat.eq_zero_or_pos r with h0 | hpos
    · subst h0
      simp
    · rcases Nat.lt_or_ge N r with hbig | hsm
      · have hc : ∀ x, dist (v x) (v (x + r)) =
            dist (v (x + r)) (v (x + r + (2 * N + 1 - r))) := by
          intro x
          have e : x + r + (2 * N + 1 - r) = x + (2 * N + 1) := by omega
          rw [e, hv.per, dist_comm]
        rw [hc i, hc j]
        exact hspanEq (2 * N + 1 - r) (by omega) (by omega) _ _
      · exact hspanEq r hpos hsm i j
  intro i k
  rw [hv.add_mod i k]
  have h0 : v k = v (k % (2 * N + 1)) := by
    have h := hv.add_mod 0 k
    simpa using h
  rw [h0]
  have h := hsmall (k % (2 * N + 1)) (Nat.mod_lt _ (by omega)) i 0
  simpa using h

theorem cross2_swap (u v : Pt) : cross2 v u = -cross2 u v := by
  simp only [cross2]
  ring

theorem cross2_zero_right (u : Pt) : cross2 u 0 = 0 := by
  simp [cross2]

theorem cross2_three (A B D : Pt) :
    cross2 A D • B = cross2 B D • A + cross2 A B • D := by
  apply pt_ext
  · simp only [cross2, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]
    ring
  · simp only [cross2, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]
    ring

theorem exists_smul_of_cross2_eq_zero {A B : Pt} (hA : A ≠ 0) (h : cross2 A B = 0) :
    ∃ t : ℝ, B = t • A := by
  have hN : 0 < A 0 ^ 2 + A 1 ^ 2 := by
    by_contra hcon
    have hle : A 0 ^ 2 + A 1 ^ 2 ≤ 0 := not_lt.mp hcon
    have h0 : A 0 ^ 2 = 0 := by nlinarith [sq_nonneg (A 0), sq_nonneg (A 1)]
    have h1 : A 1 ^ 2 = 0 := by nlinarith [sq_nonneg (A 0), sq_nonneg (A 1)]
    have h0' : A 0 = 0 := by simpa using h0
    have h1' : A 1 = 0 := by simpa using h1
    exact hA (pt_ext (by simpa using h0') (by simpa using h1'))
  have hN' : A 0 ^ 2 + A 1 ^ 2 ≠ 0 := ne_of_gt hN
  simp only [cross2] at h
  refine ⟨(A 0 * B 0 + A 1 * B 1) / (A 0 ^ 2 + A 1 ^ 2), ?_⟩
  apply pt_ext
  · simp only [PiLp.smul_apply, smul_eq_mul]
    rw [div_mul_eq_mul_div, eq_div_iff hN']
    linear_combination (-(A 1)) * h
  · simp only [PiLp.smul_apply, smul_eq_mul]
    rw [div_mul_eq_mul_div, eq_div_iff hN']
    linear_combination (A 0) * h

theorem exists_sep (C : Finset Pt)
    (hconv : ∀ c ∈ C, c ∉ convexHull ℝ (↑(C.erase c) : Set Pt)) {p : Pt} (hp : p ∈ C) :
    ∃ f : Pt →L[ℝ] ℝ, ∀ a ∈ C.erase p, 0 < f (a - p) := by
  have hfin : (↑(C.erase p) : Set Pt).Finite := Finset.finite_toSet _
  obtain ⟨f, u, hfu, hu⟩ := geometric_hahn_banach_point_closed
    (convex_convexHull ℝ (↑(C.erase p) : Set Pt)) (hfin.isClosed_convexHull ℝ) (hconv p hp)
  refine ⟨f, fun a ha => ?_⟩
  have h := hu a (subset_convexHull ℝ _ (Finset.mem_coe.mpr ha))
  rw [map_sub]
  linarith

theorem cross_ne_zero_of_convex {C : Finset Pt}
    (hconv : ∀ c ∈ C, c ∉ convexHull ℝ (↑(C.erase c) : Set Pt)) {p a b : Pt} (f : Pt →L[ℝ] ℝ)
    (hp : p ∈ C) (ha : a ∈ C) (hb : b ∈ C) (hab : a ≠ b)
    (hfa : 0 < f (a - p)) (hfb : 0 < f (b - p)) :
    cross2 (a - p) (b - p) ≠ 0 := by
  intro h0
  have hA : a - p ≠ 0 := by
    intro h
    rw [h, map_zero] at hfa
    exact lt_irrefl _ hfa
  have hap : a ≠ p := fun h => hA (by rw [h, sub_self])
  have hbp : b ≠ p := by
    intro h
    rw [h, sub_self, map_zero] at hfb
    exact lt_irrefl _ hfb
  obtain ⟨t, ht⟩ := exists_smul_of_cross2_eq_zero hA h0
  have hft : f (b - p) = t * f (a - p) := by
    rw [ht, map_smul, smul_eq_mul]
  have htpos : 0 < t := by
    by_contra hcon
    have hle : t ≤ 0 := not_lt.mp hcon
    nlinarith
  rcases lt_trichotomy t 1 with h1 | h1 | h1
  · apply hconv b hb
    have hseg : b ∈ segment ℝ p a := by
      refine ⟨1 - t, t, by linarith, htpos.le, by ring, ?_⟩
      have e : b = p + t • (a - p) := by
        rw [← ht]
        abel
      rw [e]
      module
    exact segment_subset_convexHull
      (Finset.mem_coe.mpr (Finset.mem_erase.mpr ⟨hbp.symm, hp⟩))
      (Finset.mem_coe.mpr (Finset.mem_erase.mpr ⟨hab, ha⟩)) hseg
  · rw [h1, one_smul] at ht
    exact hab (sub_left_inj.mp ht).symm
  · apply hconv a ha
    have hseg : a ∈ segment ℝ p b := by
      refine ⟨1 - t⁻¹, t⁻¹, ?_, (inv_pos.mpr htpos).le, by ring, ?_⟩
      · have h2 : t⁻¹ < 1 := inv_lt_one_of_one_lt₀ h1
        linarith
      · have e : a = p + t⁻¹ • (b - p) := by
          rw [ht, smul_smul, inv_mul_cancel₀ (ne_of_gt htpos), one_smul]
          abel
        rw [e]
        module
    exact segment_subset_convexHull
      (Finset.mem_coe.mpr (Finset.mem_erase.mpr ⟨hap.symm, hp⟩))
      (Finset.mem_coe.mpr (Finset.mem_erase.mpr ⟨hab.symm, hb⟩)) hseg

theorem cross_trans (f : Pt →L[ℝ] ℝ) {A B D : Pt} (hA : 0 < f A) (hB : 0 < f B) (hD : 0 < f D)
    (hAB : 0 < cross2 A B) (hBD : 0 < cross2 B D) : 0 < cross2 A D := by
  have h := congrArg f (cross2_three A B D)
  simp only [map_add, map_smul, smul_eq_mul] at h
  have h1 : 0 < cross2 B D * f A + cross2 A B * f D := add_pos (mul_pos hBD hA) (mul_pos hAB hD)
  rw [← h] at h1
  exact pos_of_mul_pos_left h1 hB.le

noncomputable def ark (p : Pt) (T : Finset Pt) (a : Pt) : ℕ :=
  (T.filter (fun x => 0 < cross2 (x - p) (a - p))).card

theorem ark_lt {p : Pt} {T : Finset Pt} (f : Pt →L[ℝ] ℝ) (hf : ∀ a ∈ T, 0 < f (a - p))
    {a b : Pt} (ha : a ∈ T) (hb : b ∈ T) (hab : 0 < cross2 (a - p) (b - p)) :
    ark p T a < ark p T b := by
  unfold ark
  apply Finset.card_lt_card
  rw [Finset.ssubset_iff_of_subset]
  · refine ⟨a, ?_, ?_⟩
    · rw [Finset.mem_filter]
      exact ⟨ha, hab⟩
    · rw [Finset.mem_filter, cross2_self]
      exact fun h => lt_irrefl _ h.2
  · intro x hx
    rw [Finset.mem_filter] at hx ⊢
    exact ⟨hx.1, cross_trans f (hf x hx.1) (hf a ha) (hf b hb) hx.2 hab⟩

theorem ark_lt_card {p : Pt} {T : Finset Pt} {a : Pt} (ha : a ∈ T) : ark p T a < T.card := by
  unfold ark
  apply Finset.card_lt_card
  rw [Finset.ssubset_iff_of_subset (Finset.filter_subset _ _)]
  refine ⟨a, ha, ?_⟩
  rw [Finset.mem_filter, cross2_self]
  exact fun h => lt_irrefl _ h.2

theorem convex_three {s : Set Pt} (hs : Convex ℝ s) {x y z : Pt} (hx : x ∈ s) (hy : y ∈ s)
    (hz : z ∈ s) {α β γ : ℝ} (hα : 0 ≤ α) (hβ : 0 ≤ β) (hγ : 0 ≤ γ) (h1 : α + β + γ = 1) :
    α • x + β • y + γ • z ∈ s := by
  rcases eq_or_lt_of_le (add_nonneg hβ hγ) with h0 | hpos
  · have hβ0 : β = 0 := by linarith
    have hγ0 : γ = 0 := by linarith
    have hα1 : α = 1 := by linarith
    rw [hβ0, hγ0, hα1]
    simpa using hx
  · have hne : β + γ ≠ 0 := ne_of_gt hpos
    have hq : (β / (β + γ)) • y + (γ / (β + γ)) • z ∈ s :=
      hs hy hz (div_nonneg hβ hpos.le) (div_nonneg hγ hpos.le)
        (by rw [← add_div, div_self hne])
    have h := hs hx hq hα hpos.le (by linarith)
    have e1 : (β + γ) * (β / (β + γ)) = β := by field_simp
    have e2 : (β + γ) * (γ / (β + γ)) = γ := by field_simp
    rw [smul_add, smul_smul, smul_smul, e1, e2, ← add_assoc] at h
    exact h

theorem ccw_of_angular {C : Finset Pt}
    (hconv : ∀ c ∈ C, c ∉ convexHull ℝ (↑(C.erase c) : Set Pt)) {p a b c : Pt}
    (hp : p ∈ C) (ha : a ∈ C) (hb : b ∈ C) (hc : c ∈ C)
    (hab : 0 < cross2 (a - p) (b - p)) (hbc : 0 < cross2 (b - p) (c - p))
    (hac : 0 < cross2 (a - p) (c - p)) :
    0 < cross2 (b - a) (c - a) := by
  by_contra hcon
  have hle : cross2 (b - a) (c - a) ≤ 0 := not_lt.mp hcon
  have hexp : cross2 (b - a) (c - a) =
      cross2 (a - p) (b - p) + cross2 (b - p) (c - p) - cross2 (a - p) (c - p) := by
    simp only [cross2, PiLp.sub_apply]
    ring
  have hbp : b ≠ p := by
    intro h
    rw [h, sub_self, cross2_zero_right] at hab
    exact lt_irrefl _ hab
  have hba : b ≠ a := by
    intro h
    rw [h, cross2_self] at hab
    exact lt_irrefl _ hab
  have hbc' : b ≠ c := by
    intro h
    rw [h, cross2_self] at hbc
    exact lt_irrefl _ hbc
  have hvec := cross2_three (a - p) (b - p) (c - p)
  obtain ⟨X, hX⟩ : ∃ X, X = cross2 (a - p) (b - p) := ⟨_, rfl⟩
  obtain ⟨Y, hY⟩ : ∃ Y, Y = cross2 (b - p) (c - p) := ⟨_, rfl⟩
  obtain ⟨Z, hZ⟩ : ∃ Z, Z = cross2 (a - p) (c - p) := ⟨_, rfl⟩
  rw [← hX, ← hY, ← hZ] at hvec hexp
  rw [← hX] at hab
  rw [← hY] at hbc
  rw [← hZ] at hac
  have hZ' : Z ≠ 0 := ne_of_gt hac
  have h0 := congrArg (fun q : Pt => q 0) hvec
  have h1 := congrArg (fun q : Pt => q 1) hvec
  simp only [PiLp.add_apply, PiLp.smul_apply, PiLp.sub_apply, smul_eq_mul] at h0 h1
  have hb_eq : b = (1 - Y / Z - X / Z) • p + (Y / Z) • a + (X / Z) • c := by
    apply pt_ext
    · simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]
      field_simp
      linear_combination h0
    · simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]
      field_simp
      linear_combination h1
  have hsum : (Y + X) / Z ≤ 1 := (div_le_one hac).mpr (by linarith)
  rw [add_div] at hsum
  have key : (1 - Y / Z - X / Z) • p + (Y / Z) • a + (X / Z) • c ∈
      convexHull ℝ (↑(C.erase b) : Set Pt) :=
    convex_three (convex_convexHull ℝ _)
      (subset_convexHull ℝ _ (Finset.mem_coe.mpr (Finset.mem_erase.mpr ⟨hbp.symm, hp⟩)))
      (subset_convexHull ℝ _ (Finset.mem_coe.mpr (Finset.mem_erase.mpr ⟨hba.symm, ha⟩)))
      (subset_convexHull ℝ _ (Finset.mem_coe.mpr (Finset.mem_erase.mpr ⟨hbc'.symm, hc⟩)))
      (by linarith) (div_pos hbc hac).le (div_pos hab hac).le (by ring)
  rw [← hb_eq] at key
  exact hconv b hb key

noncomputable def enumW (p : Pt) (T : Finset Pt) (i : ℕ) : Pt :=
  if h : ∃ a, a ∈ T ∧ ark p T a + 1 = i then h.choose else p

theorem enumW_spec {p : Pt} {T : Finset Pt} {i : ℕ} (h : ∃ a, a ∈ T ∧ ark p T a + 1 = i) :
    enumW p T i ∈ T ∧ ark p T (enumW p T i) + 1 = i := by
  unfold enumW
  rw [dif_pos h]
  exact h.choose_spec

theorem enumW_zero (p : Pt) (T : Finset Pt) : enumW p T 0 = p := by
  unfold enumW
  rw [dif_neg]
  rintro ⟨a, -, h⟩
  omega

theorem exists_window (C : Finset Pt)
    (hconv : ∀ c ∈ C, c ∉ convexHull ℝ (↑(C.erase c) : Set Pt)) (h3 : 3 ≤ C.card) :
    ∃ w : ℕ → Pt, (∀ i, i < C.card → w i ∈ C) ∧ (∀ c ∈ C, ∃ i, i < C.card ∧ w i = c) ∧
      ∀ i j k, i < j → j < k → k < C.card → 0 < cross2 (w j - w i) (w k - w i) := by
  obtain ⟨p, hp⟩ : ∃ p, p ∈ C := Finset.card_pos.mp (by omega)
  obtain ⟨f, hf⟩ := exists_sep C hconv hp
  obtain ⟨T, hT⟩ : ∃ T, T = C.erase p := ⟨_, rfl⟩
  have hcardT : T.card + 1 = C.card := by
    rw [hT, Finset.card_erase_of_mem hp]
    omega
  rw [← hT] at hf
  have hTC : ∀ a ∈ T, a ∈ C := by
    intro a ha
    rw [hT] at ha
    exact Finset.mem_of_mem_erase ha
  have hcross : ∀ a ∈ T, ∀ b ∈ T, ark p T a < ark p T b → 0 < cross2 (a - p) (b - p) := by
    intro a ha b hb hlt
    have hab : a ≠ b := by
      intro h
      rw [h] at hlt
      exact lt_irrefl _ hlt
    have hne := cross_ne_zero_of_convex hconv f hp (hTC a ha) (hTC b hb) hab (hf a ha) (hf b hb)
    rcases lt_or_gt_of_ne hne with h | h
    · have h' : 0 < cross2 (b - p) (a - p) := by
        rw [cross2_swap]
        linarith
      have h2 := ark_lt f hf hb ha h'
      omega
    · exact h
  have hinj : ∀ a ∈ T, ∀ b ∈ T, ark p T a = ark p T b → a = b := by
    intro a ha b hb heq
    by_contra hab
    have hne := cross_ne_zero_of_convex hconv f hp (hTC a ha) (hTC b hb) hab (hf a ha) (hf b hb)
    rcases lt_or_gt_of_ne hne with h | h
    · have h' : 0 < cross2 (b - p) (a - p) := by
        rw [cross2_swap]
        linarith
      have h2 := ark_lt f hf hb ha h'
      omega
    · have h2 := ark_lt f hf ha hb h
      omega
  have himg : T.image (ark p T) = Finset.range T.card := by
    apply Finset.eq_of_subset_of_card_le
    · intro i hi
      rw [Finset.mem_image] at hi
      obtain ⟨a, ha, rfl⟩ := hi
      rw [Finset.mem_range]
      exact ark_lt_card ha
    · have hinj' : Set.InjOn (ark p T) ↑T := by
        intro a ha b hb hab
        exact hinj a (Finset.mem_coe.mp ha) b (Finset.mem_coe.mp hb) hab
      simp only [Finset.card_range, Finset.card_image_of_injOn hinj', le_refl]
  have hsurj : ∀ i, i < T.card → ∃ a, a ∈ T ∧ ark p T a = i := by
    intro i hi
    have h : i ∈ T.image (ark p T) := by
      rw [himg]
      exact Finset.mem_range.mpr hi
    rw [Finset.mem_image] at h
    obtain ⟨a, ha, hai⟩ := h
    exact ⟨a, ha, hai⟩
  have hspec : ∀ i, 1 ≤ i → i < C.card →
      enumW p T i ∈ T ∧ ark p T (enumW p T i) + 1 = i := by
    intro i h1 hi
    obtain ⟨a, ha, hai⟩ := hsurj (i - 1) (by omega)
    exact enumW_spec ⟨a, ha, by omega⟩
  refine ⟨enumW p T, ?_, ?_, ?_⟩
  · intro i hi
    rcases Nat.eq_zero_or_pos i with h0 | h0
    · rw [h0, enumW_zero]
      exact hp
    · exact hTC _ (hspec i h0 hi).1
  · intro c hc
    by_cases hcp : c = p
    · exact ⟨0, by omega, by rw [enumW_zero, hcp]⟩
    · have hcT : c ∈ T := by
        rw [hT]
        exact Finset.mem_erase.mpr ⟨hcp, hc⟩
      have hlt := ark_lt_card (p := p) hcT
      have hs := hspec (ark p T c + 1) (by omega) (by omega)
      exact ⟨ark p T c + 1, by omega, hinj _ hs.1 _ hcT (by omega)⟩
  · intro i j k hij hjk hk
    have hj := hspec j (by omega) (by omega)
    have hkk := hspec k (by omega) hk
    have hjk' : 0 < cross2 (enumW p T j - p) (enumW p T k - p) :=
      hcross _ hj.1 _ hkk.1 (by omega)
    rcases Nat.eq_zero_or_pos i with h0 | h0
    · rw [h0, enumW_zero]
      exact hjk'
    · have hi := hspec i h0 (by omega)
      have hij' := hcross _ hi.1 _ hj.1 (by omega)
      have hik' := hcross _ hi.1 _ hkk.1 (by omega)
      exact ccw_of_angular hconv hp (hTC _ hi.1) (hTC _ hj.1) (hTC _ hkk.1) hij' hjk' hik'

theorem ccw_of_window {n : ℕ} {w : ℕ → Pt} (hn : 0 < n)
    (hw : ∀ i j k, i < j → j < k → k < n → 0 < cross2 (w j - w i) (w k - w i)) :
    CcwPolygon n (fun i => w (i % n)) := by
  constructor
  · intro i
    simp only [Nat.add_mod_right]
  · intro i j k hij hjk hk
    have hdm := Nat.div_add_mod i n
    have hr := Nat.mod_lt i hn
    obtain ⟨q, hq⟩ : ∃ q, q = i / n := ⟨_, rfl⟩
    obtain ⟨r, hr'⟩ : ∃ r, r = i % n := ⟨_, rfl⟩
    rw [← hq, ← hr'] at hdm
    rw [← hr'] at hr
    obtain ⟨J, hJ, hJ1, hJ2⟩ : ∃ J, j = n * q + J ∧ r < J ∧ J < r + n :=
      ⟨j - n * q, by omega, by omega, by omega⟩
    obtain ⟨K, hK, hK1, hK2⟩ : ∃ K, k = n * q + K ∧ J < K ∧ K < r + n :=
      ⟨k - n * q, by omega, by omega, by omega⟩
    have ei : i % n = r := hr'.symm
    have ej : j % n = J % n := by rw [hJ, Nat.mul_add_mod]
    have ek : k % n = K % n := by rw [hK, Nat.mul_add_mod]
    show 0 < cross2 (w (j % n) - w (i % n)) (w (k % n) - w (i % n))
    rw [ei, ej, ek]
    rcases Nat.lt_or_ge J n with hJn | hJn
    · rw [Nat.mod_eq_of_lt hJn]
      rcases Nat.lt_or_ge K n with hKn | hKn
      · rw [Nat.mod_eq_of_lt hKn]
        exact hw r J K hJ1 hK1 hKn
      · have e : K % n = K - n := by
          rw [Nat.mod_eq_sub_mod hKn, Nat.mod_eq_of_lt (by omega)]
        rw [e, cross2_cyc (w (K - n)) (w r) (w J)]
        exact hw (K - n) r J (by omega) hJ1 hJn
    · have eJ : J % n = J - n := by
        rw [Nat.mod_eq_sub_mod hJn, Nat.mod_eq_of_lt (by omega)]
      have eK : K % n = K - n := by
        rw [Nat.mod_eq_sub_mod (by omega), Nat.mod_eq_of_lt (by omega)]
      rw [eJ, eK, cross2_cyc (w (K - n)) (w r) (w (J - n)),
        cross2_cyc (w (J - n)) (w (K - n)) (w r)]
      exact hw (J - n) (K - n) r (by omega) (by omega) hr

structure IsCcwEnum (C : Finset Pt) (v : ℕ → Pt) : Prop where
  poly : CcwPolygon C.card v
  mem : ∀ i, v i ∈ C
  surj : ∀ c ∈ C, ∃ i, i < C.card ∧ v i = c

theorem exists_ccw_enum (C : Finset Pt)
    (hconv : ∀ c ∈ C, c ∉ convexHull ℝ (↑(C.erase c) : Set Pt)) (h3 : 3 ≤ C.card) :
    ∃ v : ℕ → Pt, IsCcwEnum C v := by
  obtain ⟨w, hmem, hsurj, hccw⟩ := exists_window C hconv h3
  refine ⟨fun i => w (i % C.card), ccw_of_window (by omega) hccw, ?_, ?_⟩
  · intro i
    exact hmem _ (Nat.mod_lt _ (by omega))
  · intro c hc
    obtain ⟨i, hi, hic⟩ := hsurj c hc
    refine ⟨i, hi, ?_⟩
    show w (i % C.card) = c
    rw [Nat.mod_eq_of_lt hi]
    exact hic

theorem R_odd_enum (C : Finset Pt) (hodd : Odd C.card) (h3 : 3 ≤ C.card)
    (hD : (C.offDiag.image (fun p => dist p.1 p.2)).card ≤ C.card / 2)
    {v : ℕ → Pt} (hv : IsCcwEnum C v) :
    Equichordal v := by
  obtain ⟨N, hN⟩ := hodd
  have hpoly : CcwPolygon (2 * N + 1) v := by
    rw [← hN]
    exact hv.poly
  refine hpoly.odd_equichordal (by omega) (C.offDiag.image (fun p => dist p.1 p.2)) ?_ (by omega)
  intro i j hij hj
  rw [Finset.mem_image]
  refine ⟨(v i, v j), ?_, rfl⟩
  rw [Finset.mem_offDiag]
  exact ⟨hv.mem i, hv.mem j, hpoly.ne (by omega) hij hj⟩

theorem R_odd (C : Finset Pt)
    (hconv : ∀ c ∈ C, c ∉ convexHull ℝ (↑(C.erase c) : Set Pt))
    (hodd : Odd C.card) (h3 : 3 ≤ C.card)
    (hD : (C.offDiag.image (fun p => dist p.1 p.2)).card ≤ C.card / 2) :
    ∃ v : ℕ → Pt, IsCcwEnum C v ∧ Equichordal v := by
  obtain ⟨v, hv⟩ := exists_ccw_enum C hconv h3
  exact ⟨v, hv, R_odd_enum C hodd h3 hD hv⟩

def IsRegularArc (N k : ℕ) (C : Finset Pt) : Prop :=
  ∃ c : Pt, ∃ ρ θ : ℝ, 0 < ρ ∧ ∀ p : Pt, p ∈ C ↔ ∃ j, j < k ∧
    p 0 = c 0 + ρ * Real.cos (θ + 2 * Real.pi * j / N) ∧
    p 1 = c 1 + ρ * Real.sin (θ + 2 * Real.pi * j / N)

def CircleLemma : Prop :=
  ∀ (n : ℕ) (v : ℕ → Pt), 3 ≤ n → CcwPolygon n v → Equichordal v →
    ∃ c : Pt, ∃ ρ θ : ℝ, 0 < ρ ∧ ∀ i : ℕ,
      v i 0 = c 0 + ρ * Real.cos (θ + 2 * Real.pi * i / n) ∧
      v i 1 = c 1 + ρ * Real.sin (θ + 2 * Real.pi * i / n)

theorem isRegularArc_of_circle {C : Finset Pt} {v : ℕ → Pt} (hv : IsCcwEnum C v)
    (hcirc : ∃ c : Pt, ∃ ρ θ : ℝ, 0 < ρ ∧ ∀ i : ℕ,
      v i 0 = c 0 + ρ * Real.cos (θ + 2 * Real.pi * i / C.card) ∧
      v i 1 = c 1 + ρ * Real.sin (θ + 2 * Real.pi * i / C.card)) :
    IsRegularArc C.card C.card C := by
  obtain ⟨c, ρ, θ, hρ, h⟩ := hcirc
  refine ⟨c, ρ, θ, hρ, fun p => ⟨fun hp => ?_, fun hp => ?_⟩⟩
  · obtain ⟨i, hi, rfl⟩ := hv.surj p hp
    exact ⟨i, hi, (h i).1, (h i).2⟩
  · obtain ⟨j, hj, h0, h1⟩ := hp
    have e : p = v j := pt_ext (by rw [h0, (h j).1]) (by rw [h1, (h j).2])
    rw [e]
    exact hv.mem j

theorem equichordal_isRegular_of_circleLemma (hcl : CircleLemma) {C : Finset Pt} {v : ℕ → Pt}
    (h3 : 3 ≤ C.card) (hv : IsCcwEnum C v) (heq : Equichordal v) :
    IsRegularArc C.card C.card C :=
  isRegularArc_of_circle hv (hcl C.card v h3 hv.poly heq)

theorem R_odd_regular_of_circleLemma (hcl : CircleLemma) (C : Finset Pt)
    (hconv : ∀ c ∈ C, c ∉ convexHull ℝ (↑(C.erase c) : Set Pt))
    (hodd : Odd C.card) (h3 : 3 ≤ C.card)
    (hD : (C.offDiag.image (fun p => dist p.1 p.2)).card ≤ C.card / 2) :
    IsRegularArc C.card C.card C := by
  obtain ⟨v, hv, heq⟩ := R_odd C hconv hodd h3 hD
  exact equichordal_isRegular_of_circleLemma hcl h3 hv heq

theorem ec_dist_sq (p q : Pt) : dist p q ^ 2 = (p 0 - q 0) ^ 2 + (p 1 - q 1) ^ 2 := by
  rw [EuclideanSpace.dist_sq_eq, Fin.sum_univ_two, Real.dist_eq, Real.dist_eq, sq_abs, sq_abs]

theorem ec_exists_angle {x y : ℝ} (h : x ^ 2 + y ^ 2 = 1) :
    ∃ θ : ℝ, Real.cos θ = x ∧ Real.sin θ = y := by
  have hx : |x| ≤ 1 := (sq_le_one_iff_abs_le_one x).mp (by nlinarith [sq_nonneg y])
  obtain ⟨hx1, hx2⟩ := abs_le.mp hx
  rcases le_total 0 y with hy | hy
  · refine ⟨Real.arccos x, Real.cos_arccos hx1 hx2, ?_⟩
    have e : 1 - x ^ 2 = y ^ 2 := by linarith
    rw [Real.sin_arccos, e, Real.sqrt_sq hy]
  · refine ⟨-Real.arccos x, ?_, ?_⟩
    · rw [Real.cos_neg, Real.cos_arccos hx1 hx2]
    · have e : 1 - x ^ 2 = (-y) ^ 2 := by
        rw [neg_sq]
        linarith
      rw [Real.sin_neg, Real.sin_arccos, e, Real.sqrt_sq (by linarith), neg_neg]

theorem ec_trig (A B : ℝ) :
    Real.sin (2 * A) + Real.sin (2 * B) - Real.sin (2 * (A + B)) =
      4 * Real.sin A * Real.sin B * Real.sin (A + B) := by
  rw [Real.sin_two_mul, Real.sin_two_mul, Real.sin_two_mul, Real.sin_add, Real.cos_add]
  linear_combination (-2 * Real.sin A * Real.cos A) * Real.sin_sq_add_cos_sq B +
    (-2 * Real.sin B * Real.cos B) * Real.sin_sq_add_cos_sq A

theorem ec_cross_formula (c0 c1 ρ θ A B : ℝ) :
    (c0 + ρ * Real.cos (θ + 2 * B) - (c0 + ρ * Real.cos θ)) *
        (c1 + ρ * Real.sin (θ + 2 * (A + B)) - (c1 + ρ * Real.sin θ)) -
      (c1 + ρ * Real.sin (θ + 2 * B) - (c1 + ρ * Real.sin θ)) *
        (c0 + ρ * Real.cos (θ + 2 * (A + B)) - (c0 + ρ * Real.cos θ))
      = ρ ^ 2 * (4 * Real.sin A * Real.sin B * Real.sin (A + B)) := by
  have h1 : Real.sin (θ + 2 * (A + B) - (θ + 2 * B)) + Real.sin (θ + 2 * B - θ)
      - Real.sin (θ + 2 * (A + B) - θ) = 4 * Real.sin A * Real.sin B * Real.sin (A + B) := by
    have h := ec_trig A B
    have e1 : θ + 2 * (A + B) - (θ + 2 * B) = 2 * A := by ring
    have e2 : θ + 2 * B - θ = 2 * B := by ring
    have e3 : θ + 2 * (A + B) - θ = 2 * (A + B) := by ring
    rw [e1, e2, e3]
    exact h
  rw [Real.sin_sub, Real.sin_sub, Real.sin_sub] at h1
  linear_combination (ρ ^ 2) * h1

theorem ec_rot_step {a b a' b' s2 P Q : ℝ} (hs : 0 < s2)
    (h1 : a ^ 2 + b ^ 2 = s2) (hP : a * a' + b * b' = P) (hQ : a * b' - b * a' = Q) :
    a' = P / s2 * a - Q / s2 * b ∧ b' = Q / s2 * a + P / s2 * b := by
  have hne : s2 ≠ 0 := hs.ne'
  have e1 : a' * s2 = P * a - Q * b := by linear_combination a * hP - b * hQ - a' * h1
  have e2 : b' * s2 = Q * a + P * b := by linear_combination a * hQ + b * hP - b' * h1
  constructor
  · have h : a' = (P * a - Q * b) / s2 := by
      rw [eq_div_iff hne]
      exact e1
    rw [h]
    ring
  · have h : b' = (Q * a + P * b) / s2 := by
      rw [eq_div_iff hne]
      exact e2
    rw [h]
    ring

theorem ec_real_rotation (x y : ℕ → ℝ)
    (hS : ∀ i, (x (i + 1) - x i) ^ 2 + (y (i + 1) - y i) ^ 2
      = (x 1 - x 0) ^ 2 + (y 1 - y 0) ^ 2)
    (hD : ∀ i, (x (i + 2) - x i) ^ 2 + (y (i + 2) - y i) ^ 2
      = (x 2 - x 0) ^ 2 + (y 2 - y 0) ^ 2)
    (hC : ∀ i, 0 < (x (i + 1) - x i) * (y (i + 2) - y (i + 1))
      - (y (i + 1) - y i) * (x (i + 2) - x (i + 1))) :
    ∃ p q : ℝ, 0 < q ∧ p ^ 2 + q ^ 2 = 1 ∧ 0 < (x 1 - x 0) ^ 2 + (y 1 - y 0) ^ 2 ∧ ∀ i,
      x (i + 2) - x (i + 1) = p * (x (i + 1) - x i) - q * (y (i + 1) - y i) ∧
      y (i + 2) - y (i + 1) = q * (x (i + 1) - x i) + p * (y (i + 1) - y i) := by
  have hC0 : 0 < (x 1 - x 0) * (y 2 - y 1) - (y 1 - y 0) * (x 2 - x 1) := by
    have h0 := hC 0
    simp only [zero_add] at h0
    exact h0
  have hs2raw : 0 < (x 1 - x 0) ^ 2 + (y 1 - y 0) ^ 2 := by
    by_contra hcon
    have ha : x 1 - x 0 = 0 := by
      have h : (x 1 - x 0) ^ 2 ≤ 0 := by nlinarith [sq_nonneg (y 1 - y 0)]
      exact (pow_eq_zero_iff two_ne_zero).mp (le_antisymm h (sq_nonneg _))
    have hb : y 1 - y 0 = 0 := by
      have h : (y 1 - y 0) ^ 2 ≤ 0 := by nlinarith [sq_nonneg (x 1 - x 0)]
      exact (pow_eq_zero_iff two_ne_zero).mp (le_antisymm h (sq_nonneg _))
    rw [ha, hb] at hC0
    simp at hC0
  obtain ⟨s2, hs2def⟩ : ∃ s2 : ℝ, (x 1 - x 0) ^ 2 + (y 1 - y 0) ^ 2 = s2 := ⟨_, rfl⟩
  obtain ⟨D, hDdef⟩ : ∃ D : ℝ, (x 2 - x 0) ^ 2 + (y 2 - y 0) ^ 2 = D := ⟨_, rfl⟩
  obtain ⟨Q, hQdef⟩ : ∃ Q : ℝ, (x 1 - x 0) * (y 2 - y 1) - (y 1 - y 0) * (x 2 - x 1) = Q :=
    ⟨_, rfl⟩
  have hs2 : 0 < s2 := by
    rw [← hs2def]
    exact hs2raw
  have hQpos : 0 < Q := by
    rw [← hQdef]
    exact hC0
  have hS' : ∀ i, (x (i + 1) - x i) ^ 2 + (y (i + 1) - y i) ^ 2 = s2 :=
    fun i => (hS i).trans hs2def
  have hD' : ∀ i, (x (i + 2) - x i) ^ 2 + (y (i + 2) - y i) ^ 2 = D :=
    fun i => (hD i).trans hDdef

  have hP : ∀ i, (x (i + 1) - x i) * (x (i + 2) - x (i + 1))
      + (y (i + 1) - y i) * (y (i + 2) - y (i + 1)) = (D - 2 * s2) / 2 := by
    intro i
    have h1 := hS' i
    have h2 : (x (i + 2) - x (i + 1)) ^ 2 + (y (i + 2) - y (i + 1)) ^ 2 = s2 := hS' (i + 1)
    have h3 := hD' i
    linear_combination (1 / 2 : ℝ) * h3 - (1 / 2 : ℝ) * h1 - (1 / 2 : ℝ) * h2

  have hL : ∀ i, ((x (i + 1) - x i) * (y (i + 2) - y (i + 1))
      - (y (i + 1) - y i) * (x (i + 2) - x (i + 1))) ^ 2
      = s2 ^ 2 - ((D - 2 * s2) / 2) ^ 2 := by
    intro i
    have h1 := hS' i
    have h2 : (x (i + 2) - x (i + 1)) ^ 2 + (y (i + 2) - y (i + 1)) ^ 2 = s2 := hS' (i + 1)
    have h3 := hP i
    linear_combination ((x (i + 2) - x (i + 1)) ^ 2 + (y (i + 2) - y (i + 1)) ^ 2) * h1
      + s2 * h2
      - ((x (i + 1) - x i) * (x (i + 2) - x (i + 1))
          + (y (i + 1) - y i) * (y (i + 2) - y (i + 1)) + (D - 2 * s2) / 2) * h3
  have hL0 : Q ^ 2 = s2 ^ 2 - ((D - 2 * s2) / 2) ^ 2 := by
    have h0 := hL 0
    simp only [zero_add] at h0
    rw [hQdef] at h0
    exact h0

  have hQ : ∀ i, (x (i + 1) - x i) * (y (i + 2) - y (i + 1))
      - (y (i + 1) - y i) * (x (i + 2) - x (i + 1)) = Q := by
    intro i
    have hpos := hC i
    have hsq : ((x (i + 1) - x i) * (y (i + 2) - y (i + 1))
        - (y (i + 1) - y i) * (x (i + 2) - x (i + 1))) ^ 2 = Q ^ 2 := by
      rw [hL i, hL0]
    have habs := (sq_eq_sq_iff_abs_eq_abs _ _).mp hsq
    rw [abs_of_pos hpos, abs_of_pos hQpos] at habs
    exact habs
  have hne : s2 ≠ 0 := hs2.ne'
  refine ⟨(D - 2 * s2) / 2 / s2, Q / s2, div_pos hQpos hs2, ?_, hs2raw, ?_⟩
  · have h0' : ((D - 2 * s2) / 2) ^ 2 + Q ^ 2 = s2 ^ 2 := by linarith
    rw [div_pow ((D - 2 * s2) / 2) s2, div_pow Q s2, ← add_div, h0',
      div_self (pow_ne_zero 2 hne)]
  · intro i
    exact ec_rot_step hs2 (hS' i) (hP i) (hQ i)

theorem ec_real_centre (x y : ℕ → ℝ) {p q : ℝ} (hq : 0 < q) (hpq : p ^ 2 + q ^ 2 = 1)
    (h01 : 0 < (x 1 - x 0) ^ 2 + (y 1 - y 0) ^ 2)
    (hrot : ∀ i,
      x (i + 2) - x (i + 1) = p * (x (i + 1) - x i) - q * (y (i + 1) - y i) ∧
      y (i + 2) - y (i + 1) = q * (x (i + 1) - x i) + p * (y (i + 1) - y i)) :
    ∃ c0 c1 ρ : ℝ, 0 < ρ ∧ (x 0 - c0) ^ 2 + (y 0 - c1) ^ 2 = ρ ^ 2 ∧ ∀ i,
      x (i + 1) - c0 = p * (x i - c0) - q * (y i - c1) ∧
      y (i + 1) - c1 = q * (x i - c0) + p * (y i - c1) := by
  have hp1 : p < 1 := by nlinarith [mul_pos hq hq]
  have hΔ : 0 < 2 - 2 * p := by linarith
  have hΔne : 2 - 2 * p ≠ 0 := hΔ.ne'
  obtain ⟨u, hu⟩ : ∃ u : ℝ, u = ((p - 1) * (x 1 - x 0) + q * (y 1 - y 0)) / (2 - 2 * p) :=
    ⟨_, rfl⟩
  obtain ⟨w, hw⟩ : ∃ w : ℝ, w = (-q * (x 1 - x 0) + (p - 1) * (y 1 - y 0)) / (2 - 2 * p) :=
    ⟨_, rfl⟩
  have hu' : u * (2 - 2 * p) = (p - 1) * (x 1 - x 0) + q * (y 1 - y 0) := by
    rw [hu, div_mul_cancel₀ _ hΔne]
  have hw' : w * (2 - 2 * p) = -q * (x 1 - x 0) + (p - 1) * (y 1 - y 0) := by
    rw [hw, div_mul_cancel₀ _ hΔne]
  have hb0 : x 1 - x 0 = (p - 1) * u - q * w := by
    have h : (x 1 - x 0) * (2 - 2 * p) = ((p - 1) * u - q * w) * (2 - 2 * p) := by
      linear_combination (-(p - 1)) * hu' + q * hw' - (x 1 - x 0) * hpq
    exact mul_right_cancel₀ hΔne h
  have hb1 : y 1 - y 0 = q * u + (p - 1) * w := by
    have h : (y 1 - y 0) * (2 - 2 * p) = (q * u + (p - 1) * w) * (2 - 2 * p) := by
      linear_combination (-q) * hu' - (p - 1) * hw' - (y 1 - y 0) * hpq
    exact mul_right_cancel₀ hΔne h
  have hρ2 : 0 < u ^ 2 + w ^ 2 := by
    by_contra hcon
    have hu0 : u = 0 := by
      have h : u ^ 2 ≤ 0 := by nlinarith [sq_nonneg w]
      exact (pow_eq_zero_iff two_ne_zero).mp (le_antisymm h (sq_nonneg _))
    have hw0 : w = 0 := by
      have h : w ^ 2 ≤ 0 := by nlinarith [sq_nonneg u]
      exact (pow_eq_zero_iff two_ne_zero).mp (le_antisymm h (sq_nonneg _))
    have ha : x 1 - x 0 = 0 := by
      rw [hb0, hu0, hw0]
      ring
    have hb : y 1 - y 0 = 0 := by
      rw [hb1, hu0, hw0]
      ring
    rw [ha, hb] at h01
    simp at h01
  refine ⟨x 0 - u, y 0 - w, Real.sqrt (u ^ 2 + w ^ 2), Real.sqrt_pos.mpr hρ2, ?_, ?_⟩
  · rw [Real.sq_sqrt hρ2.le]
    ring
  · intro i
    induction i with
    | zero =>
      simp only [zero_add]
      constructor
      · linear_combination hb0
      · linear_combination hb1
    | succ i ih =>
      obtain ⟨ih0, ih1⟩ := ih
      obtain ⟨hr0, hr1⟩ := hrot i
      have e2 : i + 1 + 1 = i + 2 := rfl
      rw [e2]
      constructor
      · linear_combination hr0 + ih0
      · linear_combination hr1 + ih1

theorem ec_real_angles (x y : ℕ → ℝ) {p q c0 c1 ρ : ℝ} (hq : 0 < q) (hpq : p ^ 2 + q ^ 2 = 1)
    (hρ : 0 < ρ) (h0 : (x 0 - c0) ^ 2 + (y 0 - c1) ^ 2 = ρ ^ 2)
    (hrec : ∀ i,
      x (i + 1) - c0 = p * (x i - c0) - q * (y i - c1) ∧
      y (i + 1) - c1 = q * (x i - c0) + p * (y i - c1)) :
    ∃ θ φ : ℝ, 0 < φ ∧ φ ≤ Real.pi ∧ ∀ i : ℕ,
      x i = c0 + ρ * Real.cos (θ + i * φ) ∧ y i = c1 + ρ * Real.sin (θ + i * φ) := by
  have hp : |p| ≤ 1 := (sq_le_one_iff_abs_le_one p).mp (by nlinarith [sq_nonneg q])
  obtain ⟨hp1, hp2⟩ := abs_le.mp hp
  have hcφ : Real.cos (Real.arccos p) = p := Real.cos_arccos hp1 hp2
  have hsφ : Real.sin (Real.arccos p) = q := by
    have e : 1 - p ^ 2 = q ^ 2 := by linarith
    rw [Real.sin_arccos, e, Real.sqrt_sq hq.le]
  have hφpos : 0 < Real.arccos p := by
    rw [Real.arccos_pos]
    nlinarith [mul_pos hq hq]
  have hρne : ρ ≠ 0 := hρ.ne'
  have hunit : ((x 0 - c0) / ρ) ^ 2 + ((y 0 - c1) / ρ) ^ 2 = 1 := by
    rw [div_pow, div_pow, ← add_div, h0, div_self (pow_ne_zero 2 hρne)]
  obtain ⟨θ, hcθ, hsθ⟩ := ec_exists_angle hunit
  refine ⟨θ, Real.arccos p, hφpos, Real.arccos_le_pi p, ?_⟩
  intro i
  induction i with
  | zero =>
    simp only [Nat.cast_zero, zero_mul, add_zero]
    rw [hcθ, hsθ, mul_div_cancel₀ _ hρne, mul_div_cancel₀ _ hρne]
    constructor
    · ring
    · ring
  | succ i ih =>
    obtain ⟨ih0, ih1⟩ := ih
    obtain ⟨hr0, hr1⟩ := hrec i
    have e : θ + ((i + 1 : ℕ) : ℝ) * Real.arccos p
        = (θ + (i : ℝ) * Real.arccos p) + Real.arccos p := by
      push_cast
      ring
    rw [e, Real.cos_add (θ + (i : ℝ) * Real.arccos p) (Real.arccos p),
      Real.sin_add (θ + (i : ℝ) * Real.arccos p) (Real.arccos p), hcφ, hsφ]
    constructor
    · linear_combination hr0 + p * ih0 - q * ih1
    · linear_combination hr1 + q * ih0 + p * ih1

theorem ec_real_close (x y : ℕ → ℝ) {n : ℕ} (hn : 3 ≤ n) {c0 c1 ρ θ φ : ℝ} (hρ : 0 < ρ)
    (hφ0 : 0 < φ) (hφπ : φ ≤ Real.pi)
    (hform : ∀ i : ℕ,
      x i = c0 + ρ * Real.cos (θ + i * φ) ∧ y i = c1 + ρ * Real.sin (θ + i * φ))
    (hper : x n = x 0 ∧ y n = y 0)
    (hccw : ∀ j, 1 ≤ j → j + 1 < n →
      0 < (x j - x 0) * (y (j + 1) - y 0) - (y j - y 0) * (x (j + 1) - x 0)) :
    (n : ℝ) * φ = 2 * Real.pi := by
  have hρne : ρ ≠ 0 := hρ.ne'
  have hx0 : x 0 = c0 + ρ * Real.cos θ := by
    have h := (hform 0).1
    simp only [Nat.cast_zero, zero_mul, add_zero] at h
    exact h
  have hy0 : y 0 = c1 + ρ * Real.sin θ := by
    have h := (hform 0).2
    simp only [Nat.cast_zero, zero_mul, add_zero] at h
    exact h

  have hsin0 : Real.sin ((n : ℝ) * φ / 2) = 0 := by
    obtain ⟨hx, hy⟩ := hper
    rw [(hform n).1, hx0] at hx
    rw [(hform n).2, hy0] at hy
    have hc : Real.cos (θ + (n : ℝ) * φ) = Real.cos θ :=
      mul_left_cancel₀ hρne (add_left_cancel hx)
    have hs : Real.sin (θ + (n : ℝ) * φ) = Real.sin θ :=
      mul_left_cancel₀ hρne (add_left_cancel hy)
    have h1 : Real.cos (θ + (n : ℝ) * φ - θ) = 1 := by
      rw [Real.cos_sub, hc, hs]
      linarith [Real.sin_sq_add_cos_sq θ]
    have e2 : θ + (n : ℝ) * φ - θ = 2 * ((n : ℝ) * φ / 2) := by ring
    rw [e2, Real.cos_two_mul] at h1
    have h2 : Real.sin ((n : ℝ) * φ / 2) ^ 2 = 0 := by
      linarith [Real.sin_sq_add_cos_sq ((n : ℝ) * φ / 2)]
    exact (pow_eq_zero_iff two_ne_zero).mp h2

  have hA0 : 0 < φ / 2 := by linarith
  have hAπ : φ / 2 < Real.pi := by linarith [Real.pi_pos]
  have hsA : 0 < Real.sin (φ / 2) := Real.sin_pos_of_pos_of_lt_pi hA0 hAπ
  have hprod : ∀ j : ℕ, 1 ≤ j → j + 1 < n →
      0 < Real.sin ((j : ℝ) * φ / 2) * Real.sin (φ / 2 + (j : ℝ) * φ / 2) := by
    intro j hj1 hjn
    have h := hccw j hj1 hjn
    have hxj : x j = c0 + ρ * Real.cos (θ + 2 * ((j : ℝ) * φ / 2)) := by
      have e : θ + 2 * ((j : ℝ) * φ / 2) = θ + (j : ℝ) * φ := by ring
      rw [e]
      exact (hform j).1
    have hyj : y j = c1 + ρ * Real.sin (θ + 2 * ((j : ℝ) * φ / 2)) := by
      have e : θ + 2 * ((j : ℝ) * φ / 2) = θ + (j : ℝ) * φ := by ring
      rw [e]
      exact (hform j).2
    have hxj1 : x (j + 1) = c0 + ρ * Real.cos (θ + 2 * (φ / 2 + (j : ℝ) * φ / 2)) := by
      have e : θ + 2 * (φ / 2 + (j : ℝ) * φ / 2) = θ + ((j + 1 : ℕ) : ℝ) * φ := by
        push_cast
        ring
      rw [e]
      exact (hform (j + 1)).1
    have hyj1 : y (j + 1) = c1 + ρ * Real.sin (θ + 2 * (φ / 2 + (j : ℝ) * φ / 2)) := by
      have e : θ + 2 * (φ / 2 + (j : ℝ) * φ / 2) = θ + ((j + 1 : ℕ) : ℝ) * φ := by
        push_cast
        ring
      rw [e]
      exact (hform (j + 1)).2
    rw [hxj, hyj, hxj1, hyj1, hx0, hy0, ec_cross_formula] at h
    by_contra hneg
    have hm := mul_nonneg (mul_pos (pow_pos hρ 2) hsA).le (neg_nonneg.mpr (not_lt.mp hneg))
    linarith

  have hlt : ∀ j : ℕ, 1 ≤ j → j < n →
      0 < (j : ℝ) * φ / 2 ∧ (j : ℝ) * φ / 2 < Real.pi := by
    intro j hj1
    induction j, hj1 using Nat.le_induction with
    | base =>
      intro _
      simp only [Nat.cast_one, one_mul]
      exact ⟨hA0, hAπ⟩
    | succ j hj ih =>
      intro hjn
      obtain ⟨ih0, ihπ⟩ := ih (by omega)
      have hp := hprod j hj hjn
      have hsj : 0 < Real.sin ((j : ℝ) * φ / 2) := Real.sin_pos_of_pos_of_lt_pi ih0 ihπ
      have hsj1 : 0 < Real.sin (φ / 2 + (j : ℝ) * φ / 2) := by
        by_contra hneg
        have hm := mul_nonneg hsj.le (neg_nonneg.mpr (not_lt.mp hneg))
        linarith
      have e : ((j + 1 : ℕ) : ℝ) * φ / 2 = φ / 2 + (j : ℝ) * φ / 2 := by
        push_cast
        ring
      rw [e]
      refine ⟨by linarith, ?_⟩
      by_contra hlt
      have hge : Real.pi ≤ φ / 2 + (j : ℝ) * φ / 2 := not_lt.mp hlt
      have h1 : 0 ≤ Real.sin (φ / 2 + (j : ℝ) * φ / 2 - Real.pi) :=
        Real.sin_nonneg_of_nonneg_of_le_pi (by linarith) (by linarith)
      rw [Real.sin_sub_pi] at h1
      linarith

  obtain ⟨h0, hπ⟩ := hlt (n - 1) (by omega) (by omega)
  have ecast : ((n - 1 : ℕ) : ℝ) = (n : ℝ) - 1 := by
    rw [Nat.cast_sub (by omega), Nat.cast_one]
  rw [ecast] at h0 hπ
  have h3 : (n : ℝ) * φ / 2 - Real.pi = 0 := by
    have hs : Real.sin ((n : ℝ) * φ / 2 - Real.pi) = 0 := by
      rw [Real.sin_sub_pi, hsin0, neg_zero]
    exact (Real.sin_eq_zero_iff_of_lt_of_lt (by linarith) (by linarith)).mp hs
  linarith

theorem equichordal_circle {n : ℕ} {v : ℕ → Pt} (hn : 3 ≤ n) (hv : CcwPolygon n v)
    (heq : Equichordal v) :
    ∃ c : Pt, ∃ ρ θ : ℝ, 0 < ρ ∧ ∀ i : ℕ,
      v i 0 = c 0 + ρ * Real.cos (θ + 2 * Real.pi * i / n) ∧
      v i 1 = c 1 + ρ * Real.sin (θ + 2 * Real.pi * i / n) := by
  have hS : ∀ i, (v (i + 1) 0 - v i 0) ^ 2 + (v (i + 1) 1 - v i 1) ^ 2
      = (v 1 0 - v 0 0) ^ 2 + (v 1 1 - v 0 1) ^ 2 := by
    intro i
    have h := congrArg (fun t => t ^ 2) (heq i 1)
    simp only [ec_dist_sq] at h
    linear_combination h
  have hD : ∀ i, (v (i + 2) 0 - v i 0) ^ 2 + (v (i + 2) 1 - v i 1) ^ 2
      = (v 2 0 - v 0 0) ^ 2 + (v 2 1 - v 0 1) ^ 2 := by
    intro i
    have h := congrArg (fun t => t ^ 2) (heq i 2)
    simp only [ec_dist_sq] at h
    linear_combination h
  have hC : ∀ i, 0 < (v (i + 1) 0 - v i 0) * (v (i + 2) 1 - v (i + 1) 1)
      - (v (i + 1) 1 - v i 1) * (v (i + 2) 0 - v (i + 1) 0) := by
    intro i
    have h := hv.ccw i (i + 1) (i + 2) (by omega) (by omega) (by omega)
    simp only [cross2, PiLp.sub_apply] at h
    linarith
  obtain ⟨p, q, hq, hpq, h01, hrot⟩ :=
    ec_real_rotation (fun i => v i 0) (fun i => v i 1) hS hD hC
  obtain ⟨c0, c1, ρ, hρ, h0, hrec⟩ :=
    ec_real_centre (fun i => v i 0) (fun i => v i 1) hq hpq h01 hrot
  obtain ⟨θ, φ, hφ0, hφπ, hform⟩ :=
    ec_real_angles (fun i => v i 0) (fun i => v i 1) hq hpq hρ h0 hrec
  have hclose : (n : ℝ) * φ = 2 * Real.pi := by
    refine ec_real_close (fun i => v i 0) (fun i => v i 1) hn hρ hφ0 hφπ hform ?_ ?_
    · have h := hv.per 0
      rw [zero_add] at h
      show v n 0 = v 0 0 ∧ v n 1 = v 0 1
      rw [h]
      exact ⟨rfl, rfl⟩
    · intro j hj1 hjn
      have h := hv.ccw 0 j (j + 1) (by omega) (by omega) (by omega)
      simp only [cross2, PiLp.sub_apply] at h
      exact h
  have hn0 : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  have hφ : φ = 2 * Real.pi / n := by
    rw [eq_div_iff hn0, mul_comm]
    exact hclose
  refine ⟨WithLp.toLp 2 ![c0, c1], ρ, θ, hρ, ?_⟩
  intro i
  have hc0 : (WithLp.toLp 2 ![c0, c1] : Pt) 0 = c0 := rfl
  have hc1 : (WithLp.toLp 2 ![c0, c1] : Pt) 1 = c1 := rfl
  have e : θ + 2 * Real.pi * (i : ℝ) / (n : ℝ) = θ + (i : ℝ) * φ := by
    rw [hφ]
    ring
  rw [hc0, hc1, e]
  exact hform i

theorem circleLemma : CircleLemma := by
  intro n v hn hv heq
  exact equichordal_circle hn hv heq

theorem equichordal_isRegular {C : Finset Pt} {v : ℕ → Pt} (h3 : 3 ≤ C.card)
    (hv : IsCcwEnum C v) (heq : Equichordal v) :
    IsRegularArc C.card C.card C := by
  exact equichordal_isRegular_of_circleLemma circleLemma h3 hv heq

theorem R_odd_regular (C : Finset Pt)
    (hconv : ∀ c ∈ C, c ∉ convexHull ℝ (↑(C.erase c) : Set Pt))
    (hodd : Odd C.card) (h3 : 3 ≤ C.card)
    (hD : (C.offDiag.image (fun p => dist p.1 p.2)).card ≤ C.card / 2) :
    IsRegularArc C.card C.card C := by
  exact R_odd_regular_of_circleLemma circleLemma C hconv hodd h3 hD

end E51

namespace E71

open E51

open scoped Classical

theorem complex_equichordal {z : ℕ → ℂ} {s t : ℝ}
    (h1 : ∀ i, ‖z (i + 1) - z i‖ = s)
    (h2 : ∀ i, ‖z (i + 1 + 1) - z i‖ = t)
    (h3 : ∀ i, 0 < (z (i + 1) - z i).re * (z (i + 1 + 1) - z i).im
        - (z (i + 1) - z i).im * (z (i + 1 + 1) - z i).re) :
    ∀ i k, ‖z (i + k) - z i‖ = ‖z k - z 0‖ := by

  obtain ⟨x, hx⟩ : ∃ x : ℕ → ℝ, ∀ i, x i = (z (i + 1)).re - (z i).re := ⟨_, fun _ => rfl⟩
  obtain ⟨y, hy⟩ : ∃ y : ℕ → ℝ, ∀ i, y i = (z (i + 1)).im - (z i).im := ⟨_, fun _ => rfl⟩
  have hs : ∀ i, x i ^ 2 + y i ^ 2 = s ^ 2 := by
    intro i
    rw [← h1 i, Complex.sq_norm, Complex.normSq_apply, Complex.sub_re, Complex.sub_im, hx, hy]
    ring
  have ht : ∀ i, (x i + x (i + 1)) ^ 2 + (y i + y (i + 1)) ^ 2 = t ^ 2 := by
    intro i
    rw [← h2 i, Complex.sq_norm, Complex.normSq_apply, Complex.sub_re, Complex.sub_im]
    simp only [hx, hy]
    ring
  have hc : ∀ i, 0 < x i * y (i + 1) - y i * x (i + 1) := by
    intro i
    have h := h3 i
    rw [Complex.sub_re, Complex.sub_im, Complex.sub_re, Complex.sub_im] at h
    simp only [hx, hy]
    linarith

  have hP : ∀ i, 2 * (x i * x (i + 1) + y i * y (i + 1)) = t ^ 2 - 2 * s ^ 2 := by
    intro i
    linear_combination ht i - hs i - hs (i + 1)
  have hQ2 : ∀ i, (x i * y (i + 1) - y i * x (i + 1)) ^ 2
      = s ^ 4 - (x i * x (i + 1) + y i * y (i + 1)) ^ 2 := by
    intro i
    linear_combination (x (i + 1) ^ 2 + y (i + 1) ^ 2) * hs i + s ^ 2 * hs (i + 1)
  obtain ⟨p, hp⟩ : ∃ p : ℝ, p = x 0 * x 1 + y 0 * y 1 := ⟨_, rfl⟩
  obtain ⟨q, hq⟩ : ∃ q : ℝ, q = x 0 * y 1 - y 0 * x 1 := ⟨_, rfl⟩
  have hP0 : 2 * p = t ^ 2 - 2 * s ^ 2 := by
    rw [hp]
    exact hP 0
  have hq0 : 0 < q := by
    rw [hq]
    exact hc 0
  have hpq : q ^ 2 = s ^ 4 - p ^ 2 := by
    rw [hp, hq]
    exact hQ2 0
  have hPc : ∀ i, x i * x (i + 1) + y i * y (i + 1) = p := by
    intro i
    linear_combination (1 / 2 : ℝ) * hP i - (1 / 2 : ℝ) * hP0
  have hQc : ∀ i, x i * y (i + 1) - y i * x (i + 1) = q := by
    intro i
    have h : (x i * y (i + 1) - y i * x (i + 1)) ^ 2 = q ^ 2 := by
      rw [hQ2 i, hpq, hPc i]
    exact (sq_eq_sq₀ (hc i).le hq0.le).mp h
  have hs0 : s ^ 2 ≠ 0 := by
    intro h
    have h1' := hs 0
    rw [h] at h1'
    have hx0 : x 0 ^ 2 = 0 := by linarith [sq_nonneg (x 0), sq_nonneg (y 0)]
    have hy0 : y 0 ^ 2 = 0 := by linarith [sq_nonneg (x 0), sq_nonneg (y 0)]
    have hx0' : x 0 = 0 := by simpa using hx0
    have hy0' : y 0 = 0 := by simpa using hy0
    rw [hq, hx0', hy0'] at hq0
    simp at hq0

  have hre : ∀ i, s ^ 2 * x (i + 1) = p * x i - q * y i := by
    intro i
    rw [← hPc i, ← hQc i]
    linear_combination (-(x (i + 1))) * hs i
  have him : ∀ i, s ^ 2 * y (i + 1) = p * y i + q * x i := by
    intro i
    rw [← hPc i, ← hQc i]
    linear_combination (-(y (i + 1))) * hs i
  have hx1 : ∀ i, x (i + 1) = p / s ^ 2 * x i - q / s ^ 2 * y i := by
    intro i
    have h : x (i + 1) = (p * x i - q * y i) / s ^ 2 := by
      rw [eq_div_iff hs0]
      linear_combination hre i
    rw [h]
    ring
  have hy1 : ∀ i, y (i + 1) = p / s ^ 2 * y i + q / s ^ 2 * x i := by
    intro i
    have h : y (i + 1) = (p * y i + q * x i) / s ^ 2 := by
      rw [eq_div_iff hs0]
      linear_combination him i
    rw [h]
    ring
  obtain ⟨ω, hω⟩ : ∃ ω : ℂ, ω = ⟨p / s ^ 2, q / s ^ 2⟩ := ⟨_, rfl⟩
  have hωre : ω.re = p / s ^ 2 := by rw [hω]
  have hωim : ω.im = q / s ^ 2 := by rw [hω]
  have hω1 : ‖ω‖ = 1 := by
    rw [← sq_eq_sq₀ (norm_nonneg _) zero_le_one, Complex.sq_norm, Complex.normSq_apply, hωre,
      hωim, one_pow, div_mul_div_comm, div_mul_div_comm, ← add_div,
      div_eq_one_iff_eq (mul_ne_zero hs0 hs0)]
    linear_combination hpq
  have hrot : ∀ i, z (i + 1 + 1) - z (i + 1) = ω * (z (i + 1) - z i) := by
    intro i
    apply Complex.ext
    · rw [Complex.mul_re, Complex.sub_re, Complex.sub_re, Complex.sub_im, hωre, hωim, ← hx, ← hx,
        ← hy]
      exact hx1 i
    · rw [Complex.mul_im, Complex.sub_im, Complex.sub_re, Complex.sub_im, hωre, hωim, ← hy, ← hx,
        ← hy]
      exact hy1 i
  have ha : ∀ i, z (i + 1) - z i = ω ^ i * (z 1 - z 0) := by
    intro i
    induction i with
    | zero => simp
    | succ i ih =>
      rw [hrot i, ih]
      ring
  have hmain : ∀ k i, z (i + k) - z i = ω ^ i * (z k - z 0) := by
    intro k
    induction k with
    | zero =>
      intro i
      simp
    | succ k ih =>
      intro i
      have e1 : z (i + (k + 1)) - z i = (z (i + k + 1) - z (i + k)) + (z (i + k) - z i) := by
        rw [← Nat.add_assoc]
        ring
      have e2 : z (k + 1) - z 0 = (z (k + 1) - z k) + (z k - z 0) := by ring
      rw [e1, ha (i + k), ih i, e2, ha k]
      ring
  intro i k
  rw [hmain k i, norm_mul, norm_pow, hω1, one_pow, one_mul]

theorem equichordal_of_sides_span2 {n : ℕ} {v : ℕ → Pt} (hv : CcwPolygon n v) (hn : 3 ≤ n)
    (h1 : ∀ x, dist (v x) (v (x + 1)) = dist (v 0) (v 1))
    (h2 : ∀ x, dist (v x) (v (x + 2)) = dist (v 0) (v 2)) :
    Equichordal v := by
  have hd : ∀ p q : Pt, dist p q = ‖(⟨q 0, q 1⟩ : ℂ) - ⟨p 0, p 1⟩‖ := by
    intro p q
    rw [← sq_eq_sq₀ dist_nonneg (norm_nonneg _), Complex.sq_norm, Complex.normSq_apply,
      EuclideanSpace.dist_sq_eq, Fin.sum_univ_two, Real.dist_eq, Real.dist_eq, sq_abs, sq_abs,
      Complex.sub_re, Complex.sub_im]
    ring
  obtain ⟨z, hz⟩ : ∃ z : ℕ → ℂ, ∀ j, z j = ⟨v j 0, v j 1⟩ := ⟨_, fun _ => rfl⟩
  have hdz : ∀ i j, dist (v i) (v j) = ‖z j - z i‖ := by
    intro i j
    rw [hz, hz]
    exact hd _ _
  have h1' : ∀ i, ‖z (i + 1) - z i‖ = dist (v 0) (v 1) := by
    intro i
    rw [← hdz]
    exact h1 i
  have h2' : ∀ i, ‖z (i + 1 + 1) - z i‖ = dist (v 0) (v 2) := by
    intro i
    rw [← hdz]
    exact h2 i
  have h3' : ∀ i, 0 < (z (i + 1) - z i).re * (z (i + 1 + 1) - z i).im
      - (z (i + 1) - z i).im * (z (i + 1 + 1) - z i).re := by
    intro i
    have h := hv.ccw i (i + 1) (i + 1 + 1) (by omega) (by omega) (by omega)
    simp only [cross2, PiLp.sub_apply] at h
    simp only [hz, Complex.sub_re, Complex.sub_im]
    exact h
  intro i k
  rw [hdz, hdz]
  exact complex_equichordal h1' h2' h3' i k

theorem cap_chord {n : ℕ} {v : ℕ → Pt} (hv : CcwPolygon n v) {S : Finset ℝ}
    (hS : ∀ i j, i < j → j < i + n → dist (v i) (v j) ∈ S)
    {a b : ℕ} (hb : b < a + n)
    (hdom : ∀ t, a < t → t < b →
      dist (v a) (v t) ≤ dist (v a) (v b) ∧ dist (v t) (v b) ≤ dist (v a) (v b)) :
    ∀ s w, a ≤ s → s < w → w ≤ b → ¬(s = a ∧ w = b) →
      w ≤ s + rk S (dist (v s) (v w)) + 1 := by
  have key : ∀ k s w, a ≤ s → w = s + k + 1 → w ≤ b → ¬(s = a ∧ w = b) →
      k ≤ rk S (dist (v s) (v w)) := by
    intro k
    induction k with
    | zero =>
      intro s w _ _ _ _
      exact Nat.zero_le _
    | succ k ih =>
      intro s w has hw hwb hne
      have h1 := hv.lemma1 (a := a) (b := b) (s := s) (t := s + k + 1) (u := s + 1) (w := w)
        has (by omega) (by omega) (by omega) (by omega) hwb hb hne
        (hdom (s + k + 1) (by omega) (by omega)).1 (hdom (s + 1) (by omega) (by omega)).2
      have hA := ih s (s + k + 1) has rfl (by omega) (by omega)
      have hB := ih (s + 1) w (by omega) (by omega) hwb (by omega)
      have hSA : dist (v s) (v (s + k + 1)) ∈ S := hS _ _ (by omega) (by omega)
      have hSB : dist (v (s + 1)) (v w) ∈ S := hS _ _ (by omega) (by omega)
      rcases min_lt_iff.mp h1 with h | h
      · have h2 := rk_lt_of_lt hSA h
        omega
      · have h2 := rk_lt_of_lt hSB h
        omega
  intro s w has hsw hwb hne
  have h := key (w - s - 1) s w has (by omega) hwb hne
  omega

theorem even_low_spans {N : ℕ} {v : ℕ → Pt} (hv : CcwPolygon (2 * N) v) (hN : 3 ≤ N)
    (S : Finset ℝ)
    (hS : ∀ i j, i < j → j < i + 2 * N → dist (v i) (v j) ∈ S)
    (hcard : S.card ≤ N)
    (hno : ∀ a b b', a < b → b < a + 2 * N → a < b' → b' < a + 2 * N →
      (∀ i j, i < j → j < i + 2 * N → dist (v i) (v j) ≤ dist (v a) (v b)) →
      (∀ i j, i < j → j < i + 2 * N → dist (v i) (v j) ≤ dist (v a) (v b')) → b = b') :
    ∀ k, 1 ≤ k → k < N → ∀ x, dist (v x) (v (x + k)) = dist (v 0) (v k) := by

  have hswap : ∀ i j j', j' = i + 2 * N → dist (v j) (v j') = dist (v i) (v j) := by
    intro i j j' hj'
    rw [hj', hv.per, dist_comm]
  have hshift : ∀ i j i' j', i' = i + 2 * N → j' = j + 2 * N →
      dist (v i') (v j') = dist (v i) (v j) := by
    intro i j i' j' hi' hj'
    rw [hi', hj', hv.per, hv.per]
  have hrkN : ∀ i j, i < j → j < i + 2 * N → rk S (dist (v i) (v j)) + 1 ≤ N := by
    intro i j hij hj
    have h := rk_lt_card (hS i j hij hj)
    omega

  obtain ⟨a0, b0, hab0, hb0, hmax0⟩ : ∃ a b, a < b ∧ b < a + 2 * N ∧
      ∀ i j, i < j → j < i + 2 * N → dist (v i) (v j) ≤ dist (v a) (v b) := by
    obtain ⟨T, hT⟩ : ∃ T : Finset ℝ, T = S.filter
        (fun x => ∃ i j, i < j ∧ j < i + 2 * N ∧ dist (v i) (v j) = x) := ⟨_, rfl⟩
    have hne : T.Nonempty := by
      refine ⟨dist (v 0) (v 1), ?_⟩
      rw [hT, Finset.mem_filter]
      exact ⟨hS 0 1 (by omega) (by omega), 0, 1, by omega, by omega, rfl⟩
    obtain ⟨m, hm, hmle⟩ := T.exists_max_image id hne
    rw [hT, Finset.mem_filter] at hm
    obtain ⟨-, a, b, hab, hb, hd⟩ := hm
    refine ⟨a, b, hab, hb, ?_⟩
    intro i j hij hj
    have h : dist (v i) (v j) ∈ T := by
      rw [hT, Finset.mem_filter]
      exact ⟨hS i j hij hj, i, j, hij, hj, rfl⟩
    rw [hd]
    exact hmle _ h

  have hdiam_le : ∀ a b, a < b → b < a + 2 * N →
      (∀ i j, i < j → j < i + 2 * N → dist (v i) (v j) ≤ dist (v a) (v b)) → b ≤ a + N := by
    intro a b hab hb hmax
    by_contra hcon
    have hc := cap_chord hv hS hb
      (fun t hat htb => ⟨hmax a t hat (by omega), hmax t b htb (by omega)⟩)
      a (a + N) le_rfl (by omega) (by omega) (by omega)
    rcases lt_or_eq_of_le (hmax a (a + N) (by omega) (by omega)) with h | h
    · have h1 := rk_lt_of_lt (hS a (a + N) (by omega) (by omega)) h
      have h2 := hrkN a b hab hb
      omega
    · have h3 := hno a (a + N) b (by omega) (by omega) hab hb
        (fun i j hij hj => by
          rw [h]
          exact hmax i j hij hj) hmax
      omega
  have hdiam : ∀ a b, a < b → b < a + 2 * N →
      (∀ i j, i < j → j < i + 2 * N → dist (v i) (v j) ≤ dist (v a) (v b)) → b = a + N := by
    intro a b hab hb hmax
    have h1 := hdiam_le a b hab hb hmax
    have h2 := hdiam_le b (a + 2 * N) hb (by omega)
      (fun i j hij hj => by
        rw [hswap a b (a + 2 * N) rfl]
        exact hmax i j hij hj)
    omega

  have hshort : ∀ i j, i < j → j < i + 2 * N → j ≠ i + N →
      dist (v i) (v j) < dist (v a0) (v b0) := by
    intro i j hij hj hne
    rcases lt_or_eq_of_le (hmax0 i j hij hj) with h | h
    · exact h
    · exact absurd (hdiam i j hij hj (fun i' j' h1 h2 => by
        rw [h]
        exact hmax0 i' j' h1 h2)) hne
  have hnonopp : ∀ i j, i < j → j < i + 2 * N → j ≠ i + N →
      rk S (dist (v i) (v j)) + 2 ≤ N := by
    intro i j hij hj hne
    have h1 := rk_lt_of_lt (hS i j hij hj) (hshort i j hij hj hne)
    have h2 := hrkN a0 b0 hab0 hb0
    omega

  have hcap : ∀ j, N ≤ rk S (dist (v j) (v (j + N))) + 2 →
      ∀ s w, j ≤ s → s < w → w ≤ j + N → ¬(s = j ∧ w = j + N) →
        w ≤ s + rk S (dist (v s) (v w)) + 1 := by
    intro j hj
    have hjS : dist (v j) (v (j + N)) ∈ S := hS _ _ (by omega) (by omega)
    refine cap_chord hv hS (a := j) (b := j + N) (by omega) (fun t hjt htb => ⟨?_, ?_⟩)
    · apply le_of_rk_le hjS
      have h := hnonopp j t hjt (by omega) (by omega)
      omega
    · apply le_of_rk_le hjS
      have h := hnonopp t (j + N) htb (by omega) (by omega)
      omega

  have hstep : ∀ j, N ≤ rk S (dist (v j) (v (j + N))) + 2 →
      N ≤ rk S (dist (v (j + 1)) (v (j + 1 + N))) + 2 := by
    intro j hj
    obtain ⟨q, hq⟩ : ∃ q, q + 1 = j + N := ⟨j + N - 1, by omega⟩
    obtain ⟨r, hr⟩ : ∃ r, r = j + 1 + N := ⟨_, rfl⟩
    rw [← hr]
    have hj' : N ≤ rk S (dist (v (j + N)) (v (j + N + N))) + 2 := by
      rw [hswap j (j + N) (j + N + N) (by omega)]
      exact hj
    have c1 := hcap j hj j q le_rfl (by omega) (by omega) (by omega)
    have c1' := hnonopp j q (by omega) (by omega) (by omega)
    have c2 := hcap (j + N) hj' r (j + N + N) (by omega) (by omega) le_rfl (by omega)
    have c2' := hnonopp r (j + N + N) (by omega) (by omega) (by omega)
    have c3 := hcap j hj (j + 1) q (by omega) (by omega) (by omega) (by omega)
    have e2 : dist (v r) (v (j + N + N)) = dist (v j) (v r) := hswap j r (j + N + N) (by omega)
    rw [e2] at c2 c2'
    have hjq : dist (v j) (v q) ∈ S := hS _ _ (by omega) (by omega)
    have hjr : dist (v j) (v r) ∈ S := hS _ _ (by omega) (by omega)
    have heq : dist (v j) (v r) = dist (v j) (v q) := eq_of_rk_eq hjr hjq (by omega)
    have hQ := hv.factQ' (i := j) (j := j + 1) (k := q) (l := r) (by omega) (by omega)
      (by omega) (by omega)
    have hlt : dist (v (j + 1)) (v q) < dist (v (j + 1)) (v r) := by linarith
    have h3 := rk_lt_of_lt (hS (j + 1) q (by omega) (by omega)) hlt
    omega

  have hb0' : b0 = a0 + N := hdiam a0 b0 hab0 hb0 hmax0
  have hgood0 : N ≤ rk S (dist (v a0) (v (a0 + N))) + 2 := by
    obtain ⟨q, hq⟩ : ∃ q, q + 1 = a0 + N := ⟨a0 + N - 1, by omega⟩
    have hc := cap_chord hv hS hb0
      (fun t hat htb => ⟨hmax0 a0 t hat (by omega), hmax0 t b0 htb (by omega)⟩)
      a0 q le_rfl (by omega) (by omega) (by omega)
    have h1 := rk_lt_of_lt (hS a0 q (by omega) (by omega)) (hshort a0 q (by omega) (by omega)
      (by omega))
    rw [hb0'] at h1
    omega
  have hgood : ∀ j, N ≤ rk S (dist (v j) (v (j + N))) + 2 := by
    have hup : ∀ d, N ≤ rk S (dist (v (a0 + d)) (v (a0 + d + N))) + 2 := by
      intro d
      induction d with
      | zero => exact hgood0
      | succ d ih => exact hstep (a0 + d) ih
    intro j
    have h := hup (j + a0 * (2 * N) - a0)
    have hle : a0 ≤ j + a0 * (2 * N) := by
      have h1 : a0 * 1 ≤ a0 * (2 * N) := Nat.mul_le_mul_left a0 (by omega)
      omega
    have e1 : a0 + (j + a0 * (2 * N) - a0) = j + a0 * (2 * N) := by omega
    have e2 : j + a0 * (2 * N) + N = j + N + a0 * (2 * N) := by omega
    rw [e1, e2, hv.per_mul j a0, hv.per_mul (j + N) a0] at h
    exact h

  have hlow : ∀ s w, s < w → w < s + N → w ≤ s + rk S (dist (v s) (v w)) + 1 := by
    intro s w hsw hw
    exact hcap s (hgood s) s w le_rfl hsw (by omega) (by omega)

  have hupp : ∀ d k, k + d + 1 = N → 1 ≤ k → ∀ s w, w = s + k →
      rk S (dist (v s) (v w)) + 1 ≤ k := by
    intro d
    induction d with
    | zero =>
      intro k hk hk1 s w hw
      have h := hnonopp s w (by omega) (by omega) (by omega)
      omega
    | succ d ih =>
      intro k hk hk1 s w hw
      obtain ⟨i, hi⟩ : ∃ i, i + 1 = s + 2 * N := ⟨s + 2 * N - 1, by omega⟩
      obtain ⟨s', hs'⟩ : ∃ s', s' = s + 2 * N := ⟨_, rfl⟩
      obtain ⟨w', hw'⟩ : ∃ w', w' = w + 2 * N := ⟨_, rfl⟩
      have hQ := hv.factQ' (i := i) (j := s') (k := w') (l := w' + 1) (by omega) (by omega)
        (by omega) (by omega)
      have u1 := ih (k + 1) (by omega) (by omega) i w' (by omega)
      have u2 := ih (k + 1) (by omega) (by omega) s' (w' + 1) (by omega)
      have l1 := hlow i w' (by omega) (by omega)
      have l2 := hlow s' (w' + 1) (by omega) (by omega)
      have m1 : dist (v i) (v w') ∈ S := hS _ _ (by omega) (by omega)
      have m2 : dist (v s') (v (w' + 1)) ∈ S := hS _ _ (by omega) (by omega)
      have m3 : dist (v i) (v (w' + 1)) ∈ S := hS _ _ (by omega) (by omega)
      have m4 : dist (v s') (v w') ∈ S := hS _ _ (by omega) (by omega)
      have e12 : dist (v i) (v w') = dist (v s') (v (w' + 1)) := eq_of_rk_eq m1 m2 (by omega)
      have hlong : dist (v i) (v w') ≤ dist (v i) (v (w' + 1)) := by
        apply le_of_rk_le m3
        rcases Nat.lt_or_ge (k + 2) N with h | h
        · have l3 := hlow i (w' + 1) (by omega) (by omega)
          omega
        · have l3 := hgood i
          have e : i + N = w' + 1 := by omega
          rw [e] at l3
          omega
      have hlt : dist (v s') (v w') < dist (v i) (v w') := by linarith
      have h4 := rk_lt_of_lt m4 hlt
      rw [hshift s w s' w' hs' hw'] at h4
      omega
  intro k hk1 hkN x
  apply eq_of_rk_eq (hS x (x + k) (by omega) (by omega)) (hS 0 k (by omega) (by omega))
  have u := hupp (N - 1 - k) k (by omega) hk1 x (x + k) rfl
  have l := hlow x (x + k) (by omega) (by omega)
  have u0 := hupp (N - 1 - k) k (by omega) hk1 0 k (by omega)
  have l0 := hlow 0 k (by omega) (by omega)
  omega

theorem even_equichordal {N : ℕ} {v : ℕ → Pt} (hv : CcwPolygon (2 * N) v) (hN : 3 ≤ N)
    (S : Finset ℝ)
    (hS : ∀ i j, i < j → j < i + 2 * N → dist (v i) (v j) ∈ S)
    (hcard : S.card ≤ N)
    (hno : ∀ a b b', a < b → b < a + 2 * N → a < b' → b' < a + 2 * N →
      (∀ i j, i < j → j < i + 2 * N → dist (v i) (v j) ≤ dist (v a) (v b)) →
      (∀ i j, i < j → j < i + 2 * N → dist (v i) (v j) ≤ dist (v a) (v b')) → b = b') :
    Equichordal v := by
  have h := even_low_spans hv hN S hS hcard hno
  exact equichordal_of_sides_span2 hv (by omega) (h 1 le_rfl (by omega))
    (h 2 (by omega) (by omega))

theorem even_rigidity_enum (C : Finset Pt) (heven : Even C.card) (h6 : 6 ≤ C.card)
    (hD : (C.offDiag.image (fun p => dist p.1 p.2)).card = C.card / 2)
    (hno : ∀ a ∈ C, ∀ b ∈ C, ∀ b' ∈ C,
      (∀ x ∈ C, ∀ y ∈ C, dist x y ≤ dist a b) →
      (∀ x ∈ C, ∀ y ∈ C, dist x y ≤ dist a b') → b = b')
    {v : ℕ → Pt} (hv : IsCcwEnum C v) :
    Equichordal v := by
  obtain ⟨N, hN⟩ := heven
  have hcard2 : C.card = 2 * N := by omega
  have hpoly : CcwPolygon (2 * N) v := by
    rw [← hcard2]
    exact hv.poly
  have hne : ∀ i j, i < j → j < i + 2 * N → v i ≠ v j :=
    fun i j hij hj => hpoly.ne (by omega) hij hj
  refine even_equichordal hpoly (by omega) (C.offDiag.image (fun p => dist p.1 p.2)) ?_ ?_ ?_
  · intro i j hij hj
    rw [Finset.mem_image]
    refine ⟨(v i, v j), ?_, rfl⟩
    rw [Finset.mem_offDiag]
    exact ⟨hv.mem i, hv.mem j, hne i j hij hj⟩
  · rw [hD, hcard2]
    omega
  · intro a b b' hab hb hab' hb' hmax hmax'
    have key : ∀ c d, (∀ i j, i < j → j < i + 2 * N → dist (v i) (v j) ≤ dist (v c) (v d)) →
        ∀ x ∈ C, ∀ y ∈ C, dist x y ≤ dist (v c) (v d) := by
      intro c d hm x hx y hy
      obtain ⟨i, hi, rfl⟩ := hv.surj x hx
      obtain ⟨j, hj, rfl⟩ := hv.surj y hy
      rcases lt_trichotomy i j with h | h | h
      · exact hm i j h (by omega)
      · rw [h, dist_self]
        exact dist_nonneg
      · rw [dist_comm (v i) (v j)]
        exact hm j i h (by omega)
    have hbb := hno (v a) (hv.mem a) (v b) (hv.mem b) (v b') (hv.mem b') (key a b hmax)
      (key a b' hmax')
    by_contra hne'
    rcases Nat.lt_or_gt_of_ne hne' with h | h
    · exact hne b b' h (by omega) hbb
    · exact hne b' b h (by omega) hbb.symm

theorem even_regular_of_no_double_diameter (C : Finset Pt)
    (hconv : ∀ c ∈ C, c ∉ convexHull ℝ (↑(C.erase c) : Set Pt))
    (heven : Even C.card) (h6 : 6 ≤ C.card)
    (hD : (C.offDiag.image (fun p => dist p.1 p.2)).card = C.card / 2)
    (hno : ∀ a ∈ C, ∀ b ∈ C, ∀ b' ∈ C,
      (∀ x ∈ C, ∀ y ∈ C, dist x y ≤ dist a b) →
      (∀ x ∈ C, ∀ y ∈ C, dist x y ≤ dist a b') → b = b') :
    IsRegularArc C.card C.card C := by
  obtain ⟨v, hv⟩ := exists_ccw_enum C hconv (by omega)
  exact equichordal_isRegular (by omega) hv (even_rigidity_enum C heven h6 hD hno hv)

def REven : Prop :=
  ∀ C : Finset Pt, (∀ c ∈ C, c ∉ convexHull ℝ (↑(C.erase c) : Set Pt)) →
    Even C.card → 8 ≤ C.card →
    (C.offDiag.image (fun p => dist p.1 p.2)).card = C.card / 2 →
    IsRegularArc C.card C.card C ∨ IsRegularArc (C.card + 1) C.card C

def DoubleDiameterChordal : Prop :=
  ∀ C : Finset Pt, (∀ c ∈ C, c ∉ convexHull ℝ (↑(C.erase c) : Set Pt)) →
    Even C.card → 8 ≤ C.card →
    (C.offDiag.image (fun p => dist p.1 p.2)).card = C.card / 2 →
    (∃ a ∈ C, ∃ b ∈ C, ∃ b' ∈ C, b ≠ b' ∧
      (∀ x ∈ C, ∀ y ∈ C, dist x y ≤ dist a b) ∧
      (∀ x ∈ C, ∀ y ∈ C, dist x y ≤ dist a b')) →
    ∃ x : Pt, x ∉ C ∧ ∃ w : ℕ → Pt, IsCcwEnum (insert x C) w ∧ Equichordal w

def DoubleDiameterRegular : Prop :=
  ∀ C : Finset Pt, (∀ c ∈ C, c ∉ convexHull ℝ (↑(C.erase c) : Set Pt)) →
    Even C.card → 8 ≤ C.card →
    (C.offDiag.image (fun p => dist p.1 p.2)).card = C.card / 2 →
    (∃ a ∈ C, ∃ b ∈ C, ∃ b' ∈ C, b ≠ b' ∧
      (∀ x ∈ C, ∀ y ∈ C, dist x y ≤ dist a b) ∧
      (∀ x ∈ C, ∀ y ∈ C, dist x y ≤ dist a b')) →
    IsRegularArc (C.card + 1) C.card C

theorem exists_double_diameter {C : Finset Pt}
    (hno : ¬ ∀ a ∈ C, ∀ b ∈ C, ∀ b' ∈ C,
      (∀ x ∈ C, ∀ y ∈ C, dist x y ≤ dist a b) →
      (∀ x ∈ C, ∀ y ∈ C, dist x y ≤ dist a b') → b = b') :
    ∃ a ∈ C, ∃ b ∈ C, ∃ b' ∈ C, b ≠ b' ∧
      (∀ x ∈ C, ∀ y ∈ C, dist x y ≤ dist a b) ∧
      (∀ x ∈ C, ∀ y ∈ C, dist x y ≤ dist a b') := by
  by_contra hcon
  apply hno
  intro a ha b hb b' hb' hm hm'
  by_contra hbb
  exact hcon ⟨a, ha, b, hb, b', hb', hbb, hm, hm'⟩

theorem isRegularArc_of_insert {C : Finset Pt} {x : Pt} {w : ℕ → Pt} (h2 : 2 ≤ C.card)
    (hx : x ∉ C) (hw : IsCcwEnum (insert x C) w) (heq : Equichordal w) :
    IsRegularArc (C.card + 1) C.card C := by
  have hcard : (insert x C).card = C.card + 1 := Finset.card_insert_of_notMem hx
  have hpoly : CcwPolygon (C.card + 1) w := by
    rw [← hcard]
    exact hw.poly
  obtain ⟨c, ρ, θ, hρ, hc⟩ := equichordal_circle (n := C.card + 1) (by omega) hpoly heq
  obtain ⟨i0, hi0, hwi0⟩ := hw.surj x (Finset.mem_insert_self x C)
  rw [hcard] at hi0
  have hcoord : ∀ j : ℕ,
      w (i0 + 1 + j) 0 = c 0 + ρ * Real.cos
        (θ + 2 * Real.pi * ((i0 + 1 : ℕ) : ℝ) / ((C.card + 1 : ℕ) : ℝ)
          + 2 * Real.pi * (j : ℝ) / ((C.card + 1 : ℕ) : ℝ)) ∧
      w (i0 + 1 + j) 1 = c 1 + ρ * Real.sin
        (θ + 2 * Real.pi * ((i0 + 1 : ℕ) : ℝ) / ((C.card + 1 : ℕ) : ℝ)
          + 2 * Real.pi * (j : ℝ) / ((C.card + 1 : ℕ) : ℝ)) := by
    intro j
    have h := hc (i0 + 1 + j)
    have e : θ + 2 * Real.pi * ((i0 + 1 + j : ℕ) : ℝ) / ((C.card + 1 : ℕ) : ℝ)
        = θ + 2 * Real.pi * ((i0 + 1 : ℕ) : ℝ) / ((C.card + 1 : ℕ) : ℝ)
          + 2 * Real.pi * (j : ℝ) / ((C.card + 1 : ℕ) : ℝ) := by
      push_cast
      ring
    rw [e] at h
    exact h
  refine ⟨c, ρ, θ + 2 * Real.pi * ((i0 + 1 : ℕ) : ℝ) / ((C.card + 1 : ℕ) : ℝ), hρ, ?_⟩
  intro p
  constructor
  · intro hp
    obtain ⟨i, hi, hwi⟩ := hw.surj p (Finset.mem_insert_of_mem hp)
    rw [hcard] at hi
    have hne : i ≠ i0 := by
      intro h
      rw [h, hwi0] at hwi
      rw [hwi] at hx
      exact hx hp
    rcases Nat.lt_or_gt_of_ne hne with h | h
    · refine ⟨i + C.card - i0, by omega, ?_⟩
      have e : i0 + 1 + (i + C.card - i0) = i + (C.card + 1) := by omega
      have h' := hcoord (i + C.card - i0)
      rw [e, hpoly.per, hwi] at h'
      exact h'
    · refine ⟨i - i0 - 1, by omega, ?_⟩
      have e : i0 + 1 + (i - i0 - 1) = i := by omega
      have h' := hcoord (i - i0 - 1)
      rw [e, hwi] at h'
      exact h'
  · rintro ⟨j, hj, h0, h1⟩
    have hpw : p = w (i0 + 1 + j) := by
      apply pt_ext
      · rw [h0, (hcoord j).1]
      · rw [h1, (hcoord j).2]
    have hmem : p ∈ insert x C := by
      rw [hpw]
      exact hw.mem _
    rcases Finset.mem_insert.mp hmem with h | h
    · exfalso
      have hne := hpoly.ne (by omega) (i := i0) (j := i0 + 1 + j) (by omega) (by omega)
      apply hne
      rw [hwi0, ← hpw, h]
    · exact h

theorem doubleDiameterRegular_of_chordal (h : DoubleDiameterChordal) :
    DoubleDiameterRegular := by
  intro C hconv heven h8 hD hdd
  obtain ⟨x, hx, w, hw, heq⟩ := h C hconv heven h8 hD hdd
  exact isRegularArc_of_insert (by omega) hx hw heq

theorem rEven_of_doubleDiameterRegular (h : DoubleDiameterRegular) : REven := by
  intro C hconv heven h8 hD
  by_cases hno : ∀ a ∈ C, ∀ b ∈ C, ∀ b' ∈ C,
      (∀ x ∈ C, ∀ y ∈ C, dist x y ≤ dist a b) →
      (∀ x ∈ C, ∀ y ∈ C, dist x y ≤ dist a b') → b = b'
  · exact Or.inl (even_regular_of_no_double_diameter C hconv heven (by omega) hD hno)
  · exact Or.inr (h C hconv heven h8 hD (exists_double_diameter hno))

end E71

namespace E101

open E51 E71

open scoped Classical

theorem cap_step {n : ℕ} {v : ℕ → Pt} (hv : CcwPolygon n v) {S : Finset ℝ}
    (hS : ∀ i j, i < j → j < i + n → dist (v i) (v j) ∈ S)
    {a b : ℕ} (hab : a + 1 < b) (hb : b < a + n)
    (hmax : ∀ x y, a ≤ x → x < y → y ≤ b → ¬(x = a ∧ y = b) →
      dist (v x) (v y) < dist (v a) (v b))
    (hrk : rk S (dist (v a) (v b)) + 1 ≤ b - a) :
    rk S (dist (v a) (v (b - 1))) + 2 = b - a ∧
    rk S (dist (v (a + 1)) (v b)) + 2 = b - a ∧
    (a + 2 < b → rk S (dist (v (a + 1)) (v (b - 1))) + 3 = b - a) ∧
    (∀ x y, a + 1 ≤ x → x < y → y ≤ b - 1 → ¬(x = a + 1 ∧ y = b - 1) →
      dist (v x) (v y) < dist (v (a + 1)) (v (b - 1))) := by
  have hc := cap_chord hv hS hb (fun t hat htb =>
    ⟨le_of_lt (hmax a t le_rfl hat (by omega) (by omega)),
      le_of_lt (hmax t b (by omega) htb le_rfl (by omega))⟩)
  have hαS : dist (v a) (v (b - 1)) ∈ S := hS _ _ (by omega) (by omega)
  have hβS : dist (v (a + 1)) (v b) ∈ S := hS _ _ (by omega) (by omega)
  have hα := hmax a (b - 1) le_rfl (by omega) (by omega) (by omega)
  have hβ := hmax (a + 1) b (by omega) (by omega) le_rfl (by omega)
  have hαr := rk_lt_of_lt hαS hα
  have hβr := rk_lt_of_lt hβS hβ
  have hαc := hc a (b - 1) le_rfl (by omega) (by omega) (by omega)
  have hβc := hc (a + 1) b (by omega) (by omega) le_rfl (by omega)
  have eα : rk S (dist (v a) (v (b - 1))) + 2 = b - a := by omega
  have eβ : rk S (dist (v (a + 1)) (v b)) + 2 = b - a := by omega
  have hαβ : dist (v a) (v (b - 1)) = dist (v (a + 1)) (v b) :=
    eq_of_rk_eq hαS hβS (by omega)

  have hle : ∀ x y, a ≤ x → x < y → y ≤ b → ¬(x = a ∧ y = b) →
      dist (v x) (v y) ≤ dist (v a) (v (b - 1)) := by
    intro x y hax hxy hyb hne
    have h1 := rk_lt_of_lt (hS x y hxy (by omega)) (hmax x y hax hxy hyb hne)
    exact le_of_rk_le hαS (by omega)
  refine ⟨eα, eβ, ?_, ?_⟩
  · intro h3
    have hιS : dist (v (a + 1)) (v (b - 1)) ∈ S := hS _ _ (by omega) (by omega)
    have hιc := hc (a + 1) (b - 1) (by omega) (by omega) (by omega) (by omega)
    have hQ := hv.factQ' (i := a) (j := a + 1) (k := b - 1) (l := b) (by omega) (by omega)
      (by omega) hb
    have hιlt : dist (v (a + 1)) (v (b - 1)) < dist (v a) (v (b - 1)) := by linarith
    have hιr := rk_lt_of_lt hιS hιlt
    omega
  ·
    have c1 : ∀ x y, a + 1 < x → x < y → y ≤ b - 1 →
        dist (v x) (v y) < dist (v (a + 1)) (v y) := by
      intro x y hx hxy hy
      have hQ := hv.factQ' (i := a + 1) (j := x) (k := y) (l := b) hx hxy (by omega)
        (by omega)
      have h1 := hle x b (by omega) (by omega) le_rfl (by omega)
      linarith
    have c2 : ∀ x y, a + 1 ≤ x → x < y → y < b - 1 →
        dist (v x) (v y) < dist (v x) (v (b - 1)) := by
      intro x y hx hxy hy
      have hQ := hv.factQ' (i := a) (j := x) (k := y) (l := b - 1) (by omega) hxy hy
        (by omega)
      have h1 := hle a y le_rfl (by omega) (by omega) (by omega)
      linarith
    intro x y hx hxy hy hne
    rcases Nat.lt_or_ge (a + 1) x with h | h
    · rcases Nat.lt_or_ge y (b - 1) with h' | h'
      · exact lt_trans (c1 x y h hxy hy) (c2 (a + 1) y le_rfl (by omega) h')
      · have e : y = b - 1 := by omega
        rw [e]
        exact c1 x (b - 1) h (by omega) le_rfl
    · have e : x = a + 1 := by omega
      rw [e]
      exact c2 (a + 1) y le_rfl (by omega) (by omega)

theorem cap_nested {n : ℕ} {v : ℕ → Pt} (hv : CcwPolygon n v) {S : Finset ℝ}
    (hS : ∀ i j, i < j → j < i + n → dist (v i) (v j) ∈ S)
    {a b : ℕ} (hb : b < a + n)
    (hmax : ∀ x y, a ≤ x → x < y → y ≤ b → ¬(x = a ∧ y = b) →
      dist (v x) (v y) < dist (v a) (v b))
    (hrk : rk S (dist (v a) (v b)) + 1 ≤ b - a) :
    ∀ i, a + 2 * i < b →
      (∀ x y, a + i ≤ x → x < y → y ≤ b - i → ¬(x = a + i ∧ y = b - i) →
        dist (v x) (v y) < dist (v (a + i)) (v (b - i))) ∧
      rk S (dist (v (a + i)) (v (b - i))) + 1 ≤ b - i - (a + i) := by
  intro i
  induction i with
  | zero =>
    intro _
    simp only [Nat.add_zero, Nat.sub_zero]
    exact ⟨hmax, hrk⟩
  | succ i ih =>
    intro hi
    obtain ⟨hm, hr⟩ := ih (by omega)
    obtain ⟨-, -, h3, h4⟩ := cap_step hv hS (a := a + i) (b := b - i) (by omega) (by omega)
      hm hr
    have e1 : a + i + 1 = a + (i + 1) := by omega
    have e2 : b - i - 1 = b - (i + 1) := by omega
    have h3' := h3 (by omega)
    rw [e1, e2] at h4 h3'
    exact ⟨h4, by omega⟩

theorem cap_zigzag {n : ℕ} {v : ℕ → Pt} (hv : CcwPolygon n v) {S : Finset ℝ}
    (hS : ∀ i j, i < j → j < i + n → dist (v i) (v j) ∈ S)
    {a b : ℕ} (hb : b < a + n)
    (hmax : ∀ x y, a ≤ x → x < y → y ≤ b → ¬(x = a ∧ y = b) →
      dist (v x) (v y) < dist (v a) (v b))
    (hrk : rk S (dist (v a) (v b)) + 1 ≤ b - a) :
    ∀ x y, a ≤ x → x < y → y ≤ b → x + y ≤ a + b + 1 → a + b ≤ x + y + 1 →
      rk S (dist (v x) (v y)) + 1 = y - x := by
  have hnest := cap_nested hv hS hb hmax hrk

  have hside : ∀ i, a + 2 * i < b →
      rk S (dist (v (a + i)) (v (b - i))) + 1 = b - i - (a + i) := by
    intro i hi
    obtain ⟨hm, hr⟩ := hnest i hi
    rcases Nat.lt_or_ge (a + i + 1) (b - i) with h | h
    · obtain ⟨h1, -, -, -⟩ := cap_step hv hS (a := a + i) (b := b - i) h (by omega) hm hr
      have hα := hm (a + i) (b - i - 1) le_rfl (by omega) (by omega) (by omega)
      have hαr := rk_lt_of_lt (hS _ _ (by omega) (by omega)) hα
      omega
    · omega
  intro x y hax hxy hyb h1 h2
  rcases Nat.lt_trichotomy (x + y) (a + b) with h | h | h
  ·
    have hi : a + 2 * (x - a) < b := by omega
    obtain ⟨hm, hr⟩ := hnest (x - a) hi
    obtain ⟨hα, -, -, -⟩ := cap_step hv hS (a := a + (x - a)) (b := b - (x - a)) (by omega)
      (by omega) hm hr
    have e1 : a + (x - a) = x := by omega
    have e2 : b - (x - a) - 1 = y := by omega
    rw [e1, e2] at hα
    omega
  ·
    have hi : a + 2 * (x - a) < b := by omega
    have h' := hside (x - a) hi
    have e1 : a + (x - a) = x := by omega
    have e2 : b - (x - a) = y := by omega
    rw [e1, e2] at h'
    exact h'
  ·
    have hi : a + 2 * (x - a - 1) < b := by omega
    obtain ⟨hm, hr⟩ := hnest (x - a - 1) hi
    obtain ⟨-, hβ, -, -⟩ := cap_step hv hS (a := a + (x - a - 1)) (b := b - (x - a - 1))
      (by omega) (by omega) hm hr
    have e1 : a + (x - a - 1) + 1 = x := by omega
    have e2 : b - (x - a - 1) = y := by omega
    rw [e1, e2] at hβ
    omega

theorem cap_zigzag_rigid {n : ℕ} {v : ℕ → Pt} (hv : CcwPolygon n v) {S : Finset ℝ}
    (hS : ∀ i j, i < j → j < i + n → dist (v i) (v j) ∈ S)
    {a b : ℕ} (hb : b < a + n) (hcard : a + S.card + 1 ≤ b)
    (hmax : ∀ i j, a ≤ i → i < j → j ≤ b → dist (v i) (v j) ≤ dist (v a) (v b)) :
    rk S (dist (v a) (v b)) + 2 = b - a ∧
    ∀ x y, a ≤ x → x < y → y ≤ b → ¬(x = a ∧ y = b) → x + y ≤ a + b + 1 →
      a + b ≤ x + y + 1 → rk S (dist (v x) (v y)) + 1 = y - x := by
  have hab : a < b := by omega
  have hσr := rk_lt_card (hS a b hab hb)
  have hab1 : a + 1 < b := by omega
  have hside := hv.cap_side hS hab hb hmax
  have hσ : rk S (dist (v a) (v b)) + 2 = b - a := by omega
  obtain ⟨hα, hβ⟩ := hv.cap_rigid hS hab1 hb hcard hmax
  refine ⟨hσ, ?_⟩

  have hinner : a + 2 < b →
      (∀ x y, a + 1 ≤ x → x < y → y ≤ b - 1 → ¬(x = a + 1 ∧ y = b - 1) →
        dist (v x) (v y) < dist (v (a + 1)) (v (b - 1))) ∧
      rk S (dist (v (a + 1)) (v (b - 1))) + 1 ≤ b - 1 - (a + 1) := by
    intro h3
    have c1 : ∀ x y, a + 1 < x → x < y → y ≤ b - 1 →
        dist (v x) (v y) < dist (v (a + 1)) (v y) := by
      intro x y hx hxy hy
      have hQ := hv.factQ' (i := a + 1) (j := x) (k := y) (l := b) hx hxy (by omega)
        (by omega)
      have h1 := hmax x b (by omega) (by omega) le_rfl
      linarith
    have c2 : ∀ x y, a + 1 ≤ x → x < y → y < b - 1 →
        dist (v x) (v y) < dist (v x) (v (b - 1)) := by
      intro x y hx hxy hy
      have hQ := hv.factQ' (i := a) (j := x) (k := y) (l := b - 1) (by omega) hxy hy
        (by omega)
      have h1 := hmax a y le_rfl (by omega) (by omega)
      linarith
    constructor
    · intro x y hx hxy hy hne
      rcases Nat.lt_or_ge (a + 1) x with h | h
      · rcases Nat.lt_or_ge y (b - 1) with h' | h'
        · exact lt_trans (c1 x y h hxy hy) (c2 (a + 1) y le_rfl (by omega) h')
        · have e : y = b - 1 := by omega
          rw [e]
          exact c1 x (b - 1) h (by omega) le_rfl
      · have e : x = a + 1 := by omega
        rw [e]
        exact c2 (a + 1) y le_rfl (by omega) (by omega)
    · have hQ := hv.factQ' (i := a) (j := a + 1) (k := b - 1) (l := b) (by omega) (by omega)
        (by omega) hb
      have hιS : dist (v (a + 1)) (v (b - 1)) ∈ S := hS _ _ (by omega) (by omega)
      have hιlt : dist (v (a + 1)) (v (b - 1)) < dist (v a) (v b) := by linarith
      have hιr := rk_lt_of_lt hιS hιlt
      omega
  intro x y hax hxy hyb hne h1 h2
  rcases Nat.lt_or_ge a x with hx | hx
  · rcases Nat.lt_or_ge y b with hy | hy
    · obtain ⟨hm, hr⟩ := hinner (by omega)
      exact cap_zigzag hv hS (a := a + 1) (b := b - 1) (by omega) hm hr x y (by omega) hxy
        (by omega) (by omega) (by omega)
    · have ex : x = a + 1 := by omega
      have ey : y = b := by omega
      rw [ex, ey, hβ]
      omega
  · have ex : x = a := by omega
    have ey : y = b - 1 := by omega
    rw [ex, ey, hα]
    omega

theorem cap_ineq {n : ℕ} {v : ℕ → Pt} (hv : CcwPolygon n v) {a b : ℕ} (hb : b < a + n)
    (hβ : ∀ x, a < x → x < b → dist (v x) (v b) ≤ dist (v (a + 1)) (v b))
    (hα : ∀ y, a < y → y < b → dist (v a) (v y) ≤ dist (v a) (v (b - 1))) :
    (∀ x y, a + 1 < x → x < y → y ≤ b - 1 → dist (v x) (v y) < dist (v (a + 1)) (v y)) ∧
    (∀ x y, a + 1 ≤ x → x < y → y < b - 1 → dist (v x) (v y) < dist (v x) (v (b - 1))) := by
  constructor
  · intro x y hx hxy hy
    have hQ := hv.factQ' (i := a + 1) (j := x) (k := y) (l := b) hx hxy (by omega) (by omega)
    have h1 := hβ x (by omega) (by omega)
    linarith
  · intro x y hx hxy hy
    have hQ := hv.factQ' (i := a) (j := x) (k := y) (l := b - 1) (by omega) hxy hy (by omega)
    have h1 := hα y (by omega) (by omega)
    linarith

theorem cap_rigid_ineq {n : ℕ} {v : ℕ → Pt} (hv : CcwPolygon n v) {S : Finset ℝ}
    (hS : ∀ i j, i < j → j < i + n → dist (v i) (v j) ∈ S)
    {a b : ℕ} (hb : b < a + n) (hcard : a + S.card + 1 ≤ b)
    (hmax : ∀ i j, a ≤ i → i < j → j ≤ b → dist (v i) (v j) ≤ dist (v a) (v b)) :
    (∀ x y, a + 1 < x → x < y → y ≤ b - 1 → dist (v x) (v y) < dist (v (a + 1)) (v y)) ∧
    (∀ x y, a + 1 ≤ x → x < y → y < b - 1 → dist (v x) (v y) < dist (v x) (v (b - 1))) := by
  have hσr := rk_lt_card (hS a b (by omega) hb)
  obtain ⟨hα, hβ⟩ := hv.cap_rigid hS (by omega) hb hcard hmax
  refine cap_ineq hv hb ?_ ?_
  · intro x hx hxb
    rw [hβ]
    exact hmax x b (by omega) hxb le_rfl
  · intro y hy hyb
    rw [hα]
    exact hmax a y le_rfl hy (by omega)

theorem cap_rigid_nested {n : ℕ} {v : ℕ → Pt} (hv : CcwPolygon n v) {S : Finset ℝ}
    (hS : ∀ i j, i < j → j < i + n → dist (v i) (v j) ∈ S)
    {a b : ℕ} (hb : b < a + n) (hcard : a + S.card + 1 ≤ b)
    (hmax : ∀ i j, a ≤ i → i < j → j ≤ b → dist (v i) (v j) ≤ dist (v a) (v b)) :
    ∀ i, 1 ≤ i → a + 2 * i < b → ∀ x y, a + i ≤ x → x < y → y ≤ b - i →
      ¬(x = a + i ∧ y = b - i) → dist (v x) (v y) < dist (v (a + i)) (v (b - i)) := by
  obtain ⟨c1, c2⟩ := cap_rigid_ineq hv hS hb hcard hmax
  obtain ⟨-, hz⟩ := cap_zigzag_rigid hv hS hb hcard hmax
  intro i hi1 hi

  have hm : ∀ x y, a + 1 ≤ x → x < y → y ≤ b - 1 → ¬(x = a + 1 ∧ y = b - 1) →
      dist (v x) (v y) < dist (v (a + 1)) (v (b - 1)) := by
    intro x y hx hxy hy hne
    rcases Nat.lt_or_ge (a + 1) x with h | h
    · rcases Nat.lt_or_ge y (b - 1) with h' | h'
      · exact lt_trans (c1 x y h hxy hy) (c2 (a + 1) y le_rfl (by omega) h')
      · have e : y = b - 1 := by omega
        rw [e]
        exact c1 x (b - 1) h (by omega) le_rfl
    · have e : x = a + 1 := by omega
      rw [e]
      exact c2 (a + 1) y le_rfl (by omega) (by omega)
  have hr : rk S (dist (v (a + 1)) (v (b - 1))) + 1 ≤ b - 1 - (a + 1) :=
    le_of_eq (hz (a + 1) (b - 1) (by omega) (by omega) (by omega) (by omega) (by omega)
      (by omega))
  obtain ⟨hn, -⟩ := cap_nested hv hS (a := a + 1) (b := b - 1) (by omega) hm hr (i - 1)
    (by omega)
  have e1 : a + 1 + (i - 1) = a + i := by omega
  have e2 : b - 1 - (i - 1) = b - i := by omega
  rw [e1, e2] at hn
  exact hn

theorem diameter_span {N : ℕ} {v : ℕ → Pt} (hv : CcwPolygon (2 * N) v) (S : Finset ℝ)
    (hS : ∀ i j, i < j → j < i + 2 * N → dist (v i) (v j) ∈ S) (hcard : S.card ≤ N)
    {a b : ℕ} (hab : a < b) (hb : b < a + 2 * N)
    (hmax : ∀ i j, i < j → j < i + 2 * N → dist (v i) (v j) ≤ dist (v a) (v b)) :
    a + N ≤ b + 1 ∧ b ≤ a + N + 1 := by
  have hσr := rk_lt_card (hS a b hab hb)
  have h1 := hv.cap_side hS hab hb (fun i j _ hij _ => hmax i j hij (by omega))
  have e : dist (v b) (v (a + 2 * N)) = dist (v a) (v b) := by
    rw [hv.per, dist_comm]
  have h2 := hv.cap_side hS (a := b) (b := a + 2 * N) (by omega) (by omega)
    (fun i j _ hij _ => by
      rw [e]
      exact hmax i j hij (by omega))
  rw [e] at h2
  constructor <;> omega

theorem diameter_pair {N : ℕ} {v : ℕ → Pt} (hv : CcwPolygon (2 * N) v) (hN : 2 ≤ N)
    (S : Finset ℝ) (hS : ∀ i j, i < j → j < i + 2 * N → dist (v i) (v j) ∈ S)
    (hcard : S.card ≤ N) {a : ℕ}
    (hmax : ∀ i j, i < j → j < i + 2 * N → dist (v i) (v j) ≤ dist (v a) (v (a + N + 1))) :
    dist (v a) (v (a + N)) = dist (v a) (v (a + N + 1)) ∧
      dist (v (a + 1)) (v (a + N + 1)) = dist (v a) (v (a + N + 1)) := by
  have h := hv.cap_rigid hS (a := a) (b := a + N + 1) (by omega) (by omega) (by omega)
    (fun i j _ hij _ => hmax i j hij (by omega))
  rw [Nat.add_sub_cancel] at h
  exact h

theorem diameter_pair_pattern {N : ℕ} {v : ℕ → Pt} (hv : CcwPolygon (2 * N) v) (hN : 2 ≤ N)
    (S : Finset ℝ) (hS : ∀ i j, i < j → j < i + 2 * N → dist (v i) (v j) ∈ S)
    (hcard : S.card ≤ N) {a : ℕ}
    (hmax : ∀ i j, i < j → j < i + 2 * N → dist (v i) (v j) ≤ dist (v a) (v (a + N + 1))) :
    S.card = N ∧
    ∀ x y, a ≤ x → x < y → y ≤ a + N + 1 → ¬(x = a ∧ y = a + N + 1) →
      x + y ≤ a + (a + N + 1) + 1 → a + (a + N + 1) ≤ x + y + 1 →
      rk S (dist (v x) (v y)) + 1 = y - x := by
  obtain ⟨h1, h2⟩ := cap_zigzag_rigid hv hS (a := a) (b := a + N + 1) (by omega) (by omega)
    (fun i j _ hij _ => hmax i j hij (by omega))
  have hσr := rk_lt_card (hS a (a + N + 1) (by omega) (by omega))
  exact ⟨by omega, h2⟩

theorem diameter_pair_nested {N : ℕ} {v : ℕ → Pt} (hv : CcwPolygon (2 * N) v)
    (S : Finset ℝ) (hS : ∀ i j, i < j → j < i + 2 * N → dist (v i) (v j) ∈ S)
    (hcard : S.card ≤ N) {a : ℕ}
    (hmax : ∀ i j, i < j → j < i + 2 * N → dist (v i) (v j) ≤ dist (v a) (v (a + N + 1))) :
    ∀ i, 1 ≤ i → 2 * i < N + 1 → ∀ x y, a + i ≤ x → x < y → y ≤ a + N + 1 - i →
      ¬(x = a + i ∧ y = a + N + 1 - i) →
      dist (v x) (v y) < dist (v (a + i)) (v (a + N + 1 - i)) := by
  intro i hi1 hi
  exact cap_rigid_nested hv hS (a := a) (b := a + N + 1) (by omega) (by omega)
    (fun i j _ hij _ => hmax i j hij (by omega)) i hi1 (by omega)

theorem exists_long_diameter {N : ℕ} {v : ℕ → Pt} (hv : CcwPolygon (2 * N) v) (S : Finset ℝ)
    (hS : ∀ i j, i < j → j < i + 2 * N → dist (v i) (v j) ∈ S) (hcard : S.card ≤ N)
    {a b b' : ℕ} (hab : a < b) (hb : b < a + 2 * N) (hab' : a < b') (hb' : b' < a + 2 * N)
    (hne : b ≠ b')
    (hmax : ∀ i j, i < j → j < i + 2 * N → dist (v i) (v j) ≤ dist (v a) (v b))
    (hmax' : ∀ i j, i < j → j < i + 2 * N → dist (v i) (v j) ≤ dist (v a) (v b')) :
    ∃ c, ∀ i j, i < j → j < i + 2 * N → dist (v i) (v j) ≤ dist (v c) (v (c + N + 1)) := by
  obtain ⟨h1, h2⟩ := diameter_span hv S hS hcard hab hb hmax
  obtain ⟨h1', h2'⟩ := diameter_span hv S hS hcard hab' hb' hmax'

  have key : ∀ d, a < d → d < a + 2 * N →
      (∀ i j, i < j → j < i + 2 * N → dist (v i) (v j) ≤ dist (v a) (v d)) → d ≠ a + N →
      a + N ≤ d + 1 → d ≤ a + N + 1 →
      ∃ c, ∀ i j, i < j → j < i + 2 * N → dist (v i) (v j) ≤ dist (v c) (v (c + N + 1)) := by
    intro d had hd hm hdN hd1 hd2
    rcases Nat.lt_or_ge (a + N) d with h | h
    · have e : d = a + N + 1 := by omega
      rw [e] at hm
      exact ⟨a, hm⟩
    · refine ⟨d, ?_⟩
      have e : dist (v d) (v (d + N + 1)) = dist (v a) (v d) := by
        have e' : d + N + 1 = a + 2 * N := by omega
        rw [e', hv.per, dist_comm]
      intro i j hij hj
      rw [e]
      exact hm i j hij hj
  by_cases hbN : b = a + N
  · exact key b' hab' hb' hmax' (by omega) h1' h2'
  · exact key b hab hb hmax hbN h1 h2

theorem ccwPolygon_shift {n : ℕ} {v : ℕ → Pt} (hv : CcwPolygon n v) (c : ℕ) :
    CcwPolygon n (fun i => v (c + i)) := by
  constructor
  · intro i
    show v (c + (i + n)) = v (c + i)
    rw [← Nat.add_assoc]
    exact hv.per (c + i)
  · intro i j k hij hjk hk
    exact hv.ccw (c + i) (c + j) (c + k) (by omega) (by omega) (by omega)

theorem isCcwEnum_shift {C : Finset Pt} {v : ℕ → Pt} (hv : IsCcwEnum C v) (h0 : 0 < C.card)
    (c : ℕ) : IsCcwEnum C (fun i => v (c + i)) := by
  refine ⟨ccwPolygon_shift hv.poly c, fun i => hv.mem (c + i), ?_⟩
  intro p hp
  obtain ⟨i, hi, hip⟩ := hv.surj p hp
  refine ⟨(i + C.card - c % C.card) % C.card, Nat.mod_lt _ h0, ?_⟩
  show v (c + (i + C.card - c % C.card) % C.card) = p
  rw [← hv.poly.add_mod c (i + C.card - c % C.card)]
  have hr : c % C.card < C.card := Nat.mod_lt _ h0
  have h' := Nat.mod_add_div c C.card
  rw [Nat.mul_comm C.card (c / C.card)] at h'
  have e : c + (i + C.card - c % C.card) = i + (c / C.card + 1) * C.card := by
    rw [Nat.add_mul, Nat.one_mul]
    omega
  rw [e, hv.poly.per_mul, hip]

theorem exists_enum_long_diameter {C : Finset Pt} {N : ℕ} (hcard2 : C.card = 2 * N)
    (hN : 2 ≤ N) (hD : (C.offDiag.image (fun p => dist p.1 p.2)).card ≤ N)
    {v : ℕ → Pt} (hv : IsCcwEnum C v)
    (hdd : ∃ a ∈ C, ∃ b ∈ C, ∃ b' ∈ C, b ≠ b' ∧
      (∀ x ∈ C, ∀ y ∈ C, dist x y ≤ dist a b) ∧
      (∀ x ∈ C, ∀ y ∈ C, dist x y ≤ dist a b')) :
    ∃ w : ℕ → Pt, IsCcwEnum C w ∧
      ∀ x ∈ C, ∀ y ∈ C, dist x y ≤ dist (w 0) (w (N + 1)) := by
  obtain ⟨p, hp, q, hq, q', hq', hqq, hm, hm'⟩ := hdd
  have h0 : 0 < C.card := by omega
  have hpoly : CcwPolygon (2 * N) v := by
    rw [← hcard2]
    exact hv.poly
  have hne : ∀ i j, i < j → j < i + 2 * N → v i ≠ v j :=
    fun i j hij hj => hpoly.ne (by omega) hij hj
  have hS : ∀ i j, i < j → j < i + 2 * N →
      dist (v i) (v j) ∈ C.offDiag.image (fun p => dist p.1 p.2) := by
    intro i j hij hj
    rw [Finset.mem_image]
    refine ⟨(v i, v j), ?_, rfl⟩
    rw [Finset.mem_offDiag]
    exact ⟨hv.mem i, hv.mem j, hne i j hij hj⟩
  obtain ⟨a, -, rfl⟩ := hv.surj p hp

  have hidx : ∀ r ∈ C, (∀ x ∈ C, ∀ y ∈ C, dist x y ≤ dist (v a) r) →
      ∃ b, a < b ∧ b < a + 2 * N ∧ v b = r := by
    intro r hr hmr
    obtain ⟨k, hk, hkr⟩ := (isCcwEnum_shift hv h0 a).surj r hr
    have hkr' : v (a + k) = r := hkr
    refine ⟨a + k, ?_, by omega, hkr'⟩
    by_contra hcon
    have hk0 : k = 0 := by omega
    rw [hk0, Nat.add_zero] at hkr'
    have h01 := hmr (v 0) (hv.mem 0) (v 1) (hv.mem 1)
    rw [← hkr', dist_self] at h01
    exact hne 0 1 (by omega) (by omega) (dist_le_zero.mp h01)
  obtain ⟨b, hab, hb, rfl⟩ := hidx q hq hm
  obtain ⟨b', hab', hb', rfl⟩ := hidx q' hq' hm'
  have hbb : b ≠ b' := fun h => hqq (by rw [h])
  have key : ∀ d, (∀ x ∈ C, ∀ y ∈ C, dist x y ≤ dist (v a) (v d)) →
      ∀ i j, i < j → j < i + 2 * N → dist (v i) (v j) ≤ dist (v a) (v d) :=
    fun d hd i j _ _ => hd (v i) (hv.mem i) (v j) (hv.mem j)
  obtain ⟨c, hc⟩ := exists_long_diameter hpoly _ hS hD hab hb hab' hb' hbb (key b hm)
    (key b' hm')
  refine ⟨fun i => v (c + i), isCcwEnum_shift hv h0 c, ?_⟩
  intro x hx y hy
  show dist x y ≤ dist (v (c + 0)) (v (c + (N + 1)))
  rw [Nat.add_zero, ← Nat.add_assoc]
  exact le_trans (hm x hx y hy) (hc a b hab hb)

theorem double_diameter_lower {N : ℕ} {v : ℕ → Pt} (hv : CcwPolygon (2 * N) v) (hN : 2 ≤ N)
    (S : Finset ℝ) (hS : ∀ i j, i < j → j < i + 2 * N → dist (v i) (v j) ∈ S)
    (hmax : ∀ i j, i < j → j < i + 2 * N → dist (v i) (v j) ≤ dist (v 0) (v (N + 1))) :
    ∀ x y, x < y → y ≤ N + 1 → ¬(x = 0 ∧ y = N + 1) →
      y ≤ x + rk S (dist (v x) (v y)) + 1 := by
  intro x y hxy hy hne
  exact cap_chord hv hS (a := 0) (b := N + 1) (by omega)
    (fun t h1 h2 => ⟨hmax 0 t h1 (by omega), hmax t (N + 1) h2 (by omega)⟩)
    x y (Nat.zero_le x) hxy hy hne

theorem double_diameter_caps {N : ℕ} {v : ℕ → Pt} (hv : CcwPolygon (2 * N) v) (hN : 2 ≤ N)
    (S : Finset ℝ) (hS : ∀ i j, i < j → j < i + 2 * N → dist (v i) (v j) ∈ S)
    (hcard : S.card ≤ N)
    (hmax : ∀ i j, i < j → j < i + 2 * N → dist (v i) (v j) ≤ dist (v 0) (v (N + 1)))
    (h0 : dist (v 0) (v (N - 1)) < dist (v 0) (v (N + 1)))
    (h2 : dist (v 2) (v (N + 1)) < dist (v 0) (v (N + 1))) :
    (∀ x y, 0 ≤ x → x < y → y ≤ N → ¬(x = 0 ∧ y = N) →
      dist (v x) (v y) < dist (v 0) (v N)) ∧
    (∀ x y, 1 ≤ x → x < y → y ≤ N + 1 → ¬(x = 1 ∧ y = N + 1) →
      dist (v x) (v y) < dist (v 1) (v (N + 1))) := by
  have hmax0 : ∀ i j, i < j → j < i + 2 * N →
      dist (v i) (v j) ≤ dist (v 0) (v (0 + N + 1)) := by
    simp only [Nat.zero_add]
    exact hmax
  obtain ⟨hp1, hp2⟩ := diameter_pair hv hN S hS hcard (a := 0) hmax0
  obtain ⟨-, hpat⟩ := diameter_pair_pattern hv hN S hS hcard (a := 0) hmax0
  simp only [Nat.zero_add] at hp1 hp2

  have hD : rk S (dist (v 0) (v (N + 1))) + 1 = N := by
    have h := hpat 0 N le_rfl (by omega) (by omega) (by omega) (by omega) (by omega)
    rw [hp1] at h
    omega
  have h1N : dist (v 1) (v N) < dist (v 0) (v (N + 1)) := by
    have h := hpat 1 N (by omega) (by omega) (by omega) (by omega) (by omega) (by omega)
    rcases lt_or_eq_of_le (hmax 1 N (by omega) (by omega)) with h' | h'
    · exact h'
    · rw [h'] at h
      omega

  have key : ∀ x y, x < y → y ≤ N + 1 → dist (v 0) (v (N + 1)) ≤ dist (v x) (v y) →
      x + N ≤ y + 1 := by
    intro x y hxy hy hge
    exact (diameter_span hv S hS hcard hxy (by omega)
      (fun i j hij hj => le_trans (hmax i j hij hj) hge)).1
  constructor
  · intro x y _ hxy hy hne
    rw [hp1]
    by_contra hcon
    have hge : dist (v 0) (v (N + 1)) ≤ dist (v x) (v y) := not_lt.mp hcon
    have hsp := key x y hxy (by omega) hge
    have hcases : (x = 0 ∧ y = N - 1) ∨ (x = 1 ∧ y = N) := by omega
    rcases hcases with ⟨ex, ey⟩ | ⟨ex, ey⟩
    · rw [ex, ey] at hge
      exact absurd h0 (not_lt.mpr hge)
    · rw [ex, ey] at hge
      exact absurd h1N (not_lt.mpr hge)
  · intro x y hx hxy hy hne
    rw [hp2]
    by_contra hcon
    have hge : dist (v 0) (v (N + 1)) ≤ dist (v x) (v y) := not_lt.mp hcon
    have hsp := key x y hxy hy hge
    have hcases : (x = 2 ∧ y = N + 1) ∨ (x = 1 ∧ y = N) := by omega
    rcases hcases with ⟨ex, ey⟩ | ⟨ex, ey⟩
    · rw [ex, ey] at hge
      exact absurd h2 (not_lt.mpr hge)
    · rw [ex, ey] at hge
      exact absurd h1N (not_lt.mpr hge)

theorem double_diameter_pattern {N : ℕ} {v : ℕ → Pt} (hv : CcwPolygon (2 * N) v) (hN : 2 ≤ N)
    (S : Finset ℝ) (hS : ∀ i j, i < j → j < i + 2 * N → dist (v i) (v j) ∈ S)
    (hcard : S.card ≤ N)
    (hmax : ∀ i j, i < j → j < i + 2 * N → dist (v i) (v j) ≤ dist (v 0) (v (N + 1)))
    (h0 : dist (v 0) (v (N - 1)) < dist (v 0) (v (N + 1)))
    (h2 : dist (v 2) (v (N + 1)) < dist (v 0) (v (N + 1))) :
    ∀ x y, x < y → y ≤ N + 1 → ¬(x = 0 ∧ y = N + 1) → N ≤ x + y + 1 → x + y ≤ N + 3 →
      rk S (dist (v x) (v y)) + 1 = y - x := by
  obtain ⟨hA, hB⟩ := double_diameter_caps hv hN S hS hcard hmax h0 h2
  have hmax0 : ∀ i j, i < j → j < i + 2 * N →
      dist (v i) (v j) ≤ dist (v 0) (v (0 + N + 1)) := by
    simp only [Nat.zero_add]
    exact hmax
  obtain ⟨-, hpat⟩ := diameter_pair_pattern hv hN S hS hcard (a := 0) hmax0
  have hrkA : rk S (dist (v 0) (v N)) + 1 ≤ N - 0 := by
    have h := rk_lt_card (hS 0 N (by omega) (by omega))
    omega
  have hrkB : rk S (dist (v 1) (v (N + 1))) + 1 ≤ N + 1 - 1 := by
    have h := rk_lt_card (hS 1 (N + 1) (by omega) (by omega))
    omega
  intro x y hxy hy hne h1 h3
  rcases Nat.lt_or_ge (x + y) N with h | h
  ·
    exact cap_zigzag hv hS (a := 0) (b := N) (by omega) hA hrkA x y (Nat.zero_le x) hxy
      (by omega) (by omega) (by omega)
  · rcases Nat.lt_or_ge (N + 2) (x + y) with h' | h'
    ·
      exact cap_zigzag hv hS (a := 1) (b := N + 1) (by omega) hB hrkB x y (by omega) hxy hy
        (by omega) (by omega)
    · exact hpat x y (Nat.zero_le x) hxy (by omega) (by omega) (by omega) (by omega)

theorem double_diameter_nested {N : ℕ} {v : ℕ → Pt} (hv : CcwPolygon (2 * N) v) (hN : 2 ≤ N)
    (S : Finset ℝ) (hS : ∀ i j, i < j → j < i + 2 * N → dist (v i) (v j) ∈ S)
    (hcard : S.card ≤ N)
    (hmax : ∀ i j, i < j → j < i + 2 * N → dist (v i) (v j) ≤ dist (v 0) (v (N + 1)))
    (h0 : dist (v 0) (v (N - 1)) < dist (v 0) (v (N + 1)))
    (h2 : dist (v 2) (v (N + 1)) < dist (v 0) (v (N + 1))) :
    (∀ i, 2 * i < N → ∀ x y, i ≤ x → x < y → y ≤ N - i → ¬(x = i ∧ y = N - i) →
      dist (v x) (v y) < dist (v i) (v (N - i))) ∧
    (∀ i, 2 * i < N → ∀ x y, 1 + i ≤ x → x < y → y ≤ N + 1 - i →
      ¬(x = 1 + i ∧ y = N + 1 - i) →
      dist (v x) (v y) < dist (v (1 + i)) (v (N + 1 - i))) := by
  obtain ⟨hA, hB⟩ := double_diameter_caps hv hN S hS hcard hmax h0 h2
  have hrkA : rk S (dist (v 0) (v N)) + 1 ≤ N - 0 := by
    have h := rk_lt_card (hS 0 N (by omega) (by omega))
    omega
  have hrkB : rk S (dist (v 1) (v (N + 1))) + 1 ≤ N + 1 - 1 := by
    have h := rk_lt_card (hS 1 (N + 1) (by omega) (by omega))
    omega
  constructor
  · intro i hi
    have h := (cap_nested hv hS (a := 0) (b := N) (by omega) hA hrkA i (by omega)).1
    simp only [Nat.zero_add] at h
    exact h
  · intro i hi
    exact (cap_nested hv hS (a := 1) (b := N + 1) (by omega) hB hrkB i (by omega)).1

end E101

namespace E51

open scoped Classical

theorem arc_real_rotation (x y : ℕ → ℝ) {m : ℕ} (hm : 3 ≤ m) {s2 D : ℝ}
    (hS : ∀ i, i + 1 < m → (x (i + 1) - x i) ^ 2 + (y (i + 1) - y i) ^ 2 = s2)
    (hD : ∀ i, i + 2 < m → (x (i + 2) - x i) ^ 2 + (y (i + 2) - y i) ^ 2 = D)
    (hC : ∀ i, i + 2 < m → 0 < (x (i + 1) - x i) * (y (i + 2) - y (i + 1))
      - (y (i + 1) - y i) * (x (i + 2) - x (i + 1))) :
    ∃ p q : ℝ, 0 < q ∧ p ^ 2 + q ^ 2 = 1 ∧ 0 < (x 1 - x 0) ^ 2 + (y 1 - y 0) ^ 2 ∧
      ∀ i, i + 2 < m →
        x (i + 2) - x (i + 1) = p * (x (i + 1) - x i) - q * (y (i + 1) - y i) ∧
        y (i + 2) - y (i + 1) = q * (x (i + 1) - x i) + p * (y (i + 1) - y i) := by
  have hC0 : 0 < (x 1 - x 0) * (y 2 - y 1) - (y 1 - y 0) * (x 2 - x 1) := by
    have h0 := hC 0 (by omega)
    simp only [zero_add] at h0
    exact h0
  have hS0 : (x 1 - x 0) ^ 2 + (y 1 - y 0) ^ 2 = s2 := by
    have h0 := hS 0 (by omega)
    simp only [zero_add] at h0
    exact h0
  have hs2raw : 0 < (x 1 - x 0) ^ 2 + (y 1 - y 0) ^ 2 := by
    by_contra hcon
    have ha : x 1 - x 0 = 0 := by
      have h : (x 1 - x 0) ^ 2 ≤ 0 := by nlinarith [sq_nonneg (y 1 - y 0)]
      exact (pow_eq_zero_iff two_ne_zero).mp (le_antisymm h (sq_nonneg _))
    have hb : y 1 - y 0 = 0 := by
      have h : (y 1 - y 0) ^ 2 ≤ 0 := by nlinarith [sq_nonneg (x 1 - x 0)]
      exact (pow_eq_zero_iff two_ne_zero).mp (le_antisymm h (sq_nonneg _))
    rw [ha, hb] at hC0
    simp at hC0
  obtain ⟨Q, hQdef⟩ : ∃ Q : ℝ, (x 1 - x 0) * (y 2 - y 1) - (y 1 - y 0) * (x 2 - x 1) = Q :=
    ⟨_, rfl⟩
  have hs2 : 0 < s2 := by
    rw [← hS0]
    exact hs2raw
  have hQpos : 0 < Q := by
    rw [← hQdef]
    exact hC0

  have hP : ∀ i, i + 2 < m → (x (i + 1) - x i) * (x (i + 2) - x (i + 1))
      + (y (i + 1) - y i) * (y (i + 2) - y (i + 1)) = (D - 2 * s2) / 2 := by
    intro i hi
    have h1 := hS i (by omega)
    have h2 : (x (i + 2) - x (i + 1)) ^ 2 + (y (i + 2) - y (i + 1)) ^ 2 = s2 :=
      hS (i + 1) (by omega)
    have h3 := hD i hi
    linear_combination (1 / 2 : ℝ) * h3 - (1 / 2 : ℝ) * h1 - (1 / 2 : ℝ) * h2

  have hL : ∀ i, i + 2 < m → ((x (i + 1) - x i) * (y (i + 2) - y (i + 1))
      - (y (i + 1) - y i) * (x (i + 2) - x (i + 1))) ^ 2
      = s2 ^ 2 - ((D - 2 * s2) / 2) ^ 2 := by
    intro i hi
    have h1 := hS i (by omega)
    have h2 : (x (i + 2) - x (i + 1)) ^ 2 + (y (i + 2) - y (i + 1)) ^ 2 = s2 :=
      hS (i + 1) (by omega)
    have h3 := hP i hi
    linear_combination ((x (i + 2) - x (i + 1)) ^ 2 + (y (i + 2) - y (i + 1)) ^ 2) * h1
      + s2 * h2
      - ((x (i + 1) - x i) * (x (i + 2) - x (i + 1))
          + (y (i + 1) - y i) * (y (i + 2) - y (i + 1)) + (D - 2 * s2) / 2) * h3
  have hL0 : Q ^ 2 = s2 ^ 2 - ((D - 2 * s2) / 2) ^ 2 := by
    have h0 := hL 0 (by omega)
    simp only [zero_add] at h0
    rw [hQdef] at h0
    exact h0

  have hQ : ∀ i, i + 2 < m → (x (i + 1) - x i) * (y (i + 2) - y (i + 1))
      - (y (i + 1) - y i) * (x (i + 2) - x (i + 1)) = Q := by
    intro i hi
    have hpos := hC i hi
    have hsq : ((x (i + 1) - x i) * (y (i + 2) - y (i + 1))
        - (y (i + 1) - y i) * (x (i + 2) - x (i + 1))) ^ 2 = Q ^ 2 := by
      rw [hL i hi, hL0]
    have habs := (sq_eq_sq_iff_abs_eq_abs _ _).mp hsq
    rw [abs_of_pos hpos, abs_of_pos hQpos] at habs
    exact habs
  have hne : s2 ≠ 0 := hs2.ne'
  refine ⟨(D - 2 * s2) / 2 / s2, Q / s2, div_pos hQpos hs2, ?_, hs2raw, ?_⟩
  · have h0' : ((D - 2 * s2) / 2) ^ 2 + Q ^ 2 = s2 ^ 2 := by linarith
    rw [div_pow ((D - 2 * s2) / 2) s2, div_pow Q s2, ← add_div, h0',
      div_self (pow_ne_zero 2 hne)]
  · intro i hi
    exact ec_rot_step hs2 (hS i (by omega)) (hP i hi) (hQ i hi)

theorem arc_real_centre (x y : ℕ → ℝ) {m : ℕ} {p q : ℝ} (hq : 0 < q) (hpq : p ^ 2 + q ^ 2 = 1)
    (h01 : 0 < (x 1 - x 0) ^ 2 + (y 1 - y 0) ^ 2)
    (hrot : ∀ i, i + 2 < m →
      x (i + 2) - x (i + 1) = p * (x (i + 1) - x i) - q * (y (i + 1) - y i) ∧
      y (i + 2) - y (i + 1) = q * (x (i + 1) - x i) + p * (y (i + 1) - y i)) :
    ∃ c0 c1 ρ : ℝ, 0 < ρ ∧ (x 0 - c0) ^ 2 + (y 0 - c1) ^ 2 = ρ ^ 2 ∧ ∀ i, i + 1 < m →
      x (i + 1) - c0 = p * (x i - c0) - q * (y i - c1) ∧
      y (i + 1) - c1 = q * (x i - c0) + p * (y i - c1) := by
  have hp1 : p < 1 := by nlinarith [mul_pos hq hq]
  have hΔ : 0 < 2 - 2 * p := by linarith
  have hΔne : 2 - 2 * p ≠ 0 := hΔ.ne'
  obtain ⟨u, hu⟩ : ∃ u : ℝ, u = ((p - 1) * (x 1 - x 0) + q * (y 1 - y 0)) / (2 - 2 * p) :=
    ⟨_, rfl⟩
  obtain ⟨w, hw⟩ : ∃ w : ℝ, w = (-q * (x 1 - x 0) + (p - 1) * (y 1 - y 0)) / (2 - 2 * p) :=
    ⟨_, rfl⟩
  have hu' : u * (2 - 2 * p) = (p - 1) * (x 1 - x 0) + q * (y 1 - y 0) := by
    rw [hu, div_mul_cancel₀ _ hΔne]
  have hw' : w * (2 - 2 * p) = -q * (x 1 - x 0) + (p - 1) * (y 1 - y 0) := by
    rw [hw, div_mul_cancel₀ _ hΔne]
  have hb0 : x 1 - x 0 = (p - 1) * u - q * w := by
    have h : (x 1 - x 0) * (2 - 2 * p) = ((p - 1) * u - q * w) * (2 - 2 * p) := by
      linear_combination (-(p - 1)) * hu' + q * hw' - (x 1 - x 0) * hpq
    exact mul_right_cancel₀ hΔne h
  have hb1 : y 1 - y 0 = q * u + (p - 1) * w := by
    have h : (y 1 - y 0) * (2 - 2 * p) = (q * u + (p - 1) * w) * (2 - 2 * p) := by
      linear_combination (-q) * hu' - (p - 1) * hw' - (y 1 - y 0) * hpq
    exact mul_right_cancel₀ hΔne h
  have hρ2 : 0 < u ^ 2 + w ^ 2 := by
    by_contra hcon
    have hu0 : u = 0 := by
      have h : u ^ 2 ≤ 0 := by nlinarith [sq_nonneg w]
      exact (pow_eq_zero_iff two_ne_zero).mp (le_antisymm h (sq_nonneg _))
    have hw0 : w = 0 := by
      have h : w ^ 2 ≤ 0 := by nlinarith [sq_nonneg u]
      exact (pow_eq_zero_iff two_ne_zero).mp (le_antisymm h (sq_nonneg _))
    have ha : x 1 - x 0 = 0 := by
      rw [hb0, hu0, hw0]
      ring
    have hb : y 1 - y 0 = 0 := by
      rw [hb1, hu0, hw0]
      ring
    rw [ha, hb] at h01
    simp at h01
  refine ⟨x 0 - u, y 0 - w, Real.sqrt (u ^ 2 + w ^ 2), Real.sqrt_pos.mpr hρ2, ?_, ?_⟩
  · rw [Real.sq_sqrt hρ2.le]
    ring
  · intro i
    induction i with
    | zero =>
      intro _
      simp only [zero_add]
      constructor
      · linear_combination hb0
      · linear_combination hb1
    | succ i ih =>
      intro hi
      obtain ⟨ih0, ih1⟩ := ih (by omega)
      obtain ⟨hr0, hr1⟩ := hrot i (by omega)
      have e2 : i + 1 + 1 = i + 2 := rfl
      rw [e2]
      constructor
      · linear_combination hr0 + ih0
      · linear_combination hr1 + ih1

theorem arc_real_angles (x y : ℕ → ℝ) {m : ℕ} {p q c0 c1 ρ : ℝ} (hq : 0 < q)
    (hpq : p ^ 2 + q ^ 2 = 1) (hρ : 0 < ρ) (h0 : (x 0 - c0) ^ 2 + (y 0 - c1) ^ 2 = ρ ^ 2)
    (hrec : ∀ i, i + 1 < m →
      x (i + 1) - c0 = p * (x i - c0) - q * (y i - c1) ∧
      y (i + 1) - c1 = q * (x i - c0) + p * (y i - c1)) :
    ∃ θ φ : ℝ, 0 < φ ∧ φ ≤ Real.pi ∧ ∀ i : ℕ, i < m →
      x i = c0 + ρ * Real.cos (θ + i * φ) ∧ y i = c1 + ρ * Real.sin (θ + i * φ) := by
  have hp : |p| ≤ 1 := (sq_le_one_iff_abs_le_one p).mp (by nlinarith [sq_nonneg q])
  obtain ⟨hp1, hp2⟩ := abs_le.mp hp
  have hcφ : Real.cos (Real.arccos p) = p := Real.cos_arccos hp1 hp2
  have hsφ : Real.sin (Real.arccos p) = q := by
    have e : 1 - p ^ 2 = q ^ 2 := by linarith
    rw [Real.sin_arccos, e, Real.sqrt_sq hq.le]
  have hφpos : 0 < Real.arccos p := by
    rw [Real.arccos_pos]
    nlinarith [mul_pos hq hq]
  have hρne : ρ ≠ 0 := hρ.ne'
  have hunit : ((x 0 - c0) / ρ) ^ 2 + ((y 0 - c1) / ρ) ^ 2 = 1 := by
    rw [div_pow, div_pow, ← add_div, h0, div_self (pow_ne_zero 2 hρne)]
  obtain ⟨θ, hcθ, hsθ⟩ := ec_exists_angle hunit
  refine ⟨θ, Real.arccos p, hφpos, Real.arccos_le_pi p, ?_⟩
  intro i
  induction i with
  | zero =>
    intro _
    simp only [Nat.cast_zero, zero_mul, add_zero]
    rw [hcθ, hsθ, mul_div_cancel₀ _ hρne, mul_div_cancel₀ _ hρne]
    constructor
    · ring
    · ring
  | succ i ih =>
    intro hi
    obtain ⟨ih0, ih1⟩ := ih (by omega)
    obtain ⟨hr0, hr1⟩ := hrec i hi
    have e : θ + ((i + 1 : ℕ) : ℝ) * Real.arccos p
        = (θ + (i : ℝ) * Real.arccos p) + Real.arccos p := by
      push_cast
      ring
    rw [e, Real.cos_add (θ + (i : ℝ) * Real.arccos p) (Real.arccos p),
      Real.sin_add (θ + (i : ℝ) * Real.arccos p) (Real.arccos p), hcφ, hsφ]
    constructor
    · linear_combination hr0 + p * ih0 - q * ih1
    · linear_combination hr1 + q * ih0 + p * ih1

theorem arc_real_lt_pi (x y : ℕ → ℝ) {m : ℕ} {c0 c1 ρ θ φ : ℝ} (hρ : 0 < ρ)
    (hφ0 : 0 < φ) (hφπ : φ ≤ Real.pi)
    (hform : ∀ i : ℕ, i < m →
      x i = c0 + ρ * Real.cos (θ + i * φ) ∧ y i = c1 + ρ * Real.sin (θ + i * φ))
    (hccw : ∀ j, 1 ≤ j → j + 1 < m →
      0 < (x j - x 0) * (y (j + 1) - y 0) - (y j - y 0) * (x (j + 1) - x 0)) :
    ∀ j : ℕ, 1 ≤ j → j < m → 0 < (j : ℝ) * φ / 2 ∧ (j : ℝ) * φ / 2 < Real.pi := by
  have hA0 : 0 < φ / 2 := by linarith
  have hAπ : φ / 2 < Real.pi := by linarith [Real.pi_pos]
  have hsA : 0 < Real.sin (φ / 2) := Real.sin_pos_of_pos_of_lt_pi hA0 hAπ
  have hprod : ∀ j : ℕ, 1 ≤ j → j + 1 < m →
      0 < Real.sin ((j : ℝ) * φ / 2) * Real.sin (φ / 2 + (j : ℝ) * φ / 2) := by
    intro j hj1 hjm
    have hx0 : x 0 = c0 + ρ * Real.cos θ := by
      have h := (hform 0 (by omega)).1
      simp only [Nat.cast_zero, zero_mul, add_zero] at h
      exact h
    have hy0 : y 0 = c1 + ρ * Real.sin θ := by
      have h := (hform 0 (by omega)).2
      simp only [Nat.cast_zero, zero_mul, add_zero] at h
      exact h
    have h := hccw j hj1 hjm
    have hxj : x j = c0 + ρ * Real.cos (θ + 2 * ((j : ℝ) * φ / 2)) := by
      have e : θ + 2 * ((j : ℝ) * φ / 2) = θ + (j : ℝ) * φ := by ring
      rw [e]
      exact (hform j (by omega)).1
    have hyj : y j = c1 + ρ * Real.sin (θ + 2 * ((j : ℝ) * φ / 2)) := by
      have e : θ + 2 * ((j : ℝ) * φ / 2) = θ + (j : ℝ) * φ := by ring
      rw [e]
      exact (hform j (by omega)).2
    have hxj1 : x (j + 1) = c0 + ρ * Real.cos (θ + 2 * (φ / 2 + (j : ℝ) * φ / 2)) := by
      have e : θ + 2 * (φ / 2 + (j : ℝ) * φ / 2) = θ + ((j + 1 : ℕ) : ℝ) * φ := by
        push_cast
        ring
      rw [e]
      exact (hform (j + 1) hjm).1
    have hyj1 : y (j + 1) = c1 + ρ * Real.sin (θ + 2 * (φ / 2 + (j : ℝ) * φ / 2)) := by
      have e : θ + 2 * (φ / 2 + (j : ℝ) * φ / 2) = θ + ((j + 1 : ℕ) : ℝ) * φ := by
        push_cast
        ring
      rw [e]
      exact (hform (j + 1) hjm).2
    rw [hxj, hyj, hxj1, hyj1, hx0, hy0, ec_cross_formula] at h
    by_contra hneg
    have hnn := mul_nonneg (mul_pos (pow_pos hρ 2) hsA).le (neg_nonneg.mpr (not_lt.mp hneg))
    linarith
  intro j hj1
  induction j, hj1 using Nat.le_induction with
  | base =>
    intro _
    simp only [Nat.cast_one, one_mul]
    exact ⟨hA0, hAπ⟩
  | succ j hj ih =>
    intro hjm
    obtain ⟨ih0, ihπ⟩ := ih (by omega)
    have hp := hprod j hj hjm
    have hsj : 0 < Real.sin ((j : ℝ) * φ / 2) := Real.sin_pos_of_pos_of_lt_pi ih0 ihπ
    have hsj1 : 0 < Real.sin (φ / 2 + (j : ℝ) * φ / 2) := by
      by_contra hneg
      have hnn := mul_nonneg hsj.le (neg_nonneg.mpr (not_lt.mp hneg))
      linarith
    have e : ((j + 1 : ℕ) : ℝ) * φ / 2 = φ / 2 + (j : ℝ) * φ / 2 := by
      push_cast
      ring
    rw [e]
    refine ⟨by linarith, ?_⟩
    by_contra hlt
    have hge : Real.pi ≤ φ / 2 + (j : ℝ) * φ / 2 := not_lt.mp hlt
    have h1 : 0 ≤ Real.sin (φ / 2 + (j : ℝ) * φ / 2 - Real.pi) :=
      Real.sin_nonneg_of_nonneg_of_le_pi (by linarith) (by linarith)
    rw [Real.sin_sub_pi] at h1
    linarith

theorem arc_chord_sq (c0 c1 ρ α δ : ℝ) :
    (c0 + ρ * Real.cos (α + δ) - (c0 + ρ * Real.cos α)) ^ 2
        + (c1 + ρ * Real.sin (α + δ) - (c1 + ρ * Real.sin α)) ^ 2
      = ρ ^ 2 * (2 - 2 * Real.cos δ) := by
  rw [Real.cos_add, Real.sin_add]
  linear_combination (ρ ^ 2 * ((Real.cos δ - 1) ^ 2 + Real.sin δ ^ 2)) * Real.sin_sq_add_cos_sq α
    + ρ ^ 2 * Real.sin_sq_add_cos_sq δ

theorem arc_angle_sum {α β : ℝ} (hα0 : 0 < α) (hαπ : α < Real.pi) (hβ0 : 0 < β)
    (hβπ : β < Real.pi) (hne : α ≠ β) (h : Real.cos (2 * α) = Real.cos (2 * β)) :
    α + β = Real.pi := by
  have h2 : Real.cos α ^ 2 = Real.cos β ^ 2 := by
    rw [Real.cos_two_mul, Real.cos_two_mul] at h
    linarith
  rcases sq_eq_sq_iff_eq_or_eq_neg.mp h2 with h3 | h3
  · exact absurd (Real.injOn_cos ⟨hα0.le, hαπ.le⟩ ⟨hβ0.le, hβπ.le⟩ h3) hne
  · have h4 : Real.cos α = Real.cos (Real.pi - β) := by
      rw [Real.cos_pi_sub]
      exact h3
    have h5 : α = Real.pi - β :=
      Real.injOn_cos ⟨hα0.le, hαπ.le⟩ ⟨by linarith, by linarith⟩ h4
    linarith

theorem arc_real_close_ne (x y : ℕ → ℝ) {m : ℕ} {c0 c1 ρ θ φ : ℝ} (hρ : 0 < ρ) (hφ0 : 0 < φ)
    (hform : ∀ i : ℕ, i < m →
      x i = c0 + ρ * Real.cos (θ + i * φ) ∧ y i = c1 + ρ * Real.sin (θ + i * φ))
    (hlt : ∀ j : ℕ, 1 ≤ j → j < m → 0 < (j : ℝ) * φ / 2 ∧ (j : ℝ) * φ / 2 < Real.pi)
    {i j i' j' : ℕ} (hij : i < j) (hj : j < m) (hij' : i' < j') (hj' : j' < m)
    (hne : j - i ≠ j' - i')
    (hd : (x j - x i) ^ 2 + (y j - y i) ^ 2 = (x j' - x i') ^ 2 + (y j' - y i') ^ 2) :
    (((j - i : ℕ) : ℝ) + ((j' - i' : ℕ) : ℝ)) * φ = 2 * Real.pi := by
  have hchord : ∀ u w : ℕ, u < w → w < m →
      (x w - x u) ^ 2 + (y w - y u) ^ 2
        = ρ ^ 2 * (2 - 2 * Real.cos (((w - u : ℕ) : ℝ) * φ)) := by
    intro u w huw hw
    have e : θ + (w : ℝ) * φ = θ + (u : ℝ) * φ + ((w - u : ℕ) : ℝ) * φ := by
      rw [Nat.cast_sub huw.le]
      ring
    rw [(hform w hw).1, (hform w hw).2, (hform u (by omega)).1, (hform u (by omega)).2, e]
    exact arc_chord_sq c0 c1 ρ (θ + (u : ℝ) * φ) (((w - u : ℕ) : ℝ) * φ)
  have hcos : Real.cos (((j - i : ℕ) : ℝ) * φ) = Real.cos (((j' - i' : ℕ) : ℝ) * φ) := by
    have h := (hchord i j hij hj).symm.trans (hd.trans (hchord i' j' hij' hj'))
    have h' := mul_left_cancel₀ (pow_ne_zero 2 hρ.ne') h
    linarith
  obtain ⟨hk0, hkπ⟩ := hlt (j - i) (by omega) (by omega)
  obtain ⟨hk0', hkπ'⟩ := hlt (j' - i') (by omega) (by omega)
  have hne' : ((j - i : ℕ) : ℝ) * φ / 2 ≠ ((j' - i' : ℕ) : ℝ) * φ / 2 := by
    intro h
    have h3 : ((j - i : ℕ) : ℝ) * φ = ((j' - i' : ℕ) : ℝ) * φ := by linarith
    have h4 : j - i = j' - i' := Nat.cast_injective (mul_right_cancel₀ hφ0.ne' h3)
    exact hne h4
  have hcos2 : Real.cos (2 * (((j - i : ℕ) : ℝ) * φ / 2))
      = Real.cos (2 * (((j' - i' : ℕ) : ℝ) * φ / 2)) := by
    have e1 : 2 * (((j - i : ℕ) : ℝ) * φ / 2) = ((j - i : ℕ) : ℝ) * φ := by ring
    have e2 : 2 * (((j' - i' : ℕ) : ℝ) * φ / 2) = ((j' - i' : ℕ) : ℝ) * φ := by ring
    rw [e1, e2]
    exact hcos
  have hsumA := arc_angle_sum hk0 hkπ hk0' hkπ' hne' hcos2
  linear_combination 2 * hsumA

theorem arc_window {n : ℕ} {v : ℕ → Pt} (hv : CcwPolygon n v) {m : ℕ} (hm : 3 ≤ m)
    (hmn : m ≤ n) (a : ℕ) (s t : ℝ)
    (h1 : ∀ i, a ≤ i → i + 1 < a + m → dist (v i) (v (i + 1)) = s)
    (h2 : ∀ i, a ≤ i → i + 2 < a + m → dist (v i) (v (i + 2)) = t) :
    ∃ c : Pt, ∃ ρ θ φ : ℝ, 0 < ρ ∧ 0 < φ ∧ (∀ i : ℕ, i < m → (i : ℝ) * φ < 2 * Real.pi) ∧
      ∀ i : ℕ, i < m →
        v (a + i) 0 = c 0 + ρ * Real.cos (θ + i * φ) ∧
        v (a + i) 1 = c 1 + ρ * Real.sin (θ + i * φ) := by
  have hS : ∀ i, i + 1 < m → (v (a + (i + 1)) 0 - v (a + i) 0) ^ 2
      + (v (a + (i + 1)) 1 - v (a + i) 1) ^ 2 = s ^ 2 := by
    intro i hi
    have h := h1 (a + i) (by omega) (by omega)
    rw [Nat.add_assoc] at h
    have h' := congrArg (fun r => r ^ 2) h
    simp only [ec_dist_sq] at h'
    linear_combination h'
  have hD : ∀ i, i + 2 < m → (v (a + (i + 2)) 0 - v (a + i) 0) ^ 2
      + (v (a + (i + 2)) 1 - v (a + i) 1) ^ 2 = t ^ 2 := by
    intro i hi
    have h := h2 (a + i) (by omega) (by omega)
    rw [Nat.add_assoc] at h
    have h' := congrArg (fun r => r ^ 2) h
    simp only [ec_dist_sq] at h'
    linear_combination h'
  have hC : ∀ i, i + 2 < m → 0 < (v (a + (i + 1)) 0 - v (a + i) 0)
        * (v (a + (i + 2)) 1 - v (a + (i + 1)) 1)
      - (v (a + (i + 1)) 1 - v (a + i) 1) * (v (a + (i + 2)) 0 - v (a + (i + 1)) 0) := by
    intro i hi
    have h := hv.ccw (a + i) (a + i + 1) (a + i + 2) (by omega) (by omega) (by omega)
    simp only [cross2, PiLp.sub_apply, Nat.add_assoc] at h
    linarith
  obtain ⟨p, q, hq, hpq, h01, hrot⟩ :=
    arc_real_rotation (fun i => v (a + i) 0) (fun i => v (a + i) 1) hm hS hD hC
  obtain ⟨c0, c1, ρ, hρ, h0, hrec⟩ :=
    arc_real_centre (fun i => v (a + i) 0) (fun i => v (a + i) 1) hq hpq h01 hrot
  obtain ⟨θ, φ, hφ0, hφπ, hform⟩ :=
    arc_real_angles (fun i => v (a + i) 0) (fun i => v (a + i) 1) hq hpq hρ h0 hrec
  have hccw : ∀ j, 1 ≤ j → j + 1 < m →
      0 < (v (a + j) 0 - v (a + 0) 0) * (v (a + (j + 1)) 1 - v (a + 0) 1)
        - (v (a + j) 1 - v (a + 0) 1) * (v (a + (j + 1)) 0 - v (a + 0) 0) := by
    intro j hj1 hjm
    have h := hv.ccw a (a + j) (a + j + 1) (by omega) (by omega) (by omega)
    simp only [cross2, PiLp.sub_apply, Nat.add_assoc] at h
    exact h
  have hlt := arc_real_lt_pi (fun i => v (a + i) 0) (fun i => v (a + i) 1) hρ hφ0 hφπ hform hccw
  refine ⟨WithLp.toLp 2 ![c0, c1], ρ, θ, φ, hρ, hφ0, ?_, ?_⟩
  · intro i hi
    rcases Nat.eq_zero_or_pos i with hi0 | hipos
    · rw [hi0, Nat.cast_zero, zero_mul]
      exact mul_pos two_pos Real.pi_pos
    · have h := (hlt i hipos hi).2
      linarith
  · intro i hi
    have hc0 : (WithLp.toLp 2 ![c0, c1] : Pt) 0 = c0 := rfl
    have hc1 : (WithLp.toLp 2 ![c0, c1] : Pt) 1 = c1 := rfl
    rw [hc0, hc1]
    exact hform i hi

theorem arc_window_regular {n : ℕ} {v : ℕ → Pt} (hv : CcwPolygon n v) {m : ℕ} (hm : 3 ≤ m)
    (hmn : m ≤ n) (a : ℕ) (s t : ℝ)
    (h1 : ∀ i, a ≤ i → i + 1 < a + m → dist (v i) (v (i + 1)) = s)
    (h2 : ∀ i, a ≤ i → i + 2 < a + m → dist (v i) (v (i + 2)) = t)
    {i j i' j' : ℕ} (hai : a ≤ i) (hij : i < j) (hj : j < a + m) (hai' : a ≤ i')
    (hij' : i' < j') (hj' : j' < a + m) (hne : j - i ≠ j' - i')
    (hd : dist (v i) (v j) = dist (v i') (v j')) :
    ∃ c : Pt, ∃ ρ θ : ℝ, 0 < ρ ∧ ∀ l : ℕ, l < m →
      v (a + l) 0 = c 0 + ρ * Real.cos (θ + 2 * Real.pi * l / ((j - i) + (j' - i') : ℕ)) ∧
      v (a + l) 1 = c 1 + ρ * Real.sin (θ + 2 * Real.pi * l / ((j - i) + (j' - i') : ℕ)) := by
  obtain ⟨c, ρ, θ, φ, hρ, hφ0, hbound, hform⟩ := arc_window hv hm hmn a s t h1 h2
  have hlt : ∀ l : ℕ, 1 ≤ l → l < m → 0 < (l : ℝ) * φ / 2 ∧ (l : ℝ) * φ / 2 < Real.pi := by
    intro l hl1 hlm
    have h := hbound l hlm
    have hl : (0 : ℝ) < (l : ℝ) := Nat.cast_pos.mpr hl1
    have hpos := mul_pos hl hφ0
    exact ⟨by linarith, by linarith⟩
  obtain ⟨I, rfl⟩ := Nat.exists_eq_add_of_le hai
  obtain ⟨J, rfl⟩ := Nat.exists_eq_add_of_le (show a ≤ j by omega)
  obtain ⟨I', rfl⟩ := Nat.exists_eq_add_of_le hai'
  obtain ⟨J', rfl⟩ := Nat.exists_eq_add_of_le (show a ≤ j' by omega)
  have hd2 : (v (a + J) 0 - v (a + I) 0) ^ 2 + (v (a + J) 1 - v (a + I) 1) ^ 2
      = (v (a + J') 0 - v (a + I') 0) ^ 2 + (v (a + J') 1 - v (a + I') 1) ^ 2 := by
    have h' := congrArg (fun r => r ^ 2) hd
    simp only [ec_dist_sq] at h'
    linear_combination h'
  have hcl := arc_real_close_ne (fun i => v (a + i) 0) (fun i => v (a + i) 1) hρ hφ0 hform hlt
    (show I < J by omega) (show J < m by omega) (show I' < J' by omega)
    (show J' < m by omega) (by omega) hd2
  rw [Nat.add_sub_add_left, Nat.add_sub_add_left]
  have hK : ((J - I + (J' - I') : ℕ) : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  have hφ : φ = 2 * Real.pi / ((J - I + (J' - I') : ℕ) : ℝ) := by
    rw [eq_div_iff hK, Nat.cast_add]
    linear_combination hcl
  refine ⟨c, ρ, θ, hρ, ?_⟩
  intro l hl
  have e : θ + 2 * Real.pi * (l : ℝ) / ((J - I + (J' - I') : ℕ) : ℝ) = θ + (l : ℝ) * φ := by
    rw [hφ]
    ring
  rw [e]
  exact hform l hl

theorem arc_window_surj {n : ℕ} {v : ℕ → Pt} (hv : CcwPolygon n v) (hn : 0 < n) (a i : ℕ) :
    ∃ j, j < n ∧ v (a + j) = v i := by
  refine ⟨(i + a * (n - 1)) % n, Nat.mod_lt _ hn, ?_⟩
  rw [← hv.add_mod a (i + a * (n - 1))]
  have e : a + (i + a * (n - 1)) = i + a * n := by
    obtain ⟨k, rfl⟩ : ∃ k, n = k + 1 := ⟨n - 1, by omega⟩
    simp only [Nat.add_sub_cancel]
    ring
  rw [e]
  exact hv.per_mul i a

theorem arc_circle {n : ℕ} {v : ℕ → Pt} (heven : Even n) (h4 : 4 ≤ n) (hv : CcwPolygon n v)
    (a : ℕ) (s t : ℝ)
    (h1 : ∀ i, a ≤ i → i + 1 < a + n → dist (v i) (v (i + 1)) = s)
    (h2 : ∀ i, a ≤ i → i + 2 < a + n → dist (v i) (v (i + 2)) = t)
    (hclose : ∃ i j i' j', a ≤ i ∧ i < j ∧ j < a + n ∧ a ≤ i' ∧ i' < j' ∧ j' < a + n ∧
      (j - i) + (j' - i') = n + 1 ∧ dist (v i) (v j) = dist (v i') (v j')) :
    ∃ c : Pt, ∃ ρ θ : ℝ, 0 < ρ ∧ ∀ i : ℕ, i < n →
      v (a + i) 0 = c 0 + ρ * Real.cos (θ + 2 * Real.pi * i / (n + 1 : ℕ)) ∧
      v (a + i) 1 = c 1 + ρ * Real.sin (θ + 2 * Real.pi * i / (n + 1 : ℕ)) := by
  obtain ⟨i, j, i', j', hai, hij, hj, hai', hij', hj', hsum, hd⟩ := hclose
  have hne : j - i ≠ j' - i' := by
    obtain ⟨r, hr⟩ := heven
    omega
  obtain ⟨c, ρ, θ, hρ, h⟩ := arc_window_regular hv (by omega : 3 ≤ n) (le_refl n) a s t h1 h2
    hai hij hj hai' hij' hj' hne hd
  rw [hsum] at h
  exact ⟨c, ρ, θ, hρ, h⟩

theorem arc_isRegular {C : Finset Pt} {v : ℕ → Pt} (heven : Even C.card) (h4 : 4 ≤ C.card)
    (hv : IsCcwEnum C v) (a : ℕ) (s t : ℝ)
    (h1 : ∀ i, a ≤ i → i + 1 < a + C.card → dist (v i) (v (i + 1)) = s)
    (h2 : ∀ i, a ≤ i → i + 2 < a + C.card → dist (v i) (v (i + 2)) = t)
    (hclose : ∃ i j i' j', a ≤ i ∧ i < j ∧ j < a + C.card ∧ a ≤ i' ∧ i' < j' ∧ j' < a + C.card ∧
      (j - i) + (j' - i') = C.card + 1 ∧ dist (v i) (v j) = dist (v i') (v j')) :
    IsRegularArc (C.card + 1) C.card C := by
  obtain ⟨c, ρ, θ, hρ, h⟩ := arc_circle heven h4 hv.poly a s t h1 h2 hclose
  refine ⟨c, ρ, θ, hρ, fun p => ⟨fun hp => ?_, fun hp => ?_⟩⟩
  · obtain ⟨i, _, rfl⟩ := hv.surj p hp
    obtain ⟨j, hj, hji⟩ := arc_window_surj hv.poly (by omega) a i
    rw [← hji]
    exact ⟨j, hj, (h j hj).1, (h j hj).2⟩
  · obtain ⟨j, hj, h0, h1'⟩ := hp
    have e : p = v (a + j) := pt_ext (by rw [h0, (h j hj).1]) (by rw [h1', (h j hj).2])
    rw [e]
    exact hv.mem (a + j)

theorem arc_polar_dist_centre {p c : Pt} {ρ α : ℝ} (hρ : 0 ≤ ρ)
    (hp0 : p 0 = c 0 + ρ * Real.cos α) (hp1 : p 1 = c 1 + ρ * Real.sin α) :
    dist c p = ρ := by
  have hsq : dist c p ^ 2 = ρ ^ 2 := by
    rw [ec_dist_sq, hp0, hp1]
    linear_combination ρ ^ 2 * Real.sin_sq_add_cos_sq α
  have habs := (sq_eq_sq_iff_abs_eq_abs _ _).mp hsq
  rw [abs_of_nonneg dist_nonneg, abs_of_nonneg hρ] at habs
  exact habs

theorem arc_sq_of_dist_eq {y z w : Pt} (h : dist y z = dist y w) :
    (y 0 - z 0) ^ 2 + (y 1 - z 1) ^ 2 = (y 0 - w 0) ^ 2 + (y 1 - w 1) ^ 2 := by
  rw [← ec_dist_sq, ← ec_dist_sq, h]

theorem arc_circumcentre_unique {p q u c x : Pt} (hne : cross2 (q - p) (u - p) ≠ 0)
    (hc1 : dist c p = dist c q) (hc2 : dist c p = dist c u)
    (hx1 : dist x p = dist x q) (hx2 : dist x p = dist x u) : x = c := by
  have e1 := arc_sq_of_dist_eq hc1
  have e2 := arc_sq_of_dist_eq hc2
  have e3 := arc_sq_of_dist_eq hx1
  have e4 := arc_sq_of_dist_eq hx2
  have hdet : (q 0 - p 0) * (u 1 - p 1) - (q 1 - p 1) * (u 0 - p 0) ≠ 0 := by
    have h := hne
    simp only [cross2, PiLp.sub_apply] at h
    exact h

  have o1 : (x 0 - c 0) * (q 0 - p 0) + (x 1 - c 1) * (q 1 - p 1) = 0 := by
    linear_combination (1 / 2 : ℝ) * e3 - (1 / 2 : ℝ) * e1
  have o2 : (x 0 - c 0) * (u 0 - p 0) + (x 1 - c 1) * (u 1 - p 1) = 0 := by
    linear_combination (1 / 2 : ℝ) * e4 - (1 / 2 : ℝ) * e2
  have z0 : (x 0 - c 0) * ((q 0 - p 0) * (u 1 - p 1) - (q 1 - p 1) * (u 0 - p 0)) = 0 := by
    linear_combination (u 1 - p 1) * o1 - (q 1 - p 1) * o2
  have z1 : (x 1 - c 1) * ((q 0 - p 0) * (u 1 - p 1) - (q 1 - p 1) * (u 0 - p 0)) = 0 := by
    linear_combination (q 0 - p 0) * o2 - (u 0 - p 0) * o1
  have h0 : x 0 - c 0 = 0 := (mul_eq_zero.mp z0).resolve_right hdet
  have h1 : x 1 - c 1 = 0 := (mul_eq_zero.mp z1).resolve_right hdet
  exact pt_ext (by linarith) (by linarith)

theorem arc_centre_unique {n : ℕ} {v : ℕ → Pt} (hv : CcwPolygon n v) {p q u : ℕ} (hpq : p < q)
    (hqu : q < u) (hup : u < p + n) {c x : Pt}
    (hc1 : dist c (v p) = dist c (v q)) (hc2 : dist c (v p) = dist c (v u))
    (hx1 : dist x (v p) = dist x (v q)) (hx2 : dist x (v p) = dist x (v u)) : x = c :=
  arc_circumcentre_unique (hv.ccw p q u hpq hqu hup).ne' hc1 hc2 hx1 hx2

theorem arc_polar_centre {n : ℕ} {v : ℕ → Pt} (hv : CcwPolygon n v) {m a : ℕ} (hmn : m ≤ n)
    {c : Pt} {ρ θ φ : ℝ} (hρ : 0 < ρ)
    (hform : ∀ i : ℕ, i < m →
      v (a + i) 0 = c 0 + ρ * Real.cos (θ + i * φ) ∧
      v (a + i) 1 = c 1 + ρ * Real.sin (θ + i * φ))
    {p q u : ℕ} (hap : a ≤ p) (hpq : p < q) (hqu : q < u) (hu : u < a + m) {x : Pt}
    (hx1 : dist x (v p) = dist x (v q)) (hx2 : dist x (v p) = dist x (v u)) : x = c := by
  have hcen : ∀ i, a ≤ i → i < a + m → dist c (v i) = ρ := by
    intro i hai hi
    obtain ⟨I, rfl⟩ := Nat.exists_eq_add_of_le hai
    exact arc_polar_dist_centre hρ.le (hform I (by omega)).1 (hform I (by omega)).2
  have hcp := hcen p hap (by omega)
  have hcq := hcen q (by omega) (by omega)
  have hcu := hcen u (by omega) hu
  exact arc_centre_unique hv hpq hqu (by omega) (hcp.trans hcq.symm) (hcp.trans hcu.symm)
    hx1 hx2

theorem arc_window_equidistant {n : ℕ} {v : ℕ → Pt} (hv : CcwPolygon n v) {m : ℕ} (hm : 3 ≤ m)
    (hmn : m ≤ n) (a : ℕ) (s t : ℝ)
    (h1 : ∀ i, a ≤ i → i + 1 < a + m → dist (v i) (v (i + 1)) = s)
    (h2 : ∀ i, a ≤ i → i + 2 < a + m → dist (v i) (v (i + 2)) = t)
    {p q u : ℕ} (hap : a ≤ p) (hpq : p < q) (hqu : q < u) (hu : u < a + m) {x : Pt}
    (hx1 : dist x (v p) = dist x (v q)) (hx2 : dist x (v p) = dist x (v u)) :
    ∀ i, a ≤ i → i < a + m → dist x (v i) = dist x (v p) := by
  obtain ⟨c, ρ, θ, φ, hρ, hφ0, hbound, hform⟩ := arc_window hv hm hmn a s t h1 h2
  have hxc : x = c := arc_polar_centre hv hmn hρ hform hap hpq hqu hu hx1 hx2
  have hcen : ∀ i, a ≤ i → i < a + m → dist c (v i) = ρ := by
    intro i hai hi
    obtain ⟨I, rfl⟩ := Nat.exists_eq_add_of_le hai
    exact arc_polar_dist_centre hρ.le (hform I (by omega)).1 (hform I (by omega)).2
  intro i hai hi
  rw [hxc, hcen i hai hi, hcen p hap (by omega)]

end E51

namespace E101

open E51 E71

open scoped Classical

def M : Prop :=
  ∀ (N : ℕ) (v : ℕ → EuclideanSpace ℝ (Fin 2)), 4 ≤ N →
    (∀ i, v (i + 2 * N) = v i) →
    (∀ i j k, i < j → j < k → k < i + 2 * N →
      0 < (v j - v i) 0 * (v k - v i) 1 - (v j - v i) 1 * (v k - v i) 0) →
    ∀ S : Finset ℝ, (∀ i j, i < j → j < i + 2 * N → dist (v i) (v j) ∈ S) → S.card ≤ N →
    (∀ i j, dist (v i) (v j) ≤ dist (v 0) (v (N + 1))) →
    ∃ g : ℕ, ∃ s t : ℝ, N + 2 ≤ g ∧ g ≤ 2 * N ∧
      (∀ i, g ≤ i → i + 1 < g + 2 * N → dist (v i) (v (i + 1)) = s) ∧
      (∀ i, g ≤ i → i + 2 < g + 2 * N → dist (v i) (v (i + 2)) = t)

theorem M_of_three_parts
    (no_triple : ∀ (N : ℕ) (v : ℕ → Pt), CcwPolygon (2 * N) v → 4 ≤ N → ∀ S : Finset ℝ,
      (∀ i j, i < j → j < i + 2 * N → dist (v i) (v j) ∈ S) → S.card ≤ N →
      (∀ i j, dist (v i) (v j) ≤ dist (v 0) (v (N + 1))) →
      dist (v 2) (v (N + 1)) < dist (v 0) (v (N + 1)) ∧
      dist (v 0) (v (N - 1)) < dist (v 0) (v (N + 1)))
    (cap_run : ∀ (N : ℕ) (v : ℕ → Pt), CcwPolygon (2 * N) v → 4 ≤ N → ∀ S : Finset ℝ,
      (∀ i j, i < j → j < i + 2 * N → dist (v i) (v j) ∈ S) → S.card ≤ N →
      (∀ i j, dist (v i) (v j) ≤ dist (v 0) (v (N + 1))) →
      dist (v 2) (v (N + 1)) < dist (v 0) (v (N + 1)) →
      dist (v 0) (v (N - 1)) < dist (v 0) (v (N + 1)) →
      (∀ i, i ≤ N → dist (v i) (v (i + 1)) = dist (v 0) (v 1)) ∧
      (∀ i, i + 1 ≤ N → dist (v i) (v (i + 2)) = dist (v 0) (v 2)))
    (far_vertices : ∀ (N : ℕ) (v : ℕ → Pt), CcwPolygon (2 * N) v → 4 ≤ N → ∀ S : Finset ℝ,
      (∀ i j, i < j → j < i + 2 * N → dist (v i) (v j) ∈ S) → S.card ≤ N →
      (∀ i j, dist (v i) (v j) ≤ dist (v 0) (v (N + 1))) →
      (∀ i, i ≤ N → dist (v i) (v (i + 1)) = dist (v 0) (v 1)) →
      (∀ i, i + 1 ≤ N → dist (v i) (v (i + 2)) = dist (v 0) (v 2)) →
      ∃ g : ℕ, ∃ s t : ℝ, N + 2 ≤ g ∧ g ≤ 2 * N ∧
        (∀ i, g ≤ i → i + 1 < g + 2 * N → dist (v i) (v (i + 1)) = s) ∧
        (∀ i, g ≤ i → i + 2 < g + 2 * N → dist (v i) (v (i + 2)) = t)) : M := by
  intro N v hN hper hccw S hS hcard hmax
  have hv : CcwPolygon (2 * N) v := ⟨hper, hccw⟩
  obtain ⟨h2, h0⟩ := no_triple N v hv hN S hS hcard hmax
  obtain ⟨hs, ht⟩ := cap_run N v hv hN S hS hcard hmax h2 h0
  exact far_vertices N v hv hN S hS hcard hmax hs ht

theorem evenII_bridge :
    ∀ C : Finset (EuclideanSpace ℝ (Fin 2)),
      (∀ c ∈ C, c ∉ convexHull ℝ (↑(C.erase c) : Set (EuclideanSpace ℝ (Fin 2)))) →
      Even C.card → 8 ≤ C.card →
      (C.offDiag.image (fun p => dist p.1 p.2)).card = C.card / 2 →
      (∃ a ∈ C, ∃ b ∈ C, ∃ b' ∈ C, b ≠ b' ∧
        (∀ x ∈ C, ∀ y ∈ C, dist x y ≤ dist a b) ∧
        (∀ x ∈ C, ∀ y ∈ C, dist x y ≤ dist a b')) →
      ∃ (N : ℕ) (v : ℕ → EuclideanSpace ℝ (Fin 2)), 4 ≤ N ∧
        (∀ i, v (i + 2 * N) = v i) ∧
        (∀ i j k, i < j → j < k → k < i + 2 * N →
          0 < (v j - v i) 0 * (v k - v i) 1 - (v j - v i) 1 * (v k - v i) 0) ∧
        (∃ S : Finset ℝ, (∀ i j, i < j → j < i + 2 * N → dist (v i) (v j) ∈ S) ∧ S.card ≤ N) ∧
        (∀ i j, dist (v i) (v j) ≤ dist (v 0) (v (N + 1))) ∧
        ((∃ g : ℕ, ∃ s t : ℝ, N + 2 ≤ g ∧ g ≤ 2 * N ∧
            (∀ i, g ≤ i → i + 1 < g + 2 * N → dist (v i) (v (i + 1)) = s) ∧
            (∀ i, g ≤ i → i + 2 < g + 2 * N → dist (v i) (v (i + 2)) = t)) →
          ∃ c : EuclideanSpace ℝ (Fin 2), ∃ ρ θ : ℝ, 0 < ρ ∧
            ∀ p : EuclideanSpace ℝ (Fin 2), p ∈ C ↔ ∃ j, j < C.card ∧
              p 0 = c 0 + ρ * Real.cos (θ + 2 * Real.pi * j / (C.card + 1 : ℕ)) ∧
              p 1 = c 1 + ρ * Real.sin (θ + 2 * Real.pi * j / (C.card + 1 : ℕ))) := by
  intro C hconv heven h8 hD hdd
  obtain ⟨N, hN⟩ := heven
  have hcard2 : C.card = 2 * N := by omega
  have hcard : (C.offDiag.image (fun p => dist p.1 p.2)).card ≤ N := by
    rw [hD, hcard2]
    omega
  obtain ⟨u, hu⟩ := exists_ccw_enum C hconv (by omega)
  obtain ⟨w, hw, hmax⟩ := exists_enum_long_diameter hcard2 (by omega) hcard hu hdd
  have hpoly : CcwPolygon (2 * N) w := by
    rw [← hcard2]
    exact hw.poly
  have hS : ∀ i j, i < j → j < i + 2 * N →
      dist (w i) (w j) ∈ C.offDiag.image (fun p => dist p.1 p.2) := by
    intro i j hij hj
    rw [Finset.mem_image]
    refine ⟨(w i, w j), ?_, rfl⟩
    rw [Finset.mem_offDiag]
    exact ⟨hw.mem i, hw.mem j, hpoly.ne (by omega) hij hj⟩
  have hmaxw : ∀ i j, dist (w i) (w j) ≤ dist (w 0) (w (N + 1)) :=
    fun i j => hmax (w i) (hw.mem i) (w j) (hw.mem j)
  refine ⟨N, w, by omega, hpoly.per, hpoly.ccw, ⟨_, hS, hcard⟩, hmaxw, ?_⟩
  rintro ⟨g, s, t, hg1, hg2, h1, h2⟩
  have hpair := diameter_pair hpoly (by omega) _ hS hcard (a := 0)
    (fun i j _ _ => by
      simp only [Nat.zero_add]
      exact hmaxw i j)
  simp only [Nat.zero_add] at hpair
  refine arc_isRegular ⟨N, hN⟩ (by omega) hw g s t ?_ ?_ ?_
  · intro i hi hi'
    exact h1 i hi (by omega)
  · intro i hi hi'
    exact h2 i hi (by omega)
  · refine ⟨0 + 2 * N, N + 2 * N, 0 + 2 * N, N + 1 + 2 * N, by omega, by omega, by omega,
      by omega, by omega, by omega, by omega, ?_⟩
    rw [hpoly.per 0, hpoly.per N, hpoly.per (N + 1)]
    exact hpair.1

theorem evenII_of_M (hM : M) :
    ∀ C : Finset (EuclideanSpace ℝ (Fin 2)),
      (∀ c ∈ C, c ∉ convexHull ℝ (↑(C.erase c) : Set (EuclideanSpace ℝ (Fin 2)))) →
      Even C.card → 8 ≤ C.card →
      (C.offDiag.image (fun p => dist p.1 p.2)).card = C.card / 2 →
      (∃ a ∈ C, ∃ b ∈ C, ∃ b' ∈ C, b ≠ b' ∧
        (∀ x ∈ C, ∀ y ∈ C, dist x y ≤ dist a b) ∧
        (∀ x ∈ C, ∀ y ∈ C, dist x y ≤ dist a b')) →
      ∃ c : EuclideanSpace ℝ (Fin 2), ∃ ρ θ : ℝ, 0 < ρ ∧
        ∀ p : EuclideanSpace ℝ (Fin 2), p ∈ C ↔ ∃ j, j < C.card ∧
          p 0 = c 0 + ρ * Real.cos (θ + 2 * Real.pi * j / (C.card + 1 : ℕ)) ∧
          p 1 = c 1 + ρ * Real.sin (θ + 2 * Real.pi * j / (C.card + 1 : ℕ)) := by
  intro C hconv heven h8 hD hdd
  obtain ⟨N, v, hN, hper, hccw, ⟨S, hS, hcard⟩, hmax, himp⟩ :=
    evenII_bridge C hconv heven h8 hD hdd
  exact himp (hM N v hN hper hccw S hS hcard hmax)

theorem doubleDiameterRegular_of_M (hM : M) : DoubleDiameterRegular :=
  evenII_of_M hM

theorem rEven_of_M (hM : M) : REven :=
  rEven_of_doubleDiameterRegular (doubleDiameterRegular_of_M hM)

end E101

namespace E101

open E51 E71

open scoped Classical

def RunLemma : Prop :=
  ∀ (L : ℕ) (w : ℕ → EuclideanSpace ℝ (Fin 2)) (e : ℕ → ℝ), 3 ≤ L →
    (∀ i j k, i < j → j < k → k ≤ L →
      0 < (w j - w i) 0 * (w k - w i) 1 - (w j - w i) 1 * (w k - w i) 0) →
    (∀ j, 1 ≤ j → j + 2 ≤ L → e j < e (j + 1)) →
    (∀ x y, x < y → y ≤ L → ¬(x = 0 ∧ y = L) → L ≤ x + y + 2 → x + y ≤ L + 2 →
      dist (w x) (w y) = e (y - x)) →
    (∀ x y, x < y → y ≤ L → ¬(x = 0 ∧ y = L) → e (y - x) ≤ dist (w x) (w y)) →
    (∀ x z y, x < z → z < y → x + y + 1 = L → dist (w x) (w z) < dist (w x) (w y)) →
    (∀ x z y, x < z → z < y → y ≤ L → x + y = L + 1 → dist (w z) (w y) < dist (w x) (w y)) →
    (∀ x y, x < y → y ≤ L → e 1 ≤ dist (w x) (w y)) →
    (∀ x y j, x < y → y ≤ L → 1 ≤ j → j + 2 ≤ L → e j < dist (w x) (w y) →
      e (j + 1) ≤ dist (w x) (w y)) →
    ∀ x y, x < y → y ≤ L → ¬(x = 0 ∧ y = L) → dist (w x) (w y) = e (y - x)

def ExtendFront : Prop :=
  ∀ (m i : ℕ) (w : ℕ → EuclideanSpace ℝ (Fin 2)) (s t : ℝ), i + 2 ≤ m →
    (∀ a b c, a < b → b < c → c ≤ m + 1 →
      0 < (w b - w a) 0 * (w c - w a) 1 - (w b - w a) 1 * (w c - w a) 0) →
    (∀ j, 1 ≤ j → j ≤ m → dist (w j) (w (j + 1)) = s) →
    (∀ j, 1 ≤ j → j + 1 ≤ m → dist (w j) (w (j + 2)) = t) →
    dist (w 0) (w (i + 1)) = dist (w 1) (w (i + 2)) →
    dist (w 0) (w (i + 2)) = dist (w 1) (w (i + 3)) →
    ∀ j, j + 1 ≤ m → dist (w 0) (w (j + 1)) = dist (w 1) (w (j + 2))

def ExtendBack : Prop :=
  ∀ (m i : ℕ) (w : ℕ → EuclideanSpace ℝ (Fin 2)) (s t : ℝ), i + 2 ≤ m →
    (∀ a b c, a < b → b < c → c ≤ m + 1 →
      0 < (w b - w a) 0 * (w c - w a) 1 - (w b - w a) 1 * (w c - w a) 0) →
    (∀ j, j + 1 ≤ m → dist (w j) (w (j + 1)) = s) →
    (∀ j, j + 2 ≤ m → dist (w j) (w (j + 2)) = t) →
    dist (w (i + 1)) (w (m + 1)) = dist (w i) (w m) →
    dist (w (i + 2)) (w (m + 1)) = dist (w (i + 1)) (w m) →
    ∀ j, j + 1 ≤ m → dist (w (j + 1)) (w (m + 1)) = dist (w j) (w m)

theorem rk_mono {S : Finset ℝ} {x y : ℝ} (h : x ≤ y) : rk S x ≤ rk S y := by
  unfold rk
  apply Finset.card_le_card
  intro s hs
  rw [Finset.mem_filter] at hs ⊢
  exact ⟨hs.1, lt_of_lt_of_le hs.2 h⟩

theorem lt_of_rk_lt {S : Finset ℝ} {x y : ℝ} (h : rk S x < rk S y) : x < y := by
  by_contra hcon
  exact absurd (rk_mono (S := S) (not_lt.mp hcon)) (not_le.mpr h)

theorem exists_scale (S : Finset ℝ) : ∃ e : ℕ → ℝ, ∀ s ∈ S, e (rk S s + 1) = s := by
  refine ⟨fun j => if h : ∃ s ∈ S, rk S s + 1 = j then Classical.choose h else 0, ?_⟩
  intro s hs
  have h : ∃ s' ∈ S, rk S s' + 1 = rk S s + 1 := ⟨s, hs, rfl⟩
  show (if h : ∃ s' ∈ S, rk S s' + 1 = rk S s + 1 then Classical.choose h else 0) = s
  rw [dif_pos h]
  obtain ⟨h1, h2⟩ := Classical.choose_spec h
  exact eq_of_rk_eq h1 hs (by omega)

theorem run_ranks (hRun : RunLemma) {n : ℕ} {v : ℕ → Pt} (hv : CcwPolygon n v) {S : Finset ℝ}
    (hS : ∀ i j, i < j → j < i + n → dist (v i) (v j) ∈ S)
    {b L : ℕ} (hL : 3 ≤ L) (hLn : L < n)
    (h1 : ∀ x y, x < y → y ≤ L → ¬(x = 0 ∧ y = L) → L ≤ x + y + 2 → x + y ≤ L + 2 →
      rk S (dist (v (b + x)) (v (b + y))) + 1 = y - x)
    (h2 : ∀ x y, x < y → y ≤ L → ¬(x = 0 ∧ y = L) →
      y ≤ x + rk S (dist (v (b + x)) (v (b + y))) + 1)
    (h3 : ∀ x z y, x < z → z < y → x + y + 1 = L →
      dist (v (b + x)) (v (b + z)) < dist (v (b + x)) (v (b + y)))
    (h4 : ∀ x z y, x < z → z < y → y ≤ L → x + y = L + 1 →
      dist (v (b + z)) (v (b + y)) < dist (v (b + x)) (v (b + y))) :
    ∀ x y, x < y → y ≤ L → ¬(x = 0 ∧ y = L) →
      rk S (dist (v (b + x)) (v (b + y))) + 1 = y - x := by
  obtain ⟨e, he⟩ := exists_scale S
  have hSw : ∀ x y, x < y → y ≤ L → dist (v (b + x)) (v (b + y)) ∈ S :=
    fun x y hxy hy => hS _ _ (by omega) (by omega)

  have hrke : ∀ j, 1 ≤ j → j + 1 ≤ L → e j ∈ S ∧ rk S (e j) + 1 = j := by
    intro j hj1 hjL
    have hd := hSw ((L - j) / 2) ((L - j) / 2 + j) (by omega) (by omega)
    have hr := h1 ((L - j) / 2) ((L - j) / 2 + j) (by omega) (by omega) (by omega) (by omega)
      (by omega)
    have hr' : rk S (dist (v (b + (L - j) / 2)) (v (b + ((L - j) / 2 + j)))) + 1 = j := by
      omega
    have h := he _ hd
    rw [hr'] at h
    rw [h]
    exact ⟨hd, hr'⟩
  have hconv : ∀ x y, x < y → y ≤ L → rk S (dist (v (b + x)) (v (b + y))) + 1 = y - x →
      dist (v (b + x)) (v (b + y)) = e (y - x) := by
    intro x y hxy hy hr
    have h := he _ (hSw x y hxy hy)
    rw [hr] at h
    exact h.symm
  have key : ∀ x y, x < y → y ≤ L → ¬(x = 0 ∧ y = L) →
      dist (v (b + x)) (v (b + y)) = e (y - x) := by
    refine hRun L (fun i => v (b + i)) e hL ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_
    · intro i j k hij hjk hk
      exact hv.ccw (b + i) (b + j) (b + k) (by omega) (by omega) (by omega)
    · intro j hj1 hj2
      obtain ⟨-, r1⟩ := hrke j hj1 (by omega)
      obtain ⟨-, r2⟩ := hrke (j + 1) (by omega) (by omega)
      exact lt_of_rk_lt (S := S) (by omega)
    · intro x y hxy hy hne hlo hhi
      exact hconv x y hxy hy (h1 x y hxy hy hne hlo hhi)
    · intro x y hxy hy hne
      obtain ⟨-, r1⟩ := hrke (y - x) (by omega) (by omega)
      have r2 := h2 x y hxy hy hne
      exact le_of_rk_le (hSw x y hxy hy) (by omega)
    · intro x z y hxz hzy hsum
      exact h3 x z y hxz hzy hsum
    · intro x z y hxz hzy hy hsum
      exact h4 x z y hxz hzy hy hsum
    · intro x y hxy hy
      obtain ⟨-, r1⟩ := hrke 1 le_rfl (by omega)
      exact le_of_rk_le (hSw x y hxy hy) (by omega)
    · intro x y j hxy hy hj1 hj2 hlt
      obtain ⟨m1, r1⟩ := hrke j hj1 (by omega)
      obtain ⟨-, r2⟩ := hrke (j + 1) (by omega) (by omega)
      have r3 := rk_lt_of_lt m1 hlt
      exact le_of_rk_le (hSw x y hxy hy) (by omega)
  intro x y hxy hy hne
  rw [key x y hxy hy hne]
  exact (hrke (y - x) (by omega) (by omega)).2

theorem two_caps_run (hRun : RunLemma) {N : ℕ} {v : ℕ → Pt} (hv : CcwPolygon (2 * N) v)
    (hN : 3 ≤ N) (S : Finset ℝ)
    (hS : ∀ i j, i < j → j < i + 2 * N → dist (v i) (v j) ∈ S) (hcard : S.card ≤ N) {a : ℕ}
    (hmax : ∀ i j, i < j → j < i + 2 * N → dist (v i) (v j) ≤ dist (v a) (v (a + N + 1)))
    (h2 : dist (v (a + 1)) (v (a + N + 2)) = dist (v a) (v (a + N + 1))) :
    ∀ x y, a + 1 ≤ x → x < y → y ≤ a + N + 1 → rk S (dist (v x) (v y)) + 1 = y - x := by
  have hmax1 : ∀ i j, i < j → j < i + 2 * N →
      dist (v i) (v j) ≤ dist (v (a + 1)) (v (a + 1 + N + 1)) := by
    intro i j hij hj
    have e : a + 1 + N + 1 = a + N + 2 := by omega
    rw [e, h2]
    exact hmax i j hij hj
  obtain ⟨-, pat0⟩ := diameter_pair_pattern hv (by omega) S hS hcard (a := a) hmax
  obtain ⟨-, pat1⟩ := diameter_pair_pattern hv (by omega) S hS hcard (a := a + 1) hmax1
  have nest0 := diameter_pair_nested hv S hS hcard (a := a) hmax
  have nest1 := diameter_pair_nested hv S hS hcard (a := a + 1) hmax1
  have low0 := cap_chord hv hS (a := a) (b := a + N + 1) (by omega)
    (fun t h1 h2 => ⟨hmax a t h1 (by omega), hmax t (a + N + 1) h2 (by omega)⟩)
  have hrun := run_ranks hRun hv hS (b := a + 1) (L := N) hN (by omega)
    (by
      intro x y hxy hy hne hlo hhi
      rcases Nat.lt_or_ge N (x + y) with h | h
      · have h' := pat1 (a + 1 + x) (a + 1 + y) (by omega) (by omega) (by omega) (by omega)
          (by omega) (by omega)
        omega
      · have h' := pat0 (a + 1 + x) (a + 1 + y) (by omega) (by omega) (by omega) (by omega)
          (by omega) (by omega)
        omega)
    (by
      intro x y hxy hy hne
      have h' := low0 (a + 1 + x) (a + 1 + y) (by omega) (by omega) (by omega) (by omega)
      omega)
    (by
      intro x z y hxz hzy hsum
      have h' := nest0 (x + 1) (by omega) (by omega) (a + 1 + x) (a + 1 + z) (by omega)
        (by omega) (by omega) (by omega)
      have e1 : a + (x + 1) = a + 1 + x := by omega
      have e2 : a + N + 1 - (x + 1) = a + 1 + y := by omega
      rw [e1, e2] at h'
      exact h')
    (by
      intro x z y hxz hzy hy hsum
      have h' := nest1 x (by omega) (by omega) (a + 1 + z) (a + 1 + y) (by omega)
        (by omega) (by omega) (by omega)
      have e2 : a + 1 + N + 1 - x = a + 1 + y := by omega
      rw [e2] at h'
      exact h')
  intro x y hx hxy hy
  by_cases hend : x = a + 1 ∧ y = a + N + 1
  · obtain ⟨ex, ey⟩ := hend
    rw [ex, ey]
    exact pat0 (a + 1) (a + N + 1) (by omega) (by omega) (by omega) (by omega) (by omega)
      (by omega)
  · have h' := hrun (x - (a + 1)) (y - (a + 1)) (by omega) (by omega) (by omega)
    have e1 : a + 1 + (x - (a + 1)) = x := by omega
    have e2 : a + 1 + (y - (a + 1)) = y := by omega
    rw [e1, e2] at h'
    omega

theorem two_caps_third (hRun : RunLemma) {N : ℕ} {v : ℕ → Pt} (hv : CcwPolygon (2 * N) v)
    (hN : 3 ≤ N) (S : Finset ℝ)
    (hS : ∀ i j, i < j → j < i + 2 * N → dist (v i) (v j) ∈ S) (hcard : S.card ≤ N) {a : ℕ}
    (hmax : ∀ i j, i < j → j < i + 2 * N → dist (v i) (v j) ≤ dist (v a) (v (a + N + 1)))
    (h2 : dist (v (a + 1)) (v (a + N + 2)) = dist (v a) (v (a + N + 1))) :
    dist (v (a + 3)) (v (a + N + 2)) < dist (v a) (v (a + N + 1)) := by
  have hrun := two_caps_run hRun hv hN S hS hcard hmax h2
  have hSm : ∀ i j, i < j → j < i + 2 * N → dist (v i) (v j) ∈ S := hS
  by_contra hcon
  have h3 : dist (v (a + 3)) (v (a + N + 2)) = dist (v a) (v (a + N + 1)) :=
    le_antisymm (hmax _ _ (by omega) (by omega)) (not_lt.mp hcon)
  have hmax1 : ∀ i j, i < j → j < i + 2 * N →
      dist (v i) (v j) ≤ dist (v (a + 1)) (v (a + 1 + N + 1)) := by
    intro i j hij hj
    have e : a + 1 + N + 1 = a + N + 2 := by omega
    rw [e, h2]
    exact hmax i j hij hj
  obtain ⟨-, hp2⟩ := diameter_pair hv (by omega) S hS hcard (a := a + 1) hmax1
  have e : a + 1 + N + 1 = a + N + 2 := by omega
  rw [e] at hp2

  have hs : ∀ i, a + 1 ≤ i → i + 1 < a + 1 + (N + 1) →
      dist (v i) (v (i + 1)) = dist (v (a + 1)) (v (a + 1 + 1)) := by
    intro i hi hi'
    exact eq_of_rk_eq (hS _ _ (by omega) (by omega)) (hS _ _ (by omega) (by omega))
      (by
        have r1 := hrun i (i + 1) hi (by omega) (by omega)
        have r2 := hrun (a + 1) (a + 1 + 1) le_rfl (by omega) (by omega)
        omega)
  have ht : ∀ i, a + 1 ≤ i → i + 2 < a + 1 + (N + 1) →
      dist (v i) (v (i + 2)) = dist (v (a + 1)) (v (a + 1 + 2)) := by
    intro i hi hi'
    exact eq_of_rk_eq (hS _ _ (by omega) (by omega)) (hS _ _ (by omega) (by omega))
      (by
        have r1 := hrun i (i + 2) hi (by omega) (by omega)
        have r2 := hrun (a + 1) (a + 1 + 2) le_rfl (by omega) (by omega)
        omega)

  have hx1 : dist (v (a + N + 2)) (v (a + 1)) = dist (v (a + N + 2)) (v (a + 1 + 1)) := by
    rw [dist_comm (v (a + N + 2)) (v (a + 1)), dist_comm (v (a + N + 2)) (v (a + 1 + 1)), h2,
      hp2, h2]
  have hx2 : dist (v (a + N + 2)) (v (a + 1)) = dist (v (a + N + 2)) (v (a + 1 + 2)) := by
    have e3 : a + 1 + 2 = a + 3 := by omega
    rw [e3, dist_comm (v (a + N + 2)) (v (a + 1)), dist_comm (v (a + N + 2)) (v (a + 3)), h2,
      h3]
  have hall := arc_window_equidistant hv (m := N + 1) (by omega) (by omega) (a + 1) _ _ hs ht
    (p := a + 1) (q := a + 1 + 1) (u := a + 1 + 2) le_rfl (by omega) (by omega) (by omega)
    hx1 hx2
  have hside := hall (a + N + 1) (by omega) (by omega)
  rw [dist_comm (v (a + N + 2)) (v (a + 1)), h2, dist_comm] at hside

  have hsp := diameter_span hv S hS hcard (a := a + N + 1) (b := a + N + 2) (by omega)
    (by omega) (fun i j hij hj => by
      rw [hside]
      exact hmax i j hij hj)
  omega

theorem short_of_span {N : ℕ} {v : ℕ → Pt} (hv : CcwPolygon (2 * N) v) (S : Finset ℝ)
    (hS : ∀ i j, i < j → j < i + 2 * N → dist (v i) (v j) ∈ S) (hcard : S.card ≤ N) {D : ℝ}
    (hmax : ∀ i j, i < j → j < i + 2 * N → dist (v i) (v j) ≤ D) {i j : ℕ} (hij : i < j)
    (hj : j < i + 2 * N) (hspan : j + 1 < i + N ∨ i + N + 1 < j) : dist (v i) (v j) < D := by
  by_contra hcon
  have e : dist (v i) (v j) = D := le_antisymm (hmax i j hij hj) (not_lt.mp hcon)
  have h := diameter_span hv S hS hcard hij hj (fun i' j' h1 h2 => by
    rw [e]
    exact hmax i' j' h1 h2)
  omega

theorem cap_facts {N : ℕ} {v : ℕ → Pt} (hv : CcwPolygon (2 * N) v) (hN : 2 ≤ N) (S : Finset ℝ)
    (hS : ∀ i j, i < j → j < i + 2 * N → dist (v i) (v j) ∈ S) (hcard : S.card ≤ N) {c : ℕ}
    {D : ℝ} (hmax : ∀ i j, i < j → j < i + 2 * N → dist (v i) (v j) ≤ D)
    (hD : dist (v c) (v (c + N + 1)) = D) :
    (dist (v c) (v (c + N)) = D ∧ dist (v (c + 1)) (v (c + N + 1)) = D) ∧
    rk S D + 1 = N ∧
    (∀ x y, c ≤ x → x < y → y ≤ c + N + 1 → ¬(x = c ∧ y = c + N + 1) →
      x + y ≤ c + (c + N + 1) + 1 → c + (c + N + 1) ≤ x + y + 1 →
      rk S (dist (v x) (v y)) + 1 = y - x) ∧
    (∀ x y, c ≤ x → x < y → y ≤ c + N + 1 → ¬(x = c ∧ y = c + N + 1) →
      y ≤ x + rk S (dist (v x) (v y)) + 1) ∧
    (∀ i, 1 ≤ i → 2 * i < N + 1 → ∀ x y, c + i ≤ x → x < y → y ≤ c + N + 1 - i →
      ¬(x = c + i ∧ y = c + N + 1 - i) →
      dist (v x) (v y) < dist (v (c + i)) (v (c + N + 1 - i))) := by
  have hmax' : ∀ i j, i < j → j < i + 2 * N →
      dist (v i) (v j) ≤ dist (v c) (v (c + N + 1)) := by
    intro i j hij hj
    rw [hD]
    exact hmax i j hij hj
  obtain ⟨p1, p2⟩ := diameter_pair hv hN S hS hcard (a := c) hmax'
  obtain ⟨-, pat⟩ := diameter_pair_pattern hv hN S hS hcard (a := c) hmax'
  have nest := diameter_pair_nested hv S hS hcard (a := c) hmax'
  have low := cap_chord hv hS (a := c) (b := c + N + 1) (by omega)
    (fun t h1 h2 => ⟨hmax' c t h1 (by omega), hmax' t (c + N + 1) h2 (by omega)⟩)
  rw [hD] at p1 p2
  have h := pat c (c + N) le_rfl (by omega) (by omega) (by omega) (by omega) (by omega)
  rw [p1] at h
  exact ⟨⟨p1, p2⟩, by omega, pat, low, nest⟩

theorem triple_pred {N : ℕ} {v : ℕ → Pt} (hv : CcwPolygon (2 * N) v) (hN : 2 ≤ N)
    (S : Finset ℝ) (hS : ∀ i j, i < j → j < i + 2 * N → dist (v i) (v j) ∈ S)
    (hcard : S.card ≤ N) {a : ℕ} {D : ℝ}
    (hmax : ∀ i j, i < j → j < i + 2 * N → dist (v i) (v j) ≤ D)
    (h3 : dist (v (a + 1)) (v (a + N)) = D) : dist (v a) (v (a + N)) = D := by
  have e1 : v (a + N + N + 1) = v (a + 1) := by
    have e : a + N + N + 1 = a + 1 + 2 * N := by omega
    rw [e, hv.per]
  have e2 : v (a + N + N) = v a := by
    have e : a + N + N = a + 2 * N := by omega
    rw [e, hv.per]
  have hD' : dist (v (a + N)) (v (a + N + N + 1)) = D := by
    rw [e1, dist_comm]
    exact h3
  obtain ⟨⟨p1, -⟩, -⟩ := cap_facts hv hN S hS hcard (c := a + N) hmax hD'
  rw [e2, dist_comm] at p1
  exact p1

theorem triple_second {N : ℕ} {v : ℕ → Pt} (hv : CcwPolygon (2 * N) v) (hN : 4 ≤ N)
    (S : Finset ℝ) (hS : ∀ i j, i < j → j < i + 2 * N → dist (v i) (v j) ∈ S)
    (hcard : S.card ≤ N) {a : ℕ} {D : ℝ}
    (hmax : ∀ i j, i < j → j < i + 2 * N → dist (v i) (v j) ≤ D)
    (h1 : dist (v (a + 1)) (v (a + N + 2)) = D) (h3 : dist (v (a + 1)) (v (a + N)) = D) :
    (rk S (dist (v (a + 1)) (v (a + N - 1))) + 3 = N ∨
      rk S (dist (v (a + 1)) (v (a + N - 1))) + 2 = N) ∧
    dist (v (a + 1)) (v (a + N - 1)) < dist (v a) (v (a + N - 1)) ∧
    ∀ y, a + 2 ≤ y → y + 2 ≤ a + N →
      dist (v (a + 1)) (v y) < dist (v (a + 1)) (v (a + N - 1)) := by
  have hD : dist (v (a + 1)) (v (a + 1 + N + 1)) = D := by
    have e : a + 1 + N + 1 = a + N + 2 := by omega
    rw [e]
    exact h1
  obtain ⟨-, hrkD, -, -, -⟩ := cap_facts hv (by omega) S hS hcard (c := a + 1) hmax hD
  have hpred := triple_pred hv (by omega) S hS hcard hmax h3

  have lowK := cap_chord hv hS (a := a + 1) (b := a + N) (by omega)
    (fun t h1' h2' => ⟨by
      rw [h3]
      exact hmax _ _ h1' (by omega), by
      rw [h3]
      exact hmax _ _ h2' (by omega)⟩)
  have hαS : dist (v (a + 1)) (v (a + N - 1)) ∈ S := hS _ _ (by omega) (by omega)
  have hαlt : dist (v (a + 1)) (v (a + N - 1)) < D :=
    short_of_span hv S hS hcard hmax (by omega) (by omega) (Or.inl (by omega))
  have hαr := rk_lt_of_lt hαS hαlt
  have hαl := lowK (a + 1) (a + N - 1) le_rfl (by omega) (by omega) (by omega)
  have hb : rk S (dist (v (a + 1)) (v (a + N - 1))) + 3 = N ∨
      rk S (dist (v (a + 1)) (v (a + N - 1))) + 2 = N := by omega

  have hQ := hv.factQ' (i := a) (j := a + 1) (k := a + N - 1) (l := a + N) (by omega)
    (by omega) (by omega) (by omega)
  have hc : dist (v (a + 1)) (v (a + N - 1)) < dist (v a) (v (a + N - 1)) := by linarith
  refine ⟨hb, hc, ?_⟩
  intro y hy1 hy2

  have hQ' := hv.factQ' (i := a) (j := a + 1) (k := y) (l := a + N - 1) (by omega)
    (by omega) (by omega) (by omega)
  have hγS : dist (v a) (v (a + N - 1)) ∈ S := hS _ _ (by omega) (by omega)
  have hγr := rk_lt_of_lt hαS hc
  have hδS : dist (v a) (v y) ∈ S := hS _ _ (by omega) (by omega)
  have hδlt : dist (v a) (v y) < D :=
    short_of_span hv S hS hcard hmax (by omega) (by omega) (Or.inl (by omega))
  have hδr := rk_lt_of_lt hδS hδlt
  have hle : dist (v a) (v y) ≤ dist (v a) (v (a + N - 1)) := le_of_rk_le hγS (by omega)
  linarith

theorem triple_inner {N : ℕ} {v : ℕ → Pt} (hv : CcwPolygon (2 * N) v) (hN : 4 ≤ N)
    (S : Finset ℝ) (hS : ∀ i j, i < j → j < i + 2 * N → dist (v i) (v j) ∈ S)
    (hcard : S.card ≤ N) {a : ℕ} {D : ℝ}
    (hmax : ∀ i j, i < j → j < i + 2 * N → dist (v i) (v j) ≤ D)
    (h1 : dist (v (a + 1)) (v (a + N + 2)) = D) (h3 : dist (v (a + 1)) (v (a + N)) = D)
    (hII : rk S (dist (v (a + 1)) (v (a + N - 1))) + 3 = N) :
    (∀ x y, a + 2 ≤ x → x < y → y ≤ a + N - 1 → ¬(x = a + 2 ∧ y = a + N - 1) →
      dist (v x) (v y) < dist (v (a + 2)) (v (a + N - 1))) ∧
    rk S (dist (v (a + 2)) (v (a + N - 1))) + 1 ≤ a + N - 1 - (a + 2) ∧
    rk S (dist (v (a + 1)) (v (a + N - 2))) + 4 = N := by
  have hD : dist (v (a + 1)) (v (a + 1 + N + 1)) = D := by
    have e : a + 1 + N + 1 = a + N + 2 := by omega
    rw [e]
    exact h1
  obtain ⟨-, -, pat, low, nest⟩ := cap_facts hv (by omega) S hS hcard (c := a + 1) hmax hD
  obtain ⟨-, -, hd⟩ := triple_second hv hN S hS hcard hmax h1 h3
  have hαS : dist (v (a + 1)) (v (a + N - 1)) ∈ S := hS _ _ (by omega) (by omega)
  have hβS : dist (v (a + 2)) (v (a + N)) ∈ S := hS _ _ (by omega) (by omega)
  have hβr := pat (a + 2) (a + N) (by omega) (by omega) (by omega) (by omega) (by omega)
    (by omega)
  have hαβ : dist (v (a + 1)) (v (a + N - 1)) = dist (v (a + 2)) (v (a + N)) :=
    eq_of_rk_eq hαS hβS (by omega)

  have hle : ∀ x y, a + 1 ≤ x → x < y → y ≤ a + N → ¬(x = a + 1 ∧ y = a + N) →
      dist (v x) (v y) ≤ dist (v (a + 1)) (v (a + N - 1)) := by
    intro x y hx hxy hy hne
    rcases Nat.lt_or_ge (a + 1) x with h | h
    · have h' := nest 1 le_rfl (by omega) x y (by omega) hxy (by omega) (by omega)
      have hr := pat (a + 1 + 1) (a + 1 + N + 1 - 1) (by omega) (by omega) (by omega)
        (by omega) (by omega) (by omega)
      have h'' := rk_lt_of_lt (hS x y hxy (by omega)) h'
      exact le_of_rk_le hαS (by omega)
    · obtain rfl : x = a + 1 := by omega
      rcases Nat.lt_or_ge y (a + N - 1) with h' | h'
      · exact le_of_lt (hd y (by omega) (by omega))
      · obtain rfl : y = a + N - 1 := by omega
        exact le_rfl

  obtain ⟨c1, c2⟩ := cap_ineq hv (a := a + 1) (b := a + N) (by omega)
    (by
      intro x hx hxb
      have h := hle x (a + N) (by omega) hxb le_rfl (by omega)
      have e : a + 1 + 1 = a + 2 := by omega
      rw [e, ← hαβ]
      exact h)
    (by
      intro y hy hyb
      exact hle (a + 1) y le_rfl hy (by omega) (by omega))
  have e2 : a + 1 + 1 = a + 2 := by omega
  rw [e2] at c1 c2
  have hm : ∀ x y, a + 2 ≤ x → x < y → y ≤ a + N - 1 → ¬(x = a + 2 ∧ y = a + N - 1) →
      dist (v x) (v y) < dist (v (a + 2)) (v (a + N - 1)) := by
    intro x y hx hxy hy hne
    rcases Nat.lt_or_ge (a + 2) x with h | h
    · rcases Nat.lt_or_ge y (a + N - 1) with h' | h'
      · exact lt_trans (c1 x y h hxy hy) (c2 (a + 2) y le_rfl (by omega) h')
      · obtain rfl : y = a + N - 1 := by omega
        exact c1 x (a + N - 1) h hxy le_rfl
    · obtain rfl : x = a + 2 := by omega
      exact c2 (a + 2) y le_rfl hxy (by omega)

  have hιS : dist (v (a + 2)) (v (a + N - 1)) ∈ S := hS _ _ (by omega) (by omega)
  have hQ := hv.factQ' (i := a + 1) (j := a + 2) (k := a + N - 1) (l := a + N) (by omega)
    (by omega) (by omega) (by omega)
  have hαlt : dist (v (a + 1)) (v (a + N - 1)) < D :=
    short_of_span hv S hS hcard hmax (by omega) (by omega) (Or.inl (by omega))
  have hιlt : dist (v (a + 2)) (v (a + N - 1)) < dist (v (a + 1)) (v (a + N - 1)) := by
    linarith
  have hιr := rk_lt_of_lt hιS hιlt

  have hεS : dist (v (a + 1)) (v (a + N - 2)) ∈ S := hS _ _ (by omega) (by omega)
  have hεlt := hd (a + N - 2) (by omega) (by omega)
  have hεr := rk_lt_of_lt hεS hεlt
  have hεl := low (a + 1) (a + N - 2) le_rfl (by omega) (by omega) (by omega)
  exact ⟨hm, by omega, by omega⟩

theorem triple_caseI (hRun : RunLemma) {N : ℕ} {v : ℕ → Pt} (hv : CcwPolygon (2 * N) v)
    (hN : 4 ≤ N) (S : Finset ℝ)
    (hS : ∀ i j, i < j → j < i + 2 * N → dist (v i) (v j) ∈ S) (hcard : S.card ≤ N) {a : ℕ}
    {D : ℝ} (hmax : ∀ i j, i < j → j < i + 2 * N → dist (v i) (v j) ≤ D)
    (h1 : dist (v (a + 1)) (v (a + N + 2)) = D) (h3 : dist (v (a + 1)) (v (a + N)) = D)
    (hI : rk S (dist (v (a + 1)) (v (a + N - 1))) + 2 = N) : False := by
  have hD : dist (v (a + 1)) (v (a + 1 + N + 1)) = D := by
    have e : a + 1 + N + 1 = a + N + 2 := by omega
    rw [e]
    exact h1
  obtain ⟨-, hrkD, -, -, -⟩ := cap_facts hv (by omega) S hS hcard (c := a + 1) hmax hD
  obtain ⟨-, hc, -⟩ := triple_second hv hN S hS hcard hmax h1 h3
  have hαS : dist (v (a + 1)) (v (a + N - 1)) ∈ S := hS _ _ (by omega) (by omega)
  have hγS : dist (v a) (v (a + N - 1)) ∈ S := hS _ _ (by omega) (by omega)
  have hγr := rk_lt_of_lt hαS hc

  have hγ : dist (v a) (v (a + N - 1)) = D :=
    le_antisymm (hmax _ _ (by omega) (by omega)) (le_of_rk_le hγS (by omega))
  have e1 : v (a + N - 1 + N + 1) = v a := by
    have e : a + N - 1 + N + 1 = a + 2 * N := by omega
    rw [e, hv.per]
  have e2 : v (a + N - 1 + N + 2) = v (a + 1) := by
    have e : a + N - 1 + N + 2 = a + 1 + 2 * N := by omega
    rw [e, hv.per]
  have hD1 : dist (v (a + N - 1)) (v (a + N - 1 + N + 1)) = D := by
    rw [e1, dist_comm]
    exact hγ
  have hD2 : dist (v (a + N - 1 + 1)) (v (a + N - 1 + N + 2)) =
      dist (v (a + N - 1)) (v (a + N - 1 + N + 1)) := by
    have e : a + N - 1 + 1 = a + N := by omega
    rw [hD1, e2, e, dist_comm]
    exact h3
  have h := two_caps_third hRun hv (by omega) S hS hcard (a := a + N - 1)
    (fun i j hij hj => by
      rw [hD1]
      exact hmax i j hij hj) hD2
  have e3 : a + N - 1 + 3 = a + N + 2 := by omega
  rw [e3, e2, hD1, dist_comm, h1] at h
  exact lt_irrefl _ h

theorem triple_run (hRun : RunLemma) {N : ℕ} {v : ℕ → Pt} (hv : CcwPolygon (2 * N) v)
    (hN : 4 ≤ N) (S : Finset ℝ)
    (hS : ∀ i j, i < j → j < i + 2 * N → dist (v i) (v j) ∈ S) (hcard : S.card ≤ N) {a : ℕ}
    {D : ℝ} (hmax : ∀ i j, i < j → j < i + 2 * N → dist (v i) (v j) ≤ D)
    (h1 : dist (v (a + 1)) (v (a + N + 2)) = D) (h3 : dist (v (a + 1)) (v (a + N)) = D)
    (hII : rk S (dist (v (a + 1)) (v (a + N - 1))) + 3 = N) :
    ∀ x y, a + 2 ≤ x → x < y → y ≤ a + N → rk S (dist (v x) (v y)) + 1 = y - x := by
  have hD : dist (v (a + 1)) (v (a + 1 + N + 1)) = D := by
    have e : a + 1 + N + 1 = a + N + 2 := by omega
    rw [e]
    exact h1
  obtain ⟨-, -, pat, low, nest⟩ := cap_facts hv (by omega) S hS hcard (c := a + 1) hmax hD
  obtain ⟨hm, hr, -⟩ := triple_inner hv hN S hS hcard hmax h1 h3 hII
  have zig := cap_zigzag hv hS (a := a + 2) (b := a + N - 1) (by omega) hm hr
  have nestK := cap_nested hv hS (a := a + 2) (b := a + N - 1) (by omega) hm hr

  have hR1 : ∀ x y, a + 2 ≤ x → x < y → y ≤ a + N → 2 * a + N ≤ x + y →
      x + y ≤ 2 * a + N + 4 → rk S (dist (v x) (v y)) + 1 = y - x := by
    intro x y hx hxy hy hlo hhi
    rcases Nat.lt_or_ge (x + y) (2 * a + N + 2) with h | h
    · exact zig x y hx hxy (by omega) (by omega) (by omega)
    · exact pat x y (by omega) hxy (by omega) (by omega) (by omega) (by omega)
  intro x y hx hxy hy
  rcases Nat.lt_or_ge N 5 with h4 | h5
  · exact hR1 x y hx hxy hy (by omega) (by omega)
  · have hrun := run_ranks hRun hv hS (b := a + 2) (L := N - 2) (by omega) (by omega)
      (by
        intro x y hxy hy hne hlo hhi
        have h' := hR1 (a + 2 + x) (a + 2 + y) (by omega) (by omega) (by omega) (by omega)
          (by omega)
        omega)
      (by
        intro x y hxy hy hne
        have h' := low (a + 2 + x) (a + 2 + y) (by omega) (by omega) (by omega) (by omega)
        omega)
      (by
        intro x z y hxz hzy hsum
        obtain ⟨hn, -⟩ := nestK x (by omega)
        have h' := hn (a + 2 + x) (a + 2 + z) le_rfl (by omega) (by omega) (by omega)
        have e2 : a + N - 1 - x = a + 2 + y := by omega
        rw [e2] at h'
        exact h')
      (by
        intro x z y hxz hzy hy hsum
        have h' := nest (x + 1) (by omega) (by omega) (a + 2 + z) (a + 2 + y) (by omega)
          (by omega) (by omega) (by omega)
        have e1 : a + 1 + (x + 1) = a + 2 + x := by omega
        have e2 : a + 1 + N + 1 - (x + 1) = a + 2 + y := by omega
        rw [e1, e2] at h'
        exact h')
    by_cases hend : x = a + 2 ∧ y = a + N
    · obtain ⟨rfl, rfl⟩ := hend
      exact hR1 (a + 2) (a + N) le_rfl (by omega) le_rfl (by omega) (by omega)
    · have h' := hrun (x - (a + 2)) (y - (a + 2)) (by omega) (by omega) (by omega)
      have e1 : a + 2 + (x - (a + 2)) = x := by omega
      have e2 : a + 2 + (y - (a + 2)) = y := by omega
      rw [e1, e2] at h'
      omega

theorem triple_caseII (hRun : RunLemma) (hF : ExtendFront) (hB : ExtendBack) {N : ℕ}
    {v : ℕ → Pt} (hv : CcwPolygon (2 * N) v) (hN : 4 ≤ N) (S : Finset ℝ)
    (hS : ∀ i j, i < j → j < i + 2 * N → dist (v i) (v j) ∈ S) (hcard : S.card ≤ N) {a : ℕ}
    {D : ℝ} (hmax : ∀ i j, i < j → j < i + 2 * N → dist (v i) (v j) ≤ D)
    (h1 : dist (v (a + 1)) (v (a + N + 2)) = D) (h3 : dist (v (a + 1)) (v (a + N)) = D)
    (hII : rk S (dist (v (a + 1)) (v (a + N - 1))) + 3 = N) : False := by
  have hD : dist (v (a + 1)) (v (a + 1 + N + 1)) = D := by
    have e : a + 1 + N + 1 = a + N + 2 := by omega
    rw [e]
    exact h1
  obtain ⟨-, hrkD, pat, low, nest⟩ := cap_facts hv (by omega) S hS hcard (c := a + 1) hmax hD
  obtain ⟨-, -, hε⟩ := triple_inner hv hN S hS hcard hmax h1 h3 hII
  have run := triple_run hRun hv hN S hS hcard hmax h1 h3 hII

  have front : ∀ j, j + 1 ≤ N - 2 →
      dist (v (a + 1 + 0)) (v (a + 1 + (j + 1))) =
        dist (v (a + 1 + 1)) (v (a + 1 + (j + 2))) := by
    refine hF (N - 2) (N - 4) (fun i => v (a + 1 + i)) (dist (v (a + 2)) (v (a + 3)))
      (dist (v (a + 2)) (v (a + 4))) (by omega) ?_ ?_ ?_ ?_ ?_
    · intro i j k hij hjk hk
      exact hv.ccw (a + 1 + i) (a + 1 + j) (a + 1 + k) (by omega) (by omega) (by omega)
    · intro j hj1 hj2
      exact eq_of_rk_eq (hS _ _ (by omega) (by omega)) (hS _ _ (by omega) (by omega))
        (by
          have r1 := run (a + 1 + j) (a + 1 + (j + 1)) (by omega) (by omega) (by omega)
          have r2 := run (a + 2) (a + 3) (by omega) (by omega) (by omega)
          omega)
    · intro j hj1 hj2
      exact eq_of_rk_eq (hS _ _ (by omega) (by omega)) (hS _ _ (by omega) (by omega))
        (by
          have r1 := run (a + 1 + j) (a + 1 + (j + 2)) (by omega) (by omega) (by omega)
          have r2 := run (a + 2) (a + 4) (by omega) (by omega) (by omega)
          omega)
    · show dist (v (a + 1 + 0)) (v (a + 1 + (N - 4 + 1))) =
        dist (v (a + 1 + 1)) (v (a + 1 + (N - 4 + 2)))
      have e0 : a + 1 + 0 = a + 1 := by omega
      have e1 : a + 1 + (N - 4 + 1) = a + N - 2 := by omega
      rw [e0, e1]
      exact eq_of_rk_eq (hS _ _ (by omega) (by omega)) (hS _ _ (by omega) (by omega))
        (by
          have r2 := run (a + 1 + 1) (a + 1 + (N - 4 + 2)) (by omega) (by omega) (by omega)
          omega)
    · show dist (v (a + 1 + 0)) (v (a + 1 + (N - 4 + 2))) =
        dist (v (a + 1 + 1)) (v (a + 1 + (N - 4 + 3)))
      have e0 : a + 1 + 0 = a + 1 := by omega
      have e1 : a + 1 + (N - 4 + 2) = a + N - 1 := by omega
      rw [e0, e1]
      exact eq_of_rk_eq (hS _ _ (by omega) (by omega)) (hS _ _ (by omega) (by omega))
        (by
          have r2 := run (a + 1 + 1) (a + 1 + (N - 4 + 3)) (by omega) (by omega) (by omega)
          omega)

  have run0 : ∀ q, a + 2 ≤ q → q + 1 ≤ a + N →
      rk S (dist (v (a + 1)) (v q)) + 1 = q - (a + 1) := by
    intro q hq1 hq2
    have f := front (q - (a + 2)) (by omega)
    have r := run (a + 1 + 1) (a + 1 + (q - (a + 2) + 2)) (by omega) (by omega) (by omega)
    have e0 : a + 1 + 0 = a + 1 := by omega
    have e1 : a + 1 + (q - (a + 2) + 1) = q := by omega
    rw [e0, e1] at f
    rw [f]
    omega
  have runX : ∀ x y, a + 1 ≤ x → x < y → y ≤ a + N → ¬(x = a + 1 ∧ y = a + N) →
      rk S (dist (v x) (v y)) + 1 = y - x := by
    intro x y hx hxy hy hne
    rcases Nat.lt_or_ge (a + 1) x with h | h
    · exact run x y (by omega) hxy hy
    · obtain rfl : x = a + 1 := by omega
      exact run0 y (by omega) (by omega)

  have step3 : rk S (dist (v (a + 4)) (v (a + N + 1))) + 4 = N := by
    have hζS : dist (v (a + 4)) (v (a + N + 1)) ∈ S := hS _ _ (by omega) (by omega)
    have hl := low (a + 4) (a + N + 1) (by omega) (by omega) (by omega) (by omega)
    have hn := nest 1 le_rfl (by omega) (a + 4) (a + N + 1) (by omega) (by omega) (by omega)
      (by omega)
    have hr := pat (a + 1 + 1) (a + 1 + N + 1 - 1) (by omega) (by omega) (by omega)
      (by omega) (by omega) (by omega)
    have hu := rk_lt_of_lt hζS hn
    by_contra hcon
    have hζ : rk S (dist (v (a + 4)) (v (a + N + 1))) + 3 = N := by omega
    have hηS : dist (v (a + 3)) (v (a + N + 1)) ∈ S := hS _ _ (by omega) (by omega)
    have hηr := pat (a + 3) (a + N + 1) (by omega) (by omega) (by omega) (by omega)
      (by omega) (by omega)
    have hζη : dist (v (a + 4)) (v (a + N + 1)) = dist (v (a + 3)) (v (a + N + 1)) :=
      eq_of_rk_eq hζS hηS (by omega)

    have hQ := hv.factQ' (i := a + 3) (j := a + 4) (k := a + N + 1) (l := a + N + 2)
      (by omega) (by omega) (by omega) (by omega)
    have hlt : dist (v (a + 3)) (v (a + N + 2)) < dist (v (a + 4)) (v (a + N + 2)) := by
      linarith
    have hθS : dist (v (a + 3)) (v (a + N + 2)) ∈ S := hS _ _ (by omega) (by omega)
    have hθl := low (a + 3) (a + N + 2) (by omega) (by omega) (by omega) (by omega)
    have hκr := rk_lt_of_lt hθS hlt
    have hκlt : dist (v (a + 4)) (v (a + N + 2)) < D :=
      short_of_span hv S hS hcard hmax (by omega) (by omega) (Or.inl (by omega))
    have hκS : dist (v (a + 4)) (v (a + N + 2)) ∈ S := hS _ _ (by omega) (by omega)
    have hκu := rk_lt_of_lt hκS hκlt
    omega

  have back : ∀ j, j + 1 ≤ N - 1 →
      dist (v (a + 1 + (j + 1))) (v (a + 1 + (N - 1 + 1))) =
        dist (v (a + 1 + j)) (v (a + 1 + (N - 1))) := by
    refine hB (N - 1) 1 (fun i => v (a + 1 + i)) (dist (v (a + 2)) (v (a + 3)))
      (dist (v (a + 2)) (v (a + 4))) (by omega) ?_ ?_ ?_ ?_ ?_
    · intro i j k hij hjk hk
      exact hv.ccw (a + 1 + i) (a + 1 + j) (a + 1 + k) (by omega) (by omega) (by omega)
    · intro j hj
      exact eq_of_rk_eq (hS _ _ (by omega) (by omega)) (hS _ _ (by omega) (by omega))
        (by
          have r1 := runX (a + 1 + j) (a + 1 + (j + 1)) (by omega) (by omega) (by omega)
            (by omega)
          have r2 := run (a + 2) (a + 3) (by omega) (by omega) (by omega)
          omega)
    · intro j hj
      exact eq_of_rk_eq (hS _ _ (by omega) (by omega)) (hS _ _ (by omega) (by omega))
        (by
          have r1 := runX (a + 1 + j) (a + 1 + (j + 2)) (by omega) (by omega) (by omega)
            (by omega)
          have r2 := run (a + 2) (a + 4) (by omega) (by omega) (by omega)
          omega)
    · show dist (v (a + 1 + (1 + 1))) (v (a + 1 + (N - 1 + 1))) =
        dist (v (a + 1 + 1)) (v (a + 1 + (N - 1)))
      exact eq_of_rk_eq (hS _ _ (by omega) (by omega)) (hS _ _ (by omega) (by omega))
        (by
          have r1 := pat (a + 1 + (1 + 1)) (a + 1 + (N - 1 + 1)) (by omega) (by omega)
            (by omega) (by omega) (by omega) (by omega)
          have r2 := run (a + 1 + 1) (a + 1 + (N - 1)) (by omega) (by omega) (by omega)
          omega)
    · show dist (v (a + 1 + (1 + 2))) (v (a + 1 + (N - 1 + 1))) =
        dist (v (a + 1 + (1 + 1))) (v (a + 1 + (N - 1)))
      have e1 : a + 1 + (1 + 2) = a + 4 := by omega
      have e2 : a + 1 + (N - 1 + 1) = a + N + 1 := by omega
      rw [e1, e2]
      exact eq_of_rk_eq (hS _ _ (by omega) (by omega)) (hS _ _ (by omega) (by omega))
        (by
          have r2 := run (a + 1 + (1 + 1)) (a + 1 + (N - 1)) (by omega) (by omega) (by omega)
          omega)

  have b0 := back 0 (by omega)
  have r1 := pat (a + 1 + (0 + 1)) (a + 1 + (N - 1 + 1)) (by omega) (by omega) (by omega)
    (by omega) (by omega) (by omega)
  have e0 : a + 1 + 0 = a + 1 := by omega
  have e1 : a + 1 + (N - 1) = a + N := by omega
  rw [e0, e1, h3] at b0
  rw [b0] at r1
  omega

theorem triple_false (hRun : RunLemma) (hF : ExtendFront) (hB : ExtendBack) {N : ℕ}
    {v : ℕ → Pt} (hv : CcwPolygon (2 * N) v) (hN : 4 ≤ N) (S : Finset ℝ)
    (hS : ∀ i j, i < j → j < i + 2 * N → dist (v i) (v j) ∈ S) (hcard : S.card ≤ N) {a : ℕ}
    {D : ℝ} (hmax : ∀ i j, i < j → j < i + 2 * N → dist (v i) (v j) ≤ D)
    (h1 : dist (v (a + 1)) (v (a + N + 2)) = D) (h3 : dist (v (a + 1)) (v (a + N)) = D) :
    False := by
  obtain ⟨hb, -, -⟩ := triple_second hv hN S hS hcard hmax h1 h3
  rcases hb with hII | hI
  · exact triple_caseII hRun hF hB hv hN S hS hcard hmax h1 h3 hII
  · exact triple_caseI hRun hv hN S hS hcard hmax h1 h3 hI

theorem no_triple_of_geo (hRun : RunLemma) (hF : ExtendFront) (hB : ExtendBack) :
    ∀ (N : ℕ) (v : ℕ → Pt), CcwPolygon (2 * N) v → 4 ≤ N → ∀ S : Finset ℝ,
      (∀ i j, i < j → j < i + 2 * N → dist (v i) (v j) ∈ S) → S.card ≤ N →
      (∀ i j, dist (v i) (v j) ≤ dist (v 0) (v (N + 1))) →
      dist (v 2) (v (N + 1)) < dist (v 0) (v (N + 1)) ∧
      dist (v 0) (v (N - 1)) < dist (v 0) (v (N + 1)) := by
  intro N v hv hN S hS hcard hmax
  have hmax' : ∀ i j, i < j → j < i + 2 * N → dist (v i) (v j) ≤ dist (v 0) (v (N + 1)) :=
    fun i j _ _ => hmax i j
  constructor
  · by_contra hcon
    have h2 : dist (v 2) (v (N + 1)) = dist (v 0) (v (N + 1)) :=
      le_antisymm (hmax _ _) (not_lt.mp hcon)
    have e1 : v (N + N + 2) = v 2 := by
      have e : N + N + 2 = 2 + 2 * N := by omega
      rw [e, hv.per]
    have e2 : v (N + N) = v 0 := by
      have e : N + N = 0 + 2 * N := by omega
      rw [e, hv.per]
    exact triple_false hRun hF hB hv hN S hS hcard (a := N) hmax'
      (by
        rw [e1, dist_comm (v (N + 1)) (v 2)]
        exact h2)
      (by rw [e2, dist_comm (v (N + 1)) (v 0)])
  · by_contra hcon
    have h2 : dist (v 0) (v (N - 1)) = dist (v 0) (v (N + 1)) :=
      le_antisymm (hmax _ _) (not_lt.mp hcon)
    have e1 : v (2 * N - 1 + 1) = v 0 := by
      have e : 2 * N - 1 + 1 = 0 + 2 * N := by omega
      rw [e, hv.per]
    have e2 : v (2 * N - 1 + N + 2) = v (N + 1) := by
      have e : 2 * N - 1 + N + 2 = N + 1 + 2 * N := by omega
      rw [e, hv.per]
    have e3 : v (2 * N - 1 + N) = v (N - 1) := by
      have e : 2 * N - 1 + N = N - 1 + 2 * N := by omega
      rw [e, hv.per]
    exact triple_false hRun hF hB hv hN S hS hcard (a := 2 * N - 1) hmax'
      (by rw [e1, e2])
      (by
        rw [e1, e3]
        exact h2)

theorem M_of_geo_and_two_parts (hRun : RunLemma) (hF : ExtendFront) (hB : ExtendBack)
    (cap_run : ∀ (N : ℕ) (v : ℕ → Pt), CcwPolygon (2 * N) v → 4 ≤ N → ∀ S : Finset ℝ,
      (∀ i j, i < j → j < i + 2 * N → dist (v i) (v j) ∈ S) → S.card ≤ N →
      (∀ i j, dist (v i) (v j) ≤ dist (v 0) (v (N + 1))) →
      dist (v 2) (v (N + 1)) < dist (v 0) (v (N + 1)) →
      dist (v 0) (v (N - 1)) < dist (v 0) (v (N + 1)) →
      (∀ i, i ≤ N → dist (v i) (v (i + 1)) = dist (v 0) (v 1)) ∧
      (∀ i, i + 1 ≤ N → dist (v i) (v (i + 2)) = dist (v 0) (v 2)))
    (far_vertices : ∀ (N : ℕ) (v : ℕ → Pt), CcwPolygon (2 * N) v → 4 ≤ N → ∀ S : Finset ℝ,
      (∀ i j, i < j → j < i + 2 * N → dist (v i) (v j) ∈ S) → S.card ≤ N →
      (∀ i j, dist (v i) (v j) ≤ dist (v 0) (v (N + 1))) →
      (∀ i, i ≤ N → dist (v i) (v (i + 1)) = dist (v 0) (v 1)) →
      (∀ i, i + 1 ≤ N → dist (v i) (v (i + 2)) = dist (v 0) (v 2)) →
      ∃ g : ℕ, ∃ s t : ℝ, N + 2 ≤ g ∧ g ≤ 2 * N ∧
        (∀ i, g ≤ i → i + 1 < g + 2 * N → dist (v i) (v (i + 1)) = s) ∧
        (∀ i, g ≤ i → i + 2 < g + 2 * N → dist (v i) (v (i + 2)) = t)) : M :=
  M_of_three_parts (no_triple_of_geo hRun hF hB) cap_run far_vertices

end E101

namespace E51

open scoped Classical

theorem geo_dist_eq_iff (p q p' q' : Pt) :
    dist p q = dist p' q' ↔
      (p 0 - q 0) ^ 2 + (p 1 - q 1) ^ 2 = (p' 0 - q' 0) ^ 2 + (p' 1 - q' 1) ^ 2 := by
  rw [← ec_dist_sq, ← ec_dist_sq]
  constructor
  · intro h
    rw [h]
  · intro h
    have h1 : |dist p q| = |dist p' q'| := (sq_eq_sq_iff_abs_eq_abs _ _).mp h
    rwa [abs_of_nonneg dist_nonneg, abs_of_nonneg dist_nonneg] at h1

theorem geo_dist_lt_iff (p q p' q' : Pt) :
    dist p q < dist p' q' ↔
      (p 0 - q 0) ^ 2 + (p 1 - q 1) ^ 2 < (p' 0 - q' 0) ^ 2 + (p' 1 - q' 1) ^ 2 := by
  rw [← ec_dist_sq, ← ec_dist_sq, sq_lt_sq, abs_of_nonneg dist_nonneg,
    abs_of_nonneg dist_nonneg]

theorem geo_cross (a b c : Pt) :
    cross2 (b - a) (c - a) = (b 0 - a 0) * (c 1 - a 1) - (b 1 - a 1) * (c 0 - a 0) := by
  simp only [cross2, PiLp.sub_apply]

theorem geo_pos_eq_of_sq_eq {x y : ℝ} (hx : 0 < x) (hy : 0 < y) (h : x ^ 2 = y ^ 2) : x = y := by
  have hprod : (x - y) * (x + y) = 0 := by linear_combination h
  rcases mul_eq_zero.mp hprod with h1 | h1
  · linarith
  · linarith

theorem geo_sq_pos_of_cross {u0 u1 a0 a1 : ℝ} (h : 0 < u0 * a1 - u1 * a0) :
    0 < u0 ^ 2 + u1 ^ 2 := by
  by_contra hneg
  have e0 : u0 = 0 := by nlinarith [sq_nonneg u0, sq_nonneg u1]
  have e1 : u1 = 0 := by nlinarith [sq_nonneg u0, sq_nonneg u1]
  rw [e0, e1] at h
  simp at h

theorem geo_G_real {a0 a1 b0 b1 p0 p1 q0 q1 : ℝ}
    (h1 : (p0 - a0) ^ 2 + (p1 - a1) ^ 2 = (q0 - a0) ^ 2 + (q1 - a1) ^ 2)
    (h2 : (p0 - b0) ^ 2 + (p1 - b1) ^ 2 = (q0 - b0) ^ 2 + (q1 - b1) ^ 2)
    (hp : 0 < (b0 - a0) * (p1 - a1) - (b1 - a1) * (p0 - a0))
    (hq : 0 < (b0 - a0) * (q1 - a1) - (b1 - a1) * (q0 - a0)) : p0 = q0 ∧ p1 = q1 := by
  have hdot : (b0 - a0) * (p0 - a0) + (b1 - a1) * (p1 - a1)
      = (b0 - a0) * (q0 - a0) + (b1 - a1) * (q1 - a1) := by
    linear_combination (h1 - h2) / 2
  have hsq : ((b0 - a0) * (p1 - a1) - (b1 - a1) * (p0 - a0)) ^ 2
      = ((b0 - a0) * (q1 - a1) - (b1 - a1) * (q0 - a0)) ^ 2 := by
    linear_combination ((b0 - a0) ^ 2 + (b1 - a1) ^ 2) * h1
      - ((b0 - a0) * (p0 - a0) + (b1 - a1) * (p1 - a1) + (b0 - a0) * (q0 - a0)
        + (b1 - a1) * (q1 - a1)) * hdot
  have hc := geo_pos_eq_of_sq_eq hp hq hsq
  have hu := geo_sq_pos_of_cross hp
  have k0 : ((b0 - a0) ^ 2 + (b1 - a1) ^ 2) * (p0 - q0) = 0 := by
    linear_combination (b0 - a0) * hdot - (b1 - a1) * hc
  have k1 : ((b0 - a0) ^ 2 + (b1 - a1) ^ 2) * (p1 - q1) = 0 := by
    linear_combination (b1 - a1) * hdot + (b0 - a0) * hc
  constructor
  · rcases mul_eq_zero.mp k0 with h | h
    · linarith
    · linarith
  · rcases mul_eq_zero.mp k1 with h | h
    · linarith
    · linarith

theorem geo_two_dist_side {a b p q : Pt} (h1 : dist p a = dist q a) (h2 : dist p b = dist q b)
    (hp : 0 < cross2 (b - a) (p - a)) (hq : 0 < cross2 (b - a) (q - a)) : p = q := by
  have h1' := (geo_dist_eq_iff _ _ _ _).mp h1
  have h2' := (geo_dist_eq_iff _ _ _ _).mp h2
  rw [geo_cross] at hp hq
  obtain ⟨e0, e1⟩ := geo_G_real h1' h2' hp hq
  exact pt_ext e0 e1

theorem geo_trapezoid_rel {u0 u1 a0 a1 d0 d1 P0 P1 : ℝ}
    (h0 : 0 < u0 * a1 - u1 * a0) (h3 : 0 < u0 * d1 - u1 * d0)
    (hs : a0 ^ 2 + a1 ^ 2 = (u0 - d0) ^ 2 + (u1 - d1) ^ 2)
    (hd : (a0 - u0) ^ 2 + (a1 - u1) ^ 2 = d0 ^ 2 + d1 ^ 2)
    (hp : P0 ^ 2 + P1 ^ 2 = (P0 - u0) ^ 2 + (P1 - u1) ^ 2) :
    (P0 - a0) ^ 2 + (P1 - a1) ^ 2 = (P0 - d0) ^ 2 + (P1 - d1) ^ 2 := by
  have hsum : u0 * a0 + u1 * a1 + (u0 * d0 + u1 * d1) = u0 ^ 2 + u1 ^ 2 := by
    linear_combination (hs - hd) / 2
  have hsq : (u0 * a1 - u1 * a0) ^ 2 = (u0 * d1 - u1 * d0) ^ 2 := by
    linear_combination (u0 ^ 2 + u1 ^ 2) * hd
      + (u0 ^ 2 + u1 ^ 2 - (u0 * a0 + u1 * a1 - (u0 * d0 + u1 * d1))) * hsum
  have hc := geo_pos_eq_of_sq_eq h0 h3 hsq
  have hu := geo_sq_pos_of_cross h0
  have key : (u0 ^ 2 + u1 ^ 2) *
      ((P0 - a0) ^ 2 + (P1 - a1) ^ 2 - ((P0 - d0) ^ 2 + (P1 - d1) ^ 2)) = 0 := by
    linear_combination (u0 ^ 2 + u1 ^ 2) * hd + (u0 ^ 2 + u1 ^ 2) * hsum
      - (u0 * a0 + u1 * a1 - (u0 * d0 + u1 * d1)) * hp - 2 * (u0 * P1 - u1 * P0) * hc
  rcases mul_eq_zero.mp key with h | h
  · linarith
  · linarith

theorem geo_trapezoid_bisector {q0 q1 q2 q3 p : Pt}
    (h0 : 0 < cross2 (q2 - q1) (q0 - q1)) (h3 : 0 < cross2 (q2 - q1) (q3 - q1))
    (hs : dist q0 q1 = dist q2 q3) (hd : dist q0 q2 = dist q1 q3)
    (hp : dist p q1 = dist p q2) : dist p q0 = dist p q3 := by
  have hs' := (geo_dist_eq_iff _ _ _ _).mp hs
  have hd' := (geo_dist_eq_iff _ _ _ _).mp hd
  have hp' := (geo_dist_eq_iff _ _ _ _).mp hp
  rw [geo_cross] at h0 h3
  rw [geo_dist_eq_iff]
  have key := geo_trapezoid_rel (P0 := p 0 - q1 0) (P1 := p 1 - q1 1) h0 h3
    (by linear_combination hs') (by linear_combination hd') (by linear_combination hp')
  linear_combination key

theorem geo_pentagon_dots {b0 b1 e0 e1 a0 a1 f0 f1 : ℝ}
    (h1 : b0 ^ 2 + b1 ^ 2 = e0 ^ 2 + e1 ^ 2)
    (h2 : a0 ^ 2 + a1 ^ 2 = f0 ^ 2 + f1 ^ 2)
    (h3 : (a0 - e0) ^ 2 + (a1 - e1) ^ 2 = (f0 - b0) ^ 2 + (f1 - b1) ^ 2)
    (sace : 0 < e0 * a1 - e1 * a0) (sbcf : 0 < f0 * b1 - f1 * b0) :
    a0 * e0 + a1 * e1 = f0 * b0 + f1 * b1 ∧ a0 * b0 + a1 * b1 = f0 * e0 + f1 * e1 := by
  have hp : a0 * e0 + a1 * e1 = f0 * b0 + f1 * b1 := by
    linear_combination (1 / 2 : ℝ) * h2 - (1 / 2 : ℝ) * h1 - (1 / 2 : ℝ) * h3
  have hq2 : (e0 * a1 - e1 * a0) ^ 2 = (f0 * b1 - f1 * b0) ^ 2 := by
    linear_combination (e0 ^ 2 + e1 ^ 2) * h2 - (f0 ^ 2 + f1 ^ 2) * h1
      - (a0 * e0 + a1 * e1 + f0 * b0 + f1 * b1) * hp
  have hq : e0 * a1 - e1 * a0 = f0 * b1 - f1 * b0 := geo_pos_eq_of_sq_eq sace sbcf hq2
  have hb : 0 < b0 ^ 2 + b1 ^ 2 := by
    have h := geo_sq_pos_of_cross (u0 := b1) (u1 := b0) (a0 := f1) (a1 := f0) (by linarith)
    linarith
  have K1' : (b0 ^ 2 + b1 ^ 2) * (a0 * b0 + a1 * b1 - (f0 * e0 + f1 * e1)) = 0 := by
    linear_combination (a0 * b0 + a1 * b1) * h1 + (e0 * b0 + e1 * b1) * hp
      + (e0 * b1 - e1 * b0) * hq
  have hz := (mul_eq_zero.mp K1').resolve_left hb.ne'
  exact ⟨hp, by linear_combination hz⟩

theorem geo_pentagon_far {b0 b1 e0 e1 a0 a1 f0 f1 : ℝ}
    (h1 : b0 ^ 2 + b1 ^ 2 = e0 ^ 2 + e1 ^ 2)
    (hp : a0 * e0 + a1 * e1 = f0 * b0 + f1 * b1)
    (K1 : a0 * b0 + a1 * b1 = f0 * e0 + f1 * e1)
    (hab : (a0 - b0) ^ 2 + (a1 - b1) ^ 2 = a0 ^ 2 + a1 ^ 2)
    (sbce : 0 < e0 * b1 - e1 * b0)
    (sabe : 0 < (b0 - a0) * (e1 - a1) - (b1 - a1) * (e0 - a0))
    (saef : 0 < (e0 - a0) * (f1 - a1) - (e1 - a1) * (f0 - a0)) :
    (f0 - a0) ^ 2 + (f1 - a1) ^ 2 < b0 ^ 2 + b1 ^ 2 ∧
      4 * ((f0 - a0) ^ 2 + (f1 - a1) ^ 2) < (e0 - b0) ^ 2 + (e1 - b1) ^ 2 := by
  have hd : 0 < (e0 - b0) ^ 2 + (e1 - b1) ^ 2 :=
    geo_sq_pos_of_cross (u0 := e0 - b0) (u1 := e1 - b1) (a0 := b0) (a1 := b1) (by linarith)
  have hY : b0 * e1 - b1 * e0 < 0 := by linarith only [sbce]
  have hpar' : ((f0 - a0) * (e1 - b1) - (f1 - a1) * (e0 - b0)) *
      (2 * (b0 * e1 - b1 * e0)) = 0 := by
    linear_combination (-((e0 - b0) ^ 2 + (e1 - b1) ^ 2)) * K1
      - ((e0 - b0) ^ 2 + (e1 - b1) ^ 2) * hp
      + ((f0 - a0) * (e0 - b0) + (f1 - a1) * (e1 - b1)) * h1
  have hpar : (f0 - a0) * (e1 - b1) - (f1 - a1) * (e0 - b0) = 0 := by
    have h2Y : 2 * (b0 * e1 - b1 * e0) ≠ 0 := by
      intro h
      linarith only [h, hY]
    exact (mul_eq_zero.mp hpar').resolve_right h2Y
  have hxd : (f0 - a0) * (e0 - b0) + (f1 - a1) * (e1 - b1)
      = -2 * (a0 * (e0 - b0) + a1 * (e1 - b1)) := by
    linear_combination (-1 : ℝ) * K1 + hp
  have hid16 : ((e0 - a0) * (f1 - a1) - (e1 - a1) * (f0 - a0)) *
      ((e0 - b0) ^ 2 + (e1 - b1) ^ 2)
      = ((b0 - a0) * (e1 - a1) - (b1 - a1) * (e0 - a0)) *
        (-2 * (a0 * (e0 - b0) + a1 * (e1 - b1))) := by
    linear_combination ((b0 - a0) * (e1 - a1) - (b1 - a1) * (e0 - a0)) * hxd
      - ((e0 - a0) * (e0 - b0) + (e1 - a1) * (e1 - b1)) * hpar
  have had : a0 * (e0 - b0) + a1 * (e1 - b1) < 0 := by
    by_contra hcon
    have hcon' : 0 ≤ a0 * (e0 - b0) + a1 * (e1 - b1) := not_lt.mp hcon
    have hpos := mul_pos saef hd
    have hnn := mul_nonneg sabe.le hcon'
    linarith only [hpos, hnn, hid16]
  have hG : ((e0 - b0) ^ 2 + (e1 - b1) ^ 2) *
      (4 * (a0 * (e0 - b0) + a1 * (e1 - b1)) + ((e0 - b0) ^ 2 + (e1 - b1) ^ 2))
      = 4 * ((b0 * e1 - b1 * e0) *
        (2 * (a0 * (e1 - b1) - a1 * (e0 - b0)) - (b0 * e1 - b1 * e0))) := by
    linear_combination (-4 * (a0 * (e0 - b0) + a1 * (e1 - b1))
        - (b0 ^ 2 + b1 ^ 2 - e0 ^ 2 - e1 ^ 2) - 2 * ((e0 - b0) ^ 2 + (e1 - b1) ^ 2)) * h1
      + 4 * ((e0 - b0) ^ 2 + (e1 - b1) ^ 2) * hab
  have h2XY : 2 * (a0 * (e1 - b1) - a1 * (e0 - b0)) - (b0 * e1 - b1 * e0) < 0 := by
    linarith only [sabe, hY]
  have hlow : 0 < 4 * (a0 * (e0 - b0) + a1 * (e1 - b1))
      + ((e0 - b0) ^ 2 + (e1 - b1) ^ 2) := by
    by_contra hcon
    have hcon' : 4 * (a0 * (e0 - b0) + a1 * (e1 - b1))
        + ((e0 - b0) ^ 2 + (e1 - b1) ^ 2) ≤ 0 := not_lt.mp hcon
    have hYpos := mul_pos_of_neg_of_neg hY h2XY
    have hle := mul_nonneg hd.le (neg_nonneg.mpr hcon')
    linarith only [hYpos, hle, hG]
  have h16 : 16 * (a0 * (e0 - b0) + a1 * (e1 - b1)) ^ 2
      < ((e0 - b0) ^ 2 + (e1 - b1) ^ 2) ^ 2 := by
    have hup : 0 < ((e0 - b0) ^ 2 + (e1 - b1) ^ 2)
        - 4 * (a0 * (e0 - b0) + a1 * (e1 - b1)) := by linarith only [had, hd]
    have hprod2 := mul_pos hlow hup
    linarith only [hprod2]
  have hx2 : ((f0 - a0) ^ 2 + (f1 - a1) ^ 2) * ((e0 - b0) ^ 2 + (e1 - b1) ^ 2)
      = 4 * (a0 * (e0 - b0) + a1 * (e1 - b1)) ^ 2 := by
    linear_combination ((f0 - a0) * (e0 - b0) + (f1 - a1) * (e1 - b1)
        - 2 * (a0 * (e0 - b0) + a1 * (e1 - b1))) * hxd
      + ((f0 - a0) * (e1 - b1) - (f1 - a1) * (e0 - b0)) * hpar
  have hC2b : 4 * ((f0 - a0) ^ 2 + (f1 - a1) ^ 2) < (e0 - b0) ^ 2 + (e1 - b1) ^ 2 := by
    by_contra hcon
    have hcon' := not_lt.mp hcon
    have hmul := mul_le_mul_of_nonneg_right hcon' hd.le
    linarith only [hmul, hx2, h16]
  have hdm : (e0 - b0) ^ 2 + (e1 - b1) ^ 2 + ((e0 + b0) ^ 2 + (e1 + b1) ^ 2)
      = 4 * (b0 ^ 2 + b1 ^ 2) := by
    linear_combination (-2 : ℝ) * h1
  have hC2a : (f0 - a0) ^ 2 + (f1 - a1) ^ 2 < b0 ^ 2 + b1 ^ 2 := by
    linarith only [hC2b, hdm, sq_nonneg (e0 + b0), sq_nonneg (e1 + b1)]
  exact ⟨hC2a, hC2b⟩

theorem geo_lemma_V_eq {x b0 b1 b2 y : Pt}
    (hy : 0 < cross2 (b1 - b0) (y - b0)) (hx : 0 < cross2 (b2 - b1) (x - b1))
    (h1 : dist b0 b1 = dist b1 b2) (h2 : dist x b1 = dist y b1) (h3 : dist x b2 = dist y b0) :
    dist x b0 = dist y b2 := by
  have h1' := (geo_dist_eq_iff _ _ _ _).mp h1
  have h2' := (geo_dist_eq_iff _ _ _ _).mp h2
  have h3' := (geo_dist_eq_iff _ _ _ _).mp h3
  rw [geo_cross] at hy hx
  have e1 : (b0 0 - b1 0) ^ 2 + (b0 1 - b1 1) ^ 2
      = (b2 0 - b1 0) ^ 2 + (b2 1 - b1 1) ^ 2 := by
    linear_combination h1'
  have e3 : (x 0 - b1 0 - (b2 0 - b1 0)) ^ 2 + (x 1 - b1 1 - (b2 1 - b1 1)) ^ 2
      = (y 0 - b1 0 - (b0 0 - b1 0)) ^ 2 + (y 1 - b1 1 - (b0 1 - b1 1)) ^ 2 := by
    linear_combination h3'
  have sy : 0 < (y 0 - b1 0) * (b0 1 - b1 1) - (y 1 - b1 1) * (b0 0 - b1 0) := by linarith
  obtain ⟨_, K1⟩ := geo_pentagon_dots e1 h2' e3 hx sy
  rw [geo_dist_eq_iff]
  linear_combination h2' + e1 - 2 * K1

theorem geo_lemma_V_lt {x b0 b1 b2 y : Pt}
    (hb : 0 < cross2 (b1 - b0) (b2 - b0))
    (hy : 0 < cross2 (b1 - b0) (y - b0)) (hx : 0 < cross2 (b2 - b1) (x - b1))
    (hx2 : 0 < cross2 (b2 - b0) (x - b0)) (hyx : 0 < cross2 (y - b2) (x - b2))
    (h1 : dist b0 b1 = dist b1 b2) (h2 : dist x b1 = dist y b1) (h3 : dist x b2 = dist y b0)
    (h4 : dist x b0 = dist x b1) : dist x y < dist b0 b1 := by
  have h1' := (geo_dist_eq_iff _ _ _ _).mp h1
  have h2' := (geo_dist_eq_iff _ _ _ _).mp h2
  have h3' := (geo_dist_eq_iff _ _ _ _).mp h3
  have h4' := (geo_dist_eq_iff _ _ _ _).mp h4
  rw [geo_cross] at hb hy hx hx2 hyx
  have e1 : (b0 0 - b1 0) ^ 2 + (b0 1 - b1 1) ^ 2
      = (b2 0 - b1 0) ^ 2 + (b2 1 - b1 1) ^ 2 := by
    linear_combination h1'
  have e3 : (x 0 - b1 0 - (b2 0 - b1 0)) ^ 2 + (x 1 - b1 1 - (b2 1 - b1 1)) ^ 2
      = (y 0 - b1 0 - (b0 0 - b1 0)) ^ 2 + (y 1 - b1 1 - (b0 1 - b1 1)) ^ 2 := by
    linear_combination h3'
  have e4 : (x 0 - b1 0 - (b0 0 - b1 0)) ^ 2 + (x 1 - b1 1 - (b0 1 - b1 1)) ^ 2
      = (x 0 - b1 0) ^ 2 + (x 1 - b1 1) ^ 2 := by
    linear_combination h4'
  have sy : 0 < (y 0 - b1 0) * (b0 1 - b1 1) - (y 1 - b1 1) * (b0 0 - b1 0) := by linarith
  have sb : 0 < (b2 0 - b1 0) * (b0 1 - b1 1) - (b2 1 - b1 1) * (b0 0 - b1 0) := by linarith
  have sx2 : 0 < (b0 0 - b1 0 - (x 0 - b1 0)) * (b2 1 - b1 1 - (x 1 - b1 1))
      - (b0 1 - b1 1 - (x 1 - b1 1)) * (b2 0 - b1 0 - (x 0 - b1 0)) := by linarith
  have syx : 0 < (b2 0 - b1 0 - (x 0 - b1 0)) * (y 1 - b1 1 - (x 1 - b1 1))
      - (b2 1 - b1 1 - (x 1 - b1 1)) * (y 0 - b1 0 - (x 0 - b1 0)) := by linarith
  obtain ⟨hp, K1⟩ := geo_pentagon_dots e1 h2' e3 hx sy
  obtain ⟨m1, _⟩ := geo_pentagon_far e1 hp K1 e4 sb sx2 syx
  rw [geo_dist_lt_iff]
  linarith

theorem geo_lemma_V {w : ℕ → Pt} {i0 i1 i2 i3 i4 : ℕ} (h01 : i0 < i1) (h12 : i1 < i2)
    (h23 : i2 < i3) (h34 : i3 < i4)
    (hw : ∀ i j l, i0 ≤ i → i < j → j < l → l ≤ i4 → 0 < cross2 (w j - w i) (w l - w i))
    (h1 : dist (w i1) (w i2) = dist (w i2) (w i3))
    (h2 : dist (w i0) (w i2) = dist (w i4) (w i2))
    (h3 : dist (w i0) (w i3) = dist (w i4) (w i1)) :
    dist (w i0) (w i1) = dist (w i4) (w i3) ∧
    (dist (w i0) (w i1) = dist (w i0) (w i2) → dist (w i0) (w i4) < dist (w i1) (w i2)) := by
  have hy : 0 < cross2 (w i2 - w i1) (w i4 - w i1) :=
    hw i1 i2 i4 (by omega) h12 (by omega) le_rfl
  have hx : 0 < cross2 (w i3 - w i2) (w i0 - w i2) := by
    rw [cross2_cyc]
    exact hw i0 i2 i3 le_rfl (by omega) h23 (by omega)
  refine ⟨geo_lemma_V_eq hy hx h1 h2 h3, fun h4 => ?_⟩
  have hb : 0 < cross2 (w i2 - w i1) (w i3 - w i1) := hw i1 i2 i3 (by omega) h12 h23 (by omega)
  have hx2 : 0 < cross2 (w i3 - w i1) (w i0 - w i1) := by
    rw [cross2_cyc]
    exact hw i0 i1 i3 le_rfl h01 (by omega) (by omega)
  have hyx : 0 < cross2 (w i4 - w i3) (w i0 - w i3) := by
    rw [cross2_cyc]
    exact hw i0 i3 i4 le_rfl (by omega) h34 le_rfl
  exact geo_lemma_V_lt hb hy hx hx2 hyx h1 h2 h3 h4

def geo_Rot (p q t0 t1 : ℝ) (x y : Pt) : Prop :=
  y 0 = p * x 0 - q * x 1 + t0 ∧ y 1 = q * x 0 + p * x 1 + t1

theorem geo_rot_dist_real {p q t0 t1 a0 a1 a0' a1' b0 b1 b0' b1' : ℝ} (hpq : p ^ 2 + q ^ 2 = 1)
    (ha0 : a0' = p * a0 - q * a1 + t0) (ha1 : a1' = q * a0 + p * a1 + t1)
    (hb0 : b0' = p * b0 - q * b1 + t0) (hb1 : b1' = q * b0 + p * b1 + t1) :
    (a0' - b0') ^ 2 + (a1' - b1') ^ 2 = (a0 - b0) ^ 2 + (a1 - b1) ^ 2 := by
  subst ha0 ha1 hb0 hb1
  linear_combination ((a0 - b0) ^ 2 + (a1 - b1) ^ 2) * hpq

theorem geo_rot_dist {p q t0 t1 : ℝ} (hpq : p ^ 2 + q ^ 2 = 1) {x x' y y' : Pt}
    (hx : geo_Rot p q t0 t1 x x') (hy : geo_Rot p q t0 t1 y y') : dist x' y' = dist x y := by
  rw [geo_dist_eq_iff]
  exact geo_rot_dist_real hpq hx.1 hx.2 hy.1 hy.2

theorem geo_rot_ext_real {p q t0 t1 a0 a1 a0' a1' b0 b1 b0' b1' z0 z1 w0 w1 : ℝ}
    (hpq : p ^ 2 + q ^ 2 = 1)
    (ha0 : a0' = p * a0 - q * a1 + t0) (ha1 : a1' = q * a0 + p * a1 + t1)
    (hb0 : b0' = p * b0 - q * b1 + t0) (hb1 : b1' = q * b0 + p * b1 + t1)
    (h1 : (w0 - a0') ^ 2 + (w1 - a1') ^ 2 = (z0 - a0) ^ 2 + (z1 - a1) ^ 2)
    (h2 : (w0 - b0') ^ 2 + (w1 - b1') ^ 2 = (z0 - b0) ^ 2 + (z1 - b1) ^ 2)
    (hs : 0 < (b0 - a0) * (z1 - a1) - (b1 - a1) * (z0 - a0))
    (hs' : 0 < (b0' - a0') * (w1 - a1') - (b1' - a1') * (w0 - a0')) :
    w0 = p * z0 - q * z1 + t0 ∧ w1 = q * z0 + p * z1 + t1 := by
  subst ha0 ha1 hb0 hb1
  refine geo_G_real (a0 := p * a0 - q * a1 + t0) (a1 := q * a0 + p * a1 + t1)
    (b0 := p * b0 - q * b1 + t0) (b1 := q * b0 + p * b1 + t1) ?_ ?_ hs' ?_
  · linear_combination h1 - ((z0 - a0) ^ 2 + (z1 - a1) ^ 2) * hpq
  · linear_combination h2 - ((z0 - b0) ^ 2 + (z1 - b1) ^ 2) * hpq
  · have e : (p * b0 - q * b1 + t0 - (p * a0 - q * a1 + t0)) *
          (q * z0 + p * z1 + t1 - (q * a0 + p * a1 + t1)) -
        (q * b0 + p * b1 + t1 - (q * a0 + p * a1 + t1)) *
          (p * z0 - q * z1 + t0 - (p * a0 - q * a1 + t0))
        = (b0 - a0) * (z1 - a1) - (b1 - a1) * (z0 - a0) := by
      linear_combination ((b0 - a0) * (z1 - a1) - (b1 - a1) * (z0 - a0)) * hpq
    rw [e]
    exact hs

theorem geo_rot_ext {p q t0 t1 : ℝ} (hpq : p ^ 2 + q ^ 2 = 1) {x0 x1 y0 y1 z z' : Pt}
    (hx : geo_Rot p q t0 t1 x0 x1) (hy : geo_Rot p q t0 t1 y0 y1)
    (h1 : dist z' x1 = dist z x0) (h2 : dist z' y1 = dist z y0)
    (hs : 0 < cross2 (y0 - x0) (z - x0)) (hs' : 0 < cross2 (y1 - x1) (z' - x1)) :
    geo_Rot p q t0 t1 z z' := by
  have h1' := (geo_dist_eq_iff _ _ _ _).mp h1
  have h2' := (geo_dist_eq_iff _ _ _ _).mp h2
  rw [geo_cross] at hs hs'
  exact geo_rot_ext_real hpq hx.1 hx.2 hy.1 hy.2 h1' h2' hs hs'

theorem geo_rot_three {A B C : Pt} (h : dist A B = dist B C)
    (hc : 0 < cross2 (B - A) (C - A)) :
    ∃ p q t0 t1 : ℝ, 0 < q ∧ p ^ 2 + q ^ 2 = 1 ∧ geo_Rot p q t0 t1 A B ∧
      geo_Rot p q t0 t1 B C := by
  have h' := (geo_dist_eq_iff _ _ _ _).mp h
  rw [geo_cross] at hc
  have hn : 0 < (B 0 - A 0) ^ 2 + (B 1 - A 1) ^ 2 := geo_sq_pos_of_cross hc
  obtain ⟨p, hp⟩ : ∃ p : ℝ, p * ((B 0 - A 0) ^ 2 + (B 1 - A 1) ^ 2)
      = (B 0 - A 0) * (C 0 - B 0) + (B 1 - A 1) * (C 1 - B 1) :=
    ⟨_, div_mul_cancel₀ _ hn.ne'⟩
  obtain ⟨q, hq⟩ : ∃ q : ℝ, q * ((B 0 - A 0) ^ 2 + (B 1 - A 1) ^ 2)
      = (B 0 - A 0) * (C 1 - B 1) - (B 1 - A 1) * (C 0 - B 0) :=
    ⟨_, div_mul_cancel₀ _ hn.ne'⟩
  have hqpos : 0 < q := by
    by_contra hcon
    have h1 := mul_nonpos_of_nonpos_of_nonneg (not_lt.mp hcon) hn.le
    have h2 : (B 0 - A 0) * (C 1 - B 1) - (B 1 - A 1) * (C 0 - B 0)
        = (B 0 - A 0) * (C 1 - A 1) - (B 1 - A 1) * (C 0 - A 0) := by ring
    linarith
  have hpq : p ^ 2 + q ^ 2 = 1 := by
    have k : ((B 0 - A 0) ^ 2 + (B 1 - A 1) ^ 2) ^ 2 * (p ^ 2 + q ^ 2 - 1) = 0 := by
      linear_combination
        (p * ((B 0 - A 0) ^ 2 + (B 1 - A 1) ^ 2)
          + ((B 0 - A 0) * (C 0 - B 0) + (B 1 - A 1) * (C 1 - B 1))) * hp
        + (q * ((B 0 - A 0) ^ 2 + (B 1 - A 1) ^ 2)
          + ((B 0 - A 0) * (C 1 - B 1) - (B 1 - A 1) * (C 0 - B 0))) * hq
        - ((B 0 - A 0) ^ 2 + (B 1 - A 1) ^ 2) * h'
    rcases mul_eq_zero.mp k with h1 | h1
    · have := pow_eq_zero_iff (two_ne_zero) |>.mp h1
      linarith
    · linarith
  refine ⟨p, q, B 0 - (p * A 0 - q * A 1), B 1 - (q * A 0 + p * A 1), hqpos, hpq, ⟨?_, ?_⟩,
    ⟨?_, ?_⟩⟩
  · ring
  · ring
  · have k : ((B 0 - A 0) ^ 2 + (B 1 - A 1) ^ 2) *
        (C 0 - (p * B 0 - q * B 1 + (B 0 - (p * A 0 - q * A 1)))) = 0 := by
      linear_combination (-(B 0 - A 0)) * hp + (B 1 - A 1) * hq
    rcases mul_eq_zero.mp k with h1 | h1
    · linarith
    · linarith
  · have k : ((B 0 - A 0) ^ 2 + (B 1 - A 1) ^ 2) *
        (C 1 - (q * B 0 + p * B 1 + (B 1 - (q * A 0 + p * A 1)))) = 0 := by
      linear_combination (-(B 0 - A 0)) * hq - (B 1 - A 1) * hp
    rcases mul_eq_zero.mp k with h1 | h1
    · linarith
    · linarith

theorem geo_run_rot {w : ℕ → Pt} {a c : ℕ} (hac : a + 2 ≤ c)
    (hw : ∀ i j l, a ≤ i → i < j → j < l → l ≤ c → 0 < cross2 (w j - w i) (w l - w i))
    {s t : ℝ} (h1 : ∀ i, a ≤ i → i + 1 ≤ c → dist (w i) (w (i + 1)) = s)
    (h2 : ∀ i, a ≤ i → i + 2 ≤ c → dist (w i) (w (i + 2)) = t) :
    ∃ p q t0 t1 : ℝ, 0 < q ∧ p ^ 2 + q ^ 2 = 1 ∧
      ∀ i, a ≤ i → i + 1 ≤ c → geo_Rot p q t0 t1 (w i) (w (i + 1)) := by
  have hAB : dist (w a) (w (a + 1)) = dist (w (a + 1)) (w (a + 2)) := by
    rw [h1 a le_rfl (by omega)]
    exact (h1 (a + 1) (by omega) (by omega)).symm
  obtain ⟨p, q, t0, t1, hq, hpq, hR0, hR1⟩ :=
    geo_rot_three hAB (hw a (a + 1) (a + 2) le_rfl (by omega) (by omega) hac)
  refine ⟨p, q, t0, t1, hq, hpq, ?_⟩
  have key : ∀ i, a ≤ i → i + 2 ≤ c → geo_Rot p q t0 t1 (w i) (w (i + 1)) ∧
      geo_Rot p q t0 t1 (w (i + 1)) (w (i + 2)) := by
    intro i hi
    induction i, hi using Nat.le_induction with
    | base => intro _; exact ⟨hR0, hR1⟩
    | succ i hi ih =>
      intro hn
      obtain ⟨r0, r1⟩ := ih (by omega)
      refine ⟨r1, ?_⟩
      have e1 : dist (w (i + 3)) (w (i + 1)) = dist (w (i + 2)) (w i) := by
        rw [dist_comm (w (i + 3)) (w (i + 1)), dist_comm (w (i + 2)) (w i),
          h2 i hi (by omega)]
        exact h2 (i + 1) (by omega) (by omega)
      have e2 : dist (w (i + 3)) (w (i + 2)) = dist (w (i + 2)) (w (i + 1)) := by
        rw [dist_comm (w (i + 3)) (w (i + 2)), dist_comm (w (i + 2)) (w (i + 1)),
          h1 (i + 1) (by omega) (by omega)]
        exact h1 (i + 2) (by omega) (by omega)
      exact geo_rot_ext hpq r0 r1 e1 e2
        (hw i (i + 1) (i + 2) hi (by omega) (by omega) (by omega))
        (hw (i + 1) (i + 2) (i + 3) (by omega) (by omega) (by omega) (by omega))
  intro i hi hic
  by_cases h : i + 2 ≤ c
  · exact (key i hi h).1
  · obtain ⟨j, rfl⟩ : ∃ j, i = j + 1 := ⟨i - 1, by omega⟩
    exact (key j (by omega) (by omega)).2

theorem geo_run_chord_shift {w : ℕ → Pt} {a c : ℕ} (hac : a + 2 ≤ c)
    (hw : ∀ i j l, a ≤ i → i < j → j < l → l ≤ c → 0 < cross2 (w j - w i) (w l - w i))
    {s t : ℝ} (h1 : ∀ i, a ≤ i → i + 1 ≤ c → dist (w i) (w (i + 1)) = s)
    (h2 : ∀ i, a ≤ i → i + 2 ≤ c → dist (w i) (w (i + 2)) = t)
    {i j : ℕ} (hi : a ≤ i) (hij : i ≤ j) (hj : j + 1 ≤ c) :
    dist (w (i + 1)) (w (j + 1)) = dist (w i) (w j) := by
  obtain ⟨p, q, t0, t1, _, hpq, hR⟩ := geo_run_rot hac hw h1 h2
  exact geo_rot_dist hpq (hR i hi (by omega)) (hR j (by omega) hj)

theorem geo_run_chord_eq {w : ℕ → Pt} {a c : ℕ} (hac : a + 2 ≤ c)
    (hw : ∀ i j l, a ≤ i → i < j → j < l → l ≤ c → 0 < cross2 (w j - w i) (w l - w i))
    {s t : ℝ} (h1 : ∀ i, a ≤ i → i + 1 ≤ c → dist (w i) (w (i + 1)) = s)
    (h2 : ∀ i, a ≤ i → i + 2 ≤ c → dist (w i) (w (i + 2)) = t)
    {i j i' j' : ℕ} (hi : a ≤ i) (hij : i ≤ j) (hj : j ≤ c) (hi' : a ≤ i') (hij' : i' ≤ j')
    (hj' : j' ≤ c) (hspan : j - i = j' - i') : dist (w i) (w j) = dist (w i') (w j') := by
  have key : ∀ d i j, a ≤ i → i ≤ j → j + d ≤ c →
      dist (w (i + d)) (w (j + d)) = dist (w i) (w j) := by
    intro d
    induction d with
    | zero => intro i j _ _ _; rfl
    | succ d ih =>
      intro i j hi hij hj
      have h3 : dist (w (i + d + 1)) (w (j + d + 1)) = dist (w (i + d)) (w (j + d)) :=
        geo_run_chord_shift hac hw h1 h2 (by omega) (by omega) (by omega)
      exact h3.trans (ih i j hi hij (by omega))
  rcases le_total i i' with h | h
  · obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le h
    have hj'' : j' = j + d := by omega
    subst hj''
    exact (key d i j hi hij hj').symm
  · obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le h
    have hj'' : j = j' + d := by omega
    subst hj''
    exact key d i' j' hi' hij' hj

theorem geo_X_a_rot {w : ℕ → Pt} {a c : ℕ}
    (hw : ∀ i j l, a ≤ i → i < j → j < l → l ≤ c → 0 < cross2 (w j - w i) (w l - w i))
    {s t : ℝ} (h1 : ∀ i, a ≤ i → i + 1 ≤ c → dist (w i) (w (i + 1)) = s)
    (h2 : ∀ i, a ≤ i → i + 2 ≤ c → dist (w i) (w (i + 2)) = t)
    {b : ℕ} (hab : a ≤ b) (hbc : b + 2 ≤ c) {z : Pt}
    (hside : 0 < cross2 (w (b + 1) - w b) (z - w b))
    (hz1 : dist z (w b) = dist (w a) (w (b + 1)))
    (hz2 : dist z (w (b + 1)) = dist (w a) (w (b + 2))) :
    ∃ p q t0 t1 : ℝ, p ^ 2 + q ^ 2 = 1 ∧ geo_Rot p q t0 t1 z (w a) ∧
      ∀ i, a ≤ i → i + 1 ≤ c → geo_Rot p q t0 t1 (w i) (w (i + 1)) := by
  obtain ⟨p, q, t0, t1, _, hpq, hR⟩ := geo_run_rot (by omega) hw h1 h2
  refine ⟨p, q, t0, t1, hpq, ?_, hR⟩
  have hc : 0 < cross2 (w (b + 2) - w (b + 1)) (w a - w (b + 1)) := by
    rw [cross2_cyc]
    exact hw a (b + 1) (b + 2) le_rfl (by omega) (by omega) hbc
  exact geo_rot_ext hpq (hR b hab (by omega)) (hR (b + 1) (by omega) (by omega)) hz1.symm
    hz2.symm hside hc

theorem geo_X_a'_rot {w : ℕ → Pt} {a c : ℕ}
    (hw : ∀ i j l, a ≤ i → i < j → j < l → l ≤ c → 0 < cross2 (w j - w i) (w l - w i))
    {s t : ℝ} (h1 : ∀ i, a ≤ i → i + 1 ≤ c → dist (w i) (w (i + 1)) = s)
    (h2 : ∀ i, a ≤ i → i + 2 ≤ c → dist (w i) (w (i + 2)) = t)
    {b : ℕ} (hab : a ≤ b) (hbc : b + 2 ≤ c) {z : Pt}
    (hside : 0 < cross2 (w (b + 2) - w (b + 1)) (z - w (b + 1)))
    (hz1 : dist z (w (b + 2)) = dist (w c) (w (b + 1)))
    (hz2 : dist z (w (b + 1)) = dist (w c) (w b)) :
    ∃ p q t0 t1 : ℝ, p ^ 2 + q ^ 2 = 1 ∧ geo_Rot p q t0 t1 (w c) z ∧
      ∀ i, a ≤ i → i + 1 ≤ c → geo_Rot p q t0 t1 (w i) (w (i + 1)) := by
  obtain ⟨p, q, t0, t1, _, hpq, hR⟩ := geo_run_rot (by omega) hw h1 h2
  refine ⟨p, q, t0, t1, hpq, ?_, hR⟩
  exact geo_rot_ext hpq (hR b hab (by omega)) (hR (b + 1) (by omega) (by omega)) hz2 hz1
    (hw b (b + 1) c hab (by omega) (by omega) le_rfl) hside

theorem geo_lemma_X_a {w : ℕ → Pt} {a c : ℕ}
    (hw : ∀ i j l, a ≤ i → i < j → j < l → l ≤ c → 0 < cross2 (w j - w i) (w l - w i))
    {s t : ℝ} (h1 : ∀ i, a ≤ i → i + 1 ≤ c → dist (w i) (w (i + 1)) = s)
    (h2 : ∀ i, a ≤ i → i + 2 ≤ c → dist (w i) (w (i + 2)) = t)
    {b : ℕ} (hab : a ≤ b) (hbc : b + 2 ≤ c) {z : Pt}
    (hside : 0 < cross2 (w (b + 1) - w b) (z - w b))
    (hz1 : dist z (w b) = dist (w a) (w (b + 1)))
    (hz2 : dist z (w (b + 1)) = dist (w a) (w (b + 2))) :
    dist z (w a) = s ∧ dist z (w (a + 1)) = t := by
  obtain ⟨p, q, t0, t1, hpq, hz, hR⟩ := geo_X_a_rot hw h1 h2 hab hbc hside hz1 hz2
  constructor
  · rw [← geo_rot_dist hpq hz (hR a le_rfl (by omega))]
    exact h1 a le_rfl (by omega)
  · rw [← geo_rot_dist hpq hz (hR (a + 1) (by omega) (by omega))]
    exact h2 a le_rfl (by omega)

theorem geo_lemma_X_a' {w : ℕ → Pt} {a c : ℕ}
    (hw : ∀ i j l, a ≤ i → i < j → j < l → l ≤ c → 0 < cross2 (w j - w i) (w l - w i))
    {s t : ℝ} (h1 : ∀ i, a ≤ i → i + 1 ≤ c → dist (w i) (w (i + 1)) = s)
    (h2 : ∀ i, a ≤ i → i + 2 ≤ c → dist (w i) (w (i + 2)) = t)
    {b : ℕ} (hab : a ≤ b) (hbc : b + 2 ≤ c) {z : Pt}
    (hside : 0 < cross2 (w (b + 2) - w (b + 1)) (z - w (b + 1)))
    (hz1 : dist z (w (b + 2)) = dist (w c) (w (b + 1)))
    (hz2 : dist z (w (b + 1)) = dist (w c) (w b)) :
    dist (w c) z = s ∧ ∀ c', c' + 1 = c → dist (w c') z = t := by
  obtain ⟨p, q, t0, t1, hpq, hz, hR⟩ := geo_X_a'_rot hw h1 h2 hab hbc hside hz1 hz2
  obtain ⟨c1, rfl⟩ : ∃ c1, c = c1 + 1 := ⟨c - 1, by omega⟩
  constructor
  · rw [geo_rot_dist hpq (hR c1 (by omega) le_rfl) hz]
    exact h1 c1 (by omega) le_rfl
  · intro c' hc'
    obtain ⟨c2, rfl⟩ : ∃ c2, c' = c2 + 1 := ⟨c' - 1, by omega⟩
    have e : c1 + 1 = c2 + 2 := by omega
    rw [geo_rot_dist hpq (hR c2 (by omega) (by omega)) hz, e]
    exact h2 c2 (by omega) (by omega)

theorem geo_lemma_X_b {w : ℕ → Pt} {a b : ℕ} (hab : a ≤ b)
    (hw : ∀ i j l, a ≤ i → i < j → j < l → l ≤ b + 3 → 0 < cross2 (w j - w i) (w l - w i))
    {s t : ℝ} (h1 : ∀ i, a ≤ i → i + 1 ≤ b + 3 → dist (w i) (w (i + 1)) = s)
    (h2 : ∀ i, a ≤ i → i + 2 ≤ b + 3 → dist (w i) (w (i + 2)) = t) {z : Pt}
    (hside : 0 < cross2 (w (b + 2) - w (b + 1)) (z - w (b + 1)))
    (hz1 : dist z (w (b + 2)) = dist (w a) (w (b + 3)))
    (hz2 : dist z (w (b + 1)) = dist (w a) (w (b + 2)) ∨
      dist z (w (b + 1)) = dist (w a) (w (b + 3)))
    (hz3 : dist z (w b) ≠ dist z (w (b + 3))) :
    dist z (w a) = s ∧ dist z (w (a + 1)) = t := by
  rcases hz2 with hz2 | hz2
  · exact geo_lemma_X_a hw h1 h2 (b := b + 1) (by omega) (by omega) hside hz2 hz1
  · exfalso
    apply hz3
    have h0 : 0 < cross2 (w (b + 2) - w (b + 1)) (w b - w (b + 1)) := by
      rw [cross2_cyc]
      exact hw b (b + 1) (b + 2) hab (by omega) (by omega) (by omega)
    have h3 := hw (b + 1) (b + 2) (b + 3) (by omega) (by omega) (by omega) le_rfl
    have hs : dist (w b) (w (b + 1)) = dist (w (b + 2)) (w (b + 3)) := by
      rw [h1 b hab (by omega)]
      exact (h1 (b + 2) (by omega) (by omega)).symm
    have hd : dist (w b) (w (b + 2)) = dist (w (b + 1)) (w (b + 3)) := by
      rw [h2 b hab (by omega)]
      exact (h2 (b + 1) (by omega) (by omega)).symm
    exact geo_trapezoid_bisector h0 h3 hs hd (hz2.trans hz1.symm)

theorem geo_lemma_X_b' {w : ℕ → Pt} {a c : ℕ} (hac : a + 3 ≤ c)
    (hw : ∀ i j l, a ≤ i → i < j → j < l → l ≤ c → 0 < cross2 (w j - w i) (w l - w i))
    {s t : ℝ} (h1 : ∀ i, a ≤ i → i + 1 ≤ c → dist (w i) (w (i + 1)) = s)
    (h2 : ∀ i, a ≤ i → i + 2 ≤ c → dist (w i) (w (i + 2)) = t) {z : Pt}
    (hside : 0 < cross2 (w (a + 2) - w (a + 1)) (z - w (a + 1)))
    (hz1 : dist z (w (a + 1)) = dist (w a) (w c))
    (hz2 : dist z (w (a + 2)) = dist (w (a + 1)) (w c) ∨
      dist z (w (a + 2)) = dist (w a) (w c))
    (hz3 : dist z (w (a + 3)) ≠ dist z (w a)) :
    dist (w c) z = s ∧ ∀ c', c' + 1 = c → dist (w c') z = t := by
  rcases hz2 with hz2 | hz2
  · exact geo_lemma_X_a' hw h1 h2 (b := a) le_rfl (by omega) hside
      (hz2.trans (dist_comm _ _)) (hz1.trans (dist_comm _ _))
  · exfalso
    apply hz3
    have h0 : 0 < cross2 (w (a + 2) - w (a + 1)) (w a - w (a + 1)) := by
      rw [cross2_cyc]
      exact hw a (a + 1) (a + 2) le_rfl (by omega) (by omega) (by omega)
    have h3 := hw (a + 1) (a + 2) (a + 3) (by omega) (by omega) (by omega) hac
    have hs : dist (w a) (w (a + 1)) = dist (w (a + 2)) (w (a + 3)) := by
      rw [h1 a le_rfl (by omega)]
      exact (h1 (a + 2) (by omega) (by omega)).symm
    have hd : dist (w a) (w (a + 2)) = dist (w (a + 1)) (w (a + 3)) := by
      rw [h2 a le_rfl (by omega)]
      exact (h2 (a + 1) (by omega) (by omega)).symm
    exact (geo_trapezoid_bisector h0 h3 hs hd (hz1.trans hz2.symm)).symm

theorem geo_lemma_X_b_left {w : ℕ → Pt} {z a b : ℕ} (hza : z < a) (hab : a ≤ b)
    (hw : ∀ i j l, z ≤ i → i < j → j < l → l ≤ b + 3 → 0 < cross2 (w j - w i) (w l - w i))
    {s t : ℝ} (h1 : ∀ i, a ≤ i → i + 1 ≤ b + 3 → dist (w i) (w (i + 1)) = s)
    (h2 : ∀ i, a ≤ i → i + 2 ≤ b + 3 → dist (w i) (w (i + 2)) = t)
    (hz1 : dist (w z) (w (b + 2)) = dist (w a) (w (b + 3)))
    (hz2 : dist (w z) (w (b + 1)) = dist (w a) (w (b + 2)) ∨
      dist (w z) (w (b + 1)) = dist (w a) (w (b + 3)))
    (hz3 : dist (w z) (w b) ≠ dist (w z) (w (b + 3))) :
    dist (w z) (w a) = s ∧ dist (w z) (w (a + 1)) = t := by
  refine geo_lemma_X_b hab (fun i j l hi hij hjl hl => hw i j l (by omega) hij hjl hl) h1 h2
    ?_ hz1 hz2 hz3
  rw [cross2_cyc]
  exact hw z (b + 1) (b + 2) le_rfl (by omega) (by omega) (by omega)

theorem geo_lemma_X_b_right {w : ℕ → Pt} {a c z : ℕ} (hac : a + 3 ≤ c) (hcz : c < z)
    (hw : ∀ i j l, a ≤ i → i < j → j < l → l ≤ z → 0 < cross2 (w j - w i) (w l - w i))
    {s t : ℝ} (h1 : ∀ i, a ≤ i → i + 1 ≤ c → dist (w i) (w (i + 1)) = s)
    (h2 : ∀ i, a ≤ i → i + 2 ≤ c → dist (w i) (w (i + 2)) = t)
    (hz1 : dist (w z) (w (a + 1)) = dist (w a) (w c))
    (hz2 : dist (w z) (w (a + 2)) = dist (w (a + 1)) (w c) ∨
      dist (w z) (w (a + 2)) = dist (w a) (w c))
    (hz3 : dist (w z) (w (a + 3)) ≠ dist (w z) (w a)) :
    dist (w c) (w z) = s ∧ ∀ c', c' + 1 = c → dist (w c') (w z) = t :=
  geo_lemma_X_b' hac (fun i j l hi hij hjl hl => hw i j l hi hij hjl (by omega)) h1 h2
    (hw (a + 1) (a + 2) z (by omega) (by omega) (by omega) le_rfl) hz1 hz2 hz3

structure geo_RHyp (L : ℕ) (w : ℕ → Pt) (e : ℕ → ℝ) : Prop where
  hw : ∀ i j l, i < j → j < l → l ≤ L → 0 < cross2 (w j - w i) (w l - w i)
  R1 : ∀ x y j, x + j = y → 1 ≤ j → y ≤ L → j < L → L ≤ x + y + 2 → x + y ≤ L + 2 →
    dist (w x) (w y) = e j
  R2 : ∀ x y j, x + j = y → 1 ≤ j → y ≤ L → j < L → e j ≤ dist (w x) (w y)
  R3a : ∀ x z y, x < z → z < y → x + y + 1 = L → dist (w x) (w z) < dist (w x) (w y)
  R3b : ∀ x z y, x < z → z < y → y ≤ L → x + y = L + 1 → dist (w z) (w y) < dist (w x) (w y)
  R4a : ∀ x y, x < y → y ≤ L → e 1 ≤ dist (w x) (w y)
  R4b : ∀ x y j, x < y → y ≤ L → 1 ≤ j → j + 2 ≤ L → e j < dist (w x) (w y) →
    e (j + 1) ≤ dist (w x) (w y)

theorem geo_R_start_odd {L : ℕ} {w : ℕ → Pt} {e : ℕ → ℝ} (H : geo_RHyp L w e) {a : ℕ}
    (hL : 2 * a + 3 = L) :
    (∀ i, a ≤ i → i + 1 ≤ a + 3 → dist (w i) (w (i + 1)) = e 1) ∧
    (∀ i, a ≤ i → i + 2 ≤ a + 3 → dist (w i) (w (i + 2)) = e 2) :=
  ⟨fun i hi hic => H.R1 i (i + 1) 1 rfl le_rfl (by omega) (by omega) (by omega) (by omega),
    fun i hi hic =>
      H.R1 i (i + 2) 2 rfl (by omega) (by omega) (by omega) (by omega) (by omega)⟩

theorem geo_R_start_even {L : ℕ} {w : ℕ → Pt} {e : ℕ → ℝ} (H : geo_RHyp L w e) {a : ℕ}
    (hL : 2 * a + 4 = L) :
    (∀ i, a ≤ i → i + 1 ≤ a + 4 → dist (w i) (w (i + 1)) = e 1) ∧
    (∀ i, a ≤ i → i + 2 ≤ a + 4 → dist (w i) (w (i + 2)) = e 2) := by
  have s1 : dist (w (a + 1)) (w (a + 2)) = e 1 :=
    H.R1 (a + 1) (a + 2) 1 (by omega) le_rfl (by omega) (by omega) (by omega) (by omega)
  have s2 : dist (w (a + 2)) (w (a + 3)) = e 1 :=
    H.R1 (a + 2) (a + 3) 1 (by omega) le_rfl (by omega) (by omega) (by omega) (by omega)
  have t0 : dist (w a) (w (a + 2)) = e 2 :=
    H.R1 a (a + 2) 2 (by omega) (by omega) (by omega) (by omega) (by omega) (by omega)
  have t1 : dist (w (a + 1)) (w (a + 3)) = e 2 :=
    H.R1 (a + 1) (a + 3) 2 (by omega) (by omega) (by omega) (by omega) (by omega) (by omega)
  have t2 : dist (w (a + 2)) (w (a + 4)) = e 2 :=
    H.R1 (a + 2) (a + 4) 2 (by omega) (by omega) (by omega) (by omega) (by omega) (by omega)
  have u0 : dist (w a) (w (a + 3)) = e 3 :=
    H.R1 a (a + 3) 3 (by omega) (by omega) (by omega) (by omega) (by omega) (by omega)
  have u1 : dist (w (a + 1)) (w (a + 4)) = e 3 :=
    H.R1 (a + 1) (a + 4) 3 (by omega) (by omega) (by omega) (by omega) (by omega) (by omega)
  obtain ⟨v1, v2⟩ := geo_lemma_V (w := w) (i0 := a) (i1 := a + 1) (i2 := a + 2) (i3 := a + 3)
    (i4 := a + 4) (by omega) (by omega) (by omega) (by omega)
    (fun i j l _ hij hjl hl => H.hw i j l hij hjl (by omega)) (s1.trans s2.symm)
    (t0.trans ((dist_comm _ _).trans t2).symm) (u0.trans ((dist_comm _ _).trans u1).symm)
  have d3 : dist (w a) (w (a + 1)) < e 3 := by
    have h := H.R3a a (a + 1) (a + 3) (by omega) (by omega) (by omega)
    rwa [u0] at h
  have d1 : e 1 ≤ dist (w a) (w (a + 1)) := H.R4a a (a + 1) (by omega) (by omega)
  have s0 : dist (w a) (w (a + 1)) = e 1 := by
    rcases eq_or_lt_of_le d1 with h | h
    · exact h.symm
    · exfalso
      have d2 : e 2 ≤ dist (w a) (w (a + 1)) :=
        H.R4b a (a + 1) 1 (by omega) (by omega) le_rfl (by omega) h
      rcases eq_or_lt_of_le d2 with h' | h'
      · have h5 := v2 (h'.symm.trans t0.symm)
        rw [s1] at h5
        have h6 := H.R4a a (a + 4) (by omega) (by omega)
        linarith
      · have d4 : e 3 ≤ dist (w a) (w (a + 1)) :=
          H.R4b a (a + 1) 2 (by omega) (by omega) (by omega) (by omega) h'
        linarith
  have s3 : dist (w (a + 3)) (w (a + 4)) = e 1 := (dist_comm _ _).trans (v1.symm.trans s0)
  constructor
  · intro i hi hic
    have hcases : i = a ∨ i = a + 1 ∨ i = a + 2 ∨ i = a + 3 := by omega
    rcases hcases with rfl | rfl | rfl | rfl
    · exact s0
    · exact s1
    · exact s2
    · exact s3
  · intro i hi hic
    have hcases : i = a ∨ i = a + 1 ∨ i = a + 2 := by omega
    rcases hcases with rfl | rfl | rfl
    · exact t0
    · exact t1
    · exact t2

theorem geo_R_step {L : ℕ} {w : ℕ → Pt} {e : ℕ → ℝ} (H : geo_RHyp L w e) {a n : ℕ}
    (hL : 2 * a + n + 5 = L)
    (hs : ∀ i, a + 1 ≤ i → i + 1 ≤ a + n + 4 → dist (w i) (w (i + 1)) = e 1)
    (ht : ∀ i, a + 1 ≤ i → i + 2 ≤ a + n + 4 → dist (w i) (w (i + 2)) = e 2) :
    (∀ i, a ≤ i → i + 1 ≤ a + n + 5 → dist (w i) (w (i + 1)) = e 1) ∧
    (∀ i, a ≤ i → i + 2 ≤ a + n + 5 → dist (w i) (w (i + 2)) = e 2) := by
  have c0 : dist (w (a + 1)) (w (a + n + 4)) = e (n + 3) :=
    H.R1 (a + 1) (a + n + 4) (n + 3) (by omega) (by omega) (by omega) (by omega) (by omega)
      (by omega)
  have c1 : dist (w (a + 1)) (w (a + n + 3)) = e (n + 2) :=
    H.R1 (a + 1) (a + n + 3) (n + 2) (by omega) (by omega) (by omega) (by omega) (by omega)
      (by omega)
  have c2 : dist (w (a + 2)) (w (a + n + 4)) = e (n + 2) :=
    H.R1 (a + 2) (a + n + 4) (n + 2) (by omega) (by omega) (by omega) (by omega) (by omega)
      (by omega)
  have z1 : dist (w a) (w (a + n + 3)) = e (n + 3) :=
    H.R1 a (a + n + 3) (n + 3) (by omega) (by omega) (by omega) (by omega) (by omega)
      (by omega)
  have z2 : dist (w a) (w (a + n + 4)) = e (n + 4) :=
    H.R1 a (a + n + 4) (n + 4) (by omega) (by omega) (by omega) (by omega) (by omega)
      (by omega)
  have z3 : e (n + 2) ≤ dist (w a) (w (a + n + 2)) :=
    H.R2 a (a + n + 2) (n + 2) (by omega) (by omega) (by omega) (by omega)
  have z4 : dist (w a) (w (a + n + 2)) < e (n + 4) := by
    have h := H.R3a a (a + n + 2) (a + n + 4) (by omega) (by omega) (by omega)
    rwa [z2] at h
  have z5 : dist (w a) (w (a + n + 1)) < dist (w a) (w (a + n + 4)) :=
    H.R3a a (a + n + 1) (a + n + 4) (by omega) (by omega) (by omega)
  have zalt : dist (w a) (w (a + n + 2)) = e (n + 2) ∨
      dist (w a) (w (a + n + 2)) = e (n + 3) := by
    rcases eq_or_lt_of_le z3 with h | h
    · exact Or.inl h.symm
    · have h3 : e (n + 3) ≤ dist (w a) (w (a + n + 2)) :=
        H.R4b a (a + n + 2) (n + 2) (by omega) (by omega) (by omega) (by omega) h
      rcases eq_or_lt_of_le h3 with h' | h'
      · exact Or.inr h'.symm
      · have h4 : e (n + 4) ≤ dist (w a) (w (a + n + 2)) :=
          H.R4b a (a + n + 2) (n + 3) (by omega) (by omega) (by omega) (by omega) h'
        linarith
  obtain ⟨f1, f2⟩ := geo_lemma_X_b_left (w := w) (z := a) (a := a + 1) (b := a + n + 1)
    (s := e 1) (t := e 2) (by omega) (by omega)
    (fun i j l _ hij hjl hl => H.hw i j l hij hjl (by omega))
    (fun i hi hic => hs i hi (by omega)) (fun i hi hic => ht i hi (by omega))
    (z1.trans c0.symm) (zalt.imp (fun h => h.trans c1.symm) (fun h => h.trans c0.symm))
    (ne_of_lt z5)
  have y1 : dist (w (a + 2)) (w (a + n + 5)) = e (n + 3) :=
    H.R1 (a + 2) (a + n + 5) (n + 3) (by omega) (by omega) (by omega) (by omega) (by omega)
      (by omega)
  have y2 : dist (w (a + 1)) (w (a + n + 5)) = e (n + 4) :=
    H.R1 (a + 1) (a + n + 5) (n + 4) (by omega) (by omega) (by omega) (by omega) (by omega)
      (by omega)
  have y3 : e (n + 2) ≤ dist (w (a + 3)) (w (a + n + 5)) :=
    H.R2 (a + 3) (a + n + 5) (n + 2) (by omega) (by omega) (by omega) (by omega)
  have y4 : dist (w (a + 3)) (w (a + n + 5)) < e (n + 4) := by
    have h := H.R3b (a + 1) (a + 3) (a + n + 5) (by omega) (by omega) (by omega) (by omega)
    rwa [y2] at h
  have y5 : dist (w (a + 4)) (w (a + n + 5)) < dist (w (a + 1)) (w (a + n + 5)) :=
    H.R3b (a + 1) (a + 4) (a + n + 5) (by omega) (by omega) (by omega) (by omega)
  have yalt : dist (w (a + 3)) (w (a + n + 5)) = e (n + 2) ∨
      dist (w (a + 3)) (w (a + n + 5)) = e (n + 3) := by
    rcases eq_or_lt_of_le y3 with h | h
    · exact Or.inl h.symm
    · have h3 : e (n + 3) ≤ dist (w (a + 3)) (w (a + n + 5)) :=
        H.R4b (a + 3) (a + n + 5) (n + 2) (by omega) (by omega) (by omega) (by omega) h
      rcases eq_or_lt_of_le h3 with h' | h'
      · exact Or.inr h'.symm
      · have h4 : e (n + 4) ≤ dist (w (a + 3)) (w (a + n + 5)) :=
          H.R4b (a + 3) (a + n + 5) (n + 3) (by omega) (by omega) (by omega) (by omega) h'
        linarith
  have hz3 : dist (w (a + n + 5)) (w (a + 4)) ≠ dist (w (a + n + 5)) (w (a + 1)) := by
    rw [dist_comm (w (a + n + 5)) (w (a + 4)), dist_comm (w (a + n + 5)) (w (a + 1))]
    exact ne_of_lt y5
  obtain ⟨g1, g2⟩ := geo_lemma_X_b_right (w := w) (a := a + 1) (c := a + n + 4)
    (z := a + n + 5) (s := e 1) (t := e 2) (by omega) (by omega)
    (fun i j l _ hij hjl hl => H.hw i j l hij hjl (by omega)) hs ht
    (((dist_comm _ _).trans y1).trans c0.symm)
    (yalt.imp (fun h => ((dist_comm _ _).trans h).trans c2.symm)
      (fun h => ((dist_comm _ _).trans h).trans c0.symm))
    hz3
  constructor
  · intro i hi hic
    have hcases : i = a ∨ (a + 1 ≤ i ∧ i + 1 ≤ a + n + 4) ∨ i = a + n + 4 := by omega
    rcases hcases with rfl | ⟨k1, k2⟩ | rfl
    · exact f1
    · exact hs i k1 k2
    · exact g1
  · intro i hi hic
    have hcases : i = a ∨ (a + 1 ≤ i ∧ i + 2 ≤ a + n + 4) ∨ i = a + n + 3 := by omega
    rcases hcases with rfl | ⟨k1, k2⟩ | rfl
    · exact f2
    · exact ht i k1 k2
    · exact g2 (a + n + 3) rfl

theorem geo_R_windows {L : ℕ} {w : ℕ → Pt} {e : ℕ → ℝ} (H : geo_RHyp L w e) :
    ∀ d a c, a + c = L → (c = a + 3 + 2 * d ∨ c = a + 4 + 2 * d) →
      (∀ i, a ≤ i → i + 1 ≤ c → dist (w i) (w (i + 1)) = e 1) ∧
      (∀ i, a ≤ i → i + 2 ≤ c → dist (w i) (w (i + 2)) = e 2) := by
  intro d
  induction d with
  | zero =>
    intro a c hL hc
    rcases hc with hc | hc
    · obtain ⟨k1, k2⟩ := geo_R_start_odd H (a := a) (by omega)
      exact ⟨fun i hi hic => k1 i hi (by omega), fun i hi hic => k2 i hi (by omega)⟩
    · obtain ⟨k1, k2⟩ := geo_R_start_even H (a := a) (by omega)
      exact ⟨fun i hi hic => k1 i hi (by omega), fun i hi hic => k2 i hi (by omega)⟩
  | succ d ih =>
    intro a c hL hc
    obtain ⟨n, hn⟩ : ∃ n, c = a + n + 5 := ⟨c - a - 5, by omega⟩
    obtain ⟨h1, h2⟩ := ih (a + 1) (a + n + 4) (by omega) (by omega)
    obtain ⟨k1, k2⟩ := geo_R_step H (a := a) (n := n) (by omega) h1 h2
    exact ⟨fun i hi hic => k1 i hi (by omega), fun i hi hic => k2 i hi (by omega)⟩

theorem geo_R_all {L : ℕ} {w : ℕ → Pt} {e : ℕ → ℝ} (hL : 3 ≤ L) (H : geo_RHyp L w e) :
    ∀ x y j, x + j = y → 1 ≤ j → y ≤ L → j < L → dist (w x) (w y) = e j := by
  obtain ⟨hs, ht⟩ := geo_R_windows H ((L - 3) / 2) 0 L (by omega) (by omega)
  intro x y j hxy hj hy hjL
  have hmid : dist (w ((L - j) / 2)) (w ((L - j) / 2 + j)) = e j :=
    H.R1 ((L - j) / 2) ((L - j) / 2 + j) j rfl hj (by omega) hjL (by omega) (by omega)
  rw [← hmid]
  exact geo_run_chord_eq (a := 0) (c := L) (by omega)
    (fun i j l _ hij hjl hl => H.hw i j l hij hjl hl) hs ht (Nat.zero_le _) (by omega) hy
    (Nat.zero_le _) (by omega) (by omega) (by omega)

theorem geo_RunLemma :
    ∀ (L : ℕ) (w : ℕ → EuclideanSpace ℝ (Fin 2)) (e : ℕ → ℝ), 3 ≤ L →
    (∀ i j k, i < j → j < k → k ≤ L →
      0 < (w j - w i) 0 * (w k - w i) 1 - (w j - w i) 1 * (w k - w i) 0) →
    (∀ j, 1 ≤ j → j + 2 ≤ L → e j < e (j + 1)) →
    (∀ x y, x < y → y ≤ L → ¬(x = 0 ∧ y = L) → L ≤ x + y + 2 → x + y ≤ L + 2 →
      dist (w x) (w y) = e (y - x)) →
    (∀ x y, x < y → y ≤ L → ¬(x = 0 ∧ y = L) → e (y - x) ≤ dist (w x) (w y)) →
    (∀ x z y, x < z → z < y → x + y + 1 = L → dist (w x) (w z) < dist (w x) (w y)) →
    (∀ x z y, x < z → z < y → y ≤ L → x + y = L + 1 → dist (w z) (w y) < dist (w x) (w y)) →
    (∀ x y, x < y → y ≤ L → e 1 ≤ dist (w x) (w y)) →
    (∀ x y j, x < y → y ≤ L → 1 ≤ j → j + 2 ≤ L → e j < dist (w x) (w y) →
      e (j + 1) ≤ dist (w x) (w y)) →
    ∀ x y, x < y → y ≤ L → ¬(x = 0 ∧ y = L) → dist (w x) (w y) = e (y - x) := by
  intro L w e hL hw _ R1 R2 R3a R3b R4a R4b x y hxy hy hne
  have H : geo_RHyp L w e :=
    { hw := fun i j l hij hjl hl => hw i j l hij hjl hl
      R1 := fun x y j hj h1 hyL hjL h2 h3 => by
        have h := R1 x y (by omega) hyL (by rintro ⟨h4, h5⟩; omega) h2 h3
        rwa [show y - x = j by omega] at h
      R2 := fun x y j hj h1 hyL hjL => by
        have h := R2 x y (by omega) hyL (by rintro ⟨h4, h5⟩; omega)
        rwa [show y - x = j by omega] at h
      R3a := R3a
      R3b := R3b
      R4a := R4a
      R4b := R4b }
  exact geo_R_all hL H x y (y - x) (by omega) (by omega) hy
    (by by_contra hcon; exact hne ⟨by omega, by omega⟩)

theorem geo_ExtendFront :
    ∀ (m i : ℕ) (w : ℕ → EuclideanSpace ℝ (Fin 2)) (s t : ℝ), i + 2 ≤ m →
    (∀ a b c, a < b → b < c → c ≤ m + 1 →
      0 < (w b - w a) 0 * (w c - w a) 1 - (w b - w a) 1 * (w c - w a) 0) →
    (∀ j, 1 ≤ j → j ≤ m → dist (w j) (w (j + 1)) = s) →
    (∀ j, 1 ≤ j → j + 1 ≤ m → dist (w j) (w (j + 2)) = t) →
    dist (w 0) (w (i + 1)) = dist (w 1) (w (i + 2)) →
    dist (w 0) (w (i + 2)) = dist (w 1) (w (i + 3)) →
    ∀ j, j + 1 ≤ m → dist (w 0) (w (j + 1)) = dist (w 1) (w (j + 2)) := by
  intro m i w s t him hw h1 h2 hz1 hz2 j hj
  have hw' : ∀ i j l, 1 ≤ i → i < j → j < l → l ≤ m + 1 →
      0 < cross2 (w j - w i) (w l - w i) :=
    fun i j l _ hij hjl hl => hw i j l hij hjl hl
  have hside : 0 < cross2 (w (i + 1 + 1) - w (i + 1)) (w 0 - w (i + 1)) := by
    rw [cross2_cyc]
    exact hw 0 (i + 1) (i + 1 + 1) (by omega) (by omega) (by omega)
  obtain ⟨p, q, t0, t1, hpq, hz, hR⟩ := geo_X_a_rot (a := 1) (c := m + 1) (b := i + 1) hw'
    (fun k hk _ => h1 k hk (by omega)) (fun k hk _ => h2 k hk (by omega)) (by omega) (by omega)
    hside hz1 hz2
  exact (geo_rot_dist hpq hz (hR (j + 1) (by omega) (by omega))).symm

theorem geo_ExtendBack :
    ∀ (m i : ℕ) (w : ℕ → EuclideanSpace ℝ (Fin 2)) (s t : ℝ), i + 2 ≤ m →
    (∀ a b c, a < b → b < c → c ≤ m + 1 →
      0 < (w b - w a) 0 * (w c - w a) 1 - (w b - w a) 1 * (w c - w a) 0) →
    (∀ j, j + 1 ≤ m → dist (w j) (w (j + 1)) = s) →
    (∀ j, j + 2 ≤ m → dist (w j) (w (j + 2)) = t) →
    dist (w (i + 1)) (w (m + 1)) = dist (w i) (w m) →
    dist (w (i + 2)) (w (m + 1)) = dist (w (i + 1)) (w m) →
    ∀ j, j + 1 ≤ m → dist (w (j + 1)) (w (m + 1)) = dist (w j) (w m) := by
  intro m i w s t him hw h1 h2 hz1 hz2 j hj
  have hw' : ∀ i j l, 0 ≤ i → i < j → j < l → l ≤ m →
      0 < cross2 (w j - w i) (w l - w i) :=
    fun i j l _ hij hjl hl => hw i j l hij hjl (by omega)
  have hside : 0 < cross2 (w (i + 2) - w (i + 1)) (w (m + 1) - w (i + 1)) :=
    hw (i + 1) (i + 2) (m + 1) (by omega) (by omega) le_rfl
  obtain ⟨p, q, t0, t1, hpq, hz, hR⟩ := geo_X_a'_rot (a := 0) (c := m) (b := i) hw'
    (fun k _ hk => h1 k hk) (fun k _ hk => h2 k hk) (Nat.zero_le _) him hside
    ((dist_comm _ _).trans (hz2.trans (dist_comm _ _)))
    ((dist_comm _ _).trans (hz1.trans (dist_comm _ _)))
  exact geo_rot_dist hpq (hR j (Nat.zero_le _) hj) hz

end E51

namespace E133

open E51 E71 E101

open scoped Classical

noncomputable def cpt (c0 c1 ρ ψ : ℝ) : Pt :=
  WithLp.toLp 2 ![c0 + ρ * Real.cos ψ, c1 + ρ * Real.sin ψ]

theorem cpt_0 (c0 c1 ρ ψ : ℝ) : cpt c0 c1 ρ ψ 0 = c0 + ρ * Real.cos ψ := rfl

theorem cpt_1 (c0 c1 ρ ψ : ℝ) : cpt c0 c1 ρ ψ 1 = c1 + ρ * Real.sin ψ := rfl

theorem cpt_dist_sq (c0 c1 ρ ψ1 ψ2 : ℝ) :
    dist (cpt c0 c1 ρ ψ1) (cpt c0 c1 ρ ψ2) ^ 2 = ρ ^ 2 * (2 - 2 * Real.cos (ψ2 - ψ1)) := by
  rw [ec_dist_sq, cpt_0, cpt_1, cpt_0, cpt_1, Real.cos_sub]
  linear_combination ρ ^ 2 * Real.sin_sq_add_cos_sq ψ1 + ρ ^ 2 * Real.sin_sq_add_cos_sq ψ2

theorem cpt_dist (c0 c1 ρ ψ1 ψ2 : ℝ) :
    dist (cpt c0 c1 ρ ψ1) (cpt c0 c1 ρ ψ2)
      = Real.sqrt (ρ ^ 2 * (2 - 2 * Real.cos (ψ2 - ψ1))) := by
  rw [← cpt_dist_sq, Real.sqrt_sq dist_nonneg]

theorem cpt_periodic (c0 c1 ρ ψ : ℝ) : cpt c0 c1 ρ (ψ + 2 * Real.pi) = cpt c0 c1 ρ ψ := by
  apply pt_ext
  · rw [cpt_0, cpt_0, Real.cos_add_two_pi]
  · rw [cpt_1, cpt_1, Real.sin_add_two_pi]

theorem cpt_cross (c0 c1 ρ ψ A B : ℝ) :
    cross2 (cpt c0 c1 ρ (ψ + 2 * B) - cpt c0 c1 ρ ψ)
        (cpt c0 c1 ρ (ψ + 2 * (A + B)) - cpt c0 c1 ρ ψ)
      = ρ ^ 2 * (4 * Real.sin A * Real.sin B * Real.sin (A + B)) := by
  simp only [cross2, PiLp.sub_apply, cpt_0, cpt_1]
  exact ec_cross_formula c0 c1 ρ ψ A B

theorem step_diff (X0 X1 c0 c1 ρ B h : ℝ) :
    ((X0 - (c0 + ρ * Real.cos (B + h))) ^ 2 + (X1 - (c1 + ρ * Real.sin (B + h))) ^ 2)
      - ((X0 - (c0 + ρ * Real.cos (B - h))) ^ 2 + (X1 - (c1 + ρ * Real.sin (B - h))) ^ 2)
      = 4 * ρ * Real.sin h * ((X0 - c0) * Real.sin B - (X1 - c1) * Real.cos B) := by
  rw [Real.cos_add, Real.sin_add, Real.cos_sub, Real.sin_sub]
  ring

theorem three_term (x0 x1 A u w : ℝ) :
    Real.sin (u + w) * (x0 * Real.sin A - x1 * Real.cos A)
      = Real.sin w * (x0 * Real.sin (A - u) - x1 * Real.cos (A - u))
        + Real.sin u * (x0 * Real.sin (A + w) - x1 * Real.cos (A + w)) := by
  rw [Real.sin_add, Real.sin_sub, Real.cos_sub, Real.sin_add, Real.cos_add]
  ring

theorem two_zeros {x0 x1 A u : ℝ} (hu : Real.sin u ≠ 0)
    (h1 : x0 * Real.sin A - x1 * Real.cos A = 0)
    (h2 : x0 * Real.sin (A + u) - x1 * Real.cos (A + u) = 0) : x0 = 0 ∧ x1 = 0 := by
  rw [Real.sin_add, Real.cos_add] at h2
  have h3 : Real.sin u * (x0 * Real.cos A + x1 * Real.sin A) = 0 := by
    linear_combination h2 - Real.cos u * h1
  have h4 : x0 * Real.cos A + x1 * Real.sin A = 0 := (mul_eq_zero.mp h3).resolve_left hu
  constructor
  · linear_combination Real.cos A * h4 + Real.sin A * h1 - x0 * Real.sin_sq_add_cos_sq A
  · linear_combination Real.sin A * h4 - Real.cos A * h1 - x1 * Real.sin_sq_add_cos_sq A

theorem cap_polar {N : ℕ} {v : ℕ → Pt} (hv : CcwPolygon (2 * N) v) (hN : 4 ≤ N)
    (S : Finset ℝ) (hS : ∀ i j, i < j → j < i + 2 * N → dist (v i) (v j) ∈ S)
    (hcard : S.card ≤ N) (hmax : ∀ i j, dist (v i) (v j) ≤ dist (v 0) (v (N + 1)))
    {s t : ℝ} (h1 : ∀ i, i ≤ N → dist (v i) (v (i + 1)) = s)
    (h2 : ∀ i, i + 1 ≤ N → dist (v i) (v (i + 2)) = t) :
    ∃ c0 c1 ρ θ φ : ℝ, 0 < ρ ∧ 0 < φ ∧ (2 * (N : ℝ) + 1) * φ = 2 * Real.pi ∧
      ∀ i : ℕ, i ≤ N + 1 → v i = cpt c0 c1 ρ (θ + i * φ) := by
  have hS' : ∀ i, i + 1 < N + 2 → (v (i + 1) 0 - v i 0) ^ 2 + (v (i + 1) 1 - v i 1) ^ 2
      = s ^ 2 := by
    intro i hi
    have h' := congrArg (fun r => r ^ 2) (h1 i (by omega))
    simp only [ec_dist_sq] at h'
    linear_combination h'
  have hD' : ∀ i, i + 2 < N + 2 → (v (i + 2) 0 - v i 0) ^ 2 + (v (i + 2) 1 - v i 1) ^ 2
      = t ^ 2 := by
    intro i hi
    have h' := congrArg (fun r => r ^ 2) (h2 i (by omega))
    simp only [ec_dist_sq] at h'
    linear_combination h'
  have hC' : ∀ i, i + 2 < N + 2 → 0 < (v (i + 1) 0 - v i 0) * (v (i + 2) 1 - v (i + 1) 1)
      - (v (i + 1) 1 - v i 1) * (v (i + 2) 0 - v (i + 1) 0) := by
    intro i hi
    have h := hv.ccw i (i + 1) (i + 2) (by omega) (by omega) (by omega)
    simp only [cross2, PiLp.sub_apply] at h
    linarith
  obtain ⟨p, q, hq, hpq, h01, hrot⟩ :=
    arc_real_rotation (fun i => v i 0) (fun i => v i 1) (m := N + 2) (by omega) hS' hD' hC'
  obtain ⟨c0, c1, ρ, hρ, h0, hrec⟩ :=
    arc_real_centre (fun i => v i 0) (fun i => v i 1) hq hpq h01 hrot
  obtain ⟨θ, φ, hφ0, hφπ, hform⟩ :=
    arc_real_angles (fun i => v i 0) (fun i => v i 1) hq hpq hρ h0 hrec
  have hform' : ∀ i : ℕ, i < N + 2 →
      v i 0 = c0 + ρ * Real.cos (θ + i * φ) ∧ v i 1 = c1 + ρ * Real.sin (θ + i * φ) := hform
  have hccw : ∀ j, 1 ≤ j → j + 1 < N + 2 →
      0 < (v j 0 - v 0 0) * (v (j + 1) 1 - v 0 1) - (v j 1 - v 0 1) * (v (j + 1) 0 - v 0 0) := by
    intro j hj1 hjn
    have h := hv.ccw 0 j (j + 1) (by omega) (by omega) (by omega)
    simp only [cross2, PiLp.sub_apply] at h
    exact h
  have hlt := arc_real_lt_pi (fun i => v i 0) (fun i => v i 1) hρ hφ0 hφπ hform hccw
  have hdp := (diameter_pair hv (by omega) S hS hcard (a := 0)
    (fun i j _ _ => by simpa using hmax i j)).1
  rw [Nat.zero_add] at hdp
  have hchord : ∀ w : ℕ, w < N + 2 → (v w 0 - v 0 0) ^ 2 + (v w 1 - v 0 1) ^ 2
      = ρ ^ 2 * (2 - 2 * Real.cos ((w : ℝ) * φ)) := by
    intro w hw
    have e0 := hform' 0 (by omega)
    have ew := hform' w hw
    simp only [Nat.cast_zero, zero_mul, add_zero] at e0
    rw [ew.1, ew.2, e0.1, e0.2]
    exact arc_chord_sq c0 c1 ρ θ ((w : ℝ) * φ)
  have hsq : dist (v 0) (v N) ^ 2 = dist (v 0) (v (N + 1)) ^ 2 := by rw [hdp]
  rw [ec_dist_sq, ec_dist_sq] at hsq
  have hcN := hchord N (by omega)
  have hcN1 := hchord (N + 1) (by omega)
  have hcos : Real.cos ((N : ℝ) * φ) = Real.cos (((N + 1 : ℕ) : ℝ) * φ) := by
    have h : ρ ^ 2 * (2 - 2 * Real.cos ((N : ℝ) * φ))
        = ρ ^ 2 * (2 - 2 * Real.cos (((N + 1 : ℕ) : ℝ) * φ)) := by
      rw [← hcN, ← hcN1]
      linear_combination hsq
    have h' := mul_left_cancel₀ (pow_ne_zero 2 hρ.ne') h
    linarith
  obtain ⟨hk0, hkπ⟩ := hlt N (by omega) (by omega)
  obtain ⟨hk0', hkπ'⟩ := hlt (N + 1) (by omega) (by omega)
  have hne : (N : ℝ) * φ / 2 ≠ ((N + 1 : ℕ) : ℝ) * φ / 2 := by
    intro h
    push_cast at h
    have : φ = 0 := by linarith
    exact hφ0.ne' this
  have hcos2 : Real.cos (2 * ((N : ℝ) * φ / 2))
      = Real.cos (2 * (((N + 1 : ℕ) : ℝ) * φ / 2)) := by
    have e1 : 2 * ((N : ℝ) * φ / 2) = (N : ℝ) * φ := by ring
    have e2 : 2 * (((N + 1 : ℕ) : ℝ) * φ / 2) = ((N + 1 : ℕ) : ℝ) * φ := by ring
    rw [e1, e2]
    exact hcos
  have hsumA := arc_angle_sum hk0 hkπ hk0' hkπ' hne hcos2
  have hclose : (2 * (N : ℝ) + 1) * φ = 2 * Real.pi := by
    push_cast at hsumA
    linear_combination 2 * hsumA
  refine ⟨c0, c1, ρ, θ, φ, hρ, hφ0, hclose, ?_⟩
  intro i hi
  obtain ⟨e0, e1⟩ := hform' i (by omega)
  exact pt_ext (by rw [cpt_0]; exact e0) (by rw [cpt_1]; exact e1)

theorem count_lemma {N : ℕ} (r : ℕ → ℕ) (σ : ℕ → ℝ)
    (hr : ∀ p, p ≤ N + 1 → r p < N)
    (hpos : ∀ p, p ≤ N → 0 < σ p → r p < r (p + 1))
    (hneg : ∀ p, p ≤ N → σ p < 0 → r (p + 1) < r p)
    (h3 : ∀ p p' p'', p < p' → p' < p'' → p'' ≤ N →
      ∃ κ lam μ : ℝ, 0 < κ ∧ 0 < lam ∧ 0 < μ ∧ κ * σ p' = lam * σ p + μ * σ p'')
    (hz : ∀ p p', p < p' → p' ≤ N → ¬(σ p = 0 ∧ σ p' = 0)) :
    ∃ i, i ≤ N ∧ (r (i + 1) = r i + 1 ∨ r i = r (i + 1) + 1) := by
  by_contra hno
  push Not at hno
  have up : ∀ p, p ≤ N → 0 < σ p → r p + 2 ≤ r (p + 1) := by
    intro p hp h
    have h1 := hpos p hp h
    have h2 := (hno p hp).1
    omega
  have dn : ∀ p, p ≤ N → σ p < 0 → r (p + 1) + 2 ≤ r p := by
    intro p hp h
    have h1 := hneg p hp h
    have h2 := (hno p hp).2
    omega
  have blockup : ∀ a n, a + n ≤ N + 1 → (∀ p, a ≤ p → p < a + n → 0 < σ p) →
      r a + 2 * n ≤ r (a + n) := by
    intro a n
    induction n with
    | zero => intro _ _; simp
    | succ n ih =>
      intro hn hall
      have h1 := ih (by omega) (fun p hp1 hp2 => hall p hp1 (by omega))
      have h2 := up (a + n) (by omega) (hall (a + n) (by omega) (by omega))
      have e : a + (n + 1) = a + n + 1 := by omega
      rw [e]
      omega
  have blockdn : ∀ a n, a + n ≤ N + 1 → (∀ p, a ≤ p → p < a + n → σ p < 0) →
      r (a + n) + 2 * n ≤ r a := by
    intro a n
    induction n with
    | zero => intro _ _; simp
    | succ n ih =>
      intro hn hall
      have h1 := ih (by omega) (fun p hp1 hp2 => hall p hp1 (by omega))
      have h2 := dn (a + n) (by omega) (hall (a + n) (by omega) (by omega))
      have e : a + (n + 1) = a + n + 1 := by omega
      rw [e]
      omega
  obtain ⟨h, hh1, hh2⟩ : ∃ h, N ≤ 2 * h ∧ 2 * h ≤ N + 1 := ⟨(N + 1) / 2, by omega, by omega⟩
  obtain ⟨n2, hn2⟩ : ∃ n2, h + n2 = N + 1 := ⟨N + 1 - h, by omega⟩
  by_cases c1 : ∀ p, p < h → 0 < σ p
  · have h1 := blockup 0 h (by omega) (fun p _ hp => c1 p (by omega))
    have h2 := hr (0 + h) (by omega)
    omega
  by_cases c2 : ∀ p, p < h → σ p < 0
  · have h1 := blockdn 0 h (by omega) (fun p _ hp => c2 p (by omega))
    have h2 := hr 0 (by omega)
    omega
  push Not at c1 c2
  obtain ⟨p1, hp1, hσ1⟩ := c1
  obtain ⟨p2, hp2, hσ2⟩ := c2
  have hside : (∀ q, h ≤ q → q ≤ N → 0 < σ q) ∨ (∀ q, h ≤ q → q ≤ N → σ q < 0) := by
    rcases lt_trichotomy p1 p2 with hlt | heq | hgt
    · left
      intro q hq1 hq2
      obtain ⟨κ, lam, μ, hκ, hlam, hμ, e⟩ := h3 p1 p2 q hlt (by omega) hq2
      by_contra hneg'
      push Not at hneg'
      have a1 : 0 ≤ κ * σ p2 := mul_nonneg hκ.le hσ2
      have a2 : 0 ≤ lam * (-(σ p1)) := mul_nonneg hlam.le (by linarith)
      have a3 : 0 ≤ μ * (-(σ q)) := mul_nonneg hμ.le (by linarith)
      have z1 : κ * σ p2 = 0 := by linarith
      have z2 : lam * σ p1 = 0 := by linarith
      have y1 : σ p2 = 0 := (mul_eq_zero.mp z1).resolve_left hκ.ne'
      have y2 : σ p1 = 0 := (mul_eq_zero.mp z2).resolve_left hlam.ne'
      exact hz p1 p2 hlt (by omega) ⟨y2, y1⟩
    · subst heq
      have hz1 : σ p1 = 0 := le_antisymm hσ1 hσ2
      have hNne : σ N ≠ 0 := fun hN0 => hz p1 N (by omega) le_rfl ⟨hz1, hN0⟩
      rcases lt_or_gt_of_ne hNne with hNneg | hNpos
      · right
        intro q hq1 hq2
        rcases Nat.lt_or_ge q N with hqN | hqN
        · obtain ⟨κ, lam, μ, hκ, hlam, hμ, e⟩ := h3 p1 q N (by omega) hqN le_rfl
          rw [hz1, mul_zero, zero_add] at e
          have a1 : μ * σ N < 0 := mul_neg_of_pos_of_neg hμ hNneg
          by_contra hge
          push Not at hge
          have a2 : 0 ≤ κ * σ q := mul_nonneg hκ.le hge
          linarith
        · have e : q = N := by omega
          rw [e]
          exact hNneg
      · left
        intro q hq1 hq2
        rcases Nat.lt_or_ge q N with hqN | hqN
        · obtain ⟨κ, lam, μ, hκ, hlam, hμ, e⟩ := h3 p1 q N (by omega) hqN le_rfl
          rw [hz1, mul_zero, zero_add] at e
          have a1 : 0 < μ * σ N := mul_pos hμ hNpos
          by_contra hle
          push Not at hle
          have a2 : 0 ≤ κ * (-(σ q)) := mul_nonneg hκ.le (by linarith)
          linarith
        · have e : q = N := by omega
          rw [e]
          exact hNpos
    · right
      intro q hq1 hq2
      obtain ⟨κ, lam, μ, hκ, hlam, hμ, e⟩ := h3 p2 p1 q hgt (by omega) hq2
      by_contra hpos'
      push Not at hpos'
      have a1 : 0 ≤ κ * (-(σ p1)) := mul_nonneg hκ.le (by linarith)
      have a2 : 0 ≤ lam * σ p2 := mul_nonneg hlam.le hσ2
      have a3 : 0 ≤ μ * σ q := mul_nonneg hμ.le hpos'
      have z1 : κ * σ p1 = 0 := by linarith
      have z2 : lam * σ p2 = 0 := by linarith
      have y1 : σ p1 = 0 := (mul_eq_zero.mp z1).resolve_left hκ.ne'
      have y2 : σ p2 = 0 := (mul_eq_zero.mp z2).resolve_left hlam.ne'
      exact hz p2 p1 hgt (by omega) ⟨y2, y1⟩
  rcases hside with hall | hall
  · have h1 := blockup h n2 (by omega) (fun p hp1 hp2 => hall p hp1 (by omega))
    rw [hn2] at h1
    have h2 := hr (N + 1) le_rfl
    omega
  · have h1 := blockdn h n2 (by omega) (fun p hp1 hp2 => hall p hp1 (by omega))
    rw [hn2] at h1
    have h2 := hr h (by omega)
    omega

noncomputable def chd (ρ α : ℝ) : ℝ := Real.sqrt (ρ ^ 2 * (2 - 2 * Real.cos α))

theorem cpt_dist_chd (c0 c1 ρ ψ1 ψ2 : ℝ) :
    dist (cpt c0 c1 ρ ψ1) (cpt c0 c1 ρ ψ2) = chd ρ (ψ2 - ψ1) := cpt_dist c0 c1 ρ ψ1 ψ2

theorem chd_two_pi_sub (ρ α : ℝ) : chd ρ (2 * Real.pi - α) = chd ρ α := by
  unfold chd
  rw [Real.cos_two_pi_sub]

theorem chd_lt {ρ α β : ℝ} (hρ : 0 < ρ) (h0 : 0 ≤ α) (hlt : α < β) (hπ : β ≤ Real.pi) :
    chd ρ α < chd ρ β := by
  unfold chd
  have hcos : Real.cos β < Real.cos α :=
    Real.strictAntiOn_cos ⟨h0, by linarith⟩ ⟨by linarith, hπ⟩ hlt
  have hρ2 : 0 < ρ ^ 2 := by positivity
  have h1 := Real.cos_le_one α
  apply Real.sqrt_lt_sqrt
  · exact mul_nonneg hρ2.le (by linarith)
  · exact mul_lt_mul_of_pos_left (by linarith) hρ2

theorem chd_surj {N : ℕ} {ρ φ : ℝ} (S : Finset ℝ) (hcard : S.card ≤ N)
    (hmono : ∀ j j' : ℕ, j < j' → j' ≤ N → chd ρ (j * φ) < chd ρ (j' * φ))
    (hmem : ∀ j : ℕ, 1 ≤ j → j ≤ N → chd ρ (j * φ) ∈ S) :
    ∀ d ∈ S, ∃ j : ℕ, 1 ≤ j ∧ j ≤ N ∧ d = chd ρ (j * φ) := by
  have hinj : Set.InjOn (fun j : ℕ => chd ρ (j * φ)) (Finset.Icc 1 N : Finset ℕ) := by
    intro j hj j' hj' h
    simp only [Finset.coe_Icc, Set.mem_Icc] at hj hj'
    rcases lt_trichotomy j j' with h1 | h1 | h1
    · exact absurd h (ne_of_lt (hmono j j' h1 hj'.2))
    · exact h1
    · exact absurd h.symm (ne_of_lt (hmono j' j h1 hj.2))
  have hsub : (Finset.Icc 1 N).image (fun j : ℕ => chd ρ (j * φ)) ⊆ S := by
    intro d hd
    rw [Finset.mem_image] at hd
    obtain ⟨j, hj, rfl⟩ := hd
    rw [Finset.mem_Icc] at hj
    exact hmem j hj.1 hj.2
  have hc : ((Finset.Icc 1 N).image (fun j : ℕ => chd ρ (j * φ))).card = N := by
    rw [Finset.card_image_of_injOn hinj, Nat.card_Icc]
    omega
  have heq := Finset.eq_of_subset_of_card_le hsub (by rw [hc]; exact hcard)
  intro d hd
  rw [← heq, Finset.mem_image] at hd
  obtain ⟨j, hj, rfl⟩ := hd
  rw [Finset.mem_Icc] at hj
  exact ⟨j, hj.1, hj.2, rfl⟩

theorem chd_rank_step {N : ℕ} {ρ φ : ℝ} (S : Finset ℝ)
    (hmono : ∀ j j' : ℕ, j < j' → j' ≤ N → chd ρ (j * φ) < chd ρ (j' * φ))
    (hmem : ∀ j : ℕ, 1 ≤ j → j ≤ N → chd ρ (j * φ) ∈ S)
    {a b : ℕ} (ha : 1 ≤ a) (haN : a ≤ N) (hb : 1 ≤ b) (hbN : b ≤ N)
    (h : rk S (chd ρ (b * φ)) = rk S (chd ρ (a * φ)) + 1) : b = a + 1 := by
  rcases lt_trichotomy a b with h1 | h1 | h1
  · by_contra hne
    have h2 : a + 1 < b := by omega
    have r1 := rk_lt_of_lt (hmem a ha haN) (hmono a (a + 1) (by omega) (by omega))
    have r2 := rk_lt_of_lt (hmem (a + 1) (by omega) (by omega)) (hmono (a + 1) b h2 hbN)
    omega
  · subst h1
    omega
  · have r1 := rk_lt_of_lt (hmem b hb hbN) (hmono b a h1 haN)
    omega

theorem centre_cross (c0 c1 ρ ψ ψ' : ℝ) {X : Pt} (h0 : X 0 = c0) (h1 : X 1 = c1) :
    cross2 (cpt c0 c1 ρ ψ' - cpt c0 c1 ρ ψ) (X - cpt c0 c1 ρ ψ)
      = ρ ^ 2 * Real.sin (ψ' - ψ) := by
  simp only [cross2, PiLp.sub_apply, cpt_0, cpt_1, h0, h1]
  rw [Real.sin_sub]
  ring

theorem far_on_polygon {N : ℕ} (hN : 1 ≤ N) {c0 c1 ρ θ φ : ℝ} (hρ : 0 < ρ) (hφ : 0 < φ)
    (hclose : (2 * (N : ℝ) + 1) * φ = 2 * Real.pi)
    (S : Finset ℝ) (hcard : S.card ≤ N)
    (hmem : ∀ j : ℕ, 1 ≤ j → j ≤ N → chd ρ (j * φ) ∈ S)
    {X : Pt}
    (hXS : ∀ p : ℕ, p ≤ N + 1 → dist X (cpt c0 c1 ρ (θ + p * φ)) ∈ S)
    (hXc : ¬(X 0 = c0 ∧ X 1 = c1))
    (hleft : ∀ p : ℕ, p ≤ N →
      0 < cross2 (cpt c0 c1 ρ (θ + ((p + 1 : ℕ) : ℝ) * φ) - cpt c0 c1 ρ (θ + p * φ))
        (X - cpt c0 c1 ρ (θ + p * φ))) :
    ∃ m : ℕ, m ≤ 2 * N ∧ X = cpt c0 c1 ρ (θ + m * φ) := by
  have hN1 : (1 : ℝ) ≤ N := by exact_mod_cast hN
  have hNφ : (N : ℝ) * φ < Real.pi := by nlinarith
  have hφπ : φ < Real.pi := by nlinarith
  have hsin : 0 < Real.sin (φ / 2) :=
    Real.sin_pos_of_pos_of_lt_pi (by linarith) (by linarith)
  have hang : ∀ a b : ℕ, a < b → b ≤ N →
      0 < ((b : ℝ) - a) * φ ∧ ((b : ℝ) - a) * φ < Real.pi := by
    intro a b hab hb
    have h1 : (a : ℝ) < b := by exact_mod_cast hab
    have h2 : (b : ℝ) ≤ N := by exact_mod_cast hb
    have h3 : (0 : ℝ) ≤ a := Nat.cast_nonneg a
    refine ⟨mul_pos (by linarith) hφ, ?_⟩
    have h4 : ((b : ℝ) - a) * φ ≤ N * φ := mul_le_mul_of_nonneg_right (by linarith) hφ.le
    linarith
  have hmono : ∀ j j' : ℕ, j < j' → j' ≤ N → chd ρ (j * φ) < chd ρ (j' * φ) := by
    intro j j' hjj hj'
    have h1 : (j : ℝ) < j' := by exact_mod_cast hjj
    have h2 : (j' : ℝ) ≤ N := by exact_mod_cast hj'
    apply chd_lt hρ (by positivity)
    · exact mul_lt_mul_of_pos_right h1 hφ
    · have h4 : (j' : ℝ) * φ ≤ N * φ := mul_le_mul_of_nonneg_right h2 hφ.le
      linarith
  have hsurj := chd_surj S hcard hmono hmem
  have hstep : ∀ p : ℕ, dist X (cpt c0 c1 ρ (θ + ((p + 1 : ℕ) : ℝ) * φ)) ^ 2
      - dist X (cpt c0 c1 ρ (θ + p * φ)) ^ 2
      = 4 * ρ * Real.sin (φ / 2) * ((X 0 - c0) * Real.sin (θ + ((p : ℝ) + 1 / 2) * φ)
          - (X 1 - c1) * Real.cos (θ + ((p : ℝ) + 1 / 2) * φ)) := by
    intro p
    simp only [ec_dist_sq, cpt_0, cpt_1]
    have h := step_diff (X 0) (X 1) c0 c1 ρ (θ + ((p : ℝ) + 1 / 2) * φ) (φ / 2)
    have e1 : θ + ((p : ℝ) + 1 / 2) * φ + φ / 2 = θ + ((p + 1 : ℕ) : ℝ) * φ := by
      push_cast
      ring
    have e2 : θ + ((p : ℝ) + 1 / 2) * φ - φ / 2 = θ + (p : ℝ) * φ := by ring
    rw [e1, e2] at h
    exact h
  have hr : ∀ p : ℕ, p ≤ N + 1 → rk S (dist X (cpt c0 c1 ρ (θ + p * φ))) < N := fun p hp =>
    lt_of_lt_of_le (rk_lt_card (hXS p hp)) hcard
  have hpos : ∀ p : ℕ, p ≤ N → 0 < (X 0 - c0) * Real.sin (θ + ((p : ℝ) + 1 / 2) * φ)
        - (X 1 - c1) * Real.cos (θ + ((p : ℝ) + 1 / 2) * φ) →
      rk S (dist X (cpt c0 c1 ρ (θ + p * φ)))
        < rk S (dist X (cpt c0 c1 ρ (θ + ((p + 1 : ℕ) : ℝ) * φ))) := by
    intro p hp hσ
    apply rk_lt_of_lt (hXS p (by omega))
    have h := hstep p
    have h2 : 0 < 4 * ρ * Real.sin (φ / 2) * ((X 0 - c0) * Real.sin (θ + ((p : ℝ) + 1 / 2) * φ)
          - (X 1 - c1) * Real.cos (θ + ((p : ℝ) + 1 / 2) * φ)) :=
      mul_pos (mul_pos (mul_pos (by norm_num) hρ) hsin) hσ
    exact (sq_lt_sq₀ dist_nonneg dist_nonneg).mp (by linarith)
  have hneg : ∀ p : ℕ, p ≤ N → (X 0 - c0) * Real.sin (θ + ((p : ℝ) + 1 / 2) * φ)
        - (X 1 - c1) * Real.cos (θ + ((p : ℝ) + 1 / 2) * φ) < 0 →
      rk S (dist X (cpt c0 c1 ρ (θ + ((p + 1 : ℕ) : ℝ) * φ)))
        < rk S (dist X (cpt c0 c1 ρ (θ + p * φ))) := by
    intro p hp hσ
    apply rk_lt_of_lt (hXS (p + 1) (by omega))
    have h := hstep p
    have h2 : 4 * ρ * Real.sin (φ / 2) * ((X 0 - c0) * Real.sin (θ + ((p : ℝ) + 1 / 2) * φ)
          - (X 1 - c1) * Real.cos (θ + ((p : ℝ) + 1 / 2) * φ)) < 0 :=
      mul_neg_of_pos_of_neg (mul_pos (mul_pos (by norm_num) hρ) hsin) hσ
    exact (sq_lt_sq₀ dist_nonneg dist_nonneg).mp (by linarith)
  have h3 : ∀ p p' p'' : ℕ, p < p' → p' < p'' → p'' ≤ N →
      ∃ κ lam μ : ℝ, 0 < κ ∧ 0 < lam ∧ 0 < μ ∧
        κ * ((X 0 - c0) * Real.sin (θ + ((p' : ℝ) + 1 / 2) * φ)
          - (X 1 - c1) * Real.cos (θ + ((p' : ℝ) + 1 / 2) * φ))
        = lam * ((X 0 - c0) * Real.sin (θ + ((p : ℝ) + 1 / 2) * φ)
          - (X 1 - c1) * Real.cos (θ + ((p : ℝ) + 1 / 2) * φ))
        + μ * ((X 0 - c0) * Real.sin (θ + ((p'' : ℝ) + 1 / 2) * φ)
          - (X 1 - c1) * Real.cos (θ + ((p'' : ℝ) + 1 / 2) * φ)) := by
    intro p p' p'' h1 h2 h3
    obtain ⟨a1, a2⟩ := hang p p' h1 (by omega)
    obtain ⟨b1, b2⟩ := hang p' p'' h2 h3
    obtain ⟨d1, d2⟩ := hang p p'' (by omega) h3
    refine ⟨Real.sin (((p' : ℝ) - p) * φ + ((p'' : ℝ) - p') * φ),
      Real.sin (((p'' : ℝ) - p') * φ), Real.sin (((p' : ℝ) - p) * φ), ?_, ?_, ?_, ?_⟩
    · exact Real.sin_pos_of_pos_of_lt_pi (by linarith) (by linarith)
    · exact Real.sin_pos_of_pos_of_lt_pi b1 b2
    · exact Real.sin_pos_of_pos_of_lt_pi a1 a2
    · have h := three_term (X 0 - c0) (X 1 - c1) (θ + ((p' : ℝ) + 1 / 2) * φ)
        (((p' : ℝ) - p) * φ) (((p'' : ℝ) - p') * φ)
      have e1 : θ + ((p' : ℝ) + 1 / 2) * φ - ((p' : ℝ) - p) * φ
          = θ + ((p : ℝ) + 1 / 2) * φ := by ring
      have e2 : θ + ((p' : ℝ) + 1 / 2) * φ + ((p'' : ℝ) - p') * φ
          = θ + ((p'' : ℝ) + 1 / 2) * φ := by ring
      rw [e1, e2] at h
      exact h
  have hz : ∀ p p' : ℕ, p < p' → p' ≤ N →
      ¬((X 0 - c0) * Real.sin (θ + ((p : ℝ) + 1 / 2) * φ)
          - (X 1 - c1) * Real.cos (θ + ((p : ℝ) + 1 / 2) * φ) = 0 ∧
        (X 0 - c0) * Real.sin (θ + ((p' : ℝ) + 1 / 2) * φ)
          - (X 1 - c1) * Real.cos (θ + ((p' : ℝ) + 1 / 2) * φ) = 0) := by
    intro p p' h1 h2 ⟨z1, z2⟩
    obtain ⟨a1, a2⟩ := hang p p' h1 h2
    have hu : Real.sin (((p' : ℝ) - p) * φ) ≠ 0 := (Real.sin_pos_of_pos_of_lt_pi a1 a2).ne'
    have e : θ + ((p' : ℝ) + 1 / 2) * φ
        = θ + ((p : ℝ) + 1 / 2) * φ + ((p' : ℝ) - p) * φ := by ring
    rw [e] at z2
    obtain ⟨x0, x1⟩ := two_zeros hu z1 z2
    exact hXc ⟨by linarith, by linarith⟩
  obtain ⟨i, hi, hcase⟩ := count_lemma (N := N)
    (fun p : ℕ => rk S (dist X (cpt c0 c1 ρ (θ + (p : ℝ) * φ))))
    (fun p : ℕ => (X 0 - c0) * Real.sin (θ + ((p : ℝ) + 1 / 2) * φ)
      - (X 1 - c1) * Real.cos (θ + ((p : ℝ) + 1 / 2) * φ)) hr hpos hneg h3 hz
  obtain ⟨a, ha1, haN, hda⟩ := hsurj _ (hXS i (by omega))
  obtain ⟨b, hb1, hbN, hdb⟩ := hsurj _ (hXS (i + 1) (by omega))
  rw [hda, hdb] at hcase
  have haR : (1 : ℝ) ≤ a := by exact_mod_cast ha1
  have haNR : (a : ℝ) ≤ N := by exact_mod_cast haN
  have hbR : (1 : ℝ) ≤ b := by exact_mod_cast hb1
  have hbNR : (b : ℝ) ≤ N := by exact_mod_cast hbN
  have e1 : θ + ((i + 1 : ℕ) : ℝ) * φ = θ + (i : ℝ) * φ + 2 * (φ / 2) := by
    push_cast
    ring
  rcases hcase with hc | hc
  ·
    have hb := chd_rank_step S hmono hmem ha1 haN hb1 hbN hc
    have hb' : (b : ℝ) = a + 1 := by exact_mod_cast hb
    obtain ⟨k, hk⟩ : ∃ k, a + k = 2 * N + 1 := ⟨2 * N + 1 - a, by omega⟩
    have hk' : (a : ℝ) + k = 2 * N + 1 := by exact_mod_cast hk
    have hX : X = cpt c0 c1 ρ (θ + ((i + k : ℕ) : ℝ) * φ) := by
      apply geo_two_dist_side (a := cpt c0 c1 ρ (θ + i * φ))
        (b := cpt c0 c1 ρ (θ + ((i + 1 : ℕ) : ℝ) * φ))
      · rw [hda, dist_comm (cpt c0 c1 ρ (θ + ((i + k : ℕ) : ℝ) * φ)), cpt_dist_chd,
          ← chd_two_pi_sub ρ ((a : ℝ) * φ)]
        congr 1
        push_cast
        linear_combination (-φ) * hk' - hclose
      · rw [hdb, dist_comm (cpt c0 c1 ρ (θ + ((i + k : ℕ) : ℝ) * φ)), cpt_dist_chd,
          ← chd_two_pi_sub ρ ((b : ℝ) * φ)]
        congr 1
        push_cast
        linear_combination (-φ) * hk' - hclose - φ * hb'
      · exact hleft i hi
      · have e2 : θ + ((i + k : ℕ) : ℝ) * φ
            = θ + (i : ℝ) * φ + 2 * (((k : ℝ) - 1) * φ / 2 + φ / 2) := by
          push_cast
          ring
        rw [e1, e2, cpt_cross]
        have hk1 : (N : ℝ) ≤ (k : ℝ) - 1 := by linarith
        have hk2 : (k : ℝ) - 1 ≤ 2 * N - 1 := by linarith
        have q1 : 0 < ((k : ℝ) - 1) * φ := mul_pos (by linarith) hφ
        have q2 : ((k : ℝ) - 1) * φ ≤ (2 * N - 1) * φ :=
          mul_le_mul_of_nonneg_right hk2 hφ.le
        have hA : 0 < Real.sin (((k : ℝ) - 1) * φ / 2) :=
          Real.sin_pos_of_pos_of_lt_pi (by linarith) (by linarith)
        have hAB : 0 < Real.sin (((k : ℝ) - 1) * φ / 2 + φ / 2) :=
          Real.sin_pos_of_pos_of_lt_pi (by linarith) (by linarith)
        have hρ2 : 0 < ρ ^ 2 := by positivity
        exact mul_pos hρ2 (mul_pos (mul_pos (mul_pos (by norm_num) hA) hsin) hAB)
    rcases Nat.lt_or_ge (i + k) (2 * N + 1) with hlt | hge
    · exact ⟨i + k, by omega, hX⟩
    · obtain ⟨m, hm⟩ : ∃ m, i + k = m + (2 * N + 1) := ⟨i + k - (2 * N + 1), by omega⟩
      refine ⟨m, by omega, ?_⟩
      rw [hX, ← cpt_periodic c0 c1 ρ (θ + (m : ℝ) * φ)]
      congr 1
      rw [hm]
      push_cast
      linear_combination hclose
  ·
    have ha := chd_rank_step S hmono hmem hb1 hbN ha1 haN hc
    have ha' : (a : ℝ) = b + 1 := by exact_mod_cast ha
    have hX : X = cpt c0 c1 ρ (θ + ((i + a : ℕ) : ℝ) * φ) := by
      apply geo_two_dist_side (a := cpt c0 c1 ρ (θ + i * φ))
        (b := cpt c0 c1 ρ (θ + ((i + 1 : ℕ) : ℝ) * φ))
      · rw [hda, dist_comm (cpt c0 c1 ρ (θ + ((i + a : ℕ) : ℝ) * φ)), cpt_dist_chd]
        congr 1
        push_cast
        ring
      · rw [hdb, dist_comm (cpt c0 c1 ρ (θ + ((i + a : ℕ) : ℝ) * φ)), cpt_dist_chd]
        congr 1
        push_cast
        linear_combination (-φ) * ha'
      · exact hleft i hi
      · have e2 : θ + ((i + a : ℕ) : ℝ) * φ
            = θ + (i : ℝ) * φ + 2 * ((b : ℝ) * φ / 2 + φ / 2) := by
          push_cast
          linear_combination φ * ha'
        rw [e1, e2, cpt_cross]
        have q1 : 0 < (b : ℝ) * φ := mul_pos (by linarith) hφ
        have q2 : (b : ℝ) * φ ≤ N * φ := mul_le_mul_of_nonneg_right hbNR hφ.le
        have q3 : (a : ℝ) * φ ≤ N * φ := mul_le_mul_of_nonneg_right haNR hφ.le
        have q4 : (a : ℝ) * φ = (b : ℝ) * φ + φ := by rw [ha']; ring
        have hA : 0 < Real.sin ((b : ℝ) * φ / 2) :=
          Real.sin_pos_of_pos_of_lt_pi (by linarith) (by linarith)
        have hAB : 0 < Real.sin ((b : ℝ) * φ / 2 + φ / 2) :=
          Real.sin_pos_of_pos_of_lt_pi (by linarith) (by linarith)
        have hρ2 : 0 < ρ ^ 2 := by positivity
        exact mul_pos hρ2 (mul_pos (mul_pos (mul_pos (by norm_num) hA) hsin) hAB)
    exact ⟨i + a, by omega, hX⟩

theorem polygon_order {N : ℕ} {c0 c1 ρ θ φ : ℝ} (hφ : 0 < φ)
    (hclose : (2 * (N : ℝ) + 1) * φ = 2 * Real.pi) {m m' : ℕ} (hm : m ≤ 2 * N)
    (h : 0 < cross2 (cpt c0 c1 ρ (θ + m * φ) - cpt c0 c1 ρ θ)
      (cpt c0 c1 ρ (θ + m' * φ) - cpt c0 c1 ρ θ)) : m < m' := by
  by_contra hge
  push Not at hge
  rw [cross2_swap] at h
  have e1 : θ + (m' : ℝ) * φ = θ + 2 * ((m' : ℝ) * φ / 2) := by ring
  have e2 : θ + (m : ℝ) * φ = θ + 2 * (((m : ℝ) - m') * φ / 2 + (m' : ℝ) * φ / 2) := by ring
  rw [e1, e2, cpt_cross] at h
  have g1 : (m' : ℝ) ≤ m := by exact_mod_cast hge
  have g2 : (m : ℝ) ≤ 2 * N := by exact_mod_cast hm
  have g3 : (0 : ℝ) ≤ m' := Nat.cast_nonneg m'
  have q1 : 0 ≤ (m' : ℝ) * φ := mul_nonneg g3 hφ.le
  have q2 : 0 ≤ ((m : ℝ) - m') * φ := mul_nonneg (by linarith) hφ.le
  have q3 : (m : ℝ) * φ ≤ 2 * N * φ := mul_le_mul_of_nonneg_right g2 hφ.le
  have q4 : ((m : ℝ) - m') * φ = (m : ℝ) * φ - (m' : ℝ) * φ := by ring
  have hA : 0 ≤ Real.sin (((m : ℝ) - m') * φ / 2) :=
    Real.sin_nonneg_of_nonneg_of_le_pi (by linarith) (by linarith)
  have hB : 0 ≤ Real.sin ((m' : ℝ) * φ / 2) :=
    Real.sin_nonneg_of_nonneg_of_le_pi (by linarith) (by linarith)
  have hAB : 0 ≤ Real.sin (((m : ℝ) - m') * φ / 2 + (m' : ℝ) * φ / 2) :=
    Real.sin_nonneg_of_nonneg_of_le_pi (by linarith) (by linarith)
  have hnn : 0 ≤ ρ ^ 2 * (4 * Real.sin (((m : ℝ) - m') * φ / 2) * Real.sin ((m' : ℝ) * φ / 2)
      * Real.sin (((m : ℝ) - m') * φ / 2 + (m' : ℝ) * φ / 2)) :=
    mul_nonneg (sq_nonneg ρ) (mul_nonneg (mul_nonneg (mul_nonneg (by norm_num) hA) hB) hAB)
  linarith

theorem gap_lemma {N : ℕ} (hN : 2 ≤ N) (μ : ℕ → ℕ)
    (hrange : ∀ x, N + 2 ≤ x → x < 2 * N → N + 2 ≤ μ x ∧ μ x ≤ 2 * N)
    (hmono : ∀ x x', N + 2 ≤ x → x < x' → x' < 2 * N → μ x < μ x') :
    ∃ g, N + 2 ≤ g ∧ g ≤ 2 * N ∧ (∀ x, N + 2 ≤ x → x < g → μ x = x) ∧
      (∀ x, g ≤ x → x < 2 * N → μ x = x + 1) := by
  have lower : ∀ k, N + 2 + k < 2 * N → N + 2 + k ≤ μ (N + 2 + k) := by
    intro k
    induction k with
    | zero => intro h; exact (hrange _ (by omega) h).1
    | succ k ih =>
      intro h
      have h1 := ih (by omega)
      have h2 := hmono (N + 2 + k) (N + 2 + (k + 1)) (by omega) (by omega) h
      omega
  have lower' : ∀ x, N + 2 ≤ x → x < 2 * N → x ≤ μ x := by
    intro x h1 h2
    obtain ⟨k, rfl⟩ : ∃ k, x = N + 2 + k := ⟨x - (N + 2), by omega⟩
    exact lower k h2
  have upper : ∀ k x, N + 2 ≤ x → x + k + 1 = 2 * N → μ x ≤ x + 1 := by
    intro k
    induction k with
    | zero =>
      intro x h1 h2
      have h3 := (hrange x h1 (by omega)).2
      omega
    | succ k ih =>
      intro x h1 h2
      have h3 := ih (x + 1) (by omega) (by omega)
      have h4 := hmono x (x + 1) h1 (by omega) (by omega)
      omega
  have upper' : ∀ x, N + 2 ≤ x → x < 2 * N → μ x ≤ x + 1 := by
    intro x h1 h2
    exact upper (2 * N - x - 1) x h1 (by omega)
  have stepP : ∀ x, N + 2 ≤ x → x + 1 < 2 * N → μ x = x + 1 → μ (x + 1) = x + 2 := by
    intro x h1 h2 h3
    have h4 := hmono x (x + 1) h1 (by omega) h2
    have h5 := upper' (x + 1) (by omega) h2
    omega
  by_cases hex : ∃ x, N + 2 ≤ x ∧ x < 2 * N ∧ μ x = x + 1
  · obtain ⟨g, ⟨hg1, hg2, hg3⟩, hmin⟩ : ∃ g, (N + 2 ≤ g ∧ g < 2 * N ∧ μ g = g + 1) ∧
        ∀ x, x < g → ¬(N + 2 ≤ x ∧ x < 2 * N ∧ μ x = x + 1) :=
      ⟨Nat.find hex, Nat.find_spec hex, fun x hx => Nat.find_min hex hx⟩
    refine ⟨g, hg1, hg2.le, ?_, ?_⟩
    · intro x h1 h2
      have h3 := hmin x h2
      have h4 := lower' x h1 (by omega)
      have h5 := upper' x h1 (by omega)
      by_contra hne
      exact h3 ⟨h1, by omega, by omega⟩
    · have hind : ∀ k, g + k < 2 * N → μ (g + k) = g + k + 1 := by
        intro k
        induction k with
        | zero => intro _; exact hg3
        | succ k ih =>
          intro h
          have h1 := ih (by omega)
          have h2 := stepP (g + k) (by omega) (by omega) h1
          have e : g + (k + 1) = g + k + 1 := by omega
          rw [e, h2]
      intro x h1 h2
      obtain ⟨k, rfl⟩ : ∃ k, x = g + k := ⟨x - g, by omega⟩
      exact hind k h2
  · push Not at hex
    refine ⟨2 * N, by omega, le_rfl, ?_, ?_⟩
    · intro x h1 h2
      have h3 := hex x h1 h2
      have h4 := lower' x h1 h2
      have h5 := upper' x h1 h2
      omega
    · intro x h1 h2
      omega

theorem far_vertices_thm (N : ℕ) (v : ℕ → Pt) (hv : CcwPolygon (2 * N) v) (hN : 4 ≤ N)
    (S : Finset ℝ) (hS : ∀ i j, i < j → j < i + 2 * N → dist (v i) (v j) ∈ S)
    (hcard : S.card ≤ N) (hmax : ∀ i j, dist (v i) (v j) ≤ dist (v 0) (v (N + 1)))
    (hs : ∀ i, i ≤ N → dist (v i) (v (i + 1)) = dist (v 0) (v 1))
    (ht : ∀ i, i + 1 ≤ N → dist (v i) (v (i + 2)) = dist (v 0) (v 2)) :
    ∃ g : ℕ, ∃ s t : ℝ, N + 2 ≤ g ∧ g ≤ 2 * N ∧
      (∀ i, g ≤ i → i + 1 < g + 2 * N → dist (v i) (v (i + 1)) = s) ∧
      (∀ i, g ≤ i → i + 2 < g + 2 * N → dist (v i) (v (i + 2)) = t) := by
  obtain ⟨c0, c1, ρ, θ, φ, hρ, hφ, hclose, hcap⟩ := cap_polar hv hN S hS hcard hmax hs ht
  have hmem : ∀ j : ℕ, 1 ≤ j → j ≤ N → chd ρ (j * φ) ∈ S := by
    intro j h1 h2
    have h := hS 0 j (by omega) (by omega)
    rw [hcap 0 (by omega), hcap j (by omega), cpt_dist_chd] at h
    have e : θ + (j : ℝ) * φ - (θ + ((0 : ℕ) : ℝ) * φ) = j * φ := by
      push_cast
      ring
    rw [e] at h
    exact h
  have hfar : ∀ x, ∃ m : ℕ, N + 2 ≤ x → x < 2 * N →
      (N + 2 ≤ m ∧ m ≤ 2 * N ∧ v x = cpt c0 c1 ρ (θ + m * φ)) := by
    intro x
    by_cases hx : N + 2 ≤ x ∧ x < 2 * N
    · obtain ⟨hx1, hx2⟩ := hx
      have hXS : ∀ p : ℕ, p ≤ N + 1 → dist (v x) (cpt c0 c1 ρ (θ + p * φ)) ∈ S := by
        intro p hp
        rw [← hcap p hp, dist_comm]
        exact hS p x (by omega) (by omega)
      have hXc : ¬(v x 0 = c0 ∧ v x 1 = c1) := by
        rintro ⟨z0, z1⟩
        have h := hv.ccw 0 (N + 1) x (by omega) (by omega) (by omega)
        rw [hcap 0 (by omega), hcap (N + 1) le_rfl, centre_cross c0 c1 ρ _ _ z0 z1] at h
        have e : θ + ((N + 1 : ℕ) : ℝ) * φ - (θ + ((0 : ℕ) : ℝ) * φ) = φ / 2 + Real.pi := by
          push_cast
          linear_combination hclose / 2
        rw [e, Real.sin_add_pi] at h
        have hN1 : (4 : ℝ) ≤ N := by exact_mod_cast hN
        have hφπ : φ < Real.pi := by nlinarith
        have hsin : 0 < Real.sin (φ / 2) :=
          Real.sin_pos_of_pos_of_lt_pi (by linarith) (by linarith)
        have hρ2 : 0 < ρ ^ 2 := by positivity
        have : ρ ^ 2 * -Real.sin (φ / 2) < 0 := by nlinarith
        linarith
      have hleft : ∀ p : ℕ, p ≤ N →
          0 < cross2 (cpt c0 c1 ρ (θ + ((p + 1 : ℕ) : ℝ) * φ) - cpt c0 c1 ρ (θ + p * φ))
            (v x - cpt c0 c1 ρ (θ + p * φ)) := by
        intro p hp
        rw [← hcap p (by omega), ← hcap (p + 1) (by omega)]
        exact hv.ccw p (p + 1) x (by omega) (by omega) (by omega)
      obtain ⟨m, hm, hXm⟩ := far_on_polygon (by omega) hρ hφ hclose S hcard hmem hXS hXc hleft
      refine ⟨m, fun _ _ => ⟨?_, hm, hXm⟩⟩
      by_contra hlt
      push Not at hlt
      have hne : v m ≠ v x := hv.ne (by omega) (by omega) (by omega)
      exact hne (by rw [hcap m (by omega), hXm])
    · exact ⟨0, fun h1 h2 => absurd ⟨h1, h2⟩ hx⟩
  choose μ hμ using hfar
  have hmono : ∀ x x', N + 2 ≤ x → x < x' → x' < 2 * N → μ x < μ x' := by
    intro x x' h1 h2 h3
    obtain ⟨a1, a2, a3⟩ := hμ x h1 (by omega)
    obtain ⟨b1, b2, b3⟩ := hμ x' (by omega) h3
    have h := hv.ccw 0 x x' (by omega) h2 (by omega)
    rw [a3, b3, hcap 0 (by omega)] at h
    simp only [Nat.cast_zero, zero_mul, add_zero] at h
    exact polygon_order hφ hclose a2 h
  obtain ⟨g, hg1, hg2, hlow, hhigh⟩ := gap_lemma (by omega) μ
    (fun x h1 h2 => ⟨(hμ x h1 h2).1, (hμ x h1 h2).2.1⟩) hmono
  have hall : ∀ i, g ≤ i → i < g + 2 * N → v i = cpt c0 c1 ρ (θ + ((i : ℝ) + 1) * φ) := by
    intro i h1 h2
    rcases Nat.lt_or_ge i (2 * N) with h3 | h3
    · have h4 := (hμ i (by omega) h3).2.2
      rw [h4, hhigh i h1 h3]
      push_cast
      rfl
    · obtain ⟨k, rfl⟩ : ∃ k, i = k + 2 * N := ⟨i - 2 * N, by omega⟩
      rw [hv.per]
      have hk : v k = cpt c0 c1 ρ (θ + (k : ℝ) * φ) := by
        rcases Nat.lt_or_ge k (N + 2) with h4 | h4
        · exact hcap k (by omega)
        · have h5 := (hμ k h4 (by omega)).2.2
          rw [h5, hlow k h4 (by omega)]
      rw [hk, ← cpt_periodic]
      congr 1
      push_cast
      linear_combination (-1 : ℝ) * hclose
  refine ⟨g, chd ρ φ, chd ρ (2 * φ), hg1, hg2, ?_, ?_⟩
  · intro i h1 h2
    rw [hall i h1 (by omega), hall (i + 1) (by omega) (by omega), cpt_dist_chd]
    congr 1
    push_cast
    ring
  · intro i h1 h2
    rw [hall i h1 (by omega), hall (i + 2) (by omega) (by omega), cpt_dist_chd]
    congr 1
    push_cast
    ring

end E133

namespace E133

open E51 E71 E101

open scoped Classical

noncomputable def midChord (N : ℕ) (v : ℕ → Pt) (j : ℕ) : ℝ :=
  dist (v ((N + 1 - j) / 2)) (v ((N + 1 - j) / 2 + j))

theorem cap_run_of_runLemma (hR : RunLemma) (N : ℕ) (v : ℕ → Pt) (hv : CcwPolygon (2 * N) v)
    (hN : 4 ≤ N) (S : Finset ℝ) (hS : ∀ i j, i < j → j < i + 2 * N → dist (v i) (v j) ∈ S)
    (hcard : S.card ≤ N) (hmax : ∀ i j, dist (v i) (v j) ≤ dist (v 0) (v (N + 1)))
    (h2 : dist (v 2) (v (N + 1)) < dist (v 0) (v (N + 1)))
    (h0 : dist (v 0) (v (N - 1)) < dist (v 0) (v (N + 1))) :
    (∀ i, i ≤ N → dist (v i) (v (i + 1)) = dist (v 0) (v 1)) ∧
    (∀ i, i + 1 ≤ N → dist (v i) (v (i + 2)) = dist (v 0) (v 2)) := by
  have hmax' : ∀ i j, i < j → j < i + 2 * N → dist (v i) (v j) ≤ dist (v 0) (v (N + 1)) :=
    fun i j _ _ => hmax i j
  have hpat := double_diameter_pattern hv (by omega) S hS hcard hmax' h0 h2
  have hlow := double_diameter_lower hv (by omega) S hS hmax'
  obtain ⟨hnA, hnB⟩ := double_diameter_nested hv (by omega) S hS hcard hmax' h0 h2
  have hSc : ∀ x y, x < y → y ≤ N + 1 → dist (v x) (v y) ∈ S :=
    fun x y hxy hy => hS x y hxy (by omega)
  have heS : ∀ j, 1 ≤ j → j ≤ N → midChord N v j ∈ S := fun j h1 h2 =>
    hSc ((N + 1 - j) / 2) ((N + 1 - j) / 2 + j) (by omega) (by omega)
  have herk : ∀ j, 1 ≤ j → j ≤ N → rk S (midChord N v j) + 1 = j := by
    intro j h1 h2
    have h := hpat ((N + 1 - j) / 2) ((N + 1 - j) / 2 + j) (by omega) (by omega) (by omega)
      (by omega) (by omega)
    unfold midChord
    omega
  have key : ∀ x y, x < y → y ≤ N + 1 → ¬(x = 0 ∧ y = N + 1) →
      dist (v x) (v y) = midChord N v (y - x) := by
    apply hR (N + 1) v (midChord N v) (by omega)
    · intro i j k hij hjk hk
      exact hv.ccw i j k hij hjk (by omega)
    · intro j h1 h2
      have a := herk j h1 (by omega)
      have b := herk (j + 1) (by omega) (by omega)
      exact lt_of_rk_lt (S := S) (by omega)
    · intro x y hxy hy hne h1 h2
      apply eq_of_rk_eq (hSc x y hxy hy) (heS (y - x) (by omega) (by omega))
      have a := hpat x y hxy hy hne (by omega) (by omega)
      have b := herk (y - x) (by omega) (by omega)
      omega
    · intro x y hxy hy hne
      apply le_of_rk_le (hSc x y hxy hy)
      have a := hlow x y hxy hy hne
      have b := herk (y - x) (by omega) (by omega)
      omega
    · intro x z y hxz hzy hsum
      have h := hnA x (by omega) x z le_rfl hxz (by omega) (by omega)
      have e : N - x = y := by omega
      rw [e] at h
      exact h
    · intro x z y hxz hzy hy hsum
      obtain ⟨i, rfl⟩ : ∃ i, x = 1 + i := ⟨x - 1, by omega⟩
      have h := hnB i (by omega) z y (by omega) hzy (by omega) (by omega)
      have e : N + 1 - i = y := by omega
      rw [e] at h
      exact h
    · intro x y hxy hy
      apply le_of_rk_le (hSc x y hxy hy)
      have b := herk 1 le_rfl (by omega)
      omega
    · intro x y j hxy hy h1 h2 hlt
      apply le_of_rk_le (hSc x y hxy hy)
      have a := rk_lt_of_lt (heS j h1 (by omega)) hlt
      have b := herk j h1 (by omega)
      have c := herk (j + 1) (by omega) (by omega)
      omega
  constructor
  · intro i hi
    have a := key i (i + 1) (by omega) (by omega) (by omega)
    have b := key 0 1 (by omega) (by omega) (by omega)
    have e : i + 1 - i = 1 - 0 := by omega
    rw [a, b, e]
  · intro i hi
    have a := key i (i + 2) (by omega) (by omega) (by omega)
    have b := key 0 2 (by omega) (by omega) (by omega)
    have e : i + 2 - i = 2 - 0 := by omega
    rw [a, b, e]

theorem M_of_runLemma (hR : E101.RunLemma) : E101.M :=
  M_of_geo_and_two_parts hR E51.geo_ExtendFront E51.geo_ExtendBack (cap_run_of_runLemma hR)
    far_vertices_thm

theorem doubleDiameterRegular_of_runLemma (hR : E101.RunLemma) : DoubleDiameterRegular :=
  doubleDiameterRegular_of_M (M_of_runLemma hR)

theorem rEven_of_runLemma (hR : E101.RunLemma) : REven :=
  rEven_of_M (M_of_runLemma hR)

theorem statement_M : E101.M :=
  M_of_runLemma E51.geo_RunLemma

theorem doubleDiameterRegular : DoubleDiameterRegular :=
  doubleDiameterRegular_of_runLemma E51.geo_RunLemma

theorem rEven : REven :=
  rEven_of_runLemma E51.geo_RunLemma

end E133


-- Circles
namespace E59

open scoped Classical
open OMA.S_erdos_132 (pairMultiplicity rareDistances)

theorem exists_pt (a b : ℝ) : ∃ p : EuclideanSpace ℝ (Fin 2), p 0 = a ∧ p 1 = b :=
  ⟨!₂[a, b], by simp, by simp⟩

theorem eq_of_sq_eq {a b : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) (h : a ^ 2 = b ^ 2) : a = b := by
  have h2 : (a - b) * (a + b) = 0 := by linear_combination h
  rcases mul_eq_zero.mp h2 with h3 | h3 <;> linarith
/-- A point of the circle is at distance `ρ` from the centre. -/
theorem dist_centre (c p : EuclideanSpace ℝ (Fin 2)) (ρ A : ℝ) (hρ : 0 < ρ)
    (hp0 : p 0 = c 0 + ρ * Real.cos A) (hp1 : p 1 = c 1 + ρ * Real.sin A) : dist p c = ρ := by
  have h : dist p c ^ 2 = ρ ^ 2 := by
    rw [E51.ec_dist_sq, hp0, hp1]
    have h2 := Real.cos_sq_add_sin_sq A
    linear_combination (ρ ^ 2) * h2
  exact eq_of_sq_eq dist_nonneg hρ.le h

/-- Two circles with different centres have at most two common points. -/
theorem two_circle_card (c p : EuclideanSpace ℝ (Fin 2)) (hne : c ≠ p) (ρ d : ℝ)
    (B : Finset (EuclideanSpace ℝ (Fin 2)))
    (hB : ∀ q ∈ B, dist q c = ρ ∧ dist q p = d) : B.card ≤ 2 := by
  by_contra hcon
  have h3 : 2 < B.card := by omega
  obtain ⟨q1, h1, q2, h2, q3, h3', h12, h13, h23⟩ := Finset.two_lt_card.mp h3
  have hfin : Module.finrank ℝ (EuclideanSpace ℝ (Fin 2)) = 2 := by simp
  have h4 := EuclideanGeometry.eq_of_dist_eq_of_dist_eq_of_finrank_eq_two hfin hne h12
    (hB q1 h1).1 (hB q2 h2).1 (hB q3 h3').1 (hB q1 h1).2 (hB q2 h2).2 (hB q3 h3').2
  rcases h4 with h | h
  · exact h13 h.symm
  · exact h23 h.symm

/-- If every point has at most two partners at distance `d`, then `d` occurs at most `A.card`
times. -/
theorem mult_le_of_two (A : Finset (EuclideanSpace ℝ (Fin 2))) (d : ℝ)
    (h : ∀ p ∈ A, (A.filter (fun q => dist p q = d)).card ≤ 2) :
    OMA.S_erdos_132.pairMultiplicity A d ≤ A.card := by
  have hcard : (A.offDiag.filter (fun e => dist e.1 e.2 = d)).card ≤ 2 * A.card := by
    refine Finset.card_le_mul_card_image_of_maps_to (f := Prod.fst) ?_ 2 ?_
    · intro e he
      exact (Finset.mem_offDiag.mp (Finset.mem_filter.mp he).1).1
    · intro p hp
      refine le_trans ?_ (h p hp)
      apply Finset.card_le_card_of_injOn Prod.snd
      · intro e he
        have he' := Finset.mem_filter.mp (Finset.mem_coe.mp he)
        have he'' := Finset.mem_filter.mp he'.1
        have hmem := Finset.mem_offDiag.mp he''.1
        refine Finset.mem_coe.mpr (Finset.mem_filter.mpr ⟨hmem.2.1, ?_⟩)
        rw [← he'.2]
        exact he''.2
      · intro e1 he1 e2 he2 h12
        have h1 := (Finset.mem_filter.mp (Finset.mem_coe.mp he1)).2
        have h2 := (Finset.mem_filter.mp (Finset.mem_coe.mp he2)).2
        exact Prod.ext (by rw [h1, h2]) h12
  have h4 : (A.offDiag.filter (fun e => dist e.1 e.2 = d)).card / 2 ≤ A.card := by omega
  unfold OMA.S_erdos_132.pairMultiplicity
  convert h4

end E59

namespace Round132

open scoped Classical
open Finset OMA.S_erdos_132

theorem odd_circle : OddCircle := by
  intro C hp ho hn hd
  obtain ⟨z,R,θ,hR,h⟩ := E51.R_odd_regular C hp ho hn hd
  refine ⟨z,R,?_⟩
  intro p hmem
  obtain ⟨j,_,h0,h1⟩ := (h p).mp hmem
  exact E59.dist_centre z p R _ hR h0 h1

end Round132

-- The six-point case
section
open Finset Prod
open scoped Classical
open OMA.S_erdos_132 (pairMultiplicity rareDistances)

namespace Erdos132R1H1R2H1

private abbrev Pt := EuclideanSpace ℝ (Fin 2)

private lemma dist_sq_eq (p q : Pt) :
    dist p q ^ 2 = (p 0 - q 0) ^ 2 + (p 1 - q 1) ^ 2 := by
  rw [EuclideanSpace.dist_eq, Real.sq_sqrt (sum_nonneg fun _ _ => sq_nonneg _),
    Fin.sum_univ_two]
  simp only [Real.dist_eq, sq_abs]

private lemma eq_of_coord_eq {p q : Pt} (h0 : p 0 = q 0) (h1 : p 1 = q 1) : p = q := by
  have hsq : dist p q ^ 2 = 0 := by rw [dist_sq_eq, h0, h1]; ring
  exact dist_eq_zero.mp (sq_eq_zero_iff.mp hsq)

private def ptLt (p q : Pt) : Prop :=
  p 0 < q 0 ∨ (p 0 = q 0 ∧ p 1 < q 1)

private lemma ptLt_asymm {p q : Pt} (h : ptLt p q) : ¬ ptLt q p := by
  rcases h with h | ⟨h0, h1⟩ <;> rintro (h' | ⟨h0', h1'⟩) <;> linarith

private lemma ptLt_or_of_ne {p q : Pt} (hne : p ≠ q) : ptLt p q ∨ ptLt q p := by
  rcases lt_trichotomy (p 0) (q 0) with h | h0 | h
  · exact Or.inl (Or.inl h)
  · rcases lt_trichotomy (p 1) (q 1) with h1 | h1 | h1
    · exact Or.inl (Or.inr ⟨h0, h1⟩)
    · exact False.elim (hne (eq_of_coord_eq h0 h1))
    · exact Or.inr (Or.inr ⟨h0.symm, h1⟩)
  · exact Or.inr (Or.inl h)

private lemma two_mul_pairMultiplicity (A : Finset Pt) (d : ℝ) :
    2 * pairMultiplicity A d = (A.offDiag.filter (fun p => dist p.1 p.2 = d)).card := by
  set S := A.offDiag.filter (fun p => dist p.1 p.2 = d)
  set S1 := S.filter (fun p => ptLt p.1 p.2)
  set S2 := S.filter (fun p => ptLt p.2 p.1)
  have hdisj : Disjoint S1 S2 := by
    rw [disjoint_left]
    intro p hp1 hp2
    exact ptLt_asymm (mem_filter.mp hp1).2 (mem_filter.mp hp2).2
  have hunion : S1 ∪ S2 = S := by
    ext p
    simp only [S1, S2, mem_union, mem_filter]
    constructor
    · rintro (⟨h, _⟩ | ⟨h, _⟩) <;> exact h
    · intro hp
      have hne : p.1 ≠ p.2 := (mem_offDiag.mp (mem_filter.mp hp).1).2.2
      rcases ptLt_or_of_ne hne with h | h
      · exact Or.inl ⟨hp, h⟩
      · exact Or.inr ⟨hp, h⟩
  have hcard : S1.card = S2.card := by
    refine card_bij (fun p _ => p.swap) ?_ ?_ ?_
    · intro p hp
      rcases mem_filter.mp hp with ⟨hpS, hlt⟩
      rcases mem_filter.mp hpS with ⟨hpo, hdist⟩
      rcases mem_offDiag.mp hpo with ⟨hp1, hp2, hne⟩
      refine mem_filter.mpr ⟨mem_filter.mpr
        ⟨mem_offDiag.mpr ⟨hp2, hp1, hne.symm⟩, ?_⟩, hlt⟩
      change dist p.2 p.1 = d
      rw [dist_comm]; exact hdist
    · intro p _ q _ h
      exact swap_injective h
    · intro p hp
      rcases mem_filter.mp hp with ⟨hpS, hlt⟩
      rcases mem_filter.mp hpS with ⟨hpo, hdist⟩
      rcases mem_offDiag.mp hpo with ⟨hp1, hp2, hne⟩
      refine ⟨p.swap, mem_filter.mpr ⟨mem_filter.mpr
        ⟨mem_offDiag.mpr ⟨hp2, hp1, hne.symm⟩, ?_⟩, hlt⟩, swap_swap p⟩
      change dist p.2 p.1 = d
      rw [dist_comm]; exact hdist
  have hS : S.card = 2 * S1.card := by
    rw [← hunion, card_union_of_disjoint hdisj, hcard, two_mul]
  change 2 * (S.card / 2) = S.card
  omega

private lemma pairMultiplicity_pos_of_mem_image {A : Finset Pt} {d : ℝ}
    (hd : d ∈ A.offDiag.image (fun p => dist p.1 p.2)) :
    1 ≤ pairMultiplicity A d := by
  rcases mem_image.mp hd with ⟨p, hp, rfl⟩
  have hmem : p ∈ A.offDiag.filter (fun q => dist q.1 q.2 = dist p.1 p.2) :=
    mem_filter.mpr ⟨hp, rfl⟩
  have hpos : 0 < (A.offDiag.filter (fun q => dist q.1 q.2 = dist p.1 p.2)).card :=
    card_pos.mpr ⟨p, hmem⟩
  have h2 := two_mul_pairMultiplicity A (dist p.1 p.2)
  omega

private lemma mem_rareDistances_iff (A : Finset Pt) (d : ℝ) :
    d ∈ rareDistances A ↔
      d ∈ A.offDiag.image (fun p => dist p.1 p.2) ∧ pairMultiplicity A d ≤ A.card := by
  simp only [rareDistances, mem_filter]
  constructor
  · rintro ⟨hd, _, hle⟩; exact ⟨hd, hle⟩
  · rintro ⟨hd, hle⟩; exact ⟨hd, pairMultiplicity_pos_of_mem_image hd, hle⟩

private lemma two_mul_sum_pairMultiplicity (A : Finset Pt) :
    2 * ∑ d ∈ A.offDiag.image (fun p => dist p.1 p.2), pairMultiplicity A d =
      A.card * (A.card - 1) := by
  rw [mul_sum]
  have h1 :
      ∑ d ∈ A.offDiag.image (fun p => dist p.1 p.2), 2 * pairMultiplicity A d =
        ∑ d ∈ A.offDiag.image (fun p => dist p.1 p.2),
          (A.offDiag.filter (fun p => dist p.1 p.2 = d)).card :=
    sum_congr rfl fun d _ => two_mul_pairMultiplicity A d
  rw [h1, ← card_eq_sum_card_image (fun p => dist p.1 p.2) A.offDiag,
    offDiag_card, Nat.mul_sub_left_distrib, mul_one]

private lemma two_mul_pairMultiplicity_eq_sum_deg (A : Finset Pt) (d : ℝ) :
    2 * pairMultiplicity A d =
      ∑ v ∈ A, ((A.erase v).filter (fun u => dist v u = d)).card := by
  rw [two_mul_pairMultiplicity]
  set S := A.offDiag.filter (fun p => dist p.1 p.2 = d)
  have hmaps : ∀ p ∈ S, p.1 ∈ A := fun p hp =>
    (mem_offDiag.mp (mem_filter.mp hp).1).1
  rw [card_eq_sum_card_fiberwise hmaps]
  refine sum_congr rfl fun v hv => ?_
  refine card_bij (fun p _ => p.2) ?_ ?_ ?_
  · intro p hp
    rcases mem_filter.mp hp with ⟨hpS, hp1⟩
    rcases mem_filter.mp hpS with ⟨hpo, hdist⟩
    rcases mem_offDiag.mp hpo with ⟨_, hp2, hne⟩
    refine mem_filter.mpr ⟨mem_erase.mpr ⟨?_, hp2⟩, ?_⟩
    · intro heq; exact hne (hp1.trans heq.symm)
    · simpa only [hp1] using hdist
  · intro p hp q hq h2
    have hp1 : p.1 = v := (mem_filter.mp hp).2
    have hq1 : q.1 = v := (mem_filter.mp hq).2
    exact Prod.ext (hp1.trans hq1.symm) h2
  · intro u hu
    rcases mem_filter.mp hu with ⟨hue, hdist⟩
    rcases mem_erase.mp hue with ⟨hne, huA⟩
    exact ⟨(v, u), mem_filter.mpr ⟨mem_filter.mpr
      ⟨mem_offDiag.mpr ⟨hv, huA, hne.symm⟩, hdist⟩, rfl⟩, rfl⟩

private lemma equilateral_fourth_point_cases {x y R da db dc : ℝ}
    (h1 : 3 * x ^ 2 + y ^ 2 = 3 * da)
    (h2 : 3 * (x - 1) ^ 2 + y ^ 2 = 3 * db)
    (h3 : 3 * (x - 1 / 2) ^ 2 + (y - 3 / 2) ^ 2 = 3 * dc)
    (ha : da = 1 ∨ da = R) (hb : db = 1 ∨ db = R) (hc : dc = 1 ∨ dc = R)
    (hda : 0 < da) (hdb : 0 < db) (hdc : 0 < dc) :
    (R = 1 / 3 ∧ x = 1 / 2 ∧ y = 1 / 2) ∨
    (R = 3 ∧ ((x = 1 / 2 ∧ y = -3 / 2) ∨ (x = -1 / 2 ∧ y = 3 / 2) ∨ (x = 3 / 2 ∧ y = 3 / 2))) ∨
    (R ^ 2 - 4 * R + 1 = 0 ∧
      ((x = 1 / 2 ∧ y = (2 * R - 1) / 2) ∨
       (x = R / 2 ∧ y = (2 - R) / 2) ∨
       (x = (2 - R) / 2 ∧ y = (2 - R) / 2))) := by
  have hx : x = (1 + da - db) / 2 := by linarith
  have hy : y = (1 + da + db - 2 * dc) / 2 := by linarith
  rcases ha with ha | ha <;> rcases hb with hb | hb <;> rcases hc with hc | hc <;>
    rw [ha] at h1 hx hy hda <;> rw [hb] at h2 hx hy hdb <;> rw [hc] at h3 hy hdc
  · exfalso; nlinarith only [h1, hx, hy]
  · right; left
    have hR : R = 3 := by nlinarith only [h1, hx, hy, hdc]
    exact ⟨hR, Or.inl ⟨by linarith only [hx], by linarith only [hy, hR]⟩⟩
  · right; left
    have hR : R = 3 := by nlinarith only [h1, hx, hy, hdb]
    exact ⟨hR, Or.inr (Or.inl ⟨by linarith only [hx, hR], by linarith only [hy, hR]⟩)⟩
  · right; right
    refine ⟨by nlinarith only [h1, hx, hy],
      Or.inr (Or.inr ⟨by linarith only [hx], by linarith only [hy]⟩)⟩
  · right; left
    have hR : R = 3 := by nlinarith only [h1, hx, hy, hda]
    exact ⟨hR, Or.inr (Or.inr ⟨by linarith only [hx, hR], by linarith only [hy, hR]⟩)⟩
  · right; right
    refine ⟨by nlinarith only [h1, hx, hy],
      Or.inr (Or.inl ⟨by linarith only [hx], by linarith only [hy]⟩)⟩
  · right; right
    refine ⟨by nlinarith only [h1, hx, hy],
      Or.inl ⟨by linarith only [hx], by linarith only [hy]⟩⟩
  · left
    exact ⟨by nlinarith only [h1, hx, hy], by linarith only [hx], by linarith only [hy]⟩

private lemma no_two_fourth_points {xp yp xq yq R dpq : ℝ}
    (hpq_eq : 3 * (xp - xq) ^ 2 + (yp - yq) ^ 2 = 3 * dpq)
    (hpq_pos : 0 < dpq) (hpq_or : dpq = 1 ∨ dpq = R)
    (hp_cases :
      (R = 1 / 3 ∧ xp = 1 / 2 ∧ yp = 1 / 2) ∨
      (R = 3 ∧ ((xp = 1 / 2 ∧ yp = -3 / 2) ∨ (xp = -1 / 2 ∧ yp = 3 / 2) ∨
        (xp = 3 / 2 ∧ yp = 3 / 2))) ∨
      (R ^ 2 - 4 * R + 1 = 0 ∧
        ((xp = 1 / 2 ∧ yp = (2 * R - 1) / 2) ∨
         (xp = R / 2 ∧ yp = (2 - R) / 2) ∨
         (xp = (2 - R) / 2 ∧ yp = (2 - R) / 2))))
    (hq_cases :
      (R = 1 / 3 ∧ xq = 1 / 2 ∧ yq = 1 / 2) ∨
      (R = 3 ∧ ((xq = 1 / 2 ∧ yq = -3 / 2) ∨ (xq = -1 / 2 ∧ yq = 3 / 2) ∨
        (xq = 3 / 2 ∧ yq = 3 / 2))) ∨
      (R ^ 2 - 4 * R + 1 = 0 ∧
        ((xq = 1 / 2 ∧ yq = (2 * R - 1) / 2) ∨
         (xq = R / 2 ∧ yq = (2 - R) / 2) ∨
         (xq = (2 - R) / 2 ∧ yq = (2 - R) / 2)))) : False := by
  rcases hp_cases with ⟨hR, hxp, hyp⟩ | ⟨hR, hp3⟩ | ⟨hR, hp3⟩ <;>
    rcases hq_cases with ⟨hR', hxq, hyq⟩ | ⟨hR', hq3⟩ | ⟨hR', hq3⟩
  · nlinarith only [hpq_eq, hpq_pos, hxp, hyp, hxq, hyq]
  · linarith only [hR, hR']
  · rw [hR] at hR'; norm_num at hR'
  · linarith only [hR, hR']
  · rcases hp3 with ⟨hxp, hyp⟩ | ⟨hxp, hyp⟩ | ⟨hxp, hyp⟩ <;>
      rcases hq3 with ⟨hxq, hyq⟩ | ⟨hxq, hyq⟩ | ⟨hxq, hyq⟩ <;>
      rcases hpq_or with hd | hd <;>
      nlinarith only [hpq_eq, hpq_pos, hR, hxp, hyp, hxq, hyq, hd]
  · rw [hR] at hR'; norm_num at hR'
  · rw [hR'] at hR; norm_num at hR
  · rw [hR'] at hR; norm_num at hR
  · have h_not_2R : dpq ≠ 2 * R := by
      intro h2R
      rcases hpq_or with hd | hd
      · have hval : R = 1 / 2 := by linarith only [h2R, hd]
        rw [hval] at hR; norm_num at hR
      · have hval : R = 0 := by linarith only [h2R, hd]
        rw [hval] at hR; norm_num at hR
    rcases hp3 with ⟨hxp, hyp⟩ | ⟨hxp, hyp⟩ | ⟨hxp, hyp⟩ <;>
      rcases hq3 with ⟨hxq, hyq⟩ | ⟨hxq, hyq⟩ | ⟨hxq, hyq⟩
    · rw [hxp, hyp, hxq, hyq] at hpq_eq; linarith only [hpq_eq, hpq_pos]
    · exact h_not_2R (by rw [hxp, hyp, hxq, hyq] at hpq_eq; linarith only [hpq_eq, hR])
    · exact h_not_2R (by rw [hxp, hyp, hxq, hyq] at hpq_eq; linarith only [hpq_eq, hR])
    · exact h_not_2R (by rw [hxp, hyp, hxq, hyq] at hpq_eq; linarith only [hpq_eq, hR])
    · rw [hxp, hyp, hxq, hyq] at hpq_eq; linarith only [hpq_eq, hpq_pos]
    · exact h_not_2R (by rw [hxp, hyp, hxq, hyq] at hpq_eq; linarith only [hpq_eq, hR])
    · exact h_not_2R (by rw [hxp, hyp, hxq, hyq] at hpq_eq; linarith only [hpq_eq, hR])
    · exact h_not_2R (by rw [hxp, hyp, hxq, hyq] at hpq_eq; linarith only [hpq_eq, hR])
    · rw [hxp, hyp, hxq, hyq] at hpq_eq; linarith only [hpq_eq, hpq_pos]

private lemma no_equilateral_in_five_two_dist {a b c p q : Pt} {s t : ℝ}
    (hab_ne : a ≠ b) (hap : a ≠ p) (hbp : b ≠ p) (hcp : c ≠ p)
    (haq : a ≠ q) (hbq : b ≠ q) (hcq : c ≠ q) (hpq : p ≠ q)
    (hab : dist a b = s) (hbc : dist b c = s) (hca : dist c a = s)
    (hpa : dist p a = s ∨ dist p a = t) (hpb : dist p b = s ∨ dist p b = t)
    (hpc : dist p c = s ∨ dist p c = t)
    (hqa : dist q a = s ∨ dist q a = t) (hqb : dist q b = s ∨ dist q b = t)
    (hqc : dist q c = s ∨ dist q c = t)
    (hpq_d : dist p q = s ∨ dist p q = t) : False := by
  have hs : 0 < s := hab ▸ dist_pos.mpr hab_ne
  have hs2 : 0 < s ^ 2 := sq_pos_of_pos hs
  set u0 := b 0 - a 0
  set u1 := b 1 - a 1
  set v0 := 2 * (c 0 - a 0) - u0
  set v1 := 2 * (c 1 - a 1) - u1
  have hu : u0 ^ 2 + u1 ^ 2 = s ^ 2 := by
    have h := dist_sq_eq a b; rw [hab] at h; linarith
  have hca_sq : (c 0 - a 0) ^ 2 + (c 1 - a 1) ^ 2 = s ^ 2 := by
    have h := dist_sq_eq c a; rw [hca] at h; linarith
  have hbc_sq : (b 0 - c 0) ^ 2 + (b 1 - c 1) ^ 2 = s ^ 2 := by
    have h := dist_sq_eq b c; rw [hbc] at h; linarith
  have hcb_diff : (c 0 - a 0 - u0) ^ 2 + (c 1 - a 1 - u1) ^ 2 = s ^ 2 := by
    have h0 : c 0 - a 0 - u0 = -(b 0 - c 0) := by dsimp only [u0]; ring
    have h1 : c 1 - a 1 - u1 = -(b 1 - c 1) := by dsimp only [u1]; ring
    rw [h0, h1]; nlinarith
  have huv : u0 * v0 + u1 * v1 = 0 := by
    dsimp only [v0, v1]; linarith
  have hv : v0 ^ 2 + v1 ^ 2 = 3 * s ^ 2 := by
    dsimp only [v0, v1]; linarith
  let X : Pt → ℝ := fun z => ((z 0 - a 0) * u0 + (z 1 - a 1) * u1) / s ^ 2
  let Y : Pt → ℝ := fun z => ((z 0 - a 0) * v0 + (z 1 - a 1) * v1) / s ^ 2
  have hdist_xy : ∀ z w : Pt,
      3 * (X z - X w) ^ 2 + (Y z - Y w) ^ 2 = 3 * (dist z w ^ 2 / s ^ 2) := by
    intro z w
    set dx := z 0 - w 0
    set dy := z 1 - w 1
    have hX : X z - X w = (dx * u0 + dy * u1) / s ^ 2 := by
      dsimp only [X, dx, dy]; ring
    have hY : Y z - Y w = (dx * v0 + dy * v1) / s ^ 2 := by
      dsimp only [Y, dx, dy]; ring
    rw [hX, hY, dist_sq_eq z w]
    have hdet : (u0 * v1 - u1 * v0) ^ 2 = 3 * s ^ 4 := by
      have hid0 : (u0 * v1 - u1 * v0) ^ 2 =
          (u0 ^ 2 + u1 ^ 2) * (v0 ^ 2 + v1 ^ 2) - (u0 * v0 + u1 * v1) ^ 2 := by ring
      rw [hid0, hu, hv, huv]; ring
    have hid :
        (v0 ^ 2 + v1 ^ 2) * (dx * u0 + dy * u1) ^ 2 +
          (u0 ^ 2 + u1 ^ 2) * (dx * v0 + dy * v1) ^ 2 -
          2 * (u0 * v0 + u1 * v1) * (dx * u0 + dy * u1) * (dx * v0 + dy * v1) =
          (u0 * v1 - u1 * v0) ^ 2 * (dx ^ 2 + dy ^ 2) := by ring
    have hnum :
        3 * s ^ 2 * (dx * u0 + dy * u1) ^ 2 + s ^ 2 * (dx * v0 + dy * v1) ^ 2 =
          3 * s ^ 4 * (dx ^ 2 + dy ^ 2) := by
      rw [hu, hv, huv, hdet] at hid; linarith only [hid]
    have hs2_ne : s ^ 2 ≠ 0 := ne_of_gt hs2
    have hnum' :
        3 * (dx * u0 + dy * u1) ^ 2 + (dx * v0 + dy * v1) ^ 2 =
          3 * s ^ 2 * (dx ^ 2 + dy ^ 2) := by
      apply mul_left_cancel₀ hs2_ne
      linarith only [hnum]
    have hgoal :
        3 * ((dx * u0 + dy * u1) / s ^ 2) ^ 2 + ((dx * v0 + dy * v1) / s ^ 2) ^ 2 =
          (3 * (dx * u0 + dy * u1) ^ 2 + (dx * v0 + dy * v1) ^ 2) / s ^ 4 := by ring
    rw [hgoal, hnum']
    have hs4 : s ^ 4 = s ^ 2 * s ^ 2 := by ring
    rw [hs4]
    field_simp [hs2_ne]
    rfl
  have hXa : X a = 0 := by dsimp only [X]; ring
  have hYa : Y a = 0 := by dsimp only [Y]; ring
  have hXb : X b = 1 := by
    dsimp only [X]
    have hnum : (b 0 - a 0) * u0 + (b 1 - a 1) * u1 = s ^ 2 := by
      dsimp only [u0, u1] at hu ⊢; linarith
    rw [hnum, div_self (ne_of_gt hs2)]
  have hYb : Y b = 0 := by
    dsimp only [Y]
    have hnum : (b 0 - a 0) * v0 + (b 1 - a 1) * v1 = 0 := by
      dsimp only [u0, u1] at huv; linarith
    rw [hnum, zero_div]
  have hXc : X c = 1 / 2 := by
    dsimp only [X]
    have hnum : (c 0 - a 0) * u0 + (c 1 - a 1) * u1 = s ^ 2 / 2 := by linarith
    rw [hnum]; field_simp [ne_of_gt hs2]
  have hYc : Y c = 3 / 2 := by
    dsimp only [Y]
    have hnum : (c 0 - a 0) * v0 + (c 1 - a 1) * v1 = 3 * s ^ 2 / 2 := by
      dsimp only [v0, v1]; linarith
    rw [hnum]; field_simp [ne_of_gt hs2]
  set R := t ^ 2 / s ^ 2
  have hD_or : ∀ z w : Pt, dist z w = s ∨ dist z w = t →
      dist z w ^ 2 / s ^ 2 = 1 ∨ dist z w ^ 2 / s ^ 2 = R := by
    intro z w h
    rcases h with h | h
    · left; rw [h, div_self (ne_of_gt hs2)]
    · right; rw [h]
  have hD_pos : ∀ z w : Pt, z ≠ w → 0 < dist z w ^ 2 / s ^ 2 := fun z w hne =>
    div_pos (sq_pos_of_pos (dist_pos.mpr hne)) hs2
  have h_pt := fun (z : Pt) (hza : a ≠ z) (hzb : b ≠ z) (hzc : c ≠ z)
      (h1 : dist z a = s ∨ dist z a = t) (h2 : dist z b = s ∨ dist z b = t)
      (h3 : dist z c = s ∨ dist z c = t) => by
    have e1 := hdist_xy z a; rw [hXa, hYa, sub_zero, sub_zero] at e1
    have e2 := hdist_xy z b; rw [hXb, hYb, sub_zero] at e2
    have e3 := hdist_xy z c; rw [hXc, hYc] at e3
    exact equilateral_fourth_point_cases e1 e2 e3
      (hD_or z a h1) (hD_or z b h2) (hD_or z c h3)
      (hD_pos z a hza.symm) (hD_pos z b hzb.symm) (hD_pos z c hzc.symm)
  exact no_two_fourth_points (hdist_xy p q) (hD_pos p q hpq) (hD_or p q hpq_d)
    (h_pt p hap hbp hcp hpa hpb hpc) (h_pt q haq hbq hcq hqa hqb hqc)

private lemma exists_two_of_two_le_card {α : Type*} {S : Finset α} (h : 2 ≤ S.card) :
    ∃ p ∈ S, ∃ q ∈ S, p ≠ q := by
  obtain ⟨p, hp⟩ := card_pos.mp (by omega : 0 < S.card)
  have h1 : 0 < (S.erase p).card := by rw [card_erase_of_mem hp]; omega
  obtain ⟨q, hq⟩ := card_pos.mp h1
  rcases mem_erase.mp hq with ⟨hqp, hqS⟩
  exact ⟨p, hp, q, hqS, hqp.symm⟩

private lemma exists_three_of_three_le_card {α : Type*} {S : Finset α} (h : 3 ≤ S.card) :
    ∃ u1 ∈ S, ∃ u2 ∈ S, ∃ u3 ∈ S, u1 ≠ u2 ∧ u2 ≠ u3 ∧ u1 ≠ u3 := by
  obtain ⟨u1, hu1⟩ := card_pos.mp (by omega : 0 < S.card)
  have h1 : 2 ≤ (S.erase u1).card := by rw [card_erase_of_mem hu1]; omega
  obtain ⟨u2, hu2, u3, hu3, h23⟩ := exists_two_of_two_le_card h1
  rcases mem_erase.mp hu2 with ⟨h21, hu2S⟩
  rcases mem_erase.mp hu3 with ⟨h31, hu3S⟩
  exact ⟨u1, hu1, u2, hu2S, u3, hu3S, h21.symm, h23, h31.symm⟩

private lemma no_triangle_of_two_dist_card_ge_five {S : Finset Pt} {s t : ℝ}
    (hcard : 5 ≤ S.card)
    (h2 : ∀ x ∈ S, ∀ y ∈ S, x ≠ y → dist x y = s ∨ dist x y = t)
    {a b c : Pt} (ha : a ∈ S) (hb : b ∈ S) (hc : c ∈ S)
    (hab_ne : a ≠ b) (hbc_ne : b ≠ c) (hca_ne : c ≠ a)
    (hab : dist a b = s) (hbc : dist b c = s) (hca : dist c a = s) : False := by
  set T := ((S.erase a).erase b).erase c
  have hT : 2 ≤ T.card := by
    have hb1 : b ∈ S.erase a := mem_erase.mpr ⟨hab_ne.symm, hb⟩
    have hc2 : c ∈ (S.erase a).erase b :=
      mem_erase.mpr ⟨hbc_ne.symm, mem_erase.mpr ⟨hca_ne, hc⟩⟩
    rw [card_erase_of_mem hc2, card_erase_of_mem hb1, card_erase_of_mem ha]
    omega
  obtain ⟨p, hpT, q, hqT, hpq⟩ := exists_two_of_two_le_card hT
  have hmem : ∀ z ∈ T, z ∈ S ∧ a ≠ z ∧ b ≠ z ∧ c ≠ z := by
    intro z hz
    rcases mem_erase.mp hz with ⟨hzc, hz1⟩
    rcases mem_erase.mp hz1 with ⟨hzb, hz2⟩
    rcases mem_erase.mp hz2 with ⟨hza, hzS⟩
    exact ⟨hzS, hza.symm, hzb.symm, hzc.symm⟩
  obtain ⟨hpS, hap, hbp, hcp⟩ := hmem p hpT
  obtain ⟨hqS, haq, hbq, hcq⟩ := hmem q hqT
  exact no_equilateral_in_five_two_dist hab_ne hap hbp hcp haq hbq hcq hpq hab hbc hca
    (h2 p hpS a ha hap.symm) (h2 p hpS b hb hbp.symm) (h2 p hpS c hc hcp.symm)
    (h2 q hqS a ha haq.symm) (h2 q hqS b hb hbq.symm) (h2 q hqS c hc hcq.symm)
    (h2 p hpS q hqS hpq)

private lemma deg_le_two_of_two_dist_card_ge_five {S : Finset Pt} {s t : ℝ}
    (hcard : 5 ≤ S.card)
    (h2 : ∀ x ∈ S, ∀ y ∈ S, x ≠ y → dist x y = s ∨ dist x y = t)
    {v : Pt} (hv : v ∈ S) :
    ((S.erase v).filter (fun u => dist v u = s)).card ≤ 2 := by
  by_contra hgt
  have h3 : 3 ≤ ((S.erase v).filter (fun u => dist v u = s)).card := by omega
  obtain ⟨u1, hu1, u2, hu2, u3, hu3, h12, h23, h13⟩ := exists_three_of_three_le_card h3
  rcases mem_filter.mp hu1 with ⟨hu1e, hd1⟩
  rcases mem_filter.mp hu2 with ⟨hu2e, hd2⟩
  rcases mem_filter.mp hu3 with ⟨hu3e, hd3⟩
  rcases mem_erase.mp hu1e with ⟨hv1, hu1S⟩
  rcases mem_erase.mp hu2e with ⟨hv2, hu2S⟩
  rcases mem_erase.mp hu3e with ⟨hv3, hu3S⟩
  rcases h2 u1 hu1S u2 hu2S h12 with h12s | h12t
  · exact no_triangle_of_two_dist_card_ge_five hcard h2 hv hu1S hu2S
      hv1.symm h12 hv2 hd1 h12s (dist_comm v u2 ▸ hd2)
  · rcases h2 u2 hu2S u3 hu3S h23 with h23s | h23t
    · exact no_triangle_of_two_dist_card_ge_five hcard h2 hv hu2S hu3S
        hv2.symm h23 hv3 hd2 h23s (dist_comm v u3 ▸ hd3)
    · rcases h2 u1 hu1S u3 hu3S h13 with h13s | h13t
      · exact no_triangle_of_two_dist_card_ge_five hcard h2 hv hu1S hu3S
          hv1.symm h13 hv3 hd1 h13s (dist_comm v u3 ▸ hd3)
      · have h2' : ∀ x ∈ S, ∀ y ∈ S, x ≠ y → dist x y = t ∨ dist x y = s :=
          fun x hx y hy hne => (h2 x hx y hy hne).symm
        exact no_triangle_of_two_dist_card_ge_five hcard h2' hu1S hu2S hu3S
          h12 h23 h13.symm h12t h23t (dist_comm u1 u3 ▸ h13t)

private lemma card_eq_five_and_deg_eq_two {S : Finset Pt} {s t : ℝ}
    (hcard : 5 ≤ S.card)
    (h2 : ∀ x ∈ S, ∀ y ∈ S, x ≠ y → dist x y = s ∨ dist x y = t) :
    S.card = 5 ∧ s ≠ t ∧
      ∀ v ∈ S, ((S.erase v).filter (fun u => dist v u = s)).card = 2 ∧
               ((S.erase v).filter (fun u => dist v u = t)).card = 2 := by
  have h2' : ∀ x ∈ S, ∀ y ∈ S, x ≠ y → dist x y = t ∨ dist x y = s :=
    fun x hx y hy hne => (h2 x hx y hy hne).symm
  have hsub : ∀ v ∈ S,
      S.erase v ⊆ (S.erase v).filter (fun u => dist v u = s) ∪
                  (S.erase v).filter (fun u => dist v u = t) := by
    intro v hv u hu
    rcases mem_erase.mp hu with ⟨huv, huS⟩
    rcases h2 v hv u huS huv.symm with hs | ht
    · exact mem_union_left _ (mem_filter.mpr ⟨hu, hs⟩)
    · exact mem_union_right _ (mem_filter.mpr ⟨hu, ht⟩)
  have hcard5 : S.card = 5 := by
    obtain ⟨v, hv⟩ := card_pos.mp (by omega : 0 < S.card)
    have hle1 := deg_le_two_of_two_dist_card_ge_five hcard h2 hv
    have hle2 := deg_le_two_of_two_dist_card_ge_five hcard h2' hv
    have hle : (S.erase v).card ≤ 4 :=
      (card_le_card (hsub v hv)).trans
        ((card_union_le _ _).trans (by omega))
    rw [card_erase_of_mem hv] at hle
    omega
  have hdeg : ∀ v ∈ S,
      ((S.erase v).filter (fun u => dist v u = s)).card = 2 ∧
      ((S.erase v).filter (fun u => dist v u = t)).card = 2 := by
    intro v hv
    have hle1 := deg_le_two_of_two_dist_card_ge_five hcard h2 hv
    have hle2 := deg_le_two_of_two_dist_card_ge_five hcard h2' hv
    have hge : 4 ≤ ((S.erase v).filter (fun u => dist v u = s)).card +
                   ((S.erase v).filter (fun u => dist v u = t)).card := by
      have h4 : (S.erase v).card = 4 := by rw [card_erase_of_mem hv]; omega
      calc 4 = (S.erase v).card := h4.symm
        _ ≤ _ := (card_le_card (hsub v hv)).trans (card_union_le _ _)
    omega
  have hst : s ≠ t := by
    rintro rfl
    obtain ⟨v, hv⟩ := card_pos.mp (by omega : 0 < S.card)
    have hfilt : (S.erase v).filter (fun u => dist v u = s) = S.erase v := by
      ext u
      simp only [mem_filter, and_iff_left_iff_imp]
      intro hu
      rcases mem_erase.mp hu with ⟨huv, huS⟩
      rcases h2 v hv u huS huv.symm with h | h <;> exact h
    have h4 : (S.erase v).card = 4 := by rw [card_erase_of_mem hv]; omega
    have h2v := (hdeg v hv).1
    rw [hfilt, h4] at h2v
    omega
  exact ⟨hcard5, hst, hdeg⟩

private lemma exists_two_dists_of_card_le_two {A : Finset Pt}
    (hle : (A.offDiag.image (fun p => dist p.1 p.2)).card ≤ 2) :
    ∃ s t : ℝ, ∀ x ∈ A, ∀ y ∈ A, x ≠ y → dist x y = s ∨ dist x y = t := by
  set D := A.offDiag.image (fun p => dist p.1 p.2)
  by_cases h0 : D.card = 0
  · refine ⟨0, 0, fun x hx y hy hne => ?_⟩
    have hmem : dist x y ∈ D :=
      mem_image.mpr ⟨(x, y), mem_offDiag.mpr ⟨hx, hy, hne⟩, rfl⟩
    exact False.elim (notMem_empty _ (card_eq_zero.mp h0 ▸ hmem))
  · obtain ⟨s, hs⟩ := card_pos.mp (by omega : 0 < D.card)
    by_cases h1 : (D.erase s).card = 0
    · refine ⟨s, s, fun x hx y hy hne => ?_⟩
      have hmem : dist x y ∈ D :=
        mem_image.mpr ⟨(x, y), mem_offDiag.mpr ⟨hx, hy, hne⟩, rfl⟩
      by_cases heq : dist x y = s
      · exact Or.inl heq
      · exact False.elim (notMem_empty _
          (card_eq_zero.mp h1 ▸ mem_erase.mpr ⟨heq, hmem⟩))
    · obtain ⟨t, ht⟩ := card_pos.mp (by omega : 0 < (D.erase s).card)
      have hcard_erase : ((D.erase s).erase t).card = 0 := by
        rw [card_erase_of_mem ht, card_erase_of_mem hs]
        omega
      refine ⟨s, t, fun x hx y hy hne => ?_⟩
      have hmem : dist x y ∈ D :=
        mem_image.mpr ⟨(x, y), mem_offDiag.mpr ⟨hx, hy, hne⟩, rfl⟩
      by_cases heqs : dist x y = s
      · exact Or.inl heqs
      · by_cases heqt : dist x y = t
        · exact Or.inr heqt
        · exact False.elim (notMem_empty _
            (card_eq_zero.mp hcard_erase ▸
              mem_erase.mpr ⟨heqt, mem_erase.mpr ⟨heqs, hmem⟩⟩))

private lemma part1 (A : Finset Pt) (hcard : 5 ≤ A.card)
    (hle : (A.offDiag.image (fun p => dist p.1 p.2)).card ≤ 2) :
    A.card = 5 ∧ (rareDistances A).card = 2 := by
  obtain ⟨s, t, h2⟩ := exists_two_dists_of_card_le_two hle
  obtain ⟨hcard5, hst, hdeg⟩ := card_eq_five_and_deg_eq_two hcard h2
  have hms : pairMultiplicity A s = 5 := by
    have h := two_mul_pairMultiplicity_eq_sum_deg A s
    have hsum : ∑ v ∈ A, ((A.erase v).filter (fun u => dist v u = s)).card = ∑ _v ∈ A, 2 :=
      sum_congr rfl fun v hv => (hdeg v hv).1
    rw [hsum, sum_const, smul_eq_mul, hcard5] at h
    omega
  have hmt : pairMultiplicity A t = 5 := by
    have h := two_mul_pairMultiplicity_eq_sum_deg A t
    have hsum : ∑ v ∈ A, ((A.erase v).filter (fun u => dist v u = t)).card = ∑ _v ∈ A, 2 :=
      sum_congr rfl fun v hv => (hdeg v hv).2
    rw [hsum, sum_const, smul_eq_mul, hcard5] at h
    omega
  have himg_eq : A.offDiag.image (fun p => dist p.1 p.2) = {s, t} := by
    ext d
    simp only [mem_image, mem_insert, mem_singleton]
    constructor
    · rintro ⟨p, hp, rfl⟩
      rcases mem_offDiag.mp hp with ⟨hp1, hp2, hne⟩
      exact h2 p.1 hp1 p.2 hp2 hne
    · rintro (hd | hd)
      · rw [hd]
        have hpos : 0 < (A.offDiag.filter (fun p => dist p.1 p.2 = s)).card := by
          have := two_mul_pairMultiplicity A s; omega
        obtain ⟨p, hp⟩ := card_pos.mp hpos
        rcases mem_filter.mp hp with ⟨hpo, hp_d⟩
        exact ⟨p, hpo, hp_d⟩
      · rw [hd]
        have hpos : 0 < (A.offDiag.filter (fun p => dist p.1 p.2 = t)).card := by
          have := two_mul_pairMultiplicity A t; omega
        obtain ⟨p, hp⟩ := card_pos.mp hpos
        rcases mem_filter.mp hp with ⟨hpo, hp_d⟩
        exact ⟨p, hpo, hp_d⟩
  have hrare_eq : rareDistances A = {s, t} := by
    ext d
    rw [mem_rareDistances_iff, himg_eq]
    simp only [mem_insert, mem_singleton]
    constructor
    · exact And.left
    · rintro (rfl | rfl)
      · exact ⟨Or.inl rfl, by omega⟩
      · exact ⟨Or.inr rfl, by omega⟩
  rw [hrare_eq, card_pair hst]
  exact ⟨hcard5, rfl⟩

private lemma not_four_equidistant_two_dist {B : Finset Pt} {u v : Pt} {d1 d2 : ℝ}
    (hB : B.card = 4) (huv : u ≠ v)
    (heq : ∀ x ∈ B, dist x u = dist x v)
    (h2 : ∀ x ∈ B, ∀ y ∈ B, x ≠ y → dist x y = d1 ∨ dist x y = d2) : False := by
  set wx := v 0 - u 0
  set wy := v 1 - u 1
  let f : Pt → ℝ := fun x => (-wy) * x 0 + wx * x 1
  have hduv_pos : 0 < dist u v := dist_pos.mpr huv
  have hduv_sq : wx ^ 2 + wy ^ 2 = dist u v ^ 2 := by
    have h := dist_sq_eq u v; dsimp only [wx, wy]; linarith
  have hdist_f : ∀ x ∈ B, ∀ y ∈ B, dist u v * dist x y = |f x - f y| := by
    intro x hx y hy
    have hxu : (x 0 - u 0) ^ 2 + (x 1 - u 1) ^ 2 = (x 0 - v 0) ^ 2 + (x 1 - v 1) ^ 2 := by
      have h1 := dist_sq_eq x u; have h2 := dist_sq_eq x v; rw [heq x hx] at h1; linarith
    have hyu : (y 0 - u 0) ^ 2 + (y 1 - u 1) ^ 2 = (y 0 - v 0) ^ 2 + (y 1 - v 1) ^ 2 := by
      have h1 := dist_sq_eq y u; have h2 := dist_sq_eq y v; rw [heq y hy] at h1; linarith
    have horth : wx * (x 0 - y 0) + wy * (x 1 - y 1) = 0 := by
      dsimp only [wx, wy]; linarith
    have hpar : (-wy) * (x 0 - y 0) + wx * (x 1 - y 1) = f x - f y := by
      dsimp only [f]; ring
    have hsq : (dist u v * dist x y) ^ 2 = |f x - f y| ^ 2 := by
      rw [sq_abs, mul_pow, ← hduv_sq, dist_sq_eq x y]
      have hid : (wx ^ 2 + wy ^ 2) * ((x 0 - y 0) ^ 2 + (x 1 - y 1) ^ 2) =
          (wx * (x 0 - y 0) + wy * (x 1 - y 1)) ^ 2 +
            ((-wy) * (x 0 - y 0) + wx * (x 1 - y 1)) ^ 2 := by ring
      rw [hid, horth, hpar]; ring
    have hnn1 : 0 ≤ dist u v * dist x y := mul_nonneg dist_nonneg dist_nonneg
    have hnn2 : 0 ≤ |f x - f y| := abs_nonneg _
    nlinarith
  have hinj : Set.InjOn f B := by
    intro x hx y hy hxy
    have h0 : dist u v * dist x y = 0 := by
      rw [hdist_f x hx y hy, hxy, sub_self, abs_zero]
    rcases mul_eq_zero.mp h0 with h | h
    · linarith
    · exact dist_eq_zero.mp h
  set T := B.image f
  have hT4 : T.card = 4 := by rw [card_image_of_injOn hinj, hB]
  have hTne : T.Nonempty := card_pos.mp (by omega)
  set t0 := T.min' hTne
  have ht0 : t0 ∈ T := min'_mem T hTne
  set T1 := T.erase t0
  have hT1 : T1.card = 3 := by rw [card_erase_of_mem ht0, hT4]
  have hT1ne : T1.Nonempty := card_pos.mp (by omega)
  set t1 := T1.min' hT1ne
  have ht1_1 : t1 ∈ T1 := min'_mem T1 hT1ne
  have ht1 : t1 ∈ T := (mem_erase.mp ht1_1).2
  set T2 := T1.erase t1
  have hT2 : T2.card = 2 := by rw [card_erase_of_mem ht1_1, hT1]
  have hT2ne : T2.Nonempty := card_pos.mp (by omega)
  set t2 := T2.min' hT2ne
  have ht2_2 : t2 ∈ T2 := min'_mem T2 hT2ne
  have ht2_1 : t2 ∈ T1 := (mem_erase.mp ht2_2).2
  have ht2 : t2 ∈ T := (mem_erase.mp ht2_1).2
  set T3 := T2.erase t2
  have hT3 : T3.card = 1 := by rw [card_erase_of_mem ht2_2, hT2]
  obtain ⟨t3, ht3_3⟩ := card_pos.mp (by omega : 0 < T3.card)
  have ht3_2 : t3 ∈ T2 := (mem_erase.mp ht3_3).2
  have ht3_1 : t3 ∈ T1 := (mem_erase.mp ht3_2).2
  have ht3 : t3 ∈ T := (mem_erase.mp ht3_1).2
  have hlt01 : t0 < t1 := lt_of_le_of_ne (min'_le T t1 ht1)
    (mem_erase.mp ht1_1).1.symm
  have hlt12 : t1 < t2 := lt_of_le_of_ne (min'_le T1 t2 ht2_1)
    (mem_erase.mp ht2_2).1.symm
  have hlt23 : t2 < t3 := lt_of_le_of_ne (min'_le T2 t3 ht3_2)
    (mem_erase.mp ht3_3).1.symm
  rcases mem_image.mp ht0 with ⟨x0, hx0, hfx0⟩
  rcases mem_image.mp ht1 with ⟨x1, hx1, hfx1⟩
  rcases mem_image.mp ht2 with ⟨x2, hx2, hfx2⟩
  rcases mem_image.mp ht3 with ⟨x3, hx3, hfx3⟩
  have hne01 : x0 ≠ x1 := fun h => by rw [h] at hfx0; linarith
  have hne02 : x0 ≠ x2 := fun h => by rw [h] at hfx0; linarith
  have hne03 : x0 ≠ x3 := fun h => by rw [h] at hfx0; linarith
  have hd01 : dist u v * dist x0 x1 = t1 - t0 := by
    rw [hdist_f x0 hx0 x1 hx1, hfx0, hfx1, abs_of_neg (by linarith)]; ring
  have hd02 : dist u v * dist x0 x2 = t2 - t0 := by
    rw [hdist_f x0 hx0 x2 hx2, hfx0, hfx2, abs_of_neg (by linarith)]; ring
  have hd03 : dist u v * dist x0 x3 = t3 - t0 := by
    rw [hdist_f x0 hx0 x3 hx3, hfx0, hfx3, abs_of_neg (by linarith)]; ring
  have hlt_d12 : dist x0 x1 < dist x0 x2 := by nlinarith
  have hlt_d23 : dist x0 x2 < dist x0 x3 := by nlinarith
  rcases h2 x0 hx0 x1 hx1 hne01 with h1 | h1 <;>
    rcases h2 x0 hx0 x2 hx2 hne02 with h2' | h2' <;>
    rcases h2 x0 hx0 x3 hx3 hne03 with h3 | h3 <;> linarith

private lemma part2 (A : Finset Pt) (hcard : A.card = 6) :
    2 ≤ (rareDistances A).card := by
  by_contra hlt
  have hR_le : (rareDistances A).card ≤ 1 := by omega
  set D := A.offDiag.image (fun p => dist p.1 p.2)
  set R := rareDistances A
  set N := D \ R
  have hR_sub : R ⊆ D := filter_subset _ _
  have hD_card : D.card = R.card + N.card := by
    have h := card_sdiff_add_card_eq_card hR_sub
    change N.card + R.card = D.card at h
    omega
  have hsum_D : ∑ d ∈ D, pairMultiplicity A d = 15 := by
    have h := two_mul_sum_pairMultiplicity A
    change 2 * ∑ d ∈ D, pairMultiplicity A d = A.card * (A.card - 1) at h
    rw [hcard] at h
    omega
  have hN_ge7 : ∀ d ∈ N, 7 ≤ pairMultiplicity A d := by
    intro d hd
    rcases mem_sdiff.mp hd with ⟨hdD, hdR⟩
    rw [mem_rareDistances_iff] at hdR
    have hnot : ¬ pairMultiplicity A d ≤ A.card := fun hle => hdR ⟨hdD, hle⟩
    omega
  have hsum_N_le : ∑ d ∈ N, pairMultiplicity A d ≤ 15 := by
    rw [← hsum_D]
    exact sum_le_sum_of_subset sdiff_subset
  have hN_le : N.card ≤ 2 := by
    have h7 : 7 * N.card ≤ ∑ d ∈ N, pairMultiplicity A d := by
      calc 7 * N.card = ∑ _d ∈ N, 7 := by rw [sum_const, smul_eq_mul, mul_comm]
        _ ≤ ∑ d ∈ N, pairMultiplicity A d := sum_le_sum hN_ge7
    omega
  have hD_ge3 : 3 ≤ D.card := by
    by_contra hle2
    have h5 := (part1 A (by omega) (by change D.card ≤ 2; omega)).1
    omega
  have hR1 : R.card = 1 := by omega
  have hN2 : N.card = 2 := by omega
  obtain ⟨d3, hd3_eq⟩ := card_eq_one.mp hR1
  obtain ⟨d1, d2, hd12, hN_eq⟩ := card_eq_two.mp hN2
  have hd3R : d3 ∈ R := by rw [hd3_eq]; exact mem_singleton_self d3
  have hd3D : d3 ∈ D := hR_sub hd3R
  have hd1N : d1 ∈ N := by rw [hN_eq]; exact mem_insert_self d1 {d2}
  have hd2N : d2 ∈ N := by rw [hN_eq]; exact mem_insert_of_mem (mem_singleton_self d2)
  have hD_eq : D = insert d3 {d1, d2} := by
    have hu : R ∪ N = D := by
      rw [union_comm]; exact sdiff_union_of_subset hR_sub
    rw [← hu, hd3_eq, hN_eq]
    ext x; simp only [mem_union, mem_singleton, mem_insert]
  have hd3_not_N : d3 ∉ ({d1, d2} : Finset ℝ) := by
    rw [← hN_eq]; intro h; exact (mem_sdiff.mp h).2 hd3R
  have hsum_3 : pairMultiplicity A d3 + pairMultiplicity A d1 + pairMultiplicity A d2 = 15 := by
    rw [hD_eq, sum_insert hd3_not_N, sum_pair hd12] at hsum_D
    omega
  have hm1 : 7 ≤ pairMultiplicity A d1 := hN_ge7 d1 hd1N
  have hm2 : 7 ≤ pairMultiplicity A d2 := hN_ge7 d2 hd2N
  have hm3_ge : 1 ≤ pairMultiplicity A d3 := pairMultiplicity_pos_of_mem_image hd3D
  have hm3 : pairMultiplicity A d3 = 1 := by omega
  set S3 := A.offDiag.filter (fun p => dist p.1 p.2 = d3)
  have hS3_card : S3.card = 2 := by
    have h := two_mul_pairMultiplicity A d3
    change 2 * pairMultiplicity A d3 = S3.card at h
    omega
  obtain ⟨p0, hp0⟩ := card_pos.mp (by omega : 0 < S3.card)
  rcases mem_filter.mp hp0 with ⟨hp0o, hp0d⟩
  rcases mem_offDiag.mp hp0o with ⟨huA, hvA, huv⟩
  set u := p0.1
  set v := p0.2
  have huv_mem : (u, v) ∈ S3 := hp0
  have hvu_mem : (v, u) ∈ S3 := by
    refine mem_filter.mpr ⟨mem_offDiag.mpr ⟨hvA, huA, huv.symm⟩, ?_⟩
    simpa only [dist_comm] using hp0d
  have huv_ne_vu : (u, v) ≠ (v, u) := fun h => huv (congrArg fst h)
  have hS3_eq : S3 = {(u, v), (v, u)} := by
    refine (eq_of_subset_of_card_le ?_ ?_).symm
    · intro q hq
      rcases mem_insert.mp hq with rfl | hq
      · exact huv_mem
      · rw [mem_singleton.mp hq]; exact hvu_mem
    · rw [hS3_card, card_pair huv_ne_vu]
  have hdist_other : ∀ x ∈ A, ∀ y ∈ A, x ≠ y → ¬ ((x = u ∧ y = v) ∨ (x = v ∧ y = u)) →
      dist x y = d1 ∨ dist x y = d2 := by
    intro x hx y hy hne hnot
    have hmemD : dist x y ∈ D :=
      mem_image.mpr ⟨(x, y), mem_offDiag.mpr ⟨hx, hy, hne⟩, rfl⟩
    rw [hD_eq] at hmemD
    rcases mem_insert.mp hmemD with hd | hd
    · exfalso
      have hmemS3 : (x, y) ∈ S3 :=
        mem_filter.mpr ⟨mem_offDiag.mpr ⟨hx, hy, hne⟩, hd⟩
      rw [hS3_eq] at hmemS3
      rcases mem_insert.mp hmemS3 with h | h
      · exact hnot (Or.inl ⟨congrArg fst h, congrArg snd h⟩)
      · have h' := mem_singleton.mp h
        exact hnot (Or.inr ⟨congrArg fst h', congrArg snd h'⟩)
    · rcases mem_insert.mp hd with h | h
      · exact Or.inl h
      · exact Or.inr (mem_singleton.mp h)
  set Au := A.erase v
  set Av := A.erase u
  have hAu_card : Au.card = 5 := by rw [card_erase_of_mem hvA, hcard]
  have hAv_card : Av.card = 5 := by rw [card_erase_of_mem huA, hcard]
  have hAu_2 : ∀ x ∈ Au, ∀ y ∈ Au, x ≠ y → dist x y = d1 ∨ dist x y = d2 := by
    intro x hx y hy hne
    rcases mem_erase.mp hx with ⟨hxv, hxA⟩
    rcases mem_erase.mp hy with ⟨hyv, hyA⟩
    exact hdist_other x hxA y hyA hne (by rintro (⟨_, rfl⟩ | ⟨rfl, _⟩) <;> contradiction)
  have hAv_2 : ∀ x ∈ Av, ∀ y ∈ Av, x ≠ y → dist x y = d1 ∨ dist x y = d2 := by
    intro x hx y hy hne
    rcases mem_erase.mp hx with ⟨hxu, hxA⟩
    rcases mem_erase.mp hy with ⟨hyu, hyA⟩
    exact hdist_other x hxA y hyA hne (by rintro (⟨rfl, _⟩ | ⟨_, rfl⟩) <;> contradiction)
  have hdeg_Au := (card_eq_five_and_deg_eq_two (by omega) hAu_2).2.2
  have hdeg_Av := (card_eq_five_and_deg_eq_two (by omega) hAv_2).2.2
  set B := (A.erase u).erase v
  have hv_Au : v ∈ A.erase u := mem_erase.mpr ⟨huv.symm, hvA⟩
  have hB_card : B.card = 4 := by
    rw [card_erase_of_mem hv_Au, card_erase_of_mem huA, hcard]
  have hB_sub_Au : B ⊆ Au := by
    intro x hx
    rcases mem_erase.mp hx with ⟨hxv, hxu⟩
    exact mem_erase.mpr ⟨hxv, (mem_erase.mp hxu).2⟩
  have hB_sub_Av : B ⊆ Av := erase_subset v Av
  have heq_B : ∀ x ∈ B, dist x u = dist x v := by
    intro x hx
    rcases mem_erase.mp hx with ⟨hxv, hxu⟩
    rcases mem_erase.mp hxu with ⟨hxu_ne, hxA⟩
    have hAu_erase : Au.erase x = insert u (B.erase x) := by
      ext y
      simp only [Au, B, mem_erase, mem_insert]
      constructor
      · rintro ⟨hyx, hyv, hyA⟩
        by_cases hyu : y = u
        · exact Or.inl hyu
        · exact Or.inr ⟨hyx, hyv, hyu, hyA⟩
      · rintro (rfl | ⟨hyx, hyv, _, hyA⟩)
        · exact ⟨hxu_ne.symm, huv, huA⟩
        · exact ⟨hyx, hyv, hyA⟩
    have hAv_erase : Av.erase x = insert v (B.erase x) := by
      ext y
      simp only [Av, B, mem_erase, mem_insert]
      constructor
      · rintro ⟨hyx, hyu, hyA⟩
        by_cases hyv : y = v
        · exact Or.inl hyv
        · exact Or.inr ⟨hyx, hyv, hyu, hyA⟩
      · rintro (rfl | ⟨hyx, _, hyu, hyA⟩)
        · exact ⟨hxv.symm, huv.symm, hvA⟩
        · exact ⟨hyx, hyu, hyA⟩
    have hu_not_B : u ∉ B.erase x := fun h =>
      (mem_erase.mp (mem_erase.mp (mem_erase.mp h).2).2).1 rfl
    have hv_not_B : v ∉ B.erase x := fun h =>
      (mem_erase.mp (mem_erase.mp h).2).1 rfl
    have hcu := (hdeg_Au x (hB_sub_Au hx)).1
    have hcv := (hdeg_Av x (hB_sub_Av hx)).1
    rw [hAu_erase, filter_insert] at hcu
    rw [hAv_erase, filter_insert] at hcv
    have hiff : dist x u = d1 ↔ dist x v = d1 := by
      by_cases h1 : dist x u = d1 <;> by_cases h2 : dist x v = d1
      · simp [h1, h2]
      · simp only [h1, h2, ite_true, ite_false] at hcu hcv
        rw [card_insert_of_notMem (fun h => hu_not_B (mem_filter.mp h).1)] at hcu
        omega
      · simp only [h1, h2, ite_true, ite_false] at hcu hcv
        rw [card_insert_of_notMem (fun h => hv_not_B (mem_filter.mp h).1)] at hcv
        omega
      · simp [h1, h2]
    have hxu_or : dist x u = d1 ∨ dist x u = d2 :=
      hAu_2 x (hB_sub_Au hx) u (mem_erase.mpr ⟨huv, huA⟩) hxu_ne
    have hxv_or : dist x v = d1 ∨ dist x v = d2 :=
      hAv_2 x (hB_sub_Av hx) v (mem_erase.mpr ⟨huv.symm, hvA⟩) hxv
    rcases hxu_or with h1 | h1 <;> rcases hxv_or with h2 | h2
    · rw [h1, h2]
    · have := hiff.mp h1; rw [h1, this]
    · have := hiff.mpr h2; rw [this, h2]
    · rw [h1, h2]
  have hB_2 : ∀ x ∈ B, ∀ y ∈ B, x ≠ y → dist x y = d1 ∨ dist x y = d2 :=
    fun x hx y hy hne => hAu_2 x (hB_sub_Au hx) y (hB_sub_Au hy) hne
  exact not_four_equidistant_two_dist hB_card huv heq_B hB_2

end Erdos132R1H1R2H1

end

namespace Round132

open Finset OMA.S_erdos_132 OMA.R_erdos_132_R2 OMA.R_erdos_132_R1_H1_R1 E51

private def allowed (i j k l : Fin 3) : Prop :=
  (i < k ∨ j < l) ∧ (i < l ∨ j < k)

private instance (i j k l : Fin 3) : Decidable (allowed i j k l) := by
  unfold allowed
  infer_instance

set_option synthInstance.maxSize 10000 in
set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
private theorem patterns :
    ∀ d01 : Fin 3,
    d01 < 2 →
    ∀ d02 : Fin 3,
    d02 < 2 →
    ∀ d12 : Fin 3,
    ∀ d03 : Fin 3,
    d03 < 2 →
    ∀ d13 : Fin 3,
    allowed d03 d12 d02 d13 →
    ∀ d23 : Fin 3,
    allowed d01 d23 d02 d13 →
    ∀ d04 : Fin 3,
    d04 < 2 →
    ∀ d14 : Fin 3,
    allowed d04 d12 d02 d14 →
    allowed d04 d13 d03 d14 →
    ∀ d24 : Fin 3,
    allowed d01 d24 d02 d14 →
    allowed d04 d23 d03 d24 →
    allowed d14 d23 d13 d24 →
    ∀ d34 : Fin 3,
    allowed d01 d34 d03 d14 →
    allowed d02 d34 d03 d24 →
    allowed d12 d34 d13 d24 →
    ∀ d05 : Fin 3,
    d05 < 2 →
    ∀ d15 : Fin 3,
    allowed d05 d12 d02 d15 →
    allowed d05 d13 d03 d15 →
    allowed d05 d14 d04 d15 →
    ∀ d25 : Fin 3,
    allowed d01 d25 d02 d15 →
    allowed d05 d23 d03 d25 →
    allowed d05 d24 d04 d25 →
    allowed d15 d23 d13 d25 →
    allowed d15 d24 d14 d25 →
    ∀ d35 : Fin 3,
    allowed d01 d35 d03 d15 →
    allowed d02 d35 d03 d25 →
    allowed d05 d34 d04 d35 →
    allowed d12 d35 d13 d25 →
    allowed d15 d34 d14 d35 →
    allowed d25 d34 d24 d35 →
    ∀ d45 : Fin 3,
    allowed d01 d45 d04 d15 →
    allowed d02 d45 d04 d25 →
    allowed d03 d45 d04 d35 →
    allowed d12 d45 d14 d25 →
    allowed d13 d45 d14 d35 →
    allowed d23 d45 d24 d35 →
    (d01 = 0 ∧ d12 = 0 ∧ d02 = 0 ∧ d04 = 0 ∧ d24 = 0 ∧ d23 = 0 ∧ d34 = 0) ∨
    (d01 = 0 ∧ d12 = 0 ∧ d23 = 0 ∧ d34 = 0 ∧ d02 = 1 ∧ d13 = 1 ∧ d24 = 1 ∧ d03 < d14) ∨
    (d34 = 0 ∧ d45 = 0 ∧ d05 = 0 ∧ d01 = 0 ∧ d35 = 1 ∧ d04 = 1 ∧ d15 = 1 ∧ d03 < d14) := by
  decide +kernel

open scoped Classical
/- A six-vertex convex distance table with three lengths and a vertex
missing the largest length. Only the strict quadrilateral inequalities
are used in this step. The alternatives record just the entries needed. -/
set_option maxHeartbeats 4000000 in
theorem hex_table {a b c d01 d02 d03 d04 d05 d12 d13 d14 d15 d23 d24 d25 d34 d35 d45 : ℝ}
    (hab : a < b) (hbc : b < c)
    (p01 : d01 = a ∨ d01 = b)
    (p02 : d02 = a ∨ d02 = b)
    (p03 : d03 = a ∨ d03 = b)
    (p04 : d04 = a ∨ d04 = b)
    (p05 : d05 = a ∨ d05 = b)
    (p12 : d12 = a ∨ d12 = b ∨ d12 = c)
    (p13 : d13 = a ∨ d13 = b ∨ d13 = c)
    (p14 : d14 = a ∨ d14 = b ∨ d14 = c)
    (p15 : d15 = a ∨ d15 = b ∨ d15 = c)
    (p23 : d23 = a ∨ d23 = b ∨ d23 = c)
    (p24 : d24 = a ∨ d24 = b ∨ d24 = c)
    (p25 : d25 = a ∨ d25 = b ∨ d25 = c)
    (p34 : d34 = a ∨ d34 = b ∨ d34 = c)
    (p35 : d35 = a ∨ d35 = b ∨ d35 = c)
    (p45 : d45 = a ∨ d45 = b ∨ d45 = c)
    (q0123 : d01 + d23 < d02 + d13)
    (s0123 : d03 + d12 < d02 + d13)
    (q0124 : d01 + d24 < d02 + d14)
    (s0124 : d04 + d12 < d02 + d14)
    (q0125 : d01 + d25 < d02 + d15)
    (s0125 : d05 + d12 < d02 + d15)
    (q0134 : d01 + d34 < d03 + d14)
    (s0134 : d04 + d13 < d03 + d14)
    (q0135 : d01 + d35 < d03 + d15)
    (s0135 : d05 + d13 < d03 + d15)
    (q0145 : d01 + d45 < d04 + d15)
    (s0145 : d05 + d14 < d04 + d15)
    (q0234 : d02 + d34 < d03 + d24)
    (s0234 : d04 + d23 < d03 + d24)
    (q0235 : d02 + d35 < d03 + d25)
    (s0235 : d05 + d23 < d03 + d25)
    (q0245 : d02 + d45 < d04 + d25)
    (s0245 : d05 + d24 < d04 + d25)
    (q0345 : d03 + d45 < d04 + d35)
    (s0345 : d05 + d34 < d04 + d35)
    (q1234 : d12 + d34 < d13 + d24)
    (s1234 : d14 + d23 < d13 + d24)
    (q1235 : d12 + d35 < d13 + d25)
    (s1235 : d15 + d23 < d13 + d25)
    (q1245 : d12 + d45 < d14 + d25)
    (s1245 : d15 + d24 < d14 + d25)
    (q1345 : d13 + d45 < d14 + d35)
    (s1345 : d15 + d34 < d14 + d35)
    (q2345 : d23 + d45 < d24 + d35)
    (s2345 : d25 + d34 < d24 + d35) :
    (d01 = a ∧ d12 = a ∧ d02 = a ∧ d04 = a ∧ d24 = a ∧ d23 = a ∧ d34 = a) ∨
    (d01 = a ∧ d12 = a ∧ d23 = a ∧ d34 = a ∧ d02 = b ∧ d13 = b ∧ d24 = b ∧ d03 < d14) ∨
    (d34 = a ∧ d45 = a ∧ d05 = a ∧ d01 = a ∧ d35 = b ∧ d04 = b ∧ d15 = b ∧ d03 < d14) := by
  let f (i : Fin 3) : ℝ := if i = 0 then a else if i = 1 then b else c
  have mono : StrictMono f := by
    intro i j hij
    fin_cases i <;> fin_cases j <;> simp [f] at hij ⊢ <;> linarith
  have ord {i j k l : Fin 3} (h : f i + f j < f k + f l) : allowed i j k l := by
    constructor
    · by_contra! e
      exact h.not_ge (add_le_add (mono.monotone e.1) (mono.monotone e.2))
    · by_contra! e
      rw [add_comm (f k)] at h
      exact h.not_ge (add_le_add (mono.monotone e.1) (mono.monotone e.2))
  have low {x : ℝ} (h : x = a ∨ x = b) : ∃ i : Fin 3, i < 2 ∧ x = f i := by
    rcases h with rfl | rfl
    · exact ⟨0, by decide, rfl⟩
    · exact ⟨1, by decide, rfl⟩
  have anyLen {x : ℝ} (h : x = a ∨ x = b ∨ x = c) : ∃ i, x = f i := by
    rcases h with rfl | rfl | rfl
    · exact ⟨0, rfl⟩
    · exact ⟨1, rfl⟩
    · exact ⟨2, rfl⟩
  obtain ⟨i01, b01, rfl⟩ := low p01
  obtain ⟨i02, b02, rfl⟩ := low p02
  obtain ⟨i12, rfl⟩ := anyLen p12
  obtain ⟨i03, b03, rfl⟩ := low p03
  obtain ⟨i13, rfl⟩ := anyLen p13
  obtain ⟨i23, rfl⟩ := anyLen p23
  obtain ⟨i04, b04, rfl⟩ := low p04
  obtain ⟨i14, rfl⟩ := anyLen p14
  obtain ⟨i24, rfl⟩ := anyLen p24
  obtain ⟨i34, rfl⟩ := anyLen p34
  obtain ⟨i05, b05, rfl⟩ := low p05
  obtain ⟨i15, rfl⟩ := anyLen p15
  obtain ⟨i25, rfl⟩ := anyLen p25
  obtain ⟨i35, rfl⟩ := anyLen p35
  obtain ⟨i45, rfl⟩ := anyLen p45
  have H := patterns i01 b01 i02 b02 i12 i03 b03 i13 (ord s0123) i23 (ord q0123) i04 b04 i14
    (ord s0124) (ord s0134) i24 (ord q0124) (ord s0234) (ord s1234) i34 (ord
    q0134) (ord q0234) (ord q1234) i05 b05 i15 (ord s0125) (ord s0135) (ord
    s0145) i25 (ord q0125) (ord s0235) (ord s0245) (ord s1235) (ord s1245)
    i35 (ord q0135) (ord q0235) (ord s0345) (ord q1235) (ord s1345) (ord s2345)
    i45 (ord q0145) (ord q0245) (ord q0345) (ord q1245) (ord q1345) (ord q2345)
  rcases H with H|H|H
  · left; rcases H with ⟨h1,h2,h3,h4,h5,h6,h7⟩; rw [h1,h2,h3,h4,h5,h6,h7]; exact ⟨rfl,rfl,rfl,rfl,rfl,rfl,rfl⟩
  · right; left; rcases H with ⟨h1,h2,h3,h4,h5,h6,h7,h8⟩; rw [h1,h2,h3,h4,h5,h6,h7]; exact ⟨rfl,rfl,rfl,rfl,rfl,rfl,rfl,mono h8⟩
  · right; right; rcases H with ⟨h1,h2,h3,h4,h5,h6,h7,h8⟩; rw [h1,h2,h3,h4,h5,h6,h7]; exact ⟨rfl,rfl,rfl,rfl,rfl,rfl,rfl,mono h8⟩


/-- The fourth vertex in a rhombus, selected by orientation. -/
lemma mirror {x y z w : P} (hx : 0 < cross2 (y-x) (z-x))
    (hw : 0 < cross2 (z-x) (w-x))
    (h1 : dist x y = dist z w) (h2 : dist y z = dist x w) :
    y = x + z - w := by
  refine geo_two_dist_side (a := z) (b := x) ?_ ?_ ?_ ?_
  · rw [h2, dist_eq_norm, dist_eq_norm, show x + z - w - z = x - w by abel]
  · rw [dist_comm y x, h1, dist_eq_norm, dist_eq_norm, show x + z - w - x = z - w by abel]
  · rw [cross2_cyc y z x, cross2_cyc x y z]
    exact hx
  · have e : cross2 (x-z) (x+z-w-z) = cross2 (z-x) (w-x) := by
      simp only [cross2, PiLp.sub_apply, PiLp.add_apply]
      ring
    exact e.symm ▸ hw

lemma five_run {v : ℕ → P} (hv : CcwPolygon 6 v) {a b : ℝ}
    (h01 : dist (v 0) (v 1) = a) (h12 : dist (v 1) (v 2) = a)
    (h23 : dist (v 2) (v 3) = a) (h34 : dist (v 3) (v 4) = a)
    (h02 : dist (v 0) (v 2) = b) (h13 : dist (v 1) (v 3) = b)
    (h24 : dist (v 2) (v 4) = b) : dist (v 1) (v 4) = dist (v 0) (v 3) := by
  refine geo_run_chord_shift (w := v) (a := 0) (c := 4) (i := 0) (j := 3)
    (s := a) (t := b) (by decide) ?_ ?_ ?_ (by decide) (by decide) (by decide)
  · intro i j k _ hij hjk hk
    exact hv.ccw i j k hij hjk (by omega)
  · intro i _ hi
    have hh : i ≤ 3 := by omega
    interval_cases i
    exacts [h01,h12,h23,h34]
  · intro i _ hi
    have hh : i ≤ 2 := by omega
    interval_cases i
    exacts [h02,h13,h24]

/- A convex hexagon using three lengths has a longest chord at every vertex. -/
set_option maxHeartbeats 2000000 in
theorem hex_chord {v : ℕ → P} (hv : CcwPolygon 6 v) {a b c : ℝ}
    (hab : a < b) (hbc : b < c)
    (palette : ∀ i j, i < j → j < 6 →
      dist (v i) (v j) = a ∨ dist (v i) (v j) = b ∨ dist (v i) (v j) = c)
    (miss : ∀ j, 0 < j → j < 6 → dist (v 0) (v j) ≠ c) : False := by
  have low (j : ℕ) (hj : 0 < j) (hj' : j < 6) :
      dist (v 0) (v j) = a ∨ dist (v 0) (v j) = b :=
    (palette 0 j hj hj').imp_right fun h => h.resolve_right (miss j hj hj')
  have qs {i j k l : ℕ} (hij : i < j) (hjk : j < k) (hkl : k < l) (hl : l < 6) :
      dist (v i) (v l) + dist (v j) (v k) < dist (v i) (v k) + dist (v j) (v l) := by
    rw [add_comm (dist (v i) (v l))]
    exact hv.factQ' hij hjk hkl (by omega)
  have H := hex_table hab hbc
    (low 1 (by decide) (by decide))
    (low 2 (by decide) (by decide))
    (low 3 (by decide) (by decide))
    (low 4 (by decide) (by decide))
    (low 5 (by decide) (by decide))
    (palette 1 2 (by decide) (by decide))
    (palette 1 3 (by decide) (by decide))
    (palette 1 4 (by decide) (by decide))
    (palette 1 5 (by decide) (by decide))
    (palette 2 3 (by decide) (by decide))
    (palette 2 4 (by decide) (by decide))
    (palette 2 5 (by decide) (by decide))
    (palette 3 4 (by decide) (by decide))
    (palette 3 5 (by decide) (by decide))
    (palette 4 5 (by decide) (by decide))
    (hv.factQ (i := 0) (j := 1) (k := 2) (l := 3) (by decide) (by decide) (by decide) (by decide))
    (qs (i := 0) (j := 1) (k := 2) (l := 3) (by decide) (by decide) (by decide) (by decide))
    (hv.factQ (i := 0) (j := 1) (k := 2) (l := 4) (by decide) (by decide) (by decide) (by decide))
    (qs (i := 0) (j := 1) (k := 2) (l := 4) (by decide) (by decide) (by decide) (by decide))
    (hv.factQ (i := 0) (j := 1) (k := 2) (l := 5) (by decide) (by decide) (by decide) (by decide))
    (qs (i := 0) (j := 1) (k := 2) (l := 5) (by decide) (by decide) (by decide) (by decide))
    (hv.factQ (i := 0) (j := 1) (k := 3) (l := 4) (by decide) (by decide) (by decide) (by decide))
    (qs (i := 0) (j := 1) (k := 3) (l := 4) (by decide) (by decide) (by decide) (by decide))
    (hv.factQ (i := 0) (j := 1) (k := 3) (l := 5) (by decide) (by decide) (by decide) (by decide))
    (qs (i := 0) (j := 1) (k := 3) (l := 5) (by decide) (by decide) (by decide) (by decide))
    (hv.factQ (i := 0) (j := 1) (k := 4) (l := 5) (by decide) (by decide) (by decide) (by decide))
    (qs (i := 0) (j := 1) (k := 4) (l := 5) (by decide) (by decide) (by decide) (by decide))
    (hv.factQ (i := 0) (j := 2) (k := 3) (l := 4) (by decide) (by decide) (by decide) (by decide))
    (qs (i := 0) (j := 2) (k := 3) (l := 4) (by decide) (by decide) (by decide) (by decide))
    (hv.factQ (i := 0) (j := 2) (k := 3) (l := 5) (by decide) (by decide) (by decide) (by decide))
    (qs (i := 0) (j := 2) (k := 3) (l := 5) (by decide) (by decide) (by decide) (by decide))
    (hv.factQ (i := 0) (j := 2) (k := 4) (l := 5) (by decide) (by decide) (by decide) (by decide))
    (qs (i := 0) (j := 2) (k := 4) (l := 5) (by decide) (by decide) (by decide) (by decide))
    (hv.factQ (i := 0) (j := 3) (k := 4) (l := 5) (by decide) (by decide) (by decide) (by decide))
    (qs (i := 0) (j := 3) (k := 4) (l := 5) (by decide) (by decide) (by decide) (by decide))
    (hv.factQ (i := 1) (j := 2) (k := 3) (l := 4) (by decide) (by decide) (by decide) (by decide))
    (qs (i := 1) (j := 2) (k := 3) (l := 4) (by decide) (by decide) (by decide) (by decide))
    (hv.factQ (i := 1) (j := 2) (k := 3) (l := 5) (by decide) (by decide) (by decide) (by decide))
    (qs (i := 1) (j := 2) (k := 3) (l := 5) (by decide) (by decide) (by decide) (by decide))
    (hv.factQ (i := 1) (j := 2) (k := 4) (l := 5) (by decide) (by decide) (by decide) (by decide))
    (qs (i := 1) (j := 2) (k := 4) (l := 5) (by decide) (by decide) (by decide) (by decide))
    (hv.factQ (i := 1) (j := 3) (k := 4) (l := 5) (by decide) (by decide) (by decide) (by decide))
    (qs (i := 1) (j := 3) (k := 4) (l := 5) (by decide) (by decide) (by decide) (by decide))
    (hv.factQ (i := 2) (j := 3) (k := 4) (l := 5) (by decide) (by decide) (by decide) (by decide))
    (qs (i := 2) (j := 3) (k := 4) (l := 5) (by decide) (by decide) (by decide) (by decide))
  rcases H with ⟨h01,h12,h02,h04,h24,h23,h34⟩ | ⟨h1,h2,h3,h4,h5,h6,h7,h8⟩ | ⟨h1,h2,h3,h4,h5,h6,h7,h8⟩
  · have m1 := mirror (hv.ccw 0 1 2 (by decide) (by decide) (by decide))
      (hv.ccw 0 2 4 (by decide) (by decide) (by decide)) (h01.trans h24.symm) (h12.trans h04.symm)
    have h240 : 0 < cross2 (v 4 - v 2) (v 0 - v 2) := by
      rw [cross2_cyc]
      exact hv.ccw 0 2 4 (by decide) (by decide) (by decide)
    have m3 := mirror (hv.ccw 2 3 4 (by decide) (by decide) (by decide)) h240
      (h23.trans (by rw [dist_comm, h04])) (h34.trans (by rw [dist_comm, h02]))
    have bad := hv.ccw 1 2 3 (by decide) (by decide) (by decide)
    rw [m1,m3] at bad
    simp only [cross2, PiLp.sub_apply, PiLp.add_apply] at bad
    linarith only [bad]
  · exact h8.ne (five_run hv h1 h2 h3 h4 h5 h6 h7).symm
  · have hv' := E101.ccwPolygon_shift hv 3
    have e6 : v 6 = v 0 := hv.per 0
    have e7 : v 7 = v 1 := hv.per 1
    have eq := five_run (v := fun i => v (3+i)) (a := a) (b := b) hv' h1 h2 (show dist (v 5) (v 6) = a by rw [e6,dist_comm,h3])
        (show dist (v 6) (v 7) = a by rw [e6,e7,h4]) h5
        (show dist (v 4) (v 6) = b by rw [e6,dist_comm,h6])
        (show dist (v 5) (v 7) = b by rw [e7,dist_comm,h7])
    change dist (v 4) (v 7) = dist (v 3) (v 6) at eq
    rw [e6,e7,dist_comm (v 4),dist_comm (v 3)] at eq
    exact h8.ne eq.symm

/-- Every vertex of an extremal even polygon with at least six vertices
realizes every palette entry if the polygon is cyclic. For six vertices we
only need the largest entry, handled by the separate hexagon argument. -/
theorem top_at_each {C : Finset P} {U : Finset ℝ} {r : ℝ}
    (hp : InPosition C) (hc : 6 ≤ C.card) (he : 2 * U.card = C.card)
    (hs : D C ⊆ U) (hr : r ∈ U) (hmax : ∀ d ∈ U, d ≤ r) :
    ∀ x ∈ C, ∃ y ∈ C, dist x y = r := by
  intro x hx
  by_contra! hmiss
  rcases lt_or_ge C.card 8 with small|big
  · have h6 : C.card = 6 := by omega
    have hu : (U.erase r).card = 2 := by rw [card_erase_of_mem hr]; omega
    obtain ⟨s,t,hne,hst⟩ := card_eq_two.mp hu
    obtain ⟨a,b,hab,hab'⟩ : ∃ a b, a < b ∧ U.erase r = {a,b} := by
      rcases lt_or_gt_of_ne hne with h|h
      · exact ⟨s,t,h,hst⟩
      · exact ⟨t,s,h,hst.trans (pair_comm _ _)⟩
    have hb : b ∈ U.erase r := by rw [hab']; simp
    have hbr := lt_of_le_of_ne (hmax b (mem_of_mem_erase hb)) (ne_of_mem_erase hb)
    obtain ⟨v,hv⟩ := exists_ccw_enum C hp (by omega)
    obtain ⟨j,_,hj⟩ := hv.surj x hx
    let w := fun i => v (j+i)
    have hw : IsCcwEnum C w := E101.isCcwEnum_shift hv (by omega) j
    have poly : CcwPolygon 6 w := h6 ▸ hw.poly
    refine hex_chord poly hab hbr ?_ ?_
    · intro i l hil hl
      have hm : dist (w i) (w l) ∈ U :=
        hs (mem_dists (hw.mem i) (hw.mem l) (poly.ne (by decide) hil (by omega)))
      by_cases e : dist (w i) (w l) = r
      · exact .inr (.inr e)
      have h := mem_erase.mpr ⟨e,hm⟩
      rw [hab',mem_insert,mem_singleton] at h
      exact h.imp_right Or.inl
    · intro i _ _
      have h : w 0 = x := hj
      rw [h]
      exact hmiss _ (hw.mem i)
  · have he' : Even C.card := ⟨U.card,by omega⟩
    have hlo : C.card / 2 ≤ (D C).card := altman C hp
    have hhi := card_le_card hs
    have hdc : (D C).card = C.card / 2 := by omega
    have circ : ∃ z : P, ∃ R : ℝ, 0 < R ∧ ∀ p ∈ C, dist p z = R := by
      rcases E133.rEven C hp he' big hdc with h | h
      all_goals
        obtain ⟨z,R,θ,hR,h⟩ := h
        refine ⟨z,R,hR,?_⟩
        intro p hp'
        obtain ⟨i,_,h0,h1⟩ := (h p).mp hp'
        exact E59.dist_centre z p R _ hR h0 h1
    obtain ⟨z,R,hR,hz⟩ := circ
    have hxz : x ≠ z := dist_pos.mp (by rw [hz x hx]; exact hR)
    have lt := off_centre (C := C.erase x) (U := U.erase r)
      (fun p h => hz p (mem_of_mem_erase h)) hxz
      (fun p h => mem_erase.mpr ⟨hmiss p (mem_of_mem_erase h),
        hs (mem_dists hx (mem_of_mem_erase h) (ne_of_mem_erase h).symm)⟩)
    rw [card_erase_of_mem hx,card_erase_of_mem hr] at lt
    omega

theorem pole_circle {A : Finset P} {a : P} {r : ℝ}
    (ha : a ∈ A) (hn : 8 ≤ A.card) (he : Even A.card)
    (hD : 2 * (D (A.erase a)).card + 2 ≤ A.card)
    (hlim : ∀ x ∈ A.erase a, ∀ y ∈ A.erase a, dist x y ≤ r)
    (hs : ∀ x ∈ A.erase a, ∃ y ∈ A.erase a, dist x y = r) :
    ∃ z : P, ∃ R : ℝ, ∀ p ∈ A.erase a, dist p z = R := by
  have hsize := card_erase_add_one ha
  obtain ⟨k,hk⟩ := he
  exact odd_circle _ (position hlim hs) ⟨k-1,by omega⟩ (by omega) (by omega)

/-- Tightness makes the two deletions convex simultaneously. Their circles
share the whole core, so the set itself lies on a circle. -/
theorem unique_half {A : Finset P} (hn : 8 ≤ A.card)
    (he : 2 * (D A).card = A.card) : 2 ≤ (rareDistances A).card := by
  by_contra fail
  have hD : (D A).Nonempty := card_pos.mp (by omega)
  let Δ := (D A).max' hD
  have hΔ : Δ ∈ D A := max'_mem _ _
  have hm : ∀ e ∈ D A, e ≤ Δ := fun e h => le_max' _ _ h
  obtain ⟨hh,_,huniq⟩ := budget hΔ hm fail
  obtain ⟨⟨a,b⟩,hab,hd⟩ := mem_image.mp hΔ
  obtain ⟨ha,hb,hne⟩ := mem_offDiag.mp hab
  change a ∈ A at ha
  change b ∈ A at hb
  change a ≠ b at hne
  change dist a b = Δ at hd
  let U := (D A).erase Δ
  have hU : U.card + 1 = (D A).card := card_erase_add_one hΔ
  have hUn : U.Nonempty := card_pos.mp (by omega)
  let r := U.max' hUn
  have hr : r ∈ U := max'_mem _ _
  have hr0 := dist_pos_of_mem_image (mem_of_mem_erase hr)
  have hmax : ∀ d ∈ U, d ≤ r := fun d h => le_max' _ _ h
  have small {p : P} (hp : p = a ∨ p = b) : D (A.erase p) ⊆ U := by
    intro d hd'
    refine mem_erase.mpr ⟨?_,dists_mono (erase_subset p A) hd'⟩
    obtain ⟨⟨x,y⟩,hxy,rfl⟩ := mem_image.mp hd'
    obtain ⟨hx,hy,hn'⟩ := mem_offDiag.mp hxy
    intro eq
    have h := unique_pair ha hb hne hd (huniq he)
      (mem_of_mem_erase hx) (mem_of_mem_erase hy) hn' eq
    have hx' : x ≠ p := ne_of_mem_erase hx
    have hy' : y ≠ p := ne_of_mem_erase hy
    change (x = a ∧ y = b) ∨ (x = b ∧ y = a) at h
    grind
  have lim {p : P} (hp : p = a ∨ p = b) :
      ∀ x ∈ A.erase p, ∀ y ∈ A.erase p, dist x y ≤ r := by
    intro x hx y hy
    by_cases e : x = y
    · rw [e,dist_self]; exact hr0.le
    exact hmax _ (small hp (mem_dists hx hy e))
  have la := lim (p := a) (.inl rfl)
  have lb := lim (p := b) (.inr rfl)
  have sa := (star_count ha hr0 la).2 (hh r hr)
  have sb := (star_count hb hr0 lb).2 (hh r hr)
  let C := (A.erase a).erase b
  have ca : C ⊆ A.erase a := erase_subset _ _
  have cb : C ⊆ A.erase b := erase_subset_erase _ (erase_subset _ _)
  have cab : C ⊆ A := ca.trans (erase_subset _ _)
  have hba : b ∈ A.erase a := mem_erase.mpr ⟨hne.symm,hb⟩
  have hab' : a ∈ A.erase b := mem_erase.mpr ⟨hne,ha⟩
  have hc : C.card + 2 = A.card := by
    have h₁ := card_erase_add_one hba
    have h₂ := card_erase_add_one ha
    unfold C
    omega
  have hp : InPosition C := by
    refine position (A := A) (r := r) ?_ ?_
    · intro x hx y hy
      by_cases e : y = a
      · subst y; exact lb x (cb hx) a hab'
      exact la x (ca hx) y (mem_erase.mpr ⟨e,hy⟩)
    · intro x hx
      by_cases e : x ∈ live (A.erase a) r
      · obtain ⟨w,hw,hwx⟩ := (mem_filter.mp e).2
        exact ⟨w,mem_of_mem_erase hw,(dist_comm x w).trans hwx⟩
      exact ⟨a,ha,sa x (ca hx) e⟩
  have top := top_at_each hp (by omega) (U := U) (by omega)
    ((dists_mono ca).trans (small (.inl rfl))) hr hmax
  have ev : Even A.card := ⟨(D A).card, by omega⟩
  have del {p q : P} (hpm : p ∈ A) (hqp : q ∈ A.erase p)
      (hpair : p = a ∨ p = b) (hneq : dist q p = Δ)
      (hCp : C ⊆ A.erase p) (hcover : ∀ x ∈ A.erase p, x ≠ q → x ∈ C) :
      ∃ z : P, ∃ R : ℝ, ∀ x ∈ A.erase p, dist x z = R := by
    have hle := card_le_card (small hpair)
    refine pole_circle hpm hn ev (by omega) (lim hpair) ?_
    intro x hx
    by_cases ex : x = q
    · subst x
      have liveq : q ∈ live (A.erase p) r := by
        by_contra h
        have h' := (star_count hpm hr0 (lim hpair)).2 (hh r hr) q hqp h
        exact ne_of_mem_erase hr (h'.symm.trans hneq)
      obtain ⟨w,hw,hwq⟩ := (mem_filter.mp liveq).2
      exact ⟨w,hw,(dist_comm _ _).trans hwq⟩
    obtain ⟨y,hy,heq⟩ := top x (hcover x hx ex)
    exact ⟨y,hCp hy,heq⟩
  obtain ⟨z,R,hz⟩ := del ha hba (.inl rfl) ((dist_comm b a).trans hd) ca
    (fun _ h e => mem_erase.mpr ⟨e,h⟩)
  obtain ⟨w,S,hw⟩ := del hb hab' (.inr rfl) hd cb
    (fun _ h e => mem_erase.mpr ⟨ne_of_mem_erase h,mem_erase.mpr ⟨e,mem_of_mem_erase h⟩⟩)
  have ez : z = w := by
    by_contra h
    have hl := E59.two_circle_card z w h R S C (fun x hx => ⟨hz x (ca hx),hw x (cb hx)⟩)
    omega
  subst w
  obtain ⟨u,hu⟩ := card_pos.mp (show 0 < C.card by omega)
  have hRS := (hz u (ca hu)).symm.trans (hw u (cb hu))
  subst S
  have allC : ∀ x ∈ A, dist x z = R := by
    intro x hx
    by_cases ex : x = a
    · subst x; exact hw a hab'
    exact hz x (mem_erase.mpr ⟨ex,hx⟩)
  apply (hh r hr).not_ge
  apply E59.mult_le_of_two
  intro p hpm
  have hzp : z ≠ p := by
    intro e
    subst p
    have hR := allC z hpm
    rw [dist_self] at hR
    have hez (x : P) (hx : x ∈ A) : x = z :=
      dist_eq_zero.mp ((allC x hx).trans hR.symm)
    exact hne ((hez a ha).trans (hez b hb).symm)
  exact E59.two_circle_card z p hzp R r _ fun x hx =>
    ⟨allC x (mem_filter.mp hx).1,(dist_comm x p).trans (mem_filter.mp hx).2⟩

end Round132

theorem OMA.solution : OMA.R_erdos_132_R1_H1_R3.H1 := by
  intro A hn he
  rcases lt_or_ge A.card 8 with h | h
  · exact Erdos132R1H1R2H1.part2 A (by omega)
  · exact Round132.unique_half h he
