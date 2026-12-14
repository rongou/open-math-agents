import OMAReductions.R_erdos_132_R1_H1_R2_H3_R1_H2_R1

-- Credit: @longvvy

/-!
# Erdős 132 on eight points

With three distances, a counterexample needs two points on no diameter.
Relative to these two points the remaining six have four possible pairs
of squared distances. The two mixed patterns together occur at most twice.
Filling both diagonal patterns would give incompatible lengths on the
perpendicular bisector.

With four distances, counting forces a unique diameter. After its endpoints
are removed the six remaining points are in convex position. At most one
can miss every longest chord of this hexagon, by the cap inequalities and
three planar Gram determinants. Thus at least one seven-point deletion is
cyclic. It follows that both are cyclic, on the same circle.

Adapted inputs from open-math-agents origin/main 324678026149
* reductions/erdos-132.R2.lean (@sanchan), reductions/erdos-132.R1.H1.R1.lean
  (@JamesSlash), proofs/erdos-132.R1.H1.R1.H1.lean (Altman's theorem)
* proofs/erdos-132.R1.H1.R1.H3.lean (rigidity and cap inequalities,
  experiments E-51, E-71, E-101 and the distance formula from E-59)
* The counting and diameter-star arguments in Round132 are from our
  earlier work on the general finite assertion. The two eight-point
  arguments are in Wing132.
-/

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

namespace Round132
open scoped Classical
open Finset OMA.S_erdos_132 OMA.R_erdos_132_R2 OMA.R_erdos_132_R1_H1_R1
abbrev P := EuclideanSpace ℝ (Fin 2)
noncomputable abbrev D (S : Finset P) := S.offDiag.image (fun p => dist p.1 p.2)
noncomputable abbrev E (S : Finset P) (r : ℝ) := S.offDiag.filter (fun p => dist p.1 p.2 = r)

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

theorem position {C A : Finset P} {r : ℝ}
    (hshort : ∀ c ∈ C, ∀ y ∈ A, dist c y ≤ r)
    (hsat : ∀ c ∈ C, ∃ y ∈ A, dist c y = r) : InPosition C := by
  intro c hc hin
  obtain ⟨y,hy,hd⟩ := hsat c hc
  obtain ⟨u,hu,hgt⟩ := exists_dist_gt_of_mem_convexHull_erase (y := y) hin
  exact hgt.not_ge (hd.symm ▸ hshort u (mem_of_mem_erase hu) y hy)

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
  · -- the vertex `v b` is not lower than `v a` over the line `v s v w`: the first sub-chord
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
  · -- the vertex `v a` is higher than `v b`: the second sub-chord, by the mirror image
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
  · -- the two inequalities (ii) of Lemma 2'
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
  · -- the chord `v (a + i) v (b - i - 1)` with `i = x - a`
    have hi : a + 2 * (x - a) < b := by omega
    obtain ⟨hm, hr⟩ := hnest (x - a) hi
    obtain ⟨hα, -, -, -⟩ := cap_step hv hS (a := a + (x - a)) (b := b - (x - a)) (by omega)
      (by omega) hm hr
    have e1 : a + (x - a) = x := by omega
    have e2 : b - (x - a) - 1 = y := by omega
    rw [e1, e2] at hα
    omega
  · -- the chord `v (a + i) v (b - i)` with `i = x - a`
    have hi : a + 2 * (x - a) < b := by omega
    have h' := hside (x - a) hi
    have e1 : a + (x - a) = x := by omega
    have e2 : b - (x - a) = y := by omega
    rw [e1, e2] at h'
    exact h'
  · -- the chord `v (a + i + 1) v (b - i)` with `i = x - a - 1`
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
  · -- `x + y = N - 1`: a centred chord of the cap `v 0, ..., v N`
    exact cap_zigzag hv hS (a := 0) (b := N) (by omega) hA hrkA x y (Nat.zero_le x) hxy
      (by omega) (by omega) (by omega)
  · rcases Nat.lt_or_ge (N + 2) (x + y) with h' | h'
    · -- `x + y = N + 3`: a centred chord of the cap `v 1, ..., v (N + 1)`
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

namespace E59
theorem dist_centre (c p : EuclideanSpace ℝ (Fin 2)) (ρ A : ℝ) (hρ : 0 < ρ)
    (hp0 : p 0 = c 0 + ρ * Real.cos A) (hp1 : p 1 = c 1 + ρ * Real.sin A) : dist p c = ρ := by
  have h : dist p c ^ 2 = ρ ^ 2 := by
    rw [E51.ec_dist_sq, hp0, hp1]
    have h2 := Real.cos_sq_add_sin_sq A
    linear_combination (ρ ^ 2) * h2
  exact (sq_eq_sq₀ dist_nonneg hρ.le).mp h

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

namespace Wing132

open scoped Classical
open Finset Round132 OMA.S_erdos_132 OMA.R_erdos_132_R2 OMA.R_erdos_132_R1_H1_R1

/-- The Gram determinant of three planar displacement vectors, in squared distances. -/
def gram (a b c d e f : ℝ) : ℝ :=
  4*a*b*c + (a+b-d)*(b+c-f)*(a+c-e) -
    a*(b+c-f)^2 - b*(a+c-e)^2 - c*(a+b-d)^2

lemma flat (p q s t : P) :
    gram (dist p q ^ 2) (dist p s ^ 2) (dist p t ^ 2)
      (dist q s ^ 2) (dist q t ^ 2) (dist s t ^ 2) = 0 := by
  have h (x y u v w z : ℝ) :
      gram (x^2+y^2) (u^2+v^2) (w^2+z^2) ((u-x)^2+(v-y)^2)
        ((w-x)^2+(z-y)^2) ((w-u)^2+(z-v)^2) = 0 := by
    unfold gram
    ring
  simp only [E51.ec_dist_sq]
  simpa only [sub_sub_sub_cancel_left] using
    h (p 0-q 0) (p 1-q 1) (p 0-s 0) (p 1-s 1) (p 0-t 0) (p 1-t 1)

lemma impossible {x y z : ℝ} (hx : 0 < x) (hxy : x < y)
    (h₁ : gram x y y x y y = 0)
    (h₂ : gram x y z x y x = 0)
    (h₃ : gram x y z x z y = 0) : False := by
  unfold gram at *
  have q : x^2 - 4*x*y + y^2 = 0 := by
    apply (mul_eq_zero.mp (show y * (x^2 - 4*x*y + y^2) = 0 by
      linear_combination -h₁)).resolve_left (hx.trans hxy).ne'
  have t : (x+2*y-z)*(2*y-z) = 0 := by
    apply (mul_eq_zero.mp (show x * ((x+2*y-z)*(2*y-z)) = 0 by
      linear_combination -h₂ - (x+2*y-z)*q)).resolve_left hx.ne'
  rcases mul_eq_zero.mp t with h|h
  · rw [show z = x + 2*y by linarith only [h]] at h₃
    have h' : x^2*(2*x-10*y) = 0 := by linear_combination h₃ + (3*x+2*y)*q
    have := (mul_eq_zero.mp h').resolve_left (pow_ne_zero 2 hx.ne')
    linarith
  · rw [show z = 2*y by linarith only [h]] at h₃
    have h' : x^2*(2*x-7*y) = 0 := by linear_combination h₃ + (2*x+2*y)*q
    have := (mul_eq_zero.mp h').resolve_left (pow_ne_zero 2 hx.ne')
    linarith


open E51 in
/-- A long diameter in a three-distance convex hexagon leaves at most one
vertex without a diameter. The two candidates are vertices 2 and 5. -/
lemma hexagon {v : ℕ → P} (hv : CcwPolygon 6 v) (S : Finset ℝ) (hc : S.card ≤ 3)
    (hs : ∀ i j, i < j → j < i + 6 → dist (v i) (v j) ∈ S)
    (hm : ∀ i j, dist (v i) (v j) ≤ dist (v 0) (v 4))
    (h2 : ∀ i, dist (v 2) (v i) < dist (v 0) (v 4))
    (h5 : ∀ i, dist (v 5) (v i) < dist (v 0) (v 4)) : False := by
  obtain ⟨h03,h14⟩ := hv.cap_rigid hs (a := 0) (b := 4) (by decide) (by decide)
    (by omega) (fun i j _ _ _ => hm i j)
  change dist (v 0) (v 3) = dist (v 0) (v 4) at h03
  change dist (v 1) (v 4) = dist (v 0) (v 4) at h14
  have hm6 : dist (v 3) (v 6) = dist (v 0) (v 4) := by
    rw [show v 6 = v 0 from hv.per 0, dist_comm, h03]
  have hm7 : dist (v 4) (v 7) = dist (v 0) (v 4) := by
    rw [show v 7 = v 1 from hv.per 1, dist_comm, h14]
  have cap (a b : ℕ) (h : dist (v a) (v b) = dist (v 0) (v 4)) (hb : b < a + 6) :=
    E71.cap_chord hv hs (a := a) (b := b) hb (fun i _ _ => by
      rw [h]; exact ⟨hm a i,hm i b⟩)
  have middle (i j : ℕ) (hi : i < j) (hj : j < i + 6)
      (lo : j ≤ i + rk S (dist (v i) (v j)) + 1) (gap : j = i + 2)
      (hlt : dist (v i) (v j) < dist (v 0) (v 4)) :
      rk S (dist (v i) (v j)) = 1 := by
    have h := rk_lt_of_lt (hs i j hi hj) hlt
    have h' := rk_lt_card (hs 0 4 (by decide) (by decide))
    omega
  have h13 : rk S (dist (v 1) (v 3)) = 1 := by
    apply middle 1 3 (by decide) (by decide)
      (cap 0 4 rfl (by decide) 1 3 (by decide) (by decide) (by decide) (by decide)) rfl
    have h := hv.factQ' (i:=0) (j:=1) (k:=3) (l:=4) (by decide) (by decide) (by decide) (by decide)
    linarith only [h,h03,h14]
  have eqm (i j : ℕ) (hi : i < j) (hj : j < i + 6)
      (lo : j ≤ i + rk S (dist (v i) (v j)) + 1) (gap : j = i + 2)
      (hlt : dist (v i) (v j) < dist (v 0) (v 4)) :
      dist (v i) (v j) = dist (v 1) (v 3) :=
    eq_of_rk_eq (hs i j hi hj) (hs 1 3 (by decide) (by decide))
      ((middle i j hi hj lo gap hlt).trans h13.symm)
  have h02 := eqm 0 2 (by decide) (by decide)
    (cap 0 4 rfl (by decide) 0 2 (by decide) (by decide) (by decide) (by decide)) rfl
    (by rw [dist_comm]; exact h2 0)
  have h24 := eqm 2 4 (by decide) (by decide)
    (cap 0 4 rfl (by decide) 2 4 (by decide) (by decide) (by decide) (by decide)) rfl (h2 4)
  have h35 := eqm 3 5 (by decide) (by decide)
    (cap 3 6 hm6 (by decide) 3 5 (by decide) (by decide) (by decide) (by decide)) rfl
    (by rw [dist_comm]; exact h5 3)
  have h15 := eqm 5 7 (by decide) (by decide)
    (cap 4 7 hm7 (by decide) 5 7 (by decide) (by decide) (by decide) (by decide)) rfl (h5 7)
  rw [show v 7 = v 1 from hv.per 1, dist_comm (v 5)] at h15
  have h12 := hv.factQ (i:=1) (j:=2) (k:=3) (l:=5) (by decide) (by decide) (by decide) (by decide)
  have h23 := hv.factQ' (i:=1) (j:=2) (k:=3) (l:=5) (by decide) (by decide) (by decide) (by decide)
  have r12 := rk_lt_of_lt (hs 1 2 (by decide) (by decide))
    (show dist (v 1) (v 2) < dist (v 2) (v 5) by linarith only [h12,h35])
  have r23 := rk_lt_of_lt (hs 2 3 (by decide) (by decide))
    (show dist (v 2) (v 3) < dist (v 2) (v 5) by linarith only [h23,h15])
  have r25 := rk_lt_of_lt (hs 2 5 (by decide) (by decide)) (h2 5)
  have r04 := rk_lt_card (hs 0 4 (by decide) (by decide))
  have e25 := eq_of_rk_eq (hs 2 5 (by decide) (by decide)) (hs 1 3 (by decide) (by decide)) (by omega)
  have e23 := eq_of_rk_eq (hs 2 3 (by decide) (by decide)) (hs 1 2 (by decide) (by decide)) (by omega)
  have h01 := hv.factQ (i:=0) (j:=1) (k:=2) (l:=5) (by decide) (by decide) (by decide) (by decide)
  have lt01 : dist (v 0) (v 1) < dist (v 1) (v 3) := by linarith only [h01,h02,h15,e25]
  have r01 := rk_lt_of_lt (hs 0 1 (by decide) (by decide)) lt01
  have e01 := eq_of_rk_eq (hs 0 1 (by decide) (by decide)) (hs 1 2 (by decide) (by decide)) (by omega)
  have hA := flat (v 1) (v 2) (v 3) (v 5)
  have hB := flat (v 0) (v 1) (v 2) (v 3)
  have hC := flat (v 0) (v 1) (v 2) (v 4)
  rw [e23,e25,h15,h35] at hA
  rw [e01,h02,h03,e23] at hB
  rw [e01,h02,h14,h24] at hC
  rw [e01] at lt01
  exact impossible (sq_pos_of_pos (dist_pos.mpr (hv.ne (by decide) (by decide) (by decide) :
    v 1 ≠ v 2))) (pow_lt_pow_left₀ lt01 dist_nonneg (by decide : 2 ≠ 0)) hA hB hC

/-- Five other points of a circle cannot all be seen from a point on that
circle at just two distances. The observer need not be in the five. -/
lemma see_three {C : Finset P} {S : Finset ℝ} {r : ℝ} {x z : P} {R : ℝ}
    (hc : C.card = 6) (hx : x ∈ C) (hS : S.card = 3) (hr : r ∈ S)
    (hsub : D C ⊆ S) (hcirc : ∀ p ∈ C, dist p z = R)
    (hn : ∀ p ∈ C, dist p x ≠ r) : False := by
  have hsize := card_erase_add_one hx
  have hxz : x ≠ z := by
    intro e
    have hR := hcirc x hx
    rw [e,dist_self] at hR
    obtain ⟨y,hy⟩ := card_pos.mp (show 0 < (C.erase x).card by omega)
    exact ne_of_mem_erase hy ((dist_eq_zero.mp ((hcirc y (mem_of_mem_erase hy)).trans hR.symm)).trans e.symm)
  have hs : ∀ c ∈ C.erase x, dist x c ∈ S.erase r := by
    intro c h
    obtain ⟨hc',hc⟩ := mem_erase.mp h
    exact mem_erase.mpr ⟨(dist_comm x c).trans_ne (hn c hc),hsub (mem_dists hx hc hc'.symm)⟩
  have hl := off_centre (fun p hp => hcirc p (mem_of_mem_erase hp)) hxz hs
  have := card_erase_add_one hr
  omega

theorem one_isolate {C : Finset P} {S : Finset ℝ} {r : ℝ}
    (hc : C.card = 6) (hp : InPosition C) (hS : S.card = 3)
    (hr : r ∈ S) (hm : ∀ d ∈ S, d ≤ r) (hsub : D C ⊆ S)
    {x y : P} (hx : x ∈ C) (hy : y ∈ C)
    (nx : ∀ p ∈ C, dist p x ≠ r) (ny : ∀ p ∈ C, dist p y ≠ r) : x = y := by
  have hlow := altman C hp
  change C.card / 2 ≤ (D C).card at hlow
  have he : D C = S := eq_of_subset_of_card_le hsub (by omega)
  have hD : (D C).card = 3 := he.symm ▸ hS
  have hev : Even C.card := ⟨3,by omega⟩
  by_cases hno : ∀ a ∈ C, ∀ b ∈ C, ∀ b' ∈ C,
      (∀ x ∈ C, ∀ y ∈ C, dist x y ≤ dist a b) →
      (∀ x ∈ C, ∀ y ∈ C, dist x y ≤ dist a b') → b = b'
  · obtain ⟨z,R,θ,hR,hc'⟩ := E71.even_regular_of_no_double_diameter C hp hev
      hc.ge (by change (D C).card = _; omega) hno
    have hz : ∀ p ∈ C, dist p z = R := by
      intro p h
      obtain ⟨j,_,hj,hj'⟩ := (hc' p).mp h
      exact E59.dist_centre z p R _ hR hj hj'
    exact (see_three hc hx hS hr hsub hz nx).elim
  obtain ⟨v,hv⟩ := E51.exists_ccw_enum C hp (by omega)
  obtain ⟨w,hw,hmax⟩ := E101.exists_enum_long_diameter (N := 3) hc (by decide)
    hD.le hv (E71.exists_double_diameter hno)
  have hpoly : E51.CcwPolygon 6 w := hc ▸ hw.poly
  have hs : ∀ i j, i < j → j < i + 6 → dist (w i) (w j) ∈ S :=
    fun i j hij hj => hsub (mem_dists (hw.mem i) (hw.mem j) (hpoly.ne (by decide) hij hj))
  have htop : dist (w 0) (w 4) = r := by
    refine le_antisymm (hm _ (hs 0 4 (by decide) (by decide))) ?_
    obtain ⟨⟨a,b⟩,hab,e⟩ := mem_image.mp (show r ∈ D C by rw [he]; exact hr)
    obtain ⟨ha,hb,_⟩ := mem_offDiag.mp hab
    exact e ▸ hmax a ha b hb
  have hmw : ∀ i j, dist (w i) (w j) ≤ dist (w 0) (w 4) :=
    fun i j => hmax _ (hw.mem i) _ (hw.mem j)
  obtain ⟨h03,h14⟩ := hpoly.cap_rigid hs (a := 0) (b := 4) (by decide) (by decide)
    (by omega) (fun i j _ _ _ => hmw i j)
  have e03 : dist (w 0) (w 3) = r := h03.trans htop
  have e14 : dist (w 1) (w 4) = r := h14.trans htop
  have pick (u : P) (hu : u ∈ C) (nu : ∀ p ∈ C, dist p u ≠ r) :
      u = w 2 ∨ u = w 5 := by
    obtain ⟨i,hi,rfl⟩ := hw.surj u hu
    rw [hc] at hi
    interval_cases i
    · exact (nu _ (hw.mem 3) ((dist_comm _ _).trans e03)).elim
    · exact (nu _ (hw.mem 4) ((dist_comm _ _).trans e14)).elim
    · exact Or.inl rfl
    · exact (nu _ (hw.mem 0) e03).elim
    · exact (nu _ (hw.mem 1) e14).elim
    · exact Or.inr rfl
  have miss (i : ℕ) (e : x = w i ∨ y = w i) :
      ∀ j, dist (w i) (w j) < dist (w 0) (w 4) := by
    intro j
    refine lt_of_le_of_ne (hmw i j) fun heq => ?_
    have h : dist (w j) (w i) = r := (dist_comm _ _).trans (heq.trans htop)
    rcases e with rfl|rfl
    · exact nx _ (hw.mem j) h
    · exact ny _ (hw.mem j) h
  rcases pick x hx nx with h|h <;> rcases pick y hy ny with k|k
  · exact h.trans k.symm
  · exact (hexagon hpoly S hS.le hs hmw (miss 2 (.inl h)) (miss 5 (.inr k))).elim
  · exact (hexagon hpoly S hS.le hs hmw (miss 2 (.inr k)) (miss 5 (.inl h))).elim
  · exact h.trans k.symm

def OnCircle (C : Finset P) : Prop := ∃ z : P, ∃ R : ℝ, ∀ p ∈ C, dist p z = R

lemma common_circle {A B F C : Finset P} (hs : C ⊆ B) (ht : C ⊆ F)
    (hc : 2 < C.card) (hu : ∀ p ∈ A, p ∈ B ∨ p ∈ F)
    (hb : OnCircle B) (hf : OnCircle F) : OnCircle A := by
  obtain ⟨z,R,hz⟩ := hb
  obtain ⟨w,T,hw⟩ := hf
  have e : z = w := by
    by_contra h
    have hsub : C ⊆ C.filter (fun p => dist p z = R ∧ dist p w = T) := by
      intro p hp
      exact mem_filter.mpr ⟨hp,hz p (hs hp),hw p (ht hp)⟩
    exact hc.not_ge ((card_le_card hsub).trans (card_circle_inter_le_two C z w h R T))
  subst w
  obtain ⟨p,hp⟩ := card_pos.mp (show 0 < C.card by omega)
  have er := (hz p (hs hp)).symm.trans (hw p (ht hp))
  subst T
  exact ⟨z,R,fun v hv => (hu v hv).elim (hz v) (hw v)⟩

lemma circle_bound {A : Finset P} {r : ℝ} (h : OnCircle A) :
    pairMultiplicity A r ≤ A.card := by
  obtain ⟨z,R,hz⟩ := h
  have hs : E A r ⊆ crossPairs A A r := by
    intro p hp
    obtain ⟨hm,hd⟩ := mem_filter.mp hp
    obtain ⟨hu,hv,_⟩ := mem_offDiag.mp hm
    exact mem_filter.mpr ⟨mem_product.mpr ⟨hu,hv⟩,hd⟩
  have hdeg : ∀ y ∈ A, (A.filter fun x => dist x y = r).card ≤ 2 := by
    intro y hy
    by_cases e : y = z
    · have hR := hz y hy
      rw [e,dist_self] at hR
      have hs : A ⊆ {z} := fun x hx =>
        mem_singleton.mpr (dist_eq_zero.mp ((hz x hx).trans hR.symm))
      have := card_le_card hs
      rw [card_singleton] at this
      exact (card_filter_le _ _).trans (by omega)
    refine le_trans (card_le_card ?_) (card_circle_inter_le_two A y z e r R)
    intro x hx
    obtain ⟨hx,hd⟩ := mem_filter.mp hx
    exact mem_filter.mpr ⟨hx,hd,hz x hx⟩
  have hc := card_le_card hs
  rw [cross_cols] at hc
  have h' := hc.trans (sum_le_sum hdeg)
  rw [sum_const,smul_eq_mul] at h'
  change (E A r).card / 2 ≤ A.card
  omega

lemma live_circle {B : Finset P} {r : ℝ} (hc : B.card = 7) (hD : (D B).card ≤ 3)
    (hm : ∀ x ∈ B, ∀ y ∈ B, dist x y ≤ r)
    (hl : ∀ x ∈ B, x ∈ live B r) : OnCircle B := by
  have hp : InPosition B := by
    refine position hm ?_
    intro x hx
    obtain ⟨y,hy,he⟩ := (mem_filter.mp (hl x hx)).2
    exact ⟨y,hy,(dist_comm _ _).trans he⟩
  exact odd_circle B hp ⟨3,by omega⟩ (by omega) (by omega)

/-- Below the unique diameter, both seven-point deletions use the same
three lengths. Saturation first gives a circle on one deletion, then on both. -/
theorem eight_core {A : Finset P} {a b : P} {S : Finset ℝ} {r : ℝ}
    (hn : A.card = 8) (ha : a ∈ A) (hb : b ∈ A) (hne : a ≠ b)
    (hS : S.card = 3) (hr : r ∈ S) (hm : ∀ d ∈ S, d ≤ r) (hp : 0 < r)
    (hab : dist a b ≠ r)
    (hB : D (A.erase a) ⊆ S) (hF : D (A.erase b) ⊆ S)
    (heavy : A.card < pairMultiplicity A r) : False := by
  let B := A.erase a
  let F := A.erase b
  let C := B.erase b
  have hBA : B ⊆ A := erase_subset _ _
  have hFA : F ⊆ A := erase_subset _ _
  have hCB : C ⊆ B := erase_subset _ _
  have hCF : C ⊆ F := fun x hx => mem_erase.mpr ⟨ne_of_mem_erase hx,hBA (hCB hx)⟩
  have hCA := hCB.trans hBA
  have hbc : B.card = 7 := by have : B.card + 1 = A.card := card_erase_add_one ha; omega
  have hfc : F.card = 7 := by have : F.card + 1 = A.card := card_erase_add_one hb; omega
  have hbB : b ∈ B := mem_erase.mpr ⟨hne.symm,hb⟩
  have haF : a ∈ F := mem_erase.mpr ⟨hne,ha⟩
  have hc : C.card = 6 := by have : C.card + 1 = B.card := card_erase_add_one hbB; omega
  have hD : D C ⊆ S := (dists_mono hCB).trans hB
  have hu : ∀ p ∈ A, p ∈ B ∨ p ∈ F := by
    intro p h
    by_cases e : p = a
    · exact Or.inr (e.symm ▸ haF)
    · exact Or.inl (mem_erase.mpr ⟨e,h⟩)
  have bound {T : Finset P} (hs : D T ⊆ S) : ∀ x ∈ T, ∀ y ∈ T, dist x y ≤ r := by
    intro x hx y hy
    by_cases e : x = y
    · rw [e,dist_self]; exact hp.le
    exact hm _ (hs (mem_dists hx hy e))
  have satB := (star_count ha hp (bound hB)).2 heavy
  have satF := (star_count hb hp (bound hF)).2 heavy
  have conv : InPosition C := by
    refine position (A := A) (r := r) ?_ ?_
    · intro x hx y hy
      exact (hu y hy).elim (bound hB x (hCB hx) y) (bound hF x (hCF hx) y)
    · intro x hx
      by_cases e : x ∈ live B r
      · obtain ⟨w,hw,he⟩ := (mem_filter.mp e).2
        exact ⟨w,hBA hw,(dist_comm _ _).trans he⟩
      exact ⟨a,ha,satB x (hCB hx) e⟩
  have iso {T : Finset P} (hs : C ⊆ T) {x : P} (hx : x ∈ T) (e : x ∉ live T r) :
      ∀ p ∈ C, dist p x ≠ r :=
    fun p h he => e (mem_filter.mpr ⟨hx,p,hs h,he⟩)
  have inB {x : P} (hx : x ∈ B) (e : x ∉ live B r) : x ∈ C := by
    refine mem_erase.mpr ⟨?_,hx⟩
    intro ex
    subst x
    exact hab ((dist_comm _ _).trans (satB b hx e))
  have inF {x : P} (hx : x ∈ F) (e : x ∉ live F r) : x ∈ C := by
    refine mem_erase.mpr ⟨ne_of_mem_erase hx,mem_erase.mpr ⟨?_,hFA hx⟩⟩
    intro ex
    subst x
    exact hab (satF a hx e)
  have bCirc : (∀ x ∈ B, x ∈ live B r) → OnCircle B :=
    live_circle hbc ((card_le_card hB).trans hS.le) (bound hB)
  have fCirc : (∀ x ∈ F, x ∈ live F r) → OnCircle F :=
    live_circle hfc ((card_le_card hF).trans hS.le) (bound hF)
  have cCirc : OnCircle C := by
    by_cases h : ∀ x ∈ B, x ∈ live B r
    · obtain ⟨z,R,hz⟩ := bCirc h
      exact ⟨z,R,fun p h => hz p (hCB h)⟩
    push Not at h
    obtain ⟨x,hx,ex⟩ := h
    have h : ∀ y ∈ F, y ∈ live F r := by
      intro y hy
      by_contra ey
      have e := one_isolate hc conv hS hr hm hD (inB hx ex) (inF hy ey)
        (iso hCB hx ex) (iso hCF hy ey)
      subst y
      exact ey (mem_filter.mpr ⟨hy,a,haF,(dist_comm _ _).trans (satB x hx ex)⟩)
    obtain ⟨z,R,hz⟩ := fCirc h
    exact ⟨z,R,fun p h => hz p (hCF h)⟩
  obtain ⟨z,R,hz⟩ := cCirc
  have cb : OnCircle B := by
    apply bCirc
    intro x hx
    by_contra e
    exact see_three hc (inB hx e) hS hr hD hz (iso hCB hx e)
  have cf : OnCircle F := by
    apply fCirc
    intro x hx
    by_contra e
    exact see_three hc (inF hx e) hS hr hD hz (iso hCF hx e)
  exact heavy.not_ge (circle_bound (common_circle hCB hCF (by omega) hu cb cf))

theorem eight {A : Finset P} (hn : A.card = 8)
    (he : 2 * (D A).card = A.card) : 2 ≤ (rareDistances A).card := by
  by_contra fail
  have hD : (D A).Nonempty := card_pos.mp (by omega)
  let Δ := (D A).max' hD
  have hΔ : Δ ∈ D A := max'_mem _ _
  have hm : ∀ e ∈ D A, e ≤ Δ := fun e he => le_max' _ e he
  obtain ⟨hh,_,hf⟩ := budget hΔ hm fail
  let S := (D A).erase Δ
  have hS : S.card = 3 := by have : S.card + 1 = (D A).card := card_erase_add_one hΔ; omega
  have hSn : S.Nonempty := card_pos.mp (by omega)
  let r := S.max' hSn
  have hr : r ∈ S := max'_mem _ _
  have hp := dist_pos_of_mem_image (mem_of_mem_erase hr)
  obtain ⟨⟨a,b⟩,hab,hd⟩ := mem_image.mp hΔ
  obtain ⟨ha,hb,hne⟩ := mem_offDiag.mp hab
  change dist a b = Δ at hd
  have avoid (z : P) (hz : z = a ∨ z = b) : D (A.erase z) ⊆ S := by
    intro d h
    refine mem_erase.mpr ⟨?_,dists_mono (erase_subset z A) h⟩
    obtain ⟨⟨x,y⟩,hxy,rfl⟩ := mem_image.mp h
    obtain ⟨hx,hy,hneq⟩ := mem_offDiag.mp hxy
    intro e
    have htwo := unique_pair ha hb hne hd (hf he) (mem_of_mem_erase hx) (mem_of_mem_erase hy) hneq e
    change (x = a ∧ y = b) ∨ (x = b ∧ y = a) at htwo
    have nx : x ≠ z := ne_of_mem_erase hx
    have ny : y ≠ z := ne_of_mem_erase hy
    rcases hz with rfl|rfl <;> rcases htwo with h|h <;> tauto
  exact eight_core hn ha hb hne hS hr (fun d h => le_max' S d h) hp
    (fun e => ne_of_mem_erase hr (e.symm.trans hd))
    (avoid a (.inl rfl)) (avoid b (.inr rfl)) (hh r hr)

end Wing132

namespace Wing132

open scoped Classical
open Finset Round132 OMA.S_erdos_132 OMA.R_erdos_132_R2 OMA.R_erdos_132_R1_H1_R1

/-- Coordinates along and across the line of the two poles, scaled by their separation. -/
noncomputable def X (u v p : P) : ℝ := (p 0-u 0)*(v 0-u 0)+(p 1-u 1)*(v 1-u 1)
noncomputable def Y (u v p : P) : ℝ := (p 1-u 1)*(v 0-u 0)-(p 0-u 0)*(v 1-u 1)

lemma chart (u v p q : P) :
    (X u v p-X u v q)^2 + (Y u v p-Y u v q)^2 = dist p q ^ 2 * dist u v ^ 2 := by
  rw [dist_sq_coords p q,dist_sq_coords u v]
  unfold X Y
  ring

def TypeAt (u v p : P) (c d : ℝ) := dist p u ^ 2 = c ∧ dist p v ^ 2 = d

lemma coord {u v p : P} {a c d : ℝ} (h : dist u v ^ 2 = a) (t : TypeAt u v p c d) :
    2*X u v p = a+c-d ∧ 4*Y u v p ^ 2 = 4*a*c-(a+c-d)^2 := by
  have h1 : 2*X u v p = a+c-d := by
    rw [← h,← t.1,← t.2,dist_sq_coords,dist_sq_coords,dist_sq_coords]
    unfold X
    ring
  refine ⟨h1,?_⟩
  have h2 := chart u v p u
  rw [show X u v u = 0 by unfold X; ring,show Y u v u = 0 by unfold Y; ring,
      t.1,h] at h2
  rw [← h1]
  linear_combination 4*h2

lemma twins {u v p q : P} {a c d : ℝ} (ha : 0 < a) (h : dist u v ^ 2 = a)
    (t : TypeAt u v p c d) (s : TypeAt u v q c d) (hne : p ≠ q) :
    Y u v p = -Y u v q ∧ Y u v p ≠ 0 ∧ dist p q ^ 2 * a = 4*a*c-(a+c-d)^2 := by
  obtain ⟨xp,yp⟩ := coord h t
  obtain ⟨xq,yq⟩ := coord h s
  have m := chart u v p q
  rw [h,show X u v p = X u v q by linarith only [xp,xq]] at m
  have pos := mul_pos (sq_pos_of_pos (dist_pos.mpr hne)) ha
  have hy : Y u v p = -Y u v q := by
    rcases sq_eq_sq_iff_eq_or_eq_neg.mp (show Y u v p ^ 2 = Y u v q ^ 2 by
      linarith only [yp,yq]) with e|e
    · rw [e] at m
      nlinarith only [pos,m]
    exact e
  rw [← neg_eq_iff_eq_neg.mpr hy] at m
  exact ⟨hy,fun e => by rw [e] at m; nlinarith only [m,pos],by nlinarith only [m,yp]⟩

def Palette (A : Finset P) (a b c : ℝ) :=
  ∀ p ∈ A, ∀ q ∈ A, p ≠ q → dist p q ^ 2 = a ∨ dist p q ^ 2 = b ∨ dist p q ^ 2 = c

/-- Two points with squared distances (a,b) and one with (b,a)
would force a fourth distance. -/
lemma mixed {A : Finset P} {u v p q r : P} {a b c : ℝ}
    (ha : 0 < a) (hb : 0 < b) (hne : a ≠ b) (h : dist u v ^ 2 = a)
    (pal : Palette A a b c) (hp : p ∈ A) (hq : q ∈ A) (hr : r ∈ A)
    (tp : TypeAt u v p a b) (tq : TypeAt u v q a b) (tr : TypeAt u v r b a)
    (npq : p ≠ q) : False := by
  obtain ⟨e,_,g⟩ := twins ha h tp tq npq
  obtain ⟨xp,yp⟩ := coord h tp
  obtain ⟨xq,_⟩ := coord h tq
  obtain ⟨xr,yr⟩ := coord h tr
  have npr : p ≠ r := fun eq => hne (tp.1.symm.trans (eq.symm ▸ tr.1))
  have nqr : q ≠ r := fun eq => hne (tq.1.symm.trans (eq.symm ▸ tr.1))
  have pr := chart u v p r
  have qr := chart u v q r
  rw [h,show X u v p-X u v r = a-b by linarith only [xp,xr]] at pr
  rw [h,show X u v q-X u v r = a-b by linarith only [xq,xr],← neg_eq_iff_eq_neg.mpr e] at qr
  have both : ∃ d f : ℝ, (d = a ∨ d = b ∨ d = c) ∧ (f = a ∨ f = b ∨ f = c) ∧
      d*a = (a-b)^2 ∧ f*a = a*(a+2*b) := by
    rcases sq_eq_sq_iff_eq_or_eq_neg.mp
      (show Y u v p ^ 2 = Y u v r ^ 2 by nlinarith only [yp,yr]) with s|s
    · rw [← s] at pr qr
      exact ⟨_,_,pal _ hp _ hr npr,pal _ hq _ hr nqr,by nlinarith only [pr],
        by nlinarith only [qr,yp]⟩
    · rw [← neg_eq_iff_eq_neg.mpr s] at pr qr
      exact ⟨_,_,pal _ hq _ hr nqr,pal _ hp _ hr npr,by nlinarith only [qr],
        by nlinarith only [pr,yp]⟩
  obtain ⟨d,f,hd,hf,ed,ef⟩ := both
  have hf' : f = a+2*b := mul_right_cancel₀ ha.ne' (by linarith only [ef])
  have hc : c = a+2*b := by rcases hf with hf|hf|hf <;> linarith
  have hdlt : d < f := by
    apply lt_of_mul_lt_mul_right _ ha.le
    have pos := mul_pos (sq_pos_of_pos (dist_pos.mpr npq)) ha
    nlinarith only [pos,g,ed,ef]
  have hg := pal p hp q hq npq
  rcases hd with hd|hd|hd
  · rw [hd] at ed
    have he : b = 2*a := mul_left_cancel₀ hb.ne' (by nlinarith only [ed])
    have hq' : dist p q ^ 2 = 4*a := mul_right_cancel₀ ha.ne' (by rw [he] at g; nlinarith only [g])
    rcases hg with hg|hg|hg <;> linarith
  · rw [hd] at ed
    have hq' : dist p q ^ 2 = a+b := mul_right_cancel₀ ha.ne' (by nlinarith only [g,ed])
    rcases hg with hg|hg|hg <;> linarith
  · linarith

/-- Two pairs on the perpendicular bisector are also impossible.
The two cross lengths are distinct and below the diameter, but their
squares sum to a + 2b, while the two available values sum to a + b. -/
lemma aligned {A : Finset P} {u v p q r s : P} {a b c : ℝ}
    (ha : 0 < a) (hb : 0 < b) (hne : a ≠ b) (hac : a < c) (hbc : b < c)
    (h : dist u v ^ 2 = a) (pal : Palette A a b c)
    (hp : p ∈ A) (hq : q ∈ A) (hr : r ∈ A) (hs : s ∈ A)
    (tp : TypeAt u v p a a) (tq : TypeAt u v q a a)
    (tr : TypeAt u v r b b) (ts : TypeAt u v s b b)
    (npq : p ≠ q) (nrs : r ≠ s) : False := by
  obtain ⟨ep,yp,gp⟩ := twins ha h tp tq npq
  obtain ⟨_,yr,gr⟩ := twins ha h tr ts nrs
  have g₁ : dist p q ^ 2 = 3*a := mul_right_cancel₀ ha.ne' (by nlinarith only [gp])
  have g₂ : dist r s ^ 2 = 4*b-a := mul_right_cancel₀ ha.ne' (by nlinarith only [gr])
  have upper' : 3*a ≤ c ∧ 4*b-a ≤ c := by
    constructor
    · rcases pal p hp q hq npq with e|e|e <;> linarith only [e,g₁,hac,hbc]
    · rcases pal r hr s hs nrs with e|e|e <;> linarith only [e,g₂,hac,hbc]
  obtain ⟨xp,mp⟩ := coord h tp
  obtain ⟨xq,_⟩ := coord h tq
  obtain ⟨xr,mr⟩ := coord h tr
  have pr := chart u v p r
  have qr := chart u v q r
  rw [h,show X u v p = X u v r by linarith only [xp,xr]] at pr
  rw [h,show X u v q = X u v r by linarith only [xq,xr],← neg_eq_iff_eq_neg.mpr ep] at qr
  have hsum : dist p r ^ 2 + dist q r ^ 2 = a+2*b :=
    mul_right_cancel₀ ha.ne' (by nlinarith only [pr,qr,mp,mr])
  have dif : dist p r ^ 2 ≠ dist q r ^ 2 := by
    intro e
    rw [e] at pr
    exact (mul_ne_zero yp yr) (by nlinarith only [pr,qr])
  have npr : p ≠ r := fun eq => hne (tp.1.symm.trans (eq.symm ▸ tr.1))
  have nqr : q ≠ r := fun eq => hne (tq.1.symm.trans (eq.symm ▸ tr.1))
  have pp := sq_pos_of_pos (dist_pos.mpr npr)
  have pq := sq_pos_of_pos (dist_pos.mpr nqr)
  rcases pal p hp r hr npr with e|e|e <;> rcases pal q hq r hr nqr with f|f|f
  all_goals first | exact dif (e.trans f.symm) | linarith only [pp,pq,hsum,hb,upper'.1,upper'.2,e,f]

/-- The four possible distance patterns have capacities at most two.
The mixed patterns together contribute at most two, so both diagonal
patterns would have to be full. -/
theorem six_codes {A B : Finset P} {u v : P} {a b c : ℝ}
    (ha : 0 < a) (hb : 0 < b) (hne : a ≠ b) (hac : a < c) (hbc : b < c)
    (h : dist u v ^ 2 = a) (pal : Palette A a b c)
    (hs : B ⊆ A) (hn : B.card = 6)
    (hu : ∀ p ∈ B, dist p u ^ 2 = a ∨ dist p u ^ 2 = b)
    (hv : ∀ p ∈ B, dist p v ^ 2 = a ∨ dist p v ^ 2 = b) : False := by
  let G (i j : ℝ) := B.filter fun p => TypeAt u v p i j
  have nuv : u ≠ v := by intro e; rw [e,dist_self] at h; nlinarith
  have cap (i j : ℝ) : (G i j).card ≤ 2 := by
    refine le_trans (card_le_card ?_) (card_circle_inter_le_two B u v nuv (Real.sqrt i) (Real.sqrt j))
    intro p hp
    obtain ⟨hp,t⟩ := mem_filter.mp hp
    exact mem_filter.mpr ⟨hp,by rw [← t.1,Real.sqrt_sq dist_nonneg],
      by rw [← t.2,Real.sqrt_sq dist_nonneg]⟩
  have mem {p : P} {i j : ℝ} (hp : p ∈ G i j) : p ∈ A := hs (mem_filter.mp hp).1
  have ty {p : P} {i j : ℝ} (hp : p ∈ G i j) : TypeAt u v p i j := (mem_filter.mp hp).2
  have hmix : (G a b).card + (G b a).card ≤ 2 := by
    by_contra! bad
    have hab := cap a b
    have hba := cap b a
    by_cases hi : 1 < (G a b).card
    · obtain ⟨p,hp,q,hq,ne⟩ := one_lt_card.mp hi
      obtain ⟨r,hr⟩ := card_pos.mp (show 0 < (G b a).card by omega)
      exact mixed ha hb hne h pal (mem hp) (mem hq) (mem hr) (ty hp) (ty hq) (ty hr) ne
    · obtain ⟨p,hp,q,hq,ne⟩ := one_lt_card.mp (show 1 < (G b a).card by omega)
      obtain ⟨r,hr⟩ := card_pos.mp (show 0 < (G a b).card by omega)
      have h' : dist v u ^ 2 = a := by rw [dist_comm,h]
      exact mixed ha hb hne h' pal (mem hp) (mem hq) (mem hr)
        ⟨(ty hp).2,(ty hp).1⟩ ⟨(ty hq).2,(ty hq).1⟩ ⟨(ty hr).2,(ty hr).1⟩ ne
  have sub : B ⊆ (G a a ∪ G b b) ∪ (G a b ∪ G b a) := by
    intro p hp
    simp only [mem_union]
    rcases hu p hp with h|h <;> rcases hv p hp with k|k
    · exact .inl (.inl (mem_filter.mpr ⟨hp,h,k⟩))
    · exact .inr (.inl (mem_filter.mpr ⟨hp,h,k⟩))
    · exact .inr (.inr (mem_filter.mpr ⟨hp,h,k⟩))
    · exact .inl (.inr (mem_filter.mpr ⟨hp,h,k⟩))
  have hu' := (card_le_card sub).trans (card_union_le _ _)
  have ht := card_union_le (G a a) (G b b)
  have hm := card_union_le (G a b) (G b a)
  have haa := cap a a
  have hbb := cap b b
  obtain ⟨p,hp,q,hq,npq⟩ := one_lt_card.mp (show 1 < (G a a).card by omega)
  obtain ⟨r,hr,s,hs',nrs⟩ := one_lt_card.mp (show 1 < (G b b).card by omega)
  exact aligned ha hb hne hac hbc h pal (mem hp) (mem hq) (mem hr) (mem hs')
    (ty hp) (ty hq) (ty hr) (ty hs') npq nrs

theorem few_live {A : Finset P} {d : ℝ} (hn : A.card = 8)
    (hD : (D A).card = 3) (hd : d ∈ D A) (hm : ∀ e ∈ D A, e ≤ d)
    (fail : ¬ 2 ≤ (rareDistances A).card) : (live A d).card ≤ 6 := by
  let B := live A d
  have bs : B ⊆ A := filter_subset _ _
  have hconv : InPosition B := by
    refine position (r := d) (A := A) (fun x hx => upper hd hm x (bs hx)) ?_
    intro x hx
    obtain ⟨w,hw,he⟩ := (mem_filter.mp hx).2
    exact ⟨w,hw,(dist_comm _ _).trans he⟩
  have hle : (D B).card ≤ 3 := (card_le_card (dists_mono bs)).trans hD.le
  have l := altman B hconv
  change B.card / 2 ≤ (D B).card at l
  change B.card ≤ 6
  by_contra! big
  have h7 : B.card = 7 := by omega
  obtain ⟨z,R,hz⟩ := odd_circle B hconv ⟨3,by omega⟩ (by omega) (by omega)
  let U := (D A).erase d
  have uc : U.card = 2 := by have : U.card + 1 = (D A).card := card_erase_add_one hd; omega
  have rem := card_sdiff_add_card_eq_card bs
  obtain ⟨x,hx⟩ := card_eq_one.mp (show (A \ B).card = 1 by omega)
  have hxm : x ∈ A \ B := by rw [hx]; exact mem_singleton_self _
  obtain ⟨hxa,hxb⟩ := mem_sdiff.mp hxm
  have seen : ∀ p ∈ B, dist x p ∈ U := by
    intro p hp
    refine mem_erase.mpr ⟨?_,mem_dists hxa (bs hp) (fun e => hxb (e.symm ▸ hp))⟩
    intro e
    exact hxb (mem_filter.mpr ⟨hxa,p,bs hp,(dist_comm p x).trans e⟩)
  have ex : x = z := by
    by_contra h
    have := off_centre hz h seen
    omega
  subst z
  obtain ⟨t,ht,ne⟩ : ∃ t ∈ U, t ≠ R := by
    obtain ⟨i,hi,j,hj,nij⟩ := one_lt_card.mp (show 1 < U.card by omega)
    by_cases e : i = R
    · exact ⟨j,hj,nij.symm.trans_eq e⟩
    · exact ⟨i,hi,e⟩
  have ht0 := dist_pos_of_mem_image (mem_of_mem_erase ht)
  have see (p : P) (hp : p ∈ A) (e : dist p x = t) : False := by
    by_cases h : p ∈ B
    · exact ne (e.symm.trans (hz p h))
    · have eq := mem_sdiff.mpr ⟨hp,h⟩
      rw [hx,mem_singleton] at eq
      rw [eq,dist_self] at e
      exact ht0.ne e
  have hs : E A t ⊆ E B t := by
    rintro ⟨p,q⟩ h
    obtain ⟨h,e⟩ := mem_filter.mp h
    obtain ⟨hp,hq,hpq⟩ := mem_offDiag.mp h
    change dist p q = t at e
    have inside (p : P) (hp : p ∈ A) (h : p ≠ x) : p ∈ B := by
      by_contra h'
      have eq := mem_sdiff.mpr ⟨hp,h'⟩
      rw [hx,mem_singleton] at eq
      exact h eq
    refine mem_filter.mpr ⟨mem_offDiag.mpr ⟨inside p hp ?_,inside q hq ?_,hpq⟩,e⟩
    · rintro rfl
      exact see _ hq ((dist_comm _ _).trans e)
    · rintro rfl
      exact see _ hp e
  have ht' := (budget hd hm fail).1 t ht
  have hc := circle_bound (r := t) (A := B) ⟨x,R,hz⟩
  change A.card < (E A t).card / 2 at ht'
  change (E B t).card / 2 ≤ B.card at hc
  have := card_le_card hs
  omega

/-- The three-distance case. -/
theorem three {A : Finset P} (hn : A.card = 8) (hD : (D A).card = 3) :
    2 ≤ (rareDistances A).card := by
  by_contra fail
  have hex : (D A).Nonempty := card_pos.mp (by omega)
  let d := (D A).max' hex
  have hd : d ∈ D A := max'_mem _ _
  have hm : ∀ e ∈ D A, e ≤ d := fun e he => le_max' _ e he
  have hf := few_live hn hD hd hm fail
  have hc := card_sdiff_add_card_eq_card (show live A d ⊆ A from filter_subset _ _)
  obtain ⟨u,hu,v,hv,ne⟩ := one_lt_card.mp (show 1 < (A \ live A d).card by omega)
  obtain ⟨hu,nu⟩ := mem_sdiff.mp hu
  obtain ⟨hv,nv⟩ := mem_sdiff.mp hv
  let S := (D A).erase d
  have cs : S.card = 2 := by have : S.card + 1 = (D A).card := card_erase_add_one hd; omega
  have hs : dist u v ∈ S :=
    mem_erase.mpr ⟨fun e => nv (mem_filter.mpr ⟨hv,u,hu,e⟩),mem_dists hu hv ne⟩
  obtain ⟨t,ht⟩ := card_eq_one.mp (show (S.erase (dist u v)).card = 1 by
    have := card_erase_add_one hs; omega)
  have tt : t ∈ S.erase (dist u v) := by rw [ht]; exact mem_singleton_self _
  obtain ⟨nt,tm⟩ := mem_erase.mp tt
  have td := dist_pos_of_mem_image (mem_of_mem_erase tm)
  have uv := dist_pos.mpr ne
  have lt (w : ℝ) (hw : w ∈ S) : w < d :=
    lt_of_le_of_ne (hm w (mem_of_mem_erase hw)) (ne_of_mem_erase hw)
  have types (w : ℝ) (hw : w ∈ S) : w^2 = dist u v ^ 2 ∨ w^2 = t^2 := by
    by_cases he : w = dist u v
    · exact .inl (congrArg (fun z : ℝ => z^2) he)
    have tw := mem_erase.mpr ⟨he,hw⟩
    rw [ht,mem_singleton] at tw
    exact .inr (congrArg (fun z : ℝ => z^2) tw)
  have pal : Palette A (dist u v ^ 2) (t^2) (d^2) := by
    intro p hp q hq h
    by_cases e : dist p q = d
    · exact .inr (.inr (by rw [e]))
    rcases types _ (mem_erase.mpr ⟨e,mem_dists hp hq h⟩) with he|he
    · exact .inl he
    · exact .inr (.inl he)
  let B := (A.erase u).erase v
  have bs : B ⊆ A := (erase_subset _ _).trans (erase_subset _ _)
  have bc : B.card = 6 := by
    have he : v ∈ A.erase u := mem_erase.mpr ⟨ne.symm,hv⟩
    have : B.card + 1 = (A.erase u).card := card_erase_add_one he
    have := card_erase_add_one hu
    omega
  refine six_codes (u := u) (v := v) (sq_pos_of_pos uv) (sq_pos_of_pos td)
    (fun h => nt ((sq_eq_sq₀ td.le uv.le).mp h.symm))
    (pow_lt_pow_left₀ (lt _ hs) uv.le (by decide : 2 ≠ 0))
    (pow_lt_pow_left₀ (lt _ tm) td.le (by decide : 2 ≠ 0)) rfl pal bs bc ?_ ?_
  · intro p hp
    exact types _ (mem_erase.mpr ⟨fun e => nu (mem_filter.mpr ⟨hu,p,bs hp,e⟩),
      mem_dists (bs hp) hu (ne_of_mem_erase (mem_of_mem_erase hp))⟩)
  · intro p hp
    exact types _ (mem_erase.mpr ⟨fun e => nv (mem_filter.mpr ⟨hv,p,bs hp,e⟩),
      mem_dists (bs hp) hv (ne_of_mem_erase hp)⟩)

end Wing132

theorem OMA.solution : OMA.R_erdos_132_R1_H1_R2_H3_R1_H2_R1.H1 := by
  intro A hn lo hi
  change 3 ≤ (Round132.D A).card at lo
  change (Round132.D A).card ≤ 4 at hi
  by_cases h : (Round132.D A).card = 3
  · exact Wing132.three hn h
  · exact Wing132.eight hn (by omega)
