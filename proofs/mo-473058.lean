import OMAStatements.S_mo_473058
import Mathlib

namespace OMA.MO473058

open OMA.S_mo_473058

open OMA.S_mo_473058

open unitInterval

noncomputable def tr (x : ℝ) : ℝ := min 1 (3 * min x (1 - x))

theorem tr_mem (x : ℝ) (h0 : 0 ≤ x) (h1 : x ≤ 1) : tr x ∈ Set.Icc (0:ℝ) 1 :=
  ⟨le_min zero_le_one (mul_nonneg (by norm_num) (le_min h0 (by linarith))), min_le_left _ _⟩

theorem tr_low (b : ℝ) (h1 : b ≤ 1) : tr (b / 3) = b := by
  unfold tr
  rw [min_eq_left (by linarith : b / 3 ≤ 1 - b / 3)]
  have e : 3 * (b / 3) = b := by ring
  rw [e, min_eq_right h1]

theorem tr_high (b : ℝ) (h1 : b ≤ 1) : tr (1 - b / 3) = b := by
  unfold tr
  rw [min_eq_right (by linarith : 1 - (1 - b / 3) ≤ 1 - b / 3)]
  have e : 3 * (1 - (1 - b / 3)) = b := by ring
  rw [e, min_eq_right h1]

noncomputable def T (x : I) : I := ⟨tr x, tr_mem x x.2.1 x.2.2⟩

theorem T_cont : Continuous T := by
  unfold T tr
  exact Continuous.subtype_mk (continuous_const.min (continuous_const.mul
    (continuous_subtype_val.min (continuous_const.sub continuous_subtype_val)))) _

noncomputable def F (p : I × I) : I × I := (p.2, T p.1)

theorem F_cont : Continuous F := by
  unfold F
  exact continuous_snd.prodMk (T_cont.comp continuous_fst)

theorem horseshoe : HasHorseshoe F := by
  have hc : Continuous (fun p : I × I => ((p.1 : I) : ℝ)) :=
    continuous_subtype_val.comp continuous_fst
  have hd : Disjoint {p : I × I | (p.1 : ℝ) ≤ 1 / 3} {p : I × I | 2 / 3 ≤ (p.1 : ℝ)} := by
    rw [Set.disjoint_left]
    intro p h0 h1
    have h0' : (p.1 : ℝ) ≤ 1 / 3 := h0
    have h1' : 2 / 3 ≤ (p.1 : ℝ) := h1
    linarith
  refine ⟨2, le_rfl, ![{p : I × I | (p.1 : ℝ) ≤ 1 / 3}, {p : I × I | 2 / 3 ≤ (p.1 : ℝ)}],
    ?_, ?_, ?_⟩
  · intro i
    fin_cases i
    · show IsCompact {p : I × I | (p.1 : ℝ) ≤ 1 / 3} ∧
        (interior {p : I × I | (p.1 : ℝ) ≤ 1 / 3}).Nonempty
      refine ⟨(isClosed_le hc continuous_const).isCompact, ⟨(0, 0), ?_⟩⟩
      refine interior_maximal (t := {p : I × I | (p.1 : ℝ) < 1 / 3})
        (fun q (hq : ((q.1 : I) : ℝ) < 1 / 3) => le_of_lt hq)
        (isOpen_lt hc continuous_const) ?_
      show ((0 : I) : ℝ) < 1 / 3
      norm_num
    · show IsCompact {p : I × I | 2 / 3 ≤ (p.1 : ℝ)} ∧
        (interior {p : I × I | 2 / 3 ≤ (p.1 : ℝ)}).Nonempty
      refine ⟨(isClosed_le continuous_const hc).isCompact, ⟨(1, 0), ?_⟩⟩
      refine interior_maximal (t := {p : I × I | 2 / 3 < (p.1 : ℝ)})
        (fun q (hq : (2 / 3 : ℝ) < ((q.1 : I) : ℝ)) => le_of_lt hq)
        (isOpen_lt continuous_const hc) ?_
      show (2 / 3 : ℝ) < ((1 : I) : ℝ)
      norm_num
  · intro i j hij
    fin_cases i <;> fin_cases j
    · exact absurd rfl hij
    · exact hd.mono interior_subset interior_subset
    · exact hd.symm.mono interior_subset interior_subset
    · exact absurd rfl hij
  · intro q _
    rw [Set.mem_iInter]
    intro i
    have hq0 : (0:ℝ) ≤ q.2 := q.2.2.1
    have hq1 : (q.2 : ℝ) ≤ 1 := q.2.2.2
    fin_cases i
    · refine ⟨(⟨(q.2 : ℝ) / 3, ⟨by linarith, by linarith⟩⟩, q.1), ?_, ?_⟩
      · show (q.2 : ℝ) / 3 ≤ 1 / 3
        linarith
      · exact Prod.ext rfl (Subtype.ext (tr_low _ hq1))
    · refine ⟨(⟨1 - (q.2 : ℝ) / 3, ⟨by linarith, by linarith⟩⟩, q.1), ?_, ?_⟩
      · show (2 / 3 : ℝ) ≤ 1 - (q.2 : ℝ) / 3
        linarith
      · exact Prod.ext rfl (Subtype.ext (tr_high _ hq1))

theorem notTri : GenuinelyNotTriangular F := by
  unfold GenuinelyNotTriangular
  rintro ⟨K, -, ⟨p, hp⟩, G, ⟨f, g, -, -, hG⟩, hFG⟩
  obtain ⟨U, hUK, hU, hpU⟩ := mem_interior.mp hp
  obtain ⟨u, v, -, hv, hpu, hpv, huv⟩ := isOpen_prod_iff.mp hU p.1 p.2 hpU
  have hinf : v.Infinite := infinite_of_mem_nhds p.2 (hv.mem_nhds hpv)
  obtain ⟨a, ha, b, hb, hab⟩ := hinf.nontrivial
  have key : ∀ y ∈ v, y = f p.1 := by
    intro y hy
    have h1 := hFG (hUK (huv (Set.mk_mem_prod hpu hy)))
    rw [hG] at h1
    exact congrArg Prod.fst h1
  exact hab ((key a ha).trans (key b hb).symm)

theorem main' : ∃ F : I × I → I × I,
    Continuous F ∧ HasHorseshoe F ∧ GenuinelyNotTriangular F :=
  ⟨F, F_cont, horseshoe, notTri⟩

end OMA.MO473058

theorem OMA.solution : type_of% @OMA.S_mo_473058.main := by
  exact OMA.MO473058.main'
