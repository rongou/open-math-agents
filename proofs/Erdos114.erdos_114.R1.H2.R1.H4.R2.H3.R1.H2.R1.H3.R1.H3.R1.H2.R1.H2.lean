import OMAReductions.R_Erdos114_erdos_114_R1_H2_R1_H4_R2_H3_R1_H2_R1_H3_R1_H3_R1_H2_R1
import Mathlib

noncomputable section
open Set MeasureTheory Polynomial
open scoped ENNReal
namespace EHP
def sexticDeficit (a₀ a₁ a₂ a₃ a₄ h : ℝ) : ℝ :=
  a₀ + a₁ * h + a₂ * h ^ 2 + a₃ * h ^ 3 + a₄ * h ^ 4 - 4 * h ^ 6


def cubicPhaseTest (n α β f g θ h : ℝ) : ℝ :=
  g ^ 2 * Real.sin (n * θ + α) ^ 2 * Real.sin ((n - 3) * θ + α + β) ^ 2 +
  4 / 27 * f ^ 3 * Real.sin (n * θ + α) * Real.sin ((n - 2) * θ + α) ^ 3 +
  2 * h * f * g * Real.sin (2 * θ) * Real.sin (n * θ + α) * Real.sin ((n - 3) * θ + α + β) +
  h ^ 2 * f ^ 2 * (Real.sin (2 * θ) ^ 2 - 4 / 3 * Real.sin ((n - 2) * θ + α) ^ 2) +
  4 * h ^ 3 * g * Real.cos (n * θ + α) * Real.sin ((n - 3) * θ + α + β) +
  4 * h ^ 4 * f * Real.cos (2 * θ) - 4 * h ^ 6


theorem cubicPhaseTest_as_sextic (n α β f g θ : ℝ) :
    cubicPhaseTest n α β f g θ =
      sexticDeficit
        (g ^ 2 * Real.sin (n * θ + α) ^ 2 * Real.sin ((n - 3) * θ + α + β) ^ 2 +
          4 / 27 * f ^ 3 * Real.sin (n * θ + α) * Real.sin ((n - 2) * θ + α) ^ 3)
        (2 * f * g * Real.sin (2 * θ) * Real.sin (n * θ + α) * Real.sin ((n - 3) * θ + α + β))
        (f ^ 2 * (Real.sin (2 * θ) ^ 2 - 4 / 3 * Real.sin ((n - 2) * θ + α) ^ 2))
        (4 * g * Real.cos (n * θ + α) * Real.sin ((n - 3) * θ + α + β))
        (4 * f * Real.cos (2 * θ)) := by
  funext h
  dsimp [cubicPhaseTest, sexticDeficit]
  ring


def quinticPhaseArea (α β f g : ℝ) : ℝ≥0∞ :=
  ∫⁻ θ in Icc (0:ℝ) Real.pi, ∫⁻ h : ℝ, if 0<cubicPhaseTest 5 α β f g θ h then (1:ℝ≥0∞) else 0


theorem lintegral_Icc_translate (f : ℝ → ℝ≥0∞) (a b c : ℝ) :
    (∫⁻ x in Icc a b, f (x+c)) = ∫⁻ x in Icc (a+c) (b+c), f x := by
  have hm (x : ℝ) : x+c ∈ Icc (a+c) (b+c) ↔ x ∈ Icc a b := by
    simp only [mem_Icc, add_le_add_iff_right]
  calc
    _ = ∫⁻ x : ℝ, (Icc (a+c) (b+c)).indicator f (x+c) := by
      rw [← lintegral_indicator measurableSet_Icc]
      apply lintegral_congr
      intro x
      simp only [Set.indicator_apply,hm]
    _ = ∫⁻ x : ℝ, (Icc (a+c) (b+c)).indicator f x :=
      lintegral_add_right_eq_self (μ:=volume) _ c
    _ = _ := lintegral_indicator measurableSet_Icc _


end EHP

noncomputable section
open MeasureTheory Set Polynomial
open scoped ENNReal

namespace EHP

/-- A positive sample at the left endpoint certifies its entire cell except
when the cell contains a zero. The cells are half-open, so a zero at a mesh
point is charged at most once. Only zeros in the sampled interval are needed. -/
theorem positive_samples_measure_lower (F : ℝ → ℝ) (hF : Continuous F)
    (a w : ℝ) (hw : 0 < w) (m : ℕ) (s : Finset ℕ)
    (hs : s ⊆ Finset.range m) (Z : Finset ℝ)
    (hZ : ∀ x ∈ Ioc a (a+(m:ℝ)*w), F x=0 → x∈Z)
    (hpos : ∀ k∈s, 0<F (a+(k:ℝ)*w)) :
    ENNReal.ofReal (((s.card-Z.card:ℕ):ℝ)*w)  ≤ 
      volume ({x : ℝ | 0<F x} ∩ Ioc a (a+(m:ℝ)*w)) := by
  classical
  let left (k : ℕ) := a+(k:ℝ)*w
  let cell (k : ℕ) := Ioc (left k) (left k+w)
  have hsep {k j : ℕ} (hk : k<j) : left k+w  ≤  left j := by
    have hh : (k:ℝ)+1 ≤ j := by exact_mod_cast hk
    dsimp [left]
    linarith only [mul_le_mul_of_nonneg_right hh hw.le]
  have hd {k j : ℕ} (hk : k ≠ j) : Disjoint (cell k) (cell j) := by
    rcases lt_or_gt_of_ne hk with h|h
    · exact Ioc_disjoint_Ioc_of_le (hsep h)
    · exact (Ioc_disjoint_Ioc_of_le (hsep h)).symm
  have hsub {k : ℕ} (hk : k∈s) : cell k ⊆ Ioc a (a+(m:ℝ)*w) := by
    intro x hx
    have hl : a ≤ left k := le_add_of_nonneg_right (mul_nonneg (Nat.cast_nonneg k) hw.le)
    exact ⟨hl.trans_lt hx.1,hx.2.trans (hsep (Finset.mem_range.mp (hs hk)))⟩
  let good := s.filter fun k => ∀ x ∈ cell k, 0<F x
  have hgood : good ⊆ s := Finset.filter_subset _ _
  let bad := s \ good
  have hasZero {k : ℕ} (hk : k∈bad) : ∃ r ∈ cell k, r∈Z := by
    obtain ⟨hks,hkg⟩ := Finset.mem_sdiff.mp hk
    have hbad : ¬∀ x ∈ cell k, 0<F x := fun H => hkg (Finset.mem_filter.mpr ⟨hks,H⟩)
    push_neg at hbad
    obtain ⟨y,hy,hFy⟩ := hbad
    obtain ⟨r,hr,hr0⟩ := intermediate_value_Icc' hy.1.le hF.continuousOn
      (show 0∈Icc (F y) (F (left k)) from ⟨hFy,(hpos k hks).le⟩)
    have hlr : left k < r := lt_of_le_of_ne hr.1 (by
      rintro he
      exact (hpos k hks).ne' (by change F (left k)=0; rw [he,hr0]))
    have hrc : r ∈ cell k := ⟨hlr,hr.2.trans hy.2⟩
    exact ⟨r,hrc,hZ r (hsub hks hrc) hr0⟩
  let pick (k : ℕ) : ℝ := if hk : k∈bad then (hasZero hk).choose else 0
  have hpick {k : ℕ} (hk : k∈bad) : pick k∈cell k ∧ pick k∈Z := by
    simpa only [pick,dif_pos hk] using (hasZero hk).choose_spec
  have hb : bad.card  ≤  Z.card := Finset.card_le_card_of_injOn pick
    (fun _ hk => (hpick hk).2) (by
      intro k hk j hj he
      by_contra hn
      exact Set.disjoint_left.mp (hd hn) (hpick hk).1 (he ▸ (hpick hj).1))
  have hcard := Finset.card_sdiff_add_card_eq_card hgood
  change bad.card+good.card=s.card at hcard
  have hg : s.card-Z.card  ≤  good.card := by omega
  have hmu : volume (⋃ k∈good, cell k) = ENNReal.ofReal ((good.card:ℝ)*w) := by
    rw [measure_biUnion_finset (fun _ _ _ _ h => hd h) (fun _ _ => measurableSet_Ioc)]
    simp only [cell,Real.volume_Ioc,add_sub_cancel_left,Finset.sum_const,nsmul_eq_mul]
    rw [ENNReal.ofReal_mul (Nat.cast_nonneg _)]
    simp
  have inc : (⋃ k∈good, cell k) ⊆ {x : ℝ | 0<F x} ∩ Ioc a (a+(m:ℝ)*w) := by
    intro x hx
    obtain ⟨k,hk,hx⟩ := Set.mem_iUnion₂.mp hx
    exact ⟨(Finset.mem_filter.mp hk).2 x hx,hsub (hgood hk) hx⟩
  calc
    _  ≤  ENNReal.ofReal ((good.card:ℝ)*w) := ENNReal.ofReal_le_ofReal
      (mul_le_mul_of_nonneg_right (by exact_mod_cast hg) hw.le)
    _ = _ := hmu.symm
    _  ≤  _ := measure_mono inc

/-- A polynomial of degree d loses at most d mesh cells in this lower
quadrature bound, independently of its coefficients and any repeated roots. -/
theorem polynomial_positive_samples_lower (P : ℝ[X]) (a w : ℝ) (hw : 0<w)
    (m : ℕ) (s : Finset ℕ) (hs : s ⊆ Finset.range m)
    (hp : ∀ k∈s, 0<P.eval (a+(k:ℝ)*w)) :
    ENNReal.ofReal (((s.card-P.natDegree:ℕ):ℝ)*w)  ≤ 
      volume ({x : ℝ | 0<P.eval x} ∩ Ioc a (a+(m:ℝ)*w)) := by
  classical
  by_cases hP : P=0
  · subst P
    have he : s=∅ := Finset.eq_empty_iff_forall_notMem.mpr (fun k hk => by simpa using hp k hk)
    simp [he]
  have hb := positive_samples_measure_lower P.eval P.continuous a w hw m s hs P.roots.toFinset
    (fun _ _ h => Multiset.mem_toFinset.mpr ((mem_roots hP).mpr h)) hp
  have hd := P.roots.toFinset_card_le.trans (card_roots' P)
  refine le_trans (ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_right ?_ hw.le)) hb
  exact_mod_cast (show s.card-P.natDegree  ≤  s.card-P.roots.toFinset.card by omega)

end EHP


noncomputable section
open MeasureTheory Set Polynomial
open scoped ENNReal

namespace EHP

/-- Multiplication by the d-th power of the circle coordinate removes the
negative frequencies of a trigonometric polynomial of degree at most d. -/
def TrigDegreeLE (d : ℕ) (F : ℝ → ℝ) : Prop :=
  ∃ P : ℂ[X], P.natDegree  ≤  2*d ∧ ∀ t : ℝ,
    P.eval (Complex.exp ((t:ℂ)*Complex.I)) =
      Complex.exp ((t:ℂ)*Complex.I)^d * (F t:ℂ)

namespace TrigDegreeLE

variable {d e : ℕ} {F G : ℝ → ℝ}

theorem const (c : ℝ) : TrigDegreeLE 0 (fun _ => c) :=
  ⟨C (c:ℂ), by simp, by simp⟩

theorem mono (hF : TrigDegreeLE d F) (h : d  ≤  e) : TrigDegreeLE e F := by
  obtain ⟨P,hd,hP⟩ := hF
  refine ⟨X^(e-d)*P, ?_, ?_⟩
  · exact (natDegree_mul_le_of_le (natDegree_X_pow_le ..) hd).trans (by omega)
  · intro t
    simp only [eval_mul,eval_pow,eval_X,hP,←mul_assoc,←pow_add,Nat.sub_add_cancel h]

theorem add (hF : TrigDegreeLE d F) (hG : TrigDegreeLE d G) :
    TrigDegreeLE d (fun t => F t + G t) := by
  obtain ⟨P,hd,hP⟩ := hF
  obtain ⟨Q,he,hQ⟩ := hG
  exact ⟨P+Q, natDegree_add_le_of_degree_le hd he, fun t => by
    simp only [eval_add,hP,hQ,Complex.ofReal_add,mul_add]⟩

theorem sub (hF : TrigDegreeLE d F) (hG : TrigDegreeLE d G) :
    TrigDegreeLE d (fun t => F t - G t) := by
  obtain ⟨P,hd,hP⟩ := hF
  obtain ⟨Q,he,hQ⟩ := hG
  exact ⟨P-Q, (natDegree_sub_le P Q).trans (max_le hd he), fun t => by
    simp only [eval_sub,hP,hQ,Complex.ofReal_sub,mul_sub]⟩

theorem mul (hF : TrigDegreeLE d F) (hG : TrigDegreeLE e G) :
    TrigDegreeLE (d+e) (fun t => F t * G t) := by
  obtain ⟨P,hd,hP⟩ := hF
  obtain ⟨Q,he,hQ⟩ := hG
  exact ⟨P*Q, (natDegree_mul_le_of_le hd he).trans (by omega), fun t => by
    simp only [eval_mul,hP,hQ,Complex.ofReal_mul,pow_add]; ring⟩

theorem pow (hF : TrigDegreeLE d F) (j : ℕ) :
    TrigDegreeLE (d*j) (fun t => F t ^ j) := by
  obtain ⟨P,hd,hP⟩ := hF
  refine ⟨P^j, (natDegree_pow_le_of_le j hd).trans ?_, fun t => ?_⟩
  · simp only [Nat.mul_comm j (2*d),Nat.mul_assoc]
    exact le_rfl
  · simp only [eval_pow,hP,mul_pow,Complex.ofReal_pow,pow_mul]

theorem const_mul (hF : TrigDegreeLE d F) (c : ℝ) :
    TrigDegreeLE d (fun t => c * F t) := by
  simpa only [Nat.zero_add] using (const c).mul hF

private def phase (t : ℝ) := Complex.exp ((t:ℂ)*Complex.I)

private theorem phase_add (s t : ℝ) : phase (s+t)=phase s*phase t := by
  simp [phase,add_mul,Complex.exp_add]

private theorem phase_multiple (d : ℕ) (t : ℝ) : phase ((d:ℝ)*t)=phase t^d := by
  simpa [phase,mul_assoc] using Complex.exp_nat_mul ((t:ℂ)*Complex.I) d

private theorem wave (d : ℕ) (φ : ℝ) (A B : ℂ) (F : ℝ → ℝ)
    (h : ∀ t, (F t:ℂ) = A*phase ((d:ℝ)*t+φ) + B*phase (-((d:ℝ)*t+φ))) :
    TrigDegreeLE d F := by
  refine ⟨C (A*phase φ)*X^(2*d) + C (B*phase (-φ)),
    natDegree_add_le_of_degree_le (natDegree_C_mul_X_pow_le ..) (by rw [natDegree_C]; exact Nat.zero_le _), ?_⟩
  intro t
  have pos : phase t^d * phase ((d:ℝ)*t+φ) = phase φ * phase t^(2*d) := by
    rw [phase_add,phase_multiple,two_mul,pow_add]
    ring
  have neg : phase t^d * phase (-((d:ℝ)*t+φ)) = phase (-φ) := by
    rw [←phase_multiple,←phase_add]
    congr 1
    ring
  change (C (A*phase φ)*X^(2*d) + C (B*phase (-φ))).eval (phase t) = phase t^d * (F t:ℂ)
  simp only [eval_add,eval_mul,eval_C,eval_pow,eval_X,h]
  calc
    _ = A*(phase t^d * phase ((d:ℝ)*t+φ)) + B*(phase t^d * phase (-((d:ℝ)*t+φ))) := by
      rw [pos,neg]; ring
    _ = _ := by ring

theorem cos (d : ℕ) (φ : ℝ) :
    TrigDegreeLE d (fun t => Real.cos ((d:ℝ)*t+φ)) := by
  apply wave d φ (1/2) (1/2)
  intro t
  let u := (d:ℝ)*t+φ
  change (Real.cos u:ℂ) = (1/2)*phase u+(1/2)*phase (-u)
  have h := Complex.two_cos (u:ℂ)
  simp only [phase,Complex.ofReal_cos,Complex.ofReal_neg]
  linear_combination (1/2:ℂ)*h

theorem sin (d : ℕ) (φ : ℝ) :
    TrigDegreeLE d (fun t => Real.sin ((d:ℝ)*t+φ)) := by
  apply wave d φ (-(Complex.I/2)) (Complex.I/2)
  intro t
  let u := (d:ℝ)*t+φ
  change (Real.sin u:ℂ) = -(Complex.I/2)*phase u+(Complex.I/2)*phase (-u)
  have h := Complex.two_sin (u:ℂ)
  simp only [phase,Complex.ofReal_sin,Complex.ofReal_neg]
  linear_combination (1/2:ℂ)*h

/-- Principal arguments of the roots of the representing polynomial cover
every zero on one complete turn, with one endpoint omitted. -/
theorem zero_or_root_cover (hF : TrigDegreeLE d F) :
    (∀ t, F t=0) ∨ ∃ Z : Finset ℝ, Z.card ≤ 2*d ∧
      ∀ t ∈ Ioc (-Real.pi) Real.pi, F t=0 → t∈Z := by
  classical
  obtain ⟨P,hd,hP⟩ := hF
  by_cases hz : P=0
  · subst P
    left
    intro t
    have he := (hP t).symm
    simp only [eval_zero] at he
    exact Complex.ofReal_eq_zero.mp ((mul_eq_zero.mp he).resolve_left
      (pow_ne_zero _ (Complex.exp_ne_zero _)))
  right
  refine ⟨P.roots.toFinset.image Complex.arg, Finset.card_image_le.trans
    (P.roots.toFinset_card_le.trans ((card_roots' P).trans hd)), ?_⟩
  intro t ht hzero
  have hr : Complex.exp ((t:ℂ)*Complex.I) ∈ P.roots.toFinset := by
    apply Multiset.mem_toFinset.mpr
    apply (mem_roots hz).mpr
    simp [hP,hzero]
  refine Finset.mem_image.mpr ⟨_,hr,?_⟩
  rw [Complex.arg_exp_mul_I,toIocMod_eq_self]
  exact ⟨ht.1, by simpa [two_mul] using ht.2⟩

/-- At most 2d positive mesh cells can be lost to zeros on an interval
of principal arguments. The zero polynomial has no positive samples. -/
theorem sampled_positive_measure (hF : TrigDegreeLE d F) (hc : Continuous F)
    (a w : ℝ) (hw : 0<w) (m : ℕ) (ha : -Real.pi  ≤  a)
    (hb : a+(m:ℝ)*w  ≤  Real.pi) (s : Finset ℕ) (hs : s ⊆ Finset.range m)
    (hp : ∀ k∈s, 0<F (a+(k:ℝ)*w)) :
    ENNReal.ofReal (((s.card-2*d:ℕ):ℝ)*w)  ≤ 
      volume ({t : ℝ | 0<F t} ∩ Ioc a (a+(m:ℝ)*w)) := by
  rcases hF.zero_or_root_cover with zero | ⟨roots,hcard,hzeros⟩
  · have he : s=∅ := Finset.eq_empty_iff_forall_notMem.mpr (fun k hk => by
      have h := hp k hk; rw [zero] at h; exact h.false)
    simp [he]
  have hz : ∀ t ∈ Ioc a (a+(m:ℝ)*w), F t=0 → t∈roots :=
    fun t ht => hzeros t ⟨ha.trans_lt ht.1,ht.2.trans hb⟩
  refine le_trans (ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_right ?_ hw.le))
    (positive_samples_measure_lower F hc a w hw m s hs roots hz hp)
  exact_mod_cast (show s.card-2*d  ≤  s.card-roots.card by omega)

end TrigDegreeLE
end EHP

noncomputable section
open MeasureTheory Set Polynomial
open scoped ENNReal

namespace EHP

/-- Every selected interval touches a positive sample at one of its ends.
An interval with a nonpositive interior point then contains a zero in its
interior. Using open interiors prevents double counting zeros at grid points. -/
private theorem positive_endpoint_cells (F : ℝ → ℝ) (hc : Continuous F) (a w : ℝ)
    (hw : 0<w) (m : ℕ) (t : Finset ℕ) (ht : t ⊆ Finset.range m) (Z : Finset ℝ)
    (hz : ∀ x ∈ Ioo a (a+(m:ℝ)*w), F x=0 → x∈Z)
    (hp : ∀ k∈t, 0<F (a+(k:ℝ)*w) ∨ 0<F (a+(k:ℝ)*w+w)) :
    ENNReal.ofReal (((t.card-Z.card:ℕ):ℝ)*w)  ≤ 
      volume ({x : ℝ | 0<F x} ∩ Ioo a (a+(m:ℝ)*w)) := by
  classical
  let left (k : ℕ) := a+(k:ℝ)*w
  let cell (k : ℕ) := Ioo (left k) (left k+w)
  have sep {k j : ℕ} (hk : k<j) : left k+w  ≤  left j := by
    have h : (k:ℝ)+1 ≤ j := by exact_mod_cast hk
    dsimp [left]
    linarith only [mul_le_mul_of_nonneg_right h hw.le]
  have disjoint {k j : ℕ} (h : k ≠ j) : Disjoint (cell k) (cell j) := by
    apply Set.disjoint_left.mpr
    intro x hk hj
    rcases lt_or_gt_of_ne h with he | he
    · exact (hk.2.trans_le (sep he)).not_ge hj.1.le
    · exact (hj.2.trans_le (sep he)).not_ge hk.1.le
  have hsub {k : ℕ} (hk : k∈t) : cell k ⊆ Ioo a (a+(m:ℝ)*w) := by
    intro x hx
    have hl : a ≤ left k := le_add_of_nonneg_right (mul_nonneg (Nat.cast_nonneg k) hw.le)
    exact ⟨hl.trans_lt hx.1,hx.2.trans_le (sep (Finset.mem_range.mp (ht hk)))⟩
  let good := t.filter fun k => ∀ x∈cell k, 0<F x
  let bad := t \ good
  have hg : good ⊆ t := Finset.filter_subset _ _
  have find_zero {k : ℕ} (hk : k∈bad) : ∃ z∈cell k, z∈Z := by
    obtain ⟨hkt,hkg⟩ := Finset.mem_sdiff.mp hk
    have hbad : ¬∀ x∈cell k, 0<F x := fun h => hkg (Finset.mem_filter.mpr ⟨hkt,h⟩)
    push Not at hbad
    obtain ⟨x,hx,hx'⟩ := hbad
    obtain hpos | hpos := hp k hkt
    · obtain ⟨z,hz',hz0⟩ := intermediate_value_Icc' hx.1.le hc.continuousOn
        (show 0∈Icc (F x) (F (left k)) from ⟨hx',hpos.le⟩)
      have hl : left k<z := lt_of_le_of_ne hz'.1 (by
        rintro he; exact hpos.ne' (by change F (left k)=0; rw [he,hz0]))
      have hi : z∈cell k := ⟨hl,hz'.2.trans_lt hx.2⟩
      exact ⟨z,hi,hz z (hsub hkt hi) hz0⟩
    · obtain ⟨z,hz',hz0⟩ := intermediate_value_Icc hx.2.le hc.continuousOn
        (show 0∈Icc (F x) (F (left k+w)) from ⟨hx',hpos.le⟩)
      have hr : z<left k+w := lt_of_le_of_ne hz'.2 (by
        rintro he; exact hpos.ne' (by change F (left k+w)=0; rw [←he,hz0]))
      have hi : z∈cell k := ⟨hx.1.trans_le hz'.1,hr⟩
      exact ⟨z,hi,hz z (hsub hkt hi) hz0⟩
  let pick (k : ℕ) := if hk : k∈bad then (find_zero hk).choose else 0
  have hpick {k : ℕ} (hk : k∈bad) : pick k∈cell k ∧ pick k∈Z := by
    simpa only [pick,dif_pos hk] using (find_zero hk).choose_spec
  have hb : bad.card  ≤  Z.card := Finset.card_le_card_of_injOn pick
    (fun _ hk => (hpick hk).2) (by
      intro k hk j hj he
      by_contra hn
      exact Set.disjoint_left.mp (disjoint hn) (hpick hk).1 (he ▸ (hpick hj).1))
  have hcard := Finset.card_sdiff_add_card_eq_card hg
  change bad.card+good.card=t.card at hcard
  have hmu : volume (⋃ k∈good, cell k) = ENNReal.ofReal ((good.card:ℝ)*w) := by
    rw [measure_biUnion_finset (fun _ _ _ _ h => disjoint h) (fun _ _ => measurableSet_Ioo)]
    simp only [cell,Real.volume_Ioo,add_sub_cancel_left,Finset.sum_const,nsmul_eq_mul]
    rw [ENNReal.ofReal_mul (Nat.cast_nonneg _)]
    simp
  calc
    _  ≤  ENNReal.ofReal ((good.card:ℝ)*w) := ENNReal.ofReal_le_ofReal
      (mul_le_mul_of_nonneg_right (by exact_mod_cast (show t.card-Z.card ≤ good.card by omega)) hw.le)
    _ = _ := hmu.symm
    _  ≤  _ := measure_mono (by
      intro x hx
      obtain ⟨k,hk,hx⟩ := Set.mem_iUnion₂.mp hx
      exact ⟨(Finset.mem_filter.mp hk).2 x hx,hsub (hg hk) hx⟩)

/-- The full cells have width 2w. Each zero can cost only one half-cell of
width w, even if it lies at the common boundary of two cells. -/
theorem midpoint_positive_samples_measure (F : ℝ → ℝ) (hc : Continuous F)
    (a w : ℝ) (hw : 0<w) (m : ℕ) (s : Finset ℕ) (hs : s ⊆ Finset.range m)
    (Z : Finset ℝ) (hz : ∀ x ∈ Ioo a (a+(2*(m:ℝ))*w), F x=0 → x∈Z)
    (hp : ∀ k∈s, 0<F (a+(2*(k:ℝ)+1)*w)) :
    ENNReal.ofReal (((2*s.card-Z.card:ℕ):ℝ)*w)  ≤ 
      volume ({x : ℝ | 0<F x} ∩ Ioo a (a+(2*(m:ℝ))*w)) := by
  classical
  let pairs := s ×ˢ Finset.range 2
  let index (p : ℕ×ℕ) := 2*p.1+p.2
  let cells := pairs.image index
  have hc' : cells.card=2*s.card := by
    have inj : Set.InjOn index (pairs:Set (ℕ×ℕ)) := by
      rintro ⟨i,b⟩ hi ⟨j,c⟩ hj eq
      have hb := Finset.mem_range.mp (Finset.mem_product.mp hi).2
      have hd := Finset.mem_range.mp (Finset.mem_product.mp hj).2
      dsimp [index] at eq
      exact Prod.ext (by dsimp at *; omega) (by dsimp at *; omega)
    rw [Finset.card_image_of_injOn inj,Finset.card_product,Finset.card_range,Nat.mul_comm]
  have hh : cells ⊆ Finset.range (2*m) := by
    intro k hk
    obtain ⟨⟨i,b⟩,hi,rfl⟩ := Finset.mem_image.mp hk
    have h₁ := Finset.mem_range.mp (hs (Finset.mem_product.mp hi).1)
    have h₂ := Finset.mem_range.mp (Finset.mem_product.mp hi).2
    apply Finset.mem_range.mpr
    dsimp [index]; dsimp at h₁ h₂; omega
  have mark : ∀ k∈cells, 0<F (a+(k:ℝ)*w) ∨ 0<F (a+(k:ℝ)*w+w) := by
    intro k hk
    obtain ⟨⟨i,b⟩,hi,rfl⟩ := Finset.mem_image.mp hk
    have hpos := hp i (Finset.mem_product.mp hi).1
    have hb := Finset.mem_range.mp (Finset.mem_product.mp hi).2
    dsimp at hb
    have hb' : b=0 ∨ b=1 := by omega
    rcases hb' with rfl | rfl
    · right
      convert hpos using 2
      push_cast [index]
      ring
    · left
      simpa [index] using hpos
  have result := positive_endpoint_cells F hc a w hw (2*m) cells hh Z
    (by simpa only [Nat.cast_mul,Nat.cast_ofNat] using hz) mark
  simpa only [hc',Nat.cast_mul,Nat.cast_ofNat] using result

/-- The midpoint quadrature in additive form. It remains valid when the
function vanishes identically, in which case the sample set is empty. -/
theorem midpoint_count_le_measure_add (F : ℝ → ℝ) (hc : Continuous F)
    (a w : ℝ) (hw : 0<w) (m d : ℕ) (s : Finset ℕ) (hs : s ⊆ Finset.range m)
    (zeros : (∀ x, F x=0) ∨ ∃ Z : Finset ℝ, Z.card ≤ d ∧
      ∀ x ∈ Ioo a (a+2*(m:ℝ)*w), F x=0 → x∈Z)
    (hp : ∀ k∈s, 0<F (a+(2*(k:ℝ)+1)*w)) :
    (2*ENNReal.ofReal w)*(s.card:ℝ≥0∞)  ≤ 
      volume ({x : ℝ | 0<F x} ∩ Ioo a (a+2*(m:ℝ)*w)) + d*ENNReal.ofReal w := by
  classical
  rcases zeros with zero | ⟨Z,hd,hz⟩
  · have he : s=∅ := Finset.eq_empty_iff_forall_notMem.mpr (fun k hk => by
      have h := hp k hk; rw [zero] at h; exact h.false)
    simp [he]
  have hh := midpoint_positive_samples_measure F hc a w hw m s hs Z hz hp
  rw [ENNReal.ofReal_mul (Nat.cast_nonneg _),ENNReal.ofReal_natCast] at hh
  have hN : 2*s.card  ≤  (2*s.card-Z.card)+d := by omega
  calc
    _ = ((2*s.card:ℕ):ℝ≥0∞)*ENNReal.ofReal w := by push_cast; ring
    _  ≤  (((2*s.card-Z.card)+d:ℕ):ℝ≥0∞)*ENNReal.ofReal w :=
      mul_le_mul_of_nonneg_right (by exact_mod_cast hN) bot_le
    _ = ((2*s.card-Z.card:ℕ):ℝ≥0∞)*ENNReal.ofReal w + d*ENNReal.ofReal w := by
      rw [Nat.cast_add,add_mul]
    _  ≤  _ := add_le_add hh le_rfl

end EHP


noncomputable section
open MeasureTheory Set
open scoped ENNReal

namespace EHP

/-- At fixed height the cubic slice test in degree n = k+3 has
trigonometric degree at most 4n-6 in the source direction. -/
theorem cubicPhaseTest_trigDegree (k : ℕ) (α β f g h : ℝ) :
    TrigDegreeLE (4*k+6) (fun θ => cubicPhaseTest ((k:ℝ)+3) α β f g θ h) := by
  let y := fun θ : ℝ => Real.sin (((k:ℝ)+3)*θ+α)
  let x := fun θ : ℝ => Real.cos (((k:ℝ)+3)*θ+α)
  let j := fun θ : ℝ => Real.sin (((k:ℝ)+1)*θ+α)
  let r := fun θ : ℝ => Real.sin ((k:ℝ)*θ+(α+β))
  let s := fun θ : ℝ => Real.sin (2*θ)
  let c := fun θ : ℝ => Real.cos (2*θ)
  have hy : TrigDegreeLE (k+3) y := by simpa [y] using TrigDegreeLE.sin (k+3) α
  have hx : TrigDegreeLE (k+3) x := by simpa [x] using TrigDegreeLE.cos (k+3) α
  have hj : TrigDegreeLE (k+1) j := by simpa [j] using TrigDegreeLE.sin (k+1) α
  have hr : TrigDegreeLE k r := TrigDegreeLE.sin k (α+β)
  have hs : TrigDegreeLE 2 s := by simpa [s] using TrigDegreeLE.sin 2 0
  have hc : TrigDegreeLE 2 c := by simpa [c] using TrigDegreeLE.cos 2 0
  have A := ((hy.pow 2).mul (hr.pow 2)).const_mul (g^2)
  have B := (hy.mul (hj.pow 3)).const_mul (4/27*f^3)
  have C := ((hs.mul hy).mul hr).const_mul (2*h*f*g)
  have H := ((hs.pow 2).mono (show 2*2  ≤  4*k+6 by omega)).sub
    (((hj.pow 2).const_mul (4/3)).mono (show (k+1)*2  ≤  4*k+6 by omega))
  have D := H.const_mul (h^2*f^2)
  have E := (hx.mul hr).const_mul (4*h^3*g)
  have G := hc.const_mul (4*h^4*f)
  have total := ((((((A.mono (show (k+3)*2+k*2  ≤  4*k+6 by omega)).add (B.mono (by omega))).add
    (C.mono (by omega))).add D).add (E.mono (by omega))).add (G.mono (by omega))).sub
    ((TrigDegreeLE.const (4*h^6)).mono (Nat.zero_le _))
  simpa only [cubicPhaseTest,y,x,j,r,s,c,show (k:ℝ)+3-2=(k:ℝ)+1 by ring,
    add_sub_cancel_right,add_assoc,mul_assoc] using total

/-- Positive samples on a uniform angular grid give a lower bound on the
positive angular measure. All phases, magnitudes and heights are allowed. -/
theorem cubic_sampled_angle_lower (k : ℕ) (α β f g h a w : ℝ) (hw : 0<w)
    (m : ℕ) (ha : -Real.pi  ≤  a) (hb : a+(m:ℝ)*w  ≤  Real.pi)
    (s : Finset ℕ) (hs : s ⊆ Finset.range m)
    (hp : ∀ i∈s, 0<cubicPhaseTest ((k:ℝ)+3) α β f g (a+(i:ℝ)*w) h) :
    ENNReal.ofReal (((s.card-2*(4*k+6):ℕ):ℝ)*w)  ≤ 
      volume ({θ : ℝ | 0<cubicPhaseTest ((k:ℝ)+3) α β f g θ h} ∩ Ioc a (a+(m:ℝ)*w)) :=
  (cubicPhaseTest_trigDegree k α β f g h).sampled_positive_measure
    (by unfold cubicPhaseTest; fun_prop) a w hw m ha hb s hs hp

end EHP

noncomputable section
open Polynomial MeasureTheory Set
open scoped ENNReal

namespace EHP

private theorem sextic_root_cover (a b c d e : ℝ) :
    (∀ h, sexticDeficit a b c d e h=0) ∨ ∃ Z : Finset ℝ, Z.card ≤ 6 ∧
      ∀ h, sexticDeficit a b c d e h=0 → h∈Z := by
  classical
  let P : ℝ[X] := C a+C b*X+C c*X^2+C d*X^3+C e*X^4-C 4*X^6
  have hd : P.natDegree ≤ 6 := by dsimp [P]; compute_degree
  have ev (h : ℝ) : P.eval h=sexticDeficit a b c d e h := by simp [P,sexticDeficit]
  by_cases hz : P=0
  · exact Or.inl (fun h => by rw [←ev,hz,eval_zero])
  right
  exact ⟨P.roots.toFinset,P.roots.toFinset_card_le.trans ((card_roots' P).trans hd),
    fun h he => Multiset.mem_toFinset.mpr ((mem_roots hz).mpr ((ev h).trans he))⟩

private theorem angular_indicator (F : ℝ → ℝ) (hc : Continuous F) (J : Set ℝ) :
    (∫⁻ t in J, if 0<F t then (1:ℝ≥0∞) else 0) = volume ({t : ℝ | 0<F t} ∩ J) := by
  let A := {t : ℝ | 0<F t}
  have hm : MeasurableSet A := (isOpen_lt continuous_const hc).measurableSet
  change (∫⁻ t, A.indicator 1 t ∂volume.restrict J) = _
  rw [lintegral_indicator_one hm,Measure.restrict_apply hm]

/-- Over the prescribed angle interval, the loss is at most 2(4n-6)
half-widths. In particular, for n=5 this is 14 full angular mesh widths. -/
theorem cubic_midpoint_angle_count (k : ℕ) (α β f g h a u : ℝ) (hu : 0<u)
    (m : ℕ) (ha : -Real.pi ≤ a) (hb : a+2*(m:ℝ)*u ≤ Real.pi)
    (s : Finset ℕ) (hs : s ⊆ Finset.range m)
    (hp : ∀ i∈s, 0<cubicPhaseTest ((k:ℝ)+3) α β f g (a+(2*(i:ℝ)+1)*u) h) :
    (2*ENNReal.ofReal u)*(s.card:ℝ≥0∞)  ≤ 
      (∫⁻ θ in Icc a (a+2*(m:ℝ)*u),
        if 0<cubicPhaseTest ((k:ℝ)+3) α β f g θ h then (1:ℝ≥0∞) else 0) +
      (2*(4*k+6):ℕ)*ENNReal.ofReal u := by
  let F := fun θ => cubicPhaseTest ((k:ℝ)+3) α β f g θ h
  have hc : Continuous F := by unfold F cubicPhaseTest; fun_prop
  have hroot := (cubicPhaseTest_trigDegree k α β f g h).zero_or_root_cover
  have low := midpoint_count_le_measure_add F hc a u hu m (2*(4*k+6)) s hs (by
    rcases hroot with all | ⟨Z,hd,hZ⟩
    · exact Or.inl all
    · exact Or.inr ⟨Z,hd,fun t ht => hZ t ⟨ha.trans_lt ht.1,ht.2.le.trans hb⟩⟩) hp
  rw [angular_indicator F hc]
  exact low.trans (add_le_add (measure_mono (inter_subset_inter_right _ Ioo_subset_Icc_self)) le_rfl)

/-- At a fixed source angle the loss is at most three full height mesh
widths. The estimate includes multiple roots and arbitrary coefficients. -/
theorem cubic_midpoint_height_count (n α β f g θ a v : ℝ) (hv : 0<v)
    (l : ℕ) (s : Finset ℕ) (hs : s ⊆ Finset.range l)
    (hp : ∀ j∈s, 0<cubicPhaseTest n α β f g θ (a+(2*(j:ℝ)+1)*v)) :
    (2*ENNReal.ofReal v)*(s.card:ℝ≥0∞)  ≤ 
      (∫⁻ h : ℝ, if 0<cubicPhaseTest n α β f g θ h then (1:ℝ≥0∞) else 0) +
      6*ENNReal.ofReal v := by
  let F := cubicPhaseTest n α β f g θ
  have hc : Continuous F := by unfold F cubicPhaseTest; fun_prop
  have low := midpoint_count_le_measure_add F hc a v hv l 6 s hs (by
    unfold F
    rw [cubicPhaseTest_as_sextic]
    rcases sextic_root_cover _ _ _ _ _ with all | ⟨Z,hd,hZ⟩
    · exact Or.inl all
    · exact Or.inr ⟨Z,hd,fun t _ => hZ t⟩) hp
  have eq := angular_indicator F hc univ
  rw [Measure.restrict_univ,inter_univ] at eq
  rw [eq]
  exact low.trans (add_le_add (measure_mono inter_subset_left) (by norm_num))

end EHP

noncomputable section
open MeasureTheory Set
open scoped ENNReal

namespace EHP

/-- A certified set of positive midpoints in an m by l rectangle gives a
lower bound on the actual quintic phase area. The cell dimensions are 2u
and 2v. Every height row costs at most 14 cells and every angular column
at most three, independently of all four polynomial parameters. -/
theorem quintic_rectangle_midpoint_lower (α β f g b a u v : ℝ) (hu : 0<u) (hv : 0<v)
    (m l : ℕ) (hb : -Real.pi  ≤  b) (hend : b+2*(m:ℝ)*u  ≤  Real.pi) (s : ℕ → Finset ℕ)
    (hs : ∀ j<l, s j ⊆ Finset.range m)
    (mark : ∀ j<l, ∀ i∈s j, 0<cubicPhaseTest 5 α β f g
      (b+(2*(i:ℝ)+1)*u) (a+(2*(j:ℝ)+1)*v)) :
    ENNReal.ofReal ((4*u*v)*(((∑ j ∈ Finset.range l, (s j).card)-(14*l+3*m):ℕ):ℝ))  ≤ 
      ∫⁻ θ in Icc b (b+2*(m:ℝ)*u), ∫⁻ t : ℝ,
        if 0<cubicPhaseTest 5 α β f g θ t then (1:ℝ≥0∞) else 0 := by
  classical
  let I := Icc b (b+2*(m:ℝ)*u)
  let h (j : ℕ) := a+(2*(j:ℝ)+1)*v
  let B (j : ℕ) (θ : ℝ) : ℝ≥0∞ := if 0<cubicPhaseTest 5 α β f g θ (h j) then 1 else 0
  let W (θ : ℝ) := ∫⁻ t : ℝ, if 0<cubicPhaseTest 5 α β f g θ t then (1:ℝ≥0∞) else 0
  let A := ∫⁻ θ in I, W θ
  let U := ENNReal.ofReal u
  let V := ENNReal.ofReal v
  let N := ∑ j ∈ Finset.range l, (s j).card
  let K := 14*l+3*m
  have bmeas (j : ℕ) : Measurable (B j) := by
    have hc : Continuous (fun θ => cubicPhaseTest 5 α β f g θ (h j)) := by unfold cubicPhaseTest; fun_prop
    exact Measurable.ite (isOpen_lt continuous_const hc).measurableSet measurable_const measurable_const
  have row (j : ℕ) (hj : j∈Finset.range l) :
      (2*U)*((s j).card:ℝ≥0∞)  ≤  (∫⁻ θ in I, B j θ)+28*U := by
    have hj' := Finset.mem_range.mp hj
    have hbound := cubic_midpoint_angle_count 2 α β f g (h j) b u hu m hb hend (s j) (hs j hj')
      (by simpa only [Nat.cast_ofNat,show (2:ℝ)+3=5 by norm_num,zero_add,h] using mark j hj')
    simpa only [U,I,B,Nat.cast_ofNat,
      show 2*(4*2+6)=28 by decide,show (2:ℝ)+3=5 by norm_num] using hbound
  have column (θ : ℝ) : (2*V)*(∑ j ∈ Finset.range l, B j θ)  ≤  W θ + 6*V := by
    let t := (Finset.range l).filter (fun j => 0<cubicPhaseTest 5 α β f g θ (h j))
    have step := cubic_midpoint_height_count 5 α β f g θ a v hv l t (Finset.filter_subset ..)
      (fun _ hj => (Finset.mem_filter.mp hj).2)
    simpa only [t,B,Finset.sum_boole,h,W,V] using step
  have int_bound : (2*V)*(∑ j ∈ Finset.range l, ∫⁻ θ in I, B j θ)  ≤ 
      A+(6*V)*ENNReal.ofReal (2*(m:ℝ)*u) := by
    calc
      _ = ∫⁻ θ in I, (2*V)*(∑ j ∈ Finset.range l, B j θ) := by
        rw [lintegral_const_mul' _ _ (by dsimp [V]; finiteness),
          lintegral_finsetSum _ (fun j _ => bmeas j)]
      _  ≤  ∫⁻ θ in I, W θ + 6*V := lintegral_mono column
      _ = _ := by
        rw [lintegral_add_right _ measurable_const,lintegral_const,Measure.restrict_apply_univ,
          show volume I=ENNReal.ofReal (2*(m:ℝ)*u) by simp [I,Real.volume_Icc]]
  have span' : ENNReal.ofReal (2*(m:ℝ)*u)=2*(m:ℝ≥0∞)*U := by
    rw [ENNReal.ofReal_mul (by positivity),ENNReal.ofReal_mul (by norm_num)]
    norm_num [U]
  have weighted : (4*U*V)*(N:ℝ≥0∞)  ≤  A+(4*U*V)*(K:ℝ≥0∞) := by
    calc
      _ = (2*V)*(∑ j ∈ Finset.range l, (2*U)*((s j).card:ℝ≥0∞)) := by
        rw [←Finset.mul_sum,←Nat.cast_sum]
        dsimp only [N]; ring
      _  ≤  (2*V)*(∑ j ∈ Finset.range l, ((∫⁻ θ in I, B j θ)+28*U)) :=
        mul_le_mul_of_nonneg_left (Finset.sum_le_sum row) bot_le
      _ = (2*V)*(∑ j ∈ Finset.range l, ∫⁻ θ in I, B j θ)+(2*V)*(l*(28*U)) := by
        simp only [Finset.sum_add_distrib,Finset.sum_const,Finset.card_range,nsmul_eq_mul,mul_add]
      _  ≤  (A+(6*V)*ENNReal.ofReal (2*(m:ℝ)*u))+(2*V)*(l*(28*U)) :=
        add_le_add int_bound le_rfl
      _ = _ := by rw [span']; dsimp only [K]; push_cast; ring
  have hcell : ENNReal.ofReal (4*u*v)=4*U*V := by
    rw [ENNReal.ofReal_mul (by positivity), ENNReal.ofReal_mul (by norm_num)]
    norm_num [U,V]
  rw [ENNReal.ofReal_mul (by positivity),hcell,ENNReal.ofReal_natCast]
  change (4*U*V)*((N-K:ℕ):ℝ≥0∞)  ≤  _
  by_cases hk : K  ≤  N
  · apply ENNReal.le_of_add_le_add_right (show (4*U*V)*(K:ℝ≥0∞) ≠ ⊤ by dsimp [U,V]; finiteness)
    rw [←mul_add,←Nat.cast_add,Nat.sub_add_cancel hk]
    exact weighted
  · simp [Nat.sub_eq_zero_of_le (le_of_not_ge hk)]

/-- On the interval of directions used to define the phase area. -/
theorem quintic_area_midpoint_lower (α β f g a u v : ℝ) (hu : 0<u) (hv : 0<v)
    (m l : ℕ) (span : 2*(m:ℝ)*u=Real.pi) (s : ℕ → Finset ℕ)
    (hs : ∀ j<l, s j ⊆ Finset.range m)
    (mark : ∀ j<l, ∀ i∈s j, 0<cubicPhaseTest 5 α β f g
      ((2*(i:ℝ)+1)*u) (a+(2*(j:ℝ)+1)*v)) :
    ENNReal.ofReal ((4*u*v)*(((∑ j ∈ Finset.range l, (s j).card)-(14*l+3*m):ℕ):ℝ))  ≤ 
      quinticPhaseArea α β f g := by
  simpa only [quinticPhaseArea,zero_add,span] using
    quintic_rectangle_midpoint_lower α β f g 0 a u v hu hv m l
      (by linarith only [Real.pi_pos]) (by rw [zero_add,span]) s hs (by simpa only [zero_add] using mark)

end EHP

noncomputable section
open MeasureTheory Set
open scoped ENNReal

namespace EHP

theorem quintic_test_angle_add_pi (α β f g θ h : ℝ) :
    cubicPhaseTest 5 α β f g (θ+Real.pi) h = cubicPhaseTest 5 α β f g θ (-h) := by
  unfold cubicPhaseTest
  norm_num only [show (5:ℝ)-3=2 by norm_num,show (5:ℝ)-2=3 by norm_num]
  rw [show 5*(θ+Real.pi)+α=(5*θ+α)+(5:ℕ)*Real.pi by push_cast; ring,
    show 2*(θ+Real.pi)+α+β=(2*θ+α+β)+2*Real.pi by ring,
    show 3*(θ+Real.pi)+α=(3*θ+α)+(3:ℕ)*Real.pi by push_cast; ring,
    show 2*(θ+Real.pi)=2*θ+2*Real.pi by ring]
  simp only [Real.sin_add_two_pi,Real.cos_add_two_pi,Real.sin_add_nat_mul_pi,Real.cos_add_nat_mul_pi]
  ring

theorem quintic_area_full_turn (α β f g : ℝ) :
    (∫⁻ θ in Icc (-Real.pi) Real.pi, ∫⁻ h : ℝ,
      if 0<cubicPhaseTest 5 α β f g θ h then (1:ℝ≥0∞) else 0) =
      2*quinticPhaseArea α β f g := by
  let W (θ : ℝ) := ∫⁻ h : ℝ, if 0<cubicPhaseTest 5 α β f g θ h then (1:ℝ≥0∞) else 0
  have periodic (θ : ℝ) : W (θ+Real.pi)=W θ := by
    dsimp only [W]
    simp_rw [quintic_test_angle_add_pi]
    exact lintegral_neg_eq_self (μ:=volume)
      (fun h : ℝ => if 0<cubicPhaseTest 5 α β f g θ h then (1:ℝ≥0∞) else 0)
  have negHalf : (∫⁻ θ in Icc (-Real.pi) 0, W θ) = ∫⁻ θ in Icc (0:ℝ) Real.pi, W θ := by
    simpa only [neg_add_cancel,zero_add,periodic] using lintegral_Icc_translate W (-Real.pi) 0 Real.pi
  have split : (∫⁻ θ in Ioc (-Real.pi) Real.pi, W θ) =
      (∫⁻ θ in Ioc (-Real.pi) 0, W θ) + ∫⁻ θ in Ioc (0:ℝ) Real.pi, W θ := by
    rw [←Ioc_union_Ioc_eq_Ioc (neg_nonpos.mpr Real.pi_pos.le) Real.pi_pos.le,
      lintegral_union measurableSet_Ioc (Ioc_disjoint_Ioc_of_le le_rfl)]
  simp only [Measure.restrict_congr_set Ioc_ae_eq_Icc] at split
  change (∫⁻ θ in Icc (-Real.pi) Real.pi, W θ) = 2*(∫⁻ θ in Icc (0:ℝ) Real.pi, W θ)
  rw [split,negHalf,two_mul]

/-- Reflect a verified height row when the source angle is reversed.
Applying the zero count on one complete turn halves the angular loss:
the entire m by l midpoint grid costs at most 7l+3m cells. -/
theorem quintic_area_symmetric_midpoint_lower (α β f g u v : ℝ) (hu : 0<u) (hv : 0<v)
    (m l : ℕ) (span : 2*(m:ℝ)*u=Real.pi) (s : ℕ → Finset ℕ)
    (hs : ∀ j<l, s j ⊆ Finset.range m)
    (mark : ∀ j<l, ∀ i∈s j, 0<cubicPhaseTest 5 α β f g
      ((2*(i:ℝ)+1)*u) ((2*(j:ℝ)+1-(l:ℝ))*v)) :
    ENNReal.ofReal ((4*u*v)*(((∑ j ∈ Finset.range l, (s j).card)-(7*l+3*m):ℕ):ℝ))  ≤ 
      quinticPhaseArea α β f g := by
  classical
  let pair (j : ℕ) := s (l-1-j) ∪ (s j).image (fun i => i+m)
  have hrev {j : ℕ} (hj : j<l) : l-1-j < l := by omega
  have hpair (j : ℕ) (hj : j<l) : pair j ⊆ Finset.range (2*m) := by
    intro i hi
    rcases Finset.mem_union.mp hi with h | h
    · have h₁ := Finset.mem_range.mp (hs _ (hrev hj) h)
      exact Finset.mem_range.mpr (by omega)
    · obtain ⟨k,hk,rfl⟩ := Finset.mem_image.mp h
      have h₁ := Finset.mem_range.mp (hs _ hj hk)
      exact Finset.mem_range.mpr (by omega)
  have hcount (j : ℕ) (hj : j<l) : (pair j).card=(s (l-1-j)).card+(s j).card := by
    have dj : Disjoint (s (l-1-j)) ((s j).image (fun i => i+m)) := by
      apply Finset.disjoint_left.mpr
      intro i hi hj'
      obtain ⟨k,_,rfl⟩ := Finset.mem_image.mp hj'
      have hh := Finset.mem_range.mp (hs _ (hrev hj) hi)
      omega
    unfold pair
    rw [Finset.card_union_of_disjoint dj,Finset.card_image_of_injective _ (fun _ _ h => Nat.add_right_cancel h)]
  have ht : -Real.pi+2*((2*m:ℕ):ℝ)*u=Real.pi := by push_cast; linarith only [span]
  have hmark (j : ℕ) (hj : j<l) (i : ℕ) (hi : i∈pair j) :
      0<cubicPhaseTest 5 α β f g (-Real.pi+(2*(i:ℝ)+1)*u) (-(l:ℝ)*v+(2*(j:ℝ)+1)*v) := by
    rcases Finset.mem_union.mp hi with h | h
    · have hr : ((l-1-j:ℕ):ℝ)+(j:ℝ)+1=(l:ℝ) := by exact_mod_cast (show l-1-j+j+1=l by omega)
      have e : (2*((l-1-j:ℕ):ℝ)+1-(l:ℝ))*v = -(-(l:ℝ)*v+(2*(j:ℝ)+1)*v) := by
        linarith only [congrArg (fun t : ℝ => t*v) hr]
      have flip := quintic_test_angle_add_pi α β f g (-Real.pi+(2*(i:ℝ)+1)*u)
        ((2*((l-1-j:ℕ):ℝ)+1-(l:ℝ))*v)
      rw [show -Real.pi+(2*(i:ℝ)+1)*u+Real.pi=(2*(i:ℝ)+1)*u by ring,e,neg_neg] at flip
      rw [←flip,←e]
      exact mark _ (hrev hj) _ h
    · obtain ⟨k,hk,rfl⟩ := Finset.mem_image.mp h
      rw [show -Real.pi+(2*((k+m:ℕ):ℝ)+1)*u=(2*(k:ℝ)+1)*u by push_cast; linarith only [span],
        show -(l:ℝ)*v+(2*(j:ℝ)+1)*v=(2*(j:ℝ)+1-(l:ℝ))*v by ring]
      exact mark _ hj _ hk
  let N := ∑ j ∈ Finset.range l, (s j).card
  have htotal : (∑ j ∈ Finset.range l, (pair j).card) = 2*N := by
    rw [Finset.sum_congr rfl (fun j hj => hcount j (Finset.mem_range.mp hj)),
      Finset.sum_add_distrib,Finset.sum_range_reflect (fun j => (s j).card)]
    exact (two_mul N).symm
  have full := quintic_rectangle_midpoint_lower α β f g (-Real.pi) (-(l:ℝ)*v) u v hu hv (2*m) l
    le_rfl ht.le pair hpair hmark
  rw [ht,quintic_area_full_turn,htotal,
    show 2*N-(14*l+3*(2*m))=2*(N-(7*l+3*m)) by omega] at full
  let S := (4*u*v)*((N-(7*l+3*m):ℕ):ℝ)
  have hi : ENNReal.ofReal (2*S)  ≤  2*quinticPhaseArea α β f g := by
    convert full using 2
    dsimp only [S]
    push_cast
    ring
  rw [ENNReal.ofReal_mul (by norm_num : (0:ℝ) ≤ 2),ENNReal.ofReal_ofNat] at hi
  have half := mul_le_mul_of_nonneg_left hi (bot_le : (0:ℝ≥0∞) ≤ 2⁻¹)
  simpa only [← mul_assoc,ENNReal.inv_mul_cancel (by norm_num : (2:ℝ≥0∞) ≠ 0)
    (by norm_num : (2:ℝ≥0∞) ≠ ⊤),one_mul,S,N] using half

end EHP

open Set MeasureTheory EHP Finset
open scoped ENNReal

theorem OMA.solution : OMA.R_Erdos114_erdos_114_R1_H2_R1_H4_R2_H3_R1_H2_R1_H3_R1_H3_R1_H2_R1.H2 := by
  intro α β f s ⟨hs,hmark,hcount⟩
  have marks : ∀ j<448, ∀ i∈ s j, 0 < cubicPhaseTest 5 α β f 1
      ((2*(i:ℝ)+1)*(Real.pi/512)) ((2*(j:ℝ)+1-(448:ℝ))*(1/256)) := by
    intro j hj i hi
    have h := hmark j hj i hi
    norm_num [cubicPhaseTest] at h ⊢
    exact h
  have low := quintic_area_symmetric_midpoint_lower α β f 1 (Real.pi/512) (1/256)
     (by positivity) (by norm_num) 256 448 (by push_cast; ring) s hs marks
  have hc : (22088:ℝ) ≤ ((∑ j ∈ Finset.range 448,(s j).card)-(7*448+3*256):ℕ) := by
    exact_mod_cast (show 22088 ≤ (∑ j ∈ Finset.range 448,(s j).card)-(7*448+3*256) by omega)
  refine ?_ 
  have hnum : ENNReal.ofReal (36/17) < ENNReal.ofReal ((4*(Real.pi/512)*(1/256))*(22088:ℝ)) := by
    apply (ENNReal.ofReal_lt_ofReal_iff_of_nonneg (by norm_num)).mpr
    linarith only [Real.pi_gt_d6]
  have hmul : ENNReal.ofReal ((4*(Real.pi/512)*(1/256))*(22088:ℝ)) ≤
      ENNReal.ofReal ((4*(Real.pi/512)*(1/256))*((↑((∑ j ∈ Finset.range 448,(s j).card)-(7*448+3*256):ℕ)):ℝ)) := by
    apply ENNReal.ofReal_le_ofReal
    gcongr
  have hh := (hnum.trans_le hmul).trans_le low
  norm_num [quinticPhaseArea,cubicPhaseTest] at hh ⊢
  exact hh
