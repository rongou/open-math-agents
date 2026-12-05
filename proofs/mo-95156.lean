import OMAStatements.S_mo_95156
import Mathlib

open Filter
open scoped Topology NNReal

namespace OMA.S_mo_95156

theorem fp (a b : ℝ≥0) (hab : a * b < 1) (F G : ℂ → ℂ) (hF : LipschitzWith a F)
    (hG : LipschitzWith b G) : ∃ x : ℂ, F (G x) = x ∧ ∀ y, F (G y) = y → y = x := by
  have hc : ContractingWith (a * b) (F ∘ G) := ⟨hab, hF.comp hG⟩
  exact ⟨ContractingWith.fixedPoint (F ∘ G) hc, hc.fixedPoint_isFixedPt,
    fun y hy => hc.fixedPoint_unique hy⟩

theorem conv_aux (a b : ℝ≥0) (hab : a * b < 1) (f g : ℕ → ℂ → ℂ) (F G : ℂ → ℂ)
    (hF : LipschitzWith a F) (hG : LipschitzWith b G)
    (hfF : TendstoUniformly f F atTop) (hgG : TendstoUniformly g G atTop)
    (x : ℂ) (hx : F (G x) = x) (xn : ℕ → ℂ) (hxn : ∀ n, f n (g n (xn n)) = xn n) :
    Tendsto xn atTop (𝓝 x) := by
  have hab' : (a : ℝ) * b < 1 := by exact_mod_cast hab
  have ha0 : (0 : ℝ) ≤ a := a.coe_nonneg
  have h1 : 0 < 1 - (a : ℝ) * b := by linarith
  have h1a : (0 : ℝ) < 1 + a := by linarith
  rw [Metric.tendsto_atTop]
  intro ε hε
  have hδ0 : 0 < ε * (1 - (a : ℝ) * b) / (1 + a) := div_pos (mul_pos hε h1) h1a
  have hδe : ε * (1 - (a : ℝ) * b) / (1 + a) * (1 + a) = ε * (1 - a * b) :=
    div_mul_cancel₀ _ h1a.ne'
  generalize ε * (1 - (a : ℝ) * b) / (1 + a) = δ at hδ0 hδe
  rw [Metric.tendstoUniformly_iff] at hfF hgG
  obtain ⟨N, hN⟩ := Filter.eventually_atTop.mp ((hfF δ hδ0).and (hgG δ hδ0))
  refine ⟨N, fun n hn => ?_⟩
  obtain ⟨h1n, h2n⟩ := hN n hn
  have e1 := h1n (g n (xn n))
  have e2 := h2n (xn n)
  have e3 := hF.dist_le_mul (g n (xn n)) (G (xn n))
  have e4 := hF.dist_le_mul (G (xn n)) (G x)
  have e5 := hG.dist_le_mul (xn n) x
  have e6 : dist (xn n) x ≤ dist (f n (g n (xn n))) (F (g n (xn n))) +
      dist (F (g n (xn n))) (F (G (xn n))) + dist (F (G (xn n))) (F (G x)) := by
    calc dist (xn n) x = dist (f n (g n (xn n))) (F (G x)) := by rw [hxn n, hx]
      _ ≤ _ := dist_triangle4 _ _ _ _
  rw [dist_comm] at e1
  rw [dist_comm] at e2
  have e7 : (a : ℝ) * dist (G (xn n)) (G x) ≤ a * (b * dist (xn n) x) :=
    mul_le_mul_of_nonneg_left e5 ha0
  have e8 : (a : ℝ) * dist (g n (xn n)) (G (xn n)) ≤ a * δ :=
    mul_le_mul_of_nonneg_left e2.le ha0
  have e9 : (1 - (a : ℝ) * b) * dist (xn n) x < (1 - a * b) * ε := by nlinarith
  exact lt_of_mul_lt_mul_left e9 h1.le

theorem conv_aux2 (g : ℕ → ℂ → ℂ) (G : ℂ → ℂ) (b : ℝ≥0) (hG : LipschitzWith b G)
    (hgG : TendstoUniformly g G atTop) (x : ℂ) (xn : ℕ → ℂ) (hx : Tendsto xn atTop (𝓝 x)) :
    Tendsto (fun n => g n (xn n)) atTop (𝓝 (G x)) := by
  have hc : Tendsto (fun n => G (xn n)) atTop (𝓝 (G x)) := (hG.continuous.tendsto x).comp hx
  rw [Metric.tendsto_atTop] at hc ⊢
  rw [Metric.tendstoUniformly_iff] at hgG
  intro ε hε
  obtain ⟨N1, hN1⟩ := hc (ε / 2) (by positivity)
  obtain ⟨N2, hN2⟩ := Filter.eventually_atTop.mp (hgG (ε / 2) (by positivity))
  refine ⟨max N1 N2, fun n hn => ?_⟩
  have e1 := hN1 n (le_trans (le_max_left _ _) hn)
  have e2 := hN2 n (le_trans (le_max_right _ _) hn) (xn n)
  rw [dist_comm] at e2
  calc dist (g n (xn n)) (G x)
      ≤ dist (g n (xn n)) (G (xn n)) + dist (G (xn n)) (G x) := dist_triangle _ _ _
    _ < ε := by linarith

end OMA.S_mo_95156

theorem OMA.solution : type_of% @OMA.S_mo_95156.main := by
  intro P Q f g F G a b hab hf hF hg hG hfF hgG hP hQ
  obtain ⟨x, hx, hxu⟩ := OMA.S_mo_95156.fp a b hab F G hF hG
  choose xn hxn hxnu using fun n => OMA.S_mo_95156.fp a b hab (f n) (g n) (hf n) (hg n)
  have hconv := OMA.S_mo_95156.conv_aux a b hab f g F G hF hG hfF hgG x hx xn hxn
  refine ⟨(x, G x), fun n => (xn n, g n (xn n)), ?_, ?_, ?_⟩
  · intro v
    constructor
    · rintro ⟨h1, h2⟩
      have h3 : v.1 = x := hxu v.1 (by rw [← h2]; exact h1.symm)
      refine Prod.ext h3 ?_
      show v.2 = G x
      rw [h2, h3]
    · rintro rfl
      exact ⟨hx.symm, rfl⟩
  · intro n v
    rw [hP, hQ]
    constructor
    · rintro ⟨h1, h2⟩
      have h3 : v.1 = xn n := hxnu n v.1 (by rw [← h2]; exact h1.symm)
      refine Prod.ext h3 ?_
      show v.2 = g n (xn n)
      rw [h2, h3]
    · rintro rfl
      exact ⟨(hxn n).symm, rfl⟩
  · exact hconv.prodMk_nhds (OMA.S_mo_95156.conv_aux2 g G b hG hgG x xn hconv)
