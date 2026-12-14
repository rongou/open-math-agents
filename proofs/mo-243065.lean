import OMAStatements.S_mo_243065

open OMA.S_mo_243065

namespace OMA.P_mo_243065

def wsum {n : ℕ} (w : Word n) : ℕ := (w.map (fun i => i.val)).sum

lemma comm_sum {n : ℕ} {x y : Word n} (h : Comm x y) : wsum x = wsum y := by
  obtain ⟨l, r, i, j, _, rfl, rfl⟩ := h
  simp [wsum]
  omega

lemma triple_sum {n : ℕ} {x y : Word n} (h : Triple x y) : wsum y = wsum x + 1 := by
  obtain ⟨l, r, i, j, hj, rfl, rfl⟩ := h
  simp [wsum, hj]
  omega

lemma eqv_sum {n : ℕ} {x y : Word n} (h : Relation.EqvGen Comm x y) : wsum x = wsum y := by
  induction h with
  | rel _ _ h => exact comm_sum h
  | refl => rfl
  | symm _ _ _ ih => exact ih.symm
  | trans _ _ _ _ _ ih1 ih2 => exact ih1.trans ih2

def sg {n : ℕ} (w : Word n) : ℝ := (-1 : ℝ) ^ (wsum w)

def sig {n : ℕ} (b : Word n) : V b → ℝ :=
  Quotient.lift (s := commSetoid b) (fun x : H b => sg x.val)
    (fun x y h => by
      have h' : Relation.EqvGen Comm x.val y.val := h
      simp only [sg, eqv_sum h'])

lemma sig_abs {n : ℕ} {b : Word n} (v : V b) : |sig b v| = 1 := by
  induction v using Quotient.inductionOn with
  | h x => simp [sig, sg, abs_pow]

lemma sig_edge {n : ℕ} {b : Word n} {u v : V b} (h : Edge u v) : sig b v = - sig b u := by
  obtain ⟨x, y, rfl, rfl, h⟩ := h
  simp only [sig, Quotient.lift_mk, sg]
  rcases h with h | h
  · rw [triple_sum h, pow_succ]; ring
  · rw [triple_sum h, pow_succ]; ring

lemma key {n : ℕ} {b : Word n} [Fintype (V b)] (P : V b → V b → ℝ)
    (hrow : ∀ u, ∑ v, P u v = 1) (hE : ∀ u v, ¬ Edge u v → P u v = 0)
    (μ : V b → ℝ) :
    ∑ v, sig b v * (∑ u, μ u * P u v) = - ∑ u, sig b u * μ u := by
  have h1 : ∀ u v, sig b v * P u v = - sig b u * P u v := by
    intro u v
    by_cases he : Edge u v
    · rw [sig_edge he]
    · rw [hE u v he]; ring
  calc ∑ v, sig b v * (∑ u, μ u * P u v)
      = ∑ v, ∑ u, μ u * (sig b v * P u v) := by
        refine Finset.sum_congr rfl (fun v _ => ?_)
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl (fun u _ => ?_)
        ring
    _ = ∑ u, ∑ v, μ u * (sig b v * P u v) := by rw [Finset.sum_comm]
    _ = ∑ u, μ u * (- sig b u * ∑ v, P u v) := by
        refine Finset.sum_congr rfl (fun u _ => ?_)
        simp_rw [h1, Finset.mul_sum]
    _ = - ∑ u, sig b u * μ u := by
        rw [← Finset.sum_neg_distrib]
        refine Finset.sum_congr rfl (fun u _ => ?_)
        rw [hrow u]; ring

end OMA.P_mo_243065

open OMA.P_mo_243065 in
theorem OMA.solution : type_of% @OMA.S_mo_243065.main := by
  intro n b _ _ P π hP hrow hE hπ0 hπ1 hstat a t evolve start
  have hk : ∀ μ : V b → ℝ, ∑ v, sig b v * evolve μ v = - ∑ u, sig b u * μ u :=
    fun μ => key P hrow hE μ
  have hπ : ∑ v, sig b v * π v = 0 := by
    have h := hk π
    have e : ∀ v, evolve π v = π v := fun v => hstat v
    simp only [e] at h
    linarith
  have hit : ∀ k : ℕ, ∑ v, sig b v * (evolve^[k]) start v = (-1 : ℝ) ^ k * sig b a := by
    intro k
    induction k with
    | zero =>
      simp [start, Finset.sum_ite_eq']
    | succ k ih =>
      rw [Function.iterate_succ_apply', hk, ih, pow_succ]; ring
  have hsum : ∑ v, sig b v * ((evolve^[t]) start v - π v) = (-1 : ℝ) ^ t * sig b a := by
    simp only [mul_sub, Finset.sum_sub_distrib, hit, hπ, sub_zero]
  have habs : |∑ v, sig b v * ((evolve^[t]) start v - π v)| = 1 := by
    rw [hsum, abs_mul, sig_abs, abs_pow]; simp
  have hle : |∑ v, sig b v * ((evolve^[t]) start v - π v)|
      ≤ ∑ v, |(evolve^[t]) start v - π v| := by
    refine (Finset.abs_sum_le_sum_abs _ _).trans (le_of_eq ?_)
    refine Finset.sum_congr rfl (fun v _ => ?_)
    rw [abs_mul, sig_abs, one_mul]
  linarith
