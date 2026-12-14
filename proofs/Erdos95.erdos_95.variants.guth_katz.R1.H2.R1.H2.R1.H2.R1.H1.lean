import OMAReductions.R_Erdos95_erdos_95_variants_guth_katz_R1_H2_R1_H2_R1_H2_R1

/-!
Quadric case, with `C = 1`. Write `f x = c + Σ bᵢxᵢ + Σ Aᵢⱼxᵢxⱼ` (total degree at most two).
If three distinct lines of the zero set pass through `p`, then either their directions are
coplanar and the zero set contains their plane, or the linear part of `f` at `p` vanishes, so
`f (p + v) = Q v` for the quadratic part `Q`. For two such points `p ≠ q`, `Q` is invariant under
`w = q - p`, and the zero set contains the plane through `p` spanned by `w` and a line direction
at `p` not parallel to `w`. Planes are excluded, so at most one point is rich. Irreducibility is
not needed.
-/

namespace OMA.P_E95GKH1F1h

abbrev V := Fin 3 → ℝ

def cx (u v : V) : ℝ := u 1 * v 2 - u 2 * v 1
def cy (u v : V) : ℝ := u 2 * v 0 - u 0 * v 2
def cz (u v : V) : ℝ := u 0 * v 1 - u 1 * v 0
def cr (u v : V) : V := ![cx u v, cy u v, cz u v]
def det3 (u v y : V) : ℝ := cx u v * y 0 + cy u v * y 1 + cz u v * y 2
def dot (u v : V) : ℝ := u 0 * v 0 + u 1 * v 1 + u 2 * v 2
def Nn (u v : V) : ℝ := cx u v ^ 2 + cy u v ^ 2 + cz u v ^ 2

lemma cr0 (u v : V) : cr u v 0 = cx u v := rfl
lemma cr1 (u v : V) : cr u v 1 = cy u v := rfl
lemma cr2 (u v : V) : cr u v 2 = cz u v := rfl

lemma det3_cr (u v : V) : det3 u v (cr u v) = Nn u v := by
  rw [det3, cr0, cr1, cr2, Nn]
  ring

lemma Nn_comm (u v : V) : Nn u v = Nn v u := by
  simp only [Nn, cx, cy, cz]
  ring

lemma Nn_zero {u v : V} (h : Nn u v = 0) : cx u v = 0 ∧ cy u v = 0 ∧ cz u v = 0 := by
  unfold Nn at h
  have h0 := sq_nonneg (cx u v)
  have h1 := sq_nonneg (cy u v)
  have h2 := sq_nonneg (cz u v)
  have e0 : cx u v ^ 2 = 0 := by linarith
  have e1 : cy u v ^ 2 = 0 := by linarith
  have e2 : cz u v ^ 2 = 0 := by linarith
  exact ⟨pow_eq_zero_iff two_ne_zero |>.mp e0, pow_eq_zero_iff two_ne_zero |>.mp e1,
    pow_eq_zero_iff two_ne_zero |>.mp e2⟩

lemma dot_self_ne {w : V} (hw : w ≠ 0) : dot w w ≠ 0 := by
  intro h
  apply hw
  unfold dot at h
  have s0 := mul_self_nonneg (w 0)
  have s1 := mul_self_nonneg (w 1)
  have s2 := mul_self_nonneg (w 2)
  have h0 : w 0 * w 0 = 0 := by linarith
  have h1 : w 1 * w 1 = 0 := by linarith
  have h2 : w 2 * w 2 = 0 := by linarith
  funext i
  fin_cases i
  · exact mul_self_eq_zero.mp h0
  · exact mul_self_eq_zero.mp h1
  · exact mul_self_eq_zero.mp h2

/-- Cramer's rule in `ℝ³`. -/
lemma cramer_vec (u v w y : V) (hD : det3 u v w ≠ 0) :
    y = (det3 y v w / det3 u v w) • u + (det3 u y w / det3 u v w) • v +
      (det3 u v y / det3 u v w) • w := by
  have k0 : det3 u v w * y 0 = det3 y v w * u 0 + det3 u y w * v 0 + det3 u v y * w 0 := by
    simp only [det3, cx, cy, cz]; ring
  have k1 : det3 u v w * y 1 = det3 y v w * u 1 + det3 u y w * v 1 + det3 u v y * w 1 := by
    simp only [det3, cx, cy, cz]; ring
  have k2 : det3 u v w * y 2 = det3 y v w * u 2 + det3 u y w * v 2 + det3 u v y * w 2 := by
    simp only [det3, cx, cy, cz]; ring
  funext i
  have hi : det3 u v w * y i = det3 y v w * u i + det3 u y w * v i + det3 u v y * w i := by
    fin_cases i
    exacts [k0, k1, k2]
  simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]
  rw [div_mul_eq_mul_div, div_mul_eq_mul_div, div_mul_eq_mul_div, ← add_div,
    ← add_div, eq_div_iff hD]
  linear_combination hi

lemma decomp2 (u v y : V) (hN : Nn u v ≠ 0) (hy : det3 u v y = 0) :
    ∃ α β : ℝ, y = α • u + β • v := by
  have hD : det3 u v (cr u v) ≠ 0 := by rw [det3_cr]; exact hN
  have h := cramer_vec u v (cr u v) y hD
  rw [hy, zero_div, zero_smul, add_zero] at h
  exact ⟨_, _, h⟩

lemma par {w d : V} (hw : w ≠ 0) (h : Nn d w = 0) : ∃ k : ℝ, d = k • w := by
  have hww : dot w w ≠ 0 := dot_self_ne hw
  obtain ⟨h0, h1, h2⟩ := Nn_zero h
  unfold cx at h0
  unfold cy at h1
  unfold cz at h2
  have k0 : dot w w * d 0 = dot w d * w 0 := by
    unfold dot; linear_combination w 1 * h2 - w 2 * h1
  have k1 : dot w w * d 1 = dot w d * w 1 := by
    unfold dot; linear_combination w 2 * h0 - w 0 * h2
  have k2 : dot w w * d 2 = dot w d * w 2 := by
    unfold dot; linear_combination w 0 * h1 - w 1 * h0
  refine ⟨dot w d / dot w w, ?_⟩
  funext i
  have hi : dot w w * d i = dot w d * w i := by
    fin_cases i
    exacts [k0, k1, k2]
  simp only [Pi.smul_apply, smul_eq_mul]
  rw [div_mul_eq_mul_div, eq_div_iff hww]
  linear_combination hi

lemma Nn_smul (a s : ℝ) (w : V) : Nn (a • w) (s • w) = 0 := by
  simp only [Nn, cx, cy, cz, Pi.smul_apply, smul_eq_mul]
  ring

lemma line_at {l : Set V} {p : V}
    (hl : ∃ p' d : V, d ≠ 0 ∧ l = {x | ∃ t : ℝ, x = p' + t • d}) (hp : p ∈ l) :
    ∃ d : V, d ≠ 0 ∧ l = {x | ∃ t : ℝ, x = p + t • d} := by
  obtain ⟨p', d, hd, rfl⟩ := hl
  have hp' : ∃ t : ℝ, p = p' + t • d := hp
  obtain ⟨t0, ht0⟩ := hp'
  refine ⟨d, hd, ?_⟩
  ext x
  simp only [Set.mem_setOf_eq]
  constructor
  · rintro ⟨t, rfl⟩
    exact ⟨t - t0, by rw [ht0, sub_smul]; abel⟩
  · rintro ⟨t, rfl⟩
    exact ⟨t0 + t, by rw [ht0, add_smul]; abel⟩

lemma lines_eq (p : V) {d e : V} (hd : d ≠ 0) (he : e ≠ 0) (h : Nn d e = 0) :
    {x : V | ∃ t : ℝ, x = p + t • d} = {x : V | ∃ t : ℝ, x = p + t • e} := by
  obtain ⟨k, hk⟩ := par (d := e) hd (by rw [Nn_comm]; exact h)
  have hk0 : k ≠ 0 := by
    rintro rfl
    apply he
    rw [hk, zero_smul]
  ext x
  simp only [Set.mem_setOf_eq]
  constructor
  · rintro ⟨t, rfl⟩
    exact ⟨t / k, by rw [hk, smul_smul, div_mul_cancel₀ t hk0]⟩
  · rintro ⟨t, rfl⟩
    exact ⟨t * k, by rw [hk, smul_smul]⟩

/-! ## Polynomials of total degree at most two -/

def F (c : ℝ) (b : V) (A : Fin 3 → Fin 3 → ℝ) (x : V) : ℝ :=
  c + ∑ i, b i * x i + ∑ i, ∑ j, A i j * x i * x j
def Qf (A : Fin 3 → Fin 3 → ℝ) (v : V) : ℝ := ∑ i, ∑ j, A i j * v i * v j
def Bf (A : Fin 3 → Fin 3 → ℝ) (u v : V) : ℝ := ∑ i, ∑ j, A i j * (u i * v j + v i * u j)
def Lf (b : V) (A : Fin 3 → Fin 3 → ℝ) (p v : V) : ℝ := ∑ i, b i * v i + Bf A p v

lemma F_shift (c : ℝ) (b : V) (A : Fin 3 → Fin 3 → ℝ) (p v : V) :
    F c b A (p + v) = F c b A p + Lf b A p v + Qf A v := by
  simp only [F, Lf, Bf, Qf, Fin.sum_univ_three, Pi.add_apply]
  ring

lemma F_line (c : ℝ) (b : V) (A : Fin 3 → Fin 3 → ℝ) (p v : V) (t : ℝ) :
    F c b A (p + t • v) = F c b A p + t * Lf b A p v + t ^ 2 * Qf A v := by
  simp only [F, Lf, Bf, Qf, Fin.sum_univ_three, Pi.add_apply, Pi.smul_apply, smul_eq_mul]
  ring

lemma Q_comb (A : Fin 3 → Fin 3 → ℝ) (u v : V) (a s : ℝ) :
    Qf A (a • u + s • v) = a ^ 2 * Qf A u + a * s * Bf A u v + s ^ 2 * Qf A v := by
  simp only [Qf, Bf, Fin.sum_univ_three, Pi.add_apply, Pi.smul_apply, smul_eq_mul]
  ring

lemma L_comb (b : V) (A : Fin 3 → Fin 3 → ℝ) (p u v : V) (a s : ℝ) :
    Lf b A p (a • u + s • v) = a * Lf b A p u + s * Lf b A p v := by
  simp only [Lf, Bf, Fin.sum_univ_three, Pi.add_apply, Pi.smul_apply, smul_eq_mul]
  ring

lemma L_comb3 (b : V) (A : Fin 3 → Fin 3 → ℝ) (p u v w : V) (a s r : ℝ) :
    Lf b A p (a • u + s • v + r • w) =
      a * Lf b A p u + s * Lf b A p v + r * Lf b A p w := by
  simp only [Lf, Bf, Fin.sum_univ_three, Pi.add_apply, Pi.smul_apply, smul_eq_mul]
  ring

lemma Bf_comm (A : Fin 3 → Fin 3 → ℝ) (u v : V) : Bf A u v = Bf A v u := by
  simp only [Bf, Fin.sum_univ_three]
  ring

lemma Qf_zero (A : Fin 3 → Fin 3 → ℝ) : Qf A 0 = 0 := by
  simp [Qf]

def IsQ (f : V → ℝ) : Prop := ∃ c : ℝ, ∃ b : V, ∃ A : Fin 3 → Fin 3 → ℝ, ∀ x, f x = F c b A x

lemma isQ_add (f g : V → ℝ) (hf : IsQ f) (hg : IsQ g) : IsQ (f + g) := by
  obtain ⟨c, b, A, hf⟩ := hf
  obtain ⟨c', b', A', hg⟩ := hg
  refine ⟨c + c', b + b', A + A', fun x => ?_⟩
  simp only [Pi.add_apply, hf, hg, F, Fin.sum_univ_three]
  ring

lemma isQ_zero : IsQ 0 := ⟨0, 0, 0, fun x => by simp [F]⟩

lemma isQ_of_eq {f g : V → ℝ} (hg : IsQ g) (h : ∀ x, f x = g x) : IsQ f := by
  obtain ⟨c, b, A, hg⟩ := hg
  exact ⟨c, b, A, fun x => (h x).trans (hg x)⟩

lemma isQ_const (a : ℝ) : IsQ (fun _ => a) := ⟨a, 0, 0, fun x => by simp [F]⟩

lemma isQ_lin (i : Fin 3) (a : ℝ) : IsQ (fun x => a * x i) := by
  refine ⟨0, fun k => if k = i then a else 0, 0, fun x => ?_⟩
  fin_cases i <;> simp [F, Fin.sum_univ_three]

lemma isQ_quad (i j : Fin 3) (a : ℝ) : IsQ (fun x => a * (x i * x j)) := by
  refine ⟨0, 0, fun k l => if k = i then (if l = j then a else 0) else 0, fun x => ?_⟩
  fin_cases i <;> fin_cases j <;> simp [F, Fin.sum_univ_three] <;> ring

lemma isQ_mono (e0 e1 e2 : ℕ) (h : e0 + e1 + e2 ≤ 2) (a : ℝ) :
    IsQ (fun x => a * (x 0 ^ e0 * x 1 ^ e1 * x 2 ^ e2)) := by
  have h0 : e0 ≤ 2 := by omega
  have h1 : e1 ≤ 2 := by omega
  have h2 : e2 ≤ 2 := by omega
  interval_cases e0 <;> interval_cases e1 <;> interval_cases e2 <;> (try (exfalso; omega)) <;>
    first
    | exact isQ_of_eq (isQ_const a) (fun x => by ring1)
    | exact isQ_of_eq (isQ_lin 0 a) (fun x => by ring1)
    | exact isQ_of_eq (isQ_lin 1 a) (fun x => by ring1)
    | exact isQ_of_eq (isQ_lin 2 a) (fun x => by ring1)
    | exact isQ_of_eq (isQ_quad 0 0 a) (fun x => by ring1)
    | exact isQ_of_eq (isQ_quad 1 1 a) (fun x => by ring1)
    | exact isQ_of_eq (isQ_quad 2 2 a) (fun x => by ring1)
    | exact isQ_of_eq (isQ_quad 0 1 a) (fun x => by ring1)
    | exact isQ_of_eq (isQ_quad 0 2 a) (fun x => by ring1)
    | exact isQ_of_eq (isQ_quad 1 2 a) (fun x => by ring1)

lemma quad (P : MvPolynomial (Fin 3) ℝ) (hP : P.totalDegree ≤ 2) :
    IsQ (fun x => MvPolynomial.eval x P) := by
  have hsum : (fun x : V => MvPolynomial.eval x P) =
      ∑ m ∈ P.support, (fun x : V => P.coeff m * ∏ i, x i ^ m i) := by
    funext x
    rw [Finset.sum_apply, MvPolynomial.eval_eq']
  rw [hsum]
  refine Finset.sum_induction _ IsQ isQ_add isQ_zero ?_
  intro m hm
  have hdeg := MvPolynomial.le_totalDegree hm
  have h3 : m 0 + m 1 + m 2 ≤ 2 := by
    have : (m.sum fun _ e => e) = m 0 + m 1 + m 2 := by
      rw [Finsupp.sum_fintype _ _ (by simp), Fin.sum_univ_three]
    omega
  refine isQ_of_eq (isQ_mono (m 0) (m 1) (m 2) h3 (P.coeff m)) (fun x => ?_)
  show P.coeff m * ∏ i, x i ^ m i = P.coeff m * (x 0 ^ m 0 * x 1 ^ m 1 * x 2 ^ m 2)
  rw [Fin.prod_univ_three]

lemma coeffs {α β γ : ℝ} (h : ∀ t : ℝ, α + t * β + t ^ 2 * γ = 0) :
    α = 0 ∧ β = 0 ∧ γ = 0 := by
  have h0 := h 0
  have h1 := h 1
  have h2 := h (-1)
  ring_nf at h0 h1 h2
  exact ⟨by linarith, by linarith, by linarith⟩

theorem sol : OMA.R_Erdos95_erdos_95_variants_guth_katz_R1_H2_R1_H2_R1_H2_R1.H1 := by
  classical
  refine ⟨1, ?_⟩
  intro N j P L S hj3 hjN _ hdeg _ hplane _ _ hlines hzero _ hS
  obtain ⟨c, b, A, hF⟩ := quad P hdeg
  have hF' : ∀ x, MvPolynomial.eval x P = F c b A x := fun x => hF x
  -- the zero set contains no plane
  have noPlane : ∀ p u v : V, Nn u v ≠ 0 →
      (∀ a s : ℝ, F c b A (p + a • u + s • v) = 0) → False := by
    intro p u v hN hvan
    have hnz : cx u v ≠ 0 ∨ cy u v ≠ 0 ∨ cz u v ≠ 0 := by
      by_contra hc
      push_neg at hc
      apply hN
      rw [Nn, hc.1, hc.2.1, hc.2.2]
      norm_num
    obtain ⟨x, hx, hfx⟩ := hplane (cx u v) (cy u v) (cz u v) (-(det3 u v p)) hnz
    have hy : det3 u v (x - p) = 0 := by
      unfold det3 at hx ⊢
      simp only [Pi.sub_apply]
      linear_combination hx
    obtain ⟨α, β, hdec⟩ := decomp2 u v (x - p) hN hy
    have hxe : x = p + α • u + β • v := by
      rw [add_assoc, ← hdec]
      abel
    apply hfx
    rw [hF', hxe]
    exact hvan α β
  -- structure at a rich point
  have vertex : ∀ p ∈ S, F c b A p = 0 ∧ (∀ v, Lf b A p v = 0) ∧
      ∃ d1 d2 : V, d1 ≠ 0 ∧ d2 ≠ 0 ∧ Nn d1 d2 ≠ 0 ∧ Qf A d1 = 0 ∧ Qf A d2 = 0 ∧
        {x : V | ∃ t : ℝ, x = p + t • d1} ≠ {x : V | ∃ t : ℝ, x = p + t • d2} := by
    intro p hp
    have hcard := lt_of_lt_of_le (by omega : 2 < j) (hS p hp)
    obtain ⟨l1, l2, l3, hl1, hl2, hl3, h12, h13, h23⟩ := Finset.two_lt_card_iff.mp hcard
    rw [Finset.mem_filter] at hl1 hl2 hl3
    obtain ⟨d1, hd1, he1⟩ := line_at (hlines l1 hl1.1) hl1.2
    obtain ⟨d2, hd2, he2⟩ := line_at (hlines l2 hl2.1) hl2.2
    obtain ⟨d3, hd3, he3⟩ := line_at (hlines l3 hl3.1) hl3.2
    have van : ∀ (l : Set V) (d : V), l ∈ L → l = {x | ∃ t : ℝ, x = p + t • d} →
        F c b A p = 0 ∧ Lf b A p d = 0 ∧ Qf A d = 0 := by
      intro l d hl he
      apply coeffs
      intro t
      rw [← F_line, ← hF']
      exact hzero l hl _ (by rw [he, Set.mem_setOf_eq]; exact ⟨t, rfl⟩)
    obtain ⟨hp0, hL1, hQ1⟩ := van l1 d1 hl1.1 he1
    obtain ⟨-, hL2, hQ2⟩ := van l2 d2 hl2.1 he2
    obtain ⟨-, hL3, hQ3⟩ := van l3 d3 hl3.1 he3
    have N12 : Nn d1 d2 ≠ 0 := fun h => h12 (by rw [he1, he2]; exact lines_eq p hd1 hd2 h)
    have N13 : Nn d1 d3 ≠ 0 := fun h => h13 (by rw [he1, he3]; exact lines_eq p hd1 hd3 h)
    have N23 : Nn d2 d3 ≠ 0 := fun h => h23 (by rw [he2, he3]; exact lines_eq p hd2 hd3 h)
    refine ⟨hp0, ?_, d1, d2, hd1, hd2, N12, hQ1, hQ2, fun h => h12 (by rw [he1, he2]; exact h)⟩
    by_cases hdet : det3 d1 d2 d3 = 0
    · exfalso
      obtain ⟨α, β, h3⟩ := decomp2 d1 d2 d3 N12 hdet
      have hα : α ≠ 0 := by
        rintro rfl
        apply N23
        rw [h3, zero_smul, zero_add]
        simpa using Nn_smul 1 β d2
      have hβ : β ≠ 0 := by
        rintro rfl
        apply N13
        rw [h3, zero_smul, add_zero]
        simpa using Nn_smul 1 α d1
      have hB : Bf A d1 d2 = 0 := by
        have h := hQ3
        rw [h3, Q_comb, hQ1, hQ2] at h
        have h' : (α * β) * Bf A d1 d2 = 0 := by linarith
        rcases mul_eq_zero.mp h' with h'' | h''
        · exact absurd h'' (mul_ne_zero hα hβ)
        · exact h''
      apply noPlane p d1 d2 N12
      intro a s
      rw [add_assoc, F_shift, L_comb, Q_comb, hp0, hL1, hL2, hQ1, hQ2, hB]
      ring
    · intro v
      rw [cramer_vec d1 d2 d3 v hdet, L_comb3, hL1, hL2, hL3]
      ring
  -- at most one rich point
  have hcard : S.card ≤ 1 := by
    rw [Finset.card_le_one]
    intro p hp q hq
    by_contra hpq
    obtain ⟨hp0, hpL, d1, d2, hd1, hd2, _, hQ1, hQ2, hne⟩ := vertex p hp
    obtain ⟨hq0, hqL, -⟩ := vertex q hq
    have hw : q - p ≠ 0 := sub_ne_zero.mpr (Ne.symm hpq)
    have hFp : ∀ v, F c b A (p + v) = Qf A v := fun v => by
      rw [F_shift, hp0, hpL]
      ring
    have hFq : ∀ v, F c b A (q + v) = Qf A v := fun v => by
      rw [F_shift, hq0, hqL]
      ring
    have hinv : ∀ v, Qf A ((q - p) + v) = Qf A v := fun v => by
      rw [← hFp, ← hFq]
      congr 1
      abel
    have hQw : Qf A (q - p) = 0 := by
      have := hinv 0
      rwa [add_zero, Qf_zero] at this
    have hBw : ∀ v, Bf A (q - p) v = 0 := by
      intro v
      have h := hinv v
      rw [show (q - p) + v = (1 : ℝ) • (q - p) + (1 : ℝ) • v by simp, Q_comb, hQw] at h
      linarith
    have key : ∃ d : V, Nn d (q - p) ≠ 0 ∧ Qf A d = 0 := by
      by_cases h1 : Nn d1 (q - p) = 0
      · by_cases h2 : Nn d2 (q - p) = 0
        · exfalso
          apply hne
          rw [lines_eq p hd1 hw h1, lines_eq p hd2 hw h2]
        · exact ⟨d2, h2, hQ2⟩
      · exact ⟨d1, h1, hQ1⟩
    obtain ⟨d, hdw, hQd⟩ := key
    apply noPlane p d (q - p) hdw
    intro a s
    rw [add_assoc, hFp, Q_comb, hQd, hQw, Bf_comm, hBw]
    ring
  -- conclusion
  rcases Nat.lt_or_ge S.card 1 with h0 | h1
  · have : S.card = 0 := by omega
    rw [this]
    simp
  · have hS1 : S.card = 1 := le_antisymm hcard h1
    obtain ⟨p, hp⟩ := Finset.card_pos.mp (by omega : 0 < S.card)
    have hd : 1 ≤ P.totalDegree := by
      by_contra hd0
      have hd0' : P.totalDegree = 0 := by omega
      have hC := MvPolynomial.totalDegree_eq_zero_iff_eq_C.mp hd0'
      have hconst : ∀ x : V, MvPolynomial.eval x P = P.coeff 0 := by
        intro x
        rw [hC, MvPolynomial.eval_C, MvPolynomial.coeff_C, if_pos rfl]
      obtain ⟨hp0, -⟩ := vertex p hp
      obtain ⟨x, -, hfx⟩ := hplane 1 0 0 0 (Or.inl one_ne_zero)
      apply hfx
      rw [hconst, ← hconst p, hF']
      exact hp0
    rw [hS1, mul_one, one_mul]
    calc j ≤ N := hjN
      _ ≤ N ^ 2 := Nat.le_self_pow (by norm_num) N
      _ = 1 * N ^ 2 := (one_mul _).symm
      _ ≤ P.totalDegree * N ^ 2 := Nat.mul_le_mul_right _ hd

end OMA.P_E95GKH1F1h

theorem OMA.solution : OMA.R_Erdos95_erdos_95_variants_guth_katz_R1_H2_R1_H2_R1_H2_R1.H1 :=
  OMA.P_E95GKH1F1h.sol
