import OMAStatements.S_mo_268675

/- Crux: for the explicit torus fields raw, d, and flux defined below,
there is a real K ≥ 0 such that, for every z : Tor, the universe lift of Fin 3 → Circle, the matrix
raw z + K • ((d z ⬝ᵥ d z) • 1 − Matrix.vecMulVec (d z) (d z))
is positive definite and sends d z to flux z. -/

open scoped ContDiff Manifold Topology Matrix
open OMA.S_mo_268675 Matrix Set Function Filter Bundle

namespace Counterexample
noncomputable section

universe v

abbrev Tor := ULift.{v} (Fin 3 → Circle)

local instance : CoeFun Tor.{v} (fun _ => Fin 3 → Circle) :=
  ⟨ULift.down⟩

scoped instance torSecondCountable : SecondCountableTopology Tor.{v} :=
  Homeomorph.ulift.isEmbedding.secondCountableTopology

scoped instance torConnected : ConnectedSpace Tor.{v} :=
  Homeomorph.ulift.symm.surjective.connectedSpace Homeomorph.ulift.symm.continuous

lemma continuous_tor_apply (i : Fin 3) : Continuous (fun z : Tor.{v} => z i) :=
  (continuous_apply i).comp Homeomorph.ulift.continuous

def angular (w : E) : Tor.{v} := ⟨fun i => Circle.exp (w i)⟩

def c (z : Tor.{v}) (i : Fin 3) : ℝ := (z i : ℂ).re

def s (z : Tor.{v}) (i : Fin 3) : ℝ := (z i : ℂ).im

def offset (z : Tor.{v}) : ℝ := -(2 + c z 1 + c z 2) * s z 0 / 4 + c z 2 - c z 1

def u (w : E) : ℝ := w 0 + offset (angular.{v} w)

def dt (z : Tor.{v}) : ℝ := 1 - (2 + c z 1 + c z 2) * c z 0 / 4

def ax (z : Tor.{v}) : ℝ := 1 + s z 0 / 4

def ay (z : Tor.{v}) : ℝ := -1 + s z 0 / 4

def kx (z : Tor.{v}) : ℝ := 100 + c z 0 / 2 + 2 * s z 0

def ky (z : Tor.{v}) : ℝ := 100 + c z 0 / 2 - 2 * s z 0

def vx (z : Tor.{v}) : ℝ := c z 0 * c z 1 - s z 0 * (1 + c z 1) / 4

def vy (z : Tor.{v}) : ℝ := -c z 0 * c z 2 - s z 0 * (1 + c z 2) / 4

def d (z : Tor.{v}) : Fin 3 → ℝ := ![dt z, ax z * s z 1, ay z * s z 2]

def flux (z : Tor.{v}) : Fin 3 → ℝ :=
  ![dt z + kx z * (s z 1)^2 + ky z * (s z 2)^2, vx z * s z 1, vy z * s z 2]

def raw (z : Tor.{v}) : Matrix (Fin 3) (Fin 3) ℝ :=
  let px := kx z / ax z
  let py := ky z / ay z
  !![1, px * s z 1, py * s z 2;
     px * s z 1, (vx z - px * dt z) / ax z, 0;
     py * s z 2, 0, (vy z - py * dt z) / ay z]

lemma cs_sq (z : Tor.{v}) (i : Fin 3) : c z i ^ 2 + s z i ^ 2 = 1 := by
  have h := (z i).norm_coe
  simpa only [Complex.normSq_apply, ← pow_two, c, s] using
    (show Complex.normSq (z i : ℂ) = 1 by rw [← Complex.sq_norm, h, one_pow])

lemma c_bounds (z : Tor.{v}) (i : Fin 3) : -1 ≤ c z i ∧ c z i ≤ 1 := by
  have h := cs_sq z i
  constructor <;> nlinarith [sq_nonneg (s z i)]

lemma s_bounds (z : Tor.{v}) (i : Fin 3) : -1 ≤ s z i ∧ s z i ≤ 1 := by
  have h := cs_sq z i
  constructor <;> nlinarith [sq_nonneg (c z i)]

lemma ax_pos (z : Tor.{v}) : 0 < ax z := by
  unfold ax
  linarith [(s_bounds z 0).1]

lemma ay_neg (z : Tor.{v}) : ay z < 0 := by
  unfold ay
  linarith [(s_bounds z 0).2]

lemma raw_mul (z : Tor.{v}) : raw z *ᵥ d z = flux z := by
  have hx := (ax_pos z).ne'
  have hy := (ay_neg z).ne
  ext i
  fin_cases i <;> simp [raw, d, flux, mulVec, dotProduct, Fin.sum_univ_three] <;>
    field_simp <;> ring

lemma raw_symm (z : Tor.{v}) : (raw z).transpose = raw z := by
  ext i j
  fin_cases i <;> fin_cases j <;> rfl

lemma c_eq_one (z : Tor.{v}) (i : Fin 3) (h : c z i = 1) : z i = 1 := by
  have hs : s z i = 0 := by
    have H := cs_sq z i
    rw [h] at H
    nlinarith
  apply Circle.ext
  apply Complex.ext <;> simpa [c, s] using ‹_›

lemma dt_pos (z : Tor.{v}) (hz : z ≠ 1) : 0 < dt z := by
  have h1 := c_bounds z 1
  have h2 := c_bounds z 2
  have ht := c_bounds z 0
  have hq : 0 ≤ (2 + c z 1 + c z 2) / 4 := by linarith
  have hq' : (2 + c z 1 + c z 2) / 4 ≤ 1 := by linarith
  by_contra! h
  unfold dt at h
  have hm := mul_le_mul_of_nonneg_left ht.2 hq
  have he : (2 + c z 1 + c z 2) / 4 = 1 := by linarith
  have hct : c z 0 = 1 := by nlinarith
  have hcx : c z 1 = 1 := by linarith
  have hcy : c z 2 = 1 := by linarith
  apply hz
  apply ULift.down_injective
  funext i
  fin_cases i
  · exact c_eq_one z 0 hct
  · exact c_eq_one z 1 hcx
  · exact c_eq_one z 2 hcy

lemma flux_pos (z : Tor.{v}) (hz : z ≠ 1) : 0 < d z ⬝ᵥ flux z := by
  have ht := c_bounds z 0
  have hx := c_bounds z 1
  have hy := c_bounds z 2
  have hs := s_bounds z 0
  have hd := dt_pos z hz
  have hkx : 97 ≤ kx z := by unfold kx; linarith
  have hky : 97 ≤ ky z := by unfold ky; linarith
  have hax := ax_pos z
  have hay := ay_neg z
  simp only [d, flux, dotProduct, Fin.sum_univ_three, Matrix.cons_val_zero,
    Matrix.cons_val_succ, Matrix.head_cons, Matrix.tail_cons]
  by_cases hsmall : dt z < 1 / 16
  · have hq : 0 ≤ (2 + c z 1 + c z 2) / 4 := by linarith
    have hq' : (2 + c z 1 + c z 2) / 4 ≤ 1 := by linarith
    have hc₀ : 0 ≤ c z 0 := by
      by_contra! hc₀
      have := mul_nonpos_of_nonneg_of_nonpos hq hc₀.le
      unfold dt at hsmall
      nlinarith
    have hc : 15 / 16 < c z 0 := by
      have := mul_le_mul_of_nonneg_right hq' hc₀
      unfold dt at hsmall
      nlinarith
    have hq'' : 15 / 16 < (2 + c z 1 + c z 2) / 4 := by
      have := mul_le_mul_of_nonneg_left ht.2 hq
      unfold dt at hsmall
      nlinarith
    have hcx : 3 / 4 < c z 1 := by linarith
    have hcy : 3 / 4 < c z 2 := by linarith
    have hst : -(1 / 2 : ℝ) ≤ s z 0 ∧ s z 0 ≤ 1 / 2 := by
      have h := cs_sq z 0
      constructor <;> nlinarith
    have hvx : 0 ≤ vx z := by
      have h₁ := mul_le_mul (le_of_lt hc) (le_of_lt hcx) (by norm_num) hc₀
      have h₂ := mul_le_mul hst.2 (show 1 + c z 1 ≤ 2 by linarith)
        (show 0 ≤ 1 + c z 1 by linarith) (by norm_num : (0 : ℝ) ≤ 1/2)
      unfold vx
      nlinarith
    have hvy : vy z ≤ 0 := by
      have h₁ := mul_le_mul (le_of_lt hc) (le_of_lt hcy) (by norm_num) hc₀
      have h₃ := mul_le_mul (show -s z 0 ≤ 1/2 by linarith)
        (show 1 + c z 2 ≤ 2 by linarith) (show 0 ≤ 1 + c z 2 by linarith)
        (by norm_num : (0 : ℝ) ≤ 1/2)
      unfold vy
      nlinarith
    have hlead : 0 < dt z * (dt z + kx z * s z 1 ^ 2 + ky z * s z 2 ^ 2) :=
      mul_pos hd (add_pos_of_pos_of_nonneg (add_pos_of_pos_of_nonneg hd
        (mul_nonneg (by linarith) (sq_nonneg _))) (mul_nonneg (by linarith) (sq_nonneg _)))
    have hxx := mul_nonneg (mul_nonneg hax.le hvx) (sq_nonneg (s z 1))
    have hyy := mul_nonneg (mul_nonneg_of_nonpos_of_nonpos hay.le hvy) (sq_nonneg (s z 2))
    calc
      0 < _ := add_pos_of_pos_of_nonneg (add_pos_of_pos_of_nonneg hlead hxx) hyy
      _ = _ := by simp [Matrix.cons_val_succ] <;> ring
  · have hd' : 1 / 16 ≤ dt z := le_of_not_gt hsmall
    have hct : |c z 0| ≤ 1 := abs_le.mpr ht
    have hcx : |c z 1| ≤ 1 := abs_le.mpr hx
    have hcy : |c z 2| ≤ 1 := abs_le.mpr hy
    have hst : |s z 0| ≤ 1 := abs_le.mpr hs
    have hx' : |1 + c z 1| ≤ 2 := abs_le.mpr ⟨by linarith, by linarith⟩
    have hy' : |1 + c z 2| ≤ 2 := abs_le.mpr ⟨by linarith, by linarith⟩
    have hvx : |vx z| ≤ 3 / 2 := by
      unfold vx
      calc
        _ ≤ |c z 0 * c z 1| + |s z 0 * (1 + c z 1) / 4| := abs_sub _ _
        _ ≤ _ := by
          rw [abs_mul, abs_div, abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 4)]
          have h₁ := mul_le_mul hct hcx (abs_nonneg _) (by norm_num : (0 : ℝ) ≤ 1)
          have h₂ := mul_le_mul hst hx' (abs_nonneg _) (by norm_num : (0 : ℝ) ≤ 1)
          linarith
    have hvy : |vy z| ≤ 3 / 2 := by
      unfold vy
      calc
        _ ≤ |-c z 0 * c z 2| + |s z 0 * (1 + c z 2) / 4| := abs_sub _ _
        _ ≤ _ := by
          rw [abs_mul, abs_neg, abs_div, abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 4)]
          have h₁ := mul_le_mul hct hcy (abs_nonneg _) (by norm_num : (0 : ℝ) ≤ 1)
          have h₂ := mul_le_mul hst hy' (abs_nonneg _) (by norm_num : (0 : ℝ) ≤ 1)
          linarith
    have hax' : |ax z| ≤ 5/4 := by
      rw [abs_of_pos hax]; unfold ax; linarith
    have hay' : |ay z| ≤ 5/4 := by
      rw [abs_of_neg hay]; unfold ay; linarith
    have hxx : -2 ≤ ax z * vx z := by
      have hh := mul_le_mul hax' hvx (abs_nonneg _) (by norm_num : (0 : ℝ) ≤ 5/4)
      rw [← abs_mul] at hh
      linarith [(abs_le.mp hh).1]
    have hyy : -2 ≤ ay z * vy z := by
      have hh := mul_le_mul hay' hvy (abs_nonneg _) (by norm_num : (0 : ℝ) ≤ 5/4)
      rw [← abs_mul] at hh
      linarith [(abs_le.mp hh).1]
    have Hx : 0 ≤ dt z * kx z + ax z * vx z := by
      have hh := mul_le_mul hd' hkx (by norm_num) hd.le
      linarith
    have Hy : 0 ≤ dt z * ky z + ay z * vy z := by
      have hh := mul_le_mul hd' hky (by norm_num) hd.le
      linarith
    have H := add_pos_of_pos_of_nonneg (add_pos_of_pos_of_nonneg (mul_self_pos.mpr hd.ne')
      (mul_nonneg Hx (sq_nonneg (s z 1)))) (mul_nonneg Hy (sq_nonneg (s z 2)))
    calc
      0 < _ := H
      _ = _ := by simp [Matrix.cons_val_succ] <;> ring

def perp (w : Fin 3 → ℝ) : Matrix (Fin 3) (Fin 3) ℝ :=
  (w ⬝ᵥ w) • 1 - Matrix.vecMulVec w w

lemma perp_mul (w : Fin 3 → ℝ) : perp w *ᵥ w = 0 := by
  unfold perp
  rw [Matrix.sub_mulVec, Matrix.smul_mulVec, Matrix.one_mulVec, Matrix.vecMulVec_mulVec]
  simp

lemma perp_quad (w v : Fin 3 → ℝ) :
    v ⬝ᵥ (perp w *ᵥ v) =
      (w 0 * v 1 - w 1 * v 0)^2 + (w 0 * v 2 - w 2 * v 0)^2 +
      (w 1 * v 2 - w 2 * v 1)^2 := by
  simp only [perp, dotProduct, Matrix.mulVec, Fin.sum_univ_three]
  simp [Matrix.one_apply, Matrix.vecMulVec]
  ring

lemma raw_one : raw 1 = 1 := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    norm_num [raw, dt, ax, ay, kx, ky, vx, vy, c, s, Matrix.one_apply]

lemma raw_pos_of_perp_zero (z : Tor.{v}) (v : Fin 3 → ℝ) (hv : v ≠ 0)
    (hb : v ⬝ᵥ (perp (d z) *ᵥ v) = 0) : 0 < v ⬝ᵥ (raw z *ᵥ v) := by
  by_cases hz : z = 1
  · subst z
    rw [raw_one, Matrix.one_mulVec]
    obtain ⟨i, hi⟩ : ∃ i, v i ≠ 0 := by
      by_contra! hn
      exact hv (funext hn)
    exact Finset.sum_pos' (fun j _ => mul_self_nonneg (v j)) ⟨i, Finset.mem_univ i, mul_self_pos.mpr hi⟩
  · have hd : d z 0 ≠ 0 := (dt_pos z hz).ne'
    rw [perp_quad] at hb
    have h01 : d z 0 * v 1 - d z 1 * v 0 = 0 := by
      nlinarith only [hb, sq_nonneg (d z 0 * v 2 - d z 2 * v 0),
        sq_nonneg (d z 1 * v 2 - d z 2 * v 1)]
    have h02 : d z 0 * v 2 - d z 2 * v 0 = 0 := by
      nlinarith only [hb, sq_nonneg (d z 0 * v 1 - d z 1 * v 0),
        sq_nonneg (d z 1 * v 2 - d z 2 * v 1)]
    let k := v 0 / d z 0
    have heq : v = k • d z := by
      funext i
      change v i = v 0 / d z 0 * d z i
      rw [div_mul_eq_mul_div, eq_div_iff hd]
      fin_cases i <;> dsimp <;> linarith only [h01, h02]
    have hk : k ≠ 0 := fun e => hv (by simp [heq, e])
    rw [heq, Matrix.mulVec_smul, smul_dotProduct, dotProduct_smul, raw_mul]
    change 0 < k * (k * (d z ⬝ᵥ flux z))
    rw [← mul_assoc]
    exact mul_pos (mul_self_pos.mpr hk) (flux_pos z hz)

lemma continuous_c (i : Fin 3) : Continuous (fun z : Tor.{v} => c z i) :=
  Complex.continuous_re.comp (continuous_subtype_val.comp (continuous_tor_apply i))

lemma continuous_s (i : Fin 3) : Continuous (fun z : Tor.{v} => s z i) :=
  Complex.continuous_im.comp (continuous_subtype_val.comp (continuous_tor_apply i))

lemma continuous_d (i : Fin 3) : Continuous (fun z : Tor.{v} => d z i) := by
  have hc := continuous_c.{v}
  have hs := continuous_s.{v}
  fin_cases i <;> simp [d, dt, ax, ay] <;> fun_prop

lemma continuous_ax : Continuous ax.{v} := by
  have hs := continuous_s.{v}
  unfold ax
  fun_prop
lemma continuous_ay : Continuous ay.{v} := by
  have hs := continuous_s.{v}
  unfold ay
  fun_prop

lemma continuous_raw (i j : Fin 3) : Continuous (fun z : Tor.{v} => raw z i j) := by
  have hax := continuous_ax.{v}
  have hay := continuous_ay.{v}
  have hc := continuous_c.{v}
  have hs := continuous_s.{v}
  fin_cases i <;> fin_cases j <;> simp [raw, dt, kx, ky, vx, vy] <;>
    fun_prop (disch := first | exact fun z => (ax_pos z).ne' | exact fun z => (ay_neg z).ne | positivity)

lemma continuous_perp (i j : Fin 3) : Continuous (fun z : Tor.{v} => perp (d z) i j) := by
  have hd := continuous_d.{v}
  simp only [perp, dotProduct, Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul, Matrix.vecMulVec]
  change Continuous (fun z => (∑ k, d z k * d z k) * (1 : Matrix (Fin 3) (Fin 3) ℝ) i j - d z i * d z j)
  fun_prop

lemma continuous_quad (A : Tor.{v} → Matrix (Fin 3) (Fin 3) ℝ)
    (hA : ∀ i j, Continuous (fun z => A z i j)) :
    Continuous (fun p : Tor.{v} × (Fin 3 → ℝ) => p.2 ⬝ᵥ (A p.1 *ᵥ p.2)) := by
  simp only [dotProduct, Matrix.mulVec]
  apply continuous_finset_sum _ fun i _ => ((continuous_apply i).comp continuous_snd).mul ?_
  exact continuous_finset_sum _ fun j _ => ((hA i j).comp continuous_fst).mul
    ((continuous_apply j).comp continuous_snd)

lemma quad_smul (A : Matrix (Fin 3) (Fin 3) ℝ) (c : ℝ) (v : Fin 3 → ℝ) :
    (c • v) ⬝ᵥ (A *ᵥ (c • v)) = c^2 * (v ⬝ᵥ (A *ᵥ v)) := by
  simp only [Matrix.mulVec_smul, smul_dotProduct, dotProduct_smul, smul_eq_mul, pow_two, mul_assoc]

lemma exists_conductivity :
    ∃ K : ℝ, 0 ≤ K ∧ ∀ z : Tor.{v},
      (raw z + K • perp (d z)).PosDef ∧ (raw z + K • perp (d z)) *ᵥ d z = flux z := by
  let a : Tor.{v} × (Fin 3 → ℝ) → ℝ := fun p => p.2 ⬝ᵥ (raw p.1 *ᵥ p.2)
  let b : Tor.{v} × (Fin 3 → ℝ) → ℝ := fun p => p.2 ⬝ᵥ (perp (d p.1) *ᵥ p.2)
  have ha : Continuous a := continuous_quad _ continuous_raw
  have hb : Continuous b := continuous_quad _ continuous_perp
  have hb₀ (p) : 0 ≤ b p := by
    dsimp [b]
    rw [perp_quad]
    positivity
  let S := (Set.univ : Set Tor.{v}) ×ˢ Metric.sphere (0 : Fin 3 → ℝ) 1
  have hS : IsCompact S := isCompact_univ.prod (isCompact_sphere _ _)
  let T := S ∩ a ⁻¹' Set.Iic 0
  have hT : IsCompact T := hS.inter_right (isClosed_Iic.preimage ha)
  have hunit {p : Tor.{v} × (Fin 3 → ℝ)} (hp : p ∈ S) : ‖p.2‖ = 1 := by
    simpa [Metric.mem_sphere, dist_zero_right] using hp.2
  have hbT {p} (hp : p ∈ T) : 0 < b p := by
    refine lt_of_le_of_ne (hb₀ p) fun he => ?_
    have hn : p.2 ≠ 0 := by
      intro h
      simpa [h] using hunit hp.1
    exact (not_lt_of_ge hp.2) (raw_pos_of_perp_zero p.1 p.2 hn he.symm)
  have hex : ∃ K : ℝ, 0 ≤ K ∧ ∀ p ∈ S, 0 < a p + K * b p := by
    obtain ⟨ε, hε, hmin⟩ := hT.exists_forall_le' hb.continuousOn (fun p hp => hbT hp)
    obtain ⟨L, hL⟩ := hS.bddBelow_image ha.continuousOn
    have hK : 0 < (|L| + 1) / ε := by positivity
    refine ⟨(|L| + 1) / ε, hK.le, fun p hp => ?_⟩
    by_cases hp' : a p ≤ 0
    · have hLp : L ≤ a p := hL (Set.mem_image_of_mem a hp)
      calc
        0 < L + (|L| + 1) := by linarith [neg_abs_le L]
        _ = L + ((|L| + 1) / ε) * ε := by rw [div_mul_cancel₀ _ hε.ne']
        _ ≤ a p + ((|L| + 1) / ε) * b p :=
          add_le_add hLp (mul_le_mul_of_nonneg_left (hmin p ⟨hp, hp'⟩) hK.le)
    · exact add_pos_of_pos_of_nonneg (lt_of_not_ge hp') (mul_nonneg hK.le (hb₀ p))
  obtain ⟨K, hK, hpositive⟩ := hex
  refine ⟨K, hK, fun z => ⟨?_, ?_⟩⟩
  · apply Matrix.PosDef.of_dotProduct_mulVec_pos
    · rw [Matrix.isHermitian_iff_isSymm]
      change (raw z + K • perp (d z)).transpose = _
      rw [Matrix.transpose_add, Matrix.transpose_smul, raw_symm]
      congr 2
      ext i j
      simp [perp, Matrix.one_apply, Matrix.vecMulVec, eq_comm, mul_comm]
    · intro v hv
      let t := ‖v‖⁻¹
      have hvn : ‖v‖ ≠ 0 := norm_ne_zero_iff.mpr hv
      have ht : 0 < t := inv_pos.mpr (norm_pos_iff.mpr hv)
      have hm : (z, t • v) ∈ S := by
        refine ⟨Set.mem_univ _, ?_⟩
        rw [Metric.mem_sphere, dist_zero_right, norm_smul, Real.norm_of_nonneg ht.le,
          inv_mul_cancel₀ hvn]
      have hp := hpositive _ hm
      have hq (v : Fin 3 → ℝ) :
          v ⬝ᵥ ((raw z + K • perp (d z)) *ᵥ v) = a (z, v) + K * b (z, v) := by
        simp [a, b, Matrix.add_mulVec, Matrix.smul_mulVec, dotProduct_add, dotProduct_smul]
      rw [← hq, quad_smul] at hp
      simpa [star_trivial] using (pos_of_mul_pos_right hp (sq_nonneg t))
  · rw [Matrix.add_mulVec, Matrix.smul_mulVec, perp_mul, smul_zero, add_zero, raw_mul]

def angleChart (x : Circle) : OpenPartialHomeomorph Circle ℝ where
  toFun z := Complex.arg ((z / x : Circle) : ℂ)
  invFun t := Circle.exp t * x
  source := {z | ((z / x : Circle) : ℂ) ∈ Complex.slitPlane}
  target := Ioo (-Real.pi) Real.pi
  map_source' z hz := ⟨Complex.neg_pi_lt_arg _, lt_of_le_of_ne (Complex.arg_le_pi _)
    (Complex.slitPlane_arg_ne_pi hz)⟩
  map_target' t ht := by
    change (((Circle.exp t * x) / x : Circle) : ℂ) ∈ Complex.slitPlane
    rw [mul_div_cancel_right]
    exact Complex.mem_slitPlane_iff_arg.mpr
      ⟨by rw [Circle.arg_exp ht.1 ht.2.le]; exact ht.2.ne, (Circle.exp t).coe_ne_zero⟩
  left_inv' z _ := by rw [Circle.exp_arg, div_mul_cancel]
  right_inv' t ht := by rw [mul_div_cancel_right, Circle.arg_exp ht.1 ht.2.le]
  open_source := Complex.isOpen_slitPlane.preimage
    (continuous_subtype_val.comp (continuous_id.div_const x))
  open_target := isOpen_Ioo
  continuousOn_toFun := Complex.continuousOn_arg.comp
    (continuous_subtype_val.comp (continuous_id.div_const x)).continuousOn (fun _ h => h)
  continuousOn_invFun := (Circle.exp.continuous.mul_const x).continuousOn

lemma angle_mem_source (x : Circle) : x ∈ (angleChart x).source := by
  change (((x / x : Circle) : ℂ) ∈ Complex.slitPlane)
  simp

def torChart (x : Tor.{v}) : OpenPartialHomeomorph Tor.{v} E :=
  Homeomorph.ulift.toOpenPartialHomeomorph.trans
    ((OpenPartialHomeomorph.pi (fun i => angleChart (x i))).trans
      (PiLp.homeomorph 2 (fun _ : Fin 3 => ℝ)).symm.toOpenPartialHomeomorph)

lemma torChart_apply (x z : Tor.{v}) (i : Fin 3) :
    torChart x z i = Complex.arg ((z i / x i : Circle) : ℂ) := rfl

lemma torChart_symm_apply (x : Tor.{v}) (w : E) (i : Fin 3) :
    (torChart x).symm w i = Circle.exp (w i) * x i := rfl

lemma tor_source (x z : Tor.{v}) :
    z ∈ (torChart x).source ↔ ∀ i, z i ∈ (angleChart (x i)).source := by
  simp [torChart, OpenPartialHomeomorph.trans_source]
  rfl

lemma tor_mem_source (x : Tor.{v}) : x ∈ (torChart x).source := by
  exact (tor_source x x).mpr (fun i => angle_mem_source (x i))

lemma tor_mem_target (x : Tor.{v}) (w : E) :
    w ∈ (torChart x).target ↔ ∀ i, w i ∈ Ioo (-Real.pi) Real.pi := by
  simp [torChart, OpenPartialHomeomorph.trans_target, angleChart]
  rfl

lemma torChart_self (x : Tor.{v}) : torChart x x = 0 := by
  ext i
  simp [torChart_apply]

scoped instance torCharted : ChartedSpace E Tor.{v} where
  atlas := range torChart
  chartAt := torChart
  mem_chart_source := tor_mem_source
  chart_mem_atlas x := mem_range_self x

lemma change_eventually (x y : Tor.{v}) (w : E) (hw : w ∈ ((torChart x).symm.trans (torChart y)).source) :
    (((torChart y) ∘ (torChart x).symm) : E → E) =ᶠ[𝓝 w]
      (fun v : E => v - w + torChart y ((torChart x).symm w)) := by
  let t := torChart y ((torChart x).symm w)
  have ht : t ∈ (torChart y).target := by
    apply (torChart y).map_source
    rw [OpenPartialHomeomorph.trans_source] at hw
    exact hw.2
  have hcont : Continuous (fun v : E => v - w + t) :=
    (continuous_id.sub continuous_const).add continuous_const
  have hm : ∀ᶠ v : E in 𝓝 w, v - w + t ∈ (torChart y).target := by
    have hmem : w - w + t ∈ (torChart y).target := by simpa using ht
    exact (hcont.continuousAt (x := w)).preimage_mem_nhds ((torChart y).open_target.mem_nhds hmem)
  filter_upwards [hm] with v hv
  ext i
  have he : Circle.exp (t i) = (Circle.exp (w i) * x i) / y i := by
    rw [show t i = Complex.arg ((((torChart x).symm w i) / y i : Circle) : ℂ) from
      torChart_apply y ((torChart x).symm w) i, Circle.exp_arg, torChart_symm_apply]
  have he' : Circle.exp ((v - w + t) i) = (Circle.exp (v i) * x i) / y i := by
    change Circle.exp (v i - w i + t i) = _
    rw [Circle.exp_add, Circle.exp_sub, he]
    simp only [div_eq_mul_inv]
    group
  have hv' := (tor_mem_target y _).mp hv i
  change (torChart y ((torChart x).symm v)) i = (v - w + t) i
  rw [torChart_apply, torChart_symm_apply, ← he', Circle.arg_exp hv'.1 hv'.2.le]

scoped instance torManifold : IsManifold (𝓡 3) ∞ Tor.{v} := by
  apply isManifold_of_contDiffOn
  rintro _ _ ⟨x, rfl⟩ ⟨y, rfl⟩
  intro w hw
  have hw' : w ∈ ((torChart x).symm.trans (torChart y)).source := hw.1
  have H := change_eventually x y w hw'
  have hs : ContDiff ℝ ∞ (fun v : E => v - w + torChart y ((torChart x).symm w)) :=
    (contDiff_id.sub contDiff_const).add contDiff_const
  exact (hs.contDiffAt.congr_of_eventuallyEq H).contDiffWithinAt

lemma extChart_torChart (x : Tor.{v}) : ⇑(extChartAt (𝓡 3) x) = torChart x := rfl

lemma extChart_torChart_symm (x : Tor.{v}) : ⇑(extChartAt (𝓡 3) x).symm = (torChart x).symm := rfl

lemma extChart_target (x : Tor.{v}) : (extChartAt (𝓡 3) x).target = (torChart x).target := by simp [extChartAt]; rfl

lemma chart_inv_deriv (x : Tor.{v}) (w : E) (hw : w ∈ (torChart x).target) :
    mfderiv (𝓡 3) (𝓡 3) (extChartAt (𝓡 3) x).symm w = ContinuousLinearMap.id ℝ E := by
  let y := (torChart x).symm w
  have hw' : w ∈ ((torChart x).symm.trans (torChart y)).source := by
    rw [OpenPartialHomeomorph.trans_source]
    exact ⟨hw, tor_mem_source y⟩
  have he := change_eventually x y w hw'
  have hd : MDifferentiableAt (𝓡 3) (𝓡 3) (extChartAt (𝓡 3) x).symm w := by
    simpa only [ModelWithCorners.range_eq_univ, mdifferentiableWithinAt_univ] using
      (mdifferentiableWithinAt_extChartAt_symm (I := 𝓡 3) (x := x)
        (by rwa [extChart_target] : w ∈ (extChartAt (𝓡 3) x).target))
  rw [hd.mfderiv]
  simp only [writtenInExtChartAt, ModelWithCorners.range_eq_univ, fderivWithin_univ, mfld_simps]
  simp only [chartAt_self_eq, OpenPartialHomeomorph.refl_symm, OpenPartialHomeomorph.refl_apply, Function.comp_id]
  change fderiv ℝ ((torChart y) ∘ (torChart x).symm) w = _
  rw [he.fderiv_eq]
  exact (((hasFDerivAt_id w).sub_const w).add_const _).fderiv

lemma chart_deriv (x y : Tor.{v}) (hy : y ∈ (torChart x).source) :
    mfderiv (𝓡 3) (𝓡 3) (extChartAt (𝓡 3) x) y = ContinuousLinearMap.id ℝ E := by
  have hw := (torChart x).map_source hy
  have h := mfderivWithin_extChartAt_symm_comp_mfderiv_extChartAt' (I := 𝓡 3) (x := x)
    (y := y) (by rw [extChartAt_source]; exact hy)
  simp only [ModelWithCorners.range_eq_univ, mfderivWithin_univ] at h
  have hinv := chart_inv_deriv x (extChartAt (𝓡 3) x y) (by simpa only [extChart_torChart] using hw)
  ext v
  have hv := congrArg (fun f => f v) h
  change mfderiv (𝓡 3) (𝓡 3) (extChartAt (𝓡 3) x).symm (extChartAt (𝓡 3) x y)
    (mfderiv (𝓡 3) (𝓡 3) (extChartAt (𝓡 3) x) y v) = v at hv
  exact (congrArg (fun f => f (mfderiv (𝓡 3) (𝓡 3) (extChartAt (𝓡 3) x) y v)) hinv).symm.trans hv

abbrev basis (i : Fin 3) : E := EuclideanSpace.basisFun (Fin 3) ℝ i

@[simp] lemma basis_coord (i j : Fin 3) :
    (basis i) j = if i = j then 1 else 0 := by
  simp [EuclideanSpace.basisFun_apply, EuclideanSpace.single_apply, eq_comm]

@[simp] lemma c_angular (w : E) (i : Fin 3) : c (angular.{v} w) i = Real.cos (w i) :=
  Complex.exp_ofReal_mul_I_re _

@[simp] lemma s_angular (w : E) (i : Fin 3) : s (angular.{v} w) i = Real.sin (w i) :=
  Complex.exp_ofReal_mul_I_im _

lemma contDiff_coord (i : Fin 3) :
    ContDiff ℝ ∞ (fun w : E => w i) :=
  (PiLp.proj (p := 2) (𝕜 := ℝ) (β := fun _ : Fin 3 => ℝ) i).contDiff

lemma differentiableAt_coord (i : Fin 3) (w : E) :
    DifferentiableAt ℝ (fun w : E => w i) w :=
  ((contDiff_coord i).differentiable (by simp)).differentiableAt

lemma fderiv_coord (w : E) (i : Fin 3) :
    fderiv ℝ (fun v : E => v i) w = PiLp.proj (p := 2) (𝕜 := ℝ) (fun _ : Fin 3 => ℝ) i :=
  (PiLp.proj (p := 2) (𝕜 := ℝ) (β := fun _ : Fin 3 => ℝ) i).hasFDerivAt.fderiv

lemma fderiv_cos_coord (w : E) (i : Fin 3) :
    fderiv ℝ (fun v : E => Real.cos (v i)) w =
      -Real.sin (w i) • PiLp.proj (p := 2) (𝕜 := ℝ) (fun _ : Fin 3 => ℝ) i := by
  exact ((Real.hasDerivAt_cos (w i)).comp_hasFDerivAt w
    (PiLp.proj (p := 2) (𝕜 := ℝ) (β := fun _ : Fin 3 => ℝ) i).hasFDerivAt).fderiv

lemma fderiv_sin_coord (w : E) (i : Fin 3) :
    fderiv ℝ (fun v : E => Real.sin (v i)) w =
      Real.cos (w i) • PiLp.proj (p := 2) (𝕜 := ℝ) (fun _ : Fin 3 => ℝ) i := by
  exact ((Real.hasDerivAt_sin (w i)).comp_hasFDerivAt w
    (PiLp.proj (p := 2) (𝕜 := ℝ) (β := fun _ : Fin 3 => ℝ) i).hasFDerivAt).fderiv

lemma contDiff_u : ContDiff ℝ ∞ u.{v} := by
  have hcoord := contDiff_coord
  unfold u
  simp only [offset, c_angular, s_angular, div_eq_mul_inv]
  fun_prop

lemma fderiv_u (w : E) (i : Fin 3) :
    fderiv ℝ u.{v} w (basis i) = d (angular.{v} w) i := by
  have hcoord := differentiableAt_coord
  unfold u
  simp only [offset, c_angular, s_angular, div_eq_mul_inv]
  simp (discharger := (fun_prop (maxSteps := 2000))) only [fderiv_fun_add, fderiv_fun_sub, fderiv_fun_mul, fderiv_fun_neg,
    fderiv_const, fderiv_coord, fderiv_cos_coord, fderiv_sin_coord,
    ContinuousLinearMap.add_apply, ContinuousLinearMap.sub_apply,
    ContinuousLinearMap.neg_apply, ContinuousLinearMap.zero_apply,
    ContinuousLinearMap.smul_apply, smul_eq_mul, PiLp.proj_apply, basis_coord]
  fin_cases i <;> norm_num [d, dt, ax, ay, Fin.ext_iff] <;> ring

lemma fderiv_u_zero : fderiv ℝ u.{v} 0 = 0 := by
  have h : (fderiv ℝ u.{v} 0).toLinearMap = (0 : E →L[ℝ] ℝ).toLinearMap := by
    apply (EuclideanSpace.basisFun (Fin 3) ℝ).toBasis.ext
    intro i
    change fderiv ℝ u.{v} 0 (basis i) = 0
    rw [fderiv_u]
    fin_cases i <;> norm_num [d, dt, ax, ay]
  exact ContinuousLinearMap.ext fun v => LinearMap.congr_fun h v

lemma flux_divergence (w : E) :
    ∑ i, fderiv ℝ (fun v : E => flux (angular.{v} v) i) w (basis i) = 0 := by
  have hcoord := differentiableAt_coord
  have hf0 (v : E) :
      flux (angular.{v} v) 0 = dt (angular.{v} v) + kx (angular.{v} v) * s (angular.{v} v) 1 ^ 2 +
        ky (angular.{v} v) * s (angular.{v} v) 2 ^ 2 := rfl
  have hf1 (v : E) : flux (angular.{v} v) 1 = vx (angular.{v} v) * s (angular.{v} v) 1 := rfl
  have hf2 (v : E) : flux (angular.{v} v) 2 = vy (angular.{v} v) * s (angular.{v} v) 2 := rfl
  simp only [Fin.sum_univ_three, hf0, hf1, hf2, dt, kx, ky, vx, vy,
    c_angular, s_angular, pow_two, div_eq_mul_inv]
  simp (discharger := (fun_prop (maxSteps := 2000))) only [fderiv_fun_add, fderiv_fun_sub, fderiv_fun_mul, fderiv_fun_neg,
    fderiv_const, fderiv_coord, fderiv_cos_coord, fderiv_sin_coord,
    ContinuousLinearMap.add_apply, ContinuousLinearMap.sub_apply,
    ContinuousLinearMap.neg_apply, ContinuousLinearMap.zero_apply,
    ContinuousLinearMap.smul_apply, smul_eq_mul, PiLp.proj_apply, basis_coord]
  norm_num [Fin.ext_iff]
  linear_combination
    (Real.cos (w 0) - Real.sin (w 0) / 4) * (Real.sin_sq_add_cos_sq (w 1)) +
    (-Real.cos (w 0) - Real.sin (w 0) / 4) * (Real.sin_sq_add_cos_sq (w 2))

lemma fderiv_translate {f : E → ℝ} {v a : E} (hf : DifferentiableAt ℝ f (v + a)) :
    fderiv ℝ (fun w => f (w + a)) v = fderiv ℝ f (v + a) := by
  simpa [Function.comp_def] using (hf.hasFDerivAt.comp v ((hasFDerivAt_id v).add_const a)).fderiv

abbrev coord (i : Fin 3) : E →L[ℝ] ℝ :=
  PiLp.proj (p := 2) (𝕜 := ℝ) (fun _ : Fin 3 => ℝ) i

def bilinear (A : Matrix (Fin 3) (Fin 3) ℝ) : E →L[ℝ] E →L[ℝ] ℝ :=
  ∑ i, ∑ j, A i j • ((coord i).smulRight (coord j))

lemma bilinear_apply (A : Matrix (Fin 3) (Fin 3) ℝ) (v w : E) :
    bilinear A v w = v.ofLp ⬝ᵥ (A *ᵥ w.ofLp) := by
  simp only [bilinear, ContinuousLinearMap.sum_apply, ContinuousLinearMap.smul_apply,
    ContinuousLinearMap.smulRight_apply, smul_eq_mul, PiLp.proj_apply, dotProduct, Matrix.mulVec,
    Finset.mul_sum]
  congr 1
  funext i
  congr 1
  funext j
  ring

lemma bilinear_basis (A : Matrix (Fin 3) (Fin 3) ℝ) (i j : Fin 3) :
    bilinear A (basis i) (basis j) = A i j := by
  classical
  simp [bilinear, EuclideanSpace.basisFun_apply, EuclideanSpace.single_apply, eq_comm]

lemma bilinear_bounded (A : Matrix (Fin 3) (Fin 3) ℝ) (hA : A.PosDef) :
    Bornology.IsVonNBounded ℝ {v : E | bilinear A v v < 1} := by
  let Q : E → ℝ := fun v => bilinear A v v
  have hc : Continuous Q := (bilinear A).continuous.clm_apply continuous_id
  have hpos (v : E) (hv : v ≠ 0) : 0 < Q v := by
    have hv' : v.ofLp ≠ 0 := by simpa using hv
    simpa [Q, bilinear_apply, star_trivial] using hA.dotProduct_mulVec_pos hv'
  obtain ⟨ε, hε, hlow⟩ := (isCompact_sphere (0 : E) 1).exists_forall_le'
    hc.continuousOn (fun v hv => hpos v (by
      intro e
      simp [e] at hv))
  rw [NormedSpace.isVonNBounded_iff']
  refine ⟨Real.sqrt (1 / ε), fun v hv => ?_⟩
  by_cases hz : v = 0
  · simp [hz, Real.sqrt_nonneg]
  have hvn := norm_pos_iff.mpr hz
  have he : ‖v‖⁻¹ • v ∈ Metric.sphere (0 : E) 1 := by
    rw [Metric.mem_sphere, dist_zero_right, norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr hvn.le),
      inv_mul_cancel₀ hvn.ne']
  have hh := hlow _ he
  change ε ≤ bilinear A (‖v‖⁻¹ • v) (‖v‖⁻¹ • v) at hh
  simp only [map_smul, ContinuousLinearMap.smul_apply, smul_eq_mul] at hh
  have hq : ε * ‖v‖ ^ 2 ≤ bilinear A v v := by
    rw [← le_div_iff₀ (by positivity : 0 < ‖v‖ ^ 2)]
    simpa [div_eq_mul_inv, pow_two, mul_assoc, mul_left_comm, mul_comm] using hh
  apply Real.le_sqrt_of_sq_le
  exact (le_div_iff₀ hε).mpr (by linarith [show bilinear A v v < 1 from hv])

lemma adjugate_posDef (A : Matrix (Fin 3) (Fin 3) ℝ) (hA : A.PosDef) :
    A.adjugate.PosDef := by
  have h : A.det • A⁻¹ = A.adjugate := by
    rw [Matrix.inv_def, Ring.inverse_eq_inv, smul_smul, mul_inv_cancel₀ hA.det_pos.ne', one_smul]
  rw [← h]
  exact hA.inv.smul hA.det_pos

lemma adjugate_density (A : Matrix (Fin 3) (Fin 3) ℝ) (hA : A.PosDef) :
    Real.sqrt A.adjugate.det • A.adjugate⁻¹ = A := by
  have hunit : IsUnit A.det := isUnit_iff_ne_zero.mpr hA.det_pos.ne'
  rw [Matrix.det_adjugate, show Fintype.card (Fin 3) - 1 = 2 by decide, Real.sqrt_sq hA.det_pos.le,
    Matrix.inv_adjugate A hunit, Units.smul_def, smul_smul]
  have hval : (↑hunit.unit : ℝ) = A.det := hunit.unit_spec
  have hm : A.det * (↑hunit.unit⁻¹ : ℝ) = 1 := by
    calc
      A.det * (↑hunit.unit⁻¹ : ℝ) = (↑hunit.unit : ℝ) * ↑hunit.unit⁻¹ :=
        congrArg (fun t : ℝ => t * (↑hunit.unit⁻¹ : ℝ)) hval.symm
      _ = 1 := hunit.unit.mul_inv
  rw [hm, one_smul]

set_option synthInstance.maxHeartbeats 200000 in
lemma mod_metric_contDiff (G : Tor.{v} → Matrix (Fin 3) (Fin 3) ℝ)
    (hG : ∀ x i j, ContDiff ℝ ∞ (fun w : E => G ((torChart x).symm w) i j)) :
    ContMDiff (𝓡 3) 𝓘(ℝ, E →L[ℝ] E →L[ℝ] ℝ) ∞ (fun x => bilinear (G x)) := by
  intro x
  rw [contMDiffAt_iff_source_of_mem_source (show x ∈ (chartAt E x).source from tor_mem_source x),
    ModelWithCorners.range_eq_univ, contMDiffWithinAt_univ, contMDiffAt_iff_contDiffAt,
    extChart_torChart_symm]
  apply ContDiff.contDiffAt
  simp only [Function.comp_apply, bilinear]
  refine ContDiff.sum (fun i _ => ContDiff.sum (fun j _ => ?_))
  first
  | exact (hG x i j).smul_const ((coord i).smulRight (coord j))
  | apply ContDiff.smul_const
    exact hG x i j
  | let L : ℝ →L[ℝ] (E →L[ℝ] E →L[ℝ] ℝ) :=
      (ContinuousLinearMap.id ℝ ℝ).smulRight ((coord i).smulRight (coord j))
    change ContDiff ℝ ∞ (L ∘ fun w : E => G ((torChart x).symm w) i j)
    exact (ContinuousLinearMap.contDiff (𝕜 := ℝ) (E := ℝ)
      (F := E →L[ℝ] E →L[ℝ] ℝ) L).comp (hG x i j)

lemma metric_coordinates (G : Tor.{v} → Matrix (Fin 3) (Fin 3) ℝ) (x y : Tor.{v})
    (hy : y ∈ (torChart x).source) :
    ContinuousLinearMap.inCoordinates E (TangentSpace (𝓡 3))
      (E →L[ℝ] ℝ) (fun y : Tor.{v} => TangentSpace (𝓡 3) y →L[ℝ] Bundle.Trivial Tor.{v} ℝ y)
      x y x y (bilinear (G y)) = bilinear (G y) := by
  have hy' : y ∈ (trivializationAt E (TangentSpace (𝓡 3)) x).baseSet := by
    change y ∈ (chartAt E x).source
    exact hy
  have hs := TangentBundle.symmL_trivializationAt (I := 𝓡 3) (x₀ := x) (x := y)
    (show y ∈ (chartAt E x).source from hy)
  simp only [ModelWithCorners.range_eq_univ, mfderivWithin_univ] at hs
  have hw : extChartAt (𝓡 3) x y ∈ (torChart x).target := (torChart x).map_source hy
  have hi := chart_inv_deriv x _ hw
  have hsymm (v : E) : (trivializationAt E (TangentSpace (𝓡 3)) x).symm y v = v := by
    have hv := congrArg (fun f : E →L[ℝ] E => f v) (hs.trans hi)
    exact (Trivialization.symmL_apply (R := ℝ) _ hy' v).symm.trans hv
  ext v w
  have hr := inCoordinates_apply_eq₂ (𝕜 := ℝ) (F₃ := ℝ) (E₃ := Bundle.Trivial Tor.{v} ℝ)
    (ϕ := (show TangentSpace (𝓡 3) y →L[ℝ] TangentSpace (𝓡 3) y →L[ℝ] Bundle.Trivial Tor.{v} ℝ y
      from bilinear (G y))) (v := v) (w := w) hy' hy' (Set.mem_univ y)
  refine hr.trans ?_
  simp only [hsymm, Bundle.Trivial.fiberBundle_trivializationAt', Bundle.Trivial.linearMapAt_trivialization,
    LinearMap.id_coe, id_eq]
  rfl

def mkMetric (G : Tor.{v} → Matrix (Fin 3) (Fin 3) ℝ) (hP : ∀ z, (G z).PosDef)
    (hG : ∀ x i j, ContDiff ℝ ∞ (fun w : E => G ((torChart x).symm w) i j)) :
    Metric (M := Tor.{v}) where
  inner z := bilinear (G z)
  symm z v w := by
    change bilinear (G z) (show E from v) (show E from w) =
      bilinear (G z) (show E from w) (show E from v)
    rw [bilinear_apply, bilinear_apply]
    have h := (hP z).isHermitian
    rw [Matrix.isHermitian_iff_isSymm] at h
    simpa only [h.eq] using (Matrix.dotProduct_transpose_mulVec (G z)
      (show E from v).ofLp (show E from w).ofLp)
  pos z v hv := by
    let v' : E := v
    have hv' : v'.ofLp ≠ 0 := fun h => hv ((WithLp.ofLp_eq_zero (x := v')).mp h)
    change 0 < bilinear (G z) v' v'
    rw [bilinear_apply]
    simpa only [star_trivial] using (hP z).dotProduct_mulVec_pos hv'
  isVonNBounded z := bilinear_bounded _ (hP z)
  contMDiff x := by
    apply (contMDiffAt_hom_bundle _).mpr
    refine ⟨contMDiffAt_id, ?_⟩
    apply (mod_metric_contDiff G hG x).congr_of_eventuallyEq
    filter_upwards [(torChart x).open_source.mem_nhds (tor_mem_source x)] with y hy
    exact metric_coordinates G x y hy

abbrev E1 := EuclideanSpace ℝ (Fin 1)
abbrev E2 := EuclideanSpace ℝ (Fin 2)

def oneCoord : E1 ≃L[ℝ] ℝ := PiLp.equivOfUnique 2 ℝ (fun _ : Fin 1 => ℝ)

def splitCoords : E ≃L[ℝ] E1 × E2 :=
  (PiLp.continuousLinearEquiv 2 ℝ (fun _ : Fin 3 => ℝ)).trans
    (((LinearEquiv.piCongrLeft ℝ (fun _ : Option (Fin 2) => ℝ) (finSuccEquiv 2)) ≪≫ₗ
      LinearEquiv.piOptionEquivProd _).toContinuousLinearEquiv.trans
      (oneCoord.symm.prodCongr (PiLp.continuousLinearEquiv 2 ℝ (fun _ : Fin 2 => ℝ)).symm))

lemma splitCoords_fst (w : E) : (splitCoords w).1 = oneCoord.symm (w 0) := by
  rfl

def circleChart (x : Circle) : OpenPartialHomeomorph Circle E1 :=
  (angleChart x).trans oneCoord.symm.toHomeomorph.toOpenPartialHomeomorph

lemma circleChart_source (x : Circle) : (circleChart x).source = (angleChart x).source := by
  simp [circleChart, OpenPartialHomeomorph.trans_source]

lemma circleChart_mem_atlas (x : Circle) :
    circleChart x ∈ IsManifold.maximalAtlas (𝓡 1) ∞ Circle := by
  apply OpenPartialHomeomorph.mem_maximalAtlas_of_contMDiffOn
  · intro z hz
    rw [circleChart_source] at hz
    have hslit : (((z / x : Circle) : ℂ)) ∈ Complex.slitPlane := hz
    have hlog : ContDiffAt ℝ ∞ Complex.log ((z / x : Circle) : ℂ) :=
      (Complex.contDiffAt_log (n := ∞) hslit).restrict_scalars ℝ
    have harg : ContDiffAt ℝ ∞ Complex.arg ((z / x : Circle) : ℂ) := by
      have h := Complex.imCLM.contDiff.contDiffAt.comp _ hlog
      have heq : (⇑Complex.imCLM ∘ Complex.log) = Complex.arg := by
        funext a
        exact Complex.log_im a
      rwa [heq] at h
    letI : Fact (Module.finrank ℝ ℂ = 1 + 1) := ⟨Complex.finrank_real_complex⟩
    have hd : ContMDiffAt (𝓡 1) 𝓘(ℝ, ℂ) ∞ (fun y : Circle => (y : ℂ) / (x : ℂ)) z :=
      ((show ContDiff ℝ ∞ (fun y : ℂ => y / (x : ℂ)) by rw [show (fun y : ℂ => y / (x : ℂ)) =
        (fun y : ℂ => y * (x : ℂ)⁻¹) by simp [div_eq_mul_inv]]; fun_prop).contMDiff.comp
        (contMDiff_coe_sphere (n := 1) (m := ∞))) z
    exact ((oneCoord.symm.contDiff.contMDiff.contMDiffAt (x := Complex.arg ((z / x : Circle) : ℂ))).comp z
      (harg.contMDiffAt.comp z hd)).contMDiffWithinAt
  · have hv : ContMDiff 𝓘(ℝ, E1) (𝓡 1) ∞ (fun w : E1 => Circle.exp (oneCoord w) * x) :=
      (contMDiff_circleExp.comp oneCoord.contDiff.contMDiff).mul contMDiff_const
    exact hv.contMDiffOn

def p : C(Tor.{v}, Circle) := ⟨fun z => z 0, continuous_tor_apply 0⟩

lemma p_surjective : Surjective p.{v} := fun x => ⟨⟨fun _ => x⟩, rfl⟩

lemma p_submersion : Manifold.IsSubmersion (𝓡 3) (𝓡 1) ∞ p.{v} := by
  refine ⟨E2, inferInstance, inferInstance, fun x => ?_⟩
  apply Manifold.IsSubmersionAtOfComplement.mk_of_charts splitCoords (torChart x) (circleChart (x 0))
  · exact tor_mem_source x
  · rw [circleChart_source]
    exact angle_mem_source (x 0)
  · exact IsManifold.chart_mem_maximalAtlas (I := 𝓡 3) x
  · exact circleChart_mem_atlas _
  · intro z hz
    rw [Set.mem_preimage, circleChart_source]
    exact (tor_source x z).mp hz 0
  · intro w hw
    have hw' : w ∈ (torChart x).target := by simpa [OpenPartialHomeomorph.extend_target, mfld_simps] using hw
    have hi := (tor_mem_target x w).mp hw' 0
    change oneCoord.symm (Complex.arg ((((torChart x).symm w 0 / x 0 : Circle) : ℂ))) =
      (splitCoords w).1
    rw [splitCoords_fst]
    apply congrArg oneCoord.symm
    have hm : ((torChart x).symm w 0) / x 0 = Circle.exp (w 0) := by
      rw [torChart_symm_apply, mul_div_cancel_right]
    rw [hm, Circle.arg_exp hi.1 hi.2.le]

lemma continuous_offset : Continuous offset.{v} := by
  have hc := continuous_c.{v}
  have hs := continuous_s.{v}
  unfold offset
  fun_prop

def phi : C(Tor.{v}, Circle) :=
  ⟨fun z => z 0 * Circle.exp (offset z),
    (continuous_tor_apply 0).mul (Circle.exp.continuous.comp (continuous_offset.{v}))⟩

lemma p_homotopic_phi : ContinuousMap.Homotopic p.{v} phi.{v} := by
  refine ⟨{ toContinuousMap := ⟨fun q => q.2 0 * Circle.exp ((q.1 : ℝ) * offset q.2), ?_⟩
            map_zero_left := ?_, map_one_left := ?_ }⟩
  · exact ((continuous_tor_apply 0).comp continuous_snd).mul (Circle.exp.continuous.comp
      (continuous_subtype_val.comp continuous_fst |>.mul (continuous_offset.{v}.comp continuous_snd)))
  · intro x
    simp [p]
  · intro x
    simp [phi]

def angles (x : Tor.{v}) : E := WithLp.toLp 2 (fun i => Complex.arg (x i : ℂ))

lemma translate_angular (x : Tor.{v}) (w : E) :
    angular.{v} (w + angles x) = (torChart x).symm w := by
  apply ULift.down_injective
  funext i
  change (angular.{v} (w + angles x)) i = ((torChart x).symm w) i
  rw [torChart_symm_apply]
  change Circle.exp (w i + Complex.arg (x i : ℂ)) = _
  rw [Circle.exp_add, Circle.exp_arg]

lemma phi_lift (x : Tor.{v}) (w : E) :
    Circle.exp (u.{v} (w + angles x)) = phi.{v} ((torChart x).symm w) := by
  unfold u
  rw [Circle.exp_add, translate_angular]
  congr 1
  rw [torChart_symm_apply]
  change Circle.exp (w 0 + Complex.arg (x 0 : ℂ)) = _
  rw [Circle.exp_add, Circle.exp_arg]

lemma phi_critical : MDifferentiableAt (𝓡 3) (𝓡 1) phi.{v} 1 ∧
    mfderiv (𝓡 3) (𝓡 1) phi.{v} 1 = 0 := by
  let g : E → Circle := phi.{v} ∘ (torChart 1).symm
  have hl : g = Circle.exp ∘ u.{v} := by
    have ha : angles (1 : Tor.{v}) = 0 := by
      ext i
      change Complex.arg (1 : ℂ) = 0
      exact Complex.arg_one
    funext w
    simpa [g, ha] using (phi_lift.{v} 1 w).symm
  have hdu : DifferentiableAt ℝ u.{v} 0 := (contDiff_u.differentiable (by simp)).differentiableAt
  have hdexp := (contMDiff_circleExp (m := ∞) (u.{v} 0)).mdifferentiableAt (by simp)
  have hdg : MDifferentiableAt (𝓡 3) (𝓡 1) g 0 := by
    rw [hl]
    exact hdexp.comp 0 hdu.mdifferentiableAt
  have hg0 : mfderiv (𝓡 3) (𝓡 1) g 0 = 0 := by
    rw [hl, mfderiv_comp 0 hdexp hdu.mdifferentiableAt, mfderiv_eq_fderiv, fderiv_u_zero.{v}]
    apply ContinuousLinearMap.ext
    intro v
    exact map_zero (mfderiv 𝓘(ℝ, ℝ) (𝓡 1) Circle.exp (u.{v} 0))
  let e := extChartAt (𝓡 3) (1 : Tor.{v})
  have he0 : e 1 = 0 := torChart_self _
  have he : MDifferentiableAt (𝓡 3) (𝓡 3) e 1 := (contMDiffAt_extChartAt (I := 𝓡 3) (n := ∞) (x := (1 : Tor.{v}))).mdifferentiableAt (by simp)
  have hd : MDifferentiableAt (𝓡 3) (𝓡 1) (g ∘ e) 1 := by
    exact (show MDifferentiableAt (𝓡 3) (𝓡 1) g (e 1) from he0.symm ▸ hdg).comp 1 he
  have hge : (phi.{v} : Tor.{v} → Circle) =ᶠ[𝓝 1] (g ∘ e) := by
    filter_upwards [(torChart (1 : Tor.{v})).open_source.mem_nhds (tor_mem_source 1)] with y hy
    change phi.{v} y = phi.{v} ((torChart 1).symm ((torChart 1) y))
    rw [(torChart 1).left_inv hy]
  refine ⟨hd.congr_of_eventuallyEq hge, ?_⟩
  rw [hge.mfderiv_eq, mfderiv_comp 1 (by rwa [he0]) he]
  have hh (v : E) (hv : v = 0) : mfderiv (𝓡 3) (𝓡 1) g v = 0 := by
    subst v
    exact hg0
  simp only [hh _ he0, ContinuousLinearMap.zero_comp]
  rfl

lemma phi_not_submersion : ¬ Manifold.IsSubmersion (𝓡 3) (𝓡 1) ∞ phi.{v} := by
  intro hf
  let h := hf.isSubmersionAt (1 : Tor.{v})
  let e := h.domChart.extend (𝓡 3)
  let e' := h.codChart.extend (𝓡 1)
  let w := e 1
  have hm : w ∈ e.target := e.map_source (by simpa [e] using h.mem_domChart_source)
  have hopen : IsOpen e.target := h.domChart.isOpen_extend_target
  have he : MDifferentiableAt (𝓡 3) (𝓡 3) e.symm w := by
    apply ContMDiffAt.mdifferentiableAt _ (by simp : (∞ : ℕ∞ω) ≠ 0)
    apply ContMDiffOn.contMDiffAt _ (hopen.mem_nhds hm)
    simpa only [e, OpenPartialHomeomorph.extend_target'] using contMDiffOn_extend_symm h.domChart_mem_maximalAtlas
  have hew : e.symm w = 1 := e.left_inv (by simpa [e] using h.mem_domChart_source)
  have hd : MDifferentiableAt (𝓡 3) (𝓡 1) phi.{v} (e.symm w) := hew ▸ phi_critical.1
  have he' : MDifferentiableAt (𝓡 1) (𝓡 1) e' ((phi.{v} ∘ e.symm) w) := by
    rw [Function.comp_apply, hew]
    exact (h.codChart.contMDiffAt_extend h.codChart_mem_maximalAtlas h.mem_codChart_source).mdifferentiableAt (by simp)
  have heq : (e' ∘ phi.{v} ∘ e.symm) =ᶠ[𝓝 w] (Prod.fst ∘ h.equiv) :=
    Filter.eventuallyEq_of_mem (hopen.mem_nhds hm) h.writtenInCharts
  have hzero : fderiv ℝ (e' ∘ phi.{v} ∘ e.symm) w = 0 := by
    rw [← mfderiv_eq_fderiv, mfderiv_comp w he' (hd.comp w he), mfderiv_comp w hd he]
    have hh (z : Tor.{v}) (hz : z = 1) : mfderiv (𝓡 3) (𝓡 1) phi.{v} z = 0 := by
      subst z
      exact phi_critical.2
    rw [hh _ hew, ContinuousLinearMap.zero_comp, ContinuousLinearMap.comp_zero]
    rfl
  let L : E →L[ℝ] E1 := (ContinuousLinearMap.fst ℝ E1 h.complement).comp h.equiv.toContinuousLinearMap
  have hL : fderiv ℝ (Prod.fst ∘ h.equiv) w = L := L.hasFDerivAt.fderiv
  rw [heq.fderiv_eq, hL] at hzero
  have hv := congrArg (fun f : E →L[ℝ] E1 => f (h.equiv.symm (oneCoord.symm 1, 0))) hzero
  have : oneCoord.symm 1 = 0 := by simpa [L] using hv
  exact one_ne_zero (oneCoord.symm.injective (by simpa using this))

def conductivity (K : ℝ) (z : Tor.{v}) : Matrix (Fin 3) (Fin 3) ℝ := raw z + K • perp (d z)

lemma smooth_d (i : Fin 3) :
    ContDiff ℝ ∞ (fun w : E => d (angular.{v} w) i) := by
  have hcoord := contDiff_coord
  fin_cases i <;> simp [d, dt, ax, ay] <;> fun_prop

lemma smooth_ax : ContDiff ℝ ∞ (fun w : E => ax (angular.{v} w)) := by
  have hcoord := contDiff_coord
  simp only [ax, s_angular]
  fun_prop

lemma smooth_ay : ContDiff ℝ ∞ (fun w : E => ay (angular.{v} w)) := by
  have hcoord := contDiff_coord
  simp only [ay, s_angular]
  fun_prop

lemma smooth_raw (i j : Fin 3) :
    ContDiff ℝ ∞ (fun w : E => raw (angular.{v} w) i j) := by
  have haxs := smooth_ax.{v}
  have hays := smooth_ay.{v}
  have hcoord := contDiff_coord
  have hax : ∀ w : E, ax (angular.{v} w) ≠ 0 := fun w => (ax_pos (angular.{v} w)).ne'
  have hay : ∀ w : E, ay (angular.{v} w) ≠ 0 := fun w => (ay_neg (angular.{v} w)).ne
  fin_cases i <;> fin_cases j <;> simp [raw, dt, kx, ky, vx, vy] <;>
    fun_prop (discharger := first | assumption | exact hax _ | exact hay _ | positivity)

lemma smooth_conductivity (K : ℝ) (i j : Fin 3) :
    ContDiff ℝ ∞ (fun w : E => conductivity K (angular.{v} w) i j) := by
  have hd := smooth_d.{v}
  have hperp : ContDiff ℝ ∞ (fun w : E =>
      (∑ k, d (angular.{v} w) k * d (angular.{v} w) k) * (1 : Matrix (Fin 3) (Fin 3) ℝ) i j -
        d (angular.{v} w) i * d (angular.{v} w) j) := by fun_prop
  exact (smooth_raw.{v} i j).add (contDiff_const.mul hperp)

lemma smooth_metric_matrix (K : ℝ) (x : Tor.{v}) (i j : Fin 3) :
    ContDiff ℝ ∞ (fun w : E => (conductivity K ((torChart x).symm w)).adjugate i j) := by
  simp only [← translate_angular, Matrix.adjugate_fin_succ_eq_det_submatrix, Matrix.det_fin_two,
    Matrix.submatrix_apply]
  have hc (i j : Fin 3) : ContDiff ℝ ∞
      (fun w : E => conductivity K (angular.{v} (w + angles x)) i j) :=
    (smooth_conductivity.{v} K i j).comp (contDiff_id.add contDiff_const)
  exact contDiff_const.mul (((hc _ _).mul (hc _ _)).sub ((hc _ _).mul (hc _ _)))

def counterMetric (K : ℝ) (hK : ∀ z : Tor.{v}, (conductivity K z).PosDef) : Metric (M := Tor.{v}) :=
  mkMetric _ (fun z => adjugate_posDef _ (hK z)) (smooth_metric_matrix K)

lemma counterMetric_coordinates (K : ℝ) (hK : ∀ z : Tor.{v}, (conductivity K z).PosDef)
    (x : Tor.{v}) (w : E) (hw : w ∈ (torChart x).target) :
    coordinateMetric (counterMetric K hK) x w = (conductivity K ((torChart x).symm w)).adjugate := by
  ext i j
  unfold coordinateMetric
  have h := chart_inv_deriv x w hw
  change bilinear (conductivity K ((torChart x).symm w)).adjugate
    ((mfderiv (𝓡 3) (𝓡 3) (extChartAt (𝓡 3) x).symm w) (basis i))
    ((mfderiv (𝓡 3) (𝓡 3) (extChartAt (𝓡 3) x).symm w) (basis j)) = _
  rw [h]
  exact bilinear_basis _ i j

lemma contDiff_flux (i : Fin 3) : ContDiff ℝ ∞ (fun w : E => flux (angular.{v} w) i) := by
  have hcoord := contDiff_coord
  fin_cases i <;> simp [flux, dt, vx, vy, kx, ky] <;> fun_prop

lemma counterMetric_harmonic (K : ℝ) (hK : ∀ z : Tor.{v}, (conductivity K z).PosDef)
    (hflux : ∀ z : Tor.{v}, conductivity K z *ᵥ d z = flux z) :
    Harmonic (counterMetric K hK) phi.{v} := by
  intro x
  let U := (torChart x).target
  let a := angles x
  let lift : E → ℝ := fun w => u.{v} (w + a)
  let G := coordinateMetric (counterMetric K hK) x
  have ho : IsOpen U := (torChart x).open_target
  have hx : extChartAt (𝓡 3) x x ∈ U := (torChart x).map_source (tor_mem_source x)
  have hd : Differentiable ℝ u.{v} := contDiff_u.differentiable (by simp)
  refine ⟨U, lift, ho, hx, (by rw [extChart_target]),
    (contDiff_u.comp (contDiff_id.add contDiff_const)).contDiffOn, (fun w _ => phi_lift.{v} x w), ?_⟩
  change ∑ i, fderiv ℝ (fun w => Real.sqrt (G w).det * (∑ j, ((G w)⁻¹) i j *
    fderiv ℝ lift w (basis j))) (extChartAt (𝓡 3) x x) (basis i) = 0
  have he (i : Fin 3) : (fun w => Real.sqrt (G w).det * (∑ j, ((G w)⁻¹) i j *
      fderiv ℝ lift w (basis j))) =ᶠ[𝓝 (extChartAt (𝓡 3) x x)] (fun w => flux (angular.{v} (w + a)) i) := by
    filter_upwards [ho.mem_nhds hx] with w hw
    rw [show fderiv ℝ lift w = fderiv ℝ u.{v} (w + a) from fderiv_translate (hd (w + a)),
      show G w = (conductivity K ((torChart x).symm w)).adjugate from counterMetric_coordinates K hK x w hw,
      ← translate_angular]
    simp only [fderiv_u.{v}]
    have h := adjugate_density (conductivity K (angular.{v} (w + a))) (hK _)
    have hl := congrArg (fun A : Matrix (Fin 3) (Fin 3) ℝ => (A *ᵥ d (angular.{v} (w + a))) i) h
    rw [Matrix.smul_mulVec, hflux] at hl
    simpa only [ Pi.smul_apply, smul_eq_mul, Matrix.mulVec, dotProduct] using hl
  calc
    _ = ∑ i, fderiv ℝ (fun v : E => flux (angular.{v} v) i) (extChartAt (𝓡 3) x x + a) (basis i) := by
      apply Finset.sum_congr rfl
      intro i _
      rw [(he i).fderiv_eq, fderiv_translate ((contDiff_flux.{v} i).differentiable (by simp) _)]
    _ = 0 := flux_divergence.{v} _


end
end Counterexample

open scoped Counterexample in
open Counterexample in
theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_268675.main) := by
  intro h
  obtain ⟨K, _, hK⟩ := exists_conductivity
  let hp : ∀ z : Tor, (conductivity K z).PosDef := fun z => (hK z).1
  let hf : ∀ z : Tor, conductivity K z *ᵥ d z = flux z := fun z => (hK z).2
  exact phi_not_submersion
    ((h (M := Tor) (counterMetric K hp) p phi ⟨p_surjective, p_submersion⟩
      p_homotopic_phi (counterMetric_harmonic K hp hf)).2)
