import OMAReductions.R_erdos_132_R1_H1_R2_H3_R1_H2_R1_H1_R1

/- A regular hexagon and its centre admit squared distances 1, 3 and 4.
If at most one vertex sees a new distance, two opposite pairs still use
only those three values. Their projections determine the squared radius.
The only noncentral possibilities coincide with a vertex of the third pair. -/


namespace IrisHex

def Old (x : ℝ) : Prop := x = 1 ∨ x = 3 ∨ x = 4

lemma impossible (r a b : ℝ) (hr : 0 < r)
    (h : 3 * r = a ^ 2 + b ^ 2 - a * b)
    (h1 : Old (r + 1 - a)) (h2 : Old (r + 1 + a))
    (h3 : Old (r + 1 - b)) (h4 : Old (r + 1 + b))
    (hp : 0 < r + 1 - (b - a)) (hm : 0 < r + 1 + (b - a)) : False := by
  rcases h1 with h1 | h1 | h1 <;>
    rcases h2 with h2 | h2 | h2 <;>
      rcases h3 with h3 | h3 | h3 <;>
        rcases h4 with h4 | h4 | h4 <;>
          nlinarith

end IrisHex

namespace IrisHex

open Complex
open scoped ComplexConjugate

lemma normSq_eq_one_of_pow_six {z : ℂ} (hz : z ^ 6 = 1) : normSq z = 1 := by
  have h := congrArg normSq hz
  simp only [map_pow, map_one] at h
  exact (pow_eq_one_iff_of_nonneg (normSq_nonneg z) (by norm_num)).mp h

lemma old_sq {z w : ℂ} (hz : z = 0 ∨ z ^ 6 = 1) (hw : w = 0 ∨ w ^ 6 = 1)
    (hne : z ≠ w) :
    dist z w ^ 2 = 1 ∨ dist z w ^ 2 = 3 ∨ dist z w ^ 2 = 4 := by
  rcases hz with rfl | hz
  · rcases hw with rfl | hw
    · exact (hne rfl).elim
    · left
      have hnw : normSq w = 1 := normSq_eq_one_of_pow_six hw
      rw [dist_comm, dist_zero_right, Complex.sq_norm, hnw]
  rcases hw with rfl | hw
  · left
    have hnz : normSq z = 1 := normSq_eq_one_of_pow_six hz
    simp [Complex.sq_norm, hnz]
  have hnz : normSq z = 1 := normSq_eq_one_of_pow_six hz
  have hnw : normSq w = 1 := normSq_eq_one_of_pow_six hw
  let u : ℂ := z * conj w
  have hnu : normSq u = 1 := by
    simp [u, Complex.normSq_mul, hnz, hnw]
  have hcw : conj w ^ 6 = 1 := by
    simpa using congrArg conj hw
  have hu6 : u ^ 6 = 1 := by
    simp [u, mul_pow, hz, hcw]
  have hfac : (u - 1) * (u + 1) * (u ^ 2 + u + 1) * (u ^ 2 - u + 1) = 0 := by
    calc
      (u - 1) * (u + 1) * (u ^ 2 + u + 1) * (u ^ 2 - u + 1) = u ^ 6 - 1 := by ring
      _ = 0 := by rw [hu6]; ring
  have hdist : dist z w ^ 2 = 2 - 2 * u.re := by
    rw [Complex.dist_eq, Complex.sq_norm, Complex.normSq_sub, hnz, hnw]
    norm_num [u]
  rcases mul_eq_zero.mp hfac with habc | hquadPos
  · rcases mul_eq_zero.mp habc with hab | hquadNeg
    · rcases mul_eq_zero.mp hab with hpos | hneg
      · have hu : u = 1 := sub_eq_zero.mp hpos
        exfalso
        apply hne
        have hcww : conj w * w = 1 := by
          rw [← Complex.normSq_eq_conj_mul_self, hnw]
          norm_num
        calc
          z = z * (conj w * w) := by rw [hcww, mul_one]
          _ = u * w := by simp [u, mul_assoc]
          _ = w := by rw [hu, one_mul]
      · right; right
        have hu : u = -1 := add_eq_zero_iff_eq_neg.mp hneg
        rw [hdist, hu]
        norm_num
    · right; left
      have huc : u * conj u = 1 := by rw [Complex.mul_conj, hnu]; norm_num
      have hu2c : u ^ 2 * conj u = u := by
        calc
          u ^ 2 * conj u = u * (u * conj u) := by ring
          _ = u := by rw [huc, mul_one]
      have hsum : u + conj u + 1 = 0 := by
        calc
          u + conj u + 1 = u ^ 2 * conj u + u * conj u + conj u := by rw [hu2c, huc]; ring
          _ = (u ^ 2 + u + 1) * conj u := by ring
          _ = 0 := by rw [hquadNeg, zero_mul]
      have hre := congrArg re hsum
      have hre' : u.re + u.re + 1 = 0 := by simpa using hre
      rw [hdist]
      linarith
  · left
    have huc : u * conj u = 1 := by rw [Complex.mul_conj, hnu]; norm_num
    have hu2c : u ^ 2 * conj u = u := by
      calc
        u ^ 2 * conj u = u * (u * conj u) := by ring
        _ = u := by rw [huc, mul_one]
    have hsum : u + conj u - 1 = 0 := by
      calc
        u + conj u - 1 = u ^ 2 * conj u - u * conj u + conj u := by rw [hu2c, huc]; ring
        _ = (u ^ 2 - u + 1) * conj u := by ring
        _ = 0 := by rw [hquadPos, zero_mul]
    have hre := congrArg re hsum
    have hre' : u.re + u.re - 1 = 0 := by simpa using hre
    rw [hdist]
    linarith

end IrisHex
namespace IrisHex

open Complex
open scoped ComplexConjugate

def PairOK (y z : ℂ) : Prop := Old (dist y z ^ 2) ∧ Old (dist y (-z) ^ 2)

def Axis (z : ℂ) : Prop := z ^ 6 = 1

lemma opposite {z : ℂ} (h : Axis z) : Axis (-z) := by
  unfold Axis at *
  rw [show 6 = 2 * 3 by decide, pow_mul, neg_sq, ← pow_mul]; exact h

lemma alternative (y z w : ℂ) (hz : Axis z) (hw : Axis w)
    (h : z ≠ w) (h' : z ≠ -w)
    (e : ∀ s t, Axis s → Axis t → ¬Old (dist y s ^ 2) → ¬Old (dist y t ^ 2) → s = t) :
    PairOK y z ∨ PairOK y w := by
  by_contra! H
  have bad : ∀ a, ¬ PairOK y a → ¬ Old (dist y a ^ 2) ∨ ¬ Old (dist y (-a) ^ 2) :=
    fun a hbad => not_and_or.mp hbad
  rcases bad z H.1 with hz' | hz' <;> rcases bad w H.2 with hw' | hw'
  · exact h (e z w hz hw hz' hw')
  · exact h' (e z (-w) hz (opposite hw) hz' hw')
  · exact h' (neg_eq_iff_eq_neg.mp (e (-z) w (opposite hz) hw hz' hw'))
  · exact h (neg_inj.mp (e (-z) (-w) (opposite hz) (opposite hw) hz' hw'))

def proj (y z : ℂ) : ℝ := 2 * (y * conj z).re

lemma proj_neg (y z : ℂ) : proj y (-z) = -proj y z := by simp [proj]; ring

lemma distance (y z : ℂ) (hz : Axis z) :
    dist y z ^ 2 = normSq y + 1 - proj y z := by
  have hn : normSq z = 1 := by
    have h : normSq z ^ 6 = 1 := by rw [← map_pow, show z ^ 6 = 1 from hz, map_one]
    exact (pow_left_inj₀ (normSq_nonneg _) zero_le_one (by decide : (6:ℕ) ≠ 0)).mp
      (by simpa using h)
  rw [dist_eq_norm, Complex.sq_norm, normSq_sub, hn]
  rfl

lemma forbid (y z w : ℂ) (hz : Axis z) (hw : Axis w) (hd : Axis (w - z))
    (hr : 0 < normSq y) (hy : ∀ x, Axis x → 0 < dist y x ^ 2)
    (h : 3 * normSq y = proj y z ^ 2 + proj y w ^ 2 - proj y z * proj y w)
    (ha : PairOK y z) (hb : PairOK y w) : False := by
  have hc := hy (w-z) hd
  have he := hy (-(w-z)) (opposite hd)
  have sub : proj y (w-z) = proj y w - proj y z := by simp [proj, mul_sub]
  rw [distance _ _ hd, sub] at hc
  rw [distance _ _ (opposite hd), proj_neg, sub, sub_neg_eq_add] at he
  unfold PairOK at ha hb
  rw [distance _ _ hz, distance _ _ (opposite hz), proj_neg, sub_neg_eq_add] at ha
  rw [distance _ _ hw, distance _ _ (opposite hw), proj_neg, sub_neg_eq_add] at hb
  exact impossible _ _ _ hr h ha.1 ha.2 hb.1 hb.2 hc he

lemma no_extension (y : ℂ) (hr : 0 < normSq y) (hy : ∀ x, Axis x → 0 < dist y x ^ 2)
    (e : ∀ s t, Axis s → Axis t → ¬Old (dist y s ^ 2) → ¬Old (dist y t ^ 2) → s = t) :
    False := by
  let s := Real.sqrt 3
  have hs : s ^ 2 = 3 := Real.sq_sqrt (by norm_num)
  let u : ℂ := ⟨1/2,s/2⟩
  let v : ℂ := u - 1
  have hu2 : u ^ 2 = v := by
    apply Complex.ext <;> simp [v, u, sq] <;> nlinarith
  have hu3 : u ^ 3 = -1 := by
    rw [pow_succ, hu2, show v = u - 1 from rfl, sub_mul, one_mul, ← sq, hu2]
    unfold v
    ring
  have h1 : Axis 1 := by simp [Axis]
  have hu : Axis u := by
    unfold Axis
    rw [show 6 = 3 * 2 by decide, pow_mul, hu3]
    norm_num
  have hv : Axis v := by
    unfold Axis
    rw [← hu2, ← pow_mul, Nat.mul_comm, pow_mul, show u ^ 6 = 1 from hu, one_pow]
  have hne1 : (1 : ℂ) ≠ u := by
    intro h; have := congrArg Complex.re h; norm_num [u] at this
  have hne2 : (1 : ℂ) ≠ -u := by
    intro h; have := congrArg Complex.re h; norm_num [u] at this
  have hne3 : (1 : ℂ) ≠ v := by
    intro h; have := congrArg Complex.re h; norm_num [v,u] at this
  have hne4 : (1 : ℂ) ≠ -v := by
    intro h; have := congrArg Complex.re h; norm_num [v,u] at this
  have hne5 : u ≠ v := by
    intro h; have := congrArg Complex.re h; norm_num [v,u] at this
  have hne6 : u ≠ -v := by
    intro h; have := congrArg Complex.im h; simp [v,u] at this; nlinarith
  have hbase : 3 * normSq y = proj y 1 ^ 2 + proj y u ^ 2 - proj y 1 * proj y u := by
    simp [proj, u, normSq_apply]
    linear_combination -y.im ^ 2 * hs
  have hvp : proj y v = proj y u - proj y 1 := by simp [v, proj, mul_sub]
  have left : PairOK y 1 → PairOK y u → False :=
    forbid y 1 u h1 hu hv hr hy hbase
  have right : PairOK y u → PairOK y v → False := by
    apply forbid y u v hu hv _ hr hy
    · rw [hvp]; linear_combination hbase
    · rw [show v - u = -1 by unfold v; ring]; exact opposite h1
  have outer : PairOK y 1 → PairOK y v → False := by
    intro g k
    have neg : PairOK y (-v) := ⟨k.2, by rw [neg_neg]; exact k.1⟩
    refine forbid y 1 (-v) h1 (opposite hv) ?_ hr hy ?_ g neg
    · rw [show -v - 1 = -u by unfold v; ring]; exact opposite hu
    · rw [proj_neg, hvp]; linear_combination hbase
  rcases alternative y 1 u h1 hu hne1 hne2 e with g | g
  · exact (alternative y u v hu hv hne5 hne6 e).elim (left g) (outer g)
  · exact (alternative y 1 v h1 hv hne3 hne4 e).elim (fun k => left k g) (right g)

end IrisHex
open IrisHex

theorem OMA.solution : OMA.R_erdos_132_R1_H1_R2_H3_R1_H2_R1_H1_R1.H3 := by
  classical
  intro T hT y hyt
  have hy : ∀ z ∈ T, 0 < dist y z ^ 2 := by
    intro z hz
    have hne : y ≠ z := fun he => hyt (he.symm ▸ hz)
    exact pow_pos (dist_pos.mpr hne) 2
  have hy0 := hy 0 ((hT 0).mpr (Or.inl rfl))
  rw [dist_zero_right, Complex.sq_norm] at hy0
  have mem : ∀ z, Axis z → z ∈ T := fun z hz => (hT z).mpr (Or.inr hz)
  let D := T.offDiag.image (fun p => dist p.1 p.2)
  have bad : ∀ z, Axis z → ¬ Old (dist y z ^ 2) → z ∈ T.filter (fun x => dist y x ∉ D) := by
    intro z hz hbad
    refine Finset.mem_filter.mpr ⟨mem z hz, ?_⟩
    intro hd
    obtain ⟨⟨u,v⟩, huv, he⟩ := Finset.mem_image.mp hd
    obtain ⟨hu,hv,hne⟩ := Finset.mem_offDiag.mp huv
    apply hbad
    rw [← he]
    exact old_sq ((hT _).mp hu) ((hT _).mp hv) hne
  by_contra h
  have hc : (T.filter (fun x => dist y x ∉ D)).card ≤ 1 := Nat.le_of_lt_succ (lt_of_not_ge h)
  apply no_extension y hy0 (fun z hz => hy z (mem z hz))
  intro s t hs ht hns hnt
  exact Finset.card_le_one_iff.mp hc (bad s hs hns) (bad t ht hnt)
