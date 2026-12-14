import OMAStatements.S_mo_352236

/-!
A finite anchor inequality and a reversible-chain descent prove the mixed
triangle-area inequality. A common finite Borel rounding transfers it to
arbitrary probability measures; the rotation-invariant probability maximises
the diagonal functional. No regularity or support hypotheses are imposed.

Related context: the local spectral descent in Oppenheim, arXiv:1709.04431,
Corollary 4.2, and the determinant inequality of Breiding, Bürgisser, Lerario
and Mathis, arXiv:2109.14996, Corollary 5.7. Neither is assumed in this proof.
-/

open MeasureTheory OMA.S_mo_352236

noncomputable section
namespace M352

abbrev S := Metric.sphere (0 : E3) 1

def K (x y z : S) : ℝ := crossNorm (x : E3) (y : E3) (z : E3)

def mix (μ ν ρ : Measure S) : ℝ := ∫ x, ∫ y, ∫ z, K x y z ∂ρ ∂ν ∂μ

variable {ι : Type} [Fintype ι]

def pair (w : ι → ι → ℝ) (f g : ι → ℝ) : ℝ :=
  ∑ i, ∑ j, w i j * f i * g j

def row (w : ι → ι → ℝ) (i : ι) : ℝ := ∑ j, w i j

def T (p : ι → S) (a b c : ι → ℝ) : ℝ :=
  ∑ i, ∑ j, ∑ k, K (p i) (p j) (p k) * a i * b j * c k

def FiniteAF : Prop := ∀ {κ : Type} [Fintype κ] (p : κ → S), Function.Injective p →
  ∀ (a b : κ → ℝ), (∀ i, 0 ≤ a i) → (∀ i, 0 ≤ b i) →
  T p a a a * T p a b b ≤ (T p a a b) ^ 2

end M352
end

open MeasureTheory OMA.S_mo_352236

noncomputable section
namespace M352

theorem K_nonneg (x y z : S) : 0 ≤ K x y z := Real.sqrt_nonneg _

private theorem app_sub (x y : E3) (i : Fin 3) : (x - y) i = x i - y i := rfl

theorem K_swap (x y z : S) : K x y z = K y x z := by
  unfold K crossNorm
  apply congrArg Real.sqrt
  simp only [app_sub]
  ring

theorem K_flip (x y z : S) : K x y z = K x z y := by
  unfold K crossNorm
  apply congrArg Real.sqrt
  simp only [app_sub]
  ring

theorem K_self (x y : S) : K x x y = 0 := by
  unfold K crossNorm
  simp only [mul_comm, sub_self, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow,
    add_zero, Real.sqrt_zero]

theorem K_cont : Continuous (fun x : S × S × S => K x.1 x.2.1 x.2.2) := by
  unfold K crossNorm
  simp only [app_sub]
  fun_prop

private theorem dist_s (x y : S) : dist x y = ‖(y : E3) - (x : E3)‖ := by
  rw [dist_comm]
  exact dist_eq_norm (y : E3) (x : E3)

theorem K_gram (x y z : S) :
    K x y z = Real.sqrt ((dist x y)^2 * (dist x z)^2 -
      (inner ℝ ((y : E3) - (x : E3)) ((z : E3) - (x : E3)))^2) := by
  rw [K_swap x y z, K_flip y x z, dist_s x y, dist_s x z]
  unfold K crossNorm
  apply congrArg Real.sqrt
  simp only [EuclideanSpace.real_norm_sq_eq, PiLp.inner_apply, Real.inner_apply, Fin.sum_univ_three]
  ring

private theorem norm_mem (x : S) : ‖(x : E3)‖ = 1 := by
  simpa [Metric.mem_sphere] using x.property

private theorem sph_poly (x : S) (a : E3) (r : ℝ)
    (ha : ‖(x : E3) + a‖ = 1) (hb : ‖(x : E3) + r • a‖ = 1) :
    r * (r - 1) * ‖a‖^2 = 0 := by
  have h := norm_add_sq_real (x : E3) a
  have k := norm_add_sq_real (x : E3) (r • a)
  rw [ha, norm_mem] at h
  rw [hb, norm_mem, real_inner_smul_right, norm_smul, Real.norm_eq_abs, mul_pow, sq_abs] at k
  linear_combination r * h - k

theorem K_pos (x y z : S) (hxy : x ≠ y) (hxz : x ≠ z) (hyz : y ≠ z) :
    0 < K x y z := by
  rw [K_gram, dist_s, dist_s]
  apply Real.sqrt_pos_of_pos
  let a := (y : E3) - (x : E3)
  let b := (z : E3) - (x : E3)
  have ha : a ≠ 0 := sub_ne_zero.mpr (fun e => hxy (Subtype.ext e.symm))
  have hb : b ≠ 0 := sub_ne_zero.mpr (fun e => hxz (Subtype.ext e.symm))
  have hl : (inner ℝ a b)^2 ≤ ‖a‖^2 * ‖b‖^2 := by
    simpa only [pow_two, real_inner_self_eq_norm_mul_norm] using
      real_inner_mul_inner_self_le a b
  change 0 < ‖a‖^2 * ‖b‖^2 - (inner ℝ a b)^2
  refine sub_pos.mpr (lt_of_le_of_ne hl ?_)
  intro he
  have he' : ‖inner ℝ a b‖ = ‖a‖ * ‖b‖ := by
    apply (sq_eq_sq₀ (norm_nonneg _) (mul_nonneg (norm_nonneg _) (norm_nonneg _))).mp
    rw [Real.norm_eq_abs, sq_abs, mul_pow, he]
  obtain ⟨r, hr, hb'⟩ := (norm_inner_eq_norm_iff (𝕜 := ℝ) ha hb).mp he'
  have ha' : (x : E3) + a = (y : E3) := by dsimp [a]; abel
  have hz' : (x : E3) + r • a = (z : E3) := by rw [← hb']; dsimp [b]; abel
  have h := sph_poly x a r (by rw [ha', norm_mem]) (by rw [hz', norm_mem])
  have h1 : r = 1 := sub_eq_zero.mp
    ((mul_eq_zero.mp ((mul_eq_zero.mp h).resolve_right
      (pow_ne_zero _ (norm_ne_zero_iff.mpr ha)))).resolve_left hr)
  rw [h1, one_smul, ha'] at hz'
  exact hyz (Subtype.ext hz')

end M352
end

open MeasureTheory OMA.S_mo_352236 Filter
open scoped BigOperators Topology Matrix

noncomputable section
namespace M352

private def rootIter (t : ℝ) : ℕ → ℝ
  | 0 => 0
  | n+1 => (t + rootIter t n ^ 2)/2

private theorem rootIter_limit {t : ℝ} (ht0 : 0 ≤ t) (ht1 : t ≤ 1) :
    Tendsto (rootIter t) atTop (𝓝 (1 - Real.sqrt (1-t))) := by
  let r : ℝ := 1-Real.sqrt (1-t)
  have hs := Real.sq_sqrt (sub_nonneg.mpr ht1)
  have hsn := Real.sqrt_nonneg (1-t)
  have hsl : Real.sqrt (1-t) ≤ 1 := by nlinarith only [ht0, hs, hsn]
  have hr0 : 0 ≤ r := by dsimp [r]; linarith only [hsl]
  have hr1 : r ≤ 1 := by dsimp [r]; linarith only [hsn]
  have hrf : (t+r^2)/2 = r := by dsimp [r]; nlinarith only [hs]
  have hb (n : ℕ) : 0 ≤ rootIter t n ∧ rootIter t n ≤ r := by
    induction n with
    | zero => exact ⟨le_rfl, hr0⟩
    | succ n ih =>
      rw [rootIter]
      have he : rootIter t n ^2 ≤ r^2 := by
        simpa only [pow_two] using mul_le_mul ih.2 ih.2 ih.1 hr0
      exact ⟨by positivity, by linarith only [he, hrf]⟩
  have hmono : Monotone (rootIter t) := by
    apply monotone_nat_of_le_succ
    intro n
    induction n with
    | zero => exact (hb 1).1
    | succ n ih =>
      have hh : rootIter t n ^2 ≤ rootIter t (n+1)^2 := by
        simpa only [pow_two] using mul_le_mul ih ih (hb n).1 (hb (n+1)).1
      change (t+rootIter t n^2)/2 ≤ (t+rootIter t (n+1)^2)/2
      linarith only [hh]
  let L : ℝ := ⨆ n, rootIter t n
  have hL : Tendsto (rootIter t) atTop (𝓝 L) := by
    apply tendsto_atTop_ciSup hmono
    exact ⟨r, fun _ ⟨n, hn⟩ => hn ▸ (hb n).2⟩
  have hLr : L ≤ r := le_of_tendsto_of_tendsto' hL tendsto_const_nhds (fun n => (hb n).2)
  have hstep : Tendsto (fun n : ℕ => rootIter t (n+1)) atTop (𝓝 L) :=
    hL.comp (tendsto_add_atTop_nat 1)
  have hstep' : Tendsto (fun n : ℕ => rootIter t (n+1)) atTop (𝓝 ((t+L^2)/2)) := by
    change Tendsto (fun n : ℕ => (t+rootIter t n^2)/2) atTop (𝓝 ((t+L^2)/2))
    exact (tendsto_const_nhds.add (hL.pow 2)).div_const 2
  have hf := tendsto_nhds_unique hstep hstep'
  have hs' : (1-L)^2 = 1-t := by nlinarith only [hf]
  have hge : 0 ≤ 1-L := by linarith only [hLr,hr1]
  have hroot : Real.sqrt (1-t) = 1-L := by rw [← hs', Real.sqrt_sq hge]
  have he : L = 1 - Real.sqrt (1-t) := by linarith only [hroot]
  simpa only [he] using hL

private theorem rootIter_psd {ι : Type} [Finite ι] (u : ι → E3) (n : ℕ) :
    (Matrix.of fun i j => rootIter ((inner ℝ (u i) (u j))^2) n).PosSemidef := by
  induction n with
  | zero =>
    have he : (Matrix.of fun i j => rootIter ((inner ℝ (u i) (u j))^2) 0)
        = (0 : Matrix ι ι ℝ) := by ext i j; rfl
    rw [he]
    exact Matrix.PosSemidef.zero
  | succ n ih =>
    let G : Matrix ι ι ℝ := Matrix.gram ℝ u
    let A : Matrix ι ι ℝ := Matrix.of fun i j => rootIter ((inner ℝ (u i) (u j))^2) n
    have hG : G.PosSemidef := Matrix.posSemidef_gram ℝ u
    have hA : A.PosSemidef := ih
    have hz := ((hG.hadamard hG).add (hA.hadamard hA)).smul (by norm_num : (0:ℝ) ≤ 1/2)
    have he : (Matrix.of fun i j => rootIter ((inner ℝ (u i) (u j))^2) (n+1)) =
        (1/2:ℝ) • ((G ⊙ G) + (A ⊙ A)) := by
      ext i j
      simp only [Matrix.of_apply,rootIter, Matrix.smul_apply, Matrix.add_apply, Matrix.hadamard_apply,
        smul_eq_mul, G, A, Matrix.gram]
      ring
    rw [he]
    exact hz

private theorem rootKernel_qform {ι : Type} [Fintype ι]
    (u : ι → E3) (hu : ∀ i, ‖u i‖ ≤ 1) (w : ι → ℝ) :
    0 ≤ ∑ i, ∑ j, (1 - Real.sqrt (1 - (inner ℝ (u i) (u j))^2)) * w i * w j := by
  classical
  have H n : 0 ≤ ∑ i, ∑ j, rootIter ((inner ℝ (u i) (u j))^2) n * w i * w j := by
    have h := (rootIter_psd u n).dotProduct_mulVec_nonneg w
    simp only [dotProduct, Matrix.mulVec, Pi.star_apply, star_trivial,
      Finset.mul_sum, Matrix.of_apply] at h
    have he :
        (∑ i, ∑ j, w i * (rootIter ((inner ℝ (u i) (u j))^2) n * w j)) =
          ∑ i, ∑ j, rootIter ((inner ℝ (u i) (u j))^2) n * w i * w j := by
      apply Finset.sum_congr rfl
      intro i _
      apply Finset.sum_congr rfl
      intro j _
      ring
    rwa [he] at h
  have hlim :
      Tendsto (fun n : ℕ => ∑ i, ∑ j, rootIter ((inner ℝ (u i) (u j))^2) n * w i * w j)
        atTop (𝓝 (∑ i, ∑ j, (1 - Real.sqrt (1 - (inner ℝ (u i) (u j))^2)) * w i * w j)) := by
    refine tendsto_finsetSum Finset.univ (fun i _ => ?_)
    refine tendsto_finsetSum Finset.univ (fun j _ => ?_)
    have hcs : |inner ℝ (u i) (u j)| ≤ 1 :=
      (abs_real_inner_le_norm (u i) (u j)).trans
        (by simpa only [one_mul] using mul_le_mul (hu i) (hu j) (norm_nonneg _) zero_le_one)
    have hs : (inner ℝ (u i) (u j))^2 ≤ 1 := by
      rw [← sq_abs]
      simpa only [pow_two, one_mul] using mul_le_mul hcs hcs (abs_nonneg _) zero_le_one
    exact ((rootIter_limit (sq_nonneg _) hs).mul_const (w i)).mul_const (w j)
  exact ge_of_tendsto hlim (Eventually.of_forall H)

theorem anchor {ι : Type} [Fintype ι] (x : S) (p : ι → S) (b : ι → ℝ)
    (hb : ∑ i, b i * dist x (p i) = 0) :
    (∑ i, ∑ j, K x (p i) (p j) * b i * b j) ≤ 0 := by
  classical
  let d : ι → ℝ := fun i => dist x (p i)
  let v : ι → E3 := fun i => (p i : E3) - (x : E3)
  let u : ι → E3 := fun i => (d i)⁻¹ • v i
  let w : ι → ℝ := fun i => b i * d i
  have hd (i : ι) : 0 ≤ d i := dist_nonneg
  have hv (i : ι) : ‖v i‖ = d i := by
    change ‖(p i : E3) - (x : E3)‖ = dist x (p i)
    rw [← dist_eq_norm]
    exact dist_comm (p i) x
  have hu (i : ι) : ‖u i‖ ≤ 1 := by
    change ‖(d i)⁻¹ • v i‖ ≤ 1
    rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg (inv_nonneg.mpr (hd i)), hv]
    by_cases h : d i = 0
    · simp [h]
    · rw [inv_mul_cancel₀ h]
  have hvu (i : ι) : d i • u i = v i := by
    change d i • ((d i)⁻¹ • v i) = v i
    rw [smul_smul]
    by_cases h : d i = 0
    · have hz : v i = 0 := norm_eq_zero.mp ((hv i).trans h)
      simp [hz]
    · rw [mul_inv_cancel₀ h, one_smul]
  have hin (i j : ι) :
      inner ℝ (v i) (v j) = d i*d j*inner ℝ (u i) (u j) := by
    calc
      _ = inner ℝ (d i • u i) (d j • u j) := by simp only [hvu]
      _ = _ := by rw [real_inner_smul_left,real_inner_smul_right]; ring
  have hk (i j : ι) : K x (p i) (p j) =
      (d i*d j) * Real.sqrt (1-(inner ℝ (u i) (u j))^2) := by
    rw [K_gram]
    change Real.sqrt ((d i)^2*(d j)^2-(inner ℝ (v i) (v j))^2) = _
    rw [hin, show d i^2*d j^2-(d i*d j*inner ℝ (u i) (u j))^2 =
      (d i*d j)^2*(1-(inner ℝ (u i) (u j))^2) by ring,
      Real.sqrt_mul (sq_nonneg _),Real.sqrt_sq (mul_nonneg (hd i) (hd j))]
  have hw : (∑ i, w i)=0 := hb
  have H := rootKernel_qform u hu w
  have he : (∑ i, ∑ j, K x (p i) (p j) * b i * b j) =
      (∑ i, w i)*(∑ j, w j) -
        ∑ i, ∑ j, (1-Real.sqrt (1-(inner ℝ (u i) (u j))^2))*w i*w j := by
    calc
      _ = ∑ i, ∑ j, (w i*w j -
          (1-Real.sqrt (1-(inner ℝ (u i) (u j))^2))*w i*w j) := by
        apply Finset.sum_congr rfl
        intro i _
        apply Finset.sum_congr rfl
        intro j _
        rw [hk]
        dsimp [w]
        ring
      _ = _ := by
        simp_rw [Finset.sum_sub_distrib, ← Finset.mul_sum]
        rw [← Finset.sum_mul]
  rw [he,hw,zero_mul,zero_sub]
  exact neg_nonpos.mpr H

end M352
end

open scoped BigOperators

noncomputable section
namespace M352

/-- A reversible averaging operator with strictly positive off-diagonal weights has
no positive direction on the weighted mean-zero space under the stated local inequality. -/
theorem markov {ι : Type} [Fintype ι] (w : ι → ι → ℝ)
    (hw : ∀ i j, 0 ≤ w i j) (hs : ∀ i j, w i j = w j i)
    (hp : ∀ i, 0 < row w i) (hoff : ∀ i j, i ≠ j → 0 < w i j)
    (hcond : ∀ f : ι → ℝ, pair w f f ≤ ∑ i, (∑ j, w i j * f j)^2 / row w i)
    (f : ι → ℝ) :
    (∑ i, row w i) * pair w f f ≤ (∑ i, row w i * f i)^2 := by
  classical
  rcases isEmpty_or_nonempty ι with he | hn
  · letI := he
    simp
  letI := hn
  let m : ℝ := ∑ i, row w i
  let E : (ι → ℝ) → ℝ := fun x => ∑ i, row w i * x i
  let B : (ι → ℝ) → (ι → ℝ) → ℝ := fun x y => ∑ i, row w i * x i * y i
  let one : ι → ℝ := fun _ => 1
  let N : (ι → ℝ) → ι → ℝ := fun x i => ∑ j, w i j * x j
  have hm : 0 < m := by
    obtain ⟨i⟩ := hn
    exact Finset.sum_pos' (fun j _ => (hp j).le) ⟨i, Finset.mem_univ i, hp i⟩
  have nsmul (c : ℝ) (x : ι → ℝ) (i : ι) : N (c • x) i = c * N x i := by
    unfold N
    rw [Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro j hj
    change w i j * (c * x j) = c * (w i j * x j)
    ring
  let P : (ι → ℝ) →ₗ[ℝ] (ι → ℝ) :=
    { toFun := fun x i => N x i / row w i
      map_add' := by
        intro x y
        funext i
        change N (x + y) i / row w i = N x i / row w i + N y i / row w i
        simp only [N, Pi.add_apply, mul_add, Finset.sum_add_distrib, add_div]
      map_smul' := by
        intro c x
        funext i
        change N (c • x) i / row w i = c * (N x i / row w i)
        rw [nsmul, mul_div_assoc] }
  have pval (x : ι → ℝ) (i : ι) : P x i = N x i / row w i := rfl
  have pone : P one = one := by
    funext i
    rw [pval]
    simp only [N, one, mul_one]
    exact div_self (hp i).ne'
  have Bsym (x y : ι → ℝ) : B x y = B y x := by
    unfold B
    apply Finset.sum_congr rfl
    intro i hi
    ring
  have Bsub (x y z : ι → ℝ) : B (x - y) z = B x z - B y z := by
    simp only [B, Pi.sub_apply, mul_sub, sub_mul, Finset.sum_sub_distrib]
  have BsubR (x y z : ι → ℝ) : B x (y - z) = B x y - B x z := by
    rw [Bsym x, Bsub, Bsym y x, Bsym z x]
  have Bscale (c : ℝ) (x y : ι → ℝ) : B (c • x) y = c * B x y := by
    unfold B
    rw [Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro i hi
    change row w i * (c * x i) * y i = c * (row w i * x i * y i)
    ring
  have BscaleR (c : ℝ) (x y : ι → ℝ) : B x (c • y) = c * B x y := by
    rw [Bsym x, Bscale, Bsym y x]
  have Bone (x : ι → ℝ) : B x one = E x := by simp [B, E, one]
  have eone : E one = m := by simp [E, one, m]
  have esub (x y : ι → ℝ) : E (x - y) = E x - E y := by
    rw [← Bone, Bsub, Bone, Bone]
  have escale (c : ℝ) (x : ι → ℝ) : E (c • x) = c * E x := by
    rw [← Bone, Bscale, Bone]
  have eadd (x y : ι → ℝ) : E (x + y) = E x + E y := by
    simp only [E, Pi.add_apply, mul_add, Finset.sum_add_distrib]
  have bp (x y : ι → ℝ) : B x (P y) = pair w x y := by
    unfold B pair
    apply Finset.sum_congr rfl
    intro i hi
    rw [pval]
    calc
      row w i * x i * (N y i / row w i) = x i * N y i := by
        field_simp [(hp i).ne'] <;> ring
      _ = ∑ j, w i j * x i * y j := by
        unfold N
        rw [Finset.mul_sum]
        apply Finset.sum_congr rfl
        intro j hj
        ring
  have psym (x y : ι → ℝ) : B x (P y) = B (P x) y := by
    rw [Bsym (P x) y, bp, bp]
    unfold pair
    rw [Finset.sum_comm]
    apply Finset.sum_congr rfl
    intro i hi
    apply Finset.sum_congr rfl
    intro j hj
    rw [hs j i]
    ring
  have ep (x : ι → ℝ) : E (P x) = E x := by
    rw [← Bone (P x), Bsym (P x) one, psym, pone, Bsym one x, Bone]
  have bound (x : ι → ℝ) : B x (P x) ≤ B (P x) (P x) := by
    rw [bp]
    apply (hcond x).trans_eq
    unfold B
    apply Finset.sum_congr rfl
    intro i hi
    rw [pval]
    change (N x i)^2 / row w i = row w i * (N x i / row w i) * (N x i / row w i)
    field_simp [(hp i).ne'] <;> ring
  have rowSum (a : ι → ℝ) :
      (∑ i, ∑ j, w i j * a i) = ∑ i, row w i * a i := by
    simp only [row, Finset.sum_mul]
  have colSum (a : ι → ℝ) :
      (∑ i, ∑ j, w i j * a j) = ∑ i, row w i * a i := by
    rw [Finset.sum_comm, ← rowSum]
    apply Finset.sum_congr rfl
    intro i hi
    apply Finset.sum_congr rfl
    intro j hj
    rw [hs j i]
  let Q : (ι → ℝ) → ℝ := fun x => ∑ i, ∑ j, w i j * (x i - x j)^2
  have energy (x : ι → ℝ) : 2 * (B x x - B x (P x)) = Q x := by
    have hsum : Q x =
        (∑ i, ∑ j, w i j * (x i)^2) + (∑ i, ∑ j, w i j * (x j)^2) -
          2 * pair w x x := by
      calc
        Q x = ∑ i, ∑ j,
            (w i j * (x i)^2 + w i j * (x j)^2 - 2 * (w i j * x i * x j)) := by
          unfold Q
          apply Finset.sum_congr rfl
          intro i hi
          apply Finset.sum_congr rfl
          intro j hj
          ring
        _ = _ := by
          simp only [pair, Finset.sum_sub_distrib, Finset.sum_add_distrib, ← Finset.mul_sum]
    rw [hsum, rowSum, colSum, bp]
    have hx : (∑ i, row w i * (x i)^2) = B x x := by
      unfold B
      apply Finset.sum_congr rfl
      intro i hi
      ring
    rw [hx]
    ring
  have Bp_le (x : ι → ℝ) : B x (P x) ≤ B x x := by
    have hq : 0 ≤ Q x := by
      exact Finset.sum_nonneg fun i _ => Finset.sum_nonneg fun j _ =>
        mul_nonneg (hw i j) (sq_nonneg _)
    linarith [energy x]
  let C : (ι → ℝ) →ₗ[ℝ] (ι → ℝ) :=
    { toFun := fun x i => E x
      map_add' := by intro x y; funext i; exact eadd x y
      map_smul' := by intro c x; funext i; exact escale c x }
  let A : (ι → ℝ) →ₗ[ℝ] (ι → ℝ) := LinearMap.id - P + C
  have aval (x : ι → ℝ) : A x = (x - P x) + E x • one := by
    funext i
    change x i - P x i + E x = x i - P x i + E x * 1
    rw [mul_one]
  have ea (x : ι → ℝ) : E (A x) = E x * m := by
    rw [aval, eadd, esub, ep, sub_self, zero_add, escale, eone]
  have ap (x : ι → ℝ) (h : E x = 0) : A x = x - P x := by
    rw [aval, h, zero_smul, add_zero]
  have ainj : Function.Injective A := by
    apply (injective_iff_map_eq_zero A).mpr
    intro x hx
    have ex : E x = 0 := by
      have he := ea x
      rw [hx] at he
      have he0 : E (0 : ι → ℝ) = 0 := by simp [E]
      rw [he0] at he
      exact (mul_eq_zero.mp he.symm).resolve_right hm.ne'
    have xp : x = P x := by
      rw [ap x ex] at hx
      exact sub_eq_zero.mp hx
    have hq : Q x = 0 := by
      have hh := energy x
      rw [← xp, sub_self, mul_zero] at hh
      exact hh.symm
    obtain ⟨i₀⟩ := hn
    have xc (i : ι) : x i = x i₀ := by
      by_cases hi : i = i₀
      · rw [hi]
      have hq₁ := (Finset.sum_eq_zero_iff_of_nonneg
        (fun j _ => Finset.sum_nonneg (fun k _ => mul_nonneg (hw j k) (sq_nonneg (x j - x k))))).mp hq i
          (Finset.mem_univ i)
      have hq₂ := (Finset.sum_eq_zero_iff_of_nonneg
        (fun k _ => mul_nonneg (hw i k) (sq_nonneg (x i - x k)))).mp hq₁ i₀ (Finset.mem_univ i₀)
      have hz : (x i - x i₀)^2 = 0 := (mul_eq_zero.mp hq₂).resolve_left (hoff i i₀ hi).ne'
      exact sub_eq_zero.mp (eq_zero_of_pow_eq_zero hz)
    have xc' : x = x i₀ • one := by
      funext i
      change x i = x i₀ * 1
      simpa using xc i
    have hmul : x i₀ * m = 0 := by
      calc
        x i₀ * m = E (x i₀ • one) := by rw [escale, eone]
        _ = E x := congrArg E xc'.symm
        _ = 0 := ex
    have hx₀ : x i₀ = 0 := (mul_eq_zero.mp hmul).resolve_right hm.ne'
    funext i
    exact (xc i).trans hx₀
  have center (u : ι → ℝ) (eu : E u = 0) : B u (P u) ≤ 0 := by
    obtain ⟨v, hv⟩ := LinearMap.surjective_of_injective ainj u
    have ev : E v = 0 := by
      have he := ea v
      rw [hv, eu] at he
      exact (mul_eq_zero.mp he.symm).resolve_right hm.ne'
    have hu : u = v - P v := hv.symm.trans (ap v ev)
    rw [hu, map_sub, Bsub, BsubR, BsubR, psym v (P v)]
    linarith [bound v, Bp_le (P v)]
  let c := E f / m
  have hec : c * m = E f := div_mul_cancel₀ _ hm.ne'
  have ecenter : E (f - c • one) = 0 := by
    rw [esub, escale, eone, hec, sub_self]
  have hmain := center (f - c • one) ecenter
  rw [map_sub, map_smul, pone, Bsub, BsubR, BsubR,
    BscaleR c f one, Bscale c one (P f), Bscale c one (c • one),
    BscaleR c one one, Bone f, Bsym one (P f), Bone (P f), ep, Bone one, eone, bp] at hmain
  change m * pair w f f ≤ (E f)^2
  have hc₂ : c*c*m = c*E f := by calc
    c*c*m = c*(c*m) := by ring
    _ = c*E f := by rw [hec]
  have hle : pair w f f ≤ c * E f := by linarith
  calc
    m * pair w f f ≤ m * (c * E f) := mul_le_mul_of_nonneg_left hle hm.le
    _ = (E f)^2 := by rw [show m * (c * E f) = (c * m) * E f by ring, hec, pow_two]

end M352
end

open scoped BigOperators Topology
open Filter

noncomputable section

namespace M352

private theorem local_condition {ι : Type} [Fintype ι] (x : S) (p : ι → S)
    (a f : ι → ℝ) (s : ℝ) (hs : 0 < s)
    (hr : 0 < ∑ j, a j * dist x (p j))
    (w : ι → ι → ℝ)
    (hw : ∀ j k, w j k = K x (p j) (p k) * s * a j * a k)
    (hR : 0 < ∑ j, ∑ k, w j k) :
    pair w f f ≤ (∑ j, (∑ k, w j k) * f j)^2 / (∑ j, ∑ k, w j k) := by
  let R : ℝ := ∑ j, ∑ k, w j k
  let L : ℝ := ∑ j, (∑ k, w j k) * f j
  let d : ℝ := ∑ j, a j * dist x (p j)
  let c : ℝ := (∑ j, (a j * f j) * dist x (p j)) / d
  let b (j : ι) := a j * (f j - c)
  have hd : d ≠ 0 := ne_of_gt hr
  have hb : ∑ j, b j * dist x (p j) = 0 := by
    calc
      _ = (∑ j, (a j * f j) * dist x (p j)) -
          c * ∑ j, a j * dist x (p j) := by
            simp only [← Finset.sum_sub_distrib, Finset.mul_sum, b]
            apply Finset.sum_congr rfl
            intro j _
            ring
      _ = 0 := by
        change (∑ j, (a j * f j) * dist x (p j)) -
          ((∑ j, (a j * f j) * dist x (p j)) / d) * d = 0
        rw [div_mul_cancel₀ _ hd, sub_self]
  have hkernel := anchor x p b hb
  have hq : (∑ j, ∑ k, w j k * (f j - c) * (f k - c)) ≤ 0 := by
    calc
      _ = s * (∑ j, ∑ k, K x (p j) (p k) * b j * b k) := by
        simp only [Finset.mul_sum, hw, b]
        apply Finset.sum_congr rfl
        intro j _
        apply Finset.sum_congr rfl
        intro k _
        ring
      _ ≤ 0 := mul_nonpos_of_nonneg_of_nonpos hs.le hkernel
  have hsym : ∀ j k, w j k = w k j := by
    intro j k
    rw [hw j k, hw k j, K_flip x (p j) (p k)]
    ring
  have hleft : (∑ j, ∑ k, w j k * f j) = L := by
    simp only [L, Finset.sum_mul]
  have hright : (∑ j, ∑ k, w j k * f k) = L := by
    rw [Finset.sum_comm]
    simp only [L, Finset.sum_mul]
    apply Finset.sum_congr rfl
    intro j _
    apply Finset.sum_congr rfl
    intro k _
    rw [hsym k j]
  have hexp :
      (∑ j, ∑ k, w j k * (f j - c) * (f k - c)) =
        pair w f f - c * (∑ j, ∑ k, w j k * f j) -
        c * (∑ j, ∑ k, w j k * f k) + c^2 * R := by
    simp only [pair, R, Finset.mul_sum, ← Finset.sum_add_distrib, ← Finset.sum_sub_distrib]
    apply Finset.sum_congr rfl
    intro j _
    apply Finset.sum_congr rfl
    intro k _
    ring
  rw [hexp, hleft, hright] at hq
  change pair w f f ≤ L^2 / R
  apply (le_div_iff₀ hR).2
  have hmul := mul_nonpos_of_nonneg_of_nonpos hR.le hq
  have hsq := sq_nonneg (L - c * R)
  nlinarith only [hmul, hsq]

private theorem finite_af_pos {ι : Type} [Fintype ι] (p : ι → S)
    (hp : Function.Injective p) (a b : ι → ℝ) (ha : ∀ i, 0 < a i) :
    T p a a a * T p a b b ≤ (T p a a b)^2 := by
  classical
  by_cases h3 : ∃ i j k : ι, i ≠ j ∧ i ≠ k ∧ j ≠ k
  · obtain ⟨e, g, h, heg, heh, hgh⟩ := h3
    have other (i : ι) : ∃ j, i ≠ j := by
      by_cases hi : i = e
      · exact ⟨g, by simpa only [hi] using heg⟩
      · exact ⟨e, hi⟩
    have third (i j : ι) (hij : i ≠ j) : ∃ k, i ≠ k ∧ j ≠ k := by
      by_cases he : i = e
      · by_cases hg : j = g
        · exact ⟨h, by simpa only [he] using heh, by simpa only [hg] using hgh⟩
        · by_cases hj : j = h
          · exact ⟨g, by simpa only [he] using heg, by simpa only [hj] using hgh.symm⟩
          · exact ⟨g, by simpa only [he] using heg, hg⟩
      · by_cases hj : j = e
        · by_cases hi : i = g
          · exact ⟨h, by simpa only [hi] using hgh, by simpa only [hj] using heh⟩
          · exact ⟨g, hi, by simpa only [hj] using heg⟩
        · exact ⟨e, he, hj⟩
    let W (i j k : ι) : ℝ := K (p i) (p j) (p k) * a i * a j * a k
    let w (i j : ι) : ℝ := ∑ k, W i j k
    have hW (i j k : ι) : 0 ≤ W i j k := by
      exact mul_nonneg (mul_nonneg (mul_nonneg (K_nonneg _ _ _) (ha i).le) (ha j).le) (ha k).le
    have hw (i j : ι) : 0 ≤ w i j := Finset.sum_nonneg fun k _ => hW i j k
    have hsw (i j : ι) : w i j = w j i := by
      apply Finset.sum_congr rfl
      intro k _
      dsimp [W]
      rw [K_swap (p i) (p j) (p k)]
      ring
    have hoff (i j : ι) (hij : i ≠ j) : 0 < w i j := by
      obtain ⟨k, hik, hjk⟩ := third i j hij
      refine Finset.sum_pos' (fun k _ => hW i j k) ⟨k, Finset.mem_univ _, ?_⟩
      exact mul_pos (mul_pos (mul_pos (K_pos _ _ _ (hp.ne hij) (hp.ne hik) (hp.ne hjk))
        (ha i)) (ha j)) (ha k)
    have hrow (i : ι) : 0 < row w i := by
      obtain ⟨j, hj⟩ := other i
      exact Finset.sum_pos' (fun j _ => hw i j) ⟨j, Finset.mem_univ _, hoff i j hj⟩
    have hcond (f : ι → ℝ) :
        pair w f f ≤ ∑ i, (∑ j, w i j * f j)^2 / row w i := by
      have hsum : pair w f f = ∑ i, pair (W i) f f := by
        simp only [pair, w, Finset.sum_mul]
        calc
          _ = ∑ i, ∑ k, ∑ j, W i j k * f i * f j := by
            apply Finset.sum_congr rfl
            intro i _
            exact Finset.sum_comm
          _ = ∑ k, ∑ i, ∑ j, W i j k * f i * f j := Finset.sum_comm
          _ = _ := by
            apply Finset.sum_congr rfl
            intro i _
            apply Finset.sum_congr rfl
            intro j _
            apply Finset.sum_congr rfl
            intro k _
            dsimp [W]
            rw [K_flip (p j) (p k) (p i), K_swap (p j) (p i) (p k)]
            ring
      rw [hsum]
      apply Finset.sum_le_sum
      intro i _
      obtain ⟨j, hij⟩ := other i
      have hd : 0 < ∑ j, a j * dist (p i) (p j) :=
        Finset.sum_pos' (fun j _ => mul_nonneg (ha j).le dist_nonneg)
          ⟨j, Finset.mem_univ _, mul_pos (ha j) (dist_pos.mpr (hp.ne hij))⟩
      exact local_condition (p i) p a f (a i) (ha i) hd (W i) (fun _ _ => rfl) (hrow i)
    let f (i : ι) := b i / a i
    have hf (i : ι) : a i * f i = b i := by
      dsimp [f]
      rw [mul_comm, div_mul_cancel₀ _ (ne_of_gt (ha i))]
    have hA : (∑ i, row w i) = T p a a a := rfl
    have hC : pair w f f = T p a b b := by
      simp only [pair, T, w, Finset.sum_mul]
      calc
        _ = ∑ i, ∑ k, ∑ j, W i j k * f i * f j := by
          apply Finset.sum_congr rfl
          intro i _
          exact Finset.sum_comm
        _ = ∑ k, ∑ i, ∑ j, W i j k * f i * f j := Finset.sum_comm
        _ = _ := by
          apply Finset.sum_congr rfl
          intro i _
          apply Finset.sum_congr rfl
          intro j _
          apply Finset.sum_congr rfl
          intro k _
          dsimp [W]
          rw [K_flip (p j) (p k) (p i), K_swap (p j) (p i) (p k)]
          calc
            _ = K (p i) (p j) (p k) * a i * (a j * f j) * (a k * f k) := by ring
            _ = _ := by rw [hf, hf]
    have hB : (∑ i, row w i * f i) = T p a a b := by
      simp only [row, T, w, Finset.sum_mul]
      rw [Finset.sum_comm]
      apply Finset.sum_congr rfl
      intro i _
      rw [Finset.sum_comm]
      apply Finset.sum_congr rfl
      intro j _
      apply Finset.sum_congr rfl
      intro k _
      dsimp [W]
      rw [K_swap (p k) (p i) (p j), K_flip (p i) (p k) (p j)]
      calc
        _ = K (p i) (p j) (p k) * a i * a j * (a k * f k) := by ring
        _ = _ := by rw [hf]
    simpa only [hA, hB, hC] using markov w hw hsw hrow hoff hcond f
  · have hzero (i j k : ι) : K (p i) (p j) (p k) = 0 := by
      by_cases hij : i = j
      · subst j
        exact K_self _ _
      by_cases hik : i = k
      · subst k
        rw [K_flip]
        exact K_self _ _
      by_cases hjk : j = k
      · subst k
        rw [K_swap (p i) (p j), K_flip (p j) (p i)]
        exact K_self _ _
      exact (h3 ⟨i, j, k, hij, hik, hjk⟩).elim
    simp [T, hzero]

theorem finite_af : FiniteAF := by
  classical
  intro ι _ p hp a b ha hb
  let aa (t : ℝ) (i : ι) := a i + t
  let lhs (t : ℝ) := T p (aa t) (aa t) (aa t) * T p (aa t) b b
  let rhs (t : ℝ) := (T p (aa t) (aa t) b)^2
  have hl : Continuous lhs := by
    unfold lhs T aa
    fun_prop
  have hr : Continuous rhs := by
    unfold rhs T aa
    fun_prop
  have hev : ∀ᶠ t in 𝓝[>] (0 : ℝ), lhs t ≤ rhs t := by
    filter_upwards [self_mem_nhdsWithin (a := (0 : ℝ)) (s := Set.Ioi (0 : ℝ))] with t ht
    exact finite_af_pos p hp (aa t) b (fun i => add_pos_of_nonneg_of_pos (ha i) ht)
  simpa [lhs, rhs, aa] using
    le_of_tendsto_of_tendsto (hl.continuousAt.continuousWithinAt) (hr.continuousAt.continuousWithinAt) hev

end M352
end

open MeasureTheory
open scoped BigOperators
noncomputable section

namespace M352

abbrev kernel (u : S × S × S) : ℝ := K u.1 u.2.1 u.2.2

/-- Round to the first centre in a finite open-ball cover. -/
private theorem finiteRound {δ : ℝ} (hδ : 0 < δ) :
    ∃ (n : ℕ) (p : Fin n → S) (q : S → Fin n),
      Function.Injective p ∧ Measurable q ∧ ∀ x, dist x (p (q x)) < δ := by
  classical
  obtain ⟨U, -, hU, hcover⟩ :=
    (isCompact_univ : IsCompact (Set.univ : Set S)).finite_cover_balls hδ
  letI := hU.fintype
  let e := Fintype.equivFin U
  let p : Fin (Fintype.card U) → S := fun i => (e.symm i).val
  let good (x : S) (k : ℕ) : Prop :=
    ∃ i : Fin (Fintype.card U), i.val = k ∧ x ∈ Metric.ball (p i) δ
  have hex (x : S) : ∃ k, good x k := by
    have hx := hcover (Set.mem_univ x)
    rcases Set.mem_iUnion.1 hx with ⟨u, hu⟩
    rcases Set.mem_iUnion.1 hu with ⟨hu, hx⟩
    refine ⟨(e ⟨u, hu⟩).val, e ⟨u, hu⟩, rfl, ?_⟩
    simpa [p] using hx
  have hgood (k : ℕ) : MeasurableSet {x | good x k} := by
    classical
    by_cases hk : k < Fintype.card U
    · have heq : {x | good x k} = Metric.ball (p ⟨k, hk⟩) δ := by
        ext x
        change (∃ i : Fin (Fintype.card U), i.val = k ∧ x ∈ Metric.ball (p i) δ) ↔ _
        constructor
        · rintro ⟨i, hi, hm⟩
          have h : i = ⟨k, hk⟩ := Fin.ext hi
          simpa [h] using hm
        · exact fun h => ⟨⟨k, hk⟩, rfl, h⟩
      rw [heq]
      exact Metric.isOpen_ball.measurableSet
    · have heq : {x | good x k} = ∅ := by
        ext x
        simp only [Set.mem_setOf_eq, Set.mem_empty_iff_false, iff_false]
        rintro ⟨i, hi, _⟩
        exact hk (hi ▸ i.isLt)
      rw [heq]
      exact MeasurableSet.empty
  have hv (x : S) : Nat.find (hex x) < Fintype.card U := by
    obtain ⟨i, hi, _⟩ := Nat.find_spec (hex x)
    exact hi ▸ i.isLt
  let q (x : S) : Fin (Fintype.card U) := ⟨Nat.find (hex x), hv x⟩
  have hm : Measurable fun x => Nat.find (hex x) := measurable_find hex hgood
  refine ⟨_, p, q, Subtype.val_injective.comp e.symm.injective, ?_, ?_⟩
  · apply measurable_to_countable'
    intro i
    have heq : q ⁻¹' {i} = (fun x => Nat.find (hex x)) ⁻¹' {i.val} := by
      ext x
      simp only [Set.mem_preimage, Set.mem_singleton_iff]
      refine ⟨fun h => congrArg Fin.val h, ?_⟩
      intro h
      apply Fin.ext
      exact h
    rw [heq]
    exact hm (measurableSet_singleton _)
  · intro x
    obtain ⟨i, hi, hx⟩ := Nat.find_spec (hex x)
    have h : i = q x := Fin.ext hi
    simpa [h, Metric.mem_ball] using hx

theorem mix_prod (μ ν ρ : Measure S)
    [IsProbabilityMeasure μ] [IsProbabilityMeasure ν] [IsProbabilityMeasure ρ] :
    mix μ ν ρ = ∫ u : S × S × S, kernel u ∂(μ.prod (ν.prod ρ)) := by
  have hI : Integrable kernel (μ.prod (ν.prod ρ)) :=
    K_cont.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
  rw [integral_prod _ hI]
  unfold mix
  apply integral_congr_ae
  filter_upwards [] with x
  have hc : Continuous fun u : S × S => kernel (x, u) :=
    K_cont.comp (continuous_const.prodMk continuous_id)
  exact (integral_prod _ (hc.integrable_of_hasCompactSupport
    (HasCompactSupport.of_compactSpace _))).symm

private theorem round_error {n : ℕ} (p : Fin n → S) (q : S → Fin n) (hq : Measurable q)
    {ε : ℝ}
    (close : ∀ x y z, |K x y z - K (p (q x)) (p (q y)) (p (q z))| ≤ ε)
    (μ ν ρ : Measure S) [IsProbabilityMeasure μ] [IsProbabilityMeasure ν]
    [IsProbabilityMeasure ρ] :
    |mix μ ν ρ -
        T p (fun i => (μ.map q).real {i}) (fun i => (ν.map q).real {i})
          (fun i => (ρ.map q).real {i})| ≤ ε := by
  classical
  let F (u : Fin n × Fin n × Fin n) := K (p u.1) (p u.2.1) (p u.2.2)
  let Q : S × S × S → Fin n × Fin n × Fin n := Prod.map q (Prod.map q q)
  let P := μ.prod (ν.prod ρ)
  let D := (μ.map q).prod ((ν.map q).prod (ρ.map q))
  have hQ : Measurable Q := hq.prodMap (hq.prodMap hq)
  have hD : D = Measure.map Q P := by
    dsimp [D, P, Q]
    rw [Measure.map_prod_map ν ρ hq hq,
      Measure.map_prod_map μ (ν.prod ρ) hq (hq.prodMap hq)]
  have hf : Measurable F := measurable_of_finite _
  have hcompact : IsCompact (Set.univ : Set (S × S × S)) := isCompact_univ
  obtain ⟨C, hC⟩ := hcompact.exists_bound_of_continuousOn K_cont.continuousOn
  have hFD : Integrable F D := by
    apply Integrable.of_bound hf.aestronglyMeasurable C
    filter_upwards [] with u
    exact hC (p u.1, p u.2.1, p u.2.2) (Set.mem_univ _)
  have hT : (∫ u, F u ∂D) =
      T p (fun i => (μ.map q).real {i}) (fun i => (ν.map q).real {i})
        (fun i => (ρ.map q).real {i}) := by
    rw [integral_fintype hFD]
    simp only [Fintype.sum_prod_type, T]
    refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ =>
      Finset.sum_congr rfl fun k _ => ?_
    have hs : ({(i, j, k)} : Set (Fin n × Fin n × Fin n)) =
        ({i} : Set (Fin n)) ×ˢ (({j} : Set (Fin n)) ×ˢ ({k} : Set (Fin n))) := by
      ext u
      simp [Prod.ext_iff]
    rw [hs]
    simp only [D, measureReal_prod_prod, smul_eq_mul, F]
    ring
  have hI : Integrable kernel P :=
    K_cont.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
  have hJ : Integrable (fun u => F (Q u)) P := by
    rw [hD] at hFD
    exact (integrable_map_measure hf.aestronglyMeasurable hQ.aemeasurable).1 hFD
  have hT' : (∫ u, F (Q u) ∂P) =
      T p (fun i => (μ.map q).real {i}) (fun i => (ν.map q).real {i})
        (fun i => (ρ.map q).real {i}) := by
    rw [← hT, hD]
    exact (integral_map hQ.aemeasurable hf.aestronglyMeasurable).symm
  rw [mix_prod μ ν ρ, ← hT', ← integral_sub hI hJ, ← Real.norm_eq_abs]
  have hp : P.real Set.univ = 1 := by simp [P, measureReal_def]
  simpa only [hp, mul_one] using
    (norm_integral_le_of_norm_le_const (μ := P)
      (f := fun u => kernel u - F (Q u)) (C := ε) (ae_of_all P fun u => by
        rw [Real.norm_eq_abs]
        exact close u.1 u.2.1 u.2.2))

theorem transfer (hf : FiniteAF) (μ ν : Measure S)
    [IsProbabilityMeasure μ] [IsProbabilityMeasure ν] :
    mix μ μ μ * mix μ ν ν ≤ (mix μ μ ν)^2 := by
  classical
  let C : Set (ℝ × ℝ × ℝ) := {u | u.1 * u.2.1 ≤ u.2.2^2}
  have hC : IsClosed C :=
    isClosed_le (continuous_fst.mul continuous_snd.fst) (continuous_snd.snd.pow 2)
  have hmem : (mix μ μ μ, mix μ ν ν, mix μ μ ν) ∈ closure C := by
    apply Metric.mem_closure_iff.mpr
    intro ε hε
    have huc : UniformContinuous kernel :=
      CompactSpace.uniformContinuous_of_continuous K_cont
    obtain ⟨δ, hδ, hu⟩ := Metric.uniformContinuous_iff.mp huc (ε/2) (by positivity)
    obtain ⟨n, p, q, hp, hq, hclose⟩ := finiteRound hδ
    have hc (x y z : S) : |K x y z - K (p (q x)) (p (q y)) (p (q z))| ≤ ε/2 := by
      have hh : dist (x, y, z) (p (q x), p (q y), p (q z)) < δ := by
        simp only [Prod.dist_eq, max_lt_iff, hclose, and_self]
      exact le_of_lt (by simpa only [Real.dist_eq, kernel] using hu hh)
    let a (i : Fin n) := (μ.map q).real {i}
    let b (i : Fin n) := (ν.map q).real {i}
    refine ⟨(T p a a a, T p a b b, T p a a b), hf p hp a b
      (fun _ => ENNReal.toReal_nonneg) (fun _ => ENNReal.toReal_nonneg), ?_⟩
    have e₁ := round_error p q hq hc μ μ μ
    have e₂ := round_error p q hq hc μ ν ν
    have e₃ := round_error p q hq hc μ μ ν
    simp only [Prod.dist_eq, max_lt_iff, Real.dist_eq]
    change |mix μ μ μ - T p a a a| < ε ∧
      |mix μ ν ν - T p a b b| < ε ∧ |mix μ μ ν - T p a a b| < ε
    exact ⟨lt_of_le_of_lt e₁ (by linarith),
      lt_of_le_of_lt e₂ (by linarith), lt_of_le_of_lt e₃ (by linarith)⟩
  rw [hC.closure_eq] at hmem
  exact hmem

end M352
end

open MeasureTheory OMA.S_mo_352236 Submodule
open scoped ENNReal Pointwise
noncomputable section
namespace M352

private abbrev surface : Measure S := (volume : Measure E3).toSphere

private theorem surface_mass_ne_top : surface Set.univ ≠ ∞ :=
  (measure_lt_top surface Set.univ).ne

theorem uniform_prob : IsProbabilityMeasure uniformSphere := by
  constructor
  change (surface (Set.univ : Set S))⁻¹ * surface Set.univ = 1
  exact ENNReal.inv_mul_cancel
    (fun h => (Measure.toSphere_ne_zero (volume : Measure E3))
      (Measure.measure_univ_eq_zero.mp h)) surface_mass_ne_top

private def sphereIso (f : E3 ≃ₗᵢ[ℝ] E3) : S ≃ᵐ S where
  toFun x := ⟨f x, by
    rw [Metric.mem_sphere, ← f.map_zero, f.dist_map]
    exact x.property⟩
  invFun x := ⟨f.symm x, by
    rw [Metric.mem_sphere, ← f.symm.map_zero, f.symm.dist_map]
    exact x.property⟩
  left_inv x := Subtype.ext (f.symm_apply_apply x)
  right_inv x := Subtype.ext (f.apply_symm_apply x)
  measurable_toFun := (f.continuous.comp continuous_subtype_val).measurable.subtype_mk
  measurable_invFun := (f.symm.continuous.comp continuous_subtype_val).measurable.subtype_mk

private theorem sphereIso_coe (f : E3 ≃ₗᵢ[ℝ] E3) (x : S) :
    (sphereIso f x : E3) = f (x : E3) := rfl

private def cone (A : Set S) : Set E3 :=
  Set.Ioo (0 : ℝ) 1 • (Subtype.val '' A)

private theorem cone_preimage (f : E3 ≃ₗᵢ[ℝ] E3) (A : Set S) :
    cone (sphereIso f ⁻¹' A) = f ⁻¹' cone A := by
  ext v
  constructor
  · rintro ⟨r, hr, _, ⟨s, hs, rfl⟩, rfl⟩
    exact ⟨r, hr, _, ⟨sphereIso f s, hs, rfl⟩, (map_smul f r (s : E3)).symm⟩
  · rintro ⟨r, hr, _, ⟨s, hs, rfl⟩, hv⟩
    refine ⟨r, hr, _, ⟨(sphereIso f).symm s, ?_, rfl⟩, ?_⟩
    · change sphereIso f ((sphereIso f).symm s) ∈ A
      simpa only [MeasurableEquiv.apply_symm_apply] using hs
    · change r • f.symm (s : E3) = v
      apply f.injective
      rw [map_smul, f.apply_symm_apply]
      exact hv

private theorem sphereIso_map (f : E3 ≃ₗᵢ[ℝ] E3) :
    Measure.map (sphereIso f) surface = surface := by
  ext A hA
  rw [Measure.map_apply (sphereIso f).measurable hA]
  rw [Measure.toSphere_apply' _ ((sphereIso f).measurable hA), Measure.toSphere_apply' _ hA]
  change _ * (volume : Measure E3) (cone (sphereIso f ⁻¹' A)) =
    _ * (volume : Measure E3) (cone A)
  rw [cone_preimage]
  have he := f.toHomeomorph.measurableEmbedding
  exact congrArg (fun a : ℝ≥0∞ => (Module.finrank ℝ E3 : ℝ≥0∞) * a)
    ((he.map_apply (volume : Measure E3) (cone A)).symm.trans
      (congrArg (fun m : Measure E3 => m (cone A)) f.measurePreserving.map_eq))

private theorem sphereIso_preserving (f : E3 ≃ₗᵢ[ℝ] E3) :
    MeasurePreserving (sphereIso f) uniformSphere uniformSphere := by
  refine ⟨(sphereIso f).measurable, ?_⟩
  unfold uniformSphere
  exact (Measure.map_smul _ _ _).trans (congrArg (fun m : Measure S => (surface Set.univ)⁻¹ • m)
    (sphereIso_map f))

private theorem K_sphereIso (f : E3 ≃ₗᵢ[ℝ] E3) (x y z : S) :
    K (sphereIso f x) (sphereIso f y) (sphereIso f z) = K x y z := by
  rw [K_gram, K_gram]
  simp only [Subtype.dist_eq]
  simp only [sphereIso_coe, f.dist_map, ← map_sub f, f.inner_map_map]

private theorem spherical_average_const (x y : S) :
    (∫ v, ∫ w, K x v w ∂uniformSphere ∂uniformSphere) =
      ∫ v, ∫ w, K y v w ∂uniformSphere ∂uniformSphere := by
  let f : E3 ≃ₗᵢ[ℝ] E3 :=
    (ℝ ∙ ((x : E3) - (y : E3)))ᗮ.reflection
  have hf : sphereIso f x = y := by
    apply Subtype.ext
    change f (x : E3) = (y : E3)
    apply Submodule.reflection_sub
    have hx := x.property
    have hy := y.property
    rw [Metric.mem_sphere, dist_zero_right] at hx hy
    exact hx.trans hy.symm
  have hp := sphereIso_preserving f
  calc
    _ = ∫ v, ∫ w, K (sphereIso f x) (sphereIso f v) (sphereIso f w) ∂uniformSphere ∂uniformSphere := by
      simp only [K_sphereIso]
    _ = ∫ v, ∫ w, K y v w ∂uniformSphere ∂uniformSphere := by
      rw [hf]
      have hinner (v : S) :
          (∫ w, K y (sphereIso f v) (sphereIso f w) ∂uniformSphere) =
            ∫ w, K y (sphereIso f v) w ∂uniformSphere :=
        hp.integral_comp' (fun w => K y (sphereIso f v) w)
      simp only [hinner]
      exact hp.integral_comp' (fun v => ∫ w, K y v w ∂uniformSphere)

private def sphereBasis (i : Fin 3) : S :=
  ⟨PiLp.single 2 i (1 : ℝ), by rw [Metric.mem_sphere, dist_zero_right]; simp [PiLp.norm_single]⟩

private theorem sphereBasis_inj : Function.Injective sphereBasis := by
  intro i j hij
  by_contra h
  have h' := congrArg (fun x : S => (x : E3) i) hij
  simpa [sphereBasis, PiLp.single_apply, Pi.single_apply, h, Ne.symm h] using h'

theorem uniform_eq (μ : Measure S) [IsProbabilityMeasure μ] :
    mix μ uniformSphere uniformSphere = mix uniformSphere uniformSphere uniformSphere := by
  letI : IsProbabilityMeasure uniformSphere := uniform_prob
  let c := ∫ v, ∫ w, K (sphereBasis 0) v w ∂uniformSphere ∂uniformSphere
  have h : (fun x => ∫ v, ∫ w, K x v w ∂uniformSphere ∂uniformSphere) = fun _ => c :=
    funext fun x => spherical_average_const x (sphereBasis 0)
  unfold mix
  simp only [h, integral_const, probReal_univ, one_smul]

set_option maxHeartbeats 1200000 in
theorem uniform_pos : 0 < mix uniformSphere uniformSphere uniformSphere := by
  letI : IsProbabilityMeasure uniformSphere := uniform_prob
  haveI : Measure.IsOpenPosMeasure uniformSphere :=
    Measure.isOpenPosMeasure_smul surface (ENNReal.inv_ne_zero.mpr surface_mass_ne_top)
  rw [mix_prod]
  let E := uniformSphere.prod (uniformSphere.prod uniformSphere)
  haveI hBoth : Measure.IsOpenPosMeasure (uniformSphere.prod uniformSphere) :=
    Measure.prod.instIsOpenPosMeasure (μ := uniformSphere) (ν := uniformSphere)
  haveI hTriple : Measure.IsOpenPosMeasure E :=
    Measure.prod.instIsOpenPosMeasure (μ := uniformSphere) (ν := uniformSphere.prod uniformSphere)
  have hfi : Integrable kernel E :=
    K_cont.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
  have h01 := sphereBasis_inj.ne (by decide : (0 : Fin 3) ≠ 1)
  have h02 := sphereBasis_inj.ne (by decide : (0 : Fin 3) ≠ 2)
  have h12 := sphereBasis_inj.ne (by decide : (1 : Fin 3) ≠ 2)
  have hz : kernel (sphereBasis 0, sphereBasis 1, sphereBasis 2) ≠ 0 :=
    (K_pos (sphereBasis 0) (sphereBasis 1) (sphereBasis 2) h01 h02 h12).ne'
  exact integral_pos_of_integrable_nonneg_nonzero (μ := E)
    (x := (sphereBasis 0, sphereBasis 1, sphereBasis 2)) K_cont hfi
    (fun u => K_nonneg u.1 u.2.1 u.2.2) hz

end M352
end

open MeasureTheory OMA.S_mo_352236

noncomputable section
namespace M352

private theorem mix_cycle (μ ν ρ : Measure S)
    [IsProbabilityMeasure μ] [IsProbabilityMeasure ν] [IsProbabilityMeasure ρ] :
    mix μ ν ρ = mix ν ρ μ := by
  have hI : Integrable kernel (μ.prod (ν.prod ρ)) :=
    K_cont.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
  rw [mix_prod μ ν ρ, integral_prod_symm kernel hI, integral_prod _ hI.integral_prod_right]
  unfold mix
  apply integral_congr_ae
  filter_upwards [] with y
  apply integral_congr_ae
  filter_upwards [] with z
  apply integral_congr_ae
  filter_upwards [] with x
  exact (K_swap x y z).trans (K_flip y x z)

private theorem mix_last (μ ν : Measure S)
    [IsProbabilityMeasure μ] [IsProbabilityMeasure ν] :
    mix μ μ ν = mix ν μ μ :=
  (mix_cycle μ μ ν).trans (mix_cycle μ ν μ)

private theorem mix_nonneg (μ ν ρ : Measure S) : 0 ≤ mix μ ν ρ :=
  integral_nonneg fun x => integral_nonneg fun y => integral_nonneg fun z => K_nonneg x y z

theorem best (μ : Measure S) [IsProbabilityMeasure μ] :
    mix μ μ μ ≤ mix uniformSphere uniformSphere uniformSphere := by
  letI : IsProbabilityMeasure uniformSphere := uniform_prob
  have h₁ := transfer finite_af uniformSphere μ
  have h₂ := transfer finite_af μ uniformSphere
  rw [mix_last uniformSphere μ, uniform_eq μ] at h₁
  rw [mix_last μ uniformSphere, uniform_eq μ] at h₂
  have h₃ : mix uniformSphere μ μ ≤ mix uniformSphere uniformSphere uniformSphere :=
    le_of_mul_le_mul_left (by rw [← sq]; exact h₁) uniform_pos
  apply le_of_mul_le_mul_right _ uniform_pos
  rw [← sq]
  exact h₂.trans (pow_le_pow_left₀ (mix_nonneg _ _ _) h₃ 2)

end M352
end

theorem OMA.solution : type_of% @OMA.S_mo_352236.main := by
  intro μ hμ
  exact M352.best μ
