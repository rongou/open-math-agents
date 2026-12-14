import OMAStatements.S_mo_351520

namespace OMA
open scoped BigOperators CStarAlgebra Matrix.Norms.Elementwise
open Matrix S_mo_351520

def LG {ι R : Type*} [Fintype ι] [Ring R] (x : ι → R) : Prop :=
  ∃ w : ι → R, ∑ i, w i * x i = 1

lemma lg_of_unit {ι R : Type*} [Fintype ι] [Ring R] [StarRing R] (x : ι → R)
    (h : IsUnit (∑ i, star (x i) * x i)) : LG x := by
  obtain ⟨u, hu⟩ := h
  refine ⟨fun i => ↑(u⁻¹) * star (x i), ?_⟩
  simp only [mul_assoc, ← Finset.mul_sum, ← hu, Units.inv_mul]

lemma lg_unit {ι R : Type*} [Fintype ι] [CStarAlgebra R] [PartialOrder R] [StarOrderedRing R]
    (x : ι → R) (hx : LG x) : IsUnit (∑ i, star (x i) * x i) := by
  obtain ⟨w, hw⟩ := hx
  let a : WithCStarModule R (ι → R) := w
  let b : WithCStarModule R (ι → R) := fun i => star (x i)
  have hab : inner R b a = 1 := by
    rw [WithCStarModule.pi_inner]
    change (∑ i, w i * star (star (x i))) = 1
    simpa only [star_star] using hw
  have hba : inner R a b = 1 := by
    rw [← CStarModule.star_inner, hab, star_one]
  have hb : inner R b b = ∑ i, star (x i) * x i := by
    rw [WithCStarModule.pi_inner]
    change (∑ i, star (x i) * star (star (x i))) = _
    simp only [star_star]
  have h := CStarModule.inner_mul_inner_swap_le (A := R) (x := a) (y := b)
  rw [hab, hba, one_mul, hb, Algebra.smul_def] at h
  have hu := CStarAlgebra.isUnit_of_le 1 h (by exact ⟨zero_le_one, isUnit_one⟩)
  have hc : Commute (algebraMap ℝ R (‖a‖ ^ 2)) (∑ i, star (x i) * x i) := Algebra.commutes _ _
  exact (hc.isUnit_mul_iff.mp hu).2

lemma rank_mono {R T : Type*} [CStarAlgebra R] [CStarAlgebra T]
    (h : ∀ k, HasRR R k → HasRR T k) : realRank T ≤ realRank R := by
  unfold realRank
  apply le_sInf
  rintro r ⟨k, hk, rfl⟩
  exact sInf_le ⟨k, h k hk, rfl⟩

lemma lg_congr {ι R : Type*} [Fintype ι] [Ring R] {x : ι → R} (d p Q : R)
    (hp : p * Q = 1) (h : LG (fun i => d * (x i * p))) : LG x := by
  obtain ⟨w, hw⟩ := h
  refine ⟨fun i => p * (w i * d), ?_⟩
  have he := congrArg (fun v => p * (v * Q)) hw
  simpa only [Finset.sum_mul, Finset.mul_sum, mul_assoc, hp, mul_one, one_mul] using he

section
variable {R l n ι : Type*} [Ring R] [Fintype l] [Fintype n]
  [DecidableEq l] [DecidableEq n] [Fintype ι]

def ut (B : Matrix l n R) : Matrix (l ⊕ n) (l ⊕ n) R := fromBlocks 1 B 0 1

lemma ut_inv (B : Matrix l n R) : ut B * ut (-B) = 1 := by
  simp [ut, fromBlocks_multiply]

lemma sum_blocks {R l n ι : Type*} [AddCommMonoid R] [Fintype ι]
    (a : ι → Matrix l l R) (b : ι → Matrix l n R) (c : ι → Matrix n l R)
    (d : ι → Matrix n n R) :
    (∑ i, fromBlocks (a i) (b i) (c i) (d i)) = fromBlocks (∑ i, a i) (∑ i, b i) (∑ i, c i) (∑ i, d i) := by
  ext (j|j) (k|k) <;> simp [Matrix.sum_apply]

variable [StarRing R]

lemma block_conj (a : Matrix l l R) (b B : Matrix l n R) (c : Matrix n l R)
    (d : Matrix n n R) :
    (ut B)ᴴ * (fromBlocks a b c d * ut B) =
    fromBlocks a (a * B + b) (Bᴴ * a + c) (Bᴴ * (a * B + b) + (c * B + d)) := by
  simp [ut, fromBlocks_conjTranspose, fromBlocks_multiply]

def corr (a : Matrix l l R) (b B : Matrix l n R) : Matrix n n R :=
  Bᴴ * (a * B + b) + bᴴ * B

lemma corr_sa (a : Matrix l l R) (b B : Matrix l n R) (ha : IsSelfAdjoint a) :
    IsSelfAdjoint (corr a b B) := by
  have ha' : aᴴ = a := ha
  have h : (fromBlocks a b bᴴ (0 : Matrix n n R))ᴴ = fromBlocks a b bᴴ 0 := by
    simp [fromBlocks_conjTranspose, ha']
  have H : ((ut B)ᴴ * (fromBlocks a b bᴴ (0 : Matrix n n R) * ut B))ᴴ =
      (ut B)ᴴ * (fromBlocks a b bᴴ (0 : Matrix n n R) * ut B) := by
    simp [conjTranspose_mul, h, Matrix.mul_assoc]
  rw [block_conj, fromBlocks_conjTranspose] at H
  change (corr a b B)ᴴ = corr a b B
  simpa [corr] using congrArg Matrix.toBlocks₂₂ H

lemma block_lg (a : ι → Matrix l l R) (b : ι → Matrix l n R) (e : ι → Matrix n n R)
    (w : ι → Matrix l l R) (hw : ∑ i, w i * a i = 1) (he : LG e) :
    let B := -(∑ i, w i * b i)
    LG (fun i => fromBlocks (a i) (b i) (b i)ᴴ (e i - corr (a i) (b i) B)) := by
  intro B
  let Y := fun i => fromBlocks (a i) (b i) (b i)ᴴ (e i - corr (a i) (b i) B)
  apply lg_congr (x := Y) (ut B)ᴴ (ut B) (ut (-B)) (ut_inv B)
  obtain ⟨v, hv⟩ := he
  let W := fun i => fromBlocks (w i) (0 : Matrix l n R) (0 : Matrix n l R) (v i)
  let M := ∑ i, v i * (Bᴴ * a i + (b i)ᴴ)
  have hB : (∑ i, w i * (a i * B + b i)) = 0 := by
    simp only [Matrix.mul_add, ← Matrix.mul_assoc, Finset.sum_add_distrib, ← Matrix.sum_mul, hw, Matrix.one_mul]
    exact neg_add_cancel _
  have hc (i : ι) : Bᴴ * (a i * B + b i) + ((b i)ᴴ * B + (e i - corr (a i) (b i) B)) = e i := by
    rw [← add_assoc]
    change corr (a i) (b i) B + (e i - corr (a i) (b i) B) = e i
    abel
  have h : (∑ i, W i * ((ut B)ᴴ * (Y i * ut B))) = fromBlocks 1 0 M 1 := by
    simp only [W, Y, block_conj, fromBlocks_multiply, Matrix.zero_mul, add_zero, zero_add,
      hc, sum_blocks, hw, hv, hB, M]
  let Q : Matrix (l ⊕ n) (l ⊕ n) R := fromBlocks 1 0 (-M) 1
  refine ⟨fun i => Q * W i, ?_⟩
  simp only [mul_assoc, ← Finset.mul_sum, h, Q]
  simp [fromBlocks_multiply]

end

section
variable {R S ι : Type*} [CStarAlgebra R] [Ring S] [Fintype ι]
variable (q : R →+* S) (s : ι → S)

def Approx (n : Type*) [Fintype n] [DecidableEq n] : Prop :=
  ∀ (x : ι → Matrix n n R), (∀ i, IsSelfAdjoint (x i)) →
    (∀ i j k, q (x i j k) = if j = k then s i else 0) →
    ∀ ε > (0 : ℝ), ∃ y : ι → Matrix n n R,
      (∀ i, IsSelfAdjoint (y i)) ∧ LG y ∧
      (∀ i j k, q (y i j k) = if j = k then s i else 0) ∧
      (∀ i j k, ‖x i j k - y i j k‖ < ε)

lemma approx_one
    (h : ∀ x : ι → R, (∀ i, IsSelfAdjoint (x i)) → (∀ i, q (x i) = s i) →
      ∀ ε > (0 : ℝ), ∃ y : ι → R, (∀ i, IsSelfAdjoint (y i)) ∧ LG y ∧
        (∀ i, q (y i) = s i) ∧ (∀ i, ‖x i - y i‖ < ε)) : Approx q s (Fin 1) := by
  intro X hX hq ε hε
  let x := fun i => X i 0 0
  have xs i : IsSelfAdjoint (x i) := congrArg (fun M : Matrix (Fin 1) (Fin 1) R => M 0 0) (hX i).star_eq
  obtain ⟨y, hy, ⟨w, hw⟩, hqy, hd⟩ := h x xs (fun i => by simpa using hq i 0 0) ε hε
  refine ⟨fun i => Matrix.of (fun _ _ => y i), ?_, ⟨fun i => Matrix.of (fun _ _ => w i), ?_⟩, ?_, ?_⟩
  · intro i
    apply Matrix.ext
    intro j k
    exact (hy i).star_eq
  · apply Matrix.ext
    intro j k
    have hj : j = k := Subsingleton.elim _ _
    simpa [Matrix.sum_apply, Matrix.mul_apply, Fintype.sum_unique, Matrix.one_apply, hj] using hw
  · intro i j k
    have hj : j = k := Subsingleton.elim _ _
    simpa [hj] using hqy i
  · intro i j k
    fin_cases j
    fin_cases k
    exact hd i

lemma approx_equiv {n l : Type*} [Fintype n] [DecidableEq n] [Fintype l] [DecidableEq l]
    (e : n ≃ l) (h : Approx q s n) : Approx q s l := by
  intro x hx hq ε hε
  let f := Matrix.reindexRingEquiv R e
  have hf (u : Matrix n n R) j k : f u j k = u (e.symm j) (e.symm k) := rfl
  have hfi (u : Matrix l l R) j k : f.symm u j k = u (e j) (e k) := rfl
  have hs (i) : IsSelfAdjoint (f.symm (x i)) := by
    apply Matrix.ext
    intro j k
    change star (f.symm (x i) k j) = f.symm (x i) j k
    simp only [hfi]
    exact congrArg (fun M : Matrix l l R => M (e j) (e k)) (hx i).star_eq
  obtain ⟨y, hy, ⟨w, hw⟩, hyq, hd⟩ := h (fun i => f.symm (x i)) hs
    (fun i j k => by simpa only [hfi, e.apply_eq_iff_eq] using hq i (e j) (e k)) ε hε
  refine ⟨fun i => f (y i), ?_, ⟨fun i => f (w i), ?_⟩, ?_, ?_⟩
  · intro i
    apply Matrix.ext
    intro j k
    change star (f (y i) k j) = f (y i) j k
    simp only [hf]
    exact congrArg (fun M : Matrix n n R => M (e.symm j) (e.symm k)) (hy i).star_eq
  · simpa only [map_sum, map_mul, map_one] using congrArg f hw
  · intro i j k
    simpa only [hf, e.symm.apply_eq_iff_eq] using hyq i (e.symm j) (e.symm k)
  · intro i j k
    simpa only [hf, hfi, e.apply_symm_apply] using hd i (e.symm j) (e.symm k)

lemma approx_step [StarRing S] {l n : Type*} [Fintype l] [Fintype n] [DecidableEq l] [DecidableEq n]
    (hqstar : ∀ r, q (star r) = star (q r)) (ha : Approx q s l) (hd : Approx q s n) : Approx q s (l ⊕ n) := by
  intro x hx hxq ε hε
  let A := fun i => (x i).toBlocks₁₁
  let b := fun i => (x i).toBlocks₁₂
  let D := fun i => (x i).toBlocks₂₂
  have hxs (i) (j k : l ⊕ n) : star (x i k j) = x i j k :=
    congrArg (fun M : Matrix (l ⊕ n) (l ⊕ n) R => M j k) (hx i).star_eq
  have Ad (i) : IsSelfAdjoint (A i) := by
    apply Matrix.ext
    intro j k
    exact hxs i (.inl j) (.inl k)
  have Dd (i) : IsSelfAdjoint (D i) := by
    apply Matrix.ext
    intro j k
    exact hxs i (.inr j) (.inr k)
  obtain ⟨a, had, ⟨w, hw⟩, haq, haε⟩ := ha A Ad
    (fun i j k => by change q (x i (.inl j) (.inl k)) = _; simpa using hxq i (.inl j) (.inl k)) ε hε
  let B := -(∑ i, w i * b i)
  have hb (i : ι) (j : l) (k : n) : q (b i j k) = 0 := by
    change q (x i (.inl j) (.inr k)) = 0
    simpa using hxq i (.inl j) (.inr k)
  have hB (j : l) (k : n) : q (B j k) = 0 := by
    simp [B, Matrix.sum_apply, Matrix.mul_apply, map_sum, hb]
  let T := fun i => corr (a i) (b i) B
  have hT (i : ι) (j k : n) : q (T i j k) = 0 := by
    simp [T, corr, Matrix.mul_apply, map_sum, hB, hqstar]
  obtain ⟨e, he, helg, heq, heε⟩ := hd (fun i => D i + T i)
    (fun i => (Dd i).add (corr_sa _ _ _ (had i)))
    (fun i j k => by
      change q (x i (.inr j) (.inr k) + T i j k) = _
      simpa [hT] using hxq i (.inr j) (.inr k)) ε hε
  let y := fun i => fromBlocks (a i) (b i) (b i)ᴴ (e i - T i)
  have hy (i) : IsSelfAdjoint (e i - T i) := (he i).sub (corr_sa _ _ _ (had i))
  refine ⟨y, ?_, block_lg a b e w hw helg, ?_, ?_⟩
  · intro i
    have h₁ : (a i)ᴴ = a i := had i
    have h₂ : (e i - T i)ᴴ = e i - T i := hy i
    change (y i)ᴴ = y i
    simp [y, fromBlocks_conjTranspose, h₁, h₂]
  · intro i j k
    cases j <;> cases k <;> simp [y, haq, hb, hqstar, heq, hT]
  · intro i j k
    rcases j with j|j <;> rcases k with k|k
    · exact haε i j k
    · change ‖x i (.inl j) (.inr k) - x i (.inl j) (.inr k)‖ < ε
      simpa using hε
    · change ‖x i (.inr j) (.inl k) - star (x i (.inl k) (.inr j))‖ < ε
      simpa only [hxs, sub_self, norm_zero] using hε
    · change ‖D i j k - (e i j k - T i j k)‖ < ε
      have eq : D i j k - (e i j k - T i j k) = D i j k + T i j k - e i j k := by abel
      rw [eq]
      exact heε i j k

lemma approx_fin [StarRing S] (hqstar : ∀ r, q (star r) = star (q r))
    (h : Approx q s (Fin 1)) (m : ℕ) : Approx q s (Fin (m+1)) := by
  induction m with
  | zero => exact h
  | succ m ih =>
    exact approx_equiv q s (finSumFinEquiv.trans (finCongr (Nat.add_comm 1 (m+1))))
      (approx_step q s hqstar h ih)

end

lemma lg_recover {ι R : Type*} [Fintype ι] [Ring R] (x z : ι → R) (j : ι) (c : ι → R)
    (h : ∀ i, x i = z i + c i * z j) (hx : LG x) : LG z := by
  classical
  obtain ⟨w, hw⟩ := hx
  refine ⟨fun i => w i + if i = j then ∑ l, w l * c l else 0, ?_⟩
  simpa only [h, mul_add, add_mul, Finset.sum_add_distrib, ← mul_assoc, ← Finset.sum_mul,
    ite_mul, zero_mul, Finset.sum_ite_eq', Finset.mem_univ, if_true] using hw

lemma fixed_fibre {R : Type*} [CStarAlgebra R] (q : R →⋆ₐ[ℂ] ℂ) (k : ℕ)
    (h : HasRR R k) (s : Fin (k+1) → ℂ) (j : Fin (k+1)) (hj : s j ≠ 0) :
    ∀ x : Fin (k+1) → R, (∀ i, IsSelfAdjoint (x i)) → (∀ i, q (x i) = s i) →
      ∀ ε > (0 : ℝ), ∃ y : Fin (k+1) → R, (∀ i, IsSelfAdjoint (y i)) ∧ LG y ∧
        (∀ i, q (y i) = s i) ∧ (∀ i, ‖x i - y i‖ < ε) := by
  classical
  intro x hx hq ε hε
  let c (v : Fin (k+1) → R) i := (s i - q (v i)) / q (v j)
  let F (v : Fin (k+1) → R) i := v i + c v i • v j
  have hqcont : Continuous q := map_continuous q
  have hqc (i : Fin (k+1)) : Continuous (fun v : Fin (k+1) → R => q (v i)) := hqcont.comp (continuous_apply i)
  have hne : q (x j) ≠ 0 := hq j ▸ hj
  have hF : ContinuousAt F x := by
    apply continuousAt_pi.mpr
    intro i
    exact (continuous_apply i).continuousAt.add (((continuousAt_const.sub (hqc i).continuousAt).div
      (hqc j).continuousAt hne).smul (continuous_apply j).continuousAt)
  have hF₀ : F x = x := by
    funext i
    simp [F, c, hq]
  obtain ⟨δ₁, hδ₁, hFδ⟩ := Metric.continuousAt_iff.mp hF ε hε
  obtain ⟨δ₂, hδ₂, hQδ⟩ := Metric.continuousAt_iff.mp (hqc j).continuousAt ‖q (x j)‖ (norm_pos_iff.mpr hne)
  obtain ⟨v, hv, hvδ, hvu⟩ := h x hx (min δ₁ δ₂) (lt_min hδ₁ hδ₂)
  have hvd : dist v x < min δ₁ δ₂ := by
    rw [dist_comm, dist_eq_norm, pi_norm_lt_iff (lt_min hδ₁ hδ₂)]
    exact hvδ
  have hvne : q (v j) ≠ 0 := by
    intro H
    have hn := hQδ (lt_of_lt_of_le hvd (min_le_right _ _))
    change dist (q (v j)) (q (x j)) < _ at hn
    simp [H] at hn
  have hyδ := hFδ (lt_of_lt_of_le hvd (min_le_left _ _))
  rw [hF₀, dist_comm, dist_eq_norm, pi_norm_lt_iff hε] at hyδ
  have hs i : star (s i) = s i := by rw [← hq i, ← map_star, (hx i).star_eq]
  have hvs i : star (q (v i)) = q (v i) := by rw [← map_star, (hv i).star_eq]
  have hcs i : star (c v i) = c v i := by simp [c, star_div₀, star_sub, hs, hvs]
  have hFq i : q (F v i) = s i := by
    change q (v i + c v i • v j) = _
    rw [map_add, map_smul]
    change q (v i) + c v i * q (v j) = _
    dsimp [c]
    rw [div_mul_cancel₀ _ hvne]
    ring
  have hre (i : Fin (k+1)) : v i = F v i + (algebraMap ℂ R (- ((s i - q (v i)) / s j))) * F v j := by
    have h₁ : F v j = (s j / q (v j)) • v j := by
      rw [show F v j = (1 : ℂ) • v j + c v j • v j by simp [F], ← add_smul]
      congr 1
      dsimp [c]
      field_simp
      ring
    rw [← Algebra.smul_def, h₁, smul_smul]
    have h₂ : -((s i - q (v i)) / s j) * (s j / q (v j)) = -c v i := by
      dsimp [c]
      field_simp
    rw [h₂, neg_smul]
    simp [F]
  refine ⟨F v, ?_, lg_recover v (F v) j _ hre (lg_of_unit v hvu), hFq, hyδ⟩
  intro i
  change star (v i + c v i • v j) = _
  rw [star_add, star_smul, (hv i).star_eq, (hv j).star_eq, hcs]

set_option maxHeartbeats 1000000 in
lemma entry_norm {R : Type*} [CStarAlgebra R] [PartialOrder R] [StarOrderedRing R] (m : ℕ)
    {ε : ℝ} (hε : 0 < ε) : ∃ δ > (0 : ℝ), ∀ X Y : CStarMatrix (Fin (m+1)) (Fin (m+1)) R,
      (∀ j k, ‖X j k - Y j k‖ < δ) → ‖X - Y‖ < ε := by
  let f := CStarMatrix.ofMatrixL (m := Fin (m+1)) (n := Fin (m+1)) (A := R)
  have hf : ContinuousAt f (0 : Matrix (Fin (m+1)) (Fin (m+1)) R) := f.continuous.continuousAt
  obtain ⟨δ, hδ, hd⟩ := Metric.continuousAt_iff.mp hf ε hε
  refine ⟨δ, hδ, ?_⟩
  intro X Y h
  let M := CStarMatrix.ofMatrix.symm X - CStarMatrix.ofMatrix.symm Y
  have h₁ : ‖M‖ < δ := (Matrix.norm_lt_iff hδ).2 h
  have h₂ := hd (x := M) (by simpa [dist_eq_norm] using h₁)
  have h₃ : f M = X - Y := rfl
  simpa only [dist_eq_norm, map_zero, sub_zero, h₃] using h₂

section
variable {A : Type*} [NonUnitalCStarAlgebra A] [PartialOrder A] [StarOrderedRing A]
  {n : Type*} [Fintype n] [DecidableEq n]

def aug (A : Type*) [NonUnitalCStarAlgebra A] : Unitization ℂ A →⋆ₐ[ℂ] ℂ where
  toAlgHom := Unitization.fstHom ℂ A
  map_star' := fun _ => rfl

noncomputable def embed : Unitization ℂ (CStarMatrix n n A) →⋆ₐ[ℂ] CStarMatrix n n (Unitization ℂ A) :=
  Unitization.starLift (CStarMatrix.mapₙₐ (Unitization.inrNonUnitalStarAlgHom ℂ A))

lemma embed_apply (x : Unitization ℂ (CStarMatrix n n A)) (j k : n) :
    embed x j k = ⟨(if j = k then x.fst else 0), x.snd j k⟩ := by
  change ((algebraMap ℂ (CStarMatrix n n (Unitization ℂ A)) x.fst) j k +
    ((x.snd j k : A) : Unitization ℂ A)) = _
  rw [CStarMatrix.algebraMap_apply]
  split
  · apply Unitization.ext
    · change x.fst + 0 = x.fst
      exact add_zero _
    · change 0 + x.snd j k = x.snd j k
      exact zero_add _
  · rw [zero_add]
    rfl

lemma embed_inj [Nonempty n] : Function.Injective (embed (A := A) (n := n)) := by
  intro x y h
  apply Unitization.ext
  · let j : n := Classical.choice ‹Nonempty n›
    simpa [embed_apply] using congrArg (fun M : CStarMatrix n n (Unitization ℂ A) => (M j j).fst) h
  · apply CStarMatrix.ext
    intro j k
    simpa [embed_apply] using congrArg (fun M : CStarMatrix n n (Unitization ℂ A) => (M j k).snd) h

lemma embed_range (X : CStarMatrix n n (Unitization ℂ A)) (s : ℂ)
    (h : ∀ j k, (X j k).fst = if j = k then s else 0) : ∃ x, embed x = X := by
  refine ⟨⟨s, CStarMatrix.ofMatrix (Matrix.of fun j k => (X j k).snd)⟩, ?_⟩
  apply CStarMatrix.ext
  intro j k
  rw [embed_apply]
  apply Unitization.ext
  · exact (h j k).symm
  · rfl

end

lemma unit_reflect {R S : Type*} [CStarAlgebra R] [CStarAlgebra S] (f : R →⋆ₐ[ℂ] S)
    (hf : Function.Injective f) {a : R} (ha : IsSelfAdjoint a) (h : IsUnit (f a)) : IsUnit a := by
  rw [← spectrum.zero_notMem_iff ℝ, ← ha.map_spectrum_real f hf]
  exact (spectrum.zero_notMem_iff ℝ).2 h

set_option maxHeartbeats 1000000 in
lemma rr_mat {R : Type*} [CStarAlgebra R] [PartialOrder R] [StarOrderedRing R] (m k : ℕ)
    (h : HasRR R k) : HasRR (CStarMatrix (Fin (m+1)) (Fin (m+1)) R) k := by
  letI : StarRing PUnit.{1} := {
    star := id
    star_involutive := fun _ => rfl
    star_mul := fun _ _ => rfl
    star_add := fun _ _ => rfl }
  let q : R →+* PUnit.{1} := ⟨⟨⟨fun _ => PUnit.unit, rfl⟩, fun _ _ => rfl⟩, rfl, fun _ _ => rfl⟩
  let s : Fin (k+1) → PUnit.{1} := fun _ => PUnit.unit
  have h₁ : Approx q s (Fin 1) := approx_one q s (by
    intro x hx _ ε hε
    obtain ⟨y, hy, hd, hu⟩ := h x hx ε hε
    exact ⟨y, hy, lg_of_unit y hu, fun _ => Subsingleton.elim _ _, hd⟩)
  have H := approx_fin q s (fun _ => Subsingleton.elim _ _) h₁ m
  intro x hx ε hε
  obtain ⟨δ, hδ, hd⟩ := entry_norm (R := R) m hε
  obtain ⟨y, hy, hlg, _, hxy⟩ := H (fun i => CStarMatrix.ofMatrix.symm (x i)) hx
    (fun _ _ _ => Subsingleton.elim _ _) δ hδ
  let Y := fun i => CStarMatrix.ofMatrix (y i)
  exact ⟨Y, hy, fun i => hd _ _ (hxy i), lg_unit Y hlg⟩

lemma shift_aux {A : Type*} [NonUnitalCStarAlgebra A] (k : ℕ)
    (x : Fin (k+1) → Unitization ℂ A) (hx : ∀ i, IsSelfAdjoint (x i))
    (ε : ℝ) (hε : 0 < ε) : ∃ z : Fin (k+1) → Unitization ℂ A,
      (∀ i, IsSelfAdjoint (z i)) ∧ (∀ i, ‖x i - z i‖ ≤ ε / 2) ∧ (z 0).fst ≠ 0 := by
  classical
  let T := Unitization ℂ A
  let t : ℂ := if (x 0).fst = 0 then ((ε / 2 : ℝ) : ℂ) else 0
  let x' : Fin (k+1) → T := fun i => if i = 0 then x i + algebraMap ℂ T t else x i
  have htstar : star t = t := by
    dsimp [t]
    split
    · exact Complex.conj_ofReal _
    · exact star_zero _
  have hx' (i) : IsSelfAdjoint (x' i) := by
    by_cases h0 : i = 0
    · simp only [x', h0, if_true]
      refine (hx 0).add ?_
      change (⟨star t, star (0 : A)⟩ : T) = ⟨t, 0⟩
      rw [htstar, star_zero]
    · simpa [x', h0] using hx i
  have hnear (i) : ‖x i - x' i‖ ≤ ε / 2 := by
    by_cases h0 : i = 0
    · rw [show x' i = x i + algebraMap ℂ T t by simp [x', h0]]
      rw [show x i - (x i + algebraMap ℂ T t) = -algebraMap ℂ T t by abel, norm_neg, norm_algebraMap']
      dsimp [t]
      split <;> simp [Real.norm_eq_abs, abs_of_pos hε, (half_pos hε).le]
    · simp [x', h0, (half_pos hε).le]
  refine ⟨x', hx', hnear, ?_⟩
  change (x 0 + algebraMap ℂ T t).fst ≠ 0
  change (x 0).fst + t ≠ 0
  by_cases h0 : (x 0).fst = 0 <;> simp [t, h0, hε.ne']

set_option maxHeartbeats 2000000 in
lemma rr_nu_mat {A : Type*} [NonUnitalCStarAlgebra A] [PartialOrder A] [StarOrderedRing A] (m k : ℕ)
    (h : HasRR (Unitization ℂ A) k) :
    HasRR (Unitization ℂ (CStarMatrix (Fin (m+1)) (Fin (m+1)) A)) k := by
  classical
  let N := Fin (m+1)
  let R := Unitization ℂ A
  let T := Unitization ℂ (CStarMatrix N N A)
  letI : PartialOrder R := CStarAlgebra.spectralOrder R
  letI : StarOrderedRing R := CStarAlgebra.spectralOrderedRing R
  let f : T →⋆ₐ[ℂ] CStarMatrix N N R := embed
  have hf : Function.Injective f := embed_inj
  have fnorm (v : T) : ‖f v‖ = ‖v‖ := NonUnitalStarAlgHom.norm_map f hf v
  intro x hx ε hε
  obtain ⟨x', hx', hnear, hs⟩ := shift_aux k x hx ε hε
  let s : Fin (k+1) → ℂ := fun i => (x' i).fst
  let q := aug A
  have H := approx_fin q.toRingHom s (map_star q)
    (approx_one q.toRingHom s (fixed_fibre q k h s 0 hs)) m
  obtain ⟨δ, hδ, hd⟩ := entry_norm (R := R) m (half_pos hε)
  let X := fun i => f (x' i)
  have hX i : IsSelfAdjoint (X i) := by
    change star (f (x' i)) = f (x' i)
    rw [← map_star, (hx' i).star_eq]
  have hXq i j l : q (X i j l) = if j = l then s i else 0 := by
    change (embed (x' i) j l).fst = _
    rw [embed_apply]
  obtain ⟨Y, hY, hlg, hYq, hXY⟩ := H (fun i => CStarMatrix.ofMatrix.symm (X i)) hX hXq δ hδ
  have hpre (i) : ∃ v : T, f v = CStarMatrix.ofMatrix (Y i) :=
    embed_range _ (s i) (hYq i)
  choose y hy using hpre
  have hys (i) : IsSelfAdjoint (y i) := by
    apply hf
    rw [map_star, hy]
    exact hY i
  have hYY : IsUnit (∑ i, star (f (y i)) * f (y i)) := by
    simp only [hy]
    exact lg_unit (fun i => CStarMatrix.ofMatrix (Y i)) hlg
  have hsa : IsSelfAdjoint (∑ i, star (y i) * y i) := by
    change star (∑ i, star (y i) * y i) = _
    simp [star_sum, star_mul]
  refine ⟨y, hys, ?_, unit_reflect f hf hsa (by simpa only [map_sum, map_mul, map_star] using hYY)⟩
  intro i
  have hclose : ‖x' i - y i‖ < ε / 2 := by
    rw [← fnorm, map_sub, hy]
    exact hd _ _ (hXY i)
  calc
    ‖x i - y i‖ ≤ ‖x i - x' i‖ + ‖x' i - y i‖ := by
      convert norm_add_le (x i - x' i) (x' i - y i) using 1
      rw [sub_add_sub_cancel]
    _ < ε := by linarith [hnear i]

end OMA

theorem OMA.solution : type_of% @OMA.S_mo_351520.main := by
  constructor
  · intro A _ _ _ n hn
    obtain ⟨m, rfl⟩ : ∃ m, n = m + 1 := ⟨n - 1, by omega⟩
    exact OMA.rank_mono (OMA.rr_mat m)
  · intro B _ _ _ n hn
    obtain ⟨m, rfl⟩ : ∃ m, n = m + 1 := ⟨n - 1, by omega⟩
    exact OMA.rank_mono (OMA.rr_nu_mat m)
