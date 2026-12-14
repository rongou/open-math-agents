import OMAStatements.S_mo_268988
import Mathlib
-- Credit: @pankajarm
open Set Filter Topology

namespace OMA.X268988
open OMA.S_mo_268988

def Good (T : Torus) (A : Factor) : Prop :=
  (∀ l ∈ T.Γ, ∀ k ∈ T.Γ, ∀ z, A (l+k) z = A l (z+k) * A k z) ∧ (∀ l ∈ T.Γ, ∀ z, A l z ≠ 0)

lemma good_zero {T : Torus} {A : Factor} (h : Good T A) (z : ℂ) : A 0 z = 1 := by
  have h1 := h.1 0 T.Γ.zero_mem 0 T.Γ.zero_mem z
  rw [add_zero, add_zero] at h1
  have h2 := h.2 0 T.Γ.zero_mem z
  exact (mul_left_cancel₀ h2 (by rw [mul_one]; exact h1)).symm

lemma point_pow_apply (T : Torus) (p : ℂ) (d : ℕ) (l z : ℂ) :
    (point T p ^ d) l z = (T.j l (z - p)) ^ d := by
  simp [point, Pi.pow_apply]

lemma point_pow_inv_apply (T : Torus) (p : ℂ) (d : ℕ) (l z : ℂ) :
    (point T p ^ d)⁻¹ l z = ((T.j l (z - p)) ^ d)⁻¹ := by
  simp [point, Pi.pow_apply, Pi.inv_apply]

lemma good_point (T : Torus) (p : ℂ) (d : ℕ) : Good T (point T p ^ d) := by
  refine ⟨fun l hl k hk z => ?_, fun l hl z => ?_⟩
  · simp only [point_pow_apply]
    rw [T.cocycle l hl k hk (z - p), mul_pow]
    congr 2; ring_nf
  · rw [point_pow_apply]; exact pow_ne_zero _ (T.unit _ _)

lemma good_point_inv (T : Torus) (p : ℂ) (d : ℕ) : Good T (point T p ^ d)⁻¹ := by
  refine ⟨fun l hl k hk z => ?_, fun l hl z => ?_⟩
  · simp only [point_pow_inv_apply]
    rw [T.cocycle l hl k hk (z - p), mul_pow, mul_inv]
    congr 3; ring_nf
  · rw [point_pow_inv_apply]; exact inv_ne_zero (pow_ne_zero _ (T.unit _ _))

lemma good_chi (T : Torus) (χ : ℂ → ℂ) (h1 : ∀ l ∈ T.Γ, ‖χ l‖ = 1)
    (h2 : ∀ l ∈ T.Γ, ∀ k ∈ T.Γ, χ (l+k) = χ l * χ k) : Good T (fun l _ => χ l) := by
  refine ⟨fun l hl k hk z => h2 l hl k hk, fun l hl z => ?_⟩
  intro h; have := h1 l hl; simp only at h; rw [h] at this; simp at this

lemma good_of_line {T : Torus} {A : Factor} (h : Line T A) : Good T A := by
  rcases h with ⟨d, p, -, rfl | rfl⟩ | ⟨χ, h1, h2, rfl⟩
  · exact good_point T p d
  · exact good_point_inv T p d
  · exact good_chi T χ h1 h2

lemma same_equiv {T : Torus} {A : Factor} (h : Good T A) : Equivalence (Same T A) := by
  refine ⟨fun p => ⟨0, T.Γ.zero_mem, by simp, by rw [good_zero h]; simp⟩, ?_, ?_⟩
  · rintro p q ⟨l, hl, h1, h2⟩
    refine ⟨-l, T.Γ.neg_mem hl, by rw [h1]; ring, ?_⟩
    have := h.1 (-l) (T.Γ.neg_mem hl) l hl p.1
    rw [neg_add_cancel, good_zero h] at this
    rw [h2, h1, ← mul_assoc, ← this, one_mul]
  · rintro p q r ⟨l, hl, h1, h2⟩ ⟨k, hk, h3, h4⟩
    refine ⟨k + l, T.Γ.add_mem hk hl, by rw [h3, h1]; ring, ?_⟩
    rw [h4, h1, h2, h.1 k hk l hl, mul_assoc]

lemma claim1 {T : Torus} {A : Factor} (h : Good T A) (p q : Plane) :
    Quot.mk (Same T A) p = Quot.mk _ q ↔ Same T A p q := by
  constructor
  · intro hpq
    exact (same_equiv h).eqvGen_iff.1 (Quot.eqvGen_exact hpq)
  · intro hpq; exact Quot.sound hpq

lemma claim2 (T : Torus) (p : ℂ) :
    ∃ f, Sect T (point T p) f ∧ (∀ z, f z = 0 ↔ z-p ∈ T.Γ) ∧ deriv f p ≠ 0 := by
  refine ⟨fun z => T.θ (z - p), ⟨?_, ?_⟩, ?_, ?_⟩
  · exact T.entire.comp (differentiable_id.sub_const p)
  · intro l hl z
    simp only [point]
    rw [← T.law l hl]; congr 1; ring
  · intro z; exact T.zeros _
  · have : deriv (fun z => T.θ (z - p)) p = deriv T.θ (p - p) := deriv_comp_sub_const _ _ _
    rw [this, sub_self]; exact T.simple

lemma claim3 (A : Factor) : normal A = A := by
  funext l z
  simp [normal]

lemma claim4 {T : Torus} {A : Factor} (h : Good T A) : LogVolume T A := by
  refine ⟨fun _ => 1, differentiable_const _, fun _ => one_ne_zero, ?_⟩
  intro l hl z t ht
  have hA := h.2 l hl z
  have hj : jac A l z t = A l z := by
    simp [jac]
  rw [hj]
  field_simp

/-- Liouville for a function whose norm is periodic. -/
lemma liouville_per {B : Torus} {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
    {g : ℂ → E} (hg : Differentiable ℂ g)
    (hp : ∀ l ∈ B.Γ, ∀ x, ‖g (x + l)‖ = ‖g x‖) (x y : ℂ) : g x = g y := by
  apply hg.apply_eq_apply_of_bounded
  obtain ⟨R, hR⟩ := (B.compact.image_of_continuousOn hg.continuous.continuousOn).isBounded
    |>.subset_closedBall 0
  refine Metric.isBounded_closedBall (x := (0 : E)) (r := R) |>.subset ?_
  rintro _ ⟨z, rfl⟩
  obtain ⟨w, hw, hzw⟩ := B.reps z
  have := hp (z - w) hzw w
  rw [add_sub_cancel] at this
  have h2 := hR ⟨w, hw, rfl⟩
  simp only [Metric.mem_closedBall, dist_zero_right] at h2 ⊢
  rw [this]; exact h2

lemma liouville_per' {B : Torus} {g : ℂ → ℂ} (hg : Differentiable ℂ g)
    (hp : ∀ l ∈ B.Γ, ∀ x, g (x + l) = g x) (x y : ℂ) : g x = g y :=
  liouville_per (B := B) hg (fun l hl x => by rw [hp l hl x]) x y

lemma countable_exists_not_mem {C : Set ℂ} (hC : C.Countable) {ε : ℝ} (hε : 0 < ε) :
    ∃ u, ‖u‖ ≤ ε ∧ u ∉ C := by
  have hd := hC.dense_compl ℝ
  obtain ⟨u, hu1, hu2⟩ := hd.inter_open_nonempty (Metric.ball 0 ε) Metric.isOpen_ball
    ⟨0, Metric.mem_ball_self hε⟩
  refine ⟨u, ?_, hu2⟩
  have := Metric.mem_ball.1 hu1
  rw [dist_zero_right] at this; exact this.le

lemma zero_of_countable {f : ℂ → ℂ} (hf : Continuous f) {C : Set ℂ} (hC : C.Countable)
    (h : ∀ z, z ∉ C → f z = 0) (z : ℂ) : f z = 0 := by
  have hd := hC.dense_compl ℝ
  have : EqOn f 0 Cᶜ := fun w hw => h w hw
  exact congrFun (hf.ext_on hd continuous_const this) z

lemma elliptic_zero {T : Torus} {A : Factor} (_h : Good T A) : Elliptic T A zeroSection := by
  refine ⟨T, id, 0, differentiable_id, differentiable_const _, fun x => Or.inl (by simp), ?_, ?_, ?_⟩
  · intro l hl; exact ⟨l, hl, fun x => ⟨rfl, by simp⟩⟩
  · rintro x y ⟨l, hl, h1, -⟩
    simp only [id] at h1; rw [h1]; simpa using hl
  · ext ⟨a, b⟩
    simp only [zeroSection, mem_ofPred_eq, Same, id, Pi.zero_apply, mul_zero]
    constructor
    · rintro rfl; exact ⟨a, 0, T.Γ.zero_mem, by simp, rfl⟩
    · rintro ⟨x, l, hl, -, rfl⟩; rfl

end OMA.X268988

namespace OMA.X268988
open OMA.S_mo_268988

lemma theta_zero (T : Torus) : T.θ 0 = 0 := (T.zeros 0).2 T.Γ.zero_mem

lemma countable_shift (T : Torus) (p : ℂ) : {z : ℂ | z - p ∈ T.Γ}.Countable := by
  refine (T.count.image (fun g => g + p)).mono ?_
  intro z hz; exact ⟨z - p, hz, by ring⟩

lemma sect_neg_zero (T : Torus) (p : ℂ) (N : ℕ) (hN : 0 < N) (f : ℂ → ℂ)
    (hf : Sect T ((point T p ^ N)⁻¹) f) (z : ℂ) : f z = 0 := by
  set h : ℂ → ℂ := fun z => f z * T.θ (z - p) ^ N with hh
  have hd : Differentiable ℂ h :=
    hf.1.mul ((T.entire.comp (differentiable_id.sub_const p)).pow N)
  have hper : ∀ l ∈ T.Γ, ∀ x, h (x + l) = h x := by
    intro l hl x
    simp only [hh]
    rw [hf.2 l hl x, point_pow_inv_apply, show x + l - p = (x - p) + l by ring, T.law l hl,
      mul_pow]
    have := pow_ne_zero N (T.unit l (x - p))
    field_simp
  have h0 : ∀ x, h x = 0 := by
    intro x
    rw [liouville_per' (B := T) hd hper x p]
    simp [hh, theta_zero, zero_pow hN.ne']
  refine zero_of_countable hf.1.continuous (countable_shift T p) (fun w hw => ?_) z
  have := h0 w
  simp only [hh] at this
  rcases mul_eq_zero.1 this with h1 | h1
  · exact h1
  · exact absurd ((T.zeros _).1 (pow_eq_zero_iff hN.ne' |>.1 h1)) hw

def Neg (T : Torus) (A : Factor) : Prop := ∃ d : ℕ, ∃ p : ℂ, 0 < d ∧ A = (point T p ^ d)⁻¹

lemma not_ample_neg {T : Torus} {A : Factor} (hA : Neg T A) : ¬ Ample T A := by
  rintro ⟨n, hn, S, hS, hbpf, -, -⟩
  obtain ⟨d, p, hd, rfl⟩ := hA
  obtain ⟨f, hfS, hf⟩ := hbpf 0
  apply hf
  have : ((point T p ^ d)⁻¹) ^ n = (point T p ^ (d * n))⁻¹ := by rw [inv_pow, pow_mul]
  have h2 := hS f hfS
  rw [this] at h2
  exact sect_neg_zero T p (d * n) (Nat.mul_pos hd hn) f h2 0

lemma not_ample_norm {T : Torus} {A : Factor}
    (h : ∀ n : ℕ, ∀ l ∈ T.Γ, ∀ z, ‖(A ^ n) l z‖ = 1) : ¬ Ample T A := by
  rintro ⟨n, hn, S, hS, -, -, htan⟩
  obtain ⟨f, hf, g, hg, -, hne⟩ := htan 0
  have hc : ∀ (u : ℂ → ℂ), u ∈ S → ∀ x y, u x = u y := by
    intro u hu x y
    refine liouville_per (B := T) (hS u hu).1 (fun l hl x => ?_) x y
    rw [(hS u hu).2 l hl x, norm_mul, h n l hl x, one_mul]
  apply hne
  have : f / g = fun _ => f 0 / g 0 := by
    funext x; simp only [Pi.div_apply]; rw [hc f hf x 0, hc g hg x 0]
  rw [this]; simp

/-! Theta products -/

def sec (T : Torus) (m : ℕ) (a c b : ℂ) : ℂ → ℂ :=
  fun z => T.θ (z - a) * T.θ (z - c) * T.θ (z - b) ^ m

lemma sec_diff (T : Torus) (m : ℕ) (a c b : ℂ) : Differentiable ℂ (sec T m a c b) := by
  unfold sec
  have h : ∀ a, Differentiable ℂ (fun z => T.θ (z - a)) :=
    fun a => T.entire.comp (differentiable_id.sub_const a)
  exact ((h a).mul (h c)).mul ((h b).pow m)

lemma sec_sect (T : Torus) (p : ℂ) (m : ℕ) (a c b : ℂ) (h : a + c + m * b = (m + 2) * p) :
    Sect T (point T p ^ (m + 2)) (sec T m a c b) := by
  refine ⟨sec_diff T m a c b, fun l hl z => ?_⟩
  obtain ⟨α, β, hj⟩ := T.affineExp l hl
  have hθ : ∀ a, T.θ (z + l - a) = α * Complex.exp (β * (z - a)) * T.θ (z - a) := by
    intro a; rw [show z + l - a = (z - a) + l by ring, T.law l hl, hj]
  have e1 : Complex.exp (β * (z - a)) * Complex.exp (β * (z - c)) *
      Complex.exp (β * (z - b)) ^ m = Complex.exp (β * (z - p)) ^ (m + 2) := by
    rw [← Complex.exp_add, ← Complex.exp_nat_mul, ← Complex.exp_add, ← Complex.exp_nat_mul]
    congr 1; push_cast; linear_combination (-β) * h
  simp only [sec, point_pow_apply, hθ, hj]
  linear_combination (α ^ (m + 2) * T.θ (z - a) * T.θ (z - c) * T.θ (z - b) ^ m) * e1

lemma exists_not_mem_shift (T : Torus) (z : ℂ) : ∃ a, z - a ∉ T.Γ := by
  obtain ⟨a, -, ha⟩ := countable_exists_not_mem ((T.count.image (fun g => z - g))) one_pos
  refine ⟨a, fun h => ha ⟨z - a, h, by ring⟩⟩

lemma exists_bc (T : Torus) (p : ℂ) (m : ℕ) (hm : 1 ≤ m) (a w : ℂ) :
    ∃ b c, a + c + m * b = (m + 2) * p ∧ w - c ∉ T.Γ ∧ w - b ∉ T.Γ := by
  have hm0 : (m : ℂ) ≠ 0 := by exact_mod_cast (show m ≠ 0 by omega)
  obtain ⟨b, -, hb⟩ := countable_exists_not_mem
    ((T.count.image (fun g => w - g)).union
      (T.count.image (fun g => (g - w + (m + 2) * p - a) / m))) one_pos
  refine ⟨b, (m + 2) * p - a - m * b, by ring, fun h => hb (Or.inr ⟨_, h, ?_⟩),
    fun h => hb (Or.inl ⟨_, h, by ring⟩)⟩
  field_simp; ring

def Fam (T : Torus) (p : ℂ) (m : ℕ) : Set (ℂ → ℂ) :=
  {f | ∃ a c b, a + c + m * b = (m + 2) * p ∧ f = sec T m a c b}

lemma fam_bpf (T : Torus) (p : ℂ) (m : ℕ) (hm : 1 ≤ m) (z : ℂ) :
    ∃ g ∈ Fam T p m, g z ≠ 0 := by
  obtain ⟨a, ha⟩ := exists_not_mem_shift T z
  obtain ⟨b, c, h, hc, hb⟩ := exists_bc T p m hm a z
  refine ⟨_, ⟨a, c, b, h, rfl⟩, ?_⟩
  simp only [sec]
  refine mul_ne_zero (mul_ne_zero ?_ ?_) (pow_ne_zero _ ?_) <;> rw [Ne, T.zeros] <;> assumption

lemma fam_sep (T : Torus) (p : ℂ) (m : ℕ) (hm : 1 ≤ m) (z w : ℂ) (hzw : z - w ∉ T.Γ) :
    ∃ f ∈ Fam T p m, ∃ g ∈ Fam T p m, f z * g w ≠ f w * g z := by
  obtain ⟨b, c, h, hc, hb⟩ := exists_bc T p m hm z w
  obtain ⟨g, hg, hgz⟩ := fam_bpf T p m hm z
  refine ⟨_, ⟨z, c, b, h, rfl⟩, g, hg, ?_⟩
  have h1 : sec T m z c b z = 0 := by simp [sec, theta_zero]
  have hwz : w - z ∉ T.Γ := fun h' => hzw (by simpa using T.Γ.neg_mem h')
  have h2 : sec T m z c b w ≠ 0 := by
    simp only [sec]
    refine mul_ne_zero (mul_ne_zero ?_ ?_) (pow_ne_zero _ ?_) <;> rw [Ne, T.zeros] <;> assumption
  rw [h1, zero_mul]
  exact (mul_ne_zero h2 hgz).symm

lemma fam_tan (T : Torus) (p : ℂ) (m : ℕ) (hm : 1 ≤ m) (z : ℂ) :
    ∃ f ∈ Fam T p m, ∃ g ∈ Fam T p m, g z ≠ 0 ∧ deriv (f / g) z ≠ 0 := by
  obtain ⟨b, c, h, hc, hb⟩ := exists_bc T p m hm z z
  obtain ⟨g, hg, hgz⟩ := fam_bpf T p m hm z
  refine ⟨_, ⟨z, c, b, h, rfl⟩, g, hg, hgz, ?_⟩
  obtain ⟨a', c', b', -, rfl⟩ := hg
  set R : ℂ → ℂ := fun x => T.θ (x - c) * T.θ (x - b) ^ m with hR
  have hRd : Differentiable ℂ R :=
    (T.entire.comp (differentiable_id.sub_const c)).mul
      ((T.entire.comp (differentiable_id.sub_const b)).pow m)
  have hRz : R z ≠ 0 := by
    simp only [hR]
    refine mul_ne_zero ?_ (pow_ne_zero _ ?_) <;> rw [Ne, T.zeros] <;> assumption
  have hθd : HasDerivAt (fun x => T.θ (x - z)) (deriv T.θ 0) z := by
    have := (T.entire (z - z)).hasDerivAt.comp_sub_const z z
    rwa [sub_self] at this
  have hfd : HasDerivAt (sec T m z c b) (deriv T.θ 0 * R z + T.θ (z - z) * deriv R z) z := by
    have he : sec T m z c b = (fun x => T.θ (x - z)) * R := by
      funext x; simp only [sec, hR, Pi.mul_apply]; ring
    rw [he]; exact hθd.mul (hRd z).hasDerivAt
  rw [sub_self, theta_zero, zero_mul, add_zero] at hfd
  have hf0 : sec T m z c b z = 0 := by simp [sec, theta_zero]
  have := hfd.div (sec_diff T m a' c' b' z).hasDerivAt hgz
  rw [this.deriv, hf0, zero_mul, sub_zero]
  exact div_ne_zero (mul_ne_zero (mul_ne_zero T.simple hRz) hgz) (pow_ne_zero _ hgz)

end OMA.X268988

namespace OMA.X268988
open OMA.S_mo_268988

open Classical in
lemma finset_cover {X α : Type*} [TopologicalSpace X] {C : Set X} (hC : IsCompact C)
    (Fm : Set α) (P : Finset α → X → Prop) (mono : ∀ S S' y, S ⊆ S' → P S y → P S' y)
    (loc : ∀ x ∈ C, ∃ S : Finset α, ↑S ⊆ Fm ∧ ∀ᶠ y in 𝓝 x, P S y) :
    ∃ S : Finset α, ↑S ⊆ Fm ∧ ∀ y ∈ C, P S y := by
  refine hC.induction_on (p := fun s => ∃ S : Finset α, ↑S ⊆ Fm ∧ ∀ y ∈ s, P S y)
    ⟨∅, by simp, by simp⟩ ?_ ?_ ?_
  · rintro s t hst ⟨S, hS, h⟩; exact ⟨S, hS, fun y hy => h y (hst hy)⟩
  · rintro s t ⟨S, hS, h⟩ ⟨S', hS', h'⟩
    refine ⟨S ∪ S', by push_cast; exact union_subset hS hS', ?_⟩
    rintro y (hy | hy)
    · exact mono _ _ _ Finset.subset_union_left (h y hy)
    · exact mono _ _ _ Finset.subset_union_right (h' y hy)
  · intro x hx
    obtain ⟨S, hS, h⟩ := loc x hx
    exact ⟨{y | P S y}, mem_nhdsWithin_of_mem_nhds h, S, hS, fun y hy => hy⟩

open Classical in
lemma pair_sub {Fm : Set (ℂ → ℂ)} {f g : ℂ → ℂ} (hf : f ∈ Fm) (hg : g ∈ Fm) :
    ↑({f, g} : Finset (ℂ → ℂ)) ⊆ Fm := by
  classical
  intro u hu; simp at hu; rcases hu with rfl | rfl <;> assumption

open Classical in
lemma ample_of_fam (T : Torus) (A : Factor) (hA : ∀ l ∈ T.Γ, ∀ z, A l z ≠ 0)
    (Fm : Set (ℂ → ℂ)) (hF : ∀ f ∈ Fm, Sect T A f)
    (bpf0 : ∀ z, ∃ g ∈ Fm, g z ≠ 0)
    (sep0 : ∀ z w, z - w ∉ T.Γ → ∃ f ∈ Fm, ∃ g ∈ Fm, f z * g w ≠ f w * g z)
    (tan0 : ∀ z, ∃ f ∈ Fm, ∃ g ∈ Fm, g z ≠ 0 ∧ deriv (f / g) z ≠ 0) :
    ∃ S : Finset (ℂ → ℂ), (∀ f ∈ S, Sect T A f) ∧ (∀ z, ∃ f ∈ S, f z ≠ 0) ∧
      (∀ z w, (∀ f ∈ S, ∀ g ∈ S, f z * g w = f w * g z) → z - w ∈ T.Γ) ∧
      (∀ z, ∃ f ∈ S, ∃ g ∈ S, g z ≠ 0 ∧ deriv (f / g) z ≠ 0) := by
  obtain ⟨S1, hS1, h1⟩ := finset_cover T.compact Fm (fun S z => ∃ f ∈ S, f z ≠ 0)
    (fun S S' y hSS ⟨f, hf, h⟩ => ⟨f, hSS hf, h⟩) (by
      intro x _
      obtain ⟨g, hg, hgx⟩ := bpf0 x
      exact ⟨{g}, by simpa using hg, ((hF g hg).1.continuous.continuousAt.eventually_ne hgx).mono
        fun y hy => ⟨g, Finset.mem_singleton_self _, hy⟩⟩)
  obtain ⟨S2, hS2, h2⟩ := finset_cover T.compact Fm
    (fun S z => ∃ f ∈ S, ∃ g ∈ S, g z ≠ 0 ∧ deriv (f / g) z ≠ 0)
    (fun S S' y hSS ⟨f, hf, g, hg, h⟩ => ⟨f, hSS hf, g, hSS hg, h⟩) (by
      intro x _
      obtain ⟨f, hf, g, hg, hgx, hdx⟩ := tan0 x
      have ha : AnalyticAt ℂ (f / g) x :=
        ((hF f hf).1.analyticAt x).div ((hF g hg).1.analyticAt x) hgx
      refine ⟨{f, g}, pair_sub hf hg, ?_⟩
      filter_upwards [(hF g hg).1.continuous.continuousAt.eventually_ne hgx,
        ha.deriv.continuousAt.eventually_ne hdx] with y hy1 hy2
      exact ⟨f, by simp, g, by simp, hy1, hy2⟩)
  obtain ⟨S3, hS3, h3⟩ := finset_cover (T.compact.prod T.compact) Fm
    (fun S y => (∀ f ∈ S, ∀ g ∈ S, f y.1 * g y.2 = f y.2 * g y.1) → y.1 - y.2 ∈ T.Γ)
    (fun S S' y hSS h hy => h fun f hf g hg => hy f (hSS hf) g (hSS hg)) (by
      rintro ⟨z0, w0⟩ _
      by_cases hzw : z0 - w0 ∈ T.Γ
      · obtain ⟨f, hf, g, hg, hgx, hdx⟩ := tan0 z0
        have ha : AnalyticAt ℂ (f / g) z0 :=
          ((hF f hf).1.analyticAt z0).div ((hF g hg).1.analyticAt z0) hgx
        have hs := ha.hasStrictDerivAt
        have hV : ∀ᶠ x in 𝓝 z0, hs.localInverse (f / g) _ z0 hdx ((f / g) x) = x ∧ g x ≠ 0 :=
          (hs.eventually_left_inverse hdx).and
            ((hF g hg).1.continuous.continuousAt.eventually_ne hgx)
        set φ := hs.localInverse (f / g) _ z0 hdx
        set l := w0 - z0 with hl
        have hlΓ : l ∈ T.Γ := by simpa [hl] using T.Γ.neg_mem hzw
        refine ⟨{f, g}, pair_sub hf hg, ?_⟩
        have t1 : ∀ᶠ y in 𝓝 (z0, w0), φ ((f / g) y.1) = y.1 ∧ g y.1 ≠ 0 :=
          (continuous_fst.tendsto (z0, w0)).eventually hV
        have t2 : ∀ᶠ y in 𝓝 (z0, w0), φ ((f / g) (y.2 - l)) = y.2 - l ∧ g (y.2 - l) ≠ 0 := by
          have : Tendsto (fun y : ℂ × ℂ => y.2 - l) (𝓝 (z0, w0)) (𝓝 z0) :=
            (by fun_prop : Continuous fun y : ℂ × ℂ => y.2 - l).tendsto' _ _ (by simp [hl])
          exact this.eventually hV
        filter_upwards [t1, t2] with y hy1 hy2 hy
        have e := hy f (by simp) g (by simp)
        have hw : y.2 - l + l = y.2 := by ring
        have ef := (hF f hf).2 l hlΓ (y.2 - l)
        have eg := (hF g hg).2 l hlΓ (y.2 - l)
        rw [hw] at ef eg
        rw [ef, eg] at e
        have hAn := hA l hlΓ (y.2 - l)
        have e2 : f y.1 * g (y.2 - l) = f (y.2 - l) * g y.1 := by
          apply mul_left_cancel₀ hAn; linear_combination e
        have e3 : (f / g) y.1 = (f / g) (y.2 - l) := by
          simp only [Pi.div_apply]; rw [div_eq_div_iff hy1.2 hy2.2]; exact e2
        have h4 : y.1 = y.2 - l := by rw [← hy1.1, ← hy2.1, e3]
        have h5 : y.1 - y.2 = -l := by rw [h4]; ring
        rw [h5]; exact T.Γ.neg_mem hlΓ
      · obtain ⟨f, hf, g, hg, hne⟩ := sep0 z0 w0 hzw
        refine ⟨{f, g}, pair_sub hf hg, ?_⟩
        have hfc := (hF f hf).1.continuous
        have hgc := (hF g hg).1.continuous
        have hc : Continuous (fun y : ℂ × ℂ => f y.1 * g y.2 - f y.2 * g y.1) := by
          fun_prop
        have := hc.continuousAt (x := (z0, w0)) |>.eventually_ne (sub_ne_zero.2 hne)
        filter_upwards [this] with y hy hy'
        exact absurd (sub_eq_zero.2 (hy' f (by simp) g (by simp))) hy)
  refine ⟨S1 ∪ S2 ∪ S3, ?_, ?_, ?_, ?_⟩
  · intro f hf
    simp only [Finset.mem_union] at hf
    rcases hf with (hf | hf) | hf
    exacts [hF f (hS1 hf), hF f (hS2 hf), hF f (hS3 hf)]
  · intro z
    obtain ⟨k, hk, hzk⟩ := T.reps z
    obtain ⟨f, hf, hfk⟩ := h1 k hk
    refine ⟨f, by simp [hf], ?_⟩
    have := (hF f (hS1 hf)).2 (z - k) hzk k
    rw [add_sub_cancel] at this
    rw [this]; exact mul_ne_zero (hA _ hzk _) hfk
  · intro z w hzw
    obtain ⟨k, hk, hzk⟩ := T.reps z
    obtain ⟨k', hk', hwk⟩ := T.reps w
    have hkk : k - k' ∈ T.Γ := by
      refine h3 (k, k') ⟨hk, hk'⟩ (fun f hf g hg => ?_)
      have e := hzw f (by simp [hf]) g (by simp [hg])
      have ef1 := (hF f (hS3 hf)).2 (z - k) hzk k
      have ef2 := (hF f (hS3 hf)).2 (w - k') hwk k'
      have eg1 := (hF g (hS3 hg)).2 (z - k) hzk k
      have eg2 := (hF g (hS3 hg)).2 (w - k') hwk k'
      rw [add_sub_cancel] at ef1 ef2 eg1 eg2
      rw [ef1, ef2, eg1, eg2] at e
      have h1 := hA _ hzk k
      have h2 := hA _ hwk k'
      apply mul_left_cancel₀ (mul_ne_zero h1 h2)
      linear_combination e
    have : z - w = (k - k') + (z - k) - (w - k') := by ring
    rw [this]; exact T.Γ.sub_mem (T.Γ.add_mem hkk hzk) hwk
  · intro z
    obtain ⟨k, hk, hzk⟩ := T.reps z
    obtain ⟨f, hf, g, hg, hgk, hdk⟩ := h2 k hk
    refine ⟨f, by simp [hf], g, by simp [hg], ?_, ?_⟩
    · have := (hF g (hS2 hg)).2 (z - k) hzk k
      rw [add_sub_cancel] at this
      rw [this]; exact mul_ne_zero (hA _ hzk _) hgk
    · have hper : (fun x => (f / g) (x + (z - k))) = f / g := by
        funext x
        simp only [Pi.div_apply]
        rw [(hF f (hS2 hf)).2 _ hzk x, (hF g (hS2 hg)).2 _ hzk x]
        exact mul_div_mul_left _ _ (hA _ hzk x)
      have := deriv_comp_add_const (f / g) (z - k) k
      rw [hper, add_sub_cancel] at this
      rw [← this]; exact hdk

lemma fam_exists (T : Torus) (p : ℂ) (m : ℕ) (hm : 1 ≤ m) :
    ∃ S : Finset (ℂ → ℂ), (∀ f ∈ S, Sect T (point T p ^ (m+2)) f) ∧ (∀ z, ∃ f ∈ S, f z ≠ 0) ∧
      (∀ z w, (∀ f ∈ S, ∀ g ∈ S, f z * g w = f w * g z) → z - w ∈ T.Γ) ∧
      (∀ z, ∃ f ∈ S, ∃ g ∈ S, g z ≠ 0 ∧ deriv (f / g) z ≠ 0) :=
  ample_of_fam T _ (good_point T p (m+2)).2 (Fam T p m)
    (by rintro f ⟨a, c, b, h, rfl⟩; exact sec_sect T p m a c b h)
    (fam_bpf T p m hm) (fam_sep T p m hm) (fam_tan T p m hm)

lemma ample_point (T : Torus) (p : ℂ) (d : ℕ) (hd : 0 < d) : Ample T (point T p ^ d) := by
  obtain ⟨S, h1, h2, h3, h4⟩ := fam_exists T p (3 * d - 2) (by omega)
  refine ⟨3, by norm_num, S, fun f hf => ?_, h2, h3, h4⟩
  have : (point T p ^ d) ^ 3 = point T p ^ (3 * d - 2 + 2) := by
    rw [← pow_mul]; congr 1; omega
  rw [this]; exact h1 f hf

end OMA.X268988

namespace OMA.X268988
open OMA.S_mo_268988

structure LevelFam (T : Torus) (p : ℂ) (d k : ℕ) (S : Finset (ℂ → ℂ)) : Prop where
  diff : ∀ f ∈ S, Differentiable ℂ f
  law : ∀ f ∈ S, ∀ l ∈ T.Γ, ∀ z, f (z + l) = ((T.j l (z - p)) ^ d) ^ k * f z
  bpf : ∀ z, ∃ f ∈ S, f z ≠ 0
  sep : ∀ z w, (∀ f ∈ S, ∀ g ∈ S, f z * g w = f w * g z) → z - w ∈ T.Γ
  tan : ∀ z, ∃ f ∈ S, ∃ g ∈ S, g z ≠ 0 ∧ deriv (f / g) z ≠ 0

lemma levelFam_exists (T : Torus) (p : ℂ) (d : ℕ) (hd : 0 < d) (k : ℕ) (hk : 3 ≤ k) :
    ∃ S, LevelFam T p d k S := by
  have h3 : 3 ≤ k * d := le_trans hk (Nat.le_mul_of_pos_right k hd)
  obtain ⟨S, h1, h2, h3', h4⟩ := fam_exists T p (k * d - 2) (by omega)
  refine ⟨S, ⟨fun f hf => (h1 f hf).1, fun f hf l hl z => ?_, h2, h3', h4⟩⟩
  rw [(h1 f hf).2 l hl z, point_pow_apply, ← pow_mul,
    show k * d - 2 + 2 = d * k by rw [Nat.mul_comm d k]; omega]

lemma blowdown_neg (T : Torus) (p : ℂ) (d : ℕ) (hd : 0 < d) :
    Blowdown T ((point T p ^ d)⁻¹) zeroSection := by
  obtain ⟨S3, H3⟩ := levelFam_exists T p d hd 3 le_rfl
  obtain ⟨S4, H4⟩ := levelFam_exists T p d hd 4 (by norm_num)
  set F : Plane → (↥S3 ⊕ ↥S4) → ℂ := fun q i =>
    Sum.elim (fun s => s.1 q.1 * q.2 ^ 3) (fun r => r.1 q.1 * q.2 ^ 4) i with hF
  have hA : ∀ l z, (point T p ^ d)⁻¹ l z = ((T.j l (z - p)) ^ d)⁻¹ := point_pow_inv_apply T p d
  have hFd : Differentiable ℂ F := by
    rw [differentiable_pi]
    rintro (s | r)
    · exact ((H3.diff s.1 s.2).comp differentiable_fst).mul (differentiable_snd.pow 3)
    · exact ((H4.diff r.1 r.2).comp differentiable_fst).mul (differentiable_snd.pow 4)
  have hinv : ∀ q q', Same T ((point T p ^ d)⁻¹) q q' → F q' = F q := by
    rintro ⟨z, t⟩ ⟨z', t'⟩ ⟨l, hl, h1, h2⟩
    simp only at h1 h2
    subst h1 h2
    have hJ := pow_ne_zero d (T.unit l (z - p))
    funext i
    rcases i with s | r
    · simp only [hF, Sum.elim_inl, hA]
      rw [H3.law s.1 s.2 l hl z]; field_simp
    · simp only [hF, Sum.elim_inr, hA]
      rw [H4.law r.1 r.2 l hl z]; field_simp
  have hzero : ∀ q, F q = 0 ↔ q ∈ zeroSection := by
    rintro ⟨z, t⟩
    simp only [zeroSection, mem_ofPred_eq]
    constructor
    · intro h
      by_contra ht
      obtain ⟨s, hs, hsz⟩ := H3.bpf z
      have := congrFun h (Sum.inl ⟨s, hs⟩)
      simp only [hF, Sum.elim_inl, Pi.zero_apply] at this
      exact mul_ne_zero hsz (pow_ne_zero 3 ht) this
    · intro ht; subst ht
      funext i; rcases i with s | r <;> simp [hF]
  have hsep : ∀ q q', F q = F q' → F q ≠ 0 → Same T ((point T p ^ d)⁻¹) q q' := by
    rintro ⟨z, t⟩ ⟨z', t'⟩ h hne
    have ht : t ≠ 0 := fun ht => hne ((hzero _).2 ht)
    have ht' : t' ≠ 0 := fun ht' => hne (h ▸ (hzero _).2 ht')
    have e3 : ∀ s ∈ S3, s z * t ^ 3 = s z' * t' ^ 3 := fun s hs => congrFun h (Sum.inl ⟨s, hs⟩)
    have e4 : ∀ r ∈ S4, r z * t ^ 4 = r z' * t' ^ 4 := fun r hr => congrFun h (Sum.inr ⟨r, hr⟩)
    have hl : z' - z ∈ T.Γ := by
      apply H3.sep z' z
      intro f hf g hg
      have a := e3 f hf
      have b := e3 g hg
      apply mul_right_cancel₀ (mul_ne_zero (pow_ne_zero 3 ht) (pow_ne_zero 3 ht'))
      linear_combination (-(g z * t ^ 3)) * a + (f z * t ^ 3) * b
    set l := z' - z with hldef
    have hz' : z' = z + l := by rw [hldef]; ring
    set J := (T.j l (z - p)) ^ d with hJdef
    have hJ : J ≠ 0 := pow_ne_zero d (T.unit l (z - p))
    obtain ⟨s, hs, hsz⟩ := H3.bpf z
    obtain ⟨r, hr, hrz⟩ := H4.bpf z
    have u3 : t ^ 3 = (J * t') ^ 3 := by
      have := e3 s hs
      rw [hz', H3.law s hs l hl z] at this
      apply mul_left_cancel₀ hsz; rw [← hJdef] at this; linear_combination this
    have u4 : t ^ 4 = (J * t') ^ 4 := by
      have := e4 r hr
      rw [hz', H4.law r hr l hl z] at this
      apply mul_left_cancel₀ hrz; rw [← hJdef] at this; linear_combination this
    have htt : t = J * t' := by
      apply mul_right_cancel₀ (pow_ne_zero 3 ht)
      calc t * t ^ 3 = t ^ 4 := by ring
        _ = (J * t') ^ 4 := u4
        _ = (J * t') * (J * t') ^ 3 := by ring
        _ = (J * t') * t ^ 3 := by rw [u3]
    refine ⟨l, hl, hz', ?_⟩
    simp only [hA, ← hJdef]
    rw [htt]; field_simp
  refine ⟨↥S3 ⊕ ↥S4, inferInstance, F, hFd, fun q q' h => hinv q q' h, hzero, hsep, ?_, ?_⟩
  · -- properness
    refine ⟨Quot.lift F (fun a b h => (hinv a b h).symm), ?_, fun q => rfl⟩
    rw [isProperMap_iff_isCompact_preimage]
    refine ⟨continuous_quot_lift _ hFd.continuous, fun C hC => ?_⟩
    obtain ⟨R0, hR0⟩ := hC.isBounded.exists_norm_le
    set μ : ℂ → ℝ := fun z => ∑ s : ↥S3, ‖s.1 z‖ with hμ
    have hμc : Continuous μ :=
      continuous_finsetSum _ (fun s _ => (H3.diff s.1 s.2).continuous.norm)
    have hμpos : ∀ z, 0 < μ z := by
      intro z
      obtain ⟨s, hs, hsz⟩ := H3.bpf z
      exact Finset.sum_pos' (fun i _ => norm_nonneg _)
        ⟨⟨s, hs⟩, Finset.mem_univ _, norm_pos_iff.2 hsz⟩
    obtain ⟨k0, hk0K, hk0⟩ := T.compact.exists_isMinOn
      (let ⟨w, hw, _⟩ := T.reps 0; ⟨w, hw⟩) hμc.continuousOn
    set δ := μ k0
    have hδ : 0 < δ := hμpos k0
    set R1 := (Fintype.card ↥S3 : ℝ) * R0 / δ
    set Q : Set Plane := {q | q.1 ∈ T.K ∧ F q ∈ C}
    have hQc : IsCompact Q := by
      refine (T.compact.prod (isCompact_closedBall (0 : ℂ) (max 1 R1))).of_isClosed_subset
        ((T.compact.isClosed.preimage continuous_fst).inter
          (hC.isClosed.preimage hFd.continuous)) ?_
      rintro ⟨z, t⟩ ⟨hz, hFq⟩
      refine ⟨hz, ?_⟩
      simp only [Metric.mem_closedBall, dist_zero_right]
      by_contra hcon
      push Not at hcon
      have h1 : 1 < ‖t‖ := lt_of_le_of_lt (le_max_left _ _) hcon
      have h2 : R1 < ‖t‖ := lt_of_le_of_lt (le_max_right _ _) hcon
      have h3 : ‖t‖ ≤ ‖t‖ ^ 3 := le_self_pow₀ h1.le (by norm_num)
      have hb : μ z * ‖t‖ ^ 3 ≤ Fintype.card ↥S3 * R0 := by
        simp only [hμ, Finset.sum_mul]
        calc ∑ s : ↥S3, ‖s.1 z‖ * ‖t‖ ^ 3 ≤ ∑ _s : ↥S3, R0 := by
              apply Finset.sum_le_sum
              intro s _
              have := (norm_le_pi_norm (F (z, t)) (Sum.inl s)).trans (hR0 _ hFq)
              simpa [hF, norm_mul, norm_pow] using this
          _ = Fintype.card ↥S3 * R0 := by simp
      have hδz : δ ≤ μ z := hk0 hz
      have : δ * ‖t‖ ^ 3 ≤ Fintype.card ↥S3 * R0 :=
        le_trans (mul_le_mul_of_nonneg_right hδz (by positivity)) hb
      have : R1 * δ < ‖t‖ ^ 3 * δ := by nlinarith
      have hR1 : R1 * δ = Fintype.card ↥S3 * R0 := by
        simp only [R1]; field_simp
      nlinarith
    refine (hQc.image continuous_quot_mk).of_isClosed_subset
      (hC.isClosed.preimage (continuous_quot_lift _ hFd.continuous)) ?_
    intro x hx
    induction x using Quot.ind with
    | mk q =>
      obtain ⟨k, hk, hqk⟩ := T.reps q.1
      have hs : Same T ((point T p ^ d)⁻¹) q (k, (point T p ^ d)⁻¹ (-(q.1 - k)) q.1 * q.2) :=
        ⟨-(q.1 - k), T.Γ.neg_mem hqk, by simp, rfl⟩
      refine ⟨_, ⟨hk, ?_⟩, (Quot.sound hs).symm⟩
      rw [hinv _ _ hs]; exact hx
  · -- local inverse
    rintro ⟨z0, t0⟩ hq
    have ht0 : t0 ≠ 0 := hq
    obtain ⟨f, hf, g, hg, hgz, hdz⟩ := H3.tan z0
    obtain ⟨r, hr, hrz⟩ := H4.bpf z0
    have ha : AnalyticAt ℂ (f / g) z0 :=
      ((H3.diff f hf).analyticAt z0).div ((H3.diff g hg).analyticAt z0) hgz
    have hs := ha.hasStrictDerivAt
    have hL := hs.eventually_left_inverse hdz
    have hφd := (hs.to_localInverse hdz).hasDerivAt.differentiableAt
    set φ := hs.localInverse (f / g) _ z0 hdz
    have hφ0 : φ ((f / g) z0) = z0 := hL.self_of_nhds
    set i_f : ↥S3 ⊕ ↥S4 := Sum.inl ⟨f, hf⟩
    set i_g : ↥S3 ⊕ ↥S4 := Sum.inl ⟨g, hg⟩
    set i_r : ↥S3 ⊕ ↥S4 := Sum.inr ⟨r, hr⟩
    set ψ : ((↥S3 ⊕ ↥S4) → ℂ) → ℂ := fun y => y i_f / y i_g
    have hFg : F (z0, t0) i_g ≠ 0 := mul_ne_zero hgz (pow_ne_zero 3 ht0)
    have hψ0 : ψ (F (z0, t0)) = (f / g) z0 := by
      simp only [ψ, hF, i_f, i_g, Sum.elim_inl, Pi.div_apply]
      exact mul_div_mul_right _ _ (pow_ne_zero 3 ht0)
    have hψd : DifferentiableAt ℂ ψ (F (z0, t0)) := by
      have h1 : DifferentiableAt ℂ (fun y : (↥S3 ⊕ ↥S4) → ℂ => y i_f) (F (z0, t0)) :=
        differentiableAt_apply (𝕜 := ℂ) i_f (F (z0, t0))
      have h2 : DifferentiableAt ℂ (fun y : (↥S3 ⊕ ↥S4) → ℂ => y i_g) (F (z0, t0)) :=
        differentiableAt_apply (𝕜 := ℂ) i_g (F (z0, t0))
      show DifferentiableAt ℂ (fun y : (↥S3 ⊕ ↥S4) → ℂ => y i_f / y i_g) _
      simp only [div_eq_mul_inv]
      exact h1.mul (h2.inv hFg)
    have hφψ : DifferentiableAt ℂ (fun y => φ (ψ y)) (F (z0, t0)) := by
      apply DifferentiableAt.comp (F (z0, t0)) _ hψd
      rw [hψ0]; exact hφd
    have hφψ0 : φ (ψ (F (z0, t0))) = z0 := by rw [hψ0, hφ0]
    refine ⟨fun y => (φ (ψ y), y i_r * g (φ (ψ y)) / (r (φ (ψ y)) * y i_g)), ?_, ?_⟩
    · refine hφψ.prodMk ?_
      simp only [div_eq_mul_inv]
      refine DifferentiableAt.mul ?_ (DifferentiableAt.inv ?_ ?_)
      · exact (differentiableAt_apply (𝕜 := ℂ) i_r (F (z0, t0))).mul ((H3.diff g hg _).comp _ hφψ)
      · exact ((H4.diff r hr _).comp _ hφψ).mul (differentiableAt_apply (𝕜 := ℂ) i_g (F (z0, t0)))
      · show r (φ (ψ (F (z0, t0)))) * F (z0, t0) i_g ≠ 0
        rw [hφψ0]; exact mul_ne_zero hrz hFg
    · have e1 : ∀ᶠ q in 𝓝 (z0, t0), φ ((f / g) q.1) = q.1 ∧ g q.1 ≠ 0 ∧ r q.1 ≠ 0 :=
        (continuous_fst.tendsto (z0, t0)).eventually
          (hL.and (((H3.diff g hg).continuous.continuousAt.eventually_ne hgz).and
            ((H4.diff r hr).continuous.continuousAt.eventually_ne hrz)))
      have e2 : ∀ᶠ q in 𝓝 (z0, t0), q.2 ≠ 0 :=
        (continuous_snd.tendsto (z0, t0)).eventually (continuousAt_id.eventually_ne ht0)
      filter_upwards [e1, e2] with q hq1 hq2
      obtain ⟨z, t⟩ := q
      obtain ⟨h1, h2, h3⟩ := hq1
      simp only at h1 h2 h3 hq2
      have hψq : ψ (F (z, t)) = (f / g) z := by
        simp only [ψ, hF, i_f, i_g, Sum.elim_inl, Pi.div_apply]
        exact mul_div_mul_right _ _ (pow_ne_zero 3 hq2)
      rw [hψq, h1]
      simp only [hF, i_r, i_g, Sum.elim_inl, Sum.elim_inr, Prod.mk.injEq, true_and]
      field_simp

end OMA.X268988

namespace OMA.X268988
open OMA.S_mo_268988

lemma ell_affine {T B : Torus} {A : Factor} (hG : Good T A) {f v : ℂ → ℂ}
    (hf : Differentiable ℂ f) (hv : Differentiable ℂ v)
    (himm : ∀ x, deriv f x ≠ 0 ∨ deriv v x ≠ 0)
    (hper : ∀ l ∈ B.Γ, ∃ m ∈ T.Γ, ∀ x, f (x+l) = f x+m ∧ v (x+l) = A m (f x)*v x) :
    ∃ α β, α ≠ 0 ∧ ∀ x, f x = α * x + β := by
  have hf' : Differentiable ℂ (deriv f) := fun x => ((hf.analyticAt x).deriv).differentiableAt
  have hdp : ∀ l ∈ B.Γ, ∀ x, deriv f (x + l) = deriv f x := by
    intro l hl x
    obtain ⟨m, hm, h⟩ := hper l hl
    have e : (fun y => f (y + l)) = fun y => f y + m := funext fun y => (h y).1
    have := deriv_comp_add_const f l x
    rw [← this, e, deriv_add_const]
  set α := deriv f 0
  have hα : ∀ x, deriv f x = α := fun x => liouville_per' (B := B) hf' hdp x 0
  have hlin : ∀ x, f x = α * x + f 0 := by
    intro x
    have hd : ∀ y, HasDerivAt (fun y => f y - α * y) 0 y := by
      intro y
      have := (((hf y).hasDerivAt).sub ((hasDerivAt_id' y).const_mul α) :
        HasDerivAt (fun y => f y - α * y) _ y)
      rw [hα y, mul_one, sub_self] at this; exact this
    have := is_const_of_deriv_eq_zero (f := fun y => f y - α * y)
      (fun y => (hd y).differentiableAt) (fun y => (hd y).deriv) x 0
    simp only [mul_zero, sub_zero] at this
    linear_combination this
  refine ⟨α, f 0, ?_, hlin⟩
  intro hα0
  have hvp : ∀ l ∈ B.Γ, ∀ x, v (x + l) = v x := by
    intro l hl x
    obtain ⟨m, hm, h⟩ := hper l hl
    have h1 := (h x).1
    rw [hlin (x + l), hlin x, hα0] at h1
    have hm0 : m = 0 := by linear_combination -h1
    rw [(h x).2, hm0, good_zero hG, one_mul]
  have hv' : ∀ x, deriv v x = 0 := by
    intro x
    have hc : v = fun _ => v 0 := funext fun y => liouville_per' (B := B) hv hvp y 0
    rw [hc]; simp
  rcases himm 0 with h | h
  · exact h (by rw [hα 0, hα0])
  · exact h (hv' 0)

lemma ell_neg {T : Torus} {p : ℂ} {d : ℕ} (hd : 0 < d) {E : Set Plane}
    (hE : Elliptic T ((point T p ^ d)⁻¹) E) : E = zeroSection := by
  obtain ⟨B, f, v, hf, hv, himm, hper, -, rfl⟩ := hE
  obtain ⟨α, β, hα, hlin⟩ := ell_affine (good_point_inv T p d) hf hv himm hper
  set h : ℂ → ℂ := fun x => v x * T.θ (f x - p) ^ d with hh
  have hd' : Differentiable ℂ h := hv.mul ((T.entire.comp (hf.sub_const p)).pow d)
  have hhp : ∀ l ∈ B.Γ, ∀ x, h (x + l) = h x := by
    intro l hl x
    obtain ⟨m, hm, H⟩ := hper l hl
    simp only [hh]
    rw [(H x).1, (H x).2, point_pow_inv_apply, show f x + m - p = (f x - p) + m by ring,
      T.law m hm, mul_pow]
    have := pow_ne_zero d (T.unit m (f x - p))
    field_simp
  set x1 := (p - β) / α
  have hx1 : f x1 = p := by rw [hlin]; simp only [x1]; field_simp; ring
  have h0 : ∀ x, h x = 0 := by
    intro x; rw [liouville_per' (B := B) hd' hhp x x1]
    simp [hh, hx1, theta_zero, zero_pow hd.ne']
  have hv0 : ∀ x, v x = 0 := by
    refine zero_of_countable hv.continuous (C := (fun g => (g + p - β) / α) '' T.Γ)
      (T.count.image _) ?_
    intro x hx
    have := h0 x
    simp only [hh] at this
    rcases mul_eq_zero.1 this with h1 | h1
    · exact h1
    · exfalso; apply hx
      have := (T.zeros _).1 (pow_eq_zero_iff hd.ne' |>.1 h1)
      refine ⟨f x - p, this, ?_⟩
      simp only; rw [hlin]; field_simp; ring
  ext ⟨a, b⟩
  simp only [mem_ofPred_eq, zeroSection]
  constructor
  · rintro ⟨x, l, hl, h1, h2⟩
    simp only [hv0, mul_zero] at h2; exact h2
  · intro hb
    refine ⟨(a - β) / α, 0, T.Γ.zero_mem, ?_, ?_⟩
    · simp only; rw [hlin]; field_simp; ring
    · simp only [hv0, mul_zero]; exact hb

def Metr (T : Torus) (A : Factor) : Prop :=
  ∃ N : ℂ → ℝ, Continuous N ∧ (∀ z, 1 ≤ N z) ∧ ∀ l ∈ T.Γ, ∀ z, ‖A l z‖ * N z = N (z + l)

lemma metr_point (T : Torus) (p : ℂ) (d : ℕ) : Metr T (point T p ^ d) := by
  refine ⟨fun z => T.m (z - p) ^ d, (T.cont.comp (continuous_id.sub continuous_const)).pow d,
    fun z => one_le_pow₀ (T.lower _), fun l hl z => ?_⟩
  simp only [point_pow_apply, norm_pow]
  rw [← mul_pow, show z + l - p = (z - p) + l by ring, T.metric l hl]

lemma metr_chi (T : Torus) (χ : ℂ → ℂ) (h1 : ∀ l ∈ T.Γ, ‖χ l‖ = 1) :
    Metr T (fun l _ => χ l) :=
  ⟨fun _ => 1, continuous_const, fun _ => le_rfl, fun l hl z => by simp [h1 l hl]⟩

lemma no_collapse {T : Torus} {A : Factor} (hG : Good T A) (hM : Metr T A) {E : Set Plane}
    (hE : Elliptic T A E) (hL : LocalCollapse T A E) : False := by
  obtain ⟨B, f, v, hf, hv, himm, hper, -, rfl⟩ := hE
  obtain ⟨α, β, hα, hlin⟩ := ell_affine hG hf hv himm hper
  obtain ⟨U, hU, hEU, I, _inst, F, hFd, hFinv, hFzero, hFsep⟩ := hL
  obtain ⟨N, hNc, hN1, hNA⟩ := hM
  have hmemE : ∀ x, (f x, v x) ∈ {q : Plane | ∃ x, Same T A (f x, v x) q} :=
    fun x => ⟨x, (same_equiv hG).refl _⟩
  have hφc : Continuous (fun x => ((f x, v x) : Plane)) := hf.continuous.prodMk hv.continuous
  have hcK : IsCompact ((fun x => ((f x, v x) : Plane)) '' B.K) := B.compact.image hφc
  obtain ⟨δ, hδ, hδU⟩ := hcK.exists_cthickening_subset_open hU
    (by rintro _ ⟨x, -, rfl⟩; exact hEU (hmemE x))
  have tube : ∀ k ∈ B.K, ∀ w : ℂ, ‖w‖ ≤ δ → ((f k, v k + w) : Plane) ∈ U := by
    intro k hk w hw
    have hmem : ((f k, v k) : ℂ × ℂ) ∈ (fun x => ((f x, v x) : Plane)) '' B.K := ⟨k, hk, rfl⟩
    have hdist : dist ((f k, v k + w) : ℂ × ℂ) (f k, v k) ≤ δ := by
      rw [Prod.dist_eq, dist_self, dist_eq_norm, add_sub_cancel_left]
      exact max_le hδ.le hw
    exact hδU (Metric.mem_cthickening_of_dist_le _ _ δ _ hmem hdist)
  obtain ⟨C0, hC0⟩ := B.compact.exists_bound_of_continuousOn (hNc.comp hf.continuous).continuousOn
  set Nm := max C0 1
  have hNm : 0 < Nm := lt_of_lt_of_le one_pos (le_max_right _ _)
  have hNk : ∀ k ∈ B.K, N (f k) ≤ Nm := fun k hk =>
    le_trans (le_abs_self _) (le_trans (hC0 k hk) (le_max_left _ _))
  set ε := δ / Nm
  have hε : 0 < ε := div_pos hδ hNm
  -- bound of F on the compact tube
  have hQc : IsCompact (B.K ×ˢ Metric.closedBall (0 : ℂ) δ) :=
    B.compact.prod (isCompact_closedBall _ _)
  obtain ⟨Cb, hCb⟩ := hQc.exists_bound_of_continuousOn
    (f := fun y : ℂ × ℂ => F (f y.1, v y.1 + y.2)) (by
      intro y hy
      have hyU := tube y.1 hy.1 y.2 (by simpa using hy.2)
      have hc : Continuous (fun y : ℂ × ℂ => ((f y.1, v y.1 + y.2) : Plane)) := by
        have := hf.continuous; have := hv.continuous; fun_prop
      exact ((hFd _ hyU).continuousAt.comp (g := F)
        (f := fun y : ℂ × ℂ => ((f y.1, v y.1 + y.2) : Plane)) hc.continuousAt).continuousWithinAt)
  have key : ∀ x u, ‖u‖ ≤ ε → ((f x, v x + u) : Plane) ∈ U ∧
      ‖F (f x, v x + u)‖ ≤ Cb := by
    intro x u hu
    obtain ⟨k, hk, hxk⟩ := B.reps x
    obtain ⟨m, hm, H⟩ := hper (x - k) hxk
    have Hf := (H k).1
    have Hv := (H k).2
    rw [add_sub_cancel] at Hf Hv
    set a := A m (f k)
    have ha : a ≠ 0 := hG.2 m hm (f k)
    have hna : ‖a‖ * N (f k) = N (f x) := by rw [hNA m hm (f k), Hf]
    set w := u / a
    have hw : ‖w‖ ≤ δ := by
      have e1 : ‖w‖ * ‖a‖ = ‖u‖ := by
        simp only [w, norm_div]; field_simp
      have h1 := hN1 (f x)
      have h2 := hNk k hk
      have h3 : ‖u‖ * Nm ≤ δ := by
        have := mul_le_mul_of_nonneg_right hu hNm.le
        simp only [ε] at this; rwa [div_mul_cancel₀ _ hNm.ne'] at this
      have h4 : 0 ≤ N (f k) := le_trans zero_le_one (hN1 _)
      have h5 : ‖w‖ ≤ ‖w‖ * (‖a‖ * N (f k)) := by
        rw [hna]; exact le_mul_of_one_le_right (norm_nonneg _) h1
      nlinarith [norm_nonneg w, norm_nonneg u, norm_nonneg a]
    have hp0 := tube k hk w hw
    have hs : Same T A (f k, v k + w) (f x, v x + u) := by
      refine ⟨m, hm, Hf, ?_⟩
      show v x + u = a * (v k + u / a)
      rw [Hv, mul_add, mul_div_cancel₀ _ ha]
    obtain ⟨hU', hF'⟩ := hFinv _ hp0 _ hs
    refine ⟨hU', ?_⟩
    rw [hF']
    exact hCb (k, w) ⟨hk, by simpa using hw⟩
  have hconst : ∀ u, ‖u‖ ≤ ε → ∀ x, F (f x, v x + u) = F (f 0, v 0 + u) := by
    intro u hu x
    have hd : Differentiable ℂ (fun x => F (f x, v x + u)) := by
      intro x
      exact (hFd _ (key x u hu).1).comp x ((hf x).prodMk ((hv x).add_const u))
    refine hd.apply_eq_apply_of_bounded ?_ x 0
    refine (Metric.isBounded_closedBall (x := (0 : I → ℂ)) (r := Cb)).subset ?_
    rintro _ ⟨y, rfl⟩
    simpa using (key y u hu).2
  obtain ⟨u, hu, hubad⟩ := countable_exists_not_mem
    (T.count.image (fun m => A m (f (-m / α)) * v (-m / α) - v 0)) hε
  have hU0 := (key 0 u hu).1
  have hnE : ((f 0, v 0 + u) : Plane) ∉ {q : Plane | ∃ x, Same T A (f x, v x) q} := by
    rintro ⟨y, m, hm, h1, h2⟩
    apply hubad
    refine ⟨m, hm, ?_⟩
    have hy : y = -m / α := by
      simp only at h1
      rw [hlin, hlin] at h1
      field_simp; linear_combination -h1
    simp only at h2
    show A m (f (-m / α)) * v (-m / α) - v 0 = u
    rw [← hy]; linear_combination -h2
  have hF0 : F (f 0, v 0 + u) ≠ 0 := fun h => hnE ((hFzero _ hU0).1 h)
  obtain ⟨a, ha⟩ := exists_not_mem_shift T 0
  set x := (0 - a) / α
  obtain ⟨m, hm, h1, -⟩ := hFsep _ hU0 _ (key x u hu).1 (hconst u hu x).symm hF0
  simp only at h1
  rw [hlin, hlin] at h1
  apply ha
  have : 0 - a = m := by
    simp only [x] at h1; field_simp at h1; linear_combination h1
  rw [this]; exact hm

end OMA.X268988

namespace OMA.X268988
open OMA.S_mo_268988

lemma ample_inv_iff {T : Torus} {A : Factor} (h : Line T A) : Ample T A⁻¹ ↔ Neg T A := by
  constructor
  · intro hA
    rcases h with ⟨d, p, hd, rfl | rfl⟩ | ⟨χ, h1, h2, rfl⟩
    · exact absurd hA (not_ample_neg ⟨d, p, hd, rfl⟩)
    · exact ⟨d, p, hd, rfl⟩
    · exfalso
      refine not_ample_norm (fun n l hl z => ?_) hA
      simp [Pi.pow_apply, Pi.inv_apply, h1 l hl]
  · rintro ⟨d, p, hd, rfl⟩
    rw [inv_inv]; exact ample_point T p d hd

lemma blow_lc {T : Torus} {A : Factor} {E : Set Plane} (hB : Blowdown T A E) :
    LocalCollapse T A E := by
  obtain ⟨I, inst, F, hFd, hinv, hzero, hsep, -, -⟩ := hB
  exact ⟨univ, isOpen_univ, subset_univ _, I, inst, F, fun p _ => hFd p,
    fun p _ q h => ⟨trivial, hinv p q h⟩, fun p _ => hzero p, fun p _ q _ => hsep p q⟩

lemma blow_neg {T : Torus} {A : Factor} (h : Line T A) (hB : Blowdown T A zeroSection) :
    Neg T A := by
  have hG := good_of_line h
  rcases h with ⟨d, p, hd, rfl | rfl⟩ | ⟨χ, h1, h2, rfl⟩
  · exact (no_collapse hG (metr_point T p d) (elliptic_zero hG) (blow_lc hB)).elim
  · exact ⟨d, p, hd, rfl⟩
  · exact (no_collapse hG (metr_chi T χ h1) (elliptic_zero hG) (blow_lc hB)).elim

theorem solution_aux : type_of% @OMA.S_mo_268988.main := by
  intro T A hL
  have hG := good_of_line hL
  have hAi := ample_inv_iff hL
  refine ⟨claim1 hG, claim2 T, claim3 A, claim4 hG, ?_, ?_, hAi⟩
  · intro E
    constructor
    · rintro ⟨hE, hLC⟩
      have hN : Neg T A := by
        rcases hL with ⟨d, p, hd, rfl | rfl⟩ | ⟨χ, h1, h2, rfl⟩
        · exact (no_collapse hG (metr_point T p d) hE hLC).elim
        · exact ⟨d, p, hd, rfl⟩
        · exact (no_collapse hG (metr_chi T χ h1) hE hLC).elim
      obtain ⟨d, p, hd, rfl⟩ := hN
      exact ⟨ell_neg hd hE, hAi.2 ⟨d, p, hd, rfl⟩, not_ample_neg ⟨d, p, hd, rfl⟩⟩
    · rintro ⟨rfl, hA, -⟩
      obtain ⟨d, p, hd, rfl⟩ := hAi.1 hA
      exact ⟨elliptic_zero hG, blow_lc (blowdown_neg T p d hd)⟩
  · constructor
    · intro hA
      obtain ⟨d, p, hd, rfl⟩ := hAi.1 hA
      exact blowdown_neg T p d hd
    · intro hB
      exact hAi.2 (blow_neg hL hB)

end OMA.X268988

theorem OMA.solution : type_of% @OMA.S_mo_268988.main := OMA.X268988.solution_aux
