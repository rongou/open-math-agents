import OMAStatements.S_mo_323180

namespace OMA.P_mo_323180

open OMA.S_mo_323180

private def vec3 {α : Type} (a b c : α) : Fin 3 → α :=
  Fin.cons a (Fin.cons b (Fin.cons c Fin.elim0))

private def vec4 {α : Type} (a b c d : α) : Fin 4 → α :=
  Fin.cons a (Fin.cons b (Fin.cons c (Fin.cons d Fin.elim0)))

@[simp] private lemma vec3_0 {α : Type} (a b c : α) : vec3 a b c 0 = a := rfl
@[simp] private lemma vec3_1 {α : Type} (a b c : α) : vec3 a b c 1 = b := rfl
@[simp] private lemma vec3_2 {α : Type} (a b c : α) : vec3 a b c 2 = c := rfl
@[simp] private lemma vec4_0 {α : Type} (a b c d : α) : vec4 a b c d 0 = a := rfl
@[simp] private lemma vec4_1 {α : Type} (a b c d : α) : vec4 a b c d 1 = b := rfl
@[simp] private lemma vec4_2 {α : Type} (a b c d : α) : vec4 a b c d 2 = c := rfl
@[simp] private lemma vec4_3 {α : Type} (a b c d : α) : vec4 a b c d 3 = d := rfl

/-! ### Section 1: Projective Space & Homogeneous Polynomial Toolkit -/

section ProjTools

variable {k : Type} [Field k]

private lemma eval_aeval_eq {σ τ : Type} (x : τ → k) (f : σ → MvPolynomial τ k)
    (p : MvPolynomial σ k) :
    MvPolynomial.eval x (MvPolynomial.aeval f p) =
      MvPolynomial.eval (fun i => MvPolynomial.eval x (f i)) p := by
  induction p using MvPolynomial.induction_on with
  | C a => simp
  | add p q hp hq => simp [hp, hq]
  | mul_X p i hp => simp [hp]

private lemma projRel_refl {n : ℕ} (v : NonzeroVec k n) : ProjRel k n v v :=
  ⟨1, one_ne_zero, fun _ => (one_mul _).symm⟩

private lemma projRel_symm {n : ℕ} {v w : NonzeroVec k n} (h : ProjRel k n v w) :
    ProjRel k n w v := by
  rcases h with ⟨c, hc, hcw⟩
  refine ⟨c⁻¹, inv_ne_zero hc, fun i => ?_⟩
  rw [hcw i, inv_mul_cancel_left₀ hc]

private lemma projRel_trans {n : ℕ} {u v w : NonzeroVec k n}
    (h1 : ProjRel k n u v) (h2 : ProjRel k n v w) : ProjRel k n u w := by
  rcases h1 with ⟨c₁, hc₁, h₁⟩
  rcases h2 with ⟨c₂, hc₂, h₂⟩
  refine ⟨c₁ * c₂, mul_ne_zero hc₁ hc₂, fun i => ?_⟩
  rw [h₁ i, h₂ i, mul_assoc]

private lemma projRel_equiv (n : ℕ) : Equivalence (ProjRel k n) :=
  ⟨projRel_refl, projRel_symm, projRel_trans⟩

private lemma quot_mk_eq_iff_projRel {n : ℕ} {v w : NonzeroVec k n} :
    Quot.mk (ProjRel k n) v = Quot.mk (ProjRel k n) w ↔ ProjRel k n v w := by
  constructor
  · intro h
    let _ : Setoid (NonzeroVec k n) := ⟨ProjRel k n, projRel_equiv n⟩
    exact Quotient.exact h
  · exact Quot.sound

private lemma projMk_eq_iff {n : ℕ} {v w : Fin (n + 1) → k} (hv : v ≠ 0) (hw : w ≠ 0) :
    projMk v hv = projMk w hw ↔ ∃ c : k, c ≠ 0 ∧ ∀ i, v i = c * w i :=
  quot_mk_eq_iff_projRel

private lemma eval_smul_homog {n d : ℕ} {f : MvPolynomial (Fin (n + 1)) k}
    (hf : IsHomogDeg d f) (c : k) (v : Fin (n + 1) → k) :
    MvPolynomial.eval (fun i => c * v i) f = c ^ d * MvPolynomial.eval v f := by
  rw [MvPolynomial.eval_eq', MvPolynomial.eval_eq', Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro m hm
  have hdeg : m.sum (fun _ e => e) = d := hf m hm
  have hprod : (∏ i : Fin (n + 1), (c * v i) ^ m i) =
      c ^ (m.sum fun _ e => e) * ∏ i : Fin (n + 1), v i ^ m i := by
    have h1 : (∏ i : Fin (n + 1), (c * v i) ^ m i) =
        (∏ i : Fin (n + 1), c ^ m i) * ∏ i : Fin (n + 1), v i ^ m i := by
      rw [← Finset.prod_mul_distrib]
      apply Finset.prod_congr rfl
      intro i _; rw [mul_pow]
    rw [h1]
    congr 1
    rw [Finset.prod_pow_eq_pow_sum, Finsupp.sum_fintype _ _ (fun _ => rfl)]
  rw [hprod, hdeg]
  ring

private lemma vanishesAt_iff {n d : ℕ} {f : MvPolynomial (Fin (n + 1)) k}
    (hf : IsHomogDeg d f) {v : Fin (n + 1) → k} (hv : v ≠ 0) :
    VanishesAt f (projMk v hv) ↔ MvPolynomial.eval v f = 0 := by
  constructor
  · intro h
    exact h ⟨v, hv⟩ rfl
  · intro h0 w hw
    rcases quot_mk_eq_iff_projRel.mp hw with ⟨c, _, hcw⟩
    have hfun : w.1 = fun i => c * v i := funext hcw
    rw [hfun, eval_smul_homog hf, h0, mul_zero]

private lemma homogMap_mapsTo_iff {n m d : ℕ} {X : Set (ProjSpace k n)}
    (F : HomogMap k n m d X) {v : Fin (n + 1) → k} (hv : v ≠ 0)
    (hvX : projMk v hv ∈ X) (q : ProjSpace k m) :
    F.MapsTo (projMk v hv) q ↔
      projMk (fun j => MvPolynomial.eval v (F.coords j)) (F.basePointFree ⟨v, hv⟩ hvX) = q := by
  constructor
  · rintro ⟨w, hwX, hwp, rfl⟩
    rcases quot_mk_eq_iff_projRel.mp hwp with ⟨c, hc, hcw⟩
    have hfun : w.1 = fun i => c * v i := funext hcw
    rw [projMk_eq_iff]
    refine ⟨(c ^ d)⁻¹, inv_ne_zero (pow_ne_zero d hc), fun j => ?_⟩
    rw [hfun, eval_smul_homog (F.homog j), inv_mul_cancel_left₀ (pow_ne_zero d hc)]
  · intro hq
    exact ⟨⟨v, hv⟩, hvX, rfl, hq⟩

private lemma homogMap_mapsTo_unique {n m d : ℕ} {X : Set (ProjSpace k n)}
    (F : HomogMap k n m d X) {p : ProjSpace k n} {q₁ q₂ : ProjSpace k m}
    (h1 : F.MapsTo p q₁) (h2 : F.MapsTo p q₂) : q₁ = q₂ := by
  rcases h1 with ⟨v, hvX, rfl, rfl⟩
  exact ((homogMap_mapsTo_iff F v.2 hvX q₂).mp h2)

private lemma homogMap_exists_mapsTo {n m d : ℕ} {X : Set (ProjSpace k n)}
    (F : HomogMap k n m d X) {p : ProjSpace k n} (hp : p ∈ X) :
    ∃ q : ProjSpace k m, F.MapsTo p q := by
  induction p using Quot.ind with
  | _ v =>
    exact ⟨projMk (fun j => MvPolynomial.eval v.1 (F.coords j)) (F.basePointFree v hp),
      v, hp, rfl, rfl⟩

/-! #### Homogeneous degree closure lemmas -/

private lemma isHomogDeg_zero {n : ℕ} (d : ℕ) :
    IsHomogDeg d (0 : MvPolynomial (Fin (n + 1)) k) := by
  intro m hm; simp at hm

private lemma isHomogDeg_X {n : ℕ} (i : Fin (n + 1)) :
    IsHomogDeg 1 (MvPolynomial.X i : MvPolynomial (Fin (n + 1)) k) := by
  intro m hm
  rw [MvPolynomial.support_X] at hm
  rw [Finset.mem_singleton.mp hm]
  simp

private lemma isHomogDeg_C_mul {n d : ℕ} (c : k) {f : MvPolynomial (Fin (n + 1)) k}
    (hf : IsHomogDeg d f) : IsHomogDeg d (MvPolynomial.C c * f) := by
  intro m hm
  have hne : MvPolynomial.coeff m (MvPolynomial.C c * f) ≠ 0 :=
    MvPolynomial.mem_support_iff.mp hm
  rw [MvPolynomial.coeff_C_mul] at hne
  exact hf m (MvPolynomial.mem_support_iff.mpr (right_ne_zero_of_mul hne))

private lemma isHomogDeg_neg {n d : ℕ} {f : MvPolynomial (Fin (n + 1)) k}
    (hf : IsHomogDeg d f) : IsHomogDeg d (-f) := by
  intro m hm
  rw [MvPolynomial.support_neg] at hm
  exact hf m hm

private lemma isHomogDeg_add {n d : ℕ} {f g : MvPolynomial (Fin (n + 1)) k}
    (hf : IsHomogDeg d f) (hg : IsHomogDeg d g) : IsHomogDeg d (f + g) := by
  intro m hm
  rcases Finset.mem_union.mp (MvPolynomial.support_add hm) with h1 | h2
  · exact hf m h1
  · exact hg m h2

private lemma isHomogDeg_sub {n d : ℕ} {f g : MvPolynomial (Fin (n + 1)) k}
    (hf : IsHomogDeg d f) (hg : IsHomogDeg d g) : IsHomogDeg d (f - g) := by
  rw [sub_eq_add_neg]
  exact isHomogDeg_add hf (isHomogDeg_neg hg)

private lemma isHomogDeg_sum {n d : ℕ} {ι : Type} (s : Finset ι)
    (f : ι → MvPolynomial (Fin (n + 1)) k) (hf : ∀ i ∈ s, IsHomogDeg d (f i)) :
    IsHomogDeg d (∑ i ∈ s, f i) := by
  intro m hm
  rcases Finset.mem_biUnion.mp (MvPolynomial.support_sum hm) with ⟨i, hi, hmi⟩
  exact hf i hi m hmi

private lemma isHomogDeg_mul {n d₁ d₂ : ℕ} {f g : MvPolynomial (Fin (n + 1)) k}
    (hf : IsHomogDeg d₁ f) (hg : IsHomogDeg d₂ g) : IsHomogDeg (d₁ + d₂) (f * g) := by
  intro m hm
  rcases Finset.mem_add.mp (MvPolynomial.support_mul f g hm) with ⟨m₁, hm₁, m₂, hm₂, rfl⟩
  rw [Finsupp.sum_add_index' (fun _ => rfl) (fun _ _ _ => rfl), hf m₁ hm₁, hg m₂ hm₂]

private lemma isHomogDeg_pow {n d : ℕ} {f : MvPolynomial (Fin (n + 1)) k}
    (hf : IsHomogDeg d f) : ∀ r : ℕ, IsHomogDeg (r * d) (f ^ r)
  | 0 => by
    intro m hm
    rw [pow_zero] at hm
    have h1 : (1 : MvPolynomial (Fin (n + 1)) k) = MvPolynomial.C 1 := rfl
    rw [h1] at hm
    have hm0 : m = 0 := by
      by_contra hne
      have hc := MvPolynomial.mem_support_iff.mp hm
      rw [MvPolynomial.coeff_C, if_neg (Ne.symm hne)] at hc
      exact hc rfl
    rw [hm0]; simp
  | r + 1 => by
    rw [pow_succ, Nat.add_mul, one_mul]
    exact isHomogDeg_mul (isHomogDeg_pow hf r) hf

private lemma isHomogDeg_prod {n : ℕ} {ι : Type} (s : Finset ι)
    (deg : ι → ℕ) (f : ι → MvPolynomial (Fin (n + 1)) k)
    (hf : ∀ i ∈ s, IsHomogDeg (deg i) (f i)) :
    IsHomogDeg (∑ i ∈ s, deg i) (∏ i ∈ s, f i) := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    simp only [Finset.sum_empty, Finset.prod_empty]
    have h0 := isHomogDeg_pow (k := k) (n := n) (d := 0) (isHomogDeg_zero 0) 0
    simpa using h0
  | @insert a s ha ih =>
    rw [Finset.sum_insert ha, Finset.prod_insert ha]
    exact isHomogDeg_mul (hf a (Finset.mem_insert_self a s))
      (ih (fun i hi => hf i (Finset.mem_insert_of_mem hi)))

private lemma isHomogDeg_aeval {σ : Type} {n d₁ d₂ : ℕ}
    {P : MvPolynomial σ k} (hP : ∀ m ∈ P.support, m.sum (fun _ e => e) = d₁)
    {F : σ → MvPolynomial (Fin (n + 1)) k} (hF : ∀ i, IsHomogDeg d₂ (F i)) :
    IsHomogDeg (d₁ * d₂) (MvPolynomial.aeval F P) := by
  rw [MvPolynomial.as_sum P, map_sum]
  apply isHomogDeg_sum
  intro m hm
  rw [MvPolynomial.monomial_eq, map_mul, MvPolynomial.aeval_C, MvPolynomial.algebraMap_eq]
  apply isHomogDeg_C_mul
  rw [Finsupp.prod, map_prod]
  simp_rw [map_pow, MvPolynomial.aeval_X]
  have hdeg : (∑ i ∈ m.support, m i * d₂) = d₁ * d₂ := by
    rw [← Finset.sum_mul]
    exact congrArg (· * d₂) (hP m hm)
  rw [← hdeg]
  exact isHomogDeg_prod m.support (fun i => m i * d₂) (fun i => F i ^ m i)
    (fun i _ => isHomogDeg_pow (hF i) (m i))

private lemma isHomogDeg_aeval_sum {σ : Type} [Fintype σ] {n d₁ d₂ : ℕ}
    {P : MvPolynomial σ k} (hP : ∀ m ∈ P.support, m.sum (fun _ e => e) = d₁)
    {F : σ → MvPolynomial (Fin (n + 1)) k} (hF : ∀ i, IsHomogDeg d₂ (F i)) :
    IsHomogDeg (d₁ * d₂) (MvPolynomial.aeval F P) :=
  isHomogDeg_aeval hP hF

end ProjTools

/-! ### Section 2: Veronese-2 Invariant Generation for Any Linear Involution (Part 2) -/

section LinearInvolutionInvariants

variable {k : Type} [Field k]

private lemma linearInvolution_actPoly_involutive {N : ℕ} (T : LinearInvolution k N)
    (p : MvPolynomial (Fin (N + 1)) k) :
    T.actPoly (T.actPoly p) = p := by
  induction p using MvPolynomial.induction_on with
  | C a => simp [LinearInvolution.actPoly]
  | add p q hp hq => simp [hp, hq]
  | mul_X p i hp =>
    rw [map_mul, map_mul, hp]
    congr 1
    dsimp only [LinearInvolution.actPoly]
    rw [MvPolynomial.aeval_X, map_sum]
    have h1 : ∀ r : Fin (N + 1),
        MvPolynomial.aeval (fun l => ∑ j : Fin (N + 1), MvPolynomial.C (T.mat l j) * MvPolynomial.X j)
          (MvPolynomial.C (T.mat i r) * MvPolynomial.X r) =
        ∑ j : Fin (N + 1), MvPolynomial.C (T.mat i r * T.mat r j) * MvPolynomial.X j := by
      intro r
      rw [map_mul, MvPolynomial.aeval_C, MvPolynomial.algebraMap_eq, MvPolynomial.aeval_X,
        Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro j _
      rw [← mul_assoc, ← map_mul]
    simp_rw [h1]
    rw [Finset.sum_comm]
    have h2 : ∀ j : Fin (N + 1),
        (∑ r : Fin (N + 1), MvPolynomial.C (T.mat i r * T.mat r j) * MvPolynomial.X j) =
        if i = j then MvPolynomial.X j else 0 := by
      intro j
      rw [← Finset.sum_mul, ← map_sum, T.sq_id i j]
      split_ifs <;> simp
    simp_rw [h2]
    simp

private lemma linearInvolution_actPoly_homog {N d : ℕ} (T : LinearInvolution k N)
    {p : MvPolynomial (Fin (N + 1)) k} (hp : IsHomogDeg d p) :
    IsHomogDeg d (T.actPoly p) := by
  dsimp only [LinearInvolution.actPoly]
  have h := isHomogDeg_aeval (n := N) (d₁ := d) (d₂ := 1) hp (fun i =>
    isHomogDeg_sum Finset.univ (fun j => MvPolynomial.C (T.mat i j) * MvPolynomial.X j)
      (fun j _ => isHomogDeg_C_mul (T.mat i j) (isHomogDeg_X j)))
  simpa only [mul_one] using h

private lemma linearInvolution_eval_actPoly {N : ℕ} (T : LinearInvolution k N)
    (v : Fin (N + 1) → k) (p : MvPolynomial (Fin (N + 1)) k) :
    MvPolynomial.eval v (T.actPoly p) =
      MvPolynomial.eval (fun i => ∑ j : Fin (N + 1), T.mat i j * v j) p := by
  dsimp only [LinearInvolution.actPoly]
  rw [eval_aeval_eq]
  congr 2
  funext i
  simp

/-- Pairing a finsupp `μ : Fin (N + 1) →₀ ℕ` of even total degree `2 * p` into `p` quadratic pairs. -/
private lemma pair_finsupp_even {N : ℕ} :
    ∀ (p : ℕ) (μ : Fin (N + 1) →₀ ℕ),
      μ.sum (fun _ e => e) = 2 * p →
      ∃ ν : (Fin (N + 1) × Fin (N + 1)) →₀ ℕ,
        ν.sum (fun _ e => e) = p ∧
        ∀ (S : Fin (N + 1) → MvPolynomial (Fin (N + 1)) k),
          ν.prod (fun ab e => (S ab.1 * S ab.2) ^ e) = μ.prod (fun i e => S i ^ e)
  | 0, μ, hμ => by
    have hμ0 : μ = 0 := by
      ext i
      simp only [Finsupp.coe_zero, Pi.zero_apply]
      by_contra hne
      have hi : i ∈ μ.support := Finsupp.mem_support_iff.mpr hne
      have hle : μ i ≤ μ.sum (fun _ e => e) :=
        Finset.single_le_sum (fun _ _ => Nat.zero_le _) hi
      omega
    subst hμ0
    exact ⟨0, by simp, fun _ => by simp⟩
  | p + 1, μ, hμ => by
    have hpos : 0 < μ.sum (fun _ e => e) := by omega
    have hne : μ.support.Nonempty := by
      by_contra hempty
      rw [Finset.not_nonempty_iff_eq_empty] at hempty
      have : μ.sum (fun _ e => e) = 0 := by
        rw [Finsupp.sum, hempty, Finset.sum_empty]
      omega
    rcases hne with ⟨i, hi⟩
    have hmi : 1 ≤ μ i := Nat.pos_of_ne_zero (Finsupp.mem_support_iff.mp hi)
    let μ₁ : Fin (N + 1) →₀ ℕ := μ - Finsupp.single i 1
    have hμ₁_add : μ = μ₁ + Finsupp.single i 1 := by
      ext r
      dsimp only [μ₁]
      by_cases hr : r = i
      · subst hr; simp; omega
      · simp [Ne.symm hr]
    have hμ₁_sum : μ₁.sum (fun _ e => e) = 2 * p + 1 := by
      have h1 : μ.sum (fun _ e => e) = μ₁.sum (fun _ e => e) + 1 := by
        conv_lhs => rw [hμ₁_add]
        rw [Finsupp.sum_add_index' (fun _ => rfl) (fun _ _ _ => rfl)]
        simp
      omega
    have hne₁ : μ₁.support.Nonempty := by
      by_contra hempty
      rw [Finset.not_nonempty_iff_eq_empty] at hempty
      have : μ₁.sum (fun _ e => e) = 0 := by
        rw [Finsupp.sum, hempty, Finset.sum_empty]
      omega
    rcases hne₁ with ⟨j, hj⟩
    have hmj : 1 ≤ μ₁ j := Nat.pos_of_ne_zero (Finsupp.mem_support_iff.mp hj)
    let μ₂ : Fin (N + 1) →₀ ℕ := μ₁ - Finsupp.single j 1
    have hμ₂_add : μ₁ = μ₂ + Finsupp.single j 1 := by
      ext r
      dsimp only [μ₂]
      by_cases hr : r = j
      · subst hr; simp; omega
      · simp [Ne.symm hr]
    have hμ₂_sum : μ₂.sum (fun _ e => e) = 2 * p := by
      have h1 : μ₁.sum (fun _ e => e) = μ₂.sum (fun _ e => e) + 1 := by
        conv_lhs => rw [hμ₂_add]
        rw [Finsupp.sum_add_index' (fun _ => rfl) (fun _ _ _ => rfl)]
        simp
      omega
    rcases pair_finsupp_even p μ₂ hμ₂_sum with ⟨ν₂, hν₂_sum, hν₂_prod⟩
    refine ⟨ν₂ + Finsupp.single (i, j) 1, ?_, ?_⟩
    · rw [Finsupp.sum_add_index' (fun _ => rfl) (fun _ _ _ => rfl), hν₂_sum]
      simp
    · intro S
      have hsingle : (Finsupp.single (i, j) 1).prod (fun ab e => (S ab.1 * S ab.2) ^ e) =
          S i * S j := by simp [Finsupp.prod]
      have hsi : (Finsupp.single i 1).prod (fun r e => S r ^ e) = S i := by simp [Finsupp.prod]
      have hsj : (Finsupp.single j 1).prod (fun r e => S r ^ e) = S j := by simp [Finsupp.prod]
      rw [Finsupp.prod_add_index' (fun _ => pow_zero _) (fun _ _ _ => pow_add _ _ _),
        hν₂_prod S, hsingle]
      rw [hμ₁_add, hμ₂_add,
        Finsupp.prod_add_index' (fun _ => pow_zero _) (fun _ _ _ => pow_add _ _ _),
        Finsupp.prod_add_index' (fun _ => pow_zero _) (fun _ _ _ => pow_add _ _ _),
        hsi, hsj]
      ring

private lemma veronese2_invariant_gen {N r : ℕ} (h2 : (2 : k) ≠ 0)
    (T : LinearInvolution k N) (g : MvPolynomial (Fin (N + 1)) k)
    (hg_deg : IsHomogDeg (2 * r) g) (hg_inv : T.actPoly g = g) :
    let S : Fin (N + 1) → MvPolynomial (Fin (N + 1)) k :=
      fun i => MvPolynomial.C (2 : k)⁻¹ * (MvPolynomial.X i + T.actPoly (MvPolynomial.X i))
    let A : Fin (N + 1) → MvPolynomial (Fin (N + 1)) k :=
      fun i => MvPolynomial.C (2 : k)⁻¹ * (MvPolynomial.X i - T.actPoly (MvPolynomial.X i))
    let coords : Fin (N + 1) × Fin (N + 1) ⊕ Fin (N + 1) × Fin (N + 1) →
        MvPolynomial (Fin (N + 1)) k :=
      Sum.elim (fun p => S p.1 * S p.2) (fun p => A p.1 * A p.2)
    ∃ P : MvPolynomial (Fin (N + 1) × Fin (N + 1) ⊕ Fin (N + 1) × Fin (N + 1)) k,
      (∀ m ∈ P.support, m.sum (fun _ e => e) = r) ∧ MvPolynomial.aeval coords P = g := by
  intro S A coords
  have h2inv : (2 : k)⁻¹ + (2 : k)⁻¹ = 1 := by
    have hmul : (2 : k) * ((2 : k)⁻¹ + (2 : k)⁻¹) = 2 * 1 := by
      rw [mul_add, mul_inv_cancel₀ h2, mul_one]; ring
    exact mul_left_cancel₀ h2 hmul
  have hSA_add : ∀ i, S i + A i = MvPolynomial.X i := by
    intro i
    dsimp only [S, A]
    have h : MvPolynomial.C (2 : k)⁻¹ * (MvPolynomial.X i + T.actPoly (MvPolynomial.X i)) +
        MvPolynomial.C (2 : k)⁻¹ * (MvPolynomial.X i - T.actPoly (MvPolynomial.X i)) =
        MvPolynomial.C ((2 : k)⁻¹ + (2 : k)⁻¹) * MvPolynomial.X i := by
      rw [map_add]; ring
    rw [h, h2inv, map_one, one_mul]
  have hTS : ∀ i, T.actPoly (S i) = S i := by
    intro i
    dsimp only [S]
    rw [map_mul, map_add, linearInvolution_actPoly_involutive,
      ← MvPolynomial.algebraMap_eq, AlgHom.commutes, MvPolynomial.algebraMap_eq]; ring
  have hTA : ∀ i, T.actPoly (A i) = -A i := by
    intro i
    dsimp only [A]
    rw [map_mul, map_sub, linearInvolution_actPoly_involutive,
      ← MvPolynomial.algebraMap_eq, AlgHom.commutes, MvPolynomial.algebraMap_eq]
    ring
  let liftSA : MvPolynomial (Fin (N + 1)) k →ₐ[k]
      MvPolynomial (Fin (N + 1) ⊕ Fin (N + 1)) k :=
    MvPolynomial.aeval (fun i => MvPolynomial.X (.inl i) + MvPolynomial.X (.inr i))
  let evalSA : MvPolynomial (Fin (N + 1) ⊕ Fin (N + 1)) k →ₐ[k]
      MvPolynomial (Fin (N + 1)) k :=
    MvPolynomial.aeval (Sum.elim S A)
  let signFlip : MvPolynomial (Fin (N + 1) ⊕ Fin (N + 1)) k →ₐ[k]
      MvPolynomial (Fin (N + 1) ⊕ Fin (N + 1)) k :=
    MvPolynomial.aeval (Sum.elim (fun i => MvPolynomial.X (.inl i))
      (fun i => -MvPolynomial.X (.inr i)))
  have heval_lift : ∀ p : MvPolynomial (Fin (N + 1)) k, evalSA (liftSA p) = p := by
    intro p
    induction p using MvPolynomial.induction_on with
    | C a => simp [liftSA, evalSA]
    | add p q hp hq => simp [hp, hq]
    | mul_X p i hp => simp [liftSA, evalSA, hp, hSA_add i]
  have hT_evalSA : ∀ q : MvPolynomial (Fin (N + 1) ⊕ Fin (N + 1)) k,
      T.actPoly (evalSA q) = evalSA (signFlip q) := by
    intro q
    induction q using MvPolynomial.induction_on with
    | C a => simp [evalSA, signFlip]
    | add p q hp hq => simp [hp, hq]
    | mul_X p u hp =>
      rcases u with i | i
      · simp [evalSA, signFlip, hp, hTS i]
      · simp [evalSA, signFlip, hp, hTA i]
  let q₀ : MvPolynomial (Fin (N + 1) ⊕ Fin (N + 1)) k := liftSA g
  let q : MvPolynomial (Fin (N + 1) ⊕ Fin (N + 1)) k :=
    MvPolynomial.C (2 : k)⁻¹ * (q₀ + signFlip q₀)
  have heval_q : evalSA q = g := by
    dsimp only [q, q₀]
    rw [map_mul, map_add, ← hT_evalSA, heval_lift, hg_inv,
      ← MvPolynomial.algebraMap_eq, AlgHom.commutes, MvPolynomial.algebraMap_eq]
    have h : MvPolynomial.C (2 : k)⁻¹ * (g + g) = MvPolynomial.C ((2 : k)⁻¹ + (2 : k)⁻¹) * g := by
      rw [map_add]; ring
    rw [h, h2inv, map_one, one_mul]
  -- Every monomial in q₀ has total degree 2*r
  have hq₀_deg : ∀ m ∈ q₀.support, m.sum (fun _ e => e) = 2 * r := by
    dsimp only [q₀, liftSA]
    rw [MvPolynomial.as_sum g, map_sum]
    intro m hm
    rcases Finset.mem_biUnion.mp (MvPolynomial.support_sum hm) with ⟨u, hu, hmu⟩
    have hu_deg : u.sum (fun _ e => e) = 2 * r := hg_deg u hu
    rw [MvPolynomial.monomial_eq, map_mul, MvPolynomial.aeval_C, MvPolynomial.algebraMap_eq] at hmu
    have hmu' : m ∈ (MvPolynomial.aeval (fun i : Fin (N + 1) =>
        (MvPolynomial.X (.inl i) + MvPolynomial.X (.inr i) :
          MvPolynomial (Fin (N + 1) ⊕ Fin (N + 1)) k))
        (u.prod fun i e => (MvPolynomial.X i : MvPolynomial (Fin (N + 1)) k) ^ e)).support := by
      have hne := MvPolynomial.mem_support_iff.mp hmu
      rw [MvPolynomial.coeff_C_mul] at hne
      exact MvPolynomial.mem_support_iff.mpr (right_ne_zero_of_mul hne)
    -- Prove by induction on Finset that a product of (X (.inl i) + X (.inr i)) ^ (u i) is homogeneous
    have hprod_hom : ∀ (s : Finset (Fin (N + 1))),
        ∀ m' ∈ (∏ i ∈ s, ((MvPolynomial.X (.inl i) + MvPolynomial.X (.inr i) :
          MvPolynomial (Fin (N + 1) ⊕ Fin (N + 1)) k) ^ u i)).support,
          m'.sum (fun _ e => e) = ∑ i ∈ s, u i := by
      intro s
      induction s using Finset.induction_on with
      | empty =>
        intro m' hm'
        simp only [Finset.prod_empty, Finset.sum_empty] at hm' ⊢
        have hm0 : m' = 0 := by
          by_contra hne
          have hc := MvPolynomial.mem_support_iff.mp hm'
          have h1 : (1 : MvPolynomial (Fin (N + 1) ⊕ Fin (N + 1)) k) = MvPolynomial.C 1 := rfl
          rw [h1, MvPolynomial.coeff_C, if_neg (Ne.symm hne)] at hc
          exact hc rfl
        rw [hm0]; simp
      | @insert a s ha ih =>
        intro m' hm'
        rw [Finset.prod_insert ha] at hm'
        rw [Finset.sum_insert ha]
        rcases Finset.mem_add.mp (MvPolynomial.support_mul _ _ hm') with ⟨m₁, hm₁, m₂, hm₂, rfl⟩
        rw [Finsupp.sum_add_index' (fun _ => rfl) (fun _ _ _ => rfl), ih m₂ hm₂]
        congr 1
        -- (X (.inl a) + X (.inr a)) ^ (u a) is homogeneous of degree u a
        have hlin : ∀ n' : ℕ, ∀ t ∈ ((MvPolynomial.X (.inl a) + MvPolynomial.X (.inr a) :
            MvPolynomial (Fin (N + 1) ⊕ Fin (N + 1)) k) ^ n').support,
            t.sum (fun _ e => e) = n' := by
          intro n'
          induction n' with
          | zero =>
            intro t ht
            rw [pow_zero] at ht
            have ht0 : t = 0 := by
              by_contra hne
              have hc := MvPolynomial.mem_support_iff.mp ht
              have h1 : (1 : MvPolynomial (Fin (N + 1) ⊕ Fin (N + 1)) k) = MvPolynomial.C 1 := rfl
              rw [h1, MvPolynomial.coeff_C, if_neg (Ne.symm hne)] at hc
              exact hc rfl
            rw [ht0]; simp
          | succ n' ihn =>
            intro t ht
            rw [pow_succ] at ht
            rcases Finset.mem_add.mp (MvPolynomial.support_mul _ _ ht) with ⟨t₁, ht₁, t₂, ht₂, rfl⟩
            rw [Finsupp.sum_add_index' (fun _ => rfl) (fun _ _ _ => rfl), ihn t₁ ht₁]
            rcases Finset.mem_union.mp (MvPolynomial.support_add ht₂) with hL | hR
            · rw [MvPolynomial.support_X] at hL; rw [Finset.mem_singleton.mp hL]; simp
            · rw [MvPolynomial.support_X] at hR; rw [Finset.mem_singleton.mp hR]; simp
        exact hlin (u a) m₁ hm₁
    rw [Finsupp.prod, map_prod] at hmu'
    have hmap : (∏ i ∈ u.support, (MvPolynomial.aeval (fun i : Fin (N + 1) =>
        (MvPolynomial.X (.inl i) + MvPolynomial.X (.inr i) :
          MvPolynomial (Fin (N + 1) ⊕ Fin (N + 1)) k))) ((MvPolynomial.X i : MvPolynomial (Fin (N + 1)) k) ^ u i)) =
        ∏ i ∈ u.support, (MvPolynomial.X (.inl i) + MvPolynomial.X (.inr i)) ^ u i := by
      apply Finset.prod_congr rfl; intro i _; simp
    rw [hmap] at hmu'
    rw [hprod_hom u.support m hmu']; exact hu_deg
  -- Action of signFlip on coefficients
  have hsignFlip_coeff : ∀ (p : MvPolynomial (Fin (N + 1) ⊕ Fin (N + 1)) k)
      (m : (Fin (N + 1) ⊕ Fin (N + 1)) →₀ ℕ),
      MvPolynomial.coeff m (signFlip p) =
        (-1 : k) ^ (∑ i : Fin (N + 1), m (.inr i)) * MvPolynomial.coeff m p := by
    intro p m
    have hmon : ∀ (u : (Fin (N + 1) ⊕ Fin (N + 1)) →₀ ℕ) (c : k),
        signFlip (MvPolynomial.monomial u c) =
          MvPolynomial.monomial u (((-1 : k) ^ (∑ i : Fin (N + 1), u (.inr i))) * c) := by
      intro u c
      rw [MvPolynomial.monomial_eq, map_mul, MvPolynomial.aeval_C, MvPolynomial.algebraMap_eq,
        Finsupp.prod, map_prod]
      have hprod : (∏ v ∈ u.support, signFlip (MvPolynomial.X v ^ u v)) =
          MvPolynomial.C ((-1 : k) ^ (∑ i : Fin (N + 1), u (.inr i))) *
            (∏ v ∈ u.support, MvPolynomial.X v ^ u v) := by
        have hterm : ∀ v : Fin (N + 1) ⊕ Fin (N + 1),
            signFlip (MvPolynomial.X v ^ u v) =
              MvPolynomial.C (match v with | .inl _ => 1 | .inr _ => (-1 : k) ^ u v) *
                MvPolynomial.X v ^ u v := by
          intro v
          rcases v with i | i
          · simp [signFlip]
          · dsimp only [signFlip]
            rw [map_pow, MvPolynomial.aeval_X, Sum.elim_inr]
            have hneg : (-MvPolynomial.X (Sum.inr i) : MvPolynomial (Fin (N + 1) ⊕ Fin (N + 1)) k) =
                MvPolynomial.C (-1 : k) * MvPolynomial.X (Sum.inr i) := by
              rw [map_neg, map_one, neg_one_mul]
            rw [hneg, mul_pow, ← map_pow]
        simp_rw [hterm, Finset.prod_mul_distrib, ← map_prod]
        congr 2
        have huniv : (∏ v ∈ u.support, match v with | .inl _ => (1 : k) | .inr _ => (-1 : k) ^ u v) =
            ∏ v : Fin (N + 1) ⊕ Fin (N + 1),
              match v with | .inl _ => (1 : k) | .inr _ => (-1 : k) ^ u v := by
          apply Finset.prod_subset (Finset.subset_univ _)
          intro v _ hv
          have huv : u v = 0 := Finsupp.notMem_support_iff.mp hv
          rcases v with i | i
          · rfl
          · simp [huv]
        rw [huniv, Fintype.prod_sum_type, Finset.prod_const_one, one_mul,
          Finset.prod_pow_eq_pow_sum]
      rw [hprod, MvPolynomial.monomial_eq, map_mul, Finsupp.prod]
      ring
    conv_lhs => rw [MvPolynomial.as_sum p, map_sum]
    simp_rw [hmon, MvPolynomial.coeff_sum, MvPolynomial.coeff_monomial]
    by_cases hm : m ∈ p.support
    · rw [Finset.sum_eq_single m]
      · simp
      · intro u _ hne; rw [if_neg hne]
      · intro h; exact (h hm).elim
    · have h0 : MvPolynomial.coeff m p = 0 := Finsupp.notMem_support_iff.mp hm
      rw [h0, mul_zero]
      apply Finset.sum_eq_zero
      intro u hu
      have hne : u ≠ m := fun h => hm (h ▸ hu)
      rw [if_neg hne]
  -- Every monomial in q.support has degree 2*r AND even aDeg AND even sDeg
  have hq_prop : ∀ m ∈ q.support,
      m.sum (fun _ e => e) = 2 * r ∧ Even (∑ i : Fin (N + 1), m (.inr i)) := by
    intro m hm
    have hne : MvPolynomial.coeff m q ≠ 0 := MvPolynomial.mem_support_iff.mp hm
    dsimp only [q] at hne
    rw [MvPolynomial.coeff_C_mul, MvPolynomial.coeff_add, hsignFlip_coeff] at hne
    have hmq₀ : m ∈ q₀.support := by
      by_contra hnot
      have h0 : MvPolynomial.coeff m q₀ = 0 := Finsupp.notMem_support_iff.mp hnot
      rw [h0, mul_zero, add_zero, mul_zero] at hne
      exact hne rfl
    refine ⟨hq₀_deg m hmq₀, ?_⟩
    by_contra hodd
    rw [Nat.not_even_iff_odd] at hodd
    rw [hodd.neg_one_pow, neg_one_mul, add_neg_cancel, mul_zero] at hne
    exact hne rfl
  -- For each m ∈ q.support, lift evalSA (monomial m 1) to a degree-r monomial in coords
  have hlift_mon : ∀ m ∈ q.support,
      ∃ ν : (Fin (N + 1) × Fin (N + 1) ⊕ Fin (N + 1) × Fin (N + 1)) →₀ ℕ,
        ν.sum (fun _ e => e) = r ∧
        MvPolynomial.aeval coords (MvPolynomial.monomial ν (1 : k)) =
          evalSA (MvPolynomial.monomial m (1 : k)) := by
    intro m hm
    rcases hq_prop m hm with ⟨hdeg, ⟨aHalf, haHalf⟩⟩
    let μS : Fin (N + 1) →₀ ℕ := Finsupp.onFinset Finset.univ (fun i => m (.inl i)) (fun _ _ => Finset.mem_univ _)
    let μA : Fin (N + 1) →₀ ℕ := Finsupp.onFinset Finset.univ (fun i => m (.inr i)) (fun _ _ => Finset.mem_univ _)
    have hμA_sum : μA.sum (fun _ e => e) = 2 * aHalf := by
      rw [Finsupp.sum_fintype _ _ (fun _ => rfl)]
      have hsum : (∑ i : Fin (N + 1), μA i) = ∑ i : Fin (N + 1), m (.inr i) := by
        apply Finset.sum_congr rfl; intro i _; rfl
      rw [hsum, haHalf]; ring
    have htotal : μS.sum (fun _ e => e) + μA.sum (fun _ e => e) = 2 * r := by
      rw [Finsupp.sum_fintype _ _ (fun _ => rfl), Finsupp.sum_fintype _ _ (fun _ => rfl),
        ← hdeg, Finsupp.sum_fintype _ _ (fun _ => rfl), Fintype.sum_sum_type]
      rfl
    have haLe : aHalf ≤ r := by omega
    let sHalf : ℕ := r - aHalf
    have hμS_sum : μS.sum (fun _ e => e) = 2 * sHalf := by omega
    rcases pair_finsupp_even (k := k) sHalf μS hμS_sum with ⟨νS, hνS_sum, hνS_prod⟩
    rcases pair_finsupp_even (k := k) aHalf μA hμA_sum with ⟨νA, hνA_sum, hνA_prod⟩
    let ν : (Fin (N + 1) × Fin (N + 1) ⊕ Fin (N + 1) × Fin (N + 1)) →₀ ℕ :=
      νS.mapDomain Sum.inl + νA.mapDomain Sum.inr
    refine ⟨ν, ?_, ?_⟩
    · dsimp only [ν]
      rw [Finsupp.sum_add_index' (fun _ => rfl) (fun _ _ _ => rfl),
        Finsupp.sum_mapDomain_index (fun _ => rfl) (fun _ _ _ => rfl),
        Finsupp.sum_mapDomain_index (fun _ => rfl) (fun _ _ _ => rfl),
        hνS_sum, hνA_sum]
      omega
    · rw [MvPolynomial.monomial_eq, map_mul, MvPolynomial.aeval_C, map_one, one_mul,
        MvPolynomial.monomial_eq, map_mul, MvPolynomial.aeval_C, map_one, one_mul]
      dsimp only [ν, coords, evalSA]
      rw [Finsupp.prod_add_index' (fun _ => pow_zero _) (fun _ _ _ => pow_add _ _ _),
        map_mul,
        Finsupp.prod_mapDomain_index (fun _ => pow_zero _) (fun _ _ _ => pow_add _ _ _),
        Finsupp.prod_mapDomain_index (fun _ => pow_zero _) (fun _ _ _ => pow_add _ _ _)]
      rw [Finsupp.prod, map_prod, Finsupp.prod, map_prod]
      have hL1 : (∏ x ∈ νS.support,
          (MvPolynomial.aeval (Sum.elim (fun p : Fin (N + 1) × Fin (N + 1) => S p.1 * S p.2) (fun p : Fin (N + 1) × Fin (N + 1) => A p.1 * A p.2)))
            ((MvPolynomial.X (.inl x) : MvPolynomial (Fin (N + 1) × Fin (N + 1) ⊕ Fin (N + 1) × Fin (N + 1)) k) ^ νS x)) = νS.prod (fun ab e => (S ab.1 * S ab.2) ^ e) := by
        rw [Finsupp.prod]
        apply Finset.prod_congr rfl; intro x _; simp
      have hL2 : (∏ x ∈ νA.support,
          (MvPolynomial.aeval (Sum.elim (fun p : Fin (N + 1) × Fin (N + 1) => S p.1 * S p.2) (fun p : Fin (N + 1) × Fin (N + 1) => A p.1 * A p.2)))
            ((MvPolynomial.X (.inr x) : MvPolynomial (Fin (N + 1) × Fin (N + 1) ⊕ Fin (N + 1) × Fin (N + 1)) k) ^ νA x)) = νA.prod (fun ab e => (A ab.1 * A ab.2) ^ e) := by
        rw [Finsupp.prod]
        apply Finset.prod_congr rfl; intro x _; simp
      rw [hL1, hL2, hνS_prod S, hνA_prod A]
      conv_rhs => rw [Finsupp.prod, map_prod]
      have hR : (∏ u ∈ m.support, (MvPolynomial.aeval (Sum.elim S A)) ((MvPolynomial.X u : MvPolynomial (Fin (N + 1) ⊕ Fin (N + 1)) k) ^ m u)) =
          ∏ u : Fin (N + 1) ⊕ Fin (N + 1), (Sum.elim S A u) ^ m u := by
        have h1 : (∏ u ∈ m.support, (MvPolynomial.aeval (Sum.elim S A)) ((MvPolynomial.X u : MvPolynomial (Fin (N + 1) ⊕ Fin (N + 1)) k) ^ m u)) =
            ∏ u ∈ m.support, (Sum.elim S A u) ^ m u := by
          apply Finset.prod_congr rfl; intro u _; simp
        rw [h1]
        apply Finset.prod_subset (Finset.subset_univ _)
        intro u _ hu
        rw [Finsupp.notMem_support_iff.mp hu, pow_zero]
      rw [hR, Fintype.prod_sum_type,
        Finsupp.prod_fintype _ _ (fun _ => pow_zero _),
        Finsupp.prod_fintype _ _ (fun _ => pow_zero _)]
      rfl
  classical
  let P : MvPolynomial (Fin (N + 1) × Fin (N + 1) ⊕ Fin (N + 1) × Fin (N + 1)) k :=
    ∑ m ∈ q.support,
      if hm : m ∈ q.support then
        MvPolynomial.C (MvPolynomial.coeff m q) *
          MvPolynomial.monomial (Classical.choose (hlift_mon m hm)) (1 : k)
      else 0
  refine ⟨P, ?_, ?_⟩
  · intro u hu
    dsimp only [P] at hu
    rcases Finset.mem_biUnion.mp (MvPolynomial.support_sum hu) with ⟨m, hm, hmu⟩
    rw [dif_pos hm] at hmu
    have hne := MvPolynomial.mem_support_iff.mp hmu
    rw [MvPolynomial.coeff_C_mul, MvPolynomial.coeff_monomial] at hne
    by_cases heq : Classical.choose (hlift_mon m hm) = u
    · rw [← heq]
      exact (Classical.choose_spec (hlift_mon m hm)).1
    · rw [if_neg heq, mul_zero] at hne
      exact (hne rfl).elim
  · dsimp only [P]
    rw [map_sum, ← heval_q]
    conv_rhs => rw [MvPolynomial.as_sum q, map_sum]
    apply Finset.sum_congr rfl
    intro m hm
    rw [dif_pos hm, map_mul, MvPolynomial.aeval_C, MvPolynomial.algebraMap_eq]
    trans MvPolynomial.C (MvPolynomial.coeff m q) * evalSA (MvPolynomial.monomial m 1)
    · congr 1
      exact (Classical.choose_spec (hlift_mon m hm)).2
    · rw [MvPolynomial.monomial_eq, MvPolynomial.monomial_eq, map_mul, map_mul,
        MvPolynomial.aeval_C, MvPolynomial.algebraMap_eq, MvPolynomial.aeval_C,
        MvPolynomial.algebraMap_eq, map_one, one_mul]

end LinearInvolutionInvariants

/-! ### Section 3: General Projective Quotient Theorem (Part 1) -/

section ProjectiveQuotient

variable {k : Type} [Field k]

private def finProdEquiv (a b : ℕ) : Fin a × Fin b ≃ Fin (a * b) where
  toFun p := ⟨p.1.1 * b + p.2.1, by
    have h1 := p.1.2
    have h2 := p.2.2
    calc p.1.1 * b + p.2.1 < p.1.1 * b + b := Nat.add_lt_add_left h2 _
      _ = (p.1.1 + 1) * b := by ring
      _ ≤ a * b := Nat.mul_le_mul_right b h1⟩
  invFun x :=
    have hb : 0 < b := by
      by_contra h
      have hb0 : b = 0 := by omega
      subst hb0
      have hx := x.2; simp at hx
    (⟨x.1 / b, Nat.div_lt_of_lt_mul ((Nat.mul_comm a b) ▸ x.2)⟩,
     ⟨x.1 % b, Nat.mod_lt x.1 hb⟩)
  left_inv p := by
    ext
    · dsimp
      have hb : 0 < b := Nat.lt_of_le_of_lt (Nat.zero_le _) p.2.2
      rw [Nat.mul_comm p.1.1 b, Nat.mul_add_div hb, Nat.div_eq_of_lt p.2.2, Nat.add_zero]
    · dsimp
      rw [Nat.mul_comm p.1.1 b, Nat.mul_add_mod, Nat.mod_eq_of_lt p.2.2]
  right_inv x := by
    ext; dsimp
    rw [Nat.mul_comm, Nat.div_add_mod]

private def finSumEquiv (a b : ℕ) : Fin a ⊕ Fin b ≃ Fin (a + b) where
  toFun s := match s with
    | .inl i => ⟨i.1, Nat.lt_of_lt_of_le i.2 (Nat.le_add_right a b)⟩
    | .inr j => ⟨a + j.1, Nat.add_lt_add_left j.2 a⟩
  invFun x :=
    if h : x.1 < a then .inl ⟨x.1, h⟩
    else .inr ⟨x.1 - a, by have := x.2; omega⟩
  left_inv s := by
    rcases s with i | j
    · dsimp; rw [dif_pos i.2]
    · dsimp; rw [dif_neg (by omega)]; congr 1; apply Fin.ext; dsimp; omega
  right_inv x := by
    by_cases h : x.1 < a
    · simp [h]
    · simp [h]; apply Fin.ext; dsimp; omega

/-- Equivalence `Fin (n + 1) × Fin (n + 1) ≃ Fin ((n + 1) * (n + 1))`. -/
private def pairEquiv (n : ℕ) : Fin (n + 1) × Fin (n + 1) ≃ Fin ((n + 1) * (n + 1)) :=
  finProdEquiv (n + 1) (n + 1)

/-- Equivalence `(Fin a × Fin a ⊕ Fin a × Fin a) ≃ Fin (2 * (a * a))`. -/
private def quadEquiv (a : ℕ) :
    (Fin a × Fin a ⊕ Fin a × Fin a) ≃ Fin (2 * (a * a)) :=
  (Equiv.sumCongr (finProdEquiv a a) (finProdEquiv a a)).trans
    ((finSumEquiv (a * a) (a * a)).trans (finCongr (by ring)))

private lemma pos_pred_succ {m : ℕ} (hm : 0 < m) : (m - 1) + 1 = m :=
  Nat.sub_add_cancel hm

/-- For any linear involution `T` on `k^{N+1}`, the degree-2 Veronese-split map `π : ℙ^N → ℙ^M`
is base-point-free, `T`-invariant, separates `T`-orbits, and maps any `T`-invariant Zariski-closed
subset `Y ⊆ ℙ^N` onto a Zariski-closed subset of `ℙ^M`. -/
private lemma linear_involution_projective_quotient
    (h2 : (2 : k) ≠ 0) (hsqrt : ∀ a : k, ∃ r : k, r ^ 2 = a)
    (N : ℕ) (T : LinearInvolution k N) (Y : Set (ProjSpace k N))
    (hY_closed : IsProjClosed Y)
    (hY_inv : ∀ v : NonzeroVec k N, Quot.mk (ProjRel k N) v ∈ Y →
      ∀ hv' : (fun i => ∑ j : Fin (N + 1), T.mat i j * v.1 j) ≠ 0,
        projMk (fun i => ∑ j : Fin (N + 1), T.mat i j * v.1 j) hv' ∈ Y) :
    let M := 2 * ((N + 1) * (N + 1)) - 1
    ∃ (π : HomogMap k N M 2 Set.univ),
      (∀ (v : NonzeroVec k N) (hv' : (fun i => ∑ j : Fin (N + 1), T.mat i j * v.1 j) ≠ 0),
        projMk (fun l => MvPolynomial.eval (fun i => ∑ j : Fin (N + 1), T.mat i j * v.1 j) (π.coords l))
          (π.basePointFree ⟨_, hv'⟩ trivial) =
        projMk (fun l => MvPolynomial.eval v.1 (π.coords l))
          (π.basePointFree v trivial)) ∧
      (∀ (v w : NonzeroVec k N),
        projMk (fun l => MvPolynomial.eval v.1 (π.coords l)) (π.basePointFree v trivial) =
        projMk (fun l => MvPolynomial.eval w.1 (π.coords l)) (π.basePointFree w trivial) →
        Quot.mk (ProjRel k N) v = Quot.mk (ProjRel k N) w ∨
        ∃ c : k, c ≠ 0 ∧ ∀ i, v.1 i = c * (∑ j : Fin (N + 1), T.mat i j * w.1 j)) ∧
      IsProjClosed { r : ProjSpace k M | ∃ p ∈ Y, π.MapsTo p r } := by
  intro M
  have hM_pos : 0 < 2 * ((N + 1) * (N + 1)) := Nat.mul_pos (by decide) (Nat.mul_pos (Nat.succ_pos N) (Nat.succ_pos N))
  have hM_eq : M + 1 = 2 * ((N + 1) * (N + 1)) := Nat.sub_add_cancel hM_pos
  let eQ : (Fin (N + 1) × Fin (N + 1) ⊕ Fin (N + 1) × Fin (N + 1)) ≃ Fin (M + 1) :=
    (quadEquiv (N + 1)).trans (finCongr hM_eq.symm)
  let S : Fin (N + 1) → MvPolynomial (Fin (N + 1)) k :=
    fun i => MvPolynomial.C (2 : k)⁻¹ * (MvPolynomial.X i + T.actPoly (MvPolynomial.X i))
  let A : Fin (N + 1) → MvPolynomial (Fin (N + 1)) k :=
    fun i => MvPolynomial.C (2 : k)⁻¹ * (MvPolynomial.X i - T.actPoly (MvPolynomial.X i))
  let rawCoords : Fin (N + 1) × Fin (N + 1) ⊕ Fin (N + 1) × Fin (N + 1) →
      MvPolynomial (Fin (N + 1)) k :=
    Sum.elim (fun p => S p.1 * S p.2) (fun p => A p.1 * A p.2)
  let πCoords : Fin (M + 1) → MvPolynomial (Fin (N + 1)) k := fun l => rawCoords (eQ.symm l)
  have h2inv : (2 : k)⁻¹ + (2 : k)⁻¹ = 1 := by
    have hmul : (2 : k) * ((2 : k)⁻¹ + (2 : k)⁻¹) = 2 * 1 := by
      rw [mul_add, mul_inv_cancel₀ h2, mul_one]; ring
    exact mul_left_cancel₀ h2 hmul
  have hS_hom : ∀ i, IsHomogDeg 1 (S i) := fun i =>
    isHomogDeg_C_mul _ (isHomogDeg_add (isHomogDeg_X i)
      (linearInvolution_actPoly_homog T (isHomogDeg_X i)))
  have hA_hom : ∀ i, IsHomogDeg 1 (A i) := fun i =>
    isHomogDeg_C_mul _ (isHomogDeg_sub (isHomogDeg_X i)
      (linearInvolution_actPoly_homog T (isHomogDeg_X i)))
  have hπ_hom : ∀ l : Fin (M + 1), IsHomogDeg 2 (πCoords l) := by
    intro l
    dsimp only [πCoords, rawCoords]
    cases eQ.symm l with
    | inl p => exact isHomogDeg_mul (hS_hom p.1) (hS_hom p.2)
    | inr p => exact isHomogDeg_mul (hA_hom p.1) (hA_hom p.2)
  have hS_add_A : ∀ (v : Fin (N + 1) → k) (i : Fin (N + 1)),
      MvPolynomial.eval v (S i) + MvPolynomial.eval v (A i) = v i := by
    intro v i
    dsimp only [S, A]
    simp only [map_mul, map_add, map_sub, MvPolynomial.eval_C, MvPolynomial.eval_X]
    calc (2 : k)⁻¹ * (v i + MvPolynomial.eval v (T.actPoly (MvPolynomial.X i))) +
          (2 : k)⁻¹ * (v i - MvPolynomial.eval v (T.actPoly (MvPolynomial.X i)))
        = ((2 : k)⁻¹ + (2 : k)⁻¹) * v i := by ring
      _ = v i := by rw [h2inv, one_mul]
  have hS_sub_A : ∀ (v : Fin (N + 1) → k) (i : Fin (N + 1)),
      MvPolynomial.eval v (S i) - MvPolynomial.eval v (A i) =
        ∑ j : Fin (N + 1), T.mat i j * v j := by
    intro v i
    dsimp only [S, A]
    simp only [map_mul, map_add, map_sub, MvPolynomial.eval_C, MvPolynomial.eval_X,
      linearInvolution_eval_actPoly]
    calc (2 : k)⁻¹ * (v i + ∑ j : Fin (N + 1), T.mat i j * v j) -
          (2 : k)⁻¹ * (v i - ∑ j : Fin (N + 1), T.mat i j * v j)
        = ((2 : k)⁻¹ + (2 : k)⁻¹) * ∑ j : Fin (N + 1), T.mat i j * v j := by ring
      _ = ∑ j : Fin (N + 1), T.mat i j * v j := by rw [h2inv, one_mul]
  have hπ_bpf : ∀ v : NonzeroVec k N, Quot.mk (ProjRel k N) v ∈ (Set.univ : Set (ProjSpace k N)) →
      (fun l => MvPolynomial.eval v.1 (πCoords l)) ≠ 0 := by
    intro v _ h0
    apply v.2
    funext i
    have hSi2 : MvPolynomial.eval v.1 (S i) * MvPolynomial.eval v.1 (S i) = 0 := by
      have hl := congrFun h0 (eQ (.inl (i, i)))
      simpa [πCoords, rawCoords] using hl
    have hAi2 : MvPolynomial.eval v.1 (A i) * MvPolynomial.eval v.1 (A i) = 0 := by
      have hl := congrFun h0 (eQ (.inr (i, i)))
      simpa [πCoords, rawCoords] using hl
    have hSi : MvPolynomial.eval v.1 (S i) = 0 := mul_self_eq_zero.mp hSi2
    have hAi : MvPolynomial.eval v.1 (A i) = 0 := mul_self_eq_zero.mp hAi2
    have hsum := hS_add_A v.1 i
    rw [hSi, hAi, add_zero] at hsum
    exact hsum.symm
  let π : HomogMap k N M 2 Set.univ := ⟨πCoords, hπ_hom, hπ_bpf⟩
  have hT_vec_sq : ∀ (v : Fin (N + 1) → k) (i : Fin (N + 1)),
      (∑ r : Fin (N + 1), T.mat i r * (∑ j : Fin (N + 1), T.mat r j * v j)) = v i := by
    intro v i
    have h1 : ∀ r : Fin (N + 1),
        T.mat i r * (∑ j : Fin (N + 1), T.mat r j * v j) =
        ∑ j : Fin (N + 1), (T.mat i r * T.mat r j) * v j := by
      intro r; rw [Finset.mul_sum]; apply Finset.sum_congr rfl; intro j _; ring
    simp_rw [h1]
    rw [Finset.sum_comm]
    have h2' : ∀ j : Fin (N + 1),
        (∑ r : Fin (N + 1), T.mat i r * T.mat r j * v j) = if i = j then v j else 0 := by
      intro j; rw [← Finset.sum_mul, T.sq_id i j]; split_ifs <;> simp
    simp_rw [h2']
    simp
  have hTS_eval : ∀ (v : Fin (N + 1) → k) (i : Fin (N + 1)),
      MvPolynomial.eval (fun a => ∑ j : Fin (N + 1), T.mat a j * v j) (S i) =
        MvPolynomial.eval v (S i) := by
    intro v i
    dsimp only [S]
    simp only [map_mul, map_add, MvPolynomial.eval_C, MvPolynomial.eval_X,
      linearInvolution_eval_actPoly, hT_vec_sq]
    ring
  have hTA_eval : ∀ (v : Fin (N + 1) → k) (i : Fin (N + 1)),
      MvPolynomial.eval (fun a => ∑ j : Fin (N + 1), T.mat a j * v j) (A i) =
        -MvPolynomial.eval v (A i) := by
    intro v i
    dsimp only [A]
    simp only [map_mul, map_sub, MvPolynomial.eval_C, MvPolynomial.eval_X,
      linearInvolution_eval_actPoly, hT_vec_sq]
    ring
  refine ⟨π, ?_, ?_, ?_⟩
  -- 1. T-invariance of π
  · intro v hv'
    rw [projMk_eq_iff]
    refine ⟨1, one_ne_zero, fun l => ?_⟩
    rw [one_mul]
    dsimp only [π, πCoords, rawCoords]
    cases eQ.symm l with
    | inl p => simp [hTS_eval]
    | inr p => simp [hTA_eval]
  -- 2. Orbit separation of π
  · intro v w heq
    rw [projMk_eq_iff] at heq
    rcases heq with ⟨lam, hlam, hcoords⟩
    have hU : ∀ i j : Fin (N + 1),
        MvPolynomial.eval v.1 (S i) * MvPolynomial.eval v.1 (S j) =
        lam * (MvPolynomial.eval w.1 (S i) * MvPolynomial.eval w.1 (S j)) := by
      intro i j
      have hl := hcoords (eQ (.inl (i, j)))
      simpa [π, πCoords, rawCoords] using hl
    have hV : ∀ i j : Fin (N + 1),
        MvPolynomial.eval v.1 (A i) * MvPolynomial.eval v.1 (A j) =
        lam * (MvPolynomial.eval w.1 (A i) * MvPolynomial.eval w.1 (A j)) := by
      intro i j
      have hl := hcoords (eQ (.inr (i, j)))
      simpa [π, πCoords, rawCoords] using hl
    rcases hsqrt lam with ⟨mu, hmu⟩
    have hmu_ne : mu ≠ 0 := by
      intro h0; rw [h0, zero_pow (by decide : 2 ≠ 0)] at hmu; exact hlam hmu.symm
    -- Either S(v) = mu * S(w) or S(v) = -mu * S(w)
    have hS_sign : (∀ i, MvPolynomial.eval v.1 (S i) = mu * MvPolynomial.eval w.1 (S i)) ∨
        (∀ i, MvPolynomial.eval v.1 (S i) = (-mu) * MvPolynomial.eval w.1 (S i)) := by
      by_cases hex : ∃ a, MvPolynomial.eval w.1 (S a) ≠ 0
      · rcases hex with ⟨a, ha⟩
        have ha2 : MvPolynomial.eval v.1 (S a) ^ 2 = (mu * MvPolynomial.eval w.1 (S a)) ^ 2 := by
          have := hU a a; rw [← hmu] at this
          calc MvPolynomial.eval v.1 (S a) ^ 2 = MvPolynomial.eval v.1 (S a) * MvPolynomial.eval v.1 (S a) := by ring
            _ = mu ^ 2 * (MvPolynomial.eval w.1 (S a) * MvPolynomial.eval w.1 (S a)) := this
            _ = (mu * MvPolynomial.eval w.1 (S a)) ^ 2 := by ring
        have hdiff : (MvPolynomial.eval v.1 (S a) - mu * MvPolynomial.eval w.1 (S a)) *
            (MvPolynomial.eval v.1 (S a) + mu * MvPolynomial.eval w.1 (S a)) = 0 := by
          calc _ = MvPolynomial.eval v.1 (S a) ^ 2 - (mu * MvPolynomial.eval w.1 (S a)) ^ 2 := by ring
            _ = 0 := sub_eq_zero.mpr ha2
        rcases mul_eq_zero.mp hdiff with hpos | hneg
        · left
          have hSa : MvPolynomial.eval v.1 (S a) = mu * MvPolynomial.eval w.1 (S a) := sub_eq_zero.mp hpos
          intro i
          have hi := hU i a
          rw [hSa, ← hmu] at hi
          have hfac : (MvPolynomial.eval v.1 (S i) - mu * MvPolynomial.eval w.1 (S i)) *
              (mu * MvPolynomial.eval w.1 (S a)) = 0 := by
            calc _ = MvPolynomial.eval v.1 (S i) * (mu * MvPolynomial.eval w.1 (S a)) -
                mu ^ 2 * (MvPolynomial.eval w.1 (S i) * MvPolynomial.eval w.1 (S a)) := by ring
              _ = 0 := sub_eq_zero.mpr hi
          exact sub_eq_zero.mp ((mul_eq_zero.mp hfac).resolve_right (mul_ne_zero hmu_ne ha))
        · right
          have hSa : MvPolynomial.eval v.1 (S a) = (-mu) * MvPolynomial.eval w.1 (S a) := by
            rw [neg_mul]; exact eq_neg_of_add_eq_zero_left hneg
          intro i
          have hi := hU i a
          rw [hSa, ← hmu] at hi
          have hfac : (MvPolynomial.eval v.1 (S i) - (-mu) * MvPolynomial.eval w.1 (S i)) *
              ((-mu) * MvPolynomial.eval w.1 (S a)) = 0 := by
            calc _ = MvPolynomial.eval v.1 (S i) * ((-mu) * MvPolynomial.eval w.1 (S a)) -
                mu ^ 2 * (MvPolynomial.eval w.1 (S i) * MvPolynomial.eval w.1 (S a)) := by ring
              _ = 0 := sub_eq_zero.mpr hi
          exact sub_eq_zero.mp ((mul_eq_zero.mp hfac).resolve_right (mul_ne_zero (neg_ne_zero.mpr hmu_ne) ha))
      · left
        intro i
        have hwi : MvPolynomial.eval w.1 (S i) = 0 := by
          by_contra hne; exact hex ⟨i, hne⟩
        have hvi2 := hU i i
        rw [hwi, mul_zero, mul_zero] at hvi2
        rw [mul_self_eq_zero.mp hvi2, hwi, mul_zero]
    -- Either A(v) = mu * A(w) or A(v) = -mu * A(w)
    have hA_sign : (∀ i, MvPolynomial.eval v.1 (A i) = mu * MvPolynomial.eval w.1 (A i)) ∨
        (∀ i, MvPolynomial.eval v.1 (A i) = (-mu) * MvPolynomial.eval w.1 (A i)) := by
      by_cases hex : ∃ a, MvPolynomial.eval w.1 (A a) ≠ 0
      · rcases hex with ⟨a, ha⟩
        have ha2 : MvPolynomial.eval v.1 (A a) ^ 2 = (mu * MvPolynomial.eval w.1 (A a)) ^ 2 := by
          have := hV a a; rw [← hmu] at this
          calc MvPolynomial.eval v.1 (A a) ^ 2 = MvPolynomial.eval v.1 (A a) * MvPolynomial.eval v.1 (A a) := by ring
            _ = mu ^ 2 * (MvPolynomial.eval w.1 (A a) * MvPolynomial.eval w.1 (A a)) := this
            _ = (mu * MvPolynomial.eval w.1 (A a)) ^ 2 := by ring
        have hdiff : (MvPolynomial.eval v.1 (A a) - mu * MvPolynomial.eval w.1 (A a)) *
            (MvPolynomial.eval v.1 (A a) + mu * MvPolynomial.eval w.1 (A a)) = 0 := by
          calc _ = MvPolynomial.eval v.1 (A a) ^ 2 - (mu * MvPolynomial.eval w.1 (A a)) ^ 2 := by ring
            _ = 0 := sub_eq_zero.mpr ha2
        rcases mul_eq_zero.mp hdiff with hpos | hneg
        · left
          have hAa : MvPolynomial.eval v.1 (A a) = mu * MvPolynomial.eval w.1 (A a) := sub_eq_zero.mp hpos
          intro i
          have hi := hV i a
          rw [hAa, ← hmu] at hi
          have hfac : (MvPolynomial.eval v.1 (A i) - mu * MvPolynomial.eval w.1 (A i)) *
              (mu * MvPolynomial.eval w.1 (A a)) = 0 := by
            calc _ = MvPolynomial.eval v.1 (A i) * (mu * MvPolynomial.eval w.1 (A a)) -
                mu ^ 2 * (MvPolynomial.eval w.1 (A i) * MvPolynomial.eval w.1 (A a)) := by ring
              _ = 0 := sub_eq_zero.mpr hi
          exact sub_eq_zero.mp ((mul_eq_zero.mp hfac).resolve_right (mul_ne_zero hmu_ne ha))
        · right
          have hAa : MvPolynomial.eval v.1 (A a) = (-mu) * MvPolynomial.eval w.1 (A a) := by
            rw [neg_mul]; exact eq_neg_of_add_eq_zero_left hneg
          intro i
          have hi := hV i a
          rw [hAa, ← hmu] at hi
          have hfac : (MvPolynomial.eval v.1 (A i) - (-mu) * MvPolynomial.eval w.1 (A i)) *
              ((-mu) * MvPolynomial.eval w.1 (A a)) = 0 := by
            calc _ = MvPolynomial.eval v.1 (A i) * ((-mu) * MvPolynomial.eval w.1 (A a)) -
                mu ^ 2 * (MvPolynomial.eval w.1 (A i) * MvPolynomial.eval w.1 (A a)) := by ring
              _ = 0 := sub_eq_zero.mpr hi
          exact sub_eq_zero.mp ((mul_eq_zero.mp hfac).resolve_right (mul_ne_zero (neg_ne_zero.mpr hmu_ne) ha))
      · left
        intro i
        have hwi : MvPolynomial.eval w.1 (A i) = 0 := by
          by_contra hne; exact hex ⟨i, hne⟩
        have hvi2 := hV i i
        rw [hwi, mul_zero, mul_zero] at hvi2
        rw [mul_self_eq_zero.mp hvi2, hwi, mul_zero]
    rcases hS_sign with hSp | hSm <;> rcases hA_sign with hAp | hAm
    · left
      rw [quot_mk_eq_iff_projRel]
      refine ⟨mu, hmu_ne, fun i => ?_⟩
      rw [← hS_add_A v.1 i, ← hS_add_A w.1 i, hSp i, hAp i, mul_add]
    · right
      refine ⟨mu, hmu_ne, fun i => ?_⟩
      rw [← hS_add_A v.1 i, ← hS_sub_A w.1 i, hSp i, hAm i]
      ring
    · right
      refine ⟨-mu, neg_ne_zero.mpr hmu_ne, fun i => ?_⟩
      rw [← hS_add_A v.1 i, ← hS_sub_A w.1 i, hSm i, hAp i]
      ring
    · left
      rw [quot_mk_eq_iff_projRel]
      refine ⟨-mu, neg_ne_zero.mpr hmu_ne, fun i => ?_⟩
      rw [← hS_add_A v.1 i, ← hS_add_A w.1 i, hSm i, hAm i, mul_add]
  -- 3. Zariski-closedness of π(Y) ⊆ ℙ^M_k
  · rcases hY_closed with ⟨FY, hFY_hom, hFY_eq⟩
    let XU : Fin (N + 1) → Fin (N + 1) → MvPolynomial (Fin (M + 1)) k :=
      fun i j => MvPolynomial.X (eQ (.inl (i, j)))
    let XV : Fin (N + 1) → Fin (N + 1) → MvPolynomial (Fin (M + 1)) k :=
      fun i j => MvPolynomial.X (eQ (.inr (i, j)))
    -- Explicit defining equations for π(ℙ^N_k):
    -- (a) symmetry of U and V
    -- (b) rank-1 2x2 minors of U and V
    -- (c) eigen-relations (T - I) U = 0 and (T + I) V = 0
    let F_img : Set (MvPolynomial (Fin (M + 1)) k) :=
      { P | (∃ i j, P = XU i j - XU j i) ∨
            (∃ i j, P = XV i j - XV j i) ∨
            (∃ i j r s, P = XU i j * XU r s - XU i s * XU r j) ∨
            (∃ i j r s, P = XV i j * XV r s - XV i s * XV r j) ∨
            (∃ i r, P = (∑ j : Fin (N + 1), MvPolynomial.C (T.mat i j) * XU j r) - XU i r) ∨
            (∃ i r, P = (∑ j : Fin (N + 1), MvPolynomial.C (T.mat i j) * XV j r) + XV i r) }
    -- For each f ∈ FY of degree d, lift f_+^2 and f_-^2 via Part 2!
    let reidx : MvPolynomial (Fin (N + 1) × Fin (N + 1) ⊕ Fin (N + 1) × Fin (N + 1)) k →ₐ[k]
        MvPolynomial (Fin (M + 1)) k :=
      MvPolynomial.aeval (fun u => MvPolynomial.X (eQ u))
    have hreidx_hom : ∀ (r : ℕ) (P : MvPolynomial (Fin (N + 1) × Fin (N + 1) ⊕ Fin (N + 1) × Fin (N + 1)) k),
        (∀ m ∈ P.support, m.sum (fun _ e => e) = r) → IsHomogDeg r (reidx P) := by
      intro r P hP
      have h := isHomogDeg_aeval (d₁ := r) (d₂ := 1) hP (fun u => isHomogDeg_X (eQ u))
      simpa only [mul_one] using h
    have hreidx_eval : ∀ (v : Fin (N + 1) → k)
        (P : MvPolynomial (Fin (N + 1) × Fin (N + 1) ⊕ Fin (N + 1) × Fin (N + 1)) k),
        MvPolynomial.eval (fun l => MvPolynomial.eval v (πCoords l)) (reidx P) =
          MvPolynomial.eval v (MvPolynomial.aeval rawCoords P) := by
      intro v P
      dsimp only [reidx]
      rw [eval_aeval_eq, eval_aeval_eq]
      congr 2
      funext u
      simp [πCoords]
    -- Lift any T-invariant homogeneous polynomial of even degree 2*d to MvPolynomial (Fin (M+1)) k
    have hlift_even : ∀ (d : ℕ) (g : MvPolynomial (Fin (N + 1)) k),
        IsHomogDeg (2 * d) g → T.actPoly g = g →
        ∃ Q : MvPolynomial (Fin (M + 1)) k,
          IsHomogDeg d Q ∧
          ∀ v : Fin (N + 1) → k, MvPolynomial.eval (fun l => MvPolynomial.eval v (πCoords l)) Q =
            MvPolynomial.eval v g := by
      intro d g hg_deg hg_inv
      rcases veronese2_invariant_gen h2 T g hg_deg hg_inv with ⟨P, hP_deg, hP_eq⟩
      refine ⟨reidx P, hreidx_hom d P hP_deg, fun v => ?_⟩
      rw [hreidx_eval, hP_eq]
    -- Defining family for π(Y): F_img ∪ { Q : ∃ f ∈ FY, ... }
    let F_tot : Set (MvPolynomial (Fin (M + 1)) k) :=
      F_img ∪ { Q | ∃ d : ℕ, IsHomogDeg d Q ∧
        ∃ f ∈ FY,
          (∀ v : Fin (N + 1) → k,
            MvPolynomial.eval (fun l => MvPolynomial.eval v (πCoords l)) Q =
              (MvPolynomial.eval v f + MvPolynomial.eval v (T.actPoly f)) ^ 2) ∨
          (∀ v : Fin (N + 1) → k,
            MvPolynomial.eval (fun l => MvPolynomial.eval v (πCoords l)) Q =
              (MvPolynomial.eval v f - MvPolynomial.eval v (T.actPoly f)) ^ 2) }
    refine ⟨F_tot, ?_, ?_⟩
    -- All polynomials in F_tot are homogeneous
    · intro P hP
      rcases hP with hPimg | ⟨d, hd, _⟩
      · rcases hPimg with ⟨i, j, rfl⟩ | ⟨i, j, rfl⟩ | ⟨i, j, r, s, rfl⟩ |
            ⟨i, j, r, s, rfl⟩ | ⟨i, r, rfl⟩ | ⟨i, r, rfl⟩
        · exact ⟨1, isHomogDeg_sub (isHomogDeg_X _) (isHomogDeg_X _)⟩
        · exact ⟨1, isHomogDeg_sub (isHomogDeg_X _) (isHomogDeg_X _)⟩
        · exact ⟨2, isHomogDeg_sub (isHomogDeg_mul (isHomogDeg_X _) (isHomogDeg_X _))
            (isHomogDeg_mul (isHomogDeg_X _) (isHomogDeg_X _))⟩
        · exact ⟨2, isHomogDeg_sub (isHomogDeg_mul (isHomogDeg_X _) (isHomogDeg_X _))
            (isHomogDeg_mul (isHomogDeg_X _) (isHomogDeg_X _))⟩
        · exact ⟨1, isHomogDeg_sub (isHomogDeg_sum Finset.univ _
            (fun j _ => isHomogDeg_C_mul _ (isHomogDeg_X _))) (isHomogDeg_X _)⟩
        · exact ⟨1, isHomogDeg_add (isHomogDeg_sum Finset.univ _
            (fun j _ => isHomogDeg_C_mul _ (isHomogDeg_X _))) (isHomogDeg_X _)⟩
      · exact ⟨d, hd⟩
    -- Exact zero locus characterization: r ∈ π(Y) ↔ ∀ Q ∈ F_tot, VanishesAt Q r
    · intro r
      constructor
      -- (→) If r = π(p) for p ∈ Y, then every Q ∈ F_tot vanishes at r
      · rintro ⟨p, hpY, hpr⟩
        rcases hpr with ⟨v, _, rfl, rfl⟩
        intro Q hQ
        have hQhom : ∃ d, IsHomogDeg d Q := by
          rcases hQ with hPimg | ⟨d, hd, _⟩
          · rcases hPimg with ⟨i, j, rfl⟩ | ⟨i, j, rfl⟩ | ⟨i, j, r, s, rfl⟩ |
                ⟨i, j, r, s, rfl⟩ | ⟨i, r, rfl⟩ | ⟨i, r, rfl⟩
            · exact ⟨1, isHomogDeg_sub (isHomogDeg_X _) (isHomogDeg_X _)⟩
            · exact ⟨1, isHomogDeg_sub (isHomogDeg_X _) (isHomogDeg_X _)⟩
            · exact ⟨2, isHomogDeg_sub (isHomogDeg_mul (isHomogDeg_X _) (isHomogDeg_X _))
                (isHomogDeg_mul (isHomogDeg_X _) (isHomogDeg_X _))⟩
            · exact ⟨2, isHomogDeg_sub (isHomogDeg_mul (isHomogDeg_X _) (isHomogDeg_X _))
                (isHomogDeg_mul (isHomogDeg_X _) (isHomogDeg_X _))⟩
            · exact ⟨1, isHomogDeg_sub (isHomogDeg_sum Finset.univ _
                (fun j _ => isHomogDeg_C_mul _ (isHomogDeg_X _))) (isHomogDeg_X _)⟩
            · exact ⟨1, isHomogDeg_add (isHomogDeg_sum Finset.univ _
                (fun j _ => isHomogDeg_C_mul _ (isHomogDeg_X _))) (isHomogDeg_X _)⟩
          · exact ⟨d, hd⟩
        rcases hQhom with ⟨dQ, hdQ⟩
        rw [vanishesAt_iff hdQ]
        rcases hQ with hPimg | ⟨_, _, f, hfFY, hQplus | hQminus⟩
        · rcases hPimg with ⟨i, j, rfl⟩ | ⟨i, j, rfl⟩ | ⟨i, j, a, b, rfl⟩ |
              ⟨i, j, a, b, rfl⟩ | ⟨i, a, rfl⟩ | ⟨i, a, rfl⟩
          · simp [XU, π, πCoords, rawCoords]; ring
          · simp [XV, π, πCoords, rawCoords]; ring
          · simp [XU, π, πCoords, rawCoords]; ring
          · simp [XV, π, πCoords, rawCoords]; ring
          · simp only [XU, π, πCoords, rawCoords, map_sub, map_sum, map_mul,
              MvPolynomial.eval_C, MvPolynomial.eval_X, Equiv.symm_apply_apply, Sum.elim_inl]
            have hT_S : (∑ j : Fin (N + 1), T.mat i j * MvPolynomial.eval v.1 (S j)) =
                MvPolynomial.eval v.1 (S i) := by
              have h1 : ∀ j, T.mat i j * MvPolynomial.eval v.1 (S j) =
                  (2 : k)⁻¹ * (T.mat i j * v.1 j +
                    T.mat i j * (∑ b : Fin (N + 1), T.mat j b * v.1 b)) := by
                intro j; dsimp only [S]
                simp only [map_mul, map_add, MvPolynomial.eval_C, MvPolynomial.eval_X,
                  linearInvolution_eval_actPoly]; ring
              simp_rw [h1, ← Finset.mul_sum, Finset.sum_add_distrib, hT_vec_sq]
              dsimp only [S]
              simp only [map_mul, map_add, MvPolynomial.eval_C, MvPolynomial.eval_X,
                linearInvolution_eval_actPoly]
              ring
            calc (∑ j : Fin (N + 1), T.mat i j * (MvPolynomial.eval v.1 (S j) * MvPolynomial.eval v.1 (S a))) -
                  MvPolynomial.eval v.1 (S i) * MvPolynomial.eval v.1 (S a)
                = ((∑ j : Fin (N + 1), T.mat i j * MvPolynomial.eval v.1 (S j)) -
                    MvPolynomial.eval v.1 (S i)) * MvPolynomial.eval v.1 (S a) := by
                    rw [sub_mul, Finset.sum_mul]; congr 1; apply Finset.sum_congr rfl; intro j _; ring
              _ = 0 := by rw [hT_S, sub_self, zero_mul]
          · simp only [XV, π, πCoords, rawCoords, map_add, map_sum, map_mul,
              MvPolynomial.eval_C, MvPolynomial.eval_X, Equiv.symm_apply_apply, Sum.elim_inr]
            have hT_A : (∑ j : Fin (N + 1), T.mat i j * MvPolynomial.eval v.1 (A j)) =
                -MvPolynomial.eval v.1 (A i) := by
              have h1 : ∀ j, T.mat i j * MvPolynomial.eval v.1 (A j) =
                  (2 : k)⁻¹ * (T.mat i j * v.1 j -
                    T.mat i j * (∑ b : Fin (N + 1), T.mat j b * v.1 b)) := by
                intro j; dsimp only [A]
                simp only [map_mul, map_sub, MvPolynomial.eval_C, MvPolynomial.eval_X,
                  linearInvolution_eval_actPoly]; ring
              simp_rw [h1, ← Finset.mul_sum, Finset.sum_sub_distrib, hT_vec_sq]
              dsimp only [A]
              simp only [map_mul, map_sub, MvPolynomial.eval_C, MvPolynomial.eval_X,
                linearInvolution_eval_actPoly]
              ring
            calc (∑ j : Fin (N + 1), T.mat i j * (MvPolynomial.eval v.1 (A j) * MvPolynomial.eval v.1 (A a))) +
                  MvPolynomial.eval v.1 (A i) * MvPolynomial.eval v.1 (A a)
                = ((∑ j : Fin (N + 1), T.mat i j * MvPolynomial.eval v.1 (A j)) +
                    MvPolynomial.eval v.1 (A i)) * MvPolynomial.eval v.1 (A a) := by
                    rw [add_mul, Finset.sum_mul]; congr 1; apply Finset.sum_congr rfl; intro j _; ring
              _ = 0 := by rw [hT_A, neg_add_cancel, zero_mul]
        · have hfv : MvPolynomial.eval v.1 f = 0 := (hFY_eq _).mp hpY f hfFY v rfl
          have hTv_ne : (fun i => ∑ j : Fin (N + 1), T.mat i j * v.1 j) ≠ 0 := by
            intro h0
            apply v.2
            funext i
            rw [← hT_vec_sq v.1 i]
            have h0' : ∀ r, (∑ j : Fin (N + 1), T.mat r j * v.1 j) = 0 := fun r => congrFun h0 r
            simp [h0']
          have hTvY := hY_inv v hpY hTv_ne
          have hfTv : MvPolynomial.eval v.1 (T.actPoly f) = 0 := by
            rw [linearInvolution_eval_actPoly]
            exact (hFY_eq _).mp hTvY f hfFY ⟨_, hTv_ne⟩ rfl
          change MvPolynomial.eval (fun l => MvPolynomial.eval v.1 (πCoords l)) Q = 0
          rw [hQplus, hfv, hfTv, add_zero, zero_pow (by decide : 2 ≠ 0)]
        · have hfv : MvPolynomial.eval v.1 f = 0 := (hFY_eq _).mp hpY f hfFY v rfl
          have hTv_ne : (fun i => ∑ j : Fin (N + 1), T.mat i j * v.1 j) ≠ 0 := by
            intro h0
            apply v.2
            funext i
            rw [← hT_vec_sq v.1 i]
            have h0' : ∀ r, (∑ j : Fin (N + 1), T.mat r j * v.1 j) = 0 := fun r => congrFun h0 r
            simp [h0']
          have hTvY := hY_inv v hpY hTv_ne
          have hfTv : MvPolynomial.eval v.1 (T.actPoly f) = 0 := by
            rw [linearInvolution_eval_actPoly]
            exact (hFY_eq _).mp hTvY f hfFY ⟨_, hTv_ne⟩ rfl
          change MvPolynomial.eval (fun l => MvPolynomial.eval v.1 (πCoords l)) Q = 0
          rw [hQminus, hfv, hfTv, sub_self, zero_pow (by decide : 2 ≠ 0)]
      -- (←) If every Q ∈ F_tot vanishes at r, reconstruct v ∈ Y with π([v]) = r!
      · intro hvan
        induction r using Quot.ind with
        | _ z =>
          let U : Fin (N + 1) → Fin (N + 1) → k := fun i j => z.1 (eQ (.inl (i, j)))
          let V : Fin (N + 1) → Fin (N + 1) → k := fun i j => z.1 (eQ (.inr (i, j)))
          have hUsym : ∀ i j, U i j = U j i := by
            intro i j
            have h := hvan (XU i j - XU j i) (Or.inl (Or.inl ⟨i, j, rfl⟩)) z rfl
            exact sub_eq_zero.mp (by simpa [XU, U] using h)
          have hVsym : ∀ i j, V i j = V j i := by
            intro i j
            have h := hvan (XV i j - XV j i) (Or.inl (Or.inr (Or.inl ⟨i, j, rfl⟩))) z rfl
            exact sub_eq_zero.mp (by simpa [XV, V] using h)
          have hUrk : ∀ i j a b, U i j * U a b = U i b * U a j := by
            intro i j a b
            have h := hvan (XU i j * XU a b - XU i b * XU a j)
              (Or.inl (Or.inr (Or.inr (Or.inl ⟨i, j, a, b, rfl⟩)))) z rfl
            exact sub_eq_zero.mp (by simpa [XU, U] using h)
          have hVrk : ∀ i j a b, V i j * V a b = V i b * V a j := by
            intro i j a b
            have h := hvan (XV i j * XV a b - XV i b * XV a j)
              (Or.inl (Or.inr (Or.inr (Or.inr (Or.inl ⟨i, j, a, b, rfl⟩))))) z rfl
            exact sub_eq_zero.mp (by simpa [XV, V] using h)
          have hUeig : ∀ i a, (∑ j : Fin (N + 1), T.mat i j * U j a) = U i a := by
            intro i a
            have h := hvan ((∑ j : Fin (N + 1), MvPolynomial.C (T.mat i j) * XU j a) - XU i a)
              (Or.inl (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨i, a, rfl⟩)))))) z rfl
            exact sub_eq_zero.mp (by simpa [XU, U] using h)
          have hVeig : ∀ i a, (∑ j : Fin (N + 1), T.mat i j * V j a) = -V i a := by
            intro i a
            have h := hvan ((∑ j : Fin (N + 1), MvPolynomial.C (T.mat i j) * XV j a) + XV i a)
              (Or.inl (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr ⟨i, a, rfl⟩)))))) z rfl
            exact eq_neg_of_add_eq_zero_left (by simpa [XV, V] using h)
          -- Factor symmetric rank-≤1 matrix U as s_i * s_j with T s = s
          have hUfac : ∃ s : Fin (N + 1) → k,
              (∀ i j, s i * s j = U i j) ∧ (∀ i, (∑ j : Fin (N + 1), T.mat i j * s j) = s i) := by
            by_cases hex : ∃ a, U a a ≠ 0
            · rcases hex with ⟨a, ha⟩
              rcases hsqrt (U a a) with ⟨sa, hsa⟩
              have hsa_ne : sa ≠ 0 := by
                intro h0; rw [h0, zero_pow (by decide : 2 ≠ 0)] at hsa; exact ha hsa.symm
              let s : Fin (N + 1) → k := fun i => U i a / sa
              refine ⟨s, ?_, ?_⟩
              · intro i j
                apply mul_right_cancel₀ ha
                dsimp only [s]
                have hsq : sa * sa = U a a := by rw [← sq, hsa]
                have h1 : (U i a / sa) * (U j a / sa) * U a a =
                    ((U i a / sa) * sa) * ((U j a / sa) * sa) := by rw [← hsq]; ring
                rw [h1, div_mul_cancel₀ _ hsa_ne, div_mul_cancel₀ _ hsa_ne]
                rw [hUsym j a, ← hUrk i a a j, hUsym a j]
              · intro i
                dsimp only [s]
                have h1 : (∑ j : Fin (N + 1), T.mat i j * (U j a / sa)) =
                    (∑ j : Fin (N + 1), T.mat i j * U j a) / sa := by
                  simp_rw [div_eq_mul_inv, ← mul_assoc, ← Finset.sum_mul]
                rw [h1, hUeig i a]
            · refine ⟨0, ?_, fun i => by simp⟩
              intro i j
              have hUi : U i i = 0 := by by_contra h; exact hex ⟨i, h⟩
              have hUj : U j j = 0 := by by_contra h; exact hex ⟨j, h⟩
              have h2' : U i j * U i j = 0 := by
                have := hUrk i j j i
                rw [hUi, hUj, mul_zero] at this
                rw [hUsym j i] at this
                exact this
              simp [mul_self_eq_zero.mp h2']
          -- Factor symmetric rank-≤1 matrix V as t_i * t_j with T t = -t
          have hVfac : ∃ t : Fin (N + 1) → k,
              (∀ i j, t i * t j = V i j) ∧ (∀ i, (∑ j : Fin (N + 1), T.mat i j * t j) = -t i) := by
            by_cases hex : ∃ a, V a a ≠ 0
            · rcases hex with ⟨a, ha⟩
              rcases hsqrt (V a a) with ⟨ta, hta⟩
              have hta_ne : ta ≠ 0 := by
                intro h0; rw [h0, zero_pow (by decide : 2 ≠ 0)] at hta; exact ha hta.symm
              let t : Fin (N + 1) → k := fun i => V i a / ta
              refine ⟨t, ?_, ?_⟩
              · intro i j
                apply mul_right_cancel₀ ha
                dsimp only [t]
                have hsq : ta * ta = V a a := by rw [← sq, hta]
                have h1 : (V i a / ta) * (V j a / ta) * V a a =
                    ((V i a / ta) * ta) * ((V j a / ta) * ta) := by rw [← hsq]; ring
                rw [h1, div_mul_cancel₀ _ hta_ne, div_mul_cancel₀ _ hta_ne]
                rw [hVsym j a, ← hVrk i a a j, hVsym a j]
              · intro i
                dsimp only [t]
                have h1 : (∑ j : Fin (N + 1), T.mat i j * (V j a / ta)) =
                    (∑ j : Fin (N + 1), T.mat i j * V j a) / ta := by
                  simp_rw [div_eq_mul_inv, ← mul_assoc, ← Finset.sum_mul]
                rw [h1, hVeig i a, neg_div]
            · refine ⟨0, ?_, fun i => by simp⟩
              intro i j
              have hVi : V i i = 0 := by by_contra h; exact hex ⟨i, h⟩
              have hVj : V j j = 0 := by by_contra h; exact hex ⟨j, h⟩
              have h2' : V i j * V i j = 0 := by
                have := hVrk i j j i
                rw [hVi, hVj, mul_zero] at this
                rw [hVsym j i] at this
                exact this
              simp [mul_self_eq_zero.mp h2']
          rcases hUfac with ⟨s, hs_prod, hs_eig⟩
          rcases hVfac with ⟨t, ht_prod, ht_eig⟩
          let v : Fin (N + 1) → k := fun i => s i + t i
          have hv_S : ∀ i, MvPolynomial.eval v (S i) = s i := by
            intro i
            dsimp only [S]
            simp only [map_mul, map_add, MvPolynomial.eval_C, MvPolynomial.eval_X,
              linearInvolution_eval_actPoly]
            have hTv : (∑ j : Fin (N + 1), T.mat i j * v j) = s i - t i := by
              dsimp only [v]
              simp_rw [mul_add, Finset.sum_add_distrib, hs_eig, ht_eig, sub_eq_add_neg]
            rw [hTv]
            dsimp only [v]
            calc (2 : k)⁻¹ * (s i + t i + (s i - t i)) = ((2 : k)⁻¹ + (2 : k)⁻¹) * s i := by ring
              _ = s i := by rw [h2inv, one_mul]
          have hv_A : ∀ i, MvPolynomial.eval v (A i) = t i := by
            intro i
            dsimp only [A]
            simp only [map_mul, map_sub, MvPolynomial.eval_C, MvPolynomial.eval_X,
              linearInvolution_eval_actPoly]
            have hTv : (∑ j : Fin (N + 1), T.mat i j * v j) = s i - t i := by
              dsimp only [v]
              simp_rw [mul_add, Finset.sum_add_distrib, hs_eig, ht_eig, sub_eq_add_neg]
            rw [hTv]
            dsimp only [v]
            calc (2 : k)⁻¹ * (s i + t i - (s i - t i)) = ((2 : k)⁻¹ + (2 : k)⁻¹) * t i := by ring
              _ = t i := by rw [h2inv, one_mul]
          have hπv_eq_z : (fun l => MvPolynomial.eval v (πCoords l)) = z.1 := by
            funext l
            dsimp only [πCoords, rawCoords]
            cases hcase : eQ.symm l with
            | inl p =>
              simp only [Sum.elim_inl, map_mul, hv_S, hs_prod]
              dsimp only [U]
              have hl : eQ (.inl p) = l := by rw [← hcase, Equiv.apply_symm_apply]
              rw [hl]
            | inr p =>
              simp only [Sum.elim_inr, map_mul, hv_A, ht_prod]
              dsimp only [V]
              have hl : eQ (.inr p) = l := by rw [← hcase, Equiv.apply_symm_apply]
              rw [hl]
          have hv_ne : v ≠ 0 := by
            intro h0
            apply z.2
            rw [← hπv_eq_z]
            funext l
            rw [h0]
            have hS0 : ∀ i, MvPolynomial.eval (0 : Fin (N + 1) → k) (S i) = 0 := by
              intro i
              have h := eval_smul_homog (hS_hom i) 0 0
              simpa using h
            have hA0 : ∀ i, MvPolynomial.eval (0 : Fin (N + 1) → k) (A i) = 0 := by
              intro i
              have h := eval_smul_homog (hA_hom i) 0 0
              simpa using h
            dsimp only [πCoords, rawCoords]
            cases eQ.symm l with
            | inl p => simp only [Sum.elim_inl, map_mul, hS0, mul_zero]; rfl
            | inr p => simp only [Sum.elim_inr, map_mul, hA0, mul_zero]; rfl
          -- Show [v] ∈ Y!
          have hvY : projMk v hv_ne ∈ Y := by
            rw [hFY_eq]
            intro f hfFY
            rcases hFY_hom f hfFY with ⟨df, hdf⟩
            rw [vanishesAt_iff hdf]
            -- Lift (f + T f)^2 and (f - T f)^2
            have hf_plus_hom : IsHomogDeg (2 * df) ((f + T.actPoly f) ^ 2) := by
              have h := isHomogDeg_pow (isHomogDeg_add hdf (linearInvolution_actPoly_homog T hdf)) 2
              simpa [mul_comm] using h
            have hf_plus_inv : T.actPoly ((f + T.actPoly f) ^ 2) = (f + T.actPoly f) ^ 2 := by
              rw [map_pow, map_add, linearInvolution_actPoly_involutive]; ring
            have hf_minus_hom : IsHomogDeg (2 * df) ((f - T.actPoly f) ^ 2) := by
              have h := isHomogDeg_pow (isHomogDeg_sub hdf (linearInvolution_actPoly_homog T hdf)) 2
              simpa [mul_comm] using h
            have hf_minus_inv : T.actPoly ((f - T.actPoly f) ^ 2) = (f - T.actPoly f) ^ 2 := by
              rw [map_pow, map_sub, linearInvolution_actPoly_involutive]
              ring
            rcases hlift_even df ((f + T.actPoly f) ^ 2) hf_plus_hom hf_plus_inv with ⟨Qp, hQp_hom, hQp_ev⟩
            rcases hlift_even df ((f - T.actPoly f) ^ 2) hf_minus_hom hf_minus_inv with ⟨Qm, hQm_hom, hQm_ev⟩
            have hQp_mem : Qp ∈ F_tot := Or.inr ⟨df, hQp_hom, f, hfFY, Or.inl (fun u => by
              rw [hQp_ev u, map_pow, map_add])⟩
            have hQm_mem : Qm ∈ F_tot := Or.inr ⟨df, hQm_hom, f, hfFY, Or.inr (fun u => by
              rw [hQm_ev u, map_pow, map_sub])⟩
            have hp0 : (MvPolynomial.eval v f + MvPolynomial.eval v (T.actPoly f)) ^ 2 = 0 := by
              have h := hvan Qp hQp_mem z rfl
              rw [← hπv_eq_z, hQp_ev v, map_pow, map_add] at h
              exact h
            have hm0 : (MvPolynomial.eval v f - MvPolynomial.eval v (T.actPoly f)) ^ 2 = 0 := by
              have h := hvan Qm hQm_mem z rfl
              rw [← hπv_eq_z, hQm_ev v, map_pow, map_sub] at h
              exact h
            have hp0' : MvPolynomial.eval v f + MvPolynomial.eval v (T.actPoly f) = 0 :=
              eq_zero_of_pow_eq_zero hp0
            have hm0' : MvPolynomial.eval v f - MvPolynomial.eval v (T.actPoly f) = 0 :=
              eq_zero_of_pow_eq_zero hm0
            have h2f : (2 : k) * MvPolynomial.eval v f = 0 := by
              calc (2 : k) * MvPolynomial.eval v f
                  = (MvPolynomial.eval v f + MvPolynomial.eval v (T.actPoly f)) +
                    (MvPolynomial.eval v f - MvPolynomial.eval v (T.actPoly f)) := by ring
                _ = 0 := by rw [hp0', hm0', add_zero]
            exact (mul_eq_zero.mp h2f).resolve_left h2
          refine ⟨projMk v hv_ne, hvY, ⟨v, hv_ne⟩, trivial, rfl, ?_⟩
          show projMk (fun j => MvPolynomial.eval v (π.coords j)) (π.basePointFree ⟨v, hv_ne⟩ trivial) =
            projMk z.1 z.2
          rw [projMk_eq_iff]
          exact ⟨1, one_ne_zero, fun l => by rw [one_mul]; exact congrFun hπv_eq_z l⟩

/-- Part 1: General Projective Quotient Theorem for any regular projective involution `σ` on any
Zariski-closed projective subset `X ⊆ ℙ^n_k`. -/
private lemma general_projective_quotient
    (h2 : (2 : k) ≠ 0) (hsqrt : ∀ a : k, ∃ r : k, r ^ 2 = a)
    (n d : ℕ) (X : Set (ProjSpace k n)) (σ : ProjInvolution k n d X)
    (hX_closed : IsProjClosed X) :
    ∃ (M e : ℕ) (q : HomogMap k n M e X),
      1 ≤ e ∧
      (∀ p ∈ X, ∀ p' q₁ q₂,
        σ.map.MapsTo p p' → q.MapsTo p q₁ → q.MapsTo p' q₂ → q₁ = q₂) ∧
      (∀ p₁ ∈ X, ∀ p₂ ∈ X, ∀ r,
        q.MapsTo p₁ r → q.MapsTo p₂ r → p₁ = p₂ ∨ σ.map.MapsTo p₁ p₂) ∧
      IsProjClosed { r : ProjSpace k M | ∃ p ∈ X, q.MapsTo p r } := by
  let N : ℕ := (n + 1) * (n + 1) - 1
  have hN_pos : 0 < (n + 1) * (n + 1) := Nat.mul_pos (Nat.succ_pos n) (Nat.succ_pos n)
  have hN_eq : N + 1 = (n + 1) * (n + 1) := Nat.sub_add_cancel hN_pos
  let eP : Fin (n + 1) × Fin (n + 1) ≃ Fin (N + 1) :=
    (pairEquiv n).trans (finCongr hN_eq.symm)
  -- Segre graph embedding Φ : X → ℙ^N_k, x ↦ [x_i * σ(x)_j]
  let ΦCoords : Fin (N + 1) → MvPolynomial (Fin (n + 1)) k := fun a =>
    MvPolynomial.X (eP.symm a).1 * σ.map.coords (eP.symm a).2
  have hΦ_hom : ∀ a : Fin (N + 1), IsHomogDeg (1 + d) (ΦCoords a) := fun a =>
    isHomogDeg_mul (isHomogDeg_X _) (σ.map.homog _)
  have hΦ_bpf : ∀ v : NonzeroVec k n, Quot.mk (ProjRel k n) v ∈ X →
      (fun a => MvPolynomial.eval v.1 (ΦCoords a)) ≠ 0 := by
    intro v hvX h0
    have hv_ne : ∃ i, v.1 i ≠ 0 := by
      by_contra hall
      apply v.2
      funext i
      by_contra hne
      exact hall ⟨i, hne⟩
    have hσ_ne : ∃ j, MvPolynomial.eval v.1 (σ.map.coords j) ≠ 0 := by
      by_contra hall
      apply σ.map.basePointFree v hvX
      funext j
      by_contra hne
      exact hall ⟨j, hne⟩
    rcases hv_ne with ⟨i, hi⟩
    rcases hσ_ne with ⟨j, hj⟩
    have ha := congrFun h0 (eP (i, j))
    simp only [ΦCoords, Equiv.symm_apply_apply, map_mul, MvPolynomial.eval_X, Pi.zero_apply] at ha
    exact mul_ne_zero hi hj ha
  let Φ : HomogMap k n N (1 + d) X := ⟨ΦCoords, hΦ_hom, hΦ_bpf⟩
  -- Transpose linear involution T_swap on k^{N+1}
  let T_swap : LinearInvolution k N :=
    ⟨fun a b => if eP.symm a = (eP.symm b).swap then 1 else 0, fun a b => by
      have h1 : ∀ r : Fin (N + 1),
          (if eP.symm a = (eP.symm r).swap then (1 : k) else 0) *
          (if eP.symm r = (eP.symm b).swap then (1 : k) else 0) =
          if r = eP (eP.symm a).swap then
            if eP.symm (eP (eP.symm a).swap) = (eP.symm b).swap then 1 else 0
          else 0 := by
        intro r
        by_cases hr : r = eP (eP.symm a).swap
        · subst hr; simp
        · have hne : eP.symm a ≠ (eP.symm r).swap := by
            intro heq
            apply hr
            apply eP.symm.injective
            rw [Equiv.symm_apply_apply, heq, Prod.swap_swap]
          simp [hr, hne]
      simp_rw [h1]
      rw [Finset.sum_ite_eq' Finset.univ (eP (eP.symm a).swap)]
      simp only [Finset.mem_univ, ↓reduceIte, Equiv.symm_apply_apply]
      by_cases hab : a = b
      · subst hab; simp
      · have hne : (eP.symm a).swap ≠ (eP.symm b).swap := by
          intro h; apply hab; apply eP.symm.injective
          have := congrArg Prod.swap h; simpa using this
        simp [hab, hne]⟩
  have hT_swap_vec : ∀ (z : Fin (N + 1) → k) (a : Fin (N + 1)),
      (∑ b : Fin (N + 1), T_swap.mat a b * z b) = z (eP (eP.symm a).swap) := by
    intro z a
    have h1 : ∀ b : Fin (N + 1),
        T_swap.mat a b * z b = if b = eP (eP.symm a).swap then z b else 0 := by
      intro b
      dsimp only [T_swap]
      by_cases hb : b = eP (eP.symm a).swap
      · subst hb; simp
      · have hne : eP.symm a ≠ (eP.symm b).swap := by
          intro heq; apply hb; apply eP.symm.injective
          rw [Equiv.symm_apply_apply, heq, Prod.swap_swap]
        simp [hb, hne]
    simp_rw [h1]
    simp
  -- Image Y = Φ(X) ⊆ ℙ^N_k
  let Y : Set (ProjSpace k N) := { z | ∃ p ∈ X, Φ.MapsTo p z }
  -- Helper: Φ intertwines σ with T_swap
  have hΦ_intertwine : ∀ (v w : NonzeroVec k n) (hvX : Quot.mk (ProjRel k n) v ∈ X)
      (hwX : Quot.mk (ProjRel k n) w ∈ X),
      σ.map.MapsTo (Quot.mk (ProjRel k n) v) (Quot.mk (ProjRel k n) w) →
      ∃ c : k, c ≠ 0 ∧ ∀ a : Fin (N + 1),
        MvPolynomial.eval w.1 (ΦCoords a) =
          c * (∑ b : Fin (N + 1), T_swap.mat a b * MvPolynomial.eval v.1 (ΦCoords b)) := by
    intro v w hvX hwX hvw
    have hwv : σ.map.MapsTo (Quot.mk (ProjRel k n) w) (Quot.mk (ProjRel k n) v) :=
      σ.involutive _ hvX _ hvw
    have hw_eq := (homogMap_mapsTo_iff σ.map v.2 hvX (Quot.mk (ProjRel k n) w)).mp hvw
    have hv_eq := (homogMap_mapsTo_iff σ.map w.2 hwX (Quot.mk (ProjRel k n) v)).mp hwv
    rcases (projMk_eq_iff _ _).mp hw_eq with ⟨c₁, hc₁, hc₁_eq⟩
    rcases (projMk_eq_iff _ _).mp hv_eq with ⟨c₂, hc₂, hc₂_eq⟩
    refine ⟨c₁⁻¹ * c₂, mul_ne_zero (inv_ne_zero hc₁) hc₂, fun a => ?_⟩
    rw [hT_swap_vec]
    dsimp only [ΦCoords]
    simp only [Equiv.symm_apply_apply, Prod.fst_swap, Prod.snd_swap, map_mul, MvPolynomial.eval_X]
    have h1 : w.1 (eP.symm a).1 = c₁⁻¹ * MvPolynomial.eval v.1 (σ.map.coords (eP.symm a).1) := by
      rw [hc₁_eq, inv_mul_cancel_left₀ hc₁]
    have h2' : MvPolynomial.eval w.1 (σ.map.coords (eP.symm a).2) = c₂ * v.1 (eP.symm a).2 :=
      hc₂_eq (eP.symm a).2
    rw [h1, h2']
    ring
  -- Helper: Φ is injective on X
  have hΦ_inj : ∀ (v w : NonzeroVec k n) (hvX : Quot.mk (ProjRel k n) v ∈ X)
      (hwX : Quot.mk (ProjRel k n) w ∈ X),
      projMk (fun a => MvPolynomial.eval v.1 (ΦCoords a)) (hΦ_bpf v hvX) =
      projMk (fun a => MvPolynomial.eval w.1 (ΦCoords a)) (hΦ_bpf w hwX) →
      Quot.mk (ProjRel k n) v = Quot.mk (ProjRel k n) w := by
    intro v w hvX hwX heq
    rcases (projMk_eq_iff _ _).mp heq with ⟨c, hc, hceq⟩
    have hσv_ne : ∃ j, MvPolynomial.eval v.1 (σ.map.coords j) ≠ 0 := by
      by_contra hall
      apply σ.map.basePointFree v hvX
      funext j; by_contra h; exact hall ⟨j, h⟩
    rcases hσv_ne with ⟨j, hj⟩
    have hσw_ne : MvPolynomial.eval w.1 (σ.map.coords j) ≠ 0 := by
      intro h0
      apply v.2
      funext i
      have ha := hceq (eP (i, j))
      simp only [ΦCoords, Equiv.symm_apply_apply, map_mul, MvPolynomial.eval_X, h0, mul_zero] at ha
      exact (mul_eq_zero.mp ha).resolve_right hj
    rw [quot_mk_eq_iff_projRel]
    refine ⟨c * MvPolynomial.eval w.1 (σ.map.coords j) / MvPolynomial.eval v.1 (σ.map.coords j),
      div_ne_zero (mul_ne_zero hc hσw_ne) hj, fun i => ?_⟩
    apply mul_right_cancel₀ hj
    have ha := hceq (eP (i, j))
    simp only [ΦCoords, Equiv.symm_apply_apply, map_mul, MvPolynomial.eval_X] at ha
    calc v.1 i * MvPolynomial.eval v.1 (σ.map.coords j)
        = c * (w.1 i * MvPolynomial.eval w.1 (σ.map.coords j)) := ha
      _ = (c * MvPolynomial.eval w.1 (σ.map.coords j) / MvPolynomial.eval v.1 (σ.map.coords j) *
            MvPolynomial.eval v.1 (σ.map.coords j)) * w.1 i := by
          rw [div_mul_cancel₀ _ hj]; ring
      _ = c * MvPolynomial.eval w.1 (σ.map.coords j) / MvPolynomial.eval v.1 (σ.map.coords j) *
            w.1 i * MvPolynomial.eval v.1 (σ.map.coords j) := by ring
  -- Show Y = Φ(X) is T_swap-invariant
  have hY_inv : ∀ z : NonzeroVec k N, Quot.mk (ProjRel k N) z ∈ Y →
      ∀ hz' : (fun a => ∑ b : Fin (N + 1), T_swap.mat a b * z.1 b) ≠ 0,
        projMk (fun a => ∑ b : Fin (N + 1), T_swap.mat a b * z.1 b) hz' ∈ Y := by
    intro z hzY hz'
    rcases hzY with ⟨p, hpX, ⟨v, hvX, rfl, hvz⟩⟩
    let wv : Fin (n + 1) → k := fun j => MvPolynomial.eval v.1 (σ.map.coords j)
    have hw_ne : wv ≠ 0 := σ.map.basePointFree v hvX
    have hwX : projMk wv hw_ne ∈ X := σ.preserves v hvX
    have hvw : σ.map.MapsTo (Quot.mk (ProjRel k n) v) (projMk wv hw_ne) :=
      ⟨v, hvX, rfl, rfl⟩
    rcases hΦ_intertwine v ⟨wv, hw_ne⟩ hvX hwX hvw with ⟨c₁, hc₁, hc₁_eq⟩
    rcases (projMk_eq_iff _ _).mp hvz with ⟨c₂, hc₂, hc₂_eq⟩
    refine ⟨projMk wv hw_ne, hwX, ⟨wv, hw_ne⟩, hwX, rfl, ?_⟩
    rw [projMk_eq_iff]
    refine ⟨c₁ * c₂, mul_ne_zero hc₁ hc₂, fun a => ?_⟩
    rw [hc₁_eq a, hT_swap_vec, hT_swap_vec, hc₂_eq, mul_assoc]
  -- Show Y = Φ(X) is Zariski-closed in ℙ^N_k
  have hY_closed : IsProjClosed Y := by
    rcases hX_closed with ⟨FX, hFX_hom, hFX_eq⟩
    let Z : Fin (n + 1) → Fin (n + 1) → MvPolynomial (Fin (N + 1)) k :=
      fun i j => MvPolynomial.X (eP (i, j))
    let colSubst (j : Fin (n + 1)) : MvPolynomial (Fin (n + 1)) k →ₐ[k] MvPolynomial (Fin (N + 1)) k :=
      MvPolynomial.aeval (fun i => Z i j)
    let FY : Set (MvPolynomial (Fin (N + 1)) k) :=
      { P | (∃ i j r s, P = Z i j * Z r s - Z i s * Z r j) ∨
            (∃ f ∈ FX, ∃ j, P = colSubst j f) ∨
            (∃ r s a b, P = Z r a * colSubst s (σ.map.coords b) -
              Z r b * colSubst s (σ.map.coords a)) }
    refine ⟨FY, ?_, ?_⟩
    · intro P hP
      rcases hP with ⟨i, j, r, s, rfl⟩ | ⟨f, hfFX, j, rfl⟩ | ⟨r, s, a, b, rfl⟩
      · exact ⟨2, isHomogDeg_sub (isHomogDeg_mul (isHomogDeg_X _) (isHomogDeg_X _))
          (isHomogDeg_mul (isHomogDeg_X _) (isHomogDeg_X _))⟩
      · rcases hFX_hom f hfFX with ⟨df, hdf⟩
        refine ⟨df, ?_⟩
        have h := isHomogDeg_aeval (d₁ := df) (d₂ := 1) hdf (fun i => isHomogDeg_X (eP (i, j)))
        simpa only [mul_one] using h
      · refine ⟨1 + d, isHomogDeg_sub ?_ ?_⟩
        · have hb := isHomogDeg_aeval (d₁ := d) (d₂ := 1) (σ.map.homog b) (fun i => isHomogDeg_X (eP (i, s)))
          simpa only [mul_one] using isHomogDeg_mul (isHomogDeg_X (eP (r, a))) hb
        · have ha := isHomogDeg_aeval (d₁ := d) (d₂ := 1) (σ.map.homog a) (fun i => isHomogDeg_X (eP (i, s)))
          simpa only [mul_one] using isHomogDeg_mul (isHomogDeg_X (eP (r, b))) ha
    · intro z
      constructor
      · rintro ⟨p, hpX, ⟨v, hvX, rfl, rfl⟩⟩ P hP
        have hPhom : ∃ dp, IsHomogDeg dp P := by
          rcases hP with ⟨i, j, r, s, rfl⟩ | ⟨f, hfFX, j, rfl⟩ | ⟨r, s, a, b, rfl⟩
          · exact ⟨2, isHomogDeg_sub (isHomogDeg_mul (isHomogDeg_X _) (isHomogDeg_X _))
              (isHomogDeg_mul (isHomogDeg_X _) (isHomogDeg_X _))⟩
          · rcases hFX_hom f hfFX with ⟨df, hdf⟩
            exact ⟨df, by simpa only [mul_one] using
              isHomogDeg_aeval (d₁ := df) (d₂ := 1) hdf (fun i => isHomogDeg_X (eP (i, j)))⟩
          · have hb : IsHomogDeg d (colSubst s (σ.map.coords b)) := by
              simpa only [mul_one] using
                isHomogDeg_aeval (d₁ := d) (d₂ := 1) (σ.map.homog b) (fun i => isHomogDeg_X (eP (i, s)))
            have ha : IsHomogDeg d (colSubst s (σ.map.coords a)) := by
              simpa only [mul_one] using
                isHomogDeg_aeval (d₁ := d) (d₂ := 1) (σ.map.homog a) (fun i => isHomogDeg_X (eP (i, s)))
            exact ⟨1 + d, isHomogDeg_sub
              (isHomogDeg_mul (isHomogDeg_X (eP (r, a))) hb)
              (isHomogDeg_mul (isHomogDeg_X (eP (r, b))) ha)⟩
        rcases hPhom with ⟨dp, hdp⟩
        rw [vanishesAt_iff hdp]
        rcases hP with ⟨i, j, r, s, rfl⟩ | ⟨f, hfFX, j, rfl⟩ | ⟨r, s, a, b, rfl⟩
        · simp [Z, Φ, ΦCoords]; ring
        · rcases hFX_hom f hfFX with ⟨df, hdf⟩
          dsimp only [colSubst, Z]
          rw [eval_aeval_eq]
          have hcol : (fun i => MvPolynomial.eval (fun a => MvPolynomial.eval v.1 (ΦCoords a))
              (MvPolynomial.X (eP (i, j)))) =
              fun i => MvPolynomial.eval v.1 (σ.map.coords j) * v.1 i := by
            funext i; simp [ΦCoords]; ring
          change MvPolynomial.eval (fun i => MvPolynomial.eval (fun a => MvPolynomial.eval v.1 (ΦCoords a))
              (MvPolynomial.X (eP (i, j)))) f = 0
          rw [hcol, eval_smul_homog hdf, (hFX_eq _).mp hvX f hfFX v rfl, mul_zero]
        · dsimp only [colSubst, Z]
          simp only [map_sub, map_mul, MvPolynomial.eval_X, eval_aeval_eq]
          have hcol : (fun i => MvPolynomial.eval (fun u => MvPolynomial.eval v.1 (ΦCoords u))
              (MvPolynomial.X (eP (i, s)))) =
              fun i => MvPolynomial.eval v.1 (σ.map.coords s) * v.1 i := by
            funext i; simp [ΦCoords]; ring
          simp only [Φ, ΦCoords, Equiv.symm_apply_apply, map_mul, MvPolynomial.eval_X]
          have hcol' : (fun i => v.1 i * MvPolynomial.eval v.1 (σ.map.coords s)) =
              fun i => MvPolynomial.eval v.1 (σ.map.coords s) * v.1 i := by
            funext i; ring
          rw [hcol', eval_smul_homog (σ.map.homog b), eval_smul_homog (σ.map.homog a)]
          ring
      · intro hvan
        induction z using Quot.ind with
        | _ zv =>
          have hne_pair : ∃ r s, zv.1 (eP (r, s)) ≠ 0 := by
            by_contra hall
            apply zv.2
            funext a
            by_contra hne
            have : zv.1 (eP (eP.symm a)) ≠ 0 := by simpa using hne
            exact hall ⟨(eP.symm a).1, (eP.symm a).2, this⟩
          rcases hne_pair with ⟨r₀, s₀, hrs₀⟩
          let x : Fin (n + 1) → k := fun i => zv.1 (eP (i, s₀))
          let y : Fin (n + 1) → k := fun j => zv.1 (eP (r₀, j))
          have hx_ne : x ≠ 0 := fun h0 => hrs₀ (congrFun h0 r₀)
          have hsegre : ∀ i j, zv.1 (eP (i, j)) * zv.1 (eP (r₀, s₀)) = x i * y j := by
            intro i j
            have h := hvan (Z i j * Z r₀ s₀ - Z i s₀ * Z r₀ j) (Or.inl ⟨i, j, r₀, s₀, rfl⟩) zv rfl
            exact sub_eq_zero.mp (by simpa [Z, x, y] using h)
          have hxX : projMk x hx_ne ∈ X := by
            rw [hFX_eq]
            intro f hfFX
            rcases hFX_hom f hfFX with ⟨df, hdf⟩
            rw [vanishesAt_iff hdf]
            have h := hvan (colSubst s₀ f) (Or.inr (Or.inl ⟨f, hfFX, s₀, rfl⟩)) zv rfl
            dsimp only [colSubst, Z] at h
            rw [eval_aeval_eq] at h
            simpa [x] using h
          -- Show y is proportional to σ.map(x)
          have hσx_ne : ∃ b₀, MvPolynomial.eval x (σ.map.coords b₀) ≠ 0 := by
            by_contra hall
            apply σ.map.basePointFree ⟨x, hx_ne⟩ hxX
            funext b; by_contra h; exact hall ⟨b, h⟩
          rcases hσx_ne with ⟨b₀, hb₀⟩
          have hgraph : ∀ a b, y a * MvPolynomial.eval x (σ.map.coords b) =
              y b * MvPolynomial.eval x (σ.map.coords a) := by
            intro a b
            have h := hvan (Z r₀ a * colSubst s₀ (σ.map.coords b) -
              Z r₀ b * colSubst s₀ (σ.map.coords a)) (Or.inr (Or.inr ⟨r₀, s₀, a, b, rfl⟩)) zv rfl
            dsimp only [colSubst, Z] at h
            simp only [map_sub, map_mul, MvPolynomial.eval_X, eval_aeval_eq] at h
            exact sub_eq_zero.mp (by simpa [x, y] using h)
          have hyb₀_ne : y b₀ ≠ 0 := by
            intro h0
            have h := hgraph s₀ b₀
            rw [h0, zero_mul] at h
            exact mul_ne_zero hrs₀ hb₀ h
          let c0 : k := MvPolynomial.eval x (σ.map.coords b₀) / y b₀
          have hc0_ne : c0 ≠ 0 := div_ne_zero hb₀ hyb₀_ne
          have hy_eq : ∀ j, MvPolynomial.eval x (σ.map.coords j) = c0 * y j := by
            intro j
            apply mul_left_cancel₀ hyb₀_ne
            dsimp only [c0]
            have h := hgraph b₀ j
            calc y b₀ * MvPolynomial.eval x (σ.map.coords j)
                = y j * MvPolynomial.eval x (σ.map.coords b₀) := h
              _ = (y b₀ * (MvPolynomial.eval x (σ.map.coords b₀) / y b₀)) * y j := by
                  rw [mul_div_cancel₀ _ hyb₀_ne]; ring
              _ = y b₀ * (MvPolynomial.eval x (σ.map.coords b₀) / y b₀ * y j) := by ring
          refine ⟨projMk x hx_ne, hxX, ⟨x, hx_ne⟩, hxX, rfl, ?_⟩
          apply Quot.sound
          refine ⟨c0 * zv.1 (eP (r₀, s₀)), mul_ne_zero hc0_ne hrs₀, fun a => ?_⟩
          have ha_eq : zv.1 a = zv.1 (eP (eP.symm a)) := by simp
          rw [ha_eq]
          dsimp only [Φ, ΦCoords]
          simp only [map_mul, MvPolynomial.eval_X, hy_eq]
          have hseg := hsegre (eP.symm a).1 (eP.symm a).2
          calc x (eP.symm a).1 * (c0 * y (eP.symm a).2)
              = c0 * (x (eP.symm a).1 * y (eP.symm a).2) := by ring
            _ = c0 * (zv.1 (eP (eP.symm a)) * zv.1 (eP (r₀, s₀))) := by rw [← hseg]
            _ = c0 * zv.1 (eP (r₀, s₀)) * zv.1 (eP (eP.symm a)) := by ring
  -- Now apply linear_involution_projective_quotient to (T_swap, Y)!
  rcases linear_involution_projective_quotient h2 hsqrt N T_swap Y hY_closed hY_inv with
    ⟨π, hπ_inv, hπ_sep, hπ_closed⟩
  let M : ℕ := 2 * ((N + 1) * (N + 1)) - 1
  -- Compose q = π ∘ Φ : HomogMap k n M ((1 + d) * 2) X
  let qCoords : Fin (M + 1) → MvPolynomial (Fin (n + 1)) k :=
    fun l => MvPolynomial.aeval ΦCoords (π.coords l)
  have hq_hom : ∀ l : Fin (M + 1), IsHomogDeg (2 * (1 + d)) (qCoords l) := fun l =>
    isHomogDeg_aeval (d₁ := 2) (d₂ := 1 + d) (π.homog l) hΦ_hom
  have hq_eval : ∀ (v : Fin (n + 1) → k) (l : Fin (M + 1)),
      MvPolynomial.eval v (qCoords l) =
        MvPolynomial.eval (fun a => MvPolynomial.eval v (ΦCoords a)) (π.coords l) := fun v l =>
    eval_aeval_eq v ΦCoords (π.coords l)
  have hq_bpf : ∀ v : NonzeroVec k n, Quot.mk (ProjRel k n) v ∈ X →
      (fun l => MvPolynomial.eval v.1 (qCoords l)) ≠ 0 := by
    intro v hvX
    have hfun : (fun l => MvPolynomial.eval v.1 (qCoords l)) =
        fun l => MvPolynomial.eval (fun a => MvPolynomial.eval v.1 (ΦCoords a)) (π.coords l) :=
      funext (hq_eval v.1)
    rw [hfun]
    exact π.basePointFree ⟨_, hΦ_bpf v hvX⟩ trivial
  let q : HomogMap k n M (2 * (1 + d)) X := ⟨qCoords, hq_hom, hq_bpf⟩
  refine ⟨M, 2 * (1 + d), q, by omega, ?_, ?_, ?_⟩
  -- 1. σ-invariance of q
  · intro p hpX p' q₁ q₂ hpp' hq₁ hq₂
    rcases hq₁ with ⟨v, hvX, rfl, rfl⟩
    rcases hq₂ with ⟨w, hwX, rfl, rfl⟩
    rcases hΦ_intertwine v w hvX hwX hpp' with ⟨c, hc, hceq⟩
    have hq_eq : projMk (fun l => MvPolynomial.eval w.1 (qCoords l)) (hq_bpf w hwX) =
        projMk (fun l => MvPolynomial.eval v.1 (qCoords l)) (hq_bpf v hvX) := by
      have hTv_ne : (fun a => ∑ b : Fin (N + 1), T_swap.mat a b * MvPolynomial.eval v.1 (ΦCoords b)) ≠ 0 := by
        intro h0
        apply hΦ_bpf w hwX
        funext a; rw [hceq a, congrFun h0 a]; simp
      have h1 : projMk (fun l => MvPolynomial.eval w.1 (qCoords l)) (hq_bpf w hwX) =
          projMk (fun l => MvPolynomial.eval
              (fun a => ∑ b : Fin (N + 1), T_swap.mat a b * MvPolynomial.eval v.1 (ΦCoords b))
              (π.coords l)) (π.basePointFree ⟨_, hTv_ne⟩ trivial) := by
        rw [projMk_eq_iff]
        refine ⟨c ^ 2, pow_ne_zero 2 hc, fun l => ?_⟩
        rw [hq_eval, show (fun a => MvPolynomial.eval w.1 (ΦCoords a)) =
          (fun a => c * (∑ b : Fin (N + 1), T_swap.mat a b * MvPolynomial.eval v.1 (ΦCoords b)))
          from funext hceq, eval_smul_homog (π.homog l)]
      have h2' := hπ_inv ⟨_, hΦ_bpf v hvX⟩ hTv_ne
      have h3 : projMk (fun l => MvPolynomial.eval (fun a => MvPolynomial.eval v.1 (ΦCoords a))
            (π.coords l)) (π.basePointFree ⟨_, hΦ_bpf v hvX⟩ trivial) =
          projMk (fun l => MvPolynomial.eval v.1 (qCoords l)) (hq_bpf v hvX) := by
        rw [projMk_eq_iff]
        exact ⟨1, one_ne_zero, fun l => by rw [one_mul, hq_eval]⟩
      exact h1.trans (h2'.trans h3)
    exact hq_eq.symm
  -- 2. Orbit separation of q
  · intro p₁ hp₁ p₂ hp₂ r hr₁ hr₂
    rcases hr₁ with ⟨v, hvX, rfl, rfl⟩
    rcases hr₂ with ⟨w, hwX, rfl, hrw⟩
    have hπeq : projMk (fun l => MvPolynomial.eval (fun a => MvPolynomial.eval v.1 (ΦCoords a)) (π.coords l))
          (π.basePointFree ⟨_, hΦ_bpf v hvX⟩ trivial) =
        projMk (fun l => MvPolynomial.eval (fun a => MvPolynomial.eval w.1 (ΦCoords a)) (π.coords l))
          (π.basePointFree ⟨_, hΦ_bpf w hwX⟩ trivial) := by
      have h1 : projMk (fun l => MvPolynomial.eval (fun a => MvPolynomial.eval v.1 (ΦCoords a)) (π.coords l))
            (π.basePointFree ⟨_, hΦ_bpf v hvX⟩ trivial) =
          projMk (fun l => MvPolynomial.eval v.1 (qCoords l)) (hq_bpf v hvX) := by
        rw [projMk_eq_iff]; exact ⟨1, one_ne_zero, fun l => by rw [one_mul, hq_eval]⟩
      have h2' : projMk (fun l => MvPolynomial.eval (fun a => MvPolynomial.eval w.1 (ΦCoords a)) (π.coords l))
            (π.basePointFree ⟨_, hΦ_bpf w hwX⟩ trivial) =
          projMk (fun l => MvPolynomial.eval w.1 (qCoords l)) (hq_bpf w hwX) := by
        rw [projMk_eq_iff]; exact ⟨1, one_ne_zero, fun l => by rw [one_mul, hq_eval]⟩
      exact h1.trans (hrw.symm.trans h2'.symm)
    rcases hπ_sep ⟨_, hΦ_bpf v hvX⟩ ⟨_, hΦ_bpf w hwX⟩ hπeq with hsame | ⟨c, hc, hswap⟩
    · left
      exact hΦ_inj v w hvX hwX hsame
    · right
      -- Φ(v) = c * T_swap(Φ(w)) = c' * Φ(σ(w)) ⇒ v = σ(w) ⇒ σ(v) = w!
      let w'v : Fin (n + 1) → k := fun j => MvPolynomial.eval w.1 (σ.map.coords j)
      have hw'_ne : w'v ≠ 0 := σ.map.basePointFree w hwX
      have hw'X : projMk w'v hw'_ne ∈ X := σ.preserves w hwX
      have hww' : σ.map.MapsTo (Quot.mk (ProjRel k n) w) (projMk w'v hw'_ne) :=
        ⟨w, hwX, rfl, rfl⟩
      rcases hΦ_intertwine w ⟨w'v, hw'_ne⟩ hwX hw'X hww' with ⟨c₁, hc₁, hc₁_eq⟩
      have hv_eq_w' : Quot.mk (ProjRel k n) v = projMk w'v hw'_ne := by
        apply hΦ_inj v ⟨w'v, hw'_ne⟩ hvX hw'X
        rw [projMk_eq_iff]
        refine ⟨c * c₁⁻¹, mul_ne_zero hc (inv_ne_zero hc₁), fun a => ?_⟩
        have hs := hswap a
        dsimp only at hs
        rw [hs, hc₁_eq a, mul_assoc c c₁⁻¹, inv_mul_cancel_left₀ hc₁]
      rw [hv_eq_w']
      exact σ.involutive _ hwX _ hww'
  -- 3. Zariski-closedness of q(X) = π(Y)
  · have hset_eq : { r : ProjSpace k M | ∃ p ∈ X, q.MapsTo p r } =
        { r : ProjSpace k M | ∃ z ∈ Y, π.MapsTo z r } := by
      ext r
      constructor
      · rintro ⟨p, hpX, ⟨v, hvX, rfl, rfl⟩⟩
        refine ⟨projMk (fun a => MvPolynomial.eval v.1 (ΦCoords a)) (hΦ_bpf v hvX),
          ⟨Quot.mk (ProjRel k n) v, hvX, v, hvX, rfl, rfl⟩,
          ⟨_, hΦ_bpf v hvX⟩, trivial, rfl, ?_⟩
        rw [projMk_eq_iff]
        exact ⟨1, one_ne_zero, fun l => by rw [one_mul, hq_eval]⟩
      · rintro ⟨z, ⟨p, hpX, ⟨v, hvX, rfl, rfl⟩⟩, hzr⟩
        have hzr' := (homogMap_mapsTo_iff π (hΦ_bpf v hvX) trivial r).mp hzr
        refine ⟨Quot.mk (ProjRel k n) v, hvX, v, hvX, rfl, ?_⟩
        rw [← hzr', projMk_eq_iff]
        exact ⟨1, one_ne_zero, fun l => by rw [one_mul, hq_eval]⟩
    rw [hset_eq]
    exact hπ_closed

end ProjectiveQuotient

/-! ### Section 4: Smooth and Singular Projective Surface Quotients (Part 3a & 3b) -/

section SurfaceExamples

variable {k : Type} [Field k]

private lemma partialDeriv_X_mul_X {n : ℕ} (i a b : Fin (n + 1)) (hab : a ≠ b) :
    partialDeriv i (MvPolynomial.X a * MvPolynomial.X b : MvPolynomial (Fin (n + 1)) k) =
      (if i = a then MvPolynomial.X b else 0) + (if i = b then MvPolynomial.X a else 0) := by
  classical
  have hmon : (MvPolynomial.X a * MvPolynomial.X b : MvPolynomial (Fin (n + 1)) k) =
      MvPolynomial.monomial (Finsupp.single a 1 + Finsupp.single b 1) 1 := by
    rw [MvPolynomial.X, MvPolynomial.X, MvPolynomial.monomial_mul, one_mul]
  dsimp only [partialDeriv]
  rw [hmon, MvPolynomial.support_monomial, if_neg one_ne_zero, Finset.sum_singleton,
    MvPolynomial.coeff_monomial, if_pos rfl, mul_one]
  by_cases hia : i = a
  · subst hia
    have hval : (Finsupp.single i 1 + Finsupp.single b 1 : Fin (n + 1) →₀ ℕ) i = 1 := by
      simp [Ne.symm hab]
    rw [hval, if_neg one_ne_zero, if_pos rfl, if_neg hab, add_zero, Nat.cast_one]
    have hsub : (Finsupp.single i 1 + Finsupp.single b 1 : Fin (n + 1) →₀ ℕ) - Finsupp.single i 1 =
        Finsupp.single b 1 := by
      ext u; by_cases hu : u = i <;> simp [Finsupp.single_apply, hu]
    rw [hsub]; rfl
  · by_cases hib : i = b
    · subst hib
      have hval : (Finsupp.single a 1 + Finsupp.single i 1 : Fin (n + 1) →₀ ℕ) i = 1 := by
        simp [hab]
      rw [hval, if_neg one_ne_zero, if_neg hia, if_pos rfl, zero_add, Nat.cast_one]
      have hsub : (Finsupp.single a 1 + Finsupp.single i 1 : Fin (n + 1) →₀ ℕ) - Finsupp.single i 1 =
          Finsupp.single a 1 := by
        ext u; by_cases hu : u = i <;> simp [Finsupp.single_apply, hu]
      rw [hsub]; rfl
    · have hval : (Finsupp.single a 1 + Finsupp.single b 1 : Fin (n + 1) →₀ ℕ) i = 0 := by
        simp [Ne.symm hia, Ne.symm hib]
      rw [hval, if_pos rfl, if_neg hia, if_neg hib, add_zero]

private lemma partialDeriv_sub_disjoint {n : ℕ} (i : Fin (n + 1))
    (f g : MvPolynomial (Fin (n + 1)) k) (hdisj : Disjoint f.support g.support) :
    partialDeriv i (f - g) = partialDeriv i f - partialDeriv i g := by
  have hsupp : (f - g).support = f.support ∪ g.support := by
    ext m
    simp only [MvPolynomial.mem_support_iff, Finset.mem_union, MvPolynomial.coeff_sub]
    constructor
    · intro hne
      by_contra hboth
      have hf0 : MvPolynomial.coeff m f = 0 := by
        by_contra h; exact hboth (Or.inl h)
      have hg0 : MvPolynomial.coeff m g = 0 := by
        by_contra h; exact hboth (Or.inr h)
      rw [hf0, hg0, sub_self] at hne
      exact hne rfl
    · rintro (hf | hg)
      · have hg0 : MvPolynomial.coeff m g = 0 := by
          have hnot := Finset.disjoint_left.mp hdisj (MvPolynomial.mem_support_iff.mpr hf)
          exact Finsupp.notMem_support_iff.mp hnot
        rw [hg0, sub_zero]; exact hf
      · have hf0 : MvPolynomial.coeff m f = 0 := by
          have hnot := Finset.disjoint_right.mp hdisj (MvPolynomial.mem_support_iff.mpr hg)
          exact Finsupp.notMem_support_iff.mp hnot
        rw [hf0, zero_sub]; exact neg_ne_zero.mpr hg
  dsimp only [partialDeriv]
  rw [hsupp, Finset.sum_union hdisj]
  conv_rhs => rw [sub_eq_add_neg, ← Finset.sum_neg_distrib]
  congr 1
  · apply Finset.sum_congr rfl
    intro m hm
    have hg0 : MvPolynomial.coeff m g = 0 :=
      Finsupp.notMem_support_iff.mp (Finset.disjoint_left.mp hdisj hm)
    simp [MvPolynomial.coeff_sub, hg0]
  · apply Finset.sum_congr rfl
    intro m hm
    have hf0 : MvPolynomial.coeff m f = 0 :=
      Finsupp.notMem_support_iff.mp (Finset.disjoint_right.mp hdisj hm)
    split_ifs
    · simp
    · simp [MvPolynomial.coeff_sub, hf0]

private lemma surface_example_smooth (h2 : (2 : k) ≠ 0) (hsqrt : ∀ a : k, ∃ r : k, r ^ 2 = a) :
    let F_quad : MvPolynomial (Fin 4) k :=
      MvPolynomial.X 0 * MvPolynomial.X 3 - MvPolynomial.X 1 * MvPolynomial.X 2
    let X_quad : Set (ProjSpace k 3) := { p | VanishesAt F_quad p }
    IsSmoothHypersurface F_quad ∧ IsProjClosed X_quad ∧
    ∃ (σ : ProjInvolution k 3 1 X_quad) (q : HomogMap k 3 2 1 X_quad),
      (∀ p ∈ X_quad, ∀ p' q₁ q₂,
        σ.map.MapsTo p p' → q.MapsTo p q₁ → q.MapsTo p' q₂ → q₁ = q₂) ∧
      (∀ p₁ ∈ X_quad, ∀ p₂ ∈ X_quad, ∀ r,
        q.MapsTo p₁ r → q.MapsTo p₂ r → p₁ = p₂ ∨ σ.map.MapsTo p₁ p₂) ∧
      (∀ r : ProjSpace k 2, ∃ p ∈ X_quad, q.MapsTo p r) := by
  intro F_quad X_quad
  have hF_hom : IsHomogDeg 2 F_quad :=
    isHomogDeg_sub (isHomogDeg_mul (isHomogDeg_X 0) (isHomogDeg_X 3))
      (isHomogDeg_mul (isHomogDeg_X 1) (isHomogDeg_X 2))
  have hdisj : Disjoint
      (MvPolynomial.X (0 : Fin 4) * MvPolynomial.X 3 : MvPolynomial (Fin 4) k).support
      (MvPolynomial.X (1 : Fin 4) * MvPolynomial.X 2 : MvPolynomial (Fin 4) k).support := by
    classical
    rw [MvPolynomial.X, MvPolynomial.X, MvPolynomial.X, MvPolynomial.X,
      MvPolynomial.monomial_mul, MvPolynomial.monomial_mul, one_mul,
      MvPolynomial.support_monomial, MvPolynomial.support_monomial,
      if_neg one_ne_zero, if_neg one_ne_zero, Finset.disjoint_singleton]
    intro heq
    have := congrArg (fun f : Fin 4 →₀ ℕ => f 0) heq
    simp at this
  have hpd : ∀ i : Fin 4, partialDeriv i F_quad =
      ((if i = 0 then MvPolynomial.X 3 else 0) + (if i = 3 then MvPolynomial.X 0 else 0)) -
      ((if i = 1 then MvPolynomial.X 2 else 0) + (if i = 2 then MvPolynomial.X 1 else 0)) := by
    intro i
    dsimp only [F_quad]
    rw [partialDeriv_sub_disjoint i _ _ hdisj,
      partialDeriv_X_mul_X i 0 3 (by decide),
      partialDeriv_X_mul_X i 1 2 (by decide)]
  refine ⟨?_, ?_, ?_⟩
  -- Smoothness of Q_sm
  · intro v _
    by_contra hall
    apply v.2
    funext i
    have h0 : MvPolynomial.eval v.1 (partialDeriv 3 F_quad) = 0 := by
      by_contra h; exact hall ⟨3, h⟩
    have h1 : MvPolynomial.eval v.1 (partialDeriv 2 F_quad) = 0 := by
      by_contra h; exact hall ⟨2, h⟩
    have h2' : MvPolynomial.eval v.1 (partialDeriv 1 F_quad) = 0 := by
      by_contra h; exact hall ⟨1, h⟩
    have h3 : MvPolynomial.eval v.1 (partialDeriv 0 F_quad) = 0 := by
      by_contra h; exact hall ⟨0, h⟩
    rw [hpd] at h0 h1 h2' h3
    fin_cases i
    · simpa using h0
    · simpa using h1
    · simpa using h2'
    · simpa using h3
  -- X_quad is Zariski-closed
  · exact ⟨{F_quad}, fun f hf => ⟨2, (Set.mem_singleton_iff.mp hf) ▸ hF_hom⟩,
      fun p => by simp [X_quad]⟩
  -- Involution σ (swap z₁, z₂) and quotient map q ([z₀ : z₁ + z₂ : z₃])
  · let σMap : HomogMap k 3 3 1 X_quad :=
      ⟨vec4 (MvPolynomial.X 0) (MvPolynomial.X 2) (MvPolynomial.X 1) (MvPolynomial.X 3),
       fun j => by fin_cases j <;> exact isHomogDeg_X _,
       fun v _ h0 => by
        apply v.2; funext i; fin_cases i
        · simpa using congrFun h0 0
        · simpa using congrFun h0 2
        · simpa using congrFun h0 1
        · simpa using congrFun h0 3⟩
    let σ : ProjInvolution k 3 1 X_quad :=
      ⟨le_refl 1, σMap, fun v hvX => by
        have hv0 : v.1 0 * v.1 3 - v.1 1 * v.1 2 = 0 := by
          simpa [F_quad] using hvX v rfl
        show VanishesAt F_quad _
        rw [vanishesAt_iff hF_hom]
        simp only [F_quad, σMap, map_sub, map_mul, MvPolynomial.eval_X,
          vec4_0, vec4_1, vec4_2, vec4_3]
        calc v.1 0 * v.1 3 - v.1 2 * v.1 1 = v.1 0 * v.1 3 - v.1 1 * v.1 2 := by ring
          _ = 0 := hv0
      , fun p hpX q' hpq => by
        rcases hpq with ⟨v, hvX, rfl, rfl⟩
        have hσX : projMk (fun j => MvPolynomial.eval v.1 (σMap.coords j))
            (σMap.basePointFree v hvX) ∈ X_quad := by
          have hv0 : v.1 0 * v.1 3 - v.1 1 * v.1 2 = 0 := by
            simpa [F_quad] using hvX v rfl
          show VanishesAt F_quad _
          rw [vanishesAt_iff hF_hom]
          simp only [F_quad, σMap, map_sub, map_mul, MvPolynomial.eval_X,
            vec4_0, vec4_1, vec4_2, vec4_3]
          calc v.1 0 * v.1 3 - v.1 2 * v.1 1 = v.1 0 * v.1 3 - v.1 1 * v.1 2 := by ring
            _ = 0 := hv0
        refine ⟨⟨_, σMap.basePointFree v hvX⟩, hσX, rfl, ?_⟩
        apply Quot.sound
        refine ⟨1, one_ne_zero, fun j => ?_⟩
        rw [one_mul]; fin_cases j <;> simp [σMap]⟩
    let q : HomogMap k 3 2 1 X_quad :=
      ⟨vec3 (MvPolynomial.X 0) (MvPolynomial.X 1 + MvPolynomial.X 2) (MvPolynomial.X 3),
       fun j => by
        fin_cases j
        · exact isHomogDeg_X 0
        · exact isHomogDeg_add (isHomogDeg_X 1) (isHomogDeg_X 2)
        · exact isHomogDeg_X 3
      , fun v hvX h0 => by
        have hv0 : v.1 0 * v.1 3 - v.1 1 * v.1 2 = 0 := by
          simpa [F_quad] using hvX v rfl
        have h00 : v.1 0 = 0 := by simpa using congrFun h0 0
        have h01 : v.1 1 + v.1 2 = 0 := by simpa using congrFun h0 1
        have h02 : v.1 3 = 0 := by simpa using congrFun h0 2
        have hv2 : v.1 2 = -v.1 1 := eq_neg_of_add_eq_zero_right h01
        rw [h00, h02, hv2] at hv0
        have hv1 : v.1 1 = 0 := by
          have hsq : v.1 1 * v.1 1 = 0 := by
            have : -(v.1 1 * -v.1 1) = 0 := by simpa using hv0
            simpa using this
          exact mul_self_eq_zero.mp hsq
        rw [hv1, neg_zero] at hv2
        apply v.2
        funext i; fin_cases i <;> assumption⟩
    refine ⟨σ, q, ?_, ?_, ?_⟩
    -- σ-invariance
    · intro p _ p' q₁ q₂ hpp' hq₁ hq₂
      rcases hpp' with ⟨v, hvX, rfl, rfl⟩
      have hq₁' := (homogMap_mapsTo_iff q v.2 hvX q₁).mp hq₁
      have hσX := σ.preserves v hvX
      have hq₂' := (homogMap_mapsTo_iff q (σMap.basePointFree v hvX) hσX q₂).mp hq₂
      rw [← hq₁', ← hq₂', projMk_eq_iff]
      refine ⟨1, one_ne_zero, fun j => ?_⟩
      rw [one_mul]; fin_cases j <;> simp [q, σMap, add_comm]
    -- Orbit separation
    · intro p₁ _ p₂ _ r hr₁ hr₂
      rcases hr₁ with ⟨v, hvX, rfl, rfl⟩
      rcases hr₂ with ⟨w, hwX, rfl, hrw⟩
      rcases (projMk_eq_iff _ _).mp hrw with ⟨c, hc, hceq⟩
      have hv0 : v.1 0 * v.1 3 = v.1 1 * v.1 2 := sub_eq_zero.mp (by simpa [F_quad] using hvX v rfl)
      have hw0 : w.1 0 * w.1 3 = w.1 1 * w.1 2 := sub_eq_zero.mp (by simpa [F_quad] using hwX w rfl)
      have hc0 : w.1 0 = c * v.1 0 := by simpa [q] using hceq 0
      have hc12 : w.1 1 + w.1 2 = c * (v.1 1 + v.1 2) := by simpa [q] using hceq 1
      have hc3 : w.1 3 = c * v.1 3 := by simpa [q] using hceq 2
      have hfac : (w.1 1 - c * v.1 1) * (w.1 1 - c * v.1 2) = 0 := by
        calc (w.1 1 - c * v.1 1) * (w.1 1 - c * v.1 2)
            = w.1 1 ^ 2 - w.1 1 * (c * (v.1 1 + v.1 2)) + c ^ 2 * (v.1 1 * v.1 2) := by ring
          _ = w.1 1 ^ 2 - w.1 1 * (w.1 1 + w.1 2) + c ^ 2 * (v.1 0 * v.1 3) := by rw [← hc12, ← hv0]
          _ = -w.1 1 * w.1 2 + (c * v.1 0) * (c * v.1 3) := by ring
          _ = -w.1 1 * w.1 2 + w.1 0 * w.1 3 := by rw [← hc0, ← hc3]
          _ = 0 := by rw [hw0]; ring
      rcases mul_eq_zero.mp hfac with h1 | h2'
      · left
        have hw1 : w.1 1 = c * v.1 1 := sub_eq_zero.mp h1
        have hw2 : w.1 2 = c * v.1 2 := by
          have : w.1 2 - c * v.1 2 = (w.1 1 + w.1 2 - c * (v.1 1 + v.1 2)) - (w.1 1 - c * v.1 1) := by ring
          rw [sub_eq_zero.mpr hc12, sub_eq_zero.mpr hw1, sub_self] at this
          exact sub_eq_zero.mp this
        apply Quot.sound
        refine ⟨c⁻¹, inv_ne_zero hc, fun i => ?_⟩
        fin_cases i
        · dsimp; rw [hc0, inv_mul_cancel_left₀ hc]
        · dsimp; rw [hw1, inv_mul_cancel_left₀ hc]
        · dsimp; rw [hw2, inv_mul_cancel_left₀ hc]
        · dsimp; rw [hc3, inv_mul_cancel_left₀ hc]
      · right
        have hw1 : w.1 1 = c * v.1 2 := sub_eq_zero.mp h2'
        have hw2 : w.1 2 = c * v.1 1 := by
          have : w.1 2 - c * v.1 1 = (w.1 1 + w.1 2 - c * (v.1 1 + v.1 2)) - (w.1 1 - c * v.1 2) := by ring
          rw [sub_eq_zero.mpr hc12, sub_eq_zero.mpr hw1, sub_self] at this
          exact sub_eq_zero.mp this
        refine ⟨v, hvX, rfl, ?_⟩
        apply Quot.sound
        refine ⟨c⁻¹, inv_ne_zero hc, fun i => ?_⟩
        fin_cases i
        · simp [σ, σMap, hc0, inv_mul_cancel_left₀ hc]
        · simp [σ, σMap, hw1, inv_mul_cancel_left₀ hc]
        · simp [σ, σMap, hw2, inv_mul_cancel_left₀ hc]
        · simp [σ, σMap, hc3, inv_mul_cancel_left₀ hc]
    -- Surjectivity onto ℙ^2_k
    · intro r
      induction r using Quot.ind with
      | _ rv =>
        rcases hsqrt (rv.1 1 ^ 2 - 4 * rv.1 0 * rv.1 2) with ⟨δ, hδ⟩
        let z1 : k := (rv.1 1 + δ) / 2
        let z2 : k := (rv.1 1 - δ) / 2
        let v : Fin 4 → k := vec4 (rv.1 0) z1 z2 (rv.1 2)
        have hz_sum : z1 + z2 = rv.1 1 := by
          dsimp only [z1, z2]
          rw [← add_div]
          have h1 : (rv.1 1 + δ + (rv.1 1 - δ)) = 2 * rv.1 1 := by ring
          rw [h1, mul_div_cancel_left₀ _ h2]
        have hz_prod : z1 * z2 = rv.1 0 * rv.1 2 := by
          dsimp only [z1, z2]
          have h4 : (4 : k) ≠ 0 := by
            have : (4 : k) = 2 * 2 := by ring
            rw [this]; exact mul_ne_zero h2 h2
          apply mul_right_cancel₀ h4
          have h1 : (rv.1 1 + δ) / 2 * ((rv.1 1 - δ) / 2) * 4 =
              (((rv.1 1 + δ) / 2) * 2) * (((rv.1 1 - δ) / 2) * 2) := by ring
          rw [h1, div_mul_cancel₀ _ h2, div_mul_cancel₀ _ h2]
          calc (rv.1 1 + δ) * (rv.1 1 - δ) = rv.1 1 ^ 2 - δ ^ 2 := by ring
            _ = rv.1 1 ^ 2 - (rv.1 1 ^ 2 - 4 * rv.1 0 * rv.1 2) := by rw [hδ]
            _ = rv.1 0 * rv.1 2 * 4 := by ring
        have hv_ne : v ≠ 0 := by
          intro h0
          apply rv.2
          funext i; fin_cases i
          · exact congrFun h0 0
          · dsimp
            have h1 : z1 = 0 := by simpa [v] using congrFun h0 1
            have h2' : z2 = 0 := by simpa [v] using congrFun h0 2
            rw [← hz_sum, h1, h2', add_zero]
          · exact congrFun h0 3
        have hvX : projMk v hv_ne ∈ X_quad := by
          show VanishesAt F_quad _
          rw [vanishesAt_iff hF_hom]
          simp [F_quad, v, hz_prod]
        refine ⟨projMk v hv_ne, hvX, ⟨v, hv_ne⟩, hvX, rfl, ?_⟩
        apply Quot.sound
        refine ⟨1, one_ne_zero, fun i => ?_⟩
        rw [one_mul]; fin_cases i <;> simp [q, v, hz_sum]

private lemma surface_example_singular (hsqrt : ∀ a : k, ∃ r : k, r ^ 2 = a) :
    let F_cone : MvPolynomial (Fin 4) k :=
      MvPolynomial.X 0 * MvPolynomial.X 2 - MvPolynomial.X 1 ^ 2
    let X_cone : Set (ProjSpace k 3) := { p | VanishesAt F_cone p }
    ¬ IsSmoothHypersurface F_cone ∧ IsProjClosed X_cone ∧
    ∃ (σ : ProjInvolution k 2 1 Set.univ) (q : HomogMap k 2 3 2 Set.univ),
      (∀ p ∈ (Set.univ : Set (ProjSpace k 2)), ∀ p' q₁ q₂,
        σ.map.MapsTo p p' → q.MapsTo p q₁ → q.MapsTo p' q₂ → q₁ = q₂) ∧
      (∀ p₁ ∈ (Set.univ : Set (ProjSpace k 2)), ∀ p₂ ∈ (Set.univ : Set (ProjSpace k 2)), ∀ r,
        q.MapsTo p₁ r → q.MapsTo p₂ r → p₁ = p₂ ∨ σ.map.MapsTo p₁ p₂) ∧
      ∀ r : ProjSpace k 3, r ∈ X_cone ↔ ∃ p ∈ (Set.univ : Set (ProjSpace k 2)), q.MapsTo p r := by
  intro F_cone X_cone
  have hF_hom : IsHomogDeg 2 F_cone :=
    isHomogDeg_sub (isHomogDeg_mul (isHomogDeg_X 0) (isHomogDeg_X 2))
      (by simpa using isHomogDeg_pow (isHomogDeg_X (n := 3) (1 : Fin 4)) 2)
  refine ⟨?_, ?_, ?_⟩
  -- Non-smoothness at [0 : 0 : 0 : 1]
  · intro hsm
    let v0 : Fin 4 → k := vec4 0 0 0 1
    have hv0_ne : v0 ≠ 0 := by intro h; have h3 := congrFun h 3; simp [v0] at h3
    have hv0_van : MvPolynomial.eval v0 F_cone = 0 := by simp [F_cone, v0]
    rcases hsm ⟨v0, hv0_ne⟩ hv0_van with ⟨i, hi⟩
    have hdisj : Disjoint
        (MvPolynomial.X (0 : Fin 4) * MvPolynomial.X 2 : MvPolynomial (Fin 4) k).support
        (MvPolynomial.X (1 : Fin 4) ^ 2 : MvPolynomial (Fin 4) k).support := by
      classical
      rw [MvPolynomial.X, MvPolynomial.X, MvPolynomial.monomial_mul, one_mul,
        MvPolynomial.X_pow_eq_monomial, MvPolynomial.support_monomial,
        MvPolynomial.support_monomial, if_neg one_ne_zero, if_neg one_ne_zero,
        Finset.disjoint_singleton]
      intro heq
      have := congrArg (fun f : Fin 4 →₀ ℕ => f 0) heq
      simp at this
    have hpd_sq : partialDeriv i (MvPolynomial.X (1 : Fin 4) ^ 2 : MvPolynomial (Fin 4) k) =
        if i = 1 then MvPolynomial.C (2 : k) * MvPolynomial.X 1 else 0 := by
      classical
      dsimp only [partialDeriv]
      rw [MvPolynomial.X_pow_eq_monomial, MvPolynomial.support_monomial, if_neg one_ne_zero,
        Finset.sum_singleton, MvPolynomial.coeff_monomial, if_pos rfl, mul_one]
      by_cases hi1 : i = 1
      · subst hi1
        simp only [Finsupp.single_eq_same, OfNat.ofNat_ne_zero, ↓reduceIte, Nat.cast_ofNat]
        have hsub : Finsupp.single (1 : Fin 4) 2 - Finsupp.single 1 1 = Finsupp.single 1 1 := by
          ext u; by_cases hu : u = 1 <;> simp [hu]
        rw [hsub, MvPolynomial.monomial_eq, MvPolynomial.X, MvPolynomial.monomial_eq]
        simp
      · simp [hi1]
    dsimp only [F_cone] at hi
    rw [partialDeriv_sub_disjoint i _ _ hdisj, partialDeriv_X_mul_X i 0 2 (by decide), hpd_sq] at hi
    fin_cases i <;> simp [v0] at hi
  -- X_cone is Zariski-closed
  · exact ⟨{F_cone}, fun f hf => ⟨2, (Set.mem_singleton_iff.mp hf) ▸ hF_hom⟩,
      fun p => by simp [X_cone]⟩
  -- Involution σ ([x : y : z] ↦ [x : y : -z]) and quotient map q ([x² : xy : y² : z²])
  · let σMap : HomogMap k 2 2 1 Set.univ :=
      ⟨vec3 (MvPolynomial.X 0) (MvPolynomial.X 1) (-MvPolynomial.X 2),
       fun j => by
        fin_cases j
        · exact isHomogDeg_X 0
        · exact isHomogDeg_X 1
        · exact isHomogDeg_neg (isHomogDeg_X 2)
      , fun v _ h0 => by
        apply v.2; funext i; fin_cases i
        · simpa using congrFun h0 0
        · simpa using congrFun h0 1
        · exact neg_eq_zero.mp (by simpa using congrFun h0 2)⟩
    let σ : ProjInvolution k 2 1 Set.univ :=
      ⟨le_refl 1, σMap, fun _ _ => trivial, fun p _ q' hpq => by
        rcases hpq with ⟨v, _, rfl, rfl⟩
        refine ⟨⟨_, σMap.basePointFree v trivial⟩, trivial, rfl, ?_⟩
        apply Quot.sound
        refine ⟨1, one_ne_zero, fun j => ?_⟩
        rw [one_mul]; fin_cases j <;> simp [σMap]⟩
    let q : HomogMap k 2 3 2 Set.univ :=
      ⟨vec4 (MvPolynomial.X 0 ^ 2) (MvPolynomial.X 0 * MvPolynomial.X 1)
          (MvPolynomial.X 1 ^ 2) (MvPolynomial.X 2 ^ 2),
       fun j => by
        fin_cases j
        · simpa using isHomogDeg_pow (isHomogDeg_X (n := 2) (0 : Fin 3)) 2
        · exact isHomogDeg_mul (isHomogDeg_X 0) (isHomogDeg_X 1)
        · simpa using isHomogDeg_pow (isHomogDeg_X (n := 2) (1 : Fin 3)) 2
        · simpa using isHomogDeg_pow (isHomogDeg_X (n := 2) (2 : Fin 3)) 2
      , fun v _ h0 => by
          apply v.2; funext i; fin_cases i
          · simpa using congrFun h0 0
          · simpa using congrFun h0 2
          · simpa using congrFun h0 3⟩
    refine ⟨σ, q, ?_, ?_, ?_⟩
    -- σ-invariance
    · intro p _ p' q₁ q₂ hpp' hq₁ hq₂
      rcases hpp' with ⟨v, _, rfl, rfl⟩
      have hq₁' := (homogMap_mapsTo_iff q v.2 trivial q₁).mp hq₁
      have hq₂' := (homogMap_mapsTo_iff q (σMap.basePointFree v trivial) trivial q₂).mp hq₂
      rw [← hq₁', ← hq₂', projMk_eq_iff]
      refine ⟨1, one_ne_zero, fun j => ?_⟩
      rw [one_mul]; fin_cases j <;> simp [q, σMap]
    -- Orbit separation
    · intro p₁ _ p₂ _ r hr₁ hr₂
      rcases hr₁ with ⟨v, _, rfl, rfl⟩
      rcases hr₂ with ⟨w, _, rfl, hrw⟩
      rcases (projMk_eq_iff _ _).mp hrw with ⟨c, hc, hceq⟩
      rcases hsqrt c with ⟨r0, hr0⟩
      have hr0_ne : r0 ≠ 0 := by
        intro h0; rw [h0, zero_pow (by decide : 2 ≠ 0)] at hr0; exact hc hr0.symm
      have h0 : w.1 0 ^ 2 = r0 ^ 2 * v.1 0 ^ 2 := by rw [hr0]; simpa [q] using hceq 0
      have h01 : w.1 0 * w.1 1 = r0 ^ 2 * (v.1 0 * v.1 1) := by rw [hr0]; simpa [q] using hceq 1
      have h1 : w.1 1 ^ 2 = r0 ^ 2 * v.1 1 ^ 2 := by rw [hr0]; simpa [q] using hceq 2
      have h2' : w.1 2 ^ 2 = r0 ^ 2 * v.1 2 ^ 2 := by rw [hr0]; simpa [q] using hceq 3
      have hxy : ∃ s : k, (s = r0 ∨ s = -r0) ∧ w.1 0 = s * v.1 0 ∧ w.1 1 = s * v.1 1 := by
        by_cases hv0 : v.1 0 ≠ 0
        · have hfac : (w.1 0 - r0 * v.1 0) * (w.1 0 + r0 * v.1 0) = 0 := by
            calc _ = w.1 0 ^ 2 - r0 ^ 2 * v.1 0 ^ 2 := by ring
              _ = 0 := sub_eq_zero.mpr h0
          rcases mul_eq_zero.mp hfac with hp | hm
          · have hw0 : w.1 0 = r0 * v.1 0 := sub_eq_zero.mp hp
            have hw1 : w.1 1 = r0 * v.1 1 := by
              have : (r0 * v.1 0) * (w.1 1 - r0 * v.1 1) = 0 := by
                calc _ = w.1 0 * w.1 1 - r0 ^ 2 * (v.1 0 * v.1 1) := by rw [hw0]; ring
                  _ = 0 := sub_eq_zero.mpr h01
              exact sub_eq_zero.mp ((mul_eq_zero.mp this).resolve_left (mul_ne_zero hr0_ne hv0))
            exact ⟨r0, Or.inl rfl, hw0, hw1⟩
          · have hw0 : w.1 0 = (-r0) * v.1 0 := by rw [neg_mul]; exact eq_neg_of_add_eq_zero_left hm
            have hw1 : w.1 1 = (-r0) * v.1 1 := by
              have : ((-r0) * v.1 0) * (w.1 1 - (-r0) * v.1 1) = 0 := by
                calc _ = w.1 0 * w.1 1 - r0 ^ 2 * (v.1 0 * v.1 1) := by rw [hw0]; ring
                  _ = 0 := sub_eq_zero.mpr h01
              exact sub_eq_zero.mp ((mul_eq_zero.mp this).resolve_left (mul_ne_zero (neg_ne_zero.mpr hr0_ne) hv0))
            exact ⟨-r0, Or.inr rfl, hw0, hw1⟩
        · push Not at hv0
          have hw0 : w.1 0 = 0 := by
            rw [hv0, zero_pow (by decide : 2 ≠ 0), mul_zero] at h0; exact eq_zero_of_pow_eq_zero h0
          have hfac : (w.1 1 - r0 * v.1 1) * (w.1 1 + r0 * v.1 1) = 0 := by
            calc _ = w.1 1 ^ 2 - r0 ^ 2 * v.1 1 ^ 2 := by ring
              _ = 0 := sub_eq_zero.mpr h1
          rcases mul_eq_zero.mp hfac with hp | hm
          · exact ⟨r0, Or.inl rfl, by simp [hv0, hw0], sub_eq_zero.mp hp⟩
          · exact ⟨-r0, Or.inr rfl, by simp [hv0, hw0], by rw [neg_mul]; exact eq_neg_of_add_eq_zero_left hm⟩
      rcases hxy with ⟨s, hs_eq, hw0, hw1⟩
      have hs_ne : s ≠ 0 := by rcases hs_eq with rfl | rfl <;> [exact hr0_ne; exact neg_ne_zero.mpr hr0_ne]
      have hs_sq : s ^ 2 = r0 ^ 2 := by rcases hs_eq with rfl | rfl <;> ring
      have hfac2 : (w.1 2 - s * v.1 2) * (w.1 2 + s * v.1 2) = 0 := by
        calc _ = w.1 2 ^ 2 - s ^ 2 * v.1 2 ^ 2 := by ring
          _ = w.1 2 ^ 2 - r0 ^ 2 * v.1 2 ^ 2 := by rw [hs_sq]
          _ = 0 := sub_eq_zero.mpr h2'
      rcases mul_eq_zero.mp hfac2 with hp | hm
      · left
        have hw2 : w.1 2 = s * v.1 2 := sub_eq_zero.mp hp
        apply Quot.sound
        refine ⟨s⁻¹, inv_ne_zero hs_ne, fun i => ?_⟩
        fin_cases i
        · dsimp; rw [hw0, inv_mul_cancel_left₀ hs_ne]
        · dsimp; rw [hw1, inv_mul_cancel_left₀ hs_ne]
        · dsimp; rw [hw2, inv_mul_cancel_left₀ hs_ne]
      · right
        have hw2 : w.1 2 = -(s * v.1 2) := eq_neg_of_add_eq_zero_left hm
        refine ⟨v, trivial, rfl, ?_⟩
        apply Quot.sound
        refine ⟨s⁻¹, inv_ne_zero hs_ne, fun i => ?_⟩
        fin_cases i
        · simp [σ, σMap, hw0, inv_mul_cancel_left₀ hs_ne]
        · simp [σ, σMap, hw1, inv_mul_cancel_left₀ hs_ne]
        · simp [σ, σMap, hw2, inv_mul_cancel_left₀ hs_ne]
    -- Exact image = X_cone
    · intro r
      constructor
      · intro hr
        induction r using Quot.ind with
        | _ rv =>
          have hcone : rv.1 0 * rv.1 2 = rv.1 1 ^ 2 :=
            sub_eq_zero.mp (by simpa [F_cone] using hr rv rfl)
          rcases hsqrt (rv.1 3) with ⟨z, hz⟩
          have hxy : ∃ x y : k, x ^ 2 = rv.1 0 ∧ x * y = rv.1 1 ∧ y ^ 2 = rv.1 2 := by
            by_cases h0 : rv.1 0 ≠ 0
            · rcases hsqrt (rv.1 0) with ⟨x, hx⟩
              have hx_ne : x ≠ 0 := by
                intro h; rw [h, zero_pow (by decide : 2 ≠ 0)] at hx; exact h0 hx.symm
              refine ⟨x, rv.1 1 / x, hx, mul_div_cancel₀ _ hx_ne, ?_⟩
              rw [div_pow, hx]
              apply mul_left_cancel₀ h0
              rw [mul_div_cancel₀ _ h0, hcone]
            · push Not at h0
              have h1 : rv.1 1 = 0 := by
                rw [h0, zero_mul] at hcone; exact eq_zero_of_pow_eq_zero hcone.symm
              rcases hsqrt (rv.1 2) with ⟨y, hy⟩
              exact ⟨0, y, by simp [h0], by simp [h1], hy⟩
          rcases hxy with ⟨x, y, hx2, hxy', hy2⟩
          let v : Fin 3 → k := vec3 x y z
          have hv_ne : v ≠ 0 := by
            intro h0
            apply rv.2
            have hx0 : x = 0 := by simpa [v] using congrFun h0 0
            have hy0 : y = 0 := by simpa [v] using congrFun h0 1
            have hz0 : z = 0 := by simpa [v] using congrFun h0 2
            funext i; fin_cases i
            · dsimp; rw [← hx2, hx0]; simp
            · dsimp; rw [← hxy', hx0, zero_mul]
            · dsimp; rw [← hy2, hy0]; simp
            · dsimp; rw [← hz, hz0]; simp
          refine ⟨projMk v hv_ne, trivial, ⟨v, hv_ne⟩, trivial, rfl, ?_⟩
          apply Quot.sound
          refine ⟨1, one_ne_zero, fun i => ?_⟩
          rw [one_mul]; fin_cases i <;> simp [q, v, hx2, hxy', hy2, hz]
      · rintro ⟨p, _, ⟨v, _, rfl, rfl⟩⟩
        show VanishesAt F_cone _
        rw [vanishesAt_iff hF_hom]
        simp only [F_cone, q, map_sub, map_mul, map_pow, MvPolynomial.eval_X,
          vec4_0, vec4_1, vec4_2]
        ring

end SurfaceExamples

end OMA.P_mo_323180

open OMA.S_mo_323180 OMA.P_mo_323180 in
theorem OMA.solution : type_of% @OMA.S_mo_323180.main := by
  intro k _ h2 hsqrt
  exact ⟨fun n d X σ hX => general_projective_quotient h2 hsqrt n d X σ hX,
    fun N r T g hg_deg hg_inv => veronese2_invariant_gen h2 T g hg_deg hg_inv,
    surface_example_smooth h2 hsqrt,
    surface_example_singular hsqrt⟩
