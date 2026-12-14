import OMAStatements.S_arxiv_2003_02663

/-!
Proof of `OMA.S_arxiv_2003_02663.main`: constant payoff for nonincreasing evaluations in
finite zero-sum stochastic games, with Markov strategies.

Extracted from UniformEquilibrium, https://github.com/elazarg/UniformEquilibrium
(commit 8dbeb29b113e): the declarations used by
`GameTheory.StochasticGame.exists_markov_constant_payoff`
(UniformEquilibrium/SpecialCases/ZeroSum/WeightedConstantPayoff.lean) and nothing else,
with the Brouwer and Fink route to discounted Bellman solutions replaced by Shapley's
zero-sum solution, ported to the Lean and Mathlib versions pinned here, golfed, and without
comments.
Each section names the file it comes from.
-/

-- UniformEquilibrium: MathUE/Probability.lean
section
namespace Math
namespace Probability
open Filter
open scoped BigOperators
abbrev Kernel (α β : Type*) := α → PMF β
noncomputable def expect {Ω : Type*} (d : PMF Ω) (f : Ω → ℝ) : ℝ :=
  ∑' ω, (d ω).toReal * f ω
theorem zz0b {Ω : Type*} [Fintype Ω] (d : PMF Ω) (f : Ω → ℝ) :
    expect d f = (∑ ω : Ω, (d ω).toReal * f ω) := by
  simp [expect]
theorem pmf_toReal_tsum_one {Ω : Type*} (d : PMF Ω) : ∑' ω, (d ω).toReal = 1 := by
  rw [← ENNReal.tsum_toReal_eq d.apply_ne_top, d.tsum_coe, ENNReal.toReal_one]
theorem pmf_toReal_sum_one {Ω : Type*} [Fintype Ω] (d : PMF Ω) : ∑ ω : Ω, (d ω).toReal = 1 := by
  simpa [tsum_fintype] using (pmf_toReal_tsum_one d)
theorem zz0c {Ω : Type*} [Finite Ω] (f : Ω → ℝ) :
    ∃ C : ℝ, ∀ ω, |f ω| ≤ C := by
  let : Fintype Ω := Fintype.ofFinite Ω
  exact ⟨∑ ω, |f ω|, fun ω =>
    Finset.single_le_sum (fun x _ => abs_nonneg (f x)) (Finset.mem_univ _)⟩
theorem pmf_toReal_summable {Ω : Type*} (d : PMF Ω) : Summable (fun ω => (d ω).toReal) :=
  ENNReal.summable_toReal d.tsum_coe_ne_top
theorem expect_summable_of_bounded {Ω : Type*} (d : PMF Ω) (f : Ω → ℝ) {C : ℝ}
    (hbd : ∀ ω, |f ω| ≤ C) : Summable (fun ω => (d ω).toReal * f ω) := by
  refine Summable.of_norm_bounded ((pmf_toReal_summable d).mul_right C) fun ω => ?_
  rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg ENNReal.toReal_nonneg]
  exact mul_le_mul_of_nonneg_left (hbd ω) ENNReal.toReal_nonneg
@[simp] theorem expect_pure {Ω : Type*} (f : Ω → ℝ) (ω : Ω) :
    expect (PMF.pure ω) f = f ω := by
  simp only [expect, PMF.pure_apply]
  rw [tsum_eq_single ω]
  · simp
  · intro ω' hne; simp [hne]
@[simp] theorem expect_const {Ω : Type*} (d : PMF Ω) (c : ℝ) : expect d (fun _ => c) = c := by
  simp only [expect]
  rw [tsum_mul_right, pmf_toReal_tsum_one, one_mul]
theorem zz06 {Ω : Type*} (d : PMF Ω) (f : Ω → ℝ) {C : ℝ}
    (hbd : ∀ omega, |f omega| ≤ C) : |expect d f| ≤ C := by
  have h1 := expect_summable_of_bounded d f hbd
  have h2 := (pmf_toReal_summable d).mul_right C
  have h3 : ∑' ω, (d ω).toReal * C = C := by rw [tsum_mul_right, pmf_toReal_tsum_one, one_mul]
  have hle (ω : Ω) : -((d ω).toReal * C) ≤ (d ω).toReal * f ω := by
    have hd : 0 ≤ (d ω).toReal := ENNReal.toReal_nonneg
    have h := mul_le_mul_of_nonneg_left (neg_le_of_abs_le (hbd ω)) hd
    linarith
  have hlo := h2.neg.tsum_le_tsum hle h1
  rw [tsum_neg, h3] at hlo
  exact abs_le.mpr ⟨hlo, (h1.tsum_le_tsum (fun ω => mul_le_mul_of_nonneg_left
    (le_of_abs_le (hbd ω)) ENNReal.toReal_nonneg) h2).trans_eq h3⟩
theorem expect_add {Ω : Type*} [Finite Ω] (d : PMF Ω) (f g : Ω → ℝ) :
    expect d (fun ω => f ω + g ω) = expect d f + expect d g := by
  let : Fintype Ω := Fintype.ofFinite Ω
  rw [zz0b, zz0b, zz0b, ← Finset.sum_add_distrib]
  exact Finset.sum_congr rfl fun ω _ => by ring
theorem expect_sub {Ω : Type*} [Finite Ω] (d : PMF Ω) (f g : Ω → ℝ) :
    expect d (fun ω => f ω - g ω) = expect d f - expect d g := by
  let : Fintype Ω := Fintype.ofFinite Ω
  rw [zz0b, zz0b, zz0b, ← Finset.sum_sub_distrib]
  exact Finset.sum_congr rfl fun ω _ => by ring
theorem zz01 {Ω : Type*} (d : PMF Ω) (c : ℝ) (f : Ω → ℝ) :
    expect d (fun ω => c * f ω) = c * expect d f := by
  unfold expect
  rw [← tsum_mul_left]
  exact tsum_congr fun ω => by ring
theorem expect_neg {Ω : Type*} (d : PMF Ω) (f : Ω → ℝ) :
    expect d (fun ω => -f ω) = -expect d f := by
  simpa using zz01 d (-1) f
theorem expect_mono {Ω : Type*} [Finite Ω] (d : PMF Ω) (f g : Ω → ℝ)
    (h : ∀ ω, f ω ≤ g ω) : expect d f ≤ expect d g := by
  let : Fintype Ω := Fintype.ofFinite Ω
  rw [zz0b, zz0b]
  exact Finset.sum_le_sum fun ω _ => mul_le_mul_of_nonneg_left (h ω) ENNReal.toReal_nonneg
theorem expect_bind_summable_of_bounded {α β : Type*} (p : PMF α) (q : α → PMF β) (f : β → ℝ)
    {C : ℝ} (hbd : ∀ b, |f b| ≤ C) :
    Summable (fun ab : α × β => (p ab.1).toReal * (q ab.1 ab.2).toReal * f ab.2) := by
  have h : ∑' ab : α × β, (p ab.1 * q ab.1 ab.2 : ENNReal) = 1 := by
    rw [ENNReal.tsum_prod']; simp [ENNReal.tsum_mul_left, PMF.tsum_coe]
  have hbind : Summable fun ab : α × β => (p ab.1).toReal * (q ab.1 ab.2).toReal := by
    simpa only [ENNReal.toReal_mul] using ENNReal.summable_toReal
      (f := fun ab : α × β => p ab.1 * q ab.1 ab.2) (by rw [h]; exact ENNReal.one_ne_top)
  have hpq (ab : α × β) : 0 ≤ (p ab.1).toReal * (q ab.1 ab.2).toReal :=
    mul_nonneg ENNReal.toReal_nonneg ENNReal.toReal_nonneg
  refine Summable.of_norm_bounded (hbind.mul_right C) fun ab => ?_
  rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (hpq ab)]
  exact mul_le_mul_of_nonneg_left (hbd ab.2) (hpq ab)
theorem expect_bind_of_bounded {α β : Type*} (p : PMF α) (q : α → PMF β) (f : β → ℝ) {C : ℝ}
    (hbd : ∀ b, |f b| ≤ C) : expect (p.bind q) f = expect p (fun a => expect (q a) f) := by
  set F : α → β → ℝ := fun a b => (p a).toReal * (q a b).toReal * f b with hF
  have h_summable_ab : Summable (Function.uncurry F) := expect_bind_summable_of_bounded p q f hbd
  have h_inner_a (a : α) : Summable (F a) := by
    simpa [hF, mul_assoc] using (expect_summable_of_bounded (q a) f hbd).mul_left (p a).toReal
  have h_inner_b (b : β) : Summable (fun a => F a b) := by
    have hqb (a : α) : (q a b).toReal ≤ 1 :=
      (ENNReal.toReal_le_toReal (PMF.apply_ne_top (q a) b) (by norm_num)).mpr
        (PMF.coe_le_one (q a) b) |>.trans_eq (by simp)
    have h_pq_summable : Summable (fun a => (p a).toReal * (q a b).toReal) :=
      (pmf_toReal_summable p).of_nonneg_of_le
        (fun a => mul_nonneg ENNReal.toReal_nonneg ENNReal.toReal_nonneg)
        fun a => mul_le_of_le_one_right ENNReal.toReal_nonneg (hqb a)
    simpa [hF, mul_assoc] using h_pq_summable.mul_right (f b)
  have h_inner_real (b : β) :
      ((∑' a, p a * q a b : ENNReal)).toReal = ∑' a, (p a).toReal * (q a b).toReal := by
    rw [ENNReal.tsum_toReal_eq fun a =>
      ENNReal.mul_ne_top (PMF.apply_ne_top p a) (PMF.apply_ne_top (q a) b)]
    exact tsum_congr fun a => ENNReal.toReal_mul
  simp only [expect, PMF.bind_apply]
  simp_rw [h_inner_real, ← tsum_mul_right]
  rw [h_summable_ab.tsum_comm' h_inner_a h_inner_b]
  refine tsum_congr fun a => ?_
  rw [← tsum_mul_left]
  refine tsum_congr fun b => ?_
  change F a b = (p a).toReal * ((q a b).toReal * f b)
  simp [hF, mul_assoc]
theorem expect_bind {α β : Type*} [Finite β]
    (p : PMF α) (q : α → PMF β) (f : β → ℝ) :
    expect (p.bind q) f = expect p (fun a => expect (q a) f) := by
  classical
  obtain ⟨C, hC⟩ := zz0c f
  exact expect_bind_of_bounded p q f hC
theorem expect_map_fintype_target {α β : Type*} [Finite β] (p : PMF α) (f : α → β) (u : β → ℝ) :
    expect (PMF.map f p) u = expect p (fun a => u (f a)) := by
  rw [← PMF.bind_pure_comp, expect_bind]
  simp only [Function.comp_apply, expect_pure]
end Probability
end Math
end

-- UniformEquilibrium: MathUE/PMFProduct/Basic.lean
section
namespace Math
namespace PMFProduct
open scoped BigOperators
open Filter
universe uι uA uα uβ uγ
theorem ENNReal_tsum_pi_fin {n : ℕ} {A : Fin n → Type*}
    (g : (i : Fin n) → A i → ENNReal) :
    ∑' s : ((i : Fin n) → A i), ∏ i, g i (s i) = ∏ i, ∑' a : A i, g i a := by
  induction n with
  | zero =>
    have : Unique ((i : Fin 0) → A i) := Pi.uniqueOfIsEmpty _
    rw [tsum_eq_single default (fun s hs => absurd (Unique.eq_default s) hs)]
    simp [Finset.prod_eq_one (fun (i : Fin 0) _ => Fin.elim0 i)]
  | succ n ih =>
    set e : A 0 × ((i : Fin n) → A i.succ) ≃ ((i : Fin (n+1)) → A i) :=
      Fin.consEquiv A with he
    rw [← e.tsum_eq (f := fun s => ∏ i, g i (s i)), ENNReal.tsum_prod']
    have h_split : ∀ (a₀ : A 0) (s' : (i : Fin n) → A i.succ),
        (∏ i, g i (e (a₀, s') i)) = g 0 a₀ * ∏ i, g i.succ (s' i) := by
      intro a₀ s'
      have he_val : ∀ i : Fin (n+1), e (a₀, s') i = Fin.cons a₀ s' i := by intro i; rfl
      simp_rw [he_val]
      rw [Fin.prod_univ_succ (f := fun i => g i (Fin.cons a₀ s' i))]
      simp [Fin.cons_zero, Fin.cons_succ]
    simp_rw [h_split, ENNReal.tsum_mul_left]
    rw [ENNReal.tsum_mul_right, ih, Fin.prod_univ_succ (f := fun i => ∑' a, g i a)]
theorem ENNReal_tsum_pi {ι : Type*} [Fintype ι] {A : ι → Type*}
    (g : (i : ι) → A i → ENNReal) :
    ∑' s : ((i : ι) → A i), ∏ i, g i (s i) = ∏ i, ∑' a : A i, g i a := by
  classical
  set e : Fin (Fintype.card ι) ≃ ι := (Fintype.equivFin ι).symm
  set ePi : ((j : Fin (Fintype.card ι)) → A (e j)) ≃ ((i : ι) → A i) :=
    Equiv.piCongrLeft A e
  rw [← ePi.tsum_eq (f := fun s => ∏ i, g i (s i))]
  have h_prod : ∀ t : ((j : Fin (Fintype.card ι)) → A (e j)),
      (∏ i : ι, g i (ePi t i)) = ∏ j, g (e j) (t j) := by
    intro t
    rw [← e.prod_comp (g := fun i => g i (ePi t i))]
    refine Finset.prod_congr rfl fun j _ => ?_
    show g (e j) (ePi t (e j)) = g (e j) (t j)
    rw [show (ePi t (e j) : A (e j)) = t j from Equiv.piCongrLeft_apply_apply A e t j]
  simp_rw [h_prod]
  rw [ENNReal_tsum_pi_fin (A := fun j => A (e j)) (g := fun j a => g (e j) a),
    ← e.prod_comp (g := fun i => ∑' a : A i, g i a)]
section Aux
variable {ι : Type uι} [DecidableEq ι]
variable {A : ι → Type uA}
lemma prod_factor_erase [Fintype ι] {M : Type*} [CommMonoid M] (w : ∀ i, A i → M) (j : ι)
    (s : ∀ i, A i) :
    (∏ i : ι, w i (s i)) = (w j) (s j) * (∏ i ∈ (Finset.univ.erase j), w i (s i)) :=
  (Finset.mul_prod_erase Finset.univ (fun i => w i (s i)) (Finset.mem_univ j)).symm
end Aux
section Core
variable {ι : Type uι} [DecidableEq ι]
variable {A : ι → Type uA}
open Classical in
noncomputable def pmfPi [Fintype ι] (σ : ∀ i, PMF (A i)) : PMF (∀ i, A i) :=
  ⟨fun s => ∏ i, σ i (s i),
   ENNReal.summable.hasSum_iff.2 (by
     rw [ENNReal_tsum_pi (g := fun i a => σ i a)]
     simp [PMF.tsum_coe])⟩
omit [DecidableEq ι] in
@[simp] lemma pmfPi_apply [Fintype ι] (σ : ∀ i, PMF (A i)) (s : ∀ i, A i) :
    pmfPi (A := A) σ s = ∏ i, σ i (s i) := rfl
end Core
end PMFProduct
end Math
end

-- UniformEquilibrium: MathUE/PMFProduct/Update.lean
section
namespace Math
namespace PMFProduct
open scoped BigOperators
universe uι uA
section UpdateLemmas
variable {ι : Type uι} [DecidableEq ι] {A : ι → Type uA} [Fintype ι]
open Classical in
@[simp] lemma zz3p (σ : ∀ i, PMF (A i)) (j : ι) (τ : PMF (A j))
    (s : ∀ i, A i) :
    pmfPi (A := A) (Function.update σ j τ) s = τ (s j) * ∏ i ∈ Finset.univ.erase j, σ i (s i) := by
  classical
  simp only [pmfPi_apply]
  rw [prod_factor_erase (fun i x => (Function.update σ j τ) i x) j s]
  congr 1
  · simp [Function.update]
  · exact Finset.prod_congr rfl fun i hi => by simp [Function.update, Finset.ne_of_mem_erase hi]
open Classical in
theorem pmfPi_update_bind (σ : ∀ i, PMF (A i)) (j : ι) (d : PMF (A j)) :
    pmfPi (A := A) (Function.update σ j d) =
      d.bind (fun a => pmfPi (A := A) (Function.update σ j (PMF.pure a))) := by
  ext s
  simp only [PMF.bind_apply, zz3p, PMF.pure_apply]
  rw [tsum_eq_single (s j)]
  · simp
  · exact fun b hb => by simp [Ne.symm hb]
end UpdateLemmas
end PMFProduct
end Math
end

-- UniformEquilibrium: UniformEquilibrium/ProofView/Basic.lean
section
namespace GameTheory
abbrev Payoff (ι : Type) : Type := ι → ℝ
end GameTheory
end

-- UniformEquilibrium: UniformEquilibrium/ProofView/Core/PMFGameForm.lean
section
namespace GameTheory
open _root_.Math.Probability
structure PMFGameForm (ι : Type) where
  Strategy : ι → Type
  Outcome : Type
  outcomeKernel : Kernel (∀ i, Strategy i) Outcome
namespace PMFGameForm
variable {ι : Type}
open Classical in
noncomputable abbrev mixedExtension (F : PMFGameForm ι) [Fintype ι] : PMFGameForm ι where
  Strategy := fun i => PMF (F.Strategy i)
  Outcome := F.Outcome
  outcomeKernel := fun σ => (Math.PMFProduct.pmfPi σ).bind F.outcomeKernel
end PMFGameForm
end GameTheory
end

-- UniformEquilibrium: UniformEquilibrium/ProofView/Core/KernelGame.lean
section
namespace GameTheory
open _root_.Math.Probability
structure KernelGame (ι : Type) where
  Strategy : ι → Type
  Outcome : Type
  utility : Outcome → Payoff ι
  outcomeKernel : Kernel (∀ i, Strategy i) Outcome
namespace KernelGame
variable {ι : Type}
abbrev Profile (G : KernelGame ι) := ∀ i, G.Strategy i
end KernelGame
namespace PMFGameForm
variable {ι : Type}
abbrev withUtility (F : PMFGameForm ι) (u : F.Outcome → Payoff ι) : KernelGame ι where
  Strategy := F.Strategy
  Outcome := F.Outcome
  utility := u
  outcomeKernel := F.outcomeKernel
end PMFGameForm
namespace KernelGame
variable {ι : Type}
abbrev toGameForm (G : KernelGame ι) : PMFGameForm ι where
  Strategy := G.Strategy
  Outcome := G.Outcome
  outcomeKernel := G.outcomeKernel
end KernelGame
namespace KernelGame
open Classical in
noncomputable abbrev mixedExtension (G : KernelGame ι) [Fintype ι] : KernelGame ι :=
  G.toGameForm.mixedExtension.withUtility G.utility
noncomputable def eu (G : KernelGame ι) (σ : Profile G) (who : ι) : ℝ :=
  expect (G.outcomeKernel σ) (fun ω => G.utility ω who)
open Classical in
noncomputable abbrev ofPureEU (Strategy : ι → Type) (u : (∀ i, Strategy i) → Payoff ι) :
    KernelGame ι where
  Strategy := Strategy
  Outcome := ∀ i, Strategy i
  utility := fun σ i => u σ i
  outcomeKernel := fun σ => PMF.pure σ
@[simp] theorem eu_ofPureEU (S : ι → Type) (u : (∀ i, S i) → Payoff ι) (σ : ∀ i, S i) (i : ι) :
    (ofPureEU S u).eu σ i = u σ i := by
  simp [eu, ofPureEU, expect_pure]
@[simp] theorem ofPureEU_Strategy (S : ι → Type) (u : (∀ i, S i) → Payoff ι) :
    (ofPureEU S u).Strategy = S := rfl
end KernelGame
end GameTheory
end

-- UniformEquilibrium: UniformEquilibrium/ProofView/Languages/MultiRound/StochasticGame.lean
section
namespace GameTheory
structure StochasticGame (ι : Type) where
  State : Type
  Act : ι → Type
  stagePayoff : State → (∀ i, Act i) → ι → ℝ
  transition : State → (∀ i, Act i) → PMF State
  discount : ℝ
  discount_nonneg : 0 ≤ discount
  discount_lt_one : discount < 1
end GameTheory
end

-- UniformEquilibrium: UniformEquilibrium/ProofView/Concepts/Stochastic/Core/Basic.lean
section
noncomputable section
open scoped BigOperators
namespace GameTheory
namespace StochasticGame
open _root_.Math.Probability Math.PMFProduct
variable {ι : Type}
abbrev JointAct (G : StochasticGame ι) : Type := ∀ i, G.Act i
abbrev StageRecord (G : StochasticGame ι) (t : ℕ) : Type := Fin t → G.State × G.JointAct
abbrev Hist (G : StochasticGame ι) (t : ℕ) : Type := G.StageRecord t × G.State
abbrev BehaviorStrategy (G : StochasticGame ι) (i : ι) : Type := (t : ℕ) → G.Hist t → PMF (G.Act i)
abbrev BehaviorProfile (G : StochasticGame ι) : Type := ∀ i, G.BehaviorStrategy i
def emptyHist (G : StochasticGame ι) (s₀ : G.State) : G.Hist 0 :=
  (Fin.elim0, s₀)
def stageActionDist (G : StochasticGame ι) [Fintype ι] (σ : G.BehaviorProfile) {t : ℕ}
    (h : G.Hist t) : PMF G.JointAct :=
  pmfPi fun i => σ i t h
def histDist (G : StochasticGame ι) [Fintype ι] (σ : G.BehaviorProfile) (s₀ : G.State) :
    (t : ℕ) → PMF (G.Hist t)
  | 0 => PMF.pure (G.emptyHist s₀)
  | t + 1 =>
      (histDist G σ s₀ t).bind fun h =>
        (G.stageActionDist σ h).bind fun a =>
          (G.transition h.2 a).bind fun s' => PMF.pure (Fin.snoc h.1 (h.2, a), s')
@[simp] theorem histDist_zero (G : StochasticGame ι) [Fintype ι] (σ : G.BehaviorProfile)
    (s₀ : G.State) : G.histDist σ s₀ 0 = PMF.pure (G.emptyHist s₀) :=
  rfl
theorem histDist_succ (G : StochasticGame ι) [Fintype ι] (σ : G.BehaviorProfile) (s₀ : G.State)
    (t : ℕ) : G.histDist σ s₀ (t + 1) = (G.histDist σ s₀ t).bind fun h =>
      (G.stageActionDist σ h).bind fun a =>
        (G.transition h.2 a).bind fun s' => PMF.pure (Fin.snoc h.1 (h.2, a), s') :=
  rfl
def stageEUAt (G : StochasticGame ι) [Fintype ι] (σ : G.BehaviorProfile) {t : ℕ} (h : G.Hist t)
    (who : ι) : ℝ :=
  expect (G.stageActionDist σ h) fun a => G.stagePayoff h.2 a who
def consHist (G : StochasticGame ι) (e : G.State × G.JointAct) {t : ℕ} (h : G.Hist t) :
    G.Hist (t + 1) :=
  (Fin.cons e h.1, h.2)
@[simp] theorem consHist_snd (G : StochasticGame ι) (e : G.State × G.JointAct) {t : ℕ}
    (h : G.Hist t) : (G.consHist e h).2 = h.2 :=
  rfl
def shiftProfile (G : StochasticGame ι) (σ : G.BehaviorProfile) (e : G.State × G.JointAct) :
    G.BehaviorProfile :=
  fun i t h => σ i (t + 1) (G.consHist e h)
@[simp] theorem stageActionDist_shiftProfile (G : StochasticGame ι) [Fintype ι]
    (σ : G.BehaviorProfile) (e : G.State × G.JointAct) {t : ℕ} (h : G.Hist t) :
    G.stageActionDist (G.shiftProfile σ e) h = G.stageActionDist σ (G.consHist e h) :=
  rfl
theorem consHist_snoc (G : StochasticGame ι) (e : G.State × G.JointAct) {t : ℕ} (h : G.Hist t)
    (a : G.JointAct) (s' : G.State) :
    G.consHist e ((Fin.snoc h.1 (h.2, a), s') : G.Hist (t + 1)) =
      (Fin.snoc (G.consHist e h).1 ((G.consHist e h).2, a), s') := by
  unfold consHist
  exact Prod.ext (Fin.cons_snoc_eq_snoc_cons e h.1 (h.2, a)) rfl
theorem histDist_succ_shift (G : StochasticGame ι) [Fintype ι] (σ : G.BehaviorProfile)
    (s₀ : G.State) : ∀ t : ℕ, G.histDist σ s₀ (t + 1) =
      (G.stageActionDist σ (G.emptyHist s₀)).bind fun a => (G.transition s₀ a).bind fun s₁ =>
        (G.histDist (G.shiftProfile σ (s₀, a)) s₁ t).map (G.consHist (s₀, a)) := by
  intro t
  induction t with
  | zero =>
    rw [histDist_succ, histDist_zero, PMF.pure_bind]
    congr 1
    funext a
    congr 1
    funext s₁
    rw [histDist_zero, PMF.pure_map]
    congr 1
    unfold consHist emptyHist
    refine Prod.ext ?_ rfl
    funext k
    rw [show k = Fin.last 0 from Fin.ext (by omega)]
    dsimp only
    rw [Fin.snoc_last]
    rfl
  | succ t ih =>
    rw [histDist_succ, ih, PMF.bind_bind]
    congr 1
    funext a
    rw [PMF.bind_bind]
    congr 1
    funext s₁
    rw [PMF.bind_map, histDist_succ, PMF.map_bind]
    congr 1
    funext h
    simp only [Function.comp_apply, stageActionDist_shiftProfile]
    rw [PMF.map_bind]
    congr 1
    funext b
    rw [PMF.map_bind, show (G.consHist (s₀, a) h).2 = h.2 from rfl]
    congr 1
    funext s'
    rw [PMF.pure_map, G.consHist_snoc]
    rfl
end StochasticGame
end GameTheory
end
end

-- UniformEquilibrium: UniformEquilibrium/ProofView/Concepts/Stochastic/Equilibrium/Discounted.lean
section
noncomputable section
open scoped BigOperators
namespace GameTheory
theorem zz37 {β C : ℝ} (hβ : |β| < 1) {g : ℕ → ℝ} (hg : ∀ t, |g t| ≤ C) :
    Summable fun t : ℕ => β ^ t * g t :=
  (summable_geometric_of_lt_one (abs_nonneg β) hβ).mul_right C |>.of_norm_bounded fun t => by
    rw [Real.norm_eq_abs, abs_mul, abs_pow]
    exact mul_le_mul_of_nonneg_left (hg t) (pow_nonneg (abs_nonneg β) t)
namespace StochasticGame
open _root_.Math.Probability
variable {ι : Type}
def expectedStagePayoff (G : StochasticGame ι) [Fintype ι]
    (σ : G.BehaviorProfile) (s₀ : G.State) (t : ℕ) (who : ι) : ℝ :=
  expect (G.histDist σ s₀ t) (fun h => G.stageEUAt σ h who)
def expectedStateValue (G : StochasticGame ι) [Fintype ι]
    (σ : G.BehaviorProfile) (s₀ : G.State) (t : ℕ) (v : G.State → ℝ) : ℝ :=
  expect (G.histDist σ s₀ t) (fun h => v h.2)
@[simp] theorem expectedStateValue_zero (G : StochasticGame ι) [Fintype ι]
    (σ : G.BehaviorProfile) (s₀ : G.State) (v : G.State → ℝ) :
    G.expectedStateValue σ s₀ 0 v = v s₀ := by
  simp [expectedStateValue, emptyHist]
theorem expectedStateValue_succ (G : StochasticGame ι) [Fintype ι] [Finite G.State]
    [∀ i, Finite (G.Act i)] (σ : G.BehaviorProfile) (s₀ : G.State) (t : ℕ) (v : G.State → ℝ) :
    G.expectedStateValue σ s₀ (t + 1) v = expect (G.histDist σ s₀ t) fun h =>
      expect (G.stageActionDist σ h) fun a => expect (G.transition h.2 a) v := by
  unfold expectedStateValue
  rw [histDist_succ, expect_bind]
  congr 1; funext h
  rw [expect_bind]
  congr 1; funext a
  rw [expect_bind]
  simp
theorem zz10 (G : StochasticGame ι) [Fintype ι] {who : ι} {C : ℝ}
    (hC : ∀ s a, |G.stagePayoff s a who| ≤ C) (σ : G.BehaviorProfile) (s₀ : G.State) (t : ℕ) :
    |G.expectedStagePayoff σ s₀ t who| ≤ C :=
  zz06 _ _ fun h => zz06 _ _ fun a => hC h.2 a
theorem zz1w (G : StochasticGame ι) [Fintype ι] {who : ι}
    {C : ℝ} (hC : ∀ s a, |G.stagePayoff s a who| ≤ C) (σ : G.BehaviorProfile) (s₀ : G.State)
    {β : ℝ} (hβ : |β| < 1) : Summable (fun t : ℕ => β ^ t * G.expectedStagePayoff σ s₀ t who) :=
  zz37 hβ fun t => G.zz10 hC σ s₀ t
@[simp] theorem expectedStagePayoff_zero (G : StochasticGame ι) [Fintype ι]
    (σ : G.BehaviorProfile) (s₀ : G.State) (who : ι) :
    G.expectedStagePayoff σ s₀ 0 who = G.stageEUAt σ (G.emptyHist s₀) who := by
  unfold expectedStagePayoff
  rw [histDist_zero, expect_pure]
theorem expectedStagePayoff_succ_shift (G : StochasticGame ι) [Fintype ι] [Finite G.State]
    [∀ i, Finite (G.Act i)] (σ : G.BehaviorProfile) (s₀ : G.State) (t : ℕ) (who : ι) :
    G.expectedStagePayoff σ s₀ (t + 1) who =
      expect (G.stageActionDist σ (G.emptyHist s₀)) fun a => expect (G.transition s₀ a) fun s₁ =>
        G.expectedStagePayoff (G.shiftProfile σ (s₀, a)) s₁ t who := by
  unfold expectedStagePayoff
  rw [G.histDist_succ_shift, expect_bind]
  congr 1; funext a
  rw [expect_bind]
  congr 1; funext s₁
  rw [_root_.Math.Probability.expect_map_fintype_target]
  rfl
def discountedPayoff (G : StochasticGame ι) [Fintype ι] (β : ℝ)
    (σ : G.BehaviorProfile) (s₀ : G.State) (who : ι) : ℝ :=
  (1 - β) * ∑' t : ℕ, β ^ t * G.expectedStagePayoff σ s₀ t who
theorem zz2j (G : StochasticGame ι) [Fintype ι]
    {σ : G.BehaviorProfile} {s₀ : G.State} {who : ι} {v C : ℝ}
    (hC : ∀ s a, |G.stagePayoff s a who| ≤ C) (hge : ∀ t, v ≤ G.expectedStagePayoff σ s₀ t who)
    {β : ℝ} (hβ0 : 0 ≤ β) (hβ1 : β < 1) : v ≤ G.discountedPayoff β σ s₀ who := by
  have h1β : (0 : ℝ) < 1 - β := by linarith
  have hts := ((summable_geometric_of_lt_one hβ0 hβ1).mul_right v).tsum_le_tsum
    (fun t ↦ mul_le_mul_of_nonneg_left (hge t) (pow_nonneg hβ0 t))
    (G.zz1w hC σ s₀ (β := β) (by rwa [abs_of_nonneg hβ0]))
  calc
    v = (1 - β) * ∑' t : ℕ, β ^ t * v := by
      rw [tsum_mul_right, tsum_geometric_of_lt_one hβ0 hβ1, ← mul_assoc,
        mul_inv_cancel₀ h1β.ne', one_mul]
    _ ≤ (1 - β) * ∑' t : ℕ, β ^ t * G.expectedStagePayoff σ s₀ t who :=
      mul_le_mul_of_nonneg_left hts h1β.le
    _ = G.discountedPayoff β σ s₀ who := rfl
theorem zz3g (G : StochasticGame ι) [Fintype ι] [Finite G.State]
    [∀ i, Finite (G.Act i)] {who : ι} {C : ℝ} (hC : ∀ s a, |G.stagePayoff s a who| ≤ C)
    (σ : G.BehaviorProfile) (s₀ : G.State) (v : G.State → ℝ) {β : ℝ} (hβ0 : 0 ≤ β) (hβ1 : β < 1)
    (hbellman : ∀ (t : ℕ) (h : G.Hist t), v h.2 ≤ (1 - β) * G.stageEUAt σ h who +
      β * expect (G.stageActionDist σ h) (fun a => expect (G.transition h.2 a) v)) :
    v s₀ ≤ G.discountedPayoff β σ s₀ who := by
  let V : ℕ → ℝ := fun t => G.expectedStateValue σ s₀ t v
  let r : ℕ → ℝ := fun t => G.expectedStagePayoff σ s₀ t who
  have hstep (t : ℕ) : V t ≤ (1 - β) * r t + β * V (t + 1) := by
    calc V t ≤ expect (G.histDist σ s₀ t) (fun h => (1 - β) * G.stageEUAt σ h who +
          β * expect (G.stageActionDist σ h) (fun a => expect (G.transition h.2 a) v)) :=
          expect_mono _ _ _ (hbellman t)
      _ = (1 - β) * r t + β * V (t + 1) := by
          rw [expect_add, zz01, zz01, ← G.expectedStateValue_succ]
          rfl
  obtain ⟨Cv, hCv⟩ := zz0c v
  have hV (t : ℕ) : |V t| ≤ Cv := zz06 _ _ fun h => hCv h.2
  have hβabs : |β| < 1 := by rwa [abs_of_nonneg hβ0]
  have hsumV : Summable (fun t : ℕ => β ^ t * V t) := zz37 hβabs hV
  have hsumR : Summable (fun t : ℕ => β ^ t * r t) :=
    G.zz1w hC σ s₀ hβabs
  let A : ℕ → ℝ := fun t => β ^ t * ((1 - β) * r t)
  let B : ℕ → ℝ := fun t => β ^ t * (β * V (t + 1))
  let D : ℕ → ℝ := fun t => A t + B t - β ^ t * V t
  have hsumA : Summable A := (hsumR.mul_right (1 - β)).congr fun t => by simp [A]; ring
  have hsumB : Summable B :=
    ((zz37 hβabs fun t => hV (t + 1)).mul_left β).congr fun t => by
      simp [B]; ring
  have hD0 (t : ℕ) : 0 ≤ D t := by
    unfold D A B
    rw [← mul_add, ← mul_sub]
    exact mul_nonneg (pow_nonneg hβ0 t) (sub_nonneg.mpr (hstep t))
  have htsumD0 : 0 ≤ ∑' t : ℕ, D t := tsum_nonneg hD0
  have htsumA : (∑' t : ℕ, A t) = G.discountedPayoff β σ s₀ who := by
    unfold A discountedPayoff r
    rw [← tsum_mul_left]
    congr 1; funext t; ring
  have htsumB : (∑' t : ℕ, B t) = (∑' t : ℕ, β ^ t * V t) - V 0 := by
    have htail : (∑' t : ℕ, β ^ (t + 1) * V (t + 1)) = (∑' t : ℕ, β ^ t * V t) - V 0 := by
      rw [hsumV.tsum_eq_zero_add]; simp
    rw [← htail]
    refine tsum_congr fun t => ?_
    simp [B, pow_succ']
    ring
  change 0 ≤ (∑' (t : ℕ), ((A t + B t) - β ^ t * V t)) at htsumD0
  rw [(hsumA.add hsumB).tsum_sub hsumV, hsumA.tsum_add hsumB, htsumA, htsumB] at htsumD0
  have hV0 : V 0 = v s₀ := by simp [V]
  linarith
end StochasticGame
end GameTheory
end
end

-- UniformEquilibrium: UniformEquilibrium/ProofView/Concepts/Mixed/MixedExtension.lean
section
noncomputable section
open scoped BigOperators
namespace GameTheory
open _root_.Math.Probability
namespace KernelGame
open Math.PMFProduct
variable {ι : Type} [DecidableEq ι]
omit [DecidableEq ι] in
open Classical in
theorem mixedExtension_eu_of_bounded (G : KernelGame ι) [Fintype ι] (σ : ∀ i, PMF (G.Strategy i))
    (who : ι) {C : ℝ} (hbd : ∀ ω, |G.utility ω who| ≤ C) :
    G.mixedExtension.eu σ who = expect (pmfPi σ) (fun s => G.eu s who) := by
  simp only [mixedExtension, eu]
  exact expect_bind_of_bounded (pmfPi σ) G.outcomeKernel (fun ω => G.utility ω who) hbd
omit [DecidableEq ι] in
theorem mixedExtension_eu (G : KernelGame ι) [Fintype ι] [Finite G.Outcome]
    (σ : ∀ i, PMF (G.Strategy i)) (who : ι) :
    G.mixedExtension.eu σ who = expect (pmfPi σ) (fun s => G.eu s who) := by
  obtain ⟨C, hC⟩ : BddAbove (Set.range fun ω => |G.utility ω who|) := Finite.bddAbove_range _
  exact G.mixedExtension_eu_of_bounded σ who (fun ω => hC ⟨ω, rfl⟩)
open Classical in
theorem mixedExtension_eu_update_of_bounded (G : KernelGame ι) [Fintype ι]
    (σ : ∀ i, PMF (G.Strategy i)) (who : ι) (τ : PMF (G.Strategy who)) {C : ℝ}
    (hbd : ∀ ω, |G.utility ω who| ≤ C) :
    G.mixedExtension.eu (Function.update σ who τ) who =
      expect τ (fun a => G.mixedExtension.eu (Function.update σ who (PMF.pure a)) who) := by
  change expect ((pmfPi (Function.update σ who τ)).bind G.outcomeKernel)
    (fun ω => G.utility ω who) = _
  rw [pmfPi_update_bind, PMF.bind_bind, expect_bind_of_bounded τ
    (fun a => (pmfPi (Function.update σ who (PMF.pure a))).bind G.outcomeKernel)
    (fun ω => G.utility ω who) hbd]
  apply tsum_congr; intro a
  rfl
open Classical in
theorem mixedExtension_eu_update (G : KernelGame ι) [Fintype ι] [Finite G.Outcome]
    (σ : ∀ i, PMF (G.Strategy i)) (who : ι) (τ : PMF (G.Strategy who)) :
    G.mixedExtension.eu (Function.update σ who τ) who =
      expect τ (fun a => G.mixedExtension.eu (Function.update σ who (PMF.pure a)) who) := by
  obtain ⟨C, hC⟩ : BddAbove (Set.range fun ω => |G.utility ω who|) := Finite.bddAbove_range _
  exact G.mixedExtension_eu_update_of_bounded σ who τ (fun ω => hC ⟨ω, rfl⟩)
end KernelGame
end GameTheory
end
end

-- lemmas and instances of later Mathlib versions, missing from the pinned one
section
namespace Convexity.StdSimplex
@[simp] theorem total_of_fintype {R X : Type*} [PartialOrder R] [Semiring R] [Fintype X]
    (w : StdSimplex R X) : ∑ i, w.weights i = 1 := by
  have := w.total
  rwa [Finsupp.sum_fintype _ _ (by simp)] at this
theorem range_toFun_comp_weights {R X : Type*} [PartialOrder R] [Semiring R] [Fintype X] :
    Set.range (fun t ↦ t.weights : StdSimplex R X → (X → R)) =
    (⋂ (i : X), { s | 0 ≤ s i }) ∩ { s | ∑ i, s i = 1 } := by
  ext s
  simp only [Set.mem_range, Set.mem_inter_iff, Set.mem_iInter, Set.mem_ofPred_eq]
  refine ⟨?_, ?_⟩
  · rintro ⟨s, rfl⟩
    exact ⟨s.weights_nonneg, s.total_of_fintype⟩
  · rintro ⟨h₁, h₂⟩
    refine ⟨⟨Finsupp.equivFunOnFinite.symm s, fun i => h₁ i, ?_⟩, ?_⟩
    · rw [Finsupp.sum_fintype _ _ (by simp)]
      simpa using h₂
    · ext i
      simp
noncomputable instance topologicalSpace (R : Type*) [TopologicalSpace R] [LE R] [AddCommMonoid R]
    [One R] (M : Type*) : TopologicalSpace (StdSimplex R M) :=
  .induced (fun t => (t.weights : M → R)) inferInstance
theorem continuous_weights_apply (R : Type*) [TopologicalSpace R] [LE R] [AddCommMonoid R] [One R]
    {M : Type*} (m : M) : Continuous (fun t : StdSimplex R M => t.weights m) :=
  (continuous_apply m).comp continuous_induced_dom
instance {R X : Type*} [PartialOrder R] [Semiring R] [IsStrictOrderedRing R] [Nonempty X] :
    Nonempty (StdSimplex R X) :=
  ⟨.single (Classical.arbitrary _)⟩
instance compactSpace (M : Type*) [Finite M] : CompactSpace (StdSimplex ℝ M) where
  isCompact_univ := by
    have := Fintype.ofFinite M
    rw [(Topology.IsInducing.induced (fun t : StdSimplex ℝ M => (t.weights : M → ℝ))).isCompact_iff,
      Set.image_univ, range_toFun_comp_weights]
    refine IsCompact.of_isClosed_subset (s := Set.Icc 0 1) isCompact_Icc
      ((isClosed_iInter fun i => isClosed_le continuous_const (continuous_apply i)).inter
        (isClosed_eq (continuous_finsetSum _ fun i _ => continuous_apply i) continuous_const)) ?_
    rintro s ⟨h₁, h₂⟩
    simp only [Set.mem_iInter, Set.mem_ofPred_eq] at h₁ h₂
    refine ⟨fun i => h₁ i, fun i => ?_⟩
    change s i ≤ 1
    rw [← h₂]
    exact Finset.single_le_sum (fun j _ => h₁ j) (Finset.mem_univ i)
end Convexity.StdSimplex
end

-- GameTheory/Math/Probability/Simplex.lean of https://github.com/elazarg/GameTheory (submodule of UniformEquilibrium)
section
section
noncomputable section
namespace GameTheory.Math.Probability
def simplexWeights (α : Type*) : Set (α → ℝ) :=
  Set.range (fun t ↦ t.weights : Convexity.StdSimplex ℝ α → α → ℝ)
variable {α : Type*}
theorem mem_simplexWeights [Fintype α] {x : α → ℝ} :
    x ∈ simplexWeights α ↔ (∀ a, 0 ≤ x a) ∧ ∑ a, x a = 1 := by
  unfold simplexWeights
  rw [Convexity.StdSimplex.range_toFun_comp_weights]
  simp only [Set.mem_inter_iff, Set.mem_iInter, Set.mem_ofPred_eq]
end GameTheory.Math.Probability
end
end
end

-- UniformEquilibrium: MathUE/Simplex.lean
section
open Finset BigOperators Matrix
variable {𝕜 : Type*} [Field 𝕜] [LinearOrder 𝕜] [IsStrictOrderedRing 𝕜]
variable {I : Type*} [Fintype I]
abbrev wsum (x : Convexity.StdSimplex 𝕜 I) (f : I → 𝕜) : 𝕜 :=
  x.weights ⬝ᵥ f
omit [IsStrictOrderedRing 𝕜] in
theorem wsum_const (x : Convexity.StdSimplex 𝕜 I) (c : 𝕜) :
    wsum x (fun _ => c) = c := by
  simp [wsum, dotProduct, ← Finset.sum_mul]
theorem zz2g (x : Convexity.StdSimplex 𝕜 I) {f g : I → 𝕜}
    (h : ∀ i, f i ≤ g i) : wsum x f ≤ wsum x g :=
  Finset.sum_le_sum fun i _ => mul_le_mul_of_nonneg_left (h i) (x.weights_nonneg i)
theorem wsum_pos (x : Convexity.StdSimplex 𝕜 I) {f : I → 𝕜}
    (hf : ∀ i, 0 < f i) : 0 < wsum x f := by
  obtain ⟨a, ha⟩ : ∃ a, 0 < x.weights a := by
    by_contra! hAll
    exact zero_ne_one ((Finset.sum_eq_zero fun i _ =>
      le_antisymm (hAll i) (x.weights_nonneg i)).symm.trans x.total_of_fintype)
  change 0 < ∑ b, x.weights b * f b
  exact Finset.sum_pos' (fun b _ => mul_nonneg (x.weights_nonneg b) (hf b).le)
    ⟨a, Finset.mem_univ _, mul_pos ha (hf a)⟩
omit [IsStrictOrderedRing 𝕜] in
theorem wsum_add (x : Convexity.StdSimplex 𝕜 I) (f g : I → 𝕜) :
    wsum x (f + g) = wsum x f + wsum x g := by
  simp [wsum, dotProduct, mul_add, Finset.sum_add_distrib]
omit [IsStrictOrderedRing 𝕜] in
theorem wsum_smul (x : Convexity.StdSimplex 𝕜 I) (c : 𝕜) (f : I → 𝕜) :
    wsum x (c • f) = c * wsum x f := by
  simp [wsum, dotProduct, Pi.smul_apply, smul_eq_mul, mul_left_comm, ← Finset.mul_sum]
noncomputable def Convexity.StdSimplex.mix (α : 𝕜) (hα₀ : 0 ≤ α) (hα₁ : α ≤ 1)
    (x y : Convexity.StdSimplex 𝕜 I) : Convexity.StdSimplex 𝕜 I :=
  Convexity.convexCombPair α (1 - α) hα₀ (sub_nonneg.mpr hα₁) (by ring) x y
omit [Fintype I] in
@[simp]
theorem Convexity.StdSimplex.mix_apply (α : 𝕜) (hα₀ : 0 ≤ α) (hα₁ : α ≤ 1)
    (x y : Convexity.StdSimplex 𝕜 I) (i : I) :
    (Convexity.StdSimplex.mix α hα₀ hα₁ x y).weights i =
      α * x.weights i + (1 - α) * y.weights i := by
  simp [Convexity.StdSimplex.mix, smul_eq_mul]
theorem wsum_mix (α : 𝕜) (hα₀ : 0 ≤ α) (hα₁ : α ≤ 1)
    (x y : Convexity.StdSimplex 𝕜 I) (f : I → 𝕜) :
    wsum (Convexity.StdSimplex.mix α hα₀ hα₁ x y) f =
      α * wsum x f + (1 - α) * wsum y f := by
  simp only [wsum, dotProduct, Convexity.StdSimplex.mix_apply]
  change (∑ i, (α * x.weights i + (1 - α) * y.weights i) * f i)
       = α * (∑ i, x.weights i * f i) + (1 - α) * (∑ i, y.weights i * f i)
  rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
  exact Finset.sum_congr rfl fun i _ => by ring
theorem linear_comb_gt_of_ge_gt (x y c : 𝕜) (H1 : c ≤ x) (H2 : c < y)
    {α : 𝕜} (hα₀ : 0 ≤ α) (hα₁ : α < 1) :
    c < α * x + (1 - α) * y := by
  nlinarith [mul_nonneg hα₀ (sub_nonneg.2 H1), mul_pos (sub_pos.2 hα₁) (sub_pos.2 H2)]
theorem mix_gt_of_gt_nbh (x y c : 𝕜) (H : c < x) :
    ∃ t : 𝕜, 0 < t ∧ t < 1 ∧ c < t * x + (1 - t) * y := by
  rcases (lt_or_ge y x).symm with hxy | hyx
  · exact ⟨1 / 2, by norm_num, by norm_num, by linarith⟩
  have hd : 0 < x - y := by linarith
  set a : 𝕜 := max ((c - y) / (x - y)) 0
  have ha1 : a < 1 := max_lt ((div_lt_one hd).mpr (by linarith)) one_pos
  have ha0 : 0 ≤ a := le_max_right _ _
  refine ⟨(a + 1) / 2, by linarith, by linarith, ?_⟩
  have := (div_lt_iff₀ hd).mp
    ((le_max_left ((c - y) / (x - y)) 0).trans_lt (by linarith : a < (a + 1) / 2))
  linarith
omit [IsStrictOrderedRing 𝕜] in
theorem wsum_wsum_comm {J : Type*} [Fintype J]
    (x : Convexity.StdSimplex 𝕜 I) (y : Convexity.StdSimplex 𝕜 J)
    (A : I → J → 𝕜) :
    wsum x (fun i => wsum y (A i)) = wsum y (fun j => wsum x (fun i => A i j)) := by
  simp only [wsum, dotProduct, Finset.mul_sum]
  rw [Finset.sum_comm]
  exact Finset.sum_congr rfl fun j _ => Finset.sum_congr rfl fun i _ => by ring
noncomputable abbrev Convexity.StdSimplex.pure [DecidableEq I]
    (i₀ : I) : Convexity.StdSimplex 𝕜 I :=
  Convexity.StdSimplex.single i₀
@[simp]
theorem wsum_pure_apply [DecidableEq I] (i₀ : I) (f : I → 𝕜) :
    wsum (Convexity.StdSimplex.pure (𝕜 := 𝕜) i₀) f = f i₀ := by
  simp [wsum, dotProduct, Convexity.StdSimplex.pure, Finsupp.single_apply]
theorem ge_iff_simplex_ge {f : I → 𝕜} {v : 𝕜} :
    (∀ i, v ≤ f i) ↔ ∀ x : Convexity.StdSimplex 𝕜 I, v ≤ wsum x f := by
  classical
  refine ⟨fun hi x => ?_, fun H i => ?_⟩
  · calc v = wsum x (fun _ => v) := (wsum_const x v).symm
      _ ≤ wsum x f := zz2g x hi
  · simpa using H (Convexity.StdSimplex.pure i)
theorem le_iff_simplex_le {f : I → 𝕜} {v : 𝕜} :
    (∀ i, f i ≤ v) ↔ ∀ x : Convexity.StdSimplex 𝕜 I, wsum x f ≤ v := by
  classical
  refine ⟨fun hi x => ?_, fun H i => ?_⟩
  · calc wsum x f ≤ wsum x (fun _ => v) := zz2g x hi
      _ = v := wsum_const x v
  · simpa using H (Convexity.StdSimplex.pure i)
section Topology
variable {I : Type*} [Fintype I]
omit [Fintype I] in
theorem Convexity.StdSimplex.continuous_coord (i : I) :
    Continuous fun x : Convexity.StdSimplex ℝ I => x.weights i :=
  Convexity.StdSimplex.continuous_weights_apply ℝ i
theorem wsum_continuous (f : I → ℝ) :
    Continuous fun x : Convexity.StdSimplex ℝ I => wsum x f :=
  continuous_finsetSum _ fun i _ =>
    (Convexity.StdSimplex.continuous_coord i).mul continuous_const
end Topology
end

-- UniformEquilibrium: MathUE/ProbabilityMassFunction/Simplex.lean
section
noncomputable section
open scoped BigOperators
namespace Math
namespace ProbabilityMassFunction
open GameTheory.Math.Probability
variable {α : Type*}
def toVector [Fintype α] (μ : PMF α) : α → ℝ :=
  fun a => (μ a).toReal
theorem toVector_mem_stdSimplex [Fintype α] (μ : PMF α) : toVector μ ∈ simplexWeights α :=
  mem_simplexWeights.2 ⟨fun _ => ENNReal.toReal_nonneg, Math.Probability.pmf_toReal_sum_one μ⟩
theorem zz36 (x : Convexity.StdSimplex ℝ α) :
    (x.weights : α → ℝ) ∈ simplexWeights α := by
  unfold simplexWeights
  exact ⟨x, rfl⟩
theorem toVector_injective [Fintype α] : Function.Injective (toVector : PMF α → α → ℝ) :=
  fun μ ν h => PMF.ext fun a => (ENNReal.toReal_eq_toReal_iff' (PMF.apply_ne_top μ a)
    (PMF.apply_ne_top ν a)).mp (congrFun h a)
def ofVector [Fintype α] (w : α → ℝ) (hw : w ∈ simplexWeights α) : PMF α :=
  ⟨fun a => ENNReal.ofReal (w a), by
    rw [mem_simplexWeights] at hw
    have hsum : ∑ a : α, ENNReal.ofReal (w a) = 1 := by
      rw [← ENNReal.ofReal_sum_of_nonneg (fun a _ => hw.1 a), hw.2]
      norm_num
    simpa [tsum_fintype, hsum] using (hasSum_fintype (fun a : α => ENNReal.ofReal (w a)))⟩
@[simp]
theorem ofVector_toReal [Fintype α] {w : α → ℝ} (hw : w ∈ simplexWeights α) (a : α) :
    ((ofVector w hw) a).toReal = w a :=
  ENNReal.toReal_ofReal ((mem_simplexWeights.mp hw).1 a)
theorem toVector_ofVector [Fintype α] {w : α → ℝ} (hw : w ∈ simplexWeights α) :
    toVector (ofVector w hw) = w :=
  funext (ofVector_toReal hw)
theorem ofVector_toVector [Fintype α] (μ : PMF α) :
    ofVector (toVector μ) (toVector_mem_stdSimplex μ) = μ :=
  toVector_injective (toVector_ofVector _)
def stdSimplexEquiv [Fintype α] : PMF α ≃ Convexity.StdSimplex ℝ α where
  toFun μ := {
    weights := Finsupp.equivFunOnFinite.symm (toVector μ)
    nonneg a := ENNReal.toReal_nonneg
    total := by
      rw [Finsupp.sum_fintype]
      · exact Math.Probability.pmf_toReal_sum_one μ
      · intro
        rfl }
  invFun x := ofVector x.weights (zz36 x)
  left_inv := ofVector_toVector
  right_inv x := by
    apply Convexity.StdSimplex.ext
    ext a
    exact ofVector_toReal (zz36 x) a
theorem zz0e [Fintype α] (x : Convexity.StdSimplex ℝ α)
    (f : α → ℝ) : Math.Probability.expect ((stdSimplexEquiv (α := α)).symm x) f = wsum x f := by
  rw [Math.Probability.zz0b]
  change (∑ a, ((ofVector x.weights (zz36 x)) a).toReal * f a) =
    ∑ a, x.weights a * f a
  simp only [ofVector_toReal]
end ProbabilityMassFunction
end Math
end
end

-- UniformEquilibrium: UniformEquilibrium/ProofView/Concepts/Stochastic/Equilibrium/Discounted/Fink.lean
section
noncomputable section
namespace GameTheory
namespace StochasticGame
open Filter
open _root_.Math.Probability Math.PMFProduct
open Math.ProbabilityMassFunction
variable {ι : Type}
abbrev StationaryMixedProfile (G : StochasticGame ι) : Type := (s : G.State) → ∀ i, PMF (G.Act i)
def discountedAuxPayoff (G : StochasticGame ι) (β : ℝ) (V : G.State → Payoff ι) (s : G.State)
    (a : G.JointAct) (who : ι) : ℝ :=
  (1 - β) * G.stagePayoff s a who + β * expect (G.transition s a) (fun s' => V s' who)
def discountedAuxEU (G : StochasticGame ι) [Fintype ι] (β : ℝ) (V : G.State → Payoff ι)
    (s : G.State) (m : ∀ i, PMF (G.Act i)) (who : ι) : ℝ :=
  expect (pmfPi m) (fun a => G.discountedAuxPayoff β V s a who)
abbrev discountedAuxGame (G : StochasticGame ι) (β : ℝ) (V : G.State → Payoff ι) (s : G.State) :
    KernelGame ι :=
  KernelGame.ofPureEU G.Act (G.discountedAuxPayoff β V s)
theorem mixedExtension_eu_discountedAuxGame (G : StochasticGame ι) [Fintype ι] [Finite G.State]
    [∀ i, Finite (G.Act i)] (β : ℝ) (V : G.State → Payoff ι) (s : G.State) (m : ∀ i, PMF (G.Act i))
    (who : ι) : (G.discountedAuxGame β V s).mixedExtension.eu m who =
      G.discountedAuxEU β V s m who := by
  have _ : Finite (G.discountedAuxGame β V s).Outcome := inferInstanceAs (Finite G.JointAct)
  rw [KernelGame.mixedExtension_eu]
  simp [discountedAuxGame, discountedAuxEU, KernelGame.eu_ofPureEU]
theorem zz1k (G : StochasticGame ι) [Fintype ι] [Finite G.State]
    [∀ i, Finite (G.Act i)] (β : ℝ) (V : G.State → Payoff ι) (s : G.State) (m : ∀ i, PMF (G.Act i))
    (who : ι) : G.discountedAuxEU β V s m who =
      (1 - β) * expect (pmfPi m) (fun a => G.stagePayoff s a who) +
        β * expect (pmfPi m) (fun a => expect (G.transition s a) (fun s' => V s' who)) := by
  unfold discountedAuxEU discountedAuxPayoff
  rw [expect_add, zz01, zz01]
def IsDiscountedAuxNash (G : StochasticGame ι) [Fintype ι] [DecidableEq ι] (β : ℝ)
    (V : G.State → Payoff ι) (x : G.StationaryMixedProfile) : Prop :=
  ∀ (s : G.State) (who : ι) (d : PMF (G.Act who)),
    G.discountedAuxEU β V s (Function.update (x s) who d) who ≤ G.discountedAuxEU β V s (x s) who
def IsDiscountedStationaryBellmanEq (G : StochasticGame ι) [Fintype ι] [DecidableEq ι] (β : ℝ)
    (x : G.StationaryMixedProfile) (V : G.State → Payoff ι) : Prop :=
  G.IsDiscountedAuxNash β V x ∧
    ∀ (s : G.State) (who : ι), G.discountedAuxEU β V s (x s) who = V s who
end StochasticGame
end GameTheory
end
end

-- UniformEquilibrium: MathUE/Minimax/MinimaxLoomis.lean
section
open Finset BigOperators
namespace MinimaxLoomis
variable {I J : Type*} [Fintype I] [Fintype J] [Nonempty I] [Nonempty J]
noncomputable def E (A : I → J → ℝ) (x : Convexity.StdSimplex ℝ I)
    (y : Convexity.StdSimplex ℝ J) : ℝ :=
  wsum x (fun i => wsum y (A i))
noncomputable def lam.aux (A : I → J → ℝ) (x : Convexity.StdSimplex ℝ I) : ℝ :=
  Finset.inf' Finset.univ Finset.univ_nonempty (fun j => wsum x (fun i => A i j))
noncomputable def lam0 (A : I → J → ℝ) : ℝ := iSup (lam.aux A)
omit [Nonempty I] in
theorem lam.aux.continuous (A : I → J → ℝ) : Continuous (lam.aux A) :=
  Continuous.finset_inf'_apply univ_nonempty fun j _ => wsum_continuous fun i => A i j
theorem lam.aux.le_lam0 (A : I → J → ℝ) (x : Convexity.StdSimplex ℝ I) :
    lam.aux A x ≤ lam0 A := by
  obtain ⟨j⟩ := ‹Nonempty J›
  have h : ∀ i, A i j ≤ univ.sup' univ_nonempty fun i => A i j := fun i =>
    le_sup' (fun i => A i j) (mem_univ i)
  exact le_ciSup ⟨_, Set.forall_mem_range.2 fun x =>
    (inf'_le (fun j => wsum x fun i => A i j) (mem_univ j)).trans
      ((zz2g x h).trans (wsum_const x _).le)⟩ x
theorem exists_xx_lam0 (A : I → J → ℝ) :
    ∃ xx : Convexity.StdSimplex ℝ I, ∀ j, lam0 A ≤ wsum xx (fun i => A i j) := by
  obtain ⟨xx, -, h⟩ := isCompact_univ.exists_isMaxOn (β := Convexity.StdSimplex ℝ I)
    Set.univ_nonempty (lam.aux.continuous A).continuousOn
  exact ⟨xx, fun j => (ciSup_le fun y => isMaxOn_iff.1 h y (Set.mem_univ _)).trans
    (inf'_le _ (mem_univ j))⟩
noncomputable def mu.aux (A : I → J → ℝ) (y : Convexity.StdSimplex ℝ J) : ℝ :=
  Finset.sup' Finset.univ Finset.univ_nonempty (fun i => wsum y (fun j => A i j))
noncomputable def mu0 (A : I → J → ℝ) : ℝ := iInf (mu.aux A)
omit [Nonempty J] in
theorem mu.aux.continuous (A : I → J → ℝ) : Continuous (mu.aux A) :=
  Continuous.finset_sup'_apply univ_nonempty fun i _ => wsum_continuous fun j => A i j
theorem mu.aux.ge_mu0 (A : I → J → ℝ) (y : Convexity.StdSimplex ℝ J) :
    mu0 A ≤ mu.aux A y := by
  obtain ⟨i⟩ := ‹Nonempty I›
  have h : ∀ j, univ.inf' univ_nonempty (fun j => A i j) ≤ A i j := fun j =>
    inf'_le (fun j => A i j) (mem_univ j)
  exact ciInf_le ⟨_, Set.forall_mem_range.2 fun y => ((wsum_const y _).ge.trans
    (zz2g y h)).trans (le_sup' (fun i => wsum y (fun j => A i j)) (mem_univ i))⟩ y
theorem exists_yy_mu0 (A : I → J → ℝ) :
    ∃ yy : Convexity.StdSimplex ℝ J, ∀ i, wsum yy (fun j => A i j) ≤ mu0 A := by
  obtain ⟨yy, -, h⟩ := isCompact_univ.exists_isMinOn (β := Convexity.StdSimplex ℝ J)
    Set.univ_nonempty (mu.aux.continuous A).continuousOn
  exact ⟨yy, fun i => (le_sup' (fun i => wsum yy (fun j => A i j)) (mem_univ i)).trans
    (le_ciInf fun z => isMinOn_iff.1 h z (Set.mem_univ _))⟩
theorem lam0_le_mu0 (A : I → J → ℝ) : lam0 A ≤ mu0 A := by
  obtain ⟨xx, Hxx⟩ := exists_xx_lam0 A
  obtain ⟨yy, Hyy⟩ := exists_yy_mu0 A
  exact (ge_iff_simplex_ge.mp Hxx yy).trans
    ((wsum_wsum_comm xx yy A).ge.trans (le_iff_simplex_le.mp Hyy xx))
omit [Nonempty J] in
theorem sum_split_at [DecidableEq J] (j₀ : J) (f : J → ℝ) :
    ∑ j : J, f j = f j₀ + ∑ j' : {j : J // j ≠ j₀}, f j'.val :=
  Fintype.sum_eq_add_sum_subtype_ne f j₀
noncomputable def extendDropColumn [DecidableEq J] (j₀ : J)
    (y' : Convexity.StdSimplex ℝ {j : J // j ≠ j₀}) :
    Convexity.StdSimplex ℝ J := by
  refine ⟨Finsupp.equivFunOnFinite.symm
    (fun j => if h : j = j₀ then 0 else y'.weights ⟨j, h⟩), ?_, ?_⟩
  · intro j
    change 0 ≤ if h : j = j₀ then 0 else y'.weights ⟨j, h⟩
    by_cases h : j = j₀
    · simp [h]
    · simp only [h, ↓reduceDIte]
      exact y'.weights_nonneg ⟨j, h⟩
  · rw [Finsupp.equivFunOnFinite_symm_sum, sum_split_at j₀]
    have h0 :
        (if h : (j₀ : J) = j₀ then (0 : ℝ) else y'.weights ⟨j₀, h⟩) = 0 := by
      simp
    rw [h0, zero_add]
    have : ∀ j' : {j : J // j ≠ j₀},
        (if h : j'.val = j₀ then (0 : ℝ) else y'.weights ⟨j'.val, h⟩) =
          y'.weights j' := by
      intro j'; simp [j'.property]
    simp_rw [this]
    exact y'.total_of_fintype
noncomputable def extendDropRow [DecidableEq I] (i₀ : I)
    (x' : Convexity.StdSimplex ℝ {i : I // i ≠ i₀}) :
    Convexity.StdSimplex ℝ I :=
  extendDropColumn (J := I) i₀ x'
omit [Nonempty J] in
theorem wsum_extendDropColumn [DecidableEq J] (j₀ : J)
    (y' : Convexity.StdSimplex ℝ {j : J // j ≠ j₀}) (f : J → ℝ) :
    wsum (extendDropColumn j₀ y') f = ∑ j' : {j : J // j ≠ j₀}, y'.weights j' * f j'.val := by
  change (∑ j, (if h : j = j₀ then (0 : ℝ) else y'.weights ⟨j, h⟩) * f j) = _
  rw [sum_split_at j₀, dif_pos rfl, zero_mul, zero_add]
  exact sum_congr rfl fun j' _ => by simp [j'.2]
omit [Nonempty I] in
theorem wsum_extendDropRow [DecidableEq I] (i₀ : I)
    (x' : Convexity.StdSimplex ℝ {i : I // i ≠ i₀}) (f : I → ℝ) :
    wsum (extendDropRow i₀ x') f = ∑ i' : {i : I // i ≠ i₀}, x'.weights i' * f i'.val :=
  wsum_extendDropColumn (J := I) i₀ x' f
omit [Nonempty I] in
theorem lam.aux_le_of_entrywise_le {A B : I → J → ℝ} {δ : ℝ}
    (h : ∀ i j, A i j ≤ B i j + δ) (x : Convexity.StdSimplex ℝ I) :
    lam.aux A x ≤ lam.aux B x + δ := by
  obtain ⟨j, -, hj⟩ := exists_mem_eq_inf' univ_nonempty fun j => wsum x fun i => B i j
  calc lam.aux A x ≤ wsum x fun i => A i j := inf'_le _ (mem_univ j)
    _ ≤ wsum x ((fun i => B i j) + fun _ => δ) := zz2g x fun i => h i j
    _ = lam.aux B x + δ := by rw [wsum_add, wsum_const, lam.aux, hj]
theorem lam0_le_of_entrywise_le {A B : I → J → ℝ} {δ : ℝ} (h : ∀ i j, A i j ≤ B i j + δ) :
    lam0 A ≤ lam0 B + δ :=
  ciSup_le fun x => (lam.aux_le_of_entrywise_le h x).trans
    (add_le_add (lam.aux.le_lam0 B x) le_rfl)
omit [Nonempty I] in
theorem lam.aux_zero (x : Convexity.StdSimplex ℝ I) :
    lam.aux (J := J) (fun _ _ => (0 : ℝ)) x = 0 := by
  simp [lam.aux]
theorem lam0_zero : lam0 (I := I) (J := J) (fun _ _ => (0 : ℝ)) = 0 := by
  rw [lam0, show lam.aux (I := I) (J := J) (fun _ _ => (0 : ℝ)) = fun _ => 0 from
    funext lam.aux_zero, ciSup_const]
theorem zz2q {A B : I → J → ℝ} {δ : ℝ}
    (h : ∀ i j, |A i j - B i j| ≤ δ) : |lam0 A - lam0 B| ≤ δ := by
  have h1 := lam0_le_of_entrywise_le (A := A) (B := B) (δ := δ) fun i j => by
    linarith [(abs_le.mp (h i j)).2]
  have h2 := lam0_le_of_entrywise_le (A := B) (B := A) (δ := δ) fun i j => by
    linarith [(abs_le.mp (h i j)).1]
  exact abs_sub_le_iff.2 ⟨by linarith, by linarith⟩
theorem abs_lam0_le {A : I → J → ℝ} {C : ℝ} (h : ∀ i j, |A i j| ≤ C) : |lam0 A| ≤ C := by
  simpa [lam0_zero] using zz2q (A := A) (B := fun _ _ => 0)
    (by simpa using h)
end MinimaxLoomis
end

-- UniformEquilibrium: MathUE/Minimax/Loomis.lean
section
open Finset BigOperators Convexity MinimaxLoomis
namespace Loomis
variable {I J : Type*} [Fintype I] [Fintype J] [Nonempty I] [Nonempty J]
def IsPositive (B : I → J → ℝ) : Prop := ∀ i j, 0 < B i j
noncomputable def xA (A : I → J → ℝ) (x : StdSimplex ℝ I) (j : J) : ℝ := wsum x (fun i => A i j)
noncomputable def xB (B : I → J → ℝ) (x : StdSimplex ℝ I) (j : J) : ℝ := wsum x (fun i => B i j)
noncomputable def Ay (A : I → J → ℝ) (y : StdSimplex ℝ J) (i : I) : ℝ := wsum y (fun j => A i j)
noncomputable def By (B : I → J → ℝ) (y : StdSimplex ℝ J) (i : I) : ℝ := wsum y (fun j => B i j)
omit [Fintype J] [Nonempty I] [Nonempty J] in
theorem xB_pos {B : I → J → ℝ} (hB : IsPositive B) (x : StdSimplex ℝ I) (j : J) :
    0 < xB B x j :=
  wsum_pos x (hB · j)
omit [Fintype I] [Nonempty I] [Nonempty J] in
theorem By_pos {B : I → J → ℝ} (hB : IsPositive B) (y : StdSimplex ℝ J) (i : I) :
    0 < By B y i :=
  wsum_pos y (hB i)
noncomputable def colRatio (A B : I → J → ℝ) (x : StdSimplex ℝ I) (j : J) : ℝ :=
  xA A x j / xB B x j
noncomputable def rowRatio (A B : I → J → ℝ) (y : StdSimplex ℝ J) (i : I) : ℝ :=
  Ay A y i / By B y i
noncomputable def lamB.aux (A B : I → J → ℝ) (x : StdSimplex ℝ I) : ℝ :=
  Finset.inf' Finset.univ Finset.univ_nonempty (fun j => colRatio A B x j)
noncomputable def muB.aux (A B : I → J → ℝ) (y : StdSimplex ℝ J) : ℝ :=
  Finset.sup' Finset.univ Finset.univ_nonempty (fun i => rowRatio A B y i)
noncomputable def lamB0 (A B : I → J → ℝ) : ℝ := iSup (lamB.aux A B)
noncomputable def muB0 (A B : I → J → ℝ) : ℝ := iInf (muB.aux A B)
omit [Nonempty I] in
theorem lamB.aux.continuous {A B : I → J → ℝ} (hB : IsPositive B) :
    Continuous (lamB.aux A B) :=
  .finset_inf'_apply _ fun j _ =>
    (wsum_continuous _).div (wsum_continuous _) fun x => (xB_pos hB x j).ne'
omit [Nonempty J] in
theorem muB.aux.continuous {A B : I → J → ℝ} (hB : IsPositive B) :
    Continuous (muB.aux A B) :=
  .finset_sup'_apply _ fun i _ =>
    (wsum_continuous _).div (wsum_continuous _) fun y => (By_pos hB y i).ne'
omit [Nonempty I] in
theorem lamB.aux.le_lamB0 {A B : I → J → ℝ} (hB : IsPositive B) (x : StdSimplex ℝ I) :
    lamB.aux A B x ≤ lamB0 A B :=
  le_ciSup (isCompact_range (lamB.aux.continuous hB)).bddAbove x
omit [Nonempty J] in
theorem muB.aux.ge_muB0 {A B : I → J → ℝ} (hB : IsPositive B) (y : StdSimplex ℝ J) :
    muB0 A B ≤ muB.aux A B y :=
  ciInf_le (isCompact_range (muB.aux.continuous hB)).bddBelow y
theorem exists_xx_lamB0 (A B : I → J → ℝ) (hB : IsPositive B) :
    ∃ xx : StdSimplex ℝ I, ∀ j, lamB0 A B * xB B xx j ≤ xA A xx j := by
  obtain ⟨x, h⟩ := (lamB.aux.continuous (A := A) hB).exists_forall_ge (by simp)
  exact ⟨x, fun j => (le_div_iff₀ (xB_pos hB x j)).1 ((ciSup_le h).trans (inf'_le _ (mem_univ j)))⟩
theorem exists_yy_muB0 (A B : I → J → ℝ) (hB : IsPositive B) :
    ∃ yy : StdSimplex ℝ J, ∀ i, Ay A yy i ≤ muB0 A B * By B yy i := by
  obtain ⟨y, h⟩ := (muB.aux.continuous (A := A) hB).exists_forall_le (by simp)
  exact ⟨y, fun i => (div_le_iff₀ (By_pos hB y i)).1
    ((le_sup' (fun i => rowRatio A B y i) (mem_univ i)).trans (le_ciInf h))⟩
private noncomputable def colOffset (A B : I → J → ℝ) (lam : ℝ)
    (x : StdSimplex ℝ I) (j : J) : ℝ :=
  xA A x j - lam * xB B x j
private noncomputable def rowOffset (A B : I → J → ℝ) (mu : ℝ)
    (y : StdSimplex ℝ J) (i : I) : ℝ :=
  mu * By B y i - Ay A y i
omit [Nonempty I] [Nonempty J] in
private theorem pairL (A B : I → J → ℝ) (x : StdSimplex ℝ I) (y : StdSimplex ℝ J) (l m : ℝ) :
    wsum y (colOffset A B l x) + wsum x (rowOffset A B m y) = (m - l) * wsum x (By B y) := by
  have hA : wsum x (Ay A y) = wsum y (xA A x) := wsum_wsum_comm x y A
  have hB : wsum x (By B y) = wsum y (xB B x) := wsum_wsum_comm x y B
  change wsum y (xA A x - l • xB B x) + wsum x (m • By B y - Ay A y) = _
  simp only [dotProduct_sub, dotProduct_smul, smul_eq_mul]
  linear_combination l * hB - hA
theorem lamB0_le_muB0 (A B : I → J → ℝ) (hB : IsPositive B) : lamB0 A B ≤ muB0 A B := by
  obtain ⟨x, hx⟩ := exists_xx_lamB0 A B hB
  obtain ⟨y, hy⟩ := exists_yy_muB0 A B hB
  nlinarith [pairL A B x y (lamB0 A B) (muB0 A B), wsum_pos x (By_pos hB y), wsum_const x 0,
    wsum_const y 0, zz2g y (g := colOffset A B _ x) fun j => sub_nonneg.2 (hx j),
    zz2g x (g := rowOffset A B _ y) fun i => sub_nonneg.2 (hy i)]
omit [Fintype J] [Nonempty I] [Nonempty J] in
private theorem colOffset_mix {A B : I → J → ℝ} {lam : ℝ} {x y : StdSimplex ℝ I} {t : ℝ}
    {ht₀ : 0 ≤ t} {ht₁ : t ≤ 1} {j : J} : colOffset A B lam (StdSimplex.mix t ht₀ ht₁ x y) j =
      t * colOffset A B lam x j + (1 - t) * colOffset A B lam y j := by
  simp only [colOffset, xA, xB, wsum_mix]; ring
omit [Fintype I] [Nonempty I] [Nonempty J] in
private theorem rowOffset_mix {A B : I → J → ℝ} {mu : ℝ} {x y : StdSimplex ℝ J} {t : ℝ}
    {ht₀ : 0 ≤ t} {ht₁ : t ≤ 1} {i : I} : rowOffset A B mu (StdSimplex.mix t ht₀ ht₁ x y) i =
      t * rowOffset A B mu x i + (1 - t) * rowOffset A B mu y i := by
  simp only [rowOffset, Ay, By, wsum_mix]; ring
omit [Nonempty I] in
private theorem gtL {A B : I → J → ℝ} (hB : IsPositive B) {lam : ℝ} {x : StdSimplex ℝ I}
    (H : ∀ j, 0 < colOffset A B lam x j) : lam < lamB.aux A B x :=
  (lt_inf'_iff _).2 fun j _ => (lt_div_iff₀ (xB_pos hB x j)).2 (sub_pos.1 (H j))
omit [Nonempty J] in
private theorem ltL {A B : I → J → ℝ} (hB : IsPositive B) {mu : ℝ} {y : StdSimplex ℝ J}
    (H : ∀ i, 0 < rowOffset A B mu y i) : muB.aux A B y < mu :=
  (sup'_lt_iff _).2 fun i _ => (div_lt_iff₀ (By_pos hB y i)).2 (sub_pos.1 (H i))
private noncomputable def dropCol [DecidableEq J] (A : I → J → ℝ) (j₀ : J) :
    I → {j : J // j ≠ j₀} → ℝ :=
  fun i j' => A i j'.val
private noncomputable def dropRow [DecidableEq I] (A : I → J → ℝ) (i₀ : I) :
    {i : I // i ≠ i₀} → J → ℝ :=
  fun i' j => A i'.val j
theorem loomis_value_eq (A B : I → J → ℝ) (hB : IsPositive B) : lamB0 A B = muB0 A B := by
  obtain ⟨n, hn⟩ : ∃ n, Fintype.card I + Fintype.card J = n := ⟨_, rfl⟩
  induction n using Nat.strong_induction_on generalizing I J with | _ n IH => ?_
  classical
  refine eq_of_le_of_not_lt (lamB0_le_muB0 A B hB) fun hlt => ?_
  obtain ⟨x, hx⟩ := exists_xx_lamB0 A B hB
  obtain ⟨y, hy⟩ := exists_yy_muB0 A B hB
  obtain ⟨j₀, h₀⟩ | ⟨i₀, h₀⟩ :
      (∃ j, 0 < colOffset A B (lamB0 A B) x j) ∨ ∃ i, 0 < rowOffset A B (muB0 A B) y i := by
    by_contra! h
    nlinarith [pairL A B x y (lamB0 A B) (muB0 A B), zz2g y h.1, zz2g x h.2,
      mul_pos (sub_pos.2 hlt) (wsum_pos x (By_pos hB y)), wsum_const x 0, wsum_const y 0]
  · by_cases hJ : ∀ j, j = j₀
    · exact (lamB.aux.le_lamB0 (A := A) hB x).not_gt (gtL hB fun j => hJ j ▸ h₀)
    obtain ⟨j, hj⟩ := not_forall.1 hJ
    have : Nonempty {j // j ≠ j₀} := ⟨⟨j, hj⟩⟩
    have hB' : IsPositive (dropCol B j₀) := fun i j => hB i j
    have e := IH _ (by
      have : Fintype.card {j // j ≠ j₀} < Fintype.card J :=
        Fintype.card_subtype_lt (x := j₀) (by simp)
      omega) (dropCol A j₀) _ hB' rfl
    have hl : muB0 A B ≤ muB0 (dropCol A j₀) (dropCol B j₀) := le_ciInf fun y' =>
      (muB.aux.ge_muB0 hB (extendDropColumn j₀ y')).trans_eq
        (by simp only [muB.aux, rowRatio, Ay, By, wsum_extendDropColumn]; rfl)
    replace hl := hlt.trans_le (hl.trans_eq e.symm)
    obtain ⟨x', hx'⟩ := exists_xx_lamB0 (dropCol A j₀) _ hB'
    obtain ⟨t, ht0, ht1, ht⟩ := mix_gt_of_gt_nbh _ (colOffset A B (lamB0 A B) x' j₀) _ h₀
    refine (lamB.aux.le_lamB0 (A := A) hB (x.mix t ht0.le ht1.le x')).not_gt (gtL hB fun j => ?_)
    rw [colOffset_mix]
    by_cases hj : j = j₀
    · exact hj ▸ ht
    exact linear_comb_gt_of_ge_gt _ _ _ (sub_nonneg.2 (hx j))
      (sub_pos.2 ((mul_lt_mul_of_pos_right hl (xB_pos hB x' j)).trans_le (hx' ⟨j, hj⟩))) ht0.le ht1
  · by_cases hI : ∀ i, i = i₀
    · exact (muB.aux.ge_muB0 (A := A) hB y).not_gt (ltL hB fun i => hI i ▸ h₀)
    obtain ⟨i, hi⟩ := not_forall.1 hI
    have : Nonempty {i // i ≠ i₀} := ⟨⟨i, hi⟩⟩
    have hB' : IsPositive (dropRow B i₀) := fun i j => hB i j
    have e := IH _ (by
      have : Fintype.card {i // i ≠ i₀} < Fintype.card I :=
        Fintype.card_subtype_lt (x := i₀) (by simp)
      omega) (dropRow A i₀) _ hB' rfl
    have hl : lamB0 (dropRow A i₀) (dropRow B i₀) ≤ lamB0 A B := ciSup_le fun x' =>
      (lamB.aux.le_lamB0 hB (extendDropRow i₀ x')).trans_eq'
        (by simp only [lamB.aux, colRatio, xA, xB, wsum_extendDropRow]; rfl)
    replace hl := (e.symm.trans_le hl).trans_lt hlt
    obtain ⟨y', hy'⟩ := exists_yy_muB0 (dropRow A i₀) _ hB'
    obtain ⟨t, ht0, ht1, ht⟩ := mix_gt_of_gt_nbh _ (rowOffset A B (muB0 A B) y' i₀) _ h₀
    refine (muB.aux.ge_muB0 (A := A) hB (y.mix t ht0.le ht1.le y')).not_gt (ltL hB fun i => ?_)
    rw [rowOffset_mix]
    by_cases hi : i = i₀
    · exact hi ▸ ht
    exact linear_comb_gt_of_ge_gt _ _ _ (sub_nonneg.2 (hy i))
      (sub_pos.2 ((hy' ⟨i, hi⟩).trans_lt (mul_lt_mul_of_pos_right hl (By_pos hB y' i)))) ht0.le ht1
theorem minmax_from_general (A : I → J → ℝ) : lam0 A = mu0 A := by
  have h1 : lamB.aux A (fun _ _ => 1) = lam.aux A := funext fun x => by
    simp [lamB.aux, lam.aux, colRatio, xA, xB, wsum_const]
  have h2 : muB.aux A (fun _ _ => 1) = mu.aux A := funext fun y => by
    simp [muB.aux, mu.aux, rowRatio, Ay, By, wsum_const]
  have := loomis_value_eq A (fun _ _ => 1) fun _ _ => one_pos
  rwa [lamB0, muB0, h1, h2] at this
end Loomis
end

-- UniformEquilibrium: MathUE/ShapleyOperator.lean
section
namespace Math
namespace ShapleyOperator
open _root_.Math.Probability MinimaxLoomis
open scoped NNReal
variable {S I J : Type*} [Fintype S] [Fintype I] [Fintype J]
  [Nonempty I] [Nonempty J]
noncomputable def shapleyOperator (u : S → I → J → ℝ)
    (q : S → I → J → PMF S) (β : ℝ) (v : S → ℝ) : S → ℝ :=
  fun s => lam0 (fun i j => u s i j + β * expect (q s i j) v)
theorem abs_shapleyOperator_sub_le (u : S → I → J → ℝ) (q : S → I → J → PMF S) {β : ℝ}
    (hβ0 : 0 ≤ β) (v w : S → ℝ) (s : S) :
    |shapleyOperator u q β v s - shapleyOperator u q β w s| ≤ β * dist v w := by
  refine zz2q fun i j => ?_
  rw [add_sub_add_left_eq_sub, ← mul_sub, abs_mul, abs_of_nonneg hβ0, ← expect_sub]
  refine mul_le_mul_of_nonneg_left (zz06 _ _ fun s' => ?_) hβ0
  rw [← Real.dist_eq]
  exact dist_le_pi_dist v w s'
theorem lipschitzWith_shapleyOperator (u : S → I → J → ℝ) (q : S → I → J → PMF S) (β : ℝ≥0) :
    LipschitzWith β (shapleyOperator u q (β : ℝ)) := by
  refine LipschitzWith.of_dist_le_mul fun v w => (dist_pi_le_iff (by positivity)).2 fun s => ?_
  rw [Real.dist_eq]
  exact abs_shapleyOperator_sub_le u q β.coe_nonneg v w s
theorem zz1o (u : S → I → J → ℝ) (q : S → I → J → PMF S) {β : ℝ≥0}
    (hβ : β < 1) : ContractingWith β (shapleyOperator u q (β : ℝ)) :=
  ⟨hβ, lipschitzWith_shapleyOperator u q β⟩
omit [Fintype S] in
theorem existsUnique_fixedPoint_shapleyOperator [Finite S] (u : S → I → J → ℝ)
    (q : S → I → J → PMF S) {β : ℝ≥0} (hβ : β < 1) :
    ∃! v : S → ℝ, shapleyOperator u q (β : ℝ) v = v := by
  let : Fintype S := Fintype.ofFinite S
  have hc := zz1o u q hβ
  exact ⟨_, hc.fixedPoint_isFixedPt, fun v hv => hc.fixedPoint_unique hv⟩
noncomputable def discountedValue (u : S → I → J → ℝ) (q : S → I → J → PMF S) {β : ℝ≥0}
    (hβ : β < 1) : S → ℝ :=
  ContractingWith.fixedPoint (shapleyOperator u q (β : ℝ)) (zz1o u q hβ)
theorem zz48 (u : S → I → J → ℝ) (q : S → I → J → PMF S) {β : ℝ≥0}
    (hβ : β < 1) : shapleyOperator u q (β : ℝ) (discountedValue u q hβ) = discountedValue u q hβ :=
  (zz1o u q hβ).fixedPoint_isFixedPt
theorem discountedValue_eq_lam0 (u : S → I → J → ℝ) (q : S → I → J → PMF S) {β : ℝ≥0}
    (hβ : β < 1) (s : S) : discountedValue u q hβ s =
      lam0 (fun i j => u s i j + (β : ℝ) * expect (q s i j) (discountedValue u q hβ)) :=
  (congrFun (zz48 u q hβ) s).symm
theorem zz30 (u : S → I → J → ℝ) (q : S → I → J → PMF S)
    {β : ℝ≥0} (hβ : β < 1) (s : S) : ∃ xx : Convexity.StdSimplex ℝ I, ∀ j : J,
      discountedValue u q hβ s ≤
        wsum xx (fun i => u s i j + (β : ℝ) * expect (q s i j) (discountedValue u q hβ)) := by
  obtain ⟨xx, hxx⟩ := exists_xx_lam0 fun i j =>
    u s i j + (β : ℝ) * expect (q s i j) (discountedValue u q hβ)
  exact ⟨xx, fun j => (discountedValue_eq_lam0 u q hβ s).trans_le (hxx j)⟩
theorem zz31 (u : S → I → J → ℝ) (q : S → I → J → PMF S)
    {β : ℝ≥0} (hβ : β < 1) (s : S) : ∃ yy : Convexity.StdSimplex ℝ J, ∀ i : I,
      wsum yy (fun j => u s i j + (β : ℝ) * expect (q s i j) (discountedValue u q hβ)) ≤
        discountedValue u q hβ s := by
  obtain ⟨yy, hyy⟩ := exists_yy_mu0 fun i j =>
    u s i j + (β : ℝ) * expect (q s i j) (discountedValue u q hβ)
  exact ⟨yy, fun i => (hyy i).trans_eq
    ((discountedValue_eq_lam0 u q hβ s).trans (Loomis.minmax_from_general _)).symm⟩
theorem abs_discountedValue_le (u : S → I → J → ℝ) (q : S → I → J → PMF S)
    {β : ℝ≥0} (hβ : β < 1) {U : ℝ} (hU : ∀ s i j, |u s i j| ≤ U) (s : S) :
    |discountedValue u q hβ s| ≤ U / (1 - (β : ℝ)) := by
  set v := discountedValue u q hβ
  have hβ1 : (β : ℝ) < 1 := by exact_mod_cast hβ
  have hU0 : 0 ≤ U :=
    (abs_nonneg _).trans (hU s (Classical.arbitrary I) (Classical.arbitrary J))
  have hnorm : ‖v‖ ≤ U + (β : ℝ) * ‖v‖ := by
    refine (pi_norm_le_iff_of_nonneg (add_nonneg hU0 (by positivity))).2 fun s' => ?_
    rw [Real.norm_eq_abs, show v s' = lam0 _ from discountedValue_eq_lam0 u q hβ s']
    refine abs_lam0_le fun i j => (abs_add_le _ _).trans (add_le_add (hU s' i j) ?_)
    rw [abs_mul, abs_of_nonneg β.coe_nonneg]
    refine mul_le_mul_of_nonneg_left (zz06 _ _ fun s'' => ?_) β.coe_nonneg
    rw [← Real.norm_eq_abs]
    exact norm_le_pi_norm v s''
  have hvs : |v s| ≤ ‖v‖ := by
    rw [← Real.norm_eq_abs]
    exact norm_le_pi_norm v s
  exact hvs.trans ((le_div_iff₀ (by linarith)).2 (by nlinarith))
end ShapleyOperator
end Math
namespace MinimaxLoomis
open Filter Topology
theorem hasDerivAt_value_of_continuous_saddles
    {I J : Type*} [Fintype I] [Fintype J]
    {A : ℝ → I → J → ℝ} {A' : I → J → ℝ} {u : ℝ → ℝ} {l : ℝ}
    {x : ℝ → Convexity.StdSimplex ℝ I} {y : ℝ → Convexity.StdSimplex ℝ J}
    (hA : ∀ i j, HasDerivAt (fun t => A t i j) (A' i j) l)
    (hx : ∀ i, ContinuousAt (fun t => (x t).weights i) l)
    (hy : ∀ j, ContinuousAt (fun t => (y t).weights j) l)
    (hsaddle : ∀ᶠ t in 𝓝 l, (∀ z, E (A t) z (y t) ≤ u t) ∧
      (∀ z, u t ≤ E (A t) (x t) z)) :
    HasDerivAt u (E A' (x l) (y l)) l := by
  let S := fun t i j => slope (fun r => A r i j) l t
  let low := fun t => E (S t) (x l) (y t)
  let high := fun t => E (S t) (x t) (y l)
  let F := 𝓝[≠] l
  have hlow : Tendsto low F (𝓝 (E A' (x l) (y l))) := by
    apply tendsto_finsetSum
    intro i _
    apply tendsto_const_nhds.mul
    apply tendsto_finsetSum
    intro j _
    exact ((hy j).tendsto.mono_left nhdsWithin_le_nhds).mul (hA i j).tendsto_slope
  have hhigh : Tendsto high F (𝓝 (E A' (x l) (y l))) := by
    apply tendsto_finsetSum
    intro i _
    apply ((hx i).tendsto.mono_left nhdsWithin_le_nhds).mul
    apply tendsto_finsetSum
    intro j _
    exact tendsto_const_nhds.mul (hA i j).tendsto_slope
  have hquot (t : ℝ) (p : Convexity.StdSimplex ℝ I) (q : Convexity.StdSimplex ℝ J) :
      E (S t) p q = (E (A t) p q - E (A l) p q) / (t - l) := by
    simp [E, S, slope_def_field, div_eq_mul_inv, wsum, dotProduct, mul_sub,
      sub_mul, Finset.sum_sub_distrib, Finset.sum_mul, mul_assoc]
  have hboth : ∀ᶠ t in F, min (low t) (high t) ≤ slope u l t ∧
      slope u l t ≤ max (low t) (high t) := by
    filter_upwards [hsaddle.filter_mono nhdsWithin_le_nhds] with t ht
    have h0 := hsaddle.self_of_nhds
    have hlower := sub_le_sub (ht.1 (x l)) (h0.2 (y t))
    have hupper := sub_le_sub (ht.2 (y l)) (h0.1 (x t))
    dsimp only [low, high]
    rw [hquot, hquot, slope_def_field]
    by_cases hsg : 0 ≤ t - l
    · exact ⟨(min_le_left _ _).trans (div_le_div_of_nonneg_right hlower hsg),
        (div_le_div_of_nonneg_right hupper hsg).trans (le_max_right _ _)⟩
    · have hneg := lt_of_not_ge hsg
      exact ⟨(min_le_right _ _).trans ((div_le_div_right_of_neg hneg).mpr hupper),
        ((div_le_div_right_of_neg hneg).mpr hlower).trans (le_max_left _ _)⟩
  apply hasDerivAt_iff_tendsto_slope.mpr
  apply Filter.Tendsto.squeeze' (by simpa using hlow.min hhigh)
      (by simpa using hlow.max hhigh)
  · exact hboth.mono fun t h => h.1
  · exact hboth.mono fun t h => h.2
end MinimaxLoomis
namespace Math.Probability
theorem hasDerivAt_expect_finite {S : Type*} [Fintype S]
    (p : PMF S) {V : ℝ → S → ℝ} {D : S → ℝ} {l : ℝ}
    (hV : ∀ z, HasDerivAt (fun t => V t z) (D z) l) :
    HasDerivAt (fun t => expect p (V t)) (expect p D) l := by
  simp only [zz0b]
  exact HasDerivAt.fun_sum fun z _ => (hV z).const_mul ((p z).toReal)
end Math.Probability
namespace MinimaxLoomis
variable {I J : Type*} [Fintype I] [Fintype J]
theorem E_matrices_add (A B : I → J → ℝ) (x : Convexity.StdSimplex ℝ I)
    (y : Convexity.StdSimplex ℝ J) :
    E (fun i j => A i j + B i j) x y = E A x y + E B x y := by
  simp [E, wsum, dotProduct, mul_add, Finset.sum_add_distrib]
theorem E_matrices_sub (A B : I → J → ℝ) (x : Convexity.StdSimplex ℝ I)
    (y : Convexity.StdSimplex ℝ J) :
    E (fun i j => A i j - B i j) x y = E A x y - E B x y := by
  simp [E, wsum, dotProduct, mul_sub, Finset.sum_sub_distrib]
theorem E_matrix_const_mul (c : ℝ) (A : I → J → ℝ) (x : Convexity.StdSimplex ℝ I)
    (y : Convexity.StdSimplex ℝ J) :
    E (fun i j => c * A i j) x y = c * E A x y := by
  have hrow (i : I) : wsum y (fun j => c * A i j) = c * wsum y (A i) := wsum_smul y c (A i)
  unfold E
  simp_rw [hrow]
  exact wsum_smul x c _
theorem discounted_local_expected_drift (l u du : ℝ) (g PV PD : I → J → ℝ)
    (x : Convexity.StdSimplex ℝ I) (y : Convexity.StdSimplex ℝ J)
    (hval : u = E (fun i j => l * g i j + (1 - l) * PV i j) x y)
    (hder : du = E (fun i j => g i j - PV i j + (1 - l) * PD i j) x y) :
    u - E PV x y = l * (du - (1 - l) * E PD x y) := by
  rw [hval, hder, E_matrices_add, E_matrix_const_mul, E_matrix_const_mul,
    E_matrices_add, E_matrices_sub, E_matrix_const_mul]
  ring
end MinimaxLoomis
end

-- UniformEquilibrium: UniformEquilibrium/ProofView/Concepts/Stochastic/ZeroSum/Basic.lean
section
noncomputable section
open scoped BigOperators NNReal
namespace GameTheory
namespace StochasticGame
open _root_.Math.Probability Math.PMFProduct Math.ProbabilityMassFunction
open Math.ShapleyOperator
def pairJointAct (G : StochasticGame (Fin 2)) (row : G.Act 0) (col : G.Act 1) : G.JointAct :=
  Fin.cons row (Fin.cons col (fun k : Fin 0 => k.elim0))
def jointActPairEquiv (G : StochasticGame (Fin 2)) : G.JointAct ≃ G.Act 0 × G.Act 1 where
  toFun a := (a 0, a 1)
  invFun p := G.pairJointAct p.1 p.2
  left_inv := by
    intro a
    funext i
    fin_cases i <;> rfl
  right_inv := by
    intro p
    ext <;> rfl
def pairMixedActionProfile (G : StochasticGame (Fin 2)) (row : PMF (G.Act 0))
    (col : PMF (G.Act 1)) : ∀ i, PMF (G.Act i) :=
  Fin.cons row (Fin.cons col (fun k : Fin 0 => k.elim0))
@[simp] theorem pairMixedActionProfile_zero (G : StochasticGame (Fin 2)) (row : PMF (G.Act 0))
    (col : PMF (G.Act 1)) : G.pairMixedActionProfile row col 0 = row :=
  rfl
@[simp] theorem pairMixedActionProfile_one (G : StochasticGame (Fin 2)) (row : PMF (G.Act 0))
    (col : PMF (G.Act 1)) : G.pairMixedActionProfile row col 1 = col :=
  rfl
theorem zz0a (G : StochasticGame (Fin 2)) [∀ i, Finite (G.Act i)]
    (row : PMF (G.Act 0)) (col : PMF (G.Act 1)) (f : G.JointAct → ℝ) :
    expect (pmfPi (G.pairMixedActionProfile row col)) f =
      expect row (fun i => expect col (fun j => f (G.pairJointAct i j))) := by
  let (i : Fin 2) : Fintype (G.Act i) := Fintype.ofFinite (G.Act i)
  simp_rw [zz0b, Finset.mul_sum, ← Fintype.sum_prod_type']
  refine Fintype.sum_equiv G.jointActPairEquiv _ _ fun a => ?_
  rw [← congrArg f (G.jointActPairEquiv.left_inv a)]
  simp [pmfPi_apply, Fin.prod_univ_two, ENNReal.toReal_mul, jointActPairEquiv, mul_assoc]
theorem zz0z (G : StochasticGame (Fin 2)) [∀ i, Fintype (G.Act i)]
    (x : Convexity.StdSimplex ℝ (G.Act 0)) (y : Convexity.StdSimplex ℝ (G.Act 1))
    (f : G.JointAct → ℝ) :
    expect (pmfPi (G.pairMixedActionProfile ((stdSimplexEquiv (α := G.Act 0)).symm x)
        ((stdSimplexEquiv (α := G.Act 1)).symm y))) f =
      wsum x (fun i => wsum y (fun j => f (G.pairJointAct i j))) := by
  simp only [G.zz0a, zz0e]
def rowStagePayoff (G : StochasticGame (Fin 2)) (s : G.State) (i : G.Act 0) (j : G.Act 1) : ℝ :=
  G.stagePayoff s (G.pairJointAct i j) 0
def pairTransition (G : StochasticGame (Fin 2)) (s : G.State) (i : G.Act 0) (j : G.Act 1) :
    PMF G.State :=
  G.transition s (G.pairJointAct i j)
def normalizedRowStagePayoff (G : StochasticGame (Fin 2)) (β : ℝ) (s : G.State) (i : G.Act 0)
    (j : G.Act 1) : ℝ :=
  (1 - β) * G.rowStagePayoff s i j
noncomputable def discountedShapleyValue (G : StochasticGame (Fin 2)) [Fintype G.State]
    [∀ i, Fintype (G.Act i)] [∀ i, Nonempty (G.Act i)] {β : ℝ≥0} (hβ : β < 1) : G.State → ℝ :=
  Math.ShapleyOperator.discountedValue (G.normalizedRowStagePayoff (β : ℝ)) G.pairTransition hβ
noncomputable def rowShapleySimplex (G : StochasticGame (Fin 2)) [Fintype G.State]
    [∀ i, Fintype (G.Act i)] [∀ i, Nonempty (G.Act i)] {β : ℝ≥0} (hβ : β < 1) (s : G.State) :
    Convexity.StdSimplex ℝ (G.Act 0) :=
  Classical.choose (Math.ShapleyOperator.zz30
    (G.normalizedRowStagePayoff (β : ℝ)) G.pairTransition hβ s)
noncomputable def colShapleySimplex (G : StochasticGame (Fin 2)) [Fintype G.State]
    [∀ i, Fintype (G.Act i)] [∀ i, Nonempty (G.Act i)] {β : ℝ≥0} (hβ : β < 1) (s : G.State) :
    Convexity.StdSimplex ℝ (G.Act 1) :=
  Classical.choose (Math.ShapleyOperator.zz31
    (G.normalizedRowStagePayoff (β : ℝ)) G.pairTransition hβ s)
theorem rowShapleySimplex_spec (G : StochasticGame (Fin 2)) [Fintype G.State]
    [∀ i, Fintype (G.Act i)] [∀ i, Nonempty (G.Act i)] {β : ℝ≥0} (hβ : β < 1) (s : G.State)
    (j : G.Act 1) : G.discountedShapleyValue hβ s ≤ wsum (G.rowShapleySimplex hβ s) (fun i =>
      G.normalizedRowStagePayoff (β : ℝ) s i j +
        (β : ℝ) * expect (G.pairTransition s i j) (G.discountedShapleyValue hβ)) :=
  Classical.choose_spec (Math.ShapleyOperator.zz30
    (G.normalizedRowStagePayoff (β : ℝ)) G.pairTransition hβ s) j
theorem colShapleySimplex_spec (G : StochasticGame (Fin 2)) [Fintype G.State]
    [∀ i, Fintype (G.Act i)] [∀ i, Nonempty (G.Act i)] {β : ℝ≥0} (hβ : β < 1) (s : G.State)
    (i : G.Act 0) : wsum (G.colShapleySimplex hβ s) (fun j =>
      G.normalizedRowStagePayoff (β : ℝ) s i j +
        (β : ℝ) * expect (G.pairTransition s i j) (G.discountedShapleyValue hβ)) ≤
      G.discountedShapleyValue hβ s :=
  Classical.choose_spec (Math.ShapleyOperator.zz31
    (G.normalizedRowStagePayoff (β : ℝ)) G.pairTransition hβ s) i
noncomputable def rowShapleyAction (G : StochasticGame (Fin 2)) [Fintype G.State]
    [∀ i, Fintype (G.Act i)] [∀ i, Nonempty (G.Act i)] {β : ℝ≥0} (hβ : β < 1) (s : G.State) :
    PMF (G.Act 0) :=
  (stdSimplexEquiv (α := G.Act 0)).symm (G.rowShapleySimplex hβ s)
noncomputable def colShapleyAction (G : StochasticGame (Fin 2)) [Fintype G.State]
    [∀ i, Fintype (G.Act i)] [∀ i, Nonempty (G.Act i)] {β : ℝ≥0} (hβ : β < 1) (s : G.State) :
    PMF (G.Act 1) :=
  (stdSimplexEquiv (α := G.Act 1)).symm (G.colShapleySimplex hβ s)
def pairBehaviorProfile (G : StochasticGame (Fin 2)) (row : G.BehaviorStrategy 0)
    (col : G.BehaviorStrategy 1) : G.BehaviorProfile :=
  Fin.cons row (Fin.cons col (fun k : Fin 0 => k.elim0))
@[simp] theorem pairBehaviorProfile_zero (G : StochasticGame (Fin 2))
    (row : G.BehaviorStrategy 0) (col : G.BehaviorStrategy 1) :
    G.pairBehaviorProfile row col 0 = row :=
  rfl
@[simp] theorem pairBehaviorProfile_one (G : StochasticGame (Fin 2))
    (row : G.BehaviorStrategy 0) (col : G.BehaviorStrategy 1) :
    G.pairBehaviorProfile row col 1 = col :=
  rfl
noncomputable def rowShapleyBehaviorStrategy (G : StochasticGame (Fin 2)) [Fintype G.State]
    [∀ i, Fintype (G.Act i)] [∀ i, Nonempty (G.Act i)] {β : ℝ≥0} (hβ : β < 1) :
    G.BehaviorStrategy 0 :=
  fun _ h => G.rowShapleyAction hβ h.2
noncomputable def colShapleyBehaviorStrategy (G : StochasticGame (Fin 2)) [Fintype G.State]
    [∀ i, Fintype (G.Act i)] [∀ i, Nonempty (G.Act i)] {β : ℝ≥0} (hβ : β < 1) :
    G.BehaviorStrategy 1 :=
  fun _ h => G.colShapleyAction hβ h.2
@[simp] theorem stageActionDist_pairBehaviorProfile (G : StochasticGame (Fin 2))
    (row : G.BehaviorStrategy 0) (col : G.BehaviorStrategy 1) {t : ℕ} (h : G.Hist t) :
    G.stageActionDist (G.pairBehaviorProfile row col) h =
      pmfPi (G.pairMixedActionProfile (row t h) (col t h)) :=
  rfl
theorem rowShapley_bellman_le (G : StochasticGame (Fin 2)) [Fintype G.State]
    [∀ i, Fintype (G.Act i)] [∀ i, Nonempty (G.Act i)] {β : ℝ≥0} (hβ : β < 1)
    (col : G.BehaviorStrategy 1) (t : ℕ) (h : G.Hist t) :
    G.discountedShapleyValue hβ h.2 ≤ (1 - (β : ℝ)) * G.stageEUAt
        (G.pairBehaviorProfile (G.rowShapleyBehaviorStrategy hβ) col) h 0 +
      (β : ℝ) * expect (G.stageActionDist
        (G.pairBehaviorProfile (G.rowShapleyBehaviorStrategy hβ) col) h)
        (fun a => expect (G.transition h.2 a) (G.discountedShapleyValue hβ)) := by
  let y := stdSimplexEquiv (col t h)
  let F : G.JointAct → ℝ := fun a => (1 - (β : ℝ)) * G.stagePayoff h.2 a 0 +
    (β : ℝ) * expect (G.transition h.2 a) (G.discountedShapleyValue hβ)
  have : G.discountedShapleyValue hβ h.2 ≤
      expect (pmfPi (G.pairMixedActionProfile (G.rowShapleyAction hβ h.2) (col t h))) F := by
    rw [← (stdSimplexEquiv (α := G.Act 1)).symm_apply_apply (col t h), rowShapleyAction,
      G.zz0z, wsum_wsum_comm]
    exact (wsum_const y _).ge.trans (zz2g y fun j => by
      simpa [F, normalizedRowStagePayoff, rowStagePayoff, pairTransition] using
        G.rowShapleySimplex_spec hβ h.2 j)
  refine this.trans_eq ?_
  rw [expect_add, zz01, zz01]
  rfl
def IsZeroSum (G : StochasticGame (Fin 2)) : Prop :=
  ∀ (s : G.State) (a : G.JointAct), G.stagePayoff s a 1 = -G.stagePayoff s a 0
theorem zz3x (G : StochasticGame (Fin 2))
    [Fintype G.State] [∀ i, Fintype (G.Act i)] [∀ i, Nonempty (G.Act i)] {β : ℝ≥0} (hβ : β < 1)
    (col : G.BehaviorStrategy 1) (s₀ : G.State) : G.discountedShapleyValue hβ s₀ ≤
      G.discountedPayoff (β : ℝ)
        (G.pairBehaviorProfile (G.rowShapleyBehaviorStrategy hβ) col) s₀ 0 := by
  obtain ⟨C, hC⟩ := zz0c fun p : G.State × G.JointAct =>
    G.stagePayoff p.1 p.2 0
  exact G.zz3g (fun s a => hC (s, a)) _ s₀ _ β.coe_nonneg
    (by exact_mod_cast hβ) (G.rowShapley_bellman_le hβ col)
theorem colShapley_bellman_le (G : StochasticGame (Fin 2)) [Fintype G.State]
    [∀ i, Fintype (G.Act i)] [∀ i, Nonempty (G.Act i)] (hzs : G.IsZeroSum) {β : ℝ≥0}
    (hβ : β < 1) (row : G.BehaviorStrategy 0) (t : ℕ) (h : G.Hist t) :
    -G.discountedShapleyValue hβ h.2 ≤ (1 - (β : ℝ)) * G.stageEUAt
        (G.pairBehaviorProfile row (G.colShapleyBehaviorStrategy hβ)) h 1 +
      (β : ℝ) * expect (G.stageActionDist
        (G.pairBehaviorProfile row (G.colShapleyBehaviorStrategy hβ)) h)
        (fun a => expect (G.transition h.2 a) (fun s => -G.discountedShapleyValue hβ s)) := by
  let x := stdSimplexEquiv (row t h)
  let F : G.JointAct → ℝ := fun a => (1 - (β : ℝ)) * G.stagePayoff h.2 a 0 +
    (β : ℝ) * expect (G.transition h.2 a) (G.discountedShapleyValue hβ)
  have : expect (pmfPi (G.pairMixedActionProfile (row t h) (G.colShapleyAction hβ h.2))) F ≤
      G.discountedShapleyValue hβ h.2 := by
    rw [← (stdSimplexEquiv (α := G.Act 0)).symm_apply_apply (row t h), colShapleyAction,
      G.zz0z]
    exact (zz2g x fun i => by
      simpa [F, normalizedRowStagePayoff, rowStagePayoff, pairTransition] using
        G.colShapleySimplex_spec hβ h.2 i).trans (wsum_const x _).le
  have hF : (fun a => -F a) = fun a => (1 - (β : ℝ)) * G.stagePayoff h.2 a 1 +
      (β : ℝ) * expect (G.transition h.2 a) (fun s => -G.discountedShapleyValue hβ s) := by
    funext a
    simp only [F, hzs h.2 a, expect_neg]
    ring
  refine (neg_le_neg this).trans_eq ?_
  rw [← expect_neg, hF, expect_add, zz01, zz01]
  rfl
theorem zz2t (G : StochasticGame (Fin 2))
    [Fintype G.State] [∀ i, Fintype (G.Act i)] [∀ i, Nonempty (G.Act i)] (hzs : G.IsZeroSum)
    {β : ℝ≥0} (hβ : β < 1) (row : G.BehaviorStrategy 0) (s₀ : G.State) :
    -G.discountedShapleyValue hβ s₀ ≤ G.discountedPayoff (β : ℝ)
      (G.pairBehaviorProfile row (G.colShapleyBehaviorStrategy hβ)) s₀ 1 := by
  obtain ⟨C, hC⟩ := zz0c fun p : G.State × G.JointAct =>
    G.stagePayoff p.1 p.2 1
  exact G.zz3g (fun s a => hC (s, a)) _ s₀
    (fun s => -G.discountedShapleyValue hβ s) β.coe_nonneg (by exact_mod_cast hβ)
    (G.colShapley_bellman_le hzs hβ row)
theorem IsZeroSum.stageEUAt_one_eq_neg_zero {G : StochasticGame (Fin 2)} (hzs : G.IsZeroSum)
    (σ : G.BehaviorProfile) {t : ℕ} (h : G.Hist t) :
    G.stageEUAt σ h 1 = -G.stageEUAt σ h 0 := by
  simp [stageEUAt, hzs h.2, expect_neg]
theorem IsZeroSum.expectedStagePayoff_one_eq_neg_zero {G : StochasticGame (Fin 2)}
    (hzs : G.IsZeroSum) (σ : G.BehaviorProfile) (s₀ : G.State) (t : ℕ) :
    G.expectedStagePayoff σ s₀ t 1 = -G.expectedStagePayoff σ s₀ t 0 := by
  simp [expectedStagePayoff, hzs.stageEUAt_one_eq_neg_zero, expect_neg]
theorem IsZeroSum.discountedPayoff_one_eq_neg_zero {G : StochasticGame (Fin 2)}
    (hzs : G.IsZeroSum) (β : ℝ) (σ : G.BehaviorProfile) (s₀ : G.State) :
    G.discountedPayoff β σ s₀ 1 = -G.discountedPayoff β σ s₀ 0 := by
  simp [discountedPayoff, hzs.expectedStagePayoff_one_eq_neg_zero, tsum_neg]
@[simp] theorem update_pairBehaviorProfile_zero (G : StochasticGame (Fin 2))
    (row row' : G.BehaviorStrategy 0) (col : G.BehaviorStrategy 1) :
    Function.update (G.pairBehaviorProfile row col) 0 row' = G.pairBehaviorProfile row' col := by
  funext i
  fin_cases i <;> simp
@[simp] theorem update_pairBehaviorProfile_one (G : StochasticGame (Fin 2))
    (row : G.BehaviorStrategy 0) (col col' : G.BehaviorStrategy 1) :
    Function.update (G.pairBehaviorProfile row col) 1 col' = G.pairBehaviorProfile row col' := by
  funext i
  fin_cases i <;> simp
end StochasticGame
end GameTheory
end
end

-- UniformEquilibrium: UniformEquilibrium/SpecialCases/ZeroSum/MertensNeyman/Criterion.lean
section
noncomputable section
open scoped NNReal
namespace GameTheory
namespace StochasticGame
open _root_.Math.Probability Math.PMFProduct Math.ProbabilityMassFunction
section StageAB
theorem IsDiscountedStationaryBellmanEq.value_zeroSum {G : StochasticGame (Fin 2)}
    [Finite G.State] [∀ i, Finite (G.Act i)] {β : ℝ} (hβ0 : 0 ≤ β) (hβ1 : β < 1)
    {x : G.StationaryMixedProfile} {V : G.State → Payoff (Fin 2)}
    (hF : G.IsDiscountedStationaryBellmanEq β x V) (hzs : G.IsZeroSum) :
    ∀ s, V s 1 = -V s 0 := by
  let : Fintype G.State := Fintype.ofFinite G.State
  let (i : Fin 2) : Fintype (G.Act i) := Fintype.ofFinite (G.Act i)
  let C : G.State → ℝ := fun s => V s 0 + V s 1
  have hstage (s : G.State) : expect (pmfPi (x s)) (fun a => G.stagePayoff s a 0) +
      expect (pmfPi (x s)) (fun a => G.stagePayoff s a 1) = 0 := by
    rw [show (fun a => G.stagePayoff s a 1) = fun a => (-1 : ℝ) * G.stagePayoff s a 0 by
      funext a; rw [hzs s a]; ring, zz01]
    ring
  have hcont (s : G.State) :
      expect (pmfPi (x s)) (fun a => expect (G.transition s a) (fun z => V z 0)) +
        expect (pmfPi (x s)) (fun a => expect (G.transition s a) (fun z => V z 1)) =
      expect (pmfPi (x s)) (fun a => expect (G.transition s a) C) := by
    rw [← expect_add]; apply congrArg (expect (pmfPi (x s))); funext a; rw [← expect_add]
  have hC (s : G.State) :
      C s = β * expect (pmfPi (x s)) (fun a => expect (G.transition s a) C) := by
    have h0 := (hF.2 s 0).symm
    have h1 := (hF.2 s 1).symm
    rw [G.zz1k] at h0 h1
    change V s 0 + V s 1 = _
    rw [h0, h1]
    linear_combination (1 - β) * (hstage s) + β * (hcont s)
  have hcoord (s : G.State) : |C s| ≤ β * ‖C‖ := by
    rw [hC s, abs_mul, abs_of_nonneg hβ0]
    refine mul_le_mul_of_nonneg_left (zz06 _ _ fun a =>
      zz06 _ _ fun z => ?_) hβ0
    simpa [Real.norm_eq_abs] using norm_le_pi_norm C z
  have hnorm : ‖C‖ ≤ β * ‖C‖ := (pi_norm_le_iff_of_nonneg (mul_nonneg hβ0 (norm_nonneg C))).mpr
    fun s => by simpa [Real.norm_eq_abs] using hcoord s
  have hCzero : C = 0 := norm_eq_zero.mp (by nlinarith [norm_nonneg C])
  intro s
  have hs := congrFun hCzero s
  dsimp [C] at hs
  linarith
theorem zz0l {G : StochasticGame (Fin 2)} [Finite G.State]
    [∀ i, Finite (G.Act i)] (hzs : G.IsZeroSum) (β : ℝ) (V : G.State → Payoff (Fin 2))
    (hVzs : ∀ s, V s 1 = -V s 0) (s : G.State) (m : ∀ i, PMF (G.Act i)) :
    G.discountedAuxEU β V s m 1 = -G.discountedAuxEU β V s m 0 := by
  rw [G.zz1k, G.zz1k]
  have hstage : expect (pmfPi m) (fun a => G.stagePayoff s a 1) =
      -expect (pmfPi m) (fun a => G.stagePayoff s a 0) := by
    rw [show (fun a => G.stagePayoff s a 1) = fun a => (-1 : ℝ) * G.stagePayoff s a 0 by
      funext a; rw [hzs s a]; ring, zz01]
    ring
  have hcont : expect (pmfPi m) (fun a => expect (G.transition s a) (fun s' => V s' 1)) =
      -expect (pmfPi m) (fun a => expect (G.transition s a) (fun s' => V s' 0)) := by
    rw [show (fun a => expect (G.transition s a) (fun s' => V s' 1)) =
        fun a => (-1 : ℝ) * expect (G.transition s a) (fun s' => V s' 0) by
      funext a
      rw [show (fun s' => V s' 1) = fun s' => (-1 : ℝ) * V s' 0 by
        funext s'; rw [hVzs s']; ring, zz01], zz01]
    ring
  rw [hstage, hcont]; ring
theorem IsDiscountedStationaryBellmanEq.row_discountedAuxEU_ge {G : StochasticGame (Fin 2)}
    [Finite G.State] [∀ i, Finite (G.Act i)] {β : ℝ} {x : G.StationaryMixedProfile}
    {V : G.State → Payoff (Fin 2)} (hF : G.IsDiscountedStationaryBellmanEq β x V)
    (hzs : G.IsZeroSum) (hVzs : ∀ s, V s 1 = -V s 0) (s : G.State) (d : PMF (G.Act 1)) :
    V s 0 ≤ G.discountedAuxEU β V s (Function.update (x s) 1 d) 0 := by
  have hnash := hF.1 s 1 d
  rw [hF.2 s 1, G.zz0l hzs β V hVzs s
    (Function.update (x s) 1 d), hVzs s] at hnash
  linarith
theorem IsDiscountedStationaryBellmanEq.col_discountedAuxEU_ge {G : StochasticGame (Fin 2)}
    [Finite G.State] [∀ i, Finite (G.Act i)] {β : ℝ} {x : G.StationaryMixedProfile}
    {V : G.State → Payoff (Fin 2)} (hF : G.IsDiscountedStationaryBellmanEq β x V)
    (hzs : G.IsZeroSum) (hVzs : ∀ s, V s 1 = -V s 0) (s : G.State) (d : PMF (G.Act 0)) :
    V s 1 ≤ G.discountedAuxEU β V s (Function.update (x s) 0 d) 1 := by
  have hnash := hF.1 s 0 d
  rw [hF.2 s 0] at hnash
  linarith [G.zz0l hzs β V hVzs s
    (Function.update (x s) 0 d), hVzs s]
open MinimaxLoomis _root_.Math.ShapleyOperator in
theorem IsDiscountedStationaryBellmanEq.zz2z
    {G : StochasticGame (Fin 2)} [Fintype G.State] [∀ i, Fintype (G.Act i)]
    [∀ i, Nonempty (G.Act i)] {β : ℝ≥0} (hβ : β < 1) {x : G.StationaryMixedProfile}
    {V : G.State → Payoff (Fin 2)} (hF : G.IsDiscountedStationaryBellmanEq (β : ℝ) x V)
    (hzs : G.IsZeroSum) : (fun s => V s 0) = G.discountedShapleyValue hβ := by
  have hVzs : ∀ s, V s 1 = -V s 0 := hF.value_zeroSum β.coe_nonneg (by exact_mod_cast hβ) hzs
  let u := G.normalizedRowStagePayoff (β : ℝ)
  let q := G.pairTransition
  let v : G.State → ℝ := fun s => V s 0
  have hvalue (s : G.State) : lam0 (fun i j => u s i j + (β : ℝ) * expect (q s i j) v) = v s := by
    let A : G.Act 0 → G.Act 1 → ℝ := fun i j => u s i j + (β : ℝ) * expect (q s i j) v
    let xr : Convexity.StdSimplex ℝ (G.Act 0) := stdSimplexEquiv (x s 0)
    let yc : Convexity.StdSimplex ℝ (G.Act 1) := stdSimplexEquiv (x s 1)
    have hrow (j : G.Act 1) : v s ≤ wsum xr (fun i => A i j) := by
      have hprotect := hF.row_discountedAuxEU_ge hzs hVzs s (PMF.pure j)
      have hm : Function.update (x s) 1 (PMF.pure j) =
          G.pairMixedActionProfile (x s 0) (PMF.pure j) := by
        funext who
        fin_cases who <;> simp [pairMixedActionProfile]
      rw [hm, G.zz1k, G.zz0a,
        G.zz0a] at hprotect
      have heq : (1 - (β : ℝ)) * expect (x s 0) (fun i => G.stagePayoff s (G.pairJointAct i j) 0) +
          (β : ℝ) * expect (x s 0) (fun i => expect (G.transition s (G.pairJointAct i j))
            (fun z => V z 0)) = wsum xr (fun i => A i j) := by
        rw [← zz01, ← zz01, ← expect_add,
          ← show (stdSimplexEquiv (α := G.Act 0)).symm xr = x s 0 by simp [xr],
          zz0e]
        rfl
      rw [← heq]
      simpa [v] using hprotect
    have hcol (i : G.Act 0) : wsum yc (fun j => A i j) ≤ v s := by
      have hprotect := hF.col_discountedAuxEU_ge hzs hVzs s (PMF.pure i)
      have hz := G.zz0l hzs (β : ℝ) V hVzs s
        (Function.update (x s) 0 (PMF.pure i))
      have hprotect0 :
          G.discountedAuxEU (β : ℝ) V s (Function.update (x s) 0 (PMF.pure i)) 0 ≤ V s 0 := by
        rw [hVzs s] at hprotect
        linarith
      have hm : Function.update (x s) 0 (PMF.pure i) =
          G.pairMixedActionProfile (PMF.pure i) (x s 1) := by
        funext who
        fin_cases who <;> simp [pairMixedActionProfile]
      rw [hm, G.zz1k, G.zz0a,
        G.zz0a] at hprotect0
      have heq : (1 - (β : ℝ)) * expect (x s 1) (fun j => G.stagePayoff s (G.pairJointAct i j) 0) +
          (β : ℝ) * expect (x s 1) (fun j => expect (G.transition s (G.pairJointAct i j))
            (fun z => V z 0)) = wsum yc (fun j => A i j) := by
        rw [← zz01, ← zz01, ← expect_add,
          ← show (stdSimplexEquiv (α := G.Act 1)).symm yc = x s 1 by simp [yc],
          zz0e]
        rfl
      rw [← heq]
      simpa [v] using hprotect0
    refine le_antisymm ((lam0_le_mu0 A).trans ((mu.aux.ge_mu0 A yc).trans ?_))
      ((?_ : v s ≤ lam.aux A xr).trans (lam.aux.le_lam0 A xr))
    · exact Finset.sup'_le Finset.univ_nonempty (fun i => wsum yc (fun j => A i j)) fun i _ =>
        hcol i
    · exact Finset.le_inf' Finset.univ_nonempty (fun j => wsum xr (fun i => A i j)) fun j _ =>
        hrow j
  have hfixed : shapleyOperator u q (β : ℝ) v = v := funext hvalue
  exact (existsUnique_fixedPoint_shapleyOperator u q hβ).unique hfixed
    (zz48 u q hβ)
end StageAB
end StochasticGame
end GameTheory
end
end

-- UniformEquilibrium: UniformEquilibrium/ProofView/Concepts/Stochastic/ZeroSum/DiscountedShapleyAlgebraic.lean
section
noncomputable section
open scoped NNReal
namespace GameTheory
namespace StochasticGame
def discountFactorOfRate (l : ℝ) : ℝ≥0 :=
  ⟨max (1 - l) 0, le_max_right _ _⟩
theorem zz0t {l : ℝ} (hl : 0 < l) : discountFactorOfRate l < 1 :=
  show max (1 - l) 0 < 1 from max_lt (by linarith) zero_lt_one
@[simp]
theorem zz4b {l : ℝ} (hl : l ≤ 1) : (discountFactorOfRate l : ℝ) = 1 - l :=
  show max (1 - l) 0 = 1 - l from max_eq_left (sub_nonneg.mpr hl)
noncomputable def discountedShapleyRateValue (G : StochasticGame (Fin 2)) [Fintype G.State]
    [∀ i, Fintype (G.Act i)] [∀ i, Nonempty (G.Act i)] (l : ℝ) : G.State → ℝ :=
  if hl : 0 < l then
    G.discountedShapleyValue (zz0t hl)
  else
    0
theorem discountedShapleyRateValue_eq (G : StochasticGame (Fin 2)) [Fintype G.State]
    [∀ i, Fintype (G.Act i)] [∀ i, Nonempty (G.Act i)] {l : ℝ} (hl : 0 < l) :
    G.discountedShapleyRateValue l =
      G.discountedShapleyValue (zz0t hl) := by
  simp [discountedShapleyRateValue, hl]
end StochasticGame
end GameTheory
end
end

-- UniformEquilibrium: UniformEquilibrium/VanishingDiscount/Bellman/Variety.lean
section
noncomputable section
namespace GameTheory
namespace StochasticGame
open _root_.Math.Probability Math.PMFProduct Math.ProbabilityMassFunction
variable {ι : Type} (G : StochasticGame ι)
  [Fintype G.State] [Fintype ι] [DecidableEq ι] [∀ i, Fintype (G.Act i)]
  [∀ i, DecidableEq (G.Act i)]
inductive BellmanVar (G : StochasticGame ι) : Type where
  | mix (s : G.State) (i : ι) (a : G.Act i) : BellmanVar G
  | val (s : G.State) (i : ι) : BellmanVar G
  | disc : BellmanVar G
def simplexSumPoly (s : G.State) (i : ι) : MvPolynomial (BellmanVar G) ℝ :=
  (∑ a : G.Act i, MvPolynomial.X (BellmanVar.mix s i a)) - MvPolynomial.C 1
def simplexNonnegPoly (s : G.State) (i : ι) (a : G.Act i) :
    MvPolynomial (BellmanVar G) ℝ :=
  MvPolynomial.X (BellmanVar.mix s i a)
def stagePoly (s : G.State) (i : ι) : MvPolynomial (BellmanVar G) ℝ :=
  ∑ a : G.JointAct, (∏ j, MvPolynomial.X (BellmanVar.mix s j (a j))) *
    MvPolynomial.C (G.stagePayoff s a i)
def contPoly (s : G.State) (i : ι) : MvPolynomial (BellmanVar G) ℝ :=
  ∑ a : G.JointAct, (∏ j, MvPolynomial.X (BellmanVar.mix s j (a j))) *
    ∑ s' : G.State,
      MvPolynomial.C (G.transition s a s').toReal * MvPolynomial.X (BellmanVar.val s' i)
def bellmanPoly (s : G.State) (i : ι) : MvPolynomial (BellmanVar G) ℝ :=
  MvPolynomial.X (BellmanVar.val s i) -
    (MvPolynomial.X BellmanVar.disc * G.stagePoly s i +
      (MvPolynomial.C 1 - MvPolynomial.X BellmanVar.disc) * G.contPoly s i)
def devStagePoly (s : G.State) (i : ι) (b : G.Act i) :
    MvPolynomial (BellmanVar G) ℝ :=
  ∑ a : G.JointAct,
    (∏ j ∈ Finset.univ.erase i, MvPolynomial.X (BellmanVar.mix s j (a j))) *
      MvPolynomial.C (if a i = b then G.stagePayoff s a i else 0)
def devContPoly (s : G.State) (i : ι) (b : G.Act i) :
    MvPolynomial (BellmanVar G) ℝ :=
  ∑ a : G.JointAct,
    (∏ j ∈ Finset.univ.erase i, MvPolynomial.X (BellmanVar.mix s j (a j))) *
      (if a i = b then
        ∑ s' : G.State,
          MvPolynomial.C (G.transition s a s').toReal * MvPolynomial.X (BellmanVar.val s' i)
       else 0)
def bestResponsePoly (s : G.State) (i : ι) (b : G.Act i) :
    MvPolynomial (BellmanVar G) ℝ :=
  MvPolynomial.X (BellmanVar.val s i) -
    (MvPolynomial.X BellmanVar.disc * G.devStagePoly s i b +
      (MvPolynomial.C 1 - MvPolynomial.X BellmanVar.disc) * G.devContPoly s i b)
def IsPolynomialBellmanSolution (assign : BellmanVar G → ℝ) : Prop :=
  (∀ s i, MvPolynomial.eval assign (G.simplexSumPoly s i) = 0) ∧
    (∀ s i a, 0 ≤ MvPolynomial.eval assign (G.simplexNonnegPoly s i a)) ∧
    (∀ s i, MvPolynomial.eval assign (G.bellmanPoly s i) = 0) ∧
    (∀ s i b, 0 ≤ MvPolynomial.eval assign (G.bestResponsePoly s i b))
def bellmanAssignment (x : G.StationaryMixedProfile) (V : G.State → Payoff ι)
    (β : ℝ) : BellmanVar G → ℝ
  | .mix s i a => (x s i a).toReal
  | .val s i => V s i
  | .disc => 1 - β
omit [Fintype G.State] [∀ i, DecidableEq (G.Act i)] in
theorem eval_stagePoly {assign : BellmanVar G → ℝ} {x : G.StationaryMixedProfile}
    (hx : ∀ s i a, assign (BellmanVar.mix s i a) = (x s i a).toReal) (s : G.State) (i : ι) :
    MvPolynomial.eval assign (G.stagePoly s i) =
      expect (pmfPi (x s)) (fun a => G.stagePayoff s a i) := by
  classical
  rw [stagePoly, zz0b, map_sum]
  refine Finset.sum_congr rfl fun a _ => ?_
  simp only [map_mul, MvPolynomial.eval_prod, MvPolynomial.eval_C, MvPolynomial.eval_X, hx,
    pmfPi_apply, ENNReal.toReal_prod]
omit [∀ i, DecidableEq (G.Act i)] in
theorem eval_contPoly {assign : BellmanVar G → ℝ} {x : G.StationaryMixedProfile}
    {V : G.State → Payoff ι}
    (hx : ∀ s i a, assign (BellmanVar.mix s i a) = (x s i a).toReal)
    (hV : ∀ s i, assign (BellmanVar.val s i) = V s i) (s : G.State) (i : ι) :
    MvPolynomial.eval assign (G.contPoly s i) =
      expect (pmfPi (x s)) (fun a => expect (G.transition s a) (fun s' => V s' i)) := by
  classical
  rw [contPoly, zz0b, map_sum]
  refine Finset.sum_congr rfl fun a _ => ?_
  simp only [map_mul, MvPolynomial.eval_prod, MvPolynomial.eval_X, hx, pmfPi_apply,
    ENNReal.toReal_prod, map_sum]
  congr 1
  rw [zz0b]
  exact Finset.sum_congr rfl fun s' _ => by simp [hV, mul_comm]
omit [∀ i, DecidableEq (G.Act i)] in
theorem eval_bellmanPoly {assign : BellmanVar G → ℝ} {x : G.StationaryMixedProfile}
    {V : G.State → Payoff ι}
    (hx : ∀ s i a, assign (BellmanVar.mix s i a) = (x s i a).toReal)
    (hV : ∀ s i, assign (BellmanVar.val s i) = V s i) (s : G.State) (i : ι) :
    MvPolynomial.eval assign (G.bellmanPoly s i) =
      V s i - G.discountedAuxEU (1 - assign BellmanVar.disc) V s (x s) i := by
  simp only [bellmanPoly, map_sub, map_add, map_mul, MvPolynomial.eval_X, MvPolynomial.eval_C,
    G.eval_stagePoly hx, G.eval_contPoly hx hV, hV s i]
  rw [G.zz1k]
  ring
omit [Fintype G.State] in
theorem eval_devStagePoly {assign : BellmanVar G → ℝ} {x : G.StationaryMixedProfile}
    (hx : ∀ s i a, assign (BellmanVar.mix s i a) = (x s i a).toReal) (s : G.State) (i : ι)
    (b : G.Act i) :
    MvPolynomial.eval assign (G.devStagePoly s i b) =
      expect (pmfPi (Function.update (x s) i (PMF.pure b))) (fun a => G.stagePayoff s a i) := by
  classical
  rw [devStagePoly, zz0b, map_sum]
  refine Finset.sum_congr rfl fun a _ => ?_
  simp only [map_mul, MvPolynomial.eval_prod, MvPolynomial.eval_C, MvPolynomial.eval_X, hx,
    zz3p, ENNReal.toReal_mul, ENNReal.toReal_prod, PMF.pure_apply]
  split_ifs with hab <;> simp
theorem eval_devContPoly {assign : BellmanVar G → ℝ} {x : G.StationaryMixedProfile}
    {V : G.State → Payoff ι}
    (hx : ∀ s i a, assign (BellmanVar.mix s i a) = (x s i a).toReal)
    (hV : ∀ s i, assign (BellmanVar.val s i) = V s i) (s : G.State) (i : ι) (b : G.Act i) :
    MvPolynomial.eval assign (G.devContPoly s i b) =
      expect (pmfPi (Function.update (x s) i (PMF.pure b)))
        (fun a => expect (G.transition s a) (fun s' => V s' i)) := by
  classical
  rw [devContPoly, zz0b, map_sum]
  refine Finset.sum_congr rfl fun a _ => ?_
  by_cases hab : a i = b
  · simp only [hab, ite_true]
    rw [map_mul, MvPolynomial.eval_prod]
    simp only [MvPolynomial.eval_X, hx]
    rw [map_sum]
    simp only [MvPolynomial.eval_mul, MvPolynomial.eval_C, MvPolynomial.eval_X, hV]
    rw [zz3p]
    simp only [PMF.pure_apply, hab, ite_true, one_mul, ENNReal.toReal_prod]
    rw [zz0b]
  · have hzero : pmfPi (Function.update (x s) i (PMF.pure b)) a = 0 := by
      rw [pmfPi_apply]; exact Finset.prod_eq_zero (Finset.mem_univ i) (by simp [hab])
    simp [hab, hzero]
theorem eval_bestResponsePoly {assign : BellmanVar G → ℝ} {x : G.StationaryMixedProfile}
    {V : G.State → Payoff ι}
    (hx : ∀ s i a, assign (BellmanVar.mix s i a) = (x s i a).toReal)
    (hV : ∀ s i, assign (BellmanVar.val s i) = V s i) (s : G.State) (i : ι) (b : G.Act i) :
    MvPolynomial.eval assign (G.bestResponsePoly s i b) = V s i - G.discountedAuxEU
      (1 - assign BellmanVar.disc) V s (Function.update (x s) i (PMF.pure b)) i := by
  simp only [bestResponsePoly, map_sub, map_add, map_mul, MvPolynomial.eval_X, MvPolynomial.eval_C,
    G.eval_devStagePoly hx, G.eval_devContPoly hx hV, hV s i]
  rw [G.zz1k]
  ring
theorem zz42 {β : ℝ} {x : G.StationaryMixedProfile}
    {V : G.State → Payoff ι} (hF : G.IsDiscountedStationaryBellmanEq β x V) :
    G.IsPolynomialBellmanSolution (G.bellmanAssignment x V β) := by
  have hx : ∀ s i a, G.bellmanAssignment x V β (BellmanVar.mix s i a) = (x s i a).toReal :=
    fun _ _ _ => rfl
  have hV : ∀ s i, G.bellmanAssignment x V β (BellmanVar.val s i) = V s i := fun _ _ => rfl
  have hdisc : G.bellmanAssignment x V β BellmanVar.disc = 1 - β := rfl
  have hβ' : (1 : ℝ) - (1 - β) = β := by ring
  refine ⟨fun s i => ?_, fun s i a => ?_, fun s i => ?_, fun s i b => ?_⟩
  · rw [simplexSumPoly, map_sub, map_sum, MvPolynomial.eval_C]
    simp only [MvPolynomial.eval_X, hx]
    rw [Math.Probability.pmf_toReal_sum_one (x s i)]
    ring
  · rw [simplexNonnegPoly, MvPolynomial.eval_X, hx]
    exact ENNReal.toReal_nonneg
  · rw [G.eval_bellmanPoly hx hV, hdisc, hβ', hF.2 s i]
    ring
  · rw [G.eval_bestResponsePoly hx hV, hdisc, hβ']
    linarith [hF.2 s i, hF.1 s i (PMF.pure b)]
theorem zz41 {assign : BellmanVar G → ℝ}
    (hSol : G.IsPolynomialBellmanSolution assign) (s : G.State) (i : ι) :
    (fun a => assign (BellmanVar.mix s i a)) ∈
      GameTheory.Math.Probability.simplexWeights (G.Act i) := by
  rw [GameTheory.Math.Probability.mem_simplexWeights]
  refine ⟨fun a => by simpa [simplexNonnegPoly] using hSol.2.1 s i a, ?_⟩
  · have := hSol.1 s i
    simp only [simplexSumPoly, map_sub, map_sum, MvPolynomial.eval_X, MvPolynomial.eval_C] at this
    linarith
def bellmanDecodeProfile {assign : BellmanVar G → ℝ}
    (hSol : G.IsPolynomialBellmanSolution assign) : G.StationaryMixedProfile :=
  fun s i =>
    Math.ProbabilityMassFunction.ofVector (fun a => assign (BellmanVar.mix s i a))
      (G.zz41 hSol s i)
theorem zz3i {assign : BellmanVar G → ℝ}
    (hSol : G.IsPolynomialBellmanSolution assign) (s : G.State) (i : ι) (a : G.Act i) :
    ((G.bellmanDecodeProfile hSol s i) a).toReal = assign (BellmanVar.mix s i a) := by
  unfold bellmanDecodeProfile
  rw [Math.ProbabilityMassFunction.ofVector_toReal]
def bellmanDecodeValue (assign : BellmanVar G → ℝ) : G.State → Payoff ι :=
  fun s i => assign (BellmanVar.val s i)
def bellmanDecodeDiscount (assign : BellmanVar G → ℝ) : ℝ :=
  1 - assign BellmanVar.disc
omit [Fintype G.State] [∀ i, Fintype (G.Act i)] [∀ i, DecidableEq (G.Act i)] in
theorem discountedAuxEU_update_eq_expect_pure [Finite G.State] [∀ i, Finite (G.Act i)]
    (β : ℝ) (V : G.State → Payoff ι)
    (x : G.StationaryMixedProfile) (s : G.State) (who : ι) (d : PMF (G.Act who)) :
    G.discountedAuxEU β V s (Function.update (x s) who d) who =
      expect d (fun b => G.discountedAuxEU β V s (Function.update (x s) who (PMF.pure b)) who) := by
  have : Finite (G.discountedAuxGame β V s).Outcome := inferInstanceAs (Finite G.JointAct)
  have hstep := (G.discountedAuxGame β V s).mixedExtension_eu_update (x s) who d
  simp only [G.mixedExtension_eu_discountedAuxGame] at hstep
  exact hstep
omit [Fintype G.State] [∀ i, Fintype (G.Act i)] [∀ i, DecidableEq (G.Act i)] in
theorem discountedAuxEU_update_le_of_forall_pure [Finite G.State] [∀ i, Finite (G.Act i)]
    {β : ℝ} {V : G.State → Payoff ι} {x : G.StationaryMixedProfile} {s : G.State} {who : ι}
    (hpure : ∀ b : G.Act who, G.discountedAuxEU β V s (Function.update (x s) who (PMF.pure b)) who ≤
      G.discountedAuxEU β V s (x s) who) (d : PMF (G.Act who)) :
    G.discountedAuxEU β V s (Function.update (x s) who d) who ≤
      G.discountedAuxEU β V s (x s) who := by
  rw [G.discountedAuxEU_update_eq_expect_pure β V x s who d]
  exact (expect_mono _ _ _ hpure).trans_eq (expect_const _ _)
theorem zz43 {assign : BellmanVar G → ℝ}
    (hSol : G.IsPolynomialBellmanSolution assign) :
    G.IsDiscountedStationaryBellmanEq (G.bellmanDecodeDiscount assign)
      (G.bellmanDecodeProfile hSol) (G.bellmanDecodeValue assign) := by
  have hx : ∀ s i a, assign (BellmanVar.mix s i a) = ((G.bellmanDecodeProfile hSol s i) a).toReal :=
    fun s i a => (G.zz3i hSol s i a).symm
  have hV : ∀ s i, assign (BellmanVar.val s i) = G.bellmanDecodeValue assign s i := fun _ _ => rfl
  have hE (s : G.State) (who : ι) := (G.eval_bellmanPoly hx hV s who).symm.trans (hSol.2.2.1 s who)
  unfold bellmanDecodeDiscount
  refine ⟨fun s who d => G.discountedAuxEU_update_le_of_forall_pure (fun b => ?_) d,
    fun s who => ?_⟩
  · have hIneqb := hSol.2.2.2 s who b
    rw [G.eval_bestResponsePoly hx hV s who b] at hIneqb
    linarith [hE s who]
  · linarith [hE s who]
end StochasticGame
end GameTheory
end
end

-- UniformEquilibrium: MathUE/PolynomialSignCell.lean
section
noncomputable section
open Set SignType Topology
namespace Math
namespace PolynomialSignCell
variable {ι σ : Type*}
abbrev Assignment (σ : Type*) := σ → ℝ
abbrev SignPattern (ι : Type*) := ι → SignType
def polynomialSignPattern (P : ι → MvPolynomial σ ℝ) (x : Assignment σ) : SignPattern ι :=
  fun i => SignType.sign (MvPolynomial.eval x (P i))
def signCell (P : ι → MvPolynomial σ ℝ) (τ : SignPattern ι) : Set (Assignment σ) :=
  {x | polynomialSignPattern P x = τ}
@[simp]
theorem mem_signCell (P : ι → MvPolynomial σ ℝ) (τ : SignPattern ι) (x : Assignment σ) :
    x ∈ signCell P τ ↔ polynomialSignPattern P x = τ :=
  Iff.rfl
@[simp]
theorem mem_signCell_self (P : ι → MvPolynomial σ ℝ) (x : Assignment σ) :
    x ∈ signCell P (polynomialSignPattern P x) :=
  rfl
theorem eval_eq_zero_iff_of_mem_signCell {P : ι → MvPolynomial σ ℝ} {τ : SignPattern ι}
    {x : Assignment σ} (hx : x ∈ signCell P τ) (i : ι) :
    MvPolynomial.eval x (P i) = 0 ↔ τ i = 0 := by
  rw [← congrFun hx i]
  exact (@sign_eq_zero_iff ℝ _ _ _).symm
def SignInvariant (P : ι → MvPolynomial σ ℝ) (A : Set (Assignment σ)) : Prop :=
  ∀ ⦃x y : Assignment σ⦄, polynomialSignPattern P x = polynomialSignPattern P y → (x ∈ A ↔ y ∈ A)
def selectedPatterns [Finite ι] (P : ι → MvPolynomial σ ℝ) (A : Set (Assignment σ)) :
    Finset (SignPattern ι) := by
  letI := Fintype.ofFinite ι
  classical
  exact Finset.univ.filter fun τ => (signCell P τ ∩ A).Nonempty
theorem mem_selectedPatterns_iff [Finite ι] {P : ι → MvPolynomial σ ℝ} {A : Set (Assignment σ)}
    {τ : SignPattern ι} :
    τ ∈ selectedPatterns P A ↔ ∃ x ∈ A, polynomialSignPattern P x = τ := by
  simp only [selectedPatterns, Finset.mem_filter, Finset.mem_univ, true_and]
  constructor <;> rintro ⟨x, h₁, h₂⟩ <;> exact ⟨x, h₂, h₁⟩
theorem zz1x [Finite ι] {P : ι → MvPolynomial σ ℝ}
    {A : Set (Assignment σ)} (hA : SignInvariant P A) {τ : SignPattern ι}
    (hτ : τ ∈ selectedPatterns P A) : signCell P τ ⊆ A := by
  obtain ⟨y, hyA, hyτ⟩ := mem_selectedPatterns_iff.mp hτ
  exact fun x hxτ => (hA (hxτ.trans hyτ.symm)).mpr hyA
theorem signInvariant_eq_iUnion_signCell [Finite ι] {P : ι → MvPolynomial σ ℝ}
    {A : Set (Assignment σ)} (hA : SignInvariant P A) :
    A = ⋃ τ ∈ selectedPatterns P A, signCell P τ := by
  ext x
  simp only [Set.mem_iUnion]
  exact ⟨fun hxA => ⟨polynomialSignPattern P x, mem_selectedPatterns_iff.mpr ⟨x, hxA, rfl⟩,
    mem_signCell_self P x⟩, fun ⟨τ, hτ, hxτ⟩ => zz1x hA hτ hxτ⟩
end PolynomialSignCell
end Math
end
end

-- UniformEquilibrium: UniformEquilibrium/VanishingDiscount/Bellman/SignCell.lean
section
noncomputable section
open Math.PolynomialSignCell
open Set SignType
namespace GameTheory
namespace StochasticGame
variable {ι : Type} (G : StochasticGame ι) [Fintype G.State] [Fintype ι] [DecidableEq ι]
  [∀ i, Fintype (G.Act i)] [∀ i, DecidableEq (G.Act i)]
abbrev BellmanActionConstraint (G : StochasticGame ι) := G.State × (Σ i : ι, G.Act i)
abbrev BellmanConstraint (G : StochasticGame ι) :=
  (G.State × ι) ⊕ G.BellmanActionConstraint ⊕ (G.State × ι) ⊕ G.BellmanActionConstraint
namespace BellmanConstraint
def simplexSum (s : G.State) (i : ι) : G.BellmanConstraint :=
  Sum.inl (s, i)
def simplexNonneg (s : G.State) (i : ι) (a : G.Act i) : G.BellmanConstraint :=
  Sum.inr (Sum.inl (s, ⟨i, a⟩))
def bellman (s : G.State) (i : ι) : G.BellmanConstraint :=
  Sum.inr (Sum.inr (Sum.inl (s, i)))
def bestResponse (s : G.State) (i : ι) (a : G.Act i) : G.BellmanConstraint :=
  Sum.inr (Sum.inr (Sum.inr (s, ⟨i, a⟩)))
end BellmanConstraint
def bellmanConstraintPoly : G.BellmanConstraint → MvPolynomial (BellmanVar G) ℝ
  | .inl (s, i) => G.simplexSumPoly s i
  | .inr (.inl (s, ⟨i, a⟩)) => G.simplexNonnegPoly s i a
  | .inr (.inr (.inl (s, i))) => G.bellmanPoly s i
  | .inr (.inr (.inr (s, ⟨i, a⟩))) => G.bestResponsePoly s i a
def bellmanConstraintAccepts : G.BellmanConstraint → SignType → Prop
  | .inl _, s => s = 0
  | .inr (.inl _), s => 0 ≤ s
  | .inr (.inr (.inl _)), s => s = 0
  | .inr (.inr (.inr _)), s => 0 ≤ s
theorem zz0f (assign : BellmanVar G → ℝ) (c : G.BellmanConstraint) :
    G.bellmanConstraintAccepts c
        (SignType.sign (MvPolynomial.eval assign (G.bellmanConstraintPoly c))) ↔
      match c with
      | .inl (s, i) => MvPolynomial.eval assign (G.simplexSumPoly s i) = 0
      | .inr (.inl (s, ⟨i, a⟩)) => 0 ≤ MvPolynomial.eval assign (G.simplexNonnegPoly s i a)
      | .inr (.inr (.inl (s, i))) => MvPolynomial.eval assign (G.bellmanPoly s i) = 0
      | .inr (.inr (.inr (s, ⟨i, a⟩))) =>
          0 ≤ MvPolynomial.eval assign (G.bestResponsePoly s i a) := by
  rcases c with ⟨s, i⟩ | ⟨s, ⟨i, a⟩⟩ | ⟨s, i⟩ | ⟨s, ⟨i, a⟩⟩
  exacts [sign_eq_zero_iff, sign_nonneg_iff, sign_eq_zero_iff, sign_nonneg_iff]
theorem zz0m (assign : BellmanVar G → ℝ) :
    G.IsPolynomialBellmanSolution assign ↔ ∀ c : G.BellmanConstraint,
      G.bellmanConstraintAccepts c (polynomialSignPattern G.bellmanConstraintPoly assign c) := by
  constructor
  · rintro ⟨hsum, hnonneg, hbellman, hbest⟩ c
    rw [polynomialSignPattern, G.zz0f]
    rcases c with ⟨s, i⟩ | ⟨s, ⟨i, a⟩⟩ | ⟨s, i⟩ | ⟨s, ⟨i, a⟩⟩
    exacts [hsum s i, hnonneg s i a, hbellman s i, hbest s i a]
  · intro h
    refine ⟨fun s i => ?_, fun s i a => ?_, fun s i => ?_, fun s i a => ?_⟩
    · exact (G.zz0f assign
        (BellmanConstraint.simplexSum G s i)).1 (h _)
    · exact (G.zz0f assign
        (BellmanConstraint.simplexNonneg G s i a)).1 (h _)
    · exact (G.zz0f assign
        (BellmanConstraint.bellman G s i)).1 (h _)
    · exact (G.zz0f assign
        (BellmanConstraint.bestResponse G s i a)).1 (h _)
def polynomialBellmanSolutionSet : Set (BellmanVar G → ℝ) :=
  {assign | G.IsPolynomialBellmanSolution assign}
theorem zz1i :
    SignInvariant G.bellmanConstraintPoly G.polynomialBellmanSolutionSet := by
  intro x y hxy
  change G.IsPolynomialBellmanSolution x ↔ G.IsPolynomialBellmanSolution y
  rw [G.zz0m,
    G.zz0m, hxy]
end StochasticGame
end GameTheory
end
end

-- UniformEquilibrium: MathUE/AnalyticPowerNormalization.lean
section
noncomputable section
open Filter Set Topology
namespace Math
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
theorem zz3v {ell : ℝ → ℝ} {u : ℝ → E}
    (hell : AnalyticAt ℝ ell 0) (hu : AnalyticAt ℝ u 0) (hell0 : ell 0 = 0)
    (hell_pos : ∀ᶠ s in 𝓝[>] (0 : ℝ), 0 < ell s) :
    ∃ (q : ℕ) (psi : ℝ → ℝ) (eta : ℝ), 0 < q ∧ 0 < eta ∧ AnalyticAt ℝ psi 0 ∧ psi 0 = 0 ∧
      AnalyticAt ℝ (u ∘ psi) 0 ∧ (u ∘ psi) 0 = u 0 ∧
      ∀ t ∈ Ioo (0 : ℝ) eta, 0 < psi t ∧ ell (psi t) = t ^ q := by
  obtain ⟨q, b, hb, hb0, hf⟩ := hell.exists_eventuallyEq_pow_smul_nonzero_iff.mpr fun h =>
    ((h.filter_mono nhdsWithin_le_nhds).and hell_pos).exists.elim fun _ h => h.2.ne' h.1
  have hq : 0 < q :=
    Nat.pos_of_ne_zero fun h => hb0 (by simpa [h, hell0] using hf.self_of_nhds.symm)
  have hbr : ∀ᶠ s in 𝓝[>] (0 : ℝ), 0 < b s := by
    filter_upwards [hf.filter_mono nhdsWithin_le_nhds, hell_pos, self_mem_nhdsWithin]
      with s h1 h2 hs
    rw [h1, sub_zero, smul_eq_mul] at h2
    exact pos_of_mul_pos_right h2 (pow_pos hs q).le
  have hb0' : 0 < b 0 := lt_of_le_of_ne (ge_of_tendsto hb.continuousAt.continuousWithinAt
    (hbr.mono fun _ h => h.le)) hb0.symm
  let root : ℝ → ℝ := fun s => Real.exp (Real.log (b s) / (q : ℝ))
  have hroot : AnalyticAt ℝ root 0 := (hb.log hb0').div_const.rexp'
  have hroot_pow : ∀ᶠ s in 𝓝 (0 : ℝ), root s ^ q = b s := by
    filter_upwards [continuousAt_const.eventually_lt hb.continuousAt hb0'] with s hs
    rw [show root s ^ q = Real.exp (q * (Real.log (b s) / q)) from (Real.exp_nat_mul _ q).symm,
      mul_div_cancel₀ _ (Nat.cast_ne_zero.2 hq.ne' : (q : ℝ) ≠ 0),
      Real.exp_log hs]
  let rho : ℝ → ℝ := id * root
  have hrho : AnalyticAt ℝ rho 0 := analyticAt_id.mul hroot
  have hrho0 : rho 0 = 0 := by simp [rho]
  have hd : deriv rho 0 ≠ 0 := by
    have : HasDerivAt rho (root 0) 0 := by
      simpa [rho] using (hasDerivAt_id (𝕜 := ℝ) 0).mul hroot.hasStrictDerivAt.hasDerivAt
    rw [this.deriv]
    exact (Real.exp_pos _).ne'
  let psi : ℝ → ℝ := hrho.hasStrictDerivAt.localInverse rho (deriv rho 0) 0 hd
  have hpsi : AnalyticAt ℝ psi 0 := by simpa [psi, hrho0] using hrho.analyticAt_localInverse hd
  have hpsi0 : psi 0 = 0 := by
    have : psi (rho 0) = 0 := (hrho.hasStrictDerivAt.eventually_left_inverse hd).self_of_nhds
    simpa [hrho0] using this
  have hrho_psi : ∀ᶠ t in 𝓝 (0 : ℝ), rho (psi t) = t := by
    simpa [psi, hrho0] using hrho.hasStrictDerivAt.eventually_right_inverse hd
  have ht : Tendsto psi (𝓝 0) (𝓝 0) := hpsi.continuousAt.tendsto.mono_right (congrArg nhds hpsi0).le
  have hexact : ∀ᶠ t in 𝓝 (0 : ℝ), ell (psi t) = t ^ q := by
    filter_upwards [ht.eventually hf, ht.eventually hroot_pow, hrho_psi] with t h1 h2 h3
    rw [h1, sub_zero, smul_eq_mul, ← h2, ← mul_pow]
    exact congrArg (· ^ q) h3
  have hpos : ∀ᶠ t in 𝓝[>] (0 : ℝ), 0 < psi t := by
    filter_upwards [hrho_psi.filter_mono nhdsWithin_le_nhds, self_mem_nhdsWithin] with t h ht
    have : 0 < rho (psi t) := by rw [h]; exact ht
    exact pos_of_mul_pos_left (show 0 < psi t * root (psi t) by simpa [rho] using this)
      (Real.exp_pos _).le
  obtain ⟨eta, heta, hs⟩ :=
    mem_nhdsGT_iff_exists_Ioo_subset.mp (hpos.and (hexact.filter_mono nhdsWithin_le_nhds))
  exact ⟨q, psi, eta, hq, heta, hpsi, hpsi0, hu.comp_of_eq hpsi hpsi0, by simp [hpsi0],
    fun t ht => hs ht⟩
theorem exists_analytic_power_parameterization {A : Set (ℝ × E)} {ell : ℝ → ℝ} {u : ℝ → E}
    (hell : AnalyticAt ℝ ell 0) (hu : AnalyticAt ℝ u 0) (hell0 : ell 0 = 0)
    (hell_pos : ∀ᶠ s in 𝓝[>] (0 : ℝ), 0 < ell s)
    (harc : ∀ᶠ s in 𝓝[>] (0 : ℝ), (ell s, u s) ∈ A) :
    ∃ (q : ℕ) (gamma : ℝ → E) (eta : ℝ), 0 < q ∧ 0 < eta ∧ AnalyticAt ℝ gamma 0 ∧
      gamma 0 = u 0 ∧ ∀ t ∈ Ioo (0 : ℝ) eta, (t ^ q, gamma t) ∈ A := by
  obtain ⟨q, psi, eta, hq, heta, hpsi, hpsi0, hg, hg0, hn⟩ :=
    zz3v hell hu hell0 hell_pos
  have hn' : ∀ᶠ t in 𝓝[>] (0 : ℝ), 0 < psi t ∧ ell (psi t) = t ^ q :=
    eventually_of_mem (Ioo_mem_nhdsGT heta) hn
  have ht : Tendsto psi (𝓝[>] 0) (𝓝[>] 0) := tendsto_nhdsWithin_iff.mpr
    ⟨(hpsi.continuousAt.tendsto.mono_right (congrArg nhds hpsi0).le).mono_left
      nhdsWithin_le_nhds, hn'.mono fun _ h => h.1⟩
  obtain ⟨eta', heta', hs⟩ := mem_nhdsGT_iff_exists_Ioo_subset.mp
    (show ∀ᶠ t in 𝓝[>] (0 : ℝ), (t ^ q, (u ∘ psi) t) ∈ A by
      filter_upwards [hn', ht.eventually harc] with t h1 h2
      simpa [← h1.2] using h2)
  exact ⟨q, u ∘ psi, eta', hq, heta', hg, hg0, fun t ht => hs ht⟩
end Math
end
end

-- UniformEquilibrium: MathUE/AnalyticCoordinateCurve.lean
section
noncomputable section
open Filter Set Topology
namespace Math
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
def HasPositiveCoordinateAnalyticArcAt
    (A : Set E) (coordinate : E →L[ℝ] ℝ) (x₀ : E) : Prop :=
  ∃ (arc : ℝ → E) (eta : ℝ),
    0 < eta ∧
      AnalyticAt ℝ arc 0 ∧
      arc 0 = x₀ ∧
      coordinate x₀ = 0 ∧
      ∀ t ∈ Ioo (0 : ℝ) eta,
        arc t ∈ A ∧ 0 < coordinate (arc t)
def HasAnalyticPowerCurveAt
    (A : Set E) (coordinate : E →L[ℝ] ℝ) (x₀ : E) : Prop :=
  ∃ (q : ℕ) (gamma : ℝ → E) (eta : ℝ),
    0 < q ∧
      0 < eta ∧
      AnalyticAt ℝ gamma 0 ∧
      gamma 0 = x₀ ∧
      ∀ t ∈ Ioo (0 : ℝ) eta,
        gamma t ∈ A ∧ coordinate (gamma t) = t ^ q
theorem HasPositiveCoordinateAnalyticArcAt.mono {A B : Set E} {coordinate : E →L[ℝ] ℝ} {x₀ : E}
    (h : HasPositiveCoordinateAnalyticArcAt A coordinate x₀) (hAB : A ⊆ B) :
    HasPositiveCoordinateAnalyticArcAt B coordinate x₀ :=
  let ⟨arc, eta, heta, harc, harc0, hcoordinate0, hmem⟩ := h
  ⟨arc, eta, heta, harc, harc0, hcoordinate0, fun t ht => ⟨hAB (hmem t ht).1, (hmem t ht).2⟩⟩
theorem HasPositiveCoordinateAnalyticArcAt.toHasAnalyticPowerCurveAt {A : Set E}
    {coordinate : E →L[ℝ] ℝ} {x₀ : E} (h : HasPositiveCoordinateAnalyticArcAt A coordinate x₀) :
    HasAnalyticPowerCurveAt A coordinate x₀ := by
  obtain ⟨arc, eta, heta, harc, harc0, hcoordinate0, hmem⟩ := h
  let graphSet : Set (ℝ × E) := {p | p.2 ∈ A ∧ coordinate p.2 = p.1}
  let ell : ℝ → ℝ := fun t => coordinate (arc t)
  have hell : AnalyticAt ℝ ell 0 := by
    change AnalyticAt ℝ (coordinate ∘ arc) 0
    exact (coordinate.analyticAt (arc 0)).comp harc
  have hell_pos : ∀ᶠ t in 𝓝[>] (0 : ℝ), 0 < ell t := by
    filter_upwards [Ioo_mem_nhdsGT heta] with t ht
    exact (hmem t ht).2
  have hgraph : ∀ᶠ t in 𝓝[>] (0 : ℝ), (ell t, arc t) ∈ graphSet := by
    filter_upwards [Ioo_mem_nhdsGT heta] with t ht
    exact ⟨(hmem t ht).1, rfl⟩
  obtain ⟨q, gamma, eta', hq, heta', hgamma, hgamma0, hnormalized⟩ :=
    exists_analytic_power_parameterization (A := graphSet) hell harc
      (by simp [ell, harc0, hcoordinate0]) hell_pos hgraph
  exact ⟨q, gamma, eta', hq, heta', hgamma, hgamma0.trans harc0, hnormalized⟩
end Math
end
end

-- UniformEquilibrium: UniformEquilibrium/VanishingDiscount/Bellman/Germ.lean
section
noncomputable section
open _root_.Math Set
namespace GameTheory
namespace StochasticGame
variable {ι : Type} (G : StochasticGame ι) [Fintype G.State] [Fintype ι] [DecidableEq ι]
  [∀ i, Fintype (G.Act i)] [∀ i, DecidableEq (G.Act i)]
abbrev BellmanVarCode := (G.State × (Σ i : ι, G.Act i)) ⊕ ((G.State × ι) ⊕ Unit)
def bellmanVarEquiv : BellmanVar G ≃ G.BellmanVarCode where
  toFun
    | .mix s i a => .inl (s, ⟨i, a⟩)
    | .val s i => .inr (.inl (s, i))
    | .disc => .inr (.inr ())
  invFun
    | .inl (s, ⟨i, a⟩) => .mix s i a
    | .inr (.inl (s, i)) => .val s i
    | .inr (.inr ()) => .disc
  left_inv v := by cases v <;> rfl
  right_inv code := by
    rcases code with code | code
    · rcases code with ⟨s, i, a⟩
      rfl
    · rcases code with code | code
      · rcases code with ⟨s, i⟩
        rfl
      · rcases code with ⟨⟩
        rfl
noncomputable instance instFintypeBellmanVar : Fintype (BellmanVar G) :=
  Fintype.ofEquiv G.BellmanVarCode G.bellmanVarEquiv.symm
def bellmanDiscountCoordinate : (BellmanVar G → ℝ) →L[ℝ] ℝ :=
  ContinuousLinearMap.proj BellmanVar.disc
omit [Fintype G.State] [Fintype ι] [DecidableEq ι] [∀ i, Fintype (G.Act i)]
  [∀ i, DecidableEq (G.Act i)] in
@[simp]
theorem bellmanDiscountCoordinate_apply (assign : BellmanVar G → ℝ) :
    G.bellmanDiscountCoordinate assign = assign BellmanVar.disc :=
  rfl
structure AnalyticBellmanGerm where
  ramification : ℕ
  radius : ℝ
  assignment : ℝ → (BellmanVar G → ℝ)
  ramification_pos : 0 < ramification
  radius_pos : 0 < radius
  analytic_assignment : AnalyticAt ℝ assignment 0
  solution : ∀ t ∈ Ioo (0 : ℝ) radius, G.IsPolynomialBellmanSolution (assignment t)
  discountCoordinate : ∀ t ∈ Ioo (0 : ℝ) radius, assignment t BellmanVar.disc = t ^ ramification
namespace AnalyticBellmanGerm
variable {G}
def endpoint (germ : G.AnalyticBellmanGerm) : BellmanVar G → ℝ :=
  germ.assignment 0
theorem analytic_coordinate (germ : G.AnalyticBellmanGerm) (v : BellmanVar G) :
    AnalyticAt ℝ (fun t => germ.assignment t v) 0 := by
  exact ((ContinuousLinearMap.proj v).analyticAt (germ.assignment 0)).comp germ.analytic_assignment
theorem bellmanDecodeDiscount_eq (germ : G.AnalyticBellmanGerm) {t : ℝ}
    (ht : t ∈ Ioo (0 : ℝ) germ.radius) :
    G.bellmanDecodeDiscount (germ.assignment t) = 1 - t ^ germ.ramification := by
  rw [bellmanDecodeDiscount, germ.discountCoordinate t ht]
theorem zz49 (germ : G.AnalyticBellmanGerm) {t : ℝ}
    (ht : t ∈ Ioo (0 : ℝ) germ.radius) :
    G.IsDiscountedStationaryBellmanEq (1 - t ^ germ.ramification)
      (G.bellmanDecodeProfile (germ.solution t ht)) (G.bellmanDecodeValue (germ.assignment t)) := by
  have h := G.zz43 (germ.solution t ht)
  rwa [germ.bellmanDecodeDiscount_eq ht] at h
end AnalyticBellmanGerm
theorem exists_analyticBellmanGerm_of_powerCurve {assign₀ : BellmanVar G → ℝ}
    (hcurve : HasAnalyticPowerCurveAt G.polynomialBellmanSolutionSet
      G.bellmanDiscountCoordinate assign₀) :
    ∃ germ : G.AnalyticBellmanGerm, germ.endpoint = assign₀ := by
  obtain ⟨q, gamma, eta, hq, heta, hgamma, h0, hmem⟩ := hcurve
  exact ⟨⟨q, eta, gamma, hq, heta, hgamma, fun t ht => (hmem t ht).1,
    fun t ht => by simpa using (hmem t ht).2⟩, h0⟩
noncomputable def analyticBellmanGermOfPowerCurve {assign₀ : BellmanVar G → ℝ}
    (hcurve : HasAnalyticPowerCurveAt G.polynomialBellmanSolutionSet
      G.bellmanDiscountCoordinate assign₀) : G.AnalyticBellmanGerm :=
  (G.exists_analyticBellmanGerm_of_powerCurve hcurve).choose
end StochasticGame
end GameTheory
end
end

-- UniformEquilibrium: UniformEquilibrium/VanishingDiscount/Fink/LimitCore.lean
section
noncomputable section
namespace GameTheory
namespace StochasticGame
open Filter
open _root_.Math.Probability Math.PMFProduct
open Math.ProbabilityMassFunction
variable {ι : Type}
def approachOneDiscount (n : ℕ) : ℝ := (n : ℝ) / (n + 1)
theorem approachOneDiscount_nonneg (n : ℕ) : 0 ≤ approachOneDiscount n :=
  div_nonneg (Nat.cast_nonneg n) (by positivity)
theorem zz39 (n : ℕ) : approachOneDiscount n < 1 := by
  rw [approachOneDiscount, div_lt_one (by positivity)]
  exact_mod_cast Nat.lt_succ_self n
theorem approachOneDiscount_le_one (n : ℕ) : approachOneDiscount n ≤ 1 :=
  (zz39 n).le
theorem tendsto_approachOneDiscount : Tendsto approachOneDiscount atTop (nhds 1) := by
  have hrepr : approachOneDiscount = fun n : ℕ => 1 - 1 / ((n : ℝ) + 1) := by
    funext n
    rw [approachOneDiscount]
    field_simp
    ring
  have hone : Tendsto (fun _ : ℕ => (1 : ℝ)) atTop (nhds 1) := tendsto_const_nhds
  rw [hrepr]
  simpa using hone.sub (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ))
end StochasticGame
end GameTheory
end
end

-- UniformEquilibrium: UniformEquilibrium/VanishingDiscount/Bellman/CurveGate.lean
section
noncomputable section
open Filter _root_.Math _root_.Math.Probability Math.PolynomialSignCell Set Topology
namespace GameTheory
namespace StochasticGame
variable {ι : Type} (G : StochasticGame ι)
  [Fintype G.State] [Fintype ι] [DecidableEq ι]
  [∀ i, Fintype (G.Act i)] [∀ i, DecidableEq (G.Act i)]
theorem exists_vanishingDiscount_bellmanSignCell
    (hend : (∃ assign₀ : BellmanVar G → ℝ, assign₀ BellmanVar.disc = 0 ∧ assign₀ ∈ closure
      (G.polynomialBellmanSolutionSet ∩ {assign | 0 < assign BellmanVar.disc}))) :
    ∃ (assign₀ : BellmanVar G → ℝ) (τ : SignPattern G.BellmanConstraint),
      assign₀ BellmanVar.disc = 0 ∧
        signCell G.bellmanConstraintPoly τ ⊆ G.polynomialBellmanSolutionSet ∧
        assign₀ ∈ closure (signCell G.bellmanConstraintPoly τ ∩
          {assign | 0 < assign BellmanVar.disc}) := by
  obtain ⟨assign₀, hdisc, hclosure⟩ := hend
  rw [signInvariant_eq_iUnion_signCell G.zz1i, iUnion₂_inter,
    Finset.closure_biUnion _ (fun τ => signCell G.bellmanConstraintPoly τ ∩
      {assign | 0 < assign BellmanVar.disc}), mem_iUnion₂] at hclosure
  obtain ⟨τ, hτ, hcell⟩ := hclosure
  exact ⟨assign₀, τ, hdisc,
    zz1x G.zz1i hτ, hcell⟩
def HasBellmanSignCellCurveSelection : Prop :=
  ∀ (assign₀ : BellmanVar G → ℝ)
      (τ : SignPattern G.BellmanConstraint),
    assign₀ BellmanVar.disc = 0 →
    assign₀ ∈ closure
      (signCell G.bellmanConstraintPoly τ ∩
        {assign | 0 < assign BellmanVar.disc}) →
    HasPositiveCoordinateAnalyticArcAt
      (signCell G.bellmanConstraintPoly τ)
      G.bellmanDiscountCoordinate assign₀
theorem exists_analyticBellmanGerm [∀ i, Nonempty (G.Act i)]
    (hend : (∃ assign₀ : BellmanVar G → ℝ, assign₀ BellmanVar.disc = 0 ∧ assign₀ ∈ closure
      (G.polynomialBellmanSolutionSet ∩ {assign | 0 < assign BellmanVar.disc})))
    (hselection : G.HasBellmanSignCellCurveSelection) : Nonempty G.AnalyticBellmanGerm := by
  obtain ⟨assign₀, τ, hdisc, hsubset, hclosure⟩ := G.exists_vanishingDiscount_bellmanSignCell hend
  exact ⟨G.analyticBellmanGermOfPowerCurve
    ((hselection assign₀ τ hdisc hclosure).mono hsubset).toHasAnalyticPowerCurveAt⟩
end StochasticGame
end GameTheory
end
end

-- UniformEquilibrium: MathUE/CurveSelection/KaehlerAlgebraicity.lean
section
noncomputable section
open Algebra Set TensorProduct
namespace Math
namespace CurveSelection.KaehlerAlgebraicity
theorem mvPolynomial_D_X_ne_zero (K : Type*) [Field K] :
    KaehlerDifferential.D K (MvPolynomial Unit K) (MvPolynomial.X ()) ≠ 0 := fun h => by
  simpa using congrArg (fun z => (KaehlerDifferential.mvPolynomialBasis K Unit).repr z ()) h
theorem adjoin_singleton_D_ne_zero {K L : Type*} [Field K] [Field L] [Algebra K L] (q : L)
    (hq : Transcendental K q) :
    let S := IntermediateField.adjoin K ({q} : Set L)
    KaehlerDifferential.D K S (⟨q, IntermediateField.mem_adjoin_simple_self K q⟩ : S) ≠ 0 := by
  dsimp only
  let x : Unit → L := fun _ => q
  have hx : AlgebraicIndependent K x := algebraicIndependent_unique_type_iff.2 hq
  have hrange : Set.range x = {q} := by
    ext y
    simp [x]
  let A := MvPolynomial Unit K
  let F := FractionRing A
  let S := IntermediateField.adjoin K ({q} : Set L)
  let e : F ≃ₐ[K] S := hx.aevalEquivField.trans
    (IntermediateField.equivOfEq (congrArg (IntermediateField.adjoin K) hrange))
  let : Algebra A S := (e.toRingHom.comp (algebraMap A F)).toAlgebra
  let eA : F ≃ₐ[A] S := { e with commutes' := fun a => rfl }
  let : IsFractionRing A S := IsFractionRing.of_algEquiv eA
  have : IsScalarTower K A S := by
    refine IsScalarTower.of_algebraMap_eq fun k => ?_
    change algebraMap K S k = e (algebraMap A F (MvPolynomial.C k))
    rw [MvPolynomial.C_eq_algebraMap, ← IsScalarTower.algebraMap_apply K A F]
    exact (e.commutes k).symm
  have hmap : Function.Injective (KaehlerDifferential.map K K A S) := by
    rw [IsLocalizedModule.injective_iff_isRegular (nonZeroDivisors A)]
    exact fun c => IsSMulRegular.of_ne_zero (mem_nonZeroDivisors_iff_ne_zero.mp c.property)
  have hDX : KaehlerDifferential.D K S (algebraMap A S (MvPolynomial.X ())) ≠ 0 := by
    intro hzero
    apply mvPolynomial_D_X_ne_zero K
    have hbase : KaehlerDifferential.D K A (MvPolynomial.X ()) = 0 := by
      apply hmap
      simpa using hzero
    simpa [A] using hbase
  have hqS : q ∈ S := IntermediateField.mem_adjoin_simple_self K q
  have halgebraMapX : algebraMap A S (MvPolynomial.X ()) = (⟨q, hqS⟩ : S) := by
    apply Subtype.ext
    change e (algebraMap A F (MvPolynomial.X ())) = q
    simp [e, A, F, S, x, hx.aevalEquivField_algebraMap_apply_coe]
  simpa [halgebraMapX] using hDX
set_option synthInstance.maxHeartbeats 200000 in
theorem isAlgebraic_of_kaehlerDifferential_eq_zero {K L : Type*} [Field K] [Field L] [CharZero K]
    [Algebra K L] [Algebra.EssFiniteType K L] (q : L) (hq : KaehlerDifferential.D K L q = 0) :
    IsAlgebraic K q := by
  by_contra hqalg
  let S := IntermediateField.adjoin K ({q} : Set L)
  let qS : S := ⟨q, IntermediateField.mem_adjoin_simple_self K q⟩
  have hDqS : KaehlerDifferential.D K S qS ≠ 0 := by
    simpa [S, qS] using adjoin_singleton_D_ne_zero q hqalg
  let : Algebra S L := S.toSubalgebra.toAlgebra
  have : IsScalarTower K S L := IsScalarTower.of_algebraMap_eq fun _ => rfl
  let : Algebra.EssFiniteType S L := Algebra.EssFiniteType.of_comp K S L
  let : Algebra.FormallySmooth S L := Algebra.FormallySmooth.of_perfectField
  have hbaseChange : Function.Injective (KaehlerDifferential.mapBaseChange K S L) := by
    rw [injective_iff_map_eq_zero]
    intro z hz
    obtain ⟨w, rfl⟩ := (Algebra.H1Cotangent.exact_δ_mapBaseChange K S L z).mp hz
    rw [Subsingleton.elim w 0, map_zero]
  have htensor : Function.Injective (fun z : Ω[S⁄K] => (1 : L) ⊗ₜ[S] z) :=
    Module.FaithfullyFlat.tensorProduct_mk_injective Ω[S⁄K]
  have hmap : Function.Injective (KaehlerDifferential.map K K S L) := by
    intro a b hab
    apply htensor
    apply hbaseChange
    simpa using hab
  apply hDqS
  apply hmap
  simpa [qS, S] using hq
end CurveSelection.KaehlerAlgebraicity
end Math
end
end

-- UniformEquilibrium: MathUE/CurveSelection/LexDifferential.lean
section
noncomputable section
open Set
namespace Math
namespace CurveSelection.Internal.LexDifferential
open MvPolynomial
theorem derivation_eval₂ {K L M σ : Type*} [CommRing K] [CommRing L] [Algebra K L]
    [AddCommGroup M] [Module L M] [Module K M] [Fintype σ] (D : Derivation K L M) (x : σ → L)
    (P : MvPolynomial σ K) :
    D (eval₂ (algebraMap K L) x P) = ∑ j : σ, eval₂ (algebraMap K L) x (pderiv j P) • D (x j) := by
  classical
  induction P using MvPolynomial.induction_on with
  | C a => simp
  | add P Q hP hQ =>
    rw [eval₂_add, D.map_add, hP, hQ]
    simp only [map_add, eval₂_add, add_smul, Finset.sum_add_distrib]
  | mul_X P j hP =>
    rw [eval₂_mul, eval₂_X, D.leibniz, hP]
    simp only [pderiv_mul, eval₂_add, eval₂_mul, eval₂_X, pderiv_X, Pi.single_apply, add_smul,
      Finset.sum_add_distrib]
    rw [Finset.smul_sum, add_comm]
    apply congrArg₂ (· + ·)
    · exact Finset.sum_congr rfl fun i _ => by simp [smul_smul, mul_comm]
    · rw [Finset.sum_eq_single j]
      · simp
      · intro i _ hij
        simp [Ne.symm hij]
      · simp
theorem derivation_eval₂_eq_sum_of_gradientCombination {K L M σ I : Type*} [CommRing K]
    [CommRing L] [Algebra K L] [AddCommGroup M] [Module L M] [Module K M] [Finite σ] [Fintype I]
    (D : Derivation K L M) (x : σ → L) (Q : MvPolynomial σ K) (P : I → MvPolynomial σ K)
    (Λ : I → L) (hgradient : ∀ k, eval₂ (algebraMap K L) x (pderiv k Q) =
      ∑ i : I, Λ i * eval₂ (algebraMap K L) x (pderiv k (P i))) :
    D (eval₂ (algebraMap K L) x Q) = ∑ i : I, Λ i • D (eval₂ (algebraMap K L) x (P i)) := by
  let : Fintype σ := Fintype.ofFinite σ
  rw [derivation_eval₂ D x Q]
  conv_lhs => enter [2, k]; rw [hgradient k]
  simp only [Finset.sum_smul, mul_smul]
  rw [Finset.sum_comm]
  exact Finset.sum_congr rfl fun i _ => by rw [derivation_eval₂ D x (P i), Finset.smul_sum]
theorem zz3r {K L σ I : Type*} [Field K] [Field L]
    [CharZero K] [Algebra K L] [Algebra.EssFiniteType K L] [Finite σ] [Fintype I] (x : σ → L)
    (P : I → MvPolynomial σ K) (hzero : ∀ i, eval₂ (algebraMap K L) x (P i) = 0)
    (Q : MvPolynomial σ K) (Λ : I → L) (hcritical : ∀ k, eval₂ (algebraMap K L) x (pderiv k Q) =
      ∑ i : I, Λ i * eval₂ (algebraMap K L) x (pderiv k (P i))) :
    IsAlgebraic K (eval₂ (algebraMap K L) x Q) := by
  let : Fintype σ := Fintype.ofFinite σ
  let D : Derivation K L Ω[L⁄K] := KaehlerDifferential.D K L
  have hQ : D (eval₂ (algebraMap K L) x Q) = 0 := by
    rw [derivation_eval₂_eq_sum_of_gradientCombination D x Q P Λ hcritical]
    simp [hzero]
  exact CurveSelection.KaehlerAlgebraicity.isAlgebraic_of_kaehlerDifferential_eq_zero _ hQ
end CurveSelection.Internal.LexDifferential
end Math
end
end

-- UniformEquilibrium: MathUE/CurveSelection/AmbientCriticalAlgebraicity.lean
section
noncomputable section
namespace Math
namespace CurveSelection.AmbientCriticalAlgebraicity
open MvPolynomial
theorem zz1v {K H σ I : Type*} [Field K]
    [Field H] [CharZero K] [Algebra K H] [Finite σ] [Fintype I] (x : σ → H)
    (P : I → MvPolynomial σ K) (hzero : ∀ i, eval₂ (algebraMap K H) x (P i) = 0)
    (Q : MvPolynomial σ K) (Λ : I → H) (hcritical : ∀ k, eval₂ (algebraMap K H) x (pderiv k Q) =
      ∑ i : I, Λ i * eval₂ (algebraMap K H) x (pderiv k (P i))) :
    IsAlgebraic K (eval₂ (algebraMap K H) x Q) := by
  classical
  let : Fintype σ := Fintype.ofFinite σ
  let generator : σ ⊕ I → H := Sum.elim x Λ
  let E : IntermediateField K H := IntermediateField.adjoin K (Set.range generator)
  let xE : σ → E := fun k =>
    ⟨x k, IntermediateField.subset_adjoin K (Set.range generator) ⟨Sum.inl k, rfl⟩⟩
  let ΛE : I → E := fun i =>
    ⟨Λ i, IntermediateField.subset_adjoin K (Set.range generator) ⟨Sum.inr i, rfl⟩⟩
  let : Algebra.EssFiniteType K E := IntermediateField.essFiniteType_iff.mpr
    (IntermediateField.fg_adjoin_of_finite (Set.finite_range generator))
  have heval (R : MvPolynomial σ K) :
      E.val.toRingHom (eval₂ (algebraMap K E) xE R) = eval₂ (algebraMap K H) x R :=
    (eval₂_comp_left E.val.toRingHom (algebraMap K E) xE R).trans (by congr)
  have hzeroE (i) : eval₂ (algebraMap K E) xE (P i) = 0 := by
    apply E.val.injective
    rw [map_zero, heval]
    exact hzero i
  have hcriticalE (k) : eval₂ (algebraMap K E) xE (pderiv k Q) =
      ∑ i : I, ΛE i * eval₂ (algebraMap K E) xE (pderiv k (P i)) := by
    apply E.val.injective
    rw [heval, map_sum]
    simp_rw [map_mul, heval]
    exact hcritical k
  have hqH := (isAlgebraic_algHom_iff E.val E.val.injective).mpr
    (Internal.LexDifferential.zz3r xE P hzeroE Q ΛE
      hcriticalE)
  change IsAlgebraic K (E.val.toRingHom (eval₂ (algebraMap K E) xE Q)) at hqH
  rwa [heval] at hqH
end CurveSelection.AmbientCriticalAlgebraicity
end Math
end
end

-- UniformEquilibrium: MathUE/CurveSelection/AlgebraicRelation.lean
section
noncomputable section
open Polynomial
namespace Math
namespace CurveSelection.AlgebraicRelation
theorem zz1y {R K L : Type*} [CommRing R] [IsDomain R]
    [Field K] [Algebra R K] [IsFractionRing R K] [CharZero K] [Field L] [Algebra K L] (q : L)
    (hq : IsAlgebraic K q) :
    ∃ Q : R[X], Q ≠ 0 ∧ aeval q (Q.map (algebraMap R K)) = 0 ∧
      aeval q (Q.derivative.map (algebraMap R K)) ≠ 0 := by
  let m : K[X] := minpoly K q
  have hqInt : IsIntegral K q := hq.isIntegral
  have hm0 : m ≠ 0 := minpoly.ne_zero hqInt
  have hmroot : aeval q m = 0 := minpoly.aeval K q
  have hmderiv : aeval q m.derivative ≠ 0 :=
    (minpoly.irreducible hqInt).separable.aeval_derivative_ne_zero hmroot
  obtain ⟨d, hd⟩ := IsLocalization.exist_integer_multiples (nonZeroDivisors R) m.support m.coeff
  have hcoeff (i : ℕ) : IsLocalization.IsInteger R ((d : R) • m.coeff i) := by
    by_cases hi : i ∈ m.support
    · exact hd i hi
    · rw [notMem_support_iff.mp hi, smul_zero]
      exact IsLocalization.isInteger_zero
  let D : K := algebraMap R K (d : R)
  have hD : D ≠ 0 := fun hD0 =>
    nonZeroDivisors.coe_ne_zero d (IsFractionRing.injective R K (by simp [D] at hD0))
  have hlifts : C D * m ∈ lifts (algebraMap R K) := by
    refine (lifts_iff_coeff_lifts _).2 fun i => ?_
    rw [coeff_C_mul]
    obtain ⟨a, ha⟩ := hcoeff i
    exact ⟨a, by simpa [D, Algebra.smul_def] using ha⟩
  obtain ⟨Q, hQmap⟩ := (mem_lifts _).mp hlifts
  refine ⟨Q, fun hQ =>
    mul_ne_zero (C_ne_zero.mpr hD) hm0 (by rw [← hQmap, hQ, Polynomial.map_zero]),
    by rw [hQmap, map_mul, aeval_C, hmroot, mul_zero], ?_⟩
  rw [show Q.derivative.map (algebraMap R K) = C D * m.derivative by
    rw [← derivative_map, hQmap, derivative_mul]; simp, map_mul, aeval_C]
  exact mul_ne_zero ((_root_.map_ne_zero (algebraMap K L)).2 hD) hmderiv
end CurveSelection.AlgebraicRelation
end Math
end
end

-- UniformEquilibrium: MathUE/CurveSelection/FunctionField.lean
section
noncomputable section
open Set Polynomial
namespace Math
namespace CurveSelection.FunctionField
section
variable {σ : Type*} (J : Ideal (MvPolynomial σ ℝ))
def parameterPolynomialHom (parameter : σ) : ℝ[X] →+* (MvPolynomial σ ℝ ⧸ J) :=
  (Ideal.Quotient.mk J).comp
    (Polynomial.aeval (MvPolynomial.X parameter)).toRingHom
abbrev parameterPolynomialAlgebra (parameter : σ) : Algebra ℝ[X] (MvPolynomial σ ℝ ⧸ J) :=
  (parameterPolynomialHom J parameter).toAlgebra
theorem parameterPolynomialHom_injective (parameter : σ)
    (hparameter : ∀ p : ℝ[X], aeval (MvPolynomial.X parameter) p ∈ J ↔ p = 0) :
    Function.Injective (parameterPolynomialHom J parameter) := by
  refine (injective_iff_map_eq_zero _).2 fun p hp => (hparameter p).1 ?_
  rw [← Ideal.Quotient.eq_zero_iff_mem]
  exact hp
def parameterToFunctionFieldHom [J.IsPrime] (parameter : σ) :
    ℝ[X] →+* FractionRing (MvPolynomial σ ℝ ⧸ J) :=
  (algebraMap
      (MvPolynomial σ ℝ ⧸ J)
      (FractionRing (MvPolynomial σ ℝ ⧸ J))).comp
    (parameterPolynomialHom J parameter)
def quotientCoordinate [J.IsPrime] (i : σ) : FractionRing (MvPolynomial σ ℝ ⧸ J) :=
  algebraMap
      (MvPolynomial σ ℝ ⧸ J)
      (FractionRing (MvPolynomial σ ℝ ⧸ J))
    (Ideal.Quotient.mk J (MvPolynomial.X i))
variable [J.IsPrime] (parameter : σ)
  (hparameter : ∀ p : ℝ[X], aeval (MvPolynomial.X parameter) p ∈ J ↔ p = 0)
include hparameter
theorem parameterToFunctionFieldHom_injective :
    Function.Injective (parameterToFunctionFieldHom J parameter) :=
  (IsFractionRing.injective (MvPolynomial σ ℝ ⧸ J) (FractionRing (MvPolynomial σ ℝ ⧸ J))).comp
    (parameterPolynomialHom_injective J parameter hparameter)
def parameterFractionRingHom : FractionRing ℝ[X] →+* FractionRing (MvPolynomial σ ℝ ⧸ J) :=
  IsFractionRing.lift
    (parameterToFunctionFieldHom_injective
      J parameter hparameter)
abbrev parameterFractionRingAlgebra :
    Algebra (FractionRing ℝ[X]) (FractionRing (MvPolynomial σ ℝ ⧸ J)) :=
  (parameterFractionRingHom J parameter hparameter).toAlgebra
set_option synthInstance.maxHeartbeats 200000 in
theorem adjoin_range_quotientCoordinate_eq_top :
    letI : Algebra (FractionRing ℝ[X]) (FractionRing (MvPolynomial σ ℝ ⧸ J)) :=
      parameterFractionRingAlgebra J parameter hparameter
    IntermediateField.adjoin (FractionRing ℝ[X]) (Set.range (quotientCoordinate J)) = ⊤ := by
  let : Algebra (FractionRing ℝ[X]) (FractionRing (MvPolynomial σ ℝ ⧸ J)) :=
    parameterFractionRingAlgebra J parameter hparameter
  let A := MvPolynomial σ ℝ ⧸ J
  let L := FractionRing A
  let K := FractionRing ℝ[X]
  let F : IntermediateField K L := IntermediateField.adjoin K (Set.range (quotientCoordinate J))
  have hpoly (P : MvPolynomial σ ℝ) : algebraMap A L (Ideal.Quotient.mk J P) ∈ F := by
    induction P using MvPolynomial.induction_on with
    | C r =>
      have heq : algebraMap A L (Ideal.Quotient.mk J (MvPolynomial.C r)) =
          algebraMap K L (algebraMap ℝ[X] K (C r)) := by
        rw [show algebraMap K L = parameterFractionRingHom J parameter hparameter from
          RingHom.algebraMap_toAlgebra _, parameterFractionRingHom, IsFractionRing.lift_algebraMap]
        simp [A, L, parameterToFunctionFieldHom, parameterPolynomialHom]
      rw [heq]
      exact F.algebraMap_mem _
    | add P Q hP hQ => simpa only [map_add] using F.add_mem hP hQ
    | mul_X P i hP =>
      simpa only [map_mul, quotientCoordinate] using F.mul_mem hP
        (IntermediateField.subset_adjoin K (Set.range (quotientCoordinate J))
          (Set.mem_range_self i))
  refine top_unique fun z _ => ?_
  obtain ⟨a, b, -, rfl⟩ := IsFractionRing.div_surjective A z
  obtain ⟨P, rfl⟩ := Ideal.Quotient.mk_surjective a
  obtain ⟨Q, rfl⟩ := Ideal.Quotient.mk_surjective b
  exact F.div_mem (hpoly P) (hpoly Q)
end
theorem essFiniteType_parameterFunctionField {σ : Type*} [Finite σ] (J : Ideal (MvPolynomial σ ℝ))
    [J.IsPrime] (parameter : σ)
    (hparameter : ∀ p : ℝ[X], aeval (MvPolynomial.X parameter) p ∈ J ↔ p = 0) :
    letI : Algebra (FractionRing ℝ[X]) (FractionRing (MvPolynomial σ ℝ ⧸ J)) :=
      parameterFractionRingAlgebra J parameter hparameter
    Algebra.EssFiniteType (FractionRing ℝ[X]) (FractionRing (MvPolynomial σ ℝ ⧸ J)) := by
  let : Algebra (FractionRing ℝ[X]) (FractionRing (MvPolynomial σ ℝ ⧸ J)) :=
    parameterFractionRingAlgebra J parameter hparameter
  refine IntermediateField.fg_top_iff.mp ?_
  rw [← adjoin_range_quotientCoordinate_eq_top J parameter hparameter]
  exact IntermediateField.fg_adjoin_of_finite (Set.finite_range (quotientCoordinate J))
end CurveSelection.FunctionField
end Math
end
end

-- UniformEquilibrium: MathUE/CurveSelection/GermComponent.lean
section
noncomputable section
open Filter
namespace Math
namespace CurveSelection.Internal.GermComponent
abbrev sequenceUltrafilter : Ultrafilter ℕ :=
  hyperfilter ℕ
def germConstRingHom : ℝ →+* Filter.Germ (sequenceUltrafilter : Filter ℕ) ℝ :=
  (Filter.Germ.coeRingHom (sequenceUltrafilter : Filter ℕ)).comp (Pi.constRingHom ℕ ℝ)
local instance germAlgebra : Algebra ℝ (Filter.Germ (sequenceUltrafilter : Filter ℕ) ℝ) :=
  germConstRingHom.toAlgebra
def sequenceGermEval {σ : Type*} (x : ℕ → (σ → ℝ)) :
    MvPolynomial σ ℝ →ₐ[ℝ] Filter.Germ (sequenceUltrafilter : Filter ℕ) ℝ :=
  MvPolynomial.aeval fun j => ((fun n => x n j) : Filter.Germ (sequenceUltrafilter : Filter ℕ) ℝ)
theorem zz1m {σ : Type*} (x : ℕ → (σ → ℝ)) (P : MvPolynomial σ ℝ) :
    sequenceGermEval x P =
      ((fun n => MvPolynomial.eval (x n) P) : Filter.Germ (sequenceUltrafilter : Filter ℕ) ℝ) := by
  induction P using MvPolynomial.induction_on with
  | C a =>
    rw [MvPolynomial.C_eq_algebraMap, (sequenceGermEval x).commutes a]
    change ((fun _ : ℕ => a) : Filter.Germ (sequenceUltrafilter : Filter ℕ) ℝ) = _
    exact Filter.Germ.coe_eq.2 (Eventually.of_forall fun n => by simp)
  | add P Q hP hQ =>
    rw [map_add, hP, hQ, ← Filter.Germ.coe_add]
    exact Filter.Germ.coe_eq.2 (Eventually.of_forall fun n => by simp)
  | mul_X P j hP =>
    rw [map_mul, hP, show sequenceGermEval x (MvPolynomial.X j) =
      ((fun n => x n j) : Filter.Germ (sequenceUltrafilter : Filter ℕ) ℝ) by
        simp [sequenceGermEval], ← Filter.Germ.coe_mul]
    exact Filter.Germ.coe_eq.2 (Eventually.of_forall fun n => by simp)
def sequenceGermIdeal {σ : Type*} (x : ℕ → (σ → ℝ)) : Ideal (MvPolynomial σ ℝ) :=
  RingHom.ker (sequenceGermEval x).toRingHom
theorem sequenceGermIdeal_isPrime {σ : Type*} (x : ℕ → (σ → ℝ)) :
    (sequenceGermIdeal x).IsPrime :=
  RingHom.ker_isPrime (sequenceGermEval x).toRingHom
theorem zz0d {σ : Type*} (x : ℕ → (σ → ℝ)) (P : MvPolynomial σ ℝ) :
    P ∈ sequenceGermIdeal x ↔
      ∀ᶠ n in (sequenceUltrafilter : Filter ℕ), MvPolynomial.eval (x n) P = 0 := by
  rw [sequenceGermIdeal, RingHom.mem_ker]
  change sequenceGermEval x P = 0 ↔ _
  rw [zz1m]
  change (((fun n => MvPolynomial.eval (x n) P) : Filter.Germ (sequenceUltrafilter : Filter ℕ) ℝ) =
    ((fun _ : ℕ => (0 : ℝ)) : Filter.Germ (sequenceUltrafilter : Filter ℕ) ℝ)) ↔ _
  exact Filter.Germ.coe_eq
def parameterGermEval {σ : Type*} (x : ℕ → (σ → ℝ)) (parameter : σ) :
    Polynomial ℝ →ₐ[ℝ] Filter.Germ (sequenceUltrafilter : Filter ℕ) ℝ :=
  (sequenceGermEval x).comp (Polynomial.aeval (MvPolynomial.X parameter))
theorem zz1h {σ : Type*} (x : ℕ → (σ → ℝ)) (parameter : σ)
    (p : Polynomial ℝ) : parameterGermEval x parameter p =
      ((fun n => p.eval (x n parameter)) : Filter.Germ (sequenceUltrafilter : Filter ℕ) ℝ) := by
  rw [parameterGermEval, AlgHom.comp_apply, zz1m]
  exact Filter.Germ.coe_eq.2 (Eventually.of_forall fun n => by
    simpa only [MvPolynomial.aeval_eq_eval, Polynomial.coe_aeval_eq_eval, MvPolynomial.aeval_X]
      using (Polynomial.aeval_algHom_apply (MvPolynomial.aeval (x n))
        (MvPolynomial.X parameter) p).symm)
theorem zz1p {σ : Type*} (x : ℕ → (σ → ℝ)) (parameter : σ)
    (hinjective : Function.Injective (fun n => x n parameter)) :
    Function.Injective (parameterGermEval x parameter) := by
  intro p q hpq
  have hsub : parameterGermEval x parameter (p - q) = 0 := by rw [map_sub, hpq, sub_self]
  by_contra hpne
  rw [zz1h] at hsub
  change ((fun n => (p - q).eval (x n parameter) : ℕ → ℝ) :
    Filter.Germ (sequenceUltrafilter : Filter ℕ) ℝ) = ((fun _ : ℕ => (0 : ℝ)) :
      Filter.Germ (sequenceUltrafilter : Filter ℕ) ℝ) at hsub
  have hevent : ∀ᶠ n in (sequenceUltrafilter : Filter ℕ), (p - q).eval (x n parameter) = 0 :=
    Filter.Germ.coe_eq.1 hsub
  have hfinite : {n : ℕ | (p - q).eval (x n parameter) = 0}.Finite := by
    rw [show {n : ℕ | (p - q).eval (x n parameter) = 0} =
      (fun n => x n parameter) ⁻¹' {r : ℝ | (p - q).IsRoot r} by ext n; simp [Polynomial.IsRoot]]
    exact (Polynomial.finite_setOfPred_isRoot (sub_ne_zero.2 hpne)).preimage hinjective.injOn
  exact hfinite.notMem_hyperfilter hevent
theorem zz3n {σ : Type*} (x : ℕ → (σ → ℝ))
    (parameter : σ) (hanti : StrictAnti (fun n => x n parameter)) (p : Polynomial ℝ) :
    Polynomial.aeval (MvPolynomial.X parameter) p ∈ sequenceGermIdeal x ↔ p = 0 := by
  rw [sequenceGermIdeal, RingHom.mem_ker]
  change parameterGermEval x parameter p = 0 ↔ p = 0
  refine ⟨fun hp => zz1p x parameter hanti.injective ?_, ?_⟩
  · simpa using hp
  · rintro rfl
    exact map_zero _
end CurveSelection.Internal.GermComponent
end Math
end
end

-- UniformEquilibrium: MathUE/CurveSelection/RelativeSmoothGerm.lean
section
noncomputable section
open Filter
namespace Math
namespace CurveSelection.RelativeSmoothGerm
open CurveSelection.FunctionField
open CurveSelection.Internal.GermComponent
theorem zz2u {σ : Type*} [Finite σ]
    (J : Ideal (MvPolynomial σ ℝ)) [J.IsPrime] (parameter : σ)
    (hparameter : ∀ p : Polynomial ℝ, Polynomial.aeval (MvPolynomial.X parameter) p ∈ J ↔ p = 0) :
    ∃ g : MvPolynomial σ ℝ, g ∉ J ∧
      letI : Algebra (Polynomial ℝ) (MvPolynomial σ ℝ ⧸ J) := parameterPolynomialAlgebra J parameter
      Algebra.IsStandardSmooth (Polynomial ℝ) (Localization.Away (Ideal.Quotient.mk J g)) := by
  let : Fintype σ := Fintype.ofFinite σ
  let R := Polynomial ℝ
  let A := MvPolynomial σ ℝ ⧸ J
  let K := FractionRing R
  let L := FractionRing A
  let : Algebra R A := parameterPolynomialAlgebra J parameter
  let : IsScalarTower ℝ R A := IsScalarTower.of_algebraMap_eq fun r => by
    change Ideal.Quotient.mk J (MvPolynomial.C r) =
      parameterPolynomialHom J parameter (Polynomial.C r)
    simp [parameterPolynomialHom]
  let : Algebra.FiniteType R A := Algebra.FiniteType.of_restrictScalars_finiteType ℝ R A
  let : Algebra.FinitePresentation R A := Algebra.FinitePresentation.of_finiteType.mp inferInstance
  let : Algebra K L := parameterFractionRingAlgebra J parameter hparameter
  let algRL : Algebra R L := (parameterToFunctionFieldHom J parameter).toAlgebra
  let : SMul R L := algRL.toSMul
  let : IsScalarTower R K L := IsScalarTower.of_algebraMap_eq (R := R) (S := K) (A := L) fun r => by
    rw [show (algebraMap K L) = parameterFractionRingHom J parameter hparameter by
      exact RingHom.algebraMap_toAlgebra _]
    rw [parameterFractionRingHom, IsFractionRing.lift_algebraMap]
    rfl
  let : IsScalarTower R A L :=
    IsScalarTower.of_algebraMap_eq (R := R) (S := A) (A := L) fun _ => rfl
  let : Algebra.FormallySmooth R K := Algebra.FormallySmooth.of_isLocalization (nonZeroDivisors R)
  let : Algebra.EssFiniteType K L := essFiniteType_parameterFunctionField J parameter hparameter
  let : Algebra.FormallySmooth K L := Algebra.FormallySmooth.of_perfectField
  let : Algebra.FormallySmooth R L := Algebra.FormallySmooth.comp R K L
  have hminimal : (⊥ : Ideal A) ∈ minimalPrimes A := by
    rw [IsDomain.minimalPrimes_eq_singleton_bot]
    exact Set.mem_singleton _
  let L' := Localization.AtPrime (⊥ : Ideal A)
  have : Ring.KrullDimLE 0 L' := Ring.KrullDimLE.of_isLocalization (⊥ : Ideal A) hminimal L'
  let : Field L' := Ring.KrullDimLE.isField_of_isReduced.toField
  let : IsLocalization (⊥ : Ideal A).primeCompl L := by
    simpa only [Ideal.primeCompl_bot] using
      (inferInstance : IsLocalization (nonZeroDivisors A) L)
  let e : L' ≃ₐ[A] L := IsLocalization.algEquiv (⊥ : Ideal A).primeCompl L' L
  let : IsScalarTower R A L' :=
    IsScalarTower.of_algebraMap_eq (R := R) (S := A) (A := L') fun _ => rfl
  let eR : L ≃ₐ[R] L' := (e.restrictScalars R).symm
  let : Algebra.FormallySmooth R L' := Algebra.FormallySmooth.of_equiv eR
  let : Algebra.IsSmoothAt R (⊥ : Ideal A) := inferInstance
  obtain ⟨f, hf, hstandard⟩ := Algebra.IsSmoothAt.exists_notMem_isStandardSmooth R (⊥ : Ideal A)
  obtain ⟨g, rfl⟩ := Ideal.Quotient.mk_surjective f
  exact ⟨g, fun hg => hf (Ideal.Quotient.eq_zero_iff_mem.mpr hg), hstandard⟩
theorem zz2i {σ : Type*} [Finite σ]
    (x : ℕ → (σ → ℝ)) (J : Ideal (MvPolynomial σ ℝ)) [J.IsPrime] (parameter : σ)
    (hparameter : ∀ p : Polynomial ℝ, Polynomial.aeval (MvPolynomial.X parameter) p ∈ J ↔ p = 0)
    (hJmem : ∀ Q : MvPolynomial σ ℝ,
      Q ∈ J ↔ ∀ᶠ n in (sequenceUltrafilter : Filter ℕ), MvPolynomial.eval (x n) Q = 0) :
    ∃ g : MvPolynomial σ ℝ, g ∉ J ∧
      (∀ᶠ n in (sequenceUltrafilter : Filter ℕ), MvPolynomial.eval (x n) g ≠ 0) ∧
      letI : Algebra (Polynomial ℝ) (MvPolynomial σ ℝ ⧸ J) := parameterPolynomialAlgebra J parameter
      Algebra.IsStandardSmooth (Polynomial ℝ) (Localization.Away (Ideal.Quotient.mk J g)) := by
  obtain ⟨g, hgJ, hstandard⟩ :=
    zz2u J parameter hparameter
  refine ⟨g, hgJ, ?_, hstandard⟩
  rw [Ultrafilter.eventually_not]
  exact fun h => hgJ ((hJmem g).mpr h)
end CurveSelection.RelativeSmoothGerm
end Math
end
end

-- UniformEquilibrium: MathUE/CurveSelection/GermChart.lean
section
noncomputable section
open Filter
namespace Math
namespace CurveSelection.GermChart
open CurveSelection.FunctionField
open CurveSelection.Internal.GermComponent
abbrev GermField :=
  Filter.Germ (sequenceUltrafilter : Filter ℕ) ℝ
instance germRealAlgebra : Algebra ℝ GermField :=
  germConstRingHom.toAlgebra
section
variable {σ : Type*} (x : ℕ → (σ → ℝ))
def quotientGermAlgHom (J : Ideal (MvPolynomial σ ℝ))
    (hJmem : ∀ Q : MvPolynomial σ ℝ,
      Q ∈ J ↔ ∀ᶠ n in (sequenceUltrafilter : Filter ℕ), MvPolynomial.eval (x n) Q = 0) :
    (MvPolynomial σ ℝ ⧸ J) →ₐ[ℝ] GermField :=
  Ideal.Quotient.liftₐ J (sequenceGermEval x) fun Q hQ => by
    rw [zz1m]
    apply Filter.Germ.coe_eq.mpr
    filter_upwards [(hJmem Q).mp hQ] with n hn
    exact hn
theorem zz19 (J : Ideal (MvPolynomial σ ℝ))
    (hJmem : ∀ Q : MvPolynomial σ ℝ,
      Q ∈ J ↔ ∀ᶠ n in (sequenceUltrafilter : Filter ℕ), MvPolynomial.eval (x n) Q = 0) :
    Function.Injective (quotientGermAlgHom x J hJmem) := by
  refine (injective_iff_map_eq_zero _).2 fun a ha => ?_
  obtain ⟨Q, rfl⟩ := Ideal.Quotient.mk_surjective a
  have h : sequenceGermEval x Q = 0 := ha
  rw [zz1m] at h
  exact Ideal.Quotient.eq_zero_iff_mem.2 ((hJmem Q).2 (Germ.coe_eq.1 h))
def localizedGermAlgHom (J : Ideal (MvPolynomial σ ℝ)) (g : MvPolynomial σ ℝ) (hg : g ∉ J)
    (hJmem : ∀ Q : MvPolynomial σ ℝ,
      Q ∈ J ↔ ∀ᶠ n in (sequenceUltrafilter : Filter ℕ), MvPolynomial.eval (x n) Q = 0) :
    Localization.Away (Ideal.Quotient.mk J g) →ₐ[ℝ] GermField := by
  let f := quotientGermAlgHom x J hJmem
  refine IsLocalization.liftAlgHom
    (M := Submonoid.powers (Ideal.Quotient.mk J g))
    (S := Localization.Away (Ideal.Quotient.mk J g))
    (f := f) ?_
  intro s
  obtain ⟨n, hn⟩ := s.property
  rw [← hn, map_pow]
  apply IsUnit.pow
  rw [isUnit_iff_ne_zero]
  intro hzero
  apply Ideal.Quotient.eq_zero_iff_mem.not.mpr hg
  apply zz19 x J hJmem
  simpa [f] using hzero
abbrev parameterGermAlgebra (parameter : σ) : Algebra (Polynomial ℝ) GermField :=
  (parameterGermEval x parameter).toAlgebra
def parameterFractionRingGermHom (parameter : σ)
    (hinjective : Function.Injective (fun n => x n parameter)) :
    FractionRing (Polynomial ℝ) →+* GermField :=
  IsFractionRing.lift
    (zz1p
      x parameter hinjective)
abbrev parameterFractionRingGermAlgebra (parameter : σ)
    (hinjective : Function.Injective (fun n => x n parameter)) :
    Algebra (FractionRing (Polynomial ℝ)) GermField :=
  (parameterFractionRingGermHom
    x parameter hinjective).toAlgebra
theorem zz0h (parameter : σ)
    (hinjective : Function.Injective (fun n => x n parameter)) (p : Polynomial ℝ) :
    parameterFractionRingGermHom x parameter hinjective
        (algebraMap (Polynomial ℝ) (FractionRing (Polynomial ℝ)) p) =
      parameterGermEval x parameter p := by
  rw [parameterFractionRingGermHom, IsFractionRing.lift_algebraMap]
  rfl
def quotientGermParameterAlgHom (J : Ideal (MvPolynomial σ ℝ)) (parameter : σ)
    (hJmem : ∀ Q : MvPolynomial σ ℝ,
      Q ∈ J ↔ ∀ᶠ n in (sequenceUltrafilter : Filter ℕ), MvPolynomial.eval (x n) Q = 0) :
    letI : Algebra (Polynomial ℝ) (MvPolynomial σ ℝ ⧸ J) := parameterPolynomialAlgebra J parameter
    letI : Algebra (Polynomial ℝ) GermField := parameterGermAlgebra x parameter
    (MvPolynomial σ ℝ ⧸ J) →ₐ[Polynomial ℝ] GermField := by
  letI : Algebra (Polynomial ℝ)
      (MvPolynomial σ ℝ ⧸ J) :=
    parameterPolynomialAlgebra J parameter
  letI : Algebra (Polynomial ℝ) GermField :=
    parameterGermAlgebra x parameter
  exact
    { quotientGermAlgHom x J hJmem with
      commutes' := fun p => rfl }
def localizedGermParameterAlgHom (J : Ideal (MvPolynomial σ ℝ)) (parameter : σ)
    (g : MvPolynomial σ ℝ) (hg : g ∉ J)
    (hJmem : ∀ Q : MvPolynomial σ ℝ,
      Q ∈ J ↔ ∀ᶠ n in (sequenceUltrafilter : Filter ℕ), MvPolynomial.eval (x n) Q = 0) :
    letI : Algebra (Polynomial ℝ) (MvPolynomial σ ℝ ⧸ J) := parameterPolynomialAlgebra J parameter
    letI : Algebra (Polynomial ℝ) GermField := parameterGermAlgebra x parameter
    Localization.Away (Ideal.Quotient.mk J g) →ₐ[Polynomial ℝ] GermField := by
  letI : Algebra (Polynomial ℝ)
      (MvPolynomial σ ℝ ⧸ J) :=
    parameterPolynomialAlgebra J parameter
  letI : Algebra (Polynomial ℝ) GermField :=
    parameterGermAlgebra x parameter
  let f :=
    quotientGermParameterAlgHom
      x J parameter hJmem
  refine IsLocalization.liftAlgHom
    (M := Submonoid.powers (Ideal.Quotient.mk J g))
    (S := Localization.Away (Ideal.Quotient.mk J g))
    (f := f) ?_
  intro s
  obtain ⟨n, hn⟩ := s.property
  rw [← hn, map_pow]
  apply IsUnit.pow
  rw [isUnit_iff_ne_zero]
  intro hzero
  apply Ideal.Quotient.eq_zero_iff_mem.not.mpr hg
  apply zz19 x J hJmem
  simpa [f, quotientGermParameterAlgHom] using hzero
end
def germRepresentative (z : GermField) : ℕ → ℝ :=
  Quotient.out z
theorem zz0q (z : GermField) :
    ((germRepresentative z : ℕ → ℝ) : GermField) = z :=
  Quotient.out_eq z
theorem eventually_germRepresentative_zero :
    ∀ᶠ n in (sequenceUltrafilter : Filter ℕ), germRepresentative (0 : GermField) n = 0 :=
  Filter.Germ.coe_eq.mp (zz0q 0)
end CurveSelection.GermChart
end Math
end
end

-- UniformEquilibrium: MathUE/AlgebraicSelection.lean
section
open Polynomial Set Topology
namespace Math
theorem analyticAt_eventually_eq_or_lt_or_gt {f g : ℝ → ℝ} {x₀ : ℝ} (hf : AnalyticAt ℝ f x₀)
    (hg : AnalyticAt ℝ g x₀) : (∀ᶠ x in nhdsWithin x₀ (Set.Ioi x₀), f x = g x) ∨
      (∀ᶠ x in nhdsWithin x₀ (Set.Ioi x₀), f x < g x) ∨
      (∀ᶠ x in nhdsWithin x₀ (Set.Ioi x₀), g x < f x) := by
  have hd := hf.sub hg
  rcases hd.eventually_eq_zero_or_eventually_ne_zero with h | h
  · exact .inl ((h.filter_mono nhdsWithin_le_nhds).mono fun x hx => by simpa [sub_eq_zero] using hx)
  obtain ⟨n, u, hu, hu0, hfac⟩ := hd.exists_eventuallyEq_pow_smul_nonzero_iff.mpr fun h' =>
    let ⟨_, h₁, h₂⟩ := (h.and (h'.filter_mono nhdsWithin_le_nhds)).exists; h₁ h₂
  have hfac' := hfac.filter_mono (nhdsWithin_le_nhds (s := Ioi x₀))
  rcases lt_or_gt_of_ne hu0.symm with h0 | h0
  · refine .inr (.inr ?_)
    filter_upwards [hfac', (hu.continuousAt.tendsto.eventually_const_lt h0).filter_mono
      nhdsWithin_le_nhds, self_mem_nhdsWithin] with x h₁ h₂ hx
    change f x - g x = (x - x₀) ^ n * u x at h₁
    nlinarith [pow_pos (sub_pos.2 (mem_Ioi.1 hx)) n]
  · refine .inr (.inl ?_)
    filter_upwards [hfac', (hu.continuousAt.tendsto.eventually_lt_const h0).filter_mono
      nhdsWithin_le_nhds, self_mem_nhdsWithin] with x h₁ h₂ hx
    change f x - g x = (x - x₀) ^ n * u x at h₁
    nlinarith [pow_pos (sub_pos.2 (mem_Ioi.1 hx)) n]
noncomputable def bivEval (P : Polynomial (Polynomial ℝ)) (lam y : ℝ) : ℝ :=
  Polynomial.eval₂ (Polynomial.evalRingHom lam) y P
theorem bivEval_eq_eval_map (P : ℝ[X][X]) (lam y : ℝ) :
    bivEval P lam y = (P.map (evalRingHom lam)).eval y :=
  eval₂_eq_eval_map _
theorem puiseuxDerivativeEnvelope_of_rpow_reparam {w g g' : ℝ → ℝ} {q ρ K : ℝ} (hq : 0 < q)
    (hρ : 0 < ρ) (hK : 0 ≤ K) (hreparam : ∀ lam ∈ Set.Ioo (0 : ℝ) ρ, w lam = g (lam ^ q))
    (hgderiv : ∀ lam ∈ Set.Ioo (0 : ℝ) ρ, HasDerivAt g (g' (lam ^ q)) (lam ^ q))
    (hgbound : ∀ lam ∈ Set.Ioo (0 : ℝ) ρ, |g' (lam ^ q)| ≤ K) :
    ∃ lam0 : ℝ, 0 < lam0 ∧ ∀ lam, 0 < lam → lam < lam0 →
      HasDerivAt w (g' (lam ^ q) * (q * lam ^ (q - 1))) lam ∧
        |g' (lam ^ q) * (q * lam ^ (q - 1))| ≤ lam ^ (q - 1) / lam0 := by
  have hm := lt_min hρ (by positivity : 0 < 1 / (K * q + 1))
  refine ⟨_, half_pos hm, fun lam hlam h => ?_⟩
  have hl : lam ∈ Ioo 0 ρ := ⟨hlam, (h.trans_le (half_le_self hm.le)).trans_le (min_le_left _ _)⟩
  have hp : 0 ≤ lam ^ (q - 1) := Real.rpow_nonneg hlam.le _
  refine ⟨((hgderiv lam hl).comp lam (Real.hasDerivAt_rpow_const (Or.inl hlam.ne')))
    |>.congr_of_eventuallyEq (Filter.eventually_of_mem (Ioo_mem_nhds hl.1 hl.2) hreparam), ?_⟩
  have h₂ := (half_le_self hm.le).trans (min_le_right ρ _)
  rw [le_div_iff₀ (by positivity)] at h₂
  rw [abs_mul, abs_mul, abs_of_pos hq, abs_of_nonneg hp, le_div_iff₀ (half_pos hm)]
  nlinarith [mul_le_mul_of_nonneg_right (hgbound lam hl)
    (by positivity : 0 ≤ q * lam ^ (q - 1) * (min ρ (1 / (K * q + 1)) / 2)),
    mul_le_mul_of_nonneg_right h₂ hp, mul_nonneg (half_pos hm).le hp]
theorem exists_analytic_derivative_bound {g : ℝ → ℝ} (hg : AnalyticAt ℝ g 0) :
    ∃ ρ K : ℝ, 0 < ρ ∧ 0 ≤ K ∧ ∀ t, |t| < ρ → HasDerivAt g (deriv g t) t ∧ |deriv g t| ≤ K := by
  obtain ⟨ρ, hρ, h⟩ := Metric.mem_nhds_iff.mp ((hg.eventually_analyticAt.mono fun t ht =>
    ht.differentiableAt).and (Metric.tendsto_nhds.mp hg.deriv.continuousAt.tendsto 1 one_pos))
  refine ⟨ρ, |deriv g 0| + 1, hρ, by positivity, fun t ht => ?_⟩
  obtain ⟨h₁, h₂⟩ := h (show t ∈ Metric.ball 0 ρ by rwa [Metric.mem_ball, Real.dist_eq, sub_zero])
  rw [Real.dist_eq] at h₂
  exact ⟨h₁.hasDerivAt, by linarith [abs_sub_abs_le_abs_sub (deriv g t) (deriv g 0)]⟩
theorem zz0u {w g : ℝ → ℝ} {q ρ : ℝ} (hq : 0 < q)
    (hρ : 0 < ρ) (hreparam : ∀ lam ∈ Set.Ioo (0 : ℝ) ρ, w lam = g (lam ^ q))
    (hganalytic : AnalyticAt ℝ g 0) :
    let g' := deriv g
    ∃ lam0 : ℝ, 0 < lam0 ∧ ∀ lam, 0 < lam → lam < lam0 →
      HasDerivAt w (g' (lam ^ q) * (q * lam ^ (q - 1))) lam ∧
        |g' (lam ^ q) * (q * lam ^ (q - 1))| ≤ lam ^ (q - 1) / lam0 := by
  dsimp only
  obtain ⟨ρg, K, hρg, hK, hg⟩ := exists_analytic_derivative_bound hganalytic
  have ha : 0 < min ρg 1 := lt_min hρg one_pos
  have ht (lam : ℝ) (hlam : lam ∈ Ioo 0 (min ρ (min ρg 1 ^ q⁻¹))) : |lam ^ q| < ρg := by
    rw [abs_of_pos (Real.rpow_pos_of_pos hlam.1 q)]
    calc lam ^ q < (min ρg 1 ^ q⁻¹) ^ q :=
          Real.rpow_lt_rpow hlam.1.le (hlam.2.trans_le (min_le_right _ _)) hq
      _ = min ρg 1 := Real.rpow_inv_rpow ha.le hq.ne'
      _ ≤ ρg := min_le_left _ _
  exact puiseuxDerivativeEnvelope_of_rpow_reparam (g' := deriv g) hq
    (lt_min hρ (Real.rpow_pos_of_pos ha _)) hK
    (fun lam hlam => hreparam lam ⟨hlam.1, hlam.2.trans_le (min_le_left _ _)⟩)
    (fun lam hlam => (hg _ (ht lam hlam)).1) fun lam hlam => (hg _ (ht lam hlam)).2
end Math
end

-- UniformEquilibrium: MathUE/CurveSelection/AmbientGermRelation.lean
section
noncomputable section
open Filter Polynomial
namespace Math
namespace CurveSelection.AmbientGermRelation
open CurveSelection.AlgebraicRelation
open CurveSelection.GermChart
open CurveSelection.Internal.GermComponent
variable {σ : Type*} (x : ℕ → (σ → ℝ)) (parameter : σ)
  (hinjective : Function.Injective (fun n => x n parameter)) (value : ℕ → ℝ)
theorem coe_bivEval (Q : ℝ[X][X]) :
    ((fun n => bivEval Q (x n parameter) (value n)) : GermField) =
      Q.eval₂ (parameterGermEval x parameter).toRingHom ((value : ℕ → ℝ) : GermField) := by
  induction Q using Polynomial.induction_on' with
  | add P Q hP hQ =>
    rw [eval₂_add, ← hP, ← hQ, ← Germ.coe_add]
    congr 1
    funext n
    simp [bivEval]
  | monomial n p =>
    have : ((fun m => bivEval (monomial n p) (x m parameter) (value m)) : GermField) =
        ((fun m => p.eval (x m parameter)) : GermField) * ((value : ℕ → ℝ) : GermField) ^ n := by
      rw [← Germ.coe_pow, ← Germ.coe_mul]
      congr 1
      funext m
      simp [bivEval]
    rw [this, ← zz1h x parameter p]
    simp
theorem coe_bivEval_eq_aeval_map (Q : ℝ[X][X]) :
    let K := FractionRing ℝ[X]
    letI : Algebra K GermField := parameterFractionRingGermAlgebra x parameter hinjective
    ((fun n => bivEval Q (x n parameter) (value n)) : GermField) =
      aeval ((value : ℕ → ℝ) : GermField) (Q.map (algebraMap ℝ[X] K)) := by
  dsimp only
  let : Algebra (FractionRing ℝ[X]) GermField :=
    parameterFractionRingGermAlgebra x parameter hinjective
  rw [coe_bivEval, aeval_def, eval₂_map]
  congr 1
  exact DFunLike.ext _ _ fun p =>
    (zz0h x parameter hinjective p).symm
theorem exists_bivariateRelation_eventually
    (halgebraic :
      let K := FractionRing ℝ[X]
      letI : Algebra K GermField := parameterFractionRingGermAlgebra x parameter hinjective
      IsAlgebraic K ((value : ℕ → ℝ) : GermField)) :
    ∃ Q : ℝ[X][X], Q ≠ 0 ∧
      (∀ᶠ n in (sequenceUltrafilter : Filter ℕ), bivEval Q (x n parameter) (value n) = 0) ∧
      ∀ᶠ n in (sequenceUltrafilter : Filter ℕ),
        bivEval Q.derivative (x n parameter) (value n) ≠ 0 := by
  let K := FractionRing ℝ[X]
  let : Algebra K GermField := parameterFractionRingGermAlgebra x parameter hinjective
  obtain ⟨Q, hQne, hroot, hderiv⟩ := zz1y (R := ℝ[X]) (K := K)
    (L := GermField) ((value : ℕ → ℝ) : GermField) halgebraic
  refine ⟨Q, hQne, ?_, Ultrafilter.eventually_not.2 fun h => hderiv ?_⟩
  · have h := Eq.trans (coe_bivEval_eq_aeval_map x parameter hinjective value Q) hroot
    rw [← Germ.coe_zero] at h
    exact Germ.coe_eq.mp h
  · rw [← coe_bivEval_eq_aeval_map x parameter hinjective value Q.derivative]
    exact Germ.coe_eq.mpr h
end CurveSelection.AmbientGermRelation
end Math
end
end

-- UniformEquilibrium: MathUE/CurveSelection/LocalRootIsolation.lean
section
noncomputable section
open Filter Set Topology
namespace Math
namespace CurveSelection.LocalRootIsolation
theorem eventually_eq_of_bivEval_eq_zero (Q : Polynomial (Polynomial ℝ)) (lam₀ y₀ : ℝ)
    (hderiv : bivEval Q.derivative lam₀ y₀ ≠ 0) : ∀ᶠ y in 𝓝 y₀, bivEval Q lam₀ y = 0 → y = y₀ := by
  let p : Polynomial ℝ := Q.map (Polynomial.evalRingHom lam₀)
  have hpderiv : p.derivative.eval y₀ ≠ 0 := by
    simpa [p, Polynomial.derivative_map, bivEval_eq_eval_map] using hderiv
  have hp : p ≠ 0 := fun hpzero => hpderiv (by simp [hpzero])
  let bad : Set ℝ := {y | p.IsRoot y} \ {y₀}
  have hbadFinite : bad.Finite := (Polynomial.finite_setOfPred_isRoot hp).subset Set.sdiff_subset
  filter_upwards [hbadFinite.isClosed.isOpen_compl.mem_nhds (by simp [bad] : y₀ ∈ badᶜ)]
    with y hy hroot
  by_contra hne
  refine hy ⟨?_, hne⟩
  change p.eval y = 0
  simpa [p, bivEval_eq_eval_map] using hroot
theorem zz2n {E : Type*} [TopologicalSpace E]
    (Q : Polynomial (Polynomial ℝ)) (parameter objective : E → ℝ) (x : E)
    (hobjective : ContinuousAt objective x)
    (hderiv : bivEval Q.derivative (parameter x) (objective x) ≠ 0) :
    ∀ᶠ z in 𝓝 x, parameter z = parameter x → bivEval Q (parameter z) (objective z) = 0 →
      objective z = objective x := by
  have hpullback : ∀ᶠ z in 𝓝 x, objective z ∈
      {y | bivEval Q (parameter x) y = 0 → y = objective x} :=
    hobjective.eventually (eventually_eq_of_bivEval_eq_zero Q (parameter x) (objective x) hderiv)
  filter_upwards [hpullback] with z hz hparameter hroot
  exact hz (by simpa [hparameter] using hroot)
end CurveSelection.LocalRootIsolation
end Math
end
end

-- UniformEquilibrium: MathUE/CurveSelection/GermAlgebraicRelation.lean
section
noncomputable section
open Filter
namespace Math
namespace CurveSelection.GermAlgebraicRelation
open CurveSelection.AlgebraicRelation
open CurveSelection.GermChart
open CurveSelection.Internal.GermComponent
open scoped Polynomial
theorem coe_bivEval_germRepresentative {σ : Type*} (x : ℕ → (σ → ℝ)) (parameter : σ)
    (hinjective : Function.Injective (fun n => x n parameter)) (q : GermField) (Q : ℝ[X][X]) :
    letI : Algebra (FractionRing ℝ[X]) GermField :=
      parameterFractionRingGermAlgebra x parameter hinjective
    ((fun n => bivEval Q (x n parameter) (germRepresentative q n)) : GermField) =
      Polynomial.aeval q (Q.map (algebraMap ℝ[X] (FractionRing ℝ[X]))) := by
  let : Algebra (FractionRing ℝ[X]) GermField :=
    parameterFractionRingGermAlgebra x parameter hinjective
  induction Q using Polynomial.induction_on' with
  | add P Q hP hQ =>
    rw [Polynomial.map_add, map_add, ← hP, ← hQ]
    exact Filter.Germ.coe_eq.mpr (Eventually.of_forall fun n => by simp [bivEval])
  | monomial n p =>
    rw [← Polynomial.C_mul_X_pow_eq_monomial]
    simp only [Polynomial.map_mul, Polynomial.map_C, Polynomial.aeval_def, Polynomial.eval₂_C,
      Polynomial.eval₂_mul, Polynomial.map_pow, Polynomial.map_X, Polynomial.eval₂_pow,
      Polynomial.eval₂_X]
    rw [show (algebraMap (FractionRing ℝ[X]) GermField) =
        parameterFractionRingGermHom x parameter hinjective by
      exact RingHom.algebraMap_toAlgebra _,
      zz0h x parameter hinjective p]
    calc ((fun m => bivEval (Polynomial.C p * Polynomial.X ^ n) (x m parameter)
          (germRepresentative q m)) : GermField)
        = ((fun m => p.eval (x m parameter) * germRepresentative q m ^ n) : GermField) :=
          Filter.Germ.coe_eq.mpr (Eventually.of_forall fun m => by simp [bivEval])
      _ = ((fun m => p.eval (x m parameter)) : GermField) *
          ((germRepresentative q : ℕ → ℝ) : GermField) ^ n := rfl
      _ = parameterGermEval x parameter p * ((germRepresentative q : ℕ → ℝ) : GermField) ^ n := by
          rw [zz1h]
      _ = parameterGermEval x parameter p * q ^ n := by rw [zz0q]
end CurveSelection.GermAlgebraicRelation
end Math
end
end

-- UniformEquilibrium: MathUE/CurveSelection/NormalLagrange.lean
section
noncomputable section
open Set
namespace Math
namespace CurveSelection.Internal.NormalLagrange
theorem IsLocalExtrOn.zz46 {E : Type*} {ι : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E] [Fintype ι] {f : ι → E → ℝ}
    {φ : E → ℝ} {x₀ : E} {f' : ι → StrongDual ℝ E} {φ' : StrongDual ℝ E}
    (hextr : IsLocalExtrOn φ {x | ∀ i, f i x = f i x₀} x₀)
    (hf' : ∀ i, HasStrictFDerivAt (f i) (f' i) x₀) (hφ' : HasStrictFDerivAt φ φ' x₀)
    (hindependent : LinearIndependent ℝ f') : ∃ Λ : ι → ℝ, (∑ i, Λ i • f' i) + φ' = 0 := by
  obtain ⟨Λ, Λ₀, hnonzero, heq⟩ := hextr.exists_multipliers_of_hasStrictFDerivAt hf' hφ'
  have hΛ₀ : Λ₀ ≠ 0 := fun hΛ₀ => hnonzero (Prod.ext (funext fun i =>
    Fintype.linearIndependent_iff.mp hindependent Λ (by simpa [hΛ₀] using heq) i) hΛ₀)
  refine ⟨fun i => Λ₀⁻¹ * Λ i, ?_⟩
  calc
    (∑ i, (Λ₀⁻¹ * Λ i) • f' i) + φ' = Λ₀⁻¹ • ((∑ i, Λ i • f' i) + Λ₀ • φ') := by
      rw [smul_add, Finset.smul_sum]
      apply congrArg₂ (· + ·)
      · exact Finset.sum_congr rfl fun i _ => by rw [smul_smul]
      · rw [smul_smul]
        field_simp
        simp
    _ = 0 := by rw [heq]; simp
private local instance (priority := 10000) euclideanAddCommGroup
    {σ : Type*} [Fintype σ] :
    AddCommGroup (EuclideanSpace ℝ σ) :=
  (PiLp.normedAddCommGroup 2
    (fun _ : σ => ℝ)).toAddCommGroup
private local instance (priority := 10000) euclideanModule
    {σ : Type*} [Fintype σ] :
    Module ℝ (EuclideanSpace ℝ σ) :=
  (PiLp.normedSpace 2 ℝ
    (fun _ : σ => ℝ)).toModule
private local instance (priority := 10000) euclideanTopology
    {σ : Type*} [Fintype σ] :
    TopologicalSpace (EuclideanSpace ℝ σ) :=
  (show PseudoMetricSpace (EuclideanSpace ℝ σ) from
    inferInstance).toUniformSpace.toTopologicalSpace
private local instance (priority := 10000) realAddCommGroup : AddCommGroup ℝ :=
  Real.normedCommRing.toCommRing.toAddCommGroup
private local instance (priority := 10000) realModule : Module ℝ ℝ :=
  (NormedAlgebra.toNormedSpace ℝ).toModule
def evalGradient {σ : Type*} [Fintype σ] (P : MvPolynomial σ ℝ) (x : EuclideanSpace ℝ σ) :
    EuclideanSpace ℝ σ →L[ℝ] ℝ :=
  ∑ j : σ,
    MvPolynomial.eval x.ofLp (MvPolynomial.pderiv j P) •
      (EuclideanSpace.proj (𝕜 := ℝ) j)
@[simp]
theorem evalGradient_apply {σ : Type*} [Fintype σ] (P : MvPolynomial σ ℝ)
    (x d : EuclideanSpace ℝ σ) :
    evalGradient P x d =
      ∑ j : σ, MvPolynomial.eval x.ofLp (MvPolynomial.pderiv j P) * d.ofLp j := by
  simp [evalGradient]
@[simp]
theorem evalGradient_C {σ : Type*} [Fintype σ] (a : ℝ) (x : EuclideanSpace ℝ σ) :
    evalGradient (MvPolynomial.C a) x = 0 := by
  ext d
  simp
@[simp]
theorem evalGradient_add {σ : Type*} [Fintype σ] (P Q : MvPolynomial σ ℝ)
    (x : EuclideanSpace ℝ σ) : evalGradient (P + Q) x = evalGradient P x + evalGradient Q x := by
  ext d
  simp only [evalGradient_apply, map_add, add_apply]
  simp_rw [add_mul]
  rw [Finset.sum_add_distrib]
theorem evalGradient_mul_X {σ : Type*} [Fintype σ] (P : MvPolynomial σ ℝ) (j : σ)
    (x : EuclideanSpace ℝ σ) : evalGradient (P * MvPolynomial.X j) x = MvPolynomial.eval x.ofLp P •
      (EuclideanSpace.proj (𝕜 := ℝ) j) + x.ofLp j • evalGradient P x := by
  classical
  ext d
  simp only [evalGradient_apply, MvPolynomial.pderiv_mul, map_add, map_mul, MvPolynomial.eval_X,
    add_apply, smul_apply, smul_eq_mul, EuclideanSpace.coe_proj]
  simp_rw [add_mul]
  rw [Finset.sum_add_distrib]
  simp only [MvPolynomial.pderiv_X, Pi.single_apply]
  simp only [MonoidWithZeroHom.map_ite_one_zero, mul_ite, mul_one, mul_zero, ite_mul, zero_mul,
    Finset.sum_ite_eq, Finset.mem_univ, ↓reduceIte]
  have hfactor :
      (∑ i : σ, MvPolynomial.eval x.ofLp (MvPolynomial.pderiv i P) * x.ofLp j * d.ofLp i) =
      x.ofLp j * ∑ i : σ, MvPolynomial.eval x.ofLp (MvPolynomial.pderiv i P) * d.ofLp i := by
    rw [Finset.mul_sum]
    exact Finset.sum_congr rfl fun i _ => by ring
  rw [hfactor]
  ring
theorem hasStrictFDerivAt_eval {σ : Type*} [Fintype σ] (P : MvPolynomial σ ℝ)
    (x : EuclideanSpace ℝ σ) :
    HasStrictFDerivAt (fun y : EuclideanSpace ℝ σ => MvPolynomial.eval y.ofLp P)
      (evalGradient P x) x := by
  unfold euclideanAddCommGroup euclideanModule
    euclideanTopology realAddCommGroup realModule
  classical
  induction P using MvPolynomial.induction_on with
  | C a =>
    simpa only [MvPolynomial.eval_C, evalGradient_C] using
      (hasStrictFDerivAt_const (x := x) (c := a))
  | add P Q hP hQ =>
    have hadd := hP.add hQ
    rw [← evalGradient_add] at hadd
    convert hadd using 1
    all_goals first | rfl | (funext y; simp)
  | mul_X P j hP =>
    have hX : HasStrictFDerivAt (fun y : EuclideanSpace ℝ σ => y.ofLp j)
        (EuclideanSpace.proj (𝕜 := ℝ) j) x := by
      simpa only [EuclideanSpace.coe_proj] using (EuclideanSpace.proj (𝕜 := ℝ) j).hasStrictFDerivAt
    have hmul := hP.mul hX
    rw [← evalGradient_mul_X] at hmul
    convert hmul using 1
    funext y
    simp
end CurveSelection.Internal.NormalLagrange
end Math
end
end

-- UniformEquilibrium: MathUE/CurveSelection/LexIsolation.lean
section
noncomputable section
open Filter Set Topology
namespace Math
namespace CurveSelection.Internal.LexIsolation
open CurveSelection.LocalRootIsolation
def previousObjectiveLevelSet {E : Type*} {n : ℕ} (objective : Fin n → E → ℝ) (x : E)
    (j : Fin n) : Set E :=
  {z | ∀ l : {l : Fin n // l < j}, objective l.1 z = objective l.1 x}
theorem zz3b {E : Type*} [TopologicalSpace E] {n : ℕ}
    (objective : Fin n → E → ℝ) (S : Set E) (x : E) (j : Fin n)
    (hlex : IsLocalExtrOn (objective j) (S ∩ previousObjectiveLevelSet objective x j) x)
    (hautomatic : ∀ l : {l : Fin n // l < j},
      ∀ᶠ z in 𝓝 x, z ∈ S → objective l.1 z = objective l.1 x) :
    IsLocalExtrOn (objective j) S x := by
  have hall : ∀ᶠ z in 𝓝 x, ∀ l : {l : Fin n // l < j}, z ∈ S →
      objective l.1 z = objective l.1 x := eventually_all.2 hautomatic
  have key (p : E → Prop) (h : ∀ᶠ z in 𝓝[S ∩ previousObjectiveLevelSet objective x j] x, p z) :
      ∀ᶠ z in 𝓝[S] x, p z := by
    rw [eventually_nhdsWithin_iff] at h ⊢
    filter_upwards [h, hall] with z hz hza hzS
    exact hz ⟨hzS, fun l => hza l hzS⟩
  exact Or.imp (key _) (key _) hlex
theorem zz3l {E : Type*} [TopologicalSpace E]
    (R : Polynomial (Polynomial ℝ)) (parameter objective : E → ℝ) (S : Set E) (x : E)
    (hobjective : ContinuousAt objective x) (hparameter : ∀ z ∈ S, parameter z = parameter x)
    (hrelation : ∀ z ∈ S, bivEval R (parameter z) (objective z) = 0)
    (hderiv : bivEval R.derivative (parameter x) (objective x) ≠ 0) :
    ∀ᶠ z in 𝓝 x, z ∈ S → objective z = objective x := by
  filter_upwards [zz2n R parameter objective x
    hobjective hderiv] with z hz hzS
  exact hz (hparameter z hzS) (hrelation z hzS)
theorem zz12 {E : Type*} [TopologicalSpace E] {n : ℕ}
    (relation : Fin n → Polynomial (Polynomial ℝ)) (parameter : E → ℝ)
    (objective : Fin n → E → ℝ) (S : Set E) (x : E) (j : Fin n)
    (hobjective : ∀ l : Fin n, ContinuousAt (objective l) x)
    (hparameter : ∀ z ∈ S, parameter z = parameter x)
    (hrelation : ∀ l : Fin n, ∀ z ∈ S, bivEval (relation l) (parameter z) (objective l z) = 0)
    (hderiv : ∀ l : {l : Fin n // l < j},
      bivEval (relation l.1).derivative (parameter x) (objective l.1 x) ≠ 0)
    (hlex : IsLocalExtrOn (objective j) (S ∩ previousObjectiveLevelSet objective x j) x) :
    IsLocalExtrOn (objective j) S x :=
  zz3b objective S x j hlex fun l =>
    zz3l (relation l.1) parameter (objective l.1) S x
      (hobjective l.1) hparameter (hrelation l.1) (hderiv l)
end CurveSelection.Internal.LexIsolation
end Math
end
end

-- UniformEquilibrium: MathUE/CurveSelection/AssignmentLagrange.lean
section
noncomputable section
open Set
namespace Math
namespace CurveSelection.AssignmentLagrange
open CurveSelection.Internal.NormalLagrange.IsLocalExtrOn
private local instance (priority := 10000) assignmentAddCommGroup
    {σ : Type*} [Fintype σ] :
    AddCommGroup (σ → ℝ) :=
  Pi.normedAddCommGroup.toAddCommGroup
private local instance (priority := 10000) assignmentModule
    {σ : Type*} [Fintype σ] :
    Module ℝ (σ → ℝ) :=
  Pi.normedSpace.toModule
private local instance (priority := 10000) assignmentTopology
    {σ : Type*} [Fintype σ] :
    TopologicalSpace (σ → ℝ) :=
  (show PseudoMetricSpace (σ → ℝ) from
    inferInstance).toUniformSpace.toTopologicalSpace
private local instance (priority := 10000) realAddCommGroup : AddCommGroup ℝ :=
  Real.normedAddCommGroup.toAddCommGroup
private local instance (priority := 10000) realModule : Module ℝ ℝ :=
  RCLike.toInnerProductSpaceReal.toModule
def evalGradient {σ : Type*} [Fintype σ] (P : MvPolynomial σ ℝ) (x : σ → ℝ) : (σ → ℝ) →L[ℝ] ℝ :=
  ∑ j : σ, MvPolynomial.eval x (MvPolynomial.pderiv j P) • (ContinuousLinearMap.proj j)
@[simp]
theorem evalGradient_apply {σ : Type*} [Fintype σ] (P : MvPolynomial σ ℝ) (x d : σ → ℝ) :
    evalGradient P x d = ∑ j : σ, MvPolynomial.eval x (MvPolynomial.pderiv j P) * d j := by
  simp [evalGradient]
theorem hasStrictFDerivAt_eval {σ : Type*} [Fintype σ] (P : MvPolynomial σ ℝ) (x : σ → ℝ) :
    HasStrictFDerivAt (fun y : σ → ℝ => MvPolynomial.eval y P) (evalGradient P x) x := by
  unfold assignmentAddCommGroup assignmentModule assignmentTopology realAddCommGroup realModule
  classical
  let e : EuclideanSpace ℝ σ ≃L[ℝ] (σ → ℝ) := EuclideanSpace.equiv σ ℝ
  have hcomp := (CurveSelection.Internal.NormalLagrange.hasStrictFDerivAt_eval P (e.symm x)).comp
    x e.symm.hasStrictFDerivAt
  convert hcomp using 1
  · funext y
    rfl
  · ext d
    simp only [evalGradient_apply, CurveSelection.Internal.NormalLagrange.evalGradient_apply,
      ContinuousLinearMap.comp_apply]
    rfl
@[simp]
theorem evalGradient_single {σ : Type*} [Fintype σ] [DecidableEq σ] (P : MvPolynomial σ ℝ)
    (x : σ → ℝ) (k : σ) :
    evalGradient P x (Pi.single k 1) = MvPolynomial.eval x (MvPolynomial.pderiv k P) := by
  simp only [evalGradient_apply]
  rw [Finset.sum_eq_single k]
  · simp
  · intro j _ hne
    simp [hne]
  · simp
theorem exists_permanentMultipliers_of_localExtrOn {σ I : Type*} [Fintype σ] [Fintype I] {n : ℕ}
    (x : σ → ℝ) (P : I → MvPolynomial σ ℝ) (Q : Fin n → MvPolynomial σ ℝ)
    (hlocal : ∀ j : Fin n, IsLocalExtrOn (fun y : σ → ℝ => MvPolynomial.eval y (Q j))
      {y | ∀ i : I, MvPolynomial.eval y (P i) = MvPolynomial.eval x (P i)} x)
    (hindependent : LinearIndependent ℝ (fun i : I => evalGradient (P i) x)) :
    ∃ Λ : Fin n → I → ℝ, ∀ (j : Fin n) (k : σ),
      MvPolynomial.eval x (MvPolynomial.pderiv k (Q j)) =
        ∑ i : I, Λ j i * MvPolynomial.eval x (MvPolynomial.pderiv k (P i)) := by
  classical
  have hstage : ∀ j : Fin n, ∃ c : I → ℝ,
      (∑ i : I, c i • evalGradient (P i) x) + evalGradient (Q j) x = 0 := fun j =>
    zz46 (hlocal j)
      (fun i => hasStrictFDerivAt_eval (P i) x) (hasStrictFDerivAt_eval (Q j) x) hindependent
  choose c hc using hstage
  refine ⟨fun j i => -c j i, fun j k => ?_⟩
  have heval := congrArg (fun f : (σ → ℝ) →L[ℝ] ℝ => f (Pi.single k 1)) (hc j)
  simp only [add_apply, zero_apply, sum_apply, smul_apply, smul_eq_mul, evalGradient_single]
    at heval
  rw [eq_neg_of_add_eq_zero_right heval, ← Finset.sum_neg_distrib]
  exact Finset.sum_congr rfl fun i _ => by rw [neg_mul]
end CurveSelection.AssignmentLagrange
end Math
end
end

-- UniformEquilibrium: MathUE/CurveSelection/RelativePresentation.lean
section
noncomputable section
namespace Math
namespace CurveSelection.RelativePresentation
open CurveSelection.AssignmentLagrange
section
variable {R S T ι κ : Type*} [CommRing R] [CommRing S] [CommRing T] [Algebra R S]
  (P : Algebra.Presentation R S ι κ) (f : R →+* T) (z : ι → T)
def presentationPointRingHom (hrelation : ∀ j : κ, MvPolynomial.eval₂ f z (P.relation j) = 0) :
    S →+* T := by
  let ev : MvPolynomial ι R →+* T := MvPolynomial.eval₂Hom f z
  have hker : P.ker ≤ RingHom.ker ev := by
    rw [← P.span_range_relation_eq_ker, Ideal.span_le]
    intro Q hQ
    obtain ⟨j, rfl⟩ := hQ
    exact RingHom.mem_ker.mpr (hrelation j)
  let quotientHom : P.Quotient →+* T := Ideal.Quotient.lift P.ker ev hker
  exact quotientHom.comp P.quotientEquiv.symm.toRingHom
@[simp]
theorem zz0j
    (hrelation : ∀ j : κ, MvPolynomial.eval₂ f z (P.relation j) = 0) (s : S) :
    presentationPointRingHom P f z hrelation s = MvPolynomial.eval₂ f z (P.σ s) := by
  simp [presentationPointRingHom]
  rfl
theorem eval₂_eq_zero_of_mem_presentationKer
    (hrelation : ∀ j : κ, MvPolynomial.eval₂ f z (P.relation j) = 0) {Q : MvPolynomial ι R}
    (hQ : Q ∈ P.ker) : MvPolynomial.eval₂ f z Q = 0 := by
  have h : Ideal.span (Set.range P.relation) ≤ RingHom.ker (MvPolynomial.eval₂Hom f z) :=
    Ideal.span_le.2 (by rintro _ ⟨j, rfl⟩; exact RingHom.mem_ker.mpr (hrelation j))
  exact RingHom.mem_ker.mp (h (P.span_range_relation_eq_ker ▸ hQ))
@[simp]
theorem zz2p
    (hrelation : ∀ j : κ, MvPolynomial.eval₂ f z (P.relation j) = 0) (r : R) :
    presentationPointRingHom P f z hrelation (algebraMap R S r) = f r := by
  rw [zz0j]
  have hmem : P.σ (algebraMap R S r) - MvPolynomial.C r ∈ P.ker := by
    rw [P.ker_eq_ker_aeval_val, RingHom.mem_ker]; simp
  exact sub_eq_zero.mp (by simpa only [MvPolynomial.eval₂_sub, MvPolynomial.eval₂_C] using
    eval₂_eq_zero_of_mem_presentationKer P f z hrelation hmem)
end
def specializeParameterPolynomial {ι : Type*} (t : ℝ) :
    MvPolynomial ι (Polynomial ℝ) →+* MvPolynomial ι ℝ :=
  MvPolynomial.map (Polynomial.evalRingHom t)
@[simp]
theorem zz00 {ι : Type*} (P : MvPolynomial ι (Polynomial ℝ)) (t : ℝ)
    (x : ι → ℝ) : MvPolynomial.eval x (specializeParameterPolynomial t P) =
      MvPolynomial.eval₂ (Polynomial.evalRingHom t) x P := by
  simp [specializeParameterPolynomial]
@[simp]
theorem pderiv_specializeParameterPolynomial {ι : Type*} (i : ι) (P : MvPolynomial ι (Polynomial ℝ))
    (t : ℝ) : MvPolynomial.pderiv i (specializeParameterPolynomial t P) =
      specializeParameterPolynomial t (MvPolynomial.pderiv i P) :=
  MvPolynomial.pderiv_map
def presentationSectionMap {S ι κ ν : Type*} [CommRing S] [Algebra (Polynomial ℝ) S]
    (P : Algebra.Presentation (Polynomial ℝ) S ι κ) (t : ℝ) (coordinate : ν → S) :
    (ι → ℝ) → (ν → ℝ) :=
  fun z k => MvPolynomial.eval z (specializeParameterPolynomial t (P.σ (coordinate k)))
theorem continuous_presentationSectionMap {S ι κ ν : Type*} [CommRing S]
    [Algebra (Polynomial ℝ) S] [Finite ι] (P : Algebra.Presentation (Polynomial ℝ) S ι κ) (t : ℝ)
    (coordinate : ν → S) : Continuous (presentationSectionMap P t coordinate) :=
  continuous_pi fun _ => MvPolynomial.continuous_eval _
def flattenParameterPolynomial {ι : Type*} :
    MvPolynomial ι (Polynomial ℝ) →ₐ[ℝ] MvPolynomial (Option ι) ℝ :=
  (MvPolynomial.optionEquivRight ℝ ι).symm
@[simp]
theorem flattenParameterPolynomial_X {ι : Type*} (i : ι) :
    flattenParameterPolynomial (MvPolynomial.X i : MvPolynomial ι (Polynomial ℝ)) =
      MvPolynomial.X (some i) :=
  (MvPolynomial.optionEquivRight ℝ ι).injective (by simp [flattenParameterPolynomial])
@[simp]
theorem flattenParameterPolynomial_C {ι : Type*} (p : Polynomial ℝ) :
    flattenParameterPolynomial (MvPolynomial.C p : MvPolynomial ι (Polynomial ℝ)) =
      Polynomial.toMvPolynomial none p := by
  apply (MvPolynomial.optionEquivRight ℝ ι).injective
  induction p using Polynomial.induction_on' with
  | add p q hp hq => simp only [map_add, hp, hq]
  | monomial n a => rw [← Polynomial.C_mul_X_pow_eq_monomial]; simp [flattenParameterPolynomial]
@[simp]
theorem eval_flattenParameterPolynomial {ι : Type*} (P : MvPolynomial ι (Polynomial ℝ)) (t : ℝ)
    (x : ι → ℝ) : MvPolynomial.eval (fun o => o.elim t x) (flattenParameterPolynomial P) =
      MvPolynomial.eval₂ (Polynomial.evalRingHom t) x P := by
  induction P using MvPolynomial.induction_on <;> simp [*]
def evaluatedJacobiMatrix {S ι κ : Type*} [CommRing S] [Algebra (Polynomial ℝ) S] [Fintype κ]
    (P : Algebra.PreSubmersivePresentation (Polynomial ℝ) S ι κ) (t : ℝ) (x : ι → ℝ) :
    Matrix κ κ ℝ :=
  fun i j =>
    MvPolynomial.eval₂ (Polynomial.evalRingHom t) x (MvPolynomial.pderiv (P.map i) (P.relation j))
theorem evaluatedJacobiMatrix_eq_mapMatrix {S ι κ : Type*} [CommRing S] [Algebra (Polynomial ℝ) S]
    [Fintype κ] [DecidableEq κ] (P : Algebra.PreSubmersivePresentation (Polynomial ℝ) S ι κ)
    (t : ℝ) (x : ι → ℝ) : evaluatedJacobiMatrix P t x =
      (MvPolynomial.eval₂Hom (Polynomial.evalRingHom t) x).mapMatrix P.jacobiMatrix := by
  ext i j
  simp [evaluatedJacobiMatrix, Algebra.PreSubmersivePresentation.jacobiMatrix_apply]
theorem det_evaluatedJacobiMatrix {S ι κ : Type*} [CommRing S] [Algebra (Polynomial ℝ) S]
    [Fintype κ] [DecidableEq κ] (P : Algebra.PreSubmersivePresentation (Polynomial ℝ) S ι κ)
    (t : ℝ) (x : ι → ℝ) : (evaluatedJacobiMatrix P t x).det =
      MvPolynomial.eval₂ (Polynomial.evalRingHom t) x P.jacobiMatrix.det := by
  rw [evaluatedJacobiMatrix_eq_mapMatrix, ← RingHom.map_det]
  rfl
theorem zz2k {S ι κ : Type*} [CommRing S]
    [Algebra (Polynomial ℝ) S] [Fintype ι] [Fintype κ] [DecidableEq κ]
    (P : Algebra.PreSubmersivePresentation (Polynomial ℝ) S ι κ) (t : ℝ) (x : ι → ℝ)
    (hdet : (evaluatedJacobiMatrix P t x).det ≠ 0) :
    LinearIndependent ℝ
      (fun j : κ => evalGradient (specializeParameterPolynomial t (P.relation j)) x) := by
  classical
  have hc : LinearIndependent ℝ (evaluatedJacobiMatrix P t x).col :=
    Matrix.linearIndependent_cols_of_det_ne_zero hdet
  rw [Fintype.linearIndependent_iff] at hc ⊢
  refine fun c h => hc c (funext fun i => ?_)
  have hs (j : κ) : evalGradient (specializeParameterPolynomial t (P.relation j)) x
      (Pi.single (P.map i) 1) =
        MvPolynomial.eval₂ (Polynomial.evalRingHom t) x
          (MvPolynomial.pderiv (P.map i) (P.relation j)) := by
    rw [evalGradient_single, pderiv_specializeParameterPolynomial,
      zz00]
  simpa only [Finset.sum_apply, Pi.smul_apply, Pi.zero_apply, Matrix.col_apply, sum_apply,
    smul_apply, zero_apply, smul_eq_mul, hs, evaluatedJacobiMatrix] using
    congrArg (fun L : (ι → ℝ) →L[ℝ] ℝ => L (Pi.single (P.map i) 1)) h
theorem zz2l {S ι κ : Type*} [CommRing S]
    [Algebra (Polynomial ℝ) S] [Finite ι] [Fintype κ] [DecidableEq κ]
    (P : Algebra.PreSubmersivePresentation (Polynomial ℝ) S ι κ) (t : ℝ) (x : ι → ℝ)
    (Q : MvPolynomial ι (Polynomial ℝ))
    (hlocal : IsLocalExtrOn
      (fun z : ι → ℝ => MvPolynomial.eval z (specializeParameterPolynomial t Q))
      {z | ∀ j : κ, MvPolynomial.eval z (specializeParameterPolynomial t (P.relation j)) =
        MvPolynomial.eval x (specializeParameterPolynomial t (P.relation j))} x)
    (hdet : (evaluatedJacobiMatrix P t x).det ≠ 0) :
    ∃ Λ : κ → ℝ, ∀ k : ι,
      MvPolynomial.eval₂ (Polynomial.evalRingHom t) x (MvPolynomial.pderiv k Q) =
        ∑ j : κ, Λ j * MvPolynomial.eval₂ (Polynomial.evalRingHom t) x
          (MvPolynomial.pderiv k (P.relation j)) := by
  classical
  let : Fintype ι := Fintype.ofFinite ι
  let relation j := specializeParameterPolynomial t (P.relation j)
  obtain ⟨Λ, hΛ⟩ := exists_permanentMultipliers_of_localExtrOn x relation
    (fun _ : Fin 1 => specializeParameterPolynomial t Q) (fun _ => by simpa [relation] using hlocal)
    (by simpa [relation] using zz2k P t x hdet)
  exact ⟨Λ 0, fun k => by simpa [relation] using hΛ 0 k⟩
end CurveSelection.RelativePresentation
end Math
end
end

-- UniformEquilibrium: MathUE/CurveSelection/RelativePresentationGerm.lean
section
noncomputable section
open Filter Polynomial
namespace Math
namespace CurveSelection.RelativePresentationGerm
open CurveSelection.GermChart
open CurveSelection.Internal.GermComponent
open CurveSelection.RelativePresentation
theorem zz11 {σ : Type*} (x : ℕ → (σ → ℝ)) (parameter : σ)
    (p : ℝ[X]) : letI : Algebra ℝ[X] GermField := parameterGermAlgebra x parameter
    algebraMap ℝ[X] GermField p = ((fun n => p.eval (x n parameter)) : GermField) :=
  zz1h x parameter p
section
variable {S ι κ : Type*} [CommRing S] [Algebra ℝ[X] S] {germAlgebra : Algebra ℝ[X] GermField}
  (φ : letI := germAlgebra; S →ₐ[ℝ[X]] GermField) (P : Algebra.Presentation ℝ[X] S ι κ)
def relativePresentationSequence :
    ℕ → (ι → ℝ) :=
  fun n i => germRepresentative (φ (P.val i)) n
theorem coe_relativePresentationSequence (i : ι) :
    ((fun n => relativePresentationSequence φ P n i) : GermField) = φ (P.val i) :=
  zz0q _
variable (t : ℕ → ℝ)
  (hbase : ∀ p : ℝ[X], (@algebraMap ℝ[X] GermField _ _ germAlgebra) p =
    ((fun n => p.eval (t n)) : GermField))
include hbase
theorem coe_eval₂_relativePresentationSequence (Q : MvPolynomial ι ℝ[X]) :
    ((fun n => MvPolynomial.eval₂ (evalRingHom (t n)) (relativePresentationSequence φ P n) Q) :
      GermField) = φ (MvPolynomial.aeval P.val Q) := by
  let _ := germAlgebra
  induction Q using MvPolynomial.induction_on with
  | C p =>
    simp only [MvPolynomial.eval₂_C, MvPolynomial.aeval_C, coe_evalRingHom]
    rw [← hbase p, φ.commutes]
  | add Q R hQ hR => simp only [MvPolynomial.eval₂_add, map_add, ← hQ, ← hR]; rfl
  | mul_X Q i hQ =>
    simp only [MvPolynomial.eval₂_mul, MvPolynomial.eval₂_X, map_mul, MvPolynomial.aeval_X, ← hQ,
      ← coe_relativePresentationSequence φ P i]
    rfl
theorem eventually_eval₂_relativePresentationPolynomial (Q : MvPolynomial ι ℝ[X]) :
    ∀ᶠ n in (sequenceUltrafilter : Filter ℕ), MvPolynomial.eval₂ (evalRingHom (t n))
      (relativePresentationSequence φ P n) Q =
        germRepresentative (φ (MvPolynomial.aeval P.val Q)) n :=
  Germ.coe_eq.mp ((coe_eval₂_relativePresentationSequence φ P t hbase Q).trans
    (zz0q _).symm)
theorem eventually_eval₂_relativeRelation (j : κ) :
    ∀ᶠ n in (sequenceUltrafilter : Filter ℕ), MvPolynomial.eval₂ (evalRingHom (t n))
      (relativePresentationSequence φ P n) (P.relation j) = 0 := by
  let _ := germAlgebra
  filter_upwards [eventually_eval₂_relativePresentationPolynomial φ P t hbase (P.relation j),
    eventually_germRepresentative_zero] with n hn h
  rwa [P.aeval_val_relation, map_zero, h] at hn
theorem eventually_eval₂_relativeSection (s : S) :
    ∀ᶠ n in (sequenceUltrafilter : Filter ℕ), MvPolynomial.eval₂ (evalRingHom (t n))
      (relativePresentationSequence φ P n) (P.σ s) = germRepresentative (φ s) n := by
  let _ := germAlgebra
  simpa [P.aeval_val_σ] using eventually_eval₂_relativePresentationPolynomial φ P t hbase (P.σ s)
end
variable {S ι κ : Type*} [CommRing S] [Algebra ℝ[X] S] {germAlgebra : Algebra ℝ[X] GermField}
  [Fintype κ] [DecidableEq κ] (φ : letI := germAlgebra; S →ₐ[ℝ[X]] GermField)
  (P : Algebra.SubmersivePresentation ℝ[X] S ι κ) (t : ℕ → ℝ)
  (hbase : ∀ p : ℝ[X], (@algebraMap ℝ[X] GermField _ _ germAlgebra) p =
    ((fun n => p.eval (t n)) : GermField))
include hbase
theorem eventually_eval₂_jacobiMatrix_det_ne_zero :
    ∀ᶠ n in (sequenceUltrafilter : Filter ℕ), MvPolynomial.eval₂ (evalRingHom (t n))
      (relativePresentationSequence φ P.toPreSubmersivePresentation.toPresentation n)
      P.jacobiMatrix.det ≠ 0 := by
  let _ := germAlgebra
  refine Ultrafilter.eventually_not.2 fun h => (P.jacobian_isUnit.map φ).ne_zero ?_
  rw [P.jacobian_eq_jacobiMatrix_det, P.algebraMap_apply,
    ← coe_eval₂_relativePresentationSequence φ _ t hbase]
  exact Germ.coe_eq.mpr h
theorem zz4e :
    ∀ᶠ n in (sequenceUltrafilter : Filter ℕ), (evaluatedJacobiMatrix P.toPreSubmersivePresentation
      (t n) (relativePresentationSequence φ P.toPreSubmersivePresentation.toPresentation n)).det ≠
      0 :=
  (eventually_eval₂_jacobiMatrix_det_ne_zero φ P t hbase).mono fun n hn => by
    rwa [det_evaluatedJacobiMatrix]
theorem zz2b :
    ∃ a : ℕ → (ι → ℝ), (∀ᶠ n in (sequenceUltrafilter : Filter ℕ),
      (∀ j : κ, MvPolynomial.eval₂ (evalRingHom (t n)) (a n) (P.relation j) = 0) ∧
        MvPolynomial.eval₂ (evalRingHom (t n)) (a n) P.jacobiMatrix.det ≠ 0) ∧
      ∀ s : S, ∀ᶠ n in (sequenceUltrafilter : Filter ℕ),
        MvPolynomial.eval₂ (evalRingHom (t n)) (a n) (P.σ s) = germRepresentative (φ s) n :=
  ⟨relativePresentationSequence φ P.toPreSubmersivePresentation.toPresentation,
    (eventually_all.2 fun j => eventually_eval₂_relativeRelation φ _ t hbase j).and
      (eventually_eval₂_jacobiMatrix_det_ne_zero φ P t hbase),
    eventually_eval₂_relativeSection φ _ t hbase⟩
theorem zz24 :
    ∃ a : ℕ → (ι → ℝ), (∀ᶠ n in (sequenceUltrafilter : Filter ℕ),
      (∀ j : κ, MvPolynomial.eval₂ (evalRingHom (t n)) (a n) (P.relation j) = 0) ∧
        (evaluatedJacobiMatrix P.toPreSubmersivePresentation (t n) (a n)).det ≠ 0) ∧
      ∀ s : S, ∀ᶠ n in (sequenceUltrafilter : Filter ℕ),
        MvPolynomial.eval₂ (evalRingHom (t n)) (a n) (P.σ s) = germRepresentative (φ s) n := by
  obtain ⟨a, h, hs⟩ := zz2b φ P t hbase
  exact ⟨a, h.mono fun n hn => ⟨hn.1, by rw [det_evaluatedJacobiMatrix]; exact hn.2⟩, hs⟩
end CurveSelection.RelativePresentationGerm
end Math
end
end

-- UniformEquilibrium: MathUE/CurveSelection/RelativeSequenceCriticalAlgebraicity.lean
section
noncomputable section
open Filter
namespace Math
namespace CurveSelection.RelativeSequenceCriticalAlgebraicity
open CurveSelection.AmbientCriticalAlgebraicity CurveSelection.GermChart
open CurveSelection.Internal.GermComponent
theorem eval₂_map_parameterFractionRing_germ {σ ι : Type*} (x : ℕ → (σ → ℝ)) (parameter : σ)
    (hinjective : Function.Injective (fun n => x n parameter)) (y : ℕ → (ι → ℝ))
    (Q : MvPolynomial ι (Polynomial ℝ)) :
    let K := FractionRing (Polynomial ℝ)
    letI : Algebra K GermField := parameterFractionRingGermAlgebra x parameter hinjective
    MvPolynomial.eval₂ (algebraMap K GermField) (fun i => ((fun n => y n i) : GermField))
        (Q.map (algebraMap (Polynomial ℝ) K)) =
      (((fun n => MvPolynomial.eval₂ (Polynomial.evalRingHom (x n parameter)) (y n) Q) :
        ℕ → ℝ) : GermField) := by
  dsimp only
  let K := FractionRing (Polynomial ℝ)
  let : Algebra K GermField := parameterFractionRingGermAlgebra x parameter hinjective
  rw [MvPolynomial.eval₂_map]
  have hcoeff : (algebraMap K GermField).comp (algebraMap (Polynomial ℝ) K) =
      (parameterGermEval x parameter).toRingHom :=
    DFunLike.ext _ _ fun p => zz0h x parameter hinjective p
  rw [hcoeff]
  induction Q using MvPolynomial.induction_on with
  | C p =>
    simp only [MvPolynomial.eval₂_C, Polynomial.coe_evalRingHom]
    exact zz1h x parameter p
  | add P Q hP hQ =>
    simp only [MvPolynomial.eval₂_add]
    rw [hP, hQ, ← Filter.Germ.coe_add]
    exact Filter.Germ.coe_eq.2 (Eventually.of_forall fun _ => rfl)
  | mul_X P i hP =>
    simp only [MvPolynomial.eval₂_mul, MvPolynomial.eval₂_X]
    rw [hP, ← Filter.Germ.coe_mul]
    exact Filter.Germ.coe_eq.2 (Eventually.of_forall fun _ => rfl)
theorem zz18 {σ ι I : Type*}
    [Finite ι] [Fintype I] (x : ℕ → (σ → ℝ)) (parameter : σ)
    (hinjective : Function.Injective (fun n => x n parameter)) (y : ℕ → (ι → ℝ))
    (P : I → MvPolynomial ι (Polynomial ℝ)) (Q : MvPolynomial ι (Polynomial ℝ)) (Λ : ℕ → I → ℝ)
    (hzero : ∀ i, ∀ᶠ n in (sequenceUltrafilter : Filter ℕ),
      MvPolynomial.eval₂ (Polynomial.evalRingHom (x n parameter)) (y n) (P i) = 0)
    (hcritical : ∀ k, ∀ᶠ n in (sequenceUltrafilter : Filter ℕ),
      MvPolynomial.eval₂ (Polynomial.evalRingHom (x n parameter)) (y n) (MvPolynomial.pderiv k Q) =
        ∑ i : I, Λ n i * MvPolynomial.eval₂ (Polynomial.evalRingHom (x n parameter)) (y n)
          (MvPolynomial.pderiv k (P i))) :
    let K := FractionRing (Polynomial ℝ)
    letI : Algebra K GermField := parameterFractionRingGermAlgebra x parameter hinjective
    IsAlgebraic K (((fun n => MvPolynomial.eval₂ (Polynomial.evalRingHom (x n parameter)) (y n) Q) :
      ℕ → ℝ) : GermField) := by
  let : Fintype ι := Fintype.ofFinite ι
  dsimp only
  let K := FractionRing (Polynomial ℝ)
  let : Algebra K GermField := parameterFractionRingGermAlgebra x parameter hinjective
  let yg : ι → GermField := fun k => ((fun n => y n k) : GermField)
  let PK : I → MvPolynomial ι K := fun i => (P i).map (algebraMap (Polynomial ℝ) K)
  let QK : MvPolynomial ι K := Q.map (algebraMap (Polynomial ℝ) K)
  have hzeroG : ∀ i, MvPolynomial.eval₂ (algebraMap K GermField) yg (PK i) = 0 := fun i => by
    rw [eval₂_map_parameterFractionRing_germ x parameter hinjective y (P i)]
    exact Filter.Germ.coe_eq.2 (hzero i)
  have hcriticalG : ∀ k, MvPolynomial.eval₂ (algebraMap K GermField) yg (MvPolynomial.pderiv k QK) =
      ∑ i : I, ((fun n => Λ n i : ℕ → ℝ) : GermField) *
        MvPolynomial.eval₂ (algebraMap K GermField) yg (MvPolynomial.pderiv k (PK i)) := by
    intro k
    simp only [QK, PK, MvPolynomial.pderiv_map]
    rw [eval₂_map_parameterFractionRing_germ x parameter hinjective y (MvPolynomial.pderiv k Q)]
    have hPi : ∀ i : I, MvPolynomial.eval₂ (algebraMap K GermField) yg
        ((MvPolynomial.pderiv k (P i)).map (algebraMap (Polynomial ℝ) K)) =
          (((fun n => MvPolynomial.eval₂ (Polynomial.evalRingHom (x n parameter)) (y n)
            (MvPolynomial.pderiv k (P i))) : ℕ → ℝ) : GermField) := fun i =>
      eval₂_map_parameterFractionRing_germ x parameter hinjective y (MvPolynomial.pderiv k (P i))
    simp_rw [hPi]
    let φ : (ℕ → ℝ) →+* GermField := Filter.Germ.coeRingHom (sequenceUltrafilter : Filter ℕ)
    change φ (fun n => MvPolynomial.eval₂ (Polynomial.evalRingHom (x n parameter)) (y n)
        (MvPolynomial.pderiv k Q)) = ∑ i : I, φ (fun n => Λ n i) *
          φ (fun n => MvPolynomial.eval₂ (Polynomial.evalRingHom (x n parameter)) (y n)
            (MvPolynomial.pderiv k (P i)))
    simp_rw [← map_mul]
    rw [← map_sum]
    refine Filter.Germ.coe_eq.2 ?_
    filter_upwards [hcritical k] with n hn
    simpa only [Finset.sum_apply, Pi.mul_apply] using hn
  have h := zz1v yg PK hzeroG QK _ hcriticalG
  rwa [eval₂_map_parameterFractionRing_germ x parameter hinjective y Q] at h
end CurveSelection.RelativeSequenceCriticalAlgebraicity
end Math
end
end

-- UniformEquilibrium: MathUE/CurveSelection/RelativeLexAlgebraicity.lean
section
noncomputable section
open Filter Set
namespace Math
namespace CurveSelection.RelativeLexAlgebraicity
open CurveSelection.Internal.LexIsolation
open CurveSelection.RelativePresentation
open CurveSelection.RelativePresentationGerm
open CurveSelection.RelativeSequenceCriticalAlgebraicity
open CurveSelection.GermChart
open CurveSelection.Internal.GermComponent
open Polynomial
def presentationFiber {S ι κ : Type*} [CommRing S] [Algebra (Polynomial ℝ) S]
    (P : Algebra.Presentation (Polynomial ℝ) S ι κ) (t : ℝ) (x : ι → ℝ) : Set (ι → ℝ) :=
  {z | ∀ i : κ, MvPolynomial.eval z (specializeParameterPolynomial t (P.relation i)) =
    MvPolynomial.eval x (specializeParameterPolynomial t (P.relation i))}
def presentationObjective {S ι κ : Type*} [CommRing S] [Algebra (Polynomial ℝ) S]
    (P : Algebra.Presentation (Polynomial ℝ) S ι κ) (t : ℝ) (s : S) (z : ι → ℝ) : ℝ :=
  MvPolynomial.eval z (specializeParameterPolynomial t (P.σ s))
theorem bivEval_presentationObjective_eq_zero {S ι κ : Type*} [CommRing S] [Algebra ℝ[X] S]
    (P : Algebra.Presentation ℝ[X] S ι κ) (t : ℝ) (z : ι → ℝ)
    (hrelation : ∀ i : κ, MvPolynomial.eval₂ (evalRingHom t) z (P.relation i) = 0) (s : S)
    (R : ℝ[X][X]) (hR : aeval s R = 0) : bivEval R t (presentationObjective P t s z) = 0 := by
  let ψ := presentationPointRingHom P (evalRingHom t) z hrelation
  have h₁ : ψ.comp (algebraMap ℝ[X] S) = evalRingHom t :=
    RingHom.ext (zz2p P (evalRingHom t) z hrelation)
  have h₂ : ψ s = presentationObjective P t s z := by
    rw [zz0j]; exact (zz00 (P.σ s) t z).symm
  have := congrArg ψ hR
  rwa [aeval_def, hom_eval₂, map_zero, h₁, h₂] at this
theorem zz0v {S ι κ : Type*} [CommRing S]
    [Algebra ℝ[X] S] (P : Algebra.Presentation ℝ[X] S ι κ) (t : ℝ) (x z : ι → ℝ)
    (hx : ∀ i : κ, MvPolynomial.eval₂ (evalRingHom t) x (P.relation i) = 0)
    (hz : z ∈ presentationFiber P t x) (s : S) (R : ℝ[X][X]) (hR : aeval s R = 0) :
    bivEval R t (presentationObjective P t s z) = 0 :=
  bivEval_presentationObjective_eq_zero P t z (fun i => by
    rw [← zz00, hz i, zz00, hx i])
    s R hR
theorem zz35 {S ι κ : Type*} {d : ℕ} [CommRing S]
    [Algebra ℝ[X] S] [Finite ι] (P : Algebra.Presentation ℝ[X] S ι κ) (t : ℕ → ℝ)
    (a : ℕ → (ι → ℝ)) (objective : Fin d → S)
    (relation : ∀ j : Fin d, {l : Fin d // l < j} → ℝ[X][X])
    (hrelationS : ∀ (j : Fin d) (l : {l : Fin d // l < j}),
      aeval (objective l.1) (relation j l) = 0)
    (hrelations : ∀ᶠ n in (sequenceUltrafilter : Filter ℕ),
      ∀ i : κ, MvPolynomial.eval₂ (evalRingHom (t n)) (a n) (P.relation i) = 0)
    (hderiv : ∀ (j : Fin d) (l : {l : Fin d // l < j}), ∀ᶠ n in (sequenceUltrafilter : Filter ℕ),
      bivEval (relation j l).derivative (t n)
        (presentationObjective P (t n) (objective l.1) (a n)) ≠ 0)
    (hlex : ∀ j : Fin d, ∀ᶠ n in (sequenceUltrafilter : Filter ℕ),
      IsLocalExtrOn (presentationObjective P (t n) (objective j)) (presentationFiber P (t n) (a n) ∩
        previousObjectiveLevelSet (fun l z => presentationObjective P (t n) (objective l) z)
          (a n) j) (a n)) :
    ∀ j : Fin d, ∀ᶠ n in (sequenceUltrafilter : Filter ℕ),
      IsLocalExtrOn (presentationObjective P (t n) (objective j)) (presentationFiber P (t n) (a n))
        (a n) := by
  let : Fintype ι := Fintype.ofFinite ι
  intro j
  filter_upwards [hrelations, eventually_all.2 (hderiv j), hlex j] with n h₁ h₂ h₃
  apply zz12
    (fun l => if hl : l < j then relation j ⟨l, hl⟩ else 0) (fun _ : ι → ℝ => t n)
    (fun l z => presentationObjective P (t n) (objective l) z) (presentationFiber P (t n) (a n))
    (a n) j
  · exact fun l => (MvPolynomial.continuous_eval _).continuousAt
  · exact fun _ _ => rfl
  · intro l z hz
    by_cases hl : l < j
    · simpa [hl] using zz0v P (t n) (a n) z h₁ hz
        (objective l) _ (hrelationS j ⟨l, hl⟩)
    · simp [hl, bivEval]
  · exact fun l => by simpa [l.2] using h₂ l
  · exact h₃
def RelativeNormalCriticalAt {S ι κ : Type*} {d : ℕ} [CommRing S] [Algebra (Polynomial ℝ) S]
    [Fintype κ] (P : Algebra.Presentation (Polynomial ℝ) S ι κ) (t : ℝ) (a : ι → ℝ)
    (objective : Fin d → S) (Λ : Fin d → κ → ℝ) : Prop :=
  ∀ (j : Fin d) (k : ι),
    MvPolynomial.eval₂ (Polynomial.evalRingHom t) a (MvPolynomial.pderiv k (P.σ (objective j))) =
      ∑ i : κ, Λ j i *
        MvPolynomial.eval₂ (Polynomial.evalRingHom t) a (MvPolynomial.pderiv k (P.relation i))
theorem zz2w {S ι κ : Type*} {d : ℕ} [CommRing S]
    [Algebra ℝ[X] S] [Finite ι] [Fintype κ] [DecidableEq κ]
    (P : Algebra.PreSubmersivePresentation ℝ[X] S ι κ) (t : ℕ → ℝ) (a : ℕ → (ι → ℝ))
    (objective : Fin d → S) (relation : ∀ j : Fin d, {l : Fin d // l < j} → ℝ[X][X])
    (hrelationS : ∀ (j : Fin d) (l : {l : Fin d // l < j}),
      aeval (objective l.1) (relation j l) = 0)
    (hrelations : ∀ᶠ n in (sequenceUltrafilter : Filter ℕ),
      ∀ i : κ, MvPolynomial.eval₂ (evalRingHom (t n)) (a n) (P.relation i) = 0)
    (hdet : ∀ᶠ n in (sequenceUltrafilter : Filter ℕ), (evaluatedJacobiMatrix P (t n) (a n)).det ≠ 0)
    (hderiv : ∀ (j : Fin d) (l : {l : Fin d // l < j}), ∀ᶠ n in (sequenceUltrafilter : Filter ℕ),
      bivEval (relation j l).derivative (t n)
        (presentationObjective P.toPresentation (t n) (objective l.1) (a n)) ≠ 0)
    (hlex : ∀ j : Fin d, ∀ᶠ n in (sequenceUltrafilter : Filter ℕ),
      IsLocalExtrOn (presentationObjective P.toPresentation (t n) (objective j))
        (presentationFiber P.toPresentation (t n) (a n) ∩ previousObjectiveLevelSet
          (fun l z => presentationObjective P.toPresentation (t n) (objective l) z) (a n) j)
        (a n)) :
    ∃ Λ : ℕ → Fin d → κ → ℝ, ∀ᶠ n in (sequenceUltrafilter : Filter ℕ),
      RelativeNormalCriticalAt P.toPresentation (t n) (a n) objective (Λ n) := by
  classical
  let : Fintype ι := Fintype.ofFinite ι
  have hex : ∀ᶠ n in (sequenceUltrafilter : Filter ℕ),
      ∃ L, RelativeNormalCriticalAt P.toPresentation (t n) (a n) objective L := by
    filter_upwards [eventually_all.2 (zz35
      P.toPresentation t a objective relation hrelationS hrelations hderiv hlex), hdet] with n h₁ h₂
    choose L hL using fun j =>
      zz2l P (t n) (a n) (P.σ (objective j)) (h₁ j)
        h₂
    exact ⟨L, hL⟩
  exact ⟨fun n =>
    Classical.epsilon (RelativeNormalCriticalAt P.toPresentation (t n) (a n) objective),
    hex.mono fun n h => Classical.epsilon_spec h⟩
theorem zz16 {S ι κ σ : Type*}
    {d : ℕ} [CommRing S] [Algebra ℝ[X] S] {germAlgebra : Algebra ℝ[X] GermField} [Finite ι]
    [Fintype κ] (source : ℕ → (σ → ℝ)) (parameter : σ)
    (hinjective : Function.Injective (fun n => source n parameter))
    (φ : letI := germAlgebra; S →ₐ[ℝ[X]] GermField) (P : Algebra.SubmersivePresentation ℝ[X] S ι κ)
    (hbase : ∀ p : ℝ[X], (@algebraMap ℝ[X] GermField _ _ germAlgebra) p =
      ((fun n => p.eval (source n parameter)) : GermField))
    (objective : Fin d → S) (relation : ∀ j : Fin d, {l : Fin d // l < j} → ℝ[X][X])
    (hrelationS : ∀ (j : Fin d) (l : {l : Fin d // l < j}),
      aeval (objective l.1) (relation j l) = 0)
    (hderiv : ∀ (j : Fin d) (l : {l : Fin d // l < j}), ∀ᶠ n in (sequenceUltrafilter : Filter ℕ),
      bivEval (relation j l).derivative (source n parameter)
        (presentationObjective P.toPreSubmersivePresentation.toPresentation (source n parameter)
          (objective l.1)
          (relativePresentationSequence φ P.toPreSubmersivePresentation.toPresentation n)) ≠ 0)
    (hlex : ∀ j : Fin d, ∀ᶠ n in (sequenceUltrafilter : Filter ℕ),
      IsLocalExtrOn (presentationObjective P.toPreSubmersivePresentation.toPresentation
        (source n parameter) (objective j))
        (presentationFiber P.toPreSubmersivePresentation.toPresentation (source n parameter)
          (relativePresentationSequence φ P.toPreSubmersivePresentation.toPresentation n) ∩
          previousObjectiveLevelSet (fun l z => presentationObjective
            P.toPreSubmersivePresentation.toPresentation (source n parameter) (objective l) z)
            (relativePresentationSequence φ P.toPreSubmersivePresentation.toPresentation n) j)
        (relativePresentationSequence φ P.toPreSubmersivePresentation.toPresentation n)) :
    let K := FractionRing ℝ[X]
    letI : Algebra K GermField := parameterFractionRingGermAlgebra source parameter hinjective
    ∃ Λ : ℕ → Fin d → κ → ℝ,
      (∀ᶠ n in (sequenceUltrafilter : Filter ℕ),
        RelativeNormalCriticalAt P.toPreSubmersivePresentation.toPresentation (source n parameter)
          (relativePresentationSequence φ P.toPreSubmersivePresentation.toPresentation n)
          objective (Λ n)) ∧
      ∀ j : Fin d, IsAlgebraic K (φ (objective j)) := by
  let _ := germAlgebra
  classical
  let : Fintype ι := Fintype.ofFinite ι
  dsimp only
  let : Algebra (FractionRing ℝ[X]) GermField :=
    parameterFractionRingGermAlgebra source parameter hinjective
  let t n := source n parameter
  let P₁ := P.toPreSubmersivePresentation.toPresentation
  let a := relativePresentationSequence φ P₁
  have hrel : ∀ᶠ n in (sequenceUltrafilter : Filter ℕ),
      ∀ i : κ, MvPolynomial.eval₂ (evalRingHom (t n)) (a n) (P.relation i) = 0 :=
    eventually_all.2 fun i => eventually_eval₂_relativeRelation φ P₁ t hbase i
  obtain ⟨Λ, hΛ⟩ := zz2w P.toPreSubmersivePresentation
    t a objective relation hrelationS hrel
    (zz4e φ P t hbase) hderiv hlex
  refine ⟨Λ, hΛ, fun j => ?_⟩
  have hs : (((fun n => MvPolynomial.eval₂ (evalRingHom (t n)) (a n) (P.σ (objective j))) :
      ℕ → ℝ) : GermField) = φ (objective j) := by
    simpa [a, P₁, t, P.aeval_val_σ] using
      coe_eval₂_relativePresentationSequence φ P₁ t hbase (P.σ (objective j))
  rw [← hs]
  exact zz18 source parameter
    hinjective a (fun i => P.relation i) (P.σ (objective j)) (fun n i => Λ n j i)
    (fun i => hrel.mono fun n hn => hn i) fun k => hΛ.mono fun n hn => hn j k
end CurveSelection.RelativeLexAlgebraicity
end Math
end
end

-- UniformEquilibrium: MathUE/CurveSelection/LocalizedSeparableRelation.lean
section
noncomputable section
open Filter
namespace Math
namespace CurveSelection.LocalizedSeparableRelation
open CurveSelection.AlgebraicRelation CurveSelection.GermAlgebraicRelation CurveSelection.GermChart
open CurveSelection.Internal.GermComponent CurveSelection.RelativeLexAlgebraicity
open CurveSelection.RelativePresentation CurveSelection.RelativePresentationGerm
theorem localizedGermParameterAlgHom_injective {σ : Type*} (source : ℕ → (σ → ℝ))
    (J : Ideal (MvPolynomial σ ℝ)) (parameter : σ) (g : MvPolynomial σ ℝ) (hg : g ∉ J)
    (hJmem : ∀ Q : MvPolynomial σ ℝ,
      Q ∈ J ↔ ∀ᶠ n in (sequenceUltrafilter : Filter ℕ), MvPolynomial.eval (source n) Q = 0) :
    letI : Algebra (Polynomial ℝ) (MvPolynomial σ ℝ ⧸ J) :=
      CurveSelection.FunctionField.parameterPolynomialAlgebra J parameter
    letI : Algebra (Polynomial ℝ) GermField := parameterGermAlgebra source parameter
    Function.Injective (localizedGermParameterAlgHom source J parameter g hg hJmem) := by
  let : Algebra (Polynomial ℝ) (MvPolynomial σ ℝ ⧸ J) :=
    CurveSelection.FunctionField.parameterPolynomialAlgebra J parameter
  let : Algebra (Polynomial ℝ) GermField := parameterGermAlgebra source parameter
  rw [localizedGermParameterAlgHom]
  refine (IsLocalization.lift_injective_iff _).2 fun a b => ⟨fun hab => ?_, fun hab => ?_⟩
  · have h := congrArg (IsLocalization.lift (M := Submonoid.powers (Ideal.Quotient.mk J g))
      (S := Localization.Away (Ideal.Quotient.mk J g))
      (g := (quotientGermParameterAlgHom source J parameter hJmem).toRingHom) (fun s => by
        obtain ⟨n, hn⟩ := s.property
        rw [← hn, map_pow]
        refine IsUnit.pow _ (isUnit_iff_ne_zero.2 fun h0 => ?_)
        refine Ideal.Quotient.eq_zero_iff_mem.not.2 hg
          (zz19 source J hJmem ?_)
        simpa [quotientGermParameterAlgHom] using h0)) hab
    simpa only [IsLocalization.lift_eq] using h
  · obtain rfl := zz19 source J hJmem
      (by simpa [quotientGermParameterAlgHom] using hab)
    rfl
theorem zz2m {σ S : Type*} [CommRing S]
    [Algebra (Polynomial ℝ) S] (source : ℕ → (σ → ℝ)) (parameter : σ)
    (hinjective : Function.Injective (fun n => source n parameter)) :
    letI : Algebra (Polynomial ℝ) GermField := parameterGermAlgebra source parameter
    ∀ (φ : S →ₐ[Polynomial ℝ] GermField), Function.Injective φ →
      ∀ (s : S) (value : ℕ → ℝ), ((value : ℕ → ℝ) : GermField) = φ s →
        (letI : Algebra (FractionRing (Polynomial ℝ)) GermField :=
          parameterFractionRingGermAlgebra source parameter hinjective
         IsAlgebraic (FractionRing (Polynomial ℝ)) (φ s)) →
        ∃ Q : Polynomial (Polynomial ℝ), Q ≠ 0 ∧ Polynomial.aeval s Q = 0 ∧
          ∀ᶠ n in (sequenceUltrafilter : Filter ℕ),
            bivEval Q.derivative (source n parameter) (value n) ≠ 0 := by
  let : Algebra (Polynomial ℝ) GermField := parameterGermAlgebra source parameter
  intro φ hφ s value hvalue halgebraic
  let K := FractionRing (Polynomial ℝ)
  let : Algebra K GermField := parameterFractionRingGermAlgebra source parameter hinjective
  obtain ⟨Q, hQne, hroot, hderiv⟩ := zz1y
    (R := Polynomial ℝ) (K := K) (L := GermField) (φ s) halgebraic
  have hbase : (algebraMap K GermField).comp (algebraMap (Polynomial ℝ) K) =
      algebraMap (Polynomial ℝ) GermField :=
    DFunLike.ext _ _ fun p => zz0h source parameter hinjective p
  have hrootS : Polynomial.aeval s Q = 0 := by
    apply hφ
    rw [map_zero, ← Polynomial.aeval_algHom_apply, Polynomial.aeval_eq_aeval_map hbase]
    exact hroot
  have hv : ∀ᶠ n in (sequenceUltrafilter : Filter ℕ), value n = germRepresentative (φ s) n :=
    Filter.Germ.coe_eq.1 (hvalue.trans (zz0q (φ s)).symm)
  refine ⟨Q, hQne, hrootS, Ultrafilter.eventually_not.2 fun h0 => hderiv ?_⟩
  rw [← coe_bivEval_germRepresentative source parameter hinjective (φ s) Q.derivative]
  refine Filter.Germ.coe_eq.2 ?_
  filter_upwards [h0, hv] with n hn hnv
  simpa [hnv] using hn
theorem zz0o
    {σ ι κ : Type*} (source : ℕ → (σ → ℝ)) (parameter : σ)
    (hinjective : Function.Injective (fun n => source n parameter)) (J : Ideal (MvPolynomial σ ℝ))
    (g : MvPolynomial σ ℝ) (hg : g ∉ J)
    (hJmem : ∀ Q : MvPolynomial σ ℝ,
      Q ∈ J ↔ ∀ᶠ n in (sequenceUltrafilter : Filter ℕ), MvPolynomial.eval (source n) Q = 0) :
    letI : Algebra (Polynomial ℝ) (MvPolynomial σ ℝ ⧸ J) :=
      CurveSelection.FunctionField.parameterPolynomialAlgebra J parameter
    letI : Algebra (Polynomial ℝ) GermField := parameterGermAlgebra source parameter
    let φ : Localization.Away (Ideal.Quotient.mk J g) →ₐ[Polynomial ℝ] GermField :=
      localizedGermParameterAlgHom source J parameter g hg hJmem
    ∀ (P : Algebra.Presentation (Polynomial ℝ) (Localization.Away (Ideal.Quotient.mk J g)) ι κ)
      (s : Localization.Away (Ideal.Quotient.mk J g)),
      (let K := FractionRing (Polynomial ℝ)
       letI : Algebra K GermField := parameterFractionRingGermAlgebra source parameter hinjective
       IsAlgebraic K (φ s)) →
      ∃ Q : Polynomial (Polynomial ℝ), Q ≠ 0 ∧ Polynomial.aeval s Q = 0 ∧
        ∀ᶠ n in (sequenceUltrafilter : Filter ℕ), bivEval Q.derivative (source n parameter)
          (presentationObjective P (source n parameter) s (relativePresentationSequence φ P n)) ≠
            0 := by
  simp only
  let : Algebra (Polynomial ℝ) (MvPolynomial σ ℝ ⧸ J) :=
    CurveSelection.FunctionField.parameterPolynomialAlgebra J parameter
  let : Algebra (Polynomial ℝ) GermField := parameterGermAlgebra source parameter
  intro P s halgebraic
  let φ : Localization.Away (Ideal.Quotient.mk J g) →ₐ[Polynomial ℝ] GermField :=
    localizedGermParameterAlgHom source J parameter g hg hJmem
  let value : ℕ → ℝ := fun n =>
    presentationObjective P (source n parameter) s (relativePresentationSequence φ P n)
  have hvalue : ((value : ℕ → ℝ) : GermField) = φ s := by
    rw [← zz0q (φ s)]
    refine Filter.Germ.coe_eq.2 ?_
    filter_upwards [eventually_eval₂_relativeSection φ P (fun n => source n parameter)
      (zz11 source parameter) s] with n hn
    simpa [value, presentationObjective, zz00] using hn
  exact zz2m source parameter hinjective φ
    (localizedGermParameterAlgHom_injective source J parameter g hg hJmem) s value hvalue halgebraic
end CurveSelection.LocalizedSeparableRelation
end Math
end
end

-- UniformEquilibrium: MathUE/CurveSelection/RelativeChartSequence.lean
section
noncomputable section
open Filter
namespace Math
namespace CurveSelection.RelativeChartSequence
open CurveSelection.FunctionField
open CurveSelection.GermChart
open CurveSelection.Internal.GermComponent
open CurveSelection.RelativePresentation
open CurveSelection.RelativePresentationGerm
open CurveSelection.RelativeSmoothGerm
theorem zz2c {σ : Type*} [Finite σ]
    (x : ℕ → (σ → ℝ)) (parameter : σ) (hanti : StrictAnti (fun n => x n parameter)) :
    ∃ (g : MvPolynomial σ ℝ) (hg : g ∉ sequenceGermIdeal x),
      (∀ᶠ n in (sequenceUltrafilter : Filter ℕ), MvPolynomial.eval (x n) g ≠ 0) ∧
      letI : Algebra (Polynomial ℝ) (MvPolynomial σ ℝ ⧸ sequenceGermIdeal x) :=
        parameterPolynomialAlgebra (sequenceGermIdeal x) parameter
      letI : Algebra (Polynomial ℝ) GermField := parameterGermAlgebra x parameter
      let φ : Localization.Away (Ideal.Quotient.mk (sequenceGermIdeal x) g) →ₐ[Polynomial ℝ]
          GermField :=
        localizedGermParameterAlgHom x (sequenceGermIdeal x) parameter g hg
          (zz0d x)
      ∃ (numberOfVariables numberOfRelations : ℕ)
          (P : Algebra.SubmersivePresentation (Polynomial ℝ)
            (Localization.Away (Ideal.Quotient.mk (sequenceGermIdeal x) g))
            (Fin numberOfVariables) (Fin numberOfRelations))
          (a : ℕ → (Fin numberOfVariables → ℝ)),
        (∀ᶠ n in (sequenceUltrafilter : Filter ℕ),
          (∀ j : Fin numberOfRelations,
            MvPolynomial.eval₂ (Polynomial.evalRingHom (x n parameter)) (a n) (P.relation j) = 0) ∧
            (evaluatedJacobiMatrix P.toPreSubmersivePresentation (x n parameter) (a n)).det ≠ 0) ∧
        (∀ s : Localization.Away (Ideal.Quotient.mk (sequenceGermIdeal x) g),
          ∀ᶠ n in (sequenceUltrafilter : Filter ℕ),
            MvPolynomial.eval₂ (Polynomial.evalRingHom (x n parameter)) (a n) (P.σ s) =
              germRepresentative (φ s) n) := by
  let : Fintype σ := Fintype.ofFinite σ
  let J := sequenceGermIdeal x
  let : J.IsPrime := sequenceGermIdeal_isPrime x
  have hJmem : ∀ Q : MvPolynomial σ ℝ,
      Q ∈ J ↔ ∀ᶠ n in (sequenceUltrafilter : Filter ℕ), MvPolynomial.eval (x n) Q = 0 :=
    zz0d x
  obtain ⟨g, hg, hgeventually, hstandard⟩ := zz2i
    x J parameter (zz3n x parameter hanti) hJmem
  refine ⟨g, hg, hgeventually, ?_⟩
  let : Algebra (Polynomial ℝ) (MvPolynomial σ ℝ ⧸ J) := parameterPolynomialAlgebra J parameter
  let : Algebra (Polynomial ℝ) GermField := parameterGermAlgebra x parameter
  let S := Localization.Away (Ideal.Quotient.mk J g)
  let φ : S →ₐ[Polynomial ℝ] GermField := localizedGermParameterAlgHom x J parameter g hg hJmem
  have hstandard' : Algebra.IsStandardSmooth (Polynomial ℝ) S := hstandard
  obtain ⟨ι, κ, hκ, hι, ⟨P⟩⟩ := hstandard'.out
  let : Finite κ := hκ
  let : Finite ι := hι
  let : Fintype κ := Fintype.ofFinite κ
  let : Fintype ι := Fintype.ofFinite ι
  let Pfin : Algebra.SubmersivePresentation (Polynomial ℝ) S (Fin (Fintype.card ι))
      (Fin (Fintype.card κ)) := P.reindex (Fintype.equivFin ι).symm (Fintype.equivFin κ).symm
  obtain ⟨a, hregular, hsection⟩ := zz24
    φ Pfin (fun n => x n parameter) (zz11 x parameter)
  exact ⟨Fintype.card ι, Fintype.card κ, Pfin, a, hregular, hsection⟩
end CurveSelection.RelativeChartSequence
end Math
end
end

-- UniformEquilibrium: MathUE/CurveSelection/LocalizedCoordinates.lean
section
noncomputable section
open Filter
namespace Math
namespace CurveSelection.LocalizedCoordinates
open CurveSelection.FunctionField
open CurveSelection.GermChart
open CurveSelection.Internal.GermComponent
open CurveSelection.RelativePresentation
def localizedCoordinate {σ : Type*} (J : Ideal (MvPolynomial σ ℝ)) (g : MvPolynomial σ ℝ) (i : σ) :
    Localization.Away (Ideal.Quotient.mk J g) :=
  algebraMap
    (MvPolynomial σ ℝ ⧸ J)
    (Localization.Away (Ideal.Quotient.mk J g))
    (Ideal.Quotient.mk J (MvPolynomial.X i))
theorem zz3a {σ : Type*} (x : ℕ → (σ → ℝ))
    (J : Ideal (MvPolynomial σ ℝ)) (parameter : σ) (g : MvPolynomial σ ℝ) (hg : g ∉ J)
    (hJmem : ∀ Q : MvPolynomial σ ℝ,
      Q ∈ J ↔ ∀ᶠ n in (sequenceUltrafilter : Filter ℕ), MvPolynomial.eval (x n) Q = 0)
    (i : σ) :
    letI : Algebra (Polynomial ℝ) (MvPolynomial σ ℝ ⧸ J) := parameterPolynomialAlgebra J parameter
    letI : Algebra (Polynomial ℝ) GermField := parameterGermAlgebra x parameter
    localizedGermParameterAlgHom x J parameter g hg hJmem (localizedCoordinate J g i) =
      ((fun n => x n i) : GermField) := by
  let : Algebra (Polynomial ℝ) (MvPolynomial σ ℝ ⧸ J) := parameterPolynomialAlgebra J parameter
  let : Algebra (Polynomial ℝ) GermField := parameterGermAlgebra x parameter
  rw [localizedCoordinate, localizedGermParameterAlgHom, IsLocalization.liftAlgHom_apply,
    IsLocalization.lift_eq]
  show quotientGermAlgHom x J hJmem (Ideal.Quotient.mk J (MvPolynomial.X i)) = _
  show sequenceGermEval x (MvPolynomial.X i) = _
  simp [sequenceGermEval]
theorem eventually_presentationSectionMap_eq {σ ι κ : Type*} [Finite σ] (x : ℕ → (σ → ℝ))
    (J : Ideal (MvPolynomial σ ℝ)) (parameter : σ) (g : MvPolynomial σ ℝ)
    [Algebra (Polynomial ℝ) (MvPolynomial σ ℝ ⧸ J)] (hg : g ∉ J)
    (hJmem : ∀ Q : MvPolynomial σ ℝ,
      Q ∈ J ↔ ∀ᶠ n in (sequenceUltrafilter : Filter ℕ), MvPolynomial.eval (x n) Q = 0)
    (P : Algebra.Presentation (Polynomial ℝ) (Localization.Away (Ideal.Quotient.mk J g)) ι κ)
    (a : ℕ → (ι → ℝ))
    (hsection : ∀ s : Localization.Away (Ideal.Quotient.mk J g),
      ∀ᶠ n in (sequenceUltrafilter : Filter ℕ),
        MvPolynomial.eval₂ (Polynomial.evalRingHom (x n parameter)) (a n) (P.σ s) =
          germRepresentative (localizedGermParameterAlgHom x J parameter g hg hJmem s) n) :
    ∀ᶠ n in (sequenceUltrafilter : Filter ℕ),
      presentationSectionMap P (x n parameter) (localizedCoordinate J g) (a n) = x n := by
  let : Fintype σ := Fintype.ofFinite σ
  have h (i : σ) : ∀ᶠ n in (sequenceUltrafilter : Filter ℕ),
      presentationSectionMap P (x n parameter) (localizedCoordinate J g) (a n) i = x n i := by
    filter_upwards [hsection (localizedCoordinate J g i), Filter.Germ.coe_eq.mp
      ((zz0q _).trans
        (zz3a x J parameter g hg hJmem i))]
      with n hn hni
    rw [presentationSectionMap, zz00]
    exact hn.trans hni
  filter_upwards [Filter.eventually_all.mpr h] with n hn
  exact funext hn
end CurveSelection.LocalizedCoordinates
end Math
end
end

-- UniformEquilibrium: MathUE/CurveSelection/OptionRelativeCoordinates.lean
section
noncomputable section
open Filter
namespace Math
namespace CurveSelection.OptionRelativeCoordinates
open CurveSelection.FunctionField
open CurveSelection.GermChart
open CurveSelection.Internal.GermComponent
open CurveSelection.LocalizedCoordinates
open CurveSelection.RelativePresentation
open MvPolynomial
open scoped Polynomial
def optionLocalizedCoordinate {ν : Type*} (J : Ideal (MvPolynomial (Option ν) ℝ))
    (g : MvPolynomial (Option ν) ℝ) (v : ν) : Localization.Away (Ideal.Quotient.mk J g) :=
  localizedCoordinate J g (some v)
set_option synthInstance.maxHeartbeats 200000 in
theorem eval₂_optionEquivRight_optionLocalizedCoordinate {ν : Type*}
    (J : Ideal (MvPolynomial (Option ν) ℝ)) (g : MvPolynomial (Option ν) ℝ)
    (Q : MvPolynomial (Option ν) ℝ) :
    letI : Algebra ℝ[X] (MvPolynomial (Option ν) ℝ ⧸ J) := parameterPolynomialAlgebra J none
    eval₂ (algebraMap ℝ[X] (Localization.Away (Ideal.Quotient.mk J g)))
        (optionLocalizedCoordinate J g) (optionEquivRight ℝ ν Q) =
      algebraMap (MvPolynomial (Option ν) ℝ ⧸ J) (Localization.Away (Ideal.Quotient.mk J g))
        (Ideal.Quotient.mk J Q) := by
  let : Algebra ℝ[X] (MvPolynomial (Option ν) ℝ ⧸ J) := parameterPolynomialAlgebra J none
  induction Q using MvPolynomial.induction_on with
  | C r =>
    rw [optionEquivRight_C, eval₂_C]
    change algebraMap (MvPolynomial (Option ν) ℝ ⧸ J) (Localization.Away (Ideal.Quotient.mk J g))
      (parameterPolynomialHom J none (Polynomial.C r)) = _
    congr 1
    simp [parameterPolynomialHom]
  | add P Q hP hQ => simp only [map_add, eval₂_add, hP, hQ]
  | mul_X P i hP =>
    simp only [map_mul, eval₂_mul, hP]
    refine congrArg (algebraMap (MvPolynomial (Option ν) ℝ ⧸ J)
      (Localization.Away (Ideal.Quotient.mk J g)) (Ideal.Quotient.mk J P) * ·) ?_
    cases i with
    | none =>
      rw [optionEquivRight_X_none, eval₂_C]
      change algebraMap (MvPolynomial (Option ν) ℝ ⧸ J)
        (Localization.Away (Ideal.Quotient.mk J g)) (parameterPolynomialHom J none Polynomial.X) = _
      congr 1
      simp [parameterPolynomialHom]
    | some v => rw [optionEquivRight_X_some, eval₂_X]; rfl
theorem eval₂_optionEquivRight_optionLocalizedCoordinate_eq_zero {ν : Type*}
    (J : Ideal (MvPolynomial (Option ν) ℝ)) (g : MvPolynomial (Option ν) ℝ)
    {Q : MvPolynomial (Option ν) ℝ} (hQ : Q ∈ J) :
    letI : Algebra ℝ[X] (MvPolynomial (Option ν) ℝ ⧸ J) := parameterPolynomialAlgebra J none
    eval₂ (algebraMap ℝ[X] (Localization.Away (Ideal.Quotient.mk J g)))
      (optionLocalizedCoordinate J g) (optionEquivRight ℝ ν Q) = 0 := by
  let : Algebra ℝ[X] (MvPolynomial (Option ν) ℝ ⧸ J) := parameterPolynomialAlgebra J none
  rw [eval₂_optionEquivRight_optionLocalizedCoordinate J g Q,
    Ideal.Quotient.eq_zero_iff_mem.mpr hQ, map_zero]
theorem eventually_optionPresentationSectionMap_eq {ν ι κ : Type*} [Finite ν]
    (x : ℕ → (Option ν → ℝ)) (J : Ideal (MvPolynomial (Option ν) ℝ)) (g : MvPolynomial (Option ν) ℝ)
    [Algebra ℝ[X] (MvPolynomial (Option ν) ℝ ⧸ J)] (hg : g ∉ J)
    (hJmem : ∀ Q : MvPolynomial (Option ν) ℝ,
      Q ∈ J ↔ ∀ᶠ n in (sequenceUltrafilter : Filter ℕ), eval (x n) Q = 0)
    (P : Algebra.Presentation ℝ[X] (Localization.Away (Ideal.Quotient.mk J g)) ι κ)
    (a : ℕ → (ι → ℝ))
    (hsection : ∀ s : Localization.Away (Ideal.Quotient.mk J g),
      ∀ᶠ n in (sequenceUltrafilter : Filter ℕ),
        eval₂ (Polynomial.evalRingHom (x n none)) (a n) (P.σ s) =
          germRepresentative (localizedGermParameterAlgHom x J none g hg hJmem s) n) :
    ∀ᶠ n in (sequenceUltrafilter : Filter ℕ),
      presentationSectionMap P (x n none) (optionLocalizedCoordinate J g) (a n) =
        fun v => x n (some v) := by
  filter_upwards [eventually_presentationSectionMap_eq x J none g hg hJmem P a hsection] with n hn
  exact funext fun v => congrFun hn (some v)
theorem zz25 {ν ι κ : Type*} [Finite ν]
    (x : ℕ → (Option ν → ℝ)) (g : MvPolynomial (Option ν) ℝ) (hg : g ∉ sequenceGermIdeal x) :
    let J := sequenceGermIdeal x
    letI : Algebra ℝ[X] (MvPolynomial (Option ν) ℝ ⧸ J) := parameterPolynomialAlgebra J none
    letI : Algebra ℝ[X] GermField := parameterGermAlgebra x none
    ∀ (P : Algebra.Presentation ℝ[X] (Localization.Away (Ideal.Quotient.mk J g)) ι κ)
      (a : ℕ → (ι → ℝ)),
      (∀ s : Localization.Away (Ideal.Quotient.mk J g),
        ∀ᶠ n in (sequenceUltrafilter : Filter ℕ),
          eval₂ (Polynomial.evalRingHom (x n none)) (a n) (P.σ s) = germRepresentative
            (localizedGermParameterAlgHom x J none g hg (zz0d x) s) n) →
      ∀ᶠ n in (sequenceUltrafilter : Filter ℕ),
        presentationSectionMap P (x n none) (optionLocalizedCoordinate J g) (a n) =
          fun v => x n (some v) := by
  dsimp only
  let : Algebra ℝ[X] (MvPolynomial (Option ν) ℝ ⧸ sequenceGermIdeal x) :=
    parameterPolynomialAlgebra (sequenceGermIdeal x) none
  let : Algebra ℝ[X] GermField := parameterGermAlgebra x none
  exact eventually_optionPresentationSectionMap_eq x (sequenceGermIdeal x) g hg
    (zz0d x)
end CurveSelection.OptionRelativeCoordinates
end Math
end
end

-- UniformEquilibrium: MathUE/CurveSelection/OptionRelativeGerm.lean
section
noncomputable section
open Filter
namespace Math
namespace CurveSelection.OptionRelativeGerm
open CurveSelection.FunctionField CurveSelection.GermChart CurveSelection.Internal.GermComponent
open CurveSelection.OptionRelativeCoordinates CurveSelection.RelativePresentation
theorem eval₂_optionEquivRight {ν : Type*} (Q : MvPolynomial (Option ν) ℝ) (t : ℝ) (y : ν → ℝ) :
    MvPolynomial.eval₂ (Polynomial.evalRingHom t) y (MvPolynomial.optionEquivRight ℝ ν Q) =
      MvPolynomial.eval (fun o => o.elim t y) Q := by
  have h := eval_flattenParameterPolynomial (MvPolynomial.optionEquivRight ℝ ν Q) t y
  rw [show flattenParameterPolynomial (MvPolynomial.optionEquivRight ℝ ν Q) = Q from
    (MvPolynomial.optionEquivRight ℝ ν).symm_apply_apply Q] at h
  exact h.symm
theorem localizedGermParameterAlgHom_eval₂_optionEquivRight {ν : Type*} (x : ℕ → (Option ν → ℝ))
    (J : Ideal (MvPolynomial (Option ν) ℝ)) (g : MvPolynomial (Option ν) ℝ) (hg : g ∉ J)
    (hJmem : ∀ Q : MvPolynomial (Option ν) ℝ,
      Q ∈ J ↔ ∀ᶠ n in (sequenceUltrafilter : Filter ℕ), MvPolynomial.eval (x n) Q = 0)
    (Q : MvPolynomial (Option ν) ℝ) :
    letI : Algebra (Polynomial ℝ) (MvPolynomial (Option ν) ℝ ⧸ J) :=
      parameterPolynomialAlgebra J none
    letI : Algebra (Polynomial ℝ) GermField := parameterGermAlgebra x none
    localizedGermParameterAlgHom x J none g hg hJmem
        (MvPolynomial.eval₂ (algebraMap (Polynomial ℝ) (Localization.Away (Ideal.Quotient.mk J g)))
          (optionLocalizedCoordinate J g) (MvPolynomial.optionEquivRight ℝ ν Q)) =
      ((fun n => MvPolynomial.eval (x n) Q) : GermField) := by
  let : Algebra (Polynomial ℝ) (MvPolynomial (Option ν) ℝ ⧸ J) := parameterPolynomialAlgebra J none
  let : Algebra (Polynomial ℝ) GermField := parameterGermAlgebra x none
  rw [eval₂_optionEquivRight_optionLocalizedCoordinate J g Q]
  change localizedGermParameterAlgHom x J none g hg hJmem (algebraMap
    (MvPolynomial (Option ν) ℝ ⧸ J) (Localization.Away (Ideal.Quotient.mk J g))
      (Ideal.Quotient.mk J Q)) = ((fun n => MvPolynomial.eval (x n) Q) : GermField)
  rw [localizedGermParameterAlgHom, IsLocalization.liftAlgHom_apply, IsLocalization.lift_eq]
  change quotientGermAlgHom x J hJmem (Ideal.Quotient.mk J Q) =
    ((fun n => MvPolynomial.eval (x n) Q) : GermField)
  change sequenceGermEval x Q = ((fun n => MvPolynomial.eval (x n) Q) : GermField)
  exact zz1m x Q
end CurveSelection.OptionRelativeGerm
end Math
end
end

-- UniformEquilibrium: MathUE/CurveSelection/RelativeLexInduction.lean
section
noncomputable section
open Filter Set Polynomial
namespace Math
namespace CurveSelection.RelativeLexInduction
open CurveSelection.GermChart
open CurveSelection.Internal.GermComponent
open CurveSelection.Internal.LexIsolation
open CurveSelection.RelativeLexAlgebraicity
open CurveSelection.RelativePresentation
open CurveSelection.RelativePresentationGerm
theorem all_isAlgebraic_of_lex_and_separable_step {S ι κ σ : Type*} {d : ℕ} [CommRing S]
    [Algebra ℝ[X] S] {germAlgebra : Algebra ℝ[X] GermField} [Finite ι] [Finite κ]
    (source : ℕ → (σ → ℝ)) (parameter : σ)
    (hinjective : Function.Injective (fun n => source n parameter))
    (φ : letI := germAlgebra; S →ₐ[ℝ[X]] GermField) (P : Algebra.SubmersivePresentation ℝ[X] S ι κ)
    (hbase : ∀ p : ℝ[X], (@algebraMap ℝ[X] GermField _ _ germAlgebra) p =
      ((fun n => p.eval (source n parameter)) : GermField))
    (objective : Fin d → S)
    (hlex : ∀ j : Fin d, ∀ᶠ n in (sequenceUltrafilter : Filter ℕ),
      IsLocalExtrOn (presentationObjective P.toPreSubmersivePresentation.toPresentation
        (source n parameter) (objective j))
        (presentationFiber P.toPreSubmersivePresentation.toPresentation (source n parameter)
          (relativePresentationSequence φ P.toPreSubmersivePresentation.toPresentation n) ∩
          previousObjectiveLevelSet (fun l z => presentationObjective
            P.toPreSubmersivePresentation.toPresentation (source n parameter) (objective l) z)
            (relativePresentationSequence φ P.toPreSubmersivePresentation.toPresentation n) j)
        (relativePresentationSequence φ P.toPreSubmersivePresentation.toPresentation n))
    (separableStep :
      let K := FractionRing ℝ[X]
      letI : Algebra K GermField := parameterFractionRingGermAlgebra source parameter hinjective
      ∀ s : S, IsAlgebraic K (φ s) → ∃ Q : ℝ[X][X], Q ≠ 0 ∧ aeval s Q = 0 ∧
        ∀ᶠ n in (sequenceUltrafilter : Filter ℕ), bivEval Q.derivative (source n parameter)
          (presentationObjective P.toPreSubmersivePresentation.toPresentation (source n parameter) s
            (relativePresentationSequence φ P.toPreSubmersivePresentation.toPresentation n)) ≠ 0) :
    let K := FractionRing ℝ[X]
    letI : Algebra K GermField := parameterFractionRingGermAlgebra source parameter hinjective
    ∀ j : Fin d, IsAlgebraic K (φ (objective j)) := by
  let _ := germAlgebra
  classical
  let : Fintype ι := Fintype.ofFinite ι
  let : Fintype κ := Fintype.ofFinite κ
  dsimp only at separableStep ⊢
  let K := FractionRing ℝ[X]
  let : Algebra K GermField := parameterFractionRingGermAlgebra source parameter hinjective
  let P₁ := P.toPreSubmersivePresentation.toPresentation
  let a := relativePresentationSequence φ P₁
  have hrel : ∀ᶠ n in (sequenceUltrafilter : Filter ℕ), ∀ i : κ,
      MvPolynomial.eval₂ (evalRingHom (source n parameter)) (a n) (P.relation i) = 0 :=
    eventually_all.2 fun i =>
      eventually_eval₂_relativeRelation φ P₁ (fun n => source n parameter) hbase i
  have h0 : ∀ q : Fin 1, {l : Fin 1 // l < q} → False := fun q l => by
    obtain rfl := Subsingleton.elim q 0
    exact Nat.not_lt_zero _ l.2
  have step (j : Fin d) (hprior : ∀ l : Fin d, l < j → IsAlgebraic K (φ (objective l))) :
      IsAlgebraic K (φ (objective j)) := by
    choose relation _hne hS hD using fun l : {l : Fin d // l < j} =>
      separableStep (objective l.1) (hprior l.1 l.2)
    obtain ⟨-, -, h⟩ := zz16 source
      parameter hinjective φ P hbase (fun _ : Fin 1 => objective j) (fun _ _ => 0)
      (fun q l => (h0 q l).elim) (fun q l => (h0 q l).elim) fun q => by
        obtain rfl := Subsingleton.elim q 0
        filter_upwards [hrel, eventually_all.2 hD, hlex j] with n h1 h2 h3
        simpa [previousObjectiveLevelSet] using zz12
          (fun l : Fin d => if hl : l < j then relation ⟨l, hl⟩ else 0)
          (fun _ => source n parameter)
          (fun l z => presentationObjective P₁ (source n parameter) (objective l) z)
          (presentationFiber P₁ (source n parameter) (a n)) (a n) j
          (fun l => (MvPolynomial.continuous_eval (specializeParameterPolynomial
            (source n parameter) (P.σ (objective l)))).continuousAt) (fun _ _ => rfl)
          (fun l z hz => by
            by_cases hl : l < j
            · simpa [hl] using zz0v P₁
                (source n parameter) (a n) z h1 hz (objective l) (relation ⟨l, hl⟩) (hS ⟨l, hl⟩)
            · simp [hl, bivEval])
          (fun l => by simpa [l.2] using h2 l) h3
    simpa using h 0
  have claim : ∀ n (hn : n < d), IsAlgebraic K (φ (objective ⟨n, hn⟩)) := fun n =>
    Nat.strong_induction_on n fun n ih hn => step ⟨n, hn⟩ fun l hl => by
      simpa using ih l.val hl l.isLt
  exact fun j => by simpa using claim j.val j.isLt
end CurveSelection.RelativeLexInduction
end Math
end
end

-- UniformEquilibrium: MathUE/CurveSelection/RelativeFiberPullback.lean
section
noncomputable section
open Set
namespace Math
namespace CurveSelection.RelativeFiberPullback
open CurveSelection.RelativePresentation
theorem eval₂_presentationSectionMap_eq_rep {S ι κ ν : Type*} [CommRing S]
    [Algebra (Polynomial ℝ) S] (P : Algebra.Presentation (Polynomial ℝ) S ι κ) (t : ℝ)
    (coordinate : ν → S) (z : ι → ℝ)
    (hrelation : ∀ j : κ, MvPolynomial.eval₂ (Polynomial.evalRingHom t) z (P.relation j) = 0)
    (Q : MvPolynomial ν (Polynomial ℝ)) (s : S)
    (hQ : MvPolynomial.eval₂ (algebraMap (Polynomial ℝ) S) coordinate Q = s) :
    MvPolynomial.eval₂ (Polynomial.evalRingHom t) (presentationSectionMap P t coordinate z) Q =
      MvPolynomial.eval₂ (Polynomial.evalRingHom t) z (P.σ s) := by
  let ψ : S →+* ℝ := presentationPointRingHom P (Polynomial.evalRingHom t) z hrelation
  have hψbase : ψ.comp (algebraMap (Polynomial ℝ) S) = Polynomial.evalRingHom t :=
    DFunLike.ext _ _ fun p =>
      zz2p P (Polynomial.evalRingHom t) z hrelation p
  have hψcoordinate : ∀ k : ν, ψ (coordinate k) = presentationSectionMap P t coordinate z k := by
    intro k
    rw [zz0j]
    exact (zz00 (P.σ (coordinate k)) t z).symm
  calc
    MvPolynomial.eval₂ (Polynomial.evalRingHom t) (presentationSectionMap P t coordinate z) Q =
        ψ (MvPolynomial.eval₂ (algebraMap (Polynomial ℝ) S) coordinate Q) := by
      rw [MvPolynomial.hom_eval₂]
      simp only [hψbase, hψcoordinate]
    _ = ψ s := by rw [hQ]
    _ = MvPolynomial.eval₂ (Polynomial.evalRingHom t) z (P.σ s) :=
      zz0j P (Polynomial.evalRingHom t) z hrelation s
theorem zz4d {S ι κ ν E : Type*} [CommRing S]
    [Algebra (Polynomial ℝ) S] (P : Algebra.Presentation (Polynomial ℝ) S ι κ) (t : ℝ)
    (coordinate : ν → S) (equation : E → MvPolynomial ν (Polynomial ℝ))
    (hzero : ∀ e : E, MvPolynomial.eval₂ (algebraMap (Polynomial ℝ) S) coordinate (equation e) = 0)
    {z : ι → ℝ}
    (hrelation : ∀ j : κ, MvPolynomial.eval₂ (Polynomial.evalRingHom t) z (P.relation j) = 0) :
    ∀ e : E, MvPolynomial.eval₂ (Polynomial.evalRingHom t)
      (presentationSectionMap P t coordinate z) (equation e) = 0 := by
  intro e
  rw [eval₂_presentationSectionMap_eq_rep P t coordinate z hrelation (equation e) 0 (hzero e),
    ← zz0j P (Polynomial.evalRingHom t) z hrelation (0 : S)]
  exact map_zero _
end CurveSelection.RelativeFiberPullback
end Math
end
end

-- UniformEquilibrium: MathUE/CurveSelection/RelativeLexPullback.lean
section
noncomputable section
open Filter Set
namespace Math
namespace CurveSelection.RelativeLexPullback
open CurveSelection.Internal.LexIsolation
open CurveSelection.RelativeFiberPullback
open CurveSelection.RelativePresentation
theorem zz33 {S ι κ ν E : Type*} {d : ℕ} [CommRing S]
    [Algebra (Polynomial ℝ) S] [Finite ι] (P : Algebra.Presentation (Polynomial ℝ) S ι κ) (t : ℝ)
    (coordinate : ν → S) (equation : E → MvPolynomial ν (Polynomial ℝ))
    (hzero : ∀ e : E, MvPolynomial.eval₂ (algebraMap (Polynomial ℝ) S) coordinate (equation e) = 0)
    (objective : Fin d → MvPolynomial ν (Polynomial ℝ)) (objectiveValue : Fin d → S)
    (hobjective : ∀ j, MvPolynomial.eval₂ (algebraMap (Polynomial ℝ) S) coordinate (objective j) =
      objectiveValue j) (x : ι → ℝ) (y : ν → ℝ)
    (hrelation : ∀ j : κ, MvPolynomial.eval₂ (Polynomial.evalRingHom t) x (P.relation j) = 0)
    (hsection : presentationSectionMap P t coordinate x = y) (j : Fin d)
    (hlocal : IsLocalExtrOn
      (fun w : ν → ℝ => MvPolynomial.eval₂ (Polynomial.evalRingHom t) w (objective j))
      ({w | ∀ e : E, MvPolynomial.eval₂ (Polynomial.evalRingHom t) w (equation e) = 0} ∩
        previousObjectiveLevelSet
          (fun l w => MvPolynomial.eval₂ (Polynomial.evalRingHom t) w (objective l)) y j) y) :
    IsLocalExtrOn (fun z : ι → ℝ =>
        MvPolynomial.eval z (specializeParameterPolynomial t (P.σ (objectiveValue j))))
      ({z | ∀ k : κ, MvPolynomial.eval z (specializeParameterPolynomial t (P.relation k)) =
          MvPolynomial.eval x (specializeParameterPolynomial t (P.relation k))} ∩
        previousObjectiveLevelSet (fun l z => MvPolynomial.eval z
          (specializeParameterPolynomial t (P.σ (objectiveValue l)))) x j) x := by
  let : Fintype ι := Fintype.ofFinite ι
  let Fb : Set (ι → ℝ) := {z | ∀ k : κ, MvPolynomial.eval z (specializeParameterPolynomial t
    (P.relation k)) = MvPolynomial.eval x (specializeParameterPolynomial t (P.relation k))}
  let Lp : Set (ι → ℝ) := previousObjectiveLevelSet (fun l z =>
    MvPolynomial.eval z (specializeParameterPolynomial t (P.σ (objectiveValue l)))) x j
  let Z : Set (ν → ℝ) :=
    {w | ∀ e : E, MvPolynomial.eval₂ (Polynomial.evalRingHom t) w (equation e) = 0}
  let Ls : Set (ν → ℝ) := previousObjectiveLevelSet
    (fun l w => MvPolynomial.eval₂ (Polynomial.evalRingHom t) w (objective l)) y j
  have hxmem : x ∈ Fb ∩ Lp := ⟨fun _ => rfl, fun _ => rfl⟩
  have hrel : ∀ z ∈ Fb, ∀ k : κ,
      MvPolynomial.eval₂ (Polynomial.evalRingHom t) z (P.relation k) = 0 := by
    intro z hz k
    rw [← zz00]
    exact (hz k).trans (by rw [zz00]; exact hrelation k)
  have hobj : ∀ z ∈ Fb, ∀ l, MvPolynomial.eval₂ (Polynomial.evalRingHom t)
      (presentationSectionMap P t coordinate z) (objective l) =
        MvPolynomial.eval z (specializeParameterPolynomial t (P.σ (objectiveValue l))) := by
    intro z hz l
    simpa only [zz00] using eval₂_presentationSectionMap_eq_rep
      P t coordinate z (hrel z hz) (objective l) (objectiveValue l) (hobjective l)
  have hmaps : Fb ∩ Lp ⊆ presentationSectionMap P t coordinate ⁻¹' (Z ∩ Ls) := by
    intro z hz
    refine ⟨zz4d P t coordinate equation hzero
      (hrel z hz.1), fun l => ?_⟩
    rw [← hsection]
    change MvPolynomial.eval₂ (Polynomial.evalRingHom t) (presentationSectionMap P t coordinate z)
        (objective l.1) = MvPolynomial.eval₂ (Polynomial.evalRingHom t)
        (presentationSectionMap P t coordinate x) (objective l.1)
    rw [hobj z hz.1 l.1, hobj x (fun _ => rfl) l.1]
    exact hz.2 l
  have hlocalAt : IsLocalExtrOn
      (fun w : ν → ℝ => MvPolynomial.eval₂ (Polynomial.evalRingHom t) w (objective j))
      (Z ∩ Ls) (presentationSectionMap P t coordinate x) := by
    simpa [Z, Ls, hsection] using hlocal
  change IsLocalExtrOn _ (Fb ∩ Lp) x
  refine (hlocalAt.comp_continuousOn (presentationSectionMap P t coordinate) hmaps
    (continuous_presentationSectionMap P t coordinate).continuousOn hxmem).congr ?_ hxmem
  filter_upwards [self_mem_nhdsWithin] with z hz
  exact hobj z hz.1 j
end CurveSelection.RelativeLexPullback
end Math
end
end

-- UniformEquilibrium: MathUE/WeierstrassCurve.lean
section
noncomputable section
open Filter Polynomial Set Topology
namespace Math
open scoped PowerSeries
variable {K : Type*} [Field K]
def bivPolynomialToPowerSeriesPolynomial (P : K[X][X]) : K⟦X⟧[X] :=
  P.map Polynomial.coeToPowerSeries.ringHom
def bivPolynomialToIteratedPowerSeries (P : K[X][X]) : K⟦X⟧⟦X⟧ :=
  (bivPolynomialToPowerSeriesPolynomial P : PowerSeries (PowerSeries K))
theorem zz28 (P : K[X][X])
    (hP0 : P.map (evalRingHom 0) ≠ 0) :
    PowerSeries.map (IsLocalRing.residue K⟦X⟧) (bivPolynomialToIteratedPowerSeries P) ≠ 0 := by
  refine fun h => hP0 (Polynomial.ext fun n => ?_)
  have hn : IsLocalRing.residue K⟦X⟧
      (PowerSeries.coeff n (bivPolynomialToIteratedPowerSeries P)) = 0 := by
    simpa using congrArg (PowerSeries.coeff n) h
  rw [IsLocalRing.residue_eq_zero_iff, PowerSeries.maximalIdeal_eq_span_X, Ideal.mem_span_singleton,
    PowerSeries.X_dvd_iff] at hn
  simpa [bivPolynomialToIteratedPowerSeries, bivPolynomialToPowerSeriesPolynomial, Polynomial.eval]
    using hn
theorem zz44 (P : K[X][X])
    (hP0 : P.map (evalRingHom 0) ≠ 0) :
    ∃ f h, (bivPolynomialToIteratedPowerSeries P).IsWeierstrassFactorization f h := by
  let : IsAdicComplete (IsLocalRing.maximalIdeal K⟦X⟧) K⟦X⟧ := by
    rw [PowerSeries.maximalIdeal_eq_span_X]
    infer_instance
  exact PowerSeries.exists_isWeierstrassFactorization
    (zz28 P hP0)
theorem map_evalRingHom_zero_primPart_ne_zero [NormalizedGCDMonoid K] (P : K[X][X]) :
    P.primPart.map (evalRingHom 0) ≠ 0 := fun h =>
  not_isUnit_X (P.isPrimitive_primPart X ((C_dvd_iff_dvd_coeff _ _).2 fun i => by
    rw [X_dvd_iff]
    simpa [Polynomial.eval] using congrArg (fun Q => Q.coeff i) h))
theorem zz2a [NormalizedGCDMonoid K]
    (P : K[X][X]) :
    ∃ f h, (bivPolynomialToIteratedPowerSeries P.primPart).IsWeierstrassFactorization f h :=
  zz44 P.primPart (map_evalRingHom_zero_primPart_ne_zero P)
def translateBivPolynomialValue (P : K[X][X]) (L : K) : K[X][X] :=
  P.comp (Polynomial.X + Polynomial.C (Polynomial.C L))
theorem bivEval_translateBivPolynomialValue (P : ℝ[X][X]) (L lam y : ℝ) :
    bivEval (translateBivPolynomialValue P L) lam y = bivEval P lam (y + L) := by
  unfold bivEval translateBivPolynomialValue
  rw [eval₂_comp]
  simp
theorem bivEval_primPart_eq_zero (P : ℝ[X][X]) {lam y : ℝ} (hcontent : P.content.eval lam ≠ 0)
    (hroot : bivEval P lam y = 0) : bivEval P.primPart lam y = 0 := by
  rw [P.eq_C_content_mul_primPart] at hroot
  simp only [bivEval, eval₂_mul, eval₂_C, coe_evalRingHom] at hroot ⊢
  exact (mul_eq_zero.mp hroot).resolve_left hcontent
theorem exists_interval_content_eval_ne_zero (P : ℝ[X][X]) (hP : P ≠ 0) :
    ∃ ρ : ℝ, 0 < ρ ∧ ∀ lam ∈ Set.Ioo (0 : ℝ) ρ, P.content.eval lam ≠ 0 := by
  have hcontent : P.content ≠ 0 := fun h => hP (content_eq_zero_iff.mp h)
  let S : Set ℝ := {lam | P.content.IsRoot lam}
  have hopen : IsOpen ((S \ {0})ᶜ) := (finite_setOfPred_isRoot hcontent).sdiff.isClosed.isOpen_compl
  have hne : {lam : ℝ | P.content.eval lam ≠ 0} ∈ 𝓝[>] (0 : ℝ) :=
    Filter.mem_of_superset (Filter.inter_mem (mem_nhdsWithin_of_mem_nhds
      (hopen.mem_nhds (by simp))) self_mem_nhdsWithin) fun lam ⟨h₁, h₂⟩ h =>
        h₁ ⟨h, by simpa using ne_of_gt h₂⟩
  obtain ⟨ρ, hρ, hsub⟩ := mem_nhdsGT_iff_exists_Ioo_subset.mp hne
  exact ⟨ρ, hρ, fun lam hlam => hsub hlam⟩
end Math
end
end

-- UniformEquilibrium: MathUE/RamifiedWeierstrass.lean
section
noncomputable section
open Polynomial
namespace Math
open scoped PowerSeries
variable {K : Type*} [Field K]
def mapPowerSeriesPolynomial {L : Type*} [Field L] (σ : K →+* L) (f : K⟦X⟧[X]) : L⟦X⟧[X] :=
  f.map (PowerSeries.map σ)
def ramifyPowerSeriesPolynomial (p : ℕ) (hp : p ≠ 0) (f : K⟦X⟧[X]) : K⟦X⟧[X] :=
  f.map (PowerSeries.expand p hp).toRingHom
def ramifyIteratedPowerSeries (p : ℕ) (hp : p ≠ 0) (g : K⟦X⟧⟦X⟧) : K⟦X⟧⟦X⟧ :=
  g.map (PowerSeries.expand p hp).toRingHom
theorem injective_powerSeries_expand (p : ℕ) (hp : p ≠ 0) :
    Function.Injective (PowerSeries.expand p hp : K⟦X⟧ → K⟦X⟧) := fun _ _ h =>
  PowerSeries.ext fun n => by simpa using congrArg (PowerSeries.coeff (p * n)) h
theorem powerSeries_expand_mem_maximalIdeal_iff (p : ℕ) (hp : p ≠ 0) (f : K⟦X⟧) :
    PowerSeries.expand p hp f ∈ IsLocalRing.maximalIdeal K⟦X⟧ ↔
      f ∈ IsLocalRing.maximalIdeal K⟦X⟧ := by
  rw [← PowerSeries.ker_coeff_eq_max_ideal, RingHom.mem_ker, RingHom.mem_ker,
    PowerSeries.constantCoeff_expand]
theorem powerSeries_map_mem_maximalIdeal_iff {L : Type*} [Field L] (σ : K →+* L) (f : K⟦X⟧) :
    PowerSeries.map σ f ∈ IsLocalRing.maximalIdeal L⟦X⟧ ↔ f ∈ IsLocalRing.maximalIdeal K⟦X⟧ := by
  rw [← PowerSeries.ker_coeff_eq_max_ideal, ← PowerSeries.ker_coeff_eq_max_ideal, RingHom.mem_ker,
    RingHom.mem_ker]
  change σ f.constantCoeff = 0 ↔ f.constantCoeff = 0
  exact map_eq_zero_iff σ σ.injective
theorem zz0k {L : Type*} [Field L] (σ : K →+* L)
    {f : K⟦X⟧[X]} (H : f.IsDistinguishedAt (IsLocalRing.maximalIdeal K⟦X⟧)) :
    (mapPowerSeriesPolynomial σ f).IsDistinguishedAt (IsLocalRing.maximalIdeal L⟦X⟧) := by
  refine ⟨⟨?_⟩, H.monic.map _⟩
  intro n hn
  rw [mapPowerSeriesPolynomial, coeff_map, powerSeries_map_mem_maximalIdeal_iff]
  exact H.mem (hn.trans_eq (H.monic.natDegree_map _))
theorem zz0s (p : ℕ) (hp : p ≠ 0) (q : ℕ) (hq : q ≠ 0) (f : K⟦X⟧[X]) :
    ramifyPowerSeriesPolynomial p hp (ramifyPowerSeriesPolynomial q hq f) =
      ramifyPowerSeriesPolynomial (p * q) (p.mul_ne_zero hp hq) f :=
  Polynomial.ext fun n => by
    simp only [ramifyPowerSeriesPolynomial, coeff_map]
    exact (PowerSeries.expand_mul p hp q hq (f.coeff n)).symm
theorem ramifyPowerSeriesPolynomial_mul (p : ℕ) (hp : p ≠ 0) (f g : K⟦X⟧[X]) :
    ramifyPowerSeriesPolynomial p hp (f * g) =
      ramifyPowerSeriesPolynomial p hp f * ramifyPowerSeriesPolynomial p hp g := by
  simp [ramifyPowerSeriesPolynomial]
theorem zz08 {f : K⟦X⟧[X]}
    (H : f.IsDistinguishedAt (IsLocalRing.maximalIdeal K⟦X⟧)) (p : ℕ) (hp : p ≠ 0) :
    (ramifyPowerSeriesPolynomial p hp f).IsDistinguishedAt (IsLocalRing.maximalIdeal K⟦X⟧) := by
  refine ⟨⟨?_⟩, H.monic.map _⟩
  intro n hn
  rw [ramifyPowerSeriesPolynomial, coeff_map]
  exact (powerSeries_expand_mem_maximalIdeal_iff p hp (f.coeff n)).2
    (H.mem (hn.trans_eq (H.monic.natDegree_map _)))
theorem zz0p {g : K⟦X⟧⟦X⟧} {f : K⟦X⟧[X]} {h : K⟦X⟧⟦X⟧}
    (H : g.IsWeierstrassFactorization f h) (p : ℕ) (hp : p ≠ 0) :
    (ramifyIteratedPowerSeries p hp g).IsWeierstrassFactorization
      (ramifyPowerSeriesPolynomial p hp f) (ramifyIteratedPowerSeries p hp h) := by
  refine ⟨zz08 H.isDistinguishedAt p hp,
    H.isUnit.map _, ?_⟩
  simp only [ramifyIteratedPowerSeries, ramifyPowerSeriesPolynomial, H.eq_mul, map_mul,
    Polynomial.polynomial_map_coe]
theorem zz03 {f : K⟦X⟧[X]}
    (H : f.IsDistinguishedAt (IsLocalRing.maximalIdeal K⟦X⟧)) {s : K⟦X⟧} (hs : f.IsRoot s) :
    s.constantCoeff = 0 := by
  have h := H.toIsWeaklyEisensteinAt.pow_natDegree_le_of_root_of_monic_mem hs H.monic _ le_rfl
  rw [← PowerSeries.ker_coeff_eq_max_ideal, RingHom.mem_ker, map_pow] at h
  exact eq_zero_of_pow_eq_zero h
def HasRamifiedPowerSeriesSplitting (f : K⟦X⟧[X]) : Prop :=
  ∃ (p : ℕ) (hp : p ≠ 0), (ramifyPowerSeriesPolynomial p hp f).Splits
def HasRamifiedPowerSeriesSplittingOver {L : Type*} [Field L] (σ : K →+* L) (f : K⟦X⟧[X]) : Prop :=
  HasRamifiedPowerSeriesSplitting (mapPowerSeriesPolynomial σ f)
theorem HasRamifiedPowerSeriesSplitting.of_splits {f : K⟦X⟧[X]} (H : f.Splits) :
    HasRamifiedPowerSeriesSplitting f :=
  ⟨1, one_ne_zero, by simpa [ramifyPowerSeriesPolynomial] using H⟩
theorem HasRamifiedPowerSeriesSplitting.mul {f g : K⟦X⟧[X]} (Hf : HasRamifiedPowerSeriesSplitting f)
    (Hg : HasRamifiedPowerSeriesSplitting g) : HasRamifiedPowerSeriesSplitting (f * g) := by
  obtain ⟨p, hp, hf⟩ := Hf
  obtain ⟨q, hq, hg⟩ := Hg
  refine ⟨p * q, p.mul_ne_zero hp hq, ?_⟩
  have h₁ : (ramifyPowerSeriesPolynomial q hq (ramifyPowerSeriesPolynomial p hp f)).Splits :=
    hf.map (PowerSeries.expand q hq).toRingHom
  have h₂ : (ramifyPowerSeriesPolynomial p hp (ramifyPowerSeriesPolynomial q hq g)).Splits :=
    hg.map (PowerSeries.expand p hp).toRingHom
  rw [zz0s] at h₁ h₂
  rw [ramifyPowerSeriesPolynomial_mul]
  exact (by simpa only [mul_comm q p] using h₁ :
    (ramifyPowerSeriesPolynomial (p * q) (p.mul_ne_zero hp hq) f).Splits).mul h₂
theorem HasRamifiedPowerSeriesSplitting.of_ramify {f : K⟦X⟧[X]} (p : ℕ) (hp : p ≠ 0)
    (H : HasRamifiedPowerSeriesSplitting (ramifyPowerSeriesPolynomial p hp f)) :
    HasRamifiedPowerSeriesSplitting f :=
  let ⟨q, hq, h⟩ := H
  ⟨q * p, q.mul_ne_zero hq hp, by rw [← zz0s]; exact h⟩
def HasRamifiedRootProperty (K : Type*) [Field K] : Prop :=
  ∀ f : Polynomial (PowerSeries K), f.Monic → 0 < f.natDegree →
    ∃ (p : ℕ) (hp : p ≠ 0) (s : PowerSeries K), (ramifyPowerSeriesPolynomial p hp f).IsRoot s
theorem zz1q
    (Hroot : HasRamifiedRootProperty K) (f : K⟦X⟧[X]) (hf : f.Monic) :
    HasRamifiedPowerSeriesSplitting f := by
  generalize hfn : f.natDegree = n
  induction n using Nat.strong_induction_on generalizing f with
  | h n ih =>
    rcases Nat.eq_zero_or_pos n with rfl | hn
    · rw [eq_one_of_monic_natDegree_zero hf hfn]
      exact .of_splits Splits.one
    obtain ⟨p, hp, s, hs⟩ := Hroot f hf (hfn.symm ▸ hn)
    let F := ramifyPowerSeriesPolynomial p hp f
    have hl : (X - C s).Monic := monic_X_sub_C s
    have hF : F.Monic := hf.map _
    have hFn : F.natDegree = n := (hf.natDegree_map _).trans hfn
    have hq : (F /ₘ (X - C s)).Monic := (leadingCoeff_divByMonic_of_monic hl (degree_le_of_dvd
      ⟨_, (mul_divByMonic_eq_iff_isRoot.2 hs).symm⟩ hF.ne_zero)).trans hF
    refine .of_ramify p hp ?_
    rw [← mul_divByMonic_eq_iff_isRoot.2 hs]
    exact (HasRamifiedPowerSeriesSplitting.of_splits (Splits.X_sub_C s)).mul (ih _
      (by rw [natDegree_divByMonic _ hl, hFn, natDegree_X_sub_C]; omega) _ hq rfl)
theorem zz1e {L : Type*} [Field L]
    (σ : K →+* L) (Hroot : HasRamifiedRootProperty L) {f : K⟦X⟧[X]} (hf : f.Monic) :
    HasRamifiedPowerSeriesSplittingOver σ f :=
  zz1q Hroot _ (hf.map _)
end Math
end
end

-- UniformEquilibrium: MathUE/CurveSelection/AlgebraicReduction.lean
section
noncomputable section
open Filter Set SignType Topology
namespace Math
namespace CurveSelection.Internal.AlgebraicReduction
open PolynomialSignCell
theorem exists_strictAnti_parameter_approach {σ : Type*} [Finite σ] {A : Set (σ → ℝ)}
    {parameter : σ} {x₀ : σ → ℝ} (hparameter : x₀ parameter = 0)
    (hclosure : x₀ ∈ closure (A ∩ {x | 0 < x parameter})) :
    ∃ x : ℕ → (σ → ℝ), (∀ n, x n ∈ A) ∧ StrictAnti (fun n => x n parameter) ∧
      (∀ n, 0 < x n parameter) ∧ Tendsto x atTop (𝓝 x₀) ∧
      Tendsto (fun n => x n parameter) atTop (𝓝 0) := by
  let : Fintype σ := Fintype.ofFinite σ
  obtain ⟨z, hzmem, hzlim⟩ := (mem_closure_iff_seq_limit.mp hclosure)
  let a : ℕ → ℝ := fun n => z n parameter
  have hapos : ∀ n, 0 < a n := fun n => (hzmem n).2
  have halim : Tendsto a atTop (𝓝 0) := by
    simpa [a, hparameter] using (tendsto_pi_nhds.mp hzlim) parameter
  have hglb : IsGLB (Set.range a) 0 := IsGLB.range_of_tendsto (fun n => (hapos n).le) halim
  have hzero_notMem : (0 : ℝ) ∉ Set.range a := by
    rintro ⟨n, hn⟩
    exact (hapos n).ne' hn
  obtain ⟨u, huanti, -, hulim, humem⟩ :=
    hglb.exists_seq_strictAnti_tendsto_of_notMem hzero_notMem ⟨a 0, Set.mem_range_self 0⟩
  choose φ hφ using humem
  have hφinj : Function.Injective φ := fun n m hnm =>
    huanti.injective (by rw [← hφ n, ← hφ m, hnm])
  let x : ℕ → (σ → ℝ) := z ∘ φ
  have hxanti : StrictAnti (fun n => x n parameter) := by
    intro n m hnm
    change a (φ m) < a (φ n)
    rw [hφ n, hφ m]
    exact huanti hnm
  exact ⟨x, fun n => (hzmem (φ n)).1, hxanti, fun n => (hzmem (φ n)).2,
    hzlim.comp hφinj.nat_tendsto_atTop, hulim.congr fun n => (hφ n).symm⟩
theorem zz3d {K L : Type*} [Field K] [Field L]
    {J : Type*} [Finite J] (σ : K →+* L) (Hroot : HasRamifiedRootProperty L)
    (f : J → Polynomial (PowerSeries K))
    (Hdist : ∀ j, (f j).IsDistinguishedAt (IsLocalRing.maximalIdeal (PowerSeries K))) :
    ∃ (q : ℕ) (hq : q ≠ 0), ∀ j,
      (ramifyPowerSeriesPolynomial q hq (mapPowerSeriesPolynomial σ (f j))).Splits ∧
      ∀ s, (ramifyPowerSeriesPolynomial q hq (mapPowerSeriesPolynomial σ (f j))).IsRoot s →
        s.constantCoeff = 0 := by
  classical
  let : Fintype J := Fintype.ofFinite J
  choose p hp hsplit using fun j =>
    zz1e σ Hroot (Hdist j).monic
  let q : ℕ := ∏ j, p j
  have hq : q ≠ 0 := Finset.prod_ne_zero_iff.mpr fun j _ => hp j
  refine ⟨q, hq, fun j => ⟨?_, fun s hs => ?_⟩⟩
  · have hp_dvd : p j ∣ q := Finset.dvd_prod_of_mem (fun k => p k) (Finset.mem_univ j)
    obtain ⟨r, hr⟩ := hp_dvd
    have hr_ne : r ≠ 0 := fun hr0 => hq (by rw [hr, hr0, mul_zero])
    have hsplit' : (ramifyPowerSeriesPolynomial r hr_ne (ramifyPowerSeriesPolynomial (p j) (hp j)
        (mapPowerSeriesPolynomial σ (f j)))).Splits :=
      (hsplit j).map (PowerSeries.expand r hr_ne).toRingHom
    rw [zz0s] at hsplit'
    simpa [hr, mul_comm] using hsplit'
  · exact zz03
      (zz08
        (zz0k σ (Hdist j)) q hq) hs
end CurveSelection.Internal.AlgebraicReduction
end Math
end
end

-- UniformEquilibrium: MathUE/CurveSelection/AnalyticSign.lean
section
noncomputable section
open Filter Set Topology
open Math.PolynomialSignCell
namespace Math
namespace CurveSelection.Internal.AnalyticSign
variable {ι σ : Type*}
theorem zz2o [Finite ι] (P : ι → MvPolynomial σ ℝ)
    (τ : SignPattern ι) (γ : ℝ → Assignment σ) (hγ : ∀ v, AnalyticAt ℝ (fun t => γ t v) 0)
    (hfrequent : ∃ᶠ t in nhdsWithin (0 : ℝ) (Ioi 0), γ t ∈ signCell P τ) :
    ∀ᶠ t in nhdsWithin (0 : ℝ) (Ioi 0), γ t ∈ signCell P τ := by
  have hi (i : ι) : ∀ᶠ t in nhdsWithin (0 : ℝ) (Ioi 0),
      SignType.sign (MvPolynomial.eval (γ t) (P i)) = τ i := by
    have hf : AnalyticAt ℝ (fun t => MvPolynomial.eval (γ t) (P i)) 0 := by
      simpa [MvPolynomial.aeval_def] using AnalyticAt.aeval_mvPolynomial hγ (P i)
    obtain ⟨c, hc⟩ : ∃ c : SignType, ∀ᶠ t in nhdsWithin (0 : ℝ) (Ioi 0),
        SignType.sign (MvPolynomial.eval (γ t) (P i)) = c := by
      rcases analyticAt_eventually_eq_or_lt_or_gt hf (analyticAt_const (v := (0 : ℝ))) with
        h | h | h
      exacts [⟨0, h.mono fun _ => sign_eq_zero_iff.2⟩, ⟨-1, h.mono fun _ => sign_eq_neg_one_iff.2⟩,
        ⟨1, h.mono fun _ => sign_eq_one_iff.2⟩]
    obtain ⟨t, h1, h2⟩ := (hfrequent.and_eventually hc).exists
    exact hc.mono fun _ hs => hs.trans ((congrFun h1 i).symm.trans h2).symm
  filter_upwards [Filter.eventually_all.mpr hi] with t ht
  exact funext ht
theorem zz3s [Finite ι] [Fintype σ]
    (P : ι → MvPolynomial σ ℝ) (τ : SignPattern ι) (coordinate : Assignment σ →L[ℝ] ℝ)
    (x₀ : Assignment σ) (q : ℕ) (γ : ℝ → Assignment σ) (hq : 0 < q) (hγ : AnalyticAt ℝ γ 0)
    (hγ0 : γ 0 = x₀) (hfrequent : ∃ᶠ t in nhdsWithin (0 : ℝ) (Ioi 0), γ t ∈ signCell P τ)
    (hpower : ∀ᶠ t in nhdsWithin (0 : ℝ) (Ioi 0), coordinate (γ t) = t ^ q) :
    HasAnalyticPowerCurveAt (signCell P τ) coordinate x₀ := by
  obtain ⟨eta, heta, h⟩ := mem_nhdsGT_iff_exists_Ioo_subset.mp
    ((zz2o P τ γ (analyticAt_pi_iff.1 hγ)
      hfrequent).and hpower)
  exact ⟨q, γ, eta, hq, heta, hγ, hγ0, fun t ht => h ht⟩
theorem zz1r {κ : σ → Type*} [Finite ι]
    [Fintype σ] [∀ v, Finite (κ v)] (P : ι → MvPolynomial σ ℝ) (τ : SignPattern ι)
    (coordinate : Assignment σ →L[ℝ] ℝ) (x₀ : Assignment σ) (q : ℕ) (hq : 0 < q)
    (branch : ∀ v, κ v → ℂ → ℂ) (hbranch_analytic : ∀ v k, AnalyticAt ℂ (branch v k) 0)
    (hbranch_zero : ∀ v k, (branch v k 0).re = x₀ v)
    (hbranch_coordinate : ∀ (k : ∀ v, κ v) (t : ℝ),
      coordinate (fun v => (branch v (k v) t).re) = t ^ q)
    (x : ℕ → Assignment σ) (t : ℕ → ℝ) (hx : ∀ n, x n ∈ signCell P τ)
    (ht : Tendsto t atTop (nhdsWithin (0 : ℝ) (Ioi 0)))
    (hcovered : ∀ n v, ∃ k, (branch v k (t n)).re = x n v) :
    HasAnalyticPowerCurveAt (signCell P τ) coordinate x₀ := by
  classical
  let : Fintype ι := Fintype.ofFinite ι
  let (v : σ) : Fintype (κ v) := Fintype.ofFinite (κ v)
  choose selected hselected using hcovered
  obtain ⟨k, hk⟩ := Filter.frequently_exists.1 (Frequently.of_forall fun n =>
    ⟨fun v => selected n v, rfl⟩ : ∃ᶠ n in atTop, ∃ k : ∀ v, κ v, (fun v => selected n v) = k)
  let γ : ℝ → Assignment σ := fun u v => (branch v (k v) u).re
  have hmatch : ∃ᶠ n in atTop, γ (t n) = x n := hk.mono fun n hn => funext fun v => by
    change (branch v (k v) (t n)).re = x n v
    rw [← congrFun hn v]
    exact hselected n v
  exact zz3s P τ coordinate x₀ q γ hq
    (analyticAt_pi_iff.2 fun v => (hbranch_analytic v (k v)).re_ofReal)
    (funext fun v => hbranch_zero v (k v)) (ht.frequently (hmatch.mono fun n hn => hn.symm ▸ hx n))
    (.of_forall fun u => hbranch_coordinate k u)
end CurveSelection.Internal.AnalyticSign
end Math
end
end

-- UniformEquilibrium: MathUE/CurveSelection/Termination.lean
section
noncomputable section
open Polynomial
namespace Math
namespace CurveSelection.Internal.Termination
variable {K : Type*} [Field K]
def formalTail (n : ℕ) (s : PowerSeries K) : PowerSeries K :=
  PowerSeries.mk fun i => PowerSeries.coeff (i + n) s
theorem zz1d (n : ℕ) (s : PowerSeries K) :
    s = PowerSeries.X ^ n * formalTail n s + (s.trunc n : PowerSeries K) := by
  simpa [formalTail] using PowerSeries.eq_X_pow_mul_shift_add_trunc n s
noncomputable def divByXPow (n : ℕ) (a : PowerSeries K) : PowerSeries K := by
  classical
  exact if h : (PowerSeries.X : PowerSeries K) ^ n ∣ a then Classical.choose h else 0
theorem X_pow_mul_divByXPow (n : ℕ) (a : PowerSeries K)
    (h : (PowerSeries.X : PowerSeries K) ^ n ∣ a) : PowerSeries.X ^ n * divByXPow n a = a := by
  rw [divByXPow, dif_pos h, ← Classical.choose_spec h]
theorem X_pow_dvd_of_le_order_toNat (a : PowerSeries K) (m : ℕ) (h : m ≤ a.order.toNat) :
    (PowerSeries.X : PowerSeries K) ^ m ∣ a :=
  PowerSeries.X_pow_dvd_iff.2 fun i hi => PowerSeries.coeff_of_lt_order_toNat i (hi.trans_le h)
def scaledTaylorTransform (f : Polynomial (PowerSeries K)) (A : PowerSeries K) (n : ℕ) :
    Polynomial (PowerSeries K) :=
  (Polynomial.taylor A f).comp (Polynomial.C (PowerSeries.X ^ n) * Polynomial.X)
theorem coeff_scaledTaylorTransform (f : Polynomial (PowerSeries K)) (A : PowerSeries K)
    (n i : ℕ) : (scaledTaylorTransform f A n).coeff i =
      (Polynomial.taylor A f).coeff i * (PowerSeries.X ^ n) ^ i :=
  comp_C_mul_X_coeff
theorem zz3f (f : Polynomial (PowerSeries K))
    (s : PowerSeries K) (k n i : ℕ) (hkn : k < n) (hk : k ≤ (f.derivative.eval s).order.toNat)
    (hi : 0 < i) : (PowerSeries.X : PowerSeries K) ^ (n + k) ∣
      (scaledTaylorTransform f (s.trunc n : PowerSeries K) n).coeff i := by
  rw [coeff_scaledTaylorTransform]
  obtain rfl | hi : i = 1 ∨ 2 ≤ i := by omega
  · rw [taylor_coeff_one, pow_one, pow_add, mul_comm]
    refine mul_dvd_mul ((dvd_sub_right (X_pow_dvd_of_le_order_toNat _ _ hk)).1
      ((pow_dvd_pow _ hkn.le).trans ?_)) dvd_rfl
    exact (Dvd.intro _ (sub_eq_iff_eq_add.2 (zz1d n s)).symm).trans
      (sub_dvd_eval_sub _ _ _)
  · exact dvd_mul_of_dvd_right ((pow_dvd_pow _ (by nlinarith)).trans (pow_mul _ n i).dvd) _
theorem zz2d (f : Polynomial (PowerSeries K))
    (s : PowerSeries K) (n : ℕ) :
    (scaledTaylorTransform f (s.trunc n : PowerSeries K) n).eval (formalTail n s) =
      f.eval s := by
  conv_rhs => rw [zz1d n s]
  simp [scaledTaylorTransform, eval_comp, taylor_eval]
theorem zz0n (f : Polynomial (PowerSeries K))
    (s : PowerSeries K) (k n : ℕ) (hkn : k < n) (hk : k ≤ (f.derivative.eval s).order.toNat)
    (hroot : f.IsRoot s) : ∀ i : ℕ, (PowerSeries.X : PowerSeries K) ^ (n + k) ∣
      (scaledTaylorTransform f (s.trunc n : PowerSeries K) n).coeff i := by
  have h := (zz3f f s k n · hkn hk)
  let g := scaledTaylorTransform f (s.trunc n : PowerSeries K) n
  rintro (_ | i)
  · have := map_dvd (evalRingHom (formalTail n s))
      ((C_dvd_iff_dvd_coeff (PowerSeries.X ^ (n + k)) (g - C (g.coeff 0))).2 fun i => by
        cases i <;> simp [g, h])
    simpa [g, zz2d, hroot.eq_zero] using this
  · exact h _ i.succ_pos
theorem zz3e (f : Polynomial (PowerSeries K))
    (s : PowerSeries K) (n : ℕ) :
    (scaledTaylorTransform f (s.trunc n : PowerSeries K) n).derivative.eval (formalTail n s) =
      PowerSeries.X ^ n * f.derivative.eval s := by
  rw [scaledTaylorTransform, derivative_comp, taylor_apply, derivative_comp]
  simp only [derivative_mul, derivative_C, derivative_X, derivative_add, zero_mul, zero_add,
    mul_one, add_zero, one_mul, eval_mul, eval_C, eval_comp, eval_add, eval_X,
    ← zz1d]
noncomputable def normalizedTaylorTransform (f : Polynomial (PowerSeries K))
    (A : PowerSeries K) (n k : ℕ) : Polynomial (PowerSeries K) :=
  ∑ i ∈ Finset.range (f.natDegree + 1),
    Polynomial.monomial i (divByXPow (n + k) ((scaledTaylorTransform f A n).coeff i))
theorem zz2e (f : Polynomial (PowerSeries K))
    (A : PowerSeries K) (n k : ℕ) (hdiv : ∀ i : ℕ, i ≤ f.natDegree →
      (PowerSeries.X : PowerSeries K) ^ (n + k) ∣ (scaledTaylorTransform f A n).coeff i) :
    Polynomial.C (PowerSeries.X ^ (n + k)) * normalizedTaylorTransform f A n k =
      scaledTaylorTransform f A n := by
  ext i : 1
  simp only [coeff_C_mul, normalizedTaylorTransform, finsetSum_coeff, coeff_monomial,
    Finset.sum_ite_eq', Finset.mem_range, Nat.lt_succ_iff]
  split_ifs with hi
  · exact X_pow_mul_divByXPow _ _ (hdiv i hi)
  · simp [coeff_scaledTaylorTransform, coeff_eq_zero_of_natDegree_lt
      ((natDegree_taylor f A).trans_lt (not_le.1 hi))]
theorem zz40 (f : Polynomial (PowerSeries K))
    (s : PowerSeries K) (k n : ℕ) (hkn : k < n) (hroot : f.IsRoot s)
    (horder : (f.derivative.eval s).order.toNat = k) :
    let H := normalizedTaylorTransform f (s.trunc n : PowerSeries K) n k
    H.IsRoot (formalTail n s) ∧
      PowerSeries.X ^ k * H.derivative.eval (formalTail n s) = f.derivative.eval s := by
  have h := zz2e f (s.trunc n : PowerSeries K) n k fun i _ =>
    zz0n f s k n hkn horder.ge hroot i
  have h1 := congrArg (eval (formalTail n s)) h
  have h2 := congrArg (eval (formalTail n s) ∘ derivative) h
  simp only [Function.comp, derivative_C_mul, eval_mul, eval_C,
    zz2d,
    zz3e] at h1 h2
  refine ⟨by simpa [hroot.eq_zero, PowerSeries.X_ne_zero] using h1,
    mul_left_cancel₀ (pow_ne_zero n PowerSeries.X_ne_zero) ?_⟩
  rwa [← mul_assoc, ← pow_add]
theorem zz4c (H : Polynomial (PowerSeries K))
    (s : PowerSeries K) (k : ℕ) (D : PowerSeries K) (hD : D ≠ 0) (horder : D.order.toNat = k)
    (hderivative : PowerSeries.X ^ k * H.derivative.eval s = D) :
    (H.derivative.map PowerSeries.constantCoeff).eval s.constantCoeff ≠ 0 := by
  have := congrArg (PowerSeries.coeff k) hderivative
  simp [PowerSeries.coeff_X_pow_mul'] at this
  rw [eval_map_apply, this]
  simpa [← horder] using PowerSeries.coeff_order hD
theorem zz23 (f : Polynomial (PowerSeries K))
    (s : PowerSeries K) (k n : ℕ) (hkn : k < n) (hroot : f.IsRoot s)
    (hD : f.derivative.eval s ≠ 0) (horder : (f.derivative.eval s).order.toNat = k) :
    let tail := formalTail n s
    let H := normalizedTaylorTransform f (s.trunc n : PowerSeries K) n k
    H.IsRoot tail ∧ (H.map PowerSeries.constantCoeff).IsRoot tail.constantCoeff ∧
      (H.derivative.map PowerSeries.constantCoeff).eval tail.constantCoeff ≠ 0 := by
  obtain ⟨h1, h2⟩ := zz40 f s k n hkn hroot horder
  exact ⟨h1, by rw [IsRoot, eval_map_apply, h1.eq_zero, map_zero],
    zz4c _ _ k _ hD horder h2⟩
def scaledBivPolynomialTaylorTransform (Q : Polynomial (Polynomial K)) (A : Polynomial K)
    (n : ℕ) : Polynomial (Polynomial K) :=
  (Polynomial.taylor A Q).comp (Polynomial.C (Polynomial.X ^ n) * Polynomial.X)
theorem zz21 (Q : Polynomial (Polynomial K))
    (A : Polynomial K) (n : ℕ) :
    bivPolynomialToPowerSeriesPolynomial (scaledBivPolynomialTaylorTransform Q A n) =
      scaledTaylorTransform (bivPolynomialToPowerSeriesPolynomial Q) (A : PowerSeries K) n := by
  simp [bivPolynomialToPowerSeriesPolynomial, scaledBivPolynomialTaylorTransform,
    scaledTaylorTransform, taylor_apply, Polynomial.map_comp]
theorem zz3z (a : Polynomial K) (m : ℕ)
    (h : (PowerSeries.X : PowerSeries K) ^ m ∣ (a : PowerSeries K)) :
    (Polynomial.X : Polynomial K) ^ m ∣ a :=
  Polynomial.X_pow_dvd_iff.2 fun i hi => by simpa using PowerSeries.X_pow_dvd_iff.1 h i hi
noncomputable def polynomialDivByXPow (m : ℕ) (a : Polynomial K) : Polynomial K := by
  classical
  exact if h : (Polynomial.X : Polynomial K) ^ m ∣ a then Classical.choose h else 0
theorem polynomial_X_pow_mul_divByXPow (m : ℕ) (a : Polynomial K)
    (h : (Polynomial.X : Polynomial K) ^ m ∣ a) :
    Polynomial.X ^ m * polynomialDivByXPow m a = a := by
  rw [polynomialDivByXPow, dif_pos h, ← Classical.choose_spec h]
noncomputable def normalizedBivPolynomialTaylorTransform (Q : Polynomial (Polynomial K))
    (A : Polynomial K) (n k : ℕ) : Polynomial (Polynomial K) :=
  ∑ i ∈ Finset.range (Q.natDegree + 1),
    Polynomial.monomial i
      (polynomialDivByXPow (n + k) ((scaledBivPolynomialTaylorTransform Q A n).coeff i))
theorem zz2y (Q : Polynomial (Polynomial K))
    (A : Polynomial K) (n k : ℕ) (hdiv : ∀ i : ℕ, i ≤ Q.natDegree →
      (Polynomial.X : Polynomial K) ^ (n + k) ∣
        (scaledBivPolynomialTaylorTransform Q A n).coeff i) :
    Polynomial.C (Polynomial.X ^ (n + k)) * normalizedBivPolynomialTaylorTransform Q A n k =
      scaledBivPolynomialTaylorTransform Q A n := by
  ext i : 1
  simp only [coeff_C_mul, normalizedBivPolynomialTaylorTransform, finsetSum_coeff, coeff_monomial,
    Finset.sum_ite_eq', Finset.mem_range, Nat.lt_succ_iff]
  split_ifs with hi
  · exact polynomial_X_pow_mul_divByXPow _ _ (hdiv i hi)
  · rw [mul_zero, scaledBivPolynomialTaylorTransform, comp_C_mul_X_coeff,
      coeff_eq_zero_of_natDegree_lt ((natDegree_taylor Q A).trans_lt (not_le.1 hi)), zero_mul]
theorem zz0i
    (Q : Polynomial (Polynomial K)) (s : PowerSeries K) (k n : ℕ) (hkn : k < n)
    (hroot : (bivPolynomialToPowerSeriesPolynomial Q).IsRoot s)
    (horder : ((bivPolynomialToPowerSeriesPolynomial Q).derivative.eval s).order.toNat = k) :
    Polynomial.C (Polynomial.X ^ (n + k)) *
        normalizedBivPolynomialTaylorTransform Q (s.trunc n) n k =
      scaledBivPolynomialTaylorTransform Q (s.trunc n) n := by
  refine zz2y _ _ _ _ fun i _ =>
    zz3z _ _ ?_
  have := congrArg (coeff · i) (zz21 Q (s.trunc n) n)
  simp only [bivPolynomialToPowerSeriesPolynomial, coeff_map,
    coeToPowerSeries.ringHom_apply] at this
  rw [this]
  exact zz0n _ s k n hkn horder.ge hroot i
theorem zz20 (Q : Polynomial (Polynomial K))
    (s : PowerSeries K) (k n : ℕ) (hkn : k < n)
    (hroot : (bivPolynomialToPowerSeriesPolynomial Q).IsRoot s)
    (horder : ((bivPolynomialToPowerSeriesPolynomial Q).derivative.eval s).order.toNat = k) :
    bivPolynomialToPowerSeriesPolynomial
        (normalizedBivPolynomialTaylorTransform Q (s.trunc n) n k) =
      normalizedTaylorTransform (bivPolynomialToPowerSeriesPolynomial Q)
        (s.trunc n : PowerSeries K) n k := by
  refine mul_left_cancel₀ (C_ne_zero.2 (pow_ne_zero (n + k) (PowerSeries.X_ne_zero (R := K)))) ?_
  rw [zz2e _ _ n k fun i _ =>
      zz0n _ s k n hkn horder.ge hroot i,
    ← zz21,
    ← zz0i Q s k n hkn hroot horder]
  simp [bivPolynomialToPowerSeriesPolynomial]
def bivEvalAt (Q : Polynomial (Polynomial K)) (x y : K) : K :=
  Polynomial.eval₂ (Polynomial.evalRingHom x) y Q
theorem bivEvalAt_scaledBivPolynomialTaylorTransform (Q : Polynomial (Polynomial K))
    (A : Polynomial K) (n : ℕ) (x z : K) :
    bivEvalAt (scaledBivPolynomialTaylorTransform Q A n) x z =
      bivEvalAt Q x (A.eval x + x ^ n * z) := by
  simp [bivEvalAt, scaledBivPolynomialTaylorTransform, taylor_apply, eval₂_comp, eval₂_pow,
    add_comm, mul_comm]
theorem zz1f
    (Q : Polynomial (Polynomial K)) (s : PowerSeries K) (k n : ℕ) (hkn : k < n)
    (hroot : (bivPolynomialToPowerSeriesPolynomial Q).IsRoot s)
    (horder : ((bivPolynomialToPowerSeriesPolynomial Q).derivative.eval s).order.toNat = k)
    (x z : K) : bivEvalAt Q x ((s.trunc n).eval x + x ^ n * z) =
      x ^ (n + k) * bivEvalAt (normalizedBivPolynomialTaylorTransform Q (s.trunc n) n k) x z := by
  rw [← bivEvalAt_scaledBivPolynomialTaylorTransform,
    ← zz0i Q s k n hkn hroot horder]
  simp [bivEvalAt, eval₂_pow]
theorem zz14
    (Q : Polynomial (Polynomial K)) (s : PowerSeries K) (k n : ℕ) (hkn : k < n)
    (hroot : (bivPolynomialToPowerSeriesPolynomial Q).IsRoot s)
    (hD : (bivPolynomialToPowerSeriesPolynomial Q).derivative.eval s ≠ 0)
    (horder : ((bivPolynomialToPowerSeriesPolynomial Q).derivative.eval s).order.toNat = k) :
    let A := s.trunc n
    let tail := formalTail n s
    let c := tail.constantCoeff
    let R := normalizedBivPolynomialTaylorTransform Q A n k
    A.eval 0 = s.constantCoeff ∧
      (∀ x z : K, bivEvalAt Q x (A.eval x + x ^ n * z) = x ^ (n + k) * bivEvalAt R x z) ∧
      bivEvalAt R 0 c = 0 ∧ bivEvalAt R.derivative 0 c ≠ 0 := by
  obtain ⟨-, h1, h2⟩ :=
    zz23 _ s k n hkn hroot hD horder
  have hhom : PowerSeries.constantCoeff.comp coeToPowerSeries.ringHom = evalRingHom (0 : K) := by
    ext <;> simp [← PowerSeries.coeff_zero_eq_constantCoeff]
  rw [← zz20 Q s k n hkn hroot horder,
    bivPolynomialToPowerSeriesPolynomial] at h1 h2
  rw [derivative_map] at h2
  simp only [IsRoot, map_map, hhom, eval_map] at h1 h2
  exact ⟨by simp [← coeff_zero_eq_eval_zero, PowerSeries.coeff_trunc, hkn.pos],
    zz1f Q s k n hkn hroot horder, h1, h2⟩
end CurveSelection.Internal.Termination
end Math
end
end

-- UniformEquilibrium: MathUE/CurveSelection/FactorCoverage.lean
section
noncomputable section
open Filter Polynomial
open UniqueFactorizationMonoid
namespace Math
namespace CurveSelection.Internal.FactorCoverage
open CurveSelection.Internal.Termination
variable {K : Type*} [Field K]
local instance chosenNormalizationMonoid : NormalizationMonoid (Polynomial (Polynomial K)) :=
  UniqueFactorizationMonoid.strongNormalizationMonoid.toNormalizationMonoid
noncomputable def irreducibleFactors (Q : K[X][X]) : Multiset K[X][X] :=
  normalizedFactors Q
theorem zz3t (Q : K[X][X]) (hQ : Q ≠ 0)
    (hprimitive : Q.IsPrimitive) (x y : K) (hroot : bivEvalAt Q x y = 0) :
    ∃ q : K[X][X], q ∈ irreducibleFactors Q ∧ Irreducible q ∧ 0 < q.natDegree ∧ q ∣ Q ∧
      bivEvalAt q x y = 0 := by
  classical
  let e : K[X][X] →+* K := eval₂RingHom (evalRingHom x) y
  obtain ⟨u, hu⟩ := prod_normalizedFactors hQ
  have h := congrArg e hu
  rw [map_mul, show e Q = 0 from hroot, mul_eq_zero, or_iff_left (u.isUnit.map e).ne_zero,
    map_multiset_prod, Multiset.prod_eq_zero_iff] at h
  obtain ⟨q, hq, hq0⟩ := Multiset.mem_map.mp h
  have hirr := irreducible_of_normalized_factor q hq
  have hdvd := dvd_of_mem_normalizedFactors hq
  refine ⟨q, hq, hirr, Nat.pos_of_ne_zero fun h0 => hirr.not_isUnit ?_, hdvd, hq0⟩
  rw [eq_C_of_natDegree_eq_zero h0] at hdvd ⊢
  exact (isPrimitive_iff_isUnit_of_C_dvd.mp hprimitive _ hdvd).map C
theorem zz3k {σ : Type*} [Finite σ] (Q : σ → K[X][X])
    (hQ : ∀ j, Q j ≠ 0) (hprimitive : ∀ j, (Q j).IsPrimitive) (x : ℕ → K) (y : ℕ → σ → K)
    (hroot : ∀ n j, bivEvalAt (Q j) (x n) (y n j) = 0) :
    ∃ q : σ → K[X][X],
      (∀ j, q j ∈ irreducibleFactors (Q j) ∧ Irreducible (q j) ∧ 0 < (q j).natDegree ∧ q j ∣ Q j) ∧
      ∃ᶠ n in atTop, ∀ j, bivEvalAt (q j) (x n) (y n j) = 0 := by
  classical
  let : Fintype σ := Fintype.ofFinite σ
  choose q hqmem hqirr hqdeg hqdvd hqroot using fun n j =>
    zz3t (Q j) (hQ j) (hprimitive j) (x n) (y n j)
      (hroot n j)
  let s : ℕ → ∀ j, ↥(irreducibleFactors (Q j)).toFinset := fun n j =>
    ⟨q n j, by simpa using hqmem n j⟩
  obtain ⟨a, ha⟩ := Filter.frequently_exists.mp
    (Frequently.of_forall fun n => ⟨s n, rfl⟩ : ∃ᶠ n in atTop, ∃ a, s n = a)
  have hq {n} (hn : s n = a) j : q n j = (a j).1 := hn ▸ rfl
  obtain ⟨n₀, hn₀⟩ := ha.exists
  refine ⟨fun j => (a j).1, fun j => ⟨Multiset.mem_toFinset.1 (a j).2, ?_, ?_, ?_⟩,
    ha.mono fun n hn j => by simpa [hq hn j] using hqroot n j⟩
  · simpa [hq hn₀ j] using hqirr n₀ j
  · simpa [hq hn₀ j] using hqdeg n₀ j
  · simpa [hq hn₀ j] using hqdvd n₀ j
theorem zz3c {σ : Type*} [Finite σ] (Q : σ → K[X][X])
    (hQ : ∀ j, Q j ≠ 0) (hprimitive : ∀ j, (Q j).IsPrimitive) (x : ℕ → K) (y : ℕ → σ → K)
    {l : Filter (K × (σ → K))} (hlim : Tendsto (fun n => (x n, y n)) atTop l)
    (hroot : ∀ n j, bivEvalAt (Q j) (x n) (y n j) = 0) :
    ∃ (q : σ → K[X][X]) (ns : ℕ → ℕ),
      (∀ j, q j ∈ irreducibleFactors (Q j) ∧ Irreducible (q j) ∧ 0 < (q j).natDegree ∧ q j ∣ Q j) ∧
      Tendsto (fun n => (x (ns n), y (ns n))) atTop l ∧
      ∀ n j, bivEvalAt (q j) (x (ns n)) (y (ns n) j) = 0 := by
  obtain ⟨q, hq, hf⟩ := zz3k Q hQ hprimitive x y hroot
  obtain ⟨ns, h₁, h₂⟩ := Filter.subseq_forall_of_frequently (x := fun n => (x n, y n))
    (p := fun w : K × (σ → K) => ∀ j, bivEvalAt (q j) w.1 (w.2 j) = 0) hlim hf
  exact ⟨q, ns, hq, h₁, h₂⟩
end CurveSelection.Internal.FactorCoverage
end Math
end
end

-- UniformEquilibrium: MathUE/CurveSelection/Convergence.lean
section
noncomputable section
open Filter Set Topology Polynomial
open scoped PowerSeries.WithPiTopology
namespace Math
namespace CurveSelection.Internal.Convergence
open FactorCoverage AlgebraicReduction Termination
variable {E F G : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E] [CompleteSpace E]
  [NormedAddCommGroup F] [NormedSpace ℂ F] [CompleteSpace F]
  [NormedAddCommGroup G] [NormedSpace ℂ G] [CompleteSpace G]
theorem analyticAt_implicitFunctionData_complex (φ : ImplicitFunctionData ℂ E F G)
    (hleft : AnalyticAt ℂ φ.leftFun φ.pt) (hright : AnalyticAt ℂ φ.rightFun φ.pt) :
    AnalyticAt ℂ (φ.implicitFunction (φ.leftFun φ.pt)) (φ.rightFun φ.pt) :=
  (φ.toOpenPartialHomeomorph.analyticAt_symm' φ.pt_mem_toOpenPartialHomeomorph_source
    (hleft.prod hright) φ.hasStrictFDerivAt.hasFDerivAt.fderiv).comp_of_eq
    (analyticAt_const.prod analyticAt_id) rfl
theorem zz1b (R : ℂ[X][X]) (c : ℂ)
    (hroot : bivEvalAt R 0 c = 0) (hsimple : bivEvalAt (derivative R) 0 c ≠ 0) :
    ∃ z : ℂ → ℂ, AnalyticAt ℂ z 0 ∧ z 0 = c ∧ (∀ᶠ x in 𝓝 (0 : ℂ), bivEvalAt R x (z x) = 0) ∧
      ∀ᶠ w in 𝓝 ((0, c) : ℂ × ℂ), bivEvalAt R w.1 w.2 = 0 ↔ z w.1 = w.2 := by
  have hF : AnalyticAt ℂ (fun w : ℂ × ℂ => bivEvalAt R w.1 w.2) (0, c) := by
    simp only [bivEvalAt, eval₂_eq_sum_range, coe_evalRingHom]
    exact Finset.analyticAt_fun_sum _ fun i _ =>
      ((AnalyticOnNhd.eval_polynomial _ _ (mem_univ _)).comp_of_eq analyticAt_fst rfl).mul
        (analyticAt_snd.pow i)
  have hd : HasDerivAt (fun y => bivEvalAt R 0 y) (bivEvalAt (derivative R) 0 c) c := by
    simpa only [bivEvalAt, eval₂_eq_eval_map, derivative_map] using
      (R.map (evalRingHom 0)).hasDerivAt c
  have hi : (fderiv ℂ (fun w : ℂ × ℂ => bivEvalAt R w.1 w.2) (0, c) ∘L
      .inr ℂ ℂ ℂ).IsInvertible := by
    rw [(hF.differentiableAt.hasFDerivAt.comp c (hasFDerivAt_prodMk_right 0 c)).unique
      hd.hasFDerivAt]
    exact ⟨.unitsEquivAut ℂ (Units.mk0 _ hsimple), by ext; simp⟩
  have h := hF.hasStrictFDerivAt
  refine ⟨h.implicitFunctionOfProdDomain hi, analyticAt_snd.comp
    (analyticAt_implicitFunctionData_complex (h.implicitFunctionDataOfProdDomain hi) hF
      analyticAt_fst), (h.eventually_apply_eq_iff_implicitFunctionOfProdDomain hi).self_of_nhds.1
      rfl, ?_, ?_⟩
  · simpa [hroot] using h.eventually_apply_implicitFunctionOfProdDomain hi
  · simpa [hroot] using h.eventually_apply_eq_iff_implicitFunctionOfProdDomain hi
def mappedBivPolynomialToPowerSeriesPolynomial {K L : Type*} [Semiring K] [Semiring L]
    (σ : K →+* L) (Q : K[X][X]) : Polynomial (PowerSeries L) :=
  Q.map
    (Polynomial.coeToPowerSeries.ringHom.comp
      (Polynomial.mapRingHom σ))
def ramifyBivPolynomial {K : Type*} [CommSemiring K] (p : ℕ) (Q : K[X][X]) : K[X][X] :=
  Q.map
    (Polynomial.compRingHom
      ((Polynomial.X : Polynomial K) ^ p))
theorem bivEvalAt_ramifyBivPolynomial {K : Type*} [Field K] (p : ℕ) (Q : K[X][X]) (t y : K) :
    bivEvalAt (ramifyBivPolynomial p Q) t y = bivEvalAt Q (t ^ p) y := by
  simp [bivEvalAt, ramifyBivPolynomial, eval₂_map, show (evalRingHom t).comp
    (compRingHom ((X : K[X]) ^ p)) = evalRingHom (t ^ p) from ringHom_ext (by simp) (by simp)]
theorem zz0y {K L : Type*} [Field K] [Field L] (σ : K →+* L) (p : ℕ)
    (hp : p ≠ 0) (Q : K[X][X]) :
    mappedBivPolynomialToPowerSeriesPolynomial σ (ramifyBivPolynomial p Q) =
      ramifyPowerSeriesPolynomial p hp (mappedBivPolynomialToPowerSeriesPolynomial σ Q) := by
  simp only [mappedBivPolynomialToPowerSeriesPolynomial, ramifyBivPolynomial,
    ramifyPowerSeriesPolynomial, Polynomial.map_map]
  congr 1
  exact ringHom_ext (by simp [PowerSeries.expand_C]) (by simp [PowerSeries.expand_X])
theorem zz1z {K L : Type*} [Field K] [Field L] (σ : K →+* L)
    {g : PowerSeries (PowerSeries K)} {f : Polynomial (PowerSeries K)}
    {u : PowerSeries (PowerSeries K)} (H : g.IsWeierstrassFactorization f u) :
    (g.map (PowerSeries.map σ)).IsWeierstrassFactorization (mapPowerSeriesPolynomial σ f)
      (u.map (PowerSeries.map σ)) :=
  ⟨zz0k σ H.isDistinguishedAt, H.isUnit.map _, by
    simp [H.eq_mul, mapPowerSeriesPolynomial, polynomial_map_coe]⟩
theorem zz0w {K L : Type*} [Field K] [Field L] (σ : K →+* L)
    (Q : K[X][X]) : (bivPolynomialToIteratedPowerSeries Q).map (PowerSeries.map σ) =
      (mappedBivPolynomialToPowerSeriesPolynomial σ Q : PowerSeries (PowerSeries L)) := by
  ext
  simp [bivPolynomialToIteratedPowerSeries, bivPolynomialToPowerSeriesPolynomial,
    mappedBivPolynomialToPowerSeriesPolynomial]
theorem ramifyIteratedPowerSeries_coe' {K : Type*} [Field K] (p : ℕ) (hp : p ≠ 0)
    (g : Polynomial (PowerSeries K)) :
    ramifyIteratedPowerSeries p hp (g : PowerSeries (PowerSeries K)) =
      (ramifyPowerSeriesPolynomial p hp g : PowerSeries (PowerSeries K)) := by
  simp [ramifyIteratedPowerSeries, ramifyPowerSeriesPolynomial, polynomial_map_coe]
theorem isRoot_of_isWeierstrassFactorization' {K : Type*} [Field K]
    (g f : Polynomial (PowerSeries K)) (h : PowerSeries (PowerSeries K))
    (H : (g : PowerSeries (PowerSeries K)).IsWeierstrassFactorization f h)
    (s : PowerSeries K) (hs0 : s.constantCoeff = 0) (hs : f.IsRoot s) : g.IsRoot s := by
  let : UniformSpace K := ⊥
  have := congrArg (PowerSeries.aeval (PowerSeries.HasSubst.of_constantCoeff_zero' hs0).hasEval)
    H.eq_mul
  rw [map_mul, PowerSeries.aeval_coe, PowerSeries.aeval_coe, aeval_def, aeval_def,
    show f.eval₂ (algebraMap _ _) s = 0 by simpa using hs.eq_zero, zero_mul] at this
  simpa using this
theorem derivative_isRoot_of_isWeierstrassFactorization' {K : Type*} [Field K]
    (g f : Polynomial (PowerSeries K)) (h : PowerSeries (PowerSeries K))
    (H : (g : PowerSeries (PowerSeries K)).IsWeierstrassFactorization f h)
    (s : PowerSeries K) (hs0 : s.constantCoeff = 0) (hs : f.IsRoot s)
    (hsD : f.derivative.IsRoot s) : g.derivative.IsRoot s := by
  let : UniformSpace K := ⊥
  have := congrArg (PowerSeries.derivative (R := PowerSeries K)) H.eq_mul
  simp only [PowerSeries.derivative_coe, Derivation.leibniz, smul_eq_mul] at this
  have := congrArg (PowerSeries.aeval (PowerSeries.HasSubst.of_constantCoeff_zero' hs0).hasEval)
    this
  simp only [map_add, map_mul, PowerSeries.aeval_coe, aeval_def] at this
  rw [show f.derivative.eval₂ (algebraMap _ _) s = 0 by simpa using hsD.eq_zero,
    show f.eval₂ (algebraMap _ _) s = 0 by simpa using hs.eq_zero] at this
  simpa [IsRoot] using this
theorem zz15 (Q : ℝ[X][X])
    {f : Polynomial (PowerSeries ℝ)} {u : PowerSeries (PowerSeries ℝ)}
    (H : (bivPolynomialToIteratedPowerSeries Q).IsWeierstrassFactorization f u) (p : ℕ)
    (hp : p ≠ 0) (s : PowerSeries ℂ) (hs0 : s.constantCoeff = 0)
    (hs : (ramifyPowerSeriesPolynomial p hp
      (mapPowerSeriesPolynomial Complex.ofRealHom f)).IsRoot s) :
    (ramifyPowerSeriesPolynomial p hp
      (mappedBivPolynomialToPowerSeriesPolynomial Complex.ofRealHom Q)).IsRoot s := by
  have := zz0p (zz1z Complex.ofRealHom H)
    p hp
  rw [zz0w, ramifyIteratedPowerSeries_coe'] at this
  exact isRoot_of_isWeierstrassFactorization' _ _ _ this s hs0 hs
theorem zz07 {K L : Type*} [Field K] [Field L]
    (σ : K →+* L) (Q : K[X][X]) : mappedBivPolynomialToPowerSeriesPolynomial σ Q =
      bivPolynomialToPowerSeriesPolynomial (K := L) (Q.map (mapRingHom σ)) := by
  simp [mappedBivPolynomialToPowerSeriesPolynomial, bivPolynomialToPowerSeriesPolynomial,
    Polynomial.map_map]
theorem zz1c {K L : Type*}
    [Field K] [Field L] [CharZero K] (coeffHom : K[X] →+* PowerSeries L)
    (hcoeffHom : Function.Injective coeffHom) (Q : K[X][X]) (hQirr : Irreducible Q)
    (hQdegree : Q.natDegree ≠ 0) (s : PowerSeries L) (hs : (Q.map coeffHom).IsRoot s) :
    (Q.map coeffHom).derivative.eval s ≠ 0 := by
  intro hD
  have hi : Function.Injective
      ((algebraMap (PowerSeries L) (FractionRing (PowerSeries L))).comp coeffHom) :=
    (IsFractionRing.injective _ _).comp hcoeffHom
  have e : (IsFractionRing.lift (K := FractionRing K[X]) hi).comp (algebraMap _ _) =
      (algebraMap (PowerSeries L) (FractionRing (PowerSeries L))).comp coeffHom :=
    IsLocalization.lift_comp _
  refine ((hQirr.isPrimitive hQdegree).irreducible_iff_irreducible_map_fraction_map
    (K := FractionRing K[X]) |>.mp hQirr).separable.eval₂_derivative_ne_zero
    (IsFractionRing.lift hi) (x := algebraMap _ _ s) ?_ ?_
  · rw [eval₂_map, e, ← hom_eval₂, ← eval_map, hs.eq_zero, map_zero]
  · rw [derivative_map, eval₂_map, e, ← hom_eval₂, ← eval_map, ← derivative_map, hD, map_zero]
theorem zz0g (Q : ℝ[X][X])
    (hQirr : Irreducible Q) (hQdegree : Q.natDegree ≠ 0) (p : ℕ) (hp : p ≠ 0) (s : PowerSeries ℂ)
    (hs : (ramifyPowerSeriesPolynomial p hp
      (mappedBivPolynomialToPowerSeriesPolynomial Complex.ofRealHom Q)).IsRoot s) :
    (bivPolynomialToPowerSeriesPolynomial ((ramifyBivPolynomial p Q).map
      (mapRingHom Complex.ofRealHom))).derivative.eval s ≠ 0 := by
  have hb : Function.Injective (coeToPowerSeries.ringHom.comp (mapRingHom Complex.ofRealHom)) :=
    fun a b h => ext fun n => Complex.ofRealHom.injective (by
      simpa using congrArg (PowerSeries.coeff n) h)
  have h : Q.map ((PowerSeries.expand p hp).toRingHom.comp
      (coeToPowerSeries.ringHom.comp (mapRingHom Complex.ofRealHom))) =
      mappedBivPolynomialToPowerSeriesPolynomial Complex.ofRealHom (ramifyBivPolynomial p Q) := by
    rw [zz0y _ p hp]
    simp [ramifyPowerSeriesPolynomial, mappedBivPolynomialToPowerSeriesPolynomial,
      Polynomial.map_map]
  rw [← zz07, ← h]
  exact zz1c _
    ((injective_powerSeries_expand p hp).comp hb) Q hQirr hQdegree s
    (by rwa [h, zz0y _ p hp])
theorem zz1t (Q : ℝ[X][X])
    (hQirr : Irreducible Q) (hQdegree : Q.natDegree ≠ 0) {f : Polynomial (PowerSeries ℝ)}
    {u : PowerSeries (PowerSeries ℝ)}
    (H : (bivPolynomialToIteratedPowerSeries Q).IsWeierstrassFactorization f u) (p : ℕ)
    (hp : p ≠ 0) :
    (ramifyPowerSeriesPolynomial p hp
      (mapPowerSeriesPolynomial Complex.ofRealHom f)).roots.Nodup := by
  classical
  have H' := zz0p (zz1z Complex.ofRealHom H)
    p hp
  rw [zz0w, ramifyIteratedPowerSeries_coe'] at H'
  refine Multiset.nodup_iff_count_le_one.2 fun s => ?_
  rw [count_roots]
  by_contra hle
  obtain ⟨hs, hsD⟩ :=
    (one_lt_rootMultiplicity_iff_isRoot H'.isDistinguishedAt.monic.ne_zero).1 (Nat.lt_of_not_ge hle)
  have hs0 := zz03 H'.isDistinguishedAt hs
  refine zz0g Q hQirr hQdegree p hp s
    (isRoot_of_isWeierstrassFactorization' _ _ _ H' s hs0 hs) ?_
  rw [← zz07, zz0y _ p hp]
  exact derivative_isRoot_of_isWeierstrassFactorization' _ _ _ H' s hs0 hs hsD
theorem zz05
    (Q : ℝ[X][X]) (hQirr : Irreducible Q) (hQdegree : Q.natDegree ≠ 0) (p : ℕ) (hp : p ≠ 0)
    (s : PowerSeries ℂ) (hs : (ramifyPowerSeriesPolynomial p hp
      (mappedBivPolynomialToPowerSeriesPolynomial Complex.ofRealHom Q)).IsRoot s) (n : ℕ)
    (hlarge : ((bivPolynomialToPowerSeriesPolynomial ((ramifyBivPolynomial p Q).map
      (mapRingHom Complex.ofRealHom))).derivative.eval s).order.toNat < n) :
    ∃ z : ℂ → ℂ, AnalyticAt ℂ z 0 ∧ z 0 = (formalTail n s).constantCoeff ∧
      AnalyticAt ℂ (fun x => (s.trunc n).eval x + x ^ n * z x) 0 ∧
      (fun x => (s.trunc n).eval x + x ^ n * z x) 0 = s.constantCoeff ∧
      (∀ᶠ x in 𝓝 (0 : ℂ), bivEvalAt ((ramifyBivPolynomial p Q).map
        (mapRingHom Complex.ofRealHom)) x ((s.trunc n).eval x + x ^ n * z x) = 0) := by
  obtain ⟨hA0, ht, hf, hs'⟩ := zz14
    _ s _ n hlarge (by rwa [← zz07,
      zz0y _ p hp])
    (zz0g Q hQirr hQdegree p hp s hs) rfl
  obtain ⟨z, hz, hz0, hzr, -⟩ := zz1b
    _ _ hf hs'
  refine ⟨z, hz, hz0, ((AnalyticOnNhd.eval_polynomial _) 0 (mem_univ 0)).add
    ((analyticAt_id.pow n).mul hz), by simp [hA0, (Nat.zero_lt_of_lt hlarge).ne'], ?_⟩
  filter_upwards [hzr] with x hx
  rw [ht, hx, mul_zero]
theorem zz2v {J : Type*} [Finite J]
    (Hroot : HasRamifiedRootProperty ℂ) (Q : J → ℝ[X][X]) (hQ : ∀ j, Q j ≠ 0)
    (hprimitive : ∀ j, (Q j).IsPrimitive) (x : ℕ → ℝ) (y : ℕ → J → ℝ)
    {l : Filter (ℝ × (J → ℝ))} (hlim : Tendsto (fun n => (x n, y n)) atTop l)
    (hroot : ∀ n j, bivEvalAt (Q j) (x n) (y n j) = 0) :
    ∃ (q : J → ℝ[X][X]) (ns : ℕ → ℕ) (f : J → Polynomial (PowerSeries ℝ))
        (u : J → PowerSeries (PowerSeries ℝ)) (p : ℕ) (hp : p ≠ 0),
      (∀ j, q j ∈ irreducibleFactors (Q j) ∧ Irreducible (q j) ∧ 0 < (q j).natDegree ∧
        q j ∣ Q j) ∧
      Tendsto (fun n => (x (ns n), y (ns n))) atTop l ∧
      (∀ n j, bivEvalAt (q j) (x (ns n)) (y (ns n) j) = 0) ∧
      (∀ j, (bivPolynomialToIteratedPowerSeries (q j)).IsWeierstrassFactorization (f j) (u j)) ∧
      (∀ j, (ramifyPowerSeriesPolynomial p hp
        (mapPowerSeriesPolynomial Complex.ofRealHom (f j))).Splits) ∧
      ∀ j s, (ramifyPowerSeriesPolynomial p hp
          (mapPowerSeriesPolynomial Complex.ofRealHom (f j))).IsRoot s →
        ∃ γ : ℂ → ℂ, AnalyticAt ℂ γ 0 ∧ γ 0 = 0 ∧
          (∀ᶠ t in 𝓝 (0 : ℂ), bivEvalAt ((ramifyBivPolynomial p (q j)).map
            (mapRingHom Complex.ofRealHom)) t (γ t) = 0) := by
  classical
  obtain ⟨q, ns, hq, hl, hr⟩ :=
    zz3c Q hQ hprimitive x y hlim hroot
  choose f u H using fun j => zz2a (q j)
  simp only [fun j => ((hq j).2.1.isPrimitive (hq j).2.2.1.ne').primPart_eq] at H
  obtain ⟨p, hp, hs⟩ := zz3d Complex.ofRealHom Hroot f
    fun j => (H j).isDistinguishedAt
  refine ⟨q, ns, f, u, p, hp, hq, hl, hr, H, fun j => (hs j).1, fun j s h => ?_⟩
  obtain ⟨z, -, -, h1, h2, h3⟩ :=
    zz05 (q j) (hq j).2.1
      (hq j).2.2.1.ne' p hp s (zz15 _ (H j) p hp s
        ((hs j).2 s h) h) _ (Nat.lt_succ_self _)
  exact ⟨_, h1, h2.trans ((hs j).2 s h), h3⟩
end CurveSelection.Internal.Convergence
end Math
end
end

-- UniformEquilibrium: MathUE/CurveSelection/RootCoverage.lean
section
noncomputable section
open Filter Finset Polynomial Set Topology
namespace Math
namespace CurveSelection.RootCoverage
open CurveSelection.Internal.Termination
variable {K : Type*} [Field K]
def peelLinearFactors (p : Polynomial K) : List K → Polynomial K
  | [] => p
  | a :: l => peelLinearFactors (p /ₘ (Polynomial.X - Polynomial.C a)) l
@[simp]
theorem peelLinearFactors_nil (p : K[X]) : peelLinearFactors p [] = p :=
  rfl
@[simp]
theorem peelLinearFactors_cons (p : K[X]) (a : K) (l : List K) :
    peelLinearFactors p (a :: l) = peelLinearFactors (p /ₘ (X - C a)) l :=
  rfl
theorem zz13 (p : K[X]) (l : List K) :
    (peelLinearFactors p l).natDegree ≤ p.natDegree := by
  induction l generalizing p with
  | nil => simp
  | cons a l ih =>
    exact (ih _).trans ((natDegree_divByMonic p (monic_X_sub_C a)).trans_le (Nat.sub_le _ _))
theorem coeff_peelLinearFactors_replicate_zero (p : K[X]) (d n : ℕ) :
    (peelLinearFactors p (List.replicate d 0)).coeff n = p.coeff (n + d) := by
  induction d generalizing p with
  | zero => simp
  | succ d ih =>
    rw [List.replicate_succ, peelLinearFactors_cons, ih, coeff_divByMonic_X_sub_C_rec]
    simp [Nat.add_assoc]
theorem eval_zero_peelLinearFactors_replicate_zero (p : K[X]) (d : ℕ) :
    (peelLinearFactors p (List.replicate d 0)).eval 0 = p.coeff d := by
  simpa [coeff_zero_eq_eval_zero] using coeff_peelLinearFactors_replicate_zero p d 0
theorem isRoot_peelLinearFactors_of_not_mem (p : K[X]) (l : List K) (y : K) (hl : l.Nodup)
    (hroots : ∀ a ∈ l, p.IsRoot a) (hy : p.IsRoot y) (hymem : y ∉ l) :
    (peelLinearFactors p l).IsRoot y := by
  induction l generalizing p with
  | nil => simpa using hy
  | cons a l ih =>
    simp only [List.nodup_cons, List.mem_cons, not_or, forall_eq_or_imp] at hl hymem hroots
    have h : ∀ b, p.IsRoot b → b ≠ a → (p /ₘ (X - C a)).IsRoot b := fun b hb hab => by
      have := congrArg (eval b) (mul_divByMonic_eq_iff_isRoot.mpr hroots.1)
      simp only [eval_mul, eval_sub, eval_X, eval_C] at this
      exact (mul_eq_zero.mp (this.trans hb)).resolve_left (sub_ne_zero.mpr hab)
    exact ih _ hl.2 (fun b hb => h b (hroots.2 b hb) fun e => hl.1 (e ▸ hb)) (h y hy hymem.1)
      hymem.2
theorem zz0r (p : K[X]) (a : K) (n D : ℕ)
    (hdegree : p.natDegree ≤ D) :
    (p /ₘ (X - C a)).coeff n = ∑ i ∈ Icc (n + 1) D, a ^ (i - (n + 1)) * p.coeff i := by
  rw [coeff_divByMonic_X_sub_C]
  refine sum_subset (Icc_subset_Icc_right hdegree) fun i hi h => ?_
  simp only [Finset.mem_Icc] at hi h
  rw [coeff_eq_zero_of_natDegree_lt (show p.natDegree < i by omega), mul_zero]
section ComplexContinuity
variable {α : Type*} {l : Filter α}
theorem tendsto_coeff_divByMonic_X_sub_C (p : α → ℂ[X]) (p₀ : ℂ[X]) (a : α → ℂ) (a₀ : ℂ)
    (D n : ℕ) (hp : ∀ i, Tendsto (fun x => (p x).coeff i) l (𝓝 (p₀.coeff i)))
    (hdegree : ∀ᶠ x in l, (p x).natDegree ≤ D) (hdegree₀ : p₀.natDegree ≤ D)
    (ha : Tendsto a l (𝓝 a₀)) :
    Tendsto (fun x => (p x /ₘ (X - C (a x))).coeff n) l (𝓝 ((p₀ /ₘ (X - C a₀)).coeff n)) := by
  rw [zz0r p₀ a₀ n D hdegree₀]
  refine (tendsto_finsetSum _ fun i _ => (ha.pow _).mul (hp i)).congr' ?_
  filter_upwards [hdegree] with x hx
  exact (zz0r _ _ n D hx).symm
theorem tendsto_coeff_peelLinearFactors_map (p : α → ℂ[X]) (p₀ : ℂ[X]) (γ : List (α → ℂ))
    (y₀ : ℂ) (D n : ℕ) (hp : ∀ i, Tendsto (fun x => (p x).coeff i) l (𝓝 (p₀.coeff i)))
    (hdegree : ∀ᶠ x in l, (p x).natDegree ≤ D) (hdegree₀ : p₀.natDegree ≤ D)
    (hγ : ∀ f ∈ γ, Tendsto f l (𝓝 y₀)) :
    Tendsto (fun x => (peelLinearFactors (p x) (γ.map fun f => f x)).coeff n) l
      (𝓝 ((peelLinearFactors p₀ (List.replicate γ.length y₀)).coeff n)) := by
  induction γ generalizing p p₀ with
  | nil => simpa using hp n
  | cons f γ ih =>
    simp only [List.mem_cons, forall_eq_or_imp] at hγ
    simpa [List.replicate_succ] using ih (fun x => p x /ₘ (X - C (f x))) (p₀ /ₘ (X - C y₀))
      (fun i => tendsto_coeff_divByMonic_X_sub_C p p₀ f y₀ D i hp hdegree hdegree₀ hγ.1)
      (hdegree.mono fun x hx => (zz13 _ [f x]).trans hx)
      ((zz13 _ [y₀]).trans hdegree₀) hγ.2
theorem zz3y (p : α → ℂ[X]) (p₀ : ℂ[X]) (y : α → ℂ)
    (y₀ : ℂ) (D : ℕ) (hp : ∀ i, Tendsto (fun x => (p x).coeff i) l (𝓝 (p₀.coeff i)))
    (hdegree : ∀ᶠ x in l, (p x).natDegree ≤ D) (hdegree₀ : p₀.natDegree ≤ D)
    (hy : Tendsto y l (𝓝 y₀)) : Tendsto (fun x => (p x).eval (y x)) l (𝓝 (p₀.eval y₀)) := by
  rw [eval_eq_sum_range' (Nat.lt_succ_of_le hdegree₀)]
  refine (tendsto_finsetSum _ fun i _ => (hp i).mul (hy.pow i)).congr' ?_
  filter_upwards [hdegree] with x hx
  exact (eval_eq_sum_range' (Nat.lt_succ_of_le hx) _).symm
def specializeBivPolynomial (Q : ℂ[X][X]) (x : ℂ) : ℂ[X] :=
  Q.map (Polynomial.evalRingHom x)
@[simp]
theorem coeff_specializeBivPolynomial (Q : ℂ[X][X]) (x : ℂ) (i : ℕ) :
    (specializeBivPolynomial Q x).coeff i = (Q.coeff i).eval x := by
  simp [specializeBivPolynomial]
@[simp]
theorem eval_specializeBivPolynomial (Q : ℂ[X][X]) (x y : ℂ) :
    (specializeBivPolynomial Q x).eval y = bivEvalAt Q x y := by
  simp [specializeBivPolynomial, bivEvalAt, eval_map]
theorem tendsto_coeff_specializeBivPolynomial (Q : ℂ[X][X]) (x : α → ℂ) (x₀ : ℂ)
    (hx : Tendsto x l (𝓝 x₀)) (i : ℕ) : Tendsto (fun u => (specializeBivPolynomial Q (x u)).coeff i)
      l (𝓝 ((specializeBivPolynomial Q x₀).coeff i)) := by
  simp only [coeff_specializeBivPolynomial]
  exact (Q.coeff i).continuousAt.tendsto.comp hx
theorem zz3q (Q : ℂ[X][X])
    (f : Polynomial (PowerSeries ℂ)) (unit : PowerSeries (PowerSeries ℂ))
    (H : (bivPolynomialToIteratedPowerSeries Q).IsWeierstrassFactorization f unit) :
    (peelLinearFactors (specializeBivPolynomial Q 0) (List.replicate f.natDegree 0)).eval 0 ≠
      0 := by
  rw [eval_zero_peelLinearFactors_replicate_zero, coeff_specializeBivPolynomial]
  intro h
  apply PowerSeries.coeff_order H.map_ne_zero
  rw [← H.natDegree_eq_toNat_order_map, PowerSeries.coeff_map, IsLocalRing.residue_eq_zero_iff,
    PowerSeries.maximalIdeal_eq_span_X, Ideal.mem_span_singleton, PowerSeries.X_dvd_iff]
  simpa [bivPolynomialToIteratedPowerSeries, bivPolynomialToPowerSeriesPolynomial,
    Polynomial.eval] using h
theorem eventually_ne_of_distinct_polynomial_jets (A B : ℂ[X]) (n : ℕ) (z w : ℂ → ℂ)
    (hAdegree : A.natDegree < n) (hBdegree : B.natDegree < n) (hAB : A ≠ B)
    (hz : ContinuousAt z 0) (hw : ContinuousAt w 0) :
    ∀ᶠ x in 𝓝[({0}ᶜ : Set ℂ)] (0 : ℂ), A.eval x + x ^ n * z x ≠ B.eval x + x ^ n * w x := by
  have h1 := pow_mul_divByMonic_rootMultiplicity_eq (A - B) 0
  have h2 := eval_divByMonic_pow_rootMultiplicity_ne_zero (0 : ℂ) (sub_ne_zero.mpr hAB)
  rw [rootMultiplicity_eq_natTrailingDegree'] at h1 h2
  simp only [map_zero, sub_zero] at h1 h2
  set m := (A - B).natTrailingDegree
  set E := (A - B) /ₘ X ^ m
  have hm : m < n := (natTrailingDegree_le_natDegree _).trans_lt
    ((natDegree_sub_le A B).trans_lt (max_lt hAdegree hBdegree))
  have hb : ContinuousAt (fun x => E.eval x + x ^ (n - m) * (z x - w x)) 0 :=
    E.continuousAt.add ((continuousAt_id.pow _).mul (hz.sub hw))
  filter_upwards [(hb.eventually_ne (by simpa [(Nat.sub_pos_of_lt hm).ne'] using h2)).filter_mono
    nhdsWithin_le_nhds, self_mem_nhdsWithin] with x hx hx0 h
  have h3 := congrArg (eval x) h1
  simp only [eval_mul, eval_pow, eval_X, eval_sub] at h3
  have hp : x ^ n = x ^ m * x ^ (n - m) := by rw [← pow_add, Nat.add_sub_cancel' hm.le]
  have : x ^ m * (E.eval x + x ^ (n - m) * (z x - w x)) = 0 := by
    linear_combination h3 + h - (z x - w x) * hp
  exact hx ((mul_eq_zero.mp this).resolve_left (pow_ne_zero m (by simpa using hx0)))
theorem zz1l {ι : Type*} (items : List ι) (P : ι → α → Prop)
    (h : ∀ i ∈ items, ∀ᶠ x in l, P i x) : ∀ᶠ x in l, ∀ i ∈ items, P i x :=
  (eventually_all_finite items.finite_toSet).2 h
theorem zz32 {β ι : Type*} (items : List ι) (hitems : items.Nodup)
    (f : ι → α → β) (hpair : ∀ i ∈ items, ∀ j ∈ items, i ≠ j → ∀ᶠ x in l, f i x ≠ f j x) :
    ∀ᶠ x in l, (items.map fun i => f i x).Nodup :=
  (zz1l items _ fun i hi => zz1l items
    (fun j x => f i x = f j x → i = j) fun j hj => by
      by_cases h : i = j
      exacts [.of_forall fun _ _ => h, (hpair i hi j hj h).mono fun _ hx e => (hx e).elim]).mono
    fun _ hx => hitems.map_on hx
theorem eventually_trunc_ne_of_ne (s t : PowerSeries ℂ) (hst : s ≠ t) :
    ∀ᶠ n in atTop, s.trunc n ≠ t.trunc n := by
  obtain ⟨k, hk⟩ := not_forall.1 fun h => hst (PowerSeries.ext h)
  filter_upwards [eventually_gt_atTop k] with n hn h
  exact hk (by simpa [PowerSeries.coeff_trunc, hn] using congrArg (coeff · k) h)
theorem exists_common_separating_truncation (roots : List (PowerSeries ℂ)) (hroots : roots.Nodup)
    (order : PowerSeries ℂ → ℕ) :
    ∃ n : ℕ, 0 < n ∧ (roots.map fun s => s.trunc n).Nodup ∧ ∀ s ∈ roots, order s < n :=
  ((eventually_gt_atTop 0).and ((zz32 roots hroots
    (fun s n => s.trunc n) fun s _ t _ => eventually_trunc_ne_of_ne s t).and
    (zz1l roots (fun s n => order s < n) fun _ _ =>
      eventually_gt_atTop _))).exists
theorem tendsto_eval_peelLinearFactors_specialize (Q : ℂ[X][X]) (x : α → ℂ) (γ : List (α → ℂ))
    (y : α → ℂ) (x₀ y₀ : ℂ) (hx : Tendsto x l (𝓝 x₀)) (hγ : ∀ f ∈ γ, Tendsto f l (𝓝 y₀))
    (hy : Tendsto y l (𝓝 y₀)) :
    Tendsto (fun u => (peelLinearFactors (specializeBivPolynomial Q (x u))
      (γ.map fun f => f u)).eval (y u)) l
      (𝓝 ((peelLinearFactors (specializeBivPolynomial Q x₀)
        (List.replicate γ.length y₀)).eval y₀)) :=
  zz3y _ _ y y₀ Q.natDegree
    (fun i => tendsto_coeff_peelLinearFactors_map _ _ γ y₀ Q.natDegree i
      (tendsto_coeff_specializeBivPolynomial Q x x₀ hx) (.of_forall fun _ => natDegree_map_le)
      natDegree_map_le hγ)
    (.of_forall fun _ => (zz13 _ _).trans natDegree_map_le)
    ((zz13 _ _).trans natDegree_map_le) hy
theorem zz47 (Q : ℂ[X][X]) (x : α → ℂ)
    (γ : List (α → ℂ)) (y : α → ℂ) (x₀ y₀ : ℂ) (hx : Tendsto x l (𝓝 x₀))
    (hγ : ∀ f ∈ γ, Tendsto f l (𝓝 y₀)) (hy : Tendsto y l (𝓝 y₀))
    (hroots : ∀ᶠ u in l, ∀ f ∈ γ, bivEvalAt Q (x u) (f u) = 0)
    (hyroot : ∀ᶠ u in l, bivEvalAt Q (x u) (y u) = 0)
    (hnodup : ∀ᶠ u in l, (γ.map fun f => f u).Nodup)
    (hresidual : (peelLinearFactors (specializeBivPolynomial Q x₀)
      (List.replicate γ.length y₀)).eval y₀ ≠ 0) :
    ∀ᶠ u in l, ∃ f ∈ γ, y u = f u := by
  filter_upwards [(tendsto_eval_peelLinearFactors_specialize Q x γ y x₀ y₀ hx hγ
    hy).eventually_ne hresidual, hroots, hyroot, hnodup] with u hres hbranch hyQ hdistinct
  by_contra hc
  exact hres (isRoot_peelLinearFactors_of_not_mem _ _ _ hdistinct (by simpa [IsRoot] using hbranch)
    (by simpa [IsRoot] using hyQ) fun hm =>
      let ⟨f, hf, e⟩ := List.mem_map.1 hm
      hc ⟨f, hf, e.symm⟩)
end ComplexContinuity
end CurveSelection.RootCoverage
end Math
end
end

-- UniformEquilibrium: MathUE/CurveSelection/PositiveRoot.lean
section
noncomputable section
open Filter Set Topology
namespace Math
namespace CurveSelection.Internal.PositiveRoot
def positiveNatRoot (q : ℕ) (x : ℝ) : ℝ :=
  x ^ ((q : ℝ)⁻¹)
theorem positiveNatRoot_pos {q : ℕ} {x : ℝ} (hx : 0 < x) : 0 < positiveNatRoot q x :=
  Real.rpow_pos_of_pos hx _
theorem positiveNatRoot_pow {q : ℕ} (hq : 0 < q) {x : ℝ} (hx : 0 ≤ x) :
    positiveNatRoot q x ^ q = x := by
  rw [positiveNatRoot, ← Real.rpow_natCast, ← Real.rpow_mul hx,
    inv_mul_cancel₀ (by positivity : (q : ℝ) ≠ 0), Real.rpow_one]
theorem tendsto_positiveNatRoot {q : ℕ} (hq : 0 < q) {lam : ℕ → ℝ} (hlam_pos : ∀ n, 0 < lam n)
    (hlam : Tendsto lam atTop (𝓝 0)) :
    Tendsto (fun n => positiveNatRoot q (lam n)) atTop (nhdsWithin (0 : ℝ) (Ioi 0)) := by
  have hexponent : 0 < ((q : ℝ)⁻¹) := by positivity
  have hcontinuous : ContinuousAt (fun x : ℝ => positiveNatRoot q x) 0 := by
    simpa [positiveNatRoot, Real.zero_rpow hexponent.ne'] using
      Real.continuousAt_rpow_const 0 ((q : ℝ)⁻¹) (Or.inr hexponent.le)
  apply tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within
  · simpa [Function.comp_def, positiveNatRoot, Real.zero_rpow hexponent.ne'] using
      hcontinuous.tendsto.comp hlam
  · exact Filter.Eventually.of_forall fun n => positiveNatRoot_pos (hlam_pos n)
theorem positiveNatRoot_parameter {q : ℕ} (hq : 0 < q) {lam : ℕ → ℝ} (hlam_pos : ∀ n, 0 < lam n) :
    ∀ n, positiveNatRoot q (lam n) ^ q = lam n :=
  fun n => positiveNatRoot_pow hq (hlam_pos n).le
end CurveSelection.Internal.PositiveRoot
end Math
end
end

-- UniformEquilibrium: MathUE/CurveSelection/FiniteBranchCoverage.lean
section
noncomputable section
open Filter Polynomial Set Topology
namespace Math
namespace CurveSelection.FiniteBranchCoverage
open CurveSelection.Internal.Convergence CurveSelection.RootCoverage
open CurveSelection.Internal.PositiveRoot CurveSelection.Internal.Termination
theorem natDegree_trunc_lt_of_pos (s : PowerSeries ℂ) {n : ℕ} (hn : 0 < n) :
    (s.trunc n).natDegree < n := by
  obtain ⟨m, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hn.ne'
  exact PowerSeries.natDegree_trunc_lt s m
theorem zz34 (Q : Polynomial (Polynomial ℝ))
    (hQirr : Irreducible Q) (hQdegree : Q.natDegree ≠ 0) (f : Polynomial (PowerSeries ℝ))
    (unit : PowerSeries (PowerSeries ℝ))
    (H : (bivPolynomialToIteratedPowerSeries Q).IsWeierstrassFactorization f unit) (p : ℕ)
    (hp : p ≠ 0)
    (hsplit : (ramifyPowerSeriesPolynomial p hp
      (mapPowerSeriesPolynomial Complex.ofRealHom f)).Splits)
    (hnodup : (ramifyPowerSeriesPolynomial p hp
      (mapPowerSeriesPolynomial Complex.ofRealHom f)).roots.Nodup)
    (x y : ℕ → ℝ) (hxpos : ∀ i, 0 < x i) (hx : Tendsto x atTop (𝓝 0))
    (hy : Tendsto y atTop (𝓝 0)) (hxyroot : ∀ i, bivEvalAt Q (x i) (y i) = 0) :
    ∃ (n : ℕ) (branches : List (ℂ → ℂ)) (t : ℕ → ℝ), 0 < n ∧
      branches.length = (ramifyPowerSeriesPolynomial p hp
        (mapPowerSeriesPolynomial Complex.ofRealHom f)).natDegree ∧
      (∀ γ ∈ branches, AnalyticAt ℂ γ 0 ∧ γ 0 = 0 ∧ ∀ᶠ z in 𝓝 (0 : ℂ),
        bivEvalAt ((ramifyBivPolynomial p Q).map (mapRingHom Complex.ofRealHom)) z (γ z) = 0) ∧
      (∀ i, t i = positiveNatRoot p (x i)) ∧ Tendsto t atTop (𝓝[>] 0) ∧
      (∀ i, t i ^ p = x i) ∧ (∀ᶠ i in atTop, ∃ γ ∈ branches, (y i : ℂ) = γ (t i)) := by
  classical
  set F := ramifyPowerSeriesPolynomial p hp (mapPowerSeriesPolynomial Complex.ofRealHom f)
  let roots := F.roots.toList
  let Qram := (ramifyBivPolynomial p Q).map (mapRingHom Complex.ofRealHom)
  have hFnodup : roots.Nodup := Multiset.coe_nodup.1 (by simpa [roots] using hnodup)
  obtain ⟨n, hn, htrunc, hlarge⟩ := exists_common_separating_truncation roots hFnodup
    fun s => ((bivPolynomialToPowerSeriesPolynomial Qram).derivative.eval s).order.toNat
  have hFd := zz08
    (zz0k Complex.ofRealHom H.isDistinguishedAt) p hp
  have hsF : ∀ s ∈ roots, F.IsRoot s := fun s hs =>
    (mem_roots hFd.monic.ne_zero).1 (by simpa [roots] using hs)
  have hs0 : ∀ s ∈ roots, s.constantCoeff = 0 := fun s hs =>
    zz03 hFd (hsF s hs)
  choose! z hz using fun s (hs : s ∈ roots) =>
    zz05 Q hQirr hQdegree
      p hp s (zz15 Q H p hp s (hs0 s hs) (hsF s hs)) n
      (hlarge s hs)
  let γ : PowerSeries ℂ → ℂ → ℂ := fun s a => (s.trunc n).eval a + a ^ n * z s a
  have hpPos := Nat.pos_of_ne_zero hp
  let t : ℕ → ℝ := fun i => positiveNatRoot p (x i)
  have ht : Tendsto t atTop (𝓝[>] 0) := tendsto_positiveNatRoot hpPos hxpos hx
  have htPow : ∀ i, t i ^ p = x i := positiveNatRoot_parameter hpPos hxpos
  have htC : Tendsto (fun i => (t i : ℂ)) atTop (𝓝 0) :=
    Complex.continuous_ofReal.continuousAt.tendsto.comp (ht.mono_right nhdsWithin_le_nhds)
  have hbr : ∀ b ∈ roots.map γ, AnalyticAt ℂ b 0 ∧ b 0 = 0 ∧
      ∀ᶠ a in 𝓝 (0 : ℂ), bivEvalAt Qram a (b a) = 0 := List.forall_mem_map.2 fun s hs =>
    ⟨(hz s hs).2.2.1, (hz s hs).2.2.2.1.trans (hs0 s hs), (hz s hs).2.2.2.2⟩
  have hPair : ∀ s ∈ roots, ∀ r ∈ roots, s ≠ r → ∀ᶠ i in atTop, γ s (t i) ≠ γ r (t i) :=
    fun s hs r hr hsr => (tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _ htC
      (.of_forall fun i => by
        have : 0 < t i := positiveNatRoot_pos (hxpos i)
        simp [this.ne'])).eventually
      (eventually_ne_of_distinct_polynomial_jets _ _ n (z s) (z r) (natDegree_trunc_lt_of_pos s hn)
        (natDegree_trunc_lt_of_pos r hn) (fun h => hsr (List.inj_on_of_nodup_map htrunc hs hr h))
        (hz s hs).1.continuousAt (hz r hr).1.continuousAt)
  have hSample : ∀ i, bivEvalAt Qram (t i) (y i) = 0 := fun i => by
    have : (evalRingHom (t i : ℂ)).comp (mapRingHom Complex.ofRealHom) =
        Complex.ofRealHom.comp (evalRingHom (t i)) := Polynomial.ringHom_ext (by simp) (by simp)
    simp only [Qram, bivEvalAt, eval₂_map, this]
    refine (hom_eval₂ _ _ Complex.ofRealHom (y i)).symm.trans ?_
    rw [← bivEvalAt, bivEvalAt_ramifyBivPolynomial, htPow, hxyroot, map_zero]
  have hres := zz3q Qram F
      (ramifyIteratedPowerSeries p hp (unit.map (PowerSeries.map Complex.ofRealHom))) (by
    have := zz0p
      (zz1z Complex.ofRealHom H) p hp
    rwa [zz0w, ramifyIteratedPowerSeries_coe',
      ← zz0y, zz07] at this)
  have hlen : roots.length = F.natDegree := by simp [roots, hsplit.natDegree_eq_card_roots]
  refine ⟨n, roots.map γ, t, hn, by simp [hlen], hbr, fun _ => rfl, ht, htPow, ?_⟩
  filter_upwards [zz47 Qram (fun i => (t i : ℂ))
    ((roots.map γ).map fun b i => b (t i)) (fun i => (y i : ℂ)) 0 0 htC
    (List.forall_mem_map.2 fun b hb => by
      simpa [Function.comp_def, (hbr b hb).2.1] using (hbr b hb).1.continuousAt.tendsto.comp htC)
    (Complex.continuous_ofReal.continuousAt.tendsto.comp hy)
    (by simpa [List.map_map, Function.comp_def] using zz1l (l := atTop)
          (roots.map γ) (fun b i => bivEvalAt Qram (t i) (b (t i)) = 0) fun b hb =>
            htC.eventually (hbr b hb).2.2) (.of_forall hSample)
    (by simpa [List.map_map, Function.comp_def] using zz32
          (l := atTop) roots hFnodup (fun s i => γ s (t i)) hPair)
    (by simpa [hlen] using hres)] with i ⟨g, hg, hyg⟩
  obtain ⟨b, hb, rfl⟩ := List.mem_map.1 hg
  exact ⟨b, hb, hyg⟩
theorem zz1j {J : Type*} [Finite J]
    (Hroot : HasRamifiedRootProperty ℂ) (Q : J → Polynomial (Polynomial ℝ)) (hQ : ∀ j, Q j ≠ 0)
    (hprimitive : ∀ j, (Q j).IsPrimitive) (x : ℕ → ℝ) (y : ℕ → J → ℝ) (hxpos : ∀ i, 0 < x i)
    (hx : Tendsto x atTop (𝓝 0)) (hy : ∀ j, Tendsto (fun i => y i j) atTop (𝓝 0))
    (hxyroot : ∀ i j, bivEvalAt (Q j) (x i) (y i j) = 0) :
    ∃ (q : J → Polynomial (Polynomial ℝ)) (ns : ℕ → ℕ) (f : J → Polynomial (PowerSeries ℝ))
        (unit : J → PowerSeries (PowerSeries ℝ)) (p : ℕ) (hp : p ≠ 0) (n : J → ℕ)
        (branches : J → List (ℂ → ℂ)) (t : ℕ → ℝ),
      (∀ j, q j ∈ CurveSelection.Internal.FactorCoverage.irreducibleFactors (Q j) ∧
        Irreducible (q j) ∧ 0 < (q j).natDegree ∧ q j ∣ Q j) ∧
      Tendsto (fun i => (x (ns i), y (ns i))) atTop (𝓝 ((0 : ℝ), (0 : J → ℝ))) ∧
      (∀ i j, bivEvalAt (q j) (x (ns i)) (y (ns i) j) = 0) ∧
      (∀ j, (bivPolynomialToIteratedPowerSeries (q j)).IsWeierstrassFactorization (f j) (unit j)) ∧
      (∀ j, (ramifyPowerSeriesPolynomial p hp
        (mapPowerSeriesPolynomial Complex.ofRealHom (f j))).Splits) ∧
      (∀ j, 0 < n j ∧ (branches j).length = (ramifyPowerSeriesPolynomial p hp
          (mapPowerSeriesPolynomial Complex.ofRealHom (f j))).natDegree ∧
        ∀ γ ∈ branches j, AnalyticAt ℂ γ 0 ∧ γ 0 = 0 ∧ ∀ᶠ z in 𝓝 (0 : ℂ), bivEvalAt
          ((ramifyBivPolynomial p (q j)).map (mapRingHom Complex.ofRealHom)) z (γ z) = 0) ∧
      (∀ i, t i = positiveNatRoot p (x (ns i))) ∧ Tendsto t atTop (𝓝[>] 0) ∧
      (∀ i, t i ^ p = x (ns i)) ∧
      (∀ᶠ i in atTop, ∀ j, ∃ γ ∈ branches j, (y (ns i) j : ℂ) = γ (t i)) := by
  obtain ⟨q, ns, f, unit, p, hp, hq, hs, hqroot, H, hsplit, -⟩ :=
    zz2v Hroot Q hQ hprimitive x y
      (hx.prodMk_nhds (tendsto_pi_nhds.2 hy : Tendsto y atTop (𝓝 0))) hxyroot
  have hxs := (continuous_fst.tendsto _).comp hs
  have hpos := Nat.pos_of_ne_zero hp
  choose n br t' hn hl hbr ht' _ _ hc using fun j =>
    zz34 (q j) (hq j).2.1 (hq j).2.2.1.ne' (f j)
      (unit j) (H j) p hp (hsplit j) (zz1t
        (q j) (hq j).2.1 (hq j).2.2.1.ne' (H j) p hp) (fun i => x (ns i)) (fun i => y (ns i) j)
      (fun i => hxpos (ns i)) hxs (tendsto_pi_nhds.1 ((continuous_snd.tendsto _).comp hs) j)
      fun i => hqroot i j
  refine ⟨q, ns, f, unit, p, hp, n, br, _, hq, hs, hqroot, H, hsplit,
    fun j => ⟨hn j, hl j, hbr j⟩, fun _ => rfl,
    tendsto_positiveNatRoot hpos (fun i => hxpos (ns i)) hxs,
    positiveNatRoot_parameter hpos fun i => hxpos (ns i), eventually_all.2 fun j => ?_⟩
  filter_upwards [hc j] with i hi
  simpa [ht'] using hi
end CurveSelection.FiniteBranchCoverage
end Math
end
end

-- UniformEquilibrium: MathUE/CurveSelection/Puiseux.lean
section
noncomputable section
open Polynomial
open scoped PowerSeries PowerSeries.WithPiTopology
namespace Math
namespace CurveSelection.Internal.PuiseuxDegree
variable {K : Type*} [Field K]
theorem isRoot_of_isWeierstrassFactorization (g f : K⟦X⟧[X]) (h : K⟦X⟧⟦X⟧)
    (H : (g : K⟦X⟧⟦X⟧).IsWeierstrassFactorization f h) (s : K⟦X⟧) (hs0 : s.constantCoeff = 0)
    (hs : f.IsRoot s) : g.IsRoot s := by
  let : UniformSpace K := ⊥
  have heq := congrArg
    (PowerSeries.aeval (PowerSeries.HasSubst.of_constantCoeff_zero' hs0).hasEval) H.eq_mul
  have hs' : f.eval s = 0 := hs
  rw [map_mul, PowerSeries.aeval_coe, PowerSeries.aeval_coe, aeval_def, aeval_def,
    show f.eval₂ (algebraMap K⟦X⟧ K⟦X⟧) s = 0 by simpa using hs', zero_mul] at heq
  simpa using heq
theorem ramify_comp_X_add_C_constant (p : ℕ) (hp : p ≠ 0) (g : K⟦X⟧[X]) (c : K) :
    ramifyPowerSeriesPolynomial p hp (g.comp (X + C (PowerSeries.C c))) =
      (ramifyPowerSeriesPolynomial p hp g).comp (X + C (PowerSeries.C c)) := by
  unfold ramifyPowerSeriesPolynomial
  rw [Polynomial.map_comp]
  congr 1
  simp [PowerSeries.expand_C]
theorem ramifyIteratedPowerSeries_coe (p : ℕ) (hp : p ≠ 0) (g : K⟦X⟧[X]) :
    ramifyIteratedPowerSeries p hp (g : K⟦X⟧⟦X⟧) =
      (ramifyPowerSeriesPolynomial p hp g : K⟦X⟧⟦X⟧) := by
  simp [ramifyIteratedPowerSeries, ramifyPowerSeriesPolynomial, polynomial_map_coe]
theorem zz45 (g : K⟦X⟧[X]) (_hg : g.Monic) (c : K)
    (hred : ((g.comp (X + C (PowerSeries.C c)) : K⟦X⟧[X]) : K⟦X⟧⟦X⟧).map
      (IsLocalRing.residue K⟦X⟧) ≠ 0)
    (horder_pos : 0 < (((g.comp (X + C (PowerSeries.C c)) : K⟦X⟧[X]) : K⟦X⟧⟦X⟧).map
      (IsLocalRing.residue K⟦X⟧)).order.toNat)
    (horder_lt : (((g.comp (X + C (PowerSeries.C c)) : K⟦X⟧[X]) : K⟦X⟧⟦X⟧).map
      (IsLocalRing.residue K⟦X⟧)).order.toNat < g.natDegree)
    (Hlower : ∀ f : K⟦X⟧[X], f.Monic → 0 < f.natDegree → f.natDegree < g.natDegree →
      ∃ (p : ℕ) (hp : p ≠ 0) (s : K⟦X⟧), (ramifyPowerSeriesPolynomial p hp f).IsRoot s) :
    ∃ (p : ℕ) (hp : p ≠ 0) (s : K⟦X⟧), (ramifyPowerSeriesPolynomial p hp g).IsRoot s := by
  let : IsAdicComplete (IsLocalRing.maximalIdeal K⟦X⟧) K⟦X⟧ := by
    rw [PowerSeries.maximalIdeal_eq_span_X]; infer_instance
  let G : K⟦X⟧[X] := g.comp (X + C (PowerSeries.C c))
  obtain ⟨f, h, H⟩ := PowerSeries.exists_isWeierstrassFactorization (g := (G : K⟦X⟧⟦X⟧)) hred
  have hf := H.natDegree_eq_toNat_order_map
  obtain ⟨p, hp, s, hs⟩ :=
    Hlower f H.isDistinguishedAt.monic (hf.symm ▸ horder_pos) (hf.trans_lt horder_lt)
  have Hram : (ramifyPowerSeriesPolynomial p hp G : K⟦X⟧⟦X⟧).IsWeierstrassFactorization
      (ramifyPowerSeriesPolynomial p hp f) (ramifyIteratedPowerSeries p hp h) := by
    simpa only [← ramifyIteratedPowerSeries_coe] using zz0p H p hp
  have hsG := isRoot_of_isWeierstrassFactorization _ _ _ Hram s
    (zz03
      (zz08 H.isDistinguishedAt p hp) hs) hs
  refine ⟨p, hp, s + PowerSeries.C c, ?_⟩
  rw [show G = g.comp (X + C (PowerSeries.C c)) by rfl, ramify_comp_X_add_C_constant] at hsG
  simpa [IsRoot, eval_comp] using hsG
noncomputable def divByXPow (n : ℕ) (a : K⟦X⟧) : K⟦X⟧ := by
  classical
  exact if h : (PowerSeries.X : PowerSeries K) ^ n ∣ a then Classical.choose h else 0
theorem X_pow_mul_divByXPow (n : ℕ) (a : K⟦X⟧) (h : (PowerSeries.X : K⟦X⟧) ^ n ∣ a) :
    PowerSeries.X ^ n * divByXPow n a = a := by
  rw [divByXPow, dif_pos h]
  exact (Classical.choose_spec h).symm
theorem divByXPow_zero (n : ℕ) : divByXPow n (0 : K⟦X⟧) = 0 :=
  mul_left_cancel₀ (pow_ne_zero n (PowerSeries.X_ne_zero (R := K)))
    (by rw [X_pow_mul_divByXPow n (0 : K⟦X⟧) (dvd_zero _), mul_zero])
theorem X_pow_dvd_of_le_order_toNat (a : K⟦X⟧) (n : ℕ) (h : n ≤ a.order.toNat) :
    (PowerSeries.X : K⟦X⟧) ^ n ∣ a :=
  PowerSeries.X_pow_dvd_iff.2 fun m hm => PowerSeries.coeff_of_lt_order_toNat m (hm.trans_le h)
theorem constantCoeff_divByXPow_ne_zero_of_order (a : K⟦X⟧) (n : ℕ) (ha : a ≠ 0)
    (horder : a.order.toNat = n) : (divByXPow n a).constantCoeff ≠ 0 := by
  have hcoeff := congrArg (PowerSeries.coeff n)
    (X_pow_mul_divByXPow n a (X_pow_dvd_of_le_order_toNat a n horder.ge))
  rw [PowerSeries.coeff_X_pow_mul'] at hcoeff
  simp only [le_refl, ↓reduceIte, Nat.sub_self, PowerSeries.coeff_zero_eq_constantCoeff] at hcoeff
  rw [hcoeff]
  simpa [horder] using PowerSeries.coeff_order ha
theorem zz3j [IsAlgClosed K] (P : K[X]) (hP : P.Monic)
    {k : ℕ} (hk : k < P.natDegree) (hcoeff : P.coeff k ≠ 0) : ∃ c : K, c ≠ 0 ∧ P.IsRoot c := by
  have hsplit : P.Splits := IsAlgClosed.splits P
  by_contra hexists
  have hroots : P.roots = Multiset.replicate P.roots.card 0 := Multiset.eq_replicate_card.mpr
    fun c hc => of_not_not fun hc0 => hexists ⟨c, hc0, (mem_roots hP.ne_zero).mp hc⟩
  have hPpow : P = X ^ P.natDegree := (hsplit.eq_prod_roots_of_monic hP).trans (by
    rw [hroots, ← hsplit.natDegree_eq_card_roots]; simp)
  rw [hPpow, coeff_X_pow, if_neg hk.ne] at hcoeff
  exact hcoeff rfl
theorem exists_newton_slope (f : K⟦X⟧[X]) (d : ℕ) (hlower : ∃ i : ℕ, i < d ∧ f.coeff i ≠ 0) :
    ∃ k : ℕ, k < d ∧ f.coeff k ≠ 0 ∧ ∀ i : ℕ, i < d → f.coeff i ≠ 0 →
      (d - k) * (f.coeff i).order.toNat ≥ (f.coeff k).order.toNat * (d - i) := by
  classical
  obtain ⟨i, hi, hcoeff⟩ := hlower
  obtain ⟨k, hkI, hkmin⟩ := (f.support.filter (fun i => i < d)).exists_min_image
    (fun i => ((f.coeff i).order.toNat : ℚ) / (d - i : ℕ)) ⟨i, by simp [hi, hcoeff]⟩
  rw [Finset.mem_filter, Polynomial.mem_support_iff] at hkI
  refine ⟨k, hkI.2, hkI.1, fun i hi hicoeff => ?_⟩
  have hcross := (div_le_div_iff₀ (by exact_mod_cast Nat.sub_pos_of_lt hkI.2)
    (by exact_mod_cast Nat.sub_pos_of_lt hi)).mp (hkmin i (by simp [hi, hicoeff]))
  have hcrossNat : (f.coeff k).order.toNat * (d - i) ≤ (f.coeff i).order.toNat * (d - k) := by
    exact_mod_cast hcross
  simpa [mul_comm] using hcrossNat
theorem order_toNat_expand (q : ℕ) (hq : q ≠ 0) (a : K⟦X⟧) :
    (PowerSeries.expand q hq a).order.toNat = q * a.order.toNat := by
  rw [PowerSeries.order_expand]; simp [nsmul_eq_mul]
noncomputable def newtonCoefficient (f : K⟦X⟧[X]) (d p q : ℕ) (hq : q ≠ 0) (i : ℕ) : K⟦X⟧ :=
  divByXPow (p * (d - i)) (PowerSeries.expand q hq (f.coeff i))
noncomputable def newtonTransform (f : K⟦X⟧[X]) (d p q : ℕ) (hq : q ≠ 0) : K⟦X⟧[X] :=
  ∑ i ∈ Finset.range (d + 1), Polynomial.monomial i (newtonCoefficient f d p q hq i)
theorem zz1g (f : K⟦X⟧[X]) (d p q : ℕ) (hq : q ≠ 0) {i : ℕ} (hi : i ≤ d) :
    (newtonTransform f d p q hq).coeff i = newtonCoefficient f d p q hq i := by
  classical
  simp only [newtonTransform, finsetSum_coeff, coeff_monomial, Finset.sum_ite_eq',
    Finset.mem_range, Nat.lt_succ_iff, if_pos hi]
theorem coeff_newtonTransform_of_lt (f : K⟦X⟧[X]) (d p q : ℕ) (hq : q ≠ 0) {i : ℕ} (hi : d < i) :
    (newtonTransform f d p q hq).coeff i = 0 := by
  classical
  simp only [newtonTransform, finsetSum_coeff, coeff_monomial, Finset.sum_ite_eq',
    Finset.mem_range, Nat.lt_succ_iff, if_neg (Nat.not_le_of_gt hi)]
private theorem newton_aux (f : K⟦X⟧[X]) (hf : f.Monic) (d p q : ℕ) (hq : q ≠ 0)
    (hdegree : f.natDegree = d) (hdiv : ∀ i : ℕ, i ≤ d →
      (PowerSeries.X : K⟦X⟧) ^ (p * (d - i)) ∣ PowerSeries.expand q hq (f.coeff i)) :
    (newtonTransform f d p q hq).natDegree ≤ d ∧ (newtonTransform f d p q hq).coeff d = 1 := by
  refine ⟨natDegree_le_iff_coeff_eq_zero.2 fun i hi => coeff_newtonTransform_of_lt f d p q hq hi,
    ?_⟩
  have hfd : f.coeff d = 1 := by simpa [hdegree] using hf.coeff_natDegree
  rw [zz1g f d p q hq le_rfl]
  simpa [newtonCoefficient, hfd, PowerSeries.expand_C] using
    X_pow_mul_divByXPow (p * (d - d)) _ (hdiv d le_rfl)
theorem newtonTransform_monic (f : K⟦X⟧[X]) (hf : f.Monic) (d p q : ℕ) (hq : q ≠ 0)
    (hdegree : f.natDegree = d) (hdiv : ∀ i : ℕ, i ≤ d →
      (PowerSeries.X : K⟦X⟧) ^ (p * (d - i)) ∣ PowerSeries.expand q hq (f.coeff i)) :
    (newtonTransform f d p q hq).Monic :=
  (newton_aux f hf d p q hq hdegree hdiv).elim (monic_of_natDegree_le_of_coeff_eq_one d)
theorem C_X_pow_mul_newtonTransform (f : K⟦X⟧[X]) (d p q : ℕ) (hq : q ≠ 0)
    (hdegree : f.natDegree = d) (hdiv : ∀ i : ℕ, i ≤ d →
      (PowerSeries.X : K⟦X⟧) ^ (p * (d - i)) ∣ PowerSeries.expand q hq (f.coeff i)) :
    C (PowerSeries.X ^ (p * d)) * newtonTransform f d p q hq =
      (ramifyPowerSeriesPolynomial q hq f).comp (C (PowerSeries.X ^ p) * X) := by
  refine Polynomial.ext fun i => ?_
  rw [coeff_C_mul, comp_C_mul_X_coeff, ramifyPowerSeriesPolynomial, Polynomial.coeff_map]
  change PowerSeries.X ^ (p * d) * (newtonTransform f d p q hq).coeff i =
    PowerSeries.expand q hq (f.coeff i) * (PowerSeries.X ^ p) ^ i
  by_cases hi : i ≤ d
  · rw [zz1g f d p q hq hi, ← X_pow_mul_divByXPow _ _ (hdiv i hi),
      newtonCoefficient, ← pow_mul, mul_right_comm, ← pow_add, ← mul_add, Nat.sub_add_cancel hi]
  · simp [coeff_newtonTransform_of_lt f d p q hq (by omega : d < i),
      coeff_eq_zero_of_natDegree_lt (by omega : f.natDegree < i)]
theorem nextCoeff_comp_X_add_C_of_monic [IsAlgClosed K] (P : K[X]) (hP : P.Monic) (c : K) :
    (P.comp (X + C c)).nextCoeff = P.nextCoeff + P.natDegree • c := by
  have hsplit : P.Splits := IsAlgClosed.splits P
  have hsum : (P.roots.map (fun x => x - c)).sum = P.roots.sum - P.roots.card • c := by
    induction P.roots using Multiset.induction_on with
    | empty => simp
    | @cons a s ih =>
      simp only [Multiset.map_cons, Multiset.sum_cons, Multiset.card_cons, ih, succ_nsmul]
      abel
  rw [(hsplit.comp_X_add_C c).nextCoeff_eq_neg_sum_roots_of_monic
      (hP.comp (monic_X_add_C c) (by simp)),
    show (P.comp (X + C c)).roots = P.roots.map (fun x => x - c) by
      simpa using roots_comp_C_mul_X_add_C P 1 c isUnit_one,
    hsum, hsplit.nextCoeff_eq_neg_sum_roots_of_monic hP, hsplit.natDegree_eq_card_roots]
  abel
theorem ramifiedRoot_of_newtonTransform (f : K⟦X⟧[X]) (d p q : ℕ) (hq : q ≠ 0)
    (hdegree : f.natDegree = d) (hdiv : ∀ i : ℕ, i ≤ d →
      (PowerSeries.X : K⟦X⟧) ^ (p * (d - i)) ∣ PowerSeries.expand q hq (f.coeff i))
    (r : ℕ) (hr : r ≠ 0) (s : K⟦X⟧)
    (hs : (ramifyPowerSeriesPolynomial r hr (newtonTransform f d p q hq)).IsRoot s) :
    (ramifyPowerSeriesPolynomial (r * q) (r.mul_ne_zero hr hq) f).IsRoot
      (PowerSeries.X ^ (r * p) * s) := by
  have heval := congrArg (eval₂ (PowerSeries.expand r hr).toRingHom s)
    (C_X_pow_mul_newtonTransform f d p q hq hdegree hdiv)
  have hs' : (newtonTransform f d p q hq).eval₂ (PowerSeries.expand r hr).toRingHom s = 0 := by
    simpa [ramifyPowerSeriesPolynomial, IsRoot, Polynomial.eval_map] using hs
  simp only [eval₂_mul, eval₂_C, eval₂_comp, eval₂_X, hs', mul_zero] at heval
  have hscaled : PowerSeries.expand r hr (PowerSeries.X ^ p) * s = PowerSeries.X ^ (r * p) * s := by
    rw [map_pow, PowerSeries.expand_X, pow_mul]
  have hroot : (ramifyPowerSeriesPolynomial r hr (ramifyPowerSeriesPolynomial q hq f)).IsRoot
      (PowerSeries.X ^ (r * p) * s) := by
    rw [IsRoot, ← hscaled]
    simpa [ramifyPowerSeriesPolynomial, Polynomial.eval_map] using heval.symm
  rwa [zz0s] at hroot
theorem nextCoeff_comp_X_add_C_of_monic_powerSeries (P : K⟦X⟧[X]) (hP : P.Monic)
    (hpositive : 0 < P.natDegree) (a : K⟦X⟧) :
    (P.comp (X + C a)).nextCoeff = P.nextCoeff + P.natDegree • a := by
  let d := P.natDegree
  have hd : 0 < d := hpositive
  have hlead : P.coeff d = 1 := hP.coeff_natDegree
  have hchoose : d.choose (d - 1) = d := by
    obtain ⟨e, he⟩ := Nat.exists_eq_succ_of_ne_zero (Nat.ne_of_gt hd)
    rw [he]; simp
  have hhasse : hasseDeriv (d - 1) P = C (P.coeff (d - 1)) + C (d : K⟦X⟧) * X := by
    refine Polynomial.ext fun n => ?_
    rcases n with _ | _ | n
    · simp [hasseDeriv_coeff]
    · simp [hasseDeriv_coeff, Nat.one_add, Nat.sub_add_cancel hd, hlead, hchoose]
    · rw [hasseDeriv_coeff, coeff_eq_zero_of_natDegree_lt
        (by simpa [d] using (by omega : d < (n + 2) + (d - 1)))]
      simp
  have hcomp_degree : (P.comp (X + C a)).natDegree = d := by
    rw [natDegree_comp]; simp [d]
  rw [nextCoeff_of_natDegree_pos (hcomp_degree.symm ▸ hd), hcomp_degree, ← taylor_apply,
    taylor_coeff, hhasse]
  simp [nextCoeff_of_natDegree_pos hpositive, d]
theorem translated_specialFiber_order_drop [IsAlgClosed K] [CharZero K] (G : K⟦X⟧[X])
    (hG : G.Monic) (d : ℕ) (hdegree : G.natDegree = d) (hd : 0 < d) (hnext : G.nextCoeff = 0)
    (c : K) (hc0 : c ≠ 0) (hc : (G.map PowerSeries.constantCoeff).IsRoot c) :
    let T := (((G.comp (X + C (PowerSeries.C c)) : K⟦X⟧[X]) : K⟦X⟧⟦X⟧).map
      (IsLocalRing.residue K⟦X⟧))
    T ≠ 0 ∧ 0 < T.order.toNat ∧ T.order.toNat < d := by
  dsimp only
  let H : K⟦X⟧[X] := G.comp (X + C (PowerSeries.C c))
  let T : PowerSeries (IsLocalRing.ResidueField K⟦X⟧) :=
    (H : K⟦X⟧⟦X⟧).map (IsLocalRing.residue K⟦X⟧)
  change T ≠ 0 ∧ 0 < T.order.toNat ∧ T.order.toNat < d
  have hHdegree : H.natDegree = d := by
    dsimp only [H]; rw [natDegree_comp, hdegree]; simp
  have hTd : PowerSeries.coeff d T = 1 := by
    simp only [T, PowerSeries.coeff_map, Polynomial.coeff_coe]
    rw [show H.coeff d = 1 by simpa [hHdegree] using
      (show H.Monic from hG.comp (monic_X_add_C (PowerSeries.C c)) (by simp)).coeff_natDegree]
    simp
  have hTne : T ≠ 0 := by
    intro h; rw [h, map_zero] at hTd; exact one_ne_zero hTd.symm
  have hmapH : H.map PowerSeries.constantCoeff =
      (G.map PowerSeries.constantCoeff).comp (X + C c) := by
    simp [H, Polynomial.map_comp]
  have hT0 : PowerSeries.coeff 0 T = 0 := by
    simp only [T, PowerSeries.coeff_map, Polynomial.coeff_coe]
    change IsLocalRing.residue K⟦X⟧ (H.coeff 0) = 0
    apply not_ne_iff.mp
    rw [IsLocalRing.residue_ne_zero_iff_isUnit, PowerSeries.isUnit_iff_constantCoeff,
      isUnit_iff_ne_zero, not_not]
    change PowerSeries.constantCoeff (H.coeff 0) = 0
    rw [← Polynomial.coeff_map, hmapH, coeff_zero_eq_eval_zero, eval_comp]
    simpa [IsRoot] using hc
  have hTorder_pos : 0 < T.order.toNat :=
    Nat.pos_of_ne_zero fun hz => PowerSeries.coeff_order hTne (by rwa [hz])
  have hnext_map : (G.map PowerSeries.constantCoeff).nextCoeff = 0 := by
    rw [nextCoeff_map_of_leadingCoeff_ne_zero] <;> simp [hnext, hG.leadingCoeff]
  have hRdegree : (G.map PowerSeries.constantCoeff).natDegree = d := by
    simpa [hdegree] using hG.natDegree_map PowerSeries.constantCoeff
  have htranslated_next :
      ((G.map PowerSeries.constantCoeff).comp (X + C c)).nextCoeff = d • c := by
    rw [nextCoeff_comp_X_add_C_of_monic _ (hG.map PowerSeries.constantCoeff), hnext_map,
      hRdegree, zero_add]
  have htranslated_degree :
      ((G.map PowerSeries.constantCoeff).comp (X + C c)).natDegree = d := by
    rw [natDegree_comp, hRdegree]; simp
  have hTprev : PowerSeries.coeff (d - 1) T ≠ 0 := by
    simp only [T, PowerSeries.coeff_map, Polynomial.coeff_coe]
    rw [IsLocalRing.residue_ne_zero_iff_isUnit, PowerSeries.isUnit_iff_constantCoeff,
      isUnit_iff_ne_zero]
    change PowerSeries.constantCoeff (H.coeff (d - 1)) ≠ 0
    rw [← Polynomial.coeff_map, hmapH]
    intro hzero
    apply (show d • c ≠ 0 by
      simpa [nsmul_eq_mul] using mul_ne_zero (Nat.cast_ne_zero.mpr (Nat.ne_of_gt hd)) hc0)
    rw [← htranslated_next, nextCoeff, htranslated_degree, if_neg (Nat.ne_of_gt hd)]
    exact hzero
  have hle := PowerSeries.order_le (φ := T) (d - 1) hTprev
  rw [← PowerSeries.coe_toNat_order hTne] at hle
  exact ⟨hTne, hTorder_pos, (ENat.natCast_le_natCast.mp hle).trans_lt (Nat.sub_lt hd (by omega))⟩
theorem newtonTransform_natDegree (f : K⟦X⟧[X]) (hf : f.Monic) (d p q : ℕ) (hq : q ≠ 0)
    (hdegree : f.natDegree = d) (hdiv : ∀ i : ℕ, i ≤ d →
      (PowerSeries.X : K⟦X⟧) ^ (p * (d - i)) ∣ PowerSeries.expand q hq (f.coeff i)) :
    (newtonTransform f d p q hq).natDegree = d :=
  have h := newton_aux f hf d p q hq hdegree hdiv
  natDegree_eq_of_le_of_coeff_ne_zero h.1 (by simp [h.2])
theorem newtonTransform_nextCoeff_eq_zero (f : K⟦X⟧[X]) (d p q : ℕ) (hq : q ≠ 0)
    (hdegree : f.natDegree = d) (hd : 0 < d) (hnext : f.nextCoeff = 0)
    (hGdegree : (newtonTransform f d p q hq).natDegree = d) :
    (newtonTransform f d p q hq).nextCoeff = 0 := by
  rw [nextCoeff, hdegree, if_neg (Nat.ne_of_gt hd)] at hnext
  rw [nextCoeff, hGdegree, if_neg (Nat.ne_of_gt hd),
    zz1g f d p q hq (Nat.sub_le d 1)]
  simp [newtonCoefficient, hnext, divByXPow_zero]
theorem exists_ramifiedRoot_of_depressed_monic [IsAlgClosed K] [CharZero K] (f : K⟦X⟧[X])
    (hf : f.Monic) (d : ℕ) (hdegree : f.natDegree = d) (hd : 0 < d) (hnext : f.nextCoeff = 0)
    (Hlower : ∀ g : K⟦X⟧[X], g.Monic → 0 < g.natDegree → g.natDegree < d →
      ∃ (r : ℕ) (hr : r ≠ 0) (s : K⟦X⟧), (ramifyPowerSeriesPolynomial r hr g).IsRoot s) :
    ∃ (r : ℕ) (hr : r ≠ 0) (s : K⟦X⟧), (ramifyPowerSeriesPolynomial r hr f).IsRoot s := by
  classical
  by_cases hlower : ∃ i : ℕ, i < d ∧ f.coeff i ≠ 0
  · obtain ⟨k, hk, hfk, hslope⟩ := exists_newton_slope f d hlower
    let p : ℕ := (f.coeff k).order.toNat
    let q : ℕ := d - k
    have hq : q ≠ 0 := Nat.ne_of_gt (by simpa [q] using Nat.sub_pos_of_lt hk)
    have hdiv : ∀ i : ℕ, i ≤ d →
        (PowerSeries.X : K⟦X⟧) ^ (p * (d - i)) ∣ PowerSeries.expand q hq (f.coeff i) := by
      intro i hi
      by_cases hid : i = d
      · subst i; simp
      by_cases hfi : f.coeff i = 0
      · simp [hfi]
      apply X_pow_dvd_of_le_order_toNat
      rw [order_toNat_expand q hq]
      simpa [p, q] using hslope i (lt_of_le_of_ne hi hid) hfi
    let G : K⟦X⟧[X] := newtonTransform f d p q hq
    have hGmonic : G.Monic := newtonTransform_monic f hf d p q hq hdegree hdiv
    have hGdegree : G.natDegree = d := newtonTransform_natDegree f hf d p q hq hdegree hdiv
    have hexpandk : PowerSeries.expand q hq (f.coeff k) ≠ 0 := by
      intro hzero
      have hcoeff := congrArg (PowerSeries.coeff (q * (f.coeff k).order.toNat)) hzero
      rw [PowerSeries.coeff_expand_mul] at hcoeff
      exact PowerSeries.coeff_order hfk hcoeff
    have hGcoeffk : PowerSeries.constantCoeff (G.coeff k) ≠ 0 := by
      dsimp only [G]
      rw [zz1g f d p q hq hk.le]
      exact constantCoeff_divByXPow_ne_zero_of_order _ (p * (d - k)) hexpandk
        (by rw [order_toNat_expand q hq]; simp [p, q, mul_comm])
    have hRdegree : (G.map PowerSeries.constantCoeff).natDegree = d := by
      simpa [hGdegree] using hGmonic.natDegree_map PowerSeries.constantCoeff
    obtain ⟨c, hc0, hc⟩ := zz3j _
      (hGmonic.map PowerSeries.constantCoeff) (k := k) (by simpa [hRdegree] using hk)
      (by simpa using hGcoeffk)
    obtain ⟨hred, horder_pos, horder_lt⟩ := translated_specialFiber_order_drop G hGmonic d
      hGdegree hd (newtonTransform_nextCoeff_eq_zero f d p q hq hdegree hd hnext hGdegree) c hc0 hc
    obtain ⟨r, hr, s, hs⟩ := zz45 G hGmonic c hred
      horder_pos (by simpa [hGdegree] using horder_lt)
      fun g hg hgpos hglt => Hlower g hg hgpos (by simpa [hGdegree] using hglt)
    exact ⟨r * q, r.mul_ne_zero hr hq, _,
      ramifiedRoot_of_newtonTransform f d p q hq hdegree hdiv r hr s hs⟩
  · push Not at hlower
    refine ⟨1, one_ne_zero, 0, ?_⟩
    rw [IsRoot, ← coeff_zero_eq_eval_zero]
    simp [ramifyPowerSeriesPolynomial, hlower 0 hd]
theorem ramify_comp_X_add_C (r : ℕ) (hr : r ≠ 0) (f : K⟦X⟧[X]) (a : K⟦X⟧) :
    ramifyPowerSeriesPolynomial r hr (f.comp (X + C a)) =
      (ramifyPowerSeriesPolynomial r hr f).comp (X + C (PowerSeries.expand r hr a)) := by
  unfold ramifyPowerSeriesPolynomial
  rw [Polynomial.map_comp]
  congr 1
  simp
theorem nsmul_depressShift [CharZero K] (d : ℕ) (hd : 0 < d) (b : K⟦X⟧) :
    d • (-PowerSeries.C ((d : K)⁻¹) * b) = -b := by
  rw [nsmul_eq_mul]
  change PowerSeries.C (d : K) * (-PowerSeries.C ((d : K)⁻¹) * b) = -b
  calc _ = -PowerSeries.C ((d : K) * (d : K)⁻¹) * b := by rw [map_mul]; ring
    _ = -b := by rw [mul_inv_cancel₀ (Nat.cast_ne_zero.mpr (Nat.ne_of_gt hd))]; simp
theorem hasRamifiedRootProperty_algClosed [IsAlgClosed K] [CharZero K] :
    HasRamifiedRootProperty K := by
  intro f hf hpositive
  generalize hdegree : f.natDegree = d
  induction d using Nat.strong_induction_on generalizing f with
  | h d ih =>
    have hd : 0 < d := by simpa [← hdegree] using hpositive
    let a : K⟦X⟧ := -PowerSeries.C ((d : K)⁻¹) * f.nextCoeff
    obtain ⟨r, hr, s, hs⟩ := exists_ramifiedRoot_of_depressed_monic (f.comp (X + C a))
      (hf.comp (monic_X_add_C a) (by simp)) d (by rw [natDegree_comp, hdegree]; simp) hd
      (by
        rw [nextCoeff_comp_X_add_C_of_monic_powerSeries f hf hpositive a, hdegree,
          show d • a = -f.nextCoeff by simpa [a] using nsmul_depressShift d hd f.nextCoeff]
        simp)
      fun g hg hgpos hglt => ih g.natDegree hglt g hg hgpos rfl
    refine ⟨r, hr, s + PowerSeries.expand r hr a, ?_⟩
    rw [ramify_comp_X_add_C] at hs
    simpa [IsRoot, eval_comp] using hs
end CurveSelection.Internal.PuiseuxDegree
end Math
end
end

-- UniformEquilibrium: MathUE/CurveSelection/AlgebraicApproach.lean
section
noncomputable section
open Filter Polynomial Set Topology
open Math.PolynomialSignCell
namespace Math
namespace CurveSelection.AlgebraicApproach
open CurveSelection.Internal.AlgebraicReduction CurveSelection.Internal.AnalyticSign
open CurveSelection.Internal.Convergence CurveSelection.FiniteBranchCoverage
theorem eventually_centered_primPart_isRoot {J : Type*} [Finite J]
    (relation : J → Polynomial (Polynomial ℝ)) (hrelation : ∀ j, relation j ≠ 0) (lam : ℕ → ℝ)
    (hlam_pos : ∀ n, 0 < lam n) (hlam : Tendsto lam atTop (𝓝 0)) (y : ℕ → J → ℝ)
    (center : J → ℝ) (hroot : ∀ n j, bivEval (relation j) (lam n) (y n j) = 0) :
    ∀ᶠ n in atTop, ∀ j, bivEval (translateBivPolynomialValue (relation j) (center j)).primPart
      (lam n) (y n j - center j) = 0 := by
  refine eventually_all.2 fun j => ?_
  obtain ⟨ρ, hρ, hc⟩ := exists_interval_content_eval_ne_zero _
    ((comp_X_add_C_ne_zero_iff (t := C (center j))).2 (hrelation j))
  filter_upwards [hlam.eventually (Iio_mem_nhds hρ)] with n hn
  exact bivEval_primPart_eq_zero _ (hc (lam n) ⟨hlam_pos n, hn⟩)
    (by simpa [bivEval_translateBivPolynomialValue] using hroot n j)
theorem zz29 {I σ : Type*} [Finite I]
    [Fintype σ] (P : I → MvPolynomial σ ℝ) (τ : SignPattern I) (parameter : σ)
    (x₀ : Assignment σ) (hparameter : x₀ parameter = 0) (x : ℕ → Assignment σ)
    (relation : {j : σ // j ≠ parameter} → Polynomial (Polynomial ℝ))
    (hxcell : ∀ i, x i ∈ signCell P τ) (hxpos : ∀ i, 0 < x i parameter)
    (hxlim : Tendsto x atTop (𝓝 x₀)) (hrelation : ∀ j, relation j ≠ 0)
    (hrelationRoot : ∀ i j, bivEval (relation j) (x i parameter) (x i j.1) = 0) :
    HasAnalyticPowerCurveAt (signCell P τ) (ContinuousLinearMap.proj parameter) x₀ := by
  classical
  let Q : {j : σ // j ≠ parameter} → Polynomial (Polynomial ℝ) := fun j =>
    (translateBivPolynomialValue (relation j) (x₀ j.1)).primPart
  obtain ⟨N, hN⟩ := eventually_atTop.1 (eventually_centered_primPart_isRoot relation hrelation _
    hxpos (by simpa [hparameter] using tendsto_pi_nhds.1 hxlim parameter) (fun i j => x i j.1)
    (fun j => x₀ j.1) hrelationRoot)
  have hs := tendsto_pi_nhds.1 (hxlim.comp (tendsto_add_atTop_nat N))
  obtain ⟨_, ns, _, _, p, hp, _, br, t, -, -, -, -, -, hbr, -, ht, htPow, hcov⟩ :=
    zz1j
      CurveSelection.Internal.PuiseuxDegree.hasRamifiedRootProperty_algClosed Q
      (fun _ => primPart_ne_zero _) (fun _ => isPrimitive_primPart _)
      (fun i => x (i + N) parameter) (fun i j => x (i + N) j.1 - x₀ j.1) (fun i => hxpos (i + N))
      (by simpa [hparameter] using hs parameter)
      (fun j => by simpa using (hs j.1).sub_const (x₀ j.1))
      fun i j => hN (i + N) (Nat.le_add_left N i) j
  let B : σ → List (ℂ → ℂ) := fun v => if hv : v = parameter then [fun z => z ^ p]
    else (br ⟨v, hv⟩).map fun γ z => (x₀ v : ℂ) + γ z
  have hB : ∀ v, ∀ γ ∈ B v, AnalyticAt ℂ γ 0 ∧ (γ 0).re = x₀ v := by
    intro v γ hγ
    by_cases hv : v = parameter
    · subst v
      obtain rfl : γ = fun z => z ^ p := by simpa [B] using hγ
      exact ⟨analyticAt_id.pow p, by simp [hp, hparameter]⟩
    · have : γ ∈ (br ⟨v, hv⟩).map fun b z => (x₀ v : ℂ) + b z := by simpa [B, hv] using hγ
      obtain ⟨b, hb, rfl⟩ := List.mem_map.1 this
      have := (hbr ⟨v, hv⟩).2.2 b hb
      exact ⟨analyticAt_const.add this.1, by simp [this.2.1]⟩
  obtain ⟨M, hM⟩ := eventually_atTop.1 hcov
  refine zz1r P τ _ x₀ p
    (Nat.pos_of_ne_zero hp) (fun v (k : Fin (B v).length) => (B v).get k)
    (fun v k => (hB v _ (List.get_mem _ k)).1) (fun v k => (hB v _ (List.get_mem _ k)).2)
    (fun k r => ?_) (fun i => x (ns (i + M) + N)) (fun i => t (i + M)) (fun i => hxcell _)
    (ht.comp (tendsto_add_atTop_nat M)) fun i v => ?_
  · have : (B parameter).get (k parameter) = fun z => z ^ p := List.mem_singleton.1 (by simp [B])
    show ((B parameter).get (k parameter) r).re = r ^ p
    rw [this]
    show (↑r ^ p : ℂ).re = r ^ p
    rw [← Complex.ofReal_pow, Complex.ofReal_re]
  · have : ∃ γ ∈ B v, (γ (t (i + M))).re = x (ns (i + M) + N) v := by
      by_cases hv : v = parameter
      · subst v
        refine ⟨fun z => z ^ p, by simp [B], ?_⟩
        show (↑(t (i + M)) ^ p : ℂ).re = _
        rw [← Complex.ofReal_pow, Complex.ofReal_re]
        exact htPow (i + M)
      · obtain ⟨γ, hγ, h⟩ := hM (i + M) (Nat.le_add_left _ _) ⟨v, hv⟩
        refine ⟨fun z => (x₀ v : ℂ) + γ z, ?_, by simp [← h]⟩
        simp only [B, dif_neg hv]
        exact List.mem_map_of_mem hγ
    exact List.exists_mem_iff_get.1 this
end CurveSelection.AlgebraicApproach
end Math
end
end

-- UniformEquilibrium: MathUE/CurveSelection/Projection.lean
section
noncomputable section
open Set
namespace Math
namespace CurveSelection.Projection
theorem HasAnalyticPowerCurveAt.project_to_positiveCoordinateArc {E F : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E] [NormedAddCommGroup F] [NormedSpace ℝ F] {A : Set E}
    {B : Set F} {sourceCoordinate : E →L[ℝ] ℝ} {source₀ : E} {target₀ : F}
    (hcurve : HasAnalyticPowerCurveAt A sourceCoordinate source₀) (projection : E →L[ℝ] F)
    (coordinate : F →L[ℝ] ℝ) (hendpoint : projection source₀ = target₀)
    (hcoordinate₀ : coordinate target₀ = 0)
    (hproject : ∀ z ∈ A, projection z ∈ B ∧ 0 < coordinate (projection z)) :
    HasPositiveCoordinateAnalyticArcAt B coordinate target₀ := by
  obtain ⟨_, γ, η, _, hη, hγ, hγ₀, hmem⟩ := hcurve
  exact ⟨fun t => projection (γ t), η, hη, (projection.analyticAt (γ 0)).comp hγ,
    by simp [hγ₀, hendpoint], hcoordinate₀, fun t ht => hproject (γ t) (hmem t ht).1⟩
end CurveSelection.Projection
end Math
end
end

-- UniformEquilibrium: MathUE/CurveSelection/LexSelection.lean
section
noncomputable section
open Set
namespace Math
namespace CurveSelection.LexSelection
theorem exists_lexMinOn {E : Type*} [TopologicalSpace E] (S : Set E) (hS : IsCompact S)
    (hne : S.Nonempty) (n : ℕ) (c : Fin n → E → ℝ) (hc : ∀ i, Continuous (c i)) :
    ∃ y ∈ S, ∀ (k : Fin n) (z : E), z ∈ S → (∀ j : Fin n, j < k → c j z = c j y) →
      c k y ≤ c k z := by
  induction n generalizing S with
  | zero =>
    obtain ⟨y, hy⟩ := hne
    exact ⟨y, hy, fun k => Fin.elim0 k⟩
  | succ n ih =>
    obtain ⟨y₀, hy₀S, hy₀⟩ := hS.exists_isMinOn hne (hc 0).continuousOn
    rw [isMinOn_iff] at hy₀
    let T : Set E := S ∩ {x : E | c 0 x = c 0 y₀}
    obtain ⟨y, hyT, hy⟩ := ih T (hS.inter_right (isClosed_eq (hc 0) continuous_const))
      ⟨y₀, hy₀S, rfl⟩ (fun j => c j.succ) (fun j => hc j.succ)
    have hyT' : y ∈ S ∩ {x : E | c 0 x = c 0 y₀} := by simpa [T] using hyT
    refine ⟨y, hyT.1, fun k z hz => ?_⟩
    refine Fin.cases (fun _ => hyT'.2.trans_le (hy₀ z hz)) (fun k' hprefix => ?_) k
    exact hy k' z ⟨hz, (hprefix 0 (by simp)).trans hyT'.2⟩ fun j hj =>
      hprefix j.succ (by simpa using hj)
theorem exists_lexMinOn_maximizers {E : Type*} [TopologicalSpace E] (S : Set E)
    (hS : IsCompact S) (hne : S.Nonempty) (score : E → ℝ) (hscore : Continuous score) (n : ℕ)
    (c : Fin n → E → ℝ) (hc : ∀ i, Continuous (c i)) :
    ∃ y ∈ S, (∀ z : E, z ∈ S → score z ≤ score y) ∧
      (∀ (k : Fin n) (z : E), z ∈ S → score z = score y →
        (∀ j : Fin n, j < k → c j z = c j y) → c k y ≤ c k z) := by
  obtain ⟨y₀, hy₀S, hy₀⟩ := hS.exists_isMaxOn hne hscore.continuousOn
  rw [isMaxOn_iff] at hy₀
  let T : Set E := S ∩ {x : E | score x = score y₀}
  obtain ⟨y, hyT, hy⟩ := exists_lexMinOn T (hS.inter_right (isClosed_eq hscore continuous_const))
    ⟨y₀, hy₀S, rfl⟩ n c hc
  refine ⟨y, hyT.1, fun z hz => ?_, fun k z hz hscore_eq hprefix =>
    hy k z ⟨hz, hscore_eq.trans hyT.2⟩ hprefix⟩
  rw [hyT.2]
  exact hy₀ z hz
theorem zz27 {E : Type*} [TopologicalSpace E]
    (S : Set E) (hS : IsCompact S) (score : E → ℝ) (hscore : Continuous score) (n : ℕ)
    (c : Fin n → E → ℝ) (hc : ∀ i, Continuous (c i)) {w : E} (hwS : w ∈ S) (hw : score w ≠ 0) :
    ∃ y ∈ S, score y ≠ 0 ∧ (∀ z : E, z ∈ S → score z ^ 2 ≤ score y ^ 2) ∧
      (∀ (k : Fin n) (z : E), z ∈ S → score z ^ 2 = score y ^ 2 →
        (∀ j : Fin n, j < k → c j z = c j y) → c k y ≤ c k z) := by
  obtain ⟨y, hyS, hymax, hylex⟩ :=
    exists_lexMinOn_maximizers S hS ⟨w, hwS⟩ (fun x => score x ^ 2) (hscore.pow 2) n c hc
  refine ⟨y, hyS, fun hy => hw ?_, hymax, hylex⟩
  have hle := hymax w hwS
  rw [hy] at hle
  nlinarith [sq_nonneg (score w)]
end CurveSelection.LexSelection
end Math
end
end

-- UniformEquilibrium: MathUE/CurveSelection/SquareLift.lean
section
noncomputable section
open Filter Set Topology
open Math.PolynomialSignCell
namespace Math
namespace CurveSelection.Internal.SquareLift
open MvPolynomial
variable {ι σ : Type*}
def withPositiveCoordinatePolynomial (P : ι → MvPolynomial σ ℝ) (parameter : σ) :
    Option ι → MvPolynomial σ ℝ
  | none => MvPolynomial.X parameter
  | some i => P i
def withPositiveCoordinateSignPattern (τ : SignPattern ι) : SignPattern (Option ι)
  | none => 1
  | some i => τ i
theorem zz1n (P : ι → MvPolynomial σ ℝ) (τ : SignPattern ι)
    (parameter : σ) : signCell (withPositiveCoordinatePolynomial P parameter)
      (withPositiveCoordinateSignPattern τ) = signCell P τ ∩ {x | 0 < x parameter} := by
  ext x
  simp [funext_iff, Option.forall, polynomialSignPattern, withPositiveCoordinatePolynomial,
    withPositiveCoordinateSignPattern, and_comm, sign_eq_one_iff]
def squareLiftPolynomial (P : ι → MvPolynomial σ ℝ) (τ : SignPattern ι) (i : ι) :
    MvPolynomial (σ ⊕ ι) ℝ :=
  match τ i with
  | .neg => (P i).rename Sum.inl + MvPolynomial.X (Sum.inr i) ^ 2
  | .zero => (P i).rename Sum.inl
  | .pos => (P i).rename Sum.inl - MvPolynomial.X (Sum.inr i) ^ 2
def squareSlack (P : ι → MvPolynomial σ ℝ) (τ : SignPattern ι) (x : Assignment σ) (i : ι) : ℝ :=
  match τ i with
  | .neg => Real.sqrt (-MvPolynomial.eval x (P i))
  | .zero => 0
  | .pos => Real.sqrt (MvPolynomial.eval x (P i))
def squareLift (P : ι → MvPolynomial σ ℝ) (τ : SignPattern ι) (x : Assignment σ) :
    Assignment (σ ⊕ ι) :=
  Sum.elim x (squareSlack P τ x)
@[simp]
theorem squareLift_inl (P : ι → MvPolynomial σ ℝ) (τ : SignPattern ι) (x : Assignment σ) (v : σ) :
    squareLift P τ x (Sum.inl v) = x v :=
  rfl
@[simp]
theorem squareLift_inr (P : ι → MvPolynomial σ ℝ) (τ : SignPattern ι) (x : Assignment σ) (i : ι) :
    squareLift P τ x (Sum.inr i) = squareSlack P τ x i :=
  rfl
theorem continuous_squareSlack (P : ι → MvPolynomial σ ℝ) (τ : SignPattern ι) (i : ι) :
    Continuous (fun x : Assignment σ => squareSlack P τ x i) := by
  cases h : τ i <;> simp only [squareSlack, h]
  exacts [continuous_const, Real.continuous_sqrt.comp (continuous_eval _).neg,
    Real.continuous_sqrt.comp (continuous_eval _)]
theorem continuous_squareLift (P : ι → MvPolynomial σ ℝ) (τ : SignPattern ι) :
    Continuous (squareLift P τ) :=
  continuous_pi fun v => by cases v; exacts [continuous_apply _, continuous_squareSlack P τ _]
def squaredRadius [Fintype σ]
    (x₀ x : Assignment σ) : ℝ :=
  ∑ v : σ, (x v - x₀ v) ^ 2
theorem zz26 [Fintype σ] (x₀ : Assignment σ) :
    Continuous (squaredRadius x₀) := by
  unfold squaredRadius; fun_prop
@[simp]
theorem squaredRadius_self [Fintype σ] (x₀ : Assignment σ) : squaredRadius x₀ x₀ = 0 := by
  simp [squaredRadius]
theorem squaredRadius_pos [Fintype σ] {x₀ x : Assignment σ} (hne : x ≠ x₀) :
    0 < squaredRadius x₀ x :=
  let ⟨v, hv⟩ := Function.ne_iff.mp hne
  Finset.sum_pos' (fun _ _ => sq_nonneg _)
    ⟨v, Finset.mem_univ v, sq_pos_of_ne_zero (sub_ne_zero.2 hv)⟩
def parameterizedLiftAssignment
    (r : ℝ) (y : Assignment (σ ⊕ ι)) :
    Assignment (Option (σ ⊕ ι))
  | none => r
  | some v => y v
@[simp]
theorem parameterizedLiftAssignment_none (r : ℝ) (y : Assignment (σ ⊕ ι)) :
    parameterizedLiftAssignment r y none = r :=
  rfl
@[simp]
theorem parameterizedLiftAssignment_some (r : ℝ) (y : Assignment (σ ⊕ ι)) (v : σ ⊕ ι) :
    parameterizedLiftAssignment r y (some v) = y v :=
  rfl
def liftedSquaredRadiusPolynomial [Fintype σ] : (x₀ : Assignment σ) →
    MvPolynomial (Option (σ ⊕ ι)) ℝ :=
  fun x₀ => ∑ v : σ, (MvPolynomial.X (some (Sum.inl v)) - MvPolynomial.C (x₀ v)) ^ 2
@[simp]
theorem eval_liftedSquaredRadiusPolynomial [Fintype σ] (x₀ : Assignment σ) (r : ℝ)
    (y : Assignment (σ ⊕ ι)) : eval (parameterizedLiftAssignment r y)
      (liftedSquaredRadiusPolynomial (ι := ι) x₀) = squaredRadius x₀ (fun v => y (Sum.inl v)) := by
  simp [liftedSquaredRadiusPolynomial, squaredRadius]
def squaredRadiusParameterEquation [Fintype σ] (x₀ : Assignment σ) :
    MvPolynomial (Option (σ ⊕ ι)) ℝ :=
  liftedSquaredRadiusPolynomial (ι := ι) x₀ - MvPolynomial.X none
@[simp]
theorem eval_squaredRadiusParameterEquation [Fintype σ] (x₀ : Assignment σ) (r : ℝ)
    (y : Assignment (σ ⊕ ι)) : eval (parameterizedLiftAssignment r y)
      (squaredRadiusParameterEquation (ι := ι) x₀) =
        squaredRadius x₀ (fun v => y (Sum.inl v)) - r := by
  simp [squaredRadiusParameterEquation]
theorem isCompact_squaredRadius_level [Fintype σ] (x₀ : Assignment σ) (r : ℝ) :
    IsCompact {x | squaredRadius x₀ x = r} := by
  refine Metric.isCompact_of_isClosed_isBounded
    (isClosed_eq (zz26 x₀) continuous_const)
    ((Metric.isBounded_closedBall (x := x₀) (r := √r)).subset fun x hx => ?_)
  rw [Metric.mem_closedBall, dist_pi_le_iff (Real.sqrt_nonneg _)]
  exact fun v => (Real.dist_eq _ _).trans_le (Real.abs_le_sqrt ((Finset.single_le_sum
    (fun u _ => sq_nonneg (x u - x₀ u)) (Finset.mem_univ v)).trans_eq hx))
theorem zz3h (P : ι → MvPolynomial σ ℝ) (τ : SignPattern ι)
    {x : Assignment σ} (hx : x ∈ signCell P τ) (i : ι) :
    eval (squareLift P τ x) (squareLiftPolynomial P τ i) = 0 := by
  have h := congrFun hx i
  cases hτ : τ i <;> rw [hτ] at h
  · simpa [squareLiftPolynomial, hτ, eval_rename, Function.comp_def] using sign_eq_zero_iff.1 h
  · simp [squareLiftPolynomial, squareSlack, hτ, eval_rename, Function.comp_def,
      Real.sq_sqrt (neg_nonneg.2 (sign_eq_neg_one_iff.1 h).le)]
  · simp [squareLiftPolynomial, squareSlack, hτ, eval_rename, Function.comp_def,
      Real.sq_sqrt (sign_eq_one_iff.1 h).le]
theorem squareSlack_pos_of_ne_zero (P : ι → MvPolynomial σ ℝ) (τ : SignPattern ι)
    {x : Assignment σ} (hx : x ∈ signCell P τ) (i : ι) (hi : τ i ≠ 0) :
    0 < squareSlack P τ x i := by
  have h := congrFun hx i
  cases hτ : τ i
  · exact (hi hτ).elim
  · simpa [squareSlack, hτ] using sign_eq_neg_one_iff.1 (h.trans hτ)
  · simpa [squareSlack, hτ] using sign_eq_one_iff.1 (h.trans hτ)
def strictSlackProduct [Fintype ι]
    (τ : SignPattern ι) (y : Assignment (σ ⊕ ι)) : ℝ := by
  classical
  exact ∏ i : {i : ι // τ i ≠ 0}, y (Sum.inr i.1)
theorem continuous_strictSlackProduct [Fintype ι] (τ : SignPattern ι) :
    Continuous (strictSlackProduct (σ := σ) τ) := by
  unfold strictSlackProduct; fun_prop
theorem strictSlackProduct_squareLift_ne_zero [Fintype ι] (P : ι → MvPolynomial σ ℝ)
    (τ : SignPattern ι) {x : Assignment σ} (hx : x ∈ signCell P τ) :
    strictSlackProduct τ (squareLift P τ x) ≠ 0 := by
  unfold strictSlackProduct
  exact ne_of_gt (Finset.prod_pos fun i _ => squareSlack_pos_of_ne_zero P τ hx i.1 i.2)
abbrev ParameterizedSquareLiftEquation
    (τ : SignPattern ι) :=
  ι ⊕ ({i : ι // τ i = 0} ⊕ Unit)
def parameterizedSquareLiftPolynomial [Fintype σ] (P : ι → MvPolynomial σ ℝ) (τ : SignPattern ι)
    (x₀ : Assignment σ) : ParameterizedSquareLiftEquation τ → MvPolynomial (Option (σ ⊕ ι)) ℝ
  | .inl i => (squareLiftPolynomial P τ i).rename some
  | .inr (.inl i) => MvPolynomial.X (some (Sum.inr i.1))
  | .inr (.inr ()) => squaredRadiusParameterEquation (ι := ι) x₀
def parameterizedStrictScorePolynomial [Fintype ι] (τ : SignPattern ι) :
    MvPolynomial (Option (σ ⊕ ι)) ℝ := by
  classical
  exact (∏ i : {i : ι // τ i ≠ 0}, MvPolynomial.X (some (Sum.inr i.1))) ^ 2
@[simp]
theorem eval_parameterizedStrictScorePolynomial [Fintype ι] (τ : SignPattern ι) (r : ℝ)
    (y : Assignment (σ ⊕ ι)) : eval (parameterizedLiftAssignment r y)
      (parameterizedStrictScorePolynomial (σ := σ) τ) = strictSlackProduct τ y ^ 2 := by
  classical
  simp [parameterizedStrictScorePolynomial, strictSlackProduct]
def enumeratedLiftCoordinate [Fintype σ] [Fintype ι] (k : Fin (Fintype.card (σ ⊕ ι)))
    (y : Assignment (σ ⊕ ι)) : ℝ :=
  y ((Fintype.equivFin (σ ⊕ ι)).symm k)
theorem continuous_enumeratedLiftCoordinate [Fintype σ] [Fintype ι]
    (k : Fin (Fintype.card (σ ⊕ ι))) :
    Continuous (enumeratedLiftCoordinate (σ := σ) (ι := ι) k) :=
  continuous_apply _
def triangularLexObjectivePolynomial [Fintype σ] [Fintype ι] (τ : SignPattern ι) :
    Fin (Fintype.card (σ ⊕ ι) + 1) → MvPolynomial (Option (σ ⊕ ι)) ℝ :=
  Fin.cases (parameterizedStrictScorePolynomial (σ := σ) τ)
    (fun k => MvPolynomial.X (some ((Fintype.equivFin (σ ⊕ ι)).symm k)))
@[simp]
theorem eval_triangularLexObjectivePolynomial_zero [Fintype σ] [Fintype ι] (τ : SignPattern ι)
    (r : ℝ) (y : Assignment (σ ⊕ ι)) : eval (parameterizedLiftAssignment r y)
      (triangularLexObjectivePolynomial τ 0) = strictSlackProduct τ y ^ 2 := by
  simp [triangularLexObjectivePolynomial]
@[simp]
theorem eval_triangularLexObjectivePolynomial_succ [Fintype σ] [Fintype ι] (τ : SignPattern ι)
    (r : ℝ) (y : Assignment (σ ⊕ ι)) (k : Fin (Fintype.card (σ ⊕ ι))) :
    eval (parameterizedLiftAssignment r y) (triangularLexObjectivePolynomial τ k.succ) =
      enumeratedLiftCoordinate k y := by
  simp [triangularLexObjectivePolynomial, enumeratedLiftCoordinate]
theorem zz3w [Fintype σ] (P : ι → MvPolynomial σ ℝ)
    (τ : SignPattern ι) (x₀ : Assignment σ) {x : Assignment σ} (hx : x ∈ signCell P τ) :
    ∀ e, eval (parameterizedLiftAssignment (squaredRadius x₀ x) (squareLift P τ x))
      (parameterizedSquareLiftPolynomial P τ x₀ e) = 0 := by
  rintro (i | i | ⟨⟩)
  · simpa [parameterizedSquareLiftPolynomial, eval_rename, Function.comp_def] using
      zz3h P τ hx i
  · simp [parameterizedSquareLiftPolynomial, squareLift, squareSlack, i.2]
  · simp [parameterizedSquareLiftPolynomial]
theorem zz04 [Fintype ι]
    (P : ι → MvPolynomial σ ℝ) (τ : SignPattern ι) {y : Assignment (σ ⊕ ι)}
    (hequation : ∀ i, eval y (squareLiftPolynomial P τ i) = 0)
    (hstrict : strictSlackProduct τ y ≠ 0) : (fun v => y (Sum.inl v)) ∈ signCell P τ := by
  classical
  have hs i (hi : τ i ≠ 0) : 0 < y (Sum.inr i) ^ 2 :=
    sq_pos_of_ne_zero (Finset.prod_ne_zero_iff.mp hstrict ⟨i, hi⟩ (Finset.mem_univ _))
  funext i
  have h := hequation i
  change SignType.sign (eval (fun v => y (Sum.inl v)) (P i)) = τ i
  cases hτ : τ i
  · exact sign_eq_zero_iff.2 (by
      simpa [squareLiftPolynomial, hτ, eval_rename, Function.comp_def] using h)
  · have : eval (fun v => y (Sum.inl v)) (P i) + y (Sum.inr i) ^ 2 = 0 := by
      simpa [squareLiftPolynomial, hτ, eval_rename, Function.comp_def] using h
    exact sign_eq_neg_one_iff.2 (by linarith [hs i (by simp [hτ])])
  · have : eval (fun v => y (Sum.inl v)) (P i) - y (Sum.inr i) ^ 2 = 0 := by
      simpa [squareLiftPolynomial, hτ, eval_rename, Function.comp_def] using h
    exact sign_eq_one_iff.2 (by linarith [hs i (by simp [hτ])])
theorem exists_strictAnti_squaredRadius_subsequence [Fintype σ] (x : ℕ → Assignment σ)
    (x₀ : Assignment σ) (hne : ∀ m, x m ≠ x₀) (hxlim : Tendsto x atTop (𝓝 x₀)) :
    ∃ (z : ℕ → Assignment σ), (∀ m, z m ∈ Set.range x) ∧
      StrictAnti (fun m => squaredRadius x₀ (z m)) ∧ Tendsto z atTop (𝓝 x₀) := by
  let a m := squaredRadius x₀ (x m)
  have ha m : 0 < a m := squaredRadius_pos (hne m)
  have hlim : Tendsto a atTop (𝓝 0) := by
    simpa [a, Function.comp_def] using ((zz26 x₀).tendsto x₀).comp hxlim
  obtain ⟨u, hu, -, -, hmem⟩ := (IsGLB.range_of_tendsto (fun m => (ha m).le) hlim)
    |>.exists_seq_strictAnti_tendsto_of_notMem (by rintro ⟨m, hm⟩; exact (ha m).ne' hm)
      ⟨a 0, mem_range_self 0⟩
  choose φ hφ using hmem
  have hφi : Function.Injective φ := fun m n h => hu.injective (by rw [← hφ m, ← hφ n, h])
  refine ⟨x ∘ φ, fun m => ⟨φ m, rfl⟩, fun m n h => ?_, hxlim.comp hφi.nat_tendsto_atTop⟩
  change a (φ n) < a (φ m)
  rw [hφ, hφ]
  exact hu h
def liftedCellSquaredRadiusClosure [Fintype σ] [Fintype ι] (P : ι → MvPolynomial σ ℝ)
    (τ : SignPattern ι) (x₀ : Assignment σ) (r : ℝ) : Set (Assignment (σ ⊕ ι)) :=
  closure (squareLift P τ '' (signCell P τ ∩ {x | squaredRadius x₀ x = r}))
theorem isCompact_liftedCellSquaredRadiusClosure [Fintype σ] [Fintype ι] (P : ι → MvPolynomial σ ℝ)
    (τ : SignPattern ι) (x₀ : Assignment σ) (r : ℝ) :
    IsCompact (liftedCellSquaredRadiusClosure P τ x₀ r) :=
  have hK := (isCompact_squaredRadius_level x₀ r).image (continuous_squareLift P τ)
  hK.of_isClosed_subset isClosed_closure
    (closure_minimal (image_mono inter_subset_right) hK.isClosed)
theorem zz3m [Fintype σ] [Fintype ι]
    (P : ι → MvPolynomial σ ℝ) (τ : SignPattern ι) (x₀ : Assignment σ) (r : ℝ)
    {y : Assignment (σ ⊕ ι)} (hy : y ∈ liftedCellSquaredRadiusClosure P τ x₀ r) :
    ∀ i, eval y (squareLiftPolynomial P τ i) = 0 := fun i =>
  closure_minimal (t := {z | eval z (squareLiftPolynomial P τ i) = 0})
    (by rintro _ ⟨x, hx, rfl⟩; exact zz3h P τ hx.1 i)
    (isClosed_eq (continuous_eval _) continuous_const) hy
theorem zz0x [Fintype σ] [Fintype ι]
    (P : ι → MvPolynomial σ ℝ) (τ : SignPattern ι) (x₀ : Assignment σ) (r : ℝ)
    {y : Assignment (σ ⊕ ι)} (hy : y ∈ liftedCellSquaredRadiusClosure P τ x₀ r) :
    ∃ z, squaredRadius x₀ z = r ∧ y = squareLift P τ z :=
  let ⟨z, hz, h⟩ := closure_minimal (image_mono inter_subset_right)
    ((isCompact_squaredRadius_level x₀ r).image (continuous_squareLift P τ)).isClosed hy
  ⟨z, hz, h.symm⟩
theorem zz1s [Fintype σ] [Fintype ι]
    (P : ι → MvPolynomial σ ℝ) (τ : SignPattern ι) (x₀ : Assignment σ) (r : ℝ)
    {y : Assignment (σ ⊕ ι)} (hy : y ∈ liftedCellSquaredRadiusClosure P τ x₀ r)
    (hstrict : strictSlackProduct τ y ≠ 0) :
    ∀ᶠ w in 𝓝 y, (∀ i, eval w (squareLiftPolynomial P τ i) = 0) →
      (∀ i, τ i = 0 → w (Sum.inr i) = 0) → squaredRadius x₀ (fun v => w (Sum.inl v)) = r →
      w ∈ liftedCellSquaredRadiusClosure P τ x₀ r := by
  classical
  obtain ⟨z, -, rfl⟩ := zz0x P τ x₀ r hy
  have hpos : ∀ᶠ w in 𝓝 (squareLift P τ z), ∀ i : {i : ι // τ i ≠ 0}, 0 < w (Sum.inr i.1) :=
    eventually_all.2 fun i => (continuous_apply (Sum.inr i.1)).continuousAt.eventually
      (Ioi_mem_nhds (lt_of_le_of_ne (by cases h : τ i.1 <;> simp [squareSlack, h])
        (Finset.prod_ne_zero_iff.mp hstrict i (Finset.mem_univ i)).symm))
  filter_upwards [hpos] with w hw h₁ h₂ h₃
  refine subset_closure ⟨fun v => w (Sum.inl v),
    ⟨zz04 P τ h₁
      (Finset.prod_ne_zero_iff.mpr fun i _ => (hw i).ne'), h₃⟩, ?_⟩
  ext (v | i)
  · rfl
  have h := h₁ i
  rw [squareLift_inr]
  cases hτ : τ i <;>
    simp [squareSlack, squareLiftPolynomial, hτ, eval_rename, Function.comp_def] at h ⊢
  · linarith [h₂ i hτ]
  · exact (Real.sqrt_eq_iff_eq_sq (by linarith [sq_nonneg (w (Sum.inr i))])
      (hw ⟨i, by simp [hτ]⟩).le).2 (by linarith)
  · exact (Real.sqrt_eq_iff_eq_sq (by linarith [sq_nonneg (w (Sum.inr i))])
      (hw ⟨i, by simp [hτ]⟩).le).2 (by linarith)
theorem zz09 [Fintype σ]
    [Fintype ι] (P : ι → MvPolynomial σ ℝ) (τ : SignPattern ι) (x₀ : Assignment σ) (r : ℝ)
    {y : Assignment (σ ⊕ ι)} (hy : y ∈ liftedCellSquaredRadiusClosure P τ x₀ r)
    (hstrict : strictSlackProduct τ y ≠ 0) :
    ∀ᶠ w in 𝓝 y, (∀ e : ParameterizedSquareLiftEquation τ,
      eval (parameterizedLiftAssignment r w) (parameterizedSquareLiftPolynomial P τ x₀ e) = 0) →
      w ∈ liftedCellSquaredRadiusClosure P τ x₀ r := by
  filter_upwards [zz1s P τ x₀ r hy hstrict]
    with w hw h
  refine hw (fun i => ?_) (fun i hi => ?_) (sub_eq_zero.mp ?_)
  · simpa [parameterizedSquareLiftPolynomial, eval_rename, Function.comp_def] using h (.inl i)
  · simpa [parameterizedSquareLiftPolynomial] using h (.inr (.inl ⟨i, hi⟩))
  · simpa [parameterizedSquareLiftPolynomial] using h (.inr (.inr ()))
theorem exists_squaredRadius_lexSelected_squareLift [Fintype σ] [Fintype ι]
    (P : ι → MvPolynomial σ ℝ) (τ : SignPattern ι) (x₀ : Assignment σ) (ncoord : ℕ)
    (c : Fin ncoord → Assignment (σ ⊕ ι) → ℝ) (hc : ∀ k, Continuous (c k)) {x : Assignment σ}
    (hx : x ∈ signCell P τ) :
    ∃ (y : Assignment (σ ⊕ ι)) (z : Assignment σ),
      y ∈ liftedCellSquaredRadiusClosure P τ x₀ (squaredRadius x₀ x) ∧
      squaredRadius x₀ z = squaredRadius x₀ x ∧ y = squareLift P τ z ∧
      strictSlackProduct τ y ≠ 0 ∧ (fun v => y (Sum.inl v)) ∈ signCell P τ ∧
      (∀ w : Assignment (σ ⊕ ι), w ∈ liftedCellSquaredRadiusClosure P τ x₀ (squaredRadius x₀ x) →
        strictSlackProduct τ w ^ 2 ≤ strictSlackProduct τ y ^ 2) ∧
      ∀ (k : Fin ncoord) (w : Assignment (σ ⊕ ι)),
        w ∈ liftedCellSquaredRadiusClosure P τ x₀ (squaredRadius x₀ x) →
        strictSlackProduct τ w ^ 2 = strictSlackProduct τ y ^ 2 →
        (∀ j : Fin ncoord, j < k → c j w = c j y) → c k y ≤ c k w := by
  obtain ⟨y, hyS, hy, hymax, hylex⟩ :=
    LexSelection.zz27 _
      (isCompact_liftedCellSquaredRadiusClosure P τ x₀ _) _ (continuous_strictSlackProduct τ)
      ncoord c hc (subset_closure ⟨x, ⟨hx, rfl⟩, rfl⟩)
      (strictSlackProduct_squareLift_ne_zero P τ hx)
  obtain ⟨z, hz, hyz⟩ := zz0x P τ x₀ _ hyS
  exact ⟨y, z, hyS, hz, hyz, hy, zz04
    P τ (zz3m P τ x₀ _ hyS) hy, hymax, hylex⟩
theorem exists_lexSelected_squaredRadius_sequence [Fintype σ] [Fintype ι]
    (P : ι → MvPolynomial σ ℝ) (τ : SignPattern ι) (x₀ : Assignment σ) (x : ℕ → Assignment σ)
    (hx : ∀ m, x m ∈ signCell P τ) (hxlim : Tendsto x atTop (𝓝 x₀)) (ncoord : ℕ)
    (c : Fin ncoord → Assignment (σ ⊕ ι) → ℝ) (hc : ∀ k, Continuous (c k)) :
    ∃ (y : ℕ → Assignment (σ ⊕ ι)) (z : ℕ → Assignment σ),
      (∀ m, y m ∈ liftedCellSquaredRadiusClosure P τ x₀ (squaredRadius x₀ (x m))) ∧
      (∀ m, squaredRadius x₀ (z m) = squaredRadius x₀ (x m)) ∧
      (∀ m, y m = squareLift P τ (z m)) ∧ (∀ m, strictSlackProduct τ (y m) ≠ 0) ∧
      (∀ m, (fun v => y m (Sum.inl v)) ∈ signCell P τ) ∧ Tendsto z atTop (𝓝 x₀) ∧
      Tendsto y atTop (𝓝 (squareLift P τ x₀)) ∧
      (∀ m w, w ∈ liftedCellSquaredRadiusClosure P τ x₀ (squaredRadius x₀ (x m)) →
        strictSlackProduct τ w ^ 2 ≤ strictSlackProduct τ (y m) ^ 2) ∧
      ∀ m (k : Fin ncoord) w, w ∈ liftedCellSquaredRadiusClosure P τ x₀ (squaredRadius x₀ (x m)) →
        strictSlackProduct τ w ^ 2 = strictSlackProduct τ (y m) ^ 2 →
        (∀ j : Fin ncoord, j < k → c j w = c j (y m)) → c k (y m) ≤ c k w := by
  classical
  choose y z hyS hz hyz hy hycell hymax hylex using
    fun m => exists_squaredRadius_lexSelected_squareLift P τ x₀ ncoord c hc (hx m)
  have hzlim : Tendsto z atTop (𝓝 x₀) := by
    have h : Tendsto (fun m => √(squaredRadius x₀ (x m))) atTop (𝓝 0) := by
      simpa [Function.comp_def] using
        ((Real.continuous_sqrt.comp (zz26 x₀)).tendsto x₀).comp hxlim
    refine tendsto_pi_nhds.2 fun v => tendsto_iff_dist_tendsto_zero.2
      (squeeze_zero (fun _ => dist_nonneg) (fun m => ?_) h)
    have : (z m v - x₀ v) ^ 2 ≤ squaredRadius x₀ (z m) :=
      Finset.single_le_sum (fun u _ => sq_nonneg (z m u - x₀ u)) (Finset.mem_univ v)
    simpa [Real.dist_eq, hz m] using Real.abs_le_sqrt this
  exact ⟨y, z, hyS, hz, hyz, hy, hycell, hzlim, (((continuous_squareLift P τ).tendsto x₀).comp
    hzlim).congr fun m => (hyz m).symm, hymax, hylex⟩
end CurveSelection.Internal.SquareLift
end Math
end
end

-- UniformEquilibrium: MathUE/CurveSelection/SourceCell.lean
section
noncomputable section
open Math.PolynomialSignCell
namespace Math
namespace CurveSelection.SourceCell
open CurveSelection.Internal.SquareLift MvPolynomial
abbrev SourceConstraint {ι : Type*} (τ : SignPattern ι) := ParameterizedSquareLiftEquation τ ⊕ Unit
def sourcePolynomial {ι σ : Type*} [Fintype σ] [Fintype ι] (P : ι → MvPolynomial σ ℝ)
    (τ : SignPattern ι) (x₀ : Assignment σ) : SourceConstraint τ → MvPolynomial (Option (σ ⊕ ι)) ℝ
  | .inl e => parameterizedSquareLiftPolynomial P τ x₀ e
  | .inr () => parameterizedStrictScorePolynomial (σ := σ) τ
def sourceSignPattern {ι : Type*} (τ : SignPattern ι) : SignPattern (SourceConstraint τ)
  | .inl _ => 0
  | .inr () => 1
def sourceProjection {ι σ : Type*} [Fintype σ] [Fintype ι] :
    Assignment (Option (σ ⊕ ι)) →L[ℝ] Assignment σ :=
  ContinuousLinearMap.pi fun v =>
    (ContinuousLinearMap.proj (some (Sum.inl v)) : Assignment (Option (σ ⊕ ι)) →L[ℝ] ℝ)
theorem zz1u {ι σ : Type*} [Fintype σ]
    [Fintype ι] (P : ι → MvPolynomial σ ℝ) (τ : SignPattern ι) (x₀ : Assignment σ) (r : ℝ)
    (y : Assignment (σ ⊕ ι)) (hequation : ∀ e : ParameterizedSquareLiftEquation τ,
      eval (parameterizedLiftAssignment r y) (parameterizedSquareLiftPolynomial P τ x₀ e) = 0)
    (hstrict : strictSlackProduct τ y ≠ 0) :
    parameterizedLiftAssignment r y ∈ signCell (sourcePolynomial P τ x₀) (sourceSignPattern τ) := by
  funext c
  rcases c with e | ⟨⟩
  · exact sign_eq_zero_iff.mpr (by simpa [sourcePolynomial] using hequation e)
  · exact sign_eq_one_iff.mpr (by simpa [sourcePolynomial] using sq_pos_of_ne_zero hstrict)
theorem sourceProjection_mem_signCell {ι σ : Type*} [Fintype σ] [Fintype ι]
    (P : ι → MvPolynomial σ ℝ) (τ : SignPattern ι) (x₀ : Assignment σ)
    {u : Assignment (Option (σ ⊕ ι))}
    (hu : u ∈ signCell (sourcePolynomial P τ x₀) (sourceSignPattern τ)) :
    sourceProjection u ∈ signCell P τ := by
  classical
  let y : Assignment (σ ⊕ ι) := fun v => u (some v)
  have hu' : parameterizedLiftAssignment (u none) y = u := funext fun o => by cases o <;> rfl
  have h₁ (e : ParameterizedSquareLiftEquation τ) :
      eval u (sourcePolynomial P τ x₀ (Sum.inl e)) = 0 := sign_eq_zero_iff.mp (by
    simpa [polynomialSignPattern, sourceSignPattern] using congrFun hu (Sum.inl e))
  have h₂ : 0 < eval u (sourcePolynomial P τ x₀ (Sum.inr ())) := sign_eq_one_iff.mp (by
    simpa [polynomialSignPattern, sourceSignPattern] using congrFun hu (Sum.inr ()))
  rw [← hu'] at h₁ h₂
  simpa [sourceProjection, y] using zz04
    (y := y) P τ (fun i => by
      simpa [sourcePolynomial, parameterizedSquareLiftPolynomial, eval_rename, Function.comp_def]
        using h₁ (Sum.inl i)) (sq_pos_iff.mp (by simpa [sourcePolynomial] using h₂))
@[simp]
theorem sourceProjection_parameterized_squareLift {ι σ : Type*} [Fintype σ] [Fintype ι]
    (P : ι → MvPolynomial σ ℝ) (τ : SignPattern ι) (r : ℝ) (x : Assignment σ) :
    sourceProjection (parameterizedLiftAssignment r (squareLift P τ x)) = x :=
  funext fun _ => rfl
theorem positiveCoordinateArc_of_sourcePowerCurve {ι σ : Type*} [Fintype σ] [Fintype ι]
    (P : ι → MvPolynomial σ ℝ) (τ : SignPattern ι) (coordinate : σ) (x₀ : Assignment σ)
    (hcoordinate₀ : x₀ coordinate = 0)
    (hcurve :
      let Ppos := withPositiveCoordinatePolynomial P coordinate
      let τpos := withPositiveCoordinateSignPattern τ
      HasAnalyticPowerCurveAt (signCell (sourcePolynomial Ppos τpos x₀) (sourceSignPattern τpos))
        (ContinuousLinearMap.proj none) (parameterizedLiftAssignment 0 (squareLift Ppos τpos x₀))) :
    HasPositiveCoordinateAnalyticArcAt (signCell P τ) (ContinuousLinearMap.proj coordinate) x₀ := by
  dsimp only at hcurve
  refine Projection.HasAnalyticPowerCurveAt.project_to_positiveCoordinateArc hcurve sourceProjection
    (ContinuousLinearMap.proj coordinate) (sourceProjection_parameterized_squareLift _ _ 0 x₀)
    hcoordinate₀ fun u hu => ?_
  have := sourceProjection_mem_signCell _ _ x₀ hu
  rw [zz1n] at this
  exact this
end CurveSelection.SourceCell
end Math
end
end

-- UniformEquilibrium: MathUE/CurveSelection/UltrafilterSubsequence.lean
section
noncomputable section
open Filter
namespace Math
namespace CurveSelection.UltrafilterSubsequence
open CurveSelection.Internal.GermComponent
theorem exists_strictMono_subsequence_of_eventually (p : ℕ → Prop)
    (hp : ∀ᶠ n in (sequenceUltrafilter : Filter ℕ), p n) :
    ∃ ns : ℕ → ℕ, StrictMono ns ∧ ∀ n, p (ns n) :=
  have h : {n : ℕ | p n}.Infinite := fun hf => hf.notMem_hyperfilter hp
  ⟨Nat.nth p, Nat.nth_strictMono h, Nat.nth_mem_of_infinite h⟩
end CurveSelection.UltrafilterSubsequence
end Math
end
end

-- UniformEquilibrium: MathUE/CurveSelection/SourceFinalization.lean
section
noncomputable section
open Filter Set Topology
open Math.PolynomialSignCell
namespace Math
namespace CurveSelection.SourceFinalization
open CurveSelection.Internal.AlgebraicReduction CurveSelection.SourceCell
open CurveSelection.Internal.SquareLift CurveSelection.UltrafilterSubsequence
theorem zz2s {ι σ : Type*} [Fintype ι] [Fintype σ]
    (P : ι → MvPolynomial σ ℝ) (τ : SignPattern ι) (coordinate : σ) (x₀ : Assignment σ)
    (hcoordinate₀ : x₀ coordinate = 0) (u : ℕ → Assignment (Option (σ ⊕ Option ι)))
    (hucell : ∀ n, u n ∈ signCell (sourcePolynomial (withPositiveCoordinatePolynomial P coordinate)
      (withPositiveCoordinateSignPattern τ) x₀) (sourceSignPattern
        (withPositiveCoordinateSignPattern τ)))
    (hupos : ∀ n, 0 < u n none)
    (hulim : Tendsto u atTop (𝓝 (parameterizedLiftAssignment 0 (squareLift
      (withPositiveCoordinatePolynomial P coordinate) (withPositiveCoordinateSignPattern τ) x₀))))
    (relation : {j : Option (σ ⊕ Option ι) // j ≠ none} → Polynomial (Polynomial ℝ))
    (hrelation : ∀ j, relation j ≠ 0)
    (hroot : ∀ j, ∀ᶠ n in (CurveSelection.Internal.GermComponent.sequenceUltrafilter :
      Filter ℕ), bivEval (relation j) (u n none) (u n j.1) = 0) :
    HasPositiveCoordinateAnalyticArcAt (signCell P τ) (ContinuousLinearMap.proj coordinate) x₀ := by
  classical
  obtain ⟨ns, hns, hgood⟩ := exists_strictMono_subsequence_of_eventually
    (fun n => ∀ j, bivEval (relation j) (u n none) (u n j.1) = 0) (eventually_all.2 hroot)
  exact positiveCoordinateArc_of_sourcePowerCurve P τ coordinate x₀ hcoordinate₀
    (Math.CurveSelection.AlgebraicApproach.zz29
      _ _ none _ (by rfl) (fun n => u (ns n)) relation (fun n => hucell _) (fun n => hupos _)
      (hulim.comp hns.tendsto_atTop) hrelation hgood)
theorem zz22 {ι σ : Type*} [Fintype ι]
    [Fintype σ] (P : ι → MvPolynomial σ ℝ) (τ : SignPattern ι) (coordinate : σ)
    (x₀ : Assignment σ) (hcoordinate₀ : x₀ coordinate = 0)
    (u : ℕ → Assignment (Option (σ ⊕ Option ι)))
    (hucell : ∀ n, u n ∈ signCell (sourcePolynomial (withPositiveCoordinatePolynomial P coordinate)
      (withPositiveCoordinateSignPattern τ) x₀) (sourceSignPattern
        (withPositiveCoordinateSignPattern τ)))
    (hupos : ∀ n, 0 < u n none)
    (hulim : Tendsto u atTop (𝓝 (parameterizedLiftAssignment 0 (squareLift
      (withPositiveCoordinatePolynomial P coordinate) (withPositiveCoordinateSignPattern τ) x₀))))
    (relation : (σ ⊕ Option ι) → Polynomial (Polynomial ℝ)) (hrelation : ∀ v, relation v ≠ 0)
    (hroot : ∀ v, ∀ᶠ n in (CurveSelection.Internal.GermComponent.sequenceUltrafilter :
      Filter ℕ), bivEval (relation v) (u n none) (u n (some v)) = 0) :
    HasPositiveCoordinateAnalyticArcAt (signCell P τ) (ContinuousLinearMap.proj coordinate) x₀ := by
  let unsome : {j : Option (σ ⊕ Option ι) // j ≠ none} → (σ ⊕ Option ι) := fun j =>
    j.1.get (Option.isSome_iff_ne_none.2 j.2)
  have hsome (j : {j : Option (σ ⊕ Option ι) // j ≠ none}) : some (unsome j) = j.1 :=
    Option.some_get (Option.isSome_iff_ne_none.2 j.2)
  refine zz2s P τ coordinate x₀ hcoordinate₀ u
    hucell hupos hulim (fun j => relation (unsome j)) (fun j => hrelation _) fun j => ?_
  filter_upwards [hroot (unsome j)] with n hn
  simpa [hsome j] using hn
end CurveSelection.SourceFinalization
end Math
end
end

-- UniformEquilibrium: MathUE/CurveSelection/SourceLexExtrema.lean
section
noncomputable section
open Filter Set Topology
open Math.PolynomialSignCell
namespace Math
namespace CurveSelection.SourceLexExtrema
open CurveSelection.Internal.LexIsolation
open CurveSelection.Internal.SquareLift
theorem isLocalExtrOn_triangularLexObjectives {ι σ : Type*} [Fintype ι] [Fintype σ]
    (P : ι → MvPolynomial σ ℝ) (τ : SignPattern ι) (x₀ : Assignment σ) (r : ℝ)
    (y : Assignment (σ ⊕ ι)) (hy : y ∈ liftedCellSquaredRadiusClosure P τ x₀ r)
    (hstrict : strictSlackProduct τ y ≠ 0)
    (hmax : ∀ w, w ∈ liftedCellSquaredRadiusClosure P τ x₀ r →
      strictSlackProduct τ w ^ 2 ≤ strictSlackProduct τ y ^ 2)
    (hlex : ∀ (k : Fin (Fintype.card (σ ⊕ ι))) w, w ∈ liftedCellSquaredRadiusClosure P τ x₀ r →
      strictSlackProduct τ w ^ 2 = strictSlackProduct τ y ^ 2 →
      (∀ j : Fin (Fintype.card (σ ⊕ ι)), j < k →
        enumeratedLiftCoordinate j w = enumeratedLiftCoordinate j y) →
      enumeratedLiftCoordinate k y ≤ enumeratedLiftCoordinate k w) :
    let objective : Fin (Fintype.card (σ ⊕ ι) + 1) → Assignment (σ ⊕ ι) → ℝ := fun j w =>
      MvPolynomial.eval (parameterizedLiftAssignment r w) (triangularLexObjectivePolynomial τ j)
    let permanentFiber : Set (Assignment (σ ⊕ ι)) := {w | ∀ e : ParameterizedSquareLiftEquation τ,
      MvPolynomial.eval (parameterizedLiftAssignment r w)
        (parameterizedSquareLiftPolynomial P τ x₀ e) = 0}
    ∀ j, IsLocalExtrOn (objective j) (permanentFiber ∩ previousObjectiveLevelSet objective y j)
      y := by
  dsimp only
  let objective : Fin (Fintype.card (σ ⊕ ι) + 1) → Assignment (σ ⊕ ι) → ℝ := fun j w =>
    MvPolynomial.eval (parameterizedLiftAssignment r w) (triangularLexObjectivePolynomial τ j)
  let permanentFiber : Set (Assignment (σ ⊕ ι)) := {w | ∀ e : ParameterizedSquareLiftEquation τ,
    MvPolynomial.eval (parameterizedLiftAssignment r w)
      (parameterizedSquareLiftPolynomial P τ x₀ e) = 0}
  intro j
  refine Fin.cases ?_ (fun k => ?_) j
  · right
    change ∀ᶠ w in 𝓝[permanentFiber ∩ previousObjectiveLevelSet objective y 0] y,
      objective 0 w ≤ objective 0 y
    rw [eventually_nhdsWithin_iff]
    filter_upwards [zz09
      P τ x₀ r hy hstrict] with w hw hwset
    simpa [objective] using hmax w (hw hwset.1)
  · left
    change ∀ᶠ w in 𝓝[permanentFiber ∩ previousObjectiveLevelSet objective y k.succ] y,
      objective k.succ y ≤ objective k.succ w
    rw [eventually_nhdsWithin_iff]
    filter_upwards [zz09
      P τ x₀ r hy hstrict] with w hw hwset
    simpa [objective] using hlex k w (hw hwset.1)
      (by simpa [objective] using hwset.2 ⟨0, by simp⟩) fun l hl => by
        simpa [objective] using hwset.2 ⟨l.succ, Fin.succ_lt_succ_iff.mpr hl⟩
end CurveSelection.SourceLexExtrema
end Math
end
end

-- UniformEquilibrium: MathUE/CurveSelection/SourceSequence.lean
section
noncomputable section
open Filter Set Topology
open Math.PolynomialSignCell
namespace Math
namespace CurveSelection.SourceSequence
open CurveSelection.Internal.AlgebraicReduction
open CurveSelection.SourceCell
open CurveSelection.Internal.SquareLift
theorem exists_lexSelected_source_sequence {ι σ : Type*} [Fintype ι] [Fintype σ]
    (P : ι → MvPolynomial σ ℝ) (τ : SignPattern ι) (coordinate : σ) (x₀ : Assignment σ)
    (hcoordinate₀ : x₀ coordinate = 0)
    (hclosure : x₀ ∈ closure (signCell P τ ∩ {x | 0 < x coordinate})) :
    let Ppos := withPositiveCoordinatePolynomial P coordinate
    let τpos := withPositiveCoordinateSignPattern τ
    ∃ (a : ℕ → Assignment σ) (y : ℕ → Assignment (σ ⊕ Option ι)) (z : ℕ → Assignment σ)
        (u : ℕ → Assignment (Option (σ ⊕ Option ι))),
      (∀ m, a m ∈ signCell Ppos τpos) ∧ StrictAnti (fun m => squaredRadius x₀ (a m)) ∧
      Tendsto a atTop (𝓝 x₀) ∧
      (∀ m, y m ∈ liftedCellSquaredRadiusClosure Ppos τpos x₀ (squaredRadius x₀ (a m))) ∧
      (∀ m, squaredRadius x₀ (z m) = squaredRadius x₀ (a m)) ∧
      (∀ m, y m = squareLift Ppos τpos (z m)) ∧ (∀ m, strictSlackProduct τpos (y m) ≠ 0) ∧
      (∀ m, (fun v => y m (Sum.inl v)) ∈ signCell Ppos τpos) ∧
      Tendsto y atTop (𝓝 (squareLift Ppos τpos x₀)) ∧
      (∀ m, u m = parameterizedLiftAssignment (squaredRadius x₀ (a m)) (y m)) ∧
      (∀ m, u m ∈ signCell (sourcePolynomial Ppos τpos x₀) (sourceSignPattern τpos)) ∧
      (∀ m, 0 < u m none) ∧ StrictAnti (fun m => u m none) ∧
      Tendsto u atTop (𝓝 (parameterizedLiftAssignment 0 (squareLift Ppos τpos x₀))) ∧
      (∀ m w, w ∈ liftedCellSquaredRadiusClosure Ppos τpos x₀ (squaredRadius x₀ (a m)) →
        strictSlackProduct τpos w ^ 2 ≤ strictSlackProduct τpos (y m) ^ 2) ∧
      ∀ m (k : Fin (Fintype.card (σ ⊕ Option ι))) w,
        w ∈ liftedCellSquaredRadiusClosure Ppos τpos x₀ (squaredRadius x₀ (a m)) →
        strictSlackProduct τpos w ^ 2 = strictSlackProduct τpos (y m) ^ 2 →
        (∀ j : Fin (Fintype.card (σ ⊕ Option ι)), j < k →
          enumeratedLiftCoordinate j w = enumeratedLiftCoordinate j (y m)) →
        enumeratedLiftCoordinate k (y m) ≤ enumeratedLiftCoordinate k w := by
  dsimp only
  let Ppos := withPositiveCoordinatePolynomial P coordinate
  let τpos := withPositiveCoordinateSignPattern τ
  obtain ⟨x, hxcell, -, hxpositive, hxlim, -⟩ :=
    exists_strictAnti_parameter_approach hcoordinate₀ hclosure
  have hxne : ∀ m, x m ≠ x₀ := by
    intro m hm
    have hp := hxpositive m
    rw [hm, hcoordinate₀] at hp
    exact lt_irrefl 0 hp
  obtain ⟨a, harange, haanti, halim⟩ := exists_strictAnti_squaredRadius_subsequence x x₀ hxne hxlim
  have hacell : ∀ m, a m ∈ signCell Ppos τpos := by
    intro m
    obtain ⟨n, hn⟩ := harange m
    rw [← hn, zz1n]
    exact ⟨hxcell n, hxpositive n⟩
  obtain ⟨y, z, hyS, hzRadius, hyEq, hystrict, hycell, -, hylim, hymax, hylex⟩ :=
    exists_lexSelected_squaredRadius_sequence Ppos τpos x₀ a hacell halim
      (Fintype.card (σ ⊕ Option ι)) (enumeratedLiftCoordinate (σ := σ) (ι := Option ι))
      (continuous_enumeratedLiftCoordinate (σ := σ) (ι := Option ι))
  let u : ℕ → Assignment (Option (σ ⊕ Option ι)) :=
    fun m => parameterizedLiftAssignment (squaredRadius x₀ (a m)) (y m)
  have huequation :
      ∀ m e, MvPolynomial.eval (u m) (parameterizedSquareLiftPolynomial Ppos τpos x₀ e) = 0 := by
    intro m e
    have he := zz3w Ppos τpos x₀
      (by simpa [hyEq m] using hycell m : z m ∈ signCell Ppos τpos) e
    rw [hzRadius m] at he
    simpa [u, hyEq m] using he
  have husource : ∀ m, u m ∈ signCell (sourcePolynomial Ppos τpos x₀) (sourceSignPattern τpos) :=
    fun m => zz1u Ppos τpos x₀
      (squaredRadius x₀ (a m)) (y m) (huequation m) (hystrict m)
  have hapos : ∀ m, 0 < squaredRadius x₀ (a m) := by
    intro m
    apply squaredRadius_pos
    intro hm
    have hmcell := hacell m
    rw [zz1n] at hmcell
    have hp := hmcell.2
    rw [hm] at hp
    change 0 < x₀ coordinate at hp
    rw [hcoordinate₀] at hp
    exact lt_irrefl 0 hp
  have hrlim : Tendsto (fun m => squaredRadius x₀ (a m)) atTop (𝓝 0) := by
    have h := (zz26 x₀).continuousAt.tendsto.comp halim
    change Tendsto (squaredRadius x₀ ∘ a) atTop (𝓝 0)
    simpa only [squaredRadius_self] using h
  have hulim : Tendsto u atTop (𝓝 (parameterizedLiftAssignment 0 (squareLift Ppos τpos x₀))) := by
    rw [tendsto_pi_nhds]
    intro o
    cases o with
    | none => simpa [u] using hrlim
    | some v => simpa [u] using (tendsto_pi_nhds.mp hylim v)
  exact ⟨a, y, z, u, hacell, haanti, halim, hyS, hzRadius, hyEq, hystrict, hycell, hylim,
    fun m => rfl, husource, fun m => by simpa [u] using hapos m, by simpa [u] using haanti,
    hulim, hymax, hylex⟩
end CurveSelection.SourceSequence
end Math
end
end

-- UniformEquilibrium: MathUE/CurveSelection/PolynomialSignCellArc.lean
section
noncomputable section
open Filter Set Topology
open Math.PolynomialSignCell
namespace Math
namespace CurveSelection.PolynomialSignCellArc
open CurveSelection.AmbientGermRelation
open CurveSelection.Internal.AlgebraicReduction
open CurveSelection.FunctionField
open CurveSelection.GermChart
open CurveSelection.Internal.GermComponent
open CurveSelection.LocalizedSeparableRelation
open CurveSelection.OptionRelativeCoordinates
open CurveSelection.OptionRelativeGerm
open CurveSelection.RelativeChartSequence
open CurveSelection.RelativeLexInduction
open CurveSelection.RelativeLexPullback
open CurveSelection.RelativePresentation
open CurveSelection.RelativePresentationGerm
open CurveSelection.SourceFinalization
open CurveSelection.SourceCell
open CurveSelection.SourceLexExtrema
open CurveSelection.SourceSequence
open CurveSelection.Internal.SquareLift
open CurveSelection.Internal.LexIsolation
open scoped Polynomial
theorem hasPositiveCoordinateAnalyticArcAt_signCell {ι σ : Type*} [Finite ι] [Fintype σ]
    (P : ι → MvPolynomial σ ℝ) (τ : SignPattern ι) (coordinate : σ) (x₀ : Assignment σ)
    (hcoordinate₀ : x₀ coordinate = 0)
    (hclosure : x₀ ∈ closure (signCell P τ ∩ {x | 0 < x coordinate})) :
    HasPositiveCoordinateAnalyticArcAt (signCell P τ) (ContinuousLinearMap.proj coordinate) x₀ := by
  classical
  let : Fintype ι := Fintype.ofFinite ι
  let Ppos := withPositiveCoordinatePolynomial P coordinate
  let τpos := withPositiveCoordinateSignPattern τ
  obtain ⟨approach, lift, _, source, -, -, -, hliftClosure, -, -, hliftStrict, -, -, hsourceEq,
    hsourceCell, hsourcePos, hsourceAnti, hsourceLim, hscoreMax, hcoordinateLex⟩ :=
    exists_lexSelected_source_sequence P τ coordinate x₀ hcoordinate₀ hclosure
  obtain ⟨g, hg, -, hchart⟩ :=
    zz2c source none hsourceAnti
  let J := sequenceGermIdeal source
  let : Algebra ℝ[X] (MvPolynomial (Option (σ ⊕ Option ι)) ℝ ⧸ J) :=
    parameterPolynomialAlgebra J none
  let : Algebra ℝ[X] GermField := parameterGermAlgebra source none
  let S := Localization.Away (Ideal.Quotient.mk J g)
  let φ : S →ₐ[ℝ[X]] GermField := localizedGermParameterAlgHom source J none g hg
    (zz0d source)
  obtain ⟨_, _, chart, -⟩ := hchart
  let C := chart.toPreSubmersivePresentation.toPresentation
  let a := relativePresentationSequence φ C
  let coord : (σ ⊕ Option ι) → S := optionLocalizedCoordinate J g
  let eqn e := MvPolynomial.optionEquivRight ℝ (σ ⊕ Option ι)
    (parameterizedSquareLiftPolynomial Ppos τpos x₀ e)
  let obj (j : Fin (Fintype.card (σ ⊕ Option ι) + 1)) := MvPolynomial.optionEquivRight ℝ
    (σ ⊕ Option ι) (triangularLexObjectivePolynomial τpos j)
  let val j : S := MvPolynomial.eval₂ (algebraMap ℝ[X] S) coord (obj j)
  have hbase : ∀ p : ℝ[X],
      algebraMap ℝ[X] GermField p = ((fun n => p.eval (source n none)) : GermField) :=
    zz11 source none
  have hJ (e : ParameterizedSquareLiftEquation τpos) :
      parameterizedSquareLiftPolynomial Ppos τpos x₀ e ∈ J :=
    (zz0d source _).2 (Eventually.of_forall fun n => by
      simpa [Ppos, τpos, sourcePolynomial] using
        (eval_eq_zero_iff_of_mem_signCell (hsourceCell n) (Sum.inl e)).2 rfl)
  have hsourceLex n j : IsLocalExtrOn (fun w : Assignment (σ ⊕ Option ι) =>
      MvPolynomial.eval₂ (Polynomial.evalRingHom (source n none)) w (obj j))
      ({w | ∀ e : ParameterizedSquareLiftEquation τpos,
        MvPolynomial.eval₂ (Polynomial.evalRingHom (source n none)) w (eqn e) = 0} ∩
        previousObjectiveLevelSet (fun l w => MvPolynomial.eval₂
          (Polynomial.evalRingHom (source n none)) w (obj l)) (fun v => source n (some v)) j)
      (fun v => source n (some v)) := by
    have hnone : source n none = squaredRadius x₀ (approach n) := congrFun (hsourceEq n) none
    have hsome : (fun v => source n (some v)) = lift n :=
      funext fun v => congrFun (hsourceEq n) (some v)
    have heval (Q : MvPolynomial (Option (σ ⊕ Option ι)) ℝ) (r : ℝ)
        (w : Assignment (σ ⊕ Option ι)) : MvPolynomial.eval₂ (Polynomial.evalRingHom r) w
          (MvPolynomial.optionEquivRight ℝ (σ ⊕ Option ι) Q) =
            MvPolynomial.eval (parameterizedLiftAssignment r w) Q := by
      rw [eval₂_optionEquivRight]
      exact congrArg (MvPolynomial.eval · Q) (funext fun o => by cases o <;> rfl)
    simpa only [obj, eqn, heval, hnone, hsome] using
      isLocalExtrOn_triangularLexObjectives Ppos τpos x₀ (squaredRadius x₀ (approach n)) (lift n)
        (hliftClosure n) (hliftStrict n) (hscoreMax n) (hcoordinateLex n) j
  let : Algebra (FractionRing ℝ[X]) GermField :=
    parameterFractionRingGermAlgebra source none hsourceAnti.injective
  have halg : ∀ j, IsAlgebraic (FractionRing ℝ[X]) (φ (val j)) :=
    all_isAlgebraic_of_lex_and_separable_step source none hsourceAnti.injective φ chart hbase val
      (fun j => by
        filter_upwards [eventually_all.2 fun k => eventually_eval₂_relativeRelation φ C
          (fun n => source n none) hbase k, zz25
            source g hg C a fun s => eventually_eval₂_relativeSection φ C (fun n => source n none)
              hbase s] with n h₁ h₂
        exact zz33 C (source n none) coord eqn
          (fun e => eval₂_optionEquivRight_optionLocalizedCoordinate_eq_zero J g (hJ e)) obj val
          (fun _ => rfl) (a n) (fun v => source n (some v)) h₁ h₂ j (hsourceLex n j))
      (by
        dsimp only
        exact fun s hs =>
          zz0o source none
            hsourceAnti.injective J g hg (zz0d source) C s hs)
  have hcoord (v : σ ⊕ Option ι) :
      IsAlgebraic (FractionRing ℝ[X]) (((fun n => source n (some v)) : ℕ → ℝ) : GermField) := by
    let k := Fintype.equivFin (σ ⊕ Option ι) v
    have h := halg k.succ
    have hv := localizedGermParameterAlgHom_eval₂_optionEquivRight source J g hg
      (zz0d source) (triangularLexObjectivePolynomial τpos k.succ)
    change φ (val k.succ) = ((fun n => MvPolynomial.eval (source n)
      (triangularLexObjectivePolynomial τpos k.succ)) : GermField) at hv
    rw [hv] at h
    simpa [triangularLexObjectivePolynomial, k] using h
  choose relation hne hroot _ using fun v => exists_bivariateRelation_eventually source none
    hsourceAnti.injective (fun n => source n (some v)) (hcoord v)
  exact zz22 P τ coordinate x₀ hcoordinate₀
    source hsourceCell hsourcePos hsourceLim relation hne hroot
end CurveSelection.PolynomialSignCellArc
end Math
end
end

-- UniformEquilibrium: UniformEquilibrium/VanishingDiscount/Analytic/Accounting/AnalyticBellmanExistence.lean
section
noncomputable section
namespace GameTheory
namespace StochasticGame
open Filter Topology Set _root_.Math.Probability _root_.Math.ProbabilityMassFunction
open scoped NNReal
theorem isDiscountedStationaryBellmanEq_shapley (G : StochasticGame (Fin 2))
    [Fintype G.State] [∀ i, Fintype (G.Act i)] [∀ i, Nonempty (G.Act i)]
    (hzs : G.IsZeroSum) {β : ℝ≥0} (hβ : β < 1) :
    G.IsDiscountedStationaryBellmanEq β
      (fun s => G.pairMixedActionProfile (G.rowShapleyAction hβ s) (G.colShapleyAction hβ s))
      (fun s who => if who = 0 then G.discountedShapleyValue hβ s
        else -G.discountedShapleyValue hβ s) := by
  classical
  set v := G.discountedShapleyValue hβ
  set V : G.State → Payoff (Fin 2) := fun s who => if who = 0 then v s else -v s
  let A := fun s i j => G.normalizedRowStagePayoff (β : ℝ) s i j +
    (β : ℝ) * expect (G.pairTransition s i j) v
  have h0 (s i j) : G.discountedAuxPayoff β V s (G.pairJointAct i j) 0 = A s i j := by
    simp [discountedAuxPayoff, A, V, normalizedRowStagePayoff, rowStagePayoff, pairTransition]
  have h1 (s i j) : G.discountedAuxPayoff β V s (G.pairJointAct i j) 1 = -A s i j := by
    simp [discountedAuxPayoff, A, V, normalizedRowStagePayoff, rowStagePayoff, pairTransition,
      hzs s, expect_neg]
    ring
  have hEU (s) (r : PMF (G.Act 0)) (c : PMF (G.Act 1)) :
      G.discountedAuxEU β V s (G.pairMixedActionProfile r c) 0 =
        expect r (fun i => expect c (A s i)) ∧
      G.discountedAuxEU β V s (G.pairMixedActionProfile r c) 1 =
        -expect r (fun i => expect c (A s i)) := by
    refine ⟨?_, ?_⟩ <;>
      simp only [discountedAuxEU, zz0a, h0, h1, expect_neg]
  have hrow (s j) : v s ≤ expect (G.rowShapleyAction hβ s) (fun i => A s i j) := by
    rw [rowShapleyAction, zz0e]
    exact G.rowShapleySimplex_spec hβ s j
  have hcol (s i) : expect (G.colShapleyAction hβ s) (A s i) ≤ v s := by
    rw [colShapleyAction, zz0e]
    exact G.colShapleySimplex_spec hβ s i
  have hdev0 (s) (d : PMF (G.Act 0)) :
      expect d (fun i => expect (G.colShapleyAction hβ s) (A s i)) ≤ v s :=
    (expect_mono d _ _ (hcol s)).trans_eq (expect_const d _)
  have hswap (s) (r : PMF (G.Act 0)) (c : PMF (G.Act 1)) :
      expect r (fun i => expect c (A s i)) = expect c (fun j => expect r (fun i => A s i j)) := by
    simp only [zz0b, Finset.mul_sum]
    rw [Finset.sum_comm]
    exact Finset.sum_congr rfl fun j _ => Finset.sum_congr rfl fun i _ => by ring
  have hdev1 (s) (d : PMF (G.Act 1)) :
      v s ≤ expect (G.rowShapleyAction hβ s) (fun i => expect d (A s i)) := by
    rw [hswap]
    exact (expect_const d _).symm.trans_le (expect_mono d _ _ (hrow s))
  have hval (s) : expect (G.rowShapleyAction hβ s)
      (fun i => expect (G.colShapleyAction hβ s) (A s i)) = v s :=
    le_antisymm (hdev0 s _) (hdev1 s _)
  have hu0 (s) (d : PMF (G.Act 0)) : Function.update (G.pairMixedActionProfile
      (G.rowShapleyAction hβ s) (G.colShapleyAction hβ s)) 0 d =
        G.pairMixedActionProfile d (G.colShapleyAction hβ s) := by
    funext k; fin_cases k <;> rfl
  have hu1 (s) (d : PMF (G.Act 1)) : Function.update (G.pairMixedActionProfile
      (G.rowShapleyAction hβ s) (G.colShapleyAction hβ s)) 1 d =
        G.pairMixedActionProfile (G.rowShapleyAction hβ s) d := by
    funext k; fin_cases k <;> rfl
  refine ⟨fun s => Fin.forall_fin_two.mpr ⟨fun d => ?_, fun d => ?_⟩,
    fun s => Fin.forall_fin_two.mpr ⟨?_, ?_⟩⟩ <;> dsimp only
  · rw [hu0, (hEU s _ _).1, (hEU s _ _).1, hval]
    exact hdev0 s d
  · rw [hu1, (hEU s _ _).2, (hEU s _ _).2, hval]
    exact neg_le_neg (hdev1 s d)
  · rw [(hEU s _ _).1, hval]; simp [V]
  · rw [(hEU s _ _).2, hval]; simp [V]
theorem abs_discountedShapleyValue_le (G : StochasticGame (Fin 2))
    [Fintype G.State] [∀ i, Fintype (G.Act i)] [∀ i, Nonempty (G.Act i)]
    {β : ℝ≥0} (hβ : β < 1) {U : ℝ} (hU : ∀ s a, |G.stagePayoff s a 0| ≤ U) (s : G.State) :
    |G.discountedShapleyValue hβ s| ≤ U := by
  have h1 : (0 : ℝ) < 1 - β := sub_pos.mpr (by exact_mod_cast hβ)
  have h := Math.ShapleyOperator.abs_discountedValue_le (G.normalizedRowStagePayoff β)
    G.pairTransition hβ (U := (1 - β) * U) (fun s i j => by
      rw [normalizedRowStagePayoff, abs_mul, abs_of_pos h1]
      exact mul_le_mul_of_nonneg_left (hU _ _) h1.le) s
  rwa [mul_div_cancel_left₀ _ h1.ne'] at h
theorem zz2h (G : StochasticGame (Fin 2))
    [Fintype G.State] [∀ i, Fintype (G.Act i)] [∀ i, DecidableEq (G.Act i)]
    [∀ i, Nonempty (G.Act i)] (hzs : G.IsZeroSum) :
    ∃ assign₀ : BellmanVar G → ℝ,
      assign₀ BellmanVar.disc = 0 ∧
        assign₀ ∈ closure
          (G.polynomialBellmanSolutionSet ∩ {assign | 0 < assign BellmanVar.disc}) := by
  obtain ⟨U, hU⟩ := zz0c
    (fun p : G.State × G.JointAct => G.stagePayoff p.1 p.2 0)
  let β : ℕ → ℝ≥0 := fun n => ⟨approachOneDiscount n, approachOneDiscount_nonneg n⟩
  have hβ (n : ℕ) : β n < 1 := zz39 n
  let a : ℕ → BellmanVar G → ℝ := fun n => G.bellmanAssignment
    (fun s => G.pairMixedActionProfile (G.rowShapleyAction (hβ n) s)
      (G.colShapleyAction (hβ n) s))
    (fun s who => if who = 0 then G.discountedShapleyValue (hβ n) s
      else -G.discountedShapleyValue (hβ n) s) (β n)
  let C := max 1 U
  have hK (n : ℕ) : a n ∈ Set.pi univ (fun _ => Icc (-C) C) := by
    intro v _
    change a n v ∈ Icc (-C) C
    rw [mem_Icc, ← abs_le]
    cases v with
    | mix s i b =>
      change |(_ : ENNReal).toReal| ≤ C
      rw [abs_of_nonneg ENNReal.toReal_nonneg]
      exact (ENNReal.toReal_mono ENNReal.one_ne_top (PMF.coe_le_one _ _)).trans
        (by simp [C])
    | val s i =>
      have h := G.abs_discountedShapleyValue_le (hβ n) (fun s a => hU (s, a)) s
      change |ite _ _ _| ≤ C
      split_ifs
      · exact h.trans (le_max_right _ _)
      · rw [abs_neg]; exact h.trans (le_max_right _ _)
    | disc =>
      change |1 - approachOneDiscount n| ≤ C
      rw [abs_of_nonneg (sub_nonneg.mpr (approachOneDiscount_le_one n))]
      exact (sub_le_self _ (approachOneDiscount_nonneg n)).trans (le_max_left _ _)
  obtain ⟨a₀, -, φ, hφ, hlim⟩ := (isCompact_univ_pi fun _ => isCompact_Icc).tendsto_subseq hK
  refine ⟨a₀, ?_, mem_closure_of_tendsto hlim (Eventually.of_forall fun n =>
    ⟨G.zz42
      (G.isDiscountedStationaryBellmanEq_shapley hzs (hβ _)),
     sub_pos.mpr (zz39 _)⟩)⟩
  have h1 := ((continuous_apply BellmanVar.disc).tendsto a₀).comp hlim
  have h2 : Tendsto (fun n => (1 : ℝ) - approachOneDiscount (φ n)) atTop (𝓝 (1 - 1)) :=
    tendsto_const_nhds.sub (tendsto_approachOneDiscount.comp hφ.tendsto_atTop)
  rw [sub_self] at h2
  exact tendsto_nhds_unique h1 h2
theorem zz1a (G : StochasticGame (Fin 2))
    [Fintype G.State] [∀ i, Fintype (G.Act i)] [∀ i, DecidableEq (G.Act i)]
    [∀ i, Nonempty (G.Act i)] (hzs : G.IsZeroSum) : Nonempty G.AnalyticBellmanGerm := by
  apply G.exists_analyticBellmanGerm
    (G.zz2h hzs)
  intro assign₀ τ hdisc hclosure
  simpa [bellmanDiscountCoordinate] using
    Math.CurveSelection.PolynomialSignCellArc.hasPositiveCoordinateAnalyticArcAt_signCell
      G.bellmanConstraintPoly τ BellmanVar.disc assign₀ hdisc hclosure
end StochasticGame
end GameTheory
end
end

-- UniformEquilibrium: UniformEquilibrium/SpecialCases/ZeroSum/MertensNeyman/AccountStrategyAlgebraic.lean
section
noncomputable section
namespace GameTheory
namespace StochasticGame
open Set
theorem AnalyticBellmanGerm.discountedShapleyRateValue_eq
    {G : StochasticGame (Fin 2)} [Fintype G.State] [∀ i, Fintype (G.Act i)]
    [∀ i, DecidableEq (G.Act i)] [∀ i, Nonempty (G.Act i)]
    (germ : G.AnalyticBellmanGerm) (hzs : G.IsZeroSum)
    {l : ℝ} (hl : l ∈ Ioo 0 (min 1 (germ.radius ^ germ.ramification))) (s : G.State) :
    G.discountedShapleyRateValue l s =
      germ.assignment (l ^ (germ.ramification : ℝ)⁻¹) (.val s 0) := by
  let t := l ^ (germ.ramification : ℝ)⁻¹
  have ht : 0 < t := Real.rpow_pos_of_pos hl.1 _
  have htn : t ^ germ.ramification = l :=
    Real.rpow_inv_natCast_pow hl.1.le germ.ramification_pos.ne'
  have htr : t < germ.radius := by
    by_contra! h
    have hpow := pow_le_pow_left₀ germ.radius_pos.le h germ.ramification
    rw [htn] at hpow
    exact (not_le_of_gt (hl.2.trans_le (min_le_right _ _))) hpow
  have hB := germ.zz49 (show t ∈ Ioo 0 germ.radius from ⟨ht, htr⟩)
  rw [htn, ← zz4b (hl.2.le.trans (min_le_left _ _))] at hB
  rw [G.discountedShapleyRateValue_eq hl.1]
  exact (congrFun (hB.zz2z (zz0t hl.1) hzs)
    s).symm
theorem zz2x
    (G : StochasticGame (Fin 2)) [Fintype G.State] [∀ i, Fintype (G.Act i)]
    [∀ i, Nonempty (G.Act i)] (hzs : G.IsZeroSum) :
    ∃ q ρ : ℝ, 0 < q ∧ 0 < ρ ∧ ∃ f : G.State → ℝ → ℝ,
      (∀ s, AnalyticAt ℝ (f s) 0) ∧
      ∀ l ∈ Ioo (0 : ℝ) ρ, ∀ s, G.discountedShapleyRateValue l s = f s (l ^ q) := by
  classical
  obtain ⟨germ⟩ := G.zz1a hzs
  have hq : 0 < (germ.ramification : ℝ)⁻¹ :=
    inv_pos.mpr (by exact_mod_cast germ.ramification_pos)
  exact ⟨_, _, hq, lt_min zero_lt_one (pow_pos germ.radius_pos _),
    fun s t => germ.assignment t (.val s 0), fun s => germ.analytic_coordinate (.val s 0),
    fun _ hl s => germ.discountedShapleyRateValue_eq hzs hl s⟩
theorem zz17
    (G : StochasticGame (Fin 2)) [Fintype G.State] [∀ i, Fintype (G.Act i)]
    [∀ i, Nonempty (G.Act i)] (hzs : G.IsZeroSum) :
    ∃ q ρ : ℝ, 0 < q ∧ 0 < ρ ∧ ∀ l ∈ Ioo (0 : ℝ) ρ, ∀ s,
      DifferentiableAt ℝ (fun r => G.discountedShapleyRateValue r s) l ∧
      |deriv (fun r => G.discountedShapleyRateValue r s) l| ≤ l ^ (q - 1) / ρ := by
  classical
  cases isEmpty_or_nonempty G.State with
  | inl h => exact ⟨1, 1, zero_lt_one, zero_lt_one, fun _ _ s => isEmptyElim s⟩
  | inr h =>
    obtain ⟨q, η, hq, hη, f, hf, hr⟩ :=
      G.zz2x hzs
    have hb s := _root_.Math.zz0u
      hq hη (fun l hl => hr l hl s) (hf s)
    choose ρ hρ hbound using hb
    obtain ⟨s₀, _, hs₀⟩ := Finset.exists_min_image Finset.univ ρ Finset.univ_nonempty
    refine ⟨q, ρ s₀, hq, hρ s₀, fun l hl s => ?_⟩
    have hle := hs₀ s (Finset.mem_univ s)
    obtain ⟨hd, hderiv⟩ := hbound s l hl.1 (hl.2.trans_le hle)
    refine ⟨hd.differentiableAt, hd.deriv.symm ▸ hderiv.trans ?_⟩
    exact div_le_div_of_nonneg_left (Real.rpow_nonneg hl.1.le _) (hρ s₀) hle
open _root_.Math.Probability Math.PMFProduct Math.ProbabilityMassFunction Filter Topology
theorem IsDiscountedStationaryBellmanEq.localMatrix_saddle
    {G : StochasticGame (Fin 2)} [Fintype G.State] [∀ i, Fintype (G.Act i)]
    {β : ℝ} {x : G.StationaryMixedProfile} {V : G.State → Payoff (Fin 2)}
    (hB : G.IsDiscountedStationaryBellmanEq β x V) (hzs : G.IsZeroSum)
    (hV : ∀ s, V s 1 = -V s 0) (s : G.State) :
    let A := fun i j => G.discountedAuxPayoff β V s (G.pairJointAct i j) 0
    (∀ z, MinimaxLoomis.E A z (stdSimplexEquiv (x s 1)) ≤ V s 0) ∧
      (∀ z, V s 0 ≤ MinimaxLoomis.E A (stdSimplexEquiv (x s 0)) z) := by
  classical
  let A := fun i j => G.discountedAuxPayoff β V s (G.pairJointAct i j) 0
  have hEU (r : Convexity.StdSimplex ℝ (G.Act 0)) (c : Convexity.StdSimplex ℝ (G.Act 1)) :
      G.discountedAuxEU β V s
        (G.pairMixedActionProfile (stdSimplexEquiv.symm r) (stdSimplexEquiv.symm c)) 0 =
        MinimaxLoomis.E A r c :=
    G.zz0z r c (fun a => G.discountedAuxPayoff β V s a 0)
  constructor
  · intro z
    let d := (stdSimplexEquiv (α := G.Act 0)).symm z
    have h := hB.1 s 0 d
    rw [hB.2 s 0] at h
    have he := hEU z (stdSimplexEquiv (x s 1))
    rw [Equiv.symm_apply_apply] at he
    rw [← he]
    have hm : Function.update (x s) 0 d = G.pairMixedActionProfile d (x s 1) := by
      funext who; fin_cases who <;> simp [pairMixedActionProfile]
    rwa [hm] at h
  · intro z
    let d := (stdSimplexEquiv (α := G.Act 1)).symm z
    have h := hB.row_discountedAuxEU_ge hzs hV s d
    have he := hEU (stdSimplexEquiv (x s 0)) z
    rw [Equiv.symm_apply_apply] at he
    rw [← he]
    have hm : Function.update (x s) 1 d = G.pairMixedActionProfile (x s 0) d := by
      funext who; fin_cases who <;> simp [pairMixedActionProfile]
    rwa [hm] at h
theorem zz3u
    (G : StochasticGame (Fin 2)) [Fintype G.State] [∀ i, Fintype (G.Act i)]
    [∀ i, Nonempty (G.Act i)] (hzs : G.IsZeroSum) :
    ∃ ρ : ℝ, 0 < ρ ∧ ∃ x : ℝ → G.StationaryMixedProfile,
      ∀ l ∈ Ioo (0 : ℝ) ρ,
        (∀ s who a, ContinuousAt (fun t => (stdSimplexEquiv (x t s who)).weights a) l) ∧
        ∀ s, let A := fun i j => l * G.rowStagePayoff s i j +
                (1 - l) * expect (G.pairTransition s i j) (G.discountedShapleyRateValue l)
             (∀ z, MinimaxLoomis.E A z (stdSimplexEquiv (x l s 1)) ≤
                 G.discountedShapleyRateValue l s) ∧
             (∀ z, G.discountedShapleyRateValue l s ≤
                 MinimaxLoomis.E A (stdSimplexEquiv (x l s 0)) z) := by
  classical
  obtain ⟨germ⟩ := G.zz1a hzs
  let n := germ.ramification
  have hn : 0 < n := germ.ramification_pos
  let p : ℝ → ℝ := fun l => l ^ (n : ℝ)⁻¹
  have hpcont (l : ℝ) : ContinuousAt p l :=
    Real.continuousAt_rpow_const l _ (Or.inr (inv_nonneg.mpr (Nat.cast_nonneg _)))
  obtain ⟨ε, hε, hball⟩ := Metric.mem_nhds_iff.mp germ.analytic_assignment.eventually_analyticAt
  let r := min ε germ.radius
  let ρ := min 1 (r ^ n)
  have hr : 0 < r := lt_min hε germ.radius_pos
  have hρ : 0 < ρ := lt_min zero_lt_one (pow_pos hr _)
  have hp (l : ℝ) (hl : l ∈ Ioo (0 : ℝ) ρ) :
      p l ∈ Ioo (0 : ℝ) r := by
    refine ⟨Real.rpow_pos_of_pos hl.1 _, ?_⟩
    by_contra! h
    have hpow := pow_le_pow_left₀ hr.le h n
    have htn : (p l) ^ n = l := Real.rpow_inv_natCast_pow hl.1.le hn.ne'
    rw [htn] at hpow
    exact (not_le_of_gt (hl.2.trans_le (min_le_right _ _))) hpow
  have hpr (l : ℝ) (hl : l ∈ Ioo (0 : ℝ) ρ) : p l ∈ Ioo (0 : ℝ) germ.radius :=
    ⟨(hp l hl).1, (hp l hl).2.trans_le (min_le_right _ _)⟩
  let x (l : ℝ) : G.StationaryMixedProfile :=
    if hl : l ∈ Ioo (0 : ℝ) ρ then G.bellmanDecodeProfile (germ.solution _ (hpr l hl))
    else fun _ _ => PMF.pure (Classical.arbitrary _)
  refine ⟨ρ, hρ, x, fun l hl => ⟨fun s who a => ?_, fun s => ?_⟩⟩
  · have hag : AnalyticAt ℝ germ.assignment (p l) := by
      apply hball
      simpa [Metric.mem_ball, Real.dist_eq, abs_of_pos (hp l hl).1] using
        (hp l hl).2.trans_le (min_le_left _ _)
    have hproj : Continuous (fun w : BellmanVar G → ℝ => w (.mix s who a)) := continuous_apply _
    have hc : ContinuousAt (fun t => germ.assignment (p t) (.mix s who a)) l :=
      hproj.continuousAt.comp (hag.continuousAt.comp (hpcont l))
    have heq : (fun t => (stdSimplexEquiv (x t s who)).weights a) =ᶠ[𝓝 l]
        (fun t => germ.assignment (p t) (.mix s who a)) := by
      filter_upwards [Ioo_mem_nhds hl.1 hl.2] with t ht
      change ((x t s who) a).toReal = _
      simpa only [x, dif_pos ht] using G.zz3i
        (germ.solution _ (hpr t ht)) s who a
    exact (continuousAt_congr heq).2 hc
  · let V := G.bellmanDecodeValue (germ.assignment (p l))
    have htn : (p l) ^ n = l := Real.rpow_inv_natCast_pow hl.1.le hn.ne'
    have hB : G.IsDiscountedStationaryBellmanEq (1 - l) (x l) V := by
      have hb := germ.zz49 (hpr l hl)
      change G.IsDiscountedStationaryBellmanEq (1 - (p l) ^ n)
        (G.bellmanDecodeProfile (germ.solution _ (hpr l hl))) V at hb
      rw [htn] at hb
      simpa only [x, dif_pos hl] using hb
    have hl1 : l ≤ 1 := hl.2.le.trans (min_le_left _ _)
    have hβ := zz0t hl.1
    have hB' : G.IsDiscountedStationaryBellmanEq (discountFactorOfRate l : ℝ) (x l) V := by
      simpa only [zz4b hl1] using hB
    have hv : (fun z => V z 0) = G.discountedShapleyRateValue l := by
      rw [G.discountedShapleyRateValue_eq hl.1]
      exact hB'.zz2z hβ hzs
    have hVzs := hB.value_zeroSum (by linarith : 0 ≤ 1 - l) (by linarith [hl.1] : 1 - l < 1) hzs
    have h := hB.localMatrix_saddle hzs hVzs s
    have hmatrix :
        (fun i j => G.discountedAuxPayoff (1 - l) V s (G.pairJointAct i j) 0) =
          (fun i j => l * G.rowStagePayoff s i j +
            (1 - l) * expect (G.pairTransition s i j) (G.discountedShapleyRateValue l)) := by
      funext i j
      change (1 - (1 - l)) * _ + (1 - l) * expect _ (fun z => V z 0) = _
      rw [show 1 - (1 - l) = l by ring, hv]
      rfl
    dsimp only at h ⊢
    rw [hmatrix, congrFun hv s] at h
    exact h
theorem hasDerivAt_discounted_local_entry
    (G : StochasticGame (Fin 2)) [Fintype G.State]
    {V : ℝ → G.State → ℝ} {D : G.State → ℝ} {l : ℝ}
    (hV : ∀ z, HasDerivAt (fun t => V t z) (D z) l)
    (s : G.State) (i : G.Act 0) (j : G.Act 1) :
    HasDerivAt
      (fun t => t * G.rowStagePayoff s i j +
        (1 - t) * _root_.Math.Probability.expect (G.pairTransition s i j) (V t))
      (G.rowStagePayoff s i j - _root_.Math.Probability.expect (G.pairTransition s i j) (V l)
        + (1 - l) * _root_.Math.Probability.expect (G.pairTransition s i j) D) l := by
  convert (hasDerivAt_mul_const (x := l) (G.rowStagePayoff s i j)).add
    (((hasDerivAt_id' l).const_sub 1).mul
      (_root_.Math.Probability.hasDerivAt_expect_finite (G.pairTransition s i j) hV)) using 1
  all_goals first | rfl | ring
theorem exists_selected_discounted_local_drift
    (G : StochasticGame (Fin 2)) [Fintype G.State] [∀ i, Fintype (G.Act i)]
    [∀ i, Nonempty (G.Act i)] (hzs : G.IsZeroSum) :
    let V := G.discountedShapleyRateValue
    let D := fun l s => deriv (fun t => V t s) l
    let K := fun (x : G.StationaryMixedProfile) (w : G.State → ℝ) s =>
      MinimaxLoomis.E (fun i j => expect (G.pairTransition s i j) w)
        (stdSimplexEquiv (x s 0)) (stdSimplexEquiv (x s 1))
    ∃ x : ℝ → G.StationaryMixedProfile, ∀ᶠ l in 𝓝[>] (0 : ℝ), ∀ s,
      (V l s - K (x l) (V l) s = l * (D l s - (1 - l) * K (x l) (D l) s)) ∧
      let A := fun i j => l * G.rowStagePayoff s i j +
        (1 - l) * expect (G.pairTransition s i j) (V l)
      (∀ z, MinimaxLoomis.E A z (stdSimplexEquiv (x l s 1)) ≤ V l s) ∧
        (∀ z, V l s ≤ MinimaxLoomis.E A (stdSimplexEquiv (x l s 0)) z) := by
  classical
  let V := G.discountedShapleyRateValue
  let D := fun l s => deriv (fun t => V t s) l
  obtain ⟨ρ, hρ, x, hs⟩ := G.zz3u hzs
  obtain ⟨_, η, _, hη, hd⟩ := G.zz17 hzs
  have he (r : ℝ) (hr : 0 < r) : ∀ᶠ l in 𝓝[>] (0 : ℝ), l ∈ Ioo 0 r :=
    Ioo_mem_nhdsGT hr
  refine ⟨x, ?_⟩
  filter_upwards [he ρ hρ, he η hη] with l hl hle
  have hD (s : G.State) : HasDerivAt (fun t => V t s) (D l s) l := (hd l hle s).1.hasDerivAt
  intro s
  let A := fun t i j =>
    t * G.rowStagePayoff s i j + (1-t) * expect (G.pairTransition s i j) (V t)
  let B := fun i j => G.rowStagePayoff s i j - expect (G.pairTransition s i j) (V l) +
    (1 - l) * expect (G.pairTransition s i j) (D l)
  let xr := fun t => stdSimplexEquiv (x t s 0)
  let yc := fun t => stdSimplexEquiv (x t s 1)
  have hA (i j) : HasDerivAt (fun t => A t i j) (B i j) l :=
    G.hasDerivAt_discounted_local_entry hD s i j
  have hs' : ∀ᶠ t in 𝓝 l,
      (∀ z, MinimaxLoomis.E (A t) z (yc t) ≤ V t s) ∧
        (∀ z, V t s ≤ MinimaxLoomis.E (A t) (xr t) z) := by
    filter_upwards [Ioo_mem_nhds hl.1 hl.2] with t ht
    exact (hs t ht).2 s
  have hder := MinimaxLoomis.hasDerivAt_value_of_continuous_saddles
    hA ((hs l hl).1 s 0) ((hs l hl).1 s 1) hs'
  have hval : V l s = MinimaxLoomis.E (A l) (xr l) (yc l) :=
    le_antisymm (hs'.self_of_nhds.2 _) (hs'.self_of_nhds.1 _)
  exact ⟨MinimaxLoomis.discounted_local_expected_drift l (V l s) (D l s) (G.rowStagePayoff s)
    (fun i j => expect (G.pairTransition s i j) (V l))
    (fun i j => expect (G.pairTransition s i j) (D l)) (xr l) (yc l) hval hder.deriv, (hs l hl).2 s⟩
noncomputable def stationaryStateKernel
    (G : StochasticGame (Fin 2)) (x : G.StationaryMixedProfile) (s : G.State) : PMF G.State :=
  (pmfPi (x s)).bind (G.transition s)
theorem expect_stationaryStateKernel
    (G : StochasticGame (Fin 2)) [Fintype G.State] [∀ i, Fintype (G.Act i)]
    (x : G.StationaryMixedProfile) (s : G.State) (V : G.State → ℝ) :
    expect (G.stationaryStateKernel x s) V =
      MinimaxLoomis.E (fun i j => expect (G.pairTransition s i j) V)
        (stdSimplexEquiv (x s 0)) (stdSimplexEquiv (x s 1)) := by
  have hpair : G.pairMixedActionProfile (x s 0) (x s 1) = x s := by
    funext who; fin_cases who <;> rfl
  rw [stationaryStateKernel, expect_bind]
  simpa only [Equiv.symm_apply_apply, hpair, MinimaxLoomis.E, pairTransition] using
    G.zz0z (stdSimplexEquiv (x s 0)) (stdSimplexEquiv (x s 1))
      (fun a => expect (G.transition s a) V)
end StochasticGame
end GameTheory
end
end

-- UniformEquilibrium: MathUE/SequenceVariation.lean
section
open scoped BigOperators
namespace Math
theorem sum_range_sub_succ (sequence : ℕ → ℝ) (horizon : ℕ) :
    ∑ index ∈ Finset.range horizon, (sequence index - sequence (index + 1)) =
      sequence 0 - sequence horizon :=
  Finset.sum_range_sub' sequence horizon
end Math
end

-- UniformEquilibrium: MathUE/DecreasingEvaluation.lean
section
open Set Topology
namespace Math
theorem exists_lipschitz_power_reparam
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
    {f : ℝ → E} (hf : AnalyticAt ℝ f 0) {q b : ℝ} (hq : 0 < q) (hb : 0 < b) :
    ∃ a ρ C : ℝ, 0 < a ∧ a < b ∧ 0 < ρ ∧ 0 ≤ C ∧
      ∀ u ∈ Ico (0 : ℝ) ρ, ∀ v ∈ Ico (0 : ℝ) ρ,
        ‖f (u ^ q) - f (v ^ q)‖ ≤ C * |u ^ a - v ^ a| := by
  obtain ⟨n, hn⟩ := exists_nat_gt (q / b)
  have hn0 : 0 < (n : ℝ) := (div_pos hq hb).trans hn
  have hnn : n ≠ 0 := by exact_mod_cast hn0.ne'
  let a := q / n
  have ha : 0 < a := div_pos hq hn0
  have hab : a < b := (div_lt_iff₀ hn0).mpr (by linarith [(div_lt_iff₀ hb).mp hn])
  let F := fun t : ℝ => f (t ^ n)
  have hF : AnalyticAt ℝ F 0 := by apply AnalyticAt.comp_of_eq hf (analyticAt_id.pow n); simp [hnn]
  obtain ⟨K, U, hU, hK⟩ := (hF.contDiffAt (n := 1)).exists_lipschitzOnWith
  obtain ⟨r, hr, hball⟩ := Metric.mem_nhds_iff.mp hU
  let ρ := r ^ a⁻¹
  have hp : ρ ^ a = r := Real.rpow_inv_rpow hr.le ha.ne'
  have hmem (u : ℝ) (hu : u ∈ Ico 0 ρ) : u ^ a ∈ U := by
    apply hball
    rw [Metric.mem_ball, Real.dist_eq, sub_zero, abs_of_nonneg (Real.rpow_nonneg hu.1 _), ← hp]
    exact Real.rpow_lt_rpow hu.1 hu.2 ha
  have hrepr (u : ℝ) (hu : 0 ≤ u) : F (u ^ a) = f (u ^ q) := by
    unfold F
    rw [← Real.rpow_mul_natCast hu, div_mul_cancel₀ q hn0.ne']
  refine ⟨a, ρ, K, ha, hab, Real.rpow_pos_of_pos hr _, K.coe_nonneg, ?_⟩
  intro u hu v hv
  have hh := hK.dist_le_mul _ (hmem u hu) _ (hmem v hv)
  rwa [hrepr u hu.1, hrepr v hv.1, dist_eq_norm, Real.dist_eq] at hh
theorem sum_relative_weight_power_le
    (remaining rate : ℕ → ℝ) {a d : ℝ} (ha : 0 < a) (ha1 : a < 1)
    (hstart : remaining 0 = 1) (hr : ∀ m, 0 ≤ remaining m)
    (hl : ∀ m, rate m ∈ Set.Icc (0 : ℝ) 1)
    (hstep : ∀ m, remaining (m + 1) = remaining m * (1 - rate m))
    (hweight : ∀ m, remaining m * rate m ≤ d) (k : ℕ) :
    ∑ m ∈ Finset.range k, remaining m * rate m ^ (1 + a) ≤ d ^ a / (1 - a) := by
  have hd : 0 ≤ d := (mul_nonneg (hr 0) (hl 0).1).trans (hweight 0)
  have hlocal (m : ℕ) :
      remaining m * rate m ^ (1 + a) * (1 - a) ≤
        d ^ a * (remaining m ^ (1 - a) - remaining (m + 1) ^ (1 - a)) := by
    rcases (hr m).eq_or_lt with hz | hp
    · simp [hstep, ← hz, Real.zero_rpow (by linarith : 1 - a ≠ 0)]
    have hb := rpow_one_add_le_one_add_mul_self
      (show -1 ≤ -rate m by linarith [(hl m).2]) (by linarith : 0 ≤ 1 - a)
      (by linarith : 1 - a ≤ 1)
    have hpow : remaining m ^ a * remaining m ^ (1 - a) = remaining m := by
      rw [← Real.rpow_add hp, add_sub_cancel, Real.rpow_one]
    have hrate : rate m ^ (1 + a) = rate m * rate m ^ a := by
      rw [Real.rpow_add_of_nonneg (hl m).1 zero_le_one ha.le, Real.rpow_one]
    have hmain : remaining m * rate m ^ (1 + a) =
        (remaining m * rate m) ^ a * (remaining m ^ (1 - a) * rate m) := by
      rw [Real.mul_rpow (hr m) (hl m).1, hrate]
      linear_combination rate m * rate m ^ a * -hpow
    rw [hmain, hstep, Real.mul_rpow (hr m) (sub_nonneg.mpr (hl m).2)]
    calc
      _ ≤ d ^ a * (remaining m ^ (1 - a) * rate m) * (1 - a) :=
        mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right
          (Real.rpow_le_rpow (mul_nonneg hp.le (hl m).1) (hweight m) ha.le)
          (mul_nonneg (Real.rpow_nonneg hp.le _) (hl m).1)) (sub_nonneg.mpr ha1.le)
      _ ≤ _ := by
        have hb' : rate m * (1 - a) ≤ 1 - (1 - rate m) ^ (1 - a) := by
          rw [sub_eq_add_neg 1 (rate m)]
          linarith only [hb]
        have h := mul_le_mul_of_nonneg_left hb'
          (mul_nonneg (Real.rpow_nonneg hd a) (Real.rpow_nonneg (hr m) (1 - a)))
        linarith only [h]
  apply (le_div_iff₀ (sub_pos.mpr ha1)).mpr
  rw [Finset.sum_mul]
  calc
    _ ≤ _ := Finset.sum_le_sum fun m _ => hlocal m
    _ = d ^ a * (1 - remaining k ^ (1 - a)) := by
      rw [← Finset.mul_sum, sum_range_sub_succ, hstart, Real.one_rpow]
    _ ≤ d ^ a := by
      nlinarith only [mul_nonneg (Real.rpow_nonneg hd a) (Real.rpow_nonneg (hr k) (1 - a))]
theorem sum_relative_weight_power_variation_le
    (remaining rate : ℕ → ℝ) {a : ℝ} (ha : 0 < a) (ha1 : a < 1)
    (hstart : remaining 0 = 1) (hr : ∀ m, 0 ≤ remaining m)
    (hl : ∀ m, rate m ∈ Set.Icc (0 : ℝ) 1)
    (hstep : ∀ m, remaining (m + 1) = remaining m * (1 - rate m))
    (hanti : Antitone (fun m => remaining m * rate m)) (k : ℕ) :
    ∑ m ∈ Finset.range k, remaining (m + 1) * |rate (m + 1) ^ a - rate m ^ a| ≤
      rate 0 ^ a + rate 0 ^ a / (1 - a) := by
  let mass := fun m => remaining m * rate m ^ a
  have hfactor (m : ℕ) : mass m = remaining m ^ (1 - a) * (remaining m * rate m) ^ a := by
    rw [Real.mul_rpow (hr _) (hl _).1, ← mul_assoc,
      ← Real.rpow_add_of_nonneg (hr _) (sub_nonneg.mpr ha1.le) ha.le, sub_add_cancel,
      Real.rpow_one]
  have hm (m : ℕ) : mass (m + 1) ≤ mass m := by
    rw [hfactor, hfactor]
    have hrle : remaining (m + 1) ≤ remaining m := by
      rw [hstep]
      nlinarith only [mul_nonneg (hr m) (hl m).1]
    exact mul_le_mul
      (Real.rpow_le_rpow (hr _) hrle (sub_nonneg.mpr ha1.le))
      (Real.rpow_le_rpow (mul_nonneg (hr _) (hl _).1) (hanti (Nat.le_succ m)) ha.le)
      (Real.rpow_nonneg (mul_nonneg (hr _) (hl _).1) _) (Real.rpow_nonneg (hr _) _)
  have hlocal (m : ℕ) : remaining (m + 1) * |rate (m + 1) ^ a - rate m ^ a| ≤
      (mass m - mass (m + 1)) + remaining m * rate m ^ (1 + a) := by
    rw [← abs_of_nonneg (hr (m + 1)), ← abs_mul]
    have hid : remaining (m + 1) * (rate (m + 1) ^ a - rate m ^ a) =
        mass (m + 1) - mass m + remaining m * rate m ^ (1 + a) := by
      simp only [mass, hstep, Real.rpow_add_of_nonneg (hl m).1 zero_le_one ha.le, Real.rpow_one]
      ring
    rw [hid]
    exact (abs_add_le _ _).trans_eq (by
      rw [abs_of_nonpos (sub_nonpos.mpr (hm m)),
        abs_of_nonneg (mul_nonneg (hr m) (Real.rpow_nonneg (hl m).1 _))]
      ring)
  calc
    _ ≤ _ := Finset.sum_le_sum fun m _ => hlocal m
    _ = mass 0 - mass k + ∑ m ∈ Finset.range k, remaining m * rate m ^ (1 + a) := by
      rw [Finset.sum_add_distrib, sum_range_sub_succ]
    _ ≤ _ := by
      have hbound m : remaining m * rate m ≤ rate 0 := by
        simpa only [hstart, one_mul] using hanti (Nat.zero_le m)
      have hcost := sum_relative_weight_power_le remaining rate ha ha1 hstart hr hl hstep hbound k
      have hnon : 0 ≤ mass k := mul_nonneg (hr _) (Real.rpow_nonneg (hl _).1 _)
      have hzero : mass 0 = rate 0 ^ a := by simp [mass, hstart]
      linarith
structure DecreasingEvaluation where
  weight : ℕ → ℝ
  nonneg : ∀ n, 0 ≤ weight n
  antitone : Antitone weight
  normalized : HasSum weight 1
namespace DecreasingEvaluation
def remaining (e : DecreasingEvaluation) (n : ℕ) : ℝ :=
  1 - ∑ m ∈ Finset.range n, e.weight m
noncomputable def rate (e : DecreasingEvaluation) (n : ℕ) : ℝ := e.weight n / e.remaining n
@[simp] theorem zz4a (e : DecreasingEvaluation) : e.remaining 0 = 1 := by
  simp [remaining]
theorem remaining_succ (e : DecreasingEvaluation) (n : ℕ) :
    e.remaining (n + 1) = e.remaining n - e.weight n := by
  simp only [remaining, Finset.sum_range_succ]
  ring
theorem zz02 (e : DecreasingEvaluation) (n : ℕ) : 0 ≤ e.remaining n := by
  apply sub_nonneg.mpr
  rw [← e.normalized.tsum_eq]
  exact e.normalized.summable.sum_le_tsum _ (fun i _ => e.nonneg i)
theorem remaining_antitone (e : DecreasingEvaluation) : Antitone e.remaining :=
  antitone_nat_of_succ_le fun n => by rw [remaining_succ]; exact sub_le_self _ (e.nonneg n)
theorem remaining_tendsto (e : DecreasingEvaluation) :
    Filter.Tendsto e.remaining Filter.atTop (nhds 0) := by
  unfold remaining
  simpa only [sub_self] using
    (tendsto_const_nhds (x := (1 : ℝ))).sub e.normalized.tendsto_sum_nat
theorem weight_le_remaining (e : DecreasingEvaluation) (n : ℕ) : e.weight n ≤ e.remaining n := by
  have h := e.zz02 (n + 1)
  rwa [remaining_succ, sub_nonneg] at h
theorem zz2r (e : DecreasingEvaluation) {n : ℕ}
    (hr : 0 < e.remaining n) : 0 < e.weight n := by
  by_contra! h
  have hz (j : ℕ) : e.weight (j + n) = 0 := le_antisymm
    ((e.antitone (Nat.le_add_left n j)).trans h) (e.nonneg _)
  have hsum := e.normalized.summable.sum_add_tsum_nat_add n
  rw [e.normalized.tsum_eq, show (fun j => e.weight (j + n)) = fun _ => 0 from funext hz,
    tsum_zero, add_zero] at hsum
  exact hr.ne' (sub_eq_zero.mpr hsum.symm)
theorem rate_mem (e : DecreasingEvaluation) (n : ℕ) : e.rate n ∈ Set.Icc (0 : ℝ) 1 := by
  refine ⟨div_nonneg (e.nonneg _) (e.zz02 _), ?_⟩
  rcases (e.zz02 n).eq_or_lt with hz | hp
  · simp [rate, ← hz]
  · exact (div_le_one hp).mpr (e.weight_le_remaining n)
theorem zz2f (e : DecreasingEvaluation) (n : ℕ) :
    e.remaining n * e.rate n = e.weight n := by
  rcases (e.zz02 n).eq_or_lt with hz | hp
  · have hw := (e.weight_le_remaining n).trans_eq hz.symm
    simp [← hz, le_antisymm hw (e.nonneg n)]
  · exact mul_div_cancel₀ _ hp.ne'
theorem zz38 (e : DecreasingEvaluation) (n : ℕ) :
    e.remaining (n + 1) = e.remaining n * (1 - e.rate n) := by
  rw [remaining_succ, mul_sub, mul_one, zz2f]
theorem remaining_mul_rate_power_le (e : DecreasingEvaluation) {a : ℝ}
    (ha : 0 < a) (ha' : a < 1) (n : ℕ) :
    e.remaining n * e.rate n ^ a ≤ e.weight 0 ^ a := by
  have hr := e.zz02 n
  have hpow : e.remaining n ^ (1 - a) * e.remaining n ^ a = e.remaining n := by
    rw [← Real.rpow_add_of_nonneg hr (sub_nonneg.mpr ha'.le) ha.le, sub_add_cancel, Real.rpow_one]
  calc
    _ = e.remaining n ^ (1 - a) * e.weight n ^ a := by
      rw [← e.zz2f n, Real.mul_rpow hr (e.rate_mem n).1, ← mul_assoc, hpow]
    _ ≤ 1 * e.weight 0 ^ a := by
      apply mul_le_mul _ (Real.rpow_le_rpow (e.nonneg n) (e.antitone n.zero_le) ha.le)
        (Real.rpow_nonneg (e.nonneg n) _) zero_le_one
      apply Real.rpow_le_one hr _ (sub_nonneg.mpr ha'.le)
      simpa only [zz4a] using e.remaining_antitone n.zero_le
    _ = _ := one_mul _
theorem sum_rate_power (e : DecreasingEvaluation) {a : ℝ} (ha : 0 < a) (ha' : a < 1) (k : ℕ) :
    ∑ m ∈ Finset.range k, e.remaining m * e.rate m ^ (1 + a) ≤ e.weight 0 ^ a / (1 - a) :=
  sum_relative_weight_power_le _ _ ha ha' e.zz4a e.zz02 e.rate_mem
    e.zz38 (fun m => by rw [zz2f]; exact e.antitone m.zero_le) k
theorem sum_rate_variation (e : DecreasingEvaluation) {a : ℝ} (ha : 0 < a) (ha' : a < 1) (k : ℕ) :
    ∑ m ∈ Finset.range k, e.remaining (m + 1) * |e.rate (m + 1) ^ a - e.rate m ^ a| ≤
      e.weight 0 ^ a + e.weight 0 ^ a / (1 - a) := by
  simpa only [rate, zz4a, div_one] using sum_relative_weight_power_variation_le
    e.remaining e.rate ha ha' e.zz4a e.zz02 e.rate_mem
    e.zz38 (by simpa only [zz2f] using e.antitone) k
theorem exists_small_rate_prefix (e : DecreasingEvaluation) {r : ℝ}
    (hr : 0 < r) (hd : e.weight 0 < r) (k : ℕ) :
    ∃ n ≤ k, (∀ m ≤ n, e.rate m ∈ Set.Ioo 0 r) ∧
      (n = k ∨ e.remaining n ≤ e.weight 0 / r + e.weight 0) := by
  classical
  by_cases h : ∀ m ≤ k, e.rate m ∈ Set.Ioo 0 r
  · exact ⟨k, le_rfl, h, Or.inl rfl⟩
  push Not at h
  obtain ⟨j, hj, hbad⟩ := h
  have hex : ∃ m, e.rate m ∉ Set.Ioo 0 r := ⟨j, hbad⟩
  let b := Nat.find hex
  have hb : e.rate b ∉ Set.Ioo 0 r := Nat.find_spec hex
  have hbk : b ≤ k := (Nat.find_min' hex hbad).trans hj
  have hz : 0 < e.weight 0 := e.zz2r (by simp)
  have hbpos : 0 < b := Nat.pos_of_ne_zero fun h0 =>
    hb (by simpa [h0, rate] using (show e.weight 0 ∈ Set.Ioo 0 r from ⟨hz, hd⟩))
  obtain ⟨n, hn⟩ := Nat.exists_eq_succ_of_ne_zero hbpos.ne'
  refine ⟨n, by omega, fun m hm => ?_, Or.inr ?_⟩
  · exact not_not.mp (Nat.find_min hex (show m < b by omega))
  · have htail : e.remaining b ≤ e.weight 0 / r := by
      rcases (e.zz02 b).eq_or_lt with hz | hp
      · rw [← hz]
        exact div_nonneg (e.nonneg _) hr.le
      · have hrate : r ≤ e.rate b := le_of_not_gt fun hlt =>
          hb ⟨div_pos (e.zz2r hp) hp, hlt⟩
        apply (le_div_iff₀ hr).mpr
        calc
          _ ≤ e.remaining b * e.rate b := mul_le_mul_of_nonneg_left hrate hp.le
          _ = _ := e.zz2f _
          _ ≤ _ := e.antitone b.zero_le
    rw [hn, remaining_succ] at htail
    linarith only [htail, e.antitone n.zero_le]
def prefixPayoff (e : DecreasingEvaluation) (g : ℕ → ℝ) (k : ℕ) : ℝ :=
  ∑ m ∈ Finset.range k, e.weight m * g m
theorem abs_prefix_sub_le (e : DecreasingEvaluation) {g : ℕ → ℝ} {B : ℝ}
    (hg : ∀ m, |g m| ≤ B) {n k : ℕ} (hnk : n ≤ k) :
    |e.prefixPayoff g k - e.prefixPayoff g n| ≤ (e.remaining n - e.remaining k) * B := by
  induction k, hnk using Nat.le_induction with
  | base => simp
  | succ k hnk ih =>
    have hs : e.prefixPayoff g (k + 1) = e.prefixPayoff g k + e.weight k * g k :=
      Finset.sum_range_succ _ k
    rw [hs, remaining_succ]
    calc
      _ = |(e.prefixPayoff g k - e.prefixPayoff g n) + e.weight k * g k| := by ring_nf
      _ ≤ _ := abs_add_le _ _
      _ ≤ (e.remaining n - e.remaining k) * B + e.weight k * B := add_le_add ih (by
        rw [abs_mul, abs_of_nonneg (e.nonneg k)]
        exact mul_le_mul_of_nonneg_left (hg k) (e.nonneg k))
      _ = _ := by ring
theorem summable_weight_mul (e : DecreasingEvaluation) {g : ℕ → ℝ} {B : ℝ}
    (hg : ∀ m, |g m| ≤ B) : Summable (fun m => e.weight m * g m) := by
  refine Summable.of_norm_bounded (e.normalized.summable.mul_right B) fun m => ?_
  rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (e.nonneg _)]
  exact mul_le_mul_of_nonneg_left (hg m) (e.nonneg _)
noncomputable def headPayoff (e : DecreasingEvaluation) (g : ℕ → ℝ) (t : ℝ) : ℝ :=
  ∑' m, Set.indicator {m : ℕ | ∀ j, 1 ≤ j → j ≤ m → 1 - e.remaining j < t}
    (fun m => e.weight m * g m) m
theorem abs_headPayoff_sub_le (e : DecreasingEvaluation) {g : ℕ → ℝ} {B v err : ℝ}
    (hg : ∀ m, |g m| ≤ B) (hv : |v| ≤ B)
    (hp : ∀ k, |e.prefixPayoff g k - (1 - e.remaining k) * v| ≤ err)
    {t : ℝ} (ht : t ∈ Set.Icc (0 : ℝ) 1) :
    |e.headPayoff g t - t * v| ≤ err + e.weight 0 * B := by
  classical
  let cut := fun k : ℕ => 1 ≤ k ∧ t ≤ 1 - e.remaining k
  by_cases h : ∃ k, cut k
  · let n := Nat.find h
    have hn : cut n := Nat.find_spec h
    have hprev (j : ℕ) (hj : 1 ≤ j) (hjn : j < n) : 1 - e.remaining j < t :=
      lt_of_not_ge fun hle => Nat.find_min h hjn ⟨hj, hle⟩
    have hid (m : ℕ) : (∀ j, 1 ≤ j → j ≤ m → 1 - e.remaining j < t) ↔ m < n :=
      ⟨fun H => lt_of_not_ge fun hge => (H n hn.1 hge).not_ge hn.2,
        fun H j hj hjm => hprev j hj (hjm.trans_lt H)⟩
    have heq : e.headPayoff g t = e.prefixPayoff g n := by
      unfold headPayoff prefixPayoff
      rw [tsum_eq_sum (s := Finset.range n) (fun m hm => ?_)]
      · exact Finset.sum_congr rfl fun m hm =>
          Set.indicator_of_mem (by exact (hid m).mpr (Finset.mem_range.mp hm)) _
      · exact Set.indicator_of_notMem
          (by exact fun hm' => hm (Finset.mem_range.mpr ((hid m).mp hm'))) _
    have hm : 1 - e.remaining n - t ≤ e.weight 0 := by
      obtain ⟨j, hj⟩ := Nat.exists_eq_succ_of_ne_zero (by have := hn.1; omega : n ≠ 0)
      rw [hj, remaining_succ]
      by_cases hz : j = 0
      · subst j
        rw [zz4a]
        linarith only [ht.1]
      · have hlt := hprev j (Nat.one_le_iff_ne_zero.mpr hz) (by omega)
        linarith only [hlt, e.antitone j.zero_le]
    rw [heq]
    calc
      _ ≤ |e.prefixPayoff g n - (1 - e.remaining n) * v| +
          |(1 - e.remaining n) * v - t * v| := abs_sub_le _ _ _
      _ ≤ _ := add_le_add (hp n) (by
        rw [← sub_mul, abs_mul, abs_of_nonneg (sub_nonneg.mpr hn.2)]
        exact mul_le_mul hm hv (abs_nonneg _) (e.nonneg _))
  · have hsmall (n : ℕ) (hn : 1 ≤ n) : 1 - e.remaining n < t :=
      lt_of_not_ge fun hle => h ⟨n, hn, hle⟩
    have hR := (tendsto_const_nhds (x := (1 : ℝ))).sub e.remaining_tendsto
    rw [sub_zero] at hR
    have ht' : t = 1 := le_antisymm ht.2 (le_of_tendsto hR
      (Filter.eventually_atTop.mpr ⟨1, fun n hn => (hsmall n hn).le⟩))
    have heq : e.headPayoff g t = ∑' m, e.weight m * g m :=
      tsum_congr fun m => Set.indicator_of_mem (by exact fun j hj _ => hsmall j hj) _
    have hsum := (e.summable_weight_mul hg).hasSum.tendsto_sum_nat
    have hlim := (hsum.sub (hR.mul_const v)).abs
    rw [one_mul] at hlim
    rw [heq, ht', one_mul]
    exact (le_of_tendsto' hlim hp).trans (le_add_of_nonneg_right
      (mul_nonneg (e.nonneg _) ((abs_nonneg _).trans hv)))
end DecreasingEvaluation
end Math
end

-- UniformEquilibrium: UniformEquilibrium/SpecialCases/ZeroSum/WeightedConstantPayoff.lean
section
noncomputable section
open Filter Topology Set Math.Probability Math.PMFProduct Math.ProbabilityMassFunction
namespace GameTheory.StochasticGame
theorem exists_selected_corrected_value_drift
    (G : StochasticGame (Fin 2)) [Fintype G.State] [∀ i, Fintype (G.Act i)]
    [∀ i, Nonempty (G.Act i)] (hzs : G.IsZeroSum) :
    let V := G.discountedShapleyRateValue
    let D := fun l s => deriv (fun t => V t s) l
    let W := fun l s => V l s - l * (1 - l) * D l s
    ∃ (x : ℝ → G.StationaryMixedProfile) (q C : ℝ), 0 < q ∧ 0 < C ∧
      ∀ᶠ l in 𝓝[>] (0 : ℝ), ∀ s,
        let A := fun i j => l * G.rowStagePayoff s i j +
          (1 - l) * expect (G.pairTransition s i j) (V l)
        ((∀ z, MinimaxLoomis.E A z (stdSimplexEquiv (x l s 1)) ≤ V l s) ∧
          (∀ z, V l s ≤ MinimaxLoomis.E A (stdSimplexEquiv (x l s 0)) z)) ∧
        W l s - expect (G.stationaryStateKernel (x l) s) (W l) = l ^ 2 * D l s ∧
        |W l s - expect (G.stationaryStateKernel (x l) s) (W l)| ≤ C * l ^ (1 + q) := by
  classical
  let V := G.discountedShapleyRateValue
  let D := fun l s => deriv (fun t => V t s) l
  let W := fun l s => V l s - l * (1 - l) * D l s
  obtain ⟨x, hx⟩ := G.exists_selected_discounted_local_drift hzs
  obtain ⟨q, ρ, hq, hρ, hbound⟩ := G.zz17 hzs
  refine ⟨x, q, ρ⁻¹, hq, inv_pos.mpr hρ, ?_⟩
  filter_upwards [hx, Ioo_mem_nhdsGT hρ] with l hstep hl s
  have h := (hstep s).1
  change V l s - _ = l * (D l s - (1 - l) * _) at h
  rw [← expect_stationaryStateKernel, ← expect_stationaryStateKernel] at h
  have he : W l s - expect (G.stationaryStateKernel (x l) s) (W l) = l ^ 2 * D l s := by
    simp only [W, expect_sub, zz01]
    linarith only [h]
  refine ⟨(hstep s).2, he, ?_⟩
  change |W l s - _| ≤ _
  rw [he, abs_mul, abs_of_nonneg (sq_nonneg l)]
  refine (mul_le_mul_of_nonneg_left (hbound l hl s).2 (sq_nonneg l)).trans_eq ?_
  rw [show (1 : ℝ) + q = 2 + (q - 1) by ring, Real.rpow_add hl.1, Real.rpow_two]
  ring
theorem exists_analytic_reparam_corrected_value
    (G : StochasticGame (Fin 2)) [Fintype G.State] [∀ i, Fintype (G.Act i)]
    [∀ i, Nonempty (G.Act i)] (hzs : G.IsZeroSum) :
    let V := G.discountedShapleyRateValue
    ∃ (q : ℝ) (f w : G.State → ℝ → ℝ), 0 < q ∧
      (∀ s, AnalyticAt ℝ (f s) 0 ∧ AnalyticAt ℝ (w s) 0 ∧ f s 0 = w s 0) ∧
      ∀ᶠ l in 𝓝[>] (0 : ℝ), ∀ s,
        V l s = f s (l ^ q) ∧
          V l s - l * (1 - l) * deriv (fun t => V t s) l = w s (l ^ q) := by
  classical
  obtain ⟨germ⟩ := G.zz1a hzs
  let n := germ.ramification
  let q := (n : ℝ)⁻¹
  have hq : 0 < q := inv_pos.mpr (by exact_mod_cast germ.ramification_pos)
  let f := fun (s : G.State) (t : ℝ) => germ.assignment t (.val s 0)
  let w := fun s t => f s t - (1 - t ^ n) * deriv (f s) t * q * t
  have hf (s : G.State) : AnalyticAt ℝ (f s) 0 := germ.analytic_coordinate (.val s 0)
  refine ⟨q, f, w, hq, fun s => ⟨hf s, (hf s).sub ((((analyticAt_const.sub
    (analyticAt_id.pow n)).mul (hf s).deriv).mul analyticAt_const).mul analyticAt_id),
    by simp [w]⟩, ?_⟩
  let ρ := min 1 (germ.radius ^ n)
  have hρ : 0 < ρ := lt_min zero_lt_one (pow_pos germ.radius_pos _)
  refine eventually_all.mpr fun s => ?_
  have hv (l : ℝ) (hl : l ∈ Ioo 0 ρ) : G.discountedShapleyRateValue l s = f s (l ^ q) :=
    germ.discountedShapleyRateValue_eq hzs hl s
  obtain ⟨b, hb, hder⟩ :=
    _root_.Math.zz0u hq hρ hv (hf s)
  filter_upwards [Ioo_mem_nhdsGT hb, Ioo_mem_nhdsGT hρ] with l hl hr
  have hd := (hder l hl.1 hl.2).1.deriv
  have hn : (l ^ q) ^ n = l := Real.rpow_inv_natCast_pow hl.1.le germ.ramification_pos.ne'
  have hp : l ^ (q - 1) * l = l ^ q := by rw [← Real.rpow_add_one hl.1.ne', sub_add_cancel]
  refine ⟨hv l hr, ?_⟩
  rw [hv l hr, hd]
  dsimp only [w]
  rw [hn, ← hp]
  ring
theorem expected_discounted_local_matrix
    (G : StochasticGame (Fin 2)) [Fintype G.State] [∀ i, Fintype (G.Act i)]
    (σ : G.BehaviorProfile) (s₀ : G.State) (t : ℕ) (l : ℝ) (V : G.State → ℝ) :
    l * G.expectedStagePayoff σ s₀ t 0 + (1 - l) * G.expectedStateValue σ s₀ (t + 1) V =
      expect (G.histDist σ s₀ t) (fun h =>
        MinimaxLoomis.E (fun i j => l * G.rowStagePayoff h.2 i j +
          (1 - l) * expect (G.pairTransition h.2 i j) V)
          (stdSimplexEquiv (σ 0 t h)) (stdSimplexEquiv (σ 1 t h))) := by
  rw [expectedStagePayoff, expectedStateValue_succ, ← zz01, ← zz01,
    ← expect_add]
  apply congrArg (expect _)
  funext h
  rw [stageEUAt, ← zz01, ← zz01, ← expect_add]
  have hpair : G.pairMixedActionProfile (σ 0 t h) (σ 1 t h) = fun i => σ i t h := by
    funext i
    fin_cases i <;> rfl
  simpa only [stageActionDist, Equiv.symm_apply_apply, hpair, MinimaxLoomis.E, rowStagePayoff,
    pairTransition] using
    G.zz0z (stdSimplexEquiv (σ 0 t h)) (stdSimplexEquiv (σ 1 t h))
      (fun a => l * G.stagePayoff h.2 a 0 + (1 - l) * expect (G.transition h.2 a) V)
theorem exists_selected_behavioral_bellman_step
    (G : StochasticGame (Fin 2)) [Fintype G.State] [∀ i, Fintype (G.Act i)]
    [∀ i, Nonempty (G.Act i)] (hzs : G.IsZeroSum) :
    let V := G.discountedShapleyRateValue
    let W := fun l s => V l s - l * (1 - l) * deriv (fun t => V t s) l
    ∃ (x : ℝ → G.StationaryMixedProfile) (q C : ℝ), 0 < q ∧ 0 < C ∧
      ∀ᶠ l in 𝓝[>] (0 : ℝ),
      (∀ s, |W l s - expect (G.stationaryStateKernel (x l) s) (W l)| ≤ C * l ^ (1 + q)) ∧
      ∀ (σ : G.BehaviorProfile) (s₀ : G.State) (t : ℕ),
        let current := G.expectedStateValue σ s₀ t (V l)
        let next := l * G.expectedStagePayoff σ s₀ t 0 +
          (1 - l) * G.expectedStateValue σ s₀ (t + 1) (V l)
        ((∀ h, σ 0 t h = x l h.2 0) → current ≤ next) ∧
          ((∀ h, σ 1 t h = x l h.2 1) → next ≤ current) := by
  obtain ⟨x, q, C, hq, hC, hx⟩ := G.exists_selected_corrected_value_drift hzs
  refine ⟨x, q, C, hq, hC, ?_⟩
  filter_upwards [hx] with l hl
  refine ⟨fun s => (hl s).2.2, fun σ s₀ t => ?_⟩
  dsimp only
  rw [G.expected_discounted_local_matrix, expectedStateValue]
  constructor
  · intro hrow
    apply expect_mono
    intro h
    rw [hrow]
    exact (hl h.2).1.2 _
  · intro hcol
    apply expect_mono
    intro h
    rw [hcol]
    exact (hl h.2).1.1 _
structure WeightedSaddleData (G : StochasticGame (Fin 2))
    [Fintype G.State] [∀ i, Fintype (G.Act i)] [∀ i, Nonempty (G.Act i)] where
  action : ℝ → G.StationaryMixedProfile
  value : ℝ → G.State → ℝ
  corrected : ℝ → G.State → ℝ
  exponent : ℝ
  radius : ℝ
  bound : ℝ
  exponent_pos : 0 < exponent
  exponent_lt_one : exponent < 1
  radius_pos : 0 < radius
  bound_nonneg : 0 ≤ bound
  endpoint : corrected 0 = value 0
  discounted : ∀ l ∈ Ioo 0 radius, value l = G.discountedShapleyRateValue l
  variation : ∀ l ∈ Ico 0 radius, ∀ m ∈ Ico 0 radius, ∀ s,
    max |value l s - value m s| |corrected l s - corrected m s| ≤
      bound * |l ^ exponent - m ^ exponent|
  drift : ∀ l ∈ Ioo 0 radius, ∀ s,
    |corrected l s - expect (G.stationaryStateKernel (action l) s) (corrected l)| ≤
      bound * l ^ (1 + exponent)
  bellman : ∀ l ∈ Ioo 0 radius, ∀ (σ : G.BehaviorProfile) (s₀ : G.State) (t : ℕ),
    let current := G.expectedStateValue σ s₀ t (value l)
    let next := l * G.expectedStagePayoff σ s₀ t 0 +
      (1 - l) * G.expectedStateValue σ s₀ (t + 1) (value l)
    ((∀ h, σ 0 t h = action l h.2 0) → current ≤ next) ∧
      ((∀ h, σ 1 t h = action l h.2 1) → next ≤ current)
theorem nonempty_weightedSaddleData
    (G : StochasticGame (Fin 2)) [Fintype G.State] [∀ i, Fintype (G.Act i)]
    [∀ i, Nonempty (G.Act i)] (hzs : G.IsZeroSum) : Nonempty (WeightedSaddleData G) := by
  classical
  obtain ⟨x, p, D, hp, hD, hx⟩ := G.exists_selected_behavioral_bellman_step hzs
  obtain ⟨q, f, w, hq, hfw, he⟩ := G.exists_analytic_reparam_corrected_value hzs
  let F := fun t : ℝ => fun s : G.State => (f s t, w s t)
  have hF : AnalyticAt ℝ F 0 := analyticAt_pi_iff.mpr fun s => (hfw s).1.prod (hfw s).2.1
  obtain ⟨a, r, C, ha, hab, hr, hC, hmod⟩ :=
    _root_.Math.exists_lipschitz_power_reparam hF hq (lt_min hp zero_lt_one)
  obtain ⟨b, hb, hs⟩ := mem_nhdsGT_iff_exists_Ioo_subset.mp (hx.and he)
  let ρ := min b (min r 1)
  have hsmall (l : ℝ) (hl : l ∈ Ioo 0 ρ) : l ∈ Ioo (0 : ℝ) b :=
    ⟨hl.1, hl.2.trans_le (min_le_left _ _)⟩
  have hval (l : ℝ) (hl : l ∈ Ioo 0 ρ) :
      (fun s => f s (l ^ q)) = G.discountedShapleyRateValue l :=
    funext fun s => ((hs (hsmall l hl)).2 s).1.symm
  have hr' : ρ ≤ r := (min_le_right _ _).trans (min_le_left _ _)
  refine ⟨⟨x, fun l s => f s (l ^ q), fun l s => w s (l ^ q), a, ρ, max C D, ha,
    hab.trans_le (min_le_right _ _), lt_min hb (lt_min hr zero_lt_one),
    hC.trans (le_max_left _ _), ?_, hval, fun l hl m hm s => ((norm_le_pi_norm
      (F (l ^ q) - F (m ^ q)) s).trans (hmod l ⟨hl.1, hl.2.trans_le hr'⟩ m
        ⟨hm.1, hm.2.trans_le hr'⟩)).trans
      (mul_le_mul_of_nonneg_right (le_max_left C D) (abs_nonneg _)), ?_,
    fun l hl => by simpa only [hval l hl] using (hs (hsmall l hl)).1.2⟩⟩
  · funext s
    simpa only [Real.zero_rpow hq.ne'] using (hfw s).2.2.symm
  · intro l hl s
    have hs' := hs (hsmall l hl)
    have hw : (fun z => w z (l ^ q)) = fun z => G.discountedShapleyRateValue l z -
        l * (1 - l) * deriv (fun t => G.discountedShapleyRateValue t z) l :=
      funext fun z => (hs'.2 z).2.symm
    change |(fun z => w z (l ^ q)) s - _| ≤ _
    rw [hw]
    exact (hs'.1.1 s).trans (mul_le_mul (le_max_right C D) (Real.rpow_le_rpow_of_exponent_ge hl.1
      (hl.2.le.trans ((min_le_right _ _).trans (min_le_right _ _)))
      (by linarith [hab.trans_le (min_le_left p 1)])) (Real.rpow_nonneg hl.1.le _)
      (hD.le.trans (le_max_right _ _)))
namespace WeightedSaddleData
variable {G : StochasticGame (Fin 2)} [Fintype G.State] [∀ i, Fintype (G.Act i)]
  [∀ i, Nonempty (G.Act i)] (D : WeightedSaddleData G)
private theorem expected_variation (σ : G.BehaviorProfile) (s₀ : G.State) (t : ℕ) {u v : ℝ}
    (hu : u ∈ Ico 0 D.radius) (hv : v ∈ Ico 0 D.radius) (F : ℝ → G.State → ℝ)
    (hF : F = D.value ∨ F = D.corrected) :
    |G.expectedStateValue σ s₀ t (F u) - G.expectedStateValue σ s₀ t (F v)| ≤
      D.bound * |u ^ D.exponent - v ^ D.exponent| := by
  unfold expectedStateValue
  rw [← expect_sub]
  apply zz06
  intro h
  rcases hF with rfl | rfl
  · exact (le_max_left _ _).trans (D.variation u hu v hv h.2)
  · exact (le_max_right _ _).trans (D.variation u hu v hv h.2)
private theorem expected_corrected_step (σ : G.BehaviorProfile) (s₀ : G.State) (t : ℕ)
    {l : ℝ} (hl : l ∈ Ioo 0 D.radius) (hσ : ∀ i h, σ i t h = D.action l h.2 i) :
    |G.expectedStateValue σ s₀ (t + 1) (D.corrected l) -
      G.expectedStateValue σ s₀ t (D.corrected l)| ≤ D.bound * l ^ (1 + D.exponent) := by
  rw [expectedStateValue_succ, expectedStateValue, ← expect_sub]
  apply zz06
  intro h
  have hh : G.stageActionDist σ h = pmfPi (D.action l h.2) := by
    unfold stageActionDist
    congr 1
    exact funext fun i => hσ i h
  rw [hh, abs_sub_comm]
  simpa only [stationaryStateKernel, expect_bind] using D.drift l hl h.2
theorem prefix_bellman (e : Math.DecreasingEvaluation) (σ : G.BehaviorProfile)
    (s₀ : G.State) (k : ℕ) (hl : ∀ m ≤ k, e.rate m ∈ Ioo 0 D.radius) :
    let U := ∑ m ∈ Finset.range k, e.weight m * G.expectedStagePayoff σ s₀ m 0
    let residual := e.remaining k * G.expectedStateValue σ s₀ k (D.value (e.rate k))
    let initial := D.value (e.rate 0) s₀
    let err := D.bound * (e.weight 0 ^ D.exponent + e.weight 0 ^ D.exponent / (1 - D.exponent))
    ((∀ m < k, ∀ h, σ 0 m h = D.action (e.rate m) h.2 0) → initial ≤ U + residual + err) ∧
      ((∀ m < k, ∀ h, σ 1 m h = D.action (e.rate m) h.2 1) → U + residual ≤ initial + err) := by
  let A := fun m => e.remaining m * G.expectedStateValue σ s₀ m (D.value (e.rate m))
  let p := fun m => e.weight m * G.expectedStagePayoff σ s₀ m 0
  let c := fun m => D.bound *
    (e.remaining (m + 1) * |e.rate (m + 1) ^ D.exponent - e.rate m ^ D.exponent|)
  have hcost : ∑ m ∈ Finset.range k, c m ≤
      D.bound * (e.weight 0 ^ D.exponent + e.weight 0 ^ D.exponent / (1 - D.exponent)) := by
    unfold c
    rw [← Finset.mul_sum]
    exact mul_le_mul_of_nonneg_left (e.sum_rate_variation D.exponent_pos D.exponent_lt_one k)
      D.bound_nonneg
  have hlocal (m : ℕ) (hm : m < k) :
      ((∀ h, σ 0 m h = D.action (e.rate m) h.2 0) → A m - A (m + 1) ≤ p m + c m) ∧
      ((∀ h, σ 1 m h = D.action (e.rate m) h.2 1) → p m ≤ (A m - A (m + 1)) + c m) := by
    have h := D.bellman (e.rate m) (hl m hm.le) σ s₀ m
    let E := fun u => G.expectedStateValue σ s₀ (m + 1) (D.value u)
    have hh := abs_le.mp (D.expected_variation σ s₀ (m + 1)
      (show e.rate (m + 1) ∈ Ico 0 D.radius from ⟨(e.rate_mem _).1, (hl _ hm).2⟩)
      (show e.rate m ∈ Ico 0 D.radius from ⟨(e.rate_mem _).1, (hl _ hm.le).2⟩) D.value
      (Or.inl rfl))
    have hlow := mul_le_mul_of_nonneg_left hh.1 (e.zz02 (m + 1))
    have hup := mul_le_mul_of_nonneg_left hh.2 (e.zz02 (m + 1))
    have hid : e.remaining m *
        (e.rate m * G.expectedStagePayoff σ s₀ m 0 + (1 - e.rate m) * E (e.rate m)) =
        p m + e.remaining (m + 1) * E (e.rate m) := by
      rw [mul_add, ← mul_assoc, e.zz2f, ← mul_assoc, ← e.zz38]
    constructor
    · intro hσ
      have hb := mul_le_mul_of_nonneg_left (h.1 hσ) (e.zz02 m)
      change A m ≤ _ at hb
      rw [hid] at hb
      dsimp only [A, c, E, p] at *
      linarith only [hb, hlow]
    · intro hσ
      have hb := mul_le_mul_of_nonneg_left (h.2 hσ) (e.zz02 m)
      change _ ≤ A m at hb
      rw [hid] at hb
      dsimp only [A, c, E, p] at *
      linarith only [hb, hup]
  have hzero : A 0 = D.value (e.rate 0) s₀ := by simp [A]
  constructor
  · intro hσ
    have h := Finset.sum_le_sum (s := Finset.range k) (fun m hm =>
      (hlocal m (Finset.mem_range.mp hm)).1 (hσ m (Finset.mem_range.mp hm)))
    rw [Math.sum_range_sub_succ, Finset.sum_add_distrib, hzero] at h
    change _ ≤ (∑ m ∈ Finset.range k, p m) + A k + _
    linarith only [h, hcost]
  · intro hσ
    have h := Finset.sum_le_sum (s := Finset.range k) (fun m hm =>
      (hlocal m (Finset.mem_range.mp hm)).2 (hσ m (Finset.mem_range.mp hm)))
    rw [Finset.sum_add_distrib, Math.sum_range_sub_succ, hzero] at h
    change (∑ m ∈ Finset.range k, p m) + A k ≤ _
    linarith only [h, hcost]
theorem prefix_corrected_drift (e : Math.DecreasingEvaluation) (σ : G.BehaviorProfile)
    (s₀ : G.State) (k : ℕ) (hl : ∀ m ≤ k, e.rate m ∈ Ioo 0 D.radius)
    (hσ : ∀ m < k, ∀ i h, σ i m h = D.action (e.rate m) h.2 i) :
    e.remaining k * |G.expectedStateValue σ s₀ k (D.corrected (e.rate k)) -
        D.corrected (e.rate 0) s₀| ≤
      D.bound * (e.weight 0 ^ D.exponent + 2 * (e.weight 0 ^ D.exponent / (1 - D.exponent))) := by
  let A := fun m => G.expectedStateValue σ s₀ m (D.corrected (e.rate m))
  let power := fun m => e.remaining m * e.rate m ^ (1 + D.exponent)
  let switch := fun m => e.remaining (m + 1) * |e.rate (m + 1) ^ D.exponent - e.rate m ^ D.exponent|
  have hlocal (m : ℕ) (hm : m < k) :
      e.remaining k * |A (m + 1) - A m| ≤ D.bound * (switch m + power m) := by
    let B := G.expectedStateValue σ s₀ (m + 1) (D.corrected (e.rate m))
    have hv := D.expected_variation σ s₀ (m + 1)
      (show e.rate (m + 1) ∈ Ico 0 D.radius from ⟨(e.rate_mem _).1, (hl _ hm).2⟩)
      (show e.rate m ∈ Ico 0 D.radius from ⟨(e.rate_mem _).1, (hl _ hm.le).2⟩)
      D.corrected (Or.inr rfl)
    have hd := D.expected_corrected_step σ s₀ m (hl _ hm.le) (hσ m hm)
    change |A (m + 1) - B| ≤ _ at hv
    change |B - A m| ≤ _ at hd
    have ht := (abs_sub_le (A (m + 1)) B (A m)).trans (add_le_add hv hd)
    apply (mul_le_mul_of_nonneg_left ht (e.zz02 k)).trans
    unfold switch power
    rw [mul_add, mul_add]
    apply add_le_add <;> rw [mul_left_comm] <;> refine mul_le_mul_of_nonneg_left
      (mul_le_mul_of_nonneg_right (e.remaining_antitone ?_) ?_) D.bound_nonneg
    exacts [hm, abs_nonneg _, hm.le, Real.rpow_nonneg (e.rate_mem _).1 _]
  have hz : A 0 = D.corrected (e.rate 0) s₀ := by simp [A]
  change e.remaining k * |A k - _| ≤ _
  rw [← hz, ← Finset.sum_range_sub A]
  calc
    _ ≤ e.remaining k * ∑ m ∈ Finset.range k, |A (m + 1) - A m| :=
      mul_le_mul_of_nonneg_left (Finset.abs_sum_le_sum_abs _ _) (e.zz02 _)
    _ = _ := Finset.mul_sum _ _ _
    _ ≤ _ := Finset.sum_le_sum fun m hm => hlocal m (Finset.mem_range.mp hm)
    _ ≤ _ := by
      rw [← Finset.mul_sum, Finset.sum_add_distrib]
      apply mul_le_mul_of_nonneg_left _ D.bound_nonneg
      have h₁ := e.sum_rate_variation D.exponent_pos D.exponent_lt_one k
      have h₂ := e.sum_rate_power D.exponent_pos D.exponent_lt_one k
      change (∑ m ∈ Finset.range k, switch m) ≤ _ at h₁
      change (∑ m ∈ Finset.range k, power m) ≤ _ at h₂
      linarith only [h₁, h₂]
private theorem endpoint_error (e : Math.DecreasingEvaluation) (σ : G.BehaviorProfile)
    (s₀ : G.State) (k : ℕ) (hl : e.rate k ∈ Ioo 0 D.radius)
    (F : ℝ → G.State → ℝ) (hF : F = D.value ∨ F = D.corrected) :
    |e.remaining k * (G.expectedStateValue σ s₀ k (F (e.rate k)) -
        G.expectedStateValue σ s₀ k (D.value 0))| ≤ D.bound * e.weight 0 ^ D.exponent := by
  have hf : F 0 = D.value 0 := hF.elim (fun h => h ▸ rfl) (fun h => h ▸ D.endpoint)
  have hh := D.expected_variation σ s₀ k (show e.rate k ∈ Ico 0 D.radius from ⟨hl.1.le, hl.2⟩)
    (show (0 : ℝ) ∈ Ico 0 D.radius from ⟨le_rfl, D.radius_pos⟩) F hF
  rw [hf, Real.zero_rpow D.exponent_pos.ne', sub_zero,
    abs_of_nonneg (Real.rpow_nonneg hl.1.le _)] at hh
  rw [abs_mul, abs_of_nonneg (e.zz02 _)]
  calc
    _ ≤ _ := mul_le_mul_of_nonneg_left hh (e.zz02 k)
    _ = D.bound * (e.remaining k * e.rate k ^ D.exponent) := by ring
    _ ≤ _ := mul_le_mul_of_nonneg_left
      (e.remaining_mul_rate_power_le D.exponent_pos D.exponent_lt_one k) D.bound_nonneg
noncomputable def smallRateError (e : Math.DecreasingEvaluation) : ℝ :=
  D.bound * (6 * e.weight 0 ^ D.exponent + 3 * (e.weight 0 ^ D.exponent / (1 - D.exponent)))
theorem small_rate_prefix (e : Math.DecreasingEvaluation) (σ : G.BehaviorProfile)
    (s₀ : G.State) (k : ℕ) (hl : ∀ m ≤ k, e.rate m ∈ Ioo 0 D.radius) :
    let U := ∑ m ∈ Finset.range k, e.weight m * G.expectedStagePayoff σ s₀ m 0
    let v := D.value 0 s₀
    let residual := e.remaining k * G.expectedStateValue σ s₀ k (D.value 0)
    let follows := fun i => ∀ m < k, ∀ h, σ i m h = D.action (e.rate m) h.2 i
    (follows 0 → v ≤ U + residual + D.smallRateError e) ∧
      (follows 1 → U + residual ≤ v + D.smallRateError e) ∧
      ((∀ i, follows i) → |U - (1 - e.remaining k) * v| ≤ D.smallRateError e) := by
  let R := e.remaining k
  let v := D.value 0 s₀
  let V := G.expectedStateValue σ s₀ k (D.value (e.rate k))
  let W := G.expectedStateValue σ s₀ k (D.corrected (e.rate k))
  let Z := G.expectedStateValue σ s₀ k (D.value 0)
  let U := ∑ m ∈ Finset.range k, e.weight m * G.expectedStagePayoff σ s₀ m 0
  let T := e.weight 0 ^ D.exponent
  let P := T / (1 - D.exponent)
  have hT : 0 ≤ D.bound * T := mul_nonneg D.bound_nonneg (Real.rpow_nonneg (e.nonneg 0) _)
  have hP : 0 ≤ D.bound * P := mul_nonneg D.bound_nonneg
    (div_nonneg (Real.rpow_nonneg (e.nonneg 0) _) (sub_nonneg.mpr D.exponent_lt_one.le))
  have hR : 0 ≤ R := e.zz02 k
  have hR1 : R ≤ 1 := by
    simpa only [R, Math.DecreasingEvaluation.zz4a] using e.remaining_antitone k.zero_le
  have hV := abs_le.mp (D.endpoint_error e σ s₀ k (hl _ le_rfl) _ (Or.inl rfl))
  have hW := abs_le.mp (D.endpoint_error e σ s₀ k (hl _ le_rfl) _ (Or.inr rfl))
  have h₀ := D.endpoint_error e σ s₀ 0 (hl _ k.zero_le) _ (Or.inl rfl)
  have hw₀ := D.endpoint_error e σ s₀ 0 (hl _ k.zero_le) _ (Or.inr rfl)
  simp only [Math.DecreasingEvaluation.zz4a, one_mul, expectedStateValue_zero] at h₀ hw₀
  have h₀' := abs_le.mp h₀
  have hw₀' : |R * (D.corrected (e.rate 0) s₀ - v)| ≤ D.bound * T := by
    rw [abs_mul, abs_of_nonneg hR]
    exact (mul_le_mul_of_nonneg_left hw₀ hR).trans
      ((mul_le_mul_of_nonneg_right hR1 hT).trans_eq (one_mul _))
  have hw₀'' := abs_le.mp hw₀'
  change -_ ≤ R * (V - Z) ∧ R * (V - Z) ≤ _ at hV
  change -_ ≤ R * (W - Z) ∧ R * (W - Z) ≤ _ at hW
  have h := D.prefix_bellman e σ s₀ k hl
  dsimp only at h ⊢
  change (_ → D.value (e.rate 0) s₀ ≤ U + R * V + D.bound * (T + P)) ∧
    (_ → U + R * V ≤ D.value (e.rate 0) s₀ + D.bound * (T + P)) at h
  change -_ ≤ D.value (e.rate 0) s₀ - v ∧ D.value (e.rate 0) s₀ - v ≤ _ at h₀'
  change (_ → v ≤ U + R * Z + D.bound * (6 * T + 3 * P)) ∧
    (_ → U + R * Z ≤ v + D.bound * (6 * T + 3 * P)) ∧
    (_ → |U - (1 - R) * v| ≤ D.bound * (6 * T + 3 * P))
  refine ⟨fun hh => ?_, fun hh => ?_, fun hh => ?_⟩
  · linarith only [h.1 hh, h₀'.1, hV.2, hT, hP]
  · linarith only [h.2 hh, h₀'.2, hV.1, hT, hP]
  · have hjoint := D.prefix_corrected_drift e σ s₀ k hl (fun m hm i => hh i m hm)
    change R * |W - D.corrected (e.rate 0) s₀| ≤ D.bound * (T + 2 * P) at hjoint
    rw [← abs_of_nonneg hR, ← abs_mul] at hjoint
    have hj := abs_le.mp hjoint
    refine abs_le.mpr ⟨?_, ?_⟩
    · linarith only [h.1 (hh 0), h₀'.1, hV.2, hW.1, hj.2, hw₀''.2, hT]
    · linarith only [h.2 (hh 1), h₀'.2, hV.1, hW.2, hj.1, hw₀''.1, hT]
noncomputable def errorBound (B d : ℝ) : ℝ :=
  D.bound * (6 * d ^ D.exponent + 3 * (d ^ D.exponent / (1 - D.exponent))) +
    2 * (d / D.radius + d) * B
theorem all_prefixes (e : Math.DecreasingEvaluation) (hd : e.weight 0 < D.radius)
    (σ : G.BehaviorProfile) (s₀ : G.State) (B : ℝ)
    (hpay : ∀ s a, |G.stagePayoff s a 0| ≤ B) (hv : ∀ s, |D.value 0 s| ≤ B) (k : ℕ) :
    let U := e.prefixPayoff (fun m => G.expectedStagePayoff σ s₀ m 0) k
    let v := D.value 0 s₀
    let follows := fun i => ∀ m < k, ∀ h, σ i m h = D.action (e.rate m) h.2 i
    (follows 0 → v ≤ U + e.remaining k * B + D.errorBound B (e.weight 0)) ∧
      (follows 1 → U - e.remaining k * B ≤ v + D.errorBound B (e.weight 0)) ∧
      ((∀ i, follows i) → |U - (1 - e.remaining k) * v| ≤ D.errorBound B (e.weight 0)) := by
  obtain ⟨n, hnk, hl, htail⟩ := e.exists_small_rate_prefix D.radius_pos hd k
  let u := fun m => e.prefixPayoff (fun t => G.expectedStagePayoff σ s₀ t 0) m
  let v := D.value 0 s₀
  let Z := G.expectedStateValue σ s₀ n (D.value 0)
  let M := e.weight 0 / D.radius + e.weight 0
  have hB : 0 ≤ B := (abs_nonneg _).trans (hv s₀)
  have htail' : e.remaining n - e.remaining k ≤ M := by
    rcases htail with rfl | h
    · simpa only [sub_self] using
        add_nonneg (div_nonneg (e.nonneg _) D.radius_pos.le) (e.nonneg _)
    · linarith only [h, e.zz02 k]
  have htailB := mul_le_mul_of_nonneg_right htail' hB
  have hZ : |Z| ≤ B := zz06 _ _ (fun h => hv h.2)
  have hZ' := abs_le.mp hZ
  have hv' := abs_le.mp (hv s₀)
  have hhi := mul_le_mul_of_nonneg_left hZ'.2 (e.zz02 n)
  have hlo := mul_le_mul_of_nonneg_left hZ'.1 (e.zz02 n)
  have hΔ := abs_le.mp (e.abs_prefix_sub_le
    (fun m => G.zz10 hpay σ s₀ m) hnk)
  change -_ ≤ u k - u n ∧ u k - u n ≤ _ at hΔ
  have h := D.small_rate_prefix e σ s₀ n hl
  change (_ → v ≤ u n + e.remaining n * Z + _) ∧
    (_ → u n + e.remaining n * Z ≤ v + _) ∧ (_ → |u n - (1 - e.remaining n) * v| ≤ _) at h
  change (_ → v ≤ u k + e.remaining k * B + (D.smallRateError e + 2 * M * B)) ∧
    (_ → u k - e.remaining k * B ≤ v + (D.smallRateError e + 2 * M * B)) ∧
    (_ → |u k - (1 - e.remaining k) * v| ≤ D.smallRateError e + 2 * M * B)
  refine ⟨fun hf => ?_, fun hf => ?_, fun hf => ?_⟩
  · have h₁ := h.1 (fun m hm => hf m (hm.trans_le hnk))
    linarith only [h₁, hΔ.1, hhi, htailB]
  · have h₁ := h.2.1 (fun m hm => hf m (hm.trans_le hnk))
    linarith only [h₁, hΔ.2, hlo, htailB]
  · have h₁ := abs_le.mp (h.2.2 (fun i m hm => hf i m (hm.trans_le hnk)))
    have hr := sub_nonneg.mpr (e.remaining_antitone hnk)
    have hup := mul_le_mul_of_nonneg_left hv'.2 hr
    have hdown := mul_le_mul_of_nonneg_left hv'.1 hr
    refine abs_le.mpr ⟨?_, ?_⟩
    · linarith only [h₁.1, hΔ.1, hup, htailB]
    · linarith only [h₁.2, hΔ.2, hdown, htailB]
theorem discounted_value_limit (s : G.State) :
    Tendsto (fun l => G.discountedShapleyRateValue l s) (𝓝[>] (0 : ℝ)) (𝓝 (D.value 0 s)) := by
  refine Metric.tendsto_nhds.mpr fun ε hε => ?_
  have hpow := (Real.continuousAt_rpow_const 0 D.exponent (Or.inr D.exponent_pos.le)).tendsto
  rw [Real.zero_rpow D.exponent_pos.ne'] at hpow
  have hL := (hpow.const_mul D.bound).mono_left (show 𝓝[>] (0 : ℝ) ≤ 𝓝 0 from inf_le_left)
  rw [mul_zero] at hL
  filter_upwards [Ioo_mem_nhdsGT D.radius_pos, hL.eventually_lt_const hε] with l hl h
  rw [Real.dist_eq, ← D.discounted l hl]
  have hvar := (le_max_left _ _).trans (D.variation l ⟨hl.1.le, hl.2⟩ 0 ⟨le_rfl, D.radius_pos⟩ s)
  rw [Real.zero_rpow D.exponent_pos.ne', sub_zero,
    abs_of_nonneg (Real.rpow_nonneg hl.1.le _)] at hvar
  exact hvar.trans_lt h
theorem eventually_errorBound_lt (B : ℝ) {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ d in 𝓝[>] (0 : ℝ), D.errorBound B d + d * B < ε := by
  have hp := Real.continuous_rpow_const D.exponent_pos.le
  have h : Continuous (fun d => D.errorBound B d + d * B) := by
    unfold errorBound
    fun_prop (disch := positivity)
  have hz : D.errorBound B 0 + 0 * B = 0 := by simp [errorBound, Real.zero_rpow D.exponent_pos.ne']
  have ht := (h.tendsto 0).mono_left (show 𝓝[>] (0 : ℝ) ≤ 𝓝 0 from inf_le_left)
  rw [hz] at ht
  exact ht.eventually_lt_const hε
theorem whole_security (e : Math.DecreasingEvaluation) (hd : e.weight 0 < D.radius)
    (σ : G.BehaviorProfile) (s₀ : G.State) (B : ℝ)
    (hpay : ∀ s a, |G.stagePayoff s a 0| ≤ B) (hv : ∀ s, |D.value 0 s| ≤ B) :
    let U := ∑' m, e.weight m * G.expectedStagePayoff σ s₀ m 0
    let follows := fun i => ∀ m h, σ i m h = D.action (e.rate m) h.2 i
    (follows 0 → D.value 0 s₀ - D.errorBound B (e.weight 0) ≤ U) ∧
      (follows 1 → U ≤ D.value 0 s₀ + D.errorBound B (e.weight 0)) := by
  have hlim := (e.summable_weight_mul
    (fun m => G.zz10 hpay σ s₀ m)).hasSum.tendsto_sum_nat
  have htail := e.remaining_tendsto.mul_const B
  rw [zero_mul] at htail
  constructor
  · intro hσ
    have h := hlim.add htail
    rw [add_zero] at h
    refine ge_of_tendsto' h fun k => ?_
    have hh := (D.all_prefixes e hd σ s₀ B hpay hv k).1 (fun m _ => hσ m)
    unfold Math.DecreasingEvaluation.prefixPayoff at hh
    linarith only [hh]
  · intro hσ
    have h := hlim.sub htail
    rw [sub_zero] at h
    exact le_of_tendsto' h fun k => (D.all_prefixes e hd σ s₀ B hpay hv k).2.1 (fun m _ => hσ m)
end WeightedSaddleData
def relativeWeightProfile (G : StochasticGame (Fin 2))
    (x : ℝ → G.StationaryMixedProfile) (e : Math.DecreasingEvaluation) : G.BehaviorProfile :=
  fun i m h => x (e.rate m) h.2 i
theorem exists_markov_constant_payoff
    (G : StochasticGame (Fin 2)) [Fintype G.State] [∀ i, Fintype (G.Act i)]
    [∀ i, Nonempty (G.Act i)] (hzs : G.IsZeroSum) :
    ∃ (v : G.State → ℝ) (x : ℝ → G.StationaryMixedProfile),
      (∀ s, Tendsto (fun l => G.discountedShapleyRateValue l s) (𝓝[>] (0 : ℝ)) (𝓝 (v s))) ∧
      ∀ ε > 0, ∃ δ > 0, ∀ (e : Math.DecreasingEvaluation), e.weight 0 ≤ δ → ∀ s₀,
        let σ := G.relativeWeightProfile x e
        let payoff := fun τ : G.BehaviorProfile =>
          ∑' m, e.weight m * G.expectedStagePayoff τ s₀ m 0
        (∀ τ : G.BehaviorStrategy 1, v s₀ - ε ≤ payoff (Function.update σ 1 τ)) ∧
        (∀ τ : G.BehaviorStrategy 0, payoff (Function.update σ 0 τ) ≤ v s₀ + ε) ∧
        (∀ k, |e.prefixPayoff (fun m => G.expectedStagePayoff σ s₀ m 0) k -
          (1 - e.remaining k) * v s₀| ≤ ε) ∧
        ∀ t ∈ Icc (0 : ℝ) 1,
          |e.headPayoff (fun m => G.expectedStagePayoff σ s₀ m 0) t - t * v s₀| ≤ ε := by
  classical
  obtain ⟨D⟩ := G.nonempty_weightedSaddleData hzs
  obtain ⟨B₁, hb₁⟩ := zz0c
    (fun p : G.State × G.JointAct => G.stagePayoff p.1 p.2 0)
  obtain ⟨B₂, hb₂⟩ := zz0c (D.value 0)
  let B := max 0 (max B₁ B₂)
  have hB : 0 ≤ B := le_max_left _ _
  have hpay s a : |G.stagePayoff s a 0| ≤ B :=
    (hb₁ (s, a)).trans ((le_max_left _ _).trans (le_max_right _ _))
  have hv s : |D.value 0 s| ≤ B := (hb₂ s).trans ((le_max_right _ _).trans (le_max_right _ _))
  refine ⟨D.value 0, D.action, D.discounted_value_limit, fun ε hε => ?_⟩
  obtain ⟨r, hr, he⟩ := mem_nhdsGT_iff_exists_Ioo_subset.mp (D.eventually_errorBound_lt B hε)
  have hmin := lt_min hr D.radius_pos
  refine ⟨min r D.radius / 2, half_pos hmin, fun e hd s₀ => ?_⟩
  have hd' := hd.trans_lt (half_lt_self hmin)
  have hdρ := hd'.trans_le (min_le_right _ _)
  have hε' := he (show e.weight 0 ∈ Ioo 0 r from
    ⟨e.zz2r (by simp), hd'.trans_le (min_le_left _ _)⟩)
  change D.errorBound B (e.weight 0) + e.weight 0 * B < ε at hε'
  have herr : D.errorBound B (e.weight 0) ≤ ε := by
    linarith only [hε', mul_nonneg (e.nonneg 0) hB]
  let σ := G.relativeWeightProfile D.action e
  have hp k := (D.all_prefixes e hdρ σ s₀ B hpay hv k).2.2 (fun _ _ _ _ => rfl)
  refine ⟨fun τ => ?_, fun τ => ?_, fun k => (hp k).trans herr, fun t ht => ?_⟩
  · refine (sub_le_sub_left herr _).trans
      ((D.whole_security e hdρ (Function.update σ 1 τ) s₀ B hpay hv).1 fun m h => ?_)
    rw [Function.update_of_ne (by decide : (0 : Fin 2) ≠ 1)]
    rfl
  · refine ((D.whole_security e hdρ (Function.update σ 0 τ) s₀ B hpay hv).2 fun m h => ?_).trans
      (add_le_add_right herr _)
    rw [Function.update_of_ne (by decide : (1 : Fin 2) ≠ 0)]
    rfl
  · exact (e.abs_headPayoff_sub_le (fun m => G.zz10 hpay σ s₀ m)
      (hv s₀) hp ht).trans hε'.le
end StochasticGame
end GameTheory
end

-- adapter: the posted game, strategies and payoffs as UniformEquilibrium objects
section
namespace OMA.S_arxiv_2003_02663
open Filter Topology
variable {K I J : Type} [Fintype K] [Fintype I] [Fintype J]
open GameTheory (StochasticGame)
open Math.Probability Math.ProbabilityMassFunction
open GameTheory.Math.Probability (mem_simplexWeights)
noncomputable section
private abbrev Acts (I J : Type) (p : Fin 2) : Type :=
  match p.val with
  | 0 => I
  | _ + 1 => J
private abbrev native (G : Game K I J) : StochasticGame (Fin 2) where
  State := K
  Act := Acts I J
  stagePayoff s a := ![G.g s (a 0) (a 1), -G.g s (a 0) (a 1)]
  transition s a := ofVector (G.q s (a 0) (a 1))
    (mem_simplexWeights.mpr ⟨G.q_nonneg _ _ _, G.q_sum _ _ _⟩)
  discount := 0
  discount_nonneg := le_rfl
  discount_lt_one := zero_lt_one
private instance nativeAct (p : Fin 2) : Fintype (Acts I J p) :=
  match p with
  | ⟨0, _⟩ => ‹Fintype I›
  | ⟨_ + 1, _⟩ => ‹Fintype J›
private instance nativeInhabited [Nonempty I] [Nonempty J] (p : Fin 2) : Nonempty (Acts I J p) :=
  match p with
  | ⟨0, _⟩ => ‹Nonempty I›
  | ⟨_ + 1, _⟩ => ‹Nonempty J›
omit [Fintype I] [Fintype J] in
private theorem native_zeroSum (G : Game K I J) : (native G).IsZeroSum := fun _ _ => rfl
private def historyList (G : Game K I J) {n : ℕ} (h : (native G).Hist n) :
    List (K × I × J) :=
  (List.ofFn (fun m => ((h.1 m).1, (h.1 m).2 0, (h.1 m).2 1))).reverse
omit [Fintype I] [Fintype J] in
private theorem historyList_cons (G : Game K I J) {n : ℕ} (h : (native G).Hist n)
    (s : K) (a : (native G).JointAct) :
    historyList G ((native G).consHist (s, a) h) =
      historyList G h ++ [(s, (a 0 : I), (a 1 : J))] := by
  simp [historyList, StochasticGame.consHist, List.ofFn_succ]
private def nativeStrategy (G : Game K I J) (p : Fin 2)
    (σ : Strategy K I J ((native G).Act p)) (past : List (K × I × J)) :
    (native G).BehaviorStrategy p := fun _ h =>
  ofVector (σ.prob (historyList G h ++ past) h.2)
    (mem_simplexWeights.mpr ⟨σ.nonneg _ _, σ.sum_one _ _⟩)
private def nativePair (G : Game K I J) (σ : Strategy K I J I) (τ : Strategy K I J J)
    (past : List (K × I × J)) : (native G).BehaviorProfile :=
  (native G).pairBehaviorProfile (nativeStrategy G 0 σ past) (nativeStrategy G 1 τ past)
private theorem shift_nativePair (G : Game K I J) (σ : Strategy K I J I) (τ : Strategy K I J J)
    (past : List (K × I × J)) (s : K) (a : (native G).JointAct) :
    (native G).shiftProfile (nativePair G σ τ past) (s, a) =
      nativePair G σ τ ((s, a 0, a 1) :: past) := by
  funext p n h
  have hrow (u : Fin 2) (ρ : Strategy K I J ((native G).Act u)) :
      nativeStrategy G u ρ past (n + 1) ((native G).consHist (s, a) h) =
        nativeStrategy G u ρ ((s, a 0, a 1) :: past) n h := by
    apply toVector_injective
    simp only [nativeStrategy, toVector_ofVector, StochasticGame.consHist_snd]
    rw [historyList_cons G h s a, List.append_assoc, List.singleton_append]
  fin_cases p
  · exact hrow 0 σ
  · exact hrow 1 τ
private theorem expect_first (G : Game K I J) (σ : Strategy K I J I) (τ : Strategy K I J J)
    (past : List (K × I × J)) (s : K) (f : (native G).JointAct → ℝ) :
    expect ((native G).stageActionDist (nativePair G σ τ past) ((native G).emptyHist s)) f =
      ∑ i, ∑ j, σ.prob past s i * τ.prob past s j * f ((native G).pairJointAct i j) := by
  rw [nativePair, StochasticGame.stageActionDist_pairBehaviorProfile,
    StochasticGame.zz0a, zz0b]
  simp only [zz0b, nativeStrategy, historyList, StochasticGame.emptyHist,
    List.ofFn_zero, List.reverse_nil, List.nil_append, ofVector_toReal, Finset.mul_sum, mul_assoc]
private theorem stageReward_eq_native (G : Game K I J) (σ : Strategy K I J I)
    (τ : Strategy K I J J) (m : ℕ) (past : List (K × I × J)) (s : K) :
    stageReward G σ τ m past s =
      (native G).expectedStagePayoff (nativePair G σ τ past) s m 0 := by
  induction m generalizing past s with
  | zero =>
    rw [(native G).expectedStagePayoff_zero, StochasticGame.stageEUAt, expect_first]
    rfl
  | succ m ih =>
    rw [(native G).expectedStagePayoff_succ_shift, expect_first, stageReward]
    refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
    congr 1
    rw [zz0b]
    refine Finset.sum_congr rfl fun k _ => ?_
    rw [ih, shift_nativePair]
    change _ = (ofVector (G.q s i j)
      (mem_simplexWeights.mpr ⟨G.q_nonneg s i j, G.q_sum s i j⟩) k).toReal * _
    rw [ofVector_toReal]
    rfl
private def markovStrategy {A : Type} [Fintype A] (x : ℕ → K → PMF A) :
    Strategy K I J A where
  prob h s := toVector (x h.length s)
  nonneg _ _ _ := ENNReal.toReal_nonneg
  sum_one _ _ := pmf_toReal_sum_one _
omit [Fintype K] [Fintype I] [Fintype J] in
private theorem markovStrategy_isMarkov {A : Type} [Fintype A] (x : ℕ → K → PMF A) :
    (markovStrategy (I := I) (J := J) x).IsMarkov := by
  intro h h' s he
  simp only [markovStrategy, he]
private theorem zz3o (G : Game K I J) (p : Fin 2)
    (x : ℕ → K → PMF ((native G).Act p)) :
    nativeStrategy G p (markovStrategy x) [] = fun m h => x m h.2 := by
  funext m h
  simp only [nativeStrategy, markovStrategy, historyList, List.append_nil,
    List.length_reverse, List.length_ofFn, ofVector_toVector]
private theorem payoff_eq_native (G : Game K I J) (σ : Strategy K I J I) (τ : Strategy K I J J)
    (w : ℕ → ℝ) (s : K) :
    payoff G σ τ w s =
      ∑' m, w m * (native G).expectedStagePayoff (nativePair G σ τ []) s m 0 := by
  unfold payoff
  exact tsum_congr fun m => congrArg (w m * ·) (stageReward_eq_native G σ τ m [] s)
private theorem discounted_payoff_eq (G : Game K I J) (σ : Strategy K I J I)
    (τ : Strategy K I J J) (l : ℝ) (s : K) :
    payoff G σ τ (fun m => l * (1 - l) ^ m) s =
      (native G).discountedPayoff (1 - l) (nativePair G σ τ []) s 0 := by
  rw [payoff_eq_native, StochasticGame.discountedPayoff, sub_sub_cancel, ← tsum_mul_left]
  exact tsum_congr fun _ => mul_assoc _ _ _
private theorem discountedValue_eq_native (G : Game K I J) [Nonempty I] [Nonempty J]
    {l : ℝ} (hl : l ∈ Set.Ioc 0 1) (s : K) :
    discountedValue G l s = (native G).discountedShapleyRateValue l s := by
  classical
  let β := StochasticGame.discountFactorOfRate l
  have hβ : β < 1 := StochasticGame.zz0t hl.1
  have he : (β : ℝ) = 1 - l := StochasticGame.zz4b hl.2
  let v := (native G).discountedShapleyValue hβ s
  let u := fun (σ : Strategy K I J I) (τ : Strategy K I J J) =>
    payoff G σ τ (fun m => l * (1 - l) ^ m) s
  let row := markovStrategy (I := I) (J := J) (fun _ => (native G).rowShapleyAction hβ)
  let col := markovStrategy (I := I) (J := J) (fun _ => (native G).colShapleyAction hβ)
  let : Nonempty (Strategy K I J I) := ⟨row⟩
  let : Nonempty (Strategy K I J J) := ⟨col⟩
  have hrow (τ : Strategy K I J J) : v ≤ u row τ := by
    change _ ≤ payoff _ _ _ _ _
    rw [discounted_payoff_eq, ← he, nativePair, show nativeStrategy G 0 row [] =
      (native G).rowShapleyBehaviorStrategy hβ from zz3o G 0 _]
    exact (native G).zz3x hβ _ s
  have hcol (σ : Strategy K I J I) : u σ col ≤ v := by
    change payoff _ _ _ _ _ ≤ _
    rw [discounted_payoff_eq, ← he, nativePair, show nativeStrategy G 1 col [] =
      (native G).colShapleyBehaviorStrategy hβ from zz3o G 1 _]
    have h := (native G).zz2t
      (native_zeroSum G) hβ (nativeStrategy G 0 σ []) s
    rw [(native_zeroSum G).discountedPayoff_one_eq_neg_zero] at h
    exact neg_le_neg_iff.mp h
  obtain ⟨C, hC⟩ := zz0c
    (fun p : (native G).State × (native G).JointAct => (native G).stagePayoff p.1 p.2 0)
  have hlo (σ : Strategy K I J I) : BddBelow (Set.range (u σ)) := by
    refine ⟨-C, Set.forall_mem_range.2 fun τ => ?_⟩
    change _ ≤ payoff _ _ _ _ _
    rw [discounted_payoff_eq]
    have hbound s' a : |(native G).stagePayoff s' a 0| ≤ C := hC (s', a)
    apply (native G).zz2j hbound
      (fun t => (abs_le.mp ((native G).zz10 hbound _ _ t)).1)
      (sub_nonneg.mpr hl.2)
    linarith [hl.1]
  have hup (σ : Strategy K I J I) : (⨅ τ, u σ τ) ≤ v :=
    (ciInf_le (hlo σ) col).trans (hcol σ)
  have hsup : BddAbove (Set.range (fun σ => ⨅ τ, u σ τ)) :=
    ⟨v, by rintro _ ⟨σ, rfl⟩; exact hup σ⟩
  rw [StochasticGame.discountedShapleyRateValue_eq _ hl.1]
  change (⨆ σ, ⨅ τ, u σ τ) = v
  exact le_antisymm (ciSup_le hup) ((le_ciInf hrow).trans (le_ciSup hsup row))
end
end OMA.S_arxiv_2003_02663
theorem OMA.solution : type_of% @OMA.S_arxiv_2003_02663.main :=
  open OMA.S_arxiv_2003_02663 Filter in by
  classical
  intro K I J _ _ _ _ _ G v hv k
  obtain ⟨v₀, x, hlim, hx⟩ := (native G).exists_markov_constant_payoff (native_zeroSum G)
  have hv' (s : K) : v₀ s = v s := by
    have he : (fun l => (native G).discountedShapleyRateValue l s) =ᶠ[nhdsWithin 0 (Set.Ioi 0)]
        (fun l => discountedValue G l s) := by
      filter_upwards [Ioo_mem_nhdsGT (zero_lt_one : (0 : ℝ) < 1)] with l hl
      exact (discountedValue_eq_native G ⟨hl.1, hl.2.le⟩ s).symm
    exact tendsto_nhds_unique ((hlim s).congr' he) (hv s)
  let rate := fun (θ : Evaluation) m => θ.w m / (1 - ∑ j ∈ Finset.range m, θ.w j)
  let row := fun θ => markovStrategy (I := I) (J := J) (fun m s => x (rate θ m) s 0)
  let col := fun θ => markovStrategy (I := I) (J := J) (fun m s => x (rate θ m) s 1)
  refine ⟨row, col, fun θ => ⟨markovStrategy_isMarkov _, markovStrategy_isMarkov _⟩, ?_⟩
  intro ε hε
  obtain ⟨δ, hδ, h⟩ := hx ε hε
  refine ⟨δ, hδ, fun θ hanti hw => ?_⟩
  let e : Math.DecreasingEvaluation := ⟨θ.w, θ.nonneg, hanti, θ.hasSum⟩
  let σ := (native G).relativeWeightProfile x e
  have hr : nativeStrategy G 0 (row θ) [] = σ 0 :=
    zz3o G 0 (fun m s => x (rate θ m) s 0)
  have hc : nativeStrategy G 1 (col θ) [] = σ 1 :=
    zz3o G 1 (fun m s => x (rate θ m) s 1)
  have hp : (native G).pairBehaviorProfile (σ 0) (σ 1) = σ := by
    funext i; fin_cases i <;> rfl
  have hh := h e (hw 0) k
  have hpair : nativePair G (row θ) (col θ) [] = σ := by
    rw [nativePair, hr, hc, hp]
  rw [← hv' k]
  refine ⟨fun τ => ?_, fun τ => ?_, fun t ht => ?_⟩
  · rw [payoff_eq_native]
    have he : nativePair G (row θ) τ [] = Function.update σ 1 (nativeStrategy G 1 τ []) := by
      rw [nativePair, hr, ← hp, GameTheory.StochasticGame.update_pairBehaviorProfile_one]
      rfl
    rw [he]
    exact hh.1 _
  · rw [payoff_eq_native]
    have he : nativePair G τ (col θ) [] = Function.update σ 0 (nativeStrategy G 0 τ []) := by
      rw [nativePair, hc, ← hp, GameTheory.StochasticGame.update_pairBehaviorProfile_zero]
      rfl
    rw [he]
    exact hh.2.1 _
  · have he : headPayoff G (row θ) (col θ) θ.w k t =
        e.headPayoff (fun m => (native G).expectedStagePayoff σ k m 0) t := by
      unfold headPayoff Math.DecreasingEvaluation.headPayoff
      refine tsum_congr fun m => ?_
      simp only [Math.DecreasingEvaluation.remaining, sub_sub_cancel, e,
        stageReward_eq_native, hpair]
    rw [he]
    exact hh.2.2.2 t ht
end
