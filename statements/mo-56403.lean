import Mathlib.RingTheory.Derivation.Basic
import Mathlib.RingTheory.Filtration
import Mathlib.Analysis.Normed.Field.Ultra

/-!
# MathOverflow 56403: Universal Finite Differential Module of an Affinoid / Tate Algebra

For a commutative $k$-algebra $B$, a finitely generated $B$-module $\Omega$ equipped with a
$k$-derivation $d : B \to \Omega$ is a *universal finite differential module* $\Omega^f_{B/k}$ if
every $k$-derivation $d' : B \to M$ into a finitely generated $B$-module $M$ factors uniquely
through $d$ via a $B$-linear map $\phi : \Omega \to_B M$.

Following Fresnel and van der Put (*Rigid Analytic Geometry and its Applications*, p. 64), we
formalize and prove:
1. **General Fresnel--van der Put criterion (arbitrary rank $n$)**: If $B$ is a Noetherian
   $k$-algebra and $x_1, \dots, x_n \in B$ generate $B$ modulo $\mathfrak{m}^r$ for every maximal
   ideal $\mathfrak{m} \subset B$ and every $r \in \mathbb{N}$, then:
   - any $k$-derivation $d_2 : B \to M$ into a finitely generated $B$-module $M$ vanishing on
     $x_1, \dots, x_n$ satisfies $d_2(B) \subseteq \mathfrak{m}^r M$ for every maximal ideal
     $\mathfrak{m}$ and every $r \in \mathbb{N}$, and hence $d_2 = 0$;
   - if partial derivations $\partial_1, \dots, \partial_n : B \to B$ satisfy
     $\partial_i(x_j) = \delta_{ij}$, then the free $B$-module $B^n$ with
     $d(f) = (\partial_1 f, \dots, \partial_n f)$ is a universal finite differential module
     $\Omega^f_{B/k}$.
2. **One-variable Tate algebra $T_1(k)$**: Over any complete non-archimedean nontrivially valued
   field $k$, the Tate algebra $T_1(k) = \{\sum_{n \ge 0} a_n X^n \mid a_n \to 0\}$ is Noetherian,
   satisfies $T_1(k) = k[X] + \mathfrak{m}^r$ for every maximal ideal $\mathfrak{m}$ and every
   $r \in \mathbb{N}$, and its universal finite differential module $\Omega^f_{T_1(k)/k}$ is the
   free $T_1(k)$-module of rank $1$ equipped with formal differentiation $d/dX$.
-/

namespace OMA.S_mo_56403

/-- Universal property of the finite differential module `Ω^f_{B/k}`: `Ω` is a finitely generated
`B`-module with a `k`-derivation `d : B → Ω` through which every `k`-derivation into a finitely
generated `B`-module factors uniquely. -/
def IsUniversalFiniteDiff (k B Ω : Type) [CommRing k] [CommRing B] [Algebra k B]
    [AddCommGroup Ω] [Module k Ω] [Module B Ω] [IsScalarTower k B Ω]
    (d : Derivation k B Ω) : Prop :=
  Module.Finite B Ω ∧
    ∀ (M : Type) [AddCommGroup M] [Module k M] [Module B M] [IsScalarTower k B M]
      [Module.Finite B M] (d' : Derivation k B M),
      ∃! φ : Ω →ₗ[B] M, ∀ b : B, φ (d b) = d' b

/-- The one-variable Tate algebra `T_1(k) = {∑ a_n X^n | a_n ∈ k, a_n → 0}` over a non-archimedean
normed field `k`. -/
structure TateAlgebra1 (k : Type) [NormedField k] [IsUltrametricDist k] : Type where
  coeff : ℕ → k
  tendsto_zero : Filter.Tendsto coeff Filter.atTop (nhds 0)

instance instCommRingTateAlgebra1 (k : Type) [NormedField k] [IsUltrametricDist k] :
    CommRing (TateAlgebra1 k) := by
  have tate_ext : ∀ {f g : TateAlgebra1 k}, f.coeff = g.coeff → f = g := by
    intro f g h; cases f; cases g; cases h; rfl
  have norm_nsmul_le : ∀ (m : ℕ) (x : k), ‖(m : ℕ) • x‖ ≤ ‖x‖ := by
    intro m x
    induction m with
    | zero => simp
    | succ m ih =>
      rw [succ_nsmul]
      exact (IsUltrametricDist.norm_add_le_max _ _).trans (max_le ih le_rfl)
  have norm_zsmul_le : ∀ (m : ℤ) (x : k), ‖m • x‖ ≤ ‖x‖ := by
    intro m x
    cases m with
    | ofNat n => simpa using norm_nsmul_le n x
    | negSucc n => rw [negSucc_zsmul, norm_neg]; exact norm_nsmul_le (n + 1) x
  have const_tail : ∀ c : k,
      Filter.Tendsto (fun n : ℕ => if n = 0 then c else 0) Filter.atTop (nhds 0) :=
    fun _ => tendsto_atTop_of_eventually_const (i₀ := 1) fun _ hn => if_neg (by omega)
  have cauchy_prod : ∀ {a b : ℕ → k}, Filter.Tendsto a Filter.atTop (nhds 0) →
      Filter.Tendsto b Filter.atTop (nhds 0) →
      Filter.Tendsto (fun n => ∑ i ∈ Finset.range (n + 1), a i * b (n - i))
        Filter.atTop (nhds 0) := by
    intro a b ha hb
    have hbd : ∀ {u : ℕ → k}, Filter.Tendsto u Filter.atTop (nhds 0) →
        ∃ M : ℝ, 0 < M ∧ ∀ n, ‖u n‖ ≤ M := by
      intro u hu
      rw [Metric.tendsto_atTop] at hu
      obtain ⟨N, hN⟩ := hu 1 one_pos
      refine ⟨max 1 ((Finset.range (N + 1)).sup' ⟨0, by simp⟩ (fun n => ‖u n‖) + 1),
        by positivity, ?_⟩
      intro n
      by_cases hn : n < N + 1
      · have hle : ‖u n‖ ≤ (Finset.range (N + 1)).sup' ⟨0, by simp⟩ (fun m => ‖u m‖) :=
          Finset.le_sup' (fun m => ‖u m‖) (Finset.mem_range.mpr hn)
        exact le_trans hle (le_trans (by linarith) (le_max_right _ _))
      · have := hN n (by omega)
        rw [dist_zero_right] at this
        exact le_trans this.le (le_max_left _ _)
    obtain ⟨Ma, hMa, hMa_le⟩ := hbd ha
    obtain ⟨Mb, hMb, hMb_le⟩ := hbd hb
    rw [Metric.tendsto_atTop] at ha hb ⊢
    intro ε hε
    obtain ⟨Na, hNa⟩ := ha (ε / Mb) (div_pos hε hMb)
    obtain ⟨Nb, hNb⟩ := hb (ε / Ma) (div_pos hε hMa)
    refine ⟨Na + Nb, fun n hn => ?_⟩
    rw [dist_zero_right]
    have hsum : ∀ s : Finset ℕ, (∀ i ∈ s, ‖a i * b (n - i)‖ < ε) →
        ‖∑ i ∈ s, a i * b (n - i)‖ < ε := by
      intro s
      induction s using Finset.induction_on with
      | empty => intro _; simp [hε]
      | @insert x s hx ih =>
        intro hlt
        rw [Finset.sum_insert hx]
        calc ‖a x * b (n - x) + ∑ i ∈ s, a i * b (n - i)‖
            ≤ max ‖a x * b (n - x)‖ ‖∑ i ∈ s, a i * b (n - i)‖ :=
              IsUltrametricDist.norm_add_le_max _ _
          _ < ε := max_lt (hlt x (Finset.mem_insert_self _ _))
              (ih fun i hi => hlt i (Finset.mem_insert_of_mem hi))
    refine hsum (Finset.range (n + 1)) fun i _ => ?_
    rw [norm_mul]
    by_cases hia : Na ≤ i
    · have h1 := hNa i hia
      rw [dist_zero_right] at h1
      calc ‖a i‖ * ‖b (n - i)‖ ≤ ‖a i‖ * Mb := mul_le_mul_of_nonneg_left (hMb_le _) (norm_nonneg _)
        _ < (ε / Mb) * Mb := mul_lt_mul_of_pos_right h1 hMb
        _ = ε := div_mul_cancel₀ ε hMb.ne'
    · have hib : Nb ≤ n - i := by omega
      have h2 := hNb (n - i) hib
      rw [dist_zero_right] at h2
      calc ‖a i‖ * ‖b (n - i)‖ ≤ Ma * ‖b (n - i)‖ := mul_le_mul_of_nonneg_right (hMa_le _) (norm_nonneg _)
        _ < Ma * (ε / Ma) := mul_lt_mul_of_pos_left h2 hMa
        _ = ε := mul_div_cancel₀ ε hMa.ne'
  exact
    { add := fun f g => ⟨fun n => f.coeff n + g.coeff n, by simpa using f.tendsto_zero.add g.tendsto_zero⟩
      zero := ⟨fun _ => 0, tendsto_const_nhds⟩
      neg := fun f => ⟨fun n => -f.coeff n, by simpa using f.tendsto_zero.neg⟩
      sub := fun f g => ⟨fun n => f.coeff n - g.coeff n, by simpa using f.tendsto_zero.sub g.tendsto_zero⟩
      nsmul := fun m f =>
        ⟨fun n => m • f.coeff n, by
          rw [Metric.tendsto_atTop]
          intro ε hε
          obtain ⟨N, hN⟩ := Metric.tendsto_atTop.mp f.tendsto_zero ε hε
          exact ⟨N, fun n hn => by
            have h1 := hN n hn
            rw [dist_zero_right] at h1 ⊢
            exact lt_of_le_of_lt (norm_nsmul_le m _) h1⟩⟩
      zsmul := fun m f =>
        ⟨fun n => m • f.coeff n, by
          rw [Metric.tendsto_atTop]
          intro ε hε
          obtain ⟨N, hN⟩ := Metric.tendsto_atTop.mp f.tendsto_zero ε hε
          exact ⟨N, fun n hn => by
            have h1 := hN n hn
            rw [dist_zero_right] at h1 ⊢
            exact lt_of_le_of_lt (norm_zsmul_le m _) h1⟩⟩
      mul := fun f g =>
        ⟨fun n => ∑ i ∈ Finset.range (n + 1), f.coeff i * g.coeff (n - i),
          cauchy_prod f.tendsto_zero g.tendsto_zero⟩
      one := ⟨fun n => if n = 0 then 1 else 0, const_tail 1⟩
      natCast := fun m => ⟨fun n => if n = 0 then (m : k) else 0, const_tail m⟩
      intCast := fun m => ⟨fun n => if n = 0 then (m : k) else 0, const_tail m⟩
      add_assoc := fun _ _ _ => tate_ext <| funext fun _ => add_assoc _ _ _
      zero_add := fun _ => tate_ext <| funext fun _ => zero_add _
      add_zero := fun _ => tate_ext <| funext fun _ => add_zero _
      nsmul_zero := fun _ => tate_ext <| funext fun _ => zero_smul ℕ _
      nsmul_succ := fun _ _ => tate_ext <| funext fun _ => succ_nsmul _ _
      zsmul_zero' := fun _ => tate_ext <| funext fun _ => zero_smul ℤ _
      zsmul_succ' := fun _ _ => tate_ext <| funext fun _ => SubNegMonoid.zsmul_succ' _ _
      zsmul_neg' := fun _ _ => tate_ext <| funext fun _ => SubNegMonoid.zsmul_neg' _ _
      sub_eq_add_neg := fun _ _ => tate_ext <| funext fun _ => sub_eq_add_neg _ _
      neg_add_cancel := fun _ => tate_ext <| funext fun _ => neg_add_cancel _
      add_comm := fun _ _ => tate_ext <| funext fun _ => add_comm _ _
      left_distrib := fun f g h => tate_ext <| funext fun n => by
        change ∑ i ∈ Finset.range (n + 1), f.coeff i * (g.coeff (n - i) + h.coeff (n - i)) =
          (∑ i ∈ Finset.range (n + 1), f.coeff i * g.coeff (n - i)) +
          (∑ i ∈ Finset.range (n + 1), f.coeff i * h.coeff (n - i))
        simp_rw [mul_add, Finset.sum_add_distrib]
      right_distrib := fun f g h => tate_ext <| funext fun n => by
        change ∑ i ∈ Finset.range (n + 1), (f.coeff i + g.coeff i) * h.coeff (n - i) =
          (∑ i ∈ Finset.range (n + 1), f.coeff i * h.coeff (n - i)) +
          (∑ i ∈ Finset.range (n + 1), g.coeff i * h.coeff (n - i))
        simp_rw [add_mul, Finset.sum_add_distrib]
      zero_mul := fun _ => tate_ext <| funext fun n => by
        change ∑ i ∈ Finset.range (n + 1), (0 : k) * _ = 0
        simp
      mul_zero := fun _ => tate_ext <| funext fun n => by
        change ∑ i ∈ Finset.range (n + 1), _ * (0 : k) = 0
        simp
      mul_assoc := fun f g h => tate_ext <| funext fun n => by
        change ∑ i ∈ Finset.range (n + 1),
            (∑ j ∈ Finset.range (i + 1), f.coeff j * g.coeff (i - j)) * h.coeff (n - i) =
          ∑ j ∈ Finset.range (n + 1),
            f.coeff j * ∑ r ∈ Finset.range (n - j + 1), g.coeff r * h.coeff (n - j - r)
        simp_rw [Finset.sum_mul, Finset.mul_sum, mul_assoc]
        rw [Finset.sum_sigma', Finset.sum_sigma']
        refine Finset.sum_bij (fun p _ => ⟨p.2, p.1 - p.2⟩) ?_ ?_ ?_ ?_
        · intro p hp
          simp only [Finset.mem_sigma, Finset.mem_range] at hp ⊢
          omega
        · intro p₁ hp₁ p₂ hp₂ heq
          simp only [Finset.mem_sigma, Finset.mem_range] at hp₁ hp₂
          have h2 : p₁.2 = p₂.2 := congrArg Sigma.fst heq
          have h1 : p₁.1 - p₁.2 = p₂.1 - p₂.2 := congrArg Sigma.snd heq
          exact Sigma.ext (by omega) (heq_of_eq h2)
        · intro q hq
          simp only [Finset.mem_sigma, Finset.mem_range] at hq
          refine ⟨⟨q.1 + q.2, q.1⟩, ?_, ?_⟩
          · simp only [Finset.mem_sigma, Finset.mem_range]; omega
          · exact Sigma.ext rfl (heq_of_eq (by dsimp; omega))
        · intro p hp
          simp only [Finset.mem_sigma, Finset.mem_range] at hp
          have : n - p.2 - (p.1 - p.2) = n - p.1 := by omega
          rw [this]
      one_mul := fun f => tate_ext <| funext fun n => by
        change ∑ i ∈ Finset.range (n + 1), (if i = 0 then (1 : k) else 0) * f.coeff (n - i) = f.coeff n
        rw [Finset.sum_eq_single 0]
        · simp
        · intro b _ hb; simp [hb]
        · intro h0; exact absurd (Finset.mem_range.mpr (Nat.succ_pos n)) h0
      mul_one := fun f => tate_ext <| funext fun n => by
        change ∑ i ∈ Finset.range (n + 1), f.coeff i * (if n - i = 0 then (1 : k) else 0) = f.coeff n
        rw [Finset.sum_eq_single n]
        · simp
        · intro b hb hbn
          have hne : n - b ≠ 0 := by
            have := Finset.mem_range.mp hb; omega
          simp [hne]
        · intro hn; exact absurd (Finset.mem_range.mpr (Nat.lt_succ_self n)) hn
      mul_comm := fun f g => tate_ext <| funext fun n => by
        change ∑ i ∈ Finset.range (n + 1), f.coeff i * g.coeff (n - i) =
          ∑ i ∈ Finset.range (n + 1), g.coeff i * f.coeff (n - i)
        refine Finset.sum_bij (fun i _ => n - i) ?_ ?_ ?_ ?_
        · intro i hi; simp only [Finset.mem_range] at hi ⊢; omega
        · intro i₁ hi₁ i₂ hi₂ h; simp only [Finset.mem_range] at hi₁ hi₂; omega
        · intro j hj; simp only [Finset.mem_range] at hj
          exact ⟨n - j, Finset.mem_range.mpr (by omega), by omega⟩
        · intro i hi; simp only [Finset.mem_range] at hi
          rw [show n - (n - i) = i by omega, mul_comm]
      natCast_zero := tate_ext <| funext fun n => by
        change (if n = 0 then ((0 : ℕ) : k) else 0) = 0
        simp
      natCast_succ := fun m => tate_ext <| funext fun n => by
        change (if n = 0 then ((m + 1 : ℕ) : k) else 0) =
          (if n = 0 then (m : k) else 0) + (if n = 0 then (1 : k) else 0)
        split_ifs <;> simp
      intCast_ofNat := fun m => tate_ext <| funext fun n => by
        change (if n = 0 then ((m : ℤ) : k) else 0) = (if n = 0 then (m : k) else 0)
        simp
      intCast_negSucc := fun m => tate_ext <| funext fun n => by
        change (if n = 0 then ((Int.negSucc m : ℤ) : k) else 0) =
          -(if n = 0 then ((m + 1 : ℕ) : k) else 0)
        split_ifs <;> simp }

instance instAlgebraTateAlgebra1 (k : Type) [NormedField k] [IsUltrametricDist k] :
    Algebra k (TateAlgebra1 k) := by
  have tate_ext : ∀ {f g : TateAlgebra1 k}, f.coeff = g.coeff → f = g := by
    intro f g h; cases f; cases g; cases h; rfl
  have const_tail : ∀ c : k,
      Filter.Tendsto (fun n : ℕ => if n = 0 then c else 0) Filter.atTop (nhds 0) :=
    fun _ => tendsto_atTop_of_eventually_const (i₀ := 1) fun _ hn => if_neg (by omega)
  exact
    { smul := fun c f => ⟨fun n => c * f.coeff n, by
        rw [Metric.tendsto_atTop]
        intro ε hε
        by_cases hc : c = 0
        · exact ⟨0, fun n _ => by simp [hc, hε]⟩
        · have hcpos : 0 < ‖c‖ := norm_pos_iff.mpr hc
          obtain ⟨N, hN⟩ := Metric.tendsto_atTop.mp f.tendsto_zero (ε / ‖c‖) (div_pos hε hcpos)
          refine ⟨N, fun n hn => ?_⟩
          have h1 := hN n hn
          rw [dist_zero_right] at h1 ⊢
          rw [norm_mul]
          calc ‖c‖ * ‖f.coeff n‖ < ‖c‖ * (ε / ‖c‖) := mul_lt_mul_of_pos_left h1 hcpos
            _ = ε := mul_div_cancel₀ ε hcpos.ne'⟩
      algebraMap :=
        { toFun := fun c => ⟨fun n => if n = 0 then c else 0, const_tail c⟩
          map_one' := rfl
          map_mul' := fun c d => tate_ext <| funext fun n => by
            change (if n = 0 then c * d else 0) =
              ∑ i ∈ Finset.range (n + 1), (if i = 0 then c else 0) * (if n - i = 0 then d else 0)
            rw [Finset.sum_eq_single 0]
            · by_cases hn : n = 0 <;> simp [hn]
            · intro b _ hb; simp [hb]
            · intro h0; exact absurd (Finset.mem_range.mpr (Nat.succ_pos n)) h0
          map_zero' := tate_ext <| funext fun n => by
            change (if n = 0 then (0 : k) else 0) = 0; simp
          map_add' := fun c d => tate_ext <| funext fun n => by
            change (if n = 0 then c + d else 0) =
              (if n = 0 then c else 0) + (if n = 0 then d else 0)
            split_ifs <;> simp }
      commutes' := fun _ _ => mul_comm _ _
      smul_def' := fun c f => tate_ext <| funext fun n => by
        change c * f.coeff n =
          ∑ i ∈ Finset.range (n + 1), (if i = 0 then c else 0) * f.coeff (n - i)
        rw [Finset.sum_eq_single 0]
        · simp
        · intro b _ hb; simp [hb]
        · intro h0; exact absurd (Finset.mem_range.mpr (Nat.succ_pos n)) h0 }

/-- The coordinate variable `X ∈ T_1(k)`. -/
def tateX (k : Type) [NormedField k] [IsUltrametricDist k] : TateAlgebra1 k :=
  ⟨fun n => if n = 1 then 1 else 0,
    tendsto_atTop_of_eventually_const (i₀ := 2) fun _ hn => if_neg (by omega)⟩

/-- Formal differentiation `d/dX : T_1(k) → T_1(k)` sending `∑ a_n X^n ↦ ∑ (n+1) a_{n+1} X^n`. -/
def tateDeriv1 (k : Type) [NormedField k] [IsUltrametricDist k] :
    Derivation k (TateAlgebra1 k) (TateAlgebra1 k) := by
  have tate_ext : ∀ {f g : TateAlgebra1 k}, f.coeff = g.coeff → f = g := by
    intro f g h; cases f; cases g; cases h; rfl
  have norm_nsmul_le : ∀ (m : ℕ) (x : k), ‖(m : ℕ) • x‖ ≤ ‖x‖ := by
    intro m x
    induction m with
    | zero => simp
    | succ m ih =>
      rw [succ_nsmul]
      exact (IsUltrametricDist.norm_add_le_max _ _).trans (max_le ih le_rfl)
  exact
    { toFun := fun f =>
        ⟨fun n => (n + 1 : ℕ) • f.coeff (n + 1), by
          rw [Metric.tendsto_atTop]
          intro ε hε
          obtain ⟨N, hN⟩ := Metric.tendsto_atTop.mp f.tendsto_zero ε hε
          exact ⟨N, fun n hn => by
            have h1 := hN (n + 1) (by omega)
            rw [dist_zero_right] at h1 ⊢
            exact lt_of_le_of_lt (norm_nsmul_le (n + 1) _) h1⟩⟩
      map_add' := fun f g => tate_ext <| funext fun n => by
        change (n + 1 : ℕ) • (f.coeff (n + 1) + g.coeff (n + 1)) =
          (n + 1 : ℕ) • f.coeff (n + 1) + (n + 1 : ℕ) • g.coeff (n + 1)
        exact smul_add _ _ _
      map_smul' := fun c f => tate_ext <| funext fun n => by
        change (n + 1 : ℕ) • (c * f.coeff (n + 1)) = c * ((n + 1 : ℕ) • f.coeff (n + 1))
        simp [nsmul_eq_mul, mul_left_comm]
      map_one_eq_zero' := tate_ext <| funext fun n => by
        change (n + 1 : ℕ) • (if n + 1 = 0 then (1 : k) else 0) = 0
        simp
      leibniz' := fun f g => tate_ext <| funext fun n => by
        change (n + 1 : ℕ) • ∑ i ∈ Finset.range (n + 2), f.coeff i * g.coeff (n + 1 - i) =
          (∑ i ∈ Finset.range (n + 1), f.coeff i * ((n - i + 1 : ℕ) • g.coeff (n - i + 1))) +
          (∑ i ∈ Finset.range (n + 1), g.coeff i * ((n - i + 1 : ℕ) • f.coeff (n - i + 1)))
        have hswap :
            ∑ i ∈ Finset.range (n + 1), g.coeff i * ((n - i + 1 : ℕ) • f.coeff (n - i + 1)) =
            ∑ i ∈ Finset.range (n + 1), ((i + 1 : ℕ) • f.coeff (i + 1)) * g.coeff (n - i) := by
          refine Finset.sum_bij (fun i _ => n - i) ?_ ?_ ?_ ?_
          · intro i hi; simp only [Finset.mem_range] at hi ⊢; omega
          · intro i₁ hi₁ i₂ hi₂ h; simp only [Finset.mem_range] at hi₁ hi₂; omega
          · intro j hj; simp only [Finset.mem_range] at hj
            exact ⟨n - j, Finset.mem_range.mpr (by omega), by omega⟩
          · intro i hi; simp only [Finset.mem_range] at hi
            rw [show n - (n - i) = i by omega, mul_comm]
        rw [hswap, Finset.sum_range_succ]
        have hsplit :
            (n + 1 : ℕ) • ((∑ i ∈ Finset.range (n + 1), f.coeff i * g.coeff (n + 1 - i)) +
              f.coeff (n + 1) * g.coeff 0) =
            (∑ i ∈ Finset.range (n + 1),
              ((i : ℕ) • (f.coeff i * g.coeff (n + 1 - i)) +
                (n + 1 - i : ℕ) • (f.coeff i * g.coeff (n + 1 - i)))) +
            (n + 1 : ℕ) • (f.coeff (n + 1) * g.coeff 0) := by
          rw [smul_add, Finset.smul_sum]
          congr 1
          refine Finset.sum_congr rfl fun i hi => ?_
          rw [← add_smul, show i + (n + 1 - i) = n + 1 by have := Finset.mem_range.mp hi; omega]
        rw [Nat.sub_self, hsplit, Finset.sum_add_distrib, Finset.sum_range_succ']
        simp only [zero_smul, add_zero]
        have h1 :
            ∑ i ∈ Finset.range n, (i + 1 : ℕ) • (f.coeff (i + 1) * g.coeff (n + 1 - (i + 1))) +
              (n + 1 : ℕ) • (f.coeff (n + 1) * g.coeff 0) =
            ∑ i ∈ Finset.range (n + 1), ((i + 1 : ℕ) • f.coeff (i + 1)) * g.coeff (n - i) := by
          rw [Finset.sum_range_succ]
          congr 1
          · refine Finset.sum_congr rfl fun i _ => ?_
            rw [Nat.succ_sub_succ_eq_sub, smul_mul_assoc]
          · rw [Nat.sub_self, smul_mul_assoc]
        have h2 :
            ∑ i ∈ Finset.range (n + 1), (n + 1 - i : ℕ) • (f.coeff i * g.coeff (n + 1 - i)) =
            ∑ i ∈ Finset.range (n + 1), f.coeff i * ((n - i + 1 : ℕ) • g.coeff (n - i + 1)) := by
          refine Finset.sum_congr rfl fun i hi => ?_
          have hle : i ≤ n := Nat.le_of_lt_succ (Finset.mem_range.mp hi)
          rw [Nat.sub_add_comm hle, mul_smul_comm]
        rw [← h1, ← h2]
        abel }

theorem main :
    (∀ (k B : Type) [CommRing k] [CommRing B] [Algebra k B] [IsNoetherianRing B]
      (n : ℕ) (x : Fin n → B),
      (∀ m : Ideal B, m.IsMaximal → ∀ r : ℕ, ∀ f : B,
        ∃ p ∈ Algebra.adjoin k (Set.range x), f - p ∈ m ^ r) →
      (∀ (M : Type) [AddCommGroup M] [Module k M] [Module B M] [IsScalarTower k B M] [Module.Finite B M]
        (d₂ : Derivation k B M),
        (∀ i : Fin n, d₂ (x i) = 0) →
        (∀ m : Ideal B, m.IsMaximal → ∀ r : ℕ, ∀ f : B,
          d₂ f ∈ (m ^ r) • (⊤ : Submodule B M)) ∧ d₂ = 0) ∧
      (∀ D : Fin n → Derivation k B B,
        (∀ i j : Fin n, D i (x j) = if i = j then 1 else 0) →
        ∃ d : Derivation k B (Fin n → B),
          (∀ f i, d f i = D i f) ∧ IsUniversalFiniteDiff k B (Fin n → B) d)) ∧
    (∀ (k : Type) [NontriviallyNormedField k] [CompleteSpace k] [IsUltrametricDist k],
      IsNoetherianRing (TateAlgebra1 k) ∧
      (∀ m : Ideal (TateAlgebra1 k), m.IsMaximal → ∀ r : ℕ, ∀ f : TateAlgebra1 k,
        ∃ p ∈ Algebra.adjoin k ({tateX k} : Set (TateAlgebra1 k)), f - p ∈ m ^ r) ∧
      IsUniversalFiniteDiff k (TateAlgebra1 k) (TateAlgebra1 k) (tateDeriv1 k)) := by
  sorry

end OMA.S_mo_56403
