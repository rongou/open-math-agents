import OMAStatements.S_mo_225283
import Mathlib

-- Credit: @pankajarm
-- Proof follows the classical PBW-module argument (Jacobson; Humphreys, Lie algebras, 17.4).

namespace OMA.X184w4U

open MvPolynomial Module

variable {K : Type*} [Field K] {L : Type*} [LieRing L] [LieAlgebra K L]
  {ι : Type*} [LinearOrder ι]

noncomputable abbrev zm (K : Type*) [Field K] {ι : Type*} (m : ι →₀ ℕ) : MvPolynomial ι K :=
  monomial m 1

def Low (i : ι) (m : ι →₀ ℕ) : Prop := ∀ k ∈ m.support, i ≤ k

theorem nonempty_of_not_low {i : ι} {m : ι →₀ ℕ} (h : ¬ Low i m) : m.support.Nonempty := by
  by_contra h'
  rw [Finset.not_nonempty_iff_eq_empty] at h'
  exact h (fun k hk => by simp [h'] at hk)

open Classical in
noncomputable def rhoN (b : Basis ι K L) : ℕ → ι → (ι →₀ ℕ) → MvPolynomial ι K
  | 0 => fun i m => zm K (m + Finsupp.single i 1)
  | n + 1 => fun i m =>
    if m.degree ≤ n then rhoN b n i m
    else if h : Low i m then zm K (m + Finsupp.single i 1)
    else
      zm K (m + Finsupp.single i 1)
        + (MvPolynomial.basisMonomials ι K).constr K (rhoN b n (m.support.min' (nonempty_of_not_low h)))
            (rhoN b n i (m - Finsupp.single (m.support.min' (nonempty_of_not_low h)) 1)
              - zm K (m - Finsupp.single (m.support.min' (nonempty_of_not_low h)) 1
                  + Finsupp.single i 1))
        + b.constr K (fun k => (MvPolynomial.basisMonomials ι K).constr K (rhoN b n k))
            ⁅b i, b (m.support.min' (nonempty_of_not_low h))⁆
            (zm K (m - Finsupp.single (m.support.min' (nonempty_of_not_low h)) 1))

noncomputable def linN (b : Basis ι K L) (n : ℕ) (k : ι) : MvPolynomial ι K →ₗ[K] MvPolynomial ι K :=
  (MvPolynomial.basisMonomials ι K).constr K (rhoN b n k)

noncomputable def rhoM (b : Basis ι K L) (i : ι) (m : ι →₀ ℕ) : MvPolynomial ι K :=
  rhoN b m.degree i m

noncomputable def rhoI (b : Basis ι K L) (i : ι) : MvPolynomial ι K →ₗ[K] MvPolynomial ι K :=
  (MvPolynomial.basisMonomials ι K).constr K (rhoM b i)

noncomputable def rho (b : Basis ι K L) : L →ₗ[K] MvPolynomial ι K →ₗ[K] MvPolynomial ι K :=
  b.constr K (rhoI b)

noncomputable def Lt (K : Type*) [Field K] (ι : Type*) (k : ℕ) : Submodule K (MvPolynomial ι K) :=
  restrictSupport K {m : ι →₀ ℕ | m.degree < k}

theorem zm_mem_Lt {k : ℕ} {m : ι →₀ ℕ} (h : m.degree < k) : zm K m ∈ Lt K ι k := by
  simp [Lt, h]

theorem Lt_mono {k k' : ℕ} (h : k ≤ k') : Lt K ι k ≤ Lt K ι k' :=
  restrictSupport_mono K (fun m (hm : m.degree < k) => (lt_of_lt_of_le hm h : m.degree < k'))

theorem lin_ind {M : Type*} [AddCommGroup M] [Module K M] (g : MvPolynomial ι K →ₗ[K] M)
    (S : Submodule K M) {k : ℕ} (h : ∀ m : ι →₀ ℕ, m.degree < k → g (zm K m) ∈ S)
    (f : MvPolynomial ι K) (hf : f ∈ Lt K ι k) : g f ∈ S := by
  rw [Lt, restrictSupport_eq_span] at hf
  induction hf using Submodule.span_induction with
  | mem x hx =>
    obtain ⟨m, hm, rfl⟩ := hx
    exact h m hm
  | zero => simp
  | add x y _ _ hx hy => rw [map_add]; exact S.add_mem hx hy
  | smul c x _ hx => rw [map_smul]; exact S.smul_mem c hx

theorem constr_z {M : Type*} [AddCommGroup M] [Module K M] (F : (ι →₀ ℕ) → M) (m : ι →₀ ℕ) :
    (MvPolynomial.basisMonomials ι K).constr K F (zm K m) = F m := by
  have : zm K m = (MvPolynomial.basisMonomials ι K) m := by simp
  rw [this, Basis.constr_basis]

theorem rhoI_z (b : Basis ι K L) (i : ι) (m : ι →₀ ℕ) : rhoI b i (zm K m) = rhoM b i m :=
  constr_z _ m

theorem rho_b (b : Basis ι K L) (i : ι) : rho b (b i) = rhoI b i := by
  simp [rho]

theorem rhoN_stab (b : Basis ι K L) (n : ℕ) : ∀ (i : ι) (m : ι →₀ ℕ), m.degree ≤ n →
    rhoN b n i m = rhoM b i m := by
  induction n with
  | zero =>
    intro i m hm
    have : m.degree = 0 := by omega
    simp only [rhoM, this]
  | succ n ih =>
    intro i m hm
    by_cases h : m.degree ≤ n
    · rw [rhoN]; dsimp only; rw [if_pos h, ih i m h]
    · have : m.degree = n + 1 := by omega
      simp only [rhoM, this]

theorem linN_eq (b : Basis ι K L) (n : ℕ) (k : ι) (f : MvPolynomial ι K) (hf : f ∈ Lt K ι (n + 1)) :
    linN b n k f = rhoI b k f := by
  have := lin_ind (linN b n k - rhoI b k) ⊥ (k := n + 1) (fun m hm => by
    rw [LinearMap.sub_apply, linN, constr_z, rhoI_z, rhoN_stab b n k m (by omega), sub_self]
    exact Submodule.zero_mem _) f hf
  rw [Submodule.mem_bot, LinearMap.sub_apply, sub_eq_zero] at this
  exact this

theorem constrN_eq (b : Basis ι K L) (n : ℕ) (x : L) (f : MvPolynomial ι K)
    (hf : f ∈ Lt K ι (n + 1)) :
    b.constr K (fun k => (MvPolynomial.basisMonomials ι K).constr K (rhoN b n k)) x f
      = rho b x f := by
  rw [rho, Basis.constr_apply, Basis.constr_apply]
  simp only [Finsupp.sum, LinearMap.sum_apply, LinearMap.smul_apply]
  apply Finset.sum_congr rfl
  intro k _
  congr 1
  exact linN_eq b n k f hf

theorem low_eq (b : Basis ι K L) (i : ι) (m : ι →₀ ℕ) (h : Low i m) :
    rhoM b i m = zm K (m + Finsupp.single i 1) := by
  rcases hd : m.degree with _ | n
  · simp only [rhoM, hd]
    rfl
  · simp only [rhoM, hd]
    rw [rhoN]; dsimp only; rw [if_neg (by omega), dif_pos h]

theorem min_eq {j : ι} {m' : ι →₀ ℕ} (hl : Low j m') (hne : (m' + Finsupp.single j 1).support.Nonempty) :
    (m' + Finsupp.single j 1).support.min' hne = j := by
  have hj : j ∈ (m' + Finsupp.single j 1).support := by
    rw [Finsupp.mem_support_iff, Finsupp.add_apply, Finsupp.single_eq_same]; omega
  apply le_antisymm (Finset.min'_le _ _ hj)
  apply Finset.le_min'
  intro y hy
  have := Finsupp.support_add hy
  rw [Finset.mem_union] at this
  rcases this with h | h
  · exact hl y h
  · rw [Finsupp.support_single _ one_ne_zero, Finset.mem_singleton] at h
    rw [h]

theorem def_eq (b : Basis ι K L) (i j : ι) (m' : ι →₀ ℕ) (hji : j < i) (hl : Low j m')
    (hB : rhoM b i m' - zm K (m' + Finsupp.single i 1) ∈ Lt K ι (m'.degree + 1)) :
    rhoM b i (m' + Finsupp.single j 1) = zm K (m' + Finsupp.single j 1 + Finsupp.single i 1)
      + rhoI b j (rhoM b i m' - zm K (m' + Finsupp.single i 1))
      + rho b ⁅b i, b j⁆ (zm K m') := by
  have hdeg : (m' + Finsupp.single j 1).degree = m'.degree + 1 := by
    rw [map_add, Finsupp.degree_single]
  have hnl : ¬ Low i (m' + Finsupp.single j 1) := by
    intro h
    have hj : j ∈ (m' + Finsupp.single j 1).support := by
      rw [Finsupp.mem_support_iff, Finsupp.add_apply, Finsupp.single_eq_same]; omega
    exact absurd (h j hj) (not_le.mpr hji)
  rw [rhoM, hdeg, rhoN]; dsimp only; rw [if_neg (by omega), dif_neg hnl]
  rw [min_eq hl, add_tsub_cancel_right, ← linN, rhoN_stab b _ i m' le_rfl, linN_eq b _ j _ hB,
    constrN_eq b _ _ _ (zm_mem_Lt (by omega))]

end OMA.X184w4U

namespace OMA.X184w4U

open MvPolynomial Module

variable {K : Type*} [Field K] {L : Type*} [LieRing L] [LieAlgebra K L]
  {ι : Type*} [LinearOrder ι]

theorem decomp {i : ι} {m : ι →₀ ℕ} (h : ¬ Low i m) :
    ∃ j m', m = m' + Finsupp.single j 1 ∧ Low j m' ∧ j < i := by
  have hne := nonempty_of_not_low h
  set j := m.support.min' hne with hjdef
  have hj : j ∈ m.support := Finset.min'_mem _ _
  have hle : Finsupp.single j 1 ≤ m := by
    rw [Finsupp.single_le_iff]
    have := Finsupp.mem_support_iff.mp hj
    omega
  refine ⟨j, m - Finsupp.single j 1, (tsub_add_cancel_of_le hle).symm, ?_, ?_⟩
  · intro y hy
    have hy' : y ∈ m.support := by
      rw [Finsupp.mem_support_iff] at hy ⊢
      intro h0
      apply hy
      rw [Finsupp.tsub_apply, h0]
      simp
    exact Finset.min'_le _ _ hy'
  · unfold Low at h
    push Not at h
    obtain ⟨k, hk, hki⟩ := h
    exact lt_of_le_of_lt (Finset.min'_le _ _ hk) hki

theorem deg_add_single (m : ι →₀ ℕ) (j : ι) :
    (m + Finsupp.single j 1).degree = m.degree + 1 := by
  rw [map_add, Finsupp.degree_single]

theorem rhoI_maps (b : Basis ι K L) (k : ℕ)
    (hB : ∀ (i : ι) (m : ι →₀ ℕ), m.degree < k →
      rhoM b i m - zm K (m + Finsupp.single i 1) ∈ Lt K ι (m.degree + 1))
    (i : ι) (f : MvPolynomial ι K) (hf : f ∈ Lt K ι k) : rhoI b i f ∈ Lt K ι (k + 1) := by
  apply lin_ind (rhoI b i) (Lt K ι (k + 1)) _ f hf
  intro m hm
  rw [rhoI_z]
  have h1 := Lt_mono (K := K) (ι := ι) (show m.degree + 1 ≤ k + 1 by omega) (hB i m hm)
  have h2 : zm K (m + Finsupp.single i 1) ∈ Lt K ι (k + 1) :=
    zm_mem_Lt (by rw [deg_add_single]; omega)
  have := (Lt K ι (k + 1)).add_mem h1 h2
  simpa using this

theorem rho_maps (b : Basis ι K L) (k : ℕ)
    (hB : ∀ (i : ι) (m : ι →₀ ℕ), m.degree < k →
      rhoM b i m - zm K (m + Finsupp.single i 1) ∈ Lt K ι (m.degree + 1))
    (x : L) (f : MvPolynomial ι K) (hf : f ∈ Lt K ι k) : rho b x f ∈ Lt K ι (k + 1) := by
  rw [rho, Basis.constr_apply]
  simp only [Finsupp.sum, LinearMap.sum_apply, LinearMap.smul_apply]
  exact Submodule.sum_mem _ (fun j _ => Submodule.smul_mem _ _ (rhoI_maps b k hB j f hf))

theorem B_all (b : Basis ι K L) (n : ℕ) : ∀ (i : ι) (m : ι →₀ ℕ), m.degree ≤ n →
    rhoM b i m - zm K (m + Finsupp.single i 1) ∈ Lt K ι (m.degree + 1) := by
  induction n with
  | zero =>
    intro i m hm
    by_cases hl : Low i m
    · rw [low_eq b i m hl, sub_self]; exact Submodule.zero_mem _
    · obtain ⟨j, m', rfl, -, -⟩ := decomp hl
      rw [deg_add_single] at hm
      omega
  | succ n ih =>
    intro i m hm
    by_cases hl : Low i m
    · rw [low_eq b i m hl, sub_self]; exact Submodule.zero_mem _
    · obtain ⟨j, m', rfl, hlj, hji⟩ := decomp hl
      rw [deg_add_single] at hm ⊢
      have hB' := ih i m' (by omega)
      rw [def_eq b i j m' hji hlj hB']
      have e : zm K (m' + Finsupp.single j 1 + Finsupp.single i 1) +
          rhoI b j (rhoM b i m' - zm K (m' + Finsupp.single i 1)) +
          rho b ⁅b i, b j⁆ (zm K m') - zm K (m' + Finsupp.single j 1 + Finsupp.single i 1)
          = rhoI b j (rhoM b i m' - zm K (m' + Finsupp.single i 1)) +
          rho b ⁅b i, b j⁆ (zm K m') := by abel
      rw [e]
      have hB2 : ∀ (i : ι) (m : ι →₀ ℕ), m.degree < m'.degree + 1 →
          rhoM b i m - zm K (m + Finsupp.single i 1) ∈ Lt K ι (m.degree + 1) :=
        fun i m hm' => ih i m (by omega)
      exact (Lt K ι _).add_mem (rhoI_maps b _ hB2 j _ hB')
        (rho_maps b _ hB2 _ _ (zm_mem_Lt (by omega)))

theorem B_mem (b : Basis ι K L) (i : ι) (m : ι →₀ ℕ) :
    rhoM b i m - zm K (m + Finsupp.single i 1) ∈ Lt K ι (m.degree + 1) :=
  B_all b m.degree i m le_rfl

theorem rho_maps' (b : Basis ι K L) (k : ℕ) (x : L) (f : MvPolynomial ι K)
    (hf : f ∈ Lt K ι k) : rho b x f ∈ Lt K ι (k + 1) :=
  rho_maps b k (fun i m _ => B_mem b i m) x f hf

def Ceq (b : Basis ι K L) (x y : L) (f : MvPolynomial ι K) : Prop :=
  rho b x (rho b y f) - rho b y (rho b x f) = rho b ⁅x, y⁆ f

theorem bil_ext (b : Basis ι K L) (f : MvPolynomial ι K) (h : ∀ i j, Ceq b (b i) (b j) f)
    (x y : L) : Ceq b x y f := by
  let Φ : L →ₗ[K] L →ₗ[K] MvPolynomial ι K := LinearMap.mk₂ K
    (fun x y => rho b x (rho b y f) - rho b y (rho b x f) - rho b ⁅x, y⁆ f)
    (fun x1 x2 y => by simp only [map_add, LinearMap.add_apply, add_lie]; abel)
    (fun c x y => by simp only [map_smul, LinearMap.smul_apply, smul_lie, smul_sub])
    (fun x y1 y2 => by simp only [map_add, LinearMap.add_apply, lie_add]; abel)
    (fun c x y => by simp only [map_smul, LinearMap.smul_apply, lie_smul, smul_sub])
  have hΦ : Φ = 0 := by
    apply b.ext
    intro i
    apply b.ext
    intro j
    have := h i j
    unfold Ceq at this
    simp [Φ, this]
  have := congrArg (fun F => F x y) hΦ
  simp only [Φ, LinearMap.mk₂_apply, LinearMap.zero_apply] at this
  unfold Ceq
  exact sub_eq_zero.mp this

theorem CP_of_CM (b : Basis ι K L) (k : ℕ) (h : ∀ m : ι →₀ ℕ, m.degree < k → ∀ x y, Ceq b x y (zm K m))
    (f : MvPolynomial ι K) (hf : f ∈ Lt K ι k) (x y : L) : Ceq b x y f := by
  have := lin_ind (rho b x ∘ₗ rho b y - rho b y ∘ₗ rho b x - rho b ⁅x, y⁆) ⊥
    (fun m hm => by
      have := h m hm x y
      unfold Ceq at this
      simp [this]) f hf
  rw [Submodule.mem_bot] at this
  simp only [LinearMap.sub_apply, LinearMap.comp_apply] at this
  exact sub_eq_zero.mp this

theorem case1 (b : Basis ι K L) (i j : ι) (m : ι →₀ ℕ) (hji : j < i) (hl : Low j m) :
    Ceq b (b i) (b j) (zm K m) := by
  unfold Ceq
  have hl2 : Low j (m + Finsupp.single i 1) := by
    intro y hy
    have := Finsupp.support_add hy
    rw [Finset.mem_union] at this
    rcases this with h | h
    · exact hl y h
    · rw [Finsupp.support_single _ one_ne_zero, Finset.mem_singleton] at h
      rw [h]; exact hji.le
  rw [rho_b, rho_b, rhoI_z, rhoI_z, low_eq b j m hl, rhoI_z, def_eq b i j m hji hl (B_mem b i m)]
  have h2 : rhoI b j (rhoM b i m) = zm K (m + Finsupp.single i 1 + Finsupp.single j 1)
      + rhoI b j (rhoM b i m - zm K (m + Finsupp.single i 1)) := by
    rw [map_sub, rhoI_z, low_eq b j _ hl2]; abel
  rw [h2, add_right_comm m]
  abel

theorem step (b : Basis ι K L) (m : ι →₀ ℕ)
    (ih : ∀ f ∈ Lt K ι m.degree, ∀ x y, Ceq b x y f) (x y : L) : Ceq b x y (zm K m) := by
  apply bil_ext
  -- case 3 helper
  have case3 : ∀ i j ν m', m = m' + Finsupp.single ν 1 → Low ν m' → ν < i → ν < j →
      Ceq b (b i) (b j) (zm K m) := by
    intro i j ν m' hm hl hνi hνj
    have hdeg : m.degree = m'.degree + 1 := by rw [hm, deg_add_single]
    rw [hdeg] at ih
    have hf' : zm K m' ∈ Lt K ι (m'.degree + 1) := zm_mem_Lt (by omega)
    have hz : zm K m = rho b (b ν) (zm K m') := by
      rw [rho_b, rhoI_z, low_eq b ν m' hl, hm]
    have hc1 : ∀ k, ν < k → rho b (b k) (rho b (b ν) (zm K m')) =
        rho b (b ν) (rho b (b k) (zm K m')) + rho b ⁅b k, b ν⁆ (zm K m') := by
      intro k hk
      have := case1 b k ν m' hk hl
      unfold Ceq at this
      linear_combination (norm := abel) this
    have hc1' : ∀ k k', ν < k → ν < k' → rho b (b k) (rho b (b ν) (rho b (b k') (zm K m'))) =
        rho b (b ν) (rho b (b k) (rho b (b k') (zm K m'))) +
          rho b ⁅b k, b ν⁆ (rho b (b k') (zm K m')) := by
      intro k k' hk hk'
      have hl' : Low ν (m' + Finsupp.single k' 1) := by
        intro y hy
        have := Finsupp.support_add hy
        rw [Finset.mem_union] at this
        rcases this with h | h
        · exact hl y h
        · rw [Finsupp.support_single _ one_ne_zero, Finset.mem_singleton] at h
          rw [h]; exact hk'.le
      have hsplit : rho b (b k') (zm K m') = zm K (m' + Finsupp.single k' 1) +
          (rhoM b k' m' - zm K (m' + Finsupp.single k' 1)) := by
        rw [rho_b, rhoI_z]; abel
      have e1 := case1 b k ν _ hk hl'
      have e2 := ih _ (B_mem b k' m') (b k) (b ν)
      unfold Ceq at e1 e2
      rw [hsplit]
      simp only [map_add]
      linear_combination (norm := abel) e1 + e2
    have E1 := ih _ hf' (b i) (b j)
    have E2' := ih _ hf' ⁅b i, b ν⁆ (b j)
    have E3 := ih _ hf' (b i) ⁅b j, b ν⁆
    have E4 := ih _ hf' ⁅b i, b j⁆ (b ν)
    unfold Ceq at E1 E2' E3 E4
    have hJ : ⁅⁅b i, b ν⁆, b j⁆ + ⁅b i, ⁅b j, b ν⁆⁆ = ⁅⁅b i, b j⁆, b ν⁆ := by
      rw [leibniz_lie, ← lie_skew (b j) ⁅b i, b ν⁆]; abel
    have J := congrArg (fun w => rho b w (zm K m')) hJ
    simp only [map_add, LinearMap.add_apply] at J
    have E1' := congrArg (rho b (b ν)) E1
    simp only [map_sub] at E1'
    unfold Ceq
    rw [hz, hc1 j hνj, hc1 i hνi, map_add, map_add, hc1' i j hνi hνj, hc1' j i hνj hνi]
    linear_combination (norm := abel) E1' + E2' + E3 - E4 + J
  intro i j
  rcases lt_trichotomy i j with hij | rfl | hji
  · by_cases hl : Low i m
    · have := case1 b j i m hij hl
      unfold Ceq at this ⊢
      rw [← lie_skew, map_neg, LinearMap.neg_apply, ← this]
      abel
    · obtain ⟨ν, m', hm, hl', hν⟩ := decomp hl
      exact case3 i j ν m' hm hl' hν (hν.trans hij)
  · unfold Ceq
    rw [lie_self, map_zero, LinearMap.zero_apply, sub_self]
  · by_cases hl : Low j m
    · exact case1 b i j m hji hl
    · obtain ⟨ν, m', hm, hl', hν⟩ := decomp hl
      exact case3 i j ν m' hm hl' (hν.trans hji) hν

theorem C_all (b : Basis ι K L) (n : ℕ) : ∀ m : ι →₀ ℕ, m.degree = n → ∀ x y, Ceq b x y (zm K m) := by
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    intro m hm
    apply step b m
    apply CP_of_CM
    intro m'' h''
    exact ih _ (by omega) m'' rfl

theorem C_full (b : Basis ι K L) (x y : L) (f : MvPolynomial ι K) : Ceq b x y f := by
  have := lin_ind (rho b x ∘ₗ rho b y - rho b y ∘ₗ rho b x - rho b ⁅x, y⁆) ⊥ (k := f.totalDegree + 1)
    (fun m _ => by
      have := C_all b m.degree m rfl x y
      unfold Ceq at this
      simp [this]) f ?_
  · rw [Submodule.mem_bot] at this
    simp only [LinearMap.sub_apply, LinearMap.comp_apply] at this
    exact sub_eq_zero.mp this
  · rw [Lt, mem_restrictSupport_iff]
    intro m hm
    have := le_totalDegree hm
    show m.degree < _
    rw [Finsupp.degree_apply]
    simp only [Finsupp.sum] at this
    omega

end OMA.X184w4U

namespace OMA.X184w4U

open MvPolynomial Module

variable {K : Type*} [Field K] {L : Type*} [LieRing L] [LieAlgebra K L]
  {ι : Type*} [LinearOrder ι]

noncomputable instance endLieRing : LieRing (Module.End K (MvPolynomial ι K)) :=
  LieRing.ofAssociativeRing

noncomputable instance endLieAlgebra : LieAlgebra K (Module.End K (MvPolynomial ι K)) :=
  LieAlgebra.ofAssociativeAlgebra

noncomputable def rhoLie (b : Basis ι K L) : L →ₗ⁅K⁆ Module.End K (MvPolynomial ι K) :=
  { rho b with
    map_lie' := fun {x y} => by
      apply LinearMap.ext
      intro f
      rw [LieRing.of_associative_ring_bracket]
      have := C_full b x y f
      unfold Ceq at this
      simp only [LinearMap.toFun_eq_coe, LinearMap.sub_apply, Module.End.mul_apply]
      exact this.symm }

noncomputable def rhoU (b : Basis ι K L) :
    UniversalEnvelopingAlgebra K L →ₐ[K] Module.End K (MvPolynomial ι K) :=
  UniversalEnvelopingAlgebra.lift K (rhoLie b)

theorem rhoU_ι (b : Basis ι K L) (x : L) (f : MvPolynomial ι K) :
    rhoU b (UniversalEnvelopingAlgebra.ι K x) f = rho b x f := by
  rw [rhoU, UniversalEnvelopingAlgebra.lift_ι_apply]
  rfl

theorem deg_of_hom {σ : MvPolynomial ι K} {p : ℕ} (hσ : σ ∈ homogeneousSubmodule ι K p)
    {m : ι →₀ ℕ} (hm : m ∈ σ.support) : m.degree = p := by
  rw [mem_homogeneousSubmodule] at hσ
  have := hσ (mem_support_iff.mp hm)
  rw [Finsupp.degree_eq_weight_one]
  exact this

theorem hom_mul_mem {σ : MvPolynomial ι K} {p k : ℕ} (hσ : σ ∈ homogeneousSubmodule ι K p)
    (f : MvPolynomial ι K) (hf : f ∈ Lt K ι k) : σ * f ∈ Lt K ι (k + p) := by
  apply lin_ind (LinearMap.mulLeft K σ) (Lt K ι (k + p)) _ f hf
  intro m hm
  rw [LinearMap.mulLeft_apply]
  rw [σ.as_sum, Finset.sum_mul]
  apply Submodule.sum_mem
  intro m'' hm''
  rw [zm, monomial_mul, mul_one]
  rw [Lt, monomial_mem_restrictSupport]
  left
  show (m'' + m).degree < k + p
  rw [map_add, deg_of_hom hσ hm'']
  omega

theorem Lt_zero {f : MvPolynomial ι K} (hf : f ∈ Lt K ι 0) : f = 0 := by
  rw [Lt, mem_restrictSupport_iff] at hf
  rw [← MvPolynomial.support_eq_empty]
  apply Finset.eq_empty_of_forall_notMem
  intro m hm
  have := hf hm
  simp at this

theorem hom_Lt {σ : MvPolynomial ι K} {p : ℕ} (hσ : σ ∈ homogeneousSubmodule ι K p)
    (h : σ ∈ Lt K ι p) : σ = 0 := by
  rw [Lt, mem_restrictSupport_iff] at h
  rw [← MvPolynomial.support_eq_empty]
  apply Finset.eq_empty_of_forall_notMem
  intro m hm
  have h1 := h hm
  have h2 := deg_of_hom hσ hm
  simp only [Set.mem_ofPred_eq] at h1
  omega

def Good (b : Basis ι K L) (p : ℕ) (a : UniversalEnvelopingAlgebra K L) (σ : MvPolynomial ι K) :
    Prop :=
  σ ∈ homogeneousSubmodule ι K p ∧
    ∀ d : ℕ, ∀ f ∈ Lt K ι (d + 1), rhoU b a f - σ * f ∈ Lt K ι (d + p)

theorem Good_maps {b : Basis ι K L} {p : ℕ} {a σ} (h : Good b p a σ) (k : ℕ)
    (g : MvPolynomial ι K) (hg : g ∈ Lt K ι k) : rhoU b a g ∈ Lt K ι (k + p) := by
  rcases k with _ | e
  · rw [Lt_zero hg, map_zero]; exact Submodule.zero_mem _
  · have h1 := h.2 e g hg
    have h2 := hom_mul_mem h.1 g hg
    have h3 := Lt_mono (K := K) (ι := ι) (show e + p ≤ e + 1 + p by omega) h1
    have := (Lt K ι _).add_mem h3 h2
    simpa using this

theorem Good_add {b : Basis ι K L} {p : ℕ} {a a' σ σ'} (h : Good b p a σ) (h' : Good b p a' σ') :
    Good b p (a + a') (σ + σ') := by
  refine ⟨Submodule.add_mem _ h.1 h'.1, fun d f hf => ?_⟩
  have := (Lt K ι _).add_mem (h.2 d f hf) (h'.2 d f hf)
  rw [map_add, LinearMap.add_apply, add_mul]
  convert this using 1
  abel

theorem Good_smul {b : Basis ι K L} {p : ℕ} {a σ} (c : K) (h : Good b p a σ) :
    Good b p (c • a) (c • σ) := by
  refine ⟨Submodule.smul_mem _ c h.1, fun d f hf => ?_⟩
  have := (Lt K ι _).smul_mem c (h.2 d f hf)
  rw [map_smul, LinearMap.smul_apply, smul_mul_assoc, ← smul_sub]
  exact this

theorem Good_zero (b : Basis ι K L) (p : ℕ) : Good b p 0 0 := by
  refine ⟨Submodule.zero_mem _, fun d f _ => ?_⟩
  simp

theorem Good_one (b : Basis ι K L) : Good b 0 1 1 := by
  refine ⟨(mem_homogeneousSubmodule _ _).mpr (isHomogeneous_one ι K), fun d f _ => ?_⟩
  simp

theorem Good_ι (b : Basis ι K L) (i : ι) : Good b 1 (UniversalEnvelopingAlgebra.ι K (b i)) (X i) := by
  refine ⟨(mem_homogeneousSubmodule _ _).mpr (isHomogeneous_X K i), fun d f hf => ?_⟩
  have := lin_ind (rhoI b i - LinearMap.mulLeft K (X i)) (Lt K ι (d + 1)) (k := d + 1)
    (fun m hm => by
      rw [LinearMap.sub_apply, rhoI_z, LinearMap.mulLeft_apply, zm, X, monomial_mul, one_mul,
        add_comm (Finsupp.single i 1)]
      exact Lt_mono (K := K) (ι := ι) (by omega) (B_mem b i m)) f hf
  rw [rhoU_ι, rho_b]
  simpa using this

theorem Good_mul {b : Basis ι K L} {p q : ℕ} {a c σ τ} (h : Good b p a σ) (h' : Good b q c τ) :
    Good b (p + q) (a * c) (σ * τ) := by
  refine ⟨?_, fun d f hf => ?_⟩
  · exact (mem_homogeneousSubmodule _ _).mpr
      (((mem_homogeneousSubmodule _ _).mp h.1).mul ((mem_homogeneousSubmodule _ _).mp h'.1))
  have hr := h'.2 d f hf
  have htf := hom_mul_mem h'.1 f hf
  have h1 := h.2 (d + q) (τ * f) (by rw [show d + q + 1 = d + 1 + q by omega]; exact htf)
  have h2 := Good_maps h _ _ hr
  have e : rhoU b (a * c) f - σ * τ * f =
      (rhoU b a (τ * f) - σ * (τ * f)) + rhoU b a (rhoU b c f - τ * f) := by
    rw [map_mul, Module.End.mul_apply, map_sub, mul_assoc]
    abel
  rw [e]
  have h1' := Lt_mono (K := K) (ι := ι) (show d + q + p ≤ d + (p + q) by omega) h1
  have h2' := Lt_mono (K := K) (ι := ι) (show d + q + p ≤ d + (p + q) by omega) h2
  exact (Lt K ι _).add_mem h1' h2'

theorem Good_lift {b : Basis ι K L} {k p : ℕ} {a σ} (h : Good b k a σ) (hkp : k < p) :
    Good b p a 0 := by
  refine ⟨Submodule.zero_mem _, fun d f hf => ?_⟩
  rw [zero_mul, sub_zero]
  exact Lt_mono (K := K) (ι := ι) (by omega) (Good_maps h _ f hf)

theorem Good_unique {b : Basis ι K L} {p : ℕ} {a σ σ'} (h : Good b p a σ) (h' : Good b p a σ') :
    σ = σ' := by
  have h1 := h.2 0 1 (zm_mem_Lt (m := 0) (by simp))
  have h2 := h'.2 0 1 (zm_mem_Lt (m := 0) (by simp))
  have := (Lt K ι _).sub_mem h2 h1
  rw [mul_one, mul_one, zero_add] at this
  have e : rhoU b a 1 - σ' - (rhoU b a 1 - σ) = σ - σ' := by abel
  rw [e] at this
  exact sub_eq_zero.mp (hom_Lt (Submodule.sub_mem _ h.1 h'.1) this)

noncomputable def W (b : Basis ι K L) (l : List ι) : UniversalEnvelopingAlgebra K L :=
  (l.map (fun i => UniversalEnvelopingAlgebra.ι K (b i))).prod

theorem W_cons (b : Basis ι K L) (i : ι) (l : List ι) :
    W b (i :: l) = UniversalEnvelopingAlgebra.ι K (b i) * W b l := by
  simp [W]

theorem Good_W (b : Basis ι K L) (l : List ι) :
    Good b l.length (W b l) (l.map (fun i => (X i : MvPolynomial ι K))).prod := by
  induction l with
  | nil => simpa [W] using Good_one b
  | cons i l ih =>
    rw [W_cons, List.map_cons, List.prod_cons, List.length_cons, add_comm]
    exact Good_mul (Good_ι b i) ih

end OMA.X184w4U

namespace OMA.X184w4U

open MvPolynomial Module

variable {K : Type*} [Field K] {L : Type*} [LieRing L] [LieAlgebra K L]
  {ι : Type*} [LinearOrder ι]

noncomputable instance ueLieRing : LieRing (UniversalEnvelopingAlgebra K L) :=
  LieRing.ofAssociativeRing

def E (b : Basis ι K L) (k : ℕ) : Submodule K (UniversalEnvelopingAlgebra K L) :=
  Submodule.span K {u | ∃ l : List ι, l.length < k ∧ W b l = u}

theorem W_mem (b : Basis ι K L) {l : List ι} {k : ℕ} (h : l.length < k) : W b l ∈ E b k :=
  Submodule.subset_span ⟨l, h, rfl⟩

theorem E_mono (b : Basis ι K L) {k k' : ℕ} (h : k ≤ k') : E b k ≤ E b k' := by
  apply Submodule.span_mono
  rintro u ⟨l, hl, rfl⟩
  exact ⟨l, by omega, rfl⟩

theorem E_zero (b : Basis ι K L) {u : UniversalEnvelopingAlgebra K L} (h : u ∈ E b 0) : u = 0 := by
  have : {u | ∃ l : List ι, l.length < 0 ∧ W b l = u} = (∅ : Set (UniversalEnvelopingAlgebra K L)) := by
    ext u; simp
  rw [E, this, Submodule.span_empty, Submodule.mem_bot] at h
  exact h

theorem ιb_mul_mem (b : Basis ι K L) (i : ι) {k : ℕ} {u} (hu : u ∈ E b k) :
    UniversalEnvelopingAlgebra.ι K (b i) * u ∈ E b (k + 1) := by
  induction hu using Submodule.span_induction with
  | mem x hx =>
    obtain ⟨l, hl, rfl⟩ := hx
    rw [← W_cons]
    exact W_mem b (by simp; omega)
  | zero => simp
  | add x y _ _ hx hy => rw [mul_add]; exact Submodule.add_mem _ hx hy
  | smul c x _ hx => rw [mul_smul_comm]; exact Submodule.smul_mem _ c hx

theorem ι_mul_mem (b : Basis ι K L) (x : L) {k : ℕ} {u} (hu : u ∈ E b k) :
    UniversalEnvelopingAlgebra.ι K x * u ∈ E b (k + 1) := by
  rw [← b.linearCombination_repr x, Finsupp.linearCombination_apply, Finsupp.sum, map_sum,
    Finset.sum_mul]
  apply Submodule.sum_mem
  intro i _
  rw [map_smul, smul_mul_assoc]
  exact Submodule.smul_mem _ _ (ιb_mul_mem b i hu)

theorem W_mul_mem (b : Basis ι K L) (l : List ι) {k : ℕ} {v} (hv : v ∈ E b k) :
    W b l * v ∈ E b (l.length + k) := by
  induction l with
  | nil => simpa [W] using hv
  | cons i l ih =>
    rw [W_cons, mul_assoc, List.length_cons, show l.length + 1 + k = l.length + k + 1 by omega]
    exact ιb_mul_mem b i ih

theorem mul_mem (b : Basis ι K L) {k k' : ℕ} {u v} (hu : u ∈ E b k) (hv : v ∈ E b k') :
    u * v ∈ E b (k + k') := by
  induction hu using Submodule.span_induction with
  | mem x hx =>
    obtain ⟨l, hl, rfl⟩ := hx
    exact E_mono b (by omega) (W_mul_mem b l hv)
  | zero => simp
  | add x y _ _ hx hy => rw [add_mul]; exact Submodule.add_mem _ hx hy
  | smul c x _ hx => rw [smul_mul_assoc]; exact Submodule.smul_mem _ c hx

theorem perm_mem (b : Basis ι K L) {l l' : List ι} (h : l.Perm l') : W b l - W b l' ∈ E b l.length := by
  induction h with
  | nil => simp
  | cons x _ ih =>
    rw [W_cons, W_cons, ← mul_sub, List.length_cons]
    exact ιb_mul_mem b x ih
  | swap x y l =>
    rw [W_cons, W_cons, W_cons, W_cons, ← mul_assoc, ← mul_assoc, ← sub_mul]
    have hl : UniversalEnvelopingAlgebra.ι K (b y) * UniversalEnvelopingAlgebra.ι K (b x)
        - UniversalEnvelopingAlgebra.ι K (b x) * UniversalEnvelopingAlgebra.ι K (b y)
        = UniversalEnvelopingAlgebra.ι K ⁅b y, b x⁆ := by
      rw [LieHom.map_lie, LieRing.of_associative_ring_bracket]
    rw [hl]
    have := ι_mul_mem b ⁅b y, b x⁆ (W_mem b (l := l) (k := l.length + 1) (by omega))
    exact E_mono b (by simp) this
  | trans h1 _ ih1 ih2 =>
    rw [← h1.length_eq] at ih2
    have := Submodule.add_mem _ ih1 ih2
    simpa using this

noncomputable def Γ (b : Basis ι K L) : MvPolynomial ι K →ₗ[K] UniversalEnvelopingAlgebra K L :=
  (MvPolynomial.basisMonomials ι K).constr K (fun m => W b (Finsupp.toMultiset m).toList)

theorem prodX (l : List ι) :
    (l.map (fun i => (X i : MvPolynomial ι K))).prod = zm K (Multiset.toFinsupp (l : Multiset ι)) := by
  induction l with
  | nil => simp [zm]
  | cons i l ih =>
    rw [List.map_cons, List.prod_cons, ih, ← Multiset.cons_coe, ← Multiset.singleton_add,
      Multiset.toFinsupp_add, Multiset.toFinsupp_singleton, zm, zm, X, monomial_mul, one_mul]

theorem claim (b : Basis ι K L) (p : ℕ) (a : UniversalEnvelopingAlgebra K L) (ha : a ∈ E b (p + 1)) :
    ∃ σ, Good b p a σ ∧ a - Γ b σ ∈ E b p := by
  induction ha using Submodule.span_induction with
  | mem x hx =>
    obtain ⟨l, hl, rfl⟩ := hx
    by_cases hlp : l.length = p
    · refine ⟨_, hlp ▸ Good_W b l, ?_⟩
      rw [prodX, Γ, constr_z, Multiset.toFinsupp_toMultiset]
      have hperm : l.Perm (l : Multiset ι).toList := by
        rw [← Multiset.coe_eq_coe, Multiset.coe_toList]
      have := perm_mem b hperm
      rw [hlp] at this
      exact this
    · refine ⟨0, Good_lift (Good_W b l) (by omega), ?_⟩
      rw [map_zero, sub_zero]
      exact W_mem b (by omega)
  | zero => exact ⟨0, Good_zero b p, by simp⟩
  | add x y _ _ hx hy =>
    obtain ⟨σ, hσ, hσ'⟩ := hx
    obtain ⟨τ, hτ, hτ'⟩ := hy
    refine ⟨σ + τ, Good_add hσ hτ, ?_⟩
    rw [map_add]
    have := Submodule.add_mem _ hσ' hτ'
    convert this using 1
    abel
  | smul c x _ hx =>
    obtain ⟨σ, hσ, hσ'⟩ := hx
    refine ⟨c • σ, Good_smul c hσ, ?_⟩
    rw [map_smul, ← smul_sub]
    exact Submodule.smul_mem _ c hσ'

theorem key (b : Basis ι K L) (p : ℕ) (a : UniversalEnvelopingAlgebra K L) (ha : a ∈ E b (p + 1))
    (h0 : Good b p a 0) : a ∈ E b p := by
  obtain ⟨σ, hσ, hσ'⟩ := claim b p a ha
  rw [Good_unique hσ h0, map_zero, sub_zero] at hσ'
  exact hσ'

theorem exhaust (b : Basis ι K L) (a : UniversalEnvelopingAlgebra K L) : ∃ k, a ∈ E b k := by
  obtain ⟨t, rfl⟩ : ∃ t, UniversalEnvelopingAlgebra.mkAlgHom K L t = a := Quot.exists_rep a
  induction t using TensorAlgebra.induction with
  | algebraMap r =>
    refine ⟨1, ?_⟩
    rw [AlgHom.commutes, Algebra.algebraMap_eq_smul_one]
    exact Submodule.smul_mem _ r (W_mem b (l := []) (by simp))
  | ι x =>
    refine ⟨2, ?_⟩
    have : UniversalEnvelopingAlgebra.mkAlgHom K L (TensorAlgebra.ι K x) =
        UniversalEnvelopingAlgebra.ι K x * 1 := by rw [mul_one]; rfl
    rw [this]
    exact ι_mul_mem b x (W_mem b (l := []) (by simp))
  | mul x y hx hy =>
    obtain ⟨k, hk⟩ := hx
    obtain ⟨k', hk'⟩ := hy
    exact ⟨k + k', by rw [map_mul]; exact mul_mem b hk hk'⟩
  | add x y hx hy =>
    obtain ⟨k, hk⟩ := hx
    obtain ⟨k', hk'⟩ := hy
    exact ⟨k + k', by
      rw [map_add]
      exact Submodule.add_mem _ (E_mono b (by omega) hk) (E_mono b (by omega) hk')⟩

theorem symbol (b : Basis ι K L) (a : UniversalEnvelopingAlgebra K L) (ha : a ≠ 0) :
    ∃ p σ, Good b p a σ ∧ σ ≠ 0 := by
  have hex : ∃ p, a ∈ E b (p + 1) := by
    obtain ⟨k, hk⟩ := exhaust b a
    rcases k with _ | k
    · exact absurd (E_zero b hk) ha
    · exact ⟨k, hk⟩
  classical
  let p := Nat.find hex
  have hp : a ∈ E b (p + 1) := Nat.find_spec hex
  obtain ⟨σ, hσ, -⟩ := claim b p a hp
  refine ⟨p, σ, hσ, ?_⟩
  rintro rfl
  have h1 := key b p a hp hσ
  rcases hpp : p with _ | p'
  · rw [hpp] at h1
    exact ha (E_zero b h1)
  · rw [hpp] at h1
    have := Nat.find_min' hex h1
    omega

theorem domain_of_basis (b : Basis ι K L) :
    NoZeroDivisors (UniversalEnvelopingAlgebra K L) ∧ Nontrivial (UniversalEnvelopingAlgebra K L) := by
  refine ⟨⟨fun {a c} hac => ?_⟩, ⟨⟨1, 0, fun h => ?_⟩⟩⟩
  · by_contra hne
    push Not at hne
    obtain ⟨p, σ, hσ, hσ0⟩ := symbol b a hne.1
    obtain ⟨q, τ, hτ, hτ0⟩ := symbol b c hne.2
    have h1 := Good_mul hσ hτ
    rw [hac] at h1
    have := Good_unique h1 (Good_zero b _)
    exact mul_ne_zero hσ0 hτ0 this
  · have := congrArg (fun u => rhoU b u (1 : MvPolynomial ι K)) h
    simp at this

end OMA.X184w4U

theorem OMA.X184w4U.isDomain_U (K : Type*) [Field K] (L : Type*) [LieRing L] [LieAlgebra K L] :
    IsDomain (UniversalEnvelopingAlgebra K L) := by
  letI : LinearOrder (Module.Basis.ofVectorSpaceIndex K L) := IsWellOrder.linearOrder WellOrderingRel
  obtain ⟨h1, h2⟩ := OMA.X184w4U.domain_of_basis (Module.Basis.ofVectorSpace K L)
  exact NoZeroDivisors.to_isDomain _

theorem OMA.solution : type_of% @OMA.S_mo_225283.main := by
  intro K _ L _ _
  exact OMA.X184w4U.isDomain_U K L
