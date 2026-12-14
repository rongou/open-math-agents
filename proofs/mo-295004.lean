import OMAStatements.S_mo_295004

/-!
# Proof of MO 295004: Periodic Group Cohomology with Finite `silp` Yields a `Q`-Extension

We prove `OMA.S_mo_295004.main` in four elementary stages over any ring `R` and `R`-module `M`,
then specialize to `R = MonoidAlgebra ℤ G` and `M = TrivialZ G`:

1. Iterate `q`-periodicity to `(m * q)`-periodicity above degree `k`.
2. Extend the degree-`Q` periodic chain isomorphism downwards from degree `k` to degree `0` using
   the vanishing of `H^{Q+r+1}(res, P r)` for `r < k` (since `s ≤ Q ≤ Q + r`).
3. Construct the pushout module `X = (M × P (Q - 1)) / range (α, -d (Q - 1))` and exhibit an
   explicit finite projective resolution of `X` of length `k + 2` via the truncated mapping cone
   of `f`, showing `HasFiniteProjDim R X`.
4. Assemble the exact `Q`-extension `0 → M → X → P (Q - 2) → ⋯ → P 0 → M → 0`.
-/

namespace OMA.P_mo_295004

open OMA.S_mo_295004

universe u

section Helpers

variable {R : Type u} [Ring R] {M : Type u} [AddCommGroup M] [Module R M]

/-- Transport `res.P a ≃ₗ[R] res.P b` along `h : a = b`. -/
def castP (res : ProjResolution R M) {a b : ℕ} (h : a = b) : res.P a ≃ₗ[R] res.P b :=
  h ▸ LinearEquiv.refl R (res.P a)

lemma castP_d (res : ProjResolution R M) {a b : ℕ} (h : a = b) :
    (castP res h).toLinearMap.comp (res.d a) =
      (res.d b).comp (castP res (congrArg Nat.succ h)).toLinearMap := by
  subst h
  rfl

lemma castP_comp (res : ProjResolution R M) {a b c : ℕ} (h1 : a = b) (h2 : b = c) (x : res.P a) :
    (castP res h2) ((castP res h1) x) = (castP res (h1.trans h2)) x := by
  subst h1
  subst h2
  rfl

lemma castP_trans_cancel (res : ProjResolution R M) {a b : ℕ} (h1 : a = b) (h2 : b = a)
    (x : res.P a) :
    (castP res h2) ((castP res h1) x) = x := by
  subst h1
  rfl

lemma d_comp_d (res : ProjResolution R M) (i : ℕ) :
    (res.d i).comp (res.d (i + 1)) = 0 := by
  ext x
  have hx : res.d (i + 1) x ∈ LinearMap.ker (res.d i) := by
    rw [res.exact_succ i]
    exact ⟨x, rfl⟩
  exact hx

lemma d_comp_d_apply (res : ProjResolution R M) (i : ℕ) (x : res.P (i + 2)) :
    res.d i (res.d (i + 1) x) = 0 :=
  congrArg (fun φ => φ x) (d_comp_d res i)

lemma ε_comp_d0 (res : ProjResolution R M) :
    res.ε.comp (res.d 0) = 0 := by
  ext x
  have hx : res.d 0 x ∈ LinearMap.ker res.ε := by
    rw [res.exact_zero]
    exact ⟨x, rfl⟩
  exact hx

lemma ε_comp_d0_apply (res : ProjResolution R M) (x : res.P 1) :
    res.ε (res.d 0 x) = 0 :=
  congrArg (fun φ => φ x) (ε_comp_d0 res)

instance punitProjective : Module.Projective R PUnit.{u + 1} :=
  Module.Projective.of_lifting_property'' fun _ _ => ⟨0, Subsingleton.elim _ _⟩

/-- `HasFiniteProjDim` is preserved across `R`-linear equivalences. -/
lemma hasFiniteProjDim_of_equiv {X Y : Type u} [AddCommGroup X] [Module R X]
    [AddCommGroup Y] [Module R Y] (e : X ≃ₗ[R] Y) (hY : HasFiniteProjDim R Y) :
    HasFiniteProjDim R X := by
  rcases hY with ⟨L, res, hL⟩
  refine ⟨L, {
    P := res.P
    ε := e.symm.toLinearMap.comp res.ε
    d := res.d
    surj_ε := e.symm.surjective.comp res.surj_ε
    exact_zero := by
      rw [LinearMap.ker_comp, LinearEquiv.ker, Submodule.comap_bot, res.exact_zero]
    exact_succ := res.exact_succ
  }, hL⟩

end Helpers

section Periodicity

variable {R : Type u} [Ring R] {M : Type u} [AddCommGroup M] [Module R M]

/-- Iterating a `q`-periodic resolution `m` times (`1 ≤ m`) yields an `(m * q)`-periodic
resolution after the same degree `k`. -/
lemma isPeriodicResolution_mul (res : ProjResolution R M) {q k : ℕ}
    (hper : IsPeriodicResolution res q k) :
    ∀ m : ℕ, 1 ≤ m → IsPeriodicResolution res (m * q) k := by
  rcases hper with ⟨f, hf⟩
  intro m hm
  induction m with
  | zero => omega
  | succ m ih =>
      cases m with
      | zero =>
          refine ⟨fun i hi => (castP res (by simp : 1 * q + i = q + i)).trans (f i hi), ?_⟩
          intro i hi
          have h1 : 1 * q + i = q + i := by simp
          have h2 : 1 * q + (i + 1) = q + (i + 1) := by simp
          calc
            ((castP res h1).trans (f i hi)).toLinearMap.comp (res.d (1 * q + i))
              = (f i hi).toLinearMap.comp ((castP res h1).toLinearMap.comp (res.d (1 * q + i))) :=
                  rfl
            _ = (f i hi).toLinearMap.comp ((res.d (q + i)).comp (castP res h2).toLinearMap) := by
                  rw [castP_d res h1]
            _ = ((f i hi).toLinearMap.comp (res.d (q + i))).comp (castP res h2).toLinearMap := rfl
            _ = ((res.d i).comp (f (i + 1) (Nat.le_succ_of_le hi)).toLinearMap).comp
                  (castP res h2).toLinearMap := by
                  rw [hf i hi]
            _ = (res.d i).comp
                  ((castP res h2).trans (f (i + 1) (Nat.le_succ_of_le hi))).toLinearMap := rfl
      | succ m' =>
          obtain ⟨g, hg⟩ := ih (Nat.succ_le_succ (Nat.zero_le m'))
          let n := m' + 1
          refine ⟨fun i hi =>
            ((castP res (by rw [Nat.succ_mul, Nat.add_assoc] :
                (n + 1) * q + i = n * q + (q + i))).trans
              (g (q + i) (by omega))).trans (f i hi), ?_⟩
          intro i hi
          have h1 : (n + 1) * q + i = n * q + (q + i) := by rw [Nat.succ_mul, Nat.add_assoc]
          have h2 : (n + 1) * q + (i + 1) = n * q + (q + (i + 1)) := by
            rw [Nat.succ_mul, Nat.add_assoc]
          calc
            (((castP res h1).trans (g (q + i) (by omega))).trans (f i hi)).toLinearMap.comp
                (res.d ((n + 1) * q + i))
              = (f i hi).toLinearMap.comp ((g (q + i) (by omega)).toLinearMap.comp
                  ((castP res h1).toLinearMap.comp (res.d ((n + 1) * q + i)))) := rfl
            _ = (f i hi).toLinearMap.comp ((g (q + i) (by omega)).toLinearMap.comp
                  ((res.d (n * q + (q + i))).comp (castP res h2).toLinearMap)) := by
                  rw [castP_d res h1]
            _ = (f i hi).toLinearMap.comp ((((g (q + i) (by omega)).toLinearMap.comp
                  (res.d (n * q + (q + i)))).comp (castP res h2).toLinearMap)) := rfl
            _ = (f i hi).toLinearMap.comp (((res.d (q + i)).comp
                  (g (q + (i + 1)) (by omega)).toLinearMap).comp (castP res h2).toLinearMap) := by
                  rw [hg (q + i) (by omega)]; rfl
            _ = (((f i hi).toLinearMap.comp (res.d (q + i))).comp
                  (g (q + (i + 1)) (by omega)).toLinearMap).comp (castP res h2).toLinearMap := rfl
            _ = (((res.d i).comp (f (i + 1) (Nat.le_succ_of_le hi)).toLinearMap).comp
                  (g (q + (i + 1)) (by omega)).toLinearMap).comp (castP res h2).toLinearMap := by
                  rw [hf i hi]
            _ = (res.d i).comp ((((castP res h2).trans
                  (g (q + (i + 1)) (by omega))).trans
                  (f (i + 1) (Nat.le_succ_of_le hi))).toLinearMap) := rfl

/-- Extend a partial degree-`Q` chain map defined for `i ≥ r + 1` down by one step to `i ≥ r`
using `CohomologyVanishesAt res (Q + r) (res.P r)`. -/
lemma extend_one_step (res : ProjResolution R M) (Q r : ℕ)
    (f : ∀ i, r + 1 ≤ i → res.P (Q + i) →ₗ[R] res.P i)
    (hcomm : ∀ (i : ℕ) (hi : r + 1 ≤ i),
      (f i hi).comp (res.d (Q + i)) = (res.d i).comp (f (i + 1) (Nat.le_succ_of_le hi)))
    (hvan : CohomologyVanishesAt res (Q + r) (res.P r)) :
    ∃ f' : ∀ i, r ≤ i → res.P (Q + i) →ₗ[R] res.P i,
      (∀ (i : ℕ) (hi : r ≤ i),
        (f' i hi).comp (res.d (Q + i)) = (res.d i).comp (f' (i + 1) (Nat.le_succ_of_le hi))) ∧
      (∀ (i : ℕ) (hi : r + 1 ≤ i), f' i (Nat.le_of_succ_le hi) = f i hi) := by
  let c : res.P (Q + r + 1) →ₗ[R] res.P r := (res.d r).comp (f (r + 1) le_rfl)
  have hc : c.comp (res.d (Q + r + 1)) = 0 := by
    calc
      c.comp (res.d (Q + r + 1))
        = (res.d r).comp ((f (r + 1) le_rfl).comp (res.d (Q + (r + 1)))) := rfl
      _ = (res.d r).comp ((res.d (r + 1)).comp (f (r + 2) (by omega))) := by
            rw [hcomm (r + 1) le_rfl]
      _ = ((res.d r).comp (res.d (r + 1))).comp (f (r + 2) (by omega)) := rfl
      _ = 0 := by rw [d_comp_d res r, LinearMap.zero_comp]
  obtain ⟨fr, hfr⟩ := hvan c hc
  let f' : ∀ i, r ≤ i → res.P (Q + i) →ₗ[R] res.P i := fun i hi =>
    if h : r + 1 ≤ i then f i h
    else
      have heq : i = r := by omega
      heq ▸ fr
  have hf'_ge : ∀ (i : ℕ) (hi : r + 1 ≤ i), f' i (Nat.le_of_succ_le hi) = f i hi := by
    intro i hi
    simp only [f', dif_pos hi]
  have hf'_eq : f' r le_rfl = fr := by
    simp only [f', dif_neg (Nat.not_succ_le_self r)]
  refine ⟨f', ?_, hf'_ge⟩
  intro i hi
  by_cases h : r + 1 ≤ i
  · rw [hf'_ge i h, hf'_ge (i + 1) (Nat.le_succ_of_le h)]
    exact hcomm i h
  · have hir : i = r := by omega
    subst i
    rw [hf'_eq, hf'_ge (r + 1) le_rfl]
    exact hfr.symm

/-- Extend a degree-`Q` periodic chain isomorphism defined for `i ≥ k` all the way down to a
full chain map `f : (i : ℕ) → res.P (Q + i) →ₗ[R] res.P i` that remains bijective for `i ≥ k`. -/
lemma extend_chain_map (res : ProjResolution R M) (Q k s : ℕ) (hsQ : s ≤ Q)
    (hper : IsPeriodicResolution res Q k)
    (hvan : ∀ (P : Type u) [AddCommGroup P] [Module R P] [Module.Projective R P] (j : ℕ),
      s ≤ j → CohomologyVanishesAt res j P) :
    ∃ f : (i : ℕ) → res.P (Q + i) →ₗ[R] res.P i,
      (∀ i, (f i).comp (res.d (Q + i)) = (res.d i).comp (f (i + 1))) ∧
      (∀ i, k ≤ i → Function.Bijective (f i)) := by
  rcases hper with ⟨g, hg⟩
  have hdown : ∀ t ≤ k,
      ∃ f : ∀ i, k - t ≤ i → res.P (Q + i) →ₗ[R] res.P i,
        (∀ (i : ℕ) (hi : k - t ≤ i),
          (f i hi).comp (res.d (Q + i)) = (res.d i).comp (f (i + 1) (Nat.le_succ_of_le hi))) ∧
        (∀ (i : ℕ) (hi : k ≤ i), f i (by omega) = (g i hi).toLinearMap) := by
    intro t
    induction t with
    | zero =>
        intro _
        refine ⟨fun i hi => (g i (by omega)).toLinearMap, ?_, ?_⟩
        · intro i hi; exact hg i (by omega)
        · intro i hi; rfl
    | succ t ih =>
        intro ht
        obtain ⟨f, hcomm, hagree⟩ := ih (Nat.le_of_succ_le ht)
        let f_shifted : ∀ i, k - (t + 1) + 1 ≤ i → res.P (Q + i) →ₗ[R] res.P i :=
          fun i hi => f i (by omega)
        have hcomm_shifted : ∀ (i : ℕ) (hi : k - (t + 1) + 1 ≤ i),
            (f_shifted i hi).comp (res.d (Q + i)) =
              (res.d i).comp (f_shifted (i + 1) (Nat.le_succ_of_le hi)) :=
          fun i hi => hcomm i (by omega)
        obtain ⟨f', hcomm', hge'⟩ := extend_one_step res Q (k - (t + 1)) f_shifted hcomm_shifted
          (hvan (res.P (k - (t + 1))) (Q + (k - (t + 1))) (by omega))
        refine ⟨f', hcomm', ?_⟩
        intro i hi
        have hi' : k - (t + 1) + 1 ≤ i := by omega
        rw [hge' i hi']
        exact hagree i hi
  obtain ⟨f0, hcomm0, hagree0⟩ := hdown k le_rfl
  refine ⟨fun i => f0 i (by omega), fun i => hcomm0 i (by omega), ?_⟩
  intro i hi
  dsimp only
  rw [hagree0 i hi]
  exact (g i hi).bijective

end Periodicity

section PushoutAndResolution

variable {R : Type u} [Ring R] {M : Type u} [AddCommGroup M] [Module R M]

/-- The pushout submodule `range (ε ∘ f 0, -d Q₀)` inside `M × P Q₀` where `Q = Q₀ + 1`. -/
def pushoutSub (res : ProjResolution R M) (Q₀ : ℕ)
    (f0 : res.P (Q₀ + 1) →ₗ[R] res.P 0) : Submodule R (M × res.P Q₀) :=
  LinearMap.range ((res.ε.comp f0).prod (-res.d Q₀))

/-- The quotient module `X` sitting in degree 1 of the `Q`-extension. -/
abbrev PushoutMod (res : ProjResolution R M) (Q₀ : ℕ)
    (f0 : res.P (Q₀ + 1) →ₗ[R] res.P 0) : Type u :=
  (M × res.P Q₀) ⧸ pushoutSub res Q₀ f0

/-- Case tag for the truncated mapping-cone resolution of length `k + 2`. -/
inductive ConeIdx (k i : ℕ) : Type
  | le (h : i ≤ k + 1)
  | top (h : i = k + 2)
  | gt (h : k + 3 ≤ i)

def classifyCone (k i : ℕ) : ConeIdx k i :=
  if h1 : i ≤ k + 1 then .le h1
  else if h2 : i = k + 2 then .top h2
  else .gt (by omega)

def coneTermAux (res : ProjResolution R M) (Q₀ k i : ℕ) : ConeIdx k i → Type u
  | .le _ => res.P i × res.P (Q₀ + i)
  | .top _ => res.P (k + 1)
  | .gt _ => PUnit.{u + 1}

instance coneTermAuxAdd (res : ProjResolution R M) (Q₀ k i : ℕ) :
    ∀ c : ConeIdx k i, AddCommGroup (coneTermAux res Q₀ k i c)
  | .le _ => inferInstanceAs (AddCommGroup (res.P i × res.P (Q₀ + i)))
  | .top _ => inferInstanceAs (AddCommGroup (res.P (k + 1)))
  | .gt _ => inferInstanceAs (AddCommGroup PUnit.{u + 1})

instance coneTermAuxMod (res : ProjResolution R M) (Q₀ k i : ℕ) :
    ∀ c : ConeIdx k i, Module R (coneTermAux res Q₀ k i c)
  | .le _ => inferInstanceAs (Module R (res.P i × res.P (Q₀ + i)))
  | .top _ => inferInstanceAs (Module R (res.P (k + 1)))
  | .gt _ => inferInstanceAs (Module R PUnit.{u + 1})

instance coneTermAuxProj (res : ProjResolution R M) (Q₀ k i : ℕ) :
    ∀ c : ConeIdx k i, Module.Projective R (coneTermAux res Q₀ k i c)
  | .le _ => inferInstanceAs (Module.Projective R (res.P i × res.P (Q₀ + i)))
  | .top _ => inferInstanceAs (Module.Projective R (res.P (k + 1)))
  | .gt _ => inferInstanceAs (Module.Projective R PUnit.{u + 1})

/-- Degree-`i` term of the truncated mapping-cone resolution of `PushoutMod`. -/
abbrev coneTerm (res : ProjResolution R M) (Q₀ k i : ℕ) : Type u :=
  coneTermAux res Q₀ k i (classifyCone k i)

def coneEquivCast (res : ProjResolution R M) (Q₀ k i : ℕ) {c1 c2 : ConeIdx k i} (h : c1 = c2) :
    coneTermAux res Q₀ k i c1 ≃ₗ[R] coneTermAux res Q₀ k i c2 :=
  h ▸ LinearEquiv.refl R (coneTermAux res Q₀ k i c1)

def coneEquivLe (res : ProjResolution R M) (Q₀ k i : ℕ) (hi : i ≤ k + 1) :
    coneTerm res Q₀ k i ≃ₗ[R] res.P i × res.P (Q₀ + i) :=
  coneEquivCast res Q₀ k i (by simp [classifyCone, hi] : classifyCone k i = .le hi)

def coneEquivTop (res : ProjResolution R M) (Q₀ k : ℕ) :
    coneTerm res Q₀ k (k + 2) ≃ₗ[R] res.P (k + 1) :=
  coneEquivCast res Q₀ k (k + 2) (by
    have h1 : ¬ (k + 2 ≤ k + 1) := by omega
    simp [classifyCone, h1] : classifyCone k (k + 2) = .top rfl)

lemma coneTerm_subsingleton (res : ProjResolution R M) (Q₀ k i : ℕ) (hi : k + 3 ≤ i) :
    Subsingleton (coneTerm res Q₀ k i) := by
  have hc : classifyCone k i = .gt hi := by
    have h1 : ¬ (i ≤ k + 1) := by omega
    have h2 : ¬ (i = k + 2) := by omega
    simp [classifyCone, h1, h2]
  change Subsingleton (coneTermAux res Q₀ k i (classifyCone k i))
  rw [hc]
  exact inferInstanceAs (Subsingleton PUnit.{u + 1})

/-- Explicit finite projective resolution of `PushoutMod` of length `k + 2`, establishing
`HasFiniteProjDim R (PushoutMod res Q₀ (f 0))`. -/
lemma pushout_hasFiniteProjDim (res : ProjResolution R M) (Q₀ k : ℕ)
    (f : (i : ℕ) → res.P ((Q₀ + 1) + i) →ₗ[R] res.P i)
    (hcomm : ∀ i, (f i).comp (res.d ((Q₀ + 1) + i)) = (res.d i).comp (f (i + 1)))
    (hbij : ∀ i, k ≤ i → Function.Bijective (f i)) :
    HasFiniteProjDim R (PushoutMod res Q₀ (f 0)) := by
  let e_k1 : res.P ((Q₀ + 1) + (k + 1)) ≃ₗ[R] res.P (k + 1) :=
    LinearEquiv.ofBijective (f (k + 1)) (hbij (k + 1) (by omega))
  -- Augmentation `C 0 = P 0 × P Q₀ → PushoutMod`
  let ε0 : res.P 0 × res.P Q₀ →ₗ[R] PushoutMod res Q₀ (f 0) :=
    (Submodule.mkQ (pushoutSub res Q₀ (f 0))).comp
      ((res.ε.comp (LinearMap.fst R (res.P 0) (res.P Q₀))).prod
        (LinearMap.snd R (res.P 0) (res.P Q₀)))
  let εX : coneTerm res Q₀ k 0 →ₗ[R] PushoutMod res Q₀ (f 0) :=
    ε0.comp (coneEquivLe res Q₀ k 0 (Nat.zero_le _)).toLinearMap
  -- Mapping-cone differential `∂_i : P (i + 1) × P (Q₀ + (i + 1)) → P i × P (Q₀ + i)`
  let dMid (i : ℕ) : res.P (i + 1) × res.P (Q₀ + (i + 1)) →ₗ[R] res.P i × res.P (Q₀ + i) :=
    let fi : res.P (Q₀ + (i + 1)) →ₗ[R] res.P i :=
      (f i).comp (castP res (by omega : Q₀ + (i + 1) = (Q₀ + 1) + i)).toLinearMap
    ((res.d i).comp (LinearMap.fst R _ _) + fi.comp (LinearMap.snd R _ _)).prod
      ((-res.d (Q₀ + i)).comp (LinearMap.snd R _ _))
  -- Top differential `∂_{k+1} : P (k + 1) → P (k + 1) × P (Q₀ + (k + 1))`
  let dTop : res.P (k + 1) →ₗ[R] res.P (k + 1) × res.P (Q₀ + (k + 1)) :=
    let g : res.P (k + 1) →ₗ[R] res.P (Q₀ + (k + 1)) :=
      (castP res (by omega : (Q₀ + 1) + k = Q₀ + (k + 1))).toLinearMap.comp
        ((res.d ((Q₀ + 1) + k)).comp e_k1.symm.toLinearMap)
    (LinearMap.id : res.P (k + 1) →ₗ[R] res.P (k + 1)).prod (-g)
  -- Assemble differential `dX i : coneTerm (i + 1) →ₗ[R] coneTerm i`
  let dX : (i : ℕ) → coneTerm res Q₀ k (i + 1) →ₗ[R] coneTerm res Q₀ k i := fun i =>
    if h1 : i ≤ k then
      ((coneEquivLe res Q₀ k i (by omega)).symm.toLinearMap.comp (dMid i)).comp
        (coneEquivLe res Q₀ k (i + 1) (by omega)).toLinearMap
    else if h2 : i = k + 1 then
      h2 ▸ (((coneEquivLe res Q₀ k (k + 1) le_rfl).symm.toLinearMap.comp dTop).comp
        (coneEquivTop res Q₀ k).toLinearMap)
    else 0
  have hdX_le : ∀ (i : ℕ) (hi : i ≤ k),
      dX i = ((coneEquivLe res Q₀ k i (by omega)).symm.toLinearMap.comp (dMid i)).comp
        (coneEquivLe res Q₀ k (i + 1) (by omega)).toLinearMap := by
    intro i hi; simp only [dX, dif_pos hi]
  have hdX_top :
      dX (k + 1) = ((coneEquivLe res Q₀ k (k + 1) le_rfl).symm.toLinearMap.comp dTop).comp
        (coneEquivTop res Q₀ k).toLinearMap := by
    have h1 : ¬ (k + 1 ≤ k) := by omega
    simp only [dX, dif_neg h1, ↓reduceDIte]
  have hdX_gt : ∀ (i : ℕ), k + 2 ≤ i → dX i = 0 := by
    intro i hi
    have h1 : ¬ (i ≤ k) := by omega
    have h2 : ¬ (i = k + 1) := by omega
    simp only [dX, dif_neg h1, dif_neg h2]
  -- 1. Surjectivity of `εX`
  have hsurj : Function.Surjective εX := by
    intro x
    obtain ⟨⟨m, p⟩, rfl⟩ := Submodule.Quotient.mk_surjective _ x
    obtain ⟨p0, hp0⟩ := res.surj_ε m
    refine ⟨(coneEquivLe res Q₀ k 0 (Nat.zero_le _)).symm (p0, p), ?_⟩
    simp only [εX, ε0, LinearMap.comp_apply, LinearEquiv.coe_coe, LinearEquiv.apply_symm_apply,
      LinearMap.prod_apply, Function.prod, LinearMap.fst_apply, LinearMap.snd_apply,
      Submodule.mkQ_apply, hp0]
  -- 2. Exactness at degree 0: `ker εX = range (dX 0)`
  have hexact0 : LinearMap.ker εX = LinearMap.range (dX 0) := by
    ext z
    simp only [LinearMap.mem_ker, LinearMap.mem_range]
    let e0 := coneEquivLe res Q₀ k 0 (Nat.zero_le _)
    let e1 := coneEquivLe res Q₀ k 1 (by omega)
    constructor
    · intro hz
      rcases hze : e0 z with ⟨p0, p⟩
      have hq : Submodule.Quotient.mk (res.ε p0, p) = (0 : PushoutMod res Q₀ (f 0)) := by
        simpa [εX, ε0, e0, hze, Function.prod] using hz
      rw [Submodule.Quotient.mk_eq_zero] at hq
      obtain ⟨w, hw⟩ := hq
      have hw1 : res.ε (f 0 w) = res.ε p0 := congrArg Prod.fst hw
      have hw2 : -res.d Q₀ w = p := congrArg Prod.snd hw
      have hker : p0 - f 0 w ∈ LinearMap.ker res.ε := by
        simp [LinearMap.mem_ker, map_sub, hw1]
      rw [res.exact_zero] at hker
      obtain ⟨p1, hp1⟩ := hker
      refine ⟨e1.symm (p1, (castP res (by omega : (Q₀ + 1) + 0 = Q₀ + 1)) w), ?_⟩
      apply e0.injective
      rw [hdX_le 0 (Nat.zero_le k)]
      simp only [e0, e1, dMid, LinearMap.comp_apply, LinearEquiv.coe_coe,
        LinearEquiv.apply_symm_apply, LinearMap.prod_apply, Function.prod, LinearMap.add_apply,
        LinearMap.fst_apply, LinearMap.snd_apply, LinearMap.neg_apply]
      have hcast : (castP res (by omega : Q₀ + 1 = (Q₀ + 1) + 0))
          ((castP res (by omega : (Q₀ + 1) + 0 = Q₀ + 1)) w) = w :=
        castP_trans_cancel res _ _ w
      have hd0w : res.d (Q₀ + 0) ((castP res (by omega : (Q₀ + 1) + 0 = Q₀ + 1)) w) =
          res.d Q₀ w := by
        simp [castP]
      rw [hcast, hd0w, hp1, sub_add_cancel, hw2]
      exact hze.symm
    · rintro ⟨u, rfl⟩
      rw [hdX_le 0 (Nat.zero_le k)]
      rcases hue : e1 u with ⟨p1, w⟩
      simp only [εX, ε0, e1, dMid, LinearMap.comp_apply, LinearEquiv.coe_coe,
        LinearEquiv.apply_symm_apply, hue, LinearMap.prod_apply, Function.prod, LinearMap.add_apply,
        LinearMap.fst_apply, LinearMap.snd_apply, LinearMap.neg_apply, Submodule.mkQ_apply]
      rw [Submodule.Quotient.mk_eq_zero]
      rw [map_add, ε_comp_d0_apply res p1, zero_add]
      refine ⟨(castP res (by omega : Q₀ + 1 = (Q₀ + 1) + 0)) w, ?_⟩
      apply Prod.ext
      · rfl
      · simp [castP]
  -- 3. Exactness at `dX i` for all `i : ℕ`
  have hexact_succ : ∀ i : ℕ, LinearMap.ker (dX i) = LinearMap.range (dX (i + 1)) := by
    intro i
    by_cases hi1 : i + 1 ≤ k
    · -- Case `i + 1 ≤ k`: both `dX i` and `dX (i + 1)` are `dMid`
      ext z
      simp only [LinearMap.mem_ker, LinearMap.mem_range]
      let ei := coneEquivLe res Q₀ k i (by omega)
      let ei1 := coneEquivLe res Q₀ k (i + 1) (by omega)
      let ei2 := coneEquivLe res Q₀ k (i + 2) (by omega)
      have hcomm_cast :
          ∀ x : res.P (Q₀ + (i + 2)),
            (f i) ((castP res (by omega : Q₀ + (i + 1) = (Q₀ + 1) + i))
              (res.d (Q₀ + (i + 1)) x)) =
            res.d i ((f (i + 1)) ((castP res (by omega : Q₀ + (i + 2) = (Q₀ + 1) + (i + 1))) x)) := by
        intro x
        have h1 := castP_d res (by omega : Q₀ + (i + 1) = (Q₀ + 1) + i)
        have h1x := congrArg (fun φ => φ x) h1
        simp only [LinearMap.comp_apply, LinearEquiv.coe_coe] at h1x
        rw [h1x]
        exact congrArg (fun φ => φ ((castP res (by omega : Q₀ + (i + 2) = (Q₀ + 1) + (i + 1))) x))
          (hcomm i)
      constructor
      · intro hz
        rw [hdX_le i (by omega)] at hz
        have hmid0 : dMid i (ei1 z) = 0 := by
          apply ei.symm.injective
          simpa [ei, ei1] using hz
        rcases hze : ei1 z with ⟨y, w⟩
        rw [hze] at hmid0
        have h1 : res.d i y + (f i) ((castP res (by omega : Q₀ + (i + 1) = (Q₀ + 1) + i)) w) = 0 :=
          congrArg Prod.fst hmid0
        have h2 : -res.d (Q₀ + i) w = 0 := congrArg Prod.snd hmid0
        have hw_ker : w ∈ LinearMap.ker (res.d (Q₀ + i)) := by
          simpa [LinearMap.mem_ker] using neg_eq_zero.mp h2
        rw [res.exact_succ (Q₀ + i)] at hw_ker
        obtain ⟨w', hw'⟩ := hw_ker
        have hw'' : res.d (Q₀ + (i + 1)) w' = w := hw'
        have hy_ker : y + (f (i + 1))
            ((castP res (by omega : Q₀ + (i + 2) = (Q₀ + 1) + (i + 1))) w') ∈
            LinearMap.ker (res.d i) := by
          simp only [LinearMap.mem_ker, map_add]
          rw [← hcomm_cast w', hw'', h1]
        rw [res.exact_succ i] at hy_ker
        obtain ⟨y', hy'⟩ := hy_ker
        refine ⟨ei2.symm (y', -w'), ?_⟩
        apply ei1.injective
        rw [hdX_le (i + 1) hi1]
        simp only [ei1, ei2, dMid, LinearMap.comp_apply, LinearEquiv.coe_coe,
          LinearEquiv.apply_symm_apply, LinearMap.prod_apply, Function.prod, LinearMap.add_apply,
          LinearMap.fst_apply, LinearMap.snd_apply, LinearMap.neg_apply, map_neg, neg_neg]
        rw [hy', add_neg_cancel_right, hw'', hze]
      · rintro ⟨u, rfl⟩
        rw [hdX_le i (by omega), hdX_le (i + 1) hi1]
        rcases hue : ei2 u with ⟨y', w'⟩
        apply ei.injective
        simp only [ei, ei2, dMid, LinearMap.comp_apply, LinearEquiv.coe_coe,
          LinearEquiv.apply_symm_apply, hue, LinearMap.prod_apply, Function.prod,
          LinearMap.add_apply, LinearMap.fst_apply, LinearMap.snd_apply, LinearMap.neg_apply,
          map_add, map_neg, map_zero]
        apply Prod.ext
        · dsimp only
          rw [d_comp_d_apply res i y', zero_add, hcomm_cast w', add_neg_cancel]
          rfl
        · dsimp only
          simp only [neg_neg]
          exact d_comp_d_apply res (Q₀ + i) w'
    · by_cases hi2 : i = k
      · -- Case `i = k`: `dX k` is `dMid k` and `dX (k + 1)` is `dTop`
        subst i
        ext z
        simp only [LinearMap.mem_ker, LinearMap.mem_range]
        let ek := coneEquivLe res Q₀ k k (by omega)
        let ek1 := coneEquivLe res Q₀ k (k + 1) le_rfl
        let etop := coneEquivTop res Q₀ k
        constructor
        · intro hz
          rw [hdX_le k le_rfl] at hz
          have hmid0 : dMid k (ek1 z) = 0 := by
            apply ek.symm.injective
            simpa [ek, ek1] using hz
          rcases hze : ek1 z with ⟨y, w⟩
          rw [hze] at hmid0
          have h1 : res.d k y + (f k) ((castP res (by omega : Q₀ + (k + 1) = (Q₀ + 1) + k)) w) = 0 :=
            congrArg Prod.fst hmid0
          have hw_eq : w = -(castP res (by omega : (Q₀ + 1) + k = Q₀ + (k + 1)))
              (res.d ((Q₀ + 1) + k) (e_k1.symm y)) := by
            apply (castP res (by omega : Q₀ + (k + 1) = (Q₀ + 1) + k)).injective
            apply (hbij k le_rfl).1
            have hcomm_y :
                (f k) (res.d ((Q₀ + 1) + k) (e_k1.symm y)) = res.d k y := by
              have h := congrArg (fun φ => φ (e_k1.symm y)) (hcomm k)
              simp only [LinearMap.comp_apply] at h
              rw [h]
              congr 1
              exact e_k1.apply_symm_apply y
            have hcancel : (castP res (by omega : Q₀ + (k + 1) = (Q₀ + 1) + k))
                ((castP res (by omega : (Q₀ + 1) + k = Q₀ + (k + 1)))
                  (res.d ((Q₀ + 1) + k) (e_k1.symm y))) =
                res.d ((Q₀ + 1) + k) (e_k1.symm y) :=
              castP_trans_cancel res _ _ _
            rw [map_neg, map_neg, hcancel, hcomm_y]
            exact eq_neg_of_add_eq_zero_right h1
          refine ⟨etop.symm y, ?_⟩
          apply ek1.injective
          rw [hdX_top]
          simp only [ek1, etop, dTop, LinearMap.comp_apply, LinearEquiv.coe_coe,
            LinearEquiv.apply_symm_apply, LinearMap.prod_apply, Function.prod, LinearMap.id_apply,
            LinearMap.neg_apply]
          rw [← hw_eq, hze]
        · rintro ⟨u, rfl⟩
          rw [hdX_le k le_rfl, hdX_top]
          let y := etop u
          apply ek.injective
          simp only [ek, dMid, dTop, LinearMap.comp_apply, LinearEquiv.coe_coe,
            LinearEquiv.apply_symm_apply, LinearMap.prod_apply, Function.prod, LinearMap.add_apply,
            LinearMap.fst_apply, LinearMap.snd_apply, LinearMap.id_apply, LinearMap.neg_apply,
            map_neg, map_zero]
          apply Prod.ext
          · dsimp only
            have hcancel : (castP res (by omega : Q₀ + (k + 1) = (Q₀ + 1) + k))
                ((castP res (by omega : (Q₀ + 1) + k = Q₀ + (k + 1)))
                  (res.d ((Q₀ + 1) + k) (e_k1.symm y))) =
                res.d ((Q₀ + 1) + k) (e_k1.symm y) :=
              castP_trans_cancel res _ _ _
            rw [hcancel]
            have h := congrArg (fun φ => φ (e_k1.symm y)) (hcomm k)
            simp only [LinearMap.comp_apply] at h
            rw [h]
            have heq : (f (k + 1)) (e_k1.symm y) = y := e_k1.apply_symm_apply y
            rw [heq, add_neg_cancel]
            rfl
          · dsimp only
            have h1 := castP_d res (by omega : (Q₀ + 1) + k = Q₀ + (k + 1))
            have h1y := congrArg (fun φ => φ (e_k1.symm y)) h1
            simp only [LinearMap.comp_apply, LinearEquiv.coe_coe] at h1y
            rw [h1y]
            simp only [neg_neg]
            exact d_comp_d_apply res (Q₀ + k) _
      · by_cases hi3 : i = k + 1
        · -- Case `i = k + 1`: `dX (k + 1)` is injective and `dX (k + 2) = 0`
          subst i
          rw [hdX_gt (k + 2) le_rfl, LinearMap.range_zero]
          ext z
          simp only [LinearMap.mem_ker, Submodule.mem_bot]
          constructor
          · intro hz
            rw [hdX_top] at hz
            have h1 : dTop ((coneEquivTop res Q₀ k) z) = 0 := by
              apply (coneEquivLe res Q₀ k (k + 1) le_rfl).symm.injective
              simpa using hz
            have hfst : (coneEquivTop res Q₀ k) z = 0 := congrArg Prod.fst h1
            exact (coneEquivTop res Q₀ k).injective (by simpa using hfst)
          · intro hz; subst hz; simp
        · -- Case `i ≥ k + 2`: `coneTerm (i + 1) = PUnit`, both `dX i` and `dX (i + 1)` are `0`
          have hge : k + 2 ≤ i := by omega
          rw [hdX_gt i hge, hdX_gt (i + 1) (by omega), LinearMap.ker_zero, LinearMap.range_zero]
          ext z
          simp only [Submodule.mem_top, Submodule.mem_bot, true_iff]
          have : Subsingleton (coneTerm res Q₀ k (i + 1)) :=
            coneTerm_subsingleton res Q₀ k (i + 1) (by omega)
          exact Subsingleton.elim z 0
  refine ⟨k + 2, {
    P := coneTerm res Q₀ k
    ε := εX
    d := dX
    surj_ε := hsurj
    exact_zero := hexact0
    exact_succ := hexact_succ
  }, ?_⟩
  intro i hi
  exact coneTerm_subsingleton res Q₀ k i (by omega)

end PushoutAndResolution

section BuildQExtension

variable {R : Type u} [Ring R] {M : Type u} [AddCommGroup M] [Module R M]

/-- Case tag for the terms of the `(Q₀ + 1)`-extension on `Fin (Q₀ + 3)`. -/
inductive ExtIdx (Q₀ : ℕ) (i : Fin (Q₀ + 3)) : Type
  | zero (h : i.val = 0)
  | one (h : i.val = 1)
  | mid (h2 : 2 ≤ i.val) (hQ : i.val ≤ Q₀ + 1)
  | last (h : i.val = Q₀ + 2)

def classifyExt (Q₀ : ℕ) (i : Fin (Q₀ + 3)) : ExtIdx Q₀ i :=
  if h0 : i.val = 0 then .zero h0
  else if h1 : i.val = 1 then .one h1
  else if hQ : i.val ≤ Q₀ + 1 then .mid (by omega) hQ
  else .last (by omega)

def extTermAux (res : ProjResolution R M) (Q₀ : ℕ) (f0 : res.P (Q₀ + 1) →ₗ[R] res.P 0)
    (i : Fin (Q₀ + 3)) : ExtIdx Q₀ i → Type u
  | .zero _ => M
  | .one _ => PushoutMod res Q₀ f0
  | .mid _ _ => res.P (Q₀ + 1 - i.val)
  | .last _ => M

instance extTermAuxAdd (res : ProjResolution R M) (Q₀ : ℕ) (f0 : res.P (Q₀ + 1) →ₗ[R] res.P 0)
    (i : Fin (Q₀ + 3)) :
    ∀ c : ExtIdx Q₀ i, AddCommGroup (extTermAux res Q₀ f0 i c)
  | .zero _ => inferInstanceAs (AddCommGroup M)
  | .one _ => inferInstanceAs (AddCommGroup (PushoutMod res Q₀ f0))
  | .mid _ _ => inferInstanceAs (AddCommGroup (res.P (Q₀ + 1 - i.val)))
  | .last _ => inferInstanceAs (AddCommGroup M)

instance extTermAuxMod (res : ProjResolution R M) (Q₀ : ℕ) (f0 : res.P (Q₀ + 1) →ₗ[R] res.P 0)
    (i : Fin (Q₀ + 3)) :
    ∀ c : ExtIdx Q₀ i, Module R (extTermAux res Q₀ f0 i c)
  | .zero _ => inferInstanceAs (Module R M)
  | .one _ => inferInstanceAs (Module R (PushoutMod res Q₀ f0))
  | .mid _ _ => inferInstanceAs (Module R (res.P (Q₀ + 1 - i.val)))
  | .last _ => inferInstanceAs (Module R M)

/-- Terms of the `(Q₀ + 1)`-extension on `Fin (Q₀ + 3)`. -/
abbrev extTerm (res : ProjResolution R M) (Q₀ : ℕ)
    (f0 : res.P (Q₀ + 1) →ₗ[R] res.P 0) (i : Fin (Q₀ + 3)) : Type u :=
  extTermAux res Q₀ f0 i (classifyExt Q₀ i)

def extEquivCast (res : ProjResolution R M) (Q₀ : ℕ) (f0 : res.P (Q₀ + 1) →ₗ[R] res.P 0)
    (i : Fin (Q₀ + 3)) {c1 c2 : ExtIdx Q₀ i} (h : c1 = c2) :
    extTermAux res Q₀ f0 i c1 ≃ₗ[R] extTermAux res Q₀ f0 i c2 :=
  h ▸ LinearEquiv.refl R (extTermAux res Q₀ f0 i c1)

def extEquiv0 (res : ProjResolution R M) (Q₀ : ℕ) (f0 : res.P (Q₀ + 1) →ₗ[R] res.P 0)
    (i : Fin (Q₀ + 3)) (h : i.val = 0) : extTerm res Q₀ f0 i ≃ₗ[R] M :=
  extEquivCast res Q₀ f0 i (by simp [classifyExt, h] : classifyExt Q₀ i = .zero h)

def extEquiv1 (res : ProjResolution R M) (Q₀ : ℕ) (f0 : res.P (Q₀ + 1) →ₗ[R] res.P 0)
    (i : Fin (Q₀ + 3)) (h : i.val = 1) : extTerm res Q₀ f0 i ≃ₗ[R] PushoutMod res Q₀ f0 :=
  extEquivCast res Q₀ f0 i (by simp [classifyExt, h] : classifyExt Q₀ i = .one h)

def extEquivMid (res : ProjResolution R M) (Q₀ : ℕ) (f0 : res.P (Q₀ + 1) →ₗ[R] res.P 0)
    (i : Fin (Q₀ + 3)) (h2 : 2 ≤ i.val) (hQ : i.val ≤ Q₀ + 1) :
    extTerm res Q₀ f0 i ≃ₗ[R] res.P (Q₀ + 1 - i.val) :=
  extEquivCast res Q₀ f0 i (by
    have h0 : i.val ≠ 0 := by omega
    have h1 : i.val ≠ 1 := by omega
    simp [classifyExt, h0, h1, hQ] : classifyExt Q₀ i = .mid h2 hQ)

def extEquivLast (res : ProjResolution R M) (Q₀ : ℕ) (f0 : res.P (Q₀ + 1) →ₗ[R] res.P 0)
    (i : Fin (Q₀ + 3)) (h : i.val = Q₀ + 2) : extTerm res Q₀ f0 i ≃ₗ[R] M :=
  extEquivCast res Q₀ f0 i (by
    have h0 : i.val ≠ 0 := by omega
    have h1 : i.val ≠ 1 := by omega
    have hQ : ¬ (i.val ≤ Q₀ + 1) := by omega
    simp [classifyExt, h0, h1, hQ] : classifyExt Q₀ i = .last h)

lemma extEquivMid_symm_apply_eq (res : ProjResolution R M) (Q₀ : ℕ)
    (f0 : res.P (Q₀ + 1) →ₗ[R] res.P 0) (i : Fin (Q₀ + 1))
    (hi2 : 2 ≤ i.castSucc.succ.val) (hiQ : i.castSucc.succ.val ≤ Q₀ + 1)
    (hj2 : 2 ≤ i.succ.castSucc.val) (hjQ : i.succ.castSucc.val ≤ Q₀ + 1)
    (x : res.P (Q₀ + 1 - i.castSucc.succ.val)) :
    (extEquivMid res Q₀ f0 i.succ.castSucc hj2 hjQ)
      ((extEquivMid res Q₀ f0 i.castSucc.succ hi2 hiQ).symm x) = x :=
  (extEquivMid res Q₀ f0 i.castSucc.succ hi2 hiQ).apply_symm_apply x

/-- Construct the exact `(Q₀ + 1)`-extension `0 → M → X → P (Q₀ - 1) → ⋯ → P 0 → M → 0`
from a degree-`(Q₀ + 1)` chain map `f` that is bijective above degree `k`. -/
noncomputable def buildQExtension (res : ProjResolution R M) (Q₀ k : ℕ)
    (f : (i : ℕ) → res.P ((Q₀ + 1) + i) →ₗ[R] res.P i)
    (hcomm : ∀ i, (f i).comp (res.d ((Q₀ + 1) + i)) = (res.d i).comp (f (i + 1)))
    (hbij : ∀ i, k ≤ i → Function.Bijective (f i)) :
    QExtension R M (Q₀ + 1) := by
  let f0 := f 0
  let X := PushoutMod res Q₀ f0
  -- First map `ι : M →ₗ[R] X`, `m ↦ [(m, 0)]`
  let ι : M →ₗ[R] X :=
    (Submodule.mkQ (pushoutSub res Q₀ f0)).comp (LinearMap.inl R M (res.P Q₀))
  have hinj_ι : Function.Injective ι := by
    rw [← LinearMap.ker_eq_bot, Submodule.eq_bot_iff]
    intro m hm
    have hm' : (m, (0 : res.P Q₀)) ∈ pushoutSub res Q₀ f0 :=
      (Submodule.Quotient.mk_eq_zero _).mp hm
    obtain ⟨w, hw⟩ := hm'
    have hw1 : res.ε (f0 w) = m := congrArg Prod.fst hw
    have hw2 : -res.d Q₀ w = 0 := congrArg Prod.snd hw
    have hw_ker : w ∈ LinearMap.ker (res.d Q₀) := by
      simpa [LinearMap.mem_ker] using neg_eq_zero.mp hw2
    rw [res.exact_succ Q₀] at hw_ker
    obtain ⟨w', hw'⟩ := hw_ker
    have hfw : f0 (res.d (Q₀ + 1) w') = res.d 0 (f 1 w') :=
      congrArg (fun φ => φ w') (hcomm 0)
    rw [← hw1, ← hw', hfw]
    exact ε_comp_d0_apply res (f 1 w')
  -- Map out of `X`: if `Q₀ = 0` to `M` via `ε`; if `Q₀ ≥ 1` to `P (Q₀ - 1)` via `d (Q₀ - 1)`
  let outZero (h0 : Q₀ = 0) : X →ₗ[R] M :=
    Submodule.liftQ (pushoutSub res Q₀ f0)
      ((res.ε.comp (castP res h0).toLinearMap).comp (LinearMap.snd R M (res.P Q₀)))
      (by
        rintro _ ⟨w, rfl⟩
        simp only [LinearMap.mem_ker, LinearMap.comp_apply, LinearMap.snd_apply,
          LinearMap.prod_apply, Function.prod, LinearMap.neg_apply, map_neg, LinearEquiv.coe_coe]
        subst h0
        simp only [castP, LinearEquiv.refl_apply, neg_eq_zero]
        exact ε_comp_d0_apply res w)
  let outPos (hpos : 1 ≤ Q₀) : X →ₗ[R] res.P (Q₀ - 1) :=
    Submodule.liftQ (pushoutSub res Q₀ f0)
      (((res.d (Q₀ - 1)).comp (castP res (by omega : Q₀ = (Q₀ - 1) + 1)).toLinearMap).comp
        (LinearMap.snd R M (res.P Q₀)))
      (by
        rintro _ ⟨w, rfl⟩
        simp only [LinearMap.mem_ker, LinearMap.comp_apply, LinearMap.snd_apply,
          LinearMap.prod_apply, Function.prod, LinearMap.neg_apply, map_neg, LinearEquiv.coe_coe]
        have hd := castP_d res (by omega : Q₀ = (Q₀ - 1) + 1)
        have hdw := congrArg (fun φ => φ w) hd
        simp only [LinearMap.comp_apply, LinearEquiv.coe_coe] at hdw
        rw [hdw, neg_eq_zero]
        exact d_comp_d_apply res (Q₀ - 1) _)
  have hsurj_outZero : ∀ h0 : Q₀ = 0, Function.Surjective (outZero h0) := by
    intro h0 m
    obtain ⟨p0, hp0⟩ := res.surj_ε m
    refine ⟨Submodule.Quotient.mk (0, (castP res h0.symm) p0), ?_⟩
    change res.ε ((castP res h0) ((castP res h0.symm) p0)) = m
    rw [castP_trans_cancel, hp0]
  have hker_outZero : ∀ h0 : Q₀ = 0, LinearMap.ker (outZero h0) = LinearMap.range ι := by
    intro h0
    ext x
    obtain ⟨⟨m, p⟩, rfl⟩ := Submodule.Quotient.mk_surjective _ x
    simp only [LinearMap.mem_ker, LinearMap.mem_range]
    constructor
    · intro hp
      have hp_ker : (castP res h0) p ∈ LinearMap.ker res.ε := hp
      rw [res.exact_zero] at hp_ker
      obtain ⟨w0, hw0⟩ := hp_ker
      let w : res.P (Q₀ + 1) := (castP res (by omega : 1 = Q₀ + 1)) w0
      have hdw : res.d Q₀ w = p := by
        apply (castP res h0).injective
        have hd := castP_d res h0
        have hdw' := congrArg (fun φ => φ w) hd
        simp only [LinearMap.comp_apply, LinearEquiv.coe_coe] at hdw'
        rw [hdw']
        have hwc : (castP res (congrArg Nat.succ h0)) w = w0 :=
          castP_trans_cancel res _ _ w0
        rw [hwc, hw0]
      refine ⟨m + res.ε (f0 w), ?_⟩
      change Submodule.Quotient.mk (m + res.ε (f0 w), (0 : res.P Q₀)) =
        Submodule.Quotient.mk (m, p)
      rw [Submodule.Quotient.eq]
      refine ⟨w, ?_⟩
      apply Prod.ext
      · change res.ε (f0 w) = m + res.ε (f0 w) - m
        abel
      · change -res.d Q₀ w = 0 - p
        rw [hdw, zero_sub]
    · rintro ⟨m', hm'⟩
      rw [← hm']
      change res.ε ((castP res h0) 0) = 0
      simp
  have hker_outPos : ∀ hpos : 1 ≤ Q₀, LinearMap.ker (outPos hpos) = LinearMap.range ι := by
    intro hpos
    ext x
    obtain ⟨⟨m, p⟩, rfl⟩ := Submodule.Quotient.mk_surjective _ x
    simp only [LinearMap.mem_ker, LinearMap.mem_range]
    constructor
    · intro hp
      have hp_ker : (castP res (by omega : Q₀ = (Q₀ - 1) + 1)) p ∈ LinearMap.ker (res.d (Q₀ - 1)) :=
        hp
      rw [res.exact_succ (Q₀ - 1)] at hp_ker
      obtain ⟨w0, hw0⟩ := hp_ker
      let w : res.P (Q₀ + 1) := (castP res (by omega : (Q₀ - 1) + 2 = Q₀ + 1)) w0
      have hdw : res.d Q₀ w = p := by
        apply (castP res (by omega : Q₀ = (Q₀ - 1) + 1)).injective
        have hd := castP_d res (by omega : Q₀ = (Q₀ - 1) + 1)
        have hdw' := congrArg (fun φ => φ w) hd
        simp only [LinearMap.comp_apply, LinearEquiv.coe_coe] at hdw'
        rw [hdw']
        have hwc : (castP res (congrArg Nat.succ (by omega : Q₀ = (Q₀ - 1) + 1))) w = w0 :=
          castP_trans_cancel res _ _ w0
        rw [hwc, hw0]
      refine ⟨m + res.ε (f0 w), ?_⟩
      change Submodule.Quotient.mk (m + res.ε (f0 w), (0 : res.P Q₀)) =
        Submodule.Quotient.mk (m, p)
      rw [Submodule.Quotient.eq]
      refine ⟨w, ?_⟩
      apply Prod.ext
      · change res.ε (f0 w) = m + res.ε (f0 w) - m
        abel
      · change -res.d Q₀ w = 0 - p
        rw [hdw, zero_sub]
    · rintro ⟨m', hm'⟩
      rw [← hm']
      change res.d (Q₀ - 1) ((castP res (by omega : Q₀ = (Q₀ - 1) + 1)) 0) = 0
      simp
  have hrange_outPos : ∀ hpos : 1 ≤ Q₀,
      LinearMap.range (outPos hpos) = LinearMap.range (res.d (Q₀ - 1)) := by
    intro hpos
    ext y
    simp only [LinearMap.mem_range]
    constructor
    · rintro ⟨x, rfl⟩
      obtain ⟨⟨m, p⟩, rfl⟩ := Submodule.Quotient.mk_surjective _ x
      exact ⟨(castP res (by omega : Q₀ = (Q₀ - 1) + 1)) p, rfl⟩
    · rintro ⟨p', rfl⟩
      refine ⟨Submodule.Quotient.mk (0, (castP res (by omega : (Q₀ - 1) + 1 = Q₀)) p'), ?_⟩
      change res.d (Q₀ - 1)
        ((castP res (by omega : Q₀ = (Q₀ - 1) + 1))
          ((castP res (by omega : (Q₀ - 1) + 1 = Q₀)) p')) = res.d (Q₀ - 1) p'
      rw [castP_trans_cancel]
  -- Differentials `dExt : (i : Fin (Q₀ + 2)) → extTerm i.castSucc →ₗ[R] extTerm i.succ`
  let dExt : (i : Fin (Q₀ + 2)) →
      extTerm res Q₀ f0 i.castSucc →ₗ[R] extTerm res Q₀ f0 i.succ := fun i =>
    if h0 : i.val = 0 then
      ((extEquiv1 res Q₀ f0 i.succ (by simp [Fin.val_succ, h0])).symm.toLinearMap.comp ι).comp
        (extEquiv0 res Q₀ f0 i.castSucc (by simp [Fin.val_castSucc, h0])).toLinearMap
    else if h1 : i.val = 1 then
      if hQ0 : Q₀ = 0 then
        ((extEquivLast res Q₀ f0 i.succ (by simp [Fin.val_succ, h1, hQ0])).symm.toLinearMap.comp
          (outZero hQ0)).comp
          (extEquiv1 res Q₀ f0 i.castSucc (by simp [Fin.val_castSucc, h1])).toLinearMap
      else
        have hpos : 1 ≤ Q₀ := by omega
        (((extEquivMid res Q₀ f0 i.succ (by simp [Fin.val_succ, h1])
            (by simp [Fin.val_succ, h1]; omega)).symm.toLinearMap.comp
          (castP res (by simp [Fin.val_succ, h1] : Q₀ - 1 = Q₀ + 1 - i.succ.val)).toLinearMap).comp
          (outPos hpos)).comp
          (extEquiv1 res Q₀ f0 i.castSucc (by simp [Fin.val_castSucc, h1])).toLinearMap
    else if hQ : i.val = Q₀ + 1 then
      ((extEquivLast res Q₀ f0 i.succ (by simp [Fin.val_succ, hQ])).symm.toLinearMap.comp
        (res.ε.comp (castP res (by simp [Fin.val_castSucc, hQ] :
          Q₀ + 1 - i.castSucc.val = 0)).toLinearMap)).comp
        (extEquivMid res Q₀ f0 i.castSucc (by simp [Fin.val_castSucc]; omega)
          (by simp [Fin.val_castSucc, hQ])).toLinearMap
    else
      (((extEquivMid res Q₀ f0 i.succ (by simp [Fin.val_succ]; omega)
          (by simp [Fin.val_succ]; omega)).symm.toLinearMap.comp
        (res.d (Q₀ + 1 - i.succ.val))).comp
        (castP res (by simp [Fin.val_castSucc, Fin.val_succ]; omega :
          Q₀ + 1 - i.castSucc.val = (Q₀ + 1 - i.succ.val) + 1)).toLinearMap).comp
        (extEquivMid res Q₀ f0 i.castSucc (by simp [Fin.val_castSucc]; omega)
          (by simp [Fin.val_castSucc]; omega)).toLinearMap
  -- 1. Injectivity of `dExt 0`
  have hinj_first : Function.Injective (dExt ⟨0, Nat.zero_lt_succ (Q₀ + 1)⟩) := by
    have h0 : (⟨0, Nat.zero_lt_succ (Q₀ + 1)⟩ : Fin (Q₀ + 2)).val = 0 := rfl
    simp only [dExt, dif_pos h0]
    intro x y hxy
    simp only [LinearMap.comp_apply, LinearEquiv.coe_coe] at hxy
    exact (extEquiv0 res Q₀ f0 _ _).injective
      (hinj_ι ((extEquiv1 res Q₀ f0 _ _).symm.injective hxy))
  -- 2. Surjectivity of `dExt (Q₀ + 1)`
  have hsurj_last : Function.Surjective (dExt ⟨Q₀ + 1, Nat.lt_succ_self (Q₀ + 1)⟩) := by
    by_cases hQ0 : Q₀ = 0
    · have hne0 : (⟨Q₀ + 1, Nat.lt_succ_self (Q₀ + 1)⟩ : Fin (Q₀ + 2)).val ≠ 0 := by simp
      have h1 : (⟨Q₀ + 1, Nat.lt_succ_self (Q₀ + 1)⟩ : Fin (Q₀ + 2)).val = 1 := by simp [hQ0]
      simp only [dExt, dif_neg hne0, dif_pos h1, dif_pos hQ0]
      exact ((extEquivLast res Q₀ f0 _ _).symm.surjective.comp (hsurj_outZero hQ0)).comp
        (extEquiv1 res Q₀ f0 _ _).surjective
    · have hne0 : (⟨Q₀ + 1, Nat.lt_succ_self (Q₀ + 1)⟩ : Fin (Q₀ + 2)).val ≠ 0 := by simp
      have hne1 : (⟨Q₀ + 1, Nat.lt_succ_self (Q₀ + 1)⟩ : Fin (Q₀ + 2)).val ≠ 1 := by dsimp; omega
      simp only [dExt, dif_neg hne0, dif_neg hne1, ↓reduceDIte]
      exact ((extEquivLast res Q₀ f0 _ _).symm.surjective.comp
        (res.surj_ε.comp (castP res _).surjective)).comp
        (extEquivMid res Q₀ f0 _ _ _).surjective
  -- 3. Exactness at every middle term `i : Fin (Q₀ + 1)`
  have hexact_mid : ∀ i : Fin (Q₀ + 1),
      LinearMap.ker (dExt i.succ) = LinearMap.range (dExt i.castSucc) := by
    intro i
    have hcs_val : i.castSucc.val = i.val := rfl
    have hsc_val : i.succ.val = i.val + 1 := rfl
    have hcsc_val : i.castSucc.castSucc.val = i.val := rfl
    have hcss_val : i.castSucc.succ.val = i.val + 1 := rfl
    have hscc_val : i.succ.castSucc.val = i.val + 1 := rfl
    have hscs_val : i.succ.succ.val = i.val + 2 := rfl
    have heq_idx : i.castSucc.succ = i.succ.castSucc := Fin.ext (by omega)
    by_cases hi0 : i.val = 0
    · -- `i.castSucc` has val 0 (`ι`), `i.succ` has val 1 (`outZero` or `outPos`)
      have hcs0 : i.castSucc.val = 0 := by omega
      have hsc_ne0 : i.succ.val ≠ 0 := by omega
      have hsc1 : i.succ.val = 1 := by omega
      by_cases hQ0 : Q₀ = 0
      · simp only [dExt, dif_pos hcs0, dif_neg hsc_ne0, dif_pos hsc1, dif_pos hQ0]
        ext z
        simp only [LinearMap.mem_ker, LinearMap.mem_range, LinearMap.comp_apply,
          LinearEquiv.coe_coe, map_eq_zero_iff _ (extEquivLast res Q₀ f0 _ _).symm.injective]
        have hmem : (extEquiv1 res Q₀ f0 i.succ.castSucc (by omega)) z ∈
            LinearMap.ker (outZero hQ0) ↔
            (extEquiv1 res Q₀ f0 i.succ.castSucc (by omega)) z ∈ LinearMap.range ι := by
          rw [hker_outZero hQ0]
        constructor
        · intro hz
          have ⟨m, hm⟩ := hmem.mp hz
          refine ⟨(extEquiv0 res Q₀ f0 i.castSucc.castSucc (by omega)).symm m, ?_⟩
          simp only [LinearEquiv.apply_symm_apply]
          apply (extEquiv1 res Q₀ f0 i.castSucc.succ (by omega)).injective
          simp only [LinearEquiv.apply_symm_apply]
          simpa [heq_idx] using hm
        · rintro ⟨u, rfl⟩
          apply hmem.mpr
          refine ⟨(extEquiv0 res Q₀ f0 i.castSucc.castSucc (by omega)) u, ?_⟩
          have happly :
              (extEquiv1 res Q₀ f0 i.succ.castSucc (by omega))
                ((extEquiv1 res Q₀ f0 i.castSucc.succ (by omega)).symm
                  (ι ((extEquiv0 res Q₀ f0 i.castSucc.castSucc (by omega)) u))) =
              ι ((extEquiv0 res Q₀ f0 i.castSucc.castSucc (by omega)) u) := by
            cases heq_idx
            simp
          exact happly.symm
      · have hpos : 1 ≤ Q₀ := by omega
        simp only [dExt, dif_pos hcs0, dif_neg hsc_ne0, dif_pos hsc1, dif_neg hQ0]
        ext z
        simp only [LinearMap.mem_ker, LinearMap.mem_range, LinearMap.comp_apply,
          LinearEquiv.coe_coe, map_eq_zero_iff _ (extEquivMid res Q₀ f0 _ _ _).symm.injective,
          map_eq_zero_iff _ (castP res _).injective]
        have hmem : (extEquiv1 res Q₀ f0 i.succ.castSucc (by omega)) z ∈
            LinearMap.ker (outPos hpos) ↔
            (extEquiv1 res Q₀ f0 i.succ.castSucc (by omega)) z ∈ LinearMap.range ι := by
          rw [hker_outPos hpos]
        constructor
        · intro hz
          have ⟨m, hm⟩ := hmem.mp hz
          refine ⟨(extEquiv0 res Q₀ f0 i.castSucc.castSucc (by omega)).symm m, ?_⟩
          simp only [LinearEquiv.apply_symm_apply]
          apply (extEquiv1 res Q₀ f0 i.castSucc.succ (by omega)).injective
          simp only [LinearEquiv.apply_symm_apply]
          simpa [heq_idx] using hm
        · rintro ⟨u, rfl⟩
          apply hmem.mpr
          refine ⟨(extEquiv0 res Q₀ f0 i.castSucc.castSucc (by omega)) u, ?_⟩
          have happly :
              (extEquiv1 res Q₀ f0 i.succ.castSucc (by omega))
                ((extEquiv1 res Q₀ f0 i.castSucc.succ (by omega)).symm
                  (ι ((extEquiv0 res Q₀ f0 i.castSucc.castSucc (by omega)) u))) =
              ι ((extEquiv0 res Q₀ f0 i.castSucc.castSucc (by omega)) u) := by
            cases heq_idx
            simp
          exact happly.symm
    · by_cases hi1 : i.val = 1
      · -- `i.castSucc` has val 1 (`outPos`, since `1 = i.val < Q₀ + 1`), `i.succ` has val 2
        have hpos : 1 ≤ Q₀ := by omega
        have hQ0 : Q₀ ≠ 0 := by omega
        have hcs_ne0 : i.castSucc.val ≠ 0 := by omega
        have hcs1 : i.castSucc.val = 1 := by omega
        have hsc_ne0 : i.succ.val ≠ 0 := by omega
        have hsc_ne1 : i.succ.val ≠ 1 := by omega
        by_cases hQ1 : Q₀ = 1
        · -- `i.succ.val = 2 = Q₀ + 1`: `dExt i.succ` is `res.ε`
          have hscQ : i.succ.val = Q₀ + 1 := by omega
          simp only [dExt, dif_neg hcs_ne0, dif_pos hcs1, dif_neg hQ0,
            dif_neg hsc_ne0, dif_neg hsc_ne1, dif_pos hscQ]
          ext z
          simp only [LinearMap.mem_ker, LinearMap.mem_range, LinearMap.comp_apply,
            LinearEquiv.coe_coe, map_eq_zero_iff _ (extEquivLast res Q₀ f0 _ _).symm.injective]
          let eMid := extEquivMid res Q₀ f0 i.succ.castSucc (by omega) (by omega)
          let c0 := castP res (by omega : Q₀ + 1 - i.succ.castSucc.val = 0)
          let c1 := castP res (by omega : Q₀ - 1 = Q₀ + 1 - i.castSucc.succ.val)
          constructor
          · intro hz
            have hker : c0 (eMid z) ∈ LinearMap.ker res.ε := hz
            rw [res.exact_zero] at hker
            have hrng : (castP res (by omega : 0 = Q₀ - 1)) (c0 (eMid z)) ∈
                LinearMap.range (outPos hpos) := by
              rw [hrange_outPos hpos]
              obtain ⟨p1, hp1⟩ := hker
              refine ⟨(castP res (by omega : 1 = (Q₀ - 1) + 1)) p1, ?_⟩
              have hd := castP_d res (by omega : 0 = Q₀ - 1)
              have hdp := congrArg (fun φ => φ p1) hd
              simp only [LinearMap.comp_apply, LinearEquiv.coe_coe] at hdp
              rw [← hdp, hp1]
            obtain ⟨x, hx⟩ := hrng
            refine ⟨(extEquiv1 res Q₀ f0 i.castSucc.castSucc (by omega)).symm x, ?_⟩
            simp only [LinearEquiv.apply_symm_apply]
            apply eMid.injective
            dsimp only [eMid]
            rw [extEquivMid_symm_apply_eq res Q₀ f0 i]
            apply c0.injective
            apply (castP res (by omega : 0 = Q₀ - 1)).injective
            rw [hx]
            dsimp only [c0, c1]
            rw [castP_comp, castP_comp]
            rfl
          · rintro ⟨u, rfl⟩
            have hmem : outPos hpos
                ((extEquiv1 res Q₀ f0 i.castSucc.castSucc (by omega)) u) ∈
                LinearMap.range (res.d (Q₀ - 1)) := by
              rw [← hrange_outPos hpos]
              exact ⟨_, rfl⟩
            obtain ⟨p1, hp1⟩ := hmem
            have hstep :
                c0 (eMid ((extEquivMid res Q₀ f0 i.castSucc.succ (by omega)
                  (by omega)).symm
                  (c1 (outPos hpos
                    ((extEquiv1 res Q₀ f0 i.castSucc.castSucc (by omega)) u))))) =
                (castP res (by omega : Q₀ - 1 = 0)) (res.d (Q₀ - 1) p1) := by
              dsimp only [eMid, c0, c1]
              rw [extEquivMid_symm_apply_eq res Q₀ f0 i, hp1, castP_comp]
            rw [hstep]
            have hd := castP_d res (by omega : Q₀ - 1 = 0)
            have hdp := congrArg (fun φ => φ p1) hd
            simp only [LinearMap.comp_apply, LinearEquiv.coe_coe] at hdp
            rw [hdp]
            exact ε_comp_d0_apply res _
        · -- `2 ≤ Q₀`: `i.succ.val = 2 < Q₀ + 1`, so `dExt i.succ` is `res.d (Q₀ - 2)`
          have hsc_neQ : i.succ.val ≠ Q₀ + 1 := by omega
          simp only [dExt, dif_neg hcs_ne0, dif_pos hcs1, dif_neg hQ0,
            dif_neg hsc_ne0, dif_neg hsc_ne1, dif_neg hsc_neQ]
          ext z
          simp only [LinearMap.mem_ker, LinearMap.mem_range, LinearMap.comp_apply,
            LinearEquiv.coe_coe, map_eq_zero_iff _ (extEquivMid res Q₀ f0 _ _ _).symm.injective]
          let eMid := extEquivMid res Q₀ f0 i.succ.castSucc (by omega) (by omega)
          let c0 := castP res (by omega :
            Q₀ + 1 - i.succ.castSucc.val = (Q₀ + 1 - i.succ.succ.val) + 1)
          let c1 := castP res (by omega : Q₀ - 1 = Q₀ + 1 - i.castSucc.succ.val)
          constructor
          · intro hz
            have hker : c0 (eMid z) ∈ LinearMap.ker (res.d (Q₀ + 1 - i.succ.succ.val)) := hz
            rw [res.exact_succ] at hker
            obtain ⟨p1, hp1⟩ := hker
            have hrng : (castP res (by omega :
                (Q₀ + 1 - i.succ.succ.val) + 1 = Q₀ - 1)) (c0 (eMid z)) ∈
                LinearMap.range (outPos hpos) := by
              rw [hrange_outPos hpos]
              refine ⟨(castP res (by omega :
                (Q₀ + 1 - i.succ.succ.val) + 2 = (Q₀ - 1) + 1)) p1, ?_⟩
              have hd := castP_d res (by omega :
                (Q₀ + 1 - i.succ.succ.val) + 1 = Q₀ - 1)
              have hdp := congrArg (fun φ => φ p1) hd
              simp only [LinearMap.comp_apply, LinearEquiv.coe_coe] at hdp
              rw [← hdp, hp1]
            obtain ⟨x, hx⟩ := hrng
            refine ⟨(extEquiv1 res Q₀ f0 i.castSucc.castSucc (by omega)).symm x, ?_⟩
            simp only [LinearEquiv.apply_symm_apply]
            apply eMid.injective
            dsimp only [eMid]
            rw [extEquivMid_symm_apply_eq res Q₀ f0 i]
            apply c0.injective
            apply (castP res (by omega :
              (Q₀ + 1 - i.succ.succ.val) + 1 = Q₀ - 1)).injective
            rw [hx]
            dsimp only [c0, c1]
            rw [castP_comp, castP_comp]
            rfl
          · rintro ⟨u, rfl⟩
            have hmem : outPos hpos
                ((extEquiv1 res Q₀ f0 i.castSucc.castSucc (by omega)) u) ∈
                LinearMap.range (res.d (Q₀ - 1)) := by
              rw [← hrange_outPos hpos]
              exact ⟨_, rfl⟩
            obtain ⟨p1, hp1⟩ := hmem
            have hstep :
                c0 (eMid ((extEquivMid res Q₀ f0 i.castSucc.succ (by omega)
                  (by omega)).symm
                  (c1 (outPos hpos
                    ((extEquiv1 res Q₀ f0 i.castSucc.castSucc (by omega)) u))))) =
                (castP res (by omega :
                  Q₀ - 1 = (Q₀ + 1 - i.succ.succ.val) + 1)) (res.d (Q₀ - 1) p1) := by
              dsimp only [eMid, c0, c1]
              rw [extEquivMid_symm_apply_eq res Q₀ f0 i, hp1, castP_comp]
            rw [hstep]
            have hd := castP_d res (by omega :
              Q₀ - 1 = (Q₀ + 1 - i.succ.succ.val) + 1)
            have hdp := congrArg (fun φ => φ p1) hd
            simp only [LinearMap.comp_apply, LinearEquiv.coe_coe] at hdp
            rw [hdp]
            exact d_comp_d_apply res (Q₀ + 1 - i.succ.succ.val) _
      · -- `2 ≤ i.val`
        have hi2 : 2 ≤ i.val := by omega
        have hcs_ne0 : i.castSucc.val ≠ 0 := by omega
        have hcs_ne1 : i.castSucc.val ≠ 1 := by omega
        have hcs_neQ : i.castSucc.val ≠ Q₀ + 1 := by omega
        have hsc_ne0 : i.succ.val ≠ 0 := by omega
        have hsc_ne1 : i.succ.val ≠ 1 := by omega
        by_cases hiQ : i.val = Q₀
        · -- `i.succ.val = Q₀ + 1`: `dExt i.castSucc` is `res.d 0`, `dExt i.succ` is `res.ε`
          have hscQ : i.succ.val = Q₀ + 1 := by omega
          simp only [dExt, dif_neg hcs_ne0, dif_neg hcs_ne1, dif_neg hcs_neQ,
            dif_neg hsc_ne0, dif_neg hsc_ne1, dif_pos hscQ]
          ext z
          simp only [LinearMap.mem_ker, LinearMap.mem_range, LinearMap.comp_apply,
            LinearEquiv.coe_coe, map_eq_zero_iff _ (extEquivLast res Q₀ f0 _ _).symm.injective]
          let eMid := extEquivMid res Q₀ f0 i.succ.castSucc (by omega) (by omega)
          let c0 := castP res (by omega : Q₀ + 1 - i.succ.castSucc.val = 0)
          constructor
          · intro hz
            have hker : c0 (eMid z) ∈ LinearMap.ker res.ε := hz
            rw [res.exact_zero] at hker
            obtain ⟨p1, hp1⟩ := hker
            let ePrev := extEquivMid res Q₀ f0 i.castSucc.castSucc (by omega) (by omega)
            let cPrev := castP res (by omega :
              Q₀ + 1 - i.castSucc.castSucc.val = (Q₀ + 1 - i.castSucc.succ.val) + 1)
            refine ⟨ePrev.symm (cPrev.symm ((castP res (by omega :
              1 = (Q₀ + 1 - i.castSucc.succ.val) + 1)) p1)), ?_⟩
            simp only [ePrev, cPrev, LinearEquiv.apply_symm_apply]
            apply eMid.injective
            dsimp only [eMid]
            rw [extEquivMid_symm_apply_eq res Q₀ f0 i]
            apply c0.injective
            dsimp only [c0]
            have hzero : Q₀ + 1 - i.castSucc.succ.val = 0 := by omega
            have hd := castP_d res hzero
            have hdp := congrArg (fun φ => φ ((castP res (by omega :
              1 = (Q₀ + 1 - i.castSucc.succ.val) + 1)) p1)) hd
            simp only [LinearMap.comp_apply, LinearEquiv.coe_coe] at hdp
            rw [hdp, castP_trans_cancel, hp1]
          · rintro ⟨u, rfl⟩
            rw [extEquivMid_symm_apply_eq res Q₀ f0 i]
            have hzero : Q₀ + 1 - i.castSucc.succ.val = 0 := by omega
            have hd := castP_d res hzero
            have hdp : ∀ x, (castP res hzero) (res.d (Q₀ + 1 - i.castSucc.succ.val) x) =
                res.d 0 ((castP res (congrArg Nat.succ hzero)) x) := fun x =>
              congrArg (fun φ => φ x) hd
            rw [hdp]
            exact ε_comp_d0_apply res _
        · -- `2 ≤ i.val < Q₀`: both `dExt i.castSucc` and `dExt i.succ` are `res.d`
          have hsc_neQ : i.succ.val ≠ Q₀ + 1 := by omega
          simp only [dExt, dif_neg hcs_ne0, dif_neg hcs_ne1, dif_neg hcs_neQ,
            dif_neg hsc_ne0, dif_neg hsc_ne1, dif_neg hsc_neQ]
          ext z
          simp only [LinearMap.mem_ker, LinearMap.mem_range, LinearMap.comp_apply,
            LinearEquiv.coe_coe, map_eq_zero_iff _ (extEquivMid res Q₀ f0 _ _ _).symm.injective]
          let eMid := extEquivMid res Q₀ f0 i.succ.castSucc (by omega) (by omega)
          let c0 := castP res (by omega :
            Q₀ + 1 - i.succ.castSucc.val = (Q₀ + 1 - i.succ.succ.val) + 1)
          constructor
          · intro hz
            have hker : c0 (eMid z) ∈ LinearMap.ker (res.d (Q₀ + 1 - i.succ.succ.val)) := hz
            rw [res.exact_succ] at hker
            obtain ⟨p1, hp1⟩ := hker
            let ePrev := extEquivMid res Q₀ f0 i.castSucc.castSucc (by omega) (by omega)
            let cPrev := castP res (by omega :
              Q₀ + 1 - i.castSucc.castSucc.val = (Q₀ + 1 - i.castSucc.succ.val) + 1)
            refine ⟨ePrev.symm (cPrev.symm ((castP res (by omega :
              (Q₀ + 1 - i.succ.succ.val) + 2 = (Q₀ + 1 - i.castSucc.succ.val) + 1)) p1)), ?_⟩
            simp only [ePrev, cPrev, LinearEquiv.apply_symm_apply]
            apply eMid.injective
            dsimp only [eMid]
            rw [extEquivMid_symm_apply_eq res Q₀ f0 i]
            apply c0.injective
            dsimp only [c0]
            have hstep : Q₀ + 1 - i.castSucc.succ.val = (Q₀ + 1 - i.succ.succ.val) + 1 := by omega
            have hd := castP_d res hstep
            have hdp := congrArg (fun φ => φ ((castP res (by omega :
              (Q₀ + 1 - i.succ.succ.val) + 2 = (Q₀ + 1 - i.castSucc.succ.val) + 1)) p1)) hd
            simp only [LinearMap.comp_apply, LinearEquiv.coe_coe] at hdp
            rw [hdp, castP_trans_cancel, hp1]
          · rintro ⟨u, rfl⟩
            rw [extEquivMid_symm_apply_eq res Q₀ f0 i]
            have hstep : Q₀ + 1 - i.castSucc.succ.val = (Q₀ + 1 - i.succ.succ.val) + 1 := by omega
            have hd := castP_d res hstep
            have hdp : ∀ x, (castP res hstep) (res.d (Q₀ + 1 - i.castSucc.succ.val) x) =
                res.d ((Q₀ + 1 - i.succ.succ.val) + 1) ((castP res (congrArg Nat.succ hstep)) x) :=
              fun x => congrArg (fun φ => φ x) hd
            rw [hdp]
            exact d_comp_d_apply res (Q₀ + 1 - i.succ.succ.val) _
  exact {
    E := extTerm res Q₀ f0
    leftEquiv := extEquiv0 res Q₀ f0 ⟨0, Nat.zero_lt_succ _⟩ rfl
    rightEquiv := extEquivLast res Q₀ f0 ⟨Q₀ + 2, Nat.lt_succ_self _⟩ rfl
    projMid := fun i h2 hQ => by
      have hc : classifyExt Q₀ i = .mid h2 hQ := by
        have h0 : i.val ≠ 0 := by omega
        have h1 : i.val ≠ 1 := by omega
        simp [classifyExt, h0, h1, hQ]
      change Module.Projective R (extTermAux res Q₀ f0 i (classifyExt Q₀ i))
      rw [hc]
      exact inferInstanceAs (Module.Projective R (res.P (Q₀ + 1 - i.val)))
    finProjDim := hasFiniteProjDim_of_equiv
      (extEquiv1 res Q₀ f0 ⟨1, Nat.succ_lt_succ (Nat.zero_lt_succ (Q₀ + 1))⟩ rfl)
      (pushout_hasFiniteProjDim res Q₀ k f hcomm hbij)
    d := dExt
    inj_first := hinj_first
    surj_last := hsurj_last
    exact_mid := hexact_mid
  }

end BuildQExtension

end OMA.P_mo_295004

theorem OMA.solution : type_of% @OMA.S_mo_295004.main := by
  intro G _ q k s hq res hper hvan m hm hsQ
  have hperQ := OMA.P_mo_295004.isPeriodicResolution_mul res hper m hm
  obtain ⟨f, hcomm, hbij⟩ := OMA.P_mo_295004.extend_chain_map res (m * q) k s hsQ hperQ hvan
  have hQpos : 1 ≤ m * q := Nat.mul_pos (by omega) (by omega)
  refine ⟨?_, f, hcomm, hbij⟩
  obtain ⟨Q₀, hQ₀⟩ : ∃ Q₀, m * q = Q₀ + 1 := ⟨m * q - 1, by omega⟩
  have hbuild : ∀ (Q₀ : ℕ) (hQ : m * q = Q₀ + 1),
      Nonempty (OMA.S_mo_295004.QExtension (MonoidAlgebra ℤ G) (OMA.S_mo_295004.TrivialZ G) (m * q)) := by
    intro Q₀ hQ
    rw [hQ]
    let f' : (i : ℕ) → res.P ((Q₀ + 1) + i) →ₗ[MonoidAlgebra ℤ G] res.P i :=
      fun i => (f i).comp (OMA.P_mo_295004.castP res (by rw [hQ] : (Q₀ + 1) + i = m * q + i)).toLinearMap
    have hcomm' : ∀ i, (f' i).comp (res.d ((Q₀ + 1) + i)) = (res.d i).comp (f' (i + 1)) := by
      intro i
      dsimp only [f']
      rw [LinearMap.comp_assoc, OMA.P_mo_295004.castP_d res (by rw [hQ]), ← LinearMap.comp_assoc,
        hcomm i, LinearMap.comp_assoc]
    have hbij' : ∀ i, k ≤ i → Function.Bijective (f' i) := by
      intro i hi
      exact (hbij i hi).comp (OMA.P_mo_295004.castP res _).bijective
    exact ⟨OMA.P_mo_295004.buildQExtension res Q₀ k f' hcomm' hbij'⟩
  exact hbuild Q₀ hQ₀
