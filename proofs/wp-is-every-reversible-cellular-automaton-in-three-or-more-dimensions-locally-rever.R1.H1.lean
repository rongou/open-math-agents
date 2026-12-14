import OMAReductions.R_wp_is_every_reversible_cellular_automaton_in_three_or_more_dimensions_locally_rever_R1
import Mathlib

/-!
Proof of H1 (Kari's 1996 1D local reversibility theorem lifted to single-axis-supported
reversible cellular automata in dimension d ≥ 3).
Credit: @bigdegenenergy
-/

namespace Kari1DProof

open OMA.S_wp_is_every_reversible_cellular_automaton_in_three_or_more_dimensions_locally_rever
  (Position Configuration Cell site IsCellularAutomaton IsBlockPermutation IsPartialShift)

abbrev Config1D (q : ℕ) := ℤ → Fin q

def IsCA1D {q : ℕ} (f : Config1D q → Config1D q) : Prop :=
  ∃ (N : Finset ℤ) (upd : (↥N → Fin q) → Fin q),
    ∀ x z, f x z = upd (fun k => x (z + k.val))

def IsBlockPerm1D {q : ℕ} (f : Config1D q → Config1D q) : Prop :=
  ∃ (w : ℕ) (perm : (Fin w → Fin q) ≃ (Fin w → Fin q)),
    0 < w ∧ ∀ x (b : ℤ) (r : Fin w),
      f x (b * (w : ℤ) + r.val) = perm (fun r' => x (b * (w : ℤ) + r'.val)) r

def IsPartialShift1D {q : ℕ} (f : Config1D q → Config1D q) : Prop :=
  ∃ (m : ℕ) (size : Fin m → ℕ) (e : Fin q ≃ (∀ j, Fin (size j))) (sh : Fin m → ℤ),
    ∀ x z j, e (f x z) j = e (x (z + sh j)) j

def shift1D {q : ℕ} (k : ℤ) (x : Config1D q) : Config1D q :=
  fun z => x (z + k)

lemma isPartialShift1D_shift1D {q : ℕ} (k : ℤ) : IsPartialShift1D (@shift1D q k) := by
  refine ⟨1, fun _ => q,
    { toFun := fun x _ => x
      invFun := fun f => f 0
      left_inv := fun _ => rfl
      right_inv := fun f => funext fun j => congrArg f (Subsingleton.elim 0 j) },
    fun _ => k, fun _ _ _ => rfl⟩

lemma foldr_comp_append {α : Type*} (l₁ l₂ : List (α → α)) :
    (l₁ ++ l₂).foldr Function.comp id =
      l₁.foldr Function.comp id ∘ l₂.foldr Function.comp id := by
  induction l₁ with
  | nil => rfl
  | cons f fs ih =>
    simp only [List.cons_append, List.foldr_cons, ih]
    rfl

/-! ### Part 1: Lifting 1D operations to ℤ^d along axis a -/

def lift1D {d q : ℕ} (a : Fin d) (g : Config1D q → Config1D q) :
    Configuration d q → Configuration d q :=
  fun c i => g (fun z => c (Function.update i a z)) (i a)

lemma lift1D_id {d q : ℕ} (a : Fin d) :
    lift1D a (id : Config1D q → Config1D q) = id := by
  funext c i
  simp [lift1D]

lemma lift1D_comp {d q : ℕ} (a : Fin d) (g₁ g₂ : Config1D q → Config1D q) :
    lift1D a (g₁ ∘ g₂) = lift1D a g₁ ∘ lift1D a g₂ := by
  funext c i
  simp only [lift1D, Function.comp_apply]
  congr 1
  funext z
  simp only [Function.update_self]
  congr 1
  funext z'
  simp [Function.update_idem]

lemma lift1D_foldr {d q : ℕ} (a : Fin d) (ops : List (Config1D q → Config1D q)) :
    (ops.map (lift1D a)).foldr Function.comp id =
      lift1D a (ops.foldr Function.comp id) := by
  induction ops with
  | nil => simp [lift1D_id]
  | cons g gs ih => simp [ih, lift1D_comp]

lemma lift1D_isPartialShift {d q : ℕ} (a : Fin d) {g : Config1D q → Config1D q}
    (hg : IsPartialShift1D g) : IsPartialShift (lift1D a g) := by
  rcases hg with ⟨m, size, e, sh, hsh⟩
  refine ⟨m, size, e, fun k j => if j = a then sh k else 0, ?_⟩
  intro c i k
  simp only [lift1D, hsh]
  have hpos : Function.update i a (i a + sh k) = i + fun j => if j = a then sh k else 0 := by
    funext j
    by_cases hj : j = a
    · subst hj
      simp
    · simp [hj]
  rw [hpos]

lemma lift1D_isBlockPerm {d q : ℕ} (a : Fin d) {g : Config1D q → Config1D q}
    (hg : IsBlockPerm1D g) : IsBlockPermutation (lift1D a g) := by
  rcases hg with ⟨w, perm, hw, hperm⟩
  let width : Fin d → ℕ := fun j => if j = a then w else 1
  have hwidth : ∀ j, 0 < width j := by
    intro j
    by_cases hj : j = a <;> simp [width, hj, hw]
  let cellEquiv : Cell width ≃ Fin w :=
    { toFun := fun cell => Fin.cast (by simp [width]) (cell a)
      invFun := fun r j =>
        if hj : j = a then Fin.cast (by simp [width, hj]) r
        else ⟨0, by simp [width, hj]⟩
      left_inv := by
        intro cell
        funext j
        by_cases hj : j = a
        · subst hj
          ext
          simp
        · simp only [dif_neg hj]
          have h1 : width j = 1 := by simp [width, hj]
          ext
          have hlt : (cell j).val < 1 := h1 ▸ (cell j).isLt
          omega
      right_inv := by
        intro r
        ext
        simp }
  let permD : (Cell width → Fin q) ≃ (Cell width → Fin q) :=
    (Equiv.arrowCongr cellEquiv (Equiv.refl (Fin q))).trans
      (perm.trans (Equiv.arrowCongr cellEquiv.symm (Equiv.refl (Fin q))))
  refine ⟨width, fun _ => 0, permD, hwidth, ?_⟩
  intro c block cell
  have hsite_a : site width (fun _ => 0) block cell a =
      block a * (w : ℤ) + (cellEquiv cell).val := by
    simp [site, width, cellEquiv]
  have hsite_upd : ∀ (r' : Fin w),
      Function.update (site width (fun _ => 0) block cell) a (block a * (w : ℤ) + r'.val) =
      site width (fun _ => 0) block (cellEquiv.symm r') := by
    intro r'
    funext j
    by_cases hj : j = a
    · subst hj
      simp [site, width, cellEquiv]
    · simp only [Function.update_of_ne hj, site, width, if_neg hj, Nat.cast_one, mul_one,
        zero_add, cellEquiv]
      have h1 : (cell j).val = 0 := by
        have hlt : (cell j).val < width j := (cell j).isLt
        have hwj : width j = 1 := by simp [width, hj]
        omega
      simp [h1, hj]
  simp only [lift1D, hsite_a, hperm]
  simp only [permD, Equiv.trans_apply, Equiv.arrowCongr_apply, Function.comp_apply,
    Equiv.refl_apply, Equiv.symm_symm]
  have harg : (fun r' : Fin w =>
      c (Function.update (site width (fun _ => 0) block cell) a (block a * (w : ℤ) + r'.val))) =
      (fun r' : Fin w => c (site width (fun _ => 0) block (cellEquiv.symm r'))) := by
    funext r'
    rw [hsite_upd r']
  rw [harg]
  rfl

lemma extract1D {d q : ℕ} {F : Configuration d q → Configuration d q}
    (hbij : Function.Bijective F)
    (a : Fin d) (N : Finset (Position d)) (update : (↥N → Fin q) → Fin q)
    (hN : ∀ v ∈ N, ∀ j, j ≠ a → v j = 0)
    (hF : ∀ c i, F c i = update (fun k => c (i + k.val))) :
    ∃ f : Config1D q → Config1D q,
      F = lift1D a f ∧ IsCA1D f ∧ Function.Bijective f := by
  let N1 : Finset ℤ := N.image (fun v => v a)
  let upd1 : (↥N1 → Fin q) → Fin q :=
    fun g => update (fun k => g ⟨k.val a, Finset.mem_image_of_mem _ k.property⟩)
  let f : Config1D q → Config1D q := fun x z => upd1 (fun k => x (z + k.val))
  have hFlift : F = lift1D a f := by
    funext c i
    simp only [hF, lift1D, f, upd1]
    congr 1
    funext k
    congr 1
    funext j
    by_cases hj : j = a
    · subst hj
      simp
    · simp [hj, hN k.val k.property j hj]
  have hfbij : Function.Bijective f := by
    constructor
    · intro x₁ x₂ hx
      let c₁ : Configuration d q := fun i => x₁ (i a)
      let c₂ : Configuration d q := fun i => x₂ (i a)
      have hFc : F c₁ = F c₂ := by
        funext i
        rw [hFlift]
        simp only [lift1D, c₁, c₂, Function.update_self]
        exact congrFun hx (i a)
      have hc : c₁ = c₂ := hbij.1 hFc
      funext z
      exact congrFun hc (fun _ => z)
    · intro y
      let c' : Configuration d q := fun i => y (i a)
      obtain ⟨c, hc⟩ := hbij.2 c'
      refine ⟨fun z => c (fun j => if j = a then z else 0), ?_⟩
      funext z
      let i₀ : Position d := fun j => if j = a then z else 0
      have hi₀a : i₀ a = z := by simp [i₀]
      have hi₀upd : ∀ z', Function.update i₀ a z' = fun j => if j = a then z' else 0 := by
        intro z'
        funext j
        by_cases hj : j = a <;> simp [i₀, hj]
      have h1 : F c i₀ = y z := by
        rw [hc]
        simp [c', hi₀a]
      rw [hFlift] at h1
      simpa [lift1D, hi₀a, hi₀upd] using h1
  exact ⟨f, hFlift, ⟨N1, upd1, fun _ _ => rfl⟩, hfbij⟩

/-! ### Part 2: Compactness (Richardson's theorem in 1D) -/

lemma continuous_of_isCA1D {q : ℕ} {f : Config1D q → Config1D q} (hf : IsCA1D f) :
    Continuous f := by
  rcases hf with ⟨N, upd, hupd⟩
  rw [continuous_pi_iff]
  intro z
  have hfun : (fun x : Config1D q => f x z) =
      upd ∘ (fun (x : Config1D q) (k : ↥N) => x (z + k.val)) := by
    funext x
    exact hupd x z
  rw [hfun]
  exact continuous_of_discreteTopology.comp
    (continuous_pi fun k => continuous_apply (z + k.val))

lemma finite_dep_of_continuous {q : ℕ} (hq : 0 < q) {h : Config1D q → Fin q}
    (hh : Continuous h) :
    ∃ (M : Finset ℤ) (upd : (↥M → Fin q) → Fin q),
      ∀ x, h x = upd (fun k => x k.val) := by
  have hloc : ∀ x : Config1D q, ∃ I : Finset ℤ,
      ∀ x' : Config1D q, (∀ z ∈ I, x' z = x z) → h x' = h x := by
    intro x
    have hopen : IsOpen (h ⁻¹' {h x}) := (isOpen_discrete {h x}).preimage hh
    obtain ⟨I, u, hu, hsub⟩ := isOpen_pi_iff.mp hopen x rfl
    refine ⟨I, fun x' hx' => ?_⟩
    have hmem : x' ∈ (I : Set ℤ).pi u := by
      intro z hz
      rw [hx' z hz]
      exact (hu z hz).2
    exact hsub hmem
  choose I hI using hloc
  let U : Config1D q → Set (Config1D q) :=
    fun x => (I x : Set ℤ).pi (fun z => {x z})
  have hUo : ∀ x, IsOpen (U x) :=
    fun x => isOpen_set_pi (I x).finite_toSet (fun _ _ => isOpen_discrete _)
  have hcov : (Set.univ : Set (Config1D q)) ⊆ ⋃ x, U x := by
    intro x _
    exact Set.mem_iUnion.mpr ⟨x, fun _ _ => rfl⟩
  obtain ⟨T, hT⟩ := isCompact_univ.elim_finite_subcover U hUo hcov
  let M : Finset ℤ := T.biUnion I
  let q₀ : Fin q := ⟨0, hq⟩
  let extend : (↥M → Fin q) → Config1D q :=
    fun g z => if hz : z ∈ M then g ⟨z, hz⟩ else q₀
  refine ⟨M, fun g => h (extend g), ?_⟩
  intro x
  have hxmem := hT (Set.mem_univ x)
  simp only [Set.mem_iUnion, exists_prop] at hxmem
  obtain ⟨x₀, hx₀T, hx₀U⟩ := hxmem
  have h1 : h x = h x₀ := hI x₀ x (fun z hz => hx₀U z hz)
  have h2 : h (extend (fun k => x k.val)) = h x₀ := by
    apply hI x₀
    intro z hz
    have hzM : z ∈ M := Finset.mem_biUnion.mpr ⟨x₀, hx₀T, hz⟩
    simp only [extend, dif_pos hzM]
    exact hx₀U z hz
  exact h1.trans h2.symm

lemma isCA1D_inv {q : ℕ} (hq : 0 < q) {f : Config1D q → Config1D q}
    (hf : IsCA1D f) (hbij : Function.Bijective f) :
    ∃ g : Config1D q → Config1D q,
      (∀ x, g (f x) = x) ∧ (∀ y, f (g y) = y) ∧ IsCA1D g := by
  let ef : Config1D q ≃ Config1D q := Equiv.ofBijective f hbij
  have hcont : Continuous ef := continuous_of_isCA1D hf
  have hcont_inv : Continuous ef.symm := hcont.continuous_symm_of_equiv_compact_to_t2
  have hcont0 : Continuous (fun y : Config1D q => ef.symm y 0) :=
    (continuous_apply 0).comp hcont_inv
  obtain ⟨M, upd, hupd⟩ := finite_dep_of_continuous hq hcont0
  have hf_shift : ∀ (k : ℤ) (x : Config1D q), f (shift1D k x) = shift1D k (f x) := by
    rcases hf with ⟨N, updF, hF⟩
    intro k x
    funext z
    simp only [shift1D, hF]
    congr 1
    funext j
    congr 1
    omega
  have hg_shift : ∀ (k : ℤ) (y : Config1D q), ef.symm (shift1D k y) = shift1D k (ef.symm y) := by
    intro k y
    apply ef.injective
    have heq : ef (ef.symm (shift1D k y)) = shift1D k y := ef.apply_symm_apply _
    rw [heq]
    change shift1D k y = f (shift1D k (ef.symm y))
    rw [hf_shift]
    have heq2 : f (ef.symm y) = y := ef.apply_symm_apply y
    rw [heq2]
  refine ⟨ef.symm, ef.symm_apply_apply, ef.apply_symm_apply, M, upd, ?_⟩
  intro y z
  have h1 : ef.symm y z = ef.symm (shift1D z y) 0 := by
    rw [hg_shift]
    simp [shift1D]
  rw [h1, hupd]
  congr 1
  funext k
  simp [shift1D, add_comm]

/-! ### Part 3: Block grouping on ℤ -/

lemma ediv_emod_unique (w : ℕ) (hw : 0 < w) (b : ℤ) (r : Fin w) :
    (b * (w : ℤ) + r.val) / (w : ℤ) = b ∧ (b * (w : ℤ) + r.val) % (w : ℤ) = r.val := by
  set z : ℤ := b * (w : ℤ) + r.val
  have hwpos : (0 : ℤ) < (w : ℤ) := by omega
  have hdiv : (w : ℤ) * (z / (w : ℤ)) + z % (w : ℤ) = z := Int.mul_ediv_add_emod z (w : ℤ)
  have hmod0 : 0 ≤ z % (w : ℤ) := Int.emod_nonneg z (by omega)
  have hmodlt : z % (w : ℤ) < (w : ℤ) := Int.emod_lt_of_pos z hwpos
  have hrlt : (r.val : ℤ) < (w : ℤ) := by exact_mod_cast r.isLt
  have hq : z / (w : ℤ) = b := by nlinarith
  have hm : z % (w : ℤ) = r.val := by nlinarith
  exact ⟨hq, hm⟩

def group (w : ℕ) (hw : 0 < w) (q : ℕ) : Config1D q ≃ (ℤ → (Fin w → Fin q)) where
  toFun x b r := x (b * (w : ℤ) + r.val)
  invFun X z := X (z / (w : ℤ)) ⟨(z % (w : ℤ)).toNat, by
    have hwpos : (0 : ℤ) < (w : ℤ) := by omega
    have h0 : 0 ≤ z % (w : ℤ) := Int.emod_nonneg z (by omega)
    have h1 : z % (w : ℤ) < (w : ℤ) := Int.emod_lt_of_pos z hwpos
    omega⟩
  left_inv x := by
    funext z
    dsimp
    congr 1
    have hwpos : (0 : ℤ) < (w : ℤ) := by omega
    have h0 : 0 ≤ z % (w : ℤ) := Int.emod_nonneg z (by omega)
    have hdiv : (w : ℤ) * (z / (w : ℤ)) + z % (w : ℤ) = z := Int.mul_ediv_add_emod z (w : ℤ)
    rw [mul_comm] at hdiv
    omega
  right_inv X := by
    funext b r
    dsimp
    have ⟨hq, hm⟩ := ediv_emod_unique w hw b r
    rw [hq]
    congr 1
    ext
    dsimp
    rw [hm]
    simp

lemma group_symm_apply (w : ℕ) (hw : 0 < w) (q : ℕ)
    (X : ℤ → Fin w → Fin q) (b : ℤ) (r : Fin w) :
    (group w hw q).symm X (b * (w : ℤ) + r.val) = X b r :=
  congrFun (congrFun ((group w hw q).apply_symm_apply X) b) r

def applyBlockPerm {q : ℕ} (w : ℕ) (hw : 0 < w)
    (perm : (Fin w → Fin q) ≃ (Fin w → Fin q)) : Config1D q → Config1D q :=
  fun x => (group w hw q).symm (fun b => perm (group w hw q x b))

lemma group_applyBlockPerm {q : ℕ} (w : ℕ) (hw : 0 < w)
    (perm : (Fin w → Fin q) ≃ (Fin w → Fin q)) (x : Config1D q) (b : ℤ) :
    group w hw q (applyBlockPerm w hw perm x) b = perm (group w hw q x b) := by
  simp [applyBlockPerm]

lemma isBlockPerm1D_applyBlockPerm {q : ℕ} (w : ℕ) (hw : 0 < w)
    (perm : (Fin w → Fin q) ≃ (Fin w → Fin q)) :
    IsBlockPerm1D (applyBlockPerm w hw perm) := by
  refine ⟨w, perm, hw, fun x b r => ?_⟩
  have h := congrFun (group_applyBlockPerm w hw perm x b) r
  exact h

/-! ### Part 4: Welch / Kari 0-1 matrix identity and 3-block bijections -/

section KariAlgebra

variable {B : Type*} [Fintype B] [DecidableEq B] [Nonempty B]
variable (φ ψ : B → B → B)

def setL (b : B) : Finset B := Finset.univ.image (fun a => φ a b)
def setR (b : B) : Finset B := Finset.univ.image (fun c => φ b c)
def setL' (u : B) : Finset B := Finset.univ.image (fun a => ψ a u)
def setR' (u : B) : Finset B := Finset.univ.image (fun c => ψ u c)

lemma psi_eq_iff (h1 : ∀ a b c, ψ (φ a b) (φ b c) = b)
    (h2 : ∀ a b c, φ (ψ a b) (ψ b c) = b) (u v b : B) :
    ψ u v = b ↔ u ∈ setL φ b ∧ v ∈ setR φ b := by
  constructor
  · intro huv
    obtain ⟨w₀⟩ := ‹Nonempty B›
    constructor
    · refine Finset.mem_image.mpr ⟨ψ w₀ u, Finset.mem_univ _, ?_⟩
      rw [← huv, h2]
    · refine Finset.mem_image.mpr ⟨ψ v w₀, Finset.mem_univ _, ?_⟩
      rw [← huv, h2]
  · rintro ⟨hu, hv⟩
    rcases Finset.mem_image.mp hu with ⟨a, _, rfl⟩
    rcases Finset.mem_image.mp hv with ⟨c, _, rfl⟩
    exact h1 a b c

lemma phi_eq_iff (h1 : ∀ a b c, ψ (φ a b) (φ b c) = b)
    (h2 : ∀ a b c, φ (ψ a b) (ψ b c) = b) (a b u : B) :
    φ a b = u ↔ a ∈ setL' ψ u ∧ b ∈ setR' ψ u :=
  psi_eq_iff ψ φ h2 h1 a b u

lemma mem_setL_iff_mem_setR' (h1 : ∀ a b c, ψ (φ a b) (φ b c) = b)
    (h2 : ∀ a b c, φ (ψ a b) (ψ b c) = b) (b u : B) :
    u ∈ setL φ b ↔ b ∈ setR' ψ u := by
  constructor
  · intro hu
    rcases Finset.mem_image.mp hu with ⟨a, _, rfl⟩
    exact ((phi_eq_iff φ ψ h1 h2 a b (φ a b)).mp rfl).2
  · intro hb
    obtain ⟨w₀⟩ := ‹Nonempty B›
    have ha : ψ w₀ u ∈ setL' ψ u := Finset.mem_image.mpr ⟨w₀, Finset.mem_univ _, rfl⟩
    have hphi : φ (ψ w₀ u) b = u := (phi_eq_iff φ ψ h1 h2 (ψ w₀ u) b u).mpr ⟨ha, hb⟩
    exact Finset.mem_image.mpr ⟨ψ w₀ u, Finset.mem_univ _, hphi⟩

lemma mem_setR_iff_mem_setL' (h1 : ∀ a b c, ψ (φ a b) (φ b c) = b)
    (h2 : ∀ a b c, φ (ψ a b) (ψ b c) = b) (b v : B) :
    v ∈ setR φ b ↔ b ∈ setL' ψ v := by
  constructor
  · intro hv
    rcases Finset.mem_image.mp hv with ⟨c, _, rfl⟩
    exact ((phi_eq_iff φ ψ h1 h2 b c (φ b c)).mp rfl).1
  · intro hb
    obtain ⟨w₀⟩ := ‹Nonempty B›
    have hc : ψ v w₀ ∈ setR' ψ v := Finset.mem_image.mpr ⟨w₀, Finset.mem_univ _, rfl⟩
    have hphi : φ b (ψ v w₀) = v := (phi_eq_iff φ ψ h1 h2 b (ψ v w₀) v).mpr ⟨hb, hc⟩
    exact Finset.mem_image.mpr ⟨ψ v w₀, Finset.mem_univ _, hphi⟩

lemma kari_constant_sizes (h1 : ∀ a b c, ψ (φ a b) (φ b c) = b)
    (h2 : ∀ a b c, φ (ψ a b) (ψ b c) = b) :
    ∃ r s : ℕ,
      (∀ b, (setL φ b).card = r) ∧
      (∀ u, (setR' ψ u).card = r) ∧
      (∀ b, (setR φ b).card = s) ∧
      (∀ v, (setL' ψ v).card = s) ∧
      r * s = Fintype.card B := by
  let M1 : B → B → ℕ := fun b u => if u ∈ setL φ b then 1 else 0
  let M2 : B → B → ℕ := fun v b => if v ∈ setR φ b then 1 else 0
  have hM21 : ∀ v u : B, ∑ b : B, M2 v b * M1 b u = 1 := by
    intro v u
    have hterm : ∀ b : B, M2 v b * M1 b u = if b = ψ u v then 1 else 0 := by
      intro b
      by_cases hb : b = ψ u v
      · subst hb
        have ⟨hu, hv⟩ := (psi_eq_iff φ ψ h1 h2 u v (ψ u v)).mp rfl
        simp [M1, M2, hu, hv]
      · simp only [if_neg hb, M1, M2]
        by_cases hv : v ∈ setR φ b
        · by_cases hu : u ∈ setL φ b
          · exfalso
            exact hb ((psi_eq_iff φ ψ h1 h2 u v b).mpr ⟨hu, hv⟩).symm
          · simp [hv, hu]
        · simp [hv]
    simp [hterm]
  have hM12 : ∀ b₁ b₂ : B, ∑ u : B, M1 b₁ u * M2 u b₂ = 1 := by
    intro b₁ b₂
    have hterm : ∀ u : B, M1 b₁ u * M2 u b₂ = if u = φ b₂ b₁ then 1 else 0 := by
      intro u
      by_cases hu : u = φ b₂ b₁
      · subst hu
        have h1' : φ b₂ b₁ ∈ setL φ b₁ := Finset.mem_image.mpr ⟨b₂, Finset.mem_univ _, rfl⟩
        have h2' : φ b₂ b₁ ∈ setR φ b₂ := Finset.mem_image.mpr ⟨b₁, Finset.mem_univ _, rfl⟩
        simp [M1, M2, h1', h2']
      · simp only [if_neg hu, M1, M2]
        by_cases h1' : u ∈ setL φ b₁
        · by_cases h2' : u ∈ setR φ b₂
          · exfalso
            have hb1 : b₁ ∈ setR' ψ u := (mem_setL_iff_mem_setR' φ ψ h1 h2 b₁ u).mp h1'
            have hb2 : b₂ ∈ setL' ψ u := (mem_setR_iff_mem_setL' φ ψ h1 h2 b₂ u).mp h2'
            exact hu ((phi_eq_iff φ ψ h1 h2 b₂ b₁ u).mpr ⟨hb2, hb1⟩).symm
          · simp [h1', h2']
        · simp [h1']
    simp [hterm]
  have hsum_L : ∀ b : B, ∑ u : B, M1 b u = (setL φ b).card := by
    intro b
    simp [M1]
  have hsum_R' : ∀ u : B, ∑ b : B, M1 b u = (setR' ψ u).card := by
    intro u
    have hfun : ∀ b : B, M1 b u = if b ∈ setR' ψ u then 1 else 0 := by
      intro b
      simp [M1, mem_setL_iff_mem_setR' φ ψ h1 h2 b u]
    simp [hfun]
  have hsum_R : ∀ b : B, ∑ v : B, M2 v b = (setR φ b).card := by
    intro b
    simp [M2]
  have hsum_L' : ∀ v : B, ∑ b : B, M2 v b = (setL' ψ v).card := by
    intro v
    have hfun : ∀ b : B, M2 v b = if b ∈ setL' ψ v then 1 else 0 := by
      intro b
      simp [M2, mem_setR_iff_mem_setL' φ ψ h1 h2 b v]
    simp [hfun]
  have hLR' : ∀ b₀ u₀ : B, (setL φ b₀).card = (setR' ψ u₀).card := by
    intro b₀ u₀
    rw [← hsum_L b₀, ← hsum_R' u₀]
    calc
      ∑ u : B, M1 b₀ u = ∑ u : B, M1 b₀ u * (∑ b : B, M2 u b * M1 b u₀) := by
        simp [hM21]
      _ = ∑ u : B, ∑ b : B, M1 b₀ u * M2 u b * M1 b u₀ := by
        refine Finset.sum_congr rfl fun u _ => ?_
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun b _ => ?_
        ring
      _ = ∑ b : B, ∑ u : B, M1 b₀ u * M2 u b * M1 b u₀ := Finset.sum_comm
      _ = ∑ b : B, (∑ u : B, M1 b₀ u * M2 u b) * M1 b u₀ := by
        refine Finset.sum_congr rfl fun b _ => ?_
        rw [Finset.sum_mul]
      _ = ∑ b : B, M1 b u₀ := by
        simp [hM12]
  have hRL' : ∀ b₀ v₀ : B, (setR φ b₀).card = (setL' ψ v₀).card := by
    intro b₀ v₀
    rw [← hsum_R b₀, ← hsum_L' v₀]
    calc
      ∑ v : B, M2 v b₀ = ∑ v : B, (∑ b : B, M2 v₀ b * M1 b v) * M2 v b₀ := by
        simp [hM21]
      _ = ∑ v : B, ∑ b : B, M2 v₀ b * (M1 b v * M2 v b₀) := by
        refine Finset.sum_congr rfl fun v _ => ?_
        rw [Finset.sum_mul]
        refine Finset.sum_congr rfl fun b _ => ?_
        ring
      _ = ∑ b : B, ∑ v : B, M2 v₀ b * (M1 b v * M2 v b₀) := Finset.sum_comm
      _ = ∑ b : B, M2 v₀ b * (∑ v : B, M1 b v * M2 v b₀) := by
        refine Finset.sum_congr rfl fun b _ => ?_
        rw [← Finset.mul_sum]
      _ = ∑ b : B, M2 v₀ b := by
        simp [hM12]
  obtain ⟨b₀⟩ := ‹Nonempty B›
  let r := (setL φ b₀).card
  let s := (setR φ b₀).card
  have hR' : ∀ u, (setR' ψ u).card = r := fun u => (hLR' b₀ u).symm
  have hL : ∀ b, (setL φ b).card = r := fun b => (hLR' b b₀).trans (hR' b₀)
  have hL' : ∀ v, (setL' ψ v).card = s := fun v => (hRL' b₀ v).symm
  have hR : ∀ b, (setR φ b).card = s := fun b => (hRL' b b₀).trans (hL' b₀)
  have hrs : r * s = Fintype.card B := by
    have htot : Fintype.card B * (r * s) = Fintype.card B * Fintype.card B := by
      calc
        Fintype.card B * (r * s)
            = ∑ u : B, (setR' ψ u).card * (setL' ψ u).card := by
              simp [hR', hL']
        _ = ∑ u : B, (∑ b₁ : B, M1 b₁ u) * (∑ b₂ : B, M2 u b₂) := by
              refine Finset.sum_congr rfl fun u _ => ?_
              rw [hsum_R', hsum_L']
        _ = ∑ u : B, ∑ b₁ : B, ∑ b₂ : B, M1 b₁ u * M2 u b₂ := by
              refine Finset.sum_congr rfl fun u _ => ?_
              rw [Finset.sum_mul]
              refine Finset.sum_congr rfl fun b₁ _ => ?_
              rw [Finset.mul_sum]
        _ = ∑ b₁ : B, ∑ u : B, ∑ b₂ : B, M1 b₁ u * M2 u b₂ := Finset.sum_comm
        _ = ∑ b₁ : B, ∑ b₂ : B, ∑ u : B, M1 b₁ u * M2 u b₂ := by
              refine Finset.sum_congr rfl fun b₁ _ => Finset.sum_comm
        _ = ∑ b₁ : B, ∑ b₂ : B, (1 : ℕ) := by
              simp [hM12]
        _ = Fintype.card B * Fintype.card B := by
              simp
    exact Nat.eq_of_mul_eq_mul_left Fintype.card_pos htot
  exact ⟨r, s, hL, hR', hR, hL', hrs⟩

abbrev LSet := Σ (u : B), { a : B // a ∈ setL' ψ u }
abbrev RSet := Σ (v : B), { c : B // c ∈ setR' ψ v }

def kariEquiv1 (h1 : ∀ a b c, ψ (φ a b) (φ b c) = b)
    (h2 : ∀ a b c, φ (ψ a b) (ψ b c) = b) :
    (B × B × B) ≃ LSet ψ × RSet ψ where
  toFun t :=
    ( ⟨φ t.1 t.2.1, ⟨t.1, ((phi_eq_iff φ ψ h1 h2 t.1 t.2.1 (φ t.1 t.2.1)).mp rfl).1⟩⟩,
      ⟨φ t.2.1 t.2.2, ⟨t.2.2, ((phi_eq_iff φ ψ h1 h2 t.2.1 t.2.2 (φ t.2.1 t.2.2)).mp rfl).2⟩⟩ )
  invFun p := (p.1.2.1, ψ p.1.1 p.2.1, p.2.2.1)
  left_inv t := by
    rcases t with ⟨a, b, c⟩
    simp [h1]
  right_inv p := by
    rcases p with ⟨⟨u, ⟨a, ha⟩⟩, ⟨v, ⟨c, hc⟩⟩⟩
    have huv := (psi_eq_iff φ ψ h1 h2 u v (ψ u v)).mp rfl
    have hbu : ψ u v ∈ setR' ψ u := (mem_setL_iff_mem_setR' φ ψ h1 h2 (ψ u v) u).mp huv.1
    have hbv : ψ u v ∈ setL' ψ v := (mem_setR_iff_mem_setL' φ ψ h1 h2 (ψ u v) v).mp huv.2
    have hφ1 : φ a (ψ u v) = u := (phi_eq_iff φ ψ h1 h2 a (ψ u v) u).mpr ⟨ha, hbu⟩
    have hφ2 : φ (ψ u v) c = v := (phi_eq_iff φ ψ h1 h2 (ψ u v) c v).mpr ⟨hbv, hc⟩
    ext
    · exact hφ1
    · simp
    · exact hφ2
    · simp

def kariEquiv2 (h1 : ∀ a b c, ψ (φ a b) (φ b c) = b)
    (h2 : ∀ a b c, φ (ψ a b) (ψ b c) = b) :
    LSet ψ × RSet ψ ≃ (B × B × B) where
  toFun p := (p.2.1, φ p.2.2.1 p.1.2.1, p.1.1)
  invFun t :=
    ( ⟨t.2.2, ⟨ψ t.2.1 t.2.2,
        (mem_setR_iff_mem_setL' φ ψ h1 h2 (ψ t.2.1 t.2.2) t.2.2).mp
          ((psi_eq_iff φ ψ h1 h2 t.2.1 t.2.2 (ψ t.2.1 t.2.2)).mp rfl).2⟩⟩,
      ⟨t.1, ⟨ψ t.1 t.2.1,
        (mem_setL_iff_mem_setR' φ ψ h1 h2 (ψ t.1 t.2.1) t.1).mp
          ((psi_eq_iff φ ψ h1 h2 t.1 t.2.1 (ψ t.1 t.2.1)).mp rfl).1⟩⟩ )
  left_inv p := by
    rcases p with ⟨⟨u, ⟨a, ha⟩⟩, ⟨v, ⟨c, hc⟩⟩⟩
    have hvL : v ∈ setL φ c := (mem_setL_iff_mem_setR' φ ψ h1 h2 c v).mpr hc
    have huR : u ∈ setR φ a := (mem_setR_iff_mem_setL' φ ψ h1 h2 a u).mpr ha
    rcases Finset.mem_image.mp hvL with ⟨b₁, _, hb₁⟩
    rcases Finset.mem_image.mp huR with ⟨b₂, _, hb₂⟩
    have hψ1 : ψ v (φ c a) = c := by rw [← hb₁, h1]
    have hψ2 : ψ (φ c a) u = a := by rw [← hb₂, h1]
    ext
    · rfl
    · simp [hψ2]
    · rfl
    · simp [hψ1]
  right_inv t := by
    rcases t with ⟨v, w, u⟩
    simp [h2]

end KariAlgebra

/-! ### Part 5: Decomposing a W-block partial shift into 1D block perms and partial shifts -/

def blockShift {q W A C : ℕ} (hW : 0 < W)
    (η : (Fin W → Fin q) ≃ Fin A × Fin C) : Config1D q → Config1D q :=
  fun x => (group W hW q).symm (fun k =>
    η.symm ((η (group W hW q x (k + 1))).1, (η (group W hW q x k)).2))

lemma group_blockShift {q W A C : ℕ} (hW : 0 < W)
    (η : (Fin W → Fin q) ≃ Fin A × Fin C) (x : Config1D q) (k : ℤ) :
    η (group W hW q (blockShift hW η x) k) =
      ((η (group W hW q x (k + 1))).1, (η (group W hW q x k)).2) := by
  simp [blockShift]

lemma blockShift_conj {q W A C : ℕ} (hW : 0 < W)
    (η₁ η₂ : (Fin W → Fin q) ≃ Fin A × Fin C) :
    blockShift hW η₂ =
      applyBlockPerm W hW (η₁.trans η₂.symm) ∘
        blockShift hW η₁ ∘
        applyBlockPerm W hW (η₂.trans η₁.symm) := by
  funext x
  apply (group W hW q).injective
  funext k
  apply η₂.injective
  simp only [Function.comp_apply, group_applyBlockPerm, group_blockShift, Equiv.trans_apply,
    Equiv.apply_symm_apply]

lemma blockShift_prime_dvd {q W p C : ℕ} (hq : 0 < q) (hW : 0 < W)
    (hp : 0 < p) (hdvd : p ∣ q) (hprod : p * C = q ^ W)
    (η : (Fin W → Fin q) ≃ Fin p × Fin C) :
    ∃ ops : List (Config1D q → Config1D q),
      (∀ g ∈ ops, IsBlockPerm1D g ∨ IsPartialShift1D g) ∧
      ops.foldr Function.comp id = blockShift hW η := by
  rcases hdvd with ⟨t, hqt⟩
  have ht : 0 < t := by nlinarith
  let e : Fin q ≃ Fin p × Fin t :=
    (finCongr hqt).trans finProdFinEquiv.symm
  -- Single-cell partial shift T_p: shifts Fin p by +1 cell, leaves Fin t fixed
  let e2 : Fin q ≃ ∀ j : Fin 2, Fin (if j = 0 then p else t) :=
    e.trans
      { toFun := fun ab j => if hj : j = 0 then Fin.cast (by simp [hj]) ab.1
                             else Fin.cast (by simp [hj]) ab.2
        invFun := fun f => (Fin.cast (by simp) (f 0), Fin.cast (by simp) (f 1))
        left_inv := fun ⟨a, b⟩ => by ext <;> simp
        right_inv := fun f => by
          funext j
          fin_cases j <;> ext <;> simp }
  let Tp : Config1D q → Config1D q :=
    fun x z => e.symm ((e (x (z + 1))).1, (e (x z)).2)
  have hTp_ps : IsPartialShift1D Tp := by
    refine ⟨2, fun j => if j = 0 then p else t, e2, fun j => if j = 0 then 1 else 0, ?_⟩
    intro x z j
    fin_cases j
    · ext
      simp [e2, Tp]
    · ext
      simp [e2, Tp]
  -- W-block rotation Rot_p: rotates Fin p parts inside each W-block by +1 mod W
  let rotIdx : Fin W ≃ Fin W :=
    { toFun := fun r => ⟨if r.val = 0 then W - 1 else r.val - 1, by
        have := r.isLt; split_ifs <;> omega⟩
      invFun := fun r => ⟨if r.val + 1 = W then 0 else r.val + 1, by
        have := r.isLt; split_ifs <;> omega⟩
      left_inv := fun r => by
        have := r.isLt
        ext
        dsimp
        by_cases hr : r.val = 0
        · simp [hr]; omega
        · simp [hr]; split_ifs <;> omega
      right_inv := fun r => by
        have := r.isLt
        ext
        dsimp
        by_cases hr : r.val + 1 = W
        · simp [hr]; omega
        · simp [hr] }
  let rotPerm : (Fin W → Fin q) ≃ (Fin W → Fin q) :=
    { toFun := fun y r => e.symm ((e (y (rotIdx r))).1, (e (y r)).2)
      invFun := fun y r => e.symm ((e (y (rotIdx.symm r))).1, (e (y r)).2)
      left_inv := fun y => by funext r; simp
      right_inv := fun y => by funext r; simp }
  let Rotp : Config1D q → Config1D q := applyBlockPerm W hW rotPerm
  have hRotp_bp : IsBlockPerm1D Rotp := isBlockPerm1D_applyBlockPerm W hW rotPerm
  -- Build canonical equivalence η0 : (Fin W → Fin q) ≃ Fin p × Fin C
  let Rest := ({ r : Fin W // r.val ≠ 0 } → Fin p) × (Fin W → Fin t)
  let r0 : Fin W := ⟨0, hW⟩
  let splitEquiv : (Fin W → Fin q) ≃ Fin p × Rest :=
    { toFun := fun y =>
        ((e (y r0)).1, (fun r => (e (y r.val)).1, fun r => (e (y r)).2))
      invFun := fun s r =>
        e.symm (if hr : r.val = 0 then s.1 else s.2.1 ⟨r, hr⟩, s.2.2 r)
      left_inv := fun y => by
        funext r
        by_cases hr : r.val = 0
        · have hr0 : r = r0 := Fin.ext hr
          subst hr0
          simp [r0]
        · simp [hr]
      right_inv := fun s => by
        rcases s with ⟨a, f1, f2⟩
        refine Prod.ext ?_ (Prod.ext ?_ ?_)
        · simp [r0]
        · funext ⟨r, hr⟩
          simp [hr]
        · funext r
          simp }
  have hRest_card : Fintype.card Rest = C := by
    have h1 : p * Fintype.card Rest = q ^ W := by
      have hc := Fintype.card_congr splitEquiv
      simp only [Fintype.card_fun, Fintype.card_fin, Fintype.card_prod] at hc
      exact hc.symm
    exact Nat.eq_of_mul_eq_mul_left hp (h1.trans hprod.symm)
  let η0 : (Fin W → Fin q) ≃ Fin p × Fin C :=
    splitEquiv.trans (Equiv.prodCongr (Equiv.refl (Fin p)) (Fintype.equivFinOfCardEq hRest_card))
  -- Verify Rotp ∘ Tp = blockShift hW η0
  have hRT : Rotp ∘ Tp = blockShift hW η0 := by
    funext x
    apply (group W hW q).injective
    funext k
    apply η0.injective
    rw [group_blockShift]
    have hcell : ∀ r : Fin W,
        e (group W hW q (Rotp (Tp x)) k r) =
          if r.val = 0 then ((e (group W hW q x (k + 1) r0)).1, (e (group W hW q x k r)).2)
          else e (group W hW q x k r) := by
      intro r
      simp only [Rotp, group_applyBlockPerm, rotPerm, Equiv.coe_fn_mk, Equiv.apply_symm_apply]
      change ((e (Tp x (k * (W : ℤ) + (rotIdx r).val))).1,
              (e (Tp x (k * (W : ℤ) + r.val))).2) = _
      simp only [Tp, Equiv.apply_symm_apply]
      by_cases hr : r.val = 0
      · simp only [if_pos hr, rotIdx, Equiv.coe_fn_mk]
        congr 1
        · congr 2
          change x (k * (W : ℤ) + ((W - 1 : ℕ) : ℤ) + 1) = x ((k + 1) * (W : ℤ) + (0 : ℕ))
          congr 1
          have hW1 : ((W - 1 : ℕ) : ℤ) = (W : ℤ) - 1 := by omega
          rw [hW1]
          ring
      · simp only [if_neg hr, rotIdx, Equiv.coe_fn_mk]
        have hpos : k * (W : ℤ) + ((r.val - 1 : ℕ) : ℤ) + 1 = k * (W : ℤ) + (r.val : ℤ) := by
          omega
        rw [hpos]
        rfl
    have hη0 : ∀ y : Fin W → Fin q,
        η0 y = ((e (y r0)).1,
          Fintype.equivFinOfCardEq hRest_card
            (fun r => (e (y r.val)).1, fun r => (e (y r)).2)) :=
      fun _ => rfl
    dsimp only [Function.comp_apply]
    rw [hη0, hη0, hη0]
    dsimp only
    refine Prod.ext ?_ (congrArg (Fintype.equivFinOfCardEq hRest_card) ?_)
    · have h0 := hcell r0
      have hr0 : r0.val = 0 := rfl
      rw [if_pos hr0] at h0
      have h0' := congrArg Prod.fst h0
      exact h0'
    · refine Prod.ext ?_ ?_
      · funext ⟨r, hr⟩
        have h1 := hcell r
        rw [if_neg hr] at h1
        have h1' := congrArg Prod.fst h1
        exact h1'
      · funext r
        have h1 := hcell r
        by_cases hr : r.val = 0
        · rw [if_pos hr] at h1
          have h1' := congrArg Prod.snd h1
          exact h1'
        · rw [if_neg hr] at h1
          have h1' := congrArg Prod.snd h1
          exact h1'
  -- Conjugate η0 to η
  let Pout := applyBlockPerm W hW (η0.trans η.symm)
  let Pin := applyBlockPerm W hW (η.trans η0.symm)
  refine ⟨[Pout, Rotp, Tp, Pin], ?_, ?_⟩
  · intro g hg
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hg
    rcases hg with rfl | rfl | rfl | rfl
    · exact Or.inl (isBlockPerm1D_applyBlockPerm W hW _)
    · exact Or.inl hRotp_bp
    · exact Or.inr hTp_ps
    · exact Or.inl (isBlockPerm1D_applyBlockPerm W hW _)
  · simp only [List.foldr_cons, List.foldr_nil, Function.comp_id]
    have hconj := blockShift_conj hW η0 η
    rw [hconj, ← hRT]
    rfl

lemma blockShift_decomp {q W : ℕ} (hq : 0 < q) (hW : 0 < W) :
    ∀ (A C : ℕ), 0 < A → A * C = q ^ W →
      ∀ (η : (Fin W → Fin q) ≃ Fin A × Fin C),
      ∃ ops : List (Config1D q → Config1D q),
        (∀ g ∈ ops, IsBlockPerm1D g ∨ IsPartialShift1D g) ∧
        ops.foldr Function.comp id = blockShift hW η := by
  intro A
  induction A using Nat.strong_induction_on with
  | h A ih =>
    intro C hA hAC η
    by_cases hA1 : A = 1
    · subst hA1
      refine ⟨[], by simp, ?_⟩
      funext x
      apply (group W hW q).injective
      funext k
      apply η.injective
      rw [group_blockShift]
      exact Prod.ext (Subsingleton.elim _ _) rfl
    · let p := A.minFac
      have hp_prime : Nat.Prime p := Nat.minFac_prime hA1
      have hp_pos : 0 < p := hp_prime.pos
      have hp_dvd_A : p ∣ A := Nat.minFac_dvd A
      rcases hp_dvd_A with ⟨A', hAA'⟩
      have hA'_pos : 0 < A' := by nlinarith
      have hA'_lt : A' < A := by nlinarith [hp_prime.two_le]
      have hp_dvd_pow : p ∣ q ^ W := by
        refine ⟨A' * C, ?_⟩
        rw [← hAC, hAA']
        ring
      have hp_dvd_q : p ∣ q := hp_prime.dvd_of_dvd_pow hp_dvd_pow
      let σ : Fin A ≃ Fin p × Fin A' :=
        (finCongr hAA').trans finProdFinEquiv.symm
      let η1 : (Fin W → Fin q) ≃ Fin p × Fin (A' * C) :=
        η.trans
          ((Equiv.prodCongr σ (Equiv.refl (Fin C))).trans
            ((Equiv.prodAssoc (Fin p) (Fin A') (Fin C)).trans
              (Equiv.prodCongr (Equiv.refl (Fin p)) finProdFinEquiv)))
      let η2 : (Fin W → Fin q) ≃ Fin A' × Fin (p * C) :=
        η.trans
          ((Equiv.prodCongr (σ.trans (Equiv.prodComm (Fin p) (Fin A'))) (Equiv.refl (Fin C))).trans
            ((Equiv.prodAssoc (Fin A') (Fin p) (Fin C)).trans
              (Equiv.prodCongr (Equiv.refl (Fin A')) finProdFinEquiv)))
      have hη1 : ∀ y, η1 y = ((σ (η y).1).1, finProdFinEquiv ((σ (η y).1).2, (η y).2)) := by
        intro y
        simp [η1]
      have hη2 : ∀ y, η2 y = ((σ (η y).1).2, finProdFinEquiv ((σ (η y).1).1, (η y).2)) := by
        intro y
        simp [η2]
      have hcomp : blockShift hW η = blockShift hW η1 ∘ blockShift hW η2 := by
        funext x
        apply (group W hW q).injective
        funext k
        apply η.injective
        apply (Equiv.prodCongr σ (Equiv.refl (Fin C))).injective
        have h1 := group_blockShift hW η1 (blockShift hW η2 x) k
        have h2k := group_blockShift hW η2 x k
        have h2k1 := group_blockShift hW η2 x (k + 1)
        rw [hη1, hη1, hη1] at h1
        rw [hη2, hη2, hη2] at h2k h2k1
        have h1_fst := congrArg Prod.fst h1
        have h1_snd := finProdFinEquiv.injective (congrArg Prod.snd h1)
        have h2k_fst := congrArg Prod.fst h2k
        have h2k_snd := finProdFinEquiv.injective (congrArg Prod.snd h2k)
        have h2k1_snd := finProdFinEquiv.injective (congrArg Prod.snd h2k1)
        rw [group_blockShift]
        simp only [Function.comp_apply, Equiv.prodCongr_apply, Equiv.refl_apply, Prod.map_apply]
        refine Prod.ext (Prod.ext ?_ ?_) ?_
        · exact ((congrArg Prod.fst h2k1_snd).symm.trans h1_fst.symm)
        · exact (h2k_fst.symm.trans (congrArg Prod.fst h1_snd).symm)
        · exact ((congrArg Prod.snd h2k_snd).symm.trans (congrArg Prod.snd h1_snd).symm)
      have hprod1 : p * (A' * C) = q ^ W := by rw [← hAC, hAA']; ring
      have hprod2 : A' * (p * C) = q ^ W := by rw [← hAC, hAA']; ring
      obtain ⟨ops1, hops1_mem, hops1_fold⟩ :=
        blockShift_prime_dvd hq hW hp_pos hp_dvd_q hprod1 η1
      obtain ⟨ops2, hops2_mem, hops2_fold⟩ :=
        ih A' hA'_lt (p * C) hA'_pos hprod2 η2
      refine ⟨ops1 ++ ops2, ?_, ?_⟩
      · intro g hg
        rcases List.mem_append.mp hg with h | h
        · exact hops1_mem g h
        · exact hops2_mem g h
      · rw [foldr_comp_append, hops1_fold, hops2_fold, hcomp]

/-! ### Part 6: Kari's 1996 1D local reversibility theorem -/

theorem kari_1D {q : ℕ} (hq : 0 < q) (f : Config1D q → Config1D q)
    (hf : IsCA1D f) (hbij : Function.Bijective f) :
    ∃ ops : List (Config1D q → Config1D q),
      (∀ g ∈ ops, IsBlockPerm1D g ∨ IsPartialShift1D g) ∧
      ops.foldr Function.comp id = f := by
  obtain ⟨g, hgf, hfg, hg⟩ := isCA1D_inv hq hf hbij
  rcases hf with ⟨N, updF, hF⟩
  rcases hg with ⟨M, updG, hG⟩
  let R : ℕ := max 1 ((N ∪ M).sup Int.natAbs)
  have hR_pos : 0 < R := by omega
  have hN_bound : ∀ k ∈ N, -(R : ℤ) ≤ k ∧ k ≤ (R : ℤ) := by
    intro k hk
    have hle : k.natAbs ≤ R :=
      le_trans (Finset.le_sup (f := Int.natAbs) (Finset.mem_union_left M hk)) (le_max_right _ _)
    omega
  have hM_bound : ∀ k ∈ M, -(R : ℤ) ≤ k ∧ k ≤ (R : ℤ) := by
    intro k hk
    have hle : k.natAbs ≤ R :=
      le_trans (Finset.le_sup (f := Int.natAbs) (Finset.mem_union_right N hk)) (le_max_right _ _)
    omega
  let w : ℕ := 2 * R
  have hw : 0 < w := by omega
  let f1 : Config1D q → Config1D q := shift1D (R : ℤ) ∘ f
  let g1 : Config1D q → Config1D q := g ∘ shift1D (-(R : ℤ))
  have hg1f1 : ∀ x, g1 (f1 x) = x := by
    intro x
    simp only [f1, g1, Function.comp_apply]
    have hsh : shift1D (-(R : ℤ)) (shift1D (R : ℤ) (f x)) = f x := by
      funext z; simp [shift1D]
    rw [hsh, hgf]
  have hf1g1 : ∀ y, f1 (g1 y) = y := by
    intro y
    simp only [f1, g1, Function.comp_apply, hfg]
    funext z; simp [shift1D]
  have hf1_dep : ∀ x₁ x₂ z,
      (∀ t : ℤ, z ≤ t → t ≤ z + (w : ℤ) → x₁ t = x₂ t) → f1 x₁ z = f1 x₂ z := by
    intro x₁ x₂ z hagree
    simp only [f1, Function.comp_apply, shift1D, hF]
    congr 1
    funext k
    have hk := hN_bound k.val k.property
    apply hagree
    · omega
    · omega
  have hg1_dep : ∀ y₁ y₂ z,
      (∀ t : ℤ, z - (w : ℤ) ≤ t → t ≤ z → y₁ t = y₂ t) → g1 y₁ z = g1 y₂ z := by
    intro y₁ y₂ z hagree
    simp only [g1, Function.comp_apply, shift1D, hG]
    congr 1
    funext k
    have hk := hM_bound k.val k.property
    apply hagree
    · omega
    · omega
  have hf1_shift : ∀ (k : ℤ) (x : Config1D q), f1 (shift1D k x) = shift1D k (f1 x) := by
    intro k x
    funext z
    simp only [f1, Function.comp_apply, shift1D, hF]
    congr 1
    funext j
    congr 1
    omega
  have hg1_shift : ∀ (k : ℤ) (y : Config1D q), g1 (shift1D k y) = shift1D k (g1 y) := by
    intro k y
    funext z
    simp only [g1, Function.comp_apply, shift1D, hG]
    congr 1
    funext j
    congr 1
    omega
  -- Block CA on B = Fin w → Fin q
  let B := Fin w → Fin q
  let _ : Nonempty B := ⟨fun _ => ⟨0, hq⟩⟩
  let b0 : B := fun _ => ⟨0, hq⟩
  let FB : (ℤ → B) → (ℤ → B) := fun X => group w hw q (f1 ((group w hw q).symm X))
  let GB : (ℤ → B) → (ℤ → B) := fun Y => group w hw q (g1 ((group w hw q).symm Y))
  have hGBFB : ∀ X, GB (FB X) = X := by
    intro X
    simp [FB, GB, hg1f1]
  have hFBGB : ∀ Y, FB (GB Y) = Y := by
    intro Y
    simp [FB, GB, hf1g1]
  have hgroup_shift : ∀ (k : ℤ) (X : ℤ → B),
      (group w hw q).symm (fun j => X (j + k)) = shift1D (k * (w : ℤ)) ((group w hw q).symm X) := by
    intro k X
    apply (group w hw q).injective
    funext b r
    simp only [Equiv.apply_symm_apply]
    change X (b + k) r = ((group w hw q).symm X) (b * (w : ℤ) + r.val + k * (w : ℤ))
    have hpos : b * (w : ℤ) + r.val + k * (w : ℤ) = (b + k) * (w : ℤ) + r.val := by ring
    rw [hpos]
    exact (congrFun (congrFun ((group w hw q).apply_symm_apply X) (b + k)) r).symm
  let φ : B → B → B :=
    fun a b => FB (fun j => if j = 0 then a else if j = 1 then b else b0) 0
  let ψ : B → B → B :=
    fun a b => GB (fun j => if j = -1 then a else if j = 0 then b else b0) 0
  have hFB_eq : ∀ (X : ℤ → B) (k : ℤ), FB X k = φ (X k) (X (k + 1)) := by
    intro X k
    have hsh : FB X k = FB (fun j => X (j + k)) 0 := by
      funext r
      change f1 ((group w hw q).symm X) (k * (w : ℤ) + r.val) =
        f1 ((group w hw q).symm (fun j => X (j + k))) ((0 : ℤ) * (w : ℤ) + r.val)
      rw [hgroup_shift, hf1_shift]
      simp only [shift1D, zero_mul, zero_add, add_comm (r.val : ℤ)]
    rw [hsh]
    funext r
    change f1 ((group w hw q).symm (fun j => X (j + k))) ((0 : ℤ) * (w : ℤ) + r.val) =
      f1 ((group w hw q).symm (fun j => if j = 0 then X k else if j = 1 then X (k + 1) else b0))
        ((0 : ℤ) * (w : ℤ) + r.val)
    rw [zero_mul, zero_add]
    apply hf1_dep
    intro t ht0 ht1
    have ht_lt : t < 2 * (w : ℤ) := by omega
    by_cases htw : t < (w : ℤ)
    · have ht_eq : t = (0 : ℤ) * (w : ℤ) + (⟨t.toNat, by omega⟩ : Fin w).val := by dsimp; omega
      rw [ht_eq, group_symm_apply, group_symm_apply]
      simp
    · have ht_eq : t = (1 : ℤ) * (w : ℤ) + (⟨(t - w).toNat, by omega⟩ : Fin w).val := by
        dsimp; omega
      rw [ht_eq, group_symm_apply, group_symm_apply]
      simp [add_comm]
  have hGB_eq : ∀ (Y : ℤ → B) (k : ℤ), GB Y k = ψ (Y (k - 1)) (Y k) := by
    intro Y k
    have hsh : GB Y k = GB (fun j => Y (j + k)) 0 := by
      funext r
      change g1 ((group w hw q).symm Y) (k * (w : ℤ) + r.val) =
        g1 ((group w hw q).symm (fun j => Y (j + k))) ((0 : ℤ) * (w : ℤ) + r.val)
      rw [hgroup_shift, hg1_shift]
      simp only [shift1D, zero_mul, zero_add, add_comm (r.val : ℤ)]
    rw [hsh]
    funext r
    change g1 ((group w hw q).symm (fun j => Y (j + k))) ((0 : ℤ) * (w : ℤ) + r.val) =
      g1 ((group w hw q).symm (fun j => if j = -1 then Y (k - 1) else if j = 0 then Y k else b0))
        ((0 : ℤ) * (w : ℤ) + r.val)
    rw [zero_mul, zero_add]
    apply hg1_dep
    intro t ht0 ht1
    have ht_ge : -(w : ℤ) ≤ t := by omega
    have ht_lt : t < (w : ℤ) := by omega
    by_cases htz : t < 0
    · have ht_eq : t = (-1 : ℤ) * (w : ℤ) + (⟨(t + w).toNat, by omega⟩ : Fin w).val := by
        dsimp; omega
      rw [ht_eq, group_symm_apply, group_symm_apply]
      have hsub : (-1 : ℤ) + k = k - 1 := by omega
      simp [hsub]
    · have ht_eq : t = (0 : ℤ) * (w : ℤ) + (⟨t.toNat, by omega⟩ : Fin w).val := by dsimp; omega
      rw [ht_eq, group_symm_apply, group_symm_apply]
      simp
  have hK1 : ∀ a b c : B, ψ (φ a b) (φ b c) = b := by
    intro a b c
    let X : ℤ → B := fun j => if j = -1 then a else if j = 0 then b else if j = 1 then c else b0
    have h := congrFun (hGBFB X) 0
    rw [hGB_eq, hFB_eq, hFB_eq] at h
    simpa [X] using h
  have hK2 : ∀ a b c : B, φ (ψ a b) (ψ b c) = b := by
    intro a b c
    let Y : ℤ → B := fun j => if j = -1 then a else if j = 0 then b else if j = 1 then c else b0
    have h := congrFun (hFBGB Y) 0
    rw [hFB_eq, hGB_eq, hGB_eq] at h
    simpa [Y] using h
  -- Apply Kari's algebraic decomposition
  obtain ⟨r, s, _, hR', _, hL', hrs⟩ := kari_constant_sizes φ ψ hK1 hK2
  let A : ℕ := Fintype.card B * s
  let C : ℕ := Fintype.card B * r
  have hLSet_card : Fintype.card (LSet ψ) = A := by
    simp only [LSet, Fintype.card_sigma, Fintype.card_coe, hL', Finset.sum_const,
      Finset.card_univ, smul_eq_mul, A]
  have hRSet_card : Fintype.card (RSet ψ) = C := by
    simp only [RSet, Fintype.card_sigma, Fintype.card_coe, hR', Finset.sum_const,
      Finset.card_univ, smul_eq_mul, C]
  let eL : LSet ψ ≃ Fin A := Fintype.equivFinOfCardEq hLSet_card
  let eR : RSet ψ ≃ Fin C := Fintype.equivFinOfCardEq hRSet_card
  let e1 : (B × B × B) ≃ LSet ψ × RSet ψ := kariEquiv1 φ ψ hK1 hK2
  let e2 : LSet ψ × RSet ψ ≃ (B × B × B) := kariEquiv2 φ ψ hK1 hK2
  -- 3-blocks of width W = 3 * w
  let W : ℕ := 3 * w
  have hW : 0 < W := by omega
  let e3 : (Fin W → Fin q) ≃ (B × B × B) :=
    { toFun := fun y =>
        ( fun i => y ⟨i.val, by omega⟩,
          fun i => y ⟨w + i.val, by omega⟩,
          fun i => y ⟨2 * w + i.val, by omega⟩ )
      invFun := fun t i =>
        if h1 : i.val < w then t.1 ⟨i.val, h1⟩
        else if h2 : i.val < 2 * w then t.2.1 ⟨i.val - w, by omega⟩
        else t.2.2 ⟨i.val - 2 * w, by omega⟩
      left_inv := fun y => by
        funext i
        dsimp
        split_ifs with h1 h2
        · rfl
        · congr 1; ext; dsimp; omega
        · congr 1; ext; dsimp; omega
      right_inv := fun ⟨b1, b2, b3⟩ => by
        refine Prod.ext ?_ (Prod.ext ?_ ?_)
        · funext i; simp [i.isLt]
        · funext i
          have h1 : ¬ (w + i.val < w) := by omega
          have h2 : w + i.val < 2 * w := by omega
          simp only [dif_neg h1, dif_pos h2]
          congr 1; ext; dsimp; omega
        · funext i
          have h1 : ¬ (2 * w + i.val < w) := by omega
          have h2 : ¬ (2 * w + i.val < 2 * w) := by omega
          simp only [dif_neg h1, dif_neg h2]
          congr 1; ext; dsimp; omega }
  have hB_card : Fintype.card B = q ^ w := by
    simp [B]
  have hAC : A * C = q ^ W := by
    calc
      A * C = Fintype.card B * Fintype.card B * (r * s) := by simp [A, C]; ring
      _ = Fintype.card B * Fintype.card B * Fintype.card B := by rw [hrs]
      _ = q ^ w * q ^ w * q ^ w := by rw [hB_card]
      _ = q ^ W := by
        simp only [W]
        rw [← pow_add, ← pow_add]
        congr 1
        omega
  have hA_pos : 0 < A := by
    have hqW : 0 < q ^ W := Nat.pow_pos hq
    nlinarith
  let η_in : (Fin W → Fin q) ≃ Fin A × Fin C :=
    e3.trans (e1.trans (Equiv.prodCongr eL eR))
  let η_out : (Fin W → Fin q) ≃ Fin A × Fin C :=
    e3.trans (e2.symm.trans (Equiv.prodCongr eL eR))
  let Pout : Config1D q → Config1D q := applyBlockPerm W hW (η_in.trans η_out.symm)
  -- Verify shift1D (-(R : ℤ) - (w : ℤ)) ∘ Pout ∘ blockShift hW η_in = f
  have hmain : shift1D (-(R : ℤ) - (w : ℤ)) ∘ Pout ∘ blockShift hW η_in = f := by
    funext x
    have hstep : Pout (blockShift hW η_in x) = shift1D (w : ℤ) (f1 x) := by
      apply (group W hW q).injective
      funext k
      apply e3.injective
      have h1 : η_out (group W hW q (Pout (blockShift hW η_in x)) k) =
          ((η_in (group W hW q x (k + 1))).1, (η_in (group W hW q x k)).2) := by
        simp only [Pout, group_applyBlockPerm, Equiv.trans_apply, Equiv.apply_symm_apply]
        exact group_blockShift hW η_in x k
      have h2 : e3 (group W hW q (Pout (blockShift hW η_in x)) k) =
          e2 ((e1 (e3 (group W hW q x (k + 1)))).1, (e1 (e3 (group W hW q x k))).2) := by
        apply (e2.symm.trans (Equiv.prodCongr eL eR)).injective
        simpa [η_out, η_in] using h1
      rw [h2]
      have he3_x : ∀ (m : ℤ), e3 (group W hW q x m) =
          (group w hw q x (3 * m), group w hw q x (3 * m + 1), group w hw q x (3 * m + 2)) := by
        intro m
        refine Prod.ext ?_ (Prod.ext ?_ ?_) <;> funext i
        · simp [e3, group, W]; congr 1; ring
        · simp [e3, group, W]; congr 1; ring
        · simp [e3, group, W]; congr 1; ring
      rw [he3_x (k + 1), he3_x k]
      have hX_eq : ∀ m, FB (group w hw q x) m = group w hw q (f1 x) m := by
        intro m
        simp [FB]
      have he3_rhs : e3 (group W hW q (shift1D (w : ℤ) (f1 x)) k) =
          (group w hw q (f1 x) (3 * k + 1),
           group w hw q (f1 x) (3 * k + 2),
           group w hw q (f1 x) (3 * k + 3)) := by
        refine Prod.ext ?_ (Prod.ext ?_ ?_) <;> funext i
        · simp [e3, group, shift1D, W]; congr 1; ring
        · simp [e3, group, shift1D, W]; congr 1; ring
        · simp [e3, group, shift1D, W]; congr 1; ring
      rw [he3_rhs]
      simp only [e1, e2, kariEquiv1, kariEquiv2, Equiv.coe_fn_mk]
      have hφ1 : φ (group w hw q x (3 * k + 1)) (group w hw q x (3 * k + 2)) =
          group w hw q (f1 x) (3 * k + 1) := by
        have hidx : 3 * k + 2 = (3 * k + 1) + 1 := by ring
        rw [hidx, ← hX_eq, hFB_eq]
      have hφ2 : φ (group w hw q x (3 * k + 2)) (group w hw q x (3 * (k + 1))) =
          group w hw q (f1 x) (3 * k + 2) := by
        have hidx : 3 * (k + 1) = (3 * k + 2) + 1 := by ring
        rw [hidx, ← hX_eq, hFB_eq]
      have hφ3 : φ (group w hw q x (3 * (k + 1))) (group w hw q x (3 * (k + 1) + 1)) =
          group w hw q (f1 x) (3 * k + 3) := by
        have hidx : 3 * (k + 1) = 3 * k + 3 := by ring
        rw [hidx, ← hX_eq, hFB_eq]
      rw [hφ1, hφ2, hφ3]
    simp only [Function.comp_apply, hstep]
    funext z
    simp only [shift1D, f1, Function.comp_apply]
    congr 1
    omega
  obtain ⟨opsB, hopsB_mem, hopsB_fold⟩ := blockShift_decomp hq hW A C hA_pos hAC η_in
  refine ⟨shift1D (-(R : ℤ) - (w : ℤ)) :: Pout :: opsB, ?_, ?_⟩
  · intro g hg
    rcases List.mem_cons.mp hg with rfl | hg1
    · exact Or.inr (isPartialShift1D_shift1D _)
    · rcases List.mem_cons.mp hg1 with rfl | hg2
      · exact Or.inl (isBlockPerm1D_applyBlockPerm W hW _)
      · exact hopsB_mem g hg2
  · simp only [List.foldr_cons, hopsB_fold]
    exact hmain

end Kari1DProof

theorem OMA.solution :
    OMA.R_wp_is_every_reversible_cellular_automaton_in_three_or_more_dimensions_locally_rever_R1.H1 := by
  intro d q F _hd hq _hCA hbij haxis
  rcases haxis with ⟨a, N, update, hN, hF⟩
  obtain ⟨f, rfl, hfCA, hfbij⟩ := Kari1DProof.extract1D hbij a N update hN hF
  obtain ⟨ops1D, hops1D_mem, hops1D_fold⟩ := Kari1DProof.kari_1D hq f hfCA hfbij
  refine ⟨ops1D.map (Kari1DProof.lift1D a), ?_, ?_⟩
  · intro G hG
    rcases List.mem_map.mp hG with ⟨g, hg, rfl⟩
    rcases hops1D_mem g hg with hbp | hps
    · exact Or.inl (Kari1DProof.lift1D_isBlockPerm a hbp)
    · exact Or.inr (Kari1DProof.lift1D_isPartialShift a hps)
  · rw [Kari1DProof.lift1D_foldr, hops1D_fold]
