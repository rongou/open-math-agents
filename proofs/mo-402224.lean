import OMAStatements.S_mo_402224
import Mathlib

namespace OMA402224

open Function

/-- First coordinates of the six roots of A2, listed around the hexagon. -/
def a : Fin 6 → ℤ := ![1, 1, 0, -1, -1, 0]

/-- Second coordinates of the six roots of A2, listed around the hexagon. -/
def b : Fin 6 → ℤ := ![0, 1, 1, 0, -1, -1]

/-- The Cartan integers. -/
def c (i j : Fin 6) : ℤ := 2 * a i * a j - a i * b j - b i * a j + 2 * b i * b j

/-- The invariant form with Gram matrix the Cartan matrix of A2. -/
def form : (ℚ × ℚ) →ₗ[ℚ] (ℚ × ℚ) →ₗ[ℚ] ℚ :=
  LinearMap.mk₂ ℚ (fun x y => 2 * x.1 * y.1 - x.1 * y.2 - x.2 * y.1 + 2 * x.2 * y.2)
    (by intro x x' y; simp; ring) (by intro r x y; simp; ring)
    (by intro x y y'; simp; ring) (by intro r x y; simp; ring)

lemma form_apply (x y : ℚ × ℚ) :
    form x y = 2 * x.1 * y.1 - x.1 * y.2 - x.2 * y.1 + 2 * x.2 * y.2 := rfl

lemma form_inj : Injective form := by
  rw [injective_iff_map_eq_zero]
  intro x hx
  have h1 := LinearMap.congr_fun hx (1, 0)
  have h2 := LinearMap.congr_fun hx (0, 1)
  simp only [form_apply, LinearMap.zero_apply] at h1 h2
  ext
  · simp only [Prod.fst_zero]; linarith
  · simp only [Prod.snd_zero]; linarith

lemma form_flip : form.flip = form :=
  LinearMap.ext₂ fun x y => by simp only [LinearMap.flip_apply, form_apply]; ring

instance : form.IsPerfPair :=
  LinearMap.IsPerfPair.of_injective form_inj (by rw [form_flip]; exact form_inj)

/-- The six roots. -/
def r (i : Fin 6) : ℚ × ℚ := ((a i : ℚ), (b i : ℚ))

lemma key_inj : ∀ i j : Fin 6, a i = a j → b i = b j → i = j := by decide

lemma r_inj : Injective r := by
  intro i j h
  have h1 : a i = a j := by
    have h' := congrArg Prod.fst h
    simp only [r] at h'
    exact_mod_cast h'
  have h2 : b i = b j := by
    have h' := congrArg Prod.snd h
    simp only [r] at h'
    exact_mod_cast h'
  exact key_inj i j h1 h2

lemma form_r (i j : Fin 6) : form (r i) (r j) = (c i j : ℚ) := by
  simp only [form_apply, r, c]; push_cast; ring

lemma key_invol : ∀ i j : Fin 6, 2 * i + 3 - (2 * i + 3 - j) = j := by decide

/-- The permutation of the roots induced by the reflection in the root `i`. -/
def s (i : Fin 6) : Equiv.Perm (Fin 6) :=
  Function.Involutive.toPerm (fun j => 2 * i + 3 - j) (key_invol i)

lemma key_invol' : ∀ j : Fin 6, j + 3 + 3 = j := by decide

/-- The permutation of the roots induced by negation. -/
def negP : Equiv.Perm (Fin 6) := Function.Involutive.toPerm (fun j => j + 3) key_invol'

lemma key_two : ∀ i : Fin 6, c i i = 2 := by decide

lemma key_refl : ∀ i j : Fin 6,
    a j - c j i * a i = a (2 * i + 3 - j) ∧ b j - c j i * b i = b (2 * i + 3 - j) := by decide

lemma key_corefl : ∀ i j : Fin 6,
    a j - c i j * a i = a (2 * i + 3 - j) ∧ b j - c i j * b i = b (2 * i + 3 - j) := by decide

/-- The root system A2 over the rationals. -/
noncomputable def P : RootPairing (Fin 6) ℚ (ℚ × ℚ) (ℚ × ℚ) where
  toLinearMap := form
  root := ⟨r, r_inj⟩
  coroot := ⟨r, r_inj⟩
  root_coroot_two i := by
    change form (r i) (r i) = 2
    rw [form_r]; exact_mod_cast key_two i
  reflectionPerm := s
  reflectionPerm_root i j := by
    change r j - form (r j) (r i) • r i = r (2 * i + 3 - j)
    rw [form_r]
    obtain ⟨h1, h2⟩ := key_refl i j
    ext
    · simp only [r, Prod.fst_sub, Prod.smul_fst, smul_eq_mul]; exact_mod_cast h1
    · simp only [r, Prod.snd_sub, Prod.smul_snd, smul_eq_mul]; exact_mod_cast h2
  reflectionPerm_coroot i j := by
    change r j - form (r i) (r j) • r i = r (2 * i + 3 - j)
    rw [form_r]
    obtain ⟨h1, h2⟩ := key_corefl i j
    ext
    · simp only [r, Prod.fst_sub, Prod.smul_fst, smul_eq_mul]; exact_mod_cast h1
    · simp only [r, Prod.snd_sub, Prod.smul_snd, smul_eq_mul]; exact_mod_cast h2

lemma span_r : Submodule.span ℚ (Set.range r) = ⊤ := by
  rw [Submodule.eq_top_iff']
  intro v
  have h0 : r 0 ∈ Submodule.span ℚ (Set.range r) := Submodule.subset_span ⟨0, rfl⟩
  have h2 : r 2 ∈ Submodule.span ℚ (Set.range r) := Submodule.subset_span ⟨2, rfl⟩
  have hv : v = v.1 • r 0 + v.2 • r 2 := by
    ext <;> simp [r, a, b]
  rw [hv]
  exact add_mem (Submodule.smul_mem _ _ h0) (Submodule.smul_mem _ _ h2)

instance : P.IsRootSystem := ⟨span_r, span_r⟩

instance : P.IsCrystallographic := ⟨fun i j => ⟨c i j, by
  change algebraMap ℤ ℚ (c i j) = form (r i) (r j)
  rw [form_r]; simp⟩⟩

lemma indep_of_det (x y : ℚ × ℚ) (h : x.1 * y.2 - x.2 * y.1 ≠ 0) :
    LinearIndependent ℚ ![x, y] := by
  rw [LinearIndependent.pair_iff]
  intro s t hst
  have h1 : s * x.1 + t * y.1 = 0 := by simpa using congrArg Prod.fst hst
  have h2 : s * x.2 + t * y.2 = 0 := by simpa using congrArg Prod.snd hst
  constructor
  · have : s * (x.1 * y.2 - x.2 * y.1) = 0 := by linear_combination y.2 * h1 - y.1 * h2
    exact (mul_eq_zero.mp this).resolve_right h
  · have : t * (x.1 * y.2 - x.2 * y.1) = 0 := by linear_combination x.1 * h2 - x.2 * h1
    exact (mul_eq_zero.mp this).resolve_right h

lemma key_red : ∀ i j : Fin 6, j = i ∨ j = i + 3 ∨ a i * b j - b i * a j ≠ 0 := by decide

lemma key_neg : ∀ i : Fin 6, a (i + 3) = - a i ∧ b (i + 3) = - b i := by decide

lemma r_neg (i : Fin 6) : r (i + 3) = - r i := by
  obtain ⟨h1, h2⟩ := key_neg i
  ext <;> simp [r, h1, h2]

instance : P.IsReduced := ⟨fun i j h => by
  change ¬ LinearIndependent ℚ ![r i, r j] at h
  change r i = r j ∨ r i = - r j
  rcases key_red i j with rfl | rfl | hd
  · exact Or.inl rfl
  · right
    rw [r_neg, neg_neg]
  · exact absurd (indep_of_det _ _ (by simp only [r]; exact_mod_cast hd)) h⟩

lemma indep_r : LinearIndepOn ℚ r (({0, 2} : Finset (Fin 6)) : Set (Fin 6)) := by
  rw [Finset.coe_insert, Finset.coe_singleton, LinearIndepOn.pair_iff _ (by decide)]
  intro s t hst
  have h1 := congrArg Prod.fst hst
  have h2 := congrArg Prod.snd hst
  simp [r, a, b] at h1 h2
  exact ⟨h1, h2⟩

lemma mem_or_neg (i : Fin 6) :
    r i ∈ AddSubmonoid.closure (r '' (({0, 2} : Finset (Fin 6)) : Set (Fin 6))) ∨
      - r i ∈ AddSubmonoid.closure (r '' (({0, 2} : Finset (Fin 6)) : Set (Fin 6))) := by
  have h0 : r 0 ∈ AddSubmonoid.closure (r '' (({0, 2} : Finset (Fin 6)) : Set (Fin 6))) :=
    AddSubmonoid.subset_closure ⟨0, by simp, rfl⟩
  have h2 : r 2 ∈ AddSubmonoid.closure (r '' (({0, 2} : Finset (Fin 6)) : Set (Fin 6))) :=
    AddSubmonoid.subset_closure ⟨2, by simp, rfl⟩
  have h1 : r 1 ∈ AddSubmonoid.closure (r '' (({0, 2} : Finset (Fin 6)) : Set (Fin 6))) := by
    have : r 1 = r 0 + r 2 := by ext <;> simp [r, a, b]
    rw [this]; exact add_mem h0 h2
  have n3 : - r 3 = r 0 := by ext <;> simp [r, a, b]
  have n4 : - r 4 = r 1 := by ext <;> simp [r, a, b]
  have n5 : - r 5 = r 2 := by ext <;> simp [r, a, b]
  fin_cases i
  · exact Or.inl h0
  · exact Or.inl h1
  · exact Or.inl h2
  · exact Or.inr (n3 ▸ h0)
  · exact Or.inr (n4 ▸ h1)
  · exact Or.inr (n5 ▸ h2)

/-- The standard base of A2. -/
noncomputable def base : P.Base where
  support := {0, 2}
  linearIndepOn_root := indep_r
  linearIndepOn_coroot := indep_r
  root_mem_or_neg_mem := mem_or_neg
  coroot_mem_or_neg_mem := mem_or_neg

/-- The automorphism minus one of A2. -/
noncomputable def τ : P.Aut where
  weightMap := -LinearMap.id
  coweightMap := -LinearMap.id
  indexEquiv := negP
  weight_coweight_transpose := by
    refine LinearMap.ext fun x => LinearMap.ext fun y => ?_
    simp
  root_weightMap := by
    funext i
    change - r i = r (i + 3)
    rw [r_neg]
  coroot_coweightMap := by
    funext i
    change - r i = r (i + 3)
    rw [r_neg]
  bijective_weightMap := Function.Involutive.bijective fun x => by simp
  bijective_coweightMap := Function.Involutive.bijective fun x => by simp

lemma τ_sq : τ ^ 2 = 1 := by
  rw [sq]
  refine RootPairing.Equiv.ext ?_ ?_ ?_
  · change (-LinearMap.id : (ℚ × ℚ) →ₗ[ℚ] ℚ × ℚ) ∘ₗ (-LinearMap.id) = LinearMap.id
    refine LinearMap.ext fun x => ?_
    simp
  · change (-LinearMap.id : (ℚ × ℚ) →ₗ[ℚ] ℚ × ℚ) ∘ₗ (-LinearMap.id) = LinearMap.id
    refine LinearMap.ext fun x => ?_
    simp
  · refine Equiv.ext fun j => ?_
    change j + 3 + 3 = j
    exact key_invol' j

/-- The longest element of the Weyl group, the reflection in the highest root. -/
noncomputable def w : P.weylGroup := ⟨RootPairing.Equiv.reflection P 1, P.reflection_mem_weylGroup 1⟩

lemma key_supp : Finset.map (negP.trans (s 1)).toEmbedding ({0, 2} : Finset (Fin 6)) = {0, 2} := by
  decide

lemma hsupp : base.support.map ((w.val * τ).indexEquiv.toEmbedding) = base.support := key_supp

lemma key_orbit : ∀ i ∈ ({0, 2} : Finset (Fin 6)), ∀ j ∈ ({0, 2} : Finset (Fin 6)),
    ({i, s 1 (negP i)} : Finset (Fin 6)) = {j, s 1 (negP j)} := by decide

lemma orbit_subsingleton :
    Subsingleton (OMA.S_mo_402224.Orbit P base (w.val * τ).indexEquiv) := by
  constructor
  rintro ⟨_, ⟨⟨i, hi⟩, rfl⟩⟩ ⟨_, ⟨⟨j, hj⟩, rfl⟩⟩
  apply Subtype.ext
  exact key_orbit i hi j hj

lemma coxeter_comm {B : Type*} [Subsingleton B] (M : CoxeterMatrix B) (x y : M.Group) :
    x * y = y * x := by
  have h1 : ∀ (i : B) (z : M.Group), Commute (M.toCoxeterSystem.simple i) z := by
    intro i z
    refine M.toCoxeterSystem.simple_induction
      (p := fun z => Commute (M.toCoxeterSystem.simple i) z) z (fun j => ?_)
      (Commute.one_right _) (fun _ _ h h' => h.mul_right h')
    rw [Subsingleton.elim j i]
  exact M.toCoxeterSystem.simple_induction (p := fun z => Commute z y) x (fun i => h1 i y)
    (Commute.one_left _) (fun _ _ h h' => h.mul_left h')

lemma key_cent : ∀ i : Fin 6, ∀ j : Fin 6, negP (s i j) = s i (negP j) := by decide

lemma s_mem (i : Fin 6) : s i ∈ OMA.S_mo_402224.fixedWeylGroup P τ := by
  refine Subgroup.mem_inf.mpr ⟨⟨⟨_, P.reflection_mem_weylGroup i⟩, rfl⟩, ?_⟩
  rw [Subgroup.mem_centralizer_iff]
  intro g hg
  rw [Set.mem_singleton_iff] at hg
  subst hg
  exact Equiv.ext fun j => key_cent i j

lemma key_noncomm : s 0 (s 2 0) ≠ s 2 (s 0 0) := by decide

end OMA402224

open OMA402224

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_402224.main) := by
  intro h
  obtain ⟨e⟩ := h (Fin 6) (ℚ × ℚ) (ℚ × ℚ) P base τ τ_sq w hsupp
  have := orbit_subsingleton
  have hcomm := coxeter_comm _ (e ⟨s 0, s_mem 0⟩) (e ⟨s 2, s_mem 2⟩)
  rw [← map_mul, ← map_mul] at hcomm
  have h3 : s 0 * s 2 = s 2 * s 0 := congrArg Subtype.val (e.injective hcomm)
  exact key_noncomm (congrArg (fun p : Equiv.Perm (Fin 6) => p 0) h3)
