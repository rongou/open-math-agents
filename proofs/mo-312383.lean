import OMAStatements.S_mo_312383
import Mathlib.Algebra.Category.Grp.FilteredColimits

-- Crux. For every type I : Type with a Finite I instance, every n : ℕ,
-- and every degree n + 1 chain x in the integral coinvariant bar complex
-- of I → FreeGroup ℕ, if the differential of x is zero, there exists a
-- degree n + 2 chain y in the same complex whose differential equals the
-- image of x under the coordinatewise transition induced by a ↦ [a+1,0].

open CategoryTheory OMA.S_mo_312383
open Set Topology

universe u


universe v w

namespace StageChains

abbrev L (X : Type*) := X →₀ ℤ

noncomputable def basis {X : Type*} (x : X) : L X := Finsupp.single x 1

theorem ext_basis {X M : Type*} [AddCommMonoid M] [Module ℤ M]
    {f g : L X →ₗ[ℤ] M} (h : ∀ x, f (basis x) = g (basis x)) : f = g := by
  apply Finsupp.lhom_ext
  intro x n
  have hs : Finsupp.single x n = n • basis x := by simp [basis, Finsupp.smul_single]
  rw [hs, map_smul, map_smul, h x]

noncomputable def relabel {X Y : Type*} (f : X → Y) : L X →ₗ[ℤ] L Y :=
  Finsupp.lmapDomain ℤ ℤ f

@[simp] theorem relabel_basis {X Y : Type*} (f : X → Y) (x : X) :
    relabel f (basis x) = basis (f x) := by
  simp [relabel, basis, Finsupp.lmapDomain_apply]

noncomputable def augmentation {X : Type*} : L X →ₗ[ℤ] ℤ :=
  Finsupp.linearCombination ℤ (fun _ => 1)

@[simp] theorem augmentation_basis {X : Type*} (x : X) : augmentation (basis x) = 1 := by
  simp [augmentation, basis]

section Equivariance

variable {G : Type u} {H : Type v} {J : Type w} [Group G] [Group H] [Group J]
variable {X Y Z : Type*}

noncomputable def tr (g : G) : L (G × X) →ₗ[ℤ] L (G × X) :=
  relabel (fun p => (g * p.1, p.2))

@[simp] theorem tr_basis (g : G) (p : G × X) :
    tr g (basis p) = basis (g * p.1, p.2) := relabel_basis _ _

@[simp] theorem tr_one (x : L (G × X)) : tr (1 : G) x = x := by
  have h : tr (1 : G) = (LinearMap.id : L (G × X) →ₗ[ℤ] L (G × X)) := by
    apply ext_basis
    intro p
    simp
  exact congrArg (fun (f : L (G × X) →ₗ[ℤ] L (G × X)) => f x) h

theorem tr_mul (g h : G) (x : L (G × X)) : tr (g * h) x = tr g (tr h x) := by
  have he : tr (g * h) = (tr g : L (G × X) →ₗ[ℤ] L (G × X)).comp (tr h) := by
    apply ext_basis
    intro p
    simp [mul_assoc]
  exact congrArg (fun (f : L (G × X) →ₗ[ℤ] L (G × X)) => f x) he

@[simp] theorem aug_tr (g : G) (x : L (G × X)) :
    augmentation (tr g x) = augmentation x := by
  have h : augmentation.comp (tr g) = (augmentation : L (G × X) →ₗ[ℤ] ℤ) := by
    apply ext_basis
    intro p
    simp
  exact congrArg (fun (f : L (G × X) →ₗ[ℤ] ℤ) => f x) h

def Equivariant (f : G →* H) (F : L (G × X) →ₗ[ℤ] L (H × Y)) : Prop :=
  ∀ g x, F (tr g x) = tr (f g) (F x)

theorem Equivariant.comp {f : G →* H} {g : H →* J}
    {F : L (G × X) →ₗ[ℤ] L (H × Y)} {M : L (H × Y) →ₗ[ℤ] L (J × Z)}
    (hM : Equivariant g M) (hF : Equivariant f F) :
    Equivariant (g.comp f) (M.comp F) :=
  fun a x => by
    change M (F (tr a x)) = tr (g (f a)) (M (F x))
    rw [hF a x, hM (f a) (F x)]

theorem Equivariant.sub {f : G →* H}
    {F M : L (G × X) →ₗ[ℤ] L (H × Y)}
    (hF : Equivariant f F) (hM : Equivariant f M) :
    Equivariant f (F - M) :=
  fun g x => by
    change F (tr g x) - M (tr g x) = tr (f g) (F x - M x)
    rw [hF g x, hM g x, map_sub]

noncomputable def extend (f : G →* H) (F : X → L (H × Y)) :
    L (G × X) →ₗ[ℤ] L (H × Y) :=
  Finsupp.linearCombination ℤ (fun (g, x) => tr (f g) (F x))

@[simp] theorem extend_basis (f : G →* H) (F : X → L (H × Y)) (p : G × X) :
    extend f F (basis p) = tr (f p.1) (F p.2) := by
  simp [extend, basis]

theorem extend_equivariant (f : G →* H) (F : X → L (H × Y)) :
    Equivariant f (extend f F) := by
  intro g x
  have h : (extend f F).comp (tr g) = (tr (f g)).comp (extend f F) := by
    apply ext_basis
    intro p
    simp [tr_mul]
  exact congrArg (fun (k : L (G × X) →ₗ[ℤ] L (H × Y)) => k x) h

theorem equivariant_ext {f : G →* H} {F M : L (G × X) →ₗ[ℤ] L (H × Y)}
    (hF : Equivariant f F) (hM : Equivariant f M)
    (h : ∀ x, F (basis (1, x)) = M (basis (1, x))) : F = M := by
  apply ext_basis
  rintro ⟨g, x⟩
  have hg : basis (g, x) = tr g (basis (1, x)) := by simp
  rw [hg, hF, hM, h]

noncomputable def orbit : L (G × X) →ₗ[ℤ] L X := relabel Prod.snd

noncomputable def reps : L X →ₗ[ℤ] L (G × X) := relabel (fun x => (1, x))

@[simp] theorem orbit_reps (x : L X) : orbit (reps (G := G) x) = x := by
  have h : orbit.comp (reps (G := G)) = (LinearMap.id : L X →ₗ[ℤ] L X) := by
    apply ext_basis
    intro p
    simp [orbit, reps]
  exact congrArg (fun (k : L X →ₗ[ℤ] L X) => k x) h

@[simp] theorem orbit_tr (g : G) (x : L (G × X)) : orbit (tr g x) = orbit x := by
  have h : orbit.comp (tr g) = (orbit : L (G × X) →ₗ[ℤ] L X) := by
    apply ext_basis
    intro p
    simp [orbit]
  exact congrArg (fun (k : L (G × X) →ₗ[ℤ] L X) => k x) h

noncomputable def descend (F : L (G × X) →ₗ[ℤ] L (H × Y)) : L X →ₗ[ℤ] L Y :=
  orbit.comp (F.comp reps)

theorem descend_orbit {f : G →* H} {F : L (G × X) →ₗ[ℤ] L (H × Y)}
    (hf : Equivariant f F) (x : L (G × X)) : descend F (orbit x) = orbit (F x) := by
  have h : (descend F).comp orbit = orbit.comp F := by
    apply ext_basis
    rintro ⟨g, y⟩
    have hg : basis (g, y) = tr g (basis (1, y)) := by simp
    calc
      (descend F).comp orbit (basis (g, y)) = orbit (F (basis (1, y))) := by simp [descend, orbit, reps]
      _ = orbit (F (basis (g, y))) := by rw [hg, hf, orbit_tr]
  exact congrArg (fun (k : L (G × X) →ₗ[ℤ] L Y) => k x) h

end Equivariance
end StageChains

namespace StageChains

structure Complex (G : Type u) [Group G] where
  Q : ℕ → Type v
  d (n : ℕ) : L (G × Q (n + 1)) →ₗ[ℤ] L (G × Q n)
  d_eqv (n : ℕ) : Equivariant (MonoidHom.id G) (d n)
  aug_d (x : L (G × Q 1)) : augmentation (d 0 x) = 0
  dd (n : ℕ) (x : L (G × Q (n + 2))) : d n (d (n + 1) x) = 0

structure Res {G : Type u} [Group G] (C : Complex.{u,v} G) : Prop where
  aug : ∃ x : L (G × C.Q 0), augmentation x = 1
  zero : ∀ x : L (G × C.Q 0), augmentation x = 0 → ∃ y, C.d 0 y = x
  pos : ∀ (n : ℕ) (x : L (G × C.Q (n + 1))), C.d n x = 0 → ∃ y, C.d (n + 1) y = x

variable {G : Type u} {H : Type v} {J : Type w} [Group G] [Group H] [Group J]

structure Map (φ : G →* H) (C : Complex G) (D : Complex H) where
  f (n : ℕ) : L (G × C.Q n) →ₗ[ℤ] L (H × D.Q n)
  eqv (n : ℕ) : Equivariant φ (f n)
  aug (x : L (G × C.Q 0)) : augmentation (f 0 x) = augmentation x
  comm (n : ℕ) (x : L (G × C.Q (n + 1))) : D.d n (f (n + 1) x) = f n (C.d n x)

-- The second parameter tracks the group map independently of the linear maps.
noncomputable def Map.comp {f : G →* H} {g : H →* J} {C : Complex G} {D : Complex H} {E : Complex J}
    (M : Map f C D) (N : Map g D E) : Map (g.comp f) C E where
  f n := (N.f n).comp (M.f n)
  eqv n := (N.eqv n).comp (M.eqv n)
  aug x := (N.aug _).trans (M.aug _)
  comm n x := by simp only [LinearMap.comp_apply, N.comm, M.comm]

noncomputable def preimageOrZero {M N : Type*} [Zero M] (f : M → N) (x : N) : M := by
  classical
  exact if h : ∃ y, f y = x then Classical.choose h else 0

theorem preimageOrZero_eq {M N : Type*} [Zero M] {f : M → N} {x : N}
    (h : ∃ y, f y = x) : f (preimageOrZero f x) = x := by
  classical
  rw [preimageOrZero, dif_pos h]
  exact Classical.choose_spec h

noncomputable def comparisonAt (f : G →* H) (C : Complex G) (D : Complex H)
    (n : ℕ) : L (G × C.Q n) →ₗ[ℤ] L (H × D.Q n) :=
  match n with
  | 0 => extend f (fun _ => preimageOrZero augmentation (1 : ℤ))
  | n + 1 => extend f (fun x => preimageOrZero (D.d n)
      (comparisonAt f C D n (C.d n (basis (1, x)))))

theorem comparisonAt_eqv (f : G →* H) (C : Complex G) (D : Complex H) (n : ℕ) :
    Equivariant f (comparisonAt f C D n) := by
  cases n <;> exact extend_equivariant f _

theorem comparisonAt_aug (f : G →* H) (C : Complex G) (D : Complex H) (h : Res D)
    (x : L (G × C.Q 0)) : augmentation (comparisonAt f C D 0 x) = augmentation x := by
  have he : augmentation.comp (comparisonAt f C D 0) = augmentation := by
    apply ext_basis
    intro p
    simp [comparisonAt, preimageOrZero_eq h.aug]
  exact congrArg (fun (k : L (G × C.Q 0) →ₗ[ℤ] ℤ) => k x) he

set_option maxHeartbeats 650000 in
theorem comparisonAt_comm (f : G →* H) (C : Complex G) (D : Complex H) (h : Res D)
    (n : ℕ) (x : L (G × C.Q (n + 1))) :
    D.d n (comparisonAt f C D (n + 1) x) = comparisonAt f C D n (C.d n x) := by
  induction n with
  | zero =>
    have he : (D.d 0).comp (comparisonAt f C D 1) = (comparisonAt f C D 0).comp (C.d 0) := by
      apply equivariant_ext ((D.d_eqv 0).comp (comparisonAt_eqv f C D 1))
        ((comparisonAt_eqv f C D 0).comp (C.d_eqv 0))
      intro y
      simp only [LinearMap.comp_apply, comparisonAt, extend_basis, map_one, tr_one]
      exact preimageOrZero_eq (h.zero _ (by
        change augmentation (comparisonAt f C D 0 (C.d 0 (basis (1, y)))) = 0
        rw [comparisonAt_aug f C D h, C.aug_d]))
    exact congrArg (fun (k : L (G × C.Q 1) →ₗ[ℤ] L (H × D.Q 0)) => k x) he
  | succ n ih =>
    have he : (D.d (n + 1)).comp (comparisonAt f C D (n + 2)) =
        (comparisonAt f C D (n + 1)).comp (C.d (n + 1)) := by
      apply equivariant_ext ((D.d_eqv (n + 1)).comp (comparisonAt_eqv f C D (n + 2)))
        ((comparisonAt_eqv f C D (n + 1)).comp (C.d_eqv (n + 1)))
      intro y
      change D.d (n + 1) (extend f (fun z : C.Q (n + 2) =>
        preimageOrZero (D.d (n + 1)) (comparisonAt f C D (n + 1) (C.d (n + 1) (basis (1, z)))))
        (basis (1, y))) =
        comparisonAt f C D (n + 1) (C.d (n + 1) (basis (1, y)))
      rw [extend_basis, map_one, tr_one]
      have hz : D.d n (comparisonAt f C D (n + 1) (C.d (n + 1) (basis (1, y)))) = 0 := by
        rw [ih, C.dd, map_zero]
      exact preimageOrZero_eq (h.pos n _ hz)
    exact congrArg (fun (k : L (G × C.Q (n + 2)) →ₗ[ℤ] L (H × D.Q (n + 1))) => k x) he

noncomputable def comparison (f : G →* H) (C : Complex G) (D : Complex H) (h : Res D) :
    Map f C D where
  f := comparisonAt f C D
  eqv := comparisonAt_eqv f C D
  aug := comparisonAt_aug f C D h
  comm := comparisonAt_comm f C D h

variable {g : G →* H} {C : Complex G} {D : Complex H} (F M : Map g C D)

noncomputable def homotopyAt (n : ℕ) : L (G × C.Q n) →ₗ[ℤ] L (H × D.Q (n + 1)) :=
  match n with
  | 0 => extend g (fun y =>
      preimageOrZero (D.d 0) ((F.f 0 - M.f 0) (basis (1, y))))
  | n + 1 => extend g (fun y =>
      preimageOrZero (D.d (n + 1))
        (((F.f (n + 1) - M.f (n + 1)) - (homotopyAt n).comp (C.d n)) (basis (1, y))))

theorem homotopyAt_eqv (n : ℕ) : Equivariant g (homotopyAt F M n) := by
  cases n <;> exact extend_equivariant g _

theorem homotopyAt_zero (h : Res D) (x : L (G × C.Q 0)) :
    D.d 0 (homotopyAt F M 0 x) = (F.f 0 - M.f 0) x := by
  have he : (D.d 0).comp (homotopyAt F M 0) = F.f 0 - M.f 0 := by
    apply equivariant_ext ((D.d_eqv 0).comp (homotopyAt_eqv F M 0)) ((F.eqv 0).sub (M.eqv 0))
    intro y
    simp only [LinearMap.comp_apply, homotopyAt, extend_basis, map_one, tr_one]
    exact preimageOrZero_eq (h.zero _ (by simp [F.aug, M.aug]))
  exact congrArg (fun (k : L (G × C.Q 0) →ₗ[ℤ] L (H × D.Q 0)) => k x) he

theorem homotopyAt_pos (h : Res D) (n : ℕ) (x : L (G × C.Q (n + 1))) :
    D.d (n + 1) (homotopyAt F M (n + 1) x) =
      ((F.f (n + 1) - M.f (n + 1)) - (homotopyAt F M n).comp (C.d n)) x := by
  have hstep (n : ℕ) (hpre : ∀ x : L (G × C.Q (n + 1)),
      D.d n (homotopyAt F M n (C.d n x)) = (F.f n - M.f n) (C.d n x)) :
      ∀ x : L (G × C.Q (n + 1)), D.d (n + 1) (homotopyAt F M (n + 1) x) =
        ((F.f (n + 1) - M.f (n + 1)) - (homotopyAt F M n).comp (C.d n)) x := by
    have he : (D.d (n + 1)).comp (homotopyAt F M (n + 1)) =
        (F.f (n + 1) - M.f (n + 1)) - (homotopyAt F M n).comp (C.d n) := by
      apply equivariant_ext ((D.d_eqv (n + 1)).comp (homotopyAt_eqv F M (n + 1)))
        (((F.eqv (n + 1)).sub (M.eqv (n + 1))).sub ((homotopyAt_eqv F M n).comp (C.d_eqv n)))
      intro y
      change D.d (n + 1) (extend g _ (basis (1, y))) = _
      rw [extend_basis, map_one, tr_one]
      exact preimageOrZero_eq (h.pos n _ (by
        simp only [LinearMap.sub_apply, LinearMap.comp_apply, map_sub, F.comm, M.comm, hpre, sub_self]))
    exact fun x => congrArg (fun (k : L (G × C.Q (n + 1)) →ₗ[ℤ] L (H × D.Q (n + 1))) => k x) he
  induction n with
  | zero => exact hstep 0 (fun x => homotopyAt_zero F M h (C.d 0 x)) x
  | succ n ih =>
    apply hstep (n + 1) (fun y => ?_) x
    simp only [ih, LinearMap.sub_apply, LinearMap.comp_apply, C.dd, map_zero, sub_zero]

theorem same_on_orbit_cycles (h : Res D) (n : ℕ) (x : L (C.Q (n + 1)))
    (hx : descend (C.d n) x = 0) :
    descend (F.f (n + 1)) x - descend (M.f (n + 1)) x =
      descend (D.d (n + 1)) (descend (homotopyAt F M (n + 1)) x) := by
  let y : L (G × C.Q (n + 1)) := reps x
  have hy : orbit y = x := orbit_reps x
  have hz : orbit (C.d n y) = 0 := by
    rw [← descend_orbit (C.d_eqv n), hy, hx]
  rw [← hy, descend_orbit (F.eqv _), descend_orbit (M.eqv _),
    descend_orbit (homotopyAt_eqv F M _), descend_orbit (D.d_eqv _), homotopyAt_pos F M h]
  simp only [LinearMap.sub_apply, LinearMap.comp_apply, map_sub]
  rw [← descend_orbit (homotopyAt_eqv F M n), hz, map_zero, sub_zero]

end StageChains
namespace StageChains.Bar

variable {G H : Type*} [Group G] [Group H]

abbrev T (G : Type*) (n : ℕ) := Fin (n + 1) → G
abbrev Q (G : Type*) (n : ℕ) := Fin n → G

def tuples (G : Type*) [Group G] (n : ℕ) : (G × Q G n) ≃ T G n where
  toFun p := Fin.cons p.1 (fun i => p.1 * p.2 i)
  invFun s := (s 0, fun i => (s 0)⁻¹ * s i.succ)
  left_inv p := by
    rcases p with ⟨g, x⟩
    simp
  right_inv s := by
    funext i
    refine Fin.cases ?_ (fun j => ?_) i
    · simp
    · simp

noncomputable def coords (G : Type*) [Group G] (n : ℕ) :
    L (G × Q G n) ≃ₗ[ℤ] L (T G n) :=
  Finsupp.domLCongr (tuples G n)

@[simp] theorem coords_basis (p : G × Q G n) :
    coords G n (basis p) = basis (tuples G n p) := by
  simp [coords, basis]

@[simp] theorem coords_inv_basis (s : T G n) :
    (coords G n).symm (basis s) = basis ((tuples G n).symm s) := by
  apply (coords G n).injective
  simp

noncomputable def d (G : Type*) (n : ℕ) : L (T G (n + 1)) →ₗ[ℤ] L (T G n) :=
  Finsupp.linearCombination ℤ (fun s => ∑ i : Fin (n + 2),
    (-1 : ℤ) ^ i.val • basis (s ∘ i.succAbove))

@[simp] theorem d_basis (s : T G (n + 1)) :
    d G n (basis s) = ∑ i : Fin (n + 2), (-1 : ℤ) ^ i.val • basis (s ∘ i.succAbove) := by
  simp [d, basis]

theorem aug_d (x : L (T G 1)) : augmentation (d G 0 x) = 0 := by
  have h : augmentation.comp (d G 0) = 0 := by
    apply ext_basis
    intro s
    simp [Fin.sum_univ_two]
  exact congrArg (fun (f : L (T G 1) →ₗ[ℤ] ℤ) => f x) h

noncomputable def cone (G : Type*) [Group G] (n : ℕ) :
    L (T G n) →ₗ[ℤ] L (T G (n + 1)) := relabel (fun s : T G n => (Fin.cons (α := fun _ : Fin (n + 2) => G) 1 s : T G (n + 1)))

theorem cone_zero (x : L (T G 0)) :
    d G 0 (cone G 0 x) = x - augmentation x • basis (fun _ => (1 : G)) := by
  have h : (d G 0).comp (cone G 0) =
      LinearMap.id - (LinearMap.toSpanSingleton ℤ _ (basis (fun _ : Fin 1 => (1 : G)))).comp augmentation := by
    apply ext_basis
    intro s
    have h₁ : Fin.cons (1 : G) s ∘ (1 : Fin 2).succAbove = fun _ => 1 := by
      funext i
      fin_cases i
      rfl
    simp [cone, Fin.sum_univ_two, h₁, sub_eq_add_neg]
  exact congrArg (fun (f : L (T G 0) →ₗ[ℤ] L (T G 0)) => f x) h

theorem cone_pos (n : ℕ) (x : L (T G (n + 1))) :
    d G (n + 1) (cone G (n + 1) x) = x - cone G n (d G n x) := by
  have h : (d G (n + 1)).comp (cone G (n + 1)) =
      LinearMap.id - (cone G n).comp (d G n) := by
    apply ext_basis
    intro s
    simp only [LinearMap.comp_apply, cone, relabel_basis, d_basis, map_sum, map_smul,
      LinearMap.sub_apply, LinearMap.id_apply]
    conv_lhs => rw [Fin.sum_univ_succ]
    have h₀ : Fin.cons (1 : G) s ∘ (0 : Fin (n + 3)).succAbove = s := by ext i; simp
    rw [h₀]
    simp only [Fin.val_zero, pow_zero, one_smul, Fin.val_succ, pow_succ, mul_neg_one, neg_smul,
      Finset.sum_neg_distrib, sub_eq_add_neg]
    congr 2
    apply Finset.sum_congr rfl
    intro i _
    congr 2
    exact Fin.cons_comp_succ_succAbove _ _ _
  exact congrArg (fun (f : L (T G (n + 1)) →ₗ[ℤ] L (T G (n + 1))) => f x) h

theorem d_naturality {A B : Type*} [Group A] [Group B] (f : A → B) (n : ℕ) (x : L (T A (n + 1))) :
    d B n (relabel (fun s : T A (n + 1) => f ∘ s) x) =
      relabel (fun s : T A n => f ∘ s) (d A n x) := by
  have h : (d B n).comp (relabel (fun s : T A (n + 1) => f ∘ s)) =
      (relabel (fun s : T A n => f ∘ s)).comp (d A n) := by
    apply ext_basis
    intro s
    change d B n (relabel _ (basis s)) = relabel _ (d A n (basis s))
    rw [relabel_basis, d_basis, d_basis, map_sum]
    simp only [map_smul, relabel_basis]
    rfl
  exact congrArg (fun (m : L (T A (n + 1)) →ₗ[ℤ] L (T B n)) => m x) h

theorem dd_cone (n : ℕ) (h : ∀ x, d G n (d G (n + 1) x) = 0)
    (x : L (T G (n + 2))) :
    d G (n + 1) (d G (n + 2) (cone G (n + 2) x)) = 0 := by
  rw [cone_pos, map_sub, cone_pos, h, map_zero, sub_zero, sub_self]

theorem dd (n : ℕ) (x : L (T G (n + 2))) :
    d G n (d G (n + 1) x) = 0 := by
  induction n with
  | zero =>
    have h : (d G 0).comp (d G 1) = 0 := by
      apply ext_basis
      intro s
      let t : T G 1 := fun i => (s 0)⁻¹ * s i.succ
      have ht : (fun i => s 0 * Fin.cons (α := fun _ => G) 1 t i) = s := by
        funext i
        refine Fin.cases ?_ (fun j => ?_) i <;> simp [t]
      change d G 0 (d G 1 (basis s)) = 0
      rw [← ht, ← show relabel (fun r : T G 2 => (s 0 * ·) ∘ r) (cone G 1 (basis t)) =
        basis (fun i => s 0 * Fin.cons (α := fun _ => G) 1 t i) by simp [cone]; rfl]
      rw [d_naturality, d_naturality, cone_pos, map_sub, cone_zero, aug_d, zero_smul,
        sub_zero, sub_self, map_zero]
    exact congrArg (fun (m : L (T G 2) →ₗ[ℤ] L (T G 0)) => m x) h
  | succ n ih =>
    have h : (d G (n + 1)).comp (d G (n + 2)) = 0 := by
      apply ext_basis
      intro s
      let t : T G (n + 2) := fun i => (s 0)⁻¹ * s i.succ
      have ht : (fun i => s 0 * Fin.cons (α := fun _ => G) 1 t i) = s := by
        funext i
        refine Fin.cases ?_ (fun j => ?_) i <;> simp [t]
      change d G (n + 1) (d G (n + 2) (basis s)) = 0
      rw [← ht, ← show relabel (fun r : T G (n + 3) => (s 0 * ·) ∘ r)
        (cone G (n + 2) (basis t)) = basis (fun i => s 0 * Fin.cons (α := fun _ => G) 1 t i) by simp [cone]; rfl]
      rw [d_naturality, d_naturality, dd_cone n ih, map_zero]
    exact congrArg (fun (m : L (T G (n + 3)) →ₗ[ℤ] L (T G (n + 1))) => m x) h

theorem tuples_tr (g : G) (p : G × Q G n) (i : Fin (n + 1)) :
    tuples G n (g * p.1, p.2) i = g * tuples G n p i := by
  refine Fin.cases ?_ (fun j => ?_) i <;> simp [tuples, mul_assoc]

theorem coords_tr (g : G) (n : ℕ) (x : L (G × Q G n)) :
    coords G n (tr g x) = relabel (fun r : T G n => (g * ·) ∘ r) (coords G n x) := by
  have h : (coords G n).toLinearMap.comp (tr g) =
      (relabel (fun r : T G n => (g * ·) ∘ r)).comp (coords G n).toLinearMap := by
    apply ext_basis
    intro p
    simp only [LinearMap.comp_apply, LinearEquiv.coe_coe, tr_basis, coords_basis, relabel_basis]
    exact congrArg basis (funext (tuples_tr g p))
  exact congrArg (fun (m : L (G × Q G n) →ₗ[ℤ] L (T G n)) => m x) h

noncomputable def D (G : Type*) [Group G] (n : ℕ) :
    L (G × Q G (n + 1)) →ₗ[ℤ] L (G × Q G n) :=
  (coords G n).symm.toLinearMap.comp ((d G n).comp (coords G (n + 1)).toLinearMap)

theorem D_eqv (n : ℕ) : Equivariant (MonoidHom.id G) (D G n) := by
  intro g x
  apply (coords G n).injective
  simp only [D, LinearMap.comp_apply, LinearEquiv.coe_coe,
    LinearEquiv.apply_symm_apply, coords_tr, MonoidHom.id_apply]
  exact d_naturality (g * ·) n _

theorem coords_aug (n : ℕ) (x : L (G × Q G n)) :
    augmentation (coords G n x) = augmentation x := by
  have h : augmentation.comp (coords G n).toLinearMap = augmentation := by
    apply ext_basis
    intro p
    simp
  exact congrArg (fun (f : L (G × Q G n) →ₗ[ℤ] ℤ) => f x) h

noncomputable def complex (G : Type*) [Group G] : Complex G where
  Q := Q G
  d := D G
  d_eqv := D_eqv
  aug_d x := by
    rw [← coords_aug 0]
    simpa only [D, LinearMap.comp_apply, LinearEquiv.coe_coe, LinearEquiv.apply_symm_apply]
      using aug_d (coords G 1 x)
  dd n x := by
    simp only [D, LinearMap.comp_apply, LinearEquiv.coe_coe, LinearEquiv.apply_symm_apply, dd, map_zero]

theorem res (G : Type*) [Group G] : Res (complex G) where
  aug := ⟨basis (1, fun _ => 1), augmentation_basis _⟩
  zero x hx := by
    change L (G × Q G 0) at x
    change (augmentation : L (G × Q G 0) →ₗ[ℤ] ℤ) x = 0 at hx
    refine ⟨(coords G 1).symm (cone G 0 (coords G 0 x)), ?_⟩
    apply (coords G 0).injective
    change coords G 0 ((coords G 0).symm (d G 0 (coords G 1 ((coords G 1).symm
      (cone G 0 (coords G 0 x)))))) = _
    rw [LinearEquiv.apply_symm_apply, LinearEquiv.apply_symm_apply, cone_zero, coords_aug,
      hx, zero_smul, sub_zero]
  pos n x hx := by
    refine ⟨(coords G (n + 2)).symm (cone G (n + 1) (coords G (n + 1) x)), ?_⟩
    have hz : d G n (coords G (n + 1) x) = 0 := by
      change (coords G n).symm (d G n (coords G (n + 1) x)) = 0 at hx
      exact (coords G n).symm.map_eq_zero_iff.mp hx
    apply (coords G (n + 1)).injective
    change coords G (n + 1) ((coords G (n + 1)).symm (d G (n + 1)
      (coords G (n + 2) ((coords G (n + 2)).symm (cone G (n + 1) (coords G (n + 1) x)))))) = _
    rw [LinearEquiv.apply_symm_apply, LinearEquiv.apply_symm_apply, cone_pos, hz, map_zero, sub_zero]

end StageChains.Bar
namespace StageChains.Bar

variable {G H : Type*} [Group G] [Group H]

def mapTuple (f : G →* H) (n : ℕ) : G × Q G n → H × Q H n :=
  fun p => (f p.1, f ∘ p.2)

theorem mapTuple_coords (f : G →* H) (n : ℕ) (p : G × Q G n) :
    tuples H n (mapTuple f n p) = f ∘ tuples G n p := by
  funext i
  refine Fin.cases ?_ (fun j => ?_) i <;> simp [mapTuple, tuples, Function.comp_def]

theorem coords_mapTuple (f : G →* H) (n : ℕ) (x : L (G × Q G n)) :
    coords H n (relabel (mapTuple f n) x) =
      relabel (fun r : T G n => f ∘ r) (coords G n x) := by
  have h : (coords H n).toLinearMap.comp (relabel (mapTuple f n)) =
      (relabel (fun r : T G n => f ∘ r)).comp (coords G n).toLinearMap := by
    apply ext_basis
    intro p
    simp only [LinearMap.comp_apply, LinearEquiv.coe_coe, relabel_basis, coords_basis, mapTuple_coords]
  exact congrArg (fun (m : L (G × Q G n) →ₗ[ℤ] L (T H n)) => m x) h

noncomputable def map (f : G →* H) : Map f (complex G) (complex H) where
  f n := relabel (mapTuple f n)
  eqv n g x := by
    have h : (relabel (mapTuple f n)).comp (tr g) = (tr (f g)).comp (relabel (mapTuple f n)) := by
      apply ext_basis
      intro p
      simp [mapTuple]
    exact congrArg (fun (m : L (G × Q G n) →ₗ[ℤ] L (H × Q H n)) => m x) h
  aug x := by
    have h : augmentation.comp (relabel (mapTuple f 0)) = augmentation := by
      apply ext_basis
      intro p
      simp
    exact congrArg (fun (m : L (G × Q G 0) →ₗ[ℤ] ℤ) => m x) h
  comm n x := by
    change L (G × Q G (n + 1)) at x
    change D H n (relabel (mapTuple f (n + 1)) x) = relabel (mapTuple f n) (D G n x)
    apply (coords H n).injective
    rw [coords_mapTuple]
    change coords H n ((coords H n).symm (d H n (coords H (n + 1)
      (relabel (mapTuple f (n + 1)) x)))) =
      relabel (fun r : T G n => f ∘ r) (coords G n ((coords G n).symm
        (d G n (coords G (n + 1) x))))
    rw [LinearEquiv.apply_symm_apply, LinearEquiv.apply_symm_apply, coords_mapTuple, d_naturality]

theorem descend_map (f : G →* H) (n : ℕ) :
    descend ((map f).f n) = relabel (fun r : Q G n => f ∘ r) := by
  apply ext_basis
  intro r
  change Q G n at r
  change relabel Prod.snd (relabel (mapTuple f n) (relabel (fun r : Q G n => (1, r)) (basis r))) =
    relabel (fun r : Q G n => f ∘ r) (basis r)
  rw [relabel_basis, relabel_basis, relabel_basis, relabel_basis]
  rfl

theorem descend_map_injective (f : G →* H) (hf : Function.Injective f) (n : ℕ) :
    Function.Injective (descend ((map f).f n)) := by
  rw [descend_map]
  apply Finsupp.mapDomain_injective
  intro a b h
  exact funext fun i => hf (congrFun h i)

end StageChains.Bar
namespace StageChains

variable {G H J : Type*} [Group G] [Group H] [Group J]
  {C : Complex G} {D : Complex H} {E : Complex J}
  {f : G →* H} {g : H →* J}

theorem descend_comp (M : Map f C D) (N : Map g D E) (n : ℕ) (x : L (C.Q n)) :
    descend ((M.comp N).f n) x = descend (N.f n) (descend (M.f n) x) := by
  change orbit (N.f n (M.f n (reps x))) = _
  rw [← descend_orbit (N.eqv n)]
  rfl

theorem descend_comm (M : Map f C D) (n : ℕ) (x : L (C.Q (n + 1))) :
    descend (D.d n) (descend (M.f (n + 1)) x) =
      descend (M.f n) (descend (C.d n) x) := by
  change descend (D.d n) (orbit (M.f (n + 1) (reps x))) =
    descend (M.f n) (orbit (C.d n (reps x)))
  rw [descend_orbit (D.d_eqv n), descend_orbit (M.eqv n), M.comm]

noncomputable def Map.id (C : Complex G) : Map (MonoidHom.id G) C C where
  f _ := LinearMap.id
  eqv _ _ _ := rfl
  aug _ := rfl
  comm _ _ := rfl

theorem descend_id (n : ℕ) (x : L (C.Q n)) : descend ((Map.id C).f n) x = x :=
  orbit_reps x

def OrbitExact (C : Complex G) (n : ℕ) : Prop :=
  ∀ x : L (C.Q (n + 1)), descend (C.d n) x = 0 →
    ∃ y, descend (C.d (n + 1)) y = x

def OrbitKills (M : Map f C D) (n : ℕ) : Prop :=
  ∀ x : L (C.Q (n + 1)), descend (C.d n) x = 0 →
    ∃ y, descend (D.d (n + 1)) y = descend (M.f (n + 1)) x

theorem orbitExact_of_comparison {D : Complex G} (hC : Res C) (hD : Res D) (n : ℕ)
    (h : OrbitExact D n) : OrbitExact C n := by
  let M := comparison (MonoidHom.id G) C D hD
  let N := comparison (MonoidHom.id G) D C hC
  intro x hx
  have hz : descend (D.d n) (descend (M.f (n + 1)) x) = 0 := by
    rw [descend_comm, hx, map_zero]
  obtain ⟨y, hy⟩ := h _ hz
  have hh := same_on_orbit_cycles (Map.id C)
    (show Map (MonoidHom.id G) C C from M.comp N) hC n x hx
  rw [descend_id, descend_comp] at hh
  refine ⟨descend (N.f (n + 2)) y + descend
    (homotopyAt (Map.id C) (show Map (MonoidHom.id G) C C from M.comp N) (n + 1)) x, ?_⟩
  rw [map_add, descend_comm, hy, ← hh, add_sub_cancel]

end StageChains

namespace OMA.Stages

open scoped commutatorElement
open CategoryTheory CategoryTheory.Limits

variable {A : Type}

def step : FreeGroup A →* FreeGroup (Option A) :=
  FreeGroup.lift fun a =>
    FreeGroup.of (some a) * FreeGroup.of none *
      (FreeGroup.of (some a))⁻¹ * (FreeGroup.of none)⁻¹

def action : FreeGroup (Option A) →* Equiv.Perm (FreeGroup A ⊕ FreeGroup A) :=
  FreeGroup.lift fun a => match a with
    | none => Equiv.sumComm _ _
    | some a => Equiv.sumCongr (Equiv.mulLeft (FreeGroup.of a)) (Equiv.refl _)

theorem step_action (w x : FreeGroup A) :
    action (step w) (Sum.inl x) = Sum.inl (w * x) := by
  induction w using FreeGroup.induction_on generalizing x with
  | C1 => simp
  | of a =>
      rw [step, FreeGroup.lift_apply_of]
      simp only [map_mul, map_inv, action, FreeGroup.lift_apply_of]
      rfl
  | inv_of a ih =>
      rw [map_inv, map_inv]
      apply (action (step (FreeGroup.of a))).injective
      change (action (step (FreeGroup.of a)) * (action (step (FreeGroup.of a)))⁻¹)
          (Sum.inl x) = _
      rw [mul_inv_cancel]
      simp [ih, mul_assoc]
  | mul w v hw hv => simp [map_mul, Equiv.Perm.mul_apply, hw, hv, mul_assoc]

theorem step_injective : Function.Injective (step (A := A)) := by
  intro v w h
  simpa only [step_action, mul_one, Sum.inl.injEq] using
    congrArg (fun t => action t (Sum.inl (1 : FreeGroup A))) h

theorem step_commutator (w : FreeGroup A) :
    step w ∈ commutator (FreeGroup (Option A)) := by
  induction w using FreeGroup.induction_on with
  | C1 => simpa using (commutator (FreeGroup (Option A))).one_mem
  | of a =>
      simpa [step, commutator, commutatorElement_def] using
        (Subgroup.commutator_mem_commutator
          (Subgroup.mem_top (FreeGroup.of (some a)))
          (Subgroup.mem_top (FreeGroup.of (none : Option A))))
  | inv_of a ha => rw [map_inv]; exact Subgroup.inv_mem _ ha
  | mul a b ha hb => rw [map_mul]; exact Subgroup.mul_mem _ ha hb

theorem mapIntoCommutator {G H : Type*} [Group G] [Group H] (f : G →* H)
    {g : G} (hg : g ∈ commutator G) : f g ∈ commutator H := by
  change g ∈ ⁅(⊤ : Subgroup G), ⊤⁆ at hg
  change f g ∈ ⁅(⊤ : Subgroup H), ⊤⁆
  have hh : f g ∈ Subgroup.map f (⁅(⊤ : Subgroup G), ⊤⁆ : Subgroup G) := ⟨g, hg, rfl⟩
  rw [Subgroup.map_commutator] at hh
  exact Subgroup.commutator_mono le_top le_top hh

def stepNat : FreeGroup ℕ →* FreeGroup ℕ :=
  (FreeGroup.map (fun x : Option ℕ => x.elim 0 Nat.succ)).comp step

theorem stepNat_inj : Function.Injective stepNat := by
  have h : Function.Injective (fun x : Option ℕ => x.elim 0 Nat.succ) := by
    intro x y h
    cases x <;> cases y <;> simp_all
  exact (FreeGroup.map_injective h).comp step_injective

def D : ℕ ⥤ GrpCat := Functor.ofSequence (fun _ => GrpCat.ofHom stepNat)

theorem D_succ (n : ℕ) : D.map (homOfLE (Nat.le_add_right n 1)) = GrpCat.ofHom stepNat :=
  Functor.ofSequence_map_homOfLE_succ _ _

theorem D_inj {i j : ℕ} (e : i ⟶ j) : Function.Injective (D.map e) := by
  have h := leOfHom e
  induction j, h using Nat.le_induction with
  | base =>
      have he : e = 𝟙 i := Subsingleton.elim _ _
      rw [he, D.map_id]
      exact Function.injective_id
  | succ j h ih =>
      have he : e = homOfLE h ≫ homOfLE (Nat.le_add_right j 1) := Subsingleton.elim _ _
      rw [he, D.map_comp, D_succ]
      exact stepNat_inj.comp (ih _)

noncomputable local instance : HasColimit D :=
  ⟨⟨_, GrpCat.FilteredColimits.colimitCoconeIsColimit D⟩⟩

noncomputable abbrev G := colimit D

theorem colim_inj (i : ℕ) : Function.Injective (colimit.ι D i) := by
  intro x y h
  have hc := isColimitOfPreserves (forget GrpCat) (colimit.isColimit D)
  obtain ⟨j, f, hf⟩ := (Types.FilteredColimit.isColimit_eq_iff' hc x y).mp h
  exact D_inj f hf

noncomputable instance : Nontrivial G := by
  haveI : Nontrivial (D.obj (0 : ℕ)) :=
    (FreeGroup.of_injective (α := ℕ)).nontrivial
  exact (colim_inj 0).nontrivial

noncomputable instance : Group.IsPerfect G := by
  constructor
  apply top_unique
  intro g _
  have hc := isColimitOfPreserves (forget GrpCat) (colimit.isColimit D)
  obtain ⟨i, x, hx⟩ := Types.jointly_surjective_of_isColimit hc g
  change (colimit.ι D i) x = g at hx
  have h := ConcreteCategory.congr_hom (colimit.w D (homOfLE (Nat.le_add_right i 1))) x
  rw [D_succ] at h
  change (colimit.ι D (i + 1)) (stepNat x) = (colimit.ι D i) x at h
  rw [← hx, ← h]
  have hs : stepNat x ∈ commutator (FreeGroup ℕ) :=
    mapIntoCommutator (FreeGroup.map (fun z : Option ℕ => z.elim 0 Nat.succ)) (step_commutator x)
  exact mapIntoCommutator (GrpCat.Hom.hom (colimit.ι D (i + 1))) hs

theorem factor_finite (S : Finset G) :
    ∃ i : ℕ, ∀ g ∈ S, g ∈ Set.range (colimit.ι D i) := by
  classical
  have hc := isColimitOfPreserves (forget GrpCat) (colimit.isColimit D)
  have lift {i j : ℕ} (h : i ≤ j) {g : G}
      (hg : g ∈ Set.range (colimit.ι D i)) : g ∈ Set.range (colimit.ι D j) := by
    obtain ⟨x, rfl⟩ := hg
    exact ⟨D.map (homOfLE h) x, ConcreteCategory.congr_hom (colimit.w D (homOfLE h)) x⟩
  induction S using Finset.induction_on with
  | empty => exact ⟨0, by simp⟩
  | insert g S _ ih =>
    obtain ⟨i, hi⟩ := ih
    obtain ⟨j, x, hx⟩ := Types.jointly_surjective_of_isColimit hc g
    refine ⟨max i j, fun h hh => ?_⟩
    rcases Finset.mem_insert.mp hh with rfl | hh
    · exact lift (le_max_right i j) ⟨x, hx⟩
    · exact lift (le_max_left i j) (hi h hh)

theorem factor_finite_family {I : Type} [Finite I] (S : Finset (I → G)) :
    ∃ j : ℕ, ∀ g ∈ S, ∃ f : I → D.obj j, ∀ i, colimit.ι D j (f i) = g i := by
  classical
  letI : Fintype I := Fintype.ofFinite I
  let V := (S ×ˢ (Finset.univ : Finset I)).image (fun p => p.1 p.2)
  obtain ⟨j, hj⟩ := factor_finite V
  refine ⟨j, fun g hg => ?_⟩
  have h (i : I) : ∃ x : D.obj j, colimit.ι D j x = g i :=
    hj (g i) (Finset.mem_image.mpr ⟨(g, i), Finset.mem_product.mpr ⟨hg, Finset.mem_univ i⟩, rfl⟩)
  choose f hf using h
  exact ⟨f, hf⟩


open CategoryTheory CategoryTheory.Limits
open StageChains

abbrev Power (I : Type) := I → FreeGroup ℕ

def powerStep (I : Type) : Power I →* Power I where
  toFun x i := stepNat (x i)
  map_one' := funext fun _ => map_one stepNat
  map_mul' _ _ := funext fun _ => map_mul stepNat _ _

noncomputable def powerIncl (I : Type) (j : ℕ) : Power I →* (I → ULift.{u} G) where
  toFun x i := ⟨colimit.ι D j (x i)⟩
  map_one' := funext fun i => ULift.ext _ _ (map_one (GrpCat.Hom.hom (colimit.ι D j)))
  map_mul' x y := funext fun i => ULift.ext _ _ (map_mul (GrpCat.Hom.hom (colimit.ι D j)) (x i) (y i))

theorem powerIncl_inj (I : Type) (j : ℕ) : Function.Injective (powerIncl.{u} I j) := by
  intro x y h
  funext i
  have hi := congrArg (fun k : I → ULift.{u} G => (k i).down) h
  change (colimit.ι D j) (x i) = (colimit.ι D j) (y i) at hi
  exact colim_inj j hi

theorem powerIncl_step (I : Type) (j : ℕ) :
    (powerIncl.{u} I (j + 1)).comp (powerStep I) = powerIncl I j := by
  apply MonoidHom.ext
  intro x
  funext i
  apply ULift.ext
  have h := ConcreteCategory.congr_hom (colimit.w D (homOfLE (Nat.le_add_right j 1))) (x i)
  rw [D_succ] at h
  exact h

theorem barIncl_factor {I : Type} [Finite I] (n : ℕ)
    (x : L (Bar.Q (I → ULift.{u} G) n)) :
    ∃ (j : ℕ) (y : L (Bar.Q (Power I) n)), descend ((Bar.map (powerIncl I j)).f n) y = x := by
  classical
  let S : Finset (I → G) := (x.support ×ˢ (Finset.univ : Finset (Fin n))).image
    (fun p i => (p.1 p.2 i).down)
  obtain ⟨j, hj⟩ := factor_finite_family S
  have h (s : ↥x.support) (k : Fin n) :
      ∃ f : Power I, powerIncl I j f = s.val k := by
    obtain ⟨f, hf⟩ := hj (fun i => (s.val k i).down)
      (Finset.mem_image.mpr ⟨(s.val, k), Finset.mem_product.mpr ⟨s.property, Finset.mem_univ _⟩, rfl⟩)
    exact ⟨f, funext fun i => ULift.ext _ _ (hf i)⟩
  let lift (s : ↥x.support) (k : Fin n) := Classical.choose (h s k)
  have hlift (s : ↥x.support) : (powerIncl I j) ∘ lift s = s.val :=
    funext fun k => Classical.choose_spec (h s k)
  let y : L (Bar.Q (Power I) n) :=
    x.sum (fun s z => if hs : s ∈ x.support then Finsupp.single (lift ⟨s, hs⟩) z else 0)
  refine ⟨j, y, ?_⟩
  rw [Bar.descend_map]
  change relabel (fun r : Bar.Q (Power I) n => powerIncl I j ∘ r) y = x
  change relabel (fun r : Bar.Q (Power I) n => powerIncl I j ∘ r) (x.sum _) = x
  rw [Finsupp.sum, map_sum]
  conv_rhs => rw [← Finsupp.sum_single x, Finsupp.sum]
  apply Finset.sum_congr rfl
  intro s hs
  rw [dif_pos hs]
  change Finsupp.mapDomain _ (Finsupp.single (lift ⟨s, hs⟩) (x s)) = _
  rw [Finsupp.mapDomain_single, hlift]

theorem barExact_limit {I : Type} [Finite I] (n : ℕ)
    (hStep : OrbitKills (Bar.map (powerStep I)) n) :
    OrbitExact (Bar.complex (I → ULift.{u} G)) n := by
  intro x hx
  obtain ⟨j, y, hy⟩ := barIncl_factor (n + 1) x
  let M := Bar.map (powerIncl.{u} I j)
  let N := Bar.map (powerIncl.{u} I (j + 1))
  change L ((Bar.complex (Power I)).Q (n + 1)) at y
  have hyM : descend (M.f (n + 1)) y = x := hy
  have hz : descend ((Bar.complex (Power I)).d n) y = 0 := by
    apply Bar.descend_map_injective _ (powerIncl_inj I j) n
    change descend (M.f n) _ = descend (M.f n) 0
    rw [← descend_comm M n y, hyM, hx, map_zero]
  obtain ⟨b, hb⟩ := hStep y hz
  refine ⟨descend (N.f (n + 2)) b, ?_⟩
  rw [descend_comm N, hb, ← hyM]
  dsimp only [M, N]
  rw [Bar.descend_map, Bar.descend_map, Bar.descend_map]
  change Finsupp.mapDomain _ (Finsupp.mapDomain _ y) = Finsupp.mapDomain _ y
  let f : Bar.Q (Power I) (n + 1) → Bar.Q (Power I) (n + 1) := fun r => powerStep I ∘ r
  let g : Bar.Q (Power I) (n + 1) → Bar.Q (I → ULift.{u} G) (n + 1) :=
    fun r => powerIncl I (j + 1) ∘ r
  let h : Bar.Q (Power I) (n + 1) → Bar.Q (I → ULift.{u} G) (n + 1) :=
    fun r => powerIncl I j ∘ r
  have hfg : g ∘ f = h := by
    funext s k
    exact DFunLike.congr_fun (powerIncl_step I j) (s k)
  exact (Finsupp.mapDomain_comp (f := f) (g := g) (v := y)).symm.trans
    (congrArg (fun e => Finsupp.mapDomain e y) hfg)


end OMA.Stages

namespace FreeResolution

-- The augmented Cayley chain complex of a free group.

variable (A : Type*)

abbrev Edge := (FreeGroup A × A) →₀ ℤ
abbrev Vertex := FreeGroup A →₀ ℤ

noncomputable def left (g : FreeGroup A) : (FreeGroup A × A) ≃ (FreeGroup A × A) :=
  Equiv.prodCongr (Equiv.mulLeft g) (Equiv.refl A)

noncomputable def action : FreeGroup A →* MulAut (Multiplicative (Edge A)) where
  toFun g := (Finsupp.domCongr (left A g)).toMultiplicative
  map_one' := by
    apply MulEquiv.ext
    intro x
    have h : left A (1 : FreeGroup A) = Equiv.refl _ := by
      ext i <;> simp [left]
    change (Finsupp.domCongr (left A (1 : FreeGroup A))) x.toAdd = x.toAdd
    simp [h]
  map_mul' g h := by
    apply MulEquiv.ext
    intro x
    have he : left A (g * h) = (left A h).trans (left A g) := by
      ext i <;> simp [left, mul_assoc]
    change (Finsupp.domCongr (left A (g * h))) x.toAdd =
      (Finsupp.domCongr (left A g)) ((Finsupp.domCongr (left A h)) x.toAdd)
    rw [he]
    exact congrArg (fun e : Edge A ≃+ Edge A => e x.toAdd)
      (Finsupp.domCongr_trans (left A h) (left A g)).symm

noncomputable def lifting : FreeGroup A →*
    SemidirectProduct (Multiplicative (Edge A)) (FreeGroup A) (action A) :=
  FreeGroup.lift fun a => ⟨Multiplicative.ofAdd (Finsupp.single (1, a) 1), FreeGroup.of a⟩

theorem lifting_right (g : FreeGroup A) : (lifting A g).right = g := by
  have h : (SemidirectProduct.rightHom : SemidirectProduct
      (Multiplicative (Edge A)) (FreeGroup A) (action A) →* FreeGroup A).comp
        (lifting A) = MonoidHom.id _ := by
    apply FreeGroup.ext_hom
    intro a
    simp [lifting]
  exact DFunLike.congr_fun h g

noncomputable def path (g : FreeGroup A) : Edge A := (lifting A g).left.toAdd

theorem path_of (a : A) : path A (FreeGroup.of a) = Finsupp.single (1, a) 1 := by
  simp [path, lifting]

theorem path_mul (g h : FreeGroup A) :
    path A (g * h) = path A g + Finsupp.domCongr (left A g) (path A h) := by
  unfold path
  rw [map_mul, SemidirectProduct.mul_def, lifting_right]
  rfl

theorem path_edge (g : FreeGroup A) (a : A) :
    path A (g * FreeGroup.of a) - path A g = Finsupp.single (g, a) 1 := by
  rw [path_mul, path_of, Finsupp.domCongr_apply, Finsupp.equivMapDomain_eq_mapDomain,
    Finsupp.mapDomain_single]
  simpa [left, add_comm] using add_sub_cancel_left (path A g)
    (Finsupp.single (g, a) (1 : ℤ))

noncomputable def boundary : Edge A →ₗ[ℤ] Vertex A :=
  Finsupp.linearCombination ℤ fun (g, a) =>
    Finsupp.single (g * FreeGroup.of a) 1 - Finsupp.single g 1

noncomputable def contraction : Vertex A →ₗ[ℤ] Edge A :=
  Finsupp.linearCombination ℤ (path A)

theorem contraction_boundary (x : Edge A) : contraction A (boundary A x) = x := by
  classical
  induction x using Finsupp.induction_linear with
  | zero => simp
  | add f g hf hg => simp [hf, hg]
  | single p n =>
    obtain ⟨g, a⟩ := p
    simp [contraction, boundary, path_edge, ← Finsupp.single_smul]

theorem boundary_translate (g : FreeGroup A) (c : Edge A) :
    boundary A (Finsupp.domCongr (left A g) c) =
      Finsupp.domCongr (Equiv.mulLeft g) (boundary A c) := by
  induction c using Finsupp.induction_linear with
  | zero => simp
  | add f h hf hh => simp only [map_add, hf, hh]
  | single p n =>
      obtain ⟨h, a⟩ := p
      rw [Finsupp.domCongr_apply, Finsupp.equivMapDomain_eq_mapDomain,
        Finsupp.mapDomain_single]
      simp only [boundary, Finsupp.linearCombination_single, smul_sub, ← Finsupp.single_smul,
        map_sub, Finsupp.domCongr_apply, Finsupp.equivMapDomain_eq_mapDomain,
        Finsupp.mapDomain_single]
      simp [left, Equiv.mulLeft, mul_assoc]

theorem boundary_path (g : FreeGroup A) :
    boundary A (path A g) = Finsupp.single g 1 - Finsupp.single 1 1 := by
  have hOne : path A 1 = 0 := by simp [path]
  have hMul (x y : FreeGroup A)
      (hx : boundary A (path A x) = Finsupp.single x 1 - Finsupp.single 1 1)
      (hy : boundary A (path A y) = Finsupp.single y 1 - Finsupp.single 1 1) :
      boundary A (path A (x * y)) = Finsupp.single (x * y) 1 - Finsupp.single 1 1 := by
    rw [path_mul, map_add, boundary_translate, hx, hy, map_sub]
    simp [Finsupp.domCongr_apply, Finsupp.equivMapDomain_eq_mapDomain,
      Finsupp.mapDomain_single, Equiv.mulLeft]
  induction g using FreeGroup.induction_on with
  | C1 => simp [hOne]
  | of a => simp [path_of, boundary]
  | inv_of a ih =>
      let x := FreeGroup.of a
      have h := path_mul A x⁻¹ x
      rw [inv_mul_cancel, hOne] at h
      have hh := congrArg (boundary A) h
      rw [map_zero, map_add, boundary_translate, ih, map_sub] at hh
      simp [Finsupp.domCongr_apply, Finsupp.equivMapDomain_eq_mapDomain,
        Finsupp.mapDomain_single, Equiv.mulLeft, x] at hh
      have hh' := add_eq_zero_iff_eq_neg.mp hh.symm
      rw [hh']
      abel
  | mul g h hg hh => exact hMul g h hg hh

noncomputable def augmentation : Vertex A →ₗ[ℤ] ℤ :=
  Finsupp.linearCombination ℤ fun _ => 1

theorem boundary_contraction (c : Vertex A) :
    boundary A (contraction A c) = c - Finsupp.single 1 (augmentation A c) := by
  induction c using Finsupp.induction_linear with
  | zero => simp
  | add f g hf hg =>
    simp only [map_add, hf, hg, Finsupp.single_add]
    abel
  | single g n =>
    simp [contraction, augmentation, boundary_path, smul_sub, ← Finsupp.single_smul]

noncomputable def edgeOrbit : Edge A →ₗ[ℤ] (A →₀ ℤ) :=
  Finsupp.lmapDomain ℤ ℤ Prod.snd

theorem edgeOrbit_translate (g : FreeGroup A) (c : Edge A) :
    edgeOrbit A (Finsupp.domCongr (left A g) c) = edgeOrbit A c := by
  induction c using Finsupp.induction_linear with
  | zero => simp
  | add f h hf hh => simp only [map_add, hf, hh]
  | single p n =>
      simp [edgeOrbit, left, Finsupp.domCongr_apply, Finsupp.equivMapDomain_eq_mapDomain,
        Finsupp.lmapDomain_apply, Finsupp.mapDomain_single]

noncomputable def orbitPath : FreeGroup A →* Multiplicative (A →₀ ℤ) where
  toFun g := Multiplicative.ofAdd (edgeOrbit A (path A g))
  map_one' := by simp [path]
  map_mul' g h := by
    change edgeOrbit A (path A (g * h)) = edgeOrbit A (path A g) + edgeOrbit A (path A h)
    rw [path_mul, map_add, edgeOrbit_translate]

theorem orbitPath_commutator (g : FreeGroup A) (hg : g ∈ commutator (FreeGroup A)) :
    orbitPath A g = 1 := by
  change g ∈ (orbitPath A).ker
  change g ∈ ⁅(⊤ : Subgroup (FreeGroup A)), ⊤⁆ at hg
  have h : orbitPath A g ∈ Subgroup.map (orbitPath A) ⁅(⊤ : Subgroup (FreeGroup A)), ⊤⁆ :=
    ⟨g, hg, rfl⟩
  rw [Subgroup.map_commutator] at h
  have ht := Subgroup.commutator_mono (le_top (a := Subgroup.map (orbitPath A) ⊤))
    (le_top (a := Subgroup.map (orbitPath A) ⊤)) h
  change orbitPath A g ∈ commutator _ at ht
  rwa [commutator_eq_bot, Subgroup.mem_bot] at ht

variable {A} {B : Type*}

noncomputable def vertexMap (f : FreeGroup A →* FreeGroup B) : Vertex A →ₗ[ℤ] Vertex B :=
  Finsupp.lmapDomain ℤ ℤ f

noncomputable def edgeMap (f : FreeGroup A →* FreeGroup B) : Edge A →ₗ[ℤ] Edge B :=
  Finsupp.linearCombination ℤ fun (g, a) =>
    Finsupp.domCongr (left B (f g)) (path B (f (FreeGroup.of a)))

theorem boundary_edgeMap (f : FreeGroup A →* FreeGroup B) (c : Edge A) :
    boundary B (edgeMap f c) = vertexMap f (boundary A c) := by
  induction c using Finsupp.induction_linear with
  | zero => simp
  | add c d hc hd => simp only [map_add, hc, hd]
  | single p n =>
    obtain ⟨g, a⟩ := p
    rw [edgeMap, Finsupp.linearCombination_single, map_smul, boundary_translate,
      boundary_path, map_sub]
    simp [vertexMap, boundary, Equiv.mulLeft, Finsupp.domCongr_apply,
      Finsupp.equivMapDomain_eq_mapDomain, Finsupp.lmapDomain_apply,
      ← Finsupp.single_smul, ← map_mul, smul_sub]
    change _ = (Finsupp.lmapDomain ℤ ℤ f) (_ - _)
    rw [map_sub]
    simp [Finsupp.lmapDomain_apply]

theorem edgeOrbit_edgeMap_eq_zero (f : FreeGroup A →* FreeGroup B)
    (hf : ∀ a : A, f (FreeGroup.of a) ∈ commutator (FreeGroup B)) (c : Edge A) :
    edgeOrbit B (edgeMap f c) = 0 := by
  induction c using Finsupp.induction_linear with
  | zero => simp
  | add c d hc hd => simp only [map_add, hc, hd, add_zero]
  | single p n =>
    obtain ⟨g, a⟩ := p
    have hz : edgeOrbit B (path B (f (FreeGroup.of a))) = 0 :=
      congrArg Multiplicative.toAdd (orbitPath_commutator B _ (hf a))
    rw [edgeMap, Finsupp.linearCombination_single, map_smul, edgeOrbit_translate, hz, smul_zero]

end FreeResolution
namespace StageChains.CayleyTensor

-- Tensor an equivariant resolution with the Cayley resolution of one factor.

open scoped TensorProduct

local instance (priority := high) tensorIntModule
    (M N : Type*) [AddCommGroup M] [Module ℤ M] [AddCommGroup N] [Module ℤ N] :
    Module ℤ (M ⊗[ℤ] N) := TensorProduct.instModule

local instance (priority := high) productIntModule
    (X Y : Type*) [AddCommGroup X] [Module ℤ X] [AddCommGroup Y] [Module ℤ Y] :
    Module ℤ (X × Y) := Prod.instModule

section

variable {A : Type*}
variable {M N P : Type*} [AddCommGroup M] [mMod : Module ℤ M]
  [AddCommGroup N] [Module ℤ N] [AddCommGroup P] [Module ℤ P]

abbrev V (A : Type*) := FreeResolution.Vertex A
abbrev E (A : Type*) := FreeResolution.Edge A

noncomputable abbrev horizontal (f : M →ₗ[ℤ] N) (W : Type*) [AddCommGroup W] [Module ℤ W] :
    M ⊗[ℤ] W →ₗ[ℤ] N ⊗[ℤ] W := TensorProduct.map f LinearMap.id

noncomputable abbrev vertical (M : Type*) [AddCommGroup M] [Module ℤ M] :
    M ⊗[ℤ] E A →ₗ[ℤ] M ⊗[ℤ] V A :=
  TensorProduct.map LinearMap.id (FreeResolution.boundary A)

noncomputable abbrev contract (M : Type*) [AddCommGroup M] [Module ℤ M] :
    M ⊗[ℤ] V A →ₗ[ℤ] M ⊗[ℤ] E A :=
  TensorProduct.map LinearMap.id (FreeResolution.contraction A)

noncomputable def project (M : Type*) [AddCommGroup M] [Module ℤ M] :
    M ⊗[ℤ] V A →ₗ[ℤ] M :=
  (TensorProduct.rid ℤ M).toLinearMap.comp
    (TensorProduct.map LinearMap.id (FreeResolution.augmentation A))

noncomputable def includeVertex (M : Type*) [AddCommGroup M] [Module ℤ M] :
    M →ₗ[ℤ] M ⊗[ℤ] V A :=
  (TensorProduct.comm ℤ (V A) M).toLinearMap.comp
    (TensorProduct.mk ℤ (V A) M (basis (1 : FreeGroup A)))

theorem horizontal_comp (f : M →ₗ[ℤ] N) (g : N →ₗ[ℤ] P) (W : Type*)
    [AddCommGroup W] [Module ℤ W] (x : M ⊗[ℤ] W) :
    horizontal g W (horizontal f W x) = horizontal (g.comp f) W x := by
  rw [TensorProduct.map_map, LinearMap.id_comp]

theorem vertical_horizontal (f : M →ₗ[ℤ] N) (x : M ⊗[ℤ] E A) :
    vertical N (horizontal f (E A) x) = horizontal f (V A) (vertical M x) := by
  simp only [TensorProduct.map_map, LinearMap.id_comp, LinearMap.comp_id]

theorem contract_horizontal (f : M →ₗ[ℤ] N) (x : M ⊗[ℤ] V A) :
    contract N (horizontal f (V A) x) = horizontal f (E A) (contract M x) := by
  simp only [TensorProduct.map_map, LinearMap.id_comp, LinearMap.comp_id]

@[simp] theorem contract_vertical (x : M ⊗[ℤ] E A) : contract M (vertical M x) = x := by
  rw [TensorProduct.map_map, LinearMap.id_comp]
  have h : (FreeResolution.contraction A).comp (FreeResolution.boundary A) = LinearMap.id :=
    LinearMap.ext (FreeResolution.contraction_boundary A)
  rw [h, TensorProduct.map_id, LinearMap.id_apply]

theorem project_horizontal (f : M →ₗ[ℤ] N) (x : M ⊗[ℤ] V A) :
    project N (horizontal f (V A) x) = f (project M x) := by
  induction x using TensorProduct.induction_on with
  | zero => simp
  | tmul x y => simp [project, TensorProduct.map_tmul, map_smul]
  | add x y hx hy => simp only [map_add, hx, hy]

theorem include_horizontal (f : M →ₗ[ℤ] N) (x : M) :
    horizontal f (V A) (includeVertex M x) = includeVertex N (f x) := by
  simp [includeVertex, TensorProduct.map_tmul, TensorProduct.comm_tmul]

@[simp] theorem project_include (x : M) : project M (includeVertex (A := A) M x) = x := by
  simp [project, includeVertex, FreeResolution.augmentation, basis, TensorProduct.map_tmul, one_smul]
  exact mMod.one_smul x

theorem boundary_augmentation (x : E A) :
    FreeResolution.augmentation A (FreeResolution.boundary A x) = 0 := by
  have h : (FreeResolution.augmentation A).comp (FreeResolution.boundary A) = 0 := by
    apply ext_basis
    rintro ⟨g, a⟩
    simp [FreeResolution.augmentation, FreeResolution.boundary, basis]
  exact congrArg (fun (f : E A →ₗ[ℤ] ℤ) => f x) h

@[simp] theorem project_vertical (x : M ⊗[ℤ] E A) : project M (vertical M x) = 0 := by
  simp only [project, LinearMap.comp_apply, TensorProduct.map_map, LinearMap.id_comp]
  have h : (FreeResolution.augmentation A).comp (FreeResolution.boundary A) = 0 :=
    LinearMap.ext boundary_augmentation
  rw [h, TensorProduct.map_zero_right, LinearMap.zero_apply, map_zero]

theorem vertical_contract (x : M ⊗[ℤ] V A) :
    vertical M (contract M x) = x - includeVertex M (project M x) := by
  induction x using TensorProduct.induction_on with
  | zero => simp
  | tmul x y =>
    simp only [TensorProduct.map_tmul, LinearMap.id_apply, FreeResolution.boundary_contraction,
      TensorProduct.tmul_sub, project, includeVertex, LinearMap.comp_apply, TensorProduct.rid_tmul,
      TensorProduct.comm_tmul, LinearEquiv.coe_coe, TensorProduct.mk_apply]
    let z := (FreeResolution.augmentation A) y
    let e := basis (1 : FreeGroup A)
    have h₁ := (TensorProduct.mk ℤ M (V A) x).map_smul z e
    have h₂ := ((TensorProduct.comm ℤ (V A) M).toLinearMap.comp
      (TensorProduct.mk ℤ (V A) M e)).map_smul z x
    simp only [LinearMap.comp_apply, LinearEquiv.coe_coe, TensorProduct.mk_apply,
      TensorProduct.comm_tmul] at h₁ h₂
    have he : (Finsupp.single (1 : FreeGroup A) z : V A) = z • e := by
      simp [e, basis, Finsupp.smul_single, smul_eq_mul]
    rw [← h₂] at h₁
    rw [← he] at h₁
    exact congrArg (fun t => x ⊗ₜ[ℤ] y - t) h₁
  | add x y hx hy => simp only [map_add, hx, hy]; abel

abbrev CModule {G : Type*} [Group G] (C : Complex G) (n : ℕ) := L (G × C.Q n)

noncomputable def bdZero {G : Type*} [Group G] (C : Complex G) :
    (CModule C 1 ⊗[ℤ] V A) × (CModule C 0 ⊗[ℤ] E A) →ₗ[ℤ] CModule C 0 ⊗[ℤ] V A :=
  (horizontal (C.d 0) (V A)).coprod (vertical (CModule C 0))

noncomputable def bdSucc {G : Type*} [Group G] (C : Complex G) (n : ℕ) :
    (CModule C (n + 2) ⊗[ℤ] V A) × (CModule C (n + 1) ⊗[ℤ] E A) →ₗ[ℤ]
      (CModule C (n + 1) ⊗[ℤ] V A) × (CModule C n ⊗[ℤ] E A) :=
  ((horizontal (C.d (n + 1)) (V A)).coprod
    ((-1 : ℤ) ^ (n + 1) • vertical (CModule C (n + 1)))).prod
      ((horizontal (C.d n) (E A)).comp (LinearMap.snd ℤ _ _))

@[simp] theorem bdZero_apply {G : Type*} [Group G] (C : Complex G)
    (x : (CModule C 1 ⊗[ℤ] V A) × (CModule C 0 ⊗[ℤ] E A)) :
    bdZero C x = horizontal (C.d 0) (V A) x.1 + vertical (CModule C 0) x.2 := rfl

@[simp] theorem bdSucc_apply {G : Type*} [Group G] (C : Complex G) (n : ℕ)
    (x : (CModule C (n + 2) ⊗[ℤ] V A) × (CModule C (n + 1) ⊗[ℤ] E A)) :
    bdSucc C n x =
      (horizontal (C.d (n + 1)) (V A) x.1 + (-1 : ℤ) ^ (n + 1) • vertical (CModule C (n + 1)) x.2,
      horizontal (C.d n) (E A) x.2) := rfl

theorem exactZero {G : Type*} [Group G] (C : Complex G) (hC : Res C)
    (x : CModule C 0 ⊗[ℤ] V A) (hx : augmentation (project _ x) = 0) :
    ∃ y, bdZero C y = x := by
  obtain ⟨y, hy⟩ := hC.zero _ hx
  refine ⟨(includeVertex _ y, contract _ x), ?_⟩
  rw [bdZero_apply]
  change horizontal _ _ (includeVertex _ y) + vertical _ (contract _ x) = x
  rw [include_horizontal, hy, vertical_contract]
  abel

theorem sign_twice (n : ℕ) :
    ((-1 : ℤ) ^ n) * ((-1 : ℤ) ^ n) = 1 := by
  rw [← mul_pow]
  norm_num

theorem solvePositive {G : Type*} [Group G] (C : Complex G) (hC : Res C) (n : ℕ)
    (a : CModule C (n + 1) ⊗[ℤ] V A) (b : CModule C n ⊗[ℤ] E A)
    (h : horizontal (C.d n) (V A) a + (-1 : ℤ) ^ n • vertical _ b = 0) :
    ∃ y, bdSucc C n y = (a, b) := by
  have hp := congrArg (project (CModule C n)) h
  rw [map_add, (project (CModule C n)).map_smul, project_vertical, smul_zero, add_zero,
    project_horizontal, map_zero] at hp
  obtain ⟨y, hy⟩ := hC.pos n _ hp
  refine ⟨(includeVertex _ y, (-1 : ℤ) ^ (n + 1) • contract _ a), ?_⟩
  rw [bdSucc_apply]
  apply Prod.ext
  · change horizontal _ _ (includeVertex _ y) +
      (-1 : ℤ) ^ (n + 1) • vertical _ ((-1 : ℤ) ^ (n + 1) • contract _ a) = a
    rw [map_smul, smul_smul, sign_twice, one_smul, include_horizontal, hy, vertical_contract]
    abel
  · change horizontal _ _ ((-1 : ℤ) ^ (n + 1) • contract _ a) = b
    have hc := congrArg (contract (CModule C n)) h
    rw [map_add, (contract (CModule C n)).map_smul, contract_vertical, map_zero] at hc
    rw [map_smul, ← contract_horizontal, add_eq_zero_iff_eq_neg.mp hc, smul_neg, smul_smul,
      pow_succ, mul_comm ((-1 : ℤ) ^ n) (-1), mul_assoc, sign_twice]
    simp



open scoped TensorProduct

end

section

variable {G : Type} [Group G] (C : Complex.{0, 0} G) (A : Type)

def vIndex (n : ℕ) :
    ((G × FreeGroup A) × C.Q n) ≃ (G × C.Q n) × FreeGroup A where
  toFun p := ((p.1.1, p.2), p.1.2)
  invFun p := ((p.1.1, p.2), p.1.2)
  left_inv _ := rfl
  right_inv _ := rfl

def eIndex (n : ℕ) :
    ((G × FreeGroup A) × (C.Q n × A)) ≃ (G × C.Q n) × (FreeGroup A × A) where
  toFun p := ((p.1.1, p.2.1), (p.1.2, p.2.2))
  invFun p := ((p.1.1, p.2.1), (p.1.2, p.2.2))
  left_inv _ := rfl
  right_inv _ := rfl

def sumIndex (n : ℕ) :
    ((G × FreeGroup A) × (C.Q (n + 1) ⊕ (C.Q n × A))) ≃
      ((G × C.Q (n + 1)) × FreeGroup A) ⊕ ((G × C.Q n) × (FreeGroup A × A)) where
  toFun p := p.2.elim (fun q => Sum.inl (vIndex C A (n + 1) (p.1, q)))
    (fun q => Sum.inr (eIndex C A n (p.1, q)))
  invFun p := p.elim (fun q => let z := (vIndex C A (n + 1)).symm q; (z.1, Sum.inl z.2))
    (fun q => let z := (eIndex C A n).symm q; (z.1, Sum.inr z.2))
  left_inv := by rintro ⟨g, q | q⟩ <;> rfl
  right_inv := by rintro (q | q) <;> rfl

abbrev Q (n : ℕ) : Type _ :=
  match n with
  | 0 => C.Q 0
  | n + 1 => C.Q (n + 1) ⊕ (C.Q n × A)


noncomputable def coordsZero : L ((G × FreeGroup A) × Q C A 0) ≃ₗ[ℤ] CModule C 0 ⊗[ℤ] V A :=
  (Finsupp.domLCongr (vIndex C A 0)).trans (finsuppTensorFinsupp' ℤ _ _).symm

noncomputable def coordsSucc (n : ℕ) : L ((G × FreeGroup A) × Q C A (n + 1)) ≃ₗ[ℤ]
    (CModule C (n + 1) ⊗[ℤ] V A) × (CModule C n ⊗[ℤ] E A) :=
  ((Finsupp.domLCongr (sumIndex C A n)).trans (Finsupp.sumFinsuppLEquivProdFinsupp ℤ)).trans
    ((finsuppTensorFinsupp' ℤ _ _).symm.prodCongr (finsuppTensorFinsupp' ℤ _ _).symm)

noncomputable def D (n : ℕ) : L ((G × FreeGroup A) × Q C A (n + 1)) →ₗ[ℤ]
    L ((G × FreeGroup A) × Q C A n) :=
  match n with
  | 0 => (coordsZero C A).symm.toLinearMap.comp ((bdZero (A := A) C).comp (coordsSucc C A 0).toLinearMap)
  | n + 1 => (coordsSucc C A n).symm.toLinearMap.comp ((bdSucc (A := A) C n).comp
      (coordsSucc C A (n + 1)).toLinearMap)

theorem horizontal_dd (n : ℕ) (W : Type*) [AddCommGroup W] [Module ℤ W]
    (x : CModule C (n + 2) ⊗[ℤ] W) :
    horizontal (C.d n) W (horizontal (C.d (n + 1)) W x) = 0 := by
  rw [horizontal_comp]
  have h : (C.d n).comp (C.d (n + 1)) = 0 := LinearMap.ext (C.dd n)
  rw [h, horizontal, TensorProduct.map_zero_left, LinearMap.zero_apply]

theorem raw_dd_zero (x : (CModule C 2 ⊗[ℤ] V A) × (CModule C 1 ⊗[ℤ] E A)) :
    bdZero (A := A) C (bdSucc (A := A) C 0 x) = 0 := by
  rw [bdZero_apply, bdSucc_apply]
  change horizontal (C.d 0) _ (horizontal (C.d 1) _ x.1 + (-1 : ℤ) ^ 1 • vertical (A := A) _ x.2) +
    vertical (A := A) _ (horizontal (C.d 0) _ x.2) = 0
  rw [map_add, (horizontal (C.d 0) (V A)).map_smul, horizontal_dd, vertical_horizontal, zero_add]
  simp

theorem raw_dd_succ (n : ℕ)
    (x : (CModule C (n + 3) ⊗[ℤ] V A) × (CModule C (n + 2) ⊗[ℤ] E A)) :
    bdSucc (A := A) C n (bdSucc (A := A) C (n + 1) x) = 0 := by
  rw [bdSucc_apply, bdSucc_apply]
  apply Prod.ext
  · change horizontal (C.d (n + 1)) _
      (horizontal (C.d (n + 2)) _ x.1 + (-1 : ℤ) ^ (n + 2) • vertical (A := A) _ x.2) +
      (-1 : ℤ) ^ (n + 1) • vertical (A := A) _ (horizontal (C.d (n + 1)) _ x.2) = 0
    rw [map_add, (horizontal (C.d (n + 1)) (V A)).map_smul, horizontal_dd,
      vertical_horizontal, zero_add, pow_succ, mul_neg_one, neg_smul, neg_add_cancel]
  · exact horizontal_dd C n (E A) x.2

theorem DD (n : ℕ) (x : L ((G × FreeGroup A) × Q C A (n + 2))) :
    D C A n (D C A (n + 1) x) = 0 := by
  cases n with
  | zero =>
    change (coordsZero C A).symm (bdZero (A := A) C (coordsSucc C A 0
      ((coordsSucc C A 0).symm (bdSucc (A := A) C 0 (coordsSucc C A 1 x))))) = 0
    rw [LinearEquiv.apply_symm_apply, raw_dd_zero, map_zero]
  | succ n =>
    change (coordsSucc C A n).symm (bdSucc (A := A) C n (coordsSucc C A (n + 1)
      ((coordsSucc C A (n + 1)).symm (bdSucc (A := A) C (n + 1) (coordsSucc C A (n + 2) x))))) = 0
    rw [LinearEquiv.apply_symm_apply, raw_dd_succ, map_zero]

@[simp] theorem coordsZero_basis (g : G) (v : FreeGroup A) (q : C.Q 0) :
    coordsZero C A (basis ((g, v), q)) = basis (g, q) ⊗ₜ[ℤ] basis v := by
  simp [coordsZero, basis, vIndex, finsuppTensorFinsupp'_symm_single_eq_single_one_tmul]

theorem sumFinsupp_inl {X Y : Type} (x : X) :
    Finsupp.sumFinsuppLEquivProdFinsupp ℤ (basis (Sum.inl (β := Y) x)) =
      (basis x, 0) := by
  classical
  apply Prod.ext <;> ext i
  · simp [basis, Finsupp.fst_sumFinsuppLEquivProdFinsupp]
  · simp [basis, Finsupp.snd_sumFinsuppLEquivProdFinsupp]

theorem sumFinsupp_inr {X Y : Type} (y : Y) :
    Finsupp.sumFinsuppLEquivProdFinsupp ℤ (basis (Sum.inr (α := X) y)) =
      (0, basis y) := by
  classical
  apply Prod.ext <;> ext i
  · simp [basis, Finsupp.fst_sumFinsuppLEquivProdFinsupp]
  · simp [basis, Finsupp.snd_sumFinsuppLEquivProdFinsupp]

@[simp] theorem coordsSucc_inl (n : ℕ) (g : G) (v : FreeGroup A) (q : C.Q (n + 1)) :
    coordsSucc C A n (basis ((g, v), Sum.inl q)) =
      (basis (g, q) ⊗ₜ[ℤ] basis v, 0) := by
  unfold coordsSucc
  simp only [LinearEquiv.trans_apply]
  rw [show Finsupp.domLCongr (sumIndex C A n) (basis ((g, v), Sum.inl q)) =
    (basis (Sum.inl ((g, q), v)) : L (((G × C.Q (n + 1)) × FreeGroup A) ⊕
      ((G × C.Q n) × (FreeGroup A × A)))) from Finsupp.domLCongr_single _ _ _]
  rw [sumFinsupp_inl]
  simp [basis, finsuppTensorFinsupp'_symm_single_eq_single_one_tmul]

@[simp] theorem coordsSucc_inr (n : ℕ) (g : G) (v : FreeGroup A) (q : C.Q n) (a : A) :
    coordsSucc C A n (basis ((g, v), Sum.inr (q, a))) =
      (0, basis (g, q) ⊗ₜ[ℤ] basis (v, a)) := by
  unfold coordsSucc
  simp only [LinearEquiv.trans_apply]
  rw [show Finsupp.domLCongr (sumIndex C A n) (basis ((g, v), Sum.inr (q, a))) =
    (basis (Sum.inr ((g, q), (v, a))) : L (((G × C.Q (n + 1)) × FreeGroup A) ⊕
      ((G × C.Q n) × (FreeGroup A × A)))) from Finsupp.domLCongr_single _ _ _]
  rw [sumFinsupp_inr]
  simp [basis, finsuppTensorFinsupp'_symm_single_eq_single_one_tmul]



open scoped TensorProduct

end

section

variable {G H A B : Type} [Group G] [Group H]
variable (C : Complex.{0, 0} G) (S : Complex.{0, 0} H)

noncomputable def tv (v : FreeGroup A) : V A →ₗ[ℤ] V A :=
  relabel (fun w => v * w)

noncomputable def te (v : FreeGroup A) : E A →ₗ[ℤ] E A :=
  relabel (fun w => (v * w.1, w.2))

theorem te_apply (v : FreeGroup A) (x : E A) :
    te v x = Finsupp.domCongr (FreeResolution.left A v) x := by
  rw [Finsupp.domCongr_apply, Finsupp.equivMapDomain_eq_mapDomain]
  rfl

theorem vertexMap_tv (f : FreeGroup A →* FreeGroup B) (v : FreeGroup A) :
    (FreeResolution.vertexMap f).comp (tv v) =
      (tv (f v)).comp (FreeResolution.vertexMap f) := by
  apply ext_basis
  intro z
  change relabel f (tv v (basis z)) = tv (f v) (relabel f (basis z))
  simp [tv]

theorem te_mul (v w : FreeGroup A) (x : E A) : te (v * w) x = te v (te w x) := by
  have h : te (v * w) = (te v).comp (te w) := by
    apply ext_basis
    intro z
    simp [te, mul_assoc]
  exact congrArg (fun (k : E A →ₗ[ℤ] E A) => k x) h

theorem edgeMap_te (f : FreeGroup A →* FreeGroup B) (v : FreeGroup A) :
    (FreeResolution.edgeMap f).comp (te v) =
      (te (f v)).comp (FreeResolution.edgeMap f) := by
  apply ext_basis
  rintro ⟨w,a⟩
  change FreeResolution.edgeMap f (te v (basis (w,a))) = te (f v) (FreeResolution.edgeMap f (basis (w,a)))
  rw [show te v (basis (w,a)) = basis (v * w,a) from relabel_basis _ _]
  simp only [FreeResolution.edgeMap, basis, Finsupp.linearCombination_single, one_smul]
  simp only [← te_apply, map_mul, te_mul]

theorem boundary_te (v : FreeGroup A) :
    (FreeResolution.boundary A).comp (te v) = (tv v).comp (FreeResolution.boundary A) := by
  apply ext_basis
  rintro ⟨w,a⟩
  change FreeResolution.boundary A (te v (basis (w,a))) = tv v (FreeResolution.boundary A (basis (w,a)))
  rw [show te v (basis (w,a)) = basis (v * w,a) from relabel_basis _ _]
  simp only [FreeResolution.boundary, basis, Finsupp.linearCombination_single, one_smul]
  change basis (v * w * FreeGroup.of a) - basis (v * w) =
    tv v (basis (w * FreeGroup.of a) - basis w)
  simp [tv, mul_assoc]

section Raw

variable {M₀ M₁ M₂ N₀ N₁ N₂ : Type}
  [AddCommGroup M₀] [Module ℤ M₀] [AddCommGroup M₁] [Module ℤ M₁]
  [AddCommGroup M₂] [Module ℤ M₂] [AddCommGroup N₀] [Module ℤ N₀]
  [AddCommGroup N₁] [Module ℤ N₁] [AddCommGroup N₂] [Module ℤ N₂]

noncomputable def pairMap (p : M₁ →ₗ[ℤ] N₁) (q : M₀ →ₗ[ℤ] N₀)
    (v : V A →ₗ[ℤ] V B) (e : E A →ₗ[ℤ] E B) :
    (M₁ ⊗[ℤ] V A) × (M₀ ⊗[ℤ] E A) →ₗ[ℤ] (N₁ ⊗[ℤ] V B) × (N₀ ⊗[ℤ] E B) :=
  ((TensorProduct.map p v).comp (LinearMap.fst ℤ _ _)).prod
    ((TensorProduct.map q e).comp (LinearMap.snd ℤ _ _))

@[simp] theorem pairMap_apply (p : M₁ →ₗ[ℤ] N₁) (q : M₀ →ₗ[ℤ] N₀)
    (v : V A →ₗ[ℤ] V B) (e : E A →ₗ[ℤ] E B) (x : (M₁ ⊗[ℤ] V A) × (M₀ ⊗[ℤ] E A)) :
    pairMap p q v e x = (TensorProduct.map p v x.1, TensorProduct.map q e x.2) := rfl

theorem horizontal_natural (d : M₁ →ₗ[ℤ] M₀) (d' : N₁ →ₗ[ℤ] N₀)
    (p : M₁ →ₗ[ℤ] N₁) (q : M₀ →ₗ[ℤ] N₀)
    {X Y : Type} [AddCommGroup X] [Module ℤ X] [AddCommGroup Y] [Module ℤ Y]
    (v : X →ₗ[ℤ] Y) (h : d'.comp p = q.comp d) (x : M₁ ⊗[ℤ] X) :
    horizontal d' Y (TensorProduct.map p v x) = TensorProduct.map q v (horizontal d X x) := by
  simp only [TensorProduct.map_map, LinearMap.id_comp, LinearMap.comp_id, h]

theorem vertical_natural (q : M₀ →ₗ[ℤ] N₀) (v : V A →ₗ[ℤ] V B)
    (e : E A →ₗ[ℤ] E B)
    (h : (FreeResolution.boundary B).comp e = v.comp (FreeResolution.boundary A))
    (x : M₀ ⊗[ℤ] E A) :
    vertical N₀ (TensorProduct.map q e x) = TensorProduct.map q v (vertical M₀ x) := by
  simp only [TensorProduct.map_map, LinearMap.id_comp, LinearMap.comp_id, h]

end Raw

theorem bdZero_natural (p : ∀ n, CModule C n →ₗ[ℤ] CModule S n)
    (v : V A →ₗ[ℤ] V B) (e : E A →ₗ[ℤ] E B)
    (hp : ∀ n, (S.d n).comp (p (n + 1)) = (p n).comp (C.d n))
    (he : (FreeResolution.boundary B).comp e = v.comp (FreeResolution.boundary A))
    (x : (CModule C 1 ⊗[ℤ] V A) × (CModule C 0 ⊗[ℤ] E A)) :
    bdZero S (pairMap (p 1) (p 0) v e x) = TensorProduct.map (p 0) v (bdZero C x) := by
  simp only [bdZero_apply, pairMap_apply, map_add, horizontal_natural _ _ _ _ _ (hp 0),
    vertical_natural _ _ _ he]

theorem bdSucc_natural (p : ∀ n, CModule C n →ₗ[ℤ] CModule S n)
    (v : V A →ₗ[ℤ] V B) (e : E A →ₗ[ℤ] E B)
    (hp : ∀ n, (S.d n).comp (p (n + 1)) = (p n).comp (C.d n))
    (he : (FreeResolution.boundary B).comp e = v.comp (FreeResolution.boundary A))
    (n : ℕ) (x : (CModule C (n + 2) ⊗[ℤ] V A) × (CModule C (n + 1) ⊗[ℤ] E A)) :
    bdSucc S n (pairMap (p (n + 2)) (p (n + 1)) v e x) =
      pairMap (p (n + 1)) (p n) v e (bdSucc C n x) := by
  simp only [bdSucc_apply, pairMap_apply, map_add, map_zsmul,
    horizontal_natural _ _ _ _ _ (hp (n + 1)), horizontal_natural _ _ _ _ _ (hp n),
    vertical_natural _ _ _ he]

noncomputable def tensorAt (p : ∀ n, CModule C n →ₗ[ℤ] CModule S n)
    (v : V A →ₗ[ℤ] V B) (e : E A →ₗ[ℤ] E B) (n : ℕ) :
    L ((G × FreeGroup A) × Q C A n) →ₗ[ℤ] L ((H × FreeGroup B) × Q S B n) :=
  match n with
  | 0 => (coordsZero S B).symm.toLinearMap.comp
      ((TensorProduct.map (p 0) v).comp (coordsZero C A).toLinearMap)
  | n + 1 => (coordsSucc S B n).symm.toLinearMap.comp
      ((pairMap (p (n + 1)) (p n) v e).comp (coordsSucc C A n).toLinearMap)

@[simp] theorem coords_tensorAt_zero (p : ∀ n, CModule C n →ₗ[ℤ] CModule S n)
    (v : V A →ₗ[ℤ] V B) (e : E A →ₗ[ℤ] E B) (x : L ((G × FreeGroup A) × Q C A 0)) :
    coordsZero S B (tensorAt C S p v e 0 x) = TensorProduct.map (p 0) v (coordsZero C A x) :=
  LinearEquiv.apply_symm_apply _ _

@[simp] theorem coords_tensorAt_succ (p : ∀ n, CModule C n →ₗ[ℤ] CModule S n)
    (v : V A →ₗ[ℤ] V B) (e : E A →ₗ[ℤ] E B) (n : ℕ)
    (x : L ((G × FreeGroup A) × Q C A (n + 1))) :
    coordsSucc S B n (tensorAt C S p v e (n + 1) x) =
      pairMap (p (n + 1)) (p n) v e (coordsSucc C A n x) :=
  LinearEquiv.apply_symm_apply _ _

@[simp] theorem coords_D_zero (x : L ((G × FreeGroup A) × Q C A 1)) :
    coordsZero C A (D C A 0 x) = bdZero C (coordsSucc C A 0 x) :=
  LinearEquiv.apply_symm_apply _ _

@[simp] theorem coords_D_succ (n : ℕ) (x : L ((G × FreeGroup A) × Q C A (n + 2))) :
    coordsSucc C A n (D C A (n + 1) x) = bdSucc C n (coordsSucc C A (n + 1) x) :=
  LinearEquiv.apply_symm_apply _ _

theorem tensorAt_comm (p : ∀ n, CModule C n →ₗ[ℤ] CModule S n)
    (v : V A →ₗ[ℤ] V B) (e : E A →ₗ[ℤ] E B)
    (hp : ∀ n, (S.d n).comp (p (n + 1)) = (p n).comp (C.d n))
    (he : (FreeResolution.boundary B).comp e = v.comp (FreeResolution.boundary A))
    (n : ℕ) (x : L ((G × FreeGroup A) × Q C A (n + 1))) :
    D S B n (tensorAt C S p v e (n + 1) x) = tensorAt C S p v e n (D C A n x) := by
  cases n with
  | zero =>
    apply (coordsZero S B).injective
    rw [coords_D_zero, coords_tensorAt_succ, coords_tensorAt_zero, coords_D_zero]
    exact bdZero_natural C S p v e hp he _
  | succ n =>
    apply (coordsSucc S B n).injective
    rw [coords_D_succ, coords_tensorAt_succ, coords_tensorAt_succ, coords_D_succ]
    exact bdSucc_natural C S p v e hp he n _

theorem tensorAt_tr (g : G) (v : FreeGroup A) (n : ℕ) :
    tensorAt C C (fun _ => tr g) (tv v) (te v) n = tr (g, v) := by
  apply ext_basis
  cases n with
  | zero =>
    rintro ⟨⟨g',v'⟩,q⟩
    apply (coordsZero C A).injective
    rw [coords_tensorAt_zero, tr_basis, coordsZero_basis, coordsZero_basis]
    simp [TensorProduct.map_tmul, tv]
  | succ n =>
    rintro ⟨⟨g',v'⟩,q | ⟨q,a⟩⟩ <;> apply (coordsSucc C A n).injective
    · rw [coords_tensorAt_succ, tr_basis, coordsSucc_inl, coordsSucc_inl]
      simp [TensorProduct.map_tmul, tv]
    · rw [coords_tensorAt_succ, tr_basis, coordsSucc_inr, coordsSucc_inr]
      simp [TensorProduct.map_tmul, te]

theorem D_eqv (n : ℕ) : Equivariant (MonoidHom.id (G × FreeGroup A)) (D C A n) := by
  rintro ⟨g,v⟩ x
  change D C A n (tr (g,v) x) = tr (g,v) (D C A n x)
  rw [← tensorAt_tr C g v (n + 1), ← tensorAt_tr C g v n]
  exact tensorAt_comm C C (fun _ => tr g) (tv v) (te v)
    (fun j => LinearMap.ext (C.d_eqv j g)) (boundary_te v) n x

@[simp] theorem project_tmul {M : Type} [AddCommGroup M] [mMod : Module ℤ M]
    (x : M) (y : V A) : project M (x ⊗ₜ[ℤ] y) = FreeResolution.augmentation A y • x := by
  rw [project, LinearMap.comp_apply, TensorProduct.map_tmul, LinearMap.id_apply,
    LinearEquiv.coe_coe, TensorProduct.rid_tmul]
  simpa only [Int.cast_id] using (Int.cast_smul_eq_zsmul ℤ (FreeResolution.augmentation A y) x)

theorem aug_coords_zero (x : L ((G × FreeGroup A) × Q C A 0)) :
    augmentation (project (CModule C 0) (coordsZero C A x)) = augmentation x := by
  have h : augmentation.comp ((project (CModule C 0)).comp (coordsZero C A).toLinearMap) =
      (augmentation : L ((G × FreeGroup A) × Q C A 0) →ₗ[ℤ] ℤ) := by
    apply ext_basis
    rintro ⟨⟨g,v⟩,q⟩
    simp only [LinearMap.comp_apply, LinearEquiv.coe_coe]
    rw [coordsZero_basis, project_tmul]
    rw [show FreeResolution.augmentation A (basis v) = 1 by simp [FreeResolution.augmentation, basis]]
    simp
  exact LinearMap.congr_fun h x

theorem D_aug (x : L ((G × FreeGroup A) × Q C A 1)) : augmentation (D C A 0 x) = 0 := by
  rw [← aug_coords_zero C (D C A 0 x), coords_D_zero, bdZero_apply, map_add,
    project_horizontal, project_vertical, add_zero, C.aug_d]

noncomputable abbrev complex : Complex.{0, 0} (G × FreeGroup A) where
  Q := Q C A
  d := D C A
  d_eqv := D_eqv C
  aug_d := D_aug C
  dd := DD C A

theorem res (hC : Res C) : Res (complex C (A := A)) where
  aug := by
    obtain ⟨x,hx⟩ := hC.aug
    refine ⟨(coordsZero C A).symm (includeVertex _ x), ?_⟩
    change augmentation ((coordsZero C A).symm (includeVertex _ x)) = 1
    rw [← aug_coords_zero C, LinearEquiv.apply_symm_apply, project_include, hx]
  zero x hx := by
    change augmentation x = 0 at hx
    obtain ⟨y,hy⟩ := exactZero C hC (coordsZero C A x) ((aug_coords_zero C x).trans hx)
    refine ⟨(coordsSucc C A 0).symm y, ?_⟩
    change D C A 0 ((coordsSucc C A 0).symm y) = x
    apply (coordsZero C A).injective
    rw [coords_D_zero, LinearEquiv.apply_symm_apply]
    exact hy
  pos n x hx := by
    have hzero : horizontal (C.d n) (V A) (coordsSucc C A n x).1 +
        (-1 : ℤ) ^ n • vertical (CModule C n) (coordsSucc C A n x).2 = 0 := by
      change D C A n x = 0 at hx
      cases n with
      | zero =>
        have h := congrArg (coordsZero C A) hx
        rw [coords_D_zero, map_zero, bdZero_apply] at h
        simpa only [pow_zero, one_smul] using h
      | succ n =>
        have h := congrArg (coordsSucc C A n) hx
        rw [coords_D_succ, map_zero, bdSucc_apply] at h
        exact congrArg Prod.fst h
    obtain ⟨y,hy⟩ := solvePositive C hC n _ _ hzero
    refine ⟨(coordsSucc C A (n + 1)).symm y, ?_⟩
    change D C A (n + 1) ((coordsSucc C A (n + 1)).symm y) = x
    apply (coordsSucc C A n).injective
    rw [coords_D_succ, LinearEquiv.apply_symm_apply]
    exact hy




open scoped TensorProduct

variable {G H A B : Type} [Group G] [Group H]
end

section

variable {G H A B : Type} [Group G] [Group H]
variable {C : Complex.{0, 0} G} {S : Complex.{0, 0} H}
variable {f : G →* H} (M : Map f C S) (k : FreeGroup A →* FreeGroup B)

theorem project_natural {P R : Type} [AddCommGroup P] [Module ℤ P]
    [AddCommGroup R] [Module ℤ R] (p : P →ₗ[ℤ] R) (x : P ⊗[ℤ] V A) :
    project R (TensorProduct.map p (FreeResolution.vertexMap k) x) =
      p (project P x) := by
  have h : (FreeResolution.augmentation B).comp (FreeResolution.vertexMap k) =
      FreeResolution.augmentation A := by
    apply ext_basis
    intro a
    change FreeResolution.augmentation B (relabel k (basis a)) =
      FreeResolution.augmentation A (basis a)
    rw [relabel_basis]
    simp [FreeResolution.augmentation, basis]
  induction x using TensorProduct.induction_on with
  | zero => simp
  | tmul x y =>
    rw [TensorProduct.map_tmul, project_tmul, project_tmul,
      show FreeResolution.augmentation B (FreeResolution.vertexMap k y) =
        FreeResolution.augmentation A y from LinearMap.congr_fun h y, map_zsmul]
  | add x y hx hy => simp only [map_add, hx, hy]

theorem tensorAt_eqv (n : ℕ) :
    Equivariant (MonoidHom.prodMap f k)
      (tensorAt C S M.f (FreeResolution.vertexMap k) (FreeResolution.edgeMap k) n) := by
  rintro ⟨g,v⟩ x
  have h (j : ℕ) : (M.f j).comp (tr g) = (tr (f g)).comp (M.f j) :=
    LinearMap.ext (M.eqv j g)
  change _ = tr (f g, k v) _
  rw [← tensorAt_tr C g v n, ← tensorAt_tr S (f g) (k v) n]
  cases n with
  | zero =>
    apply (coordsZero S B).injective
    rw [coords_tensorAt_zero, coords_tensorAt_zero, coords_tensorAt_zero, coords_tensorAt_zero]
    simp only [TensorProduct.map_map, h, vertexMap_tv]
  | succ n =>
    apply (coordsSucc S B n).injective
    rw [coords_tensorAt_succ, coords_tensorAt_succ, coords_tensorAt_succ, coords_tensorAt_succ]
    simp only [pairMap_apply, TensorProduct.map_map, h, vertexMap_tv, edgeMap_te]

noncomputable def tensorMap : Map (MonoidHom.prodMap f k) (complex C (A := A)) (complex S (A := B)) where
  f := tensorAt C S M.f (FreeResolution.vertexMap k) (FreeResolution.edgeMap k)
  eqv := tensorAt_eqv M k
  aug x := by
    change augmentation (tensorAt C S M.f (FreeResolution.vertexMap k) (FreeResolution.edgeMap k) 0 x) =
      augmentation x
    rw [← aug_coords_zero S, coords_tensorAt_zero, project_natural, M.aug, aug_coords_zero]
  comm := tensorAt_comm C S M.f _ _
    (fun n => LinearMap.ext (M.comm n)) (LinearMap.ext (FreeResolution.boundary_edgeMap k))

noncomputable def orbitVertex (n : ℕ) :
    CModule C (n + 1) ⊗[ℤ] V A →ₗ[ℤ] L (Q C A (n + 1)) :=
  (relabel Sum.inl).comp (orbit.comp (project (CModule C (n + 1))))

noncomputable def orbitEdge (n : ℕ) :
    CModule C n ⊗[ℤ] E A →ₗ[ℤ] L (Q C A (n + 1)) :=
  (relabel Sum.inr).comp ((finsuppTensorFinsupp' ℤ (C.Q n) A).toLinearMap.comp
    (TensorProduct.map orbit (FreeResolution.edgeOrbit A)))

theorem orbit_coords_succ (n : ℕ) (x : L ((G × FreeGroup A) × Q C A (n + 1))) :
    orbit x = orbitVertex n (coordsSucc C A n x).1 + orbitEdge n (coordsSucc C A n x).2 := by
  have h := show (orbit : L ((G × FreeGroup A) × Q C A (n + 1)) →ₗ[ℤ] L (Q C A (n + 1))) =
      ((orbitVertex n).coprod (orbitEdge n)).comp (coordsSucc C A n).toLinearMap by
    apply ext_basis
    rintro ⟨⟨g,v⟩,q | ⟨q,a⟩⟩
    · simp only [LinearMap.comp_apply, LinearEquiv.coe_coe, LinearMap.coprod_apply]
      rw [coordsSucc_inl]
      simp only [map_zero, add_zero, orbitVertex, LinearMap.comp_apply]
      rw [project_tmul, show FreeResolution.augmentation A (basis v) = 1 by simp [FreeResolution.augmentation, basis]]
      simp [orbit]
    · simp only [LinearMap.comp_apply, LinearEquiv.coe_coe, LinearMap.coprod_apply]
      rw [coordsSucc_inr]
      simp only [map_zero, zero_add, orbitEdge, LinearMap.comp_apply, LinearEquiv.coe_coe]
      rw [TensorProduct.map_tmul,
        show FreeResolution.edgeOrbit A (basis (v,a)) = basis a from relabel_basis Prod.snd (v,a)]
      rw [show orbit (basis (g,q)) = basis q from relabel_basis Prod.snd (g,q)]
      rw [show finsuppTensorFinsupp' ℤ (C.Q n) A (basis q ⊗ₜ[ℤ] basis a) = basis (q,a) by
        simp [basis, finsuppTensorFinsupp'_single_tmul_single]]
      simp [orbit]
  exact LinearMap.congr_fun h x

-- The vertex component inherits vanishing from the original resolution.
-- The edge component vanishes because each generator maps into the commutator subgroup.
theorem tensorMap_kills (hk : ∀ a : A, k (FreeGroup.of a) ∈ commutator (FreeGroup B))
    (hM : ∀ n x, descend (M.f (n + 1)) x = 0)
    (n : ℕ) (x : L (Q C A (n + 1))) :
    descend ((tensorMap M k).f (n + 1)) x = 0 := by
  change orbit (tensorAt C S M.f (FreeResolution.vertexMap k) (FreeResolution.edgeMap k)
    (n + 1) (reps x)) = 0
  rw [orbit_coords_succ, coords_tensorAt_succ, pairMap_apply]
  simp only [orbitVertex, orbitEdge, LinearMap.comp_apply, LinearEquiv.coe_coe]
  rw [project_natural, ← descend_orbit (M.eqv (n + 1)), hM, map_zero, zero_add,
    TensorProduct.map_map]
  have h : (FreeResolution.edgeOrbit B).comp (FreeResolution.edgeMap k) = 0 :=
    LinearMap.ext (FreeResolution.edgeOrbit_edgeMap_eq_zero k hk)
  rw [h, TensorProduct.map_zero_right, LinearMap.zero_apply, map_zero, map_zero]




end
end StageChains.CayleyTensor


namespace StageChains

theorem barKills_of_factorization {G H : Type} [Group G] [Group H]
    {f : G →* G} {g : H →* H} {R : Complex.{0, 0} G}
    (hR : Res R) (M : Map f R R) (i : H →* G) (j : G →* H)
    (h : j.comp (f.comp i) = g) (n : ℕ)
    (hM : ∀ x, descend (M.f (n + 1)) x = 0) : OrbitKills (Bar.map g) n := by
  let P := comparison i (Bar.complex H) R hR
  let Q := comparison j R (Bar.complex H) (Bar.res H)
  let N := (P.comp M).comp Q
  have hh (x : L ((Bar.complex H).Q (n + 1))) (hx : descend ((Bar.complex H).d n) x = 0) :=
    same_on_orbit_cycles (Bar.map (j.comp (f.comp i))) N (Bar.res H) n x hx
  rw [← h]
  intro x hx
  have hz : descend (N.f (n + 1)) x = 0 := by
    change descend (((P.comp M).comp Q).f (n + 1)) x = 0
    rw [descend_comp, descend_comp, hM, map_zero]
  have he := hh x hx
  rw [hz, sub_zero] at he
  exact ⟨_, he.symm⟩

noncomputable abbrev trivial : Complex.{0, 0} PUnit.{1} where
  Q
    | 0 => PUnit
    | _ + 1 => PEmpty
  d _ := 0
  d_eqv _ _ _ := by simp
  aug_d _ := by simp
  dd _ _ := by simp

theorem trivial_pos_zero (n : ℕ) (x : L (PUnit.{1} × trivial.Q (n + 1))) : x = 0 := by
  exact Subsingleton.elim (α := L (PUnit.{1} × PEmpty.{1})) _ _

theorem trivial_res : Res trivial where
  aug := ⟨basis (PUnit.unit, PUnit.unit), augmentation_basis _⟩
  zero x hx := by
    refine ⟨0, ?_⟩
    change 0 = x
    change L (PUnit.{1} × PUnit.{1}) at x
    have h := show (augmentation : L (PUnit × PUnit) →ₗ[ℤ] ℤ) = Finsupp.lapply (PUnit.unit, PUnit.unit) by
      apply ext_basis
      rintro ⟨⟨⟩,⟨⟩⟩
      rw [augmentation_basis]
      simp [basis]
    rw [h] at hx
    ext ⟨⟨⟩,⟨⟩⟩
    exact hx.symm
  pos n x _ := ⟨0, by rw [trivial_pos_zero n x, map_zero]⟩

end StageChains

namespace OMA.Stages

open StageChains

def Tower : ℕ → Type
  | 0 => PUnit
  | m + 1 => Tower m × FreeGroup ℕ

instance towerGroup : (m : ℕ) → Group (Tower m)
  | 0 => inferInstanceAs (Group PUnit)
  | m + 1 =>
    letI := towerGroup m
    inferInstanceAs (Group (Tower m × FreeGroup ℕ))

def towerStep : (m : ℕ) → Tower m →* Tower m
  | 0 => MonoidHom.id _
  | m + 1 => (towerStep m).prodMap stepNat

noncomputable def towerComplex : (m : ℕ) → StageChains.Complex.{0, 0} (Tower m)
  | 0 => trivial
  | m + 1 => CayleyTensor.complex (towerComplex m)

theorem towerRes : ∀ m, Res (towerComplex m)
  | 0 => trivial_res
  | m + 1 => CayleyTensor.res (towerComplex m) (towerRes m)

noncomputable def towerMap : (m : ℕ) → Map (towerStep m) (towerComplex m) (towerComplex m)
  | 0 => Map.id _
  | m + 1 => CayleyTensor.tensorMap (towerMap m) stepNat

theorem towerMap_kills : ∀ m n (x : L ((towerComplex m).Q (n + 1))),
    descend ((towerMap m).f (n + 1)) x = 0
  | 0, n, x => by
    have : x = 0 := by
      exact Subsingleton.elim (α := L PEmpty.{1}) _ _
    rw [this, map_zero]
  | m + 1, n, x => CayleyTensor.tensorMap_kills (towerMap m) stepNat
      (fun a => mapIntoCommutator (FreeGroup.map (fun o : Option ℕ => o.elim 0 Nat.succ))
        (step_commutator (FreeGroup.of a))) (towerMap_kills m) n x

def towerEquiv : (m : ℕ) → Tower m ≃* Power (Fin m)
  | 0 =>
    { toFun := fun _ i => Fin.elim0 i
      invFun := fun _ => PUnit.unit
      left_inv := fun _ => Subsingleton.elim (α := PUnit.{1}) _ _
      right_inv := fun _ => funext (fun i => Fin.elim0 i)
      map_mul' := fun _ _ => funext (fun i => Fin.elim0 i) }
  | m + 1 =>
    { toFun := fun x => Fin.cons x.2 (towerEquiv m x.1)
      invFun := fun x => ((towerEquiv m).symm (Fin.tail x), x 0)
      left_inv := by
        rintro ⟨x,v⟩
        exact Prod.ext (by simp) (by simp)
      right_inv := by
        intro x
        simp
      map_mul' := by
        rintro ⟨x,v⟩ ⟨y,w⟩
        funext i
        refine Fin.cases ?_ (fun a => ?_) i
        · change Fin.cons (α := fun _ => FreeGroup ℕ) (v * w) (towerEquiv m (x * y)) 0 = _
          simp
        · change Fin.cons (α := fun _ => FreeGroup ℕ) (v * w) (towerEquiv m (x * y)) a.succ = _
          simp }

theorem towerEquiv_step : ∀ m (x : Tower m),
    towerEquiv m (towerStep m x) = powerStep (Fin m) (towerEquiv m x)
  | 0, _ => funext (fun i => Fin.elim0 i)
  | m + 1, ⟨x,v⟩ => by
    funext i
    refine Fin.cases ?_ (fun a => ?_) i
    · change Fin.cons (α := fun _ => FreeGroup ℕ) (stepNat v) (towerEquiv m (towerStep m x)) 0 =
        stepNat (Fin.cons (α := fun _ => FreeGroup ℕ) v (towerEquiv m x) 0)
      simp
    · change Fin.cons (α := fun _ => FreeGroup ℕ) (stepNat v) (towerEquiv m (towerStep m x)) a.succ =
        stepNat (Fin.cons (α := fun _ => FreeGroup ℕ) v (towerEquiv m x) a.succ)
      simp [towerEquiv_step m x, powerStep]

noncomputable def powerReindex {I J : Type} (e : I ≃ J) : Power J ≃* Power I where
  toFun x i := x (e i)
  invFun x j := x (e.symm j)
  left_inv x := by
    funext j
    simp
  right_inv x := by
    funext i
    simp
  map_mul' _ _ := rfl

end OMA.Stages

namespace OMA.Classifying

def E (G : Type u) :=
  { f : ℕ → Option G // {i | f i ≠ none}.Finite ∧ ∃ i, f i ≠ none }

instance {G : Type u} : Preorder (E G) where
  le a b := ∀ i g, a.val i = some g → b.val i = some g
  le_refl _ _ _ h := h
  le_trans _ _ _ hab hbc i g h := hbc i g (hab i g h)

instance {G : Type u} : TopologicalSpace (E G) := Topology.upperSet (E G)

instance {G : Type u} : Topology.IsUpperSet (E G) := ⟨rfl⟩

def singleton {G : Type u} (i : ℕ) (g : G) : E G := by
  refine ⟨fun j => if j = i then some g else none, ?_, ⟨i, by simp⟩⟩
  exact (Set.finite_singleton i).subset (by simp)

theorem singleton_le {G : Type u} {i : ℕ} {g : G} {a : E G}
    (h : a.val i = some g) : singleton i g ≤ a := by
  intro j b hb
  by_cases hj : j = i
  · subst j
    have := Option.some.inj (by simpa [singleton] using hb : some g = some b)
    subst b
    exact h
  · simp [singleton, hj] at hb

theorem eval_open {G : Type u} (i : ℕ) (g : G) :
    IsOpen { a : E G | a.val i = some g } :=
  Topology.IsUpperSet.isOpen_iff_isUpperSet.mpr (fun _ _ hab ha => hab i g ha)

noncomputable def stepPath {G : Type u} {a b : E G} (h : a ≤ b) : Path a b := by
  classical
  refine ⟨⟨fun t => if t = 0 then a else b, ?_⟩, by simp, by simp⟩
  rw [continuous_def]
  intro U hU
  have up := Topology.IsUpperSet.isOpen_iff_isUpperSet.mp hU
  by_cases ha : a ∈ U
  · have hb := up h ha
    convert isOpen_univ (X := unitInterval) using 1
    ext t
    by_cases ht : t = 0 <;> simp [ht, ha, hb]
  · by_cases hb : b ∈ U
    · convert (isClosed_singleton (x := (0 : unitInterval))).isOpen_compl using 1
      ext t
      by_cases ht : t = 0 <;> simp [ht, ha, hb]
    · convert isOpen_empty (X := unitInterval) using 1
      ext t
      by_cases ht : t = 0 <;> simp [ht, ha, hb]

def append {G : Type u} (a : E G) (i : ℕ) (g : G) : E G := by
  refine ⟨fun j => if j = i then some g else a.val j, ?_, ⟨i, by simp⟩⟩
  have hf := a.property.1.insert i
  apply hf.subset
  intro j hj
  by_cases h : j = i <;> simp_all

theorem le_append {G : Type u} (a : E G) (i : ℕ) (g : G)
    (hi : a.val i = none) : a ≤ append a i g := by
  intro j h hj
  have hji : j ≠ i := fun e => by subst j; rw [hi] at hj; contradiction
  simpa [append, hji] using hj

theorem join {G : Type u} (a b : E G) : Joined a b := by
  obtain ⟨i, hi⟩ := (a.property.1.union b.property.1).exists_notMem
  have hai : a.val i = none := by
    by_contra h
    exact hi (Or.inl h)
  have hbi : b.val i = none := by
    by_contra h
    exact hi (Or.inr h)
  obtain ⟨j, hj⟩ := a.property.2
  cases hg : a.val j with
  | none => contradiction
  | some g =>
    have ha : singleton i g ≤ append a i g := singleton_le (by simp [append])
    have hb : singleton i g ≤ append b i g := singleton_le (by simp [append])
    exact ⟨((stepPath (le_append a i g hai)).trans (stepPath ha).symm).trans
      ((stepPath hb).trans (stepPath (le_append b i g hbi)).symm)⟩

theorem homotopic_of_le {G : Type u} {A : Type*} [TopologicalSpace A] {f g : C(A, E G)}
    (h : ∀ a, f a ≤ g a) : ContinuousMap.Homotopic f g := by
  classical
  refine ⟨⟨⟨fun z => if z.1 = 0 then f z.2 else g z.2, ?_⟩,
    fun _ => by simp, fun _ => by simp⟩⟩
  rw [continuous_def]
  intro U hU
  have up := Topology.IsUpperSet.isOpen_iff_isUpperSet.mp hU
  have he : (fun z : unitInterval × A => if z.1 = 0 then f z.2 else g z.2) ⁻¹' U =
      univ ×ˢ (f ⁻¹' U) ∪ ({0} : Set unitInterval)ᶜ ×ˢ (g ⁻¹' U) := by
    ext z
    have hz : f z.2 ∈ U → g z.2 ∈ U := fun hf => up (h z.2) hf
    by_cases ht : z.1 = 0
    · simp [ht]
    · simp only [mem_preimage, ht, if_false, mem_union, mem_prod, mem_univ, true_and,
        mem_compl_iff, mem_singleton_iff, not_false_eq_true]
      exact ⟨Or.inr, fun hh => hh.elim hz id⟩
  rw [he]
  exact (isOpen_univ.prod (hU.preimage f.continuous)).union
    (isClosed_singleton.isOpen_compl.prod (hU.preimage g.continuous))

noncomputable def truncate {G : Type u} (S : Finset ℕ) (a : E G)
    (h : ∃ i ∈ S, a.val i ≠ none) : E G := by
  refine ⟨fun i => if i ∈ S then a.val i else none, ?_, ?_⟩
  · apply S.finite_toSet.subset
    intro i hi
    have hn : ¬ i ∉ S := fun he => hi (by simp [he])
    exact not_not.mp hn
  · obtain ⟨i, hi, hni⟩ := h
    exact ⟨i, by simp [hi, hni]⟩

theorem truncate_le {G : Type u} (S : Finset ℕ) (a : E G) (h) : truncate S a h ≤ a := by
  intro i g hi
  by_cases his : i ∈ S <;> simpa [truncate, his] using hi

theorem truncate_mono {G : Type u} (S : Finset ℕ) {a b : E G} (hab : a ≤ b) (ha hb) :
    truncate S a ha ≤ truncate S b hb := by
  intro i g hi
  by_cases his : i ∈ S
  · simpa [truncate, his] using hab i g (by simpa [truncate, his] using hi)
  · simp [truncate, his] at hi

theorem append_mono {G : Type u} {a b : E G} (hab : a ≤ b) (i : ℕ) (g : G) :
    append a i g ≤ append b i g := by
  intro j k hj
  by_cases hji : j = i
  · simpa [append, hji] using hj
  · simpa [append, hji] using hab j k (by simpa [append, hji] using hj)

theorem continuous_of_preserves_order_along {A : Type*} [TopologicalSpace A] {G : Type u}
    {f : C(A, E G)} {r : A → E G} (hr : ∀ x y, f x ≤ f y → r x ≤ r y) :
    Continuous r := by
  rw [continuous_def]
  intro U hU
  apply isOpen_iff_mem_nhds.mpr
  intro x hx
  have hv : IsOpen (f ⁻¹' Ici (f x)) :=
    (Topology.IsUpperSet.isOpen_iff_isUpperSet.mpr (fun _ _ hab ha => le_trans ha hab)
      : IsOpen (Ici (f x))).preimage f.continuous
  refine Filter.mem_of_superset (hv.mem_nhds (le_refl (f x))) ?_
  intro y hy
  exact Topology.IsUpperSet.isOpen_iff_isUpperSet.mp hU (hr x y hy) hx

theorem compact_nullhomotopic {G : Type u} {A : Type*} [TopologicalSpace A] [CompactSpace A]
    (f : C(A, E G)) (g : G) :
    ∃ e : E G, ContinuousMap.Homotopic f (ContinuousMap.const A e) := by
  classical
  let U (i : ℕ) : Set A := f ⁻¹' { a : E G | a.val i ≠ none }
  have hU (i : ℕ) : IsOpen (U i) := by
    apply IsOpen.preimage f.continuous
    apply Topology.IsUpperSet.isOpen_iff_isUpperSet.mpr
    intro a b hab ha
    cases h : a.val i with
    | none => exact (ha h).elim
    | some v => change b.val i ≠ none; simp [hab i v h]
  have hcover : (univ : Set A) ⊆ ⋃ i, U i := by
    intro a _
    obtain ⟨i, hi⟩ := (f a).property.2
    exact mem_iUnion.mpr ⟨i, hi⟩
  obtain ⟨S, hS⟩ := isCompact_univ.elim_finite_subcover U hU hcover
  have hs (a : A) : ∃ i ∈ S, (f a).val i ≠ none := by
    obtain ⟨i, hi⟩ := mem_iUnion.mp (hS (mem_univ a))
    obtain ⟨his, hia⟩ := mem_iUnion.mp hi
    exact ⟨i, his, hia⟩
  obtain ⟨i, hi⟩ := S.finite_toSet.exists_notMem
  change i ∉ S at hi
  let r : C(A, E G) := ⟨fun a => truncate S (f a) (hs a),
    continuous_of_preserves_order_along (f := f) (fun _ _ h => truncate_mono S h _ _)⟩
  let s : C(A, E G) := ⟨fun a => append (r a) i g,
    continuous_of_preserves_order_along (f := f) (fun x y h =>
      append_mono (truncate_mono S h (hs x) (hs y)) i g)⟩
  have hrf : ∀ a, r a ≤ f a := fun a => truncate_le S (f a) (hs a)
  have hrs : ∀ a, r a ≤ s a := fun a => le_append (r a) i g (by
    change (if i ∈ S then (f a).val i else none) = none
    rw [if_neg hi])
  have hcs : ∀ a, singleton i g ≤ s a := fun a => singleton_le (by
    change (if i = i then some g else (r a).val i) = some g
    rw [if_pos rfl])
  exact ⟨singleton i g, (homotopic_of_le hrf).symm.trans
    ((homotopic_of_le hrs).trans (homotopic_of_le hcs).symm)⟩

section Group

variable {G : Type u} [Group G]

def translate (g : G) (a : E G) : E G := by
  have he : {i | (a.val i).map (g * ·) ≠ none} = {i | a.val i ≠ none} := by
    ext i
    cases a.val i <;> simp
  refine ⟨fun i => (a.val i).map (g * ·), he ▸ a.property.1, ?_⟩
  obtain ⟨i, hi⟩ := a.property.2
  refine ⟨i, ?_⟩
  change i ∈ {i | (a.val i).map (g * ·) ≠ none}
  rw [he]
  exact hi

@[simp] theorem translate_apply (g : G) (a : E G) (i : ℕ) :
    (translate g a).val i = (a.val i).map (g * ·) := rfl

@[simp] theorem translate_one (a : E G) : translate 1 a = a := by
  apply Subtype.ext
  funext i
  cases h : a.val i <;> simp [h]

theorem translate_mul (g h : G) (a : E G) :
    translate (g * h) a = translate g (translate h a) := by
  apply Subtype.ext
  funext i
  cases ha : a.val i <;> simp [ha, mul_assoc]

theorem translate_mono (g : G) : Monotone (translate g : E G → E G) := by
  intro a b hab i z hz
  cases hai : a.val i with
  | none => simp [hai] at hz
  | some w => simpa [hai, hab i w hai] using hz

instance : MulAction G (E G) where
  smul := translate
  one_smul := translate_one
  mul_smul := translate_mul

instance : ContinuousConstSMul G (E G) :=
  ⟨fun g => Topology.IsUpperSet.monotone_iff_continuous.mp (translate_mono g)⟩

def translation (g : G) : E G ≃ₜ E G where
  toFun := translate g
  invFun := translate g⁻¹
  left_inv a := by rw [← translate_mul, inv_mul_cancel, translate_one]
  right_inv a := by rw [← translate_mul, mul_inv_cancel, translate_one]
  continuous_toFun := Topology.IsUpperSet.monotone_iff_continuous.mp (translate_mono g)
  continuous_invFun := Topology.IsUpperSet.monotone_iff_continuous.mp (translate_mono g⁻¹)

def orbit (G : Type u) [Group G] : Setoid (E G) where
  r a b := ∃ g : G, translate g a = b
  iseqv := ⟨
    fun a => ⟨1, translate_one a⟩,
    fun ⟨g, h⟩ => ⟨g⁻¹, by rw [← h, ← translate_mul, inv_mul_cancel, translate_one]⟩,
    fun ⟨g, hg⟩ ⟨h, hh⟩ => ⟨h * g, by rw [translate_mul, hg, hh]⟩⟩

abbrev B (G : Type u) [Group G] := Quotient (orbit G)

def proj : E G → B G := Quotient.mk _

@[simp] theorem proj_translate (g : G) (a : E G) : proj (translate g a) = proj a :=
  (Quotient.sound (s := orbit G) ⟨g, rfl⟩).symm

theorem proj_eq_iff {a b : E G} : proj a = proj b ↔ ∃ g : G, translate g a = b :=
  Quotient.eq

theorem quotientCover : IsQuotientCoveringMap (proj : E G → B G) G := by
  refine ⟨isQuotientMap_quotient_mk', inferInstance, ?_, ?_⟩
  · intro a b
    change proj a = proj b ↔ ∃ g : G, translate g b = a
    rw [eq_comm]
    exact proj_eq_iff
  · intro a
    obtain ⟨i, hi⟩ := a.property.2
    cases hg : a.val i with
    | none => contradiction
    | some g =>
      let U := { a : E G | a.val i = some g }
      refine ⟨U, (eval_open i g).mem_nhds hg, ?_⟩
      intro k
      rintro ⟨b, ⟨c, hc, rfl⟩, hb⟩
      change c.val i = some g at hc
      change (translate k c).val i = some g at hb
      rw [translate_apply, hc] at hb
      have hkg : k * g = 1 * g := (Option.some.inj hb).trans (one_mul g).symm
      exact mul_right_cancel hkg

instance : PathConnectedSpace (E G) := ⟨⟨singleton 0 1⟩, join⟩

theorem nontrivialPi [Nontrivial G] :
    Nontrivial (HomotopyGroup.Pi 1 (B G) (proj (singleton 0 (1 : G)))) := by
  let a := singleton 0 (1 : G)
  have h := (quotientCover (G := G)).fundamentalGroupToMulOpposite_surjective
    (x := proj a) ⟨a, rfl⟩
  haveI := Function.Surjective.nontrivial h
  exact (HomotopyGroup.pi1EquivFundamentalGroup (x := proj a)).symm.injective.nontrivial

theorem translate_free (g : G) (a : E G) (h : translate g a = a) : g = 1 := by
  obtain ⟨i, hi⟩ := a.property.2
  cases hg : a.val i with
  | none => contradiction
  | some v =>
    have hr := congrArg (fun x : E G => x.val i) h
    change (translate g a).val i = a.val i at hr
    rw [translate_apply, hg] at hr
    exact mul_right_cancel ((Option.some.inj hr).trans (one_mul v).symm)

def pMap : C(E G, B G) := ⟨proj, isQuotientMap_quotient_mk'.continuous⟩

theorem lift_surj {A : Type*} [TopologicalSpace A] [SimplyConnectedSpace A]
    [LocallyPathConnectedSpace A] :
    Function.Surjective (fun F : C(A, E G) => pMap.comp F) := by
  intro f
  let a₀ : A := Classical.choice inferInstance
  obtain ⟨e, he⟩ := (quotientCover (G := G)).surjective (f a₀)
  obtain ⟨F, hF, _⟩ :=
    (quotientCover (G := G)).isCoveringMap.existsUnique_continuousMap_lifts f a₀ e he
  exact ⟨F, ContinuousMap.ext fun a => congrFun hF.2 a⟩

theorem lifts_translate {A : Type*} [TopologicalSpace A] [SimplyConnectedSpace A]
    [LocallyPathConnectedSpace A] (F₁ F₂ : C(A, E G)) (h : pMap.comp F₁ = pMap.comp F₂) :
    ∃! g : G, ∀ a, translate g (F₁ a) = F₂ a := by
  let a₀ : A := Classical.choice inferInstance
  obtain ⟨g, hg⟩ := proj_eq_iff.mp (ContinuousMap.congr_fun h a₀)
  let f : C(A, B G) := pMap.comp F₂
  let tr : C(E G, E G) := ⟨translate g, (translation g).continuous⟩
  let F : C(A, E G) := tr.comp F₁
  obtain ⟨F₀, _, hF₀⟩ :=
    (quotientCover (G := G)).isCoveringMap.existsUnique_continuousMap_lifts f a₀ (F₂ a₀) rfl
  have h₁ : F = F₀ := hF₀ F ⟨hg, funext fun a =>
    (proj_translate g (F₁ a)).trans (ContinuousMap.congr_fun h a)⟩
  have h₂ : F₂ = F₀ := hF₀ F₂ ⟨rfl, rfl⟩
  have he : ∀ a, translate g (F₁ a) = F₂ a :=
    fun a => ContinuousMap.congr_fun (h₁.trans h₂.symm) a
  refine ⟨g, he, fun k hk => ?_⟩
  have hfix : translate (g⁻¹ * k) (F₁ a₀) = F₁ a₀ := by
    rw [translate_mul, hk, ← hg, ← translate_mul, inv_mul_cancel, translate_one]
  have hgk := translate_free _ _ hfix
  exact (inv_mul_eq_one.mp hgk).symm

def prodProj (I : Type*) : C(I → E G, I → B G) :=
  ⟨fun x i => proj (x i), continuous_pi fun _ => pMap.continuous.comp (continuous_apply _)⟩

theorem prod_lift_surj {I A : Type*} [TopologicalSpace A] [SimplyConnectedSpace A]
    [LocallyPathConnectedSpace A] :
    Function.Surjective (fun F : C(A, I → E G) => (prodProj I).comp F) := by
  intro f
  have h (i : I) : ∃ F : C(A, E G),
      pMap.comp F = ⟨fun a => f a i, (continuous_apply i).comp f.continuous⟩ :=
    lift_surj _
  choose F hF using h
  refine ⟨⟨fun a i => F i a, continuous_pi fun i => (F i).continuous⟩, ?_⟩
  apply ContinuousMap.ext
  intro a
  funext i
  exact ContinuousMap.congr_fun (hF i) a

theorem singular_lift_surj {I : Type} (n : ℕ) :
    Function.Surjective (fun F : C(stdSimplex ℝ (Fin (n + 1)), I → E G) =>
      (prodProj I).comp F) := by
  letI := (convex_stdSimplex ℝ (Fin (n + 1))).contractibleSpace ⟨_, single_mem_stdSimplex ℝ 0⟩
  letI := (convex_stdSimplex ℝ (Fin (n + 1))).locallyPathConnectedSpace _
  exact prod_lift_surj

instance : PathConnectedSpace (B G) :=
  isQuotientMap_quotient_mk'.surjective.pathConnectedSpace pMap.continuous

theorem prod_lifts_translate {I A : Type*} [TopologicalSpace A] [SimplyConnectedSpace A]
    [LocallyPathConnectedSpace A] (F₁ F₂ : C(A, I → E G))
    (h : (prodProj I).comp F₁ = (prodProj I).comp F₂) :
    ∃! g : I → G, ∀ a i, translate (g i) (F₁ a i) = F₂ a i := by
  have hc (i : I) : ∃! g : G, ∀ a, translate g (F₁ a i) = F₂ a i := by
    let f (j : C(A, I → E G)) : C(A, E G) :=
      ⟨fun a => j a i, (continuous_apply i).comp j.continuous⟩
    exact lifts_translate (f F₁) (f F₂)
      (ContinuousMap.ext fun a => congrFun (ContinuousMap.congr_fun h a) i)
  choose g hg using hc
  exact ⟨g, fun a i => (hg i).1 a, fun k hk => funext fun i =>
    (hg i).2 (k i) (fun a => hk a i)⟩

end Group

theorem compact_power_nullhomotopic {G : Type u} [Nonempty G] {I A : Type*}
    [TopologicalSpace A] [CompactSpace A] (f : C(A, I → E G)) :
    ∃ p : I → E G, ContinuousMap.Homotopic f (ContinuousMap.const A p) := by
  have hc (i : I) := compact_nullhomotopic
    (⟨fun a => f a i, (continuous_apply i).comp f.continuous⟩ : C(A, E G))
    (Classical.choice (show Nonempty G from inferInstance))
  choose p hp using hc
  let H (i : I) := Classical.choice (hp i)
  refine ⟨p, ⟨⟨⟨fun z i => H i z, continuous_pi fun i => (H i).continuous⟩, ?_, ?_⟩⟩⟩
  · intro a
    exact funext fun i => (H i).map_zero_left a
  · intro a
    exact funext fun i => (H i).map_one_left a

end OMA.Classifying


open CategoryTheory CategoryTheory.Limits AlgebraicTopology Opposite


namespace SingularBasis

abbrev R : ModuleCat.{u} ℤ := ModuleCat.of ℤ (ULift.{u} ℤ)
noncomputable abbrev K : TopCat.{u} ⥤ ChainComplex (ModuleCat.{u} ℤ) ℕ := (singularChainComplexFunctor (ModuleCat.{u} ℤ)).obj R
noncomputable abbrev chains (X : TopCat.{u}) : ChainComplex (ModuleCat.{u} ℤ) ℕ := (TopCat.toSSet.obj X).chainComplex R

abbrev Basis (X : TopCat.{u}) (n : ℕ) :=
  (TopCat.toSSet.obj X).obj (op (SimplexCategory.mk n))

noncomputable def cofan (X : TopCat.{u}) (n : ℕ) :
    Cofan (fun _ : Basis X n => R) :=
  Cofan.mk (ModuleCat.of ℤ (Basis X n →₀ ℤ)) (fun s => ModuleCat.ofHom {
    toFun := fun z => Finsupp.single s z.down
    map_add' := fun x y => Finsupp.single_add _ _ _
    map_smul' := fun c x => by
      change Finsupp.single s (c • x.down) = c • Finsupp.single s x.down
      rw [Finsupp.smul_single] })

noncomputable def desc (X : TopCat.{u}) (n : ℕ) (s : Cofan (fun _ : Basis X n => R)) :
    (cofan X n).pt ⟶ s.pt := by
  letI : Module ℤ s.pt := s.pt.isModule
  exact ModuleCat.ofHom (Finsupp.linearCombination ℤ (fun j => (s.inj j).hom ⟨1⟩))

theorem desc_inj (X : TopCat.{u}) (n : ℕ) (s : Cofan (fun _ : Basis X n => R))
    (j : Basis X n) : (cofan X n).inj j ≫ desc X n s = s.inj j := by
  letI : Module ℤ s.pt := s.pt.isModule
  ext z
  change Finsupp.linearCombination ℤ (fun j => (s.inj j).hom ⟨1⟩) (Finsupp.single j z.down) = (s.inj j).hom z
  rw [Finsupp.linearCombination_single]
  have hz : z.down • (⟨1⟩ : ULift ℤ) = z := ULift.ext _ _ (mul_one z.down)
  exact ((s.inj j).hom.map_smul z.down ⟨1⟩).symm.trans (congrArg (s.inj j).hom hz)

noncomputable def cofanColimit (X : TopCat.{u}) (n : ℕ) : IsColimit (cofan X n) :=
  Cofan.IsColimit.mk (cofan X n) (desc X n) (desc_inj X n) (by
    intro s m hm
    apply ModuleCat.hom_ext
    apply Finsupp.lhom_ext'
    intro j
    apply LinearMap.ext
    intro z
    have h₁ := ConcreteCategory.congr_hom (hm j) (ULift.up z)
    have h₂ := ConcreteCategory.congr_hom (desc_inj X n s j) (ULift.up z)
    exact h₁.trans h₂.symm)


noncomputable def iso (X : TopCat.{u}) (n : ℕ) :
    (chains X).X n ≅ ModuleCat.of ℤ (Basis X n →₀ ℤ) :=
  ((TopCat.toSSet.obj X).isColimitChainComplexXCofan R n).coconePointUniqueUpToIso
    (cofanColimit X n)

theorem incl_iso (X : TopCat.{u}) (n : ℕ) (j : Basis X n) :
    (TopCat.toSSet.obj X).ιChainComplex j ≫ (iso X n).hom = (cofan X n).inj j := by
  exact ((TopCat.toSSet.obj X).isColimitChainComplexXCofan R n).fac _ (Discrete.mk j)

noncomputable abbrev map (X Y : TopCat.{u}) (f : X ⟶ Y) (n : ℕ) :
    (Basis X n →₀ ℤ) →ₗ[ℤ] (Basis Y n →₀ ℤ) :=
  Finsupp.lmapDomain ℤ ℤ ((TopCat.toSSet.map f).app (op (SimplexCategory.mk n)))

noncomputable abbrev d (X : TopCat.{u}) (n : ℕ) :
    (Basis X (n + 1) →₀ ℤ) →ₗ[ℤ] (Basis X n →₀ ℤ) :=
  Finsupp.linearCombination ℤ (fun j =>
    ∑ i : Fin (n + 2), (-1 : ℤ) ^ i.val • Finsupp.single ((TopCat.toSSet.obj X).δ i j) 1)

theorem iso_map (X Y : TopCat.{u}) (f : X ⟶ Y) (n : ℕ) :
    (SSet.chainComplexMap (TopCat.toSSet.map f) R).f n ≫ (iso Y n).hom = (iso X n).hom ≫ ModuleCat.ofHom (map X Y f n) := by
  apply SSet.chainComplex_hom_ext
  intro j
  change (TopCat.toSSet.obj X).ιChainComplex j ≫
    (SSet.chainComplexMap (TopCat.toSSet.map f) R).f n ≫ (iso Y n).hom =
    (TopCat.toSSet.obj X).ιChainComplex j ≫ (iso X n).hom ≫ ModuleCat.ofHom (map X Y f n)
  rw [← Category.assoc,
    SSet.ι_chainComplexMap_f (TopCat.toSSet.obj X) (TopCat.toSSet.obj Y) (TopCat.toSSet.map f) R (n := n) j,
    incl_iso Y n, ← Category.assoc, incl_iso X n]
  ext z
  change Finsupp.single ((TopCat.toSSet.map f).app _ j) z.down = map X Y f n (Finsupp.single j z.down)
  rw [Finsupp.lmapDomain_apply, Finsupp.mapDomain_single]

theorem iso_d (X : TopCat.{u}) (n : ℕ) :
    (chains X).d (n + 1) n ≫ (iso X n).hom =
      (iso X (n + 1)).hom ≫ ModuleCat.ofHom (d X n) := by
  apply SSet.chainComplex_hom_ext
  intro j
  change (TopCat.toSSet.obj X).ιChainComplex j ≫
    ((TopCat.toSSet.obj X).chainComplex R).d (n + 1) n ≫ (iso X n).hom =
    (TopCat.toSSet.obj X).ιChainComplex j ≫ (iso X (n + 1)).hom ≫ ModuleCat.ofHom (d X n)
  rw [← Category.assoc, SSet.ιChainComplex_d (TopCat.toSSet.obj X) (R := R) (n := n) j,
    Preadditive.sum_comp, ← Category.assoc, incl_iso X (n + 1)]
  simp only [Preadditive.zsmul_comp, incl_iso]
  apply ModuleCat.hom_ext
  apply LinearMap.ext
  intro z
  change (∑ x : Fin (n + 2), (-1 : ℤ) ^ x.val • (cofan X n).inj ((TopCat.toSSet.obj X).δ x j)).hom z = d X n (Finsupp.single j z.down)
  rw [Finsupp.linearCombination_single, Finset.smul_sum]
  simp only [ModuleCat.hom_sum, ModuleCat.hom_zsmul, LinearMap.sum_apply, LinearMap.smul_apply]
  apply Finset.sum_congr rfl
  intro i _
  change (-1 : ℤ) ^ i.val • Finsupp.single _ z.down = z.down • ((-1 : ℤ) ^ i.val • Finsupp.single _ 1)
  rw [smul_comm z.down, Finsupp.smul_single]
  simp

end SingularBasis

namespace SingularBasis

noncomputable abbrev equiv (X : TopCat.{u}) (n : ℕ) :=
  (TopCat.toSSetObjEquiv X (op (SimplexCategory.mk n)))

theorem map_basis_apply {X Y : TopCat.{u}} (f : X ⟶ Y) (n : ℕ) (s : Basis X n)
    (a : stdSimplex ℝ (Fin (n + 1))) :
    equiv Y n ((TopCat.toSSet.map f).app _ s) a = f (equiv X n s a) := rfl

theorem map_injective {X Y : TopCat.{u}} {f : X ⟶ Y} (hf : Function.Injective f) (n : ℕ) :
    Function.Injective (map X Y f n) := by
  apply Finsupp.mapDomain_injective
  intro a b h
  apply (equiv X n).injective
  ext z
  apply hf
  exact congrArg (fun s : Basis Y n => equiv Y n s z) h

theorem iso_d_apply (X : TopCat.{u}) (n : ℕ) (c : (chains X).X (n + 1)) :
    (iso X n).hom ((chains X).d (n + 1) n c) = d X n ((iso X (n + 1)).hom c) :=
  ConcreteCategory.congr_hom (iso_d X n) c

theorem iso_map_apply {X Y : TopCat.{u}} (f : X ⟶ Y) (n : ℕ) (c : (chains X).X n) :
    (iso Y n).hom ((SSet.chainComplexMap (TopCat.toSSet.map f) R).f n c) =
      map X Y f n ((iso X n).hom c) :=
  ConcreteCategory.congr_hom (iso_map X Y f n) c

theorem d_naturality {X Y : TopCat.{u}} (f : X ⟶ Y) (n : ℕ) (c : Basis X (n + 1) →₀ ℤ) :
    d Y n (map X Y f (n + 1) c) = map X Y f n (d X n c) := by
  let a := (iso X (n + 1)).inv c
  have ha : (iso X (n + 1)).hom a = c :=
    ConcreteCategory.congr_hom (iso X (n + 1)).inv_hom_id c
  have h := ConcreteCategory.congr_hom
    ((SSet.chainComplexMap (TopCat.toSSet.map f) R).comm (n + 1) n) a
  rw [← ha, ← iso_map_apply, ← iso_d_apply, ← iso_d_apply, ← iso_map_apply]
  exact congrArg (fun b => (iso Y n).hom b) h

theorem dd (X : TopCat.{u}) (n : ℕ) (c : Basis X (n + 2) →₀ ℤ) :
    d X n (d X (n + 1) c) = 0 := by
  let a := (iso X (n + 2)).inv c
  have ha : (iso X (n + 2)).hom a = c :=
    ConcreteCategory.congr_hom (iso X (n + 2)).inv_hom_id c
  rw [← ha, ← iso_d_apply, ← iso_d_apply]
  have h := ConcreteCategory.congr_hom ((chains X).d_comp_d (n + 2) (n + 1) n) a
  change (chains X).d (n + 1) n ((chains X).d (n + 2) (n + 1) a) = 0 at h
  rw [h, map_zero]

theorem element_exact_iff (X : TopCat.{u}) (n : ℕ) :
    (chains X).ExactAt (n + 1) ↔
      ∀ c : Basis X (n + 1) →₀ ℤ, d X n c = 0 → ∃ b, d X (n + 1) b = c := by
  rw [HomologicalComplex.exactAt_iff' (K := chains X) (i := n + 2) (j := n + 1) (k := n) (ComplexShape.prev_eq' _ (by rfl)) (ComplexShape.next_eq' _ (by rfl))]
  change (ShortComplex.mk ((chains X).d (n + 2) (n + 1)) ((chains X).d (n + 1) n)
    ((chains X).d_comp_d (n + 2) (n + 1) n)).Exact ↔ _
  rw [ShortComplex.moduleCat_exact_iff]
  constructor
  · intro h c hc
    let x := (iso X (n + 1)).inv c
    have hx : (iso X (n + 1)).hom x = c :=
      ConcreteCategory.congr_hom (iso X (n + 1)).inv_hom_id c
    have hz : (chains X).d (n + 1) n x = 0 := by
      apply (ModuleCat.mono_iff_injective (iso X n).hom).mp inferInstance
      rw [iso_d_apply, hx, hc, map_zero]
    obtain ⟨y, hy⟩ := h x hz
    change (chains X).d (n + 2) (n + 1) y = x at hy
    exact ⟨(iso X (n + 2)).hom y, by rw [← iso_d_apply, hy, hx]⟩
  · intro h x hx
    change (chains X).d (n + 1) n x = 0 at hx
    obtain ⟨b, hb⟩ := h ((iso X (n + 1)).hom x) (by rw [← iso_d_apply, hx, map_zero])
    let y := (iso X (n + 2)).inv b
    have hy : (iso X (n + 2)).hom y = b :=
      ConcreteCategory.congr_hom (iso X (n + 2)).inv_hom_id b
    refine ⟨y, ?_⟩
    apply (ModuleCat.mono_iff_injective (iso X (n + 1)).hom).mp inferInstance
    change (iso X (n + 1)).hom ((chains X).d (n + 2) (n + 1) y) = _
    rw [iso_d_apply, hy, hb]

theorem chain_lifts_to_compact (X : TopCat.{u}) (n : ℕ) (c : Basis X n →₀ ℤ) :
    ∃ S : Set X, IsCompact S ∧ ∃ b : Basis (TopCat.of S) n →₀ ℤ,
      map (TopCat.of S) X (TopCat.ofHom ⟨Subtype.val, continuous_subtype_val⟩) n b = c := by
  classical
  let S : Set X := ⋃ s : ↥c.support, Set.range (equiv X n s.val)
  have hS : IsCompact S :=
    isCompact_iUnion fun s => isCompact_range (equiv X n s.val).continuous
  let u : ↥c.support → Basis (TopCat.of S) n := fun s =>
    (equiv (TopCat.of S) n).symm ⟨fun p => ⟨equiv X n s.val p,
      Set.mem_iUnion.mpr ⟨s, Set.mem_range_self p⟩⟩, (equiv X n s.val).continuous.subtype_mk _⟩
  refine ⟨S, hS, c.sum (fun s z => if h : s ∈ c.support then Finsupp.single (u ⟨s, h⟩) z else 0), ?_⟩
  rw [Finsupp.sum, map_sum]
  conv_rhs => rw [← Finsupp.sum_single c, Finsupp.sum]
  apply Finset.sum_congr rfl
  intro s hs
  rw [dif_pos hs, Finsupp.lmapDomain_apply, Finsupp.mapDomain_single]
  congr 1

theorem homotopic_maps_difference_boundary {X Y : TopCat.{u}} {f g : X ⟶ Y}
    (H : TopCat.Homotopy f g) (n : ℕ) (c : Basis X (n + 1) →₀ ℤ) (hc : d X n c = 0) :
    ∃ b, d Y (n + 1) b = map X Y f (n + 1) c - map X Y g (n + 1) c := by
  let x := (iso X (n + 1)).inv c
  have hx : (iso X (n + 1)).hom x = c :=
    ConcreteCategory.congr_hom (iso X (n + 1)).inv_hom_id c
  have hz : (chains X).d (n + 1) n x = 0 := by
    apply (ModuleCat.mono_iff_injective (iso X n).hom).mp inferInstance
    rw [iso_d_apply, hx, hc, map_zero]
  let A : Homotopy (SSet.chainComplexMap (TopCat.toSSet.map f) R.{u})
      (SSet.chainComplexMap (TopCat.toSSet.map g) R.{u}) :=
    H.singularChainComplexFunctorObjMap R.{u}
  have he := A.comm (n + 1)
  rw [dNext_nat _ _ _ _, prevD_eq A.hom (show (ComplexShape.down ℕ).Rel (n + 2) (n + 1) from rfl)] at he
  have h := ConcreteCategory.congr_hom he x
  change (SSet.chainComplexMap (TopCat.toSSet.map f) R).f (n + 1) x =
    A.hom n (n + 1) ((chains X).d (n + 1) n x) +
      (chains Y).d (n + 2) (n + 1) (A.hom (n + 1) (n + 2) x) +
      (SSet.chainComplexMap (TopCat.toSSet.map g) R).f (n + 1) x at h
  rw [hz, map_zero, zero_add] at h
  refine ⟨(iso Y (n + 2)).hom (A.hom (n + 1) (n + 2) x), ?_⟩
  rw [← hx, ← iso_d_apply, ← iso_map_apply, ← iso_map_apply, h, map_add, add_sub_cancel_right]

theorem map_comp {X Y Z : TopCat.{u}} (f : X ⟶ Y) (g : Y ⟶ Z)
    (n : ℕ) (c : Basis X n →₀ ℤ) :
    map X Z (f ≫ g) n c = map Y Z g n (map X Y f n c) := by
  change Finsupp.mapDomain _ c = Finsupp.mapDomain _ (Finsupp.mapDomain _ c)
  rw [← Finsupp.mapDomain_comp, TopCat.toSSet.map_comp]
  rfl

theorem compact_exact (X : TopCat.{u})
    (hX : ∀ (S : Set X) [CompactSpace S],
      ∃ x : X, ContinuousMap.Homotopic (⟨Subtype.val, continuous_subtype_val⟩ : C(S, X))
        (ContinuousMap.const S x)) (n : ℕ)
    (c : Basis X (n + 1) →₀ ℤ) (hc : d X n c = 0) :
    ∃ b, d X (n + 1) b = c := by
  obtain ⟨S, hS, a, ha⟩ := chain_lifts_to_compact X (n + 1) c
  let incl : TopCat.of S ⟶ X := TopCat.ofHom ⟨Subtype.val, continuous_subtype_val⟩
  have hz : d (TopCat.of S) n a = 0 := by
    apply map_injective (f := incl) Subtype.val_injective n
    rw [← d_naturality, ha, hc, map_zero]
  haveI : CompactSpace S := isCompact_iff_compactSpace.mp hS
  obtain ⟨x, ⟨H⟩⟩ := hX S
  let p : TopCat.of S ⟶ TopCat.of PUnit.{u+1} := TopCat.ofHom (ContinuousMap.const _ PUnit.unit)
  let s : TopCat.of PUnit.{u+1} ⟶ X := TopCat.ofHom (ContinuousMap.const _ x)
  obtain ⟨b, hb⟩ := homotopic_maps_difference_boundary
    (f := incl) (g := p ≫ s) H n a hz
  have hp := singularChainComplexFunctor_exactAt_of_totallyDisconnectedSpace
    (ModuleCat.{u} ℤ) (n + 1) R (TopCat.of PUnit.{u+1}) (Nat.succ_ne_zero n)
  have hz' : d (TopCat.of PUnit.{u+1}) n (map _ _ p (n + 1) a) = 0 := by
    rw [d_naturality, hz, map_zero]
  obtain ⟨b', hb'⟩ := (element_exact_iff _ n).mp hp _ hz'
  refine ⟨b + map _ _ s (n + 2) b', ?_⟩
  rw [map_add, hb, ha, d_naturality, hb', map_comp]
  exact sub_add_cancel _ _

end SingularBasis

namespace StageChains.SingularCover

open CategoryTheory CategoryTheory.Limits Opposite
open SingularBasis (Basis equiv)

universe t
variable {G : Type t} [Group G] {I : Type}

abbrev X (G : Type t) [Group G] (I : Type) := TopCat.of (I → OMA.Classifying.E G)
abbrev Y (G : Type t) [Group G] (I : Type) := TopCat.of (I → OMA.Classifying.B G)

def quotient : X G I ⟶ Y G I := TopCat.ofHom (OMA.Classifying.prodProj I)

def translation (g : I → G) : X G I ⟶ X G I :=
  TopCat.ofHom ⟨fun x i => OMA.Classifying.translate (g i) (x i),
    continuous_pi fun i => (OMA.Classifying.translation (g i)).continuous.comp (continuous_apply i)⟩

noncomputable abbrev qBasis (n : ℕ) : Basis (X G I) n → Basis (Y G I) n :=
  (TopCat.toSSet.map quotient).app _

noncomputable abbrev tBasis (g : I → G) (n : ℕ) : Basis (X G I) n → Basis (X G I) n :=
  (TopCat.toSSet.map (translation g)).app _

theorem q_surj (n : ℕ) : Function.Surjective (qBasis (G := G) (I := I) n) := by
  intro s
  obtain ⟨f, hf⟩ := OMA.Classifying.singular_lift_surj (G := G) (I := I) n (equiv _ n s)
  refine ⟨(equiv _ n).symm f, (equiv _ n).injective ?_⟩
  ext z
  rw [SingularBasis.map_basis_apply, Equiv.apply_symm_apply]
  exact congrFun (ContinuousMap.congr_fun hf z) _

theorem q_tr (g : I → G) (n : ℕ) (s : Basis (X G I) n) :
    qBasis n (tBasis g n s) = qBasis n s := by
  apply (equiv (Y G I) n).injective
  ext z i
  rw [SingularBasis.map_basis_apply, SingularBasis.map_basis_apply, SingularBasis.map_basis_apply]
  exact OMA.Classifying.proj_translate (g i) _

theorem t_mul (g h : I → G) (n : ℕ) (s : Basis (X G I) n) :
    tBasis (g * h) n s = tBasis g n (tBasis h n s) := by
  apply (equiv (X G I) n).injective
  ext z i
  simp only [tBasis, SingularBasis.map_basis_apply]
  exact OMA.Classifying.translate_mul _ _ _

theorem q_fiber (n : ℕ) (s r : Basis (X G I) n) (h : qBasis n s = qBasis n r) :
    ∃! g : I → G, tBasis g n s = r := by
  letI := (convex_stdSimplex ℝ (Fin (n + 1))).contractibleSpace
    ⟨_, single_mem_stdSimplex ℝ 0⟩
  letI := (convex_stdSimplex ℝ (Fin (n + 1))).locallyPathConnectedSpace _
  have he : (OMA.Classifying.prodProj I).comp (equiv _ n s) =
      (OMA.Classifying.prodProj I).comp (equiv _ n r) := by
    ext z i
    have h' := congrArg (fun b : Basis (Y G I) n => equiv _ n b z i) h
    exact h'
  obtain ⟨g, hg, hu⟩ := OMA.Classifying.prod_lifts_translate _ _ he
  refine ⟨g, (equiv (X G I) n).injective ?_, fun k hk => hu k ?_⟩
  · ext z i
    rw [SingularBasis.map_basis_apply]
    exact hg z i
  · intro z i
    exact congrArg (fun b : Basis (X G I) n => equiv _ n b z i) hk

noncomputable def lift (n : ℕ) (s : Basis (Y G I) n) : Basis (X G I) n :=
  Classical.choose (q_surj n s)

theorem q_lift (n : ℕ) (s : Basis (Y G I) n) : qBasis n (lift n s) = s :=
  Classical.choose_spec (q_surj n s)

noncomputable def coord (n : ℕ) :
    ((I → G) × Basis (Y G I) n) ≃ Basis (X G I) n := by
  let F (p : (I → G) × Basis (Y G I) n) := tBasis p.1 n (lift n p.2)
  have hF (p : (I → G) × Basis (Y G I) n) : qBasis n (F p) = p.2 :=
    (q_tr _ _ _).trans (q_lift _ _)
  apply Equiv.ofBijective F
  constructor
  · rintro ⟨g, s⟩ ⟨h, r⟩ he
    have hsr : s = r := (hF _).symm.trans ((congrArg (qBasis n) he).trans (hF _))
    subst r
    obtain ⟨k, _, hk⟩ := q_fiber n (lift n s) (F (h, s)) ((q_lift n s).trans (hF (h, s)).symm)
    exact Prod.ext ((hk g he).trans (hk h rfl).symm) rfl
  · intro r
    obtain ⟨g, hg, _⟩ := q_fiber n (lift n (qBasis n r)) r (q_lift n _)
    exact ⟨(g, qBasis n r), hg⟩

noncomputable def coords (n : ℕ) :
    L ((I → G) × Basis (Y G I) n) ≃ₗ[ℤ] L (Basis (X G I) n) :=
  Finsupp.domLCongr (coord n)

theorem coords_basis (n : ℕ) (p : (I → G) × Basis (Y G I) n) :
    coords n (basis p) = basis (coord n p) := by simp [coords, basis]

theorem coords_tr (g : I → G) (n : ℕ) (x : L ((I → G) × Basis (Y G I) n)) :
    coords n (tr g x) = SingularBasis.map (X G I) (X G I) (translation g) n (coords n x) := by
  have h : (coords n).toLinearMap.comp (tr g) =
      (SingularBasis.map (X G I) (X G I) (translation g) n).comp (coords n).toLinearMap := by
    apply ext_basis
    intro p
    simp only [LinearMap.comp_apply, LinearEquiv.coe_coe, tr_basis, coords_basis]
    change basis (tBasis (g * p.1) n (lift n p.2)) =
      relabel (tBasis g n) (basis (tBasis p.1 n (lift n p.2)))
    rw [relabel_basis, t_mul]
  exact congrArg (fun (m : L ((I → G) × Basis (Y G I) n) →ₗ[ℤ] L (Basis (X G I) n)) => m x) h

theorem map_quotient (n : ℕ) (x : L ((I → G) × Basis (Y G I) n)) :
    SingularBasis.map (X G I) (Y G I) quotient n (coords n x) = orbit x := by
  have h : (SingularBasis.map (X G I) (Y G I) quotient n).comp (coords n).toLinearMap = orbit := by
    apply ext_basis
    intro p
    simp only [LinearMap.comp_apply, LinearEquiv.coe_coe, coords_basis]
    change relabel (qBasis n) (basis (tBasis p.1 n (lift n p.2))) = relabel Prod.snd (basis p)
    simp [q_tr, q_lift]
  exact congrArg (fun (m : L ((I → G) × Basis (Y G I) n) →ₗ[ℤ] L (Basis (Y G I) n)) => m x) h

theorem coords_aug (n : ℕ) (x : L ((I → G) × Basis (Y G I) n)) :
    augmentation (coords n x) = augmentation x := by
  have h : augmentation.comp (coords (G := G) (I := I) n).toLinearMap = augmentation := by
    apply ext_basis
    intro p
    simp [coords_basis]
  exact congrArg (fun (f : L ((I → G) × Basis (Y G I) n) →ₗ[ℤ] ℤ) => f x) h

theorem aug_d (Z : TopCat.{t}) (x : L (Basis Z 1)) :
    augmentation (SingularBasis.d Z 0 x) = 0 := by
  have h : augmentation.comp (SingularBasis.d Z 0) = 0 := by
    apply ext_basis
    intro s
    change augmentation (SingularBasis.d Z 0 (Finsupp.single s 1)) = 0
    rw [SingularBasis.d, Finsupp.linearCombination_single, one_smul]
    change augmentation (∑ i : Fin 2, (-1 : ℤ) ^ i.val • basis ((TopCat.toSSet.obj Z).δ i s)) = 0
    simp [Fin.sum_univ_two]
  exact congrArg (fun (f : L (Basis Z 1) →ₗ[ℤ] ℤ) => f x) h

theorem exactZero (Z : TopCat.{t}) [PathConnectedSpace Z] (x : L (Basis Z 0))
    (hx : augmentation x = 0) : ∃ y, SingularBasis.d Z 0 y = x := by
  let vert (i : Fin 1) : stdSimplex ℝ (Fin 1) := stdSimplex.vertex i
  let ev (s : Basis Z 0) := equiv Z 0 s (vert 0)
  have he : Function.Injective ev := by
    intro a b hab
    apply (equiv Z 0).injective
    ext z
    rw [Subsingleton.elim z (vert 0)]
    exact hab
  let s₀ : Basis Z 0 := (equiv Z 0).symm (ContinuousMap.const _ (Classical.choice inferInstance))
  let edge (s : Basis Z 0) : Basis Z 1 :=
    (equiv Z 1).symm ((PathConnectedSpace.somePath (ev s₀) (ev s)).toContinuousMap.comp
      ⟨stdSimplexHomeomorphUnitInterval, stdSimplexHomeomorphUnitInterval.continuous⟩)
  have hfaces (s : Basis Z 0) :
      (TopCat.toSSet.obj Z).δ (0 : Fin 2) (edge s) = s ∧
      (TopCat.toSSet.obj Z).δ (1 : Fin 2) (edge s) = s₀ := by
    constructor <;> apply he
    · change equiv Z 0 ((TopCat.toSSet.obj Z).δ (0 : Fin 2) (edge s)) (vert 0) = ev s
      rw [TopCat.toSSetObjEquiv_δ_apply, show stdSimplex.map (0 : Fin 2).succAbove (vert 0) =
        stdSimplex.vertex (1 : Fin 2) by rw [stdSimplex.map_vertex]; rfl]
      simpa only [edge, Equiv.apply_symm_apply, ContinuousMap.comp_apply, ContinuousMap.coe_mk,
        stdSimplexHomeomorphUnitInterval_one, Path.coe_toContinuousMap] using (PathConnectedSpace.somePath (ev s₀) (ev s)).target
    · change equiv Z 0 ((TopCat.toSSet.obj Z).δ (1 : Fin 2) (edge s)) (vert 0) = ev s₀
      rw [TopCat.toSSetObjEquiv_δ_apply, show stdSimplex.map (1 : Fin 2).succAbove (vert 0) =
        stdSimplex.vertex (0 : Fin 2) by rw [stdSimplex.map_vertex]; rfl]
      simpa only [edge, Equiv.apply_symm_apply, ContinuousMap.comp_apply, ContinuousMap.coe_mk,
        stdSimplexHomeomorphUnitInterval_zero, Path.coe_toContinuousMap] using (PathConnectedSpace.somePath (ev s₀) (ev s)).source
  have h : (SingularBasis.d Z 0).comp (relabel edge) =
      LinearMap.id - (LinearMap.toSpanSingleton ℤ _ (basis s₀)).comp augmentation := by
    apply ext_basis
    intro s
    simp only [LinearMap.comp_apply, relabel_basis, LinearMap.sub_apply, LinearMap.id_apply,
      augmentation_basis, LinearMap.toSpanSingleton_apply, one_smul]
    change SingularBasis.d Z 0 (Finsupp.single (edge s) 1) = _
    rw [SingularBasis.d, Finsupp.linearCombination_single, one_smul]
    simp [Fin.sum_univ_two, (hfaces s).1, (hfaces s).2, sub_eq_add_neg, basis]
  refine ⟨relabel edge x, ?_⟩
  have hh := congrArg (fun (m : L (Basis Z 0) →ₗ[ℤ] L (Basis Z 0)) => m x) h
  simpa only [LinearMap.comp_apply, LinearMap.sub_apply, LinearMap.id_apply,
    LinearMap.toSpanSingleton_apply, hx, zero_smul, sub_zero] using hh

noncomputable def D (n : ℕ) : L ((I → G) × Basis (Y G I) (n + 1)) →ₗ[ℤ]
    L ((I → G) × Basis (Y G I) n) :=
  (coords n).symm.toLinearMap.comp ((SingularBasis.d (X G I) n).comp (coords (n + 1)).toLinearMap)

theorem coords_D (n : ℕ) (x : L ((I → G) × Basis (Y G I) (n + 1))) :
    coords n (D n x) = SingularBasis.d (X G I) n (coords (n + 1) x) :=
  (coords n).apply_symm_apply _

noncomputable def complex (G : Type t) [Group G] (I : Type) : Complex (I → G) where
  Q := Basis (Y G I)
  d := D
  d_eqv n g x := by
    apply (coords n).injective
    rw [coords_D, coords_tr, coords_tr, coords_D, SingularBasis.d_naturality]
    rfl
  aug_d x := by
    rw [← coords_aug 0, coords_D, aug_d]
  dd n x := by
    apply (coords n).injective
    rw [coords_D, coords_D, SingularBasis.dd, map_zero]

theorem res : Res (complex G I) where
  aug := ⟨basis (1, (equiv (Y G I) 0).symm (ContinuousMap.const _ (fun _ => OMA.Classifying.proj
    (OMA.Classifying.singleton 0 1)))), augmentation_basis _⟩
  zero x hx := by
    have hz := exactZero (X G I) (coords 0 x) ((coords_aug 0 x).trans hx)
    obtain ⟨y, hy⟩ := hz
    refine ⟨(coords 1).symm y, (coords 0).injective ?_⟩
    change coords 0 (D 0 ((coords 1).symm y)) = _
    rw [coords_D, LinearEquiv.apply_symm_apply, hy]
  pos n x hx := by
    change L ((I → G) × Basis (Y G I) (n + 1)) at x
    have hc := congrArg (coords n) hx
    change coords n (D n x) = coords n 0 at hc
    rw [coords_D, map_zero] at hc
    obtain ⟨y, hy⟩ := SingularBasis.compact_exact (X G I)
      (fun _ _ => OMA.Classifying.compact_power_nullhomotopic _) n (coords (n + 1) x) hc
    refine ⟨(coords (n + 2)).symm y, (coords (n + 1)).injective ?_⟩
    change coords (n + 1) (D (n + 1) ((coords (n + 2)).symm y)) = _
    rw [coords_D, LinearEquiv.apply_symm_apply, hy]

theorem descend_d (n : ℕ) (x : L (Basis (Y G I) (n + 1))) :
    descend ((complex G I).d n) x = SingularBasis.d (Y G I) n x := by
  change orbit (D n (reps x)) = _
  rw [← map_quotient, coords_D, ← SingularBasis.d_naturality, map_quotient, orbit_reps]

end StageChains.SingularCover


namespace OMA

private def toPoint (X : Type u) [TopologicalSpace X] : C(X, PUnit.{u+1}) :=
  ⟨fun _ => PUnit.unit, continuous_const⟩

private theorem toPoint_degreeZero {X : Type u} [TopologicalSpace X] [PathConnectedSpace X] :
    IsIso (((AlgebraicTopology.singularHomologyFunctor (ModuleCat.{u} ℤ) 0).obj
      (ModuleCat.of ℤ (ULift.{u} ℤ))).map
      (TopCat.ofHom (toPoint X))) := by
  let R := ModuleCat.of ℤ (ULift.{u} ℤ)
  let H := (AlgebraicTopology.singularHomologyFunctor (ModuleCat.{u} ℤ) 0).obj R
  let f : TopCat.of X ⟶ TopCat.of PUnit.{u + 1} :=
    TopCat.ofHom (toPoint X)
  let s : TopCat.of PUnit.{u + 1} ⟶ TopCat.of X :=
    TopCat.ofHom ⟨fun _ => Classical.choice (show Nonempty X from inferInstance),
      continuous_const⟩
  have hs : s ≫ f = 𝟙 _ := by ext x
  have he : H.map s ≫ H.map f = 𝟙 _ := by rw [← H.map_comp, hs, H.map_id]
  haveI : Epi (H.map s ≫ H.map f) := he.symm ▸ inferInstanceAs (Epi (𝟙 _))
  haveI : Epi (H.map f) := epi_of_epi (H.map s) (H.map f)
  let eX : H.obj (TopCat.of X) ⟶ R := TopCat.singularHomology₀ε _ _
  let eP : H.obj (TopCat.of PUnit.{u + 1}) ⟶ R := TopCat.singularHomology₀ε _ _
  let g : R ⟶ R := inv eX ≫ H.map f ≫ eP
  haveI : IsIso eX := inferInstanceAs (IsIso (TopCat.singularHomology₀ε (TopCat.of X) R))
  haveI : IsIso eP := inferInstanceAs (IsIso (TopCat.singularHomology₀ε (TopCat.of PUnit) R))
  haveI : Epi g := by dsimp [g]; infer_instance
  haveI : IsIso g := by
    have hg := IsNoetherian.bijective_of_surjective_endomorphism g.hom
      ((ModuleCat.epi_iff_surjective g).mp inferInstance)
    let e := LinearEquiv.ofBijective g.hom hg
    refine ⟨⟨ModuleCat.ofHom e.symm.toLinearMap, ?_, ?_⟩⟩
    · ext x
      exact congrArg ULift.down (e.symm_apply_apply x)
    · ext x
      exact congrArg ULift.down (e.apply_symm_apply x)
  haveI : IsIso (H.map f ≫ eP) :=
    IsIso.of_isIso_comp_left (inv eX) (H.map f ≫ eP)
  exact IsIso.of_isIso_comp_right (H.map f) eP

open StageChains Stages in
private theorem stagePowerKills (I : Type) [Finite I] (n : ℕ) :
    StageChains.OrbitKills (StageChains.Bar.map (Stages.powerStep I)) n := by
  letI := Fintype.ofFinite I
  let m := Fintype.card I
  let e := (towerEquiv m).trans (powerReindex (Fintype.equivFin I))
  have he (x : Tower m) : e (towerStep m x) = powerStep I (e x) := by
    funext i
    exact congrFun (towerEquiv_step m x) (Fintype.equivFin I i)
  refine barKills_of_factorization (towerRes m) (towerMap m) e.symm.toMonoidHom
    e.toMonoidHom ?_ n (towerMap_kills m n)
  apply MonoidHom.ext
  intro x
  change e (towerStep m (e.symm x)) = powerStep I x
  rw [he, MulEquiv.apply_symm_apply]

private theorem positiveHomologyPower (I : Type) [Finite I] (n : ℕ) :
    CategoryTheory.Limits.IsZero (((AlgebraicTopology.singularHomologyFunctor
      (ModuleCat.{u} ℤ) (n + 1)).obj (ModuleCat.of ℤ (ULift.{u} ℤ))).obj
      (TopCat.of (I → Classifying.B (ULift.{u} Stages.G)))) := by
  let G := ULift.{u} Stages.G
  let X := TopCat.of (I → Classifying.B G)
  change CategoryTheory.Limits.IsZero ((SingularBasis.chains X).homology (n + 1))
  apply (HomologicalComplex.exactAt_iff_isZero_homology (SingularBasis.chains X) (n + 1)).mp
  apply (SingularBasis.element_exact_iff X n).mpr
  have hBar : StageChains.OrbitExact (StageChains.Bar.complex (I → G)) n :=
    Stages.barExact_limit n (stagePowerKills I n)
  have hCover := StageChains.orbitExact_of_comparison
    (StageChains.SingularCover.res (G := G) (I := I)) (StageChains.Bar.res _) n hBar
  intro x hx
  obtain ⟨y, hy⟩ := hCover x (by rw [StageChains.SingularCover.descend_d, hx] <;> rfl)
  exact ⟨y, (StageChains.SingularCover.descend_d (n + 1) y).symm.trans hy⟩

private theorem acyclicPower (I : Type) [Finite I] :
    IntegralHomologyIso (toPoint (I → Classifying.B (ULift.{u} Stages.G))) := by
  intro n
  cases n with
  | zero => exact toPoint_degreeZero
  | succ n =>
      refine (positiveHomologyPower I n).isIso ?_ _
      exact AlgebraicTopology.isZero_singularHomologyFunctor_of_totallyDisconnectedSpace
        (ModuleCat.{u} ℤ) (n + 1) (ModuleCat.of ℤ (ULift.{u} ℤ))
        (TopCat.of PUnit.{u + 1}) (Nat.succ_ne_zero n)

private def Coloring (n : ℕ) :=
  { c : FinPointed n → FinPointed 2 //
      c none = none ∧ ∀ j : Fin 2, ∃ i, c i = some j }

private instance (n : ℕ) : Finite (Coloring n) :=
  inferInstanceAs (Finite { c : FinPointed n → FinPointed 2 //
      c none = none ∧ ∀ j : Fin 2, ∃ i, c i = some j })

private theorem coloring_empty_one : IsEmpty (Coloring 1) := by
  constructor
  intro c
  obtain ⟨i, hi⟩ := c.property.2 0
  obtain ⟨j, hj⟩ := c.property.2 1
  cases i with
  | none => simp [c.property.1] at hi
  | some i =>
    cases j with
    | none => simp [c.property.1] at hj
    | some j =>
      have hij : i = j := Subsingleton.elim _ _
      subst j
      exact (by decide : (some (0 : Fin 2)) ≠ some 1) (hi.symm.trans hj)

private def pull {m n : ℕ} (f : BasedMap m n) (c : Coloring n) :
    FinPointed m → FinPointed 2 :=
  c.val ∘ f.val

private def full {m : ℕ} (c : FinPointed m → FinPointed 2) : Prop :=
  ∀ j : Fin 2, ∃ i, c i = some j

private noncomputable def colorMap (P : TopCat.{u}) (p : P)
    {m n : ℕ} (f : BasedMap m n) : C(Coloring m → P, Coloring n → P) := by
  classical
  refine ⟨fun x c => if h : full (pull f c) then
    x ⟨pull f c, (congrArg c.val f.property).trans c.property.1, h⟩ else p, ?_⟩
  apply continuous_pi
  intro c
  split
  · exact continuous_apply _
  · exact continuous_const

private noncomputable def colorSpace (P : TopCat.{u}) (p : P) : GammaSpace.{u} where
  obj n := TopCat.of (Coloring n → P)
  point _ _ := p
  map f := colorMap P p f
  map_point := by
    classical
    intro m n f
    funext c
    change (colorMap P p f (fun _ => p)) c = p
    simp [colorMap]
  map_id := by
    classical
    intro n
    ext x c
    have h : full (pull (BasedMap.id n) c) := c.property.2
    change (colorMap P p (BasedMap.id n) x) c = x c
    simp only [colorMap, ContinuousMap.coe_mk, dif_pos h]
    congr
  map_comp := by
    classical
    intro m n k g f
    ext x c
    change (colorMap P p (g.comp f) x) c =
      (colorMap P p g (colorMap P p f x)) c
    by_cases h : full (pull g c)
    · have hgc : pull f ⟨pull g c, (congrArg c.val g.property).trans c.property.1, h⟩ =
          pull (g.comp f) c := rfl
      simp only [colorMap, ContinuousMap.coe_mk, dif_pos h, hgc]
    · have hgf : ¬ full (pull (g.comp f) c) :=
        fun hh => h (fun j => let ⟨i, hi⟩ := hh j; ⟨f.val i, hi⟩)
      simp [colorMap, h, hgf]
  reduced := by
    change Subsingleton (Coloring 0 → P)
    constructor
    intro x y
    funext c
    obtain ⟨i, hi⟩ := c.property.2 0
    cases i with
    | none => simp [c.property.1] at hi
    | some i => exact Fin.elim0 i

private theorem colorSpace_homological (P : TopCat.{u}) (p : P)
    (h : ∀ (I : Type) [Finite I], IntegralHomologyIso (toPoint (I → P))) :
    HomologicallySpecial (colorSpace P p) := by
  intro m n d
  let H := (AlgebraicTopology.singularHomologyFunctor (ModuleCat.{u} ℤ) d).obj
    (ModuleCat.of ℤ (ULift.{u} ℤ))
  let e := Homeomorph.sumPiEquivProdPi (Coloring m) (Coloring n) (fun _ => P)
  let ei := TopCat.isoOfHomeo (X := TopCat.of (Coloring m ⊕ Coloring n → P))
    (Y := TopCat.of ((Coloring m → P) × (Coloring n → P))) e
  let f : (colorSpace P p).obj (m + n) ⟶ TopCat.of ((Coloring m → P) × (Coloring n → P)) :=
    TopCat.ofHom (segalMap (colorSpace P p) m n)
  let p₂ := TopCat.ofHom (toPoint ((Coloring m → P) × (Coloring n → P)))
  have hp₂ : ei.inv ≫ TopCat.ofHom (toPoint (Coloring m ⊕ Coloring n → P)) = p₂ := by
    ext x
  haveI hs : IsIso (H.map (TopCat.ofHom (toPoint (Coloring m ⊕ Coloring n → P)))) :=
    h _ d
  haveI ht : IsIso (H.map p₂) := by
    rw [← hp₂, H.map_comp]
    infer_instance
  have hf : f ≫ p₂ = TopCat.ofHom (toPoint (Coloring (m + n) → P)) := by
    ext x
  haveI hh : IsIso (H.map f ≫ H.map p₂) := by
    rw [← H.map_comp, hf]
    exact h _ d
  change IsIso (H.map f)
  exact IsIso.of_isIso_comp_right (H.map f) (H.map p₂)

private def givenColor : Coloring 2 :=
  ⟨id, rfl, fun j => ⟨some j, rfl⟩⟩

private theorem colorSpace_not_special (P : TopCat.{u}) (p : P)
    [Nontrivial (HomotopyGroup.Pi 1 P p)] :
    ¬ Special (colorSpace P p) := by
  intro h
  let f := segalMap (colorSpace P p) 1 1
  let x : (colorSpace P p).obj (1 + 1) := fun _ => p
  have hinj := ((h 1 1).2 x 0).1
  let diag : C(P, Coloring 2 → P) := ⟨fun y _ => y, continuous_pi fun _ => continuous_id⟩
  let ev : C(Coloring 2 → P, P) := ⟨fun y => y givenColor, continuous_apply _⟩
  have hsplit : ∀ a : HomotopyGroup.Pi 1 P p,
      homotopyGroupMap ev 1 (diag p) (homotopyGroupMap diag 1 p a) = a := by
    intro a
    refine Quotient.inductionOn a ?_
    intro a
    rfl
  letI : IsEmpty (Coloring 1) := coloring_empty_one
  haveI : Subsingleton ((colorSpace P p).obj 1) :=
    inferInstanceAs (Subsingleton (Coloring 1 → P))
  obtain ⟨a, b, hab⟩ := exists_pair_ne (HomotopyGroup.Pi 1 P p)
  apply hab
  rw [← hsplit a, ← hsplit b]
  apply congrArg (homotopyGroupMap ev 1 (diag p))
  apply hinj
  change homotopyGroupMap f 1 x (homotopyGroupMap diag 1 p a) =
    homotopyGroupMap f 1 x (homotopyGroupMap diag 1 p b)
  refine Quotient.inductionOn₂ a b ?_
  intro a b
  apply congrArg Quotient.mk''
  apply Subtype.ext
  apply ContinuousMap.ext
  intro t
  exact Subsingleton.elim _ _

end OMA

theorem OMA.solution : type_of% @OMA.S_mo_312383.main := by
  let P := TopCat.of (Classifying.B (ULift Stages.G))
  let p : P := Classifying.proj (Classifying.singleton 0 1)
  letI : Nontrivial (HomotopyGroup.Pi 1 P p) := Classifying.nontrivialPi
  exact ⟨colorSpace P p, colorSpace_homological P p acyclicPower, colorSpace_not_special P p⟩
