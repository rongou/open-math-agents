import OMAStatements.S_mo_128873
import Mathlib

namespace OMA_mo_128873_aux

open Classical

section Setup

variable {F V : Type} [Field F] [AddCommGroup V] [Module F V]

abbrev W (F V : Type) := (V × F) × (F × F)

def gJ (f : LinearMap.BilinForm F V) (x y : V × F) : F :=
  f x.1 y.1 - x.2 * y.2

def gW (f : LinearMap.BilinForm F V) (u v : W F V) : F :=
  gJ f u.1 v.1 + u.2.1 * v.2.2 + u.2.2 * v.2.1

lemma gJ_symm (f : LinearMap.BilinForm F V) (hf : f.IsSymm) (x y : V × F) :
    gJ f x y = gJ f y x := by
  simp only [gJ, hf.eq x.1 y.1, mul_comm]

lemma gW_symm (f : LinearMap.BilinForm F V) (hf : f.IsSymm) (u v : W F V) :
    gW f u v = gW f v u := by
  simp only [gW, gJ_symm f hf]
  ring

lemma gW_add_left (f : LinearMap.BilinForm F V) (u₁ u₂ v : W F V) :
    gW f (u₁ + u₂) v = gW f u₁ v + gW f u₂ v := by
  simp only [gW, gJ, Prod.fst_add, Prod.snd_add, map_add, LinearMap.add_apply]
  ring

lemma gW_add_right (f : LinearMap.BilinForm F V) (u v₁ v₂ : W F V) :
    gW f u (v₁ + v₂) = gW f u v₁ + gW f u v₂ := by
  simp only [gW, gJ, Prod.fst_add, Prod.snd_add, map_add]
  ring

lemma gW_sub_left (f : LinearMap.BilinForm F V) (u₁ u₂ v : W F V) :
    gW f (u₁ - u₂) v = gW f u₁ v - gW f u₂ v := by
  simp only [gW, gJ, Prod.fst_sub, Prod.snd_sub, map_sub, LinearMap.sub_apply]
  ring

lemma gW_smul_left (f : LinearMap.BilinForm F V) (c : F) (u v : W F V) :
    gW f (c • u) v = c * gW f u v := by
  simp only [gW, gJ, Prod.smul_fst, Prod.smul_snd, map_smul, LinearMap.smul_apply, smul_eq_mul]
  ring

lemma gW_smul_right (f : LinearMap.BilinForm F V) (c : F) (u v : W F V) :
    gW f u (c • v) = c * gW f u v := by
  simp only [gW, gJ, Prod.smul_fst, Prod.smul_snd, map_smul, smul_eq_mul]
  ring

lemma gW_nondeg (f : LinearMap.BilinForm F V) (hf_nondeg : f.Nondegenerate)
    (u : W F V) (hu : ∀ v : W F V, gW f u v = 0) : u = 0 := by
  rcases u with ⟨⟨v, a⟩, ⟨p, m⟩⟩
  have hv : v = 0 := by
    have hinj : Function.Injective f :=
      LinearMap.ker_eq_bot.mp (LinearMap.separatingLeft_iff_ker_eq_bot.mp hf_nondeg.1)
    apply hinj
    apply LinearMap.ext
    intro w
    have h := hu ((w, 0), (0, 0))
    simpa [gW, gJ] using h
  have ha : a = 0 := by
    have h := hu ((0, 1), (0, 0))
    simpa [gW, gJ] using h
  have hp : p = 0 := by
    have h := hu ((0, 0), (0, 1))
    simpa [gW, gJ] using h
  have hm : m = 0 := by
    have h := hu ((0, 0), (1, 0))
    simpa [gW, gJ] using h
  simp [hv, ha, hp, hm]

def rankOne (f : LinearMap.BilinForm F V) (u v : W F V) : Module.End F (W F V) where
  toFun w := gW f v w • u
  map_add' w₁ w₂ := by simp [gW_add_right, add_smul]
  map_smul' c w := by simp [gW_smul_right, mul_smul]

lemma rankOne_mul (f : LinearMap.BilinForm F V) (u₁ v₁ u₂ v₂ : W F V) :
    rankOne f u₁ v₁ * rankOne f u₂ v₂ = gW f v₁ u₂ • rankOne f u₁ v₂ := by
  apply LinearMap.ext; intro w
  simp only [rankOne, Module.End.mul_apply, LinearMap.smul_apply, LinearMap.coe_mk,
    AddHom.coe_mk, gW_smul_right, mul_smul]
  rw [smul_comm]

lemma rankOne_adjoint (f : LinearMap.BilinForm F V) (hf : f.IsSymm) (u v x y : W F V) :
    gW f (rankOne f u v x) y = gW f x (rankOne f v u y) := by
  simp only [rankOne, LinearMap.coe_mk, AddHom.coe_mk, gW_smul_left, gW_smul_right]
  rw [gW_symm f hf v x, gW_symm f hf u y]
  ring

abbrev finRankSubmodule (f : LinearMap.BilinForm F V) : Submodule F (Module.End F (W F V)) :=
  Submodule.span F { T : Module.End F (W F V) | ∃ u v : W F V, T = rankOne f u v }

lemma finRankSubmodule_mul_mem (f : LinearMap.BilinForm F V) {T₁ T₂ : Module.End F (W F V)}
    (h₁ : T₁ ∈ finRankSubmodule f) (h₂ : T₂ ∈ finRankSubmodule f) :
    T₁ * T₂ ∈ finRankSubmodule f := by
  refine Submodule.span_induction (p := fun T _ => T * T₂ ∈ finRankSubmodule f) ?_ ?_ ?_ ?_ h₁
  · rintro _ ⟨u₁, v₁, rfl⟩
    refine Submodule.span_induction (p := fun S _ => rankOne f u₁ v₁ * S ∈ finRankSubmodule f)
      ?_ ?_ ?_ ?_ h₂
    · rintro _ ⟨u₂, v₂, rfl⟩
      rw [rankOne_mul]
      exact Submodule.smul_mem _ _ (Submodule.subset_span ⟨u₁, v₂, rfl⟩)
    · simp
    · intro S₁ S₂ _ _ hS₁ hS₂
      rw [mul_add]
      exact Submodule.add_mem _ hS₁ hS₂
    · intro c S _ hS
      rw [mul_smul_comm]
      exact Submodule.smul_mem _ c hS
  · simp
  · intro S₁ S₂ _ _ hS₁ hS₂
    rw [add_mul]
    exact Submodule.add_mem _ hS₁ hS₂
  · intro c S _ hS
    rw [smul_mul_assoc]
    exact Submodule.smul_mem _ c hS

def finRankAlg (f : LinearMap.BilinForm F V) : NonUnitalSubalgebra F (Module.End F (W F V)) where
  carrier := finRankSubmodule f
  mul_mem' := finRankSubmodule_mul_mem f
  add_mem' := (finRankSubmodule f).add_mem'
  zero_mem' := (finRankSubmodule f).zero_mem'
  smul_mem' := (finRankSubmodule f).smul_mem'

lemma exists_adjoint (f : LinearMap.BilinForm F V) (hf : f.IsSymm) (r : finRankAlg f) :
    ∃ s : finRankAlg f, ∀ x y : W F V, gW f ((r : Module.End F (W F V)) x) y =
      gW f x ((s : Module.End F (W F V)) y) := by
  rcases r with ⟨T, hT⟩
  change T ∈ finRankSubmodule f at hT
  refine Submodule.span_induction
    (p := fun T _ => ∃ s : finRankAlg f, ∀ x y : W F V, gW f (T x) y =
      gW f x ((s : Module.End F (W F V)) y)) ?_ ?_ ?_ ?_ hT
  · rintro _ ⟨u, v, rfl⟩
    refine ⟨⟨rankOne f v u, Submodule.subset_span ⟨v, u, rfl⟩⟩, fun x y => rankOne_adjoint f hf u v x y⟩
  · exact ⟨0, fun x y => by simp [gW, gJ]⟩
  · rintro T₁ T₂ _ _ ⟨s₁, hs₁⟩ ⟨s₂, hs₂⟩
    refine ⟨s₁ + s₂, fun x y => by
      simp only [LinearMap.add_apply, NonUnitalSubalgebra.coe_add, gW_add_left, gW_add_right, hs₁, hs₂]⟩
  · rintro c T _ ⟨s, hs⟩
    refine ⟨c • s, fun x y => by
      simp only [LinearMap.smul_apply, SetLike.val_smul, gW_smul_left, gW_smul_right, hs]⟩

lemma adjoint_unique (f : LinearMap.BilinForm F V) (hf : f.IsSymm) (hf_nondeg : f.Nondegenerate)
    {r s₁ s₂ : finRankAlg f}
    (h₁ : ∀ x y : W F V, gW f ((r : Module.End F (W F V)) x) y = gW f x ((s₁ : Module.End F (W F V)) y))
    (h₂ : ∀ x y : W F V, gW f ((r : Module.End F (W F V)) x) y = gW f x ((s₂ : Module.End F (W F V)) y)) :
    s₁ = s₂ := by
  apply Subtype.ext
  apply LinearMap.ext; intro y
  have h0 : (s₁ : Module.End F (W F V)) y - (s₂ : Module.End F (W F V)) y = 0 := by
    apply gW_nondeg f hf_nondeg
    intro x
    rw [gW_sub_left, gW_symm f hf _ x, gW_symm f hf _ x, ← h₁ x y, ← h₂ x y, sub_self]
  exact sub_eq_zero.mp h0

noncomputable def invFun (f : LinearMap.BilinForm F V) (hf : f.IsSymm) (r : finRankAlg f) :
    finRankAlg f :=
  Classical.choose (exists_adjoint f hf r)

lemma invFun_spec (f : LinearMap.BilinForm F V) (hf : f.IsSymm) (r : finRankAlg f) (x y : W F V) :
    gW f ((r : Module.End F (W F V)) x) y = gW f x (((invFun f hf r : finRankAlg f) : Module.End F (W F V)) y) :=
  Classical.choose_spec (exists_adjoint f hf r) x y

noncomputable def invMap (f : LinearMap.BilinForm F V) (hf : f.IsSymm) (hf_nondeg : f.Nondegenerate) :
    finRankAlg f →ₗ[F] finRankAlg f where
  toFun := invFun f hf
  map_add' r₁ r₂ := by
    apply adjoint_unique f hf hf_nondeg (r := r₁ + r₂)
    · exact invFun_spec f hf (r₁ + r₂)
    · intro x y
      simp only [NonUnitalSubalgebra.coe_add, LinearMap.add_apply, gW_add_left, gW_add_right,
        invFun_spec f hf]
  map_smul' c r := by
    apply adjoint_unique f hf hf_nondeg (r := c • r)
    · exact invFun_spec f hf (c • r)
    · intro x y
      simp only [SetLike.val_smul, LinearMap.smul_apply, gW_smul_left, gW_smul_right,
        invFun_spec f hf, RingHom.id_apply]

lemma invMap_apply (f : LinearMap.BilinForm F V) (hf : f.IsSymm) (hf_nondeg : f.Nondegenerate)
    (r : finRankAlg f) : invMap f hf hf_nondeg r = invFun f hf r := rfl

lemma invMap_invMap (f : LinearMap.BilinForm F V) (hf : f.IsSymm) (hf_nondeg : f.Nondegenerate)
    (r : finRankAlg f) : invMap f hf hf_nondeg (invMap f hf hf_nondeg r) = r := by
  apply adjoint_unique f hf hf_nondeg (r := invMap f hf hf_nondeg r)
  · exact invFun_spec f hf (invMap f hf hf_nondeg r)
  · intro x y
    rw [invMap_apply, gW_symm f hf _ y, ← invFun_spec f hf r y x, gW_symm f hf _ x]

lemma invMap_mul (f : LinearMap.BilinForm F V) (hf : f.IsSymm) (hf_nondeg : f.Nondegenerate)
    (r s : finRankAlg f) :
    invMap f hf hf_nondeg (r * s) = invMap f hf hf_nondeg s * invMap f hf hf_nondeg r := by
  apply adjoint_unique f hf hf_nondeg (r := r * s)
  · exact invFun_spec f hf (r * s)
  · intro x y
    simp only [NonUnitalSubalgebra.coe_mul, Module.End.mul_apply, invMap_apply]
    rw [invFun_spec f hf r, invFun_spec f hf s]

def rankOneAlg (f : LinearMap.BilinForm F V) (u v : W F V) : finRankAlg f :=
  ⟨rankOne f u v, Submodule.subset_span ⟨u, v, rfl⟩⟩

lemma invMap_rankOneAlg (f : LinearMap.BilinForm F V) (hf : f.IsSymm) (hf_nondeg : f.Nondegenerate)
    (u v : W F V) :
    invMap f hf hf_nondeg (rankOneAlg f u v) = rankOneAlg f v u := by
  apply adjoint_unique f hf hf_nondeg (r := rankOneAlg f u v)
  · exact invFun_spec f hf (rankOneAlg f u v)
  · intro x y
    exact rankOne_adjoint f hf u v x y

def wedge (f : LinearMap.BilinForm F V) (u v : W F V) : finRankAlg f :=
  rankOneAlg f u v - rankOneAlg f v u

lemma invMap_wedge (f : LinearMap.BilinForm F V) (hf : f.IsSymm) (hf_nondeg : f.Nondegenerate)
    (u v : W F V) :
    invMap f hf hf_nondeg (wedge f u v) = -wedge f u v := by
  apply adjoint_unique f hf hf_nondeg (r := wedge f u v)
  · exact invFun_spec f hf (wedge f u v)
  · intro x y
    change gW f (gW f v x • u - gW f u x • v) y =
      gW f x (-(gW f v y • u - gW f u y • v))
    have hneg : -(gW f v y • u - gW f u y • v) = gW f u y • v - gW f v y • u := by abel
    rw [hneg, gW_sub_left, gW_symm f hf x, gW_sub_left, gW_smul_left, gW_smul_left,
      gW_smul_left, gW_smul_left, gW_symm f hf v x, gW_symm f hf u y, gW_symm f hf u x,
      gW_symm f hf v y]
    ring

lemma wedge_apply (f : LinearMap.BilinForm F V) (u v w : W F V) :
    ((wedge f u v : finRankAlg f) : Module.End F (W F V)) w = gW f v w • u - gW f u w • v := rfl

lemma wedge_self (f : LinearMap.BilinForm F V) (u : W F V) : wedge f u u = 0 := by
  apply Subtype.ext; exact sub_self _

lemma wedge_symm (f : LinearMap.BilinForm F V) (u v : W F V) : wedge f u v = -wedge f v u := by
  apply Subtype.ext; exact (neg_sub _ _).symm

lemma wedge_add_left (f : LinearMap.BilinForm F V) (u₁ u₂ v : W F V) :
    wedge f (u₁ + u₂) v = wedge f u₁ v + wedge f u₂ v := by
  apply Subtype.ext; apply LinearMap.ext; intro w
  simp [wedge_apply, gW_add_left, smul_add, add_smul]
  abel

lemma wedge_add_right (f : LinearMap.BilinForm F V) (u v₁ v₂ : W F V) :
    wedge f u (v₁ + v₂) = wedge f u v₁ + wedge f u v₂ := by
  apply Subtype.ext; apply LinearMap.ext; intro w
  simp [wedge_apply, gW_add_left, smul_add, add_smul]
  abel

lemma wedge_smul_left (f : LinearMap.BilinForm F V) (c : F) (u v : W F V) :
    wedge f (c • u) v = c • wedge f u v := by
  apply Subtype.ext; apply LinearMap.ext; intro w
  simp [wedge_apply, gW_smul_left, smul_sub, smul_comm c, mul_smul]

lemma wedge_smul_right (f : LinearMap.BilinForm F V) (c : F) (u v : W F V) :
    wedge f u (c • v) = c • wedge f u v := by
  apply Subtype.ext; apply LinearMap.ext; intro w
  simp [wedge_apply, gW_smul_left, smul_sub, smul_comm c, mul_smul]

def ep : W F V := ((0, 0), (1, 0))
def em : W F V := ((0, 0), (0, 1))
def emb (x : V × F) : W F V := (x, (0, 0))
def bar (x : V × F) : V × F := (-x.1, x.2)

omit [Field F] [Module F V] in
lemma bar_bar (x : V × F) : bar (bar x) = x := by
  simp [bar]

def φp (f : LinearMap.BilinForm F V) : (V × F) →ₗ[F] finRankAlg f where
  toFun x := wedge f (emb x) ep
  map_add' x y := by
    have h : emb (x + y) = emb x + emb y := by simp [emb]
    rw [h, wedge_add_left]
  map_smul' c x := by
    have h : emb (c • x) = c • emb x := by simp [emb]
    rw [h, wedge_smul_left]
    rfl

def φm (f : LinearMap.BilinForm F V) : (V × F) →ₗ[F] finRankAlg f where
  toFun x := wedge f (emb (bar x)) em
  map_add' x y := by
    have h : emb (bar (x + y)) = emb (bar x) + emb (bar y) := by
      simp only [emb, bar, Prod.fst_add, Prod.snd_add, neg_add, Prod.mk_add_mk, add_zero]
    rw [h, wedge_add_left]
  map_smul' c x := by
    have h : emb (bar (c • x)) = c • emb (bar x) := by simp [emb, bar, smul_neg]
    rw [h, wedge_smul_left]
    rfl

lemma φp_def (f : LinearMap.BilinForm F V) (x : V × F) : φp f x = wedge f (emb x) ep := rfl
lemma φm_def (f : LinearMap.BilinForm F V) (x : V × F) : φm f x = wedge f (emb (bar x)) em := rfl

lemma φp_apply_em (f : LinearMap.BilinForm F V) (x : V × F) :
    ((φp f x : finRankAlg f) : Module.End F (W F V)) em = emb x := by
  simp [φp_def, wedge_apply, gW, gJ, emb, ep, em]

lemma φp_apply_ep (f : LinearMap.BilinForm F V) (x : V × F) :
    ((φp f x : finRankAlg f) : Module.End F (W F V)) ep = 0 := by
  simp [φp_def, wedge_apply, gW, gJ, emb, ep]

lemma φm_apply_ep (f : LinearMap.BilinForm F V) (x : V × F) :
    ((φm f x : finRankAlg f) : Module.End F (W F V)) ep = emb (bar x) := by
  simp [φm_def, wedge_apply, gW, gJ, emb, ep, em]

lemma φm_apply_em (f : LinearMap.BilinForm F V) (x : V × F) :
    ((φm f x : finRankAlg f) : Module.End F (W F V)) em = 0 := by
  simp [φm_def, wedge_apply, gW, gJ, emb, em]

lemma φp_injective (f : LinearMap.BilinForm F V) : Function.Injective (φp f) := by
  intro x y h
  have h' := congrArg (fun r : finRankAlg f => ((r : Module.End F (W F V)) em).1) h
  simpa [φp_apply_em, emb] using h'

lemma φm_injective (f : LinearMap.BilinForm F V) : Function.Injective (φm f) := by
  intro x y h
  have h' := congrArg (fun r : finRankAlg f => ((r : Module.End F (W F V)) ep).1) h
  simp only [φm_apply_ep, emb] at h'
  have := congrArg bar h'
  simpa [bar_bar] using this

lemma φp_comm (f : LinearMap.BilinForm F V) (hf : f.IsSymm) (x y : V × F) :
    φp f x * φp f y - φp f y * φp f x = 0 := by
  apply Subtype.ext; apply LinearMap.ext; intro w
  rcases w with ⟨⟨v, a⟩, ⟨p, m⟩⟩
  have hsym : f y.1 x.1 = f x.1 y.1 := hf.eq y.1 x.1
  simp [φp_def, wedge_apply, gW, gJ, emb, ep, Module.End.mul_apply, hsym]
  ring

lemma φm_comm (f : LinearMap.BilinForm F V) (hf : f.IsSymm) (x y : V × F) :
    φm f x * φm f y - φm f y * φm f x = 0 := by
  apply Subtype.ext; apply LinearMap.ext; intro w
  rcases w with ⟨⟨v, a⟩, ⟨p, m⟩⟩
  have hsym : f (bar y).1 (bar x).1 = f (bar x).1 (bar y).1 := hf.eq (bar y).1 (bar x).1
  simp [φm_def, wedge_apply, gW, gJ, emb, em, Module.End.mul_apply, hsym]
  ring

lemma bracket_φp_φm_eq (f : LinearMap.BilinForm F V) (hf : f.IsSymm) (x y : V × F) :
    φp f x * φm f y - φm f y * φp f x =
      wedge f (emb (bar y)) (emb x) - gJ f x (bar y) • wedge f ep em := by
  apply Subtype.ext; apply LinearMap.ext; intro w
  rcases w with ⟨⟨v, a⟩, ⟨p, m⟩⟩
  have hsym : f (bar y).1 x.1 = f x.1 (bar y).1 := hf.eq (bar y).1 x.1
  simp only [φp_def, φm_def, NonUnitalSubalgebra.coe_sub, NonUnitalSubalgebra.coe_mul,
    SetLike.val_smul, LinearMap.sub_apply, LinearMap.smul_apply, Module.End.mul_apply,
    wedge_apply, gW, gJ, emb, ep, em]
  ext
  · simp; module
  · simp; ring
  · simp; ring
  · simp [hsym]; ring

lemma bracket_φp_φm_φp (f : LinearMap.BilinForm F V) (hf : f.IsSymm) (x y z : V × F) :
    (φp f x * φm f y - φm f y * φp f x) * φp f z -
      φp f z * (φp f x * φm f y - φm f y * φp f x) =
      φp f (OMA.S_mo_128873.spinTriple f x y z) := by
  rw [bracket_φp_φm_eq f hf, φp_def, φp_def]
  apply Subtype.ext; apply LinearMap.ext; intro w
  rcases x with ⟨xv, xa⟩; rcases y with ⟨yv, ya⟩; rcases z with ⟨zv, za⟩
  rcases w with ⟨⟨wv, wa⟩, ⟨wp, wm⟩⟩
  have h1 : f yv xv = f xv yv := hf.eq yv xv
  have h2 : f zv xv = f xv zv := hf.eq zv xv
  have h3 : f zv yv = f yv zv := hf.eq zv yv
  have h4 : f wv xv = f xv wv := hf.eq wv xv
  have h5 : f wv yv = f yv wv := hf.eq wv yv
  have h6 : f wv zv = f zv wv := hf.eq wv zv
  simp only [NonUnitalSubalgebra.coe_sub, NonUnitalSubalgebra.coe_mul,
    SetLike.val_smul, LinearMap.sub_apply, LinearMap.smul_apply, Module.End.mul_apply,
    wedge_apply, gW, gJ, emb, ep, em, bar,
    OMA.S_mo_128873.spinTriple, OMA.S_mo_128873.spinMul,
    Prod.fst_sub, Prod.fst_add, Prod.smul_fst, Prod.fst_zero,
    Prod.snd_sub, Prod.snd_add, Prod.smul_snd, Prod.snd_zero,
    map_add, map_sub, map_smul, map_neg, map_zero, LinearMap.add_apply, LinearMap.sub_apply,
    LinearMap.smul_apply, LinearMap.neg_apply, LinearMap.zero_apply, smul_eq_mul,
    h1, h2, h3, h4, h5, h6]
  ext
  · simp only [Prod.fst_sub, Prod.fst_add, Prod.smul_fst, Prod.snd_sub,
      Prod.snd_add, Prod.smul_snd]
    module
  · simp only [Prod.fst_sub, Prod.fst_add, Prod.smul_fst, Prod.snd_sub,
      Prod.snd_add, Prod.smul_snd, smul_eq_mul]
    ring
  · simp only [Prod.fst_sub, Prod.fst_add, Prod.smul_fst, Prod.snd_sub,
      Prod.snd_add, Prod.smul_snd, smul_eq_mul]
    ring
  · simp only [Prod.fst_sub, Prod.fst_add, Prod.smul_fst, Prod.snd_sub,
      Prod.snd_add, Prod.smul_snd, smul_eq_mul]
    ring

lemma bracket_φp_φm_φm (f : LinearMap.BilinForm F V) (hf : f.IsSymm) (x y z : V × F) :
    (φp f x * φm f y - φm f y * φp f x) * φm f z -
      φm f z * (φp f x * φm f y - φm f y * φp f x) =
      -φm f (OMA.S_mo_128873.spinTriple f y x z) := by
  rw [bracket_φp_φm_eq f hf, φm_def, φm_def]
  apply Subtype.ext; apply LinearMap.ext; intro w
  rcases x with ⟨xv, xa⟩; rcases y with ⟨yv, ya⟩; rcases z with ⟨zv, za⟩
  rcases w with ⟨⟨wv, wa⟩, ⟨wp, wm⟩⟩
  have h1 : f yv xv = f xv yv := hf.eq yv xv
  have h2 : f zv xv = f xv zv := hf.eq zv xv
  have h3 : f zv yv = f yv zv := hf.eq zv yv
  have h4 : f wv xv = f xv wv := hf.eq wv xv
  have h5 : f wv yv = f yv wv := hf.eq wv yv
  have h6 : f wv zv = f zv wv := hf.eq wv zv
  simp only [NonUnitalSubalgebra.coe_sub, NonUnitalSubalgebra.coe_mul,
    NonUnitalSubalgebra.coe_neg, SetLike.val_smul,
    LinearMap.sub_apply, LinearMap.neg_apply,
    LinearMap.smul_apply, Module.End.mul_apply, wedge_apply, gW, gJ, emb, ep, em, bar,
    OMA.S_mo_128873.spinTriple, OMA.S_mo_128873.spinMul,
    Prod.fst_sub, Prod.fst_add, Prod.fst_neg, Prod.smul_fst, Prod.fst_zero,
    Prod.snd_sub, Prod.snd_add, Prod.snd_neg, Prod.smul_snd, Prod.snd_zero,
    map_add, map_sub, map_smul, map_neg, map_zero, LinearMap.add_apply, LinearMap.sub_apply,
    LinearMap.smul_apply, LinearMap.neg_apply, LinearMap.zero_apply, smul_eq_mul,
    h1, h2, h3, h4, h5, h6]
  ext
  · simp only [Prod.fst_sub, Prod.fst_add, Prod.fst_neg, Prod.smul_fst,
      Prod.snd_sub, Prod.snd_add, Prod.snd_neg, Prod.smul_snd,
      smul_add, smul_sub, smul_neg, smul_zero, neg_smul, mul_smul, add_smul, sub_smul]
    module
  · simp only [Prod.fst_sub, Prod.fst_add, Prod.fst_neg, Prod.smul_fst,
      Prod.snd_sub, Prod.snd_add, Prod.snd_neg, Prod.smul_snd, smul_eq_mul]
    ring
  · simp only [Prod.fst_sub, Prod.fst_add, Prod.fst_neg, Prod.smul_fst,
      Prod.snd_sub, Prod.snd_add, Prod.snd_neg, Prod.smul_snd, smul_eq_mul]
    ring
  · simp only [Prod.fst_sub, Prod.fst_add, Prod.fst_neg, Prod.smul_fst,
      Prod.snd_sub, Prod.snd_add, Prod.snd_neg, Prod.smul_snd, smul_eq_mul]
    ring

abbrev L0Sub (f : LinearMap.BilinForm F V) : Submodule F (finRankAlg f) :=
  Submodule.span F { r : finRankAlg f | ∃ x y : V × F, r = φp f x * φm f y - φm f y * φp f x }

lemma wedge_ep_em_mem_L0 (f : LinearMap.BilinForm F V) (hf : f.IsSymm) :
    wedge f ep em ∈ L0Sub f := by
  have h := bracket_φp_φm_eq f hf (0, 1) (0, 1)
  have hmem : φp f (0, 1) * φm f (0, 1) - φm f (0, 1) * φp f (0, 1) ∈ L0Sub f :=
    Submodule.subset_span ⟨(0, 1), (0, 1), rfl⟩
  have hbar : bar ((0 : V), (1 : F)) = ((0 : V), (1 : F)) := by simp [bar]
  have hg : gJ f ((0 : V), (1 : F)) ((0 : V), (1 : F)) = -1 := by simp [gJ]
  rw [hbar, wedge_self, hg] at h
  have h0 : (0 : finRankAlg f) - (-1 : F) • wedge f ep em = wedge f ep em := by
    apply Subtype.ext; simp
  rw [h0] at h
  rwa [h] at hmem

lemma wedge_emb_emb_mem_L0 (f : LinearMap.BilinForm F V) (hf : f.IsSymm) (x y : V × F) :
    wedge f (emb x) (emb y) ∈ L0Sub f := by
  have h := bracket_φp_φm_eq f hf y (bar x)
  rw [bar_bar] at h
  have hmem : φp f y * φm f (bar x) - φm f (bar x) * φp f y ∈ L0Sub f :=
    Submodule.subset_span ⟨y, bar x, rfl⟩
  rw [h] at hmem
  have h2 := Submodule.smul_mem (L0Sub f) (gJ f y x) (wedge_ep_em_mem_L0 f hf)
  have h3 := Submodule.add_mem (L0Sub f) hmem h2
  have h4 : wedge f (emb x) (emb y) - gJ f y x • wedge f ep em + gJ f y x • wedge f ep em =
      wedge f (emb x) (emb y) := by apply Subtype.ext; simp
  rwa [h4] at h3

lemma L0_apply_ep_fst (f : LinearMap.BilinForm F V) (hf : f.IsSymm) {h : finRankAlg f}
    (hh : h ∈ L0Sub f) : ((h : Module.End F (W F V)) ep).1 = 0 := by
  refine Submodule.span_induction (p := fun (h : finRankAlg f) _ => ((h : Module.End F (W F V)) ep).1 = 0)
    ?_ ?_ ?_ ?_ hh
  · rintro _ ⟨x, y, rfl⟩
    rw [bracket_φp_φm_eq f hf]
    simp [wedge_apply, gW, gJ, emb, ep, em]
  · simp
  · intro h₁ h₂ _ _ ih₁ ih₂
    simp [ih₁, ih₂]
  · intro c h₁ _ ih
    simp [ih]

lemma L0_apply_em_fst (f : LinearMap.BilinForm F V) (hf : f.IsSymm) {h : finRankAlg f}
    (hh : h ∈ L0Sub f) : ((h : Module.End F (W F V)) em).1 = 0 := by
  refine Submodule.span_induction (p := fun (h : finRankAlg f) _ => ((h : Module.End F (W F V)) em).1 = 0)
    ?_ ?_ ?_ ?_ hh
  · rintro _ ⟨x, y, rfl⟩
    rw [bracket_φp_φm_eq f hf]
    simp [wedge_apply, gW, gJ, emb, ep, em]
  · simp
  · intro h₁ h₂ _ _ ih₁ ih₂
    simp [ih₁, ih₂]
  · intro c h₁ _ ih
    simp [ih]

lemma wedge_decomp (f : LinearMap.BilinForm F V) (hf : f.IsSymm) (u v : W F V) :
    ∃ (y : V × F) (h : L0Sub f) (x : V × F),
      wedge f u v = φm f y + (h : finRankAlg f) + φp f x := by
  rcases u with ⟨u1, up, um⟩
  rcases v with ⟨v1, vp, vm⟩
  have hu : ((u1, (up, um)) : W F V) = emb u1 + up • ep + um • em := by
    ext <;> simp [emb, ep, em]
  have hv : ((v1, (vp, vm)) : W F V) = emb v1 + vp • ep + vm • em := by
    ext <;> simp [emb, ep, em]
  rw [hu, hv]
  simp only [wedge_add_left, wedge_add_right, wedge_smul_left, wedge_smul_right, wedge_self,
    smul_zero, add_zero, zero_add]
  have h1 : wedge f ep (emb v1) = -φp f v1 := by rw [wedge_symm]; rfl
  have h2 : wedge f em (emb v1) = -φm f (bar v1) := by rw [wedge_symm]; simp [φm_def, bar_bar]
  have h3 : wedge f (emb u1) ep = φp f u1 := rfl
  have h4 : wedge f (emb u1) em = φm f (bar u1) := by simp [φm_def, bar_bar]
  have h5 : wedge f em ep = -wedge f ep em := wedge_symm f em ep
  rw [h1, h2, h3, h4, h5]
  refine ⟨vm • bar u1 - um • bar v1,
    ⟨wedge f (emb u1) (emb v1) + (up * vm - um * vp) • wedge f ep em,
      Submodule.add_mem _ (wedge_emb_emb_mem_L0 f hf u1 v1)
        (Submodule.smul_mem _ _ (wedge_ep_em_mem_L0 f hf))⟩,
    vp • u1 - up • v1, ?_⟩
  simp only [map_sub, map_smul]
  module

set_option maxHeartbeats 800000 in
lemma sub_inv_decomp (f : LinearMap.BilinForm F V) (hf : f.IsSymm) (hf_nondeg : f.Nondegenerate)
    (r : finRankAlg f) :
    ∃ (y : V × F) (h : L0Sub f) (x : V × F),
      r - invMap f hf hf_nondeg r = φm f y + (h : finRankAlg f) + φp f x := by
  rcases r with ⟨T, hT⟩
  change T ∈ finRankSubmodule f at hT
  refine Submodule.span_induction
    (p := fun T hT => ∀ (hT' : T ∈ finRankAlg f), ∃ (y : V × F) (h : L0Sub f) (x : V × F),
      (⟨T, hT'⟩ : finRankAlg f) - invMap f hf hf_nondeg ⟨T, hT'⟩ =
        φm f y + (h : finRankAlg f) + φp f x) ?_ ?_ ?_ ?_ hT hT
  · rintro _ ⟨u, v, rfl⟩ hT'
    have heq : (⟨rankOne f u v, hT'⟩ : finRankAlg f) = rankOneAlg f u v := rfl
    rw [heq, invMap_rankOneAlg f hf hf_nondeg u v]
    exact wedge_decomp f hf u v
  · intro h0'
    refine ⟨0, 0, 0, ?_⟩
    have heq : (⟨0, h0'⟩ : finRankAlg f) = 0 := rfl
    rw [heq, map_zero, map_zero, map_zero]
    apply Subtype.ext; simp
  · rintro T₁ T₂ h₁ h₂ ih₁ ih₂ h12
    let r₁ : finRankAlg f := ⟨T₁, h₁⟩
    let r₂ : finRankAlg f := ⟨T₂, h₂⟩
    obtain ⟨y₁, hL₁, x₁, e₁⟩ := ih₁ h₁
    obtain ⟨y₂, hL₂, x₂, e₂⟩ := ih₂ h₂
    refine ⟨y₁ + y₂, hL₁ + hL₂, x₁ + x₂, ?_⟩
    have heq : (⟨T₁ + T₂, h12⟩ : finRankAlg f) = r₁ + r₂ := rfl
    rw [heq, map_add]
    have hsub : (r₁ + r₂) - (invMap f hf hf_nondeg r₁ + invMap f hf hf_nondeg r₂) =
        (r₁ - invMap f hf hf_nondeg r₁) + (r₂ - invMap f hf hf_nondeg r₂) :=
      add_sub_add_comm r₁ r₂ _ _
    rw [hsub, e₁, e₂]
    simp only [map_add, Submodule.coe_add]
    abel
  · rintro c T hT ih hcT
    let r : finRankAlg f := ⟨T, hT⟩
    obtain ⟨y, hL, x, e⟩ := ih hT
    refine ⟨c • y, c • hL, c • x, ?_⟩
    have heq : (⟨c • T, hcT⟩ : finRankAlg f) = c • r := rfl
    rw [heq, map_smul]
    have hsub : c • r - c • invMap f hf hf_nondeg r = c • (r - invMap f hf hf_nondeg r) :=
      (smul_sub c r _).symm
    have hcoe : ((c • hL : L0Sub f) : finRankAlg f) = c • (hL : finRankAlg f) := rfl
    rw [hsub, e, map_smul, map_smul, hcoe, ← smul_add, ← smul_add]

end Setup

end OMA_mo_128873_aux

set_option maxHeartbeats 400000 in
open OMA_mo_128873_aux in
theorem OMA.solution : type_of% @OMA.S_mo_128873.main := by
  intro F V _ _ _ _ f hf_symm hf_nondeg
  refine ⟨finRankAlg f, inferInstance, inferInstance, inferInstance, inferInstance,
    invMap f hf_symm hf_nondeg, φp f, φm f,
    invMap_invMap f hf_symm hf_nondeg,
    invMap_mul f hf_symm hf_nondeg,
    φp_injective f,
    φm_injective f,
    fun x => invMap_wedge f hf_symm hf_nondeg (emb x) ep,
    fun x => invMap_wedge f hf_symm hf_nondeg (emb (bar x)) em,
    φp_comm f hf_symm,
    φm_comm f hf_symm,
    bracket_φp_φm_φp f hf_symm,
    bracket_φp_φm_φm f hf_symm,
    ?_⟩
  dsimp only
  intro r hr
  obtain ⟨y, h, x, hdecomp⟩ := sub_inv_decomp f hf_symm hf_nondeg r
  rw [hr, sub_neg_eq_add] at hdecomp
  have hr2 : r = ⅟(2 : F) • (r + r) := by
    rw [← two_smul F r, invOf_smul_smul]
  refine ⟨(⅟(2 : F) • y, ⅟(2 : F) • h, ⅟(2 : F) • x), ?_, ?_⟩
  · rw [hr2, hdecomp]
    simp only [map_smul, SetLike.val_smul, smul_add]
  · rintro ⟨y', h', x'⟩ hEq
    have hEq' : φm f y' + (h' : finRankAlg f) + φp f x' =
        φm f (⅟(2 : F) • y) + ((⅟(2 : F) • h : L0Sub f) : finRankAlg f) + φp f (⅟(2 : F) • x) := by
      rw [← hEq, hr2, hdecomp]
      simp only [map_smul, SetLike.val_smul, smul_add]
    have hx : x' = ⅟(2 : F) • x := by
      have h1 := congrArg (fun t : finRankAlg f => ((t : Module.End F (W F V)) em).1) hEq'
      simpa [φm_apply_em, φp_apply_em, L0_apply_em_fst f hf_symm h'.2,
        L0_apply_em_fst f hf_symm h.2, emb] using h1
    have hy : y' = ⅟(2 : F) • y := by
      have h1 := congrArg (fun t : finRankAlg f => ((t : Module.End F (W F V)) ep).1) hEq'
      simp only [NonUnitalSubalgebra.coe_add, LinearMap.add_apply, Prod.fst_add,
        φm_apply_ep, φp_apply_ep, L0_apply_ep_fst f hf_symm h'.2,
        L0_apply_ep_fst f hf_symm (⅟(2 : F) • h).2, emb, add_zero] at h1
      have h2 := congrArg bar h1
      simpa [bar_bar] using h2
    have hh : h' = ⅟(2 : F) • h := by
      apply Subtype.ext
      rw [hx, hy] at hEq'
      have h1 := add_right_cancel hEq'
      exact add_left_cancel h1
    simp [hx, hy, hh]
