import OMAStatements.S_mo_279388
import Mathlib

namespace Mo279388

open SimpleGraph

/-- An injective adjacency-preserving map fixing both ends of a path of a tree fixes the path. -/
lemma fix_path {V : Type} {T : SimpleGraph V} (hT : T.IsTree) (f : V → V)
    (hadj : ∀ x y, T.Adj x y → T.Adj (f x) (f y))
    (hf : Function.Injective f) {v w : V} (hv : f v = v) (hw : f w = w)
    (p : T.Walk v w) (hp : p.IsPath) (i : ℕ) : f (p.getVert i) = p.getVert i := by
  let φ : T →g T := ⟨f, fun {x y} h => hadj x y h⟩
  have hφ : Function.Injective φ := hf
  have hq : ((p.map φ).copy hv hw).IsPath := by
    rw [Walk.isPath_copy]
    exact hp.map hφ
  have h1 : (p.map φ).copy hv hw = p := (hT.existsUnique_path v w).unique hq hp
  have h2 : ((p.map φ).copy hv hw).getVert i = p.getVert i := by rw [h1]
  rw [Walk.getVert_copy, Walk.getVert_map] at h2
  exact h2

/-- An injective adjacency-preserving map without inversion that swaps the two ends of a
path of a tree fixes a vertex of that path. -/
lemma inv_path {V : Type} {T : SimpleGraph V} (hT : T.IsTree) (f : V → V)
    (hadj : ∀ x y, T.Adj x y → T.Adj (f x) (f y))
    (hf : Function.Injective f) {v : V} (hv : f (f v) = v)
    (hinv : ∀ x y, T.Adj x y → ¬ (f x = y ∧ f y = x))
    (p : T.Walk v (f v)) (hp : p.IsPath) : ∃ i, f (p.getVert i) = p.getVert i := by
  let φ : T →g T := ⟨f, fun {x y} h => hadj x y h⟩
  have hφ : Function.Injective φ := hf
  have hq : ((p.map φ).reverse.copy hv rfl).IsPath := by
    rw [Walk.isPath_copy]
    exact (hp.map hφ).reverse
  have h1 : (p.map φ).reverse.copy hv rfl = p := (hT.existsUnique_path v (f v)).unique hq hp
  have key : ∀ i, f (p.getVert (p.length - i)) = p.getVert i := by
    intro i
    have h2 : ((p.map φ).reverse.copy hv rfl).getVert i = p.getVert i := by rw [h1]
    rw [Walk.getVert_copy, Walk.getVert_reverse, Walk.getVert_map, Walk.length_map] at h2
    exact h2
  rcases Nat.even_or_odd' p.length with ⟨k, hk | hk⟩
  · refine ⟨k, ?_⟩
    have h3 := key k
    rw [hk] at h3
    have e : 2 * k - k = k := by omega
    rwa [e] at h3
  · exfalso
    have h3 := key k
    have h4 := key (k + 1)
    rw [hk] at h3 h4
    have e3 : 2 * k + 1 - k = k + 1 := by omega
    have e4 : 2 * k + 1 - (k + 1) = k := by omega
    rw [e3] at h3
    rw [e4] at h4
    have hadj' : T.Adj (p.getVert k) (p.getVert (k + 1)) := p.adj_getVert_succ (by omega)
    exact hinv _ _ hadj' ⟨h4, h3⟩

/-- A group consisting of `1, a, b, a * b` with `a, b` commuting involutions has property FA. -/
lemma fa_of_klein {H : Type} [Group H] (a b : H) (ha : a * a = 1) (hb : b * b = 1)
    (hab : a * b = b * a) (hall : ∀ h : H, h = 1 ∨ h = a ∨ h = b ∨ h = a * b) :
    OMA.S_mo_279388.HasFA H := by
  intro V T inst hT hadj hinv
  obtain ⟨v0⟩ := hT.1.nonempty
  obtain ⟨p, hp, -⟩ := hT.existsUnique_path v0 (a • v0)
  obtain ⟨i, hi⟩ := inv_path hT (fun x => a • x) (fun x y h => hadj a x y h)
    (MulAction.injective a) (v := v0) (by simp [smul_smul, ha])
    (fun x y h => hinv a x y h) p hp
  obtain ⟨q, hq, -⟩ := hT.existsUnique_path (p.getVert i) (b • p.getVert i)
  obtain ⟨j, hj⟩ := inv_path hT (fun x => b • x) (fun x y h => hadj b x y h)
    (MulAction.injective b) (v := p.getVert i) (by simp [smul_smul, hb])
    (fun x y h => hinv b x y h) q hq
  have hj' : a • q.getVert j = q.getVert j :=
    fix_path hT (fun x => a • x) (fun x y h => hadj a x y h)
      (MulAction.injective a) (v := p.getVert i) (w := b • p.getVert i) hi
      (by
        show a • b • p.getVert i = b • p.getVert i
        rw [smul_smul, hab, ← smul_smul]
        exact congrArg (fun z => b • z) hi) q hq j
  have hj2 : b • q.getVert j = q.getVert j := hj
  refine ⟨q.getVert j, fun h => ?_⟩
  rcases hall h with rfl | rfl | rfl | rfl
  · simp
  · exact hj'
  · exact hj2
  · rw [mul_smul, hj2, hj']

/-- The Klein four group. -/
abbrev K4 : Type := Multiplicative (ZMod 2 × ZMod 2)

lemma fa_K4 : OMA.S_mo_279388.HasFA K4 :=
  fa_of_klein (Multiplicative.ofAdd ((1, 0) : ZMod 2 × ZMod 2))
    (Multiplicative.ofAdd ((0, 1) : ZMod 2 × ZMod 2)) (by decide) (by decide) (by decide)
    (by decide)

/-- An automorphism of order three of the Klein four group. -/
def psi : K4 ≃* K4 where
  toFun x := Multiplicative.ofAdd ((Multiplicative.toAdd x).2,
    (Multiplicative.toAdd x).1 + (Multiplicative.toAdd x).2)
  invFun x := Multiplicative.ofAdd ((Multiplicative.toAdd x).1 + (Multiplicative.toAdd x).2,
    (Multiplicative.toAdd x).1)
  left_inv := by
    unfold Function.LeftInverse
    decide
  right_inv := by
    unfold Function.RightInverse Function.LeftInverse
    decide
  map_mul' := by decide

/-- The same automorphism, as an isomorphism between the two associated subgroups `⊤`. -/
def phi : (⊤ : Subgroup K4) ≃* (⊤ : Subgroup K4) :=
  Subgroup.topEquiv.trans (psi.trans Subgroup.topEquiv.symm)

section flip

variable {G : Type} [Group G] (A B : Subgroup G) (φ : A ≃* B)

/-- Inverting the stable letter: `H *_{φ⁻¹} → H *_φ`. -/
def flipHom : HNNExtension G B A φ.symm →* HNNExtension G A B φ :=
  HNNExtension.lift HNNExtension.of HNNExtension.t⁻¹
    (fun b => HNNExtension.inv_t_mul_of (φ := φ) b)

/-- Inverting the stable letter: `H *_φ → H *_{φ⁻¹}`. -/
def flipHomInv : HNNExtension G A B φ →* HNNExtension G B A φ.symm :=
  HNNExtension.lift HNNExtension.of HNNExtension.t⁻¹
    (fun a => HNNExtension.inv_t_mul_of (φ := φ.symm) a)

lemma flipHom_of (g : G) : flipHom A B φ (HNNExtension.of g) = HNNExtension.of g :=
  HNNExtension.lift_of _ _ _ g

lemma flipHom_t : flipHom A B φ HNNExtension.t = HNNExtension.t⁻¹ :=
  HNNExtension.lift_t _ _ _

lemma flipHomInv_of (g : G) : flipHomInv A B φ (HNNExtension.of g) = HNNExtension.of g :=
  HNNExtension.lift_of _ _ _ g

lemma flipHomInv_t : flipHomInv A B φ HNNExtension.t = HNNExtension.t⁻¹ :=
  HNNExtension.lift_t _ _ _

/-- Inverting the stable letter is an isomorphism. -/
def flipEquiv : HNNExtension G B A φ.symm ≃* HNNExtension G A B φ :=
  MonoidHom.toMulEquiv (flipHom A B φ) (flipHomInv A B φ)
    (HNNExtension.hom_ext
      (MonoidHom.ext fun g => by
        show flipHomInv A B φ (flipHom A B φ (HNNExtension.of g)) = HNNExtension.of g
        rw [flipHom_of, flipHomInv_of])
      (by
        show flipHomInv A B φ (flipHom A B φ HNNExtension.t) = HNNExtension.t
        rw [flipHom_t, map_inv, flipHomInv_t, inv_inv]))
    (HNNExtension.hom_ext
      (MonoidHom.ext fun g => by
        show flipHom A B φ (flipHomInv A B φ (HNNExtension.of g)) = HNNExtension.of g
        rw [flipHomInv_of, flipHom_of])
      (by
        show flipHom A B φ (flipHomInv A B φ HNNExtension.t) = HNNExtension.t
        rw [flipHomInv_t, map_inv, flipHom_t, inv_inv]))

lemma flipEquiv_of (g : G) :
    flipEquiv A B φ (HNNExtension.of g) = HNNExtension.of g :=
  flipHom_of A B φ g

lemma flipEquiv_t :
    flipEquiv A B φ HNNExtension.t = HNNExtension.t⁻¹ :=
  flipHom_t A B φ

end flip

end Mo279388

open Mo279388

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_279388.main) := by
  intro hmain
  obtain ⟨β, hβS, hβt⟩ := hmain K4 fa_K4 Set.univ Subgroup.closure_univ ⊤ ⊤ ⊤ ⊤ phi.symm phi
    (flipEquiv ⊤ ⊤ phi)
  have h1 : ∀ s : K4, β (HNNExtension.of s) = HNNExtension.of s := by
    intro s
    rw [hβS s (Set.mem_univ s), flipEquiv_of]
  have h2 : β HNNExtension.t = HNNExtension.t⁻¹ := by
    rw [hβt, flipEquiv_t]
  let x : (⊤ : Subgroup K4) :=
    ⟨Multiplicative.ofAdd ((1, 0) : ZMod 2 × ZMod 2), Subgroup.mem_top _⟩
  have r1 := HNNExtension.t_mul_of (φ := phi) x
  have r2 := congrArg β r1
  rw [map_mul, map_mul, h1, h1, h2] at r2
  have r3 := HNNExtension.inv_t_mul_of (φ := phi) x
  rw [r3] at r2
  have r4 := mul_right_cancel r2
  have r5 : (phi.symm x : K4) = (phi x : K4) := HNNExtension.of_injective phi r4
  have r6 : (phi.symm x : K4) ≠ (phi x : K4) := by decide
  exact r6 r5
