import OMAStatements.S_mo_279388
import Mathlib

open SimpleGraph HNNExtension
namespace Counter
private abbrev C := Multiplicative (ZMod 2)
private abbrev H := C × C
private def u : H := (Multiplicative.ofAdd 1,1)
private def v : H := (1,Multiplicative.ofAdd 1)
private lemma transported {V : Type} {T : SimpleGraph V} (ht : T.IsTree) [MulAction H V]
    (ha : ∀ (h : H) (v w : V), T.Adj v w → T.Adj (h • v) (h • w))
    {x y a b : V} (g : H) (hx : g • x = a) (hy : g • y = b)
    (p : T.Walk x y) (hp : p.IsPath) (q : T.Walk a b) (hq : q.IsPath) (i : ℕ) :
    g • p.getVert i = q.getVert i := by
  subst a b
  let f : T →g T := ⟨(g • ·), fun {x y} h => ha g x y h⟩
  have hf : Function.Injective f := (MulAction.toPerm g).injective
  have hmap : (p.map f).IsPath := hp.map hf
  have he : p.map f = q := (ht.existsUnique_path _ _).unique hmap hq
  simpa [Walk.getVert_map, f] using congrArg (fun r => Walk.getVert r i) he
private lemma midFixed {V : Type} {T : SimpleGraph V} (ht : T.IsTree) [MulAction H V]
    (ha : ∀ (h : H) (v w : V), T.Adj v w → T.Adj (h • v) (h • w))
    (hi : ∀ (h : H) (v w : V), T.Adj v w → ¬ (h • v = w ∧ h • w = v))
    (x : V) (g : H) (hg : g * g = 1) (p : T.Walk x (g • x)) (hp : p.IsPath) :
    ∃ i, g • p.getVert i = p.getVert i := by
  have hs : g • (g • x) = x := by rw [← mul_smul, hg, one_smul]
  have eqn (i : ℕ) : g • p.getVert i = p.getVert (p.length-i) := by
    simpa only [Walk.getVert_reverse] using transported ht ha g rfl hs p hp p.reverse hp.reverse i
  let k := p.length / 2
  by_cases he : p.length-k = k
  · exact ⟨k, by rw [eqn, he]⟩
  · have h1 : p.length-k = k+1 := by dsimp [k] at *; omega
    have h2 : p.length-(k+1) = k := by dsimp [k] at *; omega
    exact False.elim (hi g _ _ (p.adj_getVert_succ (i := k) (by omega)) ⟨by rw [eqn,h1], by rw [eqn,h2]⟩)
private lemma fa : OMA.S_mo_279388.HasFA H := by
  intro V T act ht ha hi
  obtain ⟨x⟩ := ht.connected.nonempty
  obtain ⟨p,hp,_⟩ := ht.existsUnique_path x (u • x)
  obtain ⟨i,hiu⟩ := midFixed ht ha hi x u (by decide) p hp
  let y := p.getVert i
  have hy : u • y = y := hiu
  obtain ⟨q,hq,_⟩ := ht.existsUnique_path y (v • y)
  obtain ⟨j,hj⟩ := midFixed ht ha hi y v (by decide) q hq
  have hy' : u • (v • y) = v • y := by rw [← mul_smul, mul_comm u v, mul_smul, hy]
  have hu := transported ht ha u hy hy' q hq q hq j
  refine ⟨q.getVert j, fun h => ?_⟩
  have alle : ∀ h : H, h = 1 ∨ h = u ∨ h = v ∨ h = u*v := by decide
  rcases alle h with rfl|rfl|rfl|rfl
  · exact one_smul _ _
  · exact hu
  · exact hj
  · rw [mul_smul,hj,hu]
private def perm : H ≃* H where
  toFun x := (x.2, x.1 * x.2)
  invFun x := (x.2 * x.1, x.1)
  left_inv := by decide
  right_inv := by decide
  map_mul' := by decide
private def twist : (⊤ : Subgroup H) ≃* (⊤ : Subgroup H) where
  toFun x := ⟨perm x, trivial⟩
  invFun x := ⟨perm.symm x, trivial⟩
  left_inv x := Subtype.ext (perm.symm_apply_apply x.val)
  right_inv x := Subtype.ext (perm.apply_symm_apply x.val)
  map_mul' x y := Subtype.ext (perm.map_mul x.val y.val)
private def flipHom {G : Type} [Group G] {A B : Subgroup G} (p : A ≃* B) : HNNExtension G A B p →* HNNExtension G B A p.symm :=
  lift of t⁻¹ (by
    intro a
    have hr := t_mul_of (φ := p.symm) (p a)
    simp only [MulEquiv.symm_apply_apply] at hr
    calc
      t⁻¹ * of (a : G) = t⁻¹ * (of (a : G) * t) * t⁻¹ := by group
      _ = t⁻¹ * (t * of (p a : G)) * t⁻¹ := by rw [hr]
      _ = of (p a : G) * t⁻¹ := by group)
private lemma flip_comp {G : Type} [Group G] {A B : Subgroup G} (p : A ≃* B) : (flipHom p.symm).comp (flipHom p) = MonoidHom.id _ := by
  apply HNNExtension.hom_ext
  · ext x
    simp only [MonoidHom.comp_apply, MonoidHom.id_apply, flipHom, lift_of]
    rfl
  · simp only [MonoidHom.comp_apply, MonoidHom.id_apply, flipHom, lift_t, map_inv, inv_inv]
    rfl
private def flipIso {G : Type} [Group G] {A B : Subgroup G} (p : A ≃* B) : HNNExtension G A B p ≃* HNNExtension G B A p.symm :=
  { flipHom p with
    invFun := flipHom p.symm
    left_inv := fun x => DFunLike.congr_fun (flip_comp p) x
    right_inv := fun x => DFunLike.congr_fun (flip_comp p.symm) x }
end Counter

open Counter in
theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_279388.main) := by
  intro h
  let a : (⊤ : Subgroup H) := ⟨u, trivial⟩
  let α := flipIso twist
  obtain ⟨β, hb, ht⟩ := h H fa Set.univ (by simp) ⊤ ⊤ ⊤ ⊤ twist twist.symm α
  have eqn : (t * of (a : H) : HNNExtension H ⊤ ⊤ twist.symm) = of (twist a : H) * t := by
    apply β.injective
    rw [map_mul, map_mul, ht, hb _ (Set.mem_univ _), hb _ (Set.mem_univ _), ← map_mul, ← map_mul]
    exact congrArg α (t_mul_of (φ := twist) a)
  have he := mul_right_cancel ((t_mul_of (φ := twist.symm) a).symm.trans eqn)
  have bad := of_injective twist.symm he
  have hn : (twist.symm a : H) ≠ (twist a : H) := by decide
  exact hn bad
