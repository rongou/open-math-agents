import Mathlib.Logic.Basic

/-!
# Separatedness of the Classifying Stack `BG` of an Abelian Variety (MO 472789)

Let `G` be an fppf group scheme over a field `k` (in particular, a smooth connected proper
algebraic group, i.e., an abelian variety `A / k`). We formalize the exact equivalence for
separatedness of the classifying stack `BG` over `k`:

1. **Diagonal fiber on trivial torsors**: Over any `k`-scheme `T`, the `Isom`-presheaf
   `Isom_T(G_T, G_T)` of the trivial `G`-torsor is canonically isomorphic to `G_T`.
2. **Fppf-local triviality of `Isom_T(E₁, E₂)`**: For any two `G`-torsors `E₁, E₂` over `T`,
   there is an fppf cover `u : T' → T` over which `Isom_T(E₁, E₂) ×_T T' ≅ G_{T'}`.
3. **Commutative / Abelian case**: When `G` is commutative, `Isom_T(E₁, E₂)` naturally carries
   a `G`-torsor structure over `T`.
4. **Main criterion**: `BG` is separated over `k` (i.e., the diagonal fiber `Isom_T(E₁, E₂) → T`
   is proper for all `T` and all `G`-torsors `E₁, E₂` over `T`) if and only if `G → Spec k`
   is proper.
5. **Abelian variety corollary**: If `A` is an abelian variety over `k` (commutative and proper
   over `k`), then `BA` is separated over `k`, and every `Isom_T(E₁, E₂)` is both an `A`-torsor
   over `T` and proper over `T`.
-/

namespace OMA.S_mo_472789

/-! ## 1. Fppf Site of `k`-Schemes -/

structure SiteData where
  Obj : Type
  Hom : Obj → Obj → Type
  id : ∀ X, Hom X X
  comp : ∀ {X Y Z}, Hom X Y → Hom Y Z → Hom X Z
  id_comp : ∀ {X Y} (f : Hom X Y), comp (id X) f = f
  comp_id : ∀ {X Y} (f : Hom X Y), comp f (id Y) = f
  comp_assoc : ∀ {W X Y Z} (f : Hom W X) (g : Hom X Y) (h : Hom Y Z),
    comp (comp f g) h = comp f (comp g h)
  base : Obj
  toBase : ∀ X, Hom X base
  isFppfCover : ∀ {U V}, Hom U V → Prop
  fppf_id : ∀ X, isFppfCover (id X)
  fppf_comp : ∀ {U V W} {f : Hom U V} {g : Hom V W},
    isFppfCover f → isFppfCover g → isFppfCover (comp f g)
  fppf_pullback : ∀ {U V T} (f : Hom U T) (g : Hom V T),
    isFppfCover f →
    ∃ (W : Obj) (p1 : Hom W U) (p2 : Hom W V),
      comp p1 f = comp p2 g ∧ isFppfCover p2

/-! ## 2. Presheaves Over `T` and Group Sheaves -/

/-- A presheaf of sets on the slice category `Sch / T`. -/
structure Presheaf (S : SiteData) (T : S.Obj) where
  Sect : ∀ {U : S.Obj}, S.Hom U T → Type
  res : ∀ {U V : S.Obj} {f : S.Hom U T} {g : S.Hom V T} (h : S.Hom U V),
    S.comp h g = f → Sect g → Sect f
  res_id : ∀ {U : S.Obj} {f : S.Hom U T} (x : Sect f),
    res (S.id U) (S.id_comp f) x = x
  res_comp : ∀ {U V W : S.Obj} {f : S.Hom U T} {g : S.Hom V T} {k : S.Hom W T}
    (h1 : S.Hom U V) (h2 : S.Hom V W)
    (h1g : S.comp h1 g = f) (h2k : S.comp h2 k = g) (x : Sect k),
    res h1 h1g (res h2 h2k x) =
      res (S.comp h1 h2) (by rw [S.comp_assoc, h2k, h1g]) x

/-- Pullback (base change) of a presheaf over `T` along a morphism `u : T' → T`. -/
def pullbackPresheaf {S : SiteData} {T' T : S.Obj}
    (F : Presheaf S T) (u : S.Hom T' T) : Presheaf S T' where
  Sect := fun f => F.Sect (S.comp f u)
  res := fun h hgf x => F.res h (by rw [← S.comp_assoc, hgf]) x
  res_id := fun x => F.res_id x
  res_comp := fun h1 h2 h1g h2k x => F.res_comp h1 h2 _ _ x

/-- Isomorphism of presheaves on `Sch / T`. -/
structure PresheafIso {S : SiteData} {T : S.Obj} (F₁ F₂ : Presheaf S T) where
  toFun : ∀ {U : S.Obj} (f : S.Hom U T), F₁.Sect f → F₂.Sect f
  invFun : ∀ {U : S.Obj} (f : S.Hom U T), F₂.Sect f → F₁.Sect f
  toFun_nat : ∀ {U V : S.Obj} {f : S.Hom U T} {g : S.Hom V T}
    (h : S.Hom U V) (hgf : S.comp h g = f) (x : F₁.Sect g),
    toFun f (F₁.res h hgf x) = F₂.res h hgf (toFun g x)
  invFun_nat : ∀ {U V : S.Obj} {f : S.Hom U T} {g : S.Hom V T}
    (h : S.Hom U V) (hgf : S.comp h g = f) (y : F₂.Sect g),
    invFun f (F₂.res h hgf y) = F₁.res h hgf (invFun g y)
  left_inv : ∀ {U : S.Obj} (f : S.Hom U T) (x : F₁.Sect f), invFun f (toFun f x) = x
  right_inv : ∀ {U : S.Obj} (f : S.Hom U T) (y : F₂.Sect f), toFun f (invFun f y) = y

/-- A group sheaf (e.g., an algebraic group scheme) on `S`. -/
structure GroupSheaf (S : SiteData) where
  Sect : S.Obj → Type
  res : ∀ {U V : S.Obj}, S.Hom U V → Sect V → Sect U
  res_id : ∀ {U : S.Obj} (x : Sect U), res (S.id U) x = x
  res_comp : ∀ {U V W : S.Obj} (h1 : S.Hom U V) (h2 : S.Hom V W) (x : Sect W),
    res h1 (res h2 x) = res (S.comp h1 h2) x
  one : ∀ {U : S.Obj}, Sect U
  mul : ∀ {U : S.Obj}, Sect U → Sect U → Sect U
  inv : ∀ {U : S.Obj}, Sect U → Sect U
  mul_assoc : ∀ {U : S.Obj} (x y z : Sect U), mul (mul x y) z = mul x (mul y z)
  one_mul : ∀ {U : S.Obj} (x : Sect U), mul one x = x
  mul_one : ∀ {U : S.Obj} (x : Sect U), mul x one = x
  inv_mul : ∀ {U : S.Obj} (x : Sect U), mul (inv x) x = one
  mul_inv : ∀ {U : S.Obj} (x : Sect U), mul x (inv x) = one
  res_one : ∀ {U V : S.Obj} (h : S.Hom U V), res h one = one
  res_mul : ∀ {U V : S.Obj} (h : S.Hom U V) (x y : Sect V),
    res h (mul x y) = mul (res h x) (res h y)
  sheaf_sep : ∀ {U V : S.Obj} (u : S.Hom U V) (a b : Sect V),
    S.isFppfCover u → res u a = res u b → a = b
  sheaf_glue : ∀ {U V : S.Obj} (u : S.Hom U V) (s : Sect U),
    S.isFppfCover u →
    (∀ {W : S.Obj} (p₁ p₂ : S.Hom W U), S.comp p₁ u = S.comp p₂ u → res p₁ s = res p₂ s) →
    ∃ a : Sect V, res u a = s

/-- Commutativity of a group sheaf `G`. -/
def isCommutativeGroupSheaf {S : SiteData} (G : GroupSheaf S) : Prop :=
  ∀ (U : S.Obj) (x y : G.Sect U), G.mul x y = G.mul y x

/-- The base-changed group presheaf `G_T` over `T`. -/
def groupPresheaf {S : SiteData} (G : GroupSheaf S) (T : S.Obj) : Presheaf S T where
  Sect := fun {U} _ => G.Sect U
  res := fun h _ x => G.res h x
  res_id := fun x => G.res_id x
  res_comp := fun h1 h2 _ _ x => G.res_comp h1 h2 x

/-! ## 3. `G`-Torsors and the `Isom`-Presheaf -/

/--
A right `G`-torsor `E` over `T`: a presheaf on `Sch / T` equipped with a functorial,
simply transitive right `G`-action that is nonempty over some fppf cover `u : T' → T`.
-/
structure GTorsor {S : SiteData} (G : GroupSheaf S) (T : S.Obj) where
  presheaf : Presheaf S T
  act : ∀ {U : S.Obj} {f : S.Hom U T}, presheaf.Sect f → G.Sect U → presheaf.Sect f
  act_one : ∀ {U : S.Obj} {f : S.Hom U T} (x : presheaf.Sect f), act x G.one = x
  act_mul : ∀ {U : S.Obj} {f : S.Hom U T} (x : presheaf.Sect f) (g₁ g₂ : G.Sect U),
    act (act x g₁) g₂ = act x (G.mul g₁ g₂)
  act_nat : ∀ {U V : S.Obj} {f : S.Hom U T} {g : S.Hom V T}
    (h : S.Hom U V) (hgf : S.comp h g = f) (x : presheaf.Sect g) (a : G.Sect V),
    presheaf.res h hgf (act x a) = act (presheaf.res h hgf x) (G.res h a)
  act_inj : ∀ {U : S.Obj} {f : S.Hom U T} (x : presheaf.Sect f) {a b : G.Sect U},
    act x a = act x b → a = b
  act_surj : ∀ {U : S.Obj} {f : S.Hom U T} (x y : presheaf.Sect f),
    ∃ a : G.Sect U, act x a = y
  fppf_nonempty : ∃ (T' : S.Obj) (u : S.Hom T' T),
    S.isFppfCover u ∧ Nonempty (presheaf.Sect u)

/-- The trivial `G`-torsor `G_T` over `T` (with right multiplication). -/
def trivialTorsor {S : SiteData} (G : GroupSheaf S) (T : S.Obj) : GTorsor G T where
  presheaf := groupPresheaf G T
  act := fun x a => G.mul x a
  act_one := fun x => G.mul_one x
  act_mul := fun x g₁ g₂ => G.mul_assoc x g₁ g₂
  act_nat := fun h _ x a => G.res_mul h x a
  act_inj := fun {U} _ x {a b} h => by
    let x' : G.Sect U := x
    have h1 : G.mul (G.inv x') (G.mul x' a) = G.mul (G.inv x') (G.mul x' b) :=
      congrArg (G.mul (G.inv x')) h
    rw [← G.mul_assoc, ← G.mul_assoc, G.inv_mul, G.one_mul, G.one_mul] at h1
    exact h1
  act_surj := fun {U} _ x y =>
    ⟨G.mul (G.inv (x : G.Sect U)) y,
      (G.mul_assoc (U := U) x (G.inv x) y).symm.trans
        (Eq.trans (congrArg (fun t => G.mul t y) (G.mul_inv x)) (G.one_mul y))⟩
  fppf_nonempty := ⟨T, S.id T, S.fppf_id T, ⟨G.one⟩⟩

/--
A `G`-equivariant morphism `E₁|_U → E₂|_U` over `f : U → T`, indexed over arbitrary
`k : W → U` and `kf : W → T` with `k ∘ f = kf` so restriction is transport-free.
-/
structure LocalTorsorMor {S : SiteData} {G : GroupSheaf S} {T U : S.Obj}
    (E₁ E₂ : GTorsor G T) (f : S.Hom U T) where
  map : ∀ {W : S.Obj} (k : S.Hom W U) {kf : S.Hom W T}, S.comp k f = kf →
    E₁.presheaf.Sect kf → E₂.presheaf.Sect kf
  map_nat : ∀ {W₁ W₂ : S.Obj} {k₁ : S.Hom W₁ U} {k₂ : S.Hom W₂ U}
    {kf₁ : S.Hom W₁ T} {kf₂ : S.Hom W₂ T}
    (m : S.Hom W₁ W₂) (hmk : S.comp m k₂ = k₁)
    (hkf₁ : S.comp k₁ f = kf₁) (hkf₂ : S.comp k₂ f = kf₂)
    (x : E₁.presheaf.Sect kf₂),
    map k₁ hkf₁ (E₁.presheaf.res m (by rw [← hkf₂, ← S.comp_assoc, hmk, hkf₁]) x) =
      E₂.presheaf.res m (by rw [← hkf₂, ← S.comp_assoc, hmk, hkf₁]) (map k₂ hkf₂ x)
  map_act : ∀ {W : S.Obj} (k : S.Hom W U) {kf : S.Hom W T} (hkf : S.comp k f = kf)
    (x : E₁.presheaf.Sect kf) (a : G.Sect W),
    map k hkf (E₁.act x a) = E₂.act (map k hkf x) a

/-- Restriction of a local torsor morphism along `h : U → V` with `h ∘ g = f`. -/
def resLocalTorsorMor {S : SiteData} {G : GroupSheaf S} {T U V : S.Obj}
    {f : S.Hom U T} {g : S.Hom V T}
    {E₁ E₂ : GTorsor G T} (h : S.Hom U V) (hgf : S.comp h g = f)
    (φ : LocalTorsorMor E₁ E₂ g) : LocalTorsorMor E₁ E₂ f where
  map := fun {_} k {_} hkf x => φ.map (S.comp k h) (by rw [S.comp_assoc, hgf, hkf]) x
  map_nat := fun m hmk hkf₁ hkf₂ x =>
    φ.map_nat m (by rw [← S.comp_assoc, hmk])
      (by rw [S.comp_assoc, hgf, hkf₁]) (by rw [S.comp_assoc, hgf, hkf₂]) x
  map_act := fun {_} k {_} hkf x a =>
    φ.map_act (S.comp k h) (by rw [S.comp_assoc, hgf, hkf]) x a

/--
The `Isom`-presheaf `Isom_T(E₁, E₂)` on `Sch / T`, representing the 2-fiber product of the
diagonal `Δ : BG → BG × BG` along `(E₁, E₂) : T → BG × BG`.
-/
def isomPresheaf {S : SiteData} {G : GroupSheaf S} {T : S.Obj}
    (E₁ E₂ : GTorsor G T) : Presheaf S T where
  Sect := fun f => LocalTorsorMor E₁ E₂ f
  res := fun h hgf φ => resLocalTorsorMor h hgf φ
  res_id := by
    intro U f φ
    cases φ with
    | mk map map_nat map_act =>
      dsimp only [resLocalTorsorMor]
      congr 1
      funext W k kf hkf x
      have hkid : S.comp k (S.id U) = k := S.comp_id k
      have hnat := map_nat (k₁ := k) (k₂ := S.comp k (S.id U)) (S.id W)
        (by rw [S.id_comp, hkid]) hkf (by rw [hkid, hkf]) x
      have hl : E₁.presheaf.res (S.id W) (S.id_comp kf) x = x := E₁.presheaf.res_id x
      have hr : E₂.presheaf.res (S.id W) (S.id_comp kf) (map (S.comp k (S.id U)) (by rw [hkid, hkf]) x) =
          map (S.comp k (S.id U)) (by rw [hkid, hkf]) x := E₂.presheaf.res_id _
      rw [hl, hr] at hnat
      exact hnat.symm
  res_comp := by
    intro U V W f g k h1 h2 h1g h2k φ
    cases φ with
    | mk map map_nat map_act =>
      dsimp only [resLocalTorsorMor]
      congr 1
      funext Z m mf hmf x
      have ha : S.comp (S.comp m h1) h2 = S.comp m (S.comp h1 h2) := S.comp_assoc m h1 h2
      have hnat := map_nat (k₁ := S.comp m (S.comp h1 h2)) (k₂ := S.comp (S.comp m h1) h2)
        (S.id Z) (by rw [S.id_comp, ha])
        (by rw [S.comp_assoc, S.comp_assoc, h2k, h1g, hmf])
        (by rw [S.comp_assoc, h2k, S.comp_assoc, h1g, hmf]) x
      have hl : E₁.presheaf.res (S.id Z) (S.id_comp mf) x = x := E₁.presheaf.res_id x
      have hr : E₂.presheaf.res (S.id Z) (S.id_comp mf)
          (map (S.comp (S.comp m h1) h2) (by rw [S.comp_assoc, h2k, S.comp_assoc, h1g, hmf]) x) =
          map (S.comp (S.comp m h1) h2) (by rw [S.comp_assoc, h2k, S.comp_assoc, h1g, hmf]) x :=
        E₂.presheaf.res_id _
      rw [hl, hr] at hnat
      exact hnat.symm

/-! ## 4. Properness on the Site and Separatedness of `BG` -/

/--
Axioms for proper morphisms of algebraic spaces / sheaves over a base scheme in `S`:
invariance under isomorphism, stability under base change, and fppf-locality on the target.
-/
structure ProperNotion (S : SiteData) where
  isProper : ∀ (T : S.Obj), Presheaf S T → Prop
  proper_of_iso : ∀ {T : S.Obj} {F₁ F₂ : Presheaf S T},
    PresheafIso F₁ F₂ → isProper T F₂ → isProper T F₁
  proper_base_change : ∀ {T' T : S.Obj} (u : S.Hom T' T) (F : Presheaf S T),
    isProper T F → isProper T' (pullbackPresheaf F u)
  proper_fppf_local : ∀ {T' T : S.Obj} (u : S.Hom T' T) (F : Presheaf S T),
    S.isFppfCover u → isProper T' (pullbackPresheaf F u) → isProper T F

/--
The classifying stack `BG` is separated over `k` if its diagonal `Δ : BG → BG ×_k BG`
is proper, i.e., for every `k`-scheme `T` and every pair of `G`-torsors `E₁, E₂` over `T`,
the `Isom`-presheaf `Isom_T(E₁, E₂)` is proper over `T`.
-/
def isSeparatedBG {S : SiteData} (P : ProperNotion S) (G : GroupSheaf S) : Prop :=
  ∀ (T : S.Obj) (E₁ E₂ : GTorsor G T), P.isProper T (isomPresheaf E₁ E₂)

/-- An abelian variety over `k` is (in particular) a commutative, proper group scheme over `k`. -/
def isAbelianVariety {S : SiteData} (P : ProperNotion S) (G : GroupSheaf S) : Prop :=
  isCommutativeGroupSheaf G ∧ P.isProper S.base (groupPresheaf G S.base)

/-! ## 5. Main Theorem (MO 472789) -/

/--
**Separatedness of the classifying stack `BG` of an abelian variety (MO 472789).**

For any fppf site `S`, any properness notion `P`, and any group sheaf `G` on `S`:
1. **Trivial-torsor `Isom` equals `G`**: For any `T`, `Isom_T(G_T, G_T) ≅ G_T`.
2. **Fppf-local triviality of `Isom_T(E₁, E₂)`**: For any two `G`-torsors `E₁, E₂` over `T`,
   there exists an fppf cover `u : T' → T` such that `Isom_T(E₁, E₂) ×_T T' ≅ G_{T'}`.
3. **Abelian / Commutative `Isom` is a `G`-torsor**: If `G` is commutative, then for any two
   `G`-torsors `E₁, E₂` over `T`, `Isom_T(E₁, E₂)` carries a `G`-torsor structure over `T`.
4. **Main criterion**: `BG` is separated over `k` if and only if `G` is proper over `k`.
5. **Abelian variety corollary**: If `A` is an abelian variety over `k`, then `BA` is separated
   over `k`, and for every `T` and every pair of `A`-torsors `E₁, E₂` over `T`, `Isom_T(E₁, E₂)`
   is both an `A`-torsor over `T` and proper over `T`.
-/
theorem main :
    ∀ (S : SiteData) (P : ProperNotion S) (G : GroupSheaf S),
      -- (1) Diagonal fiber over trivial torsors is canonically isomorphic to G_T
      (∀ (T : S.Obj),
        Nonempty (PresheafIso
          (isomPresheaf (trivialTorsor G T) (trivialTorsor G T))
          (groupPresheaf G T))) ∧
      -- (2) Fppf-local triviality of Isom_T(E₁, E₂)
      (∀ (T : S.Obj) (E₁ E₂ : GTorsor G T),
        ∃ (T' : S.Obj) (u : S.Hom T' T),
          S.isFppfCover u ∧
          Nonempty (PresheafIso (pullbackPresheaf (isomPresheaf E₁ E₂) u) (groupPresheaf G T'))) ∧
      -- (3) When G is commutative, Isom_T(E₁, E₂) is itself a G-torsor over T
      (isCommutativeGroupSheaf G →
        ∀ (T : S.Obj) (E₁ E₂ : GTorsor G T),
          ∃ (I : GTorsor G T), I.presheaf = isomPresheaf E₁ E₂) ∧
      -- (4) Exact equivalence: BG is separated ↔ G is proper over k
      (isSeparatedBG P G ↔ P.isProper S.base (groupPresheaf G S.base)) ∧
      -- (5) Abelian variety corollary: BA is separated and every Isom_T(E₁, E₂) is a proper A-torsor
      (isAbelianVariety P G →
        isSeparatedBG P G ∧
        ∀ (T : S.Obj) (E₁ E₂ : GTorsor G T),
          P.isProper T (isomPresheaf E₁ E₂) ∧
          ∃ (I : GTorsor G T), I.presheaf = isomPresheaf E₁ E₂) := by
  sorry

end OMA.S_mo_472789
