import OMAStatements.S_opg_cores_of_cayley_graphs

/-!
# Cores of cubelike graphs via attained sums and commuting swaps

Source: Nešetřil and Šámal, Open Problem Garden, Cores of Cayley graphs.
Background: Mančinska, Pivotto, Roberson and Royle, arXiv:1808.02051.
Credit: @Deldor14.

Translate each homomorphic copy of the core inside the host, then project
back to the core. Each composite is an automorphism. This makes adjacency
and distinctness exact on every pair with an attained difference.
A full-sized subspace of attained sums therefore suffices. We construct
one whenever the core has density at least one half.

In a minimum-dimensional representation, every linear rank drop has an
explicit failed edge constraint. Symmetric swaps of a basepoint exist.
A commuting selection makes the core a binary vector space, and failure
forces two different reversals of some pair at every basepoint. The
remaining selection questions distinguish fibres of size four and larger.
-/

namespace OMA.R_opg_cores_of_cayley_graphs_R2
open OMA.S_opg_cores_of_cayley_graphs SimpleGraph
open scoped Classical
section
variable {k : ℕ} {S : Set (Fin k → ZMod 2)} {W : Type} [Fintype W] {H : SimpleGraph W}

private theorem self_add (x : Fin k → ZMod 2) : x + x = 0 := by
  ext i
  exact show x i + x i = 0 from (by generalize x i = t; revert t; decide)

private theorem restore (x y : Fin k → ZMod 2) : x + y + y = x := by
  rw [add_assoc,self_add,add_zero]

private theorem reflects (f : H →g H) (h : Function.Injective f) {u v : W}
    (huv : H.Adj (f u) (f v)) : H.Adj u v := by
  let E := {p : W × W // H.Adj p.1 p.2}
  let g : E → E := fun p => ⟨(f p.val.1,f p.val.2),f.map_rel p.property⟩
  have inj : Function.Injective g := fun a b he => Subtype.ext
    (Prod.ext (h (congrArg (fun e : E => e.val.1) he))
      (h (congrArg (fun e : E => e.val.2) he)))
  obtain ⟨⟨⟨a,b⟩,hab⟩,he⟩ := (Finite.injective_iff_bijective.mp inj).surjective ⟨(f u,f v),huv⟩
  obtain rfl : a = u := h (congrArg (fun e : E => e.val.1) he)
  obtain rfl : b = v := h (congrArg (fun e : E => e.val.2) he)
  exact hab

private theorem shift_adj (x y t : Fin k → ZMod 2) :
    (cay k S).Adj (x+t) (y+t) ↔ (cay k S).Adj x y := by
  simp [cay,fromRel_adj,sub_eq_add_neg,add_assoc,add_comm]

private theorem transfer (i : H →g cay k S) (p : cay k S →g H)
    (hc : ∀ f : H →g H, Function.Bijective f)
    (x y : Fin k → ZMod 2) (h : ∃ a b, i a + i b = x+y) :
    (p x = p y → x = y) ∧ (H.Adj (p x) (p y) ↔ (cay k S).Adj x y) := by
  obtain ⟨a,b,hab⟩ := h
  let t := i a + x
  let f : H →g H := ⟨fun u => p (i u + t), fun {u v} huv =>
    p.map_rel ((shift_adj _ _ t).mpr (i.map_rel huv))⟩
  have xa : i a + t = x := by unfold t; rw [← add_assoc,self_add,zero_add]
  have yb : i b + t = y := by
    unfold t
    rw [← add_assoc,add_comm (i b),hab,add_comm x y,restore]
  have ex : f a = p x := congrArg p xa
  have ey : f b = p y := congrArg p yb
  refine ⟨fun eq => ?_,fun adj => ?_, fun adj => p.map_rel adj⟩
  · have e := (hc f).injective (ex.trans (eq.trans ey.symm))
    exact xa.symm.trans ((congrArg (fun u => i u + t) e).trans yb)
  · rw [← ex,← ey] at adj
    rw [← xa,← yb,shift_adj]
    exact i.map_rel (reflects f (hc f).injective adj)

/-- A subspace in the sumset of any homomorphic copy gives an induced
cubelike subgraph of the core. At full size this gives the desired isomorphism. -/
theorem flat (i : H →g cay k S) (p : cay k S →g H)
    (hc : ∀ f : H →g H, Function.Bijective f)
    (B : Submodule (ZMod 2) (Fin k → ZMod 2))
    (hB : Fintype.card W ≤ Fintype.card B)
    (sub : ∀ z ∈ B, ∃ a b, i a + i b = z) :
    ∃ (j : ℕ) (T : Set (Fin j → ZMod 2)), Nonempty (H ≃g cay j T) := by
  let j := Module.finrank (ZMod 2) B
  let e : (Fin j → ZMod 2) ≃ₗ[ZMod 2] B := (Module.finBasis (ZMod 2) B).equivFun.symm
  let L := B.subtype.comp e.toLinearMap
  have linj : Function.Injective L := fun _ _ he => e.injective (Subtype.ext he)
  have both (x y) := transfer i p hc (L x) (L y)
    (sub _ (B.add_mem (e x).property (e y).property))
  let g := fun x => p (L x)
  have inj : Function.Injective g := fun x y h => linj ((both x y).1 h)
  have bij : Function.Bijective g := (Fintype.bijective_iff_injective_and_card g).mpr
    ⟨inj,le_antisymm (Fintype.card_le_of_injective _ inj)
      (hB.trans_eq (Fintype.card_congr e.toEquiv).symm)⟩
  let T := L ⁻¹' S
  suffices hh : ∀ x y, H.Adj (g x) (g y) ↔ (cay j T).Adj x y by
    let iso : cay j T ≃g H := { toEquiv := Equiv.ofBijective g bij, map_rel_iff' := hh _ _ }
    exact ⟨j,T,⟨iso.symm⟩⟩
  intro x y
  unfold g
  rw [(both x y).2]
  simp [cay,fromRel_adj,T,linj.eq_iff]
end
section
variable {k : ℕ} {W : Type} [Fintype W]

private theorem complement (i : W → (Fin k → ZMod 2)) (hi : Function.Injective i)
    (half : Fintype.card (Fin k → ZMod 2) ≤ 2 * Fintype.card W)
    (t : Fin k → ZMod 2) (miss : ¬ ∃ a b, i a + i b = t) :
    ∀ x, x + t ∈ Set.range i ↔ x ∉ Set.range i := by
  let f : W ⊕ W → (Fin k → ZMod 2) := Sum.elim i (fun b => i b + t)
  have neq (a b) : i a ≠ i b + t := by
    intro he
    exact miss ⟨a,b,by rw [he,add_comm (i b) t,restore]⟩
  have inj : Function.Injective f := by
    rintro (a|a) (b|b) he
    · exact congrArg Sum.inl (hi he)
    · exact (neq a b he).elim
    · exact (neq b a he.symm).elim
    · exact congrArg Sum.inr (hi (add_right_cancel he))
  have bij : Function.Bijective f := (Fintype.bijective_iff_injective_and_card f).mpr
    ⟨inj,le_antisymm (Fintype.card_le_of_injective f inj)
      (by rw [Fintype.card_sum]; omega)⟩
  intro x
  constructor
  · rintro ⟨a,h⟩ ⟨b,rfl⟩
    exact neq a b h
  · intro hx
    obtain ⟨a,ha⟩ := bij.surjective x
    cases a with
    | inl a => exact (hx ⟨a,ha⟩).elim
    | inr b =>
      change i b + t = x at ha
      exact ⟨b,by rw [← ha,restore]⟩

/-- At density at least one half the missing sums, if any, form a coset of
the period space. A separating functional gives a hyperplane of attained sums. -/
theorem half_flat (i : W → (Fin k → ZMod 2)) (hi : Function.Injective i)
    (half : Fintype.card (Fin k → ZMod 2) ≤ 2 * Fintype.card W) :
    ∃ B : Submodule (ZMod 2) (Fin k → ZMod 2), Fintype.card W ≤ Fintype.card B ∧
      ∀ z ∈ B, ∃ a b, i a + i b = z := by
  by_cases full : ∀ z, ∃ a b, i a + i b = z
  · exact ⟨⊤,Fintype.card_le_of_injective (fun a => (⟨i a,Submodule.mem_top⟩ :
      (⊤ : Submodule (ZMod 2) (Fin k → ZMod 2)))) (fun _ _ h => hi (congrArg Subtype.val h)),
      fun z _ => full z⟩
  obtain ⟨t,mt⟩ := not_forall.mp full
  let P : Submodule (ZMod 2) (Fin k → ZMod 2) :=
    { carrier := {u | ∀ x, x + u ∈ Set.range i ↔ x ∈ Set.range i}
      zero_mem' := fun x => by simp
      add_mem' := by
        intro a b ha hb x
        rw [← add_assoc]
        exact (hb (x+a)).trans (ha x)
      smul_mem' := by
        intro c x hx
        have h : c = 0 ∨ c = 1 := by revert c; decide
        rcases h with rfl|rfl
        · rw [zero_smul]; exact fun y => by simp
        · rw [one_smul]; exact hx }
  have flip := complement i hi half t mt
  have ne : t ∉ P := by
    intro ht
    have e := (ht 0).symm.trans (flip 0)
    exact (iff_not_self e)
  obtain ⟨f,nz,hf⟩ := Submodule.exists_dual_map_eq_bot_of_notMem ne inferInstance
  have ft : f t = 1 := by
    have h : ∀ z : ZMod 2, z ≠ 0 → z = 1 := by decide
    exact h _ nz
  have inj (a b) : i a ≠ i b + t := by
    intro h
    exact mt ⟨a,b,by rw [h,add_comm (i b) t,restore]⟩
  let g := fun a => if f (i a) = 0 then i a else i a + t
  have mem (a) : g a ∈ LinearMap.ker f := by
    rw [LinearMap.mem_ker]
    unfold g
    split
    · assumption
    · next h =>
      rw [map_add,ft]
      exact (show ∀ z : ZMod 2, z ≠ 0 → z+1=0 by decide) _ h
  have gi : Function.Injective g := by
    intro a b he
    unfold g at he
    split_ifs at he
    · exact hi he
    · exact (inj a b he).elim
    · exact (inj b a he.symm).elim
    · exact hi (add_right_cancel he)
  refine ⟨LinearMap.ker f,Fintype.card_le_of_injective (fun a => ⟨g a,mem a⟩)
    (fun _ _ h => gi (congrArg Subtype.val h)),?_⟩
  intro z hz
  by_contra mz
  have per : t + z ∈ P := by
    intro x
    rw [← add_assoc,complement i hi half z mz,flip,not_not]
  have zero : f (t + z) ∈ P.map f := ⟨_,per,rfl⟩
  rw [hf,Submodule.mem_bot,map_add,ft,LinearMap.mem_ker.mp hz,add_zero] at zero
  exact one_ne_zero zero
end
section
variable {k : ℕ} {S : Set (Fin k → ZMod 2)} {W : Type} [Fintype W] {H : SimpleGraph W}

theorem dense (i : H →g cay k S) (p : cay k S →g H)
    (hc : ∀ f : H →g H, Function.Bijective f)
    (half : Fintype.card (Fin k → ZMod 2) ≤ 2 * Fintype.card W) :
    ∃ (j : ℕ) (T : Set (Fin j → ZMod 2)), Nonempty (H ≃g cay j T) := by
  have inj : Function.Injective i := fun _ _ h => (hc (p.comp i)).injective (congrArg p h)
  obtain ⟨B,hB,sub⟩ := half_flat i inj half
  exact flat i p hc B hB sub

theorem fibre (i : H →g cay k S) (p : cay k S →g H)
    (hc : ∀ f : H →g H, Function.Bijective f) (w : W) :
    Fintype.card (Fin k → ZMod 2) = Fintype.card W * Fintype.card {z // p z = w} := by
  let f := fun t => (⟨fun a => p (i a + t), fun {a b} h =>
    p.map_rel ((shift_adj _ _ t).mpr (i.map_rel h))⟩ : H →g H)
  let g := fun u : W × {z // p z = w} => i u.1 + u.2.val
  have inv (u) : f (g u) u.1 = w := by
    change p (i u.1 + (i u.1 + u.2.val)) = w
    rw [← add_assoc,self_add,zero_add]
    exact u.2.property
  have hg : Function.Bijective g := by
    constructor
    · intro u v e
      have hh := inv u
      rw [e] at hh
      have uv := (hc (f (g v))).injective (hh.trans (inv v).symm)
      unfold g at e
      rw [uv] at e
      exact Prod.ext uv (Subtype.ext (add_left_cancel e))
    · intro x
      obtain ⟨a,ha⟩ := (hc (f x)).surjective w
      exact ⟨(a,⟨i a + x,ha⟩),by simp only [g,← add_assoc,self_add,zero_add]⟩
  rw [← Fintype.card_congr (Equiv.ofBijective g hg),Fintype.card_prod]
end

section
variable {k : ℕ} {W : Type} {H : SimpleGraph W}

/-- A label map and the condition on its edge differences reconstruct the
cubelike host. This also applies after a projection of the labels. -/
private theorem realize (i : W → (Fin k → ZMod 2)) (p : (Fin k → ZMod 2) → W)
    (good : ∀ a b, H.Adj a b → ∀ x, H.Adj (p x) (p (x+(i a+i b)))) :
    ∃ S, ∃ e : H →g cay k S, ∃ q : cay k S →g H,
      (∀ a, e a = i a) ∧ (∀ x, q x = p x) := by
  let S := {t | ∃ a b, H.Adj a b ∧ i a + i b = t}
  have neg (x : Fin k → ZMod 2) : -x = x := neg_eq_of_add_eq_zero_right (self_add x)
  have fwd {a b} (h : H.Adj a b) : (cay k S).Adj (i a) (i b) := by
    rw [cay,fromRel_adj]
    refine ⟨?_,Or.inl ⟨a,b,h,by rw [sub_eq_add_neg,neg]⟩⟩
    intro he
    have e := good a b h 0
    rw [he,self_add,add_zero] at e
    exact e.ne rfl
  have aux {x y : Fin k → ZMod 2} (h : x-y ∈ S) : H.Adj (p x) (p y) := by
    obtain ⟨a,b,ab,he⟩ := h
    have e := good a b ab x
    rw [he,sub_eq_add_neg,neg,← add_assoc,self_add,zero_add] at e
    exact e
  have back {x y} (h : (cay k S).Adj x y) : H.Adj (p x) (p y) := by
    rw [cay,fromRel_adj] at h
    exact h.2.elim aux (fun he => (aux he).symm)
  exact ⟨S,⟨i,fun h => fwd h⟩,⟨p,fun h => back h⟩,fun _ => rfl,fun _ => rfl⟩

private theorem good_host {S : Set (Fin k → ZMod 2)} (i : H →g cay k S) (p : cay k S →g H)
    (a b) (h : H.Adj a b) (x) : H.Adj (p x) (p (x+(i a+i b))) := by
  have e := (shift_adj (S := S) _ _ (i a + x)).mpr (i.map_rel h)
  have h1 : i a + (i a + x) = x := by rw [← add_assoc,self_add,zero_add]
  have h2 : i b + (i a + x) = x + (i a + i b) := by abel
  rw [h1,h2] at e
  exact p.map_rel e
end
section
variable {W : Type} [Fintype W] {H : SimpleGraph W}

/-- Pairwise commuting edge-preserving maps which swap one origin with
the prescribed points suffice. No group laws on the indices are assumed. -/
theorem commuting (o : W) (f : W → W → W) (at_o : ∀ a, f a o = a)
    (swap : ∀ a, f a a = o)
    (hom : ∀ a x y, H.Adj x y → H.Adj (f a x) (f a y))
    (comm : ∀ a b x, f a (f b x) = f b (f a x)) :
    ∃ (j : ℕ) (T : Set (Fin j → ZMod 2)), Nonempty (H ≃g cay j T) := by
  have sym (x y) : f x y = f y x := by simpa only [at_o] using comm x y o
  have ass (x y z) : f (f x y) z = f x (f y z) := by
    rw [sym _ z,comm z x,sym z y]
  let : Zero W := ⟨o⟩
  let : Add W := ⟨f⟩
  let : Neg W := ⟨id⟩
  let : AddCommGroup W := {
    add := f
    zero := o
    neg := id
    add_assoc := ass
    add_comm := sym
    add_zero := at_o
    zero_add := fun x => (sym o x).trans (at_o x)
    neg_add_cancel := swap
    nsmul := nsmulRec
    zsmul := zsmulRec
    sub := f
    sub_eq_add_neg := fun _ _ => rfl }
  let : Module (ZMod 2) W := AddCommGroup.zmodModule (fun x => by
    rw [two_smul];exact swap x)
  let j := Module.finrank (ZMod 2) W
  let e : W ≃ₗ[ZMod 2] (Fin j → ZMod 2) := (Module.finBasis (ZMod 2) W).equivFun
  let T := {v | H.Adj (e.symm v) 0}
  have neg (x : W) : -x = x := rfl
  have eq (x y : W) : e x - e y ∈ T ↔ H.Adj x y := by
    rw [← map_sub,sub_eq_add_neg,neg]
    change H.Adj (e.symm (e (x+y))) 0 ↔ _
    rw [e.symm_apply_apply]
    constructor
    · intro h
      have hh : H.Adj (y + (x+y)) (y+0) := hom y _ _ h
      simpa only [add_comm y x,add_left_comm y x,show y+y=0 from swap y,add_zero] using hh
    · intro h
      have hh : H.Adj (y+x) (y+y) := hom y _ _ h
      rwa [add_comm y x,show y+y=0 from swap y] at hh
  have adj (x y) : (cay j T).Adj (e x) (e y) ↔ H.Adj x y := by
    rw [cay,fromRel_adj,eq,eq]
    exact ⟨fun h => h.2.elim id Adj.symm,fun h => ⟨e.injective.ne h.ne, Or.inl h⟩⟩
  exact ⟨j,T,⟨{ toEquiv := e.toEquiv, map_rel_iff' := adj _ _ }⟩⟩
end

section
variable {W : Type} [Fintype W] {H : SimpleGraph W} {k : ℕ}
private theorem no_drop
    (mn : ∀ j (T : Set (Fin j → ZMod 2)), Nonempty (cay j T →g H) →
      Nonempty (H →g cay j T) → k ≤ j)
    (i : W → (Fin k → ZMod 2)) (p : (Fin k → ZMod 2) → W)
    (L : (Fin k → ZMod 2) →ₗ[ZMod 2] (Fin k → ZMod 2)) (hL : ¬ Function.Surjective L) :
    ∃ a b, H.Adj a b ∧ ∃ x ∈ LinearMap.range L,
      ¬ H.Adj (p x) (p (x + L (i a + i b))) := by
  by_contra ht
  let B := LinearMap.range L
  let j := Module.finrank (ZMod 2) B
  let e : B ≃ₗ[ZMod 2] (Fin j → ZMod 2) := (Module.finBasis (ZMod 2) B).equivFun
  let u := fun a => e (L.rangeRestrict (i a))
  let q := fun x => p (e.symm x).val
  have good (a b) (ab : H.Adj a b) (x) : H.Adj (q x) (q (x+(u a+u b))) := by
    have hh : H.Adj (p (e.symm x).val) (p ((e.symm x).val + L (i a + i b))) :=
      Classical.byContradiction fun hn => ht ⟨a,b,ab,_,(e.symm x).property,hn⟩
    rw [map_add] at hh
    unfold q u
    rw [map_add,map_add,e.symm_apply_apply,e.symm_apply_apply]
    exact hh
  obtain ⟨T,a,b,_,_⟩ := realize u q good
  have lt : j < k := by
    have ne : B ≠ ⊤ := fun he => hL (LinearMap.range_eq_top.mp he)
    simpa [Module.finrank_pi] using Submodule.finrank_lt ne
  exact Nat.not_le_of_lt lt (mn j T ⟨b⟩ ⟨a⟩)

omit [Fintype W] in
/-- Canonical swaps at the label of the origin. -/
theorem swaps (o : W) (i : W → (Fin k → ZMod 2)) (p : (Fin k → ZMod 2) → W)
    (left : ∀ a, p (i a) = a)
    (good : ∀ a b, H.Adj a b → ∀ x, H.Adj (p x) (p (x+(i a+i b)))) :
    let f := fun a b => p (i a + i b + i o)
    (∀ a, f a o = a) ∧ (∀ a, f a a = o) ∧ (∀ a b, f a b = f b a) ∧
      ∀ a x y, H.Adj x y → H.Adj (f a x) (f a y) := by
  refine ⟨fun a => by simp only [restore,left],fun a => by simp only [self_add,zero_add,left],
    fun a b => by dsimp only; rw [add_comm (i a)],?_⟩
  intro a x y h
  have hh := good x y h (i a + i x + i o)
  have he : i a + i x + i o + (i x+i y) = i a + i y + i o := by
    calc
      _ = i a + i y + i o + (i x + i x) := by abel
      _ = _ := by rw [self_add,add_zero]
  rwa [he] at hh
end

/-- In a symmetric system of swaps, the products in the two orders both
reverse the same pair whenever all rows are involutions. -/
theorem reverse_pair {W : Type} (o : W) (f : W → W → W)
    (at_o : ∀ a, f a o = a) (swap : ∀ a, f a a = o)
    (sym : ∀ a b, f a b = f b a) (inv : ∀ a b, f a (f a b) = b) (a b : W) :
    f a (f b o) = f a b ∧ f a (f b (f a b)) = o := by
  constructor
  · rw [at_o]
  · rw [sym a b,inv,swap]

section
variable {W : Type} [Fintype W] {H : SimpleGraph W} {k : ℕ}

private theorem ambiguity (i : W → (Fin k → ZMod 2)) (p : (Fin k → ZMod 2) → W)
    (hc : ∀ f : H →g H, Function.Bijective f)
    (left : ∀ a, p (i a) = a)
    (good : ∀ a b, H.Adj a b → ∀ x, H.Adj (p x) (p (x+(i a+i b))))
    (no : ¬ ∃ (j : ℕ) (T : Set (Fin j → ZMod 2)), Nonempty (H ≃g cay j T))
    (o : W) : ∃ a, a ≠ o ∧ ∃ g h : H →g H, g o = a ∧ g a = o ∧ h o = a ∧
      h a = o ∧ ∃ b, g b ≠ h b := by
  let f := fun a b => p (i a + i b + i o)
  obtain ⟨at_o,sw,sym,hom⟩ := swaps o i p left good
  change ∀ a, f a o = a at at_o
  change ∀ a, f a a = o at sw
  change ∀ a b, f a b = f b a at sym
  let F : W → (H →g H) := fun a => ⟨f a,fun h => hom a _ _ h⟩
  have inj (a) : Function.Injective (f a) := (hc (F a)).injective
  by_cases inv : ∀ a b, f a (f a b) = b
  · have nc : ¬ ∀ a b x, f a (f b x) = f b (f a x) :=
      fun c => no (commuting o f at_o sw hom c)
    obtain ⟨a,hs⟩ := not_forall.mp nc
    obtain ⟨b,hs⟩ := not_forall.mp hs
    obtain ⟨z,hz⟩ := not_forall.mp hs
    have ne : f a b ≠ o := by
      intro he
      obtain rfl : b = a := inj a (he.trans (sw a).symm)
      exact hz rfl
    have ab := reverse_pair o f at_o sw sym inv a b
    have ba := reverse_pair o f at_o sw sym inv b a
    rw [sym b a] at ba
    exact ⟨f a b,ne,(F a).comp (F b),(F b).comp (F a),ab.1,ab.2,ba.1,ba.2,z,hz⟩
  · obtain ⟨a,ha⟩ := not_forall.mp inv
    obtain ⟨b,hb⟩ := not_forall.mp ha
    have ne : a ≠ o := by
      rintro rfl
      have h : f a b = b := (sym a b).trans (at_o b)
      exact hb (by rw [h,h])
    refine ⟨a,ne,F a,(F a).comp ((F a).comp (F a)),at_o a,sw a,?_,?_,b,
      fun he => hb (inj a he.symm)⟩
    · change f a (f a (f a o)) = a
      rw [at_o,sw,at_o]
    · change f a (f a (f a a)) = o
      rw [sw,at_o,sw]
end

/-- Commuting selections for irreducible label systems of multiplicity four. -/
def H1 : Prop :=
  ∀ (k : ℕ) (W : Type) [Fintype W] (H : SimpleGraph W),
    (∀ g : H →g H, Function.Bijective g) →
    ∀ (i : W → (Fin k → ZMod 2)) (p : (Fin k → ZMod 2) → W),
    (∀ a, p (i a) = a) →
    (∀ a b, H.Adj a b → ∀ x, H.Adj (p x) (p (x+(i a+i b)))) →
    (∀ w, Fintype.card {z // p z = w} = 4) →
    (∀ B : Submodule (ZMod 2) (Fin k → ZMod 2), Fintype.card W ≤ Fintype.card B →
      ∃ z ∈ B, ¬ ∃ a b, i a + i b = z) →
    (∀ L : (Fin k → ZMod 2) →ₗ[ZMod 2] (Fin k → ZMod 2), ¬ Function.Surjective L →
      ∃ a b, H.Adj a b ∧ ∃ x ∈ LinearMap.range L, ¬ H.Adj (p x) (p (x + L (i a + i b)))) →
    (∀ o, ∃ a, a ≠ o ∧ ∃ g h : H →g H, g o = a ∧ g a = o ∧ h o = a ∧
      h a = o ∧ ∃ b, g b ≠ h b) →
    ∃ (o : W) (g : W → (H →g H)), (∀ a, g a o = a) ∧ (∀ a, g a a = o) ∧
      ∀ a b x, g a (g b x) = g b (g a x)

/-- Commuting selections for irreducible label systems with larger fibres. -/
def H2 : Prop :=
  ∀ (k : ℕ) (W : Type) [Fintype W] (H : SimpleGraph W),
    (∀ g : H →g H, Function.Bijective g) →
    ∀ (i : W → (Fin k → ZMod 2)) (p : (Fin k → ZMod 2) → W),
    (∀ a, p (i a) = a) →
    (∀ a b, H.Adj a b → ∀ x, H.Adj (p x) (p (x+(i a+i b)))) →
    (∀ w, 8 ≤ Fintype.card {z // p z = w}) →
    (∀ B : Submodule (ZMod 2) (Fin k → ZMod 2), Fintype.card W ≤ Fintype.card B →
      ∃ z ∈ B, ¬ ∃ a b, i a + i b = z) →
    (∀ L : (Fin k → ZMod 2) →ₗ[ZMod 2] (Fin k → ZMod 2), ¬ Function.Surjective L →
      ∃ a b, H.Adj a b ∧ ∃ x ∈ LinearMap.range L, ¬ H.Adj (p x) (p (x + L (i a + i b)))) →
    (∀ o, ∃ a, a ≠ o ∧ ∃ g h : H →g H, g o = a ∧ g a = o ∧ h o = a ∧
      h a = o ∧ ∃ b, g b ≠ h b) →
    ∃ (o : W) (g : W → (H →g H)), (∀ a, g a o = a) ∧ (∀ a, g a a = o) ∧
      ∀ a b x, g a (g b x) = g b (g a x)

theorem main : H1 → H2 → type_of% @OMA.S_opg_cores_of_cayley_graphs.main := by
  intro four large K S W _ H hp hi hc
  by_contra no
  let R := fun k => ∃ T : Set (Fin k → ZMod 2), Nonempty (cay k T →g H) ∧ Nonempty (H →g cay k T)
  have ex : ∃ k, R k := ⟨K,S,hp,hi⟩
  let k := Nat.find ex
  have mn (j) (T : Set (Fin j → ZMod 2)) (a : Nonempty (cay j T →g H))
      (b : Nonempty (H →g cay j T)) : k ≤ j := Nat.find_min' ex ⟨T,a,b⟩
  obtain ⟨T,⟨p⟩,⟨e⟩⟩ := (show R k from Nat.find_spec ex)
  let u := p.comp e
  let v := Equiv.ofBijective u (hc u)
  let i : H →g cay k T := ⟨fun a => e (v.symm a),fun {a b} h =>
    e.map_rel (reflects u (hc u).injective (by
      change H.Adj (v (v.symm a)) (v (v.symm b))
      simpa using h))⟩
  have left (a) : p (i a) = a := v.apply_symm_apply a
  have sparse : 2 * Fintype.card W < Fintype.card (Fin k → ZMod 2) :=
    lt_of_not_ge (fun hh => no (dense i p hc hh))
  have miss (B : Submodule (ZMod 2) (Fin k → ZMod 2))
      (h : Fintype.card W ≤ Fintype.card B) : ∃ z ∈ B, ¬ ∃ a b, i a + i b = z := by
    by_contra hn
    exact no (flat i p hc B h (fun z hz => Classical.byContradiction
      (fun he => hn ⟨z,hz,he⟩)))
  have good := good_host i p
  have rigid := no_drop mn i p
  have amb := ambiguity i p hc left good no
  have ans : ∃ (o : W) (g : W → (H →g H)), (∀ a, g a o = a) ∧ (∀ a, g a a = o) ∧
      ∀ a b x, g a (g b x) = g b (g a x) := by
    by_cases h4 : Fintype.card (Fin k → ZMod 2) = Fintype.card W * 4
    · refine four k W H hc i p left good (fun w => ?_) miss rigid amb
      have pos : 0 < Fintype.card W := Fintype.card_pos_iff.mpr ⟨w⟩
      exact Nat.eq_of_mul_eq_mul_left pos ((fibre i p hc w).symm.trans h4)
    refine large k W H hc i p left good (fun w => ?_) miss rigid amb
    let m := Fintype.card {z // p z = w}
    have eq : Fintype.card (Fin k → ZMod 2) = Fintype.card W * m := fibre i p hc w
    have dv : m ∣ 2^k := by
      have hx : m ∣ Fintype.card (Fin k → ZMod 2) := ⟨_,eq.trans (Nat.mul_comm _ _)⟩
      simpa [Fintype.card_fun,ZMod.card] using hx
    obtain ⟨s,_,he⟩ := (Nat.dvd_prime_pow Nat.prime_two).mp dv
    have lb : 2 < m := by
      by_contra! h
      rw [eq,mul_comm (Fintype.card W)] at sparse
      exact (Nat.not_lt_of_ge (Nat.mul_le_mul_right _ h)) sparse
    have ne : m ≠ 4 := fun h => h4 (by rw [eq,h])
    change 8 ≤ m
    rw [he]
    have hs : 3 ≤ s := by
      by_contra! h
      interval_cases s <;> norm_num at he <;> omega
    exact Nat.pow_le_pow_right (by decide : 0 < 2) hs
  obtain ⟨o,g,a,b,c⟩ := ans
  exact no (commuting o (fun x => g x) a b (fun x _ _ h => (g x).map_rel h) c)
end OMA.R_opg_cores_of_cayley_graphs_R2
