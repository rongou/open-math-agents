import OMAStatements.S_mo_297110

-- Credit: @AgenticEdge-CA
-- The algebra comes from Qiyue Tang, Counterexamples to eight questions on
-- representation and global dimensions, Part 7, Theorem 1.1 and Section 4.
-- https://hexagonmath.org/pdf/2612.00441v1
--
-- We take N = 16, h = 7 over the rationals and write the multiplication
-- in coordinates. We prove the bounds directly using short exact sequences.
-- The algebra has dimension 128. A module of projective dimension at least
-- 151 arises by going fifteen times around a cycle of nine Kronecker blocks.
-- Each trip gains eight steps on the ordinary edges and two on the return
-- edge. At parameter 15 the comparison map becomes invertible.
--
-- Finiteness is a separate issue. The eighteen diagonal characters have
-- finite projective dimension. Products of four elements in their common
-- kernel vanish, so a filtration gives a uniform bound on all left modules.

open CategoryTheory OMA.S_mo_297110

namespace LongResolution
noncomputable section

-- Bounding the radical by the entire algebra leaves room for any Loewy length.
theorem obstruction (k A : Type) [Field k] [Ring A] [Algebra k A]
    [FiniteDimensional k A] (b : ℕ) (hd : Module.finrank k A + 3 ≤ b)
    (hf : ∃ n : ℕ, ∀ M : ModuleCat.{0} A, HasProjectiveDimensionLT M n)
    (hl : ∃ M : ModuleCat.{0} A, ¬ HasProjectiveDimensionLT M b) :
    ∃ g l : ℕ, globalDim A = ((g : ℕ∞) : WithBot ℕ∞) ∧
      IsLeast {n : ℕ | (Ring.jacobson A) ^ n = ⊥} l ∧
      (Module.finrank k (Ring.jacobson A) : ℤ) - ((l : ℤ) - 2) < (g : ℤ) := by
  obtain ⟨n, hn⟩ := hf
  obtain ⟨M, hm⟩ := hl
  have hlow : (b : WithBot ℕ∞) ≤ globalDim A :=
    ((projectiveDimension_ge_iff M b).mpr hm).trans (le_iSup projectiveDimension M)
  have hupp : globalDim A ≤ (n : WithBot ℕ∞) :=
    iSup_le fun X => (projectiveDimension_lt_iff.mpr (hn X)).le
  have he : ∃ g : ℕ, globalDim A = ((g : ℕ∞) : WithBot ℕ∞) := by
    generalize globalDim A = d at *
    induction d with
    | bot => simp at hlow
    | coe d =>
      induction d with
      | top =>
        simp only [WithBot.coe_top, top_le_iff] at hupp
        exact (ENat.natCast_ne_top n ((WithBot.coe_eq_coe).mp hupp)).elim
      | coe d => exact ⟨d, rfl⟩
  obtain ⟨g, hg⟩ := he
  rw [hg] at hlow
  have hbg : b ≤ g := by exact_mod_cast hlow
  let : IsArtinianRing A := IsArtinianRing.of_finite k A
  have hex : ∃ l : ℕ, (Ring.jacobson A) ^ l = ⊥ := IsSemiprimaryRing.isNilpotent
  classical
  refine ⟨g, Nat.find hex, hg, Nat.isLeast_find hex, ?_⟩
  have hr : Module.finrank k (Ring.jacobson A) ≤ Module.finrank k A :=
    LinearMap.finrank_le_finrank_of_injective
      (f := (Ring.jacobson A).subtype.restrictScalars k) (Submodule.subtype_injective _)
  omega

section Homological
variable {R : Type} [Ring R] {X Y Z : ModuleCat.{0} R}

abbrev LTd (X : ModuleCat.{0} R) (n : ℕ) := HasProjectiveDimensionLT X n

def bounded (X : ModuleCat.{0} R) := ∃ n, LTd X n

theorem raiseBound {n m : ℕ} (h : LTd X n) (e : n ≤ m) : LTd X m :=
  hasProjectiveDimensionLT_of_ge X n m e

theorem projBound (h : Projective X) : LTd X 1 := inferInstance

-- Package a short exact sequence by its two maps. Only the consequences
-- for projective dimension are needed after the maps have been checked.
def Seq (X Y Z : ModuleCat.{0} R) : Prop :=
  ∃ (f : X →ₗ[R] Y) (g : Y →ₗ[R] Z), Function.Injective f ∧ Function.Surjective g ∧
    ∀ y, g y = 0 ↔ ∃ x, f x = y

lemma Seq.rules (h : Seq X Y Z) (n : ℕ) :
    (LTd X n → LTd Z n → LTd Y n) ∧
    (LTd X n → LTd Y (n+1) → LTd Z (n+1)) ∧
    (LTd Y n → LTd Z (n+1) → LTd X n) := by
  obtain ⟨f, g, hi, hs, he⟩ := h
  have hz : g.comp f = 0 := LinearMap.ext fun x => (he _).2 ⟨x, rfl⟩
  let C := ShortComplex.moduleCatMk f g hz
  have hc : C.ShortExact := {
    mono_f := (ModuleCat.mono_iff_injective _).2 hi
    epi_g := (ModuleCat.epi_iff_surjective _).2 hs
    exact := C.moduleCat_exact_iff.mpr fun y hy => (he y).mp hy }
  exact ⟨hc.hasProjectiveDimensionLT_X₂ n, hc.hasProjectiveDimensionLT_X₃ n,
    hc.hasProjectiveDimensionLT_X₁ n⟩

lemma Seq.mid (h : Seq X Y Z) (a : bounded X) (b : bounded Z) : bounded Y := by
  obtain ⟨n, hn⟩ := a
  obtain ⟨m, hm⟩ := b
  exact ⟨_, (h.rules (n+m)).1 (raiseBound hn (by omega)) (raiseBound hm (by omega))⟩

lemma Seq.last (h : Seq X Y Z) (a : bounded X) (b : bounded Y) : bounded Z := by
  obtain ⟨n, hn⟩ := a
  obtain ⟨m, hm⟩ := b
  exact ⟨_, (h.rules (n+m)).2.1 (raiseBound hn (by omega)) (raiseBound hm (by omega))⟩

lemma Seq.shift (h : Seq X Y Z) (p : Projective Y) {n : ℕ} (hn : 1 ≤ n)
    (a : ¬ LTd X n) : ¬ LTd Z (n+1) :=
  fun b => a ((h.rules n).2.2 (raiseBound (projBound p) hn) b)

lemma Seq.lift (h : Seq X Y Z) (p : LTd Y 2) {n : ℕ} (hn : 2 ≤ n)
    (a : ¬ LTd X n) : ¬ LTd Z (n+1) :=
  fun b => a ((h.rules n).2.2 (raiseBound p hn) b)

lemma projFin (p : Projective X) : bounded X := ⟨1, projBound p⟩

end Homological

-- The bound for one module also works for any direct sum of its copies.
section Sums
variable {R : Type} [Ring R] {X Y Z : ModuleCat.{0} R}

abbrev copies (I : Type) (X : ModuleCat.{0} R) := ModuleCat.of R (I →₀ X)

lemma Seq.copiesSeq (I : Type) (h : Seq X Y Z) :
    Seq (copies I X) (copies I Y) (copies I Z) := by
  obtain ⟨f, g, hi, hs, he⟩ := h
  refine ⟨Finsupp.mapRange.linearMap f, Finsupp.mapRange.linearMap g,
    Finsupp.mapRange_injective _ f.map_zero hi,
    Finsupp.mapRange_surjective _ g.map_zero hs, ?_⟩
  intro y
  change Finsupp.mapRange g g.map_zero y = 0 ↔ y ∈ Set.range (Finsupp.mapRange f f.map_zero)
  rw [Finsupp.range_mapRange]
  exact ⟨fun h i => (he _).1 (DFunLike.congr_fun h i),
    fun h => Finsupp.ext fun i => (he _).2 (h i)⟩

lemma copiesProj (I : Type) (h : Projective X) : Projective (copies I X) := by
  classical
  have hX : Module.Projective R X := X.projective_of_module_projective
  apply (IsProjective.iff_projective (R := R) (I →₀ X)).mp
  exact Module.Projective.of_equiv (finsuppLequivDFinsupp R).symm

lemma copiesBound (I : Type) {n : ℕ} (h : LTd X (n+1)) : LTd (copies I X) (n+1) := by
  induction n generalizing X with
  | zero => exact projBound (copiesProj I (projective_iff_hasProjectiveDimensionLT_one.mpr h))
  | succ n ih =>
    let C := X.projectiveShortComplex
    have hc : C.ShortExact := X.shortExact_projectiveShortComplex
    have hp : Projective C.X₂ := by unfold C; infer_instance
    have hs : Seq C.X₁ C.X₂ X := by
      refine ⟨C.f.hom, C.g.hom, hc.moduleCat_injective_f, hc.moduleCat_surjective_g, ?_⟩
      exact (ShortComplex.ShortExact.moduleCat_exact_iff_function_exact C).mp hc.exact
    have hk := (hs.rules (n+1)).2.2 (raiseBound (projBound hp) (by omega)) h
    exact ((hs.copiesSeq I).rules (n+1)).2.1 (ih hk)
      (raiseBound (projBound (copiesProj I hp)) (by omega))

lemma bounded.uniformCopies (h : bounded X) : ∃ n, ∀ I : Type, LTd (copies I X) n := by
  obtain ⟨n, hn⟩ := h
  exact ⟨n+1, fun I => copiesBound I (raiseBound hn (by omega))⟩

lemma boundRetract {n : ℕ} (h : LTd Y n) (i : X →ₗ[R] Y) (p : Y →ₗ[R] X)
    (e : ∀ x, p (i x) = x) : LTd X n := by
  let r : Retract X Y := ⟨ModuleCat.ofHom i, ModuleCat.ofHom p,
    ModuleCat.hom_ext (LinearMap.ext e)⟩
  exact r.hasProjectiveDimensionLT n

lemma subSeq (X : ModuleCat.{0} R) (N : Submodule R X) :
    Seq (ModuleCat.of R N) X (ModuleCat.of R (X ⧸ N)) := by
  refine ⟨N.subtype, N.mkQ, N.subtype_injective, N.mkQ_surjective, ?_⟩
  intro y
  rw [Submodule.mkQ_apply, Submodule.Quotient.mk_eq_zero]
  exact ⟨fun h => ⟨⟨y, h⟩, rfl⟩, by rintro ⟨x, rfl⟩; exact x.2⟩

end Sums

section Filtration
variable {R : Type} [Ring R]

-- Controlled S means that a single bound works for all modules killed by S.
def Controlled (S : Set R) : Prop :=
  ∃ n, ∀ X : ModuleCat.{0} R, (∀ a ∈ S, ∀ x : X, a • x = 0) → LTd X n

-- Filter X by the elements killed by S. The quotient is killed by T.
lemma Controlled.mul {S T U : Set R} (hs : Controlled S) (ht : Controlled T)
    (hr : ∀ a ∈ S, ∀ b, a * b ∈ S) (hu : ∀ a ∈ S, ∀ b ∈ T, a * b ∈ U) :
    Controlled U := by
  obtain ⟨n, hn⟩ := hs
  obtain ⟨m, hm⟩ := ht
  refine ⟨n+m, fun X hx => ?_⟩
  let N : Submodule R X := {
    carrier := {x | ∀ a ∈ S, a • x = 0}
    zero_mem' := fun a _ => smul_zero a
    add_mem' := fun {x y} h k a ha => by rw [smul_add, h a ha, k a ha, add_zero]
    smul_mem' := fun b x h a ha => by rw [← mul_smul]; exact h _ (hr a ha b) }
  apply ((subSeq X N).rules (n+m)).1
  · apply raiseBound (hn _ ?_) (by omega)
    exact fun a ha x => Subtype.ext (x.2 a ha)
  · apply raiseBound (hm _ ?_) (by omega)
    intro b hb x
    obtain ⟨y, rfl⟩ := N.mkQ_surjective x
    rw [← map_smul, Submodule.mkQ_apply, Submodule.Quotient.mk_eq_zero]
    intro a ha
    rw [← mul_smul]
    exact hx _ (hu a ha b hb) y

abbrev point (c : R →+* ℚ) : ModuleCat.{0} R :=
  letI := Module.compHom ℚ c
  ModuleCat.of R ℚ

-- A module killed by the kernel of a character is a vector space, hence
-- a retract of a direct sum of copies of the corresponding one-dimensional module.
lemma point_control [Algebra ℚ R] (c : R →+* ℚ) (hc : bounded (point c)) :
    Controlled {a | c a = 0} := by
  obtain ⟨n, hn⟩ := hc.uniformCopies
  refine ⟨n, fun X hx => ?_⟩
  let := Module.compHom X (algebraMap ℚ R)
  let := Module.compHom ℚ c
  have he (a : R) (x : X) : a • x = c a • x := by
    have e : c (algebraMap ℚ R (c a)) = c a := by
      change (c.comp (algebraMap ℚ R)) (c a) = c a
      simp
    have h := hx (a - algebraMap ℚ R (c a)) (by change c _ = 0; rw [map_sub, e, sub_self]) x
    rw [sub_smul, sub_eq_zero] at h
    exact h
  have hp : Module.Projective ℚ X := inferInstance
  obtain ⟨s, hs⟩ := hp.out
  let p := Finsupp.linearCombination ℚ (id : X → X)
  refine boundRetract (hn X)
    { toFun := s, map_add' := s.map_add, map_smul' := ?_ }
    { toFun := p, map_add' := p.map_add, map_smul' := ?_ } hs
  · intro a x
    rw [he, map_smul]
    rfl
  · intro a x
    change p (c a • (x : X →₀ ℚ)) = a • p x
    rw [map_smul, he]

lemma control_all [Algebra ℚ R] {ι : Type} [Fintype ι]
    (c : ι → R →+* ℚ) (h : ∀ i, bounded (point (c i)))
    (hz : ∀ a b d e : R, (∀ i, c i a = 0) → (∀ i, c i b = 0) →
      (∀ i, c i d = 0) → (∀ i, c i e = 0) → a * b * (d * e) = 0) :
    ∃ n, ∀ X : ModuleCat.{0} R, LTd X n := by
  classical
  have hall (s : Finset ι) : Controlled {a | ∀ i ∈ s, c i a = 0} := by
    induction s using Finset.induction_on with
    | empty =>
      refine ⟨1, fun X hx => projBound ?_⟩
      have : Subsingleton X := ⟨fun x y => by
        have hz' (x : X) : x = 0 := by simpa using hx 1 (by simp) x
        rw [hz' x, hz' y]⟩
      exact (IsProjective.iff_projective (R := R) X).mp (by
        exact ⟨0, fun x => Subsingleton.elim _ _⟩)
    | @insert i s _ ih =>
      apply (point_control (c i) (h i)).mul ih
      · intro a ha b
        change c i a = 0 at ha
        change c i (a*b) = 0
        rw [map_mul, ha, zero_mul]
      · intro a ha b hb j hj
        rw [map_mul]
        rcases Finset.mem_insert.mp hj with rfl | hj
        · rw [show c j a = 0 from ha, zero_mul]
        · rw [hb j hj, mul_zero]
  let S := {a : R | ∀ i, c i a = 0}
  have hs : Controlled S := by simpa [S] using hall Finset.univ
  have hr (a : R) (ha : a ∈ S) (b : R) : a*b ∈ S :=
    fun i => by rw [map_mul, ha i, zero_mul]
  let T := {x : R | ∃ a ∈ S, ∃ b ∈ S, x = a * b}
  have ht : Controlled T := hs.mul hs hr (fun a ha b hb => ⟨a, ha, b, hb, rfl⟩)
  have ht' : Controlled ({0} : Set R) := by
    apply ht.mul ht
    · rintro _ ⟨a, ha, b, hb, rfl⟩ z
      exact ⟨a, ha, b*z, hr b hb z, mul_assoc _ _ _⟩
    · rintro _ ⟨a, ha, b, hb, rfl⟩ _ ⟨d, hd, e, he, rfl⟩
      exact hz a b d e ha hb hd he
  obtain ⟨n, hn⟩ := ht'
  exact ⟨n, fun X => hn X (by simp)⟩

end Filtration

-- At each vertex we put the four-dimensional Kronecker algebra.
-- Edges 0 through 7 carry its regular bimodule. The return edge carries
-- fifteen two-by-two blocks, each with a different pair of parameters.
abbrev I := Fin 9
abbrev J := Fin 8
abbrev T := Fin 15
abbrev V := ℚ × ℚ
abbrev B := ℚ × ℚ × ℚ × ℚ
abbrev W := ℚ × ℚ × ℚ
abbrev L := V × V

def bm (x y : B) : B :=
  (x.1 * y.1, x.2.1 * y.2.1,
   x.2.2.1 * y.1 + x.2.1 * y.2.2.1, x.2.2.2 * y.1 + x.2.1 * y.2.2.2)

def va (c : ℚ) (x : B) (v : V) : V :=
  (x.1 * v.1, (x.2.2.1 + c * x.2.2.2) * v.1 + x.2.1 * v.2)

def lp (t : T) (x : B) (l : L) : L :=
  (va (t.val+1) x l.1, va (t.val+1) x l.2)

def rp (t : T) (l : L) (y : B) : L :=
  (y.1 • l.1 + (y.2.2.1 + (t.val : ℚ) * y.2.2.2) • l.2, y.2.1 • l.2)

abbrev Raw := (I → B) × (J → B) × (T → L)
def A := Raw

instance : AddCommGroup A := inferInstanceAs (AddCommGroup Raw)

def pack (d : I → B) (u : J → B) (v : T → L) : A := (d, u, v)
def D (x : A) : I → B := (show Raw from x).1
def E (x : A) : J → B := (show Raw from x).2.1
def F (x : A) : T → L := (show Raw from x).2.2

lemma pack_ext {x y : A} (d : ∀ i, D x i = D y i)
    (e : ∀ j, E x j = E y j) (f : ∀ t, F x t = F y t) : x = y :=
  Prod.ext (funext d) (Prod.ext (funext e) (funext f))

instance : One A := ⟨pack (fun _ => (1, 1, 0, 0)) 0 0⟩

instance : Mul A := ⟨fun x y => pack (fun i => bm (D x i) (D y i))
  (fun j => bm (D x j.succ) (E y j) + bm (E x j) (D y j.castSucc))
  (fun t => lp t (D x 0) (F y t) + rp t (F x t) (D y (Fin.last 8)))⟩

lemma D_mul (x y : A) (i : I) : D (x * y) i = bm (D x i) (D y i) := rfl
lemma E_mul (x y : A) (j : J) : E (x * y) j =
    bm (D x j.succ) (E y j) + bm (E x j) (D y j.castSucc) := rfl
lemma F_mul (x y : A) (t : T) : F (x * y) t =
    lp t (D x 0) (F y t) + rp t (F x t) (D y (Fin.last 8)) := rfl

lemma D_add (x y : A) (i : I) : D (x + y) i = D x i + D y i := rfl
lemma E_add (x y : A) (i : J) : E (x + y) i = E x i + E y i := rfl
lemma F_add (x y : A) (i : T) : F (x + y) i = F x i + F y i := rfl

lemma D_zero (i : I) : D 0 i = 0 := rfl
lemma E_zero (i : J) : E 0 i = 0 := rfl
lemma F_zero (i : T) : F 0 i = 0 := rfl
lemma D_one (i : I) : D 1 i = (1, 1, 0, 0) := rfl
lemma E_one (i : J) : E 1 i = 0 := rfl
lemma F_one (i : T) : F 1 i = 0 := rfl

lemma D_pack (d u v) (i : I) : D (pack d u v) i = d i := rfl
lemma E_pack (d u v) (j : J) : E (pack d u v) j = u j := rfl
lemma F_pack (d u v) (t : T) : F (pack d u v) t = v t := rfl

instance : Ring A where
  one_mul x := by
    apply pack_ext <;> intro i <;> simp [D_mul, E_mul, F_mul, D_one, E_one, F_one, bm, lp, rp, va]
  mul_one x := by
    apply pack_ext <;> intro i <;> simp [D_mul, E_mul, F_mul, D_one, E_one, F_one, bm, lp, rp, va]
  zero_mul x := by
    apply pack_ext <;> intro i <;> simp [D_mul, E_mul, F_mul, D_zero, E_zero, F_zero, bm, lp, rp, va]
  mul_zero x := by
    apply pack_ext <;> intro i <;> simp [D_mul, E_mul, F_mul, D_zero, E_zero, F_zero, bm, lp, rp, va]
  left_distrib x y z := by
    apply pack_ext <;> intro i <;> simp [D_mul, E_mul, F_mul, D_add, E_add, F_add, bm, lp, rp, va, Prod.ext_iff] <;>
      (repeat' constructor) <;> ring
  right_distrib x y z := by
    apply pack_ext <;> intro i <;> simp [D_mul, E_mul, F_mul, D_add, E_add, F_add, bm, lp, rp, va, Prod.ext_iff] <;>
      (repeat' constructor) <;> ring
  mul_assoc x y z := by
    apply pack_ext <;> intro i <;> simp [D_mul, E_mul, F_mul, bm, lp, rp, va, Prod.ext_iff] <;>
      (repeat' constructor) <;> ring

instance : Module ℚ A := inferInstanceAs (Module ℚ Raw)

lemma D_smul (c : ℚ) (x : A) (i : I) : D (c • x) i = c • D x i := rfl
lemma E_smul (c : ℚ) (x : A) (i : J) : E (c • x) i = c • E x i := rfl
lemma F_smul (c : ℚ) (x : A) (i : T) : F (c • x) i = c • F x i := rfl

instance : Algebra ℚ A := Algebra.ofModule
  (by
    intro c x y
    apply pack_ext <;> intro i <;> simp [D_mul, E_mul, F_mul, D_smul, E_smul, F_smul, bm, lp, rp, va, Prod.ext_iff] <;>
      (repeat' constructor) <;> ring)
  (by
    intro c x y
    apply pack_ext <;> intro i <;> simp [D_mul, E_mul, F_mul, D_smul, E_smul, F_smul, bm, lp, rp, va, Prod.ext_iff] <;>
      (repeat' constructor) <;> ring)

instance : FiniteDimensional ℚ A := inferInstanceAs (FiniteDimensional ℚ Raw)

lemma dimA : Module.finrank ℚ A = 128 := by
  change Module.finrank ℚ Raw = _
  norm_num [Raw, I, J, T, L, V, B, Module.finrank_prod, Module.finrank_pi_fintype]

structure Rep (X : Type) [AddCommGroup X] where
  act : A → X → X
  unit : ∀ x, act 1 x = x
  zero : ∀ x, act 0 x = 0
  vanish : ∀ r, act r 0 = 0
  plus : ∀ r s x, act (r+s) x = act r x + act s x
  add : ∀ r x y, act r (x+y) = act r x + act r y
  mul : ∀ r s x, act (r*s) x = act r (act s x)

section Models
variable {X Y Z : Type} [AddCommGroup X] [AddCommGroup Y] [AddCommGroup Z]

def Rep.obj (p : Rep X) : ModuleCat.{0} A :=
  letI : Module A X := {
    smul := p.act
    one_smul := p.unit
    zero_smul := p.zero
    smul_zero := p.vanish
    add_smul := p.plus
    smul_add := p.add
    mul_smul := p.mul }
  ModuleCat.of A X

def lin (p : Rep X) (q : Rep Y) (f : X → Y)
    (ha : ∀ x y, f (x+y) = f x + f y)
    (hm : ∀ a x, f (p.act a x) = q.act a (f x)) : p.obj →ₗ[A] q.obj where
  toFun := f
  map_add' := ha
  map_smul' := hm

lemma row (p : Rep X) (q : Rep Y) (r : Rep Z) (f : X → Y) (g : Y → Z)
    (fa : ∀ x y, f (x+y) = f x + f y)
    (fm : ∀ a x, f (p.act a x) = q.act a (f x))
    (ga : ∀ x y, g (x+y) = g x + g y)
    (gm : ∀ a x, g (q.act a x) = r.act a (g x))
    (hi : Function.Injective f) (hs : Function.Surjective g)
    (he : ∀ y, g y = 0 ↔ ∃ x, f x = y) :
    Seq p.obj q.obj r.obj :=
  ⟨lin p q f fa fm, lin q r g ga gm, hi, hs, he⟩

def regular : Rep A :=
  ⟨(· * ·), one_mul, zero_mul, mul_zero, add_mul, mul_add, mul_assoc⟩

lemma isProj (q : Rep X) (p : A → X) (i : X → A)
    (pa : ∀ x y, p (x+y) = p x + p y)
    (pm : ∀ a x, p (a*x) = q.act a (p x))
    (ia : ∀ x y, i (x+y) = i x + i y)
    (im : ∀ a x, i (q.act a x) = a * i x)
    (h : ∀ x, p (i x) = x) : Projective q.obj := by
  have hp : Projective regular.obj := show Projective (ModuleCat.of A A) by infer_instance
  exact projective_iff_hasProjectiveDimensionLT_one.mpr
    (boundRetract (projBound hp) (lin q regular i ia im) (lin regular q p pa pm) h)

end Models

def up (i : I) : A →+* ℚ where
  toFun x := (D x i).1
  map_zero' := rfl
  map_one' := rfl
  map_add' _ _ := rfl
  map_mul' _ _ := rfl

def down (i : I) : A →+* ℚ where
  toFun x := (D x i).2.1
  map_zero' := rfl
  map_one' := rfl
  map_add' _ _ := rfl
  map_mul' _ _ := rfl

def oneDim (c : A →+* ℚ) : Rep ℚ :=
  ⟨fun a x => c a * x, by simp, by simp, by simp, by simp [add_mul],
    by simp [mul_add], by simp [mul_assoc]⟩

abbrev U (i : I) := oneDim (up i)
abbrev S (i : I) := oneDim (down i)

lemma all_modules (h : ∀ i : I, bounded (U i).obj ∧ bounded (S i).obj) :
    ∃ n, ∀ X : ModuleCat.{0} A, LTd X n := by
  let c : I × Bool → A →+* ℚ := fun (i, b) => if b then up i else down i
  have hz (x y : A) (hx : ∀ i, c i x = 0) (hy : ∀ i, c i y = 0) (i : I) :
      D (x*y) i = 0 := by
    have hx₁ : (D x i).1 = 0 := hx (i, true)
    have hx₂ : (D x i).2.1 = 0 := hx (i, false)
    have hy₁ : (D y i).1 = 0 := hy (i, true)
    simp [D_mul, bm, hx₁, hx₂, hy₁]
  refine control_all c ?_ ?_
  · rintro ⟨i, _ | _⟩
    · exact (h i).2
    · exact (h i).1
  · intro a b d e ha hb hd he
    apply pack_ext
    · intro i
      rw [D_mul, hz a b ha hb, hz d e hd he, D_zero]
      simp [bm]
    · intro j
      rw [E_mul, hz a b ha hb, hz d e hd he, E_zero]
      simp [bm]
    · intro t
      rw [F_mul, hz a b ha hb, hz d e hd he, F_zero]
      simp [lp, rp, va]

def M (i : I) (c : ℚ) : Rep V :=
  ⟨fun a => va c (D a i),
    (by intros x; simp [D_one, va]),
    (by intros x; simp [D_zero, va, Prod.ext_iff]),
    (by intros r; simp [va, Prod.ext_iff]),
    (by intros r s x; simp [D_add, va, Prod.ext_iff]; (repeat' constructor) <;> ring),
    (by intros r x y; simp [va, Prod.ext_iff]; (repeat' constructor) <;> ring),
    (by intros r s x; simp [D_mul, va, bm, Prod.ext_iff]; (repeat' constructor) <;> ring)⟩

lemma M_seq (i : I) (c : ℚ) : Seq (S i).obj (M i c).obj (U i).obj := by
  refine row (S i) (M i c) (U i) (fun x => (0, x)) Prod.fst
    (by intros; simp) ?_ (by intros; rfl) (by intros; rfl)
    (fun _ _ e => congrArg Prod.snd e) (fun x => ⟨(x, 0), rfl⟩) ?_
  · intro a x
    change (0, (D a i).2.1 * x) = va c (D a i) (0, x)
    simp [va]
  · rintro ⟨x, y⟩
    simp [eq_comm]

-- Projectives along an ordinary edge, and the module induced from a column.
def wa (x : B) (w : W) : W :=
  (x.1 * w.1, x.2.2.1 * w.1 + x.2.1 * w.2.1, x.2.2.2 * w.1 + x.2.1 * w.2.2)

def sa (x : B) (z : ℚ) : ℚ := x.2.1 * z

def P (j : J) : Rep (W × W) :=
  ⟨fun a x => (wa (D a j.castSucc) x.1, wa (D a j.succ) x.2 + wa (E a j) x.1),
    (by intros x; simp [D_one, E_one, wa, Prod.ext_iff]),
    (by intros x; simp [D_zero, E_zero, wa, Prod.ext_iff]),
    (by intros r; simp [wa, Prod.ext_iff]),
    (by intros r s x; simp [D_add, E_add, wa, Prod.ext_iff]; (repeat' constructor) <;> ring),
    (by intros r x y; simp [wa, Prod.ext_iff]; (repeat' constructor) <;> ring),
    (by intros r s x; simp [D_mul, E_mul, wa, bm, Prod.ext_iff]; (repeat' constructor) <;> ring)⟩

def Q (j : J) : Rep (ℚ × ℚ) :=
  ⟨fun a x => (sa (D a j.castSucc) x.1, sa (D a j.succ) x.2 + sa (E a j) x.1),
    (by intros x; simp [D_one, E_one, sa]),
    (by intros x; simp [D_zero, E_zero, sa, Prod.ext_iff]),
    (by intros r; simp [sa, Prod.ext_iff]),
    (by intros r s x; simp [D_add, E_add, sa, Prod.ext_iff]; (repeat' constructor) <;> ring),
    (by intros r x y; simp [sa, Prod.ext_iff]; (repeat' constructor) <;> ring),
    (by intros r s x; simp [D_mul, E_mul, sa, bm, Prod.ext_iff]; (repeat' constructor) <;> ring)⟩

def N (j : J) (c : ℚ) : Rep (V × V) :=
  ⟨fun a x => (va c (D a j.castSucc) x.1, va c (D a j.succ) x.2 + va c (E a j) x.1),
    (by intros x; simp [D_one, E_one, va, Prod.ext_iff]),
    (by intros x; simp [D_zero, E_zero, va, Prod.ext_iff]),
    (by intros r; simp [va, Prod.ext_iff]),
    (by intros r s x; simp [D_add, E_add, va, Prod.ext_iff]; (repeat' constructor) <;> ring),
    (by intros r x y; simp [va, Prod.ext_iff]; (repeat' constructor) <;> ring),
    (by intros r s x; simp [D_mul, E_mul, va, bm, Prod.ext_iff]; (repeat' constructor) <;> ring)⟩

def pc (b : B) : W := (b.1, b.2.2)
def wc (w : W) : B := (w.1, 0, w.2)
def sc (z : ℚ) : B := (0, z, 0, 0)

def ins (j : J) (u v : B) : A :=
  pack (fun i => if i = j.castSucc then u else 0)
    (fun k => if k = j then v else 0) 0

lemma ins_add (j : J) (u v u' v' : B) :
    ins j (u+u') (v+v') = ins j u v + ins j u' v' := by
  apply pack_ext
  · intro i
    simp [ins, D_pack, D_add]
    split <;> simp
  · intro i
    simp [ins, E_pack, E_add]
    split <;> simp
  · intro i
    simp [ins, F_pack, F_add]

lemma mul_ins (j : J) (a : A) (u v : B) :
    a * ins j u v = ins j (bm (D a j.castSucc) u)
      (bm (D a j.succ) v + bm (E a j) u) := by
  apply pack_ext
  · intro i
    by_cases h : i = j.castSucc
    · subst i; simp [D_mul, ins, D_pack]
    · simp [D_mul, ins, D_pack, h, bm]
  · intro i
    by_cases h : i = j
    · subst i; simp [E_mul, ins, D_pack, E_pack]
    · simp [E_mul, ins, D_pack, E_pack, h, bm]
  · intro t
    have h : Fin.last 8 ≠ j.castSucc := (Fin.castSucc_ne_last j).symm
    simp only [F_mul, ins, D_pack, F_pack, if_neg h]
    simp [lp, rp, va]

lemma P_proj (j : J) : Projective (P j).obj := by
  refine isProj (P j) (fun a => (pc (D a j.castSucc), pc (E a j)))
    (fun x => ins j (wc x.1) (wc x.2)) (by intros; rfl) (by intros; rfl) ?_ ?_ ?_
  · intro x y
    simpa [wc] using ins_add j (wc x.1) (wc x.2) (wc y.1) (wc y.2)
  · intro a x
    rw [mul_ins]
    simp [P, bm, wa, wc]
  · intro x
    simp [ins, pc, wc, D_pack, E_pack]

lemma Q_proj (j : J) : Projective (Q j).obj := by
  refine isProj (Q j) (fun a => ((D a j.castSucc).2.1, (E a j).2.1))
    (fun x => ins j (sc x.1) (sc x.2)) (by intros; rfl) (by intros; rfl) ?_ ?_ ?_
  · intro x y
    simpa [sc] using ins_add j (sc x.1) (sc x.2) (sc y.1) (sc y.2)
  · intro a x
    rw [mul_ins]
    simp [Q, bm, sa, sc]
  · intro x
    simp [ins, sc, D_pack, E_pack]

def vec (c z : ℚ) : W := (0, -(c*z), z)
def ev (c : ℚ) (w : W) : V := (w.1, w.2.1+c*w.2.2)
def liftV (v : V) : W := (v.1, v.2, 0)

lemma ev_lift (c : ℚ) (v : V) : ev c (liftV v) = v := by simp [ev, liftV]

lemma ev_zero (c : ℚ) (w : W) : ev c w = 0 ↔ vec c w.2.2 = w := by
  simp [ev, vec, Prod.ext_iff, add_eq_zero_iff_eq_neg, eq_comm]

-- The presentation by Q and P shows that N has projective dimension at
-- most one. The second sequence then shifts a lower bound from j+1 to j.
lemma N_presentation (j : J) (c : ℚ) : Seq (Q j).obj (P j).obj (N j c).obj := by
  refine row (Q j) (P j) (N j c) (fun x => (vec c x.1, vec c x.2))
    (fun w => (ev c w.1, ev c w.2)) ?_ ?_ ?_ ?_ ?_ ?_ ?_
  · intros; simp [vec, mul_add, add_comm]
  · intros; simp [P, Q, wa, sa, vec, Prod.ext_iff]; (repeat' constructor) <;> ring
  · intros; simp [ev, mul_add, Prod.ext_iff]; (repeat' constructor) <;> ring
  · intros; simp [P, N, wa, va, ev, Prod.ext_iff]; (repeat' constructor) <;> ring
  · intro x y h
    exact Prod.ext (congrArg (fun w : W × W => w.1.2.2) h)
      (congrArg (fun w : W × W => w.2.2.2) h)
  · intro x
    exact ⟨(liftV x.1, liftV x.2), Prod.ext (ev_lift _ _) (ev_lift _ _)⟩
  · intro x
    constructor
    · intro h
      exact ⟨(x.1.2.2, x.2.2.2), Prod.ext
        ((ev_zero _ _).mp (congrArg Prod.fst h)) ((ev_zero _ _).mp (congrArg Prod.snd h))⟩
    · rintro ⟨y, rfl⟩
      simp [ev, vec]

lemma N_seq (j : J) (c : ℚ) : Seq (M j.succ c).obj (N j c).obj (M j.castSucc c).obj := by
  refine row (M j.succ c) (N j c) (M j.castSucc c)
    (fun v => (0, v)) Prod.fst (by intros; simp) ?_ (by intros; rfl) (by intros; rfl)
    (fun _ _ e => congrArg Prod.snd e) (fun x => ⟨(x, 0), rfl⟩) ?_
  · intros; simp [M, N, va]; rfl
  · rintro ⟨x, y⟩; simp [eq_comm]

lemma Q_seq (j : J) : Seq (S j.succ).obj (Q j).obj (S j.castSucc).obj := by
  refine row (S j.succ) (Q j) (S j.castSucc)
    (fun v => (0, v)) Prod.fst (by intros; simp) ?_ (by intros; rfl) (by intros; rfl)
    (fun _ _ e => congrArg Prod.snd e) (fun x => ⟨(x, 0), rfl⟩) ?_
  · intro a x
    change (0, (D a j.succ).2.1 * x) = (Q j).act a (0, x)
    simp [Q, sa]
  · rintro ⟨x, y⟩; simp [eq_comm]

lemma N_low (j : J) (c : ℚ) : LTd (N j c).obj 2 :=
  ((N_presentation j c).rules 1).2.1 (projBound (Q_proj j))
    (raiseBound (projBound (P_proj j)) (by decide))

lemma back (c : ℚ) (h : bounded (M (Fin.last 8) c).obj) (i : I) :
    bounded (M i c).obj := by
  induction i using Fin.reverseInduction with
  | last => exact h
  | cast j ih => exact (N_seq j c).last ih ⟨_, N_low j c⟩

lemma back_lower (c : ℚ) (n : ℕ) (hn : 2 ≤ n)
    (h : ¬ LTd (M (Fin.last 8) c).obj n) :
    ¬ LTd (M 0 c).obj (n + 8) := by
  have h' (i : I) : ¬ LTd (M i c).obj (n + (8 - i.val)) := by
    induction i using Fin.reverseInduction with
    | last => exact h
    | cast j ih =>
      have eq : n + (8 - j.castSucc.val) = n + (8 - j.succ.val) + 1 := by
        simp only [Fin.val_castSucc, Fin.val_succ]
        omega
      rw [eq]
      exact (N_seq j c).lift (N_low j c) (by omega) ih
  exact h' 0

-- On the return edge a scalar difference controls each component.
abbrev lastV : I := Fin.last 8

def actT (a : A) (t : T) := va (t.val+1) (D a 0)

def push (a : A) (w : W) (t : T) : V :=
  w.1 • (F a t).1 + (w.2.1 + (t.val : ℚ)*w.2.2) • (F a t).2

def R0 : Rep (W × (T → V)) :=
  ⟨fun a x => (wa (D a lastV) x.1,
    fun t => actT a t (x.2 t) + push a x.1 t),
    (by
      intro x
      apply Prod.ext <;> [skip; funext t] <;>
        simp [D_one, F_one, wa, actT, va, push, lastV]),
    (by
      intro x
      apply Prod.ext <;> [skip; funext t] <;>
        simp [D_zero, F_zero, wa, actT, va, push, lastV, Prod.ext_iff]),
    (by
      intro r
      apply Prod.ext <;> [skip; funext t] <;>
        simp [wa, actT, va, push, lastV, Prod.ext_iff]),
    (by
      intro r s x
      apply Prod.ext <;> [skip; funext t] <;>
        simp [D_add, F_add, wa, actT, va, push, lastV, Prod.ext_iff] <;>
        (repeat' constructor) <;> ring),
    (by
      intro r x y
      apply Prod.ext <;> [skip; funext t] <;>
        simp [wa, actT, va, push, lastV, Prod.ext_iff] <;>
        (repeat' constructor) <;> ring),
    (by
      intro r s x
      apply Prod.ext <;> [skip; funext t] <;>
        simp [D_mul, F_mul, wa, actT, va, push, lastV, bm, lp, rp, Prod.ext_iff] <;>
        (repeat' constructor) <;> ring)⟩

def H (d : T → ℚ) : Rep (ℚ × (T → V)) :=
  ⟨fun a x => (sa (D a lastV) x.1,
    fun t => actT a t (x.2 t) + (d t * x.1) • (F a t).2),
    (by
      intro x
      apply Prod.ext <;> [skip; funext t] <;>
        simp [D_one, F_one, sa, actT, va, lastV]),
    (by
      intro x
      apply Prod.ext <;> [skip; funext t] <;>
        simp [D_zero, F_zero, sa, actT, va, lastV, Prod.ext_iff]),
    (by
      intro r
      apply Prod.ext <;> [skip; funext t] <;>
        simp [sa, actT, va, lastV, Prod.ext_iff]),
    (by
      intro r s x
      apply Prod.ext <;> [skip; funext t] <;>
        simp [D_add, F_add, sa, actT, va, lastV, Prod.ext_iff] <;>
        (repeat' constructor) <;> ring),
    (by
      intro r x y
      apply Prod.ext <;> [skip; funext t] <;>
        simp [sa, actT, va, lastV, Prod.ext_iff] <;>
        (repeat' constructor) <;> ring),
    (by
      intro r s x
      apply Prod.ext <;> [skip; funext t] <;>
        simp [D_mul, F_mul, sa, actT, va, lastV, bm, lp, rp, Prod.ext_iff] <;>
        (repeat' constructor) <;> ring)⟩

abbrev R1 := H (fun _ => 1)
def diff (c : ℚ) (t : T) : ℚ := (t.val : ℚ) - c
abbrev K (c : ℚ) := H (diff c)

def put (u : B) (v : T → L) : A :=
  pack (fun i => if i = lastV then u else 0) 0 v

lemma put_add (u u' : B) (v v' : T → L) :
    put (u+u') (v+v') = put u v + put u' v' := by
  apply pack_ext
  · intro i
    simp [put, D_pack, D_add]
    split <;> simp
  · intro i
    simp [put, E_pack, E_add]
  · intro i
    rfl

lemma mul_put (a : A) (u : B) (v : T → L) :
    a * put u v = put (bm (D a lastV) u)
      (fun t => lp t (D a 0) (v t) + rp t (F a t) u) := by
  apply pack_ext
  · intro i
    by_cases h : i = lastV
    · subst i; simp [D_mul, put, D_pack]
    · simp [D_mul, put, D_pack, h, bm]
  · intro j
    have h : j.castSucc ≠ lastV := Fin.castSucc_ne_last j
    simp only [E_mul, put, D_pack, E_pack, if_neg h]
    simp [bm]
  · intro t
    simp [F_mul, put, D_pack, F_pack, lastV]

lemma R0_proj : Projective R0.obj := by
  refine isProj R0 (fun a => (pc (D a lastV), fun t => (F a t).1))
    (fun x => put (wc x.1) (fun t => (x.2 t, 0))) (by intros; rfl) (by intros; rfl) ?_ ?_ ?_
  · intro x y
    rw [← put_add]
    congr 1
    · simp [wc]
    · funext t; simp
  · intro a x
    rw [mul_put]
    congr 1
    · simp [R0, bm, wa, wc]
    · funext t; simp [R0, actT, push, wc, lp, rp, va]; rfl
  · intro x
    simp [put, pc, wc, D_pack, F_pack]

lemma R1_proj : Projective R1.obj := by
  refine isProj R1 (fun a => ((D a lastV).2.1, fun t => (F a t).2))
    (fun x => put (sc x.1) (fun t => (0, x.2 t))) (by intros; rfl) ?_ ?_ ?_ ?_
  · intro a x
    apply Prod.ext
    · rfl
    · funext t
      simp [F_mul, R1, H, actT, lp, rp, lastV]
  · intro x y
    rw [← put_add]
    congr 1
    · simp [sc]
    · funext t; simp
  · intro a x
    rw [mul_put]
    congr 1
    · simp [R1, H, bm, sa, sc]
    · funext t; simp [R1, H, actT, sc, lp, rp, va]; rfl
  · intro x
    simp [put, sc, D_pack, F_pack]

lemma K_seq (c : ℚ) : Seq (K c).obj R0.obj (M lastV c).obj := by
  refine row (K c) R0 (M lastV c) (fun x => (vec c x.1, x.2))
    (fun w => ev c w.1) ?_ ?_ ?_ ?_ ?_ ?_ ?_
  · intros; simp [vec, mul_add, add_comm]
  · intro a x
    apply Prod.ext
    · simp [K, H, R0, wa, sa, vec, Prod.ext_iff]; ring
    · funext t
      simp [K, H, R0, diff, vec, push, Prod.ext_iff]; (repeat' constructor) <;> ring
  · intros; simp [ev, mul_add, Prod.ext_iff]; ring
  · intros; simp [R0, M, wa, va, ev, Prod.ext_iff]; ring
  · intro x y h
    exact Prod.ext (congrArg (fun w : W × (T → V) => w.1.2.2) h) (congrArg (fun w : W × (T → V) => w.2) h)
  · intro x
    exact ⟨(liftV x, 0), ev_lift _ _⟩
  · intro x
    constructor
    · intro h
      exact ⟨(x.1.2.2, x.2), Prod.ext ((ev_zero _ _).mp h) rfl⟩
    · rintro ⟨y, rfl⟩
      simp [ev, vec]

def scaleT (d : T → ℚ) (x : ℚ × (T → V)) : ℚ × (T → V) :=
  (x.1, fun t => d t • x.2 t)

lemma scaleT_add (d : T → ℚ) (x y : ℚ × (T → V)) :
    scaleT d (x+y) = scaleT d x + scaleT d y := by
  apply Prod.ext
  · rfl
  · funext t; simp [scaleT, smul_add]

lemma scaleT_act (d : T → ℚ) (a : A) (x : ℚ × (T → V)) :
    scaleT d (R1.act a x) = (H d).act a (scaleT d x) := by
  apply Prod.ext
  · rfl
  · funext t
    simp [scaleT, R1, H, actT, va, Prod.ext_iff]; (repeat' constructor) <;> ring

def scaleMap (d : T → ℚ) : R1.obj →ₗ[A] (H d).obj :=
  lin R1 (H d) (scaleT d) (scaleT_add d) (scaleT_act d)

section FourTerms
variable {X Y Z : ModuleCat.{0} A}

lemma split_four (f : X →ₗ[A] Y) (g : Y →ₗ[A] Z) (p : Z →ₗ[A] X)
    (hi : Function.Injective f) (hs : Function.Surjective p)
    (h₁ : ∀ y, g y = 0 ↔ ∃ x, f x = y)
    (h₂ : ∀ z, p z = 0 ↔ ∃ y, g y = z) :
    ∃ W : ModuleCat.{0} A, Seq X Y W ∧ Seq W Z X := by
  refine ⟨ModuleCat.of A (LinearMap.range g), ⟨f, g.rangeRestrict, hi, ?_, ?_⟩,
    ⟨(LinearMap.range g).subtype, p, Submodule.subtype_injective _, hs, ?_⟩⟩
  · rintro ⟨z, y, rfl⟩
    exact ⟨y, rfl⟩
  · intro y
    rw [← h₁]
    exact ⟨fun h => congrArg Subtype.val h, fun h => Subtype.ext h⟩
  · intro z
    rw [h₂]
    exact ⟨fun h => ⟨⟨z, h⟩, rfl⟩, by rintro ⟨x, rfl⟩; exact x.2⟩

-- In an exact sequence 0 → X → Y → Z → X → 0 with Y projective,
-- a small bound on Z would force an unbounded sequence of lower bounds on X.
lemma lower_four {W : ModuleCat.{0} A} (f : Seq X Y W) (g : Seq W Z X)
    (hp : Projective Y) (hf : bounded X) {n : ℕ} (hn : 1 ≤ n)
    (h : ¬ LTd X n) : ¬ LTd Z (n+1) := by
  intro hz
  have step (m : ℕ) : ¬ LTd X (n + m) := by
    induction m with
    | zero => exact h
    | succ m ih =>
      intro he
      exact f.shift hp (by omega : 1 ≤ n+m) ih
        ((g.rules (n+m+1)).2.2 (raiseBound hz (by omega)) (raiseBound he (by omega)))
  obtain ⟨b, hb⟩ := hf
  exact step b (raiseBound hb (by omega))

end FourTerms

-- The diagonal comparison between the two columns has one missing index.
def injectT (i : T) (v : V) : ℚ × (T → V) := (0, fun t => if t = i then v else 0)

abbrev nextM (i : T) := M 0 ((i.val : ℚ) + 1)

lemma disjoint (i t : T) (h : t ≠ i) : diff i.val t ≠ 0 := by
  intro he
  apply h
  apply Fin.ext
  exact_mod_cast sub_eq_zero.mp he

lemma scale_kernel (i : T) (y : ℚ × (T → V)) :
    scaleT (diff i.val) y = 0 ↔ ∃ x, injectT i x = y := by
  constructor
  · intro h
    refine ⟨y.2 i, Prod.ext (congrArg Prod.fst h).symm ?_⟩
    funext t
    by_cases ht : t = i
    · subst t; simp [injectT]
    · have hz : diff i.val t • y.2 t = (0 : V) :=
        congrArg (fun x : ℚ × (T → V) => x.2 t) h
      have h0 := (smul_eq_zero.mp hz).resolve_left (disjoint i t ht)
      simp [injectT, ht, h0]
  · rintro ⟨v, rfl⟩
    apply Prod.ext
    · rfl
    · funext t
      by_cases ht : t = i
      · subst t; simp [scaleT, diff, injectT]
      · simp [scaleT, injectT, ht]

lemma scale_image (i : T) (z : ℚ × (T → V)) :
    z.2 i = 0 ↔ ∃ y, scaleT (diff i.val) y = z := by
  constructor
  · intro h
    refine ⟨(z.1, fun t => (diff i.val t)⁻¹ • z.2 t), Prod.ext rfl ?_⟩
    funext t
    by_cases ht : t = i
    · subst t; simp [scaleT, h]
    · exact smul_inv_smul₀ (disjoint i t ht) _
  · rintro ⟨v, rfl⟩
    simp [scaleT, diff]

-- The kernel and cokernel of R1 → K i are both M at vertex zero
-- with parameter i+1. Split the sequence at its image.
lemma compare_columns (i : T) :
    ∃ Y : ModuleCat.{0} A, Seq (nextM i).obj R1.obj Y ∧ Seq Y (K i.val).obj (nextM i).obj := by
  have hadd (x y : V) : injectT i (x+y) = injectT i x + injectT i y := by
    apply Prod.ext
    · simp [injectT]
    · funext t; by_cases h : t = i <;> simp [injectT, h]
  have hmul (a : A) (x : V) :
      injectT i ((nextM i).act a x) = R1.act a (injectT i x) := by
    apply Prod.ext
    · simp [R1, H, sa, injectT]
    · funext t
      by_cases h : t = i
      · subst t; simp [R1, H, injectT, actT, nextM, M]
      · simp [R1, H, injectT, actT, va, h]; rfl
  have hev (a : A) (x : ℚ × (T → V)) :
      ((K i.val).act a x).2 i = (nextM i).act a (x.2 i) := by
    simp [K, H, diff, nextM, M, actT]
  refine split_four (lin (nextM i) R1 (injectT i) hadd hmul) (scaleMap (diff i.val))
    (lin (K i.val) (nextM i) (fun z => z.2 i) (by intros; rfl) hev) ?_ ?_
    (scale_kernel i) (scale_image i)
  · change Function.Injective (injectT i)
    intro x y h
    simpa [injectT] using congrArg (fun w : ℚ × (T → V) => w.2 i) h
  · change Function.Surjective (fun z : ℚ × (T → V) => z.2 i)
    exact fun v => ⟨(0, fun _ => v), rfl⟩

lemma K_final : LTd (K 15).obj 1 := by
  have hd (t : T) : diff 15 t ≠ 0 := by
    unfold diff
    have h : (t.val : ℚ) < 15 := by exact_mod_cast t.isLt
    exact sub_ne_zero.mpr h.ne
  have h : Function.Bijective (scaleMap (diff 15)) := by
    change Function.Bijective (scaleT (diff 15))
    constructor
    · intro x y e
      have e₁ := congrArg (fun w : ℚ × (T → V) => w.1) e
      refine Prod.ext e₁ ?_
      funext t
      have et : diff 15 t • x.2 t = diff 15 t • y.2 t :=
        congrArg (fun w : ℚ × (T → V) => w.2 t) e
      simpa only [inv_smul_smul₀ (hd t)] using congrArg (fun z : V => (diff 15 t)⁻¹ • z) et
    · intro z
      exact ⟨(z.1, fun t => (diff 15 t)⁻¹ • z.2 t),
        Prod.ext rfl (funext fun t => smul_inv_smul₀ (hd t) _)⟩
  let e := LinearEquiv.ofBijective _ h
  exact boundRetract (projBound R1_proj) e.symm.toLinearMap e.toLinearMap e.apply_symm_apply

-- A vector at vertex zero cannot lift through the first ordinary edge
-- while remaining annihilated by its off-diagonal identity.
lemma no_lift {X Y : Type} [AddCommGroup X] [AddCommGroup Y]
    (p : Rep X) (q : Rep Y) (f : X → Y)
    (fa : ∀ x y, f (x+y) = f x + f y)
    (fm : ∀ a x, f (p.act a x) = q.act a (f x))
    (hs : Function.Surjective f) (a : A) (v : Y)
    (hz : q.act a v = 0) (hn : ∀ x, f x = v → p.act a x ≠ 0) :
    ¬ LTd q.obj 1 := by
  intro h
  have hp : Projective q.obj := projective_iff_hasProjectiveDimensionLT_one.mpr h
  have : Module.Projective A q.obj := q.obj.projective_of_module_projective
  obtain ⟨s, he⟩ := Module.projective_lifting_property
    (lin p q f fa fm) (LinearMap.id : q.obj →ₗ[A] q.obj) hs
  let w : q.obj := v
  have hw : a • w = 0 := hz
  apply hn (s w) (DFunLike.congr_fun he w)
  change a • s w = 0
  rw [← map_smul, hw, map_zero]

lemma M_start (c : ℚ) : ¬ LTd (M 0 c).obj 1 := by
  let a := pack 0 (fun _ => (1, 1, 0, 0)) 0
  refine no_lift (N 0 c) (M 0 c) Prod.fst (by intros; rfl) (by intros; rfl)
    (fun v => ⟨(v, 0), rfl⟩) a (1, 0) ?_ ?_
  · simp [M, va, a, D_pack]
  · rintro ⟨x, y⟩ hx
    change x = (1, 0) at hx
    subst x
    simp [N, va, a, D_pack, E_pack]

lemma stepK (i : T) (h : bounded (nextM i).obj) :
    bounded (M lastV i.val).obj := by
  obtain ⟨Y, h₁, h₂⟩ := compare_columns i
  have hy := h₁.last h (projFin R1_proj)
  exact (K_seq i.val).last (h₂.mid hy h) (projFin R0_proj)

lemma stepM (i : T) (h : bounded (nextM i).obj) (n : ℕ) (hn : 1 ≤ n)
    (hl : ¬ LTd (nextM i).obj n) :
    ¬ LTd (M 0 i.val).obj (n + 10) := by
  obtain ⟨Y, h₁, h₂⟩ := compare_columns i
  have hk := lower_four h₁ h₂ R1_proj h hn hl
  have hs := (K_seq i.val).shift R0_proj (by omega : 1 ≤ n+1) hk
  exact back_lower _ (n+2) (by omega) hs

lemma cascade (t : Fin 16) :
    (∀ i : I, bounded (M i t.val).obj) ∧
    ¬ LTd (M 0 t.val).obj (1 + (15 - t.val) * 10) := by
  induction t using Fin.reverseInduction with
  | last =>
    have he : ((Fin.last 15).val : ℚ) = 15 := by norm_num
    rw [he]
    exact ⟨back 15 ((K_seq 15).last ⟨1, K_final⟩ (projFin R0_proj)), M_start 15⟩
  | cast j ih =>
    rw [Fin.val_succ, Nat.cast_add, Nat.cast_one] at ih
    have hb : bounded (nextM j).obj := ih.1 0
    have ht := stepM j hb _ (by omega) ih.2
    refine ⟨back _ (stepK j hb), ?_⟩
    rw [Fin.val_castSucc, show 1 + (15 - j.val) * 10 = 1 + (15 - (j.val + 1)) * 10 + 10 by omega]
    exact ht

lemma long_lower : ∃ X : ModuleCat.{0} A, ¬ LTd X 151 :=
  ⟨_, (cascade 0).2⟩

-- Finite products with different actions on the individual factors.
lemma finite_product {ι : Type} [Fintype ι] (X : ι → ModuleCat.{0} A)
    (h : ∀ i, bounded (X i)) :
    bounded (ModuleCat.of A ((i : ι) → X i)) := by
  classical
  let cut (s : Finset ι) : Submodule A ((i : ι) → X i) := {
    carrier := {x | ∀ i ∉ s, x i = 0}
    zero_mem' := fun _ _ => rfl
    add_mem' := fun {x y} hx hy i hi => by rw [Pi.add_apply, hx i hi, hy i hi, add_zero]
    smul_mem' := fun a x hx i hi => by rw [Pi.smul_apply, hx i hi, smul_zero] }
  have claim (s : Finset ι) : bounded (ModuleCat.of A (cut s)) := by
    induction s using Finset.induction_on with
    | empty =>
      have hz (x : cut ∅) : x = 0 := Subtype.ext (funext fun i => x.2 i (by simp))
      apply projFin
      exact (IsProjective.iff_projective (R := A) (cut ∅)).mp
        ⟨0, fun x => by rw [hz x]; simp⟩
    | @insert i s hi ih =>
      have le : cut s ≤ cut (insert i s) :=
        fun _ hx j hj => hx j (fun h' => hj (Finset.mem_insert_of_mem h'))
      have hs : Seq (ModuleCat.of A (cut s)) (ModuleCat.of A (cut (insert i s))) (X i) := by
        let g : cut (insert i s) →ₗ[A] X i := {
          toFun := fun x => x.val i
          map_add' := fun _ _ => rfl
          map_smul' := fun _ _ => rfl }
        refine ⟨Submodule.inclusion le, g, Submodule.inclusion_injective le, ?_, ?_⟩
        · intro v
          have hv : (Pi.single i v : (j : ι) → X j) ∈ cut (insert i s) := by
            intro j hj
            exact Pi.single_eq_of_ne (fun he => hj (Finset.mem_insert.mpr (Or.inl he))) _
          refine ⟨⟨Pi.single i v, hv⟩, ?_⟩
          change (Pi.single i v : (j : ι) → X j) i = v
          simp
        · intro y
          constructor
          · intro hy
            have hm : y.val ∈ cut s := by
              intro j hj
              by_cases hj' : j = i
              · subst j; exact hy
              · exact y.2 j (by simp [hj, hj'])
            exact ⟨⟨y.val, hm⟩, rfl⟩
          · rintro ⟨x, rfl⟩
            exact x.2 i hi
      exact hs.mid ih (h i)
  obtain ⟨n, hn⟩ := claim Finset.univ
  let inc : ((i : ι) → X i) →ₗ[A] cut Finset.univ :=
    LinearMap.id.codRestrict _ (fun _ i hi => (hi (Finset.mem_univ i)).elim)
  exact ⟨n, boundRetract hn inc (cut Finset.univ).subtype (fun _ => rfl)⟩

def allT : Rep (T → V) :=
  ⟨fun a x t => (nextM t).act a (x t),
    fun _ => funext fun t => (nextM t).unit _,
    fun _ => funext fun t => (nextM t).zero _,
    fun _ => funext fun t => (nextM t).vanish _,
    fun _ _ _ => funext fun t => (nextM t).plus _ _ _,
    fun _ _ _ => funext fun t => (nextM t).add _ _ _,
    fun _ _ _ => funext fun t => (nextM t).mul _ _ _⟩

lemma S_end : Seq allT.obj R1.obj (S lastV).obj := by
  refine row allT R1 (S lastV) (fun v => (0, v)) Prod.fst
    (by intros; simp) ?_ (by intros; rfl) (by intros; rfl)
    (fun _ _ e => congrArg Prod.snd e) (fun x => ⟨(x, 0), rfl⟩) ?_
  · intro a x
    apply Prod.ext
    · simp [R1, H, sa]
    · funext t; simp [allT, nextM, M, R1, H, actT]
  · rintro ⟨x, y⟩; simp [eq_comm]

lemma S_fin (i : I) : bounded (S i).obj := by
  induction i using Fin.reverseInduction with
  | last =>
    apply S_end.last _ (projFin R1_proj)
    apply finite_product (fun t : T => (nextM t).obj)
    intro t
    have h := (cascade t.succ).1 0
    rw [Fin.val_succ, Nat.cast_add, Nat.cast_one] at h
    exact h
  | cast j ih => exact (Q_seq j).last ih (projFin (Q_proj j))

lemma finite_upper : ∃ n, ∀ X : ModuleCat.{0} A, LTd X n := by
  apply all_modules
  intro i
  exact ⟨(M_seq i ((0 : Fin 16).val : ℚ)).last (S_fin i) ((cascade 0).1 i), S_fin i⟩

end
end LongResolution

open LongResolution

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_297110.main) := by
  intro h
  obtain ⟨g, l, hg, hl, hlt⟩ :=
    obstruction ℚ A 151 (by rw [dimA]; decide) finite_upper long_lower
  exact (not_lt_of_ge (h ℚ A g l hg hl)) hlt
