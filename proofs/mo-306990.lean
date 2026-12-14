import OMAStatements.S_mo_306990
import Mathlib

open OMA.S_mo_306990
namespace OMA.P_mo_306990
variable {R : CommRingData}

theorem lin_ext {M N : RMod R} {f g : RLinMap R M N} (h : ∀ x, f.toFun x = g.toFun x) : f = g := by
  cases f; cases g; congr; exact funext h

theorem cancel_sum (M : RMod R) (x y : M.Carrier) (h : M.add x y = M.add x M.zero) : y = M.zero := by
  have h' := congrArg (M.add (M.neg x)) h
  simpa only [← M.add_assoc, M.add_left_neg, M.zero_add] using h'

theorem linzero {M N : RMod R} (f : RLinMap R M N) : f.toFun M.zero = N.zero := by
  apply cancel_sum N (f.toFun M.zero)
  rw [← f.map_add, M.zero_add, N.add_zero]

theorem lsum {M N : RMod R} (f : RLinMap R M N) (l : List M.Carrier) :
    f.toFun (modSum M l) = modSum N (l.map f.toFun) := by
  induction l with
  | nil => exact linzero f
  | cons x xs ih =>
    simp only [modSum, List.map_cons, f.map_add, ih]

theorem mulsum (A : CommRAlg R) (x : A.mod.Carrier) (l : List A.mod.Carrier) :
    A.mul x (modSum A.mod l) = modSum A.mod (l.map (A.mul x)) :=
  lsum ({toFun := A.mul x, map_add := A.left_distrib x, map_smul := fun r y => A.mul_smul_comm r x y} : RLinMap R A.mod A.mod) l

theorem sum_add (M : RMod R) {T : Type} (l : List T) (f g : T → M.Carrier) :
    modSum M (l.map fun p => M.add (f p) (g p)) = M.add (modSum M (l.map f)) (modSum M (l.map g)) := by
  induction l with
  | nil => exact (M.zero_add _).symm
  | cons p ps ih =>
    simp only [List.map_cons, modSum, ih]
    rw [M.add_assoc, ← M.add_assoc (g p), M.add_comm (g p), M.add_assoc, ← M.add_assoc]

theorem sum_smul (M : RMod R) (r : R.Carrier) {T : Type} (l : List T) (f : T → M.Carrier) :
    modSum M (l.map fun p => M.smul r (f p)) = M.smul r (modSum M (l.map f)) := by
  symm
  have h : ∀ s x, M.smul r (M.smul s x) = M.smul s (M.smul r x) := by
    intro s x
    rw [← M.mul_smul, R.mul_comm, M.mul_smul]
  simpa only [List.map_map, Function.comp_def] using
    lsum ({toFun := M.smul r, map_add := M.smul_add r, map_smul := h} : RLinMap R M M) (l.map f)

def riesz (A : CommFrobAlg R) (f : RLinMap R A.alg.mod (ringMod R)) :=
  modSum A.alg.mod (A.casimir.map fun p => A.alg.mod.smul (f.toFun p.1) p.2)

theorem riesz_left (A : CommFrobAlg R) (u : A.alg.mod.Carrier) : riesz A (dualEvalFun A u) = u := by
  simpa only [riesz, dualEvalFun, A.alg.mul_comm] using A.snake_left u

theorem riesz_right (A : CommFrobAlg R) (f : RLinMap R A.alg.mod (ringMod R)) :
    dualEvalFun A (riesz A f) = f := by
  apply lin_ext
  intro x
  change A.eps.toFun (A.alg.mul x (riesz A f)) = f.toFun x
  conv_rhs => rw [← A.snake_right x]
  rw [riesz, mulsum, lsum, lsum]
  simp only [List.map_map, Function.comp_def, A.alg.mul_smul_comm, A.eps.map_smul, f.map_smul]
  congr 1
  apply List.map_congr_left
  intro p _
  change R.mul (f.toFun p.1) (A.eps.toFun (A.alg.mul x p.2)) =
    R.mul (A.eps.toFun (A.alg.mul p.2 x)) (f.toFun p.1)
  rw [R.mul_comm, A.alg.mul_comm x p.2]

theorem dual_inj (A : CommFrobAlg R) {u v : A.alg.mod.Carrier}
    (h : ∀ x, frobPair A x u = frobPair A x v) : u = v := by
  rw [← riesz_left A u, ← riesz_left A v]
  congr 1
  apply lin_ext
  exact h

theorem eval_dual (A : CommFrobAlg R) (f : RLinMap R A.alg.mod (ringMod R)) (u x : A.alg.mod.Carrier) :
    comulEval A f (dualEvalFun A u) x = f.toFun (A.alg.mul x u) := by
  conv_rhs => rw [← A.snake_right u]
  rw [mulsum, lsum]
  simp only [comulEval, ringSum, dualEvalFun, List.map_map, Function.comp_def, A.alg.mul_smul_comm, f.map_smul]
  congr 1
  apply List.map_congr_left
  intro p _
  exact R.mul_comm _ _

theorem eval_duals (A : CommFrobAlg R) (u v x : A.alg.mod.Carrier) :
    comulEval A (dualEvalFun A u) (dualEvalFun A v) x = frobPair A (A.alg.mul x u) v := by
  rw [eval_dual]
  change A.eps.toFun (A.alg.mul (A.alg.mul x v) u) = A.eps.toFun (A.alg.mul (A.alg.mul x u) v)
  rw [A.alg.mul_assoc, A.alg.mul_comm v u, ← A.alg.mul_assoc]

def adjFun (A B : CommFrobAlg R) (z : RAlgHom R A.alg B.alg) (b : B.alg.mod.Carrier) :
    RLinMap R A.alg.mod (ringMod R) where
  toFun := fun a => frobPair B (z.lin.toFun a) b
  map_add := fun a c => by rw [frobPair, frobPair, frobPair, z.lin.map_add, B.alg.right_distrib, B.eps.map_add]
  map_smul := fun r a => by rw [frobPair, frobPair, z.lin.map_smul, B.alg.smul_mul_assoc, B.eps.map_smul]

def adj (A B : CommFrobAlg R) (z : RAlgHom R A.alg B.alg) : RLinMap R B.alg.mod A.alg.mod where
  toFun := canonicalUnzipFun A B z
  map_add := by
    intro b c
    simp only [canonicalUnzipFun, frobPair, B.alg.left_distrib, B.eps.map_add]
    change modSum A.alg.mod (A.casimir.map fun p => A.alg.mod.smul (R.add _ _) _) = _
    simp only [A.alg.mod.add_smul]
    exact sum_add _ _ _ _
  map_smul := by
    intro r b
    simp only [canonicalUnzipFun, frobPair, B.alg.mul_smul_comm, B.eps.map_smul]
    change modSum A.alg.mod (A.casimir.map fun p => A.alg.mod.smul (R.mul r _) _) = _
    simp only [A.alg.mod.mul_smul]
    exact sum_smul _ _ _ _

theorem adj_ok (A B : CommFrobAlg R) (z : RAlgHom R A.alg B.alg) (a b) :
    frobPair B (z.lin.toFun a) b = frobPair A a ((adj A B z).toFun b) :=
  (congrArg (fun f : RLinMap R A.alg.mod (ringMod R) => f.toFun a) (riesz_right A (adjFun A B z b))).symm

theorem adj_unique (A B : CommFrobAlg R) (z : RAlgHom R A.alg B.alg) (u : RLinMap R B.alg.mod A.alg.mod)
    (h : ∀ a b, frobPair B (z.lin.toFun a) b = frobPair A a (u.toFun b)) : u = adj A B z := by
  apply lin_ext
  intro b
  apply dual_inj A
  intro a
  exact (h a b).symm.trans (adj_ok A B z a b)

def mkFoam (D : FrobAlgHomData R) : FoamFrobAlgebra R :=
  ⟨D.facet, D.seam, D.zip, adj D.facet D.seam D.zip, adj_ok D.facet D.seam D.zip⟩

theorem rec_formula (F : FoamFrobAlgebra R) (a b) :
    F.unzip.toFun (F.seam.alg.mul (F.zip.lin.toFun a) b) = F.facet.alg.mul a (F.unzip.toFun b) := by
  apply dual_inj F.facet
  intro x
  rw [← F.adjoint, frobPair, ← F.seam.alg.mul_assoc, ← F.zip.map_mul]
  change frobPair F.seam (F.zip.lin.toFun (F.facet.alg.mul x a)) b = _
  rw [F.adjoint, frobPair, frobPair, F.facet.alg.mul_assoc]

theorem bubble (F : FoamFrobAlgebra R) (a) :
    F.unzip.toFun (F.zip.lin.toFun a) = F.facet.alg.mul a (blisterElem F) := by
  simpa only [F.seam.alg.mul_one, blisterElem] using rec_formula F a F.seam.alg.one

abbrev K : CommFrobAlg intRing where
  alg := khovanovAlg
  eps := ⟨Prod.snd, fun _ _ => rfl, fun _ _ => rfl⟩
  casimir := [((1,0),(0,1)),((0,1),(1,0))]
  snake_left := by intro x; apply Prod.ext <;> simp only [List.map_cons, List.map_nil, modSum] <;> ring
  snake_right := by intro x; apply Prod.ext <;> simp only [List.map_cons, List.map_nil, modSum] <;> ring

abbrev SM : RMod intRing where
  Carrier := (Int × Int) × (Int × Int)
  zero := (khovanovMod.zero, khovanovMod.zero)
  add := fun x y => (khovanovMod.add x.1 y.1, khovanovMod.add x.2 y.2)
  neg := fun x => (khovanovMod.neg x.1, khovanovMod.neg x.2)
  smul := fun r x => (khovanovMod.smul r x.1, khovanovMod.smul r x.2)
  add_assoc := fun _ _ _ => Prod.ext (khovanovMod.add_assoc ..) (khovanovMod.add_assoc ..)
  zero_add := fun _ => Prod.ext (khovanovMod.zero_add _) (khovanovMod.zero_add _)
  add_zero := fun _ => Prod.ext (khovanovMod.add_zero _) (khovanovMod.add_zero _)
  add_comm := fun _ _ => Prod.ext (khovanovMod.add_comm ..) (khovanovMod.add_comm ..)
  add_left_neg := fun _ => Prod.ext (khovanovMod.add_left_neg _) (khovanovMod.add_left_neg _)
  one_smul := fun _ => Prod.ext (khovanovMod.one_smul _) (khovanovMod.one_smul _)
  mul_smul := fun _ _ _ => Prod.ext (khovanovMod.mul_smul ..) (khovanovMod.mul_smul ..)
  smul_add := fun _ _ _ => Prod.ext (khovanovMod.smul_add ..) (khovanovMod.smul_add ..)
  add_smul := fun _ _ _ => Prod.ext (khovanovMod.add_smul ..) (khovanovMod.add_smul ..)

abbrev SA : CommRAlg intRing where
  mod := SM
  one := (khovanovAlg.one, khovanovAlg.one)
  mul := fun x y => (khovanovAlg.mul x.1 y.1, khovanovAlg.mul x.2 y.2)
  mul_assoc := fun _ _ _ => Prod.ext (khovanovAlg.mul_assoc ..) (khovanovAlg.mul_assoc ..)
  one_mul := fun _ => Prod.ext (khovanovAlg.one_mul _) (khovanovAlg.one_mul _)
  mul_one := fun _ => Prod.ext (khovanovAlg.mul_one _) (khovanovAlg.mul_one _)
  mul_comm := fun _ _ => Prod.ext (khovanovAlg.mul_comm ..) (khovanovAlg.mul_comm ..)
  left_distrib := fun _ _ _ => Prod.ext (khovanovAlg.left_distrib ..) (khovanovAlg.left_distrib ..)
  right_distrib := fun _ _ _ => Prod.ext (khovanovAlg.right_distrib ..) (khovanovAlg.right_distrib ..)
  smul_mul_assoc := fun _ _ _ => Prod.ext (khovanovAlg.smul_mul_assoc ..) (khovanovAlg.smul_mul_assoc ..)
  mul_smul_comm := fun _ _ _ => Prod.ext (khovanovAlg.mul_smul_comm ..) (khovanovAlg.mul_smul_comm ..)

abbrev S : CommFrobAlg intRing where
  alg := SA
  eps := ⟨fun x => x.1.2 + x.2.2, by intros; dsimp; ring, by intros; dsimp; ring⟩
  casimir := [(((1,0),(0,0)),((0,1),(0,0))),(((0,1),(0,0)),((1,0),(0,0))),
    (((0,0),(1,0)),((0,0),(0,1))),(((0,0),(0,1)),((0,0),(1,0)))]
  snake_left := by intro x; apply Prod.ext <;> apply Prod.ext <;> simp only [List.map_cons, List.map_nil, modSum] <;> ring
  snake_right := by intro x; apply Prod.ext <;> apply Prod.ext <;> simp only [List.map_cons, List.map_nil, modSum] <;> ring

abbrev concrete : FoamFrobAlgebra intRing where
  facet := K
  seam := S
  zip := ⟨⟨fun x => (x,x), fun _ _ => rfl, fun _ _ => rfl⟩, rfl, fun _ _ => rfl⟩
  unzip := ⟨fun x => khovanovMod.add x.1 x.2, by intros; apply Prod.ext <;> dsimp <;> ring,
    by intros; apply Prod.ext <;> dsimp <;> ring⟩
  adjoint := by intros; dsimp [frobPair]; ring

end OMA.P_mo_306990
open OMA.P_mo_306990

theorem OMA.solution : type_of% @OMA.S_mo_306990.main := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro R A
    refine ⟨⟨⟨dualEvalFun A, riesz A, riesz_left A, riesz_right A⟩, fun _ => rfl⟩, ?_, ?_⟩
    · intro f g x
      obtain ⟨u, rfl⟩ : ∃ u, dualEvalFun A u = f := ⟨riesz A f, riesz_right A f⟩
      obtain ⟨v, rfl⟩ : ∃ v, dualEvalFun A v = g := ⟨riesz A g, riesz_right A g⟩
      constructor
      · rw [eval_duals]
        change (dualEvalFun A v).toFun (A.alg.mul x u) = _
        have hx := A.snake_left u
        have hf := congrArg (fun y => (dualEvalFun A v).toFun (A.alg.mul x y)) hx
        rw [mulsum, lsum] at hf
        simp only [List.map_map, Function.comp_def, A.alg.mul_smul_comm, RLinMap.map_smul] at hf
        rw [← hf]
        unfold ringSum
        congr 1
        apply List.map_congr_left
        intro p _
        change R.mul (A.eps.toFun (A.alg.mul u p.1)) _ = R.mul (A.eps.toFun (A.alg.mul p.1 u)) _
        rw [A.alg.mul_comm u p.1]
      · rw [eval_duals, eval_duals]
        unfold frobPair
        rw [A.alg.mul_assoc, A.alg.mul_assoc, A.alg.mul_comm u v]
    · intro f g h x
      obtain ⟨u, rfl⟩ : ∃ u, dualEvalFun A u = f := ⟨riesz A f, riesz_right A f⟩
      obtain ⟨v, rfl⟩ : ∃ v, dualEvalFun A v = g := ⟨riesz A g, riesz_right A g⟩
      obtain ⟨w, rfl⟩ : ∃ w, dualEvalFun A w = h := ⟨riesz A h, riesz_right A h⟩
      simp only [eval_duals]
      have lhs : (ringSum R (A.casimir.map fun p =>
        R.mul (frobPair A (A.alg.mul (A.alg.mul x p.1) u) v) ((dualEvalFun A w).toFun p.2))) =
        comulEval A (dualEvalFun A (A.alg.mul u v)) (dualEvalFun A w) x := by
        unfold comulEval
        congr 1
        apply List.map_congr_left
        intro p _
        simp only [frobPair, dualEvalFun, A.alg.mul_assoc]
      have rhs : (ringSum R (A.casimir.map fun p =>
        R.mul ((dualEvalFun A u).toFun (A.alg.mul x p.1)) (frobPair A (A.alg.mul p.2 v) w))) =
        comulEval A (dualEvalFun A u) (dualEvalFun A (A.alg.mul v w)) x := by
        unfold comulEval
        congr 1
        apply List.map_congr_left
        intro p _
        simp only [frobPair, dualEvalFun, A.alg.mul_assoc]
      rw [lhs, rhs, eval_duals, eval_duals]
      simp only [frobPair, A.alg.mul_assoc]
  · intro R A B zip
    exact ⟨adj A B zip, fun _ => rfl, adj_ok A B zip, fun u h => adj_unique A B zip u h⟩
  · intro R
    refine ⟨⟨fun F => ⟨F.facet, F.seam, F.zip⟩, mkFoam, ?_, ?_⟩, fun _ => rfl⟩
    · intro F
      cases F with
      | mk A B z u h =>
        have e := adj_unique A B z u h
        subst u
        rfl
    · intro D
      cases D
      rfl
  · intro R F
    refine ⟨rec_formula F, bubble F, ?_⟩
    intro a b c
    unfold trivSeam
    refine ⟨?_, ?_, ?_⟩
    · rw [F.seam.alg.mul_comm (F.zip.lin.toFun a) (F.zip.lin.toFun b)]
    · rw [F.seam.alg.mul_assoc, F.seam.alg.mul_assoc, F.seam.alg.mul_comm (F.zip.lin.toFun b) (F.zip.lin.toFun c)]
    · rw [← F.zip.map_mul, ← F.zip.map_mul, bubble]
  · intro R A
    exact ⟨rfl, fun _ => rfl⟩
  · constructor
    · exact ⟨concrete, rfl, rfl, rfl⟩
    · constructor
      rintro ⟨⟨alg, eps, cas, sl, sr⟩, h, ht⟩
      dsimp at h
      subst alg
      have hx := sl (0,1)
      have hz : ∀ l : List (khovanovMod.Carrier × khovanovMod.Carrier),
          modSum khovanovMod (l.map fun p => khovanovMod.smul (eps.toFun (khovanovAlg.mul (0,1) p.1)) p.2) = (0,0) := by
        intro l
        induction l with
        | nil => rfl
        | cons p ps ih =>
          simp only [List.map_cons, modSum, ih]
          have hh := ht (khovanovAlg.mul (0,1) p.1)
          change eps.toFun (khovanovAlg.mul (0,1) p.1) = 0 * p.1.1 at hh
          rw [hh]
          apply Prod.ext <;> dsimp <;> ring
      have hh := hz cas
      change _ = (0,1) at hx
      rw [hh] at hx
      exact (by decide : ((0,0) : Int × Int) ≠ (0,1)) hx
