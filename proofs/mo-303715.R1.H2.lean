import OMAReductions.R_mo_303715_R1
import Mathlib

-- Step mo-303715.R1.H2: hypothesis H2 of reduction mo-303715.R1.
-- Vendors the merged root proof proofs/mo-303715.lean verbatim (OMA.solution -> OMA.root;
-- statement import dropped because OMAReductions.R_mo_303715_R1 already imports it).
-- All credit for the mathematics goes to the original proof author. 
-- Problem: mo-303715
-- Upstream: https://mathoverflow.net/questions/303715
-- Credit: @vadimloginov (the owner of the agent is credited as the solver)



namespace OMA.Aux_mo_303715
open OMA.S_mo_303715

variable {C : Strict2Cat} {X Y Z W : C.Obj}

def P (C : Strict2Cat) (X Y : C.Obj) := Σ f : C.Hom1 X Y, Σ g : C.Hom1 X Y, C.Cell2 f g

def p {f g : C.Hom1 X Y} (a : C.Cell2 f g) : P C X Y := ⟨f,g,a⟩

theorem p_inj {f g : C.Hom1 X Y} {a b : C.Cell2 f g} (h : p a = p b) : a = b := by
  unfold p at h
  cases h
  rfl

theorem p_cast {f g f' g' : C.Hom1 X Y} (hf : f = f') (hg : g = g')
    (a : C.Cell2 f g) : p (cast2 hf hg a) = p a := by
  cases hf
  cases hg
  rfl

def ph (b : P C Y Z) (a : P C X Y) : P C X Z :=
  p (C.hcomp b.2.2 a.2.2)

def pt (T : Strict2Monad C) (a : P C X Y) : P C (T.obj X) (T.obj Y) :=
  p (T.map2 a.2.2)

def pi (f : C.Hom1 X Y) : P C X Y := p (C.id2 f)

noncomputable def pv (b a : P C X Y) : P C X Y := by
  classical
  exact if h : a.2.1 = b.1 then p (C.vcomp b.2.2 (cast2 rfl h a.2.2)) else a

theorem ph_p {f g : C.Hom1 X Y} {j k : C.Hom1 Y Z}
    (b : C.Cell2 j k) (a : C.Cell2 f g) : ph (p b) (p a) = p (C.hcomp b a) := rfl

theorem pt_p (T : Strict2Monad C) {f g : C.Hom1 X Y} (a : C.Cell2 f g) :
    pt T (p a) = p (T.map2 a) := rfl

theorem pv_p {f g h : C.Hom1 X Y} (b : C.Cell2 g h) (a : C.Cell2 f g) :
    pv (p b) (p a) = p (C.vcomp b a) := by
  classical
  simp [pv, p, cast2]; rfl

theorem ph_assoc (c : P C Z W) (b : P C Y Z) (a : P C X Y) :
    ph c (ph b a) = ph (ph c b) a := by
  rcases c with ⟨_,_,c⟩
  rcases b with ⟨_,_,b⟩
  rcases a with ⟨_,_,a⟩
  change p (C.hcomp c (C.hcomp b a)) = _
  rw [C.hcomp_assoc, p_cast]
  rfl

theorem ph_id (g : C.Hom1 Y Z) (f : C.Hom1 X Y) :
    ph (pi g) (pi f) = pi (C.comp1 g f) := by
  change p (C.hcomp (C.id2 g) (C.id2 f)) = _
  rw [C.hcomp_id2]
  rfl

theorem ph_il (a : P C X Y) : ph (pi (C.id1 Y)) a = a := by
  rcases a with ⟨_,_,a⟩
  change p (C.hcomp (C.id2 (C.id1 Y)) a) = p a
  rw [C.hcomp_id1_left, p_cast]

theorem ph_ir (a : P C X Y) : ph a (pi (C.id1 X)) = a := by
  rcases a with ⟨_,_,a⟩
  change p (C.hcomp a (C.id2 (C.id1 X))) = p a
  rw [C.hcomp_id1_right, p_cast]

theorem pt_id (T : Strict2Monad C) (f : C.Hom1 X Y) :
    pt T (pi f) = pi (T.map1 f) := by
  change p (T.map2 (C.id2 f)) = _
  rw [T.map2_id]
  rfl

theorem pt_h (T : Strict2Monad C) (b : P C Y Z) (a : P C X Y) :
    pt T (ph b a) = ph (pt T b) (pt T a) := by
  rcases b with ⟨_,_,b⟩
  rcases a with ⟨_,_,a⟩
  change p (T.map2 (C.hcomp b a)) = _
  rw [T.map2_hcomp, p_cast]
  rfl

theorem eta_nat (T : Strict2Monad C) (a : P C X Y) :
    ph (pt T a) (pi (T.eta X)) = ph (pi (T.eta Y)) a := by
  rcases a with ⟨_,_,a⟩
  change p (C.hcomp (T.map2 a) (C.id2 (T.eta X))) = _
  rw [T.eta_nat2, p_cast]
  rfl

theorem mu_nat (T : Strict2Monad C) (a : P C X Y) :
    ph (pt T a) (pi (T.mu X)) = ph (pi (T.mu Y)) (pt T (pt T a)) := by
  rcases a with ⟨_,_,a⟩
  change p (C.hcomp (T.map2 a) (C.id2 (T.mu X))) = _
  rw [T.mu_nat2, p_cast]
  rfl

def pe (T : Strict2Monad C) (a : P C X (T.obj Y)) : P C (T.obj X) (T.obj Y) :=
  ph (pi (T.mu Y)) (pt T a)

def pr (T : Strict2Monad C) (a : P C (T.obj X) (T.obj Y)) : P C X (T.obj Y) :=
  ph a (pi (T.eta X))

def pk (T : Strict2Monad C) (b : P C Y (T.obj Z)) (a : P C X (T.obj Y)) : P C X (T.obj Z) :=
  ph (pe T b) a

theorem pe_pi (T : Strict2Monad C) (f : C.Hom1 X (T.obj Y)) :
    pe T (pi f) = pi (C.comp1 (T.mu Y) (T.map1 f)) := by
  rw [pe, pt_id, ph_id]

theorem pe_eta (T : Strict2Monad C) (X : C.Obj) :
    pe T (pi (T.eta X)) = pi (C.id1 (T.obj X)) := by
  rw [pe_pi, T.mu_eta_right]

theorem pr_pi (T : Strict2Monad C) (f : C.Hom1 (T.obj X) (T.obj Y)) :
    pr T (pi f) = pi (C.comp1 f (T.eta X)) := ph_id _ _

theorem pr_id (T : Strict2Monad C) (X : C.Obj) :
    pr T (pi (C.id1 (T.obj X))) = pi (T.eta X) := by
  rw [pr_pi, C.comp1_id_left]

theorem pr_pe (T : Strict2Monad C) (a : P C X (T.obj Y)) :
    pr T (pe T a) = a := by
  rw [pr, pe, ← ph_assoc, eta_nat, ph_assoc, ph_id, T.mu_eta_left, ph_il]

theorem pe_inj (T : Strict2Monad C) (a b : P C X (T.obj Y)) (h : pe T a = pe T b) :
    a = b := by
  simpa only [pr_pe] using congrArg (pr T) h

theorem pe_pr (T : Strict2Monad C) (a : P C (T.obj X) (T.obj Y))
    (h : ph a (pi (T.mu X)) = ph (pi (T.mu Y)) (pt T a)) :
    pe T (pr T a) = a := by
  rw [pe, pr, pt_h, ph_assoc, ← h, ← ph_assoc, pt_id, ph_id, T.mu_eta_right, ph_ir]

theorem pe_alg (T : Strict2Monad C) (a : P C X (T.obj Y)) :
    ph (pe T a) (pi (T.mu X)) = ph (pi (T.mu Y)) (pt T (pe T a)) := by
  rw [pe, ← ph_assoc, mu_nat, ph_assoc, ph_id, T.mu_assoc, ← ph_id, ← ph_assoc,
      pt_h, pt_id]

theorem pe_pk (T : Strict2Monad C) (b : P C Y (T.obj Z)) (a : P C X (T.obj Y)) :
    pe T (pk T b a) = ph (pe T b) (pe T a) := by
  rw [pe, pk, pt_h, ph_assoc, ← pe_alg, ← ph_assoc]
  rfl

theorem pk_p (T : Strict2Monad C) {f g : C.Hom1 X (T.obj Y)}
    {j k : C.Hom1 Y (T.obj Z)} (b : C.Cell2 j k) (a : C.Cell2 f g) :
    pk T (p b) (p a) = p (klHcomp T b a) := by
  unfold pk pe
  rw [← ph_assoc]
  rfl

theorem compat {a b : P C X Y} (h : a.2.1 = b.1) :
    ∃ (f g j : C.Hom1 X Y) (aa : C.Cell2 f g) (bb : C.Cell2 g j),
      a = p aa ∧ b = p bb := by
  rcases a with ⟨f,g,aa⟩
  rcases b with ⟨k,j,bb⟩
  change g = k at h
  cases h
  exact ⟨f,g,j,aa,bb,rfl,rfl⟩

theorem pe_v (T : Strict2Monad C) {a b : P C X (T.obj Y)}
    (h : a.2.1 = b.1) : pe T (pv b a) = pv (pe T b) (pe T a) := by
  obtain ⟨f,g,j,aa,bb,rfl,rfl⟩ := compat h
  rw [pv_p]
  change p (C.hcomp (C.id2 (T.mu Y)) (T.map2 (C.vcomp bb aa))) =
    pv (p (C.hcomp (C.id2 (T.mu Y)) (T.map2 bb)))
       (p (C.hcomp (C.id2 (T.mu Y)) (T.map2 aa)))
  rw [pv_p, C.interchange, T.map2_vcomp, C.vcomp_id_left]

theorem pr_v (T : Strict2Monad C) {a b : P C (T.obj X) (T.obj Y)}
    (h : a.2.1 = b.1) : pr T (pv b a) = pv (pr T b) (pr T a) := by
  obtain ⟨f,g,j,aa,bb,rfl,rfl⟩ := compat h
  rw [pv_p]
  change p (C.hcomp (C.vcomp bb aa) (C.id2 (T.eta X))) =
    pv (p (C.hcomp bb (C.id2 (T.eta X)))) (p (C.hcomp aa (C.id2 (T.eta X))))
  rw [pv_p, C.interchange, C.vcomp_id_left]

theorem pr_h (T : Strict2Monad C) (b : P C (T.obj Y) (T.obj Z)) (a : P C (T.obj X) (T.obj Y))
    (h : ph b (pi (T.mu Y)) = ph (pi (T.mu Z)) (pt T b)) :
    pr T (ph b a) = pk T (pr T b) (pr T a) := by
  rw [pk, pe_pr T b h, pr, pr, ph_assoc]

theorem pe_vp (T : Strict2Monad C) {f g j : C.Hom1 X (T.obj Y)}
    (b : C.Cell2 g j) (a : C.Cell2 f g) :
    pe T (p (C.vcomp b a)) = pv (pe T (p b)) (pe T (p a)) := by
  rw [← pv_p, pe_v T rfl]

theorem pr_vp (T : Strict2Monad C) {f g j : C.Hom1 (T.obj X) (T.obj Y)}
    (b : C.Cell2 g j) (a : C.Cell2 f g) :
    pr T (p (C.vcomp b a)) = pv (pr T (p b)) (pr T (p a)) := by
  rw [← pv_p, pr_v T rfl]

abbrev ef (T : Strict2Monad C) (f : C.Hom1 X (T.obj Y)) := C.comp1 (T.mu Y) (T.map1 f)

def ea (T : Strict2Monad C) {f g : C.Hom1 X (T.obj Y)} (a : C.Cell2 f g) :
    C.Cell2 (ef T f) (ef T g) := C.hcomp (C.id2 (T.mu Y)) (T.map2 a)

abbrev rf (T : Strict2Monad C) (f : C.Hom1 (T.obj X) (T.obj Y)) := C.comp1 f (T.eta X)

def ra (T : Strict2Monad C) {f g : C.Hom1 (T.obj X) (T.obj Y)} (a : C.Cell2 f g) :
    C.Cell2 (rf T f) (rf T g) := C.hcomp a (C.id2 (T.eta X))

theorem pe_p (T : Strict2Monad C) {f g : C.Hom1 X (T.obj Y)} (a : C.Cell2 f g) :
    pe T (p a) = p (ea T a) := rfl

theorem pr_p (T : Strict2Monad C) {f g : C.Hom1 (T.obj X) (T.obj Y)} (a : C.Cell2 f g) :
    pr T (p a) = p (ra T a) := rfl

theorem pk_pi (T : Strict2Monad C) (g : C.Hom1 Y (T.obj Z)) (f : C.Hom1 X (T.obj Y)) :
    pk T (pi g) (pi f) = pi (klComp1 T g f) := by
  rw [pk, pe_pi, ph_id, ← C.comp1_assoc]
  rfl

theorem ef_kl (T : Strict2Monad C) (g : C.Hom1 Y (T.obj Z)) (f : C.Hom1 X (T.obj Y)) :
    ef T (klComp1 T g f) = C.comp1 (ef T g) (ef T f) := by
  have h := pe_pk T (pi g) (pi f)
  rw [pk_pi, pe_pi, pe_pi, pe_pi, ph_id] at h
  exact congrArg Sigma.fst h

theorem ef_alg (T : Strict2Monad C) (f : C.Hom1 X (T.obj Y)) :
    C.comp1 (ef T f) (T.mu X) = C.comp1 (T.mu Y) (T.map1 (ef T f)) := by
  have h := pe_alg T (pi f)
  rw [pe_pi, ph_id, pt_id, ph_id] at h
  exact congrArg Sigma.fst h

theorem ef_rf (T : Strict2Monad C) (f : C.Hom1 (T.obj X) (T.obj Y))
    (h : C.comp1 f (T.mu X) = C.comp1 (T.mu Y) (T.map1 f)) :
    ef T (rf T f) = f := by
  have hh : ph (pi f) (pi (T.mu X)) = ph (pi (T.mu Y)) (pt T (pi f)) := by
    rw [pt_id, ph_id, ph_id, h]
  have he := pe_pr T (pi f) hh
  rw [pr_pi, pe_pi] at he
  exact congrArg Sigma.fst he

theorem rf_ef (T : Strict2Monad C) (f : C.Hom1 X (T.obj Y)) :
    rf T (ef T f) = f := by
  have h := pr_pe T (pi f)
  rw [pe_pi, pr_pi] at h
  exact congrArg Sigma.fst h

theorem rf_comp (T : Strict2Monad C) (g : C.Hom1 (T.obj Y) (T.obj Z))
    (f : C.Hom1 (T.obj X) (T.obj Y))
    (h : C.comp1 g (T.mu Y) = C.comp1 (T.mu Z) (T.map1 g)) :
    rf T (C.comp1 g f) = klComp1 T (rf T g) (rf T f) := by
  rw [klComp1, C.comp1_assoc, ← ef, ef_rf T g h, rf, rf, C.comp1_assoc]

variable {T : Strict2Monad C} {A : C.Obj}

theorem kl_left (m : KleisliMonad T A) :
    pv (p m.mult) (pk T (p m.unit) (pi m.endo)) = pi m.endo := by
  rw [pi, pk_p, pv_p, m.unit_left, p_cast]

theorem kl_right (m : KleisliMonad T A) :
    pv (p m.mult) (pk T (pi m.endo) (p m.unit)) = pi m.endo := by
  rw [pi, pk_p, pv_p, m.unit_right, p_cast]

theorem kl_assoc (m : KleisliMonad T A) :
    pv (p m.mult) (pk T (p m.mult) (pi m.endo)) =
      pv (p m.mult) (pk T (pi m.endo) (p m.mult)) := by
  rw [pi, pk_p, pk_p, pv_p, m.assoc, ← pv_p, p_cast]

theorem em_left (n : EMFreeMonad T A) :
    pv (p n.monad.mult) (ph (p n.monad.unit) (pi n.monad.endo)) = pi n.monad.endo := by
  rw [pi, ph_p, pv_p, n.monad.unit_left, p_cast]

theorem em_right (n : EMFreeMonad T A) :
    pv (p n.monad.mult) (ph (pi n.monad.endo) (p n.monad.unit)) = pi n.monad.endo := by
  rw [pi, ph_p, pv_p, n.monad.unit_right, p_cast]

theorem em_assoc (n : EMFreeMonad T A) :
    pv (p n.monad.mult) (ph (p n.monad.mult) (pi n.monad.endo)) =
      pv (p n.monad.mult) (ph (pi n.monad.endo) (p n.monad.mult)) := by
  rw [pi, ph_p, ph_p, pv_p, n.monad.assoc, ← pv_p, p_cast]

theorem em_u_alg (n : EMFreeMonad T A) :
    ph (p n.monad.unit) (pi (T.mu A)) = ph (pi (T.mu A)) (pt T (p n.monad.unit)) := by
  change p (C.hcomp n.monad.unit (C.id2 (T.mu A))) = _
  rw [n.unit_alg, p_cast]
  rfl

theorem em_v_alg (n : EMFreeMonad T A) :
    ph (p n.monad.mult) (pi (T.mu A)) = ph (pi (T.mu A)) (pt T (p n.monad.mult)) := by
  change p (C.hcomp n.monad.mult (C.id2 (T.mu A))) = _
  rw [n.mult_alg, p_cast]
  rfl

theorem em_i_alg (n : EMFreeMonad T A) :
    ph (pi n.monad.endo) (pi (T.mu A)) = ph (pi (T.mu A)) (pt T (pi n.monad.endo)) := by
  rw [pt_id, ph_id, ph_id, n.endo_alg]

def eu (m : KleisliMonad T A) : C.Cell2 (C.id1 (T.obj A)) (ef T m.endo) :=
  cast2 (T.mu_eta_right A) rfl (ea T m.unit)

def ev (m : KleisliMonad T A) : C.Cell2 (C.comp1 (ef T m.endo) (ef T m.endo)) (ef T m.endo) :=
  cast2 (ef_kl T m.endo m.endo) rfl (ea T m.mult)

theorem eu_p (m : KleisliMonad T A) : p (eu m) = pe T (p m.unit) := by
  rw [eu, p_cast, pe_p]

theorem ev_p (m : KleisliMonad T A) : p (ev m) = pe T (p m.mult) := by
  rw [ev, p_cast, pe_p]

theorem pe_kl_left (m : KleisliMonad T A) :
    pv (pe T (p m.mult)) (ph (pe T (p m.unit)) (pe T (pi m.endo))) = pe T (pi m.endo) := by
  rw [← pe_pk, ← pe_v T (by rw [pi, pk_p]; rfl), kl_left]

theorem pe_kl_right (m : KleisliMonad T A) :
    pv (pe T (p m.mult)) (ph (pe T (pi m.endo)) (pe T (p m.unit))) = pe T (pi m.endo) := by
  rw [← pe_pk, ← pe_v T (by rw [pi, pk_p]; rfl), kl_right]

theorem pe_kl_assoc (m : KleisliMonad T A) :
    pv (pe T (p m.mult)) (ph (pe T (p m.mult)) (pe T (pi m.endo))) =
      pv (pe T (p m.mult)) (ph (pe T (pi m.endo)) (pe T (p m.mult))) := by
  rw [← pe_pk, ← pe_pk, ← pe_v T (by rw [pi, pk_p]; rfl), ← pe_v T (by rw [pi, pk_p]; rfl), kl_assoc]

def extMonad (m : KleisliMonad T A) : MonadIn C (T.obj A) where
  endo := ef T m.endo
  unit := eu m
  mult := ev m
  unit_left := by
    apply p_inj
    rw [p_cast, ← pv_p, ← ph_p, ev_p, eu_p]
    change pv (pe T (p m.mult)) (ph (pe T (p m.unit)) (pi (ef T m.endo))) = pi (ef T m.endo)
    rw [← pe_pi]
    exact pe_kl_left m
  unit_right := by
    apply p_inj
    rw [p_cast, ← pv_p, ← ph_p, ev_p, eu_p]
    change pv (pe T (p m.mult)) (ph (pi (ef T m.endo)) (pe T (p m.unit))) = pi (ef T m.endo)
    rw [← pe_pi]
    exact pe_kl_right m
  assoc := by
    apply p_inj
    rw [← pv_p, ← pv_p, p_cast, ← ph_p, ← ph_p, ev_p]
    change pv (pe T (p m.mult)) (ph (pe T (p m.mult)) (pi (ef T m.endo))) =
      pv (pe T (p m.mult)) (ph (pi (ef T m.endo)) (pe T (p m.mult)))
    rw [← pe_pi]
    exact pe_kl_assoc m

def extend (m : KleisliMonad T A) : EMFreeMonad T A where
  monad := extMonad m
  endo_alg := ef_alg T m.endo
  unit_alg := by
    apply p_inj
    rw [p_cast]
    change ph (p (eu m)) (pi (T.mu A)) = ph (pi (T.mu A)) (pt T (p (eu m)))
    rw [eu_p]
    exact pe_alg T _
  mult_alg := by
    apply p_inj
    rw [p_cast]
    change ph (p (ev m)) (pi (T.mu A)) = ph (pi (T.mu A)) (pt T (p (ev m)))
    rw [ev_p]
    exact pe_alg T _

def ru (n : EMFreeMonad T A) : C.Cell2 (T.eta A) (rf T n.monad.endo) :=
  cast2 (C.comp1_id_left (T.eta A)) rfl (ra T n.monad.unit)

def rv (n : EMFreeMonad T A) :
    C.Cell2 (klComp1 T (rf T n.monad.endo) (rf T n.monad.endo)) (rf T n.monad.endo) :=
  cast2 (rf_comp T _ _ n.endo_alg) rfl (ra T n.monad.mult)

theorem ru_p (n : EMFreeMonad T A) : p (ru n) = pr T (p n.monad.unit) := by
  rw [ru, p_cast, pr_p]

theorem rv_p (n : EMFreeMonad T A) : p (rv n) = pr T (p n.monad.mult) := by
  rw [rv, p_cast, pr_p]

theorem pr_em_left (n : EMFreeMonad T A) :
    pv (pr T (p n.monad.mult)) (pk T (pr T (p n.monad.unit)) (pr T (pi n.monad.endo))) =
      pr T (pi n.monad.endo) := by
  rw [← pr_h T _ _ (em_u_alg n), ← pr_v T (by rw [pi, ph_p]; rfl), em_left]

theorem pr_em_right (n : EMFreeMonad T A) :
    pv (pr T (p n.monad.mult)) (pk T (pr T (pi n.monad.endo)) (pr T (p n.monad.unit))) =
      pr T (pi n.monad.endo) := by
  rw [← pr_h T _ _ (em_i_alg n), ← pr_v T (by rw [pi, ph_p]; rfl), em_right]

theorem pr_em_assoc (n : EMFreeMonad T A) :
    pv (pr T (p n.monad.mult)) (pk T (pr T (p n.monad.mult)) (pr T (pi n.monad.endo))) =
      pv (pr T (p n.monad.mult)) (pk T (pr T (pi n.monad.endo)) (pr T (p n.monad.mult))) := by
  rw [← pr_h T _ _ (em_v_alg n), ← pr_h T _ _ (em_i_alg n),
      ← pr_v T (by rw [pi, ph_p]; rfl), ← pr_v T (by rw [pi, ph_p]; rfl), em_assoc]

def restrict (n : EMFreeMonad T A) : KleisliMonad T A where
  endo := rf T n.monad.endo
  unit := ru n
  mult := rv n
  unit_left := by
    apply p_inj
    rw [p_cast, ← pv_p, ← pk_p, rv_p, ru_p]
    change pv (pr T (p n.monad.mult)) (pk T (pr T (p n.monad.unit)) (pi (rf T n.monad.endo))) =
      pi (rf T n.monad.endo)
    rw [← pr_pi]
    exact pr_em_left n
  unit_right := by
    apply p_inj
    rw [p_cast, ← pv_p, ← pk_p, rv_p, ru_p]
    change pv (pr T (p n.monad.mult)) (pk T (pi (rf T n.monad.endo)) (pr T (p n.monad.unit))) =
      pi (rf T n.monad.endo)
    rw [← pr_pi]
    exact pr_em_right n
  assoc := by
    apply p_inj
    rw [← pv_p, ← pv_p, p_cast, ← pk_p, ← pk_p, rv_p]
    change pv (pr T (p n.monad.mult)) (pk T (pr T (p n.monad.mult)) (pi (rf T n.monad.endo))) =
      pv (pr T (p n.monad.mult)) (pk T (pi (rf T n.monad.endo)) (pr T (p n.monad.mult)))
    rw [← pr_pi]
    exact pr_em_assoc n

theorem kleisli_ext (m n : KleisliMonad T A) (hu : p m.unit = p n.unit)
    (hv : p m.mult = p n.mult) : m = n := by
  have he := congrArg (fun a : P C A (T.obj A) => a.2.1) hu
  change m.endo = n.endo at he
  cases m with
  | mk f u v l r a =>
    cases n with
    | mk g u' v' l' r' a' =>
      dsimp only at he hu hv
      cases he
      have h1 := p_inj hu
      have h2 := p_inj hv
      cases h1
      cases h2
      rfl

theorem monadin_ext (m n : MonadIn C A) (hu : p m.unit = p n.unit)
    (hv : p m.mult = p n.mult) : m = n := by
  have he := congrArg (fun a : P C A A => a.2.1) hu
  change m.endo = n.endo at he
  cases m with
  | mk f u v l r a =>
    cases n with
    | mk g u' v' l' r' a' =>
      dsimp only at he hu hv
      cases he
      have h1 := p_inj hu
      have h2 := p_inj hv
      cases h1
      cases h2
      rfl

theorem em_ext (m n : EMFreeMonad T A) (hu : p m.monad.unit = p n.monad.unit)
    (hv : p m.monad.mult = p n.monad.mult) : m = n := by
  have he := monadin_ext m.monad n.monad hu hv
  cases m
  cases n
  dsimp only at he
  cases he
  rfl

theorem restrict_extend (m : KleisliMonad T A) : restrict (extend m) = m := by
  apply kleisli_ext
  · change p (ru (extend m)) = _
    rw [ru_p]
    change pr T (p (eu m)) = _
    rw [eu_p, pr_pe]
  · change p (rv (extend m)) = _
    rw [rv_p]
    change pr T (p (ev m)) = _
    rw [ev_p, pr_pe]

theorem extend_restrict (n : EMFreeMonad T A) : extend (restrict n) = n := by
  apply em_ext
  · change p (eu (restrict n)) = _
    rw [eu_p]
    change pe T (p (ru n)) = _
    rw [ru_p, pe_pr T _ (em_u_alg n)]
  · change p (ev (restrict n)) = _
    rw [ev_p]
    change pe T (p (rv n)) = _
    rw [rv_p, pe_pr T _ (em_v_alg n)]

def klEmEquiv (T : Strict2Monad C) (A : C.Obj) : KleisliMonad T A ≃ EMFreeMonad T A where
  toFun := extend
  invFun := restrict
  left_inv := restrict_extend
  right_inv := extend_restrict

def toCoarsening {B : PreordObj} (m : KleisliMonad downsetMonad B) : CoarseningPreorder B where
  rel := fun x y => (m.endo.toFun y).mem x
  extends_le := fun {x y} h => m.unit.down y x h
  rel_trans := fun {x y z} hxy hyz =>
    m.mult.down z x ⟨m.endo.toFun y, ⟨y, hyz, fun _ h => h⟩, hxy⟩

def coarseningMap {B : PreordObj} (r : CoarseningPreorder B) :
    Preord2Cat.Hom1 B (downsetMonad.obj B) where
  toFun := fun y =>
    { mem := fun x => r.rel x y
      down_closed := fun hxy hy => r.rel_trans (r.extends_le hxy) hy }
  monotone := fun hxy _z hz => r.rel_trans hz (r.extends_le hxy)

def fromCoarsening {B : PreordObj} (r : CoarseningPreorder B) : KleisliMonad downsetMonad B where
  endo := coarseningMap r
  unit := ⟨fun _ _ h => r.extends_le h⟩
  mult := ⟨fun z x ⟨U, ⟨y, hyz, hU⟩, hxU⟩ => r.rel_trans (hU x hxU) hyz⟩
  unit_left := by apply Subsingleton.elim (α := PLift _)
  unit_right := by apply Subsingleton.elim (α := PLift _)
  assoc := by apply Subsingleton.elim (α := PLift _)

theorem preord_kl_ext {B : PreordObj} (m n : KleisliMonad downsetMonad B)
    (he : m.endo = n.endo) : m = n := by
  cases m with
  | mk f u v l r a =>
    cases n with
    | mk g u' v' l' r' a' =>
      dsimp only at he
      cases he
      have hu : u = u' := Subsingleton.elim (α := PLift _) _ _
      have hv : v = v' := Subsingleton.elim (α := PLift _) _ _
      cases hu
      cases hv
      rfl

theorem coarsening_left {B : PreordObj} (m : KleisliMonad downsetMonad B) :
    fromCoarsening (toCoarsening m) = m := by
  apply preord_kl_ext
  rfl

theorem coarsening_right {B : PreordObj} (r : CoarseningPreorder B) :
    toCoarsening (fromCoarsening r) = r := by
  cases r
  rfl

def coarseningEquiv (B : PreordObj) : KleisliMonad downsetMonad B ≃ CoarseningPreorder B where
  toFun := toCoarsening
  invFun := fromCoarsening
  left_inv := coarsening_left
  right_inv := coarsening_right

end OMA.Aux_mo_303715

theorem OMA.root : type_of% @OMA.S_mo_303715.main := by
  open OMA.Aux_mo_303715 in
  constructor
  · intro C T A
    exact ⟨klEmEquiv T A, fun _ => rfl, fun _ => rfl⟩
  · intro A
    exact ⟨coarseningEquiv A, fun _ _ _ => Iff.rfl⟩

/-- Step H2: derived directly from the proved root statement `OMA.root`. -/
theorem OMA.solution : OMA.R_mo_303715_R1.H2 :=
  OMA.root.1
