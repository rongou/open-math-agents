import OMAStatements.S_mo_71386
import Mathlib

open OMA.S_mo_71386

namespace OMA.P_mo_71386

lemma uniqueness (C : SmallCat) (T : TerminalObj C) (N M : LawvereNNO C T)
    (f g : NNOMor C T N M) : f.hom = g.hom :=
  (N.iter_uniq _ _ _ f.map_zero f.map_succ).trans (N.iter_uniq _ _ _ g.map_zero g.map_succ).symm

def arrow (C : SmallCat) (T : TerminalObj C) (N M : LawvereNNO C T) : NNOMor C T N M :=
  ⟨N.iter M.zero M.succ, N.iter_zero .., N.iter_succ ..⟩

lemma inverse (C : SmallCat) (T : TerminalObj C) (N M : LawvereNNO C T) :
    C.comp (arrow C T M N).hom (arrow C T N M).hom = C.id N.obj := by
  let f := arrow C T N M
  let g := arrow C T M N
  exact uniqueness C T N N ⟨C.comp g.hom f.hom, by rw [C.comp_assoc, f.map_zero, g.map_zero],
    by rw [C.comp_assoc, f.map_succ, ← C.comp_assoc, g.map_succ, C.comp_assoc]⟩
    ⟨C.id N.obj, C.id_comp _, by rw [C.id_comp, C.comp_id]⟩

variable {F : FinProdCat}

lemma pair_ext {A B X : F.C.Obj} (u v : F.C.Hom X (F.prod A B).obj)
    (h₁ : F.C.comp (F.prod A B).fst u = F.C.comp (F.prod A B).fst v)
    (h₂ : F.C.comp (F.prod A B).snd u = F.C.comp (F.prod A B).snd v) : u = v :=
  ((F.prod A B).pair_uniq _ _ _ h₁ h₂).trans ((F.prod A B).pair_uniq _ _ _ rfl rfl).symm

lemma pair_comp {A B X Y : F.C.Obj} (u : F.C.Hom X A) (v : F.C.Hom X B)
    (k : F.C.Hom Y X) :
    F.C.comp ((F.prod A B).pair u v) k = (F.prod A B).pair (F.C.comp u k) (F.C.comp v k) := by
  apply (F.prod A B).pair_uniq <;> rw [← F.C.comp_assoc] <;> first | rw [(F.prod A B).fst_pair] | rw [(F.prod A B).snd_pair]

lemma paramRec (N : ParamNNO F) {A X : F.C.Obj} (g : F.C.Hom A X)
    (step : F.C.Hom (F.prod A X).obj X) :
    ∃ h : F.C.Hom (F.prod A N.obj).obj X,
      F.C.comp h ((F.prod A N.obj).pair (F.C.id A) (F.C.comp N.zero (F.term.bang A))) = g ∧
      F.C.comp h (prodMap F (F.C.id A) N.succ) =
        F.C.comp step ((F.prod A X).pair (F.prod A N.obj).fst h) := by
  let P := F.prod A X
  let Q := F.prod A N.obj
  let k := Q.pair (F.C.id A) (F.C.comp N.zero (F.term.bang A))
  let t := prodMap F (F.C.id A) N.succ
  let init := P.pair (F.C.id A) g
  let next := P.pair P.fst step
  let r := N.prec init next
  have hz : F.C.comp r k = init := N.prec_zero init next
  have hs : F.C.comp r t = F.C.comp next r := N.prec_succ init next
  have hp : F.C.comp P.fst r = Q.fst := by
    have l := N.prec_uniq (F.C.id A) (F.C.id A) (F.C.comp P.fst r)
      (by rw [F.C.comp_assoc, hz]; exact P.fst_pair _ _)
      (by rw [F.C.comp_assoc, hs, ← F.C.comp_assoc, F.C.id_comp]; rw [P.fst_pair])
    have rr := N.prec_uniq (F.C.id A) (F.C.id A) Q.fst
      (Q.fst_pair _ _) (by dsimp [t, prodMap]; rw [Q.fst_pair])
    exact l.trans rr.symm
  refine ⟨F.C.comp P.snd r, ?_, ?_⟩
  · rw [F.C.comp_assoc, hz]; exact P.snd_pair _ _
  · rw [F.C.comp_assoc, hs, ← F.C.comp_assoc, P.snd_pair]
    congr 1
    exact P.pair_uniq _ _ _ hp rfl

lemma swappedRec (N : ParamNNO F) (g : F.C.Hom N.obj N.obj)
    (op : F.C.Hom (F.prod N.obj N.obj).obj N.obj) :
    ∃ h : F.C.Hom (F.prod N.obj N.obj).obj N.obj,
      F.C.comp h ((F.prod N.obj N.obj).pair (F.C.id N.obj) (F.C.comp N.zero (F.term.bang N.obj))) = g ∧
      F.C.comp h (prodMap F (F.C.id N.obj) N.succ) =
        F.C.comp op ((F.prod N.obj N.obj).pair h (F.prod N.obj N.obj).fst) := by
  let P := F.prod N.obj N.obj
  obtain ⟨h, hz, hs⟩ := paramRec N g (F.C.comp op (P.pair P.snd P.fst))
  refine ⟨h, hz, ?_⟩
  rw [hs, F.C.comp_assoc, pair_comp, P.snd_pair, P.fst_pair]

lemma arithmetic (N : ParamNNO F) :
    ∃ A : InternalArith F N.obj N.zero N.succ, Nonempty (InternalExp F N.obj N.zero N.succ A) := by
  obtain ⟨mul, mz, ms⟩ := swappedRec N (F.C.comp N.zero (F.term.bang N.obj)) (N.prec (F.C.id N.obj) N.succ)
  let A : InternalArith F N.obj N.zero N.succ :=
    ⟨N.prec (F.C.id N.obj) N.succ, mul, N.prec_zero .., N.prec_succ .., mz, ms⟩
  obtain ⟨e, ez, es⟩ := swappedRec N (F.C.comp (F.C.comp N.succ N.zero) (F.term.bang N.obj)) mul
  exact ⟨A, ⟨⟨e, ez, es⟩⟩⟩

def qa : Option Nat → Option Nat → Option Nat
  | some a, some b => some (a + b)
  | _, _ => none

def qm : Option Nat → Option Nat → Option Nat
  | some a, some b => some (a * b)
  | none, some 0 => some 0
  | _, _ => none

def qmodel : RobinsonQModel where
  Carrier := Option Nat
  zero := some 0
  succ := Option.map Nat.succ
  add := qa
  mul := qm
  q1 := by rintro (_ | n) <;> simp
  q2 := by rintro (_ | n) (_ | m) <;> simp
  q3 := by rintro (_ | (_ | n)) h <;> first | exact ⟨none, rfl⟩ | exact ⟨some n, rfl⟩ | exact (h rfl).elim
  q4 := by rintro (_ | n) <;> simp [qa]
  q5 := by rintro (_ | n) (_ | m) <;> rfl
  q6 := by rintro (_ | n) <;> simp [qm]
  q7 := by rintro (_ | n) (_ | (_ | m)) <;> simp only [Option.map, qm, qa, Nat.mul_succ, Nat.mul_zero, Nat.zero_add]

lemma qpart : ∃ M : RobinsonQModel,
    (¬ ∃ f : M.Carrier → Nat, ∀ x, f (M.succ x) = f x + 1) ∧
    (∃ x : M.Carrier, M.mul M.zero x ≠ M.zero) ∧ Nonempty (CommSemiringCut M) := by
  refine ⟨qmodel, ?_, ⟨none, by change (none : Option Nat) ≠ some 0; decide⟩, ⟨?_⟩⟩
  · rintro ⟨f, hf⟩
    have h : f none = f none + 1 := hf none
    omega
  · refine ⟨fun x => ∃ n : Nat, x = some n, ⟨0,rfl⟩, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
    · rintro _ ⟨a,rfl⟩; exact ⟨a+1,rfl⟩
    · rintro _ _ ⟨a,rfl⟩ ⟨b,rfl⟩; exact ⟨a+b,rfl⟩
    · rintro _ _ ⟨a,rfl⟩ ⟨b,rfl⟩; exact ⟨a*b,rfl⟩
    · rintro _ _ ⟨a,rfl⟩ ⟨b,rfl⟩; exact congrArg some (Nat.add_comm a b)
    · rintro _ _ _ ⟨a,rfl⟩ ⟨b,rfl⟩ ⟨c,rfl⟩; exact congrArg some (Nat.add_assoc a b c)
    · rintro _ ⟨a,rfl⟩; exact congrArg some (Nat.zero_add a)
    · rintro _ _ ⟨a,rfl⟩ ⟨b,rfl⟩; exact congrArg some (Nat.mul_comm a b)
    · rintro _ _ _ ⟨a,rfl⟩ ⟨b,rfl⟩ ⟨c,rfl⟩; exact congrArg some (Nat.mul_assoc a b c)
    · rintro _ ⟨a,rfl⟩; exact congrArg some (Nat.zero_mul a)
    · rintro _ _ _ ⟨a,rfl⟩ ⟨b,rfl⟩ ⟨c,rfl⟩; exact congrArg some (Nat.mul_add a b c)

lemma fold_sum {n : Nat} (v : Fin n → Nat) :
    vecSum v = ∑ i, v i := by
  induction n with
  | zero => simp [vecSum]
  | succ n ih =>
    rw [vecSum, Fin.foldl_succ_last, Fin.sum_univ_castSucc]
    exact congrArg (· + v (Fin.last n)) (ih _)

lemma vsplit {m n : Nat} (v : Fin (m+n) → Nat) :
    vecSum v = vecSum (fun i => v (Fin.castAdd n i)) + vecSum (fun i => v (Fin.natAdd m i)) := by
  simp only [fold_sum, Fin.sum_univ_add]

@[simp] lemma vsone (v : Fin 1 → Nat) : vecSum v = v 0 := by simp [fold_sum]

@[simp] lemma vsjoin {m n : Nat} (a : Fin m → Nat) (b : Fin n → Nat) :
    vecSum (Fin.addCases a b) = vecSum a + vecSum b := by rw [vsplit]; simp

lemma ph_ext {m n : Nat} {f g : PolyHom m n} (h : f.fn = g.fn) : f = g := by
  cases f; cases g; cases h; rfl

def pcid (n : Nat) : PolyHom n n := ⟨id, ⟨1, 1, by simp⟩⟩

def pccomp {m n k : Nat} (g : PolyHom n k) (f : PolyHom m n) : PolyHom m k :=
  ⟨g.fn ∘ f.fn, by
    obtain ⟨C,d,h⟩ := f.polyBound
    obtain ⟨D,e,j⟩ := g.polyBound
    refine ⟨D*(C+1)^e, d*e, fun v => ?_⟩
    calc
      _ ≤ D * (vecSum (f.fn v)+1)^e := j _
      _ ≤ D * ((C+1)*(vecSum v+1)^d)^e := by
        gcongr
        have hp : 0 < (vecSum v+1)^d := by positivity
        nlinarith [h v]
      _ = _ := by rw [mul_pow, pow_mul]; ring⟩

def pc : SmallCat :=
  ⟨Nat, PolyHom, pcid, pccomp, by intros; apply ph_ext; rfl,
    by intros; apply ph_ext; rfl, by intros; apply ph_ext; rfl⟩

def pcPair {m n k : Nat} (f : PolyHom k m) (g : PolyHom k n) : PolyHom k (m+n) :=
  ⟨fun v => Fin.addCases (f.fn v) (g.fn v), by
    obtain ⟨C,d,h⟩ := f.polyBound
    obtain ⟨D,e,j⟩ := g.polyBound
    refine ⟨C+D,d+e, fun v => ?_⟩
    rw [vsjoin, Nat.add_mul]
    exact Nat.add_le_add ((h v).trans (by gcongr <;> omega)) ((j v).trans (by gcongr <;> omega))⟩

def pcProd (m n : Nat) : BinProd pc m n where
  obj := m+n
  fst := ⟨fun v i => v (Fin.castAdd n i), ⟨1,1,fun v => by simp; rw [vsplit v]; omega⟩⟩
  snd := ⟨fun v i => v (Fin.natAdd m i), ⟨1,1,fun v => by simp; rw [vsplit v]; omega⟩⟩
  pair := pcPair
  fst_pair := by intros; apply ph_ext; funext v i; simp [pc, pccomp, pcPair]
  snd_pair := by intros; apply ph_ext; funext v i; simp [pc, pccomp, pcPair]
  pair_uniq := by
    intro X f g h hf hg
    apply ph_ext
    funext v i
    refine Fin.addCases (motive := fun i => h.fn v i = (pcPair f g).fn v i) ?_ ?_ i
    · intro j
      simpa [pc, pccomp, pcPair] using congrFun (congrFun (congrArg PolyHom.fn hf) v) j
    · intro j
      simpa [pc, pccomp, pcPair] using congrFun (congrFun (congrArg PolyHom.fn hg) v) j

def pcat : FinProdCat :=
  ⟨pc, ⟨(0 : Nat), fun _ => ⟨fun _ i => Fin.elim0 i, ⟨0,0,by simp [fold_sum]⟩⟩,
    by intros; apply ph_ext; funext v i; exact Fin.elim0 i⟩, pcProd⟩

def pzero : PolyHom 0 1 := ⟨fun _ _ => 0, ⟨0,0,by simp⟩⟩
def psucc : PolyHom 1 1 := ⟨fun v _ => v 0 + 1, ⟨1,1,by simp⟩⟩
def padd : PolyHom 2 1 := ⟨fun v _ => v 0 + v 1, ⟨1,1,by simp [fold_sum]⟩⟩
def pmul : PolyHom 2 1 := ⟨fun v _ => v 0 * v 1, ⟨1,2,by simp [fold_sum]; intro v; nlinarith⟩⟩

def parith : InternalArith pcat (1 : Nat) pzero psucc where
  add := padd
  mul := pmul
  add_zero := by apply ph_ext; funext v i; have hi : i = 0 := Subsingleton.elim ..; subst i; rfl
  add_succ := by apply ph_ext; funext v i; change v (0 : Fin 2) + (v (1 : Fin 2)+1) = (v (0 : Fin 2)+v (1 : Fin 2))+1; omega
  mul_zero := by apply ph_ext; funext v i; change v 0 * 0 = 0; simp
  mul_succ := by apply ph_ext; funext v i; change v (0 : Fin 2)*(v (1 : Fin 2)+1) = v (0 : Fin 2)*v (1 : Fin 2) + v (0 : Fin 2); ring

abbrev inputs (a b : Nat) : Fin 2 → Nat := fun i => Fin.addCases (fun _ : Fin 1 => a) (fun _ : Fin 1 => b) i

lemma il (a b : Nat) : (fun i : Fin 1 => inputs a b (Fin.castAdd 1 i)) = fun _ => a := by
  funext i; simp

lemma noexp (A : InternalArith pcat (1 : Nat) pzero psucc) : ¬ Nonempty (InternalExp pcat (1 : Nat) pzero psucc A) := by
  rintro ⟨E⟩
  have aa (a b : Nat) : A.add.fn (inputs a b) 0 = a+b := by
    induction b with
    | zero =>
      have h := congrFun (congrFun (congrArg PolyHom.fn A.add_zero) (fun _ => a)) 0
      exact h
    | succ b ih =>
      have h := congrFun (congrFun (congrArg PolyHom.fn A.add_succ) (inputs a b)) 0
      change A.add.fn (fun i => Fin.addCases (fun j : Fin 1 => inputs a b (Fin.castAdd 1 j)) (fun _ : Fin 1 => b+1) i) 0 = A.add.fn (inputs a b) 0+1 at h
      rw [il, ih] at h
      exact h
  have mm (a b : Nat) : A.mul.fn (inputs a b) 0 = a*b := by
    induction b with
    | zero =>
      have h := congrFun (congrFun (congrArg PolyHom.fn A.mul_zero) (fun _ => a)) 0
      exact h
    | succ b ih =>
      have h := congrFun (congrFun (congrArg PolyHom.fn A.mul_succ) (inputs a b)) 0
      have he : A.mul.fn (inputs a b) = fun _ => a*b := by
        funext i; have hi : i = 0 := Subsingleton.elim ..; subst i; exact ih
      change A.mul.fn (fun i => Fin.addCases (fun j : Fin 1 => inputs a b (Fin.castAdd 1 j)) (fun _ : Fin 1 => b+1) i) 0 =
        A.add.fn (fun i => Fin.addCases (A.mul.fn (inputs a b)) (fun j : Fin 1 => inputs a b (Fin.castAdd 1 j)) i) 0 at h
      rw [il, he] at h
      change A.mul.fn (inputs a (b+1)) 0 = A.add.fn (inputs (a*b) a) 0 at h
      rw [aa] at h
      simpa only [Nat.mul_succ] using h
  have ee (a b : Nat) : E.exp.fn (inputs a b) 0 = a^b := by
    induction b with
    | zero =>
      have h := congrFun (congrFun (congrArg PolyHom.fn E.exp_zero) (fun _ => a)) 0
      exact h
    | succ b ih =>
      have h := congrFun (congrFun (congrArg PolyHom.fn E.exp_succ) (inputs a b)) 0
      have he : E.exp.fn (inputs a b) = fun _ => a^b := by
        funext i; have hi : i = 0 := Subsingleton.elim ..; subst i; exact ih
      change E.exp.fn (fun i => Fin.addCases (fun j : Fin 1 => inputs a b (Fin.castAdd 1 j)) (fun _ : Fin 1 => b+1) i) 0 =
        A.mul.fn (fun i => Fin.addCases (E.exp.fn (inputs a b)) (fun j : Fin 1 => inputs a b (Fin.castAdd 1 j)) i) 0 at h
      rw [il, he] at h
      change E.exp.fn (inputs a (b+1)) 0 = A.mul.fn (inputs (a^b) a) 0 at h
      rw [mm] at h
      simpa only [pow_succ] using h
  obtain ⟨C,d,h⟩ := E.exp.polyBound
  let a := C*(d+3)^d+1
  have ha : 0 < a := by dsimp [a]; omega
  have hb := h (inputs a (d+1))
  rw [vsone, ee, pow_succ] at hb
  have hv : vecSum (inputs a (d+1)) = a+(d+1) := by change vecSum (Fin.addCases (fun _ : Fin 1 => a) (fun _ : Fin 1 => d+1)) = _; simp only [vsjoin, vsone]
  change a^d*a ≤ C*(vecSum (n := 2) (inputs a (d+1))+1)^d at hb
  rw [hv] at hb
  have hc : a+(d+1)+1 ≤ (d+3)*a := by nlinarith
  have hd : C*(a+(d+1)+1)^d ≤ C*((d+3)*a)^d := by gcongr
  rw [mul_pow, ← mul_assoc] at hd
  have hf := hb.trans hd
  have hg : C*(d+3)^d < a := by dsimp [a]; omega
  have hh := Nat.mul_lt_mul_of_pos_right hg (show 0 < a^d by positivity)
  rw [mul_comm a] at hh
  nlinarith

lemma fourth : ∃ (F : FinProdCat) (N : F.C.Obj) (z : F.C.Hom F.term.obj N)
    (s : F.C.Hom N N) (A : InternalArith F N z s),
      z ≠ F.C.comp s z ∧ (¬ Nonempty (InternalExp F N z s A)) ∧
      (¬ ∃ (P : ParamNNO F) (hN : P.obj = N), (hN ▸ P.zero) = z ∧ (hN ▸ P.succ) = s) := by
  refine ⟨pcat, (1 : Nat), pzero, psucc, parith, ?_, noexp parith, ?_⟩
  · intro h
    have hh := congrFun (congrFun (congrArg PolyHom.fn h) (fun _ => 0)) 0
    simp [pcat, pc, pccomp, pzero, psucc] at hh
  · rintro ⟨P,hN,hz,hs⟩
    obtain ⟨A,E⟩ := arithmetic P
    cases P
    cases hN
    dsimp at hz hs
    subst_vars
    exact noexp A E

def recval {m : Nat} (g : PolyHom m 1) (f : PolyHom (m+1) 1) (a : Fin m → Nat) : Nat → Nat
  | 0 => g.fn a 0
  | y+1 => f.fn (Fin.addCases a (fun _ => recval g f a y)) 0

lemma recbound {m : Nat} (g : PolyHom m 1) (f : PolyHom (m+1) 1)
    (C d D e : Nat) (hg : ∀ a, vecSum (g.fn a) ≤ C*(vecSum a+1)^d)
    (hf : ∀ a y, f.fn (Fin.addCases a (fun _ => y)) 0 ≤ y+D*(vecSum a+1)^e)
    (a : Fin m → Nat) (y : Nat) : recval g f a y ≤ C*(vecSum a+1)^d+y*(D*(vecSum a+1)^e) := by
  induction y with
  | zero => simpa [recval] using hg a
  | succ y ih => rw [recval]; exact (hf _ _).trans (by nlinarith)

end OMA.P_mo_71386

open OMA.P_mo_71386

set_option maxHeartbeats 1000000 in
theorem OMA.solution : type_of% @OMA.S_mo_71386.main := by
  refine ⟨fun C T N M => ⟨⟨⟨arrow C T N M, arrow C T M N, inverse C T N M, inverse C T M N⟩⟩, uniqueness C T N M⟩,
    fun F N => arithmetic N, qpart, fourth, ?_⟩
  intro m g f hf
  obtain ⟨C,d,hg⟩ := g.polyBound
  obtain ⟨D,e,hf⟩ := hf
  let h : PolyHom (m+1) 1 := ⟨fun v _ => recval g f (fun i => v (Fin.castAdd 1 i)) (v (Fin.natAdd m 0)), by
    refine ⟨C+D,d+e+1, fun v => ?_⟩
    rw [vsone, vsplit v]
    simp only [vsone]
    apply (recbound g f C d D e hg hf _ _).trans
    rw [Nat.add_mul]
    apply Nat.add_le_add
    · gcongr <;> omega
    · rw [pow_succ, ← mul_assoc]
      calc
        _ = D * ((vecSum (fun i => v (Fin.castAdd 1 i))+1)^e * v (Fin.natAdd m 0)) := by ring
        _ ≤ _ := by gcongr <;> omega⟩
  refine ⟨h, ?_, ?_, ?_⟩
  · intro a; simp [h, recval]
  · intro a y; simp [h, recval]
  · intro h' hz hs
    have hh (a : Fin m → Nat) (y : Nat) : h'.fn (Fin.addCases a (fun _ => y)) 0 = recval g f a y := by
      induction y with
      | zero => exact hz a
      | succ y ih =>
        change h'.fn (Fin.addCases a (fun _ => y + 1)) ⟨0, Nat.zero_lt_one⟩ = _
        rw [hs]
        change f.fn (Fin.addCases a (fun _ => h'.fn (Fin.addCases a (fun _ => y)) 0)) 0 = _
        rw [ih, recval]
    funext v i
    have hi : i = 0 := Subsingleton.elim ..; subst i
    convert hh (fun j => v (Fin.castAdd 1 j)) (v (Fin.natAdd m 0)) using 2
    funext j
    refine Fin.addCases (motive := fun j => v j = Fin.addCases (fun j => v (Fin.castAdd 1 j)) (fun _ => v (Fin.natAdd m 0)) j) ?_ ?_ j
    · intro k; simp
    · intro k; have hk : k = 0 := Subsingleton.elim ..; subst k; simp
