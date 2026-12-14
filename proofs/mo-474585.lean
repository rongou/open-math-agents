import OMAStatements.S_mo_474585

-- Credit: @AgenticEdge-CA

/- A negative answer by effective separation.
For one fixed vocabulary we build two families of structures over marked
finite orders. An induced embedding chooses an answer for each question
in a finite constraint problem. Every violated constraint makes the hidden
answers visible through extra relations. On nonhalting inputs this gives a
hereditary sentence separating the two families, since deleting the last
violation while retaining full coverage would solve the constraint problem.
On halting inputs the embeddings exist for all sufficiently large orders.
The eventual truth of an arbitrary sentence on either family is computable
by a back-and-forth argument. A computable set of representatives would
therefore enumerate the complement of the halting set. -/
open OMA.S_mo_474585
open Nat.Partrec (Code)
open Nat.Partrec.Code

namespace FiniteProbe

variable {k : ℕ} {ar : Fin k → ℕ}

-- An effective test on codes, using a positive instance and a negative one.
def Basis (ar : Fin k → ℕ) :=
  ∃ Φ : Set (Fml k ar),
    ComputablePred (fun n : ℕ => ∃ φ ∈ Φ, φ.code = n) ∧
    (∀ φ ∈ Φ, φ.IsSentence ∧ φ.PreservedFin) ∧
    (∀ φ : Fml k ar, φ.IsSentence → φ.PreservedFin → ∃ ψ ∈ Φ, φ.EquivFin ψ)

theorem searchRE {p : ℕ → Prop} (hp : ComputablePred p)
    {t : Code × ℕ → Bool} (ht : Computable t) :
    REPred fun c : Code => ∃ n, p n ∧ t (c,n) = true := by
  obtain ⟨f, hf, rfl⟩ := ComputablePred.computable_iff.mp hp
  let g (c : Code) (n : ℕ) : Option ℕ :=
    cond (f n && t (c,n)) (some 0) none
  have hg : Computable₂ g :=
    (Primrec.and.to_comp.comp (hf.comp Computable.snd) ht).cond
      (Computable.const _) (Computable.const _)
  apply (Partrec.rfindOpt hg).dom_re.of_eq
  intro c
  rw [Nat.rfindOpt_dom]
  apply exists_congr
  intro n
  cases e : f n <;> cases d : t (c,n) <;> simp [g, e, d]

theorem obstruction (h : Basis ar)
    (t : Code × ℕ → Bool) (ht : Computable t)
    (sound : ∀ c (φ : Fml k ar), φ.IsSentence → φ.PreservedFin →
      t (c, φ.code) = true → ¬ (eval c 0).Dom)
    (complete : ∀ c, ¬ (eval c 0).Dom →
      ∃ φ : Fml k ar, φ.IsSentence ∧ φ.PreservedFin ∧
        ∀ ψ, ψ.IsSentence → φ.EquivFin ψ → t (c, ψ.code) = true) : False := by
  obtain ⟨Φ, hc, hs, he⟩ := h
  apply ComputablePred.halting_problem_not_re 0
  apply (searchRE hc ht).of_eq
  intro c
  constructor
  · rintro ⟨_, ⟨φ, hφ, rfl⟩, htφ⟩
    exact sound c φ (hs φ hφ).1 (hs φ hφ).2 htφ
  · intro hn
    obtain ⟨φ, hφ, hp, hit⟩ := complete c hn
    obtain ⟨ψ, hψ, eq⟩ := he φ hφ hp
    exact ⟨_, ⟨ψ, hψ, rfl⟩, hit ψ (hs ψ hψ).1 eq⟩

-- Use a fixed ambient data type for the elements of all finite tests.
variable {X : Type} [Primcodable X] [Inhabited X] [DecidableEq X]

structure Family (X : Type) [Primcodable X] [Inhabited X] where
  dom : ℕ → List X
  atom : ℕ × ℕ × List X → Bool
  hdom : Primrec dom
  hatom : Primrec atom
  base : ∀ n, default ∈ dom n

abbrev State (X : Type) := ℕ × ℕ × List X

def calls (F : Family X) (s : State X) : List (State X) :=
  let p := s.2.1.unpair
  if p.1 = 3 then [(s.1,p.2.unpair.1,s.2.2), (s.1,p.2.unpair.2,s.2.2)]
  else if p.1 = 4 then (F.dom s.1).map fun a => (s.1,p.2,a :: s.2.2)
  else []

def step (F : Family X) (s : State X) (l : List Bool) : Bool :=
  let p := s.2.1.unpair
  let q := p.2.unpair
  if p.1 = 1 then decide (s.2.2.getD q.1 default = s.2.2.getD q.2 default)
  else if p.1 = 2 then
    F.atom (s.1,q.1, ((Encodable.decode (α := List ℕ) q.2).getD []).map
      fun i => s.2.2.getD i default)
  else if p.1 = 3 then !l.getD 0 false || l.getD 1 false
  else if p.1 = 4 then l.foldr (· && ·) true
  else false

def run (F : Family X) : ℕ → State X → Bool
  | 0, _ => false
  | n+1, s => step F s ((calls F s).map (run F n))

omit [DecidableEq X] in
theorem calls_prim (F : Family X) : Primrec (calls F) := by
  open Primrec in
    have p : Primrec fun s : State X => s.2.1.unpair := unpair.comp (fst.comp snd)
    have q := unpair.comp (snd.comp p)
    have e : Primrec fun s : State X => s.2.2 := snd.comp snd
    exact ite (Primrec.eq.comp (fst.comp p) (const 3))
      (list_cons.comp (fst.pair ((fst.comp q).pair e))
        (list_cons.comp (fst.pair ((snd.comp q).pair e)) (const [])))
      (ite (Primrec.eq.comp (fst.comp p) (const 4))
        (list_map (F.hdom.comp fst) (Primrec.to₂ ((fst.comp fst).pair
          (((snd.comp p).comp fst).pair (list_cons.comp snd (e.comp fst)))))) (const []))

open Primrec in
theorem step_prim (F : Family X) : Primrec₂ (step F) := by
  have p : Primrec fun s : State X × List Bool => s.1.2.1.unpair :=
    unpair.comp (fst.comp (snd.comp fst))
  have q := unpair.comp (snd.comp p)
  have e : Primrec fun s : State X × List Bool => s.1.2.2 := snd.comp (snd.comp fst)
  have get := list_getD (default : X)
  have dec : Primrec fun s : State X × List Bool =>
      (Encodable.decode (α := List ℕ) s.1.2.1.unpair.2.unpair.2).getD [] :=
    option_getD.comp (Primrec.decode.comp (snd.comp q)) (const [])
  exact Primrec₂.mk (ite (Primrec.eq.comp (fst.comp p) (const 1))
    (Primrec.eq.decide.comp (get.comp e (fst.comp q)) (get.comp e (snd.comp q)))
    (ite (Primrec.eq.comp (fst.comp p) (const 2))
      (F.hatom.comp ((fst.comp fst).pair ((fst.comp q).pair
        (list_map dec (get.comp (e.comp fst) snd).to₂))))
      (ite (Primrec.eq.comp (fst.comp p) (const 3))
        (Primrec.or.comp (Primrec.not.comp ((list_getD false).comp snd (const 0)))
          ((list_getD false).comp snd (const 1)))
        (ite (Primrec.eq.comp (fst.comp p) (const 4))
          (list_foldr snd (const true) (Primrec.and.comp (fst.comp snd) (snd.comp snd)).to₂)
          (const false)))))

open Primrec in
theorem run_prim (F : Family X) : Primrec₂ (run F) := by
  let deps (s : ℕ × State X) := if s.1 = 0 then []
    else (calls F s.2).map (fun t => (s.1.pred,t))
  let combine (s : ℕ × State X) (l : List Bool) :=
    some (if s.1 = 0 then false else step F s.2 l)
  have hd : Primrec deps := ite (Primrec.eq.comp fst (const 0)) (const [])
    (list_map ((calls_prim F).comp snd) (((pred.comp (fst.comp fst)).pair snd).to₂))
  have hc : Primrec₂ combine := Primrec₂.mk (option_some.comp
    (ite (Primrec.eq.comp (fst.comp fst) (const 0)) (const false)
      ((step_prim F).comp (snd.comp fst) snd)))
  apply Primrec.nat_omega_rec' (fun s : ℕ × State X => run F s.1 s.2) fst hd hc
  · rintro ⟨n,s⟩ t h
    cases n with
    | zero => simp [deps] at h
    | succ n =>
      simp [deps] at h
      obtain ⟨u,v,w,_,rfl⟩ := h
      exact Nat.lt_succ_self _
  · rintro ⟨n,s⟩
    cases n <;> simp [combine, run, deps, List.map_map, Function.comp_def]

theorem every {Y : Type} (g : Y → Bool) (l : List Y) :
    (l.map g).foldr (· && ·) true = true ↔ ∀ a ∈ l, g a = true := by
  induction l <;> simp [*]

structure Shows (F : Family X) (n : ℕ) {M : Type} (I : Interp ar M) where
  emb : M → X
  inj : Function.Injective emb
  onto : ∀ a, a ∈ F.dom n ↔ ∃ b, emb b = a
  atom : ∀ r v, F.atom (n,r.val,List.ofFn (emb ∘ v)) = true ↔ I r v

theorem run_correct (F : Family X) (n : ℕ) {M : Type} (I : Interp ar M)
    (R : Shows F n I) (φ : Fml k ar) (e : ℕ → M) (l : List X)
    (hl : ∀ i, l.getD i default = R.emb (e i)) (b : ℕ) (hb : φ.code < b) :
    run F b (n, φ.code, l) = true ↔ φ.Sat I e := by
  change ∀ i, l[i]?.getD default = R.emb (e i) at hl
  induction φ generalizing e l b with
  | fls => cases b with
    | zero => omega
    | succ b => simp [run, step, Fml.code, Fml.Sat]
  | eq i j =>
    cases b with
    | zero => omega
    | succ b =>
      simp only [run, step, Fml.code, Nat.unpair_pair, if_true, Fml.Sat, decide_eq_true_eq]
      change l[i]?.getD default = l[j]?.getD default ↔ e i = e j
      rw [hl, hl, R.inj.eq_iff]
  | rel r v =>
    cases b with
    | zero => omega
    | succ b =>
      simp [run, step, Fml.code, Fml.Sat, List.map_ofFn, Function.comp_def, hl]
      exact R.atom r (e ∘ v)
  | imp φ ψ ih jh =>
    cases b with
    | zero => omega
    | succ b =>
      have := Nat.add_le_pair 3 (Nat.pair φ.code ψ.code)
      have := Nat.add_le_pair φ.code ψ.code
      simp only [Fml.code] at hb
      have hi := ih e l b (by omega) hl
      have hj := jh e l b (by omega) hl
      simp [run, step, calls, Fml.code, Fml.Sat, List.getD]
      cases h : run F b (n,φ.code,l) <;> simp_all
  | all φ ih =>
    cases b with
    | zero => omega
    | succ b =>
      have := Nat.add_le_pair 4 φ.code
      simp only [Fml.code] at hb
      have hi (x : M) := ih (fun i => Nat.casesOn i x e) (R.emb x :: l) b (by omega)
        (by intro i; cases i with
            | zero => rfl
            | succ i => exact hl i)
      simp only [run, step, calls, Fml.code, Nat.unpair_pair, Fml.Sat]
      simp [List.map_map, every, R.onto, Function.comp_def, hi]

def sample (F : Family X) (p : ℕ × ℕ) : Bool :=
  run F (p.2 + 1) (p.1,p.2,[])

theorem sample_prim (F : Family X) : Primrec (sample F) :=
  (run_prim F).comp (Primrec.succ.comp Primrec.snd)
    (Primrec.fst.pair (Primrec.snd.pair (Primrec.const [])))

theorem irrelevant {M : Type} (I : Interp ar M) (φ : Fml k ar) (d : ℕ)
    (h : φ.FreeBelow d) (e f : ℕ → M) (he : ∀ i < d, e i = f i) :
    φ.Sat I e ↔ φ.Sat I f := by
  induction φ generalizing d e f with
  | fls => rfl
  | eq i j => simp only [Fml.Sat, he i h.1, he j h.2]
  | rel r v =>
    simp only [Fml.Sat]
    exact iff_of_eq (congrArg (I r) (funext fun a => he _ (h a)))
  | imp a b ia ib => exact imp_congr (ia d h.1 e f he) (ib d h.2 e f he)
  | all a ia =>
    apply forall_congr'
    intro x
    apply ia (d+1) h
    intro i hi
    cases i with
    | zero => rfl
    | succ i => exact he i (by omega)

theorem sample_correct (F : Family X) (n : ℕ) {M : Type} (I : Interp ar M)
    (R : Shows F n I) (φ : Fml k ar) (hs : φ.IsSentence) :
    sample F (n, φ.code) = true ↔ φ.Models I := by
  obtain ⟨x,hx⟩ := (R.onto default).mp (F.base n)
  rw [sample, run_correct F n I R φ (fun _ => x) [] (by simp [List.getD,hx]) _ (by omega)]
  exact ⟨fun h e => (irrelevant I φ 0 hs _ e (by simp)).mp h, fun h => h _⟩

structure Probe (ar : Fin k → ℕ) where
  carrier : ℕ → ℕ → Type
  fin : ∀ m n, Finite (carrier m n)
  inhabited : ∀ m n, Nonempty (carrier m n)
  interp : ∀ m n, Interp ar (carrier m n)
  test : Code × ℕ → Bool
  computable : Computable test
  stable : ∀ c (φ : Fml k ar), φ.IsSentence →
    ∃ b, ∀ n ≥ b, test (c,φ.code) = true ↔ φ.Models (interp (Encodable.encode c) n)

def Fits (A B : Probe ar) (m n : ℕ) :=
  ∃ f : A.carrier m n → B.carrier m n, Function.Injective f ∧
    ∀ r v, A.interp m n r v ↔ B.interp m n r (f ∘ v)

def Separates (A B : Probe ar) (m : ℕ) :=
  ∃ φ : Fml k ar, φ.IsSentence ∧ φ.PreservedFin ∧
    ∀ n, φ.Models (B.interp m n) ∧ ¬ φ.Models (A.interp m n)

theorem noBasis (A B : Probe ar)
    (pos : ∀ c, (eval c 0).Dom → ∃ b, ∀ n ≥ b, Fits A B (Encodable.encode c) n)
    (neg : ∀ c, ¬ (eval c 0).Dom → Separates A B (Encodable.encode c)) :
    ¬ Basis ar := by
  intro h
  apply obstruction h (fun p => B.test p && !A.test p)
    (Primrec.and.to_comp.comp B.computable (Primrec.not.to_comp.comp A.computable))
  · intro c φ hs hp ht hh
    obtain ⟨a,ha⟩ := A.stable c φ hs
    obtain ⟨b,hb⟩ := B.stable c φ hs
    obtain ⟨d,hd⟩ := pos c hh
    let n := a+b+d
    obtain ⟨f,hf,he⟩ := hd n (by unfold n; omega)
    have := A.fin (Encodable.encode c) n
    have := B.fin (Encodable.encode c) n
    have := A.inhabited (Encodable.encode c) n
    have := B.inhabited (Encodable.encode c) n
    simp only [Bool.and_eq_true, Bool.not_eq_true'] at ht
    have hB := (hb n (by unfold n; omega)).mp ht.1
    have hA := (ha n (by unfold n; omega)).mpr (hp _ _ _ _ f hf he hB)
    simp [hA] at ht
  · intro c hh
    obtain ⟨φ,hs,hp,hφ⟩ := neg c hh
    refine ⟨φ,hs,hp,?_⟩
    intro ψ hψ eq
    obtain ⟨a,ha⟩ := A.stable c ψ hψ
    obtain ⟨b,hb⟩ := B.stable c ψ hψ
    have := A.fin (Encodable.encode c) a
    have := B.fin (Encodable.encode c) b
    have := A.inhabited (Encodable.encode c) a
    have := B.inhabited (Encodable.encode c) b
    have yes := (hb b le_rfl).mpr ((eq _ _).mp (hφ b).1)
    have no : A.test (c, ψ.code) ≠ true := fun h =>
      (hφ a).2 ((eq _ _).mpr ((ha a le_rfl).mp h))
    simp [yes, no]

-- A correspondence between two orders, with exact short distances.
def Close (d : ℕ) (R : ℕ → ℕ → Prop) :=
  ∀ ⦃a b x y⦄, R a b → R x y →
    a+y = x+b ∨ (a+d ≤ x ∧ b+d ≤ y) ∨ (x+d ≤ a ∧ y+d ≤ b)

variable {R : ℕ → ℕ → Prop} {d : ℕ}

theorem Close.weaken {e : ℕ} (h : Close d R) (le : e ≤ d) : Close e R := by
  intro _ _ _ _ ha hb
  have := h ha hb
  omega

theorem Close.flip (h : Close d R) : Close d (fun x y => R y x) := by
  intro _ _ _ _ ha hb
  have := h ha hb
  omega

theorem Close.order (h : Close 2 R) {a b x y : ℕ} (ha : R a b) (hx : R x y) :
    (a = x ↔ b = y) ∧ (a < x ↔ b < y) ∧ (a+1 = x ↔ b+1 = y) := by
  have := h ha hx
  omega

theorem extendOne (h : Close (d+d) R) (z : R 0 0) {n m : ℕ} (u : R n m)
    (x : ℕ) (hx : x ≤ n) :
    ∃ y ≤ m, ∃ S, Close d S ∧ (∀ a b, R a b → S a b) ∧ S x y := by
  classical
  let L (y : ℕ) := ∀ a b, R a b →
    x+d ≤ a ∨ (a+d ≤ x ∧ b+d ≤ y) ∨ x+b ≤ a+y
  have hl : L m := by
    intro a b hab
    have := h hab u
    omega
  have ex : ∃ y, L y := ⟨m,hl⟩
  let y := Nat.find ex
  have up (a b : ℕ) (ha : R a b) :
      a+d ≤ x ∨ (x+d ≤ a ∧ y+d ≤ b) ∨ a+y ≤ x+b := by
    by_cases lt : a+d ≤ x
    · exact Or.inl lt
    have hz := h z ha
    by_cases lo : x+d ≤ a
    · have low : L (b-d) := by
        intro i j hij
        have := h hij ha
        omega
      have : y ≤ b-d := Nat.find_min' ex low
      omega
    · have low : L (x+b-a) := by
        intro i j hij
        have := h hij ha
        omega
      have : y ≤ x+b-a := Nat.find_min' ex low
      omega
  have step' (a b : ℕ) (ha : R a b) :
      a+y = x+b ∨ (a+d ≤ x ∧ b+d ≤ y) ∨ (x+d ≤ a ∧ y+d ≤ b) := by
    have hi := up a b ha
    have ll : x+d ≤ a ∨ (a+d ≤ x ∧ b+d ≤ y) ∨ x+b ≤ a+y :=
      Nat.find_spec ex a b ha
    omega
  refine ⟨y,Nat.find_min' ex hl,fun a b => R a b ∨ a=x ∧ b=y,?_,
    fun _ _ ha => Or.inl ha, Or.inr ⟨rfl,rfl⟩⟩
  rintro a b i j (ha|⟨rfl,rfl⟩) (hi|⟨rfl,rfl⟩)
  · exact h.weaken (by omega : d ≤ d+d) ha hi
  · exact step' a b ha
  · have := step' i j hi
    omega
  · omega

def radius (s : ℕ) := 2 ^ (s+1)

theorem rad_mono {a b : ℕ} (le : a ≤ b) : radius a ≤ radius b :=
  Nat.pow_le_pow_right (by decide) (by omega)

theorem rad_two (a : ℕ) : 2 ≤ radius a := rad_mono (Nat.zero_le a)

theorem extendTuple {n m t w : ℕ} (h : Close (radius (t+w)) R)
    (z : R 0 0) (u : R n m) (x : Fin w → ℕ) (hx : ∀ i, x i ≤ n) :
    ∃ y : Fin w → ℕ, (∀ i, y i ≤ m) ∧ ∃ S, Close (radius t) S ∧
      (∀ a b, R a b → S a b) ∧ ∀ i, S (x i) (y i) := by
  induction w generalizing R with
  | zero => exact ⟨Fin.elim0,fun i => Fin.elim0 i,R,h,fun _ _ hr => hr,fun i => Fin.elim0 i⟩
  | succ w ih =>
    have he : radius (t+(w+1)) = radius (t+w) + radius (t+w) := by
      unfold radius
      rw [pow_succ 2 (t+(w+1)), mul_two, Nat.add_assoc t w 1]
    rw [he] at h
    obtain ⟨y,hy,S,hs,inc,hy'⟩ := extendOne h z u (x 0) (hx 0)
    obtain ⟨ys,hys,T,ht,inc',hys'⟩ := ih hs (inc _ _ z) (inc _ _ u)
      (fun i => x i.succ) (fun i => hx i.succ)
    refine ⟨Fin.cons y ys,?_,T,ht,fun a b ha => inc' _ _ (inc _ _ ha),?_⟩
    · intro i
      cases i using Fin.cases
      · exact hy
      · exact hys _
    · intro i
      cases i using Fin.cases
      · exact inc' _ _ hy'
      · exact hys' _

abbrev Box (w n : ℕ) := {x : Fin w → ℕ // ∀ i, x i ≤ n}

def RelBox {w n m : ℕ} (S : ℕ → ℕ → Prop) (x : Box w n) (y : Box w m) :=
  ∀ i, S (x.val i) (y.val i)

variable {w n m a : ℕ}

theorem forth {b : ℕ} (h : Close (radius (b+w)) R) (z : R 0 0) (u : R n m)
    (x : Box w n) : ∃ y : Box w m, ∃ S, Close (radius b) S ∧
      (∀ i j, R i j → S i j) ∧ RelBox S x y := by
  obtain ⟨y,hy,S,hs,hi,he⟩ := extendTuple h z u x.val x.property
  exact ⟨⟨y,hy⟩,S,hs,hi,he⟩

def Uniform (a : ℕ) (I : Interp ar (Box w n)) (J : Interp ar (Box w m)) :=
  ∀ S, Close 2 S → S 0 0 → S a a → S n m →
    ∀ r v t, (∀ i, RelBox S (v i) (t i)) → (I r v ↔ J r t)

theorem Uniform.flip {I : Interp ar (Box w n)} {J : Interp ar (Box w m)}
    (h : Uniform a I J) : Uniform a J I := by
  intro S hs hz ha hu r v t ht
  exact (h _ hs.flip hz ha hu r t v ht).symm

theorem transfer (φ : Fml k ar) :
    ∀ {n m : ℕ} {I : Interp ar (Box w n)} {J : Interp ar (Box w m)},
    Uniform a I J → ∀ S, Close (radius (φ.code*w)) S → S 0 0 → S a a → S n m →
    ∀ (e : ℕ → Box w n) (f : ℕ → Box w m), (∀ i, RelBox S (e i) (f i)) →
      (φ.Sat I e ↔ φ.Sat J f) := by
  induction φ with
  | fls => intros; rfl
  | eq i j =>
    intro n m I J _ S hs _ _ _ e f h
    have eqs (t : Fin w) := ((hs.weaken (rad_two _)).order (h i t) (h j t)).1
    simp only [Fml.Sat, Subtype.ext_iff, funext_iff, eqs]
  | rel r v =>
    intro n m I J h S hs hz ha hu e f he
    exact h S (hs.weaken (rad_two _)) hz ha hu r _ _ fun i => he (v i)
  | imp φ ψ ih jh =>
    intro n m I J h S hs hz ha hu e f he
    have h1 := Nat.add_le_pair 3 (Nat.pair φ.code ψ.code)
    have h2 := Nat.add_le_pair φ.code ψ.code
    simp only [Fml.code] at hs
    exact imp_congr (ih h S (hs.weaken (rad_mono (Nat.mul_le_mul_right w (by omega)))) hz ha hu e f he)
      (jh h S (hs.weaken (rad_mono (Nat.mul_le_mul_right w (by omega)))) hz ha hu e f he)
  | all φ ih =>
    have bound : radius (φ.code*w+w) ≤ radius ((Fml.all φ).code*w) := by
      rw [← Nat.succ_mul]
      apply rad_mono
      apply Nat.mul_le_mul_right
      simp only [Fml.code]
      have := Nat.add_le_pair 4 φ.code
      omega
    have dir {p q : ℕ} {U : Interp ar (Box w p)} {V : Interp ar (Box w q)}
        (h : Uniform a U V) {S} (hs : Close (radius ((Fml.all φ).code*w)) S)
        (hz : S 0 0) (ha : S a a) (hu : S p q)
        (e : ℕ → Box w p) (f : ℕ → Box w q) (he : ∀ i, RelBox S (e i) (f i)) :
        (Fml.all φ).Sat V f → (Fml.all φ).Sat U e := by
      intro hv x
      obtain ⟨y,T,ht,inc,hy⟩ := forth (hs.weaken bound) hz hu x
      apply (ih h T ht (inc _ _ hz) (inc _ _ ha) (inc _ _ hu)
        (fun i => Nat.casesOn i x e) (fun i => Nat.casesOn i y f) ?_).mpr (hv y)
      intro i
      cases i with
      | zero => exact hy
      | succ i => exact fun j => inc _ _ (he i j)
    intro n m I J h S hs hz ha hu e f he
    exact ⟨dir h.flip hs.flip hz ha hu f e he, dir h hs hz ha hu e f he⟩

def zeroBox (w n : ℕ) : Box w n := ⟨fun _ => 0, fun _ => Nat.zero_le n⟩

theorem stableModels {I : Interp ar (Box w n)} {J : Interp ar (Box w m)}
    (h : Uniform a I J) (φ : Fml k ar) (hc : φ.IsSentence)
    (hn : a + radius (φ.code*w) ≤ n) (hm : a + radius (φ.code*w) ≤ m) :
    φ.Models I ↔ φ.Models J := by
  let S (i j : ℕ) := (i=j ∧ i ≤ a) ∨ (i=n ∧ j=m)
  have hs : Close (radius (φ.code*w)) S := by
    unfold Close S
    intros
    omega
  have z : S 0 0 := Or.inl ⟨rfl,Nat.zero_le a⟩
  have e := transfer φ h S hs z (Or.inl ⟨rfl,le_rfl⟩) (Or.inr ⟨rfl,rfl⟩)
    (fun _ => zeroBox w n) (fun _ => zeroBox w m) (fun _ _ => z)
  exact ⟨fun hi f => (irrelevant J φ 0 hc _ f (by simp)).mp (e.mp (hi _)),
    fun hj f => (irrelevant I φ 0 hc _ f (by simp)).mp (e.mpr (hj _))⟩

-- A Boolean function determined by finitely many effective tests is effective.
theorem finiteTests {Y J : Type} [Primcodable Y] [Finite J] (p : J → Y → Prop)
    (hp : ∀ i, PrimrecPred (p i)) (q : Y → Prop)
    (hq : ∀ x y, (∀ i, p i x ↔ p i y) → (q x ↔ q y)) : PrimrecPred q := by
  classical
  have aux (s : Finset J) (f : Y → Prop)
      (h : ∀ x y, (∀ i ∈ s, p i x ↔ p i y) → (f x ↔ f y)) : PrimrecPred f := by
    induction s using Finset.induction_on generalizing f with
    | empty =>
      by_cases e : ∃ x, f x
      · obtain ⟨x,hx⟩ := e
        have t : PrimrecPred (fun _ : Y => True) := ⟨inferInstance,Primrec.const true⟩
        exact t.of_eq fun y => iff_of_true trivial ((h x y (by simp)).mp hx)
      · have t : PrimrecPred (fun _ : Y => False) := ⟨inferInstance,Primrec.const false⟩
        exact t.of_eq fun y => iff_of_false id (fun hy => e ⟨y,hy⟩)
    | @insert i s _ ih =>
      let g (b : Prop) (x : Y) := ∃ y, (p i y ↔ b) ∧ (∀ j ∈ s, p j x ↔ p j y) ∧ f y
      have hg (b : Prop) : PrimrecPred (g b) := by
        apply ih
        intro x y e
        exact exists_congr fun z => and_congr_right fun _ => and_congr_left fun _ =>
          forall_congr' fun j => forall_congr' fun hj => iff_congr (e j hj) Iff.rfl
      apply ((hp i).and (hg True) |>.or ((hp i).not.and (hg False))).of_eq
      intro x
      constructor
      · rintro (⟨hi,y,hb,hy,hf⟩ | ⟨hi,y,hb,hy,hf⟩) <;>
          apply (h x y ?_).mpr hf <;> intro j hj <;>
          rcases Finset.mem_insert.mp hj with rfl|hm
        · tauto
        · exact hy _ hm
        · tauto
        · exact hy _ hm
      · intro hx
        by_cases hi : p i x
        · exact Or.inl ⟨hi,x,iff_true_intro hi,fun _ _ => Iff.rfl,hx⟩
        · exact Or.inr ⟨hi,x,iff_false_intro hi,fun _ _ => Iff.rfl,hx⟩
  let := Fintype.ofFinite J
  exact aux Finset.univ q fun x y h => hq x y fun i => h i (Finset.mem_univ i)

theorem localTest {Y J : Type} [Primcodable Y] [Finite J] (f : J → Y → ℕ)
    (hf : ∀ i, Primrec (f i)) (q : Y → Prop)
    (hq : ∀ x y S, Close 2 S → (∀ i, S (f i x) (f i y)) → (q x ↔ q y)) :
    PrimrecPred q := by
  let p (i : J × J) (x : Y) := f i.1 x + 2 ≤ f i.2 x
  let r (i : J × J) (x : Y) := f i.1 x ≤ f i.2 x
  have hp (i) : PrimrecPred (p i) :=
    Primrec.nat_le.comp (Primrec.nat_add.comp (hf _) (Primrec.const 2)) (hf _)
  have hr (i) : PrimrecPred (r i) := Primrec.nat_le.comp (hf _) (hf _)
  apply finiteTests (Sum.elim p r) (by rintro (i|i); exact hp i; exact hr i)
  intro x y h
  apply hq x y (fun a b => ∃ i, a = f i x ∧ b = f i y) _ (fun i => ⟨i,rfl,rfl⟩)
  rintro _ _ _ _ ⟨i,rfl,rfl⟩ ⟨j,rfl,rfl⟩
  have a := h (.inl (i,j))
  have b := h (.inl (j,i))
  have c := h (.inr (i,j))
  have d := h (.inr (j,i))
  simp only [Sum.elim_inl, Sum.elim_inr, p, r] at *
  omega

def grid : ∀ w : ℕ, ℕ → List (Fin w → ℕ)
  | 0, _ => [fun _ => 0]
  | w+1, n => (List.range (n+1)).flatMap fun i =>
    (grid w n).map fun v => Fin.cons i v

theorem grid_mem (x : Fin w → ℕ) : x ∈ grid w n ↔ ∀ i, x i ≤ n := by
  induction w with
  | zero =>
    simp only [grid, List.mem_singleton]
    exact iff_of_true (funext fun i => Fin.elim0 i) (fun i => Fin.elim0 i)
  | succ w ih =>
    simp only [grid, List.mem_flatMap, List.mem_range, List.mem_map, ih]
    constructor
    · rintro ⟨i,hi,v,hv,rfl⟩ j
      cases j using Fin.cases
      · exact Nat.le_of_lt_succ hi
      · exact hv _
    · intro h
      refine ⟨x 0,Nat.lt_succ_of_le (h 0),fun i => x i.succ,fun i => h i.succ,?_⟩
      funext i
      cases i using Fin.cases <;> rfl

open Primrec in
theorem grid_prim (w : ℕ) : Primrec (grid w) := by
  induction w with
  | zero => exact const _
  | succ w ih =>
    have hc : Primrec₂ (fun (i : ℕ) (v : Fin w → ℕ) => (Fin.cons i v : Fin (w+1) → ℕ)) := by
      apply Primrec₂.mk
      apply fin_curry.mpr
      apply Primrec₂.swap
      apply fin_curry₁.mpr
      intro i
      cases i using Fin.cases with
      | zero => exact fst
      | succ i =>
        change Primrec fun p : ℕ × (Fin w → ℕ) => p.2 i
        exact fin_app.comp snd (const i)
    exact list_flatMap (list_range.comp Primrec.succ)
      (list_map (ih.comp fst) (hc.comp (snd.comp fst) snd).to₂).to₂

-- Every relation can be padded to arity four.
abbrev Quad (k : ℕ) := fun _ : Fin k => 4
abbrev Data4 (w : ℕ) := Fin 4 → Fin w → ℕ

structure Schema (k w : ℕ) where
  holds : Fin k → ℕ → ℕ → Data4 w → Prop
  localize : ∀ r a b n m x y S, Close 2 S → S 0 0 → S a b → S n m →
    (∀ i j, S (x i j) (y i j)) → (holds r a n x ↔ holds r b m y)

def Schema.model (P : Schema k w) (a n : ℕ) : Interp (Quad k) (Box w n) :=
  fun r v => P.holds r a n (fun i => (v i).val)

theorem Schema.uniform (P : Schema k w) (a n m : ℕ) :
    Uniform a (P.model a n) (P.model a m) :=
  fun S hs hz ha hu r _ _ ht => P.localize r a a n m _ _ S hs hz ha hu ht

abbrev Raw (w : ℕ) := ℕ × ℕ × List (Fin w → ℕ)

def readAt (s : Raw w) (i : Fin 4) (j : Fin w) :=
  (s.2.2.getD i.val default) j

def member (P : Schema k w) (s : Raw w) : Prop :=
  ∃ r, s.2.1 = r.val ∧ P.holds r s.1.unpair.1 s.1.unpair.2 (readAt s)

open Primrec in
theorem member_prim (P : Schema k w) : PrimrecPred (member P) := by
  let f : (Fin 3 ⊕ Fin 4 × Fin w) → Raw w → ℕ :=
    Sum.elim (fun i s => if i.val = 0 then 0 else if i.val = 1 then s.1.unpair.1
      else s.1.unpair.2) (fun p s => readAt s p.1 p.2)
  have hf (i) : Primrec (f i) := by
    cases i with
    | inl i =>
      simp only [f, Sum.elim_inl]
      split_ifs
      · exact const _
      · exact fst.comp (unpair.comp fst)
      · exact snd.comp (unpair.comp fst)
    | inr p =>
      exact fin_app.comp ((list_getD default).comp (snd.comp snd) (const p.1.val)) (const p.2)
  let g (r : Fin k) (s : Raw w) := P.holds r s.1.unpair.1 s.1.unpair.2 (readAt s)
  have hg (r) : PrimrecPred (g r) := by
    apply localTest f hf
    intro x y S hs he
    exact P.localize _ _ _ _ _ _ _ S hs (he (.inl 0)) (he (.inl 1)) (he (.inl 2))
      (fun i j => he (.inr (i,j)))
  let p (r : Fin k) (s : Raw w) := s.2.1 = r.val ∧ g r s
  have hp (r) : PrimrecPred (p r) :=
    (Primrec.eq.comp (fst.comp snd) (const r.val)).and (hg r)
  exact finiteTests p hp _ (fun x y h => exists_congr h)

noncomputable def Schema.family (P : Schema k w) : Family (Fin w → ℕ) := by
  classical
  exact ⟨fun n => grid w n.unpair.2, fun s => decide (member P s),
    (grid_prim w).comp (Primrec.snd.comp Primrec.unpair), (member_prim P).decide,
    fun n => grid_mem _ |>.mpr fun _ => Nat.zero_le _⟩

noncomputable def Schema.shows (P : Schema k w) (a n : ℕ) :
    Shows P.family (Nat.pair a n) (P.model a n) where
  emb := Subtype.val
  inj := Subtype.val_injective
  onto := by
    intro x
    change x ∈ grid w (Nat.pair a n).unpair.2 ↔ _
    rw [Nat.unpair_pair, grid_mem]
    exact ⟨fun h => ⟨⟨x,h⟩,rfl⟩,by rintro ⟨y,rfl⟩; exact y.property⟩
  atom := by
    classical
    intro r v
    simp only [Schema.family, decide_eq_true_eq, member, Nat.unpair_pair, Fin.val_inj,
      model]
    have h : readAt (Nat.pair a n, r.val, List.ofFn (Subtype.val ∘ v)) =
        (fun i => (v i).val) := by
      funext i j
      fin_cases i <;> rfl
    rw [h]
    simp

theorem radius_prim : Primrec radius := by
  have p : Primrec (fun n : ℕ => 2 ^ n) :=
    (Primrec.nat_rec₁ (f := fun _ a : ℕ => a * 2) 1
      (Primrec.nat_mul.comp Primrec.snd (Primrec.const 2))).of_eq fun n => by
        induction n with
        | zero => rfl
        | succ n ih => simp [pow_succ, ih]
  exact p.comp Primrec.succ

def sizeTest (w : ℕ) (p : Code × ℕ) :=
  Nat.pair (Encodable.encode p.1) (Encodable.encode p.1 + radius (p.2*w))

open Primrec in
theorem sizeTest_prim (w : ℕ) : Primrec (sizeTest w) :=
  Primrec₂.natPair.comp (Primrec.encode.comp fst)
    (nat_add.comp (Primrec.encode.comp fst) (radius_prim.comp (nat_mul.comp snd (const w))))

theorem finiteBox (w n : ℕ) : Finite (Box w n) :=
  Finite.of_injective (fun x : Box w n => fun i => (⟨x.val i, Nat.lt_succ_of_le
    (x.property i)⟩ : Fin (n+1))) (by
      intro x y h
      exact Subtype.ext (funext fun i => congrArg Fin.val (congrFun h i)))

noncomputable def Schema.probe (P : Schema k w) : Probe (Quad k) where
  carrier m n := Box w (m+n+1)
  fin _ _ := finiteBox _ _
  inhabited _ _ := ⟨zeroBox _ _⟩
  interp m n := P.model m (m+n+1)
  test p := sample P.family (sizeTest w p, p.2)
  computable := ((sample_prim _).comp ((sizeTest_prim w).pair Primrec.snd)).to_comp
  stable := by
    intro c φ hc
    refine ⟨radius (φ.code*w),?_⟩
    intro n hn
    exact (sample_correct _ _ _ (P.shows (Encodable.encode c)
      (Encodable.encode c + radius (φ.code*w))) φ hc).trans
        (stableModels (P.uniform _ _ _) φ hc le_rfl (by omega))

-- A pairwise constraint on two records over a marked linear order.
structure Puzzle (d w : ℕ) where
  proj : Fin d → Fin w
  first : Fin d
  rule : ℕ → ℕ → (Fin w → ℕ) → (Fin w → ℕ) → Prop
  localize : ∀ a b n m x y z t S, Close 2 S → S 0 0 → S a b → S n m →
    (∀ i, S (x i) (y i)) → (∀ i, S (z i) (t i)) → (rule a n x z ↔ rule b m y t)

def Puzzle.solved (P : Puzzle d w) (a n : ℕ) :=
  ∃ f : Box d n → Box w n, (∀ x i, (f x).val (P.proj i) = x.val i) ∧
    ∀ x y, P.rule a n (f x).val (f y).val

def Hard (P : Puzzle d w) :=
  (∀ c, (eval c 0).Dom → ∃ b, ∀ n ≥ b, P.solved (Encodable.encode c) (Encodable.encode c+n)) ∧
  (∀ c, ¬ (eval c 0).Dom → ∀ n, ¬ P.solved (Encodable.encode c) (Encodable.encode c+n))

open Filter List.Vector
-- A question is a tuple of inputs. An answer stores the activity flag,
-- result, and subcomputation data. Locality bounds the number of coordinates
-- read by each consistency check. Active answers are always correct, and
-- every fixed input eventually becomes active as the bound increases.
abbrev U := ℕ → ℕ
def Bound (n : ℕ) (x : U) := ∀ i, x i ≤ n
def view (l : ℕ) (x : U) := List.Vector.ofFn (fun i : Fin l => x i.val)
def Good (p : U → U → U → U → Prop) (n : ℕ) (T : U → U) :=
  (∀ x, Bound n x → Bound n (T x)) ∧
  ∀ x y, Bound n x → Bound n y → p x (T x) y (T y)

def near (b : ℕ) (S : ℕ → ℕ → Prop) (x y : U) := ∀ i < b, S (x i) (y i)
def Loc (p : U → U → U → U → Prop) :=
  ∀ᶠ b : ℕ in atTop, ∀ S, Close 2 S → S 0 0 → ∀ x x' u u' y y' v v',
    near b S x x' → near b S u u' → near b S y y' → near b S v v' →
    (p x u y v ↔ p x' u' y' v')

def Rep {l : ℕ} (f : List.Vector ℕ l → ℕ) :=
  ∃ p, Loc p ∧
    (∀ n T, Good p n T → ∀ x, Bound n x → T x 0 ≠ 0 → T x 1 = f (view l x)) ∧
    ∃ T : ℕ → U → U, (∀ n, Good p n (T n)) ∧
      ∀ v, ∀ᶠ n : ℕ in atTop, ∀ x, Bound n x → view l x = v → T n x 0 ≠ 0

def sub (j : ℕ) (u : U) : U := fun i => u (Nat.pair j i + 2)
def joinRows (a v : ℕ) (T : ℕ → U) : U
  | 0 => a
  | 1 => v
  | i+2 => T i.unpair.1 i.unpair.2

theorem sub_join (a v : ℕ) (T : ℕ → U) (j : ℕ) : sub j (joinRows a v T) = T j := by
  funext i
  simp [sub,joinRows]

theorem join_bound {a v : ℕ} {T : ℕ → U} (ha : a ≤ n) (hv : v ≤ n)
    (ht : ∀ i, Bound n (T i)) : Bound n (joinRows a v T) := by
  intro i
  match i with
  | 0 => exact ha
  | 1 => exact hv
  | i+2 => exact ht _ _

theorem sub_good {p : U → U → U → U → Prop} {T : U → U} (j : ℕ)
    (hb : ∀ x, Bound n x → Bound n (T x))
    (h : ∀ x y, Bound n x → Bound n y → p x (sub j (T x)) y (sub j (T y))) :
    Good p n (fun x => sub j (T x)) :=
  ⟨fun x hx _ => hb x hx _,h⟩

theorem Loc.subst {p : U → U → U → U → Prop} (h : Loc p) (j : ℕ) :
    Loc (fun x u y v => p x (sub j u) y (sub j v)) := by
  obtain ⟨b,hb⟩ := h.exists
  have hsub : ∀ᶠ a : ℕ in atTop, ∀ i : Fin b, Nat.pair j i.val + 2 < a :=
    eventually_all.mpr fun i => eventually_gt_atTop _
  filter_upwards [hsub, eventually_ge_atTop b] with a ha le
  intro S hs hz x x' u u' y y' v v' hx hu hy hv
  exact hb S hs hz _ _ _ _ _ _ _ _ (fun i hi => hx i (by omega))
    (fun i hi => hu _ (ha ⟨i,hi⟩)) (fun i hi => hy i (by omega))
    (fun i hi => hv _ (ha ⟨i,hi⟩))

theorem elementary {l : ℕ} (f : List.Vector ℕ l → ℕ)
    (h : ∀ S, Close 2 S → S 0 0 → ∀ x y : List.Vector ℕ l,
      (∀ i, S (x.get i) (y.get i)) → ∀ a b, S a b → (a = f x ↔ b = f y)) : Rep f := by
  classical
  let p := fun (x u _ _ : U) => u 0 ≠ 0 → u 1 = f (view l x)
  refine ⟨p,?_,fun n T ht x hx => ht.2 x x hx hx,?_⟩
  · filter_upwards [eventually_ge_atTop l,eventually_gt_atTop 1] with b hb he
    intro S hs hz x x' u u' y y' v v' hx hu hy hv
    apply imp_congr (not_congr (hs.order (hu 0 (by omega)) hz).1)
    apply h S hs hz _ _ _ _ _ (hu 1 he)
    intro i
    simpa [view] using hx i.val (by omega)
  · let T (n : ℕ) (x : U) : U := joinRows
      (if f (view l x) ≤ n then n else 0) (min (f (view l x)) n) (fun _ _ => 0)
    refine ⟨T,?_,?_⟩
    · intro n
      constructor
      · exact fun x _ => join_bound (by split <;> omega) (min_le_right _ _) (fun _ _ => Nat.zero_le _)
      · intro x y hx hy
        unfold p T
        simp only [joinRows]
        split <;> simp_all
    · intro v
      filter_upwards [eventually_gt_atTop (f v)] with n hn
      intro x hx he
      simp only [T,joinRows,he,if_pos hn.le]
      omega

abbrev V (l : ℕ) := List.Vector ℕ l

def VB {l : ℕ} (n : ℕ) (z : V l) := ∀ i, z.get i ≤ n

theorem viewBound {x : U} (l : ℕ) (hx : Bound n x) : VB n (view l x) := by
  intro i
  simpa [view] using hx i.val

theorem realize {l : ℕ} {z : V l} (hz : VB n z) : ∃ y, Bound n y ∧ view l y = z := by
  let y (i : ℕ) := if hi : i < l then z.get ⟨i,hi⟩ else 0
  refine ⟨y,?_,?_⟩
  · intro i
    unfold y
    split
    · exact hz _
    · omega
  · apply List.Vector.ext
    intro i
    simp [view,y]

def Ask {l : ℕ} (y v : U) (z : V l) (r : ℕ) :=
  view l y = z → v 0 ≠ 0 ∧ v 1 = r

def Sound {l : ℕ} (f : V l → ℕ) (n : ℕ) (T : U → U) :=
  ∀ x, Bound n x → T x 0 ≠ 0 → T x 1 = f (view l x)

theorem answer {l : ℕ} {f : V l → ℕ} {T : U → U} (hs : Sound f n T)
    {z : V l} (hz : VB n z) {r : ℕ} (ha : ∀ y, Bound n y → Ask y (T y) z r) :
    r = f z := by
  obtain ⟨y,hy,he⟩ := realize hz
  obtain ⟨on,hv⟩ := ha y hy he
  exact hv.symm.trans ((hs y hy on).trans (congrArg f he))

def Ready {l : ℕ} (f : V l → ℕ) (n : ℕ) (T : U → U) (z : V l) :=
  ∀ y, Bound n y → Ask y (T y) z (f z)

theorem ready {l : ℕ} {f : V l → ℕ} {T : ℕ → U → U}
    (hs : ∀ n, Sound f n (T n))
    (he : ∀ v, ∀ᶠ n : ℕ in atTop, ∀ x, Bound n x → view l x = v → T n x 0 ≠ 0)
    (z : V l) : ∀ᶠ n in atTop, Ready f n (T n) z := by
  filter_upwards [he z] with n hn
  intro y hy e
  exact ⟨hn y hy e,(hs n y hy (hn y hy e)).trans (congrArg f e)⟩

theorem ask_congr {l : ℕ} {y y' v v' : U} {z z' : V l} {r r' : ℕ}
    (hs : Close 2 R) (hz : R 0 0) (hy : ∀ i : Fin l, R (y i.val) (y' i.val))
    (hv : R (v 0) (v' 0)) (hv' : R (v 1) (v' 1))
    (he : ∀ i, R (z.get i) (z'.get i)) (hr : R r r') :
    Ask y v z r ↔ Ask y' v' z' r' := by
  have h (i : Fin l) : (view l y).get i = z.get i ↔ (view l y').get i = z'.get i := by
    simpa [view] using (hs.order (hy i) (he i)).1
  apply imp_congr _ (and_congr (not_congr (hs.order hv hz).1) (hs.order hv' hr).1)
  exact ⟨fun e => List.Vector.ext fun i => (h i).mp (by rw [e]),
    fun e => List.Vector.ext fun i => (h i).mpr (by rw [e])⟩

theorem composeRep {l j : ℕ} {f : V j → ℕ} {g : Fin j → V l → ℕ}
    (hf : Rep f) (hg : ∀ i, Rep (g i)) :
    Rep (fun z => f (List.Vector.ofFn fun i => g i z)) := by
  classical
  obtain ⟨p,pl,ps,F,Fg,Fe⟩ := hf
  unfold Rep at hg
  choose q ql qs G Gg Ge using hg
  let arg (z : V l) := List.Vector.ofFn (fun i => g i z)
  let args (u : U) := List.Vector.ofFn (fun i : Fin j => sub (i.val+1) u 1)
  let test (x u y v : U) := p x (sub 0 u) y (sub 0 v) ∧
    (∀ i : Fin j, q i x (sub (i.val+1) u) y (sub (i.val+1) v)) ∧
    (u 0 ≠ 0 → (∀ i : Fin j, sub (i.val+1) u 0 ≠ 0) ∧ Ask y (sub 0 v) (args u) (u 1))
  refine ⟨test,?_,?_,?_⟩
  · have fq := eventually_all.mpr (fun i : Fin j => (ql i).subst (i.val+1))
    have fl : ∀ᶠ b : ℕ in atTop, ∀ i : Fin j, ∀ h : Fin 2,
        Nat.pair (i.val+1) h.val + 2 < b :=
      eventually_all.mpr fun i => eventually_all.mpr fun h => eventually_gt_atTop _
    filter_upwards [pl.subst 0,fq,fl,eventually_ge_atTop j,eventually_gt_atTop 6]
      with b hp hq hl hb h6
    intro S hs hz x x' u u' y y' v v' hx hu hy hv
    refine and_congr (hp S hs hz _ _ _ _ _ _ _ _ hx hu hy hv)
      (and_congr (forall_congr' fun i => hq i S hs hz _ _ _ _ _ _ _ _ hx hu hy hv)
        (imp_congr (not_congr (hs.order (hu 0 (by omega)) hz).1) (and_congr ?_ ?_)))
    · exact forall_congr' fun i => not_congr (hs.order (hu _ (hl i 0)) hz).1
    · refine ask_congr hs hz (fun i => hy _ (by omega)) (hv (Nat.pair 0 0+2) (by change 2 < b; omega))
        (hv (Nat.pair 0 1+2) (by change 3 < b; omega)) ?_ (hu 1 (by omega))
      intro i
      simp only [args,List.Vector.get_ofFn]
      exact hu _ (hl i 1)
  · intro n T ht x hx on
    have h := (ht.2 x x hx hx).2.2 on
    have eq : args (T x) = arg (view l x) := by
      apply List.Vector.ext
      intro i
      simp only [args,arg,List.Vector.get_ofFn]
      exact qs i n _ (sub_good (i.val+1) ht.1 (fun a b ha hb => (ht.2 a b ha hb).2.1 i))
        x hx (h.1 i)
    apply answer (T := fun y => sub 0 (T y)) (z := arg (view l x))
      (ps n _ (sub_good 0 ht.1 (fun a b ha hb => (ht.2 a b ha hb).1)))
    · rw [← eq]
      intro i
      simp only [args,List.Vector.get_ofFn]
      exact ht.1 x hx _
    · rw [← eq]
      exact fun y hy => ((ht.2 x y hx hy).2.2 on).2
  · let ok (n : ℕ) (z : V l) := f (arg z) ≤ n ∧ Ready f n (F n) (arg z) ∧
      ∀ i, Ready (g i) n (G i n) z
    let parts (n : ℕ) (x : U) : ℕ → U
      | 0 => F n x
      | i+1 => if h : i < j then G ⟨i,h⟩ n x else fun _ => 0
    let T (n : ℕ) (x : U) := joinRows (if ok n (view l x) then n else 0)
      (min (f (arg (view l x))) n) (parts n x)
    have tf (n x) : sub 0 (T n x) = F n x := sub_join _ _ _ _
    have tg (n x) (i : Fin j) : sub (i.val+1) (T n x) = G i n x := by
      simp [T,sub_join,parts]
    refine ⟨T,?_,?_⟩
    · intro n
      constructor
      · intro x hx
        apply join_bound (by split <;> omega) (min_le_right _ _)
        intro i
        cases i with
        | zero => exact (Fg n).1 x hx
        | succ i =>
          simp only [parts]
          split
          · exact (Gg _ n).1 x hx
          · exact fun _ => Nat.zero_le _
      · intro x y hx hy
        simp only [test,tf,tg]
        refine ⟨(Fg n).2 x y hx hy,fun i => (Gg i n).2 x y hx hy,?_⟩
        intro h
        have hok : ok n (view l x) := by
          by_contra hn
          exact h (if_neg hn)
        have he (i) := hok.2.2 i x hx rfl
        have eq : args (T n x) = arg (view l x) := by
          apply List.Vector.ext
          intro i
          simpa only [args,arg,List.Vector.get_ofFn,tg] using (he i).2
        rw [eq]
        exact ⟨fun i => (he i).1,by
          change Ask _ _ _ (min _ _)
          rw [min_eq_left hok.1]
          exact hok.2.1 y hy⟩
    · intro z
      have fg := ready (fun n => ps n _ (Fg n)) Fe (arg z)
      have gg := eventually_all.mpr fun i => ready (fun n => qs i n _ (Gg i n)) (Ge i) z
      filter_upwards [fg,gg,eventually_gt_atTop (f (arg z))] with n hf' hg' hn
      intro x hx he
      change (if ok n (view l x) then n else 0) ≠ 0
      rw [he,if_pos (show ok n z from ⟨hn.le,hf',hg'⟩)]
      omega

theorem vecNear {l b : ℕ} {x x' : U} (h : near b R x x') (he : l ≤ b) :
    ∀ i, R ((view l x).get i) ((view l x').get i) := by
  intro i
  simpa [view] using h i.val (by omega)

theorem consNear {l : ℕ} {z z' : V l} {a b : ℕ} (ha : R a b)
    (h : ∀ i, R (z.get i) (z'.get i)) :
    ∀ i, R ((a ::ᵥ z).get i) ((b ::ᵥ z').get i) := by
  intro i
  cases i using Fin.cases with
  | zero => simpa using ha
  | succ i => simpa using h i

theorem consBound {l a : ℕ} {z : V l} (ha : a ≤ n) (h : VB n z) : VB n (a ::ᵥ z) := by
  intro i
  cases i using Fin.cases with
  | zero => simpa using ha
  | succ i => simpa using h i

def tailU (x : U) : U := fun i => x (i+1)

theorem view_cons (x : U) (l : ℕ) : view (l+1) x = x 0 ::ᵥ view l (tailU x) := by
  apply List.Vector.ext
  intro i
  cases i using Fin.cases <;> simp [view,tailU]

def rr {l : ℕ} (f : V l → ℕ) (g : V (l+2) → ℕ) (z : V l) : ℕ → ℕ
  | 0 => f z
  | i+1 => g (i ::ᵥ rr f g z i ::ᵥ z)

theorem precRep {l : ℕ} {f : V l → ℕ} {g : V (l+2) → ℕ}
    (hf : Rep f) (hg : Rep g) :
    Rep (fun z : V (l+1) => rr f g z.tail z.head) := by
  classical
  obtain ⟨p,pl,ps,F,Fg,Fe⟩ := hf
  obtain ⟨q,ql,qs,G,Gg,Ge⟩ := hg
  let z (x : U) := view l (tailU x)
  let test (x u y v : U) := p x (sub 0 u) y (sub 0 v) ∧
    q x (sub 1 u) y (sub 1 v) ∧
    (u 0 ≠ 0 →
      (x 0 = 0 → Ask y (sub 0 v) (z x) (u 1)) ∧
      (x 0 ≠ 0 → sub 2 u 0 + 1 = x 0 ∧
        Ask y v (sub 2 u 0 ::ᵥ z x) (sub 2 u 1) ∧
        Ask y (sub 1 v) (sub 2 u 0 ::ᵥ sub 2 u 1 ::ᵥ z x) (u 1)))
  refine ⟨test,?_,?_,?_⟩
  · filter_upwards [pl.subst 0,ql.subst 1,eventually_ge_atTop (l+2),eventually_gt_atTop 12]
      with b hp hq hb h6
    intro S hs hz x x' u u' y y' v v' hx hu hy hv
    have h0 := (hs.order (hx 0 (by omega)) hz).1
    have hn : ∀ i, S ((z x).get i) ((z x').get i) := by
      intro i
      simpa [z,view,tailU] using hx (i.val+1) (by omega)
    have ha : S (sub 2 u 0) (sub 2 u' 0) := hu _ (lt_trans (by decide : Nat.pair 2 0+2 < 12) h6)
    have hr : S (sub 2 u 1) (sub 2 u' 1) := hu _ (lt_trans (by decide : Nat.pair 2 1+2 < 12) h6)
    refine and_congr (hp S hs hz _ _ _ _ _ _ _ _ hx hu hy hv)
      (and_congr (hq S hs hz _ _ _ _ _ _ _ _ hx hu hy hv)
        (imp_congr (not_congr (hs.order (hu 0 (by omega)) hz).1)
          (and_congr (imp_congr h0 ?_) (imp_congr (not_congr h0)
            (and_congr (hs.order ha (hx 0 (by omega))).2.2 (and_congr ?_ ?_))))))
    · exact ask_congr hs hz (fun i => hy _ (by omega))
        (hv _ (lt_trans (by decide : Nat.pair 0 0+2 < 12) h6))
        (hv _ (lt_trans (by decide : Nat.pair 0 1+2 < 12) h6)) hn (hu 1 (by omega))
    · exact ask_congr hs hz (fun i => hy _ (by omega)) (hv 0 (by omega)) (hv 1 (by omega))
        (consNear ha hn) hr
    · exact ask_congr hs hz (fun i => hy _ (by omega))
        (hv _ (lt_trans (by decide : Nat.pair 1 0+2 < 12) h6))
        (hv _ (lt_trans (by decide : Nat.pair 1 1+2 < 12) h6))
        (consNear ha (consNear hr hn)) (hu 1 (by omega))
  · intro n T ht
    have sf : Sound f n (fun x => sub 0 (T x)) :=
      ps n _ (sub_good 0 ht.1 fun a b ha hb => (ht.2 a b ha hb).1)
    have sg : Sound g n (fun x => sub 1 (T x)) :=
      qs n _ (sub_good 1 ht.1 fun a b ha hb => (ht.2 a b ha hb).2.1)
    have solve (i : ℕ) (s : V l) (x : U) (hx : Bound n x)
        (on : T x 0 ≠ 0) (e : view (l+1) x = i ::ᵥ s) : T x 1 = rr f g s i := by
      rw [view_cons] at e
      have ei : x 0 = i := by simpa using congrArg List.Vector.head e
      have es : z x = s := by simpa [z] using congrArg List.Vector.tail e
      subst s
      induction i generalizing x with
      | zero =>
        exact answer sf (viewBound l (show Bound n (tailU x) from fun j => hx _))
          fun y hy => ((ht.2 x y hx hy).2.2 on).1 ei
      | succ i ih =>
        have h (y) (hy : Bound n y) := ((ht.2 x y hx hy).2.2 on).2 (by omega)
        have hi := (h x hx).1
        have et : sub 2 (T x) 0 = i := by omega
        have hb : VB n (z x) := viewBound l (show Bound n (tailU x) from fun j => hx _)
        obtain ⟨y,hy,ey⟩ := realize (consBound (show sub 2 (T x) 0 ≤ n from ht.1 x hx _) hb)
        obtain ⟨oy,vy⟩ := (h y hy).2.1 ey
        have rec' : sub 2 (T x) 1 = rr f g (z x) i := by
          rw [et,view_cons] at ey
          have ey0 : y 0 = i := by simpa using congrArg List.Vector.head ey
          have eyz : z y = z x := by simpa [z] using congrArg List.Vector.tail ey
          rw [← vy,← eyz]
          exact ih y hy oy ey0 (by rw [ey0])
        have ans := answer sg (consBound (show sub 2 (T x) 0 ≤ n from ht.1 x hx _)
          (consBound (show sub 2 (T x) 1 ≤ n from ht.1 x hx _) hb))
          (r := T x 1) (fun a ha => (h a ha).2.2)
        rwa [et,rec'] at ans
    intro x hx ho
    rw [view_cons]
    simpa using solve (x 0) (z x) x hx ho (view_cons x l)
  · let ok (n : ℕ) (s : V l) (i : ℕ) := 0 < n ∧ Ready f n (F n) s ∧ f s ≤ n ∧
      ∀ j < i, Ready g n (G n) (j ::ᵥ rr f g s j ::ᵥ s) ∧ rr f g s (j+1) ≤ n
    have val {n s i} (h : ok n s i) : rr f g s i ≤ n := by
      cases i with
      | zero => exact h.2.2.1
      | succ j => exact (h.2.2.2 j (by omega)).2
    let parts (n : ℕ) (x : U) : ℕ → U
      | 0 => F n x
      | 1 => G n x
      | _+2 => joinRows (min (x 0).pred n) (min (rr f g (z x) (x 0).pred) n)
          (fun _ _ => 0)
    let T (n : ℕ) (x : U) := joinRows (if ok n (z x) (x 0) then n else 0)
      (min (rr f g (z x) (x 0)) n) (parts n x)
    have tf (n x) : sub 0 (T n x) = F n x := sub_join _ _ _ _
    have tg (n x) : sub 1 (T n x) = G n x := sub_join _ _ _ _
    have tv (n x) (h : ok n (z x) (x 0)) :
        T n x 0 ≠ 0 ∧ T n x 1 = rr f g (z x) (x 0) :=
      ⟨by change (if _ then n else 0) ≠ 0; rw [if_pos h]; exact h.1.ne',
        min_eq_left (val h)⟩
    refine ⟨T,?_,?_⟩
    · intro n
      constructor
      · intro x hx
        apply join_bound (by split <;> omega) (min_le_right _ _)
        intro i
        match i with
        | 0 => exact (Fg n).1 x hx
        | 1 => exact (Gg n).1 x hx
        | i+2 => exact join_bound (min_le_right _ _) (min_le_right _ _) (fun _ _ => Nat.zero_le _)
      · intro x y hx hy
        simp only [test,tf,tg]
        refine ⟨(Fg n).2 x y hx hy,(Gg n).2 x y hx hy,?_⟩
        intro on
        have ho : ok n (z x) (x 0) := by
          by_contra h
          exact on (if_neg h)
        rw [(tv n x ho).2]
        constructor
        · intro h
          rw [h]
          exact ho.2.1 y hy
        · intro h
          let j := (x 0).pred
          have ej : x 0 = j+1 := by unfold j; exact (Nat.succ_pred_eq_of_ne_zero h).symm
          have hj : j ≤ n := by have := hx 0; omega
          have prev : ok n (z x) j :=
            ⟨ho.1,ho.2.1,ho.2.2.1,fun i hi => ho.2.2.2 i (by omega)⟩
          have h0 : sub 2 (T n x) 0 = j := by
            rw [show sub 2 (T n x) = parts n x 2 from sub_join _ _ _ _]
            exact min_eq_left hj
          have h1 : sub 2 (T n x) 1 = rr f g (z x) j := by
            rw [show sub 2 (T n x) = parts n x 2 from sub_join _ _ _ _]
            exact min_eq_left (val prev)
          rw [h0,h1,ej]
          refine ⟨rfl,?_,(ho.2.2.2 j (by omega)).1 y hy⟩
          intro e
          rw [view_cons] at e
          have ey0 : y 0 = j := by simpa using congrArg List.Vector.head e
          have eyz : z y = z x := by simpa [z] using congrArg List.Vector.tail e
          have hh := tv n y (by rw [ey0,eyz]; exact prev)
          rwa [ey0,eyz] at hh
    · intro v
      have hg' : ∀ᶠ n in atTop, ∀ j < v.head, Ready g n (G n)
          (j ::ᵥ rr f g v.tail j ::ᵥ v.tail) ∧ rr f g v.tail (j+1) ≤ n := by
        have aux (j : Fin v.head) := (ready (fun n => qs n _ (Gg n)) Ge
          (j.val ::ᵥ rr f g v.tail j.val ::ᵥ v.tail)).and
            (eventually_ge_atTop (rr f g v.tail (j.val+1)))
        filter_upwards [eventually_all.mpr aux] with n hn
        exact fun j hj => hn ⟨j,hj⟩
      filter_upwards [eventually_gt_atTop 0, ready (fun n => ps n _ (Fg n)) Fe v.tail,
        eventually_ge_atTop (f v.tail),hg'] with n hn hf' hfn hg''
      intro x hx e
      apply (tv n x ?_).1
      subst v
      rw [view_cons] at hf' hfn hg''
      simpa [ok,z] using And.intro hn (And.intro hf' (And.intro hfn hg''))

theorem represent {l : ℕ} {f : V l → ℕ} (hf : Nat.Primrec' f) : Rep f := by
  induction hf with
  | zero =>
    exact elementary _ fun _ hs hz _ _ _ _ _ h => (hs.order h hz).1
  | succ =>
    apply elementary
    intro S hs hz x y h a b ha
    have hh : S x.head y.head := by simpa using h 0
    exact (eq_comm.trans (hs.order hh ha).2.2).trans eq_comm
  | get i =>
    exact elementary _ fun _ hs _ _ _ h _ _ ha => (hs.order ha (h i)).1
  | comp _ _ _ ih jh => exact composeRep ih jh
  | @prec l f g _ _ ih jh =>
    have eq (s : V l) (i : ℕ) :
        Nat.rec (motive := fun _ => ℕ) (f s) (fun j r => g (j ::ᵥ r ::ᵥ s)) i =
          rr f g s i := by
      induction i <;> simp [rr, *]
    simp_rw [eq]
    exact precRep ih jh

open Encodable Denumerable

def accepts (a t : ℕ) := if (evaln t (ofNat Code a) 0).isSome then 1 else 0

theorem accepts_prim : Primrec₂ accepts := by
  open Primrec in
    exact (Primrec.cond (option_isSome.comp (primrec_evaln.comp
      ((snd.pair ((Primrec.ofNat Code).comp fst)).pair (const 0)))) (const 1) (const 0)).of_eq fun a => by simp [accepts, Bool.cond_eq_ite]

theorem accepts_eq (c : Code) : (eval c 0).Dom ↔ ∃ t, accepts (encode c) t ≠ 0 := by
  rw [Part.dom_iff_mem]
  simp only [evaln_complete,accepts,ofNat_encode]
  constructor
  · rintro ⟨x,t,h⟩
    exact ⟨t,by simp [Option.isSome_iff_exists.mpr ⟨x,h⟩]⟩
  · rintro ⟨t,h⟩
    split at h
    · rename_i ht
      obtain ⟨x,hx⟩ := Option.isSome_iff_exists.mp ht
      exact ⟨x,t,hx⟩
    · contradiction

def Gates (H : ℕ → U → U → U → U → Prop) :=
  (∀ᶠ b : ℕ in atTop, ∀ S, Close 2 S → S 0 0 → ∀ a a' x x' u u' y y' v v',
    S a a' → near b S x x' → near b S u u' → near b S y y' → near b S v v' →
    (H a x u y v ↔ H a' x' u' y' v')) ∧
  (∀ c n T, encode c ≤ n → Good (H (encode c)) n T → (eval c 0).Dom) ∧
  (∀ c, (eval c 0).Dom → ∀ᶠ n in atTop, ∃ T, Good (H (encode c)) n T)

theorem universal : ∃ H, Gates H := by
  obtain ⟨p,pl,ps,F,Fg,Fe⟩ := represent (Nat.Primrec'.prim_iff₂.mpr accepts_prim)
  let H (a : ℕ) (x u y v : U) := p x (tailU u) y (tailU v) ∧
    (y 0 = a → y 1 = u 0 → v 1 ≠ 0 ∧ v 2 ≠ 0)
  refine ⟨H,?_,?_,?_⟩
  · obtain ⟨b,h⟩ := pl.exists
    filter_upwards [eventually_gt_atTop b,eventually_gt_atTop 2] with d hd h2
    intro S hs hz a a' x x' u u' y y' v v' ha hx hu hy hv
    exact and_congr (h S hs hz _ _ _ _ _ _ _ _ (fun i hi => hx _ (by omega))
        (fun i hi => hu (i+1) (by omega)) (fun i hi => hy _ (by omega))
        (fun i hi => hv (i+1) (by omega)))
      (imp_congr (hs.order (hy 0 (by omega)) ha).1 (imp_congr
        (hs.order (hy 1 (by omega)) (hu 0 (by omega))).1
        (and_congr (not_congr (hs.order (hv 1 (by omega)) hz).1)
          (not_congr (hs.order (hv 2 h2) hz).1))))
  · intro c n T hc ht
    let o : U := fun _ => 0
    have ho : Bound n o := fun _ => Nat.zero_le _
    let t := T o 0
    let y := joinRows (encode c) t (fun _ _ => 0)
    have hy : Bound n y := join_bound hc (ht.1 o ho 0) (fun _ _ => Nat.zero_le _)
    have on := (ht.2 o y ho hy).2 rfl rfl
    have hgood : Good p n (fun x => tailU (T x)) :=
      ⟨fun x hx i => ht.1 x hx _,fun x y hx hy => (ht.2 x y hx hy).1⟩
    have he := ps n _ hgood y hy on.1
    change T y 2 = accepts _ _ at he
    simp only [view_cons,List.Vector.head_cons,List.Vector.tail_cons] at he
    exact (accepts_eq c).mpr ⟨t,he ▸ on.2⟩
  · intro c hc
    obtain ⟨t,ht⟩ := (accepts_eq c).mp hc
    let z : V 2 := encode c ::ᵥ t ::ᵥ List.Vector.nil
    filter_upwards [ready (f := fun v : V 2 => accepts v.head v.tail.head) (T := F) (fun n => ps n _ (Fg n)) Fe z, eventually_ge_atTop t] with n hn he
    let T (x : U) (i : ℕ) : ℕ := Nat.casesOn i t (F n x)
    refine ⟨T,?_,?_⟩
    · intro x hx i
      cases i with
      | zero => exact he
      | succ i => exact (Fg n).1 x hx i
    · intro x y hx hy
      refine ⟨(Fg n).2 x y hx hy,?_⟩
      intro h0 h1
      change y 1 = t at h1
      have ey : view 2 y = z := by
        apply List.Vector.ext
        intro i
        fin_cases i
        · exact h0
        · exact h1
      obtain ⟨on,eq⟩ := hn y hy ey
      exact ⟨on,fun e => ht (eq.symm.trans e)⟩

def cut (d : ℕ) (x : Fin d → ℕ) : U := fun i => if h : i < d then x ⟨i,h⟩ else 0

theorem cut_bound (x : Box d n) : Bound n (cut d x.val) := by
  intro i
  unfold cut
  split
  · exact x.property _
  · omega

-- Trim all unused coordinates to obtain a single finite vocabulary.
theorem hardPuzzle : ∃ d w, ∃ P : Puzzle d w, Hard P := by
  obtain ⟨H,hl,hs,hc⟩ := universal
  obtain ⟨d,hd,hd0⟩ := (hl.and (eventually_gt_atTop 0)).exists
  let l := fun (i : Fin d) => (⟨i.val,by omega⟩ : Fin (d+d))
  let r := fun (i : Fin d) => (⟨d+i.val,by omega⟩ : Fin (d+d))
  let part (f : Fin d → Fin (d+d)) (x : Fin (d+d) → ℕ) := cut d (x ∘ f)
  let P : Puzzle d (d+d) :=
    ⟨l,⟨0,hd0⟩,fun a _ x y => H a (part l x) (part r x) (part l y) (part r y),by
      intro a b n m x y z t S h hz ha hu hxy hzt
      apply hd S h hz _ _ _ _ _ _ _ _ _ _ ha
      all_goals
        intro i hi
        simp only [part,cut,dif_pos hi,Function.comp_apply]
        first | exact hxy _ | exact hzt _⟩
  refine ⟨d,d+d,P,?_,?_⟩
  · intro c he
    obtain ⟨b,hb⟩ := eventually_atTop.mp (hc c he)
    refine ⟨b,?_⟩
    intro t ht
    let n := encode c + t
    obtain ⟨T,hT⟩ := hb n (by unfold n; omega)
    let f (x : Box d n) : Box (d+d) n :=
      ⟨fun i => if h : i.val < d then x.val ⟨i.val,h⟩ else T (cut d x.val) (i.val-d),
        by
          intro i
          dsimp only
          split
          · exact x.property _
          · exact hT.1 _ (cut_bound x) _⟩
    have el (x : Box d n) (i : Fin d) : (f x).val (l i) = x.val i := by
      simp [f,l]
    refine ⟨f,el,?_⟩
    intro x y
    have eq (x : Box d n) : part l (f x).val = cut d x.val := by
      unfold part
      rw [show (f x).val ∘ l = x.val from funext (el x)]
    have hr (x : Box d n) : near d Eq (T (cut d x.val)) (part r (f x).val) := by
      intro i hi
      simp [part,cut,hi,f,r]
    have ce : Close 2 Eq := by rintro _ _ _ _ rfl rfl; exact Or.inl (Nat.add_comm _ _)
    change H _ (part l (f x).val) _ (part l (f y).val) _
    rw [eq,eq]
    exact (hd Eq ce rfl _ _ _ _ _ _ _ _ _ _ rfl (fun _ _ => rfl)
      (hr x) (fun _ _ => rfl) (hr y)).mp (hT.2 _ _ (cut_bound x) (cut_bound y))
  · intro c hn t
    rintro ⟨f,hf,he⟩
    let n := encode c+t
    let box (x : U) : Box d n :=
      ⟨fun i => min (x i.val) n,fun _ => min_le_right _ _⟩
    let T (x : U) := part r (f (box x)).val
    apply hn
    apply hs c n T (by unfold n; omega)
    constructor
    · exact fun x _ => cut_bound (n := n) (d := d)
        ⟨_,fun i => (f (box x)).property (r i)⟩
    · intro x y hx hy
      have hr (x : U) (hx : Bound n x) : near d Eq (part l (f (box x)).val) x := by
        intro i hi
        change cut d _ i = _
        simp only [cut,dif_pos hi,Function.comp_apply]
        rw [show l = P.proj from rfl,hf]
        exact min_eq_left (hx i)
      have ce : Close 2 Eq := by rintro _ _ _ _ rfl rfl; exact Or.inl (Nat.add_comm _ _)
      exact (hd Eq ce rfl _ _ _ _ _ _ _ _ _ _ rfl (hr x hx)
        (fun _ _ => rfl) (hr y hy) (fun _ _ => rfl)).mp (he (box x) (box y))

-- Relations on a structure with distinguished points and records.
abbrev Symbols (d w : ℕ) := Fin 8 ⊕ Fin d ⊕ Fin w
abbrev num (d w : ℕ) := Fintype.card (Symbols d w)
abbrev Lang (d w : ℕ) := Quad (num d w)

structure DB (d w : ℕ) (M : Type) where
  pt : M → Prop
  le : M → M → Prop
  bot : M → Prop
  top : M → Prop
  mark : M → Prop
  next : M → M → Prop
  recd : M → Prop
  err : M → M → Prop
  pos : Fin d → M → M → Prop
  lab : Fin w → M → M → M → M → Prop

variable {M N : Type}

def DB.sym (D : DB d w M) : Symbols d w → (Fin 4 → M) → Prop
  | .inl i, v => ![D.pt (v 0), D.le (v 0) (v 1), D.bot (v 0), D.top (v 0),
      D.mark (v 0), D.next (v 0) (v 1), D.recd (v 0), D.err (v 0) (v 1)] i
  | .inr (.inl i), v => D.pos i (v 0) (v 1)
  | .inr (.inr i), v => D.lab i (v 0) (v 1) (v 2) (v 3)

noncomputable def raw (I : Interp (Lang d w) M) (s : Symbols d w) (a b c e : M) :=
  I (Fintype.equivFin _ s) ![a,b,c,e]

noncomputable def unpack (d w : ℕ) (I : Interp (Lang d w) M) : DB d w M where
  pt x := raw I (.inl 0) x x x x
  le x y := raw I (.inl 1) x y x x
  bot x := raw I (.inl 2) x x x x
  top x := raw I (.inl 3) x x x x
  mark x := raw I (.inl 4) x x x x
  next x y := raw I (.inl 5) x y x x
  recd x := raw I (.inl 6) x x x x
  err x y := raw I (.inl 7) x y x x
  pos i x y := raw I (.inr (.inl i)) x y x x
  lab i a b x y := raw I (.inr (.inr i)) a b x y

def pull (D : DB d w M) (f : N → M) : DB d w N where
  pt x := D.pt (f x)
  le x y := D.le (f x) (f y)
  bot x := D.bot (f x)
  top x := D.top (f x)
  mark x := D.mark (f x)
  next x y := D.next (f x) (f y)
  recd x := D.recd (f x)
  err x y := D.err (f x) (f y)
  pos i x y := D.pos i (f x) (f y)
  lab i a b x y := D.lab i (f a) (f b) (f x) (f y)

theorem unpack_pull (I : Interp (Lang d w) M) (J : Interp (Lang d w) N)
    (f : N → M) (h : ∀ r v, J r v ↔ I r (f ∘ v)) :
    unpack d w J = pull (unpack d w I) f := by
  have e (s : Symbols d w) (a b c t : N) : raw J s a b c t =
      raw I s (f a) (f b) (f c) (f t) := by
    unfold raw
    rw [propext (h _ _)]
    congr 1
    funext i
    fin_cases i <;> rfl
  simp only [unpack,pull,e]

-- For tuples of points all comparisons including distances one, endpoints
-- and the input mark are visible through the order predicates.
def Honors (D : DB d w M) :=
  (∀ x, D.pt x → D.le x x) ∧
  (∀ x y z, D.pt x → D.pt y → D.pt z → D.le x y → D.le y z → D.le x z) ∧
  (∀ x y, D.pt x → D.pt y → D.le x y → D.le y x → x = y) ∧
  (∀ x y, D.pt x → D.pt y → D.le x y ∨ D.le y x) ∧
  (∀ x y, D.pt x → D.pt y → D.bot x → D.le x y) ∧
  (∀ x y, D.pt x → D.pt y → D.top x → D.le y x) ∧
  (∀ x y, D.pt x → D.pt y → D.mark x → D.mark y → x = y) ∧
  (∀ x y z, D.pt x → D.pt y → D.pt z → D.next x y → D.le z x ∨ D.le y z)

def Span (D : DB d w M) :=
  (∃ x, D.pt x ∧ D.bot x) ∧ (∃ x, D.pt x ∧ D.top x) ∧ (∃ x, D.pt x ∧ D.mark x) ∧
  ∀ x y, D.pt x → D.pt y → D.le x y → x ≠ y →
    ∃ z, D.pt z ∧ D.le x z ∧ x ≠ z ∧ D.le z y ∧ D.next x z

-- Enumerating the points gives a rank function on all elements.
structure Scale (D : DB d w M) (n : ℕ) where
  val : M → ℕ
  bd : ∀ x, D.pt x → val x ≤ n
  cmp : ∀ x y, D.pt x → D.pt y → (D.le x y ↔ val x ≤ val y)
  onto : ∀ i ≤ n, ∃ x, D.pt x ∧ val x = i

theorem scaleExists [Finite M] {D : DB d w M} (h : Honors D) (e : Span D) :
    ∃ n, Nonempty (Scale D n) := by
  classical
  let A := {x // D.pt x}
  let : LinearOrder A :=
    { le := fun x y => D.le x.val y.val
      le_refl := fun x => h.1 _ x.property
      le_trans := fun x y z => h.2.1 _ _ _ x.property y.property z.property
      le_antisymm := fun x y a b => Subtype.ext (h.2.2.1 _ _ x.property y.property a b)
      le_total := fun x y => h.2.2.2.1 _ _ x.property y.property
      toDecidableLE := Classical.decRel _ }
  let := Fintype.ofFinite A
  obtain ⟨x,hx,_⟩ := e.1
  have : Nonempty A := ⟨⟨x,hx⟩⟩
  let n := Fintype.card A - 1
  have he : Fintype.card A = n+1 := by have := Fintype.card_pos (α := A); unfold n; omega
  let E := (Fintype.orderIsoFinOfCardEq A he).symm
  let v (x : M) := if hx : D.pt x then (E ⟨x,hx⟩).val else 0
  refine ⟨n,⟨v,?_,?_,?_⟩⟩
  · intro x hx
    simp only [v,dif_pos hx]
    exact Nat.le_of_lt_succ (E _).isLt
  · intro x y hx hy
    simp only [v,dif_pos hx,dif_pos hy]
    exact (E.le_iff_le (x := ⟨x,hx⟩) (y := ⟨y,hy⟩)).symm
  · intro i hi
    let j : Fin (n+1) := ⟨i,by omega⟩
    obtain ⟨z,hz⟩ := E.surjective j
    exact ⟨z.val,z.property,by simp only [v,dif_pos z.property]; exact congrArg Fin.val hz⟩

theorem covers {D : DB d w M} {f : N → M} (h : Honors D) (inj : Function.Injective f) (e : Span (pull D f))
    (s : Scale (pull D f) n) (x : M) (hx : D.pt x) : ∃ y, D.pt (f y) ∧ f y = x := by
  obtain ⟨b,hb,hb'⟩ := e.1
  obtain ⟨t,ht,ht'⟩ := e.2.1
  obtain ⟨_,tr,anti,total,bot,top,_,nxt⟩ := h
  let rec loop (i : ℕ) (z : N) (hz : D.pt (f z)) (le : D.le (f z) x)
      (hi : n - s.val z ≤ i) : ∃ y, D.pt (f y) ∧ f y = x := by
    by_cases eq : f z = x
    · exact ⟨z,hz,eq⟩
    have ne : ¬ D.le x (f z) := fun q => eq (anti _ _ hz hx le q)
    have xt := top _ _ ht hx ht'
    have zt : z ≠ t := by rintro rfl; contradiction
    obtain ⟨u,hu,zu,nu,_,su⟩ := e.2.2.2 z t hz ht (tr _ _ _ hz hx ht le xt) zt
    have lt : s.val z < s.val u := by
      have hl := (s.cmp _ _ hz hu).mp zu
      have neq : ¬ s.val u ≤ s.val z := by
        intro hg
        have hh := anti _ _ hz hu zu ((s.cmp _ _ hu hz).mpr hg)
        exact nu (inj hh)
      omega
    have ux := (nxt _ _ _ hz hu hx su).resolve_left ne
    have := s.bd _ hu
    exact loop (i-1) u hu ux (by omega)
  termination_by i
  decreasing_by omega
  exact loop n b hb (bot _ _ hb hx hb') (by omega)

theorem honorsPull (D : DB d w M) (h : Honors D) {f : N → M} (hi : Function.Injective f) :
    Honors (pull D f) := by
  obtain ⟨a,b,c,d,e,g,i,j⟩ := h
  exact ⟨fun x => a _,fun x y z => b _ _ _,fun x y hx hy h1 h2 => hi (c _ _ hx hy h1 h2),
    fun x y => d _ _,fun x y => e _ _,fun x y => g _ _,
    fun x y hx hy h1 h2 => hi (i _ _ hx hy h1 h2),fun x y z => j _ _ _⟩

def Index (D : DB d w M) : ℕ → M → Prop
  | 0,x => D.bot x
  | i+1,x => ∃ y, D.pt y ∧ Index D i y ∧ D.le y x ∧ y ≠ x ∧ D.next y x

def Marked (D : DB d w M) (a : ℕ) := ∃ x, D.pt x ∧ D.mark x ∧ Index D a x

def Full (D : DB d w M) :=
  ∀ t : Fin d → M, (∀ i, D.pt (t i)) → ∃ x, D.recd x ∧ ∀ i, D.pos i x (t i)

def Fault (D : DB d w M) (x y : M) := D.recd x ∧ D.recd y ∧ D.err x y

def CodeRow (D : DB d w M) (a b x : M) (z : Fin w → M) :=
  ∀ i, D.pt (z i) ∧ D.lab i a b x (z i)

def Cert (P : Puzzle d w) (D : DB d w M) (L : M → ℕ) (a n : ℕ) (b c : M) :=
  (∀ x, D.recd x → ∃ z, CodeRow D b c x z) ∧
  (∀ x z, D.recd x → CodeRow D b c x z → ∀ i y, D.pt y → D.pos i x y →
    z (P.proj i) = y) ∧
  (∀ x y z t, D.recd x → D.recd y → CodeRow D b c x z → CodeRow D b c y t →
    ¬ D.err x y → P.rule a n (L ∘ z) (L ∘ t))

def Safe (P : Puzzle d w) (a : ℕ) (D : DB d w M) :=
  Honors D ∧ (Span D → Marked D a → Full D →
    (∃ b c, Fault D b c) ∧
    ∀ b c, Fault D b c → ∀ n (s : Scale D n), Cert P D s.val a n b c)

theorem indexVal {D : DB d w M} (h : Honors D) (s : Scale D n)
    {x : M} (hx : D.pt x) (he : Index D a x) : s.val x = a := by
  obtain ⟨_,_,anti,_,bot,_,_,nxt⟩ := h
  induction a generalizing x with
  | zero =>
    obtain ⟨y,hy,e⟩ := s.onto 0 (Nat.zero_le _)
    have := (s.cmp _ _ hx hy).mp (bot x y hx hy he)
    omega
  | succ a ih =>
    obtain ⟨y,hy,hi,le,ne,hn⟩ := he
    have he := ih hy hi
    have lt := (s.cmp _ _ hy hx).mp le
    have gt : ¬ s.val x ≤ s.val y := fun g => ne (anti _ _ hy hx le ((s.cmp _ _ hx hy).mpr g))
    obtain ⟨z,hz,ez⟩ := s.onto (a+1) (by have := s.bd _ hx; omega)
    have := nxt _ _ _ hy hx hz hn
    rw [s.cmp _ _ hz hy,s.cmp _ _ hx hz] at this
    omega

theorem errorNeeded (P : Puzzle d w) (hn : ¬ P.solved a n) {D : DB d w M}
    (s : Scale D n) (hf : Full D) (e : ∃ b c, Cert P D s.val a n b c) :
    ∃ b c, Fault D b c := by
  classical
  by_contra h
  obtain ⟨b,c,lab,pos,cons⟩ := e
  have sel (x : Box d n) : ∃ r z, D.recd r ∧ CodeRow D b c r z ∧
      ∀ i, s.val (z (P.proj i)) = x.val i := by
    choose t ht et using fun i => s.onto _ (x.property i)
    obtain ⟨r,hr,hp⟩ := hf t ht
    obtain ⟨z,hz⟩ := lab r hr
    exact ⟨r,z,hr,hz,fun i => (congrArg s.val (pos r z hr hz i _ (ht i) (hp i))).trans (et i)⟩
  choose r z hr hz he using sel
  apply hn
  refine ⟨fun x => ⟨s.val ∘ z x,fun i => s.bd _ (hz x i).1⟩,he,?_⟩
  exact fun x y => cons _ _ _ _ (hr x) (hr y) (hz x) (hz y)
    (fun herr => h ⟨_,_,hr x,hr y,herr⟩)

-- Even if the original revealing pair vanishes, its labels still witness
-- correctness on surviving records. Full coverage forces another error.
theorem safePull (P : Puzzle d w) (hn : ∀ n, ¬ P.solved a (a+n))
    {D : DB d w M} [Finite N] [Nonempty N] (h : Safe P a D) {f : N → M}
    (hi : Function.Injective f) : Safe P a (pull D f) := by
  classical
  have hu := honorsPull D h.1 hi
  refine ⟨hu,?_⟩
  intro he hm hf
  obtain ⟨n,⟨s⟩⟩ := scaleExists hu he
  have cv := covers h.1 hi he s
  have span : Span D := by
    obtain ⟨⟨b,hb,bb⟩,⟨t,ht,tt⟩,⟨m,hm,mm⟩,nx⟩ := he
    refine ⟨⟨_,hb,bb⟩,⟨_,ht,tt⟩,⟨_,hm,mm⟩,?_⟩
    intro x y hx hy le ne
    obtain ⟨x,hx,rfl⟩ := cv x hx
    obtain ⟨y,hy,rfl⟩ := cv y hy
    obtain ⟨z,hz,le',ne',zy,su⟩ := nx x y hx hy le (fun e => ne (congrArg f e))
    exact ⟨_,hz,le',fun e => ne' (hi e),zy,su⟩
  obtain ⟨m,pm,mm,im⟩ := hm
  have idx (i : ℕ) (x : N) (e : Index (pull D f) i x) : Index D i (f x) := by
    induction i generalizing x with
    | zero => exact e
    | succ i ih =>
      obtain ⟨y,hy,ey,le,ne,su⟩ := e
      exact ⟨f y,hy,ih y ey,le,fun h => ne (hi h),su⟩
  have full : Full D := by
    intro t ht
    choose y hy ey using fun i => cv _ (ht i)
    obtain ⟨x,hx,px⟩ := hf y hy
    exact ⟨f x,hx,fun i => by rw [← ey i]; exact px i⟩
  obtain ⟨⟨b,c,bc⟩,cert⟩ := h.2 span ⟨_,pm,mm,idx _ _ im⟩ full
  let lab (b c : M) : DB d w N :=
    { pull D f with lab := fun i _ _ x y => D.lab i b c (f x) (f y) }
  have down (b c : M) (fault : Fault D b c) (j : ℕ) (r : Scale (pull D f) j)
      (u v : N) : Cert P (lab b c) r.val a j u v := by
    let g := Function.invFun f
    have gf : ∀ x, g (f x) = x := Function.leftInverse_invFun hi
    let lift : Scale D j :=
      ⟨r.val ∘ g,by
        intro x hx
        obtain ⟨y,hy,rfl⟩ := cv _ hx
        simp only [Function.comp_apply,gf]
        exact r.bd _ hy,by
        intro x y hx hy
        obtain ⟨x,hx,rfl⟩ := cv _ hx
        obtain ⟨y,hy,rfl⟩ := cv _ hy
        simp only [Function.comp_apply,gf]
        exact r.cmp x y hx hy,by
        intro i hi
        obtain ⟨x,hx,ex⟩ := r.onto i hi
        exact ⟨f x,hx,by simp only [Function.comp_apply,gf,ex]⟩⟩
    obtain ⟨exist,pos,rule⟩ := cert b c fault j lift
    have up (x z) (hz : CodeRow (lab b c) u v x z) : CodeRow D b c (f x) (f ∘ z) := hz
    constructor
    · intro x hx
      obtain ⟨z,hz⟩ := exist _ hx
      choose t ht et using fun i => cv _ (hz i).1
      exact ⟨t,fun i => ⟨ht i,by
        change D.lab i b c (f x) (f (t i))
        rw [et]; exact (hz i).2⟩⟩
    refine ⟨fun x z hx hz i y hy hp => hi (pos _ _ hx (up x z hz) i _ hy hp),?_⟩
    intro x y z t hx hy hz ht hxy
    have eq (q : Fin w → N) : lift.val ∘ (f ∘ q) = r.val ∘ q := by
      funext i
      change r.val (g (f (q i))) = _
      rw [gf]; rfl
    simpa only [eq] using rule _ _ _ _ hx hy (up x z hz) (up y t ht) hxy
  constructor
  · have le : a ≤ n := (indexVal hu s pm im) ▸ s.bd _ pm
    have no : ¬ P.solved a n := by simpa [Nat.add_sub_of_le le] using hn (n-a)
    obtain ⟨x⟩ := ‹Nonempty N›
    exact errorNeeded P no (D := lab b c) ⟨s.val,s.bd,s.cmp,s.onto⟩ hf
      ⟨x,x,down b c bc n s x x⟩
  · intro x y hxy j r
    exact down (f x) (f y) hxy j r x y

-- Coordinate zero is the record tag. The diagonal at tag zero supplies the points.
def idx {l : ℕ} (x : Fin (l+1) → ℕ) (i : Fin l) := x i.succ
def point {l : ℕ} (x : Fin (l+1) → ℕ) :=
  x 0 = 0 ∧ ∀ i j : Fin l, idx x i = idx x j

structure Mode (P : Puzzle d w) (l : ℕ) where
  vis : Fin d → Fin l
  hidden : Option (Fin w → Fin l)

variable {l : ℕ} {P : Puzzle d w}

def table (B : Mode P l) (a n : ℕ) : DB d w (Fin (l+1) → ℕ) :=
  let key x := idx x (B.vis P.first)
  let bad (x y : Fin (l+1) → ℕ) := match B.hidden with
    | none => False
    | some f => x 0 ≠ 0 ∧ y 0 ≠ 0 ∧ ¬ P.rule a n (idx x ∘ f) (idx y ∘ f)
  { pt := point
    le := fun x y => key x ≤ key y
    bot := fun x => key x = 0
    top := fun x => key x = n
    mark := fun x => key x = a
    next := fun x y => key x + 1 = key y
    recd := fun x => x 0 ≠ 0
    err := bad
    pos := fun i x y => idx x (B.vis i) = key y
    lab := fun i b c x y => bad b c ∧
      match B.hidden with
      | none => False
      | some f => idx x (f i) = key y }

def plain (P : Puzzle d w) : Mode P d := ⟨id,none⟩
def rich (P : Puzzle d w) : Mode P w := ⟨P.proj,some id⟩

noncomputable def schema (B : Mode P l) : Schema (num d w) (l+1) where
  holds r a n v := (table B a n).sym ((Fintype.equivFin _).symm r) v
  localize := by
    intro r a b n m x y S h hz ha hu he
    have eq (i j : Fin 4) (k z : Fin l) :=
      (h.order (he i k.succ) (he j z.succ)).1
    have hp : point (x 0) ↔ point (y 0) :=
      and_congr (h.order (he 0 0) hz).1
        (forall_congr' fun i => forall_congr' fun j => eq 0 0 i j)
    let k := (B.vis P.first).succ
    have ho := h.order (he 0 k) (he 1 k)
    have hb : (table B a n).err (x 0) (x 1) ↔ (table B b m).err (y 0) (y 1) := by
      simp only [table]
      cases B.hidden with
      | none => rfl
      | some f => exact and_congr (not_congr (h.order (he 0 0) hz).1) (and_congr
          (not_congr (h.order (he 1 0) hz).1) (not_congr (P.localize _ _ _ _ _ _ _ _ S h hz ha hu
          (fun i => he 0 (f i).succ) (fun i => he 1 (f i).succ))))
    generalize (Fintype.equivFin (Symbols d w)).symm r = t
    rcases t with i|i|i
    · fin_cases i
      · exact hp
      · exact le_iff_lt_or_eq.trans ((or_congr ho.2.1 ho.1).trans le_iff_lt_or_eq.symm)
      · exact (h.order (he 0 k) hz).1
      · exact (h.order (he 0 k) hu).1
      · exact (h.order (he 0 k) ha).1
      · exact ho.2.2
      · exact not_congr (h.order (he 0 0) hz).1
      · exact hb
    · exact eq 0 1 _ _
    · apply and_congr hb
      cases hh : B.hidden with
      | none => exact Iff.rfl
      | some f => exact eq 2 3 (f i) (B.vis P.first)

def actual (B : Mode P l) (a n : ℕ) : DB d w (Box (l+1) n) :=
  pull (table B a n) Subtype.val

theorem unpack_model (B : Mode P l) (a n : ℕ) :
    unpack d w ((schema B).model a n) = actual B a n := by
  simp only [unpack,raw,Schema.model,schema,Equiv.symm_apply_apply,actual,pull]
  rfl

def mkBox (i : ℕ) (h : i ≤ n) (x : Box l n) : Box (l+1) n :=
  ⟨Fin.cons i x.val,by
    intro j
    cases j using Fin.cases
    · exact h
    · exact x.property _⟩

def rest (x : Box (l+1) n) : Box l n :=
  ⟨idx x.val,fun i => x.property i.succ⟩

def dot (l : ℕ) (i : ℕ) (h : i ≤ n) : Box (l+1) n :=
  mkBox 0 (Nat.zero_le _) ⟨fun _ => i,fun _ => h⟩

theorem dotPt (B : Mode P l) (a i : ℕ) (h : i ≤ n) :
    (actual B a n).pt (dot l i h) := ⟨rfl,fun _ _ => rfl⟩

def key (B : Mode P l) (x : Box (l+1) n) := idx x.val (B.vis P.first)

theorem dotEq (B : Mode P l) {x : Box (l+1) n} (h : (actual B a n).pt x) :
    x = dot l (key B x) (x.property _) := by
  apply Subtype.ext
  funext i
  cases i using Fin.cases with
  | zero => exact h.1
  | succ i => exact h.2 i _

theorem realHonors (B : Mode P l) (a n : ℕ) : Honors (actual B a n) := by
  have eq (x y : Box (l+1) n) (hx : (actual B a n).pt x) (hy : (actual B a n).pt y)
      (h : key B x = key B y) : x = y := by
    rw [dotEq B hx,dotEq B hy]
    congr
  refine ⟨fun x _ => le_rfl,fun _ _ _ _ _ _ => le_trans,
    fun x y hx hy h g => eq x y hx hy (le_antisymm h g),
    fun x y _ _ => le_total (key B x) (key B y),?_,?_,?_,?_⟩
  · intro x y _ _ h
    exact le_trans (le_of_eq h) (Nat.zero_le _)
  · intro x y _ _ h
    exact le_trans (y.property _) (le_of_eq h.symm)
  · intro x y hx hy h g
    exact eq x y hx hy (h.trans g.symm)
  · intro x y z _ _ _ h
    change key B x + 1 = key B y at h
    change key B z ≤ key B x ∨ key B y ≤ key B z
    omega

theorem dotIndex (B : Mode P l) (a i) (h : i ≤ n) :
    Index (actual B a n) i (dot l i h) := by
  induction i with
  | zero => rfl
  | succ i ih =>
    have hi : i ≤ n := by omega
    refine ⟨_,dotPt B a i hi,ih hi,Nat.le_succ i,?_,rfl⟩
    intro e
    exact Nat.ne_of_lt (Nat.lt_succ_self i) (congrArg (key B) e)

theorem realSpan (B : Mode P l) (ha : a ≤ n) (hn : 1 ≤ n) (inj : Function.Injective B.vis) :
    Span (actual B a n) ∧ Marked (actual B a n) a ∧ Full (actual B a n) :=
  by
    have ind (i) (h : i ≤ n) : Index (actual B a n) i (dot l i h) := by
      induction i with
      | zero => rfl
      | succ i ih =>
        have hi : i ≤ n := by omega
        refine ⟨_,dotPt B a i hi,ih hi,Nat.le_succ i,?_,rfl⟩
        intro e
        exact Nat.ne_of_lt (Nat.lt_succ_self i) (congrArg (key B) e)
    refine ⟨⟨⟨_,dotPt B a 0 (Nat.zero_le _),rfl⟩,⟨_,dotPt B a n le_rfl,rfl⟩,
      ⟨_,dotPt B a a ha,rfl⟩,?_⟩,⟨_,dotPt B a a ha,rfl,dotIndex B a a ha⟩,?_⟩
    · intro x y hx hy le ne
      have lt : key B x < key B y := lt_of_le_of_ne le fun e =>
        ne ((realHonors B a n).2.2.1 _ _ hx hy le (le_of_eq e.symm))
      have hi : key B x + 1 ≤ n := le_trans lt (y.property _)
      exact ⟨_,dotPt B a _ hi,Nat.le_succ _,fun e =>
        Nat.ne_of_lt (Nat.lt_succ_self (key B x)) (congrArg (key B) e),lt,rfl⟩
    · intro t ht
      let : Nonempty (Fin d) := ⟨P.first⟩
      let g := Function.invFun B.vis
      have hb (i) := (t (g i)).property (B.vis P.first).succ
      let x : Box l n := ⟨fun i => key B (t (g i)),hb⟩
      refine ⟨mkBox 1 hn x,by exact Nat.one_ne_zero,?_⟩
      intro i
      change key B (t (g (B.vis i))) = key B (t i)
      rw [show g (B.vis i) = i from Function.leftInverse_invFun inj i]

theorem richSafe (P : Puzzle d w) (_ha : a ≤ n) (hn : ¬ P.solved a n) :
    Safe P a (actual (rich P) a n) := by
  let B := rich P
  let D := actual B a n
  have h := realHonors B a n
  let s : Scale D n := ⟨key B,fun x _ => x.property _,fun _ _ _ _ => Iff.rfl,
    fun i hi => ⟨_,dotPt B a i hi,rfl⟩⟩
  refine ⟨h,?_⟩
  intro he hm hf
  let row (x : Box (w+1) n) (i : Fin w) := dot w (idx x.val i) (x.property i.succ)
  have rp (x : Box (w+1) n) (i : Fin w) : D.pt (row x i) := dotPt B a _ _
  have bad : ∃ b c, Fault D b c := by
    by_contra hno
    have aux (x : Box d n) : ∃ r, D.recd r ∧ ∀ i, idx r.val (P.proj i) = x.val i := by
      exact hf (fun i => dot w _ (x.property i)) (fun i => dotPt B a _ _)
    choose f hr hp using aux
    apply hn
    refine ⟨fun x => rest (f x), hp,?_⟩
    intro x y
    by_contra hn'
    exact hno ⟨f x,f y,hr x,hr y,hr x,hr y,hn'⟩
  refine ⟨bad,?_⟩
  intro b c bc j t
  have val (x) (hx : D.pt x) : t.val x = key B x := by
    apply indexVal h t hx
    exact (dotEq B hx).symm ▸ dotIndex B a (key B x) (x.property _)
  have eq : n = j := by
    have hi := t.bd _ (dotPt B a n le_rfl)
    rw [val _ (dotPt B a n le_rfl)] at hi
    obtain ⟨x,hx,ex⟩ := t.onto j le_rfl
    exact le_antisymm hi (ex ▸ (val x hx).symm ▸ s.bd x hx)
  subst j
  have ev (x z) (hz : CodeRow D b c x z) (i) : idx x.val i = key B (z i) :=
    (hz i).2.2
  refine ⟨fun x hx => ⟨row x,fun i => ⟨rp x i,bc.2.2,rfl⟩⟩,?_,?_⟩
  · intro x z _ hz i y hy hp
    have e := (ev x z hz (P.proj i)).symm.trans hp
    exact h.2.2.1 _ _ (hz _).1 hy (le_of_eq e) (le_of_eq e.symm)
  · intro x y z u hx hy hz hu ne
    have e (x z) (h : CodeRow D b c x z) : t.val ∘ z = idx x.val :=
      funext fun i => (val _ (h i).1).trans (ev x z h i).symm
    rw [e x z hz,e y u hu]
    exact Classical.byContradiction fun h => ne ⟨hx,hy,h⟩

theorem fromSolution (P : Puzzle d w) (hs : P.solved a (a+n+1)) :
    Fits (schema (plain P)).probe (schema (rich P)).probe a n := by
  obtain ⟨f,hf,good⟩ := hs
  let m := a+n+1
  let Q := table (plain P) a m
  let T := table (rich P) a m
  classical
  let g (x : Box (d+1) m) := if Q.pt x.val then
      dot w (key (plain P) x) (x.property _)
    else mkBox (x.val 0) (x.property _) (f (rest x))
  have tag (x) : (g x).val 0 = x.val 0 := by
    unfold g
    split
    · rename_i h
      exact h.1.symm
    · rfl
  have pos (x) (i) : idx (g x).val (P.proj i) = idx x.val i := by
    unfold g
    split
    · rename_i h
      exact h.2 P.first i
    · exact hf _ _
  have pte (x) : Q.pt x.val ↔ T.pt (g x).val := by
    constructor
    · intro h
      unfold g
      rw [if_pos h]
      exact ⟨rfl,fun _ _ => rfl⟩
    · intro h
      exact ⟨(tag x).symm.trans h.1, fun i j =>
        (pos x i).symm.trans ((h.2 _ _).trans (pos x j))⟩
  have eq_iff_eq_of_eq_left {x y : ℕ} (h : x = y) {z : ℕ} : x = z ↔ y = z := by rw [h]
  have err (x y) : ¬T.err (g x).val (g y).val := by
    intro h
    have hx : ¬ Q.pt x.val := fun h' => h.1 ((tag x).trans h'.1)
    have hy : ¬ Q.pt y.val := fun h' => h.2.1 ((tag y).trans h'.1)
    unfold g at h
    rw [if_neg hx,if_neg hy] at h
    exact h.2.2 (good (rest x) (rest y))
  refine ⟨g,?_,?_⟩
  · change Function.Injective g
    intro x y h
    apply Subtype.ext
    funext i
    cases i using Fin.cases with
    | zero => exact (tag x).symm.trans ((congrArg (fun t => t.val 0) h).trans (tag y))
    | succ i => exact (pos x i).symm.trans ((congrArg (fun t => idx t.val (P.proj i)) h).trans (pos y i))
  · intro r v
    change Fin 4 → Box (d+1) m at v
    change Q.sym ((Fintype.equivFin _).symm r) (fun i => (v i).val) ↔
      T.sym ((Fintype.equivFin _).symm r) (fun i => (g (v i)).val)
    generalize (Fintype.equivFin (Symbols d w)).symm r = t
    rcases t with i|i|i
    · fin_cases i
      · exact pte _
      · change idx (v 0).val P.first ≤ idx (v 1).val P.first ↔
          idx (g (v 0)).val (P.proj P.first) ≤ idx (g (v 1)).val (P.proj P.first)
        erw [pos,pos]
      · apply eq_iff_eq_of_eq_left (pos (v 0) P.first).symm
      · apply eq_iff_eq_of_eq_left (pos (v 0) P.first).symm
      · apply eq_iff_eq_of_eq_left (pos (v 0) P.first).symm
      · change idx (v 0).val P.first + 1 = idx (v 1).val P.first ↔
          idx (g (v 0)).val (P.proj P.first) + 1 = idx (g (v 1)).val (P.proj P.first)
        erw [pos,pos]
      · exact not_congr (by change (v 0).val 0 = 0 ↔ (g (v 0)).val 0 = 0; erw [tag])
      · exact iff_of_false id (err _ _)
    · change idx (v 0).val i = idx (v 1).val P.first ↔
        idx (g (v 0)).val (P.proj i) = idx (g (v 1)).val (P.proj P.first)
      erw [pos,pos]
    · exact iff_of_false (fun h => h.1) (fun h => err (v 0) (v 1) h.1)

-- Compile the separator into the given de Bruijn language. Defin b means
-- that a predicate on environments is expressed using indices below b.
structure World (d w : ℕ) where
  M : Type
  fin : Finite M
  I : Interp (Lang d w) M

noncomputable abbrev World.D (s : World d w) := unpack d w s.I
abbrev Exp (d w : ℕ) := ∀ s : World d w, (ℕ → s.M) → Prop
abbrev Var (d w : ℕ) := ∀ s : World d w, (ℕ → s.M) → s.M

def Defin (b : ℕ) (p : Exp d w) :=
  ∃ φ : Fml _ (Lang d w), φ.FreeBelow b ∧
    ∀ s : World d w, ∀ e, φ.Sat s.I e ↔ p s e

def Ref (b : ℕ) (x : Var d w) :=
  ∃ i < b, ∀ s e, x s e = e i

variable {b : ℕ} {p q : Exp d w} {x y : Var d w}

theorem Defin.congr (h : Defin b p) (he : ∀ s e, p s e ↔ q s e) : Defin b q := by
  obtain ⟨φ,hf,hφ⟩ := h
  exact ⟨φ,hf,fun s e => (hφ s e).trans (he s e)⟩

theorem dFalse : Defin b (fun (_ : World d w) _ => False) :=
  ⟨.fls,trivial,fun _ _ => Iff.rfl⟩

theorem dImp (h : Defin b p) (g : Defin b q) : Defin b (fun s e => p s e → q s e) := by
  obtain ⟨φ,hf,hφ⟩ := h
  obtain ⟨ψ,hg,hψ⟩ := g
  exact ⟨.imp φ ψ,⟨hf,hg⟩,fun s e => imp_congr (hφ s e) (hψ s e)⟩

theorem dNot (h : Defin b p) : Defin b (fun s e => ¬p s e) := dImp h dFalse

theorem dAnd (h : Defin b p) (g : Defin b q) : Defin b (fun s e => p s e ∧ q s e) :=
  (dNot (dImp h (dNot g))).congr fun s e => by tauto

theorem dOr (h : Defin b p) (g : Defin b q) : Defin b (fun s e => p s e ∨ q s e) :=
  (dImp (dNot h) g).congr fun s e => by tauto

theorem dEq (h : Ref b x) (g : Ref b y) : Defin b (fun s e => x s e = y s e) := by
  obtain ⟨i,hi,he⟩ := h
  obtain ⟨j,hj,hf⟩ := g
  exact ⟨.eq i j,⟨hi,hj⟩,fun s e => by dsimp only; rw [he,hf]; rfl⟩

theorem dRaw (r : Symbols d w) {z t : Var d w} (h : Ref b x) (g : Ref b y)
    (i : Ref b z) (j : Ref b t) :
    Defin b (fun s e => raw s.I r (x s e) (y s e) (z s e) (t s e)) := by
  obtain ⟨a,ha,ea⟩ := h
  obtain ⟨a',ha',ea'⟩ := g
  obtain ⟨c,hc,ec⟩ := i
  obtain ⟨c',hc',ec'⟩ := j
  refine ⟨.rel (Fintype.equivFin _ r) ![a,a',c,c'],?_,?_⟩
  · intro i
    fin_cases i
    · exact ha
    · exact ha'
    · exact hc
    · exact hc'
  · intro s e
    dsimp only
    rw [ea,ea',ec,ec']
    unfold raw
    simp only [Fml.Sat]
    apply iff_of_eq
    congr 1
    funext i
    fin_cases i <;> rfl

theorem dAll {p : ∀ s : World d w, (ℕ → s.M) → s.M → Prop}
    (h : Defin (b+1) (fun s e => p s (fun i => e (i+1)) (e 0))) :
    Defin b (fun s e => ∀ x, p s e x) := by
  obtain ⟨φ,hf,he⟩ := h
  exact ⟨.all φ,hf,fun s e => forall_congr' fun x => he s (fun i => Nat.casesOn i x e)⟩

theorem dEx {p : ∀ s : World d w, (ℕ → s.M) → s.M → Prop}
    (h : Defin (b+1) (fun s e => p s (fun i => e (i+1)) (e 0))) :
    Defin b (fun s e => ∃ x, p s e x) :=
  (dNot (dAll (p := fun s e x => ¬p s e x) (dNot h))).congr fun s e => by simp

theorem dTuple {p : ∀ s : World d w, (ℕ → s.M) → (Fin l → s.M) → Prop}
    (h : Defin (b+l) (fun s e => p s (fun i => e (i+l)) (fun i => e i.val))) :
    Defin b (fun s e => ∀ v, p s e v) := by
  induction l generalizing b with
  | zero =>
    exact h.congr fun s e => ⟨fun he v => by
      have eq : v = fun i => e i.val := funext fun i => Fin.elim0 i
      rw [eq]; exact he,fun g => g _⟩
  | succ l ih =>
    have hh : Defin b (fun s e => ∀ v : Fin l → s.M, ∀ x, p s e (Fin.cons x v)) := by
      apply ih
      apply dAll
      apply h.congr
      intro s e
      dsimp only
      have eq : (fun i : Fin (l+1) => e i.val) =
          Fin.cons (e 0) (fun i : Fin l => e (i.val+1)) := by
        funext i
        cases i using Fin.cases <;> rfl
      rw [eq]
      rfl
    exact hh.congr fun s e => ⟨fun H v => by
      have eq : v = Fin.cons (v 0) (fun i => v i.succ) := by
        funext i; cases i using Fin.cases <;> rfl
      rw [eq]; exact H _ _,fun H _ _ => H _⟩

theorem dSomeTuple {p : ∀ s : World d w, (ℕ → s.M) → (Fin l → s.M) → Prop}
    (h : Defin (b+l) (fun s e => p s (fun i => e (i+l)) (fun i => e i.val))) :
    Defin b (fun s e => ∃ v, p s e v) :=
  (dNot (dTuple (p := fun s e v => ¬p s e v) (dNot h))).congr fun s e => by simp

theorem dEvery {J : Type} [Finite J] {p : ∀ s : World d w, (ℕ → s.M) → J → Prop}
    (h : ∀ j, Defin b (fun s e => p s e j)) :
    Defin b (fun s e => ∀ j, p s e j) := by
  classical
  let := Fintype.ofFinite J
  suffices ∀ t : Finset J, Defin b (fun s e => ∀ j ∈ t, p s e j) by
    exact (this Finset.univ).congr fun _ _ => by simp
  intro t
  induction t using Finset.induction_on with
  | empty => exact (dNot dFalse).congr fun _ _ => by simp
  | insert i t _ ih => exact (dAnd (h i) ih).congr fun _ _ => by simp

theorem refAt (i : ℕ) (hi : i < b) : Ref b (fun (_ : World d w) e => e i) :=
  ⟨i,hi,fun _ _ => rfl⟩

theorem dHonors : Defin 0 (fun (s : World d w) _ => Honors s.D) := by
  unfold Honors World.D unpack
  dsimp only
  repeat' first | apply dAnd | apply dAll | apply dImp | apply dFalse | apply dOr | apply dRaw | apply dEq | apply refAt | omega

abbrev Nodes (w : ℕ) := Fin 3 ⊕ Fin w ⊕ Fin w

def nodes (b m t : M) (z u : Fin w → M) : Nodes w → M :=
  Sum.elim (![b,m,t]) (Sum.elim z u)

def gap (D : DB d w M) (x y : M) :=
  ∃ z, D.pt z ∧ D.le x z ∧ x ≠ z ∧ D.le z y ∧ z ≠ y

def pattern (D : DB d w M) (v : Nodes w → M) (i : Bool × Nodes w × Nodes w) :=
  if i.1 then gap D (v i.2.1) (v i.2.2) else D.le (v i.2.1) (v i.2.2)

def labels (v : Nodes w → ℕ) (i : Bool × Nodes w × Nodes w) :=
  if i.1 then v i.2.1 + 2 ≤ v i.2.2 else v i.2.1 ≤ v i.2.2

def allowed (P : Puzzle d w) (p : Bool × Nodes w × Nodes w → Prop) :=
  ∃ a n x y, P.rule a n x y ∧ ∀ i, p i ↔ labels (nodes 0 a n x y) i

-- Order comparisons and gaps of at least two determine every local rule.
theorem allow_eq {x' y' : Fin w → ℕ} (v : Nodes w → ℕ) (h : v = nodes 0 a n x' y') :
    allowed P (labels v) ↔ P.rule a n x' y' := by
  subst v
  refine ⟨?_,fun e => ⟨a,n,x',y',e,fun _ => Iff.rfl⟩⟩
  rintro ⟨c,m,t,u,hr,hb⟩
  let L := nodes 0 a n x' y'
  let K := nodes 0 c m t u
  let S (i j : ℕ) := ∃ r, K r = i ∧ L r = j
  have hs : Close 2 S := by
    rintro _ _ _ _ ⟨i,rfl,rfl⟩ ⟨j,rfl,rfl⟩
    have a1 : L i ≤ L j ↔ K i ≤ K j := hb (false,i,j)
    have a2 : L j ≤ L i ↔ K j ≤ K i := hb (false,j,i)
    have a3 : L i + 2 ≤ L j ↔ K i + 2 ≤ K j := hb (true,i,j)
    have a4 : L j + 2 ≤ L i ↔ K j + 2 ≤ K i := hb (true,j,i)
    omega
  exact (P.localize _ _ _ _ _ _ _ _ S hs ⟨.inl 0,rfl,rfl⟩ ⟨.inl 1,rfl,rfl⟩
    ⟨.inl 2,rfl,rfl⟩ (fun i => ⟨.inr (.inl i),rfl,rfl⟩)
      (fun i => ⟨.inr (.inr i),rfl,rfl⟩)).mp hr

def Allowed (P : Puzzle d w) (D : DB d w M) (z u : Fin w → M) :=
  ∃ b m t, D.pt b ∧ D.bot b ∧ D.pt m ∧ D.mark m ∧ D.pt t ∧ D.top t ∧
    allowed P (pattern D (nodes b m t z u))

theorem gap_eq {D : DB d w M} (h : Honors D) (s : Scale D n)
    (x y) (hx : D.pt x) (hy : D.pt y) :
    gap D x y ↔ s.val x + 2 ≤ s.val y := by
  constructor
  · rintro ⟨z,hz,l,g,r,e⟩
    have a := (s.cmp _ _ hx hz).mp l
    have b := (s.cmp _ _ hz hy).mp r
    have c : ¬ s.val z ≤ s.val x := fun q => g (h.2.2.1 _ _ hx hz l ((s.cmp _ _ hz hx).mpr q))
    have f : ¬ s.val y ≤ s.val z := fun q => e (h.2.2.1 _ _ hz hy r ((s.cmp _ _ hy hz).mpr q))
    omega
  · intro hl
    obtain ⟨z,hz,ez⟩ := s.onto (s.val x+1) (by have := s.bd y hy; omega)
    exact ⟨z,hz,(s.cmp _ _ hx hz).mpr (by omega),
      fun e => by have := congrArg s.val e; omega,(s.cmp _ _ hz hy).mpr (by omega),
      fun e => by have := congrArg s.val e; omega⟩

theorem allowed_eq {D : DB d w M} (h : Honors D) (sp : Span D) (ma : Marked D a)
    (s : Scale D n) {z u : Fin w → M} (hz : ∀ i, D.pt (z i)) (hu : ∀ i, D.pt (u i)) :
    Allowed P D z u ↔ P.rule a n (s.val ∘ z) (s.val ∘ u) := by
  have aux (b m t : M) (hb : D.pt b) (eb : D.bot b) (hm : D.pt m) (em : D.mark m)
      (ht : D.pt t) (et : D.top t) :
      allowed P (pattern D (nodes b m t z u)) ↔ P.rule a n (s.val ∘ z) (s.val ∘ u) := by
    have vb : s.val b = 0 := indexVal h s hb eb
    obtain ⟨x,hx,mx,ix⟩ := ma
    have vm : s.val m = a := by
      rw [h.2.2.2.2.2.2.1 _ _ hm hx em mx]
      exact indexVal h s hx ix
    obtain ⟨y,hy,ey⟩ := s.onto n le_rfl
    have vt : s.val t = n := by
      have := (s.cmp _ _ hy ht).mp (h.2.2.2.2.2.1 _ _ ht hy et)
      have := s.bd _ ht
      omega
    let v := nodes b m t z u
    have hv (i) : D.pt (v i) := by
      rcases i with i|i|i
      · fin_cases i
        · exact hb
        · exact hm
        · exact ht
      · exact hz i
      · exact hu i
    have eq : pattern D v = labels (s.val ∘ v) := by
      funext i
      apply propext
      unfold pattern labels
      split
      · exact gap_eq h s _ _ (hv _) (hv _)
      · exact s.cmp _ _ (hv _) (hv _)
    rw [show pattern D (nodes b m t z u) = _ from eq]
    apply allow_eq
    funext i
    rcases i with i|i|i
    · fin_cases i
      · exact vb
      · exact vm
      · exact vt
    · rfl
    · rfl
  constructor
  · rintro ⟨b,m,t,hb,eb,hm,em,ht,et,hp⟩
    exact (aux _ _ _ hb eb hm em ht et).mp hp
  · intro hp
    obtain ⟨⟨b,hb,eb⟩,⟨t,ht,et⟩,⟨m,hm,em⟩,_⟩ := sp
    exact ⟨b,m,t,hb,eb,hm,em,ht,et,(aux _ _ _ hb eb hm em ht et).mpr hp⟩

theorem dFixed (a : Prop) : Defin b (fun (_ : World d w) _ => a) := by
  by_cases h : a
  · exact (dNot dFalse).congr fun _ _ => iff_of_true (fun e => e) h
  · exact dFalse.congr fun _ _ => iff_of_false id h

theorem dBits {J : Type} [Finite J] (f : (J → Prop) → Prop)
    {g : ∀ s : World d w, (ℕ → s.M) → J → Prop}
    (hg : ∀ i, Defin b (fun s e => g s e i)) :
    Defin b (fun s e => f (g s e)) := by
  classical
  let := Fintype.ofFinite J
  have ht : Defin b (fun s e => ∀ v : J → Bool, (∀ i, g s e i ↔ v i = true) → f (fun i => v i)) := by
    apply dEvery
    intro v
    apply dImp _ (dFixed _)
    apply dEvery
    intro i
    exact (dAnd (dImp (hg i) (dFixed (v i = true)))
      (dImp (dFixed _) (hg i))).congr fun _ _ => iff_iff_implies_and_implies.symm
  exact ht.congr fun s e => by
    constructor
    · intro h
      simpa using h (fun i => decide (g s e i)) (by simp)
    · intro h v hv
      rwa [show (fun i => v i = true) = g s e from funext fun i => propext (hv i).symm]

theorem dIndex (i : ℕ) (hx : Ref b x) :
    Defin b (fun s e => Index s.D i (x s e)) := by
  obtain ⟨j,hj,e⟩ := hx
  have he : x = fun _ e => e j := funext fun s => funext (e s)
  subst x
  clear e
  induction i generalizing j b with
  | zero =>
    simp only [Index,World.D,unpack]
    apply dRaw <;> exact refAt _ hj
  | succ i ih =>
    simp only [Index]
    apply dEx
    apply dAnd
    · exact dRaw (.inl 0) (refAt _ (by omega)) (refAt _ (by omega)) (refAt _ (by omega)) (refAt _ (by omega))
    apply dAnd (ih (b := b+1) (j := 0) (by omega))
    simp only [World.D,unpack]
    repeat' first | apply dAnd | apply dRaw | apply dNot | apply dEq | apply refAt | omega

theorem dSpan : Defin 0 (fun (s : World d w) _ => Span s.D) := by
  simp only [Span,World.D,unpack]
  repeat' first | apply dAnd | apply dTuple | apply dSomeTuple | apply dAll | apply dEx | apply dImp | apply dFalse | apply dOr | apply dRaw | apply dNot | apply dEq | apply refAt | omega

theorem dFull : Defin 0 (fun (s : World d w) _ => Full s.D) := by
  unfold Full
  apply dTuple
  apply dImp
  · apply dEvery
    intro i
    simp only [World.D,unpack]
    apply dRaw <;> apply refAt <;> omega
  apply dEx
  apply dAnd
  · simp only [World.D,unpack]
    apply dRaw <;> apply refAt <;> omega
  apply dEvery
  intro i
  simp only [World.D,unpack]
  apply dRaw <;> apply refAt <;> omega

theorem dMarked (a : ℕ) : Defin 0 (fun (s : World d w) _ => Marked s.D a) := by
  unfold Marked
  apply dEx
  apply dAnd
  · simp only [World.D,unpack]
    apply dRaw <;> apply refAt <;> omega
  apply dAnd
  · simp only [World.D,unpack]
    apply dRaw <;> apply refAt <;> omega
  exact dIndex _ (refAt 0 (by omega))

theorem dAllowed (P : Puzzle d w) (z t : Fin w → ℕ)
    (hz : ∀ i, z i < b) (ht : ∀ i, t i < b) :
    Defin b (fun s e => Allowed P s.D (fun i => e (z i)) (fun i => e (t i))) := by
  unfold Allowed
  apply dEx
  apply dEx
  apply dEx
  repeat' apply dAnd
  all_goals try (simp only [World.D,unpack]; apply dRaw <;> apply refAt <;> omega)
  apply dBits
  rintro ⟨i,j,k⟩
  let v : Nodes w → ℕ := nodes 2 1 0 (fun i => z i + 3) (fun i => t i + 3)
  have hv (j) : v j < b+1+1+1 := by
    rcases j with j|j|j
    · fin_cases j <;> simp [v,nodes]
    · change z j + 3 < _
      have := hz j
      omega
    · change t j + 3 < _
      have := ht j
      omega
  have he (s : World d w) (e : ℕ → s.M) :
      nodes (e 2) (e 1) (e 0) (fun i => e (z i+3)) (fun i => e (t i+3)) =
        (fun j => e (v j)) := by
    funext j
    rcases j with j|j|j
    · fin_cases j <;> rfl
    · rfl
    · rfl
  change Defin _ (fun s e => pattern s.D (nodes (e 2) (e 1) (e 0)
    (fun i => e (z i+3)) (fun i => e (t i+3))) (i,j,k))
  simp only [he, pattern]
  have := hv j
  have := hv k
  cases i <;> simp [gap,World.D,unpack]
  all_goals
    repeat' first | apply dAnd | apply dEx | apply dRaw | apply dNot | apply dEq | apply refAt | omega

def VisibleCert (P : Puzzle d w) (D : DB d w M) (b c : M) :=
  (∀ x, D.recd x → ∃ z, CodeRow D b c x z) ∧
  (∀ x z, D.recd x → CodeRow D b c x z → ∀ i y, D.pt y → D.pos i x y →
    z (P.proj i) = y) ∧
  (∀ x y z t, D.recd x → D.recd y → CodeRow D b c x z → CodeRow D b c y t →
    ¬ D.err x y → Allowed P D z t)

theorem cert_iff (P : Puzzle d w) {D : DB d w M} (h : Honors D) (sp : Span D)
    (ma : Marked D a) {n} (s : Scale D n) (b c : M) :
    VisibleCert P D b c ↔ Cert P D s.val a n b c := by
  apply and_congr_right
  intro _
  apply and_congr_right
  intro _
  refine forall_congr' fun x => forall_congr' fun y => forall_congr' fun z =>
    forall_congr' fun t => forall_congr' fun _ => forall_congr' fun _ =>
    forall_congr' fun hz => forall_congr' fun ht => imp_congr Iff.rfl ?_
  exact allowed_eq h sp ma s (fun i => (hz i).1) (fun i => (ht i).1)

theorem dVisible (P : Puzzle d w) :
    Defin 2 (fun s e => VisibleCert P s.D (e 1) (e 0)) := by
  unfold VisibleCert
  apply dAnd
  · apply dAll
    apply dImp
    · simp only [World.D,unpack]
      apply dRaw <;> apply refAt <;> omega
    apply dSomeTuple
    unfold CodeRow
    apply dEvery
    intro i
    simp only [World.D,unpack]
    apply dAnd <;> apply dRaw <;> apply refAt <;> omega
  apply dAnd
  · apply dAll
    apply dTuple
    apply dImp
    · simp only [World.D,unpack]
      apply dRaw <;> apply refAt <;> omega
    apply dImp
    · unfold CodeRow
      apply dEvery
      intro i
      simp only [World.D,unpack]
      apply dAnd <;> apply dRaw <;> apply refAt <;> omega
    apply dEvery
    intro i
    apply dAll
    simp only [World.D,unpack]
    repeat' first | apply dImp | apply dRaw | apply dEq | apply refAt | omega
  · apply dAll
    apply dAll
    apply dTuple
    apply dTuple
    apply dImp
    · simp only [World.D,unpack]
      apply dRaw <;> apply refAt <;> omega
    apply dImp
    · simp only [World.D,unpack]
      apply dRaw <;> apply refAt <;> omega
    apply dImp
    · unfold CodeRow
      apply dEvery
      intro i
      simp only [World.D,unpack]
      apply dAnd <;> apply dRaw <;> apply refAt <;> omega
    apply dImp
    · unfold CodeRow
      apply dEvery
      intro i
      simp only [World.D,unpack]
      apply dAnd <;> apply dRaw <;> apply refAt <;> omega
    apply dImp
    · simp only [World.D,unpack]
      apply dNot
      apply dRaw <;> apply refAt <;> omega
    exact dAllowed P (fun i => i.val+w) (fun i => i.val) (by intro i; omega) (by intro i; omega)

theorem dSafe (P : Puzzle d w) (a : ℕ) :
    Defin 0 (fun s _ => Safe P a s.D) := by
  have h : Defin 0 (fun (s : World d w) _ =>
      Honors s.D ∧ (Span s.D → Marked s.D a → Full s.D →
      (∃ b c, Fault s.D b c) ∧ ∀ b c, Fault s.D b c → VisibleCert P s.D b c)) := by
    refine dAnd dHonors (dImp dSpan (dImp (dMarked _) (dImp dFull (dAnd ?_ ?_))))
    · simp only [Fault,World.D,unpack]
      repeat' first | apply dEx | apply dAnd | apply dRaw | apply refAt | omega
    · apply dAll
      apply dAll
      apply dImp _ (dVisible P)
      simp only [Fault,World.D,unpack]
      repeat' first | apply dAnd | apply dRaw | apply refAt | omega
  apply h.congr
  intro s e
  have := s.fin
  refine and_congr_right fun hu => forall_congr' fun sp => forall_congr' fun ma =>
    forall_congr' fun _ => and_congr_right fun _ => forall_congr' fun b =>
      forall_congr' fun c => forall_congr' fun _ => ?_
  obtain ⟨j,⟨t⟩⟩ := scaleExists hu sp
  exact ⟨fun h n r => (cert_iff P hu sp ma r b c).mp h,
    fun h => (cert_iff P hu sp ma t b c).mpr (h j t)⟩

theorem separator (P : Puzzle d w) (hn : ∀ n, ¬ P.solved a (a+n)) :
    Separates (schema (plain P)).probe (schema (rich P)).probe a := by
  obtain ⟨φ,hf,he⟩ := dSafe P a
  have iff (M : Type) [Finite M] [Nonempty M] (I : Interp (Lang d w) M) :
      φ.Models I ↔ Safe P a (unpack d w I) := by
    let S : World d w := ⟨M,inferInstance,I⟩
    obtain ⟨x⟩ := ‹Nonempty M›
    exact ⟨fun h => (he S (fun _ => x)).mp (h _),fun h e => (he S e).mpr h⟩
  refine ⟨φ,hf,?_,?_⟩
  · intro A B _ _ _ _ I J f hi hre hm
    apply (iff B J).mpr
    rw [unpack_pull I J f hre]
    exact safePull P hn ((iff A I).mp hm) hi
  · intro n
    let m := a+n+1
    have hm : a ≤ m := by unfold m; omega
    have hp : 1 ≤ m := by unfold m; omega
    have fin (l : ℕ) := finiteBox (l+1) m
    have ne (l : ℕ) : Nonempty (Box (l+1) m) := ⟨zeroBox _ _⟩
    constructor
    · change φ.Models ((schema (rich P)).model a m)
      rw [iff,unpack_model]
      exact richSafe P hm (hn (n+1))
    · change ¬ φ.Models ((schema (plain P)).model a m)
      rw [iff,unpack_model]
      intro h
      obtain ⟨sp,ma,fu⟩ := realSpan (plain P) hm hp (fun _ _ e => e)
      obtain ⟨x,y,_,_,bad⟩ := (h.2 sp ma fu).1
      exact bad

theorem negative (P : Puzzle d w) (h : Hard P) : ¬ Basis (Lang d w) := by
  apply noBasis (schema (plain P)).probe (schema (rich P)).probe
  · intro c hc
    obtain ⟨b,hb⟩ := h.1 c hc
    exact ⟨b,fun n hn => fromSolution P (hb (n+1) (by omega))⟩
  · intro c hc
    exact separator P (h.2 c hc)

end FiniteProbe

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_474585.main) := by
  intro h
  obtain ⟨d,w,P,hp⟩ := FiniteProbe.hardPuzzle
  exact FiniteProbe.negative P hp (h _ (FiniteProbe.Lang d w))
