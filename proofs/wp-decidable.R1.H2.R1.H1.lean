import OMAReductions.R_wp_decidable_R1_H2_R1

-- Credit: @pmaster

namespace WpPrenex
open OMA.S_wp_decidable
open FirstOrder
open Language

abbrev F (n : ℕ) := Language.ring.BoundedFormula Empty n
abbrev T (n : ℕ) := Language.ring.Term (Empty ⊕ Fin n)
abbrev ST := Σ n, T n
abbrev SR := Σ n, Language.ring.Relations n
abbrev Op := Σ n, Language.ring.Functions n
abbrev Token := ST ⊕ (SR ⊕ ℕ)
private def operationCode : (Σ n, Language.ring.Functions n) → ℕ
  | ⟨_, .add⟩ => 0
  | ⟨_, .mul⟩ => 1
  | ⟨_, .neg⟩ => 2
  | ⟨_, .zero⟩ => 3
  | ⟨_, .one⟩ => 4

private def operationOfCode : ℕ → Option (Σ n, Language.ring.Functions n)
  | 0 => some ⟨2, .add⟩
  | 1 => some ⟨2, .mul⟩
  | 2 => some ⟨1, .neg⟩
  | 3 => some ⟨0, .zero⟩
  | 4 => some ⟨0, .one⟩
  | _ => none

local instance : Encodable Op :=
  Encodable.ofLeftInjection operationCode operationOfCode (by rintro ⟨_,f⟩; cases f <;> rfl)
local instance : Encodable SR :=
  ⟨fun r => isEmptyElim r.2, fun _ => none, fun r => isEmptyElim r.2⟩

def code {n} (f : F n) := Encodable.encode f.listEncode

theorem code_zero (φ : F 0) : code φ = sentenceCode φ := rfl

theorem sentenceCode_injective : Function.Injective sentenceCode := by
  intro a b eq
  have hl : a.listEncode = b.listEncode := Encodable.encode_injective eq
  have hs : (⟨0,a⟩ : Σ n, F n) = ⟨0,b⟩ := BoundedFormula.listEncode_sigma_injective hl
  exact eq_of_heq (Sigma.mk.inj hs).2

def recover (n : ℕ) : F 0 :=
  match Encodable.decode (α := List Token) n with
  | none => .falsum
  | some l =>
    match (BoundedFormula.listDecode l).head? with
    | some ⟨0, f⟩ => f
    | _ => .falsum

theorem recover_code (φ : F 0) : recover (sentenceCode φ) = φ := by
  rw [← code_zero]
  unfold code recover
  rw [Encodable.encodek]
  have h := BoundedFormula.listDecode_encode_list ([⟨0,φ⟩] : List (Σ n,F n))
  simp only [List.flatMap_cons,List.flatMap_nil,List.append_nil] at h
  simp only [h,List.head?_cons]

/-- Replace every symbol by its exact natural code while retaining the outer list. -/
abbrev W := List ℕ
def tw {n} (t : T n) : W := t.listEncode.map Encodable.encode
def fw {n} (f : F n) : W := f.listEncode.map Encodable.encode
def words (n : ℕ) : W := (Encodable.decode (α := W) n).getD []
def mark (n : ℕ) := 4*n+3
def ttok (n : ℕ) (w : W) := 2*Nat.pair n (Encodable.encode w)

theorem enc_map {α} [Encodable α] (l : List α) :
    Encodable.encode (l.map Encodable.encode) = Encodable.encode l := by
  induction l <;> simp [*]

theorem fw_code {n} (f : F n) : Encodable.encode (fw f) = code f := enc_map _
theorem words_enc (w : W) : words (Encodable.encode w) = w := by simp [words]
theorem words_code {n} (f : F n) : words (code f) = fw f := by rw [← fw_code,words_enc]
theorem tw_var {n} (i : Fin n) : tw (.var (.inr i)) = [4*i.val+2] := by
  change [2*(2*i.val+1)] = _
  congr 1; omega
theorem tw_func {n k} (f : Language.ring.Functions k) (t : Fin k → T n) :
    tw (.func f t) = (2*operationCode ⟨k,f⟩+1) :: (List.finRange k).flatMap (fun i => tw (t i)) := by
  simp [tw,Term.listEncode,List.map_flatMap]
  rfl
theorem fw_bot {n} : fw (.falsum : F n) = [mark (n+2)] := by
  change [2*(2*(n+2)+1)+1] = _
  unfold mark
  congr 1; omega
theorem fw_eq {n} (t u : T n) : fw (.equal t u) = [ttok n (tw t),ttok n (tw u)] := by
  simp only [fw,BoundedFormula.listEncode,List.map_cons,List.map_nil,ttok,tw,enc_map]
  rfl
theorem fw_imp {n} (f g : F n) : fw (.imp f g) = mark 0 :: (fw f ++ fw g) := by
  simp [fw,BoundedFormula.listEncode,mark]
theorem fw_all {n} (f : F (n+1)) : fw f.all = mark 1 :: fw f := by rfl
theorem fw_ex {n} (f : F (n+1)) : fw f.ex =
    mark 0 :: mark 1 :: mark 0 :: (fw f ++ [mark (n+3),mark (n+2)]) := by
  simp [BoundedFormula.ex,BoundedFormula.not,fw_imp,fw_all,show (⊥ : F n) = .falsum from rfl,
    show (⊥ : F (n+1)) = .falsum from rfl,fw_bot,List.append_assoc]

def shiftVar (m x : ℕ) := if x % 2 = 1 then x else if x / 4 < m then x else x + 4
def liftTok (m x : ℕ) :=
  if x % 2 = 0 then ttok ((x/2).unpair.1+1) ((words (x/2).unpair.2).map (shiftVar m))
  else if x < mark 2 then x else x+4
def liftW (m : ℕ) (w : W) := w.map (liftTok m)

theorem tw_lift {n} (t : T n) (m : ℕ) :
    tw (t.liftAt 1 m) = (tw t).map (shiftVar m) := by
  induction t with
  | var i =>
    rcases i with e | i
    · cases e
    · change tw (.var (.inr (if (i : ℕ) < m then Fin.castAdd 1 i else Fin.addNat i 1))) = _
      split <;> simp only [tw_var,List.map_cons,List.map_nil,shiftVar,List.cons.injEq,and_true,
        Fin.val_castAdd,Fin.val_addNat] <;> split_ifs <;> omega
  | @func k f ts ih =>
    change tw (.func f (fun i => (ts i).liftAt 1 m)) = _
    simp only [tw_func,List.map_cons,List.map_flatMap,ih]
    congr 1
    simp [shiftVar]

theorem liftTok_term (m n : ℕ) (w : W) :
    liftTok m (ttok n w) = ttok (n+1) (w.map (shiftVar m)) := by simp [liftTok,ttok,words_enc]
theorem liftTok_mark (m k : ℕ) : liftTok m (mark k) = mark (if k < 2 then k else k+1) := by
  unfold liftTok mark
  split_ifs <;> omega

theorem lift_all_eq {n} (f : F (n+1)) (m : ℕ) : f.all.liftAt 1 m = (f.liftAt 1 m).all := by
  exact congrArg BoundedFormula.all (BoundedFormula.castLE_rfl _ _)
theorem lift_ex_eq {n} (f : F (n+1)) (m : ℕ) : f.ex.liftAt 1 m = (f.liftAt 1 m).ex := by
  unfold BoundedFormula.ex BoundedFormula.not
  change ((f.not.all.liftAt 1 m).imp .falsum) = _
  rw [lift_all_eq]
  rfl
theorem fw_lift {n} (f : F n) (m : ℕ) : fw (f.liftAt 1 m) = liftW m (fw f) := by
  induction f with
  | falsum =>
    change fw (.falsum : F (_+1)) = _
    simp [fw_bot,liftW,liftTok_mark]
  | equal t u =>
    change fw (.equal (t.liftAt 1 m) (u.liftAt 1 m)) = _
    simp [fw_eq,liftW,liftTok_term,tw_lift]
  | rel R => cases R
  | imp f g hf hg =>
    change fw (.imp (f.liftAt 1 m) (g.liftAt 1 m)) = _
    simp [fw_imp,hf,hg,liftW,liftTok_mark]
  | all f ih => simp [lift_all_eq,fw_all,ih,liftW,liftTok_mark]

/-- The Boolean list is the outer-to-inner sequence of quantifiers. False denotes
    the universal quantifier and true denotes Mathlib's derived existential. The
    second component is the exact word for the quantifier-free matrix. -/
abbrev Pn := List Bool × W
inductive Tracks : {n : ℕ} → F n → Pn → Prop
  | matrix {n} (f : F n) (h : f.IsQF) : Tracks f ([],fw f)
  | all {n} {f : F (n+1)} {q w} (h : Tracks f (q,w)) : Tracks f.all (false::q,w)
  | ex {n} {f : F (n+1)} {q w} (h : Tracks f (q,w)) : Tracks f.ex (true::q,w)

theorem Tracks.lift {n} {f : F n} {q w} (h : Tracks f (q,w)) (m : ℕ) :
    Tracks (f.liftAt 1 m) (q,liftW m w) := by
  generalize hp : (q,w) = p at h
  induction h generalizing q w with
  | matrix f hf =>
    cases hp
    rw [← fw_lift]
    exact .matrix _ hf.liftAt
  | all h ih =>
    cases hp
    rw [lift_all_eq]
    exact .all (ih rfl)
  | ex h ih =>
    cases hp
    rw [lift_ex_eq]
    exact .ex (ih rfl)

def many (n k : ℕ) (w : W) : W :=
  ((List.replicate k ()).foldl (fun (s : ℕ × W) _ => (s.1+1,liftW s.1 s.2)) (n,w)).2
theorem many_zero (n) (w : W) : many n 0 w = w := rfl
theorem many_next (n k) (w : W) : many n (k+1) w = many (n+1) k (liftW n w) := by
  simp [many,List.replicate_succ]

/-- Pull quantifiers across implication. Each left quantifier changes polarity.
    Inserting the other operand's quantifiers shifts its de Bruijn indices. -/
def joinPn (n : ℕ) (p r : Pn) : Pn :=
  (p.1.map Bool.not ++ r.1,mark 0 ::
    (many (n+p.1.length) r.1.length p.2 ++ many n p.1.length r.2))

theorem tracks_right {n} (f : F n) (hf : f.IsQF) {g : F n} {q w} (h : Tracks g (q,w)) :
    Tracks (f.toPrenexImpRight g) (q,mark 0 :: (many n q.length (fw f) ++ w)) := by
  generalize hp : (q,w) = p at h
  induction h generalizing q w with
  | matrix g hg =>
    cases hp
    rw [hg.toPrenexImpRight]
    simpa [many_zero,fw_imp] using Tracks.matrix (f.imp g) (hf.imp hg)
  | all h ih =>
    cases hp
    unfold BoundedFormula.toPrenexImpRight
    apply Tracks.all
    simpa [many_next,fw_lift] using ih (f.liftAt 1 _) hf.liftAt rfl
  | ex h ih =>
    cases hp
    unfold BoundedFormula.toPrenexImpRight
    apply Tracks.ex
    simpa [many_next,fw_lift] using ih (f.liftAt 1 _) hf.liftAt rfl

theorem tracks_join {n} {f g : F n} {p r : Pn} (hf : Tracks f p) (hg : Tracks g r) :
    Tracks (f.toPrenexImp g) (joinPn n p r) := by
  induction hf generalizing r with
  | matrix f h =>
    rw [h.toPrenexImp]
    obtain ⟨q,w⟩ := r
    simpa [joinPn,many_zero] using tracks_right f h hg
  | all h ih =>
    obtain ⟨q,w⟩ := r
    unfold BoundedFormula.toPrenexImp
    apply Tracks.ex
    simpa [joinPn,many_next,Nat.add_assoc,Nat.add_comm,Nat.add_left_comm] using ih (hg.lift _)
  | ex h ih =>
    obtain ⟨q,w⟩ := r
    unfold BoundedFormula.toPrenexImp
    apply Tracks.all
    simpa [joinPn,many_next,Nat.add_assoc,Nat.add_comm,Nat.add_left_comm] using ih (hg.lift _)

def preword (q : List Bool) : W := q.flatMap (fun b => if b then [mark 0,mark 1,mark 0] else [mark 1])
def suffix (n : ℕ) (q : List Bool) : W :=
  ((q.zipIdx n).reverse.flatMap (fun x => if x.1 then [mark (x.2+3),mark (x.2+2)] else []))
def emit (n : ℕ) (p : Pn) : W := preword p.1 ++ p.2 ++ suffix n p.1
theorem tracks_emit {n} {f : F n} {p} (h : Tracks f p) : emit n p = fw f := by
  induction h with
  | matrix f hf => simp [emit,preword,suffix]
  | all h ih =>
    simpa [emit,preword,suffix,List.zipIdx_cons,List.append_assoc,fw_all] using
      congrArg (List.cons (mark 1)) ih
  | ex h ih =>
    simpa [emit,preword,suffix,List.zipIdx_cons,List.append_assoc,fw_ex] using
      congrArg (fun w => mark 0 :: mark 1 :: mark 0 :: (w ++ _)) ih

def zeroW : W := [7]

def topT (s : List W) := s.head?.getD zeroW
def binW (x : ℕ) (u v : W) := x :: (u ++ v)
/-- Read prefix notation right-to-left. Each stack entry is the code of a term
    valid at depth n, even when the input contains an invalid operation or index. -/
def tstep (n x : ℕ) (s : List W) : List W :=
  if x = 1 ∨ x = 3 then binW x (topT s) (topT s.tail) :: s.tail.tail
  else if x = 5 then (5 :: topT s) :: s.tail
  else if x = 9 then [9] :: s
  else if x % 4 = 2 ∧ x / 4 < n then [x] :: s
  else zeroW :: s
def cleanTerm (n : ℕ) (w : W) := topT (w.foldr (tstep n) [])

theorem tw_fun0 {n} (f : Language.ring.Functions 0) (t : Fin 0 → T n) :
    tw (.func f t) = [2*operationCode ⟨0,f⟩+1] := by simp [tw_func]
theorem tw_fun1 {n} (f : Language.ring.Functions 1) (t : Fin 1 → T n) :
    tw (.func f t) = (2*operationCode ⟨1,f⟩+1)::tw (t 0) := by
  rw [tw_func]; simp [List.finRange_succ]
theorem tw_fun2 {n} (f : Language.ring.Functions 2) (t : Fin 2 → T n) :
    tw (.func f t) = (2*operationCode ⟨2,f⟩+1)::(tw (t 0) ++ tw (t 1)) := by
  rw [tw_func]; simp [List.finRange_succ]
def binArgs {n} (t u : T n) (i : Fin 2) := if i=0 then t else u
theorem tw_binary {n} (f : Language.ring.Functions 2) (t u : T n) :
    tw (.func f (binArgs t u)) = binW (2*operationCode ⟨2,f⟩+1) (tw t) (tw u) := by
  simp [tw_fun2,binArgs,binW]
theorem term_parse {n} (t : T n) (s : List W) :
    (tw t).foldr (tstep n) s = tw t :: s := by
  induction t generalizing s with
  | var i =>
    rcases i with e|i
    · cases e
    · rw [tw_var]; simp only [List.foldr_cons,List.foldr_nil,tstep]
      split_ifs <;> first | rfl | omega
  | @func k f ts ih =>
    cases f
    all_goals first
      | erw [tw_fun2]; simp only [List.foldr_cons,List.foldr_append,ih]; rfl
      | erw [tw_fun1]; simp only [List.foldr_cons,ih]; rfl
      | erw [tw_fun0]; rfl
theorem cleanTerm_tw {n} (t : T n) : cleanTerm n (tw t) = tw t := by simp [cleanTerm,term_parse,topT]

def IsTerm (n : ℕ) (w : W) := ∃ t : T n, w = tw t
theorem zero_isTerm (n) : IsTerm n zeroW :=
  ⟨.func .zero Fin.elim0,by erw [tw_fun0]; rfl⟩
theorem term_top {n} (s : List W) (h : ∀ w ∈ s, IsTerm n w) : IsTerm n (topT s) := by
  cases s with
  | nil => exact zero_isTerm n
  | cons a l => exact h a (by simp)
theorem cleanTerm_sound (n : ℕ) (w : W) : IsTerm n (cleanTerm n w) := by
  apply term_top
  induction w with
  | nil => simp
  | cons x l ih =>
    let s := l.foldr (tstep n) []
    have hs : ∀ u ∈ s, IsTerm n u := ih
    have ht : ∀ u ∈ s.tail, IsTerm n u := fun u hu => hs u (List.mem_of_mem_tail hu)
    have htt : ∀ u ∈ s.tail.tail, IsTerm n u := fun u hu => ht u (List.mem_of_mem_tail hu)
    obtain ⟨t,et⟩ := term_top s hs
    obtain ⟨u,eu⟩ := term_top s.tail ht
    change ∀ v ∈ tstep n x s, _
    unfold tstep
    split
    · rename_i hx
      simp only [List.mem_cons,forall_eq_or_imp]
      refine ⟨?_,htt⟩
      rcases hx with rfl|rfl
      · exact ⟨.func .add (binArgs t u),by erw [tw_binary,et,eu]; rfl⟩
      · exact ⟨.func .mul (binArgs t u),by erw [tw_binary,et,eu]; rfl⟩
    split
    · simpa only [List.mem_cons,forall_eq_or_imp] using
        And.intro (show IsTerm n (5::topT s) from ⟨.func .neg (fun _ => t),by erw [tw_fun1,et]; rfl⟩) ht
    split
    · simpa only [List.mem_cons,forall_eq_or_imp] using
        And.intro (show IsTerm n [9] from ⟨.func .one Fin.elim0,by erw [tw_fun0]; rfl⟩) hs
    split
    · rename_i hx
      simpa only [List.mem_cons,forall_eq_or_imp] using And.intro
        (show IsTerm n [x] from ⟨.var (.inr ⟨x/4,hx.2⟩),by
          rw [tw_var]; change [x] = [4*(x/4)+2]; congr 1; omega⟩) hs
    · simpa only [List.mem_cons,forall_eq_or_imp] using And.intro (zero_isTerm n) hs

abbrev Item := Bool × ℕ × Pn
def nodeF (n : ℕ) (p : Pn) : Item := (false,n,p)
def nodeT (n : ℕ) (w : W) : Item := (true,n,[],w)
def botPn (n : ℕ) : Pn := ([],[mark (n+2)])
def topI (s : List Item) := s.head?.getD (nodeF 0 (botPn 0))
def eqPn (n : ℕ) (w v : W) : Pn := ([],[ttok n w,ttok n v])
def allPn (p : Pn) : Pn := (false::p.1,p.2)
def readTerm (n : ℕ) (w : W) (s : List Item) : List Item :=
  if (topI s).1 then
    if n = (topI s).2.1 then nodeF n (eqPn n w (topI s).2.2.2) :: s.tail else []
  else nodeT n w :: s
def readImp (s : List Item) : List Item :=
  let l := topI s
  let r := topI s.tail
  if l.1 = false ∧ r.1 = false ∧ l.2.1 = r.2.1 then
    nodeF l.2.1 (joinPn l.2.1 l.2.2 r.2.2) :: s.tail.tail else []
def readAll (s : List Item) : List Item :=
  let t := topI s
  if t.1 = false ∧ 0 < t.2.1 then nodeF (t.2.1-1) (allPn t.2.2) :: s.tail else []
/-- A stack entry is either the second term of an equality or a normalized
    formula. Every constructor checks its arguments' binding depths. -/
def fstep (x : ℕ) (s : List Item) : List Item :=
  if x % 2 = 0 then
    let nw := (x/2).unpair
    readTerm nw.1 (cleanTerm nw.1 (words nw.2)) s
  else if x = mark 0 then readImp s
  else if x = mark 1 then readAll s
  else if x % 4 = 3 then nodeF (x/4-2) (botPn (x/4-2)) :: s else []

theorem fstep_ttok (n) (w : W) (s : List Item) :
    fstep (ttok n w) s = readTerm n (cleanTerm n w) s := by simp [ttok,fstep,words_enc]
theorem fstep_bot (n) (s : List Item) :
    fstep (mark (n+2)) s = nodeF n (botPn n) :: s := by
  have ha : mark (n+2) % 2 ≠ 0 := by unfold mark; omega
  have hb : mark (n+2) ≠ mark 0 := by unfold mark; omega
  have hc : mark (n+2) ≠ mark 1 := by unfold mark; omega
  have hd : mark (n+2) % 4 = 3 := by unfold mark; omega
  have he : mark (n+2) / 4 - 2 = n := by unfold mark; omega
  simp [fstep,ha,hb,hc,hd,he]
theorem fstep_imp (s : List Item) : fstep (mark 0) s = readImp s := rfl
theorem fstep_all (s : List Item) : fstep (mark 1) s = readAll s := rfl
theorem bot_tracks (n : ℕ) : Tracks (.falsum : F n).toPrenex (botPn n) := by
  change Tracks (.falsum : F n) _
  simpa [botPn,fw_bot] using Tracks.matrix (.falsum : F n) BoundedFormula.isQF_bot
theorem eq_tracks {n} (t u : T n) : Tracks (.equal t u : F n).toPrenex (eqPn n (tw t) (tw u)) := by
  change Tracks (.equal t u) _
  simpa [eqPn,fw_eq] using Tracks.matrix (.equal t u : F n) (BoundedFormula.IsAtomic.equal _ _).isQF

theorem parse_good_code {n} (f : F n) (s : List Item) (hs : (topI s).1 = false) :
    ∃ p, Tracks f.toPrenex p ∧ (fw f).foldr fstep s = nodeF n p :: s := by
  induction f generalizing s with
  | falsum =>
    exact ⟨_,bot_tracks _,by simp [fw_bot,fstep_bot]⟩
  | equal t u =>
    refine ⟨_,eq_tracks t u,?_⟩
    simp only [fw_eq,List.foldr_cons,List.foldr_nil,fstep_ttok,cleanTerm_tw,readTerm,hs,Bool.false_eq_true,↓reduceIte]
    simp [topI,nodeT]
  | rel R => cases R
  | @imp n f g ihf ihg =>
    obtain ⟨r,hr,er⟩ := ihg s hs
    obtain ⟨l,hl,el⟩ := ihf (nodeF n r :: s) rfl
    refine ⟨_,tracks_join hl hr,?_⟩
    simp only [fw_imp,List.foldr_cons,List.foldr_append,er,el,fstep_imp]
    simp [readImp,topI,nodeF]
  | all f ih =>
    obtain ⟨⟨q,w⟩,hp,he⟩ := ih s hs
    refine ⟨_,Tracks.all hp,?_⟩
    simp [fw_all,he,fstep_all,readAll,allPn,topI,nodeF]

def Good (i : Item) := if i.1 then IsTerm i.2.1 i.2.2.2 else ∃ f : F i.2.1, Tracks f.toPrenex i.2.2
def GoodStack (s : List Item) := ∀ i ∈ s, Good i
theorem goodF {n} {p : Pn} (h : ∃ f : F n, Tracks f.toPrenex p) : Good (nodeF n p) := h
theorem goodT {n} {w} (h : IsTerm n w) : Good (nodeT n w) := h
theorem good_nil : GoodStack [] := by simp [GoodStack]
theorem good_cons {s i} (h : Good i) (hs : GoodStack s) : GoodStack (i::s) := by
  simpa only [GoodStack,List.mem_cons,forall_eq_or_imp] using And.intro h hs
theorem GoodStack.tail {s} (hs : GoodStack s) : GoodStack s.tail :=
  fun _ h => hs _ (List.mem_of_mem_tail h)
theorem GoodStack.top {s} (hs : GoodStack s) : Good (topI s) := by
  cases s with
  | nil => exact goodF ⟨.falsum,bot_tracks 0⟩
  | cons i l => exact hs i (by simp)
theorem good_formula {i} (h : Good i) (e : i.1 = false) :
    ∃ f : F i.2.1, Tracks f.toPrenex i.2.2 := by simpa [Good,e] using h
theorem good_term {i} (h : Good i) (e : i.1 = true) : IsTerm i.2.1 i.2.2.2 := by
  simpa [Good,e] using h
theorem good_readTerm {n w s} (h : IsTerm n w) (hs : GoodStack s) : GoodStack (readTerm n w s) := by
  unfold readTerm
  split
  · rename_i ht
    split
    · rename_i hn
      obtain ⟨t,et⟩ := h
      obtain ⟨u,eu⟩ := good_term hs.top ht
      subst n
      apply good_cons _ hs.tail
      exact goodF ⟨.equal t u,by rw [et,eu]; exact eq_tracks t u⟩
    · exact good_nil
  · exact good_cons (goodT h) hs
theorem good_readImp {s} (hs : GoodStack s) : GoodStack (readImp s) := by
  unfold readImp
  dsimp only
  split
  · rename_i h
    obtain ⟨f,hf⟩ := good_formula hs.top h.1
    obtain ⟨g,hg⟩ := good_formula hs.tail.top h.2.1
    have hg' : ∃ g : F (topI s).2.1, Tracks g.toPrenex (topI s.tail).2.2 := h.2.2 ▸ ⟨g,hg⟩
    obtain ⟨g',hg'⟩ := hg'
    exact good_cons (goodF ⟨.imp f g',tracks_join hf hg'⟩) hs.tail.tail
  · exact good_nil
theorem good_readAll {s} (hs : GoodStack s) : GoodStack (readAll s) := by
  unfold readAll
  dsimp only
  split
  · rename_i h
    obtain ⟨f,hf⟩ := good_formula hs.top h.1
    generalize hm : (topI s).2.1 = m at f hf h ⊢
    cases m with
    | zero => omega
    | succ m =>
      have hAll {p : Pn} (hh : Tracks f.toPrenex p) : Tracks f.all.toPrenex (allPn p) := by
        rcases p with ⟨q,w⟩
        exact Tracks.all hh
      exact good_cons (goodF ⟨f.all,hAll hf⟩) hs.tail
  · exact good_nil
theorem good_step (x : ℕ) {s} (hs : GoodStack s) : GoodStack (fstep x s) := by
  unfold fstep
  split
  · apply good_readTerm (cleanTerm_sound ..) hs
  split
  · exact good_readImp hs
  split
  · exact good_readAll hs
  split
  · exact good_cons (goodF ⟨.falsum,bot_tracks _⟩) hs
  · exact good_nil

def parse (w : W) : Pn :=
  let i := topI (w.foldr fstep [])
  if i.1 = false ∧ i.2.1 = 0 then i.2.2 else botPn 0
theorem parse_sound (w : W) : ∃ f : F 0, Tracks f.toPrenex (parse w) := by
  have hs : GoodStack (w.foldr fstep []) := by
    induction w with
    | nil => exact good_nil
    | cons x l ih => exact good_step x ih
  unfold parse
  dsimp only
  split
  · rename_i h
    have aux (i : Item) (good : Good i) (keep : i.1 = false ∧ i.2.1 = 0) :
        ∃ f : F 0, Tracks f.toPrenex i.2.2 := by
      obtain ⟨b,n,p⟩ := i
      obtain ⟨rfl,rfl⟩ := keep
      exact good
    exact aux _ hs.top h
  · exact ⟨.falsum,bot_tracks 0⟩
theorem parse_code (f : F 0) : Tracks f.toPrenex (parse (fw f)) := by
  obtain ⟨p,hp,e⟩ := parse_good_code f [] rfl
  simpa [parse,e,topI,nodeF] using hp
def pos (n : ℕ) := Encodable.encode (emit 0 (parse (words n)))
def neg (n : ℕ) := Encodable.encode (emit 0 (joinPn 0 (parse (words n)) (botPn 0)))

theorem both_outputs (n : ℕ) : ∃ f : F 0, pos n = sentenceCode f.toPrenex ∧
    neg n = sentenceCode f.not.toPrenex := by
  obtain ⟨f,h⟩ := parse_sound (words n)
  refine ⟨f,?_,?_⟩
  · rw [pos,tracks_emit h,fw_code,code_zero]
  · rw [neg,tracks_emit (tracks_join h (bot_tracks 0)),fw_code,code_zero]
    rfl
theorem pos_code (f : F 0) : pos (sentenceCode f) = sentenceCode f.toPrenex := by
  rw [pos,← code_zero,words_code,tracks_emit (parse_code _),fw_code,code_zero]
theorem neg_code (f : F 0) : neg (sentenceCode f) = sentenceCode f.not.toPrenex := by
  rw [neg,← code_zero,words_code,tracks_emit (tracks_join (parse_code _) (bot_tracks 0)),fw_code,code_zero]
  rfl
section Primitive
open Primrec
variable {A : Type} [Primcodable A]

theorem pr_words : Primrec words := option_getD.comp Primrec.decode (const [])
theorem pr_mark : Primrec mark := nat_add.comp (nat_mul.comp (const 4) .id) (const 3)
theorem pr_ttok : Primrec₂ ttok := .mk <| nat_mul.comp (const 2)
    (Primrec₂.natPair.comp fst (Primrec.encode.comp snd))
theorem pr_shiftVar : Primrec₂ shiftVar := .mk <|
  ite (Primrec.eq.comp (nat_mod.comp snd (const 2)) (const 1)) snd
    (ite (nat_lt.comp (nat_div.comp snd (const 4)) fst) snd (nat_add.comp snd (const 4)))
theorem pr_liftTok : Primrec₂ liftTok := by
  apply Primrec₂.mk
  unfold liftTok
  have nw : Primrec (fun a : ℕ × ℕ => (a.2/2).unpair) := Primrec.unpair.comp (nat_div.comp snd (const 2))
  apply ite (Primrec.eq.comp (nat_mod.comp snd (const 2)) (const 0))
  · apply pr_ttok.comp (nat_add.comp (fst.comp nw) (const 1))
    exact list_map (pr_words.comp (snd.comp nw)) (.mk (pr_shiftVar.comp (fst.comp fst) snd))
  · exact ite (nat_lt.comp snd (const (mark 2))) snd (nat_add.comp snd (const 4))
theorem pr_liftW : Primrec₂ liftW := .mk <|
  list_map snd (.mk (pr_liftTok.comp (fst.comp fst) snd))

theorem pr_repeat_unit : Primrec (fun k : ℕ => List.replicate k ()) := by
  apply (list_map list_range (Primrec₂.const ())).of_eq
  intro k
  simp

theorem pr_many {n k : A → ℕ} {w : A → W} (hn : Primrec n) (hk : Primrec k) (hw : Primrec w) :
    Primrec (fun a => many (n a) (k a) (w a)) := by
  unfold many
  apply snd.comp
  apply list_foldl (h := fun _ p => (p.1.1+1,liftW p.1.1 p.1.2)) (pr_repeat_unit.comp hk) (hn.pair hw)
  apply Primrec₂.mk
  have u : Primrec (fun p : A × ((ℕ × W) × Unit) => p.2.1.1) := fst.comp (fst.comp snd)
  exact (nat_add.comp u (const 1)).pair (pr_liftW.comp u (snd.comp (fst.comp snd)))
theorem pr_join {n : A → ℕ} {l r : A → Pn} (hn : Primrec n) (hl : Primrec l) (hr : Primrec r) :
    Primrec (fun a => joinPn (n a) (l a) (r a)) := by
  unfold joinPn
  have lp := fst.comp hl
  have rp := fst.comp hr
  have ll := list_length.comp lp
  have rl := list_length.comp rp
  exact (list_append.comp (list_map lp (.mk (Primrec.not.comp snd))) rp).pair
    (list_cons.comp (const (mark 0)) (list_append.comp
      (pr_many (nat_add.comp hn ll) rl (snd.comp hl))
      (pr_many hn ll (snd.comp hr))))

theorem pr_preword : Primrec preword := by
  exact list_flatMap .id (.mk <| ite (Primrec.eq.comp snd (const true))
    (const [mark 0,mark 1,mark 0]) (const [mark 1]))

def suffixStep (s : ℕ × W) (b : Bool) : ℕ × W :=
  (s.1+1,if b then [mark (s.1+3),mark (s.1+2)] ++ s.2 else s.2)
theorem suffix_fold (q : List Bool) (n) (w : W) :
    (q.foldl suffixStep (n,w)).2 = suffix n q ++ w := by
  induction q generalizing n w with
  | nil => simp [suffix]
  | cons b l ih =>
    cases b <;> simp [suffixStep,suffix,List.zipIdx_cons,List.append_assoc,ih]
theorem pr_suffix : Primrec₂ suffix := by
  have hp : Primrec₂ suffixStep := .mk <| (nat_add.comp (fst.comp fst) (const 1)).pair
    (ite (Primrec.eq.comp snd (const true)) (list_cons.comp (pr_mark.comp (nat_add.comp (fst.comp fst) (const 3)))
      (list_cons.comp (pr_mark.comp (nat_add.comp (fst.comp fst) (const 2))) (snd.comp fst))) (snd.comp fst))
  apply Primrec₂.mk
  let g (p : ℕ × List Bool) := (p.2.foldl suffixStep (p.1,[])).2
  have hg : Primrec g := snd.comp <| list_foldl (h := fun _ p => suffixStep p.1 p.2)
    snd (fst.pair (const [])) (.mk (hp.comp (fst.comp snd) (snd.comp snd)))
  exact hg.of_eq (fun p => by simp [g,suffix_fold])
theorem pr_emit : Primrec₂ emit := .mk <| list_append.comp
  (list_append.comp (pr_preword.comp (fst.comp snd)) (snd.comp snd)) (pr_suffix.comp fst (fst.comp snd))
theorem pr_topT : Primrec topT := option_getD.comp list_head? (const zeroW)
theorem pr_binW {x : A → ℕ} {u v : A → W} (hx : Primrec x) (hu : Primrec u) (hv : Primrec v) :
    Primrec fun a => binW (x a) (u a) (v a) := list_cons.comp hx (list_append.comp hu hv)
theorem pr_tstep {n x : A → ℕ} {s : A → List W} (hn : Primrec n) (hx : Primrec x) (hs : Primrec s) :
    Primrec fun a => tstep (n a) (x a) (s a) := by
  have top := pr_topT.comp hs
  have tail := list_tail.comp hs
  have eqx (k : ℕ) := Primrec.eq.comp hx (const k)
  unfold tstep
  apply ite ((eqx 1).or (eqx 3)) (list_cons.comp (pr_binW hx top (pr_topT.comp tail)) (list_tail.comp tail))
  apply ite (eqx 5) (list_cons.comp (list_cons.comp (const 5) top) tail)
  apply ite (eqx 9) (list_cons.comp (const [9]) hs)
  exact ite ((Primrec.eq.comp (nat_mod.comp hx (const 4)) (const 2)).and
    (nat_lt.comp (nat_div.comp hx (const 4)) hn))
    (list_cons.comp (list_cons.comp hx (const [])) hs) (list_cons.comp (const zeroW) hs)
theorem pr_cleanTerm : Primrec₂ cleanTerm := by
  apply Primrec₂.mk
  apply pr_topT.comp
  exact list_foldr (h := fun a p => tstep a.1 p.1 p.2) snd (const [])
    (.mk (pr_tstep (fst.comp fst) (fst.comp snd) (snd.comp snd)))
theorem pr_nodeF : Primrec₂ nodeF := .mk <| (const false).pair (fst.pair snd)
theorem pr_nodeT : Primrec₂ nodeT := .mk <| (const true).pair (fst.pair ((const []).pair snd))
theorem pr_botPn : Primrec botPn := (const []).pair
    (list_cons.comp (pr_mark.comp (nat_add.comp .id (const 2))) (const []))
theorem pr_topI : Primrec topI := option_getD.comp list_head? (const _)
theorem pr_eqPn {n : A → ℕ} {w v : A → W} (hn : Primrec n) (hw : Primrec w) (hv : Primrec v) :
    Primrec fun a => eqPn (n a) (w a) (v a) :=
  (const []).pair (list_cons.comp (pr_ttok.comp hn hw) (list_cons.comp (pr_ttok.comp hn hv) (const [])))
theorem pr_allPn : Primrec allPn := (list_cons.comp (const false) fst).pair snd
theorem pr_readTerm {n : A → ℕ} {w : A → W} {s : A → List Item}
    (hn : Primrec n) (hw : Primrec w) (hs : Primrec s) :
    Primrec fun a => readTerm (n a) (w a) (s a) := by
  have top := pr_topI.comp hs
  have tn := fst.comp (snd.comp top)
  have tw' := snd.comp (snd.comp (snd.comp top))
  exact ite (Primrec.eq.comp (fst.comp top) (const true))
    (ite (Primrec.eq.comp hn tn) (list_cons.comp (pr_nodeF.comp hn (pr_eqPn hn hw tw')) (list_tail.comp hs))
        (const [])) (list_cons.comp (pr_nodeT.comp hn hw) hs)
theorem pr_readImp : Primrec readImp := by
  have l := pr_topI
  have r := pr_topI.comp list_tail
  have ln := fst.comp (snd.comp l)
  have rn := fst.comp (snd.comp r)
  have valid := (Primrec.eq.comp (fst.comp l) (const false)).and
    ((Primrec.eq.comp (fst.comp r) (const false)).and (Primrec.eq.comp ln rn))
  exact ite valid (list_cons.comp (pr_nodeF.comp ln
    (pr_join ln (snd.comp (snd.comp l)) (snd.comp (snd.comp r)))) (list_tail.comp list_tail)) (const [])
theorem pr_readAll : Primrec readAll := by
  have t := pr_topI
  have n := fst.comp (snd.comp t)
  exact ite ((Primrec.eq.comp (fst.comp t) (const false)).and (nat_lt.comp (const 0) n))
    (list_cons.comp (pr_nodeF.comp (nat_sub.comp n (const 1)) (pr_allPn.comp (snd.comp (snd.comp t)))) list_tail)
    (const [])
theorem pr_fstep : Primrec₂ fstep := by
  apply Primrec₂.mk
  have x : Primrec (fun p : ℕ × List Item => p.1) := fst
  have s : Primrec (fun p : ℕ × List Item => p.2) := snd
  have nw := Primrec.unpair.comp (nat_div.comp x (const 2))
  have n := fst.comp nw
  have m := nat_sub.comp (nat_div.comp x (const 4)) (const 2)
  exact ite (Primrec.eq.comp (nat_mod.comp x (const 2)) (const 0))
    (pr_readTerm n (pr_cleanTerm.comp n (pr_words.comp (snd.comp nw))) s)
    (ite (Primrec.eq.comp x (const (mark 0))) (pr_readImp.comp s)
      (ite (Primrec.eq.comp x (const (mark 1))) (pr_readAll.comp s)
        (ite (Primrec.eq.comp (nat_mod.comp x (const 4)) (const 3))
          (list_cons.comp (pr_nodeF.comp m (pr_botPn.comp m)) s) (const []))))
theorem pr_parse : Primrec parse := by
  have stack : Primrec (fun w : W => w.foldr fstep []) := list_foldr
    (h := fun _ p => fstep p.1 p.2) .id (const []) (.mk (pr_fstep.comp (fst.comp snd) (snd.comp snd)))
  have i := pr_topI.comp stack
  exact ite ((Primrec.eq.comp (fst.comp i) (const false)).and
    (Primrec.eq.comp (fst.comp (snd.comp i)) (const 0))) (snd.comp (snd.comp i)) (const (botPn 0))
theorem pr_pos : Primrec pos := Primrec.encode.comp (pr_emit.comp (const 0) (pr_parse.comp pr_words))
theorem pr_neg : Primrec neg := Primrec.encode.comp (pr_emit.comp (const 0)
    (pr_join (const 0) (pr_parse.comp pr_words) (const (botPn 0))))
end Primitive

end WpPrenex

theorem OMA.solution : OMA.R_wp_decidable_R1_H2_R1.H1 :=
  ⟨WpPrenex.pos, WpPrenex.neg, WpPrenex.pr_pos.to_comp, WpPrenex.pr_neg.to_comp,
    WpPrenex.both_outputs, WpPrenex.pos_code⟩
